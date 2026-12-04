module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Algebra
public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Cover
public import PaperLib.AlgebraicGeometry.FiniteEtale.ArtinSchreier.Dichotomy
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Ramification
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationIdx.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Tame Étale Coverings, Local Systems, and Split-Torus Isogenies

Reusable infrastructure for tame étale theory:

1. **Tame ramification & curve-tested tame finite étale coverings**: `IsTameIndex`,
   `IsTamelyRamifiedAt`, `IsTamelyRamified` (via `Scheme.Hom.ramificationIdxAt`),
   `HasEquicharRegularBoundary`, and characteristic-independent curve-tested tameness
   `IsTameCurveCovering`, `IsTameFiniteEtaleCover` built on `Scheme.Hom.IsTamelyRamifiedInCodimOne`
   (Stacks `0BSE`, Kerz–Schmidt), together with isomorphism invariance and arbitrary base-change
   stability `IsTameFiniteEtaleCover.baseChange`.
2. **Étale local systems, finite monodromy, representable sheaves, and tame local systems**:
   `HasFiniteMonodromy` and `IsTameLocalSystem` on `Sheaf X.smallEtaleTopology A` built directly on
   Mathlib's `Sheaf.IsConstant`, natural composition/identity/constant-sheaf isomorphisms for
   `smallEtalePullback` (via `TauCeti.CategoryTheory.Sites.ConstantSheaf`), pullback stability
   `IsTameLocalSystem.pullback`, and representable small étale sheaf trivialization
   (`smallEtalePullbackYonedaIso`, `etale_specMap_piConst`, `yonedaSpecPiIsoConstantSheaf`).
3. **Split-torus Kummer multi-power isogenies and wild Artin–Schreier contrast**:
   `splitTorusRing`, `splitTorusScheme`, `torusExponentMulHom`, `torusMultiPowAlgHom`,
   `torusMultiPowIsogeny`, `torusPowIsogeny`, composition and factorization
   (`torusPowIsogeny_factorization`), points map (`torusMultiPowAlgHom_pointsMulEquiv`), finiteness
   (`isFinite_torusMultiPowIsogeny`), étaleness (`etale_torusMultiPowIsogeny`), coordinate units,
   extensionality, and surjectivity (`torusCoordUnit`, `coe_torusCoordUnit`, `splitTorusAlgHom_ext`,
   `injective_torusMultiPowAlgHom`, `surjective_specMap_torusMultiPowAlgHom`,
   `surjective_torusMultiPowIsogeny`, `surjective_torusPowIsogeny`), and the wild-degree
   Artin–Schreier witness `not_isTameIndex_degree_artinSchreierCover`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u v w u'

namespace AlgebraicGeometry.FiniteEtale

/-! ### 1. Tame Ramification and Curve-Tested Tame Finite Étale Coverings -/

section TameRamification

/-- A positive natural number `n` is tame relative to characteristic `p` if `p = 0` or `p ∤ n`. -/
def IsTameIndex (p n : ℕ) : Prop :=
  0 < n ∧ (p = 0 ∨ ¬ p ∣ n)

theorem isTameIndex_iff (p n : ℕ) :
    IsTameIndex p n ↔ 0 < n ∧ (p = 0 ∨ ¬ p ∣ n) := Iff.rfl

@[simp, grind =]
theorem isTameIndex_zero_char (n : ℕ) : IsTameIndex 0 n ↔ 0 < n := by
  simp [IsTameIndex]

@[simp]
theorem isTameIndex_one {p : ℕ} (hp : p ≠ 1) : IsTameIndex p 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · exact Or.inl rfl
  · exact Or.inr fun h ↦ hp (Nat.dvd_one.mp h)

theorem isTameIndex_one_of_zero_or_prime {p : ℕ} (hp : p = 0 ∨ p.Prime) : IsTameIndex p 1 :=
  isTameIndex_one (hp.elim (by rintro rfl; decide) Nat.Prime.ne_one)

theorem isTameIndex_mul {p m n : ℕ} (hp : p = 0 ∨ p.Prime)
    (hm : IsTameIndex p m) (hn : IsTameIndex p n) : IsTameIndex p (m * n) := by
  refine ⟨Nat.mul_pos hm.1 hn.1, ?_⟩
  rcases hp with rfl | hprime
  · exact Or.inl rfl
  · refine Or.inr fun hdvd ↦ ?_
    rcases hprime.dvd_mul.mp hdvd with h | h
    · exact (hm.2.resolve_left hprime.ne_zero) h
    · exact (hn.2.resolve_left hprime.ne_zero) h

/-- Finite products of tame indices are tame whenever `p` is zero or prime. -/
theorem isTameIndex_prod {p : ℕ} (hp : p = 0 ∨ p.Prime) {α : Type*} (s : Finset α)
    {e : α → ℕ} (he : ∀ i ∈ s, IsTameIndex p (e i)) : IsTameIndex p (∏ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isTameIndex_one_of_zero_or_prime hp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isTameIndex_mul hp (he a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ he i (Finset.mem_insert_of_mem hi))

/-- Over a field `K`, `m : ℕ` is a tame index for `ringChar K` iff `0 < m` and `m` is a unit in
`K`. -/
theorem isTameIndex_ringChar_iff_isUnit (K : Type u) [Field K] (m : ℕ) :
    IsTameIndex (ringChar K) m ↔ 0 < m ∧ IsUnit (m : K) := by
  refine and_congr_right fun hm ↦ ?_
  rw [isUnit_iff_ne_zero, ne_eq, ringChar.spec K m]
  rcases eq_or_ne (ringChar K) 0 with h0 | hne
  · simp [h0, hm.ne']
  · simp [hne]

theorem not_isTameIndex_self {p : ℕ} (hp : 0 < p) : ¬ IsTameIndex p p := by
  rintro ⟨_, h0 | hdvd⟩
  · omega
  · exact hdvd (dvd_refl p)

theorem not_isTameIndex_zero (p : ℕ) : ¬ IsTameIndex p 0 := fun h ↦ Nat.lt_irrefl 0 h.1

/-- A scheme morphism `f : Y ⟶ X` is tamely ramified at `y : Y` relative to characteristic `p` if
its ramification index `f.ramificationIdxAt y` satisfies `IsTameIndex p`. -/
def IsTamelyRamifiedAt (p : ℕ) {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) : Prop :=
  IsTameIndex p (f.ramificationIdxAt y)

theorem isTamelyRamifiedAt_iff (p : ℕ) {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    IsTamelyRamifiedAt p f y ↔ IsTameIndex p (f.ramificationIdxAt y) := Iff.rfl

/-- A scheme morphism `f : Y ⟶ X` is tamely ramified relative to characteristic `p` if it is
tamely ramified at every point `y : Y`. -/
def IsTamelyRamified (p : ℕ) {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ y : Y, IsTamelyRamifiedAt p f y

theorem isTamelyRamified_iff (p : ℕ) {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsTamelyRamified p f ↔ ∀ y : Y, IsTamelyRamifiedAt p f y := Iff.rfl

private theorem ramificationIdxAt_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] (y : Y) :
    f.ramificationIdxAt y = 1 := by
  let : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mp inferInstance
  have h1 : (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).ramificationIdx
      (Y.presheaf.stalk y) = 1 := Ideal.ramificationIdx_eq_one _ _
  rw [Scheme.Hom.ramificationIdxAt_def, ← Ideal.ramificationIdx_eq_of_surjective hbij.2, h1]

@[simp]
theorem ramificationIdxAt_id (X : Scheme.{u}) (x : X) :
    Scheme.Hom.ramificationIdxAt (𝟙 X) x = 1 :=
  ramificationIdxAt_of_isIso (𝟙 X) x

theorem isTamelyRamified_of_isIso {p : ℕ} (hp : p ≠ 1) {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] :
    IsTamelyRamified p f := fun y ↦ by
  rw [isTamelyRamifiedAt_iff, ramificationIdxAt_of_isIso]; exact isTameIndex_one hp

theorem isTamelyRamified_id {p : ℕ} (hp : p ≠ 1) (X : Scheme.{u}) : IsTamelyRamified p (𝟙 X) :=
  isTamelyRamified_of_isIso hp (𝟙 X)

theorem isTamelyRamified_comp {p : ℕ} (hp : p = 0 ∨ p.Prime)
    {Z Y X : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X} [Flat f]
    (hf : IsTamelyRamified p f) (hg : IsTamelyRamified p g) :
    IsTamelyRamified p (f ≫ g) := fun z ↦ by
  rw [isTamelyRamifiedAt_iff, Scheme.Hom.ramificationIdxAt_comp]
  exact isTameIndex_mul hp (hf z) (hg (f z))

/-- Transport `TauCeti.Algebra.IsTamelyRamifiedWRT` along an `A`-algebra isomorphism of fields. -/
private theorem isTamelyRamifiedWRT_of_algEquiv {A L₁ L₂ : Type*} [CommRing A] [IsLocalRing A]
    [Field L₁] [Field L₂] [Algebra A L₁] [Algebra A L₂] (e : L₁ ≃ₐ[A] L₂)
    (h : TauCeti.Algebra.IsTamelyRamifiedWRT A L₁) :
    TauCeti.Algebra.IsTamelyRamifiedWRT A L₂ := by
  let B := integralClosure A L₁
  let : Algebra B L₂ := (e.toRingHom.comp B.val.toRingHom).toAlgebra
  have : IsScalarTower A B L₂ := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  have : IsIntegralClosure B A L₂ :=
    { algebraMap_injective := e.injective.comp Subtype.val_injective
      isIntegral_iff := fun {x} ↦ by
        constructor
        · intro hx
          have hpre : _root_.IsIntegral A (e.symm x) := by
            simpa using hx.map e.symm.toAlgHom
          exact ⟨⟨e.symm x, hpre⟩, by change e (e.symm x) = x; exact e.apply_symm_apply x⟩
        · rintro ⟨⟨b, hb⟩, rfl⟩
          exact hb.map e.toAlgHom }
  rw [TauCeti.Algebra.isTamelyRamifiedWRT_iff_of_isIntegralClosure B]
  exact TauCeti.Algebra.isTamelyRamifiedWRT_def.mp h

/-- `TauCeti.Algebra.IsTamelyRamifiedWRT` is invariant under `A`-algebra isomorphisms of fields. -/
theorem isTamelyRamifiedWRT_iff_of_algEquiv {A L₁ L₂ : Type*} [CommRing A] [IsLocalRing A]
    [Field L₁] [Field L₂] [Algebra A L₁] [Algebra A L₂] (e : L₁ ≃ₐ[A] L₂) :
    TauCeti.Algebra.IsTamelyRamifiedWRT A L₁ ↔ TauCeti.Algebra.IsTamelyRamifiedWRT A L₂ :=
  ⟨isTamelyRamifiedWRT_of_algEquiv e, isTamelyRamifiedWRT_of_algEquiv e.symm⟩

/-- `Scheme.Hom.IsTamelyRamifiedInCodimOne` is invariant under precomposition by an isomorphism. -/
theorem isTamelyRamifiedInCodimOne_comp_iso_iff {X Y Y' : Scheme.{u}} {U : X.Opens}
    (e : Y' ≅ Y) (f : Y ⟶ U) :
    (e.hom ≫ f).IsTamelyRamifiedInCodimOne ↔ f.IsTamelyRamifiedInCodimOne := by
  have fwd : ∀ {Z₁ Z₂ : Scheme.{u}} (φ : Z₁ ≅ Z₂) (g : Z₂ ⟶ U),
      g.IsTamelyRamifiedInCodimOne → (φ.hom ≫ g).IsTamelyRamifiedInCodimOne := by
    intro Z₁ Z₂ φ g hg
    rw [Scheme.Hom.isTamelyRamifiedInCodimOne_def] at hg ⊢
    intro ξ hξ y' h
    have h' : (g ≫ U.ι) (φ.hom y') ⤳ ξ := by
      simpa only [Category.assoc, Scheme.Hom.comp_apply] using h
    have hg' := hg ξ hξ (φ.hom y') h'
    let : Algebra (X.presheaf.stalk ξ) (Z₂.residueField (φ.hom y')) :=
      (X.presheaf.stalkSpecializes h' ≫ X.residue _ ≫
        (g ≫ U.ι).residueFieldMap (φ.hom y')).hom.toAlgebra
    let : Algebra (X.presheaf.stalk ξ) (Z₁.residueField y') :=
      (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
        ((φ.hom ≫ g) ≫ U.ι).residueFieldMap y').hom.toAlgebra
    have hcomp : (X.presheaf.stalkSpecializes h' ≫ X.residue _ ≫
          (g ≫ U.ι).residueFieldMap (φ.hom y')) ≫ φ.hom.residueFieldMap y' =
        X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
          ((φ.hom ≫ g) ≫ U.ι).residueFieldMap y' := by
      simp only [Category.assoc, ← Scheme.residueFieldMap_comp]
      rfl
    let eqv : Z₂.residueField (φ.hom y') ≃ₐ[X.presheaf.stalk ξ] Z₁.residueField y' :=
      AlgEquiv.ofRingEquiv (f := (asIso (φ.hom.residueFieldMap y')).commRingCatIsoToRingEquiv)
        fun a ↦ ConcreteCategory.congr_hom hcomp a
    exact (isTamelyRamifiedWRT_iff_of_algEquiv eqv).mp hg'
  refine ⟨fun h ↦ ?_, fwd e f⟩
  have h1 := fwd e.symm (e.hom ≫ f) h
  simpa [Category.assoc] using h1

/-- At every codimension-one boundary point `ξ ∉ U`, `𝒪_{Cbar, ξ}` is a regular local ring
(hence a discrete valuation ring) with the same characteristic as the residue field of every proper
generization `η ⤳ ξ`. This holds automatically for every regular curve over any field `k`. -/
def HasEquicharRegularBoundary {Cbar : Scheme.{u}} (U : Cbar.Opens) : Prop :=
  ∀ ξ : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar, (ξ : Cbar) ∉ U →
    IsRegularLocalRing (Cbar.presheaf.stalk ξ) ∧
      ∀ (η : Cbar), η ⤳ ξ → η ≠ ξ →
        ringChar (IsLocalRing.ResidueField (Cbar.presheaf.stalk ξ)) =
          ringChar (Cbar.residueField η)

theorem hasEquicharRegularBoundary_iff {Cbar : Scheme.{u}} (U : Cbar.Opens) :
    HasEquicharRegularBoundary U ↔
      ∀ ξ : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar, (ξ : Cbar) ∉ U →
        IsRegularLocalRing (Cbar.presheaf.stalk ξ) ∧
          ∀ (η : Cbar), η ⤳ ξ → η ≠ ξ →
            ringChar (IsLocalRing.ResidueField (Cbar.presheaf.stalk ξ)) =
              ringChar (Cbar.residueField η) := Iff.rfl

/-- Every open subscheme `U` of a scheme `Cbar` over a field `k` whose codimension-one boundary
points have regular local stalks automatically satisfies `HasEquicharRegularBoundary U`. -/
theorem hasEquicharRegularBoundary_of_over_field {k : Type u} [Field k] {Cbar : Scheme.{u}}
    [Cbar.Over (Spec (.of k))] (U : Cbar.Opens)
    (hreg : ∀ ξ : TauCeti.AlgebraicGeometry.CodimensionOnePoint Cbar, (ξ : Cbar) ∉ U →
      IsRegularLocalRing (Cbar.presheaf.stalk ξ)) :
    HasEquicharRegularBoundary U := by
  intro ξ hξ
  refine ⟨hreg ξ hξ, fun η _ _ ↦ ?_⟩
  let s : Cbar ⟶ Spec (.of k) := Cbar ↘ Spec (.of k)
  let : Algebra k (IsLocalRing.ResidueField (Cbar.presheaf.stalk ξ)) :=
    ((IsLocalRing.residue (Cbar.presheaf.stalk ξ)).comp
      ((Cbar.presheaf.germ ⊤ (ξ : Cbar) trivial).hom.comp
        (s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra
  let : Algebra k (Cbar.residueField η) :=
    (((Scheme.Spec.residueFieldIsoOfField (s η)).inv ≫ s.residueFieldMap η).hom).toAlgebra
  have h1 : ringChar k = ringChar (IsLocalRing.ResidueField (Cbar.presheaf.stalk ξ)) :=
    Algebra.ringChar_eq k (IsLocalRing.ResidueField (Cbar.presheaf.stalk ξ))
  have h2 : ringChar k = ringChar (Cbar.residueField η) :=
    Algebra.ringChar_eq k (Cbar.residueField η)
  exact h1.symm.trans h2

/-- Curve-tested tame covering condition (Stacks 0BSE / Kerz–Schmidt): for every scheme `Cbar`,
open subscheme `U ⊆ Cbar` with `HasEquicharRegularBoundary U`, and isomorphism `e : C ≅ U`, the
morphism `g ≫ e.hom : D ⟶ U` is tamely ramified over `Cbar` in codimension one. -/
def IsTameCurveCovering {D C : Scheme.{u}} (g : D ⟶ C) : Prop :=
  ∀ (Cbar : Scheme.{u}) (U : Cbar.Opens) (e : C ≅ U.toScheme),
    HasEquicharRegularBoundary U → (g ≫ e.hom).IsTamelyRamifiedInCodimOne

theorem isTameCurveCovering_iff {D C : Scheme.{u}} (g : D ⟶ C) :
    IsTameCurveCovering g ↔
      ∀ (Cbar : Scheme.{u}) (U : Cbar.Opens) (e : C ≅ U.toScheme),
        HasEquicharRegularBoundary U → (g ≫ e.hom).IsTamelyRamifiedInCodimOne := Iff.rfl

theorem isTameCurveCovering_of_isIso {D C : Scheme.{u}} (g : D ⟶ C) [IsIso g] :
    IsTameCurveCovering g := fun _ _ e hbd ↦
  (Scheme.Hom.isUnramifiedInCodimOne_of_isOpenImmersion (f := g ≫ e.hom)
    fun ξ hξ ↦ (hbd ξ hξ).1).isTamelyRamifiedInCodimOne

theorem isTameCurveCovering_comp_iso_iff {D' D C : Scheme.{u}} (e : D' ≅ D) (g : D ⟶ C) :
    IsTameCurveCovering (e.hom ≫ g) ↔ IsTameCurveCovering g := by
  refine ⟨fun h Cbar U eC hbd ↦ ?_, fun h Cbar U eC hbd ↦ ?_⟩
  · have h1 := h Cbar U eC hbd
    rw [Category.assoc] at h1
    exact (isTamelyRamifiedInCodimOne_comp_iso_iff e (g ≫ eC.hom)).mp h1
  · rw [Category.assoc]
    exact (isTamelyRamifiedInCodimOne_comp_iso_iff e (g ≫ eC.hom)).mpr (h Cbar U eC hbd)

/-- A morphism `f : Y ⟶ X` of schemes is a curve-tested tame finite étale covering
(Kerz–Schmidt) if `f` is finite and étale and for every scheme `Cbar`, open subscheme `U ⊆ Cbar`
with `HasEquicharRegularBoundary U`, and morphism `c : U ⟶ X`, the base change
`pullback.snd f c : Y ×_X U ⟶ U` is tamely ramified over `Cbar` in codimension one. -/
def IsTameFiniteEtaleCover {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsFinite f ∧ Etale f ∧
    ∀ (Cbar : Scheme.{u}) (U : Cbar.Opens) (c : U.toScheme ⟶ X),
      HasEquicharRegularBoundary U → (Limits.pullback.snd f c).IsTamelyRamifiedInCodimOne

theorem isTameFiniteEtaleCover_iff {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsTameFiniteEtaleCover f ↔
      IsFinite f ∧ Etale f ∧
        ∀ (Cbar : Scheme.{u}) (U : Cbar.Opens) (c : U.toScheme ⟶ X),
          HasEquicharRegularBoundary U → (Limits.pullback.snd f c).IsTamelyRamifiedInCodimOne :=
  Iff.rfl

theorem isTameFiniteEtaleCover_of_isIso {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] :
    IsTameFiniteEtaleCover f :=
  ⟨inferInstance, inferInstance, fun _ _ _ hbd ↦
    (Scheme.Hom.isUnramifiedInCodimOne_of_isOpenImmersion
      fun ξ hξ ↦ (hbd ξ hξ).1).isTamelyRamifiedInCodimOne⟩

theorem isTameFiniteEtaleCover_id (X : Scheme.{u}) : IsTameFiniteEtaleCover (𝟙 X) :=
  isTameFiniteEtaleCover_of_isIso (𝟙 X)

theorem isTameFiniteEtaleCover_comp_iso_iff {Y' Y X : Scheme.{u}} (e : Y' ≅ Y) (f : Y ⟶ X) :
    IsTameFiniteEtaleCover (e.hom ≫ f) ↔ IsTameFiniteEtaleCover f := by
  have fwd : ∀ {Z₁ Z₂ : Scheme.{u}} (φ : Z₁ ≅ Z₂) (g : Z₂ ⟶ X),
      IsTameFiniteEtaleCover g → IsTameFiniteEtaleCover (φ.hom ≫ g) := by
    intro Z₁ Z₂ φ g ⟨hfin, het, htame⟩
    refine ⟨inferInstance, inferInstance, fun Cbar U c hbd ↦ ?_⟩
    let isoPb : Limits.pullback (φ.hom ≫ g) c ≅ Limits.pullback g c :=
      asIso (Limits.pullback.map (φ.hom ≫ g) c g c φ.hom (𝟙 U.toScheme) (𝟙 X)
        (by simp) (by simp))
    have hsnd : isoPb.hom ≫ Limits.pullback.snd g c = Limits.pullback.snd (φ.hom ≫ g) c := by
      simp [isoPb]
    rw [← hsnd]
    exact (isTamelyRamifiedInCodimOne_comp_iso_iff isoPb (Limits.pullback.snd g c)).mpr
      (htame Cbar U c hbd)
  refine ⟨fun h ↦ ?_, fwd e f⟩
  have h1 := fwd e.symm (e.hom ≫ f) h
  simpa [Category.assoc] using h1

/-- Every base change `pullback.snd f c` of a tame finite étale covering along any morphism
`c : C ⟶ X` satisfies `IsTameCurveCovering`. -/
theorem IsTameFiniteEtaleCover.isTameCurveCovering_pullback {Y X C : Scheme.{u}} {f : Y ⟶ X}
    (hf : IsTameFiniteEtaleCover f) (c : C ⟶ X) :
    IsTameCurveCovering (Limits.pullback.snd f c) := by
  intro Cbar U e hbd
  let isoPb : Limits.pullback f c ≅ Limits.pullback f (e.inv ≫ c) :=
    asIso (Limits.pullback.map f c f (e.inv ≫ c) (𝟙 Y) e.hom (𝟙 X) (by simp) (by simp))
  have hcomp : Limits.pullback.snd f c ≫ e.hom =
      isoPb.hom ≫ Limits.pullback.snd f (e.inv ≫ c) := by
    simp [isoPb]
  rw [hcomp]
  exact (isTamelyRamifiedInCodimOne_comp_iso_iff isoPb _).mpr (hf.2.2 Cbar U (e.inv ≫ c) hbd)

/-- Curve-tested tame finite étale coverings are stable under arbitrary base change. -/
theorem IsTameFiniteEtaleCover.baseChange {Y X Z : Scheme.{u}} {f : Y ⟶ X}
    (hf : IsTameFiniteEtaleCover f) (g : Z ⟶ X) :
    IsTameFiniteEtaleCover (Limits.pullback.snd f g) := by
  rcases hf with ⟨hfin, het, htame⟩
  refine ⟨inferInstance, inferInstance, fun Cbar U c hbd ↦ ?_⟩
  rw [← Limits.pullbackLeftPullbackSndIso_hom_snd f g c,
    isTamelyRamifiedInCodimOne_comp_iso_iff]
  exact htame Cbar U (c ≫ g) hbd

end TameRamification

/-! ### 2. Étale Local Systems, Finite Monodromy, and Tame Local Systems -/

section TameLocalSystems

variable (A : Type u') [Category.{w} A]

/-- Natural composition isomorphism for `smallEtalePullback`:
`(f ≫ g).smallEtalePullback A ≅ g.smallEtalePullback A ⋙ f.smallEtalePullback A`. -/
noncomputable def smallEtalePullbackCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    (f ≫ g).smallEtalePullback A ≅ g.smallEtalePullback A ⋙ f.smallEtalePullback A := by
  have hpush : (f ≫ g).smallEtalePushforward A ≅
      f.smallEtalePushforward A ⋙ g.smallEtalePushforward A :=
    (Functor.sheafPushforwardContinuousComp' (f.smallEtaleBaseChangeComp g).symm A
      Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology).symm
  have hadj : (g.smallEtalePullback A ⋙ f.smallEtalePullback A) ⊣
      (f ≫ g).smallEtalePushforward A :=
    ((g.smallEtaleAdjunction A).comp (f.smallEtaleAdjunction A)).ofNatIsoRight hpush.symm
  exact ((f ≫ g).smallEtaleAdjunction A).leftAdjointUniq hadj

/-- Natural identity isomorphism for `smallEtalePullback`:
`(𝟙 X).smallEtalePullback A ≅ 𝟭 (Sheaf X.smallEtaleTopology A)`. -/
noncomputable def smallEtalePullbackIdIso (X : Scheme.{u})
    [(Scheme.Hom.smallEtalePushforward (𝟙 X) A).IsRightAdjoint] :
    Scheme.Hom.smallEtalePullback (𝟙 X) A ≅ 𝟭 (Sheaf X.smallEtaleTopology A) := by
  have hpush : Scheme.Hom.smallEtalePushforward (𝟙 X) A ≅ 𝟭 (Sheaf X.smallEtaleTopology A) :=
    Functor.sheafPushforwardContinuousId' (Scheme.Hom.smallEtaleBaseChangeId X) A
      X.smallEtaleTopology
  have hadj : 𝟭 (Sheaf X.smallEtaleTopology A) ⊣ Scheme.Hom.smallEtalePushforward (𝟙 X) A :=
    Adjunction.id.ofNatIsoRight hpush.symm
  exact (Scheme.Hom.smallEtaleAdjunction (𝟙 X) A).leftAdjointUniq hadj

/-- The constant-sheaf functor commutes with `smallEtalePullback` up to natural isomorphism. -/
noncomputable def smallEtalePullbackConstantSheafIso {Y X : Scheme.{u}} (f : Y ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology A] [HasWeakSheafify Y.smallEtaleTopology A]
    [(f.smallEtalePushforward A).IsRightAdjoint] :
    constantSheaf X.smallEtaleTopology A ⋙ f.smallEtalePullback A ≅
      constantSheaf Y.smallEtaleTopology A := by
  have : RepresentablyFlat f.smallEtaleBaseChange := flat_of_preservesFiniteLimits _
  have : f.smallEtaleBaseChange.Final := final_of_representablyFlat f.smallEtaleBaseChange
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A
      X.smallEtaleTopology Y.smallEtaleTopology).IsRightAdjoint :=
    ‹(f.smallEtalePushforward A).IsRightAdjoint›
  exact NatIso.ofComponents
    (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso A
      X.smallEtaleTopology Y.smallEtaleTopology)
    (fun g ↦ by
      simp only [Functor.comp_map, Functor.sheafPullbackConstantSheafIso_hom]
      exact f.smallEtaleBaseChange.sheafPullbackConstantSheafHom_naturality A
        X.smallEtaleTopology Y.smallEtaleTopology g)

variable {A}

/-- Pulling back a constant small étale sheaf along any scheme morphism yields a constant sheaf. -/
theorem isConstant_smallEtalePullback {Y X : Scheme.{u}} (f : Y ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology A] [HasWeakSheafify Y.smallEtaleTopology A]
    [(f.smallEtalePushforward A).IsRightAdjoint]
    {F : Sheaf X.smallEtaleTopology A} (hF : F.IsConstant X.smallEtaleTopology) :
    ((f.smallEtalePullback A).obj F).IsConstant Y.smallEtaleTopology := by
  obtain ⟨M, ⟨eM⟩⟩ := hF.mem_essImage
  exact Sheaf.isConstant_of_iso Y.smallEtaleTopology
    ((f.smallEtalePullback A).mapIso eM.symm ≪≫
      (smallEtalePullbackConstantSheafIso A f).app M)

/-- An étale sheaf `F` on `X` has finite monodromy if it becomes constant after pullback along a
surjective finite étale covering `f : Y ⟶ X`. -/
def HasFiniteMonodromy [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology A) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsFinite f ∧ Etale f ∧ Surjective f ∧
      ((f.smallEtalePullback A).obj F).IsConstant Y.smallEtaleTopology

theorem hasFiniteMonodromy_iff [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology A) :
    HasFiniteMonodromy F ↔
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
        IsFinite f ∧ Etale f ∧ Surjective f ∧
          ((f.smallEtalePullback A).obj F).IsConstant Y.smallEtaleTopology := Iff.rfl

/-- An étale sheaf `F` on `X` is a tame local system if it becomes constant after pullback along a
surjective curve-tested tame finite étale covering `f : Y ⟶ X`. -/
def IsTameLocalSystem [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology A) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsTameFiniteEtaleCover f ∧ Surjective f ∧
      ((f.smallEtalePullback A).obj F).IsConstant Y.smallEtaleTopology

theorem isTameLocalSystem_iff [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology A) :
    IsTameLocalSystem F ↔
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
        IsTameFiniteEtaleCover f ∧ Surjective f ∧
          ((f.smallEtalePullback A).obj F).IsConstant Y.smallEtaleTopology := Iff.rfl

section TameLocalSystemLemmas

variable [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
  [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]

theorem IsTameLocalSystem.hasFiniteMonodromy {X : Scheme.{u}}
    {F : Sheaf X.smallEtaleTopology A} (hF : IsTameLocalSystem F) :
    HasFiniteMonodromy F := by
  obtain ⟨Y, f, ⟨hfin, het, _⟩, hsurj, hconst⟩ := hF
  exact ⟨Y, f, hfin, het, hsurj, hconst⟩

theorem isTameLocalSystem_of_isConstant {X : Scheme.{u}}
    {F : Sheaf X.smallEtaleTopology A} (hF : F.IsConstant X.smallEtaleTopology) :
    IsTameLocalSystem F :=
  ⟨X, 𝟙 X, isTameFiniteEtaleCover_id X, inferInstance, isConstant_smallEtalePullback (𝟙 X) hF⟩

theorem IsTameLocalSystem.of_iso {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology A} (hF : IsTameLocalSystem F) (e : F ≅ G) :
    IsTameLocalSystem G := by
  obtain ⟨Y, f, htame, hsurj, hconst⟩ := hF
  exact ⟨Y, f, htame, hsurj,
    @Sheaf.isConstant_congr _ _ _ _ _ _ _ _ ((f.smallEtalePullback A).mapIso e) hconst⟩

/-- Tame local systems are stable under arbitrary scheme pullback. -/
theorem IsTameLocalSystem.pullback {Z X : Scheme.{u}} (g : Z ⟶ X)
    {F : Sheaf X.smallEtaleTopology A} (hF : IsTameLocalSystem F) :
    IsTameLocalSystem ((g.smallEtalePullback A).obj F) := by
  obtain ⟨Y, f, htame, hsurj, hconst⟩ := hF
  refine ⟨Limits.pullback f g, Limits.pullback.snd f g, htame.baseChange g, inferInstance, ?_⟩
  have h1 : (((Limits.pullback.fst f g).smallEtalePullback A).obj
      ((f.smallEtalePullback A).obj F)).IsConstant (Limits.pullback f g).smallEtaleTopology :=
    isConstant_smallEtalePullback (Limits.pullback.fst f g) hconst
  have e1 : ((Limits.pullback.fst f g ≫ f).smallEtalePullback A).obj F ≅
      ((Limits.pullback.fst f g).smallEtalePullback A).obj ((f.smallEtalePullback A).obj F) :=
    (smallEtalePullbackCompIso A (Limits.pullback.fst f g) f).app F
  have e2 : ((Limits.pullback.snd f g ≫ g).smallEtalePullback A).obj F ≅
      ((Limits.pullback.snd f g).smallEtalePullback A).obj ((g.smallEtalePullback A).obj F) :=
    (smallEtalePullbackCompIso A (Limits.pullback.snd f g) g).app F
  have h2 : (((Limits.pullback.fst f g ≫ f).smallEtalePullback A).obj F).IsConstant
      (Limits.pullback f g).smallEtaleTopology :=
    @Sheaf.isConstant_congr _ _ _ _ _ _ _ _ e1.symm h1
  rw [Limits.pullback.condition] at h2
  exact @Sheaf.isConstant_congr _ _ _ _ _ _ _ _ e2 h2

end TameLocalSystemLemmas

/-- Pulling back a representable small étale sheaf `X.smallEtaleTopology.yoneda.obj U` along
`g : Y ⟶ X` yields the representable sheaf of the base change `g.smallEtaleBaseChange.obj U`. -/
noncomputable def smallEtalePullbackYonedaIso {Y X : Scheme.{u}} (g : Y ⟶ X) (U : X.Etale) :
    (g.smallEtalePullback (Type u)).obj (X.smallEtaleTopology.yoneda.obj U) ≅
      Y.smallEtaleTopology.yoneda.obj (g.smallEtaleBaseChange.obj U) := by
  let F₁ := (g.smallEtalePullback (Type u)).obj (X.smallEtaleTopology.yoneda.obj U)
  let F₂ := Y.smallEtaleTopology.yoneda.obj (g.smallEtaleBaseChange.obj U)
  let eHom (G : Sheaf Y.smallEtaleTopology (Type u)) : (F₁ ⟶ G) ≃ (F₂ ⟶ G) :=
    ((g.smallEtaleAdjunction (Type u)).homEquiv _ G).trans <|
      (X.smallEtaleTopology.yonedaEquiv).trans <|
        (Y.smallEtaleTopology.yonedaEquiv (X := g.smallEtaleBaseChange.obj U) (F := G)).symm
  refine Coyoneda.ext F₁ F₂ (fun {G} f ↦ eHom G f) (fun {G} f ↦ (eHom G).symm f)
    (fun f ↦ (eHom _).symm_apply_apply f) (fun f ↦ (eHom _).apply_symm_apply f)
    fun {G H} α φ ↦ ?_
  apply (eHom H).injective
  rw [Equiv.apply_symm_apply]
  apply (Y.smallEtaleTopology.yonedaEquiv).injective
  have hα : X.smallEtaleTopology.yonedaEquiv
      ((g.smallEtaleAdjunction (Type u)).homEquiv _ G ((eHom G).symm α)) =
      Y.smallEtaleTopology.yonedaEquiv α := by
    have h1 : Y.smallEtaleTopology.yonedaEquiv.symm
        (X.smallEtaleTopology.yonedaEquiv
          ((g.smallEtaleAdjunction (Type u)).homEquiv _ G ((eHom G).symm α))) = α :=
      (eHom G).apply_symm_apply α
    exact (Equiv.symm_apply_eq Y.smallEtaleTopology.yonedaEquiv).mp h1
  have hlhs : Y.smallEtaleTopology.yonedaEquiv (eHom H ((eHom G).symm α ≫ φ)) =
      X.smallEtaleTopology.yonedaEquiv
        ((g.smallEtaleAdjunction (Type u)).homEquiv _ H ((eHom G).symm α ≫ φ)) := by
    change Y.smallEtaleTopology.yonedaEquiv (Y.smallEtaleTopology.yonedaEquiv.symm _) = _
    exact Y.smallEtaleTopology.yonedaEquiv.apply_symm_apply _
  rw [hlhs, Adjunction.homEquiv_naturality_right, GrothendieckTopology.yonedaEquiv_comp,
    GrothendieckTopology.yonedaEquiv_comp, hα]
  rfl

/-- `Spec (ι → R) ⟶ Spec R` is étale for any finite index type `ι`. -/
theorem etale_specMap_piConst {R : Type u} [CommRing R] {ι : Type u} [Finite ι] :
    Etale (Spec.map (CommRingCat.ofHom (Pi.constRingHom ι R))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- For a finite index type `ι : Type u` and an affine scheme `X = Spec R`, the representable small
étale sheaf of the trivial cover `Spec (ι → R) ⟶ Spec R` is isomorphic to the constant sheaf with
value `ι`. -/
noncomputable def yonedaSpecPiIsoConstantSheaf {R : Type u} [CommRing R] {ι : Type u}
    [Finite ι] :
    have : Etale (Spec.map (CommRingCat.ofHom (Pi.constRingHom ι R))) := etale_specMap_piConst
    (Spec (.of R)).smallEtaleTopology.yoneda.obj
        (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (Pi.constRingHom ι R)))) ≅
      (constantSheaf (Spec (.of R)).smallEtaleTopology (Type u)).obj ι := by
  have : Etale (Spec.map (CommRingCat.ofHom (Pi.constRingHom ι R))) := etale_specMap_piConst
  let X := Spec (.of R)
  let TX : X.Etale := Scheme.Etale.mk (𝟙 X)
  let W : X.Etale := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (Pi.constRingHom ι R)))
  let inj : ∀ i : ι, TX ⟶ W := fun i ↦
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι ↦ R) i)))
      (by
        change Spec.map _ ≫ Spec.map _ = 𝟙 X
        rw [← Spec.map_comp, ← Spec.map_id]
        rfl)
  let c : Cofan (fun _ : ι ↦ TX) := Cofan.mk W inj
  have hcov : Sieve.ofArrows _ c.inj ∈ X.smallEtaleTopology c.pt := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext p; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have hsurj :
        Function.Surjective (AlgebraicGeometry.sigmaSpec fun _ : ι ↦ CommRingCat.of R) :=
      (TopCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨q, rfl⟩ := hsurj p
    obtain ⟨i, q₀, rfl⟩ :=
      (AlgebraicGeometry.sigmaOpenCover (fun _ : ι ↦ Spec (.of R))).exists_eq q
    let i' : ι := i
    let q₀' : Spec (.of R) := q₀
    refine ⟨i', q₀', ?_⟩
    have hι := AlgebraicGeometry.ι_sigmaSpec (fun _ : ι ↦ CommRingCat.of R) i'
    have hpt := congrArg (fun φ ↦ φ q₀') hι
    exact hpt.symm
  have : ∀ i : ι, Mono (c.inj i) := fun i ↦ by
    have : Mono (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι ↦ R) i))) :=
      inferInstance
    exact Functor.mono_of_mono_map (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X) this
  have hempty : ∀ Y : X.Etale, IsInitial Y → ⊥ ∈ X.smallEtaleTopology Y := fun Y hY ↦ by
    have hbot : (⊥ : Sieve Y) =
        Sieve.ofArrows (fun _ : PEmpty.{1} ↦ Y) (fun i ↦ PEmpty.elim i) := by
      ext Z f; simp only [Sieve.bot_apply, false_iff, Sieve.ofArrows, Sieve.generate_apply]
      rintro ⟨_, _, _, ⟨i⟩, _⟩; exact PEmpty.elim i
    rw [hbot, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    have hem : IsEmpty Y.left := by
      let Y₀ : X.Etale := Scheme.Etale.mk (Scheme.emptyTo X)
      have hY₀ : IsInitial Y₀ :=
        { desc s := MorphismProperty.Over.homMk (Scheme.emptyTo s.pt.left)
            (AlgebraicGeometry.emptyIsInitial.hom_ext _ _)
          fac _ j := PEmpty.elim j.as
          uniq _ _ _ := by
            apply (Scheme.Etale.forget X).map_injective; apply CategoryTheory.Over.OverMorphism.ext
            exact AlgebraicGeometry.emptyIsInitial.hom_ext _ _ }
      let eY : Y ≅ Y₀ := hY.uniqueUpToIso hY₀
      let eSch : Y.left ≅ (∅ : Scheme.{u}) :=
        (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X).mapIso eY
      exact eSch.schemeIsoToHomeo.isEmpty
    ext y; exact hem.elim y
  have hdisj : ∀ {i j : ι}, i ≠ j → ∀ {Y : X.Etale} (a : Y ⟶ TX) (b : Y ⟶ TX),
      a ≫ c.inj i = b ≫ c.inj j → Nonempty (IsInitial Y) := by
    intro i j hij Y a b hab
    have hem : IsEmpty Y.left := by
      refine ⟨fun y ↦ ?_⟩
      have hpt : (a ≫ c.inj i).left y = (b ≫ c.inj j).left y :=
        congrArg (fun f ↦ f.left y) hab
      have hli : (a ≫ c.inj i).left y =
          Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι ↦ R) i)) (a.left y) := rfl
      have hlj : (b ≫ c.inj j).left y =
          Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι ↦ R) j)) (b.left y) := rfl
      rw [hli, hlj] at hpt
      classical
      let eᵢ : ι → R := Function.update 0 i 1
      have hmem1 : eᵢ ∈ ((Spec.map (CommRingCat.ofHom
          (Pi.evalRingHom (fun _ : ι ↦ R) j)) (b.left y)).asIdeal) := by
        change Pi.evalRingHom (fun _ : ι ↦ R) j eᵢ ∈ (b.left y).asIdeal
        simp [eᵢ, hij.symm]
      rw [← hpt] at hmem1
      have hmem2 : (1 : R) ∈ (a.left y).asIdeal := by
        change Pi.evalRingHom (fun _ : ι ↦ R) i eᵢ ∈ (a.left y).asIdeal at hmem1
        simpa [eᵢ] using hmem1
      exact (a.left y).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem2)
    refine ⟨{ desc := fun s ↦ MorphismProperty.Over.homMk
                ((AlgebraicGeometry.isInitialOfIsEmpty (X := Y.left)).to s.pt.left)
                ((AlgebraicGeometry.isInitialOfIsEmpty (X := Y.left)).hom_ext _ _)
              fac := fun _ k ↦ PEmpty.elim k.as
              uniq := fun _ _ _ ↦ by
                apply (Scheme.Etale.forget X).map_injective
                apply CategoryTheory.Over.OverMorphism.ext
                exact (AlgebraicGeometry.isInitialOfIsEmpty (X := Y.left)).hom_ext _ _ }⟩
  have hcolimY : IsColimit (Cofan.mk (X.smallEtaleTopology.yoneda.obj W)
      fun i : ι ↦ X.smallEtaleTopology.yoneda.map (c.inj i)) :=
    X.smallEtaleTopology.isColimitCofanMkYoneda (fun _ : ι ↦ TX) (c := c) hcov hempty hdisj
  have hTX : IsTerminal TX :=
    IsTerminal.isTerminalOfObj (Scheme.Etale.forget X) _ CategoryTheory.Over.mkIdTerminal
  let constF := constantSheaf X.smallEtaleTopology (Type u)
  let eUnitHom (G : Sheaf X.smallEtaleTopology (Type u)) :
      (constF.obj PUnit.{u + 1} ⟶ G) ≃ (X.smallEtaleTopology.yoneda.obj TX ⟶ G) :=
    ((constantSheafAdj X.smallEtaleTopology (Type u) hTX).homEquiv PUnit G).trans <|
      (TypeCat.homEquiv (X := PUnit.{u + 1}) (Y := G.obj.obj (op TX))).trans <|
        (Equiv.punitArrowEquiv (G.obj.obj (op TX))).trans <|
          (X.smallEtaleTopology.yonedaEquiv (X := TX) (F := G)).symm
  have hconst_unit : constF.obj PUnit.{u + 1} ≅ X.smallEtaleTopology.yoneda.obj TX := by
    refine Coyoneda.ext _ _ (fun f ↦ eUnitHom _ f) (fun f ↦ (eUnitHom _).symm f)
      (fun f ↦ (eUnitHom _).symm_apply_apply f) (fun f ↦ (eUnitHom _).apply_symm_apply f)
      fun {G H} α φ ↦ ?_
    apply (eUnitHom H).injective
    rw [Equiv.apply_symm_apply]
    apply (X.smallEtaleTopology.yonedaEquiv).injective
    dsimp only [eUnitHom]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right, GrothendieckTopology.yonedaEquiv_comp]
    have hα : (Equiv.punitArrowEquiv (G.obj.obj (op TX)))
        (TypeCat.homEquiv ((constantSheafAdj X.smallEtaleTopology (Type u) hTX).homEquiv PUnit G
          ((eUnitHom G).symm α))) = X.smallEtaleTopology.yonedaEquiv α := by
      simp [eUnitHom]
    rw [← hα]; rfl
  let cSet : Cofan (fun _ : ι ↦ PUnit.{u + 1}) := Cofan.mk ι fun i ↦ TypeCat.ofHom fun _ ↦ i
  have hcSet : IsColimit cSet :=
    Cofan.IsColimit.mk cSet (fun s ↦ TypeCat.ofHom fun i ↦ s.inj i PUnit.unit)
      (fun _ _ ↦ by ext ⟨⟩; rfl)
      (fun s m hm ↦ by
        ext i; exact congrArg (fun f : PUnit.{u + 1} ⟶ s.pt ↦ f PUnit.unit) (hm i))
  have hcolimC : IsColimit (constF.mapCocone cSet) := isColimitOfPreserves constF hcSet
  let cC : Cofan (fun _ : ι ↦ X.smallEtaleTopology.yoneda.obj TX) :=
    Cofan.mk (constF.obj ι) fun i ↦ hconst_unit.inv ≫ constF.map (cSet.inj i)
  have hcC : IsColimit cC := by
    let eDiag : Discrete.functor (fun _ : ι ↦ PUnit.{u + 1}) ⋙ constF ≅
        Discrete.functor (fun _ : ι ↦ X.smallEtaleTopology.yoneda.obj TX) :=
      Discrete.natIso fun _ ↦ hconst_unit
    exact IsColimit.ofIsoColimit
      ((IsColimit.precomposeInvEquiv eDiag (constF.mapCocone cSet)).symm hcolimC)
      (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by simp [cC, eDiag]; rfl)
  exact IsColimit.coconePointUniqueUpToIso hcolimY hcC

end TameLocalSystems

/-! ### 3. Split-Torus Kummer Multi-Power Isogenies and Wild Artin–Schreier Contrast -/

section SplitTorusKummer

/-- The coordinate ring `k[Multiplicative (Fin n →₀ ℤ)]` of the rank-`n` split torus `𝔾ₘⁿ`. -/
abbrev splitTorusRing (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  MonoidAlgebra k (Multiplicative (Fin n →₀ ℤ))

/-- The rank-`n` split torus `𝔾ₘⁿ = Spec(k[Multiplicative (Fin n →₀ ℤ)])`. -/
noncomputable abbrev splitTorusScheme (k : Type u) [CommRing k] (n : ℕ) : Scheme.{u} :=
  Spec (.of (splitTorusRing k n))

private noncomputable def torusExponentAddHom {n : ℕ} (e : Fin n → ℕ) :
    (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ) where
  toFun x := Finsupp.equivFunOnFinite.symm fun i ↦ (e i : ℤ) * x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]

/-- The multiplicative lattice scaling endomorphism of `Multiplicative (Fin n →₀ ℤ)` raising the
`i`-th coordinate to the `e i`-th power. -/
noncomputable def torusExponentMulHom {n : ℕ} (e : Fin n → ℕ) :
    Multiplicative (Fin n →₀ ℤ) →* Multiplicative (Fin n →₀ ℤ) :=
  AddMonoidHom.toMultiplicative (torusExponentAddHom e)

@[simp]
theorem torusExponentMulHom_toAdd_apply {n : ℕ} (e : Fin n → ℕ)
    (x : Multiplicative (Fin n →₀ ℤ)) (i : Fin n) :
    Multiplicative.toAdd (torusExponentMulHom e x) i = (e i : ℤ) * Multiplicative.toAdd x i := by
  rfl

private lemma torusExponentMulHom_comp {n : ℕ} (e₁ e₂ : Fin n → ℕ) :
    (torusExponentMulHom e₁).comp (torusExponentMulHom e₂) =
      torusExponentMulHom (fun i ↦ e₁ i * e₂ i) := by
  apply MonoidHom.ext; intro x; apply Multiplicative.toAdd.injective; ext i
  change (e₁ i : ℤ) * ((e₂ i : ℤ) * Multiplicative.toAdd x i) =
    ((e₁ i * e₂ i : ℕ) : ℤ) * Multiplicative.toAdd x i
  push_cast; ring

private lemma torusExponentMulHom_one (n : ℕ) :
    torusExponentMulHom (fun _ : Fin n ↦ 1) = MonoidHom.id _ := by
  apply MonoidHom.ext; intro x; apply Multiplicative.toAdd.injective; ext i
  change ((1 : ℕ) : ℤ) * Multiplicative.toAdd x i = Multiplicative.toAdd x i
  simp

/-- The `k`-algebra endomorphism of `splitTorusRing k n` raising the `i`-th torus coordinate
to the `e i`-th power. -/
noncomputable def torusMultiPowAlgHom (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ) :
    splitTorusRing k n →ₐ[k] splitTorusRing k n :=
  MonoidAlgebra.mapDomainAlgHom k k (torusExponentMulHom e)

theorem torusMultiPowAlgHom_def (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ) :
    torusMultiPowAlgHom k e = MonoidAlgebra.mapDomainAlgHom k k (torusExponentMulHom e) := by
  rfl

@[simp]
theorem torusMultiPowAlgHom_single (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ)
    (i : Fin n) :
    torusMultiPowAlgHom k e
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)) =
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)) ^ (e i) := by
  rw [torusMultiPowAlgHom, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  have hexp : torusExponentMulHom e (Multiplicative.ofAdd (Finsupp.single i 1)) =
      (Multiplicative.ofAdd (Finsupp.single i 1)) ^ (e i) := by
    apply Multiplicative.toAdd.injective; ext j
    change (e j : ℤ) * Finsupp.single i (1 : ℤ) j = (e i • Finsupp.single i (1 : ℤ)) j
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [hexp, MonoidAlgebra.single_pow, one_pow]

theorem torusMultiPowAlgHom_comp (k : Type u) [CommRing k] {n : ℕ} (e₁ e₂ : Fin n → ℕ) :
    (torusMultiPowAlgHom k e₁).comp (torusMultiPowAlgHom k e₂) =
      torusMultiPowAlgHom k (fun i ↦ e₁ i * e₂ i) := by
  rw [torusMultiPowAlgHom, torusMultiPowAlgHom, torusMultiPowAlgHom,
    ← MonoidAlgebra.mapDomainAlgHom_comp, torusExponentMulHom_comp]

@[simp]
theorem torusMultiPowAlgHom_one (k : Type u) [CommRing k] (n : ℕ) :
    torusMultiPowAlgHom k (fun _ : Fin n ↦ 1) = AlgHom.id k (splitTorusRing k n) := by
  rw [torusMultiPowAlgHom, torusExponentMulHom_one, MonoidAlgebra.mapDomainAlgHom_id]

/-- The multi-power Kummer isogeny `[e] : 𝔾ₘⁿ ⟶ 𝔾ₘⁿ` sending
`(t₁, ..., tₙ) ↦ (t₁^{e₁}, ..., tₙ^{eₙ})`. -/
noncomputable def torusMultiPowIsogeny (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ) :
    splitTorusScheme k n ⟶ splitTorusScheme k n :=
  Spec.map (CommRingCat.ofHom (torusMultiPowAlgHom k e).toRingHom)

theorem torusMultiPowIsogeny_def (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ) :
    torusMultiPowIsogeny k e =
      Spec.map (CommRingCat.ofHom (torusMultiPowAlgHom k e).toRingHom) := by
  rfl

/-- The diagonal `m`-th power Kummer isogeny `[m] : 𝔾ₘⁿ ⟶ 𝔾ₘⁿ`. -/
noncomputable def torusPowIsogeny (k : Type u) [CommRing k] (n m : ℕ) :
    splitTorusScheme k n ⟶ splitTorusScheme k n :=
  torusMultiPowIsogeny k (fun _ : Fin n ↦ m)

theorem torusPowIsogeny_def (k : Type u) [CommRing k] (n m : ℕ) :
    torusPowIsogeny k n m = torusMultiPowIsogeny k (fun _ : Fin n ↦ m) := by rfl

theorem torusMultiPowIsogeny_comp (k : Type u) [CommRing k] {n : ℕ} (e₁ e₂ : Fin n → ℕ) :
    torusMultiPowIsogeny k e₁ ≫ torusMultiPowIsogeny k e₂ =
      torusMultiPowIsogeny k (fun i ↦ e₁ i * e₂ i) := by
  rw [torusMultiPowIsogeny, torusMultiPowIsogeny, torusMultiPowIsogeny, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (torusMultiPowAlgHom_comp k e₁ e₂)

@[simp]
theorem torusMultiPowIsogeny_one (k : Type u) [CommRing k] (n : ℕ) :
    torusMultiPowIsogeny k (fun _ : Fin n ↦ 1) = 𝟙 (splitTorusScheme k n) := by
  rw [torusMultiPowIsogeny, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (torusMultiPowAlgHom_one k n)

/-- Factorization of the uniform power isogeny `[∏ i, e i]` through `[e]`:
`[∏ i, e i] = [c] ≫ [e]` where `c i = ∏ j ≠ i, e j`. -/
theorem torusPowIsogeny_factorization (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ) :
    torusPowIsogeny k n (∏ i, e i) =
      torusMultiPowIsogeny k (fun i ↦ ∏ j ∈ Finset.univ.erase i, e j) ≫
        torusMultiPowIsogeny k e := by
  rw [torusMultiPowIsogeny_comp, torusPowIsogeny]
  congr 1; ext i
  rw [mul_comm, Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]

/-- On `A`-valued points via `TauCeti.SplitTorus.pointsMulEquiv`, precomposition with
`torusMultiPowAlgHom k e` raises each coordinate unit `t i` to the `e i`-th power. -/
theorem torusMultiPowAlgHom_pointsMulEquiv {k : Type u} [CommRing k] {A : Type v} [CommRing A]
    [Algebra k A] {n : ℕ} (e : Fin n → ℕ)
    (x : WithConv (splitTorusRing k n →ₐ[k] A)) :
    TauCeti.SplitTorus.pointsMulEquiv
        (WithConv.toConv (x.ofConv.comp (torusMultiPowAlgHom k e))) =
      fun i ↦ (TauCeti.SplitTorus.pointsMulEquiv x i) ^ (e i) := by
  funext i; apply Units.ext
  rw [TauCeti.SplitTorus.pointsMulEquiv_apply_coe, WithConv.ofConv_toConv, AlgHom.comp_apply,
    torusMultiPowAlgHom_single, map_pow, Units.val_pow_eq_pow_val,
    TauCeti.SplitTorus.pointsMulEquiv_apply_coe]

private def singleCoordExp {n : ℕ} (i : Fin n) (m : ℕ) : Fin n → ℕ :=
  Function.update (fun _ ↦ 1) i m

private lemma singleCoord_induction_step (k : Type u) [CommRing k] {n : ℕ} (e : Fin n → ℕ)
    {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    (torusMultiPowAlgHom k (fun i ↦ if i ∈ Finset.cons a s ha then e i else 1)).toRingHom =
      (torusMultiPowAlgHom k (singleCoordExp a (e a))).toRingHom.comp
        (torusMultiPowAlgHom k (fun i ↦ if i ∈ s then e i else 1)).toRingHom := by
  have h := torusMultiPowAlgHom_comp k (singleCoordExp a (e a))
    (fun i ↦ if i ∈ s then e i else 1)
  have hf : (fun i ↦ singleCoordExp a (e a) i * (if i ∈ s then e i else 1)) =
      fun i ↦ if i ∈ Finset.cons a s ha then e i else 1 := by
    ext i
    by_cases hia : i = a
    · subst hia; simp [singleCoordExp, ha]
    · simp [singleCoordExp, hia]
  rw [hf] at h
  exact congrArg AlgHom.toRingHom h.symm

/-- Type-level target ring wrapper for `torusMultiPowAlgHom k (singleCoordExp i m)` so that the
`splitTorusRing k n`-algebra structure never collides with `Algebra.id (splitTorusRing k n)`. -/
private def TorusTarget (k : Type u) [CommRing k] {n : ℕ} (_i : Fin n) (_m : ℕ) : Type u :=
  splitTorusRing k n

private noncomputable instance instCommRingTorusTarget (k : Type u) [CommRing k] {n : ℕ}
    (i : Fin n) (m : ℕ) : CommRing (TorusTarget k i m) :=
  inferInstanceAs (CommRing (splitTorusRing k n))

private noncomputable instance instAlgebraTorusTarget (k : Type u) [CommRing k] {n : ℕ}
    (i : Fin n) (m : ℕ) : Algebra (splitTorusRing k n) (TorusTarget k i m) :=
  (torusMultiPowAlgHom k (singleCoordExp i m)).toRingHom.toAlgebra

private lemma single_neg_mul_single_one (k : Type u) [CommRing k] {n : ℕ} (j : Fin n) :
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j (-1 : ℤ))) (1 : k)) *
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ))) (1 : k)) = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← Finsupp.single_add, neg_add_cancel,
    Finsupp.single_zero, ofAdd_zero, MonoidAlgebra.one_def]

private noncomputable def singleCoordStandardTameEquiv (k : Type u) [CommRing k] {n : ℕ}
    (i : Fin n) (m : ℕ) (hm : 0 < m) :
    TauCeti.standardTameCover (splitTorusRing k n)
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)) m
      ≃ₐ[splitTorusRing k n] TorusTarget k i m := by
  let ti : splitTorusRing k n :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)
  let tiInv : splitTorusRing k n :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (-1))) (1 : k)
  let tiT : TorusTarget k i m := ti
  let A := TauCeti.standardTameCover (splitTorusRing k n) ti m
  have hroot : tiT ^ m = algebraMap (splitTorusRing k n) (TorusTarget k i m) ti := by
    change ti ^ m = torusMultiPowAlgHom k (singleCoordExp i m) ti
    rw [torusMultiPowAlgHom_single]
    simp [singleCoordExp, ti]
  let fwd : A →ₐ[splitTorusRing k n] TorusTarget k i m :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId (splitTorusRing k n) (TorusTarget k i m)) tiT (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change tiT ^ m - algebraMap (splitTorusRing k n) (TorusTarget k i m) ti = 0
      rw [hroot, sub_self])
  let x : A := AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C ti)
  have hti_pow : x ^ m = AdjoinRoot.of _ ti := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ m - Polynomial.C ti)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  let xInv : A := AdjoinRoot.of _ tiInv * x ^ (m - 1)
  have hx_mul : x * xInv = 1 := by
    have hpow : x * x ^ (m - 1) = AdjoinRoot.of _ ti := by
      rw [← pow_succ', Nat.sub_add_cancel hm, hti_pow]
    calc x * xInv = AdjoinRoot.of _ tiInv * (x * x ^ (m - 1)) := by ring
      _ = AdjoinRoot.of _ tiInv * AdjoinRoot.of _ ti := by rw [hpow]
      _ = AdjoinRoot.of _ (tiInv * ti) := (map_mul _ _ _).symm
      _ = AdjoinRoot.of _ 1 := by rw [single_neg_mul_single_one]
      _ = 1 := map_one _
  let ux : Aˣ := Units.mkOfMulEqOne x xInv hx_mul
  let genUnit : Fin n → Aˣ := fun j ↦
    if hji : j = i then ux else
      Units.mkOfMulEqOne
        (AdjoinRoot.of _
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) (1 : k)))
        (AdjoinRoot.of _
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j (-1))) (1 : k)))
        (by rw [← map_mul, mul_comm, single_neg_mul_single_one, map_one])
  let bwdK : splitTorusRing k n →ₐ[k] A :=
    (TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := A)).symm genUnit |>.ofConv
  have hbwd_single (j : Fin n) :
      bwdK (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) (1 : k)) =
        (genUnit j : A) :=
    TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single genUnit j
  have hbwd_comm : bwdK.comp (torusMultiPowAlgHom k (singleCoordExp i m)) =
      (Algebra.ofId (splitTorusRing k n) A).restrictScalars k := by
    have hconv : WithConv.toConv (bwdK.comp (torusMultiPowAlgHom k (singleCoordExp i m))) =
        WithConv.toConv ((Algebra.ofId (splitTorusRing k n) A).restrictScalars k) := by
      apply (TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := A)).injective
      funext j; apply Units.ext
      rw [TauCeti.SplitTorus.pointsMulEquiv_apply_coe, TauCeti.SplitTorus.pointsMulEquiv_apply_coe,
        WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply,
        torusMultiPowAlgHom_single, map_pow, hbwd_single]
      by_cases hji : j = i
      · subst hji; simp [singleCoordExp, genUnit, ux, x, hti_pow]; rfl
      · simp [singleCoordExp, hji, genUnit]; rfl
    exact congrArg WithConv.ofConv hconv
  let bwd : TorusTarget k i m →ₐ[splitTorusRing k n] A :=
    { bwdK.toRingHom with
      commutes' := fun r ↦ by
        change bwdK (torusMultiPowAlgHom k (singleCoordExp i m) r) =
          algebraMap (splitTorusRing k n) A r
        simpa [AlgHom.comp_apply] using congrFun (congrArg DFunLike.coe hbwd_comm) r }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · let fwdK : A →ₐ[k] splitTorusRing k n :=
      { fwd.toRingHom with
        commutes' := fun c ↦ by
          change fwd (AdjoinRoot.of _ (algebraMap k (splitTorusRing k n) c)) =
            algebraMap k (splitTorusRing k n) c
          rw [← AdjoinRoot.algebraMap_eq, fwd.commutes]
          change torusMultiPowAlgHom k (singleCoordExp i m) (algebraMap k _ c) = _
          exact AlgHom.commutes _ c }
    have hk : fwdK.comp bwdK = AlgHom.id k (splitTorusRing k n) := by
      have hconv : WithConv.toConv (fwdK.comp bwdK) =
          WithConv.toConv (AlgHom.id k (splitTorusRing k n)) := by
        apply (TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := splitTorusRing k n)).injective
        funext j; apply Units.ext
        rw [TauCeti.SplitTorus.pointsMulEquiv_apply_coe,
          TauCeti.SplitTorus.pointsMulEquiv_apply_coe, WithConv.ofConv_toConv,
          WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply]
        change fwd (bwdK
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) (1 : k))) = _
        rw [hbwd_single]
        by_cases hji : j = i
        · subst hji
          simp only [genUnit, dite_true, ux, Units.val_mkOfMulEqOne]
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
        · simp only [genUnit, hji, dite_false, Units.val_mkOfMulEqOne]
          rw [← AdjoinRoot.algebraMap_eq, fwd.commutes]
          change torusMultiPowAlgHom k (singleCoordExp i m)
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) (1 : k)) = _
          rw [torusMultiPowAlgHom_single]; simp [singleCoordExp, hji]
      exact congrArg WithConv.ofConv hconv
    ext r; exact congrFun (congrArg DFunLike.coe hk) r
  · apply AdjoinRoot.algHom_ext
    change bwdK (fwd x) = x
    have hfx : fwd x = tiT := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hfx, hbwd_single]; simp [genUnit, ux, x]

/-- For positive exponents `∀ i, 0 < e i`, the ring homomorphism `torusMultiPowAlgHom k e` is
finite. -/
theorem finite_torusMultiPowAlgHom (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i) :
    (torusMultiPowAlgHom k e).toRingHom.Finite := by
  have hgen : ∀ s : Finset (Fin n),
      (torusMultiPowAlgHom k (fun i ↦ if i ∈ s then e i else 1)).toRingHom.Finite := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have : (fun i : Fin n ↦ if i ∈ (∅ : Finset (Fin n)) then e i else 1) = fun _ ↦ 1 := rfl
      rw [this, torusMultiPowAlgHom_one]
      exact RingHom.Finite.id _
    | cons a s ha ih =>
      rw [singleCoord_induction_step k e ha]
      refine RingHom.Finite.comp ?_ ih
      have : NeZero (e a) := ⟨Nat.ne_of_gt (he a)⟩
      have : Module.Finite (splitTorusRing k n) (TorusTarget k a (e a)) :=
        Module.Finite.equiv (singleCoordStandardTameEquiv k a (e a) (he a)).toLinearEquiv
      exact RingHom.finite_algebraMap.mpr this
  simpa using hgen Finset.univ

/-- For positive exponents `∀ i, 0 < e i`, the multi-power isogeny `torusMultiPowIsogeny k e`
is a finite morphism of schemes. -/
theorem isFinite_torusMultiPowIsogeny (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i) :
    IsFinite (torusMultiPowIsogeny k e) := by
  rw [torusMultiPowIsogeny, IsFinite.SpecMap_iff]
  exact finite_torusMultiPowAlgHom k he

/-- For positive exponents invertible in `k`, the ring homomorphism `torusMultiPowAlgHom k e` is
étale. -/
theorem etale_torusMultiPowAlgHom (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i ∧ IsUnit ((e i : ℕ) : k)) :
    (torusMultiPowAlgHom k e).toRingHom.Etale := by
  have hgen : ∀ s : Finset (Fin n),
      (torusMultiPowAlgHom k (fun i ↦ if i ∈ s then e i else 1)).toRingHom.Etale := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have : (fun i : Fin n ↦ if i ∈ (∅ : Finset (Fin n)) then e i else 1) = fun _ ↦ 1 := rfl
      rw [this, torusMultiPowAlgHom_one]
      exact RingHom.Etale.containsIdentities _
    | cons a s ha ih =>
      rw [singleCoord_induction_step k e ha]
      refine RingHom.Etale.stableUnderComposition _ _ ih ?_
      let ti : splitTorusRing k n :=
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single a 1)) (1 : k)
      let tiInv : splitTorusRing k n :=
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single a (-1))) (1 : k)
      have hunit_t : IsUnit ti :=
        (Units.mkOfMulEqOne ti tiInv (by
          rw [mul_comm]; exact single_neg_mul_single_one k a)).isUnit
      have hunit_e : IsUnit ((e a : ℕ) : splitTorusRing k n) := by
        simpa using (he a).2.map (algebraMap k (splitTorusRing k n))
      have : Algebra.Etale (splitTorusRing k n)
          (TauCeti.standardTameCover (splitTorusRing k n) ti (e a)) :=
        TauCeti.standardTameCover_etale hunit_t hunit_e
      have : Algebra.Etale (splitTorusRing k n) (TorusTarget k a (e a)) :=
        Algebra.Etale.of_equiv (singleCoordStandardTameEquiv k a (e a) (he a).1)
      exact RingHom.etale_algebraMap.mpr this
  simpa using hgen Finset.univ

/-- For positive exponents invertible in `k`, the multi-power isogeny `torusMultiPowIsogeny k e`
is an étale morphism of schemes. -/
theorem etale_torusMultiPowIsogeny (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i ∧ IsUnit ((e i : ℕ) : k)) :
    Etale (torusMultiPowIsogeny k e) := by
  rw [torusMultiPowIsogeny, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact etale_torusMultiPowAlgHom k he

/-- The `i`-th coordinate unit `X_i` in the coordinate ring `splitTorusRing k n` of `𝔾ₘⁿ`. -/
@[expose] noncomputable def torusCoordUnit (k : Type u) [CommRing k] {n : ℕ} (i : Fin n) :
    (splitTorusRing k n)ˣ :=
  Units.mkOfMulEqOne
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : k))
    (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (-1 : ℤ))) (1 : k))
    (by
      rw [MonoidAlgebra.single_mul_single, _root_.one_mul, ← ofAdd_add, ← Finsupp.single_add,
        add_neg_cancel, Finsupp.single_zero, ofAdd_zero, MonoidAlgebra.one_def])

@[simp]
theorem coe_torusCoordUnit (k : Type u) [CommRing k] {n : ℕ} (i : Fin n) :
    (torusCoordUnit k i : splitTorusRing k n) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : k) := rfl

/-- Two `k`-algebra homomorphisms out of `splitTorusRing k n` agree if they agree on all coordinate
units `torusCoordUnit k i`. -/
theorem splitTorusAlgHom_ext {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
    {n : ℕ} {f g : splitTorusRing k n →ₐ[k] A}
    (h : ∀ i : Fin n, f (torusCoordUnit k i : splitTorusRing k n) = g (torusCoordUnit k i)) :
    f = g :=
  congrArg WithConv.ofConv <| (TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := A)).injective <| by
    funext i; apply Units.ext
    simpa [TauCeti.SplitTorus.pointsMulEquiv_apply_coe, coe_torusCoordUnit] using h i

/-- For `∀ i, 0 < e i`, `torusMultiPowAlgHom k e` is injective over any commutative ring `k`. -/
theorem injective_torusMultiPowAlgHom (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i) : Function.Injective (torusMultiPowAlgHom k e) := by
  rw [torusMultiPowAlgHom_def]
  refine MonoidAlgebra.mapDomain_injective fun x y hxy ↦ ?_
  apply Multiplicative.toAdd.injective; apply Finsupp.ext; intro i
  have hi : (e i : ℤ) * Multiplicative.toAdd x i = (e i : ℤ) * Multiplicative.toAdd y i := by
    simpa only [torusExponentMulHom_toAdd_apply] using
      congrFun (congrArg DFunLike.coe (congrArg Multiplicative.toAdd hxy)) i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (he i))) hi

/-- For `∀ i, 0 < e i`, `Spec.map` of `torusMultiPowAlgHom k e` is surjective over any
ring `k`. -/
theorem surjective_specMap_torusMultiPowAlgHom (k : Type u) [CommRing k] {n : ℕ}
    {e : Fin n → ℕ} (he : ∀ i, 0 < e i) :
    Surjective (Spec.map (CommRingCat.ofHom (torusMultiPowAlgHom k e).toRingHom)) := by
  rw [AlgebraicGeometry.surjective_iff]
  exact (finite_torusMultiPowAlgHom k he).to_isIntegral.comap_surjective
    (injective_torusMultiPowAlgHom k he)

/-- For `∀ i, 0 < e i`, `torusMultiPowIsogeny k e` is surjective over any ring `k`. -/
theorem surjective_torusMultiPowIsogeny (k : Type u) [CommRing k] {n : ℕ} {e : Fin n → ℕ}
    (he : ∀ i, 0 < e i) : Surjective (torusMultiPowIsogeny k e) := by
  rw [torusMultiPowIsogeny_def]
  exact surjective_specMap_torusMultiPowAlgHom k he

/-- For `0 < m`, the diagonal power isogeny `torusPowIsogeny k n m` is surjective. -/
theorem surjective_torusPowIsogeny (k : Type u) [CommRing k] (n : ℕ) {m : ℕ} (hm : 0 < m) :
    Surjective (torusPowIsogeny k n m) := by
  rw [torusPowIsogeny_def]
  exact surjective_torusMultiPowIsogeny k fun _ ↦ hm

/-- Wild Artin–Schreier contrast: over a field `K` of prime characteristic `p`, the Galois degree
of `artinSchreierCover p a` equals `p` and therefore fails `IsTameIndex p`. -/
theorem not_isTameIndex_degree_artinSchreierCover (p : ℕ) [Fact p.Prime] {K : Type u} [Field K]
    [CharP K p] (a : K) :
    ¬ IsTameIndex p
        (GaloisCategory.degree (TauCeti.FiniteEtaleScheme.artinSchreierCover p a)) := by
  rw [TauCeti.FiniteEtaleScheme.degree_artinSchreierCover]
  exact not_isTameIndex_self (Fact.out : p.Prime).pos

end SplitTorusKummer

end AlgebraicGeometry.FiniteEtale
