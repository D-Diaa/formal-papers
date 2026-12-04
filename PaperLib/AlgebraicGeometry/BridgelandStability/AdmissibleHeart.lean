module

public import PaperLib.AlgebraicGeometry.Stability.BridgelandStability.HeartEquivalence
public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Devissage
public import TauCeti.CategoryTheory.Exact.Abelian

import PaperLib.AlgebraicGeometry.BridgelandStability.SupportWallCrossing
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Admissible Hearts and Induced Bounded `t`-Structures

This module develops the theory of triangulated extension closure, abelian subobject and quotient
closure under full exact functors, `F`-admissible hearts, nested bounded `t`-structure rigidity,
and induced bounded `t`-structures. Finite-length Harder–Narasimhan existence and induced
Bridgeland pre-stability conditions are developed in
`PaperLib.AlgebraicGeometry.BridgelandStability.FiniteLengthStability`.

## Main declarations

- `CategoryTheory.ObjectProperty.ExtClosureMem`,
  `CategoryTheory.ObjectProperty.extClosure`,
  `CategoryTheory.ObjectProperty.extClosure_def`,
  `CategoryTheory.ObjectProperty.le_extClosure`,
  `CategoryTheory.ObjectProperty.extClosure_le_iff`:
  inductive triangulated extension closure `⟨P⟩` and its universal property.
- `CategoryTheory.Functor.essImage_isClosedUnderSubobjects_of_hasFiniteFiltration`,
  `CategoryTheory.Functor.essImage_isClosedUnderQuotients_of_hasFiniteFiltration`:
  abelian subobject and quotient closure of the essential image of a full exact functor whose
  essential image generates the target by finite extensions.
- `CategoryTheory.Triangulated.TStructure.IsFunctorAdmissible`,
  `CategoryTheory.Triangulated.TStructure.isFunctorAdmissible_def`,
  `CategoryTheory.Triangulated.TStructure.isFunctorAdmissible_iff`,
  `CategoryTheory.Triangulated.TStructure.eq_of_isBounded_of_heart_le`,
  `CategoryTheory.Triangulated.TStructure.exists_induced_of_isFunctorAdmissible`:
  `F`-admissible hearts, Macrì's nested bounded heart equality, and existence of the induced
  bounded `t`-structure with heart `⟨F(t.heart)⟩`.
- `CategoryTheory.Triangulated.isFunctorAdmissible_id_boundedDerivedRat`,
  `CategoryTheory.Triangulated.not_isFunctorAdmissible_id_derivedCategoryRat`,
  `CategoryTheory.Triangulated.not_isFunctorAdmissible_addShift_boundedDerivedRat`:
  concrete positive and negative witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` and
  `DerivedCategory (ModuleCat.{0} ℚ)`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
universe w w' v u v' u'

/-! ### Section 1: Triangulated extension closure `ObjectProperty.extClosure` -/

namespace ObjectProperty
section TriangExtClosure
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Inductive triangulated extension closure `⟨P⟩` of `P : ObjectProperty D`: closed under
zero objects, isomorphisms, and distinguished-triangle extensions `T.obj₁ ⟶ T.obj₂ ⟶ T.obj₃`. -/
inductive ExtClosureMem (P : ObjectProperty D) : D → Prop
  /-- Generators `X` satisfying `P`. -/
  | of {X : D} (h : P X) : ExtClosureMem P X
  /-- Any zero object belongs to `⟨P⟩`. -/
  | zero {X : D} (h : IsZero X) : ExtClosureMem P X
  /-- Closure under isomorphisms. -/
  | iso {X Y : D} (e : X ≅ Y) (h : ExtClosureMem P X) : ExtClosureMem P Y
  /-- Closure under extensions in distinguished triangles. -/
  | ext {T : Triangle D} (hT : T ∈ distTriang D) (h₁ : ExtClosureMem P T.obj₁)
      (h₃ : ExtClosureMem P T.obj₃) : ExtClosureMem P T.obj₂

/-- The smallest zero-containing, isomorphism-closed, extension-closed object property `⟨P⟩`
containing `P : ObjectProperty D`. -/
def extClosure (P : ObjectProperty D) : ObjectProperty D := ExtClosureMem P

/-- Definitional expansion of `ObjectProperty.extClosure`. -/
theorem extClosure_def (P : ObjectProperty D) (X : D) : P.extClosure X = ExtClosureMem P X := rfl

/-- Generators belong to `P.extClosure`. -/
theorem le_extClosure (P : ObjectProperty D) : P ≤ P.extClosure := fun _ ↦ .of

/-- `P.extClosure` contains zero objects. -/
instance instContainsZeroExtClosure (P : ObjectProperty D) : P.extClosure.ContainsZero :=
  ⟨⟨0, Limits.isZero_zero D, .zero (Limits.isZero_zero D)⟩⟩

/-- `P.extClosure` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtClosure (P : ObjectProperty D) :
    P.extClosure.IsClosedUnderIsomorphisms := ⟨fun e h ↦ .iso e h⟩

/-- `P.extClosure` is closed under extensions in distinguished triangles. -/
instance instIsTriangulatedClosed₂ExtClosure (P : ObjectProperty D) :
    P.extClosure.IsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' fun _ hT h₁ h₃ ↦ .ext hT h₁ h₃

/-- Universal property of `P.extClosure`: `P.extClosure ≤ Q` iff `P ≤ Q` whenever `Q` contains
zero and is closed under isomorphisms and extensions. -/
@[simp, grind =] theorem extClosure_le_iff {P Q : ObjectProperty D} [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] : P.extClosure ≤ Q ↔ P ≤ Q := by
  refine ⟨(le_extClosure P).trans, fun hPQ X hX ↦ ?_⟩
  induction hX with
  | of h => exact hPQ _ h
  | zero h => exact Q.prop_of_isZero h
  | iso e _ ih => exact Q.prop_of_iso e ih
  | ext hT _ _ ih₁ ih₃ => exact Q.ext_of_isTriangulatedClosed₂ _ hT ih₁ ih₃

end TriangExtClosure
end ObjectProperty

/-! ### Section 2: Abelian subobject and quotient closure of essential images -/

namespace Functor
section AbelianSubobjectClosure
variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

private noncomputable def isColimitCokernelOfEq {X Y Z : B} {f f0 g : X ⟶ Y} (hfg : f = g)
    (hf0 : f0 = 0) {p : Y ⟶ Z} {hp : f ≫ p = f0 ≫ p} (hc : IsColimit (Cofork.ofπ p hp)) :
    IsColimit (CokernelCofork.ofπ p (by rw [← hfg, hp, hf0, zero_comp]) : CokernelCofork g) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun w hw ↦ hc.desc (Cofork.ofπ w (by rw [hfg, hf0, zero_comp]; exact hw)))
    (fun w hw ↦ hc.fac (Cofork.ofπ w (by rw [hfg, hf0, zero_comp]; exact hw))
      WalkingParallelPair.one)
    (fun w hw m hm ↦ hc.uniq (Cofork.ofπ w (by rw [hfg, hf0, zero_comp]; exact hw)) m
      fun | .zero => by simp [hfg, hm] | .one => hm)

private noncomputable def isLimitKernelOfEq {X Y Z : B} {f f0 g : Y ⟶ Z} (hfg : f = g)
    (hf0 : f0 = 0) {i : X ⟶ Y} {hi : i ≫ f = i ≫ f0} (hk : IsLimit (Fork.ofι i hi)) :
    IsLimit (KernelFork.ofι i (by rw [← hfg, hi, hf0, comp_zero]) : KernelFork g) :=
  KernelFork.IsLimit.ofι _ _
    (fun w hw ↦ hk.lift (Fork.ofι w (by rw [hfg, hf0, comp_zero]; exact hw)))
    (fun w hw ↦ hk.fac (Fork.ofι w (by rw [hfg, hf0, comp_zero]; exact hw))
      WalkingParallelPair.zero)
    (fun w hw m hm ↦ hk.uniq (Fork.ofι w (by rw [hfg, hf0, comp_zero]; exact hw)) m
      fun | .zero => hm | .one => by simp [hfg, reassoc_of% hm])

private lemma essImage_of_mono_and_cokernel (F : A ⥤ B) [F.Full] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ∀ {M : B}, PaperLib.CategoryTheory.ObjectProperty.FiniteFiltration F.essImage M →
      ∀ (X : A) (f : M ⟶ F.obj X) [Mono f],
      F.essImage M ∧ F.essImage (cokernel f) := by
  intro M filt; induction filt with
  | @zero M hM =>
    intro X f _
    have hSE : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
    have : IsIso (cokernel.π f) := hSE.isIso_g_iff.mpr hM
    exact ⟨⟨0, ⟨(F.map_isZero (Limits.isZero_zero A)).iso hM⟩⟩, ⟨X, ⟨asIso (cokernel.π f)⟩⟩⟩
  | @snoc S hS F₁ h₃ ih =>
    intro X f _; have : Mono S.f := hS.mono_f
    obtain ⟨B₀, ⟨eB⟩⟩ := (ih X (S.f ≫ f)).1; obtain ⟨Aₖ, ⟨eAₖ⟩⟩ := h₃
    let u' : F.obj B₀ ⟶ S.X₂ := eB.hom ≫ S.f; let v' : S.X₂ ⟶ F.obj Aₖ := S.g ≫ eAₖ.inv
    have hS' : (ShortComplex.mk u' v' (by simp [u', v'])).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk eB.symm (Iso.refl _) eAₖ.symm
        (by simp [u']) (by simp [v'])) hS
    have hSE_f : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
    obtain ⟨Q, c, α, β, hc, hβ, hQ₁, hQ₂, _, _⟩ :=
      (TauCeti.ExactStructure.abelian B).exists_conflation_comp
        ((TauCeti.ExactStructure.abelian_conflation _).mpr hS')
        ((TauCeti.ExactStructure.abelian_conflation _).mpr hSE_f)
    have hQ₁_se := (TauCeti.ExactStructure.abelian_conflation _).mp hQ₁
    have hQ₂_se := (TauCeti.ExactStructure.abelian_conflation _).mp hQ₂
    let h : B₀ ⟶ X := F.preimage (u' ≫ f)
    have hc_h := isColimitCokernelOfEq (F.map_preimage (u' ≫ f)) (F.map_zero B₀ X)
      (isColimitCoforkMapOfIsColimit F (by simp [h]) (cokernelIsCokernel h))
    let eQ : Q ≅ F.obj (cokernel h) := IsColimit.coconePointUniqueUpToIso hQ₁_se.gIsCokernel hc_h
    let α' : F.obj Aₖ ⟶ F.obj (cokernel h) := α ≫ eQ.hom
    let kMap : Aₖ ⟶ cokernel h := F.preimage α'
    have hSE_α' : (ShortComplex.mk α' (eQ.inv ≫ β) (by simp [α', hβ])).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk α β hβ)
        (Iso.refl _) eQ (Iso.refl _) (by simp [α']) (by simp)) hQ₂_se
    have hc_k := isColimitCokernelOfEq (F.map_preimage α') (F.map_zero Aₖ (cokernel h))
      (isColimitCoforkMapOfIsColimit F (by simp [kMap]) (cokernelIsCokernel kMap))
    let eCok : F.obj (cokernel kMap) ≅ cokernel f :=
      IsColimit.coconePointUniqueUpToIso hc_k hSE_α'.gIsCokernel
    let qMap : X ⟶ cokernel kMap := F.preimage (cokernel.π f ≫ eCok.inv)
    have hSE_q : (ShortComplex.mk f (cokernel.π f ≫ eCok.inv)
        (by simp [cokernel.condition_assoc])).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk
        (S₁ := ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
        (Iso.refl _) (Iso.refl _) eCok.symm (by simp) (by simp)) hSE_f
    have hk_q := isLimitKernelOfEq (F.map_preimage (cokernel.π f ≫ eCok.inv))
      (F.map_zero X (cokernel kMap))
      (isLimitForkMapOfIsLimit F (by simp [qMap]) (kernelIsKernel qMap))
    exact ⟨⟨Limits.kernel qMap, ⟨IsLimit.conePointUniqueUpToIso hk_q hSE_q.fIsKernel⟩⟩,
      ⟨cokernel kMap, ⟨eCok⟩⟩⟩

/-- If `F : A ⥤ B` is a full exact functor between abelian categories whose essential image
generates `B` by finite abelian extensions
(`∀ Y : B, PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration F.essImage Y`), then
`F.essImage` is closed under subobjects. -/
theorem essImage_isClosedUnderSubobjects_of_hasFiniteFiltration (F : A ⥤ B) [F.Full] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hgen : ∀ Y : B, PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration F.essImage Y) :
    F.essImage.IsClosedUnderSubobjects where
  prop_of_mono {M _} f _ hY :=
    let ⟨X, ⟨e⟩⟩ := hY
    let ⟨filt⟩ :=
      (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff F.essImage M).mp (hgen M)
    (essImage_of_mono_and_cokernel F filt X (f ≫ e.inv)).1

/-- If `F : A ⥤ B` is a full exact functor between abelian categories whose essential image
generates `B` by finite abelian extensions
(`∀ Y : B, PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration F.essImage Y`), then
`F.essImage` is closed under quotients. -/
theorem essImage_isClosedUnderQuotients_of_hasFiniteFiltration (F : A ⥤ B) [F.Full] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hgen : ∀ Y : B, PaperLib.CategoryTheory.ObjectProperty.hasFiniteFiltration F.essImage Y) :
    F.essImage.IsClosedUnderQuotients where
  prop_of_epi {_ Q} p _ hY := by
    obtain ⟨X, ⟨e⟩⟩ := hY; let p' : F.obj X ⟶ Q := e.hom ≫ p
    obtain ⟨filt⟩ :=
      (PaperLib.CategoryTheory.ObjectProperty.mem_hasFiniteFiltration_iff F.essImage _).mp
        (hgen (Limits.kernel p'))
    have hSE : (ShortComplex.mk (Limits.kernel.ι p') p' (Limits.kernel.condition p')).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p') inferInstance inferInstance
    exact F.essImage.prop_of_iso (IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (Limits.kernel.ι p')) hSE.gIsCokernel)
      (essImage_of_mono_and_cokernel F filt X (Limits.kernel.ι p')).2

end AbelianSubobjectClosure
end Functor

/-! ### Section 3: Nested bounded hearts, `F`-admissible hearts, and induced `t`-structures -/

namespace Triangulated
namespace TStructure

section NestedBoundedHeart
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

/-- **Macrì's nested bounded heart equality**: if two bounded `t`-structures `t₁, t₂` on a
triangulated category satisfy `t₁.heart ≤ t₂.heart`, then `t₁ = t₂`. -/
theorem eq_of_isBounded_of_heart_le {t₁ t₂ : TStructure D} [t₁.IsBounded] [t₂.IsBounded]
    (hle : t₁.heart ≤ t₂.heart) : t₁ = t₂ := by
  have hstep : ∀ (k : ℕ) (X : D) (a b : ℤ) [t₁.IsGE X a] [t₁.IsLE X b],
      (b + 1 - a).toNat ≤ k → t₂.IsGE X a ∧ t₂.IsLE X b := by
    intro k; induction k with
    | zero =>
      intro X a b _ _ hk; have h0 := t₁.isZero X b a (by omega)
      exact ⟨t₂.isGE_of_isZero h0 a, t₂.isLE_of_isZero h0 b⟩
    | succ k ih =>
      intro X a b _ _ hk; by_cases hba : b < a
      · exact ⟨t₂.isGE_of_isZero (t₁.isZero X b a hba) a,
          t₂.isLE_of_isZero (t₁.isZero X b a hba) b⟩
      · obtain ⟨h1ge, h1le⟩ := @ih ((t₁.truncLT b).obj X) a (b - 1) inferInstance
          (t₁.isLE_truncLT_obj X b (b - 1) (by lia)) (by omega)
        let H := (t₁.heartCohomology b).obj ((t₁.truncGE b).obj X)
        have _ : t₂.IsLE (t₁.heart.ι.obj H) 0 := ((t₂.mem_heart_iff H.obj).mp (hle H.obj H.2)).1
        have _ : t₂.IsGE (t₁.heart.ι.obj H) 0 := ((t₂.mem_heart_iff H.obj).mp (hle H.obj H.2)).2
        have _ : t₂.IsLE ((t₁.heart.ι.obj H)⟦-b⟧) b :=
          t₂.isLE_shift (t₁.heart.ι.obj H) 0 (-b) b (by omega)
        have _ : t₂.IsGE ((t₁.heart.ι.obj H)⟦-b⟧) b :=
          t₂.isGE_shift (t₁.heart.ι.obj H) 0 (-b) b (by omega)
        have h2le : t₂.IsLE ((t₁.truncGE b).obj X) b :=
          t₂.isLE_of_iso (truncGEIsoHeartShift t₁ X b).symm b
        have h2ge : t₂.IsGE ((t₁.truncGE b).obj X) b :=
          t₂.isGE_of_iso (truncGEIsoHeartShift t₁ X b).symm b
        exact ⟨t₂.isGE₂ _ (t₁.triangleLTGE_distinguished b X) a h1ge
            (t₂.isGE_of_ge ((t₁.truncGE b).obj X) a b (by omega)),
          t₂.isLE₂ _ (t₁.triangleLTGE_distinguished b X) b
            (t₂.isLE_of_le ((t₁.truncLT b).obj X) (b - 1) b (by omega))
            h2le⟩
  have hle_sub : ∀ n : ℤ, t₁.le n ≤ t₂.le n := fun n X hX ↦ by
    have _ := (t₁.le_iff_isLE X n).mp hX; obtain ⟨a, _, ha, _⟩ := t₁.exists_isGE_and_isLE X
    exact (t₂.le_iff_isLE X n).mpr (@hstep (n + 1 - a).toNat X a n ha _ le_rfl).2
  have hge_sub : ∀ n : ℤ, t₁.ge n ≤ t₂.ge n := fun n X hX ↦ by
    have _ := (t₁.ge_iff_isGE X n).mp hX; obtain ⟨_, b, _, hb⟩ := t₁.exists_isGE_and_isLE X
    exact (t₂.ge_iff_isGE X n).mpr (@hstep (b + 1 - n).toNat X n b _ hb le_rfl).1
  have hle_eq : ∀ n : ℤ, t₁.le n = t₂.le n := fun n ↦ by
    ext X; refine ⟨hle_sub n X, fun hX ↦ ?_⟩
    rw [t₁.le_iff_isLE, t₁.isLE_iff_orthogonal n (n + 1) rfl X]; intro Y f hY
    have _ := (t₂.le_iff_isLE X n).mp hX
    have _ := (t₂.ge_iff_isGE Y (n + 1)).mp (hge_sub (n + 1) Y ((t₁.ge_iff_isGE _ _).mpr hY))
    exact t₂.zero f n (n + 1) (by omega)
  have hge_eq : ∀ n : ℤ, t₁.ge n = t₂.ge n := fun n ↦ by
    ext X; refine ⟨hge_sub n X, fun hX ↦ ?_⟩
    rw [t₁.ge_iff_isGE, t₁.isGE_iff_orthogonal (n - 1) n (by omega) X]; intro Y f hY
    have _ := (t₂.ge_iff_isGE X n).mp hX
    have _ := (t₂.le_iff_isLE Y (n - 1)).mp (hle_sub (n - 1) Y ((t₁.le_iff_isLE _ _).mpr hY))
    exact t₂.zero f (n - 1) n (by omega)
  cases t₁; cases t₂; congr 1; exacts [funext hle_eq, funext hge_eq]

end NestedBoundedHeart

section AdmissibleHeartDef
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]

/-- A `t`-structure `t` on `C` (equivalently its heart) is *`F`-admissible* for an exact functor
`F : C ⥤ D` if `t` is bounded, `Hom_D(F(A), F(B)⟦n⟧) = 0` for all `A, B ∈ t.heart` and `n < 0`,
and `F` is full on `t.heart`. -/
def IsFunctorAdmissible (F : C ⥤ D) (t : TStructure C) : Prop :=
  t.IsBounded ∧
    (∀ ⦃A B : C⦄, t.heart A → t.heart B → ∀ n : ℤ, n < 0 → ∀ f : F.obj A ⟶ (F.obj B)⟦n⟧, f = 0) ∧
    (∀ ⦃A B : C⦄, t.heart A → t.heart B → ∀ g : F.obj A ⟶ F.obj B, ∃ f : A ⟶ B, F.map f = g)

/-- Definitional expansion of `TStructure.IsFunctorAdmissible`. -/
theorem isFunctorAdmissible_def (F : C ⥤ D) (t : TStructure C) :
    t.IsFunctorAdmissible F = (t.IsBounded ∧
      (∀ ⦃A B : C⦄, t.heart A → t.heart B → ∀ n : ℤ, n < 0 →
        ∀ f : F.obj A ⟶ (F.obj B)⟦n⟧, f = 0) ∧
      (∀ ⦃A B : C⦄, t.heart A → t.heart B →
        ∀ g : F.obj A ⟶ F.obj B, ∃ f : A ⟶ B, F.map f = g)) := rfl

/-- Characterization of `TStructure.IsFunctorAdmissible`. -/
@[grind =] theorem isFunctorAdmissible_iff {F : C ⥤ D} {t : TStructure C} :
    t.IsFunctorAdmissible F ↔ t.IsBounded ∧
      (∀ ⦃A B : C⦄, t.heart A → t.heart B → ∀ n : ℤ, n < 0 →
        ∀ f : F.obj A ⟶ (F.obj B)⟦n⟧, f = 0) ∧
      (∀ ⦃A B : C⦄, t.heart A → t.heart B →
        ∀ g : F.obj A ⟶ F.obj B, ∃ f : A ⟶ B, F.map f = g) := Iff.rfl

/-- An `F`-admissible `t`-structure is bounded. -/
theorem IsFunctorAdmissible.isBounded {F : C ⥤ D} {t : TStructure C}
    (ht : t.IsFunctorAdmissible F) : t.IsBounded := ht.1

/-- Negative-shift Hom vanishing on `F(t.heart)` for an `F`-admissible `t`-structure. -/
theorem IsFunctorAdmissible.hom_shift_neg_eq_zero {F : C ⥤ D} {t : TStructure C}
    (ht : t.IsFunctorAdmissible F) ⦃A B : C⦄ (hA : t.heart A) (hB : t.heart B)
    (n : ℤ) (hn : n < 0) (f : F.obj A ⟶ (F.obj B)⟦n⟧) : f = 0 := ht.2.1 hA hB n hn f

/-- Fullness of `F` on `t.heart` for an `F`-admissible `t`-structure. -/
theorem IsFunctorAdmissible.full_on_heart {F : C ⥤ D} {t : TStructure C}
    (ht : t.IsFunctorAdmissible F) ⦃A B : C⦄ (hA : t.heart A) (hB : t.heart B)
    (g : F.obj A ⟶ F.obj B) : ∃ f : A ⟶ B, F.map f = g := ht.2.2 hA hB g

end AdmissibleHeartDef

section AdmissibleHeartAndInducedTStructure
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

omit [IsTriangulated D] in
private lemma hom_shift_neg_extClosure {A' : ObjectProperty D}
    (hvan : ∀ ⦃X Y : D⦄, A' X → A' Y → ∀ n : ℤ, n < 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) :
    ∀ ⦃X Y : D⦄, A'.extClosure X → A'.extClosure Y → ∀ n : ℤ, n < 0 →
      ∀ f : X ⟶ Y⟦n⟧, f = 0 := by
  have hright : ∀ ⦃X : D⦄, A' X → ∀ ⦃Y : D⦄, A'.extClosure Y → ∀ n : ℤ, n < 0 →
      ∀ f : X ⟶ Y⟦n⟧, f = 0 := by
    intro X hX Y hY; induction hY with
    | of h => exact hvan hX h
    | zero hZ => intro n _ f; exact ((shiftFunctor D n).map_isZero hZ).eq_of_tgt f 0
    | iso e _ ih =>
      intro n hn f; simpa using (ih n hn (f ≫ (shiftFunctor D n).map e.inv)) =≫
        (shiftFunctor D n).map e.hom
    | @ext T hT _ _ ih₁ ih₃ =>
      intro n hn f
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) f
        (ih₃ n hn (f ≫ ((Triangle.shiftFunctor D n).obj T).mor₂))
      have hu0 : u = 0 := ih₁ n hn u
      rw [hu, hu0, zero_comp]
      rfl
  intro X Y hX; induction hX with
  | of h => exact fun hY n hn f ↦ hright h hY n hn f
  | zero hZ => intro _ _ _ f; exact hZ.eq_of_src f 0
  | iso e _ ih => intro hY n hn f; simpa using e.inv ≫= ih hY n hn (e.hom ≫ f)
  | @ext T hT _ _ ih₁ ih₃ =>
    intro hY n hn f
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ hT f (ih₁ hY n hn (T.mor₁ ≫ f))
    rw [hv, ih₃ hY n hn v, comp_zero]

private structure ShiftFiltration (P : ObjectProperty D) (k : ℕ) (E : D) where
  obj : Fin (k + 1) → D
  cone : Fin k → D
  deg : Fin k → ℤ
  isZero_zero : IsZero (obj 0)
  isoLast : obj (Fin.last k) ≅ E
  cone_mem (i : Fin k) : P ((cone i)⟦-(deg i)⟧)
  mor₁ (i : Fin k) : obj i.castSucc ⟶ obj i.succ
  mor₂ (i : Fin k) : obj i.succ ⟶ cone i
  mor₃ (i : Fin k) : cone i ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧
  distinguished (i : Fin k) : Triangle.mk (mor₁ i) (mor₂ i) (mor₃ i) ∈ distTriang D

private noncomputable def ShiftFiltration.ofIso {P : ObjectProperty D} {k : ℕ} {E E' : D}
    (S : ShiftFiltration P k E) (e : E ≅ E') : ShiftFiltration P k E' :=
  { S with isoLast := S.isoLast ≪≫ e }

private noncomputable def ShiftFiltration.zero {P : ObjectProperty D} {E : D} (hE : IsZero E) :
    ShiftFiltration P 0 E where
  obj _ := 0; cone i := Fin.elim0 i; deg i := Fin.elim0 i; isZero_zero := Limits.isZero_zero D
  isoLast := (Limits.isZero_zero D).iso hE; cone_mem i := Fin.elim0 i; mor₁ i := Fin.elim0 i
  mor₂ i := Fin.elim0 i; mor₃ i := Fin.elim0 i; distinguished i := Fin.elim0 i

private noncomputable def ShiftFiltration.snoc {P : ObjectProperty D} {k : ℕ} {E E' A : D}
    (S : ShiftFiltration P k E) (d : ℤ) (hA : P (A⟦-d⟧))
    {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) : ShiftFiltration P (k + 1) E' :=
  let objFn (i : Fin (k + 1 + 1)) : D :=
    if hi : i.1 ≤ k then S.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let coneFn (i : Fin (k + 1)) : D := if hi : i.1 < k then S.cone ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (k + 1)} (hi : i.1 < k) :
      objFn i.castSucc = S.obj (⟨i.1, hi⟩ : Fin k).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (k + 1)} (hi : i.1 < k) :
      objFn i.succ = S.obj (⟨i.1, hi⟩ : Fin k).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (k + 1)} (_ : ¬ i.1 < k) : objFn i.castSucc = S.obj (Fin.last k) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg S.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (k + 1)} (_ : ¬ i.1 < k) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (k + 1)} (hi : i.1 < k) : coneFn i = S.cone ⟨i.1, hi⟩ := dite_eq_left hi
  have hg_ge {i : Fin (k + 1)} (hi : ¬ i.1 < k) : coneFn i = A := dite_eq_right hi
  { obj := objFn, cone := coneFn, deg := fun i ↦ if hi : i.1 < k then S.deg ⟨i.1, hi⟩ else d,
    isZero_zero := by simpa [objFn] using S.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self k))),
    cone_mem := fun i ↦ by
      by_cases hi : i.1 < k <;> simp only [coneFn, hi, ↓reduceDIte]
      exacts [S.cone_mem ⟨i.1, hi⟩, hA],
    mor₁ := fun i ↦ if hi : i.1 < k then
        eqToHom (hc_lt hi) ≫ S.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ S.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.1 < k then
        eqToHom (hs_lt hi) ≫ S.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    mor₃ := fun i ↦ if hi : i.1 < k then
        eqToHom (hg_lt hi) ≫ S.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (S.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧',
    distinguished := fun i ↦ by
      by_cases hi : i.1 < k <;> simp only [hi, ↓reduceDIte]
      · exact isomorphic_distinguished _ (S.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ S.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp)) }

private noncomputable def ShiftFiltration.prefixOfSucc {P : ObjectProperty D} {k : ℕ} {E : D}
    (S : ShiftFiltration P (k + 1) E) : ShiftFiltration P k (S.obj (Fin.last k).castSucc) :=
  { obj := fun j ↦ S.obj j.castSucc, cone := fun j ↦ S.cone j.castSucc
    deg := fun j ↦ S.deg j.castSucc, isZero_zero := S.isZero_zero, isoLast := Iso.refl _
    cone_mem := fun j ↦ S.cone_mem j.castSucc, mor₁ := fun j ↦ S.mor₁ j.castSucc
    mor₂ := fun j ↦ S.mor₂ j.castSucc, mor₃ := fun j ↦ S.mor₃ j.castSucc
    distinguished := fun j ↦ S.distinguished j.castSucc }

private lemma ShiftFiltration.exists_concat {P : ObjectProperty D} :
    ∀ {k₂ k₁ : ℕ} {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → ShiftFiltration P k₁ X → ShiftFiltration P k₂ Z →
      Nonempty (ShiftFiltration P (k₁ + k₂) Y) := by
  intro k₂; induction k₂ with
  | zero =>
    intro _ _ _ _ u _ _ hΔ S₁ S₂
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp (S₂.isZero_zero.of_iso S₂.isoLast.symm)
    exact ⟨S₁.ofIso (asIso u)⟩
  | succ k₂ ih =>
    intro _ _ _ _ _ v _ hΔ S₁ S₂
    have hZlast' := isomorphic_distinguished _ (S₂.distinguished (Fin.last k₂))
      (Triangle.mk (S₂.mor₁ (Fin.last k₂) ≫ S₂.isoLast.hom)
        (S₂.isoLast.inv ≫ S₂.mor₂ (Fin.last k₂)) (S₂.mor₃ (Fin.last k₂)))
      (Triangle.isoMk _ _ (Iso.refl _) S₂.isoLast.symm (Iso.refl _) (by simp) (by simp) (by simp))
    obtain ⟨_, _, _, hM⟩ :=
      distinguished_cocone_triangle₁ (v ≫ S₂.isoLast.inv ≫ S₂.mor₂ (Fin.last k₂))
    obtain ⟨SM⟩ := ih (Triangulated.someOctahedron' rfl hΔ hZlast' hM).mem S₁ S₂.prefixOfSucc
    exact ⟨SM.snoc (S₂.deg (Fin.last k₂)) (S₂.cone_mem (Fin.last k₂)) hM⟩

private lemma exists_shiftFiltration_of_mem_extClosure {F : C ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (t : TStructure C) [t.IsBounded] :
    ∀ {E : D}, (ObjectProperty.ofObj F.obj).extClosure E →
      ∃ k : ℕ, Nonempty (ShiftFiltration (t.heart.map F) k E) := by
  let P : ObjectProperty D := t.heart.map F
  have hobj : ∀ X : C, ∃ k : ℕ, Nonempty (ShiftFiltration P k (F.obj X)) := fun X ↦ by
    suffices ∀ (n : ℕ) (Y : C) (a b : ℤ) [t.IsGE Y a] [t.IsLE Y b], (b + 1 - a).toNat ≤ n →
        ∃ k : ℕ, Nonempty (ShiftFiltration P k (F.obj Y)) by
      obtain ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE X
      exact @this (b + 1 - a).toNat X a b ha hb le_rfl
    intro n; induction n with
    | zero =>
      intro Y a b _ _ hn
      exact ⟨0, ⟨ShiftFiltration.zero (F.map_isZero (t.isZero Y b a (by omega)))⟩⟩
    | succ n ih =>
      intro Y a b _ _ hn; by_cases hba : b < a
      · exact ⟨0, ⟨ShiftFiltration.zero (F.map_isZero (t.isZero Y b a hba))⟩⟩
      · obtain ⟨k', ⟨S'⟩⟩ := ih ((t.truncLT b).obj Y) a (b - 1) (by omega)
        let H := (t.heartCohomology b).obj ((t.truncGE b).obj Y)
        let eH : ((t.truncGE b).obj Y)⟦b⟧ ≅ H.obj :=
          (shiftFunctor C b).mapIso (truncGEIsoHeartShift t Y b) ≪≫
            (shiftFunctorCompIsoId C (-b) b (neg_add_cancel b)).app H.obj
        let eFH : (F.obj ((t.truncGE b).obj Y))⟦-(-b)⟧ ≅ F.obj H.obj :=
          eqToIso (congr_arg (fun m : ℤ ↦ (shiftFunctor D m).obj (F.obj ((t.truncGE b).obj Y)))
            (neg_neg b)) ≪≫ ((F.commShiftIso b).app _).symm ≪≫ F.mapIso eH
        exact ⟨k' + 1, ⟨S'.snoc (-b) ⟨H.obj, H.2, ⟨eFH.symm⟩⟩
          (F.map_distinguished _ (t.triangleLTGE_distinguished b Y))⟩⟩
  intro E hE; induction hE with
  | of h => rcases h with ⟨X⟩; exact hobj X
  | zero hZ => exact ⟨0, ⟨ShiftFiltration.zero hZ⟩⟩
  | iso e _ ih => obtain ⟨k, ⟨S⟩⟩ := ih; exact ⟨k, ⟨S.ofIso e⟩⟩
  | ext hT _ _ ih₁ ih₃ =>
    obtain ⟨k₁, ⟨S₁⟩⟩ := ih₁; obtain ⟨k₃, ⟨S₃⟩⟩ := ih₃
    exact ⟨k₁ + k₃, ShiftFiltration.exists_concat hT S₁ S₃⟩

omit [IsTriangulated D] in
private lemma exists_swap_two_step {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    {t : TStructure C} (ht : t.IsFunctorAdmissible F) {M X Y : D} {d₁ d₂ : ℤ} (hd : d₁ < d₂)
    (hX : (t.heart.map F) (X⟦-d₁⟧)) (hY : (t.heart.map F) (Y⟦-d₂⟧))
    {u : X ⟶ M} {v : M ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧} (hΔ : Triangle.mk u v w ∈ distTriang D) :
    ∃ (X' Y' : D) (u' : X' ⟶ M) (v' : M ⟶ Y') (w' : Y' ⟶ X'⟦(1 : ℤ)⟧),
      Triangle.mk u' v' w' ∈ distTriang D ∧
        (t.heart.map F) (X'⟦-d₂⟧) ∧ (t.heart.map F) (Y'⟦-d₁⟧) := by
  rcases hX with ⟨A, hA, ⟨eX⟩⟩; rcases hY with ⟨B, hB, ⟨eY⟩⟩
  let eX' : X ≅ (F.obj A)⟦d₁⟧ :=
    ((shiftFunctorCompIsoId D (-d₁) d₁ (neg_add_cancel d₁)).app X).symm ≪≫
      (shiftFunctor D d₁).mapIso eX.symm
  let eY' : Y ≅ (F.obj B)⟦d₂⟧ :=
    ((shiftFunctorCompIsoId D (-d₂) d₂ (neg_add_cancel d₂)).app Y).symm ≪≫
      (shiftFunctor D d₂).mapIso eY.symm
  by_cases hstep : d₂ = d₁ + 1
  · subst hstep
    let eComm := (shiftFunctorComm D (1 : ℤ) d₁).app (F.obj A)
    let eB1 := (shiftFunctorAdd' D 1 d₁ (d₁ + 1) (add_comm 1 d₁)).symm.app (F.obj B)
    let w' : (F.obj B)⟦(1 : ℤ)⟧⟦d₁⟧ ⟶ (F.obj A)⟦(1 : ℤ)⟧⟦d₁⟧ :=
      eB1.hom ≫ eY'.inv ≫ w ≫ (shiftFunctor D (1 : ℤ)).map eX'.hom ≫ eComm.inv
    let g₁ : (F.obj B)⟦(1 : ℤ)⟧ ⟶ (F.obj A)⟦(1 : ℤ)⟧ :=
      (shiftEquiv D d₁).fullyFaithfulFunctor.preimage w'
    let g₀ : F.obj B ⟶ F.obj A := (shiftEquiv D (1 : ℤ)).fullyFaithfulFunctor.preimage g₁
    have hg₀_map : (shiftFunctor D d₁).map ((shiftFunctor D (1 : ℤ)).map g₀) = w' := by
      have h1 : (shiftFunctor D (1 : ℤ)).map g₀ = g₁ :=
        (shiftEquiv D (1 : ℤ)).fullyFaithfulFunctor.map_preimage g₁
      rw [h1]; exact (shiftEquiv D d₁).fullyFaithfulFunctor.map_preimage w'
    obtain ⟨f₀, hf₀⟩ := ht.full_on_heart hB hA (-(d₁.negOnePow • g₀))
    obtain ⟨K, pK, qK, hTK⟩ := distinguished_cocone_triangle f₀
    let T_sh := (Triangle.shiftFunctor D d₁).obj (F.mapTriangle.obj (Triangle.mk f₀ pK qK).rotate)
    have hT_sh : T_sh ∈ distTriang D :=
      Triangle.shift_distinguished _ (F.map_distinguished _ (rot_of_distTriang _ hTK)) d₁
    let e₃ : Y ≅ T_sh.obj₃ :=
      eY' ≪≫ eB1.symm ≪≫ (shiftFunctor D d₁).mapIso ((F.commShiftIso (1 : ℤ)).app B).symm
    have hcomm : w ≫ (shiftFunctor D (1 : ℤ)).map eX'.hom = e₃.hom ≫ T_sh.mor₃ := by
      have hnat := ((F.commShiftIso (1 : ℤ)).hom.naturality f₀).symm; dsimp at hnat
      have hsub : (F.commShiftIso (1 : ℤ)).inv.app B ≫
          F.map ((shiftFunctor C (1 : ℤ)).map f₀) ≫ (F.commShiftIso (1 : ℤ)).hom.app A =
          (shiftFunctor D (1 : ℤ)).map (F.map f₀) := by rw [← hnat, Iso.inv_hom_id_app_assoc]
      have hsub_sh := congr_arg ((shiftFunctor D d₁).map) hsub
      simp only [Functor.map_comp] at hsub_sh
      change w ≫ (shiftFunctor D (1 : ℤ)).map eX'.hom =
        (eY'.hom ≫ eB1.inv ≫ ((F.commShiftIso (1 : ℤ)).inv.app B)⟦d₁⟧') ≫
          (d₁.negOnePow • (F.map (-f₀⟦(1 : ℤ)⟧') ≫ (F.commShiftIso (1 : ℤ)).hom.app A)⟦d₁⟧' ≫
            eComm.hom)
      rw [Linear.comp_units_smul, Functor.map_neg, Preadditive.neg_comp, Functor.map_neg,
        Preadditive.neg_comp, Preadditive.comp_neg, smul_neg, Functor.map_comp,
        assoc, assoc, assoc, reassoc_of% hsub_sh, hf₀]
      simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, smul_neg, neg_neg,
        eComm]
      have hsmul : (d₁.negOnePow • g₀)⟦(1 : ℤ)⟧'⟦d₁⟧' = d₁.negOnePow • g₀⟦(1 : ℤ)⟧'⟦d₁⟧' := by
        simp [Units.smul_def]
      rw [hsmul, Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul,
        smul_smul, Int.units_mul_self, one_smul, hg₀_map]
      simp [w', eComm, assoc]
    let eTri := isoTriangleOfIso₁₃ (Triangle.mk u v w) T_sh hΔ hT_sh eX' e₃ hcomm
    obtain ⟨hKer, hCok, α, β, γ, hAdm⟩ := t.heart_exists_admissible_triangle
      (X₁ := ⟨B, hB⟩) (X₂ := ⟨A, hA⟩) (t.heart.homMk f₀) pK qK hTK
    let T_adm_sh := (Triangle.shiftFunctor D d₁).obj (F.mapTriangle.obj (Triangle.mk α β γ))
    have hT_adm_sh : T_adm_sh ∈ distTriang D :=
      Triangle.shift_distinguished _ (F.map_distinguished _ hAdm) d₁
    let eM : M ≅ T_adm_sh.obj₂ := Triangle.π₂.mapIso eTri
    have hΔ' := isomorphic_distinguished _ hT_adm_sh
      (Triangle.mk (T_adm_sh.mor₁ ≫ eM.inv) (eM.hom ≫ T_adm_sh.mor₂) T_adm_sh.mor₃)
      (Triangle.isoMk _ _ (Iso.refl _) eM (Iso.refl _) (by simp) (by simp) (by simp))
    let eX'_iso : F.obj (((t.truncLT 0).obj K)⟦(-1 : ℤ)⟧) ≅ T_adm_sh.obj₁⟦-(d₁ + 1)⟧ :=
      ((shiftFunctorCompIsoId D (d₁ + 1) (-(d₁ + 1)) (add_neg_cancel _)).app _).symm ≪≫
        (shiftFunctor D (-(d₁ + 1))).mapIso
          ((shiftFunctorAdd' D 1 d₁ (d₁ + 1) (add_comm 1 d₁)).app _) ≪≫
        (shiftFunctor D (-(d₁ + 1))).mapIso
          ((shiftFunctor D d₁).mapIso ((F.commShiftIso (1 : ℤ)).app _).symm)
    exact ⟨T_adm_sh.obj₁, T_adm_sh.obj₃, T_adm_sh.mor₁ ≫ eM.inv, eM.hom ≫ T_adm_sh.mor₂,
      T_adm_sh.mor₃, hΔ', ⟨_, hKer, ⟨eX'_iso⟩⟩,
      ⟨_, hCok, ⟨((shiftFunctorCompIsoId D d₁ (-d₁) (add_neg_cancel d₁)).app _).symm⟩⟩⟩
  · have hlt : d₁ + 1 - d₂ < 0 := by omega
    have hw0 : w = 0 := by
      let e1 := (shiftFunctorAdd' D d₁ 1 (d₁ + 1) rfl).symm.app (F.obj A)
      let f₁ := eY'.inv ≫ w ≫ (shiftFunctor D (1 : ℤ)).map eX'.hom ≫ e1.hom
      let e2 := (shiftFunctorAdd' D (d₁ + 1) (-d₂) (d₁ + 1 - d₂) (by omega)).symm.app (F.obj A)
      let f₂ := ((shiftFunctorCompIsoId D d₂ (-d₂) (add_neg_cancel d₂)).app (F.obj B)).inv ≫
        (shiftFunctor D (-d₂)).map f₁ ≫ e2.hom
      have hf₂ : f₂ = 0 := ht.hom_shift_neg_eq_zero hB hA (d₁ + 1 - d₂) hlt f₂
      have hf₁ : f₁ = 0 := (shiftFunctor D (-d₂)).map_injective <| by
        rw [Functor.map_zero, show (shiftFunctor D (-d₂)).map f₁ =
          ((shiftFunctorCompIsoId D d₂ (-d₂) (add_neg_cancel d₂)).app (F.obj B)).hom ≫
            f₂ ≫ e2.inv by simp [f₂, assoc], hf₂, zero_comp, comp_zero]
      rw [show w = eY'.hom ≫ f₁ ≫ e1.inv ≫ (shiftFunctor D (1 : ℤ)).map eX'.inv by
        simp [f₁, assoc, ← Functor.map_comp], hf₁, zero_comp, comp_zero]
    obtain ⟨eBip, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hΔ hw0
    let eSwap : M ≅ Y ⊞ X := eBip ≪≫ biprod.braiding X Y
    have hBipΔ := isomorphic_distinguished _ (binaryBiproductTriangle_distinguished Y X)
      (Triangle.mk (biprod.inl ≫ eSwap.inv) (eSwap.hom ≫ biprod.snd) (0 : X ⟶ Y⟦(1 : ℤ)⟧))
      (Triangle.isoMk _ _ (Iso.refl Y) eSwap (Iso.refl X)
        (by dsimp [binaryBiproductTriangle]; simp) (by dsimp [binaryBiproductTriangle]; simp)
        (by dsimp [binaryBiproductTriangle]; simp))
    exact ⟨Y, X, biprod.inl ≫ eSwap.inv, eSwap.hom ≫ biprod.snd, 0, hBipΔ,
      ⟨B, hB, ⟨eY⟩⟩, ⟨A, hA, ⟨eX⟩⟩⟩

private lemma shiftFiltration_exists_antitone {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    {t : TStructure C} (ht : t.IsFunctorAdmissible F) :
    ∀ (k : ℕ) (E : D) (S : ShiftFiltration (t.heart.map F) k E) (m : ℤ),
      (∀ i, m ≤ S.deg i) → ∃ S' : ShiftFiltration (t.heart.map F) k E,
        Antitone S'.deg ∧ ∀ i, m ≤ S'.deg i := by
  intro k; induction k with
  | zero => intro _ S _ _; exact ⟨S, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k' ih =>
    intro E S m hm; rcases k' with _ | n
    · exact ⟨S, fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j], hm⟩
    · obtain ⟨S₁, hanti₁, hm₁⟩ := ih _ S.prefixOfSucc m fun i ↦ hm i.castSucc
      let dPrev := S₁.deg (Fin.last n); let dLast := S.deg (Fin.last (n + 1))
      have hlastΔ := isomorphic_distinguished _ (S.distinguished (Fin.last (n + 1)))
        (Triangle.mk (S.mor₁ (Fin.last (n + 1)) ≫ S.isoLast.hom)
          (S.isoLast.inv ≫ S.mor₂ (Fin.last (n + 1))) (S.mor₃ (Fin.last (n + 1))))
        (Triangle.isoMk _ _ (Iso.refl _) S.isoLast.symm (Iso.refl _) (by simp) (by simp) (by simp))
      by_cases hle : dLast ≤ dPrev
      · refine ⟨S₁.snoc dLast (S.cone_mem (Fin.last (n + 1))) hlastΔ, fun i j ↦ ?_, fun i ↦ ?_⟩
        · refine Fin.lastCases (fun hij ↦ by
            rw [show j = Fin.last (n + 1) from le_antisymm (Fin.le_last j) hij])
            (fun i' ↦ Fin.lastCases (fun _ ↦ by
              simp only [ShiftFiltration.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
                Fin.val_castSucc, Fin.is_lt]
              exact hle.trans (hanti₁ (Fin.le_last i')))
              (fun j' hij ↦ by
                simp only [ShiftFiltration.snoc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
                exact hanti₁ (Fin.castSucc_le_castSucc_iff.mp hij)) j) i
        · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [ShiftFiltration.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
            exact hm (Fin.last (n + 1))
          · simp only [ShiftFiltration.snoc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
            exact hm₁ i'
      · have hlt : dPrev < dLast := lt_of_not_ge hle
        have hlastΔ' := isomorphic_distinguished _ hlastΔ
          (Triangle.mk (S₁.isoLast.hom ≫ S.mor₁ (Fin.last (n + 1)) ≫ S.isoLast.hom)
            (S.isoLast.inv ≫ S.mor₂ (Fin.last (n + 1)))
            (S.mor₃ (Fin.last (n + 1)) ≫ (shiftFunctor D (1 : ℤ)).map S₁.isoLast.inv))
          (Triangle.isoMk _ _ S₁.isoLast (Iso.refl _) (Iso.refl _)
            (by simp) (by simp) (by simp [← Functor.map_comp]))
        obtain ⟨_, v₁₃, _, h₁₃⟩ := distinguished_cocone_triangle
          (S₁.mor₁ (Fin.last n) ≫ S₁.isoLast.hom ≫ S.mor₁ (Fin.last (n + 1)) ≫ S.isoLast.hom)
        let o₁ := someOctahedron rfl (S₁.distinguished (Fin.last n)) hlastΔ' h₁₃
        obtain ⟨_, _, _, v', _, hswap, hX', hY'⟩ := exists_swap_two_step ht hlt
          (S₁.cone_mem (Fin.last n)) (S.cone_mem (Fin.last (n + 1))) o₁.mem
        obtain ⟨Q, _, _, hQ⟩ := distinguished_cocone_triangle₁ (v₁₃ ≫ v')
        let o₂ := someOctahedron' (comm := rfl) h₁₃ hswap hQ
        let SQ0 := S₁.prefixOfSucc.snoc dLast hX' o₂.mem
        obtain ⟨SQ, hantiQ, hmQ⟩ := ih Q SQ0 dPrev fun i ↦
          Fin.lastCases (by simpa [SQ0, ShiftFiltration.snoc] using le_of_lt hlt)
            (fun j ↦ by
              simp only [SQ0, ShiftFiltration.snoc, ShiftFiltration.prefixOfSucc,
                Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
              exact hanti₁ (Fin.le_last j.castSucc)) i
        refine ⟨SQ.snoc dPrev hY' hQ, fun i j ↦ ?_, fun i ↦ ?_⟩
        · refine Fin.lastCases (fun hij ↦ by
            rw [show j = Fin.last (n + 1) from le_antisymm (Fin.le_last j) hij])
            (fun i' ↦ Fin.lastCases (fun _ ↦ by
              simp only [ShiftFiltration.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
                Fin.val_castSucc, Fin.is_lt]
              exact hmQ i')
              (fun j' hij ↦ by
                simp only [ShiftFiltration.snoc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
                exact hantiQ (Fin.castSucc_le_castSucc_iff.mp hij)) j) i
        · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [ShiftFiltration.snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
            exact hm₁ (Fin.last n)
          · simp only [ShiftFiltration.snoc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
            exact (hm₁ (Fin.last n)).trans (hmQ i')

private noncomputable def hnTowerSingle {slice : ℝ → ObjectProperty D} {E : D} (φ : ℝ)
    (hE : slice φ E) (hE0 : ¬ IsZero E) : HarderNarasimhanTower slice E :=
  { length := 1, obj := fun i ↦ if i.1 = 0 then 0 else E, grade := fun _ ↦ E, phase := fun _ ↦ φ
    isZero_zero := Limits.isZero_zero D, isoLast := Iso.refl E
    phase_strictAnti := fun _ _ hij ↦ by omega, grade_mem := fun _ ↦ hE
    not_isZero_grade := fun _ ↦ hE0, mor₁ := fun _ ↦ 0, mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E, mor₃ := fun _ ↦ 0
    distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }

private noncomputable def hnTowerSnoc {slice : ℝ → ObjectProperty D} {E E' A : D}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : D :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : D := if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg T.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  { length := T.length + 1, obj := objFn, grade := gradeFn,
    phase := fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ,
    isZero_zero := by simpa [objFn] using T.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length))),
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · simpa [Nat.lt_trans hij hj, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · simpa [Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2), hj] using hψ ⟨i.1, by omega⟩,
    grade_mem := fun i ↦ by dsimp [gradeFn]; split_ifs with hi; exacts [T.grade_mem ⟨i.1, hi⟩, hA],
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [T.not_isZero_grade ⟨i.1, hi⟩, hA0],
    mor₁ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hc_lt hi) ≫ T.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hs_lt hi) ≫ T.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    mor₃ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧',
    distinguished := fun i ↦ by
      by_cases hi : i.1 < T.length <;> simp only [hi, ↓reduceDIte]
      · exact isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp)) }

private def hnTowerInit {slice : ℝ → ObjectProperty D} {E : D} (T : HarderNarasimhanTower slice E)
    (hm : 1 < T.length) :
    HarderNarasimhanTower slice (T.obj (⟨T.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :
      Fin T.length).castSucc) :=
  { length := T.length - 1, obj := fun j ↦ T.obj (Fin.castLE (by omega) j)
    grade := fun j ↦ T.grade (Fin.castLE (Nat.sub_le _ _) j)
    phase := fun j ↦ T.phase (Fin.castLE (Nat.sub_le _ _) j), isZero_zero := T.isZero_zero
    isoLast := eqToIso (congr_arg T.obj (Fin.ext rfl))
    phase_strictAnti := fun _ _ hij ↦ T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
    grade_mem := fun j ↦ T.grade_mem (Fin.castLE (Nat.sub_le _ _) j)
    not_isZero_grade := fun j ↦ T.not_isZero_grade (Fin.castLE (Nat.sub_le _ _) j)
    mor₁ := fun j ↦ T.mor₁ (Fin.castLE (Nat.sub_le _ _) j)
    mor₂ := fun j ↦ T.mor₂ (Fin.castLE (Nat.sub_le _ _) j)
    mor₃ := fun j ↦ T.mor₃ (Fin.castLE (Nat.sub_le _ _) j)
    distinguished := fun j ↦ T.distinguished (Fin.castLE (Nat.sub_le _ _) j) }

private lemma exists_hnTower_of_antitone_shiftFiltration {A' : ObjectProperty D}
    [A'.IsClosedUnderIsomorphisms] [A'.IsTriangulatedClosed₂]
    (hneg : ∀ ⦃X Y : D⦄, A' X → A' Y → ∀ n : ℤ, n < 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0) :
    let slice : ℝ → ObjectProperty D := fun φ X ↦ IsZero X ∨ ∃ m : ℤ, φ = 1 + (m : ℝ) ∧ A' (X⟦-m⟧)
    ∀ (k : ℕ) (E : D) (S : ShiftFiltration A' k E), Antitone S.deg →
      ∃ T : HarderNarasimhanTower slice E, ∀ i, ∃ j, T.phase i = 1 + (S.deg j : ℝ) := by
  intro slice k; induction k with
  | zero =>
    intro E S _
    have hE0 := S.isZero_zero.of_iso S.isoLast.symm
    exact ⟨{
      length := 0, obj := fun _ ↦ 0, grade := Fin.elim0, phase := Fin.elim0
      isZero_zero := Limits.isZero_zero D, isoLast := (Limits.isZero_zero D).iso hE0
      phase_strictAnti := fun i ↦ Fin.elim0 i, grade_mem := fun i ↦ Fin.elim0 i
      not_isZero_grade := fun i ↦ Fin.elim0 i, mor₁ := fun i ↦ Fin.elim0 i
      mor₂ := fun i ↦ Fin.elim0 i, mor₃ := fun i ↦ Fin.elim0 i
      distinguished := fun i ↦ Fin.elim0 i }, fun i ↦ Fin.elim0 i⟩
  | succ k' ih =>
    intro E S hanti
    obtain ⟨T₀, hT₀⟩ := ih _ S.prefixOfSucc fun _ _ hij ↦
      hanti (Fin.castSucc_le_castSucc_iff.mp hij)
    have hΔlast := isomorphic_distinguished _ (S.distinguished (Fin.last k'))
      (Triangle.mk (S.mor₁ (Fin.last k') ≫ S.isoLast.hom)
        (S.isoLast.inv ≫ S.mor₂ (Fin.last k')) (S.mor₃ (Fin.last k')))
      (Triangle.isoMk _ _ (Iso.refl _) S.isoLast.symm (Iso.refl _) (by simp) (by simp) (by simp))
    by_cases hC0 : IsZero (S.cone (Fin.last k'))
    · have : IsIso (S.mor₁ (Fin.last k') ≫ S.isoLast.hom) :=
        (Triangle.isZero₃_iff_isIso₁ _ hΔlast).mp hC0
      exact ⟨{ T₀ with isoLast := T₀.isoLast ≪≫ asIso (S.mor₁ (Fin.last k') ≫ S.isoLast.hom) },
        fun i ↦ let ⟨j, hj⟩ := hT₀ i; ⟨j.castSucc, hj⟩⟩
    · let d := S.deg (Fin.last k')
      have hCslice : slice (1 + (d : ℝ)) (S.cone (Fin.last k')) :=
        Or.inr ⟨d, rfl, S.cone_mem (Fin.last k')⟩
      rcases Nat.eq_zero_or_pos T₀.length with hlen0 | hlenpos
      · have hpre0 : IsZero (S.obj (Fin.last k').castSucc) :=
          (T₀.isZero_zero.of_iso
            (eqToIso (congr_arg T₀.obj (Fin.ext (by simp [hlen0]))))).of_iso T₀.isoLast.symm
        have : IsIso (S.isoLast.inv ≫ S.mor₂ (Fin.last k')) :=
          (Triangle.isZero₁_iff_isIso₂ _ hΔlast).mp hpre0
        let eEC : E ≅ S.cone (Fin.last k') := asIso (S.isoLast.inv ≫ S.mor₂ (Fin.last k'))
        exact ⟨hnTowerSingle (1 + (d : ℝ))
          (Or.inr ⟨d, rfl,
            A'.prop_of_iso ((shiftFunctor D (-d)).mapIso eEC.symm) (S.cone_mem (Fin.last k'))⟩)
          (fun hZ ↦ hC0 (hZ.of_iso eEC.symm)), fun _ ↦ ⟨Fin.last k', rfl⟩⟩
      · let idx : Fin T₀.length := ⟨T₀.length - 1, Nat.sub_lt hlenpos zero_lt_one⟩
        obtain ⟨jLast, hjLast⟩ := hT₀ idx
        have hjLast' : T₀.phase idx = 1 + (S.deg jLast.castSucc : ℝ) := hjLast
        rcases lt_or_eq_of_le (show d ≤ S.deg jLast.castSucc from hanti (Fin.le_last _))
          with hlt | heq
        · have hψ : ∀ i : Fin T₀.length, 1 + (d : ℝ) < T₀.phase i := fun i ↦ by
            have h1 : T₀.phase idx ≤ T₀.phase i :=
              T₀.phase_strictAnti.antitone (Fin.le_def.mpr (by dsimp [idx]; omega))
            have h2 : (d : ℝ) < (S.deg jLast.castSucc : ℝ) := Int.cast_lt.mpr hlt
            linarith
          exact ⟨hnTowerSnoc T₀ hψ hCslice hC0 hΔlast, fun i ↦
            Fin.lastCases ⟨Fin.last k', by simp [hnTowerSnoc, d]⟩
              (fun i' ↦ let ⟨j, hj⟩ := hT₀ i'
                ⟨j.castSucc, by simpa [hnTowerSnoc, ShiftFiltration.prefixOfSucc] using hj⟩) i⟩
        · have hsucc : T₀.obj idx.succ = T₀.obj (Fin.last T₀.length) :=
            congr_arg T₀.obj (Fin.ext (by dsimp [idx]; omega))
          let g₁ := T₀.mor₁ idx ≫ eqToHom hsucc ≫ T₀.isoLast.hom
          have hT₀last := isomorphic_distinguished _ (T₀.distinguished idx)
            (Triangle.mk g₁ (T₀.isoLast.inv ≫ eqToHom hsucc.symm ≫ T₀.mor₂ idx) (T₀.mor₃ idx))
            (Triangle.isoMk _ _ (Iso.refl _) (eqToIso hsucc ≪≫ T₀.isoLast).symm (Iso.refl _)
              (by simp [g₁]) (by simp) (by simp))
          obtain ⟨G, v₁₃, _, h₁₃⟩ :=
            distinguished_cocone_triangle (g₁ ≫ S.mor₁ (Fin.last k') ≫ S.isoLast.hom)
          let o := someOctahedron rfl hT₀last hΔlast h₁₃
          have hG₁ : A' ((T₀.grade idx)⟦-d⟧) := by
            rcases T₀.grade_mem idx with h0 | ⟨m, hm, hAm⟩
            · exact (T₀.not_isZero_grade idx h0).elim
            · have hmd : m = d := Int.cast_injective (α := ℝ) (by
                have : (d : ℝ) = (S.deg jLast.castSucc : ℝ) := congr_arg Int.cast heq
                linarith)
              subst hmd; exact hAm
          have hG_mem : A' (G⟦-d⟧) :=
            A'.isoClosure_eq_self ▸ ObjectProperty.IsTriangulatedClosed₂.ext₂' _
              (Triangle.shift_distinguished _ o.mem (-d)) hG₁ (S.cone_mem (Fin.last k'))
          have hG_nz : ¬ IsZero G := fun hG0 ↦ by
            let T_oct := Triangle.mk o.m₁ o.m₃ (S.mor₃ (Fin.last k') ≫
              (shiftFunctor D (1 : ℤ)).map (T₀.isoLast.inv ≫ eqToHom hsucc.symm ≫ T₀.mor₂ idx))
            have hsh := Triangle.shift_distinguished T_oct o.mem (-d)
            have hiso : IsIso ((Triangle.shiftFunctor D (-d)).obj T_oct).mor₃ :=
              (Triangle.isZero₂_iff_isIso₃ _ hsh).mp ((shiftFunctor D (-d)).map_isZero hG0)
            let eBack : (T₀.grade idx)⟦-d⟧ ≅ (S.cone (Fin.last k'))⟦-d⟧⟦(-1 : ℤ)⟧ :=
              ((shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app _).symm ≪≫
                (shiftFunctor D (-1 : ℤ)).mapIso (@asIso _ _ _ _ _ hiso).symm
            have hzero := hneg hG₁ (S.cone_mem (Fin.last k')) (-1) (by omega) eBack.hom
            have hz : IsZero ((T₀.grade idx)⟦-d⟧) := (Limits.IsZero.iff_id_eq_zero _).mpr
              (by rw [← eBack.hom_inv_id, hzero, zero_comp])
            exact T₀.not_isZero_grade idx (((shiftFunctor D d).map_isZero hz).of_iso
              ((shiftFunctorCompIsoId D (-d) d (neg_add_cancel d)).app _).symm)
          rcases Nat.eq_zero_or_pos (T₀.length - 1) with hlen1 | hlen1pos
          · have hidx0 : T₀.obj idx.castSucc = T₀.obj 0 :=
              congr_arg T₀.obj (Fin.ext (by dsimp [idx]; omega))
            have : IsIso v₁₃ := (Triangle.isZero₁_iff_isIso₂ _ h₁₃).mp
              (T₀.isZero_zero.of_iso (eqToIso hidx0))
            let eEG : E ≅ G := asIso v₁₃
            exact ⟨hnTowerSingle (1 + (d : ℝ))
              (Or.inr ⟨d, rfl, A'.prop_of_iso ((shiftFunctor D (-d)).mapIso eEG.symm) hG_mem⟩)
              (fun hZ ↦ hG_nz (hZ.of_iso eEG.symm)), fun _ ↦ ⟨Fin.last k', rfl⟩⟩
          · have hmgt : 1 < T₀.length := by omega
            let pre := hnTowerInit T₀ hmgt
            have hψ : ∀ i : Fin pre.length, 1 + (d : ℝ) < pre.phase i := fun i ↦ by
              have hphase := T₀.phase_strictAnti (show Fin.castLE (Nat.sub_le _ _) i < idx from
                Fin.mk_lt_mk.mpr i.2)
              have hd_eq : (d : ℝ) = (S.deg jLast.castSucc : ℝ) := congr_arg Int.cast heq
              change 1 + (d : ℝ) < T₀.phase (Fin.castLE (Nat.sub_le _ _) i); linarith
            exact ⟨hnTowerSnoc pre hψ (Or.inr ⟨d, rfl, hG_mem⟩) hG_nz h₁₃,
              fun i ↦ Fin.lastCases ⟨Fin.last k', by simp [hnTowerSnoc, d]⟩
                (fun i' ↦ let ⟨j, hj⟩ := hT₀ (Fin.castLE (Nat.sub_le _ _) i')
                  ⟨j.castSucc, by dsimp [hnTowerSnoc]; rw [ite_eq_left i'.2]; exact hj⟩) i⟩

/-- If `F : C ⥤ D` is triangulated, `D` is generated by extensions of `F(C)`, and `t` is an
`F`-admissible bounded `t`-structure on `C`, then the extension closure `⟨F(t.heart)⟩` is the
heart of a bounded `t`-structure `t'` on `D`. -/
theorem exists_induced_of_isFunctorAdmissible {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    {t : TStructure C} (ht : t.IsFunctorAdmissible F)
    (hgen : (ObjectProperty.ofObj F.obj).extClosure = ⊤) :
    ∃ t' : TStructure D, t'.IsBounded ∧ t'.heart = (t.heart.map F).extClosure := by
  let A' : ObjectProperty D := (t.heart.map F).extClosure
  have hneg : ∀ ⦃X Y : D⦄, A' X → A' Y → ∀ n : ℤ, n < 0 → ∀ f : X ⟶ Y⟦n⟧, f = 0 :=
    hom_shift_neg_extClosure (A' := t.heart.map F) fun {X Y} ⟨A, hA, ⟨eX⟩⟩ ⟨B, hB, ⟨eY⟩⟩ n hn f ↦ by
      have h0 := ht.hom_shift_neg_eq_zero hA hB n hn (eX.hom ≫ f ≫ (shiftFunctor D n).map eY.inv)
      calc f = eX.inv ≫ (eX.hom ≫ f ≫ (shiftFunctor D n).map eY.inv) ≫
              (shiftFunctor D n).map eY.hom := by simp [assoc, ← Functor.map_comp]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
  let hS : Slicing D :=
    { slice := fun φ X ↦ IsZero X ∨ ∃ m : ℤ, φ = 1 + (m : ℝ) ∧ A' (X⟦-m⟧)
      isClosedUnderIsomorphisms := fun _ ↦ ⟨fun e h ↦ h.elim (fun h0 ↦ Or.inl (h0.of_iso e.symm))
        fun ⟨m, hm, hA⟩ ↦ Or.inr ⟨m, hm, A'.prop_of_iso ((shiftFunctor D (-m)).mapIso e) hA⟩⟩
      containsZero := fun _ ↦ ⟨⟨0, Limits.isZero_zero D, Or.inl (Limits.isZero_zero D)⟩⟩
      slice_shift := fun n φ X ↦ ⟨fun
          | .inl h0 => .inl (((shiftFunctor D (-n)).map_isZero h0).of_iso
              ((shiftFunctorCompIsoId D n (-n) (add_neg_cancel n)).app X).symm)
          | .inr ⟨m, hm, hA⟩ => .inr ⟨m - n, by push_cast; linarith,
              A'.prop_of_iso ((shiftFunctorAdd' D n (-m) (-(m - n)) (by omega)).symm.app X) hA⟩,
        fun
          | .inl h0 => .inl ((shiftFunctor D n).map_isZero h0)
          | .inr ⟨m, hm, hA⟩ => .inr ⟨m + n, by push_cast; linarith,
              A'.prop_of_iso ((shiftFunctorAdd' D n (-(m + n)) (-m) (by omega)).app X) hA⟩⟩
      hom_eq_zero := fun {_ _} hφ {X₁ X₂} hX₁ hX₂ f ↦ by
        rcases hX₁ with h0 | ⟨m₁, rfl, hA₁⟩; · exact h0.eq_of_src f 0
        rcases hX₂ with h0 | ⟨m₂, rfl, hA₂⟩; · exact h0.eq_of_tgt f 0
        have hlt : m₂ - m₁ < 0 := sub_neg.mpr (Int.cast_lt.mp (by
          have : (m₂ : ℝ) < (m₁ : ℝ) := by linarith
          exact this))
        let e := (shiftFunctorAdd' D (-m₂) (m₂ - m₁) (-m₁) (by omega)).symm.app X₂
        have h0 := hneg hA₁ hA₂ (m₂ - m₁) hlt ((shiftFunctor D (-m₁)).map f ≫ e.inv)
        exact (shiftFunctor D (-m₁)).map_injective (by
          rw [Functor.map_zero, ← comp_id ((shiftFunctor D (-m₁)).map f), ← e.inv_hom_id,
            ← assoc, h0, zero_comp])
      exists_harderNarasimhan := fun E ↦ by
        have hE : (ObjectProperty.ofObj F.obj).extClosure E := by rw [hgen]; trivial
        have _ : t.IsBounded := ht.isBounded
        obtain ⟨k, ⟨S⟩⟩ := exists_shiftFiltration_of_mem_extClosure (F := F) t hE
        let m : ℤ := if hk : 0 < k then Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ S.deg else 0
        obtain ⟨S', hanti, _⟩ := shiftFiltration_exists_antitone ht k E S m fun i ↦ by
          have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
          simp only [m, dite_eq_left hk]; exact Finset.inf'_le S.deg (Finset.mem_univ i)
        obtain ⟨T, _⟩ := exists_hnTower_of_antitone_shiftFiltration hneg k E
          { S' with cone_mem := fun i ↦ ObjectProperty.le_extClosure _ _ (S'.cone_mem i) } hanti
        exact ⟨T⟩ }
  refine ⟨hS.tStructure 0, inferInstance, ?_⟩
  ext X; rw [hS.tStructure_heart 0, zero_add]
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ := (hS.mem_sliceIoc_iff 0 1 X).mp hX
    have hmem : ∀ (j : ℕ) (hj : j ≤ T₁.length), A' (T₁.obj ⟨j, Nat.lt_succ_of_le hj⟩) := by
      intro j; induction j with
      | zero => intro _; exact A'.prop_of_isZero T₁.isZero_zero
      | succ j' ih =>
        intro hj; let idx : Fin T₁.length := ⟨j', hj⟩
        have hG : A' (T₁.grade idx) := by
          rcases T₁.grade_mem idx with h0 | ⟨m, hm, hAm⟩; · exact A'.prop_of_isZero h0
          have hlo := hT₁ idx
          have hhi : T₁.phase idx ≤ 1 := by rw [hS.tower_phase_eq T₁ T₂ idx]; exact hT₂ _
          have hm0 : m = 0 := by
            have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
            have h2 : (m : ℝ) ≤ (0 : ℝ) := by linarith
            have : (-1 : ℤ) < m := Int.cast_lt.mp (by exact_mod_cast h1)
            have : m ≤ (0 : ℤ) := Int.cast_le.mp (by exact_mod_cast h2)
            omega
          subst hm0; exact A'.prop_of_iso ((shiftFunctorZero D ℤ).app (T₁.grade idx)) hAm
        exact A'.isoClosure_eq_self ▸ ObjectProperty.IsTriangulatedClosed₂.ext₂' _
          (T₁.distinguished idx) (ih (Nat.le_of_succ_le hj)) hG
    exact A'.prop_of_iso T₁.isoLast (hmem T₁.length le_rfl)
  · by_cases h0 : IsZero X; · exact (hS.sliceIoc 0 1).prop_of_isZero h0
    let T := hnTowerSingle (slice := hS.slice) 1
      (Or.inr ⟨0, by norm_num, A'.prop_of_iso ((shiftFunctorZero D ℤ).symm.app X) hX⟩) h0
    exact ⟨⟨T, fun _ ↦ by dsimp [T, hnTowerSingle]; norm_num⟩, ⟨T, fun _ ↦ le_rfl⟩⟩

end AdmissibleHeartAndInducedTStructure
end TStructure

/-! ### Section 4: Nontrivial witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section AdmissibleHeartWitnesses
attribute [local instance] HasDerivedCategory.standard

/-- Positive witness: the standard bounded `t`-structure on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` is `𝟭`-admissible. -/
theorem isFunctorAdmissible_id_boundedDerivedRat :
    ((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).onBounded).IsFunctorAdmissible
      (𝟭 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))) :=
  ⟨inferInstance, fun {A B} hA hB _ hn f ↦
    ((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).onBounded).heart_hom_shift_neg_eq_zero
      (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) f hn,
    fun {_ _} _ _ g ↦ ⟨g, rfl⟩⟩

/-- Negative witness: the standard unbounded `t`-structure on `DerivedCategory (ModuleCat.{0} ℚ)`
is not `𝟭`-admissible because it fails boundedness. -/
theorem not_isFunctorAdmissible_id_derivedCategoryRat :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    ¬ (DerivedCategory.TStructure.t :
        TStructure (DerivedCategory (ModuleCat.{0} ℚ))).IsFunctorAdmissible
      (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) :=
  fun ht ↦ TStructure.not_isBounded_derivedCategory_rat ht.isBounded

/-- Negative witness: the direct-sum endofunctor `X ↦ X ⊞ X⟦1⟧` on
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` is not admissible for the standard bounded
`t`-structure because it fails negative-shift Hom vanishing on the heart. -/
theorem not_isFunctorAdmissible_addShift_boundedDerivedRat :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    let F : D ⥤ D :=
      { obj := fun X ↦ X ⊞ X⟦(1 : ℤ)⟧
        map := fun f ↦ biprod.map f (f⟦(1 : ℤ)⟧')
        map_id := fun _ ↦ biprod.hom_ext _ _ (by simp) (by simp)
        map_comp := fun _ _ ↦ biprod.hom_ext _ _ (by simp) (by simp) }
    ¬ ((DerivedCategory.TStructure.t
        (C := FGModuleCat.{0} ℚ)).onBounded).IsFunctorAdmissible F := by
  intro D F ht
  let t := (DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).onBounded
  let L : D := ⟨(DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ),
    ⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  have hLnz : ¬ IsZero L := fun hZ ↦
    one_ne_zero (ConcreteCategory.congr_hom ((IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0) (FGModuleCat.of ℚ ℚ)
      (DerivedCategory.Bounded.ι.map_isZero hZ)).eq_of_src (𝟙 (FGModuleCat.of ℚ ℚ)) 0) 1)
  have hLheart : t.heart L :=
    (t.mem_heart_iff L).mpr
      ⟨⟨((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).le_iff_isLE L.obj 0).mpr
          inferInstance⟩,
       ⟨((DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).ge_iff_isGE L.obj 0).mpr
          inferInstance⟩⟩
  let g : F.obj L ⟶ (F.obj L)⟦(-1 : ℤ)⟧ :=
    biprod.fst ≫ ((shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app L).inv ≫
      (biprod.inr (X := L) (Y := L⟦(1 : ℤ)⟧))⟦(-1 : ℤ)⟧'
  have hg0 : g = 0 := ht.hom_shift_neg_eq_zero hLheart hLheart (-1) (by omega) g
  have hid0 : 𝟙 L = 0 := by
    have hcomp := congr_arg (fun u ↦ biprod.inl ≫ u ≫
      (biprod.snd (X := L) (Y := L⟦(1 : ℤ)⟧))⟦(-1 : ℤ)⟧' ≫
      ((shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app L).hom) hg0
    simp only [g, comp_zero, zero_comp, assoc] at hcomp
    rw [biprod.inl_fst_assoc, ← Functor.map_comp_assoc, biprod.inr_snd, Functor.map_id,
      id_comp, Iso.inv_hom_id] at hcomp
    exact hcomp
  exact hLnz ((IsZero.iff_id_eq_zero L).mpr hid0)

end AdmissibleHeartWitnesses

end Triangulated

end CategoryTheory
