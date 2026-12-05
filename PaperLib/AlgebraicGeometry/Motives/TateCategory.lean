module

public import PaperLib.AlgebraicGeometry.Motives.PureMotive
public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import Mathlib.Data.List.TFAE
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear

import Mathlib.Tactic.TFAE
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.CategoryTheory.Linear.Biproduct

/-!
# Abstract Tate Motive Categories, Split Tate Rank, Multiplicity, and Reduced Motives

Abstract categorical framework for Tate motives (`TateMotiveCategory`, `AdditivePureMotive`
realization), split Tate rank and twist multiplicities (`IsSplitTate`, `tateRank`,
`tateMultiplicity`, Hom finiteness), multiplicity and upper/lower/outer retract calculus,
reduced motives via `TauCeti.MorphismIdeal`, and concrete `[Nontrivial]` witnesses.

## Main declarations

* `TateMotiveCategory`, `tateObj`, `chowCohom`, `chowHom`, `tateObjZeroIso`,
  `tateShiftTateObjIso`, `tateShiftMapEquiv`, `tateObjEndLinearEquiv`,
  `additivePureMotiveTateMotiveCategory`
* `IsSplitTate`, `card_fiber_eq_of_tateBiproduct_iso`, `card_eq_of_tateBiproduct_iso`,
  `tateRank`, `tateRank_def`, `tateMultiplicity`, `tateMultiplicity_def`,
  `finite_hom_of_isSplitTate`, `finite_end_of_isSplitTate`
* `IsUpper`, `IsLower`, `IsOuter`, `motiveMult`, `motiveComult`, `degreeMap`, `codegreeMap`,
  `isUpperRetract_tfae`, `isLowerRetract_tfae`, `isUpperRetract_zeroCycles_tfae`,
  `isLowerRetract_codim_tfae`, `nontrivial_chowCohom_iff_exists_eq`,
  `nontrivial_chowHom_iff_exists_eq`, `isUpper_iff_tateMultiplicity_zero_pos`,
  `isLower_iff_tateMultiplicity_dim_pos`
* `reducedFunctor`, `reducedKaroubiFunctor`, `finite_end_reducedKaroubi_of_finite_end`,
  `additivePureMotiveModuleCatTateMotiveCategory`, `tateCategory_rat_splitTate_and_outer_witness`
-/

@[expose] public section

open scoped BigOperators ZeroObject
namespace CategoryTheory
open Limits Idempotents
open PaperLib.CategoryTheory (GradedLinear GradedShiftClosure moduleCatTrivialGradedLinear)
universe w v v' u u'

/-! ### Part 1: Abstract Tate Motive Categories -/

/-- A `Λ`-linear additive, idempotent-complete category `M` with finite biproducts equipped with a
unit Tate object `tateUnit` and a `ℤ`-family of `Λ`-linear shift autoequivalences `tateShift r`
satisfying `End(tateUnit) ≃ₗ[Λ] Λ` and `Hom(tateUnit, tateUnit(r)) = 0` for `r ≠ 0`. -/
class TateMotiveCategory (Λ : Type w) [CommRing Λ] (M : Type u)
    [Category.{v} M] [Preadditive M] [Linear Λ M]
    [HasFiniteBiproducts M] [IsIdempotentComplete M] where
  /-- The unit Tate object $\Lambda(0)$. -/
  tateUnit : M
  /-- The `r`-th Tate shift autoequivalence $N \mapsto N(r)$. -/
  tateShift (r : ℤ) : M ≌ M
  /-- Each Tate shift functor is additive. -/
  tateShiftAdditive (r : ℤ) : (tateShift r).functor.Additive
  /-- Each Tate shift functor is `Λ`-linear. -/
  tateShiftLinear (r : ℤ) : (tateShift r).functor.Linear Λ
  /-- Canonical identification of the zero shift with the identity functor. -/
  tateShiftZero : (tateShift 0).functor ≅ 𝟭 M
  /-- Canonical additivity isomorphism $(N(r))(s) \cong N(r + s)$. -/
  tateShiftAdd (r s : ℤ) :
    (tateShift r).functor ⋙ (tateShift s).functor ≅ (tateShift (r + s)).functor
  /-- Canonical `Λ`-linear equivalence $\mathrm{End}(\Lambda(0)) \simeq \Lambda$. -/
  endTateUnitLinearEquiv : (tateUnit ⟶ tateUnit) ≃ₗ[Λ] Λ
  /-- The identity endomorphism of `tateUnit` maps to `1 : Λ`. -/
  endTateUnit_id : endTateUnitLinearEquiv (𝟙 tateUnit) = 1
  /-- Vanishing of morphisms $\mathrm{Hom}(\Lambda(0), \Lambda(r)) = 0$ for $r \neq 0$. -/
  hom_tateUnit_tateShift_eq_zero {r : ℤ} (hr : r ≠ 0) :
    Subsingleton (tateUnit ⟶ (tateShift r).functor.obj tateUnit)

attribute [instance] TateMotiveCategory.tateShiftAdditive TateMotiveCategory.tateShiftLinear

section BasicTate
open TateMotiveCategory
variable (Λ : Type w) [CommRing Λ] {M : Type u} [Category.{v} M] [Preadditive M] [Linear Λ M]
  [HasFiniteBiproducts M] [IsIdempotentComplete M] [TateMotiveCategory Λ M]

/-- The `r`-th Tate motive `Λ(r) := (tateShift r).functor.obj tateUnit`. -/
def tateObj (r : ℤ) : M := (tateShift (Λ := Λ) r).functor.obj (tateUnit (Λ := Λ))

/-- Definitional unfolding of `tateObj`. -/
theorem tateObj_def (r : ℤ) :
    tateObj Λ (M := M) r = (tateShift (Λ := Λ) r).functor.obj (tateUnit (Λ := Λ)) := rfl

/-- The `i`-th motivic Chow cohomology group `Ch^i(X) := (X ⟶ Λ(i))`. -/
abbrev chowCohom (X : M) (i : ℤ) : Type v := X ⟶ tateObj Λ i

/-- The `i`-th motivic Chow homology group `Ch_i(X) := (Λ(i) ⟶ X)`. -/
abbrev chowHom (X : M) (i : ℤ) : Type v := tateObj Λ i ⟶ X

/-- Canonical isomorphism `tateObj Λ 0 ≅ tateUnit`. -/
def tateObjZeroIso : tateObj Λ (M := M) 0 ≅ tateUnit (Λ := Λ) :=
  (tateShiftZero (Λ := Λ) (M := M)).app (tateUnit (Λ := Λ))

/-- Canonical isomorphism `(tateShift r).functor.obj (tateObj Λ m) ≅ tateObj Λ (m + r)`. -/
def tateShiftTateObjIso (m r : ℤ) :
    (tateShift (Λ := Λ) (M := M) r).functor.obj (tateObj Λ (M := M) m) ≅
      tateObj Λ (M := M) (m + r) :=
  (tateShiftAdd (Λ := Λ) (M := M) m r).app (tateUnit (Λ := Λ))

/-- `Λ`-linear isomorphism on Hom spaces induced by the autoequivalence `tateShift r`. -/
noncomputable def tateShiftMapEquiv (r : ℤ) (X Y : M) : (X ⟶ Y) ≃ₗ[Λ]
    ((tateShift (Λ := Λ) (M := M) r).functor.obj X ⟶
      (tateShift (Λ := Λ) (M := M) r).functor.obj Y) :=
  LinearEquiv.ofBijective ((tateShift (Λ := Λ) (M := M) r).functor.mapLinearMap Λ)
    ⟨fun _ _ h ↦ (tateShift (Λ := Λ) (M := M) r).functor.map_injective h,
     fun g ↦ (tateShift (Λ := Λ) (M := M) r).functor.map_surjective g⟩

/-- Identification `(tateObj Λ m ⟶ tateObj Λ m) ≃ₗ[Λ] Λ`. -/
noncomputable def tateObjEndLinearEquiv (m : ℤ) : (tateObj Λ (M := M) m ⟶ tateObj Λ m) ≃ₗ[Λ] Λ :=
  (tateShiftMapEquiv Λ m (tateUnit (Λ := Λ)) (tateUnit (Λ := Λ))).symm ≪≫ₗ
    endTateUnitLinearEquiv (Λ := Λ) (M := M)

/-- The identity endomorphism of `tateObj Λ m` corresponds to `1 : Λ`. -/
@[simp, grind =] theorem tateObjEndLinearEquiv_id (m : ℤ) :
    tateObjEndLinearEquiv Λ (M := M) m (𝟙 (tateObj Λ m)) = 1 := by
  let e := tateShiftMapEquiv Λ m (tateUnit (Λ := Λ) (M := M)) (tateUnit (Λ := Λ) (M := M))
  have hsymm : e.symm (𝟙 _) = 𝟙 (tateUnit (Λ := Λ)) := e.injective <| by
    rw [e.apply_symm_apply]; exact ((tateShift (Λ := Λ) (M := M) m).functor.map_id _).symm
  change endTateUnitLinearEquiv (e.symm (𝟙 _)) = 1; rw [hsymm, endTateUnit_id]

/-- Identification `(tateObj Λ m ⟶ tateObj Λ n) ≃ₗ[Λ] Λ` whenever `m = n`. -/
noncomputable def tateObjHomLinearEquiv {m n : ℤ} (h : m = n) :
    (tateObj Λ (M := M) m ⟶ tateObj Λ n) ≃ₗ[Λ] Λ := h ▸ tateObjEndLinearEquiv Λ (M := M) m

/-- Off-diagonal Hom spaces between Tate objects are subsingletons. -/
theorem subsingleton_hom_tateObj_of_ne {m n : ℤ} (h : m ≠ n) :
    Subsingleton (tateObj Λ (M := M) m ⟶ tateObj Λ n) := by
  let isoL := tateShiftTateObjIso Λ (M := M) m (-m) ≪≫
    eqToIso (congrArg (tateObj Λ (M := M)) (add_neg_cancel m)) ≪≫ tateObjZeroIso Λ
  let isoR := tateShiftTateObjIso Λ (M := M) n (-m) ≪≫
    eqToIso (congrArg (tateObj Λ (M := M)) (sub_eq_add_neg n m).symm)
  have : Subsingleton (tateUnit (Λ := Λ) (M := M) ⟶ tateObj Λ (n - m)) :=
    hom_tateUnit_tateShift_eq_zero (sub_ne_zero.mpr h.symm)
  exact (tateShiftMapEquiv Λ (-m) (tateObj Λ m) (tateObj Λ n) ≪≫ₗ
    Linear.homCongr Λ isoL isoR).toEquiv.subsingleton

/-- Every morphism `tateObj Λ m ⟶ tateObj Λ n` vanishes when `m ≠ n`. -/
theorem hom_tateObj_eq_zero_of_ne {m n : ℤ} (h : m ≠ n) (f : tateObj Λ (M := M) m ⟶ tateObj Λ n) :
    f = 0 := @Subsingleton.elim _ (subsingleton_hom_tateObj_of_ne Λ h) f 0

/-- Over a nontrivial coefficient ring `Λ`, no Tate object `tateObj Λ m` is zero. -/
theorem not_isZero_tateObj [Nontrivial Λ] (m : ℤ) : ¬ IsZero (tateObj Λ (M := M) m) := fun hZ ↦ by
  have : Subsingleton (tateObj Λ (M := M) m ⟶ tateObj Λ m) := ⟨hZ.eq_of_src⟩
  have : Subsingleton Λ := (tateObjEndLinearEquiv Λ (M := M) m).symm.toEquiv.subsingleton
  exact false_of_nontrivial_of_subsingleton Λ
end BasicTate

/-! ### Part 2: Canonical `TateMotiveCategory` Instance on `AdditivePureMotive` -/

namespace AdditivePureMotive
section TwistEquivalence
variable (R : Type w) [Semiring R]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]

private lemma matDiag_mul_inv {A : Type u'} [Category.{v} A] [Preadditive A] {ι : Type} [Fintype ι]
    [DecidableEq ι] {X Y : ι → A} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ X i)
    (hfg : ∀ i, f i ≫ g i = 𝟙 (X i)) (i j : ι) :
    ∑ k : ι, (if h : i = k then f i ≫ eqToHom (congrArg Y h) else 0) ≫
      (if h : k = j then g k ≫ eqToHom (congrArg X h) else 0) =
      if h : i = j then eqToHom (congrArg X h) else 0 := by
  rw [Finset.sum_eq_single j]
  · by_cases h : i = j
    · subst h; simp [hfg]
    · simp [h]
  · intro k _ hkj; simp [hkj]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Natural isomorphism `F.mapMat_ ≅ G.mapMat_` induced by `α : F ≅ G`. -/
noncomputable def mapMatNatIso {A : Type u'} [Category.{v} A] [Preadditive A]
    {F G : A ⥤ A} [F.Additive] [G.Additive] (α : F ≅ G) : F.mapMat_ ≅ G.mapMat_ :=
  NatIso.ofComponents
    (fun X ↦ by
      cases X with | mk ι X =>
      classical
      exact
        { hom := fun i j ↦
            if h : i = j then α.hom.app (X i) ≫ eqToHom (congrArg (fun k ↦ G.obj (X k)) h) else 0
          inv := fun i j ↦
            if h : i = j then α.inv.app (X i) ≫ eqToHom (congrArg (fun k ↦ F.obj (X k)) h) else 0
          hom_inv_id := by
            ext i j; exact matDiag_mul_inv (fun k ↦ α.hom.app (X k)) (fun k ↦ α.inv.app (X k))
              (fun k ↦ α.hom_inv_id_app (X k)) i j
          inv_hom_id := by
            ext i j; exact matDiag_mul_inv (fun k ↦ α.inv.app (X k)) (fun k ↦ α.hom.app (X k))
              (fun k ↦ α.inv_hom_id_app (X k)) i j })
    (fun {X Y} f ↦ by
      classical
      cases X with | mk ι X => cases Y with | mk κ Y =>
      ext (i : ι) (j : κ)
      change ∑ k : κ, F.map (f i k) ≫ (if h : k = j then
          α.hom.app (Y k) ≫ eqToHom (congrArg (fun t ↦ G.obj (Y t)) h) else 0) =
        ∑ k : ι, (if h : i = k then
          α.hom.app (X i) ≫ eqToHom (congrArg (fun t ↦ G.obj (X t)) h) else 0) ≫ G.map (f k j)
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i] <;>
        first | (simp; done) | (intro k _ hk; simp [hk, Ne.symm hk]))

/-- Natural isomorphism `tateTwist R C 0 ≅ 𝟭 (AdditivePureMotive R C)`. -/
noncomputable def tateTwistZeroIso : tateTwist R C 0 ≅ 𝟭 (AdditivePureMotive R C) :=
  let h0 : DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C (0 : ℤ)) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun X ↦
      ⟨⟨𝟙 X.obj.obj, (GradedShiftClosure.mem_homPiece_iff (R := R) (ι := ℤ)).mpr <| by
          change 𝟙 X.obj.obj ∈ GradedLinear.homPiece R ℤ X.obj.obj X.obj.obj
            (0 + (X.obj.shift - (X.obj.shift + 0)))
          rw [add_zero, sub_self, add_zero]; exact GradedLinear.id_mem_homPiece X.obj.obj⟩,
       ⟨𝟙 X.obj.obj, (GradedShiftClosure.mem_homPiece_iff (R := R) (ι := ℤ)).mpr <| by
          change 𝟙 X.obj.obj ∈ GradedLinear.homPiece R ℤ X.obj.obj X.obj.obj
            (0 + ((X.obj.shift + 0) - X.obj.shift))
          rw [add_zero, sub_self, add_zero]; exact GradedLinear.id_mem_homPiece X.obj.obj⟩,
       Subtype.ext (Category.id_comp _), Subtype.ext (Category.id_comp _)⟩)
      (fun f ↦ Subtype.ext <| by change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
  let hId : (functorExtension₂ (Mat_ (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))) _).obj
      (𝟭 _) ≅ 𝟭 (AdditivePureMotive R C) :=
    NatIso.ofComponents (fun P ↦
      have h3 : P.p ≫ P.p ≫ P.p = P.p := by rw [P.idem, P.idem]
      ⟨{ f := P.p, comm := h3 }, { f := P.p, comm := h3 },
       Karoubi.hom_ext _ _ P.idem, Karoubi.hom_ext _ _ P.idem⟩)
      (fun f ↦ Karoubi.hom_ext _ _ ((Karoubi.comp_p f).trans (Karoubi.p_comp f).symm))
  (functorExtension₂ _ _).mapIso (mapMatNatIso h0 ≪≫ Functor.mapMatId) ≪≫ hId

/-- Natural isomorphism `tateTwist R C r ⋙ tateTwist R C s ≅ tateTwist R C (r + s)`. -/
noncomputable def tateTwistCompIso (r s : ℤ) :
    tateTwist R C r ⋙ tateTwist R C s ≅ tateTwist R C (r + s) :=
  let F₀ := DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C r)
  let G₀ := DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C s)
  let hAdd : F₀ ⋙ G₀ ≅ DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C (r + s)) :=
    NatIso.ofComponents (fun X ↦
      ⟨⟨𝟙 X.obj.obj, (GradedShiftClosure.mem_homPiece_iff (R := R) (ι := ℤ)).mpr <| by
          change 𝟙 X.obj.obj ∈ GradedLinear.homPiece R ℤ X.obj.obj X.obj.obj
            (0 + ((X.obj.shift + (r + s)) - (X.obj.shift + r + s)))
          rw [add_assoc, sub_self, add_zero]; exact GradedLinear.id_mem_homPiece X.obj.obj⟩,
       ⟨𝟙 X.obj.obj, (GradedShiftClosure.mem_homPiece_iff (R := R) (ι := ℤ)).mpr <| by
          change 𝟙 X.obj.obj ∈ GradedLinear.homPiece R ℤ X.obj.obj X.obj.obj
            (0 + ((X.obj.shift + r + s) - (X.obj.shift + (r + s))))
          rw [add_assoc, sub_self, add_zero]; exact GradedLinear.id_mem_homPiece X.obj.obj⟩,
       Subtype.ext (Category.id_comp _), Subtype.ext (Category.id_comp _)⟩)
      (fun f ↦ Subtype.ext <| by change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
  let hComp : (functorExtension₂ _ _).obj F₀.mapMat_ ⋙ (functorExtension₂ _ _).obj G₀.mapMat_ ≅
      (functorExtension₂ _ _).obj (F₀.mapMat_ ⋙ G₀.mapMat_) :=
    NatIso.ofComponents (fun P ↦
      let p := G₀.mapMat_.map (F₀.mapMat_.map P.p)
      have h2 : p ≫ p = p := by rw [← G₀.mapMat_.map_comp, ← F₀.mapMat_.map_comp, P.idem]
      have h3 : p ≫ p ≫ p = p := by rw [h2, h2]
      ⟨{ f := p, comm := h3 }, { f := p, comm := h3 },
       Karoubi.hom_ext _ _ h2, Karoubi.hom_ext _ _ h2⟩)
      (fun f ↦ Karoubi.hom_ext _ _ <| by
        change G₀.mapMat_.map (F₀.mapMat_.map f.f) ≫ G₀.mapMat_.map (F₀.mapMat_.map _) =
          G₀.mapMat_.map (F₀.mapMat_.map _) ≫ G₀.mapMat_.map (F₀.mapMat_.map f.f)
        rw [← G₀.mapMat_.map_comp, ← F₀.mapMat_.map_comp, Karoubi.comp_p,
          ← G₀.mapMat_.map_comp, ← F₀.mapMat_.map_comp, Karoubi.p_comp])
  hComp ≪≫ (functorExtension₂ _ _).mapIso ((Functor.mapMatComp F₀ G₀).symm ≪≫ mapMatNatIso hAdd)

/-- The `r`-th Tate twist self-equivalence of `AdditivePureMotive R C`. -/
noncomputable def tateTwistEquivalence (r : ℤ) : AdditivePureMotive R C ≌ AdditivePureMotive R C :=
  Equivalence.mk (tateTwist R C r) (tateTwist R C (-r))
    ((tateTwistZeroIso R C).symm ≪≫ eqToIso (by rw [← add_neg_cancel r]) ≪≫
      (tateTwistCompIso R C r (-r)).symm)
    (tateTwistCompIso R C (-r) r ≪≫ eqToIso (by rw [neg_add_cancel r]) ≪≫ tateTwistZeroIso R C)

/-- The forward functor of `tateTwistEquivalence R C r` is `tateTwist R C r`. -/
@[simp, grind =] theorem tateTwistEquivalence_functor (r : ℤ) :
    (tateTwistEquivalence R C r).functor = tateTwist R C r := rfl

/-- Canonical iso `(tateTwist R C r).obj (ofObjShift R C X m) ≅ ofObjShift R C X (m + r)`. -/
noncomputable def tateTwistOfObjShiftIso (X : C) (m r : ℤ) :
    (tateTwist R C r).obj (ofObjShift R C X m) ≅ ofObjShift R C X (m + r) := by
  let F := (DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C r)).mapMat_
  let Y := (Mat_.embedding (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))).obj ⟨⟨X, m⟩⟩
  exact eqToIso (show (⟨F.obj Y, F.map (𝟙 Y), _⟩ : Karoubi _) = ⟨F.obj Y, 𝟙 (F.obj Y), _⟩ by
    congr; exact F.map_id Y)

end TwistEquivalence
end AdditivePureMotive

/-- Canonical `TateMotiveCategory` structure on `AdditivePureMotive Λ C`. -/
@[instance_reducible]
noncomputable def additivePureMotiveTateMotiveCategory (Λ : Type w) [CommRing Λ]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear Λ C] [GradedLinear Λ ℤ C]
    (oneObj : C) (h0 : GradedLinear.GrHom Λ ℤ oneObj oneObj 0 ≃ₗ[Λ] Λ)
    (h1 : h0 ⟨𝟙 oneObj, GradedLinear.id_mem_homPiece oneObj⟩ = 1)
    (hne : ∀ r : ℤ, r ≠ 0 → Subsingleton (GradedLinear.GrHom Λ ℤ oneObj oneObj r)) :
    TateMotiveCategory Λ (AdditivePureMotive Λ C) where
  tateUnit := AdditivePureMotive.ofObjShift Λ C oneObj 0
  tateShift r := AdditivePureMotive.tateTwistEquivalence Λ C r
  tateShiftAdditive r := inferInstanceAs ((AdditivePureMotive.tateTwist Λ C r).Additive)
  tateShiftLinear r := inferInstanceAs ((AdditivePureMotive.tateTwist Λ C r).Linear Λ)
  tateShiftZero := AdditivePureMotive.tateTwistZeroIso Λ C
  tateShiftAdd r s := AdditivePureMotive.tateTwistCompIso Λ C r s
  endTateUnitLinearEquiv :=
    AdditivePureMotive.ofObjShiftHomLinearEquiv Λ C oneObj oneObj 0 0 ≪≫ₗ h0
  endTateUnit_id := by
    have hid : (AdditivePureMotive.ofObjShiftHomLinearEquiv Λ C oneObj oneObj 0 0).symm
        ⟨𝟙 oneObj, GradedLinear.id_mem_homPiece oneObj⟩ =
        𝟙 (AdditivePureMotive.ofObjShift Λ C oneObj 0) := by
      change (toKaroubi _).map ((Mat_.embedding _).map (𝟙 _)) = 𝟙 _
      rw [Functor.map_id, Functor.map_id]
    change h0 (AdditivePureMotive.ofObjShiftHomLinearEquiv Λ C oneObj oneObj 0 0
      (𝟙 (AdditivePureMotive.ofObjShift Λ C oneObj 0))) = 1
    rw [← hid, LinearEquiv.apply_symm_apply, h1]
  hom_tateUnit_tateShift_eq_zero {r} hr := by
    let e := Linear.homCongr Λ (Iso.refl (AdditivePureMotive.ofObjShift Λ C oneObj 0))
        (AdditivePureMotive.tateTwistOfObjShiftIso Λ C oneObj 0 r) ≪≫ₗ
      AdditivePureMotive.ofObjShiftHomLinearEquiv Λ C oneObj oneObj 0 (0 + r)
    have : Subsingleton (GradedLinear.GrHom Λ ℤ oneObj oneObj ((0 + r) - 0)) := by
      rw [zero_add, sub_zero]; exact hne r hr
    exact e.toEquiv.subsingleton

/-! ### Part 3: Split Tate Motives, Twist Multiplicities, Rank, and Hom Finiteness -/

section SplitTate
open TateMotiveCategory
variable (Λ : Type w) [CommRing Λ] {M : Type u} [Category.{v} M] [Preadditive M] [Linear Λ M]
  [HasFiniteBiproducts M] [IsIdempotentComplete M] [TateMotiveCategory Λ M]

/-- An object `X : M` is a *split Tate motive* if it is isomorphic to a finite biproduct of Tate
objects `tateObj Λ (a i)`. -/
def IsSplitTate (X : M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℤ), Nonempty (X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i))

/-- Definitional characterization of `IsSplitTate`. -/
@[simp, grind =] theorem isSplitTate_iff (X : M) : IsSplitTate Λ X ↔
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℤ), Nonempty (X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) :=
  Iff.rfl

/-- Every zero object is a split Tate motive. -/
theorem isSplitTate_of_isZero {Z : M} (hZ : IsZero Z) : IsSplitTate Λ Z :=
  ⟨Fin 0, inferInstance, fun i ↦ i.elim0,
    ⟨hZ.iso (TauCeti.isZero_biproduct_of_isEmpty fun i : Fin 0 ↦ tateObj Λ i.elim0)⟩⟩

/-- The canonical zero object is a split Tate motive. -/
theorem isSplitTate_zero : IsSplitTate Λ (0 : M) := isSplitTate_of_isZero Λ (isZero_zero M)

/-- Every Tate object `tateObj Λ r` is a split Tate motive. -/
theorem isSplitTate_tateObj (r : ℤ) : IsSplitTate Λ (tateObj Λ (M := M) r) :=
  ⟨Fin 1, inferInstance, fun _ ↦ r,
    ⟨(biproductUniqueIso (fun _ : Fin 1 ↦ tateObj Λ (M := M) r)).symm⟩⟩

variable {Λ}
/-- `IsSplitTate` is invariant under isomorphism. -/
theorem IsSplitTate.of_iso {X Y : M} (hX : IsSplitTate Λ X) (e : X ≅ Y) : IsSplitTate Λ Y := by
  rcases hX with ⟨ι, hι, a, ⟨iso⟩⟩; exact ⟨ι, hι, a, ⟨e.symm ≪≫ iso⟩⟩

private noncomputable def biprodTateObjIso [HasBinaryBiproducts M] {ι κ : Type}
    [Fintype ι] [Fintype κ] {X Y : M} {a : ι → ℤ} {b : κ → ℤ}
    (eX : X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) (eY : Y ≅ ⨁ fun j : κ ↦ tateObj Λ (b j)) :
    (X ⊞ Y) ≅ ⨁ fun k : ι ⊕ κ ↦ tateObj Λ (Sum.elim a b k) :=
  biprod.mapIso eX eY ≪≫ (TauCeti.biproductSumIso (fun i : ι ↦ tateObj Λ (a i))
    (fun j : κ ↦ tateObj Λ (b j))).symm ≪≫ biproduct.mapIso fun k ↦ by cases k <;> exact Iso.refl _

/-- Binary biproducts of split Tate motives are split Tate. -/
theorem IsSplitTate.biprod [HasBinaryBiproducts M] {X Y : M}
    (hX : IsSplitTate Λ X) (hY : IsSplitTate Λ Y) : IsSplitTate Λ (X ⊞ Y) := by
  rcases hX with ⟨ι, _, a, ⟨eX⟩⟩; rcases hY with ⟨κ, _, b, ⟨eY⟩⟩
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim a b, ⟨biprodTateObjIso eX eY⟩⟩

private noncomputable def biproductTateObjIso {A : Type} [Fintype A] {f : A → M}
    (ι : A → Type) [∀ a, Fintype (ι a)] (t : ∀ a, ι a → ℤ)
    (e : ∀ a, f a ≅ ⨁ fun i : ι a ↦ tateObj Λ (t a i)) :
    (⨁ f) ≅ ⨁ fun p : Σ a : A, ι a ↦ tateObj Λ (t p.1 p.2) := by
  let g : (Σ a : A, ι a) → ℤ := fun p ↦ t p.1 p.2
  let hom : (⨁ f) ⟶ (⨁ fun p : Σ a : A, ι a ↦ tateObj Λ (g p)) := biproduct.desc fun a ↦
    (e a).hom ≫ biproduct.desc fun i ↦ biproduct.ι (fun p : Σ a : A, ι a ↦ tateObj Λ (g p)) ⟨a, i⟩
  let inv : (⨁ fun p : Σ a : A, ι a ↦ tateObj Λ (g p)) ⟶ (⨁ f) := biproduct.desc fun p ↦
    biproduct.ι (fun i ↦ tateObj Λ (t p.1 i)) p.2 ≫ (e p.1).inv ≫ biproduct.ι f p.1
  refine ⟨hom, inv, ?_, by apply biproduct.hom_ext'; intro ⟨a, i⟩; simp [inv, hom, g]⟩
  apply biproduct.hom_ext'; intro a; rw [biproduct.ι_desc_assoc, Category.assoc]
  have hmid : (biproduct.desc (f := fun i ↦ tateObj Λ (t a i))
      fun i ↦ biproduct.ι (fun p : Σ a : A, ι a ↦ tateObj Λ (g p)) ⟨a, i⟩) ≫ inv =
      (e a).inv ≫ biproduct.ι f a := by apply biproduct.hom_ext'; intro i; simp [inv, g]
  rw [hmid, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]

/-- Finite biproducts of split Tate motives are split Tate. -/
theorem IsSplitTate.biproduct {A : Type} [Finite A] {f : A → M} (hf : ∀ a, IsSplitTate Λ (f a)) :
    IsSplitTate Λ (⨁ f) := by
  let : Fintype A := Fintype.ofFinite A; choose ι hι t he using hf
  exact ⟨Σ a : A, ι a, inferInstance, fun p ↦ t p.1 p.2,
    ⟨biproductTateObjIso ι t fun a ↦ Classical.choice (he a)⟩⟩

private noncomputable def tateShiftBiproductIso {ι : Type} [Fintype ι] {X : M} {a : ι → ℤ}
    (e : X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) (r : ℤ) :
    (tateShift (Λ := Λ) r).functor.obj X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i + r) :=
  (tateShift (Λ := Λ) r).functor.mapIso e ≪≫ (tateShift (Λ := Λ) r).functor.mapBiproduct _ ≪≫
    biproduct.mapIso fun i ↦ tateShiftTateObjIso Λ (a i) r

/-- Tate shifts of split Tate motives are split Tate. -/
theorem IsSplitTate.tateShift {X : M} (hX : IsSplitTate Λ X) (r : ℤ) :
    IsSplitTate Λ ((tateShift (Λ := Λ) r).functor.obj X) := by
  rcases hX with ⟨ι, hι, a, ⟨e⟩⟩; exact ⟨ι, hι, fun i ↦ a i + r, ⟨tateShiftBiproductIso e r⟩⟩

private theorem not_isSplitTate_tateShift {X : M} (hX : ¬ IsSplitTate Λ X) (r : ℤ) :
    ¬ IsSplitTate Λ ((tateShift (Λ := Λ) r).functor.obj X) := fun h ↦
  hX <| (h.tateShift (-r)).of_iso <| (tateShiftAdd (Λ := Λ) r (-r)).app X ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫ (tateShiftZero (Λ := Λ)).app X

/-- **Twist-multiplicity uniqueness**: over `[Nontrivial Λ]`, `⨁ i, Λ(a i) ≅ ⨁ j, Λ(b j)`
preserves fiber cardinalities for every twist `m : ℤ`. -/
theorem card_fiber_eq_of_tateBiproduct_iso [Nontrivial Λ] {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : ι → ℤ} {b : κ → ℤ}
    (e : (⨁ fun i : ι ↦ tateObj Λ (M := M) (a i)) ≅ ⨁ fun j : κ ↦ tateObj Λ (b j)) (m : ℤ) :
    Fintype.card {i : ι // a i = m} = Fintype.card {j : κ // b j = m} := by
  have hpi : ∀ {α : Type} [Fintype α] (s : α → ℤ),
      ((i : α) → (tateObj Λ (M := M) m ⟶ tateObj Λ (s i))) ≃ₗ[Λ] ({i : α // s i = m} → Λ) :=
    fun {α} _ s ↦
      { toFun := fun f ⟨i, hi⟩ ↦ tateObjHomLinearEquiv Λ hi.symm (f i)
        invFun := fun g i ↦
          if h : s i = m then (tateObjHomLinearEquiv Λ h.symm).symm (g ⟨i, h⟩) else 0
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : s i = m
          · simp [h]
          · simp [h, hom_tateObj_eq_zero_of_ne Λ (Ne.symm h)]
        right_inv := fun _ ↦ funext fun ⟨_, hi⟩ ↦ by simp [hi]
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let e1 := TauCeti.homToBiproductLinearEquiv Λ (fun i ↦ tateObj Λ (a i)) (tateObj Λ m) ≪≫ₗ hpi a
  let e2 := TauCeti.homToBiproductLinearEquiv Λ (fun j ↦ tateObj Λ (b j)) (tateObj Λ m) ≪≫ₗ hpi b
  exact card_eq_of_linearEquiv Λ (e1.symm ≪≫ₗ Linear.homCongr Λ (Iso.refl (tateObj Λ m)) e ≪≫ₗ e2)

/-- **Split Tate rank uniqueness**: `⨁ i, Λ(a i) ≅ ⨁ j, Λ(b j)` forces `|ι| = |κ|`. -/
theorem card_eq_of_tateBiproduct_iso [Nontrivial Λ] {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : ι → ℤ} {b : κ → ℤ}
    (e : (⨁ fun i : ι ↦ tateObj Λ (M := M) (a i)) ≅ ⨁ fun j : κ ↦ tateObj Λ (b j)) :
    Fintype.card ι = Fintype.card κ := by
  let S : Finset ℤ := Finset.univ.image a ∪ Finset.univ.image b
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := a) (t := S)
      (fun i _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))),
    ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := b) (t := S)
      (fun j _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simpa only [Fintype.card_subtype] using card_fiber_eq_of_tateBiproduct_iso e m

variable (Λ)
/-- Split Tate rank of `X : M`: number of Tate summands when `IsSplitTate Λ X`, else `0`. -/
noncomputable def tateRank (X : M) : ℕ := by
  classical exact if h : IsSplitTate Λ X then @Fintype.card h.choose h.choose_spec.choose else 0

/-- Definitional unfolding of `tateRank`. -/
theorem tateRank_def (X : M) : tateRank Λ X =
    @dite ℕ (IsSplitTate Λ X) (Classical.propDecidable _)
      (fun h ↦ @Fintype.card h.choose h.choose_spec.choose) (fun _ ↦ 0) := rfl

/-- Multiplicity of twist `m : ℤ` in `X : M` when `IsSplitTate Λ X`, else `0`. -/
noncomputable def tateMultiplicity (X : M) (m : ℤ) : ℕ := by
  classical
  exact if h : IsSplitTate Λ X then
    @Fintype.card {i : h.choose // h.choose_spec.choose_spec.choose i = m}
      (@Subtype.fintype _ _ (fun _ ↦ inferInstance) h.choose_spec.choose) else 0

/-- Definitional unfolding of `tateMultiplicity`. -/
theorem tateMultiplicity_def (X : M) (m : ℤ) : tateMultiplicity Λ X m =
    @dite ℕ (IsSplitTate Λ X) (Classical.propDecidable _)
      (fun h ↦ @Fintype.card {i : h.choose // h.choose_spec.choose_spec.choose i = m}
        (@Subtype.fintype _ _ (fun _ ↦ inferInstance) h.choose_spec.choose))
      (fun _ ↦ 0) := rfl

variable {Λ}
/-- Over a finite commutative ring `Λ`, Hom modules between split Tate motives are finite. -/
theorem finite_hom_of_isSplitTate [Finite Λ] {X Y : M}
    (hX : IsSplitTate Λ X) (hY : IsSplitTate Λ Y) : Finite (X ⟶ Y) := by
  rcases hX with ⟨ι, _, a, ⟨eX⟩⟩; rcases hY with ⟨κ, _, b, ⟨eY⟩⟩
  have : ∀ (i : ι) (j : κ), Finite (tateObj Λ (M := M) (a i) ⟶ tateObj Λ (b j)) := fun i j ↦
    if h : a i = b j then Finite.of_equiv Λ (tateObjHomLinearEquiv Λ (M := M) h).symm.toEquiv
    else @Finite.of_subsingleton _ (subsingleton_hom_tateObj_of_ne Λ h)
  exact Finite.of_equiv _ (Linear.homCongr Λ eX eY ≪≫ₗ
    TauCeti.homBiproductLinearEquiv Λ (fun i ↦ tateObj Λ (a i)) _ ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦
      TauCeti.homToBiproductLinearEquiv Λ (fun j ↦ tateObj Λ (b j)) (tateObj Λ (a i))).symm.toEquiv

/-- Over a finite commutative ring `Λ`, the endomorphism ring of a split Tate motive is finite. -/
theorem finite_end_of_isSplitTate [Finite Λ] {X : M} (hX : IsSplitTate Λ X) : Finite (End X) := by
  have : Finite (X ⟶ X) := finite_hom_of_isSplitTate hX hX
  exact Finite.of_equiv (X ⟶ X) (End.linearEquiv (R := Λ) (X := X)).symm.toEquiv

section RankAPI
variable [Nontrivial Λ]
/-- Any presentation `X ≅ ⨁ i, Λ(a i)` computes `tateRank Λ X = Fintype.card ι`. -/
theorem tateRank_eq_card_of_iso {X : M} {ι : Type} [Fintype ι] {a : ι → ℤ}
    (e : X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) : tateRank Λ X = Fintype.card ι := by
  have hX : IsSplitTate Λ X := ⟨ι, inferInstance, a, ⟨e⟩⟩
  simp only [tateRank, hX, ↓reduceDIte]; let : Fintype hX.choose := hX.choose_spec.choose
  exact card_eq_of_tateBiproduct_iso
    ((Classical.choice hX.choose_spec.choose_spec.choose_spec).symm ≪≫ e)

/-- Any presentation `X ≅ ⨁ i, Λ(a i)` computes `tateMultiplicity Λ X m` as the `m`-fiber size. -/
theorem tateMultiplicity_eq_card_of_iso {X : M} {ι : Type} [Fintype ι] {a : ι → ℤ}
    (e : X ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) (m : ℤ) :
    tateMultiplicity Λ X m = Fintype.card {i : ι // a i = m} := by
  have hX : IsSplitTate Λ X := ⟨ι, inferInstance, a, ⟨e⟩⟩
  simp only [tateMultiplicity, hX, ↓reduceDIte]; let : Fintype hX.choose := hX.choose_spec.choose
  exact card_fiber_eq_of_tateBiproduct_iso
    ((Classical.choice hX.choose_spec.choose_spec.choose_spec).symm ≪≫ e) m

/-- The split Tate rank of `⨁ i, Λ(a i)` equals `Fintype.card ι`. -/
@[simp] theorem tateRank_biproduct_tateObj {ι : Type} [Fintype ι] (a : ι → ℤ) :
    tateRank Λ (⨁ fun i : ι ↦ tateObj Λ (M := M) (a i)) = Fintype.card ι :=
  tateRank_eq_card_of_iso (Iso.refl _)

/-- Every single Tate motive `Λ(r)` has split Tate rank `1`. -/
@[simp] theorem tateRank_tateObj (r : ℤ) : tateRank Λ (tateObj Λ (M := M) r) = 1 := by
  simpa using tateRank_eq_card_of_iso (biproductUniqueIso (fun _ : Fin 1 ↦ tateObj Λ r)).symm

/-- Isomorphic objects have equal split Tate rank. -/
theorem tateRank_of_iso {X Y : M} (e : X ≅ Y) : tateRank Λ X = tateRank Λ Y := by
  by_cases hX : IsSplitTate Λ X
  · rcases hX with ⟨_, _, _, ⟨iso⟩⟩
    rw [tateRank_eq_card_of_iso iso, tateRank_eq_card_of_iso (e.symm ≪≫ iso)]
  · simp only [tateRank, hX, show ¬ IsSplitTate Λ Y from fun h ↦ hX (h.of_iso e.symm), ↓reduceDIte]

/-- Split Tate rank is additive on binary biproducts of split Tate motives. -/
theorem tateRank_biprod [HasBinaryBiproducts M] {X Y : M}
    (hX : IsSplitTate Λ X) (hY : IsSplitTate Λ Y) :
    tateRank Λ (X ⊞ Y) = tateRank Λ X + tateRank Λ Y := by
  rcases hX with ⟨_, _, _, ⟨eX⟩⟩; rcases hY with ⟨_, _, _, ⟨eY⟩⟩
  rw [tateRank_eq_card_of_iso (biprodTateObjIso eX eY),
    tateRank_eq_card_of_iso eX, tateRank_eq_card_of_iso eY, Fintype.card_sum]

/-- Tate shifts preserve split Tate rank. -/
theorem tateRank_tateShift (r : ℤ) (X : M) :
    tateRank Λ ((tateShift (Λ := Λ) r).functor.obj X) = tateRank Λ X := by
  by_cases hX : IsSplitTate Λ X
  · rcases hX with ⟨_, _, _, ⟨e⟩⟩
    rw [tateRank_eq_card_of_iso (tateShiftBiproductIso e r), tateRank_eq_card_of_iso e]
  · simp only [tateRank, not_isSplitTate_tateShift hX r, hX, ↓reduceDIte]

/-- A split Tate motive has rank `0` if and only if it is a zero object. -/
theorem tateRank_eq_zero_iff {X : M} (hX : IsSplitTate Λ X) : tateRank Λ X = 0 ↔ IsZero X := by
  rcases hX with ⟨ι, _, a, ⟨e⟩⟩; rw [tateRank_eq_card_of_iso e, Fintype.card_eq_zero_iff]
  refine ⟨fun _ ↦ (TauCeti.isZero_biproduct_of_isEmpty _).of_iso e, fun hZ ↦ ⟨fun i ↦ ?_⟩⟩
  exact not_isZero_tateObj Λ (M := M) (a i) <| (IsZero.iff_id_eq_zero _).mpr <| by
    rw [← biproduct.ι_π_self (fun j : ι ↦ tateObj Λ (M := M) (a j)) i,
      (hZ.of_iso e.symm).eq_of_src (biproduct.π _ i) 0, comp_zero]

/-- Twist multiplicity of `m` in `Λ(n)` is `1` if `n = m` and `0` otherwise. -/
theorem tateMultiplicity_tateObj (n m : ℤ) :
    tateMultiplicity Λ (tateObj Λ (M := M) n) m = if n = m then 1 else 0 := by
  rw [tateMultiplicity_eq_card_of_iso (biproductUniqueIso (fun _ : Fin 1 ↦ tateObj Λ n)).symm m]
  by_cases h : n = m
  · simp only [h, ↓reduceIte]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, trivial⟩, fun ⟨x, _⟩ ↦ Subtype.ext (Fin.eq_zero x)⟩
  · simp only [h, ↓reduceIte, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, hx⟩ ↦ hx⟩

/-- Isomorphic objects have equal twist multiplicities. -/
theorem tateMultiplicity_of_iso {X Y : M} (e : X ≅ Y) (m : ℤ) :
    tateMultiplicity Λ X m = tateMultiplicity Λ Y m := by
  by_cases hX : IsSplitTate Λ X
  · rcases hX with ⟨_, _, _, ⟨iso⟩⟩
    rw [tateMultiplicity_eq_card_of_iso iso m, tateMultiplicity_eq_card_of_iso (e.symm ≪≫ iso) m]
  · simp only [tateMultiplicity, hX,
      show ¬ IsSplitTate Λ Y from fun h ↦ hX (h.of_iso e.symm), ↓reduceDIte]

/-- Twist multiplicity is additive on binary biproducts of split Tate motives. -/
theorem tateMultiplicity_biprod [HasBinaryBiproducts M] {X Y : M}
    (hX : IsSplitTate Λ X) (hY : IsSplitTate Λ Y) (m : ℤ) :
    tateMultiplicity Λ (X ⊞ Y) m = tateMultiplicity Λ X m + tateMultiplicity Λ Y m := by
  rcases hX with ⟨_, _, _, ⟨eX⟩⟩; rcases hY with ⟨_, _, _, ⟨eY⟩⟩
  rw [tateMultiplicity_eq_card_of_iso (biprodTateObjIso eX eY) m,
    tateMultiplicity_eq_card_of_iso eX m, tateMultiplicity_eq_card_of_iso eY m, ← Fintype.card_sum]
  exact Fintype.card_congr
    ⟨fun ⟨k, hk⟩ ↦ k.casesOn (fun i hi ↦ Sum.inl ⟨i, hi⟩) (fun j hj ↦ Sum.inr ⟨j, hj⟩) hk,
     Sum.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩) (fun ⟨j, hj⟩ ↦ ⟨Sum.inr j, hj⟩),
     by rintro ⟨i | j, _⟩ <;> rfl, by rintro (⟨i, _⟩ | ⟨j, _⟩) <;> rfl⟩

/-- Shifting by `r` translates twist multiplicities by `m ↦ m - r`. -/
theorem tateMultiplicity_tateShift (r : ℤ) (X : M) (m : ℤ) :
    tateMultiplicity Λ ((tateShift (Λ := Λ) r).functor.obj X) m = tateMultiplicity Λ X (m - r) := by
  by_cases hX : IsSplitTate Λ X
  · rcases hX with ⟨_, _, _, ⟨e⟩⟩
    rw [tateMultiplicity_eq_card_of_iso (tateShiftBiproductIso e r) m,
      tateMultiplicity_eq_card_of_iso e (m - r)]
    exact Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  · simp only [tateMultiplicity, not_isSplitTate_tateShift hX r, hX, ↓reduceDIte]
end RankAPI
end SplitTate

/-! ### Part 4: Multiplicity, Comultiplicity, and Upper/Lower/Outer Retracts -/

section MultiplicityAndRetracts
variable (Λ : Type w) [CommRing Λ] {M : Type u} [Category.{v} M] [Preadditive M] [Linear Λ M]
  [HasFiniteBiproducts M] [IsIdempotentComplete M] [TateMotiveCategory Λ M]

/-- An object `X : M` is *upper* if `Ch^0(X) = (X ⟶ Λ(0))` is nontrivial. -/
def IsUpper (X : M) : Prop := Nontrivial (chowCohom Λ X 0)

/-- Definitional characterization of `IsUpper`. -/
@[simp, grind =] theorem isUpper_iff (X : M) : IsUpper Λ X ↔ Nontrivial (X ⟶ tateObj Λ 0) := Iff.rfl

/-- An object `X : M` is *lower* in dimension `d` if `Ch_d(X) = (Λ(d) ⟶ X)` is nontrivial. -/
def IsLower (d : ℤ) (X : M) : Prop := Nontrivial (chowHom Λ X d)

/-- Definitional characterization of `IsLower`. -/
@[simp, grind =] theorem isLower_iff (d : ℤ) (X : M) :
    IsLower Λ d X ↔ Nontrivial (tateObj Λ d ⟶ X) := Iff.rfl

/-- An object `X : M` is *outer* in dimension `d` if it is both upper and lower in dimension `d`. -/
def IsOuter (d : ℤ) (X : M) : Prop := IsUpper Λ X ∧ IsLower Λ d X

/-- Definitional characterization of `IsOuter`. -/
@[simp, grind =] theorem isOuter_iff (d : ℤ) (X : M) :
    IsOuter Λ d X ↔ IsUpper Λ X ∧ IsLower Λ d X := Iff.rfl

variable {Λ}
/-- Cohomological multiplicity `(X ⟶ Y) →ₗ[Λ] Λ` sending `α ↦ eX (α ≫ eY.symm 1)`. -/
def motiveMult {X Y : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ)
    (eY : (Y ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) : (X ⟶ Y) →ₗ[Λ] Λ :=
  eX.toLinearMap.comp (Linear.rightComp Λ X (eY.symm 1))

/-- Evaluation formula for `motiveMult`. -/
@[simp, grind =] theorem motiveMult_apply {X Y : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ)
    (eY : (Y ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (α : X ⟶ Y) : motiveMult eX eY α = eX (α ≫ eY.symm 1) := rfl

/-- Action of `α` on the canonical cohomology generator `eY.symm 1`. -/
theorem motiveMult_comp_unit {X Y : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ)
    (eY : (Y ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (α : X ⟶ Y) :
    α ≫ eY.symm 1 = motiveMult eX eY α • eX.symm 1 := by apply eX.injective; simp

/-- The identity endomorphism has cohomological multiplicity `1`. -/
@[grind =] theorem motiveMult_id {X : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) :
    motiveMult eX eX (𝟙 X) = 1 := by simp

/-- Cohomological multiplicity is multiplicative under composition. -/
theorem motiveMult_comp {X Y Z : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ)
    (eY : (Y ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (eZ : (Z ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (α : X ⟶ Y) (β : Y ⟶ Z) :
    motiveMult eX eZ (α ≫ β) = motiveMult eX eY α * motiveMult eY eZ β := by
  rw [motiveMult_apply, Category.assoc, motiveMult_comp_unit eY eZ β,
    Linear.comp_smul, map_smul, smul_eq_mul, mul_comm]; rfl

/-- Homological comultiplicity `(X ⟶ Y) →ₗ[Λ] Λ` sending `α ↦ eY' (eX'.symm 1 ≫ α)`. -/
def motiveComult {X Y : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ)
    (eY' : (tateObj Λ d ⟶ Y) ≃ₗ[Λ] Λ) : (X ⟶ Y) →ₗ[Λ] Λ :=
  eY'.toLinearMap.comp (Linear.leftComp Λ Y (eX'.symm 1))

/-- Evaluation formula for `motiveComult`. -/
@[simp, grind =] theorem motiveComult_apply {X Y : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ)
    (eY' : (tateObj Λ d ⟶ Y) ≃ₗ[Λ] Λ) (α : X ⟶ Y) :
    motiveComult eX' eY' α = eY' (eX'.symm 1 ≫ α) := rfl

/-- Action of `α` on the canonical homology generator `eX'.symm 1`. -/
theorem motiveComult_unit_comp {X Y : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ)
    (eY' : (tateObj Λ d ⟶ Y) ≃ₗ[Λ] Λ) (α : X ⟶ Y) :
    eX'.symm 1 ≫ α = motiveComult eX' eY' α • eY'.symm 1 := by apply eY'.injective; simp

/-- The identity endomorphism has homological comultiplicity `1`. -/
@[grind =] theorem motiveComult_id {X : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ) :
    motiveComult eX' eX' (𝟙 X) = 1 := by simp

/-- Homological comultiplicity is multiplicative under composition. -/
theorem motiveComult_comp {X Y Z : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ)
    (eY' : (tateObj Λ d ⟶ Y) ≃ₗ[Λ] Λ) (eZ' : (tateObj Λ d ⟶ Z) ≃ₗ[Λ] Λ) (α : X ⟶ Y) (β : Y ⟶ Z) :
    motiveComult eX' eZ' (α ≫ β) = motiveComult eX' eY' α * motiveComult eY' eZ' β := by
  rw [motiveComult_apply, ← Category.assoc, motiveComult_unit_comp eX' eY' α,
    Linear.smul_comp, map_smul, smul_eq_mul]; rfl

private theorem isUpperRetract_tfae_aux (hΛ : IsIndecomposableRing Λ) {X N : M} {i : ℤ}
    (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (r : Retract N X) :
    List.TFAE [Nontrivial (N ⟶ tateObj Λ i),
      LinearMap.range (Linear.leftComp Λ (tateObj Λ i) (r.r ≫ r.i)) = ⊤,
      motiveMult eX eX (r.r ≫ r.i) ≠ 0, motiveMult eX eX (r.r ≫ r.i) = 1] := by
  obtain ⟨hnt, hidems⟩ := (CommSemiring.isIndecomposableRing_iff Λ).mp hΛ
  let : Nontrivial Λ := hnt; let π : X ⟶ X := r.r ≫ r.i
  have hidem : IsIdempotentElem (motiveMult eX eX π) := by
    rw [IsIdempotentElem, ← motiveMult_comp]; simp [π, Category.assoc]
  have hact : ∀ g : X ⟶ tateObj Λ i, π ≫ g = motiveMult eX eX π • g := fun g ↦ by
    have hg : g = eX g • eX.symm 1 := eX.injective (by simp)
    rw [show π ≫ g = π ≫ (eX g • eX.symm 1) from congrArg (π ≫ ·) hg,
      Linear.comp_smul, motiveMult_comp_unit eX eX π, smul_comm, ← hg]
  tfae_have 1 → 3 := fun _ h0 ↦ by
    obtain ⟨f, hf⟩ := exists_ne (0 : N ⟶ tateObj Λ i)
    have hfix : π ≫ (r.r ≫ f) = r.r ≫ f := by simp [π, Category.assoc]
    rw [hact, h0, zero_smul] at hfix
    exact hf <| by simpa [Category.assoc] using congrArg (r.i ≫ ·) hfix.symm
  tfae_have 3 → 4 := fun hne ↦ (hidems _ hidem).resolve_left hne
  tfae_have 4 → 2 := fun h1 ↦ Submodule.eq_top_iff'.mpr fun g ↦
    ⟨g, by change π ≫ g = g; rw [hact g, h1, one_smul]⟩
  tfae_have 2 → 1 := fun htop ↦ by
    have ⟨g, hg⟩ : eX.symm 1 ∈ LinearMap.range (Linear.leftComp Λ (tateObj Λ i) π) := by
      rw [htop]; trivial
    refine nontrivial_of_ne (r.i ≫ g) 0 fun hf0 ↦ one_ne_zero (α := Λ) ?_
    change π ≫ g = eX.symm 1 at hg
    rw [show π ≫ g = r.r ≫ (r.i ≫ g) by simp [π, Category.assoc], hf0, comp_zero] at hg
    simpa [← hg] using (eX.apply_symm_apply (1 : Λ)).symm
  tfae_finish

/-- Four-way characterization of upper retracts over a connected coefficient ring `Λ`. -/
theorem isUpperRetract_tfae (hΛ : IsIndecomposableRing Λ) {X N : M}
    (eX : (X ⟶ tateObj Λ 0) ≃ₗ[Λ] Λ) (r : Retract N X) :
    List.TFAE [Nontrivial (N ⟶ tateObj Λ 0),
      LinearMap.range (Linear.leftComp Λ (tateObj Λ 0) (r.r ≫ r.i)) = ⊤,
      motiveMult eX eX (r.r ≫ r.i) ≠ 0, motiveMult eX eX (r.r ≫ r.i) = 1] :=
  isUpperRetract_tfae_aux hΛ eX r

/-- Four-way characterization of lower retracts in dimension `d` over a connected coefficient
ring `Λ`. -/
theorem isLowerRetract_tfae (hΛ : IsIndecomposableRing Λ) {X N : M} {d : ℤ}
    (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ) (r : Retract N X) :
    List.TFAE [Nontrivial (tateObj Λ d ⟶ N),
      LinearMap.range (Linear.rightComp Λ (tateObj Λ d) (r.r ≫ r.i)) = ⊤,
      motiveComult eX' eX' (r.r ≫ r.i) ≠ 0, motiveComult eX' eX' (r.r ≫ r.i) = 1] := by
  obtain ⟨hnt, hidems⟩ := (CommSemiring.isIndecomposableRing_iff Λ).mp hΛ
  let : Nontrivial Λ := hnt; let π : X ⟶ X := r.r ≫ r.i
  have hidem : IsIdempotentElem (motiveComult eX' eX' π) := by
    rw [IsIdempotentElem, ← motiveComult_comp]; simp [π, Category.assoc]
  have hact : ∀ g : tateObj Λ d ⟶ X, g ≫ π = motiveComult eX' eX' π • g := fun g ↦ by
    have hg : g = eX' g • eX'.symm 1 := eX'.injective (by simp)
    rw [show g ≫ π = (eX' g • eX'.symm 1) ≫ π from congrArg (· ≫ π) hg,
      Linear.smul_comp, motiveComult_unit_comp eX' eX' π, smul_comm, ← hg]
  tfae_have 1 → 3 := fun _ h0 ↦ by
    obtain ⟨f, hf⟩ := exists_ne (0 : tateObj Λ d ⟶ N)
    have hfix : (f ≫ r.i) ≫ π = f ≫ r.i := by simp [π, Category.assoc]
    rw [hact, h0, zero_smul] at hfix
    exact hf <| by simpa [Category.assoc] using congrArg (· ≫ r.r) hfix.symm
  tfae_have 3 → 4 := fun hne ↦ (hidems _ hidem).resolve_left hne
  tfae_have 4 → 2 := fun h1 ↦ Submodule.eq_top_iff'.mpr fun g ↦
    ⟨g, by change g ≫ π = g; rw [hact g, h1, one_smul]⟩
  tfae_have 2 → 1 := fun htop ↦ by
    have ⟨g, hg⟩ : eX'.symm 1 ∈ LinearMap.range (Linear.rightComp Λ (tateObj Λ d) π) := by
      rw [htop]; trivial
    refine nontrivial_of_ne (g ≫ r.r) 0 fun hf0 ↦ one_ne_zero (α := Λ) ?_
    change g ≫ π = eX'.symm 1 at hg
    rw [show g ≫ π = (g ≫ r.r) ≫ r.i by simp [π, Category.assoc], hf0, zero_comp] at hg
    simpa [← hg] using (eX'.apply_symm_apply (1 : Λ)).symm
  tfae_finish

/-- Degree map `(Λ(i) ⟶ X) →ₗ[Λ] Λ` induced by pairing with `eX.symm 1`. -/
noncomputable def degreeMap {X : M} {i : ℤ} (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) :
    (tateObj Λ i ⟶ X) →ₗ[Λ] Λ :=
  (tateObjEndLinearEquiv Λ i).toLinearMap.comp (Linear.rightComp Λ (tateObj Λ i) (eX.symm 1))

/-- Dual codegree map `(X ⟶ Λ(d)) →ₗ[Λ] Λ` induced by pairing with `eX'.symm 1`. -/
noncomputable def codegreeMap {X : M} {d : ℤ} (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ) :
    (X ⟶ tateObj Λ d) →ₗ[Λ] Λ :=
  (tateObjEndLinearEquiv Λ d).toLinearMap.comp
    (Linear.leftComp (C := M) Λ (tateObj Λ d) (eX'.symm 1))

private theorem motiveMult_eq_motiveComult_of_pair {X : M} {i : ℤ}
    (eX : (X ⟶ tateObj Λ i) ≃ₗ[Λ] Λ) (eX' : (tateObj Λ i ⟶ X) ≃ₗ[Λ] Λ)
    (hpair : eX'.symm 1 ≫ eX.symm 1 = 𝟙 (tateObj Λ i)) (α : X ⟶ X) :
    motiveMult eX eX α = motiveComult eX' eX' α := by
  have h1 : eX'.symm 1 ≫ α ≫ eX.symm 1 = motiveMult eX eX α • 𝟙 (tateObj Λ i) := by
    rw [motiveMult_comp_unit eX eX α, Linear.comp_smul, hpair]
  have h2 : eX'.symm 1 ≫ α ≫ eX.symm 1 = motiveComult eX' eX' α • 𝟙 (tateObj Λ i) := by
    rw [← Category.assoc, motiveComult_unit_comp eX' eX' α, Linear.smul_comp, hpair]
  simpa [tateObjEndLinearEquiv_id] using congrArg (tateObjEndLinearEquiv Λ i) (h1.symm.trans h2)

/-- When `degreeMap eX` is bijective, upperness of a retract `N` of `X` is equivalent to
surjectivity of `r.r ≫ r.i` on `Ch_0(X)` and to nontriviality of `Ch_0(N)`. -/
theorem isUpperRetract_zeroCycles_tfae (hΛ : IsIndecomposableRing Λ) {X N : M}
    (eX : (X ⟶ tateObj Λ 0) ≃ₗ[Λ] Λ) (hdeg : Function.Bijective (degreeMap eX)) (r : Retract N X) :
    List.TFAE [IsUpper Λ N, LinearMap.range (Linear.rightComp Λ (tateObj Λ 0) (r.r ≫ r.i)) = ⊤,
      Nontrivial (tateObj Λ 0 ⟶ N)] := by
  let degE := LinearEquiv.ofBijective (degreeMap eX) hdeg
  have hpair : degE.symm 1 ≫ eX.symm 1 = 𝟙 (tateObj Λ 0) := (tateObjEndLinearEquiv Λ 0).injective
    (by rw [tateObjEndLinearEquiv_id]; exact degE.apply_symm_apply 1)
  have h1 : IsUpper Λ N ↔ motiveMult eX eX (r.r ≫ r.i) = 1 := (isUpperRetract_tfae hΛ eX r).out 1 4
  have h2 : Nontrivial (tateObj Λ 0 ⟶ N) ↔ motiveComult degE degE (r.r ≫ r.i) = 1 :=
    (isLowerRetract_tfae hΛ degE r).out 1 4
  tfae_have 1 ↔ 3 := by rw [h1, motiveMult_eq_motiveComult_of_pair eX degE hpair (r.r ≫ r.i), ← h2]
  tfae_have 3 ↔ 2 := (isLowerRetract_tfae hΛ degE r).out 1 2
  tfae_finish

/-- Dual characterization: when `codegreeMap eX'` is bijective, lowerness of a retract `N` of `X`
in dimension `d` is equivalent to surjectivity of `r.r ≫ r.i` on `Ch^d(X)` and to nontriviality
of `Ch^d(N)`. -/
theorem isLowerRetract_codim_tfae (hΛ : IsIndecomposableRing Λ) {X N : M} {d : ℤ}
    (eX' : (tateObj Λ d ⟶ X) ≃ₗ[Λ] Λ) (hcodeg : Function.Bijective (codegreeMap eX'))
    (r : Retract N X) :
    List.TFAE [IsLower Λ d N, LinearMap.range (Linear.leftComp Λ (tateObj Λ d) (r.r ≫ r.i)) = ⊤,
      Nontrivial (N ⟶ tateObj Λ d)] := by
  let codegE := LinearEquiv.ofBijective (codegreeMap eX') hcodeg
  have hpair : eX'.symm 1 ≫ codegE.symm 1 = 𝟙 (tateObj Λ d) := (tateObjEndLinearEquiv Λ d).injective
    (by rw [tateObjEndLinearEquiv_id]; exact codegE.apply_symm_apply 1)
  have h1 : IsLower Λ d N ↔ motiveComult eX' eX' (r.r ≫ r.i) = 1 :=
    (isLowerRetract_tfae hΛ eX' r).out 1 4
  have h2 : Nontrivial (N ⟶ tateObj Λ d) ↔ motiveMult codegE codegE (r.r ≫ r.i) = 1 :=
    (isUpperRetract_tfae_aux hΛ codegE r).out 1 4
  tfae_have 1 ↔ 3 := by
    rw [h1, ← motiveMult_eq_motiveComult_of_pair codegE eX' hpair (r.r ≫ r.i), ← h2]
  tfae_have 3 ↔ 2 := (isUpperRetract_tfae_aux hΛ codegE r).out 1 2
  tfae_finish

private theorem pi_nontrivial_iff {ι : Type} {α : ι → Type v} [∀ i, Zero (α i)] :
    Nontrivial (∀ i, α i) ↔ ∃ i, Nontrivial (α i) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨i, h⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := @exists_ne _ h 0
    have ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by by_contra hc; push Not at hc; exact hf (funext hc)
    exact ⟨i, nontrivial_of_ne (f i) 0 hi⟩
  · obtain ⟨x, hx⟩ := @exists_ne _ h 0
    exact nontrivial_of_ne (Pi.single i x) 0 fun h0 ↦ hx (by simpa using congrFun h0 i)

private theorem nontrivial_hom_tateObj_iff [Nontrivial Λ] (m n : ℤ) :
    Nontrivial (tateObj Λ (M := M) m ⟶ tateObj Λ n) ↔ m = n :=
  ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ by_contra fun hne ↦
    hxy ((hom_tateObj_eq_zero_of_ne Λ hne x).trans (hom_tateObj_eq_zero_of_ne Λ hne y).symm),
   fun h ↦ (tateObjHomLinearEquiv Λ (M := M) h).toEquiv.nontrivial⟩

/-- For a split Tate motive `N ≅ ⨁ Λ(a i)`, the cohomology group `Ch^d(N)` is nontrivial if and
only if some summand has twist `a i = d`. -/
theorem nontrivial_chowCohom_iff_exists_eq [Nontrivial Λ] {N : M} {ι : Type} [Finite ι]
    {a : ι → ℤ} (e : N ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) (d : ℤ) :
    Nontrivial (N ⟶ tateObj Λ d) ↔ ∃ i : ι, a i = d := by
  let : Fintype ι := Fintype.ofFinite ι
  let eHom := Linear.homCongr Λ e (Iso.refl (tateObj Λ d)) ≪≫ₗ
    TauCeti.homBiproductLinearEquiv Λ (fun i : ι ↦ tateObj Λ (a i)) (tateObj Λ d)
  rw [eHom.toEquiv.nontrivial_congr, pi_nontrivial_iff]
  exact exists_congr fun i ↦ nontrivial_hom_tateObj_iff (a i) d

/-- For a split Tate motive `N ≅ ⨁ Λ(a i)`, the homology group `Ch_d(N)` is nontrivial if and
only if some summand has twist `a i = d`. -/
theorem nontrivial_chowHom_iff_exists_eq [Nontrivial Λ] {N : M} {ι : Type} [Finite ι]
    {a : ι → ℤ} (e : N ≅ ⨁ fun i : ι ↦ tateObj Λ (a i)) (d : ℤ) :
    Nontrivial (tateObj Λ d ⟶ N) ↔ ∃ i : ι, a i = d := by
  let : Fintype ι := Fintype.ofFinite ι
  let eHom := Linear.homCongr Λ (Iso.refl (tateObj Λ d)) e ≪≫ₗ
    TauCeti.homToBiproductLinearEquiv Λ (fun i : ι ↦ tateObj Λ (a i)) (tateObj Λ d)
  rw [eHom.toEquiv.nontrivial_congr, pi_nontrivial_iff]
  exact exists_congr fun i ↦ (nontrivial_hom_tateObj_iff d (a i)).trans eq_comm

/-- A split Tate motive `N` is upper if and only if its zero-twist multiplicity is positive. -/
theorem isUpper_iff_tateMultiplicity_zero_pos [Nontrivial Λ] {N : M} (hN : IsSplitTate Λ N) :
    IsUpper Λ N ↔ 0 < tateMultiplicity Λ N 0 := by
  rcases hN with ⟨_, _, _, ⟨e⟩⟩
  rw [tateMultiplicity_eq_card_of_iso e 0, Fintype.card_pos_iff, isUpper_iff,
    nontrivial_chowCohom_iff_exists_eq e 0]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩⟩, fun ⟨⟨i, hi⟩⟩ ↦ ⟨i, hi⟩⟩

/-- A split Tate motive `N` is lower in dimension `d` if and only if its `d`-twist multiplicity
is positive. -/
theorem isLower_iff_tateMultiplicity_dim_pos [Nontrivial Λ] {N : M}
    (hN : IsSplitTate Λ N) (d : ℤ) : IsLower Λ d N ↔ 0 < tateMultiplicity Λ N d := by
  rcases hN with ⟨_, _, _, ⟨e⟩⟩
  rw [tateMultiplicity_eq_card_of_iso e d, Fintype.card_pos_iff, isLower_iff,
    nontrivial_chowHom_iff_exists_eq e d]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩⟩, fun ⟨⟨i, hi⟩⟩ ↦ ⟨i, hi⟩⟩
end MultiplicityAndRetracts

/-! ### Part 5: Reduced Motives via `TauCeti.MorphismIdeal` -/

section ReducedMotives
variable {Λ : Type w} [CommRing Λ] {M : Type u} [Category.{v} M] [Preadditive M]
  {M' : Type u'} [Category.{v'} M'] [Preadditive M']

/-- The faithful functor `F.kerIdeal.Quotient ⥤ M'` factoring `F` through `F.kerIdeal`. -/
abbrev reducedFunctor (F : M ⥤ M') [F.Additive] : F.kerIdeal.Quotient ⥤ M' :=
  F.kerIdeal.lift F le_rfl

/-- `reducedFunctor F` is faithful because it quotients out precisely the kernel ideal of `F`. -/
instance instFaithfulReducedFunctor (F : M ⥤ M') [F.Additive] : (reducedFunctor F).Faithful :=
  (TauCeti.MorphismIdeal.faithful_lift_iff (I := F.kerIdeal) (F := F) (hF := le_rfl)).mpr le_rfl

/-- Extension of `reducedFunctor F` to `Karoubi F.kerIdeal.Quotient ⥤ M'`. -/
noncomputable def reducedKaroubiFunctor (F : M ⥤ M') [F.Additive] [IsIdempotentComplete M'] :
    Karoubi F.kerIdeal.Quotient ⥤ M' :=
  (functorExtension₂ F.kerIdeal.Quotient M').obj (reducedFunctor F) ⋙
    (toKaroubiEquivalence M').inverse

/-- `reducedKaroubiFunctor F` is additive. -/
instance instAdditiveReducedKaroubiFunctor (F : M ⥤ M') [F.Additive] [IsIdempotentComplete M'] :
    (reducedKaroubiFunctor F).Additive where
  map_add {P Q} f g := by
    let H := (functorExtension₂ F.kerIdeal.Quotient M').obj (reducedFunctor F)
    let E := toKaroubiEquivalence M'
    have hH : H.map (f + g) = H.map f + H.map g := by ext; exact (reducedFunctor F).map_add
    change E.inverse.map (H.map (f + g)) = E.inverse.map (H.map f) + E.inverse.map (H.map g)
    rw [hH]; apply E.functor.map_injective
    have hF : E.functor.Additive := inferInstanceAs ((toKaroubi M').Additive)
    refine (cancel_mono (E.counitIso.hom.app (H.obj Q))).mp ?_
    rw [hF.map_add, Preadditive.add_comp]
    change (E.inverse ⋙ E.functor).map (H.map f + H.map g) ≫ _ =
      (E.inverse ⋙ E.functor).map (H.map f) ≫ _ + (E.inverse ⋙ E.functor).map (H.map g) ≫ _
    simp only [E.counitIso.hom.naturality, Functor.id_map, Preadditive.comp_add]

/-- `reducedKaroubiFunctor F` is `Λ`-linear whenever `F` is `Λ`-linear. -/
noncomputable instance instLinearReducedKaroubiFunctor [Linear Λ M] [Linear Λ M']
    (F : M ⥤ M') [F.Additive] [F.Linear Λ] [IsIdempotentComplete M'] :
    (reducedKaroubiFunctor F).Linear Λ where
  map_smul {P Q} f c := by
    let H := (functorExtension₂ F.kerIdeal.Quotient M').obj (reducedFunctor F)
    let E := toKaroubiEquivalence M'
    change E.inverse.map (H.map (c • f)) = c • E.inverse.map (H.map f)
    rw [H.map_smul]; apply E.functor.map_injective
    have hF : E.functor.Linear Λ := inferInstanceAs ((toKaroubi M').Linear Λ)
    refine (cancel_mono (E.counitIso.hom.app (H.obj Q))).mp ?_
    rw [hF.map_smul, Linear.smul_comp]
    change (E.inverse ⋙ E.functor).map (c • H.map f) ≫ _ =
      c • ((E.inverse ⋙ E.functor).map (H.map f) ≫ _)
    simp only [E.counitIso.hom.naturality, Functor.id_map, Linear.comp_smul]

/-- `reducedKaroubiFunctor F` is faithful. -/
instance instFaithfulReducedKaroubiFunctor (F : M ⥤ M') [F.Additive] [IsIdempotentComplete M'] :
    (reducedKaroubiFunctor F).Faithful where
  map_injective {P Q} f g hfg := by
    ext; exact (reducedFunctor F).map_injective
      (congrArg Karoubi.Hom.f ((toKaroubiEquivalence M').inverse.map_injective hfg))

/-- If `End (F.obj X)` is finite, the reduced endomorphism ring embeds injectively into
`End (F.obj X)` and is finite. -/
theorem finite_end_reducedKaroubi_of_finite_end (F : M ⥤ M') [F.Additive] [IsIdempotentComplete M']
    (X : M) [Finite (End (F.obj X))] :
    Finite (End ((toKaroubi F.kerIdeal.Quotient).obj (F.kerIdeal.quotientFunctor.obj X))) := by
  have heq : ((functorExtension₂ F.kerIdeal.Quotient M').obj (reducedFunctor F)).obj
      ((toKaroubi F.kerIdeal.Quotient).obj (F.kerIdeal.quotientFunctor.obj X)) =
      (toKaroubi M').obj (F.obj X) := by
    change (⟨F.obj X, (reducedFunctor F).map (𝟙 _), _⟩ : Karoubi M') = ⟨F.obj X, 𝟙 (F.obj X), _⟩
    congr; exact (reducedFunctor F).map_id _
  let eObj := (toKaroubiEquivalence M').inverse.mapIso (eqToIso heq) ≪≫
    (toKaroubiEquivalence M').unitIso.symm.app (F.obj X)
  let φ : End ((toKaroubi F.kerIdeal.Quotient).obj (F.kerIdeal.quotientFunctor.obj X)) →
      End (F.obj X) := fun f ↦ End.of (eObj.inv ≫ (reducedKaroubiFunctor F).map f.asHom ≫ eObj.hom)
  exact Finite.of_injective φ fun f g hfg ↦ End.ext <| (reducedKaroubiFunctor F).map_injective <|
    (cancel_mono eObj.hom).mp ((cancel_epi eObj.inv).mp (congrArg End.asHom hfg))
end ReducedMotives

/-! ### Part 6: Concrete `[Nontrivial]` Witnesses -/

section Witnesses
attribute [local instance] moduleCatTrivialGradedLinear hasBinaryBiproducts_of_finite_biproducts

/-- Concrete `TateMotiveCategory` instance on `AdditivePureMotive Λ (ModuleCat.{0} Λ)`. -/
@[instance_reducible]
noncomputable def additivePureMotiveModuleCatTateMotiveCategory (Λ : Type) [CommRing Λ] :
    TateMotiveCategory Λ (AdditivePureMotive Λ (ModuleCat.{0} Λ)) :=
  let e0 : GradedLinear.GrHom Λ ℤ (ModuleCat.of Λ Λ) (ModuleCat.of Λ Λ) 0 ≃ₗ[Λ] Λ :=
    { toFun := fun f ↦ f.1.hom 1
      invFun := fun c ↦ ⟨ModuleCat.ofHom (c • LinearMap.id),
        (GradedLinear.mem_homPiece_ofTrivialInt_iff (R := Λ)).mpr (Or.inl rfl)⟩
      left_inv := fun f ↦ Subtype.ext <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change f.1.hom 1 • x = f.1.hom x
        rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      right_inv := fun c ↦ by simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  additivePureMotiveTateMotiveCategory Λ (ModuleCat.{0} Λ) (ModuleCat.of Λ Λ) e0
    (by simp [e0]) fun r hr ↦ subsingleton_of_forall_eq 0 fun f ↦ Subtype.ext <|
      ((GradedLinear.mem_homPiece_ofTrivialInt_iff (R := Λ)).mp f.2).resolve_left hr

/-- Concrete `[Nontrivial]` witness over `ℚ`: split Tate rank `1`/`2`, upper/lower/outer
separation, and `motiveMult`/`motiveComult` = `1` on the identity projector. -/
theorem tateCategory_rat_splitTate_and_outer_witness :
    let : TateMotiveCategory ℚ (AdditivePureMotive ℚ (ModuleCat.{0} ℚ)) :=
      additivePureMotiveModuleCatTateMotiveCategory ℚ
    let t0 : AdditivePureMotive ℚ (ModuleCat.{0} ℚ) := tateObj ℚ 0
    let t1 : AdditivePureMotive ℚ (ModuleCat.{0} ℚ) := tateObj ℚ 1
    IsSplitTate ℚ t0 ∧ tateRank ℚ t0 = 1 ∧ tateRank ℚ (t0 ⊞ t1) = 2 ∧
      IsUpper ℚ t0 ∧ ¬ IsLower ℚ 1 t0 ∧ IsLower ℚ 1 t1 ∧ ¬ IsUpper ℚ t1 ∧
      IsOuter ℚ 1 (t0 ⊞ t1) ∧
      motiveMult (tateObjEndLinearEquiv ℚ 0) (tateObjEndLinearEquiv ℚ 0) (𝟙 t0) = 1 ∧
      motiveComult (tateObjEndLinearEquiv ℚ 0) (tateObjEndLinearEquiv ℚ 0) (𝟙 t0) = 1 := by
  let : TateMotiveCategory ℚ (AdditivePureMotive ℚ (ModuleCat.{0} ℚ)) :=
    additivePureMotiveModuleCatTateMotiveCategory ℚ
  let t0 : AdditivePureMotive ℚ (ModuleCat.{0} ℚ) := tateObj ℚ 0
  let t1 : AdditivePureMotive ℚ (ModuleCat.{0} ℚ) := tateObj ℚ 1
  have ht0 := isSplitTate_tateObj ℚ (M := AdditivePureMotive ℚ (ModuleCat.{0} ℚ)) 0
  have ht1 := isSplitTate_tateObj ℚ (M := AdditivePureMotive ℚ (ModuleCat.{0} ℚ)) 1
  refine ⟨ht0, tateRank_tateObj 0,
    by rw [tateRank_biprod ht0 ht1, tateRank_tateObj, tateRank_tateObj],
    by rw [isUpper_iff_tateMultiplicity_zero_pos ht0]; simp [tateMultiplicity_tateObj],
    by rw [isLower_iff_tateMultiplicity_dim_pos ht0 1]; simp [tateMultiplicity_tateObj],
    by rw [isLower_iff_tateMultiplicity_dim_pos ht1 1]; simp [tateMultiplicity_tateObj],
    by rw [isUpper_iff_tateMultiplicity_zero_pos ht1]; simp [tateMultiplicity_tateObj],
    ⟨by rw [isUpper_iff_tateMultiplicity_zero_pos (ht0.biprod ht1),
          tateMultiplicity_biprod ht0 ht1]; simp [tateMultiplicity_tateObj],
     by rw [isLower_iff_tateMultiplicity_dim_pos (ht0.biprod ht1) 1,
          tateMultiplicity_biprod ht0 ht1]; simp [tateMultiplicity_tateObj]⟩,
    motiveMult_id _, motiveComult_id _⟩
end Witnesses
end CategoryTheory
