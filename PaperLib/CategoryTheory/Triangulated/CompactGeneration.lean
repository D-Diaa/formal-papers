module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Balmer
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import PaperLib.RingTheory.DerivedMorita.HomotopySplitting
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Homology.Homotopy

/-!
# Compact Objects and Compact Generation in Pretriangulated Categories

Universe-parameterized compact objects, finite-subsum factorization, thick closure, left-adjoint
transfer, compact generation, shifted-Hom conservativity, orthogonal vanishing, and localizing
full faithfulness, with `[Nontrivial]` witnesses on `K(Mod ℤ)`, `K(Mod ℚ)`, and `(K(Mod ℚ))ᵒᵖ`.

## Main declarations

- `IsCompactObject`, `isCompactObject_iff`, `isCompactObject_iff_v`, `compactObject`,
  `compactObject_def`, `compactObject_iff`, `compactObject_v_iff`: universe-parameterized
  compactness typeclass and object property.
- `isCompactObject_iff_exists_finset_sum`, `isCompactObject_of_isZero`, `isCompactObject_of_iso`,
  `isCompactObject_of_retract`, `isCompactObject_shift`, `compactObject_biprod_iff`,
  `isCompactObject_biprod_iff`, `Adjunction.isCompactObject_obj`: finite-subsum criterion,
  thick closure, and left-adjoint transfer.
- `IsCompactGenerating`, `isCompactGenerating_iff`, `IsCompactlyGeneratedCat`,
  `isCompactlyGeneratedCat_iff`, `isIso_iff_bijective_comp_of_isCompactGenerating`,
  `isCompactlyGeneratedCat_iff_forall_rightOrthogonal_isZero`,
  `isCompactlyGeneratedCat_iff_rightOrthogonal_eq_isZero`: compact generation, shifted-Hom
  conservativity, and right-orthogonal characterizations.
- `nonempty_fullyFaithful_localizingClosure_comp`, `fullyFaithfulLocalizingClosureComp`,
  `full_localizingClosure_comp`, `faithful_localizingClosure_comp`: full faithfulness
  propagation to `P.localizingClosure`.
- `nontrivial_rat_op_homotopy`, `isCompactObject_single_int`,
  `not_isCompactObject_coprod_single_int`, `isCompactGenerating_singleton_single_rat`,
  `not_isCompactGenerating_isZero_rat`, `isCompactlyGeneratedCat_rat`,
  `not_isCompactlyGeneratedCat_rat_op`: positive and negative witnesses on `K(Mod ℤ)`,
  `K(Mod ℚ)`, and `(K(Mod ℚ))ᵒᵖ`.
-/
@[expose] public section
universe w v v' u u₁ u₂
namespace CategoryTheory
open Category Limits Preadditive Opposite Pretriangulated ZeroObject
section PreadditiveDefs
variable {C : Type u} [Category.{v} C] [Preadditive C]
/-- `M` is `w`-compact if `preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w}`
preserves `Discrete I`-colimits for every `I : Type w`. -/
class IsCompactObject (M : C) : Prop where
  /-- Covariant additive Hom out of `M` preserves `Discrete I`-colimits for all `I : Type w`. -/
  preservesCoproducts : ∀ (I : Type w), PreservesColimitsOfShape (Discrete I)
    (preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w})
/-- Characterization of `IsCompactObject.{w} M` via preservation of `Discrete I`-colimits. -/
theorem isCompactObject_iff (M : C) : IsCompactObject.{w} M ↔ ∀ (I : Type w),
    PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w}) :=
  ⟨fun h ↦ h.preservesCoproducts, fun h ↦ ⟨h⟩⟩
/-- Morphism-universe `w = v` bridge for `IsCompactObject.{v} M`. -/
@[grind =] theorem isCompactObject_iff_v (M : C) : IsCompactObject.{v} M ↔
    ∀ (I : Type v), PreservesColimitsOfShape (Discrete I) (preadditiveCoyoneda.obj (op M)) :=
  ⟨fun h I ↦ have := h.preservesCoproducts I
    preservesColimitsOfShape_of_reflects_of_preserves _ AddCommGrpCat.uliftFunctor.{v, v},
   fun h ↦ ⟨fun I ↦ have := h I; inferInstance⟩⟩
namespace ObjectProperty
variable (C) in
/-- The object property of `w`-compact objects in a preadditive category `C`. -/
def compactObject : ObjectProperty C := fun M ↦ IsCompactObject.{w} M
variable (C) in
/-- Unfolding equation for `compactObject.{w} C`. -/
theorem compactObject_def : compactObject.{w} C = fun M ↦ IsCompactObject.{w} M := rfl
/-- Membership in `compactObject.{w} C` is `IsCompactObject.{w}`. -/
@[simp, grind =]
theorem compactObject_iff (M : C) : compactObject.{w} C M ↔ IsCompactObject.{w} M := Iff.rfl
/-- Morphism-universe characterization of `compactObject.{v} C M`. -/
theorem compactObject_v_iff (M : C) : compactObject.{v} C M ↔
    ∀ (I : Type v), PreservesColimitsOfShape (Discrete I) (preadditiveCoyoneda.obj (op M)) :=
  isCompactObject_iff_v M
end ObjectProperty
end PreadditiveDefs
section ShiftDefs
variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
namespace ObjectProperty
/-- `G` is `w`-compact generating if `G ≤ compactObject.{w} C` and shifted Homs detect `0`. -/
class IsCompactGenerating (G : ObjectProperty C) : Prop where
  /-- Every member of `G` is `w`-compact. -/
  le_compactObject : G ≤ compactObject.{w} C
  /-- Vanishing of `Hom(X⟦n⟧, Y)` for all `X ∈ G` and `n : ℤ` forces `IsZero Y`. -/
  isZero_of_forall_shift_hom_eq_zero :
    ∀ ⦃Y : C⦄, (∀ ⦃X : C⦄, G X → ∀ n : ℤ, ∀ f : X⟦n⟧ ⟶ Y, f = 0) → IsZero Y
/-- Explicit conjunction characterization of `G.IsCompactGenerating.{w}`. -/
@[simp, grind =] theorem isCompactGenerating_iff (G : ObjectProperty C) :
    G.IsCompactGenerating.{w} ↔ G ≤ compactObject.{w} C ∧
      ∀ ⦃Y : C⦄, (∀ ⦃X : C⦄, G X → ∀ n : ℤ, ∀ f : X⟦n⟧ ⟶ Y, f = 0) → IsZero Y :=
  ⟨fun h ↦ ⟨h.le_compactObject, h.isZero_of_forall_shift_hom_eq_zero⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
end ObjectProperty
variable (C) in
/-- `C` is `w`-compactly generated if it admits a `w`-compact generating family. -/
class IsCompactlyGeneratedCat : Prop where
  /-- Existence of a `w`-compact generating family in `C`. -/
  exists_isCompactGenerating : ∃ G : ObjectProperty C, G.IsCompactGenerating.{w}
/-- Explicit existential characterization of `IsCompactlyGeneratedCat.{w} C`. -/
@[simp, grind =] theorem isCompactlyGeneratedCat_iff :
    IsCompactlyGeneratedCat.{w} C ↔ ∃ G : ObjectProperty C, G.IsCompactGenerating.{w} :=
  ⟨fun h ↦ h.exists_isCompactGenerating, fun h ↦ ⟨h⟩⟩
end ShiftDefs
section DirectSumAndBasicClosure
variable {C : Type u} [Category.{v} C] [Preadditive C]
private noncomputable def homUliftCofan {I : Type w} [DecidableEq I] (M : C) (X : I → C) :
    Cofan (fun i ↦ (preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w}).obj (X i)) :=
  Cofan.mk (AddCommGrpCat.of (Π₀ i : I, ULift.{w} (M ⟶ X i))) fun i ↦ AddCommGrpCat.ofHom
    ((DFinsupp.singleAddHom (fun j : I ↦ ULift.{w} (M ⟶ X j)) i).comp
      ⟨⟨fun x ↦ ULift.up x.down, rfl⟩, fun _ _ ↦ rfl⟩)
private noncomputable def homUliftCofanIsColimit {I : Type w} [DecidableEq I] (M : C) (X : I → C) :
    IsColimit (homUliftCofan M X) :=
  let uH (j : I) : ULift.{w} (M ⟶ X j) →+
      (preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w}).obj (X j) :=
    ⟨⟨fun y ↦ ULift.up y.down, rfl⟩, fun _ _ ↦ rfl⟩
  Cofan.IsColimit.mk _
    (fun s ↦ AddCommGrpCat.ofHom (DFinsupp.sumAddHom fun j ↦ (s.inj j).hom.comp (uH j)))
    (fun s i ↦ AddCommGrpCat.ext fun x ↦
      DFinsupp.sumAddHom_single (fun j ↦ (s.inj j).hom.comp (uH j)) i (ULift.up x.down))
    fun s _ hm ↦ AddCommGrpCat.ext fun v ↦ DFunLike.congr_fun (DFinsupp.addHom_ext fun i x ↦
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hm i)) (ULift.up x.down)).trans
        (DFinsupp.sumAddHom_single (fun j ↦ (s.inj j).hom.comp (uH j)) i x).symm) v
private noncomputable def homCoprodComparison {I : Type w} [DecidableEq I]
    [HasCoproductsOfShape I C] (M : C) (X : I → C) : (Π₀ i : I, (M ⟶ X i)) →+ (M ⟶ ∐ X) :=
  DFinsupp.sumAddHom fun i ↦ rightComp M (Sigma.ι X i)
private lemma homCoprodComparison_single {I : Type w} [DecidableEq I] [HasCoproductsOfShape I C]
    (M : C) (X : I → C) (i : I) (g : M ⟶ X i) :
    homCoprodComparison M X (DFinsupp.single i g) = g ≫ Sigma.ι X i :=
  DFinsupp.sumAddHom_single (fun j ↦ rightComp M (Sigma.ι X j)) i g
private lemma homCoprodComparison_injective {I : Type w} [DecidableEq I] [HasCoproductsOfShape I C]
    (M : C) (X : I → C) : Function.Injective (homCoprodComparison M X) := by
  rw [injective_iff_map_eq_zero]; intro v hv; ext i₀
  let π : ∐ X ⟶ X i₀ := Sigma.desc (Pi.single i₀ (𝟙 (X i₀)))
  have hlhs : (rightComp M π).comp (homCoprodComparison M X) = DFinsupp.evalAddMonoidHom i₀ :=
    DFinsupp.addHom_ext fun i g ↦ by
      change homCoprodComparison M X (DFinsupp.single i g) ≫ π =
        (DFinsupp.single (β := fun j ↦ M ⟶ X j) i g) i₀
      rw [homCoprodComparison_single, assoc]
      by_cases h : i = i₀ <;> [subst h; skip] <;> simp [π, Pi.single_eq_of_ne, Ne.symm, *]
  exact (DFunLike.congr_fun hlhs v).symm.trans (by simp [hv])
private lemma isCompactObject_iff_bijective_homCoprodComparison
    [∀ I : Type w, HasCoproductsOfShape I C] (M : C) : IsCompactObject.{w} M ↔
    ∀ (I : Type w) [DecidableEq I] (X : I → C), Function.Bijective (homCoprodComparison M X) := by
  let FM := preadditiveCoyoneda.obj (op M) ⋙ AddCommGrpCat.uliftFunctor.{w}
  let upE {I : Type w} [DecidableEq I] (X : I → C) :
      (Π₀ i : I, (M ⟶ X i)) ≃+ (Π₀ i : I, ULift.{w} (M ⟶ X i)) :=
    DFinsupp.mapRange.addEquiv fun _ ↦ AddEquiv.ulift.symm
  let dnE {I : Type w} (X : I → C) : FM.obj (∐ X) ≃+ (M ⟶ ∐ X) := AddEquiv.ulift
  refine ⟨fun hM I _ X ↦ ?_, fun hbij ↦ ⟨fun I ↦ ⟨fun {K} ↦ ?_⟩⟩⟩
  · have := hM.preservesCoproducts I
    let hc := isColimitCofanMkObjOfIsColimit FM X (Sigma.ι X) (coproductIsCoproduct X)
    let e := (homUliftCofanIsColimit M X).coconePointUniqueUpToIso hc
    have hhom : homCoprodComparison M X =
        (dnE X).toAddMonoidHom.comp (e.hom.hom.comp (upE X).toAddMonoidHom) :=
      DFinsupp.addHom_ext fun i g ↦ by
        have h2 : upE X (DFinsupp.single i g) = DFinsupp.single i (ULift.up g) :=
          DFinsupp.mapRange_single (f := fun _ ↦ (AddEquiv.ulift.symm : _ → ULift.{w} _))
            (hf := fun _ ↦ rfl)
        have hfac := congrArg ULift.down (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
          ((homUliftCofanIsColimit M X).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩)) (ULift.up g))
        exact (homCoprodComparison_single M X i g).trans
          (hfac.symm.trans (congrArg (fun z ↦ dnE X (e.hom.hom z)) h2.symm))
    rw [show (homCoprodComparison M X : _ → _) = dnE X ∘ e.hom.hom ∘ upE X from
      funext fun v ↦ DFunLike.congr_fun hhom v]
    exact (dnE X).bijective.comp (e.addCommGroupIsoToAddEquiv.bijective.comp (upE X).bijective)
  · have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) FM :=
      preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct (K.obj ∘ Discrete.mk)) (by
        classical
        let X : I → C := K.obj ∘ Discrete.mk
        let φE := (upE X).symm.trans ((AddEquiv.ofBijective _ (hbij I X)).trans (dnE X).symm)
        refine IsColimit.ofIsoColimit
          ((IsColimit.precomposeHomEquiv Discrete.natIsoFunctor _).2 (homUliftCofanIsColimit M X))
          (Cocone.ext φE.toAddCommGrpIso fun ⟨i⟩ ↦ AddCommGrpCat.ext fun x ↦ ?_)
        have h1 : (upE X).symm (DFinsupp.single i (ULift.up x.down)) = DFinsupp.single i x.down :=
          DFinsupp.mapRange_single (f := fun _ ↦ (AddEquiv.ulift : ULift.{w} _ → _))
            (hf := fun _ ↦ rfl)
        exact congrArg (dnE X).symm ((congrArg (homCoprodComparison M X) h1).trans
          (homCoprodComparison_single M X i x.down)))
    exact preservesColimit_of_iso_diagram FM Discrete.natIsoFunctor.symm
/-- **Finite-subsum criterion for `w`-compactness**: `M` is `w`-compact iff every `f : M ⟶ ∐ X`
(`I : Type w`) factors as a finite sum `∑ i ∈ F, g i ≫ Sigma.ι X i`. -/
theorem isCompactObject_iff_exists_finset_sum [∀ I : Type w, HasCoproductsOfShape I C] (M : C) :
    IsCompactObject.{w} M ↔ ∀ (I : Type w) (X : I → C) (f : M ⟶ ∐ X),
      ∃ (F : Finset I) (g : ∀ i, M ⟶ X i), f = ∑ i ∈ F, g i ≫ Sigma.ι X i := by
  rw [isCompactObject_iff_bijective_homCoprodComparison]
  refine ⟨fun hbij I X f ↦ ?_, fun hsum I _ X ↦ ⟨homCoprodComparison_injective M X, fun f ↦ ?_⟩⟩
  · classical
    obtain ⟨v, rfl⟩ := (hbij I X).2 f; exact ⟨v.support, fun i ↦ v i, by
      dsimp only [homCoprodComparison]; rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl⟩
  · obtain ⟨F, g, rfl⟩ := hsum I X f; classical
    exact ⟨∑ i ∈ F, DFinsupp.single i (g i), (map_sum _ _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ homCoprodComparison_single M X i (g i))⟩
/-- Every zero object of a preadditive category is `w`-compact. -/
theorem isCompactObject_of_isZero {M : C} (hM : IsZero M) : IsCompactObject.{w} M where
  preservesCoproducts _ := ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨{
    desc _ := 0
    fac s j := AddCommGrpCat.ext fun x ↦ by
      have hx : x = 0 := ULift.ext (hM.eq_of_src x.down 0); simp [hx]
    uniq _ m _ := AddCommGrpCat.ext fun x ↦ by
      have hx : x = 0 := ULift.ext (hM.eq_of_src x.down 0); simp [hx] }⟩⟩⟩
/-- `IsCompactObject.{w}` is closed under retracts. -/
theorem isCompactObject_of_retract {N M : C} (r : Retract N M) (hM : IsCompactObject.{w} M) :
    IsCompactObject.{w} N := ⟨fun I ↦ ObjectProperty.IsStableUnderRetracts.of_retract
  (P := .preservesColimitsOfShape (Discrete I)) (r.op.map (preadditiveCoyoneda ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{w})) (hM.preservesCoproducts I)⟩
/-- `IsCompactObject.{w}` is preserved along isomorphisms. -/
theorem isCompactObject_of_iso {M N : C} (e : M ≅ N) (hM : IsCompactObject.{w} M) :
    IsCompactObject.{w} N := isCompactObject_of_retract e.symm.retract hM
/-- `IsCompactObject.{w}` is preserved by additive `ℤ`-shifts. -/
theorem isCompactObject_shift [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    {M : C} (hM : IsCompactObject.{w} M) (n : ℤ) : IsCompactObject.{w} (M⟦n⟧) where
  preservesCoproducts I := by
    have := hM.preservesCoproducts I; let adj := (shiftEquiv C n).toAdjunction
    have : (shiftEquiv C n).functor.Additive := by
      change (shiftFunctor C n).Additive; infer_instance
    let e₀ : preadditiveCoyoneda.obj (op (M⟦n⟧)) ≅
        shiftFunctor C (-n) ⋙ preadditiveCoyoneda.obj (op M) :=
      NatIso.ofComponents (fun Y ↦ (adj.homAddEquiv M Y).toAddCommGrpIso) fun g ↦
        AddCommGrpCat.ext fun x ↦ by exact adj.homEquiv_naturality_right x g
    exact preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerRight e₀ AddCommGrpCat.uliftFunctor.{w} ≪≫ Functor.associator _ _ _).symm
namespace ObjectProperty
/-- `compactObject.{w} C` contains `0 : C` whenever `C` has a zero object. -/
instance instContainsZeroCompactObject [HasZeroObject C] : (compactObject.{w} C).ContainsZero :=
  ⟨0, isZero_zero C, isCompactObject_of_isZero (isZero_zero C)⟩
/-- `compactObject.{w} C` is closed under retracts. -/
instance instIsStableUnderRetractsCompactObject : (compactObject.{w} C).IsStableUnderRetracts :=
  ⟨isCompactObject_of_retract⟩
/-- `compactObject.{w} C` is stable under all `ℤ`-shifts. -/
instance instIsStableUnderShiftCompactObject [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] : (compactObject.{w} C).IsStableUnderShift ℤ :=
  ⟨fun n ↦ ⟨fun _ hM ↦ isCompactObject_shift hM n⟩⟩
end ObjectProperty
private noncomputable def dfinsuppPrecomp {I : Type w} {A B : C}
    (u : A ⟶ B) (X : I → C) : (Π₀ i : I, (B ⟶ X i)) →+ (Π₀ i : I, (A ⟶ X i)) :=
  DFinsupp.mapRange.addMonoidHom fun i ↦ leftComp (X i) u
private lemma precomp_comm_homCoprodComparison {I : Type w} [DecidableEq I]
    [HasCoproductsOfShape I C] {A B : C} (u : A ⟶ B) (X : I → C) :
    (leftComp (∐ X) u).comp (homCoprodComparison B X) =
      (homCoprodComparison A X).comp (dfinsuppPrecomp u X) :=
  DFinsupp.addHom_ext fun i g ↦ by
    change u ≫ homCoprodComparison B X (DFinsupp.single i g) =
      homCoprodComparison A X (dfinsuppPrecomp u X (DFinsupp.single i g))
    have h1 : dfinsuppPrecomp u X (DFinsupp.single i g) =
        DFinsupp.single (β := fun j ↦ A ⟶ X j) i (u ≫ g) := by
      ext j; by_cases hj : i = j <;> [subst hj; skip] <;> simp [dfinsuppPrecomp, leftComp, *]
    rw [homCoprodComparison_single, h1, homCoprodComparison_single, assoc]
private lemma dfinsupp_exact_of_exact {I : Type w} {A B E : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (E i)]
    (f : ∀ i, A i →+ B i) (g : ∀ i, B i →+ E i) (hex : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DFinsupp.mapRange.addMonoidHom f) (DFinsupp.mapRange.addMonoidHom g) :=
  fun y ↦ ⟨fun hy ↦ by
    classical
    have hyi (i : I) : g i (y i) = 0 := by simpa using DFunLike.congr_fun hy i
    refine ⟨DFinsupp.mk y.support fun i ↦ ((hex i.1 (y i.1)).mp (hyi i.1)).choose, ?_⟩; ext i
    simp only [DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_apply, DFinsupp.mk_apply]
    split_ifs with h
    · exact ((hex i (y i)).mp (hyi i)).choose_spec
    · simp only [not_not, DFinsupp.mem_support_toFun] at h; rw [map_zero, h],
   fun ⟨x, hx⟩ ↦ by subst hx; ext i; simpa using (hex i (f i (x i))).mpr ⟨x i, rfl⟩⟩
end DirectSumAndBasicClosure
section TriangulatedClosureAndTransfer
section TriangulatedClosure
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
private lemma exact_postcomp_of_distTriang (M : C) (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (rightComp M T.mor₁) (rightComp M T.mor₂) :=
  fun f ↦ ⟨fun hf ↦ let ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f hf; ⟨g, hg.symm⟩,
    fun ⟨g, hg⟩ ↦ by
      rw [← hg]; change (g ≫ T.mor₁) ≫ T.mor₂ = 0
      rw [assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]⟩
private lemma exact_precomp_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    Function.Exact (leftComp Y T.mor₂) (leftComp Y T.mor₁) :=
  fun f ↦ ⟨fun hf ↦ let ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f hf; ⟨g, hg.symm⟩,
    fun ⟨g, hg⟩ ↦ by
      rw [← hg]; change T.mor₁ ≫ T.mor₂ ≫ g = 0
      rw [← assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]⟩
namespace ObjectProperty
/-- `compactObject.{w} C` is triangulated when `C` has `Type w`-coproducts. -/
instance instIsTriangulatedCompactObject [∀ I : Type w, HasCoproductsOfShape I C] :
    (compactObject.{w} C).IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    rw [compactObject_iff, isCompactObject_iff_bijective_homCoprodComparison]; intro I _ X
    have hTr := rot_of_distTriang T hT; have hTi := inv_rot_of_distTriang T hT
    have hbij {M : C} (hM : IsCompactObject.{w} M) :=
      (isCompactObject_iff_bijective_homCoprodComparison M).mp hM I X
    let dP {A B : C} (u : A ⟶ B) := dfinsuppPrecomp u X
    let pH {A B : C} (u : A ⟶ B) := leftComp (∐ X) u
    let hC (M : C) := homCoprodComparison M X
    let pC {A B : C} (u : A ⟶ B) := precomp_comm_homCoprodComparison u X
    let exD (S : Triangle C) (hS : S ∈ distTriang C) :=
      dfinsupp_exact_of_exact _ _ fun i ↦ exact_precomp_of_distTriang S hS (X i)
    let exP (S : Triangle C) (hS : S ∈ distTriang C) := exact_precomp_of_distTriang S hS (∐ X)
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (dP T.mor₃) (dP T.mor₂) (dP T.mor₁) (dP T.invRotate.mor₁)
      (pH T.mor₃) (pH T.mor₂) (pH T.mor₁) (pH T.invRotate.mor₁)
      (hC (T.obj₁⟦(1 : ℤ)⟧)) (hC T.obj₃) (hC T.obj₂) (hC T.obj₁) (hC (T.obj₃⟦(-1 : ℤ)⟧))
      (pC T.mor₃) (pC T.mor₂) (pC T.mor₁) (pC T.invRotate.mor₁)
      (exD T.rotate hTr) (exD T hT) (exD T.invRotate hTi)
      (exP T.rotate hTr) (exP T hT) (exP T.invRotate hTi) (hbij (isCompactObject_shift h₁ 1)).2
      (hbij h₃) (hbij h₁) (hbij (isCompactObject_shift h₃ (-1))).1
/-- In a pretriangulated category `C` with `Type w`-coproducts, `compactObject.{w} C` is thick. -/
instance instIsThickCompactObject [∀ I : Type w, HasCoproductsOfShape I C] :
    (compactObject.{w} C).IsThick := {}
/-- Binary biproduct characterization for `compactObject.{w} C`. -/
@[grind =] theorem compactObject_biprod_iff [∀ I : Type w, HasCoproductsOfShape I C]
    (X Y : C) : compactObject.{w} C (X ⊞ Y) ↔ compactObject.{w} C X ∧ compactObject.{w} C Y :=
  prop_biprod_iff_of_isThick (compactObject.{w} C) X Y
end ObjectProperty
/-- A binary biproduct `X ⊞ Y` is `w`-compact if and only if both `X` and `Y` are `w`-compact. -/
@[simp, grind =] theorem isCompactObject_biprod_iff
    [∀ I : Type w, HasCoproductsOfShape I C] (X Y : C) :
    IsCompactObject.{w} (X ⊞ Y) ↔ IsCompactObject.{w} X ∧ IsCompactObject.{w} Y :=
  ObjectProperty.compactObject_biprod_iff X Y
end TriangulatedClosure
/-- **Left-adjoint transfer of `w`-compactness** when `R` preserves `Type w`-coproducts. -/
theorem Adjunction.isCompactObject_obj
    {C : Type u₁} [Category.{v} C] [Preadditive C] [∀ I : Type w, HasCoproductsOfShape I C]
    {D : Type u₂} [Category.{v'} D] [Preadditive D] [∀ I : Type w, HasCoproductsOfShape I D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [hR : ∀ I : Type w, PreservesColimitsOfShape (Discrete I) R]
    {M : C} (hM : IsCompactObject.{w} M) : IsCompactObject.{w} (L.obj M) := by
  have : L.Additive := by
    have : L.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
    let eqv : Discrete (ULift.{w, 0} WalkingPair) ≌ Discrete WalkingPair :=
      Discrete.equivalence Equiv.ulift.{w, 0}
    have : HasBinaryCoproducts C := ⟨fun K ↦
      have : HasColimit (eqv.functor ⋙ K) := hasColimit_of_iso Discrete.natIsoFunctor
      hasColimit_of_equivalence_comp eqv⟩
    have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
    exact Functor.additive_of_preservesBinaryBiproducts L
  rw [isCompactObject_iff_exists_finset_sum] at hM ⊢; intro I Y f; have := hR I
  let eR : R.obj (∐ Y) ≅ ∐ (R.obj ∘ Y) := PreservesCoproduct.iso R Y
  obtain ⟨F, g, hg⟩ := hM I (R.obj ∘ Y) (adj.homEquiv M (∐ Y) f ≫ eR.hom)
  refine ⟨F, fun i ↦ (adj.homEquiv M (Y i)).symm (g i), (adj.homAddEquiv M (∐ Y)).injective ?_⟩
  have hf_eq : adj.homAddEquiv M (∐ Y) f = (∑ i ∈ F, g i ≫ Sigma.ι (R.obj ∘ Y) i) ≫ eR.inv := by
    change adj.homEquiv M (∐ Y) f = _; rw [← hg, assoc, eR.hom_inv_id, comp_id]
  rw [hf_eq, map_sum, Preadditive.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hιR : Sigma.ι (R.obj ∘ Y) i ≫ eR.inv = R.map (Sigma.ι Y i) := by
    rw [PreservesCoproduct.inv_hom]; exact ι_comp_sigmaComparison R Y i
  rw [assoc, hιR]
  exact (congrArg (fun k ↦ k ≫ R.map (Sigma.ι Y i))
    ((adj.homEquiv M (Y i)).apply_symm_apply (g i))).symm.trans
      (adj.homEquiv_naturality_right ((adj.homEquiv M (Y i)).symm (g i)) (Sigma.ι Y i)).symm
end TriangulatedClosureAndTransfer
section CompactGenerationAndLocalizing
section Conservativity
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- **Shifted-Hom conservativity** for a `w`-compact generating family `G`. -/
theorem ObjectProperty.isIso_iff_bijective_comp_of_isCompactGenerating
    (G : ObjectProperty C) [hG : G.IsCompactGenerating.{w}] {X₀ Y₀ : C} (f : X₀ ⟶ Y₀) :
    IsIso f ↔ ∀ ⦃X : C⦄, G X → ∀ n : ℤ, Function.Bijective (fun g : X⟦n⟧ ⟶ X₀ ↦ g ≫ f) := by
  refine ⟨fun _ _ _ _ ↦ ⟨fun _ _ hg ↦ (cancel_mono f).mp hg, fun h ↦ ⟨h ≫ inv f, by simp⟩⟩,
    fun hbij ↦ ?_⟩
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle f
  suffices hZ : IsZero Z from (Triangle.distinguished_iff_of_isZero₃ _ hZ).mp hT
  refine hG.isZero_of_forall_shift_hom_eq_zero fun X hX n h ↦ ?_
  have hvf : v ≫ (f⟦(1 : ℤ)⟧') = 0 := comp_distTriang_mor_zero₃₁ _ hT
  let e : (X⟦n - 1⟧)⟦(1 : ℤ)⟧ ≅ X⟦n⟧ :=
    (shiftFunctorAdd' C (n - 1) 1 n (sub_add_cancel n 1)).symm.app X
  have hpre0 : (shiftFunctor C (1 : ℤ)).preimage (e.hom ≫ h ≫ v) = 0 :=
    (hbij hX (n - 1)).1 <| ((shiftFunctor C (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_zero, assoc, assoc, hvf,
        comp_zero, comp_zero])).trans (zero_comp (f := f)).symm
  have hhv : h ≫ v = 0 := by
    rw [← e.inv_hom_id_assoc (h ≫ v), ← (shiftFunctor C (1 : ℤ)).map_preimage (e.hom ≫ h ≫ v),
      hpre0, Functor.map_zero, comp_zero]
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₃ _ hT h hhv; obtain ⟨k₀, rfl⟩ := (hbij hX n).2 k
  have hfu : f ≫ u = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [hk]; dsimp; rw [assoc, hfu, comp_zero]
end Conservativity
section RightOrthogonalCharacterization
variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
/-- `C` is `w`-compactly generated iff `(compactObject.{w} C).rightOrthogonal` consists of zeros. -/
theorem isCompactlyGeneratedCat_iff_forall_rightOrthogonal_isZero :
    IsCompactlyGeneratedCat.{w} C ↔
      ∀ Y : C, (ObjectProperty.compactObject.{w} C).rightOrthogonal Y → IsZero Y :=
  ⟨fun ⟨G, hG⟩ Y hY ↦ hG.isZero_of_forall_shift_hom_eq_zero fun _ hX n f ↦
      hY f (isCompactObject_shift (hG.le_compactObject _ hX) n),
   fun h ↦ ⟨⟨ObjectProperty.compactObject.{w} C, ⟨le_rfl, fun Y hY ↦ h Y fun X f hX ↦ by
     let e₀ : X⟦(0 : ℤ)⟧ ≅ X := (shiftFunctorZero C ℤ).app X
     rw [← e₀.inv_hom_id_assoc f, hY hX 0 (e₀.hom ≫ f), comp_zero]⟩⟩⟩⟩
/-- Right-orthogonal equality characterization of `IsCompactlyGeneratedCat.{w} C`. -/
theorem isCompactlyGeneratedCat_iff_rightOrthogonal_eq_isZero :
    IsCompactlyGeneratedCat.{w} C ↔
      (ObjectProperty.compactObject.{w} C).rightOrthogonal = IsZero (C := C) := by
  rw [isCompactlyGeneratedCat_iff_forall_rightOrthogonal_isZero]
  exact ⟨fun h ↦ by ext Y; exact ⟨h Y, fun hY _ f _ ↦ hY.eq_of_tgt f 0⟩, fun h _ hY ↦ h ▸ hY⟩
end RightOrthogonalCharacterization
section LocalizingFullFaithfulness
private def rightBijectiveClass {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] (F : C ⥤ D) (X₀ : C) : ObjectProperty C :=
  fun Y ↦ ∀ m : ℤ, Function.Bijective (fun g : X₀⟦m⟧ ⟶ Y ↦ F.map g)
private def leftBijectiveClass {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] (F : C ⥤ D) (Y₀ : C) : ObjectProperty C :=
  fun X ↦ ∀ m : ℤ, Function.Bijective (fun g : X⟦m⟧ ⟶ Y₀ ↦ F.map g)
private lemma rightBijectiveClass_closed_iso {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] (F : C ⥤ D) (X₀ : C) :
    (rightBijectiveClass F X₀).IsClosedUnderIsomorphisms :=
  ⟨fun e hY₁ m ↦ by
    let eqC := (Iso.refl (X₀⟦m⟧)).homCongr e.symm
    let eqD := (Iso.refl (F.obj (X₀⟦m⟧))).homCongr (F.mapIso e)
    rw [show (fun g : X₀⟦m⟧ ⟶ _ ↦ F.map g) = eqD ∘ (fun g ↦ F.map g) ∘ eqC from
      funext fun g ↦ by simp [eqC, eqD]]
    exact eqD.bijective.comp ((hY₁ m).comp eqC.bijective)⟩
private lemma leftBijectiveClass_closed_iso {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] (F : C ⥤ D) (Y₀ : C) :
    (leftBijectiveClass F Y₀).IsClosedUnderIsomorphisms :=
  ⟨fun e hX₁ m ↦ by
    let em := (shiftFunctor C m).mapIso e
    let eqC := em.symm.homCongr (Iso.refl Y₀)
    let eqD := (F.mapIso em).homCongr (Iso.refl (F.obj Y₀))
    rw [show (fun g : _⟦m⟧ ⟶ Y₀ ↦ F.map g) = eqD ∘ (fun g ↦ F.map g) ∘ eqC from
      funext fun g ↦ by simp [eqC, eqD]]
    exact eqD.bijective.comp ((hX₁ m).comp eqC.bijective)⟩
private noncomputable def shiftConjEquiv {B : Type*} [Category B] [HasShift B ℤ] (a : ℤ)
    {U A V W : B} (eU : U ≅ A⟦a⟧) (eV : W ≅ V⟦a⟧) : (A ⟶ V) ≃ (U ⟶ W) :=
  ((shiftEquiv B a).fullyFaithfulFunctor.homEquiv).trans (eU.symm.homCongr eV.symm)
private lemma rightBijectiveClass_shift {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    (X₀ : C) (a : ℤ) {Y : C} (hY : rightBijectiveClass F X₀ Y) :
    rightBijectiveClass F X₀ (Y⟦a⟧) := fun m ↦ by
  let eC : X₀⟦m⟧ ≅ (X₀⟦m - a⟧)⟦a⟧ := (shiftFunctorAdd' C (m - a) a m (sub_add_cancel m a)).app X₀
  let eqC := shiftConjEquiv a eC (.refl (Y⟦a⟧))
  let eqD := shiftConjEquiv a (F.mapIso eC ≪≫ (F.commShiftIso a).app _) ((F.commShiftIso a).app Y)
  have hcomm : (fun g : X₀⟦m⟧ ⟶ Y⟦a⟧ ↦ F.map g) = eqD ∘ (fun k ↦ F.map k) ∘ eqC.symm := by
    funext g; obtain ⟨k, rfl⟩ := eqC.surjective g
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    change F.map (eC.hom ≫ (k⟦a⟧') ≫ 𝟙 _) =
      (F.map eC.hom ≫ (F.commShiftIso a).hom.app _) ≫ ((F.map k)⟦a⟧') ≫ (F.commShiftIso a).inv.app Y
    rw [comp_id, Functor.map_comp, assoc, F.commShiftIso_inv_naturality k a,
      ← assoc ((F.commShiftIso a).hom.app _), Iso.hom_inv_id_app, id_comp]
  rw [hcomm]; exact eqD.bijective.comp ((hY (m - a)).comp eqC.symm.bijective)
private lemma leftBijectiveClass_shift {C : Type u₁} [Category.{v} C] [HasShift C ℤ]
    {D : Type u₂} [Category.{v'} D] (F : C ⥤ D) (Y₀ : C) (a : ℤ)
    {X : C} (hX : leftBijectiveClass F Y₀ X) : leftBijectiveClass F Y₀ (X⟦a⟧) := fun m ↦ by
  let e : (X⟦a⟧)⟦m⟧ ≅ X⟦a + m⟧ := (shiftFunctorAdd C a m).symm.app X
  let eqC := e.homCongr (Iso.refl Y₀)
  let eqD := (F.mapIso e).symm.homCongr (Iso.refl (F.obj Y₀))
  rw [show (fun g : (X⟦a⟧)⟦m⟧ ⟶ Y₀ ↦ F.map g) = eqD ∘ (fun g ↦ F.map g) ∘ eqC from
    funext fun g ↦ by simp [eqC, eqD]]
  exact eqD.bijective.comp ((hX (a + m)).comp eqC.bijective)
private lemma bijective_map_shift_of_bijective_commShift
    {C : Type u₁} [Category.{v} C] [HasShift C ℤ] {D : Type u₂} [Category.{v'} D] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] {X Y : C}
    (h : ∀ n : ℤ, Function.Bijective (fun g : X ⟶ Y⟦n⟧ ↦ F.map g ≫ (F.commShiftIso n).hom.app Y))
    (m : ℤ) : Function.Bijective (fun g : X⟦m⟧ ⟶ Y ↦ F.map g) := by
  let eC : (X⟦m⟧)⟦-m⟧ ≅ X := (shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).app X
  let eqD := (shiftConjEquiv (-m) (F.mapIso eC.symm ≪≫ (F.commShiftIso (-m)).app (X⟦m⟧))
    (.refl ((F.obj Y)⟦-m⟧))).symm
  let eqC := shiftConjEquiv (-m) eC.symm (.refl (Y⟦-m⟧))
  let targetMap := fun k : X ⟶ Y⟦-m⟧ ↦ F.map k ≫ (F.commShiftIso (-m)).hom.app Y
  have hcomm : (fun g : X⟦m⟧ ⟶ Y ↦ F.map g) = eqD ∘ targetMap ∘ eqC := by
    funext g; apply eqD.symm.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    change (F.map eC.inv ≫ (F.commShiftIso (-m)).hom.app (X⟦m⟧)) ≫ (F.map g)⟦-m⟧' ≫ 𝟙 _ =
      F.map (eC.inv ≫ g⟦-m⟧' ≫ 𝟙 _) ≫ (F.commShiftIso (-m)).hom.app Y
    simp [Functor.map_comp, F.commShiftIso_hom_naturality g (-m)]
  rw [hcomm]; exact eqD.bijective.comp ((h (-m)).comp eqC.bijective)
private noncomputable def sigmaDescEquiv {B : Type*} [Category B] {J : Type*} {Z : J → B}
    [HasCoproduct Z] {P : B} (e : P ≅ ∐ Z) (W : B) : (P ⟶ W) ≃ (∀ j : J, Z j ⟶ W) :=
  ⟨fun g j ↦ Sigma.ι Z j ≫ e.inv ≫ g, fun fam ↦ e.hom ≫ Sigma.desc fam, fun g ↦ by
     rw [← cancel_epi e.inv, e.inv_hom_id_assoc]
     exact Sigma.hom_ext _ _ fun j ↦ Sigma.ι_comp_desc _ j,
   fun fam ↦ funext fun j ↦ by dsimp; rw [e.inv_hom_id_assoc, Sigma.ι_comp_desc]⟩
private lemma leftBijectiveClass_closed_coprod
    {C : Type u₁} [Category.{v} C] [HasShift C ℤ] [∀ I : Type v, HasCoproductsOfShape I C]
    {D : Type u₂} [Category.{v'} D] [∀ I : Type v, HasCoproductsOfShape I D]
    (F : C ⥤ D) [∀ J : Type v, PreservesColimitsOfShape (Discrete J) F] (Y₀ : C) (J : Type v) :
    (leftBijectiveClass F Y₀).IsClosedUnderColimitsOfShape (Discrete J) := by
  have := leftBijectiveClass_closed_iso F Y₀
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun _ ⟨K, hK⟩ ↦
    (leftBijectiveClass F Y₀).prop_of_iso
      (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := K))).symm fun m ↦ ?_
  let X : J → C := K.obj ∘ Discrete.mk
  let eShift : (∐ X)⟦m⟧ ≅ ∐ (fun j ↦ (X j)⟦m⟧) := PreservesCoproduct.iso (shiftFunctor C m) X
  let eF : F.obj ((∐ X)⟦m⟧) ≅ ∐ (fun j ↦ F.obj ((X j)⟦m⟧)) :=
    F.mapIso eShift ≪≫ PreservesCoproduct.iso F (fun j ↦ (X j)⟦m⟧)
  let eqC := sigmaDescEquiv eShift Y₀; let eqD := (sigmaDescEquiv eF (F.obj Y₀)).symm
  let mapPi := Equiv.piCongrRight fun j ↦ Equiv.ofBijective _ (hK ⟨j⟩ m)
  have hcomm : (fun g : (∐ X)⟦m⟧ ⟶ Y₀ ↦ F.map g) = eqD ∘ mapPi ∘ eqC := by
    funext g; apply eqD.symm.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]; funext j
    change Sigma.ι (fun i ↦ F.obj ((X i)⟦m⟧)) j ≫ eF.inv ≫ F.map g =
      F.map (Sigma.ι (fun i ↦ (X i)⟦m⟧) j ≫ eShift.inv ≫ g)
    dsimp [eF]; rw [assoc, ← assoc _ (sigmaComparison F (fun i ↦ (X i)⟦m⟧)),
      ι_comp_sigmaComparison, Functor.map_comp, Functor.map_comp]
  rw [hcomm]; exact eqD.bijective.comp (mapPi.bijective.comp eqC.bijective)
section LocalizingTriangulatedHelpers
variable {C : Type u₁} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
private lemma rightBijectiveClass_triangulated (X₀ : C) :
    (rightBijectiveClass F X₀).IsTriangulated := by
  have := rightBijectiveClass_closed_iso F X₀
  refine {
    exists_zero := ⟨0, isZero_zero C, fun _ ↦ ⟨fun g₁ g₂ _ ↦ (isZero_zero C).eq_of_tgt g₁ g₂,
      fun k ↦ ⟨0, (F.map_zero _ _).trans ((F.map_isZero (isZero_zero C)).eq_of_tgt 0 k)⟩⟩⟩
    isStableUnderShiftBy a := ⟨fun _ hY ↦ rightBijectiveClass_shift F X₀ a hY⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ m ↦ ?_ }
  let M := X₀⟦m⟧; have hT₁ := inv_rot_of_distTriang T hT; have hT₂ := rot_of_distTriang T hT
  let pC {A B : C} (u : A ⟶ B) := rightComp M u
  let pD {A B : C} (u : A ⟶ B) := rightComp (F.obj M) (F.map u)
  let fM (Y : C) := F.mapAddHom (X := M) (Y := Y)
  have sq {A B : C} (u : A ⟶ B) : (pD u).comp (fM A) = (fM B).comp (pC u) :=
    AddMonoidHom.ext fun g ↦ (F.map_comp g u).symm
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (pC T.invRotate.mor₁) (pC T.mor₁) (pC T.mor₂) (pC T.mor₃)
    (pD T.invRotate.mor₁) (pD T.mor₁) (pD T.mor₂) (pD T.mor₃)
    (fM (T.obj₃⟦(-1 : ℤ)⟧)) (fM T.obj₁) (fM T.obj₂) (fM T.obj₃) (fM (T.obj₁⟦(1 : ℤ)⟧))
    (sq T.invRotate.mor₁) (sq T.mor₁) (sq T.mor₂) (sq T.mor₃)
    (exact_postcomp_of_distTriang M T.invRotate hT₁) (exact_postcomp_of_distTriang M T hT)
    (exact_postcomp_of_distTriang M T.rotate hT₂)
    (exact_postcomp_of_distTriang (F.obj M) _ (F.map_distinguished T.invRotate hT₁))
    (exact_postcomp_of_distTriang (F.obj M) _ (F.map_distinguished T hT))
    (exact_postcomp_of_distTriang (F.obj M) _ (F.map_distinguished T.rotate hT₂))
    (rightBijectiveClass_shift F X₀ (-1 : ℤ) h₃ m).2 (h₁ m) (h₃ m)
    (rightBijectiveClass_shift F X₀ (1 : ℤ) h₁ m).1
private lemma leftBijectiveClass_triangulated (Y₀ : C) :
    (leftBijectiveClass F Y₀).IsTriangulated := by
  have := leftBijectiveClass_closed_iso F Y₀
  refine {
    exists_zero := ⟨0, isZero_zero C, fun m ↦
      let hZ₁ := (shiftFunctor C m).map_isZero (isZero_zero C)
      ⟨fun g₁ g₂ _ ↦ hZ₁.eq_of_src g₁ g₂,
       fun k ↦ ⟨0, (F.map_zero _ _).trans ((F.map_isZero hZ₁).eq_of_src 0 k)⟩⟩⟩
    isStableUnderShiftBy a := ⟨fun _ hX ↦ leftBijectiveClass_shift F Y₀ a hX⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ m ↦ ?_ }
  let Tm := (Triangle.shiftFunctor C m).obj T; have hTm := Triangle.shift_distinguished T hT m
  let Tr := (Triangle.shiftFunctor C m).obj T.rotate
  have hTr := Triangle.shift_distinguished T.rotate (rot_of_distTriang T hT) m
  let Ti := (Triangle.shiftFunctor C m).obj T.invRotate
  have hTi := Triangle.shift_distinguished T.invRotate (inv_rot_of_distTriang T hT) m
  let pC {A B : C} (u : A ⟶ B) := leftComp Y₀ u
  let pD {A B : C} (u : A ⟶ B) := leftComp (F.obj Y₀) (F.map u)
  let fM (X : C) := F.mapAddHom (X := X) (Y := Y₀)
  have sq {A B : C} (u : A ⟶ B) : (pD u).comp (fM B) = (fM A).comp (pC u) :=
    AddMonoidHom.ext fun g ↦ (F.map_comp u g).symm
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (pC Tr.mor₂) (pC Tm.mor₂) (pC Tm.mor₁) (pC Ti.mor₁)
    (pD Tr.mor₂) (pD Tm.mor₂) (pD Tm.mor₁) (pD Ti.mor₁)
    (fM ((T.obj₁⟦(1 : ℤ)⟧)⟦m⟧)) (fM (T.obj₃⟦m⟧)) (fM (T.obj₂⟦m⟧)) (fM (T.obj₁⟦m⟧))
    (fM ((T.obj₃⟦(-1 : ℤ)⟧)⟦m⟧)) (sq Tr.mor₂) (sq Tm.mor₂) (sq Tm.mor₁) (sq Ti.mor₁)
    (exact_precomp_of_distTriang Tr hTr Y₀) (exact_precomp_of_distTriang Tm hTm Y₀)
    (exact_precomp_of_distTriang Ti hTi Y₀)
    (exact_precomp_of_distTriang _ (F.map_distinguished Tr hTr) (F.obj Y₀))
    (exact_precomp_of_distTriang _ (F.map_distinguished Tm hTm) (F.obj Y₀))
    (exact_precomp_of_distTriang _ (F.map_distinguished Ti hTi) (F.obj Y₀))
    (leftBijectiveClass_shift F Y₀ (1 : ℤ) h₁ m).2 (h₃ m) (h₁ m)
    (leftBijectiveClass_shift F Y₀ (-1 : ℤ) h₃ m).1
end LocalizingTriangulatedHelpers
private lemma rightBijectiveClass_closed_coprod
    {C : Type u₁} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ I : Type v, HasCoproductsOfShape I C]
    {D : Type u₂} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ I : Type v, HasCoproductsOfShape I D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.Additive] [∀ J : Type v, PreservesColimitsOfShape (Discrete J) F]
    {X₀ : C} (hX₀ : IsCompactObject.{v} X₀) (hFX₀ : IsCompactObject.{v} (F.obj X₀))
    (J : Type v) : (rightBijectiveClass F X₀).IsClosedUnderColimitsOfShape (Discrete J) := by
  have := rightBijectiveClass_closed_iso F X₀
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun _ ⟨K, hK⟩ ↦ ?_; classical
  refine (rightBijectiveClass F X₀).prop_of_iso
    (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := K))).symm fun m ↦ ?_
  let Y : J → C := K.obj ∘ Discrete.mk; let M := X₀⟦m⟧
  have hFM : IsCompactObject.{v} (F.obj M) :=
    isCompactObject_of_iso ((F.commShiftIso m).symm.app X₀ : (F.obj X₀)⟦m⟧ ≅ F.obj M)
      (isCompactObject_shift hFX₀ m)
  have hbijC := (isCompactObject_iff_bijective_homCoprodComparison M).mp
    (isCompactObject_shift hX₀ m) J Y
  have hbijD := (isCompactObject_iff_bijective_homCoprodComparison (F.obj M)).mp hFM J (F.obj ∘ Y)
  let ePres : F.obj (∐ Y) ≅ ∐ (F.obj ∘ Y) := PreservesCoproduct.iso F Y
  let postIso := (Iso.refl (F.obj M)).homCongr ePres.symm
  let mapDF : (Π₀ j : J, (M ⟶ Y j)) ≃+ (Π₀ j : J, (F.obj M ⟶ F.obj (Y j))) :=
    DFinsupp.mapRange.addEquiv fun j ↦ AddEquiv.ofBijective F.mapAddHom (hK ⟨j⟩ m)
  have hhom : F.mapAddHom.comp (homCoprodComparison M Y) =
      (rightComp (F.obj M) ePres.inv).comp
        ((homCoprodComparison (F.obj M) (F.obj ∘ Y)).comp mapDF.toAddMonoidHom) :=
    DFinsupp.addHom_ext fun j g ↦ by
      have hmap : mapDF (DFinsupp.single j g) =
          DFinsupp.single (β := fun i ↦ F.obj M ⟶ F.obj (Y i)) j (F.map g) := by
        ext i; by_cases hij : j = i <;> [subst hij; skip] <;> simp [mapDF, *]
        rfl
      change F.map (homCoprodComparison M Y (DFinsupp.single j g)) =
        homCoprodComparison (F.obj M) (F.obj ∘ Y) (mapDF (DFinsupp.single j g)) ≫ ePres.inv
      rw [homCoprodComparison_single, F.map_comp, hmap,
        homCoprodComparison_single, assoc, PreservesCoproduct.inv_hom]
      exact congrArg (F.map g ≫ ·) (ι_comp_sigmaComparison F Y j).symm
  have hbijComp : Function.Bijective ((fun g : M ⟶ ∐ Y ↦ F.map g) ∘ homCoprodComparison M Y) := by
    rw [show (fun g : M ⟶ ∐ Y ↦ F.map g) ∘ homCoprodComparison M Y =
        postIso ∘ homCoprodComparison (F.obj M) (F.obj ∘ Y) ∘ mapDF from
      funext fun v ↦ (DFunLike.congr_fun hhom v).trans (by simp [postIso, rightComp])]
    exact postIso.bijective.comp (hbijD.comp mapDF.bijective)
  exact (Function.Bijective.of_comp_iff (fun g : M ⟶ ∐ Y ↦ F.map g) hbijC).mp hbijComp
section LocalizingPublic
variable {C : Type u₁} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ I : Type v, HasCoproductsOfShape I C] {D : Type u₂} [Category.{v'} D] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [∀ I : Type v, HasCoproductsOfShape I D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [∀ I : Type v, PreservesColimitsOfShape (Discrete I) F] (P : ObjectProperty C)
/-- **Existence of full faithfulness on `P.localizingClosure`**. -/
theorem ObjectProperty.nonempty_fullyFaithful_localizingClosure_comp
    (hP : P ≤ ObjectProperty.compactObject.{v} C)
    (hFP : ∀ ⦃X : C⦄, P X → IsCompactObject.{v} (F.obj X))
    (hbij : ∀ ⦃X Y : C⦄, P X → P Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ ↦ F.map g ≫ (F.commShiftIso n).hom.app Y)) :
    Nonempty ((P.localizingClosure.ι ⋙ F).FullyFaithful) := by
  have hStep₁ : ∀ ⦃X₀ : C⦄, P X₀ → P.localizingClosure ≤ rightBijectiveClass F X₀ := fun X₀ hX₀ ↦ by
    have := rightBijectiveClass_triangulated F X₀; have := rightBijectiveClass_closed_iso F X₀
    have := rightBijectiveClass_closed_coprod F (hP X₀ hX₀) (hFP hX₀)
    exact ObjectProperty.localizingClosure_le fun Y₀ hY₀ m ↦
      bijective_map_shift_of_bijective_commShift F (hbij hX₀ hY₀) m
  have hB : ∀ X Y : P.localizingClosure.FullSubcategory,
      Function.Bijective (fun g : X ⟶ Y ↦ (P.localizingClosure.ι ⋙ F).map g) := fun X Y ↦ by
    have hStep₂ : P.localizingClosure ≤ leftBijectiveClass F Y.1 := by
      have := leftBijectiveClass_triangulated F Y.1; have := leftBijectiveClass_closed_iso F Y.1
      have := leftBijectiveClass_closed_coprod F Y.1
      exact ObjectProperty.localizingClosure_le fun X₀ hX₀ m ↦ hStep₁ hX₀ Y.1 Y.2 m
    let e₀ : X.1 ≅ X.1⟦(0 : ℤ)⟧ := ((shiftFunctorZero C ℤ).app X.1).symm
    let eqC := (ObjectProperty.fullyFaithfulι P.localizingClosure).homEquiv.trans
      (e₀.homCongr (Iso.refl Y.1))
    let eqD := (F.mapIso e₀).symm.homCongr (Iso.refl (F.obj Y.1))
    have hcomm : (fun g : X ⟶ Y ↦ (P.localizingClosure.ι ⋙ F).map g) =
        eqD ∘ (fun k : X.1⟦(0 : ℤ)⟧ ⟶ Y.1 ↦ F.map k) ∘ eqC := funext fun g ↦ by
      simp [eqC, eqD]; rfl
    rw [hcomm]; exact eqD.bijective.comp ((hStep₂ X.1 X.2 0).comp eqC.bijective)
  exact ⟨⟨fun {X Y} f ↦ (Equiv.ofBijective _ (hB X Y)).symm f,
    fun {X Y} f ↦ (Equiv.ofBijective _ (hB X Y)).apply_symm_apply f,
    fun {X Y} g ↦ (Equiv.ofBijective _ (hB X Y)).symm_apply_apply g⟩⟩
/-- **Full faithfulness propagation to `P.localizingClosure`**. -/
noncomputable def ObjectProperty.fullyFaithfulLocalizingClosureComp
    (hP : P ≤ ObjectProperty.compactObject.{v} C)
    (hFP : ∀ ⦃X : C⦄, P X → IsCompactObject.{v} (F.obj X)) (hbij : ∀ ⦃X Y : C⦄, P X → P Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ ↦ F.map g ≫ (F.commShiftIso n).hom.app Y)) :
    (P.localizingClosure.ι ⋙ F).FullyFaithful :=
  (ObjectProperty.nonempty_fullyFaithful_localizingClosure_comp F P hP hFP hbij).some
/-- `P.localizingClosure.ι ⋙ F` is full when `F` preserves `v`-compactness and shifted Homs. -/
theorem ObjectProperty.full_localizingClosure_comp (hP : P ≤ ObjectProperty.compactObject.{v} C)
    (hFP : ∀ ⦃X : C⦄, P X → IsCompactObject.{v} (F.obj X)) (hbij : ∀ ⦃X Y : C⦄, P X → P Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ ↦ F.map g ≫ (F.commShiftIso n).hom.app Y)) :
    (P.localizingClosure.ι ⋙ F).Full :=
  (ObjectProperty.fullyFaithfulLocalizingClosureComp F P hP hFP hbij).full
/-- `P.localizingClosure.ι ⋙ F` is faithful when `F` preserves `v`-compactness and shifted Homs. -/
theorem ObjectProperty.faithful_localizingClosure_comp (hP : P ≤ ObjectProperty.compactObject.{v} C)
    (hFP : ∀ ⦃X : C⦄, P X → IsCompactObject.{v} (F.obj X)) (hbij : ∀ ⦃X Y : C⦄, P X → P Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ ↦ F.map g ≫ (F.commShiftIso n).hom.app Y)) :
    (P.localizingClosure.ι ⋙ F).Faithful :=
  (ObjectProperty.fullyFaithfulLocalizingClosureComp F P hP hFP hbij).faithful
end LocalizingPublic
end LocalizingFullFaithfulness
end CompactGenerationAndLocalizing
end CategoryTheory

namespace HomotopyCategory
open CategoryTheory Category Limits Preadditive Opposite Pretriangulated ZeroObject
open scoped CategoryTheory.Pretriangulated.Opposite
section NonVacuityWitnesses
/-- `(HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))ᵒᵖ` is a nontrivial type. -/
theorem nontrivial_rat_op_homotopy : Nontrivial ((HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))ᵒᵖ) :=
  Opposite.op_injective.nontrivial
attribute [local instance] nontrivial_rat_op_homotopy
private lemma isCompactObject_moduleCat_ring (R : Type) [Ring R] :
    IsCompactObject.{0} (ModuleCat.of R R) :=
  ⟨fun _ ↦ by
    let eqvObj (M : ModuleCat.{0} R) : (ModuleCat.of R R ⟶ M) ≃+ M :=
      ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf R ℤ M).toAddEquiv
    let e₀ : preadditiveCoyoneda.obj (op (ModuleCat.of R R)) ≅
        forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} :=
      NatIso.ofComponents (fun M ↦ (eqvObj M).toAddCommGrpIso) fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl
    exact preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerRight e₀ AddCommGrpCat.uliftFunctor.{0}).symm⟩
private lemma isCompactObject_single_ring (R : Type) [Ring R] :
    IsCompactObject.{0} ((singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) := by
  rw [isCompactObject_iff_exists_finset_sum]; intro I X f
  let Q := quotient (ModuleCat.{0} R) (.up ℤ)
  let S0 := HomologicalComplex.single (ModuleCat.{0} R) (.up ℤ) 0
  have hRc : Q.obj (S0.obj (ModuleCat.of R R)) =
      (singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R) := rfl
  choose K hK using fun i : I ↦ quotient_obj_surjective (X i)
  let eX : ∐ (Q.obj ∘ K) ≅ ∐ X := Sigma.mapIso fun i ↦ eqToIso (hK i)
  let eQ : Q.obj (∐ K) ≅ ∐ (Q.obj ∘ K) := PreservesCoproduct.iso Q K
  obtain ⟨φ, hφ⟩ := Q.map_surjective (eqToHom hRc ≫ f ≫ eX.inv ≫ eQ.inv)
  let ev0 := HomologicalComplex.eval (ModuleCat.{0} R) (.up ℤ) 0
  let eEv : ev0.obj (∐ K) ≅ ∐ (ev0.obj ∘ K) := PreservesCoproduct.iso ev0 K
  let eRc := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).symm
  obtain ⟨F, h0, hh0⟩ := (isCompactObject_iff_exists_finset_sum (ModuleCat.of R R)).mp
    (isCompactObject_moduleCat_ring R) I (ev0.obj ∘ K) (eRc.hom ≫ φ.f 0 ≫ eEv.hom)
  classical
  let ψ (i : I) : S0.obj (ModuleCat.of R R) ⟶ K i := φ ≫ Sigma.desc (Pi.single i (𝟙 (K i)))
  have hEvP (i : I) : eEv.hom ≫ Sigma.desc (Pi.single i (𝟙 (ev0.obj (K i)))) =
      ev0.map (Sigma.desc (Pi.single i (𝟙 (K i)))) := by
    rw [← cancel_epi eEv.inv, eEv.inv_hom_id_assoc]; refine Sigma.hom_ext _ _ fun j ↦ ?_
    have hιE : Sigma.ι (ev0.obj ∘ K) j ≫ eEv.inv = ev0.map (Sigma.ι K j) := by
      rw [PreservesCoproduct.inv_hom]; exact ι_comp_sigmaComparison ev0 K j
    rw [← assoc, hιE, ← ev0.map_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [Pi.single_eq_of_ne, ev0, *]
  have hφ_sum : φ = ∑ i ∈ F, ψ i ≫ Sigma.ι K i := HomologicalComplex.from_single_hom_ext <| by
    change φ.f 0 = ev0.map (∑ i ∈ F, ψ i ≫ Sigma.ι K i)
    rw [← cancel_epi eRc.hom, ← cancel_mono eEv.hom, assoc, hh0, Functor.map_sum,
      Preadditive.comp_sum, Preadditive.sum_comp]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    let π0 : ∐ (ev0.obj ∘ K) ⟶ ev0.obj (K i) :=
      Sigma.desc (Pi.single (M := fun j ↦ ev0.obj (K j) ⟶ ev0.obj (K i)) i (𝟙 _))
    have hc := congrArg (· ≫ π0) hh0
    change (eRc.hom ≫ φ.f 0 ≫ eEv.hom) ≫ π0 = (∑ j ∈ F, h0 j ≫ Sigma.ι (ev0.obj ∘ K) j) ≫ π0 at hc
    rw [Preadditive.sum_comp, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [assoc, Sigma.ι_comp_desc, Pi.single_eq_of_ne hji, comp_zero])
      (fun hiF ↦ absurd hi hiF), assoc (h0 i), Sigma.ι_comp_desc,
      Pi.single_eq_same (M := fun j ↦ ev0.obj (K j) ⟶ ev0.obj (K i))] at hc
    have hhi : h0 i = eRc.hom ≫ ev0.map (ψ i) :=
      (Category.comp_id (h0 i)).symm.trans (hc.symm.trans (by rw [assoc, assoc, hEvP i]; rfl))
    have hι0 : ev0.map (Sigma.ι K i) ≫ eEv.hom = Sigma.ι (ev0.obj ∘ K) i := by
      rw [← cancel_mono eEv.inv, assoc, eEv.hom_inv_id, comp_id, PreservesCoproduct.inv_hom]
      exact (ι_comp_sigmaComparison ev0 K i).symm
    rw [ev0.map_comp, assoc, assoc, hι0, ← assoc, ← hhi]
  refine ⟨F, fun i ↦ eqToHom hRc.symm ≫ Q.map (ψ i) ≫ eqToHom (hK i), ?_⟩
  rw [show f = eqToHom hRc.symm ≫ Q.map φ ≫ eQ.hom ≫ eX.hom by rw [hφ]; simp,
    hφ_sum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQι : Q.map (Sigma.ι K i) ≫ eQ.hom = Sigma.ι (Q.obj ∘ K) i := by
    rw [← cancel_mono eQ.inv, assoc, eQ.hom_inv_id, comp_id, PreservesCoproduct.inv_hom]
    exact (ι_comp_sigmaComparison Q K i).symm
  rw [Q.map_comp, assoc, assoc, reassoc_of% hQι]; simp [eX]
/-- Positive witness for `IsCompactObject.{0}`: `ℤ[0]` is `0`-compact in `K(Mod ℤ)`. -/
theorem isCompactObject_single_int :
    IsCompactObject.{0} ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) :=
  isCompactObject_single_ring ℤ
/-- Negative witness for `IsCompactObject.{0}`: `∐ ℕ, ℤ[0]` is nonzero and not `0`-compact. -/
theorem not_isCompactObject_coprod_single_int :
    let Z0 := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    ¬ IsZero (∐ fun _ : ℕ ↦ Z0) ∧ ¬ IsCompactObject.{0} (∐ fun _ : ℕ ↦ Z0) := by
  intro Z0; let W : HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ) := ∐ fun _ : ℕ ↦ Z0
  have hZ0 : ¬ IsZero Z0 := fun h ↦ not_subsingleton ℤ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff 0 _).mp h
  refine ⟨fun hW0 ↦ ?_, fun hcomp ↦ ?_⟩
  · have hιπ : Sigma.ι (fun _ : ℕ ↦ Z0) 0 ≫ Sigma.desc (Pi.single 0 (𝟙 Z0)) = 𝟙 Z0 := by simp
    rw [hW0.eq_of_tgt (Sigma.ι (fun _ : ℕ ↦ Z0) 0) 0, zero_comp] at hιπ
    exact hZ0 ((IsZero.iff_id_eq_zero Z0).mpr hιπ.symm)
  · obtain ⟨F, g, hg⟩ := (isCompactObject_iff_exists_finset_sum W).mp hcomp ℕ (fun _ ↦ Z0) (𝟙 W)
    let m : ℕ := F.sup id + 1; let πm : W ⟶ Z0 := Sigma.desc (Pi.single m (𝟙 Z0))
    have hm : m ∉ F := fun hmF ↦ Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hmF))
    have hlhs : Sigma.ι (fun _ : ℕ ↦ Z0) m ≫ 𝟙 W ≫ πm = 𝟙 Z0 := by
      dsimp [πm]; rw [id_comp, Sigma.ι_comp_desc, Pi.single_eq_same]
    have hrhs : Sigma.ι (fun _ : ℕ ↦ Z0) m ≫
        (∑ k ∈ F, g k ≫ Sigma.ι (fun _ : ℕ ↦ Z0) k) ≫ πm = 0 := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [assoc (g k), Sigma.ι_comp_desc,
        Pi.single_eq_of_ne (fun hkm : k = m ↦ hm (hkm ▸ hk)), comp_zero, comp_zero]
    rw [hg] at hlhs
    exact hZ0 ((IsZero.iff_id_eq_zero Z0).mpr (hlhs.symm.trans hrhs))
private lemma isZero_of_forall_shift_hom_rat {Y : HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)}
    (hY : ∀ n : ℤ, ∀ f : ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ))⟦n⟧ ⟶ Y,
      f = 0) : IsZero Y := by
  let Q := quotient (ModuleCat.{0} ℚ) (.up ℤ); obtain ⟨K, rfl⟩ := quotient_obj_surjective Y
  obtain ⟨L, hL, ⟨heq⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  let eL : Q.obj K ≅ Q.obj L := isoOfHomotopyEquiv heq
  suffices hL0 : ∀ i : ℤ, IsZero (L.X i) from (Q.map_isZero ((IsZero.iff_id_eq_zero L).mpr
    (HomologicalComplex.hom_ext _ _ fun i ↦ (hL0 i).eq_of_src _ _))).of_iso eL
  intro i; by_contra hLi
  have := not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hLi)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : L.X i)
  let α := HomologicalComplex.mkHomFromSingle (c := .up ℤ) (j := i)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (L.X i) v₀)) fun k _ ↦ by rw [hL i k, comp_zero]
  let eShift : ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ))⟦-i⟧ ≅
      Q.obj ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) i).obj (ModuleCat.of ℚ ℚ)) :=
    ((singleFunctors (ModuleCat.{0} ℚ)).shiftIso (-i) i 0 (by omega)).app (ModuleCat.of ℚ ℚ)
  have hQα : Q.map α = Q.map 0 := by
    have h1 := congrArg (fun u ↦ (eShift.inv ≫ u) ≫ eL.hom)
      (hY (-i) (eShift.hom ≫ Q.map α ≫ eL.inv))
    rw [eShift.inv_hom_id_assoc, assoc, eL.inv_hom_id, comp_id, comp_zero, zero_comp] at h1
    exact h1.trans (Q.map_zero _ _).symm
  obtain ⟨g, hg⟩ := (CochainComplex.nonempty_homotopy_zero_iff_of_single L (q := i - 1)
    (by omega) α).mp ⟨homotopyOfEq _ _ hQα⟩
  rw [hL (i - 1) i, comp_zero, HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc] at hg
  have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hg.symm) (1 : ℚ)
  change (1 : ℚ) • v₀ = 0 at h1; exact hv₀ (one_smul ℚ v₀ ▸ h1)
/-- Positive witness for `IsCompactGenerating.{0}`: `{ℚ[0]}` generates `K(Mod ℚ)`. -/
theorem isCompactGenerating_singleton_single_rat :
    (ObjectProperty.singleton ((singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ))).IsCompactGenerating.{0} :=
  ⟨fun _ hX ↦ by
     rw [ObjectProperty.singleton_iff] at hX; subst hX; exact isCompactObject_single_ring ℚ,
   fun _ hY ↦ isZero_of_forall_shift_hom_rat (hY ((ObjectProperty.singleton_iff _ _).mpr rfl))⟩
/-- Negative witness for `IsCompactGenerating.{0}`: `IsZero` fails to generate `K(Mod ℚ)`. -/
theorem not_isCompactGenerating_isZero_rat : ¬ ObjectProperty.IsCompactGenerating.{0}
    (IsZero : ObjectProperty (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) :=
  fun hG ↦ not_subsingleton ℚ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff 0 (ModuleCat.of ℚ ℚ)).mp <|
      hG.isZero_of_forall_shift_hom_eq_zero fun _ hX n f ↦
        ((shiftFunctor _ n).map_isZero hX).eq_of_src f 0
/-- Positive witness for `IsCompactlyGeneratedCat.{0}` on `K(Mod ℚ)`. -/
theorem isCompactlyGeneratedCat_rat :
    IsCompactlyGeneratedCat.{0} (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)) :=
  ⟨_, isCompactGenerating_singleton_single_rat⟩
section Products
variable {J : Type*} {A : Type*} [Category A] [Preadditive A]
private noncomputable instance instPreservesLimitDiscreteQuotient [HasProductsOfShape J A]
    (X : J → CochainComplex A ℤ) : PreservesLimit (Discrete.functor X) (quotient A (.up ℤ)) := by
  let Q₀ := quotient A (.up ℤ); have hc : IsLimit (Fan.mk (∏ᶜ X) (Pi.π X)) := productIsProduct X
  refine preservesLimit_of_preserves_limit_cone hc
    ((isLimitMapConeFanMkEquiv Q₀ X (Pi.π X)).symm ?_)
  let liftP (s : Fan (Q₀.obj ∘ X)) (j : J) : (quotient_obj_surjective s.pt).choose ⟶ X j :=
    (Functor.Full.map_surjective
      (eqToHom (quotient_obj_surjective s.pt).choose_spec ≫ s.proj j)).choose
  have hliftP (s : Fan (Q₀.obj ∘ X)) (j : J) :
      Q₀.map (liftP s j) = eqToHom (quotient_obj_surjective s.pt).choose_spec ≫ s.proj j :=
    (Functor.Full.map_surjective
      (eqToHom (quotient_obj_surjective s.pt).choose_spec ≫ s.proj j)).choose_spec
  refine Fan.IsLimit.mk _
    (fun s ↦ eqToHom (quotient_obj_surjective s.pt).choose_spec.symm ≫ Q₀.map (Pi.lift (liftP s)))
    (fun s j ↦ by rw [fan_mk_proj, assoc, ← Q₀.map_comp, Pi.lift_comp_π, hliftP,
      ← assoc, eqToHom_trans, eqToHom_refl, id_comp]) fun s m hm ↦ ?_
  let hspt := (quotient_obj_surjective s.pt).choose_spec
  obtain ⟨m₀, hm₀⟩ := Q₀.map_surjective (eqToHom hspt ≫ m)
  rw [← cancel_epi (eqToHom hspt), ← hm₀, ← assoc, eqToHom_trans, eqToHom_refl, id_comp]
  let f₀ := m₀ - Pi.lift (liftP s)
  choose H _ using fun j : J ↦ (⟨homotopyOfEq _ _ (by
    have hmj := hm j; rw [fan_mk_proj] at hmj
    rw [Preadditive.sub_comp, Functor.map_sub, Functor.map_zero, Q₀.map_comp, hm₀, assoc, hmj,
      Pi.lift_comp_π, hliftP, sub_self]), trivial⟩ : ∃ _ : Homotopy (f₀ ≫ Pi.π X j) 0, True)
  let evL (n : ℤ) := isLimitFanMkObjOfIsLimit (HomologicalComplex.eval A (.up ℤ) n) X (Pi.π X) hc
  let h (n : ℤ) := Fan.IsLimit.lift (evL n) fun j ↦ (H j).hom (n + 1) n
  have hfac (n : ℤ) (j : J) : h n ≫ (Pi.π X j).f n = (H j).hom (n + 1) n := by
    simpa [h] using Fan.IsLimit.fac (evL n) (fun k ↦ (H k).hom (n + 1) n) j
  have htot : Homotopy f₀ 0 := Homotopy.mkCochainComplexInt f₀ h fun n ↦
    Fan.IsLimit.hom_ext (evL (n + 1)) _ _ fun j ↦ by
      have hc_j := (H j).comm (n + 1)
      rw [dNext_eq _ (ComplexShape.up_mk (n + 1) (n + 1 + 1) rfl),
        prevD_eq _ (ComplexShape.up_mk n (n + 1) rfl), HomologicalComplex.zero_f, add_zero,
        HomologicalComplex.comp_f] at hc_j; dsimp [fan_mk_proj]
      rwa [Preadditive.add_comp, assoc, assoc, ← (Pi.π X j).comm n (n + 1), ← assoc (h n),
        hfac n j, hfac (n + 1) j]
  rw [← sub_eq_zero, ← Functor.map_sub, eq_of_homotopy _ _ htot, Functor.map_zero]
private instance instHasProductsOfShape [HasProductsOfShape J A] :
    HasProductsOfShape J (HomotopyCategory A (.up ℤ)) :=
  ⟨fun F ↦ by
    choose X hX using fun j : J ↦ quotient_obj_surjective (F.obj ⟨j⟩)
    have : HasLimitsOfShape (Discrete J) (CochainComplex A ℤ) := inferInstance
    exact hasLimit_of_iso (Discrete.natIso fun ⟨j⟩ ↦ eqToIso (hX j).symm :
      F ≅ Discrete.functor X ⋙ quotient A (.up ℤ)).symm⟩
end Products
private instance instHasCoproductsOfShapeRatOp (I : Type 0) :
    HasCoproductsOfShape I ((HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))ᵒᵖ) :=
  hasCoproductsOfShape_opposite I
private lemma isZero_of_isCompactObject_rat_op
    {M : (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))ᵒᵖ} (hM0 : IsCompactObject.{0} M) :
    IsZero M := by
  have hM := (isCompactObject_iff_exists_finset_sum M).mp hM0
  let Q₀ := quotient (ModuleCat.{0} ℚ) (.up ℤ); obtain ⟨K, hK⟩ := quotient_obj_surjective (unop M)
  obtain ⟨L, hL, ⟨heq⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  let eL : unop M ≅ Q₀.obj L := eqToIso hK.symm ≪≫ isoOfHomotopyEquiv heq
  suffices hL0 : ∀ i : ℤ, IsZero (L.X i) from (IsZero.iff_id_eq_zero _).mpr <|
    Quiver.Hom.unop_inj <| (IsZero.iff_id_eq_zero _).mp <| (Q₀.map_isZero
      ((IsZero.iff_id_eq_zero L).mpr (HomologicalComplex.hom_ext _ _ fun i ↦
        (hL0 i).eq_of_src _ _))).of_iso eL
  intro i; by_contra hLi
  have := not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hLi)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : L.X i)
  let S : Submodule ℚ (ℕ → ℚ) :=
    { carrier := { u | { n : ℕ | u n ≠ 0 }.Finite }, zero_mem' := by simp
      add_mem' := fun {u₁ u₂} h₁ h₂ ↦ (h₁.union h₂).subset fun n hn ↦ by
        by_contra hc; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
        exact hn (by simp [hc.1, hc.2])
      smul_mem' := fun c {u} hu ↦ hu.subset fun n hn hc ↦ hn (by simp [hc]) }
  obtain ⟨ψ, hψ1, hψS⟩ := Submodule.exists_le_ker_of_notMem (p := S) (v := fun _ ↦ 1) fun hfin ↦
    Set.infinite_univ (hfin.subset fun _ _ ↦ one_ne_zero)
  let Si := HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) i
  let modFam : ℕ → ModuleCat.{0} ℚ := fun _ ↦ ModuleCat.of ℚ ℚ
  let fam : ℕ → CochainComplex (ModuleCat.{0} ℚ) ℤ := fun n ↦ Si.obj (modFam n)
  let famOp : ℕ → (HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ))ᵒᵖ := fun n ↦ op (Q₀.obj (fam n))
  let eSP : Si.obj (ModuleCat.of ℚ (ℕ → ℚ)) ≅ ∏ᶜ fam :=
    Si.mapIso (ModuleCat.piIsoPi modFam).symm ≪≫ PreservesProduct.iso Si modFam
  let α : Si.obj (ModuleCat.of ℚ (ℕ → ℚ)) ⟶ L := HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (ψ.smulRight v₀)) fun k _ ↦ by rw [hL i k, comp_zero]
  let eQProd : Q₀.obj (∏ᶜ fam) ≅ ∏ᶜ (Q₀.obj ∘ fam) := PreservesProduct.iso Q₀ fam
  let eOp := opProductIsoCoproduct (Q₀.obj ∘ fam)
  let u₀ : ∏ᶜ (Q₀.obj ∘ fam) ⟶ unop M := eQProd.inv ≫ Q₀.map (eSP.inv ≫ α) ≫ eL.inv
  obtain ⟨F, g, hf⟩ := hM ℕ famOp (u₀.op ≫ eOp.hom)
  choose γ hγ using fun n : ℕ ↦ Q₀.map_surjective ((g n).unop ≫ eL.hom)
  have hα_eq : Q₀.map α = Q₀.map (∑ n ∈ F, Si.map (ModuleCat.ofHom (LinearMap.proj n)) ≫ γ n) := by
    have hf' : u₀.op = ∑ n ∈ F, g n ≫ Sigma.ι famOp n ≫ eOp.inv := by
      have h1 := congrArg (· ≫ eOp.inv) hf
      rw [assoc, eOp.hom_inv_id, comp_id, Preadditive.sum_comp] at h1; simpa only [assoc] using h1
    have hunop : u₀ = ∑ n ∈ F, (Sigma.ι famOp n ≫ eOp.inv).unop ≫ (g n).unop := by
      simpa [unop_sum] using congrArg Quiver.Hom.unop hf'
    have hι (n : ℕ) : (Sigma.ι famOp n ≫ eOp.inv).unop = Pi.π (Q₀.obj ∘ fam) n :=
      Quiver.Hom.op_inj <| (Quiver.Hom.op_unop _).trans <| (Iso.cancel_iso_hom_right _ _ eOp).mp <|
        by simpa using (π_comp_opProductIsoCoproduct_hom (Q₀.obj ∘ fam) n).symm
    have h2 : Q₀.map α = (Q₀.map eSP.hom ≫ eQProd.hom ≫
        ∑ n ∈ F, (Sigma.ι famOp n ≫ eOp.inv).unop ≫ (g n).unop) ≫ eL.hom := by
      rw [← hunop]; dsimp [u₀]; rw [eQProd.hom_inv_id_assoc, ← assoc (Q₀.map eSP.hom),
        ← Q₀.map_comp, eSP.hom_inv_id_assoc, assoc, eL.inv_hom_id, comp_id]
    rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.sum_comp] at h2
    rw [Functor.map_sum]; refine h2.trans <| Finset.sum_congr rfl fun n _ ↦ ?_
    have heSP_π : eSP.hom ≫ Pi.π fam n = Si.map (ModuleCat.ofHom (LinearMap.proj n)) := by
      dsimp [eSP]; rw [assoc, piComparison_comp_π Si modFam n, ← Si.map_comp,
        ModuleCat.piIsoPi_inv_kernel_ι]
    have hπQ : eQProd.hom ≫ Pi.π (Q₀.obj ∘ fam) n = Q₀.map (Pi.π fam n) :=
      piComparison_comp_π Q₀ fam n
    rw [hι n, assoc, assoc, assoc, ← hγ n, Q₀.map_comp, ← assoc eQProd.hom, hπQ,
      ← assoc (Q₀.map eSP.hom), ← Q₀.map_comp, heSP_π]
  obtain ⟨k, hk⟩ := (CochainComplex.nonempty_homotopy_zero_iff_of_single L (q := i - 1)
    (by omega) (α - ∑ n ∈ F, Si.map (ModuleCat.ofHom (LinearMap.proj n)) ≫ γ n)).mp
      ⟨homotopyOfEq _ _ (by rw [Functor.map_sub, Functor.map_zero, hα_eq, sub_self])⟩
  rw [hL (i - 1) i, comp_zero, HomologicalComplex.sub_f_apply, Preadditive.comp_sub] at hk
  let eSelfI := HomologicalComplex.singleObjXSelf (.up ℤ) i (ModuleCat.of ℚ (ℕ → ℚ))
  have hk' : ModuleCat.ofHom (ψ.smulRight v₀) =
      eSelfI.inv ≫ (∑ n ∈ F, Si.map (ModuleCat.ofHom (LinearMap.proj n)) ≫ γ n).f i := by
    simpa [α, eSelfI, HomologicalComplex.mkHomFromSingle_f] using sub_eq_zero.mp hk.symm
  let indNotF : ℕ → ℚ := fun n ↦ if n ∈ F then 0 else 1
  have happ := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hk') indNotF
  have hrhs : (eSelfI.inv ≫
      (∑ n ∈ F, Si.map (ModuleCat.ofHom (LinearMap.proj n)) ≫ γ n).f i).hom indNotF = 0 := by
    let evi := HomologicalComplex.eval (ModuleCat.{0} ℚ) (.up ℤ) i
    change (eSelfI.inv ≫ evi.map (∑ n ∈ F, Si.map (ModuleCat.ofHom (LinearMap.proj n)) ≫ γ n)).hom
      indNotF = 0
    rw [Functor.map_sum, Preadditive.comp_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    let eSelfQ := HomologicalComplex.singleObjXSelf (.up ℤ) i (modFam n)
    have hproj : eSelfI.inv ≫ (Si.map (ModuleCat.ofHom (LinearMap.proj n))).f i =
        ModuleCat.ofHom (LinearMap.proj n) ≫ eSelfQ.inv := by
      rw [← cancel_mono eSelfQ.hom, assoc, assoc, eSelfQ.inv_hom_id, comp_id,
        HomologicalComplex.single_map_f_self, assoc]
      simp [eSelfI, eSelfQ]
    change (eSelfI.inv ≫ ((Si.map (ModuleCat.ofHom (LinearMap.proj n))).f i ≫
      (γ n).f i)).hom indNotF = 0
    rw [← assoc, hproj, assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show (ModuleCat.ofHom (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) n)).hom indNotF = 0 by
      simp [indNotF, hn], map_zero]
  rw [hrhs] at happ; change ψ indNotF • v₀ = 0 at happ
  have hψ_ind : ψ indNotF ≠ 0 := by
    let indF : ℕ → ℚ := fun n ↦ if n ∈ F then 1 else 0
    have hF_mem : indF ∈ S := F.finite_toSet.subset fun n hn ↦ by
      by_contra hnF; simp only [Finset.mem_coe] at hnF; exact hn (by simp [indF, hnF])
    have hsum1 : indF + indNotF = (fun _ : ℕ ↦ (1 : ℚ)) := by
      ext n; by_cases hn : n ∈ F <;> simp [indF, indNotF, hn]
    exact fun h0 ↦ hψ1 (by rw [← hsum1, map_add, hψS hF_mem, h0, add_zero])
  exact hv₀ ((smul_eq_zero.mp happ).resolve_left hψ_ind)
/-- Negative witness for `IsCompactlyGeneratedCat.{0}` on `(K(Mod ℚ))ᵒᵖ`. -/
theorem not_isCompactlyGeneratedCat_rat_op :
    ¬ IsCompactlyGeneratedCat.{0}
      ((HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))ᵒᵖ) := by
  rw [isCompactlyGeneratedCat_iff_forall_rightOrthogonal_isZero]; intro hall
  exact not_subsingleton ℚ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff 0 (ModuleCat.of ℚ ℚ)).mp <|
      (IsZero.iff_id_eq_zero _).mpr <| Quiver.Hom.op_inj <| (IsZero.iff_id_eq_zero _).mp <|
        hall _ fun _ f hX ↦ (isZero_of_isCompactObject_rat_op hX).eq_of_src f 0
end NonVacuityWitnesses
end HomotopyCategory
