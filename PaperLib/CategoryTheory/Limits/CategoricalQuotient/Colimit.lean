module

public import PaperLib.CategoryTheory.Limits.CategoricalQuotient.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimit Characterizations, Preservation, and Orbit Quotients

This module characterizes universal categorical quotients
(`PaperLib.CategoryTheory.IsCategoricalQuotient`) as colimits in the ambient category, establishes
preservation of categorical quotients and their descended morphisms under colimit-preserving
functors and left adjoints, connects monoid actions via `CategoryTheory.SingleObj` and `Action` to
colimits and trivial-action morphisms, and proves that the canonical projection onto the orbit
quotient of a group action on a type is a categorical quotient in the category of types.

## Main definitions

- `PaperLib.CategoryTheory.IsCategoricalQuotient.isColimitCofork`: colimit coequalizer cofork
  associated to a single-endomorphism categorical quotient.
- `PaperLib.CategoryTheory.endomorphismParallelFamily`,
  `PaperLib.CategoryTheory.endomorphismCotrident`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.isColimitEndomorphismCotrident`,
  `PaperLib.CategoryTheory.endomorphismParallelFamilyCompIso`: identity-augmented parallel family
  and wide-coequalizer cotrident realization of arbitrary-family categorical quotients.
- `PaperLib.CategoryTheory.actionHomTrivialEquiv`, `PaperLib.CategoryTheory.singleObjCocone`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.isColimitSingleObjCocone`: equivalence with
  equivariant morphisms into trivial actions and colimit cocone over `CategoryTheory.SingleObj`.
- `PaperLib.CategoryTheory.mulActionTypeAct`, `PaperLib.CategoryTheory.orbitQuotientTypeHom`,
  `PaperLib.CategoryTheory.intSignOrbitQuotientIsoNat`: endomorphism family and canonical orbit
  projection for group actions in the category of types, and the comparison isomorphism
  $\mathbb{Z}/\mathbb{Z}^\times \cong \mathbb{N}$.

## Main results

- `PaperLib.CategoryTheory.IsCategoricalQuotient.of_isColimit_cofork`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_punit_iff_nonempty_isColimit_cofork`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_punit_of_retract`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_punit_map_of_retract`: characterization of
  single-endomorphism categorical quotients as colimit coequalizer coforks and absoluteness of
  split-idempotent categorical quotients.
- `PaperLib.CategoryTheory.isGInvariantHom_iff_forall_endomorphismParallelFamily`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.of_isColimit_endomorphismCotrident`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_iff_nonempty_isColimit_endomorphismCotrident`:
  characterization of arbitrary-family categorical quotients (including empty index types) as
  colimit wide-coequalizer cotridents.
- `PaperLib.CategoryTheory.IsCategoricalQuotient.map_of_preservesColimit`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.map_desc_of_preservesColimit`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.map_of_adjunction`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.map_desc_of_adjunction`: preservation of
  categorical quotients and universal descent under colimit-preserving functors and left adjoints.
- `PaperLib.CategoryTheory.isGInvariantHom_singleObj_iff`,
  `PaperLib.CategoryTheory.isGInvariantHom_action_iff`,
  `PaperLib.CategoryTheory.IsCategoricalQuotient.of_isColimit_singleObjCocone`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_singleObj_iff_nonempty_isColimit`: colimit
  characterization of categorical quotients for monoid actions over `CategoryTheory.SingleObj`.
- `PaperLib.CategoryTheory.isGInvariantHom_orbitQuotientTypeHom`,
  `PaperLib.CategoryTheory.isCategoricalQuotient_orbitQuotientTypeHom`,
  `PaperLib.CategoryTheory.not_isCategoricalQuotient_id_mulActionTypeAct_intUnits`: categorical
  quotient property of set-theoretic group orbit quotients and `[Nontrivial]` witnesses on
  $\mathbb{Z}$ under $\mathbb{Z}^\times$.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
- David Mumford, John Fogarty, and Frances Kirwan, *Geometric Invariant Theory*, 3rd ed.,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 34, Springer-Verlag, Berlin, 1994,
  doi:10.1007/978-3-642-57916-5.
-/

public section

universe v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

section Cofork

variable {C : Type u} [Category.{v} C] {X Y Z : C}

/-- A morphism $f : X \to Z$ is invariant under the singleton `PUnit` action of an endomorphism
$e : X \to X$ if and only if $e \gg f = f$. -/
lemma isGInvariantHom_punit_iff (e : X ⟶ X) (f : X ⟶ Z) :
    IsGInvariantHom (Function.const PUnit e) f ↔ e ≫ f = f := by
  rw [isGInvariantHom_iff]
  exact ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩

/-- The colimit coequalizer cofork of $e$ and $\mathbb{1}_X$ associated to a single-endomorphism
categorical quotient $\pi : X \to Y$. -/
noncomputable def IsCategoricalQuotient.isColimitCofork {e : X ⟶ X} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient (Function.const PUnit e) π) :
    Limits.IsColimit (Limits.Cofork.ofπ π
      (((isGInvariantHom_punit_iff e π).mp hπ.isGInvariantHom).trans
        (Category.id_comp π).symm)) :=
  Limits.Cofork.IsColimit.mk _
    (fun s ↦ hπ.desc ((isGInvariantHom_punit_iff e s.π).mpr
      (s.condition.trans (Category.id_comp s.π))))
    (fun _ ↦ hπ.fac _)
    (fun s _ hm ↦ hπ.desc_eq_of_fac
      ((isGInvariantHom_punit_iff e s.π).mpr (s.condition.trans (Category.id_comp s.π))) hm)

/-- A colimit coequalizer cofork of $e : X \to X$ and $\mathbb{1}_X$ exhibits its projection
$\pi : X \to Y$ as a categorical quotient of $X$ by $e$. -/
theorem IsCategoricalQuotient.of_isColimit_cofork {e : X ⟶ X} {π : X ⟶ Y}
    {hcond : e ≫ π = 𝟙 X ≫ π} (hc : Limits.IsColimit (Limits.Cofork.ofπ π hcond)) :
    IsCategoricalQuotient (Function.const PUnit e) π := by
  rw [isCategoricalQuotient_iff]
  refine ⟨(isGInvariantHom_punit_iff e π).mpr (hcond.trans (Category.id_comp π)), fun W f hf ↦ ?_⟩
  let s := Limits.Cofork.ofπ f
    (((isGInvariantHom_punit_iff e f).mp hf).trans (Category.id_comp f).symm)
  refine ⟨hc.desc s, hc.fac s Limits.WalkingParallelPair.one, fun g hg ↦ ?_⟩
  exact Limits.Cofork.IsColimit.hom_ext hc
    (hg.trans (hc.fac s Limits.WalkingParallelPair.one).symm)

/-- For a single endomorphism $e : X \to X$ acting via `PUnit` and a morphism $\pi : X \to Y$ with
$e \gg \pi = \pi$, $\pi$ is a categorical quotient of $X$ by $e$ if and only if the coequalizer
cofork `Limits.Cofork.ofπ π` of $e$ and $\mathbb{1}_X$ is a colimit cofork in $\mathcal{C}$. -/
theorem isCategoricalQuotient_punit_iff_nonempty_isColimit_cofork
    (e : X ⟶ X) (π : X ⟶ Y) (hinv : e ≫ π = π) :
    IsCategoricalQuotient (Function.const PUnit e) π ↔
      Nonempty (Limits.IsColimit
        (Limits.Cofork.ofπ π (hinv.trans (Category.id_comp π).symm))) :=
  ⟨fun hπ ↦ ⟨hπ.isColimitCofork⟩, fun ⟨hc⟩ ↦ IsCategoricalQuotient.of_isColimit_cofork hc⟩

/-- If an idempotent endomorphism $e : X \to X$ splits via a retraction $r : X \to Y$ and a section
$s : Y \to X$ satisfying $s \gg r = \mathbb{1}_Y$ and $r \gg s = e$, then $r$ is a categorical
quotient of $X$ by $e$. -/
theorem isCategoricalQuotient_punit_of_retract {e : X ⟶ X} {r : X ⟶ Y} {s : Y ⟶ X}
    (hs : s ≫ r = 𝟙 Y) (hr : r ≫ s = e) :
    IsCategoricalQuotient (Function.const PUnit e) r := by
  rw [isCategoricalQuotient_iff]
  have hinv : e ≫ r = r := by
    rw [← hr, Category.assoc, hs, Category.comp_id]
  refine ⟨(isGInvariantHom_punit_iff e r).mpr hinv, fun W f hf ↦ ?_⟩
  have hf' : e ≫ f = f := (isGInvariantHom_punit_iff e f).mp hf
  refine ⟨s ≫ f, ?_, fun h hh ↦ ?_⟩
  · exact (Category.assoc r s f).symm.trans (by rw [hr, hf'])
  · calc
      h = 𝟙 Y ≫ h := (Category.id_comp h).symm
      _ = (s ≫ r) ≫ h := by rw [hs]
      _ = s ≫ (r ≫ h) := Category.assoc s r h
      _ = s ≫ f := by rw [hh]

/-- Split idempotent categorical quotients are absolute: if $r : X \to Y$ and $s : Y \to X$ split
$e : X \to X$, then any functor $F : \mathcal{C} \to \mathcal{D}$ sends $r$ to a categorical
quotient of $F(X)$ by $F(e)$. -/
theorem isCategoricalQuotient_punit_map_of_retract {D : Type*} [Category* D]
    {e : X ⟶ X} {r : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ r = 𝟙 Y) (hr : r ≫ s = e) (F : C ⥤ D) :
    IsCategoricalQuotient (Function.const PUnit (F.map e)) (F.map r) :=
  isCategoricalQuotient_punit_of_retract
    (s := F.map s)
    (by rw [← F.map_comp, hs, F.map_id])
    (by rw [← F.map_comp, hr])

end Cofork

section Cotrident

variable {C : Type u} [Category.{v} C] {G : Type*} {X Y Z : C}

/-- The identity-augmented parallel family $\tilde{\alpha} : \mathrm{Option}\,G \to (X \to X)$
sending `none` to $\mathbb{1}_X$ and `some g` to $\mathrm{act}(g)$. -/
def endomorphismParallelFamily (act : G → (X ⟶ X)) : Option G → (X ⟶ X) :=
  fun i ↦ Option.casesOn i (𝟙 X) act

/-- Definitional equality for `PaperLib.CategoryTheory.endomorphismParallelFamily`. -/
lemma endomorphismParallelFamily_def (act : G → (X ⟶ X)) :
    endomorphismParallelFamily act = fun i ↦ Option.casesOn i (𝟙 X) act := by
  rfl

/-- Evaluating `endomorphismParallelFamily` at `none` gives the identity morphism $\mathbb{1}_X$. -/
@[simp, grind =]
lemma endomorphismParallelFamily_none (act : G → (X ⟶ X)) :
    endomorphismParallelFamily act none = 𝟙 X := by
  rfl

/-- Evaluating `endomorphismParallelFamily` at `some g` recovers `act g`. -/
@[simp, grind =]
lemma endomorphismParallelFamily_some (act : G → (X ⟶ X)) (g : G) :
    endomorphismParallelFamily act (some g) = act g := by
  rfl

/-- A morphism $f : X \to Z$ is $G$-invariant with respect to `act` if and only if $f$ pairwise
coequalizes the identity-augmented parallel family `endomorphismParallelFamily act` over
`Option G` (for every index type $G$, including empty $G$). -/
theorem isGInvariantHom_iff_forall_endomorphismParallelFamily (act : G → (X ⟶ X)) (f : X ⟶ Z) :
    IsGInvariantHom act f ↔
      ∀ i j : Option G,
        endomorphismParallelFamily act i ≫ f = endomorphismParallelFamily act j ≫ f := by
  rw [isGInvariantHom_iff]
  constructor
  · intro hf i j
    have h : ∀ k : Option G, endomorphismParallelFamily act k ≫ f = f := by
      rintro (_ | g)
      · rw [endomorphismParallelFamily_none, Category.id_comp]
      · rw [endomorphismParallelFamily_some, hf g]
    rw [h i, h j]
  · intro h g
    have hg := h (some g) none
    rwa [endomorphismParallelFamily_some, endomorphismParallelFamily_none, Category.id_comp] at hg

/-- The wide-coequalizer cotrident over `endomorphismParallelFamily act` associated to a
$G$-invariant morphism $\pi : X \to Y$. -/
@[expose] noncomputable def endomorphismCotrident {act : G → (X ⟶ X)} (π : X ⟶ Y)
    (hπ : IsGInvariantHom act π) : Limits.Cotrident (endomorphismParallelFamily act) :=
  Limits.Cotrident.ofπ π
    ((isGInvariantHom_iff_forall_endomorphismParallelFamily act π).mp hπ)

/-- Definitional equality for `PaperLib.CategoryTheory.endomorphismCotrident`. -/
lemma endomorphismCotrident_def {act : G → (X ⟶ X)} (π : X ⟶ Y) (hπ : IsGInvariantHom act π) :
    endomorphismCotrident π hπ =
      Limits.Cotrident.ofπ π
        ((isGInvariantHom_iff_forall_endomorphismParallelFamily act π).mp hπ) := by
  rfl

/-- The cocone vertex of `endomorphismCotrident π hπ` is $Y$. -/
@[simp, grind =]
lemma endomorphismCotrident_pt {act : G → (X ⟶ X)} (π : X ⟶ Y) (hπ : IsGInvariantHom act π) :
    (endomorphismCotrident π hπ).pt = Y := by
  rfl

/-- The `.one` leg of `endomorphismCotrident π hπ` is $\pi$. -/
@[simp, grind =]
lemma endomorphismCotrident_ι_app_one {act : G → (X ⟶ X)} (π : X ⟶ Y)
    (hπ : IsGInvariantHom act π) :
    (endomorphismCotrident π hπ).ι.app Limits.WalkingParallelFamily.one = π := by
  rfl

/-- The `.zero` leg of `endomorphismCotrident π hπ` also equals $\pi$. -/
@[simp, grind =]
lemma endomorphismCotrident_ι_app_zero {act : G → (X ⟶ X)} (π : X ⟶ Y)
    (hπ : IsGInvariantHom act π) :
    (endomorphismCotrident π hπ).ι.app Limits.WalkingParallelFamily.zero = π :=
  (Limits.Cotrident.app_one (endomorphismCotrident π hπ) none).symm.trans (Category.id_comp π)

/-- Projection morphism of `endomorphismCotrident π hπ` (note `Limits.Cotrident.π` is an `abbrev`
for `.ι.app .one`, whose `@[simp]` normal form is `endomorphismCotrident_ι_app_one`). -/
lemma endomorphismCotrident_π {act : G → (X ⟶ X)} (π : X ⟶ Y) (hπ : IsGInvariantHom act π) :
    (endomorphismCotrident π hπ).π = π := by
  rfl

/-- The wide-coequalizer cotrident `endomorphismCotrident π hπ.isGInvariantHom` of a categorical
quotient $\pi : X \to Y$ is a colimit cocone in $\mathcal{C}$. -/
noncomputable def IsCategoricalQuotient.isColimitEndomorphismCotrident
    {act : G → (X ⟶ X)} {π : X ⟶ Y} (hπ : IsCategoricalQuotient act π) :
    Limits.IsColimit (endomorphismCotrident π hπ.isGInvariantHom) :=
  Limits.Cotrident.IsColimit.mk (endomorphismCotrident π hπ.isGInvariantHom)
    (fun s ↦ hπ.desc ((isGInvariantHom_iff_forall_endomorphismParallelFamily act s.π).mpr
      (fun i j ↦ Limits.Cotrident.condition i j s)))
    (fun _ ↦ hπ.fac _)
    (fun _ _ hm ↦ hπ.desc_eq_of_fac _ (hm Limits.WalkingParallelFamily.one))

/-- If the wide-coequalizer cotrident `endomorphismCotrident π hinv` is a colimit cocone in
$\mathcal{C}$, then $\pi : X \to Y$ is a categorical quotient of $X$ by `act`. -/
theorem IsCategoricalQuotient.of_isColimit_endomorphismCotrident {act : G → (X ⟶ X)} {π : X ⟶ Y}
    {hinv : IsGInvariantHom act π} (hc : Limits.IsColimit (endomorphismCotrident π hinv)) :
    IsCategoricalQuotient act π := by
  rw [isCategoricalQuotient_iff]
  refine ⟨hinv, fun W f hf ↦ ?_⟩
  let s := endomorphismCotrident f hf
  refine ⟨hc.desc s, hc.fac s Limits.WalkingParallelFamily.one, fun g hg ↦ ?_⟩
  exact Limits.Cotrident.IsColimit.hom_ext hc
    (hg.trans (hc.fac s Limits.WalkingParallelFamily.one).symm)

/-- A $G$-invariant morphism $\pi : X \to Y$ is a categorical quotient of $X$ by `act` if and only
if its wide-coequalizer cotrident `endomorphismCotrident π hinv` is a colimit cocone in
$\mathcal{C}$. This holds for every index type $G$, including empty $G$. -/
theorem isCategoricalQuotient_iff_nonempty_isColimit_endomorphismCotrident
    {act : G → (X ⟶ X)} (π : X ⟶ Y) (hinv : IsGInvariantHom act π) :
    IsCategoricalQuotient act π ↔
      Nonempty (Limits.IsColimit (endomorphismCotrident π hinv)) :=
  ⟨fun hπ ↦ ⟨hπ.isColimitEndomorphismCotrident⟩,
    fun ⟨hc⟩ ↦ IsCategoricalQuotient.of_isColimit_endomorphismCotrident hc⟩

/-- Natural isomorphism identifying `parallelFamily (endomorphismParallelFamily act) ⋙ F` with
`parallelFamily (endomorphismParallelFamily (fun g ↦ F.map (act g)))` for any functor
$F : \mathcal{C} \to \mathcal{D}$. -/
def endomorphismParallelFamilyCompIso {D : Type*} [Category* D]
    (act : G → (X ⟶ X)) (F : C ⥤ D) :
    Limits.parallelFamily (endomorphismParallelFamily act) ⋙ F ≅
      Limits.parallelFamily (endomorphismParallelFamily (fun g ↦ F.map (act g))) :=
  NatIso.ofComponents
    (fun x ↦ Limits.WalkingParallelFamily.casesOn x (Iso.refl (F.obj X)) (Iso.refl (F.obj X)))
    (by
      intro X₁ _ f
      rcases f with (_ | (_ | g))
      · cases X₁ <;>
          simp only [Functor.comp_obj, Limits.parallelFamily_obj_zero,
            Limits.parallelFamily_obj_one, Limits.WalkingParallelFamily.hom_id, Functor.comp_map,
            _root_.CategoryTheory.Functor.map_id, Iso.refl_hom, Category.comp_id]
      · simp only [Functor.comp_obj, Limits.parallelFamily_obj_zero,
          Limits.parallelFamily_obj_one, Functor.comp_map, Limits.parallelFamily_map_left,
          endomorphismParallelFamily_none, _root_.CategoryTheory.Functor.map_id, Iso.refl_hom,
          Category.comp_id]
      · simp only [Functor.comp_obj, Limits.parallelFamily_obj_zero,
          Limits.parallelFamily_obj_one, Functor.comp_map, Limits.parallelFamily_map_left,
          endomorphismParallelFamily_some, Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- Component evaluation for `(endomorphismParallelFamilyCompIso act F).hom`. -/
@[simp]
lemma endomorphismParallelFamilyCompIso_hom_app {D : Type*} [Category* D]
    (act : G → (X ⟶ X)) (F : C ⥤ D) (x : Limits.WalkingParallelFamily (Option G)) :
    (endomorphismParallelFamilyCompIso act F).hom.app x =
      Limits.WalkingParallelFamily.casesOn x (𝟙 (F.obj X)) (𝟙 (F.obj X)) := by
  cases x <;> rfl

/-- Component evaluation for `(endomorphismParallelFamilyCompIso act F).inv`. -/
@[simp]
lemma endomorphismParallelFamilyCompIso_inv_app {D : Type*} [Category* D]
    (act : G → (X ⟶ X)) (F : C ⥤ D) (x : Limits.WalkingParallelFamily (Option G)) :
    (endomorphismParallelFamilyCompIso act F).inv.app x =
      Limits.WalkingParallelFamily.casesOn x (𝟙 (F.obj X)) (𝟙 (F.obj X)) := by
  cases x <;> rfl

/-- Any functor $F : \mathcal{C} \to \mathcal{D}$ that preserves the colimit of the augmented
parallel family `endomorphismParallelFamily act` sends a categorical quotient $\pi : X \to Y$ to a
categorical quotient $F(\pi) : F(X) \to F(Y)$ for the induced action $g \mapsto F(\mathrm{act}(g))$.
-/
theorem IsCategoricalQuotient.map_of_preservesColimit {D : Type*} [Category* D]
    {act : G → (X ⟶ X)} {π : X ⟶ Y} (hπ : IsCategoricalQuotient act π) (F : C ⥤ D)
    [Limits.PreservesColimit (Limits.parallelFamily (endomorphismParallelFamily act)) F] :
    IsCategoricalQuotient (fun g ↦ F.map (act g)) (F.map π) := by
  have hcF : Limits.IsColimit (F.mapCocone (endomorphismCotrident π hπ.isGInvariantHom)) :=
    Limits.isColimitOfPreserves F hπ.isColimitEndomorphismCotrident
  have hcPre :=
    (Limits.IsColimit.precomposeInvEquiv (endomorphismParallelFamilyCompIso act F)
      (F.mapCocone (endomorphismCotrident π hπ.isGInvariantHom))).symm hcF
  have hcCot : Limits.IsColimit (endomorphismCotrident (F.map π) (hπ.isGInvariantHom.map F)) :=
    Limits.IsColimit.ofIsoColimit hcPre
      (Limits.Cocone.ext (Iso.refl (F.obj Y)) (by
        rintro (_ | _)
        · simp only [Limits.parallelFamily_obj_zero, Limits.Cocone.precompose_obj_pt,
            Functor.mapCocone_pt, Limits.Cocone.precompose_obj_ι, NatTrans.comp_app,
            Functor.comp_obj, Functor.const_obj_obj, endomorphismParallelFamilyCompIso_inv_app,
            Functor.mapCocone_ι_app, endomorphismCotrident_ι_app_zero, Category.id_comp,
            Iso.refl_hom]
          exact Category.comp_id (F.map π)
        · simp only [Limits.parallelFamily_obj_one, Limits.Cocone.precompose_obj_pt,
            Functor.mapCocone_pt, Limits.Cocone.precompose_obj_ι, NatTrans.comp_app,
            Functor.comp_obj, Functor.const_obj_obj, endomorphismParallelFamilyCompIso_inv_app,
            Functor.mapCocone_ι_app, endomorphismCotrident_ι_app_one, Category.id_comp,
            Iso.refl_hom]
          exact Category.comp_id (F.map π)))
  exact IsCategoricalQuotient.of_isColimit_endomorphismCotrident hcCot

/-- Compatibility of `IsCategoricalQuotient.desc` with a functor $F : \mathcal{C} \to \mathcal{D}$
preserving the colimit of `endomorphismParallelFamily act`:
$F(\mathrm{desc}_\pi(f)) = \mathrm{desc}_{F(\pi)}(F(f))$. -/
theorem IsCategoricalQuotient.map_desc_of_preservesColimit {D : Type*} [Category* D]
    {act : G → (X ⟶ X)} {π : X ⟶ Y} (hπ : IsCategoricalQuotient act π) (F : C ⥤ D)
    [Limits.PreservesColimit (Limits.parallelFamily (endomorphismParallelFamily act)) F]
    {f : X ⟶ Z} (hf : IsGInvariantHom act f) :
    F.map (hπ.desc hf) = (hπ.map_of_preservesColimit F).desc (hf.map F) :=
  (hπ.map_of_preservesColimit F).desc_eq_of_fac (hf.map F) (by rw [← F.map_comp, hπ.fac])

/-- Every left adjoint functor $F : \mathcal{C} \to \mathcal{D}$ preserves categorical quotients. -/
theorem IsCategoricalQuotient.map_of_adjunction {D : Type*} [Category* D]
    {F : C ⥤ D} {R : D ⥤ C} {act : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient act π) (adj : F ⊣ R) :
    IsCategoricalQuotient (fun g ↦ F.map (act g)) (F.map π) := by
  have := adj.leftAdjoint_preservesColimits
  exact hπ.map_of_preservesColimit F

/-- Every left adjoint functor $F : \mathcal{C} \to \mathcal{D}$ commutes with universal descent
across categorical quotients. -/
theorem IsCategoricalQuotient.map_desc_of_adjunction {D : Type*} [Category* D]
    {F : C ⥤ D} {R : D ⥤ C} {act : G → (X ⟶ X)} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient act π) (adj : F ⊣ R) {f : X ⟶ Z} (hf : IsGInvariantHom act f) :
    F.map (hπ.desc hf) = (hπ.map_of_adjunction adj).desc (hf.map F) :=
  (hπ.map_of_adjunction adj).desc_eq_of_fac (hf.map F) (by rw [← F.map_comp, hπ.fac])

end Cotrident

section MonoidAction

variable {C : Type u} [Category.{v} C] {M : Type*} [Monoid M] {X Y Z : C}

/-- For a monoid action $\rho : M \to \mathrm{End}(X)$, $M$-invariance of $f : X \to Z$ is
equivalent to compatibility with the induced functor `SingleObj.functor ρ : SingleObj M ⥤ C`. -/
theorem isGInvariantHom_singleObj_iff (ρ : M →* End X) (f : X ⟶ Z) :
    IsGInvariantHom (fun m : M ↦ (ρ m).asHom) f ↔
      ∀ m : M, (SingleObj.functor ρ).map (X := SingleObj.star M) (Y := SingleObj.star M) m ≫ f =
        f := by
  rw [isGInvariantHom_iff]
  rfl

/-- For a bundled action $A \in \mathrm{Action}\,\mathcal{C}\,M$, a morphism $f : A.V \to Z$ in
$\mathcal{C}$ is $M$-invariant if and only if it intertwines $A.\rho$ with the trivial $M$-action
`Action.trivial M Z`. -/
theorem isGInvariantHom_action_iff (A : Action C M) (f : A.V ⟶ Z) :
    IsGInvariantHom (fun m : M ↦ (A.ρ m).asHom) f ↔
      ∀ m : M, (A.ρ m).asHom ≫ f = f ≫ ((Action.trivial M Z).ρ m).asHom := by
  rw [isGInvariantHom_iff]
  refine forall_congr' fun m ↦ ?_
  have htriv : f ≫ ((Action.trivial M Z).ρ m).asHom = f := Category.comp_id f
  rw [htriv]

/-- Equivalence between `Action` morphisms $A \to \mathrm{Action.trivial}\,M\,Z$ and $M$-invariant
morphisms $A.V \to Z$ in $\mathcal{C}$. -/
def actionHomTrivialEquiv (A : Action C M) (Z : C) :
    (A ⟶ Action.trivial M Z) ≃
      { f : A.V ⟶ Z // IsGInvariantHom (fun m : M ↦ (A.ρ m).asHom) f } where
  toFun φ := ⟨φ.hom, (isGInvariantHom_action_iff A φ.hom).mpr φ.comm⟩
  invFun f := ⟨f.1, (isGInvariantHom_action_iff A f.1).mp f.2⟩
  left_inv _ := Action.hom_ext _ _ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluating `actionHomTrivialEquiv` extracts the underlying morphism in $\mathcal{C}$. -/
@[simp, grind =]
lemma actionHomTrivialEquiv_apply (A : Action C M) (Z : C) (φ : A ⟶ Action.trivial M Z) :
    (actionHomTrivialEquiv A Z φ : A.V ⟶ Z) = φ.hom := by
  rfl

/-- Evaluating the inverse of `actionHomTrivialEquiv` lifts an $M$-invariant morphism to `Action`.
-/
@[simp, grind =]
lemma actionHomTrivialEquiv_symm_apply_hom (A : Action C M) (Z : C)
    (f : { f : A.V ⟶ Z // IsGInvariantHom (fun m : M ↦ (A.ρ m).asHom) f }) :
    ((actionHomTrivialEquiv A Z).symm f).hom = f.1 := by
  rfl

/-- The cocone over `SingleObj.functor ρ : SingleObj M ⥤ C` determined by an $M$-invariant morphism
$f : X \to Z$. -/
@[expose] def singleObjCocone (ρ : M →* End X) (f : X ⟶ Z)
    (hf : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) f) :
    Limits.Cocone (SingleObj.functor ρ) where
  pt := Z
  ι :=
    { app := fun _ ↦ f
      naturality := fun _ _ m ↦
        ((isGInvariantHom_iff (fun m : M ↦ (ρ m).asHom) f).mp hf m).trans
          (Category.comp_id f).symm }

/-- Definitional equality for `PaperLib.CategoryTheory.singleObjCocone`. -/
lemma singleObjCocone_def (ρ : M →* End X) (f : X ⟶ Z)
    (hf : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) f) :
    singleObjCocone ρ f hf =
      { pt := Z
        ι :=
          { app := fun _ ↦ f
            naturality := fun _ _ m ↦
              ((isGInvariantHom_iff (fun m : M ↦ (ρ m).asHom) f).mp hf m).trans
                (Category.comp_id f).symm } } := by
  rfl

/-- The vertex of `singleObjCocone ρ f hf` is $Z$. -/
@[simp, grind =]
lemma singleObjCocone_pt (ρ : M →* End X) (f : X ⟶ Z)
    (hf : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) f) :
    (singleObjCocone ρ f hf).pt = Z := by
  rfl

/-- Every leg of `singleObjCocone ρ f hf` is $f$. -/
@[simp, grind =]
lemma singleObjCocone_ι_app (ρ : M →* End X) (f : X ⟶ Z)
    (hf : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) f) (x : SingleObj M) :
    (singleObjCocone ρ f hf).ι.app x = f := by
  rfl

/-- The cocone `singleObjCocone ρ π hπ.isGInvariantHom` of a categorical quotient $\pi : X \to Y$
for a monoid action $\rho : M \to \mathrm{End}(X)$ is a colimit cocone over `SingleObj.functor ρ`.
-/
noncomputable def IsCategoricalQuotient.isColimitSingleObjCocone {ρ : M →* End X} {π : X ⟶ Y}
    (hπ : IsCategoricalQuotient (fun m : M ↦ (ρ m).asHom) π) :
    Limits.IsColimit (singleObjCocone ρ π hπ.isGInvariantHom) where
  desc s := hπ.desc ((isGInvariantHom_iff (fun m : M ↦ (ρ m).asHom)
    (s.ι.app (SingleObj.star M))).mpr fun m ↦ s.w m)
  fac s x := by
    cases x
    exact hπ.fac _
  uniq s g hg := hπ.desc_eq_of_fac _ (hg (SingleObj.star M))

/-- If `singleObjCocone ρ π hinv` is a colimit cocone over `SingleObj.functor ρ`, then
$\pi : X \to Y$ is a categorical quotient of $X$ by $\rho$. -/
theorem IsCategoricalQuotient.of_isColimit_singleObjCocone {ρ : M →* End X} {π : X ⟶ Y}
    {hinv : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) π}
    (hc : Limits.IsColimit (singleObjCocone ρ π hinv)) :
    IsCategoricalQuotient (fun m : M ↦ (ρ m).asHom) π := by
  rw [isCategoricalQuotient_iff]
  refine ⟨hinv, fun W f hf ↦ ?_⟩
  let s := singleObjCocone ρ f hf
  refine ⟨hc.desc s, hc.fac s (SingleObj.star M), fun g hg ↦ ?_⟩
  refine hc.hom_ext fun x ↦ ?_
  cases x
  exact hg.trans (hc.fac s (SingleObj.star M)).symm

/-- An $M$-invariant morphism $\pi : X \to Y$ is a categorical quotient of $X$ by a monoid action
$\rho : M \to \mathrm{End}(X)$ if and only if `singleObjCocone ρ π hinv` is a colimit cocone over
`SingleObj.functor ρ` in $\mathcal{C}$. -/
theorem isCategoricalQuotient_singleObj_iff_nonempty_isColimit
    (ρ : M →* End X) (π : X ⟶ Y) (hinv : IsGInvariantHom (fun m : M ↦ (ρ m).asHom) π) :
    IsCategoricalQuotient (fun m : M ↦ (ρ m).asHom) π ↔
      Nonempty (Limits.IsColimit (singleObjCocone ρ π hinv)) :=
  ⟨fun hπ ↦ ⟨hπ.isColimitSingleObjCocone⟩,
    fun ⟨hc⟩ ↦ IsCategoricalQuotient.of_isColimit_singleObjCocone hc⟩

end MonoidAction

section OrbitQuotient

/-- The endomorphism family in the category of types induced by a multiplicative action of $G$ on a
type $\alpha$. -/
def mulActionTypeAct (G : Type*) (α : Type u) [Monoid G] [MulAction G α] (g : G) : α ⟶ α :=
  TypeCat.ofHom (fun x : α ↦ g • x)

/-- Definitional equality for `PaperLib.CategoryTheory.mulActionTypeAct`. -/
lemma mulActionTypeAct_def (G : Type*) (α : Type u) [Monoid G] [MulAction G α] (g : G) :
    mulActionTypeAct G α g = TypeCat.ofHom (fun x : α ↦ g • x) := by
  rfl

/-- Evaluating `mulActionTypeAct G α g` on $x \in \alpha$ gives $g \bullet x$. -/
@[simp, grind =]
lemma mulActionTypeAct_apply (G : Type*) (α : Type u) [Monoid G] [MulAction G α] (g : G) (x : α) :
    mulActionTypeAct G α g x = g • x := by
  rfl

/-- The canonical projection $\alpha \to \alpha / G$ onto the orbit quotient
`Quotient (MulAction.orbitRel G α)` as a morphism in the category of types. -/
def orbitQuotientTypeHom (G : Type*) (α : Type u) [Group G] [MulAction G α] :
    α ⟶ _root_.Quotient (MulAction.orbitRel G α) :=
  TypeCat.ofHom (_root_.Quotient.mk (MulAction.orbitRel G α))

/-- Definitional equality for `PaperLib.CategoryTheory.orbitQuotientTypeHom`. -/
lemma orbitQuotientTypeHom_def (G : Type*) (α : Type u) [Group G] [MulAction G α] :
    orbitQuotientTypeHom G α = TypeCat.ofHom (_root_.Quotient.mk (MulAction.orbitRel G α)) := by
  rfl

/-- Evaluating `orbitQuotientTypeHom G α` on $x \in \alpha$ gives its $G$-orbit equivalence class.
-/
@[simp, grind =]
lemma orbitQuotientTypeHom_apply (G : Type*) (α : Type u) [Group G] [MulAction G α] (x : α) :
    orbitQuotientTypeHom G α x = _root_.Quotient.mk (MulAction.orbitRel G α) x := by
  rfl

/-- The canonical orbit projection $\alpha \to \alpha / G$ is $G$-invariant in the category of
types. -/
theorem isGInvariantHom_orbitQuotientTypeHom (G : Type*) (α : Type u) [Group G] [MulAction G α] :
    IsGInvariantHom (mulActionTypeAct G α) (orbitQuotientTypeHom G α) := by
  rw [isGInvariantHom_iff]
  intro g
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [types_comp_apply, mulActionTypeAct_apply, orbitQuotientTypeHom_apply]
  exact _root_.Quotient.sound (MulAction.mem_orbit x g)

/-- For any group $G$ acting on a type $\alpha$, the canonical projection
$\alpha \to \mathrm{Quotient}(\mathrm{MulAction.orbitRel}\,G\,\alpha)$ onto the set of $G$-orbits is
a categorical quotient of $\alpha$ by $G$ in the category of types. -/
theorem isCategoricalQuotient_orbitQuotientTypeHom (G : Type*) (α : Type u)
    [Group G] [MulAction G α] :
    IsCategoricalQuotient (mulActionTypeAct G α) (orbitQuotientTypeHom G α) := by
  rw [isCategoricalQuotient_iff]
  refine ⟨isGInvariantHom_orbitQuotientTypeHom G α, fun Z f hf ↦ ?_⟩
  have hf_eq : ∀ (g : G) (x : α), f (g • x) = f x := fun g x ↦ by
    have hx := ConcreteCategory.congr_hom ((isGInvariantHom_iff _ _).mp hf g) x
    rwa [types_comp_apply, mulActionTypeAct_apply] at hx
  refine ⟨TypeCat.ofHom (_root_.Quotient.lift f fun a b hab ↦ ?_), ?_, fun h hh ↦ ?_⟩
  · rcases hab with ⟨g, rfl⟩
    exact hf_eq g b
  · exact ConcreteCategory.hom_ext _ _ fun x ↦ rfl
  · refine ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    induction q using _root_.Quotient.inductionOn with
    | h x => exact ConcreteCategory.congr_hom hh x

/-- On $\mathbb{Z}$, the `MulAction` endomorphism family of $\mathbb{Z}^\times$ agrees with
`PaperLib.CategoryTheory.intUnitsSignAct`. -/
lemma mulActionTypeAct_intUnits :
    mulActionTypeAct ℤˣ (ℤ : Type) = intUnitsSignAct := by
  funext u
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [mulActionTypeAct_apply, intUnitsSignAct_apply, Units.smul_def, smul_eq_mul]

/-- Canonical isomorphism between the $\mathbb{Z}^\times$-orbit quotient of $\mathbb{Z}$ and
$\mathbb{N}$ induced by uniqueness of categorical quotients (`IsCategoricalQuotient.uniqueUpToIso`).
-/
noncomputable def intSignOrbitQuotientIsoNat :
    (_root_.Quotient (MulAction.orbitRel ℤˣ ℤ) : Type) ≅ (ℕ : Type) :=
  (mulActionTypeAct_intUnits ▸
    isCategoricalQuotient_orbitQuotientTypeHom ℤˣ (ℤ : Type)).uniqueUpToIso
    isCategoricalQuotient_natAbsTypeHom

/-- Compatibility of `intSignOrbitQuotientIsoNat` with the orbit projection and `natAbsTypeHom`. -/
@[simp, reassoc]
lemma orbitQuotientTypeHom_comp_intSignOrbitQuotientIsoNat_hom :
    orbitQuotientTypeHom ℤˣ (ℤ : Type) ≫ intSignOrbitQuotientIsoNat.hom = natAbsTypeHom :=
  (mulActionTypeAct_intUnits ▸
    isCategoricalQuotient_orbitQuotientTypeHom ℤˣ (ℤ : Type)).comp_uniqueUpToIso_hom
    isCategoricalQuotient_natAbsTypeHom

/-- Non-tautology witness for `mulActionTypeAct` on `[Nontrivial]` $\mathbb{Z}$: the identity
morphism on $\mathbb{Z}$ is not a categorical quotient under the action of $\mathbb{Z}^\times$. -/
theorem not_isCategoricalQuotient_id_mulActionTypeAct_intUnits :
    ¬ IsCategoricalQuotient (mulActionTypeAct ℤˣ (ℤ : Type)) (𝟙 (ℤ : Type)) := fun h ↦
  not_isGInvariantHom_id_intUnitsSignAct (mulActionTypeAct_intUnits ▸ h.isGInvariantHom)

end OrbitQuotient

end CategoryTheory

end PaperLib
