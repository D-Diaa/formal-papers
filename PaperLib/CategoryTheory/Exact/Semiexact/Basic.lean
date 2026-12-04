module

public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.IdealKernel

/-!
# Semiexact Categories, Ideal Monomorphisms, and Normal Decompositions

Given a category `C` and a morphism property `N : MorphismProperty C`, this module develops the
foundations of Grandis's semiexact categories `(C, N)` (where `N` is a closed two-sided ideal of
null morphisms admitting all `N`-ideal kernels and `N`-ideal cokernels).

We establish opposite-category duality for two-sided and closed ideals, introduce `N`-ideal
monomorphisms and epimorphisms together with the classes `idealKernels N` and `idealCokernels N`
of normal monomorphisms and normal epimorphisms, prove that every ideal kernel (resp. cokernel) of
a closed ideal is an ideal monomorphism (resp. epimorphism) and show sharpness of closedness on the
preorder category `ℤ`, prove the `List.TFAE` characterizations of ideal monomorphisms and
epimorphisms, construct images, coimages, and the canonical normal decomposition
`f = coim N f ≫ normalMor N f ≫ im N f`, characterize `N`-exact morphisms
(`PaperLib.CategoryTheory.MorphismProperty.IsIdealExactMor`) and exactness at an object
(`PaperLib.CategoryTheory.MorphismProperty.IsExactAt`), and construct pullbacks of ideal kernels and
pushouts of ideal cokernels.

## Main declarations

- `PaperLib.CategoryTheory.MorphismProperty.IsIdealMono`,
  `PaperLib.CategoryTheory.MorphismProperty.IsIdealEpi`,
  `PaperLib.CategoryTheory.MorphismProperty.idealMonos`,
  `PaperLib.CategoryTheory.MorphismProperty.idealEpis`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels`,
  `PaperLib.CategoryTheory.MorphismProperty.idealCokernels`,
  `PaperLib.CategoryTheory.MorphismProperty.IsIdealKernel.isIdealMono`,
  `PaperLib.CategoryTheory.MorphismProperty.IsIdealCokernel.isIdealEpi`,
  `PaperLib.CategoryTheory.MorphismProperty.intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealKernel_min_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealCokernel_max_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealKernel_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.not_isIdealMono_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealCokernel_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.not_isIdealEpi_intStepTwoIdeal`.
- `PaperLib.CategoryTheory.MorphismProperty.HasIdealKernels`,
  `PaperLib.CategoryTheory.MorphismProperty.HasIdealCokernels`,
  `PaperLib.CategoryTheory.MorphismProperty.IsSemiexact`,
  `PaperLib.CategoryTheory.MorphismProperty.instHasIdealKernelsIntStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.instHasIdealCokernelsIntStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.not_isSemiexact_intStepTwoIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.hasIdealKernels_zeroIdeal_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.hasIdealCokernels_zeroIdeal_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.isSemiexact_zeroIdeal_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.kerObj`,
  `PaperLib.CategoryTheory.MorphismProperty.ker`,
  `PaperLib.CategoryTheory.MorphismProperty.kerLift`,
  `PaperLib.CategoryTheory.MorphismProperty.cokerObj`,
  `PaperLib.CategoryTheory.MorphismProperty.coker`,
  `PaperLib.CategoryTheory.MorphismProperty.cokerDesc`.
- `PaperLib.CategoryTheory.MorphismProperty.isIdealMono_tfae`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealEpi_tfae`.
- `PaperLib.CategoryTheory.MorphismProperty.imObj`,
  `PaperLib.CategoryTheory.MorphismProperty.im`,
  `PaperLib.CategoryTheory.MorphismProperty.coimObj`,
  `PaperLib.CategoryTheory.MorphismProperty.coim`,
  `PaperLib.CategoryTheory.MorphismProperty.existsUnique_normalFactorization`,
  `PaperLib.CategoryTheory.MorphismProperty.normalMor`,
  `PaperLib.CategoryTheory.MorphismProperty.IsIdealExactMor`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealExactMor_iff_of_normalFactorization`.
- `PaperLib.CategoryTheory.MorphismProperty.isIdealCokernel_im_comp_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealKernel_comp_coim_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.idealKernels_iff_isIdealExactMor_and_isIdealMono`,
  `PaperLib.CategoryTheory.MorphismProperty.idealCokernels_iff_isIdealExactMor_and_isIdealEpi`,
  `PaperLib.CategoryTheory.MorphismProperty.isIdealExactMor_iff_exists_cokernel_comp_kernel`,
  `PaperLib.CategoryTheory.MorphismProperty.IsExactAt`,
  `PaperLib.CategoryTheory.MorphismProperty.isExactAt_of_mem_left_iff_isIdealMono`,
  `PaperLib.CategoryTheory.MorphismProperty.isExactAt_of_mem_right_iff_isIdealEpi`,
  `PaperLib.CategoryTheory.MorphismProperty.isPullback_ker_comp_coker`,
  `PaperLib.CategoryTheory.MorphismProperty.isPushout_coker_ker_comp`.

## References

- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia Math. Appl. **50**, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- Marco Grandis, *On the categorical foundations of homological and homotopical algebra*,
  Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Marco Grandis, *Homological Algebra: The Interplay of Homology with Distributive Lattices
  and Orthodox Semigroups*, World Scientific, Hackensack, NJ, 2012, ISBN 978-981-4407-06-9.
- Marco Grandis, *Homological Algebra in Strongly Non-Abelian Settings*, World Scientific,
  Hackensack, NJ, 2013, ISBN 978-981-4425-91-9.

-/

public section

open CategoryTheory
open CategoryTheory.MorphismProperty (RespectsIso respectsIso_of_isStableUnderComposition)

namespace PaperLib.CategoryTheory

namespace MorphismProperty

open Opposite
open PaperLib.CategoryTheory.ObjectProperty (idealOf_iff)

universe v u

/-! ## Opposite-category duality for two-sided and closed ideals -/

section IdealOp
variable {C : Type u} [Category.{v} C]

/-- The opposite of a two-sided ideal on `C` is a two-sided ideal on `Cᵒᵖ`. -/
instance instIsIdealOp (N : MorphismProperty C) [IsIdeal N] : IsIdeal N.op where
  precomp f hg := IsIdeal.postcomp (Z := N) hg f.unop
  postcomp hg h := IsIdeal.precomp (Z := N) h.unop hg

/-- `N.op` is a two-sided ideal on `Cᵒᵖ` if and only if `N` is a two-sided ideal on `C`. -/
theorem isIdeal_op_iff {N : MorphismProperty C} : IsIdeal N.op ↔ IsIdeal N :=
  ⟨fun h ↦ ⟨fun f hg ↦ @IsIdeal.postcomp _ _ N.op h _ _ _ _ hg f.op,
    fun hg k ↦ @IsIdeal.precomp _ _ N.op h _ _ _ _ k.op hg⟩, fun _ ↦ inferInstance⟩

/-- An object `X : Cᵒᵖ` is `N.op`-trivial if and only if `X.unop` is `N`-trivial. -/
lemma trivialObj_op_iff {N : MorphismProperty C} (X : Cᵒᵖ) :
    trivialObj N.op X ↔ trivialObj N X.unop := by
  rw [trivialObj_iff, trivialObj_iff]
  rfl

/-- The opposite of a closed two-sided ideal on `C` is a closed two-sided ideal on `Cᵒᵖ`. -/
instance instIsClosedIdealOp (N : MorphismProperty C) [IsClosedIdeal N] : IsClosedIdeal N.op where
  le_idealOf_trivialObj _ _ f hf := by
    obtain ⟨Q, hQ, i, p, heq⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ f.unop).1
      ((IsClosedIdeal.mem_iff_factorsThrough_trivialObj N f.unop).1 hf)
    rw [idealOf_iff]
    have hf' : f = p.op ≫ i.op := Quiver.Hom.unop_inj (by simpa using heq)
    rw [hf']
    exact CategoryTheory.ObjectProperty.factorsThrough_comp _
      ((trivialObj_op_iff (Opposite.op Q)).2 hQ) p.op i.op

/-- `N.op` is a closed ideal on `Cᵒᵖ` if and only if `N` is a closed ideal on `C`. -/
theorem isClosedIdeal_op_iff {N : MorphismProperty C} : IsClosedIdeal N.op ↔ IsClosedIdeal N := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hI : IsIdeal N := isIdeal_op_iff.1 h.toIsIdeal
  refine { toIsIdeal := hI, le_idealOf_trivialObj := fun _ _ g hg ↦ ?_ }
  obtain ⟨Q, hQ, i, p, heq⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ g.op).1
    ((@IsClosedIdeal.mem_iff_factorsThrough_trivialObj _ _ N.op h _ _ g.op).1 hg)
  rw [idealOf_iff]
  have hg' : g = p.unop ≫ i.unop := Quiver.Hom.op_inj (by simpa using heq)
  rw [hg']
  exact CategoryTheory.ObjectProperty.factorsThrough_comp _
    ((trivialObj_op_iff Q).1 hQ) p.unop i.unop

end IdealOp

/-! ## Ideal monomorphisms, ideal epimorphisms, and normal (co)kernels -/

section IdealMonoEpi
variable {C : Type u} [Category.{v} C]

/-- A morphism `f : A ⟶ B` is an `N`-ideal monomorphism if `N (h ≫ f) → N h` for every `h`. -/
@[expose] def IsIdealMono (N : MorphismProperty C) {A B : C} (f : A ⟶ B) : Prop :=
  ∀ ⦃W : C⦄ (h : W ⟶ A), N (h ≫ f) → N h
lemma isIdealMono_def (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    IsIdealMono N f = ∀ ⦃W : C⦄ (h : W ⟶ A), N (h ≫ f) → N h := rfl
@[grind =]
lemma isIdealMono_iff (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    IsIdealMono N f ↔ ∀ ⦃W : C⦄ (h : W ⟶ A), N (h ≫ f) → N h := Iff.rfl

/-- Right-cancellation of an `N`-ideal monomorphism inside `N`. -/
lemma IsIdealMono.cancel_right {N : MorphismProperty C} {A B : C} {f : A ⟶ B}
    (hf : IsIdealMono N f) {W : C} {h : W ⟶ A} (hh : N (h ≫ f)) : N h :=
  hf h hh

@[simp]
lemma isIdealMono_id (N : MorphismProperty C) (A : C) : IsIdealMono N (𝟙 A) :=
  fun _ _ hh ↦ by simpa using hh

/-- Composition of `N`-ideal monomorphisms is an `N`-ideal monomorphism. -/
lemma IsIdealMono.comp {N : MorphismProperty C} {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsIdealMono N f) (hg : IsIdealMono N g) : IsIdealMono N (f ≫ g) :=
  fun _ h hh ↦ hf h (hg (h ≫ f) (by simpa [Category.assoc] using hh))

/-- If `f ≫ g` is an `N`-ideal monomorphism for a two-sided ideal `N`, then so is `f`. -/
lemma IsIdealMono.of_comp {N : MorphismProperty C} [IsIdeal N] {A B D : C} {f : A ⟶ B}
    {g : B ⟶ D} (hfg : IsIdealMono N (f ≫ g)) : IsIdealMono N f :=
  fun _ h hh ↦ hfg h (by rw [← Category.assoc]; exact IsIdeal.postcomp hh g)

/-- A morphism `f : A ⟶ B` is an `N`-ideal epimorphism if `N (f ≫ h) → N h` for every `h`. -/
@[expose] def IsIdealEpi (N : MorphismProperty C) {A B : C} (f : A ⟶ B) : Prop :=
  ∀ ⦃W : C⦄ (h : B ⟶ W), N (f ≫ h) → N h
lemma isIdealEpi_def (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    IsIdealEpi N f = ∀ ⦃W : C⦄ (h : B ⟶ W), N (f ≫ h) → N h := rfl
@[grind =]
lemma isIdealEpi_iff (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    IsIdealEpi N f ↔ ∀ ⦃W : C⦄ (h : B ⟶ W), N (f ≫ h) → N h := Iff.rfl

/-- Left-cancellation of an `N`-ideal epimorphism inside `N`. -/
lemma IsIdealEpi.cancel_left {N : MorphismProperty C} {A B : C} {f : A ⟶ B}
    (hf : IsIdealEpi N f) {W : C} {h : B ⟶ W} (hh : N (f ≫ h)) : N h :=
  hf h hh

@[simp]
lemma isIdealEpi_id (N : MorphismProperty C) (A : C) : IsIdealEpi N (𝟙 A) :=
  fun _ _ hh ↦ by simpa using hh

/-- Composition of `N`-ideal epimorphisms is an `N`-ideal epimorphism. -/
lemma IsIdealEpi.comp {N : MorphismProperty C} {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsIdealEpi N f) (hg : IsIdealEpi N g) : IsIdealEpi N (f ≫ g) :=
  fun _ h hh ↦ hg h (hf (g ≫ h) (by simpa [Category.assoc] using hh))

/-- If `f ≫ g` is an `N`-ideal epimorphism for a two-sided ideal `N`, then so is `g`. -/
lemma IsIdealEpi.of_comp {N : MorphismProperty C} [IsIdeal N] {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hfg : IsIdealEpi N (f ≫ g)) : IsIdealEpi N g :=
  fun _ h hh ↦ hfg h (by rw [Category.assoc]; exact IsIdeal.precomp f hh)

/-- Opposite-category duality between `IsIdealMono` and `IsIdealEpi`. -/
theorem isIdealMono_op_iff {N : MorphismProperty C} {A B : C} (f : A ⟶ B) :
    IsIdealMono N.op f.op ↔ IsIdealEpi N f :=
  ⟨fun hf _ h hh ↦ hf h.op hh, fun hf _ h hh ↦ hf h.unop hh⟩

/-- Opposite-category duality between `IsIdealEpi` and `IsIdealMono`. -/
theorem isIdealEpi_op_iff {N : MorphismProperty C} {A B : C} (f : A ⟶ B) :
    IsIdealEpi N.op f.op ↔ IsIdealMono N f :=
  ⟨fun hf _ h hh ↦ hf h.op hh, fun hf _ h hh ↦ hf h.unop hh⟩

/-- The morphism property of `N`-ideal monomorphisms in `C`. -/
@[expose] def idealMonos (N : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ IsIdealMono N f
lemma idealMonos_def (N : MorphismProperty C) : idealMonos N = fun _ _ f ↦ IsIdealMono N f := rfl
@[simp, grind =]
lemma idealMonos_iff (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    idealMonos N f ↔ IsIdealMono N f := Iff.rfl

/-- `idealMonos N` contains all identity morphisms. -/
instance instContainsIdentitiesIdealMonos (N : MorphismProperty C) :
    (idealMonos N).ContainsIdentities :=
  ⟨fun A ↦ isIdealMono_id N A⟩

/-- `idealMonos N` is closed under composition. -/
instance instIsStableUnderCompositionIdealMonos (N : MorphismProperty C) :
    (idealMonos N).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ IsIdealMono.comp hf hg⟩

/-- Every isomorphism is an `N`-ideal monomorphism when `N` is a two-sided ideal. -/
theorem isIdealMono_of_isIso (N : MorphismProperty C) [IsIdeal N] {A B : C} (f : A ⟶ B)
    [IsIso f] : IsIdealMono N f :=
  fun _ _ hh ↦ by simpa using IsIdeal.postcomp hh (inv f)

/-- `idealMonos N` respects isomorphisms when `N` is a two-sided ideal. -/
instance instRespectsIsoIdealMonos (N : MorphismProperty C) [IsIdeal N] :
    (idealMonos N).RespectsIso :=
  respectsIso_of_isStableUnderComposition
    (fun _ _ f hf ↦ by have : IsIso f := hf; exact isIdealMono_of_isIso N f)

/-- The morphism property of `N`-ideal epimorphisms in `C`. -/
@[expose] def idealEpis (N : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ IsIdealEpi N f
lemma idealEpis_def (N : MorphismProperty C) : idealEpis N = fun _ _ f ↦ IsIdealEpi N f := rfl
@[simp, grind =]
lemma idealEpis_iff (N : MorphismProperty C) {A B : C} (f : A ⟶ B) :
    idealEpis N f ↔ IsIdealEpi N f := Iff.rfl

/-- `idealEpis N` contains all identity morphisms. -/
instance instContainsIdentitiesIdealEpis (N : MorphismProperty C) :
    (idealEpis N).ContainsIdentities :=
  ⟨fun A ↦ isIdealEpi_id N A⟩

/-- `idealEpis N` is closed under composition. -/
instance instIsStableUnderCompositionIdealEpis (N : MorphismProperty C) :
    (idealEpis N).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ IsIdealEpi.comp hf hg⟩

/-- Every isomorphism is an `N`-ideal epimorphism when `N` is a two-sided ideal. -/
theorem isIdealEpi_of_isIso (N : MorphismProperty C) [IsIdeal N] {A B : C} (f : A ⟶ B)
    [IsIso f] : IsIdealEpi N f :=
  fun _ _ hh ↦ by simpa using IsIdeal.precomp (inv f) hh

/-- `idealEpis N` respects isomorphisms when `N` is a two-sided ideal. -/
instance instRespectsIsoIdealEpis (N : MorphismProperty C) [IsIdeal N] :
    (idealEpis N).RespectsIso :=
  respectsIso_of_isStableUnderComposition
    (fun _ _ f hf ↦ by have : IsIso f := hf; exact isIdealEpi_of_isIso N f)

/-- The class of `N`-ideal kernels (normal monomorphisms with respect to `N`). -/
@[expose] def idealKernels (N : MorphismProperty C) : MorphismProperty C :=
  fun _ _ k ↦ ∃ (Y : C) (g : _ ⟶ Y), IsIdealKernel N k g
lemma idealKernels_def (N : MorphismProperty C) :
    idealKernels N = fun _ _ k ↦ ∃ (Y : C) (g : _ ⟶ Y), IsIdealKernel N k g := rfl
@[grind =]
lemma idealKernels_iff (N : MorphismProperty C) {K X : C} (k : K ⟶ X) :
    idealKernels N k ↔ ∃ (Y : C) (g : X ⟶ Y), IsIdealKernel N k g := Iff.rfl

/-- Any `N`-ideal kernel `k` of `g` belongs to `idealKernels N`. -/
lemma IsIdealKernel.idealKernels {N : MorphismProperty C} {K X Y : C} {k : K ⟶ X} {g : X ⟶ Y}
    (hk : IsIdealKernel N k g) : idealKernels N k :=
  ⟨Y, g, hk⟩

/-- The class of `N`-ideal cokernels (normal epimorphisms with respect to `N`). -/
@[expose] def idealCokernels (N : MorphismProperty C) : MorphismProperty C :=
  fun _ _ c ↦ ∃ (W : C) (f : W ⟶ _), IsIdealCokernel N f c
lemma idealCokernels_def (N : MorphismProperty C) :
    idealCokernels N = fun _ _ c ↦ ∃ (W : C) (f : W ⟶ _), IsIdealCokernel N f c := rfl
@[grind =]
lemma idealCokernels_iff (N : MorphismProperty C) {Y Q : C} (c : Y ⟶ Q) :
    idealCokernels N c ↔ ∃ (W : C) (f : W ⟶ Y), IsIdealCokernel N f c := Iff.rfl

/-- Any `N`-ideal cokernel `c` of `f` belongs to `idealCokernels N`. -/
lemma IsIdealCokernel.idealCokernels {N : MorphismProperty C} {W Y Q : C} {f : W ⟶ Y}
    {c : Y ⟶ Q} (hc : IsIdealCokernel N f c) : idealCokernels N c :=
  ⟨W, f, hc⟩

/-- Opposite-category duality between `idealKernels` and `idealCokernels`. -/
theorem idealKernels_op_iff {N : MorphismProperty C} {Y Q : C} (f : Y ⟶ Q) :
    idealKernels N.op f.op ↔ idealCokernels N f := by
  rw [idealKernels_iff, idealCokernels_iff]
  exact ⟨fun ⟨W, g, hg⟩ ↦ ⟨W.unop, g.unop, (isIdealKernel_op_iff g.unop f).1 hg⟩,
    fun ⟨W, g, hg⟩ ↦ ⟨Opposite.op W, g.op, (isIdealKernel_op_iff g f).2 hg⟩⟩

/-- Opposite-category duality between `idealCokernels` and `idealKernels`. -/
theorem idealCokernels_op_iff {N : MorphismProperty C} {K X : C} (f : K ⟶ X) :
    idealCokernels N.op f.op ↔ idealKernels N f := by
  rw [idealCokernels_iff, idealKernels_iff]
  exact ⟨fun ⟨Y, g, hg⟩ ↦ ⟨Y.unop, g.unop, (isIdealCokernel_op_iff f g.unop).1 hg⟩,
    fun ⟨Y, g, hg⟩ ↦ ⟨Opposite.op Y, g.op, (isIdealCokernel_op_iff f g).2 hg⟩⟩

private lemma isIdealKernel_comp_iso_inv_comp {N : MorphismProperty C} {K X X' Y : C}
    {k : K ⟶ X} {g : X ⟶ Y} (hk : IsIdealKernel N k g) (e : X ≅ X') :
    IsIdealKernel N (k ≫ e.hom) (e.inv ≫ g) := by
  refine ⟨by simpa using hk.comp_mem, fun W f hf ↦ ?_⟩
  have hf' : N ((f ≫ e.inv) ≫ g) := by simpa [Category.assoc] using hf
  refine ⟨hk.lift (f ≫ e.inv) hf', ?_, fun u hu ↦ hk.eq_lift hf' ?_⟩
  · dsimp only
    rw [← Category.assoc, hk.lift_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
  · dsimp only at hu
    rw [← hu, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]

private lemma isIdealCokernel_comp_inv_iso_comp {N : MorphismProperty C} {W Y' Y Q : C}
    {f : W ⟶ Y} {c : Y ⟶ Q} (hc : IsIdealCokernel N f c) (e : Y' ≅ Y) :
    IsIdealCokernel N (f ≫ e.inv) (e.hom ≫ c) := by
  refine ⟨by simpa [Category.assoc] using hc.comp_mem, fun Z h hh ↦ ?_⟩
  have hh' : N (f ≫ e.inv ≫ h) := by simpa [Category.assoc] using hh
  refine ⟨hc.desc (e.inv ≫ h) hh', ?_, fun u hu ↦ hc.eq_desc hh' ?_⟩
  · dsimp only
    rw [Category.assoc, hc.comp_desc, e.hom_inv_id_assoc]
  · dsimp only at hu
    rw [← hu, ← Category.assoc, e.inv_hom_id_assoc]

/-- `idealKernels N` respects isomorphisms when `N` is a two-sided ideal. -/
instance instRespectsIsoIdealKernels (N : MorphismProperty C) [IsIdeal N] :
    (idealKernels N).RespectsIso :=
  RespectsIso.mk _
    (fun e k ⟨Y, g, hk⟩ ↦ ⟨Y, g, (isIdealKernel_iso_comp_iff e k g).2 hk⟩)
    (fun e _ ⟨Y, _, hk⟩ ↦ ⟨Y, _, isIdealKernel_comp_iso_inv_comp hk e⟩)

/-- `idealCokernels N` respects isomorphisms when `N` is a two-sided ideal. -/
instance instRespectsIsoIdealCokernels (N : MorphismProperty C) [IsIdeal N] :
    (idealCokernels N).RespectsIso :=
  RespectsIso.mk _
    (fun e _ ⟨W, _, hc⟩ ↦ ⟨W, _, isIdealCokernel_comp_inv_iso_comp hc e⟩)
    (fun e c ⟨W, f, hc⟩ ↦ ⟨W, f, (isIdealCokernel_comp_iso_iff f c e).2 hc⟩)

/-- Every morphism in `idealKernels N` is a monomorphism when `N` is a two-sided ideal. -/
theorem idealKernels_mono {N : MorphismProperty C} [IsIdeal N] {K X : C} {k : K ⟶ X}
    (hk : idealKernels N k) : Mono k := by
  obtain ⟨_, _, hk⟩ := hk
  exact hk.mono

/-- Every morphism in `idealCokernels N` is an epimorphism when `N` is a two-sided ideal. -/
theorem idealCokernels_epi {N : MorphismProperty C} [IsIdeal N] {Y Q : C} {c : Y ⟶ Q}
    (hc : idealCokernels N c) : Epi c := by
  obtain ⟨_, _, hc⟩ := hc
  exact hc.epi

/-- When `N` is a closed ideal, every `N`-ideal kernel is an `N`-ideal monomorphism. -/
theorem IsIdealKernel.isIdealMono {N : MorphismProperty C} [IsClosedIdeal N] {K X Y : C}
    {k : K ⟶ X} {g : X ⟶ Y} (hk : IsIdealKernel N k g) : IsIdealMono N k := by
  intro W h hh
  obtain ⟨Q, hQ, u, v, huv⟩ :=
    (CategoryTheory.ObjectProperty.factorsThrough_iff _ (h ≫ k)).1
      ((IsClosedIdeal.mem_iff_factorsThrough_trivialObj N (h ≫ k)).1 hh)
  rw [trivialObj_iff] at hQ
  have hvg : N (v ≫ g) := by simpa using IsIdeal.postcomp hQ (v ≫ g)
  have heq : h = u ≫ hk.lift v hvg :=
    hk.hom_ext (by rw [Category.assoc, hk.lift_comp, ← huv])
  rw [heq]
  simpa using IsIdeal.whisker u hQ (hk.lift v hvg)

/-- When `N` is a closed ideal, `idealKernels N ≤ idealMonos N`. -/
theorem idealKernels_le_idealMonos (N : MorphismProperty C) [IsClosedIdeal N] :
    idealKernels N ≤ idealMonos N :=
  fun _ _ _ ⟨_, _, hk⟩ ↦ IsIdealKernel.isIdealMono hk

/-- When `N` is a closed ideal, every `N`-ideal cokernel is an `N`-ideal epimorphism. -/
theorem IsIdealCokernel.isIdealEpi {N : MorphismProperty C} [IsClosedIdeal N] {X Y Q : C}
    {f : X ⟶ Y} {c : Y ⟶ Q} (hc : IsIdealCokernel N f c) : IsIdealEpi N c :=
  (isIdealMono_op_iff c).1 (IsIdealKernel.isIdealMono ((isIdealKernel_op_iff f c).2 hc))

/-- When `N` is a closed ideal, `idealCokernels N ≤ idealEpis N`. -/
theorem idealCokernels_le_idealEpis (N : MorphismProperty C) [IsClosedIdeal N] :
    idealCokernels N ≤ idealEpis N :=
  fun _ _ _ ⟨_, _, hc⟩ ↦ IsIdealCokernel.isIdealEpi hc

end IdealMonoEpi

/-! ## Sharpness of closedness on the preorder category `ℤ` -/

section IntSharpness

/-- The two-sided ideal on the preorder category `ℤ` consisting of morphisms `a ⟶ b` satisfying
`a + 2 ≤ b`. -/
@[expose] def intStepTwoIdeal : MorphismProperty ℤ :=
  fun a b _ ↦ a + 2 ≤ b
lemma intStepTwoIdeal_def : intStepTwoIdeal = fun a b _ ↦ a + 2 ≤ b := rfl
@[simp, grind =]
lemma intStepTwoIdeal_iff {a b : ℤ} (f : a ⟶ b) : intStepTwoIdeal f ↔ a + 2 ≤ b := Iff.rfl

/-- `intStepTwoIdeal` is a two-sided ideal on `ℤ`. -/
instance instIsIdealIntStepTwoIdeal : IsIdeal intStepTwoIdeal where
  precomp f hg := by
    have hf := leOfHom f
    rw [intStepTwoIdeal_iff] at hg ⊢
    omega
  postcomp hg h := by
    have hh := leOfHom h
    rw [intStepTwoIdeal_iff] at hg ⊢
    omega

/-- `intStepTwoIdeal` is not a closed ideal on `ℤ`, as `ℤ` has no `intStepTwoIdeal`-trivial
objects while `0 ⟶ 2` belongs to `intStepTwoIdeal`. -/
theorem not_isClosedIdeal_intStepTwoIdeal : ¬ IsClosedIdeal intStepTwoIdeal := by
  intro h
  have h02 : intStepTwoIdeal (homOfLE (by decide : (0 : ℤ) ≤ 2)) := by simp
  obtain ⟨q, hq, _⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ _).1
    ((@IsClosedIdeal.mem_iff_factorsThrough_trivialObj _ _ intStepTwoIdeal h _ _ _).1 h02)
  rw [trivialObj_iff, intStepTwoIdeal_iff] at hq
  omega

/-- On `ℤ`, every morphism `f : a ⟶ b` admits
`homOfLE (min_le_left a (b - 2)) : min a (b - 2) ⟶ a` as an `intStepTwoIdeal`-ideal kernel. -/
theorem isIdealKernel_min_intStepTwoIdeal {a b : ℤ} (f : a ⟶ b) :
    IsIdealKernel intStepTwoIdeal (homOfLE (min_le_left a (b - 2))) f := by
  refine ⟨by rw [intStepTwoIdeal_iff]; omega, fun w g hg ↦ ?_⟩
  have hg_le := leOfHom g
  rw [intStepTwoIdeal_iff] at hg
  exact ⟨homOfLE (by omega), Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- On `ℤ`, every morphism `f : a ⟶ b` admits
`homOfLE (le_max_left b (a + 2)) : b ⟶ max b (a + 2)` as an `intStepTwoIdeal`-ideal cokernel. -/
theorem isIdealCokernel_max_intStepTwoIdeal {a b : ℤ} (f : a ⟶ b) :
    IsIdealCokernel intStepTwoIdeal f (homOfLE (le_max_left b (a + 2))) := by
  refine ⟨by rw [intStepTwoIdeal_iff]; omega, fun w h hh ↦ ?_⟩
  have hh_le := leOfHom h
  rw [intStepTwoIdeal_iff] at hh
  exact ⟨homOfLE (by omega), Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- On `ℤ`, the morphism `1 ⟶ 2` is an `intStepTwoIdeal`-ideal kernel of `2 ⟶ 3`. -/
theorem isIdealKernel_intStepTwoIdeal :
    IsIdealKernel intStepTwoIdeal
      (homOfLE (by decide : (1 : ℤ) ≤ 2)) (homOfLE (by decide : (2 : ℤ) ≤ 3)) := by
  refine ⟨by simp, fun w f hf ↦ ?_⟩
  rw [intStepTwoIdeal_iff] at hf
  exact ⟨homOfLE (by omega), Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- On `ℤ`, the `intStepTwoIdeal`-ideal kernel `1 ⟶ 2` fails to be an `intStepTwoIdeal`-ideal
monomorphism, showing that closedness in `IsIdealKernel.isIdealMono` cannot be dropped. -/
theorem not_isIdealMono_intStepTwoIdeal :
    ¬ IsIdealMono intStepTwoIdeal (homOfLE (by decide : (1 : ℤ) ≤ 2)) := by
  intro h
  have h01 := h (homOfLE (by decide : (0 : ℤ) ≤ 1)) (by simp)
  rw [intStepTwoIdeal_iff] at h01
  omega

/-- On `ℤ`, the morphism `2 ⟶ 3` is an `intStepTwoIdeal`-ideal cokernel of `1 ⟶ 2`. -/
theorem isIdealCokernel_intStepTwoIdeal :
    IsIdealCokernel intStepTwoIdeal
      (homOfLE (by decide : (1 : ℤ) ≤ 2)) (homOfLE (by decide : (2 : ℤ) ≤ 3)) := by
  refine ⟨by simp, fun w h hh ↦ ?_⟩
  rw [intStepTwoIdeal_iff] at hh
  exact ⟨homOfLE (by omega), Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- On `ℤ`, the `intStepTwoIdeal`-ideal cokernel `2 ⟶ 3` fails to be an `intStepTwoIdeal`-ideal
epimorphism, showing that closedness in `IsIdealCokernel.isIdealEpi` cannot be dropped. -/
theorem not_isIdealEpi_intStepTwoIdeal :
    ¬ IsIdealEpi intStepTwoIdeal (homOfLE (by decide : (2 : ℤ) ≤ 3)) := by
  intro h
  have h34 := h (homOfLE (by decide : (3 : ℤ) ≤ 4)) (by simp)
  rw [intStepTwoIdeal_iff] at h34
  omega

end IntSharpness

/-! ## Existence of ideal (co)kernels, semiexact categories, and chosen operations -/

section SemiexactDefs
variable {C : Type u} [Category.{v} C]

/-- A morphism property `N` has ideal kernels if every morphism in `C` admits an `N`-ideal
kernel. -/
class HasIdealKernels (N : MorphismProperty C) : Prop where
  /-- Every morphism `f : X ⟶ Y` admits an `N`-ideal kernel `k : K ⟶ X`. -/
  exists_idealKernel {X Y : C} (f : X ⟶ Y) : ∃ (K : C) (k : K ⟶ X), IsIdealKernel N k f

/-- A morphism property `N` has ideal cokernels if every morphism in `C` admits an `N`-ideal
cokernel. -/
class HasIdealCokernels (N : MorphismProperty C) : Prop where
  /-- Every morphism `f : X ⟶ Y` admits an `N`-ideal cokernel `c : Y ⟶ Q`. -/
  exists_idealCokernel {X Y : C} (f : X ⟶ Y) : ∃ (Q : C) (c : Y ⟶ Q), IsIdealCokernel N f c

/-- A morphism property `N` makes `(C, N)` a semiexact category if `N` is a closed two-sided ideal
admitting all `N`-ideal kernels and all `N`-ideal cokernels. -/
class IsSemiexact (N : MorphismProperty C) : Prop extends
  IsClosedIdeal N, HasIdealKernels N, HasIdealCokernels N

/-- Ideal kernels in `C` become ideal cokernels in `Cᵒᵖ`. -/
instance instHasIdealCokernelsOp (N : MorphismProperty C) [HasIdealKernels N] :
    HasIdealCokernels N.op where
  exists_idealCokernel f := by
    obtain ⟨K, k, hk⟩ := HasIdealKernels.exists_idealKernel (N := N) f.unop
    exact ⟨Opposite.op K, k.op, (isIdealCokernel_op_iff k f.unop).2 hk⟩

/-- Ideal cokernels in `C` become ideal kernels in `Cᵒᵖ`. -/
instance instHasIdealKernelsOp (N : MorphismProperty C) [HasIdealCokernels N] :
    HasIdealKernels N.op where
  exists_idealKernel f := by
    obtain ⟨Q, c, hc⟩ := HasIdealCokernels.exists_idealCokernel (N := N) f.unop
    exact ⟨Opposite.op Q, c.op, (isIdealKernel_op_iff f.unop c).2 hc⟩

/-- The opposite of a semiexact category `(C, N)` is semiexact as `(Cᵒᵖ, N.op)`. -/
instance instIsSemiexactOp (N : MorphismProperty C) [IsSemiexact N] : IsSemiexact N.op where

/-- The total morphism property `⊤` is a closed two-sided ideal on `C`. -/
instance instIsClosedIdealTop : IsClosedIdeal (⊤ : MorphismProperty C) where
  le_idealOf_trivialObj X _ f _ := by
    rw [idealOf_iff]
    simpa using CategoryTheory.ObjectProperty.factorsThrough_comp
      (trivialObj (⊤ : MorphismProperty C)) (by simp [trivialObj_iff]) (𝟙 X) f

/-- Every morphism `f : X ⟶ Y` has `𝟙 X` as a `⊤`-ideal kernel. -/
instance instHasIdealKernelsTop : HasIdealKernels (⊤ : MorphismProperty C) where
  exists_idealKernel {X _} f := ⟨X, 𝟙 X, (isIdealKernel_id_left_iff f).2 trivial⟩

/-- Every morphism `f : X ⟶ Y` has `𝟙 Y` as a `⊤`-ideal cokernel. -/
instance instHasIdealCokernelsTop : HasIdealCokernels (⊤ : MorphismProperty C) where
  exists_idealCokernel {_ Y} f := ⟨Y, 𝟙 Y, (isIdealCokernel_id_right_iff f).2 trivial⟩

/-- `(C, ⊤)` is canonically a semiexact category. -/
instance instIsSemiexactTop : IsSemiexact (⊤ : MorphismProperty C) where

/-- In a pointed category with kernels, `zeroIdeal C` has ideal kernels given by `kernel.ι f`. -/
instance instHasIdealKernelsZeroIdeal [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]
    [Limits.HasKernels C] : HasIdealKernels (zeroIdeal C) where
  exists_idealKernel f :=
    ⟨Limits.kernel f, Limits.kernel.ι f,
      (isIdealKernel_zeroIdeal_iff _ _).2 ⟨Limits.kernel.condition f, ⟨Limits.kernelIsKernel f⟩⟩⟩

/-- In a pointed category with cokernels, `zeroIdeal C` has ideal cokernels given by
`cokernel.π f`. -/
instance instHasIdealCokernelsZeroIdeal [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]
    [Limits.HasCokernels C] : HasIdealCokernels (zeroIdeal C) where
  exists_idealCokernel f :=
    ⟨Limits.cokernel f, Limits.cokernel.π f,
      (isIdealCokernel_zeroIdeal_iff _ _).2
        ⟨Limits.cokernel.condition f, ⟨Limits.cokernelIsCokernel f⟩⟩⟩

/-- Every pointed category with kernels and cokernels is semiexact with respect to `zeroIdeal C`. -/
instance instIsSemiexactZeroIdeal [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]
    [Limits.HasKernels C] [Limits.HasCokernels C] : IsSemiexact (zeroIdeal C) where

/-- In a pointed category, `zeroIdeal C` has ideal kernels if and only if `C` has kernels. -/
theorem hasIdealKernels_zeroIdeal_iff [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C] :
    HasIdealKernels (zeroIdeal C) ↔ Limits.HasKernels C := by
  refine ⟨fun h ↦ ⟨fun f ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨K, k, hk⟩ := HasIdealKernels.exists_idealKernel (N := zeroIdeal C) f
  obtain ⟨w, ⟨hl⟩⟩ := (isIdealKernel_zeroIdeal_iff k f).1 hk
  exact Limits.HasLimit.mk ⟨Limits.KernelFork.ofι k w, hl⟩

/-- In a pointed category, `zeroIdeal C` has ideal cokernels if and only if `C` has cokernels. -/
theorem hasIdealCokernels_zeroIdeal_iff [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C] :
    HasIdealCokernels (zeroIdeal C) ↔ Limits.HasCokernels C := by
  refine ⟨fun h ↦ ⟨fun f ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨Q, c, hc⟩ := HasIdealCokernels.exists_idealCokernel (N := zeroIdeal C) f
  obtain ⟨w, ⟨hl⟩⟩ := (isIdealCokernel_zeroIdeal_iff f c).1 hc
  exact Limits.HasColimit.mk ⟨Limits.CokernelCofork.ofπ c w, hl⟩

/-- A pointed category `C` is semiexact with respect to `zeroIdeal C` if and only if `C` admits all
kernels and cokernels. -/
theorem isSemiexact_zeroIdeal_iff [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C] :
    IsSemiexact (zeroIdeal C) ↔ Limits.HasKernels C ∧ Limits.HasCokernels C :=
  ⟨fun h ↦ ⟨hasIdealKernels_zeroIdeal_iff.1 h.toHasIdealKernels,
      hasIdealCokernels_zeroIdeal_iff.1 h.toHasIdealCokernels⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- `intStepTwoIdeal` admits all ideal kernels on `ℤ`. -/
instance instHasIdealKernelsIntStepTwoIdeal : HasIdealKernels intStepTwoIdeal where
  exists_idealKernel {a b} f :=
    ⟨min a (b - 2), homOfLE (min_le_left a (b - 2)), isIdealKernel_min_intStepTwoIdeal f⟩

/-- `intStepTwoIdeal` admits all ideal cokernels on `ℤ`. -/
instance instHasIdealCokernelsIntStepTwoIdeal : HasIdealCokernels intStepTwoIdeal where
  exists_idealCokernel {a b} f :=
    ⟨max b (a + 2), homOfLE (le_max_left b (a + 2)), isIdealCokernel_max_intStepTwoIdeal f⟩

/-- Although `intStepTwoIdeal` is a two-sided ideal admitting all ideal kernels and cokernels,
`(ℤ, intStepTwoIdeal)` is not semiexact because `intStepTwoIdeal` is not closed. -/
theorem not_isSemiexact_intStepTwoIdeal : ¬ IsSemiexact intStepTwoIdeal :=
  fun h ↦ not_isClosedIdeal_intStepTwoIdeal h.toIsClosedIdeal

end SemiexactDefs

section ChosenKernels
variable {C : Type u} [Category.{v} C]

/-- Chosen `N`-ideal kernel object of `f : X ⟶ Y`. -/
@[expose] noncomputable def kerObj (N : MorphismProperty C) [HasIdealKernels N] {X Y : C}
    (f : X ⟶ Y) : C :=
  (HasIdealKernels.exists_idealKernel (N := N) f).choose
lemma kerObj_def (N : MorphismProperty C) [HasIdealKernels N] {X Y : C} (f : X ⟶ Y) :
    kerObj N f = (HasIdealKernels.exists_idealKernel (N := N) f).choose := rfl

/-- Chosen `N`-ideal kernel morphism `ker N f : kerObj N f ⟶ X` of `f : X ⟶ Y`. -/
@[expose] noncomputable def ker (N : MorphismProperty C) [HasIdealKernels N] {X Y : C}
    (f : X ⟶ Y) : kerObj N f ⟶ X :=
  (HasIdealKernels.exists_idealKernel (N := N) f).choose_spec.choose
lemma ker_def (N : MorphismProperty C) [HasIdealKernels N] {X Y : C} (f : X ⟶ Y) :
    ker N f = (HasIdealKernels.exists_idealKernel (N := N) f).choose_spec.choose := rfl

/-- `ker N f` is an `N`-ideal kernel of `f`. -/
theorem ker_isIdealKernel (N : MorphismProperty C) [HasIdealKernels N] {X Y : C} (f : X ⟶ Y) :
    IsIdealKernel N (ker N f) f :=
  (HasIdealKernels.exists_idealKernel (N := N) f).choose_spec.choose_spec

/-- The composite `ker N f ≫ f` belongs to `N`. -/
theorem ker_comp_mem (N : MorphismProperty C) [HasIdealKernels N] {X Y : C} (f : X ⟶ Y) :
    N (ker N f ≫ f) :=
  (ker_isIdealKernel N f).comp_mem

/-- Chosen lift of `h : W ⟶ X` satisfying `N (h ≫ f)` through `ker N f`. -/
@[expose] noncomputable def kerLift (N : MorphismProperty C) [HasIdealKernels N] {W X Y : C}
    (f : X ⟶ Y) (h : W ⟶ X) (hh : N (h ≫ f)) : W ⟶ kerObj N f :=
  (ker_isIdealKernel N f).lift h hh
lemma kerLift_def (N : MorphismProperty C) [HasIdealKernels N] {W X Y : C} (f : X ⟶ Y)
    (h : W ⟶ X) (hh : N (h ≫ f)) :
    kerLift N f h hh = (ker_isIdealKernel N f).lift h hh := rfl
@[reassoc (attr := simp)]
lemma kerLift_ker (N : MorphismProperty C) [HasIdealKernels N] {W X Y : C} (f : X ⟶ Y)
    (h : W ⟶ X) (hh : N (h ≫ f)) : kerLift N f h hh ≫ ker N f = h :=
  (ker_isIdealKernel N f).lift_comp h hh

/-- Uniqueness of morphisms into `kerObj N f` determined by composition with `ker N f`. -/
lemma eq_kerLift (N : MorphismProperty C) [HasIdealKernels N] {W X Y : C} {f : X ⟶ Y}
    {h : W ⟶ X} (hh : N (h ≫ f)) {u : W ⟶ kerObj N f} (hu : u ≫ ker N f = h) :
    u = kerLift N f h hh :=
  (ker_isIdealKernel N f).eq_lift hh hu

/-- `ker N f` belongs to `idealKernels N`. -/
lemma idealKernels_ker (N : MorphismProperty C) [HasIdealKernels N] {X Y : C} (f : X ⟶ Y) :
    idealKernels N (ker N f) :=
  IsIdealKernel.idealKernels (ker_isIdealKernel N f)

/-- `ker N f` is a monomorphism when `N` is a two-sided ideal. -/
instance instMonoKer (N : MorphismProperty C) [IsIdeal N] [HasIdealKernels N] {X Y : C}
    (f : X ⟶ Y) : Mono (ker N f) :=
  (ker_isIdealKernel N f).mono

/-- `ker N f` is an `N`-ideal monomorphism when `N` is a closed ideal. -/
lemma isIdealMono_ker (N : MorphismProperty C) [IsClosedIdeal N] [HasIdealKernels N] {X Y : C}
    (f : X ⟶ Y) : IsIdealMono N (ker N f) :=
  IsIdealKernel.isIdealMono (ker_isIdealKernel N f)

/-- Chosen `N`-ideal cokernel object of `f : X ⟶ Y`. -/
@[expose] noncomputable def cokerObj (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : C :=
  (HasIdealCokernels.exists_idealCokernel (N := N) f).choose
lemma cokerObj_def (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C} (f : X ⟶ Y) :
    cokerObj N f = (HasIdealCokernels.exists_idealCokernel (N := N) f).choose := rfl

/-- Chosen `N`-ideal cokernel morphism `coker N f : Y ⟶ cokerObj N f` of `f : X ⟶ Y`. -/
@[expose] noncomputable def coker (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : Y ⟶ cokerObj N f :=
  (HasIdealCokernels.exists_idealCokernel (N := N) f).choose_spec.choose
lemma coker_def (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C} (f : X ⟶ Y) :
    coker N f = (HasIdealCokernels.exists_idealCokernel (N := N) f).choose_spec.choose := rfl

/-- `coker N f` is an `N`-ideal cokernel of `f`. -/
theorem coker_isIdealCokernel (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : IsIdealCokernel N f (coker N f) :=
  (HasIdealCokernels.exists_idealCokernel (N := N) f).choose_spec.choose_spec

/-- The composite `f ≫ coker N f` belongs to `N`. -/
theorem comp_coker_mem (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C} (f : X ⟶ Y) :
    N (f ≫ coker N f) :=
  (coker_isIdealCokernel N f).comp_mem

/-- Chosen descent of `h : Y ⟶ W` satisfying `N (f ≫ h)` along `coker N f`. -/
@[expose] noncomputable def cokerDesc (N : MorphismProperty C) [HasIdealCokernels N] {X Y W : C}
    (f : X ⟶ Y) (h : Y ⟶ W) (hh : N (f ≫ h)) : cokerObj N f ⟶ W :=
  (coker_isIdealCokernel N f).desc h hh
lemma cokerDesc_def (N : MorphismProperty C) [HasIdealCokernels N] {X Y W : C} (f : X ⟶ Y)
    (h : Y ⟶ W) (hh : N (f ≫ h)) :
    cokerDesc N f h hh = (coker_isIdealCokernel N f).desc h hh := rfl
@[reassoc (attr := simp)]
lemma coker_cokerDesc (N : MorphismProperty C) [HasIdealCokernels N] {X Y W : C} (f : X ⟶ Y)
    (h : Y ⟶ W) (hh : N (f ≫ h)) : coker N f ≫ cokerDesc N f h hh = h :=
  (coker_isIdealCokernel N f).comp_desc h hh

/-- Uniqueness of morphisms out of `cokerObj N f` determined by precomposition with
`coker N f`. -/
lemma eq_cokerDesc (N : MorphismProperty C) [HasIdealCokernels N] {X Y W : C} {f : X ⟶ Y}
    {h : Y ⟶ W} (hh : N (f ≫ h)) {u : cokerObj N f ⟶ W} (hu : coker N f ≫ u = h) :
    u = cokerDesc N f h hh :=
  (coker_isIdealCokernel N f).eq_desc hh hu

/-- `coker N f` belongs to `idealCokernels N`. -/
lemma idealCokernels_coker (N : MorphismProperty C) [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : idealCokernels N (coker N f) :=
  IsIdealCokernel.idealCokernels (coker_isIdealCokernel N f)

/-- `coker N f` is an epimorphism when `N` is a two-sided ideal. -/
instance instEpiCoker (N : MorphismProperty C) [IsIdeal N] [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : Epi (coker N f) :=
  (coker_isIdealCokernel N f).epi

/-- `coker N f` is an `N`-ideal epimorphism when `N` is a closed ideal. -/
lemma isIdealEpi_coker (N : MorphismProperty C) [IsClosedIdeal N] [HasIdealCokernels N] {X Y : C}
    (f : X ⟶ Y) : IsIdealEpi N (coker N f) :=
  IsIdealCokernel.isIdealEpi (coker_isIdealCokernel N f)

/-- When `N` has ideal cokernels, every identity `𝟙 X` is an `N`-ideal kernel of
`coker N (𝟙 X)`. -/
instance instContainsIdentitiesIdealKernels (N : MorphismProperty C) [HasIdealCokernels N] :
    (idealKernels N).ContainsIdentities where
  id_mem X := ⟨cokerObj N (𝟙 X), coker N (𝟙 X),
    (isIdealKernel_id_left_iff _).2 (by simpa using comp_coker_mem N (𝟙 X))⟩

/-- When `N` has ideal kernels, every identity `𝟙 X` is an `N`-ideal cokernel of `ker N (𝟙 X)`. -/
instance instContainsIdentitiesIdealCokernels (N : MorphismProperty C) [HasIdealKernels N] :
    (idealCokernels N).ContainsIdentities where
  id_mem X := ⟨kerObj N (𝟙 X), ker N (𝟙 X),
    (isIdealCokernel_id_right_iff _).2 (by simpa using ker_comp_mem N (𝟙 X))⟩

/-- Every isomorphism belongs to `idealKernels N` when `N` is a two-sided ideal with ideal
cokernels. -/
theorem idealKernels_of_isIso (N : MorphismProperty C) [IsIdeal N] [HasIdealCokernels N]
    {X Y : C} (f : X ⟶ Y) [IsIso f] : idealKernels N f :=
  (idealKernels N).of_isIso f

/-- Every isomorphism belongs to `idealCokernels N` when `N` is a two-sided ideal with ideal
kernels. -/
theorem idealCokernels_of_isIso (N : MorphismProperty C) [IsIdeal N] [HasIdealKernels N]
    {X Y : C} (f : X ⟶ Y) [IsIso f] : idealCokernels N f :=
  (idealCokernels N).of_isIso f

/-- Any `N`-ideal kernel that is also an `N`-ideal epimorphism (for a two-sided ideal `N`) is an
isomorphism. -/
theorem isIso_of_idealKernels_of_isIdealEpi {N : MorphismProperty C} [IsIdeal N] {K X : C}
    {k : K ⟶ X} (hk : idealKernels N k) (he : IsIdealEpi N k) : IsIso k := by
  obtain ⟨_, g, hkg⟩ := hk
  exact hkg.mem_iff_isIso.1 (he.cancel_left hkg.comp_mem)

/-- Any `N`-ideal cokernel that is also an `N`-ideal monomorphism (for a two-sided ideal `N`) is an
isomorphism. -/
theorem isIso_of_idealCokernels_of_isIdealMono {N : MorphismProperty C} [IsIdeal N] {Y Q : C}
    {c : Y ⟶ Q} (hc : idealCokernels N c) (hm : IsIdealMono N c) : IsIso c := by
  obtain ⟨_, f, hfc⟩ := hc
  exact hfc.mem_iff_isIso.1 (hm.cancel_right hfc.comp_mem)

/-- Any `N`-ideal kernel into an `N`-trivial object is an isomorphism. -/
theorem isIso_of_idealKernels_of_mem {N : MorphismProperty C} [IsIdeal N] {K X : C}
    {k : K ⟶ X} (hk : idealKernels N k) (hX : N (𝟙 X)) : IsIso k := by
  obtain ⟨_, g, hkg⟩ := hk
  exact hkg.mem_iff_isIso.1 (by simpa using IsIdeal.postcomp hX g)

end ChosenKernels

/-! ## Equivalent characterizations of ideal monomorphisms and epimorphisms -/

section MonoEpiTFAE
variable {C : Type u} [Category.{v} C]

/-- Postcomposing with an `N`-ideal monomorphism preserves `N`-ideal kernels. -/
theorem isIdealKernel_comp_right_iff_of_isIdealMono {N : MorphismProperty C} [IsIdeal N]
    {A B : C} {f : A ⟶ B} (hf : IsIdealMono N f) {W : C} (h : W ⟶ A) {K : C} (k : K ⟶ W) :
    IsIdealKernel N k (h ≫ f) ↔ IsIdealKernel N k h := by
  have hmem : ∀ {Z : C} (u : Z ⟶ W), N (u ≫ h ≫ f) ↔ N (u ≫ h) := fun u ↦
    ⟨fun hu ↦ hf.cancel_right (by simpa [Category.assoc] using hu),
     fun hu ↦ by rw [← Category.assoc]; exact IsIdeal.postcomp hu f⟩
  simp only [isIdealKernel_iff, hmem]

/-- Precomposing with an `N`-ideal epimorphism preserves `N`-ideal cokernels. -/
theorem isIdealCokernel_comp_left_iff_of_isIdealEpi {N : MorphismProperty C} [IsIdeal N]
    {A B : C} {f : A ⟶ B} (hf : IsIdealEpi N f) {W : C} (h : B ⟶ W) {Q : C} (c : W ⟶ Q) :
    IsIdealCokernel N (f ≫ h) c ↔ IsIdealCokernel N h c := by
  have hmem : ∀ {Z : C} (u : W ⟶ Z), N ((f ≫ h) ≫ u) ↔ N (h ≫ u) := fun u ↦
    ⟨fun hu ↦ hf.cancel_left (by simpa [Category.assoc] using hu),
     fun hu ↦ by rw [Category.assoc]; exact IsIdeal.precomp f hu⟩
  simp only [isIdealCokernel_iff, hmem]

/-- A morphism `f` is an `N`-ideal monomorphism if and only if its chosen `N`-ideal kernel belongs
to `N`. -/
theorem isIdealMono_iff_ker_mem (N : MorphismProperty C) [IsIdeal N] [HasIdealKernels N]
    {A B : C} (f : A ⟶ B) : IsIdealMono N f ↔ N (ker N f) :=
  ⟨fun hf ↦ hf.cancel_right (ker_comp_mem N f),
   fun hker _ h hh ↦ by rw [← kerLift_ker N f h hh]; exact IsIdeal.precomp _ hker⟩

/-- Equivalent characterizations of an `N`-ideal monomorphism `f : A ⟶ B` via `N (ker N f)`,
invariance of `N`-ideal kernels under postcomposition with `f`, and equality of kernel subobjects
`Subobject.mk (ker N (h ≫ f)) = Subobject.mk (ker N h)`. -/
theorem isIdealMono_tfae (N : MorphismProperty C) [IsIdeal N] [HasIdealKernels N]
    {A B : C} (f : A ⟶ B) :
    List.TFAE
      [IsIdealMono N f,
       N (ker N f),
       ∀ ⦃W : C⦄ (h : W ⟶ A) ⦃K : C⦄ (k : K ⟶ W),
         IsIdealKernel N k (h ≫ f) ↔ IsIdealKernel N k h,
       ∀ ⦃W : C⦄ (h : W ⟶ A),
         Subobject.mk (ker N (h ≫ f)) = Subobject.mk (ker N h)] := by
  tfae_have 1 → 3 := fun hf _ h _ k ↦ isIdealKernel_comp_right_iff_of_isIdealMono hf h k
  tfae_have 3 → 4 := fun H _ h ↦ by
    have hk₁ : IsIdealKernel N (ker N (h ≫ f)) h :=
      (H h (ker N (h ≫ f))).1 (ker_isIdealKernel N (h ≫ f))
    exact Subobject.mk_eq_mk_of_comm _ _ (hk₁.uniqueIso (ker_isIdealKernel N h))
      (hk₁.uniqueIso_hom_comp (ker_isIdealKernel N h))
  tfae_have 4 → 2 := fun H ↦ by
    have heq := H (ker N f)
    let e := Subobject.isoOfMkEqMk (ker N (ker N f ≫ f)) (ker N (ker N f)) heq
    have hiso₁ : IsIso (ker N (ker N f ≫ f)) :=
      (ker_isIdealKernel N (ker N f ≫ f)).mem_iff_isIso.1 (ker_comp_mem N f)
    have hfac : e.inv ≫ ker N (ker N f ≫ f) = ker N (ker N f) := Subobject.ofMkLEMk_comp heq.ge
    have hiso₂ : IsIso (ker N (ker N f)) := hfac ▸ inferInstance
    exact (ker_isIdealKernel N (ker N f)).mem_iff_isIso.2 hiso₂
  tfae_have 2 → 1 := (isIdealMono_iff_ker_mem N f).2
  tfae_finish

/-- A morphism `f` is an `N`-ideal epimorphism if and only if its chosen `N`-ideal cokernel belongs
to `N`. -/
theorem isIdealEpi_iff_coker_mem (N : MorphismProperty C) [IsIdeal N] [HasIdealCokernels N]
    {A B : C} (f : A ⟶ B) : IsIdealEpi N f ↔ N (coker N f) :=
  ⟨fun hf ↦ hf.cancel_left (comp_coker_mem N f),
   fun hcoker _ h hh ↦ by rw [← coker_cokerDesc N f h hh]; exact IsIdeal.postcomp hcoker _⟩

/-- Equivalent characterizations of an `N`-ideal epimorphism `f : A ⟶ B` via `N (coker N f)`,
invariance of `N`-ideal cokernels under precomposition with `f`, and canonical quotient isomorphism
`coker N (f ≫ h) ≫ e.hom = coker N h`. -/
theorem isIdealEpi_tfae (N : MorphismProperty C) [IsIdeal N] [HasIdealCokernels N]
    {A B : C} (f : A ⟶ B) :
    List.TFAE
      [IsIdealEpi N f,
       N (coker N f),
       ∀ ⦃W : C⦄ (h : B ⟶ W) ⦃Q : C⦄ (c : W ⟶ Q),
         IsIdealCokernel N (f ≫ h) c ↔ IsIdealCokernel N h c,
       ∀ ⦃W : C⦄ (h : B ⟶ W),
         ∃ e : cokerObj N (f ≫ h) ≅ cokerObj N h,
           coker N (f ≫ h) ≫ e.hom = coker N h] := by
  tfae_have 1 → 3 := fun hf _ h _ c ↦ isIdealCokernel_comp_left_iff_of_isIdealEpi hf h c
  tfae_have 3 → 4 := fun H _ h ↦ by
    have hc₁ : IsIdealCokernel N h (coker N (f ≫ h)) :=
      (H h (coker N (f ≫ h))).1 (coker_isIdealCokernel N (f ≫ h))
    exact ⟨hc₁.uniqueIso (coker_isIdealCokernel N h),
      hc₁.comp_uniqueIso_hom (coker_isIdealCokernel N h)⟩
  tfae_have 4 → 2 := fun H ↦ by
    obtain ⟨e, he⟩ := H (coker N f)
    have hiso₁ : IsIso (coker N (f ≫ coker N f)) :=
      (coker_isIdealCokernel N (f ≫ coker N f)).mem_iff_isIso.1 (comp_coker_mem N f)
    have hiso₂ : IsIso (coker N (coker N f)) := he ▸ inferInstance
    exact (coker_isIdealCokernel N (coker N f)).mem_iff_isIso.2 hiso₂
  tfae_have 2 → 1 := (isIdealEpi_iff_coker_mem N f).2
  tfae_finish

end MonoEpiTFAE

/-! ## Images, coimages, normal decomposition, and exact morphisms -/

section NormalDecomposition
variable {C : Type u} [Category.{v} C]

/-- Choice-free normal factorization theorem: for a closed ideal `N`, any morphism `f : X ⟶ Y`
equipped with an `N`-ideal kernel `k`, an `N`-ideal cokernel `coim` of `k`, an `N`-ideal cokernel
`c` of `f`, and an `N`-ideal kernel `im` of `c` factors uniquely as `coim ≫ m ≫ im = f`. -/
theorem existsUnique_normalFactorization {N : MorphismProperty C} [IsClosedIdeal N]
    {K X Y Coim Q Im : C} {f : X ⟶ Y} {k : K ⟶ X} {coim : X ⟶ Coim} {c : Y ⟶ Q} {im : Im ⟶ Y}
    (hk : IsIdealKernel N k f) (hcoim : IsIdealCokernel N k coim)
    (hc : IsIdealCokernel N f c) (him : IsIdealKernel N im c) :
    ∃! m : Coim ⟶ Im, coim ≫ m ≫ im = f := by
  let f₁ : X ⟶ Im := him.lift f hc.comp_mem
  have hkf₁ : N (k ≫ f₁) := (IsIdealKernel.isIdealMono him).cancel_right
    (by simpa [f₁, Category.assoc] using hk.comp_mem)
  refine ⟨hcoim.desc f₁ hkf₁, ?_, fun m' hm' ↦ ?_⟩
  · dsimp only
    rw [← Category.assoc, hcoim.comp_desc, him.lift_comp]
  · dsimp only at hm'
    refine hcoim.hom_ext (him.hom_ext ?_)
    rw [Category.assoc, hm', hcoim.comp_desc, him.lift_comp]

section Semiexact
variable (N : MorphismProperty C) [IsSemiexact N]

/-- Chosen `N`-image object `kerObj N (coker N f)` of `f : X ⟶ Y` in a semiexact category. -/
@[expose] noncomputable def imObj {X Y : C} (f : X ⟶ Y) : C :=
  kerObj N (coker N f)
lemma imObj_def {X Y : C} (f : X ⟶ Y) : imObj N f = kerObj N (coker N f) := rfl

/-- Chosen `N`-image morphism `im N f : imObj N f ⟶ Y`, defined as `ker N (coker N f)`. -/
@[expose] noncomputable def im {X Y : C} (f : X ⟶ Y) : imObj N f ⟶ Y :=
  ker N (coker N f)
lemma im_def {X Y : C} (f : X ⟶ Y) : im N f = ker N (coker N f) := rfl

/-- `im N f` is an `N`-ideal kernel of `coker N f`. -/
theorem im_isIdealKernel {X Y : C} (f : X ⟶ Y) : IsIdealKernel N (im N f) (coker N f) :=
  ker_isIdealKernel N (coker N f)

/-- `im N f` belongs to `idealKernels N`. -/
lemma idealKernels_im {X Y : C} (f : X ⟶ Y) : idealKernels N (im N f) :=
  IsIdealKernel.idealKernels (im_isIdealKernel N f)

/-- `im N f` is a monomorphism. -/
instance instMonoIm {X Y : C} (f : X ⟶ Y) : Mono (im N f) :=
  (im_isIdealKernel N f).mono

/-- `im N f` is an `N`-ideal monomorphism. -/
lemma isIdealMono_im {X Y : C} (f : X ⟶ Y) : IsIdealMono N (im N f) :=
  IsIdealKernel.isIdealMono (im_isIdealKernel N f)

/-- The composite `im N f ≫ coker N f` belongs to `N`. -/
lemma im_coker_mem {X Y : C} (f : X ⟶ Y) : N (im N f ≫ coker N f) :=
  (im_isIdealKernel N f).comp_mem

/-- Chosen `N`-coimage object `cokerObj N (ker N f)` of `f : X ⟶ Y` in a semiexact category. -/
@[expose] noncomputable def coimObj {X Y : C} (f : X ⟶ Y) : C :=
  cokerObj N (ker N f)
lemma coimObj_def {X Y : C} (f : X ⟶ Y) : coimObj N f = cokerObj N (ker N f) := rfl

/-- Chosen `N`-coimage morphism `coim N f : X ⟶ coimObj N f`, defined as `coker N (ker N f)`. -/
@[expose] noncomputable def coim {X Y : C} (f : X ⟶ Y) : X ⟶ coimObj N f :=
  coker N (ker N f)
lemma coim_def {X Y : C} (f : X ⟶ Y) : coim N f = coker N (ker N f) := rfl

/-- `coim N f` is an `N`-ideal cokernel of `ker N f`. -/
theorem coim_isIdealCokernel {X Y : C} (f : X ⟶ Y) : IsIdealCokernel N (ker N f) (coim N f) :=
  coker_isIdealCokernel N (ker N f)

/-- `coim N f` belongs to `idealCokernels N`. -/
lemma idealCokernels_coim {X Y : C} (f : X ⟶ Y) : idealCokernels N (coim N f) :=
  IsIdealCokernel.idealCokernels (coim_isIdealCokernel N f)

/-- `coim N f` is an epimorphism. -/
instance instEpiCoim {X Y : C} (f : X ⟶ Y) : Epi (coim N f) :=
  (coim_isIdealCokernel N f).epi

/-- `coim N f` is an `N`-ideal epimorphism. -/
lemma isIdealEpi_coim {X Y : C} (f : X ⟶ Y) : IsIdealEpi N (coim N f) :=
  IsIdealCokernel.isIdealEpi (coim_isIdealCokernel N f)

/-- The composite `ker N f ≫ coim N f` belongs to `N`. -/
lemma ker_coim_mem {X Y : C} (f : X ⟶ Y) : N (ker N f ≫ coim N f) :=
  (coim_isIdealCokernel N f).comp_mem

/-- The unique comparison morphism `normalMor N f : coimObj N f ⟶ imObj N f` in the normal
decomposition `coim N f ≫ normalMor N f ≫ im N f = f`. -/
@[expose] noncomputable def normalMor {X Y : C} (f : X ⟶ Y) : coimObj N f ⟶ imObj N f :=
  (existsUnique_normalFactorization (ker_isIdealKernel N f) (coim_isIdealCokernel N f)
    (coker_isIdealCokernel N f) (im_isIdealKernel N f)).choose
lemma normalMor_def {X Y : C} (f : X ⟶ Y) :
    normalMor N f =
      (existsUnique_normalFactorization (ker_isIdealKernel N f) (coim_isIdealCokernel N f)
        (coker_isIdealCokernel N f) (im_isIdealKernel N f)).choose := rfl
@[reassoc (attr := simp)]
lemma coim_normalMor_im {X Y : C} (f : X ⟶ Y) : coim N f ≫ normalMor N f ≫ im N f = f :=
  (existsUnique_normalFactorization (ker_isIdealKernel N f) (coim_isIdealCokernel N f)
    (coker_isIdealCokernel N f) (im_isIdealKernel N f)).choose_spec.1
@[reassoc]
lemma coim_normalMor_comp_im {X Y : C} (f : X ⟶ Y) :
    (coim N f ≫ normalMor N f) ≫ im N f = f := by
  simp

/-- Uniqueness of `normalMor N f` in the factorization `coim N f ≫ m ≫ im N f = f`. -/
lemma eq_normalMor {X Y : C} {f : X ⟶ Y} {m : coimObj N f ⟶ imObj N f}
    (hm : coim N f ≫ m ≫ im N f = f) : m = normalMor N f :=
  (existsUnique_normalFactorization (ker_isIdealKernel N f) (coim_isIdealCokernel N f)
    (coker_isIdealCokernel N f) (im_isIdealKernel N f)).choose_spec.2 m hm

/-- A morphism `f : X ⟶ Y` in a semiexact category `(C, N)` is `N`-exact if its canonical comparison
morphism `normalMor N f : coimObj N f ⟶ imObj N f` is an isomorphism. -/
@[expose] def IsIdealExactMor {X Y : C} (f : X ⟶ Y) : Prop :=
  IsIso (normalMor N f)
lemma isIdealExactMor_def {X Y : C} (f : X ⟶ Y) : IsIdealExactMor N f = IsIso (normalMor N f) :=
  rfl
@[grind =]
lemma isIdealExactMor_iff {X Y : C} (f : X ⟶ Y) : IsIdealExactMor N f ↔ IsIso (normalMor N f) :=
  Iff.rfl

end Semiexact

/-- An `N`-exact morphism `f` has invertible `normalMor N f`. -/
lemma IsIdealExactMor.isIso_normalMor {N : MorphismProperty C} [IsSemiexact N] {X Y : C}
    {f : X ⟶ Y} (hf : IsIdealExactMor N f) : IsIso (normalMor N f) :=
  hf

/-- Choice-free characterization of `IsIdealExactMor`: for any choice of `N`-ideal kernel `k`,
coimage `coim`, cokernel `c`, image `im`, and factorization `coim ≫ m ≫ im = f`, `IsIso m` holds if
and only if `IsIdealExactMor N f`. -/
theorem isIdealExactMor_iff_of_normalFactorization {N : MorphismProperty C} [IsSemiexact N]
    {K X Y Coim Q Im : C} {f : X ⟶ Y} {k : K ⟶ X} {coim : X ⟶ Coim} {c : Y ⟶ Q} {im : Im ⟶ Y}
    {m : Coim ⟶ Im} (hk : IsIdealKernel N k f) (hcoim : IsIdealCokernel N k coim)
    (hc : IsIdealCokernel N f c) (him : IsIdealKernel N im c) (hm : coim ≫ m ≫ im = f) :
    IsIso m ↔ IsIdealExactMor N f := by
  let eK := hk.uniqueIso (ker_isIdealKernel N f)
  have hcoim' : IsIdealCokernel N k (MorphismProperty.coim N f) := by
    rw [← hk.uniqueIso_hom_comp (ker_isIdealKernel N f)]
    exact (isIdealCokernel_iso_comp_iff eK (ker N f) (MorphismProperty.coim N f)).2
      (coim_isIdealCokernel N f)
  let eCoim := hcoim.uniqueIso hcoim'
  let eQ := (coker_isIdealCokernel N f).uniqueIso hc
  have him' : IsIdealKernel N im (coker N f) := by
    refine (isIdealKernel_comp_iso_iff im (coker N f) eQ).1 ?_
    rwa [(coker_isIdealCokernel N f).comp_uniqueIso_hom hc]
  let eIm := him'.uniqueIso (im_isIdealKernel N f)
  have hnorm : eCoim.inv ≫ m ≫ eIm.hom = normalMor N f :=
    eq_normalMor N (by
      calc
        MorphismProperty.coim N f ≫ (eCoim.inv ≫ m ≫ eIm.hom) ≫ MorphismProperty.im N f
            = (MorphismProperty.coim N f ≫ eCoim.inv) ≫ m ≫
                (eIm.hom ≫ MorphismProperty.im N f) := by simp [Category.assoc]
        _ = coim ≫ m ≫ im := by
            rw [hcoim.comp_uniqueIso_inv hcoim', him'.uniqueIso_hom_comp (im_isIdealKernel N f)]
        _ = f := hm)
  rw [isIdealExactMor_iff, ← hnorm]
  exact ⟨fun _ ↦ inferInstance, fun h ↦ by
    have heq : m = eCoim.hom ≫ (eCoim.inv ≫ m ≫ eIm.hom) ≫ eIm.inv := by simp [Category.assoc]
    rw [heq]; infer_instance⟩

/-- `f.op` is `N.op`-exact in `Cᵒᵖ` if and only if `f` is `N`-exact in `C`. -/
theorem isIdealExactMor_op_iff {N : MorphismProperty C} [IsSemiexact N] {X Y : C} (f : X ⟶ Y) :
    IsIdealExactMor N.op f.op ↔ IsIdealExactMor N f := by
  have hm : (im N f).op ≫ (normalMor N f).op ≫ (coim N f).op = f.op := by
    rw [← op_comp, ← op_comp, Category.assoc, coim_normalMor_im N f]
  rw [← isIdealExactMor_iff_of_normalFactorization
    ((isIdealKernel_op_iff f (coker N f)).2 (coker_isIdealCokernel N f))
    ((isIdealCokernel_op_iff (im N f) (coker N f)).2 (im_isIdealKernel N f))
    ((isIdealCokernel_op_iff (ker N f) f).2 (ker_isIdealKernel N f))
    ((isIdealKernel_op_iff (ker N f) (coim N f)).2 (coim_isIdealCokernel N f)) hm,
    isIdealExactMor_iff]
  exact ⟨fun _ ↦ isIso_of_op (normalMor N f), fun _ ↦ inferInstance⟩

/-- Every isomorphism in a semiexact category `(C, N)` is an `N`-exact morphism. -/
theorem isIdealExactMor_of_isIso (N : MorphismProperty C) [IsSemiexact N] {X Y : C} (f : X ⟶ Y)
    [IsIso f] : IsIdealExactMor N f := by
  have hk : N (ker N f) := by simpa using IsIdeal.postcomp (ker_comp_mem N f) (inv f)
  have hc : N (coker N f) := by simpa using IsIdeal.precomp (inv f) (comp_coker_mem N f)
  exact (isIdealExactMor_iff_of_normalFactorization (m := f) (ker_isIdealKernel N f)
    ((isIdealCokernel_id_right_iff _).2 hk) (coker_isIdealCokernel N f)
    ((isIdealKernel_id_left_iff _).2 hc) (by simp)).1 inferInstance

end NormalDecomposition

/-! ## Image/coimage cancellation, structure of exact morphisms, and exactness at an object -/

section ExactStructure
variable {C : Type u} [Category.{v} C]

/-- For a two-sided ideal `N`, every `N`-ideal kernel is the `N`-ideal kernel of any of its
`N`-ideal cokernels. -/
theorem IsIdealKernel.isIdealKernel_of_isIdealCokernel {N : MorphismProperty C} [IsIdeal N]
    {K X Y Q : C} {k : K ⟶ X} {g : X ⟶ Y} {c : X ⟶ Q}
    (hk : IsIdealKernel N k g) (hc : IsIdealCokernel N k c) : IsIdealKernel N k c := by
  refine ⟨hc.comp_mem, fun W f hf ↦ hk.existsUnique_lift f ?_⟩
  rw [← hc.comp_desc g hk.comp_mem, ← Category.assoc]
  exact IsIdeal.postcomp hf (hc.desc g hk.comp_mem)

/-- For a two-sided ideal `N`, every `N`-ideal cokernel is the `N`-ideal cokernel of any of its
`N`-ideal kernels. -/
theorem IsIdealCokernel.isIdealCokernel_of_isIdealKernel {N : MorphismProperty C} [IsIdeal N]
    {X Y Q K : C} {f : X ⟶ Y} {c : Y ⟶ Q} {k : K ⟶ Y}
    (hc : IsIdealCokernel N f c) (hk : IsIdealKernel N k c) : IsIdealCokernel N k c := by
  refine ⟨hk.comp_mem, fun W h hh ↦ hc.existsUnique_desc h ?_⟩
  rw [← hk.lift_comp f hc.comp_mem, Category.assoc]
  exact IsIdeal.precomp (hk.lift f hc.comp_mem) hh

/-- Choice-free image cancellation in cokernels: if `q` is an `N`-ideal cokernel of `f` and `im` is
an `N`-ideal kernel of `q`, then `c` is an `N`-ideal cokernel of `im ≫ g` iff it is an `N`-ideal
cokernel of `f ≫ g`. -/
theorem isIdealCokernel_im_comp_iff_of_isIdealKernel {N : MorphismProperty C} [IsIdeal N]
    {X Y Z Qf Im Q : C} {f : X ⟶ Y} {q : Y ⟶ Qf} {im : Im ⟶ Y}
    (hc_f : IsIdealCokernel N f q) (him : IsIdealKernel N im q)
    (g : Y ⟶ Z) (c : Z ⟶ Q) :
    IsIdealCokernel N (im ≫ g) c ↔ IsIdealCokernel N (f ≫ g) c := by
  have hmem : ∀ {W : C} (u : Y ⟶ W), N (im ≫ u) ↔ N (f ≫ u) := fun u ↦
    ⟨fun hu ↦ by rw [← him.lift_comp f hc_f.comp_mem, Category.assoc]; exact IsIdeal.precomp _ hu,
     fun hu ↦ by
       rw [← hc_f.comp_desc u hu, ← Category.assoc]
       exact IsIdeal.postcomp him.comp_mem _⟩
  simp only [isIdealCokernel_iff, Category.assoc, hmem]

/-- Choice-free coimage cancellation in kernels: if `k₀` is an `N`-ideal kernel of `g` and `coim` is
an `N`-ideal cokernel of `k₀`, then `k` is an `N`-ideal kernel of `f ≫ coim` iff it is an `N`-ideal
kernel of `f ≫ g`. -/
theorem isIdealKernel_comp_coim_iff_of_isIdealCokernel {N : MorphismProperty C} [IsIdeal N]
    {X Y Z Kg Coim K : C} {g : Y ⟶ Z} {k₀ : Kg ⟶ Y} {coim : Y ⟶ Coim}
    (hk_g : IsIdealKernel N k₀ g) (hcoim : IsIdealCokernel N k₀ coim)
    (f : X ⟶ Y) (k : K ⟶ X) :
    IsIdealKernel N k (f ≫ coim) ↔ IsIdealKernel N k (f ≫ g) := by
  have hmem : ∀ {W : C} (u : W ⟶ Y), N (u ≫ coim) ↔ N (u ≫ g) := fun u ↦
    ⟨fun hu ↦ by
      rw [← hcoim.comp_desc g hk_g.comp_mem, ← Category.assoc]; exact IsIdeal.postcomp hu _,
     fun hu ↦ by
      rw [← hk_g.lift_comp u hu, Category.assoc]; exact IsIdeal.precomp _ hcoim.comp_mem⟩
  simp only [isIdealKernel_iff, ← Category.assoc, hmem]

section SemiexactStructure
variable (N : MorphismProperty C) [IsSemiexact N]

/-- Image cancellation on the left of `N`-ideal cokernels: `c` is an `N`-ideal cokernel of
`im N f ≫ g` if and only if `c` is an `N`-ideal cokernel of `f ≫ g`. -/
theorem isIdealCokernel_im_comp_iff {X Y Z Q : C} (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z ⟶ Q) :
    IsIdealCokernel N (im N f ≫ g) c ↔ IsIdealCokernel N (f ≫ g) c :=
  isIdealCokernel_im_comp_iff_of_isIdealKernel (coker_isIdealCokernel N f) (im_isIdealKernel N f)
    g c

/-- Coimage cancellation on the right of `N`-ideal kernels: `k` is an `N`-ideal kernel of
`f ≫ coim N g` if and only if `k` is an `N`-ideal kernel of `f ≫ g`. -/
theorem isIdealKernel_comp_coim_iff {X Y Z K : C} (f : X ⟶ Y) (g : Y ⟶ Z) (k : K ⟶ X) :
    IsIdealKernel N k (f ≫ coim N g) ↔ IsIdealKernel N k (f ≫ g) :=
  isIdealKernel_comp_coim_iff_of_isIdealCokernel (ker_isIdealKernel N g)
    (coim_isIdealCokernel N g) f k

/-- In a semiexact category, `α` belongs to `idealKernels N` iff `α` is an `N`-ideal kernel of its
chosen cokernel `coker N α`. -/
theorem idealKernels_iff_isIdealKernel_coker {A B : C} (α : A ⟶ B) :
    idealKernels N α ↔ IsIdealKernel N α (coker N α) :=
  ⟨fun ⟨_, _, hα⟩ ↦
    IsIdealKernel.isIdealKernel_of_isIdealCokernel hα (coker_isIdealCokernel N α),
   fun hα ↦ IsIdealKernel.idealKernels hα⟩

/-- In a semiexact category, `α` belongs to `idealCokernels N` iff `α` is an `N`-ideal cokernel of
its chosen kernel `ker N α`. -/
theorem idealCokernels_iff_isIdealCokernel_ker {A B : C} (α : A ⟶ B) :
    idealCokernels N α ↔ IsIdealCokernel N (ker N α) α :=
  ⟨fun ⟨_, _, hα⟩ ↦
    IsIdealCokernel.isIdealCokernel_of_isIdealKernel hα (ker_isIdealKernel N α),
   fun hα ↦ IsIdealCokernel.idealCokernels hα⟩

end SemiexactStructure

/-- Every `N`-ideal kernel in a semiexact category is an `N`-exact morphism. -/
theorem IsIdealKernel.isIdealExactMor {N : MorphismProperty C} [IsSemiexact N] {K X Y : C}
    {k : K ⟶ X} {g : X ⟶ Y} (hk : IsIdealKernel N k g) : IsIdealExactMor N k := by
  have hker : N (ker N k) := (isIdealMono_iff_ker_mem N k).1 (IsIdealKernel.isIdealMono hk)
  have hc : IsIdealKernel N k (coker N k) :=
    IsIdealKernel.isIdealKernel_of_isIdealCokernel hk (coker_isIdealCokernel N k)
  exact (isIdealExactMor_iff_of_normalFactorization (m := 𝟙 K) (ker_isIdealKernel N k)
    ((isIdealCokernel_id_right_iff _).2 hker) (coker_isIdealCokernel N k) hc (by simp)).1
    inferInstance

/-- Every morphism in `idealKernels N` is both `N`-exact and an `N`-ideal monomorphism. -/
theorem idealKernels_isIdealExactMor {N : MorphismProperty C} [IsSemiexact N] {K X : C}
    {k : K ⟶ X} (hk : idealKernels N k) : IsIdealExactMor N k ∧ IsIdealMono N k := by
  obtain ⟨_, _, hk⟩ := hk
  exact ⟨IsIdealKernel.isIdealExactMor hk, IsIdealKernel.isIdealMono hk⟩

/-- Every chosen kernel `ker N f` is an `N`-exact morphism. -/
lemma isIdealExactMor_ker (N : MorphismProperty C) [IsSemiexact N] {X Y : C} (f : X ⟶ Y) :
    IsIdealExactMor N (ker N f) :=
  IsIdealKernel.isIdealExactMor (ker_isIdealKernel N f)

/-- Every `N`-ideal cokernel in a semiexact category is an `N`-exact morphism. -/
theorem IsIdealCokernel.isIdealExactMor {N : MorphismProperty C} [IsSemiexact N] {X Y Q : C}
    {f : X ⟶ Y} {c : Y ⟶ Q} (hc : IsIdealCokernel N f c) : IsIdealExactMor N c :=
  (isIdealExactMor_op_iff c).1 (IsIdealKernel.isIdealExactMor ((isIdealKernel_op_iff f c).2 hc))

/-- Every morphism in `idealCokernels N` is both `N`-exact and an `N`-ideal epimorphism. -/
theorem idealCokernels_isIdealExactMor {N : MorphismProperty C} [IsSemiexact N] {Y Q : C}
    {c : Y ⟶ Q} (hc : idealCokernels N c) : IsIdealExactMor N c ∧ IsIdealEpi N c := by
  obtain ⟨_, _, hc⟩ := hc
  exact ⟨IsIdealCokernel.isIdealExactMor hc, IsIdealCokernel.isIdealEpi hc⟩

/-- Every chosen cokernel `coker N f` is an `N`-exact morphism. -/
lemma isIdealExactMor_coker (N : MorphismProperty C) [IsSemiexact N] {X Y : C} (f : X ⟶ Y) :
    IsIdealExactMor N (coker N f) :=
  IsIdealCokernel.isIdealExactMor (coker_isIdealCokernel N f)

/-- A morphism `α` in a semiexact category belongs to `idealKernels N` if and only if `α` is both
`N`-exact and an `N`-ideal monomorphism. -/
theorem idealKernels_iff_isIdealExactMor_and_isIdealMono (N : MorphismProperty C) [IsSemiexact N]
    {A B : C} (α : A ⟶ B) : idealKernels N α ↔ IsIdealExactMor N α ∧ IsIdealMono N α := by
  refine ⟨idealKernels_isIdealExactMor, fun ⟨hex, hmono⟩ ↦ ?_⟩
  have hiso_coim : IsIso (coim N α) :=
    (coim_isIdealCokernel N α).mem_iff_isIso.1 ((isIdealMono_iff_ker_mem N α).1 hmono)
  have hiso_norm : IsIso (normalMor N α) := hex.isIso_normalMor
  let e : A ≅ imObj N α := asIso (coim N α) ≪≫ asIso (normalMor N α)
  have he : e.hom ≫ im N α = α := by simp [e]
  have hk : IsIdealKernel N (e.hom ≫ im N α) (coker N α) :=
    (isIdealKernel_iso_comp_iff e (im N α) (coker N α)).2 (im_isIdealKernel N α)
  rw [idealKernels_iff_isIdealKernel_coker]
  rwa [he] at hk

/-- A morphism `α` in a semiexact category belongs to `idealCokernels N` if and only if `α` is
both `N`-exact and an `N`-ideal epimorphism. -/
theorem idealCokernels_iff_isIdealExactMor_and_isIdealEpi (N : MorphismProperty C) [IsSemiexact N]
    {A B : C} (α : A ⟶ B) : idealCokernels N α ↔ IsIdealExactMor N α ∧ IsIdealEpi N α := by
  rw [← idealKernels_op_iff, idealKernels_iff_isIdealExactMor_and_isIdealMono N.op,
    isIdealExactMor_op_iff, isIdealMono_op_iff]

/-- Any morphism in a semiexact category that is simultaneously an `N`-ideal kernel and an `N`-ideal
cokernel is an isomorphism. -/
theorem isIso_of_idealKernels_and_idealCokernels {N : MorphismProperty C} [IsSemiexact N] {A B : C}
    {α : A ⟶ B} (hk : idealKernels N α) (hc : idealCokernels N α) : IsIso α :=
  isIso_of_idealKernels_of_isIdealEpi hk (idealCokernels_le_idealEpis N α hc)

/-- A morphism `α` in a semiexact category is an isomorphism if and only if `α` is `N`-exact, an
`N`-ideal monomorphism, and an `N`-ideal epimorphism. -/
theorem isIso_iff_isIdealExactMor_and_mono_and_epi (N : MorphismProperty C) [IsSemiexact N]
    {A B : C} (α : A ⟶ B) : IsIso α ↔ IsIdealExactMor N α ∧ IsIdealMono N α ∧ IsIdealEpi N α :=
  ⟨fun _ ↦ ⟨isIdealExactMor_of_isIso N α, isIdealMono_of_isIso N α, isIdealEpi_of_isIso N α⟩,
   fun ⟨hex, hmono, hepi⟩ ↦ isIso_of_idealKernels_of_isIdealEpi
     ((idealKernels_iff_isIdealExactMor_and_isIdealMono N α).2 ⟨hex, hmono⟩) hepi⟩

/-- If `g` belongs to `idealCokernels N` and `h` belongs to `idealKernels N`, then `g` is an
`N`-ideal cokernel of `ker N (g ≫ h)`, `h` is an `N`-ideal kernel of `coker N (g ≫ h)`, and the
composite `g ≫ h` is `N`-exact. -/
theorem isIdealExactMor_of_idealCokernels_comp_idealKernels {N : MorphismProperty C}
    [IsSemiexact N] {X Q Y : C} {g : X ⟶ Q} {h : Q ⟶ Y}
    (hg : idealCokernels N g) (hh : idealKernels N h) :
    IsIdealExactMor N (g ≫ h) ∧
      IsIdealCokernel N (ker N (g ≫ h)) g ∧
      IsIdealKernel N h (coker N (g ≫ h)) := by
  obtain ⟨_, u, hu⟩ := hg
  obtain ⟨_, v, hv⟩ := hh
  have hk_g : IsIdealKernel N (ker N (g ≫ h)) g :=
    (isIdealKernel_comp_right_iff_of_isIdealMono (IsIdealKernel.isIdealMono hv) g
      (ker N (g ≫ h))).1 (ker_isIdealKernel N (g ≫ h))
  have hcoim_g : IsIdealCokernel N (ker N (g ≫ h)) g :=
    IsIdealCokernel.isIdealCokernel_of_isIdealKernel hu hk_g
  have hc_h : IsIdealCokernel N h (coker N (g ≫ h)) :=
    (isIdealCokernel_comp_left_iff_of_isIdealEpi (IsIdealCokernel.isIdealEpi hu) h
      (coker N (g ≫ h))).1 (coker_isIdealCokernel N (g ≫ h))
  have him_h : IsIdealKernel N h (coker N (g ≫ h)) :=
    IsIdealKernel.isIdealKernel_of_isIdealCokernel hv hc_h
  have hex : IsIdealExactMor N (g ≫ h) :=
    (isIdealExactMor_iff_of_normalFactorization (m := 𝟙 Q) (ker_isIdealKernel N (g ≫ h)) hcoim_g
      (coker_isIdealCokernel N (g ≫ h)) him_h (by simp)).1 inferInstance
  exact ⟨hex, hcoim_g, him_h⟩

section
variable (N : MorphismProperty C) [IsSemiexact N]

/-- A morphism `f : X ⟶ Y` in a semiexact category is `N`-exact if and only if it factors as an
`N`-ideal cokernel followed by an `N`-ideal kernel. -/
theorem isIdealExactMor_iff_exists_cokernel_comp_kernel {X Y : C} (f : X ⟶ Y) :
    IsIdealExactMor N f ↔
      ∃ (Q : C) (g : X ⟶ Q) (h : Q ⟶ Y),
        idealCokernels N g ∧ idealKernels N h ∧ g ≫ h = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, _, hg, hh, hgh⟩ ↦
    hgh ▸ (isIdealExactMor_of_idealCokernels_comp_idealKernels hg hh).1⟩
  have hiso : IsIso (normalMor N f) := hf.isIso_normalMor
  exact ⟨imObj N f, coim N f ≫ normalMor N f, im N f,
    RespectsIso.postcomp (idealCokernels N) (normalMor N f) (coim N f)
      (idealCokernels_coim N f),
    idealKernels_im N f, coim_normalMor_comp_im N f⟩

/-- A composable pair `(f, g)` in a semiexact category `(C, N)` is `N`-exact at the middle object if
`im N f` is an `N`-ideal kernel of `g`. -/
@[expose] def IsExactAt {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  IsIdealKernel N (im N f) g
lemma isExactAt_def {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N f g = IsIdealKernel N (im N f) g := rfl
@[grind =]
lemma isExactAt_iff {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N f g ↔ IsIdealKernel N (im N f) g := Iff.rfl

end

/-- Every `N`-exact composable pair `(f, g)` is an `N`-null sequence (`N (f ≫ g)`). -/
theorem IsExactAt.comp_mem {N : MorphismProperty C} [IsSemiexact N] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsExactAt N f g) : N (f ≫ g) := by
  rw [← coim_normalMor_comp_im N f, Category.assoc]
  exact IsIdeal.precomp (coim N f ≫ normalMor N f) (IsIdealKernel.comp_mem h)

section
variable (N : MorphismProperty C) [IsSemiexact N]

/-- `(f, g)` is `N`-exact at `Y` if and only if
`Subobject.mk (im N f) = Subobject.mk (ker N g)`. -/
theorem isExactAt_iff_subobject_im_eq_ker {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N f g ↔ Subobject.mk (im N f) = Subobject.mk (ker N g) := by
  rw [isExactAt_iff]
  refine ⟨fun h ↦ Subobject.mk_eq_mk_of_comm _ _ (h.uniqueIso (ker_isIdealKernel N g))
    (h.uniqueIso_hom_comp (ker_isIdealKernel N g)), fun h ↦ ?_⟩
  let e := Subobject.isoOfMkEqMk (im N f) (ker N g) h
  have he : e.hom ≫ ker N g = im N f := Subobject.ofMkLEMk_comp h.le
  rw [← he]
  exact (isIdealKernel_iso_comp_iff e (ker N g) g).2 (ker_isIdealKernel N g)

/-- `(f, g)` is `N`-exact at `Y` if and only if `coker N f` is an `N`-ideal cokernel of
`ker N g`. -/
theorem isExactAt_iff_isIdealCokernel_ker_coker {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N f g ↔ IsIdealCokernel N (ker N g) (coker N f) := by
  rw [isExactAt_iff]
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · let e := (ker_isIdealKernel N g).uniqueIso h
    have him_coker : IsIdealCokernel N (im N f) (coker N f) :=
      IsIdealCokernel.isIdealCokernel_of_isIdealKernel
        (coker_isIdealCokernel N f) (im_isIdealKernel N f)
    rw [← (ker_isIdealKernel N g).uniqueIso_hom_comp h]
    exact (isIdealCokernel_iso_comp_iff e (im N f) (coker N f)).2 him_coker
  · have hk' : IsIdealKernel N (ker N g) (coker N f) :=
      IsIdealKernel.isIdealKernel_of_isIdealCokernel (ker_isIdealKernel N g) hc
    let e := (im_isIdealKernel N f).uniqueIso hk'
    rw [← (im_isIdealKernel N f).uniqueIso_hom_comp hk']
    exact (isIdealKernel_iso_comp_iff e (ker N g) g).2 (ker_isIdealKernel N g)

/-- `(f, g)` is `N`-exact at `Y` if and only if `coim N g` is an `N`-ideal cokernel of `f`. -/
theorem isExactAt_iff_isIdealCokernel_coim {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N f g ↔ IsIdealCokernel N f (coim N g) := by
  rw [isExactAt_iff_isIdealCokernel_ker_coker N]
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · let e := hc.uniqueIso (coim_isIdealCokernel N g)
    rw [← hc.comp_uniqueIso_hom (coim_isIdealCokernel N g)]
    exact (isIdealCokernel_comp_iso_iff f (coker N f) e).2 (coker_isIdealCokernel N f)
  · let e := hc.uniqueIso (coker_isIdealCokernel N f)
    rw [← hc.comp_uniqueIso_hom (coker_isIdealCokernel N f)]
    exact (isIdealCokernel_comp_iso_iff (ker N g) (coim N g) e).2 (coim_isIdealCokernel N g)

end

/-- `(g.op, f.op)` is `N.op`-exact in `Cᵒᵖ` if and only if `(f, g)` is `N`-exact in `C`. -/
theorem isExactAt_op_iff {N : MorphismProperty C} [IsSemiexact N] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsExactAt N.op g.op f.op ↔ IsExactAt N f g := by
  rw [isExactAt_iff_isIdealCokernel_ker_coker N.op, isExactAt_iff_isIdealCokernel_ker_coker N]
  have hk_op : IsIdealKernel N.op (coker N f).op f.op :=
    (isIdealKernel_op_iff f (coker N f)).2 (coker_isIdealCokernel N f)
  have hc_op : IsIdealCokernel N.op g.op (ker N g).op :=
    (isIdealCokernel_op_iff (ker N g) g).2 (ker_isIdealKernel N g)
  have h1 : IsIdealCokernel N.op (ker N.op f.op) (coker N.op g.op) ↔
      IsIdealCokernel N.op (coker N f).op (ker N g).op := by
    rw [← (ker_isIdealKernel N.op f.op).uniqueIso_hom_comp hk_op,
      ← hc_op.comp_uniqueIso_hom (coker_isIdealCokernel N.op g.op),
      isIdealCokernel_iso_comp_iff, isIdealCokernel_comp_iso_iff]
  rw [h1, isIdealCokernel_op_iff]
  exact ⟨fun hk ↦ IsIdealCokernel.isIdealCokernel_of_isIdealKernel
      (coker_isIdealCokernel N f) hk,
    fun hc ↦ IsIdealKernel.isIdealKernel_of_isIdealCokernel (ker_isIdealKernel N g) hc⟩

/-- For a null morphism `n₀ : U ⟶ A` (`N n₀`), the composable pair `(n₀, f)` is `N`-exact at `A`
if and only if `f : A ⟶ B` is an `N`-ideal monomorphism. -/
theorem isExactAt_of_mem_left_iff_isIdealMono {N : MorphismProperty C} [IsSemiexact N]
    {U A B : C} {n₀ : U ⟶ A} (hn₀ : N n₀) (f : A ⟶ B) :
    IsExactAt N n₀ f ↔ IsIdealMono N f := by
  rw [isExactAt_iff_isIdealCokernel_coim N, isIdealMono_iff_ker_mem N,
    (coim_isIdealCokernel N f).mem_iff_isIso]
  exact ⟨fun hc ↦ hc.mem_iff_isIso.1 hn₀, fun hiso ↦ by
    have := hiso
    exact (isIdealCokernel_id_of_isIso_right n₀ (coim N f)).2
      ((isIdealCokernel_id_right_iff n₀).2 hn₀)⟩

/-- For a null morphism `n₁ : B ⟶ V` (`N n₁`), the composable pair `(f, n₁)` is `N`-exact at `B`
if and only if `f : A ⟶ B` is an `N`-ideal epimorphism. -/
theorem isExactAt_of_mem_right_iff_isIdealEpi {N : MorphismProperty C} [IsSemiexact N]
    {A B V : C} {n₁ : B ⟶ V} (hn₁ : N n₁) (f : A ⟶ B) :
    IsExactAt N f n₁ ↔ IsIdealEpi N f := by
  rw [isExactAt_iff, isIdealEpi_iff_coker_mem N, (im_isIdealKernel N f).mem_iff_isIso]
  exact ⟨fun hk ↦ hk.mem_iff_isIso.1 hn₁, fun hiso ↦ by
    have := hiso
    exact (isIdealKernel_id_of_isIso_left (im N f) n₁).2
      ((isIdealKernel_id_left_iff n₁).2 hn₁)⟩

end ExactStructure

/-! ## Pullbacks of ideal kernels and pushouts of ideal cokernels -/

section PullbackPushout
variable {C : Type u} [Category.{v} C]

/-- Choice-free pullback of an `N`-ideal kernel: for a two-sided ideal `N`, if `β` is an `N`-ideal
kernel of `β'` and `k` is an `N`-ideal kernel of `f ≫ β'`, then `k` and the induced lift into the
domain of `β` form a pullback square over `f` and `β`. -/
theorem IsIdealKernel.isPullback {N : MorphismProperty C} [IsIdeal N]
    {P D' C_obj D E : C} {β : C_obj ⟶ D} {β' : D ⟶ E} {f : D' ⟶ D} {k : P ⟶ D'}
    (hβ : IsIdealKernel N β β') (hk : IsIdealKernel N k (f ≫ β')) :
    IsPullback k (hβ.lift (k ≫ f) (by rw [Category.assoc]; exact hk.comp_mem)) f β := by
  have hw : k ≫ f = hβ.lift (k ≫ f) (by rw [Category.assoc]; exact hk.comp_mem) ≫ β :=
    (hβ.lift_comp _ _).symm
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ hk.lift s.fst ?_) (fun s ↦ hk.lift_comp _ _) (fun s ↦ ?_) (fun s m hm _ ↦ ?_))
  · rw [← Category.assoc, s.condition, Category.assoc]
    exact IsIdeal.precomp s.snd hβ.comp_mem
  · refine hβ.hom_ext ?_
    rw [Category.assoc, hβ.lift_comp, ← Category.assoc, hk.lift_comp, s.condition]
  · exact hk.hom_ext (by rw [hk.lift_comp, hm])

/-- Choice-free pushout of an `N`-ideal cokernel: for a two-sided ideal `N`, if `α` is an `N`-ideal
cokernel of `α'` and `q` is an `N`-ideal cokernel of `α' ≫ g`, then the induced descent from the
codomain of `α` and `q` form a pushout square under `α` and `g`. -/
theorem IsIdealCokernel.isPushout {N : MorphismProperty C} [IsIdeal N]
    {A' A B C_obj P : C} {α' : A' ⟶ A} {α : A ⟶ B} {g : A ⟶ C_obj} {q : C_obj ⟶ P}
    (hα : IsIdealCokernel N α' α) (hc : IsIdealCokernel N (α' ≫ g) q) :
    IsPushout α g (hα.desc (g ≫ q) (by rw [← Category.assoc]; exact hc.comp_mem)) q := by
  have hw : α ≫ hα.desc (g ≫ q) (by rw [← Category.assoc]; exact hc.comp_mem) = g ≫ q :=
    hα.comp_desc _ _
  refine IsPushout.of_isColimit (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ hc.desc s.inr ?_) (fun s ↦ ?_) (fun s ↦ hc.comp_desc _ _) (fun s m _ hm ↦ ?_))
  · rw [Category.assoc, ← s.condition, ← Category.assoc]
    exact IsIdeal.postcomp hα.comp_mem s.inl
  · refine hα.hom_ext ?_
    rw [← Category.assoc, hα.comp_desc, Category.assoc, hc.comp_desc, s.condition]
  · exact hc.hom_ext (by rw [hc.comp_desc, hm])

section SemiexactPullbackPushout
variable {N : MorphismProperty C} [IsSemiexact N]

/-- In a semiexact category `(C, N)`, the pullback of any `β` in `idealKernels N` along an arbitrary
morphism `f` is explicitly given by `ker N (f ≫ coker N β)`. -/
theorem isPullback_ker_comp_coker {D' C_obj D : C} {β : C_obj ⟶ D}
    (hβ : idealKernels N β) (f : D' ⟶ D) :
    IsPullback (ker N (f ≫ coker N β))
      (((idealKernels_iff_isIdealKernel_coker N β).1 hβ).lift
        (ker N (f ≫ coker N β) ≫ f)
        (by rw [Category.assoc]; exact ker_comp_mem N (f ≫ coker N β)))
      f β :=
  IsIdealKernel.isPullback ((idealKernels_iff_isIdealKernel_coker N β).1 hβ)
    (ker_isIdealKernel N (f ≫ coker N β))

/-- In a semiexact category `(C, N)`, every morphism in `idealKernels N` admits a pullback along any
morphism `f`, and the pulled-back leg again belongs to `idealKernels N`. -/
theorem exists_isPullback_of_idealKernels {D' C_obj D : C} {β : C_obj ⟶ D}
    (hβ : idealKernels N β) (f : D' ⟶ D) :
    ∃ (P : C) (fst : P ⟶ D') (snd : P ⟶ C_obj),
      idealKernels N fst ∧ IsPullback fst snd f β :=
  ⟨kerObj N (f ≫ coker N β), ker N (f ≫ coker N β), _,
    idealKernels_ker N (f ≫ coker N β), isPullback_ker_comp_coker hβ f⟩

/-- In a semiexact category `(C, N)`, `idealKernels N` is stable under arbitrary pullback
squares. -/
theorem idealKernels_of_isPullback {P D' C_obj D : C} {fst : P ⟶ D'} {snd : P ⟶ C_obj}
    {f : D' ⟶ D} {β : C_obj ⟶ D} (hP : IsPullback fst snd f β) (hβ : idealKernels N β) :
    idealKernels N fst := by
  have hP₀ := isPullback_ker_comp_coker hβ f
  rw [← hP.isoIsPullback_hom_fst D' C_obj hP₀]
  exact RespectsIso.precomp (idealKernels N) (hP.isoIsPullback D' C_obj hP₀).hom _
    (idealKernels_ker N (f ≫ coker N β))

/-- In a semiexact category `(C, N)`, the pushout of any `α` in `idealCokernels N` along an
arbitrary morphism `g` is explicitly given by `coker N (ker N α ≫ g)`. -/
theorem isPushout_coker_ker_comp {A B C_obj : C} {α : A ⟶ B}
    (hα : idealCokernels N α) (g : A ⟶ C_obj) :
    IsPushout α g
      (((idealCokernels_iff_isIdealCokernel_ker N α).1 hα).desc
        (g ≫ coker N (ker N α ≫ g))
        (by rw [← Category.assoc]; exact comp_coker_mem N (ker N α ≫ g)))
      (coker N (ker N α ≫ g)) :=
  IsIdealCokernel.isPushout ((idealCokernels_iff_isIdealCokernel_ker N α).1 hα)
    (coker_isIdealCokernel N (ker N α ≫ g))

/-- In a semiexact category `(C, N)`, every morphism in `idealCokernels N` admits a pushout along
any morphism `g`, and the pushed-out leg again belongs to `idealCokernels N`. -/
theorem exists_isPushout_of_idealCokernels {A B C_obj : C} {α : A ⟶ B}
    (hα : idealCokernels N α) (g : A ⟶ C_obj) :
    ∃ (P : C) (inl : B ⟶ P) (inr : C_obj ⟶ P),
      idealCokernels N inr ∧ IsPushout α g inl inr :=
  ⟨cokerObj N (ker N α ≫ g), _, coker N (ker N α ≫ g),
    idealCokernels_coker N (ker N α ≫ g), isPushout_coker_ker_comp hα g⟩

/-- In a semiexact category `(C, N)`, `idealCokernels N` is stable under arbitrary pushout
squares. -/
theorem idealCokernels_of_isPushout {A B C_obj P : C} {α : A ⟶ B} {g : A ⟶ C_obj}
    {inl : B ⟶ P} {inr : C_obj ⟶ P} (hP : IsPushout α g inl inr) (hα : idealCokernels N α) :
    idealCokernels N inr := by
  have hP₀ := isPushout_coker_ker_comp hα g
  rw [← hP₀.inr_isoIsPushout_hom B C_obj hP]
  exact RespectsIso.postcomp (idealCokernels N) (hP₀.isoIsPushout B C_obj hP).hom _
    (idealCokernels_coker N (ker N α ≫ g))

end SemiexactPullbackPushout

end PullbackPushout

end MorphismProperty

end PaperLib.CategoryTheory
