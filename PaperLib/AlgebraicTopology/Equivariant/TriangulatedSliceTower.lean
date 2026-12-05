module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Witness

/-!
# Triangulated Slice Filtrations, Slice Towers, and Finite Tower Recognition

Domain-agnostic `ℤ`-indexed slice filtrations, functorial slice localization towers, single-slice
collapses, and finite slice tower recognition on pretriangulated categories:
1. Antitone `ℤ`-indexed slice filtrations `IsSliceFiltration τ`, slice predicates `IsSliceGE`,
   `IsSliceLE`, and `IsSlice`, slice functors `sliceFunctor`, and distinguished triangles
   `sliceFiberTriangle` under positive suspension stability `IsStableUnderShiftBy (1 : ℤ)`.
2. Localization and vanishing criteria (`isSliceLE_iff_isIso_η`, `isSliceGE_iff_isZero_loc`,
   `isSlice_sliceFunctor`, `isSlice_iff_iso_sliceFunctor`), single-slice tower collapse, and
   asymmetric Hom-orthogonality of slice layers.
3. Hill–Hopkins–Ravenel finite slice tower recognition (`FiniteSliceTower`, `locIsoTop`,
   `locIsoSection`, `locIsoSectionAt`, `locIsoSectionSucc`, `isZero_loc_of_lt_bottom`,
   `sliceIsoFiber`, `sliceIsoBottom`, `isZero_slice_of_forall_ne`) and `[Nontrivial]` three-stage
   witnesses on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.

## Main declarations

- `CategoryTheory.IsSliceFiltration`, `CategoryTheory.IsSliceGE`, `CategoryTheory.IsSliceLE`,
  `CategoryTheory.IsSlice`, `CategoryTheory.isSliceLE_iff_isIso_η`,
  `CategoryTheory.isSliceGE_iff_isZero_loc`.
- `CategoryTheory.sliceFunctor`, `CategoryTheory.sliceTransition`,
  `CategoryTheory.sliceFiberTriangle`, `CategoryTheory.isSlice_sliceFunctor`,
  `CategoryTheory.isSlice_iff_iso_sliceFunctor`.
- `CategoryTheory.FiniteSliceTower` and its recognition API (`locIsoTop`, `locIsoSection`,
  `locIsoSectionAt`, `locIsoSectionSucc`, `isZero_loc_of_lt_bottom`, `sliceIsoFiber`,
  `sliceIsoBottom`, `isZero_slice_of_forall_ne`).
- `CategoryTheory.tripleFiltrationProp`,
  `CategoryTheory.instIsSliceFiltrationTripleFiltrationProp`,
  `CategoryTheory.tripleSliceLocalization`, `CategoryTheory.tripleFiniteSliceTower`,
  `CategoryTheory.periodicTripleFiniteSliceTower_slices_not_isZero`,
  `CategoryTheory.periodicTriple_unit_not_isSlice`,
  `CategoryTheory.periodicTriple_isSliceGE_and_not_isSliceLE`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits MonoidalCategory Pretriangulated Triangulated ZeroObject
universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Antitone `ℤ`-Indexed Slice Filtrations and Slice Connectivity -/

/-- A `ℤ`-indexed family `τ : ℤ → ObjectProperty C` on a pretriangulated category `C` is a *slice
filtration* if it is antitone (`τ (n + 1) ≤ τ n`) and each stage $\tau_{\ge n}$ is an
isomorphism-closed subcategory containing zero objects and closed under positive suspension
`X ↦ X⟦1⟧` and extensions in distinguished triangles. -/
class IsSliceFiltration {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (τ : ℤ → ObjectProperty C) : Prop where
  /-- Each stage `τ n` contains a zero object. -/
  containsZero : ∀ n : ℤ, (τ n).ContainsZero := by infer_instance
  /-- Each stage `τ n` is stable under positive suspension `shiftFunctor C (1 : ℤ)`. -/
  isStableUnderShiftOne : ∀ n : ℤ, (τ n).IsStableUnderShiftBy (1 : ℤ) := by infer_instance
  /-- Each stage `τ n` is closed under extensions in distinguished triangles. -/
  isTriangulatedClosed₂ : ∀ n : ℤ, (τ n).IsTriangulatedClosed₂ := by infer_instance
  /-- Each stage `τ n` is closed under isomorphisms in `C`. -/
  isClosedUnderIsomorphisms : ∀ n : ℤ, (τ n).IsClosedUnderIsomorphisms := by infer_instance
  /-- Antitonicity $\tau_{\ge m} \subseteq \tau_{\ge n}$ for `n ≤ m`. -/
  antitone : Antitone τ

attribute [instance] IsSliceFiltration.containsZero IsSliceFiltration.isStableUnderShiftOne
  IsSliceFiltration.isTriangulatedClosed₂ IsSliceFiltration.isClosedUnderIsomorphisms

section BasicSlicePredicates
variable {C : Type u} [Category.{v} C]
/-- An object `X : C` is *slice `≥ n`* (`X ≥ n`) for `τ : ℤ → ObjectProperty C` if `τ n X` holds. -/
def IsSliceGE (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) : Prop := τ n X

@[simp, grind =] lemma isSliceGE_iff (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) :
    IsSliceGE τ n X ↔ τ n X := Iff.rfl

lemma isSliceGE_def (τ : ℤ → ObjectProperty C) (n : ℤ) : IsSliceGE τ n = τ n := rfl

/-- Downward monotonicity of `IsSliceGE`: `IsSliceGE τ b X` and `a ≤ b` imply `IsSliceGE τ a X`. -/
theorem IsSliceGE.mono {τ : ℤ → ObjectProperty C} (hτ : Antitone τ) {a b : ℤ} {X : C}
    (hX : IsSliceGE τ b X) (hab : a ≤ b) : IsSliceGE τ a X := hτ hab X hX

/-- Isomorphism invariance of `IsSliceGE` when `τ n` is closed under isomorphisms. -/
theorem IsSliceGE.of_iso {τ : ℤ → ObjectProperty C} {n : ℤ} [(τ n).IsClosedUnderIsomorphisms]
    {X Y : C} (hX : IsSliceGE τ n X) (e : X ≅ Y) : IsSliceGE τ n Y := (τ n).prop_of_iso e hX

/-- Isomorphism equivalence for `IsSliceGE` when `τ n` is closed under isomorphisms. -/
theorem isSliceGE_congr {τ : ℤ → ObjectProperty C} {n : ℤ} [(τ n).IsClosedUnderIsomorphisms]
    {X Y : C} (e : X ≅ Y) : IsSliceGE τ n X ↔ IsSliceGE τ n Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every zero object satisfies `IsSliceGE τ n` when `τ n` contains zero and is iso-closed. -/
theorem IsSliceGE.of_isZero {τ : ℤ → ObjectProperty C} (n : ℤ) [(τ n).ContainsZero]
    [(τ n).IsClosedUnderIsomorphisms] {X : C} (hX : IsZero X) : IsSliceGE τ n X :=
  (τ n).prop_of_isZero hX

section ZeroMorphisms
variable [HasZeroMorphisms C]
/-- An object `X : C` is *slice `≤ n`* (`X ≤ n`) for `τ : ℤ → ObjectProperty C` if every morphism
from `τ (n + 1)` into `X` vanishes (`(τ (n + 1)).rightOrthogonal X`). -/
def IsSliceLE (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) : Prop := (τ (n + 1)).rightOrthogonal X

@[simp, grind =] lemma isSliceLE_iff (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) :
    IsSliceLE τ n X ↔ (τ (n + 1)).rightOrthogonal X := Iff.rfl

lemma isSliceLE_def (τ : ℤ → ObjectProperty C) (n : ℤ) :
    IsSliceLE τ n = (τ (n + 1)).rightOrthogonal := rfl

/-- An object `X : C` is an *`n`-slice* for `τ : ℤ → ObjectProperty C` if both `IsSliceGE τ n X`
(`X ≥ n`) and `IsSliceLE τ n X` (`X ≤ n`) hold. -/
def IsSlice (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) : Prop :=
  IsSliceGE τ n X ∧ IsSliceLE τ n X

@[simp, grind =] lemma isSlice_iff (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) :
    IsSlice τ n X ↔ τ n X ∧ (τ (n + 1)).rightOrthogonal X := Iff.rfl

lemma isSlice_def (τ : ℤ → ObjectProperty C) (n : ℤ) (X : C) :
    IsSlice τ n X = (IsSliceGE τ n X ∧ IsSliceLE τ n X) := rfl

/-- Upward monotonicity of `IsSliceLE`: `IsSliceLE τ a X` and `a ≤ b` imply `IsSliceLE τ b X`. -/
theorem IsSliceLE.mono {τ : ℤ → ObjectProperty C} (hτ : Antitone τ) {a b : ℤ} {X : C}
    (hX : IsSliceLE τ a X) (hab : a ≤ b) : IsSliceLE τ b X :=
  ObjectProperty.antitone_rightOrthogonal (hτ (Int.add_le_add_right hab 1)) X hX

/-- Isomorphism invariance of `IsSliceLE`. -/
theorem IsSliceLE.of_iso {τ : ℤ → ObjectProperty C} {n : ℤ} {X Y : C} (hX : IsSliceLE τ n X)
    (e : X ≅ Y) : IsSliceLE τ n Y := (τ (n + 1)).rightOrthogonal.prop_of_iso e hX

/-- Isomorphism equivalence for `IsSliceLE`. -/
theorem isSliceLE_congr {τ : ℤ → ObjectProperty C} {n : ℤ} {X Y : C} (e : X ≅ Y) :
    IsSliceLE τ n X ↔ IsSliceLE τ n Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Isomorphism invariance of `IsSlice` when `τ n` is closed under isomorphisms. -/
theorem IsSlice.of_iso {τ : ℤ → ObjectProperty C} {n : ℤ} [(τ n).IsClosedUnderIsomorphisms]
    {X Y : C} (hX : IsSlice τ n X) (e : X ≅ Y) : IsSlice τ n Y := ⟨hX.1.of_iso e, hX.2.of_iso e⟩

/-- Isomorphism equivalence for `IsSlice` when `τ n` is closed under isomorphisms. -/
theorem isSlice_congr {τ : ℤ → ObjectProperty C} {n : ℤ} [(τ n).IsClosedUnderIsomorphisms]
    {X Y : C} (e : X ≅ Y) : IsSlice τ n X ↔ IsSlice τ n Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every zero object satisfies `IsSliceLE τ n`. -/
theorem IsSliceLE.of_isZero {τ : ℤ → ObjectProperty C} (n : ℤ) {X : C} (hX : IsZero X) :
    IsSliceLE τ n X := fun _ f _ ↦ hX.eq_of_tgt f 0

/-- Every zero object is an `n`-slice for every `n : ℤ`. -/
theorem IsSlice.of_isZero {τ : ℤ → ObjectProperty C} (n : ℤ) [(τ n).ContainsZero]
    [(τ n).IsClosedUnderIsomorphisms] {X : C} (hX : IsZero X) : IsSlice τ n X :=
  ⟨IsSliceGE.of_isZero n hX, IsSliceLE.of_isZero n hX⟩

/-- Unshifted Hom-orthogonality: if `IsSliceGE τ a X`, `IsSliceLE τ b Y`, and `b < a`, then every
morphism `f : X ⟶ Y` vanishes. -/
theorem eq_zero_of_isSliceGE_of_isSliceLE_hom {τ : ℤ → ObjectProperty C} (hτ : Antitone τ)
    {a b : ℤ} (hba : b < a) {X Y : C} (hX : IsSliceGE τ a X) (hY : IsSliceLE τ b Y)
    (f : X ⟶ Y) : f = 0 := hY f (hX.mono hτ (Int.add_one_le_iff.mpr hba))

/-- Any object simultaneously `≥ a` and `≤ b` for `b < a` is a zero object. -/
theorem isZero_of_isSliceGE_of_isSliceLE {τ : ℤ → ObjectProperty C} (hτ : Antitone τ) {a b : ℤ}
    (hba : b < a) {X : C} (hge : IsSliceGE τ a X) (hle : IsSliceLE τ b X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (eq_zero_of_isSliceGE_of_isSliceLE_hom hτ hba hge hle (𝟙 X))

/-- Distinct slice degrees are mutually disjoint on nonzero objects: if `IsSlice τ m X`,
`IsSlice τ n X`, and `m ≠ n`, then `IsZero X`. -/
theorem isZero_of_isSlice_of_ne {τ : ℤ → ObjectProperty C} (hτ : Antitone τ) {m n : ℤ}
    (hmn : m ≠ n) {X : C} (hm : IsSlice τ m X) (hn : IsSlice τ n X) : IsZero X :=
  (lt_or_gt_of_ne hmn).elim (fun hlt ↦ isZero_of_isSliceGE_of_isSliceLE hτ hlt hn.1 hm.2)
    (fun hgt ↦ isZero_of_isSliceGE_of_isSliceLE hτ hgt hm.1 hn.2)
end ZeroMorphisms
end BasicSlicePredicates

section TriangulatedSliceClosure
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {τ : ℤ → ObjectProperty C}
/-- Desuspension closure of `IsSliceLE τ n` when `τ (n + 1)` is stable under `X ↦ X⟦1⟧`. -/
theorem IsSliceLE.shift_neg_one {n : ℤ} [(τ (n + 1)).IsStableUnderShiftBy (1 : ℤ)] {X : C}
    (hX : IsSliceLE τ n X) : IsSliceLE τ n (X⟦(-1 : ℤ)⟧) := fun A f hA ↦ by
  have h0 : (shiftFunctor C (1 : ℤ)).map f ≫ (shiftEquiv C (1 : ℤ)).counitIso.hom.app X = 0 :=
    hX _ ((τ (n + 1)).le_shift (1 : ℤ) A hA)
  have h1 : (shiftFunctor C (1 : ℤ)).map f = 0 :=
    (cancel_mono ((shiftEquiv C (1 : ℤ)).counitIso.hom.app X)).mp (h0.trans Limits.zero_comp.symm)
  exact (shiftFunctor C (1 : ℤ)).map_injective (h1.trans (Functor.map_zero _ _ _).symm)
variable [HasZeroObject C] [Pretriangulated C]
/-- Extension closure of `IsSliceLE τ n` across distinguished triangles `F ⟶ E ⟶ B ⟶ F⟦1⟧`. -/
theorem IsSliceLE.ext_of_distTriang {n : ℤ} {F E B : C} {f : F ⟶ E} {g : E ⟶ B}
    {h : B ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (hF : IsSliceLE τ n F) (hB : IsSliceLE τ n B) : IsSliceLE τ n E :=
  (τ (n + 1)).rightOrthogonal.ext_of_isTriangulatedClosed₂ _ hT hF hB

/-- Fiber closure of `IsSliceLE τ n` across distinguished triangles `F ⟶ E ⟶ B ⟶ F⟦1⟧`. -/
theorem IsSliceLE.fiber_of_distTriang {n : ℤ} [(τ (n + 1)).IsStableUnderShiftBy (1 : ℤ)]
    {F E B : C} {f : F ⟶ E} {g : E ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hE : IsSliceLE τ n E) (hB : IsSliceLE τ n B) :
    IsSliceLE τ n F :=
  IsSliceLE.ext_of_distTriang (inv_rot_of_distTriang _ hT) hB.shift_neg_one hE

/-- Extension closure of `IsSlice τ n` across distinguished triangles `F ⟶ E ⟶ B ⟶ F⟦1⟧`. -/
theorem IsSlice.ext_of_distTriang {n : ℤ} [(τ n).IsTriangulatedClosed₂]
    [(τ n).IsClosedUnderIsomorphisms] {F E B : C} {f : F ⟶ E} {g : E ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hF : IsSlice τ n F) (hB : IsSlice τ n B) :
    IsSlice τ n E :=
  ⟨(τ n).ext_of_isTriangulatedClosed₂ _ hT hF.1 hB.1, IsSliceLE.ext_of_distTriang hT hF.2 hB.2⟩

/-- Full `ℤ`-shifted orthogonality between `IsSliceGE τ a X` and `IsSliceLE τ b Y` (`b < a`) when
every stage `τ n` is a `ℤ`-triangulated subcategory. -/
theorem eq_zero_of_isSliceGE_of_isSliceLE [∀ n, (τ n).IsTriangulated] (hτ : Antitone τ)
    {a b : ℤ} (hba : b < a) {X Y : C} (hX : IsSliceGE τ a X) (hY : IsSliceLE τ b Y)
    (s : ℤ) (f : X ⟶ Y⟦s⟧) : f = 0 :=
  (τ (b + 1)).rightOrthogonal.le_shift s Y hY f (hX.mono hτ (Int.add_one_le_iff.mpr hba))
end TriangulatedSliceClosure

/-! ### 2. Functorial Slice Towers, Slice Functors, and Single-Slice Collapse -/

section PositiveShiftLocalizationHelpers
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- Contravariant Hom-bijection across a distinguished triangle whose fiber lies in a
`+1`-shift-stable class `Q`. -/
theorem bijective_precomp_of_distTriang_of_mem {Q : ObjectProperty C}
    [Q.IsStableUnderShiftBy (1 : ℤ)] {F E B Z : C} {f : F ⟶ E} {g : E ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hF : Q F) (hZ : Q.rightOrthogonal Z) :
    Function.Bijective (fun k : B ⟶ Z ↦ g ≫ k) := by
  refine ⟨fun k₁ k₂ (hk : g ≫ k₁ = g ≫ k₂) ↦ ?_, fun u ↦ ?_⟩
  · suffices ∀ k : B ⟶ Z, g ≫ k = 0 → k = 0 from
      sub_eq_zero.mp (this (k₁ - k₂) (by rw [Preadditive.comp_sub, hk, sub_self]))
    intro k hk₀
    obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hT) k hk₀
    have hv0 : (v : F⟦(1 : ℤ)⟧ ⟶ Z) = 0 := hZ v (Q.le_shift (1 : ℤ) F hF)
    exact hv.trans ((congrArg (h ≫ ·) hv0).trans Limits.comp_zero)
  · obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT u (hZ _ hF)
    exact ⟨k, hk.symm⟩

/-- Universal Hom-bijection for `L : BousfieldLocalization Q` under `+1`-shift stability of `Q`. -/
theorem BousfieldLocalization.bijective_precomp_η_of_shiftOne {Q : ObjectProperty C}
    [Q.IsStableUnderShiftBy (1 : ℤ)] (L : BousfieldLocalization Q) (X : C) {Z : C}
    (hZ : Q.rightOrthogonal Z) :
    Function.Bijective (fun g : L.loc.obj X ⟶ Z ↦ L.η.app X ≫ g) :=
  bijective_precomp_of_distTriang_of_mem (L.distinguished X) (L.coloc_mem X) hZ

/-- Uniqueness of morphisms out of `L.loc.obj X` into `Q.rightOrthogonal` under `+1`-shift
stability of `Q`. -/
theorem BousfieldLocalization.eq_of_η_comp_of_shiftOne {Q : ObjectProperty C}
    [Q.IsStableUnderShiftBy (1 : ℤ)] (L : BousfieldLocalization Q) {X Z : C}
    (hZ : Q.rightOrthogonal Z) {g₁ g₂ : L.loc.obj X ⟶ Z}
    (hg : L.η.app X ≫ g₁ = L.η.app X ≫ g₂) : g₁ = g₂ :=
  (L.bijective_precomp_η_of_shiftOne X hZ).1 hg

/-- Isomorphism between fibers of distinguished triangles induced by compatible isomorphisms on
their second and third vertices. -/
noncomputable def Pretriangulated.isoFiberOfIso₂₃ {T₁ T₂ : Triangle C} (hT₁ : T₁ ∈ distTriang C)
    (hT₂ : T₂ ∈ distTriang C) (e₂ : T₁.obj₂ ≅ T₂.obj₂) (e₃ : T₁.obj₃ ≅ T₂.obj₃)
    (comm : T₁.mor₂ ≫ e₃.hom = e₂.hom ≫ T₂.mor₂) : T₁.obj₁ ≅ T₂.obj₁ :=
  (shiftEquiv C (1 : ℤ)).unitIso.app T₁.obj₁ ≪≫
    (shiftFunctor C (-1 : ℤ)).mapIso (Triangle.π₃.mapIso
      (isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ hT₁) (rot_of_distTriang _ hT₂) e₂ e₃ comm)) ≪≫
    (shiftEquiv C (1 : ℤ)).unitIso.symm.app T₂.obj₁
end PositiveShiftLocalizationHelpers

section SliceTowerBasic
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {τ : ℤ → ObjectProperty C} (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
/-- Every stage-`n` localization `(P n).loc.obj X` satisfies `IsSliceLE τ n`. -/
theorem isSliceLE_loc (n : ℤ) (X : C) : IsSliceLE τ n ((P n).loc.obj X) := (P n).loc_mem X

/-- Every stage-`n` colocalization `(P n).coloc.obj X` satisfies `IsSliceGE τ (n + 1)`. -/
theorem isSliceGE_coloc (n : ℤ) (X : C) : IsSliceGE τ (n + 1) ((P n).coloc.obj X) :=
  (P n).coloc_mem X

/-- The *`n`-th slice functor* $P^n_n : C \to C$, defined as
`BousfieldLocalization.monochromaticFunctor (P n) (P (n - 1)) = (P n).loc ⋙ (P (n - 1)).coloc`
computing the fiber of $P^n X \to P^{n-1} X$. -/
def sliceFunctor (n : ℤ) : C ⥤ C :=
  BousfieldLocalization.monochromaticFunctor (P n) (P (n - 1))

lemma sliceFunctor_def (n : ℤ) :
    sliceFunctor P n = BousfieldLocalization.monochromaticFunctor (P n) (P (n - 1)) := rfl

@[simp, grind =] lemma sliceFunctor_obj (n : ℤ) (X : C) :
    (sliceFunctor P n).obj X = (P (n - 1)).coloc.obj ((P n).loc.obj X) := rfl

@[simp, grind =] lemma sliceFunctor_map (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    (sliceFunctor P n).map f = (P (n - 1)).coloc.map ((P n).loc.map f) := rfl
end SliceTowerBasic

section SliceTowerShiftOne
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {τ : ℤ → ObjectProperty C} [∀ n, (τ n).IsStableUnderShiftBy (1 : ℤ)]
  (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
/-- **Slice-`≤ n` localization criterion**: `X ≤ n` (`IsSliceLE τ n X`) holds if and only if the
slice localization unit `(P n).η.app X : X ⟶ (P n).loc.obj X` is an isomorphism. -/
theorem isSliceLE_iff_isIso_η (n : ℤ) (X : C) :
    IsSliceLE τ n X ↔ IsIso ((P n).η.app X) := by
  refine ⟨fun hX ↦ ?_, fun h ↦ IsSliceLE.of_iso (isSliceLE_loc P n X) (@asIso _ _ _ _ _ h).symm⟩
  obtain ⟨r, hr : (P n).η.app X ≫ r = 𝟙 X⟩ :=
    ((P n).bijective_precomp_η_of_shiftOne X hX).2 (𝟙 X)
  have hr' : r ≫ (P n).η.app X = 𝟙 ((P n).loc.obj X) :=
    (P n).eq_of_η_comp_of_shiftOne ((P n).loc_mem X)
      (by rw [← Category.assoc, hr]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨r, hr, hr'⟩

/-- `X ≤ n` (`IsSliceLE τ n X`) holds iff `(P n).coloc.obj X` is a zero object. -/
theorem isSliceLE_iff_isZero_coloc (n : ℤ) (X : C) :
    IsSliceLE τ n X ↔ IsZero ((P n).coloc.obj X) :=
  (isSliceLE_iff_isIso_η P n X).trans ((P n).isZero_coloc_iff_isIso_η X).symm

/-- If `IsSliceLE τ b X` and `b ≤ m`, then `(P m).η.app X` is an isomorphism. -/
theorem isIso_η_of_isSliceLE (hτ : Antitone τ) {b m : ℤ} (hbm : b ≤ m) {X : C}
    (hX : IsSliceLE τ b X) : IsIso ((P m).η.app X) :=
  (isSliceLE_iff_isIso_η P m X).mp (hX.mono hτ hbm)

/-- Canonical isomorphism `(P m).loc.obj X ≅ X` when `IsSliceLE τ b X` and `b ≤ m`. -/
noncomputable def locIsoSelfOfIsSliceLE (hτ : Antitone τ) {b m : ℤ} (hbm : b ≤ m) {X : C}
    (hX : IsSliceLE τ b X) : (P m).loc.obj X ≅ X :=
  (@asIso _ _ _ _ ((P m).η.app X) (isIso_η_of_isSliceLE P hτ hbm hX)).symm

@[simp, grind =] lemma locIsoSelfOfIsSliceLE_inv (hτ : Antitone τ) {b m : ℤ} (hbm : b ≤ m) {X : C}
    (hX : IsSliceLE τ b X) : (locIsoSelfOfIsSliceLE P hτ hbm hX).inv = (P m).η.app X := rfl

@[simp, reassoc, grind =] lemma η_comp_locIsoSelfOfIsSliceLE_hom (hτ : Antitone τ) {b m : ℤ}
    (hbm : b ≤ m) {X : C} (hX : IsSliceLE τ b X) :
    (P m).η.app X ≫ (locIsoSelfOfIsSliceLE P hτ hbm hX).hom = 𝟙 X :=
  (locIsoSelfOfIsSliceLE P hτ hbm hX).inv_hom_id

/-- Transition morphism `(P m).loc.obj X ⟶ (P k).loc.obj X` ($P^m X \to P^k X$) for `k ≤ m`. -/
noncomputable def sliceTransition (hτ : Antitone τ) {k m : ℤ} (hkm : k ≤ m) (X : C) :
    (P m).loc.obj X ⟶ (P k).loc.obj X :=
  (((P m).bijective_precomp_η_of_shiftOne X ((isSliceLE_loc P k X).mono hτ hkm)).2
    ((P k).η.app X)).choose

lemma sliceTransition_def (hτ : Antitone τ) {k m : ℤ} (hkm : k ≤ m) (X : C) :
    sliceTransition P hτ hkm X =
      (((P m).bijective_precomp_η_of_shiftOne X ((isSliceLE_loc P k X).mono hτ hkm)).2
        ((P k).η.app X)).choose := rfl

@[simp, reassoc, grind =] theorem η_comp_sliceTransition (hτ : Antitone τ) {k m : ℤ} (hkm : k ≤ m)
    (X : C) : (P m).η.app X ≫ sliceTransition P hτ hkm X = (P k).η.app X :=
  (((P m).bijective_precomp_η_of_shiftOne X ((isSliceLE_loc P k X).mono hτ hkm)).2
    ((P k).η.app X)).choose_spec

/-- Uniqueness of `sliceTransition P hτ hkm X` from compatibility with the units `η`. -/
theorem eq_sliceTransition_of_η_comp {hτ : Antitone τ} {k m : ℤ} {hkm : k ≤ m} {X : C}
    {g : (P m).loc.obj X ⟶ (P k).loc.obj X} (hg : (P m).η.app X ≫ g = (P k).η.app X) :
    g = sliceTransition P hτ hkm X :=
  (P m).eq_of_η_comp_of_shiftOne ((isSliceLE_loc P k X).mono hτ hkm)
    (hg.trans (η_comp_sliceTransition P hτ hkm X).symm)

@[simp, grind =] theorem sliceTransition_self (hτ : Antitone τ) (m : ℤ) (X : C) :
    sliceTransition P hτ (le_refl m) X = 𝟙 ((P m).loc.obj X) :=
  (eq_sliceTransition_of_η_comp P (Category.comp_id _)).symm

/-- Cocycle composition law for `sliceTransition` across `j ≤ k ≤ m`. -/
@[reassoc] theorem sliceTransition_comp (hτ : Antitone τ) {j k m : ℤ} (hjk : j ≤ k) (hkm : k ≤ m)
    (X : C) : sliceTransition P hτ hkm X ≫ sliceTransition P hτ hjk X =
      sliceTransition P hτ (hjk.trans hkm) X :=
  eq_sliceTransition_of_η_comp P
    (by rw [← Category.assoc, η_comp_sliceTransition, η_comp_sliceTransition])

/-- Naturality of `sliceTransition` with respect to morphisms `f : X ⟶ Y`. -/
@[reassoc] theorem sliceTransition_naturality (hτ : Antitone τ) {k m : ℤ} (hkm : k ≤ m) {X Y : C}
    (f : X ⟶ Y) :
    (P m).loc.map f ≫ sliceTransition P hτ hkm Y =
      sliceTransition P hτ hkm X ≫ (P k).loc.map f := by
  apply (P m).eq_of_η_comp_of_shiftOne ((isSliceLE_loc P k Y).mono hτ hkm)
  have hnat_m : f ≫ (P m).η.app Y = (P m).η.app X ≫ (P m).loc.map f := (P m).η.naturality f
  have hnat_k : f ≫ (P k).η.app Y = (P k).η.app X ≫ (P k).loc.map f := (P k).η.naturality f
  rw [← Category.assoc, ← hnat_m, Category.assoc, η_comp_sliceTransition, hnat_k,
    ← Category.assoc, η_comp_sliceTransition]

/-- **Fundamental fiber-step isomorphism lemma**: if `F ⟶ E ⟶ B ⟶ F⟦1⟧` is a distinguished triangle
in `C` whose fiber satisfies `IsSliceGE τ d F` ($F \ge d$), then for every `m < d` the localization
functor `(P m).loc` sends `g : E ⟶ B` to an isomorphism `(P m).loc.obj E ≅ (P m).loc.obj B`. -/
theorem isIso_loc_map_of_distTriang_of_isSliceGE (hτ : Antitone τ) {d m : ℤ} (hmd : m < d)
    {F E B : C} {f : F ⟶ E} {g : E ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hF : IsSliceGE τ d F) :
    IsIso ((P m).loc.map g) := by
  have hFm : τ (m + 1) F := hF.mono hτ (Int.add_one_le_iff.mpr hmd)
  have hnat : g ≫ (P m).η.app B = (P m).η.app E ≫ (P m).loc.map g := (P m).η.naturality g
  have hinj : ∀ {Z : C}, (τ (m + 1)).rightOrthogonal Z →
      ∀ {k₁ k₂ : (P m).loc.obj B ⟶ Z}, (P m).loc.map g ≫ k₁ = (P m).loc.map g ≫ k₂ → k₁ = k₂ := by
    intro Z hZ k₁ k₂ hk
    have hk' : g ≫ (P m).η.app B ≫ k₁ = g ≫ (P m).η.app B ≫ k₂ := by
      rw [← Category.assoc, hnat, Category.assoc, hk, ← Category.assoc, ← hnat, Category.assoc]
    exact (P m).eq_of_η_comp_of_shiftOne hZ
      ((bijective_precomp_of_distTriang_of_mem hT hFm hZ).1 hk')
  obtain ⟨v, hv : g ≫ v = (P m).η.app E⟩ :=
    (bijective_precomp_of_distTriang_of_mem hT hFm ((P m).loc_mem E)).2 ((P m).η.app E)
  obtain ⟨r, hr : (P m).η.app B ≫ r = v⟩ :=
    ((P m).bijective_precomp_η_of_shiftOne B ((P m).loc_mem E)).2 v
  have hr₁ : (P m).loc.map g ≫ r = 𝟙 ((P m).loc.obj E) :=
    (P m).eq_of_η_comp_of_shiftOne ((P m).loc_mem E)
      (by rw [← Category.assoc, ← hnat, Category.assoc, hr, hv, Category.comp_id])
  have hr₂ : r ≫ (P m).loc.map g = 𝟙 ((P m).loc.obj B) :=
    hinj ((P m).loc_mem B)
      (by rw [← Category.assoc, hr₁]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  exact ⟨r, hr₁, hr₂⟩

/-- Bundled isomorphism `(P m).loc.obj E ≅ (P m).loc.obj B` induced by `(P m).loc.map g` when
`F ⟶ E ⟶ B ⟶ F⟦1⟧` is distinguished and `IsSliceGE τ d F` with `m < d`. -/
@[simps! hom]
noncomputable def locMapIsoOfDistTriangOfIsSliceGE (hτ : Antitone τ) {d m : ℤ} (hmd : m < d)
    {F E B : C} {f : F ⟶ E} {g : E ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hF : IsSliceGE τ d F) :
    (P m).loc.obj E ≅ (P m).loc.obj B :=
  @asIso _ _ _ _ ((P m).loc.map g) (isIso_loc_map_of_distTriang_of_isSliceGE P hτ hmd hT hF)

/-- Nested localization coherence `(P (n - 1)).loc.obj X ≅ (P (n - 1)).loc.obj ((P n).loc.obj X)`.
-/
@[simps! hom]
noncomputable def locCompLocSliceIso (hτ : Antitone τ) (n : ℤ) (X : C) :
    (P (n - 1)).loc.obj X ≅ (P (n - 1)).loc.obj ((P n).loc.obj X) :=
  locMapIsoOfDistTriangOfIsSliceGE P hτ (by omega : n - 1 < n + 1) ((P n).distinguished X)
    ((P n).coloc_mem X)

private lemma transition_comp_locCompLocSliceIso_hom (hτ : Antitone τ) (n : ℤ) (X : C) :
    sliceTransition P hτ (sub_one_lt n).le X ≫ (locCompLocSliceIso P hτ n X).hom =
      (P (n - 1)).η.app ((P n).loc.obj X) := by
  apply (P n).eq_of_η_comp_of_shiftOne
    ((isSliceLE_loc P (n - 1) ((P n).loc.obj X)).mono hτ (sub_one_lt n).le)
  have hnat : (P n).η.app X ≫ (P (n - 1)).η.app ((P n).loc.obj X) =
      (P (n - 1)).η.app X ≫ (P (n - 1)).loc.map ((P n).η.app X) :=
    (P (n - 1)).η.naturality ((P n).η.app X)
  rw [← Category.assoc, η_comp_sliceTransition, locCompLocSliceIso_hom, hnat]

/-- The *slice fiber triangle* $P^n_n X \to P^n X \to P^{n-1} X \to \Sigma P^n_n X$. -/
@[simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
noncomputable def sliceFiberTriangle (hτ : Antitone τ) (n : ℤ) (X : C) : Triangle C :=
  Triangle.mk ((P (n - 1)).ε.app ((P n).loc.obj X)) (sliceTransition P hτ (sub_one_lt n).le X)
    ((locCompLocSliceIso P hτ n X).hom ≫ (P (n - 1)).δ.app ((P n).loc.obj X))

/-- The slice fiber triangle is distinguished in `C` for every `n : ℤ` and `X : C`. -/
theorem sliceFiberTriangle_distinguished (hτ : Antitone τ) (n : ℤ) (X : C) :
    sliceFiberTriangle P hτ n X ∈ distTriang C := by
  refine isomorphic_distinguished _ ((P (n - 1)).distinguished ((P n).loc.obj X)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (locCompLocSliceIso P hτ n X)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((transition_comp_locCompLocSliceIso_hom P hτ n X).trans (Category.id_comp _).symm) ?_)
  dsimp [sliceFiberTriangle]; rw [Functor.map_id, Category.comp_id]

/-- Equivalence: `IsZero ((sliceFunctor P m).obj X)` holds iff the one-step slice transition
`P^m X ⟶ P^{m-1} X` is an isomorphism. -/
theorem isZero_sliceFunctor_iff_isIso_transition (hτ : Antitone τ) (m : ℤ) (X : C) :
    IsZero ((sliceFunctor P m).obj X) ↔ IsIso (sliceTransition P hτ (sub_one_lt m).le X) :=
  Triangle.isZero₁_iff_isIso₂ _ (sliceFiberTriangle_distinguished P hτ m X)

/-- Vanishing of `sliceFunctor P m` when `P^m X ⟶ P^{m-1} X` is an isomorphism. -/
theorem isZero_sliceFunctor_of_isIso_transition (hτ : Antitone τ) (m : ℤ) {X : C}
    (hiso : IsIso (sliceTransition P hτ (sub_one_lt m).le X)) :
    IsZero ((sliceFunctor P m).obj X) :=
  (isZero_sliceFunctor_iff_isIso_transition P hτ m X).mpr hiso

/-- Vanishing of `(sliceFunctor P m).obj X` whenever `(P m).loc.obj X` is a zero object. -/
theorem isZero_sliceFunctor_of_isZero_loc (m : ℤ) {X : C} (h0 : IsZero ((P m).loc.obj X)) :
    IsZero ((sliceFunctor P m).obj X) :=
  (isSliceLE_iff_isZero_coloc P (m - 1) ((P m).loc.obj X)).mp (IsSliceLE.of_isZero (m - 1) h0)

/-- **Slice property of the slice functor**: for every `n : ℤ` and `X : C`, the `n`-th slice
`(sliceFunctor P n).obj X` is an `n`-slice (`IsSlice τ n ((sliceFunctor P n).obj X)`). -/
theorem isSlice_sliceFunctor (hτ : Antitone τ) (n : ℤ) (X : C) :
    IsSlice τ n ((sliceFunctor P n).obj X) := by
  refine ⟨?_, IsSliceLE.fiber_of_distTriang (sliceFiberTriangle_distinguished P hτ n X)
    (isSliceLE_loc P n X) ((isSliceLE_loc P (n - 1) X).mono hτ (sub_one_lt n).le)⟩
  have hmem : τ (n - 1 + 1) ((sliceFunctor P n).obj X) := (P (n - 1)).coloc_mem ((P n).loc.obj X)
  rwa [sub_add_cancel] at hmem

/-- **Unshifted Hom-orthogonality of slices**: for `m < n`, every morphism from an `n`-slice of `X`
to an `m`-slice of `Y` vanishes. -/
theorem sliceFunctor_hom_eq_zero_of_lt (hτ : Antitone τ) {m n : ℤ} (hmn : m < n) (X Y : C)
    (f : (sliceFunctor P n).obj X ⟶ (sliceFunctor P m).obj Y) : f = 0 :=
  eq_zero_of_isSliceGE_of_isSliceLE_hom hτ hmn (isSlice_sliceFunctor P hτ n X).1
    (isSlice_sliceFunctor P hτ m Y).2 f

/-- **Full `ℤ`-shifted Hom-orthogonality of slices** when every stage `τ k` is `ℤ`-triangulated. -/
theorem sliceFunctor_shift_hom_eq_zero_of_lt [∀ k, (τ k).IsTriangulated] (hτ : Antitone τ)
    {m n : ℤ} (hmn : m < n) (X Y : C) (s : ℤ)
    (f : (sliceFunctor P n).obj X ⟶ ((sliceFunctor P m).obj Y)⟦s⟧) : f = 0 :=
  eq_zero_of_isSliceGE_of_isSliceLE hτ hmn (isSlice_sliceFunctor P hτ n X).1
    (isSlice_sliceFunctor P hτ m Y).2 s f

/-- Any distinguished triangle `F ⟶ (P m).loc.obj X ⟶ (P (m - 1)).loc.obj X ⟶ F⟦1⟧` whose second
map is `sliceTransition` identifies `F` with `(sliceFunctor P m).obj X`. -/
noncomputable def isoSliceFunctorOfFiberTriangle (hτ : Antitone τ) (m : ℤ) {X F : C}
    (ι : F ⟶ (P m).loc.obj X) (δ : (P (m - 1)).loc.obj X ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ι (sliceTransition P hτ (sub_one_lt m).le X) δ ∈ distTriang C) :
    (sliceFunctor P m).obj X ≅ F :=
  isoFiberOfIso₂₃ (sliceFiberTriangle_distinguished P hτ m X) hT (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
end SliceTowerShiftOne

section SliceTowerIsoClosed
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {τ : ℤ → ObjectProperty C} [∀ n, (τ n).IsStableUnderShiftBy (1 : ℤ)]
  [∀ n, (τ n).IsClosedUnderIsomorphisms] (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
/-- **Slice-`≥ n + 1` vanishing criterion**: `X ≥ n + 1` (`IsSliceGE τ (n + 1) X`) holds if and
only if the `n`-th slice section `(P n).loc.obj X` ($P^n X$) is a zero object. -/
theorem isSliceGE_iff_isZero_loc (n : ℤ) (X : C) :
    IsSliceGE τ (n + 1) X ↔ IsZero ((P n).loc.obj X) := by
  refine ⟨fun hX ↦ ?_, fun h0 ↦ ?_⟩
  · have hη : (P n).η.app X = 0 := (P n).loc_mem X ((P n).η.app X) hX
    exact (IsZero.iff_id_eq_zero _).mpr ((P n).eq_of_η_comp_of_shiftOne ((P n).loc_mem X)
      (by rw [hη, Limits.zero_comp, Limits.zero_comp]))
  · have hε : IsIso ((P n).ε.app X) := ((P n).isZero_loc_iff_isIso_ε X).mp h0
    exact (isSliceGE_coloc P n X).of_iso (@asIso _ _ _ _ ((P n).ε.app X) hε)

/-- Equivalent shifted form: `IsSliceGE τ n X` holds iff `IsZero ((P (n - 1)).loc.obj X)`. -/
theorem isSliceGE_iff_isZero_loc_sub_one (n : ℤ) (X : C) :
    IsSliceGE τ n X ↔ IsZero ((P (n - 1)).loc.obj X) := by
  simpa only [isSliceGE_iff, sub_add_cancel] using isSliceGE_iff_isZero_loc P (n - 1) X

/-- `IsSliceGE τ (n + 1) X` holds iff `(P n).ε.app X : (P n).coloc.obj X ⟶ X` is an isomorphism. -/
theorem isSliceGE_iff_isIso_ε (n : ℤ) (X : C) :
    IsSliceGE τ (n + 1) X ↔ IsIso ((P n).ε.app X) :=
  (isSliceGE_iff_isZero_loc P n X).trans ((P n).isZero_loc_iff_isIso_ε X)

/-- If `IsSliceGE τ a X` and `m < a`, then `(P m).loc.obj X` is a zero object. -/
theorem isZero_loc_of_isSliceGE (hτ : Antitone τ) {a m : ℤ} (hma : m < a) {X : C}
    (hX : IsSliceGE τ a X) : IsZero ((P m).loc.obj X) :=
  (isSliceGE_iff_isZero_loc P m X).mp (hX.mono hτ (Int.add_one_le_iff.mpr hma))

/-- **Self-slice isomorphism**: if `IsSlice τ n X`, then `(sliceFunctor P n).obj X ≅ X`. -/
noncomputable def sliceFunctorIsoSelfOfIsSlice (hτ : Antitone τ) {n : ℤ} {X : C}
    (hX : IsSlice τ n X) : (sliceFunctor P n).obj X ≅ X := by
  have h0 : IsZero ((P (n - 1)).loc.obj X) := (isSliceGE_iff_isZero_loc_sub_one P n X).mp hX.1
  have hε : IsIso ((P (n - 1)).ε.app X) := ((P (n - 1)).isZero_loc_iff_isIso_ε X).mp h0
  exact (P (n - 1)).coloc.mapIso (locIsoSelfOfIsSliceLE P hτ (le_refl n) hX.2) ≪≫
    @asIso _ _ _ _ ((P (n - 1)).ε.app X) hε

/-- **Collapse of the slice tower of a single `n`-slice**: if `IsSlice τ n X`, then
`IsZero ((sliceFunctor P m).obj X)` for every `m ≠ n`. -/
theorem isZero_sliceFunctor_of_isSlice_of_ne (hτ : Antitone τ) {n m : ℤ} {X : C}
    (hX : IsSlice τ n X) (hmn : m ≠ n) : IsZero ((sliceFunctor P m).obj X) := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact isZero_sliceFunctor_of_isZero_loc P m (isZero_loc_of_isSliceGE P hτ hlt hX.1)
  · have : IsIso ((P m).η.app X) := isIso_η_of_isSliceLE P hτ hgt.le hX.2
    have : IsIso ((P (m - 1)).η.app X) :=
      isIso_η_of_isSliceLE P hτ (Int.le_sub_one_of_lt hgt) hX.2
    exact isZero_sliceFunctor_of_isIso_transition P hτ m
      (IsIso.of_isIso_fac_left (η_comp_sliceTransition P hτ (sub_one_lt m).le X))

/-- **Characterization of `n`-slices via the `n`-th slice functor**: `X` is an `n`-slice
(`IsSlice τ n X`) if and only if `X` is isomorphic to `(sliceFunctor P n).obj X`. -/
theorem isSlice_iff_iso_sliceFunctor (hτ : Antitone τ) (n : ℤ) (X : C) :
    IsSlice τ n X ↔ Nonempty ((sliceFunctor P n).obj X ≅ X) :=
  ⟨fun hX ↦ ⟨sliceFunctorIsoSelfOfIsSlice P hτ hX⟩,
    fun ⟨e⟩ ↦ (isSlice_sliceFunctor P hτ n X).of_iso e⟩
end SliceTowerIsoClosed

/-! ### 3. Two-Step Bounds and Finite Slice Tower Recognition -/

section FiniteSliceTowerSection
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {τ : ℤ → ObjectProperty C}
/-- In a two-step distinguished triangle `F ⟶ X ⟶ B ⟶ F⟦1⟧` where `F` is a `d₁`-slice, `B` is a
`d₀`-slice, and `d₀ < d₁`, the middle object `X` satisfies `IsSliceLE τ d₁ X`. -/
theorem isSliceLE_of_twoStep_distTriang (hτ : Antitone τ) {d₁ d₀ : ℤ} (hd : d₀ < d₁)
    {F X B : C} {f : F ⟶ X} {g : X ⟶ B} {h : B ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hF : IsSlice τ d₁ F) (hB : IsSlice τ d₀ B) :
    IsSliceLE τ d₁ X :=
  IsSliceLE.ext_of_distTriang hT hF.2 (hB.2.mono hτ hd.le)

/-- A *finite slice tower* of length `r : ℕ` for an object `X : C` with respect to `τ` consists of
strictly decreasing slice degrees `deg : Fin (r + 1) → ℤ` ($d_0 > d_1 > \dots > d_r$), tower
sections `sectionObj : Fin (r + 1) → C` ($E_0, \dots, E_r$) with `topIso : E_0 ≅ X`, distinguished
fiber triangles `fiberObj i ⟶ sectionObj i.castSucc ⟶ sectionObj i.succ ⟶ fiberObj i⟦1⟧` for
`i : Fin r` whose fibers `fiberObj i` are `deg i.castSucc`-slices, and a bottom section
`sectionObj (Fin.last r)` that is a `deg (Fin.last r)`-slice. -/
structure FiniteSliceTower (τ : ℤ → ObjectProperty C) (X : C) (r : ℕ) where
  /-- Strictly decreasing sequence of slice degrees $d_0 > d_1 > \dots > d_r$. -/
  deg : Fin (r + 1) → ℤ
  /-- Strict antitonicity $i < j \implies d_j < d_i$ of the slice degrees. -/
  deg_strictAnti : StrictAnti deg
  /-- Tower section objects $E_0, E_1, \dots, E_r$ in `C`. -/
  sectionObj : Fin (r + 1) → C
  /-- Identification $E_0 \cong X$ of the top tower section with `X`. -/
  topIso : sectionObj 0 ≅ X
  /-- Fiber objects $F_0, \dots, F_{r-1}$ of each tower step. -/
  fiberObj : Fin r → C
  /-- Tower transition morphisms $g_i : E_i \to E_{i+1}$ for `0 ≤ i < r`. -/
  stepMap : ∀ i : Fin r, sectionObj i.castSucc ⟶ sectionObj i.succ
  /-- Fiber inclusion morphisms $\iota_i : F_i \to E_i$ for `0 ≤ i < r`. -/
  fiberIn : ∀ i : Fin r, fiberObj i ⟶ sectionObj i.castSucc
  /-- Connecting morphisms $\delta_i : E_{i+1} \to F_i[1]$ for `0 ≤ i < r`. -/
  fiberConn : ∀ i : Fin r, sectionObj i.succ ⟶ (fiberObj i)⟦(1 : ℤ)⟧
  /-- Each step `F_i ⟶ E_i ⟶ E_{i+1} ⟶ F_i⟦1⟧` is a distinguished triangle in `C`. -/
  step_distinguished :
    ∀ i : Fin r, Triangle.mk (fiberIn i) (stepMap i) (fiberConn i) ∈ distTriang C
  /-- Each step fiber `F_i` is a `d_i`-slice (`IsSlice τ (deg i.castSucc) (fiberObj i)`). -/
  isSlice_fiber : ∀ i : Fin r, IsSlice τ (deg i.castSucc) (fiberObj i)
  /-- The bottom section $E_r$ is a $d_r$-slice. -/
  isSlice_bottom : IsSlice τ (deg (Fin.last r)) (sectionObj (Fin.last r))

namespace FiniteSliceTower
section Structural
variable {X : C} {r : ℕ} (T : FiniteSliceTower τ X r)
/-- Monotonicity `deg j ≤ deg i` for `i ≤ j` in a `FiniteSliceTower`. -/
lemma deg_antitone : Antitone T.deg := T.deg_strictAnti.antitone

/-- Strict inequality `deg i.succ < deg i.castSucc` at step `i : Fin r`. -/
lemma deg_succ_lt (i : Fin r) : T.deg i.succ < T.deg i.castSucc :=
  T.deg_strictAnti i.castSucc_lt_succ

/-- Prefix composite morphism `X ⟶ T.sectionObj s` ($X \cong E_0 \to E_1 \to \dots \to E_s$). -/
noncomputable def prefixMap : ∀ s : Fin (r + 1), X ⟶ T.sectionObj s :=
  Fin.induction T.topIso.inv (fun i prev ↦ prev ≫ T.stepMap i)

@[simp, grind =] lemma prefixMap_zero : T.prefixMap 0 = T.topIso.inv := rfl

@[simp, reassoc, grind =] lemma prefixMap_succ (i : Fin r) :
    T.prefixMap i.succ = T.prefixMap i.castSucc ≫ T.stepMap i := rfl

/-- **Upward slice-`≤` bound along a finite slice tower**: every section `E_s` satisfies
`IsSliceLE τ (T.deg s) (T.sectionObj s)`. -/
theorem isSliceLE_sectionObj (hτ : Antitone τ) :
    ∀ s : Fin (r + 1), IsSliceLE τ (T.deg s) (T.sectionObj s) :=
  Fin.reverseInduction T.isSlice_bottom.2 fun i ih ↦
    IsSliceLE.ext_of_distTriang (T.step_distinguished i) (T.isSlice_fiber i).2
      (ih.mono hτ (T.deg_succ_lt i).le)

/-- Consequently, `X` itself satisfies `IsSliceLE τ (T.deg 0) X` ($X \le d_0$). -/
theorem isSliceLE_top (hτ : Antitone τ) : IsSliceLE τ (T.deg 0) X :=
  (T.isSliceLE_sectionObj hτ 0).of_iso T.topIso

/-- If `m < T.deg i.castSucc` whenever `i.succ = s`, then `m < T.deg j.castSucc` for all
`j.castSucc < s`. -/
lemma forall_lt_deg_of_upper {s : Fin (r + 1)} {m : ℤ}
    (hup : ∀ i : Fin r, i.succ = s → m < T.deg i.castSucc) :
    ∀ j : Fin r, j.castSucc < s → m < T.deg j.castSucc := by
  intro j hj
  cases s using Fin.cases with
  | zero => exact absurd hj (Fin.not_lt_zero _)
  | succ k =>
    exact (hup k rfl).trans_le
      (T.deg_antitone (Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_lt_succ hj)))

private lemma outside_deg_dichotomy {m : ℤ} (hm : ∀ s : Fin (r + 1), m ≠ T.deg s) :
    T.deg 0 < m ∨ m < T.deg (Fin.last r) ∨
      ∃ i : Fin r, T.deg i.succ < m ∧ m < T.deg i.castSucc := by
  by_cases htop : T.deg 0 < m
  · exact Or.inl htop
  · by_cases hbot : m < T.deg (Fin.last r)
    · exact Or.inr (Or.inl hbot)
    · refine Or.inr (Or.inr ?_)
      have htop_lt : m < T.deg 0 := lt_of_le_of_ne (not_lt.mp htop) (hm 0)
      have hbot_lt : T.deg (Fin.last r) < m :=
        lt_of_le_of_ne (not_lt.mp hbot) (hm (Fin.last r)).symm
      suffices ∀ s : Fin (r + 1), T.deg s < m →
          ∃ i : Fin r, T.deg i.succ < m ∧ m < T.deg i.castSucc from this (Fin.last r) hbot_lt
      refine Fin.induction (fun h0 ↦ absurd h0 (not_lt.mpr htop_lt.le)) (fun i ih hs ↦ ?_)
      by_cases hi : m < T.deg i.castSucc
      · exact ⟨i, hs, hi⟩
      · exact ih (lt_of_le_of_ne (not_lt.mp hi) (hm i.castSucc).symm)
end Structural

section SectionRecognition
variable [∀ n, (τ n).IsStableUnderShiftBy (1 : ℤ)] {X : C} {r : ℕ} (T : FiniteSliceTower τ X r)
/-- **Prefix localization isomorphism**: for any `s : Fin (r + 1)` and `m : ℤ` such that every
strictly earlier degree (`j.castSucc < s`) satisfies `m < T.deg j.castSucc`, `(P m).loc` sends
`T.prefixMap s : X ⟶ T.sectionObj s` to an isomorphism. -/
theorem isIso_loc_map_prefixMap (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ) :
    ∀ (s : Fin (r + 1)) {m : ℤ},
      (∀ i : Fin r, i.castSucc < s → m < T.deg i.castSucc) →
      IsIso ((P m).loc.map (T.prefixMap s)) := by
  refine Fin.induction (fun {m} _ ↦ by rw [prefixMap_zero]; infer_instance) (fun i ih {m} hm ↦ ?_)
  rw [prefixMap_succ, Functor.map_comp]
  have : IsIso ((P m).loc.map (T.prefixMap i.castSucc)) :=
    ih (fun j hj ↦ hm j (hj.trans i.castSucc_lt_succ))
  have : IsIso ((P m).loc.map (T.stepMap i)) :=
    isIso_loc_map_of_distTriang_of_isSliceGE P hτ (hm i i.castSucc_lt_succ)
      (T.step_distinguished i) (T.isSlice_fiber i).1
  exact IsIso.comp_isIso

/-- Bundled isomorphism `(P m).loc.obj X ≅ (P m).loc.obj (T.sectionObj s)` induced by
`(P m).loc.map (T.prefixMap s)` when `m` lies strictly below all fiber degrees above `s`. -/
@[simps! hom]
noncomputable def locPrefixIso (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (s : Fin (r + 1)) {m : ℤ} (hm : ∀ i : Fin r, i.castSucc < s → m < T.deg i.castSucc) :
    (P m).loc.obj X ≅ (P m).loc.obj (T.sectionObj s) :=
  @asIso _ _ _ _ ((P m).loc.map (T.prefixMap s)) (T.isIso_loc_map_prefixMap P hτ s hm)

/-- **Finite slice tower recognition — Top section**: for all `m ≥ T.deg 0` ($m \ge d_0$),
`(P m).loc.obj X ≅ X`. -/
noncomputable def locIsoTop (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    {m : ℤ} (hm : T.deg 0 ≤ m) : (P m).loc.obj X ≅ X :=
  locIsoSelfOfIsSliceLE P hτ hm (T.isSliceLE_top hτ)

lemma locIsoTop_def (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    {m : ℤ} (hm : T.deg 0 ≤ m) :
    T.locIsoTop P hτ hm = locIsoSelfOfIsSliceLE P hτ hm (T.isSliceLE_top hτ) := rfl

@[simp, grind =] lemma locIsoTop_inv (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) {m : ℤ} (hm : T.deg 0 ≤ m) :
    (T.locIsoTop P hτ hm).inv = (P m).η.app X := rfl

/-- **Finite slice tower recognition — Intermediate section**: for any `s : Fin (r + 1)` and any
`m : ℤ` with `T.deg s ≤ m` and `m < T.deg i.castSucc` whenever `i.succ = s` (i.e.,
$d_s \le m < d_{s-1}$, with no upper bound when $s = 0$), `(P m).loc.obj X ≅ T.sectionObj s`. -/
noncomputable def locIsoSection (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (s : Fin (r + 1)) {m : ℤ} (hlo : T.deg s ≤ m)
    (hhi : ∀ i : Fin r, i.succ = s → m < T.deg i.castSucc) :
    (P m).loc.obj X ≅ T.sectionObj s :=
  T.locPrefixIso P hτ s (T.forall_lt_deg_of_upper hhi) ≪≫
    locIsoSelfOfIsSliceLE P hτ hlo (T.isSliceLE_sectionObj hτ s)

lemma locIsoSection_def (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (s : Fin (r + 1)) {m : ℤ} (hlo : T.deg s ≤ m)
    (hhi : ∀ i : Fin r, i.succ = s → m < T.deg i.castSucc) :
    T.locIsoSection P hτ s hlo hhi =
      T.locPrefixIso P hτ s (T.forall_lt_deg_of_upper hhi) ≪≫
        locIsoSelfOfIsSliceLE P hτ hlo (T.isSliceLE_sectionObj hτ s) := rfl

/-- Specialization of `locIsoSection` right at degree `m = T.deg s`:
`(P (T.deg s)).loc.obj X ≅ T.sectionObj s`. -/
noncomputable def locIsoSectionAt (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (s : Fin (r + 1)) : (P (T.deg s)).loc.obj X ≅ T.sectionObj s :=
  T.locIsoSection P hτ s (le_refl _) (fun _ hj ↦ hj ▸ T.deg_succ_lt _)

lemma locIsoSectionAt_def (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (s : Fin (r + 1)) :
    T.locIsoSectionAt P hτ s =
      T.locIsoSection P hτ s (le_refl _) (fun _ hj ↦ hj ▸ T.deg_succ_lt _) := rfl

/-- Explicit `(i.succ)`-form of `locIsoSection`: for `i : Fin r` and `T.deg i.succ ≤ m` with
`m < T.deg i.castSucc`, `(P m).loc.obj X ≅ T.sectionObj i.succ`. -/
noncomputable def locIsoSectionSucc (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) (i : Fin r) {m : ℤ} (hlo : T.deg i.succ ≤ m) (hhi : m < T.deg i.castSucc) :
    (P m).loc.obj X ≅ T.sectionObj i.succ :=
  T.locIsoSection P hτ i.succ hlo (fun _ hj ↦ Fin.succ_injective _ hj ▸ hhi)

lemma locIsoSectionSucc_def (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) (i : Fin r) {m : ℤ} (hlo : T.deg i.succ ≤ m) (hhi : m < T.deg i.castSucc) :
    T.locIsoSectionSucc P hτ i hlo hhi =
      T.locIsoSection P hτ i.succ hlo (fun _ hj ↦ Fin.succ_injective _ hj ▸ hhi) := rfl

/-- Compatibility of `locIsoSection` with the localization unit `(P m).η.app X`:
`(P m).η.app X ≫ (T.locIsoSection P hτ s hlo hhi).hom = T.prefixMap s`. -/
@[reassoc] theorem η_comp_locIsoSection_hom (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) (s : Fin (r + 1)) {m : ℤ} (hlo : T.deg s ≤ m)
    (hhi : ∀ i : Fin r, i.succ = s → m < T.deg i.castSucc) :
    (P m).η.app X ≫ (T.locIsoSection P hτ s hlo hhi).hom = T.prefixMap s := by
  have hnat : T.prefixMap s ≫ (P m).η.app (T.sectionObj s) =
      (P m).η.app X ≫ (P m).loc.map (T.prefixMap s) := (P m).η.naturality (T.prefixMap s)
  change (P m).η.app X ≫ (P m).loc.map (T.prefixMap s) ≫
    (locIsoSelfOfIsSliceLE P hτ hlo (T.isSliceLE_sectionObj hτ s)).hom = T.prefixMap s
  rw [← Category.assoc, ← hnat, Category.assoc, η_comp_locIsoSelfOfIsSliceLE_hom, Category.comp_id]

/-- Compatibility of `locIsoSectionAt` and `locIsoSectionSucc` with `sliceTransition`: along step
`i : Fin r`, the canonical transition `P^{d_i} X ⟶ P^{d_i - 1} X` conjugates to `T.stepMap i`. -/
theorem locIsoSection_comm_stepMap (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) (i : Fin r) :
    (T.locIsoSectionAt P hτ i.castSucc).inv ≫
      sliceTransition P hτ (sub_one_lt (T.deg i.castSucc)).le X ≫
      (T.locIsoSectionSucc P hτ i (Int.le_sub_one_of_lt (T.deg_succ_lt i))
        (sub_one_lt (T.deg i.castSucc))).hom = T.stepMap i := by
  rw [Iso.inv_comp_eq]
  apply (P (T.deg i.castSucc)).eq_of_η_comp_of_shiftOne
    ((T.isSliceLE_sectionObj hτ i.succ).mono hτ (T.deg_succ_lt i).le)
  rw [← Category.assoc, η_comp_sliceTransition, locIsoSectionSucc_def, η_comp_locIsoSection_hom,
    prefixMap_succ, ← Category.assoc, locIsoSectionAt_def, η_comp_locIsoSection_hom]

/-- **Finite slice tower recognition — Recovery of every step slice**: for each `i : Fin r`, the
slice of `X` at degree `T.deg i.castSucc` is isomorphic to the tower fiber `T.fiberObj i`
($P^{d_i}_{d_i} X \cong F_i$). -/
noncomputable def sliceIsoFiber (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    (i : Fin r) : (sliceFunctor P (T.deg i.castSucc)).obj X ≅ T.fiberObj i :=
  isoFiberOfIso₂₃ (sliceFiberTriangle_distinguished P hτ (T.deg i.castSucc) X)
    (T.step_distinguished i) (T.locIsoSectionAt P hτ i.castSucc)
    (T.locIsoSectionSucc P hτ i (Int.le_sub_one_of_lt (T.deg_succ_lt i))
      (sub_one_lt (T.deg i.castSucc)))
    ((Iso.inv_comp_eq _).mp (T.locIsoSection_comm_stepMap P hτ i))
end SectionRecognition

section BottomAndVanishingRecognition
variable [∀ n, (τ n).IsStableUnderShiftBy (1 : ℤ)] [∀ n, (τ n).IsClosedUnderIsomorphisms]
  {X : C} {r : ℕ} (T : FiniteSliceTower τ X r)
/-- **Finite slice tower recognition — Vanishing below the bottom degree**: for all
`m < T.deg (Fin.last r)` ($m < d_r$), `(P m).loc.obj X` is a zero object. -/
theorem isZero_loc_of_lt_bottom (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    {m : ℤ} (hm : m < T.deg (Fin.last r)) : IsZero ((P m).loc.obj X) :=
  (isZero_loc_of_isSliceGE P hτ hm T.isSlice_bottom.1).of_iso
    (T.locPrefixIso P hτ (Fin.last r) fun _ _ ↦ hm.trans_le (T.deg_antitone (Fin.le_last _)))

/-- **Finite slice tower recognition — Recovery of the bottom slice**: at the lowest degree
`T.deg (Fin.last r)`, the slice of `X` is isomorphic to `T.sectionObj (Fin.last r)`
($P^{d_r}_{d_r} X \cong E_r$). -/
noncomputable def sliceIsoBottom (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1)))
    (hτ : Antitone τ) :
    (sliceFunctor P (T.deg (Fin.last r))).obj X ≅ T.sectionObj (Fin.last r) := by
  let d := T.deg (Fin.last r)
  have hε : IsIso ((P (d - 1)).ε.app (T.sectionObj (Fin.last r))) :=
    (isSliceGE_iff_isIso_ε P (d - 1) _).mp (by simpa only [isSliceGE_iff, sub_add_cancel] using
      T.isSlice_bottom.1)
  exact (P (d - 1)).coloc.mapIso (T.locIsoSectionAt P hτ (Fin.last r)) ≪≫
    @asIso _ _ _ _ ((P (d - 1)).ε.app (T.sectionObj (Fin.last r))) hε

/-- **Finite slice tower recognition — Vanishing of all non-tower slices**: for every integer
`m : ℤ` with `∀ s : Fin (r + 1), m ≠ T.deg s`, the `m`-th slice `(sliceFunctor P m).obj X` is a zero
object. -/
theorem isZero_slice_of_forall_ne (P : ∀ n : ℤ, BousfieldLocalization (τ (n + 1))) (hτ : Antitone τ)
    {m : ℤ} (hm : ∀ s : Fin (r + 1), m ≠ T.deg s) :
    IsZero ((sliceFunctor P m).obj X) := by
  rcases outside_deg_dichotomy T hm with htop | hbot | ⟨i, hlo, hhi⟩
  · have : IsIso ((P m).η.app X) := isIso_η_of_isSliceLE P hτ htop.le (T.isSliceLE_top hτ)
    have : IsIso ((P (m - 1)).η.app X) :=
      isIso_η_of_isSliceLE P hτ (Int.le_sub_one_of_lt htop) (T.isSliceLE_top hτ)
    exact isZero_sliceFunctor_of_isIso_transition P hτ m
      (IsIso.of_isIso_fac_left (η_comp_sliceTransition P hτ (sub_one_lt m).le X))
  · exact isZero_sliceFunctor_of_isZero_loc P m (T.isZero_loc_of_lt_bottom P hτ hbot)
  · have hlo_m : T.deg i.succ ≤ m := hlo.le
    have hlo_m1 : T.deg i.succ ≤ m - 1 := Int.le_sub_one_of_lt hlo
    have hhi_m1 : m - 1 < T.deg i.castSucc := (sub_one_lt m).trans hhi
    let e_m := T.locIsoSectionSucc P hτ i hlo_m hhi
    let e_m1 := T.locIsoSectionSucc P hτ i hlo_m1 hhi_m1
    have hcomm : e_m.inv ≫ sliceTransition P hτ (sub_one_lt m).le X ≫ e_m1.hom =
        𝟙 (T.sectionObj i.succ) := by
      rw [Iso.inv_comp_eq, Category.comp_id]
      apply (P m).eq_of_η_comp_of_shiftOne ((T.isSliceLE_sectionObj hτ i.succ).mono hτ hlo_m)
      rw [← Category.assoc, η_comp_sliceTransition]
      exact (T.η_comp_locIsoSection_hom P hτ i.succ hlo_m1
        (fun _ hj ↦ Fin.succ_injective _ hj ▸ hhi_m1)).trans
        (T.η_comp_locIsoSection_hom P hτ i.succ hlo_m
          (fun _ hj ↦ Fin.succ_injective _ hj ▸ hhi)).symm
    have : IsIso (e_m.inv ≫ sliceTransition P hτ (sub_one_lt m).le X ≫ e_m1.hom) := by
      rw [hcomm]; infer_instance
    have : IsIso (sliceTransition P hτ (sub_one_lt m).le X ≫ e_m1.hom) :=
      IsIso.of_isIso_comp_left e_m.inv _
    exact isZero_sliceFunctor_of_isIso_transition P hτ m (IsIso.of_isIso_comp_right _ e_m1.hom)
end BottomAndVanishingRecognition
end FiniteSliceTower
end FiniteSliceTowerSection

/-! ### 4. Concrete `[Nontrivial]` Three-Stage Slice Filtration and Finite Tower Witness -/

section ConcreteTripleSliceTower
section TripleFiltrationPred
variable (K₁ : Type u₁) [Category.{v₁} K₁]
  (K₂ : Type u₂) [Category.{v₂} K₂]
  (K₃ : Type u₃) [Category.{v₃} K₃]
private lemma isZero_coords_of_isZero [HasZeroMorphisms K₁] [HasZeroMorphisms K₂]
    [HasZeroMorphisms K₃] {Y : K₁ × K₂ × K₃} (hY : IsZero Y) :
    IsZero Y.1 ∧ IsZero Y.2.1 ∧ IsZero Y.2.2 := by
  have hid : 𝟙 Y = 0 := hY.eq_of_src _ _
  exact ⟨(IsZero.iff_id_eq_zero Y.1).mpr (congrArg (fun g : Y ⟶ Y ↦ g.1) hid),
    (IsZero.iff_id_eq_zero Y.2.1).mpr (congrArg (fun g : Y ⟶ Y ↦ g.2.1) hid),
    (IsZero.iff_id_eq_zero Y.2.2).mpr (congrArg (fun g : Y ⟶ Y ↦ g.2.2) hid)⟩

/-- Three-stage `ℤ`-indexed filtration predicate on `K₁ × K₂ × K₃` with thresholds `d₂, d₁, d₀`:
`⊤` for `n ≤ d₂`, `tripleZeroIdealZero` for `d₂ < n ≤ d₁`, `tripleZeroIdealOne` for
`d₁ < n ≤ d₀`, and `IsZero` for `d₀ < n`. -/
def tripleFiltrationProp (d₀ d₁ d₂ n : ℤ) : ObjectProperty (K₁ × K₂ × K₃) :=
  if n ≤ d₂ then ⊤ else if n ≤ d₁ then tripleZeroIdealZero K₁ K₂ K₃
  else if n ≤ d₀ then tripleZeroIdealOne K₁ K₂ K₃ else IsZero (C := K₁ × K₂ × K₃)

lemma tripleFiltrationProp_def (d₀ d₁ d₂ n : ℤ) :
    tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂ n =
      if n ≤ d₂ then ⊤ else if n ≤ d₁ then tripleZeroIdealZero K₁ K₂ K₃
      else if n ≤ d₀ then tripleZeroIdealOne K₁ K₂ K₃ else IsZero (C := K₁ × K₂ × K₃) := rfl

/-- Antitonicity of `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂` for all thresholds `d₀, d₁, d₂ : ℤ`. -/
theorem antitone_tripleFiltrationProp [HasZeroMorphisms K₁] [HasZeroMorphisms K₂]
    [HasZeroMorphisms K₃] (d₀ d₁ d₂ : ℤ) :
    Antitone (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) := by
  intro a b hab X hX
  rw [tripleFiltrationProp_def] at hX ⊢
  have hbot_one : IsZero X → tripleZeroIdealOne K₁ K₂ K₃ X := fun h0 ↦
    ⟨(isZero_coords_of_isZero K₁ K₂ K₃ h0).1, (isZero_coords_of_isZero K₁ K₂ K₃ h0).2.1⟩
  split_ifs at hX <;> split_ifs
  all_goals try trivial
  all_goals try omega
  · exact tripleZeroIdealOne_le_zero K₁ K₂ K₃ X hX
  · exact tripleZeroIdealOne_le_zero K₁ K₂ K₃ X (hbot_one hX)
  · exact hbot_one hX

/-- Coordinate `(0, 0, X₃)` is a `d₀`-slice in `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂` when
`d₂ < d₁ < d₀`. -/
theorem isSlice_tripleCoordThree [HasZeroMorphisms K₁] [HasZeroMorphisms K₂] [HasZeroMorphisms K₃]
    [HasZeroObject K₁] [HasZeroObject K₂] {d₀ d₁ d₂ : ℤ} (hd₁ : d₁ < d₀) (hd₂ : d₂ < d₁)
    (X₃ : K₃) :
    IsSlice (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) d₀ ((0 : K₁), (0 : K₂), X₃) := by
  refine ⟨?_, ?_⟩
  · rw [isSliceGE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    exact ⟨isZero_zero K₁, isZero_zero K₂⟩
  · rw [isSliceLE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    exact fun _ f hY ↦ hY.eq_of_src f 0

/-- Coordinate `(0, X₂, 0)` is a `d₁`-slice in `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂` when
`d₂ < d₁ < d₀`. -/
theorem isSlice_tripleCoordTwo [HasZeroMorphisms K₁] [HasZeroMorphisms K₂] [HasZeroMorphisms K₃]
    [HasZeroObject K₁] [HasZeroObject K₃] {d₀ d₁ d₂ : ℤ} (hd₁ : d₁ < d₀) (hd₂ : d₂ < d₁)
    (X₂ : K₂) :
    IsSlice (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) d₁ ((0 : K₁), X₂, (0 : K₃)) := by
  refine ⟨?_, ?_⟩
  · rw [isSliceGE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    exact isZero_zero K₁
  · rw [isSliceLE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    exact fun _ _ hY ↦ Prod.hom_ext (hY.1.eq_of_src _ _)
      (Prod.hom_ext (hY.2.eq_of_src _ _) ((isZero_zero K₃).eq_of_tgt _ _))

/-- Coordinate `(X₁, 0, 0)` is a `d₂`-slice in `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂` when
`d₂ < d₁`. -/
theorem isSlice_tripleCoordOne [HasZeroMorphisms K₁] [HasZeroMorphisms K₂] [HasZeroMorphisms K₃]
    [HasZeroObject K₂] [HasZeroObject K₃] (d₀ : ℤ) {d₁ d₂ : ℤ} (hd₂ : d₂ < d₁) (X₁ : K₁) :
    IsSlice (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) d₂ (X₁, (0 : K₂), (0 : K₃)) := by
  refine ⟨?_, ?_⟩
  · rw [isSliceGE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    trivial
  · rw [isSliceLE_iff, tripleFiltrationProp_def]; split_ifs <;> try omega
    exact fun _ _ hY ↦ Prod.hom_ext (hY.eq_of_src _ _)
      (Prod.hom_ext ((isZero_zero K₂).eq_of_tgt _ _) ((isZero_zero K₃).eq_of_tgt _ _))
end TripleFiltrationPred

section TriplePretriangulated
variable (K₁ : Type u₁) [Category.{v₁} K₁] [HasZeroObject K₁] [Preadditive K₁] [HasShift K₁ ℤ]
  [∀ n : ℤ, (shiftFunctor K₁ n).Additive] [Pretriangulated K₁]
  (K₂ : Type u₂) [Category.{v₂} K₂] [HasZeroObject K₂] [Preadditive K₂] [HasShift K₂ ℤ]
  [∀ n : ℤ, (shiftFunctor K₂ n).Additive] [Pretriangulated K₂]
  (K₃ : Type u₃) [Category.{v₃} K₃] [HasZeroObject K₃] [Preadditive K₃] [HasShift K₃ ℤ]
  [∀ n : ℤ, (shiftFunctor K₃ n).Additive] [Pretriangulated K₃]
private instance instIsTriangulatedTopObjProp {D : Type*} [Category* D] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] :
    (⊤ : ObjectProperty D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, trivial⟩
  toIsTriangulatedClosed₂ := .mk' fun _ _ _ _ ↦ trivial

/-- Triangulated subcategory instance on each stage of `tripleFiltrationProp`. -/
instance instIsTriangulatedTripleFiltrationProp (d₀ d₁ d₂ n : ℤ) :
    (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂ n).IsTriangulated := by
  rw [tripleFiltrationProp_def]; split_ifs <;> infer_instance

/-- Isomorphism-closure instance on each stage of `tripleFiltrationProp`. -/
instance instIsClosedUnderIsomorphismsTripleFiltrationProp (d₀ d₁ d₂ n : ℤ) :
    (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂ n).IsClosedUnderIsomorphisms := by
  rw [tripleFiltrationProp_def]; split_ifs <;> infer_instance

/-- `IsSliceFiltration` instance on `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂`. -/
instance instIsSliceFiltrationTripleFiltrationProp (d₀ d₁ d₂ : ℤ) :
    IsSliceFiltration (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) where
  antitone := antitone_tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂

/-- Trivial Bousfield localization killing `⊤` (`loc = 0`, `coloc = 𝟭`). -/
@[simps! coloc_obj loc_obj]
noncomputable def topBousfieldLocalization {D : Type*} [Category* D] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] :
    BousfieldLocalization (⊤ : ObjectProperty D) where
  coloc := 𝟭 D
  loc := { obj := fun _ ↦ (0 : D), map := fun _ ↦ 0 }
  ε := 𝟙 (𝟭 D)
  η := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp }
  δ := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp }
  distinguished X := contractible_distinguished X
  coloc_mem _ := trivial
  loc_mem _ _ f _ := (isZero_zero D).eq_of_tgt f 0

/-- Trivial Bousfield localization killing `IsZero` (`loc = 𝟭`, `coloc = 0`). -/
@[simps! coloc_obj loc_obj]
noncomputable def botBousfieldLocalization {D : Type*} [Category* D] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] :
    BousfieldLocalization (IsZero (C := D)) where
  coloc := { obj := fun _ ↦ (0 : D), map := fun _ ↦ 0 }
  loc := 𝟭 D
  ε := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp }
  η := 𝟙 (𝟭 D)
  δ := { app := fun _ ↦ 0, naturality := fun _ _ _ ↦ by simp }
  distinguished X := contractible_distinguished₁ X
  coloc_mem _ := isZero_zero D
  loc_mem _ _ f hY := hY.eq_of_src f 0

/-- Stagewise `BousfieldLocalization` family for `tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂`. -/
noncomputable def tripleSliceLocalization (d₀ d₁ d₂ n : ℤ) :
    BousfieldLocalization (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂ (n + 1)) := by
  rw [tripleFiltrationProp_def]; split_ifs
  · exact topBousfieldLocalization
  · exact tripleLocalizationZero K₁ K₂ K₃
  · exact tripleLocalizationOne K₁ K₂ K₃
  · exact botBousfieldLocalization

/-- Explicit two-step (`r = 2`, 3 slices) `FiniteSliceTower` on `(X₁, X₂, X₃) : K₁ × K₂ × K₃`
with slices `(0, 0, X₃)`, `(0, X₂, 0)`, and `(X₁, 0, 0)` at degrees `d₂ < d₁ < d₀`. -/
@[simps deg topIso]
noncomputable def tripleFiniteSliceTower {d₀ d₁ d₂ : ℤ} (hd₁ : d₁ < d₀) (hd₂ : d₂ < d₁)
    (X : K₁ × K₂ × K₃) :
    FiniteSliceTower (tripleFiltrationProp K₁ K₂ K₃ d₀ d₁ d₂) X 2 where
  deg := ![d₀, d₁, d₂]
  deg_strictAnti := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij; interval_cases i <;> interval_cases j <;> simp_all; omega
  sectionObj | 0 => X | 1 => (X.1, X.2.1, (0 : K₃)) | 2 => (X.1, (0 : K₂), (0 : K₃))
  topIso := Iso.refl X
  fiberObj | 0 => ((0 : K₁), (0 : K₂), X.2.2) | 1 => ((0 : K₁), X.2.1, (0 : K₃))
  stepMap | 0 => (𝟙 X.1, 𝟙 X.2.1, 0) | 1 => (𝟙 X.1, 0, 0)
  fiberIn | 0 => (0, 0, 𝟙 X.2.2) | 1 => (0, 𝟙 X.2.1, 0)
  fiberConn | 0 => (0, 0, 0) | 1 => (0, 0, 0)
  step_distinguished
    | 0 => prod_triangle_distinguished (contractible_distinguished₁ X.1)
        (prod_triangle_distinguished (contractible_distinguished₁ X.2.1)
          (contractible_distinguished X.2.2))
    | 1 =>
        have h0 : Triangle.mk (0 : (0 : K₃) ⟶ 0) (0 : (0 : K₃) ⟶ 0) 0 ∈ distTriang K₃ :=
          isomorphic_distinguished _ (contractible_distinguished (0 : K₃)) _
            (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
              ((isZero_zero K₃).eq_of_src _ _) ((isZero_zero K₃).eq_of_src _ _)
              ((isZero_zero K₃).eq_of_src _ _))
        prod_triangle_distinguished (contractible_distinguished₁ X.1)
          (prod_triangle_distinguished (contractible_distinguished X.2.1) h0)
  isSlice_fiber
    | 0 => isSlice_tripleCoordThree K₁ K₂ K₃ hd₁ hd₂ X.2.2
    | 1 => isSlice_tripleCoordTwo K₁ K₂ K₃ hd₁ hd₂ X.2.1
  isSlice_bottom := isSlice_tripleCoordOne K₁ K₂ K₃ d₀ hd₂ X.1
end TriplePretriangulated

section PeriodicTripleWitness
private abbrev PV := PeriodicVectorCat ℚ

private lemma not_isZero_coordThree : ¬ IsZero (((0 : PV), (0 : PV), 𝟙_ PV) : PV × PV × PV) :=
  fun h ↦ PeriodicVectorCat.not_isZero_unit ℚ (isZero_coords_of_isZero PV PV PV h).2.2

private lemma not_isZero_coordTwo : ¬ IsZero (((0 : PV), 𝟙_ PV, (0 : PV)) : PV × PV × PV) :=
  fun h ↦ PeriodicVectorCat.not_isZero_unit ℚ (isZero_coords_of_isZero PV PV PV h).2.1

private lemma not_isZero_coordOne : ¬ IsZero ((𝟙_ PV, (0 : PV), (0 : PV)) : PV × PV × PV) :=
  fun h ↦ PeriodicVectorCat.not_isZero_unit ℚ (isZero_coords_of_isZero PV PV PV h).1

/-- **Concrete `[Nontrivial]` three-slice witness**: on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ ×
PeriodicVectorCat ℚ` at degrees `(4, 2, 0)`, `(𝟙_, 𝟙_, 𝟙_)` has nonzero slices at `4, 2, 0` and
zero slices at `3, 1, -1`. -/
theorem periodicTripleFiniteSliceTower_slices_not_isZero :
    let P := tripleSliceLocalization (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
      (PeriodicVectorCat ℚ) 4 2 0
    let U := (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
    ¬ IsZero ((sliceFunctor P 4).obj U) ∧ ¬ IsZero ((sliceFunctor P 2).obj U) ∧
      ¬ IsZero ((sliceFunctor P 0).obj U) ∧ IsZero ((sliceFunctor P 3).obj U) ∧
      IsZero ((sliceFunctor P 1).obj U) ∧ IsZero ((sliceFunctor P (-1)).obj U) := by
  let P := tripleSliceLocalization PV PV PV 4 2 0
  let hτ := antitone_tripleFiltrationProp PV PV PV 4 2 0
  let T := tripleFiniteSliceTower PV PV PV (by omega : (2 : ℤ) < 4) (by omega : (0 : ℤ) < 2)
    (𝟙_ PV, 𝟙_ PV, 𝟙_ PV)
  refine ⟨fun h0 ↦ not_isZero_coordThree (h0.of_iso (T.sliceIsoFiber P hτ 0).symm),
    fun h0 ↦ not_isZero_coordTwo (h0.of_iso (T.sliceIsoFiber P hτ 1).symm),
    fun hz ↦ not_isZero_coordOne (hz.of_iso (T.sliceIsoBottom P hτ).symm),
    T.isZero_slice_of_forall_ne P hτ (fun s ↦ by fin_cases s <;> decide),
    T.isZero_slice_of_forall_ne P hτ (fun s ↦ by fin_cases s <;> decide),
    T.isZero_slice_of_forall_ne P hτ (fun s ↦ by fin_cases s <;> decide)⟩

/-- Negative `[Nontrivial]` witness for `IsSlice`: `(𝟙_, 𝟙_, 𝟙_)` on `PeriodicVectorCat ℚ ×
PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` is not an `m`-slice for any `m : ℤ`. -/
theorem periodicTriple_unit_not_isSlice (m : ℤ) :
    ¬ IsSlice (tripleFiltrationProp (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
        (PeriodicVectorCat ℚ) 4 2 0) m
      (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) := by
  let P := tripleSliceLocalization PV PV PV 4 2 0
  let hτ := antitone_tripleFiltrationProp PV PV PV 4 2 0
  intro hm
  obtain ⟨h4, h2, _, _, _, _⟩ := periodicTripleFiniteSliceTower_slices_not_isZero
  by_cases hm4 : m = 4
  · subst hm4; exact h2 (isZero_sliceFunctor_of_isSlice_of_ne P hτ hm (by omega))
  · exact h4 (isZero_sliceFunctor_of_isSlice_of_ne P hτ hm (Ne.symm hm4))

/-- Positive and negative `[Nontrivial]` witnesses for `IsSliceGE` and `IsSliceLE` on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` at degrees `(4, 2, 0)`. -/
theorem periodicTriple_isSliceGE_and_not_isSliceLE :
    let τ := tripleFiltrationProp (PeriodicVectorCat ℚ) (PeriodicVectorCat ℚ)
      (PeriodicVectorCat ℚ) 4 2 0
    let U := (𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ))
    IsSliceGE τ 0 U ∧ ¬ IsSliceGE τ 2 U ∧ IsSliceLE τ 4 U ∧ ¬ IsSliceLE τ 2 U := by
  let hτ := antitone_tripleFiltrationProp PV PV PV 4 2 0
  let U : PV × PV × PV := (𝟙_ PV, 𝟙_ PV, 𝟙_ PV)
  let T := tripleFiniteSliceTower PV PV PV (by omega : (2 : ℤ) < 4) (by omega : (0 : ℤ) < 2) U
  refine ⟨by rw [isSliceGE_iff, tripleFiltrationProp_def]; simp, ?_, T.isSliceLE_top hτ, ?_⟩
  · intro hge; rw [isSliceGE_iff, tripleFiltrationProp_def] at hge
    exact PeriodicVectorCat.not_isZero_unit ℚ (by simpa using hge)
  · intro hle
    have h4 := isSlice_tripleCoordThree PV PV PV (by omega : (2 : ℤ) < 4) (by omega : (0 : ℤ) < 2)
      (𝟙_ PV)
    have h0 : ((0, 0, 𝟙 (𝟙_ PV)) : ((0 : PV), (0 : PV), 𝟙_ PV) ⟶ U) = 0 :=
      eq_zero_of_isSliceGE_of_isSliceLE_hom hτ (by omega : (2 : ℤ) < 4) h4.1 hle (0, 0, 𝟙 (𝟙_ PV))
    exact PeriodicVectorCat.not_isZero_unit ℚ
      ((IsZero.iff_id_eq_zero _).mpr (congrArg (fun g ↦ g.2.2) h0))
end PeriodicTripleWitness
end ConcreteTripleSliceTower
end CategoryTheory
