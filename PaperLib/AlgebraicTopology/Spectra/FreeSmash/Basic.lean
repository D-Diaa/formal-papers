module

public import TauCeti.AlgebraicTopology.Spectra.Cotensor

/-!
# Block Transpositions, Mapping-Space Swaps, and Shifted Internal Hom of Free Symmetric Sequences

This module constructs block-transposition bijections in `FiniteBijection`, the pointed
mapping-space swap isomorphism `Map_*(K, Map_*(L, Z)) ≅ Map_*(L, Map_*(K, Z))` in `PointedSSet`,
the `m`-shifted levelwise internal hom functor `Sh_m^K` on symmetric sequences, and the natural
isomorphism `Hom(G_m(K), -) ≅ Sh_m^K` computing Day internal homs out of free symmetric sequences
`G_m(K)` in arbitrary degree `m : ℕ`.

## Main declarations

* `TauCeti.FiniteBijection.blockTransposition`, `TauCeti.FiniteBijection.rightUnitor_hom_mk`:
  leading-block transposition `mk (p + (m + n)) ≅ mk (m + (p + n))` and right-unitor identity.
* `TauCeti.PointedSSet.ihomSwapIso`: swap isomorphism
  `Map_*(K, Map_*(L, Z)) ≅ Map_*(L, Map_*(K, Z))`.
* `TauCeti.SymmetricSequence.shiftedIhom`, `TauCeti.SymmetricSequence.η_app_comp_map_rightUnitor`,
  `TauCeti.SymmetricSequence.dayPre_app_natTrans_app_comp_π`,
  `TauCeti.SymmetricSequence.freeIhomLevelHom`, `TauCeti.SymmetricSequence.freeIhomLevelIso`,
  `TauCeti.SymmetricSequence.freeIhomIso`: shifted levelwise internal hom `Sh_m^K`, Day internal
  hom isomorphism `Hom(G_m(K), -) ≅ Sh_m^K`, and compatibility with `freeZeroIhomLevelIso` at
  `m = 0`.
-/

public section

universe u

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

/-! ### Block-transposition bijections in `FiniteBijection` -/

namespace FiniteBijection

/-- Block-transposition isomorphism `mk (p + (m + n)) ≅ mk (m + (p + n))` on leading blocks. -/
def blockTransposition (p m n : ℕ) : mk (p + (m + n)) ≅ mk (m + (p + n)) :=
  (α_ (mk p) (mk m) (mk n)).symm ≪≫
    whiskerRightIso (β_ (mk p) (mk m)) (mk n) ≪≫ α_ (mk m) (mk p) (mk n)

/-- Forward morphism formula for `blockTransposition p m n`. -/
lemma blockTransposition_hom (p m n : ℕ) : (blockTransposition p m n).hom =
    (α_ (mk p) (mk m) (mk n)).inv ≫ (β_ (mk p) (mk m)).hom ▷ mk n ≫
      (α_ (mk m) (mk p) (mk n)).hom := by rfl

/-- Inverse morphism formula for `blockTransposition p m n`. -/
lemma blockTransposition_inv (p m n : ℕ) : (blockTransposition p m n).inv =
    (α_ (mk m) (mk p) (mk n)).inv ≫ (β_ (mk p) (mk m)).inv ▷ mk n ≫
      (α_ (mk p) (mk m) (mk n)).hom := by simp [blockTransposition]

/-- Inverting `blockTransposition p m n` swaps `p` and `m`. -/
@[simp] lemma blockTransposition_symm (p m n : ℕ) :
    (blockTransposition p m n).symm = blockTransposition m p n := by
  ext i; simp only [Iso.symm_hom, blockTransposition_inv, blockTransposition_hom,
    SymmetricCategory.braiding_swap_eq_inv_braiding (mk p) (mk m)]

/-- At `m = 0`, `(blockTransposition p 0 n).hom ≫ (λ_ _).hom` equals `mk p ◁ (λ_ _).hom`. -/
@[reassoc] lemma blockTransposition_zero_middle_comp_leftUnitor (p n : ℕ) :
    (blockTransposition p 0 n).hom ≫ (λ_ (mk (p + n))).hom = mk p ◁ (λ_ (mk n)).hom := by
  apply hom_ext; intro i; rw [blockTransposition_hom]
  simp only [Category.assoc, toEquiv_comp, Equiv.trans_apply]
  induction i using Fin.addCases with
  | left i =>
    exact (congrArg (λ_ (mk (p + n))).hom.toEquiv (congrArg (α_ (mk 0) (mk p) (mk n)).hom.toEquiv
      ((congrArg ((β_ (mk p) (mk 0)).hom ▷ mk n).toEquiv
        (toEquiv_associator_inv_castAdd (mk p) (mk 0) (mk n) i)).trans
        ((toEquiv_whiskerRight_castAdd (β_ (mk p) (mk 0)).hom (mk n) (Fin.castAdd 0 i)).trans
          (congrArg (Fin.castAdd n) (toEquiv_braiding_hom_castAdd (mk p) (mk 0) i)))) |>.trans
      (toEquiv_associator_hom_castAdd_natAdd (mk 0) (mk p) (mk n) i)) |>.trans
      (toEquiv_leftUnitor_hom_natAdd (mk p ⊗ mk n) (Fin.castAdd n i))).trans
      (toEquiv_whiskerLeft_castAdd (mk p) (λ_ (mk n)).hom i).symm
  | right j =>
    induction j using Fin.addCases with
    | left j => exact j.elim0
    | right k =>
      exact (congrArg (λ_ (mk (p + n))).hom.toEquiv (congrArg (α_ (mk 0) (mk p) (mk n)).hom.toEquiv
        ((congrArg ((β_ (mk p) (mk 0)).hom ▷ mk n).toEquiv
          (toEquiv_associator_inv_natAdd_natAdd (mk p) (mk 0) (mk n) k)).trans
          (toEquiv_whiskerRight_natAdd (β_ (mk p) (mk 0)).hom (mk n) k)) |>.trans
        (toEquiv_associator_hom_natAdd (mk 0) (mk p) (mk n) k)) |>.trans
        (toEquiv_leftUnitor_hom_natAdd (mk p ⊗ mk n) (Fin.natAdd p k))).trans
        ((toEquiv_whiskerLeft_natAdd (mk p) (λ_ (mk n)).hom (Fin.natAdd 0 k)).trans
          (congrArg (Fin.natAdd p) (toEquiv_leftUnitor_hom_natAdd (mk n) k))).symm

/-- Since `m + 0 = m` definitionally, the right unitor on `mk m` is the identity morphism. -/
@[simp] lemma rightUnitor_hom_mk (m : ℕ) : (ρ_ (mk m)).hom = 𝟙 (mk m) := by ext i; rfl

end FiniteBijection

/-! ### Mapping-space swap isomorphism in `PointedSSet` -/

namespace PointedSSet

private lemma unitIsoSelf_hom_eq (Z : PointedSSet.{u}) :
    (MonoidalClosed.unitIsoSelf (X := Z)).hom =
      (λ_ ((ihom (𝟙_ PointedSSet.{u})).obj Z)).inv ≫ (ihom.ev (𝟙_ PointedSSet.{u})).app Z := by
  change (conjugateEquiv (ihom.adjunction (𝟙_ PointedSSet.{u})) Adjunction.id
    (leftUnitorNatIso PointedSSet.{u}).inv).app Z = _
  rw [conjugateEquiv_adjunction_id]; rfl

private lemma comp_unitIsoSelf_hom {Y Z : PointedSSet.{u}}
    (g : Y ⟶ (ihom (𝟙_ PointedSSet.{u})).obj Z) :
    g ≫ (MonoidalClosed.unitIsoSelf (X := Z)).hom = (λ_ Y).inv ≫ MonoidalClosed.uncurry g := by
  rw [unitIsoSelf_hom_eq, leftUnitor_inv_naturality_assoc, ← MonoidalClosed.uncurry_eq]

private noncomputable def ihomSwapHom (K L Z : PointedSSet.{u}) : (ihom K).obj ((ihom L).obj Z) ⟶
      (ihom L).obj ((ihom K).obj Z) :=
  MonoidalClosed.curry (MonoidalClosed.curry ((α_ K L _).inv ≫ (β_ K L).hom ▷ _ ≫ (α_ L K _).hom ≫
    L ◁ (ihom.ev K).app ((ihom L).obj Z) ≫ (ihom.ev L).app Z))

private lemma uncurry_uncurry_comp_ihomSwapHom {W K L Z : PointedSSet.{u}}
    (g : W ⟶ (ihom K).obj ((ihom L).obj Z)) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (g ≫ ihomSwapHom K L Z)) = (α_ K L W).inv ≫
      (β_ K L).hom ▷ W ≫ (α_ L K W).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry g) := by
  rw [ihomSwapHom, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq,
    ← MonoidalClosed.uncurry_eq]

private lemma ihomSwapHom_comp_ihomSwapHom (K L Z : PointedSSet.{u}) :
    ihomSwapHom K L Z ≫ ihomSwapHom L K Z = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
  have h1 := uncurry_uncurry_comp_ihomSwapHom (𝟙 _) (K := K) (L := L) (Z := Z)
  rw [Category.id_comp] at h1; rw [uncurry_uncurry_comp_ihomSwapHom, h1]
  have h : (α_ L K ((ihom K).obj ((ihom L).obj Z))).inv ≫
      (β_ L K).hom ▷ _ ≫ (α_ K L _).hom ≫ (α_ K L _).inv ≫
      (β_ K L).hom ▷ _ ≫ (α_ L K _).hom = 𝟙 _ := by simp [← comp_whiskerRight_assoc]
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (· ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (𝟙 _))) h

/-- The pointed mapping-space swap isomorphism `Map_*(K, Map_*(L, Z)) ≅ Map_*(L, Map_*(K, Z))`. -/
noncomputable def ihomSwapIso (K L Z : PointedSSet.{u}) : (ihom K).obj ((ihom L).obj Z) ≅
      (ihom L).obj ((ihom K).obj Z) :=
  { hom := ihomSwapHom K L Z, inv := ihomSwapHom L K Z
    hom_inv_id := ihomSwapHom_comp_ihomSwapHom K L Z
    inv_hom_id := ihomSwapHom_comp_ihomSwapHom L K Z }

/-- Inverting `ihomSwapIso K L Z` swaps `K` and `L`. -/
@[simp] lemma ihomSwapIso_symm (K L Z : PointedSSet.{u}) :
    (ihomSwapIso K L Z).symm = ihomSwapIso L K Z := by ext; rfl

/-- The inverse of `ihomSwapIso K L Z` is the forward map of `ihomSwapIso L K Z`. -/
lemma ihomSwapIso_inv (K L Z : PointedSSet.{u}) :
    (ihomSwapIso K L Z).inv = (ihomSwapIso L K Z).hom := by rfl

/-- Twice uncurrying `g ≫ (ihomSwapIso K L Z).hom` regroups and braids the left smash factors. -/
lemma uncurry_uncurry_comp_ihomSwapIso_hom {W K L Z : PointedSSet.{u}}
    (g : W ⟶ (ihom K).obj ((ihom L).obj Z)) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry (g ≫ (ihomSwapIso K L Z).hom)) = (α_ K L W).inv ≫
      (β_ K L).hom ▷ W ≫ (α_ L K W).hom ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry g) :=
  uncurry_uncurry_comp_ihomSwapHom g

/-- Naturality of `ihomSwapIso K L Z` in `Z`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma ihomSwapIso_hom_naturality (K L : PointedSSet.{u}) {Y Z : PointedSSet.{u}} (f : Y ⟶ Z) :
    (ihom K).map ((ihom L).map f) ≫ (ihomSwapIso K L Z).hom =
      (ihomSwapIso K L Y).hom ≫ (ihom L).map ((ihom K).map f) := by
  apply MonoidalClosed.uncurry_injective; apply MonoidalClosed.uncurry_injective
  have hid := uncurry_uncurry_comp_ihomSwapIso_hom (𝟙 _) (K := K) (L := L) (Z := Y)
  rw [Category.id_comp] at hid; rw [uncurry_uncurry_comp_ihomSwapIso_hom,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right, hid]
  simp only [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.id_comp]

/-- Swapping `S⁰` past `L` and collapsing `Map_*(S⁰, Z) ≅ Z` recovers
`MonoidalClosed.unitIsoSelf`. -/
@[reassoc (attr := simp)] lemma ihomSwapIso_unit_left_comp_map_unitIsoSelf (L Z : PointedSSet.{u}) :
    (ihomSwapIso (𝟙_ PointedSSet.{u}) L Z).hom ≫
        (ihom L).map (MonoidalClosed.unitIsoSelf (X := Z)).hom =
      (MonoidalClosed.unitIsoSelf (X := (ihom L).obj Z)).hom := by
  let W := (ihom (𝟙_ PointedSSet.{u})).obj ((ihom L).obj Z)
  apply MonoidalClosed.uncurry_injective
  have hid := uncurry_uncurry_comp_ihomSwapIso_hom (𝟙 W) (K := 𝟙_ PointedSSet.{u}) (L := L) (Z := Z)
  rw [Category.id_comp] at hid; rw [MonoidalClosed.uncurry_natural_right,
    comp_unitIsoSelf_hom (MonoidalClosed.uncurry (ihomSwapIso (𝟙_ PointedSSet.{u}) L Z).hom),
    hid, MonoidalClosed.uncurry_id_eq_ev,
    MonoidalClosed.uncurry_eq ((ihom.ev (𝟙_ PointedSSet.{u})).app ((ihom L).obj Z)),
    unitIsoSelf_hom_eq, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_eq ((ihom.ev (𝟙_ PointedSSet.{u})).app ((ihom L).obj Z))]
  have hcoh : (λ_ (L ⊗ W)).inv ≫ (α_ (𝟙_ PointedSSet.{u}) L W).inv ≫
      (β_ (𝟙_ PointedSSet.{u}) L).hom ▷ W ≫ (α_ L (𝟙_ PointedSSet.{u}) W).hom = L ◁ (λ_ W).inv := by
    rw [← cancel_mono (L ◁ (λ_ W).hom)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    rw [← triangle_assoc_comp_right, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      braiding_rightUnitor]; monoidal
  simp only [← Category.assoc]
  exact congrArg (· ≫ (ihom.ev L).app Z) (congrArg
    (· ≫ L ◁ (ihom.ev (𝟙_ PointedSSet.{u})).app ((ihom L).obj Z))
    hcoh)

end PointedSSet

/-! ### Shifted levelwise internal hom and Day internal hom out of `G_m(K)` -/

namespace SymmetricSequence

open FiniteBijection
open scoped DayFunctor

/-- The `m`-shifted levelwise internal hom functor `Sh_m^K` (`X ↦ (c ↦ Map_*(K, X_{m+c}))`). -/
@[expose] noncomputable def shiftedIhom (m : ℕ) (K : PointedSSet.{0}) :
    SymmetricSequence.{0} ⥤ SymmetricSequence.{0} where
  obj X := .mk (MonoidalCategory.tensorLeft (mk m) ⋙ X.functor ⋙ ihom K)
  map f := .mk (Functor.whiskerLeft (MonoidalCategory.tensorLeft (mk m))
    (Functor.whiskerRight f.natTrans (ihom K)))
  map_id _ := by
    ext : 1; simp only [DayFunctor.id_natTrans, Functor.whiskerRight_id', Functor.whiskerLeft_id']
  map_comp _ _ := by
    ext : 1; simp only [DayFunctor.comp_natTrans, Functor.whiskerRight_comp,
      Functor.whiskerLeft_comp]

/-- Definitional formula for `(shiftedIhom m K).obj X`. -/
lemma shiftedIhom_obj_def (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0}) :
    (shiftedIhom m K).obj X = .mk (MonoidalCategory.tensorLeft (mk m) ⋙
      X.functor ⋙ ihom K) := by rfl

/-- Object-level formula for `((shiftedIhom m K).obj X).functor.obj c`. -/
@[simp, grind =] lemma shiftedIhom_obj_functor_obj (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (c : FiniteBijection) : ((shiftedIhom m K).obj X).functor.obj c =
      (ihom K).obj (X.functor.obj (mk m ⊗ c)) := by rfl

/-- Morphism-level formula for `((shiftedIhom m K).obj X).functor.map σ`. -/
@[simp, grind =] lemma shiftedIhom_obj_functor_map (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) {c c' : FiniteBijection} (σ : c ⟶ c') :
    ((shiftedIhom m K).obj X).functor.map σ = (ihom K).map (X.functor.map (mk m ◁ σ)) := by rfl

/-- Component formula for `((shiftedIhom m K).map f).natTrans.app c`. -/
@[simp, grind =] lemma shiftedIhom_map_natTrans_app (m : ℕ) (K : PointedSSet.{0})
    {X Y : SymmetricSequence.{0}} (f : X ⟶ Y) (c : FiniteBijection) :
    ((shiftedIhom m K).map f).natTrans.app c = (ihom K).map (f.natTrans.app (mk m ⊗ c)) := by rfl

/-- Postcomposing the Day universal map `(DayFunctor.η V W).app (mk m, mk 0)` with the action of
the right unitor `(ρ_ (mk m)).hom` is the identity on `(DayFunctor.η V W).app (mk m, mk 0)`. -/
lemma η_app_comp_map_rightUnitor (V W : SymmetricSequence.{0}) (m : ℕ) :
    (DayFunctor.η V W).app (mk m, mk 0) ≫ (V ⊗ W).functor.map (ρ_ (mk m)).hom =
      (DayFunctor.η V W).app (mk m, mk 0) := by
  have hid : (V ⊗ W).functor.map (ρ_ (mk m)).hom = 𝟙 ((V ⊗ W).functor.obj (mk m ⊗ mk 0)) := by
    rw [rightUnitor_hom_mk]; exact (V ⊗ W).functor.map_id _
  exact (congrArg _ hid).trans (Category.comp_id _)

/-- Precomposition on the Day internal hom commutes with the end projections `DayFunctor.π`. -/
@[reassoc] lemma dayPre_app_natTrans_app_comp_π {V W : SymmetricSequence.{0}} (u : V ⟶ W)
    (X : SymmetricSequence.{0}) (c j : FiniteBijection) :
    ((MonoidalClosed.pre u).app X).natTrans.app c ≫ DayFunctor.π V X c j = DayFunctor.π W X c j ≫
      (MonoidalClosed.pre (u.natTrans.app j)).app (X.functor.obj (j ⊗ c)) := by
  let p : (DayFunctor.internalHom W).obj X ⟶ (DayFunctor.internalHom V).obj X :=
    (MonoidalClosed.pre u).app X
  change p.natTrans.app c ≫ DayFunctor.π V X c j = _
  apply MonoidalClosed.uncurry_injective
  rw [← DayFunctor.η_app_comp_uncurry_natTrans_app (F := V) p j c]
  have hp : MonoidalClosed.uncurry ((MonoidalClosed.pre u).app X) =
      u ▷ (DayFunctor.internalHom W).obj X ≫ DayFunctor.ev W X := by
    rw [MonoidalClosed.uncurry_pre, DayFunctor.ihom_ev_app]; rfl
  change (DayFunctor.η V ((DayFunctor.internalHom W).obj X)).app (j, c) ≫
      (MonoidalClosed.uncurry ((MonoidalClosed.pre u).app X)).natTrans.app (j ⊗ c) = _
  rw [hp, DayFunctor.comp_natTrans, NatTrans.comp_app,
    DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc,
    DayFunctor.η_app_comp_ev_natTrans_app, MonoidalClosed.uncurry_pre_app]

private noncomputable def flipCurry {W A Z : PointedSSet.{0}}
    (f : A ⟶ (ihom W).obj Z) : W ⟶ (ihom A).obj Z :=
  MonoidalClosed.curry ((β_ A W).hom ≫ MonoidalClosed.uncurry f)

private lemma uncurry_flipCurry {W A Z : PointedSSet.{0}} (f : A ⟶ (ihom W).obj Z) :
    MonoidalClosed.uncurry (flipCurry f) = (β_ A W).hom ≫ MonoidalClosed.uncurry f :=
  MonoidalClosed.uncurry_curry _

private lemma flipCurry_flipCurry {W A Z : PointedSSet.{0}}
    (f : A ⟶ (ihom W).obj Z) : flipCurry (flipCurry f) = f := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_flipCurry, uncurry_flipCurry, SymmetricCategory.symmetry_assoc]

private lemma flipCurry_comp_left {W A' A Z : PointedSSet.{0}} (g : A' ⟶ A)
    (f : A ⟶ (ihom W).obj Z) :
    flipCurry (g ≫ f) = flipCurry f ≫ (MonoidalClosed.pre g).app Z := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_flipCurry, MonoidalClosed.uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.uncurry_pre_app,
    uncurry_flipCurry]

private lemma flipCurry_comp_ihom_map {W A Z Z' : PointedSSet.{0}}
    (f : A ⟶ (ihom W).obj Z) (h : Z ⟶ Z') :
    flipCurry (f ≫ (ihom W).map h) = flipCurry f ≫ (ihom A).map h := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_flipCurry, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right, uncurry_flipCurry, Category.assoc]

private lemma flipCurry_comp_pre {W' W A Z : PointedSSet.{0}} (w : W' ⟶ W)
    (f : A ⟶ (ihom W).obj Z) :
    flipCurry (f ≫ (MonoidalClosed.pre w).app Z) = w ≫ flipCurry f := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_flipCurry, MonoidalClosed.uncurry_pre_app,
    ← BraidedCategory.braiding_naturality_right_assoc, MonoidalClosed.uncurry_natural_left,
    uncurry_flipCurry]

private noncomputable abbrev rightShiftIhom (W : PointedSSet.{0}) (X : SymmetricSequence.{0})
    (n : ℕ) : SymmetricSequence.{0} :=
  .mk { obj j := (ihom W).obj (X.functor.obj (j ⊗ mk n))
        map τ := (ihom W).map (X.functor.map (τ ▷ mk n))
        map_id _ := by simp [id_whiskerRight], map_comp _ _ := by simp [comp_whiskerRight] }

/-- Canonical level morphism `Hom(G_m(K), X)_n ⟶ Map_*(K, X_{m+n})` via `π` and `freeι m K`. -/
noncomputable def freeIhomLevelHom (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    (n : ℕ) : ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.obj (mk n) ⟶
      (ihom K).obj (X.functor.obj (mk (m + n))) :=
  DayFunctor.π ((free m).obj K) X (mk n) (mk m) ≫
    (MonoidalClosed.pre (freeι m K)).app (X.functor.obj (mk (m + n)))

/-- Definitional expansion of `freeIhomLevelHom m K X n`. -/
lemma freeIhomLevelHom_def (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0}) (n : ℕ) :
    freeIhomLevelHom m K X n = DayFunctor.π ((free m).obj K) X (mk n) (mk m) ≫
        (MonoidalClosed.pre (freeι m K)).app (X.functor.obj (mk (m + n))) := by rfl

private noncomputable def freeIhomLevelInv (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (n : ℕ) :
    (ihom K).obj (X.functor.obj (mk (m + n))) ⟶
      ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.obj (mk n) :=
  let M := (ihom K).obj (X.functor.obj (mk (m + n)))
  let g₀ : K ⟶ (rightShiftIhom M X n).functor.obj (mk m) := flipCurry (𝟙 M)
  let α : (free m).obj K ⟶ rightShiftIhom M X n :=
    ((freeEvaluationAdjunction m).homEquiv K (rightShiftIhom M X n)).symm g₀
  Wedge.IsLimit.lift ((DayFunctor.dayConvolutionInternalHom ((free m).obj K) X).isLimitWedge (mk n))
    (fun j ↦ flipCurry (α.natTrans.app j)) fun ⦃_ _⦄ τ ↦ by
      have hflip := congrArg flipCurry (α.natTrans.naturality τ)
      rw [flipCurry_comp_left, flipCurry_comp_ihom_map] at hflip; exact hflip.symm

private lemma freeIhomLevelInv_comp_π (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (n : ℕ) (j : FiniteBijection) :
    let M := (ihom K).obj (X.functor.obj (mk (m + n)))
    let g₀ : K ⟶ (rightShiftIhom M X n).functor.obj (mk m) := flipCurry (𝟙 M)
    let α : (free m).obj K ⟶ rightShiftIhom M X n :=
      ((freeEvaluationAdjunction m).homEquiv K (rightShiftIhom M X n)).symm g₀
    freeIhomLevelInv m K X n ≫ DayFunctor.π ((free m).obj K) X (mk n) j =
      flipCurry (α.natTrans.app j) := by
  let ℌ := DayFunctor.dayConvolutionInternalHom ((free m).obj K) X
  let M := (ihom K).obj (X.functor.obj (mk (m + n)))
  let g₀ : K ⟶ (rightShiftIhom M X n).functor.obj (mk m) := flipCurry (𝟙 M)
  let α : (free m).obj K ⟶ rightShiftIhom M X n :=
    ((freeEvaluationAdjunction m).homEquiv K (rightShiftIhom M X n)).symm g₀
  have h := Wedge.IsLimit.lift_ι (ℌ.isLimitWedge (mk n))
    (fun j ↦ flipCurry (α.natTrans.app j)) (fun ⦃_ _⦄ τ ↦ by
      have hflip := congrArg flipCurry (α.natTrans.naturality τ)
      rw [flipCurry_comp_left, flipCurry_comp_ihom_map] at hflip; exact hflip.symm) j
  change freeIhomLevelInv m K X n ≫ ℌ.π (mk n) j = flipCurry (α.natTrans.app j) at h
  rwa [DayFunctor.dayConvolutionInternalHom_π] at h

/-- The Day internal-hom level comparison `freeIhomLevelHom m K X n` is an isomorphism. -/
instance isIso_freeIhomLevelHom (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    (n : ℕ) : IsIso (freeIhomLevelHom m K X n) := by
  let M := (ihom K).obj (X.functor.obj (mk (m + n)))
  let g₀ : K ⟶ (rightShiftIhom M X n).functor.obj (mk m) := flipCurry (𝟙 M)
  let α : (free m).obj K ⟶ rightShiftIhom M X n :=
    ((freeEvaluationAdjunction m).homEquiv K (rightShiftIhom M X n)).symm g₀
  have hαm : freeι m K ≫ α.natTrans.app (mk m) = g₀ := freeι_comp_homEquiv_symm m g₀
  refine ⟨⟨freeIhomLevelInv m K X n, ?_, ?_⟩⟩
  · apply DayFunctor.π_hom_ext; intro j
    rw [Category.assoc, freeIhomLevelInv_comp_π, Category.id_comp]
    let Hn := ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.obj (mk n)
    let u₁ : (free m).obj K ⟶ rightShiftIhom Hn X n := .mk
      { app i := α.natTrans.app i ≫ (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app
            (X.functor.obj (i ⊗ mk n))
        naturality ⦃i i'⦄ τ := by
          have hα : ((free m).obj K).functor.map τ ≫ α.natTrans.app i' = α.natTrans.app i ≫
              (ihom M).map (X.functor.map (τ ▷ mk n)) :=
            α.natTrans.naturality τ
          change ((free m).obj K).functor.map τ ≫ (α.natTrans.app i' ≫
              (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app (X.functor.obj (i' ⊗ mk n))) =
            (α.natTrans.app i ≫ (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app
              (X.functor.obj (i ⊗ mk n))) ≫ (ihom Hn).map (X.functor.map (τ ▷ mk n))
          rw [← Category.assoc, hα, Category.assoc, ← MonoidalClosed.pre_comm_ihom_map,
            Category.assoc] }
    let u₂ : (free m).obj K ⟶ rightShiftIhom Hn X n := .mk
      { app i := flipCurry (DayFunctor.π ((free m).obj K) X (mk n) i)
        naturality ⦃_ _⦄ τ := by
          have hw := congrArg flipCurry (DayFunctor.π_comp_ihom_map ((free m).obj K) X (mk n) τ)
          rw [flipCurry_comp_ihom_map, flipCurry_comp_pre] at hw; exact hw.symm }
    have hu : u₁ = u₂ := by
      apply ((freeEvaluationAdjunction m).homEquiv K (rightShiftIhom Hn X n)).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, freeEvaluationAdjunction_unit_app]
      have hlhs : freeι m K ≫ u₁.natTrans.app (mk m) = flipCurry (𝟙 M) ≫
          (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app
            (X.functor.obj (mk (m + n))) := by
        change freeι m K ≫ (α.natTrans.app (mk m) ≫
            (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app (X.functor.obj (mk (m + n)))) = _
        rw [← Category.assoc, hαm]
      have hrhs : flipCurry (𝟙 M) ≫ (MonoidalClosed.pre (freeIhomLevelHom m K X n)).app
            (X.functor.obj (mk (m + n))) =
          freeι m K ≫ u₂.natTrans.app (mk m) := by
        rw [← flipCurry_comp_left (freeIhomLevelHom m K X n) (𝟙 M), Category.comp_id,
          freeIhomLevelHom_def, flipCurry_comp_pre]
      exact hlhs.trans hrhs
    exact (flipCurry_comp_pre (freeIhomLevelHom m K X n) (α.natTrans.app j)).symm.trans
      ((congrArg (fun g : (free m).obj K ⟶ rightShiftIhom Hn X n ↦ flipCurry (g.natTrans.app j))
        hu).trans (flipCurry_flipCurry _))
  · rw [freeIhomLevelHom_def, ← Category.assoc, freeIhomLevelInv_comp_π]
    exact (flipCurry_comp_left (freeι m K) (α.natTrans.app (mk m))).symm.trans
      ((congrArg flipCurry hαm).trans (flipCurry_flipCurry (𝟙 M)))

/-- Level isomorphism `Hom(G_m(K), X)_n ≅ Map_*(K, X_{m+n})` for the Day internal hom. -/
noncomputable def freeIhomLevelIso (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    (n : ℕ) : ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.obj (mk n) ≅
      (ihom K).obj (X.functor.obj (mk (m + n))) :=
  asIso (freeIhomLevelHom m K X n)

/-- Forward morphism of `freeIhomLevelIso m K X n`. -/
@[simp] lemma freeIhomLevelIso_hom (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    (n : ℕ) : (freeIhomLevelIso m K X n).hom = freeIhomLevelHom m K X n := by rfl

/-- Equivariance of `freeIhomLevelIso` for bijections `σ : mk n ⟶ mk n'`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma map_comp_freeIhomLevelIso_hom (m : ℕ) (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    {n n' : ℕ} (σ : mk n ⟶ mk n') :
    ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.map σ ≫
        (freeIhomLevelIso m K X n').hom = (freeIhomLevelIso m K X n).hom ≫
        (ihom K).map (X.functor.map (mk m ◁ σ)) := by
  rw [freeIhomLevelIso_hom, freeIhomLevelIso_hom, freeIhomLevelHom_def, freeIhomLevelHom_def,
    DayFunctor.map_natTrans_app_comp_π_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (MonoidalClosed.pre_comm_ihom_map (freeι m K) _).symm

/-- Naturality of `freeIhomLevelIso` in `X`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeIhomLevelIso_hom_naturality (m : ℕ) (K : PointedSSet.{0}) {X Y : SymmetricSequence.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    ((DayFunctor.internalHom ((free m).obj K)).map f).natTrans.app (mk n) ≫
        (freeIhomLevelIso m K Y n).hom = (freeIhomLevelIso m K X n).hom ≫
        (ihom K).map (f.natTrans.app (mk (m + n))) := by
  rw [freeIhomLevelIso_hom, freeIhomLevelIso_hom, freeIhomLevelHom_def, freeIhomLevelHom_def,
    DayFunctor.internalHom_map_natTrans_app_comp_π_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (MonoidalClosed.pre_comm_ihom_map (freeι m K) _).symm

/-- Contravariant naturality of `freeIhomLevelIso` along `f : K ⟶ K'`. -/
@[reassoc] lemma freeIhomLevelIso_hom_naturality_left (m : ℕ) {K K' : PointedSSet.{0}} (f : K ⟶ K')
    (X : SymmetricSequence.{0}) (n : ℕ) :
    ((MonoidalClosed.pre ((free m).map f)).app X).natTrans.app (mk n) ≫
        (freeIhomLevelIso m K X n).hom = (freeIhomLevelIso m K' X n).hom ≫
        (MonoidalClosed.pre f).app (X.functor.obj (mk (m + n))) := by
  let p : (DayFunctor.internalHom ((free m).obj K')).obj X ⟶
      (DayFunctor.internalHom ((free m).obj K)).obj X := (MonoidalClosed.pre ((free m).map f)).app X
  have hp : p.natTrans.app (mk n) ≫ DayFunctor.π ((free m).obj K) X (mk n) (mk m) =
      DayFunctor.π ((free m).obj K') X (mk n) (mk m) ≫
        (MonoidalClosed.pre (((free m).map f).natTrans.app (mk m))).app
          (X.functor.obj (mk (m + n))) :=
    dayPre_app_natTrans_app_comp_π ((free m).map f) X (mk n) (mk m)
  change p.natTrans.app (mk n) ≫ (freeIhomLevelIso m K X n).hom = _
  rw [freeIhomLevelIso_hom, freeIhomLevelIso_hom, freeIhomLevelHom_def, freeIhomLevelHom_def,
    ← Category.assoc, hp, Category.assoc, Category.assoc]
  have h := congrArg (fun g ↦ (MonoidalClosed.pre g).app
    (X.functor.obj (mk (m + n)))) (freeι_naturality m f)
  rw [MonoidalClosed.pre_map, MonoidalClosed.pre_map, NatTrans.comp_app, NatTrans.comp_app] at h
  exact congrArg (DayFunctor.π ((free m).obj K') X (mk n) (mk m) ≫ ·) h.symm

/-- Natural isomorphism `Hom(G_m(K), -) ≅ Sh_m^K` on `SymmetricSequence`. -/
noncomputable def freeIhomIso (m : ℕ) (K : PointedSSet.{0}) :
    DayFunctor.internalHom ((free m).obj K) ≅ shiftedIhom m K :=
  NatIso.ofComponents (fun X ↦
      { hom := .mk { app c := (freeIhomLevelIso m K X c.len).hom
                     naturality ⦃_ _⦄ σ := map_comp_freeIhomLevelIso_hom m K X σ }
        inv := .mk
          { app c := (freeIhomLevelIso m K X c.len).inv
            naturality ⦃c c'⦄ σ := by
              rcases c with ⟨n⟩; rcases c' with ⟨n'⟩
              change (ihom K).map (X.functor.map (mk m ◁ σ)) ≫
                  (freeIhomLevelIso m K X n').inv = (freeIhomLevelIso m K X n).inv ≫
                  ((DayFunctor.internalHom ((free m).obj K)).obj X).functor.map σ
              rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
              exact (map_comp_freeIhomLevelIso_hom m K X σ).symm }
        hom_inv_id := by
          apply DayFunctor.hom_ext; apply NatTrans.ext; funext ⟨n⟩
          exact (freeIhomLevelIso m K X n).hom_inv_id
        inv_hom_id := by
          apply DayFunctor.hom_ext; apply NatTrans.ext; funext ⟨n⟩
          exact (freeIhomLevelIso m K X n).inv_hom_id })
    fun f ↦ by
      apply DayFunctor.hom_ext; apply NatTrans.ext; funext ⟨n⟩
      exact freeIhomLevelIso_hom_naturality m K f n

/-- Level-`n` forward component of `freeIhomIso m K`. -/
@[simp] lemma freeIhomIso_hom_app_natTrans_app (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (n : ℕ) :
    ((freeIhomIso m K).hom.app X).natTrans.app (mk n) = (freeIhomLevelIso m K X n).hom := by rfl

/-- Level-`n` inverse component of `freeIhomIso m K`. -/
@[simp] lemma freeIhomIso_inv_app_natTrans_app (m : ℕ) (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (n : ℕ) :
    ((freeIhomIso m K).inv.app X).natTrans.app (mk n) = (freeIhomLevelIso m K X n).inv := by rfl

/-- At `m = 0`, `freeIhomLevelIso` followed by `(λ_ (mk n)).hom` equals `freeZeroIhomLevelIso`. -/
@[reassoc] lemma freeIhomLevelIso_zero_comp_map_leftUnitor (K : PointedSSet.{0})
    (X : SymmetricSequence.{0}) (n : ℕ) : (freeIhomLevelIso 0 K X n).hom ≫
      (ihom K).map (X.functor.map (λ_ (mk n)).hom) = (freeZeroIhomLevelIso K X n).hom := by
  apply MonoidalClosed.uncurry_injective
  let F0 : SymmetricSequence.{0} := (free 0).obj K
  let H : SymmetricSequence.{0} := (DayFunctor.internalHom F0).obj X; let l0 : mk 0 ⊗ mk n ⟶ mk n :=
    (λ_ (mk n)).hom
  have hev := (DayFunctor.ev F0 X).natTrans.naturality l0; dsimp only [l0] at hev
  rw [MonoidalClosed.uncurry_natural_right, freeIhomLevelIso_hom, freeIhomLevelHom_def,
    MonoidalClosed.uncurry_pre_app, ← DayFunctor.η_app_comp_ev_natTrans_app F0 X, Category.assoc,
    Category.assoc, ← hev, MonoidalClosed.uncurry_eq,
    whiskerLeft_freeZeroIhomLevelIso_hom_comp_ev, tensorFreeZeroι_def]
  have hρ := η_app_comp_map_rightUnitor H F0 n
  have hbr := DayFunctor.η_app_comp_braiding_inv_natTrans_app F0 H (mk n) (mk 0)
  change freeι 0 K ▷ H.functor.obj (mk n) ≫ (DayFunctor.η F0 H).app (mk 0, mk n) ≫
      (F0 ⊗ H).functor.map (λ_ (mk n)).hom ≫ (DayFunctor.ev F0 X).natTrans.app (mk n) =
    (β_ K (H.functor.obj (mk n))).hom ≫ (H.functor.obj (mk n) ◁ freeι 0 K ≫
        (DayFunctor.η H F0).app (mk n, mk 0) ≫ (H ⊗ F0).functor.map (ρ_ (mk n)).hom) ≫
      (β_ F0 H).inv.natTrans.app (mk n ⊗ mk 0) ≫ (DayFunctor.ev F0 X).natTrans.app (mk n)
  simp only [Category.assoc]; rw [reassoc_of% hρ, reassoc_of% hbr]
  have hbij : (β_ (mk n) (mk 0)).inv = (λ_ (mk n)).hom := by
    apply FiniteBijection.hom_ext; intro i
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right j =>
      exact (FiniteBijection.toEquiv_braiding_inv_natAdd (mk n) (mk 0) j).trans
        (FiniteBijection.toEquiv_leftUnitor_hom_natAdd (mk n) j).symm
  rw [hbij, ← SymmetricCategory.braiding_swap_eq_inv_braiding
    (F0.functor.obj (mk 0)) (H.functor.obj (mk n)),
    ← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]

end SymmetricSequence

end TauCeti
