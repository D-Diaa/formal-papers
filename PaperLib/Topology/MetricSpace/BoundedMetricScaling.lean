module

public import PaperLib.Topology.MetricSpace.BoundedCompleteCat

/-!
# Graded Comonad Structure and Adjunction for Metric Rescaling

Develops the $[0, \infty]$-graded comonad structure on the symmetric monoidal closed category
`CategoryTheory.BoundedCompleteMetricCat` induced by metric rescaling `r ↦ BoundedScaled r -`.

We prove that rescaling preserves binary products (all `s : ℝ≥0∞`) and binary coproducts
(`1 ≤ r`), construct the seven natural transformations of the $[0, \infty]$-graded comonad
(`scaleTensorHom`, `scaleUnitHom`, `scaleCopyHom`, `scaleWeakenHom`, `scaleAssocHom`,
`scaleCounitHom`, and `scaleMonoHom`) with bundled `NatTrans` forms and exact isomorphism criteria,
establish the adjunction `scaleFunctor r ⊣ scaleFunctor r⁻¹` for `1 ≤ r < ⊤`, and prove sharpness
witnesses on the two-point discrete space. All results are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.BoundedCompleteMetricCat.scaleObj`, `scaleMap`, `scaleFunctor`: metric
  rescaling endofunctors indexed by `r : ℝ≥0∞`.
- `CategoryTheory.BoundedCompleteMetricCat.scaleProdIso`, `scaleCoprodIso`: preservation of binary
  products (all `s : ℝ≥0∞`) and binary coproducts (`1 ≤ r`).
- `CategoryTheory.BoundedCompleteMetricCat.scaleWeakenHom`, `scaleWeakenNatTrans`,
  `scaleZeroIsoUnit`, `scaleUnitHom`, `scaleUnitIso`: weakening, zero collapse, and unit
  preservation.
- `CategoryTheory.BoundedCompleteMetricCat.scaleTensorHom`, `scaleTensorNatTrans`,
  `scaleTensorIso`, `isIso_scaleTensorHom`, `scaleCopyHom`, `scaleCopyNatTrans`,
  `scaleCopyHom_zero_left`: lax monoidal tensor comparison and graded duplication.
- `CategoryTheory.BoundedCompleteMetricCat.scaleAssocHom`, `scaleAssocNatTrans`, `scaleAssocIso`,
  `isIso_scaleAssocHom`, `scaleCounitHom`, `scaleCounitNatTrans`, `scaleOneIso`, `scaleMonoHom`,
  `scaleMonoNatTrans`, `scaleMonoHom_zero_eq`: comultiplication, counit, and subtyping.
- `CategoryTheory.BoundedCompleteMetricCat.scaleAdj`: adjunction
  `scaleFunctor r ⊣ scaleFunctor r⁻¹` for `1 ≤ r` and `r ≠ ⊤`.
- `CategoryTheory.BoundedCompleteMetricCat.not_isIso_scaleAssocHom_half_two`,
  `not_isIso_scaleTensorHom_half`: sharpness witnesses on `discreteObj Bool`.
-/

public section

open CategoryTheory Metric
open scoped ENNReal MonoidalCategory

universe u

namespace CategoryTheory.BoundedCompleteMetricCat

/-! ### Private Helpers -/

private theorem dist_mk_le_toReal_mul {r : ℝ≥0∞} (hr : r ≠ ⊤) {X : Type u} [MetricSpace X]
    (x y : X) : dist (BoundedScaled.mk r x) (BoundedScaled.mk r y) ≤ r.toReal * dist x y := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hr]; exact min_le_left _ _

private theorem min_add_one_le_min_min_add_min_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (x + y) 1 ≤ min (min x 1 + min y 1) 1 := by
  by_cases hx1 : 1 ≤ x
  · have h1 : (1 : ℝ) ≤ 1 + min y 1 := by linarith [le_min hy zero_le_one]
    rw [min_eq_right hx1, min_eq_right h1]; exact min_le_right _ _
  · by_cases hy1 : 1 ≤ y
    · have h1 : (1 : ℝ) ≤ min x 1 + 1 := by linarith [le_min hx zero_le_one]
      rw [min_eq_right hy1, min_eq_right h1]; exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge hx1), min_eq_left (le_of_not_ge hy1)]

private theorem one_le_toReal_of_one_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr1

private theorem toReal_le_one_of_le_one {s : ℝ≥0∞} (hs1 : s ≤ 1) : s.toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs1

private def scaleLift₂ {r : ℝ≥0∞} {X Y : Type u} {β : Type*} (f : X → Y → β)
    (hf : ∀ x₁ x₂ y₁ y₂, (r = 0 ∨ x₁ = x₂) → (r = 0 ∨ y₁ = y₂) → f x₁ y₁ = f x₂ y₂)
    (p : BoundedScaled r X) (q : BoundedScaled r Y) : β :=
  BoundedScaled.lift
    (fun x ↦ BoundedScaled.lift (f x) (fun y₁ y₂ hy ↦ hf x x y₁ y₂ (Or.inr rfl) hy) q)
    (fun x₁ x₂ hx ↦ BoundedScaled.ind (fun y ↦ by
      simp only [BoundedScaled.lift_mk]; exact hf x₁ x₂ y y hx (Or.inr rfl)) q) p

private theorem scaleLift₂_mk {r : ℝ≥0∞} {X Y : Type u} {β : Type*} (f : X → Y → β)
    {hf : ∀ x₁ x₂ y₁ y₂, (r = 0 ∨ x₁ = x₂) → (r = 0 ∨ y₁ = y₂) → f x₁ y₁ = f x₂ y₂}
    (x : X) (y : Y) :
    scaleLift₂ f hf (BoundedScaled.mk r x) (BoundedScaled.mk r y) = f x y := by
  simp only [scaleLift₂, BoundedScaled.lift_mk]

private theorem mkHom_ofDistLe_apply {X Y : BoundedCompleteMetricCat.{u}} (f : X → Y)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) (x : X) :
    ConcreteCategory.hom (C := BoundedCompleteMetricCat)
      (Hom.mk (NonExpansiveMap.ofDistLe f hf) : X ⟶ Y) x = f x :=
  NonExpansiveMap.ofDistLe_apply f hf x

/-! ### Scaling Functor -/

/-- Object-level rescaling `X ↦ BoundedScaled r X` in `BoundedCompleteMetricCat`. -/
@[reducible, expose]
noncomputable def scaleObj (r : ℝ≥0∞) (X : BoundedCompleteMetricCat.{u}) :
    BoundedCompleteMetricCat.{u} := of (BoundedScaled r X)

theorem scaleObj_def (r : ℝ≥0∞) (X : BoundedCompleteMetricCat.{u}) :
    scaleObj r X = of (BoundedScaled r X) := by rfl

/-- Morphism-level rescaling `f ↦ BoundedScaled.map r f` in `BoundedCompleteMetricCat`. -/
noncomputable def scaleMap (r : ℝ≥0∞) {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    scaleObj r X ⟶ scaleObj r Y := ⟨BoundedScaled.map r f.hom'⟩

theorem scaleMap_def (r : ℝ≥0∞) {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    scaleMap r f = ⟨BoundedScaled.map r f.hom'⟩ := by rfl

@[simp, grind =]
theorem scaleMap_apply (r : ℝ≥0∞) {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) (x : X) :
    scaleMap r f (BoundedScaled.mk r x) = BoundedScaled.mk r (f x) :=
  BoundedScaled.map_mk r f.hom' x

@[simp]
theorem scaleMap_id (r : ℝ≥0∞) (X : BoundedCompleteMetricCat.{u}) :
    scaleMap r (𝟙 X) = 𝟙 (scaleObj r X) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [scaleMap_apply, BoundedCompleteMetricCat.id_apply, BoundedCompleteMetricCat.id_apply]) p

@[simp]
theorem scaleMap_comp (r : ℝ≥0∞) {X Y Z : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scaleMap r (f ≫ g) = scaleMap r f ≫ scaleMap r g :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, scaleMap_apply, scaleMap_apply, scaleMap_apply,
      BoundedCompleteMetricCat.comp_apply]) p

/-- Metric rescaling endofunctor on `BoundedCompleteMetricCat` indexed by `r : ℝ≥0∞`. -/
@[reducible, expose]
noncomputable def scaleFunctor (r : ℝ≥0∞) :
    BoundedCompleteMetricCat.{u} ⥤ BoundedCompleteMetricCat.{u} where
  obj X := scaleObj r X
  map f := scaleMap r f
  map_id X := scaleMap_id r X
  map_comp f g := scaleMap_comp r f g

@[simp]
theorem scaleFunctor_obj (r : ℝ≥0∞) (X : BoundedCompleteMetricCat.{u}) :
    (scaleFunctor r).obj X = scaleObj r X := by rfl

@[simp]
theorem scaleFunctor_map (r : ℝ≥0∞) {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    (scaleFunctor r).map f = scaleMap r f := by rfl

private theorem eqToHom_scaleObj_mk {r r' : ℝ≥0∞} (h : r = r')
    (A : BoundedCompleteMetricCat.{u}) (a : A) :
    eqToHom (congrArg (fun t ↦ scaleObj t A) h) (BoundedScaled.mk r a) = BoundedScaled.mk r' a := by
  subst h; rfl

/-! ### Preservation of Binary Products and Coproducts -/

/-- Rescaling preserves binary products for every `s : ℝ≥0∞`. -/
noncomputable def scaleProdIso (s : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) :
    prodObj (scaleObj s A) (scaleObj s B) ≅ scaleObj s (prodObj A B) where
  hom :=
    ⟨NonExpansiveMap.ofDistLe
      (fun p ↦ scaleLift₂ (fun a b ↦ BoundedScaled.mk s (a, b))
        (fun _ _ _ _ hx hy ↦ BoundedScaled.mk_eq_mk_iff.mpr <|
          hx.elim Or.inl fun h1 ↦ hy.elim Or.inl fun h2 ↦ Or.inr (by rw [h1, h2])) p.1 p.2)
      fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦
        BoundedScaled.ind (fun a' ↦ BoundedScaled.ind (fun b' ↦ by
          classical
          simp only [scaleLift₂_mk, Prod.dist_eq]
          by_cases hs0 : s = 0
          · subst hs0; simp
          · by_cases hstop : s = ⊤
            · subst hstop; simp only [BoundedScaled.dist_mk_top]
              by_cases ha : a = a'
              · by_cases hb : b = b' <;> simp [ha, hb]
              · simp [ha]
            · simp only [BoundedScaled.dist_mk_of_ne_zero_ne_top hs0 hstop, Prod.dist_eq]
              rw [mul_max_of_nonneg _ _ ENNReal.toReal_nonneg, min_max_distrib_right]) q₂) q₁)
        p₂) p₁⟩
  inv := prodLift (scaleMap s (prodFst A B)) (scaleMap s (prodSnd A B))
  hom_inv_id := hom_ext fun ⟨p₁, p₂⟩ ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      mkHom_ofDistLe_apply, scaleLift₂_mk, prodLift_apply, scaleMap_apply, scaleMap_apply,
      prodFst_apply, prodSnd_apply]) p₂) p₁
  inv_hom_id := hom_ext fun p ↦ BoundedScaled.ind (fun x ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply, prodLift_apply,
      scaleMap_apply, scaleMap_apply, prodFst_apply, prodSnd_apply, mkHom_ofDistLe_apply,
      scaleLift₂_mk]) p

@[simp, grind =]
theorem scaleProdIso_hom_apply (s : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) (a : A) (b : B) :
    (scaleProdIso s A B).hom (BoundedScaled.mk s a, BoundedScaled.mk s b) =
      BoundedScaled.mk s (a, b) := by
  dsimp only [scaleProdIso]
  rw [mkHom_ofDistLe_apply, scaleLift₂_mk]

@[simp, grind =]
theorem scaleProdIso_inv_apply (s : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) (p : prodObj A B) :
    (scaleProdIso s A B).inv (BoundedScaled.mk s p) =
      (BoundedScaled.mk s p.1, BoundedScaled.mk s p.2) := by
  change prodLift (scaleMap s (prodFst A B)) (scaleMap s (prodSnd A B)) (BoundedScaled.mk s p) = _
  rw [prodLift_apply, scaleMap_apply, scaleMap_apply, prodFst_apply, prodSnd_apply]

/-- Rescaling by `r ≥ 1` preserves binary coproducts. -/
noncomputable def scaleCoprodIso {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u}) :
    coprodObj (scaleObj r A) (scaleObj r B) ≅ scaleObj r (coprodObj A B) where
  hom := coprodDesc (scaleMap r (coprodInl A B)) (scaleMap r (coprodInr A B))
  inv :=
    ⟨NonExpansiveMap.ofDistLe
      (BoundedScaled.lift
        (BoundedCoprod.elim (fun a ↦ BoundedCoprod.inl (BoundedScaled.mk r a))
          (fun b ↦ BoundedCoprod.inr (BoundedScaled.mk r b)))
        fun _ _ h ↦ by rw [h.resolve_left (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))])
      fun p q ↦ BoundedScaled.ind (fun x ↦ BoundedScaled.ind (fun y ↦ by
        classical
        have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
        simp only [BoundedScaled.lift_mk]
        refine BoundedCoprod.ind (fun a ↦ BoundedCoprod.ind (fun a' ↦ ?_) (fun b' ↦ ?_) y)
          (fun b ↦ BoundedCoprod.ind (fun a' ↦ ?_) (fun b' ↦ ?_) y) x
        · simp only [BoundedCoprod.elim_inl, BoundedCoprod.dist_inl_inl]
          by_cases hrtop : r = ⊤
          · subst hrtop; simp [BoundedCoprod.inl_inj]
          · simp [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, BoundedCoprod.dist_inl_inl]
        · simp only [BoundedCoprod.elim_inl, BoundedCoprod.elim_inr, BoundedCoprod.dist_inl_inr]
          by_cases hrtop : r = ⊤
          · subst hrtop; simp [BoundedCoprod.inl_ne_inr]
          · rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, BoundedCoprod.dist_inl_inr,
              mul_one, min_eq_right (one_le_toReal_of_one_le hr hrtop)]
        · simp only [BoundedCoprod.elim_inr, BoundedCoprod.elim_inl, dist_comm,
            BoundedCoprod.dist_inl_inr]
          by_cases hrtop : r = ⊤
          · subst hrtop; simp [BoundedCoprod.inl_ne_inr]
          · rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, BoundedCoprod.dist_inl_inr,
              mul_one, min_eq_right (one_le_toReal_of_one_le hr hrtop)]
        · simp only [BoundedCoprod.elim_inr, BoundedCoprod.dist_inr_inr]
          by_cases hrtop : r = ⊤
          · subst hrtop; simp [BoundedCoprod.inr_inj]
          · simp [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop,
              BoundedCoprod.dist_inr_inr]) q) p⟩
  hom_inv_id := hom_ext fun p ↦ BoundedCoprod.ind
    (fun q ↦ BoundedScaled.ind (fun a ↦ by
      rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply, coprodDesc_inl,
        scaleMap_apply, coprodInl_apply]
      change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inl a)) = _
      rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inl]) q)
    (fun q ↦ BoundedScaled.ind (fun b ↦ by
      rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply, coprodDesc_inr,
        scaleMap_apply, coprodInr_apply]
      change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inr b)) = _
      rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inr]) q) p
  inv_hom_id := hom_ext fun p ↦ BoundedScaled.ind (fun q ↦ BoundedCoprod.ind
    (fun a ↦ by
      rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply]
      change coprodDesc (scaleMap r (coprodInl A B)) (scaleMap r (coprodInr A B))
        (BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inl a))) = _
      rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inl, coprodDesc_inl, scaleMap_apply,
        coprodInl_apply])
    (fun b ↦ by
      rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply]
      change coprodDesc (scaleMap r (coprodInl A B)) (scaleMap r (coprodInr A B))
        (BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inr b))) = _
      rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inr, coprodDesc_inr, scaleMap_apply,
        coprodInr_apply]) q) p

@[simp, grind =]
theorem scaleCoprodIso_hom_inl {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u})
    (a : A) :
    (scaleCoprodIso hr A B).hom (BoundedCoprod.inl (BoundedScaled.mk r a)) =
      BoundedScaled.mk r (BoundedCoprod.inl a) := by
  change coprodDesc (scaleMap r (coprodInl A B)) (scaleMap r (coprodInr A B))
    (BoundedCoprod.inl (BoundedScaled.mk r a)) = _
  rw [coprodDesc_inl, scaleMap_apply, coprodInl_apply]

@[simp, grind =]
theorem scaleCoprodIso_hom_inr {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u})
    (b : B) :
    (scaleCoprodIso hr A B).hom (BoundedCoprod.inr (BoundedScaled.mk r b)) =
      BoundedScaled.mk r (BoundedCoprod.inr b) := by
  change coprodDesc (scaleMap r (coprodInl A B)) (scaleMap r (coprodInr A B))
    (BoundedCoprod.inr (BoundedScaled.mk r b)) = _
  rw [coprodDesc_inr, scaleMap_apply, coprodInr_apply]

@[simp, grind =]
theorem scaleCoprodIso_inv_inl {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u})
    (a : A) :
    (scaleCoprodIso hr A B).inv (BoundedScaled.mk r (BoundedCoprod.inl a)) =
      BoundedCoprod.inl (BoundedScaled.mk r a) := by
  change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inl a)) = _
  rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inl]

@[simp, grind =]
theorem scaleCoprodIso_inv_inr {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u})
    (b : B) :
    (scaleCoprodIso hr A B).inv (BoundedScaled.mk r (BoundedCoprod.inr b)) =
      BoundedCoprod.inr (BoundedScaled.mk r b) := by
  change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedCoprod.inr b)) = _
  rw [BoundedScaled.lift_mk, BoundedCoprod.elim_inr]

/-! ### The Seven Natural Transformations of the Graded Comonad -/

/-! #### Weakening (`w`), Zero Collapse, and Unit Preservation (`n`) -/

/-- Weakening morphism `w_A : scaleObj 0 A ⟶ unit`. -/
noncomputable def scaleWeakenHom (A : BoundedCompleteMetricCat.{u}) : scaleObj 0 A ⟶ unit :=
  toUnit (scaleObj 0 A)

theorem scaleWeakenHom_def (A : BoundedCompleteMetricCat.{u}) :
    scaleWeakenHom A = toUnit (scaleObj 0 A) := by rfl

@[simp, grind =]
theorem scaleWeakenHom_apply (A : BoundedCompleteMetricCat.{u}) (p : scaleObj 0 A) :
    scaleWeakenHom A p = PUnit.unit := by rfl

theorem scaleWeakenHom_naturality {A B : BoundedCompleteMetricCat.{u}} (f : A ⟶ B) :
    scaleMap 0 f ≫ scaleWeakenHom B = scaleWeakenHom A := hom_ext fun _ ↦ rfl

/-- Natural transformation `scaleFunctor 0 ⟶ const unit` given by weakening. -/
noncomputable def scaleWeakenNatTrans :
    scaleFunctor 0 ⟶ (Functor.const BoundedCompleteMetricCat.{u}).obj unit where
  app := scaleWeakenHom
  naturality _ _ _ := hom_ext fun _ ↦ rfl

@[simp]
theorem scaleWeakenNatTrans_app (A : BoundedCompleteMetricCat.{u}) :
    scaleWeakenNatTrans.app A = scaleWeakenHom A := by rfl

/-- At scale `0`, every nonempty space collapses isomorphically to `unit`. -/
noncomputable def scaleZeroIsoUnit (A : BoundedCompleteMetricCat.{u}) : scaleObj 0 A ≅ unit where
  hom := scaleWeakenHom A
  inv := ⟨NonExpansiveMap.const PUnit (BoundedScaled.mk 0 (Classical.arbitrary A))⟩
  hom_inv_id := hom_ext fun _ ↦ Subsingleton.elim _ _
  inv_hom_id := hom_ext fun _ ↦ Subsingleton.elim _ _

@[simp]
theorem scaleZeroIsoUnit_hom (A : BoundedCompleteMetricCat.{u}) :
    (scaleZeroIsoUnit A).hom = scaleWeakenHom A := by rfl

theorem scaleZeroIsoUnit_inv_apply (A : BoundedCompleteMetricCat.{u}) (u : unit) (a : A) :
    (scaleZeroIsoUnit A).inv u = BoundedScaled.mk 0 a := Subsingleton.elim _ _

/-- Unit comparison morphism `n_r : unit ⟶ scaleObj r unit`. -/
noncomputable def scaleUnitHom (r : ℝ≥0∞) : unit.{u} ⟶ scaleObj r unit.{u} :=
  ⟨NonExpansiveMap.const PUnit (BoundedScaled.mk r PUnit.unit)⟩

@[simp, grind =]
theorem scaleUnitHom_apply (r : ℝ≥0∞) (u : unit.{u}) :
    scaleUnitHom r u = BoundedScaled.mk r PUnit.unit := by rfl

/-- Scaling the terminal object `unit` yields an object isomorphic to `unit` for every `r`. -/
noncomputable def scaleUnitIso (r : ℝ≥0∞) : unit.{u} ≅ scaleObj r unit.{u} where
  hom := scaleUnitHom r
  inv := toUnit (scaleObj r unit.{u})
  hom_inv_id := hom_ext fun _ ↦ Subsingleton.elim _ _
  inv_hom_id := hom_ext fun p ↦ BoundedScaled.ind (fun x ↦ by cases x; rfl) p

@[simp]
theorem scaleUnitIso_hom (r : ℝ≥0∞) : (scaleUnitIso r).hom = scaleUnitHom r := by rfl

@[simp]
theorem scaleUnitIso_inv (r : ℝ≥0∞) : (scaleUnitIso r).inv = toUnit (scaleObj r unit.{u}) := by rfl

/-! #### Lax Monoidal Tensor Comparison (`m`) -/

/-- Lax monoidal multiplication `m_{r, A, B} : scaleObj r A ⊗ scaleObj r B ⟶ scaleObj r (A ⊗ B)`. -/
noncomputable def scaleTensorHom (r : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) :
    tensorObj (scaleObj r A) (scaleObj r B) ⟶ scaleObj r (tensorObj A B) :=
  ⟨NonExpansiveMap.ofDistLe
    (fun p ↦ scaleLift₂ (fun a b ↦ BoundedScaled.mk r (⟨a, b⟩ : BoundedTensor A B))
      (fun _ _ _ _ hx hy ↦ BoundedScaled.mk_eq_mk_iff.mpr <|
        hx.elim Or.inl fun h1 ↦ hy.elim Or.inl fun h2 ↦ Or.inr (by rw [h1, h2])) p.fst p.snd)
    fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦
      BoundedScaled.ind (fun a' ↦ BoundedScaled.ind (fun b' ↦ by
        classical
        simp only [scaleLift₂_mk, BoundedTensor.dist_eq]
        by_cases hr0 : r = 0
        · subst hr0; simp
        · by_cases hrtop : r = ⊤
          · subst hrtop; simp only [BoundedScaled.dist_mk_top]
            by_cases ha : a = a'
            · by_cases hb : b = b' <;> simp [ha, hb]
            · have hne : (⟨a, b⟩ : BoundedTensor A B) ≠ ⟨a', b'⟩ :=
                fun h ↦ ha (congrArg BoundedTensor.fst h)
              simp only [ha, ↓reduceIte, hne]; split_ifs <;> norm_num
          · simp only [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, BoundedTensor.dist_eq]
            have hr_nn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
            have hstep : min (r.toReal * min (dist a a' + dist b b') 1) 1 ≤
                min (r.toReal * dist a a' + r.toReal * dist b b') 1 := by
              rw [← mul_add]
              exact min_le_min_right 1 (mul_le_mul_of_nonneg_left (min_le_left _ _) hr_nn)
            exact hstep.trans (min_add_one_le_min_min_add_min_one
              (mul_nonneg hr_nn dist_nonneg) (mul_nonneg hr_nn dist_nonneg))) q₂) q₁) p₂) p₁⟩

@[simp, grind =]
theorem scaleTensorHom_apply (r : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) (a : A) (b : B) :
    scaleTensorHom r A B ⟨BoundedScaled.mk r a, BoundedScaled.mk r b⟩ =
      BoundedScaled.mk r ⟨a, b⟩ := by
  dsimp only [scaleTensorHom]
  rw [mkHom_ofDistLe_apply, scaleLift₂_mk]

theorem scaleTensorHom_apply_of_ne_zero {r : ℝ≥0∞} (hr : r ≠ 0)
    (A B : BoundedCompleteMetricCat.{u}) (p : tensorObj (scaleObj r A) (scaleObj r B)) :
    scaleTensorHom r A B p =
      BoundedScaled.mk r ⟨BoundedScaled.unmk hr p.fst, BoundedScaled.unmk hr p.snd⟩ := by
  rcases p with ⟨p₁, p₂⟩
  refine BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦ ?_) p₂) p₁
  rw [scaleTensorHom_apply, BoundedScaled.unmk_mk, BoundedScaled.unmk_mk]

theorem scaleTensorHom_zero_eq (A B : BoundedCompleteMetricCat.{u}) :
    scaleTensorHom 0 A B =
      toUnit (tensorObj (scaleObj 0 A) (scaleObj 0 B)) ≫ (scaleZeroIsoUnit (tensorObj A B)).inv :=
  hom_ext fun _ ↦ Subsingleton.elim _ _

theorem scaleTensorHom_naturality (r : ℝ≥0∞) {A A' B B' : BoundedCompleteMetricCat.{u}}
    (f : A ⟶ A') (g : B ⟶ B') :
    tensorHom (scaleMap r f) (scaleMap r g) ≫ scaleTensorHom r A' B' =
      scaleTensorHom r A B ≫ scaleMap r (tensorHom f g) :=
  hom_ext fun ⟨p₁, p₂⟩ ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply, tensorHom_apply,
      scaleMap_apply, scaleMap_apply, scaleTensorHom_apply, scaleTensorHom_apply, scaleMap_apply,
      tensorHom_apply]) p₂) p₁

/-- Bundled bifunctor natural transformation for `scaleTensorHom`. -/
noncomputable def scaleTensorNatTrans (r : ℝ≥0∞) :
    (scaleFunctor r ⋙ tensorBifunctor) ⋙
      (Functor.whiskeringLeft _ _ _).obj (scaleFunctor r) ⟶
    tensorBifunctor ⋙ (Functor.whiskeringRight _ _ _).obj (scaleFunctor r) where
  app A :=
    { app := fun B ↦ scaleTensorHom r A B
      naturality := fun _ _ g ↦ by
        simpa [scaleMap_id] using scaleTensorHom_naturality r (𝟙 A) g }
  naturality _ _ f := NatTrans.ext (funext fun B ↦ by
    simpa [scaleMap_id] using scaleTensorHom_naturality r f (𝟙 B))

@[simp]
theorem scaleTensorNatTrans_app_app (r : ℝ≥0∞) (A B : BoundedCompleteMetricCat.{u}) :
    ((scaleTensorNatTrans r).app A).app B = scaleTensorHom r A B := by rfl

/-- For `1 ≤ r`, `scaleTensorHom r A B` is an isomorphism. -/
noncomputable def scaleTensorIso {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u}) :
    tensorObj (scaleObj r A) (scaleObj r B) ≅ scaleObj r (tensorObj A B) where
  hom := scaleTensorHom r A B
  inv :=
    ⟨NonExpansiveMap.ofDistLe
      (BoundedScaled.lift
        (fun p : BoundedTensor A B ↦ ⟨BoundedScaled.mk r p.fst, BoundedScaled.mk r p.snd⟩)
        fun _ _ h ↦ by rw [h.resolve_left (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))])
      fun p q ↦ BoundedScaled.ind (fun u ↦ BoundedScaled.ind (fun v ↦ by
        classical
        have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
        simp only [BoundedScaled.lift_mk, BoundedTensor.dist_eq]
        by_cases hrtop : r = ⊤
        · subst hrtop; simp only [BoundedScaled.dist_mk_top]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv]
        · simp only [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, BoundedTensor.dist_eq]
          by_cases hsum : 1 ≤ dist u.fst v.fst + dist u.snd v.snd
          · rw [min_eq_right hsum, mul_one, min_eq_right (one_le_toReal_of_one_le hr hrtop)]
            exact min_le_right _ _
          · rw [min_eq_left (le_of_not_ge hsum), mul_add]
            exact min_le_min_right 1 (add_le_add (min_le_left _ _) (min_le_left _ _))) q) p⟩
  hom_inv_id := hom_ext fun ⟨p₁, p₂⟩ ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun b ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleTensorHom_apply, mkHom_ofDistLe_apply, BoundedScaled.lift_mk]) p₂) p₁
  inv_hom_id := hom_ext fun p ↦ BoundedScaled.ind (fun u ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply]
    change scaleTensorHom r A B (BoundedScaled.lift _ _ (BoundedScaled.mk r u)) = _
    rw [BoundedScaled.lift_mk, scaleTensorHom_apply]) p

@[simp]
theorem scaleTensorIso_hom {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u}) :
    (scaleTensorIso hr A B).hom = scaleTensorHom r A B := by rfl

@[simp, grind =]
theorem scaleTensorIso_inv_apply {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u})
    (p : tensorObj A B) :
    (scaleTensorIso hr A B).inv (BoundedScaled.mk r p) =
      ⟨BoundedScaled.mk r p.fst, BoundedScaled.mk r p.snd⟩ :=
  BoundedScaled.lift_mk _ _ p

/-- `scaleTensorHom r A B` is an isomorphism whenever `1 ≤ r`. -/
theorem isIso_scaleTensorHom {r : ℝ≥0∞} (hr : 1 ≤ r) (A B : BoundedCompleteMetricCat.{u}) :
    IsIso (scaleTensorHom r A B) := by rw [← scaleTensorIso_hom hr A B]; infer_instance

/-! #### Duplication / Copying (`c`) -/

/-- Graded duplication morphism `c_{r, s, A} : scaleObj (r + s) A ⟶ scaleObj r A ⊗ scaleObj s A`. -/
noncomputable def scaleCopyHom (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleObj (r + s) A ⟶ tensorObj (scaleObj r A) (scaleObj s A) :=
  ⟨NonExpansiveMap.ofDistLe
    (BoundedScaled.lift (fun a ↦ ⟨BoundedScaled.mk r a, BoundedScaled.mk s a⟩)
      fun _ _ h ↦ by
        rcases h with h0 | rfl
        · rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩
          exact BoundedTensor.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        · rfl)
    fun p q ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun a' ↦ by
      classical
      simp only [BoundedScaled.lift_mk, BoundedTensor.dist_eq]
      by_cases haa' : a = a'
      · subst haa'; simp
      · by_cases hrs0 : r + s = 0
        · rcases add_eq_zero.mp hrs0 with ⟨rfl, rfl⟩; simp
        · by_cases hrstop : r + s = ⊤
          · rw [hrstop, BoundedScaled.dist_mk_top]; simp only [haa', ↓reduceIte]
            exact min_le_right _ _
          · have hrtop : r ≠ ⊤ := fun h ↦ hrstop (by simp [h])
            have hstop : s ≠ ⊤ := fun h ↦ hrstop (by simp [h])
            rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hrs0 hrstop,
              ENNReal.toReal_add hrtop hstop, add_mul]
            exact min_le_min_right 1
              (add_le_add (dist_mk_le_toReal_mul hrtop a a')
                (dist_mk_le_toReal_mul hstop a a'))) q) p⟩

@[simp, grind =]
theorem scaleCopyHom_apply (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) (a : A) :
    scaleCopyHom r s A (BoundedScaled.mk (r + s) a) =
      ⟨BoundedScaled.mk r a, BoundedScaled.mk s a⟩ :=
  BoundedScaled.lift_mk _ _ a

theorem scaleCopyHom_naturality (r s : ℝ≥0∞) {A B : BoundedCompleteMetricCat.{u}} (f : A ⟶ B) :
    scaleMap (r + s) f ≫ scaleCopyHom r s B =
      scaleCopyHom r s A ≫ tensorHom (scaleMap r f) (scaleMap s f) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply, scaleMap_apply,
      scaleCopyHom_apply, scaleCopyHom_apply, tensorHom_apply, scaleMap_apply, scaleMap_apply]) p

/-- At `r = 0`, `scaleCopyHom 0 s A` agrees with `(λ_ (scaleObj s A)).inv` modulo
`scaleZeroIsoUnit A` and `zero_add s`. -/
theorem scaleCopyHom_zero_left (s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleCopyHom 0 s A =
      eqToHom (congrArg (fun t ↦ scaleObj t A) (zero_add s)) ≫
        (λ_ (scaleObj s A)).inv ≫ ((scaleZeroIsoUnit A).inv ▷ scaleObj s A) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun a ↦ by
    rw [scaleCopyHom_apply, BoundedCompleteMetricCat.comp_apply,
      BoundedCompleteMetricCat.comp_apply, eqToHom_scaleObj_mk (zero_add s), whiskerRight_eq,
      tensorHom_apply, BoundedCompleteMetricCat.id_apply]
    exact BoundedTensor.ext (Subsingleton.elim _ _) rfl) p

/-- At `s = 0`, `scaleCopyHom r 0 A` agrees with `(ρ_ (scaleObj r A)).inv` modulo
`scaleZeroIsoUnit A` and `add_zero r`. -/
theorem scaleCopyHom_zero_right (r : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleCopyHom r 0 A =
      eqToHom (congrArg (fun t ↦ scaleObj t A) (add_zero r)) ≫
        (ρ_ (scaleObj r A)).inv ≫ (scaleObj r A ◁ (scaleZeroIsoUnit A).inv) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun a ↦ by
    rw [scaleCopyHom_apply, BoundedCompleteMetricCat.comp_apply,
      BoundedCompleteMetricCat.comp_apply, eqToHom_scaleObj_mk (add_zero r), whiskerLeft_eq,
      tensorHom_apply, BoundedCompleteMetricCat.id_apply]
    exact BoundedTensor.ext rfl (Subsingleton.elim _ _)) p

/-- Natural transformation bundling `scaleCopyHom r s`. -/
noncomputable def scaleCopyNatTrans (r s : ℝ≥0∞) :
    scaleFunctor (r + s) ⟶
      (scaleFunctor r).prod' (scaleFunctor s) ⋙
        MonoidalCategory.tensor BoundedCompleteMetricCat.{u} where
  app := scaleCopyHom r s
  naturality _ _ f := scaleCopyHom_naturality r s f

@[simp]
theorem scaleCopyNatTrans_app (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    (scaleCopyNatTrans r s).app A = scaleCopyHom r s A := by rfl

/-! #### Comultiplication (`β`), Counit (`ε`), and Monotonicity (`κ`) -/

/-- Graded comultiplication `β_{r, s, A} : scaleObj (r * s) A ⟶ scaleObj r (scaleObj s A)`. -/
noncomputable def scaleAssocHom (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleObj (r * s) A ⟶ scaleObj r (scaleObj s A) :=
  ⟨NonExpansiveMap.ofDistLe
    (BoundedScaled.lift (fun a ↦ BoundedScaled.mk r (BoundedScaled.mk s a))
      fun _ _ h ↦ by
        rcases h with h0 | rfl
        · rcases mul_eq_zero.mp h0 with rfl | rfl
          · exact Subsingleton.elim _ _
          · exact congrArg (BoundedScaled.mk r) (Subsingleton.elim _ _)
        · rfl)
    fun p q ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun a' ↦ by
      classical
      simp only [BoundedScaled.lift_mk]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · by_cases hs0 : s = 0
        · subst hs0
          have hsub : BoundedScaled.mk 0 a = BoundedScaled.mk 0 a' := Subsingleton.elim _ _
          simp [hsub]
        · by_cases haa' : a = a'
          · subst haa'; simp
          · by_cases hrtop : r = ⊤
            · subst hrtop; rw [ENNReal.top_mul hs0]
              have h1 : dist (BoundedScaled.mk ⊤ a) (BoundedScaled.mk ⊤ a') = 1 := by
                simp [BoundedScaled.dist_mk_top, haa']
              rw [h1]; exact IsOneBoundedMetric.dist_le_one _ _
            · by_cases hstop : s = ⊤
              · subst hstop; rw [ENNReal.mul_top hr0]
                have h1 : dist (BoundedScaled.mk ⊤ a) (BoundedScaled.mk ⊤ a') = 1 := by
                  simp [BoundedScaled.dist_mk_top, haa']
                rw [h1]; exact IsOneBoundedMetric.dist_le_one _ _
              · rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop,
                  BoundedScaled.dist_mk_of_ne_zero_ne_top hs0 hstop,
                  BoundedScaled.dist_mk_of_ne_zero_ne_top (mul_ne_zero hr0 hs0)
                    (ENNReal.mul_ne_top hrtop hstop),
                  ENNReal.toReal_mul, mul_assoc]
                exact min_le_min_right 1
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg)) q) p⟩

@[simp, grind =]
theorem scaleAssocHom_apply (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) (a : A) :
    scaleAssocHom r s A (BoundedScaled.mk (r * s) a) =
      BoundedScaled.mk r (BoundedScaled.mk s a) :=
  BoundedScaled.lift_mk _ _ a

theorem scaleAssocHom_naturality (r s : ℝ≥0∞) {A B : BoundedCompleteMetricCat.{u}} (f : A ⟶ B) :
    scaleMap (r * s) f ≫ scaleAssocHom r s B =
      scaleAssocHom r s A ≫ scaleMap r (scaleMap s f) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply, scaleMap_apply,
      scaleAssocHom_apply, scaleAssocHom_apply, scaleMap_apply, scaleMap_apply]) p

/-- Natural transformation `scaleFunctor (r * s) ⟶ scaleFunctor s ⋙ scaleFunctor r`. -/
noncomputable def scaleAssocNatTrans (r s : ℝ≥0∞) :
    scaleFunctor (r * s) ⟶ scaleFunctor s ⋙ scaleFunctor r where
  app := scaleAssocHom r s
  naturality _ _ f := scaleAssocHom_naturality r s f

@[simp]
theorem scaleAssocNatTrans_app (r s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    (scaleAssocNatTrans r s).app A = scaleAssocHom r s A := by rfl

/-- When `s ≤ 1 ∨ 1 ≤ r`, `scaleAssocHom r s A` is an isomorphism. -/
noncomputable def scaleAssocIso {r s : ℝ≥0∞} (h : s ≤ 1 ∨ 1 ≤ r)
    (A : BoundedCompleteMetricCat.{u}) :
    scaleObj (r * s) A ≅ scaleObj r (scaleObj s A) where
  hom := scaleAssocHom r s A
  inv :=
    ⟨NonExpansiveMap.ofDistLe
      (BoundedScaled.lift
        (BoundedScaled.lift (fun a ↦ BoundedScaled.mk (r * s) a)
          fun _ _ h' ↦ h'.elim (fun hs0 ↦ BoundedScaled.mk_eq_mk_iff.mpr (Or.inl (by simp [hs0])))
            fun ha ↦ by rw [ha])
        fun p₁ p₂ h' ↦ h'.elim (fun hr0 ↦ BoundedScaled.ind (fun _ ↦ BoundedScaled.ind (fun _ ↦ by
          rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk]
          exact BoundedScaled.mk_eq_mk_iff.mpr (Or.inl (by simp [hr0]))) p₂) p₁)
          fun hp ↦ by rw [hp])
      fun p q ↦ BoundedScaled.ind (fun u ↦ BoundedScaled.ind (fun v ↦
        BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun a' ↦ by
          classical
          simp only [BoundedScaled.lift_mk]
          by_cases hr0 : r = 0
          · subst hr0; rw [zero_mul]; simp
          · by_cases hs0 : s = 0
            · subst hs0; rw [mul_zero]; simp
            · by_cases haa' : a = a'
              · subst haa'; simp
              · by_cases hrtop : r = ⊤
                · subst hrtop
                  have hne : BoundedScaled.mk s a ≠ BoundedScaled.mk s a' :=
                    fun heq ↦ haa' ((BoundedScaled.mk_eq_mk_iff.mp heq).resolve_left hs0)
                  rw [BoundedScaled.dist_mk_top]; simp only [hne, ↓reduceIte]
                  exact IsOneBoundedMetric.dist_le_one _ _
                · by_cases hstop : s = ⊤
                  · subst hstop
                    have hr1 : 1 ≤ r := h.resolve_left (by simp)
                    have h1 : dist (BoundedScaled.mk ⊤ a) (BoundedScaled.mk ⊤ a') = 1 := by
                      simp [BoundedScaled.dist_mk_top, haa']
                    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, h1, mul_one,
                      min_eq_right (one_le_toReal_of_one_le hr1 hrtop)]
                    exact IsOneBoundedMetric.dist_le_one _ _
                  · rw [BoundedScaled.dist_mk_of_ne_zero_ne_top (mul_ne_zero hr0 hs0)
                        (ENNReal.mul_ne_top hrtop hstop),
                      BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop,
                      BoundedScaled.dist_mk_of_ne_zero_ne_top hs0 hstop,
                      ENNReal.toReal_mul, mul_assoc]
                    rcases h with hs1 | hr1
                    · have hle1 : s.toReal * dist a a' ≤ 1 := by
                        have := toReal_le_one_of_le_one hs1
                        have := IsOneBoundedMetric.dist_le_one a a'
                        nlinarith [ENNReal.toReal_nonneg (a := s), dist_nonneg (x := a) (y := a')]
                      rw [min_eq_left hle1]
                    · by_cases hsd : s.toReal * dist a a' ≤ 1
                      · rw [min_eq_left hsd]
                      · rw [min_eq_right (le_of_not_ge hsd), mul_one,
                          min_eq_right (one_le_toReal_of_one_le hr1 hrtop)]
                        exact min_le_right _ _) v) u) q) p⟩
  hom_inv_id := hom_ext fun p ↦ BoundedScaled.ind (fun a ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleAssocHom_apply]
    change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedScaled.mk s a)) = _
    rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk]) p
  inv_hom_id := hom_ext fun p ↦ BoundedScaled.ind (fun u ↦ BoundedScaled.ind (fun a ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply]
    change scaleAssocHom r s A (BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedScaled.mk s a)))
      = _
    rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk, scaleAssocHom_apply]) u) p

@[simp]
theorem scaleAssocIso_hom {r s : ℝ≥0∞} (h : s ≤ 1 ∨ 1 ≤ r) (A : BoundedCompleteMetricCat.{u}) :
    (scaleAssocIso h A).hom = scaleAssocHom r s A := by rfl

@[simp, grind =]
theorem scaleAssocIso_inv_apply {r s : ℝ≥0∞} (h : s ≤ 1 ∨ 1 ≤ r)
    (A : BoundedCompleteMetricCat.{u}) (a : A) :
    (scaleAssocIso h A).inv (BoundedScaled.mk r (BoundedScaled.mk s a)) =
      BoundedScaled.mk (r * s) a := by
  change BoundedScaled.lift _ _ (BoundedScaled.mk r (BoundedScaled.mk s a)) = _
  rw [BoundedScaled.lift_mk, BoundedScaled.lift_mk]

/-- `scaleAssocHom r s A` is an isomorphism whenever `s ≤ 1 ∨ 1 ≤ r`. -/
theorem isIso_scaleAssocHom {r s : ℝ≥0∞} (h : s ≤ 1 ∨ 1 ≤ r)
    (A : BoundedCompleteMetricCat.{u}) :
    IsIso (scaleAssocHom r s A) := by rw [← scaleAssocIso_hom h A]; infer_instance

/-- Graded counit `ε_A : scaleObj 1 A ⟶ A`. -/
noncomputable def scaleCounitHom (A : BoundedCompleteMetricCat.{u}) : scaleObj 1 A ⟶ A :=
  ⟨NonExpansiveMap.ofDistLe (BoundedScaled.unmk one_ne_zero)
    fun p q ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun a' ↦ by
      simp only [BoundedScaled.unmk_mk,
        BoundedScaled.dist_mk_of_ne_zero_ne_top one_ne_zero ENNReal.one_ne_top,
        ENNReal.toReal_one, one_mul]
      exact le_min le_rfl (IsOneBoundedMetric.dist_le_one a a')) q) p⟩

@[simp, grind =]
theorem scaleCounitHom_apply (A : BoundedCompleteMetricCat.{u}) (a : A) :
    scaleCounitHom A (BoundedScaled.mk 1 a) = a :=
  BoundedScaled.unmk_mk one_ne_zero a

theorem scaleCounitHom_naturality {A B : BoundedCompleteMetricCat.{u}} (f : A ⟶ B) :
    scaleMap 1 f ≫ scaleCounitHom B = scaleCounitHom A ≫ f :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply, scaleMap_apply,
      scaleCounitHom_apply, scaleCounitHom_apply]) p

/-- Natural transformation `scaleFunctor 1 ⟶ 𝟭 _` given by the graded counit. -/
noncomputable def scaleCounitNatTrans : scaleFunctor 1 ⟶ 𝟭 BoundedCompleteMetricCat.{u} where
  app := scaleCounitHom
  naturality _ _ f := scaleCounitHom_naturality f

@[simp]
theorem scaleCounitNatTrans_app (A : BoundedCompleteMetricCat.{u}) :
    scaleCounitNatTrans.app A = scaleCounitHom A := by rfl

/-- Rescaling by `1` is canonically isomorphic to the identity. -/
noncomputable def scaleOneIso (A : BoundedCompleteMetricCat.{u}) : scaleObj 1 A ≅ A where
  hom := scaleCounitHom A
  inv :=
    ⟨NonExpansiveMap.ofDistLe (BoundedScaled.mk 1) fun _ _ ↦ by
      rw [BoundedScaled.dist_mk_of_ne_zero_ne_top one_ne_zero ENNReal.one_ne_top,
        ENNReal.toReal_one, one_mul]
      exact min_le_left _ _⟩
  hom_inv_id := hom_ext fun p ↦ BoundedScaled.ind (fun a ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleCounitHom_apply]; rfl) p
  inv_hom_id := hom_ext fun a ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply]
    exact scaleCounitHom_apply A a

@[simp]
theorem scaleOneIso_hom (A : BoundedCompleteMetricCat.{u}) :
    (scaleOneIso A).hom = scaleCounitHom A := by rfl

@[simp, grind =]
theorem scaleOneIso_inv_apply (A : BoundedCompleteMetricCat.{u}) (a : A) :
    (scaleOneIso A).inv a = BoundedScaled.mk 1 a := by rfl

/-- Order-reversing subtyping morphism `κ_{r, s, A} : scaleObj s A ⟶ scaleObj r A` for `r ≤ s`. -/
noncomputable def scaleMonoHom {r s : ℝ≥0∞} (hrs : r ≤ s) (A : BoundedCompleteMetricCat.{u}) :
    scaleObj s A ⟶ scaleObj r A :=
  ⟨NonExpansiveMap.ofDistLe
    (BoundedScaled.lift (BoundedScaled.mk r) fun _ _ h ↦ by
      rcases h with rfl | rfl
      · have hr0 : r = 0 := nonpos_iff_eq_zero.mp hrs
        subst hr0; exact Subsingleton.elim _ _
      · rfl)
    fun p q ↦ BoundedScaled.ind (fun a ↦ BoundedScaled.ind (fun a' ↦ by
      classical
      simp only [BoundedScaled.lift_mk]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hs0 : s ≠ 0 := fun h ↦ hr0 (nonpos_iff_eq_zero.mp (h ▸ hrs))
        by_cases haa' : a = a'
        · subst haa'; simp
        · by_cases hstop : s = ⊤
          · subst hstop; rw [BoundedScaled.dist_mk_top]; simp only [haa', ↓reduceIte]
            exact IsOneBoundedMetric.dist_le_one _ _
          · have hrtop : r ≠ ⊤ := fun h ↦ hstop (top_le_iff.mp (h ▸ hrs))
            rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop,
              BoundedScaled.dist_mk_of_ne_zero_ne_top hs0 hstop]
            exact min_le_min_right 1
              (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hstop hrs) dist_nonneg)) q) p⟩

@[simp, grind =]
theorem scaleMonoHom_apply {r s : ℝ≥0∞} (hrs : r ≤ s) (A : BoundedCompleteMetricCat.{u}) (a : A) :
    scaleMonoHom hrs A (BoundedScaled.mk s a) = BoundedScaled.mk r a :=
  BoundedScaled.lift_mk _ _ a

theorem scaleMonoHom_naturality {r s : ℝ≥0∞} (hrs : r ≤ s) {A B : BoundedCompleteMetricCat.{u}}
    (f : A ⟶ B) :
    scaleMap s f ≫ scaleMonoHom hrs B = scaleMonoHom hrs A ≫ scaleMap r f :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply, scaleMap_apply,
      scaleMonoHom_apply, scaleMonoHom_apply, scaleMap_apply]) p

/-- Natural transformation `scaleFunctor s ⟶ scaleFunctor r` for `r ≤ s`. -/
noncomputable def scaleMonoNatTrans {r s : ℝ≥0∞} (hrs : r ≤ s) :
    scaleFunctor s ⟶ scaleFunctor r where
  app := scaleMonoHom hrs
  naturality _ _ f := scaleMonoHom_naturality hrs f

@[simp]
theorem scaleMonoNatTrans_app {r s : ℝ≥0∞} (hrs : r ≤ s) (A : BoundedCompleteMetricCat.{u}) :
    (scaleMonoNatTrans hrs).app A = scaleMonoHom hrs A := by rfl

/-- When `r = 0`, `scaleMonoHom (zero_le : 0 ≤ s) A` factors uniquely through `unit`. -/
theorem scaleMonoHom_zero_eq (s : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleMonoHom (zero_le : (0 : ℝ≥0∞) ≤ s) A = toUnit (scaleObj s A) ≫ (scaleZeroIsoUnit A).inv :=
  hom_ext fun _ ↦ Subsingleton.elim _ _

@[simp]
theorem scaleMonoHom_refl (r : ℝ≥0∞) (A : BoundedCompleteMetricCat.{u}) :
    scaleMonoHom (le_refl r) A = 𝟙 (scaleObj r A) :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [scaleMonoHom_apply, BoundedCompleteMetricCat.id_apply]) p

theorem scaleMonoHom_comp {q r s : ℝ≥0∞} (hqr : q ≤ r) (hrs : r ≤ s)
    (A : BoundedCompleteMetricCat.{u}) :
    scaleMonoHom hrs A ≫ scaleMonoHom hqr A = scaleMonoHom (hqr.trans hrs) A :=
  hom_ext fun p ↦ BoundedScaled.ind (fun _ ↦ by
    rw [BoundedCompleteMetricCat.comp_apply, scaleMonoHom_apply, scaleMonoHom_apply,
      scaleMonoHom_apply]) p

/-! ### Scaling Adjunction for `1 ≤ r < ⊤` -/

/-- Unit of the scaling adjunction `scaleFunctor r ⊣ scaleFunctor r⁻¹` for `1 ≤ r < ⊤`. -/
noncomputable def scaleAdjUnit {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (A : BoundedCompleteMetricCat.{u}) : A ⟶ scaleObj r⁻¹ (scaleObj r A) :=
  (scaleOneIso A).inv ≫
    eqToHom (congrArg (fun t ↦ scaleObj t A)
      (ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)) hrtop).symm) ≫
    scaleAssocHom r⁻¹ r A

@[simp, grind =]
theorem scaleAdjUnit_apply {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (A : BoundedCompleteMetricCat.{u}) (a : A) :
    scaleAdjUnit hr1 hrtop A a = BoundedScaled.mk r⁻¹ (BoundedScaled.mk r a) := by
  have hinv : 1 = r⁻¹ * r :=
    (ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)) hrtop).symm
  rw [scaleAdjUnit, BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
    scaleOneIso_inv_apply, eqToHom_scaleObj_mk hinv, scaleAssocHom_apply]

/-- Counit of the scaling adjunction `scaleFunctor r ⊣ scaleFunctor r⁻¹` for `1 ≤ r < ⊤`. -/
noncomputable def scaleAdjCounit {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (B : BoundedCompleteMetricCat.{u}) : scaleObj r (scaleObj r⁻¹ B) ⟶ B :=
  (scaleAssocIso (Or.inr hr1) B).inv ≫
    eqToHom (congrArg (fun t ↦ scaleObj t B)
      (ENNReal.mul_inv_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)) hrtop)) ≫
    scaleCounitHom B

@[simp, grind =]
theorem scaleAdjCounit_apply {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (B : BoundedCompleteMetricCat.{u}) (b : B) :
    scaleAdjCounit hr1 hrtop B (BoundedScaled.mk r (BoundedScaled.mk r⁻¹ b)) = b := by
  have hmul : r * r⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hr1)) hrtop
  rw [scaleAdjCounit, BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
    scaleAssocIso_inv_apply, eqToHom_scaleObj_mk hmul, scaleCounitHom_apply]

/-- For every finite scale `r ≥ 1`, `scaleFunctor r` is left adjoint to `scaleFunctor r⁻¹`. -/
noncomputable def scaleAdj {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    scaleFunctor r ⊣ scaleFunctor r⁻¹ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := scaleAdjUnit hr1 hrtop
          naturality := fun _ _ f ↦ hom_ext fun a ↦ by
            change (f ≫ scaleAdjUnit hr1 hrtop _) a =
              (scaleAdjUnit hr1 hrtop _ ≫ scaleMap r⁻¹ (scaleMap r f)) a
            rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
              scaleAdjUnit_apply, scaleAdjUnit_apply, scaleMap_apply, scaleMap_apply] }
      counit :=
        { app := scaleAdjCounit hr1 hrtop
          naturality := fun _ _ f ↦ hom_ext fun p ↦
            BoundedScaled.ind (fun q ↦ BoundedScaled.ind (fun b ↦ by
              change (scaleMap r (scaleMap r⁻¹ f) ≫ scaleAdjCounit hr1 hrtop _)
                (BoundedScaled.mk r (BoundedScaled.mk r⁻¹ b)) =
                (scaleAdjCounit hr1 hrtop _ ≫ f) (BoundedScaled.mk r (BoundedScaled.mk r⁻¹ b))
              rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
                scaleMap_apply, scaleMap_apply, scaleAdjCounit_apply, scaleAdjCounit_apply]) q) p }
      left_triangle := by
        ext A p
        refine BoundedScaled.ind (fun a ↦ ?_) p
        change (scaleMap r (scaleAdjUnit hr1 hrtop A) ≫ 𝟙 _ ≫
          scaleAdjCounit hr1 hrtop (scaleObj r A)) (BoundedScaled.mk r a) =
          (𝟙 (scaleObj r A)) (BoundedScaled.mk r a)
        rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
          scaleMap_apply, scaleAdjUnit_apply, BoundedCompleteMetricCat.id_apply,
          scaleAdjCounit_apply, BoundedCompleteMetricCat.id_apply]
      right_triangle := by
        ext B p
        refine BoundedScaled.ind (fun b ↦ ?_) p
        change (scaleAdjUnit hr1 hrtop (scaleObj r⁻¹ B) ≫ 𝟙 _ ≫
          scaleMap r⁻¹ (scaleAdjCounit hr1 hrtop B)) (BoundedScaled.mk r⁻¹ b) =
          (𝟙 (scaleObj r⁻¹ B)) (BoundedScaled.mk r⁻¹ b)
        rw [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.comp_apply,
          scaleAdjUnit_apply, BoundedCompleteMetricCat.id_apply, scaleMap_apply,
          scaleAdjCounit_apply, BoundedCompleteMetricCat.id_apply] }

@[simp]
theorem scaleAdj_unit_app {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (A : BoundedCompleteMetricCat.{u}) :
    (scaleAdj hr1 hrtop).unit.app A = scaleAdjUnit hr1 hrtop A := by rfl

@[simp]
theorem scaleAdj_counit_app {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (B : BoundedCompleteMetricCat.{u}) :
    (scaleAdj hr1 hrtop).counit.app B = scaleAdjCounit hr1 hrtop B := by rfl

@[simp, grind =]
theorem scaleAdj_homEquiv_apply {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    {A B : BoundedCompleteMetricCat.{u}} (f : scaleObj r A ⟶ B) (a : A) :
    (scaleAdj hr1 hrtop).homEquiv A B f a = BoundedScaled.mk r⁻¹ (f (BoundedScaled.mk r a)) := by
  change (scaleAdjUnit hr1 hrtop A ≫ scaleMap r⁻¹ f) a = _
  rw [BoundedCompleteMetricCat.comp_apply, scaleAdjUnit_apply, scaleMap_apply]

@[simp, grind =]
theorem scaleAdj_homEquiv_symm_apply {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    {A B : BoundedCompleteMetricCat.{u}} (g : A ⟶ scaleObj r⁻¹ B) (a : A) :
    ((scaleAdj hr1 hrtop).homEquiv A B).symm g (BoundedScaled.mk r a) =
      BoundedScaled.unmk (ENNReal.inv_ne_zero.mpr hrtop) (g a) := by
  have hinv0 : r⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hrtop
  change (scaleMap r g ≫ scaleAdjCounit hr1 hrtop B) (BoundedScaled.mk r a) = _
  rw [BoundedCompleteMetricCat.comp_apply, scaleMap_apply, ← BoundedScaled.mk_unmk hinv0 (g a),
    scaleAdjCounit_apply, BoundedScaled.unmk_mk]

/-! ### Sharpness Witnesses -/

private theorem dist_bool_true_false : dist (⟨true⟩ : BoundedDiscrete Bool) ⟨false⟩ = 1 := by
  classical
  have hne : (⟨true⟩ : BoundedDiscrete Bool) ≠ ⟨false⟩ := fun h ↦ by cases h
  simp [BoundedDiscrete.dist_eq, hne]

/-- `scaleAssocHom (1 / 2) 2` is not an isomorphism on the two-point discrete space: scaling first
by `2` saturates distance `1` at `1`, and then scaling by `1 / 2` halves it to `1 / 2`, whereas
scaling directly by `(1 / 2) * 2 = 1` preserves distance `1`. -/
theorem not_isIso_scaleAssocHom_half_two :
    ¬ IsIso (scaleAssocHom (ENNReal.ofReal (1 / 2)) 2 (discreteObj Bool)) := by
  intro hIso
  set r : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  set s : ℝ≥0∞ := 2
  set A : BoundedCompleteMetricCat.{0} := discreteObj Bool
  have hr0 : r ≠ 0 := by simp only [r, ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hrtop : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrs : r * s = 1 := by
    have hs_eq : s = ENNReal.ofReal 2 := by simp [s]
    rw [hs_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hd_left : dist (BoundedScaled.mk (r * s) (⟨true⟩ : A))
      (BoundedScaled.mk (r * s) (⟨false⟩ : A)) = 1 := by
    rw [hrs, BoundedScaled.dist_mk_of_ne_zero_ne_top one_ne_zero ENNReal.one_ne_top,
      ENNReal.toReal_one, one_mul, dist_bool_true_false, min_self]
  have hd_inner :
      dist (BoundedScaled.mk s (⟨true⟩ : A)) (BoundedScaled.mk s (⟨false⟩ : A)) = 1 := by
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top (by norm_num [s]) (by simp [s]),
      dist_bool_true_false, mul_one, (by simp [s] : s.toReal = 2)]
    norm_num
  have hd_right : dist (BoundedScaled.mk r (BoundedScaled.mk s (⟨true⟩ : A)))
      (BoundedScaled.mk r (BoundedScaled.mk s (⟨false⟩ : A))) = 1 / 2 := by
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, hd_inner, mul_one,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  let g := inv (scaleAssocHom r s A)
  have hcomp : scaleAssocHom r s A ≫ g = 𝟙 (scaleObj (r * s) A) := IsIso.hom_inv_id _
  have hgt : g (BoundedScaled.mk r (BoundedScaled.mk s (⟨true⟩ : A))) =
      BoundedScaled.mk (r * s) (⟨true⟩ : A) := by
    have h := congrArg (fun k : scaleObj (r * s) A ⟶ scaleObj (r * s) A ↦
      k (BoundedScaled.mk (r * s) (⟨true⟩ : A))) hcomp
    rwa [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleAssocHom_apply] at h
  have hgf : g (BoundedScaled.mk r (BoundedScaled.mk s (⟨false⟩ : A))) =
      BoundedScaled.mk (r * s) (⟨false⟩ : A) := by
    have h := congrArg (fun k : scaleObj (r * s) A ⟶ scaleObj (r * s) A ↦
      k (BoundedScaled.mk (r * s) (⟨false⟩ : A))) hcomp
    rwa [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleAssocHom_apply] at h
  have hne := hom_nonExpansive g (BoundedScaled.mk r (BoundedScaled.mk s (⟨true⟩ : A)))
    (BoundedScaled.mk r (BoundedScaled.mk s (⟨false⟩ : A)))
  rw [hgt, hgf, hd_left, hd_right] at hne
  norm_num at hne

/-- `scaleTensorHom (1 / 2)` is not an isomorphism on the two-point discrete space: in
`(1/2) A ⊗ (1/2) A` the diagonal points `(true, true)` and `(false, false)` lie at distance
`1/2 + 1/2 = 1`, whereas in `(1/2) (A ⊗ A)` they lie at distance `(1/2) * 1 = 1/2`. -/
theorem not_isIso_scaleTensorHom_half :
    ¬ IsIso (scaleTensorHom (ENNReal.ofReal (1 / 2)) (discreteObj Bool) (discreteObj Bool)) := by
  intro hIso
  set r : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  set A : BoundedCompleteMetricCat.{0} := discreteObj Bool
  have hr0 : r ≠ 0 := by simp only [r, ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hrtop : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhalf : r.toReal = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hd_scaled :
      dist (BoundedScaled.mk r (⟨true⟩ : A)) (BoundedScaled.mk r (⟨false⟩ : A)) = 1 / 2 := by
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, dist_bool_true_false, mul_one, hhalf]
    norm_num
  let pt : tensorObj (scaleObj r A) (scaleObj r A) :=
    ⟨BoundedScaled.mk r (⟨true⟩ : A), BoundedScaled.mk r (⟨true⟩ : A)⟩
  let pf : tensorObj (scaleObj r A) (scaleObj r A) :=
    ⟨BoundedScaled.mk r (⟨false⟩ : A), BoundedScaled.mk r (⟨false⟩ : A)⟩
  have hd_left : dist pt pf = 1 := by
    change min (dist (BoundedScaled.mk r (⟨true⟩ : A)) (BoundedScaled.mk r (⟨false⟩ : A)) +
      dist (BoundedScaled.mk r (⟨true⟩ : A)) (BoundedScaled.mk r (⟨false⟩ : A))) 1 = 1
    rw [hd_scaled]; norm_num
  have hd_right :
      dist (BoundedScaled.mk r (⟨⟨true⟩, ⟨true⟩⟩ : tensorObj A A))
        (BoundedScaled.mk r (⟨⟨false⟩, ⟨false⟩⟩ : tensorObj A A)) = 1 / 2 := by
    rw [BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, hhalf]
    change min (1 / 2 * min (dist (⟨true⟩ : BoundedDiscrete Bool) ⟨false⟩ +
      dist (⟨true⟩ : BoundedDiscrete Bool) ⟨false⟩) 1) 1 = 1 / 2
    rw [dist_bool_true_false]; norm_num
  let g := inv (scaleTensorHom r A A)
  have hcomp : scaleTensorHom r A A ≫ g = 𝟙 (tensorObj (scaleObj r A) (scaleObj r A)) :=
    IsIso.hom_inv_id _
  have hgt : g (BoundedScaled.mk r (⟨⟨true⟩, ⟨true⟩⟩ : tensorObj A A)) = pt := by
    have h := congrArg (fun k : tensorObj (scaleObj r A) (scaleObj r A) ⟶
      tensorObj (scaleObj r A) (scaleObj r A) ↦ k pt) hcomp
    rwa [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleTensorHom_apply] at h
  have hgf : g (BoundedScaled.mk r (⟨⟨false⟩, ⟨false⟩⟩ : tensorObj A A)) = pf := by
    have h := congrArg (fun k : tensorObj (scaleObj r A) (scaleObj r A) ⟶
      tensorObj (scaleObj r A) (scaleObj r A) ↦ k pf) hcomp
    rwa [BoundedCompleteMetricCat.comp_apply, BoundedCompleteMetricCat.id_apply,
      scaleTensorHom_apply] at h
  have hne := hom_nonExpansive g (BoundedScaled.mk r (⟨⟨true⟩, ⟨true⟩⟩ : tensorObj A A))
    (BoundedScaled.mk r (⟨⟨false⟩, ⟨false⟩⟩ : tensorObj A A))
  rw [hgt, hgf, hd_left, hd_right] at hne
  norm_num at hne

end CategoryTheory.BoundedCompleteMetricCat
