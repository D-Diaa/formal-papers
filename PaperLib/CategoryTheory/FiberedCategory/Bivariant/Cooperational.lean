module

public import PaperLib.CategoryTheory.FiberedCategory.Bivariant.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Co-Operational and Operational Bivariant Theories

Fulton–MacPherson's co-operational and operational bivariant theories on a category with pullbacks,
relative `T`-compatible subtheories for `T : ∀ m, F m ⟶ G m`, and nontrivial witnesses on `Type`.

## Main definitions
- `PaperLib.CategoryTheory.CooperationalElem`, `PaperLib.CategoryTheory.CooperationalSetElem`,
  `PaperLib.CategoryTheory.cooperationalBivariantSetTheory`,
  `PaperLib.CategoryTheory.cooperationalSingleBivariantSetTheory`
- `PaperLib.CategoryTheory.CooperationalHomElem`,
  `PaperLib.CategoryTheory.cooperationalHomBivariantTheory`,
  `PaperLib.CategoryTheory.BivariantTheory.prodTheory`,
  `PaperLib.CategoryTheory.CooperationalCompat`,
  `PaperLib.CategoryTheory.cooperationalCompatSubtheory`,
  `PaperLib.CategoryTheory.cooperationalCompatGrothendieckTrans`,
  `PaperLib.CategoryTheory.cooperationalCompatGrothendieckTransOfSurjective`
- `PaperLib.CategoryTheory.OperationalElem`, `PaperLib.CategoryTheory.operationalBivariantTheory`

## Main results
- `PaperLib.CategoryTheory.CooperationalElem.app_of_iso`,
  `PaperLib.CategoryTheory.CooperationalElem.app_eq_of_isPullback`,
  `PaperLib.CategoryTheory.CooperationalElem.map_app_id_horiz`
- `PaperLib.CategoryTheory.injective_cooperationalCompatFstTrans_of_surjective`,
  `PaperLib.CategoryTheory.preservesUnits_cooperationalCompatGrothendieckTransOfSurjective`
- `PaperLib.CategoryTheory.cooperationalHom_unit_ne_zero`,
  `PaperLib.CategoryTheory.operational_unit_ne_zero`

## References
- W. Fulton and R. MacPherson, *Categorical framework for the study of singular spaces*, Memoirs
  of the AMS **31** (1981), no. 243, DOI: `10.1090/memo/0243`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, DOI: `10.1007/978-1-4612-1700-8`.
-/

public section

universe w w' v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Opposite Limits
open _root_.CategoryTheory.Functor (map_id)

section Helpers

variable {C : Type u} [Category.{v} C]

/-- Transport an element across a degree equality `m = n`. -/
@[expose] def castType {α : ℤ → Type w} {m n : ℤ} (h : m = n) : α m → α n := h ▸ id
/-- Reinterpret an element of the underlying type of `A : AddCommGrpCat.{w}` in `A`. -/
@[expose] def toAb {A : AddCommGrpCat.{w}} (x : (forget AddCommGrpCat.{w}).obj A) : A := x

@[simp] private theorem castType_rfl {α : ℤ → Type w} {m : ℤ} (x : α m) : castType rfl x = x := rfl
@[simp] private theorem castType_eq_id {α : ℤ → Type w} {m : ℤ} (h : m = m) (x : α m) :
    castType h x = x := rfl
private theorem castType_trans_self {α : ℤ → Type w} {m k : ℤ} (h1 : m = k) (h2 : k = m)
    (x : α m) : castType (α := α) h2 (castType (α := α) h1 x) = x := by subst h1; rfl
private theorem castType_functor_map (F : ℤ → C ⥤ Type w) {m n : ℤ} (h : m = n)
    {X Y : C} (f : X ⟶ Y) (x : (F m).obj X) :
    (F n).map f (castType (α := fun k ↦ (F k).obj X) h x) =
      castType (α := fun k ↦ (F k).obj Y) h ((F m).map f x) := by subst h; rfl
private theorem castType_ab_map (B : ℤ → C ⥤ AddCommGrpCat.{w}) {m n : ℤ} (h : m = n)
    {X Y : C} (f : X ⟶ Y) (x : (B m).obj X) :
    (B n).map f (castType (α := fun k ↦ (B k).obj X) h x) =
      castType (α := fun k ↦ (B k).obj Y) h ((B m).map f x) := by subst h; rfl
private theorem castType_ab_add (B : ℤ → C ⥤ AddCommGrpCat.{w}) {m n : ℤ} (h : m = n)
    (X : C) (x y : (B m).obj X) :
    castType (α := fun k ↦ (B k).obj X) h (x + y) =
      castType (α := fun k ↦ (B k).obj X) h x + castType (α := fun k ↦ (B k).obj X) h y := by
  subst h; rfl

/-- Canonical isomorphism `X' ≅ Y'` extracted from a pullback square `(g', f', 𝟙 X, g)`. -/
noncomputable def isoOfIsPullbackId {X' Y' X : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ X}
    (sq : IsPullback g' f' (𝟙 X) g) : X' ≅ Y' := sq.isoIsPullback _ _ (IsPullback.id_vert g)

@[reassoc] theorem isoOfIsPullbackId_hom {X' Y' X : C} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ X} (sq : IsPullback g' f' (𝟙 X) g) : (isoOfIsPullbackId sq).hom = f' :=
  (Category.comp_id _).symm.trans (sq.isoIsPullback_hom_snd _ _ (IsPullback.id_vert g))
@[reassoc (attr := simp)] theorem isoOfIsPullbackId_inv_snd {X' Y' X : C} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ X} (sq : IsPullback g' f' (𝟙 X) g) :
    (isoOfIsPullbackId sq).inv ≫ f' = 𝟙 Y' := sq.isoIsPullback_inv_snd _ _ (IsPullback.id_vert g)
@[reassoc (attr := simp)] theorem isoOfIsPullbackId_inv_fst {X' Y' X : C} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ X} (sq : IsPullback g' f' (𝟙 X) g) :
    (isoOfIsPullbackId sq).inv ≫ g' = g := sq.isoIsPullback_inv_fst _ _ (IsPullback.id_vert g)
private theorem isoOfIsPullbackId_inv_eq {X' Y' X₁ X₂ : C} {g₁ : X' ⟶ X₁} {g₂ : X' ⟶ X₂}
    {f' : X' ⟶ Y'} {u₁ : Y' ⟶ X₁} {u₂ : Y' ⟶ X₂}
    (sq₁ : IsPullback g₁ f' (𝟙 X₁) u₁) (sq₂ : IsPullback g₂ f' (𝟙 X₂) u₂) :
    (isoOfIsPullbackId sq₁).inv = (isoOfIsPullbackId sq₂).inv := by
  have hf' : IsIso f' := by rw [← isoOfIsPullbackId_hom sq₁]; infer_instance
  rw [← cancel_mono f', isoOfIsPullbackId_inv_snd, isoOfIsPullbackId_inv_snd]

section PullbackHelpers
variable [HasPullbacks C]

theorem sqPb {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
private theorem pushforward_id_sq {X Y' Z' : C} (u' : Y' ⟶ X) (f' : Y' ⟶ Z') :
    IsPullback (pullback.snd (𝟙 X) u') (pullback.snd (𝟙 X) u' ≫ f') f' (𝟙 Z') := by
  have : IsIso (pullback.snd (𝟙 X) u') := by
    rw [← isoOfIsPullbackId_hom (sqPb (𝟙 X) u')]; infer_instance
  exact IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
private noncomputable def prod_nat_iso {Y Z Z'' Z' : C} (g : Y ⟶ Z) (u : Z' ⟶ Z) (h : Z'' ⟶ Z') :
    pullback g (h ≫ u) ≅ pullback (pullback.snd g u) h :=
  (sqPb g (h ≫ u)).isoIsPullback _ _ ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u))
private theorem prod_nat_iso_fst {Y Z Z'' Z' : C} (g : Y ⟶ Z) (u : Z' ⟶ Z) (h : Z'' ⟶ Z') :
    (prod_nat_iso g u h).hom ≫ pullback.fst (pullback.snd g u) h ≫ pullback.fst g u =
      pullback.fst g (h ≫ u) :=
  (sqPb g (h ≫ u)).isoIsPullback_hom_fst _ _ ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u))
private theorem prod_nat_iso_fst' {Y Z Z'' Z' : C} (g : Y ⟶ Z) (u : Z' ⟶ Z) (h : Z'' ⟶ Z') :
    ((prod_nat_iso g u h).hom ≫ pullback.fst (pullback.snd g u) h) ≫ pullback.fst g u =
      pullback.fst g (h ≫ u) := (Category.assoc _ _ _).trans (prod_nat_iso_fst g u h)
private theorem prod_nat_iso_snd {Y Z Z'' Z' : C} (g : Y ⟶ Z) (u : Z' ⟶ Z) (h : Z'' ⟶ Z') :
    (prod_nat_iso g u h).hom ≫ pullback.snd (pullback.snd g u) h = pullback.snd g (h ≫ u) :=
  (sqPb g (h ≫ u)).isoIsPullback_hom_snd _ _ ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u))

/-- Canonical morphism `X' ⟶ pullback g u` lifting a pullback of `f ≫ g = fg` along `u`. -/
@[expose] noncomputable def liftLeft {X Y Z X' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z} (sq : IsPullback u' fg' fg u) :
    X' ⟶ pullback g u := (sqPb g u).lift (u' ≫ f) fg' (by rw [Category.assoc, hfg, sq.w])
@[reassoc (attr := simp)] private theorem liftLeft_fst {X Y Z X' Z' : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg) {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z}
    (sq : IsPullback u' fg' fg u) : liftLeft hfg sq ≫ pullback.fst g u = u' ≫ f :=
  (sqPb g u).lift_fst _ _ _
@[reassoc (attr := simp)] private theorem liftLeft_snd {X Y Z X' Z' : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : f ≫ g = fg) {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z}
    (sq : IsPullback u' fg' fg u) : liftLeft hfg sq ≫ pullback.snd g u = fg' :=
  (sqPb g u).lift_snd _ _ _
theorem isPullback_liftLeft {X Y Z X' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) {u' : X' ⟶ X} {fg' : X' ⟶ Z'} {u : Z' ⟶ Z} (sq : IsPullback u' fg' fg u) :
    IsPullback u' (liftLeft hfg sq) f (pullback.fst g u) := IsPullback.of_bot' (hfg ▸ sq) (sqPb g u)

private theorem horiz_paste_liftLeft_sq {X Y Z X'' X' Z'' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {fg : X ⟶ Z} (hfg : f ≫ g = fg) {h' : X'' ⟶ X'} {u' : X' ⟶ X} {fg'' : X'' ⟶ Z''}
    {fg' : X' ⟶ Z'} {u : Z' ⟶ Z} {h : Z'' ⟶ Z'}
    (sq₁ : IsPullback u' fg' fg u) (sq₂ : IsPullback h' fg'' fg' h) :
    IsPullback h' (liftLeft hfg (sq₂.paste_horiz sq₁)) (liftLeft hfg sq₁)
      ((prod_nat_iso g u h).hom ≫ pullback.fst (pullback.snd g u) h) := by
  have hcomm : h' ≫ liftLeft hfg sq₁ = liftLeft hfg (sq₂.paste_horiz sq₁) ≫
      (prod_nat_iso g u h).hom ≫ pullback.fst (pullback.snd g u) h := by
    apply (sqPb g u).hom_ext
    · simp only [Category.assoc, liftLeft_fst, prod_nat_iso_fst]
    · rw [Category.assoc, liftLeft_snd, sq₂.w, Category.assoc, Category.assoc,
        (sqPb (pullback.snd g u) h).w, ← Category.assoc (prod_nat_iso g u h).hom,
        prod_nat_iso_snd, liftLeft_snd_assoc]
  refine IsPullback.of_right ?_ hcomm (isPullback_liftLeft hfg sq₁)
  rw [Category.assoc, prod_nat_iso_fst]; exact isPullback_liftLeft hfg (sq₂.paste_horiz sq₁)

private theorem assoc_liftLeft_comp {X Y Z D X' D' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ D}
    {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh)
    {u' : X' ⟶ X} {fgh' : X' ⟶ D'} {u : D' ⟶ D} (sq : IsPullback u' fgh' fgh u) :
    liftLeft hfg (isPullback_liftLeft hfgh₁ sq) ≫ ((sqPb g (pullback.fst h u)).isoIsPullback _ _
      (isPullback_liftLeft hgh (sqPb gh u))).hom = liftLeft hfgh₂ sq := by
  apply pullback.hom_ext
  · rw [Category.assoc, (sqPb g (pullback.fst h u)).isoIsPullback_hom_fst, liftLeft_fst,
      liftLeft_fst]
  · conv_lhs => arg 2; rw [← liftLeft_snd hgh (sqPb gh u)]
    rw [← Category.assoc (liftLeft hfg _ ≫ _), Category.assoc (liftLeft hfg _)]
    conv_lhs => arg 1; arg 2; rw [IsPullback.isoIsPullback_hom_snd]
    rw [liftLeft_snd, liftLeft_snd, liftLeft_snd]

private theorem pullback_prod_liftLeft_comp {X' X Y' Y Z' Z X'' Z'' : C}
    {h'' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {h' : Y' ⟶ Y} {g' : Y' ⟶ Z'} {g : Y ⟶ Z}
    {h : Z' ⟶ Z} {fg : X ⟶ Z} {fg' : X' ⟶ Z'}
    (sq₁ : IsPullback h'' f' f h') (sq₂ : IsPullback h' g' g h)
    (sq₁₂ : IsPullback h'' fg' fg h) (hfg : f ≫ g = fg) (hfg' : f' ≫ g' = fg')
    {u' : X'' ⟶ X'} {fg'' : X'' ⟶ Z''} {u : Z'' ⟶ Z'} (sq : IsPullback u' fg'' fg' u) :
    liftLeft hfg (sq.paste_horiz sq₁₂) ≫ ((sqPb g (u ≫ h)).isoIsPullback _ _
      ((sqPb g' u).paste_horiz sq₂)).hom = liftLeft hfg' sq := by
  apply (sqPb g' u).hom_ext
  · apply sq₂.hom_ext
    · rw [Category.assoc, Category.assoc,
        (sqPb g (u ≫ h)).isoIsPullback_hom_fst _ _ ((sqPb g' u).paste_horiz sq₂),
        liftLeft_fst, Category.assoc, sq₁.w, Category.assoc, liftLeft_fst_assoc]
    · rw [Category.assoc, Category.assoc, (sqPb g' u).w,
        (sqPb g (u ≫ h)).isoIsPullback_hom_snd_assoc, liftLeft_snd_assoc, liftLeft_fst,
        Category.assoc, hfg', sq.w]
  · rw [Category.assoc, (sqPb g (u ≫ h)).isoIsPullback_hom_snd, liftLeft_snd, liftLeft_snd]

private theorem proj_formula_top_sq {X' X Y' Y Z : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {h : Y ⟶ Z} {gh : Y' ⟶ Z} {fh : X ⟶ Z} {f'gh : X' ⟶ Z}
    (sq : IsPullback g' f' f g) (hgh : g ≫ h = gh) (hfh : f ≫ h = fh)
    (hf'gh : f' ≫ gh = f'gh) (hg'fh : g' ≫ fh = f'gh)
    {X'' Z' : C} {u' : X'' ⟶ X} {fh' : X'' ⟶ Z'} {u : Z' ⟶ Z} (sq_fh : IsPullback u' fh' fh u) :
    let φ := (sqPb gh u).isoIsPullback _ _ (hgh ▸ (sqPb g (pullback.fst h u)).paste_vert (sqPb h u))
    IsPullback (pullback.snd g' u') (liftLeft hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh))
      (liftLeft hfh sq_fh) (φ.hom ≫ pullback.snd g (pullback.fst h u)) := by
  intro φ
  have hφ_fst : φ.hom ≫ pullback.fst g (pullback.fst h u) = pullback.fst gh u :=
    (sqPb gh u).isoIsPullback_hom_fst _ _ (hgh ▸ (sqPb g (pullback.fst h u)).paste_vert (sqPb h u))
  have hφ_snd : φ.hom ≫ pullback.snd g (pullback.fst h u) ≫ pullback.snd h u = pullback.snd gh u :=
    by dsimp only [φ]; simp
  let f'' := liftLeft hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh)
  have hcomm : pullback.snd g' u' ≫ liftLeft hfh sq_fh =
      f'' ≫ φ.hom ≫ pullback.snd g (pullback.fst h u) := by
    apply (sqPb h u).hom_ext
    · rw [Category.assoc, liftLeft_fst, ← Category.assoc, ← (sqPb g' u').w, Category.assoc, sq.w,
        ← liftLeft_fst_assoc hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh), ← hφ_fst,
        Category.assoc f'', Category.assoc φ.hom, (sqPb g (pullback.fst h u)).w, Category.assoc]
    · rw [Category.assoc, liftLeft_snd, Category.assoc f'', Category.assoc φ.hom, hφ_snd,
        liftLeft_snd]
  refine IsPullback.of_right ?_ hcomm (isPullback_liftLeft hfh sq_fh)
  rw [Category.assoc, ← (sqPb g (pullback.fst h u)).w, ← Category.assoc, hφ_fst]
  exact (sqPb g' u').w ▸
    (isPullback_liftLeft hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh)).paste_horiz sq

private theorem pushforward_prod_liftLeft_eq {X Y Z D Y' D' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ D} {fg : X ⟶ Z} {gh : Y ⟶ D} {fgh : X ⟶ D} (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh₁ : fg ≫ h = fgh) (hfgh₂ : f ≫ gh = fgh) {u' : Y' ⟶ Y} {gh' : Y' ⟶ D'} {u : D' ⟶ D}
    (sq : IsPullback u' gh' gh u) :
    liftLeft hfgh₁ (hfgh₂ ▸ (sqPb f u').paste_vert sq) = pullback.snd f u' ≫ liftLeft hgh sq := by
  apply (sqPb h u).hom_ext
  · rw [liftLeft_fst, Category.assoc, liftLeft_fst, ← hfg, ← Category.assoc, (sqPb f u').w,
      Category.assoc]
  · rw [liftLeft_snd, Category.assoc, liftLeft_snd]

private noncomputable def pushforward_comp_iso {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (u' : Z' ⟶ Z) : pullback fg u' ≅ pullback f (pullback.fst g u') :=
  (sqPb fg u').isoIsPullback _ _ (hfg ▸ (sqPb f (pullback.fst g u')).paste_vert (sqPb g u'))
private theorem pushforward_comp_iso_fst {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (u' : Z' ⟶ Z) :
    (pushforward_comp_iso hfg u').hom ≫ pullback.fst f (pullback.fst g u') = pullback.fst fg u' :=
  (sqPb fg u').isoIsPullback_hom_fst _ _ (hfg ▸ (sqPb f (pullback.fst g u')).paste_vert (sqPb g u'))
private theorem pushforward_comp_iso_snd {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    (hfg : f ≫ g = fg) (u' : Z' ⟶ Z) :
    (pushforward_comp_iso hfg u').hom ≫ pullback.snd f (pullback.fst g u') ≫ pullback.snd g u' =
      pullback.snd fg u' := by dsimp only [pushforward_comp_iso]; simp
private noncomputable def pushforward_pullback_iso {X' X Y' Y Y'' : C} {h'' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {h' : Y' ⟶ Y} (sq₁ : IsPullback h'' f' f h') (u' : Y'' ⟶ Y') :
    pullback f' u' ≅ pullback f (u' ≫ h') :=
  ((sqPb f' u').paste_horiz sq₁).isoIsPullback _ _ (sqPb f (u' ≫ h'))
private theorem pushforward_pullback_iso_fst {X' X Y' Y Y'' : C} {h'' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {h' : Y' ⟶ Y} (sq₁ : IsPullback h'' f' f h') (u' : Y'' ⟶ Y') :
    (pushforward_pullback_iso sq₁ u').hom ≫ pullback.fst f (u' ≫ h') = pullback.fst f' u' ≫ h'' :=
  ((sqPb f' u').paste_horiz sq₁).isoIsPullback_hom_fst _ _ (sqPb f (u' ≫ h'))
private theorem pushforward_pullback_iso_snd {X' X Y' Y Y'' : C} {h'' : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {h' : Y' ⟶ Y} (sq₁ : IsPullback h'' f' f h') (u' : Y'' ⟶ Y') :
    (pushforward_pullback_iso sq₁ u').hom ≫ pullback.snd f (u' ≫ h') = pullback.snd f' u' :=
  ((sqPb f' u').paste_horiz sq₁).isoIsPullback_hom_snd _ _ (sqPb f (u' ≫ h'))

end PullbackHelpers
end Helpers

/-! ### Set-valued co-operational bivariant theory -/

section CooperationalSet

/-- A degree-`i` co-operational bivariant element on `f : X ⟶ Y` relative to a `ℤ`-graded
contravariant functor `F : ℤ → Cᵒᵖ ⥤ Type w`, assigning to every pullback square `(g', f', f, g)`
and degree relation `m + i = n` a map `(F m).obj (op X') → (F n).obj (op Y')` natural under
horizontal pullback pasting. -/
@[ext]
structure CooperationalElem {C : Type u} [Category.{v} C] (F : ℤ → Cᵒᵖ ⥤ Type w)
    {X Y : C} (f : X ⟶ Y) (i : ℤ) where
  /-- Action `(F m).obj (op X') → (F n).obj (op Y')` across a pullback square `(g', f', f, g)`. -/
  app : ∀ {m n : ℤ}, m + i = n → ∀ {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y},
    IsPullback g' f' f g → (F m).obj (op X') → (F n).obj (op Y')
  /-- Pullback naturality along a second pullback square `(h', f'', f', h)` pasted on the left. -/
  naturality : ∀ {m n : ℤ} (hmn : m + i = n) {X'' X' Y'' Y' : C}
    {h' : X'' ⟶ X'} {g' : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {h : Y'' ⟶ Y'}
    (sq₁ : IsPullback g' f' f g) (sq₂ : IsPullback h' f'' f' h) (x : (F m).obj (op X')),
    app hmn (sq₂.paste_horiz sq₁) ((F m).map h'.op x) = (F n).map h.op (app hmn sq₁ x)

namespace CooperationalElem
variable {C : Type u} [Category.{v} C] {F : ℤ → Cᵒᵖ ⥤ Type w}

theorem app_congr {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : CooperationalElem F f i)
    {m n : ℤ} (hmn : m + i = n) {X' Y' : C} {g₁' g₂' : X' ⟶ X} {f₁' f₂' : X' ⟶ Y'} {g₁ g₂ : Y' ⟶ Y}
    (hg' : g₁' = g₂') (hf' : f₁' = f₂') (hg : g₁ = g₂)
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (x : (F m).obj (op X')) : α.app hmn sq₁ x = α.app hmn sq₂ x := by subst hg' hf' hg; rfl
private theorem app_deg_eq {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : CooperationalElem F f i)
    {m₁ m₂ n₁ n₂ : ℤ} (hm : m₁ = m₂) (hn : n₁ = n₂) (hmn₁ : m₁ + i = n₁) (hmn₂ : m₂ + i = n₂)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x₁ : (F m₁).obj (op X')) (x₂ : (F m₂).obj (op X'))
    (hx : castType (α := fun k ↦ (F k).obj (op X')) hm x₁ = x₂) :
    castType (α := fun k ↦ (F k).obj (op Y')) hn (α.app hmn₁ sq x₁) = α.app hmn₂ sq x₂ := by
  subst hm hn hx; rfl

/-- Compatibility of `CooperationalElem.app` under an isomorphism between two pullback squares
with the same right morphism `f : X ⟶ Y`. -/
theorem app_of_iso {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : CooperationalElem F f i)
    {m n : ℤ} (hmn : m + i = n) {X₁' Y₁' X₂' Y₂' : C} {g₁' : X₁' ⟶ X} {f₁' : X₁' ⟶ Y₁'}
    {g₁ : Y₁' ⟶ Y} {g₂' : X₂' ⟶ X} {f₂' : X₂' ⟶ Y₂'} {g₂ : Y₂' ⟶ Y}
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (eX : X₁' ≅ X₂') (eY : Y₁' ≅ Y₂') (hg' : eX.hom ≫ g₂' = g₁') (hg : eY.hom ≫ g₂ = g₁)
    (hf' : eX.hom ≫ f₂' = f₁' ≫ eY.hom) (x : (F m).obj (op X₂')) :
    α.app hmn sq₁ ((F m).map eX.hom.op x) = (F n).map eY.hom.op (α.app hmn sq₂ x) := by
  have hsq : IsPullback eX.hom f₁' f₂' eY.hom := IsPullback.of_horiz_isIso ⟨hf'⟩
  rw [α.app_congr hmn hg'.symm rfl hg.symm sq₁ (hsq.paste_horiz sq₂), α.naturality hmn sq₂ hsq x]

/-- Pullback-cone independence: any two pullback cones of `(f, g)` induce the same map via the
canonical isomorphism `φ : X₁' ≅ X₂'` between their pullback vertices. -/
theorem app_eq_of_isPullback {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : CooperationalElem F f i)
    {m n : ℤ} (hmn : m + i = n) {X₁' X₂' Y' : C} {g₁' : X₁' ⟶ X} {f₁' : X₁' ⟶ Y'}
    {g₂' : X₂' ⟶ X} {f₂' : X₂' ⟶ Y'} {g : Y' ⟶ Y}
    (sq₁ : IsPullback g₁' f₁' f g) (sq₂ : IsPullback g₂' f₂' f g) (x : (F m).obj (op X₂')) :
    α.app hmn sq₁ ((F m).map (sq₁.isoIsPullback _ _ sq₂).hom.op x) = α.app hmn sq₂ x := by
  simpa using α.app_of_iso hmn sq₁ sq₂ (sq₁.isoIsPullback _ _ sq₂) (Iso.refl Y')
    (sq₁.isoIsPullback_hom_fst _ _ sq₂) (Category.id_comp g) (by simp) x

/-- Identity-bottom compatibility relating `α.app` on any pullback square `(g', f', f, g)` to
`α.app` on the horizontal identity square `(𝟙 X, f, f, 𝟙 Y)`. -/
theorem map_app_id_horiz {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : CooperationalElem F f i)
    {m n : ℤ} (hmn : m + i = n) {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x : (F m).obj (op X)) :
    (F n).map g.op (α.app hmn (IsPullback.id_horiz f) x) = α.app hmn sq ((F m).map g'.op x) := by
  rw [α.app_congr hmn (Category.comp_id g').symm rfl (Category.comp_id g).symm sq
    (sq.paste_horiz (IsPullback.id_horiz f)), (α.naturality hmn (IsPullback.id_horiz f) sq x).symm]

variable (F) in
/-- Multiplicative unit `1_X` in degree `0` on `𝟙 X` for the co-operational theory. -/
@[expose] noncomputable def unit (X : C) : CooperationalElem F (𝟙 X) 0 where
  app := fun {_ _} _ {_ _} {_ _ _} sq x ↦
    (F _).map (isoOfIsPullbackId sq).inv.op (castType (α := fun k ↦ (F k).obj (op _)) (by omega) x)
  naturality := fun {m n} hmn {_ _ _ _} {h' _ _ f' _ h} sq₁ sq₂ x ↦ by
    have h_iso : (isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv ≫ h' =
        h ≫ (isoOfIsPullbackId sq₁).inv := by
      have hf' : IsIso f' := by rw [← isoOfIsPullbackId_hom sq₁]; infer_instance
      rw [← cancel_mono f', Category.assoc, sq₂.w, ← Category.assoc, isoOfIsPullbackId_inv_snd,
        Category.id_comp, Category.assoc, isoOfIsPullbackId_inv_snd, Category.comp_id]
    have hmap := castType_functor_map F (by omega : m = n) h'.op x; dsimp only at hmap
    rw [← hmap, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h_iso]

/-- Co-operational bivariant product `α • β` along `i + j = k` and `f ≫ g = fg`. -/
@[expose] noncomputable def prod [HasPullbacks C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    {i j k : ℤ} (hij : i + j = k) (hfg : f ≫ g = fg)
    (α : CooperationalElem F f i) (β : CooperationalElem F g j) : CooperationalElem F fg k where
  app := fun {m n} hmn {_ _} {_ _ u} sq x ↦
    β.app (by omega : (m + i) + j = n) (sqPb g u) (α.app rfl (isPullback_liftLeft hfg sq) x)
  naturality := fun {m n} hmn {_ _ _ _} {h' _ _ _ u h} sq₁ sq₂ x ↦ by
    dsimp only; let sq_top := horiz_paste_liftLeft_sq hfg sq₁ sq₂
    have hα : α.app rfl (isPullback_liftLeft hfg (sq₂.paste_horiz sq₁)) ((F m).map h'.op x) =
        (F (m + i)).map (prod_nat_iso g u h).hom.op
          ((F (m + i)).map (pullback.fst (pullback.snd g u) h).op
            (α.app rfl (isPullback_liftLeft hfg sq₁) x)) := by
      rw [α.app_congr rfl rfl rfl (prod_nat_iso_fst' g u h).symm
        (isPullback_liftLeft hfg (sq₂.paste_horiz sq₁))
        (sq_top.paste_horiz (isPullback_liftLeft hfg sq₁)) ((F m).map h'.op x),
        α.naturality rfl (isPullback_liftLeft hfg sq₁) sq_top x,
        op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    have hnat : ((sqPb g (h ≫ u)).isoIsPullback _ _
        ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u))).hom = (prod_nat_iso g u h).hom := rfl
    rw [hα, ← hnat, β.app_eq_of_isPullback (by omega) (sqPb g (h ≫ u))
      ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u)),
      β.naturality (by omega) (sqPb g u) (sqPb (pullback.snd g u) h)
        (α.app rfl (isPullback_liftLeft hfg sq₁) x)]

/-- Co-operational pushforward `f_* α` along a confined morphism `f : X ⟶ Y` (`hf : W f`) with
`f ≫ g = fg`. -/
@[expose] noncomputable def pushforward [HasPullbacks C] {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {i : ℤ}
    (_hf : W f) (hfg : f ≫ g = fg) (α : CooperationalElem F fg i) : CooperationalElem F g i where
  app := fun {m n} hmn {_ _} {u' _ _} sq y ↦
    α.app hmn (hfg ▸ (sqPb f u').paste_vert sq) ((F m).map (pullback.snd f u').op y)
  naturality := fun {m n} hmn {_ _ _ _} {h' u' g'' _ u h} sq₁ sq₂ y ↦ by
    dsimp only; let sqT := sqPb (pullback.snd f u') h'
    have hmap_y : (F m).map (pullback.snd f (h' ≫ u')).op ((F m).map h'.op y) =
        (F m).map (prod_nat_iso f u' h').hom.op
          ((F m).map (pullback.fst (pullback.snd f u') h').op
            ((F m).map (pullback.snd f u').op y)) := by
      rw [← prod_nat_iso_snd f u' h', ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        Category.assoc, Category.assoc, sqT.w]
    have hV' : IsPullback (pullback.fst (pullback.snd f u') h' ≫ pullback.fst f u')
        (pullback.snd (pullback.snd f u') h' ≫ g'') fg (h ≫ u) :=
      hfg ▸ (sqT.paste_horiz (sqPb f u')).paste_vert (sq₂.paste_horiz sq₁)
    have h_iso := α.app_of_iso hmn (hfg ▸ (sqPb f (h' ≫ u')).paste_vert (sq₂.paste_horiz sq₁)) hV'
      (prod_nat_iso f u' h') (Iso.refl _) (prod_nat_iso_fst f u' h') (Category.id_comp _)
      (by simpa [Category.assoc] using congrArg (· ≫ g'') (prod_nat_iso_snd f u' h'))
      ((F m).map (pullback.fst (pullback.snd f u') h').op ((F m).map (pullback.snd f u').op y))
    simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
    rw [hmap_y, h_iso, α.app_congr hmn rfl rfl rfl hV'
        ((sqT.paste_vert sq₂).paste_horiz (hfg ▸ (sqPb f u').paste_vert sq₁)),
      α.naturality hmn (hfg ▸ (sqPb f u').paste_vert sq₁) (sqT.paste_vert sq₂)
        ((F m).map (pullback.snd f u').op y)]

/-- Co-operational pullback `g^* α` across a pullback square `(g', f', f, g)`. -/
@[expose] def pullback {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) {i : ℤ} (α : CooperationalElem F f i) :
    CooperationalElem F f' i where
  app := fun {_ _} hmn {_ _ _ _ _} sq' x ↦ α.app hmn (sq'.paste_horiz sq) x
  naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ x ↦ by
    dsimp only; rw [α.app_congr hmn (Category.assoc _ _ _) rfl (Category.assoc _ _ _)
      ((sq₂.paste_horiz sq₁).paste_horiz sq) (sq₂.paste_horiz (sq₁.paste_horiz sq)),
      α.naturality hmn (sq₁.paste_horiz sq) sq₂ x]

theorem cooperationalElem_cast_eq {X Y : C} {f : X ⟶ Y} {i j : ℤ} (hij : i = j)
    (a : CooperationalElem F f i) (b : CooperationalElem F f j)
    (h : ∀ {m n : ℤ} (hm : m + i = n) (hn : m + j = n) {X' Y' : C}
      {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g) (x : (F m).obj (op X')),
      a.app hm sq x = b.app hn sq x) : (⟨i, a⟩ : Σ k, CooperationalElem F f k) = ⟨j, b⟩ := by
  subst hij; exact congrArg (Sigma.mk i) (by ext m n hmn X' Y' g' f' g sq x; exact h hmn hmn sq x)

end CooperationalElem

section CooperationalTheory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Graded set-valued Fulton–MacPherson bivariant theory `f ↦ Σ i : ℤ, CooperationalElem F f i`
associated to a `ℤ`-graded contravariant functor `F : ℤ → Cᵒᵖ ⥤ Type w`. -/
@[expose] noncomputable def cooperationalBivariantSetTheory (F : ℤ → Cᵒᵖ ⥤ Type w)
    (W : MorphismProperty C) :
    BivariantSetTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  let mk_eq {X Y : C} {f : X ⟶ Y} {i : ℤ} {a b : CooperationalElem F f i} (h : a = b) :
      (⟨i, a⟩ : Σ k, CooperationalElem F f k) = ⟨i, b⟩ := congrArg (Sigma.mk i) h
  { val _ _ f := Σ i : ℤ, CooperationalElem F f i,
    prod hfg α β := ⟨α.1 + β.1, α.2.prod rfl hfg β.2⟩,
    pushforward hf hfg α := ⟨α.1, α.2.pushforward hf hfg⟩,
    pullback sq α := ⟨α.1, α.2.pullback sq⟩,
    unit X := ⟨0, CooperationalElem.unit F X⟩,
    pushforward_id := fun {X Y} _ f α ↦ mk_eq (by
      ext m n hmn Y' Z' u' f' u sq y; dsimp only [CooperationalElem.pushforward]
      rw [α.2.app_congr hmn ((Category.comp_id _).symm.trans (sqPb (𝟙 X) u').w)
        rfl (Category.id_comp u).symm (Category.id_comp f ▸ (sqPb (𝟙 X) u').paste_vert sq)
        ((pushforward_id_sq u' f').paste_horiz sq)]
      simpa using α.2.naturality hmn sq (pushforward_id_sq u' f') y),
    pullback_id := fun sq α ↦ mk_eq (by
      ext m n hmn X' Y' g' f' g sq' x
      exact α.2.app_congr _ (Category.comp_id _) rfl (Category.comp_id _)
        (sq'.paste_horiz sq) sq' x),
    prod_assoc := fun {X Y Z D f g h fg gh fgh} hfg hgh hfgh₁ hfgh₂ α β γ ↦ by
      subst hgh hfgh₂
      refine CooperationalElem.cooperationalElem_cast_eq (Int.add_assoc α.1 β.1 γ.1) _ _
        fun {m n} hm hn {X' D' u' fgh' u} sq x ↦ ?_
      dsimp only [CooperationalElem.prod]
      have h_iso := α.2.app_of_iso rfl (isPullback_liftLeft hfg (isPullback_liftLeft hfgh₁ sq))
        (isPullback_liftLeft rfl sq) (Iso.refl X')
        ((sqPb g (pullback.fst h u)).isoIsPullback _ _ (isPullback_liftLeft rfl (sqPb (g ≫ h) u)))
        (Category.id_comp u') ((sqPb g (pullback.fst h u)).isoIsPullback_hom_fst _ _
          (isPullback_liftLeft rfl (sqPb (g ≫ h) u)))
        (by simpa using (assoc_liftLeft_comp hfg rfl hfgh₁ rfl sq).symm) x
      simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
      rw [h_iso, β.2.app_eq_of_isPullback (by omega) (sqPb g (pullback.fst h u))
        (isPullback_liftLeft rfl (sqPb (g ≫ h) u)) (α.2.app rfl (isPullback_liftLeft rfl sq) x)]
      have hβ := β.2.app_deg_eq rfl (Int.add_assoc m α.1 β.1).symm
        (by omega : (m + α.1) + β.1 = m + (α.1 + β.1))
        (by omega : (m + α.1) + β.1 = (m + α.1) + β.1)
        (isPullback_liftLeft rfl (sqPb (g ≫ h) u))
        (α.2.app rfl (isPullback_liftLeft rfl sq) x) _ rfl
      exact γ.2.app_deg_eq (Int.add_assoc m α.1 β.1).symm rfl
        (by omega : (m + (α.1 + β.1)) + γ.1 = n) (by omega : ((m + α.1) + β.1) + γ.1 = n)
        (sqPb h u) _ _ hβ,
    pushforward_comp := fun {X Y Z D f g h gh fgh} hf hg hfg hgh hfgh₁ hfgh₂ α ↦ mk_eq (by
      ext m n hmn Z' D' u' h' u sq z; dsimp only [CooperationalElem.pushforward]
      let hfg_eq : f ≫ g = f ≫ g := rfl; let φ := pushforward_comp_iso hfg_eq u'
      have hmap : (F m).map (pullback.snd (f ≫ g) u').op z =
          (F m).map φ.hom.op ((F m).map (pullback.snd f (pullback.fst g u')).op
            ((F m).map (pullback.snd g u').op z)) := by
        dsimp only [φ]; rw [← pushforward_comp_iso_snd hfg_eq u', op_comp, Functor.map_comp,
          ConcreteCategory.comp_apply, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      have hV₂ : IsPullback (pullback.fst f (pullback.fst g u'))
          (pullback.snd f (pullback.fst g u') ≫ pullback.snd g u' ≫ h') fgh u :=
        hfgh₂ ▸ (sqPb f (pullback.fst g u')).paste_vert (hgh ▸ (sqPb g u').paste_vert sq)
      have h_iso := α.2.app_of_iso hmn (hfgh₁ ▸ (sqPb (f ≫ g) u').paste_vert sq) hV₂ φ
        (Iso.refl D') (pushforward_comp_iso_fst hfg_eq u') (Category.id_comp u)
        (by simpa using congrArg (· ≫ h') (pushforward_comp_iso_snd hfg_eq u'))
        ((F m).map (pullback.snd f (pullback.fst g u')).op ((F m).map (pullback.snd g u').op z))
      simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
      rw [hmap, h_iso]),
    pullback_comp := fun {X'' X' X Y'' Y' Y h' g' f'' f' f h g} sq₁ sq₂ sq₁₂ α ↦ mk_eq (by
      ext m n hmn X''' Y''' u' f''' u sq z
      exact α.2.app_congr _ (Category.assoc u' h' g').symm rfl (Category.assoc u h g).symm
        (sq.paste_horiz sq₁₂) ((sq.paste_horiz sq₁).paste_horiz sq₂) z),
    pushforward_prod := fun {X Y Z D f g h fg gh fgh} hf hfg hgh hfgh₁ hfgh₂ α β ↦ mk_eq (by
      ext m n hmn Y' D' u' gh' u sq z
      dsimp only [CooperationalElem.pushforward, CooperationalElem.prod]
      rw [α.2.app_congr rfl rfl (pushforward_prod_liftLeft_eq hfg hgh hfgh₁ hfgh₂ sq) rfl
        (isPullback_liftLeft hfgh₁ (hfgh₂ ▸ (sqPb f u').paste_vert sq))
        (hfg ▸ (sqPb f u').paste_vert (isPullback_liftLeft hgh sq))
        ((F m).map (pullback.snd f u').op z)]),
    pullback_prod := fun {X' X Y' Y Z' Z h'' f' f h' g' g h fg fg'}
        sq₁ sq₂ sq₁₂ hfg hfg' α β ↦ mk_eq (by
      ext m n hmn X'' Z'' u' fg'' u sq x
      dsimp only [CooperationalElem.pullback, CooperationalElem.prod] at hmn ⊢
      have hφ_fst : ((sqPb g (u ≫ h)).isoIsPullback _ _ ((sqPb g' u).paste_horiz sq₂)).hom ≫
          pullback.fst g' u ≫ h' = pullback.fst g (u ≫ h) :=
        (sqPb g (u ≫ h)).isoIsPullback_hom_fst _ _ ((sqPb g' u).paste_horiz sq₂)
      have h_iso := α.2.app_of_iso rfl (isPullback_liftLeft hfg (sq.paste_horiz sq₁₂))
        ((isPullback_liftLeft hfg' sq).paste_horiz sq₁) (Iso.refl X'')
        ((sqPb g (u ≫ h)).isoIsPullback _ _ ((sqPb g' u).paste_horiz sq₂))
        (Category.id_comp (u' ≫ h'')) hφ_fst
        (by simpa using (pullback_prod_liftLeft_comp sq₁ sq₂ sq₁₂ hfg hfg' sq).symm) x
      simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
      rw [h_iso, β.2.app_eq_of_isPullback (by omega) (sqPb g (u ≫ h))
        ((sqPb g' u).paste_horiz sq₂)]),
    pushforward_pullback := fun {X' X Y' Y Z' Z h'' f' f h' g' g h fg fg'}
        sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α ↦ mk_eq (by
      ext m n hmn Y'' Z'' u' g'' u sq y
      dsimp only [CooperationalElem.pushforward, CooperationalElem.pullback]
      let sq₁' : IsPullback h'' f' f h' := sq₁; let φ := pushforward_pullback_iso sq₁' u'
      have hmap_y : (F m).map (pullback.snd f' u').op y =
          (F m).map φ.hom.op ((F m).map (pullback.snd f (u' ≫ h')).op y) := by
        dsimp only [φ]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          pushforward_pullback_iso_snd]
      have h_iso := α.2.app_of_iso hmn ((hfg' ▸ (sqPb f' u').paste_vert sq).paste_horiz sq₁₂)
        (hfg ▸ (sqPb f (u' ≫ h')).paste_vert (sq.paste_horiz sq₂)) φ (Iso.refl Z'')
        (pushforward_pullback_iso_fst sq₁' u') (Category.id_comp (u ≫ h))
        (by simpa [Category.assoc] using congrArg (· ≫ g'') (pushforward_pullback_iso_snd sq₁' u'))
        ((F m).map (pullback.snd f (u' ≫ h')).op y)
      simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
      rw [hmap_y, h_iso]),
    projection_formula := fun {X' X Y' Y Z g' f' f g h gh fh f'gh}
        sq hg hg' hgh hfh hf'gh hg'fh α β ↦ mk_eq (by
        ext m n hmn X'' Z' u' fh' u sq_fh z
        dsimp only [CooperationalElem.pushforward, CooperationalElem.pullback,
          CooperationalElem.prod] at hmn ⊢
        let sq_gh := sqPb gh u; let sq_h := sqPb h u; let sq_g := sqPb g (pullback.fst h u)
        let φ := sq_gh.isoIsPullback _ _ (hgh ▸ sq_g.paste_vert sq_h)
        let sq_f' := isPullback_liftLeft hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh)
        let sq_f := isPullback_liftLeft hfh sq_fh
        let sq_top := proj_formula_top_sq sq hgh hfh hf'gh hg'fh sq_fh
        have hbot : pullback.fst gh u ≫ g =
            (φ.hom ≫ pullback.snd g (pullback.fst h u)) ≫ pullback.fst h u := by
          rw [Category.assoc, ← sq_g.w, ← Category.assoc, sq_gh.isoIsPullback_hom_fst]
        have hα : α.2.app rfl (sq_f'.paste_horiz sq) ((F m).map (pullback.snd g' u').op z) =
            (F (m + α.1)).map φ.hom.op
              ((F (m + α.1)).map (pullback.snd g (pullback.fst h u)).op (α.2.app rfl sq_f z)) := by
          rw [α.2.app_congr rfl (sqPb g' u').w rfl hbot (sq_f'.paste_horiz sq)
            (sq_top.paste_horiz sq_f), α.2.naturality rfl sq_f sq_top z, op_comp, Functor.map_comp,
            ConcreteCategory.comp_apply]
        rw [hα, β.2.app_eq_of_isPullback (by omega) sq_gh (hgh ▸ sq_g.paste_vert sq_h)]),
    prod_unit_right := fun {X Y f} α ↦
      CooperationalElem.cooperationalElem_cast_eq (Int.add_zero α.1) _ _
        fun {m n} hm hn {X' Y' g' f' g} sq x ↦ by
          dsimp only [CooperationalElem.prod, CooperationalElem.unit]
          subst hn; simp only [castType_eq_id]
          let sqR := sqPb (𝟙 Y) g; let sqL := isPullback_liftLeft (Category.comp_id f) sq
          have h_iso := α.2.app_of_iso rfl sq sqL (Iso.refl X') (isoOfIsPullbackId sqR).symm
            (Category.id_comp g') (isoOfIsPullbackId_inv_fst sqR)
            (by rw [← cancel_mono (isoOfIsPullbackId sqR).hom, Category.assoc f', Iso.symm_hom,
                  Iso.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp,
                  isoOfIsPullbackId_hom, liftLeft_snd]) x
          simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
          exact h_iso.symm,
    prod_unit_left := fun {X Y f} β ↦
      CooperationalElem.cooperationalElem_cast_eq (Int.zero_add β.1) _ _
        fun {m n} hm hn {X' Y' g' f' g} sq x ↦ by
          dsimp only [CooperationalElem.prod, CooperationalElem.unit]; subst hn
          let sqR := sqPb f g; let sqL := isPullback_liftLeft (Category.id_comp f) sq
          have h_iso := β.2.app_of_iso rfl sqR sq (isoOfIsPullbackId sqL).symm (Iso.refl Y')
            (isoOfIsPullbackId_inv_fst sqL) (Category.id_comp g)
            (by rw [← cancel_epi (isoOfIsPullbackId sqL).hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
                  Iso.refl_hom, Category.comp_id, isoOfIsPullbackId_hom, liftLeft_snd]) x
          simp only [Iso.refl_hom, op_id, map_id, ConcreteCategory.id_apply] at h_iso
          exact (β.2.app_deg_eq (Int.add_zero m) rfl _ _ sqR _ _
            (by rw [← castType_functor_map, castType_trans_self]; rfl)).trans h_iso,
    pullback_unit := fun {X' X} g sq ↦ mk_eq (by
      ext m n hmn X'' Y'' g' f' g₂ sq'' x
      dsimp only [CooperationalElem.pullback, CooperationalElem.unit] at hmn ⊢
      have hm : m = n := by omega
      subst hm; simp only [castType_eq_id]
      rw [isoOfIsPullbackId_inv_eq (sq''.paste_horiz sq) sq'']) }

theorem cooperationalBivariantSetTheory_val (F : ℤ → Cᵒᵖ ⥤ Type w) (W : MorphismProperty C)
    {X Y : C} (f : X ⟶ Y) :
    (cooperationalBivariantSetTheory F W).val f = Σ i : ℤ, CooperationalElem F f i := rfl
@[simp, grind =] theorem cooperationalBivariantSetTheory_unit (F : ℤ → Cᵒᵖ ⥤ Type w)
    (W : MorphismProperty C) (X : C) :
    (cooperationalBivariantSetTheory F W).unit X = ⟨0, CooperationalElem.unit F X⟩ := rfl

/-- Ungraded co-operational bivariant element on `f : X ⟶ Y` relative to a contravariant functor
`F : Cᵒᵖ ⥤ Type w`. -/
@[ext]
structure CooperationalSetElem {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)
    {X Y : C} (f : X ⟶ Y) where
  /-- Action `F.obj (op X') → F.obj (op Y')` across a pullback square `(g', f', f, g)`. -/
  app : ∀ {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y},
    IsPullback g' f' f g → F.obj (op X') → F.obj (op Y')
  /-- Pullback naturality along a second pullback square `(h', f'', f', h)`. -/
  naturality : ∀ {X'' X' Y'' Y' : C}
    {h' : X'' ⟶ X'} {g' : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {h : Y'' ⟶ Y'}
    (sq₁ : IsPullback g' f' f g) (sq₂ : IsPullback h' f'' f' h) (x : F.obj (op X')),
    app (sq₂.paste_horiz sq₁) (F.map h'.op x) = F.map h.op (app sq₁ x)

/-- Embed an ungraded `CooperationalSetElem F f` as a degree-`0` element of the constant-`ℤ`
graded functor `fun _ ↦ F`. -/
@[expose]
def CooperationalSetElem.toCooperationalElem {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}
    {X Y : C} {f : X ⟶ Y} (α : CooperationalSetElem F f) : CooperationalElem (fun _ ↦ F) f 0 where
  app := fun {_ _} _ {_ _ _ _ _} sq x ↦ α.app sq x
  naturality := fun {_ _} _ {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ x ↦ α.naturality sq₁ sq₂ x

/-- Restrict a degree-`0` element of `fun _ ↦ F` at degree `0` to an ungraded
`CooperationalSetElem F f`. -/
@[expose]
def CooperationalSetElem.ofCooperationalElem {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}
    {X Y : C} {f : X ⟶ Y} (α : CooperationalElem (fun _ ↦ F) f 0) : CooperationalSetElem F f where
  app := fun {_ _ _ _ _} sq x ↦ α.app (Int.add_zero (0 : ℤ)) sq x
  naturality := fun {_ _ _ _} {_ _ _ _ _ _} sq₁ sq₂ x ↦
    α.naturality (Int.add_zero (0 : ℤ)) sq₁ sq₂ x

theorem sigma_snd_eq_of_mk_eq {α : Type*} {P : α → Type*} {i : α} {x y : P i}
    (h : (⟨i, x⟩ : Σ k, P k) = ⟨i, y⟩) : x = y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
omit [HasPullbacks C] in
theorem single_eq_of_eq (F : Cᵒᵖ ⥤ Type w) {X Y : C} {f : X ⟶ Y}
    {a b : CooperationalElem (fun _ ↦ F) f 0}
    (h : (⟨0, a⟩ : Σ i : ℤ, CooperationalElem (fun _ ↦ F) f i) = ⟨0, b⟩) :
    CooperationalSetElem.ofCooperationalElem a = CooperationalSetElem.ofCooperationalElem b :=
  congrArg CooperationalSetElem.ofCooperationalElem (sigma_snd_eq_of_mk_eq h)

/-- Ungraded set-valued Fulton–MacPherson bivariant theory `f ↦ CooperationalSetElem F f`
associated to a single contravariant functor `F : Cᵒᵖ ⥤ Type w`. -/
@[expose] noncomputable def cooperationalSingleBivariantSetTheory
    (F : Cᵒᵖ ⥤ Type w) (W : MorphismProperty C) :
    BivariantSetTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  let G := cooperationalBivariantSetTheory (fun _ ↦ F) W
  let toZ {X Y : C} {f : X ⟶ Y} (α : CooperationalSetElem F f) := α.toCooperationalElem
  let ofZ {X Y : C} {f : X ⟶ Y} (β : CooperationalElem (fun _ ↦ F) f 0) :=
    CooperationalSetElem.ofCooperationalElem β
  { val := fun _ _ f ↦ CooperationalSetElem F f,
    prod := fun hfg α β ↦ ofZ ((toZ α).prod rfl hfg (toZ β)),
    pushforward := fun hf hfg α ↦ ofZ ((toZ α).pushforward hf hfg),
    pullback := fun sq α ↦ ofZ ((toZ α).pullback sq),
    unit := fun X ↦ ofZ (CooperationalElem.unit (fun _ ↦ F) X),
    pushforward_id := fun hX _ α ↦ by exact single_eq_of_eq F (G.pushforward_id hX ⟨0, toZ α⟩),
    pullback_id := fun sq α ↦ by exact single_eq_of_eq F (G.pullback_id sq ⟨0, toZ α⟩),
    prod_assoc := fun hfg hgh hfgh₁ hfgh₂ α β γ ↦ by
      exact single_eq_of_eq F (G.prod_assoc hfg hgh hfgh₁ hfgh₂ ⟨0, toZ α⟩ ⟨0, toZ β⟩ ⟨0, toZ γ⟩),
    pushforward_comp := fun hf hg hfg hgh hfgh₁ hfgh₂ α ↦ by
      exact single_eq_of_eq F (G.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ ⟨0, toZ α⟩),
    pullback_comp := fun sq₁ sq₂ sq₁₂ α ↦ by
      exact single_eq_of_eq F (G.pullback_comp sq₁ sq₂ sq₁₂ ⟨0, toZ α⟩),
    pushforward_prod := fun hf hfg hgh hfgh₁ hfgh₂ α β ↦ by
      exact single_eq_of_eq F (G.pushforward_prod hf hfg hgh hfgh₁ hfgh₂ ⟨0, toZ α⟩ ⟨0, toZ β⟩),
    pullback_prod := fun sq₁ sq₂ sq₁₂ hfg hfg' α β ↦ by
      exact single_eq_of_eq F (G.pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' ⟨0, toZ α⟩ ⟨0, toZ β⟩),
    pushforward_pullback := fun sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α ↦ by
      exact single_eq_of_eq F (G.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' ⟨0, toZ α⟩),
    projection_formula := fun sq hg hg' hgh hfh hf'gh hg'fh α β ↦ by
      exact single_eq_of_eq F
        (G.projection_formula sq hg hg' hgh hfh hf'gh hg'fh ⟨0, toZ α⟩ ⟨0, toZ β⟩),
    prod_unit_right := fun α ↦ by exact single_eq_of_eq F (G.prod_unit_right ⟨0, toZ α⟩),
    prod_unit_left := fun β ↦ by exact single_eq_of_eq F (G.prod_unit_left ⟨0, toZ β⟩),
    pullback_unit := fun {X' X g} sq ↦ by
      have hunit : toZ (ofZ (CooperationalElem.unit (fun _ ↦ F) X)) =
          CooperationalElem.unit (fun _ ↦ F) X := by
        apply CooperationalElem.ext; funext m n hmn X'' Y'' g' f'' g sq' x
        have hm : m = n := by omega
        subst hm; rfl
      rw [hunit]; exact single_eq_of_eq F (G.pullback_unit sq) }

end CooperationalTheory

/-! ### Graded abelian-group-valued co-operational bivariant theory -/

section CooperationalHom

section

variable {C : Type u} [Category.{v} C] (F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}) {X Y : C}
  (f : X ⟶ Y) (i : ℤ)

/-- Pointwise zero element of `CooperationalElem` for `AddCommGrpCat`-valued functors. -/
local instance instZeroCooperationalElem :
    Zero (CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f i) where
  zero :=
    { app := fun {_ _} _ {_ _ _ _ _} _ _ ↦ (0 : (F _).obj (op _)),
      naturality := fun {_ _} _ {_ _ _ _ _ _ _ _ _ _} _ _ _ ↦ (map_zero ((F _).map _).hom).symm }
/-- Pointwise addition of `CooperationalElem` for `AddCommGrpCat`-valued functors. -/
local instance instAddCooperationalElem :
    Add (CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f i) where
  add α β :=
    { app := fun {_ _} hmn {_ _ _ _ _} sq x ↦ toAb (α.app hmn sq x) + toAb (β.app hmn sq x),
      naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ x ↦ by
        dsimp only [toAb]; rw [α.naturality hmn sq₁ sq₂ x, β.naturality hmn sq₁ sq₂ x]
        exact (map_add ((F _).map _).hom _ _).symm }
/-- Pointwise negation of `CooperationalElem` for `AddCommGrpCat`-valued functors. -/
local instance instNegCooperationalElem :
    Neg (CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f i) where
  neg α :=
    { app := fun {_ _} hmn {_ _ _ _ _} sq x ↦ -toAb (α.app hmn sq x),
      naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ x ↦ by
        dsimp only [toAb]; rw [α.naturality hmn sq₁ sq₂ x]
        exact (map_neg ((F _).map _).hom _).symm }

instance instAddCommGroupCooperationalElem :
    AddCommGroup (CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f i) where
  zero := 0; add := (· + ·); neg := (- ·)
  add_assoc _ _ _ := by ext; exact add_assoc (toAb _) (toAb _) (toAb _)
  zero_add _ := by ext; exact zero_add (toAb _)
  add_zero _ := by ext; exact add_zero (toAb _)
  neg_add_cancel _ := by ext; exact neg_add_cancel (toAb _)
  add_comm _ _ := by ext; exact add_comm (toAb _) (toAb _)
  nsmul := nsmulRec; zsmul := zsmulRec

/-- A degree-`i` additive co-operational bivariant element on `f : X ⟶ Y` relative to
`F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}`, whose component maps are group homomorphisms. -/
@[ext]
structure CooperationalHomElem extends
    CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f i where
  /-- Additivity of each component map `(F m).obj (op X') → (F n).obj (op Y')`. -/
  map_add' : ∀ {m n : ℤ} (hmn : m + i = n)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x y : (F m).obj (op X')),
    toAb (app hmn sq (x + y)) = toAb (app hmn sq x) + toAb (app hmn sq y)

/-- Pointwise zero element of `CooperationalHomElem`. -/
local instance instZeroCooperationalHomElem : Zero (CooperationalHomElem F f i) where
  zero :=
    { toCooperationalElem := 0,
      map_add' := fun {_ _} _ {_ _ _ _ _} _ _ _ ↦ (add_zero _).symm }
/-- Pointwise addition of `CooperationalHomElem`. -/
local instance instAddCooperationalHomElem : Add (CooperationalHomElem F f i) where
  add α β :=
    { toCooperationalElem := α.toCooperationalElem + β.toCooperationalElem,
      map_add' := fun {_ _} hmn {_ _ _ _ _} sq x y ↦
        (congrArg₂ (· + ·) (α.map_add' hmn sq x y) (β.map_add' hmn sq x y)).trans
          (add_add_add_comm _ _ _ _) }
/-- Pointwise negation of `CooperationalHomElem`. -/
local instance instNegCooperationalHomElem : Neg (CooperationalHomElem F f i) where
  neg α :=
    { toCooperationalElem := -α.toCooperationalElem,
      map_add' := fun {_ _} hmn {_ _ _ _ _} sq x y ↦
        (congrArg Neg.neg (α.map_add' hmn sq x y)).trans (neg_add _ _) }

instance instAddCommGroupCooperationalHomElem : AddCommGroup (CooperationalHomElem F f i) where
  zero := 0; add := (· + ·); neg := (- ·)
  add_assoc _ _ _ := by ext; exact add_assoc (toAb _) (toAb _) (toAb _)
  zero_add _ := by ext; exact zero_add (toAb _)
  add_zero _ := by ext; exact add_zero (toAb _)
  neg_add_cancel _ := by ext; exact neg_add_cancel (toAb _)
  add_comm _ _ := by ext; exact add_comm (toAb _) (toAb _)
  nsmul := nsmulRec; zsmul := zsmulRec

end

namespace CooperationalHomElem
variable {C : Type u} [Category.{v} C] {F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}}

/-- Multiplicative unit `1_X` in degree `0` on `𝟙 X` for `CooperationalHomElem`. -/
noncomputable def unit (F) (X : C) : CooperationalHomElem F (𝟙 X) 0 where
  toCooperationalElem := CooperationalElem.unit (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) X
  map_add' := fun {_ _} _ {_ _ _ _ _} sq x y ↦ by
    dsimp only [toAb, CooperationalElem.unit]; rw [castType_ab_add F _ (op _) x y]
    exact map_add ((F _).map (isoOfIsPullbackId sq).inv.op).hom _ _

/-- Graded additive co-operational product `α • β` along `i + j = k` and `f ≫ g = fg`. -/
noncomputable def prod [HasPullbacks C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    {i j k : ℤ} (hij : i + j = k) (hfg : f ≫ g = fg)
    (α : CooperationalHomElem F f i) (β : CooperationalHomElem F g j) :
    CooperationalHomElem F fg k where
  toCooperationalElem := α.toCooperationalElem.prod hij hfg β.toCooperationalElem
  map_add' := fun {_ _} hmn {_ _ _ _ _} sq x y ↦ by
    change toAb (β.app (by omega) (sqPb g _)
      (toAb (α.app rfl (isPullback_liftLeft hfg sq) (x + y)))) = _
    rw [α.map_add', β.map_add']; rfl

/-- Graded additive co-operational pushforward `f_* α` along `f ≫ g = fg`. -/
noncomputable def pushforward [HasPullbacks C] {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {i : ℤ}
    (hf : W f) (hfg : f ≫ g = fg) (α : CooperationalHomElem F fg i) :
    CooperationalHomElem F g i where
  toCooperationalElem := α.toCooperationalElem.pushforward hf hfg
  map_add' := fun {_ _} hmn {_ _} {u' _ _} sq x y ↦ by
    change toAb (α.app hmn (hfg ▸ (sqPb f u').paste_vert sq)
      ((F _).map (pullback.snd f u').op (x + y))) = _
    rw [map_add, α.map_add']; rfl

/-- Graded additive co-operational pullback `g^* α` across a pullback square `(g', f', f, g)`. -/
def pullback {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) {i : ℤ} (α : CooperationalHomElem F f i) :
    CooperationalHomElem F f' i where
  toCooperationalElem := α.toCooperationalElem.pullback sq
  map_add' := fun {_ _} hmn {_ _ _ _ _} sq' x y ↦ α.map_add' hmn (sq'.paste_horiz sq) x y

end CooperationalHomElem

section HomTheory
variable {C : Type u} [Category.{v} C]

theorem cooperationalHom_eq_of_sigma {F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}} {i : ℤ}
    {X Y : C} {f : X ⟶ Y} {α β : CooperationalHomElem F f i}
    (h : (⟨i, α.toCooperationalElem⟩ : Σ k,
      CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f k) =
      ⟨i, β.toCooperationalElem⟩) : α = β :=
  CooperationalHomElem.ext (congrArg CooperationalElem.app (sigma_snd_eq_of_mk_eq h))
theorem cooperationalHom_eq_of_sigma_heq {F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}} {i j : ℤ}
    {X Y : C} {f : X ⟶ Y} {α : CooperationalHomElem F f i} {β : CooperationalHomElem F f j}
    (h : (⟨i, α.toCooperationalElem⟩ : Σ k,
      CooperationalElem (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) f k) =
      ⟨j, β.toCooperationalElem⟩) (hij : i = j) : HEq α β := by
  subst hij; exact heq_of_eq (cooperationalHom_eq_of_sigma h)

variable [HasPullbacks C]

/-- `ℤ`-graded abelian-group-valued Fulton–MacPherson bivariant theory
`f ↦ CooperationalHomElem F f i` associated to `F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}`. -/
@[expose] noncomputable def cooperationalHomBivariantTheory (F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (W : MorphismProperty C) :
    BivariantTheory.{max u v w} C W (IndependentSquares.allPullbacks C) :=
  let S := cooperationalBivariantSetTheory (fun m ↦ F m ⋙ forget AddCommGrpCat.{w}) W
  { val := fun i _ _ f ↦ CooperationalHomElem F f i,
    prod := fun hij hfg ↦ AddMonoidHom.mk'
      (fun α ↦ AddMonoidHom.mk' (fun β ↦ CooperationalHomElem.prod hij hfg α β)
        (fun _ _ ↦ by ext; rfl))
      (fun _ _ ↦ by ext β m n hmn X' Z' u' fg' u sq x; exact β.map_add' _ _ _ _),
    pushforward := fun hf hfg ↦ AddMonoidHom.mk'
      (fun α ↦ CooperationalHomElem.pushforward hf hfg α) (fun _ _ ↦ by ext; rfl),
    pullback := fun sq ↦
      AddMonoidHom.mk' (fun α ↦ CooperationalHomElem.pullback sq α) (fun _ _ ↦ by ext; rfl),
    unit := fun X ↦ CooperationalHomElem.unit F X,
    pushforward_id := fun hX _ α ↦ by
      exact cooperationalHom_eq_of_sigma (S.pushforward_id hX ⟨_, α.1⟩),
    pullback_id := fun sq α ↦ by
      exact cooperationalHom_eq_of_sigma (S.pullback_id sq ⟨_, α.1⟩),
    prod_assoc := fun {i j k ij jk ijk X Y Z D f g h fg gh fgh}
        hij hjk hijk₁ _ hfg hgh hfgh₁ hfgh₂ α β γ ↦ by
      subst hij hjk hijk₁
      exact cooperationalHom_eq_of_sigma
        ((S.prod_assoc hfg hgh hfgh₁ hfgh₂ ⟨_, α.1⟩ ⟨_, β.1⟩ ⟨_, γ.1⟩).trans
          (CooperationalElem.cooperationalElem_cast_eq (i := i + (j + k)) (j := i + j + k)
            (Int.add_assoc i j k).symm (α.1.prod rfl hfgh₂ (β.1.prod rfl hgh γ.1))
            (α.1.prod (Int.add_assoc i j k).symm hfgh₂ (β.1.prod rfl hgh γ.1))
            fun {_ _} _ _ {_ _ _ _ _} _ _ ↦ rfl)),
    pushforward_comp := fun hf hg hfg hgh hfgh₁ hfgh₂ α ↦ by
      exact cooperationalHom_eq_of_sigma (S.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ ⟨_, α.1⟩),
    pullback_comp := fun sq₁ sq₂ sq₁₂ α ↦ by
      exact cooperationalHom_eq_of_sigma (S.pullback_comp sq₁ sq₂ sq₁₂ ⟨_, α.1⟩),
    pushforward_prod := fun {i j k X Y Z D f g h fg gh fgh}
        hij hf hfg hgh hfgh₁ hfgh₂ α β ↦ by
      subst hij; exact cooperationalHom_eq_of_sigma
        (S.pushforward_prod hf hfg hgh hfgh₁ hfgh₂ ⟨_, α.1⟩ ⟨_, β.1⟩),
    pullback_prod := fun {i j k X' X Y' Y Z' Z h'' f' f h' g' g h fg fg'}
        hij sq₁ sq₂ sq₁₂ hfg hfg' α β ↦ by
      subst hij; exact cooperationalHom_eq_of_sigma
        (S.pullback_prod sq₁ sq₂ sq₁₂ hfg hfg' ⟨_, α.1⟩ ⟨_, β.1⟩),
    pushforward_pullback := fun sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α ↦ by
      exact cooperationalHom_eq_of_sigma
        (S.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' ⟨_, α.1⟩),
    projection_formula := fun {i j k X' X Y' Y Z g' f' f g h gh fh f'gh}
        hij sq hg hg' hgh hfh hf'gh hg'fh α β ↦ by
      subst hij; exact cooperationalHom_eq_of_sigma
        (S.projection_formula sq hg hg' hgh hfh hf'gh hg'fh ⟨i, α.1⟩ ⟨j, β.1⟩),
    prod_unit_right := fun {i _ _ _} α ↦ by
      exact cooperationalHom_eq_of_sigma
        ((CooperationalElem.cooperationalElem_cast_eq (Int.add_zero i) _ _
          fun {_ _} _ _ {_ _ _ _ _} _ _ ↦ rfl).symm.trans (S.prod_unit_right ⟨i, α.1⟩)),
    prod_unit_left := fun {j _ _ _} β ↦ by
      exact cooperationalHom_eq_of_sigma
        ((CooperationalElem.cooperationalElem_cast_eq (Int.zero_add j) _ _
          fun {_ _} _ _ {_ _ _ _ _} _ _ ↦ rfl).symm.trans (S.prod_unit_left ⟨j, β.1⟩)),
    pullback_unit := fun sq ↦ by exact cooperationalHom_eq_of_sigma (S.pullback_unit sq) }

theorem cooperationalHomBivariantTheory_val (F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (W : MorphismProperty C) (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    (cooperationalHomBivariantTheory F W).val i f = CooperationalHomElem F f i := rfl
@[simp, grind =] theorem cooperationalHomBivariantTheory_unit (F : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (W : MorphismProperty C) (X : C) :
    (cooperationalHomBivariantTheory F W).unit X = CooperationalHomElem.unit F X := rfl

end HomTheory
end CooperationalHom

/-! ### Relative `T`-compatible co-operational subtheory -/

section RelativeCompat

namespace BivariantTheory

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {indep : IndependentSquares C}

/-- Cartesian product `B₁ × B₂` of two `ℤ`-graded Fulton–MacPherson bivariant theories on
`(C, W, indep)`. -/
@[expose] def prodTheory (B₁ : BivariantTheory.{w} C W indep)
    (B₂ : BivariantTheory.{w'} C W indep) : BivariantTheory.{max w w'} C W indep where
  val i _ _ f := B₁.val i f × B₂.val i f
  prod hij hfg := AddMonoidHom.mk'
    (fun α ↦ AddMonoidHom.mk' (fun β ↦ (B₁.prod hij hfg α.1 β.1, B₂.prod hij hfg α.2 β.2))
      (fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)))
    (fun _ _ ↦ by ext β; exacts [DFunLike.congr_fun (map_add _ _ _) β.1,
      DFunLike.congr_fun (map_add _ _ _) β.2])
  pushforward hf hfg := AddMonoidHom.mk'
    (fun α ↦ (B₁.pushforward hf hfg α.1, B₂.pushforward hf hfg α.2))
    (fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _))
  pullback sq := AddMonoidHom.mk' (fun α ↦ (B₁.pullback sq α.1, B₂.pullback sq α.2))
    (fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _))
  unit X := (B₁.unit X, B₂.unit X)
  pushforward_id hX _ α := Prod.ext (B₁.pushforward_id hX α.1) (B₂.pushforward_id hX α.2)
  pullback_id sq α := Prod.ext (B₁.pullback_id sq α.1) (B₂.pullback_id sq α.2)
  prod_assoc hij hjk hijk₁ hijk₂ hfg hgh hfgh₁ hfgh₂ α β γ := Prod.ext
    (B₁.prod_assoc hij hjk hijk₁ hijk₂ hfg hgh hfgh₁ hfgh₂ α.1 β.1 γ.1)
    (B₂.prod_assoc hij hjk hijk₁ hijk₂ hfg hgh hfgh₁ hfgh₂ α.2 β.2 γ.2)
  pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α := Prod.ext
    (B₁.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.1)
    (B₂.pushforward_comp hf hg hfg hgh hfgh₁ hfgh₂ α.2)
  pullback_comp sq₁ sq₂ sq₁₂ α :=
    Prod.ext (B₁.pullback_comp sq₁ sq₂ sq₁₂ α.1) (B₂.pullback_comp sq₁ sq₂ sq₁₂ α.2)
  pushforward_prod hij hf hfg hgh hfgh₁ hfgh₂ α β := Prod.ext
    (B₁.pushforward_prod hij hf hfg hgh hfgh₁ hfgh₂ α.1 β.1)
    (B₂.pushforward_prod hij hf hfg hgh hfgh₁ hfgh₂ α.2 β.2)
  pullback_prod hij sq₁ sq₂ sq₁₂ hfg hfg' α β := Prod.ext
    (B₁.pullback_prod hij sq₁ sq₂ sq₁₂ hfg hfg' α.1 β.1)
    (B₂.pullback_prod hij sq₁ sq₂ sq₁₂ hfg hfg' α.2 β.2)
  pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α := Prod.ext
    (B₁.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.1)
    (B₂.pushforward_pullback sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α.2)
  projection_formula hij sq hg hg' hgh hfh hf'gh hg'fh α β := Prod.ext
    (B₁.projection_formula hij sq hg hg' hgh hfh hf'gh hg'fh α.1 β.1)
    (B₂.projection_formula hij sq hg hg' hgh hfh hf'gh hg'fh α.2 β.2)
  prod_unit_right α := Prod.ext (B₁.prod_unit_right α.1) (B₂.prod_unit_right α.2)
  prod_unit_left β := Prod.ext (B₁.prod_unit_left β.1) (B₂.prod_unit_left β.2)
  pullback_unit sq := Prod.ext (B₁.pullback_unit sq) (B₂.pullback_unit sq)

/-- First projection Grothendieck transformation `B₁ × B₂ → B₁`. -/
def fstTrans (B₁ : BivariantTheory.{w} C W indep) (B₂ : BivariantTheory.{w'} C W indep) :
    GrothendieckTrans (prodTheory B₁ B₂) B₁ where
  app _ _ _ _ := AddMonoidHom.fst _ _
  map_prod _ _ _ _ := rfl; map_pushforward _ _ _ := rfl; map_pullback _ _ := rfl

/-- Second projection Grothendieck transformation `B₁ × B₂ → B₂`. -/
def sndTrans (B₁ : BivariantTheory.{w} C W indep) (B₂ : BivariantTheory.{w'} C W indep) :
    GrothendieckTrans (prodTheory B₁ B₂) B₂ where
  app _ _ _ _ := AddMonoidHom.snd _ _
  map_prod _ _ _ _ := rfl; map_pushforward _ _ _ := rfl; map_pullback _ _ := rfl

end BivariantTheory

section

variable {C : Type u} [Category.{v} C] {F G : ℤ → Cᵒᵖ ⥤ AddCommGrpCat.{w}}
  (T : ∀ m : ℤ, F m ⟶ G m)

/-- Compatibility predicate stating that two co-operational bivariant elements `α` (over `F`) and
`β` (over `G`) commute with a degreewise natural transformation `T : ∀ m, F m ⟶ G m` across every
pullback square. -/
@[expose] def CooperationalCompat {X Y : C} {f : X ⟶ Y} {i : ℤ}
    (α : CooperationalHomElem F f i) (β : CooperationalHomElem G f i) : Prop :=
  ∀ {m n : ℤ} (hmn : m + i = n) {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (x : (F m).obj (op X')),
    (T n).app (op Y') (α.app hmn sq x) = β.app hmn sq ((T m).app (op X') x)

@[grind =] theorem cooperationalCompat_iff {X Y : C} {f : X ⟶ Y} {i : ℤ}
    (α : CooperationalHomElem F f i) (β : CooperationalHomElem G f i) :
    CooperationalCompat T α β ↔
      ∀ {m n : ℤ} (hmn : m + i = n) {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
        (sq : IsPullback g' f' f g) (x : (F m).obj (op X')),
        (T n).app (op Y') (α.app hmn sq x) = β.app hmn sq ((T m).app (op X') x) := Iff.rfl

theorem cooperationalCompat_add {X Y : C} {f : X ⟶ Y} {i : ℤ}
    {α₁ α₂ : CooperationalHomElem F f i} {β₁ β₂ : CooperationalHomElem G f i}
    (h₁ : CooperationalCompat T α₁ β₁) (h₂ : CooperationalCompat T α₂ β₂) :
    CooperationalCompat T (α₁ + α₂) (β₁ + β₂) := fun {_ n} hmn {_ _ _ _ _} sq x ↦ by
  change (T n).app (op _) (toAb (α₁.app hmn sq x) + toAb (α₂.app hmn sq x)) = _
  dsimp only [toAb]; rw [map_add, h₁ hmn sq x, h₂ hmn sq x]; rfl
theorem cooperationalCompat_neg {X Y : C} {f : X ⟶ Y} {i : ℤ}
    {α : CooperationalHomElem F f i} {β : CooperationalHomElem G f i}
    (h : CooperationalCompat T α β) : CooperationalCompat T (-α) (-β) :=
  fun {_ n} hmn {_ _ _ _ _} sq x ↦ by
    change (T n).app (op _) (-toAb (α.app hmn sq x)) = _
    dsimp only [toAb]; rw [map_neg, h hmn sq x]; rfl
theorem cooperationalCompat_unit (X : C) :
    CooperationalCompat T (CooperationalHomElem.unit F X) (CooperationalHomElem.unit G X) := by
  intro m n hmn X' Y' g' f' g sq x
  have hm : m = n := by omega
  subst hm
  exact DFunLike.congr_fun
    (congrArg AddCommGrpCat.Hom.hom ((T m).naturality (isoOfIsPullbackId sq).inv.op)) x
theorem cooperationalCompat_pullback
    {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) {i : ℤ}
    {α : CooperationalHomElem F f i} {β : CooperationalHomElem G f i}
    (h : CooperationalCompat T α β) :
    CooperationalCompat T
      (CooperationalHomElem.pullback sq α) (CooperationalHomElem.pullback sq β) :=
  fun {_ _} hmn {_ _ _ _ _} sq' x ↦ h hmn (sq'.paste_horiz sq) x

section PullbackCompat
variable [HasPullbacks C]
theorem cooperationalCompat_prod {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {i j k : ℤ}
    (hij : i + j = k) (hfg : f ≫ g = fg)
    {α₁ : CooperationalHomElem F f i} {β₁ : CooperationalHomElem G f i}
    {α₂ : CooperationalHomElem F g j} {β₂ : CooperationalHomElem G g j}
    (h₁ : CooperationalCompat T α₁ β₁) (h₂ : CooperationalCompat T α₂ β₂) :
    CooperationalCompat T
      (CooperationalHomElem.prod hij hfg α₁ α₂) (CooperationalHomElem.prod hij hfg β₁ β₂) := by
  intro m n hmn X' Z' u' fg' u sq x
  dsimp only [CooperationalHomElem.prod, CooperationalElem.prod]; rw [h₂, h₁]
theorem cooperationalCompat_pushforward {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {i : ℤ}
    (hf : W f) (hfg : f ≫ g = fg)
    {α : CooperationalHomElem F fg i} {β : CooperationalHomElem G fg i}
    (h : CooperationalCompat T α β) :
    CooperationalCompat T
      (CooperationalHomElem.pushforward hf hfg α) (CooperationalHomElem.pushforward hf hfg β) := by
  intro m n hmn Y' Z' u' g' u sq y
  dsimp only [CooperationalHomElem.pushforward, CooperationalElem.pushforward]
  rw [h]; exact congrArg (β.app hmn _)
    (DFunLike.congr_fun
      (congrArg AddCommGrpCat.Hom.hom ((T m).naturality (pullback.snd f u').op)) y)

/-- Relative `T`-compatible co-operational bivariant subtheory inside
`cooperationalHomBivariantTheory F W × cooperationalHomBivariantTheory G W`. -/
@[expose] noncomputable def cooperationalCompatSubtheory (W : MorphismProperty C) :
    BivariantSubtheory (BivariantTheory.prodTheory
      (cooperationalHomBivariantTheory F W) (cooperationalHomBivariantTheory G W)) where
  sub _ _ _ _ :=
    { carrier := { p | CooperationalCompat T p.1 p.2 },
      add_mem' := fun hp hq ↦ cooperationalCompat_add T hp hq,
      zero_mem' := fun {_ _} _ {_ _ _ _ _} _ _ ↦ map_zero ((T _).app (op _)).hom,
      neg_mem' := fun hp ↦ cooperationalCompat_neg T hp }
  prod_mem hij hfg _ _ hp hq := cooperationalCompat_prod T hij hfg hp hq
  pushforward_mem hf hfg _ hp := cooperationalCompat_pushforward T hf hfg hp
  pullback_mem sq _ hp := cooperationalCompat_pullback T sq hp
  unit_mem X := cooperationalCompat_unit T X
/-- Canonical unit-preserving Grothendieck transformation from the relative `T`-compatible
co-operational subtheory to the target co-operational bivariant theory over `G`. -/
noncomputable def cooperationalCompatGrothendieckTrans (W : MorphismProperty C) :
    GrothendieckTrans (cooperationalCompatSubtheory T W).toBivariantTheory
      (cooperationalHomBivariantTheory G W) :=
  (BivariantTheory.sndTrans _ _).comp (cooperationalCompatSubtheory T W).subtypeTrans
/-- Canonical unit-preserving Grothendieck transformation from the relative `T`-compatible
co-operational subtheory to the source co-operational bivariant theory over `F`. -/
noncomputable def cooperationalCompatFstTrans (W : MorphismProperty C) :
    GrothendieckTrans (cooperationalCompatSubtheory T W).toBivariantTheory
      (cooperationalHomBivariantTheory F W) :=
  (BivariantTheory.fstTrans _ _).comp (cooperationalCompatSubtheory T W).subtypeTrans
/-- When every component `(T m).app X` is surjective, the projection from the relative
`T`-compatible subtheory into `cooperationalHomBivariantTheory F W` is componentwise injective. -/
theorem injective_cooperationalCompatFstTrans_of_surjective (W : MorphismProperty C)
    (hT : ∀ (m : ℤ) (X : Cᵒᵖ), Function.Surjective ((T m).app X)) (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    Function.Injective ((cooperationalCompatFstTrans T W).app i f) := by
  intro p₁ p₂ h_eq
  rw [cooperationalCompatFstTrans, GrothendieckTrans.comp_app, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, BivariantSubtheory.subtypeTrans_app_apply,
    BivariantSubtheory.subtypeTrans_app_apply] at h_eq
  rcases p₁ with ⟨⟨α₁, β₁⟩, h₁⟩; rcases p₂ with ⟨⟨α₂, β₂⟩, h₂⟩
  have hα : α₁ = α₂ := h_eq; subst hα; refine Subtype.ext (Prod.ext rfl ?_)
  apply CooperationalHomElem.ext; ext m n hmn X' Y' g' f' g sq y
  rcases hT m (op X') y with ⟨x, rfl⟩; rw [← h₁ hmn sq x, ← h₂ hmn sq x]
/-- Subtheory of `cooperationalHomBivariantTheory F W` consisting of elements admitting a
`T`-compatible partner over `G`. -/
@[expose] noncomputable def cooperationalDescendableSubtheory (W : MorphismProperty C) :
    BivariantSubtheory (cooperationalHomBivariantTheory F W) where
  sub i _ _ f :=
    { carrier := { α | ∃ β : CooperationalHomElem G f i, CooperationalCompat T α β },
      add_mem' := fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨β₁ + β₂, cooperationalCompat_add T h₁ h₂⟩,
      zero_mem' := ⟨0, fun {_ _} _ {_ _ _ _ _} _ _ ↦ map_zero ((T _).app (op _)).hom⟩,
      neg_mem' := fun ⟨β, h⟩ ↦ ⟨-β, cooperationalCompat_neg T h⟩ }
  prod_mem hij hfg := fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦
    ⟨CooperationalHomElem.prod hij hfg β₁ β₂, cooperationalCompat_prod T hij hfg h₁ h₂⟩
  pushforward_mem hf hfg := fun ⟨β, h⟩ ↦
    ⟨CooperationalHomElem.pushforward hf hfg β, cooperationalCompat_pushforward T hf hfg h⟩
  pullback_mem sq := fun ⟨β, h⟩ ↦
    ⟨CooperationalHomElem.pullback sq β, cooperationalCompat_pullback T sq h⟩
  unit_mem X := ⟨CooperationalHomElem.unit G X, cooperationalCompat_unit T X⟩
/-- When every component `(T m).app X` is surjective, each `T`-descendable co-operational
element over `F` uniquely determines its compatible partner over `G`, yielding a unit-preserving
Grothendieck transformation `(cooperationalDescendableSubtheory T W).toBivariantTheory →
cooperationalHomBivariantTheory G W`. -/
noncomputable def cooperationalCompatGrothendieckTransOfSurjective
    (W : MorphismProperty C)
    (hT : ∀ (m : ℤ) (X : Cᵒᵖ), Function.Surjective ((T m).app X)) :
    GrothendieckTrans (cooperationalDescendableSubtheory T W).toBivariantTheory
      (cooperationalHomBivariantTheory G W) :=
  let huniq {i : ℤ} {X Y : C} {f : X ⟶ Y} {α : CooperationalHomElem F f i}
      {β₁ β₂ : CooperationalHomElem G f i}
      (h₁ : CooperationalCompat T α β₁) (h₂ : CooperationalCompat T α β₂) : β₁ = β₂ := by
    ext m n hmn X' Y' g' f' g sq y
    rcases hT m (op X') y with ⟨x, rfl⟩; rw [← h₁ hmn sq x, ← h₂ hmn sq x]
  let B := (cooperationalDescendableSubtheory T W).toBivariantTheory
  { app := fun i _ _ f ↦ AddMonoidHom.mk' (fun (α : B.val i f) ↦ Classical.choose α.2)
      (fun α₁ α₂ ↦ huniq (Classical.choose_spec (α₁ + α₂).2)
        (cooperationalCompat_add T (Classical.choose_spec α₁.2) (Classical.choose_spec α₂.2))),
    map_prod := fun hij hfg (α : B.val _ _) (β : B.val _ _) ↦
      huniq (Classical.choose_spec (B.prod hij hfg α β).2) (cooperationalCompat_prod T hij hfg
        (Classical.choose_spec α.2) (Classical.choose_spec β.2)),
    map_pushforward := fun hf hfg (α : B.val _ _) ↦
      huniq (Classical.choose_spec (B.pushforward hf hfg α).2)
        (cooperationalCompat_pushforward T hf hfg (Classical.choose_spec α.2)),
    map_pullback := fun sq (α : B.val _ _) ↦
      huniq (Classical.choose_spec (B.pullback sq α).2)
        (cooperationalCompat_pullback T sq (Classical.choose_spec α.2)) }

/-- Unit preservation of `cooperationalCompatGrothendieckTransOfSurjective`. -/
theorem preservesUnits_cooperationalCompatGrothendieckTransOfSurjective
    (W : MorphismProperty C)
    (hT : ∀ (m : ℤ) (X : Cᵒᵖ), Function.Surjective ((T m).app X)) :
    (cooperationalCompatGrothendieckTransOfSurjective T W hT).PreservesUnits := by
  intro X
  let u₀ : (cooperationalDescendableSubtheory T W).toBivariantTheory.val 0 (𝟙 X) :=
    ⟨CooperationalHomElem.unit F X, ⟨CooperationalHomElem.unit G X, cooperationalCompat_unit T X⟩⟩
  change Classical.choose u₀.2 = CooperationalHomElem.unit G X
  apply CooperationalHomElem.ext; ext m n hmn X' Y' g' f' g sq y
  rcases hT m (op X') y with ⟨x, rfl⟩
  rw [← Classical.choose_spec u₀.2 hmn sq x]; exact cooperationalCompat_unit T X hmn sq x

end PullbackCompat
end
end RelativeCompat

/-! ### Operational bivariant theory for covariant functors -/

section Operational

/-- A degree-`i` operational bivariant element on `f : X ⟶ Y` relative to a `ℤ`-graded covariant
functor `B : ℤ → C ⥤ AddCommGrpCat.{w}`, assigning to every pullback square `(g', f', f, g)` and
degree relation `m - i = n` a group homomorphism `(B m).obj Y' →+ (B n).obj X'` natural under
horizontal pullback pasting. -/
@[ext]
structure OperationalElem {C : Type u} [Category.{v} C] (B : ℤ → C ⥤ AddCommGrpCat.{w})
    {X Y : C} (f : X ⟶ Y) (i : ℤ) where
  /-- Component homomorphism `(B m).obj Y' →+ (B n).obj X'` across a pullback square. -/
  app : ∀ {m n : ℤ}, m - i = n → ∀ {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y},
    IsPullback g' f' f g → ((B m).obj Y' →+ (B n).obj X')
  /-- Covariant pullback naturality along a second pullback square `(h', f'', f', h)`. -/
  naturality : ∀ {m n : ℤ} (hmn : m - i = n) {X'' X' Y'' Y' : C}
    {h' : X'' ⟶ X'} {g' : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {h : Y'' ⟶ Y'}
    (sq₁ : IsPullback g' f' f g) (sq₂ : IsPullback h' f'' f' h) (y : (B m).obj Y''),
    app hmn sq₁ ((B m).map h y) = (B n).map h' (app hmn (sq₂.paste_horiz sq₁) y)

/-- Pointwise zero element of `OperationalElem`. -/
local instance instZeroOperationalElem {C : Type u} [Category.{v} C]
    (B : ℤ → C ⥤ AddCommGrpCat.{w}) {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    Zero (OperationalElem B f i) where
  zero :=
    { app := fun {_ _} _ {_ _ _ _ _} _ ↦ 0,
      naturality := fun {_ _} _ {_ _ _ _ _ _ _ _ _ _} _ _ _ ↦ by simp }
/-- Pointwise addition of `OperationalElem`. -/
local instance instAddOperationalElem {C : Type u} [Category.{v} C]
    (B : ℤ → C ⥤ AddCommGrpCat.{w}) {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    Add (OperationalElem B f i) where
  add α β :=
    { app := fun {_ _} hmn {_ _ _ _ _} sq ↦ α.app hmn sq + β.app hmn sq,
      naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ y ↦ by
        dsimp only [AddMonoidHom.add_apply]
        rw [α.naturality hmn sq₁ sq₂ y, β.naturality hmn sq₁ sq₂ y, map_add] }
/-- Pointwise negation of `OperationalElem`. -/
local instance instNegOperationalElem {C : Type u} [Category.{v} C]
    (B : ℤ → C ⥤ AddCommGrpCat.{w}) {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    Neg (OperationalElem B f i) where
  neg α :=
    { app := fun {_ _} hmn {_ _ _ _ _} sq ↦ -α.app hmn sq,
      naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ y ↦ by
        dsimp only [AddMonoidHom.neg_apply]; rw [α.naturality hmn sq₁ sq₂ y, map_neg] }

instance instAddCommGroupOperationalElem {C : Type u} [Category.{v} C]
    (B : ℤ → C ⥤ AddCommGrpCat.{w}) {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    AddCommGroup (OperationalElem B f i) where
  zero := 0; add := (· + ·); neg := (- ·)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  nsmul := nsmulRec; zsmul := zsmulRec

namespace OperationalElem
variable {C : Type u} [Category.{v} C] {B : ℤ → C ⥤ AddCommGrpCat.{w}}

private theorem app_congr {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : OperationalElem B f i)
    {m n : ℤ} (hmn : m - i = n) {X' Y' : C} {g₁' g₂' : X' ⟶ X} {f₁' f₂' : X' ⟶ Y'} {g₁ g₂ : Y' ⟶ Y}
    (hg' : g₁' = g₂') (hf' : f₁' = f₂') (hg : g₁ = g₂)
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (y : (B m).obj Y') : α.app hmn sq₁ y = α.app hmn sq₂ y := by subst hg' hf' hg; rfl
private theorem app_deg_eq {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : OperationalElem B f i)
    {m₁ m₂ n₁ n₂ : ℤ} (hm : m₁ = m₂) (hn : n₁ = n₂) (hmn₁ : m₁ - i = n₁) (hmn₂ : m₂ - i = n₂)
    {X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (y₁ : (B m₁).obj Y') (y₂ : (B m₂).obj Y')
    (hy : castType (α := fun k ↦ (B k).obj Y') hm y₁ = y₂) :
    castType (α := fun k ↦ (B k).obj X') hn (α.app hmn₁ sq y₁) = α.app hmn₂ sq y₂ := by
  subst hm hn hy; rfl
private theorem app_of_iso {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : OperationalElem B f i)
    {m n : ℤ} (hmn : m - i = n) {X₁' Y₁' X₂' Y₂' : C} {g₁' : X₁' ⟶ X} {f₁' : X₁' ⟶ Y₁'}
    {g₁ : Y₁' ⟶ Y} {g₂' : X₂' ⟶ X} {f₂' : X₂' ⟶ Y₂'} {g₂ : Y₂' ⟶ Y}
    (sq₁ : IsPullback g₁' f₁' f g₁) (sq₂ : IsPullback g₂' f₂' f g₂)
    (eX : X₁' ≅ X₂') (eY : Y₁' ≅ Y₂') (hg' : eX.hom ≫ g₂' = g₁') (hg : eY.hom ≫ g₂ = g₁)
    (hf' : eX.hom ≫ f₂' = f₁' ≫ eY.hom) (y : (B m).obj Y₁') :
    α.app hmn sq₂ ((B m).map eY.hom y) = (B n).map eX.hom (α.app hmn sq₁ y) := by
  have hsq : IsPullback eX.hom f₁' f₂' eY.hom := IsPullback.of_horiz_isIso ⟨hf'⟩
  rw [α.app_congr hmn hg'.symm rfl hg.symm sq₁ (hsq.paste_horiz sq₂), α.naturality hmn sq₂ hsq y]
private theorem app_eq_of_isPullback {X Y : C} {f : X ⟶ Y} {i : ℤ} (α : OperationalElem B f i)
    {m n : ℤ} (hmn : m - i = n) {X₁' X₂' Y' : C} {g₁' : X₁' ⟶ X} {f₁' : X₁' ⟶ Y'}
    {g₂' : X₂' ⟶ X} {f₂' : X₂' ⟶ Y'} {g : Y' ⟶ Y}
    (sq₁ : IsPullback g₁' f₁' f g) (sq₂ : IsPullback g₂' f₂' f g) (y : (B m).obj Y') :
    α.app hmn sq₂ y = (B n).map (sq₁.isoIsPullback _ _ sq₂).hom (α.app hmn sq₁ y) := by
  simpa using α.app_of_iso hmn sq₁ sq₂ (sq₁.isoIsPullback _ _ sq₂) (Iso.refl Y')
    (sq₁.isoIsPullback_hom_fst _ _ sq₂) (Category.id_comp g) (by simp) y

variable (B) in
/-- Multiplicative unit `1_X` in degree `0` on `𝟙 X` for `OperationalElem`. -/
noncomputable def unit (X : C) : OperationalElem B (𝟙 X) 0 where
  app := fun {_ _} _ {_ Y'} {_ _ _} sq ↦ AddMonoidHom.mk'
    (fun y ↦
      (B _).map (isoOfIsPullbackId sq).inv (castType (α := fun k ↦ (B k).obj Y') (by omega) y))
    (fun y₁ y₂ ↦ by rw [castType_ab_add B (by omega) Y' y₁ y₂, map_add])
  naturality := fun {m n} hmn {_ _ _ _} {h' _ _ f' _ h} sq₁ sq₂ y ↦ by
    simp only [AddMonoidHom.mk'_apply]
    have h_iso : h ≫ (isoOfIsPullbackId sq₁).inv =
        (isoOfIsPullbackId (sq₂.paste_horiz sq₁)).inv ≫ h' := by
      have hf' : IsIso f' := by rw [← isoOfIsPullbackId_hom sq₁]; infer_instance
      rw [← cancel_mono f', Category.assoc, isoOfIsPullbackId_inv_snd, Category.comp_id,
        Category.assoc, sq₂.w, ← Category.assoc, isoOfIsPullbackId_inv_snd, Category.id_comp]
    have hmap := castType_ab_map B (by omega : m = n) h y; dsimp only at hmap
    rw [← hmap, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, h_iso]

/-- Operational bivariant product `α • β` along `i + j = k` and `f ≫ g = fg`. -/
noncomputable def prod [HasPullbacks C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z}
    {i j k : ℤ} (hij : i + j = k) (hfg : f ≫ g = fg)
    (α : OperationalElem B f i) (β : OperationalElem B g j) : OperationalElem B fg k where
  app := fun {m n} hmn {_ _} {_ _ u} sq ↦
    (α.app (by omega : (m - j) - i = n) (isPullback_liftLeft hfg sq)).comp (β.app rfl (sqPb g u))
  naturality := fun {m n} hmn {_ _ _ _} {h' _ _ _ u h} sq₁ sq₂ z ↦ by
    dsimp only [AddMonoidHom.comp_apply]; let sq_top := horiz_paste_liftLeft_sq hfg sq₁ sq₂
    have hnat : ((sqPb g (h ≫ u)).isoIsPullback _ _
        ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u))).hom = (prod_nat_iso g u h).hom := rfl
    rw [β.naturality rfl (sqPb g u) (sqPb (pullback.snd g u) h) z,
      β.app_eq_of_isPullback rfl (sqPb g (h ≫ u))
        ((sqPb (pullback.snd g u) h).paste_horiz (sqPb g u)) z,
      hnat, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      α.naturality (by omega : (m - j) - i = n) (isPullback_liftLeft hfg sq₁) sq_top
        (β.app rfl (sqPb g (h ≫ u)) z),
      α.app_congr (by omega) rfl rfl (prod_nat_iso_fst' g u h).symm
        (isPullback_liftLeft hfg (sq₂.paste_horiz sq₁))
        (sq_top.paste_horiz (isPullback_liftLeft hfg sq₁))]

/-- Operational pushforward `f_* α` along `f ≫ g = fg`. -/
noncomputable def pushforward [HasPullbacks C] {W : MorphismProperty C}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} {i : ℤ}
    (_hf : W f) (hfg : f ≫ g = fg) (α : OperationalElem B fg i) : OperationalElem B g i where
  app := fun {_ _} hmn {_ _} {u' _ _} sq ↦
    ((B _).map (pullback.snd f u')).hom.comp (α.app hmn (hfg ▸ (sqPb f u').paste_vert sq))
  naturality := fun {_ _} hmn {_ _ _ _} {h' u' g'' _ u h} sq₁ sq₂ z ↦ by
    dsimp only [AddMonoidHom.comp_apply]; let sqT := sqPb (pullback.snd f u') h'
    have hV₂ : IsPullback (pullback.fst (pullback.snd f u') h' ≫ pullback.fst f u')
        (pullback.snd (pullback.snd f u') h' ≫ g'') fg (h ≫ u) :=
      hfg ▸ (sqT.paste_horiz (sqPb f u')).paste_vert (sq₂.paste_horiz sq₁)
    have h_iso := α.app_of_iso hmn (hfg ▸ (sqPb f (h' ≫ u')).paste_vert (sq₂.paste_horiz sq₁)) hV₂
      (prod_nat_iso f u' h') (Iso.refl _) (prod_nat_iso_fst f u' h') (Category.id_comp _)
      (by simpa [Category.assoc] using congrArg (· ≫ g'') (prod_nat_iso_snd f u' h')) z
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso
    rw [α.naturality hmn (hfg ▸ (sqPb f u').paste_vert sq₁) (sqT.paste_vert sq₂) z,
      α.app_congr hmn rfl rfl rfl
        ((sqT.paste_vert sq₂).paste_horiz (hfg ▸ (sqPb f u').paste_vert sq₁)) hV₂ z,
      h_iso, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp, sqT.w,
      ← Category.assoc, prod_nat_iso_snd f u' h']

/-- Operational pullback `g^* α` across a pullback square `(g', f', f, g)`. -/
def pullback {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) {i : ℤ} (α : OperationalElem B f i) : OperationalElem B f' i where
  app := fun {_ _} hmn {_ _ _ _ _} sq' ↦ α.app hmn (sq'.paste_horiz sq)
  naturality := fun {_ _} hmn {_ _ _ _ _ _ _ _ _ _} sq₁ sq₂ y ↦ by
    dsimp only; rw [α.app_congr hmn (Category.assoc _ _ _) rfl (Category.assoc _ _ _)
      ((sq₂.paste_horiz sq₁).paste_horiz sq) (sq₂.paste_horiz (sq₁.paste_horiz sq)),
      α.naturality hmn (sq₁.paste_horiz sq) sq₂ y]

end OperationalElem

section OpTheory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- `ℤ`-graded abelian-group-valued operational bivariant theory `f ↦ OperationalElem B f i`
associated to a `ℤ`-graded covariant functor `B : ℤ → C ⥤ AddCommGrpCat.{w}`. -/
@[expose] noncomputable def operationalBivariantTheory (B : ℤ → C ⥤ AddCommGrpCat.{w})
    (W : MorphismProperty C) :
    BivariantTheory.{max u v w} C W (IndependentSquares.allPullbacks C) where
  val i _ _ f := OperationalElem B f i
  prod := fun {i j k _ _ _ _ _ _} hij hfg ↦ AddMonoidHom.mk'
    (fun α ↦ AddMonoidHom.mk' (fun β ↦ OperationalElem.prod hij hfg α β)
      (fun _ _ ↦ by ext m n hmn X' Y' g' f' g sq z
                    exact map_add (α.app (by omega) (isPullback_liftLeft hfg sq)) _ _))
    (fun _ _ ↦ by ext; rfl)
  pushforward := fun hf hfg ↦ AddMonoidHom.mk' (fun α ↦ OperationalElem.pushforward hf hfg α)
    (fun _ _ ↦ by ext m n hmn X' Y' g' f' g sq z
                  simp only [OperationalElem.pushforward, AddMonoidHom.comp_apply]
                  exact map_add _ _ _)
  pullback := fun sq ↦
    AddMonoidHom.mk' (fun α ↦ OperationalElem.pullback sq α) (fun _ _ ↦ by ext; rfl)
  unit X := OperationalElem.unit B X
  pushforward_id := fun {i X Y} _ f α ↦ by
    ext m n hmn Y' Z' u' f' u sq z
    simp only [OperationalElem.pushforward, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
    rw [α.app_congr hmn ((Category.comp_id _).symm.trans (sqPb (𝟙 X) u').w)
      rfl (Category.id_comp u).symm (Category.id_comp f ▸ (sqPb (𝟙 X) u').paste_vert sq)
      ((pushforward_id_sq u' f').paste_horiz sq)]
    simpa using (α.naturality hmn sq (pushforward_id_sq u' f') z).symm
  pullback_id := fun sq α ↦ by
    ext m n hmn X' Y' g' f' g sq' y; simp only [OperationalElem.pullback, AddMonoidHom.mk'_apply]
    exact α.app_congr _ (Category.comp_id _) rfl (Category.comp_id _) (sq'.paste_horiz sq) sq' y
  prod_assoc := fun {i j k ij jk ijk X Y Z D f g h fg gh fgh}
      hij hjk hijk₁ _ hfg hgh hfgh₁ hfgh₂ α β γ ↦ by
    subst hij hjk hijk₁; ext m n hmn X' D' u' fgh' u sq z
    simp only [OperationalElem.prod, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
    let sq_h := sqPb h u; let sq_g := sqPb g (pullback.fst h u)
    let sq_g₂ := isPullback_liftLeft hgh (sqPb gh u); let φ := sq_g.isoIsPullback _ _ sq_g₂
    have hα := α.app_of_iso rfl (isPullback_liftLeft hfg (isPullback_liftLeft hfgh₁ sq))
      (isPullback_liftLeft hfgh₂ sq) (Iso.refl X') φ
      (Category.id_comp u') (sq_g.isoIsPullback_hom_fst _ _ sq_g₂)
      (by simpa using (assoc_liftLeft_comp hfg hgh hfgh₁ hfgh₂ sq).symm)
      (β.app rfl sq_g (γ.app rfl (sqPb h u) z))
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at hα
    rw [← β.app_eq_of_isPullback rfl sq_g sq_g₂ (γ.app rfl (sqPb h u) z)] at hα
    have h_lhs := α.app_deg_eq rfl (by omega : (m - k) - j - i = n) rfl (by omega)
      (isPullback_liftLeft hfg (isPullback_liftLeft hfgh₁ sq))
      (β.app rfl sq_g (γ.app rfl (sqPb h u) z)) _ rfl
    have h_rhs := α.app_deg_eq (by omega : (m - k) - j = m - (j + k))
      (by omega : (m - k) - j - i = n) rfl (by omega) (isPullback_liftLeft hfgh₂ sq)
      (β.app rfl sq_g₂ (γ.app rfl (sqPb h u) z)) _
      (β.app_deg_eq rfl (by omega) rfl (by omega) sq_g₂ (γ.app rfl (sqPb h u) z) _ rfl)
    exact h_lhs.symm.trans ((congrArg (castType (α := fun k ↦ (B k).obj X')
      (by omega : (m - k) - j - i = n)) hα.symm).trans h_rhs)
  pushforward_comp := fun {i X Y Z D f g h gh fgh} hf hg hfg hgh hfgh₁ hfgh₂ α ↦ by
    ext m n hmn Z' D' u' h' u sq z
    simp only [OperationalElem.pushforward, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
    let hfg_eq : f ≫ g = f ≫ g := rfl; let φ := pushforward_comp_iso hfg_eq u'
    have hV₂ : IsPullback (pullback.fst f (pullback.fst g u'))
        (pullback.snd f (pullback.fst g u') ≫ pullback.snd g u' ≫ h') fgh u :=
      hfgh₂ ▸ (sqPb f (pullback.fst g u')).paste_vert (hgh ▸ (sqPb g u').paste_vert sq)
    have h_iso := α.app_of_iso hmn (hfgh₁ ▸ (sqPb (f ≫ g) u').paste_vert sq) hV₂ φ (Iso.refl D')
      (pushforward_comp_iso_fst hfg_eq u') (Category.id_comp u)
      (by simpa using congrArg (· ≫ h') (pushforward_comp_iso_snd hfg_eq u')) z
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso
    rw [← congrArg ((B n).map) (pushforward_comp_iso_snd hfg_eq u'), Functor.map_comp,
      ConcreteCategory.comp_apply, Functor.map_comp, ConcreteCategory.comp_apply, ← h_iso]
  pullback_comp := fun {i X'' X' X Y'' Y' Y h' g' f'' f' f h g} sq₁ sq₂ sq₁₂ α ↦ by
    ext m n hmn X''' Y''' u' f''' u sq y
    simp only [OperationalElem.pullback, AddMonoidHom.mk'_apply]
    exact α.app_congr _ (Category.assoc u' h' g').symm rfl (Category.assoc u h g).symm
      (sq.paste_horiz sq₁₂) ((sq.paste_horiz sq₁).paste_horiz sq₂) y
  pushforward_prod := fun {i j k X Y Z D f g h fg gh fgh} hij hf hfg hgh hfgh₁ hfgh₂ α β ↦ by
    subst hij; ext m n hmn Y' D' u' gh' u sq z
    simp only [OperationalElem.pushforward, OperationalElem.prod, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply]
    exact congrArg ((B n).map (pullback.snd f u'))
      (α.app_congr (by omega) rfl (pushforward_prod_liftLeft_eq hfg hgh hfgh₁ hfgh₂ sq) rfl
        (isPullback_liftLeft hfgh₁ (hfgh₂ ▸ (sqPb f u').paste_vert sq))
        (hfg ▸ (sqPb f u').paste_vert (isPullback_liftLeft hgh sq)) (β.app rfl (sqPb h u) z))
  pullback_prod := fun {i j k X' X Y' Y Z' Z h'' f' f h' g' g h fg fg'}
      hij sq₁ sq₂ sq₁₂ hfg hfg' α β ↦ by
    subst hij; ext m n hmn X'' Z'' u' fg'' u sq z
    simp only [OperationalElem.pullback, OperationalElem.prod, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply]
    have hφ_fst : ((sqPb g (u ≫ h)).isoIsPullback _ _ ((sqPb g' u).paste_horiz sq₂)).hom ≫
        pullback.fst g' u ≫ h' = pullback.fst g (u ≫ h) :=
      (sqPb g (u ≫ h)).isoIsPullback_hom_fst _ _ ((sqPb g' u).paste_horiz sq₂)
    rw [β.app_eq_of_isPullback rfl (sqPb g (u ≫ h)) ((sqPb g' u).paste_horiz sq₂) z]
    have h_iso := α.app_of_iso (by omega : (m - j) - i = n)
      (isPullback_liftLeft hfg (sq.paste_horiz sq₁₂))
      ((isPullback_liftLeft hfg' sq).paste_horiz sq₁)
      (Iso.refl X'') ((sqPb g (u ≫ h)).isoIsPullback _ _ ((sqPb g' u).paste_horiz sq₂))
      (Category.id_comp (u' ≫ h'')) hφ_fst
      (by simpa using (pullback_prod_liftLeft_comp sq₁ sq₂ sq₁₂ hfg hfg' sq).symm)
      (β.app rfl (sqPb g (u ≫ h)) z)
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso; exact h_iso.symm
  pushforward_pullback := fun {i X' X Y' Y Z' Z h'' f' f h' g' g h fg fg'}
      sq₁ sq₂ sq₁₂ hf hf' hfg hfg' α ↦ by
    ext m n hmn Y'' Z'' u' g'' u sq z
    simp only [OperationalElem.pushforward, OperationalElem.pullback, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply]
    let sq₁' : IsPullback h'' f' f h' := sq₁; let φ := pushforward_pullback_iso sq₁' u'
    have h_iso := α.app_of_iso hmn ((hfg' ▸ (sqPb f' u').paste_vert sq).paste_horiz sq₁₂)
      (hfg ▸ (sqPb f (u' ≫ h')).paste_vert (sq.paste_horiz sq₂)) φ (Iso.refl Z'')
      (pushforward_pullback_iso_fst sq₁' u') (Category.id_comp (u ≫ h))
      (by simpa [Category.assoc] using congrArg (· ≫ g'') (pushforward_pullback_iso_snd sq₁' u')) z
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso
    rw [h_iso, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      pushforward_pullback_iso_snd sq₁' u']
  projection_formula := fun {i j k X' X Y' Y Z g' f' f g h gh fh f'gh}
      hij sq hg hg' hgh hfh hf'gh hg'fh α β ↦ by
    subst hij; ext m n hmn X'' Z' u' fh' u sq_fh z
    simp only [OperationalElem.pushforward, OperationalElem.pullback, OperationalElem.prod,
      AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
    let sq_gh' : IsPullback (pullback.fst g (pullback.fst h u))
        (pullback.snd g (pullback.fst h u) ≫ pullback.snd h u) gh u :=
      hgh ▸ (sqPb g (pullback.fst h u)).paste_vert (sqPb h u)
    let sq_f' := isPullback_liftLeft hf'gh (hg'fh ▸ (sqPb g' u').paste_vert sq_fh)
    let sq_f := isPullback_liftLeft hfh sq_fh
    let sq_top := proj_formula_top_sq sq hgh hfh hf'gh hg'fh sq_fh
    have hbot : pullback.fst gh u ≫ g =
        (((sqPb gh u).isoIsPullback _ _ sq_gh').hom ≫ pullback.snd g (pullback.fst h u)) ≫
          pullback.fst h u := by
      rw [Category.assoc, ← (sqPb g (pullback.fst h u)).w, ← Category.assoc,
        (sqPb gh u).isoIsPullback_hom_fst]
    rw [β.app_eq_of_isPullback rfl (sqPb gh u) sq_gh' z,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      α.naturality (by omega : (m - j) - i = n) sq_f sq_top (β.app rfl (sqPb gh u) z),
      α.app_congr (by omega) (sqPb g' u').w.symm rfl hbot.symm
        (sq_top.paste_horiz sq_f) (sq_f'.paste_horiz sq)]
  prod_unit_right := fun {i X Y f} α ↦ by
    ext m n hmn X' Y' g' f' g sq y
    simp only [OperationalElem.prod, OperationalElem.unit, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply] at hmn ⊢
    have hn : m - i = n := by omega
    subst hn
    let sqR := sqPb (𝟙 Y) g; let sqL := isPullback_liftLeft (Category.comp_id f) sq
    have h_iso := α.app_of_iso rfl sq sqL (Iso.refl X') (isoOfIsPullbackId sqR).symm
      (Category.id_comp g') (isoOfIsPullbackId_inv_fst sqR)
      (by rw [← cancel_mono (isoOfIsPullbackId sqR).hom, Category.assoc f', Iso.symm_hom,
            Iso.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp,
            isoOfIsPullbackId_hom, liftLeft_snd]) y
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso
    exact (α.app_deg_eq (Int.sub_zero m) rfl (by omega) rfl sqL _ _
      (by rw [← castType_ab_map B (Int.sub_zero m), castType_trans_self, Iso.symm_hom])).trans h_iso
  prod_unit_left := fun {j X Y f} β ↦ by
    ext m n hmn X' Y' g' f' g sq y
    simp only [OperationalElem.prod, OperationalElem.unit, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply] at hmn ⊢
    have hn : m - j = n := by omega
    subst hn
    let sqR := sqPb f g; let sqL := isPullback_liftLeft (Category.id_comp f) sq
    have h_iso := β.app_of_iso rfl sqR sq (isoOfIsPullbackId sqL).symm (Iso.refl Y')
      (isoOfIsPullbackId_inv_fst sqL) (Category.id_comp g)
      (by rw [← cancel_epi (isoOfIsPullbackId sqL).hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
            Iso.refl_hom, Category.comp_id, isoOfIsPullbackId_hom, liftLeft_snd]) y
    simp only [Iso.refl_hom, map_id, ConcreteCategory.id_apply] at h_iso; exact h_iso.symm
  pullback_unit := fun {X' X g} sq ↦ by
    ext m n hmn X'' Y'' g' f' g₂ sq'' y
    simp only [OperationalElem.pullback, OperationalElem.unit, AddMonoidHom.mk'_apply]
    rw [isoOfIsPullbackId_inv_eq (sq''.paste_horiz sq) sq'']

theorem operationalBivariantTheory_val (B : ℤ → C ⥤ AddCommGrpCat.{w}) (W : MorphismProperty C)
    (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    (operationalBivariantTheory B W).val i f = OperationalElem B f i := rfl
@[simp, grind =] theorem operationalBivariantTheory_unit (B : ℤ → C ⥤ AddCommGrpCat.{w})
    (W : MorphismProperty C) (X : C) :
    (operationalBivariantTheory B W).unit X = OperationalElem.unit B X := rfl
end OpTheory
end Operational

/-! ### Nontrivial intended-domain witnesses on `Type` -/
section Witnesses
/-- Constant `ℤ`-graded contravariant functor `Typeᵒᵖ ⥤ AddCommGrpCat.{0}` with value `ℤ`. -/
def constIntContravariantFunctor : ℤ → Typeᵒᵖ ⥤ AddCommGrpCat.{0} :=
  fun _ ↦ { obj := fun _ ↦ AddCommGrpCat.of ℤ, map := fun _ ↦ 𝟙 (AddCommGrpCat.of ℤ) }
/-- Constant `ℤ`-graded covariant functor `Type ⥤ AddCommGrpCat.{0}` with value `ℤ`. -/
def constIntCovariantFunctor : ℤ → Type ⥤ AddCommGrpCat.{0} :=
  fun _ ↦ { obj := fun _ ↦ AddCommGrpCat.of ℤ, map := fun _ ↦ 𝟙 (AddCommGrpCat.of ℤ) }
/-- Every graded fiber of `cooperationalHomBivariantTheory constIntContravariantFunctor W` is
nontrivial. -/
instance instNontrivialCooperationalHomVal (W : MorphismProperty Type) (i : ℤ)
    {X Y : Type} (f : X ⟶ Y) :
    Nontrivial ((cooperationalHomBivariantTheory constIntContravariantFunctor W).val i f) where
  exists_pair_ne := by
    let α : CooperationalHomElem constIntContravariantFunctor f i :=
      { toCooperationalElem :=
          { app := fun {_ _} _ {_ _ _ _ _} _ x ↦ x,
            naturality := fun {_ _} _ {_ _ _ _ _ _ _ _ _ _} _ _ _ ↦ rfl },
        map_add' := fun {_ _} _ {_ _ _ _ _} _ _ _ ↦ rfl }
    exact ⟨α, 0, fun h ↦ Int.one_ne_zero (congrArg
      (fun (β : CooperationalHomElem constIntContravariantFunctor f i) ↦
        β.app (Int.zero_add i) (IsPullback.id_horiz f) (1 : ℤ)) h)⟩
/-- The multiplicative unit `1_X` in
`cooperationalHomBivariantTheory constIntContravariantFunctor W` is nonzero for every type `X`. -/
theorem cooperationalHom_unit_ne_zero (W : MorphismProperty Type) (X : Type) :
    (cooperationalHomBivariantTheory constIntContravariantFunctor W).unit X ≠ 0 := fun h ↦ by
  change CooperationalHomElem.unit constIntContravariantFunctor X = 0 at h
  exact Int.one_ne_zero (congrArg
    (fun (β : CooperationalHomElem constIntContravariantFunctor (𝟙 X) 0) ↦
      β.app (m := 0) (n := 0) rfl (IsPullback.id_horiz (𝟙 X)) (1 : ℤ)) h)
/-- Every graded fiber of `operationalBivariantTheory constIntCovariantFunctor W` is nontrivial. -/
instance instNontrivialOperationalVal (W : MorphismProperty Type) (i : ℤ)
    {X Y : Type} (f : X ⟶ Y) :
    Nontrivial ((operationalBivariantTheory constIntCovariantFunctor W).val i f) where
  exists_pair_ne := by
    let α : OperationalElem constIntCovariantFunctor f i :=
      { app := fun {_ _} _ {_ _ _ _ _} _ ↦ AddMonoidHom.id _,
        naturality := fun {_ _} _ {_ _ _ _ _ _ _ _ _ _} _ _ _ ↦ rfl }
    exact ⟨α, 0, fun h ↦ Int.one_ne_zero (congrArg
      (fun (β : OperationalElem constIntCovariantFunctor f i) ↦
        β.app (Int.zero_sub i) (IsPullback.id_horiz f) (1 : ℤ)) h)⟩
/-- The multiplicative unit `1_X` in `operationalBivariantTheory constIntCovariantFunctor W` is
nonzero for every type `X`. -/
theorem operational_unit_ne_zero (W : MorphismProperty Type) (X : Type) :
    (operationalBivariantTheory constIntCovariantFunctor W).unit X ≠ 0 := fun h ↦ by
  change OperationalElem.unit constIntCovariantFunctor X = 0 at h
  exact Int.one_ne_zero (congrArg (fun (β : OperationalElem constIntCovariantFunctor (𝟙 X) 0) ↦
    β.app (m := 0) (n := 0) rfl (IsPullback.id_horiz (𝟙 X)) (1 : ℤ)) h)
end Witnesses
end CooperationalSet
end PaperLib.CategoryTheory
