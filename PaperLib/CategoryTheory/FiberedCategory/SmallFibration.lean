module

public import PaperLib.CategoryTheory.FiberedCategory.Externalization
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# Small Fibrations and Bénabou's Characterization

This module introduces globally small and locally small functors (`Functor.GloballySmall` and
`Functor.LocallySmall`), establishes their invariance under `BasedEquivalence`, verifies both
properties for `InternalCategory.Externalization.extProj`, proves Bénabou's small-fibration
characterization (`Functor.IsFibered.small_iff_globallySmall_and_locallySmall`) over any finitely
complete base category, and constructs a finite-groupoid counterexample showing that
`Limits.HasPullbacks 𝒮` alone does not suffice for an externalization to be locally small.

## Main declarations

- `CategoryTheory.Functor.GloballySmall`, `CategoryTheory.Functor.globallySmall_def`,
  `CategoryTheory.Functor.globallySmall_iff`: existence of a generic object `T` receiving a
  strongly cartesian morphism from every object.
- `CategoryTheory.Functor.LocallySmall`, `CategoryTheory.Functor.locallySmall_def`,
  `CategoryTheory.Functor.locallySmall_iff`: terminal-span condition for pairs of objects in each
  fiber.
- `CategoryTheory.BasedEquivalence.globallySmall_iff`,
  `CategoryTheory.BasedEquivalence.locallySmall_iff`,
  `CategoryTheory.InternalCategory.Externalization.globallySmall`,
  `CategoryTheory.InternalCategory.Externalization.locallySmall`: invariance under based equivalence
  and verification for externalizations.
- `CategoryTheory.Functor.IsFibered.small_iff_globallySmall_and_locallySmall`: characterization of
  Grothendieck fibrations over a finitely complete base equivalent over `𝒮` to the externalization
  of an internal category in `𝒮`.
- `CategoryTheory.Limits.hasPullbacks_of_groupoid`,
  `CategoryTheory.InternalCategory.exists_hasPullbacks_globallySmall_not_locallySmall`,
  `CategoryTheory.InternalCategory.exists_nontrivial_externalization_small`,
  `CategoryTheory.Functor.exists_nontrivial_isFibered_not_globallySmall`: groupoid pullbacks,
  failure of local smallness over `SingleObj (Multiplicative (ZMod 2))`, and nontrivial witnesses.
-/

public section

namespace CategoryTheory

open Opposite Limits

universe v u v₂ u₂ v₃ u₃

section SmallFibrations

namespace Functor

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- A functor `p : 𝒳 ⥤ 𝒮` is *globally small* if there exists a generic object `T : 𝒳` such that
every object `X : 𝒳` admits a strongly `p`-cartesian morphism `f : X ⟶ T` over `p.map f`. -/
def GloballySmall (p : 𝒳 ⥤ 𝒮) : Prop :=
  ∃ T : 𝒳, ∀ X : 𝒳, ∃ f : X ⟶ T, p.IsStronglyCartesian (p.map f) f

/-- Explicit unfolding of `Functor.GloballySmall`. -/
lemma globallySmall_def (p : 𝒳 ⥤ 𝒮) :
    p.GloballySmall = ∃ T : 𝒳, ∀ X : 𝒳, ∃ f : X ⟶ T, p.IsStronglyCartesian (p.map f) f := by
  rfl

/-- Unfolded characterization of `Functor.GloballySmall`. -/
@[grind =]
lemma globallySmall_iff (p : 𝒳 ⥤ 𝒮) :
    p.GloballySmall ↔ ∃ T : 𝒳, ∀ X : 𝒳, ∃ f : X ⟶ T, p.IsStronglyCartesian (p.map f) f := by
  exact Iff.rfl

/-- A functor `p : 𝒳 ⥤ 𝒮` is *locally small* if for every `I : 𝒮` and `X Y : p.Fiber I`, there
exists a span `(H : 𝒳, f : H ⟶ X.1, g : H ⟶ Y.1)` with `f` strongly `p`-cartesian over `p.map f`
and `p.map f ≫ eqToHom X.2 = p.map g ≫ eqToHom Y.2`, which is terminal among all spans
`(K : 𝒳, f' : K ⟶ X.1, g' : K ⟶ Y.1)` satisfying the same conditions. -/
def LocallySmall (p : 𝒳 ⥤ 𝒮) : Prop :=
  ∀ ⦃I : 𝒮⦄ (X Y : p.Fiber I),
    ∃ (H : 𝒳) (f : H ⟶ X.1) (g : H ⟶ Y.1),
      p.IsStronglyCartesian (p.map f) f ∧
      p.map f ≫ eqToHom X.2 = p.map g ≫ eqToHom Y.2 ∧
      ∀ ⦃K : 𝒳⦄ (f' : K ⟶ X.1) (g' : K ⟶ Y.1),
        p.IsStronglyCartesian (p.map f') f' →
        p.map f' ≫ eqToHom X.2 = p.map g' ≫ eqToHom Y.2 →
        ∃! h : K ⟶ H, h ≫ f = f' ∧ h ≫ g = g'

/-- Explicit unfolding of `Functor.LocallySmall`. -/
lemma locallySmall_def (p : 𝒳 ⥤ 𝒮) :
    p.LocallySmall =
      ∀ ⦃I : 𝒮⦄ (X Y : p.Fiber I),
        ∃ (H : 𝒳) (f : H ⟶ X.1) (g : H ⟶ Y.1),
          p.IsStronglyCartesian (p.map f) f ∧
          p.map f ≫ eqToHom X.2 = p.map g ≫ eqToHom Y.2 ∧
          ∀ ⦃K : 𝒳⦄ (f' : K ⟶ X.1) (g' : K ⟶ Y.1),
            p.IsStronglyCartesian (p.map f') f' →
            p.map f' ≫ eqToHom X.2 = p.map g' ≫ eqToHom Y.2 →
            ∃! h : K ⟶ H, h ≫ f = f' ∧ h ≫ g = g' := by
  rfl

/-- Unfolded characterization of `Functor.LocallySmall`. -/
@[grind =]
lemma locallySmall_iff (p : 𝒳 ⥤ 𝒮) :
    p.LocallySmall ↔
      ∀ ⦃I : 𝒮⦄ (X Y : p.Fiber I),
        ∃ (H : 𝒳) (f : H ⟶ X.1) (g : H ⟶ Y.1),
          p.IsStronglyCartesian (p.map f) f ∧
          p.map f ≫ eqToHom X.2 = p.map g ≫ eqToHom Y.2 ∧
          ∀ ⦃K : 𝒳⦄ (f' : K ⟶ X.1) (g' : K ⟶ Y.1),
            p.IsStronglyCartesian (p.map f') f' →
            p.map f' ≫ eqToHom X.2 = p.map g' ≫ eqToHom Y.2 →
            ∃! h : K ⟶ H, h ≫ f = f' ∧ h ≫ g = g' := by
  exact Iff.rfl

end Functor

namespace BasedEquivalence

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}

private lemma isStronglyCartesian_map_of {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {a b : 𝒳} {u : R ⟶ S}
    (φ : a ⟶ b) (hp : p.IsStronglyCartesian u φ) :
    p.IsStronglyCartesian (p.map φ) φ := by
  subst_hom_lift p u φ
  exact hp

private lemma globallySmall_of_basedEquiv {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) (hp : p.GloballySmall) : q.GloballySmall := by
  obtain ⟨T, hT⟩ := hp
  refine ⟨e.basedToEquivalence.functor.obj T, fun Y ↦ ?_⟩
  obtain ⟨f, hf⟩ := hT (e.basedToEquivalence.inverse.obj Y)
  have _ := hf
  have _ : q.IsStronglyCartesian (q.map (e.basedToEquivalence.functor.map f))
      (e.basedToEquivalence.functor.map f) :=
    isStronglyCartesian_map_of _ (e.preserves_isStronglyCartesian (p.map f) f)
  have _ : q.IsHomLift (q.map (e.basedToEquivalence.counitInv.app Y))
      (e.basedToEquivalence.counitInv.app Y) :=
    Functor.IsHomLift.map _
  have _ : q.IsStronglyCartesian (q.map (e.basedToEquivalence.counitInv.app Y))
      (e.basedToEquivalence.counitInv.app Y) :=
    Functor.IsStronglyCartesian.of_isIso q _ (e.basedToEquivalence.counitInv.app Y)
  have hcomp : q.IsStronglyCartesian
      (q.map (e.basedToEquivalence.counitInv.app Y) ≫ q.map (e.basedToEquivalence.functor.map f))
      (e.basedToEquivalence.counitInv.app Y ≫ e.basedToEquivalence.functor.map f) :=
    Functor.IsStronglyCartesian.comp q
  exact ⟨e.basedToEquivalence.counitInv.app Y ≫ e.basedToEquivalence.functor.map f,
    isStronglyCartesian_map_of _ hcomp⟩

/-- Global smallness is invariant under `BasedEquivalence`. -/
theorem globallySmall_iff (e : BasedEquivalence p q) :
    p.GloballySmall ↔ q.GloballySmall :=
  ⟨globallySmall_of_basedEquiv e, globallySmall_of_basedEquiv e.basedSymm⟩

private lemma basedEquiv_counitInv_comp_map {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) {K' : 𝒴} {Y₁ : 𝒴} (f' : K' ⟶ Y₁) :
    e.basedToEquivalence.counitInv.app K' ≫
      e.basedToEquivalence.functor.map (e.basedToEquivalence.inverse.map f') ≫
      e.basedToEquivalence.counit.app Y₁ = f' := by
  have hnat : e.basedToEquivalence.counitInv.app K' ≫
      e.basedToEquivalence.functor.map (e.basedToEquivalence.inverse.map f') =
      f' ≫ e.basedToEquivalence.counitInv.app Y₁ :=
        (e.basedToEquivalence.counitInv.naturality f').symm
  rw [← Category.assoc, hnat, Category.assoc, e.basedToEquivalence.counitIso_inv_hom_id_app,
    Category.comp_id]

private lemma basedEquiv_counit_conj {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) {K' : 𝒴} {H : 𝒳}
    (h' : K' ⟶ e.basedToEquivalence.functor.obj H) :
    e.basedToEquivalence.counitInv.app K' ≫
      e.basedToEquivalence.functor.map (e.basedToEquivalence.inverse.map h' ≫
        e.basedToEquivalence.unitInv.app H) = h' := by
  rw [e.basedToEquivalence.functor.map_comp, ← e.basedToEquivalence.counit_app_functor]
  exact basedEquiv_counitInv_comp_map e h'

private lemma basedEquiv_map_counit_proj {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) {I : 𝒮} {K : 𝒳} {Yobj : 𝒴} (hy : q.obj Yobj = I)
    (φ : K ⟶ e.basedToEquivalence.inverse.obj Yobj) :
    q.map (e.basedToEquivalence.functor.map φ ≫ e.basedToEquivalence.counit.app Yobj) ≫ eqToHom hy =
      eqToHom (e.functor.w_obj K) ≫ p.map φ ≫
        eqToHom ((e.inverse.w_obj Yobj).trans hy) := by
  have h0 : p.IsHomLift (p.map φ) φ :=
    @Functor.IsHomLift.map _ _ _ _ p _ _ φ
  have h1 : q.IsHomLift (p.map φ) (e.basedToEquivalence.functor.map φ) :=
    @BasedFunctor.preserves_isHomLift _ _ _ _ e.functor _ _ _ _ _ φ h0
  have h2 : q.IsHomLift (𝟙 (q.obj Yobj)) (e.basedToEquivalence.counit.app Yobj) :=
    BasedEquivalence.basedToEquivalence_counit_isHomLift e Yobj
  have h1_fac := @IsHomLift.fac' _ _ _ _ q _ _ _ _ _ _ h1
  have h2_fac := @IsHomLift.fac' _ _ _ _ q _ _ _ _ _ _ h2
  rw [q.map_comp, h1_fac, h2_fac]
  simp only [Category.assoc, Category.id_comp, eqToHom_trans]
  rfl

private lemma basedEquiv_inverse_map_proj {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) {I : 𝒮} {K' Yobj : 𝒴} (hy : q.obj Yobj = I)
    (ψ : K' ⟶ Yobj) :
    p.map (e.basedToEquivalence.inverse.map ψ) ≫ eqToHom ((e.inverse.w_obj Yobj).trans hy) =
      eqToHom (e.inverse.w_obj K') ≫ q.map ψ ≫ eqToHom hy := by
  have h0 : q.IsHomLift (q.map ψ) ψ :=
    @Functor.IsHomLift.map _ _ _ _ q _ _ ψ
  have h1 : p.IsHomLift (q.map ψ) (e.basedToEquivalence.inverse.map ψ) :=
    @BasedFunctor.preserves_isHomLift _ _ _ _ e.inverse _ _ _ _ _ ψ h0
  have h1_fac := @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ _ h1
  rw [h1_fac]
  simp only [Category.assoc]
  exact congrArg (eqToHom (e.inverse.w_obj K') ≫ q.map ψ ≫ ·) (eqToHom_trans _ _)

private lemma basedEquiv_inverse_map_counit_unitInv {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) {K' : 𝒴} {Y₁ : 𝒴} (f' : K' ⟶ Y₁) :
    e.basedToEquivalence.inverse.map (f' ≫ e.basedToEquivalence.counitInv.app Y₁) ≫
      e.basedToEquivalence.unitInv.app (e.basedToEquivalence.inverse.obj Y₁) =
      e.basedToEquivalence.inverse.map f' := by
  have htri : e.basedToEquivalence.unit.app (e.basedToEquivalence.inverse.obj Y₁) ≫
      e.basedToEquivalence.inverse.map (e.basedToEquivalence.counit.app Y₁) =
      𝟙 (e.basedToEquivalence.inverse.obj Y₁) :=
    e.basedToEquivalence.unit_inverse_comp Y₁
  have h1 : e.basedToEquivalence.inverse.map (e.basedToEquivalence.counit.app Y₁) =
      e.basedToEquivalence.unitInv.app (e.basedToEquivalence.inverse.obj Y₁) := by
    have hcomp :=
      congrArg (e.basedToEquivalence.unitInv.app (e.basedToEquivalence.inverse.obj Y₁) ≫ ·) htri
    rw [← Category.assoc] at hcomp
    have h1' : e.basedToEquivalence.unitInv.app (e.basedToEquivalence.inverse.obj Y₁) ≫
        e.basedToEquivalence.unit.app (e.basedToEquivalence.inverse.obj Y₁) =
        𝟙 _ := e.basedToEquivalence.unitIso_inv_hom_id_app _
    rw [h1', Category.id_comp] at hcomp
    simpa using hcomp
  rw [e.basedToEquivalence.inverse.map_comp, ← h1, Category.assoc,
    ← e.basedToEquivalence.inverse.map_comp, e.basedToEquivalence.counitIso_inv_hom_id_app,
    e.basedToEquivalence.inverse.map_id, Category.comp_id]

private lemma locallySmall_of_basedEquiv {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (e : BasedEquivalence p q) (hp : p.LocallySmall) : q.LocallySmall := by
  intro I Y₁ Y₂
  rcases Y₁ with ⟨Y₁obj, hy₁⟩
  rcases Y₂ with ⟨Y₂obj, hy₂⟩
  change q.obj Y₁obj = I at hy₁
  change q.obj Y₂obj = I at hy₂
  let X₁obj : 𝒳 := e.basedToEquivalence.inverse.obj Y₁obj
  let X₂obj : 𝒳 := e.basedToEquivalence.inverse.obj Y₂obj
  let hx₁ : p.obj X₁obj = I := (e.inverse.w_obj Y₁obj).trans hy₁
  let hx₂ : p.obj X₂obj = I := (e.inverse.w_obj Y₂obj).trans hy₂
  obtain ⟨H, f, g, hf_sc, hfg_eq, hterm⟩ := hp ⟨X₁obj, hx₁⟩ ⟨X₂obj, hx₂⟩
  dsimp only at f g hf_sc hfg_eq hterm
  have _ := hf_sc
  have hsc_f : q.IsStronglyCartesian
      (q.map (e.basedToEquivalence.functor.map f) ≫ q.map (e.basedToEquivalence.counit.app Y₁obj))
      (e.basedToEquivalence.functor.map f ≫ e.basedToEquivalence.counit.app Y₁obj) := by
    have _ : q.IsStronglyCartesian (q.map (e.basedToEquivalence.functor.map f))
        (e.basedToEquivalence.functor.map f) :=
      isStronglyCartesian_map_of _ (e.preserves_isStronglyCartesian (p.map f) f)
    have _ : q.IsHomLift (q.map (e.basedToEquivalence.counit.app Y₁obj))
        (e.basedToEquivalence.counit.app Y₁obj) := Functor.IsHomLift.map _
    have _ : q.IsStronglyCartesian (q.map (e.basedToEquivalence.counit.app Y₁obj))
        (e.basedToEquivalence.counit.app Y₁obj) :=
      Functor.IsStronglyCartesian.of_isIso q _ (e.basedToEquivalence.counit.app Y₁obj)
    exact Functor.IsStronglyCartesian.comp q
  refine ⟨e.basedToEquivalence.functor.obj H,
    e.basedToEquivalence.functor.map f ≫ e.basedToEquivalence.counit.app Y₁obj,
    e.basedToEquivalence.functor.map g ≫ e.basedToEquivalence.counit.app Y₂obj,
    isStronglyCartesian_map_of _ hsc_f, ?_, ?_⟩
  · exact (basedEquiv_map_counit_proj e hy₁ f).trans
      (congrArg (eqToHom (e.functor.w_obj H) ≫ ·) hfg_eq |>.trans
        (basedEquiv_map_counit_proj e hy₂ g).symm)
  · intro K' f' g' hf'_sc hfg'
    dsimp only at f' g' hf'_sc hfg'
    have _ := hf'_sc
    have hf₀_sc : p.IsStronglyCartesian (p.map (e.basedToEquivalence.inverse.map f'))
        (e.basedToEquivalence.inverse.map f') :=
      isStronglyCartesian_map_of _ (e.basedSymm.preserves_isStronglyCartesian (q.map f') f')
    have hfg₀ : p.map (e.basedToEquivalence.inverse.map f') ≫ eqToHom hx₁ =
        p.map (e.basedToEquivalence.inverse.map g') ≫ eqToHom hx₂ :=
      (basedEquiv_inverse_map_proj e hy₁ f').trans
        ((congrArg (eqToHom (e.inverse.w_obj K') ≫ ·) hfg').trans
          (basedEquiv_inverse_map_proj e hy₂ g').symm)
    obtain ⟨h₀, ⟨hh₀₁, hh₀₂⟩, hh₀_uniq⟩ :=
      hterm (e.basedToEquivalence.inverse.map f') (e.basedToEquivalence.inverse.map g') hf₀_sc hfg₀
    refine ⟨e.basedToEquivalence.counitInv.app K' ≫ e.basedToEquivalence.functor.map h₀, ⟨?_, ?_⟩,
      ?_⟩
    · rw [Category.assoc, ← Category.assoc (e.basedToEquivalence.functor.map h₀),
        ← e.basedToEquivalence.functor.map_comp, hh₀₁]
      exact basedEquiv_counitInv_comp_map e f'
    · rw [Category.assoc, ← Category.assoc (e.basedToEquivalence.functor.map h₀),
        ← e.basedToEquivalence.functor.map_comp, hh₀₂]
      exact basedEquiv_counitInv_comp_map e g'
    · intro h' ⟨hh'₁, hh'₂⟩
      have hh₀'₁ : (e.basedToEquivalence.inverse.map h' ≫ e.basedToEquivalence.unitInv.app H) ≫ f =
          e.basedToEquivalence.inverse.map f' := by
        rw [Category.assoc, ← e.basedToEquivalence.unitInv_naturality f, ← Category.assoc,
          ← e.basedToEquivalence.inverse.map_comp]
        have hcomp : h' ≫ e.basedToEquivalence.functor.map f =
            f' ≫ e.basedToEquivalence.counitInv.app Y₁obj := by
          rw [← hh'₁, Category.assoc, Category.assoc,
            e.basedToEquivalence.counitIso_hom_inv_id_app, Category.comp_id]
        rw [hcomp]
        exact basedEquiv_inverse_map_counit_unitInv e f'
      have hh₀'₂ : (e.basedToEquivalence.inverse.map h' ≫ e.basedToEquivalence.unitInv.app H) ≫ g =
          e.basedToEquivalence.inverse.map g' := by
        rw [Category.assoc, ← e.basedToEquivalence.unitInv_naturality g, ← Category.assoc,
          ← e.basedToEquivalence.inverse.map_comp]
        have hcomp : h' ≫ e.basedToEquivalence.functor.map g =
            g' ≫ e.basedToEquivalence.counitInv.app Y₂obj := by
          rw [← hh'₂, Category.assoc, Category.assoc,
            e.basedToEquivalence.counitIso_hom_inv_id_app, Category.comp_id]
        rw [hcomp]
        exact basedEquiv_inverse_map_counit_unitInv e g'
      have heq := hh₀_uniq
        (e.basedToEquivalence.inverse.map h' ≫ e.basedToEquivalence.unitInv.app H)
        ⟨hh₀'₁, hh₀'₂⟩
      calc h' = e.basedToEquivalence.counitInv.app K' ≫
              e.basedToEquivalence.functor.map
                (e.basedToEquivalence.inverse.map h' ≫ e.basedToEquivalence.unitInv.app H) :=
            (basedEquiv_counit_conj e h').symm
        _ = e.basedToEquivalence.counitInv.app K' ≫ e.basedToEquivalence.functor.map h₀ := by
          rw [heq]

/-- Local smallness is invariant under `BasedEquivalence`. -/
theorem locallySmall_iff (e : BasedEquivalence p q) :
    p.LocallySmall ↔ q.LocallySmall :=
  ⟨locallySmall_of_basedEquiv e, locallySmall_of_basedEquiv e.basedSymm⟩

end BasedEquivalence

private lemma compGeneralized_congr {𝒮 : Type u} [Category.{v} 𝒮] {E : InternalCategory 𝒮}
    {W : 𝒮} {f₁ f₂ g₁ g₂ : W ⟶ E.mor} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : f₁ ≫ E.tgt = g₁ ≫ E.src) (h₂ : f₂ ≫ E.tgt = g₂ ≫ E.src) :
    E.compGeneralized f₁ g₁ h₁ = E.compGeneralized f₂ g₂ h₂ := by
  subst hf hg; rfl

namespace InternalCategory.Externalization

variable {𝒮 : Type u} [Category.{v} 𝒮]

/-- The externalization `Externalization.extProj E` of any internal category
`E : InternalCategory 𝒮`
is globally small, witnessed by `Externalization.genericObj E`. -/
theorem globallySmall (E : InternalCategory 𝒮) : (extProj E).GloballySmall :=
  ⟨genericObj E, fun X ↦ ⟨genericLift E X, genericLift_isStronglyCartesian E X⟩⟩

/-- Over a finitely complete base category `𝒮`, the externalization `Externalization.extProj E` of
any internal category `E : InternalCategory 𝒮` is locally small. -/
theorem locallySmall (E : InternalCategory 𝒮) [HasFiniteLimits 𝒮] :
    (extProj E).LocallySmall := by
  intro I X Y
  rcases X with ⟨⟨I₁, α⟩, hX⟩; change I₁ = I at hX; cases hX
  rcases Y with ⟨⟨I₂, β⟩, hY⟩; change I₂ = I at hY; cases hY
  let a : I ⟶ E.obj ⨯ E.obj := prod.lift α.toHom β.toHom
  let b : E.mor ⟶ E.obj ⨯ E.obj := prod.lift E.src E.tgt
  let J_H : 𝒮 := pullback a b
  let u_H : J_H ⟶ I := pullback.fst a b
  let m_H : J_H ⟶ E.mor := pullback.snd a b
  have hm_src : m_H ≫ E.src = u_H ≫ α.toHom := by
    simpa [a, b, u_H, m_H, Category.assoc] using
      (congrArg (· ≫ prod.fst) (pullback.condition (f := a) (g := b))).symm
  have hm_tgt : m_H ≫ E.tgt = u_H ≫ β.toHom := by
    simpa [a, b, u_H, m_H, Category.assoc] using
      (congrArg (· ≫ prod.snd) (pullback.condition (f := a) (g := b))).symm
  let H : Externalization E := ⟨J_H, (E.extIndexedCat.map u_H.op).toFunctor.obj α⟩
  let f : H ⟶ ⟨I, α⟩ := IndexedBundle.cartesianLift u_H α
  let g : H ⟶ ⟨I, β⟩ :=
    { base := u_H
      fiber := ⟨m_H, hm_src, by change m_H ≫ E.tgt = u_H ≫ β.toHom; exact hm_tgt⟩ }
  have hf_sc : (extProj E).IsStronglyCartesian ((extProj E).map f) f :=
    (IndexedBundle.isCartesianHom_iff_isStronglyCartesian f).mp
      (IndexedBundle.isCartesianHom_cartesianLift u_H α)
  refine ⟨H, f, g, hf_sc, rfl, ?_⟩
  intro K f' g' hf'_sc hfg'
  dsimp only at f' g' hf'_sc hfg'
  have hbase_eq : f'.base = g'.base := by simpa [IndexedBundle.forget_def] using hfg'
  have hf'_cart : IndexedBundle.IsCartesianHom f' :=
    (IndexedBundle.isCartesianHom_iff_isStronglyCartesian f').mpr hf'_sc
  rw [IndexedBundle.isCartesianHom_iff] at hf'_cart
  let _ := hf'_cart
  let g'_fib : (E.extIndexedCat.map f'.base.op).toFunctor.obj α ⟶
      (E.extIndexedCat.map f'.base.op).toFunctor.obj β :=
    inv f'.fiber ≫ g'.fiber ≫ eqToHom (by rw [hbase_eq])
  let m' : K.base ⟶ E.mor := g'_fib.val
  have hm'_src : m' ≫ E.src = f'.base ≫ α.toHom := g'_fib.src_eq
  have hm'_tgt : m' ≫ E.tgt = f'.base ≫ β.toHom := g'_fib.tgt_eq
  have hw' : f'.base ≫ a = m' ≫ b := by ext <;> simp [a, b, hm'_src, hm'_tgt]
  let h₀ : K.base ⟶ J_H := pullback.lift f'.base m' hw'
  have hu : h₀ ≫ u_H = f'.base := pullback.lift_fst f'.base m' hw'
  have hm : h₀ ≫ m_H = m' := pullback.lift_snd f'.base m' hw'
  let h_fib : K.fiber ⟶ (E.extIndexedCat.map h₀.op).toFunctor.obj H.fiber :=
    f'.fiber ≫ eqToHom (InternalFiber.ext (by
      change f'.base ≫ α.toHom = h₀ ≫ u_H ≫ α.toHom; rw [← Category.assoc, hu]))
  have hh_val : h_fib.val = f'.fiber.val := InternalFiber.comp_eqToHom_val _ _
  let h : K ⟶ H := { base := h₀, fiber := h_fib }
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · refine IndexedBundle.hom_ext hu (InternalFiber.hom_ext ?_)
    rw [InternalFiber.comp_eqToHom_val]
    change (h ≫ IndexedBundle.cartesianLift u_H α).fiber.val = f'.fiber.val
    rw [comp_cartesianLift_fiber_val u_H α h, hh_val]
  · refine IndexedBundle.hom_ext (hu.trans hbase_eq) (InternalFiber.hom_ext ?_)
    rw [InternalFiber.comp_eqToHom_val]
    have hcomp_hg := comp_fiber_val h g
    have heq_fib : f'.fiber ≫ g'_fib = g'.fiber ≫ eqToHom (by rw [hbase_eq]) := by
      dsimp [g'_fib]; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    have heq_fib_val : (f'.fiber ≫ g'_fib).val = g'.fiber.val := by
      have hv := congrArg InternalFiber.InternalFiberHom.val heq_fib
      rwa [InternalFiber.comp_eqToHom_val] at hv
    have hcomp_fg : (f'.fiber ≫ g'_fib).val =
        E.compGeneralized f'.fiber.val g'_fib.val (by rw [f'.fiber.tgt_eq, g'_fib.src_eq]) := rfl
    exact hcomp_hg.trans ((compGeneralized_congr hh_val hm _ _).trans
      (hcomp_fg.symm.trans heq_fib_val))
  · intro h' ⟨hh'f, hh'g⟩
    have hh'b : h'.base ≫ u_H = f'.base := by
      simpa [f, IndexedBundle.cartesianLift_def] using congrArg IndexedBundle.Hom.base hh'f
    have hh'fib : h'.fiber.val = f'.fiber.val := by
      have hval :=
        congrArg InternalFiber.InternalFiberHom.val (IndexedBundle.hom_fiber_eq_of_eq hh'f)
      rw [InternalFiber.comp_eqToHom_val] at hval
      change (h' ≫ IndexedBundle.cartesianLift u_H α).fiber.val = f'.fiber.val at hval
      rwa [comp_cartesianLift_fiber_val u_H α h'] at hval
    have hh'm : h'.base ≫ m_H = m' := by
      have hval :=
        congrArg InternalFiber.InternalFiberHom.val (IndexedBundle.hom_fiber_eq_of_eq hh'g)
      rw [InternalFiber.comp_eqToHom_val, comp_fiber_val h' g] at hval
      dsimp [g] at hval
      have hSrc : (h'.base ≫ m_H) ≫ E.src =
          ((E.extIndexedCat.map f'.base.op).toFunctor.obj α).toHom := by
        change (h'.base ≫ m_H) ≫ E.src = f'.base ≫ α.toHom
        rw [Category.assoc, hm_src, ← Category.assoc, hh'b]
      have hTgt : (h'.base ≫ m_H) ≫ E.tgt =
          ((E.extIndexedCat.map f'.base.op).toFunctor.obj β).toHom := by
        change (h'.base ≫ m_H) ≫ E.tgt = f'.base ≫ β.toHom
        rw [Category.assoc, hm_tgt, ← Category.assoc, hh'b]
      let m'_hom : (E.extIndexedCat.map f'.base.op).toFunctor.obj α ⟶
          (E.extIndexedCat.map f'.base.op).toFunctor.obj β := ⟨h'.base ≫ m_H, hSrc, hTgt⟩
      have hfib_eq : f'.fiber ≫ m'_hom = g'.fiber ≫ eqToHom (by rw [hbase_eq]) := by
        apply InternalFiber.hom_ext
        rw [InternalFiber.comp_val, InternalFiber.comp_eqToHom_val]
        exact (compGeneralized_congr hh'fib.symm rfl _ _).trans hval
      have hinv := congrArg (inv f'.fiber ≫ ·) hfib_eq
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at hinv
      exact congrArg InternalFiber.InternalFiberHom.val hinv
    refine IndexedBundle.hom_ext (pullback.hom_ext (hh'b.trans hu.symm) (hh'm.trans hm.symm)) ?_
    apply InternalFiber.hom_ext; rw [InternalFiber.comp_eqToHom_val]; exact hh'fib.trans hh_val.symm

end InternalCategory.Externalization

end SmallFibrations

section SmallFibrationCharacterization

private lemma lift_map {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) {a b : 𝒳} (φ : a ⟶ b) : p.IsHomLift (p.map φ) φ :=
  @Functor.IsHomLift.map _ _ _ _ p _ _ φ

private lemma fac_of_lift {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒳} {u : R ⟶ S} {φ : a ⟶ b} (h : p.IsHomLift u φ) :
    p.map φ = eqToHom (IsHomLift.domain_eq p u φ) ≫ u ≫
      eqToHom (IsHomLift.codomain_eq p u φ).symm :=
  @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ _ h

private lemma isStronglyCartesian_map_of' {𝒮 : Type u} [Category.{v} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {a b : 𝒳} {u : R ⟶ S}
    (φ : a ⟶ b) (hp : p.IsStronglyCartesian u φ) :
    p.IsStronglyCartesian (p.map φ) φ := by
  subst_hom_lift p u φ
  exact hp

private lemma isStronglyCartesian_comp_eqToHom {𝒮 : Type u} [Category.{v} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮} {R S S' : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (hS : S = S') (φ : a ⟶ b) (hp : p.IsStronglyCartesian u φ) :
    p.IsStronglyCartesian (u ≫ eqToHom hS) φ := by
  subst hS; simpa using hp

private structure SmallSpanData {𝒮 : Type u} [Category.{v} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered] [HasFiniteLimits 𝒮] where
  c : p.Cleavage
  T : 𝒳
  gen : ∀ X : 𝒳, ∃ α : X ⟶ T, p.IsStronglyCartesian (p.map α) α
  H : 𝒳
  s : H ⟶ T
  t : H ⟶ T
  hs : p.IsStronglyCartesian (p.map s) s
  span_uniq : ∀ ⦃K : 𝒳⦄ (α' β' : K ⟶ T),
    p.IsStronglyCartesian (p.map α') α' → ∃! h : K ⟶ H, h ≫ s = α' ∧ h ≫ t = β'

private noncomputable def mkSmallSpanData {𝒮 : Type u} [Category.{v} 𝒮]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered] [HasFiniteLimits 𝒮]
    (hG : p.GloballySmall) (hL : p.LocallySmall) : SmallSpanData p := by
  let c : p.Cleavage := Functor.IsFibered.cleavage p
  let T : 𝒳 := Classical.choose hG
  have hgen : ∀ X : 𝒳, ∃ α : X ⟶ T, p.IsStronglyCartesian (p.map α) α :=
    Classical.choose_spec hG
  let E₀ : 𝒮 := p.obj T
  let π₁ : E₀ ⨯ E₀ ⟶ E₀ := Limits.prod.fst
  let π₂ : E₀ ⨯ E₀ ⟶ E₀ := Limits.prod.snd
  let T₁ : 𝒳 := c.obj π₁
  let φ₁ : T₁ ⟶ T := c.lift π₁
  let hT₁ : p.obj T₁ = (E₀ ⨯ E₀) := c.proj π₁
  let T₂ : 𝒳 := c.obj π₂
  let φ₂ : T₂ ⟶ T := c.lift π₂
  let hT₂ : p.obj T₂ = (E₀ ⨯ E₀) := c.proj π₂
  let H : 𝒳 := Classical.choose (hL ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩)
  have hspec := Classical.choose_spec (hL ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩)
  let fH : H ⟶ T₁ := Classical.choose hspec
  have hfspec := Classical.choose_spec hspec
  let gH : H ⟶ T₂ := Classical.choose hfspec
  have hgspec := Classical.choose_spec hfspec
  have hfH : p.IsStronglyCartesian (p.map fH) fH := hgspec.1
  have hfgH : p.map fH ≫ eqToHom hT₁ = p.map gH ≫ eqToHom hT₂ := hgspec.2.1
  have htermH := hgspec.2.2
  let s : H ⟶ T := fH ≫ φ₁
  let t : H ⟶ T := gH ≫ φ₂
  have hs : p.IsStronglyCartesian (p.map s) s := by
    have _ := isStronglyCartesian_comp_eqToHom (p.map fH) hT₁ fH hfH
    have _ := c.instIsStronglyCartesian π₁
    have hcomp : p.IsStronglyCartesian ((p.map fH ≫ eqToHom hT₁) ≫ π₁) (fH ≫ φ₁) :=
      Functor.IsStronglyCartesian.comp p
    exact isStronglyCartesian_map_of' (fH ≫ φ₁) hcomp
  refine ⟨c, T, hgen, H, s, t, hs, ?_⟩
  intro K α' β' hα'
  let k : p.obj K ⟶ (E₀ ⨯ E₀) := prod.lift (p.map α') (p.map β')
  have _ := c.instIsStronglyCartesian π₁
  have _ := c.instIsStronglyCartesian π₂
  have _ := lift_map p α'
  have _ := lift_map p β'
  let f' : K ⟶ T₁ :=
    Functor.IsStronglyCartesian.map p π₁ φ₁ (g := k) (prod.lift_fst _ _).symm α'
  let g' : K ⟶ T₂ :=
    Functor.IsStronglyCartesian.map p π₂ φ₂ (g := k) (prod.lift_snd _ _).symm β'
  have hf'_fac : f' ≫ φ₁ = α' :=
    Functor.IsStronglyCartesian.fac p π₁ φ₁ (prod.lift_fst _ _).symm α'
  have hg'_fac : g' ≫ φ₂ = β' :=
    Functor.IsStronglyCartesian.fac p π₂ φ₂ (prod.lift_snd _ _).symm β'
  have hf'_lift : p.IsHomLift k f' :=
    Functor.IsStronglyCartesian.map_isHomLift p π₁ φ₁ (prod.lift_fst _ _).symm α'
  have hg'_lift : p.IsHomLift k g' :=
    Functor.IsStronglyCartesian.map_isHomLift p π₂ φ₂ (prod.lift_snd _ _).symm β'
  have hf'_sc : p.IsStronglyCartesian (p.map f') f' := by
    have _ : p.IsStronglyCartesian (k ≫ π₁) (f' ≫ φ₁) := by
      rw [hf'_fac, prod.lift_fst]; exact hα'
    have hk_sc : p.IsStronglyCartesian k f' :=
      Functor.IsStronglyCartesian.of_comp p (g := π₁) (ψ := φ₁)
    exact isStronglyCartesian_map_of' f' hk_sc
  have hfg' : p.map f' ≫ eqToHom hT₁ = p.map g' ≫ eqToHom hT₂ := by
    rw [fac_of_lift p hf'_lift, fac_of_lift p hg'_lift]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
  obtain ⟨h, ⟨hh₁, hh₂⟩, huniq⟩ := htermH f' g' hf'_sc hfg'
  refine ⟨h, ⟨by rw [← Category.assoc, hh₁, hf'_fac],
    by rw [← Category.assoc, hh₂, hg'_fac]⟩, ?_⟩
  intro h' ⟨hh's, hh't⟩
  have hφ₁_fac : p.map φ₁ = eqToHom hT₁ ≫ π₁ := by
    simpa [E₀] using fac_of_lift p (c.instIsHomLift π₁)
  have hφ₂_fac : p.map φ₂ = eqToHom hT₂ ≫ π₂ := by
    simpa [E₀] using fac_of_lift p (c.instIsHomLift π₂)
  have hf'_map : p.map (h' ≫ fH) ≫ eqToHom hT₁ = k := by
    apply prod.hom_ext
    · rw [Category.assoc, ← hφ₁_fac, ← p.map_comp, Category.assoc,
        show h' ≫ fH ≫ φ₁ = h' ≫ s from rfl, hh's, prod.lift_fst]
    · rw [Category.assoc, p.map_comp, Category.assoc, ← Category.assoc (p.map fH), hfgH,
        Category.assoc, ← hφ₂_fac, ← p.map_comp, ← p.map_comp,
        show h' ≫ gH ≫ φ₂ = h' ≫ t from rfl, hh't, prod.lift_snd]
  have hg'_map : p.map (h' ≫ gH) ≫ eqToHom hT₂ = k := by
    rw [p.map_comp, Category.assoc, ← hfgH, ← Category.assoc, ← p.map_comp]
    exact hf'_map
  have _ : p.IsHomLift k (h' ≫ fH) :=
    IsHomLift.of_fac p k (h' ≫ fH) rfl hT₁ (by simp [← hf'_map])
  have _ : p.IsHomLift k (h' ≫ gH) :=
    IsHomLift.of_fac p k (h' ≫ gH) rfl hT₂ (by simp [← hg'_map])
  exact huniq h'
    ⟨Functor.IsStronglyCartesian.map_uniq p π₁ φ₁ _ α' (h' ≫ fH)
        (by rw [Category.assoc]; exact hh's),
      Functor.IsStronglyCartesian.map_uniq p π₂ φ₂ _ β' (h' ≫ gH)
        (by rw [Category.assoc]; exact hh't)⟩

namespace SmallSpanData

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {p : 𝒳 ⥤ 𝒮} [p.IsFibered] [HasFiniteLimits 𝒮]

private noncomputable def liftSpan (D : SmallSpanData p) {K : 𝒳} (α' β' : K ⟶ D.T)
    (hα' : p.IsStronglyCartesian (p.map α') α') : K ⟶ D.H :=
  Classical.choose (D.span_uniq α' β' hα')

private lemma liftSpan_s (D : SmallSpanData p) {K : 𝒳} (α' β' : K ⟶ D.T)
    (hα' : p.IsStronglyCartesian (p.map α') α') : D.liftSpan α' β' hα' ≫ D.s = α' :=
  (Classical.choose_spec (D.span_uniq α' β' hα')).1.1

private lemma liftSpan_t (D : SmallSpanData p) {K : 𝒳} (α' β' : K ⟶ D.T)
    (hα' : p.IsStronglyCartesian (p.map α') α') : D.liftSpan α' β' hα' ≫ D.t = β' :=
  (Classical.choose_spec (D.span_uniq α' β' hα')).1.2

private lemma span_ext (D : SmallSpanData p) {K : 𝒳} {h₁ h₂ : K ⟶ D.H}
    (h₁_sc : p.IsStronglyCartesian (p.map (h₁ ≫ D.s)) (h₁ ≫ D.s))
    (hs : h₁ ≫ D.s = h₂ ≫ D.s) (ht : h₁ ≫ D.t = h₂ ≫ D.t) : h₁ = h₂ := by
  have hu := (Classical.choose_spec (D.span_uniq (h₁ ≫ D.s) (h₁ ≫ D.t) h₁_sc)).2
  exact (hu h₁ ⟨rfl, rfl⟩).trans (hu h₂ ⟨hs.symm, ht.symm⟩).symm

private noncomputable def idH (D : SmallSpanData p) : D.T ⟶ D.H :=
  D.liftSpan (𝟙 D.T) (𝟙 D.T) (Functor.IsStronglyCartesian.of_isIso p _ (𝟙 D.T))

private lemma idH_s (D : SmallSpanData p) : D.idH ≫ D.s = 𝟙 D.T := D.liftSpan_s _ _ _

private lemma idH_t (D : SmallSpanData p) : D.idH ≫ D.t = 𝟙 D.T := D.liftSpan_t _ _ _

private noncomputable def compDom (D : SmallSpanData p) : 𝒮 := pullback (p.map D.t) (p.map D.s)

private noncomputable def fst (D : SmallSpanData p) : D.compDom ⟶ p.obj D.H :=
  pullback.fst (p.map D.t) (p.map D.s)

private noncomputable def snd (D : SmallSpanData p) : D.compDom ⟶ p.obj D.H :=
  pullback.snd (p.map D.t) (p.map D.s)

private lemma isPullback (D : SmallSpanData p) : IsPullback D.fst D.snd (p.map D.t) (p.map D.s) :=
  IsPullback.of_hasPullback (p.map D.t) (p.map D.s)

private noncomputable def P₁ (D : SmallSpanData p) : 𝒳 := D.c.obj D.fst

private noncomputable def P₂ (D : SmallSpanData p) : 𝒳 := D.c.obj D.snd

private noncomputable def π₁ (D : SmallSpanData p) : D.P₁ ⟶ D.H := D.c.lift D.fst

private noncomputable def π₂ (D : SmallSpanData p) : D.P₂ ⟶ D.H := D.c.lift D.snd

private lemma hP₁ (D : SmallSpanData p) : p.obj D.P₁ = D.compDom := D.c.proj D.fst

private lemma hP₂ (D : SmallSpanData p) : p.obj D.P₂ = D.compDom := D.c.proj D.snd

private lemma π₁_sc (D : SmallSpanData p) : p.IsStronglyCartesian D.fst D.π₁ :=
  D.c.instIsStronglyCartesian D.fst

private lemma π₂_sc (D : SmallSpanData p) : p.IsStronglyCartesian D.snd D.π₂ :=
  D.c.instIsStronglyCartesian D.snd

private lemma π₁_lift (D : SmallSpanData p) : p.IsHomLift D.fst D.π₁ := D.c.instIsHomLift D.fst

private lemma π₂_lift (D : SmallSpanData p) : p.IsHomLift D.snd D.π₂ := D.c.instIsHomLift D.snd

private lemma π₁_fac (D : SmallSpanData p) : p.map D.π₁ = eqToHom D.hP₁ ≫ D.fst := by
  simpa using fac_of_lift p D.π₁_lift

private lemma π₂_fac (D : SmallSpanData p) : p.map D.π₂ = eqToHom D.hP₂ ≫ D.snd := by
  simpa using fac_of_lift p D.π₂_lift

private noncomputable def θ (D : SmallSpanData p) : D.P₁ ⟶ D.P₂ :=
  have _ := D.π₂_sc
  have _ := D.hs
  have _ : p.IsStronglyCartesian (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s) :=
    Functor.IsStronglyCartesian.comp p
  have hf' : p.map (D.π₁ ≫ D.t) = eqToHom D.hP₁ ≫ (D.snd ≫ p.map D.s) := by
    rw [p.map_comp, D.π₁_fac, Category.assoc, D.isPullback.w]
  have _ := lift_map p (D.π₁ ≫ D.t)
  Functor.IsStronglyCartesian.map p (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s)
    (g := eqToHom D.hP₁) hf' (D.π₁ ≫ D.t)

private lemma θ_isHomLift (D : SmallSpanData p) : p.IsHomLift (eqToHom D.hP₁) D.θ := by
  have _ := D.π₂_sc; have _ := D.hs
  have _ : p.IsStronglyCartesian (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s) :=
    Functor.IsStronglyCartesian.comp p
  have _ := lift_map p (D.π₁ ≫ D.t); dsimp only [θ]
  exact Functor.IsStronglyCartesian.map_isHomLift p (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s)
    (g := eqToHom D.hP₁) _ (D.π₁ ≫ D.t)

private lemma θ_map (D : SmallSpanData p) : p.map D.θ = eqToHom D.hP₁ ≫ eqToHom D.hP₂.symm := by
  simpa using fac_of_lift p D.θ_isHomLift

private lemma θ_π₂_s (D : SmallSpanData p) : D.θ ≫ D.π₂ ≫ D.s = D.π₁ ≫ D.t := by
  have _ := D.π₂_sc; have _ := D.hs
  have _ : p.IsStronglyCartesian (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s) :=
    Functor.IsStronglyCartesian.comp p
  have _ := lift_map p (D.π₁ ≫ D.t); dsimp only [θ]
  exact Functor.IsStronglyCartesian.fac p (D.snd ≫ p.map D.s) (D.π₂ ≫ D.s)
    (g := eqToHom D.hP₁) _ (D.π₁ ≫ D.t)

private lemma π₁_s_sc (D : SmallSpanData p) :
    p.IsStronglyCartesian (p.map (D.π₁ ≫ D.s)) (D.π₁ ≫ D.s) := by
  have _ := D.π₁_sc; have _ := D.hs
  exact isStronglyCartesian_map_of' (D.π₁ ≫ D.s)
    (Functor.IsStronglyCartesian.comp p (f := D.fst) (g := p.map D.s) (φ := D.π₁) (ψ := D.s))

private noncomputable def compH (D : SmallSpanData p) : D.P₁ ⟶ D.H :=
  D.liftSpan (D.π₁ ≫ D.s) (D.θ ≫ D.π₂ ≫ D.t) D.π₁_s_sc

private lemma compH_s (D : SmallSpanData p) : D.compH ≫ D.s = D.π₁ ≫ D.s := D.liftSpan_s _ _ _

private lemma compH_t (D : SmallSpanData p) : D.compH ≫ D.t = D.θ ≫ D.π₂ ≫ D.t := D.liftSpan_t _ _ _

private noncomputable def compMor (D : SmallSpanData p) : D.compDom ⟶ p.obj D.H :=
  eqToHom D.hP₁.symm ≫ p.map D.compH

private lemma compMor_src (D : SmallSpanData p) :
    D.compMor ≫ p.map D.s = D.fst ≫ p.map D.s := by
  dsimp only [compMor]
  rw [Category.assoc, ← p.map_comp, D.compH_s, p.map_comp, D.π₁_fac, ← Category.assoc,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma compMor_tgt (D : SmallSpanData p) :
    D.compMor ≫ p.map D.t = D.snd ≫ p.map D.t := by
  dsimp only [compMor]
  rw [Category.assoc, ← p.map_comp, D.compH_t, p.map_comp, p.map_comp, D.θ_map, D.π₂_fac]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private noncomputable def compLift (D : SmallSpanData p) {K : 𝒳} (f g : K ⟶ D.H)
    (hfg : f ≫ D.t = g ≫ D.s) : K ⟶ D.H :=
  let hpm : p.map f ≫ p.map D.t = p.map g ≫ p.map D.s := by rw [← p.map_comp, hfg, p.map_comp]
  let u := D.isPullback.lift (p.map f) (p.map g) hpm
  let _ := D.π₁_sc
  let _ := lift_map p f
  Functor.IsStronglyCartesian.map p D.fst D.π₁ (g := u) (D.isPullback.lift_fst _ _ hpm).symm f ≫
    D.compH

private lemma compLift_s (D : SmallSpanData p) {K : 𝒳} (f g : K ⟶ D.H)
    (hfg : f ≫ D.t = g ≫ D.s) : D.compLift f g hfg ≫ D.s = f ≫ D.s := by
  dsimp only [compLift]
  have _ := D.π₁_sc
  have _ := lift_map p f
  rw [Category.assoc, D.compH_s, ← Category.assoc,
    Functor.IsStronglyCartesian.fac p D.fst D.π₁ (g := _) _ f]

private lemma compLift_t (D : SmallSpanData p) {K : 𝒳} (f g : K ⟶ D.H)
    (hfg : f ≫ D.t = g ≫ D.s) : D.compLift f g hfg ≫ D.t = g ≫ D.t := by
  dsimp only [compLift]
  let hpm : p.map f ≫ p.map D.t = p.map g ≫ p.map D.s := by rw [← p.map_comp, hfg, p.map_comp]
  let u := D.isPullback.lift (p.map f) (p.map g) hpm
  let _ := D.π₁_sc
  let _ := lift_map p f
  let u₁ := Functor.IsStronglyCartesian.map p D.fst D.π₁
    (g := u) (D.isPullback.lift_fst _ _ hpm).symm f
  have hu₁_fac : u₁ ≫ D.π₁ = f :=
    Functor.IsStronglyCartesian.fac p D.fst D.π₁ (g := u) (D.isPullback.lift_fst _ _ hpm).symm f
  have hu₁_map : p.map u₁ = u ≫ eqToHom D.hP₁.symm := by
    simpa using fac_of_lift p (Functor.IsStronglyCartesian.map_isHomLift p D.fst D.π₁
      (g := u) (D.isPullback.lift_fst _ _ hpm).symm f)
  have hmap_eq : p.map (u₁ ≫ D.θ ≫ D.π₂) = p.map g := by
    rw [p.map_comp, p.map_comp, hu₁_map, D.θ_map, D.π₂_fac]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact D.isPullback.lift_snd _ _ hpm
  have _ : p.IsHomLift (p.map g) (u₁ ≫ D.θ ≫ D.π₂) :=
    IsHomLift.of_fac p (p.map g) _ rfl rfl (by simpa using hmap_eq.symm)
  have _ := lift_map p g
  have _ := D.hs
  have hu₁θπ₂ : u₁ ≫ D.θ ≫ D.π₂ = g :=
    Functor.IsStronglyCartesian.ext p (p.map D.s) D.s (p.map g) (by
      rw [Category.assoc, Category.assoc, D.θ_π₂_s, ← Category.assoc, hu₁_fac, hfg])
  rw [Category.assoc, D.compH_t, ← Category.assoc D.θ, ← Category.assoc u₁, hu₁θπ₂]

private lemma compLift_map (D : SmallSpanData p) {K : 𝒳} (f g : K ⟶ D.H)
    (hfg : f ≫ D.t = g ≫ D.s) :
    p.map (D.compLift f g hfg) =
      D.isPullback.lift (p.map f) (p.map g) (by rw [← p.map_comp, hfg, p.map_comp]) ≫
        D.compMor := by
  dsimp only [compLift, compMor]
  have _ := D.π₁_sc
  have _ := lift_map p f
  let u := D.isPullback.lift (p.map f) (p.map g) (by rw [← p.map_comp, hfg, p.map_comp])
  have hu₁_map : p.map (Functor.IsStronglyCartesian.map p D.fst D.π₁
      (g := u) (D.isPullback.lift_fst _ _ _).symm f) = u ≫ eqToHom D.hP₁.symm := by
    simpa using fac_of_lift p (Functor.IsStronglyCartesian.map_isHomLift p D.fst D.π₁
      (g := u) (D.isPullback.lift_fst _ _ _).symm f)
  rw [p.map_comp, hu₁_map, Category.assoc]

private lemma isPullback_lift_comp_left (D : SmallSpanData p) {W W' : 𝒮} (k : W' ⟶ W)
    (f g : W ⟶ p.obj D.H) (hfg : f ≫ p.map D.t = g ≫ p.map D.s) :
    D.isPullback.lift (k ≫ f) (k ≫ g) (by rw [Category.assoc, hfg, Category.assoc]) =
      k ≫ D.isPullback.lift f g hfg := by
  apply D.isPullback.hom_ext <;> simp [D.isPullback.lift_fst, D.isPullback.lift_snd]

@[implicit_reducible]
private noncomputable def toInternalCategory (D : SmallSpanData p) : InternalCategory 𝒮 where
  obj := p.obj D.T
  mor := p.obj D.H
  compDom := D.compDom
  src := p.map D.s
  tgt := p.map D.t
  idMor := p.map D.idH
  fst := D.fst
  snd := D.snd
  isPullback := D.isPullback
  compMor := D.compMor
  id_src := by rw [← p.map_comp, D.idH_s, p.map_id]
  id_tgt := by rw [← p.map_comp, D.idH_t, p.map_id]
  comp_src := D.compMor_src
  comp_tgt := D.compMor_tgt
  id_comp_mor := by
    let m := D.compLift (D.s ≫ D.idH) (𝟙 D.H) (by simp [D.idH_t])
    have hm_s : m ≫ D.s = 𝟙 D.H ≫ D.s := by
      dsimp only [m]; rw [D.compLift_s, Category.assoc, D.idH_s, Category.comp_id, Category.id_comp]
    have hm_id : m = 𝟙 D.H := D.span_ext (by rw [hm_s, Category.id_comp]; exact D.hs) hm_s
      (by dsimp only [m]; rw [D.compLift_t])
    have hmap := (D.compLift_map (D.s ≫ D.idH) (𝟙 D.H) _).symm.trans
      ((congrArg p.map hm_id).trans (p.map_id D.H))
    refine Eq.trans ?_ hmap
    congr 1
    exact D.isPullback.hom_ext (by simp [D.isPullback.lift_fst, p.map_comp, p.map_id])
      (by simp [D.isPullback.lift_snd, p.map_id])
  comp_id_mor := by
    let m := D.compLift (𝟙 D.H) (D.t ≫ D.idH) (by simp [D.idH_s])
    have hm_s : m ≫ D.s = 𝟙 D.H ≫ D.s := by dsimp only [m]; rw [D.compLift_s]
    have hm_id : m = 𝟙 D.H := D.span_ext (by rw [hm_s, Category.id_comp]; exact D.hs) hm_s
      (by dsimp only [m]; rw [D.compLift_t, Category.assoc, D.idH_t, Category.comp_id,
        Category.id_comp])
    have hmap := (D.compLift_map (𝟙 D.H) (D.t ≫ D.idH) _).symm.trans
      ((congrArg p.map hm_id).trans (p.map_id D.H))
    refine Eq.trans ?_ hmap
    congr 1
    exact D.isPullback.hom_ext (by simp [D.isPullback.lift_fst, p.map_id])
      (by simp [D.isPullback.lift_snd, p.map_comp, p.map_id])
  assoc_mor := by
    intro W f g h hfg hgh
    let K := D.c.obj f
    have hK : p.obj K = W := D.c.proj f
    let fL := D.c.lift f
    have _ := D.c.instIsStronglyCartesian f
    have hfL_map : p.map fL = eqToHom hK ≫ f := by
      simpa using fac_of_lift p (D.c.instIsHomLift f)
    have _ := D.hs
    have _ : p.IsHomLift ((eqToHom hK ≫ g) ≫ p.map D.s) (fL ≫ D.t) :=
      IsHomLift.of_fac p _ _ rfl rfl (by
        simp only [p.map_comp, hfL_map, Category.assoc, hfg, eqToHom_refl,
          Category.comp_id, Category.id_comp])
    let gL := Functor.IsStronglyCartesian.map p (p.map D.s) D.s
      (g := eqToHom hK ≫ g) rfl (fL ≫ D.t)
    have hgL_s : gL ≫ D.s = fL ≫ D.t :=
      Functor.IsStronglyCartesian.fac p (p.map D.s) D.s (g := eqToHom hK ≫ g) rfl (fL ≫ D.t)
    have hgL_map : p.map gL = eqToHom hK ≫ g := by
      dsimp only [gL]
      simpa using fac_of_lift p
        (Functor.IsStronglyCartesian.map_isHomLift p (p.map D.s) D.s
          (g := eqToHom hK ≫ g) rfl (fL ≫ D.t))
    have _ : p.IsHomLift ((eqToHom hK ≫ h) ≫ p.map D.s) (gL ≫ D.t) :=
      IsHomLift.of_fac p _ _ rfl rfl (by
        simp only [p.map_comp, hgL_map, Category.assoc, hgh, eqToHom_refl,
          Category.comp_id, Category.id_comp])
    let hL := Functor.IsStronglyCartesian.map p (p.map D.s) D.s
      (g := eqToHom hK ≫ h) rfl (gL ≫ D.t)
    have hhL_s : hL ≫ D.s = gL ≫ D.t :=
      Functor.IsStronglyCartesian.fac p (p.map D.s) D.s (g := eqToHom hK ≫ h) rfl (gL ≫ D.t)
    have hhL_map : p.map hL = eqToHom hK ≫ h := by
      dsimp only [hL]
      simpa using fac_of_lift p
        (Functor.IsStronglyCartesian.map_isHomLift p (p.map D.s) D.s
          (g := eqToHom hK ≫ h) rfl (gL ≫ D.t))
    let fgL := D.compLift fL gL hgL_s.symm
    let ghL := D.compLift gL hL hhL_s.symm
    let lhs := D.compLift fgL hL (by dsimp only [fgL]; rw [D.compLift_t, hhL_s])
    let rhs := D.compLift fL ghL (by dsimp only [ghL]; rw [D.compLift_s, hgL_s])
    have hlhs_s : lhs ≫ D.s = fL ≫ D.s := by
      dsimp only [lhs, fgL]; rw [D.compLift_s, D.compLift_s]
    have hlr : lhs = rhs := by
      apply D.span_ext
      · rw [hlhs_s]
        have hcomp : p.IsStronglyCartesian (f ≫ p.map D.s) (fL ≫ D.s) :=
          Functor.IsStronglyCartesian.comp p
        exact isStronglyCartesian_map_of' (fL ≫ D.s) hcomp
      · dsimp only [rhs]; rw [hlhs_s, D.compLift_s]
      · dsimp only [lhs, rhs, ghL]; rw [D.compLift_t, D.compLift_t, D.compLift_t]
    have hfg_map : p.map fgL = eqToHom hK ≫ D.isPullback.lift f g hfg ≫ D.compMor := by
      dsimp only [fgL]; rw [D.compLift_map, ← Category.assoc]
      congr 1
      apply D.isPullback.hom_ext <;>
        simp [D.isPullback.lift_fst, D.isPullback.lift_snd, hfL_map, hgL_map]
    have hgh_map : p.map ghL = eqToHom hK ≫ D.isPullback.lift g h hgh ≫ D.compMor := by
      dsimp only [ghL]; rw [D.compLift_map, ← Category.assoc]
      congr 1
      apply D.isPullback.hom_ext <;>
        simp [D.isPullback.lift_fst, D.isPullback.lift_snd, hgL_map, hhL_map]
    have hL_eq := (D.compLift_map fgL hL _).symm.trans
      ((congrArg p.map hlr).trans (D.compLift_map fL ghL _))
    have h1 : D.isPullback.lift (p.map fgL) (p.map hL)
        (by rw [← p.map_comp]; dsimp only [fgL]; rw [D.compLift_t, ← hhL_s, p.map_comp]) =
        eqToHom hK ≫ D.isPullback.lift (D.isPullback.lift f g hfg ≫ D.compMor) h
          (by rw [Category.assoc, D.compMor_tgt, D.isPullback.lift_snd_assoc, hgh]) := by
      apply D.isPullback.hom_ext <;>
        simp [D.isPullback.lift_fst, D.isPullback.lift_snd, hfg_map, hhL_map, Category.assoc]
    have h2 : D.isPullback.lift (p.map fL) (p.map ghL)
        (by
          rw [← p.map_comp, ← p.map_comp]
          congr 1; dsimp only [ghL]; rw [D.compLift_s, hgL_s]) =
        eqToHom hK ≫ D.isPullback.lift f (D.isPullback.lift g h hgh ≫ D.compMor)
          (by rw [Category.assoc, D.compMor_src, D.isPullback.lift_fst_assoc, hfg]) := by
      apply D.isPullback.hom_ext <;>
        simp [D.isPullback.lift_fst, D.isPullback.lift_snd, hfL_map, hgh_map, Category.assoc]
    have hL_eq' :=
      ((congrArg (· ≫ D.compMor) h1).symm.trans hL_eq).trans (congrArg (· ≫ D.compMor) h2)
    have hL_eq'' :
        eqToHom hK ≫ D.isPullback.lift (D.isPullback.lift f g hfg ≫ D.compMor) h _ ≫ D.compMor =
        eqToHom hK ≫ D.isPullback.lift f (D.isPullback.lift g h hgh ≫ D.compMor) _ ≫ D.compMor :=
      (Category.assoc _ _ _).symm.trans (hL_eq'.trans (Category.assoc _ _ _))
    exact (cancel_epi (eqToHom hK)).mp hL_eq''

private noncomputable def genObj (D : SmallSpanData p) (X : 𝒳) : X ⟶ D.T :=
  Classical.choose (D.gen X)

private lemma genObj_sc (D : SmallSpanData p) (X : 𝒳) :
    p.IsStronglyCartesian (p.map (D.genObj X)) (D.genObj X) :=
  Classical.choose_spec (D.gen X)

private noncomputable def toExtMap (D : SmallSpanData p) {X Y : 𝒳} (φ : X ⟶ Y) : X ⟶ D.H :=
  D.liftSpan (D.genObj X) (φ ≫ D.genObj Y) (D.genObj_sc X)

private lemma toExtMap_s (D : SmallSpanData p) {X Y : 𝒳} (φ : X ⟶ Y) :
    D.toExtMap φ ≫ D.s = D.genObj X := D.liftSpan_s _ _ _

private lemma toExtMap_t (D : SmallSpanData p) {X Y : 𝒳} (φ : X ⟶ Y) :
    D.toExtMap φ ≫ D.t = φ ≫ D.genObj Y := D.liftSpan_t _ _ _

@[implicit_reducible]
private noncomputable def toExternalization (D : SmallSpanData p) :
    𝒳 ⥤ InternalCategory.Externalization D.toInternalCategory where
  obj X := ⟨p.obj X, ⟨p.map (D.genObj X)⟩⟩
  map {X Y} φ :=
    { base := p.map φ
      fiber :=
        ⟨p.map (D.toExtMap φ),
          by change p.map (D.toExtMap φ) ≫ p.map D.s = p.map (D.genObj X)
             rw [← p.map_comp, D.toExtMap_s],
          by change p.map (D.toExtMap φ) ≫ p.map D.t = p.map φ ≫ p.map (D.genObj Y)
             rw [← p.map_comp, D.toExtMap_t, p.map_comp]⟩ }
  map_id X := by
    refine IndexedBundle.hom_ext (p.map_id X) (InternalCategory.InternalFiber.hom_ext ?_)
    rw [InternalCategory.InternalFiber.comp_eqToHom_val,
      InternalCategory.Externalization.id_fiber_val]
    have hm : D.toExtMap (𝟙 X) = D.genObj X ≫ D.idH := by
      apply D.span_ext
      · rw [D.toExtMap_s]; exact D.genObj_sc X
      · rw [D.toExtMap_s, Category.assoc, D.idH_s, Category.comp_id]
      · rw [D.toExtMap_t, Category.id_comp, Category.assoc, D.idH_t, Category.comp_id]
    change p.map (D.toExtMap (𝟙 X)) = p.map (D.genObj X) ≫ p.map D.idH
    rw [hm, p.map_comp]
  map_comp {X Y Z} φ ψ := by
    refine IndexedBundle.hom_ext (p.map_comp φ ψ)
      (InternalCategory.InternalFiber.hom_ext ?_)
    rw [InternalCategory.InternalFiber.comp_eqToHom_val,
      InternalCategory.Externalization.comp_fiber_val,
      InternalCategory.compGeneralized_def]
    have hfg : D.toExtMap φ ≫ D.t = (φ ≫ D.toExtMap ψ) ≫ D.s := by
      rw [D.toExtMap_t, Category.assoc, D.toExtMap_s]
    have hm : D.toExtMap (φ ≫ ψ) = D.compLift (D.toExtMap φ) (φ ≫ D.toExtMap ψ) hfg := by
      apply D.span_ext
      · rw [D.toExtMap_s]; exact D.genObj_sc X
      · rw [D.toExtMap_s, D.compLift_s, D.toExtMap_s]
      · rw [D.toExtMap_t, D.compLift_t]
        calc (φ ≫ ψ) ≫ D.genObj Z = φ ≫ ψ ≫ D.genObj Z := Category.assoc _ _ _
          _ = φ ≫ D.toExtMap ψ ≫ D.t := by rw [D.toExtMap_t]
          _ = (φ ≫ D.toExtMap ψ) ≫ D.t := (Category.assoc _ _ _).symm
    have hmap := congrArg p.map hm
    rw [D.compLift_map] at hmap
    refine hmap.trans ?_
    congr 1
    exact D.isPullback.hom_ext (by simp [D.isPullback.lift_fst])
      (by simp [D.isPullback.lift_snd, p.map_comp])

private lemma fromExtFib_arg_lift (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    p.IsHomLift ((eqToHom (D.c.proj A.fiber.toHom) ≫ f.fiber.val) ≫ p.map D.s)
      (D.c.lift A.fiber.toHom) := by
  have hsrc : f.fiber.val ≫ p.map D.s = A.fiber.toHom := f.fiber.src_eq
  refine IsHomLift.of_fac p _ _ rfl rfl (by
    have h1 := fac_of_lift p (D.c.instIsHomLift A.fiber.toHom)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc, hsrc] at h1 ⊢
    exact h1.symm)

private noncomputable def fromExtFib (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    D.c.obj A.fiber.toHom ⟶ D.H := by
  have _ := D.hs; have _ := D.fromExtFib_arg_lift f
  exact Functor.IsStronglyCartesian.map p (p.map D.s) D.s
    (g := eqToHom (D.c.proj A.fiber.toHom) ≫ f.fiber.val) rfl (D.c.lift A.fiber.toHom)

private lemma fromExtFib_s (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    D.fromExtFib f ≫ D.s = D.c.lift A.fiber.toHom := by
  have _ := D.hs; have _ := D.fromExtFib_arg_lift f
  exact Functor.IsStronglyCartesian.fac p (p.map D.s) D.s
    (g := eqToHom (D.c.proj A.fiber.toHom) ≫ f.fiber.val) rfl (D.c.lift A.fiber.toHom)

private lemma fromExtFib_map (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    p.map (D.fromExtFib f) = eqToHom (D.c.proj A.fiber.toHom) ≫ f.fiber.val := by
  have _ := D.hs; have _ := D.fromExtFib_arg_lift f
  dsimp only [fromExtFib]
  simpa using fac_of_lift p (Functor.IsStronglyCartesian.map_isHomLift p (p.map D.s) D.s
    (g := eqToHom (D.c.proj A.fiber.toHom) ≫ f.fiber.val) rfl (D.c.lift A.fiber.toHom))

private lemma fromExtMap_arg_lift (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    p.IsHomLift (f.base ≫ B.fiber.toHom) (D.fromExtFib f ≫ D.t) := by
  have htgt : f.fiber.val ≫ p.map D.t = f.base ≫ B.fiber.toHom :=
    InternalCategory.Externalization.fiber_tgt_eq f
  refine IsHomLift.of_fac p _ _ (D.c.proj A.fiber.toHom) rfl (by
    have h1 : p.map (D.fromExtFib f ≫ D.t) =
        eqToHom (D.c.proj A.fiber.toHom) ≫ f.base ≫ B.fiber.toHom :=
      (p.map_comp _ _).trans ((congrArg (· ≫ p.map D.t) (D.fromExtFib_map f)).trans
        ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) htgt)))
    rw [eqToHom_refl, Category.comp_id, h1, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp])

private noncomputable def fromExtMap (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    D.c.obj A.fiber.toHom ⟶ D.c.obj B.fiber.toHom := by
  have _ := D.c.instIsStronglyCartesian B.fiber.toHom; have _ := D.fromExtMap_arg_lift f
  exact Functor.IsStronglyCartesian.map p B.fiber.toHom (D.c.lift B.fiber.toHom)
    (g := f.base) rfl (D.fromExtFib f ≫ D.t)

private lemma fromExtMap_lift (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    D.fromExtMap f ≫ D.c.lift B.fiber.toHom = D.fromExtFib f ≫ D.t := by
  have _ := D.c.instIsStronglyCartesian B.fiber.toHom; have _ := D.fromExtMap_arg_lift f
  exact Functor.IsStronglyCartesian.fac p B.fiber.toHom (D.c.lift B.fiber.toHom)
    (g := f.base) rfl (D.fromExtFib f ≫ D.t)

private lemma fromExtMap_isHomLift (D : SmallSpanData p)
    {A B : InternalCategory.Externalization D.toInternalCategory} (f : A ⟶ B) :
    p.IsHomLift f.base (D.fromExtMap f) := by
  have _ := D.c.instIsStronglyCartesian B.fiber.toHom; have _ := D.fromExtMap_arg_lift f
  exact Functor.IsStronglyCartesian.map_isHomLift p B.fiber.toHom (D.c.lift B.fiber.toHom)
    (g := f.base) rfl (D.fromExtFib f ≫ D.t)

@[implicit_reducible]
private noncomputable def fromExternalization (D : SmallSpanData p) :
    InternalCategory.Externalization D.toInternalCategory ⥤ 𝒳 where
  obj A := D.c.obj A.fiber.toHom
  map f := D.fromExtMap f
  map_id A := by
    have _ := D.c.instIsStronglyCartesian A.fiber.toHom
    have _ := D.fromExtMap_isHomLift (𝟙 A)
    have _ : p.IsHomLift (𝟙 A.base) (𝟙 (D.c.obj A.fiber.toHom)) :=
      IsHomLift.id (D.c.proj A.fiber.toHom)
    have hfib_id : D.fromExtFib (𝟙 A) = D.c.lift A.fiber.toHom ≫ D.idH := by
      have _ := D.hs
      have _ : p.IsHomLift (p.map (D.c.lift A.fiber.toHom ≫ D.idH)) (D.fromExtFib (𝟙 A)) := by
        apply IsHomLift.of_fac p _ _ rfl rfl
        have h1 := fac_of_lift p (D.c.instIsHomLift A.fiber.toHom)
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp, D.fromExtFib_map,
          InternalCategory.Externalization.id_fiber_val, p.map_comp, h1, Category.assoc]
        rfl
      have _ := lift_map p (D.c.lift A.fiber.toHom ≫ D.idH)
      apply Functor.IsStronglyCartesian.ext p (p.map D.s) D.s
        (p.map (D.c.lift A.fiber.toHom ≫ D.idH))
      rw [D.fromExtFib_s, Category.assoc, D.idH_s, Category.comp_id]
    apply Functor.IsStronglyCartesian.ext p A.fiber.toHom (D.c.lift A.fiber.toHom) (𝟙 A.base)
    rw [D.fromExtMap_lift, hfib_id, Category.assoc, D.idH_t, Category.comp_id, Category.id_comp]
  map_comp {A B C} f g := by
    have _ := D.c.instIsStronglyCartesian C.fiber.toHom
    have _ := D.fromExtMap_isHomLift (f ≫ g)
    have _ : p.IsHomLift (f.base ≫ g.base) (D.fromExtMap f ≫ D.fromExtMap g) := by
      have _ := D.fromExtMap_isHomLift f
      have _ := D.fromExtMap_isHomLift g
      exact IsHomLift.comp p f.base g.base _ _
    have hcomp_s : D.fromExtFib f ≫ D.t = (D.fromExtMap f ≫ D.fromExtFib g) ≫ D.s := by
      rw [Category.assoc, D.fromExtFib_s, D.fromExtMap_lift]
    let m := D.compLift (D.fromExtFib f) (D.fromExtMap f ≫ D.fromExtFib g) hcomp_s
    have hm_fib : D.fromExtFib (f ≫ g) = m := by
      have _ := D.hs
      have hfm : p.map (D.fromExtMap f) =
          eqToHom (D.c.proj A.fiber.toHom) ≫ f.base ≫ eqToHom (D.c.proj B.fiber.toHom).symm := by
        simpa using fac_of_lift p (D.fromExtMap_isHomLift f)
      have hm_map : p.map m = eqToHom (D.c.proj A.fiber.toHom) ≫ (f ≫ g).fiber.val := by
        rw [InternalCategory.Externalization.comp_fiber_val, InternalCategory.compGeneralized_def,
          ← Category.assoc, ← D.isPullback_lift_comp_left]
        dsimp only [m]; rw [D.compLift_map]; congr 1
        apply D.isPullback.hom_ext <;>
          simp [D.isPullback.lift_fst, D.isPullback.lift_snd, D.fromExtFib_map, hfm,
            p.map_comp, Category.assoc]
      have _ : p.IsHomLift (p.map m) (D.fromExtFib (f ≫ g)) := by
        apply IsHomLift.of_fac p _ _ rfl rfl
        rw [hm_map, D.fromExtFib_map]; simp
      have _ := lift_map p m
      apply Functor.IsStronglyCartesian.ext p (p.map D.s) D.s (p.map m)
      dsimp only [m]; rw [D.fromExtFib_s, D.compLift_s, D.fromExtFib_s]
    apply Functor.IsStronglyCartesian.ext p C.fiber.toHom (D.c.lift C.fiber.toHom) (f.base ≫ g.base)
    rw [D.fromExtMap_lift, hm_fib]
    dsimp only [m]
    rw [D.compLift_t]
    simp_rw [Category.assoc, D.fromExtMap_lift]

private lemma fromExternalization_w (D : SmallSpanData p) :
    D.fromExternalization ⋙ p = InternalCategory.Externalization.extProj D.toInternalCategory := by
  refine Functor.ext (fun A ↦ D.c.proj A.fiber.toHom) (fun {A B} f ↦ ?_)
  change p.map (D.fromExtMap f) =
    eqToHom (D.c.proj A.fiber.toHom) ≫ f.base ≫ eqToHom (D.c.proj B.fiber.toHom).symm
  exact fac_of_lift p (D.fromExtMap_isHomLift f)

private lemma unitIsoInv_arg_lift (D : SmallSpanData p) (X : 𝒳) :
    p.IsHomLift (p.map (D.genObj X))
      (D.c.lift (p.map (D.genObj X)) :
        D.fromExternalization.obj (D.toExternalization.obj X) ⟶ D.T) :=
  D.c.instIsHomLift (p.map (D.genObj X))

private noncomputable def unitIsoHom (D : SmallSpanData p) (X : 𝒳) :
    X ⟶ D.fromExternalization.obj (D.toExternalization.obj X) := by
  have _ := D.c.instIsStronglyCartesian (p.map (D.genObj X)); have _ := lift_map p (D.genObj X)
  exact Functor.IsStronglyCartesian.map p (p.map (D.genObj X)) (D.c.lift (p.map (D.genObj X)))
    (g := 𝟙 (p.obj X)) (Category.id_comp _).symm (D.genObj X)

private noncomputable def unitIsoInv (D : SmallSpanData p) (X : 𝒳) :
    D.fromExternalization.obj (D.toExternalization.obj X) ⟶ X := by
  have _ := D.genObj_sc X; have _ := D.unitIsoInv_arg_lift X
  exact Functor.IsStronglyCartesian.map p (p.map (D.genObj X)) (D.genObj X)
    (g := 𝟙 (p.obj X)) (Category.id_comp _).symm (D.c.lift (p.map (D.genObj X)))

private lemma unitIsoHom_lift (D : SmallSpanData p) (X : 𝒳) :
    p.IsHomLift (𝟙 (p.obj X)) (D.unitIsoHom X) := by
  have _ := D.c.instIsStronglyCartesian (p.map (D.genObj X)); have _ := lift_map p (D.genObj X)
  exact Functor.IsStronglyCartesian.map_isHomLift p (p.map (D.genObj X))
    (D.c.lift (p.map (D.genObj X))) (Category.id_comp _).symm (D.genObj X)

private lemma unitIsoInv_lift (D : SmallSpanData p) (X : 𝒳) :
    p.IsHomLift (𝟙 (p.obj X)) (D.unitIsoInv X) := by
  have _ := D.genObj_sc X; have _ := D.unitIsoInv_arg_lift X
  exact Functor.IsStronglyCartesian.map_isHomLift p (p.map (D.genObj X)) (D.genObj X)
    (Category.id_comp _).symm (D.c.lift (p.map (D.genObj X)))

private lemma unitIsoHom_fac (D : SmallSpanData p) (X : 𝒳) :
    D.unitIsoHom X ≫ D.c.lift (p.map (D.genObj X)) = D.genObj X := by
  have _ := D.c.instIsStronglyCartesian (p.map (D.genObj X)); have _ := lift_map p (D.genObj X)
  exact Functor.IsStronglyCartesian.fac p (p.map (D.genObj X)) (D.c.lift (p.map (D.genObj X)))
    (Category.id_comp _).symm (D.genObj X)

private lemma unitIsoInv_fac (D : SmallSpanData p) (X : 𝒳) :
    D.unitIsoInv X ≫ D.genObj X = D.c.lift (p.map (D.genObj X)) := by
  have _ := D.genObj_sc X; have _ := D.unitIsoInv_arg_lift X
  exact Functor.IsStronglyCartesian.fac p (p.map (D.genObj X)) (D.genObj X)
    (Category.id_comp _).symm (D.c.lift (p.map (D.genObj X)))

private noncomputable def unitNatIso (D : SmallSpanData p) :
    𝟭 𝒳 ≅ D.toExternalization ⋙ D.fromExternalization :=
  NatIso.ofComponents
    (fun X ↦
      { hom := D.unitIsoHom X
        inv := D.unitIsoInv X
        hom_inv_id := by
          have _ := D.genObj_sc X
          have _ : p.IsHomLift (𝟙 (p.obj X)) (D.unitIsoHom X ≫ D.unitIsoInv X) := by
            have _ := D.unitIsoHom_lift X
            have _ := D.unitIsoInv_lift X
            simpa using IsHomLift.comp p (𝟙 (p.obj X)) (𝟙 (p.obj X)) _ _
          have _ : p.IsHomLift (𝟙 (p.obj X)) (𝟙 ((𝟭 𝒳).obj X)) := IsHomLift.id rfl
          apply Functor.IsStronglyCartesian.ext p (p.map (D.genObj X)) (D.genObj X) (𝟙 (p.obj X))
          dsimp only [Functor.id_obj]
          rw [Category.assoc, D.unitIsoInv_fac, D.unitIsoHom_fac, Category.id_comp]
        inv_hom_id := by
          have _ := D.c.instIsStronglyCartesian (p.map (D.genObj X))
          have hGX : p.obj (D.fromExternalization.obj (D.toExternalization.obj X)) = p.obj X :=
            D.c.proj (p.map (D.genObj X))
          have _ : p.IsHomLift (𝟙 (p.obj X)) (D.unitIsoInv X ≫ D.unitIsoHom X) := by
            have _ := D.unitIsoInv_lift X
            have _ := D.unitIsoHom_lift X
            simpa using IsHomLift.comp p (𝟙 (p.obj X)) (𝟙 (p.obj X)) _ _
          have _ : p.IsHomLift (𝟙 (p.obj X))
              (𝟙 ((D.toExternalization ⋙ D.fromExternalization).obj X)) := IsHomLift.id hGX
          apply Functor.IsStronglyCartesian.ext p (p.map (D.genObj X))
            (D.c.lift (p.map (D.genObj X))) (𝟙 (p.obj X))
          dsimp only [Functor.comp_obj]
          exact (Category.assoc _ _ _).trans
            ((congrArg (D.unitIsoInv X ≫ ·) (D.unitIsoHom_fac X)).trans
              ((D.unitIsoInv_fac X).trans (Category.id_comp _).symm)) })
    (fun {X Y} φ ↦ by
      have _ := D.c.instIsStronglyCartesian (p.map (D.genObj Y))
      have _ : p.IsHomLift (p.map φ) ((𝟭 𝒳).map φ ≫ D.unitIsoHom Y) := by
        have _ := lift_map p φ
        have _ := D.unitIsoHom_lift Y
        simpa using IsHomLift.comp p (p.map φ) (𝟙 (p.obj Y)) _ _
      have _ : p.IsHomLift (p.map φ)
          (D.unitIsoHom X ≫ (D.toExternalization ⋙ D.fromExternalization).map φ) := by
        have _ := D.unitIsoHom_lift X
        have _ : p.IsHomLift (p.map φ) (D.fromExternalization.map (D.toExternalization.map φ)) :=
          D.fromExtMap_isHomLift (D.toExternalization.map φ)
        simpa using IsHomLift.comp p (𝟙 (p.obj X)) (p.map φ) _ _
      have hm_eq : D.unitIsoHom X ≫ D.fromExtFib (D.toExternalization.map φ) = D.toExtMap φ := by
        have _ := D.hs
        have _ : p.IsHomLift (p.map (D.toExtMap φ))
            (D.unitIsoHom X ≫ D.fromExtFib (D.toExternalization.map φ)) := by
          apply IsHomLift.of_fac p _ _ rfl rfl
          simp [p.map_comp, fac_of_lift p (D.unitIsoHom_lift X), D.fromExtFib_map,
            toExternalization]
        have _ := lift_map p (D.toExtMap φ)
        apply Functor.IsStronglyCartesian.ext p (p.map D.s) D.s (p.map (D.toExtMap φ))
        rw [Category.assoc, D.fromExtFib_s]
        change D.unitIsoHom X ≫ D.c.lift (p.map (D.genObj X)) = D.toExtMap φ ≫ D.s
        rw [D.unitIsoHom_fac, D.toExtMap_s]
      apply Functor.IsStronglyCartesian.ext p (p.map (D.genObj Y))
        (D.c.lift (p.map (D.genObj Y))) (p.map φ)
      dsimp only [Functor.id_map, Functor.comp_map]
      refine Eq.trans ((Category.assoc φ _ _).trans (congrArg (φ ≫ ·) (D.unitIsoHom_fac Y))) ?_
      have hmap_eq :
          D.fromExternalization.map (D.toExternalization.map φ) ≫
            D.c.lift (p.map (D.genObj Y)) =
          D.fromExtFib (D.toExternalization.map φ) ≫ D.t :=
        D.fromExtMap_lift (D.toExternalization.map φ)
      rw [Category.assoc, hmap_eq, ← Category.assoc, hm_eq, D.toExtMap_t])

private noncomputable def counitU (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.fromExternalization.obj A ⟶ D.H :=
  D.liftSpan (D.genObj (D.fromExternalization.obj A)) (D.c.lift A.fiber.toHom)
    (D.genObj_sc (D.fromExternalization.obj A))

private noncomputable def counitV (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.fromExternalization.obj A ⟶ D.H :=
  D.liftSpan (D.c.lift A.fiber.toHom) (D.genObj (D.fromExternalization.obj A))
    (isStronglyCartesian_map_of' _ (D.c.instIsStronglyCartesian A.fiber.toHom))

private lemma counitU_s (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.counitU A ≫ D.s = D.genObj (D.fromExternalization.obj A) := D.liftSpan_s _ _ _

private lemma counitU_t (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.counitU A ≫ D.t = D.c.lift A.fiber.toHom := D.liftSpan_t _ _ _

private lemma counitV_s (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.counitV A ≫ D.s = D.c.lift A.fiber.toHom := D.liftSpan_s _ _ _

private lemma counitV_t (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.counitV A ≫ D.t = D.genObj (D.fromExternalization.obj A) := D.liftSpan_t _ _ _

private noncomputable def counitIsoHom (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    D.toExternalization.obj (D.fromExternalization.obj A) ⟶ A where
  base := eqToHom (D.c.proj A.fiber.toHom)
  fiber :=
    ⟨p.map (D.counitU A),
      by change p.map (D.counitU A) ≫ p.map D.s = p.map (D.genObj (D.fromExternalization.obj A))
         rw [← p.map_comp, D.counitU_s],
      by change p.map (D.counitU A) ≫ p.map D.t = eqToHom (D.c.proj A.fiber.toHom) ≫ A.fiber.toHom
         rw [← p.map_comp, D.counitU_t]
         simpa using fac_of_lift p (D.c.instIsHomLift A.fiber.toHom)⟩

private noncomputable def counitIsoInv (D : SmallSpanData p)
    (A : InternalCategory.Externalization D.toInternalCategory) :
    A ⟶ D.toExternalization.obj (D.fromExternalization.obj A) where
  base := eqToHom (D.c.proj A.fiber.toHom).symm
  fiber :=
    ⟨eqToHom (D.c.proj A.fiber.toHom).symm ≫ p.map (D.counitV A),
      by change (eqToHom _ ≫ p.map (D.counitV A)) ≫ p.map D.s = A.fiber.toHom
         rw [Category.assoc, ← p.map_comp, D.counitV_s]
         have h1 := fac_of_lift p (D.c.instIsHomLift A.fiber.toHom)
         simp only [eqToHom_refl, Category.comp_id] at h1
         rw [h1, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp],
      by simp only [InternalCategory.extIndexedCat_map_op_toFunctor,
           InternalCategory.InternalFiber.internalReindex_obj_toHom]
         change (eqToHom (D.c.proj A.fiber.toHom).symm ≫ p.map (D.counitV A)) ≫ p.map D.t =
           eqToHom (D.c.proj A.fiber.toHom).symm ≫ p.map (D.genObj (D.fromExternalization.obj A))
         rw [Category.assoc, ← p.map_comp, D.counitV_t]⟩

private noncomputable def counitNatIso (D : SmallSpanData p) :
    D.fromExternalization ⋙ D.toExternalization ≅
      𝟭 (InternalCategory.Externalization D.toInternalCategory) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := D.counitIsoHom A
        inv := D.counitIsoInv A
        hom_inv_id := by
          refine IndexedBundle.hom_ext (by simp [counitIsoHom, counitIsoInv, eqToHom_trans])
            (InternalCategory.InternalFiber.hom_ext ?_)
          rw [InternalCategory.InternalFiber.comp_eqToHom_val,
            InternalCategory.Externalization.comp_fiber_val,
            InternalCategory.Externalization.id_fiber_val, InternalCategory.compGeneralized_def]
          have huv : D.counitU A ≫ D.t = D.counitV A ≫ D.s := by rw [D.counitU_t, D.counitV_s]
          have hm : D.compLift (D.counitU A) (D.counitV A) huv =
              D.genObj (D.fromExternalization.obj A) ≫ D.idH := by
            apply D.span_ext
            · rw [D.compLift_s, D.counitU_s]; exact D.genObj_sc (D.fromExternalization.obj A)
            · rw [D.compLift_s, D.counitU_s, Category.assoc, D.idH_s, Category.comp_id]
            · rw [D.compLift_t, D.counitV_t, Category.assoc, D.idH_t, Category.comp_id]
          have hmap :=
            (D.compLift_map _ _ _).symm.trans ((congrArg p.map hm).trans (p.map_comp _ _))
          dsimp only [counitIsoHom, counitIsoInv]; refine Eq.trans ?_ hmap
          congr 1; apply D.isPullback.hom_ext <;>
            simp [D.isPullback.lift_fst, D.isPullback.lift_snd, ← Category.assoc,
              eqToHom_trans, eqToHom_refl]
        inv_hom_id := by
          refine IndexedBundle.hom_ext (by simp [counitIsoInv, counitIsoHom, eqToHom_trans])
            (InternalCategory.InternalFiber.hom_ext ?_)
          rw [InternalCategory.InternalFiber.comp_eqToHom_val,
            InternalCategory.Externalization.comp_fiber_val,
            InternalCategory.Externalization.id_fiber_val, InternalCategory.compGeneralized_def]
          have hvu : D.counitV A ≫ D.t = D.counitU A ≫ D.s := by rw [D.counitV_t, D.counitU_s]
          have hm : D.compLift (D.counitV A) (D.counitU A) hvu =
              D.c.lift A.fiber.toHom ≫ D.idH := by
            apply D.span_ext
            · rw [D.compLift_s, D.counitV_s]
              exact isStronglyCartesian_map_of' _ (D.c.instIsStronglyCartesian A.fiber.toHom)
            · rw [D.compLift_s, D.counitV_s, Category.assoc, D.idH_s, Category.comp_id]
            · rw [D.compLift_t, D.counitU_t, Category.assoc, D.idH_t, Category.comp_id]
          have hmap :=
            (D.compLift_map _ _ _).symm.trans ((congrArg p.map hm).trans (p.map_comp _ _))
          have h1 := fac_of_lift p (D.c.instIsHomLift A.fiber.toHom)
          simp only [eqToHom_refl, Category.comp_id] at h1
          have hstep := congrArg (eqToHom (D.c.proj A.fiber.toHom).symm ≫ ·) hmap
          have hpb : (D.counitIsoInv A).fiber.val ≫ p.map D.t =
              ((D.counitIsoInv A).base ≫ (D.counitIsoHom A).fiber.val) ≫ p.map D.s := by
            dsimp only [counitIsoInv, counitIsoHom]
            rw [Category.assoc, Category.assoc, ← p.map_comp, ← p.map_comp, hvu]
          have hlhs :
              eqToHom (D.c.proj A.fiber.toHom).symm ≫
                D.isPullback.lift (p.map (D.counitV A)) (p.map (D.counitU A))
                  (by rw [← p.map_comp, hvu, p.map_comp]) ≫ D.compMor =
              D.isPullback.lift (D.counitIsoInv A).fiber.val
                ((D.counitIsoInv A).base ≫ (D.counitIsoHom A).fiber.val) hpb ≫
                D.compMor := by
            rw [← Category.assoc, ← D.isPullback_lift_comp_left]
            dsimp only [counitIsoInv, counitIsoHom]
          have hrhs :
              eqToHom (D.c.proj A.fiber.toHom).symm ≫
                p.map (D.c.lift A.fiber.toHom) ≫ p.map D.idH =
              ((𝟭 (InternalCategory.Externalization D.toInternalCategory)).obj A).fiber.toHom ≫
                D.toInternalCategory.idMor := by
            rw [← Category.assoc, h1, ← Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp]; rfl
          exact hlhs.symm.trans (hstep.trans hrhs) })
    (fun {A B} f ↦ by
      refine IndexedBundle.hom_ext ?_ (InternalCategory.InternalFiber.hom_ext ?_)
      · dsimp only [NatIso.ofComponents_hom_app, Functor.comp_obj, Functor.comp_map,
          Functor.id_obj, Functor.id_map]
        rw [IndexedBundle.comp_base, IndexedBundle.comp_base]
        dsimp only [counitIsoHom, toExternalization, fromExternalization]
        rw [fac_of_lift p (D.fromExtMap_isHomLift f)]; simp
      · dsimp only [NatIso.ofComponents_hom_app, Functor.comp_obj, Functor.comp_map,
          Functor.id_obj, Functor.id_map]
        rw [InternalCategory.InternalFiber.comp_eqToHom_val,
          InternalCategory.Externalization.comp_fiber_val,
          InternalCategory.Externalization.comp_fiber_val,
          InternalCategory.compGeneralized_def, InternalCategory.compGeneralized_def]
        have hL : D.toExtMap (D.fromExternalization.map f) ≫ D.t =
            (D.fromExternalization.map f ≫ D.counitU B) ≫ D.s := by
          rw [D.toExtMap_t, Category.assoc, D.counitU_s]
        have hR : D.counitU A ≫ D.t = D.fromExtFib f ≫ D.s := by
          rw [D.counitU_t, D.fromExtFib_s]
        have hm_eq : D.compLift (D.toExtMap (D.fromExternalization.map f))
            (D.fromExternalization.map f ≫ D.counitU B) hL =
            D.compLift (D.counitU A) (D.fromExtFib f) hR := by
          apply D.span_ext
          · rw [D.compLift_s, D.toExtMap_s]; exact D.genObj_sc (D.fromExternalization.obj A)
          · rw [D.compLift_s, D.compLift_s, D.toExtMap_s, D.counitU_s]
          · rw [D.compLift_t, D.compLift_t, Category.assoc, D.counitU_t,
              show D.fromExternalization.map f = D.fromExtMap f from rfl, D.fromExtMap_lift]
        have hmap := (D.compLift_map _ _ _).symm.trans
          ((congrArg p.map hm_eq).trans (D.compLift_map _ _ _))
        refine Eq.trans ?_ (hmap.trans ?_)
        · congr 1; apply D.isPullback.hom_ext <;>
            simp [D.isPullback.lift_fst, D.isPullback.lift_snd,
              counitIsoHom, toExternalization, p.map_comp]
        · congr 1; apply D.isPullback.hom_ext <;>
            simp [D.isPullback.lift_fst, D.isPullback.lift_snd,
              counitIsoHom, toExternalization, D.fromExtFib_map])

private noncomputable def basedEquivalence (D : SmallSpanData p) :
    BasedEquivalence p (InternalCategory.Externalization.extProj D.toInternalCategory) where
  functor := { toFunctor := D.toExternalization, w := rfl }
  inverse := { toFunctor := D.fromExternalization, w := D.fromExternalization_w }
  unitIso :=
    BasedNatIso.mkNatIso D.unitNatIso (fun X ↦ by
      dsimp only [BasedCategory.ofFunctor, unitNatIso]; exact D.unitIsoHom_lift X)
  counitIso :=
    BasedNatIso.mkNatIso D.counitNatIso
      (fun (A : InternalCategory.Externalization D.toInternalCategory) ↦ by
        dsimp only [BasedCategory.ofFunctor, counitNatIso]
        have hdom : (InternalCategory.Externalization.extProj D.toInternalCategory).obj
            (D.toExternalization.obj (D.fromExternalization.obj A)) = A.base :=
          D.c.proj A.fiber.toHom
        refine IsHomLift.of_fac (InternalCategory.Externalization.extProj D.toInternalCategory)
          (𝟙 A.base) (D.counitIsoHom A) hdom rfl ?_
        have hb : (D.counitIsoHom A).base = eqToHom hdom := rfl
        change 𝟙 A.base = eqToHom hdom.symm ≫ (D.counitIsoHom A).base ≫ eqToHom rfl
        rw [hb, eqToHom_refl, Category.comp_id, eqToHom_trans, eqToHom_refl])

end SmallSpanData

/-- Bénabou's characterization of small fibrations: over a finitely complete base category `𝒮`,
a Grothendieck fibration `p : 𝒳 ⥤ 𝒮` is equivalent over `𝒮` to the externalization
`Externalization.extProj E` of some internal category `E : InternalCategory 𝒮` if and only if
`p` is both globally small and locally small. -/
theorem Functor.IsFibered.small_iff_globallySmall_and_locallySmall
    {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    (p : 𝒳 ⥤ 𝒮) [p.IsFibered] [HasFiniteLimits 𝒮] :
    (∃ E : InternalCategory 𝒮,
        Nonempty (BasedEquivalence p (InternalCategory.Externalization.extProj E))) ↔
      p.GloballySmall ∧ p.LocallySmall := by
  constructor
  · rintro ⟨E, ⟨e⟩⟩
    exact
      ⟨(BasedEquivalence.globallySmall_iff e).mpr
          (InternalCategory.Externalization.globallySmall E),
       (BasedEquivalence.locallySmall_iff e).mpr
          (InternalCategory.Externalization.locallySmall E)⟩
  · rintro ⟨hG, hL⟩
    let D := mkSmallSpanData p hG hL
    exact ⟨SmallSpanData.toInternalCategory D, ⟨SmallSpanData.basedEquivalence D⟩⟩

end SmallFibrationCharacterization

section Witnesses

/-- Every groupoid `C` has all pullbacks. -/
theorem Limits.hasPullbacks_of_groupoid (C : Type u) [Groupoid.{v} C] : HasPullbacks C :=
  have _ : ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), HasPullback f g := fun f g ↦
    (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := f ≫ inv g) (f := f) (g := g)
      ⟨by simp [IsIso.inv_hom_id]⟩).hasPullback
  Limits.hasPullbacks_of_hasLimit_cospan C

/-- `Limits.HasPullbacks` alone does not guarantee that the externalization of an internal
category is locally small: over `SingleObj (Multiplicative (ZMod 2))`, which is a groupoid and
hence has all pullbacks, the externalization of the discrete internal category on `*` is globally
small yet fails to be locally small. -/
theorem InternalCategory.exists_hasPullbacks_globallySmall_not_locallySmall :
    ∃ (𝒮 : Type) (_ : SmallCategory 𝒮) (_ : Limits.HasPullbacks 𝒮) (E : InternalCategory 𝒮),
      Nontrivial (E.obj ⟶ E.obj) ∧ Nontrivial (Externalization E) ∧
      (Externalization.extProj E).GloballySmall ∧ ¬ (Externalization.extProj E).LocallySmall := by
  let G := Multiplicative (ZMod 2)
  let 𝒮 := SingleObj G
  let _ : Groupoid.{0} 𝒮 := inferInstance
  have _ : Limits.HasPullbacks 𝒮 := Limits.hasPullbacks_of_groupoid 𝒮
  let E : InternalCategory 𝒮 := InternalCategory.discrete (SingleObj.star G)
  let σ : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ : σ ≠ 𝟙 (SingleObj.star G) := fun h ↦
    absurd (Multiplicative.ofAdd.injective h) (by decide)
  let Xobj : Externalization E := ⟨SingleObj.star G, ⟨𝟙 (SingleObj.star G)⟩⟩
  let Yobj : Externalization E := ⟨SingleObj.star G, ⟨σ⟩⟩
  have hXY : Xobj ≠ Yobj := fun h ↦
    hσ (congrArg InternalCategory.InternalFiber.toHom (eq_of_heq (IndexedBundle.mk.inj h).2)).symm
  refine ⟨𝒮, inferInstance, inferInstance, E, ⟨⟨𝟙 _, σ, hσ.symm⟩⟩, ⟨⟨Xobj, Yobj, hXY⟩⟩,
    Externalization.globallySmall E, ?_⟩
  intro hL
  obtain ⟨H, f, g, _, hfg, _⟩ := hL ⟨Xobj, rfl⟩ ⟨Yobj, rfl⟩
  have hbase : f.base = g.base := by simpa [IndexedBundle.forget_def] using hfg
  have hsrc_id : E.src = 𝟙 (SingleObj.star G) := by simp [E, InternalCategory.discrete_def]
  have htgt_id : E.tgt = 𝟙 (SingleObj.star G) := by simp [E, InternalCategory.discrete_def]
  have hf_src : f.fiber.val = H.fiber.toHom :=
    (Category.comp_id _).symm.trans ((congrArg (f.fiber.val ≫ ·) hsrc_id.symm).trans f.fiber.src_eq)
  have hf_tgt : f.fiber.val = f.base := by
    have h := Externalization.fiber_tgt_eq f
    rw [htgt_id] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  have hg_src : g.fiber.val = H.fiber.toHom :=
    (Category.comp_id _).symm.trans ((congrArg (g.fiber.val ≫ ·) hsrc_id.symm).trans g.fiber.src_eq)
  have hg_tgt : g.fiber.val = g.base ≫ σ := by
    have h := Externalization.fiber_tgt_eq g
    rw [htgt_id] at h
    exact (Category.comp_id _).symm.trans h
  have heq : f.base = f.base ≫ σ := by
    calc f.base = f.fiber.val := hf_tgt.symm
      _ = H.fiber.toHom := hf_src
      _ = g.fiber.val := hg_src.symm
      _ = g.base ≫ σ := hg_tgt
      _ = f.base ≫ σ := by rw [hbase]
  have hcancel := congrArg (inv f.base ≫ ·) heq
  rw [IsIso.inv_hom_id, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at hcancel
  exact hσ hcancel.symm

/-- Witness of a nontrivial internal category in `Type` whose externalization is both globally small
and locally small. -/
theorem InternalCategory.exists_nontrivial_externalization_small :
    ∃ E : InternalCategory (Type 0),
      Nontrivial E.obj ∧ Nontrivial E.mor ∧ Nontrivial (Externalization E) ∧
      (Externalization.extProj E).GloballySmall ∧ (Externalization.extProj E).LocallySmall := by
  let E := InternalCategory.ofSmallCategory (Discrete Bool)
  have hobj : Nontrivial E.obj :=
    ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg Discrete.as h)⟩⟩
  have hmor : Nontrivial E.mor :=
    ⟨⟨Arrow.mk (𝟙 (⟨false⟩ : Discrete Bool)), Arrow.mk (𝟙 (⟨true⟩ : Discrete Bool)),
      fun h ↦ Bool.false_ne_true (congrArg (fun a : Arrow (Discrete Bool) ↦ a.left.as) h)⟩⟩
  let X₁ : Externalization E := ⟨PEmpty, ⟨↾PEmpty.elim⟩⟩
  let X₂ : Externalization E := ⟨PUnit, ⟨↾fun _ ↦ ⟨false⟩⟩⟩
  have hX : X₁ ≠ X₂ := fun h ↦ (cast (congrArg IndexedBundle.base h).symm PUnit.unit).elim
  exact ⟨E, hobj, hmor, ⟨⟨X₁, X₂, hX⟩⟩,
    Externalization.globallySmall E, Externalization.locallySmall E⟩

/-- Witness of a nontrivial Grothendieck fibration (`Fam.famProj.{0} (Type 0)`) that is not globally
small. -/
theorem Functor.exists_nontrivial_isFibered_not_globallySmall :
    ∃ (𝒮 : Type 1) (_ : LargeCategory 𝒮) (𝒳 : Type 1) (_ : LargeCategory 𝒳)
      (p : 𝒳 ⥤ 𝒮) (_ : p.IsFibered),
      Nontrivial 𝒮 ∧ Nontrivial 𝒳 ∧ ¬ p.GloballySmall := by
  refine ⟨Type 0, inferInstance, Fam.{0} (Type 0), inferInstance, Fam.famProj.{0} (Type 0),
    Fam.instIsFiberedFamProj, ⟨⟨Empty, PUnit, fun h ↦ (cast h.symm PUnit.unit).elim⟩⟩,
    ⟨⟨⟨Empty, Empty.elim⟩, ⟨PUnit, fun _ ↦ PUnit⟩,
      fun h ↦ (cast (congrArg Fam.index h).symm PUnit.unit).elim⟩⟩, ?_⟩
  intro ⟨T, hT⟩
  let A : Type 0 := Set (Σ i : T.index, T.fiber i)
  obtain ⟨f, hf⟩ := hT ⟨PUnit, fun _ ↦ A⟩
  rw [Fam.isStronglyCartesian_iff] at hf
  have _ : IsIso (f.fiber PUnit.unit) := hf.2 PUnit.unit
  let e : A ≃ T.fiber (f.base PUnit.unit) := (asIso (f.fiber PUnit.unit)).toEquiv
  refine Function.cantor_injective (fun s ↦ (⟨f.base PUnit.unit, e s⟩ : Σ i, T.fiber i))
    fun s₁ s₂ hs ↦ e.injective (eq_of_heq (Sigma.mk.inj hs).2)

end Witnesses

end CategoryTheory
