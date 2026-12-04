module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.NaturalModel

/-!
# Internal Homotopy Type Theory and Cumulative Univalent Lifts on Natural Models

This module develops the internal homotopy type-theoretic calculus on a presheaf natural model
`M : NaturalCwF J` equipped with `Π`-, `Σ`-, and intensional identity structures (`π`, `ς`, `ι`),
together with cumulative universe lifts, pullback preservation of term fibers, classification of
dependent type families by universe-valued functions, and Voevodsky's univalence predicate.

## Main declarations

* `PaperLib.CategoryTheory.NaturalCwF.castExt`,
  `PaperLib.CategoryTheory.NaturalCwF.transportFam`,
  `PaperLib.CategoryTheory.NaturalCwF.invPath`,
  `PaperLib.CategoryTheory.NaturalCwF.concatPath`,
  `PaperLib.CategoryTheory.NaturalCwF.apMap`,
  `PaperLib.CategoryTheory.NaturalCwF.apdMap`: context-cast morphisms, internal transport, path
  inversion, path concatenation, and non-dependent/dependent action on paths.
* `PaperLib.CategoryTheory.NaturalCwF.htpyPi`, `PaperLib.CategoryTheory.NaturalCwF.htpyArr`,
  `PaperLib.CategoryTheory.NaturalCwF.secTy`, `PaperLib.CategoryTheory.NaturalCwF.retrTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isEquivTy`, `PaperLib.CategoryTheory.NaturalCwF.equivTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isContrTy`, `PaperLib.CategoryTheory.NaturalCwF.fiberTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isContrMapTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isPropTy`, `PaperLib.CategoryTheory.NaturalCwF.isSetTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isEmbTy`: internal homotopies, bi-invertible equivalences,
  contractibility, homotopy fibers, propositions, sets, and embeddings.
* `PaperLib.CategoryTheory.NaturalCwF.htpyEq`, `PaperLib.CategoryTheory.NaturalCwF.HasFunExt`:
  canonical identification-to-homotopy map and function extensionality predicate.
* `PaperLib.CategoryTheory.NaturalCwF.CumulativeLift`,
  `PaperLib.CategoryTheory.NaturalCwF.CumulativeLift.liftTmEquiv`,
  `PaperLib.CategoryTheory.NaturalCwF.CumulativeLift.liftExtIso`,
  `PaperLib.CategoryTheory.NaturalCwF.CumulativeLift.famCodeEquiv`,
  `PaperLib.CategoryTheory.NaturalCwF.CumulativeLift.IsUnivalent`,
  `PaperLib.CategoryTheory.NaturalCwF.CumulativeConnectives`: cumulative universe inclusions via
  pullback of typing projections, universe code classification, Voevodsky univalence, and strict
  restriction of connectives.

## References

* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268.
* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of Univalent Foundations (after
  Voevodsky)*, J. Eur. Math. Soc. (JEMS) **23** (2021), no. 6, 2071–2126.
* B. Jacobs, *Categorical Logic and Type Theory*, Studies in Logic and the Foundations of
  Mathematics **141**, Elsevier, Amsterdam, 1999, ISBN 978-0-444-50170-7.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe u w v₁ v₂

namespace NaturalCwF

section CastExt

variable {J : Type v₁} [Category.{v₂} J] (M : NaturalCwF.{w, v₁, v₂} J)

/-- Canonical isomorphism morphism `M.ext Γ A₁ ⟶ M.ext Γ A₂` induced by an equality `A₁ = A₂`. -/
@[expose]
def castExt {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.ext Γ A₁ ⟶ M.ext Γ A₂ :=
  M.cons (M.proj Γ A₁) ((M.var Γ A₁).cast (congrArg (M.proj Γ A₁ ≫ ·) h))

@[simp, grind =]
lemma castExt_rfl {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) :
    M.castExt (rfl : A = A) = 𝟙 (M.ext Γ A) :=
  M.cons_proj_var Γ A

@[reassoc (attr := simp), grind =]
lemma castExt_proj {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h ≫ M.proj Γ A₂ = M.proj Γ A₁ :=
  M.proj_cons _ _

@[reassoc (attr := simp), grind =]
lemma castExt_var_val {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h ≫ (M.var Γ A₂).val = (M.var Γ A₁).val :=
  M.var_cons_val _ _

lemma PiStructure.pi_congr {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.castExt hA ≫ B₂) :
    π.pi A₁ B₁ = π.pi A₂ B₂ := by
  subst hA
  rw [M.castExt_rfl, Category.id_comp] at hB
  subst hB
  rfl

lemma SigmaStructure.sigma_congr {M : NaturalCwF.{w, v₁, v₂} J} (ς : M.SigmaStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.castExt hA ≫ B₂) :
    ς.sigma A₁ B₁ = ς.sigma A₂ B₂ := by
  subst hA
  rw [M.castExt_rfl, Category.id_comp] at hB
  subst hB
  rfl

lemma PiStructure.idFunc_val_congr {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂) :
    (π.idFunc A₁).val = (π.idFunc A₂).val := by
  subst hA
  rfl

lemma PiStructure.compFunc_val_congr {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : M.Ty Γ}
    (eX : X₁ = X₂) (eY : Y₁ = Y₂) (eZ : Z₁ = Z₂)
    {g₁ : M.Tm Γ (π.arr Y₁ Z₁)} {g₂ : M.Tm Γ (π.arr Y₂ Z₂)} (eg : g₁.val = g₂.val)
    {f₁ : M.Tm Γ (π.arr X₁ Y₁)} {f₂ : M.Tm Γ (π.arr X₂ Y₂)} (ef : f₁.val = f₂.val) :
    (π.compFunc g₁ f₁).val = (π.compFunc g₂ f₂).val := by
  subst eX; subst eY; subst eZ
  cases Tm.ext eg
  cases Tm.ext ef
  rfl

lemma PiStructure.lam_val_congr {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.castExt hA ≫ B₂)
    {b₁ : M.Tm (M.ext Γ A₁) B₁} {b₂ : M.Tm (M.ext Γ A₂) B₂}
    (hb : b₁.val = M.castExt hA ≫ b₂.val) :
    (π.lam b₁).val = (π.lam b₂).val := by
  subst hA
  rw [M.castExt_rfl, Category.id_comp] at hB hb
  subst hB
  cases Tm.ext hb
  rfl

lemma PiStructure.idFunc_wk_val {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    σ ≫ (π.idFunc A).val = (π.idFunc (M.wkTy σ A)).val := by
  rw [π.idFunc_def, π.idFunc_def, π.lam_wk_val]
  refine π.lam_val_congr rfl ?_ ?_
  · rw [M.castExt_rfl, Category.id_comp, M.wkTy_liftSub_proj]
  · rw [M.castExt_rfl, Category.id_comp, Tm.wk_val, M.liftSub_var_val]

@[simp, grind =]
lemma PiStructure.idFunc_wk {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    ((π.idFunc A).wk σ).cast (π.arr_wk σ A A) = π.idFunc (M.wkTy σ A) :=
  Tm.ext (π.idFunc_wk_val σ A)

@[simp, grind =]
lemma PiStructure.compFunc_idFunc_left {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    π.compFunc (π.idFunc B) f = f := by
  rw [π.compFunc_def, π.idFunc_wk, π.appArr_idFunc]
  have h : π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A) =
      π.app f := by
    ext1
    refine (π.eval_val_congr (M.wkTy_liftSub_proj (M.proj Γ A) A B).symm
      (f₂ := (f.wk (M.proj Γ A)).cast (π.pi_wk (M.proj Γ A) A (M.wkTy (M.proj Γ A) B)))
      rfl (M.var Γ A)).trans ?_
    refine (congrArg (M.sec (M.var Γ A) ≫ ·)
      (π.app_wk_val (M.proj Γ A) A (M.wkTy (M.proj Γ A) B) f)).symm.trans ?_
    have hmor : M.sec (M.var Γ A) ≫ M.liftSub (M.proj Γ A) A = 𝟙 (M.ext Γ A) := by
      refine M.ext_hom ?_ ?_ <;> simp
    change M.sec (M.var Γ A) ≫ M.liftSub (M.proj Γ A) A ≫ (π.app f).val = (π.app f).val
    rw [← Category.assoc, hmor, Category.id_comp]
  rw [h, π.lam_app]

@[simp, grind =]
lemma PiStructure.compFunc_idFunc_right {M : NaturalCwF.{w, v₁, v₂} J} (π : M.PiStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    π.compFunc f (π.idFunc A) = f := by
  rw [π.compFunc_def, π.idFunc_wk, π.appArr_idFunc]
  have h : π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A) =
      π.app f := by
    ext1
    refine (π.eval_val_congr (M.wkTy_liftSub_proj (M.proj Γ A) A B).symm
      (f₂ := (f.wk (M.proj Γ A)).cast (π.pi_wk (M.proj Γ A) A (M.wkTy (M.proj Γ A) B)))
      rfl (M.var Γ A)).trans ?_
    refine (congrArg (M.sec (M.var Γ A) ≫ ·)
      (π.app_wk_val (M.proj Γ A) A (M.wkTy (M.proj Γ A) B) f)).symm.trans ?_
    have hmor : M.sec (M.var Γ A) ≫ M.liftSub (M.proj Γ A) A = 𝟙 (M.ext Γ A) := by
      refine M.ext_hom ?_ ?_ <;> simp
    change M.sec (M.var Γ A) ≫ M.liftSub (M.proj Γ A) A ≫ (π.app f).val = (π.app f).val
    rw [← Category.assoc, hmor, Category.id_comp]
  rw [h, π.lam_app]

end CastExt

section HoTTCore

variable {J : Type v₁} [Category.{v₂} J] {M : NaturalCwF.{w, v₁, v₂} J}

/-- Transport a term `u : M.Tm Γ (P[sec a])` along an identification `p : M.Tm Γ (ι.idTy A a x)`
in a type family `P : M.Ty (M.ext Γ A)`. -/
@[expose]
def transportFam (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    (P : M.Ty (M.ext Γ A)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x))
    (u : M.Tm Γ (M.wkTy (M.sec a) P)) : M.Tm Γ (M.wkTy (M.sec x) P) :=
  let P_based : M.Ty (ι.basedCtx a) := M.wkTy (M.proj (M.ext Γ A) (ι.basedFam a)) P
  have hsub : ∀ (y : M.Tm Γ A) (q : M.Tm Γ (ι.idTy A a y)),
      M.wkTy (ι.basedSub a y q) P_based = M.wkTy (M.sec y) P := fun y q ↦ by
    change ι.basedSub a y q ≫ M.proj _ _ ≫ P = M.sec y ≫ P
    rw [ι.basedSub_proj_assoc]
  (ι.indId a P_based (u.cast (hsub a (ι.refl a)).symm) x p).cast (hsub x p)

@[simp, grind =]
lemma transportFam_refl (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    (P : M.Ty (M.ext Γ A)) {a : M.Tm Γ A} (u : M.Tm Γ (M.wkTy (M.sec a) P)) :
    transportFam ι P (ι.refl a) u = u := by
  ext1
  dsimp [transportFam]
  rw [ι.indId_refl]
  rfl

lemma transportFam_val_congr (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ}
    (hA : A₁ = A₂) {P₁ : M.Ty (M.ext Γ A₁)} {P₂ : M.Ty (M.ext Γ A₂)}
    (hP : P₁ = M.castExt hA ≫ P₂)
    {a₁ x₁ : M.Tm Γ A₁} {a₂ x₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) (hx : x₁.val = x₂.val)
    {p₁ : M.Tm Γ (ι.idTy A₁ a₁ x₁)} {p₂ : M.Tm Γ (ι.idTy A₂ a₂ x₂)} (hp : p₁.val = p₂.val)
    {u₁ : M.Tm Γ (M.wkTy (M.sec a₁) P₁)} {u₂ : M.Tm Γ (M.wkTy (M.sec a₂) P₂)}
    (hu : u₁.val = u₂.val) :
    (transportFam ι P₁ p₁ u₁).val = (transportFam ι P₂ p₂ u₂).val := by
  subst hA
  rw [M.castExt_rfl, Category.id_comp] at hP
  subst hP
  cases Tm.ext ha
  cases Tm.ext hx
  cases Tm.ext hp
  cases Tm.ext hu
  rfl

lemma transportFam_wk_val (ι : M.IdStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (P : M.Ty (M.ext Γ A)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x))
    (u : M.Tm Γ (M.wkTy (M.sec a) P)) :
    σ ≫ (transportFam ι P p u).val =
      (transportFam ι (M.wkTy (M.liftSub σ A) P)
        ((p.wk σ).cast (ι.idTy_wk σ A a x))
        ((u.wk σ).cast (M.wkTy_sec_liftSub σ a P))).val := by
  dsimp [transportFam]
  rw [ι.indId_wk_val]
  have hP : M.wkTy (ι.liftBasedCtx σ a) (M.wkTy (M.proj (M.ext Γ A) (ι.basedFam a)) P) =
      M.wkTy (M.proj (M.ext Δ (M.wkTy σ A)) (ι.basedFam (a.wk σ)))
        (M.wkTy (M.liftSub σ A) P) := by
    change ι.liftBasedCtx σ a ≫ M.proj _ _ ≫ P = (M.proj _ _ ≫ M.liftSub σ A) ≫ P
    rw [ι.liftBasedCtx_proj_assoc, Category.assoc]
  have hcongr : ∀ {P₁ P₂ : M.Ty (ι.basedCtx (a.wk σ))} (_e : P₁ = P₂)
      {d₁ : M.Tm Δ (M.wkTy (ι.basedSub (a.wk σ) (a.wk σ) (ι.refl (a.wk σ))) P₁)}
      {d₂ : M.Tm Δ (M.wkTy (ι.basedSub (a.wk σ) (a.wk σ) (ι.refl (a.wk σ))) P₂)}
      (_hd : d₁.val = d₂.val) (q : M.Tm Δ (ι.idTy (M.wkTy σ A) (a.wk σ) (x.wk σ))),
      (ι.indId (a.wk σ) P₁ d₁ (x.wk σ) q).val = (ι.indId (a.wk σ) P₂ d₂ (x.wk σ) q).val := by
    intro P₁ P₂ e d₁ d₂ hd q
    subst e
    cases Tm.ext hd
    rfl
  exact hcongr hP rfl ((p.wk σ).cast (ι.idTy_wk σ A a x))

/-- Inverse identification `p⁻¹ : M.Tm Γ (ι.idTy A b a)` of `p : M.Tm Γ (ι.idTy A a b)`. -/
@[expose]
def invPath (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} {a b : M.Tm Γ A}
    (p : M.Tm Γ (ι.idTy A a b)) : M.Tm Γ (ι.idTy A b a) :=
  let fam : M.Ty (M.ext Γ A) :=
    ι.idTy (M.wkTy (M.proj Γ A) A) (M.var Γ A) (a.wk (M.proj Γ A))
  have hsec : ∀ y : M.Tm Γ A, M.wkTy (M.sec y) fam = ι.idTy A y a := fun y ↦ by
    dsimp [fam]
    rw [ι.idTy_wk]
    refine ι.idTy_congr (M.wkTy_sec_proj y A) (M.sec_var_val y) ?_
    change M.sec y ≫ M.proj Γ A ≫ a.val = a.val
    rw [M.sec_proj_assoc]
  (transportFam ι fam p ((ι.refl a).cast (hsec a).symm)).cast (hsec b)

@[simp, grind =]
lemma invPath_refl (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (a : M.Tm Γ A) :
    invPath ι (ι.refl a) = ι.refl a := by
  ext1
  simp [invPath]

/-- Path concatenation `p · q : M.Tm Γ (ι.idTy A a c)`, defined by based path induction on `p`
into `(b =_A c) → (a =_A c)` so that `(refl a) · q = q` holds judgmentally (`=`). -/
@[expose]
def concatPath (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    {a b c : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a b)) (q : M.Tm Γ (ι.idTy A b c)) :
    M.Tm Γ (ι.idTy A a c) :=
  let fam : M.Ty (M.ext Γ A) :=
    π.arr (ι.idTy (M.wkTy (M.proj Γ A) A) (M.var Γ A) (c.wk (M.proj Γ A)))
      (ι.idTy (M.wkTy (M.proj Γ A) A) (a.wk (M.proj Γ A)) (c.wk (M.proj Γ A)))
  have hsec : ∀ y : M.Tm Γ A,
      M.wkTy (M.sec y) fam = π.arr (ι.idTy A y c) (ι.idTy A a c) := fun y ↦ by
    dsimp [fam]
    rw [π.arr_wk, ι.idTy_wk, ι.idTy_wk]
    have hyc : ι.idTy (M.wkTy (M.sec y) (M.wkTy (M.proj Γ A) A))
        ((M.var Γ A).wk (M.sec y)) ((c.wk (M.proj Γ A)).wk (M.sec y)) = ι.idTy A y c := by
      refine ι.idTy_congr (M.wkTy_sec_proj y A) (M.sec_var_val y) ?_
      change M.sec y ≫ M.proj Γ A ≫ c.val = c.val
      rw [M.sec_proj_assoc]
    have hac : ι.idTy (M.wkTy (M.sec y) (M.wkTy (M.proj Γ A) A))
        ((a.wk (M.proj Γ A)).wk (M.sec y)) ((c.wk (M.proj Γ A)).wk (M.sec y)) =
        ι.idTy A a c := by
      refine ι.idTy_congr (M.wkTy_sec_proj y A) ?_ ?_
      · change M.sec y ≫ M.proj Γ A ≫ a.val = a.val; rw [M.sec_proj_assoc]
      · change M.sec y ≫ M.proj Γ A ≫ c.val = c.val; rw [M.sec_proj_assoc]
    rw [hyc, hac]
  let stepFn : M.Tm Γ (π.arr (ι.idTy A b c) (ι.idTy A a c)) :=
    (transportFam ι fam p ((π.idFunc (ι.idTy A a c)).cast (hsec a).symm)).cast (hsec b)
  π.appArr stepFn q

@[simp, grind =]
lemma concatPath_refl_left (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {a c : M.Tm Γ A} (q : M.Tm Γ (ι.idTy A a c)) :
    concatPath π ι (ι.refl a) q = q := by
  ext1
  dsimp [concatPath]
  refine (π.appArr_val_congr rfl rfl ?_ rfl).trans (congrArg Tm.val (π.appArr_idFunc q))
  rw [Tm.cast_val, transportFam_refl, Tm.cast_val]

/-- Action `ap_f(p) : M.Tm Γ (ι.idTy B (f a) (f x))` of a non-dependent function
`f : M.Tm Γ (π.arr A B)` on an identification `p : M.Tm Γ (ι.idTy A a x)`. -/
@[expose]
def apMap (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x)) :
    M.Tm Γ (ι.idTy B (π.appArr f a) (π.appArr f x)) :=
  let fam : M.Ty (M.ext Γ A) :=
    ι.idTy (M.wkTy (M.proj Γ A) B) ((π.appArr f a).wk (M.proj Γ A)) (π.app f)
  have hsec : ∀ y : M.Tm Γ A,
      M.wkTy (M.sec y) fam = ι.idTy B (π.appArr f a) (π.appArr f y) := fun y ↦ by
    dsimp [fam]
    rw [ι.idTy_wk]
    refine ι.idTy_congr (M.wkTy_sec_proj y B) ?_ rfl
    change M.sec y ≫ M.proj Γ A ≫ (π.appArr f a).val = (π.appArr f a).val
    rw [M.sec_proj_assoc]
  (transportFam ι fam p ((ι.refl (π.appArr f a)).cast (hsec a).symm)).cast (hsec x)

@[simp, grind =]
lemma apMap_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    apMap π ι f (ι.refl a) = ι.refl (π.appArr f a) := by
  ext1
  simp [apMap]

/-- Internal function `ap_f : (x =_A y) → (f x =_B f y)`. -/
@[expose]
def apFunc (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (x y : M.Tm Γ A) :
    M.Tm Γ (π.arr (ι.idTy A x y) (ι.idTy B (π.appArr f x) (π.appArr f y))) :=
  let I := ι.idTy A x y
  let pI : M.ext Γ I ⟶ Γ := M.proj Γ I
  let fWk : M.Tm (M.ext Γ I) (π.arr (M.wkTy pI A) (M.wkTy pI B)) :=
    (f.wk pI).cast (π.arr_wk pI A B)
  let pVar : M.Tm (M.ext Γ I) (ι.idTy (M.wkTy pI A) (x.wk pI) (y.wk pI)) :=
    (M.var Γ I).cast (ι.idTy_wk pI A x y)
  have hcod : ι.idTy (M.wkTy pI B) (π.appArr fWk (x.wk pI)) (π.appArr fWk (y.wk pI)) =
      M.wkTy pI (ι.idTy B (π.appArr f x) (π.appArr f y)) := by
    rw [ι.idTy_wk]
    exact ι.idTy_congr rfl (π.appArr_wk_val pI f x).symm (π.appArr_wk_val pI f y).symm
  π.lamArr I ((apMap π ι fWk pVar).cast hcod)

/-- Dependent action on paths `apd_f(p) : transport P p (f a) =_{P(x)} f x` for a dependent
function `f : M.Tm Γ (π.pi A P)` and an identification `p : M.Tm Γ (ι.idTy A a x)`. -/
@[expose]
def apdMap (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    {P : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A P)) {a x : M.Tm Γ A}
    (p : M.Tm Γ (ι.idTy A a x)) :
    M.Tm Γ (ι.idTy (M.wkTy (M.sec x) P) (transportFam ι P p (π.eval f a)) (π.eval f x)) :=
  let p₁ : ι.basedCtx a ⟶ M.ext Γ A := M.proj (M.ext Γ A) (ι.basedFam a)
  let σ : ι.basedCtx a ⟶ Γ := p₁ ≫ M.proj Γ A
  let a' : M.Tm (ι.basedCtx a) (M.wkTy σ A) := a.wk σ
  let x' : M.Tm (ι.basedCtx a) (M.wkTy σ A) :=
    ((M.var Γ A).wk p₁).cast (Category.assoc _ _ _).symm
  have hp' : M.wkTy p₁ (ι.basedFam a) = ι.idTy (M.wkTy σ A) a' x' := by
    rw [ι.basedFam_def, ι.idTy_wk]
    exact ι.idTy_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm rfl
  let p' : M.Tm (ι.basedCtx a) (ι.idTy (M.wkTy σ A) a' x') :=
    (M.var (M.ext Γ A) (ι.basedFam a)).cast hp'
  let P' : M.Ty (M.ext (ι.basedCtx a) (M.wkTy σ A)) := M.wkTy (M.liftSub σ A) P
  let fa' : M.Tm (ι.basedCtx a) (M.wkTy (M.sec a') P') :=
    ((π.eval f a).wk σ).cast (M.wkTy_sec_liftSub σ a P)
  have hfx : M.wkTy p₁ P = M.wkTy (M.sec x') P' := by
    have hmor : p₁ = M.sec x' ≫ M.liftSub σ A := by
      refine M.ext_hom ?_ ?_ <;> simp [σ, x']
    exact (congrArg (· ≫ P) hmor).trans (Category.assoc _ _ _)
  let fx' : M.Tm (ι.basedCtx a) (M.wkTy (M.sec x') P') := ((π.app f).wk p₁).cast hfx
  let motive : M.Ty (ι.basedCtx a) :=
    ι.idTy (M.wkTy (M.sec x') P') (transportFam ι P' p' fa') fx'
  have hsub : ∀ (y : M.Tm Γ A) (q : M.Tm Γ (ι.idTy A a y)),
      M.wkTy (ι.basedSub a y q) motive =
        ι.idTy (M.wkTy (M.sec y) P) (transportFam ι P q (π.eval f a)) (π.eval f y) := by
    intro y q
    dsimp [motive]
    rw [ι.idTy_wk]
    have hb_σ : ι.basedSub a y q ≫ σ = 𝟙 Γ := by
      dsimp [σ, p₁]
      simp
    have hPy : M.wkTy (ι.basedSub a y q) (M.wkTy (M.sec x') P') = M.wkTy (M.sec y) P := by
      have hmor : ι.basedSub a y q ≫ M.sec x' ≫ M.liftSub σ A = M.sec y := by
        refine M.ext_hom ?_ ?_ <;> (dsimp [σ, p₁, x']; simp)
      exact (Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ P).symm.trans (congrArg (· ≫ P) hmor))
    refine ι.idTy_congr hPy ?_ ?_
    · rw [Tm.wk_val, transportFam_wk_val]
      have hA_eq : M.wkTy (ι.basedSub a y q) (M.wkTy σ A) = A := by
        change ι.basedSub a y q ≫ σ ≫ A = A
        rw [← Category.assoc, hb_σ, Category.id_comp]
      have hP_mor : M.liftSub (ι.basedSub a y q) (M.wkTy σ A) ≫ M.liftSub σ A =
          M.castExt hA_eq := by
        refine M.ext_hom ?_ ?_
        · simp [hb_σ]
        · simp
      refine transportFam_val_congr ι hA_eq ?_ ?_ ?_ ?_ ?_
      · change M.liftSub (ι.basedSub a y q) (M.wkTy σ A) ≫ M.liftSub σ A ≫ P =
          M.castExt hA_eq ≫ P
        rw [← Category.assoc, hP_mor]
      · change ι.basedSub a y q ≫ σ ≫ a.val = a.val
        rw [← Category.assoc, hb_σ, Category.id_comp]
      · rw [Tm.wk_val]
        dsimp [x', p₁]
        rw [ι.basedSub_proj_assoc, M.sec_var_val]
      · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, ι.basedSub_var_val]
      · change ι.basedSub a y q ≫ σ ≫ (π.eval f a).val = (π.eval f a).val
        rw [← Category.assoc, hb_σ, Category.id_comp]
    · change ι.basedSub a y q ≫ p₁ ≫ (π.app f).val = M.sec y ≫ (π.app f).val
      dsimp [p₁]
      rw [ι.basedSub_proj_assoc]
  have hrefl : M.wkTy (ι.basedSub a a (ι.refl a)) motive =
      ι.idTy (M.wkTy (M.sec a) P) (π.eval f a) (π.eval f a) := by
    rw [hsub a (ι.refl a), transportFam_refl]
  (ι.indId a motive ((ι.refl (π.eval f a)).cast hrefl.symm) x p).cast (hsub x p)

@[simp, grind =]
lemma apdMap_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ}
    {P : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A P)) (a : M.Tm Γ A) :
    apdMap π ι f (ι.refl a) =
      (ι.refl (π.eval f a)).cast (by rw [transportFam_refl]) := by
  ext1
  dsimp [apdMap]
  rw [ι.indId_refl]
  rfl

/-- Homotopy type `(f ~ g) := Π (x : A), f(x) =_{B(x)} g(x)` for dependent functions
`f, g : M.Tm Γ (π.pi A B)`. -/
@[expose]
def htpyPi (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) : M.Ty Γ :=
  π.pi A (ι.idTy B (π.app f) (π.app g))

/-- Homotopy type `(f ~ g) := Π (x : A), f(x) =_B g(x)` for non-dependent functions
`f, g : M.Tm Γ (π.arr A B)`. -/
abbrev htpyArr (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A B : M.Ty Γ} (f g : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  htpyPi π ι f g

/-- Reflexivity homotopy `reflHtpy f : f ~ f`. -/
@[expose]
def reflHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    M.Tm Γ (htpyPi π ι f f) :=
  π.lam (ι.refl (π.app f))

lemma htpyPi_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.castExt hA ≫ B₂)
    {f₁ g₁ : M.Tm Γ (π.pi A₁ B₁)} {f₂ g₂ : M.Tm Γ (π.pi A₂ B₂)}
    (hf : f₁.val = f₂.val) (hg : g₁.val = g₂.val) :
    htpyPi π ι f₁ g₁ = htpyPi π ι f₂ g₂ := by
  subst hA
  rw [M.castExt_rfl, Category.id_comp] at hB
  subst hB
  cases Tm.ext hf
  cases Tm.ext hg
  rfl

lemma htpyPi_wk (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) :
    M.wkTy σ (htpyPi π ι f g) =
      htpyPi π ι ((f.wk σ).cast (π.pi_wk σ A B)) ((g.wk σ).cast (π.pi_wk σ A B)) := by
  dsimp [htpyPi]
  rw [π.pi_wk, ι.idTy_wk]
  congr 1
  exact ι.idTy_congr rfl (π.app_wk_val σ A B f) (π.app_wk_val σ A B g)

lemma htpyArr_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ g₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ g₂ : M.Tm Γ (π.arr A₂ B₂)}
    (hf : f₁.val = f₂.val) (hg : g₁.val = g₂.val) :
    htpyArr π ι f₁ g₁ = htpyArr π ι f₂ g₂ := by
  subst hA; subst hB; cases Tm.ext hf; cases Tm.ext hg; rfl

lemma htpyArr_wk (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A B : M.Ty Γ} (f g : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (htpyArr π ι f g) =
      htpyArr π ι ((f.wk σ).cast (π.arr_wk σ A B)) ((g.wk σ).cast (π.arr_wk σ A B)) := by
  rw [htpyArr, htpyPi_wk]
  refine htpyPi_congr π ι rfl ?_ rfl rfl
  rw [M.castExt_rfl, Category.id_comp, M.wkTy_liftSub_proj]

/-- Precomposition function `(- ∘ f) : (B → X) → (A → X)`. -/
@[expose]
def precompArr (π : M.PiStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) :
    M.Tm Γ (π.arr (π.arr B X) (π.arr A X)) :=
  let pBX : M.ext Γ (π.arr B X) ⟶ Γ := M.proj Γ (π.arr B X)
  let gVar : M.Tm (M.ext Γ (π.arr B X)) (π.arr (M.wkTy pBX B) (M.wkTy pBX X)) :=
    (M.var Γ (π.arr B X)).cast (π.arr_wk pBX B X)
  let fWk : M.Tm (M.ext Γ (π.arr B X)) (π.arr (M.wkTy pBX A) (M.wkTy pBX B)) :=
    (f.wk pBX).cast (π.arr_wk pBX A B)
  π.lamArr (π.arr B X) ((π.compFunc gVar fWk).cast (π.arr_wk pBX A X).symm)

@[simp, grind =]
lemma appArr_precompArr (π : M.PiStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) (g : M.Tm Γ (π.arr B X)) :
    π.appArr (precompArr π f X) g = π.compFunc g f := by
  ext1
  rw [precompArr, π.appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.cast_val, π.compFunc_def,
    π.lam_wk_val]
  refine π.lam_val_congr (M.wkTy_sec_proj g A) ?_ ?_
  · rw [M.wkTy_liftSub_proj]
    change M.proj _ _ ≫ M.sec g ≫ M.proj _ _ ≫ X = M.castExt _ ≫ M.proj Γ A ≫ X
    rw [M.sec_proj_assoc, M.castExt_proj_assoc]
  · rw [Tm.wk_val, π.appArr_wk_val]
    have hcast : M.castExt (M.wkTy_sec_proj g A) ≫
        (π.appArr ((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B X))
          (π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A))).val =
        (π.appArr
          (((g.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) B X)).wk
            (M.castExt (M.wkTy_sec_proj g A)) |>.cast (π.arr_wk _ _ _))
          ((π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A)).wk
            (M.castExt (M.wkTy_sec_proj g A)))).val :=
      π.appArr_wk_val (M.castExt (M.wkTy_sec_proj g A)) _ _
    rw [hcast]
    refine π.appArr_val_congr ?_ ?_ ?_ ?_
    · rw [M.wkTy_liftSub_proj]; change M.proj _ _ ≫ M.sec g ≫ M.proj _ _ ≫ B =
        M.castExt _ ≫ M.proj Γ A ≫ B; rw [M.sec_proj_assoc, M.castExt_proj_assoc]
    · rw [M.wkTy_liftSub_proj]; change M.proj _ _ ≫ M.sec g ≫ M.proj _ _ ≫ X =
        M.castExt _ ≫ M.proj Γ A ≫ X; rw [M.sec_proj_assoc, M.castExt_proj_assoc]
    · dsimp
      rw [M.liftSub_proj_assoc, M.sec_var_val, M.castExt_proj_assoc]
    · rw [Tm.wk_val, Tm.wk_val, π.appArr_wk_val, π.appArr_wk_val]
      refine π.appArr_val_congr ?_ ?_ ?_ ?_
      · rw [M.wkTy_liftSub_proj]; change M.proj _ _ ≫ M.sec g ≫ M.proj _ _ ≫ A =
          M.castExt _ ≫ M.proj Γ A ≫ A; rw [M.sec_proj_assoc, M.castExt_proj_assoc]
      · rw [M.wkTy_liftSub_proj]; change M.proj _ _ ≫ M.sec g ≫ M.proj _ _ ≫ B =
          M.castExt _ ≫ M.proj Γ A ≫ B; rw [M.sec_proj_assoc, M.castExt_proj_assoc]
      · dsimp
        rw [M.liftSub_proj_assoc, M.sec_proj_assoc, M.castExt_proj_assoc]
      · dsimp
        rw [M.liftSub_var_val, M.castExt_var_val]

/-- Postcomposition function `(f ∘ -) : (X → A) → (X → B)`. -/
@[expose]
def postcompArr (π : M.PiStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (X : M.Ty Γ) (f : M.Tm Γ (π.arr A B)) :
    M.Tm Γ (π.arr (π.arr X A) (π.arr X B)) :=
  let pXA : M.ext Γ (π.arr X A) ⟶ Γ := M.proj Γ (π.arr X A)
  let gVar : M.Tm (M.ext Γ (π.arr X A)) (π.arr (M.wkTy pXA X) (M.wkTy pXA A)) :=
    (M.var Γ (π.arr X A)).cast (π.arr_wk pXA X A)
  let fWk : M.Tm (M.ext Γ (π.arr X A)) (π.arr (M.wkTy pXA A) (M.wkTy pXA B)) :=
    (f.wk pXA).cast (π.arr_wk pXA A B)
  π.lamArr (π.arr X A) ((π.compFunc fWk gVar).cast (π.arr_wk pXA X B).symm)

/-- Type of sections `sec(f) := Σ (g : B → A), (f ∘ g) ~ id_B` of `f : A → B`. -/
@[expose]
def secTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pBA : M.ext Γ (π.arr B A) ⟶ Γ := M.proj Γ (π.arr B A)
  let gVar : M.Tm (M.ext Γ (π.arr B A)) (π.arr (M.wkTy pBA B) (M.wkTy pBA A)) :=
    (M.var Γ (π.arr B A)).cast (π.arr_wk pBA B A)
  let fWk : M.Tm (M.ext Γ (π.arr B A)) (π.arr (M.wkTy pBA A) (M.wkTy pBA B)) :=
    (f.wk pBA).cast (π.arr_wk pBA A B)
  ς.sigma (π.arr B A) (htpyArr π ι (π.compFunc fWk gVar) (π.idFunc (M.wkTy pBA B)))

/-- Type of retractions `retr(f) := Σ (h : B → A), (h ∘ f) ~ id_A` of `f : A → B`. -/
@[expose]
def retrTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pBA : M.ext Γ (π.arr B A) ⟶ Γ := M.proj Γ (π.arr B A)
  let hVar : M.Tm (M.ext Γ (π.arr B A)) (π.arr (M.wkTy pBA B) (M.wkTy pBA A)) :=
    (M.var Γ (π.arr B A)).cast (π.arr_wk pBA B A)
  let fWk : M.Tm (M.ext Γ (π.arr B A)) (π.arr (M.wkTy pBA A) (M.wkTy pBA B)) :=
    (f.wk pBA).cast (π.arr_wk pBA A B)
  ς.sigma (π.arr B A) (htpyArr π ι (π.compFunc hVar fWk) (π.idFunc (M.wkTy pBA A)))

/-- Bi-invertibility equivalence predicate `isEquiv(f) := sec(f) × retr(f)` on `f : A → B`. -/
@[expose]
def isEquivTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  ς.prod (secTy π ς ι f) (retrTy π ς ι f)

/-- Type of equivalences `(A ≃ B) := Σ (f : A → B), isEquiv(f)` in context `Γ`. -/
@[expose]
def equivTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A B : M.Ty Γ) : M.Ty Γ :=
  let pAB : M.ext Γ (π.arr A B) ⟶ Γ := M.proj Γ (π.arr A B)
  let fVar : M.Tm (M.ext Γ (π.arr A B)) (π.arr (M.wkTy pAB A) (M.wkTy pAB B)) :=
    (M.var Γ (π.arr A B)).cast (π.arr_wk pAB A B)
  ς.sigma (π.arr A B) (isEquivTy π ς ι fVar)

lemma compFunc_wk_val (π : M.PiStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A B C : M.Ty Γ} (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) :
    σ ≫ (π.compFunc g f).val =
      (π.compFunc ((g.wk σ).cast (π.arr_wk σ B C)) ((f.wk σ).cast (π.arr_wk σ A B))).val := by
  rw [π.compFunc_def, π.compFunc_def, π.lam_wk_val]
  refine π.lam_val_congr rfl ?_ ?_
  · rw [M.castExt_rfl, Category.id_comp, M.wkTy_liftSub_proj]
  · rw [M.castExt_rfl, Category.id_comp, Tm.wk_val, π.appArr_wk_val]
    refine π.appArr_val_congr (M.wkTy_liftSub_proj σ A B) (M.wkTy_liftSub_proj σ A C) ?_ ?_
    · dsimp
      rw [M.liftSub_proj_assoc]
    · rw [Tm.wk_val, π.appArr_wk_val]
      refine π.appArr_val_congr (M.wkTy_liftSub_proj σ A A) (M.wkTy_liftSub_proj σ A B)
        ?_ (M.liftSub_var_val σ A)
      dsimp
      rw [M.liftSub_proj_assoc]

lemma isEquivTy_congr (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val) :
    isEquivTy π ς ι f₁ = isEquivTy π ς ι f₂ := by
  subst hA; subst hB
  cases Tm.ext hf
  rfl

lemma secTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (secTy π ς ι f) = secTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  dsimp [secTy]
  rw [ς.sigma_wk]
  refine ς.sigma_congr (π.arr_wk σ B A) ?_
  change M.wkTy (M.liftSub σ (π.arr B A)) _ = M.wkTy (M.castExt (π.arr_wk σ B A)) _
  rw [htpyArr_wk, htpyArr_wk]
  refine htpyArr_congr π ι (by simp) (by simp) ?_ ?_
  · dsimp
    rw [compFunc_wk_val, compFunc_wk_val]
    exact π.compFunc_val_congr (by simp) (by simp) (by simp) (by simp) (by simp)
  · dsimp
    rw [π.idFunc_wk_val, π.idFunc_wk_val]
    exact π.idFunc_val_congr (by simp)

lemma retrTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (retrTy π ς ι f) = retrTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  dsimp [retrTy]
  rw [ς.sigma_wk]
  refine ς.sigma_congr (π.arr_wk σ B A) ?_
  change M.wkTy (M.liftSub σ (π.arr B A)) _ = M.wkTy (M.castExt (π.arr_wk σ B A)) _
  rw [htpyArr_wk, htpyArr_wk]
  refine htpyArr_congr π ι (by simp) (by simp) ?_ ?_
  · dsimp
    rw [compFunc_wk_val, compFunc_wk_val]
    exact π.compFunc_val_congr (by simp) (by simp) (by simp) (by simp) (by simp)
  · dsimp
    rw [π.idFunc_wk_val, π.idFunc_wk_val]
    exact π.idFunc_val_congr (by simp)

lemma isEquivTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (isEquivTy π ς ι f) =
      isEquivTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  dsimp [isEquivTy]
  rw [ς.prod_wk, secTy_wk, retrTy_wk]

lemma equivTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (equivTy π ς ι A B) = equivTy π ς ι (M.wkTy σ A) (M.wkTy σ B) := by
  dsimp [equivTy]
  rw [ς.sigma_wk]
  refine ς.sigma_congr (π.arr_wk σ A B) ?_
  change M.wkTy (M.liftSub σ (π.arr A B)) _ = M.wkTy (M.castExt (π.arr_wk σ A B)) _
  rw [isEquivTy_wk, isEquivTy_wk]
  exact isEquivTy_congr π ς ι (by simp) (by simp) (by simp)

/-- Canonical witness that `π.idFunc A` is an equivalence (`isEquiv(id_A)`). -/
@[expose]
def idIsEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Tm Γ (isEquivTy π ς ι (π.idFunc A)) :=
  let idA := π.idFunc A
  let pAA := M.proj Γ (π.arr A A)
  have hsecEq : M.wkTy (M.sec idA)
      (htpyArr π ι
        (π.compFunc ((idA.wk pAA).cast (π.arr_wk pAA A A))
          ((M.var Γ (π.arr A A)).cast (π.arr_wk pAA A A)))
        (π.idFunc (M.wkTy pAA A))) =
      htpyArr π ι idA idA := by
    rw [π.idFunc_wk, π.compFunc_idFunc_left, htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj idA A) (M.wkTy_sec_proj idA A) ?_ ?_
    · simp
    · dsimp; rw [π.idFunc_wk_val]; exact π.idFunc_val_congr (M.wkTy_sec_proj idA A)
  have hretrEq : M.wkTy (M.sec idA)
      (htpyArr π ι
        (π.compFunc ((M.var Γ (π.arr A A)).cast (π.arr_wk pAA A A))
          ((idA.wk pAA).cast (π.arr_wk pAA A A)))
        (π.idFunc (M.wkTy pAA A))) =
      htpyArr π ι idA idA := by
    rw [π.idFunc_wk, π.compFunc_idFunc_right, htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj idA A) (M.wkTy_sec_proj idA A) ?_ ?_
    · simp
    · dsimp; rw [π.idFunc_wk_val]; exact π.idFunc_val_congr (M.wkTy_sec_proj idA A)
  ς.pairProd
    (ς.pair idA ((reflHtpy π ι idA).cast hsecEq.symm))
    (ς.pair idA ((reflHtpy π ι idA).cast hretrEq.symm))

/-- Canonical identity equivalence `idEquiv A : M.Tm Γ (equivTy π ς ι A A)`. -/
@[expose]
def idEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Tm Γ (equivTy π ς ι A A) :=
  have heq : M.wkTy (M.sec (π.idFunc A))
      (isEquivTy π ς ι
        ((M.var Γ (π.arr A A)).cast (π.arr_wk (M.proj Γ (π.arr A A)) A A))) =
      isEquivTy π ς ι (π.idFunc A) := by
    rw [isEquivTy_wk]
    exact isEquivTy_congr π ς ι (M.wkTy_sec_proj _ A) (M.wkTy_sec_proj _ A) (by simp)
  ς.pair (π.idFunc A) ((idIsEquiv π ς ι A).cast heq.symm)

lemma refl_val_congr (ι₀ : M.IdFormation) {Γ : Jᵒᵖ ⥤ Type w} {A₁ A₂ : M.Ty Γ}
    (hA : A₁ = A₂) {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) :
    (ι₀.refl a₁).val = (ι₀.refl a₂).val := by
  subst hA; cases Tm.ext ha; rfl

lemma reflHtpy_wk_val (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : Jᵒᵖ ⥤ Type w}
    (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    σ ≫ (reflHtpy π ι f).val = (reflHtpy π ι ((f.wk σ).cast (π.pi_wk σ A B))).val := by
  dsimp [reflHtpy]
  rw [π.lam_wk_val]
  refine π.lam_val_congr rfl ?_ ?_
  · rw [M.castExt_rfl, Category.id_comp, ι.idTy_wk]
    exact ι.idTy_congr rfl (π.app_wk_val σ A B f) (π.app_wk_val σ A B f)
  · rw [M.castExt_rfl, Category.id_comp, Tm.wk_val, ι.refl_wk_val]
    exact refl_val_congr ι.toIdFormation rfl (π.app_wk_val σ A B f)

lemma sigma_pair_val_congr (ς : M.SigmaStructure) {Γ : Jᵒᵖ ⥤ Type w} {X₁ X₂ : M.Ty Γ}
    (eX : X₁ = X₂) {Y₁ : M.Ty (M.ext Γ X₁)} {Y₂ : M.Ty (M.ext Γ X₂)}
    (eY : Y₁ = M.castExt eX ≫ Y₂) {x₁ : M.Tm Γ X₁} {x₂ : M.Tm Γ X₂} (hx : x₁.val = x₂.val)
    {y₁ : M.Tm Γ (M.wkTy (M.sec x₁) Y₁)} {y₂ : M.Tm Γ (M.wkTy (M.sec x₂) Y₂)}
    (hy : y₁.val = y₂.val) :
    (ς.pair x₁ y₁).val = (ς.pair x₂ y₂).val := by
  subst eX
  rw [M.castExt_rfl, Category.id_comp] at eY
  subst eY
  cases Tm.ext hx; cases Tm.ext hy; rfl

lemma sigma_pairProd_val_congr (ς : M.SigmaStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {x₁ : M.Tm Γ X₁} {x₂ : M.Tm Γ X₂} (hx : x₁.val = x₂.val)
    {y₁ : M.Tm Γ Y₁} {y₂ : M.Tm Γ Y₂} (hy : y₁.val = y₂.val) :
    (ς.pairProd x₁ y₁).val = (ς.pairProd x₂ y₂).val := by
  subst eX; subst eY; cases Tm.ext hx; cases Tm.ext hy; rfl

lemma sigma_pairProd_wk_val (ς : M.SigmaStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {X Y : M.Ty Γ} (x : M.Tm Γ X) (y : M.Tm Γ Y) :
    σ ≫ (ς.pairProd x y).val = (ς.pairProd (x.wk σ) (y.wk σ)).val := by
  rw [ς.pairProd_def, ς.pairProd_def, ς.pair_wk_val]
  refine sigma_pair_val_congr ς rfl ?_ rfl rfl
  rw [M.castExt_rfl, Category.id_comp, M.wkTy_liftSub_proj]

lemma idIsEquiv_wk_val (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    σ ≫ (idIsEquiv π ς ι A).val = (idIsEquiv π ς ι (M.wkTy σ A)).val := by
  have hrefl : ∀ {B₁ B₂ : M.Ty (M.ext Δ (M.wkTy σ A))} (_eB : B₁ = B₂)
      {g₁ : M.Tm Δ (π.pi (M.wkTy σ A) B₁)} {g₂ : M.Tm Δ (π.pi (M.wkTy σ A) B₂)}
      (_eg : g₁.val = g₂.val), (reflHtpy π ι g₁).val = (reflHtpy π ι g₂).val := by
    intro B₁ B₂ eB g₁ g₂ eg; subst eB; cases Tm.ext eg; rfl
  refine (sigma_pairProd_wk_val ς σ _ _).trans ?_
  refine sigma_pairProd_val_congr ς
    ((secTy_wk π ς ι σ (π.idFunc A)).trans (by rw [π.idFunc_wk]))
    ((retrTy_wk π ς ι σ (π.idFunc A)).trans (by rw [π.idFunc_wk]))
    ?_ ?_
  · refine (ς.pair_wk_val σ _ _).trans ?_
    refine sigma_pair_val_congr ς (π.arr_wk σ A A) ?_ (π.idFunc_wk_val σ A) ?_
    · change M.wkTy (M.liftSub σ _) _ = M.wkTy (M.castExt _) _
      rw [htpyArr_wk, htpyArr_wk]
      refine htpyArr_congr π ι (by simp) (by simp) ?_ ?_
      · dsimp
        rw [compFunc_wk_val, compFunc_wk_val]
        refine π.compFunc_val_congr (by simp) (by simp) (by simp) ?_ (by simp)
        dsimp; rw [M.liftSub_proj_assoc, π.idFunc_wk_val, M.castExt_proj_assoc]
      · dsimp; rw [π.idFunc_wk_val, π.idFunc_wk_val]
        exact π.idFunc_val_congr (by simp)
    · simp only [Tm.cast_val, Tm.wk_val, reflHtpy_wk_val]
      exact hrefl (M.wkTy_liftSub_proj σ A A) (π.idFunc_wk_val σ A)
  · refine (ς.pair_wk_val σ _ _).trans ?_
    refine sigma_pair_val_congr ς (π.arr_wk σ A A) ?_ (π.idFunc_wk_val σ A) ?_
    · change M.wkTy (M.liftSub σ _) _ = M.wkTy (M.castExt _) _
      rw [htpyArr_wk, htpyArr_wk]
      refine htpyArr_congr π ι (by simp) (by simp) ?_ ?_
      · dsimp
        rw [compFunc_wk_val, compFunc_wk_val]
        refine π.compFunc_val_congr (by simp) (by simp) (by simp) (by simp) ?_
        dsimp; rw [M.liftSub_proj_assoc, π.idFunc_wk_val, M.castExt_proj_assoc]
      · dsimp; rw [π.idFunc_wk_val, π.idFunc_wk_val]
        exact π.idFunc_val_congr (by simp)
    · simp only [Tm.cast_val, Tm.wk_val, reflHtpy_wk_val]
      exact hrefl (M.wkTy_liftSub_proj σ A A) (π.idFunc_wk_val σ A)

lemma idEquiv_wk_val (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    σ ≫ (idEquiv π ς ι A).val = (idEquiv π ς ι (M.wkTy σ A)).val := by
  unfold idEquiv
  rw [ς.pair_wk_val]
  refine sigma_pair_val_congr ς (π.arr_wk σ A A) ?_ (π.idFunc_wk_val σ A) ?_
  · change M.wkTy (M.liftSub σ (π.arr A A)) _ = M.wkTy (M.castExt (π.arr_wk σ A A)) _
    rw [isEquivTy_wk, isEquivTy_wk]
    exact isEquivTy_congr π ς ι (by simp) (by simp) (by simp)
  · simp only [Tm.cast_val, Tm.wk_val, idIsEquiv_wk_val]

/-- Internal contractibility type `isContr(A) := Σ (a : A), Π (x : A), a =_A x`. -/
@[expose]
def isContrTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Ty Γ :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  ς.sigma A (π.pi (M.wkTy pA A)
    (ι.idTy (M.wkTy pAA (M.wkTy pA A)) ((M.var Γ A).wk pAA) (M.var (M.ext Γ A) (M.wkTy pA A))))

/-- Homotopy fiber `fib_f(b) := Σ (a : A), f(a) =_B b` of `f : A → B` over `b : B`. -/
@[expose]
def fiberTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (b : M.Tm Γ B) : M.Ty Γ :=
  ς.sigma A (ι.idTy (M.wkTy (M.proj Γ A) B) (π.app f) (b.wk (M.proj Γ A)))

/-- Contractible map predicate `isContrMap(f) := Π (b : B), isContr(fib_f(b))`. -/
@[expose]
def isContrMapTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pB := M.proj Γ B
  π.pi B (isContrTy π ς ι (fiberTy π ς ι ((f.wk pB).cast (π.arr_wk pB A B)) (M.var Γ B)))

/-- Proposition predicate `isProp(A) := Π (x y : A), isContr(x =_A y)`. -/
@[expose]
def isPropTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Ty Γ :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  π.pi A (π.pi (M.wkTy pA A)
    (isContrTy π ς ι
      (ι.idTy (M.wkTy pAA (M.wkTy pA A))
        ((M.var Γ A).wk pAA) (M.var (M.ext Γ A) (M.wkTy pA A)))))

/-- Set (0-type) predicate `isSet(A) := Π (x y : A), isProp(x =_A y)`. -/
@[expose]
def isSetTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) : M.Ty Γ :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  π.pi A (π.pi (M.wkTy pA A)
    (isPropTy π ς ι
      (ι.idTy (M.wkTy pAA (M.wkTy pA A))
        ((M.var Γ A).wk pAA) (M.var (M.ext Γ A) (M.wkTy pA A)))))

/-- Embedding predicate `isEmb(f) := Π (x y : A), isEquiv(ap_f : (x =_A y) → (f x =_B f y))`. -/
@[expose]
def isEmbTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  let Δ₂ := M.ext (M.ext Γ A) (M.wkTy pA A)
  let σ : Δ₂ ⟶ Γ := pAA ≫ pA
  let fWk : M.Tm Δ₂ (π.arr (M.wkTy σ A) (M.wkTy σ B)) := (f.wk σ).cast (π.arr_wk σ A B)
  let xVar : M.Tm Δ₂ (M.wkTy σ A) := ((M.var Γ A).wk pAA).cast (Category.assoc _ _ _).symm
  let yVar : M.Tm Δ₂ (M.wkTy σ A) :=
    (M.var (M.ext Γ A) (M.wkTy pA A)).cast (Category.assoc _ _ _).symm
  π.pi A (π.pi (M.wkTy pA A) (isEquivTy π ς ι (apFunc π ι fWk xVar yVar)))

/-- Pointwise evaluation `htpyEqAp p : M.Tm Γ (htpyPi π ι f g)` of an identification
`p : f =_{Π A B} g` of dependent functions. -/
@[expose]
def htpyEqAp (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {f g : M.Tm Γ (π.pi A B)}
    (p : M.Tm Γ (ι.idTy (π.pi A B) f g)) : M.Tm Γ (htpyPi π ι f g) :=
  let P := π.pi A B
  let pP := M.proj Γ P
  let fam : M.Ty (M.ext Γ P) :=
    htpyPi π ι ((f.wk pP).cast (π.pi_wk pP A B))
      ((M.var Γ P).cast (π.pi_wk pP A B))
  have hsec : ∀ h : M.Tm Γ P, M.wkTy (M.sec h) fam = htpyPi π ι f h := fun h ↦ by
    dsimp [fam]
    rw [htpyPi_wk]
    refine htpyPi_congr π ι (M.wkTy_sec_proj h A) ?_ ?_ ?_
    · change M.liftSub (M.sec h) (M.wkTy pP A) ≫ M.liftSub pP A ≫ B = M.castExt _ ≫ B
      rw [← Category.assoc]
      refine congrArg (· ≫ B) (M.ext_hom ?_ ?_) <;> (dsimp [pP]; simp)
    · dsimp; rw [M.sec_proj_assoc]
    · simp
  (transportFam ι fam p ((reflHtpy π ι f).cast (hsec f).symm)).cast (hsec g)

@[simp, grind =]
lemma htpyEqAp_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    htpyEqAp π ι (ι.refl f) = reflHtpy π ι f := by
  ext1
  simp [htpyEqAp]

/-- Canonical identification-to-homotopy map `htpyEq : (f =_{Π A B} g) → (f ~ g)`. -/
@[expose]
def htpyEq (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) :
    M.Tm Γ (π.arr (ι.idTy (π.pi A B) f g) (htpyPi π ι f g)) :=
  let I := ι.idTy (π.pi A B) f g
  let pI := M.proj Γ I
  let fWk := (f.wk pI).cast (π.pi_wk pI A B)
  let gWk := (g.wk pI).cast (π.pi_wk pI A B)
  have hId : M.wkTy pI I = ι.idTy (π.pi (M.wkTy pI A) (M.wkTy (M.liftSub pI A) B)) fWk gWk := by
    dsimp [I]
    rw [ι.idTy_wk]
    exact ι.idTy_congr (π.pi_wk pI A B) rfl rfl
  let pVar := (M.var Γ I).cast hId
  π.lamArr I ((htpyEqAp π ι pVar).cast (htpyPi_wk π ι pI f g).symm)

/-- Function extensionality predicate on `(M, π, ς, ι)`: for every dependent function space
`π.pi A B` and every pair `f, g`, `htpyEq f g` is internally an equivalence. -/
@[expose]
def HasFunExt (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure) : Prop :=
  ∀ {Γ : Jᵒᵖ ⥤ Type w} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) (f g : M.Tm Γ (π.pi A B)),
    Nonempty (M.Tm Γ (isEquivTy π ς ι (htpyEq π ι f g)))

end HoTTCore

section CumulativeLift

variable {J : Type v₁} [Category.{v₂} J]

/-- A cumulative universe inclusion between presheaf natural models `M₀` and `M₁`, consisting of a
cartesian morphism `(liftTmMor, liftTyMor)` between typing projections together with a universe
object `uPt : ptPsh J ⟶ M₁.tyObj` whose terms in context `Γ` classify `M₀`-types naturally in
`Γ`. -/
structure CumulativeLift (M₀ M₁ : NaturalCwF.{w, v₁, v₂} J) where
  /-- Inclusion of `M₀`-types into `M₁`-types. -/
  liftTyMor : M₀.tyObj ⟶ M₁.tyObj
  /-- Inclusion of `M₀`-terms into `M₁`-terms. -/
  liftTmMor : M₀.tmObj ⟶ M₁.tmObj
  /-- The typing projections of `M₀` and `M₁` form a pullback square, ensuring that lifting a type
  from `M₀` to `M₁` preserves its fibers of terms up to canonical bijection. -/
  isPullback_lift : IsPullback liftTmMor M₀.tp M₁.tp liftTyMor
  /-- Global universe type constant `U₀ : 1 ⟶ M₁.tyObj`. -/
  uPt : ptPsh.{w} J ⟶ M₁.tyObj
  /-- Classification bijection between `M₀`-types in context `Γ` and `M₁`-terms of `U₀` in `Γ`. -/
  codeEquiv (Γ : Jᵒᵖ ⥤ Type w) : M₀.Ty Γ ≃ M₁.Tm Γ (toPtPsh Γ ≫ uPt)
  /-- Naturality of `codeEquiv` under context substitution `σ : Δ ⟶ Γ`. -/
  code_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M₀.Ty Γ) :
    σ ≫ (codeEquiv Γ A).val = (codeEquiv Δ (M₀.wkTy σ A)).val
  /-- Typing coherence between lifted `M₀`-terms and Tarski decoding of `U₀`-codes: for every
  universe code `c : M₁.Tm Γ (toPtPsh Γ ≫ uPt)` and every `M₀`-term `t` of the decoded type
  `(codeEquiv Γ).symm c`, the lifted morphism `t.val ≫ liftTmMor` projects under `M₁.tp` to
  `(codeEquiv Γ).symm c ≫ liftTyMor`. -/
  liftTm_tp_decode {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (toPtPsh Γ ≫ uPt))
      (t : M₀.Tm Γ ((codeEquiv Γ).symm c)) :
    (t.val ≫ liftTmMor) ≫ M₁.tp = (codeEquiv Γ).symm c ≫ liftTyMor

namespace CumulativeLift

variable {M₀ M₁ : NaturalCwF.{w, v₁, v₂} J} (L : CumulativeLift M₀ M₁)

/-- Lift an `M₀`-type `A : M₀.Ty Γ` into `M₁`. -/
abbrev liftTy {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) : M₁.Ty Γ :=
  A ≫ L.liftTyMor

lemma liftTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (A : M₀.Ty Γ) :
    M₁.wkTy σ (L.liftTy A) = L.liftTy (M₀.wkTy σ A) :=
  (Category.assoc σ A L.liftTyMor).symm

/-- Lift an `M₀`-term `t : M₀.Tm Γ A` to an `M₁`-term of `L.liftTy A`. -/
@[expose]
def liftTm {Γ : Jᵒᵖ ⥤ Type w} {A : M₀.Ty Γ} (t : M₀.Tm Γ A) : M₁.Tm Γ (L.liftTy A) where
  val := t.val ≫ L.liftTmMor
  over := by rw [Category.assoc, L.isPullback_lift.w, ← Category.assoc, t.over]

@[simp, grind =]
lemma liftTm_val {Γ : Jᵒᵖ ⥤ Type w} {A : M₀.Ty Γ} (t : M₀.Tm Γ A) :
    (L.liftTm t).val = t.val ≫ L.liftTmMor :=
  rfl

lemma liftTm_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {A : M₀.Ty Γ} (t : M₀.Tm Γ A) :
    ((L.liftTm t).wk σ).cast (L.liftTy_wk σ A) = L.liftTm (t.wk σ) := by
  ext1
  exact (Category.assoc σ t.val L.liftTmMor).symm

/-- Canonical bijection `M₀.Tm Γ A ≃ M₁.Tm Γ (L.liftTy A)` induced by `L.isPullback_lift`. -/
@[expose]
noncomputable def liftTmEquiv (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    M₀.Tm Γ A ≃ M₁.Tm Γ (L.liftTy A) where
  toFun := L.liftTm
  invFun t' :=
    { val := L.isPullback_lift.lift t'.val A t'.over
      over := L.isPullback_lift.lift_snd t'.val A t'.over }
  left_inv t := by
    ext1
    refine L.isPullback_lift.hom_ext ?_ ?_
    · rw [L.isPullback_lift.lift_fst]; rfl
    · rw [L.isPullback_lift.lift_snd, t.over]
  right_inv t' := by
    ext1
    exact L.isPullback_lift.lift_fst t'.val A t'.over

/-- Forward context isomorphism morphism `M₀.ext Γ A ⟶ M₁.ext Γ (L.liftTy A)`. -/
@[expose]
def liftExtTo (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    M₀.ext Γ A ⟶ M₁.ext Γ (L.liftTy A) :=
  M₁.cons (M₀.proj Γ A) ((L.liftTm (M₀.var Γ A)).cast (L.liftTy_wk _ A).symm)

/-- Inverse context isomorphism morphism `M₁.ext Γ (L.liftTy A) ⟶ M₀.ext Γ A`. -/
@[expose]
noncomputable def liftExtFrom (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    M₁.ext Γ (L.liftTy A) ⟶ M₀.ext Γ A :=
  M₀.cons (M₁.proj Γ (L.liftTy A))
    ((L.liftTmEquiv _ _).symm ((M₁.var Γ (L.liftTy A)).cast (L.liftTy_wk _ A)))

@[reassoc (attr := simp), grind =]
lemma liftExtTo_proj (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    L.liftExtTo Γ A ≫ M₁.proj Γ (L.liftTy A) = M₀.proj Γ A :=
  M₁.proj_cons _ _

@[reassoc (attr := simp), grind =]
lemma liftExtFrom_proj (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    L.liftExtFrom Γ A ≫ M₀.proj Γ A = M₁.proj Γ (L.liftTy A) :=
  M₀.proj_cons _ _

/-- Canonical isomorphism `M₀.ext Γ A ≅ M₁.ext Γ (L.liftTy A)` over `Γ`. -/
@[expose]
noncomputable def liftExtIso (Γ : Jᵒᵖ ⥤ Type w) (A : M₀.Ty Γ) :
    M₀.ext Γ A ≅ M₁.ext Γ (L.liftTy A) where
  hom := L.liftExtTo Γ A
  inv := L.liftExtFrom Γ A
  hom_inv_id := by
    refine M₀.ext_hom ?_ ?_
    · simp [liftExtTo, liftExtFrom]
    · dsimp [liftExtTo, liftExtFrom, liftTmEquiv]
      rw [Category.assoc, M₀.var_cons_val, Category.id_comp]
      refine L.isPullback_lift.hom_ext ?_ ?_
      · rw [Category.assoc, L.isPullback_lift.lift_fst]
        simp [liftTm_val]
      · rw [Category.assoc, L.isPullback_lift.lift_snd, M₁.proj_cons_assoc,
          (M₀.var Γ A).over]
  inv_hom_id := by
    refine M₁.ext_hom ?_ ?_
    · simp [liftExtTo, liftExtFrom]
    · dsimp [liftExtTo, liftExtFrom, liftTmEquiv]
      rw [Category.assoc, M₁.var_cons_val, liftTm_val, ← Category.assoc, M₀.var_cons_val,
        L.isPullback_lift.lift_fst, Category.id_comp]

/-- Semantic universe type `U₀ : M₁.Ty Γ` in context `Γ`. -/
abbrev univTy (Γ : Jᵒᵖ ⥤ Type w) : M₁.Ty Γ :=
  toPtPsh Γ ≫ L.uPt

@[simp, grind =]
lemma univTy_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) :
    M₁.wkTy σ (L.univTy Γ) = L.univTy Δ := by
  change σ ≫ toPtPsh Γ ≫ L.uPt = toPtPsh Δ ≫ L.uPt
  rw [← Category.assoc, comp_toPtPsh]

/-- Code `code A : M₁.Tm Γ (L.univTy Γ)` of an `M₀`-type `A : M₀.Ty Γ`. -/
@[expose]
def code {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) : M₁.Tm Γ (L.univTy Γ) :=
  L.codeEquiv Γ A

/-- Decode `decode c : M₀.Ty Γ` of a universe code `c : M₁.Tm Γ (L.univTy Γ)`. -/
@[expose]
def decode {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ)) : M₀.Ty Γ :=
  (L.codeEquiv Γ).symm c

@[simp, grind =]
lemma decode_code {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) : L.decode (L.code A) = A :=
  (L.codeEquiv Γ).symm_apply_apply A

@[simp, grind =]
lemma code_decode {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ)) : L.code (L.decode c) = c :=
  (L.codeEquiv Γ).apply_symm_apply c

lemma decode_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (c : M₁.Tm Γ (L.univTy Γ)) :
    M₀.wkTy σ (L.decode c) = L.decode ((c.wk σ).cast (L.univTy_wk σ)) := by
  refine (L.codeEquiv Δ).injective ?_
  ext1
  change (L.codeEquiv Δ (M₀.wkTy σ (L.decode c))).val =
    (L.code (L.decode ((c.wk σ).cast (L.univTy_wk σ)))).val
  rw [L.code_decode, ← L.code_wk_val σ (L.decode c)]
  change σ ≫ (L.code (L.decode c)).val = σ ≫ c.val
  rw [L.code_decode]

/-- Semantic type `el c : M₁.Ty Γ` classified by a universe code `c : M₁.Tm Γ (L.univTy Γ)`. -/
@[expose]
def el {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ)) : M₁.Ty Γ :=
  L.liftTy (L.decode c)

@[simp, grind =]
lemma el_code {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) : L.el (L.code A) = L.liftTy A := by
  simp [el]

lemma el_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) (c : M₁.Tm Γ (L.univTy Γ)) :
    M₁.wkTy σ (L.el c) = L.el ((c.wk σ).cast (L.univTy_wk σ)) := by
  dsimp [el]
  rw [L.liftTy_wk, L.decode_wk]

/-- Canonical bijection between `M₀`-type families `M₀.Ty (M₀.ext Γ X)` over `X` and internal
`M₁`-type-family codes `M₁.Tm Γ (π₁.arr (L.liftTy X) (L.univTy Γ))`. -/
@[expose]
noncomputable def famCodeEquiv (π₁ : M₁.PiStructure) (Γ : Jᵒᵖ ⥤ Type w) (X : M₀.Ty Γ) :
    M₀.Ty (M₀.ext Γ X) ≃ M₁.Tm Γ (π₁.arr (L.liftTy X) (L.univTy Γ)) :=
  { toFun := fun B ↦
      π₁.lamArr (L.liftTy X)
        ((L.code (M₀.wkTy (L.liftExtFrom Γ X) B)).cast (L.univTy_wk _).symm)
    invFun := fun P ↦
      M₀.wkTy (L.liftExtTo Γ X) (L.decode ((π₁.app P).cast (L.univTy_wk _)))
    left_inv := fun B ↦ by
      dsimp only
      rw [π₁.app_lamArr, Tm.cast_cast, Tm.cast_rfl, L.decode_code]
      have hiso : L.liftExtTo Γ X ≫ L.liftExtFrom Γ X = 𝟙 (M₀.ext Γ X) :=
        (L.liftExtIso Γ X).hom_inv_id
      change L.liftExtTo Γ X ≫ L.liftExtFrom Γ X ≫ B = B
      rw [← Category.assoc, hiso, Category.id_comp]
    right_inv := fun P ↦ by
      refine (π₁.equiv (L.liftTy X) (M₁.wkTy (M₁.proj Γ (L.liftTy X)) (L.univTy Γ))).injective ?_
      change π₁.app (π₁.lam _) = π₁.app P
      rw [π₁.app_lam]
      ext1
      rw [Tm.cast_val]
      have hiso : L.liftExtFrom Γ X ≫ L.liftExtTo Γ X = 𝟙 (M₁.ext Γ (L.liftTy X)) :=
        (L.liftExtIso Γ X).inv_hom_id
      have h : M₀.wkTy (L.liftExtFrom Γ X)
          (M₀.wkTy (L.liftExtTo Γ X) (L.decode ((π₁.app P).cast (L.univTy_wk _)))) =
          L.decode ((π₁.app P).cast (L.univTy_wk _)) := by
        change L.liftExtFrom Γ X ≫ L.liftExtTo Γ X ≫ _ = _
        rw [← Category.assoc, hiso, Category.id_comp]
      rw [h, L.code_decode, Tm.cast_val] }

/-- Pointwise evaluation `idToEquivAp : M₁.Tm Γ (equivTy (el c₁) (el c₂))` of an identification
`p : c₁ =_{U₀} c₂` of universe codes. -/
@[expose]
def idToEquivAp (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {c₁ c₂ : M₁.Tm Γ (L.univTy Γ)}
    (p : M₁.Tm Γ (ι₁.idTy (L.univTy Γ) c₁ c₂)) :
    M₁.Tm Γ (equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el c₂)) :=
  let U := L.univTy Γ
  let pU := M₁.proj Γ U
  let fam : M₁.Ty (M₁.ext Γ U) :=
    equivTy π₁ ς₁ ι₁ (M₁.wkTy pU (L.el c₁)) (L.el ((M₁.var Γ U).cast (L.univTy_wk pU)))
  have hsec : ∀ y : M₁.Tm Γ U, M₁.wkTy (M₁.sec y) fam = equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el y) :=
    fun y ↦ by
      dsimp [fam]
      rw [equivTy_wk, M₁.wkTy_sec_proj, L.el_wk]
      have hy : (((M₁.var Γ U).cast (L.univTy_wk pU)).wk (M₁.sec y)).cast
          (L.univTy_wk (M₁.sec y)) = y :=
        Tm.ext (M₁.sec_var_val y)
      rw [hy]
  (transportFam ι₁ fam p ((idEquiv π₁ ς₁ ι₁ (L.el c₁)).cast (hsec c₁).symm)).cast (hsec c₂)

@[simp, grind =]
lemma idToEquivAp_refl (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ)) :
    L.idToEquivAp π₁ ς₁ ι₁ (ι₁.refl c) = idEquiv π₁ ς₁ ι₁ (L.el c) := by
  ext1
  simp [idToEquivAp]

/-- Canonical map `idToEquiv : (c₁ =_{U₀} c₂) → (el c₁ ≃ el c₂)` sending `refl c₁` to
`idEquiv (el c₁)`. -/
@[expose]
def idToEquiv (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (c₁ c₂ : M₁.Tm Γ (L.univTy Γ)) :
    M₁.Tm Γ (π₁.arr (ι₁.idTy (L.univTy Γ) c₁ c₂) (equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el c₂))) :=
  let I := ι₁.idTy (L.univTy Γ) c₁ c₂
  let pI := M₁.proj Γ I
  let c₁Wk := (c₁.wk pI).cast (L.univTy_wk pI)
  let c₂Wk := (c₂.wk pI).cast (L.univTy_wk pI)
  have hId : M₁.wkTy pI I = ι₁.idTy (L.univTy (M₁.ext Γ I)) c₁Wk c₂Wk := by
    dsimp [I]
    rw [ι₁.idTy_wk]
    exact ι₁.idTy_congr (L.univTy_wk pI) rfl rfl
  let pVar := (M₁.var Γ I).cast hId
  have hcod : equivTy π₁ ς₁ ι₁ (L.el c₁Wk) (L.el c₂Wk) =
      M₁.wkTy pI (equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el c₂)) := by
    rw [equivTy_wk, L.el_wk, L.el_wk]
  π₁.lamArr I ((L.idToEquivAp π₁ ς₁ ι₁ pVar).cast hcod)

@[simp, grind =]
lemma appArr_idToEquiv_refl (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ)) :
    π₁.appArr (L.idToEquiv π₁ ς₁ ι₁ c c) (ι₁.refl c) = idEquiv π₁ ς₁ ι₁ (L.el c) := by
  ext1
  rw [idToEquiv, π₁.appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.cast_val]
  dsimp [idToEquivAp]
  rw [transportFam_wk_val]
  let I := ι₁.idTy (L.univTy Γ) c c
  let pI := M₁.proj Γ I
  let cWk := (c.wk pI).cast (L.univTy_wk pI)
  have hId : M₁.wkTy pI I = ι₁.idTy (L.univTy (M₁.ext Γ I)) cWk cWk := by
    dsimp [I]; rw [ι₁.idTy_wk]; exact ι₁.idTy_congr (L.univTy_wk pI) rfl rfl
  have hrefl : (((M₁.var Γ I).cast hId).wk (M₁.sec (ι₁.refl c))).cast
      (ι₁.idTy_wk (M₁.sec (ι₁.refl c)) (L.univTy (M₁.ext Γ I)) cWk cWk) =
      ι₁.refl (cWk.wk (M₁.sec (ι₁.refl c))) := by
    ext1
    rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M₁.sec_var_val]
    exact (refl_val_congr ι₁.toIdFormation (L.univTy_wk (M₁.sec (ι₁.refl c)))
      (by dsimp [cWk]; rw [M₁.sec_proj_assoc])).symm
  rw [hrefl, transportFam_refl, Tm.cast_val, Tm.wk_val, Tm.cast_val, idEquiv_wk_val]
  have hel : M₁.wkTy (M₁.sec (ι₁.refl c)) (L.el cWk) = L.el c := by
    rw [L.el_wk]
    rfl
  exact congrArg (fun X ↦ (idEquiv π₁ ς₁ ι₁ X).val) hel

/-- Voevodsky's Univalence predicate on a cumulative lift `L : CumulativeLift M₀ M₁`: for every
context `Γ` and every pair of universe codes `c₁, c₂ : M₁.Tm Γ (L.univTy Γ)`, `idToEquiv c₁ c₂` is
internally an equivalence in `M₁`. -/
@[expose]
def IsUnivalent (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure) : Prop :=
  ∀ {Γ : Jᵒᵖ ⥤ Type w} (c₁ c₂ : M₁.Tm Γ (L.univTy Γ)),
    Nonempty (M₁.Tm Γ (isEquivTy π₁ ς₁ ι₁ (L.idToEquiv π₁ ς₁ ι₁ c₁ c₂)))

end CumulativeLift

/-- Strict compatibility of `Π`, `Σ`, and `Id` connectives across a cumulative lift
`L : CumulativeLift M₀ M₁`. -/
structure CumulativeConnectives {M₀ M₁ : NaturalCwF.{w, v₁, v₂} J}
    (L : CumulativeLift M₀ M₁)
    (π₀ : M₀.PiStructure) (ς₀ : M₀.SigmaStructure) (ι₀ : M₀.IdStructure)
    (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure) : Prop where
  /-- `L.liftTy` commutes strictly with `Π`-formation. -/
  liftTy_pi {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) (B : M₀.Ty (M₀.ext Γ A)) :
    L.liftTy (π₀.pi A B) = π₁.pi (L.liftTy A) (M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy B))
  /-- `L.liftTy` commutes strictly with `Σ`-formation. -/
  liftTy_sigma {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) (B : M₀.Ty (M₀.ext Γ A)) :
    L.liftTy (ς₀.sigma A B) = ς₁.sigma (L.liftTy A) (M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy B))
  /-- `L.liftTy` commutes strictly with identity types. -/
  liftTy_idTy {Γ : Jᵒᵖ ⥤ Type w} (A : M₀.Ty Γ) (a b : M₀.Tm Γ A) :
    L.liftTy (ι₀.idTy A a b) = ι₁.idTy (L.liftTy A) (L.liftTm a) (L.liftTm b)

end CumulativeLift

end NaturalCwF

end PaperLib.CategoryTheory
