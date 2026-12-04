module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.UnivalentUniverse

/-!
# Homotopy Pushouts, Locality, and Set-Level Countermodel to Univalence on Natural Models

This module formulates homotopy pushout structures (colimiting cocones with internal universal
property), map-family locality predicates, and cumulative preservation of base and colimit type
formers on presheaf natural models. In addition, it constructs the concrete set-level presheaf
natural model `discreteNaturalModel` over `Discrete PUnit`, equips it with `Π`, `Σ`, `Id`,
quotient pushouts, and a cumulative universe lift `discreteCumulativeLift`, and proves under
standard Lean axioms that UIP refutes Voevodsky's univalence
(`not_isUnivalent_discreteCumulativeLift`).

## Main declarations

* `PaperLib.CategoryTheory.NaturalCwF.involIsEquiv`,
  `PaperLib.CategoryTheory.NaturalCwF.involEquiv`: every self-inverse internal endomorphism
  `f : A → A` (`f ∘ f = id_A`) is an internal equivalence.
* `PaperLib.CategoryTheory.NaturalCwF.whiskerLeftHtpy`,
  `PaperLib.CategoryTheory.NaturalCwF.coconeTy`, `PaperLib.CategoryTheory.NaturalCwF.mkCocone`,
  `PaperLib.CategoryTheory.NaturalCwF.coconeMap`: internal cocones on spans and postcomposition
  cocone maps.
* `PaperLib.CategoryTheory.NaturalCwF.HomotopyPushoutFormation`,
  `PaperLib.CategoryTheory.NaturalCwF.HomotopyPushoutStructure`: homotopy pushout formation,
  constructors (`inl`, `inr`, `glue`), and internal universal property.
* `PaperLib.CategoryTheory.NaturalCwF.isMapLocalTy`,
  `PaperLib.CategoryTheory.NaturalCwF.isFamLocalTy`: internal orthogonality / locality predicates
  with respect to maps and indexed families of maps.
* `PaperLib.CategoryTheory.NaturalCwF.CumulativeBaseConnectives`: strict cumulative lift
  compatibility for `𝟎`, `𝟏`, `𝟐`, `+`, `ℕ`, and homotopy pushouts.
* `PaperLib.CategoryTheory.NaturalCwF.discreteNaturalModel`,
  `PaperLib.CategoryTheory.NaturalCwF.discreteSmallNaturalModel`,
  `PaperLib.CategoryTheory.NaturalCwF.discreteHomotopyPushoutStructure`,
  `PaperLib.CategoryTheory.NaturalCwF.discreteCumulativeLift`,
  `PaperLib.CategoryTheory.NaturalCwF.not_isUnivalent_discreteCumulativeLift`: set-level natural
  model, quotient pushouts, cumulative lift, and refutation of Voevodsky univalence under UIP.

## References

* P. LeFanu Lumsdaine and M. Shulman, *Semantics of higher inductive types* (2019),
  doi:10.1017/s030500411900015x.
* S. Awodey, *Natural models of homotopy type theory* (2018), doi:10.1017/s0960129516000268.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe u v w v₁ v₂

namespace NaturalCwF

section PushoutAndLocality

variable {J : Type v₁} [Category.{v₂} J] {M : NaturalCwF.{w, v₁, v₂} J}

@[simp, grind =]
lemma PiStructure.compFunc_wk (π : M.PiStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {A B C : M.Ty Γ} (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) :
    ((π.compFunc g f).wk σ).cast (π.arr_wk σ A C) =
      π.compFunc ((g.wk σ).cast (π.arr_wk σ B C)) ((f.wk σ).cast (π.arr_wk σ A B)) :=
  Tm.ext (compFunc_wk_val π σ g f)

lemma PiStructure.appArr_wk_var (π : M.PiStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) :
    π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A) = π.app f := by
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

@[simp, grind =]
lemma PiStructure.compFunc_assoc (π : M.PiStructure) {Γ : Jᵒᵖ ⥤ Type w} {A B C D : M.Ty Γ}
    (h : M.Tm Γ (π.arr C D)) (g : M.Tm Γ (π.arr B C)) (f : M.Tm Γ (π.arr A B)) :
    π.compFunc (π.compFunc h g) f = π.compFunc h (π.compFunc g f) := by
  have hext : ∀ u v : M.Tm Γ (π.arr A D),
      π.appArr ((u.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A D)) (M.var Γ A) =
      π.appArr ((v.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A D)) (M.var Γ A) → u = v := by
    intro u v huv; rw [π.appArr_wk_var, π.appArr_wk_var] at huv
    exact (π.equiv A (M.wkTy (M.proj Γ A) D)).injective huv
  apply hext; simp only [π.compFunc_wk, π.appArr_compFunc]

lemma SigmaStructure.fstProd_val_congr (ς : M.SigmaStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {p₁ : M.Tm Γ (ς.prod X₁ Y₁)} {p₂ : M.Tm Γ (ς.prod X₂ Y₂)} (hp : p₁.val = p₂.val) :
    (ς.fstProd p₁).val = (ς.fstProd p₂).val := by subst eX; subst eY; cases Tm.ext hp; rfl

lemma SigmaStructure.sndProd_val_congr (ς : M.SigmaStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {p₁ : M.Tm Γ (ς.prod X₁ Y₁)} {p₂ : M.Tm Γ (ς.prod X₂ Y₂)} (hp : p₁.val = p₂.val) :
    (ς.sndProd p₁).val = (ς.sndProd p₂).val := by subst eX; subst eY; cases Tm.ext hp; rfl

lemma SigmaStructure.fstProd_wk_val (ς : M.SigmaStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {X Y : M.Ty Γ} (p : M.Tm Γ (ς.prod X Y)) :
    σ ≫ (ς.fstProd p).val = (ς.fstProd ((p.wk σ).cast (ς.prod_wk σ X Y))).val := by
  refine (ς.fst_wk_val σ X (M.wkTy (M.proj Γ X) Y) p).trans ?_
  have hcongr : ∀ {B₁ B₂ : M.Ty (M.ext Δ (M.wkTy σ X))} (_ : B₁ = B₂)
      {q₁ : M.Tm Δ (ς.sigma (M.wkTy σ X) B₁)} {q₂ : M.Tm Δ (ς.sigma (M.wkTy σ X) B₂)}
      (_ : q₁.val = q₂.val), (ς.fst q₁).val = (ς.fst q₂).val := by
    rintro _ _ rfl q₁ q₂ hq; cases Tm.ext hq; rfl
  exact hcongr (M.wkTy_liftSub_proj σ X Y) rfl

lemma SigmaStructure.sndProd_wk_val (ς : M.SigmaStructure) {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ)
    {X Y : M.Ty Γ} (p : M.Tm Γ (ς.prod X Y)) :
    σ ≫ (ς.sndProd p).val = (ς.sndProd ((p.wk σ).cast (ς.prod_wk σ X Y))).val := by
  refine (ς.snd_wk_val σ X (M.wkTy (M.proj Γ X) Y) p).trans ?_
  have hcongr : ∀ {B₁ B₂ : M.Ty (M.ext Δ (M.wkTy σ X))} (_ : B₁ = B₂)
      {q₁ : M.Tm Δ (ς.sigma (M.wkTy σ X) B₁)} {q₂ : M.Tm Δ (ς.sigma (M.wkTy σ X) B₂)}
      (_ : q₁.val = q₂.val), (ς.snd q₁).val = (ς.snd q₂).val := by
    rintro _ _ rfl q₁ q₂ hq; cases Tm.ext hq; rfl
  exact hcongr (M.wkTy_liftSub_proj σ X Y) rfl

/-- Every self-inverse endomorphism `f : A → A` satisfying `f ∘ f = id_A` is internally
bi-invertible (`isEquiv(f)`). -/
@[expose] def involIsEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : M.Tm Γ (isEquivTy π ς ι f) :=
  let idA := π.idFunc A; let pAA := M.proj Γ (π.arr A A)
  have hsecEq : M.wkTy (M.sec f)
      (htpyArr π ι (π.compFunc ((f.wk pAA).cast (π.arr_wk pAA A A))
          ((M.var Γ (π.arr A A)).cast (π.arr_wk pAA A A))) (π.idFunc (M.wkTy pAA A))) =
      htpyArr π ι idA idA := by
    rw [htpyArr_wk]; refine htpyArr_congr π ι (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
      refine (π.compFunc_val_congr (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A)
        (M.wkTy_sec_proj f A) ?_ (by simp)).trans (congrArg Tm.val hinv)
      dsimp; rw [M.sec_proj_assoc]
    · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
      exact π.idFunc_val_congr (M.wkTy_sec_proj f A)
  have hretrEq : M.wkTy (M.sec f)
      (htpyArr π ι (π.compFunc ((M.var Γ (π.arr A A)).cast (π.arr_wk pAA A A))
          ((f.wk pAA).cast (π.arr_wk pAA A A))) (π.idFunc (M.wkTy pAA A))) =
      htpyArr π ι idA idA := by
    rw [htpyArr_wk]; refine htpyArr_congr π ι (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
      refine (π.compFunc_val_congr (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A)
        (M.wkTy_sec_proj f A) (by simp) ?_).trans (congrArg Tm.val hinv)
      dsimp; rw [M.sec_proj_assoc]
    · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
      exact π.idFunc_val_congr (M.wkTy_sec_proj f A)
  ς.pairProd (ς.pair f ((reflHtpy π ι idA).cast hsecEq.symm))
    (ς.pair f ((reflHtpy π ι idA).cast hretrEq.symm))

/-- Self-equivalence `(f, involIsEquiv f hinv) : A ≃ A` induced by an involution `f ∘ f = id_A`. -/
@[expose] def involEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : M.Tm Γ (equivTy π ς ι A A) :=
  have heq : M.wkTy (M.sec f)
      (isEquivTy π ς ι ((M.var Γ (π.arr A A)).cast (π.arr_wk (M.proj Γ (π.arr A A)) A A))) =
      isEquivTy π ς ι f := by
    rw [isEquivTy_wk]
    exact isEquivTy_congr π ς ι (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A) (by simp)
  ς.pair f ((involIsEquiv π ς ι f hinv).cast heq.symm)

@[simp, grind =]
lemma fst_involEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : ς.fst (involEquiv π ς ι f hinv) = f :=
  ς.fst_pair _ _

/-- Left whiskering `h · H : (h ∘ u) ~ (h ∘ v)` of a homotopy `H : u ~ v` by `h : X → Y`. -/
@[expose] def whiskerLeftHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : Jᵒᵖ ⥤ Type w}
    {S X Y : M.Ty Γ} (h : M.Tm Γ (π.arr X Y)) {u v : M.Tm Γ (π.arr S X)}
    (H : M.Tm Γ (htpyArr π ι u v)) : M.Tm Γ (htpyArr π ι (π.compFunc h u) (π.compFunc h v)) :=
  let pS := M.proj Γ S; let hWk := (h.wk pS).cast (π.arr_wk pS X Y)
  have happ : ∀ w : M.Tm Γ (π.arr S X), π.appArr hWk (π.app w) = π.app (π.compFunc h w) :=
    fun w ↦ by rw [π.app_compFunc, π.appArr_wk_var]
  have hty : ι.idTy (M.wkTy pS Y) (π.appArr hWk (π.app u)) (π.appArr hWk (π.app v)) =
      ι.idTy (M.wkTy pS Y) (π.app (π.compFunc h u)) (π.app (π.compFunc h v)) := by
    rw [happ u, happ v]
  π.lam ((apMap π ι hWk (π.app H)).cast hty)

/-- Internal type `cocone_S(X) := Σ (ij : (A → X) × (B → X)), (ij.1 ∘ f) ~ (ij.2 ∘ g)` of cocones
with vertex `X` on the span `(S, f : S → A, g : S → B)`. -/
@[expose] def coconeTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (X : M.Ty Γ) : M.Ty Γ :=
  let IJ := ς.prod (π.arr A X) (π.arr B X); let pIJ := M.proj Γ IJ
  let ijVar := (M.var Γ IJ).cast (ς.prod_wk pIJ (π.arr A X) (π.arr B X))
  let iVar := (ς.fstProd ijVar).cast (π.arr_wk pIJ A X)
  let jVar := (ς.sndProd ijVar).cast (π.arr_wk pIJ B X)
  let fWk := (f.wk pIJ).cast (π.arr_wk pIJ S A); let gWk := (g.wk pIJ).cast (π.arr_wk pIJ S B)
  ς.sigma IJ (htpyArr π ι (π.compFunc iVar fWk) (π.compFunc jVar gWk))

/-- Assemble a cocone `(i : A → X, j : B → X, H : i ∘ f ~ j ∘ g)` into a term of `coconeTy`. -/
@[expose] def mkCocone (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) : M.Tm Γ (coconeTy π ς ι f g X) :=
  let IJ := ς.prod (π.arr A X) (π.arr B X); let pIJ := M.proj Γ IJ; let ij := ς.pairProd i j
  let ijVar := (M.var Γ IJ).cast (ς.prod_wk pIJ (π.arr A X) (π.arr B X))
  let iVar := (ς.fstProd ijVar).cast (π.arr_wk pIJ A X)
  let jVar := (ς.sndProd ijVar).cast (π.arr_wk pIJ B X)
  let fWk := (f.wk pIJ).cast (π.arr_wk pIJ S A); let gWk := (g.wk pIJ).cast (π.arr_wk pIJ S B)
  have hsec : M.wkTy (M.sec ij) (htpyArr π ι (π.compFunc iVar fWk) (π.compFunc jVar gWk)) =
      htpyArr π ι (π.compFunc i f) (π.compFunc j g) := by
    rw [htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij X) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
      refine π.compFunc_val_congr (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij A)
        (M.wkTy_sec_proj ij X) ?_ ?_
      · refine (ς.fstProd_wk_val (M.sec ij) ijVar).trans ?_
        refine (ς.fstProd_val_congr (M.wkTy_sec_proj ij (π.arr A X))
          (M.wkTy_sec_proj ij (π.arr B X)) (p₂ := ij)
          (by dsimp [ijVar]; exact M.sec_var_val ij)).trans ?_
        exact congrArg Tm.val (ς.fstProd_pairProd i j)
      · dsimp [fWk]; rw [M.sec_proj_assoc]
    · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
      refine π.compFunc_val_congr (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij B)
        (M.wkTy_sec_proj ij X) ?_ ?_
      · refine (ς.sndProd_wk_val (M.sec ij) ijVar).trans ?_
        refine (ς.sndProd_val_congr (M.wkTy_sec_proj ij (π.arr A X))
          (M.wkTy_sec_proj ij (π.arr B X)) (p₂ := ij)
          (by dsimp [ijVar]; exact M.sec_var_val ij)).trans ?_
        exact congrArg Tm.val (ς.sndProd_pairProd i j)
      · dsimp [gWk]; rw [M.sec_proj_assoc]
  ς.pair ij (H.cast hsec.symm)

lemma coconeTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) (X : M.Ty Γ) :
    M.wkTy σ (coconeTy π ς ι f g X) = coconeTy π ς ι ((f.wk σ).cast (π.arr_wk σ S A))
      ((g.wk σ).cast (π.arr_wk σ S B)) (M.wkTy σ X) := by
  dsimp [coconeTy]; rw [ς.sigma_wk]
  have hIJ : M.wkTy σ (ς.prod (π.arr A X) (π.arr B X)) =
      ς.prod (π.arr (M.wkTy σ A) (M.wkTy σ X)) (π.arr (M.wkTy σ B) (M.wkTy σ X)) := by
    rw [ς.prod_wk, π.arr_wk, π.arr_wk]
  refine ς.sigma_congr hIJ ?_
  change M.wkTy (M.liftSub σ _) _ = M.wkTy (M.castExt hIJ) _
  rw [htpyArr_wk, htpyArr_wk]; refine htpyArr_congr π ι (by simp) (by simp) ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val, Tm.cast_val, Tm.wk_val, compFunc_wk_val]
    refine π.compFunc_val_congr (by simp) (by simp) (by simp) ?_
      (by dsimp; rw [M.liftSub_proj_assoc, M.castExt_proj_assoc])
    refine (ς.fstProd_wk_val (M.liftSub σ _) _).trans
      (Eq.trans ?_ (ς.fstProd_wk_val (M.castExt hIJ) _).symm)
    exact ς.fstProd_val_congr (by simp [π.arr_wk]) (by simp [π.arr_wk]) (by simp)
  · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val, Tm.cast_val, Tm.wk_val, compFunc_wk_val]
    refine π.compFunc_val_congr (by simp) (by simp) (by simp) ?_
      (by dsimp; rw [M.liftSub_proj_assoc, M.castExt_proj_assoc])
    refine (ς.sndProd_wk_val (M.liftSub σ _) _).trans
      (Eq.trans ?_ (ς.sndProd_wk_val (M.castExt hIJ) _).symm)
    exact ς.sndProd_val_congr (by simp [π.arr_wk]) (by simp [π.arr_wk]) (by simp)

/-- Postcomposition map `coconeMap : (X → Y) → cocone_S(Y)` sending `h : X → Y` to
`(h ∘ i, h ∘ j, h · H)`. -/
@[expose] def coconeMap (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) (Y : M.Ty Γ) :
    M.Tm Γ (π.arr (π.arr X Y) (coconeTy π ς ι f g Y)) :=
  let pXY := M.proj Γ (π.arr X Y)
  let hVar := (M.var Γ (π.arr X Y)).cast (π.arr_wk pXY X Y)
  let fWk := (f.wk pXY).cast (π.arr_wk pXY S A); let gWk := (g.wk pXY).cast (π.arr_wk pXY S B)
  let iWk := (i.wk pXY).cast (π.arr_wk pXY A X); let jWk := (j.wk pXY).cast (π.arr_wk pXY B X)
  have hHty : M.wkTy pXY (htpyArr π ι (π.compFunc i f) (π.compFunc j g)) =
      htpyArr π ι (π.compFunc iWk fWk) (π.compFunc jWk gWk) := by
    rw [htpyArr_wk, π.compFunc_wk, π.compFunc_wk]
  have hWhisker : htpyArr π ι (π.compFunc hVar (π.compFunc iWk fWk))
      (π.compFunc hVar (π.compFunc jWk gWk)) =
      htpyArr π ι (π.compFunc (π.compFunc hVar iWk) fWk)
        (π.compFunc (π.compFunc hVar jWk) gWk) := by rw [π.compFunc_assoc, π.compFunc_assoc]
  let body := mkCocone π ς ι fWk gWk (π.compFunc hVar iWk) (π.compFunc hVar jWk)
    ((whiskerLeftHtpy π ι hVar ((H.wk pXY).cast hHty)).cast hWhisker)
  π.lamArr (π.arr X Y) (body.cast (coconeTy_wk π ς ι pXY f g Y).symm)

/-- Formation and canonical cocone (`inl`, `inr`, `glue`) for homotopy pushouts on `M`. -/
structure HomotopyPushoutFormation (M : NaturalCwF.{w, v₁, v₂} J)
    (π : M.PiStructure) (ι : M.IdStructure) where
  /-- Homotopy pushout type `A ⊔^S B` of a span `(f : S → A, g : S → B)`. -/
  pushout {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) : M.Ty Γ
  /-- Substitution stability of `pushout`. -/
  pushout_wk {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.wkTy σ (pushout f g) =
      pushout ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))
  /-- Left cocone leg `inl : A → pushout f g`. -/
  inl {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (π.arr A (pushout f g))
  /-- Right cocone leg `inr : B → pushout f g`. -/
  inr {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (π.arr B (pushout f g))
  /-- Substitution stability of `inl`. -/
  inl_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    σ ≫ (inl f g).val =
      (inl ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val
  /-- Substitution stability of `inr`. -/
  inr_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    σ ≫ (inr f g).val =
      (inr ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val
  /-- Canonical homotopy `glue : (inl ∘ f) ~ (inr ∘ g)` witnessing commutation of the square. -/
  glue {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (htpyArr π ι (π.compFunc (inl f g) f) (π.compFunc (inr f g) g))
  /-- Substitution stability of `glue`. -/
  glue_wk_val {Δ Γ : Jᵒᵖ ⥤ Type w} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    σ ≫ (glue f g).val =
      (glue ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val

/-- Homotopy pushout structure on `M`: formation and canonical cocones satisfying the internal
universal property that `coconeMap (inl, inr, glue, Y)` is an equivalence for every `Y`. -/
structure HomotopyPushoutStructure (M : NaturalCwF.{w, v₁, v₂} J)
    (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    extends M.HomotopyPushoutFormation π ι where
  /-- Universal property of `pushout f g`: `coconeMap (inl f g) (inr f g) (glue f g) Y` is
  internally an equivalence for every target type `Y : M.Ty Γ`. -/
  isPushout {Γ : Jᵒᵖ ⥤ Type w} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) (Y : M.Ty Γ) :
    Nonempty (M.Tm Γ (isEquivTy π ς ι (coconeMap π ς ι f g (inl f g) (inr f g) (glue f g) Y)))

/-- Internal locality predicate `isLocal_f(X) := isEquiv(precomp(f, X))` asserting that `X` is
right orthogonal to a map `f : A → B`. -/
@[expose] def isMapLocalTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) : M.Ty Γ :=
  isEquivTy π ς ι (precompArr π f X)

/-- Internal locality predicate `Π (i : I), isEquiv(precomp(f_i, X))` with respect to an `I`-indexed
family of maps `f : M.Tm (M.ext Γ I) (π.arr A B)`. -/
@[expose] def isFamLocalTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : Jᵒᵖ ⥤ Type w} {I : M.Ty Γ} {A B : M.Ty (M.ext Γ I)}
    (f : M.Tm (M.ext Γ I) (π.arr A B)) (X : M.Ty Γ) : M.Ty Γ :=
  π.pi I (isMapLocalTy π ς ι f (M.wkTy (M.proj Γ I) X))

/-- Cumulative `Π`-compatibility implies strict cumulative compatibility on non-dependent function
types `A → B`. -/
lemma CumulativeConnectives.liftTy_arr {M₀ M₁ : NaturalCwF.{w, v₁, v₂} J}
    {L : CumulativeLift M₀ M₁}
    {π₀ : M₀.PiStructure} {ς₀ : M₀.SigmaStructure} {ι₀ : M₀.IdStructure}
    {π₁ : M₁.PiStructure} {ς₁ : M₁.SigmaStructure} {ι₁ : M₁.IdStructure}
    (hc : CumulativeConnectives L π₀ ς₀ ι₀ π₁ ς₁ ι₁) {Γ : Jᵒᵖ ⥤ Type w} (S A : M₀.Ty Γ) :
    L.liftTy (π₀.arr S A) = π₁.arr (L.liftTy S) (L.liftTy A) := by
  rw [PiStructure.arr_def, PiStructure.arr_def, hc.liftTy_pi]
  congr 1

/-- Strict cumulative compatibility of `L : CumulativeLift M₀ M₁` with base inductive types (`𝟎`,
`𝟏`, `𝟐`, `+`, `ℕ`) and homotopy pushouts. -/
structure CumulativeBaseConnectives {M₀ M₁ : NaturalCwF.{w, v₁, v₂} J}
    (L : CumulativeLift M₀ M₁)
    {π₀ : M₀.PiStructure} {ς₀ : M₀.SigmaStructure} {ι₀ : M₀.IdStructure}
    {π₁ : M₁.PiStructure} {ς₁ : M₁.SigmaStructure} {ι₁ : M₁.IdStructure}
    (hc : CumulativeConnectives L π₀ ς₀ ι₀ π₁ ς₁ ι₁)
    (ε₀ : M₀.EmptyStructure) (υ₀ : M₀.UnitStructure) (β₀ : M₀.BoolStructure)
    (κ₀ : M₀.CoprodStructure) (ν₀ : M₀.NatIndStructure)
    (po₀ : M₀.HomotopyPushoutFormation π₀ ι₀)
    (ε₁ : M₁.EmptyStructure) (υ₁ : M₁.UnitStructure) (β₁ : M₁.BoolStructure)
    (κ₁ : M₁.CoprodStructure) (ν₁ : M₁.NatIndStructure)
    (po₁ : M₁.HomotopyPushoutFormation π₁ ι₁) : Prop where
  /-- `L.liftTy` preserves `emptyTy`. -/
  liftTy_emptyTy (Γ : Jᵒᵖ ⥤ Type w) : L.liftTy (ε₀.emptyTy Γ) = ε₁.emptyTy Γ
  /-- `L.liftTy` preserves `unitTy`. -/
  liftTy_unitTy (Γ : Jᵒᵖ ⥤ Type w) : L.liftTy (υ₀.unitTy Γ) = υ₁.unitTy Γ
  /-- `L.liftTy` preserves `boolTy`. -/
  liftTy_boolTy (Γ : Jᵒᵖ ⥤ Type w) : L.liftTy (β₀.boolTy Γ) = β₁.boolTy Γ
  /-- `L.liftTy` preserves binary coproducts. -/
  liftTy_coprod {Γ : Jᵒᵖ ⥤ Type w} (A B : M₀.Ty Γ) :
    L.liftTy (κ₀.coprod A B) = κ₁.coprod (L.liftTy A) (L.liftTy B)
  /-- `L.liftTy` preserves `natTy`. -/
  liftTy_natTy (Γ : Jᵒᵖ ⥤ Type w) : L.liftTy (ν₀.natTy Γ) = ν₁.natTy Γ
  /-- `L.liftTy` preserves homotopy pushouts. -/
  liftTy_pushout {Γ : Jᵒᵖ ⥤ Type w} {S A B : M₀.Ty Γ}
      (f : M₀.Tm Γ (π₀.arr S A)) (g : M₀.Tm Γ (π₀.arr S B)) :
    L.liftTy (po₀.pushout f g) =
      po₁.pushout ((L.liftTm f).cast (hc.liftTy_arr S A))
        ((L.liftTm g).cast (hc.liftTy_arr S B))

/-- In any cumulative lift whose universe loop space `c = c` has at most one term and whose
identity types reflect term equality, univalence forces every self-inverse endomorphism of `L.el c`
to equal `idFunc`. -/
theorem eq_idFunc_of_isUnivalent_subsingleton_refl
    {M₀ M₁ : NaturalCwF.{w, v₁, v₂} J} (L : CumulativeLift M₀ M₁)
    (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    (huniv : L.IsUnivalent π₁ ς₁ ι₁) {Γ : Jᵒᵖ ⥤ Type w} (c : M₁.Tm Γ (L.univTy Γ))
    (hsub : Subsingleton (M₁.Tm Γ (ι₁.idTy (L.univTy Γ) c c)))
    (hrefl : ∀ {X : M₁.Ty Γ} {x y : M₁.Tm Γ X}, M₁.Tm Γ (ι₁.idTy X x y) → x = y)
    (f : M₁.Tm Γ (π₁.arr (L.el c) (L.el c))) (hinv : π₁.compFunc f f = π₁.idFunc (L.el c)) :
    π₁.idFunc (L.el c) = f := by
  let negEqv := involEquiv π₁ ς₁ ι₁ f hinv
  obtain ⟨heqv⟩ := huniv (Γ := Γ) c c
  let secPair := ς₁.fstProd heqv; let g := ς₁.fst secPair; let H := ς₁.snd secPair
  let pBA := M₁.proj Γ (π₁.arr (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) (ι₁.idTy (L.univTy Γ) c c))
  have hHty : M₁.wkTy (M₁.sec g)
      (htpyArr π₁ ι₁
        (π₁.compFunc (((L.idToEquiv π₁ ς₁ ι₁ c c).wk pBA).cast (π₁.arr_wk pBA _ _))
          ((M₁.var Γ _).cast (π₁.arr_wk pBA _ _))) (π₁.idFunc (M₁.wkTy pBA _))) =
      htpyArr π₁ ι₁ (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g)
        (π₁.idFunc (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))) := by
    rw [htpyArr_wk]; refine htpyArr_congr π₁ ι₁ (M₁.wkTy_sec_proj g _) (M₁.wkTy_sec_proj g _) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
      refine π₁.compFunc_val_congr (M₁.wkTy_sec_proj g _) (M₁.wkTy_sec_proj g _)
        (M₁.wkTy_sec_proj g _) ?_ (by rw [Tm.cast_val]; exact M₁.sec_var_val g)
      rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, Tm.wk_val]
      exact M₁.sec_proj_assoc g (L.idToEquiv π₁ ς₁ ι₁ c c).val
    · rw [Tm.cast_val, Tm.wk_val, π₁.idFunc_wk_val]
      exact π₁.idFunc_val_congr (M₁.wkTy_sec_proj g _)
  let p_eq := π₁.eval (H.cast hHty) negEqv
  have hg_refl : π₁.appArr g negEqv = ι₁.refl c := hsub.elim _ _
  have hp_ty : M₁.wkTy (M₁.sec negEqv)
      (ι₁.idTy (M₁.wkTy (M₁.proj Γ _) (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)))
        (π₁.app (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g))
        (π₁.app (π₁.idFunc (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))))) =
      ι₁.idTy (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) (idEquiv π₁ ς₁ ι₁ (L.el c)) negEqv := by
    rw [ι₁.idTy_wk]
    have hlhs : π₁.appArr (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g) negEqv =
        idEquiv π₁ ς₁ ι₁ (L.el c) := by rw [π₁.appArr_compFunc, hg_refl, L.appArr_idToEquiv_refl]
    exact ι₁.idTy_congr (M₁.wkTy_sec_proj negEqv _) (congrArg Tm.val hlhs)
      (congrArg Tm.val (π₁.appArr_idFunc negEqv))
  have heq_eqv : idEquiv π₁ ς₁ ι₁ (L.el c) = negEqv := hrefl (p_eq.cast hp_ty)
  exact (ς₁.fst_pair (π₁.idFunc (L.el c)) _).symm.trans
    ((congrArg ς₁.fst heq_eqv).trans (fst_involEquiv π₁ ς₁ ι₁ f hinv))

end PushoutAndLocality

section DiscreteModel

/-- Unique object `Opposite.op ⟨PUnit.unit⟩` of `(Discrete PUnit.{1})ᵒᵖ`. -/
abbrev discretePtObj : (Discrete PUnit.{1})ᵒᵖ :=
  Opposite.op ⟨PUnit.unit⟩

/-- Natural transformations from `Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type w` to a constant presheaf
correspond bijectively to functions out of `Γ.obj discretePtObj` (using definitional structure eta
of `Opposite`, `Discrete`, and `PUnit`). -/
abbrev constPshEquiv (Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type w) (X : Type w) :
    (Γ ⟶ (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj X) ≃ (Γ.obj discretePtObj → X) where
  toFun η := η.app discretePtObj
  invFun f :=
    { app := fun _ ↦ TypeCat.ofHom f
      naturality := fun j k φ ↦ by
        rcases j with ⟨⟨⟨⟩⟩⟩
        rcases k with ⟨⟨⟨⟩⟩⟩
        have hφ : φ = 𝟙 discretePtObj := Subsingleton.elim _ _
        subst hφ
        dsimp
        rw [Γ.map_id, Category.id_comp, Category.comp_id] }
  left_inv _ := by ext _ _; rfl
  right_inv _ := rfl

/-- Pair equality helper on `Σ T : Type v, T` from fibered `Eq.mp` equality. -/
lemma sigma_pair_eq {X : Type v} (p₁ p₂ : Σ T : Type v, T)
    (e₁ : p₁.1 = X) (e₂ : p₂.1 = X) (h : Eq.mp e₁ p₁.2 = Eq.mp e₂ p₂.2) : p₁ = p₂ := by
  rcases p₁ with ⟨T₁, x₁⟩; rcases p₂ with ⟨T₂, x₂⟩
  dsimp at e₁ e₂ h; subst e₁; subst e₂; cases h; rfl

lemma sigma_pair_eq₂ {X₁ X₂ : Type v} (p₁ p₂ : Σ T : Type v, T)
    (e₁ : p₁.1 = X₁) (e₂ : p₂.1 = X₂) (hX : X₁ = X₂)
    (h : Eq.mp hX (Eq.mp e₁ p₁.2) = Eq.mp e₂ p₂.2) : p₁ = p₂ := by
  subst hX; exact sigma_pair_eq p₁ p₂ e₁ e₂ h

lemma eq_mp_trans {α β γ : Sort _} (h₁ : α = β) (h₂ : β = γ) (x : α) :
    Eq.mp h₂ (Eq.mp h₁ x) = Eq.mp (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

@[simp, grind =]
lemma eq_mp_self {α : Sort _} (h : α = α) (x : α) : Eq.mp h x = x := by
  have hr : h = rfl := Subsingleton.elim _ _; subst hr; rfl

lemma sigma_snd_eq_mp {X : Type v} {Y : X → Type v} {Z : Type v}
    {q₁ q₂ : Σ a : X, Y a} (hq : q₂ = q₁) (e₁ : Y q₁.1 = Z) (e₂ : Y q₂.1 = Z) :
    Eq.mp e₁ q₁.2 = Eq.mp e₂ q₂.2 := by
  subst hq; rw [Subsingleton.elim e₁ e₂]

lemma sigma_mk_eq {X : Type v} {Y : X → Type v} {a₁ a₂ : X} (ha : a₁ = a₂)
    {b₁ : Y a₁} {b₂ : Y a₂} (hb : Eq.mp (congrArg Y ha) b₁ = b₂) :
    (⟨a₁, b₁⟩ : Σ x : X, Y x) = ⟨a₂, b₂⟩ := by
  subst ha; cases hb; rfl

lemma quot_mk_eq_mp {α : Type v} {r₁ r₂ : α → α → Prop} (hr : r₁ = r₂) (x : α) :
    Eq.mp (congrArg Quot hr) (Quot.mk r₁ x) = Quot.mk r₂ x := by
  subst hr; rfl

lemma fun_eq_mp {α β₁ β₂ : Type v} (hβ : β₁ = β₂) (k : α → β₁) :
    Eq.mp (congrArg (fun Y ↦ α → Y) hβ) k = fun x ↦ Eq.mp hβ (k x) := by
  subst hβ; rfl

lemma sigma_fst_eq_mp {X : Type v} {Y₁ Y₂ : X → Type v}
    (h : (Σ x : X, Y₁ x) = (Σ x : X, Y₂ x)) (hY : ∀ x, Y₁ x = Y₂ x) (q : Σ x : X, Y₁ x) :
    (Eq.mp h q).1 = q.1 := by
  have hf : Y₁ = Y₂ := funext hY; subst hf
  have hh : h = rfl := Subsingleton.elim _ _; subst hh; rfl

lemma sigma_ext_subsingleton {X : Type v} {Y : X → Type v} [∀ x, Subsingleton (Y x)]
    {p₁ p₂ : Σ x : X, Y x} (h : p₁.1 = p₂.1) : p₁ = p₂ := by
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  dsimp at h; subst h; exact congrArg (Sigma.mk x₁) (Subsingleton.elim y₁ y₂)

/-- Set-level presheaf natural model over `Discrete PUnit.{1}` classifying `Type v`-valued families
inside `Type (v + 1)`. -/
abbrev discreteNaturalModel : NaturalCwF.{v + 1, 0, 0} (Discrete PUnit.{1}) where
  tyObj := (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (Type v)
  tmObj := (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (Σ A : Type v, A)
  tp :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ p.1
      naturality := fun _ _ _ ↦ rfl }

/-- Underlying `Type v` fiber of `A : discreteNaturalModel.Ty Γ` at `γ`. -/
abbrev discreteTyAt {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ) (γ : Γ.obj discretePtObj) : Type v :=
  A.app discretePtObj γ

/-- Assemble a `Type v`-valued family on `Γ.obj discretePtObj` into a semantic type in
`discreteNaturalModel`. -/
abbrev mkDiscreteTy {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (F : Γ.obj discretePtObj → Type v) : (discreteNaturalModel.{v}).Ty Γ :=
  (constPshEquiv Γ (Type v)).symm F

lemma discreteTy_ext {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A₁ A₂ : (discreteNaturalModel.{v}).Ty Γ}
    (h : ∀ γ : Γ.obj discretePtObj, discreteTyAt A₁ γ = discreteTyAt A₂ γ) : A₁ = A₂ :=
  (constPshEquiv Γ (Type v)).injective (funext h)

/-- Underlying dependent value of `t : discreteNaturalModel.Tm Γ A` at `γ`. -/
abbrev discreteTmAt {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    (t : (discreteNaturalModel.{v}).Tm Γ A) (γ : Γ.obj discretePtObj) :
    discreteTyAt A γ :=
  Eq.mp (congr_app_elem t.over discretePtObj γ) (t.val.app discretePtObj γ).2

/-- Assemble a dependent function `∀ γ, discreteTyAt A γ` into a semantic term in
`discreteNaturalModel`. -/
abbrev mkDiscreteTm {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ)
    (f : ∀ γ : Γ.obj discretePtObj, discreteTyAt A γ) :
    (discreteNaturalModel.{v}).Tm Γ A where
  val := (constPshEquiv Γ (Σ T : Type v, T)).symm fun γ ↦ ⟨discreteTyAt A γ, f γ⟩
  over := (constPshEquiv Γ (Type v)).injective rfl

lemma discreteTmAt_mkDiscreteTm {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ) (f : ∀ γ : Γ.obj discretePtObj, discreteTyAt A γ)
    (γ : Γ.obj discretePtObj) : discreteTmAt (mkDiscreteTm A f) γ = f γ :=
  congrArg (fun h ↦ Eq.mp h (f γ)) (Subsingleton.elim _ rfl)

lemma discreteTmAt_wk {Δ Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)} (σ : Δ ⟶ Γ)
    {A : (discreteNaturalModel.{v}).Ty Γ} (t : (discreteNaturalModel.{v}).Tm Γ A)
    (δ : Δ.obj discretePtObj) :
    discreteTmAt (t.wk σ) δ = discreteTmAt t (σ.app discretePtObj δ) :=
  congrArg (fun h ↦ Eq.mp h (t.val.app discretePtObj (σ.app discretePtObj δ)).2)
    (Subsingleton.elim _ _)

lemma discreteTmAt_cast {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A₁ A₂ : (discreteNaturalModel.{v}).Ty Γ} (hA : A₁ = A₂)
    (t : (discreteNaturalModel.{v}).Tm Γ A₁) (γ : Γ.obj discretePtObj) :
    discreteTmAt (t.cast hA) γ =
      Eq.mp (congrArg (fun X ↦ discreteTyAt X γ) hA) (discreteTmAt t γ) := by
  subst hA; exact congrArg (fun h ↦ Eq.mp h (t.val.app discretePtObj γ).2) (Subsingleton.elim _ _)

lemma discreteTm_val_ext {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A₁ A₂ : (discreteNaturalModel.{v}).Ty Γ} (hA : A₁ = A₂)
    {t₁ : (discreteNaturalModel.{v}).Tm Γ A₁} {t₂ : (discreteNaturalModel.{v}).Tm Γ A₂}
    (h : ∀ γ : Γ.obj discretePtObj,
      Eq.mp (congrArg (fun X ↦ discreteTyAt X γ) hA) (discreteTmAt t₁ γ) = discreteTmAt t₂ γ) :
    t₁.val = t₂.val := by
  subst hA; refine (constPshEquiv Γ (Σ T : Type v, T)).injective (funext fun γ ↦ ?_)
  exact sigma_pair_eq (t₁.val.app discretePtObj γ) (t₂.val.app discretePtObj γ)
    (congr_app_elem t₁.over discretePtObj γ) (congr_app_elem t₂.over discretePtObj γ) (h γ)

lemma discreteTm_wk_val_ext {Δ Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)} (σ : Δ ⟶ Γ)
    {A₁ : (discreteNaturalModel.{v}).Ty Γ} {A₂ : (discreteNaturalModel.{v}).Ty Δ}
    (t₁ : (discreteNaturalModel.{v}).Tm Γ A₁) (t₂ : (discreteNaturalModel.{v}).Tm Δ A₂)
    (hA : ∀ δ : Δ.obj discretePtObj, discreteTyAt A₁ (σ.app discretePtObj δ) = discreteTyAt A₂ δ)
    (h : ∀ δ : Δ.obj discretePtObj,
      Eq.mp (hA δ) (discreteTmAt t₁ (σ.app discretePtObj δ)) = discreteTmAt t₂ δ) :
    σ ≫ t₁.val = t₂.val := by
  refine (constPshEquiv Δ (Σ T : Type v, T)).injective (funext fun δ ↦ ?_)
  exact sigma_pair_eq₂ (t₁.val.app discretePtObj (σ.app discretePtObj δ))
    (t₂.val.app discretePtObj δ) (congr_app_elem t₁.over discretePtObj (σ.app discretePtObj δ))
    (congr_app_elem t₂.over discretePtObj δ) (hA δ) (h δ)

lemma discreteSigmaTm_ext {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    {B : (discreteNaturalModel.{v}).Ty ((discreteNaturalModel.{v}).ext Γ A)}
    {q₁ q₂ : Σ x : (discreteNaturalModel.{v}).Tm Γ A,
      (discreteNaturalModel.{v}).Tm Γ
        ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec x) B)}
    (h₁ : q₁.1 = q₂.1) (h₂ : q₁.2.val = q₂.2.val) : q₁ = q₂ := by
  rcases q₁ with ⟨x₁, y₁⟩; rcases q₂ with ⟨x₂, y₂⟩
  dsimp at h₁ h₂; subst h₁; cases Tm.ext h₂; rfl

/-- Bijection between semantic terms in `discreteNaturalModel` and dependent functions on `Γ`. -/
abbrev discreteTmEquiv (Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1))
    (A : (discreteNaturalModel.{v}).Ty Γ) :
    (discreteNaturalModel.{v}).Tm Γ A ≃ ∀ γ : Γ.obj discretePtObj, discreteTyAt A γ where
  toFun := discreteTmAt
  invFun := mkDiscreteTm A
  left_inv _ := Tm.ext (discreteTm_val_ext rfl fun _ ↦ rfl)
  right_inv _ := rfl

/-- Construct an element of `(discreteNaturalModel.ext Γ A).obj discretePtObj` from `γ` and `a`. -/
abbrev discreteMkExt {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ) (γ : Γ.obj discretePtObj) (a : discreteTyAt A γ) :
    ((discreteNaturalModel.{v}).ext Γ A).obj discretePtObj :=
  ⟨γ, ⟨discreteTyAt A γ, a⟩, rfl⟩

/-- Extract the fiber coordinate of `p : (discreteNaturalModel.ext Γ A).obj discretePtObj`. -/
abbrev discreteExtVal {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    (p : ((discreteNaturalModel.{v}).ext Γ A).obj discretePtObj) : discreteTyAt A p.base :=
  Eq.mp p.eq_tp.symm p.fiber.2

@[simp, grind =]
lemma discreteMkExt_extVal {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    (p : ((discreteNaturalModel.{v}).ext Γ A).obj discretePtObj) :
    discreteMkExt A p.base (discreteExtVal p) = p := by
  rcases p with ⟨γ, ⟨T, a⟩, hp⟩; have hT : discreteTyAt A γ = T := hp; subst hT; rfl

@[simp, grind =]
lemma discreteMkExt_sec {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ} (a : (discreteNaturalModel.{v}).Tm Γ A)
    (γ : Γ.obj discretePtObj) :
    ((discreteNaturalModel.{v}).sec a).app discretePtObj γ =
      discreteMkExt A γ (discreteTmAt a γ) :=
  ExtElem.ext rfl (sigma_pair_eq (a.val.app discretePtObj γ) ⟨discreteTyAt A γ, discreteTmAt a γ⟩
    (congr_app_elem a.over discretePtObj γ) rfl rfl)

/-- Dependent product (`Π`) structure on `discreteNaturalModel`. -/
abbrev discretePiStructure : (discreteNaturalModel.{v}).PiStructure where
  pi A B := mkDiscreteTy fun γ ↦ ∀ a : discreteTyAt A γ, discreteTyAt B (discreteMkExt A γ a)
  pi_wk _ _ _ := discreteTy_ext fun _ ↦ rfl
  equiv A B :=
    { toFun := fun f ↦ mkDiscreteTm B fun p ↦
        Eq.mp (congrArg (discreteTyAt B) (discreteMkExt_extVal p))
          (discreteTmAt f p.base (discreteExtVal p))
      invFun := fun b ↦ mkDiscreteTm _ fun γ a ↦ discreteTmAt b (discreteMkExt A γ a)
      left_inv := fun _ ↦ Tm.ext (discreteTm_val_ext rfl fun _ ↦ rfl)
      right_inv := fun b ↦ Tm.ext <| discreteTm_val_ext rfl fun p ↦ by
        rcases p with ⟨γ, ⟨T, a⟩, hp⟩; have hT : discreteTyAt A γ = T := hp; subst hT; rfl }
  app_wk_val σ A _ _ := discreteTm_wk_val_ext ((discreteNaturalModel.{v}).liftSub σ A) _ _
    (fun _ ↦ rfl) fun p ↦ by
      rcases p with ⟨δ, ⟨T, a⟩, hp⟩
      have hT : discreteTyAt A (σ.app discretePtObj δ) = T := hp; subst hT; rfl

lemma discreteTmAt_var {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ) (γ : Γ.obj discretePtObj) (a : discreteTyAt A γ) :
    discreteTmAt ((discreteNaturalModel.{v}).var Γ A) (discreteMkExt A γ a) = a :=
  eq_mp_self _ a

lemma discreteTmAt_app {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    {B : (discreteNaturalModel.{v}).Ty ((discreteNaturalModel.{v}).ext Γ A)}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.pi A B))
    (γ : Γ.obj discretePtObj) (a : discreteTyAt A γ) :
    discreteTmAt (discretePiStructure.app f) (discreteMkExt A γ a) = discreteTmAt f γ a :=
  (discreteTmAt_mkDiscreteTm _ _ _).trans (eq_mp_self _ (discreteTmAt f γ a))

lemma discreteTmAt_appArr {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr A B))
    (x : (discreteNaturalModel.{v}).Tm Γ A) (γ : Γ.obj discretePtObj) :
    discreteTmAt (discretePiStructure.appArr f x) γ = discreteTmAt f γ (discreteTmAt x γ) :=
  (discreteTmAt_wk ((discreteNaturalModel.{v}).sec x) (discretePiStructure.app f) γ).trans <|
    (discreteTmAt_mkDiscreteTm _ _ _).trans <| (eq_mp_self _ _).trans <|
      congrArg (id (α := discreteTyAt A γ → discreteTyAt B γ) (discreteTmAt f γ))
        (congrArg (fun h ↦ Eq.mp h (x.val.app discretePtObj γ).2) (Subsingleton.elim _ _))

lemma discreteTmAt_idFunc {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (A : (discreteNaturalModel.{v}).Ty Γ) (γ : Γ.obj discretePtObj) (a : discreteTyAt A γ) :
    discreteTmAt (discretePiStructure.idFunc A) γ a = a :=
  (discreteTmAt_mkDiscreteTm _ _ γ |> congrFun <| a).trans (discreteTmAt_var A γ a)

lemma discreteTmAt_compFunc {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A B C : (discreteNaturalModel.{v}).Ty Γ}
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr B C))
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr A B))
    (γ : Γ.obj discretePtObj) (a : discreteTyAt A γ) :
    discreteTmAt (discretePiStructure.compFunc g f) γ a =
      discreteTmAt g γ (discreteTmAt f γ a) := by
  let pA := (discreteNaturalModel.{v}).proj Γ A
  let p := discreteMkExt A γ a
  let gWk := (g.wk pA).cast (discretePiStructure.arr_wk pA B C)
  let fWk := (f.wk pA).cast (discretePiStructure.arr_wk pA A B)
  have hg : id (α := discreteTyAt B γ → discreteTyAt C γ) (discreteTmAt gWk p) = discreteTmAt g γ :=
    (discreteTmAt_cast _ (g.wk pA) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pA g p))
  have hf : id (α := discreteTyAt A γ → discreteTyAt B γ) (discreteTmAt fWk p) = discreteTmAt f γ :=
    (discreteTmAt_cast _ (f.wk pA) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pA f p))
  refine (congrFun (discreteTmAt_mkDiscreteTm _ _ γ) a).trans ?_
  refine (discreteTmAt_appArr gWk (discretePiStructure.appArr fWk
    ((discreteNaturalModel.{v}).var Γ A)) p).trans ?_
  refine (congrFun hg _).trans
    (congrArg (id (α := discreteTyAt B γ → discreteTyAt C γ) (discreteTmAt g γ)) ?_)
  refine (discreteTmAt_appArr fWk ((discreteNaturalModel.{v}).var Γ A) p).trans ?_
  exact (congrFun hf _).trans
    (congrArg (id (α := discreteTyAt A γ → discreteTyAt B γ) (discreteTmAt f γ))
      (discreteTmAt_var A γ a))

/-- Dependent sum (`Σ`) structure on `discreteNaturalModel`. -/
abbrev discreteSigmaStructure : (discreteNaturalModel.{v}).SigmaStructure where
  sigma A B := mkDiscreteTy fun γ ↦ Σ a : discreteTyAt A γ, discreteTyAt B (discreteMkExt A γ a)
  sigma_wk _ _ _ := discreteTy_ext fun _ ↦ rfl
  equiv A B :=
    { toFun := fun p ↦
        let fstTm := mkDiscreteTm A fun γ ↦ (discreteTmAt p γ).1
        ⟨fstTm,
          mkDiscreteTm ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fstTm) B)
          fun γ ↦ Eq.mp (congrArg (discreteTyAt B)
            ((discreteMkExt_sec fstTm γ).trans
              (congrArg (discreteMkExt A γ)
                (discreteTmAt_mkDiscreteTm A (fun γ' ↦ (discreteTmAt p γ').1) γ))).symm)
            (discreteTmAt p γ).2⟩
      invFun := fun ⟨a, b⟩ ↦ mkDiscreteTm
        (mkDiscreteTy fun γ ↦ Σ a₀ : discreteTyAt A γ, discreteTyAt B (discreteMkExt A γ a₀))
        fun γ ↦ ⟨discreteTmAt a γ,
          Eq.mp (congrArg (discreteTyAt B) (discreteMkExt_sec a γ)) (discreteTmAt b γ)⟩
      left_inv := fun p ↦ by
        let fstTm := mkDiscreteTm A fun γ ↦ (discreteTmAt p γ).1
        let sndTy := (discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fstTm) B
        let hcast : ∀ γ, discreteTyAt B (discreteMkExt A γ (discreteTmAt p γ).1) =
            discreteTyAt sndTy γ := fun γ ↦
          congrArg (discreteTyAt B)
            ((discreteMkExt_sec fstTm γ).trans
              (congrArg (discreteMkExt A γ)
                (discreteTmAt_mkDiscreteTm A (fun γ' ↦ (discreteTmAt p γ').1) γ))).symm
        let S := mkDiscreteTy fun γ ↦ Σ a₀ : discreteTyAt A γ, discreteTyAt B (discreteMkExt A γ a₀)
        refine Tm.ext <| discreteTm_val_ext rfl fun γ ↦ ?_
        refine (eq_mp_self _ _).trans <| (discreteTmAt_mkDiscreteTm S _ γ).trans ?_
        have hfst_at := discreteTmAt_mkDiscreteTm A (fun γ' ↦ (discreteTmAt p γ').1) γ
        refine sigma_mk_eq hfst_at ?_
        have hsnd := discreteTmAt_mkDiscreteTm sndTy
          (fun γ' ↦ Eq.mp (hcast γ') (discreteTmAt p γ').2) γ
        refine (congrArg (Eq.mp (congrArg (fun a₀ ↦ discreteTyAt B (discreteMkExt A γ a₀)) hfst_at))
          (congrArg (Eq.mp (congrArg (discreteTyAt B) (discreteMkExt_sec fstTm γ))) hsnd)).trans ?_
        exact (eq_mp_trans _ _ _).trans ((eq_mp_trans _ _ _).trans (eq_mp_self _ _))
      right_inv := fun ⟨a, b⟩ ↦ by
        let S := mkDiscreteTy fun γ ↦ Σ a₀ : discreteTyAt A γ, discreteTyAt B (discreteMkExt A γ a₀)
        let pairTm := mkDiscreteTm S fun γ ↦ ⟨discreteTmAt a γ,
          Eq.mp (congrArg (discreteTyAt B) (discreteMkExt_sec a γ)) (discreteTmAt b γ)⟩
        have hq : ∀ γ, discreteTmAt pairTm γ = ⟨discreteTmAt a γ,
            Eq.mp (congrArg (discreteTyAt B) (discreteMkExt_sec a γ)) (discreteTmAt b γ)⟩ :=
          fun γ ↦ discreteTmAt_mkDiscreteTm S _ γ
        let fstTm := mkDiscreteTm A fun γ ↦ (discreteTmAt pairTm γ).1
        have h₁ : fstTm = a := Tm.ext <| discreteTm_val_ext rfl fun γ ↦
          (eq_mp_self _ _).trans
            ((discreteTmAt_mkDiscreteTm A (fun γ' ↦ (discreteTmAt pairTm γ').1) γ).trans
              (congrArg Sigma.fst (hq γ)))
        refine discreteSigmaTm_ext h₁ ?_
        let hB := congrArg
          (fun x ↦ (discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec x) B) h₁
        let sndTy := (discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fstTm) B
        refine discreteTm_val_ext hB fun γ ↦ ?_
        refine (congrArg (Eq.mp (congrArg (fun X ↦ discreteTyAt X γ) hB))
          (discreteTmAt_mkDiscreteTm sndTy _ γ)).trans ?_
        refine (eq_mp_trans _ _ _).trans ?_
        refine (sigma_snd_eq_mp (hq γ).symm _
          (congrArg (discreteTyAt B) (discreteMkExt_sec a γ)).symm).trans ?_
        exact (eq_mp_trans _ _ _).trans (eq_mp_self _ _) }
  fst_wk_val := by
    intro Δ Γ σ A _ p
    let p' := (p.wk σ).cast (discreteTy_ext fun _ ↦ rfl)
    refine discreteTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ ?_
    have hp := (discreteTmAt_cast (discreteTy_ext fun _ ↦ rfl) (p.wk σ) δ).trans
      ((eq_mp_self _ _).trans (discreteTmAt_wk σ p δ))
    exact (eq_mp_self _ _).trans <|
      (discreteTmAt_mkDiscreteTm A (fun γ ↦ (discreteTmAt p γ).1) (σ.app discretePtObj δ)).trans <|
        (congrArg Sigma.fst hp.symm).trans
          (discreteTmAt_mkDiscreteTm ((discreteNaturalModel.{v}).wkTy σ A)
            (fun δ' ↦ (discreteTmAt p' δ').1) δ).symm
  snd_wk_val := by
    intro Δ Γ σ A B p
    let p' := (p.wk σ).cast (discreteTy_ext fun _ ↦ rfl)
    let fst₁ := mkDiscreteTm A fun γ ↦ (discreteTmAt p γ).1
    let fst₂ := mkDiscreteTm ((discreteNaturalModel.{v}).wkTy σ A) fun δ ↦ (discreteTmAt p' δ).1
    have hp : ∀ δ, discreteTmAt p' δ = discreteTmAt p (σ.app discretePtObj δ) := fun δ ↦
      (discreteTmAt_cast _ (p.wk σ) δ).trans ((eq_mp_self _ _).trans (discreteTmAt_wk σ p δ))
    have hfst : fst₁.wk σ = fst₂ :=
      Tm.ext <| discreteTm_wk_val_ext σ fst₁ fst₂ (fun _ ↦ rfl) fun δ ↦
        (eq_mp_self _ _).trans <|
          (discreteTmAt_mkDiscreteTm A (fun γ ↦ (discreteTmAt p γ).1)
            (σ.app discretePtObj δ)).trans <|
            (congrArg Sigma.fst (hp δ).symm).trans
              (discreteTmAt_mkDiscreteTm ((discreteNaturalModel.{v}).wkTy σ A)
                (fun δ' ↦ (discreteTmAt p' δ').1) δ).symm
    let hA : ∀ δ : Δ.obj discretePtObj,
        discreteTyAt ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fst₁) B)
          (σ.app discretePtObj δ) =
        discreteTyAt ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fst₂)
          ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).liftSub σ A) B)) δ :=
      fun δ ↦ congr_app_elem
        (((discreteNaturalModel.{v}).wkTy_sec_liftSub σ fst₁ B).trans (by rw [hfst]))
        discretePtObj δ
    refine discreteTm_wk_val_ext σ _ _ hA fun δ ↦ ?_
    refine (congrArg (Eq.mp (hA δ))
      (discreteTmAt_mkDiscreteTm
        ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fst₁) B) _
        (σ.app discretePtObj δ))).trans ?_
    refine (eq_mp_trans _ _ _).trans ?_
    refine Eq.trans ?_
      (discreteTmAt_mkDiscreteTm
        ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec fst₂)
          ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).liftSub σ A) B))
        (fun δ' ↦ Eq.mp (congrArg (discreteTyAt ((discreteNaturalModel.{v}).wkTy
          ((discreteNaturalModel.{v}).liftSub σ A) B))
          ((discreteMkExt_sec fst₂ δ').trans
            (congrArg (discreteMkExt ((discreteNaturalModel.{v}).wkTy σ A) δ')
              (discreteTmAt_mkDiscreteTm ((discreteNaturalModel.{v}).wkTy σ A)
                (fun δ'' ↦ (discreteTmAt p' δ'').1) δ'))).symm)
          (discreteTmAt p' δ').2) δ).symm
    exact sigma_snd_eq_mp (hp δ) _ _

lemma discreteTmAt_pair_fst {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    {B : (discreteNaturalModel.{v}).Ty ((discreteNaturalModel.{v}).ext Γ A)}
    (a : (discreteNaturalModel.{v}).Tm Γ A)
    (b : (discreteNaturalModel.{v}).Tm Γ
      ((discreteNaturalModel.{v}).wkTy ((discreteNaturalModel.{v}).sec a) B))
    (γ : Γ.obj discretePtObj) :
    (discreteTmAt (discreteSigmaStructure.pair a b) γ).1 = discreteTmAt a γ :=
  congrArg Sigma.fst (discreteTmAt_mkDiscreteTm (discreteSigmaStructure.sigma A B) _ γ)

lemma discreteTmAt_pairProd {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {X Y : (discreteNaturalModel.{v}).Ty Γ} (a : (discreteNaturalModel.{v}).Tm Γ X)
    (b : (discreteNaturalModel.{v}).Tm Γ Y) (γ : Γ.obj discretePtObj) :
    (discreteTmAt (discreteSigmaStructure.pairProd a b) γ :
      Σ _ : discreteTyAt X γ, discreteTyAt Y γ) = ⟨discreteTmAt a γ, discreteTmAt b γ⟩ :=
  (discreteTmAt_mkDiscreteTm (discreteSigmaStructure.prod X Y) _ γ).trans
    (sigma_mk_eq rfl ((eq_mp_self _ _).trans
      ((discreteTmAt_cast ((discreteNaturalModel.{v}).wkTy_sec_proj a Y).symm b γ).trans
        (eq_mp_self _ _))))

lemma discreteTmAt_fstProd {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {X Y : (discreteNaturalModel.{v}).Ty Γ}
    (p : (discreteNaturalModel.{v}).Tm Γ (discreteSigmaStructure.prod X Y))
    (γ : Γ.obj discretePtObj) :
    discreteTmAt (discreteSigmaStructure.fstProd p) γ = (discreteTmAt p γ).1 :=
  discreteTmAt_mkDiscreteTm X _ γ

lemma discreteTmAt_sndProd {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {X Y : (discreteNaturalModel.{v}).Ty Γ}
    (p : (discreteNaturalModel.{v}).Tm Γ (discreteSigmaStructure.prod X Y))
    (γ : Γ.obj discretePtObj) :
    discreteTmAt (discreteSigmaStructure.sndProd p) γ = (discreteTmAt p γ).2 :=
  (discreteTmAt_mkDiscreteTm _ _ γ).trans (eq_mp_self _ _)

/-- Formation and reflexivity for propositional equality (`ULift (PLift (a = b))`) on
`discreteNaturalModel`. -/
abbrev discreteIdFormation : (discreteNaturalModel.{v}).IdFormation where
  idTy _ a b := mkDiscreteTy fun γ ↦ ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt b γ))
  idTy_wk _ _ _ _ := discreteTy_ext fun _ ↦ rfl
  refl _ := mkDiscreteTm _ fun _ ↦ ULift.up (PLift.up rfl)
  refl_wk_val := by
    intro Δ Γ σ A a
    refine discreteTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ ?_
    have hsub : Subsingleton (ULift.{v, 0} (PLift (discreteTmAt (a.wk σ) δ =
        discreteTmAt (a.wk σ) δ))) := inferInstance
    exact @Subsingleton.elim _ hsub _ _

/-- Intensional-interface Martin-Löf identity structure on `discreteNaturalModel`, interpreted by
`ULift (PLift (a γ = b γ))` (satisfying UIP). -/
abbrev discreteIdStructure : (discreteNaturalModel.{v}).IdStructure where
  toIdFormation := discreteIdFormation
  indId {Γ} {A} a P d x p := mkDiscreteTm _ fun γ ↦ by
    have hpx : discreteTmAt a γ = discreteTmAt x γ :=
      (discreteTmAt p γ : ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt x γ))).down.down
    have hsec : (discreteIdFormation.basedSub a a (discreteIdFormation.refl a)).app
        discretePtObj γ = (discreteIdFormation.basedSub a x p).app discretePtObj γ := by
      refine ExtElem.ext ?_ ?_
      · exact (discreteMkExt_sec a γ).trans
          ((congrArg (discreteMkExt A γ) hpx).trans (discreteMkExt_sec x γ).symm)
      · have hX : ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt a γ)) =
            ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt x γ)) := by rw [hpx]
        have hsub : Subsingleton (ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt x γ))) :=
          inferInstance
        exact sigma_pair_eq₂ _ _ rfl (congr_app_elem p.over discretePtObj γ)
          hX (@Subsingleton.elim _ hsub _ _)
    exact Eq.mp (congrArg (discreteTyAt P) hsec) (discreteTmAt d γ)
  indId_refl _ _ _ := Tm.ext <| discreteTm_val_ext rfl fun _ ↦
    (eq_mp_self _ _).trans ((discreteTmAt_mkDiscreteTm _ _ _).trans (eq_mp_self _ _))
  indId_wk_val := by
    intro Δ Γ σ A a P d x p
    let hA : ∀ δ : Δ.obj discretePtObj,
        discreteTyAt ((discreteNaturalModel.{v}).wkTy (discreteIdFormation.basedSub a x p) P)
          (σ.app discretePtObj δ) =
        discreteTyAt ((discreteNaturalModel.{v}).wkTy
          (discreteIdFormation.basedSub (a.wk σ) (x.wk σ)
            ((p.wk σ).cast (discreteIdFormation.idTy_wk σ A a x)))
          ((discreteNaturalModel.{v}).wkTy (discreteIdFormation.liftBasedCtx σ a) P)) δ :=
      fun δ ↦ congr_app_elem
        (congrArg (· ≫ P) (discreteIdFormation.basedSub_liftBasedCtx σ a x p)).symm discretePtObj δ
    refine discreteTm_wk_val_ext σ _ _ hA fun δ ↦ ?_
    have hd := (discreteTmAt_cast
      (congrArg (· ≫ P) (discreteIdFormation.refl_basedSub_liftBasedCtx σ a).symm)
      (d.wk σ) δ).trans (congrArg (Eq.mp _) (discreteTmAt_wk σ d δ))
    refine (congrArg (Eq.mp (hA δ)) (discreteTmAt_mkDiscreteTm _ _ _)).trans ?_
    refine (eq_mp_trans _ _ _).trans (Eq.trans ?_ (discreteTmAt_mkDiscreteTm _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (Eq.mp _) hd).trans (eq_mp_trans _ _ _)).symm
    exact congrArg (fun h ↦ Eq.mp h (discreteTmAt d (σ.app discretePtObj δ)))
      (Subsingleton.elim _ _)

/-- UIP on `discreteNaturalModel`: loop spaces `a =_A a` have at most one semantic term. -/
lemma discreteId_subsingleton_refl {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ} (a : (discreteNaturalModel.{v}).Tm Γ A) :
    Subsingleton ((discreteNaturalModel.{v}).Tm Γ (discreteIdStructure.idTy A a a)) :=
  ⟨fun p q ↦ (discreteTmEquiv Γ (discreteIdStructure.idTy A a a)).injective <| funext fun γ ↦ by
    have hsub : Subsingleton (ULift.{v, 0} (PLift (discreteTmAt a γ = discreteTmAt a γ))) :=
      inferInstance
    exact @Subsingleton.elim _ hsub (discreteTmAt p γ) (discreteTmAt q γ)⟩

lemma discreteHtpyArr_subsingleton {Δ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S₀ X₀ : (discreteNaturalModel.{v}).Ty Δ}
    (u₀ v₀ : (discreteNaturalModel.{v}).Tm Δ (discretePiStructure.arr S₀ X₀))
    (δ : Δ.obj discretePtObj) :
    Subsingleton (discreteTyAt (htpyArr discretePiStructure discreteIdStructure u₀ v₀) δ) :=
  show Subsingleton (∀ s : discreteTyAt S₀ δ,
    ULift.{v, 0} (PLift (discreteTmAt (discretePiStructure.app u₀) (discreteMkExt S₀ δ s) =
      discreteTmAt (discretePiStructure.app v₀) (discreteMkExt S₀ δ s)))) from inferInstance

/-- Reflection of semantic identifications in `discreteNaturalModel`: an inhabited identity type
`x =_A y` forces equality `x = y` of semantic terms. -/
lemma discreteId_eq_of_tm {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {A : (discreteNaturalModel.{v}).Ty Γ}
    {x y : (discreteNaturalModel.{v}).Tm Γ A}
    (p : (discreteNaturalModel.{v}).Tm Γ (discreteIdStructure.idTy A x y)) : x = y :=
  (discreteTmEquiv Γ A).injective <| funext fun γ ↦
    (discreteTmAt p γ : ULift.{v, 0} (PLift (discreteTmAt x γ = discreteTmAt y γ))).down.down

/-- Generating relation on `A₀ ⊕ B₀` for the set-level pushout of `(f₀ : S₀ → A₀, g₀ : S₀ → B₀)`. -/
inductive DiscretePushoutRel {S₀ A₀ B₀ : Type v} (f₀ : S₀ → A₀) (g₀ : S₀ → B₀) :
    A₀ ⊕ B₀ → A₀ ⊕ B₀ → Prop
  | glue (s : S₀) : DiscretePushoutRel f₀ g₀ (Sum.inl (f₀ s)) (Sum.inr (g₀ s))

lemma discreteCocone_endpoints {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B Y : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B))
    (γ : Γ.obj discretePtObj)
    (ij : Σ _ : discreteTyAt A γ → discreteTyAt Y γ, discreteTyAt B γ → discreteTyAt Y γ) :
    let π := discretePiStructure.{v}
    let ς := discreteSigmaStructure.{v}
    let IJ := ς.prod (π.arr A Y) (π.arr B Y)
    let pIJ := (discreteNaturalModel.{v}).proj Γ IJ
    let ijVar := ((discreteNaturalModel.{v}).var Γ IJ).cast (ς.prod_wk pIJ (π.arr A Y) (π.arr B Y))
    let iVar := (ς.fstProd ijVar).cast (π.arr_wk pIJ A Y)
    let jVar := (ς.sndProd ijVar).cast (π.arr_wk pIJ B Y)
    let fWk := (f.wk pIJ).cast (π.arr_wk pIJ S A)
    let gWk := (g.wk pIJ).cast (π.arr_wk pIJ S B)
    let p₀ := discreteMkExt IJ γ ij
    (∀ s : discreteTyAt S γ,
      discreteTmAt (π.app (π.compFunc iVar fWk))
        (discreteMkExt ((discreteNaturalModel.{v}).wkTy pIJ S) p₀ s) =
        ij.1 (discreteTmAt f γ s)) ∧
    (∀ s : discreteTyAt S γ,
      discreteTmAt (π.app (π.compFunc jVar gWk))
        (discreteMkExt ((discreteNaturalModel.{v}).wkTy pIJ S) p₀ s) =
        ij.2 (discreteTmAt g γ s)) := by
  intro π ς IJ pIJ ijVar iVar jVar fWk gWk p₀
  have hij : discreteTmAt ijVar p₀ = ij :=
    (discreteTmAt_cast _ ((discreteNaturalModel.{v}).var Γ IJ) p₀).trans
      ((eq_mp_self _ _).trans (discreteTmAt_var IJ γ ij))
  have hi : discreteTmAt iVar p₀ = ij.1 :=
    (discreteTmAt_cast _ (ς.fstProd ijVar) p₀).trans <|
      (eq_mp_self _ _).trans <|
        (discreteTmAt_fstProd ijVar p₀).trans (congrArg Sigma.fst hij)
  have hj : discreteTmAt jVar p₀ = ij.2 :=
    (discreteTmAt_cast _ (ς.sndProd ijVar) p₀).trans <|
      (eq_mp_self _ _).trans <|
        (discreteTmAt_sndProd ijVar p₀).trans <|
          congrArg (fun q : Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
            discreteTyAt B γ → discreteTyAt Y γ ↦ q.2) hij
  have hf : id (α := discreteTyAt S γ → discreteTyAt A γ) (discreteTmAt fWk p₀) =
      discreteTmAt f γ :=
    (discreteTmAt_cast _ (f.wk pIJ) p₀).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pIJ f p₀))
  have hg : id (α := discreteTyAt S γ → discreteTyAt B γ) (discreteTmAt gWk p₀) =
      discreteTmAt g γ :=
    (discreteTmAt_cast _ (g.wk pIJ) p₀).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pIJ g p₀))
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · refine (discreteTmAt_app (π.compFunc iVar fWk) p₀ s).trans ?_
    refine (discreteTmAt_compFunc iVar fWk p₀ s).trans ?_
    exact (congrFun (show id (α := discreteTyAt A γ → discreteTyAt Y γ)
        (discreteTmAt iVar p₀) = ij.1 from hi) _).trans
      (congrArg ij.1 (congrFun hf s))
  · refine (discreteTmAt_app (π.compFunc jVar gWk) p₀ s).trans ?_
    refine (discreteTmAt_compFunc jVar gWk p₀ s).trans ?_
    exact (congrFun (show id (α := discreteTyAt B γ → discreteTyAt Y γ)
        (discreteTmAt jVar p₀) = ij.2 from hj) _).trans
      (congrArg ij.2 (congrFun hg s))

lemma discreteCoconeMap_fst {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B X Y : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B))
    (i : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr A X))
    (j : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr B X))
    (H : (discreteNaturalModel.{v}).Tm Γ
      (htpyArr discretePiStructure discreteIdStructure
        (discretePiStructure.compFunc i f) (discretePiStructure.compFunc j g)))
    (γ : Γ.obj discretePtObj) (h : discreteTyAt X γ → discreteTyAt Y γ) :
    Sigma.fst (α := Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
        discreteTyAt B γ → discreteTyAt Y γ)
      (discreteTmAt (coconeMap discretePiStructure discreteSigmaStructure discreteIdStructure
        f g i j H Y) γ h) =
      ⟨fun a ↦ h (discreteTmAt i γ a), fun b ↦ h (discreteTmAt j γ b)⟩ := by
  let π := discretePiStructure.{v}
  let ς := discreteSigmaStructure.{v}
  let ι := discreteIdStructure.{v}
  let pXY := (discreteNaturalModel.{v}).proj Γ (π.arr X Y)
  let p := discreteMkExt (π.arr X Y) γ h
  let hVar := ((discreteNaturalModel.{v}).var Γ (π.arr X Y)).cast (π.arr_wk pXY X Y)
  let fWk := (f.wk pXY).cast (π.arr_wk pXY S A)
  let gWk := (g.wk pXY).cast (π.arr_wk pXY S B)
  let iWk := (i.wk pXY).cast (π.arr_wk pXY A X)
  let jWk := (j.wk pXY).cast (π.arr_wk pXY B X)
  have hHty : (discreteNaturalModel.{v}).wkTy pXY (htpyArr π ι (π.compFunc i f) (π.compFunc j g)) =
      htpyArr π ι (π.compFunc iWk fWk) (π.compFunc jWk gWk) := by
    rw [htpyArr_wk, π.compFunc_wk, π.compFunc_wk]
  let HWk := (H.wk pXY).cast hHty
  have hWhisker : htpyArr π ι (π.compFunc hVar (π.compFunc iWk fWk))
      (π.compFunc hVar (π.compFunc jWk gWk)) =
      htpyArr π ι (π.compFunc (π.compFunc hVar iWk) fWk)
        (π.compFunc (π.compFunc hVar jWk) gWk) := by
    rw [π.compFunc_assoc, π.compFunc_assoc]
  let body := mkCocone π ς ι fWk gWk (π.compFunc hVar iWk) (π.compFunc hVar jWk)
    ((whiskerLeftHtpy π ι hVar HWk).cast hWhisker)
  have hlam : discreteTmAt (coconeMap π ς ι f g i j H Y) γ h =
      discreteTmAt (body.cast (coconeTy_wk π ς ι pXY f g Y).symm) p :=
    congrFun (discreteTmAt_mkDiscreteTm (π.arr (π.arr X Y) (coconeTy π ς ι f g Y)) _ γ) h
  have hcast := discreteTmAt_cast (coconeTy_wk π ς ι pXY f g Y).symm body p
  have hfst : Sigma.fst (α := Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
        discreteTyAt B γ → discreteTyAt Y γ)
      (discreteTmAt (coconeMap π ς ι f g i j H Y) γ h) =
      ⟨discreteTmAt (π.compFunc hVar iWk) p, discreteTmAt (π.compFunc hVar jWk) p⟩ := by
    refine (congrArg (Sigma.fst (α := Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
      discreteTyAt B γ → discreteTyAt Y γ)) (hlam.trans hcast)).trans ?_
    refine (sigma_fst_eq_mp
      (congr_app_elem (coconeTy_wk π ς ι pXY f g Y).symm discretePtObj p)
      (fun ij ↦ ?_) _).trans
      ((discreteTmAt_pair_fst _ _ p).trans
        (discreteTmAt_pairProd (π.compFunc hVar iWk) (π.compFunc hVar jWk) p))
    let ij₀ : Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
      discreteTyAt B γ → discreteTyAt Y γ := ij
    have hend₁ := discreteCocone_endpoints (Y := (discreteNaturalModel.{v}).wkTy pXY Y)
      fWk gWk p ij₀
    have hend₂ := discreteCocone_endpoints f g γ ij₀
    have hf : id (α := discreteTyAt S γ → discreteTyAt A γ) (discreteTmAt fWk p) =
        discreteTmAt f γ :=
      (discreteTmAt_cast _ (f.wk pXY) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pXY f p))
    have hg : id (α := discreteTyAt S γ → discreteTyAt B γ) (discreteTmAt gWk p) =
        discreteTmAt g γ :=
      (discreteTmAt_cast _ (g.wk pXY) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pXY g p))
    refine congrArg (fun F : discreteTyAt S γ → Type v ↦ ∀ s, F s) (funext fun s ↦ ?_)
    exact congrArg (ULift.{v, 0} ∘ PLift) <|
      congrArg₂ Eq (((hend₁.1 s).trans (congrArg ij₀.1 (congrFun hf s))).trans (hend₂.1 s).symm)
        (((hend₁.2 s).trans (congrArg ij₀.2 (congrFun hg s))).trans (hend₂.2 s).symm)
  have hhVar : id (α := discreteTyAt X γ → discreteTyAt Y γ) (discreteTmAt hVar p) = h :=
    (discreteTmAt_cast _ ((discreteNaturalModel.{v}).var Γ (π.arr X Y)) p).trans
      ((eq_mp_self _ _).trans (discreteTmAt_var (π.arr X Y) γ h))
  have hiWk : id (α := discreteTyAt A γ → discreteTyAt X γ) (discreteTmAt iWk p) =
      discreteTmAt i γ :=
    (discreteTmAt_cast _ (i.wk pXY) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pXY i p))
  have hjWk : id (α := discreteTyAt B γ → discreteTyAt X γ) (discreteTmAt jWk p) =
      discreteTmAt j γ :=
    (discreteTmAt_cast _ (j.wk pXY) p).trans ((eq_mp_self _ _).trans (discreteTmAt_wk pXY j p))
  refine hfst.trans ?_
  refine sigma_mk_eq ?_ ?_
  · funext a
    refine (discreteTmAt_compFunc hVar iWk p a).trans ?_
    exact (congrFun hhVar _).trans (congrArg h (congrFun hiWk a))
  · refine (eq_mp_self _ _).trans ?_
    funext b
    refine (discreteTmAt_compFunc hVar jWk p b).trans ?_
    exact (congrFun hhVar _).trans (congrArg h (congrFun hjWk b))

lemma discretePushoutRel_wk {Δ Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)} (σ : Δ ⟶ Γ)
    {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B))
    (δ : Δ.obj discretePtObj) :
    @DiscretePushoutRel (discreteTyAt S (σ.app discretePtObj δ))
      (discreteTyAt A (σ.app discretePtObj δ)) (discreteTyAt B (σ.app discretePtObj δ))
      (discreteTmAt f (σ.app discretePtObj δ)) (discreteTmAt g (σ.app discretePtObj δ)) =
    @DiscretePushoutRel (discreteTyAt S (σ.app discretePtObj δ))
      (discreteTyAt A (σ.app discretePtObj δ)) (discreteTyAt B (σ.app discretePtObj δ))
      (discreteTmAt ((f.wk σ).cast (discretePiStructure.arr_wk σ S A)) δ)
      (discreteTmAt ((g.wk σ).cast (discretePiStructure.arr_wk σ S B)) δ) := by
  have hf : discreteTmAt ((f.wk σ).cast (discretePiStructure.arr_wk σ S A)) δ =
      discreteTmAt f (σ.app discretePtObj δ) :=
    (discreteTmAt_cast _ (f.wk σ) δ).trans ((eq_mp_self _ _).trans (discreteTmAt_wk σ f δ))
  have hg : discreteTmAt ((g.wk σ).cast (discretePiStructure.arr_wk σ S B)) δ =
      discreteTmAt g (σ.app discretePtObj δ) :=
    (discreteTmAt_cast _ (g.wk σ) δ).trans ((eq_mp_self _ _).trans (discreteTmAt_wk σ g δ))
  rw [hf, hg]

/-- Fiberwise quotient type realizing pushouts on `discreteNaturalModel`. -/
abbrev discretePushoutTy {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    (discreteNaturalModel.{v}).Ty Γ :=
  mkDiscreteTy fun γ ↦
    Quot (@DiscretePushoutRel (discreteTyAt S γ) (discreteTyAt A γ) (discreteTyAt B γ)
      (discreteTmAt f γ) (discreteTmAt g γ))

/-- Left cocone leg into `discretePushoutTy`. -/
abbrev discretePushoutInl {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr A (discretePushoutTy f g)) :=
  mkDiscreteTm _ fun _ a ↦ Quot.mk _ (Sum.inl a)

/-- Right cocone leg into `discretePushoutTy`. -/
abbrev discretePushoutInr {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr B (discretePushoutTy f g)) :=
  mkDiscreteTm _ fun _ b ↦ Quot.mk _ (Sum.inr b)

lemma discretePushoutInl_wk_val {Δ Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (σ : Δ ⟶ Γ) {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    σ ≫ (discretePushoutInl f g).val =
      (discretePushoutInl
        ((f.wk σ).cast (discretePiStructure.arr_wk σ S A))
        ((g.wk σ).cast (discretePiStructure.arr_wk σ S B))).val := by
  let f' := (f.wk σ).cast (discretePiStructure.arr_wk σ S A)
  let g' := (g.wk σ).cast (discretePiStructure.arr_wk σ S B)
  let hA : ∀ δ : Δ.obj discretePtObj,
      discreteTyAt (discretePiStructure.arr A (discretePushoutTy f g)) (σ.app discretePtObj δ) =
      discreteTyAt (discretePiStructure.arr ((discreteNaturalModel.{v}).wkTy σ A)
        (discretePushoutTy f' g')) δ :=
    fun δ ↦ congrArg (fun Y ↦ discreteTyAt A (σ.app discretePtObj δ) → Y)
      (congrArg Quot (discretePushoutRel_wk σ f g δ))
  exact discreteTm_wk_val_ext σ _ _ hA fun δ ↦
    (congrArg (Eq.mp (hA δ))
      (discreteTmAt_mkDiscreteTm (discretePiStructure.arr A (discretePushoutTy f g)) _ _)).trans <|
      (fun_eq_mp (congrArg Quot (discretePushoutRel_wk σ f g δ)) _).trans <|
        (funext fun a ↦ quot_mk_eq_mp (discretePushoutRel_wk σ f g δ) (Sum.inl a)).trans
          (discreteTmAt_mkDiscreteTm
            (discretePiStructure.arr ((discreteNaturalModel.{v}).wkTy σ A)
              (discretePushoutTy f' g'))
            (fun _ a ↦ Quot.mk _ (Sum.inl a)) δ).symm

lemma discretePushoutInr_wk_val {Δ Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    (σ : Δ ⟶ Γ) {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    σ ≫ (discretePushoutInr f g).val =
      (discretePushoutInr
        ((f.wk σ).cast (discretePiStructure.arr_wk σ S A))
        ((g.wk σ).cast (discretePiStructure.arr_wk σ S B))).val := by
  let f' := (f.wk σ).cast (discretePiStructure.arr_wk σ S A)
  let g' := (g.wk σ).cast (discretePiStructure.arr_wk σ S B)
  let hA : ∀ δ : Δ.obj discretePtObj,
      discreteTyAt (discretePiStructure.arr B (discretePushoutTy f g)) (σ.app discretePtObj δ) =
      discreteTyAt (discretePiStructure.arr ((discreteNaturalModel.{v}).wkTy σ B)
        (discretePushoutTy f' g')) δ :=
    fun δ ↦ congrArg (fun Y ↦ discreteTyAt B (σ.app discretePtObj δ) → Y)
      (congrArg Quot (discretePushoutRel_wk σ f g δ))
  exact discreteTm_wk_val_ext σ _ _ hA fun δ ↦
    (congrArg (Eq.mp (hA δ))
      (discreteTmAt_mkDiscreteTm (discretePiStructure.arr B (discretePushoutTy f g)) _ _)).trans <|
      (fun_eq_mp (congrArg Quot (discretePushoutRel_wk σ f g δ)) _).trans <|
        (funext fun b ↦ quot_mk_eq_mp (discretePushoutRel_wk σ f g δ) (Sum.inr b)).trans
          (discreteTmAt_mkDiscreteTm
            (discretePiStructure.arr ((discreteNaturalModel.{v}).wkTy σ B)
              (discretePushoutTy f' g'))
            (fun _ b ↦ Quot.mk _ (Sum.inr b)) δ).symm

/-- Gluing homotopy on `discretePushoutTy` induced by `Quot.sound`. -/
@[expose] def discretePushoutGlue {Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (v + 1)}
    {S A B : (discreteNaturalModel.{v}).Ty Γ}
    (f : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S A))
    (g : (discreteNaturalModel.{v}).Tm Γ (discretePiStructure.arr S B)) :
    (discreteNaturalModel.{v}).Tm Γ
      (htpyArr discretePiStructure discreteIdStructure
        (discretePiStructure.compFunc (discretePushoutInl f g) f)
        (discretePiStructure.compFunc (discretePushoutInr f g) g)) :=
  mkDiscreteTm _ fun γ s ↦
    ULift.up.{v, 0} <| PLift.up <| by
      refine (discreteTmAt_app
        (discretePiStructure.compFunc (discretePushoutInl f g) f) γ s).trans ?_
      refine (discreteTmAt_compFunc (discretePushoutInl f g) f γ s).trans ?_
      refine (congrFun (discreteTmAt_mkDiscreteTm
        (discretePiStructure.arr A (discretePushoutTy f g)) _ γ) _).trans ?_
      refine Eq.trans ?_
        ((discreteTmAt_app
          (discretePiStructure.compFunc (discretePushoutInr f g) g) γ s).trans
          ((discreteTmAt_compFunc (discretePushoutInr f g) g γ s).trans
            (congrFun (discreteTmAt_mkDiscreteTm
              (discretePiStructure.arr B (discretePushoutTy f g)) _ γ) _))).symm
      exact Quot.sound (@DiscretePushoutRel.glue
        (discreteTyAt S γ) (discreteTyAt A γ) (discreteTyAt B γ)
        (discreteTmAt f γ) (discreteTmAt g γ) s)

/-- Constructive `HomotopyPushoutStructure` on `discreteNaturalModel`, realized fiberwise by `Quot`
on `A γ ⊕ B γ`. -/
@[expose] def discreteHomotopyPushoutStructure :
    (discreteNaturalModel.{v}).HomotopyPushoutStructure
      discretePiStructure discreteSigmaStructure discreteIdStructure where
  pushout f g := discretePushoutTy f g
  pushout_wk := by
    intro Δ Γ σ S A B f g
    exact discreteTy_ext fun δ ↦ congrArg Quot (discretePushoutRel_wk σ f g δ)
  inl f g := discretePushoutInl f g
  inr f g := discretePushoutInr f g
  inl_wk_val := by
    intro Δ Γ σ S A B f g
    exact discretePushoutInl_wk_val σ f g
  inr_wk_val := by
    intro Δ Γ σ S A B f g
    exact discretePushoutInr_wk_val σ f g
  glue f g := discretePushoutGlue f g
  glue_wk_val := by
    intro Δ Γ σ S A B f g
    let f' := (f.wk σ).cast (discretePiStructure.arr_wk σ S A)
    let g' := (g.wk σ).cast (discretePiStructure.arr_wk σ S B)
    have hP : (discreteNaturalModel.{v}).wkTy σ (discretePushoutTy f g) =
        discretePushoutTy f' g' :=
      discreteTy_ext fun δ ↦ congrArg Quot (discretePushoutRel_wk σ f g δ)
    have hTy : (discreteNaturalModel.{v}).wkTy σ
        (htpyArr discretePiStructure discreteIdStructure
          (discretePiStructure.compFunc (discretePushoutInl f g) f)
          (discretePiStructure.compFunc (discretePushoutInr f g) g)) =
        htpyArr discretePiStructure discreteIdStructure
          (discretePiStructure.compFunc (discretePushoutInl f' g') f')
          (discretePiStructure.compFunc (discretePushoutInr f' g') g') := by
      rw [htpyArr_wk]
      refine htpyArr_congr discretePiStructure discreteIdStructure rfl hP ?_ ?_
      · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
        exact discretePiStructure.compFunc_val_congr rfl rfl hP
          (discretePushoutInl_wk_val σ f g) rfl
      · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
        exact discretePiStructure.compFunc_val_congr rfl rfl hP
          (discretePushoutInr_wk_val σ f g) rfl
    exact discreteTm_wk_val_ext σ _ _
      (fun δ ↦ congr_app_elem hTy discretePtObj δ)
      fun _ ↦ funext fun _ ↦ ULift.ext (PLift.ext (Subsingleton.elim _ _))
  isPushout {Γ} {S A B} f g Y := by
    let π := discretePiStructure.{v}; let ς := discreteSigmaStructure.{v}
    let ι := discreteIdStructure.{v}; let P := discretePushoutTy f g
    let inlTm := discretePushoutInl f g; let inrTm := discretePushoutInr f g
    let glueTm := discretePushoutGlue f g
    let cmap := coconeMap π ς ι f g inlTm inrTm glueTm Y
    let fstC (γ : Γ.obj discretePtObj)
        (c : discreteTyAt (coconeTy π ς ι f g Y) γ) :
        Σ _ : discreteTyAt A γ → discreteTyAt Y γ, discreteTyAt B γ → discreteTyAt Y γ :=
      Sigma.fst c
    let hrel : ∀ (γ : Γ.obj discretePtObj) (c : discreteTyAt (coconeTy π ς ι f g Y) γ)
        (x y : discreteTyAt A γ ⊕ discreteTyAt B γ),
        @DiscretePushoutRel (discreteTyAt S γ) (discreteTyAt A γ) (discreteTyAt B γ)
          (discreteTmAt f γ) (discreteTmAt g γ) x y →
        Sum.elim (fstC γ c).1 (fstC γ c).2 x = Sum.elim (fstC γ c).1 (fstC γ c).2 y := by
      intro γ c _ _ ⟨s⟩
      let c₀ : Σ ij : (Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
        discreteTyAt B γ → discreteTyAt Y γ), _ := c
      have hend := discreteCocone_endpoints f g γ c₀.1
      have hc : ULift.{v, 0} (PLift _) := c₀.2 s
      exact (hend.1 s).symm.trans (hc.down.down.trans (hend.2 s))
    let cgFn : ∀ γ : Γ.obj discretePtObj,
        discreteTyAt (π.arr (coconeTy π ς ι f g Y) (π.arr P Y)) γ :=
      fun γ ↦ id (α := discreteTyAt (coconeTy π ς ι f g Y) γ → discreteTyAt P γ → discreteTyAt Y γ)
        fun c ↦ Quot.lift (Sum.elim (fstC γ c).1 (fstC γ c).2) (hrel γ c)
    let cogap : (discreteNaturalModel.{v}).Tm Γ (π.arr (coconeTy π ς ι f g Y) (π.arr P Y)) :=
      mkDiscreteTm _ cgFn
    have hsec : π.compFunc cmap cogap = π.idFunc (coconeTy π ς ι f g Y) := by
      refine (discreteTmEquiv Γ _).injective (funext fun γ ↦ funext fun c ↦ ?_)
      refine (discreteTmAt_compFunc cmap cogap γ c).trans ?_
      refine Eq.trans ?_ (discreteTmAt_idFunc (coconeTy π ς ι f g Y) γ c).symm
      let c₀ : Σ ij : (Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
        discreteTyAt B γ → discreteTyAt Y γ), _ := c
      have hcg : id (α := discreteTyAt P γ → discreteTyAt Y γ) (discreteTmAt cogap γ c) =
          Quot.lift (Sum.elim c₀.1.1 c₀.1.2) (hrel γ c) :=
        congrFun (discreteTmAt_mkDiscreteTm (π.arr (coconeTy π ς ι f g Y) (π.arr P Y)) cgFn γ) c
      have hinl_a : ∀ a, id (α := discreteTyAt A γ → discreteTyAt P γ) (discreteTmAt inlTm γ) a =
          Quot.mk (@DiscretePushoutRel (discreteTyAt S γ) (discreteTyAt A γ) (discreteTyAt B γ)
            (discreteTmAt f γ) (discreteTmAt g γ)) (Sum.inl a) :=
        fun a ↦ congrFun (discreteTmAt_mkDiscreteTm (π.arr A P) _ γ) a
      have hinr_b : ∀ b, id (α := discreteTyAt B γ → discreteTyAt P γ) (discreteTmAt inrTm γ) b =
          Quot.mk (@DiscretePushoutRel (discreteTyAt S γ) (discreteTyAt A γ) (discreteTyAt B γ)
            (discreteTmAt f γ) (discreteTmAt g γ)) (Sum.inr b) :=
        fun b ↦ congrFun (discreteTmAt_mkDiscreteTm (π.arr B P) _ γ) b
      have h1 : fstC γ (discreteTmAt cmap γ (discreteTmAt cogap γ c)) = c₀.1 := by
        refine (discreteCoconeMap_fst f g inlTm inrTm glueTm γ (discreteTmAt cogap γ c)).trans ?_
        refine sigma_mk_eq (funext fun a ↦ ?_) ((eq_mp_self _ _).trans (funext fun b ↦ ?_))
        · exact (congrFun hcg (discreteTmAt inlTm γ a)).trans
            (congrArg (Quot.lift (Sum.elim c₀.1.1 c₀.1.2) (hrel γ c)) (hinl_a a))
        · exact (congrFun hcg (discreteTmAt inrTm γ b)).trans
            (congrArg (Quot.lift (Sum.elim c₀.1.1 c₀.1.2) (hrel γ c)) (hinr_b b))
      exact @sigma_ext_subsingleton _ _
        (fun ij ↦ discreteHtpyArr_subsingleton _ _ (discreteMkExt _ γ ij)) _ c h1
    have hretr : π.compFunc cogap cmap = π.idFunc (π.arr P Y) := by
      refine (discreteTmEquiv Γ _).injective ?_
      funext γ h
      let h₀ : discreteTyAt P γ → discreteTyAt Y γ := h
      refine (discreteTmAt_compFunc cogap cmap γ h).trans ?_
      refine Eq.trans ?_ (discreteTmAt_idFunc (π.arr P Y) γ h).symm
      have hcg : id (α := discreteTyAt P γ → discreteTyAt Y γ)
          (discreteTmAt cogap γ (discreteTmAt cmap γ h)) = _ :=
        congrFun (discreteTmAt_mkDiscreteTm (π.arr (coconeTy π ς ι f g Y) (π.arr P Y)) cgFn γ)
          (discreteTmAt cmap γ h)
      have hcmap := discreteCoconeMap_fst f g inlTm inrTm glueTm γ h
      refine hcg.trans (funext fun q ↦ Quot.inductionOn q fun x ↦ ?_)
      cases x with
      | inl a =>
        exact (congrFun (congrArg Sigma.fst hcmap) a).trans
          (congrArg h₀ (congrFun (discreteTmAt_mkDiscreteTm (π.arr A P) _ γ) a))
      | inr b =>
        exact (congrFun (congrArg (fun p : Σ _ : discreteTyAt A γ → discreteTyAt Y γ,
          discreteTyAt B γ → discreteTyAt Y γ ↦ p.2) hcmap) b).trans
          (congrArg h₀ (congrFun (discreteTmAt_mkDiscreteTm (π.arr B P) _ γ) b))
    let M := discreteNaturalModel.{v}
    let pBA := M.proj Γ (π.arr (coconeTy π ς ι f g Y) (π.arr P Y))
    have hsecTy : M.wkTy (M.sec cogap)
        (htpyArr π ι
          (π.compFunc ((cmap.wk pBA).cast (π.arr_wk pBA _ _))
            ((M.var Γ _).cast (π.arr_wk pBA _ _)))
          (π.idFunc (M.wkTy pBA _))) =
        htpyArr π ι (π.idFunc (coconeTy π ς ι f g Y)) (π.idFunc (coconeTy π ς ι f g Y)) := by
      rw [htpyArr_wk]
      refine htpyArr_congr π ι (M.wkTy_sec_proj cogap _) (M.wkTy_sec_proj cogap _) ?_ ?_
      · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
        refine (π.compFunc_val_congr (M.wkTy_sec_proj cogap _) (M.wkTy_sec_proj cogap _)
          (M.wkTy_sec_proj cogap _) ?_
          (by rw [Tm.cast_val]; exact M.sec_var_val cogap)).trans (congrArg Tm.val hsec)
        rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, Tm.wk_val]
        exact M.sec_proj_assoc cogap cmap.val
      · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
        exact π.idFunc_val_congr (M.wkTy_sec_proj cogap _)
    have hretrTy : M.wkTy (M.sec cogap)
        (htpyArr π ι
          (π.compFunc ((M.var Γ _).cast (π.arr_wk pBA _ _))
            ((cmap.wk pBA).cast (π.arr_wk pBA _ _)))
          (π.idFunc (M.wkTy pBA _))) =
        htpyArr π ι (π.idFunc (π.arr P Y)) (π.idFunc (π.arr P Y)) := by
      rw [htpyArr_wk]
      refine htpyArr_congr π ι (M.wkTy_sec_proj cogap _) (M.wkTy_sec_proj cogap _) ?_ ?_
      · rw [Tm.cast_val, Tm.wk_val, compFunc_wk_val]
        refine (π.compFunc_val_congr (M.wkTy_sec_proj cogap _) (M.wkTy_sec_proj cogap _)
          (M.wkTy_sec_proj cogap _) (by rw [Tm.cast_val]; exact M.sec_var_val cogap) ?_).trans
          (congrArg Tm.val hretr)
        rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, Tm.wk_val]
        exact M.sec_proj_assoc cogap cmap.val
      · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
        exact π.idFunc_val_congr (M.wkTy_sec_proj cogap _)
    exact ⟨ς.pairProd
      (ς.pair cogap ((reflHtpy π ι (π.idFunc _)).cast hsecTy.symm))
      (ς.pair cogap ((reflHtpy π ι (π.idFunc _)).cast hretrTy.symm))⟩

/-- Small set-level natural model classifying `Type u`-valued families inside `Type (u + 2)` so it
lives in the same presheaf category as `discreteNaturalModel.{u + 1}`. -/
abbrev discreteSmallNaturalModel : NaturalCwF.{u + 2, 0, 0} (Discrete PUnit.{1}) where
  tyObj := (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (ULift.{u + 2, u + 1} (Type u))
  tmObj := (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (ULift.{u + 2, u + 1} (Σ A : Type u, A))
  tp :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up p.down.1
      naturality := fun _ _ _ ↦ rfl }

lemma ulift_sigma_eta {T : Type u} (p : Σ B : Type (u + 1), B)
    (hp : p.1 = ULift.{u + 1, u} T) :
    (⟨ULift.{u + 1, u} T, ULift.up (Eq.mp hp p.2).down⟩ : Σ B : Type (u + 1), B) = p := by
  rcases p with ⟨B, b⟩; dsimp at hp; subst hp; rcases b with ⟨_⟩; rfl

lemma ulift_sigma_uniq {T : Type u} (q : ULift.{u + 2, u + 1} (Σ A : Type u, A))
    (p : Σ B : Type (u + 1), B) (hp : p.1 = ULift.{u + 1, u} T)
    (h₁ : (⟨ULift.{u + 1, u} q.down.1, ULift.up q.down.2⟩ : Σ B : Type (u + 1), B) = p)
    (h₂ : q.down.1 = T) : q = ULift.up ⟨T, (Eq.mp hp p.2).down⟩ := by
  rcases q with ⟨⟨A, a⟩⟩; dsimp at h₁ h₂; subst h₂; subst h₁
  have hr : hp = rfl := Subsingleton.elim _ _; subst hr; rfl

/-- Cumulative universe lift `discreteSmallNaturalModel.{u} → discreteNaturalModel.{u + 1}`
embedding `Type u` into `Type (u + 1)` via `ULift`. -/
@[expose] def discreteCumulativeLift :
    CumulativeLift (discreteSmallNaturalModel.{u}) (discreteNaturalModel.{u + 1}) where
  liftTyMor :=
    { app := fun _ ↦ TypeCat.ofHom fun T ↦ ULift.{u + 1, u} T.down, naturality := fun _ _ _ ↦ rfl }
  liftTmMor :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ⟨ULift.{u + 1, u} p.down.1, ULift.up p.down.2⟩
      naturality := fun _ _ _ ↦ rfl }
  isPullback_lift :=
    { w := rfl
      isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
        (fun s ↦ (constPshEquiv s.pt (ULift.{u + 2, u + 1} (Σ A : Type u, A))).symm fun x ↦
          let T : Type u := (s.snd.app discretePtObj x).down
          let p : Σ B : Type (u + 1), B := s.fst.app discretePtObj x
          have hp : p.1 = ULift.{u + 1, u} T := congr_app_elem s.condition discretePtObj x
          ULift.up ⟨T, (Eq.mp hp p.2).down⟩)
        (fun s ↦ (constPshEquiv s.pt (Σ B : Type (u + 1), B)).injective <| funext fun x ↦
          ulift_sigma_eta (s.fst.app discretePtObj x)
            (congr_app_elem s.condition discretePtObj x))
        (fun s ↦ (constPshEquiv s.pt _).injective rfl)
        (fun s m hm₁ hm₂ ↦ (constPshEquiv s.pt _).injective <| funext fun x ↦
          ulift_sigma_uniq (m.app discretePtObj x) (s.fst.app discretePtObj x)
            (congr_app_elem s.condition discretePtObj x) (congr_app_elem hm₁ discretePtObj x)
            (congrArg ULift.down (congr_app_elem hm₂ discretePtObj x)))⟩ }
  uPt := (constPshEquiv (ptPsh.{u + 2} (Discrete PUnit.{1})) (Type (u + 1))).symm (fun _ ↦ Type u)
  codeEquiv Γ :=
    { toFun := fun A ↦ mkDiscreteTm (mkDiscreteTy fun _ ↦ Type u)
        fun γ ↦ (A.app discretePtObj γ).down
      invFun := fun c ↦ (constPshEquiv Γ (ULift.{u + 2, u + 1} (Type u))).symm
        fun γ ↦ ULift.up (discreteTmAt c γ)
      left_inv := fun _ ↦ (constPshEquiv Γ _).injective (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Tm.ext <| discreteTm_val_ext rfl fun _ ↦
        (eq_mp_self _ _).trans (discreteTmAt_mkDiscreteTm _ _ _) }
  code_wk_val := by
    intro Δ Γ σ A
    refine discreteTm_wk_val_ext σ _ _ (fun _ ↦ rfl) fun δ ↦ ?_
    let u₀ := (constPshEquiv (ptPsh.{u + 2} (Discrete PUnit.{1})) (Type (u + 1))).symm
      (fun _ ↦ Type u)
    have h₁ := discreteTmAt_mkDiscreteTm (toPtPsh Γ ≫ u₀)
      (fun γ ↦ (A.app discretePtObj γ).down) (σ.app discretePtObj δ)
    have h₂ := discreteTmAt_mkDiscreteTm (toPtPsh Δ ≫ u₀)
      (fun δ' ↦ (((discreteSmallNaturalModel.{u}).wkTy σ A).app discretePtObj δ').down) δ
    exact (eq_mp_self _ _).trans (h₁.trans h₂.symm)
  liftTm_tp_decode c t := by
    ext j x; exact congrArg (fun T ↦ ULift.{u + 1, u} T.down) (congr_app_elem t.over j x)

/-- Sharpness of higher-groupoid semantics for Voevodsky univalence: the set-level cumulative lift
`discreteCumulativeLift` (whose identity types satisfy UIP) is **not** univalent. -/
theorem not_isUnivalent_discreteCumulativeLift :
    ¬ (discreteCumulativeLift.{u}).IsUnivalent (discretePiStructure.{u + 1})
      (discreteSigmaStructure.{u + 1}) (discreteIdStructure.{u + 1}) := by
  intro huniv
  let M₀ := discreteSmallNaturalModel.{u}; let M₁ := discreteNaturalModel.{u + 1}
  let L := discreteCumulativeLift.{u}; let π₁ := discretePiStructure.{u + 1}
  let ς₁ := discreteSigmaStructure.{u + 1}; let ι₁ := discreteIdStructure.{u + 1}
  let Γ : (Discrete PUnit.{1})ᵒᵖ ⥤ Type (u + 2) := ptPsh.{u + 2} (Discrete PUnit.{1})
  let boolSmall : M₀.Ty Γ := (constPshEquiv Γ _).symm fun _ ↦ ULift.up (ULift.{u, 0} Bool)
  let c : M₁.Tm Γ (L.univTy Γ) := L.code boolSmall
  have helEq : L.el c = mkDiscreteTy (Γ := Γ) fun _ ↦ ULift.{u + 1, u} (ULift.{u, 0} Bool) := by
    rw [L.el_code]; exact discreteTy_ext fun _ ↦ rfl
  let B := mkDiscreteTy (Γ := Γ) fun _ ↦ ULift.{u + 1, u} (ULift.{u, 0} Bool)
  let negB : M₁.Tm Γ (π₁.arr B B) :=
    mkDiscreteTm (π₁.arr B B) fun _ x ↦ ULift.up (ULift.up (!x.down.down))
  have hneg_at : ∀ γ (b : Bool),
      discreteTmAt negB γ (ULift.up (ULift.up b)) = ULift.up (ULift.up (!b)) :=
    fun γ b ↦ congrFun (discreteTmAt_mkDiscreteTm (π₁.arr B B) _ γ) (ULift.up (ULift.up b))
  have hinvB : π₁.compFunc negB negB = π₁.idFunc B :=
    (discreteTmEquiv Γ (π₁.arr B B)).injective <| funext fun γ ↦ funext fun ⟨⟨b⟩⟩ ↦
      (discreteTmAt_compFunc negB negB γ (ULift.up (ULift.up b))).trans <|
        (congrArg (discreteTmAt negB γ) (hneg_at γ b)).trans <| (hneg_at γ (!b)).trans <|
          (congrArg (fun x ↦ ULift.up (ULift.up x)) (Bool.not_not b)).trans
            (discreteTmAt_idFunc B γ (ULift.up (ULift.up b))).symm
  let negMap : M₁.Tm Γ (π₁.arr (L.el c) (L.el c)) := negB.cast (by rw [helEq])
  have hinv : π₁.compFunc negMap negMap = π₁.idFunc (L.el c) :=
    Tm.ext <| (π₁.compFunc_val_congr helEq helEq helEq (g₂ := negB) (f₂ := negB)
      (Tm.cast_val _ _) (Tm.cast_val _ _)).trans <|
      (congrArg Tm.val hinvB).trans (π₁.idFunc_val_congr helEq.symm)
  have heq_map : (π₁.idFunc (L.el c)).val = negMap.val :=
    congrArg Tm.val (eq_idFunc_of_isUnivalent_subsingleton_refl L π₁ ς₁ ι₁ huniv c
      (discreteId_subsingleton_refl c) (fun p ↦ discreteId_eq_of_tm p) negMap hinv)
  have heq_B : (π₁.idFunc B).val = negB.val := (π₁.idFunc_val_congr helEq.symm).trans heq_map
  have hfn : discreteTmAt (π₁.idFunc B) PUnit.unit (ULift.up (ULift.up true)) =
      discreteTmAt negB PUnit.unit (ULift.up (ULift.up true)) :=
    congrFun (congrArg (fun t ↦ discreteTmAt t PUnit.unit) (Tm.ext heq_B))
      (ULift.up (ULift.up true))
  have htf : true = false :=
    congrArg (fun z : ULift.{u + 1, u} (ULift.{u, 0} Bool) ↦ z.down.down)
      ((discreteTmAt_idFunc B PUnit.unit (ULift.up (ULift.up true))).symm.trans
        (hfn.trans (hneg_at PUnit.unit true)))
  exact Bool.noConfusion htf

end DiscreteModel

end NaturalCwF

end PaperLib.CategoryTheory
