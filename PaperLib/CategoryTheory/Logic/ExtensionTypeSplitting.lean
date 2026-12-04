module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Universe Splitting and Strict Substitution Stability of Extension Type Formers

This module develops the categorical coherence theory of Tarski universe splittings (after
Voevodsky, Lumsdaine–Warren, Awodey, and Kapulkin–Lumsdaine) for dependent extension type formers
along a fixed shape morphism `j : φ ⟶ ψ` in a cartesian monoidal category:

1. **Split Tarski universes**:
   `CategoryTheory.SplitUniverse` equips a universal morphism `π : UEl ⟶ U` with distinguished
   comprehension pullbacks `compObj A ⟶ Γ` and strict code substitution `reind σ A = σ ≫ A`,
   yielding split cartesian lifts `qMap` and section classification `sectionEquivTerm`.
2. **Generic-context splitting of extension types**:
   `CategoryTheory.ExtInput`, `CategoryTheory.ExtIntroInput`, and
   `CategoryTheory.SplitExtensionStructure` represent extension formation and introduction data via
   generic contexts `UExt` and `ULam` fitting into a pullback square over `π : UEl ⟶ U`.
3. **Strict substitution stability and computation rules**:
   `CategoryTheory.SplitExtensionStructure.reind_extForm`,
   `CategoryTheory.SplitExtensionStructure.reind_extLam`,
   `CategoryTheory.SplitExtensionStructure.reind_extApp`, together with the boundary computation
   rule `extApp_comp_shape`, the `β`-rule `extApp_extLam`, the `η`-rule `extLam_decodeTerm`, and a
   concrete nontrivial instantiation on the Tarski universe `tarskiTypeSplitUniverse` of small
   types in `Type (u + 1)`.

## Main declarations

* `CategoryTheory.SplitUniverse`, `CategoryTheory.SplitUniverse.reind`,
  `CategoryTheory.SplitUniverse.qMap`, `CategoryTheory.SplitUniverse.sectionEquivTerm`.
* `CategoryTheory.ExtInput`, `CategoryTheory.ExtIntroInput`,
  `CategoryTheory.SplitExtensionStructure`.
* `CategoryTheory.SplitExtensionStructure.extForm`,
  `CategoryTheory.SplitExtensionStructure.extLam`,
  `CategoryTheory.SplitExtensionStructure.extApp`,
  `CategoryTheory.SplitExtensionStructure.reind_extForm`,
  `CategoryTheory.SplitExtensionStructure.reind_extLam`,
  `CategoryTheory.SplitExtensionStructure.reind_extApp`,
  `CategoryTheory.SplitExtensionStructure.extApp_comp_shape`,
  `CategoryTheory.SplitExtensionStructure.extApp_extLam`,
  `CategoryTheory.SplitExtensionStructure.extLam_decodeTerm`.
* `CategoryTheory.tarskiTypeSplitUniverse`,
  `CategoryTheory.tarskiTypeSplitExtensionStructure`,
  `CategoryTheory.exists_nontrivial_tarskiTypeSplitExtensionStructure`.
-/

public section

universe v u

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory

section SplitTarskiUniverse

variable {C : Type u} [Category.{v} C]

/-- A split Tarski universe in a category `C` consists of a universal morphism `π : UEl ⟶ U`
equipped with a chosen pullback comprehension square `(gen A, disp A, π, A)` for every context
`Γ : C` and code `A : Γ ⟶ U`. -/
structure SplitUniverse (C : Type u) [Category.{v} C] where
  /-- The universe object `U` classifying small families. -/
  U : C
  /-- The universal total object `UEl` over `U`. -/
  UEl : C
  /-- The universal display morphism `π : UEl ⟶ U`. -/
  π : UEl ⟶ U
  /-- Chosen comprehension object `Γ.A` for a code `A : Γ ⟶ U`. -/
  compObj : ∀ {Γ : C}, (Γ ⟶ U) → C
  /-- Chosen display projection `p_A : Γ.A ⟶ Γ`. -/
  disp : ∀ {Γ : C} (A : Γ ⟶ U), compObj A ⟶ Γ
  /-- Chosen generic projection `q_A : Γ.A ⟶ UEl`. -/
  gen : ∀ {Γ : C} (A : Γ ⟶ U), compObj A ⟶ UEl
  /-- Distinguished pullback property witnessing `Γ.A ≅ Γ ×_U UEl`. -/
  isPullback : ∀ {Γ : C} (A : Γ ⟶ U), IsPullback (gen A) (disp A) π A

namespace SplitUniverse

variable (S : SplitUniverse C)

/-- Strict substitution of a type code `A : Γ ⟶ S.U` along `σ : Δ ⟶ Γ`, defined on the nose by
precomposition `σ ≫ A`. -/
def reind {Δ Γ : C} (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) : Δ ⟶ S.U :=
  σ ≫ A

lemma reind_def {Δ Γ : C} (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.reind σ A = σ ≫ A := by
  rfl

@[simp]
lemma reind_id {Γ : C} (A : Γ ⟶ S.U) :
    S.reind (𝟙 Γ) A = A := by
  change 𝟙 Γ ≫ A = A
  exact Category.id_comp A

@[simp]
lemma reind_comp {Θ Δ Γ : C} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.reind (τ ≫ σ) A = S.reind τ (S.reind σ A) := by
  change (τ ≫ σ) ≫ A = τ ≫ σ ≫ A
  exact Category.assoc τ σ A

/-- Canonical split cartesian lift `q_σ : Δ.(σ*A) ⟶ Γ.A` over a context morphism `σ : Δ ⟶ Γ`. -/
noncomputable def qMap {Δ Γ : C} (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.compObj (S.reind σ A) ⟶ S.compObj A :=
  (S.isPullback A).lift (S.gen (S.reind σ A)) (S.disp (S.reind σ A) ≫ σ)
    (by
      rw [Category.assoc]
      exact (S.isPullback (S.reind σ A)).w)

@[simp]
lemma qMap_gen {Δ Γ : C} (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.qMap σ A ≫ S.gen A = S.gen (S.reind σ A) :=
  (S.isPullback A).lift_fst _ _ _

@[simp]
lemma qMap_disp {Δ Γ : C} (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.qMap σ A ≫ S.disp A = S.disp (S.reind σ A) ≫ σ :=
  (S.isPullback A).lift_snd _ _ _

private lemma eqToHom_compObj_gen {Γ : C} {A₁ A₂ : Γ ⟶ S.U} (h : A₁ = A₂) :
    eqToHom (congrArg S.compObj h) ≫ S.gen A₂ = S.gen A₁ := by
  subst h
  exact Category.id_comp _

private lemma eqToHom_compObj_disp {Γ : C} {A₁ A₂ : Γ ⟶ S.U} (h : A₁ = A₂) :
    eqToHom (congrArg S.compObj h) ≫ S.disp A₂ = S.disp A₁ := by
  subst h
  exact Category.id_comp _

/-- Identity coherence for split cartesian lifts `qMap`. -/
theorem qMap_id {Γ : C} (A : Γ ⟶ S.U) :
    S.qMap (𝟙 Γ) A = eqToHom (congrArg S.compObj (S.reind_id A)) := by
  apply (S.isPullback A).hom_ext
  · rw [qMap_gen, eqToHom_compObj_gen S (S.reind_id A)]
  · rw [qMap_disp, Category.comp_id, eqToHom_compObj_disp S (S.reind_id A)]

/-- Composition coherence for split cartesian lifts `qMap`. -/
theorem qMap_comp {Θ Δ Γ : C} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (A : Γ ⟶ S.U) :
    S.qMap (τ ≫ σ) A =
      eqToHom (congrArg S.compObj (S.reind_comp τ σ A)) ≫
        S.qMap τ (S.reind σ A) ≫ S.qMap σ A := by
  apply (S.isPullback A).hom_ext
  · rw [qMap_gen, Category.assoc, Category.assoc, qMap_gen, qMap_gen,
      eqToHom_compObj_gen S (S.reind_comp τ σ A)]
  · rw [qMap_disp, Category.assoc, Category.assoc, qMap_disp, ← Category.assoc (S.qMap τ _),
      qMap_disp, ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _),
      eqToHom_compObj_disp S (S.reind_comp τ σ A), Category.assoc]

/-- Equivalence between sections `s : Γ ⟶ Γ.A` of the display morphism `disp A` and classifying
term morphisms `t : Γ ⟶ S.UEl` satisfying `t ≫ S.π = A`. -/
noncomputable def sectionEquivTerm {Γ : C} (A : Γ ⟶ S.U) :
    { s : Γ ⟶ S.compObj A // s ≫ S.disp A = 𝟙 Γ } ≃ { t : Γ ⟶ S.UEl // t ≫ S.π = A } where
  toFun s := ⟨s.1 ≫ S.gen A, by rw [Category.assoc, (S.isPullback A).w, ← Category.assoc, s.2,
    Category.id_comp]⟩
  invFun t := ⟨(S.isPullback A).lift t.1 (𝟙 Γ) (by rw [Category.id_comp]; exact t.2),
    (S.isPullback A).lift_snd _ _ _⟩
  left_inv s := by
    ext1
    apply (S.isPullback A).hom_ext
    · exact (S.isPullback A).lift_fst _ _ _
    · rw [(S.isPullback A).lift_snd, s.2]
  right_inv t := by
    ext1
    exact (S.isPullback A).lift_fst _ _ _

end SplitUniverse

end SplitTarskiUniverse

section GenericExtensionSplitting

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Formation input data `(A, a)` at context `Γ` for an extension type along a shape morphism
`j : φ ⟶ ψ` relative to a split universe `S`: a family code `fam : Γ ⊗ ψ ⟶ S.U` and a partial
section classified by `partialTerm : Γ ⊗ φ ⟶ S.UEl` over `(Γ ◁ j) ≫ fam`. -/
@[ext]
structure ExtInput (S : SplitUniverse C) {φ ψ : C} (j : φ ⟶ ψ) (Γ : C) where
  /-- Code `A : Γ ⊗ ψ ⟶ S.U` of the family over `Γ ⊗ ψ`. -/
  fam : Γ ⊗ ψ ⟶ S.U
  /-- Classifying morphism `a : Γ ⊗ φ ⟶ S.UEl` of the partial section on `Γ ⊗ φ`. -/
  partialTerm : Γ ⊗ φ ⟶ S.UEl
  /-- Typing equation `a ≫ π = (Γ ◁ j) ≫ A`. -/
  partial_over : partialTerm ≫ S.π = (Γ ◁ j) ≫ fam

namespace ExtInput

variable {S : SplitUniverse C} {φ ψ : C} {j : φ ⟶ ψ}

/-- Substitution of extension-formation input data along a context morphism `σ : Δ ⟶ Γ`. -/
def reind {Δ Γ : C} (σ : Δ ⟶ Γ) (I : ExtInput S j Γ) : ExtInput S j Δ where
  fam := (σ ▷ ψ) ≫ I.fam
  partialTerm := (σ ▷ φ) ≫ I.partialTerm
  partial_over := by
    rw [Category.assoc, I.partial_over, ← Category.assoc, ← whisker_exchange, Category.assoc]

@[simp]
lemma reind_id {Γ : C} (I : ExtInput S j Γ) :
    I.reind (𝟙 Γ) = I := by
  ext <;> simp [reind]

@[simp]
lemma reind_comp {Θ Δ Γ : C} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (I : ExtInput S j Γ) :
    I.reind (τ ≫ σ) = (I.reind σ).reind τ := by
  ext <;> simp [reind]

end ExtInput

/-- Introduction input data `(A, a, b)` at context `Γ` for an extension type along `j : φ ⟶ ψ`:
formation data `(A, a)` together with a total section `totalTerm : Γ ⊗ ψ ⟶ S.UEl` over `A` whose
restriction along `Γ ◁ j` strictly equals `a`. -/
@[ext]
structure ExtIntroInput (S : SplitUniverse C) {φ ψ : C} (j : φ ⟶ ψ) (Γ : C) where
  /-- Underlying extension-formation input `(A, a)`. -/
  toInput : ExtInput S j Γ
  /-- Classifying morphism `b : Γ ⊗ ψ ⟶ S.UEl` of the total section on `Γ ⊗ ψ`. -/
  totalTerm : Γ ⊗ ψ ⟶ S.UEl
  /-- Typing equation `b ≫ π = A`. -/
  total_over : totalTerm ≫ S.π = toInput.fam
  /-- Strict boundary agreement `(Γ ◁ j) ≫ b = a`. -/
  total_extends : (Γ ◁ j) ≫ totalTerm = toInput.partialTerm

namespace ExtIntroInput

variable {S : SplitUniverse C} {φ ψ : C} {j : φ ⟶ ψ}

/-- Substitution of extension-introduction data along a context morphism `σ : Δ ⟶ Γ`. -/
def reind {Δ Γ : C} (σ : Δ ⟶ Γ) (B : ExtIntroInput S j Γ) : ExtIntroInput S j Δ where
  toInput := B.toInput.reind σ
  totalTerm := (σ ▷ ψ) ≫ B.totalTerm
  total_over := by
    dsimp [ExtInput.reind]
    rw [Category.assoc, B.total_over]
  total_extends := by
    dsimp [ExtInput.reind]
    rw [← Category.assoc, whisker_exchange, Category.assoc, B.total_extends]

@[simp]
lemma reind_toInput {Δ Γ : C} (σ : Δ ⟶ Γ) (B : ExtIntroInput S j Γ) :
    (B.reind σ).toInput = B.toInput.reind σ := by
  rfl

@[simp]
lemma reind_id {Γ : C} (B : ExtIntroInput S j Γ) :
    B.reind (𝟙 Γ) = B := by
  ext
  · simp [reind]
  · simp [reind]
  · simp [reind]

@[simp]
lemma reind_comp {Θ Δ Γ : C} (τ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) (B : ExtIntroInput S j Γ) :
    B.reind (τ ≫ σ) = (B.reind σ).reind τ := by
  ext
  · simp [reind]
  · simp [reind]
  · simp [reind]

end ExtIntroInput

/-- A generic-context splitting of extension types along `j : φ ⟶ ψ` over a split universe `S`
consists of generic contexts `UExt` and `ULam` naturally representing `ExtInput S j` and
`ExtIntroInput S j`, together with classifying morphisms `extCode : UExt ⟶ S.U` and
`lamCode : ULam ⟶ S.UEl` exhibiting `ULam ⟶ UExt` as a pullback of `S.π : S.UEl ⟶ S.U`. -/
structure SplitExtensionStructure (S : SplitUniverse C) {φ ψ : C} (j : φ ⟶ ψ) where
  /-- Generic context `U^{Ext@j}` classifying formation inputs `(A, a)`. -/
  UExt : C
  /-- Generic context `U^{λ@j}` classifying introduction inputs `(A, a, b)`. -/
  ULam : C
  /-- Forgetful projection `U^{λ@j} ⟶ U^{Ext@j}`. -/
  uLamProj : ULam ⟶ UExt
  /-- Natural representation equivalence `ExtInput S j Γ ≃ (Γ ⟶ UExt)`. -/
  reprExt : ∀ (Γ : C), ExtInput S j Γ ≃ (Γ ⟶ UExt)
  /-- Naturality of `reprExt` with respect to context morphisms `σ : Δ ⟶ Γ`. -/
  reprExt_naturality :
    ∀ {Δ Γ : C} (σ : Δ ⟶ Γ) (I : ExtInput S j Γ),
      reprExt Δ (I.reind σ) = σ ≫ reprExt Γ I
  /-- Natural representation equivalence `ExtIntroInput S j Γ ≃ (Γ ⟶ ULam)`. -/
  reprLam : ∀ (Γ : C), ExtIntroInput S j Γ ≃ (Γ ⟶ ULam)
  /-- Naturality of `reprLam` with respect to context morphisms `σ : Δ ⟶ Γ`. -/
  reprLam_naturality :
    ∀ {Δ Γ : C} (σ : Δ ⟶ Γ) (B : ExtIntroInput S j Γ),
      reprLam Δ (B.reind σ) = σ ≫ reprLam Γ B
  /-- Compatibility of `reprLam` and `reprExt` with `uLamProj`. -/
  reprLam_proj :
    ∀ {Γ : C} (B : ExtIntroInput S j Γ),
      reprLam Γ B ≫ uLamProj = reprExt Γ B.toInput
  /-- Generic extension-formation code `Ext@j : UExt ⟶ S.U`. -/
  extCode : UExt ⟶ S.U
  /-- Generic extension-introduction term `λ@j : ULam ⟶ S.UEl`. -/
  lamCode : ULam ⟶ S.UEl
  /-- Universal dependent extension pullback square `(lamCode, uLamProj, S.π, extCode)`. -/
  isPullback : IsPullback lamCode uLamProj S.π extCode

namespace SplitExtensionStructure

variable {S : SplitUniverse C} {φ ψ : C} {j : φ ⟶ ψ}
variable (E : SplitExtensionStructure S j)

/-- Interpreted extension type former `Ext@j(A, a) : Γ ⟶ S.U`. -/
def extForm {Γ : C} (I : ExtInput S j Γ) : Γ ⟶ S.U :=
  E.reprExt Γ I ≫ E.extCode

/-- Interpreted extension introduction rule `λ@j(A, a, b) : Γ ⟶ S.UEl`. -/
def extLam {Γ : C} (B : ExtIntroInput S j Γ) : Γ ⟶ S.UEl :=
  E.reprLam Γ B ≫ E.lamCode

/-- Typing rule for `extLam`: `λ@j(A, a, b)` lies strictly over `Ext@j(A, a)`. -/
theorem extLam_over {Γ : C} (B : ExtIntroInput S j Γ) :
    E.extLam B ≫ S.π = E.extForm B.toInput := by
  dsimp [extLam, extForm]
  rw [Category.assoc, E.isPullback.w, ← Category.assoc, E.reprLam_proj]

private lemma extForm_comp_eq {Γ : C} (I : ExtInput S j Γ) {f : Γ ⟶ S.UEl}
    (hf : f ≫ S.π = E.extForm I) :
    f ≫ S.π = E.reprExt Γ I ≫ E.extCode :=
  hf

/-- Decodes an extension term `f : Γ ⟶ S.UEl` over `extForm I` into its unique represented
`ExtIntroInput S j Γ` via the universal pullback `ULam ⟶ UExt`. -/
noncomputable def decodeTerm {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) : ExtIntroInput S j Γ :=
  (E.reprLam Γ).symm (E.isPullback.lift f (E.reprExt Γ I) (E.extForm_comp_eq I hf))

private lemma decodeTerm_toInput {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) :
    (E.decodeTerm I f hf).toInput = I := by
  apply (E.reprExt Γ).injective
  rw [← E.reprLam_proj, decodeTerm, Equiv.apply_symm_apply, E.isPullback.lift_snd]

/-- Interpreted extension elimination / application `app@j(f, s) : Γ ⟶ S.UEl` at a shape section
`s : Γ ⟶ ψ`. -/
noncomputable def extApp {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) (s : Γ ⟶ ψ) : Γ ⟶ S.UEl :=
  lift (𝟙 Γ) s ≫ (E.decodeTerm I f hf).totalTerm

/-- Typing rule for `extApp`: `app@j(f, s)` lies strictly over `lift (𝟙 Γ) s ≫ I.fam`. -/
theorem extApp_over {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) (s : Γ ⟶ ψ) :
    E.extApp I f hf s ≫ S.π = lift (𝟙 Γ) s ≫ I.fam := by
  dsimp [extApp]
  rw [Category.assoc, (E.decodeTerm I f hf).total_over, E.decodeTerm_toInput I f hf]

/-- **Strict substitution stability of extension formation**:
`σ*(Ext@j(A, a)) = Ext@j(σ*A, σ*a)` holds as a strict equality of morphisms. -/
theorem reind_extForm {Δ Γ : C} (σ : Δ ⟶ Γ) (I : ExtInput S j Γ) :
    S.reind σ (E.extForm I) = E.extForm (I.reind σ) := by
  change σ ≫ E.reprExt Γ I ≫ E.extCode = E.reprExt Δ (I.reind σ) ≫ E.extCode
  rw [← Category.assoc, ← E.reprExt_naturality]

/-- **Strict substitution stability of extension introduction**:
`σ*(λ@j(A, a, b)) = λ@j(σ*A, σ*a, σ*b)` holds as a strict equality of morphisms. -/
theorem reind_extLam {Δ Γ : C} (σ : Δ ⟶ Γ) (B : ExtIntroInput S j Γ) :
    σ ≫ E.extLam B = E.extLam (B.reind σ) := by
  change σ ≫ E.reprLam Γ B ≫ E.lamCode = E.reprLam Δ (B.reind σ) ≫ E.lamCode
  rw [← Category.assoc, ← E.reprLam_naturality]

/-- Strict substitution stability of decoded introduction data `decodeTerm`. -/
theorem reind_decodeTerm {Δ Γ : C} (σ : Δ ⟶ Γ) (I : ExtInput S j Γ)
    (f : Γ ⟶ S.UEl) (hf : f ≫ S.π = E.extForm I) :
    (E.decodeTerm I f hf).reind σ =
      E.decodeTerm (I.reind σ) (σ ≫ f)
        (by rw [Category.assoc, hf]; exact E.reind_extForm σ I) := by
  apply (E.reprLam Δ).injective
  rw [E.reprLam_naturality]
  dsimp [decodeTerm]
  simp only [Equiv.apply_symm_apply]
  apply E.isPullback.hom_ext
  · rw [Category.assoc, E.isPullback.lift_fst, E.isPullback.lift_fst]
  · rw [Category.assoc, E.isPullback.lift_snd, E.isPullback.lift_snd, E.reprExt_naturality]

/-- **Strict substitution stability of extension elimination / application**:
`σ*(app@j(f, s)) = app@j(σ*f, σ*s)` holds as a strict equality of morphisms. -/
theorem reind_extApp {Δ Γ : C} (σ : Δ ⟶ Γ) (I : ExtInput S j Γ)
    (f : Γ ⟶ S.UEl) (hf : f ≫ S.π = E.extForm I) (s : Γ ⟶ ψ) :
    σ ≫ E.extApp I f hf s =
      E.extApp (I.reind σ) (σ ≫ f)
        (by rw [Category.assoc, hf]; exact E.reind_extForm σ I) (σ ≫ s) := by
  dsimp [extApp]
  rw [← E.reind_decodeTerm σ I f hf]
  dsimp [ExtIntroInput.reind]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  ext <;> simp

/-- **Strict boundary computation rule**: evaluating `app@j(f, s₀ ≫ j)` at any partial shape
section `s₀ : Γ ⟶ φ` strictly recovers `lift (𝟙 Γ) s₀ ≫ I.partialTerm`. -/
theorem extApp_comp_shape {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) (s₀ : Γ ⟶ φ) :
    E.extApp I f hf (s₀ ≫ j) = lift (𝟙 Γ) s₀ ≫ I.partialTerm := by
  dsimp [extApp]
  have hlift : lift (𝟙 Γ) (s₀ ≫ j) = lift (𝟙 Γ) s₀ ≫ (Γ ◁ j) := by
    ext <;> simp
  rw [hlift, Category.assoc, (E.decodeTerm I f hf).total_extends, E.decodeTerm_toInput I f hf]

/-- **Strict `β`-computation rule**: `app@j(λ@j(B), s) = lift (𝟙 Γ) s ≫ B.totalTerm`. -/
theorem extApp_extLam {Γ : C} (B : ExtIntroInput S j Γ) (s : Γ ⟶ ψ) :
    E.extApp B.toInput (E.extLam B) (E.extLam_over B) s = lift (𝟙 Γ) s ≫ B.totalTerm := by
  dsimp [extApp, decodeTerm]
  suffices h : E.isPullback.lift (E.extLam B) (E.reprExt Γ B.toInput)
      (E.extForm_comp_eq B.toInput (E.extLam_over B)) = E.reprLam Γ B by
    rw [h, Equiv.symm_apply_apply]
  apply E.isPullback.hom_ext
  · rw [E.isPullback.lift_fst]; rfl
  · rw [E.isPullback.lift_snd, E.reprLam_proj]

/-- **Strict `η`-uniqueness rule**: `λ@j(decodeTerm f) = f`. -/
theorem extLam_decodeTerm {Γ : C} (I : ExtInput S j Γ) (f : Γ ⟶ S.UEl)
    (hf : f ≫ S.π = E.extForm I) :
    E.extLam (E.decodeTerm I f hf) = f := by
  dsimp [extLam, decodeTerm]
  rw [Equiv.apply_symm_apply, E.isPullback.lift_fst]

end SplitExtensionStructure

end GenericExtensionSplitting

section TarskiTypeInstantiation

private lemma sigma_mk_cast_eq {p : Σ X : Type u, X} {Y : Type u} (h : p.1 = Y) :
    (⟨Y, Equiv.cast h p.2⟩ : Σ X : Type u, X) = p := by
  rcases p with ⟨X, val⟩
  dsimp at h ⊢
  subst h
  rfl

private lemma cast_snd_eq_of_sigma_eq {p q : Σ X : Type u, X} {Y : Type u}
    (hpq : p = q) (hp : p.1 = Y) (hq : q.1 = Y) :
    Equiv.cast hp p.2 = Equiv.cast hq q.2 := by
  subst hpq
  rfl

private lemma sigma_eq_of_proj {Γ : Type (u + 1)} (A : Γ → Type u)
    {p : Σ γ : Γ, A γ} {q : Σ X : Type u, X} {γ₀ : Γ}
    (hγ : p.1 = γ₀) (hq : (⟨A p.1, p.2⟩ : Σ X : Type u, X) = q)
    (hA : q.1 = A γ₀) :
    p = ⟨γ₀, Equiv.cast hA q.2⟩ := by
  rcases p with ⟨γ, y⟩
  dsimp at hγ hq
  subst hγ
  subst hq
  rfl

private structure TarskiExtObj {φ₀ ψ₀ : Type u} (j₀ : φ₀ → ψ₀) : Type (u + 1) where
  fam : ψ₀ → Type u
  partSec : ∀ y : φ₀, fam (j₀ y)

private structure TarskiLamObj {φ₀ ψ₀ : Type u} (j₀ : φ₀ → ψ₀) : Type (u + 1) where
  fam : ψ₀ → Type u
  partSec : ∀ y : φ₀, fam (j₀ y)
  totSec : ∀ x : ψ₀, fam x
  extends_eq : ∀ y : φ₀, totSec (j₀ y) = partSec y

private lemma tarskiLamObj_eq_of_proj {φ₀ ψ₀ : Type u} {j₀ : φ₀ → ψ₀}
    {m : TarskiLamObj.{u} j₀} {s : TarskiExtObj.{u} j₀} {f : Σ X : Type u, X}
    (hs : (⟨m.fam, m.partSec⟩ : TarskiExtObj.{u} j₀) = s)
    (hf : (⟨{ tot : ∀ x : ψ₀, m.fam x // ∀ y : φ₀, tot (j₀ y) = m.partSec y },
        ⟨m.totSec, m.extends_eq⟩⟩ : Σ X : Type u, X) = f)
    (hT : f.1 = { tot : ∀ x : ψ₀, s.fam x // ∀ y : φ₀, tot (j₀ y) = s.partSec y }) :
    m =
      { fam := s.fam
        partSec := s.partSec
        totSec := (Equiv.cast hT f.2).1
        extends_eq := (Equiv.cast hT f.2).2 } := by
  rcases m with ⟨fam, partSec, totSec, extends_eq⟩
  subst hs
  subst hf
  rfl

/-- Concrete Hofmann–Streicher / Tarski `SplitUniverse` in `Type (u + 1)` classifying all
`Type u`-valued type families via `Sigma.fst : (Σ X : Type u, X) ⟶ Type u`. -/
noncomputable def tarskiTypeSplitUniverse : SplitUniverse (Type (u + 1)) where
  U := Type u
  UEl := Σ X : Type u, X
  π := ↾fun (p : Σ X : Type u, X) ↦ p.1
  compObj {Γ} A := Σ γ : Γ, A.hom γ
  disp _ := ↾fun p ↦ p.1
  gen A := ↾fun p ↦ ⟨A.hom p.1, p.2⟩
  isPullback {Γ} A := by
    let π₀ : (Σ X : Type u, X) ⟶ Type u := ↾fun p ↦ p.1
    refine IsPullback.of_isLimit <|
      PullbackCone.IsLimit.mk (by ext ⟨γ, x⟩; rfl)
        (fun (s : PullbackCone π₀ A) ↦ ↾fun z ↦
          let fz : Σ X : Type u, X := s.fst.hom z
          let hA : fz.1 = A.hom (s.snd.hom z) :=
            congrArg (fun k : s.pt ⟶ Type u ↦ k.hom z) s.condition
          ⟨s.snd.hom z, Equiv.cast hA fz.2⟩)
        (fun (s : PullbackCone π₀ A) ↦
          TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun z ↦ by
            let fz : Σ X : Type u, X := s.fst.hom z
            have hA : fz.1 = A.hom (s.snd.hom z) :=
              congrArg (fun k : s.pt ⟶ Type u ↦ k.hom z) s.condition
            exact sigma_mk_cast_eq hA)))
        (fun (s : PullbackCone π₀ A) ↦ by ext z; rfl)
        (fun (s : PullbackCone π₀ A) m hm₁ hm₂ ↦
          TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun z ↦ by
            let fz : Σ X : Type u, X := s.fst.hom z
            have h₂ : (m.hom z).1 = s.snd.hom z :=
              congrArg (fun k : s.pt ⟶ Γ ↦ k.hom z) hm₂
            have h₁ : (⟨A.hom (m.hom z).1, (m.hom z).2⟩ : Σ X : Type u, X) = fz :=
              congrArg (fun k : s.pt ⟶ (Σ X : Type u, X) ↦ k.hom z) hm₁
            have hA : fz.1 = A.hom (s.snd.hom z) :=
              congrArg (fun k : s.pt ⟶ Type u ↦ k.hom z) s.condition
            exact sigma_eq_of_proj A.hom h₂ h₁ hA)))

private noncomputable def evalTarskiFam {Γ X : Type (u + 1)}
    (A : Γ ⊗ X ⟶ tarskiTypeSplitUniverse.{u}.U) (γ : Γ) (x : X) : Type u :=
  A.hom (show Γ ⊗ X from (γ, x))

private noncomputable def evalTarskiTerm {Γ X : Type (u + 1)}
    (t : Γ ⊗ X ⟶ tarskiTypeSplitUniverse.{u}.UEl) (γ : Γ) (x : X) : Σ Y : Type u, Y :=
  t.hom (show Γ ⊗ X from (γ, x))

private lemma evalTarskiTerm_fst {Γ φ ψ : Type (u + 1)} {j : φ ⟶ ψ}
    (I : ExtInput tarskiTypeSplitUniverse.{u} j Γ) (γ : Γ) (y : φ) :
    (evalTarskiTerm I.partialTerm γ y).1 = evalTarskiFam I.fam γ (j.hom y) :=
  congrArg (fun k : Γ ⊗ φ ⟶ tarskiTypeSplitUniverse.{u}.U ↦ evalTarskiFam k γ y) I.partial_over

private lemma evalTarskiTotal_fst {Γ φ ψ : Type (u + 1)} {j : φ ⟶ ψ}
    (B : ExtIntroInput tarskiTypeSplitUniverse.{u} j Γ) (γ : Γ) (x : ψ) :
    (evalTarskiTerm B.totalTerm γ x).1 = evalTarskiFam B.toInput.fam γ x :=
  congrArg (fun k : Γ ⊗ ψ ⟶ tarskiTypeSplitUniverse.{u}.U ↦ evalTarskiFam k γ x) B.total_over

/-- Concrete generic-context `SplitExtensionStructure` over `tarskiTypeSplitUniverse` for every
small shape map `j₀ : φ₀ → ψ₀` lifted to `ULift.{u + 1} φ₀ ⟶ ULift.{u + 1} ψ₀` in `Type (u + 1)`. -/
noncomputable def tarskiTypeSplitExtensionStructure {φ₀ ψ₀ : Type u} (j₀ : φ₀ → ψ₀) :
    SplitExtensionStructure tarskiTypeSplitUniverse.{u}
      (↾(ULift.map j₀) : ULift.{u + 1} φ₀ ⟶ ULift.{u + 1} ψ₀) where
  UExt := TarskiExtObj.{u} j₀
  ULam := TarskiLamObj.{u} j₀
  uLamProj := ↾fun p ↦ ⟨p.fam, p.partSec⟩
  reprExt Γ :=
    { toFun I := ↾fun γ ↦
        { fam x := evalTarskiFam I.fam γ (.up x)
          partSec y :=
            Equiv.cast (evalTarskiTerm_fst I γ (.up y)) (evalTarskiTerm I.partialTerm γ (.up y)).2 }
      invFun f :=
        { fam := ↾fun (p : Γ × ULift.{u + 1} ψ₀) ↦ ((f.hom p.1).fam p.2.down : Type u)
          partialTerm := ↾fun (q : Γ × ULift.{u + 1} φ₀) ↦
            (⟨(f.hom q.1).fam (j₀ q.2.down), (f.hom q.1).partSec q.2.down⟩ : Σ X : Type u, X)
          partial_over := rfl }
      left_inv I := by
        ext p
        · rfl
        · rcases p with ⟨γ, ⟨y⟩⟩
          exact sigma_mk_cast_eq (evalTarskiTerm_fst I γ (.up y))
      right_inv f := by
        ext γ
        cases f.hom γ
        rfl }
  reprExt_naturality _ _ := rfl
  reprLam Γ :=
    { toFun B := ↾fun γ ↦
        { fam x := evalTarskiFam B.toInput.fam γ (.up x)
          partSec y :=
            Equiv.cast (evalTarskiTerm_fst B.toInput γ (.up y))
              (evalTarskiTerm B.toInput.partialTerm γ (.up y)).2
          totSec x :=
            Equiv.cast (evalTarskiTotal_fst B γ (.up x))
              (evalTarskiTerm B.totalTerm γ (.up x)).2
          extends_eq y := by
            have hext : evalTarskiTerm B.totalTerm γ (.up (j₀ y)) =
                evalTarskiTerm B.toInput.partialTerm γ (.up y) :=
              congrArg (fun k : Γ ⊗ ULift.{u + 1} φ₀ ⟶ tarskiTypeSplitUniverse.{u}.UEl ↦
                evalTarskiTerm k γ (.up y)) B.total_extends
            exact cast_snd_eq_of_sigma_eq hext
              (evalTarskiTotal_fst B γ (.up (j₀ y)))
              (evalTarskiTerm_fst B.toInput γ (.up y)) }
      invFun g :=
        { toInput :=
            { fam := ↾fun (p : Γ × ULift.{u + 1} ψ₀) ↦ ((g.hom p.1).fam p.2.down : Type u)
              partialTerm := ↾fun (q : Γ × ULift.{u + 1} φ₀) ↦
                (⟨(g.hom q.1).fam (j₀ q.2.down), (g.hom q.1).partSec q.2.down⟩ : Σ X : Type u, X)
              partial_over := rfl }
          totalTerm := ↾fun (p : Γ × ULift.{u + 1} ψ₀) ↦
            (⟨(g.hom p.1).fam p.2.down, (g.hom p.1).totSec p.2.down⟩ : Σ X : Type u, X)
          total_over := rfl
          total_extends := by
            ext q
            rcases q with ⟨γ, ⟨y⟩⟩
            change (⟨(g.hom γ).fam (j₀ y), (g.hom γ).totSec (j₀ y)⟩ : Σ X : Type u, X) =
              ⟨(g.hom γ).fam (j₀ y), (g.hom γ).partSec y⟩
            rw [(g.hom γ).extends_eq y] }
      left_inv B := by
        ext p
        · rfl
        · rcases p with ⟨γ, ⟨y⟩⟩
          exact sigma_mk_cast_eq (evalTarskiTerm_fst B.toInput γ (.up y))
        · rcases p with ⟨γ, ⟨x⟩⟩
          exact sigma_mk_cast_eq (evalTarskiTotal_fst B γ (.up x))
      right_inv g := by
        ext γ
        cases g.hom γ
        rfl }
  reprLam_naturality _ _ := rfl
  reprLam_proj _ := rfl
  extCode := ↾fun (p : TarskiExtObj.{u} j₀) ↦
    ({ tot : ∀ x : ψ₀, p.fam x // ∀ y : φ₀, tot (j₀ y) = p.partSec y } : Type u)
  lamCode := ↾fun (q : TarskiLamObj.{u} j₀) ↦
    (⟨{ tot : ∀ x : ψ₀, q.fam x // ∀ y : φ₀, tot (j₀ y) = q.partSec y },
      ⟨q.totSec, q.extends_eq⟩⟩ : Σ X : Type u, X)
  isPullback := by
    let πU : tarskiTypeSplitUniverse.{u}.UEl ⟶ tarskiTypeSplitUniverse.{u}.U :=
      tarskiTypeSplitUniverse.{u}.π
    let extC : TarskiExtObj.{u} j₀ ⟶ tarskiTypeSplitUniverse.{u}.U :=
      ↾fun (p : TarskiExtObj.{u} j₀) ↦
        ({ tot : ∀ x : ψ₀, p.fam x // ∀ y : φ₀, tot (j₀ y) = p.partSec y } : Type u)
    refine IsPullback.of_isLimit <|
      PullbackCone.IsLimit.mk (by ext q; rfl)
        (fun (s : PullbackCone πU extC) ↦ ↾fun z ↦
          let fz : Σ X : Type u, X := s.fst.hom z
          let sz : TarskiExtObj.{u} j₀ := s.snd.hom z
          let hT : fz.1 = { tot : ∀ x : ψ₀, sz.fam x // ∀ y : φ₀, tot (j₀ y) = sz.partSec y } :=
            congrArg (fun k : s.pt ⟶ tarskiTypeSplitUniverse.{u}.U ↦ (k.hom z : Type u))
              s.condition
          let sec := Equiv.cast hT fz.2
          { fam := sz.fam
            partSec := sz.partSec
            totSec := sec.1
            extends_eq := sec.2 })
        (fun (s : PullbackCone πU extC) ↦ by
          ext z
          let fz : Σ X : Type u, X := s.fst.hom z
          let sz : TarskiExtObj.{u} j₀ := s.snd.hom z
          have hT : fz.1 = { tot : ∀ x : ψ₀, sz.fam x // ∀ y : φ₀, tot (j₀ y) = sz.partSec y } :=
            congrArg (fun k : s.pt ⟶ tarskiTypeSplitUniverse.{u}.U ↦ (k.hom z : Type u))
              s.condition
          exact sigma_mk_cast_eq hT)
        (fun (s : PullbackCone πU extC) ↦ by
          ext z
          cases (s.snd.hom z : TarskiExtObj.{u} j₀)
          rfl)
        (fun (s : PullbackCone πU extC) m hm₁ hm₂ ↦ by
          ext z
          let mz : TarskiLamObj.{u} j₀ := m.hom z
          let sz : TarskiExtObj.{u} j₀ := s.snd.hom z
          let fz : Σ X : Type u, X := s.fst.hom z
          have h₂ : (⟨mz.fam, mz.partSec⟩ : TarskiExtObj.{u} j₀) = sz :=
            congrArg (fun k : s.pt ⟶ TarskiExtObj.{u} j₀ ↦ k.hom z) hm₂
          have h₁ : (⟨{ tot : ∀ x : ψ₀, mz.fam x // ∀ y : φ₀, tot (j₀ y) = mz.partSec y },
              ⟨mz.totSec, mz.extends_eq⟩⟩ : Σ X : Type u, X) = fz :=
            congrArg (fun k : s.pt ⟶ tarskiTypeSplitUniverse.{u}.UEl ↦
              (k.hom z : Σ X : Type u, X)) hm₁
          have hT : fz.1 = { tot : ∀ x : ψ₀, sz.fam x // ∀ y : φ₀, tot (j₀ y) = sz.partSec y } :=
            congrArg (fun k : s.pt ⟶ tarskiTypeSplitUniverse.{u}.U ↦ (k.hom z : Type u))
              s.condition
          exact tarskiLamObj_eq_of_proj h₂ h₁ hT)

/-- Nontriviality witness: `tarskiTypeSplitUniverse` has a nontrivial universe object `U`, and
for every small shape map `j₀ : φ₀ → ψ₀`, `tarskiTypeSplitExtensionStructure j₀` furnishes a
strictly substitution-stable extension type structure over it. -/
theorem exists_nontrivial_tarskiTypeSplitExtensionStructure :
    Nontrivial tarskiTypeSplitUniverse.{u}.U ∧
      ∀ {φ₀ ψ₀ : Type u} (j₀ : φ₀ → ψ₀),
        Nonempty (SplitExtensionStructure tarskiTypeSplitUniverse.{u}
          (↾(ULift.map j₀) : ULift.{u + 1} φ₀ ⟶ ULift.{u + 1} ψ₀)) := by
  refine ⟨⟨(PEmpty.{u + 1} : Type u), (PUnit.{u + 1} : Type u), ?_⟩,
    fun j₀ ↦ ⟨tarskiTypeSplitExtensionStructure j₀⟩⟩
  intro h
  have heq : PEmpty.{u + 1} = PUnit.{u + 1} := h
  exact PEmpty.elim (heq ▸ PUnit.unit)

end TarskiTypeInstantiation

end CategoryTheory
