module

public import PaperLib.MeasureTheory.Constructions.QuasiBorel.Basic

/-!
# Functional Quasi-Borel Spaces, Evaluation, Composition, and Cartesian Closedness

Following Heunen, Kammar, Staton, and Yang (*A Convenient Category for Higher-Order Probability
Theory*, LICS 2017), this module equips the space `QbsHom X Y` of quasi-Borel morphisms with its
canonical functional quasi-Borel structure, avoiding any need for a measurable bijection
`ℝ ≃ᵐ ℝ × ℝ`:

* A map `α : ℝ → QbsHom X Y` is random iff `(r ↦ α (f r) (β r))` is random in `Y` for every
  Borel measurable `f : ℝ → ℝ` and every random element `β : ℝ → X`
  (`PaperLib.MeasureTheory.QbsHom.isRandom_iff`), equivalently iff `uncurry α : ℝ × X → Y` is a
  quasi-Borel morphism from `borelQbs ℝ × X` to `Y`
  (`PaperLib.MeasureTheory.QbsHom.isRandom_iff_isQbsHom_uncurry`).
* Joint evaluation `PaperLib.MeasureTheory.QbsHom.evalProd`, point evaluation
  `PaperLib.MeasureTheory.QbsHom.evalAt`, joint composition
  `PaperLib.MeasureTheory.QbsHom.compProd`, post/pre-composition
  `PaperLib.MeasureTheory.QbsHom.postcomp` / `PaperLib.MeasureTheory.QbsHom.precomp`, and constant
  maps `PaperLib.MeasureTheory.QbsHom.constMap` are all quasi-Borel morphisms.
* Currying and uncurrying yield the quasi-Borel exponential law
  `PaperLib.MeasureTheory.QbsHom.curryQbsEquiv : QbsHom (X × Y) Z ≃ᵩ QbsHom X (QbsHom Y Z)` and
  congruence `PaperLib.MeasureTheory.QbsEquiv.arrowCongr`.

## Main definitions

* `PaperLib.MeasureTheory.QbsHom.instQuasiBorelSpace`: canonical functional quasi-Borel structure
  on `QbsHom X Y`.
* `PaperLib.MeasureTheory.QbsHom.evalProd`, `PaperLib.MeasureTheory.QbsHom.evalAt`,
  `PaperLib.MeasureTheory.QbsHom.compProd`, `PaperLib.MeasureTheory.QbsHom.postcomp`,
  `PaperLib.MeasureTheory.QbsHom.precomp`, `PaperLib.MeasureTheory.QbsHom.constMap`: bundled
  evaluation, composition, and constant-map morphisms.
* `PaperLib.MeasureTheory.QbsHom.slice`, `PaperLib.MeasureTheory.QbsHom.curry`,
  `PaperLib.MeasureTheory.QbsHom.uncurry`, `PaperLib.MeasureTheory.QbsHom.curryQbsEquiv`,
  `PaperLib.MeasureTheory.QbsEquiv.arrowCongr`: slicing, currying/uncurrying, the exponential-law
  isomorphism, and function-space congruence.

## Main results

* `PaperLib.MeasureTheory.QbsHom.isRandom_iff`,
  `PaperLib.MeasureTheory.QbsHom.isRandom_iff_isQbsHom_uncurry`: characterizations of random
  elements in `QbsHom X Y`.
* `PaperLib.MeasureTheory.isQbsHom_eval_prod`, `PaperLib.MeasureTheory.IsQbsHom.eval_apply`,
  `PaperLib.MeasureTheory.isQbsHom_evalAt`, `PaperLib.MeasureTheory.isQbsHom_comp_prod`,
  `PaperLib.MeasureTheory.IsQbsHom.qbsHom_comp`, `PaperLib.MeasureTheory.isQbsHom_constMap`,
  `PaperLib.MeasureTheory.QbsHom.isRandom_constMap_iff`: morphism and reflection properties of
  evaluation, composition, and constant maps.
* `PaperLib.MeasureTheory.QbsHom.uncurry_curry`, `PaperLib.MeasureTheory.QbsHom.curry_uncurry`,
  `PaperLib.MeasureTheory.QbsHom.curry_injective`,
  `PaperLib.MeasureTheory.QbsHom.uncurry_injective`: inverse and injectivity laws for currying.

## References

* C. Heunen, O. Kammar, S. Staton, and H. Yang, *A Convenient Category for Higher-Order
  Probability Theory*, Proceedings of the 32nd Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS), 2017, `doi:10.1109/lics.2017.8005137`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995, `doi:10.1007/978-1-4612-4190-4`.
-/

public section

open Function Set

namespace PaperLib.MeasureTheory

/-! ### 1. Functional Quasi-Borel Structure on `QbsHom X Y` -/

namespace QbsHom

section FunctionalQbs

variable {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y]

/-- Canonical functional quasi-Borel structure on `QbsHom X Y`: `α : ℝ → QbsHom X Y` is random iff
`r ↦ α (f r) (β r)` is random in `Y` for every measurable `f : ℝ → ℝ` and every random
`β : ℝ → X`. -/
instance instQuasiBorelSpace : QuasiBorelSpace (QbsHom X Y) where
  randomEl := {α : ℝ → QbsHom X Y |
    ∀ ⦃f : ℝ → ℝ⦄ ⦃β : ℝ → X⦄, Measurable f → IsRandom β → IsRandom fun r ↦ α (f r) (β r)}
  const_mem g _ _ _ hβ := g.isQbsHom hβ
  comp_mem {α h} hh hα f β hf hβ := hα (hh.comp hf) hβ
  gluing_mem {P α} hP hα f β hf hβ := by
    have hPf : Measurable (P ∘ f) := hP.comp hf
    have hγ : ∀ n : ℕ, IsRandom fun r ↦ α n (f r) (β r) := fun n ↦ hα n hf hβ
    exact isRandom_gluing hPf hγ

/-- Characterization of random elements in the functional quasi-Borel space `QbsHom X Y`. -/
@[grind =]
theorem isRandom_iff {α : ℝ → QbsHom X Y} :
    IsRandom α ↔
      ∀ ⦃f : ℝ → ℝ⦄ ⦃β : ℝ → X⦄, Measurable f → IsRandom β → IsRandom fun r ↦ α (f r) (β r) :=
  Iff.rfl

/-- Uncurried characterization of the functional quasi-Borel space: `α : ℝ → QbsHom X Y` is random
iff `(r, x) ↦ α r x` is a quasi-Borel morphism from `borelQbs ℝ × X` to `Y`. -/
theorem isRandom_iff_isQbsHom_uncurry {α : ℝ → QbsHom X Y} :
    IsRandom α ↔
      @IsQbsHom (ℝ × X) Y (@instQuasiBorelSpaceProd ℝ X (borelQbs ℝ) ‹_›) ‹_›
        (fun p ↦ α p.1 p.2) := by
  refine ⟨fun hα γ hγ ↦ ?_, fun h f β hf hβ ↦ ?_⟩
  · have hf : Measurable (Prod.fst ∘ γ) :=
      (@isRandom_borelQbs_iff ℝ _ (Prod.fst ∘ γ)).mp
        ((@isRandom_prod_iff ℝ X (borelQbs ℝ) ‹_› γ).mp hγ).1
    have hβ : IsRandom (Prod.snd ∘ γ) :=
      ((@isRandom_prod_iff ℝ X (borelQbs ℝ) ‹_› γ).mp hγ).2
    exact hα hf hβ
  · let : QuasiBorelSpace ℝ := borelQbs ℝ
    exact h (isRandom_prod_iff (α := fun r ↦ (f r, β r)).mpr ⟨hf, hβ⟩)

end FunctionalQbs

end QbsHom

/-! ### 2. Evaluation, Composition, and Constant Maps -/

section EvalAndComp

variable {X Y Z W : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y]
  [QuasiBorelSpace Z] [QuasiBorelSpace W]

/-- Joint evaluation `(f, x) ↦ f x : QbsHom X Y × X → Y` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_eval_prod : IsQbsHom (fun fx : QbsHom X Y × X ↦ fx.1 fx.2) := by
  intro α hα
  obtain ⟨h₁, h₂⟩ := isRandom_prod_iff.mp hα
  exact QbsHom.isRandom_iff.mp h₁ measurable_id h₂

/-- Joint evaluation `z ↦ f z (g z)` of QBS morphisms is a QBS morphism. -/
@[fun_prop]
theorem IsQbsHom.eval_apply {f : Z → QbsHom X Y} {g : Z → X}
    (hf : IsQbsHom f) (hg : IsQbsHom g) : IsQbsHom (fun z ↦ f z (g z)) :=
  isQbsHom_eval_prod.comp (hf.prodMk hg)

/-- Evaluation `f ↦ f x : QbsHom X Y → Y` at a fixed point `x : X` is a QBS morphism. -/
@[fun_prop]
theorem isQbsHom_evalAt (x : X) : IsQbsHom (fun f : QbsHom X Y ↦ f x) :=
  isQbsHom_id.eval_apply (isQbsHom_const x)

/-- Joint composition `(g, f) ↦ g.comp f : QbsHom Y Z × QbsHom X Y → QbsHom X Z` is a QBS
morphism. -/
@[fun_prop]
theorem isQbsHom_comp_prod :
    IsQbsHom (fun gf : QbsHom Y Z × QbsHom X Y ↦ gf.1.comp gf.2) := by
  intro α hα
  obtain ⟨h₂, h₁⟩ := isRandom_prod_iff.mp hα
  rw [QbsHom.isRandom_iff]
  intro f β hf hβ
  exact (QbsHom.isRandom_iff.mp h₂) hf ((QbsHom.isRandom_iff.mp h₁) hf hβ)

/-- Pointwise composition `w ↦ (g w).comp (f w)` is a QBS morphism. -/
@[fun_prop]
theorem IsQbsHom.qbsHom_comp {g : W → QbsHom Y Z} {f : W → QbsHom X Y}
    (hg : IsQbsHom g) (hf : IsQbsHom f) : IsQbsHom (fun w ↦ (g w).comp (f w)) :=
  isQbsHom_comp_prod.comp (hg.prodMk hf)

/-- The constant-map embedding `QbsHom.const X : Y → QbsHom X Y` is a QBS morphism. -/
@[fun_prop]
theorem isQbsHom_constMap : IsQbsHom (QbsHom.const X : Y → QbsHom X Y) := by
  intro α hα
  rw [QbsHom.isRandom_iff]
  intro f _ hf _
  exact isRandom_comp hf hα

end EvalAndComp

namespace QbsHom

section BundledOps

variable {X Y Z : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Joint evaluation `(f, x) ↦ f x` bundled as `QbsHom (QbsHom X Y × X) Y`. -/
@[expose]
def evalProd : QbsHom (QbsHom X Y × X) Y :=
  ⟨fun fx ↦ fx.1 fx.2, isQbsHom_eval_prod⟩

/-- Underlying function of `evalProd`. -/
theorem evalProd_def : ⇑(evalProd : QbsHom (QbsHom X Y × X) Y) = fun fx ↦ fx.1 fx.2 := rfl

/-- Evaluation of `evalProd`. -/
@[simp, grind =]
theorem evalProd_apply (fx : QbsHom X Y × X) :
    (evalProd : QbsHom (QbsHom X Y × X) Y) fx = fx.1 fx.2 := rfl

/-- Point-evaluation `f ↦ f x` bundled as `QbsHom (QbsHom X Y) Y`. -/
@[expose]
def evalAt (x : X) : QbsHom (QbsHom X Y) Y :=
  ⟨fun f ↦ f x, isQbsHom_evalAt x⟩

/-- Underlying function of `evalAt x`. -/
theorem evalAt_def (x : X) : ⇑(evalAt x : QbsHom (QbsHom X Y) Y) = fun f ↦ f x := rfl

/-- Evaluation of `evalAt x`. -/
@[simp, grind =]
theorem evalAt_apply (x : X) (f : QbsHom X Y) : evalAt x f = f x := rfl

/-- Joint composition `(g, f) ↦ g.comp f` bundled as a `QbsHom`. -/
@[expose]
def compProd : QbsHom (QbsHom Y Z × QbsHom X Y) (QbsHom X Z) :=
  ⟨fun gf ↦ gf.1.comp gf.2, isQbsHom_comp_prod⟩

/-- Underlying function of `compProd`. -/
theorem compProd_def :
    ⇑(compProd : QbsHom (QbsHom Y Z × QbsHom X Y) (QbsHom X Z)) = fun gf ↦ gf.1.comp gf.2 := rfl

/-- Evaluation of `compProd`. -/
@[simp, grind =]
theorem compProd_apply (gf : QbsHom Y Z × QbsHom X Y) : compProd gf = gf.1.comp gf.2 := rfl

/-- Postcomposition `f ↦ g.comp f` bundled as a `QbsHom`. -/
@[expose]
def postcomp (g : QbsHom Y Z) : QbsHom (QbsHom X Y) (QbsHom X Z) :=
  ⟨fun f ↦ g.comp f, (isQbsHom_const g).qbsHom_comp isQbsHom_id⟩

/-- Underlying function of `postcomp g`. -/
theorem postcomp_def (g : QbsHom Y Z) :
    ⇑(postcomp g : QbsHom (QbsHom X Y) (QbsHom X Z)) = fun f ↦ g.comp f := rfl

/-- Evaluation of `postcomp g`. -/
@[simp, grind =]
theorem postcomp_apply (g : QbsHom Y Z) (f : QbsHom X Y) : postcomp g f = g.comp f := rfl

/-- Precomposition `g ↦ g.comp f` bundled as a `QbsHom`. -/
@[expose]
def precomp (f : QbsHom X Y) : QbsHom (QbsHom Y Z) (QbsHom X Z) :=
  ⟨fun g ↦ g.comp f, isQbsHom_id.qbsHom_comp (isQbsHom_const f)⟩

/-- Underlying function of `precomp f`. -/
theorem precomp_def (f : QbsHom X Y) :
    ⇑(precomp f : QbsHom (QbsHom Y Z) (QbsHom X Z)) = fun g ↦ g.comp f := rfl

/-- Evaluation of `precomp f`. -/
@[simp, grind =]
theorem precomp_apply (f : QbsHom X Y) (g : QbsHom Y Z) : precomp f g = g.comp f := rfl

variable (X Y) in
/-- The constant-map morphism `y ↦ const X y` bundled as `QbsHom Y (QbsHom X Y)`. -/
@[expose]
def constMap : QbsHom Y (QbsHom X Y) :=
  ⟨QbsHom.const X, isQbsHom_constMap⟩

/-- Underlying function of `constMap X Y`. -/
theorem constMap_def : ⇑(constMap X Y) = QbsHom.const X := rfl

/-- Evaluation of `constMap X Y`. -/
@[simp, grind =]
theorem constMap_apply (y : Y) : constMap X Y y = QbsHom.const X y := rfl

/-- If `X` is nonempty, `constMap X Y` reflects random elements into `QbsHom X Y`. -/
theorem isRandom_constMap_iff [Nonempty X] {α : ℝ → Y} :
    IsRandom (constMap X Y ∘ α) ↔ IsRandom α := by
  refine ⟨fun h ↦ ?_, fun h ↦ isQbsHom_constMap h⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (isQbsHom_evalAt x₀) h

end BundledOps

/-! ### 3. Currying, Uncurrying, and Cartesian Closedness -/

section ExponentialLaw

variable {X Y Z : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Fixing the first coordinate of `f : QbsHom (X × Y) Z` at `x : X` yields `QbsHom Y Z`. -/
@[expose]
def slice (f : QbsHom (X × Y) Z) (x : X) : QbsHom Y Z :=
  ⟨fun y ↦ f (x, y), f.isQbsHom.comp ((isQbsHom_const x).prodMk isQbsHom_id)⟩

/-- Evaluation of `QbsHom.slice f x y`. -/
@[simp, grind =]
theorem slice_apply (f : QbsHom (X × Y) Z) (x : X) (y : Y) : slice f x y = f (x, y) := rfl

/-- Currying map sending `f : QbsHom (X × Y) Z` to `QbsHom X (QbsHom Y Z)`. -/
@[expose]
def curry (f : QbsHom (X × Y) Z) : QbsHom X (QbsHom Y Z) where
  val x := slice f x
  property α hα := by
    rw [isRandom_iff]
    intro g β hg hβ
    have hpair : IsRandom fun r ↦ ((α ∘ g) r, β r) :=
      isRandom_prod_iff.mpr ⟨isRandom_comp hg hα, hβ⟩
    exact f.isQbsHom hpair

/-- Underlying function of `QbsHom.curry f`. -/
theorem curry_def (f : QbsHom (X × Y) Z) : ⇑(curry f) = slice f := rfl

/-- Evaluation of `QbsHom.curry f x y`. -/
@[simp, grind =]
theorem curry_apply (f : QbsHom (X × Y) Z) (x : X) (y : Y) : curry f x y = f (x, y) := rfl

/-- Uncurrying map sending `g : QbsHom X (QbsHom Y Z)` to `QbsHom (X × Y) Z`. -/
@[expose]
def uncurry (g : QbsHom X (QbsHom Y Z)) : QbsHom (X × Y) Z where
  val p := g p.1 p.2
  property α hα := by
    obtain ⟨h₁, h₂⟩ := isRandom_prod_iff.mp hα
    exact isRandom_iff.mp (g.isQbsHom h₁) measurable_id h₂

/-- Underlying function of `QbsHom.uncurry g`. -/
theorem uncurry_def (g : QbsHom X (QbsHom Y Z)) : ⇑(uncurry g) = fun p ↦ g p.1 p.2 := rfl

/-- Evaluation of `QbsHom.uncurry g p`. -/
@[simp, grind =]
theorem uncurry_apply (g : QbsHom X (QbsHom Y Z)) (p : X × Y) :
    uncurry g p = g p.1 p.2 := rfl

/-- Currying followed by uncurrying is the identity. -/
@[simp]
theorem uncurry_curry (f : QbsHom (X × Y) Z) : uncurry (curry f) = f :=
  ext fun ⟨_, _⟩ ↦ rfl

/-- Uncurrying followed by currying is the identity. -/
@[simp]
theorem curry_uncurry (g : QbsHom X (QbsHom Y Z)) : curry (uncurry g) = g :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- `QbsHom.curry` is injective. -/
theorem curry_injective : Injective (curry (X := X) (Y := Y) (Z := Z)) :=
  fun f g h ↦ by rw [← uncurry_curry f, h, uncurry_curry g]

/-- `QbsHom.uncurry` is injective. -/
theorem uncurry_injective : Injective (uncurry (X := X) (Y := Y) (Z := Z)) :=
  fun f g h ↦ by rw [← curry_uncurry f, h, curry_uncurry g]

/-- The **exponential law** in quasi-Borel spaces: `QbsHom (X × Y) Z ≃ᵩ QbsHom X (QbsHom Y Z)`. -/
@[expose]
def curryQbsEquiv : QbsHom (X × Y) Z ≃ᵩ QbsHom X (QbsHom Y Z) where
  val :=
    { toFun := curry
      invFun := uncurry
      left_inv := uncurry_curry
      right_inv := curry_uncurry }
  property := by
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · rw [isRandom_iff]; intro f x hf hx
      rw [isRandom_iff]; intro g y hg hy
      exact (isRandom_iff.mp hα) (hf.comp hg) (isRandom_prod_iff.mpr ⟨isRandom_comp hg hx, hy⟩)
    · rw [isRandom_iff]; intro f p hf hp
      obtain ⟨h₁, h₂⟩ := isRandom_prod_iff.mp hp
      exact isRandom_iff.mp ((isRandom_iff.mp hα) hf h₁) measurable_id h₂

/-- Forward evaluation of `curryQbsEquiv`. -/
@[simp, grind =]
theorem curryQbsEquiv_apply (f : QbsHom (X × Y) Z) : curryQbsEquiv f = curry f := rfl

/-- Inverse evaluation of `curryQbsEquiv`. -/
@[simp, grind =]
theorem curryQbsEquiv_symm_apply (g : QbsHom X (QbsHom Y Z)) :
    curryQbsEquiv.symm g = uncurry g := rfl

end ExponentialLaw

end QbsHom

namespace QbsEquiv

section ArrowCongr

variable {X₁ X₂ Y₁ Y₂ : Type*} [QuasiBorelSpace X₁] [QuasiBorelSpace X₂]
  [QuasiBorelSpace Y₁] [QuasiBorelSpace Y₂]

/-- Congruence equivalence on function spaces `QbsHom X₁ Y₁ ≃ᵩ QbsHom X₂ Y₂` induced by
`e₁ : X₁ ≃ᵩ X₂` and `e₂ : Y₁ ≃ᵩ Y₂`. -/
@[expose]
def arrowCongr (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) : QbsHom X₁ Y₁ ≃ᵩ QbsHom X₂ Y₂ where
  val :=
    { toFun f := (e₂.toQbsHom.comp f).comp e₁.symm.toQbsHom
      invFun g := (e₂.symm.toQbsHom.comp g).comp e₁.toQbsHom
      left_inv f := QbsHom.ext fun x ↦ by simp
      right_inv g := QbsHom.ext fun x ↦ by simp }
  property := by
    refine ⟨?_, ?_⟩
    · exact ((QbsHom.precomp e₁.symm.toQbsHom).isQbsHom.comp
        (QbsHom.postcomp e₂.toQbsHom).isQbsHom)
    · exact ((QbsHom.precomp e₁.toQbsHom).isQbsHom.comp
        (QbsHom.postcomp e₂.symm.toQbsHom).isQbsHom)

/-- Forward evaluation of `QbsEquiv.arrowCongr`. -/
@[simp, grind =]
theorem arrowCongr_apply (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) (f : QbsHom X₁ Y₁) (x₂ : X₂) :
    e₁.arrowCongr e₂ f x₂ = e₂ (f (e₁.symm x₂)) := rfl

/-- Inverse evaluation of `QbsEquiv.arrowCongr`. -/
@[simp, grind =]
theorem arrowCongr_symm_apply (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) (g : QbsHom X₂ Y₂) (x₁ : X₁) :
    (e₁.arrowCongr e₂).symm g x₁ = e₂.symm (g (e₁ x₁)) := rfl

end ArrowCongr

end QbsEquiv

end PaperLib.MeasureTheory
