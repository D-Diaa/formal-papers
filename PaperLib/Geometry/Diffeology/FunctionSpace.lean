module

public import PaperLib.Geometry.Diffeology.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Functional Diffeology, Cartesian Closedness, and Smooth Homotopy

This module equips spaces of bundled smooth maps `Diffeology.DSmoothMap X Y` with the functional
diffeology, establishes Cartesian closedness of diffeological spaces via the exponential law
`DSmoothMap (X × Y) Z ≃ᵈ DSmoothMap X (DSmoothMap Y Z)`, and develops smooth paths and smooth
homotopy as an equivalence relation compatible with composition.

## Main declarations

- `Diffeology.DSmoothMap.instDiffeologicalSpace`: functional diffeology on `DSmoothMap X Y`,
  characterized by `Diffeology.DSmoothMap.isPlot_iff` and
  `Diffeology.DSmoothMap.isPlot_iff_comp`.
- `Diffeology.dSmooth_eval_prod`, `Diffeology.DSmoothMap.evalProd`,
  `Diffeology.DSmoothMap.evalAt`: smoothness and bundled forms of joint and pointwise evaluation.
- `Diffeology.dSmooth_comp_prod`, `Diffeology.DSmoothMap.compProd`,
  `Diffeology.DSmoothMap.postcomp`, `Diffeology.DSmoothMap.precomp`: smoothness of composition.
- `Diffeology.dSmooth_constMap`, `Diffeology.DSmoothMap.constMap`,
  `Diffeology.DSmoothMap.isInduction_const`: smoothness and induction property of constant maps.
- `Diffeology.DSmoothMap.slice`, `Diffeology.DSmoothMap.curry`, `Diffeology.DSmoothMap.uncurry`,
  `Diffeology.DSmoothMap.curryDDiffeomorph`, `Diffeology.DDiffeomorph.arrowCongr`: exponential
  law and congruence diffeomorphisms on mapping spaces.
- `Diffeology.DSmoothPath`, `Diffeology.DSmoothHomotopy`, `Diffeology.DSmoothHomotopic`,
  `Diffeology.dSmoothHomotopic_iff_exists_path`, `Diffeology.dSmoothHomotopicSetoid`: smooth paths,
  smooth homotopies, path-space characterization, equivalence relation, and separating witnesses.
-/

@[expose] public section

noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Topology

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-! ### 1. Functional diffeology on `DSmoothMap X Y` -/

namespace DSmoothMap

section FunctionalDiffeology

variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- The functional diffeology on `DSmoothMap X Y`: a parametrization `p : 𝔼ⁿ → DSmoothMap X Y`
is a plot precisely when the uncurried evaluation map `(z, x) ↦ p z x : 𝔼ⁿ × X → Y` is smooth. -/
instance instDiffeologicalSpace : DiffeologicalSpace (DSmoothMap X Y) where
  plots n := {p : 𝔼ⁿ → DSmoothMap X Y | DSmooth (fun zx : 𝔼ⁿ × X ↦ p zx.1 zx.2)}
  constant_plots f := f.dSmooth.comp dSmooth_snd
  plot_reparam hp hf := hp.comp (hf.dSmooth.prodMap dSmooth_id)
  locality {n p} hp k r hr := by
    obtain ⟨hr₁, hr₂⟩ := isPlot_prod_iff.mp hr
    have hr₁_cd : ContDiff ℝ ∞ (Prod.fst ∘ r) := hr₁.contDiff
    refine DiffeologicalSpace.locality fun u₀ ↦ ?_
    obtain ⟨u, hu, hru₀, hu'⟩ := hp (r u₀).1
    have hV : IsOpen ((Prod.fst ∘ r) ⁻¹' u) := hr₁_cd.continuous.isOpen_preimage _ hu
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV u₀ hru₀
    let ψ := OpenPartialHomeomorph.univBall u₀ ε
    have htarget : ψ.target = Metric.ball u₀ ε := OpenPartialHomeomorph.univBall_target u₀ hε
    have hψu : ∀ v : 𝔼ᵏ, (r (ψ v)).1 ∈ u := fun v ↦
      hball (htarget ▸ ψ.map_source (by simp [ψ, OpenPartialHomeomorph.univBall_source]))
    have hq : DSmooth (fun zx : 𝔼ᵏ × X ↦ p (r (ψ zx.1)).1 zx.2) :=
      hu' hψu (hr₁_cd.comp OpenPartialHomeomorph.contDiff_univBall)
    refine ⟨Metric.ball u₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
      fun {l g} hgb hgd ↦ ?_⟩
    have hg_tar : MapsTo g univ ψ.target := fun w _ ↦ htarget ▸ hgb w
    have hsymm_g : ContDiff ℝ ∞ (ψ.symm ∘ g) :=
      (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := u₀) (r := ε)).comp_contDiff hgd hgb
    have hplot : IsPlot (fun w : 𝔼ˡ ↦ p (r (ψ (ψ.symm (g w)))).1 (r (g w)).2) :=
      hq l (fun w ↦ (ψ.symm (g w), (r (g w)).2))
        (isPlot_prod_iff.mpr ⟨hsymm_g.isPlot, isPlot_reparam hr₂ hgd⟩)
    have heq : ((fun zx : 𝔼ⁿ × X ↦ p zx.1 zx.2) ∘ r) ∘ g =
        fun w : 𝔼ˡ ↦ p (r (ψ (ψ.symm (g w)))).1 (r (g w)).2 := by
      ext w
      simp only [Function.comp_apply, ψ.right_inv (hg_tar (mem_univ w))]
    exact heq ▸ hplot

/-- A parametrization `p : 𝔼ⁿ → DSmoothMap X Y` is a plot of the functional diffeology if and
only if its uncurried evaluation map `(z, x) ↦ p z x : 𝔼ⁿ × X → Y` is smooth. -/
@[simp, grind =]
theorem isPlot_iff {n : ℕ} {p : 𝔼ⁿ → DSmoothMap X Y} :
    IsPlot p ↔ DSmooth (fun zx : 𝔼ⁿ × X ↦ p zx.1 zx.2) :=
  Iff.rfl

/-- Plot characterization of the functional diffeology by smooth reparametrizations and source
plots: `p : 𝔼ⁿ → DSmoothMap X Y` is a plot if and only if `w ↦ p (f w) (q w)` is a plot of `Y`
for every `C^∞` map `f : 𝔼ᵐ → 𝔼ⁿ` and every plot `q : 𝔼ᵐ → X`. -/
theorem isPlot_iff_comp {n : ℕ} {p : 𝔼ⁿ → DSmoothMap X Y} :
    IsPlot p ↔ ∀ {m : ℕ} {f : 𝔼ᵐ → 𝔼ⁿ} {q : 𝔼ᵐ → X},
      ContDiff ℝ ∞ f → IsPlot q → IsPlot (fun w ↦ p (f w) (q w)) := by
  rw [isPlot_iff]
  refine ⟨fun hp m f q hf hq ↦ hp m (fun w ↦ (f w, q w)) (isPlot_prod_iff.mpr ⟨hf.isPlot, hq⟩),
    fun h m r hr ↦ ?_⟩
  obtain ⟨hr₁, hr₂⟩ := isPlot_prod_iff.mp hr
  exact h hr₁.contDiff hr₂

end FunctionalDiffeology

end DSmoothMap

/-! ### 2. Evaluation, composition, and constant-map induction -/

section EvalAndComp

variable {X Y Z W : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [DiffeologicalSpace Z] [DiffeologicalSpace W]

/-- The evaluation map `(f, x) ↦ f x : DSmoothMap X Y × X → Y` is smooth. -/
@[fun_prop]
theorem dSmooth_eval_prod : DSmooth (fun fx : DSmoothMap X Y × X ↦ fx.1 fx.2) := by
  intro n pq hpq
  obtain ⟨hp, hq⟩ := isPlot_prod_iff.mp hpq
  exact (DSmoothMap.isPlot_iff_comp.mp hp) contDiff_id hq

/-- Joint evaluation `z ↦ f z (g z)` of smooth maps `f : Z → DSmoothMap X Y` and `g : Z → X`
is smooth. -/
@[fun_prop]
theorem DSmooth.eval_apply {f : Z → DSmoothMap X Y} {g : Z → X}
    (hf : DSmooth f) (hg : DSmooth g) : DSmooth (fun z ↦ f z (g z)) :=
  dSmooth_eval_prod.comp (hf.prodMk hg)

/-- Pointwise evaluation `f ↦ f x : DSmoothMap X Y → Y` at a fixed point `x : X` is smooth. -/
@[fun_prop]
theorem dSmooth_evalAt (x : X) : DSmooth (fun f : DSmoothMap X Y ↦ f x) :=
  dSmooth_id.eval_apply dSmooth_const

/-- The joint composition map `(g, f) ↦ g.comp f : DSmoothMap Y Z × DSmoothMap X Y → DSmoothMap X Z`
is smooth. -/
@[fun_prop]
theorem dSmooth_comp_prod :
    DSmooth (fun gf : DSmoothMap Y Z × DSmoothMap X Y ↦ gf.1.comp gf.2) := by
  intro n p hp
  obtain ⟨hp₂, hp₁⟩ := isPlot_prod_iff.mp hp
  rw [DSmoothMap.isPlot_iff]
  have hp₂' : DSmooth (fun zy : 𝔼ⁿ × Y ↦ (p zy.1).1 zy.2) := DSmoothMap.isPlot_iff.mp hp₂
  have hp₁' : DSmooth (fun zx : 𝔼ⁿ × X ↦ (p zx.1).2 zx.2) := DSmoothMap.isPlot_iff.mp hp₁
  simpa only [Function.comp_def, DSmoothMap.comp_apply] using hp₂'.comp (dSmooth_fst.prodMk hp₁')

/-- Pointwise composition `w ↦ (g w).comp (f w)` of smooth maps into mapping spaces is smooth. -/
@[fun_prop]
theorem DSmooth.dSmoothMap_comp {g : W → DSmoothMap Y Z} {f : W → DSmoothMap X Y}
    (hg : DSmooth g) (hf : DSmooth f) : DSmooth (fun w ↦ (g w).comp (f w)) :=
  dSmooth_comp_prod.comp (hg.prodMk hf)

/-- The constant-map embedding `DSmoothMap.const X : Y → DSmoothMap X Y` is smooth. -/
@[fun_prop]
theorem dSmooth_constMap : DSmooth (DSmoothMap.const X : Y → DSmoothMap X Y) := by
  intro n q hq
  rw [DSmoothMap.isPlot_iff]
  simpa only [Function.comp_def, DSmoothMap.const_apply] using hq.dSmooth.comp dSmooth_fst

end EvalAndComp

namespace DSmoothMap

section BundledEvalAndComp

variable {X Y Z : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y] [DiffeologicalSpace Z]

/-- Joint evaluation `(f, x) ↦ f x` bundled as a `DSmoothMap (DSmoothMap X Y × X) Y`. -/
def evalProd : DSmoothMap (DSmoothMap X Y × X) Y :=
  ⟨fun fx ↦ fx.1 fx.2, dSmooth_eval_prod⟩

/-- Underlying function of `evalProd`. -/
theorem evalProd_def :
    ⇑(evalProd : DSmoothMap (DSmoothMap X Y × X) Y) = fun fx ↦ fx.1 fx.2 := rfl

/-- Evaluating `evalProd` on `(f, x)` returns `f x`. -/
@[simp, grind =] theorem evalProd_apply (fx : DSmoothMap X Y × X) :
    (evalProd : DSmoothMap (DSmoothMap X Y × X) Y) fx = fx.1 fx.2 := rfl

/-- Point-evaluation `f ↦ f x` at `x : X` bundled as a `DSmoothMap (DSmoothMap X Y) Y`. -/
def evalAt (x : X) : DSmoothMap (DSmoothMap X Y) Y :=
  ⟨fun f ↦ f x, dSmooth_evalAt x⟩

/-- Underlying function of `evalAt x`. -/
theorem evalAt_def (x : X) : ⇑(evalAt x : DSmoothMap (DSmoothMap X Y) Y) = fun f ↦ f x := rfl

/-- Evaluating `evalAt x` on `f` returns `f x`. -/
@[simp, grind =] theorem evalAt_apply (x : X) (f : DSmoothMap X Y) : evalAt x f = f x := rfl

/-- Joint composition `(g, f) ↦ g.comp f` bundled as a smooth map
`DSmoothMap (DSmoothMap Y Z × DSmoothMap X Y) (DSmoothMap X Z)`. -/
def compProd : DSmoothMap (DSmoothMap Y Z × DSmoothMap X Y) (DSmoothMap X Z) :=
  ⟨fun gf ↦ gf.1.comp gf.2, dSmooth_comp_prod⟩

/-- Underlying function of `compProd`. -/
theorem compProd_def :
    ⇑(compProd : DSmoothMap (DSmoothMap Y Z × DSmoothMap X Y) (DSmoothMap X Z)) =
      fun gf ↦ gf.1.comp gf.2 := rfl

/-- Evaluating `compProd` on `(g, f)` returns `g.comp f`. -/
@[simp, grind =] theorem compProd_apply (gf : DSmoothMap Y Z × DSmoothMap X Y) :
    compProd gf = gf.1.comp gf.2 := rfl

/-- Postcomposition `f ↦ g.comp f` with `g : DSmoothMap Y Z` as a bundled smooth map. -/
def postcomp (g : DSmoothMap Y Z) : DSmoothMap (DSmoothMap X Y) (DSmoothMap X Z) :=
  ⟨fun f ↦ g.comp f, dSmooth_const.dSmoothMap_comp dSmooth_id⟩

/-- Underlying function of `postcomp g`. -/
theorem postcomp_def (g : DSmoothMap Y Z) :
    ⇑(postcomp g : DSmoothMap (DSmoothMap X Y) (DSmoothMap X Z)) = fun f ↦ g.comp f := rfl

/-- Evaluating `postcomp g` on `f` returns `g.comp f`. -/
@[simp, grind =] theorem postcomp_apply (g : DSmoothMap Y Z) (f : DSmoothMap X Y) :
    postcomp g f = g.comp f := rfl

/-- Precomposition `g ↦ g.comp f` with `f : DSmoothMap X Y` as a bundled smooth map. -/
def precomp (f : DSmoothMap X Y) : DSmoothMap (DSmoothMap Y Z) (DSmoothMap X Z) :=
  ⟨fun g ↦ g.comp f, dSmooth_id.dSmoothMap_comp dSmooth_const⟩

/-- Underlying function of `precomp f`. -/
theorem precomp_def (f : DSmoothMap X Y) :
    ⇑(precomp f : DSmoothMap (DSmoothMap Y Z) (DSmoothMap X Z)) = fun g ↦ g.comp f := rfl

/-- Evaluating `precomp f` on `g` returns `g.comp f`. -/
@[simp, grind =] theorem precomp_apply (f : DSmoothMap X Y) (g : DSmoothMap Y Z) :
    precomp f g = g.comp f := rfl

variable (X) in
/-- Constant-function embedding `y ↦ DSmoothMap.const X y` bundled as a smooth map
`DSmoothMap Y (DSmoothMap X Y)`. -/
def constMap : DSmoothMap Y (DSmoothMap X Y) :=
  ⟨DSmoothMap.const X, dSmooth_constMap⟩

/-- Underlying function of `constMap X`. -/
theorem constMap_def : ⇑(constMap X : DSmoothMap Y (DSmoothMap X Y)) = const X := rfl

/-- Evaluating `constMap X` at `y` returns the constant smooth map `const X y`. -/
@[simp, grind =] theorem constMap_apply (y : Y) : constMap X y = const X y := rfl

/-- When `X` is nonempty, `DSmoothMap.const X : Y → DSmoothMap X Y` is an induction. -/
theorem isInduction_const [Nonempty X] :
    IsInduction (DSmoothMap.const X : Y → DSmoothMap X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun y₁ y₂ h ↦ ?_, fun {n q} ↦ ⟨dSmooth_constMap n q, fun hq ↦ ?_⟩⟩
  · simpa only [const_apply] using DFunLike.congr_fun h x₀
  · simpa only [Function.comp_def, const_apply] using (dSmooth_evalAt x₀) n _ hq

end BundledEvalAndComp

/-! ### 3. Exponential law and Cartesian closedness -/

section ExponentialLaw

variable {X Y Z : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y] [DiffeologicalSpace Z]

/-- Slice map `y ↦ f (x, y)` obtained by fixing the first argument `x : X` of
`f : DSmoothMap (X × Y) Z`. -/
def slice (f : DSmoothMap (X × Y) Z) (x : X) : DSmoothMap Y Z :=
  ⟨fun y ↦ f (x, y), f.dSmooth.comp (dSmooth_const.prodMk dSmooth_id)⟩

/-- Underlying function of `f.slice x`. -/
theorem slice_def (f : DSmoothMap (X × Y) Z) (x : X) : ⇑(f.slice x) = fun y ↦ f (x, y) := rfl

/-- Evaluating `f.slice x` at `y` returns `f (x, y)`. -/
@[simp, grind =] theorem slice_apply (f : DSmoothMap (X × Y) Z) (x : X) (y : Y) :
    f.slice x y = f (x, y) := rfl

/-- Exponential currying `DSmoothMap (X × Y) Z → DSmoothMap X (DSmoothMap Y Z)`. -/
def curry (f : DSmoothMap (X × Y) Z) : DSmoothMap X (DSmoothMap Y Z) where
  toFun := f.slice
  dSmooth_toFun n p hp := by
    rw [isPlot_iff]
    exact f.dSmooth.comp ((hp.dSmooth.comp dSmooth_fst).prodMk dSmooth_snd)

/-- Underlying function of `f.curry`. -/
theorem curry_def (f : DSmoothMap (X × Y) Z) : ⇑f.curry = f.slice := rfl

/-- Evaluating `f.curry` at `x` and `y` returns `f (x, y)`. -/
@[simp, grind =] theorem curry_apply (f : DSmoothMap (X × Y) Z) (x : X) (y : Y) :
    f.curry x y = f (x, y) := rfl

/-- Exponential uncurrying `DSmoothMap X (DSmoothMap Y Z) → DSmoothMap (X × Y) Z`. -/
def uncurry (g : DSmoothMap X (DSmoothMap Y Z)) : DSmoothMap (X × Y) Z :=
  ⟨fun xy ↦ g xy.1 xy.2, (g.dSmooth.comp dSmooth_fst).eval_apply dSmooth_snd⟩

/-- Underlying function of `g.uncurry`. -/
theorem uncurry_def (g : DSmoothMap X (DSmoothMap Y Z)) :
    ⇑g.uncurry = fun xy ↦ g xy.1 xy.2 := rfl

/-- Evaluating `g.uncurry` at `p : X × Y` returns `g p.1 p.2`. -/
@[simp, grind =] theorem uncurry_apply (g : DSmoothMap X (DSmoothMap Y Z)) (p : X × Y) :
    g.uncurry p = g p.1 p.2 := rfl

/-- Uncurrying the curry of `f` recovers `f`. -/
@[simp, grind =] theorem uncurry_curry (f : DSmoothMap (X × Y) Z) : f.curry.uncurry = f :=
  ext fun ⟨_, _⟩ ↦ rfl

/-- Currying the uncurry of `g` recovers `g`. -/
@[simp, grind =] theorem curry_uncurry (g : DSmoothMap X (DSmoothMap Y Z)) : g.uncurry.curry = g :=
  ext fun _ ↦ ext fun _ ↦ rfl

/-- The exponential diffeomorphism `DSmoothMap (X × Y) Z ≃ᵈ DSmoothMap X (DSmoothMap Y Z)`,
witnessing Cartesian closedness of diffeological spaces. -/
def curryDDiffeomorph : DSmoothMap (X × Y) Z ≃ᵈ DSmoothMap X (DSmoothMap Y Z) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry
  dSmooth_toFun n p hp := by
    rw [isPlot_iff]
    intro m r hr
    obtain ⟨hr₁, hr₂⟩ := isPlot_prod_iff.mp hr
    rw [isPlot_iff]
    have hp' : DSmooth (fun zxy : 𝔼ⁿ × (X × Y) ↦ p zxy.1 zxy.2) := isPlot_iff.mp hp
    have hmap : DSmooth (fun uy : 𝔼ᵐ × Y ↦ ((r uy.1).1, ((r uy.1).2, uy.2))) :=
      (hr₁.dSmooth.comp dSmooth_fst).prodMk ((hr₂.dSmooth.comp dSmooth_fst).prodMk dSmooth_snd)
    exact hp'.comp hmap
  dSmooth_invFun n q hq := by
    rw [isPlot_iff]
    have hq' : DSmooth (fun zx : 𝔼ⁿ × X ↦ q zx.1 zx.2) := isPlot_iff.mp hq
    have hfst : DSmooth (fun zxy : 𝔼ⁿ × (X × Y) ↦ q zxy.1 zxy.2.1) :=
      hq'.comp (dSmooth_fst.prodMk (dSmooth_fst.comp dSmooth_snd))
    exact hfst.eval_apply (dSmooth_snd.comp dSmooth_snd)

/-- Underlying function of `curryDDiffeomorph`. -/
theorem curryDDiffeomorph_def :
    ⇑(curryDDiffeomorph : DSmoothMap (X × Y) Z ≃ᵈ DSmoothMap X (DSmoothMap Y Z)) = curry := rfl

/-- Applying `curryDDiffeomorph` to `f` returns `f.curry`. -/
@[simp, grind =] theorem curryDDiffeomorph_apply (f : DSmoothMap (X × Y) Z) :
    curryDDiffeomorph f = f.curry := rfl

/-- Applying `curryDDiffeomorph.symm` to `g` returns `g.uncurry`. -/
@[simp, grind =] theorem curryDDiffeomorph_symm_apply (g : DSmoothMap X (DSmoothMap Y Z)) :
    curryDDiffeomorph.symm g = g.uncurry := rfl

end ExponentialLaw

end DSmoothMap

namespace DDiffeomorph

variable {X₁ X₂ Y₁ Y₂ : Type*} [DiffeologicalSpace X₁] [DiffeologicalSpace X₂]
  [DiffeologicalSpace Y₁] [DiffeologicalSpace Y₂]

/-- Canonical diffeomorphism `DSmoothMap X₁ Y₁ ≃ᵈ DSmoothMap X₂ Y₂` induced by diffeomorphisms
`eX : X₁ ≃ᵈ X₂` and `eY : Y₁ ≃ᵈ Y₂` via precomposition with `eX.symm` and postcomposition
with `eY`. -/
def arrowCongr (eX : X₁ ≃ᵈ X₂) (eY : Y₁ ≃ᵈ Y₂) : DSmoothMap X₁ Y₁ ≃ᵈ DSmoothMap X₂ Y₂ where
  toFun f := (eY.toDSmoothMap.comp f).comp eX.symm.toDSmoothMap
  invFun g := (eY.symm.toDSmoothMap.comp g).comp eX.toDSmoothMap
  left_inv f := DSmoothMap.ext fun x ↦ by simp
  right_inv g := DSmoothMap.ext fun x ↦ by simp
  dSmooth_toFun := (dSmooth_const.dSmoothMap_comp dSmooth_id).dSmoothMap_comp dSmooth_const
  dSmooth_invFun := (dSmooth_const.dSmoothMap_comp dSmooth_id).dSmoothMap_comp dSmooth_const

/-- Underlying function of `eX.arrowCongr eY`. -/
theorem arrowCongr_def (eX : X₁ ≃ᵈ X₂) (eY : Y₁ ≃ᵈ Y₂) :
    ⇑(eX.arrowCongr eY) = fun f ↦ (eY.toDSmoothMap.comp f).comp eX.symm.toDSmoothMap := rfl

/-- Applying `eX.arrowCongr eY` conjugates `f` by `eX.symm` and `eY`. -/
@[simp, grind =] theorem arrowCongr_apply (eX : X₁ ≃ᵈ X₂) (eY : Y₁ ≃ᵈ Y₂) (f : DSmoothMap X₁ Y₁) :
    eX.arrowCongr eY f = (eY.toDSmoothMap.comp f).comp eX.symm.toDSmoothMap := rfl

/-- Applying `(eX.arrowCongr eY).symm` conjugates `g` by `eX` and `eY.symm`. -/
@[simp, grind =] theorem arrowCongr_symm_apply (eX : X₁ ≃ᵈ X₂) (eY : Y₁ ≃ᵈ Y₂)
    (g : DSmoothMap X₂ Y₂) :
    (eX.arrowCongr eY).symm g = (eY.symm.toDSmoothMap.comp g).comp eX.toDSmoothMap := rfl

end DDiffeomorph

/-! ### 4. Smooth paths and smooth homotopy -/

/-- The space of smooth paths `ℝ → X` in a diffeological space `X`, equipped with the functional
diffeology. -/
abbrev DSmoothPath (X : Type*) [DiffeologicalSpace X] : Type _ :=
  DSmoothMap ℝ X

namespace DSmoothPath

variable {X : Type*} [DiffeologicalSpace X]

/-- Initial-point evaluation `γ ↦ γ 0` on the smooth path space `DSmoothPath X`. -/
def evalZero : DSmoothMap (DSmoothPath X) X :=
  DSmoothMap.evalAt 0

/-- Definitional unfolding of `evalZero` as `DSmoothMap.evalAt 0`. -/
theorem evalZero_def : (evalZero : DSmoothMap (DSmoothPath X) X) = DSmoothMap.evalAt 0 := rfl

/-- Evaluating `evalZero` on a smooth path `γ` returns `γ 0`. -/
@[simp, grind =] theorem evalZero_apply (γ : DSmoothPath X) : evalZero γ = γ 0 := rfl

/-- Terminal-point evaluation `γ ↦ γ 1` on the smooth path space `DSmoothPath X`. -/
def evalOne : DSmoothMap (DSmoothPath X) X :=
  DSmoothMap.evalAt 1

/-- Definitional unfolding of `evalOne` as `DSmoothMap.evalAt 1`. -/
theorem evalOne_def : (evalOne : DSmoothMap (DSmoothPath X) X) = DSmoothMap.evalAt 1 := rfl

/-- Evaluating `evalOne` on a smooth path `γ` returns `γ 1`. -/
@[simp, grind =] theorem evalOne_apply (γ : DSmoothPath X) : evalOne γ = γ 1 := rfl

end DSmoothPath

/-- A smooth homotopy between two bundled smooth maps `f, g : DSmoothMap X Y` is a bundled smooth
map `H : DSmoothMap (ℝ × X) Y` satisfying `H (0, x) = f x` and `H (1, x) = g x` for all `x : X`. -/
structure DSmoothHomotopy {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (f g : DSmoothMap X Y) where
  /-- The underlying smooth homotopy map `ℝ × X → Y`. -/
  toDSmoothMap : DSmoothMap (ℝ × X) Y
  /-- Initial boundary condition `H (0, x) = f x`. -/
  apply_zero (x : X) : toDSmoothMap (0, x) = f x
  /-- Terminal boundary condition `H (1, x) = g x`. -/
  apply_one (x : X) : toDSmoothMap (1, x) = g x

namespace DSmoothHomotopy

section Basic

variable {X Y Z : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y] [DiffeologicalSpace Z]

/-- `DSmoothHomotopy f g` coerces to functions `ℝ × X → Y` with injective coercion. -/
instance instFunLike {f g : DSmoothMap X Y} : FunLike (DSmoothHomotopy f g) (ℝ × X) Y where
  coe H := H.toDSmoothMap
  coe_injective
    | ⟨h₁, _, _⟩, ⟨h₂, _, _⟩, h => by
      obtain rfl : h₁ = h₂ := DFunLike.coe_injective h
      rfl

/-- Two smooth homotopies are equal if they agree pointwise on `ℝ × X`. -/
@[ext] theorem ext {f g : DSmoothMap X Y} {H₁ H₂ : DSmoothHomotopy f g}
    (h : ∀ tx, H₁ tx = H₂ tx) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

/-- Coercion of `H.toDSmoothMap` agrees with the function coercion of `H`. -/
@[simp, grind =] theorem coe_toDSmoothMap {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) :
    ⇑H.toDSmoothMap = H := rfl

/-- Every smooth homotopy is diffeologically smooth on `ℝ × X`. -/
@[fun_prop] protected theorem dSmooth {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) :
    DSmooth H := H.toDSmoothMap.dSmooth

/-- At time `0`, a smooth homotopy `H : DSmoothHomotopy f g` evaluates to `f`. -/
@[simp, grind =] theorem apply_zero' {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) (x : X) :
    H (0, x) = f x := H.apply_zero x

/-- At time `1`, a smooth homotopy `H : DSmoothHomotopy f g` evaluates to `g`. -/
@[simp, grind =] theorem apply_one' {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) (x : X) :
    H (1, x) = g x := H.apply_one x

/-- Constant (reflexive) smooth homotopy from `f` to `f`. -/
protected def refl (f : DSmoothMap X Y) : DSmoothHomotopy f f where
  toDSmoothMap := f.comp DSmoothMap.snd
  apply_zero _ := rfl
  apply_one _ := rfl

/-- Underlying smooth map of `DSmoothHomotopy.refl f`. -/
theorem refl_def (f : DSmoothMap X Y) :
    (DSmoothHomotopy.refl f).toDSmoothMap = f.comp DSmoothMap.snd := rfl

/-- Evaluating `DSmoothHomotopy.refl f` at `(t, x)` returns `f x`. -/
@[simp, grind =] theorem refl_apply (f : DSmoothMap X Y) (tx : ℝ × X) :
    DSmoothHomotopy.refl f tx = f tx.2 := rfl

/-- Time-reversed (symmetric) smooth homotopy `(t, x) ↦ H (1 - t, x)` from `g` to `f`. -/
@[symm] protected def symm {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) :
    DSmoothHomotopy g f where
  toDSmoothMap :=
    ⟨fun tx ↦ H (1 - tx.1, tx.2),
      H.dSmooth.comp (((contDiff_const.sub contDiff_id).dSmooth).prodMap dSmooth_id)⟩
  apply_zero x := by simp
  apply_one x := by simp

/-- Underlying function of `H.symm`. -/
theorem symm_def {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g) :
    ⇑H.symm = fun tx ↦ H (1 - tx.1, tx.2) := rfl

/-- Evaluating `H.symm` at `(t, x)` returns `H (1 - t, x)`. -/
@[simp, grind =] theorem symm_apply {f g : DSmoothMap X Y} (H : DSmoothHomotopy f g)
    (tx : ℝ × X) : H.symm tx = H (1 - tx.1, tx.2) := rfl

private lemma dSmooth_trans_aux {f g h : DSmoothMap X Y}
    (H₁ : DSmoothHomotopy f g) (H₂ : DSmoothHomotopy g h)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ₀ : ∀ {t : ℝ}, t ≤ 1 / 4 → τ t = 0) (hτ₁ : ∀ {t : ℝ}, 3 / 4 ≤ t → τ t = 1) :
    DSmooth (fun tx : ℝ × X ↦
      if tx.1 ≤ 1 / 2 then H₁ (τ (2 * tx.1), tx.2) else H₂ (τ (2 * tx.1 - 1), tx.2)) := by
  let F : ℝ × X → Y := fun tx ↦
    if tx.1 ≤ 1 / 2 then H₁ (τ (2 * tx.1), tx.2) else H₂ (τ (2 * tx.1 - 1), tx.2)
  have hF₁ : DSmooth (fun tx : ℝ × X ↦ H₁ (τ (2 * tx.1), tx.2)) :=
    H₁.dSmooth.comp ((hτ.comp (contDiff_const.mul contDiff_id)).dSmooth.prodMap dSmooth_id)
  have hF₂ : DSmooth (fun tx : ℝ × X ↦ H₂ (τ (2 * tx.1 - 1), tx.2)) :=
    H₂.dSmooth.comp
      ((hτ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).dSmooth.prodMap dSmooth_id)
  intro n p hp
  obtain ⟨hp₁, _⟩ := isPlot_prod_iff.mp hp
  have hp₁_cont : Continuous (Prod.fst ∘ p) := hp₁.contDiff.continuous
  refine DiffeologicalSpace.locality fun z ↦ ?_
  by_cases hz : (p z).1 < 5 / 8
  · refine ⟨(Prod.fst ∘ p) ⁻¹' Iio (5 / 8), hp₁_cont.isOpen_preimage _ isOpen_Iio, hz,
      fun {m r} hru hrd ↦ ?_⟩
    have hplot := hF₁ m (p ∘ r) (isPlot_reparam hp hrd)
    have heq : F ∘ (p ∘ r) = (fun tx : ℝ × X ↦ H₁ (τ (2 * tx.1), tx.2)) ∘ (p ∘ r) := by
      ext w; simp only [Function.comp_apply, F]
      split_ifs with hw
      · rfl
      · have hw_lt : (p (r w)).1 < 5 / 8 := hru w
        rw [hτ₀ (by linarith), hτ₁ (by linarith), H₂.apply_zero', H₁.apply_one']
    exact heq.symm ▸ hplot
  · have hz' : (3 / 8 : ℝ) < (p z).1 := by linarith
    refine ⟨(Prod.fst ∘ p) ⁻¹' Ioi (3 / 8), hp₁_cont.isOpen_preimage _ isOpen_Ioi, hz',
      fun {m r} hru hrd ↦ ?_⟩
    have hplot := hF₂ m (p ∘ r) (isPlot_reparam hp hrd)
    have heq : F ∘ (p ∘ r) = (fun tx : ℝ × X ↦ H₂ (τ (2 * tx.1 - 1), tx.2)) ∘ (p ∘ r) := by
      ext w; simp only [Function.comp_apply, F]
      split_ifs with hw
      · have hw_gt : (3 / 8 : ℝ) < (p (r w)).1 := hru w
        rw [hτ₁ (by linarith), hτ₀ (by linarith), H₁.apply_one', H₂.apply_zero']
      · rfl
    exact heq.symm ▸ hplot

/-- Smooth concatenation of `H₁ : DSmoothHomotopy f g` and `H₂ : DSmoothHomotopy g h`, flattened
around `t = 1 / 2` via `Real.smoothTransition` and glued by `DiffeologicalSpace.locality`. -/
@[trans] protected def trans {f g h : DSmoothMap X Y}
    (H₁ : DSmoothHomotopy f g) (H₂ : DSmoothHomotopy g h) : DSmoothHomotopy f h where
  toDSmoothMap :=
    ⟨fun tx ↦
      if tx.1 ≤ 1 / 2 then H₁ (Real.smoothTransition (2 * (2 * tx.1) - 1 / 2), tx.2)
      else H₂ (Real.smoothTransition (2 * (2 * tx.1 - 1) - 1 / 2), tx.2), by
      exact dSmooth_trans_aux H₁ H₂ (τ := fun s ↦ Real.smoothTransition (2 * s - 1 / 2))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
        (fun ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith))
        (fun ht ↦ Real.smoothTransition.one_of_one_le (by linarith))⟩
  apply_zero x := by
    simp only [DSmoothMap.coe_mk]
    split_ifs with h0
    · rw [Real.smoothTransition.zero_of_nonpos (by norm_num), H₁.apply_zero']
    · exfalso; norm_num at h0
  apply_one x := by
    simp only [DSmoothMap.coe_mk]
    split_ifs with h1
    · exfalso; norm_num at h1
    · rw [Real.smoothTransition.one_of_one_le (by norm_num), H₂.apply_one']

/-- Pointwise formula for the concatenated smooth homotopy `H₁.trans H₂`. -/
theorem trans_def {f g h : DSmoothMap X Y}
    (H₁ : DSmoothHomotopy f g) (H₂ : DSmoothHomotopy g h) (tx : ℝ × X) :
    H₁.trans H₂ tx =
      if tx.1 ≤ 1 / 2 then H₁ (Real.smoothTransition (2 * (2 * tx.1) - 1 / 2), tx.2)
      else H₂ (Real.smoothTransition (2 * (2 * tx.1 - 1) - 1 / 2), tx.2) := rfl

/-- Precomposition (whiskering on the right) of a smooth homotopy `H : DSmoothHomotopy f₁ f₂`
with `k : DSmoothMap Z X`. -/
def compRight {f₁ f₂ : DSmoothMap X Y} (H : DSmoothHomotopy f₁ f₂) (k : DSmoothMap Z X) :
    DSmoothHomotopy (f₁.comp k) (f₂.comp k) where
  toDSmoothMap := H.toDSmoothMap.comp ((DSmoothMap.id ℝ).prodMap k)
  apply_zero z := by simp
  apply_one z := by simp

/-- Underlying smooth map of `H.compRight k`. -/
theorem compRight_def {f₁ f₂ : DSmoothMap X Y} (H : DSmoothHomotopy f₁ f₂) (k : DSmoothMap Z X) :
    (H.compRight k).toDSmoothMap = H.toDSmoothMap.comp ((DSmoothMap.id ℝ).prodMap k) := rfl

/-- Evaluating `H.compRight k` at `(t, z)` returns `H (t, k z)`. -/
@[simp, grind =] theorem compRight_apply {f₁ f₂ : DSmoothMap X Y} (H : DSmoothHomotopy f₁ f₂)
    (k : DSmoothMap Z X) (tz : ℝ × Z) : H.compRight k tz = H (tz.1, k tz.2) := rfl

/-- Postcomposition (whiskering on the left) of a smooth homotopy `H : DSmoothHomotopy f₁ f₂`
with `l : DSmoothMap Y Z`. -/
def compLeft {f₁ f₂ : DSmoothMap X Y} (l : DSmoothMap Y Z) (H : DSmoothHomotopy f₁ f₂) :
    DSmoothHomotopy (l.comp f₁) (l.comp f₂) where
  toDSmoothMap := l.comp H.toDSmoothMap
  apply_zero x := by simp
  apply_one x := by simp

/-- Underlying smooth map of `H.compLeft l`. -/
theorem compLeft_def {f₁ f₂ : DSmoothMap X Y} (l : DSmoothMap Y Z) (H : DSmoothHomotopy f₁ f₂) :
    (H.compLeft l).toDSmoothMap = l.comp H.toDSmoothMap := rfl

/-- Evaluating `H.compLeft l` at `tx` returns `l (H tx)`. -/
@[simp, grind =] theorem compLeft_apply {f₁ f₂ : DSmoothMap X Y} (l : DSmoothMap Y Z)
    (H : DSmoothHomotopy f₁ f₂) (tx : ℝ × X) : H.compLeft l tx = l (H tx) := rfl

end Basic

end DSmoothHomotopy

/-- Two bundled smooth maps `f, g : DSmoothMap X Y` are smoothly homotopic if there exists a
`DSmoothHomotopy f g`. -/
def DSmoothHomotopic {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
    (f g : DSmoothMap X Y) : Prop :=
  Nonempty (DSmoothHomotopy f g)

section HomotopicAPI

variable {X Y Z : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y] [DiffeologicalSpace Z]

/-- Definitional unfolding of `DSmoothHomotopic f g` as `Nonempty (DSmoothHomotopy f g)`. -/
theorem dSmoothHomotopic_def (f g : DSmoothMap X Y) :
    DSmoothHomotopic f g = Nonempty (DSmoothHomotopy f g) := rfl

/-- Two bundled smooth maps are smoothly homotopic if and only if `DSmoothHomotopy f g` is
nonempty. -/
@[simp, grind =] theorem dSmoothHomotopic_iff {f g : DSmoothMap X Y} :
    DSmoothHomotopic f g ↔ Nonempty (DSmoothHomotopy f g) := Iff.rfl

/-- Path-space characterization of smooth homotopy: `f` and `g` are smoothly homotopic if and
only if they are joined by a smooth path `γ : DSmoothMap ℝ (DSmoothMap X Y)` with `γ 0 = f` and
`γ 1 = g`. -/
theorem dSmoothHomotopic_iff_exists_path {f g : DSmoothMap X Y} :
    DSmoothHomotopic f g ↔ ∃ γ : DSmoothMap ℝ (DSmoothMap X Y), γ 0 = f ∧ γ 1 = g := by
  refine ⟨fun ⟨H⟩ ↦ ⟨H.toDSmoothMap.curry, ?_, ?_⟩, fun ⟨γ, h₀, h₁⟩ ↦ ⟨⟨γ.uncurry, ?_, ?_⟩⟩⟩
  · ext x; simp [H.apply_zero x]
  · ext x; simp [H.apply_one x]
  · intro x; simp [h₀]
  · intro x; simp [h₁]

namespace DSmoothHomotopic

/-- Smooth homotopy is reflexive. -/
@[refl] theorem refl (f : DSmoothMap X Y) : DSmoothHomotopic f f :=
  ⟨DSmoothHomotopy.refl f⟩

/-- Smooth homotopy is symmetric. -/
@[symm] theorem symm {f g : DSmoothMap X Y} (h : DSmoothHomotopic f g) : DSmoothHomotopic g f :=
  h.map DSmoothHomotopy.symm

/-- Smooth homotopy is transitive. -/
@[trans] theorem trans {f g k : DSmoothMap X Y}
    (h₁ : DSmoothHomotopic f g) (h₂ : DSmoothHomotopic g k) : DSmoothHomotopic f k :=
  h₁.map2 DSmoothHomotopy.trans h₂

/-- Smooth homotopy is an equivalence relation on `DSmoothMap X Y`. -/
theorem equivalence : Equivalence (@DSmoothHomotopic X Y _ _) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Precomposition preserves smooth homotopy. -/
theorem comp_right {f₁ f₂ : DSmoothMap X Y} (hf : DSmoothHomotopic f₁ f₂) (k : DSmoothMap Z X) :
    DSmoothHomotopic (f₁.comp k) (f₂.comp k) :=
  hf.map fun H ↦ H.compRight k

/-- Postcomposition preserves smooth homotopy. -/
theorem comp_left {f₁ f₂ : DSmoothMap X Y} (l : DSmoothMap Y Z) (hf : DSmoothHomotopic f₁ f₂) :
    DSmoothHomotopic (l.comp f₁) (l.comp f₂) :=
  hf.map fun H ↦ H.compLeft l

/-- Joint composition of smoothly homotopic maps is smoothly homotopic. -/
theorem comp {g₁ g₂ : DSmoothMap Y Z} {f₁ f₂ : DSmoothMap X Y}
    (hg : DSmoothHomotopic g₁ g₂) (hf : DSmoothHomotopic f₁ f₂) :
    DSmoothHomotopic (g₁.comp f₁) (g₂.comp f₂) :=
  (hg.comp_right f₁).trans (hf.comp_left g₂)

end DSmoothHomotopic

variable (X Y) in
/-- Setoid of smooth homotopy classes `[X, Y]_d` on `DSmoothMap X Y`. -/
def dSmoothHomotopicSetoid : Setoid (DSmoothMap X Y) where
  r := DSmoothHomotopic
  iseqv := DSmoothHomotopic.equivalence

/-- Relation of `dSmoothHomotopicSetoid X Y` is `DSmoothHomotopic`. -/
theorem dSmoothHomotopicSetoid_def (f g : DSmoothMap X Y) :
    (dSmoothHomotopicSetoid X Y).r f g = DSmoothHomotopic f g := rfl

end HomotopicAPI

/-! ### Non-vacuity and separation witnesses for smooth homotopy -/

section Witnesses

/-- The zero smooth map `0 : DSmoothMap ℝ ℝ` is distinct from `DSmoothMap.id ℝ`. -/
theorem zero_ne_id_dSmoothMap_real : (0 : DSmoothMap ℝ ℝ) ≠ DSmoothMap.id ℝ := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-- Linear contraction homotopy `(t, x) ↦ t * x` witnessing `DSmoothHomotopic 0 (DSmoothMap.id ℝ)`
between two distinct smooth maps on `ℝ`. -/
theorem dSmoothHomotopic_zero_id_real :
    DSmoothHomotopic (0 : DSmoothMap ℝ ℝ) (DSmoothMap.id ℝ) :=
  ⟨{ toDSmoothMap := ⟨fun tx ↦ tx.1 * tx.2, (contDiff_fst.mul contDiff_snd).dSmooth⟩
     apply_zero := fun _ ↦ by simp
     apply_one := fun _ ↦ by simp }⟩

/-- Non-vacuity witness on `DSmoothMap ℝ ℝ`: there exist distinct smooth maps that are smoothly
homotopic. -/
theorem exists_ne_and_dSmoothHomotopic_real :
    ∃ f g : DSmoothMap ℝ ℝ, f ≠ g ∧ DSmoothHomotopic f g :=
  ⟨0, DSmoothMap.id ℝ, zero_ne_id_dSmoothMap_real, dSmoothHomotopic_zero_id_real⟩

/-- Negative witness on the nontrivial coproduct target `ℝ ⊕ ℝ`: the constant left-summand and
right-summand maps `ℝ → ℝ ⊕ ℝ` are not smoothly homotopic. -/
theorem not_dSmoothHomotopic_inl_const_inr_const_real :
    ¬ DSmoothHomotopic
      ((DSmoothMap.inl : DSmoothMap ℝ (ℝ ⊕ ℝ)).comp (DSmoothMap.const ℝ 0))
      ((DSmoothMap.inr : DSmoothMap ℝ (ℝ ⊕ ℝ)).comp (DSmoothMap.const ℝ 0)) := by
  rintro ⟨H⟩
  let p : 𝔼¹ → ℝ ⊕ ℝ := fun z ↦ H (z 0, 0)
  have hp : IsPlot p :=
    H.dSmooth 1 (fun z ↦ (z 0, (0 : ℝ)))
      (isPlot_prod_iff.mpr ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot,
        isPlot_const⟩)
  have hp0 : p 0 = Sum.inl 0 := by simp [p]
  have hp1 : p (EuclideanSpace.single 0 1) = Sum.inr 0 := by simp [p]
  rcases isPlot_sum_iff.mp hp with ⟨q, _, hpq⟩ | ⟨q, _, hpq⟩
  · have h1 : Sum.inr (0 : ℝ) = Sum.inl (q (EuclideanSpace.single 0 1)) :=
      hp1.symm.trans (congr_fun hpq (EuclideanSpace.single 0 1))
    cases h1
  · have h0 : Sum.inl (0 : ℝ) = Sum.inr (q 0) :=
      hp0.symm.trans (congr_fun hpq 0)
    cases h0

end Witnesses

end Diffeology
