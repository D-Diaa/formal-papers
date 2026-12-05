module

public import PaperLib.Geometry.Diffeology.Algebra
public import PaperLib.Geometry.Diffeology.Category
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Diffeological Vector Spaces, the Category `DVect`, and Fine Diffeologies

Functional, categorical, and fine-diffeology theory of real diffeological vector spaces:
1. Closure of `IsDiffeologicalModule` under `⊤`, `sInf`, `iInf`, and linear-map pullbacks.
2. Bundled smooth linear maps `DSmoothLinearMap V W` (`L^∞(V, W)`) with subdiffeology from
   `DSmoothMap V W`, `IsDiffeologicalModule ℝ`, smooth evaluation, and `DSmoothLinearEquiv V W`.
3. `fineDiffeology V`, `IsFineDiffeologicalVectorSpace`, local finite-dimensional plot
   characterization, identification with `NormedSpace.toDiffeology` in finite dimensions,
   permanence under equivalences, submodules, quotients, binary and finite products, and witnesses.
4. Category `DVect.{u}`, forgetful functors to `Dflg` and `ModuleCat ℝ`, limits/colimits, and
   adjunctions `freeDVectFunctor ⊣ forgetToDflg` and `fine ⊣ forgetToModuleCat ⊣ coarse`.

## Main declarations

* Lattice closure: `isDiffeologicalModule_top`, `isDiffeologicalModule_sInf`,
  `isDiffeologicalModule_iInf`, `isDiffeologicalModule_induced_linearMap`.
* Smooth linear maps: `DSmoothLinearMap`, `DSmoothLinearMap.instDiffeologicalSpace`,
  `DSmoothLinearMap.instIsDiffeologicalModule`, `dSmooth_eval_dSmoothLinearMap`,
  `DSmoothLinearEquiv`.
* Fine diffeology: `fineDiffeology`, `instIsDiffeologicalModuleFine`, `fineDiffeology_le`,
  `dSmooth_linearMap_of_fine`, `IsFineDiffeologicalVectorSpace`, `isPlot_fineDiffeology_iff`,
  `fineDiffeology_eq_standard_of_finiteDimensional`, `isFine_submodule`, `isFine_quotient`,
  `isFine_prod`, `isFine_pi`, `isFineDiffeologicalVectorSpace_real`,
  `not_isFineDiffeologicalVectorSpace_top_real`.
* Category `DVect`: `DVect`, `DVect.forgetToDflg`, `DVect.forgetToModuleCat`,
  `DVect.instHasLimits`, `DVect.instHasColimits`, `freeDVectFunctor`, `freeDVectAdjunction`,
  `fineDVectFunctor`, `fineDVectAdjunction`, `coarseDVectFunctor`, `coarseDVectAdjunction`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set TauCeti.Diffeology
open scoped ContDiff Topology

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-! ### 1. Lattice closure and pullback permanence of diffeological modules -/

section ModuleLattice
variable {R M N : Type*} [Ring R] [DiffeologicalSpace R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Any `R`-module equipped with the coarse diffeology `⊤` is a diffeological `R`-module. -/
theorem isDiffeologicalModule_top : @IsDiffeologicalModule R M _ _ _ _ ⊤ :=
  @IsDiffeologicalModule.mk R M _ _ _ _ ⊤
    (@IsDiffeologicalAddGroup.mk M ⊤ _
      (@DSmoothAdd.mk M ⊤ _ (@dSmooth_top M (M × M) (@instDiffeologicalSpaceProd M M ⊤ ⊤) _))
      (@DSmoothNeg.mk M ⊤ _ (@dSmooth_top M M ⊤ _)))
    (@DSmoothSMul.mk R M _ ⊤ _ (@dSmooth_top M (R × M) (@instDiffeologicalSpaceProd R M _ ⊤) _))

/-- The infimum `sInf D` of diffeological `R`-module diffeologies is a diffeological `R`-module. -/
theorem isDiffeologicalModule_sInf {D : Set (DiffeologicalSpace M)}
    (hD : ∀ d ∈ D, @IsDiffeologicalModule R M _ _ _ _ d) :
    @IsDiffeologicalModule R M _ _ _ _ (sInf D) := by
  let : DiffeologicalSpace M := sInf D
  exact
    { dSmooth_add := fun n p hp ↦ by
        obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
        rw [DiffeologicalSpace.isPlot_sInf_iff] at hp₁ hp₂ ⊢
        intro d hd; have := hD d hd
        exact @dSmooth_add M d _ _ n p ((@isPlot_prod_iff M M d d n p).mpr ⟨hp₁ d hd, hp₂ d hd⟩)
      dSmooth_neg := fun n p hp ↦ by
        rw [DiffeologicalSpace.isPlot_sInf_iff] at hp ⊢
        intro d hd; have := hD d hd; exact @dSmooth_neg M d _ _ n p (hp d hd)
      dSmooth_smul := fun n p hp ↦ by
        obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
        rw [DiffeologicalSpace.isPlot_sInf_iff] at hp₂ ⊢
        intro d hd; have := hD d hd
        exact @dSmooth_smul R M _ d _ _ n p
          ((@isPlot_prod_iff R M _ d n p).mpr ⟨hp₁, hp₂ d hd⟩) }

/-- An indexed infimum `⨅ i, d i` of diffeological `R`-module diffeologies is one as well. -/
theorem isDiffeologicalModule_iInf {ι : Type*} {d : ι → DiffeologicalSpace M}
    (hd : ∀ i, @IsDiffeologicalModule R M _ _ _ _ (d i)) :
    @IsDiffeologicalModule R M _ _ _ _ (⨅ i, d i) := by
  rw [iInf]; exact isDiffeologicalModule_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hd i

/-- Pulling back a diffeological `R`-module diffeology along `f : M →ₗ[R] N` preserves it. -/
theorem isDiffeologicalModule_induced_linearMap [DiffeologicalSpace N]
    [IsDiffeologicalModule R N] (f : M →ₗ[R] N) :
    @IsDiffeologicalModule R M _ _ _ _ (inducedDiffeology f) := by
  let : DiffeologicalSpace M := inducedDiffeology f
  have hf : DSmooth f := dSmooth_inducedDiffeology_dom f
  exact
    { dSmooth_add := by
        rw [dSmooth_inducedDiffeology_rng]
        have hcomp : f ∘ (fun p : M × M ↦ p.1 + p.2) = fun p : M × M ↦ f p.1 + f p.2 :=
          funext fun p ↦ f.map_add p.1 p.2
        exact hcomp ▸ (hf.comp dSmooth_fst).add_comp (hf.comp dSmooth_snd)
      dSmooth_neg := by
        rw [dSmooth_inducedDiffeology_rng]
        have hcomp : f ∘ (Neg.neg : M → M) = fun x ↦ -f x := funext fun x ↦ f.map_neg x
        exact hcomp ▸ hf.neg_comp
      dSmooth_smul := by
        rw [dSmooth_inducedDiffeology_rng]
        have hcomp : f ∘ (fun p : R × M ↦ p.1 • p.2) = fun p : R × M ↦ p.1 • f p.2 :=
          funext fun p ↦ f.map_smul p.1 p.2
        exact hcomp ▸ dSmooth_fst.smul_comp (hf.comp dSmooth_snd) }

/-- A finite sum of smooth maps into an additive commutative monoid with `DSmoothAdd` is smooth. -/
theorem dSmooth_finset_sum {X A ι : Type*} [DiffeologicalSpace X] [DiffeologicalSpace A]
    [AddCommMonoid A] [DSmoothAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, DSmooth (f i)) : DSmooth fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using dSmooth_const
  | insert a t hat ih =>
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hat] using (hf a (Finset.mem_insert_self a t)).add_comp hft
end ModuleLattice

/-! ### 2. Smooth linear maps `DSmoothLinearMap` and equivalences `DSmoothLinearEquiv` -/

/-- A bundled smooth `ℝ`-linear map between real vector spaces equipped with diffeologies. -/
structure DSmoothLinearMap (V W : Type*) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W] extends V →ₗ[ℝ] W where
  /-- Smoothness of the underlying linear map. -/
  dSmooth_toFun : DSmooth toFun

namespace DSmoothLinearMap
variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]

/-- Forgetting smoothness of a `DSmoothLinearMap` to its underlying `LinearMap` is injective. -/
theorem toLinearMap_injective : Injective (toLinearMap : DSmoothLinearMap V W → (V →ₗ[ℝ] W))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `DSmoothLinearMap V W` coerces to functions `V → W` with injective coercion. -/
instance instFunLike : FunLike (DSmoothLinearMap V W) V W where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (DFunLike.coe_injective h)

/-- `DSmoothLinearMap V W` satisfies `LinearMapClass` over `ℝ`. -/
instance instLinearMapClass : LinearMapClass (DSmoothLinearMap V W) ℝ V W where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[ext] theorem ext {f g : DSmoothLinearMap V W} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_toLinearMap (f : DSmoothLinearMap V W) : ⇑f.toLinearMap = f := rfl

/-- Every bundled smooth linear map is diffeologically smooth. -/
@[fun_prop] protected theorem dSmooth (f : DSmoothLinearMap V W) : DSmooth f := f.dSmooth_toFun

/-- Forget linearity of a `DSmoothLinearMap` to obtain a bundled `DSmoothMap`. -/
def toDSmoothMap (f : DSmoothLinearMap V W) : DSmoothMap V W := ⟨f, f.dSmooth_toFun⟩

theorem toDSmoothMap_def (f : DSmoothLinearMap V W) : ⇑f.toDSmoothMap = f := rfl

@[simp, grind =] theorem toDSmoothMap_apply (f : DSmoothLinearMap V W) (x : V) :
    f.toDSmoothMap x = f x := rfl

/-- The forgetful map `toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W` is injective. -/
theorem toDSmoothMap_injective : Injective (toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

variable (V) in
/-- The identity smooth linear map on `V`. -/
protected def id : DSmoothLinearMap V V := ⟨LinearMap.id, dSmooth_id⟩

theorem id_def : (DSmoothLinearMap.id V).toLinearMap = LinearMap.id := rfl

@[simp, grind =] theorem id_apply (x : V) : DSmoothLinearMap.id V x = x := rfl

/-- Composition of smooth linear maps. -/
def comp {U : Type*} [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U]
    (g : DSmoothLinearMap V W) (f : DSmoothLinearMap U V) : DSmoothLinearMap U W :=
  ⟨g.toLinearMap.comp f.toLinearMap, g.dSmooth.comp f.dSmooth⟩

theorem comp_def {U : Type*} [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U]
    (g : DSmoothLinearMap V W) (f : DSmoothLinearMap U V) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

@[simp, grind =] theorem comp_apply {U : Type*} [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U]
    (g : DSmoothLinearMap V W) (f : DSmoothLinearMap U V) (x : U) : g.comp f x = g (f x) := rfl

@[simp, grind =] theorem id_comp (f : DSmoothLinearMap V W) :
    (DSmoothLinearMap.id W).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : DSmoothLinearMap V W) :
    f.comp (DSmoothLinearMap.id V) = f := ext fun _ ↦ rfl

/-- Composition of smooth linear maps is associative. -/
theorem comp_assoc {U T : Type*} [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U]
    [AddCommGroup T] [Module ℝ T] [DiffeologicalSpace T]
    (h : DSmoothLinearMap W T) (g : DSmoothLinearMap V W) (f : DSmoothLinearMap U V) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- The zero smooth linear map `V → W`. -/
instance instZero : Zero (DSmoothLinearMap V W) := ⟨⟨0, dSmooth_const⟩⟩

@[simp, grind =] theorem zero_apply (x : V) : (0 : DSmoothLinearMap V W) x = 0 := rfl

section Algebra
variable [IsDiffeologicalModule ℝ W]
/-- Pointwise addition on `DSmoothLinearMap V W`. -/
instance instAdd : Add (DSmoothLinearMap V W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, f.dSmooth.add_comp g.dSmooth⟩⟩

/-- Pointwise negation on `DSmoothLinearMap V W`. -/
instance instNeg : Neg (DSmoothLinearMap V W) := ⟨fun f ↦ ⟨-f.toLinearMap, f.dSmooth.neg_comp⟩⟩

/-- Pointwise subtraction on `DSmoothLinearMap V W`. -/
instance instSub : Sub (DSmoothLinearMap V W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, f.dSmooth.sub_comp g.dSmooth⟩⟩

/-- Pointwise natural-number scalar multiplication on `DSmoothLinearMap V W`. -/
instance instSMulNat : SMul ℕ (DSmoothLinearMap V W) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap, f.dSmooth.nsmul n⟩⟩

/-- Pointwise integer scalar multiplication on `DSmoothLinearMap V W`. -/
instance instSMulInt : SMul ℤ (DSmoothLinearMap V W) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap, f.dSmooth.zsmul n⟩⟩

/-- Pointwise real scalar multiplication on `DSmoothLinearMap V W`. -/
instance instSMulReal : SMul ℝ (DSmoothLinearMap V W) :=
  ⟨fun r f ↦ ⟨r • f.toLinearMap, dSmooth_const.smul_comp f.dSmooth⟩⟩

@[simp, grind =] theorem add_apply (f g : DSmoothLinearMap V W) (x : V) :
    (f + g) x = f x + g x := rfl

@[simp, grind =] theorem neg_apply (f : DSmoothLinearMap V W) (x : V) : (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply (f g : DSmoothLinearMap V W) (x : V) :
    (f - g) x = f x - g x := rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : DSmoothLinearMap V W) (x : V) :
    (n • f) x = n • f x := rfl

@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : DSmoothLinearMap V W) (x : V) :
    (n • f) x = n • f x := rfl

@[simp, grind =] theorem smul_apply (r : ℝ) (f : DSmoothLinearMap V W) (x : V) :
    (r • f) x = r • f x := rfl

/-- Pointwise `AddCommGroup` structure on `DSmoothLinearMap V W`. -/
instance instAddCommGroup : AddCommGroup (DSmoothLinearMap V W) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `Module ℝ` structure on `DSmoothLinearMap V W`. -/
instance instModuleReal : Module ℝ (DSmoothLinearMap V W) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)
end Algebra

/-- Subdiffeology on `DSmoothLinearMap V W` induced from `DSmoothMap V W`. -/
instance instDiffeologicalSpace : DiffeologicalSpace (DSmoothLinearMap V W) :=
  inducedDiffeology toDSmoothMap

/-- `p : 𝔼ⁿ → DSmoothLinearMap V W` is a plot iff `(z, x) ↦ p z x : 𝔼ⁿ × V → W` is smooth. -/
@[grind =] theorem isPlot_iff {n : ℕ} {p : 𝔼ⁿ → DSmoothLinearMap V W} :
    IsPlot p ↔ DSmooth (fun zx : 𝔼ⁿ × V ↦ p zx.1 zx.2) :=
  (isPlot_inducedDiffeology_iff toDSmoothMap).trans DSmoothMap.isPlot_iff

/-- The inclusion `toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W` is smooth. -/
@[fun_prop] theorem dSmooth_toDSmoothMap :
    DSmooth (toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W) :=
  dSmooth_inducedDiffeology_dom toDSmoothMap

/-- The inclusion `toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W` is an induction. -/
theorem isInduction_toDSmoothMap :
    IsInduction (toDSmoothMap : DSmoothLinearMap V W → DSmoothMap V W) where
  injective := toDSmoothMap_injective
  isPlot_iff := isPlot_inducedDiffeology_iff toDSmoothMap

/-- `DSmoothLinearMap V W` is a diffeological real vector space whenever `W` is. -/
instance instIsDiffeologicalModule [IsDiffeologicalModule ℝ W] :
    IsDiffeologicalModule ℝ (DSmoothLinearMap V W) where
  dSmooth_add n p hp := by
    obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
    rw [isPlot_iff] at hp₁ hp₂ ⊢; exact hp₁.add_comp hp₂
  dSmooth_neg n p hp := by rw [isPlot_iff] at hp ⊢; exact hp.neg_comp
  dSmooth_smul n p hp := by
    obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
    rw [isPlot_iff] at hp₂ ⊢; exact (hp₁.dSmooth.comp dSmooth_fst).smul_comp hp₂
end DSmoothLinearMap

/-- Joint evaluation `(x, f) ↦ f x : V × DSmoothLinearMap V W → W` is smooth. -/
@[fun_prop] theorem dSmooth_eval_dSmoothLinearMap {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W] :
    DSmooth (fun p : V × DSmoothLinearMap V W ↦ p.2 p.1) :=
  dSmooth_eval_prod.comp
    ((DSmoothLinearMap.dSmooth_toDSmoothMap.comp dSmooth_snd).prodMk dSmooth_fst)

/-- A bundled smooth `ℝ`-linear isomorphism (linear diffeomorphism) between diffeological spaces. -/
structure DSmoothLinearEquiv (V W : Type*) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W] extends V ≃ₗ[ℝ] W where
  /-- Smoothness of the forward linear equivalence. -/
  dSmooth_toFun : DSmooth toFun
  /-- Smoothness of the inverse linear equivalence. -/
  dSmooth_invFun : DSmooth invFun

namespace DSmoothLinearEquiv
section Basic
variable {U V W : Type*}
  [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U]
  [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W]

/-- Forgetting smoothness of a `DSmoothLinearEquiv` to its underlying `LinearEquiv` is injective. -/
theorem toLinearEquiv_injective :
    Injective (toLinearEquiv : DSmoothLinearEquiv V W → (V ≃ₗ[ℝ] W))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `DSmoothLinearEquiv V W` is an `EquivLike` type of bijections `V ≃ W`. -/
instance instEquivLike : EquivLike (DSmoothLinearEquiv V W) V W where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toLinearEquiv_injective (DFunLike.ext' h)

/-- `DSmoothLinearEquiv V W` satisfies `LinearEquivClass` over `ℝ`. -/
instance instLinearEquivClass : LinearEquivClass (DSmoothLinearEquiv V W) ℝ V W where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

@[ext] theorem ext {e₁ e₂ : DSmoothLinearEquiv V W} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (V) in
/-- Identity smooth linear equivalence on `V`. -/
protected def refl : DSmoothLinearEquiv V V := ⟨LinearEquiv.refl ℝ V, dSmooth_id, dSmooth_id⟩

/-- Inverse of a smooth linear equivalence. -/
@[symm] protected def symm (e : DSmoothLinearEquiv V W) : DSmoothLinearEquiv W V :=
  ⟨e.toLinearEquiv.symm, e.dSmooth_invFun, e.dSmooth_toFun⟩

/-- Composition of smooth linear equivalences (`e₁` followed by `e₂`). -/
@[trans] protected def trans (e₁ : DSmoothLinearEquiv U V) (e₂ : DSmoothLinearEquiv V W) :
    DSmoothLinearEquiv U W :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv,
    e₂.dSmooth_toFun.comp e₁.dSmooth_toFun, e₁.dSmooth_invFun.comp e₂.dSmooth_invFun⟩

/-- Underlying smooth linear map of a `DSmoothLinearEquiv`. -/
def toDSmoothLinearMap (e : DSmoothLinearEquiv V W) : DSmoothLinearMap V W :=
  ⟨e.toLinearEquiv.toLinearMap, e.dSmooth_toFun⟩

/-- Underlying diffeomorphism of a `DSmoothLinearEquiv`. -/
def toDDiffeomorph (e : DSmoothLinearEquiv V W) : V ≃ᵈ W :=
  ⟨e.toLinearEquiv.toEquiv, e.dSmooth_toFun, e.dSmooth_invFun⟩

theorem symm_def (e : DSmoothLinearEquiv V W) : e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

theorem trans_def (e₁ : DSmoothLinearEquiv U V) (e₂ : DSmoothLinearEquiv V W) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

theorem toDSmoothLinearMap_def (e : DSmoothLinearEquiv V W) : ⇑e.toDSmoothLinearMap = e := rfl

theorem toDDiffeomorph_def (e : DSmoothLinearEquiv V W) : ⇑e.toDDiffeomorph = e := rfl

@[simp, grind =] theorem refl_apply (x : V) : DSmoothLinearEquiv.refl V x = x := rfl

@[simp, grind =] theorem toDSmoothLinearMap_apply (e : DSmoothLinearEquiv V W) (x : V) :
    e.toDSmoothLinearMap x = e x := rfl

@[simp, grind =] theorem toDDiffeomorph_apply (e : DSmoothLinearEquiv V W) (x : V) :
    e.toDDiffeomorph x = e x := rfl

@[simp, grind =] theorem symm_apply_apply (e : DSmoothLinearEquiv V W) (x : V) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : DSmoothLinearEquiv V W) (y : W) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

@[simp, grind =] theorem trans_apply (e₁ : DSmoothLinearEquiv U V)
    (e₂ : DSmoothLinearEquiv V W) (x : U) : e₁.trans e₂ x = e₂ (e₁ x) := rfl
end Basic
end DSmoothLinearEquiv

/-! ### 3. Fine diffeology, characterization, finite-dimensionality, and permanence -/

section FineDiffeology

/-- The fine diffeology on `V`: the finest diffeological `ℝ`-vector space diffeology. -/
@[instance_reducible]
def fineDiffeology (V : Type*) [AddCommGroup V] [Module ℝ V] : DiffeologicalSpace V :=
  sInf {d : DiffeologicalSpace V | @IsDiffeologicalModule ℝ V _ _ _ _ d}

/-- `fineDiffeology V` makes `V` a diffeological real vector space. -/
instance instIsDiffeologicalModuleFine (V : Type*) [AddCommGroup V] [Module ℝ V] :
    @IsDiffeologicalModule ℝ V _ _ _ _ (fineDiffeology V) :=
  isDiffeologicalModule_sInf fun _ hd ↦ hd

/-- Predicate class asserting that a real vector space carries the fine diffeology. -/
class IsFineDiffeologicalVectorSpace (V : Type*) [AddCommGroup V] [Module ℝ V]
    [DiffeologicalSpace V] : Prop where
  /-- The ambient diffeology on `V` coincides with `fineDiffeology V`. -/
  eq_fine : ‹DiffeologicalSpace V› = fineDiffeology V

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `fineDiffeology V` is finer than or equal to every diffeological vector space diffeology. -/
theorem fineDiffeology_le [d : DiffeologicalSpace V] (h : IsDiffeologicalModule ℝ V) :
    fineDiffeology V ≤ d := sInf_le h

/-- Every `ℝ`-linear map from `(V, fineDiffeology V)` to a diffeological vector space is smooth. -/
theorem dSmooth_linearMap_of_fine [DiffeologicalSpace W] [IsDiffeologicalModule ℝ W]
    (f : V →ₗ[ℝ] W) : @DSmooth V W (fineDiffeology V) _ f :=
  (@le_inducedDiffeology_iff W V _ f (fineDiffeology V)).mp
    (fineDiffeology_le (d := inducedDiffeology f) (isDiffeologicalModule_induced_linearMap f))

@[simp, grind =] theorem isFineDiffeologicalVectorSpace_iff [d : DiffeologicalSpace V] :
    IsFineDiffeologicalVectorSpace V ↔ d = fineDiffeology V := ⟨fun h ↦ h.eq_fine, fun h ↦ ⟨h⟩⟩

/-- Every fine diffeological vector space is a diffeological real vector space. -/
theorem IsFineDiffeologicalVectorSpace.isDiffeologicalModule [DiffeologicalSpace V]
    [IsFineDiffeologicalVectorSpace V] : IsDiffeologicalModule ℝ V := by
  rw [IsFineDiffeologicalVectorSpace.eq_fine (V := V)]; exact instIsDiffeologicalModuleFine V

/-- Every `ℝ`-linear map out of a fine diffeological vector space into a diffeological vector
space is smooth. -/
theorem IsFineDiffeologicalVectorSpace.dSmooth_linearMap [DiffeologicalSpace V]
    [IsFineDiffeologicalVectorSpace V] [DiffeologicalSpace W] [IsDiffeologicalModule ℝ W]
    (f : V →ₗ[ℝ] W) : DSmooth f := by
  rw [IsFineDiffeologicalVectorSpace.eq_fine (V := V)]; exact dSmooth_linearMap_of_fine f

private lemma isFineDiffeologicalVectorSpace_of_equiv [DiffeologicalSpace V] [DiffeologicalSpace W]
    (e : DSmoothLinearEquiv V W) (hV : IsFineDiffeologicalVectorSpace V) :
    IsFineDiffeologicalVectorSpace W := by
  have : IsDiffeologicalModule ℝ V := hV.isDiffeologicalModule
  have hW_mod : IsDiffeologicalModule ℝ W := by
    have hind : ‹DiffeologicalSpace W› = inducedDiffeology e.symm :=
      (isInduction_iff_eq_inducedDiffeology.mp e.toDDiffeomorph.symm.isInduction).2
    exact hind ▸ isDiffeologicalModule_induced_linearMap e.symm.toLinearEquiv.toLinearMap
  refine ⟨le_antisymm (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_) (fineDiffeology_le hW_mod)⟩
  have he : @DSmooth V W _ (fineDiffeology W) e.toLinearEquiv.toLinearMap :=
    @IsFineDiffeologicalVectorSpace.dSmooth_linearMap V W _ _ _ _ _ hV
      (fineDiffeology W) (instIsDiffeologicalModuleFine W) e.toLinearEquiv.toLinearMap
  have hcomp : e ∘ (e.symm ∘ p) = p := funext fun z ↦ e.apply_symm_apply (p z)
  exact hcomp ▸ he n (e.symm ∘ p) (e.dSmooth_invFun n p hp)

/-- Fineness transfers across smooth linear equivalences. -/
theorem isFineDiffeologicalVectorSpace_congr [DiffeologicalSpace V] [DiffeologicalSpace W]
    (e : DSmoothLinearEquiv V W) :
    IsFineDiffeologicalVectorSpace V ↔ IsFineDiffeologicalVectorSpace W :=
  ⟨isFineDiffeologicalVectorSpace_of_equiv e, isFineDiffeologicalVectorSpace_of_equiv e.symm⟩

variable (V) in
@[instance_reducible]
private def localFinSumDiffeology : DiffeologicalSpace V :=
  DiffeologicalSpace.ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p ↦
      ∀ z ∈ u, ∃ U : Set _, IsOpen U ∧ z ∈ U ∧ U ⊆ u ∧
        ∃ (k : ℕ) (v : Fin k → V) (c : Fin k → _ → ℝ),
          (∀ i, ContDiffOn ℝ ∞ (c i) U) ∧ ∀ w ∈ U, p w = ∑ i, c i w • v i
    isPlotOn_congr := fun _ _ _ h ↦ by
      refine ⟨fun hp z hz ↦ ?_, fun hp z hz ↦ ?_⟩
      · obtain ⟨U, hU, hzU, hUu, k, v, c, hc, hpU⟩ := hp z hz
        exact ⟨U, hU, hzU, hUu, k, v, c, hc, fun w hw ↦ (h (hUu hw)).symm.trans (hpU w hw)⟩
      · obtain ⟨U, hU, hzU, hUu, k, v, c, hc, hpU⟩ := hp z hz
        exact ⟨U, hU, hzU, hUu, k, v, c, hc, fun w hw ↦ (h (hUu hw)).trans (hpU w hw)⟩
    isPlot_const := fun x z _ ↦
      ⟨univ, isOpen_univ, mem_univ z, Subset.rfl, 1, fun _ ↦ x, fun _ _ ↦ 1,
        fun _ ↦ contDiffOn_const, fun _ _ ↦ by simp⟩
    isPlotOn_reparam := fun {_ _ _ v _ hv _ f} hfu hp hf z hz ↦ by
      obtain ⟨U, hU, hfzU, _, k, vec, c, hc, hpU⟩ := hp (f z) (hfu hz)
      refine ⟨v ∩ f ⁻¹' U, hf.continuousOn.isOpen_inter_preimage hv hU, ⟨hz, hfzU⟩,
        inter_subset_left, k, vec, fun i ↦ c i ∘ f,
        fun i ↦ (hc i).comp (hf.mono inter_subset_left) (fun _ hw ↦ hw.2),
        fun w hw ↦ hpU (f w) hw.2⟩
    locality := fun {_ u hu _} hp z hz ↦ by
      obtain ⟨v, _, hzv, hpv⟩ := hp z hz
      obtain ⟨U, hU, hzU, _, k, vec, c, hc, hpU⟩ := hpv z hzv
      exact ⟨U ∩ u, hU.inter hu, ⟨hzU, hz⟩, inter_subset_right, k, vec, c,
        fun i ↦ (hc i).mono inter_subset_left, fun w hw ↦ hpU w hw.1⟩ }

variable (V) in
private lemma isDiffeologicalModule_localFinSumDiffeology :
    @IsDiffeologicalModule ℝ V _ _ _ _ (localFinSumDiffeology V) := by
  let : DiffeologicalSpace V := localFinSumDiffeology V
  exact
    { dSmooth_add := fun n p hp z _ ↦ by
        obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
        obtain ⟨U₁, hU₁, hz₁, _, k₁, v₁, c₁, hc₁, h₁⟩ := hp₁ z (mem_univ z)
        obtain ⟨U₂, hU₂, hz₂, _, k₂, v₂, c₂, hc₂, h₂⟩ := hp₂ z (mem_univ z)
        refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hz₁, hz₂⟩, subset_univ _, k₁ + k₂,
          Fin.append v₁ v₂, Fin.append c₁ c₂, fun i ↦ ?_, fun w hw ↦ ?_⟩
        · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · simpa only [Fin.append_left] using (hc₁ a).mono inter_subset_left
          · simpa only [Fin.append_right] using (hc₂ b).mono inter_subset_right
        · simp only [Function.comp_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
          exact congrArg₂ (· + ·) (h₁ w hw.1) (h₂ w hw.2)
      dSmooth_neg := fun n p hp z _ ↦ by
        obtain ⟨U, hU, hzU, _, k, v, c, hc, hU'⟩ := hp z (mem_univ z)
        refine ⟨U, hU, hzU, subset_univ _, k, v, fun i w ↦ -c i w, fun i ↦ (hc i).neg,
          fun w hw ↦ ?_⟩
        simp only [Function.comp_apply, hU' w hw, neg_smul, Finset.sum_neg_distrib]
      dSmooth_smul := fun n p hp z _ ↦ by
        obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
        obtain ⟨U, hU, hzU, _, k, v, c, hc, hU'⟩ := hp₂ z (mem_univ z)
        refine ⟨U, hU, hzU, subset_univ _, k, v, fun i w ↦ (p w).1 * c i w,
          fun i ↦ hp₁.contDiff.contDiffOn.mul (hc i), fun w hw ↦ ?_⟩
        have hw' : (p w).2 = ∑ i, c i w • v i := hU' w hw
        simp only [Function.comp_apply, hw', Finset.smul_sum, mul_smul] }

variable (V) in
private lemma fineDiffeology_eq_localFinSumDiffeology :
    fineDiffeology V = localFinSumDiffeology V := by
  refine le_antisymm
    (fineDiffeology_le (d := localFinSumDiffeology V)
      (isDiffeologicalModule_localFinSumDiffeology V))
    (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_)
  let : DiffeologicalSpace V := fineDiffeology V
  have : IsDiffeologicalModule ℝ V := instIsDiffeologicalModuleFine V
  refine DiffeologicalSpace.locality fun z ↦ ?_
  obtain ⟨U, hU, hzU, _, k, v, c, hc, hpU⟩ := hp z (mem_univ z)
  refine ⟨U, hU, hzU, fun {m f} hfu hf ↦ ?_⟩
  have heq : p ∘ f = fun y ↦ ∑ i : Fin k, c i (f y) • v i := funext fun y ↦ hpU (f y) (hfu y)
  exact heq.symm ▸ (dSmooth_finset_sum Finset.univ fun i _ ↦
    ((hc i).comp_contDiff hf hfu).dSmooth.smul_comp dSmooth_const).isPlot

/-- Local finite-dimensional characterization of plots of `fineDiffeology V`: `p : 𝔼ⁿ → V` is a
plot iff around every `z ∈ 𝔼ⁿ`, `p` agrees on an open neighborhood `U` of `z` with a finite
`ℝ`-linear combination of fixed vectors in `V` with smooth (`C^∞`) coefficients `𝔼ⁿ → ℝ`. -/
theorem isPlot_fineDiffeology_iff {n : ℕ} {p : 𝔼ⁿ → V} :
    @IsPlot V (fineDiffeology V) n p ↔
      ∀ z : 𝔼ⁿ, ∃ U : Set 𝔼ⁿ, IsOpen U ∧ z ∈ U ∧
        ∃ (k : ℕ) (v : Fin k → V) (c : Fin k → 𝔼ⁿ → ℝ),
          (∀ i, ContDiff ℝ ∞ (c i)) ∧ ∀ w ∈ U, p w = ∑ i, c i w • v i := by
  rw [fineDiffeology_eq_localFinSumDiffeology V]
  refine ⟨fun hp z ↦ ?_, fun hp z _ ↦ ?_⟩
  · obtain ⟨U, hU, hzU, _, k, v, c, hc, hpU⟩ := hp z (mem_univ z)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    let φ : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    refine ⟨Metric.ball z (ε / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
      k, v, fun i w ↦ φ w * c i w, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · rw [contDiff_iff_contDiffAt]; intro x
      by_cases hx : x ∈ Metric.closedBall z (ε / 2)
      · have hxU : x ∈ U := hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
        exact φ.contDiffAt.mul ((hc i x hxU).contDiffAt (hU.mem_nhds hxU))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hlt : φ.rOut ≤ dist y z :=
          le_of_lt (lt_of_not_ge (by simpa only [mem_compl_iff, Metric.mem_closedBall] using hy))
        simp only [φ.zero_of_le_dist hlt, zero_mul]
    · have hwU : w ∈ U := hball (lt_trans (Metric.mem_ball.mp hw) (by linarith))
      simp only [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_mul, hpU w hwU]
  · obtain ⟨U, hU, hzU, k, v, c, hc, hpU⟩ := hp z
    exact ⟨U, hU, hzU, subset_univ U, k, v, c, fun i ↦ (hc i).contDiffOn, hpU⟩

/-- In finite dimensions, `NormedSpace.toDiffeology E` coincides with `fineDiffeology E`. -/
theorem fineDiffeology_eq_standard_of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedSpace.toDiffeology E = fineDiffeology E := by
  let : DiffeologicalSpace E := NormedSpace.toDiffeology E
  refine le_antisymm (DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_)
    (fineDiffeology_le instIsDiffeologicalModuleRealOfIsContDiffCompatible)
  refine isPlot_fineDiffeology_iff.mpr fun z ↦ ?_
  let b := Module.finBasis ℝ E
  exact ⟨univ, isOpen_univ, mem_univ z, Module.finrank ℝ E, b, fun i w ↦ b.coord i (p w),
    fun i ↦ (b.coord i).toContinuousLinearMap.contDiff.comp hp.contDiff,
    fun w _ ↦ (b.sum_repr (p w)).symm⟩

/-- Every finite-dimensional real normed space with `ContDiff`-compatible diffeology is fine. -/
instance instIsFineDiffeologicalVectorSpaceOfFiniteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DiffeologicalSpace E] [IsContDiffCompatible E] : IsFineDiffeologicalVectorSpace E where
  eq_fine := (NormedSpace.isContDiffCompatible_iff_eq_toDiffeology.mp inferInstance).trans
    (fineDiffeology_eq_standard_of_finiteDimensional E)

private lemma dSmooth_linearMap_to_fine [DiffeologicalSpace V] [IsFineDiffeologicalVectorSpace V]
    (f : V →ₗ[ℝ] W) : @DSmooth V W _ (fineDiffeology W) f :=
  @IsFineDiffeologicalVectorSpace.dSmooth_linearMap V W _ _ _ _ _ _
    (fineDiffeology W) (instIsDiffeologicalModuleFine W) f

/-- Every submodule of a fine diffeological vector space is fine under the subspace diffeology. -/
theorem isFine_submodule [DiffeologicalSpace V] [IsFineDiffeologicalVectorSpace V]
    (S : Submodule ℝ V) : IsFineDiffeologicalVectorSpace S := by
  have : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  refine ⟨le_antisymm ?_ (fineDiffeology_le (instIsDiffeologicalModuleSubmodule S))⟩
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  let π : V →ₗ[ℝ] S := S.projectionOnto S' hcompl
  refine DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_
  have hcomp : π ∘ (Subtype.val ∘ p) = p :=
    funext fun z ↦ Submodule.projectionOnto_apply_left hcompl (p z)
  exact hcomp ▸ dSmooth_linearMap_to_fine π n (Subtype.val ∘ p) (isPlot_subtype_iff.mp hp)

/-- Every quotient `V ⧸ S` of a fine diffeological vector space is fine. -/
theorem isFine_quotient [DiffeologicalSpace V] [IsFineDiffeologicalVectorSpace V]
    (S : Submodule ℝ V) : IsFineDiffeologicalVectorSpace (V ⧸ S) := by
  have : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  have hcoind : instDiffeologicalSpaceSubmoduleQuotient S = coinducedDiffeology S.mkQ :=
    (isSubduction_iff_eq_coinducedDiffeology.mp (isSubduction_submodule_mkQ S)).2
  exact ⟨le_antisymm (hcoind ▸ (coinducedDiffeology_le_iff S.mkQ).mpr
    (dSmooth_linearMap_to_fine S.mkQ)) (fineDiffeology_le (instIsDiffeologicalModuleQuotient S))⟩

/-- The binary product `V × W` of fine diffeological vector spaces is fine. -/
theorem isFine_prod [DiffeologicalSpace V] [IsFineDiffeologicalVectorSpace V]
    [DiffeologicalSpace W] [IsFineDiffeologicalVectorSpace W] :
    IsFineDiffeologicalVectorSpace (V × W) := by
  have : IsDiffeologicalModule ℝ V := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  have : IsDiffeologicalModule ℝ W := IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  refine ⟨le_antisymm ?_ (fineDiffeology_le instIsDiffeologicalModuleProd)⟩
  refine DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_
  obtain ⟨hp₁, hp₂⟩ := isPlot_prod_iff.mp hp
  let : DiffeologicalSpace (V × W) := fineDiffeology (V × W)
  have : IsDiffeologicalModule ℝ (V × W) := instIsDiffeologicalModuleFine (V × W)
  have heq : (fun z ↦ LinearMap.inl ℝ V W (p z).1 + LinearMap.inr ℝ V W (p z).2) = p :=
    funext fun z ↦ by simp
  exact heq ▸ ((dSmooth_linearMap_to_fine (LinearMap.inl ℝ V W) n _ hp₁).dSmooth.add_comp
    (dSmooth_linearMap_to_fine (LinearMap.inr ℝ V W) n _ hp₂).dSmooth).isPlot

/-- Any finite indexed product `∀ i : ι, V i` of fine diffeological vector spaces is fine. -/
theorem isFine_pi {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, DiffeologicalSpace (V i)]
    [∀ i, IsFineDiffeologicalVectorSpace (V i)] : IsFineDiffeologicalVectorSpace (∀ i, V i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, IsDiffeologicalModule ℝ (V i) :=
    fun _ ↦ IsFineDiffeologicalVectorSpace.isDiffeologicalModule
  refine ⟨le_antisymm ?_ (fineDiffeology_le instIsDiffeologicalModulePi)⟩
  refine DiffeologicalSpace.le_iff'.mpr fun n p hp ↦ ?_
  have hpi := isPlot_pi_iff.mp hp
  let : DiffeologicalSpace (∀ i, V i) := fineDiffeology (∀ i, V i)
  have : IsDiffeologicalModule ℝ (∀ i, V i) := instIsDiffeologicalModuleFine (∀ i, V i)
  have heq : (fun z : 𝔼ⁿ ↦ ∑ i : ι, LinearMap.single ℝ V i (p z i)) = p :=
    funext fun z ↦ funext fun j ↦ by simp
  exact heq ▸ (dSmooth_finset_sum Finset.univ fun i _ ↦
    (dSmooth_linearMap_to_fine (LinearMap.single ℝ V i) n _ (hpi i)).dSmooth).isPlot

/-- Positive witness: `ℝ` with its standard smooth diffeology is fine. -/
theorem isFineDiffeologicalVectorSpace_real : IsFineDiffeologicalVectorSpace ℝ := inferInstance

/-- Negative witness: `ℝ` equipped with the coarse diffeology `⊤` is not fine. -/
theorem not_isFineDiffeologicalVectorSpace_top_real :
    ¬ @IsFineDiffeologicalVectorSpace ℝ _ _ ⊤ := fun h ↦
  not_isCoarseDiffeology_real
    ⟨(h.eq_fine.trans (fineDiffeology_eq_standard_of_finiteDimensional ℝ).symm).symm⟩
end FineDiffeology

/-! ### 4. The category `DVect` of real diffeological vector spaces -/

universe u v w

/-- The category `DVect` of real diffeological vector spaces and smooth linear maps. -/
structure DVect : Type (u + 1) where
  /-- Construct an object of `DVect` from a real vector space with a compatible diffeology. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The real vector space structure on `carrier`. -/
  [module : Module ℝ carrier]
  /-- The diffeology on `carrier`. -/
  [diffeologicalSpace : DiffeologicalSpace carrier]
  /-- Compatibility of the vector space operations with the diffeology. -/
  [isDiffeologicalModule : IsDiffeologicalModule ℝ carrier]

attribute [instance] DVect.addCommGroup DVect.module DVect.diffeologicalSpace
  DVect.isDiffeologicalModule

namespace DVect

/-- Objects of `DVect` coerce to their underlying carrier type. -/
instance instCoeSort : CoeSort DVect.{u} (Type u) := ⟨DVect.carrier⟩
attribute [coe] DVect.carrier
@[simp] theorem coe_of (V : Type u) [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V]
    [IsDiffeologicalModule ℝ V] : (of V : Type u) = V := rfl

@[simp] theorem of_carrier (V : DVect.{u}) : of V = V := rfl

/-- The type of morphisms in `DVect`, wrapping bundled smooth linear maps. -/
@[ext] structure Hom (V W : DVect.{u}) where
  /-- Internal constructor wrapping a `DSmoothLinearMap`. -/
  _mkInternal ::
  /-- The underlying bundled smooth linear map. -/
  hom' : DSmoothLinearMap V W

/-- Category structure on `DVect` with morphisms given by smooth linear maps. -/
instance instCategory : Category DVect.{u} where
  Hom V W := Hom V W
  id V := ⟨DSmoothLinearMap.id V⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `DVect` over `DSmoothLinearMap`. -/
instance instConcreteCategory : ConcreteCategory.{u} DVect (fun V W ↦ DSmoothLinearMap V W) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Convert a morphism in `DVect` back into a `DSmoothLinearMap`. -/
abbrev Hom.hom {V W : DVect.{u}} (f : Hom V W) := ConcreteCategory.hom (C := DVect) f

@[simp] theorem hom_id {V : DVect.{u}} : (𝟙 V : V ⟶ V).hom = DSmoothLinearMap.id V := rfl

@[simp] theorem hom_comp {U V W : DVect.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {V W : DVect.{u}} {f g : V ⟶ W} (hf : f.hom = g.hom) : f = g := Hom.ext hf

@[ext] theorem ext {V W : DVect.{u}} {f g : V ⟶ W} (w : ∀ x : V, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

section OfHom
variable {U V W : Type u}
  [AddCommGroup U] [Module ℝ U] [DiffeologicalSpace U] [IsDiffeologicalModule ℝ U]
  [AddCommGroup V] [Module ℝ V] [DiffeologicalSpace V] [IsDiffeologicalModule ℝ V]
  [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W] [IsDiffeologicalModule ℝ W]
/-- Typecheck a `DSmoothLinearMap` as a morphism in `DVect`. -/
abbrev ofHom (f : DSmoothLinearMap V W) : of V ⟶ of W := ConcreteCategory.ofHom (C := DVect) f

@[simp] theorem ofHom_id : ofHom (DSmoothLinearMap.id V) = 𝟙 (of V) := rfl

@[simp] theorem ofHom_comp (f : DSmoothLinearMap U V) (g : DSmoothLinearMap V W) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

theorem ofHom_apply (f : DSmoothLinearMap V W) (x : V) : (ofHom f) x = f x := rfl
end OfHom

/-- Construct a morphism in `DVect` from a linear map and a proof that it is smooth. -/
abbrev mkHom {V W : DVect.{u}} (f : V →ₗ[ℝ] W) (hf : DSmooth f) : V ⟶ W := ofHom ⟨f, hf⟩

/-- Convert a `DSmoothLinearEquiv` into a categorical isomorphism in `DVect`. -/
def isoOfDSmoothLinearEquiv {V W : DVect.{u}} (e : DSmoothLinearEquiv V W) : V ≅ W where
  hom := ofHom e.toDSmoothLinearMap
  inv := ofHom e.symm.toDSmoothLinearMap
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

/-- Convert a categorical isomorphism in `DVect` into a `DSmoothLinearEquiv`. -/
def dSmoothLinearEquivOfIso {V W : DVect.{u}} (e : V ≅ W) : DSmoothLinearEquiv V W where
  toLinearEquiv := LinearEquiv.ofLinearMap e.hom.hom.toLinearMap e.inv.hom.toLinearMap
    (LinearMap.ext fun y ↦ ConcreteCategory.congr_hom e.inv_hom_id y)
    (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom e.hom_inv_id x)
  dSmooth_toFun := e.hom.hom.dSmooth
  dSmooth_invFun := e.inv.hom.dSmooth

@[simp] theorem isoOfDSmoothLinearEquiv_hom_apply {V W : DVect.{u}} (e : DSmoothLinearEquiv V W)
    (x : V) : (isoOfDSmoothLinearEquiv e).hom x = e x := rfl

@[simp] theorem isoOfDSmoothLinearEquiv_inv_apply {V W : DVect.{u}} (e : DSmoothLinearEquiv V W)
    (y : W) : (isoOfDSmoothLinearEquiv e).inv y = e.symm y := rfl

@[simp] theorem dSmoothLinearEquivOfIso_apply {V W : DVect.{u}} (e : V ≅ W) (x : V) :
    dSmoothLinearEquivOfIso e x = e.hom x := rfl

@[simp] theorem dSmoothLinearEquivOfIso_symm_apply {V W : DVect.{u}} (e : V ≅ W) (y : W) :
    (dSmoothLinearEquivOfIso e).symm y = e.inv y := rfl

/-- The forgetful functor `DVect.{u} ⥤ Dflg.{u}` remembering only the diffeological space. -/
def forgetToDflg : DVect.{u} ⥤ Dflg.{u} where
  obj V := Dflg.of V
  map f := Dflg.ofHom f.hom.toDSmoothMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor `DVect.{u} ⥤ ModuleCat.{u} ℝ` remembering only the `ℝ`-vector space. -/
def forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ where
  obj V := ModuleCat.of ℝ V
  map f := ModuleCat.ofHom f.hom.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem forgetToDflg_obj (V : DVect.{u}) : forgetToDflg.obj V = Dflg.of V := rfl

@[simp] theorem forgetToDflg_map {V W : DVect.{u}} (f : V ⟶ W) :
    forgetToDflg.map f = Dflg.ofHom f.hom.toDSmoothMap := rfl

@[simp] theorem forgetToModuleCat_obj (V : DVect.{u}) :
    forgetToModuleCat.obj V = ModuleCat.of ℝ V := rfl

@[simp] theorem forgetToModuleCat_map {V W : DVect.{u}} (f : V ⟶ W) :
    forgetToModuleCat.map f = ModuleCat.ofHom f.hom.toLinearMap := rfl

section Limits
variable {J : Type v} [Category.{w} J] {F : J ⥤ DVect.{u}}

/-- The diffeology on `c.pt` for a cone `c` of `F ⋙ forgetToModuleCat`, induced by `c.π`. -/
@[instance_reducible]
def coneDiffeology (c : Cone (F ⋙ forgetToModuleCat)) : DiffeologicalSpace c.pt :=
  ⨅ j, @inducedDiffeology (F.obj j) c.pt (F.obj j).diffeologicalSpace (c.π.app j)

/-- `coneDiffeology c` makes `c.pt` a diffeological real vector space. -/
theorem isDiffeologicalModule_coneDiffeology (c : Cone (F ⋙ forgetToModuleCat)) :
    @IsDiffeologicalModule ℝ c.pt _ _ _ _ (coneDiffeology c) :=
  isDiffeologicalModule_iInf fun j ↦
    @isDiffeologicalModule_induced_linearMap ℝ c.pt (F.obj j) _ _ _ _ _ _
      (F.obj j).diffeologicalSpace (F.obj j).isDiffeologicalModule (c.π.app j).hom

/-- Lift a cone `c` for `F ⋙ forgetToModuleCat` to a cone for `F` with `coneDiffeology c`. -/
def coneOfConeModuleCat (c : Cone (F ⋙ forgetToModuleCat)) : Cone F where
  pt := @of c.pt c.pt.isAddCommGroup c.pt.isModule (coneDiffeology c)
    (isDiffeologicalModule_coneDiffeology c)
  π :=
    { app j := mkHom (c.π.app j).hom
        ((@le_inducedDiffeology_iff (F.obj j) c.pt (F.obj j).diffeologicalSpace (c.π.app j)
          (coneDiffeology c)).mp (iInf_le _ j))
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.π.naturality φ) x }

/-- A limit cone for `F ⋙ forgetToModuleCat` lifts to a limit cone for `F` in `DVect`. -/
def isLimitConeOfModuleCat (c : Cone (F ⋙ forgetToModuleCat)) (hc : IsLimit c) :
    IsLimit (coneOfConeModuleCat c) where
  lift s := mkHom (hc.lift (forgetToModuleCat.mapCone s)).hom fun n p hp ↦
    (DiffeologicalSpace.isPlot_iInf_iff).mpr fun j ↦
      (@isPlot_inducedDiffeology_iff (F.obj j) c.pt (F.obj j).diffeologicalSpace (c.π.app j)).mpr
        (by
          have heq : (c.π.app j : c.pt → F.obj j) ∘
              ((hc.lift (forgetToModuleCat.mapCone s)).hom.toFun ∘ p) =
              (s.π.app j : s.pt → F.obj j) ∘ p :=
            funext fun z ↦ ConcreteCategory.congr_hom (hc.fac (forgetToModuleCat.mapCone s) j) (p z)
          exact heq.symm ▸ (s.π.app j).hom.dSmooth n p hp)
  fac s j := ext fun x ↦ ConcreteCategory.congr_hom (hc.fac (forgetToModuleCat.mapCone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq (forgetToModuleCat.mapCone s) (forgetToModuleCat.map m) fun j ↦
      congrArg forgetToModuleCat.map (hm j)) x

/-- `DVect.{u}` has all limits of any `u`-small shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J DVect.{u} where
  has_limit F :=
    have : HasLimitsOfShape J (ModuleCat.{u} ℝ) := ModuleCat.hasLimitsOfShape (J := J) (R := ℝ)
    ⟨⟨_, isLimitConeOfModuleCat _ (limit.isLimit (F ⋙ forgetToModuleCat))⟩⟩

/-- `DVect.{u}` has all limits of size `(w, v)` whenever `UnivLE.{v, u}`. -/
instance instHasLimitsOfSize [UnivLE.{v, u}] : HasLimitsOfSize.{w, v} DVect.{u} where

/-- The category `DVect.{u}` of real diffeological vector spaces is complete. -/
instance instHasLimits : HasLimits DVect.{u} := instHasLimitsOfSize.{u, u, u}

/-- `forgetToModuleCat` preserves all small limits. -/
instance instPreservesLimitsOfSize [UnivLE.{v, u}] :
    PreservesLimitsOfSize.{w, v} (forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ) where
  preservesLimitsOfShape {J} _ :=
    { preservesLimit := fun {F} ↦
        have : HasLimitsOfShape J (ModuleCat.{u} ℝ) := ModuleCat.hasLimitsOfShape (J := J) (R := ℝ)
        preservesLimit_of_preserves_limit_cone
          (isLimitConeOfModuleCat _ (limit.isLimit (F ⋙ forgetToModuleCat)))
          ((limit.isLimit (F ⋙ forgetToModuleCat)).ofIsoLimit
            (Cone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- `forgetToModuleCat` preserves all limits. -/
instance instPreservesLimits :
    PreservesLimits (forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ) :=
  instPreservesLimitsOfSize.{u, u, u}
end Limits

section Colimits
variable {J : Type v} [Category.{w} J] {F : J ⥤ DVect.{u}}

/-- The finest vector-space diffeology on `c.pt` making every `c.ι.app j` smooth. -/
@[instance_reducible]
def coconeDiffeology (c : Cocone (F ⋙ forgetToModuleCat)) : DiffeologicalSpace c.pt :=
  sInf {d : DiffeologicalSpace c.pt |
    @IsDiffeologicalModule ℝ c.pt _ _ _ _ d ∧
      ∀ j, @DSmooth (F.obj j) c.pt (F.obj j).diffeologicalSpace d (c.ι.app j)}

/-- `coconeDiffeology c` makes `c.pt` a diffeological real vector space. -/
theorem isDiffeologicalModule_coconeDiffeology (c : Cocone (F ⋙ forgetToModuleCat)) :
    @IsDiffeologicalModule ℝ c.pt _ _ _ _ (coconeDiffeology c) :=
  isDiffeologicalModule_sInf fun _ hd ↦ hd.1

/-- Lift a cocone `c` for `F ⋙ forgetToModuleCat` to a cocone for `F` with `coconeDiffeology c`. -/
def coconeOfCoconeModuleCat (c : Cocone (F ⋙ forgetToModuleCat)) : Cocone F where
  pt := @of c.pt c.pt.isAddCommGroup c.pt.isModule (coconeDiffeology c)
    (isDiffeologicalModule_coconeDiffeology c)
  ι :=
    { app j := mkHom (c.ι.app j).hom fun n p hp ↦
        (DiffeologicalSpace.isPlot_sInf_iff).mpr fun _ hd ↦ hd.2 j n p hp
      naturality _ _ φ := ext fun x ↦ ConcreteCategory.congr_hom (c.ι.naturality φ) x }

/-- A colimit cocone for `F ⋙ forgetToModuleCat` lifts to a colimit cocone for `F` in `DVect`. -/
def isColimitCoconeOfModuleCat (c : Cocone (F ⋙ forgetToModuleCat)) (hc : IsColimit c) :
    IsColimit (coconeOfCoconeModuleCat c) where
  desc s := mkHom (hc.desc (forgetToModuleCat.mapCocone s)).hom <| by
    let f : c.pt →ₗ[ℝ] s.pt := (hc.desc (forgetToModuleCat.mapCocone s)).hom
    have hle : coconeDiffeology c ≤ @inducedDiffeology s.pt c.pt s.pt.diffeologicalSpace f := by
      refine sInf_le ⟨isDiffeologicalModule_induced_linearMap f, fun j ↦ ?_⟩
      have hfac : (f : c.pt → s.pt) ∘ (c.ι.app j : F.obj j → c.pt) = s.ι.app j :=
        funext fun x ↦ ConcreteCategory.congr_hom (hc.fac (forgetToModuleCat.mapCocone s) j) x
      exact (@dSmooth_inducedDiffeology_rng s.pt c.pt (F.obj j)
        s.pt.diffeologicalSpace (F.obj j).diffeologicalSpace f (c.ι.app j)).mpr
        (hfac.symm ▸ (s.ι.app j).hom.dSmooth)
    exact (@le_inducedDiffeology_iff s.pt c.pt s.pt.diffeologicalSpace f
      (coconeDiffeology c)).mp hle
  fac s j := ext fun x ↦ ConcreteCategory.congr_hom (hc.fac (forgetToModuleCat.mapCocone s) j) x
  uniq s m hm := ext fun x ↦ ConcreteCategory.congr_hom
    (hc.uniq (forgetToModuleCat.mapCocone s) (forgetToModuleCat.map m) fun j ↦
      congrArg forgetToModuleCat.map (hm j)) x

/-- `DVect.{u}` has colimits of any shape `J` for which `ModuleCat.{u} ℝ` has colimits. -/
instance instHasColimitsOfShape (J : Type v) [Category.{w} J]
    [HasColimitsOfShape J (ModuleCat.{u} ℝ)] : HasColimitsOfShape J DVect.{u} where
  has_colimit F := ⟨⟨_, isColimitCoconeOfModuleCat _ (colimit.isColimit (F ⋙ forgetToModuleCat))⟩⟩

/-- `DVect.{u}` has colimits of size `(w, v)` whenever `ModuleCat.{u} ℝ` does. -/
instance instHasColimitsOfSize [HasColimitsOfSize.{w, v} (ModuleCat.{u} ℝ)] :
    HasColimitsOfSize.{w, v} DVect.{u} where

/-- The category `DVect.{u}` of real diffeological vector spaces is cocomplete. -/
instance instHasColimits : HasColimits DVect.{u} := instHasColimitsOfSize.{u, u, u}

/-- `forgetToModuleCat` preserves colimits of any size supported by `ModuleCat.{u} ℝ`. -/
instance instPreservesColimitsOfSize [HasColimitsOfSize.{w, v} (ModuleCat.{u} ℝ)] :
    PreservesColimitsOfSize.{w, v} (forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {F} ↦
        preservesColimit_of_preserves_colimit_cocone
          (isColimitCoconeOfModuleCat _ (colimit.isColimit (F ⋙ forgetToModuleCat)))
          ((colimit.isColimit (F ⋙ forgetToModuleCat)).ofIsoColimit
            (Cocone.ext (Iso.refl _) fun _ ↦ rfl)) }

/-- `forgetToModuleCat` preserves all colimits. -/
instance instPreservesColimits :
    PreservesColimits (forgetToModuleCat : DVect.{u} ⥤ ModuleCat.{u} ℝ) :=
  instPreservesColimitsOfSize.{u, u, u}
end Colimits

end DVect

/-! ### 5. Free, fine, and coarse functors and their adjunctions -/

section FreeFunctor

/-- The free vector-space diffeology on `X →₀ ℝ`: the finest vector-space diffeology making
`x ↦ Finsupp.single x 1 : X → (X →₀ ℝ)` smooth. -/
@[instance_reducible]
def freeDiffeology (X : Type u) [DiffeologicalSpace X] : DiffeologicalSpace (X →₀ ℝ) :=
  sInf {d : DiffeologicalSpace (X →₀ ℝ) |
    @IsDiffeologicalModule ℝ (X →₀ ℝ) _ _ _ _ d ∧
      @DSmooth X (X →₀ ℝ) _ d (fun x ↦ Finsupp.single x (1 : ℝ))}

/-- `freeDiffeology X` makes `X →₀ ℝ` a diffeological real vector space. -/
theorem isDiffeologicalModule_freeDiffeology (X : Type u) [DiffeologicalSpace X] :
    @IsDiffeologicalModule ℝ (X →₀ ℝ) _ _ _ _ (freeDiffeology X) :=
  isDiffeologicalModule_sInf fun _ hd ↦ hd.1

/-- The insertion `x ↦ Finsupp.single x 1 : X → (X →₀ ℝ)` is smooth into `freeDiffeology X`. -/
theorem dSmooth_finsupp_single_freeDiffeology (X : Type u) [DiffeologicalSpace X] :
    @DSmooth X (X →₀ ℝ) _ (freeDiffeology X) (fun x ↦ Finsupp.single x (1 : ℝ)) :=
  fun _ _ hp ↦ (DiffeologicalSpace.isPlot_sInf_iff).mpr fun _ hd ↦ hd.2 _ _ hp

/-- Universal property of `freeDiffeology X`: for every smooth `f : X → W` into a diffeological
vector space `W`, `Finsupp.linearCombination ℝ f` is smooth from `(X →₀ ℝ, freeDiffeology X)`. -/
theorem dSmooth_linearCombination_of_free {X : Type u} [DiffeologicalSpace X] {W : Type*}
    [AddCommGroup W] [Module ℝ W] [DiffeologicalSpace W] [IsDiffeologicalModule ℝ W]
    {f : X → W} (hf : DSmooth f) :
    @DSmooth (X →₀ ℝ) W (freeDiffeology X) _ (Finsupp.linearCombination ℝ f) := by
  rw [← @le_inducedDiffeology_iff W (X →₀ ℝ) _ (Finsupp.linearCombination ℝ f) (freeDiffeology X)]
  refine sInf_le ⟨isDiffeologicalModule_induced_linearMap (Finsupp.linearCombination ℝ f), ?_⟩
  rw [@dSmooth_inducedDiffeology_rng W (X →₀ ℝ) X _ _]
  have hcomp : (Finsupp.linearCombination ℝ f) ∘ (fun x ↦ Finsupp.single x (1 : ℝ)) = f :=
    funext fun x ↦ by simp [Finsupp.linearCombination_single]
  exact hcomp.symm ▸ hf

/-- The free diffeological vector space functor `Dflg.{u} ⥤ DVect.{u}`, sending `X` to
`(X →₀ ℝ, freeDiffeology X)`. -/
def freeDVectFunctor : Dflg.{u} ⥤ DVect.{u} where
  obj X := @DVect.of (X →₀ ℝ) _ _ (freeDiffeology X) (isDiffeologicalModule_freeDiffeology X)
  map {X Y} f := DVect.mkHom
    (Finsupp.linearCombination ℝ fun x : X ↦ Finsupp.single (f x) (1 : ℝ))
    (@dSmooth_linearCombination_of_free X _ (Y →₀ ℝ) _ _ (freeDiffeology Y)
      (isDiffeologicalModule_freeDiffeology Y) _
      (@DSmooth.comp X Y (Y →₀ ℝ) X.str Y.str (freeDiffeology Y) _ _
        (dSmooth_finsupp_single_freeDiffeology Y) f.hom.dSmooth))
  map_id X := DVect.ext fun v ↦ DFunLike.congr_fun
    (Finsupp.lhom_ext (φ := Finsupp.linearCombination ℝ fun x : X ↦ Finsupp.single x (1 : ℝ))
      (ψ := LinearMap.id) fun x r ↦ by simp [Finsupp.linearCombination_single]) v
  map_comp {X Y Z} f g := DVect.ext fun v ↦ DFunLike.congr_fun
    (Finsupp.lhom_ext
      (φ := Finsupp.linearCombination ℝ fun x : X ↦ Finsupp.single (g (f x)) (1 : ℝ))
      (ψ := (Finsupp.linearCombination ℝ fun y : Y ↦ Finsupp.single (g y) (1 : ℝ)).comp
        (Finsupp.linearCombination ℝ fun x : X ↦ Finsupp.single (f x) (1 : ℝ))) fun x r ↦ by
        simp [Finsupp.linearCombination_single]) v

/-- `freeDVectFunctor` is left adjoint to `DVect.forgetToDflg`. -/
def freeDVectAdjunction : freeDVectFunctor.{u} ⊣ DVect.forgetToDflg.{u} where
  unit :=
    { app X := @Dflg.ofHom X (X →₀ ℝ) X.str (freeDiffeology X)
        (@DSmoothMap.mk X (X →₀ ℝ) X.str (freeDiffeology X) (fun x ↦ Finsupp.single x (1 : ℝ))
          (dSmooth_finsupp_single_freeDiffeology X))
      naturality X Y f := Dflg.ext fun x ↦ by
        change Finsupp.single (f x) (1 : ℝ) =
          Finsupp.linearCombination ℝ (fun a : X ↦ Finsupp.single (f a) (1 : ℝ))
            (Finsupp.single x 1)
        simp [Finsupp.linearCombination_single] }
  counit :=
    { app V := DVect.mkHom (Finsupp.linearCombination ℝ (_root_.id : V → V))
        (dSmooth_linearCombination_of_free dSmooth_id)
      naturality V W f := DVect.ext fun (v : V →₀ ℝ) ↦ DFunLike.congr_fun
        (Finsupp.lhom_ext
          (φ := (Finsupp.linearCombination ℝ (_root_.id : W → W)).comp
            (Finsupp.linearCombination ℝ fun x : V ↦ Finsupp.single (f x) (1 : ℝ)))
          (ψ := f.hom.toLinearMap.comp (Finsupp.linearCombination ℝ (_root_.id : V → V)))
          fun x r ↦ by simp [Finsupp.linearCombination_single]) v }
  left_triangle_components X := DVect.ext fun v ↦ DFunLike.congr_fun
    (Finsupp.lhom_ext
      (φ := (Finsupp.linearCombination ℝ (_root_.id : (X →₀ ℝ) → (X →₀ ℝ))).comp
        (Finsupp.linearCombination ℝ
          fun x : X ↦ Finsupp.single (Finsupp.single x (1 : ℝ)) (1 : ℝ)))
      (ψ := LinearMap.id) fun x r ↦ by simp [Finsupp.linearCombination_single]) v
  right_triangle_components V := Dflg.ext fun (x : V) ↦ by
    change Finsupp.linearCombination ℝ (_root_.id : V → V) (Finsupp.single x 1) = x
    simp [Finsupp.linearCombination_single]
end FreeFunctor

section FineAndCoarseFunctors

/-- The fine diffeology functor `ModuleCat.{u} ℝ ⥤ DVect.{u}`, assigning `fineDiffeology`. -/
def fineDVectFunctor : ModuleCat.{u} ℝ ⥤ DVect.{u} where
  obj V := @DVect.of V V.isAddCommGroup V.isModule (fineDiffeology V)
    (instIsDiffeologicalModuleFine V)
  map {V W} f := DVect.mkHom f.hom
    (@dSmooth_linearMap_of_fine V W _ _ _ _ (fineDiffeology W)
      (instIsDiffeologicalModuleFine W) f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `fineDVectFunctor` is left adjoint to `DVect.forgetToModuleCat`. -/
def fineDVectAdjunction : fineDVectFunctor.{u} ⊣ DVect.forgetToModuleCat.{u} where
  unit := { app V := 𝟙 V, naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  counit :=
    { app V := DVect.mkHom LinearMap.id
        (@dSmooth_linearMap_of_fine V V _ _ _ _ V.diffeologicalSpace V.isDiffeologicalModule
          LinearMap.id)
      naturality _ _ _ := DVect.ext fun _ ↦ rfl }
  left_triangle_components _ := DVect.ext fun _ ↦ rfl
  right_triangle_components _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The coarse diffeology functor `ModuleCat.{u} ℝ ⥤ DVect.{u}`, equipping each space with `⊤`. -/
def coarseDVectFunctor : ModuleCat.{u} ℝ ⥤ DVect.{u} where
  obj V := @DVect.of V V.isAddCommGroup V.isModule ⊤ isDiffeologicalModule_top
  map {V W} f := DVect.mkHom f.hom (@dSmooth_top W V ⊤ f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `coarseDVectFunctor` is right adjoint to `DVect.forgetToModuleCat`. -/
def coarseDVectAdjunction : DVect.forgetToModuleCat.{u} ⊣ coarseDVectFunctor.{u} where
  unit :=
    { app V := DVect.mkHom LinearMap.id (@dSmooth_top V V _ LinearMap.id)
      naturality _ _ _ := DVect.ext fun _ ↦ rfl }
  counit := { app V := 𝟙 V, naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  left_triangle_components _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  right_triangle_components _ := DVect.ext fun _ ↦ rfl
end FineAndCoarseFunctors

end Diffeology
