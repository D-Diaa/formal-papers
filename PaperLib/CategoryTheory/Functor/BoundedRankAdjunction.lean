module

public import PaperLib.CategoryTheory.Functor.ProfiniteCoend

import PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient

/-!
# Bounded-Rank Induction Adjunction and the Key Monomorphism Lemma

Over a finite field $\mathbb{F}$, this module constructs the left adjunction $i_d \dashv e_d$
(`CategoryTheory.boundedRankAdjunction`) between the balanced coend induction functor
`CategoryTheory.boundedRankInduction` and the bounded-rank restriction functor
`CategoryTheory.boundedRankRestriction` on profinite presheaves over `FGModuleCat 𝔽`, proves that
its unit $\eta : \mathrm{Id} \xrightarrow{\sim} e_d \circ i_d$ is a natural isomorphism, and proves
the **Henn–Lannes–Schwartz Key Lemma** asserting that the counit
$\varepsilon_G : i_d(e_d G) \to G$ is a monomorphism in `(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite` for every
profinite presheaf $G$.

## Main declarations

- `CategoryTheory.boundedRankRestrictEvalApp`,
  `CategoryTheory.boundedRankUnitApp`,
  `CategoryTheory.boundedRankRestrictEvalComponentIso`,
  `CategoryTheory.boundedRankInductionRestrictObjIso`,
  `CategoryTheory.boundedRankInductionRestrictIso`,
  `CategoryTheory.boundedRankAdjunctionUnitIso`:
  evaluation and unit components on `(fgModuleRankLE 𝔽 d).FullSubcategory` and the natural
  isomorphisms $e_d \circ i_d \xrightarrow{\sim} \mathrm{Id}$ and
  $\eta : \mathrm{Id} \xrightarrow{\sim} e_d \circ i_d$.
- `CategoryTheory.boundedRankCounitApp`,
  `CategoryTheory.boundedRankAdjunctionCounitObj`,
  `CategoryTheory.boundedRankAdjunctionCounit`,
  `CategoryTheory.boundedRankAdjunction`,
  `CategoryTheory.instIsIsoBoundedRankAdjunctionUnit`:
  counit natural transformation $\varepsilon : i_d \circ e_d \Rightarrow \mathrm{Id}$, the
  adjunction $i_d \dashv e_d$, and invertibility of its unit.
- `CategoryTheory.injective_boundedRankAdjunction_counit_app_app`,
  `CategoryTheory.instMonoBoundedRankAdjunctionCounitApp`,
  `CategoryTheory.mono_boundedRankAdjunction_counit_app`,
  `CategoryTheory.not_isIso_boundedRankAdjunction_counit_zero_fgModuleFin_one`:
  the Henn–Lannes–Schwartz Key Lemma (pointwise injectivity and monomorphicity of $\varepsilon_G$)
  together with a `[Nontrivial]` non-isomorphism witness at $d = 0$.
-/

@[expose] public section

namespace CategoryTheory

section BoundedRankRestrictEvalIso

open CompHausLike Opposite

/- Universe `w` parameterizes auxiliary profinite carriers alongside the finite field universe
`u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Well-definedness of the evaluation descent $(x, u) \mapsto S(u^{\mathrm{op}})(x)$ on
`profiniteBalancedCoendSetoid`. -/
lemma boundedRankRestrictEval_rel {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory)
    (p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d ((boundedRankEvalAction 𝔽 d).obj S) U.obj)
    (h : (profiniteBalancedCoendSetoid.{w, u} 𝔽 d
      ((boundedRankEvalAction 𝔽 d).obj S) U.obj).r p₁ p₂) :
    S.map (ObjectProperty.homMk (p₁.2 : U.obj ⟶ fgModuleFin 𝔽 d) :
        U ⟶ fgModuleFinRankObj 𝔽 d).op p₁.1 =
      S.map (ObjectProperty.homMk (p₂.2 : U.obj ⟶ fgModuleFin 𝔽 d) :
        U ⟶ fgModuleFinRankObj 𝔽 d).op p₂.1 :=
  profiniteBalancedCoendSetoid_eq_of_step 𝔽
    (fun p ↦ S.map (ObjectProperty.homMk (p.2 : U.obj ⟶ fgModuleFin 𝔽 d) :
      U ⟶ fgModuleFinRankObj 𝔽 d).op p.1)
    (fun x u α ↦ by
      let uHom : U ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk u
      let αHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk α.asHom
      have hcomp : (ObjectProperty.homMk (u ≫ α.asHom) : U ⟶ fgModuleFinRankObj 𝔽 d) =
          uHom ≫ αHom := rfl
      have hsmul : (MulOpposite.op α • x : ((boundedRankEvalAction 𝔽 d).obj S).V) =
          S.map αHom.op x := by
        rw [profiniteAction_smul_eq, boundedRankEvalAction_obj_ρ]
        rfl
      change S.map uHom.op (MulOpposite.op α • x) =
        S.map (ObjectProperty.homMk (u ≫ α.asHom) : U ⟶ fgModuleFinRankObj 𝔽 d).op x
      rw [hsmul, hcomp, op_comp]
      exact (ConcreteCategory.congr_hom (S.map_comp αHom.op uHom.op) x).symm)
    h

/-- Component morphism $[x, u] \mapsto S(u^{\mathrm{op}})(x)$ from $(i_d S)(U)$ to $S(U)$ for
$U \in \mathcal{E}^{\mathrm{f}}\langle d\rangle(\mathbb{F})$. -/
def boundedRankRestrictEvalApp {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d ((boundedRankEvalAction 𝔽 d).obj S) U.obj ⟶
      S.obj (op U) :=
  CompHausLike.ofHom _
    { toFun := Quotient.lift
        (s := profiniteBalancedCoendSetoid.{w, u} 𝔽 d ((boundedRankEvalAction 𝔽 d).obj S) U.obj)
        (fun p : profiniteBalancedCoendPair.{w, u} 𝔽 d
            ((boundedRankEvalAction 𝔽 d).obj S) U.obj ↦
          S.map (ObjectProperty.homMk (p.2 : U.obj ⟶ fgModuleFin 𝔽 d) :
            U ⟶ fgModuleFinRankObj 𝔽 d).op p.1)
        (boundedRankRestrictEval_rel 𝔽 S U)
      continuous_toFun := Continuous.quotient_lift
        (continuous_profiniteBalancedCoend_lift 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S)
          (fun x u ↦ S.map (ObjectProperty.homMk u : U ⟶ fgModuleFinRankObj 𝔽 d).op x)
          fun u ↦ (S.map (ObjectProperty.homMk u :
            U ⟶ fgModuleFinRankObj 𝔽 d).op).hom.hom.continuous)
        (boundedRankRestrictEval_rel 𝔽 S U) }

/-- Definitional unfolding of `boundedRankRestrictEvalApp`. -/
lemma boundedRankRestrictEvalApp_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankRestrictEvalApp.{w, u} 𝔽 S U =
      CompHausLike.ofHom _
        { toFun := (boundedRankRestrictEvalApp.{w, u} 𝔽 S U).hom.hom
          continuous_toFun := (boundedRankRestrictEvalApp.{w, u} 𝔽 S U).hom.hom.continuous } :=
  rfl

/-- Evaluating `boundedRankRestrictEvalApp 𝔽 S U` on a coend class `[x, u]` yields
`S.map (ObjectProperty.homMk u).op x`. -/
@[simp, grind =]
lemma boundedRankRestrictEvalApp_mk {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory)
    (x : ((boundedRankEvalAction 𝔽 d).obj S).V) (u : U.obj ⟶ fgModuleFin 𝔽 d) :
    boundedRankRestrictEvalApp.{w, u} 𝔽 S U (profiniteBalancedCoendMk 𝔽 x u) =
      S.map (ObjectProperty.homMk u : U ⟶ fgModuleFinRankObj 𝔽 d).op x := rfl

/-- Explicit inverse morphism $y \mapsto [S(r_U^{\mathrm{op}})(y), i_U]$ from $S(U)$ to
$(i_d S)(U)$ at $U \in \mathcal{E}^{\mathrm{f}}\langle d\rangle(\mathbb{F})$. -/
noncomputable def boundedRankUnitApp {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    S.obj (op U) ⟶
      profiniteBalancedCoendObj.{w, u} 𝔽 d ((boundedRankEvalAction 𝔽 d).obj S) U.obj :=
  let ret := fgModuleFinRetract 𝔽 U.property
  CompHausLike.ofHom _
    { toFun := fun y ↦
        profiniteBalancedCoendMk.{w, u} 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S)
          (S.map (ObjectProperty.homMk ret.r : fgModuleFinRankObj 𝔽 d ⟶ U).op y) ret.i
      continuous_toFun := (continuous_profiniteBalancedCoendMk_left 𝔽
        ((boundedRankEvalAction 𝔽 d).obj S) ret.i).comp
        (S.map (ObjectProperty.homMk ret.r : fgModuleFinRankObj 𝔽 d ⟶ U).op).hom.hom.continuous }

/-- Definitional unfolding of `boundedRankUnitApp`. -/
lemma boundedRankUnitApp_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankUnitApp.{w, u} 𝔽 S U =
      CompHausLike.ofHom _
        { toFun := (boundedRankUnitApp.{w, u} 𝔽 S U).hom.hom
          continuous_toFun := (boundedRankUnitApp.{w, u} 𝔽 S U).hom.hom.continuous } := rfl

/-- Evaluating `boundedRankUnitApp 𝔽 S U` on a section `y : S.obj (op U)` sends it to the coend
class built from the chosen retraction `fgModuleFinRetract 𝔽 U.property`. -/
@[simp, grind =]
lemma boundedRankUnitApp_apply {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (y : S.obj (op U)) :
    boundedRankUnitApp.{w, u} 𝔽 S U y =
      profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S)
        (S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).r :
          fgModuleFinRankObj 𝔽 d ⟶ U).op y)
        (fgModuleFinRetract 𝔽 U.property).i := rfl

/-- Component isomorphism $(e_d(i_d S))(U) \cong S(U)$. -/
noncomputable def boundedRankRestrictEvalComponentIso {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    ((boundedRankInduction.{w, u} 𝔽 d ⋙ boundedRankRestriction 𝔽 d).obj S).obj U ≅ S.obj U where
  hom := boundedRankRestrictEvalApp.{w, u} 𝔽 S (unop U)
  inv := boundedRankUnitApp.{w, u} 𝔽 S (unop U)
  hom_inv_id := by
    rcases U with ⟨U⟩
    ext q
    refine Quotient.inductionOn q fun p ↦ ?_
    let x : ((boundedRankEvalAction 𝔽 d).obj S).V := p.1
    let u : U.obj ⟶ fgModuleFin 𝔽 d := p.2
    let ret := fgModuleFinRetract 𝔽 U.property
    let uHom : U ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk u
    let rHom : fgModuleFinRankObj 𝔽 d ⟶ U := ObjectProperty.homMk ret.r
    let α : End (fgModuleFin 𝔽 d) := End.of (ret.r ≫ u)
    let αHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk α.asHom
    have hcomp : rHom ≫ uHom = αHom := rfl
    have hmap := ConcreteCategory.congr_hom (S.map_comp uHom.op rHom.op).symm x
    rw [← op_comp, hcomp] at hmap
    have hstep : S.map rHom.op (S.map uHom.op x) =
        (MulOpposite.op α • x : ((boundedRankEvalAction 𝔽 d).obj S).V) := by
      rw [profiniteAction_smul_eq, boundedRankEvalAction_obj_ρ]
      exact hmap
    have hlhs : boundedRankUnitApp.{w, u} 𝔽 S U
        (boundedRankRestrictEvalApp.{w, u} 𝔽 S U (profiniteBalancedCoendMk 𝔽 x u)) =
        profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S)
          (S.map rHom.op (S.map uHom.op x)) ret.i := by
      rw [boundedRankRestrictEvalApp_mk, boundedRankUnitApp_apply]
    have hi : ret.i ≫ α.asHom = u := by
      change ret.i ≫ (ret.r ≫ u) = u
      rw [← Category.assoc, ret.retract, Category.id_comp]
    exact hlhs.trans ((congrArg (fun z ↦ profiniteBalancedCoendMk 𝔽 z ret.i) hstep).trans
      ((profiniteBalancedCoendMk_smul_eq 𝔽 x ret.i α).trans
        (congrArg (profiniteBalancedCoendMk 𝔽 x) hi)))
  inv_hom_id := by
    rcases U with ⟨U⟩
    ext y
    let ret := fgModuleFinRetract 𝔽 U.property
    let rHom : fgModuleFinRankObj 𝔽 d ⟶ U := ObjectProperty.homMk ret.r
    let iHom : U ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk ret.i
    have hri : iHom ≫ rHom = 𝟙 U := by
      apply ObjectProperty.hom_ext
      exact ret.retract
    have hmap := ConcreteCategory.congr_hom (S.map_comp rHom.op iHom.op).symm y
    rw [← op_comp, hri, op_id, S.map_id] at hmap
    exact hmap

/-- Definitional unfolding of `boundedRankRestrictEvalComponentIso`. -/
lemma boundedRankRestrictEvalComponentIso_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S U =
      { hom := boundedRankRestrictEvalApp.{w, u} 𝔽 S (unop U)
        inv := boundedRankUnitApp.{w, u} 𝔽 S (unop U)
        hom_inv_id := (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S U).hom_inv_id
        inv_hom_id := (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S U).inv_hom_id } := rfl

/-- Forward morphism of `boundedRankRestrictEvalComponentIso 𝔽 S U`. -/
@[simp, grind =]
lemma boundedRankRestrictEvalComponentIso_hom {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S U).hom =
      boundedRankRestrictEvalApp.{w, u} 𝔽 S (unop U) := rfl

/-- Inverse morphism of `boundedRankRestrictEvalComponentIso 𝔽 S U`. -/
@[simp, grind =]
lemma boundedRankRestrictEvalComponentIso_inv {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S U).inv =
      boundedRankUnitApp.{w, u} 𝔽 S (unop U) := rfl

/-- Natural isomorphism $e_d(i_d S) \xrightarrow{\sim} S$ for a bounded-rank profinite presheaf
$S$. -/
noncomputable def boundedRankInductionRestrictObjIso (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInduction.{w, u} 𝔽 d ⋙ boundedRankRestriction 𝔽 d).obj S ≅ S :=
  NatIso.ofComponents (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S)
    fun {U₁ U₂} f ↦ by
      rcases U₁ with ⟨U₁⟩
      rcases U₂ with ⟨U₂⟩
      ext q
      refine Quotient.inductionOn q fun p ↦ ?_
      let uHom : U₁ ⟶ fgModuleFinRankObj 𝔽 d :=
        ObjectProperty.homMk (p.2 : U₁.obj ⟶ fgModuleFin 𝔽 d)
      have hcomp : (ObjectProperty.homMk (f.unop.hom ≫ (p.2 : U₁.obj ⟶ fgModuleFin 𝔽 d)) :
          U₂ ⟶ fgModuleFinRankObj 𝔽 d) = f.unop ≫ uHom := rfl
      have hf : f = f.unop.op := rfl
      have hmap := ConcreteCategory.congr_hom (S.map_comp uHom.op f) p.1
      rw [hf, ← op_comp, ← hcomp] at hmap
      exact hmap

/-- Definitional unfolding of `boundedRankInductionRestrictObjIso`. -/
lemma boundedRankInductionRestrictObjIso_def (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S =
      NatIso.ofComponents (boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S)
        fun {_ _} f ↦ (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).hom.naturality f := rfl

/-- Forward component of `boundedRankInductionRestrictObjIso 𝔽 d S` at `op U`. -/
@[simp, grind =]
lemma boundedRankInductionRestrictObjIso_hom_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).hom.app (op U) =
      boundedRankRestrictEvalApp.{w, u} 𝔽 S U := rfl

/-- Inverse component of `boundedRankInductionRestrictObjIso 𝔽 d S` at `op U`. -/
@[simp, grind =]
lemma boundedRankInductionRestrictObjIso_inv_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).inv.app (op U) =
      boundedRankUnitApp.{w, u} 𝔽 S U := rfl

end BoundedRankRestrictEvalIso

section BoundedRankCounitMorphism

open CompHausLike Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Natural isomorphism $e_d \circ i_d \xrightarrow{\sim} \mathrm{Id}$ on
$\mathcal{G}\langle d\rangle^{\mathrm{op}}(\mathbb{F})$. -/
noncomputable def boundedRankInductionRestrictIso (d : ℕ) :
    boundedRankInduction.{w, u} 𝔽 d ⋙ boundedRankRestriction 𝔽 d ≅
      𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :=
  NatIso.ofComponents (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d)
    fun {_ _} η ↦ by
      ext U q
      rcases U with ⟨U⟩
      refine Quotient.inductionOn q fun p ↦ ?_
      let uHom : U ⟶ fgModuleFinRankObj 𝔽 d :=
        ObjectProperty.homMk (p.2 : U.obj ⟶ fgModuleFin 𝔽 d)
      exact (ConcreteCategory.congr_hom (η.naturality uHom.op) p.1).symm

/-- Definitional unfolding of `boundedRankInductionRestrictIso`. -/
lemma boundedRankInductionRestrictIso_def (d : ℕ) :
    boundedRankInductionRestrictIso.{w, u} 𝔽 d =
      NatIso.ofComponents (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d)
        fun {_ _} η ↦ (boundedRankInductionRestrictIso.{w, u} 𝔽 d).hom.naturality η := rfl

/-- Forward component of `boundedRankInductionRestrictIso 𝔽 d` at `S`. -/
@[simp, grind =]
lemma boundedRankInductionRestrictIso_hom_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionRestrictIso.{w, u} 𝔽 d).hom.app S =
      (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).hom := rfl

/-- Inverse component of `boundedRankInductionRestrictIso 𝔽 d` at `S`. -/
@[simp, grind =]
lemma boundedRankInductionRestrictIso_inv_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankInductionRestrictIso.{w, u} 𝔽 d).inv.app S =
      (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).inv := rfl

/-- Unit natural isomorphism $\eta : \mathrm{Id} \xrightarrow{\sim} e_d \circ i_d$. -/
noncomputable def boundedRankAdjunctionUnitIso (d : ℕ) :
    𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) ≅
      boundedRankInduction.{w, u} 𝔽 d ⋙ boundedRankRestriction 𝔽 d :=
  (boundedRankInductionRestrictIso.{w, u} 𝔽 d).symm

/-- Definitional unfolding of `boundedRankAdjunctionUnitIso`. -/
lemma boundedRankAdjunctionUnitIso_def (d : ℕ) :
    boundedRankAdjunctionUnitIso.{w, u} 𝔽 d =
      (boundedRankInductionRestrictIso.{w, u} 𝔽 d).symm := rfl

/-- Forward component of `boundedRankAdjunctionUnitIso 𝔽 d` at `S`. -/
@[simp, grind =]
lemma boundedRankAdjunctionUnitIso_hom_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom.app S =
      (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).inv := rfl

/-- Inverse component of `boundedRankAdjunctionUnitIso 𝔽 d` at `S`. -/
@[simp, grind =]
lemma boundedRankAdjunctionUnitIso_inv_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).inv.app S =
      (boundedRankInductionRestrictObjIso.{w, u} 𝔽 d S).hom := rfl

/-- At the coordinate model `fgModuleFinRankObj 𝔽 d`, `boundedRankUnitApp` sends `x` to the
canonical coend class `[x, 𝟙 (fgModuleFin 𝔽 d)]`. -/
lemma boundedRankUnitApp_fgModuleFinRankObj {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{max w u})
    (x : ((boundedRankEvalAction 𝔽 d).obj S).V) :
    boundedRankUnitApp.{w, u} 𝔽 S (fgModuleFinRankObj 𝔽 d) x =
      profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S) x
        (𝟙 (fgModuleFin 𝔽 d)) := by
  let iso := boundedRankRestrictEvalComponentIso.{w, u} 𝔽 S (op (fgModuleFinRankObj 𝔽 d))
  have hinj : Function.Injective iso.hom := fun a b hab ↦ by
    have ha := ConcreteCategory.congr_hom iso.hom_inv_id a
    have hb := ConcreteCategory.congr_hom iso.hom_inv_id b
    exact ha.symm.trans ((congrArg iso.inv hab).trans hb)
  apply hinj
  have hlhs := ConcreteCategory.congr_hom iso.inv_hom_id x
  change iso.hom (boundedRankUnitApp.{w, u} 𝔽 S (fgModuleFinRankObj 𝔽 d) x) = x at hlhs
  let idFin : (fgModuleFinRankObj 𝔽 d).obj ⟶ fgModuleFin 𝔽 d := 𝟙 (fgModuleFin 𝔽 d)
  have hrhs : iso.hom (profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S) x
      idFin) = x := by
    have hmk := boundedRankRestrictEvalApp_mk.{w, u} 𝔽 S (fgModuleFinRankObj 𝔽 d) x idFin
    have hid : (ObjectProperty.homMk idFin :
        fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d) = 𝟙 (fgModuleFinRankObj 𝔽 d) := rfl
    rw [hid, op_id] at hmk
    exact hmk.trans (ConcreteCategory.congr_hom (S.map_id _) x)
  exact hlhs.trans hrhs.symm

/-- Well-definedness of the counit descent $(x, u) \mapsto G(u^{\mathrm{op}})(x)$ on
`profiniteBalancedCoendSetoid`. -/
lemma boundedRankCounitApp_rel {d : ℕ}
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) (V : FGModuleCat.{u} 𝔽)
    (p₁ p₂ : profiniteBalancedCoendPair.{w, u} 𝔽 d
      ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) V)
    (h : (profiniteBalancedCoendSetoid.{w, u} 𝔽 d
      ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) V).r p₁ p₂) :
    G.map (p₁.2 : V ⟶ fgModuleFin 𝔽 d).op p₁.1 =
      G.map (p₂.2 : V ⟶ fgModuleFin 𝔽 d).op p₂.1 :=
  profiniteBalancedCoendSetoid_eq_of_step 𝔽
    (fun p ↦ G.map (p.2 : V ⟶ fgModuleFin 𝔽 d).op p.1)
    (fun x u α ↦ by
      have hsmul : (MulOpposite.op α • x :
          ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)).V) =
          G.map α.asHom.op x := by
        rw [profiniteAction_smul_eq, boundedRankEvalAction_obj_ρ]
        rfl
      change G.map u.op (MulOpposite.op α • x) = G.map (u ≫ α.asHom).op x
      rw [hsmul, op_comp]
      exact (ConcreteCategory.congr_hom (G.map_comp α.asHom.op u.op) x).symm)
    h

/-- Component morphism $[x, u] \mapsto G(u^{\mathrm{op}})(x)$ of the counit
$\varepsilon_G : i_d(e_d G) \to G$ at $V \in \mathrm{FGModuleCat}\,\mathbb{F}$. -/
def boundedRankCounitApp (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) (V : FGModuleCat.{u} 𝔽) :
    profiniteBalancedCoendObj.{w, u} 𝔽 d
      ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) V ⟶
      G.obj (op V) :=
  CompHausLike.ofHom _
    { toFun := Quotient.lift
        (s := profiniteBalancedCoendSetoid.{w, u} 𝔽 d
          ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) V)
        (fun p : profiniteBalancedCoendPair.{w, u} 𝔽 d
            ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) V ↦
          G.map (p.2 : V ⟶ fgModuleFin 𝔽 d).op p.1)
        (boundedRankCounitApp_rel 𝔽 G V)
      continuous_toFun := Continuous.quotient_lift
        (continuous_profiniteBalancedCoend_lift 𝔽
          (A := (boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G))
          (fun x u ↦ G.map u.op x)
          fun u ↦ (G.map u.op).hom.hom.continuous)
        (boundedRankCounitApp_rel 𝔽 G V) }

/-- Definitional unfolding of `boundedRankCounitApp`. -/
lemma boundedRankCounitApp_def (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) (V : FGModuleCat.{u} 𝔽) :
    boundedRankCounitApp.{w, u} 𝔽 d G V =
      CompHausLike.ofHom _
        { toFun := (boundedRankCounitApp.{w, u} 𝔽 d G V).hom.hom
          continuous_toFun := (boundedRankCounitApp.{w, u} 𝔽 d G V).hom.hom.continuous } := rfl

/-- Evaluating `boundedRankCounitApp 𝔽 d G V` on a coend class `[x, u]` yields `G.map u.op x`. -/
@[simp, grind =]
lemma boundedRankCounitApp_mk (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) {V : FGModuleCat.{u} 𝔽}
    (x : ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)).V)
    (u : V ⟶ fgModuleFin 𝔽 d) :
    boundedRankCounitApp.{w, u} 𝔽 d G V
      (profiniteBalancedCoendMk 𝔽
        (A := (boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)) x u) =
      G.map u.op x := rfl

/-- Counit morphism $\varepsilon_G : i_d(e_d G) \to G$ for a profinite presheaf $G$. -/
def boundedRankAdjunctionCounitObj (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankRestriction 𝔽 d ⋙ boundedRankInduction.{w, u} 𝔽 d).obj G ⟶ G where
  app V := boundedRankCounitApp.{w, u} 𝔽 d G (unop V)
  naturality {V₁ V₂} f := by
    rcases V₁ with ⟨V₁⟩
    rcases V₂ with ⟨V₂⟩
    ext q
    refine Quotient.inductionOn q fun p ↦ ?_
    let u : V₁ ⟶ fgModuleFin 𝔽 d := p.2
    have hf : f = f.unop.op := rfl
    have hmap := ConcreteCategory.congr_hom (G.map_comp u.op f) p.1
    rw [hf, ← op_comp] at hmap
    exact hmap

/-- Definitional unfolding of `boundedRankAdjunctionCounitObj`. -/
lemma boundedRankAdjunctionCounitObj_def (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G =
      { app := fun V ↦ boundedRankCounitApp.{w, u} 𝔽 d G (unop V)
        naturality := (boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G).naturality } := rfl

/-- Component of `boundedRankAdjunctionCounitObj 𝔽 d G` at `op V`. -/
@[simp, grind =]
lemma boundedRankAdjunctionCounitObj_app (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) (V : FGModuleCat.{u} 𝔽) :
    (boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G).app (op V) =
      boundedRankCounitApp.{w, u} 𝔽 d G V := rfl

/-- Counit natural transformation $\varepsilon : i_d \circ e_d \Rightarrow \mathrm{Id}$ on
$\mathcal{G}^{\mathrm{op}}(\mathbb{F})$. -/
def boundedRankAdjunctionCounit (d : ℕ) :
    boundedRankRestriction 𝔽 d ⋙ boundedRankInduction.{w, u} 𝔽 d ⟶
      𝟭 ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) where
  app G := boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G
  naturality {_ _} θ := by
    ext V q
    rcases V with ⟨V⟩
    refine Quotient.inductionOn q fun p ↦ ?_
    let u : V ⟶ fgModuleFin 𝔽 d := p.2
    exact (ConcreteCategory.congr_hom (θ.naturality u.op) p.1).symm

/-- Definitional unfolding of `boundedRankAdjunctionCounit`. -/
lemma boundedRankAdjunctionCounit_def (d : ℕ) :
    boundedRankAdjunctionCounit.{w, u} 𝔽 d =
      { app := fun G ↦ boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G
        naturality := (boundedRankAdjunctionCounit.{w, u} 𝔽 d).naturality } := rfl

/-- Component of `boundedRankAdjunctionCounit 𝔽 d` at `G`. -/
@[simp, grind =]
lemma boundedRankAdjunctionCounit_app (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    (boundedRankAdjunctionCounit.{w, u} 𝔽 d).app G =
      boundedRankAdjunctionCounitObj.{w, u} 𝔽 d G := rfl

end BoundedRankCounitMorphism

section BoundedRankKeyMonomorphism

open Opposite

universe w u

variable (𝔽 : Type u) [Field 𝔽]

private lemma evalAction_restriction_smul_eq_of_map_eq {d : ℕ}
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}} {V : FGModuleCat.{u} 𝔽}
    {w₁ w₂ : V ⟶ fgModuleFin 𝔽 d} (s : fgModuleFin 𝔽 d ⟶ V)
    {z₁ z₂ : ((boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)).V}
    (hzw : G.map w₁.op z₁ = G.map w₂.op z₂) :
    MulOpposite.op (End.of (s ≫ w₁)) • z₁ = MulOpposite.op (End.of (s ≫ w₂)) • z₂ := by
  rw [profiniteAction_smul_eq, profiniteAction_smul_eq,
    boundedRankEvalAction_obj_ρ, boundedRankEvalAction_obj_ρ]
  change G.map (s ≫ w₁).op z₁ = G.map (s ≫ w₂).op z₂
  have hl := ConcreteCategory.congr_hom (G.map_comp w₁.op s.op) z₁
  have hr := ConcreteCategory.congr_hom (G.map_comp w₂.op s.op) z₂
  rw [← op_comp] at hl hr
  exact hl.trans ((congrArg (G.map s.op) hzw).trans hr.symm)

variable [Finite 𝔽]

/-- Adjunction $i_d \dashv e_d$ (`boundedRankInduction 𝔽 d ⊣ boundedRankRestriction 𝔽 d`) over a
finite field $\mathbb{F}$. -/
noncomputable def boundedRankAdjunction (d : ℕ) :
    boundedRankInduction.{w, u} 𝔽 d ⊣ boundedRankRestriction 𝔽 d where
  unit := (boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom
  counit := boundedRankAdjunctionCounit.{w, u} 𝔽 d
  left_triangle_components S := by
    ext V q
    rcases V with ⟨V⟩
    refine Quotient.inductionOn q fun p ↦ ?_
    let x : ((boundedRankEvalAction 𝔽 d).obj S).V := p.1
    let u : V ⟶ fgModuleFin 𝔽 d := p.2
    have hunit := boundedRankUnitApp_fgModuleFinRankObj 𝔽 S x
    let z₀ : ((boundedRankEvalAction 𝔽 d).obj
        ((boundedRankRestriction 𝔽 d).obj ((boundedRankInduction.{w, u} 𝔽 d).obj S))).V :=
      profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S) x
        (𝟙 (fgModuleFin 𝔽 d))
    have hstep₁ : profiniteBalancedCoendMapA.{w, u} 𝔽
        ((boundedRankEvalAction 𝔽 d).map ((boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom.app S)) V
        (profiniteBalancedCoendMk 𝔽 x u) =
        profiniteBalancedCoendMk 𝔽 z₀ u :=
      (profiniteBalancedCoendMapA_mk 𝔽 _ V x u).trans
        (congrArg (fun z ↦ profiniteBalancedCoendMk 𝔽 z u) hunit)
    have hstep₂ : boundedRankCounitApp.{w, u} 𝔽 d ((boundedRankInduction.{w, u} 𝔽 d).obj S) V
        (profiniteBalancedCoendMk 𝔽 z₀ u) =
        profiniteBalancedCoendMk 𝔽 (A := (boundedRankEvalAction 𝔽 d).obj S) x u := by
      rw [boundedRankCounitApp_mk]
      exact congrArg (profiniteBalancedCoendMk 𝔽 x) (Category.comp_id u)
    exact (congrArg (boundedRankCounitApp.{w, u} 𝔽 d
      ((boundedRankInduction.{w, u} 𝔽 d).obj S) V) hstep₁).trans hstep₂
  right_triangle_components G := by
    ext U y
    rcases U with ⟨U⟩
    let ret := fgModuleFinRetract 𝔽 U.property
    have hmap := ConcreteCategory.congr_hom (G.map_comp ret.r.op ret.i.op).symm y
    rw [← op_comp, ret.retract, op_id, G.map_id] at hmap
    exact hmap

/-- Definitional unfolding of `boundedRankAdjunction`. -/
lemma boundedRankAdjunction_def (d : ℕ) :
    boundedRankAdjunction.{w, u} 𝔽 d =
      { unit := (boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom
        counit := boundedRankAdjunctionCounit.{w, u} 𝔽 d
        left_triangle_components := (boundedRankAdjunction.{w, u} 𝔽 d).left_triangle_components
        right_triangle_components :=
          (boundedRankAdjunction.{w, u} 𝔽 d).right_triangle_components } := rfl

/-- The unit of `boundedRankAdjunction 𝔽 d` equals `(boundedRankAdjunctionUnitIso 𝔽 d).hom`. -/
@[simp, grind =]
lemma boundedRankAdjunction_unit (d : ℕ) :
    (boundedRankAdjunction.{w, u} 𝔽 d).unit =
      (boundedRankAdjunctionUnitIso.{w, u} 𝔽 d).hom := rfl

/-- The counit of `boundedRankAdjunction 𝔽 d` equals `boundedRankAdjunctionCounit 𝔽 d`. -/
@[simp, grind =]
lemma boundedRankAdjunction_counit (d : ℕ) :
    (boundedRankAdjunction.{w, u} 𝔽 d).counit =
      boundedRankAdjunctionCounit.{w, u} 𝔽 d := rfl

/-- The unit $\eta : \mathrm{Id} \Rightarrow e_d \circ i_d$ of `boundedRankAdjunction 𝔽 d` is a
natural isomorphism. -/
instance instIsIsoBoundedRankAdjunctionUnit (d : ℕ) :
    IsIso (boundedRankAdjunction.{w, u} 𝔽 d).unit := by
  rw [boundedRankAdjunction_unit]
  infer_instance


/-- **Henn–Lannes–Schwartz Key Lemma** (componentwise injectivity): for every profinite presheaf
$G \in \mathcal{G}^{\mathrm{op}}(\mathbb{F})$ and every $V \in \mathrm{FGModuleCat}\,\mathbb{F}$,
the counit component $\varepsilon_{G, V} : (i_d(e_d G))(V) \to G(V)$ is injective. -/
theorem injective_boundedRankAdjunction_counit_app_app (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) (V : FGModuleCat.{u} 𝔽) :
    Function.Injective (((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G).app (op V)) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun p₁ p₂ heq ↦ ?_
  let A := (boundedRankEvalAction 𝔽 d).obj ((boundedRankRestriction 𝔽 d).obj G)
  let x₁ : A.V := p₁.1
  let x₂ : A.V := p₂.1
  let u₁ : V ⟶ fgModuleFin 𝔽 d := p₁.2
  let u₂ : V ⟶ fgModuleFin 𝔽 d := p₂.2
  have hGu : G.map u₁.op x₁ = G.map u₂.op x₂ := heq
  obtain ⟨s₁, s₂, πD, hu₁, hu₁₂, hu₂, hu₂π⟩ := exists_coend_kernel_complement_sections 𝔽 u₁ u₂
  have h₁ := evalAction_restriction_smul_eq_of_map_eq 𝔽 s₁ hGu
  have hproj₁ : profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) x₁ u₁ =
      profiniteBalancedCoendMk 𝔽 x₂ (πD ≫ u₂) :=
    (profiniteBalancedCoendMk_eq_iff 𝔽 _ _ _ _).mpr
      (balancedCoendMk_eq_of_smul_eq 𝔽 hu₁ hu₁₂ h₁)
  have hGu_proj : G.map u₂.op x₂ = G.map (πD ≫ u₂).op x₂ := by
    have hev := congrArg (boundedRankCounitApp.{w, u} 𝔽 d G V) hproj₁
    rw [boundedRankCounitApp_mk, boundedRankCounitApp_mk] at hev
    exact hGu.symm.trans hev
  have h₂ := evalAction_restriction_smul_eq_of_map_eq 𝔽 s₂ hGu_proj
  have hproj₂ : profiniteBalancedCoendMk.{w, u} 𝔽 (A := A) x₂ u₂ =
      profiniteBalancedCoendMk 𝔽 x₂ (πD ≫ u₂) :=
    (profiniteBalancedCoendMk_eq_iff 𝔽 _ _ _ _).mpr
      (balancedCoendMk_eq_of_smul_eq 𝔽 hu₂ hu₂π h₂)
  exact hproj₁.trans hproj₂.symm

/-- **Henn–Lannes–Schwartz Key Lemma**: for every profinite presheaf
$G \in \mathcal{G}^{\mathrm{op}}(\mathbb{F})$, the counit morphism
$\varepsilon_G : i_d(e_d G) \to G$ is a monomorphism in $\mathcal{G}^{\mathrm{op}}(\mathbb{F})$. -/
instance instMonoBoundedRankAdjunctionCounitApp (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    Mono ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G) :=
  (mono_profinitePresheaf_iff_forall_injective _).mpr fun X ↦
    injective_boundedRankAdjunction_counit_app_app 𝔽 d G (unop X)

/-- Over a finite field $\mathbb{F}$, for every $d \in \mathbb{N}$ and every profinite presheaf
$G \in \mathcal{G}^{\mathrm{op}}(\mathbb{F})$, the counit morphism
$\varepsilon_G : i_d(e_d G) \to G$ of `boundedRankAdjunction 𝔽 d` is a monomorphism in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
theorem mono_boundedRankAdjunction_counit_app (d : ℕ)
    (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{max w u}) :
    Mono ((boundedRankAdjunction.{w, u} 𝔽 d).counit.app G) :=
  inferInstance

/-- `[Nontrivial]` non-tautology witness: at $d = 0$, the counit of `boundedRankAdjunction 𝔽 0` on
the representable profinite presheaf of the nontrivial line $\mathbb{F}^1$ is a strict monomorphism
(not an isomorphism). -/
theorem not_isIso_boundedRankAdjunction_counit_zero_fgModuleFin_one :
    ¬ IsIso ((boundedRankAdjunction.{u, u} 𝔽 0).counit.app
      (fgModuleRepresentableProfinitePresheaf 𝔽 (fgModuleFin 𝔽 1))) := by
  let L := fgModuleFin 𝔽 1
  let G := fgModuleRepresentableProfinitePresheaf 𝔽 L
  intro hiso
  have hsurj : Function.Surjective
      (((boundedRankAdjunction.{u, u} 𝔽 0).counit.app G).app (op L)) :=
    ((isIso_iff_bijective ((forget Profinite.{u}).map
      (((boundedRankAdjunction.{u, u} 𝔽 0).counit.app G).app (op L)))).mp inferInstance).2
  obtain ⟨q, hq⟩ := hsurj (𝟙 L : G.obj (op L))
  rcases Quotient.exists_rep q with ⟨⟨x, u⟩, rfl⟩
  let uHom : L ⟶ fgModuleFin 𝔽 0 := u
  let xHom : fgModuleFin 𝔽 0 ⟶ L := x
  have hGx : G.map uHom.op x = (𝟙 L : G.obj (op L)) := by
    simpa only [boundedRankAdjunction_counit, boundedRankAdjunctionCounit_app,
      boundedRankAdjunctionCounitObj_app] using
      (boundedRankCounitApp_mk 𝔽 0 G x uHom).symm.trans hq
  have heval : (uHom ≫ xHom : L ⟶ L) = 𝟙 L :=
    (fgModuleRepresentableProfinitePresheaf_map_apply 𝔽 L uHom x).symm.trans
      (congrArg (fun f : G.obj (op L) ↦ (f : L ⟶ L)) hGx)
  have hsub0 : Subsingleton (fgModuleFin 𝔽 0).obj :=
    Module.finrank_zero_iff.mp (finrank_fgModuleFin 𝔽 0)
  have hu0 : uHom = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun v ↦
    @Subsingleton.elim (fgModuleFin 𝔽 0).obj hsub0 _ _
  rw [hu0, Limits.zero_comp] at heval
  obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne L
  have hw₁ := ConcreteCategory.congr_hom heval.symm w₁
  have hw₂ := ConcreteCategory.congr_hom heval.symm w₂
  exact hw (hw₁.trans hw₂.symm)

end BoundedRankKeyMonomorphism

end CategoryTheory
