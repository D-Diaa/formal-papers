module

public import PaperLib.CategoryTheory.Functor.SubmoduleFunctor
public import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Analytic Functors, Filtered Colimit Characterizations, and Polynomial Functors

Building on `PaperLib.CategoryTheory.Functor.SubmoduleFunctor`, this module formalizes analytic
module-valued functors (`CategoryTheory.IsAnalyticFunctor`), proves their equivalence with directed
suprema and filtered colimits of finite-length submodule functors, establishes closure of analytic
functors under monomorphisms, epimorphisms, natural isomorphisms, binary biproducts, coproducts,
and arbitrary colimits, and defines shift/difference endofunctors and polynomial functors
(`CategoryTheory.differenceFunctor`, `CategoryTheory.vectorSpaceDifferenceFunctor`,
`CategoryTheory.IsPolynomialFunctor`) alongside the object property of analytic functors on
finite-dimensional vector spaces (`CategoryTheory.analyticFunctorProp`).

## Main declarations

- `CategoryTheory.FiniteLengthSubfunctor`, `CategoryTheory.finiteLengthSubfunctorDiagram`,
  `CategoryTheory.finiteLengthSubfunctorCocone`: the upward-directed filtered poset of
  finite-length submodule functors of `F : C ⥤ ModuleCat R`, its canonical diagram, and its
  inclusion cocone with vertex `F`.
- `CategoryTheory.IsAnalyticFunctor`, `CategoryTheory.isAnalyticFunctor_iff_iSup_eq_top`,
  `CategoryTheory.IsAnalyticFunctor.colimitIsColimit`,
  `CategoryTheory.isAnalyticFunctor_iff_nonempty_isColimit`,
  `CategoryTheory.isAnalyticFunctor_tfae`: pointwise definition of analytic functors and three-way
  equivalence with directed suprema and filtered colimits of finite-length submodule functors.
- `CategoryTheory.IsFiniteLengthFunctor.isAnalyticFunctor`,
  `CategoryTheory.IsAnalyticFunctor.of_mono`, `CategoryTheory.IsAnalyticFunctor.of_epi`,
  `CategoryTheory.IsAnalyticFunctor.of_iso`, `CategoryTheory.IsAnalyticFunctor.colimit`,
  `CategoryTheory.IsAnalyticFunctor.coprod`, `CategoryTheory.IsAnalyticFunctor.biprod`,
  `CategoryTheory.IsAnalyticFunctor.sigma`: analyticity of finite-length functors and closure under
  subobjects, quotients, isomorphisms, colimits, biproducts, and coproducts.
- `CategoryTheory.differenceKernelSubmodule`, `CategoryTheory.differenceFunctor`,
  `CategoryTheory.vectorSpaceDifferenceFunctor`, `CategoryTheory.IsPolynomialFunctor`,
  `CategoryTheory.analyticFunctorProp`: difference endofunctors $\Delta_U$, polynomial functors of
  bounded degree on `FGModuleCat 𝔽`, and the analytic-functor object property
  $\mathcal{F}_\omega(\mathbb{F})$.
-/

@[expose] public section

section FiniteLengthSubfunctorDiagram

open CategoryTheory Limits

/- Universe variables `w`, `u`, `v₁`, `u₁` decouple the module universe `w`, coefficient ring
universe `u`, and index category universes `v₁`, `u₁`. -/
universe w u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]

/-- Poset of submodule functors $S \le F$ whose underlying functor has finite length. -/
def FiniteLengthSubfunctor (F : C ⥤ ModuleCat.{w} R) : Type (max u₁ w) :=
  { S : SubmoduleFunctor F // IsFiniteLengthFunctor S.toFunctor }

/-- Definitional unfolding of `FiniteLengthSubfunctor`. -/
lemma finiteLengthSubfunctor_def (F : C ⥤ ModuleCat.{w} R) :
    FiniteLengthSubfunctor F =
      { S : SubmoduleFunctor F // IsFiniteLengthFunctor S.toFunctor } := rfl

namespace FiniteLengthSubfunctor

variable {F : C ⥤ ModuleCat.{w} R}

/-- Underlying `SubmoduleFunctor F` of a finite-length submodule functor. -/
def val (S : FiniteLengthSubfunctor F) : SubmoduleFunctor F := S.1

/-- Definitional unfolding of `FiniteLengthSubfunctor.val`. -/
lemma val_def (S : FiniteLengthSubfunctor F) : S.val = S.1 := rfl

/-- The underlying functor of `S.val` has finite length. -/
lemma isFiniteLength (S : FiniteLengthSubfunctor F) :
    IsFiniteLengthFunctor S.val.toFunctor := S.2

/-- Construct a `FiniteLengthSubfunctor F` from a `SubmoduleFunctor F` and its finite-length
proof. -/
def mk (S : SubmoduleFunctor F) (hS : IsFiniteLengthFunctor S.toFunctor) :
    FiniteLengthSubfunctor F := ⟨S, hS⟩

/-- Definitional unfolding of `FiniteLengthSubfunctor.mk`. -/
lemma mk_def (S : SubmoduleFunctor F) (hS : IsFiniteLengthFunctor S.toFunctor) :
    mk S hS = ⟨S, hS⟩ := rfl

/-- The underlying submodule functor of `FiniteLengthSubfunctor.mk S hS` is `S`. -/
@[simp, grind =]
lemma mk_val (S : SubmoduleFunctor F) (hS : IsFiniteLengthFunctor S.toFunctor) :
    (mk S hS).val = S := rfl

/-- Two finite-length submodule functors are equal if and only if their underlying submodule
functors coincide. -/
@[ext]
lemma ext {S T : FiniteLengthSubfunctor F} (h : S.val = T.val) : S = T :=
  Subtype.ext h

/-- Induced partial order on `FiniteLengthSubfunctor F`. -/
instance instPartialOrder : PartialOrder (FiniteLengthSubfunctor F) :=
  PartialOrder.lift val fun _ _ ↦ ext

/-- Order comparison on `FiniteLengthSubfunctor F` is inclusion of underlying submodule functors. -/
lemma le_iff {S T : FiniteLengthSubfunctor F} : S ≤ T ↔ S.val ≤ T.val := Iff.rfl

/-- Upper semilattice structure on `FiniteLengthSubfunctor F` via binary submodule-functor
joins. -/
instance instSemilatticeSup : SemilatticeSup (FiniteLengthSubfunctor F) where
  sup S T := mk (S.val ⊔ T.val)
    (SubmoduleFunctor.isFiniteLengthFunctor_sup S.isFiniteLength T.isFiniteLength)
  le_sup_left _ _ := by rw [le_iff, mk_val]; exact le_sup_left
  le_sup_right _ _ := by rw [le_iff, mk_val]; exact le_sup_right
  sup_le _ _ _ h₁ h₂ := by rw [le_iff, mk_val]; exact sup_le h₁ h₂

/-- Bottom element $\bot$ of `FiniteLengthSubfunctor F`. -/
instance instOrderBot : OrderBot (FiniteLengthSubfunctor F) where
  bot := mk ⊥ (SubmoduleFunctor.isFiniteLengthFunctor_bot F)
  bot_le _ := by rw [le_iff, mk_val]; exact bot_le

/-- `FiniteLengthSubfunctor F` is inhabited by $\bot$. -/
instance instInhabited : Inhabited (FiniteLengthSubfunctor F) := ⟨⊥⟩

/-- The underlying submodule functor of $\bot : \mathrm{FiniteLengthSubfunctor}\,F$ is $\bot$. -/
@[simp, grind =]
lemma val_bot : (⊥ : FiniteLengthSubfunctor F).val = ⊥ := rfl

/-- The underlying submodule functor of a join in `FiniteLengthSubfunctor F` is the join of
underlying submodule functors. -/
@[simp, grind =]
lemma val_sup (S T : FiniteLengthSubfunctor F) : (S ⊔ T).val = S.val ⊔ T.val := rfl

/-- The family of finite-length submodule functors of $F$ is upward-directed in
`SubmoduleFunctor F`. -/
lemma directed_val : Directed (· ≤ ·) (fun S : FiniteLengthSubfunctor F ↦ S.val) :=
  fun S T ↦ ⟨S ⊔ T, le_iff.mp (le_sup_left : S ≤ S ⊔ T), le_iff.mp (le_sup_right : T ≤ S ⊔ T)⟩

/-- `FiniteLengthSubfunctor F` is a filtered poset category. -/
instance instIsFiltered : IsFiltered (FiniteLengthSubfunctor F) := inferInstance

end FiniteLengthSubfunctor

/-- Canonical diagram of finite-length submodule functors
`FiniteLengthSubfunctor F ⥤ (C ⥤ ModuleCat R)`. -/
def finiteLengthSubfunctorDiagram (F : C ⥤ ModuleCat.{w} R) :
    FiniteLengthSubfunctor F ⥤ (C ⥤ ModuleCat.{w} R) where
  obj S := S.val.toFunctor
  map h := SubmoduleFunctor.homOfLE (FiniteLengthSubfunctor.le_iff.mp (leOfHom h))
  map_id S :=
    (cancel_mono S.val.ι).mp <| by
      rw [Category.id_comp, SubmoduleFunctor.homOfLE_comp_ι]
  map_comp {_ _ W} _ _ :=
    (cancel_mono W.val.ι).mp <| by
      rw [Category.assoc, SubmoduleFunctor.homOfLE_comp_ι, SubmoduleFunctor.homOfLE_comp_ι,
        SubmoduleFunctor.homOfLE_comp_ι]

/-- Definitional unfolding of `finiteLengthSubfunctorDiagram`. -/
lemma finiteLengthSubfunctorDiagram_def (F : C ⥤ ModuleCat.{w} R) :
    finiteLengthSubfunctorDiagram F =
      { obj := fun S ↦ S.val.toFunctor
        map := fun h ↦ SubmoduleFunctor.homOfLE (FiniteLengthSubfunctor.le_iff.mp (leOfHom h))
        map_id := (finiteLengthSubfunctorDiagram F).map_id
        map_comp := (finiteLengthSubfunctorDiagram F).map_comp } := rfl

/-- Object evaluation of `finiteLengthSubfunctorDiagram F` at a finite-length subfunctor `S`. -/
@[simp, grind =]
lemma finiteLengthSubfunctorDiagram_obj (F : C ⥤ ModuleCat.{w} R)
    (S : FiniteLengthSubfunctor F) :
    (finiteLengthSubfunctorDiagram F).obj S = S.val.toFunctor := rfl

/-- Morphism evaluation of `finiteLengthSubfunctorDiagram F` along an inclusion `S ⟶ T`. -/
@[simp, grind =]
lemma finiteLengthSubfunctorDiagram_map (F : C ⥤ ModuleCat.{w} R)
    {S T : FiniteLengthSubfunctor F} (h : S ⟶ T) :
    (finiteLengthSubfunctorDiagram F).map h =
      SubmoduleFunctor.homOfLE (FiniteLengthSubfunctor.le_iff.mp (leOfHom h)) := rfl

/-- Canonical cocone with vertex $F$ over `finiteLengthSubfunctorDiagram F`. -/
def finiteLengthSubfunctorCocone (F : C ⥤ ModuleCat.{w} R) :
    Cocone (finiteLengthSubfunctorDiagram F) where
  pt := F
  ι :=
    { app := fun S ↦ S.val.ι
      naturality := fun _ _ h ↦
        (SubmoduleFunctor.homOfLE_comp_ι (FiniteLengthSubfunctor.le_iff.mp (leOfHom h))).trans
          (Category.comp_id _).symm }

/-- Definitional unfolding of `finiteLengthSubfunctorCocone`. -/
lemma finiteLengthSubfunctorCocone_def (F : C ⥤ ModuleCat.{w} R) :
    finiteLengthSubfunctorCocone F =
      { pt := F, ι := (finiteLengthSubfunctorCocone F).ι } := rfl

/-- The vertex of `finiteLengthSubfunctorCocone F` is `F`. -/
@[simp, grind =]
lemma finiteLengthSubfunctorCocone_pt (F : C ⥤ ModuleCat.{w} R) :
    (finiteLengthSubfunctorCocone F).pt = F := rfl

/-- The cocone leg of `finiteLengthSubfunctorCocone F` at `S` is the inclusion `S.val.ι`. -/
@[simp, grind =]
lemma finiteLengthSubfunctorCocone_ι_app (F : C ⥤ ModuleCat.{w} R)
    (S : FiniteLengthSubfunctor F) :
    (finiteLengthSubfunctorCocone F).ι.app S = S.val.ι := rfl

end CategoryTheory

end FiniteLengthSubfunctorDiagram

section AnalyticFunctorColimit

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]

/-- A functor $F : \mathcal{C} \to \mathrm{Mod}\text{-}R$ is analytic if every element
$x \in F(V)$ lies in some finite-length submodule functor $S \le F$. -/
def IsAnalyticFunctor (F : C ⥤ ModuleCat.{w} R) : Prop :=
  ∀ (V : C) (x : F.obj V), ∃ S : SubmoduleFunctor F,
    IsFiniteLengthFunctor S.toFunctor ∧ x ∈ S.obj V

/-- Definitional unfolding of `IsAnalyticFunctor`. -/
lemma isAnalyticFunctor_def (F : C ⥤ ModuleCat.{w} R) :
    IsAnalyticFunctor F =
      (∀ (V : C) (x : F.obj V), ∃ S : SubmoduleFunctor F,
        IsFiniteLengthFunctor S.toFunctor ∧ x ∈ S.obj V) := rfl

/-- Equivalence unfolding `IsAnalyticFunctor F` into pointwise membership in a finite-length
submodule functor. -/
@[grind =]
lemma isAnalyticFunctor_iff (F : C ⥤ ModuleCat.{w} R) :
    IsAnalyticFunctor F ↔
      ∀ (V : C) (x : F.obj V), ∃ S : SubmoduleFunctor F,
        IsFiniteLengthFunctor S.toFunctor ∧ x ∈ S.obj V := Iff.rfl

/-- Every cyclic submodule functor generated by a single element inside an analytic functor has
finite length. -/
lemma IsAnalyticFunctor.isFiniteLengthFunctor_span {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (V : C) (x : F.obj V) :
    IsFiniteLengthFunctor (SubmoduleFunctor.span V x).toFunctor := by
  obtain ⟨S, hS, hx⟩ := hF V x
  have hle : SubmoduleFunctor.span V x ≤ S := (SubmoduleFunctor.span_le_iff V x S).mpr hx
  exact hS.of_mono (SubmoduleFunctor.homOfLE hle)

/-- Canonical cyclic finite-length submodule functor generated by $x \in F(V)$ inside an analytic
functor $F$. -/
def IsAnalyticFunctor.spanFiniteLength {F : C ⥤ ModuleCat.{w} R} (hF : IsAnalyticFunctor F)
    (V : C) (x : F.obj V) : FiniteLengthSubfunctor F :=
  FiniteLengthSubfunctor.mk (SubmoduleFunctor.span V x) (hF.isFiniteLengthFunctor_span V x)

/-- Definitional unfolding of `IsAnalyticFunctor.spanFiniteLength`. -/
lemma IsAnalyticFunctor.spanFiniteLength_def {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (V : C) (x : F.obj V) :
    hF.spanFiniteLength V x =
      FiniteLengthSubfunctor.mk (SubmoduleFunctor.span V x)
        (hF.isFiniteLengthFunctor_span V x) := rfl

/-- The underlying submodule functor of `hF.spanFiniteLength V x` is `SubmoduleFunctor.span V x`. -/
@[simp, grind =]
lemma IsAnalyticFunctor.val_spanFiniteLength {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (V : C) (x : F.obj V) :
    (hF.spanFiniteLength V x).val = SubmoduleFunctor.span V x := rfl

/-- `IsAnalyticFunctor F` holds if and only if the supremum of all finite-length submodule functors
of $F$ equals $\top$. -/
theorem isAnalyticFunctor_iff_iSup_eq_top (F : C ⥤ ModuleCat.{w} R) :
    IsAnalyticFunctor F ↔ (⨆ S : FiniteLengthSubfunctor F, S.val) = ⊤ := by
  refine ⟨fun hF ↦ ?_, fun htop V x ↦ ?_⟩
  · ext V z
    rw [SubmoduleFunctor.iSup_obj, SubmoduleFunctor.top_obj]
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨S, hS, hz⟩ := hF V z
    exact Submodule.mem_iSup_of_mem (FiniteLengthSubfunctor.mk S hS) hz
  · have hx : x ∈ (⨆ S : FiniteLengthSubfunctor F, S.val.obj V) := by
      rw [← SubmoduleFunctor.iSup_obj, htop, SubmoduleFunctor.top_obj]
      exact Submodule.mem_top
    have hdirV : Directed (· ≤ ·) (fun S : FiniteLengthSubfunctor F ↦ S.val.obj V) :=
      fun S T ↦ ⟨S ⊔ T,
        SubmoduleFunctor.le_iff.mp
          (FiniteLengthSubfunctor.le_iff.mp (le_sup_left : S ≤ S ⊔ T)) V,
        SubmoduleFunctor.le_iff.mp
          (FiniteLengthSubfunctor.le_iff.mp (le_sup_right : T ≤ S ⊔ T)) V⟩
    rw [Submodule.mem_iSup_of_directed _ hdirV] at hx
    obtain ⟨S, hxS⟩ := hx
    exact ⟨S.val, S.isFiniteLength, hxS⟩

private lemma spanFiniteLength_cocone_eq {F : C ⥤ ModuleCat.{w} R} (hF : IsAnalyticFunctor F)
    (c : Cocone (finiteLengthSubfunctorDiagram F)) {V : C} {x : F.obj V}
    (S : FiniteLengthSubfunctor F) (hx : x ∈ S.val.obj V) :
    (c.ι.app (hF.spanFiniteLength V x)).app V
        (⟨x, SubmoduleFunctor.mem_span_self V x⟩ :
          (hF.spanFiniteLength V x).val.toFunctor.obj V) =
      (c.ι.app S).app V (⟨x, hx⟩ : S.val.toFunctor.obj V) := by
  have hle : hF.spanFiniteLength V x ≤ S :=
    FiniteLengthSubfunctor.le_iff.mpr ((SubmoduleFunctor.span_le_iff V x S.val).mpr hx)
  let u0 : (hF.spanFiniteLength V x).val.toFunctor.obj V :=
    ⟨x, SubmoduleFunctor.mem_span_self V x⟩
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (homOfLE hle)) V) u0
  simp only [finiteLengthSubfunctorDiagram_obj, finiteLengthSubfunctorDiagram_map] at hw
  exact hw.symm

/-- Canonical induced morphism $F \to c.\mathrm{pt}$ out of an analytic functor $F$ for any cocone
$c$ over `finiteLengthSubfunctorDiagram F`, evaluating at $x \in F(V)$ via the cyclic finite-length
submodule functor generated by $x$. -/
noncomputable def IsAnalyticFunctor.colimitDesc {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (c : Cocone (finiteLengthSubfunctorDiagram F)) : F ⟶ c.pt where
  app V := ModuleCat.ofHom
    { toFun := fun (x : F.obj V) ↦ (c.ι.app (hF.spanFiniteLength V x)).app V
        (⟨x, SubmoduleFunctor.mem_span_self V x⟩ :
          (hF.spanFiniteLength V x).val.toFunctor.obj V)
      map_add' := fun x y ↦ by
        let S : FiniteLengthSubfunctor F :=
          hF.spanFiniteLength V x ⊔ hF.spanFiniteLength V y
        have hx : x ∈ S.val.obj V :=
          SubmoduleFunctor.le_iff.mp
            (FiniteLengthSubfunctor.le_iff.mp (le_sup_left : hF.spanFiniteLength V x ≤ S)) V
            (SubmoduleFunctor.mem_span_self V x)
        have hy : y ∈ S.val.obj V :=
          SubmoduleFunctor.le_iff.mp
            (FiniteLengthSubfunctor.le_iff.mp (le_sup_right : hF.spanFiniteLength V y ≤ S)) V
            (SubmoduleFunctor.mem_span_self V y)
        have hxy : x + y ∈ S.val.obj V := (S.val.obj V).add_mem hx hy
        let ux : S.val.toFunctor.obj V := ⟨x, hx⟩
        let uy : S.val.toFunctor.obj V := ⟨y, hy⟩
        rw [spanFiniteLength_cocone_eq hF c S hxy, spanFiniteLength_cocone_eq hF c S hx,
          spanFiniteLength_cocone_eq hF c S hy]
        exact (((c.ι.app S).app V).hom.map_add ux uy)
      map_smul' := fun r x ↦ by
        let S : FiniteLengthSubfunctor F := hF.spanFiniteLength V x
        have hx : x ∈ S.val.obj V := SubmoduleFunctor.mem_span_self V x
        have hrx : r • x ∈ S.val.obj V := (S.val.obj V).smul_mem r hx
        let ux : S.val.toFunctor.obj V := ⟨x, hx⟩
        rw [spanFiniteLength_cocone_eq hF c S hrx, spanFiniteLength_cocone_eq hF c S hx,
          RingHom.id_apply]
        exact (((c.ι.app S).app V).hom.map_smul r ux) }
  naturality {U V} f := by
    ext (x : F.obj U)
    let S : FiniteLengthSubfunctor F := hF.spanFiniteLength U x
    have hx : x ∈ S.val.obj U := SubmoduleFunctor.mem_span_self U x
    have hfx : F.map f x ∈ S.val.obj V := S.val.map_mem f hx
    let ux : S.val.toFunctor.obj U := ⟨x, hx⟩
    have hnat := ConcreteCategory.congr_hom ((c.ι.app S).naturality f) ux
    simp only [finiteLengthSubfunctorDiagram_obj] at hnat
    exact (spanFiniteLength_cocone_eq hF c S hfx).trans hnat

/-- Definitional unfolding of `IsAnalyticFunctor.colimitDesc`. -/
lemma IsAnalyticFunctor.colimitDesc_def {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (c : Cocone (finiteLengthSubfunctorDiagram F)) :
    hF.colimitDesc c =
      { app := fun V ↦ ModuleCat.ofHom
          { toFun := fun (x : F.obj V) ↦ (c.ι.app (hF.spanFiniteLength V x)).app V
              (⟨x, SubmoduleFunctor.mem_span_self V x⟩ :
                (hF.spanFiniteLength V x).val.toFunctor.obj V)
            map_add' := ((hF.colimitDesc c).app V).hom.map_add'
            map_smul' := ((hF.colimitDesc c).app V).hom.map_smul' }
        naturality := (hF.colimitDesc c).naturality } := rfl

/-- Evaluating `hF.colimitDesc c` at an element `x : F.obj V` applies the cocone leg for the
cyclic finite-length subfunctor generated by `x`. -/
@[simp, grind =]
lemma IsAnalyticFunctor.colimitDesc_app_apply {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (c : Cocone (finiteLengthSubfunctorDiagram F))
    (V : C) (x : F.obj V) :
    (hF.colimitDesc c).app V x =
      (c.ι.app (hF.spanFiniteLength V x)).app V
        (⟨x, SubmoduleFunctor.mem_span_self V x⟩ :
          (hF.spanFiniteLength V x).val.toFunctor.obj V) := rfl

/-- For an analytic functor $F$, `finiteLengthSubfunctorCocone F` is a colimit cocone exhibiting
$F$ as the filtered colimit of its finite-length submodule functors. -/
noncomputable def IsAnalyticFunctor.colimitIsColimit {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) : IsColimit (finiteLengthSubfunctorCocone F) where
  desc c := hF.colimitDesc c
  fac c S := by
    ext V x
    exact spanFiniteLength_cocone_eq hF c S x.2
  uniq c m hm := by
    ext V (x : F.obj V)
    let S : FiniteLengthSubfunctor F := hF.spanFiniteLength V x
    let u0 : S.val.toFunctor.obj V := ⟨x, SubmoduleFunctor.mem_span_self V x⟩
    have hmS := ConcreteCategory.congr_hom (NatTrans.congr_app (hm S) V) u0
    have hlhs : ((finiteLengthSubfunctorCocone F).ι.app S ≫ m).app V u0 = m.app V x := rfl
    exact hlhs.symm.trans hmS

/-- Definitional unfolding of `IsAnalyticFunctor.colimitIsColimit`. -/
lemma IsAnalyticFunctor.colimitIsColimit_def {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) :
    hF.colimitIsColimit =
      { desc := fun c ↦ hF.colimitDesc c
        fac := hF.colimitIsColimit.fac
        uniq := hF.colimitIsColimit.uniq } := rfl

/-- The descent map of `hF.colimitIsColimit` on a cocone `c` is `hF.colimitDesc c`. -/
@[simp, grind =]
lemma IsAnalyticFunctor.colimitIsColimit_desc {F : C ⥤ ModuleCat.{w} R}
    (hF : IsAnalyticFunctor F) (c : Cocone (finiteLengthSubfunctorDiagram F)) :
    hF.colimitIsColimit.desc c = hF.colimitDesc c := rfl

/-- `IsAnalyticFunctor F` holds if and only if `finiteLengthSubfunctorCocone F` is a colimit
cocone in `C ⥤ ModuleCat R`. -/
theorem isAnalyticFunctor_iff_nonempty_isColimit (F : C ⥤ ModuleCat.{w} R) :
    IsAnalyticFunctor F ↔ Nonempty (IsColimit (finiteLengthSubfunctorCocone F)) := by
  refine ⟨fun hF ↦ ⟨hF.colimitIsColimit⟩, fun ⟨hc⟩ ↦ ?_⟩
  rw [isAnalyticFunctor_iff_iSup_eq_top]
  refine SubmoduleFunctor.eq_top_of_mkQ_eq_zero (hc.hom_ext fun S ↦ ?_)
  change S.val.ι ≫ (⨆ T : FiniteLengthSubfunctor F, T.val).mkQ = S.val.ι ≫ 0
  have hle : S.val ≤ ⨆ T : FiniteLengthSubfunctor F, T.val :=
    le_iSup (fun T : FiniteLengthSubfunctor F ↦ T.val) S
  rw [comp_zero, ← SubmoduleFunctor.homOfLE_comp_ι hle, Category.assoc,
    SubmoduleFunctor.ι_comp_mkQ, comp_zero]

/-- Three-way equivalence characterizing analytic functors via pointwise finite-length membership,
supremum of finite-length submodule functors, and filtered colimits. -/
theorem isAnalyticFunctor_tfae (F : C ⥤ ModuleCat.{w} R) :
    List.TFAE [IsAnalyticFunctor F,
      (⨆ S : FiniteLengthSubfunctor F, S.val) = ⊤,
      Nonempty (IsColimit (finiteLengthSubfunctorCocone F))] := by
  tfae_have 1 ↔ 2 := isAnalyticFunctor_iff_iSup_eq_top F
  tfae_have 1 ↔ 3 := isAnalyticFunctor_iff_nonempty_isColimit F
  tfae_finish

end CategoryTheory

end AnalyticFunctorColimit

section AnalyticFunctorClosure

open CategoryTheory Limits

/- Universe `w'` allows arbitrary indexing categories `J : Type w'` `[Category.{v'} J]` for
colimits and coproducts. -/
universe v' w' w u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]

/-- Every finite-length functor is analytic. -/
theorem IsFiniteLengthFunctor.isAnalyticFunctor {F : C ⥤ ModuleCat.{w} R}
    (hF : IsFiniteLengthFunctor F) : IsAnalyticFunctor F :=
  fun _ _ ↦ ⟨⊤, hF.of_iso (asIso (⊤ : SubmoduleFunctor F).ι).symm, by simp⟩

/-- Analytic functors are closed under subobjects / monomorphisms. -/
theorem IsAnalyticFunctor.of_mono {F₁ F₂ : C ⥤ ModuleCat.{w} R} (i : F₁ ⟶ F₂) [Mono i]
    (hF₂ : IsAnalyticFunctor F₂) : IsAnalyticFunctor F₁ := by
  intro V x
  obtain ⟨T, hT, hix⟩ := hF₂ V (i.app V x)
  refine ⟨SubmoduleFunctor.comap i T, hT.of_mono (SubmoduleFunctor.comapHom i T), ?_⟩
  rw [SubmoduleFunctor.comap_obj, Submodule.mem_comap]
  exact hix

/-- Analytic functors are closed under quotients / epimorphisms. -/
theorem IsAnalyticFunctor.of_epi {F₁ F₂ : C ⥤ ModuleCat.{w} R} (q : F₁ ⟶ F₂) [Epi q]
    (hF₁ : IsAnalyticFunctor F₁) : IsAnalyticFunctor F₂ := by
  intro V y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (q.app V)).mp inferInstance y
  obtain ⟨S, hS, hx⟩ := hF₁ V x
  refine ⟨SubmoduleFunctor.image q S, hS.of_epi (SubmoduleFunctor.imageHom q S), ?_⟩
  rw [SubmoduleFunctor.image_obj]
  exact Submodule.mem_map_of_mem hx

/-- Analytic functors are closed under natural isomorphisms. -/
lemma IsAnalyticFunctor.of_iso {F₁ F₂ : C ⥤ ModuleCat.{w} R} (e : F₁ ≅ F₂)
    (hF₁ : IsAnalyticFunctor F₁) : IsAnalyticFunctor F₂ :=
  hF₁.of_mono e.inv

/-- `IsAnalyticFunctor` is invariant under natural isomorphism. -/
lemma isAnalyticFunctor_iff_of_iso {F₁ F₂ : C ⥤ ModuleCat.{w} R} (e : F₁ ≅ F₂) :
    IsAnalyticFunctor F₁ ↔ IsAnalyticFunctor F₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Analytic functors are closed under arbitrary colimits that exist in `C ⥤ ModuleCat R`. -/
theorem IsAnalyticFunctor.colimit {J : Type w'} [Category.{v'} J]
    {K : J ⥤ (C ⥤ ModuleCat.{w} R)} [HasColimit K]
    (hK : ∀ j : J, IsAnalyticFunctor (K.obj j)) :
    IsAnalyticFunctor (Limits.colimit K) := by
  rw [isAnalyticFunctor_iff_iSup_eq_top]
  refine SubmoduleFunctor.eq_top_of_mkQ_eq_zero (Limits.colimit.hom_ext fun j ↦ ?_)
  rw [comp_zero]
  ext V x
  obtain ⟨S, hS, hx⟩ := hK j V x
  let T : FiniteLengthSubfunctor (Limits.colimit K) :=
    FiniteLengthSubfunctor.mk (SubmoduleFunctor.image (Limits.colimit.ι K j) S)
      (hS.of_epi (SubmoduleFunctor.imageHom (Limits.colimit.ι K j) S))
  have hmem : (Limits.colimit.ι K j).app V x ∈
      (⨆ A : FiniteLengthSubfunctor (Limits.colimit K), A.val).obj V := by
    refine SubmoduleFunctor.le_iff.mp
      (le_iSup (fun A : FiniteLengthSubfunctor (Limits.colimit K) ↦ A.val) T) V ?_
    rw [FiniteLengthSubfunctor.mk_val, SubmoduleFunctor.image_obj]
    exact Submodule.mem_map_of_mem hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- Analytic functors are closed under binary coproducts. -/
theorem IsAnalyticFunctor.coprod {F₁ F₂ : C ⥤ ModuleCat.{w} R}
    (h₁ : IsAnalyticFunctor F₁) (h₂ : IsAnalyticFunctor F₂) :
    IsAnalyticFunctor (F₁ ⨿ F₂) :=
  IsAnalyticFunctor.colimit fun | ⟨WalkingPair.left⟩ => h₁ | ⟨WalkingPair.right⟩ => h₂

/-- Analytic functors are closed under binary biproducts. -/
theorem IsAnalyticFunctor.biprod {F₁ F₂ : C ⥤ ModuleCat.{w} R}
    (h₁ : IsAnalyticFunctor F₁) (h₂ : IsAnalyticFunctor F₂) :
    IsAnalyticFunctor (F₁ ⊞ F₂) :=
  (h₁.coprod h₂).of_iso (Limits.biprod.isoCoprod F₁ F₂).symm

/-- Analytic functors are closed under arbitrary indexed coproducts. -/
theorem IsAnalyticFunctor.sigma {J : Type w'} {f : J → (C ⥤ ModuleCat.{w} R)}
    [HasCoproduct f] (hf : ∀ j : J, IsAnalyticFunctor (f j)) :
    IsAnalyticFunctor (∐ f) :=
  IsAnalyticFunctor.colimit fun ⟨j⟩ ↦ hf j

end CategoryTheory

end AnalyticFunctorClosure

section DifferenceFunctor

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

variable (C : Type u₁) [Category.{v₁} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  (R : Type u) [Ring R] (U : C)

/-- Kernel submodule of $F(\mathrm{fst}) : F(V \oplus U) \to F(V)$ defining the $U$-difference
functor at $V$. -/
noncomputable def differenceKernelSubmodule (F : C ⥤ ModuleCat.{w} R) (V : C) :
    Submodule R (F.obj (V ⊞ U)) :=
  LinearMap.ker (F.map (biprod.fst : V ⊞ U ⟶ V)).hom

/-- Definitional unfolding of `differenceKernelSubmodule`. -/
lemma differenceKernelSubmodule_def (F : C ⥤ ModuleCat.{w} R) (V : C) :
    differenceKernelSubmodule C R U F V =
      LinearMap.ker (F.map (biprod.fst : V ⊞ U ⟶ V)).hom := rfl

/-- Membership in `differenceKernelSubmodule C R U F V` is vanishing under `F.map biprod.fst`. -/
@[simp, grind =]
lemma mem_differenceKernelSubmodule_iff (F : C ⥤ ModuleCat.{w} R) (V : C)
    (x : F.obj (V ⊞ U)) :
    x ∈ differenceKernelSubmodule C R U F V ↔
      F.map (biprod.fst : V ⊞ U ⟶ V) x = 0 := Iff.rfl

/-- Functorial action of $F(g \oplus \mathrm{id}_U)$ preserves `differenceKernelSubmodule`. -/
lemma map_mem_differenceKernelSubmodule (F : C ⥤ ModuleCat.{w} R) {V₁ V₂ : C}
    (g : V₁ ⟶ V₂) {x : F.obj (V₁ ⊞ U)} (hx : x ∈ differenceKernelSubmodule C R U F V₁) :
    F.map (biprod.map g (𝟙 U)) x ∈ differenceKernelSubmodule C R U F V₂ := by
  rw [mem_differenceKernelSubmodule_iff] at hx ⊢
  have hcomm : biprod.map g (𝟙 U) ≫ (biprod.fst : V₂ ⊞ U ⟶ V₂) =
      (biprod.fst : V₁ ⊞ U ⟶ V₁) ≫ g := biprod.map_fst g (𝟙 U)
  have happ := ConcreteCategory.congr_hom (F.map_comp (biprod.map g (𝟙 U)) biprod.fst).symm x
  rw [hcomm] at happ
  have happ₂ := ConcreteCategory.congr_hom (F.map_comp (biprod.fst : V₁ ⊞ U ⟶ V₁) g) x
  simp only [ModuleCat.comp_apply] at happ happ₂
  rw [happ, happ₂, hx, map_zero]

/-- Natural transformations $\eta : F_1 \to F_2$ preserve `differenceKernelSubmodule` at
$V \oplus U$. -/
lemma map_mem_differenceKernelSubmodule_nat {F₁ F₂ : C ⥤ ModuleCat.{w} R} (η : F₁ ⟶ F₂) (V : C)
    {x : F₁.obj (V ⊞ U)} (hx : x ∈ differenceKernelSubmodule C R U F₁ V) :
    η.app (V ⊞ U) x ∈ differenceKernelSubmodule C R U F₂ V := by
  rw [mem_differenceKernelSubmodule_iff] at hx ⊢
  have hnat := ConcreteCategory.congr_hom (η.naturality (biprod.fst : V ⊞ U ⟶ V)) x
  simp only [ModuleCat.comp_apply] at hnat
  rw [← hnat, hx, map_zero]

/-- The $U$-difference endofunctor $\Delta_U$ on `C ⥤ ModuleCat R` sending $F$ to
$V \mapsto \ker(F(\mathrm{fst}) : F(V \oplus U) \to F(V))$. -/
noncomputable def differenceFunctor : (C ⥤ ModuleCat.{w} R) ⥤ (C ⥤ ModuleCat.{w} R) where
  obj F :=
    { obj := fun V ↦ ModuleCat.of R (differenceKernelSubmodule C R U F V)
      map := fun {V₁ V₂} g ↦ ModuleCat.ofHom <|
        ((F.map (biprod.map g (𝟙 U))).hom.domRestrict
          (differenceKernelSubmodule C R U F V₁)).codRestrict
          (differenceKernelSubmodule C R U F V₂)
          fun x ↦ map_mem_differenceKernelSubmodule C R U F g x.2
      map_id := fun V ↦ by
        ext x
        change F.map (biprod.map (𝟙 V) (𝟙 U)) x.1 = x.1
        have hid : biprod.map (𝟙 V) (𝟙 U) = 𝟙 (V ⊞ U) := by ext <;> simp
        rw [hid]
        exact ConcreteCategory.congr_hom (F.map_id (V ⊞ U)) x.1
      map_comp := fun {V₁ V₂ V₃} g₁ g₂ ↦ by
        ext x
        change F.map (biprod.map (g₁ ≫ g₂) (𝟙 U)) x.1 =
          F.map (biprod.map g₂ (𝟙 U)) (F.map (biprod.map g₁ (𝟙 U)) x.1)
        have hcomp : biprod.map (g₁ ≫ g₂) (𝟙 U) =
            biprod.map g₁ (𝟙 U) ≫ biprod.map g₂ (𝟙 U) := by ext <;> simp
        rw [hcomp]
        exact ConcreteCategory.congr_hom
          (F.map_comp (biprod.map g₁ (𝟙 U)) (biprod.map g₂ (𝟙 U))) x.1 }
  map {F₁ F₂} η :=
    { app := fun V ↦ ModuleCat.ofHom <|
        ((η.app (V ⊞ U)).hom.domRestrict (differenceKernelSubmodule C R U F₁ V)).codRestrict
          (differenceKernelSubmodule C R U F₂ V)
          fun x ↦ map_mem_differenceKernelSubmodule_nat C R U η V x.2
      naturality := fun {V₁ V₂} g ↦ by
        ext x
        change η.app (V₂ ⊞ U) (F₁.map (biprod.map g (𝟙 U)) x.1) =
          F₂.map (biprod.map g (𝟙 U)) (η.app (V₁ ⊞ U) x.1)
        exact ConcreteCategory.congr_hom (η.naturality (biprod.map g (𝟙 U))) x.1 }
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- Definitional unfolding of `differenceFunctor`. -/
lemma differenceFunctor_def :
    (differenceFunctor C R U : (C ⥤ ModuleCat.{w} R) ⥤ (C ⥤ ModuleCat.{w} R)) =
      { obj := (differenceFunctor C R U).obj
        map := (differenceFunctor C R U).map
        map_id := (differenceFunctor C R U).map_id
        map_comp := (differenceFunctor C R U).map_comp } := rfl

/-- Evaluating `(differenceFunctor C R U).obj F` at `V` yields `differenceKernelSubmodule`. -/
@[simp, grind =]
lemma differenceFunctor_obj_obj (F : C ⥤ ModuleCat.{w} R) (V : C) :
    ((differenceFunctor C R U).obj F).obj V =
      ModuleCat.of R (differenceKernelSubmodule C R U F V) := rfl

/-- Morphism action of `(differenceFunctor C R U).obj F` along `g : V₁ ⟶ V₂`. -/
@[simp, grind =]
lemma differenceFunctor_obj_map (F : C ⥤ ModuleCat.{w} R) {V₁ V₂ : C} (g : V₁ ⟶ V₂) :
    ((differenceFunctor C R U).obj F).map g = ModuleCat.ofHom
      (((F.map (biprod.map g (𝟙 U))).hom.domRestrict
        (differenceKernelSubmodule C R U F V₁)).codRestrict
        (differenceKernelSubmodule C R U F V₂)
        fun x ↦ map_mem_differenceKernelSubmodule C R U F g x.2) := rfl

/-- Component at `V` of `(differenceFunctor C R U).map η`. -/
@[simp, grind =]
lemma differenceFunctor_map_app {F₁ F₂ : C ⥤ ModuleCat.{w} R} (η : F₁ ⟶ F₂) (V : C) :
    ((differenceFunctor C R U).map η).app V = ModuleCat.ofHom
      (((η.app (V ⊞ U)).hom.domRestrict (differenceKernelSubmodule C R U F₁ V)).codRestrict
        (differenceKernelSubmodule C R U F₂ V)
        fun x ↦ map_mem_differenceKernelSubmodule_nat C R U η V x.2) := rfl

/-- Applying `differenceFunctor C R U` to a zero functor yields a zero functor. -/
lemma isZero_differenceFunctor_obj_of_isZero {F : C ⥤ ModuleCat.{w} R} (hF : IsZero F) :
    IsZero ((differenceFunctor C R U).obj F) := by
  rw [Functor.isZero_iff]
  intro V
  rw [IsZero.iff_id_eq_zero]
  ext x
  have : Subsingleton (F.obj (V ⊞ U)) := ModuleCat.subsingleton_of_isZero (hF.obj (V ⊞ U))
  exact Subtype.ext (Subsingleton.elim x.1 0)

end CategoryTheory

end DifferenceFunctor

section PolynomialFunctor

open CategoryTheory Limits

universe w u

namespace CategoryTheory

variable (𝔽 : Type u) [Field 𝔽]

/-- Standard shift/difference endofunctor $\Delta := \Delta_{\mathbb{F}}$ on
`FGModuleCat 𝔽 ⥤ ModuleCat 𝔽`. -/
noncomputable def vectorSpaceDifferenceFunctor :
    (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) ⥤ (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) :=
  differenceFunctor (FGModuleCat.{u} 𝔽) 𝔽 (FGModuleCat.of 𝔽 𝔽)

/-- Definitional unfolding of `vectorSpaceDifferenceFunctor`. -/
lemma vectorSpaceDifferenceFunctor_def :
    (vectorSpaceDifferenceFunctor 𝔽 :
      (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) ⥤ (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽)) =
      differenceFunctor (FGModuleCat.{u} 𝔽) 𝔽 (FGModuleCat.of 𝔽 𝔽) := rfl

/-- Object evaluation of `vectorSpaceDifferenceFunctor 𝔽` agrees with `differenceFunctor` at
`FGModuleCat.of 𝔽 𝔽`. -/
@[simp, grind =]
lemma vectorSpaceDifferenceFunctor_obj (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) :
    (vectorSpaceDifferenceFunctor 𝔽).obj F =
      (differenceFunctor (FGModuleCat.{u} 𝔽) 𝔽 (FGModuleCat.of 𝔽 𝔽)).obj F := rfl

/-- Morphism evaluation of `vectorSpaceDifferenceFunctor 𝔽` agrees with `differenceFunctor` at
`FGModuleCat.of 𝔽 𝔽`. -/
@[simp, grind =]
lemma vectorSpaceDifferenceFunctor_map {F₁ F₂ : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽}
    (η : F₁ ⟶ F₂) :
    (vectorSpaceDifferenceFunctor 𝔽).map η =
      (differenceFunctor (FGModuleCat.{u} 𝔽) 𝔽 (FGModuleCat.of 𝔽 𝔽)).map η := rfl

variable {𝔽} in
/-- A functor $F : \mathrm{FGModuleCat}\,\mathbb{F} \to \mathrm{ModuleCat}\,\mathbb{F}$ is
polynomial of degree at most $d$ if $\Delta^{d + 1} F$ is a zero functor. -/
def IsPolynomialFunctor (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) (d : ℕ) : Prop :=
  IsZero ((vectorSpaceDifferenceFunctor 𝔽).obj^[d + 1] F)

variable {𝔽} in
/-- Definitional unfolding of `IsPolynomialFunctor`. -/
lemma isPolynomialFunctor_def (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) (d : ℕ) :
    IsPolynomialFunctor F d = IsZero ((vectorSpaceDifferenceFunctor 𝔽).obj^[d + 1] F) := rfl

variable {𝔽} in
/-- Equivalence unfolding `IsPolynomialFunctor F d` as vanishing of the `(d + 1)`-st iterate of
`vectorSpaceDifferenceFunctor 𝔽`. -/
@[simp, grind =]
lemma isPolynomialFunctor_iff (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) (d : ℕ) :
    IsPolynomialFunctor F d ↔ IsZero ((vectorSpaceDifferenceFunctor 𝔽).obj^[d + 1] F) :=
  Iff.rfl

variable {𝔽} in
/-- Objectwise characterization of `IsPolynomialFunctor`: $F$ is polynomial of degree at most $d$
if and only if $(\Delta^{d + 1} F)(V)$ is a zero module for every
$V \in \mathrm{FGModuleCat}\,\mathbb{F}$. -/
lemma isPolynomialFunctor_iff_forall_isZero_obj
    (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) (d : ℕ) :
    IsPolynomialFunctor F d ↔
      ∀ V : FGModuleCat.{u} 𝔽, IsZero (((vectorSpaceDifferenceFunctor 𝔽).obj^[d + 1] F).obj V) :=
  (isPolynomialFunctor_iff F d).trans (Functor.isZero_iff _)

variable {𝔽} in
/-- Polynomial degree is monotone: if $F$ has degree at most $d_1 \le d_2$, then $F$ has degree at
most $d_2$. -/
theorem IsPolynomialFunctor.mono {F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hF : IsPolynomialFunctor F d₁) : IsPolynomialFunctor F d₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [isPolynomialFunctor_iff] at ih ⊢
    have hstep : d₁ + (k + 1) + 1 = 1 + (d₁ + k + 1) := by omega
    rw [hstep, Function.iterate_add_apply, Function.iterate_one, vectorSpaceDifferenceFunctor_obj]
    exact isZero_differenceFunctor_obj_of_isZero _ _ _ ih

/-- Object property selecting analytic functors $\mathcal{F}_\omega(\mathbb{F})$ inside
`FGModuleCat 𝔽 ⥤ ModuleCat 𝔽`. -/
def analyticFunctorProp : ObjectProperty (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) :=
  IsAnalyticFunctor

/-- Definitional unfolding of `analyticFunctorProp`. -/
lemma analyticFunctorProp_def :
    (analyticFunctorProp 𝔽 : ObjectProperty (FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽)) =
      IsAnalyticFunctor := rfl

/-- Membership in `analyticFunctorProp 𝔽` is `IsAnalyticFunctor`. -/
@[simp, grind =]
lemma analyticFunctorProp_iff (F : FGModuleCat.{u} 𝔽 ⥤ ModuleCat.{w} 𝔽) :
    analyticFunctorProp 𝔽 F ↔ IsAnalyticFunctor F := Iff.rfl

end CategoryTheory

end PolynomialFunctor
