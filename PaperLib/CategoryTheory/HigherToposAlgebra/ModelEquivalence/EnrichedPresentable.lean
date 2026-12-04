module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedLimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedColimits
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.CellularClosure
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type

/-!
# Local Presentability, Filtered Colimits, and Free Two-Object Simplicial Categories

Building on the completeness (`EnrichedLimits`) and reflective levelwise nerve / cocompleteness
(`EnrichedColimits`) of the category `EnrichedCat.{u, u + 1, u} SSet.{u}` of small simplicially
enriched categories, this module establishes:

1. **Filtered colimits and accessibility**: explicit construction `filteredColimCat D` realizing
   `colimit (D ⋙ levelwiseNerve)` for every `u`-small filtered diagram `D`, yielding
   `PreservesColimitsOfShape J levelwiseNerve.{u}`,
   `PreservesFilteredColimitsOfSize.{u, u} levelwiseNerve.{u}`, and
   `levelwiseNerve.{u}.IsCardinalAccessible Cardinal.aleph0.{u}`.
2. **Local presentability and small object argument**: `IsCardinalLocallyPresentable` (at `ℵ₀`),
   `IsLocallyPresentable.{u} (EnrichedCat.{u, u + 1, u} SSet.{u})`, and
   `hasSmallObjectArgument_enrichedCatSSet`.
3. **Free two-object simplicial category `twoObjCat` (`U(K)`)**: the functor
   `twoObjCatFunctor : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}` together with the natural
   bijection `twoObjCatHomEquiv : (twoObjCat K ⟶ C) ≃ Σ (x y : C), (K ⟶ (x ⟶[SSet.{u}] y))`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open scoped Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Filtered Colimits and Accessibility of `levelwiseNerve` -/

section FilteredAccessibility

variable {J : Type u} [SmallCategory J]
  (D : J ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})

private lemma bisimp_δ₁_δ₂ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ1_δ2]

private lemma bisimp_δ₀_δ₂ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (1 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ0_δ2]

private lemma bisimp_δ₀_δ₀ (X : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ⦋2⦌)).obj n) :
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app n σ) =
    (X.map (SimplexCategory.δ (0 : Fin 2)).op).app n
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app n σ) := by
  rw [bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp, sim_δ0_δ0]

private lemma edgeHomOfLE_toOrderHom_zero {m : SimplexCategory} {i j : Fin (m.len + 1)}
    (h : i ≤ j) : (edgeHomOfLE h).toOrderHom 0 = i :=
  congrArg (fun f : ⦋0⦌ ⟶ m ↦ f.toOrderHom 0) (δ₁_comp_edgeHomOfLE h)

private lemma edgeHomOfLE_toOrderHom_one {m : SimplexCategory} {i j : Fin (m.len + 1)}
    (h : i ≤ j) : (edgeHomOfLE h).toOrderHom 1 = j :=
  congrArg (fun f : ⦋0⦌ ⟶ m ↦ f.toOrderHom 0) (δ₀_comp_edgeHomOfLE h)

private lemma colim_ι_w_apply {j k : J} (u : j ⟶ k) (m n : SimplexCategoryᵒᵖ)
    (c : ((levelwiseNerve.obj (D.obj j)).obj m).obj n) :
    ((colimit.ι (D ⋙ levelwiseNerve) k).app m).app n
      (((levelwiseNerve.map (D.map u)).app m).app n c) =
    ((colimit.ι (D ⋙ levelwiseNerve) j).app m).app n c := by
  simpa only [Functor.comp_map, NatTrans.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (colimit.w (D ⋙ levelwiseNerve) u) m) n) c

private lemma colim_ι_naturality_apply (j : J) {m₁ m₂ : SimplexCategoryᵒᵖ} (φ : m₁ ⟶ m₂)
    (n : SimplexCategoryᵒᵖ) (c : ((levelwiseNerve.obj (D.obj j)).obj m₁).obj n) :
    ((colimit.ι (D ⋙ levelwiseNerve) j).app m₂).app n
      (((levelwiseNerve.obj (D.obj j)).map φ).app n c) =
    ((colimit (D ⋙ levelwiseNerve)).map φ).app n
      (((colimit.ι (D ⋙ levelwiseNerve) j).app m₁).app n c) :=
  bisimp_naturality_apply (colimit.ι (D ⋙ levelwiseNerve) j) φ n c

/-- Pointwise evaluation functor `(m, n)` on `SimplicialObject SSet.{u}`. -/
private abbrev evalBisimp (m n : SimplexCategoryᵒᵖ) :
    SimplicialObject SSet.{u} ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj m ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n

private lemma evalBisimp_map_comp (m n : SimplexCategoryᵒᵖ) {a b c : J} (p : a ⟶ b) (q : b ⟶ c)
    (x : ((D ⋙ levelwiseNerve) ⋙ evalBisimp m n).obj a) :
    ((D ⋙ levelwiseNerve) ⋙ evalBisimp m n).map (p ≫ q) x =
      ((D ⋙ levelwiseNerve) ⋙ evalBisimp m n).map q
        (((D ⋙ levelwiseNerve) ⋙ evalBisimp m n).map p x) := by
  rw [Functor.map_comp]
  rfl

private noncomputable def isColimitEvalBisimp (m n : SimplexCategoryᵒᵖ) :
    IsColimit ((evalBisimp m n).mapCocone (colimit.cocone (D ⋙ levelwiseNerve))) :=
  isColimitOfPreserves (evalBisimp m n) (colimit.isColimit (D ⋙ levelwiseNerve))

/-- On degree `m = ⦋0⦌`, the colimit of `D ⋙ levelwiseNerve` is a constant simplicial set:
pullback along `const ⦋0⦌ n 0` and `const n ⦋0⦌ 0` are inverse bijections. -/
private lemma colim_zero_const_inv (n : SimplexCategoryᵒᵖ)
    (v : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj n) :
    ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op v) = v := by
  rcases n with ⟨n⟩
  obtain ⟨j, c_raw, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitEvalBisimp D (op ⦋0⦌) (op n)) v
  let c : ((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).obj (op n) := c_raw
  have h1 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const ⦋0⦌ n 0).op c
  have h2 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const n ⦋0⦌ 0).op
    (((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op c)
  exact (congrArg _ h1.symm).trans (h2.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

private lemma colim_zero_map_const (n₁ n₂ : SimplexCategoryᵒᵖ) (θ : n₁ ⟶ n₂)
    (v : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj n₁) :
    ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋0⦌ n₂.unop 0).op
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map θ v) =
    ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋0⦌ n₁.unop 0).op v := by
  rcases n₁ with ⟨n₁⟩
  rcases n₂ with ⟨n₂⟩
  obtain ⟨j, c_raw, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitEvalBisimp D (op ⦋0⦌) (op n₁)) v
  let c : ((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).obj (op n₁) := c_raw
  have h1 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌)) θ c
  have h2 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const ⦋0⦌ n₂ 0).op
    (((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).map θ c)
  have h3 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const ⦋0⦌ n₁ 0).op c
  have hext : ((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋0⦌ n₂ 0).op
      (((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).map θ c) =
      ((levelwiseNerve.obj (D.obj j)).obj (op ⦋0⦌)).map
        (SimplexCategory.const ⦋0⦌ n₁ 0).op c :=
    ComposableArrows.ext₀ rfl
  exact (congrArg _ h1.symm).trans
    (h2.symm.trans
      ((congrArg (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌)).app (op ⦋0⦌)) hext).trans h3))

/-- Object projection of a 1-simplex in `Z := colimit (D ⋙ levelwiseNerve)` to `Z_{0, 0}`. -/
private noncomputable def colimEdgeSrc (n : SimplexCategoryᵒᵖ)
    (e : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n) :
    ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
  ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
    (SimplexCategory.const ⦋0⦌ n.unop 0).op
    (((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (1 : Fin 2)).op).app n e)

private noncomputable def colimEdgeTgt (n : SimplexCategoryᵒᵖ)
    (e : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n) :
    ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
  ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
    (SimplexCategory.const ⦋0⦌ n.unop 0).op
    (((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (0 : Fin 2)).op).app n e)

private lemma colimEdgeSrc_ι (j : J) (n : SimplexCategoryᵒᵖ)
    (c : ComposableArrows (LevelCat (D.obj j) n) 1) :
    colimEdgeSrc D n (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n c) =
      ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (LevelCat.mk (c.obj 0).val)) := by
  rcases n with ⟨n⟩
  have h1 := colim_ι_naturality_apply D j (SimplexCategory.δ (1 : Fin 2)).op (op n) c
  have h2 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const ⦋0⦌ n 0).op
    (((levelwiseNerve.obj (D.obj j)).map (SimplexCategory.δ (1 : Fin 2)).op).app (op n) c)
  exact (congrArg _ h1.symm).trans (h2.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

private lemma colimEdgeTgt_ι (j : J) (n : SimplexCategoryᵒᵖ)
    (c : ComposableArrows (LevelCat (D.obj j) n) 1) :
    colimEdgeTgt D n (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n c) =
      ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (LevelCat.mk (c.obj 1).val)) := by
  rcases n with ⟨n⟩
  have h1 := colim_ι_naturality_apply D j (SimplexCategory.δ (0 : Fin 2)).op (op n) c
  have h2 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋0⦌))
    (SimplexCategory.const ⦋0⦌ n 0).op
    (((levelwiseNerve.obj (D.obj j)).map (SimplexCategory.δ (0 : Fin 2)).op).app (op n) c)
  exact (congrArg _ h1.symm).trans (h2.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

private lemma colim_face_comp_ι (k : J) (n : SimplexCategoryᵒᵖ)
    {m₁ m₂ m₃ : SimplexCategory} (f : m₂ ⟶ m₃) (g : m₁ ⟶ m₂)
    (ωk : ((levelwiseNerve.obj (D.obj k)).obj (op m₃)).obj n) :
    ((colimit (D ⋙ levelwiseNerve)).map g.op).app n
      (((colimit (D ⋙ levelwiseNerve)).map f.op).app n
        (((colimit.ι (D ⋙ levelwiseNerve) k).app (op m₃)).app n ωk)) =
    ((colimit.ι (D ⋙ levelwiseNerve) k).app (op m₁)).app n
      (((levelwiseNerve.obj (D.obj k)).map (g ≫ f).op).app n ωk) := by
  rw [bisimp_map_comp_apply, ← op_comp]
  exact (colim_ι_naturality_apply D k (g ≫ f).op n ωk).symm

/-- The 2-spine map from `Z_{2, n}` to composable pairs in `Z_{1, n}`. -/
private noncomputable def colimSpine₂ (n : SimplexCategoryᵒᵖ)
    (σ : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋2⦌)).obj n) :
    { p : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n ×
        ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n //
      colimEdgeTgt D n p.1 = colimEdgeSrc D n p.2 } :=
  ⟨(((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (2 : Fin 3)).op).app n σ,
    ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (0 : Fin 3)).op).app n σ),
    by
      dsimp [colimEdgeTgt, colimEdgeSrc]
      congr 1
      exact bisimp_δ₀_δ₂ (colimit (D ⋙ levelwiseNerve)) n σ⟩

variable [IsFiltered J]

private lemma bijective_colimSpine₂ (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (colimSpine₂ D n) := by
  constructor
  · intro σ₁ σ₂ h
    obtain ⟨j, c₁_raw, c₂_raw, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (isColimitEvalBisimp D (op ⦋2⦌) n) σ₁ σ₂
    let c₁ : ComposableArrows (LevelCat (D.obj j) n) 2 := c₁_raw
    let c₂ : ComposableArrows (LevelCat (D.obj j) n) 2 := c₂_raw
    have h2 : ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (2 : Fin 3)).op c₁) =
        ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (2 : Fin 3)).op c₂) :=
      (colim_ι_naturality_apply D j (SimplexCategory.δ (2 : Fin 3)).op n c₁).trans
        ((congrArg (fun p ↦ p.1.1) h).trans
          (colim_ι_naturality_apply D j (SimplexCategory.δ (2 : Fin 3)).op n c₂).symm)
    have h0 : ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (0 : Fin 3)).op c₁) =
        ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app n
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (0 : Fin 3)).op c₂) :=
      (colim_ι_naturality_apply D j (SimplexCategory.δ (0 : Fin 3)).op n c₁).trans
        ((congrArg (fun p ↦ p.1.2) h).trans
          (colim_ι_naturality_apply D j (SimplexCategory.δ (0 : Fin 3)).op n c₂).symm)
    obtain ⟨k₁, u₁, hu₁⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitEvalBisimp D (op ⦋1⦌) n) _ _).mp h2
    obtain ⟨k₂, u₂, hu₂⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitEvalBisimp D (op ⦋1⦌) n) _ _).mp h0
    let m := IsFiltered.max k₁ k₂
    let f₁ : j ⟶ m := u₁ ≫ IsFiltered.leftToMax k₁ k₂
    let f₂ : j ⟶ m := u₂ ≫ IsFiltered.rightToMax k₁ k₂
    let k := IsFiltered.coeq f₁ f₂
    let w : j ⟶ k := f₁ ≫ IsFiltered.coeqHom f₁ f₂
    have hw : f₂ ≫ IsFiltered.coeqHom f₁ f₂ = w := (IsFiltered.coeq_condition f₁ f₂).symm
    refine (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitEvalBisimp D (op ⦋2⦌) n) c₁ c₂).mpr ⟨k, w, ?_⟩
    have hw2 : ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) n).map w
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (2 : Fin 3)).op c₁) =
      ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) n).map w
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (2 : Fin 3)).op c₂) :=
      (evalBisimp_map_comp D (op ⦋1⦌) n f₁ (IsFiltered.coeqHom f₁ f₂) _).trans <|
      (congrArg _ ((evalBisimp_map_comp D (op ⦋1⦌) n u₁ (IsFiltered.leftToMax k₁ k₂) _).trans <|
        (congrArg _ hu₁).trans
        (evalBisimp_map_comp D (op ⦋1⦌) n u₁ (IsFiltered.leftToMax k₁ k₂) _).symm)).trans
      (evalBisimp_map_comp D (op ⦋1⦌) n f₁ (IsFiltered.coeqHom f₁ f₂) _).symm
    have hw0 : ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) n).map w
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (0 : Fin 3)).op c₁) =
      ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) n).map w
        ((nerve (LevelCat (D.obj j) n)).map (SimplexCategory.δ (0 : Fin 3)).op c₂) := by
      rw [← hw]
      exact (evalBisimp_map_comp D (op ⦋1⦌) n f₂ (IsFiltered.coeqHom f₁ f₂) _).trans <|
        (congrArg _ ((evalBisimp_map_comp D (op ⦋1⦌) n u₂ (IsFiltered.rightToMax k₁ k₂) _).trans <|
          (congrArg _ hu₂).trans
          (evalBisimp_map_comp D (op ⦋1⦌) n u₂ (IsFiltered.rightToMax k₁ k₂) _).symm)).trans
        (evalBisimp_map_comp D (op ⦋1⦌) n f₂ (IsFiltered.coeqHom f₁ f₂) _).symm
    exact ComposableArrows.ext₂_of_arrow
      (congrArg ComposableArrows.arrowEquiv hw2)
      (congrArg ComposableArrows.arrowEquiv hw0)
  · rintro ⟨⟨e₁, e₂⟩, he⟩
    obtain ⟨j₁, c₁_raw, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitEvalBisimp D (op ⦋1⦌) n) e₁
    obtain ⟨j₂, c₂_raw, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitEvalBisimp D (op ⦋1⦌) n) e₂
    let c₁ : ComposableArrows (LevelCat (D.obj j₁) n) 1 := c₁_raw
    let c₂ : ComposableArrows (LevelCat (D.obj j₂) n) 1 := c₂_raw
    have he' : colimEdgeTgt D n (((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋1⦌)).app n c₁) =
        colimEdgeSrc D n (((colimit.ι (D ⋙ levelwiseNerve) j₂).app (op ⦋1⦌)).app n c₂) := he
    rw [colimEdgeTgt_ι D j₁ n c₁, colimEdgeSrc_ι D j₂ n c₂] at he'
    obtain ⟨k, u₁, u₂, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitEvalBisimp D (op ⦋0⦌) (op ⦋0⦌))).mp he'
    have hobj : (D.map u₁).obj (c₁.obj 1).val = (D.map u₂).obj (c₂.obj 0).val :=
      congrArg (fun c : ComposableArrows (LevelCat (D.obj k) (op ⦋0⦌)) 0 ↦ (c.obj 0).val) hu
    let c₁' : ComposableArrows (LevelCat (D.obj k) n) 1 := c₁ ⋙ levelCatFunctor (D.map u₁) n
    let c₂' : ComposableArrows (LevelCat (D.obj k) n) 1 := c₂ ⋙ levelCatFunctor (D.map u₂) n
    let σk : ComposableArrows (LevelCat (D.obj k) n) 2 :=
      ComposableArrows.mk₂ (X₀ := c₁'.obj 0) (X₁ := c₁'.obj 1) (X₂ := c₂'.obj 1)
        c₁'.hom (eqToHom hobj ≫ c₂'.hom)
    refine ⟨((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋2⦌)).app n σk,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hd : ((levelwiseNerve.obj (D.obj k)).map (SimplexCategory.δ (2 : Fin 3)).op).app n σk =
          c₁' := (nerve.δ₂_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl (by simp))
      exact (colim_ι_naturality_apply D k (SimplexCategory.δ (2 : Fin 3)).op n σk).symm.trans <|
        (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) hd).trans
          (colim_ι_w_apply D u₁ (op ⦋1⦌) n c₁)
    · have hd : ((levelwiseNerve.obj (D.obj k)).map (SimplexCategory.δ (0 : Fin 3)).op).app n σk =
          c₂' :=
        (nerve.δ₀_mk₂_eq _ _).trans
          (ComposableArrows.ext₁ hobj rfl (by simp only [eqToHom_refl, Category.comp_id]; rfl))
      exact (colim_ι_naturality_apply D k (SimplexCategory.δ (0 : Fin 3)).op n σk).symm.trans <|
        (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) hd).trans
          (colim_ι_w_apply D u₂ (op ⦋1⦌) n c₂)

/-- Inverse of the 2-spine bijection on `colimit (D ⋙ levelwiseNerve)`. -/
private noncomputable def colimSpine₂Equiv (n : SimplexCategoryᵒᵖ) :=
  Equiv.ofBijective (colimSpine₂ D n) (bijective_colimSpine₂ D n)

private lemma colimSpine₂Equiv_symm_eq (n : SimplexCategoryᵒᵖ)
    (e₁ e₂ : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n)
    (he : colimEdgeTgt D n e₁ = colimEdgeSrc D n e₂)
    (σ : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋2⦌)).obj n)
    (h₂ : ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (2 : Fin 3)).op).app n σ = e₁)
    (h₀ : ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (0 : Fin 3)).op).app n σ = e₂) :
    (colimSpine₂Equiv D n).symm ⟨(e₁, e₂), he⟩ = σ := by
  apply (colimSpine₂Equiv D n).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (Prod.ext h₂.symm h₀.symm)

/-- Hom simplicial set between two vertices in `colimit (D ⋙ levelwiseNerve)`. -/
private noncomputable def filteredColimHom
    (x y : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) : SSet.{u} where
  obj n := { e : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).obj n //
    colimEdgeSrc D n e = x ∧ colimEdgeTgt D n e = y }
  map {n₁ n₂} θ := ↾fun e ↦
    ⟨((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).map θ e.val,
      by
        dsimp [colimEdgeSrc]
        have h := sset_naturality_apply
          ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (1 : Fin 2)).op) θ e.val
        rw [h, colim_zero_map_const]
        exact e.property.1,
      by
        dsimp [colimEdgeTgt]
        have h := sset_naturality_apply
          ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (0 : Fin 2)).op) θ e.val
        rw [h, colim_zero_map_const]
        exact e.property.2⟩
  map_id n := by
    ext e
    exact ConcreteCategory.congr_hom
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).map_id n) e.val
  map_comp {n₁ n₂ n₃} θ₁ θ₂ := by
    ext e
    exact ConcreteCategory.congr_hom
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋1⦌)).map_comp θ₁ θ₂) e.val

private noncomputable def filteredColimId
    (x : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    𝟙_ SSet.{u} ⟶ filteredColimHom D x x where
  app n := ↾fun _ ↦
    ⟨((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.σ (0 : Fin 1)).op).app n
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op x),
      by
        dsimp [colimEdgeSrc]
        rw [src_σ_zero, ← ConcreteCategory.comp_apply,
          ← ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map_comp, ← op_comp]
        have hc : SimplexCategory.const ⦋0⦌ n.unop 0 ≫
            SimplexCategory.const n.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [hc, op_id, ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map_id]
        rfl,
      by
        dsimp [colimEdgeTgt]
        rw [tgt_σ_zero, ← ConcreteCategory.comp_apply,
          ← ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map_comp, ← op_comp]
        have hc : SimplexCategory.const ⦋0⦌ n.unop 0 ≫
            SimplexCategory.const n.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [hc, op_id, ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map_id]
        rfl⟩
  naturality n₁ n₂ θ := by
    ext ⟨⟩
    apply Subtype.ext
    have hnat := sset_naturality_apply
      ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.σ (0 : Fin 1)).op) θ
      (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
        (SimplexCategory.const n₁.unop ⦋0⦌ 0).op x)
    have hc : θ.unop ≫ SimplexCategory.const n₁.unop ⦋0⦌ 0 =
        SimplexCategory.const n₂.unop ⦋0⦌ 0 := Subsingleton.elim _ _
    have hconst : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
        (SimplexCategory.const n₂.unop ⦋0⦌ 0).op x =
        ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map θ
          (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
            (SimplexCategory.const n₁.unop ⦋0⦌ 0).op x) := by
      rw [← ConcreteCategory.comp_apply, ← ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map_comp,
        ← Quiver.Hom.op_unop θ, ← op_comp, hc]
    exact (congrArg _ hconst).trans hnat

private noncomputable def filteredColimComp
    (x y z : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    filteredColimHom D x y ⊗ filteredColimHom D y z ⟶ filteredColimHom D x z where
  app n := ↾fun p ↦
    let σ := (colimSpine₂Equiv D n).symm ⟨(p.1.val, p.2.val),
      p.1.property.2.trans p.2.property.1.symm⟩
    ⟨((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (1 : Fin 3)).op).app n σ,
      by
        have h2 : ((colimit (D ⋙ levelwiseNerve)).map
            (SimplexCategory.δ (2 : Fin 3)).op).app n σ = p.1.val :=
          congrArg (fun q ↦ q.1.1) ((colimSpine₂Equiv D n).apply_symm_apply _)
        dsimp [colimEdgeSrc]
        rw [← bisimp_δ₁_δ₂, h2]
        exact p.1.property.1,
      by
        have h0 : ((colimit (D ⋙ levelwiseNerve)).map
            (SimplexCategory.δ (0 : Fin 3)).op).app n σ = p.2.val :=
          congrArg (fun q ↦ q.1.2) ((colimSpine₂Equiv D n).apply_symm_apply _)
        dsimp [colimEdgeTgt]
        rw [← bisimp_δ₀_δ₀, h0]
        exact p.2.property.2⟩
  naturality n₁ n₂ θ := by
    ext ⟨e₁, e₂⟩
    apply Subtype.ext
    let Z := colimit (D ⋙ levelwiseNerve)
    let σ₁ := (colimSpine₂Equiv D n₁).symm
      ⟨(e₁.val, e₂.val), e₁.property.2.trans e₂.property.1.symm⟩
    have hmatch₂ : colimEdgeTgt D n₂ ((Z.obj (op ⦋1⦌)).map θ e₁.val) =
        colimEdgeSrc D n₂ ((Z.obj (op ⦋1⦌)).map θ e₂.val) :=
      ((filteredColimHom D x y).map θ e₁).property.2.trans
        ((filteredColimHom D y z).map θ e₂).property.1.symm
    let σ₂ := (colimSpine₂Equiv D n₂).symm
      ⟨((Z.obj (op ⦋1⦌)).map θ e₁.val, (Z.obj (op ⦋1⦌)).map θ e₂.val), hmatch₂⟩
    have hσ : (Z.obj (op ⦋2⦌)).map θ σ₁ = σ₂ := by
      refine (colimSpine₂Equiv_symm_eq D n₂ _ _ hmatch₂ _ ?_ ?_).symm
      · have hnat := sset_naturality_apply (Z.map (SimplexCategory.δ (2 : Fin 3)).op) θ σ₁
        have h1 : (Z.map (SimplexCategory.δ (2 : Fin 3)).op).app n₁ σ₁ = e₁.val :=
          congrArg (fun q ↦ q.1.1) ((colimSpine₂Equiv D n₁).apply_symm_apply _)
        exact hnat.trans (congrArg _ h1)
      · have hnat := sset_naturality_apply (Z.map (SimplexCategory.δ (0 : Fin 3)).op) θ σ₁
        have h1 : (Z.map (SimplexCategory.δ (0 : Fin 3)).op).app n₁ σ₁ = e₂.val :=
          congrArg (fun q ↦ q.1.2) ((colimSpine₂Equiv D n₁).apply_symm_apply _)
        exact hnat.trans (congrArg _ h1)
    have hnat1 := sset_naturality_apply (Z.map (SimplexCategory.δ (1 : Fin 3)).op) θ σ₁
    exact (congrArg _ hσ.symm).trans hnat1

private lemma filteredColimCat_id_comp
    (x y : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (λ_ (filteredColimHom D x y)).inv ≫ (filteredColimId D x ▷ filteredColimHom D x y) ≫
      filteredColimComp D x x y = 𝟙 (filteredColimHom D x y) := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext e
  apply Subtype.ext
  let Z := colimit (D ⋙ levelwiseNerve)
  let e_id := ((filteredColimId D x).app n PUnit.unit)
  let σ := (Z.map (SimplexCategory.σ (0 : Fin 2)).op).app n e.val
  have hσ : (colimSpine₂Equiv D n).symm
      ⟨(e_id.val, e.val), e_id.property.2.trans e.property.1.symm⟩ = σ := by
    refine colimSpine₂Equiv_symm_eq D n _ _ _ σ ?_ ?_
    · dsimp [σ, e_id, filteredColimId]
      rw [bisimp_map_comp_apply, ← op_comp, sim_δ2_σ0, op_comp, ← bisimp_map_comp_apply]
      apply congrArg ((Z.map (SimplexCategory.σ (0 : Fin 1)).op).app n)
      exact (colim_zero_const_inv D n _).symm.trans (congrArg _ e.property.1)
    · dsimp [σ]
      rw [bisimp_map_comp_apply, ← op_comp, sim_δ0_σ0_two, op_id, Z.map_id]
      rfl
  change (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
    ((colimSpine₂Equiv D n).symm ⟨(e_id.val, e.val), _⟩) = e.val
  rw [hσ]
  dsimp [σ]
  rw [bisimp_map_comp_apply, ← op_comp, sim_δ1_σ0_two, op_id, Z.map_id]
  rfl

private lemma filteredColimCat_comp_id
    (x y : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (ρ_ (filteredColimHom D x y)).inv ≫ (filteredColimHom D x y ◁ filteredColimId D y) ≫
      filteredColimComp D x y y = 𝟙 (filteredColimHom D x y) := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext e
  apply Subtype.ext
  let Z := colimit (D ⋙ levelwiseNerve)
  let e_id := ((filteredColimId D y).app n PUnit.unit)
  let σ := (Z.map (SimplexCategory.σ (1 : Fin 2)).op).app n e.val
  have hσ : (colimSpine₂Equiv D n).symm
      ⟨(e.val, e_id.val), e.property.2.trans e_id.property.1.symm⟩ = σ := by
    refine colimSpine₂Equiv_symm_eq D n _ _ _ σ ?_ ?_
    · dsimp [σ]
      rw [bisimp_map_comp_apply, ← op_comp, sim_δ2_σ1_two, op_id, Z.map_id]
      rfl
    · dsimp [σ, e_id, filteredColimId]
      rw [bisimp_map_comp_apply, ← op_comp, sim_δ0_σ1_two, op_comp, ← bisimp_map_comp_apply]
      apply congrArg ((Z.map (SimplexCategory.σ (0 : Fin 1)).op).app n)
      exact (colim_zero_const_inv D n _).symm.trans (congrArg _ e.property.2)
  change (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
    ((colimSpine₂Equiv D n).symm ⟨(e.val, e_id.val), _⟩) = e.val
  rw [hσ]
  dsimp [σ]
  rw [bisimp_map_comp_apply, ← op_comp, sim_δ1_σ1_two, op_id, Z.map_id]
  rfl

private lemma nerve_mk₃_edge {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ : C} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃)
    (φ : ⦋1⦌ ⟶ ⦋3⦌) (i : ℕ) (hi : i < 3)
    (h0 : φ.toOrderHom 0 = ⟨i, show i < 4 by omega⟩)
    (h1 : φ.toOrderHom 1 = ⟨i + 1, show i + 1 < 4 by omega⟩)
    (d : ComposableArrows C 1)
    (hl : (ComposableArrows.mk₃ f₁ f₂ f₃).obj ⟨i, by omega⟩ = d.left)
    (hr : (ComposableArrows.mk₃ f₁ f₂ f₃).obj ⟨i + 1, by omega⟩ = d.right)
    (hm : (ComposableArrows.mk₃ f₁ f₂ f₃).map' i (i + 1) = eqToHom hl ≫ d.hom ≫ eqToHom hr.symm) :
    (nerve C).map φ.op (ComposableArrows.mk₃ f₁ f₂ f₃) = d := by
  let ω := ComposableArrows.mk₃ f₁ f₂ f₃
  refine ComposableArrows.ext₁ ((congrArg ω.obj h0).trans hl) ((congrArg ω.obj h1).trans hr) ?_
  have hstep : ∀ (x y : Fin 4) (hx : x = ⟨i, by omega⟩) (hy : y = ⟨i + 1, by omega⟩) (hxy : x ≤ y),
      ω.map (homOfLE hxy) =
        eqToHom (congrArg ω.obj hx) ≫ ω.map' i (i + 1) ≫ eqToHom (congrArg ω.obj hy).symm := by
    intro x y hx hy hxy; subst hx hy; simp [ComposableArrows.map']
  change ω.map (homOfLE (φ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))) = _
  refine (hstep _ _ h0 h1 _).trans ?_
  rw [hm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

private lemma filteredColimCat_assoc
    (w x y z : ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (α_ (filteredColimHom D w x) (filteredColimHom D x y) (filteredColimHom D y z)).inv ≫
      (filteredColimComp D w x y ▷ filteredColimHom D y z) ≫ filteredColimComp D w y z =
    (filteredColimHom D w x ◁ filteredColimComp D x y z) ≫ filteredColimComp D w x z := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext ⟨e₁, e₂, e₃⟩
  apply Subtype.ext
  let Z := colimit (D ⋙ levelwiseNerve)
  obtain ⟨j₁, c₁_raw, hc₁⟩ := Types.jointly_surjective_of_isColimit
    (isColimitEvalBisimp D (op ⦋1⦌) n) e₁.val
  obtain ⟨j₂, c₂_raw, hc₂⟩ := Types.jointly_surjective_of_isColimit
    (isColimitEvalBisimp D (op ⦋1⦌) n) e₂.val
  obtain ⟨j₃, c₃_raw, hc₃⟩ := Types.jointly_surjective_of_isColimit
    (isColimitEvalBisimp D (op ⦋1⦌) n) e₃.val
  let c₁ : ComposableArrows (LevelCat (D.obj j₁) n) 1 := c₁_raw
  let c₂ : ComposableArrows (LevelCat (D.obj j₂) n) 1 := c₂_raw
  let c₃ : ComposableArrows (LevelCat (D.obj j₃) n) 1 := c₃_raw
  have hc₁' : ((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋1⦌)).app n c₁ = e₁.val := hc₁
  have hc₂' : ((colimit.ι (D ⋙ levelwiseNerve) j₂).app (op ⦋1⦌)).app n c₂ = e₂.val := hc₂
  have hc₃' : ((colimit.ι (D ⋙ levelwiseNerve) j₃).app (op ⦋1⦌)).app n c₃ = e₃.val := hc₃
  have he12 : ((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (LevelCat.mk (c₁.obj 1).val)) =
      ((colimit.ι (D ⋙ levelwiseNerve) j₂).app (op ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (LevelCat.mk (c₂.obj 0).val)) := by
    rw [← colimEdgeTgt_ι D j₁ n c₁, ← colimEdgeSrc_ι D j₂ n c₂, hc₁', hc₂']
    exact e₁.property.2.trans e₂.property.1.symm
  obtain ⟨k₁, u₁, u₂, hu12⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitEvalBisimp D (op ⦋0⦌) (op ⦋0⦌))).mp he12
  let c₁' : ComposableArrows (LevelCat (D.obj k₁) n) 1 := c₁ ⋙ levelCatFunctor (D.map u₁) n
  let c₂' : ComposableArrows (LevelCat (D.obj k₁) n) 1 := c₂ ⋙ levelCatFunctor (D.map u₂) n
  have hc₂'' : ((colimit.ι (D ⋙ levelwiseNerve) k₁).app (op ⦋1⦌)).app n c₂' = e₂.val :=
    (colim_ι_w_apply D u₂ (op ⦋1⦌) n c₂).trans hc₂'
  have he23 : ((colimit.ι (D ⋙ levelwiseNerve) k₁).app (op ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (LevelCat.mk (c₂'.obj 1).val)) =
      ((colimit.ι (D ⋙ levelwiseNerve) j₃).app (op ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (LevelCat.mk (c₃.obj 0).val)) := by
    rw [← colimEdgeTgt_ι D k₁ n c₂', ← colimEdgeSrc_ι D j₃ n c₃, hc₂'', hc₃']
    exact e₂.property.2.trans e₃.property.1.symm
  obtain ⟨k, v₁, v₂, hv23⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitEvalBisimp D (op ⦋0⦌) (op ⦋0⦌))).mp he23
  let d₁ : ComposableArrows (LevelCat (D.obj k) n) 1 := c₁' ⋙ levelCatFunctor (D.map v₁) n
  let d₂ : ComposableArrows (LevelCat (D.obj k) n) 1 := c₂' ⋙ levelCatFunctor (D.map v₁) n
  let d₃ : ComposableArrows (LevelCat (D.obj k) n) 1 := c₃ ⋙ levelCatFunctor (D.map v₂) n
  have h12 : d₁.obj 1 = d₂.obj 0 := by
    have h := congrArg (fun c : ComposableArrows (LevelCat (D.obj k₁) (op ⦋0⦌)) 0 ↦
      (c.obj 0).val) hu12
    exact congrArg (fun a ↦ LevelCat.mk ((D.map v₁).obj a)) h
  have h23 : d₂.obj 1 = d₃.obj 0 :=
    congrArg (fun c : ComposableArrows (LevelCat (D.obj k) (op ⦋0⦌)) 0 ↦
      LevelCat.mk (c.obj 0).val) hv23
  let ωk : ComposableArrows (LevelCat (D.obj k) n) 3 :=
    ComposableArrows.mk₃ (X₀ := d₁.obj 0) (X₁ := d₁.obj 1) (X₂ := d₂.obj 1) (X₃ := d₃.obj 1)
      d₁.hom (eqToHom h12 ≫ d₂.hom) (eqToHom h23 ≫ d₃.hom)
  let ω := ((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋3⦌)).app n ωk
  have hd₁_eq : ((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n d₁ = e₁.val :=
    (colim_ι_w_apply D v₁ (op ⦋1⦌) n c₁').trans
      ((colim_ι_w_apply D u₁ (op ⦋1⦌) n c₁).trans hc₁')
  have hd₂_eq : ((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n d₂ = e₂.val :=
    (colim_ι_w_apply D v₁ (op ⦋1⦌) n c₂').trans hc₂''
  have hd₃_eq : ((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n d₃ = e₃.val :=
    (colim_ι_w_apply D v₂ (op ⦋1⦌) n c₃).trans hc₃'
  have hm01 : ωk.map' 0 1 = eqToHom rfl ≫ d₁.hom ≫ eqToHom rfl := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  have hm12 : ωk.map' 1 2 = eqToHom h12 ≫ d₂.hom ≫ eqToHom rfl := by
    simp only [eqToHom_refl, Category.comp_id]; rfl
  have hm23 : ωk.map' 2 3 = eqToHom h23 ≫ d₃.hom ≫ eqToHom rfl := by
    simp only [eqToHom_refl, Category.comp_id]; rfl
  have hface3 : (colimSpine₂Equiv D n).symm ⟨(e₁.val, e₂.val),
      e₁.property.2.trans e₂.property.1.symm⟩ =
      (Z.map (SimplexCategory.δ (3 : Fin 4)).op).app n ω := by
    refine colimSpine₂Equiv_symm_eq D n _ _ _ _ ?_ ?_
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (3 : Fin 4))
        (SimplexCategory.δ (2 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)).op).app n ωk = d₁ :=
        nerve_mk₃_edge _ _ _ _ 0 (by omega) (by decide) (by decide) d₁ rfl rfl hm01
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₁_eq
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (3 : Fin 4))
        (SimplexCategory.δ (0 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)).op).app n ωk = d₂ :=
        nerve_mk₃_edge _ _ _ _ 1 (by omega) (by decide) (by decide) d₂ h12 rfl hm12
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₂_eq
  have hface0 : (colimSpine₂Equiv D n).symm ⟨(e₂.val, e₃.val),
      e₂.property.2.trans e₃.property.1.symm⟩ =
      (Z.map (SimplexCategory.δ (0 : Fin 4)).op).app n ω := by
    refine colimSpine₂Equiv_symm_eq D n _ _ _ _ ?_ ?_
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (0 : Fin 4))
        (SimplexCategory.δ (2 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)).op).app n ωk = d₂ :=
        nerve_mk₃_edge _ _ _ _ 1 (by omega) (by decide) (by decide) d₂ h12 rfl hm12
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₂_eq
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (0 : Fin 4))
        (SimplexCategory.δ (0 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)).op).app n ωk = d₃ :=
        nerve_mk₃_edge _ _ _ _ 2 (by omega) (by decide) (by decide) d₃ h23 rfl hm23
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₃_eq
  let e12_val : (Z.obj (op ⦋1⦌)).obj n :=
    (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
      ((colimSpine₂Equiv D n).symm ⟨(e₁.val, e₂.val), e₁.property.2.trans e₂.property.1.symm⟩)
  let e23_val : (Z.obj (op ⦋1⦌)).obj n :=
    (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
      ((colimSpine₂Equiv D n).symm ⟨(e₂.val, e₃.val), e₂.property.2.trans e₃.property.1.symm⟩)
  have h12_match : colimEdgeTgt D n e12_val = colimEdgeSrc D n e₃.val :=
    ((filteredColimComp D w x y).app n (e₁, e₂)).property.2.trans e₃.property.1.symm
  have h23_match : colimEdgeTgt D n e₁.val = colimEdgeSrc D n e23_val :=
    e₁.property.2.trans ((filteredColimComp D x y z).app n (e₂, e₃)).property.1.symm
  have hface1 : (colimSpine₂Equiv D n).symm ⟨(e12_val, e₃.val), h12_match⟩ =
      (Z.map (SimplexCategory.δ (1 : Fin 4)).op).app n ω := by
    refine colimSpine₂Equiv_symm_eq D n _ _ h12_match _ ?_ ?_
    · dsimp only [e12_val]
      rw [hface3, bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp,
        sim_δ2_δ1_three]
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (1 : Fin 4))
        (SimplexCategory.δ (0 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)).op).app n ωk = d₃ :=
        nerve_mk₃_edge _ _ _ _ 2 (by omega) (by decide) (by decide) d₃ h23 rfl hm23
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₃_eq
  have hface2 : (colimSpine₂Equiv D n).symm ⟨(e₁.val, e23_val), h23_match⟩ =
      (Z.map (SimplexCategory.δ (2 : Fin 4)).op).app n ω := by
    refine colimSpine₂Equiv_symm_eq D n _ _ h23_match _ ?_ ?_
    · rw [colim_face_comp_ι D k n (SimplexCategory.δ (2 : Fin 4))
        (SimplexCategory.δ (2 : Fin 3)) ωk]
      have h1 : ((levelwiseNerve.obj (D.obj k)).map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4)).op).app n ωk = d₁ :=
        nerve_mk₃_edge _ _ _ _ 0 (by omega) (by decide) (by decide) d₁ rfl rfl hm01
      exact (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app n) h1).trans hd₁_eq
    · dsimp only [e23_val]
      rw [hface0, bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp,
        sim_δ0_δ2_three]
  change (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
      ((colimSpine₂Equiv D n).symm ⟨(e12_val, e₃.val), h12_match⟩) =
    (Z.map (SimplexCategory.δ (1 : Fin 3)).op).app n
      ((colimSpine₂Equiv D n).symm ⟨(e₁.val, e23_val), h23_match⟩)
  rw [hface1, hface2, bisimp_map_comp_apply, ← op_comp, bisimp_map_comp_apply, ← op_comp,
    sim_δ1_δ1_three]

/-- Explicit simplicially enriched category realizing the filtered colimit of `D`. -/
private noncomputable def filteredColimCat : EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := ((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).obj (op ⦋0⦌)
  str :=
    { Hom := filteredColimHom D
      id := filteredColimId D
      comp := filteredColimComp D
      id_comp := filteredColimCat_id_comp D
      comp_id := filteredColimCat_comp_id D
      assoc := filteredColimCat_assoc D }

private lemma filteredColimCat_eqToHom_val (n : SimplexCategoryᵒᵖ)
    {a₁ a₂ b₁ b₂ : LevelCat (filteredColimCat D) n}
    (ha : a₁ = a₂) (hb : b₂ = b₁) (f : a₂ ⟶ b₂) :
    (eqToHom ha ≫ f ≫ eqToHom hb).val = f.val := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma nerve_map_edge01_hom {C : Type*} [Category C] {m : ℕ}
    (d : ComposableArrows C (m + 1)) :
    ((nerve C).map (edgeHomOfLE (Fin.zero_le (1 : Fin (m + 2)))).op d).hom =
      eqToHom (congrArg d.obj (edgeHomOfLE_toOrderHom_zero (Fin.zero_le (1 : Fin (m + 2))))) ≫
        d.map' 0 1 ≫
        eqToHom
          (congrArg d.obj (edgeHomOfLE_toOrderHom_one (Fin.zero_le (1 : Fin (m + 2))))).symm := by
  let e01 := edgeHomOfLE (Fin.zero_le (1 : Fin (m + 2)))
  change d.map (homOfLE (e01.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))) = _
  have hstep : ∀ (a b : Fin (m + 2)) (ha : a = 0) (hb : b = 1) (hab : a ≤ b),
      d.map (homOfLE hab) =
        eqToHom (congrArg d.obj ha) ≫ d.map' 0 1 ≫ eqToHom (congrArg d.obj hb).symm := by
    intro a b ha hb hab
    subst ha hb
    simp [ComposableArrows.map']
  exact hstep _ _ (edgeHomOfLE_toOrderHom_zero _) (edgeHomOfLE_toOrderHom_one _) _

/-- Pointwise action of `filteredColimToNerve` sending an `(m, n)`-simplex of
`colimit (D ⋙ levelwiseNerve)` to a composable `m`-arrow in `LevelCat (filteredColimCat D) n`. -/
private noncomputable def filteredColimToNerveApp (m n : SimplexCategoryᵒᵖ)
    (x : ((colimit (D ⋙ levelwiseNerve)).obj m).obj n) :
    ComposableArrows (LevelCat (filteredColimCat D) n) m.unop.len :=
  { obj i := LevelCat.mk (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋0⦌ n.unop 0).op
      (((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x))
    map {i j} hij :=
      let h := leOfHom hij
      ⟨((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h).op).app n x,
        by
          dsimp [colimEdgeSrc]
          rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE]
          rfl,
        by
          dsimp [colimEdgeTgt]
          rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE]
          rfl⟩
    map_id i := by
      apply Subtype.ext
      change ((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE (le_refl i)).op).app n x =
        ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.σ (0 : Fin 1)).op).app n
          (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
            (SimplexCategory.const n.unop ⦋0⦌ 0).op
            (((colimit (D ⋙ levelwiseNerve)).obj (op ⦋0⦌)).map
              (SimplexCategory.const ⦋0⦌ n.unop 0).op
              (((colimit (D ⋙ levelwiseNerve)).map
                (SimplexCategory.const ⦋0⦌ m.unop i).op).app n x)))
      rw [colim_zero_const_inv, edgeHomOfLE_refl, op_comp, (colimit (D ⋙ levelwiseNerve)).map_comp]
      rfl
    map_comp {i j l} f g := by
      apply Subtype.ext
      let h₁ := leOfHom f
      let h₂ := leOfHom g
      let σ := ((colimit (D ⋙ levelwiseNerve)).map (triHomOfLE h₁ h₂).op).app n x
      have hhe : colimEdgeTgt D n
            (((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₁).op).app n x) =
          colimEdgeSrc D n
            (((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₂).op).app n x) := by
        dsimp [colimEdgeTgt, colimEdgeSrc]
        rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_edgeHomOfLE,
          bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE]
      have hσ : (colimSpine₂Equiv D n).symm
          ⟨(((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₁).op).app n x,
            ((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₂).op).app n x), hhe⟩ = σ := by
        refine colimSpine₂Equiv_symm_eq D n _ _ hhe σ ?_ ?_
        · dsimp [σ]
          rw [bisimp_map_comp_apply, ← op_comp, δ₂_comp_triHomOfLE]
        · dsimp [σ]
          rw [bisimp_map_comp_apply, ← op_comp, δ₀_comp_triHomOfLE]
      change ((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE (h₁.trans h₂)).op).app n x =
        ((colimit (D ⋙ levelwiseNerve)).map (SimplexCategory.δ (1 : Fin 3)).op).app n
          ((colimSpine₂Equiv D n).symm
            ⟨(((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₁).op).app n x,
              ((colimit (D ⋙ levelwiseNerve)).map (edgeHomOfLE h₂).op).app n x), hhe⟩)
      rw [hσ]
      dsimp [σ]
      rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_triHomOfLE] }

/-- Canonical morphism `colimit (D ⋙ levelwiseNerve) ⟶ levelwiseNerve.obj (filteredColimCat D)`. -/
private noncomputable def filteredColimToNerve :
    colimit (D ⋙ levelwiseNerve) ⟶ levelwiseNerve.obj (filteredColimCat D) where
  app m :=
    { app n := ↾filteredColimToNerveApp D m n
      naturality n₁ n₂ θ := by
        ext x
        let Z := colimit (D ⋙ levelwiseNerve)
        refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
        · change LevelCat.mk (C := filteredColimCat D)
              ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n₂.unop 0).op
                ((Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n₂ ((Z.obj m).map θ x))) =
            LevelCat.mk (C := filteredColimCat D)
              ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n₁.unop 0).op
                ((Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op).app n₁ x))
          have hnat := sset_naturality_apply (Z.map (SimplexCategory.const ⦋0⦌ m.unop i).op) θ x
          exact congrArg (LevelCat.mk (C := filteredColimCat D))
            ((congrArg _ hnat).trans (colim_zero_map_const D n₁ n₂ θ _))
        · let i₀ : Fin (m.unop.len + 1) := ⟨i, by omega⟩
          let i₁ : Fin (m.unop.len + 1) := ⟨i + 1, by omega⟩
          have hij : i₀ ≤ i₁ := Nat.le_succ i
          have hnat := sset_naturality_apply (Z.map (edgeHomOfLE hij).op) θ x
          apply Subtype.ext
          let G : ComposableArrows (LevelCat (filteredColimCat D) n₂) m.unop.len :=
            (↾filteredColimToNerveApp D m n₁ ≫
              ((levelwiseNerve.obj (filteredColimCat D)).obj m).map θ) x
          refine hnat.trans ?_
          have hG : (Z.obj (op ⦋1⦌)).map θ ((Z.map (edgeHomOfLE hij).op).app n₁ x) =
              (G.map' i (i + 1) (by omega) hi).val := rfl
          exact hG.trans
            (filteredColimCat_eqToHom_val D n₂ _ _ (G.map' i (i + 1) (by omega) hi)).symm }
  naturality m₁ m₂ φ := by
    ext n x
    let Z := colimit (D ⋙ levelwiseNerve)
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · have hc : SimplexCategory.const ⦋0⦌ m₂.unop i ≫ φ.unop =
          SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i) := by
        ext k; fin_cases k; rfl
      have hcomp : φ ≫ (SimplexCategory.const ⦋0⦌ m₂.unop i).op =
          (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i)).op := by
        rw [← hc, op_comp, Quiver.Hom.op_unop]
      change LevelCat.mk (C := filteredColimCat D)
          ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op
            ((Z.map (SimplexCategory.const ⦋0⦌ m₂.unop i).op).app n ((Z.map φ).app n x))) =
        LevelCat.mk (C := filteredColimCat D)
          ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n.unop 0).op
            ((Z.map (SimplexCategory.const ⦋0⦌ m₁.unop (φ.unop.toOrderHom i)).op).app n x))
      rw [bisimp_map_comp_apply, hcomp]
    · let i₀ : Fin (m₂.unop.len + 1) := ⟨i, by omega⟩
      let i₁ : Fin (m₂.unop.len + 1) := ⟨i + 1, by omega⟩
      have hij : i₀ ≤ i₁ := Nat.le_succ i
      have hc : edgeHomOfLE hij ≫ φ.unop = edgeHomOfLE (φ.unop.toOrderHom.monotone hij) := by
        apply SimplexCategory.Hom.ext
        ext k
        fin_cases k
        · change (φ.unop.toOrderHom ((edgeHomOfLE hij).toOrderHom 0)).val =
            ((edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).toOrderHom 0).val
          rw [edgeHomOfLE_toOrderHom_zero, edgeHomOfLE_toOrderHom_zero]
        · change (φ.unop.toOrderHom ((edgeHomOfLE hij).toOrderHom 1)).val =
            ((edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).toOrderHom 1).val
          rw [edgeHomOfLE_toOrderHom_one, edgeHomOfLE_toOrderHom_one]
      have hcomp : φ ≫ (edgeHomOfLE hij).op =
          (edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).op := by
        rw [← hc, op_comp, Quiver.Hom.op_unop]
      have h1 : (Z.map (edgeHomOfLE hij).op).app n ((Z.map φ).app n x) =
          (Z.map (edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).op).app n x := by
        rw [bisimp_map_comp_apply, hcomp]
      apply Subtype.ext
      let G : ComposableArrows (LevelCat (filteredColimCat D) n) m₂.unop.len :=
        ((levelwiseNerve.obj (filteredColimCat D)).map φ).app n
          (filteredColimToNerveApp D m₁ n x)
      refine h1.trans ?_
      have hG : (Z.map (edgeHomOfLE (φ.unop.toOrderHom.monotone hij)).op).app n x =
          (G.map' i (i + 1) (by omega) hi).val := rfl
      exact hG.trans
        (filteredColimCat_eqToHom_val D n _ _ (G.map' i (i + 1) (by omega) hi)).symm

private lemma bijective_filteredColimToNerve (m : ℕ) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (((filteredColimToNerve D).app (op ⦋m⦌)).app n) := by
  rcases n with ⟨n⟩
  let Z := colimit (D ⋙ levelwiseNerve)
  induction m with
  | zero =>
    constructor
    · intro x y h
      have h0 := congrArg (fun c : ComposableArrows (LevelCat (filteredColimCat D) (op n)) 0 ↦
        (c.obj 0).val) h
      have hc0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      have h1 : (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op x =
          (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op y := by
        change (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op
            ((Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op n) x) =
          (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op
            ((Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op n) y) at h0
        rw [hc0, op_id, Z.map_id] at h0
        simpa only [NatTrans.id_app, types_id_apply] using h0
      rw [← colim_zero_const_inv D (op n) x, ← colim_zero_const_inv D (op n) y, h1]
    · intro c_raw
      let c : ComposableArrows (LevelCat (filteredColimCat D) (op n)) 0 := c_raw
      let v : (Z.obj (op ⦋0⦌)).obj (op ⦋0⦌) := (c.obj 0).val
      refine ⟨(Z.obj (op ⦋0⦌)).map (SimplexCategory.const n ⦋0⦌ 0).op v, ?_⟩
      refine ComposableArrows.ext₀ ?_
      have hc0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      have hc1 : SimplexCategory.const ⦋0⦌ n 0 ≫ SimplexCategory.const n ⦋0⦌ 0 =
          𝟙 ⦋0⦌ := Subsingleton.elim _ _
      have hmap : (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op
          ((Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op n)
            ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const n ⦋0⦌ 0).op v)) = v := by
        rw [hc0, op_id, Z.map_id]
        change (Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ n 0).op
            ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const n ⦋0⦌ 0).op v) = v
        rw [← ConcreteCategory.comp_apply, ← (Z.obj (op ⦋0⦌)).map_comp, ← op_comp, hc1, op_id,
          (Z.obj (op ⦋0⦌)).map_id]
        rfl
      exact congrArg (LevelCat.mk (C := filteredColimCat D)) hmap
  | succ m ih =>
    let e01 : ⦋1⦌ ⟶ ⦋m + 1⦌ := edgeHomOfLE (Fin.zero_le (1 : Fin (m + 2)))
    constructor
    · intro x y h
      obtain ⟨j, c₁_raw, c₂_raw, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
        (isColimitEvalBisimp D (op ⦋m + 1⦌) (op n)) x y
      let c₁ : ComposableArrows (LevelCat (D.obj j) (op n)) (m + 1) := c₁_raw
      let c₂ : ComposableArrows (LevelCat (D.obj j) (op n)) (m + 1) := c₂_raw
      have hδ0_Z : (Z.map (SimplexCategory.δ (0 : Fin (m + 2))).op).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₁) =
          (Z.map (SimplexCategory.δ (0 : Fin (m + 2))).op).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₂) := by
        apply ih.1
        have hn1 := bisimp_naturality_apply (filteredColimToNerve D)
          (SimplexCategory.δ (0 : Fin (m + 2))).op (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₁)
        have hn2 := bisimp_naturality_apply (filteredColimToNerve D)
          (SimplexCategory.δ (0 : Fin (m + 2))).op (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₂)
        exact hn1.trans ((congrArg _ h).trans hn2.symm)
      have he01_Z : (Z.map e01.op).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₁) =
          (Z.map e01.op).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m + 1⦌)).app (op n) c₂) := by
        let proj : ((levelwiseNerve.obj (filteredColimCat D)).obj (op ⦋m + 1⦌)).obj (op n) →
            (Z.obj (op ⦋1⦌)).obj (op n) :=
          fun F : ComposableArrows (LevelCat (filteredColimCat D) (op n)) (m + 1) ↦
            (F.map (homOfLE (Fin.zero_le (1 : Fin (m + 2))))).val
        exact congrArg proj h
      have hδ0_ι : ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m⦌)).app (op n) c₁.δ₀ =
          ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋m⦌)).app (op n) c₂.δ₀ :=
        (colim_ι_naturality_apply D j (SimplexCategory.δ (0 : Fin (m + 2))).op (op n) c₁).trans
          (hδ0_Z.trans
            (colim_ι_naturality_apply D j (SimplexCategory.δ (0 : Fin (m + 2))).op (op n) c₂).symm)
      have he01_ι : ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app (op n)
          ((nerve (LevelCat (D.obj j) (op n))).map e01.op c₁) =
          ((colimit.ι (D ⋙ levelwiseNerve) j).app (op ⦋1⦌)).app (op n)
          ((nerve (LevelCat (D.obj j) (op n))).map e01.op c₂) :=
        (colim_ι_naturality_apply D j e01.op (op n) c₁).trans
          (he01_Z.trans (colim_ι_naturality_apply D j e01.op (op n) c₂).symm)
      obtain ⟨k₁, u₁, hu₁⟩ := (Types.FilteredColimit.isColimit_eq_iff'
        (isColimitEvalBisimp D (op ⦋m⦌) (op n)) _ _).mp hδ0_ι
      obtain ⟨k₂, u₂, hu₂⟩ := (Types.FilteredColimit.isColimit_eq_iff'
        (isColimitEvalBisimp D (op ⦋1⦌) (op n)) _ _).mp he01_ι
      let m' := IsFiltered.max k₁ k₂
      let f₁ : j ⟶ m' := u₁ ≫ IsFiltered.leftToMax k₁ k₂
      let f₂ : j ⟶ m' := u₂ ≫ IsFiltered.rightToMax k₁ k₂
      let k := IsFiltered.coeq f₁ f₂
      let w : j ⟶ k := f₁ ≫ IsFiltered.coeqHom f₁ f₂
      have hw : f₂ ≫ IsFiltered.coeqHom f₁ f₂ = w := (IsFiltered.coeq_condition f₁ f₂).symm
      refine (Types.FilteredColimit.isColimit_eq_iff'
        (isColimitEvalBisimp D (op ⦋m + 1⦌) (op n)) c₁ c₂).mpr ⟨k, w, ?_⟩
      have hw_δ0 : ComposableArrows.δ₀ (c₁ ⋙ levelCatFunctor (D.map w) (op n)) =
          ComposableArrows.δ₀ (c₂ ⋙ levelCatFunctor (D.map w) (op n)) :=
        (evalBisimp_map_comp D (op ⦋m⦌) (op n) f₁ (IsFiltered.coeqHom f₁ f₂) c₁.δ₀).trans <|
        (congrArg _
          ((evalBisimp_map_comp D (op ⦋m⦌) (op n) u₁ (IsFiltered.leftToMax k₁ k₂) c₁.δ₀).trans <|
            (congrArg _ hu₁).trans
            (evalBisimp_map_comp D (op ⦋m⦌) (op n) u₁
              (IsFiltered.leftToMax k₁ k₂) c₂.δ₀).symm)).trans
        (evalBisimp_map_comp D (op ⦋m⦌) (op n) f₁ (IsFiltered.coeqHom f₁ f₂) c₂.δ₀).symm
      have hw_e01 : ((nerve (LevelCat (D.obj k) (op n))).map e01.op
            (c₁ ⋙ levelCatFunctor (D.map w) (op n))) =
          ((nerve (LevelCat (D.obj k) (op n))).map e01.op
            (c₂ ⋙ levelCatFunctor (D.map w) (op n))) := by
        change ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) (op n)).map w
            ((nerve (LevelCat (D.obj j) (op n))).map e01.op c₁) =
          ((D ⋙ levelwiseNerve) ⋙ evalBisimp (op ⦋1⦌) (op n)).map w
            ((nerve (LevelCat (D.obj j) (op n))).map e01.op c₂)
        rw [← hw]
        exact (evalBisimp_map_comp D (op ⦋1⦌) (op n) f₂ (IsFiltered.coeqHom f₁ f₂) _).trans <|
          (congrArg _
            ((evalBisimp_map_comp D (op ⦋1⦌) (op n) u₂ (IsFiltered.rightToMax k₁ k₂) _).trans <|
              (congrArg _ hu₂).trans
              (evalBisimp_map_comp D (op ⦋1⦌) (op n) u₂
                (IsFiltered.rightToMax k₁ k₂) _).symm)).trans
          (evalBisimp_map_comp D (op ⦋1⦌) (op n) f₂ (IsFiltered.coeqHom f₁ f₂) _).symm
      let d₁ : ComposableArrows (LevelCat (D.obj k) (op n)) (m + 1) :=
        c₁ ⋙ levelCatFunctor (D.map w) (op n)
      let d₂ : ComposableArrows (LevelCat (D.obj k) (op n)) (m + 1) :=
        c₂ ⋙ levelCatFunctor (D.map w) (op n)
      have hobj0 : d₁.obj' 0 = d₂.obj' 0 := by
        have h0 := congrArg
          (fun d : ComposableArrows (LevelCat (D.obj k) (op n)) 1 ↦ d.obj 0) hw_e01
        change d₁.obj (e01.toOrderHom 0) = d₂.obj (e01.toOrderHom 0) at h0
        rwa [edgeHomOfLE_toOrderHom_zero] at h0
      refine ComposableArrows.ext_succ hobj0 hw_δ0 ?_
      have hmap01 : ((nerve (LevelCat (D.obj k) (op n))).map e01.op d₁).hom =
          eqToHom (congrArg
              (fun d : ComposableArrows (LevelCat (D.obj k) (op n)) 1 ↦ d.obj 0) hw_e01) ≫
            ((nerve (LevelCat (D.obj k) (op n))).map e01.op d₂).hom ≫
            eqToHom (congrArg
              (fun d : ComposableArrows (LevelCat (D.obj k) (op n)) 1 ↦ d.obj 1) hw_e01).symm :=
        Functor.congr_hom hw_e01 (homOfLE (Fin.zero_le (1 : Fin 2)))
      rw [nerve_map_edge01_hom d₁, nerve_map_edge01_hom d₂] at hmap01
      have hcancel : ∀ {C : Type u} [Category.{u} C] {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : C}
          (p₁ : a₁ = a₂) (p₂ : a₁ = a₃) (p₃ : a₃ = a₄)
          (q₁ : b₂ = b₁) (q₂ : b₄ = b₃) (q₃ : b₃ = b₁)
          {f : a₂ ⟶ b₂} {g : a₄ ⟶ b₄}
          (h : eqToHom p₁ ≫ f ≫ eqToHom q₁ =
            eqToHom p₂ ≫ (eqToHom p₃ ≫ g ≫ eqToHom q₂) ≫ eqToHom q₃),
          f = eqToHom (p₁.symm.trans (p₂.trans p₃)) ≫ g ≫
            eqToHom (q₂.trans (q₃.trans q₁.symm)) := by
        intro C _ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ p₁ p₂ p₃ q₁ q₂ q₃ f g h
        subst p₁ p₂ p₃ q₁ q₂ q₃
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
      exact hcancel _ _ _ _ _ _ hmap01
    · intro F_raw
      let F : ComposableArrows (LevelCat (filteredColimCat D) (op n)) (m + 1) := F_raw
      obtain ⟨y, hy⟩ := ih.2 F.δ₀
      obtain ⟨j₁, c₁_raw, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitEvalBisimp D (op ⦋m⦌) (op n)) y
      obtain ⟨j₂, e_raw, he⟩ := Types.jointly_surjective_of_isColimit
        (isColimitEvalBisimp D (op ⦋1⦌) (op n)) (F.map' 0 1).val
      let c₁ : ComposableArrows (LevelCat (D.obj j₁) (op n)) m := c₁_raw
      let e : ComposableArrows (LevelCat (D.obj j₂) (op n)) 1 := e_raw
      have hy' : ((filteredColimToNerve D).app (op ⦋m⦌)).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋m⦌)).app (op n) c₁) = F.δ₀ := hy
      have he' : ((colimit.ι (D ⋙ levelwiseNerve) j₂).app (op ⦋1⦌)).app (op n) e =
          (F.map' 0 1).val := he
      have hmatch : ((colimit.ι (D ⋙ levelwiseNerve) j₂).app (op ⦋0⦌)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (LevelCat.mk (e.obj 1).val)) =
          ((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋0⦌)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (LevelCat.mk (c₁.obj 0).val)) := by
        rw [← colimEdgeTgt_ι D j₂ (op n) e, he']
        have hF1 : colimEdgeTgt D (op n) (F.map' 0 1).val = (F.obj' 1).val :=
          (F.map' 0 1).property.2
        have hδ0 : (F.δ₀.obj 0).val = (F.obj' 1).val := rfl
        have hlhs : colimEdgeTgt D (op n) (F.map' 0 1).val =
            ((((filteredColimToNerve D).app (op ⦋m⦌)).app (op n)
              (((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋m⦌)).app (op n) c₁)).obj 0).val := by
          rw [hy', hδ0]
          exact hF1
        have h1 := colim_ι_naturality_apply D j₁ (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op (op n) c₁
        have h2 := sset_naturality_apply ((colimit.ι (D ⋙ levelwiseNerve) j₁).app (op ⦋0⦌))
          (SimplexCategory.const ⦋0⦌ n 0).op
          (((levelwiseNerve.obj (D.obj j₁)).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op).app
            (op n) c₁)
        exact hlhs.trans
          ((congrArg _ h1.symm).trans (h2.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))))
      obtain ⟨k, u₂, u₁, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff _
        (isColimitEvalBisimp D (op ⦋0⦌) (op ⦋0⦌))).mp hmatch
      let c₁' : ComposableArrows (LevelCat (D.obj k) (op n)) m :=
        c₁ ⋙ levelCatFunctor (D.map u₁) (op n)
      let e' : ComposableArrows (LevelCat (D.obj k) (op n)) 1 :=
        e ⋙ levelCatFunctor (D.map u₂) (op n)
      have hobj : e'.obj 1 = c₁'.left :=
        congrArg (fun c : ComposableArrows (LevelCat (D.obj k) (op ⦋0⦌)) 0 ↦
          LevelCat.mk (c.obj 0).val) hu
      let ck : ComposableArrows (LevelCat (D.obj k) (op n)) (m + 1) :=
        c₁'.precomp (e'.hom ≫ eqToHom hobj)
      refine ⟨((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck, ?_⟩
      have hδ0_eq : (((filteredColimToNerve D).app (op ⦋m + 1⦌)).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck)).δ₀ = F.δ₀ := by
        have hnat := bisimp_naturality_apply (filteredColimToNerve D)
          (SimplexCategory.δ (0 : Fin (m + 2))).op (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck)
        have h1 := colim_ι_naturality_apply D k (SimplexCategory.δ (0 : Fin (m + 2))).op (op n) ck
        have hck : ((levelwiseNerve.obj (D.obj k)).map
            (SimplexCategory.δ (0 : Fin (m + 2))).op).app (op n) ck = c₁' :=
          ComposableArrows.precomp_δ₀ c₁' (e'.hom ≫ eqToHom hobj)
        have hw1 := colim_ι_w_apply D u₁ (op ⦋m⦌) (op n) c₁
        exact hnat.symm.trans <|
          (congrArg (((filteredColimToNerve D).app (op ⦋m⦌)).app (op n))
            (h1.symm.trans
              ((congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m⦌)).app (op n)) hck).trans
                hw1))).trans hy'
      have he01_eq : (Z.map e01.op).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck) =
          (F.map' 0 1).val := by
        have h1 := colim_ι_naturality_apply D k e01.op (op n) ck
        have he0 : e01.toOrderHom 0 = 0 := edgeHomOfLE_toOrderHom_zero _
        have he1 : e01.toOrderHom 1 = 1 := edgeHomOfLE_toOrderHom_one _
        have hck0 : (((levelwiseNerve.obj (D.obj k)).map e01.op).app (op n) ck).left = e'.left :=
          congrArg ck.obj he0
        have hck1 : (((levelwiseNerve.obj (D.obj k)).map e01.op).app (op n) ck).right = e'.right :=
          (congrArg ck.obj he1).trans hobj.symm
        have hck : ((levelwiseNerve.obj (D.obj k)).map e01.op).app (op n) ck = e' := by
          refine ComposableArrows.ext₁ hck0 hck1 ?_
          refine (nerve_map_edge01_hom ck).trans ?_
          have hck01 : ck.map' 0 1 = e'.hom ≫ eqToHom hobj := rfl
          rw [hck01]
          have hEq : ∀ {C : Type u} [Category.{u} C] {a₁ a₂ b₁ b₂ b₃ : C}
              (p : a₁ = a₂) (q₁ : b₁ = b₂) (q₂ : b₂ = b₃) (f : a₂ ⟶ b₁),
              eqToHom p ≫ (f ≫ eqToHom q₁) ≫ eqToHom q₂ =
                eqToHom p ≫ f ≫ eqToHom (q₁.trans q₂) := by
            intro C _ a₁ a₂ b₁ b₂ b₃ p q₁ q₂ f
            subst p q₁ q₂
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hEq _ _ _ _
        exact h1.symm.trans <|
          (congrArg (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋1⦌)).app (op n)) hck).trans
            ((colim_ι_w_apply D u₂ (op ⦋1⦌) (op n) e).trans he')
      have h0_eq : ((((filteredColimToNerve D).app (op ⦋m + 1⦌)).app (op n)
          (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck)).obj' 0) =
          F.obj' 0 := by
        have h := congrArg (colimEdgeSrc D (op n)) he01_eq
        have hsrc_F : colimEdgeSrc D (op n) (F.map' 0 1).val = (F.obj' 0).val :=
          (F.map' 0 1).property.1
        have hsrc_lhs : colimEdgeSrc D (op n) ((Z.map e01.op).app (op n)
            (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck)) =
            ((((filteredColimToNerve D).app (op ⦋m + 1⦌)).app (op n)
              (((colimit.ι (D ⋙ levelwiseNerve) k).app (op ⦋m + 1⦌)).app (op n) ck)).obj'
              0).val := by
          dsimp [colimEdgeSrc, filteredColimToNerve, filteredColimToNerveApp, Z]
          rw [bisimp_map_comp_apply, ← op_comp, δ₁_comp_edgeHomOfLE]
          rfl
        exact congrArg (LevelCat.mk (C := filteredColimCat D))
          (hsrc_lhs.symm.trans (h.trans hsrc_F))
      refine ComposableArrows.ext_succ h0_eq hδ0_eq ?_
      apply Subtype.ext
      refine he01_eq.trans ?_
      exact (filteredColimCat_eqToHom_val D (op n) _ _ _).symm

/-- Natural isomorphism `colimit (D ⋙ levelwiseNerve) ≅ levelwiseNerve.obj (filteredColimCat D)`
for every `u`-small filtered diagram `D`. -/
private noncomputable def filteredColimIso :
    colimit (D ⋙ levelwiseNerve) ≅ levelwiseNerve.obj (filteredColimCat D) := by
  have : IsIso (filteredColimToNerve D) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact bijective_filteredColimToNerve D m.unop.len n
  exact asIso (filteredColimToNerve D)

/-- `levelwiseNerve` preserves `u`-small filtered colimits of shape `J`. -/
instance instPreservesColimitsOfShapeLevelwiseNerve :
    PreservesColimitsOfShape J levelwiseNerve.{u} where
  preservesColimit {D} := by
    let c : Cocone D :=
      { pt := filteredColimCat D
        ι :=
          { app j := fullyFaithfulLevelwiseNerve.preimage
              (colimit.ι (D ⋙ levelwiseNerve) j ≫ (filteredColimIso D).hom)
            naturality {j k} u := by
              apply levelwiseNerve.map_injective
              simp only [Functor.map_comp, Functor.const_obj_map,
                Functor.FullyFaithful.map_preimage]
              have hid : levelwiseNerve.{u}.map (𝟙 (filteredColimCat D)) = 𝟙 _ :=
                levelwiseNerve.{u}.map_id (filteredColimCat D)
              rw [hid]
              exact (colimit.w_assoc (D ⋙ levelwiseNerve) u (filteredColimIso D).hom).trans
                (Category.comp_id _).symm } }
    have hmapIso : levelwiseNerve.mapCocone c ≅ colimit.cocone (D ⋙ levelwiseNerve) :=
      Cocone.ext (filteredColimIso D).symm fun j ↦ by
        dsimp [c]
        simp only [Functor.FullyFaithful.map_preimage, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
    have hmapColim : IsColimit (levelwiseNerve.mapCocone c) :=
      IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ levelwiseNerve)) hmapIso.symm
    have hc : IsColimit c :=
      { desc s := fullyFaithfulLevelwiseNerve.preimage
          (hmapColim.desc (levelwiseNerve.mapCocone s))
        fac s j := by
          apply levelwiseNerve.map_injective
          simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage]
          exact hmapColim.fac (levelwiseNerve.mapCocone s) j
        uniq s m hm := by
          apply levelwiseNerve.map_injective
          simp only [Functor.FullyFaithful.map_preimage]
          exact hmapColim.uniq (levelwiseNerve.mapCocone s) (levelwiseNerve.map m) fun j ↦ by
            dsimp [Functor.mapCocone]
            rw [← levelwiseNerve.map_comp, hm j] }
    exact preservesColimit_of_preserves_colimit_cocone hc hmapColim

/-- `levelwiseNerve` preserves all `u`-small filtered colimits. -/
instance instPreservesFilteredColimitsOfSizeLevelwiseNerve :
    PreservesFilteredColimitsOfSize.{u, u} levelwiseNerve.{u} where
  preserves_filtered_colimits _ _ _ := inferInstance

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `levelwiseNerve` is `ℵ₀`-accessible. -/
instance instIsCardinalAccessibleLevelwiseNerve :
    levelwiseNerve.{u}.IsCardinalAccessible Cardinal.aleph0.{u} := by
  change levelwiseNerve.{u}.IsFinitelyAccessible.{u}
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  exact inferInstance

end FilteredAccessibility

/-! ### 2. Local Presentability and the Small Object Argument -/

section LocalPresentability

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `SSet.{u}` is locally finitely (`ℵ₀`-)presentable. -/
instance instIsCardinalLocallyPresentableSSet :
    IsCardinalLocallyPresentable SSet.{u} Cardinal.aleph0.{u} := by
  let e : ((AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ Type u) ≌ SSet.{u} :=
    (AsSmall.equiv.{0, 0, u} (C := SimplexCategory)).op.congrLeft.symm
  exact e.isCardinalLocallyPresentable Cardinal.aleph0.{u}

/-- `SimplicialObject SSet.{u}` is locally finitely (`ℵ₀`-)presentable. -/
instance instIsCardinalLocallyPresentableSimplicialObjectSSet :
    IsCardinalLocallyPresentable (SimplicialObject SSet.{u}) Cardinal.aleph0.{u} := by
  let e : ((AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ≌ SimplicialObject SSet.{u} :=
    (AsSmall.equiv.{0, 0, u} (C := SimplexCategory)).op.congrLeft.symm
  exact e.isCardinalLocallyPresentable Cardinal.aleph0.{u}

/-- `EnrichedCat.{u, u + 1, u} SSet.{u}` is locally finitely (`ℵ₀`-)presentable. -/
instance instIsCardinalLocallyPresentableEnrichedCatSSet :
    IsCardinalLocallyPresentable (EnrichedCat.{u, u + 1, u} SSet.{u}) Cardinal.aleph0.{u} :=
  levelwiseAdj.{u}.isCardinalLocallyPresentable Cardinal.aleph0.{u}

/-- `EnrichedCat.{u, u + 1, u} SSet.{u}` is locally `u`-presentable. -/
theorem isLocallyPresentable_enrichedCatSSet :
    IsLocallyPresentable.{u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  ⟨Cardinal.aleph0.{u}, Cardinal.fact_isRegular_aleph0, inferInstance⟩

instance instIsLocallyPresentableEnrichedCatSSet :
    IsLocallyPresentable.{u} (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  isLocallyPresentable_enrichedCatSSet

/-- Every `u`-small morphism property on `EnrichedCat.{u, u + 1, u} SSet.{u}` permits the small
object argument in universe `u`. -/
theorem hasSmallObjectArgument_enrichedCatSSet
    (I : MorphismProperty (EnrichedCat.{u, u + 1, u} SSet.{u})) [I.IsSmall.{u}] :
    MorphismProperty.HasSmallObjectArgument.{u} I := by
  classical
  let ι : Type u := Shrink.{u} I.toSet
  let e : ι ≃ I.toSet := (equivShrink I.toSet).symm
  have hpres (i : ι) : IsPresentable.{u} (e i).1.left := inferInstance
  let κObj : ι → Cardinal.{u} := fun i ↦ (hpres i).exists_cardinal.choose
  have hκReg (i : ι) : Fact (κObj i).IsRegular := (hpres i).exists_cardinal.choose_spec.choose
  have hκPres (i : ι) : IsCardinalPresentable (e i).1.left (κObj i) :=
    (hpres i).exists_cardinal.choose_spec.choose_spec
  obtain ⟨κ₀, hκ₀Reg, hκ₀⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall (fun i : ι ↦ (κObj i).ord.ToType)
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} κ₀)
  have hκInf : Cardinal.aleph0.{u} ≤ max Cardinal.aleph0.{u} κ₀ := le_max_left _ _
  have hκIsReg : κ.IsRegular := Cardinal.isRegular_succ hκInf
  have : Fact κ.IsRegular := ⟨hκIsReg⟩
  have hκPos : 0 < κ.ord := by
    rw [Cardinal.ord_pos]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (hκInf.trans (Order.le_succ _))
  let : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκPos.ne'
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot κ.ord.ToType
  refine
    PaperLib.CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isCardinalPresentable.{u}
      I κ fun {A B} f hf ↦ ?_
  let i : ι := e.symm ⟨Arrow.mk f, hf⟩
  have heq : (e i).1.left = A := congrArg (fun x : I.toSet ↦ x.1.left) (e.apply_symm_apply _)
  have hlt : κObj i < κ₀ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] using hκ₀ i
  have hle : κObj i ≤ κ := hlt.le.trans ((le_max_right _ _).trans (Order.le_succ _))
  have : Fact (κObj i).IsRegular := hκReg i
  have : IsCardinalPresentable (e i).1.left (κObj i) := hκPres i
  have : IsCardinalPresentable (e i).1.left κ := isCardinalPresentable_of_le (e i).1.left hle
  exact heq ▸ this

end LocalPresentability

/-! ### 3. Empty, Point, and Free Two-Object Simplicial Categories -/

section GeneratingCategories

/-- The empty simplicial set in universe `u`. -/
@[expose] def emptySSet : SSet.{u} where
  obj _ := PEmpty.{u + 1}
  map _ := ↾PEmpty.elim

/-- The two-object indexing type `{src, tgt}` in universe `u` for `twoObjCat K` (`U(K)`). -/
inductive TwoObj : Type u
  | src
  | tgt
  deriving DecidableEq

/-- The empty simplicially enriched category `∅`. -/
@[expose] def emptyEnrichedCat : EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := PEmpty.{u + 1}
  str :=
    { Hom a := PEmpty.elim a
      id a := PEmpty.elim a
      comp a := PEmpty.elim a
      id_comp a := PEmpty.elim a
      comp_id a := PEmpty.elim a
      assoc a := PEmpty.elim a }

/-- The terminal (one-object, discrete) simplicially enriched category `*`. -/
@[expose] def ptEnrichedCat : EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := PUnit.{u + 1}
  str :=
    { Hom _ _ := 𝟙_ SSet.{u}
      id _ := 𝟙 (𝟙_ SSet.{u})
      comp _ _ _ := (λ_ (𝟙_ SSet.{u})).hom
      id_comp _ _ := by
        refine NatTrans.ext (funext fun _ ↦ ?_)
        ext x; rfl
      comp_id _ _ := by
        refine NatTrans.ext (funext fun _ ↦ ?_)
        ext x; rfl
      assoc _ _ _ _ := by
        refine NatTrans.ext (funext fun _ ↦ ?_)
        ext p; rfl }

/-- The unique morphism `emptyEnrichedCat ⟶ C` for any simplicially enriched category `C`. -/
@[expose] def emptyEnrichedCatTo (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    emptyEnrichedCat.{u} ⟶ C where
  obj := PEmpty.elim
  map a := PEmpty.elim a
  map_id a := PEmpty.elim a
  map_comp a := PEmpty.elim a

/-- Any morphism out of `emptyEnrichedCat` equals `emptyEnrichedCatTo`. -/
lemma emptyEnrichedCatTo_eq {C : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (F : emptyEnrichedCat.{u} ⟶ C) : F = emptyEnrichedCatTo C :=
  EnrichedFunctor.ext SSet.{u} (fun a ↦ PEmpty.elim a) (fun a ↦ PEmpty.elim a)

/-- Universal property of `ptEnrichedCat`: functors `ptEnrichedCat ⟶ C` correspond to objects
of `C`. -/
@[expose] def ptEnrichedCatHomEquiv (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (ptEnrichedCat.{u} ⟶ C) ≃ C where
  toFun F := F.obj PUnit.unit
  invFun x :=
    { obj _ := x
      map _ _ := eId SSet.{u} x
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        refine NatTrans.ext (funext fun n ↦ ?_)
        ext ⟨⟨⟩, ⟨⟩⟩
        exact (Category.id_comp
          (𝟙 (LevelCat.mk x : LevelCat C n))).symm }
  left_inv F := by
    refine EnrichedFunctor.ext SSet.{u} (fun ⟨⟩ ↦ rfl) fun ⟨⟩ ⟨⟩ ↦ ?_
    exact (Category.comp_id _).trans
      ((F.map_id PUnit.unit).symm.trans (Category.id_comp _))
  right_inv _ := rfl

@[simp] lemma ptEnrichedCatHomEquiv_apply (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (F : ptEnrichedCat.{u} ⟶ C) :
    ptEnrichedCatHomEquiv C F = F.obj PUnit.unit := rfl

@[simp] lemma ptEnrichedCatHomEquiv_symm_obj (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (x : C) (u : ptEnrichedCat.{u}) :
    ((ptEnrichedCatHomEquiv C).symm x).obj u = x := rfl

/-- The two-object simplicially enriched category `U(K)` generated by a simplicial set `K`:
`Hom(src, src) = Hom(tgt, tgt) = Δ[0]`, `Hom(src, tgt) = K`, and `Hom(tgt, src) = ∅`. -/
@[expose] def twoObjCat (K : SSet.{u}) : EnrichedCat.{u, u + 1, u} SSet.{u} where
  α := TwoObj.{u}
  str :=
    { Hom
      | .src, .src => 𝟙_ SSet.{u}
      | .tgt, .tgt => 𝟙_ SSet.{u}
      | .src, .tgt => K
      | .tgt, .src => emptySSet.{u}
      id
      | .src => 𝟙 (𝟙_ SSet.{u})
      | .tgt => 𝟙 (𝟙_ SSet.{u})
      comp
      | .src, .src, .src => (λ_ (𝟙_ SSet.{u})).hom
      | .src, .src, .tgt => (λ_ K).hom
      | .src, .tgt, .tgt => (ρ_ K).hom
      | .tgt, .tgt, .tgt => (λ_ (𝟙_ SSet.{u})).hom
      | .src, .tgt, .src => { app _ := ↾fun p ↦ PEmpty.elim p.2 }
      | .tgt, .src, .src => { app _ := ↾fun p ↦ PEmpty.elim p.1 }
      | .tgt, .src, .tgt => { app _ := ↾fun p ↦ PEmpty.elim p.1 }
      | .tgt, .tgt, .src => { app _ := ↾fun p ↦ PEmpty.elim p.2 }
      id_comp a b := by
        cases a <;> cases b <;> refine NatTrans.ext (funext fun _ ↦ ?_)
        · ext x; rfl
        · ext x; rfl
        · ext x; exact PEmpty.elim x
        · ext x; rfl
      comp_id a b := by
        cases a <;> cases b <;> refine NatTrans.ext (funext fun _ ↦ ?_)
        · ext x; rfl
        · ext x; rfl
        · ext x; exact PEmpty.elim x
        · ext x; rfl
      assoc a b c d := by
        cases a <;> cases b <;> cases c <;> cases d <;>
          refine NatTrans.ext (funext fun _ ↦ ?_) <;>
          (ext p; first
            | rfl
            | exact PEmpty.elim p.1
            | exact PEmpty.elim p.2.1
            | exact PEmpty.elim p.2.2) }

/-- Functor `U : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u}` sending `K` to `twoObjCat K`. -/
@[expose] def twoObjCatFunctor : SSet.{u} ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} where
  obj := twoObjCat
  map {K L} f :=
    { obj a := a
      map
      | .src, .src => 𝟙 _
      | .tgt, .tgt => 𝟙 _
      | .src, .tgt => f
      | .tgt, .src => 𝟙 _
      map_id a := by cases a <;> exact Category.comp_id _
      map_comp a b c := by
        cases a <;> cases b <;> cases c <;>
          refine NatTrans.ext (funext fun _ ↦ ?_) <;>
          (ext p; rfl) }
  map_id K := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
    cases a <;> cases b <;> exact Category.comp_id _
  map_comp f g := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
    cases a <;> cases b <;> exact Category.comp_id _

@[simp] lemma twoObjCatFunctor_obj (K : SSet.{u}) :
    twoObjCatFunctor.obj K = twoObjCat K := rfl

/-- Universal property of `twoObjCat K` (`U(K)`): simplicial functors `twoObjCat K ⟶ C`
correspond bijectively to pairs of objects `(x, y)` of `C` with a map `K ⟶ (x ⟶[SSet.{u}] y)`. -/
@[expose] def twoObjCatHomEquiv (K : SSet.{u}) (C : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (twoObjCat K ⟶ C) ≃ Σ (x y : C), (K ⟶ (x ⟶[SSet.{u}] y)) where
  toFun F := ⟨F.obj .src, F.obj .tgt, F.map .src .tgt⟩
  invFun d :=
    { obj
      | .src => d.1
      | .tgt => d.2.1
      map
      | .src, .src => eId SSet.{u} d.1
      | .tgt, .tgt => eId SSet.{u} d.2.1
      | .src, .tgt => d.2.2
      | .tgt, .src =>
          { app _ := ↾PEmpty.elim
            naturality _ _ _ := by ext x; exact PEmpty.elim x }
      map_id a := by cases a <;> exact Category.id_comp _
      map_comp a b c := by
        cases a <;> cases b <;> cases c <;> refine NatTrans.ext (funext fun n ↦ ?_)
        · ext ⟨⟨⟩, ⟨⟩⟩
          exact (Category.id_comp (𝟙 (LevelCat.mk d.1 : LevelCat C n))).symm
        · ext ⟨⟨⟩, k⟩
          exact (@Category.id_comp (LevelCat C n) _
            (LevelCat.mk d.1) (LevelCat.mk d.2.1) (d.2.2.app n k)).symm
        · ext ⟨_, p⟩; exact PEmpty.elim p
        · ext ⟨k, ⟨⟩⟩
          exact (@Category.comp_id (LevelCat C n) _
            (LevelCat.mk d.1) (LevelCat.mk d.2.1) (d.2.2.app n k)).symm
        · ext ⟨p, _⟩; exact PEmpty.elim p
        · ext ⟨p, _⟩; exact PEmpty.elim p
        · ext ⟨_, p⟩; exact PEmpty.elim p
        · ext ⟨⟨⟩, ⟨⟩⟩
          exact (Category.id_comp (𝟙 (LevelCat.mk d.2.1 : LevelCat C n))).symm }
  left_inv F := by
    refine EnrichedFunctor.ext SSet.{u} (fun a ↦ by cases a <;> rfl) fun a b ↦ ?_
    cases a <;> cases b
    · exact (Category.comp_id _).trans ((F.map_id .src).symm.trans (Category.id_comp _))
    · exact Category.comp_id _
    · refine NatTrans.ext (funext fun _ ↦ ?_)
      ext x; exact PEmpty.elim x
    · exact (Category.comp_id _).trans ((F.map_id .tgt).symm.trans (Category.id_comp _))
  right_inv _ := rfl

@[simp] lemma twoObjCatHomEquiv_apply (K : SSet.{u}) (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (F : twoObjCat K ⟶ C) :
    twoObjCatHomEquiv K C F = ⟨F.obj .src, F.obj .tgt, F.map .src .tgt⟩ := rfl

@[simp] lemma twoObjCatHomEquiv_symm_obj_src (K : SSet.{u})
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (d : Σ (x y : C), (K ⟶ (x ⟶[SSet.{u}] y))) :
    ((twoObjCatHomEquiv K C).symm d).obj .src = d.1 := rfl

@[simp] lemma twoObjCatHomEquiv_symm_obj_tgt (K : SSet.{u})
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (d : Σ (x y : C), (K ⟶ (x ⟶[SSet.{u}] y))) :
    ((twoObjCatHomEquiv K C).symm d).obj .tgt = d.2.1 := rfl

@[simp] lemma twoObjCatHomEquiv_symm_map_src_tgt (K : SSet.{u})
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (d : Σ (x y : C), (K ⟶ (x ⟶[SSet.{u}] y))) :
    ((twoObjCatHomEquiv K C).symm d).map .src .tgt = d.2.2 := rfl

lemma twoObjCatHomEquiv_naturality_left {K L : SSet.{u}}
    (C : EnrichedCat.{u, u + 1, u} SSet.{u}) (g : K ⟶ L) (F : twoObjCat L ⟶ C) :
    twoObjCatHomEquiv K C (twoObjCatFunctor.map g ≫ F) =
      ⟨(twoObjCatHomEquiv L C F).1, (twoObjCatHomEquiv L C F).2.1,
        g ≫ (twoObjCatHomEquiv L C F).2.2⟩ := by
  refine (congrArg (twoObjCatHomEquiv K C)
    (EnrichedCat.comp_eq (twoObjCatFunctor.map g) F)).trans ?_
  dsimp only [EnrichedFunctor.comp, twoObjCatHomEquiv, Equiv.coe_fn_mk, twoObjCatFunctor]
  rfl

lemma twoObjCatHomEquiv_naturality_right (K : SSet.{u})
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : twoObjCat K ⟶ C) (H : C ⟶ D) :
    twoObjCatHomEquiv K D (F ≫ H) =
      ⟨H.obj (twoObjCatHomEquiv K C F).1, H.obj (twoObjCatHomEquiv K C F).2.1,
        (twoObjCatHomEquiv K C F).2.2 ≫ H.map _ _⟩ := by
  refine (congrArg (twoObjCatHomEquiv K D) (EnrichedCat.comp_eq F H)).trans ?_
  dsimp only [EnrichedFunctor.comp, twoObjCatHomEquiv, Equiv.coe_fn_mk]
  rfl

end GeneratingCategories

end CategoryTheory.EnrichedCat
