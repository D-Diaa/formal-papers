module

public import PaperLib.AlgebraicTopology.Quasicategory.Limit
public import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration

/-!
# Mapping Space Whiskering and Coherent Inverse Spaces in Quasicategories

This module develops two general homotopy-coherent infrastructure packages for quasicategories and
Kan complexes in `SSet`:

1. **Anodyne precomposition trivial Kan fibrations and coherent inverse-data spaces**:
   - `SSet.rlp_monomorphisms_fromPreimage_of_rlp`,
     `SSet.rlp_monomorphisms_fiber_to_stdSimplex_zero`,
     `SSet.kanComplex_fiber_of_rlp_monomorphisms`,
     `SSet.isWeaklyContractible_fiber_of_rlp_monomorphisms`: fibers of trivial Kan fibrations over
     any vertex are weakly contractible Kan complexes.
   - `SSet.rlp_monomorphisms_pre_app_of_anodyne`, `SSet.rlp_monomorphisms_pre_horn_ι_app`,
     `SSet.isWeaklyContractible_fiber_pre_app_of_anodyne`: precomposition on internal homs into a
     Kan complex along any anodyne extension is a trivial Kan fibration with weakly contractible
     fibers.
   - `SSet.eqSpace`, `SSet.adjSpace`, `SSet.adjSpaceProj`, `SSet.invDataSpace`: for any
     quasicategory `C`, the space `eqSpace C = (ihom Δ[1]).obj (C.core : SSet)` of equivalences and
     the inverse-data fibration `adjSpaceProj C : adjSpace C ⟶ eqSpace C`, together with proofs that
     `adjSpaceProj C` is a trivial Kan fibration and that each fiber `invDataSpace C v` is a weakly
     contractible Kan complex.
   - `SSet.coherentAdjSpace`, `SSet.coherentAdjSpaceProj`, `SSet.coherentInvDataSpace`: coherent
     single-inverse refinement obtained from the two-step anodyne cobase change along
     `Λ[2, 0] ↪ Δ[2]` and `Λ[3, 0] ↪ Δ[3]`, whose vertices over any equivalence edge `f` carry a
     single shared inverse edge `g` together with both composition structures `Edge.InvStruct f`.

2. **Simplicial pre-composition, post-composition, and whiskering on right mapping spaces**:
   - `SSet.RightFibration.fiberPullback`: contravariant simplicial transport of fibers `(fiber q x)`
     to `(fiber q x')` along any edge `a : B.Edge x' x` for a right fibration `q : P ⟶ B`.
   - `SSet.rightMappingSpace.postcomp`, `SSet.rightMappingSpace.precomp`,
     `SSet.rightMappingSpace.whisker`: simplicial post-composition, pre-composition, and two-sided
     whiskering morphisms on `C.rightMappingSpace x y` in a quasicategory `C`, normalized to `𝟙` on
     identity edges, commuting with all simplicial face and degeneracy operators, lifting
     composition triangles `Edge.CompStruct` on vertices, and inducing composition in
     `C.HomotopyCategory` on connected components `π₀`.
-/

public noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Fibers of Trivial Fibrations and Anodyne Precomposition -/

section AnodynePrecomposition

/-- Base change of a trivial fibration `p : X ⟶ Y` over any subcomplex `A` of `Y` is a trivial
fibration. -/
theorem rlp_monomorphisms_fromPreimage_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (A : Y.Subcomplex) :
    (monomorphisms SSet.{u}).rlp (A.fromPreimage p) := by
  intro P Q i hi
  have := hp i hi
  infer_instance

/-- If `p : X ⟶ Y` has the right lifting property against all monomorphisms, then for every vertex
`y : Y _⦋0⦌`, the unique morphism `fiber p y ⟶ Δ[0]` has the right lifting property against all
monomorphisms. -/
theorem rlp_monomorphisms_fiber_to_stdSimplex_zero {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber p y : SSet.{u})) := by
  have hfib_ι : (fiber p y).ι ≫ p = SSet.const y := by
    rw [← range_le_fiber_iff]
    rintro _ _ ⟨z, rfl⟩
    exact z.2
  intro A B i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have := hp i hi
  have sq' : CommSq (t ≫ (fiber p y).ι) i p (SSet.const y) :=
    ⟨by rw [Category.assoc, hfib_ι, comp_const, comp_const]⟩
  exact ⟨⟨{ l := Subcomplex.lift sq'.lift ((range_le_fiber_iff _ p y).2 sq'.fac_right)
            fac_left := by
              rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
            fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩

/-- Every fiber of a trivial fibration `p : X ⟶ Y` over a vertex `y : Y _⦋0⦌` is a Kan complex. -/
theorem kanComplex_fiber_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) :
    KanComplex (fiber p y : SSet.{u}) := by
  have : Fibration p := (rlp_monomorphisms_iff.1 hp).1
  infer_instance

/-- Every fiber of a trivial fibration `p : X ⟶ Y` over a vertex `y : Y _⦋0⦌` is weakly
contractible. -/
theorem isWeaklyContractible_fiber_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) :
    IsWeaklyContractible (fiber p y : SSet.{u}) := by
  have : KanComplex (fiber p y : SSet.{u}) := kanComplex_fiber_of_rlp_monomorphisms hp y
  exact (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible
    (fiber p y : SSet.{u})).1 (rlp_monomorphisms_fiber_to_stdSimplex_zero hp y)

/-- Every fiber of a trivial fibration `p : X ⟶ Y` over a vertex `y : Y _⦋0⦌` has at least one
vertex. -/
theorem nonempty_fiber_obj₀_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) :
    Nonempty ((fiber p y : SSet.{u}) _⦋0⦌) := by
  have := isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_fiber_to_stdSimplex_zero hp y)
  exact ⟨(section_ (stdSimplex.isTerminalObj₀.from (fiber p y : SSet.{u}))).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)⟩

/-- For any Kan complex `K` and any anodyne extension `j : A ⟶ B`, the precomposition morphism
`(MonoidalClosed.pre j).app K : (ihom B).obj K ⟶ (ihom A).obj K` is a trivial Kan fibration (has
the right lifting property against all monomorphisms). -/
theorem rlp_monomorphisms_pre_app_of_anodyne {A B K : SSet.{u}} [KanComplex K]
    {j : A ⟶ B} (hj : anodyneExtensions j) :
    (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre j).app K) := by
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom j
    (terminal.from K) terminalIsTerminal
  change (monomorphisms SSet.{u}).rlp sq₁₃.π
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j ∂Δ[n].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  exact anodyneExtensions_pushoutObjObjι' sq₁₂ hj (terminal.from K)
    (HomotopicalAlgebra.mem_fibrations (terminal.from K))

/-- Precomposition along any horn inclusion `Λ[m + 1, k].ι` into a Kan complex `K` is a trivial Kan
fibration. -/
theorem rlp_monomorphisms_pre_horn_ι_app (K : SSet.{u}) [KanComplex K]
    {m : ℕ} (k : Fin (m + 2)) :
    (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre Λ[m + 1, k].ι).app K) :=
  rlp_monomorphisms_pre_app_of_anodyne (anodyneExtensions.horn_ι k)

/-- Precomposition along any anodyne extension into a Kan complex `K` is a split epimorphism. -/
theorem isSplitEpi_pre_app_of_anodyne {A B K : SSet.{u}} [KanComplex K]
    {j : A ⟶ B} (hj : anodyneExtensions j) :
    IsSplitEpi ((MonoidalClosed.pre j).app K) :=
  isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_pre_app_of_anodyne hj)

/-- For any Kan complex `K`, any anodyne extension `j : A ⟶ B`, and any diagram `v` in
`((ihom A).obj K) _⦋0⦌`, the fiber of `(MonoidalClosed.pre j).app K` over `v` is a weakly
contractible Kan complex. -/
theorem isWeaklyContractible_fiber_pre_app_of_anodyne {A B K : SSet.{u}} [KanComplex K]
    {j : A ⟶ B} (hj : anodyneExtensions j) (v : ((ihom A).obj K) _⦋0⦌) :
    KanComplex (fiber ((MonoidalClosed.pre j).app K) v : SSet.{u}) ∧
      IsWeaklyContractible (fiber ((MonoidalClosed.pre j).app K) v : SSet.{u}) :=
  let hp := rlp_monomorphisms_pre_app_of_anodyne (K := K) hj
  ⟨kanComplex_fiber_of_rlp_monomorphisms hp v,
    isWeaklyContractible_fiber_of_rlp_monomorphisms hp v⟩

end AnodynePrecomposition

/-! ### 2. Equivalence Spaces and Coherent Inverse-Data Trivial Fibrations -/

section CoherentInverses

/-- The simplicial set `Eq(C) = Map_sSet(Δ[1], C.core)` of equivalences in a simplicial set `C`. -/
abbrev eqSpace (C : SSet.{u}) : SSet.{u} :=
  (ihom (Δ[1] : SSet.{u})).obj (C.core : SSet.{u})

theorem eqSpace_def (C : SSet.{u}) :
    eqSpace C = (ihom (Δ[1] : SSet.{u})).obj (C.core : SSet.{u}) := by
  rfl

instance instKanComplexEqSpace (C : SSet.{u}) [Quasicategory C] : KanComplex (eqSpace C) :=
  inferInstance

/-- The `1`-simplex of `C.core` determined by an equivalence edge `f : C.Edge x y`. -/
def coreSimplexOfIsEquivalence {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) : (C.core : SSet.{u}) _⦋1⦌ :=
  ⟨f.edge, (Edge.edge_mem_core_iff f).2 hf⟩

theorem coreSimplexOfIsEquivalence_def {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) :
    coreSimplexOfIsEquivalence hf = ⟨f.edge, (Edge.edge_mem_core_iff f).2 hf⟩ := by
  rfl

@[simp]
lemma coreSimplexOfIsEquivalence_coe {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) :
    (coreSimplexOfIsEquivalence hf).1 = f.edge := by
  rfl

/-- Vertex of `eqSpace C` associated to an equivalence edge `f : C.Edge x y`. -/
def eqSpaceVertex {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) : (eqSpace C) _⦋0⦌ :=
  (ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u})).symm
    (yonedaEquiv.symm (coreSimplexOfIsEquivalence hf))

theorem eqSpaceVertex_def {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) :
    eqSpaceVertex hf =
      (ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u})).symm
        (yonedaEquiv.symm (coreSimplexOfIsEquivalence hf)) := by
  rfl

@[simp]
lemma ihomObj₀Equiv_eqSpaceVertex {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) :
    ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u}) (eqSpaceVertex hf) =
      yonedaEquiv.symm (coreSimplexOfIsEquivalence hf) := by
  rw [eqSpaceVertex_def, Equiv.apply_symm_apply]

/-- Universal outer-horn collapse `Λ[2, 0] ⟶ Δ[1]` sending face `δ 2` (edge `(0, 1)`) to `𝟙 Δ[1]`
and face `δ 1` (edge `(0, 2)`) to the constant edge at `0`. -/
def leftInvHornCollapse : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] := by
  let f : ∀ (j : Fin 3), j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun j _ ↦
    if (j : ℕ) = 2 then 𝟙 Δ[1]
    else SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have hf : horn.IsCompatible (i := (0 : Fin 3)) f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjk_eq : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    rcases hjk_eq with ⟨rfl, rfl⟩
    dsimp [f]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    rfl
  exact hf.desc

@[reassoc (attr := simp)]
lemma horn_ι_two_leftInvHornCollapse :
    horn.ι (0 : Fin 3) 2 (by decide) ≫ leftInvHornCollapse.{u} = 𝟙 Δ[1] := by
  unfold leftInvHornCollapse
  rw [horn.IsCompatible.ι_desc]
  rfl

@[reassoc (attr := simp)]
lemma horn_ι_one_leftInvHornCollapse :
    horn.ι (0 : Fin 3) 1 (by decide) ≫ leftInvHornCollapse.{u} =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  unfold leftInvHornCollapse
  rw [horn.IsCompatible.ι_desc]
  rfl

/-- Universal outer-horn collapse `Λ[2, 2] ⟶ Δ[1]` sending face `δ 0` (edge `(1, 2)`) to `𝟙 Δ[1]`
and face `δ 1` (edge `(0, 2)`) to the constant edge at `1`. -/
def rightInvHornCollapse : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] := by
  let f : ∀ (j : Fin 3), j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun j _ ↦
    if (j : ℕ) = 0 then 𝟙 Δ[1]
    else SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
  have hf : horn.IsCompatible (i := (2 : Fin 3)) f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjk_eq : j = 0 ∧ k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
    rcases hjk_eq with ⟨rfl, rfl⟩
    dsimp [f]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    rfl
  exact hf.desc

@[reassoc (attr := simp)]
lemma horn_ι_zero_rightInvHornCollapse :
    horn.ι (2 : Fin 3) 0 (by decide) ≫ rightInvHornCollapse.{u} = 𝟙 Δ[1] := by
  unfold rightInvHornCollapse
  rw [horn.IsCompatible.ι_desc]
  rfl

@[reassoc (attr := simp)]
lemma horn_ι_one_rightInvHornCollapse :
    horn.ι (2 : Fin 3) 1 (by decide) ≫ rightInvHornCollapse.{u} =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
  unfold rightInvHornCollapse
  rw [horn.IsCompatible.ι_desc]
  rfl

/-- Left-inverse horn structure morphism `eqSpace C ⟶ Map_sSet(Λ[2, 0], C.core)` sending `f` to
`(f, id_{s(f)})`. -/
def leftInvHornMap (C : SSet.{u}) :
    eqSpace C ⟶ (ihom (Λ[2, 0] : SSet.{u})).obj (C.core : SSet.{u}) :=
  (MonoidalClosed.pre leftInvHornCollapse).app (C.core : SSet.{u})

theorem leftInvHornMap_def (C : SSet.{u}) :
    leftInvHornMap C = (MonoidalClosed.pre leftInvHornCollapse).app (C.core : SSet.{u}) := by
  rfl

/-- Right-inverse horn structure morphism `eqSpace C ⟶ Map_sSet(Λ[2, 2], C.core)` sending `f` to
`(f, id_{t(f)})`. -/
def rightInvHornMap (C : SSet.{u}) :
    eqSpace C ⟶ (ihom (Λ[2, 2] : SSet.{u})).obj (C.core : SSet.{u}) :=
  (MonoidalClosed.pre rightInvHornCollapse).app (C.core : SSet.{u})

theorem rightInvHornMap_def (C : SSet.{u}) :
    rightInvHornMap C = (MonoidalClosed.pre rightInvHornCollapse).app (C.core : SSet.{u}) := by
  rfl

/-- Space of right-inverse `2`-simplices `B ×_{Map(Λ[2, 0], C.core)} Map(Δ[2], C.core)`. -/
abbrev halfInvSpaceLeft (C : SSet.{u}) : SSet.{u} :=
  Limits.pullback (leftInvHornMap C)
    ((MonoidalClosed.pre Λ[2, 0].ι).app (C.core : SSet.{u}))

theorem halfInvSpaceLeft_def (C : SSet.{u}) :
    halfInvSpaceLeft C =
      Limits.pullback (leftInvHornMap C)
        ((MonoidalClosed.pre Λ[2, 0].ι).app (C.core : SSet.{u})) := by
  rfl

/-- Projection `halfInvSpaceLeft C ⟶ eqSpace C`. -/
abbrev halfInvSpaceLeftProj (C : SSet.{u}) : halfInvSpaceLeft C ⟶ eqSpace C :=
  Limits.pullback.fst (leftInvHornMap C)
    ((MonoidalClosed.pre Λ[2, 0].ι).app (C.core : SSet.{u}))

theorem halfInvSpaceLeftProj_def (C : SSet.{u}) :
    halfInvSpaceLeftProj C =
      Limits.pullback.fst (leftInvHornMap C)
        ((MonoidalClosed.pre Λ[2, 0].ι).app (C.core : SSet.{u})) := by
  rfl

/-- Space of left-inverse `2`-simplices `B ×_{Map(Λ[2, 2], C.core)} Map(Δ[2], C.core)`. -/
abbrev halfInvSpaceRight (C : SSet.{u}) : SSet.{u} :=
  Limits.pullback (rightInvHornMap C)
    ((MonoidalClosed.pre Λ[2, 2].ι).app (C.core : SSet.{u}))

theorem halfInvSpaceRight_def (C : SSet.{u}) :
    halfInvSpaceRight C =
      Limits.pullback (rightInvHornMap C)
        ((MonoidalClosed.pre Λ[2, 2].ι).app (C.core : SSet.{u})) := by
  rfl

/-- Projection `halfInvSpaceRight C ⟶ eqSpace C`. -/
abbrev halfInvSpaceRightProj (C : SSet.{u}) : halfInvSpaceRight C ⟶ eqSpace C :=
  Limits.pullback.fst (rightInvHornMap C)
    ((MonoidalClosed.pre Λ[2, 2].ι).app (C.core : SSet.{u}))

theorem halfInvSpaceRightProj_def (C : SSet.{u}) :
    halfInvSpaceRightProj C =
      Limits.pullback.fst (rightInvHornMap C)
        ((MonoidalClosed.pre Λ[2, 2].ι).app (C.core : SSet.{u})) := by
  rfl

/-- The inverse-data total space `Adj(C)` of a quasicategory `C`, defined as the fiber product over
`eqSpace C` of `halfInvSpaceLeft C` and `halfInvSpaceRight C`. -/
abbrev adjSpace (C : SSet.{u}) : SSet.{u} :=
  Limits.pullback (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C)

theorem adjSpace_def (C : SSet.{u}) :
    adjSpace C = Limits.pullback (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C) := by
  rfl

/-- The canonical projection `U : Adj(C) ⟶ Eq(C)` onto the space of equivalences. -/
abbrev adjSpaceProj (C : SSet.{u}) : adjSpace C ⟶ eqSpace C :=
  Limits.pullback.fst (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C) ≫
    halfInvSpaceLeftProj C

theorem adjSpaceProj_def (C : SSet.{u}) :
    adjSpaceProj C =
      Limits.pullback.fst (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C) ≫
        halfInvSpaceLeftProj C := by
  rfl

/-- The simplicial set `Inv(v)` of inverse data over a vertex `v : (eqSpace C) _⦋0⦌`. -/
abbrev invDataSpace (C : SSet.{u}) (v : (eqSpace C) _⦋0⦌) : SSet.{u} :=
  (fiber (adjSpaceProj C) v : SSet.{u})

theorem invDataSpace_def (C : SSet.{u}) (v : (eqSpace C) _⦋0⦌) :
    invDataSpace C v = (fiber (adjSpaceProj C) v : SSet.{u}) := by
  rfl

/-- In any quasicategory `C`, `halfInvSpaceLeftProj C` is a trivial Kan fibration. -/
theorem rlp_monomorphisms_halfInvSpaceLeftProj (C : SSet.{u}) [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (halfInvSpaceLeftProj C) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback (leftInvHornMap C)
      ((MonoidalClosed.pre Λ[2, 0].ι).app (C.core : SSet.{u}))).flip
    (rlp_monomorphisms_pre_horn_ι_app (C.core : SSet.{u}) 0)

/-- In any quasicategory `C`, `halfInvSpaceRightProj C` is a trivial Kan fibration. -/
theorem rlp_monomorphisms_halfInvSpaceRightProj (C : SSet.{u}) [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (halfInvSpaceRightProj C) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback (rightInvHornMap C)
      ((MonoidalClosed.pre Λ[2, 2].ι).app (C.core : SSet.{u}))).flip
    (rlp_monomorphisms_pre_horn_ι_app (C.core : SSet.{u}) 2)

/-- **Inverse-Data Trivial Fibration Theorem**: for any quasicategory `C`, the projection
`adjSpaceProj C : adjSpace C ⟶ eqSpace C` is a trivial Kan fibration (has the right lifting property
with respect to all monomorphisms). -/
theorem rlp_monomorphisms_adjSpaceProj (C : SSet.{u}) [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (adjSpaceProj C) := by
  have hfst : (monomorphisms SSet.{u}).rlp
      (Limits.pullback.fst (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C)) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_hasPullback (halfInvSpaceLeftProj C) (halfInvSpaceRightProj C)).flip
      (rlp_monomorphisms_halfInvSpaceRightProj C)
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hfst
    (rlp_monomorphisms_halfInvSpaceLeftProj C)

instance instKanComplexAdjSpace (C : SSet.{u}) [Quasicategory C] : KanComplex (adjSpace C) := by
  have : Fibration (adjSpaceProj C) :=
    (rlp_monomorphisms_iff.1 (rlp_monomorphisms_adjSpaceProj C)).1
  exact isFibrant_of_fibration (adjSpaceProj C)

instance instKanComplexInvDataSpace (C : SSet.{u}) [Quasicategory C] (v : (eqSpace C) _⦋0⦌) :
    KanComplex (invDataSpace C v) :=
  kanComplex_fiber_of_rlp_monomorphisms (rlp_monomorphisms_adjSpaceProj C) v

/-- **Contractibility of Inverse-Equivalence Data**: for every quasicategory `C` and every
equivalence vertex `v : (eqSpace C) _⦋0⦌`, the space `invDataSpace C v` is a weakly contractible Kan
complex. -/
theorem isWeaklyContractible_invDataSpace (C : SSet.{u}) [Quasicategory C]
    (v : (eqSpace C) _⦋0⦌) :
    IsWeaklyContractible (invDataSpace C v) :=
  isWeaklyContractible_fiber_of_rlp_monomorphisms (rlp_monomorphisms_adjSpaceProj C) v

/-- Specialization of `isWeaklyContractible_invDataSpace` to an equivalence edge `f`. -/
theorem isWeaklyContractible_invDataSpace_eqSpaceVertex {C : SSet.{u}} [Quasicategory C]
    {x y : C _⦋0⦌} {f : C.Edge x y} (hf : f.IsEquivalence) :
    IsWeaklyContractible (invDataSpace C (eqSpaceVertex hf)) :=
  isWeaklyContractible_invDataSpace C (eqSpaceVertex hf)

/-! #### Single-Inverse Coherent Adjoint Equivalence Refinement -/

/-- Universal stage-1 walking half-inverse simplicial set `Δ[1] ⊔_{Λ[2, 0]} Δ[2]`. -/
abbrev walkingHalfInv : SSet.{u} :=
  Limits.pushout leftInvHornCollapse.{u} Λ[2, 0].ι

/-- Inclusion `Δ[1] ⟶ walkingHalfInv` of the forward equivalence edge. -/
abbrev walkingHalfInvInl : (Δ[1] : SSet.{u}) ⟶ walkingHalfInv.{u} :=
  Limits.pushout.inl leftInvHornCollapse.{u} Λ[2, 0].ι

/-- Inclusion `Δ[2] ⟶ walkingHalfInv` of the unit `2`-simplex `(f, g, id_x)`. -/
abbrev walkingHalfInvInr : (Δ[2] : SSet.{u}) ⟶ walkingHalfInv.{u} :=
  Limits.pushout.inr leftInvHornCollapse.{u} Λ[2, 0].ι

theorem anodyneExtensions_walkingHalfInvInl :
    anodyneExtensions walkingHalfInvInl.{u} :=
  MorphismProperty.of_isPushout
    (IsPushout.of_hasPushout leftInvHornCollapse.{u} Λ[2, 0].ι)
    (anodyneExtensions.horn_ι (0 : Fin 3))

@[reassoc]
lemma δ_two_walkingHalfInvInr :
    stdSimplex.δ (2 : Fin 3) ≫ walkingHalfInvInr.{u} = walkingHalfInvInl.{u} := by
  rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc]
  change horn.ι (0 : Fin 3) 2 (by decide) ≫ (Λ[2, 0].ι ≫ walkingHalfInvInr.{u}) = _
  rw [← Limits.pushout.condition, horn_ι_two_leftInvHornCollapse_assoc]

@[reassoc]
lemma δ_one_walkingHalfInvInr :
    stdSimplex.δ (1 : Fin 3) ≫ walkingHalfInvInr.{u} =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫ walkingHalfInvInl.{u} := by
  rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc]
  change horn.ι (0 : Fin 3) 1 (by decide) ≫ (Λ[2, 0].ι ≫ walkingHalfInvInr.{u}) = _
  rw [← Limits.pushout.condition, horn_ι_one_leftInvHornCollapse_assoc]

/-- Universal `Λ[3, 0]`-horn in `walkingHalfInv` assembling `(s₀ f, s₁ f, σ_L)` on vertices
`(0, 1, 0, 1)`, whose missing `δ 0`-face exhibits the counit `g ∘ f ≃ id_y` for the same `g`. -/
def coherentAdjHornMap : (Λ[3, 0] : SSet.{u}) ⟶ walkingHalfInv.{u} := by
  let f : ∀ (j : Fin 4), j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ walkingHalfInv.{u}) := fun j _ ↦
    if (j : ℕ) = 1 then
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ walkingHalfInvInl.{u}
    else if (j : ℕ) = 2 then
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ walkingHalfInvInl.{u}
    else
      walkingHalfInvInr.{u}
  have hf : horn.IsCompatible (i := (0 : Fin 4)) f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hcases : (j = 1 ∧ k = 2) ∨ (j = 1 ∧ k = 3) ∨ (j = 2 ∧ k = 3) := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp [f]
      have hEq : (stdSimplex.δ (1 : Fin 3) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases t <;> rfl
      rw [reassoc_of% hEq]
      rfl
    · dsimp [f]
      change stdSimplex.δ (2 : Fin 3) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ walkingHalfInvInl.{u} =
        stdSimplex.δ (1 : Fin 3) ≫ walkingHalfInvInr.{u}
      rw [δ_one_walkingHalfInvInr]
      have hEq : (stdSimplex.δ (2 : Fin 3) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases t <;> rfl
      rw [reassoc_of% hEq]
    · dsimp [f]
      change stdSimplex.δ (2 : Fin 3) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ walkingHalfInvInl.{u} =
        stdSimplex.δ (2 : Fin 3) ≫ walkingHalfInvInr.{u}
      rw [δ_two_walkingHalfInvInr]
      have hEq : (stdSimplex.δ (2 : Fin 3) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          𝟙 Δ[1] := by
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases t <;> rfl
      rw [reassoc_of% hEq]
  exact hf.desc

@[reassoc (attr := simp)]
lemma horn_ι_one_coherentAdjHornMap :
    horn.ι (0 : Fin 4) 1 (by decide) ≫ coherentAdjHornMap.{u} =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ walkingHalfInvInl.{u} := by
  unfold coherentAdjHornMap
  rw [horn.IsCompatible.ι_desc]
  rfl

@[reassoc (attr := simp)]
lemma horn_ι_two_coherentAdjHornMap :
    horn.ι (0 : Fin 4) 2 (by decide) ≫ coherentAdjHornMap.{u} =
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ walkingHalfInvInl.{u} := by
  unfold coherentAdjHornMap
  rw [horn.IsCompatible.ι_desc]
  rfl

@[reassoc (attr := simp)]
lemma horn_ι_three_coherentAdjHornMap :
    horn.ι (0 : Fin 4) 3 (by decide) ≫ coherentAdjHornMap.{u} = walkingHalfInvInr.{u} := by
  unfold coherentAdjHornMap
  rw [horn.IsCompatible.ι_desc]
  rfl

/-- Universal walking coherent adjoint equivalence `walkingHalfInv ⊔_{Λ[3, 0]} Δ[3]`. -/
abbrev walkingCoherentAdj : SSet.{u} :=
  Limits.pushout coherentAdjHornMap.{u} Λ[3, 0].ι

/-- Inclusion `Δ[1] ⟶ walkingCoherentAdj` of the forward equivalence edge. -/
abbrev walkingCoherentAdjIn : (Δ[1] : SSet.{u}) ⟶ walkingCoherentAdj.{u} :=
  walkingHalfInvInl.{u} ≫ Limits.pushout.inl coherentAdjHornMap.{u} Λ[3, 0].ι

/-- Inclusion `Δ[3] ⟶ walkingCoherentAdj` of the `3`-simplex coherence witness. -/
abbrev walkingCoherentAdjSimplex₃ : (Δ[3] : SSet.{u}) ⟶ walkingCoherentAdj.{u} :=
  Limits.pushout.inr coherentAdjHornMap.{u} Λ[3, 0].ι

theorem anodyneExtensions_walkingCoherentAdjIn :
    anodyneExtensions walkingCoherentAdjIn.{u} :=
  anodyneExtensions.comp_mem _ _ anodyneExtensions_walkingHalfInvInl
    (MorphismProperty.of_isPushout
      (IsPushout.of_hasPushout coherentAdjHornMap.{u} Λ[3, 0].ι)
      (anodyneExtensions.horn_ι (0 : Fin 4)))

/-- Space `Map_sSet(walkingCoherentAdj, C.core)` of coherent single-inverse adjoint equivalences in
`C`. -/
abbrev coherentAdjSpace (C : SSet.{u}) : SSet.{u} :=
  (ihom walkingCoherentAdj.{u}).obj (C.core : SSet.{u})

theorem coherentAdjSpace_def (C : SSet.{u}) :
    coherentAdjSpace C = (ihom walkingCoherentAdj.{u}).obj (C.core : SSet.{u}) := by
  rfl

/-- Canonical projection `coherentAdjSpace C ⟶ eqSpace C` along `walkingCoherentAdjIn`. -/
abbrev coherentAdjSpaceProj (C : SSet.{u}) : coherentAdjSpace C ⟶ eqSpace C :=
  (MonoidalClosed.pre walkingCoherentAdjIn.{u}).app (C.core : SSet.{u})

theorem coherentAdjSpaceProj_def (C : SSet.{u}) :
    coherentAdjSpaceProj C =
      (MonoidalClosed.pre walkingCoherentAdjIn.{u}).app (C.core : SSet.{u}) := by
  rfl

/-- Fiber of `coherentAdjSpaceProj C` over a vertex `v : (eqSpace C) _⦋0⦌`. -/
abbrev coherentInvDataSpace (C : SSet.{u}) (v : (eqSpace C) _⦋0⦌) : SSet.{u} :=
  (fiber (coherentAdjSpaceProj C) v : SSet.{u})

theorem coherentInvDataSpace_def (C : SSet.{u}) (v : (eqSpace C) _⦋0⦌) :
    coherentInvDataSpace C v = (fiber (coherentAdjSpaceProj C) v : SSet.{u}) := by
  rfl

/-- For any quasicategory `C`, `coherentAdjSpaceProj C : coherentAdjSpace C ⟶ eqSpace C` is a
trivial Kan fibration. -/
theorem rlp_monomorphisms_coherentAdjSpaceProj (C : SSet.{u}) [Quasicategory C] :
    (monomorphisms SSet.{u}).rlp (coherentAdjSpaceProj C) :=
  rlp_monomorphisms_pre_app_of_anodyne anodyneExtensions_walkingCoherentAdjIn

/-- Every fiber `coherentInvDataSpace C v` is a weakly contractible Kan complex. -/
theorem isWeaklyContractible_coherentInvDataSpace (C : SSet.{u}) [Quasicategory C]
    (v : (eqSpace C) _⦋0⦌) :
    KanComplex (coherentInvDataSpace C v) ∧ IsWeaklyContractible (coherentInvDataSpace C v) :=
  isWeaklyContractible_fiber_pre_app_of_anodyne anodyneExtensions_walkingCoherentAdjIn v

/-- Extraction of a genuine single-inverse `Edge.InvStruct f` in `C` from any vertex of
`coherentInvDataSpace C (eqSpaceVertex hf)`. -/
def invStructOfCoherentInvDataVertex {C : SSet.{u}} {x y : C _⦋0⦌} {f : C.Edge x y}
    (hf : f.IsEquivalence) (w : (coherentInvDataSpace C (eqSpaceVertex hf)) _⦋0⦌) :
    Edge.InvStruct f := by
  let φ : walkingCoherentAdj.{u} ⟶ C :=
    ihomObj₀Equiv walkingCoherentAdj.{u} (C.core : SSet.{u}) w.1 ≫ C.core.ι
  have hw_eq : walkingCoherentAdjIn.{u} ≫ φ = yonedaEquiv.symm f.edge := by
    have hmem : (coherentAdjSpaceProj C).app (op ⦋0⦌) w.1 = eqSpaceVertex hf := by
      simpa [SimplexCategory.const_eq_id] using
        (mem_fiber_iff (coherentAdjSpaceProj C) (eqSpaceVertex hf) w.1).1 w.2
    have hpre := congrArg (fun z ↦ ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u}) z ≫
      C.core.ι) hmem
    have hL : ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u})
        ((coherentAdjSpaceProj C).app (op ⦋0⦌) w.1) =
        walkingCoherentAdjIn.{u} ≫
          ihomObj₀Equiv walkingCoherentAdj.{u} (C.core : SSet.{u}) w.1 := by
      apply (ihomObj₀Equiv (Δ[1] : SSet.{u}) (C.core : SSet.{u})).symm.injective
      rw [Equiv.symm_apply_apply, ← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]
    rw [hL, Category.assoc, ihomObj₀Equiv_eqSpaceVertex] at hpre
    refine hpre.trans (yonedaEquiv.injective ?_)
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  let τ₃ : (Δ[3] : SSet.{u}) ⟶ C := walkingCoherentAdjSimplex₃.{u} ≫ φ
  let σ_unit : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.δ (3 : Fin 4) ≫ τ₃
  let σ_counit : (Δ[2] : SSet.{u}) ⟶ C := stdSimplex.δ (0 : Fin 4) ≫ τ₃
  have hτ₃_3 : σ_unit =
      walkingHalfInvInr.{u} ≫ Limits.pushout.inl coherentAdjHornMap.{u} Λ[3, 0].ι ≫ φ := by
    dsimp [σ_unit, τ₃, walkingCoherentAdjSimplex₃]
    rw [← horn.ι_ι (0 : Fin 4) 3 (by decide), Category.assoc]
    change horn.ι (0 : Fin 4) 3 (by decide) ≫
      (Λ[3, 0].ι ≫ Limits.pushout.inr coherentAdjHornMap.{u} Λ[3, 0].ι) ≫ φ = _
    rw [← Limits.pushout.condition]
    simp only [Category.assoc, horn_ι_three_coherentAdjHornMap_assoc]
  have hunit_d₂ : C.δ 2 (yonedaEquiv σ_unit) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₃_3, ← Category.assoc, δ_two_walkingHalfInvInr]
    change yonedaEquiv (walkingCoherentAdjIn.{u} ≫ φ) = f.edge
    rw [hw_eq, Equiv.apply_symm_apply]
  have hunit_d₁ : C.δ 1 (yonedaEquiv σ_unit) = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₃_3, ← Category.assoc, δ_one_walkingHalfInvInr]
    change yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) ≫
      (walkingCoherentAdjIn.{u} ≫ φ)) = _
    rw [hw_eq]
    have hconst : (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ stdSimplex.δ (1 : Fin 2) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    rw [hconst, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
      ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  have hg_src : C.δ 1 (C.δ 0 (yonedaEquiv σ_unit)) = y := by
    rw [← f.tgt_eq, ← hunit_d₂]
    exact (@δ_comp_δ_apply C 0 (0 : Fin 2) (1 : Fin 2) (by decide)
      (yonedaEquiv σ_unit)).symm
  have hg_tgt : C.δ 0 (C.δ 0 (yonedaEquiv σ_unit)) = x := by
    have h0 : C.δ 0 (Edge.id x).edge = x := (Edge.id x).tgt_eq
    rw [← h0, ← hunit_d₁]
    exact @δ_comp_δ_self_apply C 0 (0 : Fin 2) (yonedaEquiv σ_unit)
  let g : C.Edge y x := Edge.mk (C.δ 0 (yonedaEquiv σ_unit)) hg_src hg_tgt
  have hcounit_d₂ : C.δ 2 (yonedaEquiv σ_counit) = g.edge := by
    change C.δ 2 (yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ τ₃)) = C.δ 0 (yonedaEquiv σ_unit)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    have hδ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    exact (reassoc_of% hδ) τ₃
  have hcounit_d₀ : C.δ 0 (yonedaEquiv σ_counit) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hδ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    dsimp [σ_counit, τ₃, walkingCoherentAdjSimplex₃]
    rw [reassoc_of% hδ, ← horn.ι_ι (0 : Fin 4) 1 (by decide)]
    change yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ horn.ι (0 : Fin 4) 1 (by decide) ≫
      (Λ[3, 0].ι ≫ Limits.pushout.inr coherentAdjHornMap.{u} Λ[3, 0].ι) ≫ φ) = f.edge
    rw [← Limits.pushout.condition]
    simp only [Category.assoc, horn_ι_one_coherentAdjHornMap_assoc]
    have hσ₀ : (stdSimplex.δ (0 : Fin 3) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        𝟙 Δ[1] := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    rw [reassoc_of% hσ₀]
    change yonedaEquiv (walkingCoherentAdjIn.{u} ≫ φ) = f.edge
    rw [hw_eq, Equiv.apply_symm_apply]
  have hcounit_d₁ : C.δ 1 (yonedaEquiv σ_counit) = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hδ : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    dsimp [σ_counit, τ₃, walkingCoherentAdjSimplex₃]
    rw [reassoc_of% hδ, ← horn.ι_ι (0 : Fin 4) 2 (by decide)]
    change yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ horn.ι (0 : Fin 4) 2 (by decide) ≫
      (Λ[3, 0].ι ≫ Limits.pushout.inr coherentAdjHornMap.{u} Λ[3, 0].ι) ≫ φ) = _
    rw [← Limits.pushout.condition]
    simp only [Category.assoc, horn_ι_two_coherentAdjHornMap_assoc]
    have hσ₁ : (stdSimplex.δ (0 : Fin 3) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t <;> rfl
    rw [reassoc_of% hσ₁]
    change yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ stdSimplex.δ (0 : Fin 2) ≫
      (walkingCoherentAdjIn.{u} ≫ φ)) = _
    rw [hw_eq, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, ← yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
    rfl
  exact
    { inv := g
      homInvId := Edge.CompStruct.mk (yonedaEquiv σ_unit) hunit_d₂ rfl hunit_d₁
      invHomId := Edge.CompStruct.mk (yonedaEquiv σ_counit) hcounit_d₂ hcounit_d₀ hcounit_d₁ }

end CoherentInverses

/-! ### 3. Right-Fibration Fiber Transport and Mapping-Space Whiskering -/

section MappingSpaceWhiskering

private lemma fiber_ι_comp_const {P B : SSet.{u}} (q : P ⟶ B) (x : B _⦋0⦌) :
    (fiber q x).ι ≫ q = SSet.const x := by
  rw [← range_le_fiber_iff]
  rintro _ _ ⟨z, rfl⟩
  exact z.2

private lemma const_eq_yonedaEquiv_symm_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) = yonedaEquiv.symm x := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact yonedaEquiv_const x

private lemma lift_edge_ending_rightFibration {P B : SSet.{u}} (q : P ⟶ B)
    [RightFibration q] {x' x : B _⦋0⦌} (a : B.Edge x' x) :
    ∃ (f : (fiber q x : SSet.{u}) ⟶ (fiber q x' : SSet.{u}))
      (α : (Δ[1] : SSet.{u}) ⟶ (ihom (fiber q x : SSet.{u})).obj P),
      stdSimplex.δ (1 : Fin 2) ≫ α =
        yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{u}) P).symm
          (f ≫ (fiber q x').ι)) ∧
      stdSimplex.δ (0 : Fin 2) ≫ α =
        yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{u}) P).symm
          (fiber q x).ι) ∧
      α ≫ (ihom (fiber q x : SSet.{u})).map q =
        yonedaEquiv.symm (a.map (constMaps (fiber q x : SSet.{u}) B)).edge := by
  let Fx : SSet.{u} := (fiber q x : SSet.{u})
  let Fx' : SSet.{u} := (fiber q x' : SSet.{u})
  let v₁ : ((ihom Fx).obj P) _⦋0⦌ := (ihomObj₀Equiv Fx P).symm (fiber q x).ι
  let b : (Δ[1] : SSet.{u}) ⟶ (ihom Fx).obj B :=
    yonedaEquiv.symm (a.map (constMaps Fx B)).edge
  have hv₁ : ((ihom Fx).map q).app (op ⦋0⦌) v₁ = (constMaps Fx B).app (op ⦋0⦌) x := by
    apply (ihomObj₀Equiv Fx B).injective
    rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, fiber_ι_comp_const,
      ihomObj₀Equiv_constMaps_app]
  have hsq : CommSq (SSet.const v₁ : (Λ[1, 1] : SSet.{u}) ⟶ (ihom Fx).obj P) Λ[1, 1].ι
      ((ihom Fx).map q) b := ⟨horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (a.map (constMaps Fx B)).tgt_eq,
      const_comp, comp_const, hv₁, const_eq_yonedaEquiv_symm_zero]⟩
  have : HasLiftingProperty Λ[1, 1].ι ((ihom Fx).map q) :=
    (rightFibration_iff_hasLiftingProperty ((ihom Fx).map q)).1 inferInstance (1 : Fin 2)
      (by decide)
  let α : (Δ[1] : SSet.{u}) ⟶ (ihom Fx).obj P := hsq.lift
  have hα_left : Λ[1, 1].ι ≫ α = SSet.const v₁ := hsq.fac_left
  have hα_right : α ≫ (ihom Fx).map q = b := hsq.fac_right
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ α = yonedaEquiv.symm v₁ := by
    rw [← horn.ι_ι_assoc (n := 0) 1 0 (by decide), hα_left, comp_const,
      const_eq_yonedaEquiv_symm_zero]
  let v₀ : ((ihom Fx).obj P) _⦋0⦌ := yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ α)
  have hv₀_q : ((ihom Fx).map q).app (op ⦋0⦌) v₀ = (constMaps Fx B).app (op ⦋0⦌) x' := by
    dsimp [v₀]
    rw [← yonedaEquiv_comp, Category.assoc, hα_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, (a.map (constMaps Fx B)).src_eq]
  have hf_le : Subcomplex.range (ihomObj₀Equiv Fx P v₀) ≤ fiber q x' := by
    rw [range_le_fiber_iff, ← ihomObj₀Equiv_ihom_map_app, hv₀_q, ihomObj₀Equiv_constMaps_app]
  let f : Fx ⟶ Fx' := Subcomplex.lift (ihomObj₀Equiv Fx P v₀) hf_le
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ α =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (f ≫ (fiber q x').ι)) := by
    rw [Subcomplex.lift_ι, Equiv.symm_apply_apply]
    exact (yonedaEquiv.symm_apply_apply _).symm
  exact ⟨f, α, hδ₁, hδ₀, hα_right⟩

/-- Contravariant fiber transport `(fiber q x : SSet) ⟶ (fiber q x' : SSet)` along an edge
`a : B.Edge x' x` for a right fibration `q : P ⟶ B`, normalized to `𝟙` when `a = Edge.id x`. -/
def RightFibration.fiberPullback {P B : SSet.{u}} (q : P ⟶ B) [RightFibration q]
    {x' x : B _⦋0⦌} (a : B.Edge x' x) :
    (fiber q x : SSet.{u}) ⟶ (fiber q x' : SSet.{u}) :=
  @dite _ (x' = x ∧ HEq a (Edge.id x)) (Classical.propDecidable _)
    (fun h ↦ eqToHom (by rw [h.1]))
    (fun _ ↦ (lift_edge_ending_rightFibration q a).choose)

@[simp]
lemma RightFibration.fiberPullback_id {P B : SSet.{u}} (q : P ⟶ B) [RightFibration q]
    (x : B _⦋0⦌) :
    RightFibration.fiberPullback q (Edge.id x) = 𝟙 (fiber q x : SSet.{u}) := by
  unfold RightFibration.fiberPullback
  simp

/-- For every vertex `z : (fiber q x : SSet) _⦋0⦌`, `RightFibration.fiberPullback q a` sends `z` to
the source of an edge in `P` ending at `z.1` and projecting to `a.edge` under `q`. -/
theorem RightFibration.exists_edge_fiberPullback {P B : SSet.{u}} (q : P ⟶ B) [RightFibration q]
    {x' x : B _⦋0⦌} (a : B.Edge x' x) (z : (fiber q x : SSet.{u}) _⦋0⦌) :
    ∃ e : P.Edge (((RightFibration.fiberPullback q a).app (op ⦋0⦌) z).1) z.1,
      (e.map q).edge = a.edge := by
  by_cases h : x' = x ∧ HEq a (Edge.id x)
  · rcases h with ⟨rfl, ha⟩
    cases eq_of_heq ha
    rw [RightFibration.fiberPullback_id]
    refine ⟨Edge.id z.1, ?_⟩
    have hz : q.app (op ⦋0⦌) z.1 = x' := by
      simpa [SimplexCategory.const_eq_id] using (mem_fiber_iff q x' z.1).1 z.2
    change q.app (op ⦋1⦌) (P.σ 0 z.1) = B.σ 0 x'
    simpa [SimplicialObject.σ_def] using
      (ConcreteCategory.congr_hom (q.naturality (SimplexCategory.σ 0).op) z.1).trans
        (congrArg (B.σ 0) hz)
  · have hpull : RightFibration.fiberPullback q a =
        (lift_edge_ending_rightFibration q a).choose := by
      unfold RightFibration.fiberPullback
      simp only [h, ↓reduceDIte]
    rw [hpull]
    set f := (lift_edge_ending_rightFibration q a).choose
    obtain ⟨α, hδ₁, hδ₀, hαq⟩ := (lift_edge_ending_rightFibration q a).choose_spec
    let Fx : SSet.{u} := (fiber q x : SSet.{u})
    let γ : (Δ[1] : SSet.{u}) ⟶ P := α ≫ evalAt z P
    have hev_nat : evalAt z P ≫ q = (ihom Fx).map q ≫ evalAt z B := by
      have hnat := (ihom.ev Fx).naturality q
      dsimp at hnat
      rw [evalAt_eq, evalAt_eq, Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]
      congr 1
    have hsrc : P.δ 1 (yonedaEquiv γ) = (f.app (op ⦋0⦌) z).1 := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp [γ]
      rw [← Category.assoc, hδ₁, ← const_eq_yonedaEquiv_symm_zero, const_ihomObj₀Equiv_symm,
        curry_evalAt, lift_fst_assoc, ← Category.assoc, const_comp, const_comp, yonedaEquiv_const]
      rfl
    have htgt : P.δ 0 (yonedaEquiv γ) = z.1 := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp [γ]
      rw [← Category.assoc, hδ₀, ← const_eq_yonedaEquiv_symm_zero, const_ihomObj₀Equiv_symm,
        curry_evalAt, lift_fst_assoc, const_comp, yonedaEquiv_const]
      rfl
    refine ⟨Edge.mk (yonedaEquiv γ) hsrc htgt, ?_⟩
    change q.app (op ⦋1⦌) (yonedaEquiv γ) = a.edge
    rw [← yonedaEquiv_comp]
    dsimp [γ]
    rw [Category.assoc, hev_nat, ← Category.assoc, hαq]
    have hmap : yonedaEquiv.symm (a.map (constMaps Fx B)).edge =
        yonedaEquiv.symm a.edge ≫ constMaps Fx B := by
      rw [Edge.map_edge, ← yonedaEquiv_symm_comp]
    rw [hmap, Category.assoc, constMaps_evalAt, Category.comp_id, Equiv.apply_symm_apply]

private noncomputable def isTerminal_horn_one_zero : IsTerminal (Λ[1, 0] : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ stdSimplex.isTerminalObj₀.from Z ≫ horn.ι (0 : Fin 2) 1 (by decide))
    (fun _ _ ↦ by
      rw [← cancel_mono Λ[1, 0].ι, horn_one_ι_eq_const 0, comp_const, comp_const])

private noncomputable def isTerminal_slice_to_terminal {K X T : SSet.{u}} (hT : IsTerminal T)
    (g : K ⟶ T) : IsTerminal (slice g) :=
  let _ : X = X := rfl
  IsTerminal.ofUniqueHom
    (fun _ ↦ slice.homEquiv.symm ⟨hT.from _, hT.hom_ext _ _⟩)
    (fun _ _ ↦ slice.hom_ext (hT.hom_ext _ _))

/-- For any quasicategory `C` and any edge `b : C.Edge y y'`, restricting cones in
`slice (yonedaEquiv.symm b.edge)` along `stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]` to `slice (SSet.const y)` is
a trivial Kan fibration. -/
theorem rlp_monomorphisms_slice_map_δ_one {C : SSet.{u}} [Quasicategory C] {y y' : C _⦋0⦌}
    (b : C.Edge y y') :
    (monomorphisms SSet.{u}).rlp
      (slice.map (p := yonedaEquiv.symm b.edge) (q := SSet.const y)
        (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
        (by
          rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq,
            ← const_eq_yonedaEquiv_symm_zero])) := by
  let σ_b : (Δ[1] : SSet.{u}) ⟶ C := yonedaEquiv.symm b.edge
  let p : C ⟶ ⊤_ SSet.{u} := terminal.from C
  have : InnerFibration p := (quasicategory_iff_innerFibration C).1 ‹_›
  have hrlp := slice.rlp_restrictionMap_horn_ι p (by decide : (0 : Fin 2) < Fin.last 1) σ_b
  have hT₁ : IsTerminal (slice (σ_b ≫ p)) :=
    isTerminal_slice_to_terminal (X := C) terminalIsTerminal (σ_b ≫ p)
  have hT₂ : IsTerminal (slice (Λ[1, 0].ι ≫ σ_b ≫ p)) :=
    isTerminal_slice_to_terminal (X := C) terminalIsTerminal (Λ[1, 0].ι ≫ σ_b ≫ p)
  have : IsIso (slice.map (p := σ_b ≫ p) (q := Λ[1, 0].ι ≫ σ_b ≫ p)
      Λ[1, 0].ι (𝟙 (⊤_ SSet.{u})) (by simp)) :=
    isIso_of_isTerminal hT₁ hT₂ _
  have : IsIso (Limits.pullback.fst
      (slice.map (p := Λ[1, 0].ι ≫ σ_b) (q := Λ[1, 0].ι ≫ σ_b ≫ p) (𝟙 _) p (by simp))
      (slice.map (p := σ_b ≫ p) (q := Λ[1, 0].ι ≫ σ_b ≫ p)
        Λ[1, 0].ι (𝟙 (⊤_ SSet.{u})) (by simp))) :=
    IsPullback.isIso_fst_of_isIso (IsPullback.of_hasPullback _ _)
  let eΛ : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) :=
    IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ isTerminal_horn_one_zero
  have heΛ_ι : eΛ.hom ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) := by
    rw [horn_one_ι_eq_const 0, comp_const]
    exact yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  have heΛ_σ : eΛ.hom ≫ (Λ[1, 0].ι ≫ σ_b) ≫ 𝟙 C = SSet.const y := by
    rw [Category.comp_id, ← Category.assoc, heΛ_ι, stdSimplex.δ_comp_yonedaEquiv_symm,
      b.src_eq, ← const_eq_yonedaEquiv_symm_zero]
  let eSlice : slice (Λ[1, 0].ι ≫ σ_b) ≅ slice (SSet.const y) :=
    { hom := slice.map eΛ.hom (𝟙 C) heΛ_σ
      inv := slice.map eΛ.inv (𝟙 C) (by simp [← heΛ_σ])
      hom_inv_id := slice.hom_ext (by simp)
      inv_hom_id := slice.hom_ext (by simp) }
  let fst_pb := Limits.pullback.fst
      (slice.map (p := Λ[1, 0].ι ≫ σ_b) (q := Λ[1, 0].ι ≫ σ_b ≫ p) (𝟙 _) p (by simp))
      (slice.map (p := σ_b ≫ p) (q := Λ[1, 0].ι ≫ σ_b ≫ p)
        Λ[1, 0].ι (𝟙 (⊤_ SSet.{u})) (by simp))
  let eTarget := asIso fst_pb ≪≫ eSlice
  have hcomm : slice.restrictionMap Λ[1, 0].ι p σ_b ≫ eTarget.hom =
      slice.map (p := σ_b) (q := SSet.const y) (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
        (by
          rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq,
            ← const_eq_yonedaEquiv_symm_zero]) := by
    dsimp [eTarget, eSlice, fst_pb]
    rw [← Category.assoc, slice.restrictionMap_fst]
    refine slice.hom_ext ?_
    rw [slice.homEquiv_comp_map_coe,
      ← Category.id_comp (slice.map (p := σ_b) (q := Λ[1, 0].ι ≫ σ_b) Λ[1, 0].ι (𝟙 C) (by simp)),
      slice.homEquiv_comp_map_coe,
      ← Category.id_comp (slice.map (p := σ_b) (q := SSet.const y) (stdSimplex.δ (1 : Fin 2))
        (𝟙 C) _),
      slice.homEquiv_comp_map_coe]
    simp only [Category.comp_id]
    rw [← join.map_comp_assoc, Category.comp_id, heΛ_ι]
  have hrlp_comp : (monomorphisms SSet.{u}).rlp
      (slice.restrictionMap Λ[1, 0].ι p σ_b ≫ eTarget.hom) := by
    intro A B i hi
    have := hrlp i hi
    infer_instance
  exact hcomm ▸ hrlp_comp

namespace rightMappingSpace

/-- Unnormalized slice-section post-composition morphism on right mapping spaces. -/
def rawPostcomp {C : SSet.{u}} [Quasicategory C] (x : C _⦋0⦌)
    {y y' : C _⦋0⦌} (b : C.Edge y y') :
    (C.rightMappingSpace x y : SSet.{u}) ⟶ (C.rightMappingSpace x y' : SSet.{u}) := by
  let σ_b : (Δ[1] : SSet.{u}) ⟶ C := yonedaEquiv.symm b.edge
  let r₀ : slice σ_b ⟶ slice (SSet.const y) :=
    slice.map (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
      (by
        rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq,
          ← const_eq_yonedaEquiv_symm_zero])
  let r₁ : slice σ_b ⟶ slice (SSet.const y') :=
    slice.map (stdSimplex.δ (0 : Fin 2)) (𝟙 C)
      (by
        rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.tgt_eq,
          ← const_eq_yonedaEquiv_symm_zero])
  have := isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_slice_map_δ_one b)
  let sec : slice (SSet.const y) ⟶ slice σ_b := section_ r₀
  have hsec : sec ≫ r₀ = 𝟙 (slice (SSet.const y)) := IsSplitEpi.id r₀
  have hfib : Subcomplex.range ((fiber (slice.π (SSet.const y)) x).ι ≫ sec ≫ r₁) ≤
      fiber (slice.π (SSet.const y')) x := by
    rw [range_le_fiber_iff, Category.assoc, Category.assoc, slice.map_π, Category.comp_id]
    have hr₀_π : slice.π σ_b = r₀ ≫ slice.π (SSet.const y) := by
      dsimp [r₀]
      rw [slice.map_π, Category.comp_id]
    rw [hr₀_π, ← Category.assoc sec, hsec, Category.id_comp]
    exact fiber_ι_comp_const _ _
  exact (fiberSliceIso x y).hom ≫
    Subcomplex.lift ((fiber (slice.π (SSet.const y)) x).ι ≫ sec ≫ r₁) hfib ≫
    (fiberSliceIso x y').inv

/-- Simplicial post-composition `(C.rightMappingSpace x y : SSet) ⟶ (C.rightMappingSpace x y')`
along `b : C.Edge y y'` in a quasicategory `C`, normalized to `𝟙` when `b = Edge.id y`. -/
def postcomp {C : SSet.{u}} [Quasicategory C] {x y y' : C _⦋0⦌} (b : C.Edge y y') :
    (C.rightMappingSpace x y : SSet.{u}) ⟶ (C.rightMappingSpace x y' : SSet.{u}) :=
  @dite _ (y = y' ∧ HEq b (Edge.id y)) (Classical.propDecidable _)
    (fun h ↦ eqToHom (by rw [h.1]))
    (fun _ ↦ rawPostcomp x b)

theorem postcomp_def {C : SSet.{u}} [Quasicategory C] {x y y' : C _⦋0⦌} (b : C.Edge y y') :
    postcomp (x := x) b =
      @dite _ (y = y' ∧ HEq b (Edge.id y)) (Classical.propDecidable _)
        (fun h ↦ eqToHom (by rw [h.1]))
        (fun _ ↦ rawPostcomp x b) := by
  rfl

@[simp]
lemma postcomp_id {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌) :
    postcomp (x := x) (Edge.id y) = 𝟙 (C.rightMappingSpace x y : SSet.{u}) := by
  rw [postcomp_def]
  simp

/-- Simplicial pre-composition `(C.rightMappingSpace x y : SSet) ⟶ (C.rightMappingSpace x' y)`
along `a : C.Edge x' x` in a quasicategory `C`, normalized to `𝟙` when `a = Edge.id x`. -/
def precomp {C : SSet.{u}} [Quasicategory C] {x' x y : C _⦋0⦌} (a : C.Edge x' x) :
    (C.rightMappingSpace x y : SSet.{u}) ⟶ (C.rightMappingSpace x' y : SSet.{u}) :=
  @dite _ (x' = x ∧ HEq a (Edge.id x)) (Classical.propDecidable _)
    (fun h ↦ eqToHom (by rw [h.1]))
    (fun _ ↦ (fiberSliceIso x y).hom ≫
      RightFibration.fiberPullback (slice.π (SSet.const y : Δ[0] ⟶ C)) a ≫
      (fiberSliceIso x' y).inv)

theorem precomp_def {C : SSet.{u}} [Quasicategory C] {x' x y : C _⦋0⦌} (a : C.Edge x' x) :
    precomp (y := y) a =
      @dite _ (x' = x ∧ HEq a (Edge.id x)) (Classical.propDecidable _)
        (fun h ↦ eqToHom (by rw [h.1]))
        (fun _ ↦ (fiberSliceIso x y).hom ≫
          RightFibration.fiberPullback (slice.π (SSet.const y : Δ[0] ⟶ C)) a ≫
          (fiberSliceIso x' y).inv) := by
  rfl

@[simp]
lemma precomp_id {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌) :
    precomp (y := y) (Edge.id x) = 𝟙 (C.rightMappingSpace x y : SSet.{u}) := by
  rw [precomp_def]
  simp

/-- Simplicial two-sided whiskering `b ∘ (-) ∘ a` on right mapping spaces in a quasicategory `C`. -/
def whisker {C : SSet.{u}} [Quasicategory C] {x' x y y' : C _⦋0⦌}
    (a : C.Edge x' x) (b : C.Edge y y') :
    (C.rightMappingSpace x y : SSet.{u}) ⟶ (C.rightMappingSpace x' y' : SSet.{u}) :=
  precomp a ≫ postcomp b

theorem whisker_def {C : SSet.{u}} [Quasicategory C] {x' x y y' : C _⦋0⦌}
    (a : C.Edge x' x) (b : C.Edge y y') :
    whisker a b = precomp a ≫ postcomp b := by
  rfl

@[simp]
lemma whisker_id_left {C : SSet.{u}} [Quasicategory C] (x : C _⦋0⦌) {y y' : C _⦋0⦌}
    (b : C.Edge y y') :
    whisker (Edge.id x) b = postcomp b := by
  rw [whisker_def, precomp_id, Category.id_comp]

@[simp]
lemma whisker_id_right {C : SSet.{u}} [Quasicategory C] {x' x : C _⦋0⦌}
    (a : C.Edge x' x) (y : C _⦋0⦌) :
    whisker a (Edge.id y) = precomp a := by
  rw [whisker_def, postcomp_id, Category.comp_id]

lemma whisker_id {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌) :
    whisker (Edge.id x) (Edge.id y) = 𝟙 (C.rightMappingSpace x y : SSet.{u}) := by
  rw [whisker_id_left, postcomp_id]

/-- Whiskering commutes with all simplicial structure maps `φ : m ⟶ n` in `SimplexCategory`. -/
theorem whisker_map {C : SSet.{u}} [Quasicategory C] {x' x y y' : C _⦋0⦌}
    (a : C.Edge x' x) (b : C.Edge y y') {m n : SimplexCategory} (φ : m ⟶ n)
    (s : (C.rightMappingSpace x y : SSet.{u}).obj (op n)) :
    (whisker a b).app (op m) ((C.rightMappingSpace x y : SSet.{u}).map φ.op s) =
      (C.rightMappingSpace x' y' : SSet.{u}).map φ.op ((whisker a b).app (op n) s) :=
  ConcreteCategory.congr_hom ((whisker a b).naturality φ.op) s

/-- Whiskering commutes with all simplicial face operators `δ j`. -/
lemma whisker_δ {C : SSet.{u}} [Quasicategory C] {x' x y y' : C _⦋0⦌}
    (a : C.Edge x' x) (b : C.Edge y y') {n : ℕ} (j : Fin (n + 2))
    (s : (C.rightMappingSpace x y : SSet.{u}) _⦋n + 1⦌) :
    (whisker a b).app (op ⦋n⦌) (SimplicialObject.δ (C.rightMappingSpace x y : SSet.{u}) j s) =
      SimplicialObject.δ (C.rightMappingSpace x' y' : SSet.{u}) j
        ((whisker a b).app (op ⦋n + 1⦌) s) :=
  ConcreteCategory.congr_hom ((whisker a b).naturality (SimplexCategory.δ j).op) s

/-- Whiskering commutes with all simplicial degeneracy operators `σ j`. -/
lemma whisker_σ {C : SSet.{u}} [Quasicategory C] {x' x y y' : C _⦋0⦌}
    (a : C.Edge x' x) (b : C.Edge y y') {n : ℕ} (j : Fin (n + 1))
    (s : (C.rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    (whisker a b).app (op ⦋n + 1⦌) (SimplicialObject.σ (C.rightMappingSpace x y : SSet.{u}) j s) =
      SimplicialObject.σ (C.rightMappingSpace x' y' : SSet.{u}) j
        ((whisker a b).app (op ⦋n⦌) s) :=
  ConcreteCategory.congr_hom ((whisker a b).naturality (SimplexCategory.σ j).op) s

/-- On vertices (`0`-simplices), `postcomp b` sends every edge `f : C.Edge x y` to an edge
`g : C.Edge x y'` admitting a composition `2`-simplex `Edge.CompStruct f b g` in `C`. -/
theorem exists_compStruct_postcomp {C : SSet.{u}} [Quasicategory C] {x y y' : C _⦋0⦌}
    (b : C.Edge y y') (f : C.Edge x y) :
    Nonempty (Edge.CompStruct f b
      (obj₀Equiv ((postcomp (x := x) b).app (op ⦋0⦌) (obj₀Equiv.symm f)))) := by
  by_cases h : y = y' ∧ HEq b (Edge.id y)
  · rcases h with ⟨rfl, hb⟩
    cases eq_of_heq hb
    rw [postcomp_id]
    change Nonempty (Edge.CompStruct f (Edge.id y) (obj₀Equiv (obj₀Equiv.symm f)))
    rw [Equiv.apply_symm_apply]
    exact ⟨Edge.CompStruct.compId f⟩
  · have hp : postcomp (x := x) b = rawPostcomp x b := by
      rw [postcomp_def]
      simp only [h, ↓reduceDIte]
    rw [hp]
    let σ_b : (Δ[1] : SSet.{u}) ⟶ C := yonedaEquiv.symm b.edge
    let r₀ : slice σ_b ⟶ slice (SSet.const y) :=
      slice.map (stdSimplex.δ (1 : Fin 2)) (𝟙 C)
        (by
          rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq,
            ← const_eq_yonedaEquiv_symm_zero])
    let r₁ : slice σ_b ⟶ slice (SSet.const y') :=
      slice.map (stdSimplex.δ (0 : Fin 2)) (𝟙 C)
        (by
          rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, b.tgt_eq,
            ← const_eq_yonedaEquiv_symm_zero])
    have := isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_slice_map_δ_one b)
    let sec : slice (SSet.const y) ⟶ slice σ_b := section_ r₀
    have hsec : sec ≫ r₀ = 𝟙 (slice (SSet.const y)) := IsSplitEpi.id r₀
    let vf := (fiberSliceIso x y).hom.app (op ⦋0⦌) (obj₀Equiv.symm f)
    let z : (slice σ_b) _⦋0⦌ := sec.app (op ⦋0⦌) vf.1
    let τ : (Δ[2] : SSet.{u}) ⟶ C := (join.stdSimplexIso 0 1).inv ≫ (slice.objEquiv z).1
    have hz_r₀ : r₀.app (op ⦋0⦌) z = vf.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hsec (op ⦋0⦌)) vf.1
    have hd₂ : C.δ 2 (yonedaEquiv τ) = f.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (2 : Fin 3) ≫ (join.stdSimplexIso.{u} 0 1).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[0] Δ[1]) =
          (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) := by
        rw [← cancel_mono (join.stdSimplexIso 0 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        rw [← SSet.stdSimplex.map_id]
        have hR := join.yonedaEquiv_stdSimplexIso_inv_map_hom
          (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) k
        change _ = (yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.map (𝟙 ⦋0⦌))
            (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
          (join.stdSimplexIso 0 1).hom)) k
        rw [hR]
        fin_cases k <;> rfl
      dsimp [τ]
      rw [reassoc_of% hjoin]
      have hr₀_coe : join.map (𝟙 Δ[0]) (stdSimplex.δ (1 : Fin 2)) ≫ (slice.objEquiv z).1 =
          (slice.objEquiv (r₀.app (op ⦋0⦌) z)).1 := by
        dsimp [r₀]
        rw [slice.objEquiv_map_app_coe, Category.comp_id]
      rw [hr₀_coe, hz_r₀]
      dsimp [vf]
      rw [fiberSliceIso_hom_app, objEquiv_toFiberSliceSimplex_coe, Iso.inv_hom_id_assoc,
        Equiv.apply_symm_apply (yonedaEquiv (X := C) (n := ⦋1⦌)) ((obj₀Equiv.symm f).1 : C _⦋1⦌),
        obj₀Equiv_symm_apply_coe]
    have hd₀ : C.δ 0 (yonedaEquiv τ) = b.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (0 : Fin 3) ≫ (join.stdSimplexIso.{u} 0 1).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[0] Δ[1]) = join.inr Δ[0] Δ[1] := by
        rw [Iso.comp_inv_eq]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        have hinr := join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) k
        exact (by fin_cases k <;> rfl : _ = _).trans hinr.symm
      dsimp [τ]
      rw [reassoc_of% hjoin, (slice.objEquiv z).2, Equiv.apply_symm_apply]
    have hd₁ : C.δ 1 (yonedaEquiv τ) =
        (obj₀Equiv ((rawPostcomp x b).app (op ⦋0⦌) (obj₀Equiv.symm f))).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (1 : Fin 3) ≫ (join.stdSimplexIso.{u} 0 1).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[0] Δ[1]) =
          (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) := by
        rw [← cancel_mono (join.stdSimplexIso 0 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        rw [← SSet.stdSimplex.map_id]
        have hR := join.yonedaEquiv_stdSimplexIso_inv_map_hom
          (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) k
        change _ = (yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.map (𝟙 ⦋0⦌))
            (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
          (join.stdSimplexIso 0 1).hom)) k
        rw [hR]
        fin_cases k <;> rfl
      dsimp [τ]
      rw [reassoc_of% hjoin]
      have hr₁_coe : join.map (𝟙 Δ[0]) (stdSimplex.δ (0 : Fin 2)) ≫ (slice.objEquiv z).1 =
          (slice.objEquiv (r₁.app (op ⦋0⦌) z)).1 := by
        dsimp [r₁]
        rw [slice.objEquiv_map_app_coe, Category.comp_id]
      rw [hr₁_coe]
      dsimp [rawPostcomp, r₀, r₁, sec, z, vf]
      rw [obj₀Equiv_fiberSliceIso_inv_app]
      rfl
    exact ⟨Edge.CompStruct.mk (yonedaEquiv τ) hd₂ hd₀ hd₁⟩

/-- On vertices (`0`-simplices), `precomp a` sends every edge `f : C.Edge x y` to an edge
`g : C.Edge x' y` admitting a composition `2`-simplex `Edge.CompStruct a f g` in `C`. -/
theorem exists_compStruct_precomp {C : SSet.{u}} [Quasicategory C] {x' x y : C _⦋0⦌}
    (a : C.Edge x' x) (f : C.Edge x y) :
    Nonempty (Edge.CompStruct a f
      (obj₀Equiv ((precomp (y := y) a).app (op ⦋0⦌) (obj₀Equiv.symm f)))) := by
  by_cases h : x' = x ∧ HEq a (Edge.id x)
  · rcases h with ⟨rfl, ha⟩
    cases eq_of_heq ha
    rw [precomp_id]
    change Nonempty (Edge.CompStruct (Edge.id x') f (obj₀Equiv (obj₀Equiv.symm f)))
    rw [Equiv.apply_symm_apply]
    exact ⟨Edge.CompStruct.idComp f⟩
  · have hp : precomp (y := y) a =
        (fiberSliceIso x y).hom ≫
          RightFibration.fiberPullback (slice.π (SSet.const y : Δ[0] ⟶ C)) a ≫
          (fiberSliceIso x' y).inv := by
      rw [precomp_def]
      simp only [h, ↓reduceDIte]
    rw [hp]
    let q := slice.π (SSet.const y : Δ[0] ⟶ C)
    let z : (fiber q x : SSet.{u}) _⦋0⦌ := (fiberSliceIso x y).hom.app (op ⦋0⦌) (obj₀Equiv.symm f)
    obtain ⟨e, he⟩ := RightFibration.exists_edge_fiberPullback q a z
    let E : (Δ[1] : SSet.{u}) ⟶ slice (SSet.const y : Δ[0] ⟶ C) := yonedaEquiv.symm e.edge
    let τ : (Δ[2] : SSet.{u}) ⟶ C := (join.stdSimplexIso 1 0).inv ≫ (slice.homEquiv E).1
    have hd₂ : C.δ 2 (yonedaEquiv τ) = a.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (2 : Fin 3) ≫ (join.stdSimplexIso.{u} 1 0).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[1] Δ[0]) = join.inl Δ[1] Δ[0] := by
        rw [Iso.comp_inv_eq]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        have hinl := join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) k
        exact (by fin_cases k <;> rfl : _ = _).trans hinl.symm
      dsimp [τ]
      rw [reassoc_of% hjoin, ← slice.comp_π]
      dsimp [E]
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Edge.map_edge, he]
    have hd₀ : C.δ 0 (yonedaEquiv τ) = f.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (0 : Fin 3) ≫ (join.stdSimplexIso.{u} 1 0).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[1] Δ[0]) =
          (join.stdSimplexIso 0 0).inv ≫ join.map (stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[0]) := by
        rw [← cancel_mono (join.stdSimplexIso 1 0).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        rw [← SSet.stdSimplex.map_id]
        have hR := join.yonedaEquiv_stdSimplexIso_inv_map_hom
          (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) k
        change _ = (yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
            (SSet.stdSimplex.map (𝟙 ⦋0⦌)) ≫
          (join.stdSimplexIso 1 0).hom)) k
        rw [hR]
        fin_cases k <;> rfl
      dsimp [τ]
      rw [reassoc_of% hjoin, ← slice.homEquiv_comp_coe]
      have hE₀ : stdSimplex.δ (0 : Fin 2) ≫ E = yonedaEquiv.symm z.1 := by
        dsimp [E]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      rw [hE₀]
      have hcoe : (slice.homEquiv (yonedaEquiv.symm z.1)).1 = (slice.objEquiv z.1).1 := by
        have h1 := slice.objEquiv_app_coe (yonedaEquiv.symm z.1) (yonedaEquiv (𝟙 _))
        rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
          join.map_id, Category.id_comp] at h1
        exact h1.symm
      rw [hcoe]
      dsimp [z]
      rw [fiberSliceIso_hom_app, objEquiv_toFiberSliceSimplex_coe, Iso.inv_hom_id_assoc,
        Equiv.apply_symm_apply (yonedaEquiv (X := C) (n := ⦋1⦌)) ((obj₀Equiv.symm f).1 : C _⦋1⦌),
        obj₀Equiv_symm_apply_coe]
    have hd₁ : C.δ 1 (yonedaEquiv τ) =
        (obj₀Equiv (((fiberSliceIso x y).hom ≫
          RightFibration.fiberPullback q a ≫
          (fiberSliceIso x' y).inv).app (op ⦋0⦌) (obj₀Equiv.symm f))).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hjoin : (stdSimplex.δ (1 : Fin 3) ≫ (join.stdSimplexIso.{u} 1 0).inv :
          (Δ[1] : SSet.{u}) ⟶ join Δ[1] Δ[0]) =
          (join.stdSimplexIso 0 0).inv ≫ join.map (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) := by
        rw [← cancel_mono (join.stdSimplexIso 1 0).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc]
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ ?_
        rw [← SSet.stdSimplex.map_id]
        have hR := join.yonedaEquiv_stdSimplexIso_inv_map_hom
          (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) k
        change _ = (yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
            (SSet.stdSimplex.map (𝟙 ⦋0⦌)) ≫
          (join.stdSimplexIso 1 0).hom)) k
        rw [hR]
        fin_cases k <;> rfl
      dsimp [τ]
      rw [reassoc_of% hjoin, ← slice.homEquiv_comp_coe]
      have hE₁ : stdSimplex.δ (1 : Fin 2) ≫ E =
          yonedaEquiv.symm (((RightFibration.fiberPullback q a).app (op ⦋0⦌) z).1) := by
        dsimp [E]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      rw [hE₁]
      have hcoe : (slice.homEquiv
          (yonedaEquiv.symm (((RightFibration.fiberPullback q a).app (op ⦋0⦌) z).1))).1 =
          (slice.objEquiv (((RightFibration.fiberPullback q a).app (op ⦋0⦌) z).1)).1 := by
        have h1 := slice.objEquiv_app_coe
          (yonedaEquiv.symm (((RightFibration.fiberPullback q a).app (op ⦋0⦌) z).1))
          (yonedaEquiv (𝟙 _))
        rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
          join.map_id, Category.id_comp] at h1
        exact h1.symm
      rw [hcoe]
      dsimp [z]
      rw [obj₀Equiv_fiberSliceIso_inv_app]
    exact ⟨Edge.CompStruct.mk (yonedaEquiv τ) hd₂ hd₀ hd₁⟩

/-- Under `π₀EquivHomotopyCategory`, `mapπ₀ (postcomp b)` acts by post-composing with
`HomotopyCategory.homMk b` in `C.HomotopyCategory`. -/
@[simp]
theorem π₀EquivHomotopyCategory_mapπ₀_postcomp {C : SSet.{u}} [Quasicategory C]
    {x y y' : C _⦋0⦌} (b : C.Edge y y') (c : π₀ (C.rightMappingSpace x y : SSet.{u})) :
    π₀EquivHomotopyCategory x y' (mapπ₀ (postcomp b) c) =
      π₀EquivHomotopyCategory x y c ≫ HomotopyCategory.homMk b := by
  induction c using π₀.rec with
  | mk v =>
    rw [mapπ₀_mk, π₀EquivHomotopyCategory_mk, π₀EquivHomotopyCategory_mk]
    have hv : v = obj₀Equiv.symm (obj₀Equiv v) := (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [hv]
    obtain ⟨cs⟩ := exists_compStruct_postcomp b (obj₀Equiv v)
    exact (HomotopyCategory.homMk_comp_homMk cs).symm

/-- Under `π₀EquivHomotopyCategory`, `mapπ₀ (precomp a)` acts by pre-composing with
`HomotopyCategory.homMk a` in `C.HomotopyCategory`. -/
@[simp]
theorem π₀EquivHomotopyCategory_mapπ₀_precomp {C : SSet.{u}} [Quasicategory C]
    {x' x y : C _⦋0⦌} (a : C.Edge x' x) (c : π₀ (C.rightMappingSpace x y : SSet.{u})) :
    π₀EquivHomotopyCategory x' y (mapπ₀ (precomp a) c) =
      HomotopyCategory.homMk a ≫ π₀EquivHomotopyCategory x y c := by
  induction c using π₀.rec with
  | mk v =>
    rw [mapπ₀_mk, π₀EquivHomotopyCategory_mk, π₀EquivHomotopyCategory_mk]
    have hv : v = obj₀Equiv.symm (obj₀Equiv v) := (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [hv]
    obtain ⟨cs⟩ := exists_compStruct_precomp a (obj₀Equiv v)
    exact (HomotopyCategory.homMk_comp_homMk cs).symm

/-- Under `π₀EquivHomotopyCategory`, `mapπ₀ (whisker a b)` acts by `f ↦ homMk a ≫ f ≫ homMk b`
in `C.HomotopyCategory`. -/
@[simp]
theorem π₀EquivHomotopyCategory_mapπ₀_whisker {C : SSet.{u}} [Quasicategory C]
    {x' x y y' : C _⦋0⦌} (a : C.Edge x' x) (b : C.Edge y y')
    (c : π₀ (C.rightMappingSpace x y : SSet.{u})) :
    π₀EquivHomotopyCategory x' y' (mapπ₀ (whisker a b) c) =
      HomotopyCategory.homMk a ≫ π₀EquivHomotopyCategory x y c ≫ HomotopyCategory.homMk b := by
  rw [whisker_def, mapπ₀_comp_apply, π₀EquivHomotopyCategory_mapπ₀_postcomp,
    π₀EquivHomotopyCategory_mapπ₀_precomp, Category.assoc]

/-- Whiskering along equivalences `a` and `b` in a quasicategory `C` induces a bijection on
connected components `π₀` of right mapping spaces. -/
theorem bijective_mapπ₀_whisker_of_isEquivalence {C : SSet.{u}} [Quasicategory C]
    {x' x y y' : C _⦋0⦌} {a : C.Edge x' x} {b : C.Edge y y'}
    (ha : a.IsEquivalence) (hb : b.IsEquivalence) :
    Function.Bijective (mapπ₀ (whisker a b)) := by
  have : IsIso (HomotopyCategory.homMk a) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a).1 ha
  have : IsIso (HomotopyCategory.homMk b) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk b).1 hb
  let ea : HomotopyCategory.mk x' ≅ HomotopyCategory.mk x := asIso (HomotopyCategory.homMk a)
  let eb : HomotopyCategory.mk y ≅ HomotopyCategory.mk y' := asIso (HomotopyCategory.homMk b)
  let eqvHom : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk x' ⟶ HomotopyCategory.mk y') :=
    { toFun := fun f ↦ ea.hom ≫ f ≫ eb.hom
      invFun := fun g ↦ ea.inv ≫ g ≫ eb.inv
      left_inv := fun f ↦ by simp [Category.assoc]
      right_inv := fun g ↦ by simp [Category.assoc] }
  have hcomp : mapπ₀ (whisker a b) =
      (π₀EquivHomotopyCategory x' y').symm ∘ eqvHom ∘ π₀EquivHomotopyCategory x y := by
    funext c
    apply (π₀EquivHomotopyCategory x' y').injective
    simp [eqvHom, ea, eb]
  rw [hcomp]
  exact (π₀EquivHomotopyCategory x' y').symm.bijective.comp
    (eqvHom.bijective.comp (π₀EquivHomotopyCategory x y).bijective)

end rightMappingSpace

end MappingSpaceWhiskering

/-! ### 4. Concrete Non-Degenerate Witness on `Δ[2]` -/

/-- Non-degenerate witness on the quasicategory `Δ[2]`: for the non-identity edges `0 → 1` and
`1 → 2` in `Δ[2]`, the whiskering map on `rightMappingSpace 1 1` sends `Edge.id 1` to the unique
non-degenerate edge `0 → 2`, and `coherentInvDataSpace Δ[2]` over `Edge.id 1` is weakly
contractible and nonempty. -/
theorem stdSimplex_two_whisker_and_invData_witness :
    let C : SSet.{0} := Δ[2]
    let v₀ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let v₂ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
    let e₀₁ : C.Edge v₀ v₁ :=
      Edge.mk (stdSimplex.edge 2 0 1 (by decide))
        (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
        (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
    let e₁₂ : C.Edge v₁ v₂ :=
      Edge.mk (stdSimplex.edge 2 1 2 (by decide))
        (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
        (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
    v₀ ≠ v₂ ∧
      Nonempty (Edge.CompStruct e₀₁ e₁₂
        (rightMappingSpace.obj₀Equiv
          ((rightMappingSpace.whisker e₀₁ e₁₂).app (op ⦋0⦌)
            (rightMappingSpace.obj₀Equiv.symm (Edge.id v₁))))) ∧
      IsWeaklyContractible
        (coherentInvDataSpace C (eqSpaceVertex (Edge.isEquivalence_id v₁))) := by
  intro C v₀ v₁ v₂ e₀₁ e₁₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h02 : (0 : Fin 3) = 2 := by
      simpa [v₀, v₂] using congrArg stdSimplex.obj₀Equiv h
    omega
  · rw [rightMappingSpace.whisker_def]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    let u₁ := rightMappingSpace.obj₀Equiv
      ((rightMappingSpace.precomp (y := v₁) e₀₁).app (op ⦋0⦌)
        (rightMappingSpace.obj₀Equiv.symm (Edge.id v₁)))
    obtain ⟨cs₁⟩ := rightMappingSpace.exists_compStruct_precomp (y := v₁) e₀₁ (Edge.id v₁)
    have hu₁ : u₁ = e₀₁ := by
      apply Edge.ext
      have hd₂ := cs₁.d₂
      have hd₀ := cs₁.d₀
      have hd₁ := cs₁.d₁
      change (Δ[2] : SSet.{0}).δ 1 cs₁.simplex = u₁.edge at hd₁
      rw [← hd₁, ← hd₂]
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t
      · have h0 : ((Δ[2] : SSet.{0}).δ 1 cs₁.simplex) 0 = cs₁.simplex 0 := rfl
        have h0' : ((Δ[2] : SSet.{0}).δ 2 cs₁.simplex) 0 = cs₁.simplex 0 := rfl
        exact h0.trans h0'.symm
      · have h12 : cs₁.simplex 1 = cs₁.simplex 2 := by
          have ha : ((Δ[2] : SSet.{0}).δ 0 cs₁.simplex) 0 = cs₁.simplex 1 := rfl
          have hb : ((Δ[2] : SSet.{0}).δ 0 cs₁.simplex) 1 = cs₁.simplex 2 := rfl
          rw [hd₀] at ha hb
          exact ha.symm.trans hb
        exact h12.symm
    have hsymm : ((rightMappingSpace.precomp (y := v₁) e₀₁).app (op ⦋0⦌)
        (rightMappingSpace.obj₀Equiv.symm (Edge.id v₁))) =
        rightMappingSpace.obj₀Equiv.symm e₀₁ := by
      apply rightMappingSpace.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact hu₁
    rw [hsymm]
    exact rightMappingSpace.exists_compStruct_postcomp e₁₂ e₀₁
  · exact (isWeaklyContractible_coherentInvDataSpace C
      (eqSpaceVertex (Edge.isEquivalence_id v₁))).2

end SSet

