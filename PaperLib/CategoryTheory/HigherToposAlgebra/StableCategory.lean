module

public import PaperLib.CategoryTheory.HigherToposAlgebra.StableCategory.Basic

/-!
# Examples and Counterexamples for Stable $\infty$-Categories and Monadic $\infty$-Adjunctions

Builds on `PaperLib.CategoryTheory.HigherToposAlgebra.StableCategory.Basic` to establish basic
examples and counterexamples for split simplicial colimits, monadic $\infty$-adjunctions over
`SSet.lModInfty`, and stability of quasicategories.

## Main declarations

* `PaperLib.preservesSplitSimplicialColimits_stdSimplex_zero`: `𝟙 Δ[0]` preserves all split
  simplicial colimits.
* `PaperLib.isMonadicAdjunction_id_stdSimplex_zero`: the identity $\infty$-adjunction on `Δ[0]`
  is monadic over `SSet.lModInfty Δ[0] T`.
* `PaperLib.not_isStable_nerve_discrete_bool`: `nerve (Discrete (ULift Bool))` is nontrivial, not
  pointed, not stable, and its homotopy category has no triangulated structure.
* `PaperLib.not_isMonadicAdjunction_init_terminal_stdSimplex_one`: the initial-object adjunction
  `δ 1 ⊣ from Δ[1] : Δ[0] ⇄ Δ[1]` has a non-conservative right adjoint and is not monadic.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace PaperLib

private noncomputable def isTerminalCosliceStdSimplexZero {K : SSet.{u}}
    (p : K ⟶ (Δ[0] : SSet.{u})) : IsTerminal (coslice p) :=
  IsTerminal.ofUniqueHom (fun _ ↦ coslice.homEquiv.symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun _ _ ↦ coslice.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The identity functor on `Δ[0]` preserves all split simplicial colimits. -/
public theorem preservesSplitSimplicialColimits_stdSimplex_zero :
    PreservesSplitSimplicialColimits (𝟙 (Δ[0] : SSet.{u + 1})) := by
  refine preservesSplitSimplicialColimits_of_hasSmallColimits_and_preservesSmallColimits
    ((hasSmallColimits_iff _).2 fun K p ↦ ?_) (PreservesSmallColimits.id _)
  let e : (Δ[0] : SSet.{u + 1}) ≅ coslice p :=
    IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ (isTerminalCosliceStdSimplexZero p)
  exact (hasColimit_iff p).2 ⟨e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
    (coslice.isColimit_iff _).2 ((stdSimplex.isInitialVertex_zero 0).map_iso e)⟩

private noncomputable def bicatAdjOfIso {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (e : C ≅ D) : Bicategory.Adjunction
      (ObjectProperty.homMk e.hom : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩)
      (ObjectProperty.homMk e.inv : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩) := by
  let f : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk e.hom
  let g : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩ := ObjectProperty.homMk e.inv
  have hfg : 𝟙 _ = f ≫ g := by ext : 1; exact e.hom_inv_id.symm
  have hgf : g ≫ f = 𝟙 _ := by ext : 1; exact e.inv_hom_id
  exact (Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hfg) (eqToIso hgf)).adj

/-- The identity adjunction on `Δ[0]` is monadic over the Eilenberg–Moore $\infty$-category
`lModInfty Δ[0] T`. -/
public theorem isMonadicAdjunction_id_stdSimplex_zero :
    IsMonadicAdjunction (𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Δ[0] : SSet.{u + 1})) := by
  let T : (monadInfty (Δ[0] : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
    (isTerminalMonadInftyStdSimplexZero.from (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let hterm := isTerminalLModInftyStdSimplexZero.{u + 1} T
  let e : lModInfty (Δ[0] : SSet.{u + 1}) T ≅ (Δ[0] : SSet.{u + 1}) :=
    IsTerminal.uniqueUpToIso hterm stdSimplex.isTerminalObj₀
  have he : e.hom = lModForget (Δ[0] : SSet.{u + 1}) T :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hQ : Quasicategory (lModInfty (Δ[0] : SSet.{u + 1}) T) := quasicategory_of_isTerminal hterm
  rw [isMonadicAdjunction_iff]
  refine ⟨isInfinityAdjunction_id _, T, hQ, e.inv, e.inv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stdSimplex.isTerminalObj₀.hom_ext (monadUnderlying _ T) (𝟙 _ ≫ 𝟙 _)]
    exact AreNaturallyEquivalent.refl _
  · rw [← he]; exact (isInfinityAdjunction_iff _ _).2 ⟨bicatAdjOfIso e.symm⟩
  · rw [← he, e.inv_hom_id]
  · rw [Category.id_comp]; exact AreNaturallyEquivalent.refl _
  · let f : (⟨Δ[0], inferInstance⟩ : QCat.{u + 1}) ⟶ ⟨lModInfty _ T, hQ⟩ :=
      ObjectProperty.homMk e.inv
    have _ : IsIso f.hom := inferInstanceAs (IsIso e.inv)
    exact (@isCategoricalEquivalenceMap_iff _ _ _ hQ e.inv).2
      (QCat.IsCategoricalEquivalence.of_isIso f)

/-- `nerve (Discrete (ULift Bool))` is nontrivial, neither pointed nor stable, and its homotopy
category admits no triangulated structure (having no zero object). -/
public theorem not_isStable_nerve_discrete_bool :
    Nontrivial ((nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) ∧
      ¬ IsPointed (nerve (Discrete (ULift.{u} Bool))) ∧
      ¬ IsStable (nerve (Discrete (ULift.{u} Bool))) ∧
      ¬ HasStableTriangulatedHo (nerve (Discrete (ULift.{u} Bool))) := by
  refine ⟨inferInstance, not_isPointed_nerve_discrete_bool, SSet.not_isStable_nerve_discrete_bool,
    fun hTri ↦ ?_⟩
  obtain ⟨_, hZ, _, _, _, _⟩ := (hasStableTriangulatedHo_iff _).1 hTri
  obtain ⟨z, hz⟩ := hZ; induction z using HomotopyCategory.rec with | mk v => ?_
  let b₀ : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    nerveEquiv.symm (Discrete.mk (ULift.up false))
  let b₁ : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    nerveEquiv.symm (Discrete.mk (ULift.up true))
  obtain ⟨c₀, _⟩ := (rightMappingSpace.π₀EquivHomotopyCategory v b₀).surjective (hz.to_ (.mk b₀))
  obtain ⟨c₁, _⟩ := (rightMappingSpace.π₀EquivHomotopyCategory v b₁).surjective (hz.to_ (.mk b₁))
  induction c₀ using π₀.rec with | mk s₀ => ?_; induction c₁ using π₀.rec with | mk s₁ => ?_
  have h₀ := Discrete.eq_of_hom (nerve.homEquiv (rightMappingSpace.obj₀Equiv s₀))
  have h₁ := Discrete.eq_of_hom (nerve.homEquiv (rightMappingSpace.obj₀Equiv s₁))
  rw [Equiv.apply_symm_apply] at h₀ h₁
  exact Bool.false_ne_true (congrArg ULift.down (h₀.symm.trans h₁))

private def stdSimplexOneIsoNerveFinTwo :
    (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) where
  hom :=
    { app k := ↾fun s ↦
        { obj r := ULift.up ((stdSimplex.objEquiv s).toOrderHom r)
          map h := homOfLE (ULift.up_le.2
            ((stdSimplex.objEquiv s).toOrderHom.monotone (leOfHom h))) }
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  inv :=
    { app k := ↾fun s ↦ stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun r ↦ (s.obj r).down,
          fun _ _ h ↦ ULift.up_le.1 (leOfHom (s.map (homOfLE h)))⟩)
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
        stdSimplex.objEquiv.injective (by ext r; rfl) }
  hom_inv_id := by ext k s; exact stdSimplex.objEquiv.injective (by ext r; rfl)
  inv_hom_id := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro s
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The initial-object adjunction `δ 1 ⊣ from Δ[1] : Δ[0] ⇄ Δ[1]` has a non-conservative right
adjoint and is not monadic (since `lModInfty Δ[0] T` is terminal for every $\infty$-monad `T` on
`Δ[0]`, whereas `Δ[1]` is not equivalent to a terminal quasicategory). -/
public theorem not_isMonadicAdjunction_init_terminal_stdSimplex_one :
    Nontrivial ((Δ[1] : SSet.{u + 1}) _⦋0⦌) ∧
      IsInfinityAdjunction (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ∧
      ¬ IsConservative (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ∧
      ¬ IsMonadicAdjunction (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) := by
  let F : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let U : (Δ[1] : SSet.{u + 1}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  have hconsIso : ∀ {X Y : SSet.{u + 1}} (e : X ≅ Y), IsConservative e.hom := fun e ↦
    ⟨fun _ _ f hf ↦ (Edge.isEquivalence_iff_of_edge_eq (e := (f.map e.hom).map e.inv) (e' := f)
      (by simp [Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        e.hom_inv_id])).1 (hf.map e.inv)⟩
  have hnotCons : ¬ IsConservative U := fun hU ↦ by
    let eT : (Δ[0] : SSet.{u + 1}) ≅ ⊤_ SSet.{u + 1} :=
      IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ terminalIsTerminal
    have _ : IsConservative eT.hom := hconsIso eT
    have hcomp : U ≫ eT.hom = terminal.from (Δ[1] : SSet.{u + 1}) := terminal.hom_ext _ _
    exact not_isConservative_terminal_from_stdSimplex_one (hcomp ▸ inferInstance)
  have hadj : IsInfinityAdjunction F U := by
    let e0hom : (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} (Fin 1)) :=
      { app _ := ↾fun _ ↦ { obj _ := ULift.up 0, map _ := 𝟙 _ }
        naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
    let e0 : (Δ[0] : SSet.{u + 1}) ≅ nerve (ULift.{u + 1} (Fin 1)) :=
      Iso.mk e0hom (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by
          apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro s
          exact ComposableArrows.ext (fun _ ↦ ULift.ext (Subsingleton.elim _ _))
            (fun _ _ ↦ Subsingleton.elim _ _))
    let e1 := stdSimplexOneIsoNerveFinTwo.{u + 1}
    let L : ULift.{u + 1} (Fin 1) ⥤ ULift.{u + 1} (Fin 2) := (Functor.const _).obj (ULift.up 0)
    let R : ULift.{u + 1} (Fin 2) ⥤ ULift.{u + 1} (Fin 1) := (Functor.const _).obj (ULift.up 0)
    let adj01 : L ⊣ R := Adjunction.mkOfUnitCounit
      { unit := { app _ := homOfLE (ULift.up_le.2 (Fin.le_of_eq (Subsingleton.elim _ _))) }
        counit := { app _ := homOfLE (ULift.up_le.2 (Fin.zero_le _)) }
        left_triangle := by ext x; rfl
        right_triangle := by ext x; rfl }
    obtain ⟨adjN⟩ :=
      (isInfinityAdjunction_iff _ _).1 (isInfinityAdjunction_nerveMap_of_adjunction adj01)
    let adjFull := ((bicatAdjOfIso e0).comp adjN).comp (bicatAdjOfIso e1.symm)
    have hF : (e0.hom ≫ CategoryTheory.nerveMap L) ≫ e1.symm.hom = F := by
      ext k s; apply stdSimplex.objEquiv.injective; ext r
      change (0 : Fin 2).1 = ((stdSimplex.objEquiv (F.app k s)).toOrderHom r).1
      rw [show stdSimplex.objEquiv (F.app k s) =
        stdSimplex.objEquiv s ≫ SimplexCategory.δ (1 : Fin 2) from rfl]
      change 0 = (Fin.succAbove (1 : Fin 2) ((stdSimplex.objEquiv s).toOrderHom r)).1
      rw [Fin.eq_zero ((stdSimplex.objEquiv s).toOrderHom r)]; rfl
    have hU : e1.symm.inv ≫ CategoryTheory.nerveMap R ≫ e0.inv = U :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    let Q0 : QCat.{u + 1} := ⟨Δ[0], inferInstance⟩
    let QN0 : QCat.{u + 1} := ⟨nerve (ULift.{u + 1} (Fin 1)), inferInstance⟩
    let QN1 : QCat.{u + 1} := ⟨nerve (ULift.{u + 1} (Fin 2)), inferInstance⟩
    let Q1 : QCat.{u + 1} := ⟨Δ[1], inferInstance⟩
    exact (isInfinityAdjunction_iff F U).2 ⟨by
      have hL : ((ObjectProperty.homMk e0.hom : Q0 ⟶ QN0) ≫
          (ObjectProperty.homMk (CategoryTheory.nerveMap L) : QN0 ⟶ QN1)) ≫
          (ObjectProperty.homMk e1.symm.hom : QN1 ⟶ Q1) =
          (ObjectProperty.homMk F : Q0 ⟶ Q1) := by ext : 1; exact hF
      have hR : (ObjectProperty.homMk e1.symm.inv : Q1 ⟶ QN1) ≫
          (ObjectProperty.homMk (CategoryTheory.nerveMap R) : QN1 ⟶ QN0) ≫
          (ObjectProperty.homMk e0.inv : QN0 ⟶ Q0) =
          (ObjectProperty.homMk U : Q1 ⟶ Q0) := by ext : 1; exact hU
      exact hL ▸ hR ▸ adjFull⟩
  refine ⟨inferInstance, hadj, hnotCons, fun hm ↦ ?_⟩
  obtain ⟨_, T, hQ, _, comp, _, _, hcomp, _, hEq⟩ := (isMonadicAdjunction_iff _ _).1 hm
  let e : lModInfty (Δ[0] : SSet.{u + 1}) T ≅ (Δ[0] : SSet.{u + 1}) :=
    IsTerminal.uniqueUpToIso (isTerminalLModInftyStdSimplexZero T) stdSimplex.isTerminalObj₀
  have he : e.hom = lModForget (Δ[0] : SSet.{u + 1}) T := stdSimplex.isTerminalObj₀.hom_ext _ _
  have _ : Quasicategory (lModInfty (Δ[0] : SSet.{u + 1}) T) := hQ
  have _ : IsConservative (lModForget (Δ[0] : SSet.{u + 1}) T) := he ▸ hconsIso e
  have _ : IsConservative comp := hEq.isConservative
  exact hnotCons (by change IsConservative (stdSimplex.isTerminalObj₀.from Δ[1]); rw [← hcomp]
                     infer_instance)

end PaperLib
