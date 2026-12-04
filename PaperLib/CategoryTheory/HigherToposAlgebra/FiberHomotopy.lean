module

public import PaperLib.CategoryTheory.HigherToposAlgebra.FilteredFiber
public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.HigherToposAlgebra.MappingSpaceBridge
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModel

import PaperLib.AlgebraicTopology.Quasicategory.Limit
import PaperLib.AlgebraicTopology.Quasicategory.PointDiagram
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Fiber Homotopy Equivalences and Left/Right Mapping Spaces

Fiber homotopy equivalences for right fibrations over vertex equivalences and for Kan fibrations
over arbitrary edges, preservation of weak contractibility and small Kan models under simplicial
homotopy equivalence, and the simplicial homotopy equivalence between `rightMappingSpace` and
`leftMappingSpace` in any quasicategory.
-/

public section

universe u v

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

section FiberHomotopyEquiv

private lemma fiber_ι_comp {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌) :
    (fiber q x).ι ≫ q = const x := by
  rw [← range_le_fiber_iff]
  rintro _ _ ⟨z, rfl⟩
  exact z.2

private lemma const_eq_yonedaEquiv_symm {X : SSet.{v}} (x : X _⦋0⦌) :
    (const x : (Δ[0] : SSet.{v}) ⟶ X) = yonedaEquiv.symm x := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact yonedaEquiv_const x

private lemma const_app_one_eq_σ {X : SSet.{v}} (x : X _⦋0⦌) :
    yonedaEquiv (const x : (Δ[1] : SSet.{v}) ⟶ X) = X.σ 0 x := by
  have h1 : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
    ext i; fin_cases i <;> rfl
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
  rw [h1]

private lemma ihom_map_constMaps_app {K P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌)
    (f : K ⟶ (fiber q x : SSet.{v})) :
    ((ihom K).map q).app (op ⦋0⦌) ((ihomObj₀Equiv K P).symm (f ≫ (fiber q x).ι)) =
      (constMaps K B).app (op ⦋0⦌) x := by
  apply (ihomObj₀Equiv K B).injective
  rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Category.assoc, fiber_ι_comp,
    comp_const, ihomObj₀Equiv_constMaps_app]

private lemma lift_edge_starting_rightFibration {P B : SSet.{v}} (q : P ⟶ B)
    [RightFibration q] {x y : B _⦋0⦌} (e : B.Edge x y) (he : e.IsEquivalence) :
    ∃ (f : (fiber q x : SSet.{v}) ⟶ (fiber q y : SSet.{v}))
      (α : (Δ[1] : SSet.{v}) ⟶ (ihom (fiber q x : SSet.{v})).obj P),
      stdSimplex.δ (1 : Fin 2) ≫ α =
        yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (fiber q x).ι) ∧
      stdSimplex.δ (0 : Fin 2) ≫ α =
        yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (f ≫ (fiber q y).ι)) ∧
      α ≫ (ihom (fiber q x : SSet.{v})).map q =
        yonedaEquiv.symm (e.map (constMaps (fiber q x : SSet.{v}) B)).edge := by
  let Fx : SSet.{v} := (fiber q x : SSet.{v})
  let Fy : SSet.{v} := (fiber q y : SSet.{v})
  let v₀ : ((ihom Fx).obj P) _⦋0⦌ := (ihomObj₀Equiv Fx P).symm (fiber q x).ι
  let b : (Δ[1] : SSet.{v}) ⟶ (ihom Fx).obj B :=
    yonedaEquiv.symm (e.map (constMaps Fx B)).edge
  have hv₀ : ((ihom Fx).map q).app (op ⦋0⦌) v₀ = (constMaps Fx B).app (op ⦋0⦌) x := by
    simpa [v₀, Fx] using ihom_map_constMaps_app q x (𝟙 Fx)
  have hsq : CommSq (const v₀ : (Λ[1, 0] : SSet.{v}) ⟶ (ihom Fx).obj P) Λ[1, 0].ι
      ((ihom Fx).map q) b := ⟨horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (e.map (constMaps Fx B)).src_eq,
      const_comp, comp_const, hv₀, const_eq_yonedaEquiv_symm]⟩
  have hb_eq : (Edge.mk' (yonedaEquiv b)).IsEquivalence := by
    have hEq : (Edge.mk' (yonedaEquiv b)).edge = (e.map (constMaps Fx B)).edge :=
      yonedaEquiv.apply_symm_apply _
    exact (Edge.isEquivalence_iff_of_edge_eq hEq).2 (he.map (constMaps Fx B))
  have hl := RightFibration.hasLift_of_isEquivalence ((ihom Fx).map q) hsq hb_eq
  let α : (Δ[1] : SSet.{v}) ⟶ (ihom Fx).obj P := hl.exists_lift.some.l
  have hα_left : Λ[1, 0].ι ≫ α = const v₀ := hl.exists_lift.some.fac_left
  have hα_right : α ≫ (ihom Fx).map q = b := hl.exists_lift.some.fac_right
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ α = yonedaEquiv.symm v₀ := by
    rw [← horn.ι_ι_assoc (n := 0) 0 1 (by decide), hα_left, comp_const, const_eq_yonedaEquiv_symm]
  let v₁ : ((ihom Fx).obj P) _⦋0⦌ := yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ α)
  have hv₁_q : ((ihom Fx).map q).app (op ⦋0⦌) v₁ = (constMaps Fx B).app (op ⦋0⦌) y := by
    dsimp [v₁]
    rw [← yonedaEquiv_comp, Category.assoc, hα_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, (e.map (constMaps Fx B)).tgt_eq]
  have hf_le : Subcomplex.range (ihomObj₀Equiv Fx P v₁) ≤ fiber q y := by
    rw [range_le_fiber_iff, ← ihomObj₀Equiv_ihom_map_app, hv₁_q, ihomObj₀Equiv_constMaps_app]
  let f : Fx ⟶ Fy := Subcomplex.lift (ihomObj₀Equiv Fx P v₁) hf_le
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ α =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (f ≫ (fiber q y).ι)) := by
    rw [Subcomplex.lift_ι, Equiv.symm_apply_apply]
    exact (yonedaEquiv.symm_apply_apply _).symm
  exact ⟨f, α, hδ₁, hδ₀, hα_right⟩

private noncomputable def homotopy_from_edge_over_id {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌)
    {u v : (fiber q x : SSet.{v}) ⟶ (fiber q x : SSet.{v})}
    (γ : (Δ[1] : SSet.{v}) ⟶ (ihom (fiber q x : SSet.{v})).obj P)
    (hγ₁ : stdSimplex.δ (1 : Fin 2) ≫ γ =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (u ≫ (fiber q x).ι)))
    (hγ₀ : stdSimplex.δ (0 : Fin 2) ≫ γ =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (v ≫ (fiber q x).ι)))
    (hγq : γ ≫ (ihom (fiber q x : SSet.{v})).map q =
      yonedaEquiv.symm ((constMaps (fiber q x : SSet.{v}) B).app (op ⦋1⦌) (B.σ 0 x))) :
    Homotopy u v := by
  let Fx : SSet.{v} := (fiber q x : SSet.{v})
  let H_P : Fx ⊗ Δ[1] ⟶ P := uncurry γ
  have hHP_q : H_P ≫ q = const x := by
    dsimp [H_P]
    rw [← uncurry_natural_right, hγq]
    have hconst : yonedaEquiv.symm ((constMaps Fx B).app (op ⦋1⦌) (B.σ 0 x)) =
        (const ((constMaps Fx B).app (op ⦋0⦌) x) : Δ[1] ⟶ (ihom Fx).obj B) := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, const_app_one_eq_σ]
      exact ConcreteCategory.congr_hom ((constMaps Fx B).naturality
        (SimplexCategory.σ (0 : Fin 1)).op) x
    rw [hconst]
    have h2 : (const ((constMaps Fx B).app (op ⦋0⦌) x) : Δ[1] ⟶ (ihom Fx).obj B) =
        curry (fst Fx Δ[1] ≫ const x) := by
      rw [← const_ihomObj₀Equiv_symm]
      congr 1
      apply (ihomObj₀Equiv Fx B).injective
      rw [ihomObj₀Equiv_constMaps_app, Equiv.apply_symm_apply]
    rw [h2, uncurry_curry, comp_const]
  let H_F : Fx ⊗ Δ[1] ⟶ Fx := Subcomplex.lift H_P ((range_le_fiber_iff H_P q x).2 hHP_q)
  have hδ₁_eq : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  have hδ₀_eq : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 1) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  have hH₀ : ι₀ ≫ H_F = u := by
    rw [← cancel_mono (fiber q x).ι, Category.assoc, Subcomplex.lift_ι]
    have h1 : ι₀ ≫ H_P =
        lift (𝟙 Fx) (stdSimplex.isTerminalObj₀.from Fx) ≫
          (Fx ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry γ := by
      have hl : ι₀ = lift (𝟙 Fx) (stdSimplex.isTerminalObj₀.from Fx) ≫
          (Fx ◁ stdSimplex.δ (1 : Fin 2)) := by
        ext : 1 <;> simp [ι₀, hδ₁_eq, comp_const]
      rw [← Category.assoc, ← hl]
    rw [h1, ← uncurry_natural_left, hγ₁, yonedaEquiv_symm_ihomObj₀Equiv_symm, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  have hH₁ : ι₁ ≫ H_F = v := by
    rw [← cancel_mono (fiber q x).ι, Category.assoc, Subcomplex.lift_ι]
    have h1 : ι₁ ≫ H_P =
        lift (𝟙 Fx) (stdSimplex.isTerminalObj₀.from Fx) ≫
          (Fx ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry γ := by
      have hl : ι₁ = lift (𝟙 Fx) (stdSimplex.isTerminalObj₀.from Fx) ≫
          (Fx ◁ stdSimplex.δ (0 : Fin 2)) := by
        ext : 1 <;> simp [ι₁, hδ₀_eq, comp_const]
      rw [← Category.assoc, ← hl]
    rw [h1, ← uncurry_natural_left, hγ₀, yonedaEquiv_symm_ihomObj₀Equiv_symm, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  exact Homotopy.mk' H_F hH₀ hH₁

private lemma stdSimplex_δ_comp_δ_eq {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (i' : Fin (n + 2)) (j' : Fin (n + 3))
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j =
      SimplexCategory.δ i' ≫ SimplexCategory.δ j') :
    (stdSimplex.δ i ≫ stdSimplex.δ j : (Δ[n] : SSet.{v}) ⟶ Δ[n + 2]) =
      stdSimplex.δ i' ≫ stdSimplex.δ j' := by
  change SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.stdSimplex.map (SimplexCategory.δ j) =
    SSet.stdSimplex.map (SimplexCategory.δ i') ≫ SSet.stdSimplex.map (SimplexCategory.δ j')
  rw [← Functor.map_comp, ← Functor.map_comp, h]

private noncomputable def compose_lifted_edges_rightFibration {P B : SSet.{v}} (q : P ⟶ B)
    [RightFibration q] {x y : B _⦋0⦌} {e₁ : B.Edge x y} {e₂ : B.Edge y x}
    (c : Edge.CompStruct e₁ e₂ (Edge.id x))
    {f : (fiber q x : SSet.{v}) ⟶ (fiber q y : SSet.{v})}
    {g : (fiber q y : SSet.{v}) ⟶ (fiber q x : SSet.{v})}
    (α : (Δ[1] : SSet.{v}) ⟶ (ihom (fiber q x : SSet.{v})).obj P)
    (β : (Δ[1] : SSet.{v}) ⟶ (ihom (fiber q y : SSet.{v})).obj P)
    (hα₁ : stdSimplex.δ (1 : Fin 2) ≫ α =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (fiber q x).ι))
    (hα₀ : stdSimplex.δ (0 : Fin 2) ≫ α =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q x : SSet.{v}) P).symm (f ≫ (fiber q y).ι)))
    (hαq : α ≫ (ihom (fiber q x : SSet.{v})).map q =
      yonedaEquiv.symm (e₁.map (constMaps (fiber q x : SSet.{v}) B)).edge)
    (hβ₁ : stdSimplex.δ (1 : Fin 2) ≫ β =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q y : SSet.{v}) P).symm (fiber q y).ι))
    (hβ₀ : stdSimplex.δ (0 : Fin 2) ≫ β =
      yonedaEquiv.symm ((ihomObj₀Equiv (fiber q y : SSet.{v}) P).symm (g ≫ (fiber q x).ι)))
    (hβq : β ≫ (ihom (fiber q y : SSet.{v})).map q =
      yonedaEquiv.symm (e₂.map (constMaps (fiber q y : SSet.{v}) B)).edge) :
    Homotopy (𝟙 (fiber q x : SSet.{v})) (f ≫ g) := by
  let Fx : SSet.{v} := (fiber q x : SSet.{v})
  let Fy : SSet.{v} := (fiber q y : SSet.{v})
  let β' : (Δ[1] : SSet.{v}) ⟶ (ihom Fx).obj P := β ≫ (pre f).app P
  have hβ'₁ : stdSimplex.δ (1 : Fin 2) ≫ β' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (f ≫ (fiber q y).ι)) := by
    dsimp [β']
    rw [reassoc_of% hβ₁, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
  have hβ'₀ : stdSimplex.δ (0 : Fin 2) ≫ β' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm ((f ≫ g) ≫ (fiber q x).ι)) := by
    dsimp [β']
    rw [reassoc_of% hβ₀, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm, Category.assoc]
  have hβ'q : β' ≫ (ihom Fx).map q = yonedaEquiv.symm (e₂.map (constMaps Fx B)).edge := by
    dsimp [β']
    rw [Category.assoc, ← (pre f).naturality q, reassoc_of% hβq, yonedaEquiv_symm_comp]
    congr 1
    change ((constMaps Fy B ≫ (pre f).app B).app (op ⦋1⦌)) e₂.edge =
      (constMaps Fx B).app (op ⦋1⦌) e₂.edge
    rw [constMaps_pre]
  let h : (Λ[2, 1] : SSet.{v}) ⟶ (ihom Fx).obj P :=
    horn₂₁.isPushout.desc α β' (by rw [hα₀, hβ'₁])
  let σ_B : (Δ[2] : SSet.{v}) ⟶ (ihom Fx).obj B :=
    yonedaEquiv.symm ((constMaps Fx B).app (op ⦋2⦌) c.simplex)
  have hsq : CommSq h Λ[2, 1].ι ((ihom Fx).map q) σ_B := ⟨horn₂₁.isPushout.hom_ext
    (by
      rw [horn₂₁.isPushout.inl_desc_assoc, hαq, horn.ι_ι_assoc (n := 1) 1 2 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply, c.d₂]
      rfl)
    (by
      rw [horn₂₁.isPushout.inr_desc_assoc, hβ'q, horn.ι_ι_assoc (n := 1) 1 0 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply, c.d₀]
      rfl)⟩
  have : HasLiftingProperty Λ[2, 1].ι ((ihom Fx).map q) :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (1 : Fin 3) (by decide)
  let σ_P : (Δ[2] : SSet.{v}) ⟶ (ihom Fx).obj P := hsq.lift
  have hγ₁ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ_P =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (𝟙 Fx ≫ (fiber q x).ι)) := by
    have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁ ≫ Λ[2, 1].ι := by
      rw [horn.ι_ι]
      exact stdSimplex_δ_comp_δ_eq 1 1 1 2
        (SimplexCategory.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide)).symm
    rw [reassoc_of% hδ, hsq.fac_left, horn₂₁.isPushout.inl_desc, hα₁, Category.id_comp]
  have hγ₀ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ_P =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm ((f ≫ g) ≫ (fiber q x).ι)) := by
    have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
        stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₁₂ ≫ Λ[2, 1].ι := by
      rw [horn.ι_ι]
      exact stdSimplex_δ_comp_δ_eq 0 1 0 0
        (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide))
    rw [reassoc_of% hδ, hsq.fac_left, horn₂₁.isPushout.inr_desc, hβ'₀]
  have hγq : (stdSimplex.δ (1 : Fin 3) ≫ σ_P) ≫ (ihom Fx).map q =
      yonedaEquiv.symm ((constMaps Fx B).app (op ⦋1⦌) (B.σ 0 x)) := by
    rw [Category.assoc, hsq.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      ← δ_naturality_apply, c.d₁]
    rfl
  exact homotopy_from_edge_over_id q x (stdSimplex.δ (1 : Fin 3) ≫ σ_P) hγ₁ hγ₀ hγq

/-- **Fiber homotopy equivalence for right fibrations**: if `q : P ⟶ B` is a right fibration and
`e : B.Edge x y` is an equivalence in `B`, then the fibers `fiber q x` and `fiber q y` are
simplicially homotopy equivalent. -/
theorem exists_homotopyEquiv_fiber_of_areEquivalentVertices_rightFibration {P B : SSet.{v}}
    (q : P ⟶ B) [RightFibration q] {x y : B _⦋0⦌} (e : B.Edge x y) (he : e.IsEquivalence) :
    ∃ (f : (fiber q x : SSet.{v}) ⟶ (fiber q y : SSet.{v}))
      (g : (fiber q y : SSet.{v}) ⟶ (fiber q x : SSet.{v})),
      Nonempty (Homotopy (𝟙 (fiber q x : SSet.{v})) (f ≫ g)) ∧
      Nonempty (Homotopy (𝟙 (fiber q y : SSet.{v})) (g ≫ f)) := by
  let I := he.invStruct
  have hI_inv : I.inv.IsEquivalence :=
    Edge.InvStruct.isEquivalence { inv := e, homInvId := I.invHomId, invHomId := I.homInvId }
  obtain ⟨f, α, hα₁, hα₀, hαq⟩ := lift_edge_starting_rightFibration q e he
  obtain ⟨g, β, hβ₁, hβ₀, hβq⟩ := lift_edge_starting_rightFibration q I.inv hI_inv
  exact ⟨f, g,
    ⟨compose_lifted_edges_rightFibration q I.homInvId α β hα₁ hα₀ hαq hβ₁ hβ₀ hβq⟩,
    ⟨compose_lifted_edges_rightFibration q I.invHomId β α hβ₁ hβ₀ hβq hα₁ hα₀ hαq⟩⟩

/-- **Fiber homotopy equivalence for Kan fibrations**: if `q : P ⟶ B` is a Kan fibration and
`e : B.Edge x y` is any edge in `B`, then the fibers `fiber q x` and `fiber q y` are simplicially
homotopy equivalent. -/
theorem exists_homotopyEquiv_fiber_of_edge_fibration {P B : SSet.{v}} (q : P ⟶ B) [Fibration q]
    {x y : B _⦋0⦌} (e : B.Edge x y) :
    ∃ (f : (fiber q x : SSet.{v}) ⟶ (fiber q y : SSet.{v}))
      (g : (fiber q y : SSet.{v}) ⟶ (fiber q x : SSet.{v})),
      Nonempty (Homotopy (f ≫ g) (𝟙 (fiber q x : SSet.{v}))) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 (fiber q y : SSet.{v}))) := by
  let Fx : SSet.{v} := (fiber q x : SSet.{v})
  let Fy : SSet.{v} := (fiber q y : SSet.{v})
  have hFx_fib : Fibration ((ihom Fx).map q) :=
    fibration_pullbackObjObjπ (Functor.PullbackObjObj.ofIsInitial
      MonoidalClosed.internalHom (initial.to Fx) q initialIsInitial)
  have hFy_fib : Fibration ((ihom Fy).map q) :=
    fibration_pullbackObjObjπ (Functor.PullbackObjObj.ofIsInitial
      MonoidalClosed.internalHom (initial.to Fy) q initialIsInitial)
  have hFx_lift (n : ℕ) (i : Fin (n + 2)) :
      HasLiftingProperty Λ[n + 1, i].ι ((ihom Fx).map q) :=
    (modelCategoryQuillen.fibration_iff _).1 hFx_fib Λ[n + 1, i].ι
      ((MorphismProperty.iSup_iff _ _).2 ⟨n, MorphismProperty.ofHoms.mk i⟩)
  have hFy_lift (n : ℕ) (i : Fin (n + 2)) :
      HasLiftingProperty Λ[n + 1, i].ι ((ihom Fy).map q) :=
    (modelCategoryQuillen.fibration_iff _).1 hFy_fib Λ[n + 1, i].ι
      ((MorphismProperty.iSup_iff _ _).2 ⟨n, MorphismProperty.ofHoms.mk i⟩)
  let vx : ((ihom Fx).obj P) _⦋0⦌ := (ihomObj₀Equiv Fx P).symm (fiber q x).ι
  let vy : ((ihom Fy).obj P) _⦋0⦌ := (ihomObj₀Equiv Fy P).symm (fiber q y).ι
  have hvx : ((ihom Fx).map q).app (op ⦋0⦌) vx = (constMaps Fx B).app (op ⦋0⦌) x := by
    simpa [vx, Fx] using ihom_map_constMaps_app q x (𝟙 Fx)
  have hvy : ((ihom Fy).map q).app (op ⦋0⦌) vy = (constMaps Fy B).app (op ⦋0⦌) y := by
    simpa [vy, Fy] using ihom_map_constMaps_app q y (𝟙 Fy)
  have hsqα : CommSq (const vx : (Λ[1, 0] : SSet.{v}) ⟶ (ihom Fx).obj P) Λ[1, 0].ι
      ((ihom Fx).map q) (yonedaEquiv.symm (e.map (constMaps Fx B)).edge) :=
    ⟨horn.hom_ext' fun j hj ↦ by
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (e.map (constMaps Fx B)).src_eq,
        const_comp, comp_const, hvx, const_eq_yonedaEquiv_symm]⟩
  have := hFx_lift 0 0
  let α : (Δ[1] : SSet.{v}) ⟶ (ihom Fx).obj P := hsqα.lift
  have hα₁ : stdSimplex.δ (1 : Fin 2) ≫ α = yonedaEquiv.symm vx := by
    rw [← horn.ι_ι_assoc (n := 0) 0 1 (by decide), hsqα.fac_left, comp_const,
      const_eq_yonedaEquiv_symm]
  let vf : ((ihom Fx).obj P) _⦋0⦌ := yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ α)
  have hvf : ((ihom Fx).map q).app (op ⦋0⦌) vf = (constMaps Fx B).app (op ⦋0⦌) y := by
    dsimp [vf]
    rw [← yonedaEquiv_comp, Category.assoc, hsqα.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, (e.map (constMaps Fx B)).tgt_eq]
  let f : Fx ⟶ Fy := Subcomplex.lift (ihomObj₀Equiv Fx P vf)
    (by rw [range_le_fiber_iff, ← ihomObj₀Equiv_ihom_map_app, hvf, ihomObj₀Equiv_constMaps_app])
  have hα₀ : stdSimplex.δ (0 : Fin 2) ≫ α =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (f ≫ (fiber q y).ι)) := by
    rw [Subcomplex.lift_ι, Equiv.symm_apply_apply]; exact (yonedaEquiv.symm_apply_apply _).symm
  have hsqβ : CommSq (const vy : (Λ[1, 1] : SSet.{v}) ⟶ (ihom Fy).obj P) Λ[1, 1].ι
      ((ihom Fy).map q) (yonedaEquiv.symm (e.map (constMaps Fy B)).edge) :=
    ⟨horn.hom_ext' fun j hj ↦ by
      obtain rfl : j = 0 := by fin_cases j <;> simp_all
      rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, (e.map (constMaps Fy B)).tgt_eq,
        const_comp, comp_const, hvy, const_eq_yonedaEquiv_symm]⟩
  have := hFy_lift 0 1
  let β : (Δ[1] : SSet.{v}) ⟶ (ihom Fy).obj P := hsqβ.lift
  have hβ₀ : stdSimplex.δ (0 : Fin 2) ≫ β = yonedaEquiv.symm vy := by
    rw [← horn.ι_ι_assoc (n := 0) 1 0 (by decide), hsqβ.fac_left, comp_const,
      const_eq_yonedaEquiv_symm]
  let vg : ((ihom Fy).obj P) _⦋0⦌ := yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ β)
  have hvg : ((ihom Fy).map q).app (op ⦋0⦌) vg = (constMaps Fy B).app (op ⦋0⦌) x := by
    dsimp [vg]
    rw [← yonedaEquiv_comp, Category.assoc, hsqβ.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, (e.map (constMaps Fy B)).src_eq]
  let g : Fy ⟶ Fx := Subcomplex.lift (ihomObj₀Equiv Fy P vg)
    (by rw [range_le_fiber_iff, ← ihomObj₀Equiv_ihom_map_app, hvg, ihomObj₀Equiv_constMaps_app])
  have hβ₁ : stdSimplex.δ (1 : Fin 2) ≫ β =
      yonedaEquiv.symm ((ihomObj₀Equiv Fy P).symm (g ≫ (fiber q x).ι)) := by
    rw [Subcomplex.lift_ι, Equiv.symm_apply_apply]; exact (yonedaEquiv.symm_apply_apply _).symm
  let β' : (Δ[1] : SSet.{v}) ⟶ (ihom Fx).obj P := β ≫ (pre f).app P
  have hβ'₀ : stdSimplex.δ (0 : Fin 2) ≫ β' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm (f ≫ (fiber q y).ι)) := by
    dsimp [β']
    rw [reassoc_of% hβ₀, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
  have hβ'₁ : stdSimplex.δ (1 : Fin 2) ≫ β' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fx P).symm ((f ≫ g) ≫ (fiber q x).ι)) := by
    dsimp [β']
    rw [reassoc_of% hβ₁, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm, Category.assoc]
  have hβ'q : β' ≫ (ihom Fx).map q = yonedaEquiv.symm (e.map (constMaps Fx B)).edge := by
    dsimp [β']
    rw [Category.assoc, ← (pre f).naturality q, reassoc_of% hsqβ.fac_right, yonedaEquiv_symm_comp]
    congr 1
    change ((constMaps Fy B ≫ (pre f).app B).app (op ⦋1⦌)) e.edge =
      (constMaps Fx B).app (op ⦋1⦌) e.edge
    rw [constMaps_pre]
  let h₁ : (Λ[2, 2] : SSet.{v}) ⟶ (ihom Fx).obj P :=
    horn₂₂.isPushout.desc β' α (by rw [hβ'₀, hα₀])
  let σ₀_B : (Δ[2] : SSet.{v}) ⟶ (ihom Fx).obj B :=
    yonedaEquiv.symm ((constMaps Fx B).app (op ⦋2⦌) (B.σ 0 e.edge))
  have hsq₁ : CommSq h₁ Λ[2, 2].ι ((ihom Fx).map q) σ₀_B := ⟨horn₂₂.isPushout.hom_ext
    (by
      rw [horn₂₂.isPushout.inl_desc_assoc, hβ'q, horn.ι_ι_assoc (n := 1) 2 1 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply]
      have hd₁ : B.δ 1 (B.σ 0 e.edge) = e.edge :=
        ConcreteCategory.congr_hom (B.δ_comp_σ_succ (n := 1) (i := 0)) e.edge
      rw [hd₁]; rfl)
    (by
      rw [horn₂₂.isPushout.inr_desc_assoc, hsqα.fac_right, horn.ι_ι_assoc (n := 1) 2 0 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply]
      have hd₀ : B.δ 0 (B.σ 0 e.edge) = e.edge :=
        ConcreteCategory.congr_hom (B.δ_comp_σ_self (n := 1) (i := 0)) e.edge
      rw [hd₀]; rfl)⟩
  have := hFx_lift 1 2
  let σ₁_P : (Δ[2] : SSet.{v}) ⟶ (ihom Fx).obj P := hsq₁.lift
  have hH₁ : Homotopy (f ≫ g) (𝟙 Fx) := by
    refine homotopy_from_edge_over_id q x (stdSimplex.δ (2 : Fin 3) ≫ σ₁_P) ?_ ?_ ?_
    · have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
          stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ Λ[2, 2].ι := by
        rw [horn.ι_ι]
        exact stdSimplex_δ_comp_δ_eq 1 2 1 1
          (SimplexCategory.δ_comp_δ (n := 0) (i := 1) (j := 1) (by decide))
      rw [reassoc_of% hδ, hsq₁.fac_left, horn₂₂.isPushout.inl_desc, hβ'₁]
    · have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
          stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂ ≫ Λ[2, 2].ι := by
        rw [horn.ι_ι]
        exact stdSimplex_δ_comp_δ_eq 0 2 1 0
          (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide))
      rw [reassoc_of% hδ, hsq₁.fac_left, horn₂₂.isPushout.inr_desc, hα₁, Category.id_comp]
    · rw [Category.assoc, hsq₁.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
        ← δ_naturality_apply]
      have hsimp : (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext t; fin_cases t <;> rfl
      have hd₂ : B.δ 2 (B.σ 0 e.edge) = B.σ 0 x := by
        have h1 : B.σ (0 : Fin 2) ≫ B.δ (2 : Fin 3) = B.δ (1 : Fin 2) ≫ B.σ (0 : Fin 1) := by
          change B.map (SimplexCategory.σ (0 : Fin 2)).op ≫
              B.map (SimplexCategory.δ (2 : Fin 3)).op =
            B.map (SimplexCategory.δ (1 : Fin 2)).op ≫ B.map (SimplexCategory.σ (0 : Fin 1)).op
          rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsimp]
        rw [← ConcreteCategory.comp_apply, h1, ConcreteCategory.comp_apply, e.src_eq]
      rw [hd₂]
  let α' : (Δ[1] : SSet.{v}) ⟶ (ihom Fy).obj P := α ≫ (pre g).app P
  have hα'₁ : stdSimplex.δ (1 : Fin 2) ≫ α' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fy P).symm (g ≫ (fiber q x).ι)) := by
    dsimp [α']
    rw [reassoc_of% hα₁, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
  have hα'₀ : stdSimplex.δ (0 : Fin 2) ≫ α' =
      yonedaEquiv.symm ((ihomObj₀Equiv Fy P).symm ((g ≫ f) ≫ (fiber q y).ι)) := by
    dsimp [α']
    rw [reassoc_of% hα₀, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm, Category.assoc]
  have hα'q : α' ≫ (ihom Fy).map q = yonedaEquiv.symm (e.map (constMaps Fy B)).edge := by
    dsimp [α']
    rw [Category.assoc, ← (pre g).naturality q, reassoc_of% hsqα.fac_right, yonedaEquiv_symm_comp]
    congr 1
    change ((constMaps Fx B ≫ (pre g).app B).app (op ⦋1⦌)) e.edge =
      (constMaps Fy B).app (op ⦋1⦌) e.edge
    rw [constMaps_pre]
  let h₂ : (Λ[2, 0] : SSet.{v}) ⟶ (ihom Fy).obj P :=
    horn₂₀.isPushout.desc α' β (by rw [hα'₁, hβ₁])
  let σ₁_B : (Δ[2] : SSet.{v}) ⟶ (ihom Fy).obj B :=
    yonedaEquiv.symm ((constMaps Fy B).app (op ⦋2⦌) (B.σ 1 e.edge))
  have hsq₂ : CommSq h₂ Λ[2, 0].ι ((ihom Fy).map q) σ₁_B := ⟨horn₂₀.isPushout.hom_ext
    (by
      rw [horn₂₀.isPushout.inl_desc_assoc, hα'q, horn.ι_ι_assoc (n := 1) 0 2 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply]
      have hd₂ : B.δ 2 (B.σ 1 e.edge) = e.edge :=
        ConcreteCategory.congr_hom (B.δ_comp_σ_succ (n := 1) (i := 1)) e.edge
      rw [hd₂]; rfl)
    (by
      rw [horn₂₀.isPushout.inr_desc_assoc, hsqβ.fac_right, horn.ι_ι_assoc (n := 1) 0 1 (by decide),
        stdSimplex.δ_comp_yonedaEquiv_symm, ← δ_naturality_apply]
      have hd₁ : B.δ 1 (B.σ 1 e.edge) = e.edge :=
        ConcreteCategory.congr_hom (B.δ_comp_σ_self (n := 1) (i := 1)) e.edge
      rw [hd₁]; rfl)⟩
  have := hFy_lift 1 0
  let σ₂_P : (Δ[2] : SSet.{v}) ⟶ (ihom Fy).obj P := hsq₂.lift
  have hH₂ : Homotopy (g ≫ f) (𝟙 Fy) := by
    refine homotopy_from_edge_over_id q y (stdSimplex.δ (0 : Fin 3) ≫ σ₂_P) ?_ ?_ ?_
    · have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]
        exact stdSimplex_δ_comp_δ_eq 1 0 0 2
          (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)).symm
      rw [reassoc_of% hδ, hsq₂.fac_left, horn₂₀.isPushout.inl_desc, hα'₀]
    · have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂ ≫ Λ[2, 0].ι := by
        rw [horn.ι_ι]
        exact stdSimplex_δ_comp_δ_eq 0 0 0 1
          (SimplexCategory.δ_comp_δ (n := 0) (i := 0) (j := 0) (by decide)).symm
      rw [reassoc_of% hδ, hsq₂.fac_left, horn₂₀.isPushout.inr_desc, hβ₀, Category.id_comp]
    · rw [Category.assoc, hsq₂.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
        ← δ_naturality_apply]
      have hsimp : (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext t; fin_cases t <;> rfl
      have hd₀ : B.δ 0 (B.σ 1 e.edge) = B.σ 0 y := by
        have h1 : B.σ (1 : Fin 2) ≫ B.δ (0 : Fin 3) = B.δ (0 : Fin 2) ≫ B.σ (0 : Fin 1) := by
          change B.map (SimplexCategory.σ (1 : Fin 2)).op ≫
              B.map (SimplexCategory.δ (0 : Fin 3)).op =
            B.map (SimplexCategory.δ (0 : Fin 2)).op ≫ B.map (SimplexCategory.σ (0 : Fin 1)).op
          rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsimp]
        rw [← ConcreteCategory.comp_apply, h1, ConcreteCategory.comp_apply, e.tgt_eq]
      rw [hd₀]
  exact ⟨f, g, ⟨hH₁⟩, ⟨hH₂⟩⟩

private noncomputable def preHomotopy {X Y : SSet.{v}} {f g : X ⟶ Y} (H : Homotopy f g)
    (Z : SSet.{v}) : Homotopy ((pre f).app Z) ((pre g).app Z) := by
  let hMap : (ihom Y).obj Z ⊗ Δ[1] ⟶ (ihom X).obj Z :=
    curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H.h) (snd _ _ ≫ fst _ _) ≫
      (ihom.ev Y).app Z)
  have eval_i (i : Δ[1] _⦋0⦌) :
      lift (𝟙 _) (const i) ≫ hMap =
        curry (lift (fst _ _ ≫ lift (𝟙 X) (const i) ≫ H.h) (snd _ _) ≫ (ihom.ev Y).app Z) := by
    have hi : X ◁ lift (𝟙 ((ihom Y).obj Z)) (const i) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
        fst _ _ ≫ lift (𝟙 X) (const i) := by ext : 1 <;> simp
    rw [← curry_natural_left]
    simp [comp_lift_assoc, reassoc_of% hi]
  refine Homotopy.mk' hMap ?_ ?_
  · rw [ι₀, eval_i, ← ι₀, H.h₀]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_eq]
    dsimp only [Functor.id_obj]
    rw [id_tensor_pre_app_comp_ev]
    congr 1
  · rw [ι₁, eval_i, ← ι₁, H.h₁]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_eq]
    dsimp only [Functor.id_obj]
    rw [id_tensor_pre_app_comp_ev]
    congr 1

/-- Weak contractibility is preserved under simplicial homotopy equivalence. -/
theorem isWeaklyContractible_of_homotopyEquiv {X Y : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ X)
    (_H₁ : Homotopy (𝟙 X) (f ≫ g)) (H₂ : Homotopy (𝟙 Y) (g ≫ f))
    [IsWeaklyContractible X] : IsWeaklyContractible Y := by
  refine ⟨fun Z _ ↦ ?_⟩
  obtain ⟨r, ⟨hr₁⟩, ⟨hr₂⟩⟩ := IsWeaklyContractible.exists_homotopyInverse (K := X) Z
  let r' : (ihom Y).obj Z ⟶ Z := (pre f).app Z ≫ r
  have h1 : Nonempty (Homotopy (constMaps Y Z ≫ r') (𝟙 Z)) := by
    dsimp [r']
    rw [constMaps_pre_assoc]
    exact ⟨hr₁⟩
  have hgf : Homotopy (𝟙 ((ihom Y).obj Z)) ((pre f).app Z ≫ (pre g).app Z) := by
    have h := preHomotopy H₂ Z
    simpa [pre_id, pre_map] using h
  have h2_step1 : Homotopy (r' ≫ constMaps Y Z)
      ((pre f).app Z ≫ (r ≫ constMaps X Z) ≫ (pre g).app Z) := by
    have h := RelativeMorphism.Homotopy.precomp hgf
      (RelativeMorphism.botEquiv.symm (r' ≫ constMaps Y Z)) rfl
    refine Homotopy.mk' h.h (by simp) ?_
    simp [r', Category.assoc, constMaps_pre_assoc]
  have h2_step2 : Homotopy ((pre f).app Z ≫ (r ≫ constMaps X Z) ≫ (pre g).app Z)
      ((pre f).app Z ≫ (pre g).app Z) := by
    have ha := RelativeMorphism.Homotopy.postcomp hr₂
      (RelativeMorphism.botEquiv.symm ((pre g).app Z)) rfl
    have hb := RelativeMorphism.Homotopy.precomp ha
      (RelativeMorphism.botEquiv.symm ((pre f).app Z)) rfl
    exact Homotopy.mk' hb.h (by simp [Category.assoc]) (by simp)
  have h2 : Nonempty (Homotopy (r' ≫ constMaps Y Z) (𝟙 ((ihom Y).obj Z))) := by
    obtain ⟨h3⟩ := hgf.nonempty_symm
    obtain ⟨h12⟩ := h2_step1.nonempty_trans h2_step2
    exact h12.nonempty_trans h3
  exact ⟨r', h1, h2⟩

private noncomputable def homotopyUlift {X Y : SSet.{v}} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (uliftFunctor.{u, v}.map f) (uliftFunctor.{u, v}.map g) := by
  let pMap : uliftFunctor.{u, v}.obj X ⊗ (Δ[1] : SSet.{max u v}) ⟶
      uliftFunctor.{u, v}.obj (X ⊗ Δ[1]) :=
    { app := fun n ↦ ↾fun x ↦ ULift.up (x.1.down,
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2))
      naturality := fun _ _ _ ↦ rfl }
  have hp₀ : ι₀ ≫ pMap = uliftFunctor.{u, v}.map ι₀ := by
    ext n ⟨x⟩
    rfl
  have hp₁ : ι₁ ≫ pMap = uliftFunctor.{u, v}.map ι₁ := by
    ext n ⟨x⟩
    rfl
  refine Homotopy.mk' (pMap ≫ uliftFunctor.{u, v}.map H.h) ?_ ?_
  · rw [reassoc_of% hp₀, ← Functor.map_comp, H.h₀]
  · rw [reassoc_of% hp₁, ← Functor.map_comp, H.h₁]

/-- Existence of a `u`-small Kan space model transfers along a simplicial homotopy equivalence to
a Kan complex. -/
theorem hasSmallSpaceModel_of_homotopyEquiv {X Y : SSet.{v}} [KanComplex Y]
    (f : X ⟶ Y) (g : Y ⟶ X)
    (H₁ : Homotopy (𝟙 X) (f ≫ g)) (H₂ : Homotopy (𝟙 Y) (g ≫ f))
    (hX : TauCeti.HasSmallSpaceModel.{u, v} X) : TauCeti.HasSmallSpaceModel.{u, v} Y := by
  obtain ⟨M⟩ := (TauCeti.hasSmallSpaceModel_iff_nonempty _).1 hX
  let f' := uliftFunctor.{u, v}.map f
  let g' := uliftFunctor.{u, v}.map g
  have hH₁' : Homotopy (𝟙 (uliftFunctor.{u, v}.obj X)) (f' ≫ g') := by
    simpa [f', g', Functor.map_id, Functor.map_comp] using homotopyUlift.{u, v} H₁
  have hH₂' : Homotopy (𝟙 (uliftFunctor.{u, v}.obj Y)) (g' ≫ f') := by
    simpa [f', g', Functor.map_id, Functor.map_comp] using homotopyUlift.{u, v} H₂
  have hA : Homotopy (M.hom ≫ M.inv) ((M.hom ≫ f') ≫ (g' ≫ M.inv)) := by
    have ha := RelativeMorphism.Homotopy.postcomp hH₁' (RelativeMorphism.botEquiv.symm M.inv) rfl
    have hb := RelativeMorphism.Homotopy.precomp ha (RelativeMorphism.botEquiv.symm M.hom) rfl
    exact Homotopy.mk' hb.h (by simp) (by simp [Category.assoc])
  have hhomInv : Nonempty (Homotopy ((M.hom ≫ f') ≫ (g' ≫ M.inv)) (𝟙 _)) := by
    obtain ⟨hAs⟩ := hA.nonempty_symm
    exact hAs.nonempty_trans M.homotopyHomInvId
  have hB : Homotopy ((g' ≫ M.inv) ≫ (M.hom ≫ f')) (g' ≫ f') := by
    have ha := RelativeMorphism.Homotopy.postcomp M.homotopyInvHomId
      (RelativeMorphism.botEquiv.symm f') rfl
    have hb := RelativeMorphism.Homotopy.precomp ha (RelativeMorphism.botEquiv.symm g') rfl
    exact Homotopy.mk' hb.h (by simp [Category.assoc]) (by simp)
  have hinvHom : Nonempty (Homotopy ((g' ≫ M.inv) ≫ (M.hom ≫ f')) (𝟙 _)) := by
    obtain ⟨hH₂s⟩ := hH₂'.nonempty_symm
    exact hB.nonempty_trans hH₂s
  exact (TauCeti.hasSmallSpaceModel_iff_nonempty _).2 ⟨{
    model := M.model
    kanComplex := M.kanComplex
    hom := M.hom ≫ f'
    inv := g' ≫ M.inv
    homotopyHomInvId := hhomInv.some
    homotopyInvHomId := hinvHom.some }⟩

/-- Weak contractibility of `C.leftMappingSpace x y` is invariant under equivalence in `x`. -/
theorem isWeaklyContractible_leftMappingSpace_iff_of_areEquivalentVertices {C : SSet.{v}}
    [Quasicategory C] {x₁ x₂ y : C _⦋0⦌} (h : AreEquivalentVertices C x₁ x₂) :
    IsWeaklyContractible (C.leftMappingSpace x₁ y) ↔
      IsWeaklyContractible (C.leftMappingSpace x₂ y) := by
  rw [← isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace,
    ← isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace]
  obtain ⟨e, he⟩ := (areEquivalentVertices_iff C x₁ x₂).1 h
  obtain ⟨f, g, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    exists_homotopyEquiv_fiber_of_areEquivalentVertices_rightFibration
      (slice.π (const y : Δ[0] ⟶ C)) e he
  constructor
  · intro _
    have : IsWeaklyContractible (fiber (slice.π (const y : Δ[0] ⟶ C)) x₁ : SSet.{v}) :=
      IsWeaklyContractible.of_iso (rightMappingSpace.fiberSliceIso x₁ y)
    have : IsWeaklyContractible (fiber (slice.π (const y : Δ[0] ⟶ C)) x₂ : SSet.{v}) :=
      isWeaklyContractible_of_homotopyEquiv f g H₁ H₂
    exact IsWeaklyContractible.of_iso (rightMappingSpace.fiberSliceIso x₂ y).symm
  · intro _
    have : IsWeaklyContractible (fiber (slice.π (const y : Δ[0] ⟶ C)) x₂ : SSet.{v}) :=
      IsWeaklyContractible.of_iso (rightMappingSpace.fiberSliceIso x₂ y)
    have : IsWeaklyContractible (fiber (slice.π (const y : Δ[0] ⟶ C)) x₁ : SSet.{v}) :=
      isWeaklyContractible_of_homotopyEquiv g f H₂ H₁
    exact IsWeaklyContractible.of_iso (rightMappingSpace.fiberSliceIso x₁ y).symm

private noncomputable def fiberPullbackFstIso {X Y B : SSet.{v}} (p : X ⟶ B) (q : Y ⟶ B)
    (x : X _⦋0⦌) :
    (fiber (Limits.pullback.fst p q) x : SSet.{v}) ≅ (fiber q (p.app (op ⦋0⦌) x) : SSet.{v}) where
  hom := Subcomplex.lift ((fiber (Limits.pullback.fst p q) x).ι ≫ Limits.pullback.snd p q) (by
    rw [range_le_fiber_iff, Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
      fiber_ι_comp, const_comp])
  inv := Subcomplex.lift
    (Limits.pullback.lift (const x) (fiber q (p.app (op ⦋0⦌) x)).ι
      (by rw [const_comp, fiber_ι_comp]))
    (by rw [range_le_fiber_iff, Limits.pullback.lift_fst])
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, comp_const, fiber_ι_comp]
    · rw [Category.assoc, Limits.pullback.lift_snd, Subcomplex.lift_ι]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Limits.pullback.lift_snd]

private noncomputable def fiberPullbackSndIso {X Y B : SSet.{v}} (p : X ⟶ B) (q : Y ⟶ B)
    (y : Y _⦋0⦌) :
    (fiber (Limits.pullback.snd p q) y : SSet.{v}) ≅ (fiber p (q.app (op ⦋0⦌) y) : SSet.{v}) where
  hom := Subcomplex.lift ((fiber (Limits.pullback.snd p q) y).ι ≫ Limits.pullback.fst p q) (by
    rw [range_le_fiber_iff, Category.assoc, Limits.pullback.condition, ← Category.assoc,
      fiber_ι_comp, const_comp])
  inv := Subcomplex.lift
    (Limits.pullback.lift (fiber p (q.app (op ⦋0⦌) y)).ι (const y)
      (by rw [const_comp, fiber_ι_comp]))
    (by rw [range_le_fiber_iff, Limits.pullback.lift_snd])
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, Limits.pullback.lift_snd, comp_const, fiber_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.id_comp, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Limits.pullback.lift_fst]

/-- In any quasicategory `C`, `C.rightMappingSpace x y` and `C.leftMappingSpace x y` are
simplicially homotopy equivalent. -/
theorem exists_homotopyEquiv_rightMappingSpace_leftMappingSpace {C : SSet.{v}} [Quasicategory C]
    (x y : C _⦋0⦌) :
    ∃ (f : (C.rightMappingSpace x y : SSet.{v}) ⟶ (C.leftMappingSpace x y : SSet.{v}))
      (g : (C.leftMappingSpace x y : SSet.{v}) ⟶ (C.rightMappingSpace x y : SSet.{v})),
      Nonempty (Homotopy (𝟙 (C.rightMappingSpace x y : SSet.{v})) (f ≫ g)) ∧
      Nonempty (Homotopy (𝟙 (C.leftMappingSpace x y : SSet.{v})) (g ≫ f)) := by
  let px := coslice.π (const x : Δ[0] ⟶ C)
  let qy := slice.π (const y : Δ[0] ⟶ C)
  let W := Limits.pullback px qy
  let p₁ : W ⟶ coslice (const x : Δ[0] ⟶ C) := Limits.pullback.fst px qy
  let p₂ : W ⟶ slice (const y : Δ[0] ⟶ C) := Limits.pullback.snd px qy
  have hp₁ : RightFibration p₁ :=
    ⟨rightFibrations.of_isPullback (IsPullback.of_hasPullback px qy).flip
      (mem_rightFibrations qy)⟩
  have hp₂ : LeftFibration p₂ :=
    ⟨leftFibrations.of_isPullback (IsPullback.of_hasPullback px qy)
      (mem_leftFibrations px)⟩
  have hinit : (coslice (const x : Δ[0] ⟶ C)).IsInitialVertex (coslice.idCocone x) :=
    (coslice.isColimit_iff _).1 (coslice.isColimit_idCocone x)
  have hterm : (slice (const y : Δ[0] ⟶ C)).IsTerminalVertex (slice.idCone y) :=
    (slice.isLimit_iff _).1 (slice.isLimit_idCone y)
  obtain ⟨r₁, hFr₁, ⟨H₁⟩⟩ := exists_deformRetract_fiber_initial_of_rightFibration p₁ hinit
  obtain ⟨r₂, hFr₂, ⟨H₂⟩⟩ := exists_deformRetract_fiber_terminal_of_leftFibration p₂ hterm
  let eR : (C.rightMappingSpace x y : SSet.{v}) ≅ (fiber p₁ (coslice.idCocone x) : SSet.{v}) :=
    rightMappingSpace.fiberSliceIso x y ≪≫
      Subcomplex.eqToIso (by rw [coslice.π_app_idCocone x]) ≪≫
      (fiberPullbackFstIso px qy (coslice.idCocone x)).symm
  let eL : (C.leftMappingSpace x y : SSet.{v}) ≅ (fiber p₂ (slice.idCone y) : SSet.{v}) :=
    leftMappingSpace.fiberCosliceIso x y ≪≫
      Subcomplex.eqToIso (by rw [slice.π_app_idCone y]) ≪≫
      (fiberPullbackSndIso px qy (slice.idCone y)).symm
  let f : (C.rightMappingSpace x y : SSet.{v}) ⟶ (C.leftMappingSpace x y : SSet.{v}) :=
    eR.hom ≫ (fiber p₁ (coslice.idCocone x)).ι ≫ r₂ ≫ eL.inv
  let g : (C.leftMappingSpace x y : SSet.{v}) ⟶ (C.rightMappingSpace x y : SSet.{v}) :=
    eL.hom ≫ (fiber p₂ (slice.idCone y)).ι ≫ r₁ ≫ eR.inv
  have hfg : Nonempty (Homotopy (𝟙 (C.rightMappingSpace x y : SSet.{v})) (f ≫ g)) := by
    have ha := RelativeMorphism.Homotopy.postcomp H₂
      (RelativeMorphism.botEquiv.symm (r₁ ≫ eR.inv)) rfl
    have hb := RelativeMorphism.Homotopy.precomp ha
      (RelativeMorphism.botEquiv.symm (eR.hom ≫ (fiber p₁ (coslice.idCocone x)).ι)) rfl
    exact ⟨Homotopy.mk' hb.h (by simp [Category.assoc, reassoc_of% hFr₁])
      (by simp [f, g, Category.assoc])⟩
  have hgf : Nonempty (Homotopy (𝟙 (C.leftMappingSpace x y : SSet.{v})) (g ≫ f)) := by
    have hB : Homotopy (g ≫ f) (𝟙 (C.leftMappingSpace x y : SSet.{v})) := by
      have ha := RelativeMorphism.Homotopy.postcomp H₁
        (RelativeMorphism.botEquiv.symm (r₂ ≫ eL.inv)) rfl
      have hb := RelativeMorphism.Homotopy.precomp ha
        (RelativeMorphism.botEquiv.symm (eL.hom ≫ (fiber p₂ (slice.idCone y)).ι)) rfl
      exact Homotopy.mk' hb.h (by simp [f, g, Category.assoc])
        (by simp [Category.assoc, reassoc_of% hFr₂])
    exact hB.nonempty_symm
  exact ⟨f, g, hfg, hgf⟩

/-- In a locally `u`-small quasicategory, every left mapping space has a `u`-small Kan model. -/
theorem hasSmallSpaceModel_leftMappingSpace {C : SSet.{v}} [Quasicategory C]
    [IsLocallySmall.{u} C] (x y : C _⦋0⦌) :
    TauCeti.HasSmallSpaceModel.{u, v} (C.leftMappingSpace x y : SSet.{v}) := by
  obtain ⟨f, g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopyEquiv_rightMappingSpace_leftMappingSpace x y
  exact hasSmallSpaceModel_of_homotopyEquiv f g H₁ H₂
    (IsLocallySmall.hasSmallSpaceModel x y)

end FiberHomotopyEquiv

end SSet
