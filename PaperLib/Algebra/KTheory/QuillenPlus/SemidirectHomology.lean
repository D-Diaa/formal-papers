/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.PlusConstruction
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj

import PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.One
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero

/-!
# Low-Degree Nerve Homology and Semi-Direct Steinberg Central Closure

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, without unproved
obligations) bounded integral homology equivalences in `SSet.{0}`, low-degree nerve homology
identifications on `SingleObj G`, and central closure of semi-direct Steinberg extensions:
1. **Bounded Integral Homology and Group Nerve Criteria (`IsHomologyLe`, `homLe_one_nerve`,
   `homLe_singleObj`)**:
   defines `IsHomologyLe m` on `SSet.{0}` and identifies `H₁(nerve (SingleObj G), ℤ)` with
   `Additive (Group.Abelianization G)` and `H₂(nerve (SingleObj G), ℤ)` with
   `Group.SchurMultiplier G` naturally along group homomorphisms via `barD₂` and `barD₃`.
2. **Semi-Direct Steinberg Central Closure (`IsCentrallyClosed`, `closed_semidirect_steinberg`,
   `homLe_gl_semidirect`, `homLe_elem_semidirect`)**:
   constructs the stabilized column action of `GL(A)`, `E(A)`, and `SteinbergGroup A` on
   `Multiplicative (ℕ →₀ M)`, proves perfection and universal central closure of
   `Multiplicative (ℕ →₀ M) ⋊ SteinbergGroup A`, and deduces `IsHomologyLe 1` for
   `GL(A) ↪ (ℕ →₀ M) ⋊ GL(A)` and `IsHomologyLe 2` for `E(A) ↪ (ℕ →₀ M) ⋊ E(A)`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MorphismProperty
open Matrix Subgroup TauCeti
open scoped commutatorElement BigOperators

namespace PaperLib.Algebra.KTheory.QuillenPlus.SemidirectHomology

/-! ### 1. Bounded Integral Homology Equivalences and Low-Degree Nerve Homology -/

/-- Standard integral coefficient object `ModuleCat.of ℤ ℤ` in `ModuleCat.{0} ℤ`
(`\label{def:qp-sdh-hom}`). -/
@[reducible] def intModObj : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- Simplicial morphisms in `SSet.{0}` inducing integral homology isomorphisms in degrees `≤ m`
(`\label{def:qp-sdh-hom}`). -/
@[expose] def IsHomologyLe (m : ℕ) : MorphismProperty SSet.{0} :=
  fun _ _ f ↦ ∀ q : ℕ, q ≤ m → IsIso (SSet.homologyMap f intModObj q)

/-- Unfolding characterization of `IsHomologyLe m` (`\label{def:qp-sdh-hom}`). -/
theorem homologyLe_iff (m : ℕ) {X Y : SSet.{0}} (f : X ⟶ Y) :
    IsHomologyLe m f ↔ ∀ q : ℕ, q ≤ m → IsIso (SSet.homologyMap f intModObj q) := Iff.rfl

private theorem nerve_zero_iso {G H : Type} [Group G] [Group H] (f : G →* H) :
    IsIso (SSet.homologyMap (nerveMap (SingleObj.mapHom G H f)) intModObj 0) := by
  let vG : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  let vH : (nerve (SingleObj H)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star H)
  have hIsoG : IsIso ((nerve (SingleObj G)).homology₀ε intModObj) :=
    ⟨⟨SSet.ιHomology₀ intModObj vG, SSet.homology₀_hom_ext intModObj fun x ↦ by
        have hx : x = vG := ComposableArrows.ext₀ rfl
        rw [hx, SSet.ιHomology₀_homology₀ε_assoc, Category.comp_id],
      SSet.ιHomology₀_homology₀ε intModObj vG⟩⟩
  have hIsoH : IsIso ((nerve (SingleObj H)).homology₀ε intModObj) :=
    ⟨⟨SSet.ιHomology₀ intModObj vH, SSet.homology₀_hom_ext intModObj fun x ↦ by
        have hx : x = vH := ComposableArrows.ext₀ rfl
        rw [hx, SSet.ιHomology₀_homology₀ε_assoc, Category.comp_id],
      SSet.ιHomology₀_homology₀ε intModObj vH⟩⟩
  have hComm : SSet.homologyMap (nerveMap (SingleObj.mapHom G H f)) intModObj 0 ≫
      (nerve (SingleObj H)).homology₀ε intModObj = (nerve (SingleObj G)).homology₀ε intModObj :=
    SSet.homologyMap_homology₀ε intModObj _
  have _ : IsIso (SSet.homologyMap (nerveMap (SingleObj.mapHom G H f)) intModObj 0 ≫
      (nerve (SingleObj H)).homology₀ε intModObj) := by
    rw [hComm]
    exact hIsoG
  exact IsIso.of_isIso_comp_right _ ((nerve (SingleObj H)).homology₀ε intModObj)

private def singleEdgeEquiv (G : Type) [Group G] : (nerve (SingleObj G)) _⦋1⦌ ≃ G where
  toFun x := (x : ComposableArrows (SingleObj G) 1).map' 0 1
  invFun g := ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g
  left_inv _ := ComposableArrows.ext₁ rfl rfl (by simp)
  right_inv _ := rfl

private def singleTwoEquiv (G : Type) [Group G] : (nerve (SingleObj G)) _⦋2⦌ ≃ G × G where
  toFun x :=
    let y : ComposableArrows (SingleObj G) 2 := x
    (y.map' 1 2, y.map' 0 1)
  invFun p := ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
    (X₂ := SingleObj.star G) p.2 p.1
  left_inv _ := ComposableArrows.ext₂ rfl rfl rfl (by simp) (by simp)
  right_inv _ := rfl

private def singleThreeEquiv (G : Type) [Group G] : (nerve (SingleObj G)) _⦋3⦌ ≃ G × G × G where
  toFun x :=
    let y : ComposableArrows (SingleObj G) 3 := x
    (y.map' 2 3, y.map' 1 2, y.map' 0 1)
  invFun p := ComposableArrows.mk₃ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
    (X₂ := SingleObj.star G) (X₃ := SingleObj.star G) p.2.2 p.2.1 p.1
  left_inv _ := ComposableArrows.ext₃ rfl rfl rfl rfl (by simp) (by simp) (by simp)
  right_inv _ := rfl

private def chainOneEquiv (G : Type) [Group G] :
    ↥(((nerve (SingleObj G)).chainComplex intModObj).X 1) ≃ₗ[ℤ] (G →₀ ℤ) :=
  ((nerve (SingleObj G)).chainsLinearEquivFinsupp ℤ 1).trans (Finsupp.domLCongr (singleEdgeEquiv G))

private def chainTwoEquiv (G : Type) [Group G] :
    ↥(((nerve (SingleObj G)).chainComplex intModObj).X 2) ≃ₗ[ℤ] (G × G →₀ ℤ) :=
  ((nerve (SingleObj G)).chainsLinearEquivFinsupp ℤ 2).trans (Finsupp.domLCongr (singleTwoEquiv G))

private def chainThreeEquiv (G : Type) [Group G] :
    ↥(((nerve (SingleObj G)).chainComplex intModObj).X 3) ≃ₗ[ℤ] (G × G × G →₀ ℤ) :=
  ((nerve (SingleObj G)).chainsLinearEquivFinsupp ℤ 3).trans
    (Finsupp.domLCongr (singleThreeEquiv G))

private theorem chainOne_ι (G : Type) [Group G] (σ : (nerve (SingleObj G)) _⦋1⦌) (v : ℤ) :
    chainOneEquiv G (((nerve (SingleObj G)).ιChainComplex (R := intModObj) σ).hom v) =
      Finsupp.single (singleEdgeEquiv G σ) v := by
  dsimp only [chainOneEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single]

private theorem chainTwo_ι (G : Type) [Group G] (σ : (nerve (SingleObj G)) _⦋2⦌) (v : ℤ) :
    chainTwoEquiv G (((nerve (SingleObj G)).ιChainComplex (R := intModObj) σ).hom v) =
      Finsupp.single (singleTwoEquiv G σ) v := by
  dsimp only [chainTwoEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single]

private theorem chainThree_ι (G : Type) [Group G] (σ : (nerve (SingleObj G)) _⦋3⦌) (v : ℤ) :
    chainThreeEquiv G (((nerve (SingleObj G)).ιChainComplex (R := intModObj) σ).hom v) =
      Finsupp.single (singleThreeEquiv G σ) v := by
  dsimp only [chainThreeEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single]

private theorem nerve_diff_one (G : Type) [Group G] :
    (((nerve (SingleObj G)).chainComplex intModObj).d 1 0).hom = 0 :=
  (nerve (SingleObj G)).chainComplex_linearMap_ext fun σ v ↦ by
    change (((nerve (SingleObj G)).ιChainComplex σ) ≫
      ((nerve (SingleObj G)).chainComplex intModObj).d 1 0).hom v = 0
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two,
      show (nerve (SingleObj G)).δ 0 σ = (nerve (SingleObj G)).δ 1 σ from
        ComposableArrows.ext₀ rfl]
    simp

private theorem nerve_diff_two (G : Type) [Group G]
    (c : ↥(((nerve (SingleObj G)).chainComplex intModObj).X 2)) :
    chainOneEquiv G ((((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom c) =
      Group.barD₂ G (chainTwoEquiv G c) := by
  refine LinearMap.congr_fun ((nerve (SingleObj G)).chainComplex_linearMap_ext
    (L := (chainOneEquiv G).toLinearMap.comp
      (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom)
    (L' := (Group.barD₂ G).comp (chainTwoEquiv G).toLinearMap) fun σ v ↦ ?_) c
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := (singleTwoEquiv G).symm.surjective σ
  let s : (nerve (SingleObj G)) _⦋2⦌ := (singleTwoEquiv G).symm (g₁, g₂)
  have hδ₀ : (nerve (SingleObj G)).δ 0 s = (singleEdgeEquiv G).symm g₁ :=
    CategoryTheory.nerve.δ₀_mk₂_eq _ _
  have hδ₁ : (nerve (SingleObj G)).δ 1 s = (singleEdgeEquiv G).symm (g₁ * g₂) := by
    change (nerve (SingleObj G)).δ 1 (ComposableArrows.mk₂ g₂ g₁) = ComposableArrows.mk₁ (g₁ * g₂)
    rw [CategoryTheory.nerve.δ₁_mk₂_eq, SingleObj.comp_as_mul _ g₂ g₁]
  have hδ₂ : (nerve (SingleObj G)).δ 2 s = (singleEdgeEquiv G).symm g₂ :=
    CategoryTheory.nerve.δ₂_mk₂_eq _ _
  change chainOneEquiv G
      ((((nerve (SingleObj G)).ιChainComplex (R := intModObj) s) ≫
        ((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom v) =
    Group.barD₂ G (chainTwoEquiv G
      (((nerve (SingleObj G)).ιChainComplex (R := intModObj) s).hom v))
  rw [SSet.ιChainComplex_d (n := 1), Fin.sum_univ_three, hδ₀, hδ₁, hδ₂,
    show (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) = 1 from rfl,
    show (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) = -1 from rfl,
    show (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 from rfl, one_zsmul, neg_one_zsmul, one_zsmul,
    ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_neg,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_add, map_neg,
    chainOne_ι, chainOne_ι, chainOne_ι, chainTwo_ι]
  dsimp only [s]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Group.barD₂_single]
  abel

private theorem mk_face_one (G : Type) [Group G] (g₁ g₂ g₃ : G) : ((nerve (SingleObj G)).δ 1
      ((singleThreeEquiv G).symm (g₁, g₂, g₃)) : ComposableArrows (SingleObj G) 2) =
    ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
      (X₂ := SingleObj.star G) (g₂ * g₃) g₁ := ComposableArrows.ext₂ rfl rfl rfl
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      exact SingleObj.comp_as_mul _ g₃ g₂)
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)

private theorem mk_face_two (G : Type) [Group G] (g₁ g₂ g₃ : G) : ((nerve (SingleObj G)).δ 2
      ((singleThreeEquiv G).symm (g₁, g₂, g₃)) : ComposableArrows (SingleObj G) 2) =
    ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
      (X₂ := SingleObj.star G) g₃ (g₁ * g₂) := ComposableArrows.ext₂ rfl rfl rfl
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      exact SingleObj.comp_as_mul _ g₂ g₁)

private theorem mk_face_three (G : Type) [Group G] (g₁ g₂ g₃ : G) : ((nerve (SingleObj G)).δ 3
      ((singleThreeEquiv G).symm (g₁, g₂, g₃)) : ComposableArrows (SingleObj G) 2) =
    ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
      (X₂ := SingleObj.star G) g₃ g₂ := ComposableArrows.ext₂ rfl rfl rfl
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)
    (by
      simp only [SimplicialObject.δ, CategoryTheory.nerve, singleThreeEquiv, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)

private theorem nerve_diff_three (G : Type) [Group G]
    (c : ↥(((nerve (SingleObj G)).chainComplex intModObj).X 3)) :
    chainTwoEquiv G ((((nerve (SingleObj G)).chainComplex intModObj).d 3 2).hom c) =
      - Group.barD₃ G (chainThreeEquiv G c) := by
  refine LinearMap.congr_fun ((nerve (SingleObj G)).chainComplex_linearMap_ext
    (L := (chainTwoEquiv G).toLinearMap.comp
      (((nerve (SingleObj G)).chainComplex intModObj).d 3 2).hom)
    (L' := (- Group.barD₃ G).comp (chainThreeEquiv G).toLinearMap) fun σ v ↦ ?_) c
  obtain ⟨⟨g₁, g₂, g₃⟩, rfl⟩ := (singleThreeEquiv G).symm.surjective σ
  let t : (nerve (SingleObj G)) _⦋3⦌ := (singleThreeEquiv G).symm (g₁, g₂, g₃)
  have hδ₀ : (nerve (SingleObj G)).δ 0 t = (singleTwoEquiv G).symm (g₁, g₂) := rfl
  have hδ₁ : (nerve (SingleObj G)).δ 1 t = (singleTwoEquiv G).symm (g₁, g₂ * g₃) :=
    mk_face_one G g₁ g₂ g₃
  have hδ₂ : (nerve (SingleObj G)).δ 2 t = (singleTwoEquiv G).symm (g₁ * g₂, g₃) :=
    mk_face_two G g₁ g₂ g₃
  have hδ₃ : (nerve (SingleObj G)).δ 3 t = (singleTwoEquiv G).symm (g₂, g₃) :=
    mk_face_three G g₁ g₂ g₃
  change chainTwoEquiv G
      ((((nerve (SingleObj G)).ιChainComplex (R := intModObj) t) ≫
        ((nerve (SingleObj G)).chainComplex intModObj).d 3 2).hom v) =
    - Group.barD₃ G (chainThreeEquiv G
      (((nerve (SingleObj G)).ιChainComplex (R := intModObj) t).hom v))
  rw [SSet.ιChainComplex_d (n := 2), Fin.sum_univ_four, hδ₀, hδ₁, hδ₂, hδ₃]
  simp only [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, map_add]
  rw [show (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) = 1 from rfl,
    show (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) = -1 from rfl,
    show (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) = 1 from rfl,
    show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 from rfl]
  simp_rw [one_zsmul, neg_one_zsmul, LinearMap.neg_apply, map_neg]
  rw [chainTwo_ι, chainTwo_ι, chainTwo_ι, chainTwo_ι, chainThree_ι]
  dsimp only [t]
  simp_rw [Equiv.apply_symm_apply, Group.barD₃_single]
  abel

private theorem chainOne_map {G H : Type} [Group G] [Group H] (f : G →* H)
    (c : ↥(((nerve (SingleObj G)).chainComplex intModObj).X 1)) : chainOneEquiv H
        ((SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj).f 1 c) =
      Finsupp.lmapDomain ℤ ℤ f (chainOneEquiv G c) := by
  dsimp only [chainOneEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_chainComplexMap_f]
  refine Finsupp.induction ((nerve (SingleObj G)).chainsLinearEquivFinsupp ℤ 1 c)
    (by simp) fun σ n _ _ _ ih ↦ ?_
  rw [Finsupp.mapDomain_add, map_add, map_add, map_add, ih]
  congr 1
  have hApp : singleEdgeEquiv H ((nerveMap (SingleObj.mapHom G H f)).app (op ⦋1⦌) σ) =
      f (singleEdgeEquiv G σ) := rfl
  rw [Finsupp.mapDomain_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hApp]

private theorem chainTwo_map {G H : Type} [Group G] [Group H] (f : G →* H)
    (c : ↥(((nerve (SingleObj G)).chainComplex intModObj).X 2)) : chainTwoEquiv H
        ((SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj).f 2 c) =
      Group.barC₂Map f (chainTwoEquiv G c) := by
  dsimp only [chainTwoEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_chainComplexMap_f, Group.barC₂Map_def]
  refine Finsupp.induction ((nerve (SingleObj G)).chainsLinearEquivFinsupp ℤ 2 c)
    (by simp) fun σ n _ _ _ ih ↦ ?_
  rw [Finsupp.mapDomain_add, map_add, map_add, map_add, ih]
  congr 1
  have hApp : singleTwoEquiv H ((nerveMap (SingleObj.mapHom G H f)).app (op ⦋2⦌) σ) =
      Prod.map f f (singleTwoEquiv G σ) := rfl
  rw [Finsupp.mapDomain_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hApp]

private theorem down_next_one : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' (show 0 + 1 = 1 from rfl)

private theorem down_prev_one : (ComplexShape.down ℕ).prev 1 = 2 :=
  (ComplexShape.down ℕ).prev_eq' (show 1 + 1 = 2 from rfl)

private theorem down_next_two : (ComplexShape.down ℕ).next 2 = 1 :=
  (ComplexShape.down ℕ).next_eq' (show 1 + 1 = 2 from rfl)

private theorem down_prev_two : (ComplexShape.down ℕ).prev 2 = 3 :=
  (ComplexShape.down ℕ).prev_eq' (show 2 + 1 = 3 from rfl)

private def barChainAb (G : Type) [Group G] : (G →₀ ℤ) →ₗ[ℤ] Additive (Group.Abelianization G) :=
  Finsupp.lsum ℤ fun g ↦ LinearMap.toSpanSingleton ℤ (Additive (Group.Abelianization G))
    (Additive.ofMul (Group.Abelianization.of g))

private theorem barChainAb_single (G : Type) [Group G] (g : G) (n : ℤ) :
    barChainAb G (Finsupp.single g n) = n • Additive.ofMul (Group.Abelianization.of g) := by
  simp [barChainAb]

private theorem barTwo_mem_ker (G : Type) [Group G] (x : G × G →₀ ℤ) :
    barChainAb G (Group.barD₂ G x) = 0 := by
  refine Finsupp.induction x (by simp) fun ⟨g₁, g₂⟩ n _ _ _ ih ↦ ?_
  rw [map_add, map_add, ih, add_zero, Group.barD₂_single, map_add, map_sub,
    barChainAb_single, barChainAb_single, barChainAb_single, map_mul, ofMul_mul, smul_add]
  abel

private theorem homOne_wellDef (G : Type) [Group G]
    {z₁ z₂ : ↥(LinearMap.ker (((nerve (SingleObj G)).chainComplex intModObj).d 1 0).hom)}
    (h : ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
        down_next_one z₁ =
      ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
        down_next_one z₂) :
    barChainAb G (chainOneEquiv G z₁.1) = barChainAb G (chainOneEquiv G z₂.1) := by
  have hSub : ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
      down_next_one (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨⟨_, y, rfl⟩, hy⟩ :=
    (((nerve (SingleObj G)).chainComplex intModObj).exact_inclusion_moduleCatKerHomologyClass
      down_next_one down_prev_one (z₁ - z₂)).1 hSub
  have hv : (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom y = z₁.1 - z₂.1 :=
    congrArg Subtype.val hy
  have hDiff : barChainAb G (chainOneEquiv G z₁.1) - barChainAb G (chainOneEquiv G z₂.1) = 0 := by
    rw [← map_sub, ← map_sub, ← hv, nerve_diff_two, barTwo_mem_ker]
  exact sub_eq_zero.1 hDiff

private def homOneMap (G : Type) [Group G] :
    ↥((nerve (SingleObj G)).homology intModObj 1) →+ Additive (Group.Abelianization G) := by
  let C := (nerve (SingleObj G)).chainComplex intModObj
  let cls := C.moduleCatKerHomologyClass down_next_one
  have hClsSurj := C.moduleCatKerHomologyClass_surjective down_next_one
  let s := Function.surjInv hClsSurj
  have hs (x : ↥((nerve (SingleObj G)).homology intModObj 1)) : cls (s x) = x :=
    Function.surjInv_eq hClsSurj x
  exact
    { toFun x := barChainAb G (chainOneEquiv G (s x).1)
      map_zero' := by
        have h0 := homOne_wellDef G ((hs 0).trans (map_zero cls).symm)
        rw [h0]
        simp
      map_add' x₁ x₂ := by
        have hAdd : cls (s x₁ + s x₂) = x₁ + x₂ := by rw [map_add, hs, hs]
        have hEq := homOne_wellDef G ((hs (x₁ + x₂)).trans hAdd.symm)
        rw [hEq]
        simp }

private theorem homOne_eval (G : Type) [Group G]
    (z : ↥(LinearMap.ker (((nerve (SingleObj G)).chainComplex intModObj).d 1 0).hom)) :
    homOneMap G
        (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
          down_next_one z) = barChainAb G (chainOneEquiv G z.1) :=
  homOne_wellDef G
    (Function.surjInv_eq
      (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass_surjective
        down_next_one) _)

private theorem homOne_bij (G : Type) [Group G] : Function.Bijective (homOneMap G) := by
  let C := (nerve (SingleObj G)).chainComplex intModObj
  let cls := C.moduleCatKerHomologyClass down_next_one
  have hClsSurj := C.moduleCatKerHomologyClass_surjective down_next_one
  have hClsEx := C.exact_inclusion_moduleCatKerHomologyClass down_next_one down_prev_one
  let mkZ (w : G →₀ ℤ) : ↥(LinearMap.ker (C.d 1 0).hom) :=
    ⟨(chainOneEquiv G).symm w, LinearMap.mem_ker.2 (by
      rw [nerve_diff_one]
      rfl)⟩
  have hMkZAdd (w₁ w₂ : G →₀ ℤ) : mkZ (w₁ + w₂) = mkZ w₁ + mkZ w₂ :=
    Subtype.ext (map_add (chainOneEquiv G).symm w₁ w₂)
  have hMkZSub (w₁ w₂ : G →₀ ℤ) : mkZ (w₁ - w₂) = mkZ w₁ - mkZ w₂ :=
    Subtype.ext (map_sub (chainOneEquiv G).symm w₁ w₂)
  have hMkZSmul (n : ℤ) (w : G →₀ ℤ) : mkZ (n • w) = n • mkZ w :=
    Subtype.ext (map_zsmul (chainOneEquiv G).symm n w)
  have hBarZero (b : G × G →₀ ℤ) : cls (mkZ (Group.barD₂ G b)) = 0 :=
    (hClsEx _).2 ⟨⟨(C.d 2 1).hom ((chainTwoEquiv G).symm b), _, rfl⟩, Subtype.ext (by
      apply (chainOneEquiv G).injective
      change chainOneEquiv G ((C.d 2 1).hom ((chainTwoEquiv G).symm b)) =
        chainOneEquiv G (mkZ (Group.barD₂ G b)).1
      have hSymm2 : chainTwoEquiv G ((chainTwoEquiv G).symm b) = b :=
        (chainTwoEquiv G).apply_symm_apply b
      have hSymm1 : chainOneEquiv G (mkZ (Group.barD₂ G b)).1 = Group.barD₂ G b :=
        (chainOneEquiv G).apply_symm_apply _
      rw [nerve_diff_two, hSymm2, hSymm1])⟩
  let fromG : G →* Multiplicative ↥((nerve (SingleObj G)).homology intModObj 1) :=
    { toFun g := Multiplicative.ofAdd (cls (mkZ (Finsupp.single g 1)))
      map_one' := by
        change Multiplicative.ofAdd (cls (mkZ (Finsupp.single 1 1))) = 1
        have h1 : Finsupp.single (1 : G) (1 : ℤ) = Group.barD₂ G (Finsupp.single (1, 1) 1) := by
          simp
        rw [h1, hBarZero, ofAdd_zero]
      map_mul' g₁ g₂ := by
        change Multiplicative.ofAdd (cls (mkZ (Finsupp.single (g₁ * g₂) 1))) =
          Multiplicative.ofAdd (cls (mkZ (Finsupp.single g₁ 1)) + cls (mkZ (Finsupp.single g₂ 1)))
        congr 1
        rw [← map_add, ← hMkZAdd, ← sub_eq_zero, ← map_sub, ← hMkZSub]
        have hMul : Finsupp.single (g₁ * g₂) (1 : ℤ) -
            (Finsupp.single g₁ 1 + Finsupp.single g₂ 1) =
            Group.barD₂ G (- Finsupp.single (g₁, g₂) 1) := by
          rw [map_neg, Group.barD₂_single]
          abel
        rw [hMul]
        exact hBarZero _ }
  let bwd : Additive (Group.Abelianization G) →+ ↥((nerve (SingleObj G)).homology intModObj 1) :=
    AddMonoidHom.toMultiplicative.symm (Group.Abelianization.lift fromG)
  have hBwdW (w : G →₀ ℤ) : bwd (barChainAb G w) = cls (mkZ w) := by
    refine Finsupp.induction w
      (by
        have h0 : mkZ 0 = 0 := Subtype.ext (map_zero (chainOneEquiv G).symm)
        rw [h0, map_zero, map_zero, map_zero])
      fun g n _ _ _ ih ↦ ?_
    rw [map_add, map_add, hMkZAdd, map_add, ih]
    congr 1
    have hSmul : Finsupp.single g n = n • Finsupp.single g (1 : ℤ) := by
      simp
    rw [hSmul, map_zsmul, map_zsmul, hMkZSmul, map_zsmul]
    congr 1
    rw [barChainAb_single, one_smul]
    rfl
  refine ⟨(injective_iff_map_eq_zero (homOneMap G)).2 fun x hx ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hClsSurj x
    rw [homOne_eval] at hx
    have hzEq : z = mkZ (chainOneEquiv G z.1) :=
      Subtype.ext ((chainOneEquiv G).symm_apply_apply z.1).symm
    have hEqCls : cls z = bwd (barChainAb G (chainOneEquiv G z.1)) := by
      rw [hBwdW, ← hzEq]
    rw [hEqCls, hx, map_zero]
  · obtain ⟨q, rfl⟩ := Additive.ofMul.surjective a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨cls (mkZ (Finsupp.single g 1)), ?_⟩
    rw [homOne_eval]
    have hSymm : chainOneEquiv G (mkZ (Finsupp.single g 1)).1 = Finsupp.single g 1 :=
      (chainOneEquiv G).apply_symm_apply _
    rw [hSymm, barChainAb_single, one_smul]
    rfl

private theorem homOne_nat {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : ↥((nerve (SingleObj G)).homology intModObj 1)) : homOneMap H
        ((SSet.homologyMap (nerveMap (SingleObj.mapHom G H f)) intModObj 1).hom x) =
      MonoidHom.toAdditive (Group.Abelianization.map f) (homOneMap G x) := by
  obtain ⟨z, rfl⟩ :=
    (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass_surjective
      down_next_one) x
  have hMap := HomologicalComplex.homologyMap_moduleCatKerHomologyClass down_next_one
    (SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj) z
  change homOneMap H (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj) 1
      (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass down_next_one z)) =
    _
  rw [hMap, homOne_eval, homOne_eval, chainOne_map]
  refine Finsupp.induction (chainOneEquiv G z.1) (by simp) fun g n _ _ _ ih ↦ ?_
  rw [map_add, map_add, map_add, map_add, ih]
  congr 1
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, barChainAb_single, barChainAb_single,
    map_zsmul]
  rfl

private theorem chainTwo_ker_mem (G : Type) [Group G]
    (z : ↥(LinearMap.ker (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom)) :
    chainTwoEquiv G z.1 ∈ LinearMap.ker (Group.barD₂ G) := by
  have hz0 : (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom z.1 = 0 := z.2
  rw [LinearMap.mem_ker, ← nerve_diff_two, hz0, map_zero]

private theorem homTwo_wellDef (G : Type) [Group G]
    {z₁ z₂ : ↥(LinearMap.ker (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom)}
    (h : ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
        down_next_two z₁ =
      ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
        down_next_two z₂) :
    Group.SchurMultiplier.mk ⟨chainTwoEquiv G z₁.1, chainTwo_ker_mem G z₁⟩ =
      Group.SchurMultiplier.mk ⟨chainTwoEquiv G z₂.1, chainTwo_ker_mem G z₂⟩ := by
  have hSub : ((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
      down_next_two (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨⟨_, y, rfl⟩, hy⟩ :=
    (((nerve (SingleObj G)).chainComplex intModObj).exact_inclusion_moduleCatKerHomologyClass
      down_next_two down_prev_two (z₁ - z₂)).1 hSub
  have hv : (((nerve (SingleObj G)).chainComplex intModObj).d 3 2).hom y = z₁.1 - z₂.1 :=
    congrArg Subtype.val hy
  rw [← sub_eq_zero, ← map_sub, Group.SchurMultiplier.mk_eq_zero_iff]
  refine ⟨- chainThreeEquiv G y, ?_⟩
  change Group.barD₃ G (- chainThreeEquiv G y) = chainTwoEquiv G z₁.1 - chainTwoEquiv G z₂.1
  rw [map_neg, ← nerve_diff_three, hv, map_sub]

private def homTwoMap (G : Type) [Group G] :
    ↥((nerve (SingleObj G)).homology intModObj 2) →+ Group.SchurMultiplier G := by
  let C := (nerve (SingleObj G)).chainComplex intModObj
  let cls := C.moduleCatKerHomologyClass down_next_two
  have hClsSurj := C.moduleCatKerHomologyClass_surjective down_next_two
  let s := Function.surjInv hClsSurj
  have hs (x : ↥((nerve (SingleObj G)).homology intModObj 2)) : cls (s x) = x :=
    Function.surjInv_eq hClsSurj x
  exact
    { toFun x := Group.SchurMultiplier.mk ⟨chainTwoEquiv G (s x).1, chainTwo_ker_mem G (s x)⟩
      map_zero' := by
        have h0 := homTwo_wellDef G ((hs 0).trans (map_zero cls).symm)
        rw [h0]
        have hSub0 : (⟨chainTwoEquiv G (0 : ↥(LinearMap.ker (C.d 2 1).hom)).1,
            chainTwo_ker_mem G 0⟩ : ↥(LinearMap.ker (Group.barD₂ G))) = 0 :=
          Subtype.ext (map_zero (chainTwoEquiv G))
        rw [hSub0, map_zero]
      map_add' x₁ x₂ := by
        have hAdd : cls (s x₁ + s x₂) = x₁ + x₂ := by rw [map_add, hs, hs]
        have hEq := homTwo_wellDef G ((hs (x₁ + x₂)).trans hAdd.symm)
        have hSubAdd : (⟨chainTwoEquiv G (s x₁ + s x₂).1, chainTwo_ker_mem G (s x₁ + s x₂)⟩ :
            ↥(LinearMap.ker (Group.barD₂ G))) =
            ⟨chainTwoEquiv G (s x₁).1, chainTwo_ker_mem G (s x₁)⟩ +
              ⟨chainTwoEquiv G (s x₂).1, chainTwo_ker_mem G (s x₂)⟩ :=
          Subtype.ext (map_add (chainTwoEquiv G) (s x₁).1 (s x₂).1)
        rw [hEq, hSubAdd, map_add] }

private theorem homTwo_eval (G : Type) [Group G]
    (z : ↥(LinearMap.ker (((nerve (SingleObj G)).chainComplex intModObj).d 2 1).hom)) :
    homTwoMap G
        (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass
          down_next_two z) =
      Group.SchurMultiplier.mk ⟨chainTwoEquiv G z.1, chainTwo_ker_mem G z⟩ := homTwo_wellDef G
    (Function.surjInv_eq
      (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass_surjective
        down_next_two) _)

private theorem homTwo_bij (G : Type) [Group G] : Function.Bijective (homTwoMap G) := by
  let C := (nerve (SingleObj G)).chainComplex intModObj
  let cls := C.moduleCatKerHomologyClass down_next_two
  have hClsSurj := C.moduleCatKerHomologyClass_surjective down_next_two
  have hClsEx := C.exact_inclusion_moduleCatKerHomologyClass down_next_two down_prev_two
  refine ⟨(injective_iff_map_eq_zero (homTwoMap G)).2 fun x hx ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hClsSurj x
    rw [homTwo_eval, Group.SchurMultiplier.mk_eq_zero_iff] at hx
    obtain ⟨b, hb⟩ := hx
    exact (hClsEx z).2 ⟨⟨(C.d 3 2).hom ((chainThreeEquiv G).symm (- b)), _, rfl⟩, Subtype.ext (by
      apply (chainTwoEquiv G).injective
      change chainTwoEquiv G ((C.d 3 2).hom ((chainThreeEquiv G).symm (- b))) = chainTwoEquiv G z.1
      have hSymm3 : chainThreeEquiv G ((chainThreeEquiv G).symm (- b)) = - b :=
        (chainThreeEquiv G).apply_symm_apply _
      rw [nerve_diff_three, hSymm3, map_neg, neg_neg, hb])⟩
  · obtain ⟨w, rfl⟩ := Group.SchurMultiplier.mk_surjective q
    let z : ↥(LinearMap.ker (C.d 2 1).hom) := ⟨(chainTwoEquiv G).symm w.1, LinearMap.mem_ker.2 (by
        apply (chainOneEquiv G).injective
        have hSymm2 : chainTwoEquiv G ((chainTwoEquiv G).symm w.1) = w.1 :=
          (chainTwoEquiv G).apply_symm_apply _
        rw [nerve_diff_two, hSymm2, LinearMap.mem_ker.1 w.2, map_zero])⟩
    refine ⟨cls z, ?_⟩
    rw [homTwo_eval]
    exact congrArg Group.SchurMultiplier.mk (Subtype.ext ((chainTwoEquiv G).apply_symm_apply w.1))

private theorem homTwo_nat {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : ↥((nerve (SingleObj G)).homology intModObj 2)) : homTwoMap H
        ((SSet.homologyMap (nerveMap (SingleObj.mapHom G H f)) intModObj 2).hom x) =
      Group.SchurMultiplier.map f (homTwoMap G x) := by
  obtain ⟨z, rfl⟩ :=
    (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass_surjective
      down_next_two) x
  have hMap := HomologicalComplex.homologyMap_moduleCatKerHomologyClass down_next_two
    (SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj) z
  change homTwoMap H (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (nerveMap (SingleObj.mapHom G H f)) intModObj) 2
      (((nerve (SingleObj G)).chainComplex intModObj).moduleCatKerHomologyClass down_next_two z)) =
    _
  rw [hMap, homTwo_eval, homTwo_eval, Group.SchurMultiplier.map_mk]
  exact congrArg Group.SchurMultiplier.mk (Subtype.ext (chainTwo_map f z.1))

/-- Criterion for `nerveMap (SingleObj.mapHom G H f)` to lie in `IsHomologyLe 1` from bijectivity
on abelianizations (`\label{thm:qp-sdh-nerve}`). -/
theorem homLe_one_nerve {G H : Type} [Group G] [Group H] (f : G →* H)
    (hAb : Function.Bijective (Group.Abelianization.map f)) :
    IsHomologyLe 1 (nerveMap (SingleObj.mapHom G H f)) := fun q hq ↦ by
  match q with
  | 0 => exact nerve_zero_iso f
  | 1 =>
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · apply (homOne_bij G).1
      have hInjAb : Function.Injective (MonoidHom.toAdditive (Group.Abelianization.map f)) :=
        fun x₁ x₂ hx ↦ Additive.toMul.injective (hAb.1 (by simpa using congrArg Additive.toMul hx))
      apply hInjAb
      rw [← homOne_nat, ← homOne_nat]
      exact congrArg (homOneMap H) hab
    · obtain ⟨a, ha⟩ := hAb.2 (Additive.toMul (homOneMap H y))
      obtain ⟨x, hx⟩ := (homOne_bij G).2 (Additive.ofMul a)
      refine ⟨x, ?_⟩
      apply (homOne_bij H).1
      change homOneMap H ((SSet.homologyMap _ intModObj 1).hom x) = homOneMap H y
      rw [homOne_nat, hx]
      change Additive.ofMul (Group.Abelianization.map f a) = homOneMap H y
      rw [ha, ofMul_toMul]
  | q + 2 => omega

/-- Criterion for `nerveMap (SingleObj.mapHom G H f)` to lie in `IsHomologyLe 2` from bijectivity
on abelianizations and Schur multipliers (`\label{thm:qp-sdh-nerve}`). -/
theorem homLe_singleObj {G H : Type} [Group G] [Group H] (f : G →* H)
    (hAb : Function.Bijective (Group.Abelianization.map f))
    (hSchur : Function.Bijective (Group.SchurMultiplier.map f)) :
    IsHomologyLe 2 (nerveMap (SingleObj.mapHom G H f)) := fun q hq ↦ by
  match q with
  | 0 => exact homLe_one_nerve f hAb 0 (Nat.zero_le 1)
  | 1 => exact homLe_one_nerve f hAb 1 (le_refl 1)
  | 2 =>
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · apply (homTwo_bij G).1
      apply hSchur.1
      rw [← homTwo_nat, ← homTwo_nat]
      exact congrArg (homTwoMap H) hab
    · obtain ⟨s, hs⟩ := hSchur.2 (homTwoMap H y)
      obtain ⟨x, hx⟩ := (homTwo_bij G).2 s
      refine ⟨x, ?_⟩
      apply (homTwo_bij H).1
      change homTwoMap H ((SSet.homologyMap _ intModObj 2).hom x) = homTwoMap H y
      rw [homTwo_nat, hx, hs]
  | q + 3 => omega

/-! ### 2. Semi-Direct Steinberg Central Closure `E(A) ↪ (ℕ →₀ M) ⋊ E(A)` -/

/-- Stabilized column action of a finite square matrix `B : Matrix (Fin n) (Fin n) A` on
`ℕ →₀ M`, acting as the identity on coordinates `j ≥ n` (`\label{def:qp-sdh-act}`). -/
@[expose] def matStabAdd {A : Type} (M : Type) [Ring A] [AddCommGroup M] [Module A M] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) A) : (ℕ →₀ M) →+ (ℕ →₀ M) := Finsupp.liftAddHom fun j : ℕ ↦
    if hj : j < n then
      ∑ i : Fin n, (Finsupp.singleAddHom (i : ℕ)).comp
        (DistribSMul.toAddMonoidHom M (Matrix.of.symm B i ⟨j, hj⟩))
    else
      Finsupp.singleAddHom j

private theorem matStab_single_lt {A M : Type} [Ring A] [AddCommGroup M] [Module A M] {n j : ℕ}
    (B : Matrix (Fin n) (Fin n) A) (hj : j < n) (m : M) : matStabAdd M B (Finsupp.single j m) =
      ∑ i : Fin n, Finsupp.single (i : ℕ) (B i ⟨j, hj⟩ • m) := by
  let ev : (M →+ (ℕ →₀ M)) →+ (ℕ →₀ M) :=
    { toFun φ := φ m
      map_zero' := rfl
      map_add' _ _ := rfl }
  rw [matStabAdd, Finsupp.liftAddHom_apply_single]
  simp only [hj, ↓reduceDIte]
  exact map_sum ev _ Finset.univ

private theorem matStab_single_ge {A M : Type} [Ring A] [AddCommGroup M] [Module A M] {n j : ℕ}
    (B : Matrix (Fin n) (Fin n) A) (hj : ¬ j < n) (m : M) :
    matStabAdd M B (Finsupp.single j m) = Finsupp.single j m := by
  rw [matStabAdd, Finsupp.liftAddHom_apply_single]
  simp only [hj, ↓reduceDIte]
  rfl

/-- Stabilized action of the identity matrix equals `AddMonoidHom.id`
(`\label{def:qp-sdh-act}`). -/
@[simp] theorem matStab_one {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (n : ℕ) :
    matStabAdd M (1 : Matrix (Fin n) (Fin n) A) = AddMonoidHom.id (ℕ →₀ M) := by
  refine Finsupp.addHom_ext fun j m ↦ ?_
  by_cases hj : j < n
  · rw [matStab_single_lt _ hj, AddMonoidHom.id_apply, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hne
      simp [hne]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  · exact matStab_single_ge _ hj m

private theorem matStab_mul {A M : Type} [Ring A] [AddCommGroup M] [Module A M] {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) A) :
    matStabAdd M (B₁ * B₂) = (matStabAdd M B₁).comp (matStabAdd M B₂) := by
  refine Finsupp.addHom_ext fun j m ↦ ?_
  by_cases hj : j < n
  · rw [AddMonoidHom.comp_apply, matStab_single_lt B₂ hj, map_sum, matStab_single_lt (B₁ * B₂) hj]
    have hStep (k : Fin n) : matStabAdd M B₁ (Finsupp.single (k : ℕ) (B₂ k ⟨j, hj⟩ • m)) =
          ∑ i : Fin n, Finsupp.single (i : ℕ) ((B₁ i k * B₂ k ⟨j, hj⟩) • m) := by
      rw [matStab_single_lt B₁ k.isLt]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
    simp_rw [hStep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    exact map_sum (Finsupp.singleAddHom (i : ℕ)) _ _
  · rw [AddMonoidHom.comp_apply, matStab_single_ge B₂ hj, matStab_single_ge B₁ hj,
      matStab_single_ge (B₁ * B₂) hj]

private theorem matStab_stabilize {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {m n : ℕ} (h : m ≤ n) (u : GL (Fin m) A) :
    matStabAdd M (stabilizeGL A h u : Matrix (Fin n) (Fin n) A) =
      matStabAdd M (u : Matrix (Fin m) (Fin m) A) := by
  refine Finsupp.addHom_ext fun j x ↦ ?_
  by_cases hjm : j < m
  · have hjn : j < n := lt_of_lt_of_le hjm h
    rw [matStab_single_lt _ hjn, matStab_single_lt _ hjm]
    refine (Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE h))
      (Finset.subset_univ _) (fun i _ hNot ↦ ?_)).symm.trans ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hNot
      have hiGe : ¬ (i : ℕ) < m := fun hiLt ↦ hNot ⟨⟨i, hiLt⟩, rfl⟩
      have hNe : i ≠ ⟨j, hjn⟩ := fun hEq ↦ hiGe (by simpa [hEq] using hjm)
      rw [coe_stabilizeGL_apply]
      simp [hiGe, hNe]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective h hab)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_stabilizeGL_apply]
      simp [i.isLt, hjm]
  · by_cases hjn : j < n
    · rw [matStab_single_lt _ hjn, matStab_single_ge _ hjm, Finset.sum_eq_single ⟨j, hjn⟩]
      · rw [coe_stabilizeGL_apply]
        simp [hjm]
      · intro i _ hne
        rw [coe_stabilizeGL_apply]
        simp [hjm, hne]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
    · rw [matStab_single_ge _ hjn, matStab_single_ge _ hjm]

/-- Stabilized group action of `StableGeneralLinearGroup A` on `Multiplicative (ℕ →₀ M)`
(`\label{def:qp-sdh-act}`). -/
@[expose] def stabUnitAct (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    StableGeneralLinearGroup A →* MulAut (Multiplicative (ℕ →₀ M)) :=
  StableGeneralLinearGroup.lift
    (fun n ↦
      { toFun u := AddEquiv.toMultiplicative
          { toFun := matStabAdd M u.val
            invFun := matStabAdd M (u⁻¹).val
            left_inv w := by
              have h := DFunLike.congr_fun (matStab_mul (M := M) (u⁻¹).val u.val) w
              simpa [Units.inv_mul, matStab_one] using h.symm
            right_inv w := by
              have h := DFunLike.congr_fun (matStab_mul (M := M) u.val (u⁻¹).val) w
              simpa [Units.mul_inv, matStab_one] using h.symm
            map_add' := (matStabAdd M u.val).map_add }
        map_one' := MulEquiv.ext fun w ↦ by
          change Multiplicative.ofAdd (matStabAdd M (1 : Matrix (Fin n) (Fin n) A) _) = w
          rw [matStab_one]
          rfl
        map_mul' u₁ u₂ := MulEquiv.ext fun w ↦ by
          change Multiplicative.ofAdd (matStabAdd M (u₁ * u₂).val _) = _
          rw [Units.val_mul, matStab_mul]
          rfl })
    (by
      intro _ _ h u
      exact MulEquiv.ext fun w ↦ congrArg Multiplicative.ofAdd
          (DFunLike.congr_fun (matStab_stabilize h u) (Multiplicative.toAdd w)))

/-- Restriction of `stabUnitAct A M` to `StableGeneralLinearGroup.elementarySubgroup A`
(`\label{def:qp-sdh-act}`). -/
@[expose] def elemSubgroupAct (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    StableGeneralLinearGroup.elementarySubgroup A →* MulAut (Multiplicative (ℕ →₀ M)) :=
  (stabUnitAct A M).comp (StableGeneralLinearGroup.elementarySubgroup A).subtype

/-- Pullback of `elemSubgroupAct A M` to `SteinbergGroup A` (`\label{def:qp-sdh-act}`). -/
@[expose] def steinbergModAct (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    SteinbergGroup A →* MulAut (Multiplicative (ℕ →₀ M)) :=
  (elemSubgroupAct A M).comp (SteinbergGroup.toElementarySubgroup A)

private theorem steinberg_gen_single {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {i j : ℕ} (hij : i ≠ j) (r : A) (k : ℕ) (m : M) :
    steinbergModAct A M (IndexedSteinbergGroup.gen hij r)
        (Multiplicative.ofAdd (Finsupp.single k m)) = if k = j then
        Multiplicative.ofAdd (Finsupp.single j m + Finsupp.single i (r • m))
      else
        Multiplicative.ofAdd (Finsupp.single k m) := by
  let N := max (max i j) k + 1
  have hiN : i < N := by omega
  have hjN : j < N := by omega
  have hkN : k < N := by omega
  let iF : Fin N := ⟨i, hiN⟩
  let jF : Fin N := ⟨j, hjN⟩
  let kF : Fin N := ⟨k, hkN⟩
  have hGen : SteinbergGroup.toStableGL A (IndexedSteinbergGroup.gen hij r) =
      StableGeneralLinearGroup.of A N (transvectionUnit (Fin.ne_of_val_ne hij : iF ≠ jF) r) :=
    SteinbergGroup.toStableGL_gen_of_lt hiN hjN hij r
  simp only [steinbergModAct, elemSubgroupAct, MonoidHom.comp_apply, Subgroup.coe_subtype,
    SteinbergGroup.coe_toElementarySubgroup]
  rw [hGen, stabUnitAct, StableGeneralLinearGroup.lift_of]
  change Multiplicative.ofAdd (matStabAdd M
      (transvectionUnit (Fin.ne_of_val_ne hij : iF ≠ jF) r).val
      (Finsupp.single k m)) = _
  rw [matStab_single_lt _ hkN]
  have hSum : (∑ a : Fin N, Finsupp.single (a : ℕ)
      ((transvectionUnit (Fin.ne_of_val_ne hij : iF ≠ jF) r :
        Matrix (Fin N) (Fin N) A) a kF • m)) =
      (∑ a : Fin N, Finsupp.single (a : ℕ) ((1 : Matrix (Fin N) (Fin N) A) a kF • m)) +
      (∑ a : Fin N, Finsupp.single (a : ℕ) (Matrix.single iF jF r a kF • m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, add_smul, Finsupp.single_add]
  rw [hSum]
  have hOne : (∑ a : Fin N, Finsupp.single (a : ℕ)
      ((1 : Matrix (Fin N) (Fin N) A) a kF • m)) = Finsupp.single k m := by
    rw [Finset.sum_eq_single kF]
    · simp [kF]
    · intro a _ hne
      simp [hne]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  rw [hOne]
  split_ifs with hkj
  · subst hkj
    congr 2
    rw [Finset.sum_eq_single iF]
    · have hjEq : jF = kF := rfl
      rw [← hjEq, Matrix.single_apply_same]
    · intro a _ hne
      rw [Matrix.single_apply_of_row_ne hne.symm, zero_smul, Finsupp.single_zero]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  · have hZero : (∑ a : Fin N, Finsupp.single (a : ℕ)
        (Matrix.single iF jF r a kF • m)) = 0 := Finset.sum_eq_zero fun a _ ↦ by
        have hne : jF ≠ kF := Fin.ne_of_val_ne (Ne.symm hkj)
        simp [hne]
    rw [hZero, add_zero]

private theorem steinberg_not_mem {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {i j : ℕ} (hij : i ≠ j) (r : A) {w : ℕ →₀ M} (hj : j ∉ w.support) :
    steinbergModAct A M (IndexedSteinbergGroup.gen hij r) (Multiplicative.ofAdd w) =
      Multiplicative.ofAdd w := by
  let φAdd : (ℕ →₀ M) →+ (ℕ →₀ M) := (AddEquiv.toMultiplicative.symm
      (steinbergModAct A M (IndexedSteinbergGroup.gen hij r))).toAddMonoidHom
  suffices hAdd : φAdd w = w from congrArg Multiplicative.ofAdd hAdd
  rw [← Finsupp.sum_single w]
  dsimp only [Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := fun hEq ↦ hj (hEq ▸ hk)
  have hVal := steinberg_gen_single (M := M) hij r k (w k)
  simp only [hkj, ↓reduceIte] at hVal
  exact Additive.ofMul.injective hVal

private theorem comm_assoc_three {G : Type} [Group G] {u v w : G}
    (huw : Commute u w) (hvc1 : Commute v ⁅u, v⁆) (hvc2 : Commute v ⁅u, ⁅v, w⁆⁆) :
    ⁅⁅u, v⁆, w⁆ = ⁅u, ⁅v, w⁆⁆ := by
  have hc1_eq : ⁅u, v⁆ = v⁻¹ * u * v * u⁻¹ := by
    calc
      ⁅u, v⁆ = v⁻¹ * (v * ⁅u, v⁆) := by group
      _ = v⁻¹ * (⁅u, v⁆ * v) := by rw [hvc1.eq]
      _ = v⁻¹ * u * v * u⁻¹ := by
        rw [commutatorElement_def]
        group
  have hw2 : w * u * w⁻¹ = u := by rw [huw.symm.eq, mul_inv_cancel_right]
  have hw3 : w * u⁻¹ * w⁻¹ = u⁻¹ := by rw [huw.inv_left.symm.eq, mul_inv_cancel_right]
  have hw4 : w * v⁻¹ * w⁻¹ = v⁻¹ * ⁅v, w⁆ := by
    rw [commutatorElement_def]
    group
  have hw5 : w * v * w⁻¹ = ⁅v, w⁆⁻¹ * v := by
    rw [commutatorElement_def]
    group
  have hw_conj : w * ⁅u, v⁆⁻¹ * w⁻¹ = u * (v⁻¹ * ⁅v, w⁆) * u⁻¹ * (⁅v, w⁆⁻¹ * v) := by
    have hc1_inv : ⁅u, v⁆⁻¹ = u * v⁻¹ * u⁻¹ * v := by
      rw [hc1_eq]
      group
    have hw1 : (w * u * w⁻¹) * (w * v⁻¹ * w⁻¹) * (w * u⁻¹ * w⁻¹) * (w * v * w⁻¹) =
        w * (u * v⁻¹ * u⁻¹ * v) * w⁻¹ := by group
    rw [hc1_inv, ← hw1, hw2, hw3, hw4, hw5]
  calc
    ⁅⁅u, v⁆, w⁆ = ⁅u, v⁆ * (w * ⁅u, v⁆⁻¹ * w⁻¹) := by
      rw [commutatorElement_def]
      group
    _ = (v⁻¹ * u * v * u⁻¹) * (u * (v⁻¹ * ⁅v, w⁆) * u⁻¹ * (⁅v, w⁆⁻¹ * v)) := by
      rw [hw_conj, hc1_eq]
    _ = v⁻¹ * (u * ⁅v, w⁆ * u⁻¹ * ⁅v, w⁆⁻¹) * v := by group
    _ = v⁻¹ * (⁅u, ⁅v, w⁆⁆ * v) := by
      rw [commutatorElement_def u ⁅v, w⁆]
      group
    _ = ⁅u, ⁅v, w⁆⁆ := by
      rw [← hvc2.eq]
      group

private theorem map_comm_le {G H : Type} [Group G] [Group H] (f : G →* H) :
    (commutator G).map f ≤ commutator H :=
  Subgroup.map_le_iff_le_comap.2 (Subgroup.commutator_le.2 fun a _ b _ ↦ by
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- A group `G` is centrally closed if it is perfect and its identity homomorphism is a universal
central extension (`\label{def:qp-sdh-closed}`). -/
@[expose] def IsCentrallyClosed (G : Type) [Group G] : Prop :=
  Group.IsPerfect G ∧ (MonoidHom.id G).IsUniversalCentralExtension.{0}

private def pbCentExt {U G E : Type} [Group U] [Group G] [Group E] (ϕ : U →* G) (q : E →* G) :
    Subgroup (U × E) where
  carrier := { p | ϕ p.1 = q p.2 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ϕ (a.1 * b.1) = q (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change ϕ a.1⁻¹ = q a.2⁻¹
    rw [map_inv, map_inv, ha]

private theorem pbCentExt_fst_central {U G E : Type} [Group U] [Group G] [Group E]
    (ϕ : U →* G) {q : E →* G} (hq : q.IsCentralExtension) :
    ((MonoidHom.fst U E).comp (pbCentExt ϕ q).subtype).IsCentralExtension where
  surjective x := by
    obtain ⟨e, he⟩ := hq.surjective (ϕ x)
    exact ⟨⟨(x, e), he.symm⟩, rfl⟩
  ker_le_center z hz := Subgroup.mem_center_iff.2 fun y ↦ by
    have hz1 : z.1.1 = 1 := hz
    have hqz2 : q z.1.2 = 1 := by
      have hrel : ϕ z.1.1 = q z.1.2 := z.2
      rw [hz1, map_one] at hrel
      exact hrel.symm
    exact Subtype.ext (Prod.ext (by simp [hz1])
      (Subgroup.mem_center_iff.1 (hq.ker_le_center hqz2) y.1.2))

private theorem uce_of_uce_id {U G : Type} [Group U] [Group G]
    (hU : (MonoidHom.id U).IsUniversalCentralExtension.{0})
    {ϕ : U →* G} (hϕ : ϕ.IsCentralExtension) : ϕ.IsUniversalCentralExtension.{0} where
  isCentralExtension := hϕ
  existsUnique_comp_eq := by
    intro E _ q hq
    obtain ⟨g, hg, -⟩ := hU.existsUnique_comp_eq (pbCentExt_fst_central ϕ hq)
    have _ : Group.IsPerfect U := hU.isPerfect
    let f : U →* E := ((MonoidHom.snd U E).comp (pbCentExt ϕ q).subtype).comp g
    have hqf : q.comp f = ϕ := MonoidHom.ext fun x ↦
      (g x).2.symm.trans (congrArg ϕ (DFunLike.congr_fun hg x))
    exact ⟨f, hqf, fun f' hf' ↦
      MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center (hf'.trans hqf.symm)⟩

private theorem uce_id_steinbergGroup (A : Type) [Ring A] :
    (MonoidHom.id (SteinbergGroup A)).IsUniversalCentralExtension.{0} where
  isCentralExtension := ⟨Function.surjective_id, by simp [MonoidHom.ker_id]⟩
  existsUnique_comp_eq := by
    intro E _ q hq
    let gN (n : ℕ) (hn : 5 ≤ n) :=
      ((PaperLib.AlgebraicKTheory.isUniversalCentralExtension_id_unstableSteinbergGroup
        (R := A) hn).existsUnique_comp_eq
        (pbCentExt_fst_central (SteinbergGroup.ofUnstable A n) hq))
    let liftN (n : ℕ) (hn : 5 ≤ n) : UnstableSteinbergGroup n A →* E :=
      ((MonoidHom.snd _ E).comp (pbCentExt (SteinbergGroup.ofUnstable A n) q).subtype).comp
        (gN n hn).choose
    have hqLift (n : ℕ) (hn : 5 ≤ n) :
        q.comp (liftN n hn) = SteinbergGroup.ofUnstable A n := MonoidHom.ext fun x ↦
      ((gN n hn).choose x).2.symm.trans
        (congrArg (SteinbergGroup.ofUnstable A n) (DFunLike.congr_fun (gN n hn).choose_spec.1 x))
    have hStab {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
        (liftN n (le_trans hm hmn)).comp (UnstableSteinbergGroup.stabilize hmn) = liftN m hm := by
      have _ : Group.IsPerfect (UnstableSteinbergGroup m A) :=
        UnstableSteinbergGroup.isPerfect A (by omega)
      refine MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center ?_
      rw [← MonoidHom.comp_assoc, hqLift n (le_trans hm hmn), hqLift m hm]
      exact MonoidHom.ext fun x ↦ SteinbergGroup.ofUnstable_stabilize hmn x
    have hGenEq {i j M : ℕ} (hM : max i j + 5 ≤ M) (hij : i ≠ j) (r : A) :
        liftN (max i j + 5) (by omega) (IndexedSteinbergGroup.gen
            (Fin.ne_of_val_ne (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij) r) =
          liftN M (by omega) (IndexedSteinbergGroup.gen
            (Fin.ne_of_val_ne (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij) r) := by
      rw [← hStab (by omega : 5 ≤ max i j + 5) hM, MonoidHom.comp_apply,
        UnstableSteinbergGroup.stabilize_gen]
    let s : SteinbergGroup A →* E := IndexedSteinbergGroup.lift
      (fun {i j} hij r ↦ liftN (max i j + 5) (by omega) (IndexedSteinbergGroup.gen
        (Fin.ne_of_val_ne (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij) r))
      (fun hij r₁ r₂ ↦ by rw [← map_mul, IndexedSteinbergGroup.gen_mul_gen])
      (fun {i j k l} hij hkl hjk hil r₁ r₂ ↦ by
        let M := max (max i j) (max k l) + 5
        rw [hGenEq (M := M) (by omega) hij r₁, hGenEq (M := M) (by omega) hkl r₂]
        exact (IndexedSteinbergGroup.commute_gen _ _
          (Fin.ne_of_val_ne hjk) (Fin.ne_of_val_ne hil) r₁ r₂).map _)
      (fun {i j k} hij hjk hik r₁ r₂ ↦ by
        let M := max (max i j) k + 5
        rw [hGenEq (M := M) (by omega) hij r₁, hGenEq (M := M) (by omega) hjk r₂,
          hGenEq (M := M) (by omega) hik (r₁ * r₂), ← map_commutatorElement,
          IndexedSteinbergGroup.commutatorElement_gen])
    have hqs : q.comp s = MonoidHom.id (SteinbergGroup A) := by
      ext i j hij r
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, s, IndexedSteinbergGroup.lift_gen]
      exact (DFunLike.congr_fun (hqLift (max i j + 5) (by omega)) _).trans
        (SteinbergGroup.ofUnstable_gen _ _ r)
    exact ⟨s, hqs, fun f' hf' ↦
      MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center (hf'.trans hqs.symm)⟩

private theorem closed_steinbergGroup (A : Type) [Ring A] :
    IsCentrallyClosed (SteinbergGroup A) := ⟨inferInstance, uce_id_steinbergGroup A⟩

private theorem uce_toElementarySubgroup (A : Type) [Ring A] :
    (SteinbergGroup.toElementarySubgroup A).IsUniversalCentralExtension.{0} :=
  uce_of_uce_id (uce_id_steinbergGroup A) (SteinbergGroup.isCentralExtension_toElementarySubgroup A)

private theorem perfect_semidirect_steinberg (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    Group.IsPerfect (Multiplicative (ℕ →₀ M) ⋊[steinbergModAct A M] SteinbergGroup A) := by
  let φ := steinbergModAct A M
  let G := Multiplicative (ℕ →₀ M) ⋊[φ] SteinbergGroup A
  have hPerfSt : Group.IsPerfect (SteinbergGroup A) := (closed_steinbergGroup A).1
  refine ⟨eq_top_iff.2 fun x _ ↦ ?_⟩
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  refine Subgroup.mul_mem _ ?_ ?_
  · have hMemAdd : ∀ v : ℕ →₀ M, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ commutator G := by
      intro v
      refine Finsupp.induction v
        (by simp)
        fun i m _ _ _ ih ↦ ?_
      rw [ofAdd_add, map_mul]
      refine Subgroup.mul_mem _ ?_ ih
      have hi : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
      have hCommEq : ⁅SemidirectProduct.inr (φ := φ) (IndexedSteinbergGroup.gen hi (1 : A)),
          SemidirectProduct.inl (φ := φ) (Multiplicative.ofAdd (Finsupp.single (i + 1) m))⁆ =
          SemidirectProduct.inl (φ := φ) (Multiplicative.ofAdd (Finsupp.single i m)) := by
        rw [commutatorElement_def, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut,
          steinberg_gen_single hi 1 (i + 1) m]
        simp only [↓reduceIte]
        rw [one_smul, add_comm, ofAdd_add, map_mul]
        group
      rw [← hCommEq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hMemAdd (Multiplicative.toAdd x.left)
  · have hTop : (⊤ : Subgroup (SteinbergGroup A)).map SemidirectProduct.inr ≤ commutator G := by
      rw [← hPerfSt.1]
      exact map_comm_le SemidirectProduct.inr
    exact hTop ⟨x.right, Subgroup.mem_top _, rfl⟩

/-- Universal central closure (`IsCentrallyClosed`) of the semi-direct Steinberg group
`Multiplicative (ℕ →₀ M) ⋊[steinbergModAct A M] SteinbergGroup A`
(`\label{thm:qp-sdh-closed}`). -/
theorem closed_semidirect_steinberg (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    IsCentrallyClosed (Multiplicative (ℕ →₀ M) ⋊[steinbergModAct A M] SteinbergGroup A) := by
  let V := Multiplicative (ℕ →₀ M)
  let φ := steinbergModAct A M
  let G := V ⋊[φ] SteinbergGroup A
  have _ : Group.IsPerfect G := perfect_semidirect_steinberg A M
  refine ⟨inferInstance, ⟨Function.surjective_id, by simp [MonoidHom.ker_id]⟩, fun U _ p hp ↦ ?_⟩
  let H : Subgroup U := Subgroup.comap p SemidirectProduct.inr.range
  let q : H →* SteinbergGroup A := SemidirectProduct.rightHom.comp (p.comp H.subtype)
  have hqCent : q.IsCentralExtension :=
    { surjective := fun g ↦ by
        obtain ⟨u, hu⟩ := hp.surjective (SemidirectProduct.inr g)
        exact ⟨⟨u, g, hu.symm⟩, by simp [q, hu]⟩
      ker_le_center := fun ⟨u, g, hg⟩ hker ↦ Subgroup.mem_center_iff.2 fun ⟨v, _⟩ ↦
        Subtype.ext (by
          have hgr : g = 1 := by
            have hr : (p u).right = 1 := hker
            rw [← hg, SemidirectProduct.right_inr] at hr
            exact hr
          have hpu : p u = 1 := by rw [← hg, hgr, map_one]
          exact Subgroup.mem_center_iff.1 (hp.ker_le_center hpu) v) }
  obtain ⟨σ₀, hσ₀, -⟩ := (uce_id_steinbergGroup A).existsUnique_comp_eq hqCent
  let fg : SteinbergGroup A →* U := H.subtype.comp σ₀
  have hpFg (g : SteinbergGroup A) : p (fg g) = SemidirectProduct.inr g := by
    obtain ⟨g', hg'⟩ := (σ₀ g).2
    have hqg : (p (σ₀ g).1).right = g := DFunLike.congr_fun hσ₀ g
    have hgEq : g' = g := by
      rw [← hg', SemidirectProduct.right_inr] at hqg
      exact hqg
    dsimp only [fg, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← hg', hgEq]
  have hCommSupp {a b : ℕ} (hab : a ≠ b) (r : A) {w : ℕ →₀ M} (hb : b ∉ w.support)
      {u : U} (hu : p u = SemidirectProduct.inl (Multiplicative.ofAdd w)) :
      Commute (fg (IndexedSteinbergGroup.gen hab r)) u := by
    let c : ℕ := max a b + w.support.sup id + 1
    have hac : a ≠ c := by omega
    have hcb : c ≠ b := by omega
    have hcSupp : c ∉ w.support := fun hcMem ↦ by
      have hle : c ≤ w.support.sup id := Finset.le_sup (f := id) hcMem
      omega
    have hGenEq : IndexedSteinbergGroup.gen hab (r : A) =
        ⁅IndexedSteinbergGroup.gen hac r, IndexedSteinbergGroup.gen hcb 1⁆ := by
      rw [IndexedSteinbergGroup.commutatorElement_gen hac hcb hab r 1, mul_one]
    have hConj (x y : ℕ) (hxy : x ≠ y) (s : A) (hy : y ∉ w.support) :
        p (u * fg (IndexedSteinbergGroup.gen hxy s) * u⁻¹) =
          p (fg (IndexedSteinbergGroup.gen hxy s)) := by
      rw [map_mul, map_mul, map_inv, hu, hpFg]
      have hAut := SemidirectProduct.inl_aut (φ := φ) (IndexedSteinbergGroup.gen hxy s)
        (Multiplicative.ofAdd w)
      rw [steinberg_not_mem hxy s hy, map_inv SemidirectProduct.inr] at hAut
      calc
        SemidirectProduct.inl (Multiplicative.ofAdd w) *
            SemidirectProduct.inr (IndexedSteinbergGroup.gen hxy s) *
            (SemidirectProduct.inl (Multiplicative.ofAdd w))⁻¹ =
          (SemidirectProduct.inr (IndexedSteinbergGroup.gen hxy s) *
            SemidirectProduct.inl (Multiplicative.ofAdd w) *
            (SemidirectProduct.inr (IndexedSteinbergGroup.gen hxy s))⁻¹) *
            SemidirectProduct.inr (IndexedSteinbergGroup.gen hxy s) *
            (SemidirectProduct.inl (Multiplicative.ofAdd w))⁻¹ := by rw [← hAut]
        _ = SemidirectProduct.inr (IndexedSteinbergGroup.gen hxy s) := by group
    have hUConj : u * fg (IndexedSteinbergGroup.gen hab r) * u⁻¹ =
        fg (IndexedSteinbergGroup.gen hab r) := by
      rw [hGenEq, map_commutatorElement]
      change MulAut.conj u ⁅fg (IndexedSteinbergGroup.gen hac r),
        fg (IndexedSteinbergGroup.gen hcb 1)⁆ = _
      rw [map_commutatorElement]
      exact MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center
        (hConj a c hac r hcSupp) (hConj c b hcb 1 hb)
    exact Commute.symm (by
      calc
        u * fg (IndexedSteinbergGroup.gen hab r) =
            (u * fg (IndexedSteinbergGroup.gen hab r) * u⁻¹) * u := by group
        _ = fg (IndexedSteinbergGroup.gen hab r) * u := by rw [hUConj])
  let liftSingle (k : ℕ) (m : M) : U := Function.surjInv hp.surjective
      (SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single k m)))
  have hpLiftSingle (k : ℕ) (m : M) :
      p (liftSingle k m) = SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single k m)) :=
    Function.surjInv_eq hp.surjective _
  have hNeSucc (i : ℕ) : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
  let tau (i : ℕ) (m : M) : U :=
    ⁅fg (IndexedSteinbergGroup.gen (hNeSucc i) (1 : A)), liftSingle (i + 1) m⁆
  have hpCommGen {i k : ℕ} (hik : i ≠ k) (r : A) (m : M) {u : U}
      (hu : p u = SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single k m))) :
      p ⁅fg (IndexedSteinbergGroup.gen hik r), u⁆ =
        SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i (r • m))) := by
    rw [map_commutatorElement, hpFg, hu, commutatorElement_def, ← map_inv SemidirectProduct.inr,
      ← SemidirectProduct.inl_aut, steinberg_gen_single hik r k m]
    simp only [↓reduceIte]
    rw [add_comm, ofAdd_add, map_mul]
    group
  have hpTau (i : ℕ) (m : M) :
      p (tau i m) = SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i m)) := by
    simpa only [one_smul] using hpCommGen (hNeSucc i) (1 : A) m (hpLiftSingle (i + 1) m)
  have hStepShift {i k l : ℕ} (hik : i ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (r : A) (m : M) :
      ⁅fg (IndexedSteinbergGroup.gen hil r), liftSingle l m⁆ =
        ⁅fg (IndexedSteinbergGroup.gen hik r), liftSingle k m⁆ := by
    have hGen : fg (IndexedSteinbergGroup.gen hil r) =
        ⁅fg (IndexedSteinbergGroup.gen hik r), fg (IndexedSteinbergGroup.gen hkl 1)⁆ := by
      rw [← map_commutatorElement, IndexedSteinbergGroup.commutatorElement_gen hik hkl hil r 1,
        mul_one]
    rw [hGen]
    have hNotK : k ∉ (Finsupp.single l m).support := fun hk ↦
      hkl (Finset.mem_singleton.1 (Finsupp.support_single_subset hk))
    have hNotL : l ∉ (Finsupp.single i (r • m)).support := fun hl ↦
      hil.symm (Finset.mem_singleton.1 (Finsupp.support_single_subset hl))
    have hc1 : Commute (fg (IndexedSteinbergGroup.gen hik r)) (liftSingle l m) :=
      hCommSupp hik r hNotK (hpLiftSingle l m)
    have hc2 : Commute (fg (IndexedSteinbergGroup.gen hkl 1))
        ⁅fg (IndexedSteinbergGroup.gen hik r), fg (IndexedSteinbergGroup.gen hkl 1)⁆ := by
      rw [← hGen]
      exact (IndexedSteinbergGroup.commute_gen hkl hil hil.symm hkl 1 r).map fg
    have hpInner := hpCommGen hkl 1 m (hpLiftSingle l m)
    rw [one_smul] at hpInner
    have hpOuter := hpCommGen hik r m hpInner
    rw [comm_assoc_three hc1 hc2 (hCommSupp hkl 1 hNotL hpOuter)]
    exact MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center rfl
      (hpInner.trans (hpLiftSingle k m).symm)
  have hMaster {i k : ℕ} (hik : i ≠ k) (r : A) (m : M) {u : U}
      (hu : p u = SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single k m))) :
      ⁅fg (IndexedSteinbergGroup.gen hik r), u⁆ = tau i (r • m) := by
    have hEqLift : ⁅fg (IndexedSteinbergGroup.gen hik r), u⁆ =
        ⁅fg (IndexedSteinbergGroup.gen hik r), liftSingle k m⁆ :=
      MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center rfl
        (hu.trans (hpLiftSingle k m).symm)
    rw [hEqLift]
    let l : ℕ := i + k + 2
    have hil : i ≠ l := by omega
    have hkl : k ≠ l := by omega
    have hlSucc : l ≠ l + 1 := hNeSucc l
    have hiLSucc : i ≠ l + 1 := by omega
    have h1 : ⁅fg (IndexedSteinbergGroup.gen hik r), liftSingle k m⁆ =
        ⁅fg (IndexedSteinbergGroup.gen hiLSucc r), liftSingle (l + 1) m⁆ :=
      (hStepShift hik hkl hil r m).symm.trans (hStepShift hil hlSucc hiLSucc r m).symm
    have hGen2 : fg (IndexedSteinbergGroup.gen hiLSucc r) =
        ⁅fg (IndexedSteinbergGroup.gen hil 1), fg (IndexedSteinbergGroup.gen hlSucc r)⁆ := by
      rw [← map_commutatorElement, IndexedSteinbergGroup.commutatorElement_gen hil hlSucc hiLSucc
        1 r, one_mul]
    have hNotL : l ∉ (Finsupp.single (l + 1) m).support := fun hl ↦
      hlSucc (Finset.mem_singleton.1 (Finsupp.support_single_subset hl))
    have hNotLS : l + 1 ∉ (Finsupp.single i (r • m)).support := fun hl ↦
      hiLSucc.symm (Finset.mem_singleton.1 (Finsupp.support_single_subset hl))
    have hpInner := hpCommGen hlSucc r m (hpLiftSingle (l + 1) m)
    have hpOuter := hpCommGen hil 1 (r • m) hpInner
    rw [one_smul] at hpOuter
    have h2 : ⁅fg (IndexedSteinbergGroup.gen hiLSucc r), liftSingle (l + 1) m⁆ =
        ⁅fg (IndexedSteinbergGroup.gen hil 1), liftSingle l (r • m)⁆ := by
      have hc2 : Commute (fg (IndexedSteinbergGroup.gen hlSucc r))
          ⁅fg (IndexedSteinbergGroup.gen hil 1), fg (IndexedSteinbergGroup.gen hlSucc r)⁆ := by
        rw [← hGen2]
        exact (IndexedSteinbergGroup.commute_gen hlSucc hiLSucc hiLSucc.symm hlSucc r r).map fg
      rw [hGen2, comm_assoc_three (hCommSupp hil 1 hNotL (hpLiftSingle (l + 1) m))
        hc2 (hCommSupp hlSucc r hNotLS hpOuter)]
      exact MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center rfl
        (hpInner.trans (hpLiftSingle l (r • m)).symm)
    have hiSuccL : i + 1 ≠ l := by omega
    exact h1.trans (h2.trans (hStepShift (hNeSucc i) hiSuccL hil 1 (r • m)))
  have hTauComm (i j : ℕ) (m₁ m₂ : M) : Commute (tau i m₁) (tau j m₂) := by
    let k : ℕ := i + j + 1
    have hik : i ≠ k := by omega
    have hjk : j ≠ k := by omega
    have hRew : tau i m₁ = ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ := by
      simpa only [one_smul] using (hMaster hik 1 m₁ (hpLiftSingle k m₁)).symm
    rw [hRew]
    have hNotK : k ∉ (Finsupp.single j m₂).support := fun hk ↦
      hjk.symm (Finset.mem_singleton.1 (Finsupp.support_single_subset hk))
    have hcFg : tau j m₂ * fg (IndexedSteinbergGroup.gen hik 1) * (tau j m₂)⁻¹ =
        fg (IndexedSteinbergGroup.gen hik 1) := by
      rw [(hCommSupp hik 1 hNotK (hpTau j m₂)).symm.eq, mul_inv_cancel_right]
    have hpV : p (tau j m₂ * liftSingle k m₁ * (tau j m₂)⁻¹) = p (liftSingle k m₁) := by
      rw [map_mul, map_mul, map_inv, hpTau, hpLiftSingle, ← map_inv, ← map_mul, ← map_mul,
        ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
      congr 2
      abel
    have hConjEq : tau j m₂ * ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ *
        (tau j m₂)⁻¹ = ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ := by
      change MulAut.conj (tau j m₂) _ = _
      rw [map_commutatorElement]
      exact MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center
        (congrArg p hcFg) hpV
    exact Commute.symm (by
      calc
        tau j m₂ * ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ =
            (tau j m₂ * ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ *
              (tau j m₂)⁻¹) * tau j m₂ := by group
        _ = ⁅fg (IndexedSteinbergGroup.gen hik 1), liftSingle k m₁⁆ * tau j m₂ := by
          rw [hConjEq])
  have hTauZero (i : ℕ) : tau i 0 = 1 := by
    have h0 : tau i (0 : M) = ⁅fg (IndexedSteinbergGroup.gen (hNeSucc i) (1 : A)), 1⁆ := by
      simpa using (hMaster (hNeSucc i) (1 : A) (0 : M) (u := 1) (by simp)).symm
    simpa using h0
  have hTauAdd (i : ℕ) (m₁ m₂ : M) : tau i (m₁ + m₂) = tau i m₁ * tau i m₂ := by
    let k := i + 1
    have hik : i ≠ k := hNeSucc i
    have hpProd : p (tau k m₁ * tau k m₂) =
        SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single k (m₁ + m₂))) := by
      rw [map_mul, hpTau, hpTau, ← map_mul, ← ofAdd_add, Finsupp.single_add]
    have hEq := (hMaster hik (1 : A) (m₁ + m₂) hpProd).symm
    rw [one_smul] at hEq
    have hExpand : ⁅fg (IndexedSteinbergGroup.gen hik 1), tau k m₁ * tau k m₂⁆ =
        ⁅fg (IndexedSteinbergGroup.gen hik 1), tau k m₁⁆ *
          (tau k m₁ * ⁅fg (IndexedSteinbergGroup.gen hik 1), tau k m₂⁆ * (tau k m₁)⁻¹) := by
      simp only [commutatorElement_def]
      group
    have hm₁ := hMaster hik (1 : A) m₁ (hpTau k m₁)
    have hm₂ := hMaster hik (1 : A) m₂ (hpTau k m₂)
    rw [one_smul] at hm₁ hm₂
    rw [hEq, hExpand, hm₁, hm₂, (hTauComm k i m₁ m₂).eq, mul_inv_cancel_right]
  let genSet : Set U := Set.ofPred fun u ↦ ∃ (i : ℕ) (m : M), tau i m = u
  let TSub : Subgroup U := Subgroup.closure genSet
  let centSub (u : U) : Subgroup U :=
    { carrier := Set.ofPred (Commute u)
      one_mem' := Commute.one_right u
      mul_mem' := Commute.mul_right
      inv_mem' := Commute.inv_right }
  have hTComm : ∀ x y : TSub, x * y = y * x := by
    have hGenT : ∀ u ∈ genSet, TSub ≤ centSub u := by
      rintro _ ⟨i, m₁, rfl⟩
      refine (Subgroup.closure_le (centSub (tau i m₁))).2 ?_
      rintro _ ⟨j, m₂, rfl⟩
      exact hTauComm i j m₁ m₂
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hyT : TSub ≤ centSub y :=
      (Subgroup.closure_le (centSub y)).2 fun u hu ↦ (hGenT u hu hy).symm
    exact Subtype.ext ((hyT hx).symm.eq)
  let _ : CommGroup TSub := { TSub.toGroup with mul_comm := hTComm }
  let tauT (i : ℕ) : M →+ Additive TSub :=
    { toFun m := Additive.ofMul ⟨tau i m, Subgroup.subset_closure ⟨i, m, rfl⟩⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (hTauZero i))
      map_add' m₁ m₂ := Additive.toMul.injective (Subtype.ext (hTauAdd i m₁ m₂)) }
  let fnT : (ℕ →₀ M) →+ Additive TSub := Finsupp.liftAddHom tauT
  let fn : V →* U := TSub.subtype.comp (AddMonoidHom.toMultiplicative fnT)
  have hFnSingle (i : ℕ) (m : M) : fn (Multiplicative.ofAdd (Finsupp.single i m)) = tau i m := by
    change (Additive.toMul (Finsupp.liftAddHom tauT (Finsupp.single i m))).1 = tau i m
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  have hpFn : p.comp fn = SemidirectProduct.inl := by
    refine MonoidHom.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective v
    change p (fn (Multiplicative.ofAdd w)) = SemidirectProduct.inl (Multiplicative.ofAdd w)
    refine Finsupp.induction w (by simp) fun i m _ _ _ ih ↦ ?_
    rw [ofAdd_add, map_mul, map_mul, map_mul, hFnSingle, hpTau]
    exact congrArg (SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i m)) * ·) ih
  have hEquivSub : ∀ g : SteinbergGroup A,
      fn.comp (φ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn := by
    let S : Subgroup (SteinbergGroup A) :=
      { carrier := Set.ofPred fun g ↦
          fn.comp (φ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn
        one_mem' := MonoidHom.ext fun _ ↦ by simp
        mul_mem' {g₁ g₂} hg₁ hg₂ := MonoidHom.ext fun v ↦ by
          have h₁ := DFunLike.congr_fun hg₁ (φ g₂ v)
          have h₂ := DFunLike.congr_fun hg₂ v
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, MulAut.mul_apply,
            MulAut.conj_apply] at h₁ h₂ ⊢
          rw [h₁, h₂]
          group
        inv_mem' {g} hg := MonoidHom.ext fun v ↦ by
          have h := DFunLike.congr_fun hg ((φ g)⁻¹ v)
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.apply_inv_self,
            MulAut.conj_apply] at h ⊢
          rw [map_inv φ, h, map_inv fg]
          group }
    suffices hTop : S = ⊤ from fun g ↦ show g ∈ S from hTop.symm ▸ Subgroup.mem_top g
    rw [eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, r, rfl⟩
    refine MonoidHom.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective v
    change fn (φ (IndexedSteinbergGroup.gen hij r) (Multiplicative.ofAdd w)) =
      MulAut.conj (fg (IndexedSteinbergGroup.gen hij r)) (fn (Multiplicative.ofAdd w))
    refine Finsupp.induction w (by simp) fun k m _ _ _ ih ↦ ?_
    rw [ofAdd_add, map_mul, map_mul, map_mul, map_mul, ih]
    congr 1
    rw [steinberg_gen_single hij r k m]
    split_ifs with hkj
    · subst hkj
      rw [ofAdd_add, map_mul, hFnSingle, hFnSingle, MulAut.conj_apply]
      have hm := hMaster hij r m (hpTau k m)
      calc
        tau k m * tau i (r • m) = tau i (r • m) * tau k m := (hTauComm k i m (r • m)).eq
        _ = ⁅fg (IndexedSteinbergGroup.gen hij r), tau k m⁆ * tau k m := by rw [hm]
        _ = fg (IndexedSteinbergGroup.gen hij r) * tau k m *
            (fg (IndexedSteinbergGroup.gen hij r))⁻¹ := by
          rw [commutatorElement_def]
          group
    · rw [hFnSingle, MulAut.conj_apply]
      have hNotJ : j ∉ (Finsupp.single k m).support := fun hj ↦
        hkj (Finset.mem_singleton.1 (Finsupp.support_single_subset hj)).symm
      rw [(hCommSupp hij r hNotJ (hpTau k m)).eq, mul_inv_cancel_right]
  have hpLift : p.comp (SemidirectProduct.lift fn fg hEquivSub) = MonoidHom.id G :=
    SemidirectProduct.hom_ext
      (by rw [MonoidHom.comp_assoc, SemidirectProduct.lift_comp_inl, hpFn, MonoidHom.id_comp])
      (by
        rw [MonoidHom.comp_assoc, SemidirectProduct.lift_comp_inr, MonoidHom.id_comp]
        exact MonoidHom.ext hpFg)
  exact ⟨SemidirectProduct.lift fn fg hEquivSub, hpLift, fun f' hf' ↦
    MonoidHom.eq_of_comp_eq_of_ker_le_center hp.ker_le_center (hf'.trans hpLift.symm)⟩

/-- The section `GL(A) ↪ Multiplicative (ℕ →₀ M) ⋊ GL(A)` induces an `IsHomologyLe 1` map on
classifying nerves (`\label{thm:qp-sdh-closed}`). -/
theorem homLe_gl_semidirect (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    IsHomologyLe 1 (nerveMap (SingleObj.mapHom _ _
      (SemidirectProduct.inr : StableGeneralLinearGroup A →*
        Multiplicative (ℕ →₀ M) ⋊[stabUnitAct A M] StableGeneralLinearGroup A))) := by
  let V := Multiplicative (ℕ →₀ M)
  let GLSt := StableGeneralLinearGroup A
  let GSt := V ⋊[steinbergModAct A M] SteinbergGroup A
  let GGL := V ⋊[stabUnitAct A M] GLSt
  have hPerfSt : Group.IsPerfect GSt := perfect_semidirect_steinberg A M
  let πGL : GSt →* GGL := SemidirectProduct.map (MonoidHom.id V)
    (SteinbergGroup.toStableGL A) (fun g ↦ by
      ext v
      simp [steinbergModAct, elemSubgroupAct, SteinbergGroup.coe_toElementarySubgroup])
  have hInlComm (v : V) : SemidirectProduct.inl v ∈ commutator GGL := by
    have hTop : (⊤ : Subgroup GSt).map πGL ≤ commutator GGL := by
      rw [← hPerfSt.1]
      exact map_comm_le πGL
    exact hTop ⟨SemidirectProduct.inl v, Subgroup.mem_top _, SemidirectProduct.map_inl _ _ _ v⟩
  refine homLe_one_nerve SemidirectProduct.inr ⟨fun a₁ a₂ ha ↦ ?_, fun y ↦ ?_⟩
  · have hLeft : Group.Abelianization.map (SemidirectProduct.rightHom : GGL →* GLSt)
        (Group.Abelianization.map SemidirectProduct.inr a₁) =
        Group.Abelianization.map (SemidirectProduct.rightHom : GGL →* GLSt)
          (Group.Abelianization.map SemidirectProduct.inr a₂) := congrArg _ ha
    simpa only [Group.Abelianization.map_map_apply, SemidirectProduct.rightHom_comp_inr,
      Group.Abelianization.map_id, MonoidHom.id_apply] using hLeft
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨Group.Abelianization.of x.right, ?_⟩
    change Group.Abelianization.map SemidirectProduct.inr (Group.Abelianization.of x.right) =
      Group.Abelianization.of x
    rw [Group.Abelianization.map_of]
    conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
    rw [map_mul]
    have hInlOne :
        (Group.Abelianization.of (SemidirectProduct.inl x.left) : Group.Abelianization GGL) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (hInlComm x.left)
    rw [hInlOne, one_mul]

/-- The section `E(A) ↪ Multiplicative (ℕ →₀ M) ⋊ E(A)` induces an `IsHomologyLe 2` map on
classifying nerves (`\label{thm:qp-sdh-closed}`). -/
theorem homLe_elem_semidirect (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    IsHomologyLe 2 (nerveMap (SingleObj.mapHom _ _
      (SemidirectProduct.inr : StableGeneralLinearGroup.elementarySubgroup A →*
        Multiplicative (ℕ →₀ M) ⋊[elemSubgroupAct A M]
          StableGeneralLinearGroup.elementarySubgroup A))) := by
  let V := Multiplicative (ℕ →₀ M)
  let E := StableGeneralLinearGroup.elementarySubgroup A
  let GSt := V ⋊[steinbergModAct A M] SteinbergGroup A
  let GE := V ⋊[elemSubgroupAct A M] E
  let πV : GSt →* GE := SemidirectProduct.map (MonoidHom.id V)
    (SteinbergGroup.toElementarySubgroup A) (fun _ ↦ rfl)
  have hπSurj : Function.Surjective πV := fun ⟨v, e⟩ ↦ by
    obtain ⟨g, rfl⟩ := (SteinbergGroup.isCentralExtension_toElementarySubgroup A).surjective e
    exact ⟨⟨v, g⟩, rfl⟩
  have hπCent : πV.IsCentralExtension :=
    { surjective := hπSurj
      ker_le_center := fun ⟨v, g⟩ hker ↦ Subgroup.mem_center_iff.2 fun ⟨w, h⟩ ↦ by
        have hv : v = 1 := congrArg SemidirectProduct.left hker
        have hg : SteinbergGroup.toElementarySubgroup A g = 1 :=
          congrArg SemidirectProduct.right hker
        have hgCent : g ∈ Subgroup.center (SteinbergGroup A) :=
          (SteinbergGroup.isCentralExtension_toElementarySubgroup A).ker_le_center hg
        subst hv
        have hActG : steinbergModAct A M g w = w := by
          change elemSubgroupAct A M (SteinbergGroup.toElementarySubgroup A g) w = w
          rw [hg, map_one, MulAut.one_apply]
        have hActH : steinbergModAct A M h 1 = 1 := map_one _
        rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def]
        exact SemidirectProduct.ext (by simp [hActH, hActG]) (Subgroup.mem_center_iff.1 hgCent h) }
  have hClosedGSt : IsCentrallyClosed GSt := closed_semidirect_steinberg A M
  have _ : Group.IsPerfect GSt := hClosedGSt.1
  have hUceπ : πV.IsUniversalCentralExtension.{0} := uce_of_uce_id hClosedGSt.2 hπCent
  have _ : Group.IsPerfect E := SteinbergGroup.isPerfect_elementarySubgroup A
  have _ : Group.IsPerfect GE := Group.IsPerfect.ofSurjective hπSurj
  have hSubAb {K : Type} [Group K] [Group.IsPerfect K] : Subsingleton (Group.Abelianization K) :=
    subsingleton_of_forall_eq 1 fun x ↦ by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
      exact (QuotientGroup.eq_one_iff k).mpr
        (Group.IsPerfect.commutator_eq_top (G := K) ▸ Subgroup.mem_top k)
  have _ : Subsingleton (Group.Abelianization E) := hSubAb
  have _ : Subsingleton (Group.Abelianization GE) := hSubAb
  refine homLe_singleObj SemidirectProduct.inr
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨1, Subsingleton.elim _ y⟩⟩ ?_
  have hComm : πV.comp SemidirectProduct.inr =
      (SemidirectProduct.inr : E →* GE).comp (SteinbergGroup.toElementarySubgroup A) :=
    MonoidHom.ext fun _ ↦ SemidirectProduct.ext rfl rfl
  let uE := uce_toElementarySubgroup A
  let τE := uE.schurTransgressionEquiv
  let τGE := hUceπ.schurTransgressionEquiv
  have hInrKerInj : Function.Injective (SemidirectProduct.inr : SteinbergGroup A →* GSt) :=
    SemidirectProduct.inr_injective
  have hInrKerSurj : ∀ z : ↥πV.ker, ∃ k : ↥(SteinbergGroup.toElementarySubgroup A).ker,
      (SemidirectProduct.inr : SteinbergGroup A →* GSt) k.1 = z.1 := fun ⟨⟨v, g⟩, hz⟩ ↦ by
    have hv : v = 1 := congrArg SemidirectProduct.left hz
    have hg : SteinbergGroup.toElementarySubgroup A g = 1 := congrArg SemidirectProduct.right hz
    subst hv
    exact ⟨⟨g, hg⟩, rfl⟩
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · apply Multiplicative.ofAdd.injective
    apply τE.injective
    apply Subtype.ext
    apply hInrKerInj
    have hNat₁ := MonoidHom.IsCentralExtension.map_schurTransgression_of_comp_eq
      uE.isCentralExtension hπCent hComm (Multiplicative.ofAdd x₁)
    have hNat₂ := MonoidHom.IsCentralExtension.map_schurTransgression_of_comp_eq
      uE.isCentralExtension hπCent hComm (Multiplicative.ofAdd x₂)
    rw [MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv_apply,
      MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv_apply,
      hNat₁, hNat₂, toAdd_ofAdd, toAdd_ofAdd, hx]
  · obtain ⟨k, hk⟩ := hInrKerSurj (τGE (Multiplicative.ofAdd y))
    let x := Multiplicative.toAdd (τE.symm k)
    refine ⟨x, ?_⟩
    apply Multiplicative.ofAdd.injective
    apply τGE.injective
    apply Subtype.ext
    have hNat := MonoidHom.IsCentralExtension.map_schurTransgression_of_comp_eq
      uE.isCentralExtension hπCent hComm (Multiplicative.ofAdd x)
    rw [toAdd_ofAdd] at hNat
    have hxEq : uE.isCentralExtension.schurTransgression (Multiplicative.ofAdd x) = k := by
      rw [← MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv_apply]
      change τE (Multiplicative.ofAdd (Multiplicative.toAdd (τE.symm k))) = k
      simp
    rw [MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv_apply]
    have hSubCent : hUceπ.isCentralExtension = hπCent := Subsingleton.elim _ _
    rw [hSubCent, ← hNat, hxEq]
    exact hk

/-- Ground realization over `ℤ` exercising `intModObj`, `IsHomologyLe`, `matStabAdd`,
`stabUnitAct`, `elemSubgroupAct`, and `steinbergModAct` (`\label{prop:qp-sdh-ground}`). -/
theorem ground_semidirect_hom :
    IsIso (𝟙 intModObj) ∧ matStabAdd ℤ (1 : Matrix (Fin 1) (Fin 1) ℤ) = AddMonoidHom.id (ℕ →₀ ℤ) ∧
      IsCentrallyClosed (Multiplicative (ℕ →₀ ℤ) ⋊[steinbergModAct ℤ ℤ] SteinbergGroup ℤ) ∧
      IsHomologyLe 1 (nerveMap (SingleObj.mapHom _ _
        (SemidirectProduct.inr : StableGeneralLinearGroup ℤ →*
          Multiplicative (ℕ →₀ ℤ) ⋊[stabUnitAct ℤ ℤ] StableGeneralLinearGroup ℤ))) ∧
      IsHomologyLe 2 (nerveMap (SingleObj.mapHom _ _
        (SemidirectProduct.inr : StableGeneralLinearGroup.elementarySubgroup ℤ →*
          Multiplicative (ℕ →₀ ℤ) ⋊[elemSubgroupAct ℤ ℤ]
            StableGeneralLinearGroup.elementarySubgroup ℤ))) :=
  ⟨inferInstance, matStab_one 1, closed_semidirect_steinberg ℤ ℤ,
    homLe_gl_semidirect ℤ ℤ, homLe_elem_semidirect ℤ ℤ⟩
end PaperLib.Algebra.KTheory.QuillenPlus.SemidirectHomology

end
