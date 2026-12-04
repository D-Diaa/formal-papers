module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Homotopy.Contractible
import PaperLib.CategoryTheory.HigherToposAlgebra.ColimitMappingSpace
import PaperLib.CategoryTheory.HigherToposAlgebra.FiberHomotopy
import PaperLib.CategoryTheory.HigherToposAlgebra.FilteredFiber
import PaperLib.CategoryTheory.HigherToposAlgebra.JoinAssoc
import PaperLib.CategoryTheory.HigherToposAlgebra.MappingSpaceBridge
import PaperLib.CategoryTheory.HigherToposAlgebra.MilnorContractible
import PaperLib.CategoryTheory.HigherToposAlgebra.OrdinalTower
import PaperLib.CategoryTheory.HigherToposAlgebra.PresentableSlice
import PaperLib.CategoryTheory.HigherToposAlgebra.PullbackSlice
import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Adjoint Functor Theorem for Presentable $\infty$-Categories

This module proves the core existence theorem behind Lurie's Adjoint Functor Theorem
(HTT Corollary 5.5.2.9): if `C` is a presentable $\infty$-category, `D` is a locally small
quasicategory, `F : C ⟶ D` preserves small colimits, and `y : D _⦋0⦌`, then the pullback slice
`E := C ×_D D_{/y}` admits a terminal vertex
(`SSet.exists_terminalVertex_pullback_slice_of_isPresentable`).

## Main declarations

* `SSet.exists_terminalVertex_pullback_slice_of_isPresentable`: every colimit-preserving map
  `F : C ⟶ D` from a presentable quasicategory `C` to a locally small quasicategory `D` has a
  terminal vertex in the pullback slice `C ×_D D_{/y}` for every `y : D _⦋0⦌`.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory Opposite Simplicial HomotopicalAlgebra MorphismProperty
open CategoryTheory.MonoidalClosed
open scoped SSet.modelCategoryQuillen

namespace SSet

section TransfiniteTower

private noncomputable instance uliftPreservesColimits :
    PreservesColimitsOfSize.{u, u} (SSet.uliftFunctor.{u + 1, u}) := by
  unfold SSet.uliftFunctor
  infer_instance

private noncomputable instance uliftPreservesColimitsZero :
    PreservesColimitsOfSize.{0, 0} (SSet.uliftFunctor.{u + 1, u}) := by
  unfold SSet.uliftFunctor
  infer_instance

private lemma fiber_ι_comp {P B : SSet.{v}} (q : P ⟶ B) (x : B _⦋0⦌) :
    (fiber q x).ι ≫ q = const x := by
  rw [← range_le_fiber_iff]
  rintro _ _ ⟨z, rfl⟩
  exact z.2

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

private lemma pullback_fst_leftFibration {A B C : SSet.{v}} (f : A ⟶ C) (g : B ⟶ C)
    [LeftFibration g] : LeftFibration (Limits.pullback.fst f g) :=
  ⟨leftFibrations.of_isPullback (IsPullback.of_hasPullback f g).flip (mem_leftFibrations g)⟩

private lemma nullhomotopic_of_factors_join {A P K : SSet.{v}} (f : A ⟶ P) (g : A ⟶ join K Δ[0])
    (h : join K Δ[0] ⟶ P) (hfg : g ≫ h = f) :
    (toTop.map f).hom.Nullhomotopic := by
  have : ContractibleSpace |join K Δ[0]| := contractibleSpace_toTop_join_stdSimplex_zero K
  have h1 : (ContinuousMap.id |join K Δ[0]|).Nullhomotopic :=
    id_nullhomotopic |join K Δ[0]|
  have h2 : ((toTop.map h).hom.comp (ContinuousMap.id |join K Δ[0]|)).Nullhomotopic :=
    h1.comp_right (toTop.map h).hom
  have h3 : (((toTop.map h).hom.comp (ContinuousMap.id |join K Δ[0]|)).comp
      (toTop.map g).hom).Nullhomotopic :=
    h2.comp_left (toTop.map g).hom
  have heq : ((toTop.map h).hom.comp (ContinuousMap.id |join K Δ[0]|)).comp (toTop.map g).hom =
      (toTop.map f).hom := by
    rw [← hfg, CategoryTheory.Functor.map_comp]; ext x; rfl
  rwa [heq] at h3

private lemma nullhomotopic_of_homotopy {A P : SSet.{v}} {f g : A ⟶ P}
    (H : Homotopy f g) (hg : (toTop.map g).hom.Nullhomotopic) :
    (toTop.map f).hom.Nullhomotopic := by
  obtain ⟨c, ⟨Hc⟩⟩ := hg
  exact ⟨c, ⟨H.toTop.trans Hc⟩⟩

private def homotopy_whiskerLeft {X Y Z : SSet.{v}} (a : X ⟶ Y) {f g : Y ⟶ Z}
    (H : Homotopy f g) : Homotopy (a ≫ f) (a ≫ g) :=
  Homotopy.mk' ((a ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀])
    (by rw [ι₁_comp_assoc, H.h₁])

private def homotopy_whiskerRight {X Y Z : SSet.{v}} {f g : X ⟶ Y} (H : Homotopy f g)
    (b : Y ⟶ Z) : Homotopy (f ≫ b) (g ≫ b) :=
  Homotopy.mk' (H.h ≫ b)
    (by rw [← Category.assoc, H.h₀])
    (by rw [← Category.assoc, H.h₁])

private lemma π₀_mk_eqToIso_conj {X₁ X₂ Y₁ Y₂ : SSet.{v}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : X₁ ⟶ Y₁) (c : π₀ ((ihom X₂).obj Y₂))
    (h : HEq (π₀.mk ((ihomObj₀Equiv X₁ Y₁).symm f)) c) :
    π₀.mk ((ihomObj₀Equiv X₂ Y₂).symm ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom)) = c := by
  subst hX hY; cases h; simp

private abbrev KillingIdx (E : SSet.{u + 1}) (E_S : Set (E _⦋0⦌)) (x : E _⦋0⦌) : Type (u + 1) :=
  Σ (e : E_S) (M : FinSSetModel),
    π₀ ((ihom (uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u}))).obj
      (E.leftMappingSpace e.1 x : SSet.{u + 1}))

private lemma small_killingIdx {C D : SSet.{u + 1}}
    [Quasicategory C] [Quasicategory D] [IsLocallySmall.{u} C] [IsLocallySmall.{u} D]
    (F : C ⟶ D) (y : D _⦋0⦌)
    (E_S : Set ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌)) [Small.{u} E_S]
    (x : (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌) :
    Small.{u} (KillingIdx (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) E_S x) := by
  have hinner : ∀ (e : E_S) (M : FinSSetModel),
      Small.{u} (π₀ ((ihom (uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u}))).obj
        ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))).leftMappingSpace e.1 x :
          SSet.{u + 1}))) := fun e M ↦ by
    have : M.1.toSSet.Finite := M.2
    have : (M.toSSetU.{u}).Finite := finite_uliftFunctor_obj
    have : (uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u})).Finite := finite_uliftFunctor_obj
    exact small_π₀_ihom_leftMappingSpace_pullback_slice F y e.1 x _
  have hmid : ∀ e : E_S, Small.{u} (Σ M : FinSSetModel,
      π₀ ((ihom (uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u}))).obj
        ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))).leftMappingSpace e.1 x :
          SSet.{u + 1}))) := fun e ↦ by
    have := hinner e; infer_instance
  dsimp only [KillingIdx]
  infer_instance

private noncomputable def killingJ {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) : Type u :=
  let _ := hSmall x; Shrink.{u} (KillingIdx E E_S x)

private noncomputable def killingUnJ {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) :
    killingJ hSmall x ≃ KillingIdx E E_S x :=
  let _ := hSmall x; (equivShrink.{u} (KillingIdx E E_S x)).symm

private noncomputable def killingRepMap {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) (j : killingJ hSmall x) :
    uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall x j).2.1.toSSetU.{u}) ⟶
      (E.leftMappingSpace (killingUnJ hSmall x j).1.1 x : SSet.{u + 1}) :=
  (π₀_mk_ihomObj₀Equiv_symm_surjective _ _ (killingUnJ hSmall x j).2.2).choose

private lemma killingRepMap_spec {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) (j : killingJ hSmall x) :
    π₀.mk ((ihomObj₀Equiv _ _).symm (killingRepMap hSmall x j)) = (killingUnJ hSmall x j).2.2 :=
  (π₀_mk_ihomObj₀Equiv_symm_surjective _ _ (killingUnJ hSmall x j).2.2).choose_spec

private noncomputable def killingRepJoin {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) (j : killingJ hSmall x) :
    join Δ[0] (uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall x j).2.1.toSSetU.{u})) ⟶ E :=
  (coslice.homEquiv (killingRepMap hSmall x j ≫
    (leftMappingSpace.fiberCosliceIso _ x).hom ≫
    (fiber (coslice.π (const (killingUnJ hSmall x j).1.1 : Δ[0] ⟶ E)) x).ι)).1

private lemma killingRepJoin_inl {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) (j : killingJ hSmall x) :
    join.inl Δ[0] _ ≫ killingRepJoin hSmall x j = const (killingUnJ hSmall x j).1.1 :=
  (coslice.homEquiv _).2

private lemma killingRepJoin_inr {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (x : E _⦋0⦌) (j : killingJ hSmall x) :
    join.inr Δ[0] _ ≫ killingRepJoin hSmall x j = const x := by
  dsimp only [killingRepJoin]
  rw [← coslice.comp_π, Category.assoc, Category.assoc, fiber_ι_comp, comp_const, comp_const]

/-- Output of a single successor killing step in the transfinite tower. -/
private structure KillingStepResult {E : SSet.{u + 1}} {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (κ : Cardinal.{u})
    (γ δ : Ordinal.{u}) (hγ : γ < κ.ord) (hδγ : δ < γ)
    (f : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E) where
  ext : uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ E
  compat : uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) ≫
    ext = f
  kill :
    let vδ_u : (ordSub κ γ : SSet.{u}) _⦋0⦌ := ordSubVertex κ δ γ (hδγ.trans hγ) hδγ
    let vδ_u1 : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) _⦋0⦌ := ULift.up vδ_u
    let xδ : E _⦋0⦌ := f.app (op ⦋0⦌) vδ_u1
    ∀ j : killingJ hSmall xδ,
      let M_u1 := uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})
      let e := (killingUnJ hSmall xδ j).1.1
      ∃ H : join M_u1 Δ[0] ⟶ Limits.pullback ext (coslice.π (const e : Δ[0] ⟶ E)),
        join.inl M_u1 Δ[0] ≫ H = Limits.pullback.lift
          (const vδ_u1 ≫
            uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))))
          (killingRepMap hSmall xδ j ≫ (leftMappingSpace.fiberCosliceIso e xδ).hom ≫
            (fiber (coslice.π (const e : Δ[0] ⟶ E)) xδ).ι)
          (by
            rw [Category.assoc, Category.assoc, Category.assoc, fiber_ι_comp, comp_const,
              comp_const, compat, const_comp])

private noncomputable def killingStepData {E : SSet.{u + 1}}
    (hColimE : HasSmallColimits E) {E_S : Set (E _⦋0⦌)}
    (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x)) (κ : Cardinal.{u})
    (γ δ : Ordinal.{u}) (hγ : γ < κ.ord) (hδγ : δ < γ)
    (f : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E) :
    KillingStepResult hSmall κ γ δ hγ hδγ f := by
  let vδ_u : (ordSub κ γ : SSet.{u}) _⦋0⦌ := ordSubVertex κ δ γ (hδγ.trans hγ) hδγ
  let vδ_u1 : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) _⦋0⦌ := ULift.up vδ_u
  let xδ : E _⦋0⦌ := f.app (op ⦋0⦌) vδ_u1
  let Aγ : SSet.{u} := ∐ (fun j : killingJ hSmall xδ ↦ (killingUnJ hSmall xδ j).2.1.toSSetU.{u})
  let Bγ : SSet.{u} :=
    ∐ (fun j : killingJ hSmall xδ ↦ join Δ[0] ((killingUnJ hSmall xδ j).2.1.toSSetU.{u}))
  let gγ : Aγ ⟶ (ordSub κ γ : SSet.{u}) := Limits.Sigma.desc fun _ ↦ const vδ_u
  let iγ : Aγ ⟶ Bγ :=
    Limits.Sigma.map fun j ↦ join.inr Δ[0] ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})
  let Zγ : SSet.{u} := Limits.pushout gγ iγ
  let hcopA := isColimitOfPreserves (uliftFunctor.{u + 1, u})
    (Limits.coproductIsCoproduct fun j : killingJ hSmall xδ ↦
      (killingUnJ hSmall xδ j).2.1.toSSetU.{u})
  let hcopB := isColimitOfPreserves (uliftFunctor.{u + 1, u})
    (Limits.coproductIsCoproduct fun j : killingJ hSmall xδ ↦
      join Δ[0] ((killingUnJ hSmall xδ j).2.1.toSSetU.{u}))
  let hpoZ := (IsPushout.of_hasPushout gγ iγ).map (uliftFunctor.{u + 1, u})
  let cB : Cocone ((Discrete.functor fun j : killingJ hSmall xδ ↦
      join Δ[0] ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})) ⋙ uliftFunctor.{u + 1, u}) :=
    { pt := E
      ι :=
        { app := fun ⟨j⟩ ↦
            (uliftLeftConeIso ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})).hom ≫
              killingRepJoin hSmall xδ j
          naturality := fun ⟨j⟩ ⟨k⟩ φ ↦ by
            cases Discrete.eq_of_hom φ; simp } }
  let αB : uliftFunctor.{u + 1, u}.obj Bγ ⟶ E := hcopB.desc cB
  have hαB_ι (j : killingJ hSmall xδ) :
      uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι _ j) ≫ αB =
        (uliftLeftConeIso ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})).hom ≫
          killingRepJoin hSmall xδ j :=
    hcopB.fac cB ⟨j⟩
  have hglue : uliftFunctor.{u + 1, u}.map gγ ≫ f = uliftFunctor.{u + 1, u}.map iγ ≫ αB := by
    refine hcopA.hom_ext fun ⟨j⟩ ↦ ?_
    change uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι _ j) ≫
        uliftFunctor.{u + 1, u}.map gγ ≫ f =
      uliftFunctor.{u + 1, u}.map (Limits.Sigma.ι _ j) ≫
        uliftFunctor.{u + 1, u}.map iγ ≫ αB
    rw [← CategoryTheory.Functor.map_comp_assoc, Limits.colimit.ι_desc,
      ← CategoryTheory.Functor.map_comp_assoc, Limits.Sigma.ι_map,
      CategoryTheory.Functor.map_comp_assoc, hαB_ι,
      ← Category.assoc, uliftLeftConeIso_inr, killingRepJoin_inr]
    change uliftFunctor.{u + 1, u}.map (const vδ_u) ≫ f = const xδ
    have hcu : uliftFunctor.{u + 1, u}.map
        (const vδ_u : (killingUnJ hSmall xδ j).2.1.toSSetU.{u} ⟶ _) = const vδ_u1 := by
      ext ⟨m⟩ ⟨z⟩; rfl
    rw [hcu, const_comp]
  let Φγ : uliftFunctor.{u + 1, u}.obj Zγ ⟶ E := hpoZ.desc f αB hglue
  have hΦ_inl : uliftFunctor.{u + 1, u}.map (Limits.pushout.inl gγ iγ) ≫ Φγ = f :=
    hpoZ.inl_desc f αB hglue
  have hΦ_inr : uliftFunctor.{u + 1, u}.map (Limits.pushout.inr gγ iγ) ≫ Φγ = αB :=
    hpoZ.inr_desc f αB hglue
  let cγ := ((hasColimit_iff Φγ).1 ((hasSmallColimits_iff E).1 hColimE Zγ Φγ)).choose
  let Wγ : join (uliftFunctor.{u + 1, u}.obj Zγ) Δ[0] ⟶ E := (coslice.objEquiv cγ).1
  have hW_inl : join.inl (uliftFunctor.{u + 1, u}.obj Zγ) Δ[0] ≫ Wγ = Φγ :=
    (coslice.objEquiv cγ).2
  let uγ : join (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) Δ[0] ⟶ E :=
    join.map (uliftFunctor.{u + 1, u}.map (Limits.pushout.inl gγ iγ)) (𝟙 Δ[0]) ≫ Wγ
  let f' : uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ E :=
    (uliftOrdSubSuccIso κ γ hγ).hom ≫ uγ
  have hf'_ext :
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) ≫ f' =
        f := by
    dsimp only [f', uγ]
    rw [← uliftOrdSubSuccIso_inl κ γ hγ, Category.assoc, Iso.inv_hom_id_assoc,
      join.inl_map_assoc, hW_inl, hΦ_inl]
  refine ⟨f', hf'_ext, fun j ↦ ?_⟩
  let M_u := (killingUnJ hSmall xδ j).2.1.toSSetU.{u}
  let M_u1 := uliftFunctor.{u + 1, u}.obj M_u
  let e := (killingUnJ hSmall xδ j).1.1
  let H₁ : join M_u1 Δ[0] ⟶ uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) :=
    join.map (const vδ_u1) (𝟙 Δ[0]) ≫ (uliftOrdSubSuccIso κ γ hγ).inv
  have hH₁_inl : join.inl M_u1 Δ[0] ≫ H₁ =
      const vδ_u1 ≫
        uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) := by
    dsimp only [H₁]
    rw [join.inl_map_assoc, uliftOrdSubSuccIso_inl κ γ hγ]
  let β' : join (join Δ[0] M_u1) Δ[0] ⟶ E :=
    join.map ((uliftLeftConeIso M_u).inv ≫
      uliftFunctor.{u + 1, u}.map
        (Limits.Sigma.ι (fun k : killingJ hSmall xδ ↦
          join Δ[0] ((killingUnJ hSmall xδ k).2.1.toSSetU.{u})) j ≫
          Limits.pushout.inr gγ iγ)) (𝟙 Δ[0]) ≫ Wγ
  let β : join Δ[0] (join M_u1 Δ[0]) ⟶ E := (join.assocIso Δ[0] M_u1 Δ[0]).inv ≫ β'
  have hβ_in : join.inl (join Δ[0] M_u1) Δ[0] ≫ β' = killingRepJoin hSmall xδ j := by
    dsimp only [β']
    rw [join.inl_map_assoc, hW_inl, CategoryTheory.Functor.map_comp, Category.assoc,
      Category.assoc, hΦ_inr, hαB_ι, Iso.inv_hom_id_assoc]
  have hβ_inl : join.inl Δ[0] (join M_u1 Δ[0]) ≫ β = const e := by
    dsimp only [β]
    rw [← join.inl_inl_assocIso_hom Δ[0] M_u1 Δ[0], Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hβ_in, killingRepJoin_inl]
  have hβ_inr : join.inr Δ[0] (join M_u1 Δ[0]) ≫ β = H₁ ≫ f' := by
    dsimp only [β, β', H₁, f', uγ]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← join.map_inr_id_assocIso_hom_assoc Δ[0] M_u1 Δ[0],
      Iso.hom_inv_id_assoc, ← join.map_comp_assoc, Category.id_comp, ← join.map_comp_assoc,
      Category.id_comp]
    congr 2
    have hcu : (const vδ_u1 : M_u1 ⟶ _) =
        uliftFunctor.{u + 1, u}.map (const vδ_u) := by ext ⟨m⟩ ⟨z⟩; rfl
    rw [← uliftLeftConeIso_inr M_u, Category.assoc, Iso.hom_inv_id_assoc,
      ← CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← Limits.Sigma.ι_map (fun k ↦ join.inr Δ[0] ((killingUnJ hSmall xδ k).2.1.toSSetU.{u})) j,
      Category.assoc, ← Limits.pushout.condition, ← Category.assoc]
    have hgι : Limits.Sigma.ι (fun k : killingJ hSmall xδ ↦
        (killingUnJ hSmall xδ k).2.1.toSSetU.{u}) j ≫ gγ = const vδ_u :=
      Limits.colimit.ι_desc _ _
    rw [hgι, CategoryTheory.Functor.map_comp, hcu]
  let H₂ : join M_u1 Δ[0] ⟶ coslice (const e : Δ[0] ⟶ E) :=
    coslice.homEquiv.symm ⟨β, hβ_inl⟩
  have hH₂_π : H₂ ≫ coslice.π (const e : Δ[0] ⟶ E) = H₁ ≫ f' := by
    rw [coslice.comp_π, Equiv.apply_symm_apply]; exact hβ_inr
  have hH₂_inl : join.inl M_u1 Δ[0] ≫ H₂ =
      killingRepMap hSmall xδ j ≫ (leftMappingSpace.fiberCosliceIso e xδ).hom ≫
        (fiber (coslice.π (const e : Δ[0] ⟶ E)) xδ).ι := by
    apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]
    dsimp only [β]
    rw [join.map_id_inl_assocIso_inv_assoc, hβ_in]
    rfl
  refine ⟨Limits.pullback.lift H₁ H₂ hH₂_π.symm, Limits.pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, hH₁_inl]
  · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd, hH₂_inl]

private lemma fiberCoslice_eqToHom {E : SSet.{u + 1}} (x : E _⦋0⦌) {e₁ e₂ : E _⦋0⦌} (h : e₁ = e₂) :
    (eqToHom (by rw [h]) : (E.leftMappingSpace e₁ x : SSet.{u + 1}) ⟶
      (E.leftMappingSpace e₂ x : SSet.{u + 1})) ≫
      (leftMappingSpace.fiberCosliceIso e₂ x).hom ≫
      (fiber (coslice.π (const e₂ : Δ[0] ⟶ E)) x).ι =
    (leftMappingSpace.fiberCosliceIso e₁ x).hom ≫
      (fiber (coslice.π (const e₁ : Δ[0] ⟶ E)) x).ι ≫
      eqToHom (by rw [h]) := by
  subst h; simp

private lemma fiberCoslice_eqToHom_π {E : SSet.{u + 1}} (x : E _⦋0⦌) {e₁ e₂ : E _⦋0⦌}
    (h : e₁ = e₂) :
    (fiber (coslice.π (const e₁ : Δ[0] ⟶ E)) x).ι ≫
      eqToHom (by rw [h]) ≫ coslice.π (const e₂ : Δ[0] ⟶ E) = const x := by
  subst h; rw [eqToHom_refl, Category.id_comp, fiber_ι_comp]

private lemma killingTower_nullhomotopic {E : SSet.{u + 1}} [Quasicategory E]
    {E_S : Set (E _⦋0⦌)} (hSmall : ∀ x, Small.{u} (KillingIdx E E_S x))
    (κ : Cardinal.{u}) (hlim_ord : Order.IsSuccLimit κ.ord)
    (F_ord : ∀ (α : Ordinal.{u}), α ≤ κ.ord →
      (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E))
    (X : uliftFunctor.{u + 1, u}.obj (OrdNerve κ) ⟶ E)
    (hX_compat : ∀ (α : Ordinal.{u}) (hα : α ≤ κ.ord),
      uliftFunctor.{u + 1, u}.map (ordSub κ α).ι ≫ X = F_ord α hα)
    {e : E _⦋0⦌} (he : e ∈ E_S)
    (hkill_at : ∀ (δ : Ordinal.{u}) (hδ : δ < κ.ord),
      let γ := Order.succ δ
      have hγ : γ < κ.ord := hlim_ord.succ_lt hδ
      let vδ_u : (ordSub κ γ : SSet.{u}) _⦋0⦌ := ordSubVertex κ δ γ hδ (Order.lt_succ δ)
      let vδ_u1 : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) _⦋0⦌ := ULift.up vδ_u
      let xδ : E _⦋0⦌ := (F_ord γ hγ.le).app (op ⦋0⦌) vδ_u1
      ∀ (j : killingJ hSmall xδ) (hje : (killingUnJ hSmall xδ j).1.1 = e),
        let M_u1 := uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})
        ∃ H : join M_u1 Δ[0] ⟶ Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E)),
          join.inl M_u1 Δ[0] ≫ H = Limits.pullback.lift
            (const vδ_u1 ≫ uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι)
            (killingRepMap hSmall xδ j ≫
              (leftMappingSpace.fiberCosliceIso (killingUnJ hSmall xδ j).1.1 xδ).hom ≫
              (fiber (coslice.π (const (killingUnJ hSmall xδ j).1.1 : Δ[0] ⟶ E)) xδ).ι ≫
              eqToHom (by rw [hje]))
            (by
              rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                fiberCoslice_eqToHom_π xδ hje, comp_const, comp_const,
                hX_compat γ hγ.le, const_comp]))
    (hP_ne : Nonempty |Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E))|)
    (A : (Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E))).Subcomplex)
    [hAfin : (A : SSet.{u + 1}).Finite] :
    (toTop.map A.ι).hom.Nullhomotopic := by
  let P := Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E))
  let qP : P ⟶ uliftFunctor.{u + 1, u}.obj (OrdNerve κ) :=
    Limits.pullback.fst X (coslice.π (const e : Δ[0] ⟶ E))
  have : LeftFibration (coslice.π (const e : Δ[0] ⟶ E)) := leftFibration_coslice_π (const e)
  by_cases hA_empty : IsEmpty ((A : SSet.{u + 1}) _⦋0⦌)
  · have hA_top_empty : IsEmpty |A| := ⟨fun a ↦ by
      obtain ⟨σ, _, _⟩ := exists_toTopObjMk_nonDegenerate (A : SSet.{u + 1}) a
      exact hA_empty.elim
        ((A : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋σ.dim⦌ 0).op σ.simplex)⟩
    refine ⟨hP_ne.some, ⟨⟨⟨fun p ↦ hA_top_empty.elim p.2, by
      have : IsEmpty (unitInterval × |A|) := ⟨fun p ↦ hA_top_empty.elim p.2⟩
      exact continuous_of_discreteTopology⟩,
      fun a ↦ hA_top_empty.elim a, fun a ↦ hA_top_empty.elim a⟩⟩⟩
  · have hA_ne : Nonempty ((A : SSet.{u + 1}) _⦋0⦌) := not_isEmpty_iff.1 hA_empty
    have hfin0 : _root_.Finite ((A : SSet.{u + 1}) _⦋0⦌) := inferInstance
    let _ : Fintype ((A : SSet.{u + 1}) _⦋0⦌) := Fintype.ofFinite _
    let φA : (A : SSet.{u + 1}) _⦋0⦌ → κ.ord.ToType := fun a ↦
      nerveEquiv (((A.ι ≫ qP).app (op ⦋0⦌) a).down)
    let v_max : κ.ord.ToType :=
      (Finset.univ.image φA).max' (Finset.image_nonempty.2 Finset.univ_nonempty)
    let δ : Ordinal.{u} := v_max.toOrd.1
    have hδ : δ < κ.ord := v_max.toOrd.2
    let γ : Ordinal.{u} := Order.succ δ
    have hγ : γ < κ.ord := hlim_ord.succ_lt hδ
    have hA_le : ∀ (n : SimplexCategoryᵒᵖ) (a : (A : SSet.{u + 1}).obj n),
        (((A.ι ≫ qP).app n a).down) ∈ (ordSub κ γ).obj n := fun n a i ↦ by
      cases n using Opposite.rec with | _ n =>
      cases n using SimplexCategory.rec with | _ d =>
      let a₀ : (A : SSet.{u + 1}) _⦋0⦌ :=
        (A : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op a
      have hv_eq : (((A.ι ≫ qP).app (op ⦋d⦌) a).down).obj i = φA a₀ := by
        have hnat := congrArg (fun φ ↦ φ a)
          ((A.ι ≫ qP).naturality (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op)
        exact congrArg (fun u : ULift ((OrdNerve κ) _⦋0⦌) ↦ nerveEquiv u.down) hnat.symm
      rw [hv_eq]
      have hle : φA a₀ ≤ v_max :=
        Finset.le_max' (Finset.univ.image φA) (φA a₀)
          (Finset.mem_image_of_mem φA (Finset.mem_univ a₀))
      exact lt_of_le_of_lt (Ordinal.ToType.mk.symm.monotone hle) (Order.lt_succ δ)
    let a₁ : (A : SSet.{u + 1}) ⟶ uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) :=
      { app := fun n ↦ TypeCat.ofHom fun a ↦ ULift.up ⟨((A.ι ≫ qP).app n a).down, hA_le n a⟩
        naturality := fun _ _ f ↦ by
          ext a
          apply congrArg ULift.up
          apply Subtype.ext
          exact congrArg ULift.down (congrArg (fun φ ↦ φ a) ((A.ι ≫ qP).naturality f)) }
    have ha₁_ι : a₁ ≫ uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι = A.ι ≫ qP := by
      ext n a; rfl
    let Pγ := Limits.pullback (F_ord γ hγ.le) (coslice.π (const e : Δ[0] ⟶ E))
    let qγ : Pγ ⟶ uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) :=
      Limits.pullback.fst (F_ord γ hγ.le) (coslice.π (const e : Δ[0] ⟶ E))
    have : LeftFibration qγ := pullback_fst_leftFibration _ _
    let aγ : (A : SSet.{u + 1}) ⟶ Pγ :=
      Limits.pullback.lift a₁ (A.ι ≫ Limits.pullback.snd X (coslice.π (const e : Δ[0] ⟶ E))) (by
        rw [← hX_compat γ hγ.le, ← Category.assoc, ha₁_ι, Category.assoc, Category.assoc]
        exact congrArg (A.ι ≫ ·) (Limits.pullback.condition))
    let ιγ : Pγ ⟶ P :=
      Limits.pullback.map (F_ord γ hγ.le) (coslice.π (const e : Δ[0] ⟶ E)) X
        (coslice.π (const e : Δ[0] ⟶ E))
        (uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι) (𝟙 _) (𝟙 E)
        (by rw [Category.comp_id, hX_compat γ hγ.le]) (by simp)
    have haγ_ι : aγ ≫ ιγ = A.ι := Limits.pullback.hom_ext
      (by dsimp only [aγ, ιγ]; rw [Category.assoc, Limits.pullback.lift_fst,
            Limits.pullback.lift_fst_assoc, ha₁_ι])
      (by dsimp only [aγ, ιγ]; rw [Category.assoc, Limits.pullback.lift_snd,
            Category.comp_id, Limits.pullback.lift_snd])
    let vδ_u : (ordSub κ γ : SSet.{u}) _⦋0⦌ := ordSubVertex κ δ γ hδ (Order.lt_succ δ)
    let vδ : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) _⦋0⦌ := ULift.up vδ_u
    let xδ : E _⦋0⦌ := (F_ord γ hγ.le).app (op ⦋0⦌) vδ
    have hvδ_term : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})).IsTerminalVertex vδ :=
      isTerminalVertex_uliftOrdSubSucc κ δ hδ
    obtain ⟨r, _, ⟨H_ret⟩⟩ := exists_deformRetract_fiber_terminal_of_leftFibration qγ hvδ_term
    let eFib : (fiber qγ vδ : SSet.{u + 1}) ≅ (E.leftMappingSpace e xδ : SSet.{u + 1}) :=
      fiberPullbackFstIso (F_ord γ hγ.le) (coslice.π (const e : Δ[0] ⟶ E)) vδ ≪≫
        (leftMappingSpace.fiberCosliceIso e xδ).symm
    have heFib_inv : eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ =
        Limits.pullback.lift
          (const vδ ≫ uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι)
          ((leftMappingSpace.fiberCosliceIso e xδ).hom ≫
            (fiber (coslice.π (const e : Δ[0] ⟶ E)) xδ).ι)
          (by rw [Category.assoc, Category.assoc, fiber_ι_comp, comp_const,
                hX_compat γ hγ.le, const_comp]) := by
      refine Limits.pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst,
          Limits.pullback.lift_fst, ← Category.assoc (fiber qγ vδ).ι, fiber_ι_comp,
          ← Category.assoc, comp_const]
      · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd]
        dsimp only [ιγ, eFib]
        rw [Limits.pullback.lift_snd, Category.comp_id, Iso.trans_inv, Iso.symm_inv]
        dsimp only [fiberPullbackFstIso]
        rw [Category.assoc, Subcomplex.lift_ι_assoc, Limits.pullback.lift_snd]
    obtain ⟨M, ⟨eA⟩⟩ := exists_iso_finSSetModel (A : SSet.{u + 1})
    let g : uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u}) ⟶
        (E.leftMappingSpace e xδ : SSet.{u + 1}) :=
      eA.inv ≫ aγ ≫ r ≫ eFib.hom
    let j : killingJ hSmall xδ :=
      (killingUnJ hSmall xδ).symm ⟨⟨e, he⟩, M, π₀.mk ((ihomObj₀Equiv _ _).symm g)⟩
    have hj_eq : killingUnJ hSmall xδ j = ⟨⟨e, he⟩, M, π₀.mk ((ihomObj₀Equiv _ _).symm g)⟩ :=
      Equiv.apply_symm_apply _ _
    have hj_e : (killingUnJ hSmall xδ j).1.1 = e := by rw [hj_eq]
    have hj_M : (killingUnJ hSmall xδ j).2.1 = M := by rw [hj_eq]
    let eM : uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u}) ≅
        uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall xδ j).2.1.toSSetU.{u}) :=
      eqToIso (by rw [hj_M])
    let eL : (E.leftMappingSpace (killingUnJ hSmall xδ j).1.1 xδ : SSet.{u + 1}) ≅
        (E.leftMappingSpace e xδ : SSet.{u + 1}) :=
      eqToIso (by rw [hj_e])
    have hπ₀_eq : π₀.mk ((ihomObj₀Equiv _ _).symm g) =
        π₀.mk ((ihomObj₀Equiv _ _).symm (eM.hom ≫ killingRepMap hSmall xδ j ≫ eL.hom)) := by
      have hheq : HEq (π₀.mk ((ihomObj₀Equiv _ _).symm (killingRepMap hSmall xδ j)))
          (π₀.mk ((ihomObj₀Equiv _ _).symm g)) := by
        rw [killingRepMap_spec]
        have : ∀ w : KillingIdx E E_S xδ,
            w = ⟨⟨e, he⟩, M, π₀.mk ((ihomObj₀Equiv _ _).symm g)⟩ →
            HEq w.2.2 (π₀.mk ((ihomObj₀Equiv _ _).symm g)) := by
          rintro _ rfl; rfl
        exact this (killingUnJ hSmall xδ j) hj_eq
      exact (π₀_mk_eqToIso_conj (by rw [hj_M]) (by rw [hj_e])
        (killingRepMap hSmall xδ j) (π₀.mk ((ihomObj₀Equiv _ _).symm g)) hheq).symm
    obtain ⟨H_hom⟩ := (π₀_mk_ihomObj₀Equiv_symm_eq_iff g _).1 hπ₀_eq
    obtain ⟨H_kill, hH_kill⟩ := hkill_at δ hδ j hj_e
    have hH₁ : Homotopy A.ι (aγ ≫ r ≫ (fiber qγ vδ).ι ≫ ιγ) := by
      rw [← haγ_ι]
      simpa only [Category.id_comp, Category.assoc] using
        homotopy_whiskerLeft aγ (homotopy_whiskerRight H_ret ιγ)
    have hfact : aγ ≫ r ≫ (fiber qγ vδ).ι ≫ ιγ =
        eA.hom ≫ g ≫ eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ := by
      simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
    have hH₂ : Homotopy (eA.hom ≫ g ≫ eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ)
        (eA.hom ≫ (eM.hom ≫ killingRepMap hSmall xδ j ≫ eL.hom) ≫
          eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ) :=
      homotopy_whiskerLeft eA.hom (homotopy_whiskerRight H_hom (eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ))
    have hkill_eq :
        (eA.hom ≫ eM.hom ≫ join.inl _ Δ[0]) ≫ H_kill =
          eA.hom ≫ (eM.hom ≫ killingRepMap hSmall xδ j ≫ eL.hom) ≫
            eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ := by
      simp only [Category.assoc]
      congr 2
      have hr : killingRepMap hSmall xδ j ≫ eL.hom ≫ eFib.inv ≫ (fiber qγ vδ).ι ≫ ιγ =
          Limits.pullback.lift
            (const vδ ≫ uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι)
            (killingRepMap hSmall xδ j ≫
              (leftMappingSpace.fiberCosliceIso (killingUnJ hSmall xδ j).1.1 xδ).hom ≫
              (fiber (coslice.π (const (killingUnJ hSmall xδ j).1.1 : Δ[0] ⟶ E)) xδ).ι ≫
              eqToHom (by rw [hj_e]))
            (by
              rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                fiberCoslice_eqToHom_π xδ hj_e, comp_const, comp_const,
                hX_compat γ hγ.le, const_comp]) := by
        rw [heFib_inv]
        refine Limits.pullback.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
            ← Category.assoc, ← Category.assoc, comp_const]
        · rw [Category.assoc, Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
          dsimp only [eL]
          rw [eqToIso.hom, fiberCoslice_eqToHom xδ hj_e]
      exact hH_kill.trans hr.symm
    refine nullhomotopic_of_homotopy hH₁ ?_
    rw [hfact]
    exact nullhomotopic_of_homotopy hH₂
      (nullhomotopic_of_factors_join _ (eA.hom ≫ eM.hom ≫ join.inl _ Δ[0]) H_kill hkill_eq)

private lemma exists_killing_tower {C D : SSet.{u + 1}}
    [Quasicategory C] [Quasicategory D] [IsLocallySmall.{u} C] [IsLocallySmall.{u} D]
    (hColimC : HasSmallColimits C) (F : C ⟶ D) (hF : PreservesSmallColimits F) (y : D _⦋0⦌)
    (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (E_S : Set ((Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌)) [Small.{u} E_S] :
    ∃ X : uliftFunctor.{u + 1, u}.obj (OrdNerve κ) ⟶
        Limits.pullback F (slice.π (const y : Δ[0] ⟶ D)),
      ∀ e ∈ E_S, WeakEquivalence (stdSimplex.isTerminalObj₀.from
        (Limits.pullback X
          (coslice.π (const e : Δ[0] ⟶ Limits.pullback F (slice.π (const y : Δ[0] ⟶ D)))))) := by
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  have : Quasicategory E := quasicategory_pullback_slice F y
  have hColimE : HasSmallColimits E :=
    (hasSmallColimits_and_preserves_pullback_slice hColimC F hF y).1
  have hlim_ord : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have hSmall : ∀ x : E _⦋0⦌, Small.{u} (KillingIdx E E_S x) :=
    small_killingIdx F y E_S
  let step (γ : Ordinal.{u}) (hγ : γ < κ.ord)
      (f : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E) :
      uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ E := by
    classical
    exact if h : ∃ δ : Ordinal.{u}, γ = Order.succ δ then
      (killingStepData hColimE hSmall κ γ h.choose hγ
        (lt_of_lt_of_eq (Order.lt_succ h.choose) h.choose_spec.symm) f).ext
    else
      let c := ((hasColimit_iff f).1 ((hasSmallColimits_iff E).1 hColimE _ f)).choose
      (uliftOrdSubSuccIso κ γ hγ).hom ≫ (coslice.objEquiv c).1
  have hstep (γ : Ordinal.{u}) (hγ : γ < κ.ord)
      (f : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E) :
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) ≫
        step γ hγ f = f := by
    dsimp only [step]
    split_ifs with h
    · exact (killingStepData hColimE hSmall κ γ h.choose hγ
        (lt_of_lt_of_eq (Order.lt_succ h.choose) h.choose_spec.symm) f).compat
    · rw [← uliftOrdSubSuccIso_inl κ γ hγ, Category.assoc, Iso.inv_hom_id_assoc]
      exact (coslice.objEquiv _).2
  obtain ⟨F_ord, hF_compat, hF_succ⟩ := exists_transfinite_tower step hstep
  let eTop : uliftFunctor.{u + 1, u}.obj (OrdNerve κ) ≅
      uliftFunctor.{u + 1, u}.obj (ordSub κ κ.ord : SSet.{u}) :=
    uliftFunctor.{u + 1, u}.mapIso
      ((Subcomplex.topIso (OrdNerve κ)).symm ≪≫ Subcomplex.eqToIso (ordSub_top_eq κ).symm)
  have heTop_inv (α : Ordinal.{u}) (hα : α ≤ κ.ord) :
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ hα)) ≫ eTop.inv =
        uliftFunctor.{u + 1, u}.map (ordSub κ α).ι := by
    dsimp only [eTop]
    rw [CategoryTheory.Functor.mapIso_inv, ← CategoryTheory.Functor.map_comp]
    rfl
  let X : uliftFunctor.{u + 1, u}.obj (OrdNerve κ) ⟶ E := eTop.hom ≫ F_ord κ.ord le_rfl
  have hX_compat (α : Ordinal.{u}) (hα : α ≤ κ.ord) :
      uliftFunctor.{u + 1, u}.map (ordSub κ α).ι ≫ X = F_ord α hα := by
    dsimp only [X]
    rw [← heTop_inv α hα, Category.assoc, Iso.inv_hom_id_assoc, hF_compat α κ.ord hα le_rfl]
  refine ⟨X, fun e he ↦ ?_⟩
  let P := Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E))
  have hkill_at (δ : Ordinal.{u}) (hδ : δ < κ.ord) :
      let γ := Order.succ δ
      have hγ : γ < κ.ord := hlim_ord.succ_lt hδ
      let vδ_u : (ordSub κ γ : SSet.{u}) _⦋0⦌ := ordSubVertex κ δ γ hδ (Order.lt_succ δ)
      let vδ_u1 : (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) _⦋0⦌ := ULift.up vδ_u
      let xδ : E _⦋0⦌ := (F_ord γ hγ.le).app (op ⦋0⦌) vδ_u1
      ∀ (j : killingJ hSmall xδ) (hje : (killingUnJ hSmall xδ j).1.1 = e),
        let M_u1 := uliftFunctor.{u + 1, u}.obj ((killingUnJ hSmall xδ j).2.1.toSSetU.{u})
        ∃ H : join M_u1 Δ[0] ⟶ P,
          join.inl M_u1 Δ[0] ≫ H = Limits.pullback.lift
            (const vδ_u1 ≫ uliftFunctor.{u + 1, u}.map (ordSub κ γ).ι)
            (killingRepMap hSmall xδ j ≫
              (leftMappingSpace.fiberCosliceIso (killingUnJ hSmall xδ j).1.1 xδ).hom ≫
              (fiber (coslice.π (const (killingUnJ hSmall xδ j).1.1 : Δ[0] ⟶ E)) xδ).ι ≫
              eqToHom (by rw [hje]))
            (by
              rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                fiberCoslice_eqToHom_π xδ hje, comp_const, comp_const,
                hX_compat γ hγ.le, const_comp]) := by
    intro γ hγ vδ_u vδ_u1 xδ j hje M_u1
    have hγ1 : Order.succ γ < κ.ord := hlim_ord.succ_lt hγ
    have hex_δ : ∃ δ' : Ordinal.{u}, γ = Order.succ δ' := ⟨δ, rfl⟩
    have hch : hex_δ.choose = δ := Order.succ_eq_succ_iff.1 hex_δ.choose_spec.symm
    have hstep_eq : F_ord (Order.succ γ) hγ1.le =
        (killingStepData hColimE hSmall κ γ δ hγ (Order.lt_succ δ) (F_ord γ hγ.le)).ext := by
      rw [hF_succ γ hγ1.le]
      dsimp only [step]
      rw [dite_eq_left hex_δ]
      have : ∀ (δ₁ : Ordinal.{u}) (h₁ : δ₁ < γ), δ₁ = δ →
          (killingStepData hColimE hSmall κ γ δ₁ hγ h₁ (F_ord γ hγ.le)).ext =
            (killingStepData hColimE hSmall κ γ δ hγ (Order.lt_succ δ) (F_ord γ hγ.le)).ext := by
        rintro _ _ rfl; rfl
      exact this hex_δ.choose _ hch
    obtain ⟨H₀, hH₀⟩ :=
      (killingStepData hColimE hSmall κ γ δ hγ (Order.lt_succ δ) (F_ord γ hγ.le)).kill j
    let ι_to_P : Limits.pullback
        (killingStepData hColimE hSmall κ γ δ hγ (Order.lt_succ δ) (F_ord γ hγ.le)).ext
          (coslice.π (const (killingUnJ hSmall xδ j).1.1 : Δ[0] ⟶ E)) ⟶ P :=
      Limits.pullback.map _ _ X (coslice.π (const e : Δ[0] ⟶ E))
        (uliftFunctor.{u + 1, u}.map (ordSub κ (Order.succ γ)).ι)
        (eqToHom (by rw [hje])) (𝟙 E)
        (by rw [Category.comp_id, hX_compat (Order.succ γ) hγ1.le, hstep_eq])
        (by
          revert hje; generalize (killingUnJ hSmall xδ j).1.1 = e'; rintro rfl; simp)
    refine ⟨H₀ ≫ ι_to_P, Limits.pullback.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hH₀, Category.assoc]
      dsimp only [ι_to_P]
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst,
        Category.assoc, ← CategoryTheory.Functor.map_comp]
      rfl
    · rw [← Category.assoc, hH₀, Category.assoc]
      dsimp only [ι_to_P]
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, Limits.pullback.lift_snd,
        Category.assoc, Category.assoc]
  have hP_ne : Nonempty |P| := by
    have h0 : (0 : Ordinal.{u}) < κ.ord := hlim_ord.pos
    have h1 : Order.succ (0 : Ordinal.{u}) < κ.ord := hlim_ord.succ_lt h0
    let v0_u : (ordSub κ (Order.succ 0) : SSet.{u}) _⦋0⦌ :=
      ordSubVertex κ 0 (Order.succ 0) h0 (Order.lt_succ 0)
    let v0_u1 : (uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ 0) : SSet.{u})) _⦋0⦌ :=
      ULift.up v0_u
    let x0 : E _⦋0⦌ := (F_ord (Order.succ 0) h1.le).app (op ⦋0⦌) v0_u1
    let empU1 : SSet.{u + 1} := uliftFunctor.{u + 1, u}.obj (emptyFinSSetModel.toSSetU.{u})
    let f0 : empU1 ⟶ (E.leftMappingSpace e x0 : SSet.{u + 1}) :=
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ Fin.elim0 x.down.down
        naturality := fun _ _ _ ↦ by ext x; exact Fin.elim0 x.down.down }
    let j0 : killingJ hSmall x0 :=
      (killingUnJ hSmall x0).symm ⟨⟨e, he⟩, emptyFinSSetModel,
        π₀.mk ((ihomObj₀Equiv _ _).symm f0)⟩
    have hj0_e : (killingUnJ hSmall x0 j0).1.1 = e := by
      dsimp only [j0]; rw [Equiv.apply_symm_apply]
    obtain ⟨H0, _⟩ := hkill_at 0 h0 j0 hj0_e
    exact ⟨toTopPoint ((join.inr _ Δ[0] ≫ H0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))⟩
  exact weakEquivalence_terminal_of_forall_nullhomotopic P hP_ne fun A _ ↦
    killingTower_nullhomotopic hSmall κ hlim_ord F_ord X hX_compat he hkill_at hP_ne A

end TransfiniteTower

section MainTheorem

/-- **Presentable Pullback Slice Terminal Vertex Theorem** (Lurie, HTT Corollary 5.5.2.9):
if `C` is a presentable $\infty$-category, `D` is a locally small quasicategory, and `F : C ⟶ D`
preserves small colimits, then for every `y : D _⦋0⦌`, the pullback slice `C ×_D D_{/y}` admits a
terminal vertex. -/
theorem exists_terminalVertex_pullback_slice_of_isPresentable {C D : SSet.{u + 1}}
    (hC : IsPresentable C) [Quasicategory D] [IsLocallySmall.{u} D]
    (F : C ⟶ D) (hF : PreservesSmallColimits F) (y : D _⦋0⦌) :
    ∃ t : (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌,
      (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))).IsTerminalVertex t := by
  rw [isPresentable_iff] at hC
  rcases hC with ⟨hQuasiC, hLocSmallC, hColimC, κ, hκ, S, hS_small, hS_comp, hS_gen⟩
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  let p₁ : E ⟶ C := Limits.pullback.fst F (slice.π (const y : Δ[0] ⟶ D))
  have : Quasicategory E := quasicategory_pullback_slice F y
  have : RightFibration p₁ := rightFibration_fst_pullback_slice F y
  obtain ⟨hColimE, hp₁_pres⟩ := hasSmallColimits_and_preserves_pullback_slice hColimC F hF y
  obtain ⟨E_S, hE_S_small, hE_S_mem, hE_S_gen⟩ :=
    exists_small_generating_set_pullback_slice F y S
  have hE_S_comp : ∀ e ∈ E_S, IsKappaCompact κ E e := fun e he ↦
    isKappaCompact_pullback_slice hColimC F hF y κ e (hS_comp _ (hE_S_mem e he))
  have : (OrdNerve κ).IsCardinalFiltered κ := isCardinalFiltered_ordNerve κ hκ
  obtain ⟨X, hX_we⟩ := exists_killing_tower hColimC F hF y κ hκ E_S
  obtain ⟨c_fin, hc_fin⟩ := (hasColimit_iff X).1 ((hasSmallColimits_iff E).1 hColimE (OrdNerve κ) X)
  let t : E _⦋0⦌ := (coslice.π X).app (op ⦋0⦌) c_fin
  let u_fin : join (uliftFunctor.{u + 1, u}.obj (OrdNerve κ)) Δ[0] ⟶ E := (coslice.objEquiv c_fin).1
  have hu_inr : join.inr (uliftFunctor.{u + 1, u}.obj (OrdNerve κ)) Δ[0] ≫ u_fin = const t := by
    apply yonedaEquiv.injective; rw [yonedaEquiv_const, ← coslice.π_app]
  -- Step 1: `E.leftMappingSpace e t` is weakly contractible for every `e ∈ E_S`.
  have hwc_gen : ∀ e ∈ E_S, IsWeaklyContractible (E.leftMappingSpace e t) := fun e he ↦ by
    have : LeftFibration (coslice.π (const e : Δ[0] ⟶ E)) := leftFibration_coslice_π (const e)
    let m := Limits.pullback.map X (coslice.π (const e : Δ[0] ⟶ E))
      u_fin (coslice.π (const e : Δ[0] ⟶ E)) (join.inl _ Δ[0]) (𝟙 _) (𝟙 E)
      (by rw [Category.comp_id, (coslice.objEquiv c_fin).2])
      (by rw [Category.id_comp, Category.comp_id])
    have hm_we : WeakEquivalence m :=
      (isKappaCompact_iff κ E e).1 (hE_S_comp e he) (OrdNerve κ) X c_fin hc_fin
    have hcomp_we : WeakEquivalence (m ≫
        stdSimplex.isTerminalObj₀.from
          (Limits.pullback u_fin (coslice.π (const e : Δ[0] ⟶ E)))) := by
      rw [show m ≫ stdSimplex.isTerminalObj₀.from _ =
          stdSimplex.isTerminalObj₀.from (Limits.pullback X (coslice.π (const e : Δ[0] ⟶ E))) from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact hX_we e he
    have hu_we : WeakEquivalence
        (stdSimplex.isTerminalObj₀.from
          (Limits.pullback u_fin (coslice.π (const e : Δ[0] ⟶ E)))) :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_precomp
        (W' := weakEquivalences SSet.{u + 1}) m _
        ((weakEquivalence_iff _).1 hm_we) ((weakEquivalence_iff _).1 hcomp_we))
    let q_u := Limits.pullback.fst u_fin (coslice.π (const e : Δ[0] ⟶ E))
    have : LeftFibration q_u := pullback_fst_leftFibration _ _
    let v_top := (join.inr (uliftFunctor.{u + 1, u}.obj (OrdNerve κ)) Δ[0]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
    have hv_top_u : u_fin.app (op ⦋0⦌) v_top = t := by
      have h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hu_inr
      exact h.trans (by simp [const_app])
    have hfib_we : WeakEquivalence (fiber q_u v_top).ι :=
      (weakEquivalence_fiber_terminal_of_leftFibration q_u
        (isTerminalVertex_join_inr (uliftFunctor.{u + 1, u}.obj (OrdNerve κ)))).1
    let e_fib : (E.leftMappingSpace e t : SSet.{u + 1}) ≅ (fiber q_u v_top : SSet.{u + 1}) :=
      leftMappingSpace.fiberCosliceIso e t ≪≫
        Subcomplex.eqToIso (by rw [hv_top_u]) ≪≫
        (fiberPullbackFstIso u_fin (coslice.π (const e : Δ[0] ⟶ E)) v_top).symm
    have hlm_we : WeakEquivalence
        (stdSimplex.isTerminalObj₀.from (E.leftMappingSpace e t : SSet.{u + 1})) := by
      rw [show stdSimplex.isTerminalObj₀.from (E.leftMappingSpace e t : SSet.{u + 1}) =
          e_fib.hom ≫ (fiber q_u v_top).ι ≫
            stdSimplex.isTerminalObj₀.from
              (Limits.pullback u_fin (coslice.π (const e : Δ[0] ⟶ E))) from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).comp_mem _ _
        (of_isIso _ _) ((weakEquivalences SSet.{u + 1}).comp_mem _ _
          ((weakEquivalence_iff _).1 hfib_we) ((weakEquivalence_iff _).1 hu_we)))
    exact isWeaklyContractible_of_weakEquivalence_terminal hlm_we
  -- Step 2: `E.leftMappingSpace e t` is weakly contractible whenever `p₁ e ∈ S`.
  have hwc_S : ∀ e : E _⦋0⦌, p₁.app (op ⦋0⦌) e ∈ S →
      IsWeaklyContractible (E.leftMappingSpace e t) := fun e he ↦ by
    obtain ⟨e', he', heqv⟩ := hE_S_gen e he
    exact (isWeaklyContractible_leftMappingSpace_iff_of_areEquivalentVertices heqv).2
      (hwc_gen e' he')
  -- Step 3: `E.leftMappingSpace x t` is weakly contractible for every `x : E _⦋0⦌`.
  refine ⟨t, isTerminalVertex_of_forall_isWeaklyContractible_leftMappingSpace fun x ↦ ?_⟩
  obtain ⟨K, hK_filt, pC, cC, hpC_S, hcC_colim, hcC_eqv⟩ := hS_gen (p₁.app (op ⦋0⦌) x)
  obtain ⟨edC, hedC⟩ := (areEquivalentVertices_iff C _ _).1 hcC_eqv
  -- Lift `edC` along `RightFibration p₁` to an equivalence edge `edE : x' ⟶ x` in `E`.
  have : HasLiftingProperty (Λ[1, (1 : Fin 2)].ι : (Λ[1, 1] : SSet.{u + 1}) ⟶ Δ[1]) p₁ :=
    (rightFibration_iff_hasLiftingProperty p₁).1 inferInstance (1 : Fin 2) (by decide)
  have hΛ11 : (Λ[1, (1 : Fin 2)] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι ≫
      yonedaEquiv.symm edC.edge = const (p₁.app (op ⦋0⦌) x) := by
    ext ⟨n⟩ ⟨z, hz⟩
    cases n using SimplexCategory.rec with | _ d =>
    have hz1 : z = stdSimplex.const 1 1 (op ⦋d⦌) := by
      refine stdSimplex.ext _ _ fun j ↦ ?_
      rw [mem_horn_iff_notMem_range] at hz
      obtain ⟨k, hk1, hk⟩ := hz
      have hk0 : k = 0 := by fin_cases k <;> [rfl; exact absurd rfl hk1]
      subst hk0
      generalize hv : z j = v; fin_cases v
      · exact absurd ⟨j, hv⟩ hk
      · rfl
    change ((yonedaEquiv.symm edC.edge).app (op ⦋d⦌) z) =
      C.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (p₁.app (op ⦋0⦌) x)
    rw [hz1]
    have h1 : (const (stdSimplex.obj₀Equiv.{u + 1}.symm 1) : Δ[0] ⟶ Δ[1]) ≫
        yonedaEquiv.symm edC.edge = const (p₁.app (op ⦋0⦌) x) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_const, yonedaEquiv_const]
      have hδ0 : stdSimplex.obj₀Equiv.{u + 1}.symm (1 : Fin 2) =
          (Δ[1] : SSet.{u + 1}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
        stdSimplex.ext _ _ fun j ↦ by rw [Fin.eq_zero j]; rfl
      rw [hδ0]
      have hnat : (yonedaEquiv.symm edC.edge).app (op ⦋0⦌)
          ((Δ[1] : SSet.{u + 1}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          C.δ 0 (yonedaEquiv (yonedaEquiv.symm edC.edge)) :=
        congrArg (fun φ ↦ φ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
          ((yonedaEquiv.symm edC.edge).naturality (SimplexCategory.δ (0 : Fin 2)).op)
      rw [hnat, Equiv.apply_symm_apply]
      exact edC.tgt_eq
    have h2 := congrArg (fun φ ↦ φ.app (op ⦋d⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))
      (show (const (stdSimplex.obj₀Equiv.{u + 1}.symm 1) : Δ[d] ⟶ Δ[1]) ≫
        yonedaEquiv.symm edC.edge = const (p₁.app (op ⦋0⦌) x) by
          rw [← comp_const (stdSimplex.isTerminalObj₀.from Δ[d]), Category.assoc, h1, comp_const])
    exact h2.trans (by simp [const_app])
  let sqEd : CommSq (const x : (Λ[1, 1] : SSet.{u + 1}) ⟶ E) Λ[1, (1 : Fin 2)].ι p₁
      (yonedaEquiv.symm edC.edge) :=
    ⟨by rw [const_comp, hΛ11]⟩
  let edE_sim : E _⦋1⦌ := yonedaEquiv sqEd.lift
  let x' : E _⦋0⦌ := E.δ 1 edE_sim
  have hedE_tgt : E.δ 0 edE_sim = x := by
    let v1 : (Λ[1, (1 : Fin 2)] : SSet.{u + 1}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm 1, by
        rw [mem_horn_iff_notMem_range]
        exact ⟨0, by decide, fun ⟨j, hj⟩ ↦ by
          rw [Fin.eq_zero j] at hj; exact absurd hj (by decide)⟩⟩
    have h : sqEd.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x :=
      (congrArg (fun φ ↦ φ.app (op ⦋0⦌) v1) sqEd.fac_left).trans (by simp [const_app])
    rw [← h]
    have hδ0 : stdSimplex.obj₀Equiv.{u + 1}.symm (1 : Fin 2) =
        (Δ[1] : SSet.{u + 1}).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
      stdSimplex.ext _ _ fun j ↦ by rw [Fin.eq_zero j]; rfl
    rw [hδ0]
    exact (congrArg (fun φ ↦ φ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      (sqEd.lift.naturality (SimplexCategory.δ (0 : Fin 2)).op)).symm
  let edE : E.Edge x' x := Edge.mk edE_sim rfl hedE_tgt
  have hedE_map_edge : (edE.map p₁).edge = edC.edge := by
    change p₁.app (op ⦋1⦌) (yonedaEquiv sqEd.lift) = edC.edge
    rw [← yonedaEquiv_comp, sqEd.fac_right, Equiv.apply_symm_apply]
  have hedE_eqv : edE.IsEquivalence :=
    (Edge.isEquivalence_map_iff_of_rightFibration p₁ edE).1
      ((Edge.isEquivalence_iff_of_edge_eq hedE_map_edge).2 hedC)
  have hx'_eqv : AreEquivalentVertices E x' x :=
    (areEquivalentVertices_iff E x' x).2 ⟨edE, hedE_eqv⟩
  have hx'_p₁ : p₁.app (op ⦋0⦌) x' = (coslice.π pC).app (op ⦋0⦌) cC := by
    have h : C.map (SimplexCategory.δ (1 : Fin 2)).op (p₁.app (op ⦋1⦌) edE_sim) =
        C.δ 1 edC.edge := congrArg (C.δ 1) hedE_map_edge
    have hnat : p₁.app (op ⦋0⦌) (E.map (SimplexCategory.δ (1 : Fin 2)).op edE_sim) =
        C.map (SimplexCategory.δ (1 : Fin 2)).op (p₁.app (op ⦋1⦌) edE_sim) :=
      congrArg (fun φ ↦ φ edE_sim) (p₁.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    exact hnat.trans (h.trans edC.src_eq)
  -- Lift `uC : join (ulift K) Δ[0] ⟶ C` along `RightFibration p₁` using right-anodyne `join.inr`.
  let uC : join (uliftFunctor.{u + 1, u}.obj K) Δ[0] ⟶ C := (coslice.objEquiv cC).1
  have huC_inr : join.inr (uliftFunctor.{u + 1, u}.obj K) Δ[0] ≫ uC =
      const ((coslice.π pC).app (op ⦋0⦌) cC) := by
    apply yonedaEquiv.injective; rw [yonedaEquiv_const, ← coslice.π_app]
  have hrinr := rightAnodyneExtensions_join_inr (uliftFunctor.{u + 1, u}.obj K)
  rw [rightAnodyneExtensions_eq_llp] at hrinr
  have : HasLiftingProperty (join.inr (uliftFunctor.{u + 1, u}.obj K) Δ[0]) p₁ :=
    hrinr p₁ (mem_rightFibrations p₁)
  let sqU : CommSq (const x' : Δ[0] ⟶ E) (join.inr (uliftFunctor.{u + 1, u}.obj K) Δ[0]) p₁ uC :=
    ⟨by rw [const_comp, hx'_p₁, huC_inr]⟩
  let uE : join (uliftFunctor.{u + 1, u}.obj K) Δ[0] ⟶ E := sqU.lift
  let pE : uliftFunctor.{u + 1, u}.obj K ⟶ E :=
    join.inl (uliftFunctor.{u + 1, u}.obj K) Δ[0] ≫ uE
  have hpE_p₁ : pE ≫ p₁ = pC := by
    dsimp only [pE]
    rw [Category.assoc, sqU.fac_right]
    exact (coslice.objEquiv cC).2
  let cE : (coslice pE) _⦋0⦌ := coslice.objEquiv.symm ⟨uE, rfl⟩
  have hcE_π : (coslice.π pE).app (op ⦋0⦌) cE = x' := by
    rw [coslice.π_app, Equiv.apply_symm_apply]
    change yonedaEquiv (join.inr _ Δ[0] ≫ uE) = x'
    rw [sqU.fac_left, yonedaEquiv_const]
  have hcE_colim : coslice.IsColimit pE cE := by
    refine isColimit_of_rightFibration_preserves p₁ pE cE
      ((hasColimit_iff pE).1 ((hasSmallColimits_iff E).1 hColimE K pE))
      (fun c' hc' ↦ (preservesColimit_iff p₁ pE).1 ((preservesSmallColimits_iff p₁).1 hp₁_pres K pE)
        c' hc') ?_
    have hmap_eq : (coslice.map (𝟙 _) p₁ (Category.id_comp _)).app (op ⦋0⦌) cE =
        (coslice.map (𝟙 _) (𝟙 C) (by rw [Category.id_comp, Category.comp_id, hpE_p₁])).app
          (op ⦋0⦌) cC := by
      apply coslice.objEquiv.injective
      apply Subtype.ext
      rw [coslice.objEquiv_apply, coslice.objEquiv_apply, ← yonedaEquiv_symm_comp,
        ← yonedaEquiv_symm_comp, coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
        ← coslice.objEquiv_apply, ← coslice.objEquiv_apply]
      dsimp only [cE]
      rw [Equiv.apply_symm_apply, sqU.fac_right, Category.comp_id]
    have hcC' : coslice.IsColimit (pE ≫ p₁)
        ((coslice.map (𝟙 _) (𝟙 C) (by rw [Category.id_comp, Category.comp_id, hpE_p₁])).app
          (op ⦋0⦌) cC) := by
      have : ∀ (p' : uliftFunctor.{u + 1, u}.obj K ⟶ C) (h : p' = pC),
          coslice.IsColimit p' ((coslice.map (𝟙 _) (𝟙 C)
            (by rw [Category.id_comp, Category.comp_id, h])).app (op ⦋0⦌) cC) := by
        rintro _ rfl; simpa [coslice.map_id] using hcC_colim
      exact this (pE ≫ p₁) hpE_p₁
    exact hmap_eq ▸ hcC'
  have hwc_x' : IsWeaklyContractible (E.leftMappingSpace x' t) := by
    rw [← hcE_π]
    refine isWeaklyContractible_leftMappingSpace_of_isColimit hcE_colim t fun u ↦ ?_
    refine hwc_S _ ?_
    have hEq := congrArg (fun φ ↦ φ.app (op ⦋0⦌) u) hpE_p₁
    exact hEq.symm ▸ hpC_S u.down
  exact (isWeaklyContractible_leftMappingSpace_iff_of_areEquivalentVertices hx'_eqv).1 hwc_x'

end MainTheorem

end SSet
