module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.SetTheory.Cardinal.Regular
public import PaperLib.CategoryTheory.HigherToposAlgebra.MilnorContractible
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Topology.Homotopy.Contractible
import PaperLib.CategoryTheory.HigherToposAlgebra.FilteredFiber
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Ordinal Nerve Filtration and Universe-Lifting Joins

Infrastructure for the transfinite tower in the presentable Adjoint Functor Theorem:
small models of finite simplicial sets (`SSet.FinSSetCode`, `SSet.FinSSetModel`),
universe-lifting isomorphisms for simplicial joins (`SSet.uliftJoinIso`,
`SSet.uliftRightConeIso`, `SSet.uliftLeftConeIso`), terminality of the cone vertex
(`SSet.isTerminalVertex_join_inr`), weak contractibility from nullhomotopic finite subcomplexes
(`SSet.weakEquivalence_terminal_of_forall_nullhomotopic`), and the ordinal filtration of the
nerve of a regular cardinal (`SSet.OrdNerve`, `SSet.ordSub`, `SSet.uliftOrdSubSuccIso`,
`SSet.exists_transfinite_tower`).
-/

public section

universe u v

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Small models of finite simplicial sets -/

section FinSSetCode

/-- A concrete finite-dimensional simplicial set model in `Type 0` with `Fin (card n)` as its
type of `n`-simplices. -/
structure FinSSetCode : Type 0 where
  /-- Number of `n`-simplices. -/
  card : SimplexCategory → ℕ
  /-- Simplicial structure maps on simplices. -/
  mapFun : ∀ {m n : SimplexCategory}, (n ⟶ m) → Fin (card m) → Fin (card n)
  map_id : ∀ (n : SimplexCategory) (x : Fin (card n)), mapFun (𝟙 n) x = x
  map_comp : ∀ {k m n : SimplexCategory} (f : n ⟶ m) (g : m ⟶ k) (x : Fin (card k)),
    mapFun (f ≫ g) x = mapFun f (mapFun g x)

/-- The simplicial set in `SSet.{0}` associated to a `FinSSetCode`. -/
@[expose] def FinSSetCode.toSSet (M : FinSSetCode) : SSet.{0} where
  obj n := Fin (M.card n.unop)
  map f := TypeCat.ofHom (M.mapFun f.unop)
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦ M.map_id n.unop x
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ M.map_comp g.unop f.unop x

@[simp]
lemma FinSSetCode.toSSet_obj (M : FinSSetCode) (n : SimplexCategoryᵒᵖ) :
    M.toSSet.obj n = Fin (M.card n.unop) := rfl

/-- The `Type 0` subtype of `FinSSetCode`s whose associated simplicial set is finite. -/
abbrev FinSSetModel : Type 0 := { M : FinSSetCode // M.toSSet.Finite }

/-- The `u`-small simplicial set obtained by lifting a `FinSSetModel` from `SSet.{0}` to
`SSet.{u}`. -/
@[expose] def FinSSetModel.toSSetU (M : FinSSetModel) : SSet.{u} :=
  uliftFunctor.{u, 0}.obj M.1.toSSet

@[simp]
lemma FinSSetModel.toSSetU_obj (M : FinSSetModel) (n : SimplexCategoryᵒᵖ) :
    (M.toSSetU.{u}).obj n = ULift.{u, 0} (Fin (M.1.card n.unop)) := rfl

/-- The empty `FinSSetCode` (having zero simplices in every dimension). -/
@[expose] def emptyFinSSetCode : FinSSetCode where
  card _ := 0
  mapFun _ x := Fin.elim0 x
  map_id _ x := Fin.elim0 x
  map_comp _ _ x := Fin.elim0 x

@[simp]
lemma emptyFinSSetCode_card (n : SimplexCategory) : emptyFinSSetCode.card n = 0 := rfl

/-- The empty `FinSSetModel`. -/
@[expose] def emptyFinSSetModel : FinSSetModel :=
  ⟨emptyFinSSetCode, ⟨by
    have : IsEmpty emptyFinSSetCode.toSSet.N := ⟨fun x ↦ Fin.elim0 x.simplex⟩
    infer_instance⟩⟩

@[simp]
lemma emptyFinSSetModel_val : emptyFinSSetModel.1 = emptyFinSSetCode := rfl

/-- Universe-lifting preserves finiteness of simplicial sets. -/
lemma finite_uliftFunctor_obj {X : SSet.{u}} [X.Finite] :
    (uliftFunctor.{v, u}.obj X).Finite := by
  refine ⟨_root_.Finite.of_injective
    (fun x : (uliftFunctor.{v, u}.obj X).N ↦
      ({ dim := x.dim
         simplex := x.simplex.down
         nonDegenerate := fun hdeg ↦ by
           obtain ⟨m, hlt, α, _, y, hy⟩ := (mem_degenerate_iff _ _).1 hdeg
           exact x.nonDegenerate
             ((mem_degenerate_iff _ _).2 ⟨m, hlt, α, inferInstance, ULift.up y,
               congrArg ULift.up hy⟩) } : X.N)) ?_⟩
  intro x y h
  obtain ⟨dx, ⟨vx, hx⟩, rfl⟩ := x.mk_surjective
  obtain ⟨dy, ⟨vy, hy⟩, rfl⟩ := y.mk_surjective
  have hd : dx = dy := congrArg (fun z : X.N ↦ z.dim) h
  subst hd
  have hS : vx.down = vy.down := by
    have h' := congrArg (fun z : X.N ↦ z.toS) h
    injection h'
  cases vx; cases vy; cases hS; rfl

/-- Every finite simplicial set in `SSet.{u + 1}` is isomorphic to the universe-lift of a
`FinSSetModel`. -/
lemma exists_iso_finSSetModel (A : SSet.{u + 1}) [A.Finite] :
    ∃ M : FinSSetModel,
      Nonempty (A ≅ uliftFunctor.{u + 1, u}.obj (M.toSSetU.{u})) := by
  have hcard : ∀ n : SimplexCategory, ∃ k : ℕ, Nonempty (A.obj (op n) ≃ Fin k) :=
    fun n ↦ Finite.exists_equiv_fin (A.obj (op n))
  let k : SimplexCategory → ℕ := fun n ↦ (hcard n).choose
  let e : ∀ n : SimplexCategory, A.obj (op n) ≃ Fin (k n) := fun n ↦ (hcard n).choose_spec.some
  let M : FinSSetCode :=
    { card := k
      mapFun := fun {m n} f x ↦ e n (A.map f.op ((e m).symm x))
      map_id := fun n x ↦ by simp
      map_comp := fun {k' m n} f g x ↦ by simp }
  let eIso : A ≅ uliftFunctor.{u + 1, u}.obj (uliftFunctor.{u, 0}.obj M.toSSet) :=
    NatIso.ofComponents
      (fun n ↦
        { hom := TypeCat.ofHom fun a ↦ ULift.up (ULift.up (e n.unop a))
          inv := TypeCat.ofHom fun x ↦ (e n.unop).symm x.down.down
          hom_inv_id := by ext a; exact Equiv.symm_apply_apply (e n.unop) a
          inv_hom_id := by
            ext x; rcases x with ⟨⟨x⟩⟩
            exact congrArg (fun y ↦ ULift.up (ULift.up y)) (Equiv.apply_symm_apply (e n.unop) x) })
      (fun {m n} f ↦ by
        ext a
        exact congrArg (fun y ↦ ULift.up (ULift.up y))
          (congrArg (e n.unop) (congrArg (A.map f) (Equiv.symm_apply_apply (e m.unop) a).symm)))
  have hMfin : M.toSSet.Finite := by
    refine ⟨_root_.Finite.of_injective
      (fun x : M.toSSet.N ↦
        ({ dim := x.dim
           simplex := (e ⦋x.dim⦌).symm x.simplex
           nonDegenerate := fun hdeg ↦ by
             obtain ⟨m, hlt, α, _, z, hz⟩ := (mem_degenerate_iff _ _).1 hdeg
             have hxm : M.toSSet.map α.op (e ⦋m⦌ z) = x.simplex := by
               change e ⦋x.dim⦌ (A.map α.op ((e ⦋m⦌).symm (e ⦋m⦌ z))) = x.simplex
               rw [Equiv.symm_apply_apply, hz]
               exact Equiv.apply_symm_apply (e ⦋x.dim⦌) (x.simplex : Fin (k ⦋x.dim⦌))
             exact x.nonDegenerate
               ((mem_degenerate_iff _ _).2 ⟨m, hlt, α, inferInstance, e ⦋m⦌ z, hxm⟩) } : A.N)) ?_⟩
    intro x y h
    obtain ⟨dx, ⟨vx, hx⟩, rfl⟩ := x.mk_surjective
    obtain ⟨dy, ⟨vy, hy⟩, rfl⟩ := y.mk_surjective
    have hd : dx = dy := congrArg (fun z : A.N ↦ z.dim) h
    subst hd
    have hS : (e ⦋dx⦌).symm vx = (e ⦋dx⦌).symm vy := by
      have h' := congrArg (fun z : A.N ↦ z.toS) h
      injection h'
    have hv : vx = vy := (e ⦋dx⦌).symm.injective hS
    subst hv; rfl
  exact ⟨⟨M, hMfin⟩, ⟨eIso⟩⟩

end FinSSetCode

/-! ### 2. Universe-lifting joins and terminal cone vertices -/

section UliftJoinAndTerminal

private def liftStdSimplex {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{u}).obj (op m)) :
    (SSet.stdSimplex.obj d : SSet.{u + 1}).obj (op m) :=
  stdSimplex.objEquiv.{u + 1}.symm (stdSimplex.objEquiv.{u} z)

private def downStdSimplex {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{u + 1}).obj (op m)) :
    (SSet.stdSimplex.obj d : SSet.{u}).obj (op m) :=
  stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{u + 1} z)

private lemma liftStdSimplex_down {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{u + 1}).obj (op m)) :
    liftStdSimplex (downStdSimplex z) = z := by
  dsimp [liftStdSimplex, downStdSimplex]; simp

private lemma downStdSimplex_lift {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{u}).obj (op m)) :
    downStdSimplex (liftStdSimplex z) = z := by
  dsimp [liftStdSimplex, downStdSimplex]; simp

private lemma liftStdSimplex_nat {d m₁ m₂ : SimplexCategory} (α : op m₁ ⟶ op m₂)
    (z : (SSet.stdSimplex.obj d : SSet.{u}).obj (op m₁)) :
    liftStdSimplex ((SSet.stdSimplex.obj d : SSet.{u}).map α z) =
      (SSet.stdSimplex.obj d : SSet.{u + 1}).map α (liftStdSimplex z) := by
  cases d using SimplexCategory.rec with | _ d =>
  cases m₁ using SimplexCategory.rec with | _ m₁ =>
  cases m₂ using SimplexCategory.rec with | _ m₂ =>
  exact stdSimplex.ext _ _ fun _ ↦ rfl

private lemma downStdSimplex_nat {d m₁ m₂ : SimplexCategory} (α : op m₁ ⟶ op m₂)
    (z : (SSet.stdSimplex.obj d : SSet.{u + 1}).obj (op m₁)) :
    downStdSimplex ((SSet.stdSimplex.obj d : SSet.{u + 1}).map α z) =
      (SSet.stdSimplex.obj d : SSet.{u}).map α (downStdSimplex z) := by
  cases d using SimplexCategory.rec with | _ d =>
  cases m₁ using SimplexCategory.rec with | _ m₁ =>
  cases m₂ using SimplexCategory.rec with | _ m₂ =>
  exact stdSimplex.ext _ _ fun _ ↦ rfl

private noncomputable def joinMapIso {A A' B B' : SSet.{u}} (eA : A ≅ A') (eB : B ≅ B') :
    join A B ≅ join A' B' where
  hom := join.map eA.hom eB.hom
  inv := join.map eA.inv eB.inv
  hom_inv_id := by rw [← join.map_comp, eA.hom_inv_id, eB.hom_inv_id, join.map_id]
  inv_hom_id := by rw [← join.map_comp, eA.inv_hom_id, eB.inv_hom_id, join.map_id]

/-- Canonical isomorphism between `uliftFunctor.obj Δ[0]` and `Δ[0]`. -/
noncomputable def uliftStdSimplexZeroIso :
    uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u + 1}) :=
  stdSimplex.isTerminalUliftFunctorObj₀.uniqueUpToIso stdSimplex.isTerminalObj₀

@[simp]
lemma uliftStdSimplexZeroIso_hom_comp_from (X : SSet.{u + 1})
    (f : X ⟶ uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})) :
    f ≫ uliftStdSimplexZeroIso.hom = stdSimplex.isTerminalObj₀.from X :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private noncomputable def uliftJoinData {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : (join A B).obj n) :
    JoinData (SSet.stdSimplex.obj n.unop : SSet.{u + 1})
      (uliftFunctor.{u + 1, u}.obj A) (uliftFunctor.{u + 1, u}.obj B) where
  p :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        liftStdSimplex ((join.objEquiv x).p.app m (downStdSimplex z))
      naturality := fun m₁ m₂ α ↦ by
        ext z
        change liftStdSimplex ((join.objEquiv x).p.app m₂
            (downStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u + 1}).map α z))) =
          (Δ[1] : SSet.{u + 1}).map α
            (liftStdSimplex ((join.objEquiv x).p.app m₁ (downStdSimplex z)))
        rw [downStdSimplex_nat, ← liftStdSimplex_nat]
        exact congrArg liftStdSimplex
          (ConcreteCategory.congr_hom ((join.objEquiv x).p.naturality α) (downStdSimplex z)) }
  left :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        ULift.up ((join.objEquiv x).left.app m ⟨downStdSimplex z.1, by
          cases m using Opposite.rec with | _ m =>
          cases m using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j⟩)
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hmem₁ : downStdSimplex z.1 ∈ (joinFiber (join.objEquiv x).p 0).obj m₁ := by
          cases m₁ using Opposite.rec with | _ m₁ =>
          cases m₁ using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j
        have hmem₂ : downStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u + 1}).map α z.1) ∈
            (joinFiber (join.objEquiv x).p 0).obj m₂ := by
          rw [downStdSimplex_nat]
          exact (joinFiber (join.objEquiv x).p 0).map α hmem₁
        have hsub :
            ((joinFiber (join.objEquiv x).p 0 : SSet.{u}).map α ⟨downStdSimplex z.1, hmem₁⟩) =
            ⟨downStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u + 1}).map α z.1), hmem₂⟩ :=
          Subtype.ext (downStdSimplex_nat α z.1).symm
        have h1 := ConcreteCategory.congr_hom ((join.objEquiv x).left.naturality α)
          ⟨downStdSimplex z.1, hmem₁⟩
        simp only [ConcreteCategory.comp_apply] at h1
        rw [hsub] at h1
        exact congrArg ULift.up h1 }
  right :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        ULift.up ((join.objEquiv x).right.app m ⟨downStdSimplex z.1, by
          cases m using Opposite.rec with | _ m =>
          cases m using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z.1).1 z.2 j⟩)
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hmem₁ : downStdSimplex z.1 ∈ (joinFiber (join.objEquiv x).p 1).obj m₁ := by
          cases m₁ using Opposite.rec with | _ m₁ =>
          cases m₁ using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z.1).1 z.2 j
        have hmem₂ : downStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u + 1}).map α z.1) ∈
            (joinFiber (join.objEquiv x).p 1).obj m₂ := by
          rw [downStdSimplex_nat]
          exact (joinFiber (join.objEquiv x).p 1).map α hmem₁
        have hsub :
            ((joinFiber (join.objEquiv x).p 1 : SSet.{u}).map α ⟨downStdSimplex z.1, hmem₁⟩) =
            ⟨downStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u + 1}).map α z.1), hmem₂⟩ :=
          Subtype.ext (downStdSimplex_nat α z.1).symm
        have h1 := ConcreteCategory.congr_hom ((join.objEquiv x).right.naturality α)
          ⟨downStdSimplex z.1, hmem₁⟩
        simp only [ConcreteCategory.comp_apply] at h1
        rw [hsub] at h1
        exact congrArg ULift.up h1 }

private noncomputable def downJoinData {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (y : (join (uliftFunctor.{u + 1, u}.obj A) (uliftFunctor.{u + 1, u}.obj B)).obj n) :
    JoinData (SSet.stdSimplex.obj n.unop : SSet.{u}) A B where
  p :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        downStdSimplex ((join.objEquiv y).p.app m (liftStdSimplex z))
      naturality := fun m₁ m₂ α ↦ by
        ext z
        change downStdSimplex ((join.objEquiv y).p.app m₂
            (liftStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z))) =
          (Δ[1] : SSet.{u}).map α
            (downStdSimplex ((join.objEquiv y).p.app m₁ (liftStdSimplex z)))
        rw [liftStdSimplex_nat, ← downStdSimplex_nat]
        exact congrArg downStdSimplex
          (ConcreteCategory.congr_hom ((join.objEquiv y).p.naturality α) (liftStdSimplex z)) }
  left :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        ((join.objEquiv y).left.app m ⟨liftStdSimplex z.1, by
          cases m using Opposite.rec with | _ m =>
          cases m using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j⟩).down
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hmem₁ : liftStdSimplex z.1 ∈ (joinFiber (join.objEquiv y).p 0).obj m₁ := by
          cases m₁ using Opposite.rec with | _ m₁ =>
          cases m₁ using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j
        have hmem₂ : liftStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1) ∈
            (joinFiber (join.objEquiv y).p 0).obj m₂ := by
          rw [liftStdSimplex_nat]
          exact (joinFiber (join.objEquiv y).p 0).map α hmem₁
        have hsub :
            ((joinFiber (join.objEquiv y).p 0 : SSet.{u + 1}).map α ⟨liftStdSimplex z.1, hmem₁⟩) =
            ⟨liftStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1), hmem₂⟩ :=
          Subtype.ext (liftStdSimplex_nat α z.1).symm
        have h1 := ConcreteCategory.congr_hom ((join.objEquiv y).left.naturality α)
          ⟨liftStdSimplex z.1, hmem₁⟩
        simp only [ConcreteCategory.comp_apply] at h1
        rw [hsub] at h1
        exact congrArg ULift.down h1 }
  right :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        ((join.objEquiv y).right.app m ⟨liftStdSimplex z.1, by
          cases m using Opposite.rec with | _ m =>
          cases m using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z.1).1 z.2 j⟩).down
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hmem₁ : liftStdSimplex z.1 ∈ (joinFiber (join.objEquiv y).p 1).obj m₁ := by
          cases m₁ using Opposite.rec with | _ m₁ =>
          cases m₁ using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z.1).1 z.2 j
        have hmem₂ : liftStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1) ∈
            (joinFiber (join.objEquiv y).p 1).obj m₂ := by
          rw [liftStdSimplex_nat]
          exact (joinFiber (join.objEquiv y).p 1).map α hmem₁
        have hsub :
            ((joinFiber (join.objEquiv y).p 1 : SSet.{u + 1}).map α ⟨liftStdSimplex z.1, hmem₁⟩) =
            ⟨liftStdSimplex ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1), hmem₂⟩ :=
          Subtype.ext (liftStdSimplex_nat α z.1).symm
        have h1 := ConcreteCategory.congr_hom ((join.objEquiv y).right.naturality α)
          ⟨liftStdSimplex z.1, hmem₁⟩
        simp only [ConcreteCategory.comp_apply] at h1
        rw [hsub] at h1
        exact congrArg ULift.down h1 }

/-- Canonical isomorphism `uliftFunctor.obj (join A B) ≅ join (uliftFunctor.obj A)
(uliftFunctor.obj B)`. -/
noncomputable def uliftJoinIso (A B : SSet.{u}) :
    uliftFunctor.{u + 1, u}.obj (join A B) ≅
      join (uliftFunctor.{u + 1, u}.obj A) (uliftFunctor.{u + 1, u}.obj B) :=
  NatIso.ofComponents
    (fun n ↦
      { hom := TypeCat.ofHom fun x ↦ join.objEquiv.symm (uliftJoinData x.down)
        inv := TypeCat.ofHom fun y ↦ ULift.up (join.objEquiv.symm (downJoinData y))
        hom_inv_id := by
          ext ⟨x⟩
          apply congrArg ULift.up
          apply join.objEquiv.injective
          rw [Equiv.apply_symm_apply]
          refine JoinData.ext ?_ (fun ⟨m⟩ z hz₁ hz₂ ↦ ?_) (fun ⟨m⟩ z hz₁ hz₂ ↦ ?_)
          · ext ⟨m⟩ z
            change downStdSimplex ((join.objEquiv (join.objEquiv.symm (uliftJoinData x))).p.app
              (op m) (liftStdSimplex z)) = (join.objEquiv x).p.app (op m) z
            rw [Equiv.apply_symm_apply]
            change downStdSimplex (liftStdSimplex ((join.objEquiv x).p.app (op m)
              (downStdSimplex (liftStdSimplex z)))) = (join.objEquiv x).p.app (op m) z
            rw [downStdSimplex_lift, downStdSimplex_lift]
          · have hz' : liftStdSimplex z ∈
                (joinFiber (join.objEquiv (join.objEquiv.symm (uliftJoinData x))).p 0).obj
                  (op m) := by
              cases m using SimplexCategory.rec with | _ k =>
              rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z).1 hz₁ j
            have hz'' : liftStdSimplex z ∈ (joinFiber (uliftJoinData x).p 0).obj (op m) := by
              rwa [Equiv.apply_symm_apply] at hz'
            have h1 := JoinData.congr_left_app (Equiv.apply_symm_apply join.objEquiv
              (uliftJoinData x)) (liftStdSimplex z) hz' hz''
            change ((join.objEquiv (join.objEquiv.symm (uliftJoinData x))).left.app (op m)
              ⟨liftStdSimplex z, hz'⟩).down = _
            rw [h1]
            exact congrArg ((join.objEquiv x).left.app (op m)) (Subtype.ext (downStdSimplex_lift z))
          · have hz' : liftStdSimplex z ∈
                (joinFiber (join.objEquiv (join.objEquiv.symm (uliftJoinData x))).p 1).obj
                  (op m) := by
              cases m using SimplexCategory.rec with | _ k =>
              rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z).1 hz₁ j
            have hz'' : liftStdSimplex z ∈ (joinFiber (uliftJoinData x).p 1).obj (op m) := by
              rwa [Equiv.apply_symm_apply] at hz'
            have h1 := JoinData.congr_right_app (Equiv.apply_symm_apply join.objEquiv
              (uliftJoinData x)) (liftStdSimplex z) hz' hz''
            change ((join.objEquiv (join.objEquiv.symm (uliftJoinData x))).right.app (op m)
              ⟨liftStdSimplex z, hz'⟩).down = _
            rw [h1]
            exact congrArg ((join.objEquiv x).right.app (op m))
              (Subtype.ext (downStdSimplex_lift z))
        inv_hom_id := by
          ext y
          apply join.objEquiv.injective
          change join.objEquiv (join.objEquiv.symm (uliftJoinData _)) = join.objEquiv y
          rw [Equiv.apply_symm_apply]
          refine JoinData.ext ?_ (fun ⟨m⟩ z hz₁ hz₂ ↦ ?_) (fun ⟨m⟩ z hz₁ hz₂ ↦ ?_)
          · ext ⟨m⟩ z
            change liftStdSimplex ((join.objEquiv (join.objEquiv.symm (downJoinData y))).p.app
              (op m) (downStdSimplex z)) = (join.objEquiv y).p.app (op m) z
            rw [Equiv.apply_symm_apply]
            change liftStdSimplex (downStdSimplex ((join.objEquiv y).p.app (op m)
              (liftStdSimplex (downStdSimplex z)))) = (join.objEquiv y).p.app (op m) z
            rw [liftStdSimplex_down, liftStdSimplex_down]
          · have hz' : downStdSimplex z ∈
                (joinFiber (join.objEquiv (join.objEquiv.symm (downJoinData y))).p 0).obj
                  (op m) := by
              cases m using SimplexCategory.rec with | _ k =>
              rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z).1 hz₁ j
            have hz'' : downStdSimplex z ∈ (joinFiber (downJoinData y).p 0).obj (op m) := by
              rwa [Equiv.apply_symm_apply] at hz'
            have h1 := JoinData.congr_left_app (Equiv.apply_symm_apply join.objEquiv
              (downJoinData y)) (downStdSimplex z) hz' hz''
            change ULift.up ((join.objEquiv (join.objEquiv.symm (downJoinData y))).left.app (op m)
              ⟨downStdSimplex z, hz'⟩) = _
            rw [h1]
            exact congrArg ((join.objEquiv y).left.app (op m)) (Subtype.ext (liftStdSimplex_down z))
          · have hz' : downStdSimplex z ∈
                (joinFiber (join.objEquiv (join.objEquiv.symm (downJoinData y))).p 1).obj
                  (op m) := by
              cases m using SimplexCategory.rec with | _ k =>
              rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z).1 hz₁ j
            have hz'' : downStdSimplex z ∈ (joinFiber (downJoinData y).p 1).obj (op m) := by
              rwa [Equiv.apply_symm_apply] at hz'
            have h1 := JoinData.congr_right_app (Equiv.apply_symm_apply join.objEquiv
              (downJoinData y)) (downStdSimplex z) hz' hz''
            change ULift.up ((join.objEquiv (join.objEquiv.symm (downJoinData y))).right.app (op m)
              ⟨downStdSimplex z, hz'⟩) = _
            rw [h1]
            exact congrArg ((join.objEquiv y).right.app (op m))
              (Subtype.ext (liftStdSimplex_down z)) })
    (fun {n₁ n₂} α ↦ by
      ext ⟨x⟩
      apply join.objEquiv.injective
      change join.objEquiv (join.objEquiv.symm (uliftJoinData ((join A B).map α x))) =
        join.objEquiv ((join _ _).map α (join.objEquiv.symm (uliftJoinData x)))
      rw [Equiv.apply_symm_apply, join.objEquiv_map, Equiv.apply_symm_apply]
      refine JoinData.ext ?_ (fun ⟨m⟩ z hz₁ _ ↦ ?_) (fun ⟨m⟩ z hz₁ _ ↦ ?_)
      · ext ⟨m⟩ z
        cases n₁ using Opposite.rec with | _ d₁ =>
        cases n₂ using Opposite.rec with | _ d₂ =>
        cases d₁ using SimplexCategory.rec with | _ d₁ =>
        cases d₂ using SimplexCategory.rec with | _ d₂ =>
        cases m using SimplexCategory.rec with | _ k =>
        change liftStdSimplex ((join.objEquiv ((join A B).map α x)).p.app (op ⦋k⦌)
            (downStdSimplex z)) =
          liftStdSimplex ((join.objEquiv x).p.app (op ⦋k⦌)
            (downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z)))
        rw [join.objEquiv_map]; rfl
      · cases n₁ using Opposite.rec with | _ d₁ =>
        cases n₂ using Opposite.rec with | _ d₂ =>
        cases d₁ using SimplexCategory.rec with | _ d₁ =>
        cases d₂ using SimplexCategory.rec with | _ d₂ =>
        cases m using SimplexCategory.rec with | _ k =>
        have hmap := join.objEquiv_map α x
        have hmem₁ : downStdSimplex z ∈
            (joinFiber (join.objEquiv ((join A B).map α x)).p 0).obj (op ⦋k⦌) := by
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z).1 hz₁ j
        have hmem₂ : downStdSimplex z ∈
            (joinFiber ((join.objEquiv x).precomp (SSet.stdSimplex.map α.unop)).p 0).obj
              (op ⦋k⦌) := hmap ▸ hmem₁
        have harg : (SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) (downStdSimplex z) =
            downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) :=
          stdSimplex.ext _ _ fun _ ↦ rfl
        have hmem₃ : downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) ∈
            (joinFiber (join.objEquiv x).p 0).obj (op ⦋k⦌) := by
          rw [← harg]
          exact (mem_joinFiber_iff _ 0 _).2 fun j ↦ (mem_joinFiber_iff _ 0 _).1 hmem₂ j
        have hleft : (join.objEquiv ((join A B).map α x)).left.app (op ⦋k⦌)
              ⟨downStdSimplex z, hmem₁⟩ =
            (join.objEquiv x).left.app (op ⦋k⦌)
              ⟨downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z),
                hmem₃⟩ :=
          (JoinData.congr_left_app hmap _ hmem₁ hmem₂).trans
            ((JoinData.precomp_left_app (join.objEquiv x) _ _ hmem₂).trans
              (congrArg ((join.objEquiv x).left.app (op ⦋k⦌)) (Subtype.ext harg)))
        exact congrArg ULift.up hleft
      · cases n₁ using Opposite.rec with | _ d₁ =>
        cases n₂ using Opposite.rec with | _ d₂ =>
        cases d₁ using SimplexCategory.rec with | _ d₁ =>
        cases d₂ using SimplexCategory.rec with | _ d₂ =>
        cases m using SimplexCategory.rec with | _ k =>
        have hmap := join.objEquiv_map α x
        have hmem₁ : downStdSimplex z ∈
            (joinFiber (join.objEquiv ((join A B).map α x)).p 1).obj (op ⦋k⦌) := by
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 z).1 hz₁ j
        have hmem₂ : downStdSimplex z ∈
            (joinFiber ((join.objEquiv x).precomp (SSet.stdSimplex.map α.unop)).p 1).obj
              (op ⦋k⦌) := hmap ▸ hmem₁
        have harg : (SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) (downStdSimplex z) =
            downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) :=
          stdSimplex.ext _ _ fun _ ↦ rfl
        have hmem₃ : downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) ∈
            (joinFiber (join.objEquiv x).p 1).obj (op ⦋k⦌) := by
          rw [← harg]
          exact (mem_joinFiber_iff _ 1 _).2 fun j ↦ (mem_joinFiber_iff _ 1 _).1 hmem₂ j
        have hright : (join.objEquiv ((join A B).map α x)).right.app (op ⦋k⦌)
              ⟨downStdSimplex z, hmem₁⟩ =
            (join.objEquiv x).right.app (op ⦋k⦌)
              ⟨downStdSimplex ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z),
                hmem₃⟩ :=
          (JoinData.congr_right_app hmap _ hmem₁ hmem₂).trans
            ((JoinData.precomp_right_app (join.objEquiv x) _ _ hmem₂).trans
              (congrArg ((join.objEquiv x).right.app (op ⦋k⦌)) (Subtype.ext harg)))
        exact congrArg ULift.up hright)

@[simp]
lemma uliftJoinIso_inl (A B : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inl A B) ≫ (uliftJoinIso A B).hom =
      join.inl (uliftFunctor.{u + 1, u}.obj A) (uliftFunctor.{u + 1, u}.obj B) := by
  ext ⟨n⟩ u
  cases n using SimplexCategory.rec with | _ d =>
  let x : A _⦋d⦌ := u.down
  apply join.objEquiv.injective
  have hobjA : join.objEquiv ((join.inl A B).app (op ⦋d⦌) x) =
      (join.homEquiv (join.inl A B)).precomp (yonedaEquiv.symm x) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inl A B)) x
    rw [Equiv.symm_apply_apply] at h; rw [h, Equiv.apply_symm_apply]
  have hobjU : join.objEquiv ((join.inl (uliftFunctor.{u + 1, u}.obj A)
        (uliftFunctor.{u + 1, u}.obj B)).app (op ⦋d⦌) u) =
      (join.homEquiv (join.inl _ _)).precomp (yonedaEquiv.symm u) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inl (uliftFunctor.{u + 1, u}.obj A)
      (uliftFunctor.{u + 1, u}.obj B))) u
    rw [Equiv.symm_apply_apply] at h; rw [h, Equiv.apply_symm_apply]
  change join.objEquiv (join.objEquiv.symm (uliftJoinData ((join.inl A B).app (op ⦋d⦌) x))) =
    join.objEquiv ((join.inl (uliftFunctor.{u + 1, u}.obj A)
      (uliftFunctor.{u + 1, u}.obj B)).app (op ⦋d⦌) u)
  rw [Equiv.apply_symm_apply, hobjU]
  refine JoinData.ext ?_ (fun ⟨k⟩ y hy _ ↦ ?_) (fun ⟨k⟩ y hy _ ↦ ?_)
  · ext ⟨k⟩ z; cases k using SimplexCategory.rec with | _ k =>
    change liftStdSimplex ((join.objEquiv ((join.inl A B).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
      (downStdSimplex z)) = _
    rw [hobjA, JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.homEquiv_p,
      join.inl_π, join.inl_π, comp_const, comp_const]
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases k using SimplexCategory.rec with | _ k =>
    have hy' : downStdSimplex y ∈
        (joinFiber (join.objEquiv ((join.inl A B).app (op ⦋d⦌) x)).p 0).obj (op ⦋k⦌) := by
      rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 y).1 hy j
    have hy_pre : downStdSimplex y ∈
        (joinFiber ((join.homEquiv (join.inl A B)).precomp (yonedaEquiv.symm x)).p 0).obj
          (op ⦋k⦌) := hobjA ▸ hy'
    have h1 : (join.objEquiv ((join.inl A B).app (op ⦋d⦌) x)).left.app (op ⦋k⦌)
        ⟨downStdSimplex y, hy'⟩ = A.map (stdSimplex.objEquiv y).op x := by
      refine (JoinData.congr_left_app hobjA _ hy' hy_pre).trans ?_
      refine (JoinData.precomp_left_app (join.homEquiv (join.inl A B))
        (yonedaEquiv.symm x) _ hy_pre).trans ?_
      exact (join.homEquiv_inl_left_app _ _).trans rfl
    have hyU_pre : y ∈
        (joinFiber ((join.homEquiv (join.inl (uliftFunctor.{u + 1, u}.obj A)
          (uliftFunctor.{u + 1, u}.obj B))).precomp (yonedaEquiv.symm u)).p 0).obj
          (op ⦋k⦌) := by
      rw [mem_joinFiber_iff, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const]
      intro j; rfl
    have h2 : ((join.homEquiv (join.inl (uliftFunctor.{u + 1, u}.obj A)
          (uliftFunctor.{u + 1, u}.obj B))).precomp
          (yonedaEquiv.symm u)).left.app (op ⦋k⦌) ⟨y, hyU_pre⟩ =
        ULift.up (A.map (stdSimplex.objEquiv y).op x) := by
      refine (JoinData.precomp_left_app _ _ y hyU_pre).trans ?_
      exact (join.homEquiv_inl_left_app _ _).trans rfl
    exact (congrArg ULift.up h1).trans h2.symm
  · cases k using SimplexCategory.rec with | _ k =>
    exfalso
    have hm := (mem_joinFiber_iff _ 1 y).1 hy 0
    change (liftStdSimplex ((join.objEquiv ((join.inl A B).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
      (downStdSimplex y))) 0 = 1 at hm
    rw [hobjA, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const] at hm
    have h0 : (liftStdSimplex
        ((const (stdSimplex.const 1 0 _) : Δ[d] ⟶ Δ[1]).app (op ⦋k⦌) (downStdSimplex y))) 0 =
        0 := rfl
    rw [h0] at hm; exact absurd hm (by decide)

@[simp]
lemma uliftJoinIso_inr (A B : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inr A B) ≫ (uliftJoinIso A B).hom =
      join.inr (uliftFunctor.{u + 1, u}.obj A) (uliftFunctor.{u + 1, u}.obj B) := by
  ext ⟨n⟩ u
  cases n using SimplexCategory.rec with | _ d =>
  let x : B _⦋d⦌ := u.down
  apply join.objEquiv.injective
  have hobjB : join.objEquiv ((join.inr A B).app (op ⦋d⦌) x) =
      (join.homEquiv (join.inr A B)).precomp (yonedaEquiv.symm x) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inr A B)) x
    rw [Equiv.symm_apply_apply] at h; rw [h, Equiv.apply_symm_apply]
  have hobjU : join.objEquiv ((join.inr (uliftFunctor.{u + 1, u}.obj A)
        (uliftFunctor.{u + 1, u}.obj B)).app (op ⦋d⦌) u) =
      (join.homEquiv (join.inr _ _)).precomp (yonedaEquiv.symm u) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inr (uliftFunctor.{u + 1, u}.obj A)
      (uliftFunctor.{u + 1, u}.obj B))) u
    rw [Equiv.symm_apply_apply] at h; rw [h, Equiv.apply_symm_apply]
  change join.objEquiv (join.objEquiv.symm (uliftJoinData ((join.inr A B).app (op ⦋d⦌) x))) =
    join.objEquiv ((join.inr (uliftFunctor.{u + 1, u}.obj A)
      (uliftFunctor.{u + 1, u}.obj B)).app (op ⦋d⦌) u)
  rw [Equiv.apply_symm_apply, hobjU]
  refine JoinData.ext ?_ (fun ⟨k⟩ y hy _ ↦ ?_) (fun ⟨k⟩ y hy _ ↦ ?_)
  · ext ⟨k⟩ z; cases k using SimplexCategory.rec with | _ k =>
    change liftStdSimplex ((join.objEquiv ((join.inr A B).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
      (downStdSimplex z)) = _
    rw [hobjB, JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.homEquiv_p,
      join.inr_π, join.inr_π, comp_const, comp_const]
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases k using SimplexCategory.rec with | _ k =>
    exfalso
    have hm := (mem_joinFiber_iff _ 0 y).1 hy 0
    change (liftStdSimplex ((join.objEquiv ((join.inr A B).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
      (downStdSimplex y))) 0 = 0 at hm
    rw [hobjB, JoinData.precomp_p, join.homEquiv_p, join.inr_π, comp_const] at hm
    have h1 : (liftStdSimplex
        ((const (stdSimplex.const 1 1 _) : Δ[d] ⟶ Δ[1]).app (op ⦋k⦌) (downStdSimplex y))) 0 =
        1 := rfl
    rw [h1] at hm; exact absurd hm (by decide)
  · cases k using SimplexCategory.rec with | _ k =>
    have hy' : downStdSimplex y ∈
        (joinFiber (join.objEquiv ((join.inr A B).app (op ⦋d⦌) x)).p 1).obj (op ⦋k⦌) := by
      rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 1 y).1 hy j
    have hy_pre : downStdSimplex y ∈
        (joinFiber ((join.homEquiv (join.inr A B)).precomp (yonedaEquiv.symm x)).p 1).obj
          (op ⦋k⦌) := hobjB ▸ hy'
    have h1 : (join.objEquiv ((join.inr A B).app (op ⦋d⦌) x)).right.app (op ⦋k⦌)
        ⟨downStdSimplex y, hy'⟩ = B.map (stdSimplex.objEquiv y).op x := by
      refine (JoinData.congr_right_app hobjB _ hy' hy_pre).trans ?_
      refine (JoinData.precomp_right_app (join.homEquiv (join.inr A B))
        (yonedaEquiv.symm x) _ hy_pre).trans ?_
      exact (join.homEquiv_inr_right_app _ _).trans rfl
    have hyU_pre : y ∈
        (joinFiber ((join.homEquiv (join.inr (uliftFunctor.{u + 1, u}.obj A)
          (uliftFunctor.{u + 1, u}.obj B))).precomp (yonedaEquiv.symm u)).p 1).obj
          (op ⦋k⦌) := by
      rw [mem_joinFiber_iff, JoinData.precomp_p, join.homEquiv_p, join.inr_π, comp_const]
      intro j; rfl
    have h2 : ((join.homEquiv (join.inr (uliftFunctor.{u + 1, u}.obj A)
          (uliftFunctor.{u + 1, u}.obj B))).precomp
          (yonedaEquiv.symm u)).right.app (op ⦋k⦌) ⟨y, hyU_pre⟩ =
        ULift.up (B.map (stdSimplex.objEquiv y).op x) := by
      refine (JoinData.precomp_right_app _ _ y hyU_pre).trans ?_
      exact (join.homEquiv_inr_right_app _ _).trans rfl
    exact (congrArg ULift.up h1).trans h2.symm

/-- Canonical isomorphism `uliftFunctor.obj (join K Δ[0]) ≅ join (uliftFunctor.obj K) Δ[0]`. -/
noncomputable def uliftRightConeIso (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.obj (join K Δ[0]) ≅ join (uliftFunctor.{u + 1, u}.obj K) Δ[0] :=
  uliftJoinIso K Δ[0] ≪≫ joinMapIso (Iso.refl _) uliftStdSimplexZeroIso

@[simp]
lemma uliftRightConeIso_inl (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inl K Δ[0]) ≫ (uliftRightConeIso K).hom =
      join.inl (uliftFunctor.{u + 1, u}.obj K) Δ[0] := by
  dsimp [uliftRightConeIso, joinMapIso]
  rw [← Category.assoc, uliftJoinIso_inl, join.inl_map, Category.id_comp]

@[simp]
lemma uliftRightConeIso_inr (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inr K Δ[0]) ≫ (uliftRightConeIso K).hom =
      uliftStdSimplexZeroIso.hom ≫ join.inr (uliftFunctor.{u + 1, u}.obj K) Δ[0] := by
  dsimp [uliftRightConeIso, joinMapIso]
  rw [← Category.assoc, uliftJoinIso_inr, join.inr_map]

/-- Canonical isomorphism `uliftFunctor.obj (join Δ[0] K) ≅ join Δ[0] (uliftFunctor.obj K)`. -/
noncomputable def uliftLeftConeIso (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.obj (join Δ[0] K) ≅ join Δ[0] (uliftFunctor.{u + 1, u}.obj K) :=
  uliftJoinIso Δ[0] K ≪≫ joinMapIso uliftStdSimplexZeroIso (Iso.refl _)

@[simp]
lemma uliftLeftConeIso_inl (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inl Δ[0] K) ≫ (uliftLeftConeIso K).hom =
      uliftStdSimplexZeroIso.hom ≫ join.inl Δ[0] (uliftFunctor.{u + 1, u}.obj K) := by
  dsimp [uliftLeftConeIso, joinMapIso]
  rw [← Category.assoc, uliftJoinIso_inl, join.inl_map]

@[simp]
lemma uliftLeftConeIso_inr (K : SSet.{u}) :
    uliftFunctor.{u + 1, u}.map (join.inr Δ[0] K) ≫ (uliftLeftConeIso K).hom =
      join.inr Δ[0] (uliftFunctor.{u + 1, u}.obj K) := by
  dsimp [uliftLeftConeIso, joinMapIso]
  rw [← Category.assoc, uliftJoinIso_inr, join.inr_map, Category.id_comp]

/-- The cone vertex `join.inr K Δ[0] (0)` is a terminal vertex of the right cone `join K Δ[0]`. -/
theorem isTerminalVertex_join_inr (K : SSet.{u}) :
    (join K Δ[0]).IsTerminalVertex
      ((join.inr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [isTerminalVertex_iff]
  intro n σ₀ hlast
  let d₀ := join.homEquiv σ₀
  have hp₀_last : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
      (yonedaEquiv (boundary.ι 0 ≫ d₀.p)) = stdSimplex.obj₀Equiv.symm 1 := by
    have h1 := congrArg ((join.π K Δ[0]).app (op ⦋0⦌)) hlast
    rw [NatTrans.naturality_apply (join.π K Δ[0])
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (yonedaEquiv (boundary.ι 0 ≫ σ₀)),
      ← yonedaEquiv_comp, Category.assoc, ← join.homEquiv_p σ₀] at h1
    rw [h1, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join.inr_π]
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  obtain ⟨p, hp⟩ :=
    (isTerminalVertex_iff (stdSimplex.obj₀Equiv.symm 1)).1 (stdSimplex.isTerminalVertex_last 1)
      d₀.p hp₀_last
  have hp_last : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) =
      stdSimplex.obj₀Equiv.symm 1 := by
    have hδ0 : stdSimplex.obj₀Equiv.{u}.symm (Fin.last (n + 1)) =
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
          (yonedaEquiv (boundary.ι 0 ≫ ∂Δ[n + 1].ι)) := by
      refine stdSimplex.ext _ _ fun t ↦ ?_
      rw [Fin.eq_zero t]
      change Fin.last (n + 1) = (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom (Fin.last n)
      simp [SimplexCategory.δ]
    rw [hδ0, NatTrans.naturality_apply, ← yonedaEquiv_comp, Category.assoc, ← hp]
    exact hp₀_last
  have hfib_le : joinFiber p 0 ≤ ∂Δ[n + 1] := by
    rintro ⟨m⟩ x hx
    cases m using SimplexCategory.rec with | _ k =>
    rw [mem_boundary_iff_notMem_range]
    refine ⟨Fin.last (n + 1), ?_⟩
    rintro ⟨j, hj⟩
    have hx0 : p.app (op ⦋k⦌) x j = 0 := (mem_joinFiber_iff p 0 x).1 hx j
    have hv_eq : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x =
        stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) := by
      refine stdSimplex.ext _ _ fun t ↦ ?_
      change x j = Fin.last (n + 1); exact hj
    have hval := NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x
    rw [hv_eq, hp_last] at hval
    have h01 : (0 : Fin 2) = 1 := by
      have h' := congrArg (fun s : Δ[1] _⦋0⦌ ↦ s 0) hval
      exact hx0.symm.trans h'.symm
    exact absurd h01 (by decide)
  let j_le : (joinFiber p 0 : SSet.{u}) ⟶ (joinFiber d₀.p 0 : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.homOfLE hfib_le) (by
      rintro ⟨m⟩ _ ⟨x, rfl⟩
      cases m using SimplexCategory.rec with | _ k =>
      rw [mem_joinFiber_iff]; intro j
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hp.symm (op ⦋k⦌))
        ((Subcomplex.homOfLE hfib_le).app (op ⦋k⦌) x)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      rw [← h]
      exact (mem_joinFiber_iff p 0 x.1).1 x.2 j)
  refine ⟨join.homEquiv.symm
    { p := p
      left := j_le ≫ d₀.left
      right := stdSimplex.isTerminalObj₀.from _ }, ?_⟩
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, Equiv.apply_symm_apply]
  refine JoinData.ext hp (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · cases m using SimplexCategory.rec with | _ k =>
    rw [JoinData.precomp_left_app]
    exact congrArg (d₀.left.app (op ⦋k⦌)) (Subtype.ext rfl)
  · cases m using SimplexCategory.rec with | _ k =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

end UliftJoinAndTerminal

/-! ### 3. Weak contractibility from nullhomotopic finite subcomplexes -/

section WeakEquivNullhomotopic

/-- If `P` has nonempty geometric realization and every finite subcomplex `A ≤ P` has a
nullhomotopic realization inclusion `|A| → |P|`, then `P ⟶ Δ[0]` is a weak equivalence. -/
theorem weakEquivalence_terminal_of_forall_nullhomotopic (P : SSet.{u}) (hP_ne : Nonempty |P|)
    (hnull : ∀ (A : P.Subcomplex) [(A : SSet.{u}).Finite], (toTop.map A.ι).hom.Nullhomotopic) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from P) := by
  rw [modelCategoryQuillen.weakEquivalence_iff, ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
  have hΔ_sub : Subsingleton |(Δ[0] : SSet.{u})| := subsingleton_toTop_stdSimplex_zero
  refine ⟨fun y ↦ ⟨hP_ne.some, hΔ_sub.elim _ y ▸ Joined.refl _⟩, fun a b _ ↦ ?_, fun n x ↦ ?_⟩
  · obtain ⟨A, hAfin, hab⟩ :=
      sf_ex_fin_subcx_of_isCompact P
        (Set.Finite.isCompact (Set.toFinite ({a, b} : Set |P|)))
    obtain ⟨a', ha'⟩ := hab (Set.mem_insert a {b})
    obtain ⟨b', hb'⟩ := hab (Set.mem_insert_of_mem a (Set.mem_singleton b))
    obtain ⟨c, ⟨H⟩⟩ := hnull A
    exact ⟨((H.evalAt a').cast ha'.symm rfl).trans ((H.evalAt b').cast hb'.symm rfl).symm⟩
  · have hsub_tgt : Subsingleton (HomotopyGroup (Fin (n + 1)) |(Δ[0] : SSet.{u})|
        (toTop.map (stdSimplex.isTerminalObj₀.from P) x)) :=
      HomotopyGroup.subsingleton_of_subsingleton
    suffices hsub_src : Subsingleton (HomotopyGroup (Fin (n + 1)) |P| x) by
      exact ⟨fun _ _ _ ↦ hsub_src.elim _ _, fun y ↦ ⟨1, hsub_tgt.elim _ y⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    suffices htriv : ∀ w : HomotopyGroup (Fin (n + 1)) |P| x, w = 1 by
      exact (htriv u).trans (htriv v).symm
    intro w
    induction w using Quotient.inductionOn with | h g =>
    obtain ⟨A, hAfin, hg⟩ :=
      sf_ex_fin_subcx_of_isCompact P (isCompact_range g.1.continuous)
    have hEmb : Topology.IsEmbedding (toTop.map A.ι) :=
      (isClosedEmbedding_toTop_map_of_mono A.ι).isEmbedding
    have hx_mem : x ∈ Set.range (toTop.map A.ι) := by
      have h0 : g.1 (fun _ ↦ (0 : unitInterval)) = x :=
        g.2 (fun _ ↦ (0 : unitInterval)) (by simp [Cube.boundary])
      exact h0 ▸ hg ⟨fun _ ↦ (0 : unitInterval), rfl⟩
    obtain ⟨a₀, ha₀⟩ := hx_mem
    have hlift_fun : ∀ t : Fin (n + 1) → unitInterval, ∃ a : |A|, toTop.map A.ι a = g.1 t :=
      fun t ↦ hg ⟨t, rfl⟩
    let gA_fun : (Fin (n + 1) → unitInterval) → |A| := fun t ↦ (hlift_fun t).choose
    have hgA_spec : ∀ t, toTop.map A.ι (gA_fun t) = g.1 t := fun t ↦ (hlift_fun t).choose_spec
    have hgA_cont : Continuous gA_fun := by
      rw [hEmb.continuous_iff]
      have heq : (toTop.map A.ι ∘ gA_fun) = g.1 := funext hgA_spec
      rw [heq]; exact g.1.continuous
    let gA : GenLoop (Fin (n + 1)) |A| a₀ :=
      ⟨⟨gA_fun, hgA_cont⟩,
        fun t ht ↦ hEmb.injective ((hgA_spec t).trans ((g.2 t ht).trans ha₀.symm))⟩
    have hg_eq : GenLoop.map (toTop.map A.ι).hom ha₀ gA = g := by
      ext t; rw [GenLoop.map_apply]; exact hgA_spec t
    have h1 : (⟦g⟧ : HomotopyGroup (Fin (n + 1)) |P| x) =
        HomotopyGroup.map (toTop.map A.ι).hom ha₀ ⟦gA⟧ := by
      rw [HomotopyGroup.map_mk, hg_eq]
    rw [h1]
    exact HomotopyGroup.map_eq_one_of_nullhomotopic (hnull A) ha₀ ⟦gA⟧

end WeakEquivNullhomotopic

/-! ### 4. Ordinal filtration of the nerve of a regular cardinal -/

section OrdinalNerve

variable (κ : Cardinal.{u})

/-- The nerve of the well-ordered type `κ.ord.ToType`. -/
noncomputable abbrev OrdNerve : SSet.{u} := nerve κ.ord.ToType

/-- For a regular cardinal `κ`, the nerve of `κ.ord.ToType` is `κ`-filtered. -/
lemma isCardinalFiltered_ordNerve (hκ : κ.IsRegular) :
    (OrdNerve κ).IsCardinalFiltered κ := by
  rw [isCardinalFiltered_nerve_iff]
  intro s hs
  have hlt : Cardinal.mk s < κ.ord.cof := by
    rw [hκ.cof_ord]
    exact (hasCardinalLT_iff_cardinal_mk_lt s κ).1 hs
  have hsup : ⨆ x : s, x.1.toOrd.1 < κ.ord :=
    Ordinal.iSup_lt_of_lt_cof hlt fun x ↦ x.1.toOrd.2
  refine ⟨Ordinal.ToType.mk ⟨⨆ x : s, x.1.toOrd.1, hsup⟩, fun a ha ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.le_iff_le, OrderIso.symm_apply_apply]
  exact Ordinal.le_iSup (fun x : s ↦ x.1.toOrd.1) ⟨a, ha⟩

/-- The subcomplex of `OrdNerve κ` consisting of simplices whose vertices all lie strictly below
`β`. -/
@[expose] noncomputable def ordSub (β : Ordinal.{u}) : (OrdNerve κ).Subcomplex where
  obj n := Set.ofPred fun s : (OrdNerve κ).obj n ↦
    ∀ i : Fin (n.unop.len + 1), (s.obj i).toOrd.1 < β
  map f _ hs i := hs (f.unop.toOrderHom i)

@[simp]
lemma mem_ordSub_iff (β : Ordinal.{u}) (n : SimplexCategoryᵒᵖ) (s : (OrdNerve κ).obj n) :
    s ∈ (ordSub κ β).obj n ↔ ∀ i : Fin (n.unop.len + 1), (s.obj i).toOrd.1 < β := Iff.rfl

lemma ordSub_mono {α β : Ordinal.{u}} (h : α ≤ β) :
    ordSub κ α ≤ ordSub κ β :=
  fun _ _ hs i ↦ (hs i).trans_le h

lemma ordSub_zero_isEmpty (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((ordSub κ 0 : SSet.{u}).obj n) :=
  ⟨fun s ↦ not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ _) (s.2 0)⟩

lemma ordSub_top_eq : ordSub κ κ.ord = ⊤ := by
  ext n s
  exact ⟨fun _ ↦ Set.mem_univ _, fun _ i ↦ (s.obj i).toOrd.2⟩

/-- The element of `κ.ord.ToType` corresponding to an ordinal `γ < κ.ord`. -/
noncomputable def ordVertex (γ : Ordinal.{u}) (hγ : γ < κ.ord) : κ.ord.ToType :=
  Ordinal.ToType.mk ⟨γ, hγ⟩

@[simp]
lemma ordVertex_toOrd (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    (ordVertex κ γ hγ).toOrd.1 = γ :=
  congrArg Subtype.val (OrderIso.symm_apply_apply Ordinal.ToType.mk ⟨γ, hγ⟩)

/-- The `0`-simplex of `ordSub κ β` corresponding to `γ < β` (`γ < κ.ord`). -/
@[expose] noncomputable def ordSubVertex (γ β : Ordinal.{u}) (hγ : γ < κ.ord) (hγβ : γ < β) :
    (ordSub κ β : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (ordVertex κ γ hγ), fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i; subst hi
    change (ordVertex κ γ hγ).toOrd.1 < β
    rwa [ordVertex_toOrd]⟩

@[simp]
lemma ordSubVertex_val (γ β : Ordinal.{u}) (hγ : γ < κ.ord) (hγβ : γ < β) :
    (ordSubVertex κ γ β hγ hγβ).1 = nerveEquiv.symm (ordVertex κ γ hγ) := rfl

private noncomputable def ordSubSuccData (γ : Ordinal.{u}) :
    JoinData (ordSub κ (Order.succ γ) : SSet.{u}) (ordSub κ γ : SSet.{u}) Δ[0] := by
  classical
  let p : (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ Δ[1] :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if (s.1.obj i).toOrd.1 < γ then 0 else 1, fun i j hij ↦ by
            by_cases hi : (s.1.obj i).toOrd.1 < γ
            · simp [hi]
            · have hj : ¬ (s.1.obj j).toOrd.1 < γ := fun hlt ↦ hi (lt_of_le_of_lt
                (show (s.1.obj i).toOrd.1 ≤ (s.1.obj j).toOrd.1 from
                  Ordinal.ToType.mk.symm.monotone (s.1.monotone hij)) hlt)
              simp [hi, hj]⟩)
      naturality := fun m n f ↦ by
        ext s
        cases m using Opposite.rec with | _ m =>
        cases n using Opposite.rec with | _ n =>
        cases m using SimplexCategory.rec with | _ d₁ =>
        cases n using SimplexCategory.rec with | _ d₂ =>
        exact stdSimplex.ext _ _ fun _ ↦ rfl }
  exact
    { p := p
      left :=
        { app := fun n ↦ TypeCat.ofHom fun s ↦
            ⟨s.1.1, fun i ↦ by
              cases n using Opposite.rec with | _ n =>
              cases n using SimplexCategory.rec with | _ d =>
              have h0 := (mem_joinFiber_iff p 0 s.1).1 s.2 i
              change (if (s.1.1.obj i).toOrd.1 < γ then (0 : Fin 2) else 1) = 0 at h0
              by_contra hnot
              rw [ite_eq_right hnot] at h0
              exact absurd h0 (by decide)⟩
          naturality := fun _ _ _ ↦ rfl }
      right := stdSimplex.isTerminalObj₀.from _ }

private noncomputable def ordSubSuccHom (γ : Ordinal.{u}) :
    (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ join (ordSub κ γ : SSet.{u}) Δ[0] :=
  join.homEquiv.symm (ordSubSuccData κ γ)

private noncomputable def ordSubSuccInv (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    join (ordSub κ γ : SSet.{u}) Δ[0] ⟶ (ordSub κ (Order.succ γ) : SSet.{u}) := by
  classical
  let f : join (ordSub κ γ : SSet.{u}) Δ[0] ⟶ OrdNerve κ :=
    nerve.homOfVertex
      (fun v ↦
        if hv : v ∈ (joinFiber (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p 0).obj (op ⦋0⦌) then
          nerveEquiv (((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).left.app (op ⦋0⦌) ⟨v, hv⟩).1)
        else ordVertex κ γ hγ)
      (fun v w e ↦ by
        by_cases hw : w ∈ (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌)
        · have he := join.edge_mem_joinFiber_zero e hw
          have hv : v ∈ (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌) := by
            rw [← e.src_eq]
            exact (joinFiber (join.univ _ Δ[0]).p 0).map (SimplexCategory.δ 1).op he
          rw [dite_eq_left hv, dite_eq_left hw]
          exact nerve.le_of_edge (ordSub κ γ).ι
            ((e.toSubcomplex _ he).map (join.univ _ Δ[0]).left)
        · rw [dite_eq_right hw]
          by_cases hv : v ∈ (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌)
          · rw [dite_eq_left hv]
            rw [← Ordinal.ToType.mk.symm.le_iff_le]
            change (nerveEquiv (((join.univ _ Δ[0]).left.app (op ⦋0⦌) ⟨v, hv⟩).1)).toOrd.1 ≤
              (ordVertex κ γ hγ).toOrd.1
            rw [ordVertex_toOrd]
            exact le_of_lt (((join.univ _ Δ[0]).left.app (op ⦋0⦌) ⟨v, hv⟩).2 0)
          · rw [dite_eq_right hv])
  refine Subcomplex.lift f ?_
  rintro ⟨n⟩ _ ⟨x, rfl⟩ i
  rw [nerve.homOfVertex_app_obj]
  by_cases hv :
      (join (ordSub κ γ : SSet.{u}) Δ[0]).map (SimplexCategory.const ⦋0⦌ n i).op x ∈
        (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌)
  · rw [dite_eq_left hv]
    exact (((join.univ _ Δ[0]).left.app (op ⦋0⦌) ⟨_, hv⟩).2 0).trans (Order.lt_succ γ)
  · rw [dite_eq_right hv, ordVertex_toOrd]
    exact Order.lt_succ γ

private lemma ordSubSuccInv_nerveEquiv_of_mem (γ : Ordinal.{u}) (hγ : γ < κ.ord)
    (v : (join (ordSub κ γ : SSet.{u}) Δ[0]) _⦋0⦌)
    (hv : v ∈ (joinFiber (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p 0).obj (op ⦋0⦌)) :
    nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌) v).1) =
      nerveEquiv (((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).left.app (op ⦋0⦌) ⟨v, hv⟩).1) := by
  classical
  change nerveEquiv ((nerve.homOfVertex _ _).app (op ⦋0⦌) v) = _
  rw [nerve.nerveEquiv_homOfVertex_app, dite_eq_left hv]

private lemma ordSubSuccInv_nerveEquiv_of_not_mem (γ : Ordinal.{u}) (hγ : γ < κ.ord)
    (v : (join (ordSub κ γ : SSet.{u}) Δ[0]) _⦋0⦌)
    (hv : v ∉ (joinFiber (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p 0).obj (op ⦋0⦌)) :
    nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌) v).1) = ordVertex κ γ hγ := by
  classical
  change nerveEquiv ((nerve.homOfVertex _ _).app (op ⦋0⦌) v) = _
  rw [nerve.nerveEquiv_homOfVertex_app, dite_eq_right hv]

private lemma ordSubSuccInv_inl (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    join.inl (ordSub κ γ : SSet.{u}) Δ[0] ≫ ordSubSuccInv κ γ hγ =
      Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ)) := by
  rw [← cancel_mono (ordSub κ (Order.succ γ)).ι, Category.assoc]
  apply nerve.hom_ext_of_preorder
  intro x
  change nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌)
    ((join.inl (ordSub κ γ : SSet.{u}) Δ[0]).app (op ⦋0⦌) x)).1) = nerveEquiv x.1
  have hx : (join.inl (ordSub κ γ : SSet.{u}) Δ[0]).app (op ⦋0⦌) x ∈
      (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌) :=
    join.range_inl_le_joinFiber _ Δ[0] _ ⟨x, rfl⟩
  rw [ordSubSuccInv_nerveEquiv_of_mem κ γ hγ _ hx, join.univ_left_app_inl_app]

private lemma ordSubSuccInv_inr (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    join.inr (ordSub κ γ : SSet.{u}) Δ[0] ≫ ordSubSuccInv κ γ hγ =
      const (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ)) := by
  rw [← cancel_mono (ordSub κ (Order.succ γ)).ι, Category.assoc]
  apply nerve.hom_ext_of_preorder
  intro x
  change nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌)
    ((join.inr (ordSub κ γ : SSet.{u}) Δ[0]).app (op ⦋0⦌) x)).1) =
    nerveEquiv (nerveEquiv.symm (ordVertex κ γ hγ))
  have hx : (join.inr (ordSub κ γ : SSet.{u}) Δ[0]).app (op ⦋0⦌) x ∉
      (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌) := by
    intro hmem
    have h0 := (mem_joinFiber_iff _ 0 _).1 hmem 0
    have h1 : ((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p.app (op ⦋0⦌)
        ((join.inr _ Δ[0]).app (op ⦋0⦌) x)) 0 = 1 := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join.univ_p, join.inr_π]; rfl
    rw [h1] at h0; exact absurd h0 (by decide)
  rw [ordSubSuccInv_nerveEquiv_of_not_mem κ γ hγ _ hx]
  exact (Equiv.apply_symm_apply nerveEquiv _).symm

private noncomputable def ordSubSuccIso (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    (ordSub κ (Order.succ γ) : SSet.{u}) ≅ join (ordSub κ γ : SSet.{u}) Δ[0] where
  hom := ordSubSuccHom κ γ
  inv := ordSubSuccInv κ γ hγ
  hom_inv_id := by
    rw [← cancel_mono (ordSub κ (Order.succ γ)).ι, Category.id_comp, Category.assoc]
    apply nerve.hom_ext_of_preorder
    intro x
    change nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌)
      ((ordSubSuccHom κ γ).app (op ⦋0⦌) x)).1) = nerveEquiv x.1
    by_cases hx : (ordSubSuccHom κ γ).app (op ⦋0⦌) x ∈
        (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌)
    · rw [ordSubSuccInv_nerveEquiv_of_mem κ γ hγ _ hx]
      have hL := JoinData.precomp_left_app (join.univ (ordSub κ γ : SSet.{u}) Δ[0])
        (ordSubSuccHom κ γ) x (by
          rw [mem_joinFiber_iff]; intro j; rw [Fin.eq_zero j]
          exact (mem_joinFiber_iff _ 0 _).1 hx 0)
      have heq : (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).precomp (ordSubSuccHom κ γ) =
          join.homEquiv (ordSubSuccHom κ γ) := (join.homEquiv_apply _).symm
      have hmem1 : x ∈ (joinFiber (join.homEquiv (ordSubSuccHom κ γ)).p 0).obj (op ⦋0⦌) := by
        rw [← heq, mem_joinFiber_iff]; intro j; rw [Fin.eq_zero j]
        exact (mem_joinFiber_iff _ 0 _).1 hx 0
      have hL2 := JoinData.congr_left_app heq x
        (by rw [mem_joinFiber_iff]; intro j; rw [Fin.eq_zero j]
            exact (mem_joinFiber_iff _ 0 _).1 hx 0) hmem1
      change nerveEquiv (((join.univ _ Δ[0]).left.app (op ⦋0⦌) ⟨_, hx⟩).1) = nerveEquiv x.1
      have hsub : (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).left.app (op ⦋0⦌) ⟨_, hx⟩ =
          (join.homEquiv (ordSubSuccHom κ γ)).left.app (op ⦋0⦌) ⟨x, hmem1⟩ :=
        hL.symm.trans hL2
      rw [hsub]
      have hdata : join.homEquiv (ordSubSuccHom κ γ) = ordSubSuccData κ γ :=
        Equiv.apply_symm_apply join.homEquiv (ordSubSuccData κ γ)
      have hmem2 : x ∈ (joinFiber (ordSubSuccData κ γ).p 0).obj (op ⦋0⦌) := hdata ▸ hmem1
      have h4 := JoinData.congr_left_app hdata x hmem1 hmem2
      exact congrArg (fun u : (ordSub κ γ : SSet.{u}) _⦋0⦌ ↦ nerveEquiv u.1) h4
    · rw [ordSubSuccInv_nerveEquiv_of_not_mem κ γ hγ _ hx]
      have hnotlt : ¬ (x.1.obj 0).toOrd.1 < γ := by
        intro hlt
        apply hx
        rw [mem_joinFiber_iff]; intro j; rw [Fin.eq_zero j]
        have hp : ((join.univ _ Δ[0]).p.app (op ⦋0⦌) ((ordSubSuccHom κ γ).app (op ⦋0⦌) x)) 0 =
            ((join.homEquiv (ordSubSuccHom κ γ)).p.app (op ⦋0⦌) x) 0 := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join.univ_p, join.homEquiv_p]
        rw [hp]
        dsimp only [ordSubSuccHom]
        rw [Equiv.apply_symm_apply]
        change (if (x.1.obj 0).toOrd.1 < γ then (0 : Fin 2) else 1) = 0
        rw [ite_eq_left hlt]
      have hle : (x.1.obj 0).toOrd.1 ≤ γ := Order.lt_succ_iff.1 (x.2 0)
      have heq_ord : (x.1.obj 0).toOrd.1 = γ := le_antisymm hle (not_lt.1 hnotlt)
      change ordVertex κ γ hγ = x.1.obj 0
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      rw [ordVertex_toOrd, heq_ord]
  inv_hom_id := by
    apply join.homEquiv.injective
    rw [join.homEquiv_comp, join.homEquiv_id]
    have hp_eq : ((join.homEquiv (ordSubSuccHom κ γ)).precomp (ordSubSuccInv κ γ hγ)).p =
        (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p := by
      ext ⟨n⟩ x
      cases n using SimplexCategory.rec with | _ d =>
      refine stdSimplex.ext _ _ fun i ↦ ?_
      have hvi : (((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1.obj i) =
          nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌)
            ((join _ Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)).1) := by
        have hnat := NatTrans.naturality_apply (ordSubSuccInv κ γ hγ ≫
          (ordSub κ (Order.succ γ)).ι) (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x
        exact congrArg nerveEquiv hnat.symm
      have hpi : ((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p.app (op ⦋d⦌) x) i =
          ((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p.app (op ⦋0⦌)
            ((join _ Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)) 0 :=
        (congrArg (fun s : Δ[1] _⦋0⦌ ↦ s 0)
          (NatTrans.naturality_apply (join.univ _ Δ[0]).p
            (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)).symm
      refine Eq.trans ?_ hpi.symm
      change ((join.homEquiv (ordSubSuccHom κ γ)).p.app (op ⦋d⦌)
          ((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x)) i = _
      dsimp only [ordSubSuccHom]
      rw [Equiv.apply_symm_apply]
      change (if (((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1.obj i).toOrd.1 < γ then
          (0 : Fin 2) else 1) = _
      by_cases hv : (join (ordSub κ γ : SSet.{u}) Δ[0]).map
            (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x ∈
          (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌)
      · have hlt : (((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1.obj i).toOrd.1 < γ := by
          rw [hvi, ordSubSuccInv_nerveEquiv_of_mem κ γ hγ _ hv]
          exact ((join.univ _ Δ[0]).left.app (op ⦋0⦌) ⟨_, hv⟩).2 0
        rw [ite_eq_left hlt]
        exact ((mem_joinFiber_iff _ 0 _).1 hv 0).symm
      · have hnotlt : ¬ (((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1.obj i).toOrd.1 < γ := by
          rw [hvi, ordSubSuccInv_nerveEquiv_of_not_mem κ γ hγ _ hv, ordVertex_toOrd]
          exact lt_irrefl γ
        rw [ite_eq_right hnotlt]
        generalize hval : ((join.univ (ordSub κ γ : SSet.{u}) Δ[0]).p.app (op ⦋0⦌)
          ((join _ Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)) 0 = e
        fin_cases e
        · exfalso; apply hv; rw [mem_joinFiber_iff]; intro t; rw [Fin.eq_zero t]; exact hval
        · rfl
    refine JoinData.ext hp_eq (fun ⟨n⟩ x hx₁ hx₂ ↦ ?_) (fun ⟨n⟩ _ _ _ ↦ ?_)
    · cases n using SimplexCategory.rec with | _ d =>
      rw [JoinData.precomp_left_app]
      apply Subtype.ext
      apply nerve.ext_of_isThin
      funext i
      have hdata : join.homEquiv (ordSubSuccHom κ γ) = ordSubSuccData κ γ :=
        Equiv.apply_symm_apply join.homEquiv (ordSubSuccData κ γ)
      have hmem1 : (ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x ∈
          (joinFiber (join.homEquiv (ordSubSuccHom κ γ)).p 0).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro j
        exact (mem_joinFiber_iff _ 0 x).1 hx₁ j
      have hmem2 : (ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x ∈
          (joinFiber (ordSubSuccData κ γ).p 0).obj (op ⦋d⦌) := hdata ▸ hmem1
      have h4 := JoinData.congr_left_app hdata ((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x)
        hmem1 hmem2
      have hval : ((join.homEquiv (ordSubSuccHom κ γ)).left.app (op ⦋d⦌)
          ⟨(ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x, hmem1⟩).1 =
          ((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1 :=
        congrArg (fun u : (ordSub κ γ : SSet.{u}) _⦋d⦌ ↦ u.1) h4
      rw [hval]
      have hvi : (((ordSubSuccInv κ γ hγ).app (op ⦋d⦌) x).1.obj i) =
          nerveEquiv (((ordSubSuccInv κ γ hγ).app (op ⦋0⦌)
            ((join _ Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)).1) :=
        congrArg nerveEquiv (NatTrans.naturality_apply (ordSubSuccInv κ γ hγ ≫
          (ordSub κ (Order.succ γ)).ι) (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x).symm
      have hv : (join (ordSub κ γ : SSet.{u}) Δ[0]).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x ∈
          (joinFiber (join.univ _ Δ[0]).p 0).obj (op ⦋0⦌) :=
        (joinFiber (join.univ _ Δ[0]).p 0).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op hx₂
      rw [hvi, ordSubSuccInv_nerveEquiv_of_mem κ γ hγ _ hv]
      have hnat := NatTrans.naturality_apply (join.univ (ordSub κ γ : SSet.{u}) Δ[0]).left
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨x, hx₂⟩
      exact congrArg (fun s : (ordSub κ γ : SSet.{u}) _⦋0⦌ ↦ nerveEquiv s.1) hnat
    · cases n using SimplexCategory.rec with | _ d =>
      exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- Canonical isomorphism `uliftFunctor.obj (ordSub κ (Order.succ γ)) ≅ join (uliftFunctor.obj
(ordSub κ γ)) Δ[0]`. -/
noncomputable def uliftOrdSubSuccIso (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) ≅
      join (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) Δ[0] :=
  uliftFunctor.{u + 1, u}.mapIso (ordSubSuccIso κ γ hγ) ≪≫ uliftRightConeIso (ordSub κ γ : SSet.{u})

@[simp]
lemma uliftOrdSubSuccIso_inl (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    join.inl (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) Δ[0] ≫
        (uliftOrdSubSuccIso κ γ hγ).inv =
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) := by
  rw [Iso.comp_inv_eq]
  dsimp [uliftOrdSubSuccIso]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← ordSubSuccInv_inl κ γ hγ,
    Category.assoc,
    show (ordSubSuccInv κ γ hγ ≫ (ordSubSuccIso κ γ hγ).hom) = 𝟙 _ from
      (ordSubSuccIso κ γ hγ).inv_hom_id,
    Category.comp_id, uliftRightConeIso_inl]

@[simp]
lemma uliftOrdSubSuccIso_inr (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    join.inr (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u})) Δ[0] ≫
        (uliftOrdSubSuccIso κ γ hγ).inv =
      const (ULift.up (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ))) := by
  rw [Iso.comp_inv_eq]
  dsimp [uliftOrdSubSuccIso]
  have h1 : const (ULift.up (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ))) =
      uliftStdSimplexZeroIso.inv ≫
        uliftFunctor.{u + 1, u}.map
          (const (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ))) := by
    ext ⟨n⟩ x; cases n using SimplexCategory.rec with | _ d => rfl
  rw [h1, ← ordSubSuccInv_inr κ γ hγ, Category.assoc,
    ← CategoryTheory.Functor.map_comp_assoc,
    show (join.inr (ordSub κ γ : SSet.{u}) Δ[0] ≫ ordSubSuccInv κ γ hγ) ≫
        (ordSubSuccIso κ γ hγ).hom = join.inr _ Δ[0] by
      rw [Category.assoc]
      exact (congrArg (join.inr _ Δ[0] ≫ ·) (ordSubSuccIso κ γ hγ).inv_hom_id).trans
        (Category.comp_id _),
    uliftRightConeIso_inr, Iso.inv_hom_id_assoc]

/-- The top vertex `γ` is a terminal vertex of `uliftFunctor.obj (ordSub κ (Order.succ γ))`. -/
lemma isTerminalVertex_uliftOrdSubSucc (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    (uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u})).IsTerminalVertex
      (ULift.up (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ))) := by
  have hterm := isTerminalVertex_join_inr (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}))
  rw [← isTerminalVertex_iff_of_iso (uliftOrdSubSuccIso κ γ hγ).symm] at hterm
  have hv : ((uliftOrdSubSuccIso κ γ hγ).inv).app (op ⦋0⦌)
      ((join.inr _ Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      ULift.up (ordSubVertex κ γ (Order.succ γ) hγ (Order.lt_succ γ)) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, uliftOrdSubSuccIso_inr]
    rfl
  exact hv ▸ hterm

/-! ### 5. Transfinite recursion on `ordSub κ` -/

private lemma eq_of_ordSub_zero {κ : Cardinal.{u}} {E : SSet.{u + 1}}
    (f g : uliftFunctor.{u + 1, u}.obj (ordSub κ 0 : SSet.{u}) ⟶ E) : f = g := by
  ext n ⟨x⟩
  exact (ordSub_zero_isEmpty κ n).elim x

private def emptyOrdSubMap (κ : Cardinal.{u}) (E : SSet.{u + 1}) :
    uliftFunctor.{u + 1, u}.obj (ordSub κ 0 : SSet.{u}) ⟶ E where
  app n := TypeCat.ofHom fun x ↦ (ordSub_zero_isEmpty κ n).elim x.down
  naturality _ _ _ := by ext ⟨x⟩; exact (ordSub_zero_isEmpty κ _).elim x

private lemma exists_ordSub_lt_of_isSuccLimit {κ : Cardinal.{u}} {β : Ordinal.{u}}
    (hlim : Order.IsSuccLimit β) (n : SimplexCategoryᵒᵖ) (s : (ordSub κ β : SSet.{u}).obj n) :
    ∃ α : Ordinal.{u}, ∃ _hα : α < β, s.1 ∈ (ordSub κ α).obj n := by
  cases n using Opposite.rec with | _ n =>
  cases n using SimplexCategory.rec with | _ d =>
  refine ⟨Order.succ (s.1.obj (Fin.last d)).toOrd.1, hlim.succ_lt (s.2 (Fin.last d)), fun i ↦ ?_⟩
  exact lt_of_le_of_lt
    (Ordinal.ToType.mk.symm.monotone (s.1.monotone (Fin.le_last i))) (Order.lt_succ _)

private noncomputable def glueLimit {κ : Cardinal.{u}} {E : SSet.{u + 1}}
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β)
    (F : ∀ (α : Ordinal.{u}), α < β →
      (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E))
    (hcompat : ∀ (α₁ α₂ : Ordinal.{u}) (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < β),
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ h₁₂)) ≫ F α₂ h₂ =
        F α₁ (h₁₂.trans_lt h₂)) :
    uliftFunctor.{u + 1, u}.obj (ordSub κ β : SSet.{u}) ⟶ E := by
  have hindep : ∀ (n : SimplexCategoryᵒᵖ) (s : (OrdNerve κ).obj n)
      (α₁ α₂ : Ordinal.{u}) (hα₁ : α₁ < β) (hα₂ : α₂ < β)
      (hs₁ : s ∈ (ordSub κ α₁).obj n) (hs₂ : s ∈ (ordSub κ α₂).obj n),
      (F α₁ hα₁).app n (ULift.up ⟨s, hs₁⟩) = (F α₂ hα₂).app n (ULift.up ⟨s, hs₂⟩) := by
    intro n s α₁ α₂ hα₁ hα₂ hs₁ hs₂
    have hmax : max α₁ α₂ < β := max_lt hα₁ hα₂
    have h1 := congrArg (fun g : uliftFunctor.{u + 1, u}.obj (ordSub κ α₁ : SSet.{u}) ⟶ E ↦
      g.app n (ULift.up ⟨s, hs₁⟩)) (hcompat α₁ (max α₁ α₂) (le_max_left _ _) hmax)
    have h2 := congrArg (fun g : uliftFunctor.{u + 1, u}.obj (ordSub κ α₂ : SSet.{u}) ⟶ E ↦
      g.app n (ULift.up ⟨s, hs₂⟩)) (hcompat α₂ (max α₁ α₂) (le_max_right _ _) hmax)
    exact h1.symm.trans h2
  refine
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        (F (exists_ordSub_lt_of_isSuccLimit hlim n x.down).choose
          (exists_ordSub_lt_of_isSuccLimit hlim n x.down).choose_spec.1).app n
          (ULift.up ⟨x.down.1, (exists_ordSub_lt_of_isSuccLimit hlim n x.down).choose_spec.2⟩)
      naturality := fun m n f ↦ by
        ext ⟨s⟩
        let α := (exists_ordSub_lt_of_isSuccLimit hlim m s).choose
        have hα := (exists_ordSub_lt_of_isSuccLimit hlim m s).choose_spec.1
        have hs := (exists_ordSub_lt_of_isSuccLimit hlim m s).choose_spec.2
        have hmap : ((OrdNerve κ).map f s.1) ∈ (ordSub κ α).obj n :=
          fun i ↦ hs (f.unop.toOrderHom i)
        have h1 := hindep n ((OrdNerve κ).map f s.1)
          (exists_ordSub_lt_of_isSuccLimit hlim n ((ordSub κ β : SSet.{u}).map f s)).choose α
          (exists_ordSub_lt_of_isSuccLimit hlim n _).choose_spec.1 hα
          (exists_ordSub_lt_of_isSuccLimit hlim n _).choose_spec.2 hmap
        have h2 := congrArg (fun φ ↦ φ (ULift.up ⟨s.1, hs⟩)) ((F α hα).naturality f)
        exact h1.trans h2 }

private lemma glueLimit_compat {κ : Cardinal.{u}} {E : SSet.{u + 1}}
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β)
    (F : ∀ (α : Ordinal.{u}), α < β →
      (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E))
    (hcompat : ∀ (α₁ α₂ : Ordinal.{u}) (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < β),
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ h₁₂)) ≫ F α₂ h₂ =
        F α₁ (h₁₂.trans_lt h₂))
    (α : Ordinal.{u}) (hα : α < β) :
    uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ hα.le)) ≫
        glueLimit hlim F hcompat = F α hα := by
  ext n ⟨s⟩
  let sβ : (ordSub κ β : SSet.{u}).obj n := ⟨s.1, ordSub_mono κ hα.le n s.2⟩
  let γ := (exists_ordSub_lt_of_isSuccLimit hlim n sβ).choose
  have hγ : γ < β := (exists_ordSub_lt_of_isSuccLimit hlim n sβ).choose_spec.1
  have hsγ : s.1 ∈ (ordSub κ γ).obj n := (exists_ordSub_lt_of_isSuccLimit hlim n sβ).choose_spec.2
  have hmax : max γ α < β := max_lt hγ hα
  have h1 := congrArg (fun g : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E ↦
    g.app n (ULift.up ⟨s.1, hsγ⟩)) (hcompat γ (max γ α) (le_max_left _ _) hmax)
  have h2 := congrArg (fun g : uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E ↦
    g.app n (ULift.up s)) (hcompat α (max γ α) (le_max_right _ _) hmax)
  exact h1.symm.trans h2

private lemma glueLimit_ext {κ : Cardinal.{u}} {E : SSet.{u + 1}}
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β)
    {g₁ g₂ : uliftFunctor.{u + 1, u}.obj (ordSub κ β : SSet.{u}) ⟶ E}
    (heq : ∀ (α : Ordinal.{u}) (hα : α < β),
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ hα.le)) ≫ g₁ =
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ hα.le)) ≫ g₂) :
    g₁ = g₂ := by
  ext ⟨n⟩ ⟨s⟩
  cases n using SimplexCategory.rec with | _ d =>
  let α := Order.succ (s.1.obj (Fin.last d)).toOrd.1
  have hα : α < β := hlim.succ_lt (s.2 (Fin.last d))
  have hsα : s.1 ∈ (ordSub κ α).obj (op ⦋d⦌) := fun i ↦
    lt_of_le_of_lt (Ordinal.ToType.mk.symm.monotone (s.1.monotone (Fin.le_last i)))
      (Order.lt_succ _)
  exact congrArg (fun g : uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E ↦
    g.app (op ⦋d⦌) (ULift.up ⟨s.1, hsα⟩)) (heq α hα)

/-- **Transfinite tower construction on `ordSub κ`**: any successor-extension rule extends uniquely
to a compatible family of maps `uliftFunctor.obj (ordSub κ α) ⟶ E` for all `α ≤ κ.ord`. -/
theorem exists_transfinite_tower {κ : Cardinal.{u}} {E : SSet.{u + 1}}
    (step : ∀ (γ : Ordinal.{u}) (_hγ : γ < κ.ord),
      (uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E) →
        (uliftFunctor.{u + 1, u}.obj (ordSub κ (Order.succ γ) : SSet.{u}) ⟶ E))
    (hstep : ∀ (γ : Ordinal.{u}) (hγ : γ < κ.ord)
      (f : uliftFunctor.{u + 1, u}.obj (ordSub κ γ : SSet.{u}) ⟶ E),
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ))) ≫
        step γ hγ f = f) :
    ∃ F : ∀ (α : Ordinal.{u}), α ≤ κ.ord →
        (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E),
      (∀ (α₁ α₂ : Ordinal.{u}) (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ ≤ κ.ord),
        uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ h₁₂)) ≫ F α₂ h₂ =
          F α₁ (h₁₂.trans h₂)) ∧
      (∀ (γ : Ordinal.{u}) (hγ : Order.succ γ ≤ κ.ord),
        F (Order.succ γ) hγ =
          step γ ((Order.lt_succ γ).trans_le hγ) (F γ ((Order.le_succ γ).trans hγ))) := by
  let IsValid (β : Ordinal.{u}) (hβ : β ≤ κ.ord)
      (G : ∀ α, α ≤ β → (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E)) : Prop :=
    (∀ α₁ α₂ (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ ≤ β),
      uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ h₁₂)) ≫ G α₂ h₂ =
        G α₁ (h₁₂.trans h₂)) ∧
    (∀ γ (hγ : Order.succ γ ≤ β),
      G (Order.succ γ) hγ =
        step γ ((Order.lt_succ γ).trans_le (hγ.trans hβ)) (G γ ((Order.le_succ γ).trans hγ)))
  have huniq : ∀ (β : Ordinal.{u}) (hβ : β ≤ κ.ord)
      (G₁ G₂ : ∀ α, α ≤ β → (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E)),
      IsValid β hβ G₁ → IsValid β hβ G₂ → ∀ α (hα : α ≤ β), G₁ α hα = G₂ α hα := by
    intro β hβ G₁ G₂ hG₁ hG₂ α
    induction α using WellFoundedLT.induction with | ind α ih =>
    intro hα
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
    · exact eq_of_ordSub_zero _ _
    · rw [hG₁.2 γ hα, hG₂.2 γ hα, ih γ (Order.lt_succ γ) ((Order.le_succ γ).trans hα)]
    · refine glueLimit_ext hlim fun γ hγ ↦ ?_
      rw [hG₁.1 γ α hγ.le hα, hG₂.1 γ α hγ.le hα]
      exact ih γ hγ (hγ.le.trans hα)
  have hex : ∀ (β : Ordinal.{u}) (hβ : β ≤ κ.ord),
      ∃ G : ∀ α, α ≤ β → (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E),
        IsValid β hβ G := by
    intro β
    induction β using WellFoundedLT.induction with | ind β ih =>
    intro hβ
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
    · refine ⟨fun α hα ↦ eqToHom (by rw [le_antisymm hα (zero_le : (0 : Ordinal.{u}) ≤ α)]) ≫
          emptyOrdSubMap κ E, ?_, ?_⟩
      · intro α₁ α₂ h₁₂ h₂
        have h1 : α₁ = 0 := le_antisymm (h₁₂.trans h₂) (zero_le : (0 : Ordinal.{u}) ≤ α₁)
        have h2 : α₂ = 0 := le_antisymm h₂ (zero_le : (0 : Ordinal.{u}) ≤ α₂)
        subst h1; subst h2; exact eq_of_ordSub_zero _ _
      · intro γ hγ
        exact absurd hγ (not_le_of_gt
          (lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ γ) (Order.lt_succ γ)))
    · obtain ⟨G, hG⟩ := ih γ (Order.lt_succ γ) ((Order.le_succ γ).trans hβ)
      let G' : ∀ α, α ≤ Order.succ γ →
          (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E) :=
        fun α hα ↦ by
          classical
          exact if h : α ≤ γ then G α h
            else eqToHom (by
              have heq : α = Order.succ γ :=
                le_antisymm hα (Order.succ_le_of_lt (not_le.1 h))
              rw [heq]) ≫ step γ ((Order.lt_succ γ).trans_le hβ) (G γ le_rfl)
      have hG'_le : ∀ α (hα : α ≤ γ), G' α (hα.trans (Order.le_succ γ)) = G α hα :=
        fun α hα ↦ dite_eq_left hα
      have hG'_top : G' (Order.succ γ) le_rfl =
          step γ ((Order.lt_succ γ).trans_le hβ) (G γ le_rfl) := by
        dsimp only [G']
        rw [dite_eq_right (not_le_of_gt (Order.lt_succ γ)), eqToHom_refl, Category.id_comp]
      refine ⟨G', ?_, ?_⟩
      · intro α₁ α₂ h₁₂ h₂
        by_cases h₂γ : α₂ ≤ γ
        · rw [hG'_le α₂ h₂γ, hG'_le α₁ (h₁₂.trans h₂γ)]
          exact hG.1 α₁ α₂ h₁₂ h₂γ
        · have h2eq : α₂ = Order.succ γ := le_antisymm h₂ (Order.succ_le_of_lt (not_le.1 h₂γ))
          subst h2eq
          by_cases h₁γ : α₁ ≤ γ
          · rw [hG'_top, hG'_le α₁ h₁γ]
            have hfac : Subcomplex.homOfLE (ordSub_mono κ h₁₂) =
                Subcomplex.homOfLE (ordSub_mono κ h₁γ) ≫
                  Subcomplex.homOfLE (ordSub_mono κ (Order.le_succ γ)) := rfl
            rw [hfac, CategoryTheory.Functor.map_comp, Category.assoc, hstep, hG.1 α₁ γ h₁γ le_rfl]
          · have h1eq : α₁ = Order.succ γ := le_antisymm h₁₂ (Order.succ_le_of_lt (not_le.1 h₁γ))
            subst h1eq
            rw [show Subcomplex.homOfLE (ordSub_mono κ (le_refl (Order.succ γ))) = 𝟙 _ from rfl,
              CategoryTheory.Functor.map_id, Category.id_comp]
      · intro δ hδ
        by_cases hδγ : Order.succ δ ≤ γ
        · rw [hG'_le (Order.succ δ) hδγ, hG'_le δ ((Order.le_succ δ).trans hδγ)]
          exact hG.2 δ hδγ
        · have heq : Order.succ δ = Order.succ γ :=
            le_antisymm hδ (Order.succ_le_of_lt (not_le.1 hδγ))
          have hδeq : δ = γ := Order.succ_eq_succ_iff.1 heq
          subst δ
          rw [hG'_top, hG'_le γ le_rfl]
    · let fam : ∀ α, α < β →
          (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E) :=
        fun α hα ↦ (ih α hα (hα.le.trans hβ)).choose α le_rfl
      have hfam_eq : ∀ (α₁ α₂ : Ordinal.{u}) (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < β),
          (ih α₂ h₂ (h₂.le.trans hβ)).choose α₁ h₁₂ = fam α₁ (h₁₂.trans_lt h₂) := by
        intro α₁ α₂ h₁₂ h₂
        let H₁ := (ih α₁ (h₁₂.trans_lt h₂) ((h₁₂.trans_lt h₂).le.trans hβ)).choose
        let hH₁ := (ih α₁ (h₁₂.trans_lt h₂) ((h₁₂.trans_lt h₂).le.trans hβ)).choose_spec
        let H₂ := (ih α₂ h₂ (h₂.le.trans hβ)).choose
        let hH₂ := (ih α₂ h₂ (h₂.le.trans hβ)).choose_spec
        exact huniq α₁ ((h₁₂.trans_lt h₂).le.trans hβ)
          (fun δ hδ ↦ H₂ δ (hδ.trans h₁₂)) H₁
          ⟨fun a b hab hb ↦ hH₂.1 a b hab (hb.trans h₁₂),
           fun δ hδ ↦ hH₂.2 δ (hδ.trans h₁₂)⟩
          hH₁ α₁ le_rfl
      have hfam_compat : ∀ α₁ α₂ (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < β),
          uliftFunctor.{u + 1, u}.map (Subcomplex.homOfLE (ordSub_mono κ h₁₂)) ≫ fam α₂ h₂ =
            fam α₁ (h₁₂.trans_lt h₂) := by
        intro α₁ α₂ h₁₂ h₂
        rw [← hfam_eq α₁ α₂ h₁₂ h₂]
        exact (ih α₂ h₂ (h₂.le.trans hβ)).choose_spec.1 α₁ α₂ h₁₂ le_rfl
      let G' : ∀ α, α ≤ β → (uliftFunctor.{u + 1, u}.obj (ordSub κ α : SSet.{u}) ⟶ E) :=
        fun α hα ↦ by
          classical
          exact if h : α < β then fam α h
            else eqToHom (by rw [le_antisymm hα (not_lt.1 h)]) ≫
              glueLimit hlim fam hfam_compat
      have hG'_lt : ∀ α (hα : α < β), G' α hα.le = fam α hα := fun α hα ↦ dite_eq_left hα
      have hG'_top : G' β le_rfl = glueLimit hlim fam hfam_compat := by
        dsimp only [G']; rw [dite_eq_right (lt_irrefl β), eqToHom_refl, Category.id_comp]
      refine ⟨G', ?_, ?_⟩
      · intro α₁ α₂ h₁₂ h₂
        by_cases h₂lt : α₂ < β
        · rw [hG'_lt α₂ h₂lt, hG'_lt α₁ (h₁₂.trans_lt h₂lt)]
          exact hfam_compat α₁ α₂ h₁₂ h₂lt
        · have h2eq : α₂ = β := le_antisymm h₂ (not_lt.1 h₂lt)
          subst α₂
          by_cases h₁lt : α₁ < β
          · rw [hG'_top, hG'_lt α₁ h₁lt]
            exact glueLimit_compat hlim fam hfam_compat α₁ h₁lt
          · have h1eq : α₁ = β := le_antisymm h₁₂ (not_lt.1 h₁lt)
            subst α₁
            rw [show Subcomplex.homOfLE (ordSub_mono κ (le_refl β)) = 𝟙 _ from rfl,
              CategoryTheory.Functor.map_id, Category.id_comp]
      · intro γ hγ
        have hγlt : Order.succ γ < β := by
          refine lt_of_le_of_ne hγ fun heq ↦ ?_
          exact (hlim.succ_lt (heq ▸ Order.lt_succ γ)).ne heq
        have hγlt' : γ < β := (Order.lt_succ γ).trans hγlt
        rw [hG'_lt (Order.succ γ) hγlt, hG'_lt γ hγlt',
          ← hfam_eq γ (Order.succ γ) (Order.le_succ γ) hγlt]
        exact (ih (Order.succ γ) hγlt (hγ.trans hβ)).choose_spec.2 γ le_rfl
  exact hex κ.ord le_rfl

end OrdinalNerve

end SSet
