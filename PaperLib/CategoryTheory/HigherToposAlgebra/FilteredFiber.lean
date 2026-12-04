module

public import PaperLib.AlgebraicTopology.Quasicategory.Cofinality
public import PaperLib.CategoryTheory.HigherToposAlgebra.MilnorContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered

import PaperLib.CategoryTheory.InfinityCategory.TerminalPermanence
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Realization Contractibility of Filtered Diagrams and Left/Right Fibration Fibers

This module proves the two remaining homotopy-theoretic contractibility results used in the
presentable adjoint functor theorem:

1. **Cardinal-filtered simplicial sets are realization-contractible**: using compact support in
   geometric realizations (`sf_ex_fin_subcx_of_isCompact`) and cone extensions
   (`IsCardinalFiltered.exists_join_extension`), we prove
   `weakEquivalence_terminal_of_isCardinalFiltered`, together with its universe-lifted variant
   `weakEquivalence_terminal_ulift_of_isCardinalFiltered`.
2. **Fibers over terminal/initial vertices**: for a left fibration over a simplicial set with a
   terminal vertex `b`, the fiber inclusion `(fiber q b).ι` is a strong deformation retract
   (hence both a `WeakEquivalence` and an `IsWeakHomotopyEquivalence`), and dually for a right
   fibration over a simplicial set with an initial vertex.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Cardinal-Filtered Simplicial Sets Are Realization-Contractible -/

section CardinalFiltered

/-- **Cardinal-filtered simplicial sets are realization-contractible**: for any cardinal `κ ≥ ℵ₀`
and any `κ`-filtered simplicial set `K`, the terminal morphism `K ⟶ Δ[0]` is a Kan–Quillen weak
equivalence. -/
theorem weakEquivalence_terminal_of_isCardinalFiltered {K : SSet.{u}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) [K.IsCardinalFiltered κ] :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from K) := by
  rw [modelCategoryQuillen.weakEquivalence_iff, ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
  have hκ_ne : κ ≠ 0 := by
    intro h0
    rw [h0] at hκ
    exact not_lt_of_ge hκ Cardinal.aleph0_pos
  have hK_ne : Nonempty |K| := ⟨toTopPoint (IsCardinalFiltered.nonempty (K := K) hκ_ne).some⟩
  have hΔ_sub : Subsingleton |(Δ[0] : SSet.{u})| := subsingleton_toTop_stdSimplex_zero
  refine ⟨fun y ↦ ⟨hK_ne.some, hΔ_sub.elim _ y ▸ Joined.refl _⟩, fun a b _ ↦ ?_, fun n x ↦ ?_⟩
  · -- Any two points `a, b : |K|` lie in a finite subcomplex `A ≤ K`, which extends to `A ⋆ Δ[0]`.
    obtain ⟨A, hAfin, hab⟩ :=
      sf_ex_fin_subcx_of_isCompact K
        (Set.Finite.isCompact (Set.toFinite ({a, b} : Set |K|)))
    obtain ⟨a', ha'⟩ := hab (Set.mem_insert a {b})
    obtain ⟨b', hb'⟩ := hab (Set.mem_insert_of_mem a (Set.mem_singleton b))
    have hAN : HasCardinalLT (A : SSet.{u}).N κ := hasCardinalLT_of_finite _ κ hκ
    obtain ⟨F, hF⟩ := IsCardinalFiltered.exists_join_extension (K := K) hAN A.ι
    have hpc : PathConnectedSpace |join (A : SSet.{u}) Δ[0]| :=
      let _ := contractibleSpace_toTop_join_stdSimplex_zero (A : SSet.{u})
      inferInstance
    have hjoin := hpc.joined (toTop.map (join.inl (A : SSet.{u}) Δ[0]) a')
      (toTop.map (join.inl (A : SSet.{u}) Δ[0]) b')
    have hmap := hjoin.map (toTop.map F).hom.continuous
    have hFa : toTop.map F (toTop.map (join.inl (A : SSet.{u}) Δ[0]) a') = a := by
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hF]; exact ha'
    have hFb : toTop.map F (toTop.map (join.inl (A : SSet.{u}) Δ[0]) b') = b := by
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hF]; exact hb'
    rwa [hFa, hFb] at hmap
  · -- For `n + 1`, `π_{n+1}(|Δ[0]|)` is trivial, so it suffices to show `π_{n+1}(|K|, x)` is too.
    have hsub_tgt : Subsingleton (HomotopyGroup (Fin (n + 1)) |(Δ[0] : SSet.{u})|
        (toTop.map (stdSimplex.isTerminalObj₀.from K) x)) :=
      HomotopyGroup.subsingleton_of_subsingleton
    suffices hsub_src : Subsingleton (HomotopyGroup (Fin (n + 1)) |K| x) by
      exact ⟨fun _ _ _ ↦ hsub_src.elim _ _, fun y ↦ ⟨1, hsub_tgt.elim _ y⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    suffices htriv : ∀ w : HomotopyGroup (Fin (n + 1)) |K| x, w = 1 by
      exact (htriv u).trans (htriv v).symm
    intro w
    induction w using Quotient.inductionOn with | h g =>
    obtain ⟨A, hAfin, hg⟩ :=
      sf_ex_fin_subcx_of_isCompact K (isCompact_range g.1.continuous)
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
      rw [heq]
      exact g.1.continuous
    let gA : GenLoop (Fin (n + 1)) |A| a₀ :=
      ⟨⟨gA_fun, hgA_cont⟩,
        fun t ht ↦ hEmb.injective ((hgA_spec t).trans ((g.2 t ht).trans ha₀.symm))⟩
    have hg_eq : GenLoop.map (toTop.map A.ι).hom ha₀ gA = g := by
      ext t; rw [GenLoop.map_apply]; exact hgA_spec t
    have hAN : HasCardinalLT (A : SSet.{u}).N κ := hasCardinalLT_of_finite _ κ hκ
    obtain ⟨F, hF⟩ := IsCardinalFiltered.exists_join_extension (K := K) hAN A.ι
    let qgA : HomotopyGroup (Fin (n + 1)) |A| a₀ := ⟦gA⟧
    have h1 : (⟦g⟧ : HomotopyGroup (Fin (n + 1)) |K| x) =
        HomotopyGroup.map (toTop.map A.ι).hom ha₀ qgA := by
      rw [HomotopyGroup.map_mk, hg_eq]
    have hF_pt : toTop.map F (toTop.map (join.inl (A : SSet.{u}) Δ[0]) a₀) = x := by
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hF]; exact ha₀
    have h2 : HomotopyGroup.map (toTop.map A.ι).hom ha₀ qgA =
        HomotopyGroup.map (toTop.map F).hom hF_pt
          (HomotopyGroup.map (toTop.map (join.inl (A : SSet.{u}) Δ[0])).hom rfl qgA) := by
      rw [HomotopyGroup.map_comp_apply]
      refine HomotopyGroup.map_congr ?_ _ _ _
      ext z
      exact (by rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hF] :
        toTop.map F (toTop.map (join.inl (A : SSet.{u}) Δ[0]) z) = toTop.map A.ι z).symm
    have hcone_sub : Subsingleton (HomotopyGroup (Fin (n + 1)) |join (A : SSet.{u}) Δ[0]|
        (toTop.map (join.inl (A : SSet.{u}) Δ[0]) a₀)) :=
      let _ := contractibleSpace_toTop_join_stdSimplex_zero (A : SSet.{u})
      HomotopyGroup.subsingleton_of_contractibleSpace
    rw [h1, h2, hcone_sub.elim
      (HomotopyGroup.map (toTop.map (join.inl (A : SSet.{u}) Δ[0])).hom rfl qgA) 1,
      HomotopyGroup.map_one]

private def liftStdSimplex {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{u}).obj (op m)) :
    (SSet.stdSimplex.obj d : SSet.{max u v}).obj (op m) :=
  stdSimplex.objEquiv.{max u v}.symm (stdSimplex.objEquiv.{u} z)

private def downStdSimplex {d m : SimplexCategory}
    (z : (SSet.stdSimplex.obj d : SSet.{max u v}).obj (op m)) :
    (SSet.stdSimplex.obj d : SSet.{u}).obj (op m) :=
  stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{max u v} z)

private lemma liftStdSimplex_nat {d m₁ m₂ : SimplexCategory} (α : op m₁ ⟶ op m₂)
    (z : (SSet.stdSimplex.obj d : SSet.{u}).obj (op m₁)) :
    liftStdSimplex.{v, u} ((SSet.stdSimplex.obj d : SSet.{u}).map α z) =
      (SSet.stdSimplex.obj d : SSet.{max u v}).map α (liftStdSimplex.{v, u} z) := by
  cases d using SimplexCategory.rec with | _ d =>
  cases m₁ using SimplexCategory.rec with | _ m₁ =>
  cases m₂ using SimplexCategory.rec with | _ m₂ =>
  exact stdSimplex.ext _ _ fun _ ↦ rfl

private lemma downStdSimplex_nat {d m₁ m₂ : SimplexCategory} (α : op m₁ ⟶ op m₂)
    (z : (SSet.stdSimplex.obj d : SSet.{max u v}).obj (op m₁)) :
    downStdSimplex.{v, u} ((SSet.stdSimplex.obj d : SSet.{max u v}).map α z) =
      (SSet.stdSimplex.obj d : SSet.{u}).map α (downStdSimplex.{v, u} z) := by
  cases d using SimplexCategory.rec with | _ d =>
  cases m₁ using SimplexCategory.rec with | _ m₁ =>
  cases m₂ using SimplexCategory.rec with | _ m₂ =>
  exact stdSimplex.ext _ _ fun _ ↦ rfl

private noncomputable def shrinkJoinData {Y : SSet.{max u v}} {Y₀ : SSet.{u}}
    (eInv : Y ⟶ uliftFunctor.{v, u}.obj Y₀) {n : SimplexCategoryᵒᵖ}
    (x : (join Y Δ[0]).obj n) : JoinData (SSet.stdSimplex.obj n.unop : SSet.{u}) Y₀ Δ[0] where
  p :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        downStdSimplex.{v, u} ((join.objEquiv x).p.app m (liftStdSimplex.{v, u} z))
      naturality := fun m₁ m₂ α ↦ by
        ext z
        change downStdSimplex.{v, u} ((join.objEquiv x).p.app m₂
            (liftStdSimplex.{v, u} ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z))) =
          (Δ[1] : SSet.{u}).map α
            (downStdSimplex.{v, u} ((join.objEquiv x).p.app m₁ (liftStdSimplex.{v, u} z)))
        rw [liftStdSimplex_nat, ← downStdSimplex_nat]
        exact congrArg downStdSimplex.{v, u}
          (ConcreteCategory.congr_hom ((join.objEquiv x).p.naturality α)
            (liftStdSimplex.{v, u} z)) }
  left :=
    { app := fun m ↦ TypeCat.ofHom fun z ↦
        (eInv.app m ((join.objEquiv x).left.app m
          ⟨liftStdSimplex.{v, u} z.1, by
            cases m using Opposite.rec with | _ m =>
            cases m using SimplexCategory.rec with | _ k =>
            rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j⟩)).down
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro z
        have hmem₁ : liftStdSimplex.{v, u} z.1 ∈ (joinFiber (join.objEquiv x).p 0).obj m₁ := by
          cases m₁ using Opposite.rec with | _ m₁ =>
          cases m₁ using SimplexCategory.rec with | _ k =>
          rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z.1).1 z.2 j
        have hmem₂ : liftStdSimplex.{v, u} ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1) ∈
            (joinFiber (join.objEquiv x).p 0).obj m₂ := by
          rw [liftStdSimplex_nat]
          exact (joinFiber (join.objEquiv x).p 0).map α hmem₁
        have hsub :
            ((joinFiber (join.objEquiv x).p 0 : SSet.{max u v}).map α
              ⟨liftStdSimplex.{v, u} z.1, hmem₁⟩) =
            ⟨liftStdSimplex.{v, u} ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1), hmem₂⟩ :=
          Subtype.ext (liftStdSimplex_nat α z.1).symm
        have h1 := ConcreteCategory.congr_hom ((join.objEquiv x).left.naturality α)
          ⟨liftStdSimplex.{v, u} z.1, hmem₁⟩
        have h2 := ConcreteCategory.congr_hom (eInv.naturality α)
          ((join.objEquiv x).left.app m₁ ⟨liftStdSimplex.{v, u} z.1, hmem₁⟩)
        simp only [ConcreteCategory.comp_apply] at h1 h2
        rw [hsub] at h1
        change (eInv.app m₂ ((join.objEquiv x).left.app m₂
            ⟨liftStdSimplex.{v, u} ((SSet.stdSimplex.obj n.unop : SSet.{u}).map α z.1),
              hmem₂⟩)).down =
          Y₀.map α (eInv.app m₁
            ((join.objEquiv x).left.app m₁ ⟨liftStdSimplex.{v, u} z.1, hmem₁⟩)).down
        exact congrArg ULift.down ((congrArg (eInv.app m₂) h1).trans h2) }
  right := SSet.stdSimplex.isTerminalObj₀.from _

private noncomputable def uliftJoinConeMap {Y : SSet.{max u v}} {Y₀ : SSet.{u}}
    (eInv : Y ⟶ uliftFunctor.{v, u}.obj Y₀) :
    join Y Δ[0] ⟶ uliftFunctor.{v, u}.obj (join Y₀ Δ[0]) where
  app n := TypeCat.ofHom fun x ↦ ULift.up (join.objEquiv.symm (shrinkJoinData eInv x))
  naturality n₁ n₂ α := by
    ext x
    apply congrArg ULift.up
    apply join.objEquiv.injective
    change join.objEquiv (join.objEquiv.symm (shrinkJoinData eInv ((join Y Δ[0]).map α x))) =
      join.objEquiv ((join Y₀ Δ[0]).map α (join.objEquiv.symm (shrinkJoinData eInv x)))
    rw [Equiv.apply_symm_apply, join.objEquiv_map, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ (fun ⟨m⟩ z hz₁ _ ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
    · ext ⟨m⟩ z
      cases n₁ using Opposite.rec with | _ d₁ =>
      cases n₂ using Opposite.rec with | _ d₂ =>
      cases d₁ using SimplexCategory.rec with | _ d₁ =>
      cases d₂ using SimplexCategory.rec with | _ d₂ =>
      cases m using SimplexCategory.rec with | _ k =>
      change downStdSimplex.{v, u}
          ((join.objEquiv ((join Y Δ[0]).map α x)).p.app (op ⦋k⦌) (liftStdSimplex.{v, u} z)) =
        downStdSimplex.{v, u} ((join.objEquiv x).p.app (op ⦋k⦌)
          (liftStdSimplex.{v, u} ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z)))
      rw [join.objEquiv_map]
      rfl
    · cases n₁ using Opposite.rec with | _ d₁ =>
      cases n₂ using Opposite.rec with | _ d₂ =>
      cases d₁ using SimplexCategory.rec with | _ d₁ =>
      cases d₂ using SimplexCategory.rec with | _ d₂ =>
      cases m using SimplexCategory.rec with | _ k =>
      have hmap : join.objEquiv ((join Y Δ[0]).map α x) =
          (join.objEquiv x).precomp (SSet.stdSimplex.map α.unop) := join.objEquiv_map α x
      have hmem₁ : liftStdSimplex.{v, u} z ∈
          (joinFiber (join.objEquiv ((join Y Δ[0]).map α x)).p 0).obj (op ⦋k⦌) := by
        rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 z).1 hz₁ j
      have hmem₂ : liftStdSimplex.{v, u} z ∈
          (joinFiber ((join.objEquiv x).precomp (SSet.stdSimplex.map α.unop)).p 0).obj
            (op ⦋k⦌) := hmap ▸ hmem₁
      have harg : (SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌)
          (liftStdSimplex.{v, u} z) =
          liftStdSimplex.{v, u}
            ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) :=
        stdSimplex.ext _ _ fun _ ↦ rfl
      have hmem₃ : liftStdSimplex.{v, u}
          ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z) ∈
          (joinFiber (join.objEquiv x).p 0).obj (op ⦋k⦌) := by
        rw [← harg]
        exact (mem_joinFiber_iff _ 0 _).2 fun j ↦ (mem_joinFiber_iff _ 0 _).1 hmem₂ j
      have hleft : (join.objEquiv ((join Y Δ[0]).map α x)).left.app (op ⦋k⦌)
            ⟨liftStdSimplex.{v, u} z, hmem₁⟩ =
          (join.objEquiv x).left.app (op ⦋k⦌)
            ⟨liftStdSimplex.{v, u}
              ((SSet.stdSimplex.map α.unop : Δ[d₂] ⟶ Δ[d₁]).app (op ⦋k⦌) z), hmem₃⟩ := by
        refine (JoinData.congr_left_app hmap (liftStdSimplex.{v, u} z) hmem₁ hmem₂).trans ?_
        refine (JoinData.precomp_left_app (join.objEquiv x) (SSet.stdSimplex.map α.unop)
          (liftStdSimplex.{v, u} z) hmem₂).trans ?_
        exact congrArg ((join.objEquiv x).left.app (op ⦋k⦌)) (Subtype.ext harg)
      exact congrArg (fun w ↦ (eInv.app (op ⦋k⦌) w).down) hleft
    · cases m using SimplexCategory.rec with | _ k =>
      exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma inl_uliftJoinConeMap {Y : SSet.{max u v}} {Y₀ : SSet.{u}}
    (eInv : Y ⟶ uliftFunctor.{v, u}.obj Y₀) :
    join.inl Y Δ[0] ≫ uliftJoinConeMap eInv =
      eInv ≫ uliftFunctor.{v, u}.map (join.inl Y₀ Δ[0]) := by
  ext ⟨n⟩ x
  cases n using SimplexCategory.rec with | _ d =>
  apply congrArg ULift.up
  apply join.objEquiv.injective
  have hobjY : join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x) =
      (join.homEquiv (join.inl Y Δ[0])).precomp (yonedaEquiv.symm x) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inl Y Δ[0])) x
    rw [Equiv.symm_apply_apply] at h
    rw [h, Equiv.apply_symm_apply]
  have hobjY₀ : join.objEquiv ((join.inl Y₀ Δ[0]).app (op ⦋d⦌) (eInv.app (op ⦋d⦌) x).down) =
      (join.homEquiv (join.inl Y₀ Δ[0])).precomp
        (yonedaEquiv.symm (eInv.app (op ⦋d⦌) x).down) := by
    have h := join.homEquiv_symm_app (join.homEquiv (join.inl Y₀ Δ[0]))
      (eInv.app (op ⦋d⦌) x).down
    rw [Equiv.symm_apply_apply] at h
    rw [h, Equiv.apply_symm_apply]
  change join.objEquiv (join.objEquiv.symm (shrinkJoinData eInv _)) =
    join.objEquiv ((join.inl Y₀ Δ[0]).app (op ⦋d⦌) (eInv.app (op ⦋d⦌) x).down)
  rw [Equiv.apply_symm_apply, hobjY₀]
  refine JoinData.ext ?_ (fun ⟨k⟩ y hy _ ↦ ?_) (fun ⟨k⟩ y hy _ ↦ ?_)
  · ext ⟨k⟩ z
    cases k using SimplexCategory.rec with | _ k =>
    change downStdSimplex.{v, u}
        ((join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
          (liftStdSimplex.{v, u} z)) =
      ((join.homEquiv (join.inl Y₀ Δ[0])).precomp _).p.app (op ⦋k⦌) z
    rw [hobjY, JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.homEquiv_p,
      join.inl_π, join.inl_π, comp_const, comp_const]
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases k using SimplexCategory.rec with | _ k =>
    have hnat := ConcreteCategory.congr_hom (eInv.naturality (stdSimplex.objEquiv y).op) x
    simp only [ConcreteCategory.comp_apply] at hnat
    have hy' : liftStdSimplex.{v, u} y ∈
        (joinFiber (join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x)).p 0).obj (op ⦋k⦌) := by
      rw [mem_joinFiber_iff]; intro j; exact (mem_joinFiber_iff _ 0 y).1 hy j
    have hy_pre : liftStdSimplex.{v, u} y ∈
        (joinFiber ((join.homEquiv (join.inl Y Δ[0])).precomp (yonedaEquiv.symm x)).p 0).obj
          (op ⦋k⦌) := hobjY ▸ hy'
    have h1 : (join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x)).left.app (op ⦋k⦌)
        ⟨liftStdSimplex.{v, u} y, hy'⟩ = Y.map (stdSimplex.objEquiv y).op x := by
      refine (JoinData.congr_left_app hobjY (liftStdSimplex.{v, u} y) hy' hy_pre).trans ?_
      refine (JoinData.precomp_left_app (join.homEquiv (join.inl Y Δ[0]))
        (yonedaEquiv.symm x) (liftStdSimplex.{v, u} y) hy_pre).trans ?_
      exact (join.homEquiv_inl_left_app _ _).trans rfl
    have hy₀_pre : y ∈
        (joinFiber ((join.homEquiv (join.inl Y₀ Δ[0])).precomp
          (yonedaEquiv.symm (eInv.app (op ⦋d⦌) x).down)).p 0).obj (op ⦋k⦌) := by
      rw [mem_joinFiber_iff, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const]
      intro j; rfl
    have h2 : ((join.homEquiv (join.inl Y₀ Δ[0])).precomp
          (yonedaEquiv.symm (eInv.app (op ⦋d⦌) x).down)).left.app (op ⦋k⦌) ⟨y, hy₀_pre⟩ =
        Y₀.map (stdSimplex.objEquiv y).op (eInv.app (op ⦋d⦌) x).down := by
      refine (JoinData.precomp_left_app (join.homEquiv (join.inl Y₀ Δ[0]))
        (yonedaEquiv.symm (eInv.app (op ⦋d⦌) x).down) y hy₀_pre).trans ?_
      exact (join.homEquiv_inl_left_app _ _).trans rfl
    change (eInv.app (op ⦋k⦌)
      ((join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x)).left.app (op ⦋k⦌)
        ⟨liftStdSimplex.{v, u} y, _⟩)).down =
      ((join.homEquiv (join.inl Y₀ Δ[0])).precomp _).left.app (op ⦋k⦌) ⟨y, _⟩
    exact (congrArg (fun w ↦ (eInv.app (op ⦋k⦌) w).down) h1).trans
      ((congrArg ULift.down hnat).trans h2.symm)
  · cases k using SimplexCategory.rec with | _ k =>
    exfalso
    have hm := (mem_joinFiber_iff _ 1 y).1 hy 0
    change (downStdSimplex.{v, u}
      ((join.objEquiv ((join.inl Y Δ[0]).app (op ⦋d⦌) x)).p.app (op ⦋k⦌)
        (liftStdSimplex.{v, u} y))) 0 = 1 at hm
    rw [hobjY, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const] at hm
    have h0 : (downStdSimplex.{v, u}
        ((const (stdSimplex.const 1 0 _) : Δ[d] ⟶ Δ[1]).app (op ⦋k⦌)
          (liftStdSimplex.{v, u} y))) 0 = 0 := rfl
    rw [h0] at hm
    exact absurd hm (by decide)

/-- Universe-lifting preserves `ℵ₀`-filteredness: if `K : SSet.{u}` is `κ`-filtered with
`κ ≥ ℵ₀`, then `uliftFunctor.{v, u}.obj K` is `ℵ₀`-filtered. -/
theorem isCardinalFiltered_aleph0_ulift {K : SSet.{u}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) [K.IsCardinalFiltered κ] :
    (uliftFunctor.{v, u}.obj K).IsCardinalFiltered Cardinal.aleph0.{max u v} := by
  refine ⟨fun Y hY f ↦ ?_⟩
  have hfinN : _root_.Finite Y.N := (hasCardinalLT_aleph0_iff Y.N).1 hY
  have hYfin : Y.Finite := ⟨hfinN⟩
  let Y₀ : SSet.{u} :=
    { obj := fun n ↦ Shrink.{u, max u v} (Y.obj n)
      map := fun α ↦ TypeCat.ofHom
        (fun x ↦ equivShrink.{u} (α := Y.obj _) (Y.map α ((equivShrink.{u} (α := Y.obj _)).symm x)))
      map_id := fun n ↦ by ext x; simp
      map_comp := fun α β ↦ by ext x; simp }
  let e : uliftFunctor.{v, u}.obj Y₀ ≅ Y :=
    NatIso.ofComponents
      (fun n ↦
        { hom := TypeCat.ofHom fun x ↦ (equivShrink.{u} (α := Y.obj n)).symm x.down
          inv := TypeCat.ofHom fun y ↦ ULift.up (equivShrink.{u} (α := Y.obj n) y)
          hom_inv_id := by ext x; cases x; exact congrArg ULift.up (Equiv.apply_symm_apply _ _)
          inv_hom_id := by ext y; exact Equiv.symm_apply_apply _ _ })
      (fun α ↦ by
        ext x
        exact Equiv.symm_apply_apply (equivShrink.{u} (α := Y.obj _)) _)
  let f₀ : Y₀ ⟶ K :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        (f.app n ((equivShrink.{u} (α := Y.obj n)).symm x)).down
      naturality := fun _ _ α ↦ by
        ext x
        have hnat := ConcreteCategory.congr_hom (f.naturality α)
          ((equivShrink.{u} (α := Y.obj _)).symm x)
        have hsymm := Equiv.symm_apply_apply (equivShrink.{u} (α := Y.obj _))
          (Y.map α ((equivShrink.{u} (α := Y.obj _)).symm x))
        exact congrArg ULift.down ((congrArg (f.app _) hsymm).trans hnat) }
  have hf₀ : uliftFunctor.{v, u}.map f₀ = e.hom ≫ f := by
    ext n x; rfl
  have hY₀_fin : Y₀.Finite := by
    refine ⟨_root_.Finite.of_injective
      (fun x : Y₀.N ↦
        ({ dim := x.dim
           simplex := (equivShrink.{u} (α := Y _⦋x.dim⦌)).symm x.simplex
           nonDegenerate := ?_ } : Y.N)) ?_⟩
    · intro hdeg
      obtain ⟨m, hlt, α, _, y, hy⟩ := (mem_degenerate_iff _ _).1 hdeg
      have hy0 : Y₀.map α.op (equivShrink.{u} (α := Y _⦋m⦌) y) = x.simplex := by
        change equivShrink.{u} (α := Y _⦋x.dim⦌)
          (Y.map α.op ((equivShrink.{u} (α := Y _⦋m⦌)).symm
            (equivShrink.{u} (α := Y _⦋m⦌) y))) = x.simplex
        rw [Equiv.symm_apply_apply, hy, Equiv.apply_symm_apply]
      exact x.nonDegenerate
        ((mem_degenerate_iff _ _).2
          ⟨m, hlt, α, inferInstance, equivShrink.{u} (α := Y _⦋m⦌) y, hy0⟩)
    · intro x y h
      obtain ⟨dx, ⟨vx, hx⟩, rfl⟩ := x.mk_surjective
      obtain ⟨dy, ⟨vy, hy⟩, rfl⟩ := y.mk_surjective
      have hd : dx = dy := congrArg (fun z : Y.N ↦ z.dim) h
      subst hd
      have hS : (equivShrink.{u} (α := Y _⦋dx⦌)).symm vx =
          (equivShrink.{u} (α := Y _⦋dx⦌)).symm vy := by
        have h' := congrArg (fun z : Y.N ↦ z.toS) h
        injection h'
      have hv : vx = vy := (equivShrink.{u} (α := Y _⦋dx⦌)).symm.injective hS
      subst hv; rfl
  have hY₀_N : HasCardinalLT Y₀.N κ := hasCardinalLT_of_finite Y₀.N κ hκ
  obtain ⟨F₀, hF₀⟩ := IsCardinalFiltered.exists_join_extension (K := K) hY₀_N f₀
  refine ⟨uliftJoinConeMap e.inv ≫ uliftFunctor.{v, u}.map F₀, ?_⟩
  rw [reassoc_of% (inl_uliftJoinConeMap e.inv), ← Functor.map_comp, hF₀, hf₀, Iso.inv_hom_id_assoc]

/-- For a `κ`-filtered simplicial set `K : SSet.{u}` (`κ ≥ ℵ₀`), the lifted simplicial set
`uliftFunctor.{v, u}.obj K` is also realization-contractible. -/
theorem weakEquivalence_terminal_ulift_of_isCardinalFiltered {K : SSet.{u}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) [K.IsCardinalFiltered κ] :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (uliftFunctor.{v, u}.obj K)) := by
  have : (uliftFunctor.{v, u}.obj K).IsCardinalFiltered Cardinal.aleph0.{max u v} :=
    isCardinalFiltered_aleph0_ulift hκ
  exact weakEquivalence_terminal_of_isCardinalFiltered le_rfl

end CardinalFiltered

/-! ### 2. Fibers of Left/Right Fibrations Over Terminal/Initial Vertices -/

section FiberTerminalInitial

private noncomputable def cylinderToJoin (K : SSet.{u}) : K ⊗ Δ[1] ⟶ join K Δ[0] :=
  join.homEquiv.symm
    { p := snd K Δ[1]
      left := (joinFiber (snd K Δ[1]) 0).ι ≫ fst K Δ[1]
      right := stdSimplex.isTerminalObj₀.from _ }

private lemma ι₀_cylinderToJoin (K : SSet.{u}) :
    ι₀ ≫ cylinderToJoin K = join.inl K Δ[0] := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, cylinderToJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ x hx _ ↦ ?_)
  · rw [JoinData.precomp_p, join.homEquiv_p, join.inl_π, ι₀, lift_snd]
    ext ⟨m⟩ x; cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_left_app, join.homEquiv_inl_left_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (𝟙 K) _) (op ⦋n⦌)) x
  · cases m using SimplexCategory.rec with | _ n =>
    exfalso; have hm := (mem_joinFiber_iff _ _ x).1 hx 0
    rw [JoinData.precomp_p, ι₀, lift_snd] at hm
    have h0 : ((const (stdSimplex.obj₀Equiv.{u}.symm 0) : K ⟶ Δ[1]).app (op ⦋n⦌) x) 0 = 0 := rfl
    rw [h0] at hm; exact absurd hm (by decide)

private lemma ι₁_cylinderToJoin (K : SSet.{u}) :
    ι₁ ≫ cylinderToJoin K = stdSimplex.isTerminalObj₀.from K ≫ join.inr K Δ[0] := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp, cylinderToJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inr_π, comp_const, ι₁,
      lift_snd]
    ext ⟨m⟩ x; cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases m using SimplexCategory.rec with | _ n =>
    exfalso; have hm := (mem_joinFiber_iff _ _ x).1 hx 0
    rw [JoinData.precomp_p, ι₁, lift_snd] at hm
    have h1 : ((const (stdSimplex.obj₀Equiv.{u}.symm 1) : K ⟶ Δ[1]).app (op ⦋n⦌) x) 0 = 1 := rfl
    rw [h1] at hm; exact absurd hm (by decide)
  · cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma const_whiskerRight_cylinderToJoin {K : SSet.{u}} (k : K _⦋0⦌) :
    ((const k : Δ[0] ⟶ K) ▷ Δ[1]) ≫ cylinderToJoin K =
      cylinderToJoin Δ[0] ≫ join.map (const k) (𝟙 Δ[0]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp_map, cylinderToJoin, cylinderToJoin,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine JoinData.ext (by simp) (fun ⟨m⟩ x _ _ ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · cases m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (whiskerRight_fst (const k) (Δ[1] : SSet.{u})) (op ⦋n⦌)) x
  · cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma exists_terminal_retraction_cylinder {B : SSet.{u}} {b : B _⦋0⦌}
    (hb : B.IsTerminalVertex b) :
    ∃ H : B ⊗ Δ[1] ⟶ B,
      ι₀ ≫ H = 𝟙 B ∧ ι₁ ≫ H = const b ∧ ((const b : Δ[0] ⟶ B) ▷ Δ[1]) ≫ H = const b := by
  let pb : Δ[0] ⟶ B := const b
  have hrlp := (isTerminalVertex_iff_rlp_π b).1 hb
  have : Mono pb := ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
  have := hrlp _ (monomorphisms.infer_property pb)
  let id_f : Δ[0] ⟶ slice pb :=
    slice.homEquiv.symm ⟨const b, comp_const (join.inr Δ[0] Δ[0]) b⟩
  have hid_π : id_f ≫ slice.π pb = pb ≫ 𝟙 B := by
    rw [Category.comp_id, slice.comp_π, Equiv.apply_symm_apply, comp_const]
  let sq : CommSq id_f pb (slice.π pb) (𝟙 B) := ⟨hid_π⟩
  let η : join B Δ[0] ⟶ B := (slice.homEquiv sq.lift).1
  have hη_inl : join.inl B Δ[0] ≫ η = 𝟙 B := (slice.comp_π sq.lift).symm.trans sq.fac_right
  have hη_inr : join.inr B Δ[0] ≫ η = pb := (slice.homEquiv sq.lift).2
  have hη_b : join.map pb (𝟙 Δ[0]) ≫ η = const b := by
    have h1 := congrArg (fun F ↦ (slice.homEquiv F).1) sq.fac_left
    rw [slice.homEquiv_comp_coe] at h1
    exact h1.trans (congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _))
  refine ⟨cylinderToJoin B ≫ η, ?_, ?_, ?_⟩
  · rw [reassoc_of% (ι₀_cylinderToJoin B), hη_inl]
  · rw [reassoc_of% (ι₁_cylinderToJoin B), hη_inr, comp_const]
  · rw [reassoc_of% (const_whiskerRight_cylinderToJoin b), hη_b, comp_const]

private lemma horn_one_ι_eq_const_aux (i : Fin 2) :
    (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.{u}.symm i) := by
  ext ⟨m⟩ ⟨x, hx⟩
  induction m using SimplexCategory.rec with | _ d
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨k, hki, hk⟩ := hx
  have hne : x j ≠ k := fun h ↦ hk ⟨j, h⟩
  fin_cases i <;> fin_cases k
  · exact absurd rfl hki
  · change x j = 0
    generalize hv : x j = v; fin_cases v
    · rfl
    · exact absurd hv hne
  · change x j = 1
    generalize hv : x j = v; fin_cases v
    · exact absurd hv hne
    · rfl
  · exact absurd rfl hki

/-- **Deformation retraction onto the fiber of a left fibration over a terminal vertex**: if
`q : P ⟶ B` is a left fibration and `b` is a terminal vertex of `B`, then the fiber inclusion
`(fiber q b).ι : fiber q b ⟶ P` admits a retraction `r` with a simplicial homotopy from `𝟙 P` to
`r ≫ (fiber q b).ι`. -/
theorem exists_deformRetract_fiber_terminal_of_leftFibration {P B : SSet.{u}} (q : P ⟶ B)
    [LeftFibration q] {b : B _⦋0⦌} (hb : B.IsTerminalVertex b) :
    ∃ r : P ⟶ (fiber q b : SSet.{u}),
      (fiber q b).ι ≫ r = 𝟙 (fiber q b : SSet.{u}) ∧
      Nonempty (Homotopy (𝟙 P) (r ≫ (fiber q b).ι)) := by
  obtain ⟨H_B, hHB₀, hHB₁, hHBb⟩ := exists_terminal_retraction_cylinder hb
  let F : P.Subcomplex := fiber q b
  let U : (P ⊗ Δ[1]).Subcomplex := F.unionProd Λ[1, 0]
  have hU_left : leftAnodyneExtensions U.ι :=
    leftAnodyneExtensions_unionProd_ι F Λ[1, 0]
      (leftAnodyneExtensions.horn_ι (n := 1) (i := (0 : Fin 2)) (by decide))
  rw [leftAnodyneExtensions_eq_llp] at hU_left
  have : HasLiftingProperty U.ι q := hU_left q (mem_leftFibrations q)
  have h_glue : (F.ι ▷ (Λ[1, 0] : SSet.{u})) ≫ fst P _ =
      ((F : SSet.{u}) ◁ Λ[1, 0].ι) ≫ (fst (F : SSet.{u}) Δ[1] ≫ F.ι) := by
    rw [whiskerRight_fst, whiskerLeft_fst_assoc]
  have hpo := Subcomplex.unionProd.isPushout F Λ[1, 0]
  let topMap : (U : SSet.{u}) ⟶ P := hpo.desc (fst P _) (fst (F : SSet.{u}) Δ[1] ≫ F.ι) h_glue
  have hFq : F.ι ≫ q = const b := by
    rw [← range_le_fiber_iff]
    rintro _ _ ⟨x, rfl⟩; exact x.2
  have hcomm : topMap ≫ q = U.ι ≫ (q ▷ Δ[1]) ≫ H_B := by
    apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, horn_one_ι_eq_const_aux 0]
      have h0 : (P ◁ (const (stdSimplex.obj₀Equiv.symm 0) : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1])) =
          fst P _ ≫ ι₀ := by ext : 1 <;> simp [ι₀, comp_const]
      rw [reassoc_of% h0, ι₀_comp_assoc, hHB₀, Category.comp_id]
    · rw [hpo.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, ← comp_whiskerRight_assoc, hFq]
      have hcb : (const b : (F : SSet.{u}) ⟶ B) =
          stdSimplex.isTerminalObj₀.from (F : SSet.{u}) ≫ const b := (comp_const _ _).symm
      rw [hcb, comp_whiskerRight_assoc, hHBb, Category.assoc, hFq, comp_const, comp_const]
  let sq : CommSq topMap U.ι q ((q ▷ Δ[1]) ≫ H_B) := ⟨hcomm⟩
  let H_P : P ⊗ Δ[1] ⟶ P := sq.lift
  have hHP₀ : ι₀ ≫ H_P = 𝟙 P := by
    let j₀ : P ⟶ (Λ[1, 0] : SSet.{u}) :=
      Subcomplex.lift (const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ Δ[1]) (by
        rintro ⟨m⟩ _ ⟨x, rfl⟩
        induction m using SimplexCategory.rec with | _ d
        rw [mem_horn_iff_notMem_range]
        refine ⟨1, by decide, ?_⟩
        rintro ⟨t, ht⟩
        have h0 : ((const (stdSimplex.obj₀Equiv.{u}.symm 0) : P ⟶ Δ[1]).app (op ⦋d⦌) x) t = 0 := rfl
        rw [h0] at ht
        exact absurd ht (by decide))
    have hι₀ : ι₀ = lift (𝟙 P) j₀ ≫ Subcomplex.unionProd.ι₁ F Λ[1, 0] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₁_ι]
      ext : 1
      · simp [ι₀]
      · simp [ι₀, j₀]
    rw [hι₀, Category.assoc, Category.assoc, sq.fac_left, hpo.inl_desc, lift_fst]
  have hHP_F : (F.ι ▷ Δ[1]) ≫ H_P = fst (F : SSet.{u}) Δ[1] ≫ F.ι := by
    have hFι : (F.ι ▷ Δ[1]) = Subcomplex.unionProd.ι₂ F Λ[1, 0] ≫ U.ι :=
      (Subcomplex.unionProd.ι₂_ι F Λ[1, 0]).symm
    rw [hFι, Category.assoc, sq.fac_left, hpo.inr_desc]
  have hHP₁_le : Subcomplex.range (ι₁ ≫ H_P) ≤ F := by
    rw [range_le_fiber_iff, Category.assoc, sq.fac_right, ι₁_comp_assoc, hHB₁, comp_const]
  let r : P ⟶ (F : SSet.{u}) := Subcomplex.lift (ι₁ ≫ H_P) hHP₁_le
  have hrF : r ≫ F.ι = ι₁ ≫ H_P := Subcomplex.lift_ι _ _
  have hFr : F.ι ≫ r = 𝟙 (F : SSet.{u}) := by
    rw [← cancel_mono F.ι, Category.assoc, hrF, ← ι₁_comp_assoc, hHP_F, ι₁_fst_assoc,
      Category.id_comp]
  exact ⟨r, hFr, ⟨Homotopy.mk' H_P hHP₀ hrF.symm⟩⟩

/-- **Left-fibration fiber over a terminal vertex**: if `q : P ⟶ B` is a left fibration and `b` is
a terminal vertex of `B`, then the fiber inclusion `(fiber q b).ι : fiber q b ⟶ P` is a strong
deformation retract, hence both a `WeakEquivalence` and an `IsWeakHomotopyEquivalence`. -/
theorem weakEquivalence_fiber_terminal_of_leftFibration {P B : SSet.{u}} (q : P ⟶ B)
    [LeftFibration q] {b : B _⦋0⦌} (hb : B.IsTerminalVertex b) :
    WeakEquivalence (fiber q b).ι ∧ IsWeakHomotopyEquivalence (fiber q b).ι := by
  obtain ⟨r, hFr, ⟨H⟩⟩ := exists_deformRetract_fiber_terminal_of_leftFibration q hb
  exact ⟨weakEquivalence_of_deformRetract (fiber q b).ι r hFr H,
    isWeakHomotopyEquivalence_of_deformRetract (fiber q b).ι r hFr H⟩

private noncomputable def cylinderToLeftJoin (K : SSet.{u}) : K ⊗ Δ[1] ⟶ join Δ[0] K :=
  join.homEquiv.symm
    { p := snd K Δ[1]
      left := stdSimplex.isTerminalObj₀.from _
      right := (joinFiber (snd K Δ[1]) 1).ι ≫ fst K Δ[1] }

private lemma ι₀_cylinderToLeftJoin (K : SSet.{u}) :
    ι₀ ≫ cylinderToLeftJoin K = stdSimplex.isTerminalObj₀.from K ≫ join.inl Δ[0] K := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp, cylinderToLeftJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ x hx _ ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const, ι₀,
      lift_snd]
    ext ⟨m⟩ x; cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · cases m using SimplexCategory.rec with | _ n =>
    exfalso; have hm := (mem_joinFiber_iff _ _ x).1 hx 0
    rw [JoinData.precomp_p, ι₀, lift_snd] at hm
    have h0 : ((const (stdSimplex.obj₀Equiv.{u}.symm 0) : K ⟶ Δ[1]).app (op ⦋n⦌) x) 0 = 0 := rfl
    rw [h0] at hm; exact absurd hm (by decide)

private lemma ι₁_cylinderToLeftJoin (K : SSet.{u}) :
    ι₁ ≫ cylinderToLeftJoin K = join.inr Δ[0] K := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, cylinderToLeftJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ x hx _ ↦ ?_)
  · rw [JoinData.precomp_p, join.homEquiv_p, join.inr_π, ι₁, lift_snd]
    ext ⟨m⟩ x; cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ rfl
  · cases m using SimplexCategory.rec with | _ n =>
    exfalso; have hm := (mem_joinFiber_iff _ _ x).1 hx 0
    rw [JoinData.precomp_p, ι₁, lift_snd] at hm
    have h1 : ((const (stdSimplex.obj₀Equiv.{u}.symm 1) : K ⟶ Δ[1]).app (op ⦋n⦌) x) 0 = 1 := rfl
    rw [h1] at hm; exact absurd hm (by decide)
  · cases m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_right_app, join.homEquiv_inr_right_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (𝟙 K) _) (op ⦋n⦌)) x

private lemma const_whiskerRight_cylinderToLeftJoin {K : SSet.{u}} (k : K _⦋0⦌) :
    ((const k : Δ[0] ⟶ K) ▷ Δ[1]) ≫ cylinderToLeftJoin K =
      cylinderToLeftJoin Δ[0] ≫ join.map (𝟙 Δ[0]) (const k) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp_map, cylinderToLeftJoin, cylinderToLeftJoin,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine JoinData.ext (by simp) (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ x _ _ ↦ ?_)
  · cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · cases m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (whiskerRight_fst (const k) (Δ[1] : SSet.{u})) (op ⦋n⦌)) x

private lemma exists_initial_retraction_cylinder {B : SSet.{u}} {b : B _⦋0⦌}
    (hb : B.IsInitialVertex b) :
    ∃ H : B ⊗ Δ[1] ⟶ B,
      ι₀ ≫ H = const b ∧ ι₁ ≫ H = 𝟙 B ∧ ((const b : Δ[0] ⟶ B) ▷ Δ[1]) ≫ H = const b := by
  let pb : Δ[0] ⟶ B := const b
  have hrlp := (isInitialVertex_iff_rlp_π b).1 hb
  have : Mono pb := ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
  have := hrlp _ (monomorphisms.infer_property pb)
  let id_f : Δ[0] ⟶ coslice pb :=
    coslice.homEquiv.symm ⟨const b, comp_const (join.inl Δ[0] Δ[0]) b⟩
  have hid_π : id_f ≫ coslice.π pb = pb ≫ 𝟙 B := by
    rw [Category.comp_id, coslice.comp_π, Equiv.apply_symm_apply, comp_const]
  let sq : CommSq id_f pb (coslice.π pb) (𝟙 B) := ⟨hid_π⟩
  let η : join Δ[0] B ⟶ B := (coslice.homEquiv sq.lift).1
  have hη_inr : join.inr Δ[0] B ≫ η = 𝟙 B := (coslice.comp_π sq.lift).symm.trans sq.fac_right
  have hη_inl : join.inl Δ[0] B ≫ η = pb := (coslice.homEquiv sq.lift).2
  have hη_b : join.map (𝟙 Δ[0]) pb ≫ η = const b := by
    have h1 := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.fac_left
    rw [coslice.homEquiv_comp_coe] at h1
    exact h1.trans (congrArg Subtype.val (Equiv.apply_symm_apply coslice.homEquiv _))
  refine ⟨cylinderToLeftJoin B ≫ η, ?_, ?_, ?_⟩
  · rw [reassoc_of% (ι₀_cylinderToLeftJoin B), hη_inl, comp_const]
  · rw [reassoc_of% (ι₁_cylinderToLeftJoin B), hη_inr]
  · rw [reassoc_of% (const_whiskerRight_cylinderToLeftJoin b), hη_b, comp_const]

/-- **Deformation retraction onto the fiber of a right fibration over an initial vertex**: if
`q : P ⟶ B` is a right fibration and `b` is an initial vertex of `B`, then the fiber inclusion
`(fiber q b).ι : fiber q b ⟶ P` admits a retraction `r` with a simplicial homotopy from
`r ≫ (fiber q b).ι` to `𝟙 P`. -/
theorem exists_deformRetract_fiber_initial_of_rightFibration {P B : SSet.{u}} (q : P ⟶ B)
    [RightFibration q] {b : B _⦋0⦌} (hb : B.IsInitialVertex b) :
    ∃ r : P ⟶ (fiber q b : SSet.{u}),
      (fiber q b).ι ≫ r = 𝟙 (fiber q b : SSet.{u}) ∧
      Nonempty (Homotopy (r ≫ (fiber q b).ι) (𝟙 P)) := by
  obtain ⟨H_B, hHB₀, hHB₁, hHBb⟩ := exists_initial_retraction_cylinder hb
  let F : P.Subcomplex := fiber q b
  let U : (P ⊗ Δ[1]).Subcomplex := F.unionProd Λ[1, 1]
  have hU_right : rightAnodyneExtensions U.ι :=
    rightAnodyneExtensions_unionProd_ι F Λ[1, 1]
      (rightAnodyneExtensions.horn_ι (n := 1) (i := (1 : Fin 2)) (by decide))
  rw [rightAnodyneExtensions_eq_llp] at hU_right
  have : HasLiftingProperty U.ι q := hU_right q (mem_rightFibrations q)
  have h_glue : (F.ι ▷ (Λ[1, 1] : SSet.{u})) ≫ fst P _ =
      ((F : SSet.{u}) ◁ Λ[1, 1].ι) ≫ (fst (F : SSet.{u}) Δ[1] ≫ F.ι) := by
    rw [whiskerRight_fst, whiskerLeft_fst_assoc]
  have hpo := Subcomplex.unionProd.isPushout F Λ[1, 1]
  let topMap : (U : SSet.{u}) ⟶ P := hpo.desc (fst P _) (fst (F : SSet.{u}) Δ[1] ≫ F.ι) h_glue
  have hFq : F.ι ≫ q = const b := by
    rw [← range_le_fiber_iff]
    rintro _ _ ⟨x, rfl⟩; exact x.2
  have hcomm : topMap ≫ q = U.ι ≫ (q ▷ Δ[1]) ≫ H_B := by
    apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, horn_one_ι_eq_const_aux 1]
      have h1 : (P ◁ (const (stdSimplex.obj₀Equiv.symm 1) : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1])) =
          fst P _ ≫ ι₁ := by ext : 1 <;> simp [ι₁, comp_const]
      rw [reassoc_of% h1, ι₁_comp_assoc, hHB₁, Category.comp_id]
    · rw [hpo.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, ← comp_whiskerRight_assoc, hFq]
      have hcb : (const b : (F : SSet.{u}) ⟶ B) =
          stdSimplex.isTerminalObj₀.from (F : SSet.{u}) ≫ const b := (comp_const _ _).symm
      rw [hcb, comp_whiskerRight_assoc, hHBb, Category.assoc, hFq, comp_const, comp_const]
  let sq : CommSq topMap U.ι q ((q ▷ Δ[1]) ≫ H_B) := ⟨hcomm⟩
  let H_P : P ⊗ Δ[1] ⟶ P := sq.lift
  have hHP₁ : ι₁ ≫ H_P = 𝟙 P := by
    let j₁ : P ⟶ (Λ[1, 1] : SSet.{u}) :=
      Subcomplex.lift (const (stdSimplex.obj₀Equiv.symm 1) : P ⟶ Δ[1]) (by
        rintro ⟨m⟩ _ ⟨x, rfl⟩
        induction m using SimplexCategory.rec with | _ d
        rw [mem_horn_iff_notMem_range]
        refine ⟨0, by decide, ?_⟩
        rintro ⟨t, ht⟩
        have h1 : ((const (stdSimplex.obj₀Equiv.{u}.symm 1) : P ⟶ Δ[1]).app (op ⦋d⦌) x) t = 1 := rfl
        rw [h1] at ht
        exact absurd ht (by decide))
    have hι₁ : ι₁ = lift (𝟙 P) j₁ ≫ Subcomplex.unionProd.ι₁ F Λ[1, 1] ≫ U.ι := by
      rw [Subcomplex.unionProd.ι₁_ι]
      ext : 1
      · simp [ι₁]
      · simp [ι₁, j₁]
    rw [hι₁, Category.assoc, Category.assoc, sq.fac_left, hpo.inl_desc, lift_fst]
  have hHP_F : (F.ι ▷ Δ[1]) ≫ H_P = fst (F : SSet.{u}) Δ[1] ≫ F.ι := by
    have hFι : (F.ι ▷ Δ[1]) = Subcomplex.unionProd.ι₂ F Λ[1, 1] ≫ U.ι :=
      (Subcomplex.unionProd.ι₂_ι F Λ[1, 1]).symm
    rw [hFι, Category.assoc, sq.fac_left, hpo.inr_desc]
  have hHP₀_le : Subcomplex.range (ι₀ ≫ H_P) ≤ F := by
    rw [range_le_fiber_iff, Category.assoc, sq.fac_right, ι₀_comp_assoc, hHB₀, comp_const]
  let r : P ⟶ (F : SSet.{u}) := Subcomplex.lift (ι₀ ≫ H_P) hHP₀_le
  have hrF : r ≫ F.ι = ι₀ ≫ H_P := Subcomplex.lift_ι _ _
  have hFr : F.ι ≫ r = 𝟙 (F : SSet.{u}) := by
    rw [← cancel_mono F.ι, Category.assoc, hrF, ← ι₀_comp_assoc, hHP_F, ι₀_fst_assoc,
      Category.id_comp]
  exact ⟨r, hFr, ⟨Homotopy.mk' H_P hrF.symm hHP₁⟩⟩

/-- **Right-fibration fiber over an initial vertex**: if `q : P ⟶ B` is a right fibration and `b` is
an initial vertex of `B`, then the fiber inclusion `(fiber q b).ι : fiber q b ⟶ P` is both a
`WeakEquivalence` and an `IsWeakHomotopyEquivalence`. -/
theorem weakEquivalence_fiber_initial_of_rightFibration {P B : SSet.{u}} (q : P ⟶ B)
    [RightFibration q] {b : B _⦋0⦌} (hb : B.IsInitialVertex b) :
    WeakEquivalence (fiber q b).ι ∧ IsWeakHomotopyEquivalence (fiber q b).ι := by
  obtain ⟨r, hFr, ⟨hH_sym⟩⟩ := exists_deformRetract_fiber_initial_of_rightFibration q hb
  have hH_id : Homotopy ((fiber q b).ι ≫ r) (𝟙 (fiber q b : SSet.{u})) :=
    RelativeMorphism.Homotopy.ofEq (congrArg _ hFr)
  exact ⟨modelCategoryQuillen.weakEquivalence_of_homotopyEquiv (fiber q b).ι r hH_id hH_sym,
    IsWeakHomotopyEquivalence.of_homotopy (fiber q b).ι hH_id hH_sym⟩

end FiberTerminalInitial

end SSet
