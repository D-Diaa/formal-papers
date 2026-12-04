module

public import PaperLib.CategoryTheory.HigherToposAlgebra.MinimalSerre
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Cone Contractions, Loop-Space Shifting, and Milnor–Kan Contractibility

Building on `MinimalSerre` (right properness of the Kan–Quillen model structure on `SSet`), this
module establishes:

1. **Cone and coslice contractibility**: explicit simplicial contractions of `A ⋆ Δ[0]` and
   `coslice (const x₀ : Δ[0] ⟶ X)`, together with `Fibration (coslice.π (const x₀))` when `X`
   is a Kan complex.
2. **Simplicial loop-space shift**: using a natural join-cylinder map
   `(Δ[0] ⋆ X) ⊗ Δ[1] ⟶ Δ[0] ⋆ (X ⊗ Δ[1])`, we obtain a surjection
   `KanComplex.π n Ω c₀ → KanComplex.π (n + 1) K x₀` for the loop space
   `Ω = pullback (const x₀) (coslice.π (const x₀))`.
3. **Milnor–Kan contractibility**: combining loop-space shifting, right properness
   (`weakEquivalence_of_isPullback_of_fibration`), minimal sub-Kan-complexes
   (`sf_ex_minimalSubfib`), and minimal Kan homotopy rigidity (`MinimalKan`), we prove
   `isWeaklyContractible_of_weakEquivalence_terminal`.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### 1. Join Contractions, Coslice Contractibility, and `Fibration (coslice.π (const x₀))` -/

section JoinAndCoslice

/-- The order-preserving map `max : Fin 2 × Fin 2 →o Fin 2`. -/
private def fin2MaxOrderHom : Fin 2 × Fin 2 →o Fin 2 where
  toFun z := max z.1 z.2
  monotone' _ _ h := max_le_max h.1 h.2

/-- The join-max morphism `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` induced by `max : Fin 2 × Fin 2 →o Fin 2`. -/
private noncomputable def stdSimplexOneMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (fin2MaxOrderHom.comp
      ((stdSimplex.objEquiv z.1).toOrderHom.prod (stdSimplex.objEquiv z.2).toOrderHom)))

/-- Explicit simplicial contraction `(A ⋆ Δ[0]) ⊗ Δ[1] ⟶ A ⋆ Δ[0]` onto the cone point. -/
private noncomputable def rightConeContract (A : SSet.{u}) :
    (join A Δ[0]) ⊗ Δ[1] ⟶ join A Δ[0] :=
  let pMap : (join A Δ[0]) ⊗ Δ[1] ⟶ Δ[1] :=
    (join.π A Δ[0] ▷ Δ[1]) ≫ stdSimplexOneMax
  join.homEquiv.symm
    { p := pMap
      left :=
        Subcomplex.lift ((joinFiber pMap 0).ι ≫ fst _ _) (by
          rintro ⟨m⟩ _ ⟨⟨z, hz⟩, rfl⟩
          induction m using SimplexCategory.rec with | _ d
          rw [join.univ_p, mem_joinFiber_iff]
          rw [mem_joinFiber_iff] at hz
          intro j
          have hmax : max ((join.π A Δ[0]).app _ z.1 j) (z.2 j) = 0 := hz j
          exact le_antisymm ((le_max_left _ _).trans hmax.le) (Fin.zero_le _)) ≫
          (join.univ A Δ[0]).left
      right := stdSimplex.isTerminalObj₀.from _ }

private lemma ι₀_rightConeContract (A : SSet.{u}) :
    ι₀ ≫ rightConeContract A = 𝟙 (join A Δ[0]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, rightConeContract, Equiv.apply_symm_apply, join.homEquiv_id]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx hx' ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · rw [JoinData.precomp_p]
    dsimp only
    rw [join.univ_p]
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change max ((join.π A Δ[0]).app _ x j) 0 = (join.π A Δ[0]).app _ x j
    exact max_eq_left (Fin.zero_le _)
  · induction m using SimplexCategory.rec with | _ d
    rw [JoinData.precomp_left_app]
    rfl
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma ι₁_rightConeContract (A : SSet.{u}) :
    ι₁ ≫ rightConeContract A =
      const ((join.inr A Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  have hconst : const ((join.inr A Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      stdSimplex.isTerminalObj₀.from (join A Δ[0]) ≫ join.inr A Δ[0] := by
    rw [← const_comp,
      stdSimplex.isTerminalObj₀.hom_ext
        (const (stdSimplex.obj₀Equiv.{u}.symm 0))
        (stdSimplex.isTerminalObj₀.from (join A Δ[0]))]
  rw [hconst]
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp, rightConeContract, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inr_π, comp_const]
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change max ((join.π A Δ[0]).app _ x j) 1 = 1
    exact max_eq_right (Fin.le_last _)
  · induction m using SimplexCategory.rec with | _ d
    exfalso
    have h0 := (mem_joinFiber_iff _ 0 x).1 hx 0
    have h1 : max ((join.π A Δ[0]).app _ x 0) 1 = 1 := max_eq_right (Fin.le_last _)
    change max ((join.π A Δ[0]).app _ x 0) 1 = 0 at h0
    rw [h1] at h0
    exact absurd h0 (by decide)
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- `|Δ[0]|` is a subsingleton topological space. -/
theorem subsingleton_toTop_stdSimplex_zero : Subsingleton |(Δ[0] : SSet.{u})| :=
  inferInstance

/-- `|Δ[0]|` is contractible. -/
theorem contractibleSpace_toTop_stdSimplex_zero :
    ContractibleSpace |(Δ[0] : SSet.{u})| :=
  let e : |(Δ[0] : SSet.{u})| ≃ₜ PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ default
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  e.contractibleSpace_iff.2 inferInstance

/-- The geometric realization `|A ⋆ Δ[0]|` of any right cone is contractible. -/
theorem contractibleSpace_toTop_join_stdSimplex_zero (A : SSet.{u}) :
    ContractibleSpace |join A Δ[0]| := by
  let pt : (join A Δ[0]) _⦋0⦌ :=
    (join.inr A Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have h1 : stdSimplex.isTerminalObj₀.from (join A Δ[0]) ≫ const pt = const pt :=
    comp_const _ _
  let H : Homotopy (𝟙 (join A Δ[0])) (stdSimplex.isTerminalObj₀.from (join A Δ[0]) ≫ const pt) :=
    Homotopy.mk' (rightConeContract A) (ι₀_rightConeContract A)
      ((ι₁_rightConeContract A).trans h1.symm)
  let heq : ContinuousMap.HomotopyEquiv |join A Δ[0]| |(Δ[0] : SSet.{u})| :=
    { toFun := (toTop.map (stdSimplex.isTerminalObj₀.from (join A Δ[0]))).hom
      invFun := (toTop.map (const pt)).hom
      left_inv := by
        have hH := H.toTop.symm
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hH
        exact ⟨hH⟩
      right_inv := by
        have hcomp : (toTop.map (stdSimplex.isTerminalObj₀.from (join A Δ[0]))).hom.comp
            (toTop.map (const pt)).hom = ContinuousMap.id |(Δ[0] : SSet.{u})| := by
          ext x
          exact subsingleton_toTop_stdSimplex_zero.elim _ _
        rw [hcomp] }
  exact heq.contractibleSpace_iff.2 contractibleSpace_toTop_stdSimplex_zero

/-- Vertex value of the base projection `Δ[0] ⋆ (C ⊗ Δ[1]) ⟶ Δ[1]` sending the cone point and
`C × {0}` to `0`, and `C × {1}` to `1`. -/
private def cosliceContractVertex {C : SSet.{u}} {d : ℕ}
    (e : JoinData Δ[d] Δ[0] (C ⊗ Δ[1])) (j : Fin (d + 1)) : Fin 2 :=
  if hj : yonedaEquiv e.p j = 0 then 0
  else
    ((e.right ≫ snd C Δ[1]).app (op ⦋0⦌)
      ⟨stdSimplex.obj₀Equiv.symm j,
        (obj₀Equiv_symm_mem_joinFiber_iff e.p 1 j).2 (Fin.eq_one_of_ne_zero _ hj)⟩) 0

private lemma monotone_cosliceContractVertex {C : SSet.{u}} {d : ℕ}
    (e : JoinData Δ[d] Δ[0] (C ⊗ Δ[1])) : Monotone (cosliceContractVertex e) := by
  intro j k hjk
  dsimp only [cosliceContractVertex]
  by_cases hj : yonedaEquiv e.p j = 0
  · rw [dite_eq_left hj]; exact Fin.zero_le _
  · have hj1 : yonedaEquiv e.p j = 1 := Fin.eq_one_of_ne_zero _ hj
    have hk1 : yonedaEquiv e.p k = 1 :=
      le_antisymm (Fin.le_last _) (hj1 ▸ stdSimplex.monotone_apply _ hjk)
    have hk : ¬ yonedaEquiv e.p k = 0 := by rw [hk1]; decide
    rw [dite_eq_right hj, dite_eq_right hk]
    exact joinFiber_hom_vertex_le (e.right ≫ snd C Δ[1]) hjk hj1 hk1

private lemma cosliceContractVertex_precomp {C : SSet.{u}} {d d' : ℕ}
    (e : JoinData Δ[d] Δ[0] (C ⊗ Δ[1])) (g : Δ[d'] ⟶ Δ[d]) (j : Fin (d' + 1)) :
    cosliceContractVertex (e.precomp g) j = cosliceContractVertex e (yonedaEquiv g j) := by
  have hp := e.yonedaEquiv_precomp_p_apply g j
  have hv := stdSimplex.hom_app_obj₀Equiv_symm g j
  dsimp only [cosliceContractVertex]
  by_cases hj : yonedaEquiv e.p (yonedaEquiv g j) = 0
  · rw [dite_eq_left (hp.trans hj), dite_eq_left hj]
  · rw [dite_eq_right (hp ▸ hj), dite_eq_right hj]
    change (snd C Δ[1]).app (op ⦋0⦌)
      ((e.precomp g).right.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, _⟩) 0 = _
    rw [JoinData.precomp_right_app]
    simp only [hv]; rfl

/-- The projection `Δ[0] ⋆ (C ⊗ Δ[1]) ⟶ Δ[1]` collapsing `Δ[0]` and `C × {0}` onto `0`. -/
private noncomputable def cosliceContractProj (C : SSet.{u}) :
    join Δ[0] (C ⊗ Δ[1]) ⟶ Δ[1] where
  app := fun ⟨⟨d⟩⟩ ↦ TypeCat.ofHom fun x ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨cosliceContractVertex (join.objEquiv x), monotone_cosliceContractVertex _⟩)
  naturality n m f := by
    ext x
    induction n using Opposite.rec with | op n
    induction m using Opposite.rec with | op m
    induction n using SimplexCategory.rec with | _ d
    induction m using SimplexCategory.rec with | _ d'
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change cosliceContractVertex (join.objEquiv ((join Δ[0] (C ⊗ Δ[1])).map f x)) j =
      cosliceContractVertex (join.objEquiv x) (f.unop.toOrderHom j)
    rw [join.objEquiv_map f x, cosliceContractVertex_precomp]
    rfl

private lemma cosliceContractProj_app_apply {C : SSet.{u}} {d : ℕ}
    (x : (join Δ[0] (C ⊗ Δ[1])) _⦋d⦌) (j : Fin (d + 1)) :
    (cosliceContractProj C).app (op ⦋d⦌) x j = cosliceContractVertex (join.objEquiv x) j := rfl

/-- The map `Δ[0] ⋆ (C ⊗ Δ[1]) ⟶ Δ[0] ⋆ C` collapsing `C × {0}` onto the cone point and fixing
`C × {1}`. -/
private noncomputable def cosliceContractJoin (C : SSet.{u}) :
    join Δ[0] (C ⊗ Δ[1]) ⟶ join Δ[0] C :=
  have hp_le : joinFiber (cosliceContractProj C) 1 ≤
      joinFiber (join.univ Δ[0] (C ⊗ Δ[1])).p 1 := by
    intro ⟨m⟩ x hx
    induction m using SimplexCategory.rec with | _ d
    rw [join.univ_p, mem_joinFiber_iff]
    rw [mem_joinFiber_iff] at hx
    intro j
    have hxj : cosliceContractVertex (join.objEquiv x) j = 1 := by
      simpa only [cosliceContractProj_app_apply] using hx j
    by_contra hne
    have hne' : yonedaEquiv (join.objEquiv x).p j ≠ 1 := by
      rwa [← join.π_app]
    have h0 : yonedaEquiv (join.objEquiv x).p j = 0 := by
      have : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
      exact this _ hne'
    rw [cosliceContractVertex, dite_eq_left h0] at hxj
    exact absurd hxj (by decide)
  join.homEquiv.symm
    { p := cosliceContractProj C
      left := stdSimplex.isTerminalObj₀.from _
      right := Subcomplex.homOfLE hp_le ≫ (join.univ Δ[0] (C ⊗ Δ[1])).right ≫ fst C Δ[1] }

private lemma inl_cosliceContractJoin (C : SSet.{u}) :
    join.inl Δ[0] (C ⊗ Δ[1]) ≫ cosliceContractJoin C = join.inl Δ[0] C := by
  have hp : join.inl Δ[0] (C ⊗ Δ[1]) ≫ cosliceContractProj C =
      const (stdSimplex.const 1 0 _) := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change ((cosliceContractProj C).app (op ⦋d⦌)
      ((join.inl Δ[0] (C ⊗ Δ[1])).app (op ⦋d⦌) x)) j = 0
    rw [cosliceContractProj_app_apply]
    have h0 : yonedaEquiv (join.objEquiv ((join.inl Δ[0] (C ⊗ Δ[1])).app (op ⦋d⦌) x)).p j = 0 := by
      have hπ := congrArg (fun f : Δ[0] ⟶ Δ[1] ↦ f.app (op ⦋d⦌) x j) (join.inl_π Δ[0] (C ⊗ Δ[1]))
      rw [← join.π_app]
      exact hπ
    rw [cosliceContractVertex, dite_eq_left h0]
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, cosliceContractJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ y hy _ ↦ ?_)
  · rw [JoinData.precomp_p, hp, join.homEquiv_p, join.inl_π]
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · induction m using SimplexCategory.rec with | _ d
    exfalso
    have hm := (mem_joinFiber_iff _ 1 y).1 hy 0
    rw [JoinData.precomp_p, hp] at hm
    have h0 : ((const (stdSimplex.const 1 0 (op ⦋0⦌)) : Δ[0] ⟶ Δ[1]).app (op ⦋d⦌) y) 0 = 0 := rfl
    rw [h0] at hm
    exact absurd hm (by decide)

private lemma map_ι₀_cosliceContractJoin (C : SSet.{u}) :
    join.map (𝟙 Δ[0]) ι₀ ≫ cosliceContractJoin C =
      stdSimplex.isTerminalObj₀.from (join Δ[0] C) ≫ join.inl Δ[0] C := by
  have hp : join.map (𝟙 Δ[0]) ι₀ ≫ cosliceContractProj C = const (stdSimplex.const 1 0 _) := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change ((cosliceContractProj C).app (op ⦋d⦌)
      ((join.map (𝟙 Δ[0]) ι₀).app (op ⦋d⦌) x)) j = 0
    rw [cosliceContractProj_app_apply, join.objEquiv_map_app, cosliceContractVertex]
    split_ifs with h0
    · rfl
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, JoinData.postcomp_right_app,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι₀_snd]
      rfl
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp, cosliceContractJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ y hy _ ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, hp, join.homEquiv_p, join.inl_π, comp_const]
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · induction m using SimplexCategory.rec with | _ d
    exfalso
    have hm := (mem_joinFiber_iff _ 1 y).1 hy 0
    rw [JoinData.precomp_p, hp] at hm
    have h0 : ((const (stdSimplex.const 1 0 (op ⦋0⦌)) :
        join Δ[0] C ⟶ Δ[1]).app (op ⦋d⦌) y) 0 = 0 := rfl
    rw [h0] at hm
    exact absurd hm (by decide)

private lemma map_ι₁_cosliceContractJoin (C : SSet.{u}) :
    join.map (𝟙 Δ[0]) ι₁ ≫ cosliceContractJoin C = 𝟙 (join Δ[0] C) := by
  have hp : join.map (𝟙 Δ[0]) ι₁ ≫ cosliceContractProj C = join.π Δ[0] C := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change ((cosliceContractProj C).app (op ⦋d⦌)
      ((join.map (𝟙 Δ[0]) ι₁).app (op ⦋d⦌) x)) j = (join.π Δ[0] C).app (op ⦋d⦌) x j
    rw [cosliceContractProj_app_apply, join.objEquiv_map_app, cosliceContractVertex]
    split_ifs with h0
    · rw [JoinData.postcomp_p] at h0
      rw [join.π_app]; exact h0.symm
    · rw [JoinData.postcomp_p] at h0
      have h1 : yonedaEquiv (join.objEquiv x).p j = 1 := Fin.eq_one_of_ne_zero _ h0
      rw [join.π_app, h1, NatTrans.comp_app, ConcreteCategory.comp_apply,
        JoinData.postcomp_right_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι₁_snd]
      rfl
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, cosliceContractJoin, Equiv.apply_symm_apply, join.homEquiv_id]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ x hx hx' ↦ ?_)
  · rw [JoinData.precomp_p]
    dsimp only
    rw [join.univ_p, hp]
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · induction m using SimplexCategory.rec with | _ d
    rw [JoinData.precomp_right_app]
    dsimp only
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    have hmap : (join.univ Δ[0] (C ⊗ Δ[1])).precomp (join.map (𝟙 Δ[0]) ι₁) =
        (join.univ Δ[0] C).postcomp (𝟙 Δ[0]) ι₁ := by
      rw [← join.homEquiv_apply]
      have h := join.homEquiv_comp_map (𝟙 (join Δ[0] C)) (𝟙 Δ[0]) ι₁
      rw [Category.id_comp, join.homEquiv_id] at h
      exact h
    have hx_l : x ∈ (joinFiber ((join.univ Δ[0] (C ⊗ Δ[1])).precomp
        (join.map (𝟙 Δ[0]) ι₁)).p 1).obj (op ⦋d⦌) := by
      rw [JoinData.precomp_p, join.univ_p, join.map_π]
      rwa [join.univ_p] at hx'
    have hx_r : x ∈ (joinFiber ((join.univ Δ[0] C).postcomp (𝟙 Δ[0]) ι₁).p 1).obj (op ⦋d⦌) := by
      rwa [JoinData.postcomp_p]
    have hxm : (join.map (𝟙 Δ[0]) ι₁).app (op ⦋d⦌) x ∈
        (joinFiber (join.univ Δ[0] (C ⊗ Δ[1])).p 1).obj (op ⦋d⦌) := by
      have := (mem_joinFiber_iff _ 1 x).1 hx'
      rw [join.univ_p, mem_joinFiber_iff]
      intro j
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join.map_π,
        join.univ_p] using this j
    have hc := JoinData.congr_right_app hmap x hx_l hx_r
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app] at hc
    exact (congrArg ((fst C Δ[1]).app (op ⦋d⦌))
      ((congrArg ((join.univ Δ[0] (C ⊗ Δ[1])).right.app (op ⦋d⦌))
        (Subtype.ext rfl)).trans hc)).trans
      (by rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι₁_fst]; rfl)

/-- Explicit simplicial contraction of `coslice (const x₀ : Δ[0] ⟶ X)` onto its identity vertex. -/
private noncomputable def cosliceContract (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    let C := coslice (const x₀ : Δ[0] ⟶ X)
    let id₀ : C _⦋0⦌ :=
      coslice.objEquiv.symm ⟨const x₀, comp_const _ _⟩
    Homotopy (const id₀ : C ⟶ C) (𝟙 C) := by
  intro C id₀
  let H : C ⊗ Δ[1] ⟶ C :=
    coslice.homEquiv.symm
      ⟨cosliceContractJoin C ≫ (coslice.homEquiv (𝟙 C)).1, by
        rw [← Category.assoc, inl_cosliceContractJoin C, (coslice.homEquiv (𝟙 C)).2]⟩
  refine Homotopy.mk' H ?_ ?_
  · apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      reassoc_of% (map_ι₀_cosliceContractJoin C), (coslice.homEquiv (𝟙 C)).2, comp_const]
    have hconst_eq : (const id₀ : C ⟶ C) = stdSimplex.isTerminalObj₀.from C ≫ const id₀ :=
      (comp_const _ _).symm
    rw [hconst_eq, coslice.homEquiv_comp_coe, ← yonedaEquiv_symm_zero id₀,
      ← coslice.objEquiv_apply, Equiv.apply_symm_apply, comp_const]
  · apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      reassoc_of% (map_ι₁_cosliceContractJoin C)]

/-- For every simplicial set `X` and vertex `x₀`, the coslice `X_{x₀/}` is weakly contractible. -/
theorem isWeaklyContractible_coslice_const (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    IsWeaklyContractible (coslice (const x₀ : Δ[0] ⟶ X)) :=
  IsWeaklyContractible.of_homotopy (cosliceContract X x₀)

/-- For every simplicial set `X` and vertex `x₀`, the terminal map `X_{x₀/} ⟶ Δ[0]` is a
Kan–Quillen weak equivalence. -/
theorem weakEquivalence_coslice_const_terminal (X : SSet.{u}) (x₀ : X _⦋0⦌) :
    WeakEquivalence (stdSimplex.isTerminalObj₀.from (coslice (const x₀ : Δ[0] ⟶ X))) := by
  let C := coslice (const x₀ : Δ[0] ⟶ X)
  let id₀ : C _⦋0⦌ := coslice.objEquiv.symm ⟨const x₀, comp_const _ _⟩
  exact modelCategoryQuillen.weakEquivalence_of_homotopyEquiv
    (stdSimplex.isTerminalObj₀.from C) (const id₀)
    (by rw [comp_const]; exact cosliceContract X x₀)
    (RelativeMorphism.Homotopy.ofEq (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- If `K` is a Kan complex, the coslice projection `coslice.π (const x₀) : K_{x₀/} ⟶ K` is a
Kan fibration. -/
theorem fibration_coslice_π_const {K : SSet.{u}} [KanComplex K] (x₀ : K _⦋0⦌) :
    Fibration (coslice.π (const x₀ : Δ[0] ⟶ K)) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A₀ B₀ i₀ h
  simp only [modelCategoryQuillen.J, iSup_iff] at h
  rcases h with ⟨m, ⟨j⟩⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let A : (Δ[0] : SSet.{u}).Subcomplex := ∂Δ[0]
  let B : (Δ[m + 1] : SSet.{u}).Subcomplex := Λ[m + 1, j]
  let U : (join Δ[0] Δ[m + 1]).Subcomplex := A.unionJoin B
  have hA_empty : ¬ (A : SSet.{u}).Nonempty := by
    intro hne
    obtain ⟨z⟩ := hne
    have : z.1 ∈ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
      boundary_zero ▸ z.2
    exact this
  have h_inr_A : IsIso (join.inr (A : SSet.{u}) Δ[m + 1]) := join.isIso_inr hA_empty
  have h_inr_B : IsIso (join.inr (A : SSet.{u}) (B : SSet.{u})) := join.isIso_inr hA_empty
  let f₁ : join (A : SSet.{u}) Δ[m + 1] ⟶ K := inv (join.inr (A : SSet.{u}) Δ[m + 1]) ≫ v
  let f₂ : join Δ[0] (B : SSet.{u}) ⟶ K := (coslice.homEquiv u).1
  have h_glue : join.map (𝟙 (A : SSet.{u})) B.ι ≫ f₁ = join.map A.ι (𝟙 (B : SSet.{u})) ≫ f₂ := by
    rw [← cancel_epi (join.inr (A : SSet.{u}) (B : SSet.{u}))]
    rw [join.inr_map_assoc, join.inr_map_assoc, Category.id_comp]
    dsimp [f₁]
    rw [IsIso.hom_inv_id_assoc, ← sq.w, coslice.comp_π]
  let φ : (U : SSet.{u}) ⟶ K := (Subcomplex.unionJoin.isPushout A B).desc f₁ f₂ h_glue
  have hU_anod : anodyneExtensions U.ι := by
    refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq anodyneExtensions
      (join.stdSimplexIso 0 (m + 1))
      (join.preimage_unionJoin_boundary_horn 0 (Nat.succ_ne_zero m) j)).2 ?_
    exact anodyneExtensions.horn_ι _
  have hfib_K : Fibration (stdSimplex.isTerminalObj₀.from K) :=
    (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from K)
      stdSimplex.isTerminalObj₀).1 ‹KanComplex K›
  have hrlp : anodyneExtensions.rlp (stdSimplex.isTerminalObj₀.from K) := by
    have hfib : (fibrations SSet.{u}) (stdSimplex.isTerminalObj₀.from K) :=
      mem_fibrations (stdSimplex.isTerminalObj₀.from K)
    rw [modelCategoryQuillen.fibrations_eq, ← rlp_llp_rlp, ← anodyneExtensions_eq_llp_rlp] at hfib
    exact hfib
  have : HasLiftingProperty U.ι (stdSimplex.isTerminalObj₀.from K) := hrlp U.ι hU_anod
  let sqK : CommSq φ U.ι (stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let τ : join Δ[0] Δ[m + 1] ⟶ K := sqK.lift
  have hτ_f₂ : join.map (𝟙 Δ[0]) B.ι ≫ τ = f₂ := by
    rw [← Subcomplex.unionJoin.ι₂_ι_assoc A B, sqK.fac_left]
    exact (Subcomplex.unionJoin.isPushout A B).inr_desc f₁ f₂ h_glue
  have hτ_f₁ : join.map A.ι (𝟙 Δ[m + 1]) ≫ τ = f₁ := by
    rw [← Subcomplex.unionJoin.ι₁_ι_assoc A B, sqK.fac_left]
    exact (Subcomplex.unionJoin.isPushout A B).inl_desc f₁ f₂ h_glue
  have hτ_inl : join.inl Δ[0] Δ[m + 1] ≫ τ = const x₀ := by
    have hinl : join.inl Δ[0] Δ[m + 1] = join.inl Δ[0] (B : SSet.{u}) ≫ join.map (𝟙 Δ[0]) B.ι := by
      rw [join.inl_map, Category.id_comp]
    rw [hinl, Category.assoc, hτ_f₂]
    exact (coslice.homEquiv u).2
  let l : Δ[m + 1] ⟶ coslice (const x₀ : Δ[0] ⟶ K) := coslice.homEquiv.symm ⟨τ, hτ_inl⟩
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply coslice.hom_ext
    rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]
    exact hτ_f₂
  · rw [coslice.comp_π, Equiv.apply_symm_apply]
    have hinr : join.inr Δ[0] Δ[m + 1] =
        join.inr (A : SSet.{u}) Δ[m + 1] ≫ join.map A.ι (𝟙 Δ[m + 1]) := by
      rw [join.inr_map, Category.id_comp]
    rw [hinr, Category.assoc, hτ_f₁]
    dsimp [f₁]
    rw [IsIso.hom_inv_id_assoc]

end JoinAndCoslice

/-! ### 2. Loop-Space Shift for Simplicial Homotopy Groups -/

section LoopSpaceShift

/-- The cleaned isomorphism `Δ[0] ⋆ Δ[n] ≅ Δ[n + 1]`, eliminating `0 + n + 1` vs `n + 1`. -/
private noncomputable def coneStdSimplexIso (n : ℕ) :
    join (Δ[0] : SSet.{u}) Δ[n] ≅ Δ[n + 1] :=
  (join.stdSimplexIso 0 n).trans (eqToIso (by rw [Nat.zero_add]))

private lemma yonedaEquiv_inl_coneStdSimplexIso_hom (n : ℕ) :
    yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom) 0 = 0 := by
  have hval : ((yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom) 0) : ℕ) =
      0 := by
    have heq : join.inl (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom =
        (join.inl Δ[0] Δ[n] ≫ (join.stdSimplexIso 0 n).hom) ≫
          (eqToIso (by rw [Nat.zero_add] : (Δ[0 + n + 1] : SSet.{u}) = Δ[n + 1])).hom :=
      (Category.assoc _ _ _).symm
    rw [heq]
    have h0 : ((yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[n] ≫
        (join.stdSimplexIso 0 n).hom) 0) : ℕ) = 0 := by
      rw [join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{u}]
      rfl
    have hcast : ∀ {a b : ℕ} (hab : a = b) (s : (Δ[a] : SSet.{u}) _⦋0⦌),
        (((eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) hab)).hom.app (op ⦋0⦌) s) 0 : ℕ) =
          (s 0 : ℕ) := by
      rintro a _ rfl s; rfl
    rw [yonedaEquiv_comp]
    exact (hcast (Nat.zero_add n |> fun h' ↦ congrArg (· + 1) h') _).trans h0
  exact Fin.ext hval

private lemma yonedaEquiv_inr_coneStdSimplexIso_hom (n : ℕ) (j : Fin (n + 1)) :
    yonedaEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom) j = j.succ := by
  have hval : ((yonedaEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n] ≫
      (coneStdSimplexIso n).hom) j) : ℕ) = (j : ℕ) + 1 := by
    have heq : join.inr (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom =
        (join.inr Δ[0] Δ[n] ≫ (join.stdSimplexIso 0 n).hom) ≫
          (eqToIso (by rw [Nat.zero_add] : (Δ[0 + n + 1] : SSet.{u}) = Δ[n + 1])).hom :=
      (Category.assoc _ _ _).symm
    rw [heq]
    have h0 : ((yonedaEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n] ≫
        (join.stdSimplexIso 0 n).hom) j) : ℕ) = 1 + (j : ℕ) := by
      rw [join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{u}]
      rfl
    have hcast : ∀ {a b : ℕ} (hab : a = b) (s : (Δ[a] : SSet.{u}) _⦋n⦌),
        (((eqToIso (congrArg (fun k ↦ (Δ[k] : SSet.{u})) hab)).hom.app (op ⦋n⦌) s) j : ℕ) =
          (s j : ℕ) := by
      rintro a _ rfl s; rfl
    rw [yonedaEquiv_comp]
    exact ((hcast (Nat.zero_add n |> fun h' ↦ congrArg (· + 1) h') _).trans h0).trans (by omega)
  exact Fin.ext (by simpa using hval)

/-- Natural cylinder-exchange map `(Δ[0] ⋆ X) ⊗ Δ[1] ⟶ Δ[0] ⋆ (X ⊗ Δ[1])`. -/
private noncomputable def joinCylinderMap (X : SSet.{u}) :
    (join Δ[0] X) ⊗ Δ[1] ⟶ join Δ[0] (X ⊗ Δ[1]) :=
  let pMap : (join Δ[0] X) ⊗ Δ[1] ⟶ Δ[1] := fst (join Δ[0] X) Δ[1] ≫ (join.univ Δ[0] X).p
  join.homEquiv.symm
    { p := pMap
      left := stdSimplex.isTerminalObj₀.from _
      right :=
        lift
          (Subcomplex.lift ((joinFiber pMap 1).ι ≫ fst _ _) (by
            rintro ⟨m⟩ _ ⟨⟨z, hz⟩, rfl⟩
            induction m using SimplexCategory.rec with | _ d
            exact hz) ≫ (join.univ Δ[0] X).right)
          ((joinFiber pMap 1).ι ≫ snd _ _) }

private lemma ι₀_joinCylinderMap (X : SSet.{u}) :
    ι₀ ≫ joinCylinderMap X = join.map (𝟙 Δ[0]) ι₀ := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, joinCylinderMap, Equiv.apply_symm_apply,
    ← Category.id_comp (join.map _ _), join.homEquiv_comp_map, join.homEquiv_id]
  refine JoinData.ext (by simp [JoinData.precomp_p])
    (fun ⟨m⟩ _ _ _ ↦ by
      induction m using SimplexCategory.rec with | _ d
      exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    (fun ⟨m⟩ x hx hx' ↦ by
      induction m using SimplexCategory.rec with | _ d
      rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
      exact Prod.ext rfl rfl)

private lemma ι₁_joinCylinderMap (X : SSet.{u}) :
    ι₁ ≫ joinCylinderMap X = join.map (𝟙 Δ[0]) ι₁ := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, joinCylinderMap, Equiv.apply_symm_apply,
    ← Category.id_comp (join.map _ _), join.homEquiv_comp_map, join.homEquiv_id]
  refine JoinData.ext (by simp [JoinData.precomp_p])
    (fun ⟨m⟩ _ _ _ ↦ by
      induction m using SimplexCategory.rec with | _ d
      exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    (fun ⟨m⟩ x hx hx' ↦ by
      induction m using SimplexCategory.rec with | _ d
      rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
      exact Prod.ext rfl rfl)

private lemma inl_whiskerRight_joinCylinderMap (X : SSet.{u}) :
    (join.inl Δ[0] X ▷ Δ[1]) ≫ joinCylinderMap X =
      stdSimplex.isTerminalObj₀.from (Δ[0] ⊗ Δ[1]) ≫ join.inl Δ[0] (X ⊗ Δ[1]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp, joinCylinderMap, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ y hy _ ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const]
    dsimp only
    rw [join.univ_p, whiskerRight_fst_assoc, join.inl_π, comp_const]
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · induction m using SimplexCategory.rec with | _ d
    exfalso
    have hm := (mem_joinFiber_iff _ 1 y).1 hy 0
    rw [JoinData.precomp_p] at hm
    dsimp only at hm
    rw [join.univ_p, whiskerRight_fst_assoc, join.inl_π, comp_const] at hm
    have h0 : ((const (stdSimplex.const 1 0 (op ⦋0⦌)) :
        Δ[0] ⊗ Δ[1] ⟶ Δ[1]).app (op ⦋d⦌) y) 0 = 0 := rfl
    rw [h0] at hm
    exact absurd hm (by decide)

private lemma inr_whiskerRight_joinCylinderMap (X : SSet.{u}) :
    (join.inr Δ[0] X ▷ Δ[1]) ≫ joinCylinderMap X = join.inr Δ[0] (X ⊗ Δ[1]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, joinCylinderMap, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ y hy _ ↦ ?_) (fun ⟨m⟩ z hz _ ↦ ?_)
  · rw [JoinData.precomp_p]
    dsimp only
    rw [join.univ_p, whiskerRight_fst_assoc, join.inr_π, comp_const, join.homEquiv_p, join.inr_π]
  · induction m using SimplexCategory.rec with | _ d
    exfalso
    have hm := (mem_joinFiber_iff _ 0 y).1 hy 0
    rw [JoinData.precomp_p] at hm
    dsimp only at hm
    rw [join.univ_p, whiskerRight_fst_assoc, join.inr_π, comp_const] at hm
    have h1 : ((const (stdSimplex.const 1 1 (op ⦋0⦌)) :
        X ⊗ Δ[1] ⟶ Δ[1]).app (op ⦋d⦌) y) 0 = 1 := rfl
    rw [h1] at hm
    exact absurd hm (by decide)
  · induction m using SimplexCategory.rec with | _ d
    rw [JoinData.precomp_right_app, join.homEquiv_inr_right_app]
    have h_l : (join.univ Δ[0] X).right.app (op ⦋d⦌)
        ⟨(join.inr Δ[0] X).app (op ⦋d⦌) z.1, by
          rw [join.univ_p, mem_joinFiber_iff]
          intro j
          exact congrArg (fun f : X ⟶ Δ[1] ↦ f.app (op ⦋d⦌) z.1 j) (join.inr_π Δ[0] X)⟩ = z.1 :=
      join.univ_right_app_inr_app z.1 _
    exact Prod.ext h_l rfl

private lemma map_whiskerRight_joinCylinderMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    (join.map (𝟙 Δ[0]) f ▷ Δ[1]) ≫ joinCylinderMap Y =
      joinCylinderMap X ≫ join.map (𝟙 Δ[0]) (f ▷ Δ[1]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp_map, joinCylinderMap, joinCylinderMap,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ _ _ _ ↦ ?_) (fun ⟨m⟩ z hz hz' ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.postcomp_p]
    dsimp only
    rw [join.univ_p, join.univ_p, whiskerRight_fst_assoc, join.map_π]
  · induction m using SimplexCategory.rec with | _ d
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  · induction m using SimplexCategory.rec with | _ d
    rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    have hmap : (join.univ Δ[0] Y).precomp (join.map (𝟙 Δ[0]) f) =
        (join.univ Δ[0] X).postcomp (𝟙 Δ[0]) f := by
      rw [← join.homEquiv_apply]
      have h := join.homEquiv_comp_map (𝟙 (join Δ[0] X)) (𝟙 Δ[0]) f
      rw [Category.id_comp, join.homEquiv_id] at h
      exact h
    have hz1 : z.1 ∈ (joinFiber (join.univ Δ[0] X).p 1).obj (op ⦋d⦌) := by
      rw [JoinData.postcomp_p] at hz'
      exact hz'
    have hzm : (join.map (𝟙 Δ[0]) f).app (op ⦋d⦌) z.1 ∈
        (joinFiber (join.univ Δ[0] Y).p 1).obj (op ⦋d⦌) := by
      have := (mem_joinFiber_iff _ 1 z.1).1 hz1
      rw [join.univ_p, mem_joinFiber_iff]
      intro j
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, join.map_π,
        join.univ_p] using this j
    have hz_l : z.1 ∈ (joinFiber ((join.univ Δ[0] Y).precomp
        (join.map (𝟙 Δ[0]) f)).p 1).obj (op ⦋d⦌) := by
      rw [JoinData.precomp_p, join.univ_p, join.map_π]
      rwa [join.univ_p] at hz1
    have hz_r : z.1 ∈ (joinFiber ((join.univ Δ[0] X).postcomp (𝟙 Δ[0]) f).p 1).obj (op ⦋d⦌) := by
      rwa [JoinData.postcomp_p]
    have h_l : (join.univ Δ[0] Y).right.app (op ⦋d⦌)
        ⟨(join.map (𝟙 Δ[0]) f).app (op ⦋d⦌) z.1, hzm⟩ =
        f.app (op ⦋d⦌) ((join.univ Δ[0] X).right.app (op ⦋d⦌) ⟨z.1, hz1⟩) := by
      have hc := JoinData.congr_right_app hmap z.1 hz_l hz_r
      rw [JoinData.precomp_right_app, JoinData.postcomp_right_app] at hc
      exact hc
    exact Prod.ext h_l rfl

/-- Evaluating a morphism `f : Δ[a] ⟶ Δ[b]` at vertex `k` via precomposition with `const k`. -/
private lemma yonedaEquiv_const_comp {a b : ℕ} (f : (Δ[a] : SSet.{u}) ⟶ Δ[b]) (k : Fin (a + 1)) :
    yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ k) ≫ f) 0 =
      yonedaEquiv f k := by
  let φ : ⦋0⦌ ⟶ ⦋a⦌ := SimplexCategory.const ⦋0⦌ ⦋a⦌ k
  have h1 : yonedaEquiv (SSet.stdSimplex.map φ ≫ f) =
      f.app (op ⦋0⦌) (yonedaEquiv (SSet.stdSimplex.map φ : (Δ[0] : SSet.{u}) ⟶ Δ[a])) :=
    yonedaEquiv_comp _ f
  have h2 : yonedaEquiv (SSet.stdSimplex.map φ : (Δ[0] : SSet.{u}) ⟶ Δ[a]) =
      (Δ[a] : SSet.{u}).map φ.op (yonedaEquiv (𝟙 (Δ[a] : SSet.{u}))) := by
    refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl
  have h3 : f.app (op ⦋a⦌) (yonedaEquiv (𝟙 (Δ[a] : SSet.{u}))) = yonedaEquiv f := by
    rw [← yonedaEquiv_comp, Category.id_comp]
  have hnat := ConcreteCategory.congr_hom (f.naturality φ.op) (yonedaEquiv (𝟙 (Δ[a] : SSet.{u})))
  rw [h1, h2]
  change (f.app (op ⦋0⦌) ((Δ[a] : SSet.{u}).map φ.op (yonedaEquiv (𝟙 (Δ[a] : SSet.{u}))))) 0 = _
  rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply, h3]
  rfl

/-- The face `δ 0 : Δ[n] ⟶ Δ[n + 1]` corresponds under `Δ[0] ⋆ Δ[n] ≅ Δ[n + 1]` to `join.inr`. -/
private lemma δ_zero_comp_coneStdSimplexIso_inv (n : ℕ) :
    stdSimplex.δ (0 : Fin (n + 2)) ≫ (coneStdSimplexIso n).inv = join.inr Δ[0] Δ[n] := by
  rw [Iso.comp_inv_eq]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [yonedaEquiv_inr_coneStdSimplexIso_hom n j]
  rfl

/-- For `n = 0`, `δ 1 : Δ[0] ⟶ Δ[1]` corresponds under `Δ[0] ⋆ Δ[0] ≅ Δ[1]` to `join.inl`. -/
private lemma δ_one_comp_coneStdSimplexIso_zero_inv :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      (coneStdSimplexIso.{u} 0).inv = join.inl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j
  change (yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) 0 =
    (yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[0] ≫ (coneStdSimplexIso.{u} 0).hom)) 0
  rw [yonedaEquiv_inl_coneStdSimplexIso_hom 0]
  rfl

/-- For `n = m + 1`, `δ j.succ : Δ[m + 1] ⟶ Δ[m + 2]` corresponds under `coneStdSimplexIso` to
`join.map (𝟙 Δ[0]) (stdSimplex.δ j)`. -/
private lemma δ_succ_comp_coneStdSimplexIso_inv (m : ℕ) (j : Fin (m + 2)) :
    (stdSimplex.δ j.succ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 2]) ≫
      (coneStdSimplexIso.{u} (m + 1)).inv =
      (coneStdSimplexIso.{u} m).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ j) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  symm
  rw [← yonedaEquiv_const_comp]
  obtain rfl | ⟨k', rfl⟩ := k.eq_zero_or_eq_succ
  · have hk0 : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
        (coneStdSimplexIso.{u} m).inv = join.inl Δ[0] Δ[m] := by
      rw [Iso.comp_inv_eq]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun s ↦ ?_
      fin_cases s
      change (yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1])) 0 =
        (yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[m] ≫ (coneStdSimplexIso.{u} m).hom)) 0
      rw [yonedaEquiv_inl_coneStdSimplexIso_hom m]; rfl
    have heq : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
        (coneStdSimplexIso.{u} m).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫
        (coneStdSimplexIso.{u} (m + 1)).hom =
        join.inl Δ[0] Δ[m + 1] ≫ (coneStdSimplexIso.{u} (m + 1)).hom := by
      rw [← Category.assoc, hk0, join.inl_map_assoc, Category.id_comp]
    rw [heq, yonedaEquiv_inl_coneStdSimplexIso_hom (m + 1)]
    rfl
  · have hk : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k'.succ) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
        (coneStdSimplexIso.{u} m).inv =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k') ≫ join.inr Δ[0] Δ[m] := by
      rw [Iso.comp_inv_eq, Category.assoc]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun s ↦ ?_
      fin_cases s
      change (yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k'.succ) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1])) 0 =
        (yonedaEquiv ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k') :
          (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫
          join.inr Δ[0] Δ[m] ≫ (coneStdSimplexIso.{u} m).hom)) 0
      rw [yonedaEquiv_const_comp, yonedaEquiv_inr_coneStdSimplexIso_hom m k']
      rfl
    have hδ : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k') :
        (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ stdSimplex.δ j =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (j.succAbove k')) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun s ↦ ?_
      fin_cases s
      change (yonedaEquiv ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k') :
        (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ stdSimplex.δ j)) 0 = _
      rw [yonedaEquiv_const_comp]
      rfl
    have heq : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k'.succ) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
        (coneStdSimplexIso.{u} m).inv ≫ join.map (𝟙 Δ[0]) (stdSimplex.δ j) ≫
        (coneStdSimplexIso.{u} (m + 1)).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (j.succAbove k')) ≫
          join.inr Δ[0] Δ[m + 1] ≫ (coneStdSimplexIso.{u} (m + 1)).hom := by
      rw [← Category.assoc, hk, Category.assoc, join.inr_map_assoc, ← Category.assoc, hδ]
    rw [heq, yonedaEquiv_const_comp, yonedaEquiv_inr_coneStdSimplexIso_hom (m + 1)]
    change (j.succAbove k').succ = j.succ.succAbove k'.succ
    refine Fin.ext ?_
    dsimp [Fin.succAbove]
    split_ifs <;> simp_all
    omega

/-- Helper rewriting `const ⟨x₀, ...⟩ ≫ (Subcomplex.ofSimplex x₀).ι = const x₀`. -/
private lemma const_comp_ofSimplex_ι {X Y : SSet.{u}} (x₀ : X _⦋0⦌) :
    (const ⟨x₀, Subcomplex.mem_ofSimplex_obj x₀⟩ : Y ⟶ Subcomplex.ofSimplex x₀) ≫
      (Subcomplex.ofSimplex x₀).ι = const x₀ := by
  ext ⟨n⟩ y; rfl

/-- The simplicial loop space `Ω(K, x₀) := {x₀} ×_K K_{x₀/}`. -/
private noncomputable abbrev loopSpace (K : SSet.{u}) (x₀ : K _⦋0⦌) : SSet.{u} :=
  pullback (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀ : Δ[0] ⟶ K))

/-- The canonical basepoint of `loopSpace K x₀`, corresponding to the degenerate edge at `x₀`. -/
private noncomputable def loopBase (K : SSet.{u}) (x₀ : K _⦋0⦌) : (loopSpace K x₀) _⦋0⦌ :=
  (coslice.pullbackConstObj₀Equiv x₀ x₀).symm (Edge.id x₀)

private lemma pullbackConstHomEquiv_const_loopBase (K : SSet.{u}) (x₀ : K _⦋0⦌) :
    (coslice.pullbackConstHomEquiv x₀ x₀ (const (loopBase K x₀) : Δ[0] ⟶ loopSpace K x₀)).1 =
      const x₀ := by
  rw [loopBase, coslice.pullbackConstHomEquiv_const_pullbackConstObj₀Equiv_symm]
  rw [← cancel_epi (join.stdSimplexIso 0 0).inv, comp_const]
  apply yonedaEquiv.injective
  have h := join.coneEdgeEquiv_apply_edge x₀ x₀ ((join.coneEdgeEquiv x₀ x₀).symm (Edge.id x₀))
  rw [Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  rw [Edge.id_edge]
  have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext j; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map φ.op x₀) hσ

/-- Map pointed `n`-simplices of `loopSpace K x₀` to pointed `(n + 1)`-simplices of `K`. -/
private noncomputable def loopToPtSimplex {K : SSet.{u}} {x₀ : K _⦋0⦌} {n : ℕ}
    (p : (loopSpace K x₀).PtSimplex n (loopBase K x₀)) : K.PtSimplex (n + 1) x₀ where
  map := (coneStdSimplexIso n).inv ≫ (coslice.pullbackConstHomEquiv x₀ x₀ p.map).1
  comm := by
    rw [const_comp_ofSimplex_ι]
    refine boundary.hom_ext fun k ↦ ?_
    rw [boundary.ι_ι_assoc, comp_const]
    obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ
    · rw [reassoc_of% (δ_zero_comp_coneStdSimplexIso_inv n),
        (coslice.pullbackConstHomEquiv x₀ x₀ p.map).2.2]
    · obtain _ | m := n
      · have hj : j = 0 := Fin.eq_zero j
        subst hj
        have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
        rw [h1, reassoc_of% δ_one_comp_coneStdSimplexIso_zero_inv,
          (coslice.pullbackConstHomEquiv x₀ x₀ p.map).2.1]
      · rw [reassoc_of% (δ_succ_comp_coneStdSimplexIso_inv m j),
          ← coslice.pullbackConstHomEquiv_comp_coe, ← boundary.ι_ι j, Category.assoc, p.comm,
          const_comp_ofSimplex_ι, comp_const]
        have hfac : (const (loopBase K x₀) : Δ[m] ⟶ loopSpace K x₀) =
            stdSimplex.isTerminalObj₀.from Δ[m] ≫ const (loopBase K x₀) := (comp_const _ _).symm
        rw [hfac, coslice.pullbackConstHomEquiv_comp_coe, pullbackConstHomEquiv_const_loopBase,
          comp_const, comp_const]

private lemma loopToPtSimplex_surjective {K : SSet.{u}} {x₀ : K _⦋0⦌} {n : ℕ} :
    Function.Surjective (loopToPtSimplex (K := K) (x₀ := x₀) (n := n)) := by
  intro q
  let τ : join Δ[0] Δ[n] ⟶ K := (coneStdSimplexIso n).hom ≫ q.map
  have hτ_inl : join.inl Δ[0] Δ[n] ≫ τ = const x₀ := by
    have hfac : join.inl Δ[0] Δ[n] ≫ (coneStdSimplexIso n).hom =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫
          stdSimplex.δ (Fin.last (n + 1)) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun s ↦ ?_
      fin_cases s
      change (yonedaEquiv (join.inl (Δ[0] : SSet.{u}) Δ[n] ≫ (coneStdSimplexIso n).hom)) 0 =
        (yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫
          (stdSimplex.δ (Fin.last (n + 1)) : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]))) 0
      rw [yonedaEquiv_inl_coneStdSimplexIso_hom n, yonedaEquiv_const_comp]
      rfl
    dsimp [τ]
    rw [← Category.assoc, hfac, Category.assoc, ← boundary.ι_ι (Fin.last (n + 1)), Category.assoc,
      q.comm, const_comp_ofSimplex_ι, comp_const, comp_const]
  have hτ_inr : join.inr Δ[0] Δ[n] ≫ τ = const x₀ := by
    have hfac : join.inr Δ[0] Δ[n] ≫ (coneStdSimplexIso n).hom = stdSimplex.δ 0 :=
      ((Iso.comp_inv_eq _).1 (δ_zero_comp_coneStdSimplexIso_inv n)).symm
    dsimp [τ]
    rw [← Category.assoc, hfac, ← boundary.ι_ι 0, Category.assoc, q.comm,
      const_comp_ofSimplex_ι, comp_const]
  let f : Δ[n] ⟶ loopSpace K x₀ := (coslice.pullbackConstHomEquiv x₀ x₀).symm ⟨τ, hτ_inl, hτ_inr⟩
  have hf_comm : ∂Δ[n].ι ≫ f =
      (const ⟨loopBase K x₀, Subcomplex.mem_ofSimplex_obj _⟩ :
        (∂Δ[n] : SSet.{u}) ⟶ Subcomplex.ofSimplex (loopBase K x₀)) ≫
        (Subcomplex.ofSimplex (loopBase K x₀)).ι := by
    rw [const_comp_ofSimplex_ι]
    obtain _ | m := n
    · exact boundary.hom_ext₀
    · refine boundary.hom_ext fun j ↦ ?_
      rw [boundary.ι_ι_assoc, comp_const]
      apply (coslice.pullbackConstHomEquiv x₀ x₀).injective
      apply Subtype.ext
      rw [coslice.pullbackConstHomEquiv_comp_coe, Equiv.apply_symm_apply]
      have hconst : (const (loopBase K x₀) : Δ[m] ⟶ loopSpace K x₀) =
          stdSimplex.isTerminalObj₀.from Δ[m] ≫ const (loopBase K x₀) := (comp_const _ _).symm
      rw [hconst, coslice.pullbackConstHomEquiv_comp_coe, pullbackConstHomEquiv_const_loopBase,
        comp_const]
      dsimp [τ]
      rw [← cancel_epi (coneStdSimplexIso m).inv, comp_const, ← Category.assoc,
        ← δ_succ_comp_coneStdSimplexIso_inv m j, Category.assoc, Iso.inv_hom_id_assoc,
        ← boundary.ι_ι j.succ, Category.assoc, q.comm, const_comp_ofSimplex_ι, comp_const]
  refine ⟨⟨f, hf_comm⟩, ?_⟩
  ext1
  change (coneStdSimplexIso n).inv ≫ (coslice.pullbackConstHomEquiv x₀ x₀ f).1 = q.map
  rw [Equiv.apply_symm_apply]
  dsimp [τ]
  rw [Iso.inv_hom_id_assoc]

private noncomputable def loopToPtSimplex_homotopy {K : SSet.{u}} {x₀ : K _⦋0⦌} {n : ℕ}
    {p q : (loopSpace K x₀).PtSimplex n (loopBase K x₀)} (H : p.Homotopy q) :
    (loopToPtSimplex p).Homotopy (loopToPtSimplex q) where
  h := ((coneStdSimplexIso n).inv ▷ Δ[1]) ≫ joinCylinderMap Δ[n] ≫
      (coslice.pullbackConstHomEquiv x₀ x₀ H.h).1
  h₀ := by
    rw [ι₀_comp_assoc, reassoc_of% (ι₀_joinCylinderMap Δ[n]),
      ← coslice.pullbackConstHomEquiv_comp_coe, H.h₀]
    rfl
  h₁ := by
    rw [ι₁_comp_assoc, reassoc_of% (ι₁_joinCylinderMap Δ[n]),
      ← coslice.pullbackConstHomEquiv_comp_coe, H.h₁]
    rfl
  rel := by
    rw [const_comp_ofSimplex_ι, comp_const]
    ext ⟨d⟩ ⟨⟨x, hx⟩, t⟩
    induction d using SimplexCategory.rec with | _ d
    rw [mem_boundary_iff_notMem_range] at hx
    obtain ⟨k, hk⟩ := hx
    have hfac : ∃ y : Δ[n] _⦋d⦌, (stdSimplex.δ k).app (op ⦋d⦌) y = x := by
      have hx' : x ∈ (Subcomplex.range (stdSimplex.δ k)).obj (op ⦋d⦌) := by
        rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
        intro j
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro hj
        exact hk ⟨j, hj⟩
      exact hx'
    obtain ⟨y, rfl⟩ := hfac
    have hface : (stdSimplex.δ k ▷ Δ[1]) ≫ ((coneStdSimplexIso n).inv ▷ Δ[1]) ≫
        joinCylinderMap Δ[n] ≫ (coslice.pullbackConstHomEquiv x₀ x₀ H.h).1 = const x₀ := by
      rw [← comp_whiskerRight_assoc]
      obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ
      · rw [δ_zero_comp_coneStdSimplexIso_inv n,
          reassoc_of% (inr_whiskerRight_joinCylinderMap Δ[n]),
          (coslice.pullbackConstHomEquiv x₀ x₀ H.h).2.2]
      · obtain _ | m := n
        · have hj : j = 0 := Fin.eq_zero j
          subst hj
          have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
          rw [h1, δ_one_comp_coneStdSimplexIso_zero_inv,
            reassoc_of% (inl_whiskerRight_joinCylinderMap Δ[0]),
            (coslice.pullbackConstHomEquiv x₀ x₀ H.h).2.1, comp_const]
        · rw [δ_succ_comp_coneStdSimplexIso_inv m j, comp_whiskerRight_assoc,
            reassoc_of% (map_whiskerRight_joinCylinderMap (stdSimplex.δ j)),
            ← coslice.pullbackConstHomEquiv_comp_coe, ← boundary.ι_ι j, comp_whiskerRight_assoc,
            H.rel, const_comp_ofSimplex_ι, comp_const, comp_const]
          have hconst : (const (loopBase K x₀) : Δ[m] ⊗ Δ[1] ⟶ loopSpace K x₀) =
              stdSimplex.isTerminalObj₀.from _ ≫ const (loopBase K x₀) := (comp_const _ _).symm
          rw [hconst, coslice.pullbackConstHomEquiv_comp_coe, pullbackConstHomEquiv_const_loopBase,
            comp_const, comp_const, comp_const]
    exact congrArg (fun f : Δ[n] ⊗ Δ[1] ⟶ K ↦ f.app (op ⦋d⦌) (y, t)) hface

/-- If `π_n(Ω(K, x₀))` is a subsingleton, then `π_{n + 1}(K, x₀)` is a subsingleton. -/
private lemma subsingleton_π_succ_of_subsingleton_loop {K : SSet.{u}} (x₀ : K _⦋0⦌) (n : ℕ)
    [Subsingleton (KanComplex.π n (loopSpace K x₀) (loopBase K x₀))] :
    Subsingleton (KanComplex.π (n + 1) K x₀) := by
  let φ : KanComplex.π n (loopSpace K x₀) (loopBase K x₀) → KanComplex.π (n + 1) K x₀ :=
    KanComplex.π.lift (fun p ↦ KanComplex.π.mk (loopToPtSimplex p))
      (fun _ _ h ↦ KanComplex.π.mk_eq_mk_of_homotopy (loopToPtSimplex_homotopy h))
  have hφ_surj : Function.Surjective φ := by
    intro a
    induction a with
    | mk q =>
      obtain ⟨p, rfl⟩ := loopToPtSimplex_surjective q
      exact ⟨KanComplex.π.mk p, KanComplex.π.lift_mk _ _ p⟩
  exact hφ_surj.subsingleton

end LoopSpaceShift

/-! ### 3. Realization-Contractible Kan Complexes Are Weakly Contractible -/

section ContractibleKan

private lemma subsingleton_π₀_stdSimplex_zero : Subsingleton (π₀ (Δ[0] : SSet.{u})) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using π₀.rec with | mk x =>
  induction b using π₀.rec with | mk y =>
  congr 1
  exact stdSimplex.ext _ _ fun i ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma subsingleton_π_zero_of_subsingleton_π₀ {K : SSet.{u}} [KanComplex K]
    (hπ₀ : Subsingleton (π₀ K)) (x₀ : K _⦋0⦌) :
    Subsingleton (KanComplex.π 0 K x₀) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a with | mk p =>
  induction b with | mk q =>
  let u : K _⦋0⦌ := yonedaEquiv p.map
  let v : K _⦋0⦌ := yonedaEquiv q.map
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge u v).1 (hπ₀.elim (π₀.mk u) (π₀.mk v))
  have hp : p.map = yonedaEquiv.symm u := (yonedaEquiv.symm_apply_apply p.map).symm
  have hq : q.map = yonedaEquiv.symm v := (yonedaEquiv.symm_apply_apply q.map).symm
  let H : p.Homotopy q :=
    { h := snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e.edge
      h₀ := by
        rw [hp]
        apply yonedaEquiv.injective
        have hd1 : ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = stdSimplex.δ 1 := by
          apply yonedaEquiv.injective; ext k; fin_cases k; rfl
        rw [← Category.assoc, hd1, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      h₁ := by
        rw [hq]
        apply yonedaEquiv.injective
        have hd0 : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = stdSimplex.δ 0 := by
          apply yonedaEquiv.injective; ext k; fin_cases k; rfl
        rw [← Category.assoc, hd0, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        have : _ ∈ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj _ := boundary_zero ▸ hx
        exact this.elim }
  exact KanComplex.π.mk_eq_mk_of_homotopy H

private lemma fibration_pullback_fst_const_coslice {X : SSet.{u}} [KanComplex X] (x₀ : X _⦋0⦌) :
    Fibration (pullback.fst (const x₀ : Δ[0] ⟶ X) (coslice.π (const x₀ : Δ[0] ⟶ X))) := by
  have : Fibration (coslice.π (const x₀ : Δ[0] ⟶ X)) := fibration_coslice_π_const x₀
  have hpb := (IsPullback.of_hasPullback (const x₀ : Δ[0] ⟶ X)
    (coslice.π (const x₀ : Δ[0] ⟶ X))).flip
  rw [HomotopicalAlgebra.fibration_iff]
  have : (fibrations SSet.{u}).IsStableUnderBaseChange := by
    rw [modelCategoryQuillen.fibrations_eq]; infer_instance
  exact (fibrations SSet.{u}).of_isPullback hpb (mem_fibrations _)

private lemma subsingleton_π_of_weakEquivalence_terminal (n : ℕ) :
    ∀ {K : SSet.{u}} [KanComplex K],
      WeakEquivalence (stdSimplex.isTerminalObj₀.from K) →
      ∀ (x₀ : K _⦋0⦌), Subsingleton (KanComplex.π n K x₀) := by
  induction n with
  | zero =>
    intro K _ hwe x₀
    have hbij := bijective_mapπ₀_of_weakEquivalence (stdSimplex.isTerminalObj₀.from K)
    have hπ₀ : Subsingleton (π₀ K) :=
      let _ := subsingleton_π₀_stdSimplex_zero.{u}
      hbij.1.subsingleton
    exact subsingleton_π_zero_of_subsingleton_π₀ hπ₀ x₀
  | succ n ih =>
    intro K _ hwe x₀
    let Ω := loopSpace K x₀
    have hfib_π : Fibration (coslice.π (const x₀ : Δ[0] ⟶ K)) :=
      fibration_coslice_π_const x₀
    have hpb : IsPullback (pullback.snd (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀)))
        (pullback.fst (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀)))
        (coslice.π (const x₀ : Δ[0] ⟶ K)) (const x₀ : Δ[0] ⟶ K) :=
      (IsPullback.of_hasPullback (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀))).flip
    have hfib_Ω : Fibration (stdSimplex.isTerminalObj₀.from Ω) :=
      (stdSimplex.isTerminalObj₀.hom_ext
        (pullback.fst (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀)))
        (stdSimplex.isTerminalObj₀.from Ω)) ▸ fibration_pullback_fst_const_coslice x₀
    have hKan_Ω : KanComplex Ω :=
      (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from Ω)
        stdSimplex.isTerminalObj₀).2 hfib_Ω
    have hwe_const : WeakEquivalence (const x₀ : Δ[0] ⟶ K) := by
      have hcomp : (const x₀ : Δ[0] ⟶ K) ≫ stdSimplex.isTerminalObj₀.from K = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact weakEquivalence_of_postcomp_of_fac hcomp
    have hwe_snd : WeakEquivalence (pullback.snd (const x₀ : Δ[0] ⟶ K)
        (coslice.π (const x₀))) :=
      weakEquivalence_of_isPullback_of_fibration hpb
    have hwe_cosl : WeakEquivalence (stdSimplex.isTerminalObj₀.from
        (coslice (const x₀ : Δ[0] ⟶ K))) :=
      weakEquivalence_coslice_const_terminal K x₀
    have hwe_Ω : WeakEquivalence (stdSimplex.isTerminalObj₀.from Ω) := by
      have hfac : pullback.snd (const x₀ : Δ[0] ⟶ K) (coslice.π (const x₀)) ≫
          stdSimplex.isTerminalObj₀.from (coslice (const x₀ : Δ[0] ⟶ K)) =
          stdSimplex.isTerminalObj₀.from Ω :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hfac]
      exact ⟨(weakEquivalences SSet.{u}).comp_mem _ _ (mem_weakEquivalences _)
        (mem_weakEquivalences _)⟩
    have hsub_n : Subsingleton (KanComplex.π n Ω (loopBase K x₀)) :=
      ih hwe_Ω (loopBase K x₀)
    exact subsingleton_π_succ_of_subsingleton_loop x₀ n

/-- A minimal Kan complex with trivial `π₀` and trivial `π_{n + 1}` for all `n` is isomorphic to
`Δ[0]`. -/
private lemma isIso_terminal_of_isMinimalKanComplex {M : SSet.{u}} [IsMinimalKanComplex M]
    (m₀ : M _⦋0⦌) (hπ₀ : Subsingleton (π₀ M))
    (hπ : ∀ n : ℕ, Subsingleton (KanComplex.π (n + 1) M m₀)) :
    IsIso (stdSimplex.isTerminalObj₀.from M) := by
  have hall : ∀ (m : ℕ) (x : M _⦋m⦌),
      x = M.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op m₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x
      obtain _ | n := m
      · have h0 : M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op m₀ = m₀ := by
          rw [SimplexCategory.const_eq_id, op_id, M.map_id]; rfl
        rw [h0]
        exact SSet.bijective_π₀_mk.1 (hπ₀.elim (π₀.mk x) (π₀.mk m₀))
      · let σ : Δ[n + 1] ⟶ M := yonedaEquiv.symm x
        have hbd : ∂Δ[n + 1].ι ≫ σ =
            (const ⟨m₀, Subcomplex.mem_ofSimplex_obj m₀⟩ :
              (∂Δ[n + 1] : SSet.{u}) ⟶ Subcomplex.ofSimplex m₀) ≫
              (Subcomplex.ofSimplex m₀).ι := by
          rw [const_comp_ofSimplex_ι]
          refine boundary.hom_ext fun j ↦ ?_
          rw [boundary.ι_ι_assoc, comp_const]
          apply yonedaEquiv.injective
          have hface := ih n (Nat.lt_succ_self n) (yonedaEquiv (stdSimplex.δ j ≫ σ))
          exact hface
        let p : M.PtSimplex (n + 1) m₀ := ⟨σ, hbd⟩
        have hpeq : p = .const :=
          (SSet.KanComplex.bijective_π_mk (n := n + 1) (X := M) (x := m₀)).1
            ((hπ n).elim (KanComplex.π.mk p) (KanComplex.π.mk .const))
        have hσ : σ = const m₀ := congrArg RelativeMorphism.map hpeq
        have hx : x = yonedaEquiv (const m₀ : Δ[n + 1] ⟶ M) := by
          rw [← hσ, Equiv.apply_symm_apply]
        exact hx
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  induction d using Opposite.rec with | op d
  induction d using SimplexCategory.rec with | _ m
  rw [isIso_iff_bijective]
  refine ⟨fun x y _ ↦ (hall m x).trans (hall m y).symm, fun z ↦ ?_⟩
  refine ⟨M.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op m₀, ?_⟩
  exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-- **Milnor–Kan Contractibility**: a Kan complex `K` whose geometric realization is weakly
contractible (i.e. `K ⟶ Δ[0]` is a Kan–Quillen `WeakEquivalence`) is Kerodon weakly contractible
(`IsWeaklyContractible K`). -/
theorem isWeaklyContractible_of_weakEquivalence_terminal {K : SSet.{u}} [KanComplex K]
    (hwe : WeakEquivalence (stdSimplex.isTerminalObj₀.from K)) :
    IsWeaklyContractible K := by
  have hfib_K : Fibration (stdSimplex.isTerminalObj₀.from K) :=
    (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from K)
      stdSimplex.isTerminalObj₀).1 ‹KanComplex K›
  obtain ⟨M, r, H, hmin, hMr, hH₀, hH₁, _, _⟩ :=
    sf_ex_minimalSubfib (stdSimplex.isTerminalObj₀.from K)
  have hminM : IsMinimalKanComplex (M : SSet.{u}) :=
    (isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero
      (M.ι ≫ stdSimplex.isTerminalObj₀.from K)).2 hmin
  have hwe_ι : WeakEquivalence M.ι :=
    weakEquivalence_of_deformRetract M.ι r hMr (Homotopy.mk' H hH₀ hH₁)
  have hwhe_ι : IsWeakHomotopyEquivalence M.ι :=
    isWeakHomotopyEquivalence_of_deformRetract M.ι r hMr (Homotopy.mk' H hH₀ hH₁)
  have hwe_M : WeakEquivalence (stdSimplex.isTerminalObj₀.from (M : SSet.{u})) := by
    have hfac : M.ι ≫ stdSimplex.isTerminalObj₀.from K =
        stdSimplex.isTerminalObj₀.from (M : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hfac]
    exact ⟨(weakEquivalences SSet.{u}).comp_mem _ _ (mem_weakEquivalences _)
      (mem_weakEquivalences _)⟩
  have hbij_M := bijective_mapπ₀_of_weakEquivalence (stdSimplex.isTerminalObj₀.from (M : SSet.{u}))
  obtain ⟨c₀, _⟩ := hbij_M.2 (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨m₀, rfl⟩ := π₀.mk_surjective c₀
  have hπ₀_M : Subsingleton (π₀ (M : SSet.{u})) :=
    let _ := subsingleton_π₀_stdSimplex_zero.{u}
    hbij_M.1.subsingleton
  have hπ_M : ∀ n : ℕ, Subsingleton (KanComplex.π (n + 1) (M : SSet.{u}) m₀) :=
    fun n ↦ subsingleton_π_of_weakEquivalence_terminal (n + 1) hwe_M m₀
  have hiso_M : IsIso (stdSimplex.isTerminalObj₀.from (M : SSet.{u})) :=
    isIso_terminal_of_isMinimalKanComplex m₀ hπ₀_M hπ_M
  have hwc_M : IsWeaklyContractible (M : SSet.{u}) :=
    (isWeaklyContractible_iff_isIso_to_stdSimplex_zero
      (stdSimplex.isTerminalObj₀.from (M : SSet.{u}))).2 hiso_M
  have hwhe_M : IsWeakHomotopyEquivalence (stdSimplex.isTerminalObj₀.from (M : SSet.{u})) :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).1 hwc_M
  have hfac : M.ι ≫ stdSimplex.isTerminalObj₀.from K =
      stdSimplex.isTerminalObj₀.from (M : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hwhe_comp : IsWeakHomotopyEquivalence (M.ι ≫ stdSimplex.isTerminalObj₀.from K) :=
    hfac.symm ▸ hwhe_M
  have hwhe_K : IsWeakHomotopyEquivalence (stdSimplex.isTerminalObj₀.from K) :=
    IsWeakHomotopyEquivalence.of_precomp M.ι (stdSimplex.isTerminalObj₀.from K)
  exact (isWeaklyContractible_iff_isWeakHomotopyEquivalence
    (stdSimplex.isTerminalObj₀.from K)).2 hwhe_K

end ContractibleKan

end SSet
