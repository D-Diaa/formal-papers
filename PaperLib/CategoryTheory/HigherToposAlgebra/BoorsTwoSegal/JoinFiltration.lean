module

public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Coslice
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom

import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Join-Product Filtration on `(K ⋆ Δ[0]) ⊗ Δ[n + 1]`

This module builds the descending filtration on `(K ⋆ Δ[0]) ⊗ Δ[n + 1]` by the subcomplexes
`joinProdPiece K n p` (`p : ℕ`, `p ≤ n + 1`) whose left fiber lies over `{0, ..., p}` and whose
right fiber lies over `{p, ..., n + 1}`:

1. Each piece `joinProdPiece K n p` is isomorphic to `(K ⊗ Δ[p]) ⋆ Δ[n + 1 - p]`.
2. For `0 < p ≤ n + 1`, the attachment boundary in `joinProdStep K n (p + 1)` is the pushout-join
   `((⊥ ∪Prod Λ[p, p]) ∪Join ∂Δ[n + 1 - p])`, so maps into a quasicategory `C` extend
   automatically from `joinProdBase K n` to `joinProdStep K n 1`
   (`exists_extend_to_joinProdStepOne`).
3. For `p = 0`, the piece `joinProdPiece K n 0` is isomorphic to `K ⋆ Δ[n + 1]` along
   `joinPieceZeroIso K n`, with attachment boundary `K ⋆ ∂Δ[n + 1]`
   (`exists_extend_of_extend_join`).
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty

universe u

namespace SSet

/-- Functoriality of `SSet.join` on isomorphisms. -/
noncomputable def joinMapIso {K K' L L' : SSet.{u}} (e₁ : K ≅ K') (e₂ : L ≅ L') :
    join K L ≅ join K' L' where
  hom := join.map e₁.hom e₂.hom
  inv := join.map e₁.inv e₂.inv
  hom_inv_id := by rw [← join.map_comp, e₁.hom_inv_id, e₂.hom_inv_id, join.map_id]
  inv_hom_id := by rw [← join.map_comp, e₁.inv_hom_id, e₂.inv_hom_id, join.map_id]

@[simp]
lemma joinMapIso_hom {K K' L L' : SSet.{u}} (e₁ : K ≅ K') (e₂ : L ≅ L') :
    (joinMapIso e₁ e₂).hom = join.map e₁.hom e₂.hom := by rfl

@[simp]
lemma joinMapIso_inv {K K' L L' : SSet.{u}} (e₁ : K ≅ K') (e₂ : L ≅ L') :
    (joinMapIso e₁ e₂).inv = join.map e₁.inv e₂.inv := by rfl

section JoinProdFiltration

private def evalSimplex {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) (i : Fin (d.unop.len + 1)) : Fin (n + 1) :=
  (stdSimplex.objEquiv x).toOrderHom i

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin_two_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 :=
  (fin_two_eq_zero_or_one a).resolve_left h

private lemma yonedaEquiv_comp_stdSimplex_map_apply {d m k : ℕ} (g : Δ[d] ⟶ Δ[m])
    (f : ⦋m⦌ ⟶ ⦋k⦌) (t : Fin (d + 1)) :
    yonedaEquiv (g ≫ stdSimplex.map f) t = f.toOrderHom (yonedaEquiv g t) := by
  rw [yonedaEquiv_comp]
  rfl

private lemma obj₀Equiv_symm_mem_joinFiber_of_π {K L : SSet.{u}} {d : ℕ}
    {s : (join K L) _⦋d⦌} {e : Fin 2} {i : Fin (d + 1)}
    (h : ((join.π K L).app (op ⦋d⦌) s) i = e) :
    stdSimplex.obj₀Equiv.symm i ∈ (joinFiber (join.objEquiv s).p e).obj (op ⦋0⦌) :=
  (obj₀Equiv_symm_mem_joinFiber_iff _ e i).2 (by rwa [← join.π_app])

/-- The `p`-th piece of the join-product filtration on `(K ⋆ Δ[0]) ⊗ Δ[n + 1]`. -/
def joinProdPiece (K : SSet.{u}) (n p : ℕ) :
    ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex where
  obj d := { x | ∀ i : Fin (d.unop.len + 1),
    (evalSimplex ((join.π K Δ[0]).app d x.1) i = 0 → (evalSimplex x.2 i : ℕ) ≤ p) ∧
    (evalSimplex ((join.π K Δ[0]).app d x.1) i = 1 → p ≤ (evalSimplex x.2 i : ℕ)) }
  map {d₁ d₂} f x hx i := by
    have hnat : evalSimplex ((join.π K Δ[0]).app d₂ ((join K Δ[0]).map f x.1)) i =
        evalSimplex ((join.π K Δ[0]).app d₁ x.1) (f.unop.toOrderHom i) :=
      congrArg (fun u : Δ[1].obj d₂ ↦ evalSimplex u i)
        (NatTrans.naturality_apply (join.π K Δ[0]) f x.1)
    have ht : evalSimplex ((Δ[n + 1] : SSet.{u}).map f x.2) i =
        evalSimplex x.2 (f.unop.toOrderHom i) := rfl
    change (evalSimplex ((join.π K Δ[0]).app d₂ ((join K Δ[0]).map f x.1)) i = 0 →
      (evalSimplex ((Δ[n + 1] : SSet.{u}).map f x.2) i : ℕ) ≤ p) ∧
      (evalSimplex ((join.π K Δ[0]).app d₂ ((join K Δ[0]).map f x.1)) i = 1 →
      p ≤ (evalSimplex ((Δ[n + 1] : SSet.{u}).map f x.2) i : ℕ))
    rw [hnat, ht]
    exact hx (f.unop.toOrderHom i)

private lemma mem_joinProdPiece_iff {K : SSet.{u}} {n p d : ℕ}
    (x : ((join K Δ[0]) ⊗ Δ[n + 1]) _⦋d⦌) :
    x ∈ (joinProdPiece K n p).obj (op ⦋d⦌) ↔
      ∀ i : Fin (d + 1),
        (((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0 → (x.2 i : ℕ) ≤ p) ∧
        (((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 1 → p ≤ (x.2 i : ℕ)) :=
  Iff.rfl

private def glueHom (n p : ℕ) (hp : p ≤ n + 1) : ⦋p + (n + 1 - p) + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ if hi : i.1 ≤ p then ⟨i.1, by omega⟩
      else ⟨i.1 - 1, by
        have hlt : i.1 < p + (n + 1 - p) + 1 + 1 := i.isLt
        omega⟩,
     fun a b hab ↦ by
       simp only [Fin.le_def] at hab ⊢
       split_ifs <;> simp only <;> omega⟩

private lemma glueHom_apply (n p : ℕ) (hp : p ≤ n + 1) (j : Fin (p + (n + 1 - p) + 1 + 1)) :
    ((glueHom n p hp).toOrderHom j : ℕ) = if j.1 ≤ p then j.1 else j.1 - 1 := by
  change ((if hi : j.1 ≤ p then ⟨j.1, by omega⟩
    else ⟨j.1 - 1, by have hlt := j.isLt; omega⟩ : Fin (n + 2)) : ℕ) = _
  split_ifs <;> rfl

private noncomputable def joinProdPieceToProd (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    join (K ⊗ Δ[p]) Δ[n + 1 - p] ⟶ (join K Δ[0]) ⊗ Δ[n + 1] :=
  lift
    (join.map (fst K Δ[p]) (stdSimplex.isTerminalObj₀.from _))
    (join.map (snd K Δ[p]) (𝟙 Δ[n + 1 - p]) ≫
      (join.stdSimplexIso p (n + 1 - p)).hom ≫ stdSimplex.map (glueHom n p hp))

private lemma join_homEquiv_yonedaEquiv_symm {K L : SSet.{u}} {d : ℕ} (s : (join K L) _⦋d⦌) :
    join.homEquiv (yonedaEquiv.symm s) = join.objEquiv s :=
  (join.homEquiv_apply _).trans (join.univ_precomp_yonedaEquiv_symm s)

private lemma joinProdPieceToProd_snd_apply (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1)
    {d : ℕ} (s : (join (K ⊗ Δ[p]) Δ[n + 1 - p]) _⦋d⦌) (i : Fin (d + 1)) :
    (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
        ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) =
      if h : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0 then
        ((snd K Δ[p]).app (op ⦋0⦌)
          ((join.objEquiv s).left.app (op ⦋0⦌)
            ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π h⟩) 0 : ℕ)
      else
        p + ((join.objEquiv s).right.app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm i,
            obj₀Equiv_symm_mem_joinFiber_of_π (fin_two_eq_one_of_ne_zero h)⟩ 0 : ℕ) := by
  let vi : Δ[0] ⟶ Δ[d] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i)
  let u : Δ[d] ⟶ join (K ⊗ Δ[p]) Δ[n + 1 - p] := yonedaEquiv.symm s
  have hval : (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
        ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) =
      (yonedaEquiv (vi ≫ u ≫ joinProdPieceToProd K n p hp ≫
        snd (join K Δ[0]) Δ[n + 1]) 0 : ℕ) := by
    have h1 : yonedaEquiv (u ≫ joinProdPieceToProd K n p hp ≫ snd (join K Δ[0]) Δ[n + 1]) =
        (snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
          ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s) := by
      rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]
    have h0 :
        yonedaEquiv (vi ≫ u ≫ joinProdPieceToProd K n p hp ≫ snd (join K Δ[0]) Δ[n + 1]) =
        (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
          ((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
            ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) := by
      rw [← h1, ← yonedaEquiv_naturality]
    rw [h0]; rfl
  rw [hval]
  have hcomp : vi ≫ u ≫ joinProdPieceToProd K n p hp ≫ snd (join K Δ[0]) Δ[n + 1] =
      (vi ≫ u) ≫ join.map (snd K Δ[p]) (𝟙 Δ[n + 1 - p]) ≫
        (join.stdSimplexIso p (n + 1 - p)).hom ≫ stdSimplex.map (glueHom n p hp) := by
    simp [joinProdPieceToProd]
  rw [hcomp]
  have hπ0 : yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 =
      ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i := by
    rw [join.homEquiv_p, Category.assoc]
    have h1 : yonedaEquiv (u ≫ join.π _ _) =
        (join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s := by
      rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]
    rw [← yonedaEquiv_naturality, h1]; rfl
  have hpre : join.homEquiv (vi ≫ u) = (join.objEquiv s).precomp vi := by
    rw [join.homEquiv_comp, join_homEquiv_yonedaEquiv_symm]
  have hconst0 : ∀ (k : ℕ) (x : Δ[0] _⦋k⦌),
      x = (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
        (yonedaEquiv (𝟙 Δ[0])) :=
    fun _ _ ↦ stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  by_cases h0 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0
  · rw [dite_eq_left h0]
    have hmem : stdSimplex.obj₀Equiv.symm i ∈
        (joinFiber (join.objEquiv s).p 0).obj (op ⦋0⦌) :=
      obj₀Equiv_symm_mem_joinFiber_of_π h0
    let wL := (join.objEquiv s).left.app (op ⦋0⦌) ⟨_, hmem⟩
    have hleft : vi ≫ u = yonedaEquiv.symm wL ≫ join.inl _ _ := by
      apply join.homEquiv.injective
      have h0' : yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 = 0 := hπ0.trans h0
      rw [hpre, join.homEquiv_comp]
      refine JoinData.ext ?_ (fun ⟨m⟩ x hx hx' ↦ ?_) (fun ⟨m⟩ x hx _ ↦ ?_)
      · conv_rhs => rw [JoinData.precomp_p, join.homEquiv_p, join.inl_π, comp_const]
        ext ⟨m⟩ y; cases m using SimplexCategory.rec with | _ k =>
        refine stdSimplex.ext _ _ fun t ↦ ?_
        have hpt : (((join.objEquiv s).precomp vi).p.app (op ⦋k⦌) y) t =
            yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 := by
          rw [← hpre, hconst0 k y, NatTrans.naturality_apply]; rfl
        exact hpt.trans h0'
      · cases m using SimplexCategory.rec with | _ k =>
        have hmem_vi :
            vi.app (op ⦋k⦌) x ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋k⦌) := by
          rw [mem_joinFiber_iff] at hx ⊢
          intro t; exact hx t
        have hLHS : ((join.objEquiv s).precomp vi).left.app (op ⦋k⦌) ⟨x, hx⟩ =
            (join.objEquiv s).left.app (op ⦋k⦌) ⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ :=
          (JoinData.precomp_left_app _ _ x hx).trans (congrArg _ (Subtype.ext rfl))
        have hRHS : ((join.homEquiv (join.inl (K ⊗ Δ[p]) Δ[n + 1 - p])).precomp
              (yonedaEquiv.symm wL)).left.app (op ⦋k⦌) ⟨x, hx'⟩ =
            (yonedaEquiv.symm wL).app (op ⦋k⦌) x :=
          (JoinData.precomp_left_app _ _ x hx').trans (join.homEquiv_inl_left_app _ _)
        have hx0 : (join.objEquiv s).left.app (op ⦋k⦌) ⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ =
            (K ⊗ Δ[p]).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op wL := by
          have hx_eq : (⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ :
              ((joinFiber (join.objEquiv s).p 0 : SSet.{u}) _⦋k⦌)) =
              (joinFiber (join.objEquiv s).p 0 : SSet.{u}).map
                (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
                ⟨stdSimplex.obj₀Equiv.symm i, hmem⟩ :=
            Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl)
          rw [hx_eq, NatTrans.naturality_apply]
        have h2 : (yonedaEquiv.symm wL).app (op ⦋k⦌) x =
            (K ⊗ Δ[p]).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op wL := by
          rw [hconst0 k x, NatTrans.naturality_apply]; congr 1
          rw [← yonedaEquiv_comp, Category.id_comp, yonedaEquiv.apply_symm_apply]
        rw [hLHS, hRHS, hx0, h2]
      · cases m using SimplexCategory.rec with | _ k =>
        exfalso
        have hm := (mem_joinFiber_iff _ _ x).1 hx 0
        rw [← hpre, hconst0 k x, NatTrans.naturality_apply] at hm
        change yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 = 1 at hm
        rw [h0'] at hm; exact absurd hm (by decide)
    rw [hleft, Category.assoc, join.inl_map_assoc]
    have hgl := yonedaEquiv_comp_stdSimplex_map_apply
      (yonedaEquiv.symm wL ≫ snd K Δ[p] ≫ join.inl Δ[p] Δ[n + 1 - p] ≫
        (join.stdSimplexIso p (n + 1 - p)).hom) (glueHom n p hp) 0
    simp only [Category.assoc] at hgl
    rw [hgl]
    have hcomp2 := join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := p) (m := n + 1 - p)
    let w := (snd K Δ[p]).app (op ⦋0⦌) wL
    have hw : yonedaEquiv.symm wL ≫ snd K Δ[p] =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (w 0)) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]
      exact stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
    have h3 : (yonedaEquiv (yonedaEquiv.symm wL ≫ snd K Δ[p] ≫
        join.inl Δ[p] Δ[n + 1 - p] ≫ (join.stdSimplexIso p (n + 1 - p)).hom) 0 : ℕ) =
        (w 0 : ℕ) := by
      rw [← Category.assoc, hw, ← yonedaEquiv_naturality]
      change (yonedaEquiv (join.inl Δ[p] Δ[n + 1 - p] ≫
        (join.stdSimplexIso p (n + 1 - p)).hom) (w 0) : ℕ) = _
      rw [hcomp2]; rfl
    rw [glueHom_apply, h3]
    have hle : (w 0 : ℕ) ≤ p := Nat.le_of_lt_succ (Fin.isLt _)
    rw [ite_eq_left hle]
  · rw [dite_eq_right h0]
    have h1 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1 :=
      fin_two_eq_one_of_ne_zero h0
    have hmem : stdSimplex.obj₀Equiv.symm i ∈
        (joinFiber (join.objEquiv s).p 1).obj (op ⦋0⦌) :=
      obj₀Equiv_symm_mem_joinFiber_of_π h1
    let w := (join.objEquiv s).right.app (op ⦋0⦌) ⟨_, hmem⟩
    have hright : vi ≫ u = yonedaEquiv.symm w ≫ join.inr _ _ := by
      apply join.homEquiv.injective
      have h1' : yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 = 1 := hπ0.trans h1
      rw [hpre, join.homEquiv_comp]
      refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ x hx hx' ↦ ?_)
      · conv_rhs => rw [JoinData.precomp_p, join.homEquiv_p, join.inr_π, comp_const]
        ext ⟨m⟩ y; cases m using SimplexCategory.rec with | _ k =>
        refine stdSimplex.ext _ _ fun t ↦ ?_
        have hpt : (((join.objEquiv s).precomp vi).p.app (op ⦋k⦌) y) t =
            yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 := by
          rw [← hpre, hconst0 k y, NatTrans.naturality_apply]; rfl
        exact hpt.trans h1'
      · cases m using SimplexCategory.rec with | _ k =>
        exfalso
        have hm := (mem_joinFiber_iff _ _ x).1 hx 0
        rw [← hpre, hconst0 k x, NatTrans.naturality_apply] at hm
        change yonedaEquiv (join.homEquiv (vi ≫ u)).p 0 = 0 at hm
        rw [h1'] at hm; exact absurd hm (by decide)
      · cases m using SimplexCategory.rec with | _ k =>
        have hmem_vi :
            vi.app (op ⦋k⦌) x ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋k⦌) := by
          rw [mem_joinFiber_iff] at hx ⊢
          intro t; exact hx t
        have hLHS : ((join.objEquiv s).precomp vi).right.app (op ⦋k⦌) ⟨x, hx⟩ =
            (join.objEquiv s).right.app (op ⦋k⦌) ⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ :=
          (JoinData.precomp_right_app _ _ x hx).trans (congrArg _ (Subtype.ext rfl))
        have hRHS : ((join.homEquiv (join.inr (K ⊗ Δ[p]) Δ[n + 1 - p])).precomp
              (yonedaEquiv.symm w)).right.app (op ⦋k⦌) ⟨x, hx'⟩ =
            (yonedaEquiv.symm w).app (op ⦋k⦌) x :=
          (JoinData.precomp_right_app _ _ x hx').trans (join.homEquiv_inr_right_app _ _)
        have hx0 : (join.objEquiv s).right.app (op ⦋k⦌) ⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ =
            (Δ[n + 1 - p] : SSet.{u}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op w := by
          have hx_eq : (⟨vi.app (op ⦋k⦌) x, hmem_vi⟩ :
              ((joinFiber (join.objEquiv s).p 1 : SSet.{u}) _⦋k⦌)) =
              (joinFiber (join.objEquiv s).p 1 : SSet.{u}).map
                (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
                ⟨stdSimplex.obj₀Equiv.symm i, hmem⟩ :=
            Subtype.ext (stdSimplex.ext _ _ fun _ ↦ rfl)
          rw [hx_eq, NatTrans.naturality_apply]
        have h2 : (yonedaEquiv.symm w).app (op ⦋k⦌) x =
            (Δ[n + 1 - p] : SSet.{u}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op w := by
          rw [hconst0 k x, NatTrans.naturality_apply]; congr 1
          rw [← yonedaEquiv_comp, Category.id_comp, yonedaEquiv.apply_symm_apply]
        rw [hLHS, hRHS, hx0, h2]
    rw [hright, Category.assoc, join.inr_map_assoc, Category.id_comp]
    have hgl := yonedaEquiv_comp_stdSimplex_map_apply
      (yonedaEquiv.symm w ≫ join.inr Δ[p] Δ[n + 1 - p] ≫
        (join.stdSimplexIso p (n + 1 - p)).hom) (glueHom n p hp) 0
    simp only [Category.assoc] at hgl
    rw [hgl]
    have hcomp2 := join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := p) (m := n + 1 - p)
    have hw : yonedaEquiv.symm w =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1 - p⦌ (w 0)) := by
      apply yonedaEquiv.injective; rw [yonedaEquiv.apply_symm_apply]
      exact stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
    have h3 : (yonedaEquiv (yonedaEquiv.symm w ≫ join.inr Δ[p] Δ[n + 1 - p] ≫
        (join.stdSimplexIso p (n + 1 - p)).hom) 0 : ℕ) = p + 1 + (w 0 : ℕ) := by
      rw [hw, ← yonedaEquiv_naturality]
      change (yonedaEquiv (join.inr Δ[p] Δ[n + 1 - p] ≫
        (join.stdSimplexIso p (n + 1 - p)).hom) (w 0) : ℕ) = _
      rw [hcomp2]; simp
    rw [glueHom_apply, h3]
    have hgt : ¬ (p + 1 + (w 0 : ℕ) ≤ p) := by omega
    rw [ite_eq_right hgt]; dsimp only [w]; omega

private lemma joinProdPieceToProd_π (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    joinProdPieceToProd K n p hp ≫ fst _ _ ≫ join.π K Δ[0] =
      join.π (K ⊗ Δ[p]) Δ[n + 1 - p] := by
  dsimp [joinProdPieceToProd]
  rw [lift_fst_assoc, join.map_π]

private lemma range_joinProdPieceToProd_le (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    Subcomplex.range (joinProdPieceToProd K n p hp) ≤ joinProdPiece K n p := by
  rintro ⟨d⟩ _ ⟨s, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  rw [mem_joinProdPiece_iff]
  intro i
  have hπ : ((join.π K Δ[0]).app (op ⦋d⦌)
        ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s).1) =
      (join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (joinProdPieceToProd_π K n p hp) (op ⦋d⦌)) s
  have hsnd := joinProdPieceToProd_snd_apply K n p hp s i
  change (((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s).2 i : ℕ) = _ at hsnd
  rw [hπ, hsnd]
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [dite_eq_left h0]; exact Nat.le_of_lt_succ (Fin.isLt _)
  · have hne : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i ≠ 0 := by
      rw [h1]; decide
    rw [dite_eq_right hne]; omega

private noncomputable def joinProdPieceInvLeftFst (K : SSet.{u}) (n p : ℕ) :
    (joinFiber ((joinProdPiece K n p).ι ≫ fst _ _ ≫ join.π K Δ[0]) 0 : SSet.{u}) ⟶ K :=
  Subcomplex.lift
    ((joinFiber ((joinProdPiece K n p).ι ≫ fst _ _ ≫ join.π K Δ[0]) 0).ι ≫
      (joinProdPiece K n p).ι ≫ fst _ _)
    (by
      rintro ⟨d⟩ _ ⟨x, rfl⟩
      induction d using SimplexCategory.rec with | _ d
      rw [join.univ_p]
      exact (mem_joinFiber_iff _ 0 _).2 fun i ↦ (mem_joinFiber_iff _ 0 _).1 x.2 i) ≫
    (join.univ K Δ[0]).left

private noncomputable def joinProdPieceInvLeftSnd (K : SSet.{u}) (n p : ℕ) :
    (joinFiber ((joinProdPiece K n p).ι ≫ fst _ _ ≫ join.π K Δ[0]) 0 : SSet.{u}) ⟶
      Δ[p] where
  app := fun ⟨d⟩ ↦ ↾fun x ↦
    stdSimplex.objMk
      ⟨fun i ↦ ⟨(evalSimplex x.1.1.2 i : ℕ), by
          have h0 : evalSimplex ((join.π K Δ[0]).app (op d) x.1.1.1) i = 0 := by
            cases d using SimplexCategory.rec with | _ k =>
            exact (mem_joinFiber_iff _ 0 _).1 x.2 i
          exact Nat.lt_succ_of_le ((x.1.2 i).1 h0)⟩,
       fun a b hab ↦ Fin.le_def.2
         (Fin.le_def.1 ((stdSimplex.objEquiv x.1.1.2).toOrderHom.monotone hab))⟩
  naturality := fun _ _ _ ↦ by
    ext x
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

private noncomputable def joinProdPieceInvData (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    JoinData (joinProdPiece K n p : SSet.{u}) (K ⊗ Δ[p]) Δ[n + 1 - p] where
  p := (joinProdPiece K n p).ι ≫ fst _ _ ≫ join.π K Δ[0]
  left := lift (joinProdPieceInvLeftFst K n p) (joinProdPieceInvLeftSnd K n p)
  right :=
    { app := fun ⟨d⟩ ↦ ↾fun x ↦
        stdSimplex.objMk
          ⟨fun i ↦ ⟨(evalSimplex x.1.1.2 i : ℕ) - p, by
              have h1 : evalSimplex ((join.π K Δ[0]).app (op d) x.1.1.1) i = 1 := by
                cases d using SimplexCategory.rec with | _ k =>
                exact (mem_joinFiber_iff _ 1 _).1 x.2 i
              have hge := (x.1.2 i).2 h1
              have hlt := (evalSimplex x.1.1.2 i).isLt
              change (evalSimplex x.1.1.2 i : ℕ) - p < n + 1 - p + 1
              omega⟩,
           fun a b hab ↦ by
             have hle : (evalSimplex x.1.1.2 a : ℕ) ≤ (evalSimplex x.1.1.2 b : ℕ) :=
               Fin.le_def.1 ((stdSimplex.objEquiv x.1.1.2).toOrderHom.monotone hab)
             exact Fin.le_def.2 (Nat.sub_le_sub_right hle p)⟩
      naturality := fun _ _ _ ↦ by
        ext x
        apply stdSimplex.objEquiv.injective
        ext i
        rfl }

private noncomputable def joinProdPieceInv (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    (joinProdPiece K n p : SSet.{u}) ⟶ join (K ⊗ Δ[p]) Δ[n + 1 - p] :=
  join.homEquiv.symm (joinProdPieceInvData K n p hp)

private lemma join_univ_left_eval_const {K L : SSet.{u}} {d : ℕ} (s : (join K L) _⦋d⦌)
    (i : Fin (d + 1)) (h0 : ((join.π K L).app (op ⦋d⦌) s) i = 0)
    (hmem_s : s ∈ (joinFiber (join.univ K L).p 0).obj (op ⦋d⦌)) :
    (join.objEquiv s).left.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π h0⟩ =
      K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
        ((join.univ K L).left.app (op ⦋d⦌) ⟨s, hmem_s⟩) := by
  have hmem_pre : stdSimplex.obj₀Equiv.symm i ∈
      (joinFiber ((join.univ K L).precomp (yonedaEquiv.symm s)).p 0).obj (op ⦋0⦌) := by
    rw [join.univ_precomp_yonedaEquiv_symm s]
    exact obj₀Equiv_symm_mem_joinFiber_of_π h0
  have h2 : (join.objEquiv s).left.app (op ⦋0⦌)
      ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π h0⟩ =
      ((join.univ K L).precomp (yonedaEquiv.symm s)).left.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, hmem_pre⟩ :=
    JoinData.congr_left_app (join.univ_precomp_yonedaEquiv_symm s).symm _ _ _
  rw [h2, JoinData.precomp_left_app]
  have hEq : (yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (join K L).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s := by
    change (yonedaEquiv.symm s).app (op ⦋0⦌)
      ((Δ[d] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
        (yonedaEquiv (𝟙 Δ[d]))) = _
    rw [NatTrans.naturality_apply]; congr 1; exact yonedaEquiv.apply_symm_apply s
  have hmem_img : (yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) ∈
      (joinFiber (join.univ K L).p 0).obj (op ⦋0⦌) := by
    rw [hEq]
    exact (joinFiber (join.univ K L).p 0).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op hmem_s
  have h3 : (⟨(yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i), hmem_img⟩ :
      ((joinFiber (join.univ K L).p 0 : SSet.{u}) _⦋0⦌)) =
      (joinFiber (join.univ K L).p 0 : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨s, hmem_s⟩ :=
    Subtype.ext hEq
  rw [h3, NatTrans.naturality_apply]

private lemma join_univ_right_eval_const {K L : SSet.{u}} {d : ℕ} (s : (join K L) _⦋d⦌)
    (i : Fin (d + 1)) (h1 : ((join.π K L).app (op ⦋d⦌) s) i = 1)
    (hmem_s : s ∈ (joinFiber (join.univ K L).p 1).obj (op ⦋d⦌)) :
    (join.objEquiv s).right.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π h1⟩ =
      L.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
        ((join.univ K L).right.app (op ⦋d⦌) ⟨s, hmem_s⟩) := by
  have hmem_pre : stdSimplex.obj₀Equiv.symm i ∈
      (joinFiber ((join.univ K L).precomp (yonedaEquiv.symm s)).p 1).obj (op ⦋0⦌) := by
    rw [join.univ_precomp_yonedaEquiv_symm s]
    exact obj₀Equiv_symm_mem_joinFiber_of_π h1
  have h2 : (join.objEquiv s).right.app (op ⦋0⦌)
      ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π h1⟩ =
      ((join.univ K L).precomp (yonedaEquiv.symm s)).right.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, hmem_pre⟩ :=
    JoinData.congr_right_app (join.univ_precomp_yonedaEquiv_symm s).symm _ _ _
  rw [h2, JoinData.precomp_right_app]
  have hEq : (yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (join K L).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s := by
    change (yonedaEquiv.symm s).app (op ⦋0⦌)
      ((Δ[d] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
        (yonedaEquiv (𝟙 Δ[d]))) = _
    rw [NatTrans.naturality_apply]; congr 1; exact yonedaEquiv.apply_symm_apply s
  have hmem_img : (yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) ∈
      (joinFiber (join.univ K L).p 1).obj (op ⦋0⦌) := by
    rw [hEq]
    exact (joinFiber (join.univ K L).p 1).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op hmem_s
  have h3 : (⟨(yonedaEquiv.symm s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i), hmem_img⟩ :
      ((joinFiber (join.univ K L).p 1 : SSet.{u}) _⦋0⦌)) =
      (joinFiber (join.univ K L).p 1 : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨s, hmem_s⟩ :=
    Subtype.ext hEq
  rw [h3, NatTrans.naturality_apply]

private noncomputable def joinProdPieceIso (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    join (K ⊗ Δ[p]) Δ[n + 1 - p] ≅ (joinProdPiece K n p : SSet.{u}) where
  hom := Subcomplex.lift (joinProdPieceToProd K n p hp) (range_joinProdPieceToProd_le K n p hp)
  inv := joinProdPieceInv K n p hp
  hom_inv_id := by
    apply join.homEquiv.injective
    dsimp [joinProdPieceInv]
    rw [join.homEquiv_comp, Equiv.apply_symm_apply, join.homEquiv_id]
    refine JoinData.ext ?_ (fun ⟨d⟩ s hs hs' ↦ ?_) (fun ⟨d⟩ s hs hs' ↦ ?_)
    · rw [JoinData.precomp_p]
      dsimp [joinProdPieceInvData]
      rw [Subcomplex.lift_ι_assoc, joinProdPieceToProd_π, join.univ_p]
    · induction d using SimplexCategory.rec with | _ d
      rw [JoinData.precomp_left_app]
      have hprod_ext : ∀ (u v : (K ⊗ Δ[p]) _⦋d⦌),
          (fst K Δ[p]).app (op ⦋d⦌) u = (fst K Δ[p]).app (op ⦋d⦌) v →
          (snd K Δ[p]).app (op ⦋d⦌) u = (snd K Δ[p]).app (op ⦋d⦌) v → u = v :=
        fun _ _ h1 h2 ↦ Prod.ext h1 h2
      let x₀ : (joinFiber (joinProdPieceInvData K n p hp).p 0 : SSet.{u}) _⦋d⦌ :=
        ⟨(Subcomplex.lift (joinProdPieceToProd K n p hp)
          (range_joinProdPieceToProd_le K n p hp)).app (op ⦋d⦌) s, hs⟩
      refine hprod_ext _ _ ?_ ?_
      · have hs'' : s ∈ (joinFiber ((join.univ (K ⊗ Δ[p]) Δ[n + 1 - p]).postcomp
              (fst K Δ[p]) (stdSimplex.isTerminalObj₀.from _)).p 0).obj (op ⦋d⦌) := by
          rw [JoinData.postcomp_p]; exact hs'
        have hnat := JoinData.postcomp_left_app (join.univ (K ⊗ Δ[p]) Δ[n + 1 - p])
          (fst K Δ[p]) (stdSimplex.isTerminalObj₀.from _) s hs''
        have hpost : (join.univ (K ⊗ Δ[p]) Δ[n + 1 - p]).postcomp (fst K Δ[p])
            (stdSimplex.isTerminalObj₀.from _) =
            (join.univ K Δ[0]).precomp
              (join.map (fst K Δ[p]) (stdSimplex.isTerminalObj₀.from _)) := by
          rw [← join.homEquiv_id, ← join.homEquiv_comp_map, Category.id_comp,
            join.homEquiv_apply]
        have h3 := JoinData.congr_left_app hpost s hs'' (by rw [← hpost]; exact hs'')
        rw [JoinData.precomp_left_app] at h3
        have hL : (fst K Δ[p]).app (op ⦋d⦌)
            ((joinProdPieceInvData K n p hp).left.app (op ⦋d⦌) x₀) =
            (joinProdPieceInvLeftFst K n p).app (op ⦋d⦌) x₀ := by
          change (lift (joinProdPieceInvLeftFst K n p) (joinProdPieceInvLeftSnd K n p) ≫
            fst K Δ[p]).app (op ⦋d⦌) x₀ = _
          rw [lift_fst]
        have hfst_prod : (fst (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
            ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s) =
            (join.map (fst K Δ[p]) (stdSimplex.isTerminalObj₀.from _)).app (op ⦋d⦌) s := by
          change (joinProdPieceToProd K n p hp ≫
            fst (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌) s = _
          rw [joinProdPieceToProd, lift_fst]
        have hfst_L : (joinProdPieceInvLeftFst K n p).app (op ⦋d⦌) x₀ =
            ((join.univ (K ⊗ Δ[p]) Δ[n + 1 - p]).postcomp (fst K Δ[p])
              (stdSimplex.isTerminalObj₀.from _)).left.app (op ⦋d⦌) ⟨s, hs''⟩ := by
          refine Eq.trans ?_ h3.symm
          change (join.univ K Δ[0]).left.app (op ⦋d⦌) _ = _
          exact congrArg ((join.univ K Δ[0]).left.app (op ⦋d⦌)) (Subtype.ext hfst_prod)
        exact hL.trans (hfst_L.trans hnat)
      · refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
        have hR : (snd K Δ[p]).app (op ⦋d⦌)
            ((joinProdPieceInvData K n p hp).left.app (op ⦋d⦌) x₀) =
            (joinProdPieceInvLeftSnd K n p).app (op ⦋d⦌) x₀ := by
          change (lift (joinProdPieceInvLeftFst K n p) (joinProdPieceInvLeftSnd K n p) ≫
            snd K Δ[p]).app (op ⦋d⦌) x₀ = _
          rw [lift_snd]
        rw [hR]
        change (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
          ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) = _
        rw [joinProdPieceToProd_snd_apply]
        have h0 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0 := by
          rw [← join.univ_p]; exact (mem_joinFiber_iff _ 0 _).1 hs' i
        rw [dite_eq_left h0, join_univ_left_eval_const s i h0 hs', NatTrans.naturality_apply]
        rfl
    · induction d using SimplexCategory.rec with | _ d
      rw [JoinData.precomp_right_app]
      refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
      change (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
        ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) - p = _
      rw [joinProdPieceToProd_snd_apply]
      have h1 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1 := by
        rw [← join.univ_p]; exact (mem_joinFiber_iff _ 1 _).1 hs' i
      have hne : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i ≠ 0 := by
        rw [h1]; decide
      rw [dite_eq_right hne, Nat.add_sub_cancel_left, join_univ_right_eval_const s i h1 hs']
      rfl
  inv_hom_id := by
    rw [← cancel_mono (joinProdPiece K n p).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, joinProdPieceToProd, lift_fst]
      apply join.homEquiv.injective
      dsimp [joinProdPieceInv]
      rw [join.homEquiv_comp_map, Equiv.apply_symm_apply]
      refine JoinData.ext ?_ (fun ⟨d⟩ x hx hx' ↦ ?_) (fun ⟨d⟩ _ _ _ ↦ ?_)
      · rw [JoinData.postcomp_p, join.homEquiv_p, Category.assoc]; rfl
      · have h2 := JoinData.congr_left_app (join.homEquiv_apply _) x hx'
          (by rw [← join.homEquiv_apply]; exact hx')
        have hx0 : x ∈ (joinFiber (joinProdPieceInvData K n p hp).p 0).obj (op d) := by
          rwa [JoinData.postcomp_p] at hx
        rw [JoinData.postcomp_left_app, h2, JoinData.precomp_left_app]
        dsimp [joinProdPieceInvData]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (lift_fst (joinProdPieceInvLeftFst K n p) (joinProdPieceInvLeftSnd K n p)) (op d))
          (⟨x, hx0⟩ : (joinFiber (joinProdPieceInvData K n p hp).p 0 : SSet.{u}).obj (op d))
      · cases d using SimplexCategory.rec with | _ k =>
        exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    · ext ⟨d⟩ x
      induction d using SimplexCategory.rec with | _ d
      refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
      change (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌) ((joinProdPieceToProd K n p hp).app
        (op ⦋d⦌) ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x))) i : ℕ) = (x.1.2 i : ℕ)
      rw [joinProdPieceToProd_snd_apply]
      have hπ : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌)
          ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x)) i =
          ((join.π K Δ[0]).app (op ⦋d⦌) x.1.1) i := by
        have h := congrArg (fun u ↦ (u.app (op ⦋d⦌) x) i)
          (join.homEquiv_p (joinProdPieceInv K n p hp))
        dsimp [joinProdPieceInv] at h
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have hxt : (yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          (joinProdPiece K n p : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x := by
        change (yonedaEquiv.symm x).app (op ⦋0⦌)
          ((Δ[d] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
            (yonedaEquiv (𝟙 Δ[d]))) = _
        rw [NatTrans.naturality_apply]; congr 1; exact yonedaEquiv.apply_symm_apply x
      have hpre : join.objEquiv ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x) =
          (joinProdPieceInvData K n p hp).precomp (yonedaEquiv.symm x) := by
        rw [← join_homEquiv_yonedaEquiv_symm, ← yonedaEquiv_symm_comp, join.homEquiv_comp,
          joinProdPieceInv, Equiv.apply_symm_apply]
      by_cases h0 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌)
          ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x)) i = 0
      · rw [dite_eq_left h0]
        have hmem_x : stdSimplex.obj₀Equiv.symm i ∈
            (joinFiber (join.objEquiv ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x)).p 0).obj
              (op ⦋0⦌) :=
          obj₀Equiv_symm_mem_joinFiber_of_π h0
        have hstep := JoinData.congr_left_app hpre (stdSimplex.obj₀Equiv.symm i) hmem_x
          (hpre ▸ hmem_x)
        rw [hstep, JoinData.precomp_left_app]
        change ((((yonedaEquiv.symm x).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i)).1.2) 0 : ℕ) = _
        rw [hxt]; rfl
      · rw [dite_eq_right h0]
        have h1 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1.1) i = 1 :=
          fin_two_eq_one_of_ne_zero (hπ ▸ h0)
        have hmem_x : stdSimplex.obj₀Equiv.symm i ∈
            (joinFiber (join.objEquiv ((joinProdPieceInv K n p hp).app (op ⦋d⦌) x)).p 1).obj
              (op ⦋0⦌) :=
          obj₀Equiv_symm_mem_joinFiber_of_π (fin_two_eq_one_of_ne_zero h0)
        have hstep := JoinData.congr_right_app hpre (stdSimplex.obj₀Equiv.symm i) hmem_x
          (hpre ▸ hmem_x)
        rw [hstep, JoinData.precomp_right_app]
        change p + ((((yonedaEquiv.symm x).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm i)).1.2 0 : ℕ) - p) = (x.1.2 i : ℕ)
        rw [hxt]
        have hge : p ≤ (x.1.2 i : ℕ) := (x.2 i).2 h1
        change p + ((x.1.2 i : ℕ) - p) = (x.1.2 i : ℕ)
        omega

/-- The base subcomplex `(K ⊗ Δ[n + 1]) ∪ ((K ⋆ Δ[0]) ⊗ ∂Δ[n + 1])` of
`(K ⋆ Δ[0]) ⊗ Δ[n + 1]`. -/
@[expose] noncomputable def joinProdBase (K : SSet.{u}) (n : ℕ) :
    ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex :=
  Subcomplex.unionProd (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1]

lemma joinProdBase_ι₁_ι (K : SSet.{u}) (n : ℕ) :
    (Subcomplex.unionProd.ι₁ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] :
        ((join K Δ[0]) ⊗ ∂Δ[n + 1] : SSet.{u}) ⟶ (joinProdBase K n : SSet.{u})) ≫
      (joinProdBase K n).ι = (join K Δ[0]) ◁ ∂Δ[n + 1].ι :=
  Subcomplex.unionProd.ι₁_ι _ _

lemma joinProdBase_ι₂_ι (K : SSet.{u}) (n : ℕ) :
    (Subcomplex.unionProd.ι₂ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] :
        ((Subcomplex.range (join.inl K Δ[0]) : SSet.{u}) ⊗ Δ[n + 1]) ⟶
          (joinProdBase K n : SSet.{u})) ≫
      (joinProdBase K n).ι = (Subcomplex.range (join.inl K Δ[0])).ι ▷ Δ[n + 1] :=
  Subcomplex.unionProd.ι₂_ι _ _

/-- The `k`-th step of the descending join-product filtration on `(K ⋆ Δ[0]) ⊗ Δ[n + 1]`. -/
noncomputable def joinProdStep (K : SSet.{u}) (n k : ℕ) :
    ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex :=
  joinProdBase K n ⊔ ⨆ (q : Fin (n + 2)) (_ : k ≤ q.1), joinProdPiece K n q.1

lemma joinProdBase_le_joinProdStep (K : SSet.{u}) (n k : ℕ) :
    joinProdBase K n ≤ joinProdStep K n k :=
  le_sup_left

private lemma joinProdStep_top_bound (K : SSet.{u}) (n : ℕ) :
    joinProdStep K n (n + 2) = joinProdBase K n := by
  dsimp [joinProdStep]
  have hbot : (⨆ (q : Fin (n + 2)) (_ : n + 2 ≤ q.1), joinProdPiece K n q.1) = ⊥ :=
    le_bot_iff.1 (iSup₂_le fun q hq ↦ absurd hq (by omega))
  rw [hbot, sup_bot_eq]

private lemma joinProdStep_succ (K : SSet.{u}) (n p : ℕ) (hp : p ≤ n + 1) :
    joinProdStep K n p = joinProdStep K n (p + 1) ⊔ joinProdPiece K n p := by
  let pf : Fin (n + 2) := ⟨p, by omega⟩
  apply le_antisymm
  · dsimp only [joinProdStep]
    refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun q hq ↦ ?_)
    by_cases hqp : q.1 = p
    · rw [hqp]; exact le_sup_right
    · have hq' : p + 1 ≤ q.1 := by omega
      exact (le_iSup₂_of_le q hq' (f := fun (q : Fin (n + 2)) (_ : p + 1 ≤ q.1) ↦
        joinProdPiece K n q.1) le_rfl).trans (le_sup_right.trans le_sup_left)
  · dsimp only [joinProdStep]
    refine sup_le (sup_le le_sup_left (iSup₂_le fun q hq ↦ ?_)) ?_
    · exact (le_iSup₂_of_le q (by omega) (f := fun (q : Fin (n + 2)) (_ : p ≤ q.1) ↦
        joinProdPiece K n q.1) le_rfl).trans le_sup_right
    · exact (le_iSup₂_of_le pf le_rfl (f := fun (q : Fin (n + 2)) (_ : p ≤ q.1) ↦
        joinProdPiece K n q.1) le_rfl).trans le_sup_right

private lemma joinProdStep_zero (K : SSet.{u}) (n : ℕ) :
    joinProdStep K n 0 = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨d⟩ x _
  induction d using SimplexCategory.rec with | _ d
  by_cases hall0 : ∀ i : Fin (d + 1), ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0
  · refine (joinProdBase_le_joinProdStep K n 0) (op ⦋d⦌)
      ((Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr ?_))
    have hmem : x.1 ∈ (joinFiber (join.univ K Δ[0]).p 0).obj (op ⦋d⦌) := by
      rw [join.univ_p, mem_joinFiber_iff]; exact hall0
    refine ⟨(join.univ K Δ[0]).left.app (op ⦋d⦌) ⟨x.1, hmem⟩, ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (join.univ_left_comp_inl K Δ[0]) (op ⦋d⦌)) ⟨x.1, hmem⟩
  · by_cases hall1 : ∀ i : Fin (d + 1), ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 1
    · have hle : joinProdPiece K n 0 ≤ joinProdStep K n 0 :=
        (le_iSup₂_of_le (0 : Fin (n + 2)) (Nat.zero_le _)
          (f := fun (q : Fin (n + 2)) (_ : 0 ≤ q.1) ↦ joinProdPiece K n q.1) le_rfl).trans
          le_sup_right
      refine hle (op ⦋d⦌) ((mem_joinProdPiece_iff x).2 fun i ↦ ?_)
      exact ⟨fun h0 ↦ absurd (h0.symm.trans (hall1 i)) (by decide), fun _ ↦ Nat.zero_le _⟩
    · push Not at hall0 hall1
      have h0 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) 0 = 0 := by
        obtain ⟨i, hi⟩ := hall1
        have hle : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) 0 ≤
            ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i :=
          stdSimplex.monotone_apply ((join.π K Δ[0]).app (op ⦋d⦌) x.1) (Fin.zero_le i)
        have hi0 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0 :=
          (fin_two_eq_zero_or_one _).resolve_right hi
        rw [hi0] at hle; exact le_antisymm hle (Fin.zero_le _)
      let S : Finset (Fin (d + 1)) :=
        Finset.univ.filter fun i ↦ ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
      let j := S.max' hSne
      have hj0 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) j = 0 :=
        (Finset.mem_filter.1 (S.max'_mem hSne)).2
      let p : Fin (n + 2) := x.2 j
      have hle : joinProdPiece K n p.1 ≤ joinProdStep K n 0 :=
        (le_iSup₂_of_le p (Nat.zero_le _)
          (f := fun (q : Fin (n + 2)) (_ : 0 ≤ q.1) ↦ joinProdPiece K n q.1) le_rfl).trans
          le_sup_right
      refine hle (op ⦋d⦌)
        ((mem_joinProdPiece_iff x).2 fun i ↦ ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩)
      · have hij : i ≤ j := S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩)
        exact Fin.le_def.1 (stdSimplex.monotone_apply x.2 hij)
      · have hji : j ≤ i := by
          by_contra hlt
          have hij : i ≤ j := le_of_not_ge hlt
          have hle2 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i ≤
              ((join.π K Δ[0]).app (op ⦋d⦌) x.1) j :=
            stdSimplex.monotone_apply ((join.π K Δ[0]).app (op ⦋d⦌) x.1) hij
          rw [hi1, hj0] at hle2; exact absurd hle2 (by decide)
        exact Fin.le_def.1 (stdSimplex.monotone_apply x.2 hji)

private lemma mem_joinProdStep_of_mem_piece_iff {K : SSet.{u}} {n p : ℕ} (hp : p ≤ n + 1)
    {d : ℕ} (s : (join (K ⊗ Δ[p]) Δ[n + 1 - p]) _⦋d⦌) :
    (joinProdPieceToProd K n p hp).app (op ⦋d⦌) s ∈
        (joinProdStep K n (p + 1)).obj (op ⦋d⦌) ↔
      (∃ v : Fin (p + 1), v.1 < p ∧
        ∀ i : Fin (d + 1), ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0 →
          (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
            ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) ≠ v.1) ∨
      (∃ w : Fin (n + 1 - p + 1),
        ∀ i : Fin (d + 1), ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1 →
          (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
            ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) ≠ p + w.1) := by
  let x : ((join K Δ[0]) ⊗ Δ[n + 1]) _⦋d⦌ :=
    (joinProdPieceToProd K n p hp).app (op ⦋d⦌) s
  have hx : ∀ i : Fin (d + 1),
      (((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0 → (x.2 i : ℕ) ≤ p) ∧
      (((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 1 → p ≤ (x.2 i : ℕ)) :=
    (mem_joinProdPiece_iff x).1 (range_joinProdPieceToProd_le K n p hp (op ⦋d⦌) ⟨s, rfl⟩)
  have hπ : (join.π K Δ[0]).app (op ⦋d⦌) x.1 =
      (join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (joinProdPieceToProd_π K n p hp) (op ⦋d⦌)) s
  have hmem_step : x ∈ (joinProdStep K n (p + 1)).obj (op ⦋d⦌) ↔
      x ∈ (joinProdBase K n).obj (op ⦋d⦌) ∨
        ∃ (q : Fin (n + 2)),
          p + 1 ≤ q.1 ∧ x ∈ (joinProdPiece K n q.1).obj (op ⦋d⦌) := by
    simp only [joinProdStep, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
      Set.mem_iUnion, exists_prop]
  change x ∈ (joinProdStep K n (p + 1)).obj (op ⦋d⦌) ↔
    (∃ v : Fin (p + 1), v.1 < p ∧
      ∀ i : Fin (d + 1), ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0 →
        (x.2 i : ℕ) ≠ v.1) ∨
    (∃ w : Fin (n + 1 - p + 1),
      ∀ i : Fin (d + 1), ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1 →
        (x.2 i : ℕ) ≠ p + w.1)
  rw [hmem_step]
  constructor
  · rintro (hB | ⟨q, hqp, hxq⟩)
    · rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hB with hbd | ⟨k, hk⟩
      · obtain ⟨v, hv⟩ := (mem_boundary_iff_notMem_range x.2).1 hbd
        by_cases hvp : v.1 < p
        · left
          refine ⟨⟨v.1, by omega⟩, hvp, fun i _ heq ↦ hv ⟨i, Fin.ext heq⟩⟩
        · right
          refine ⟨⟨v.1 - p, by omega⟩, fun i _ heq ↦ hv ⟨i, Fin.ext ?_⟩⟩
          dsimp only at heq; omega
      · right
        refine ⟨0, fun i hi1 ↦ ?_⟩
        exfalso
        have h0 : ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0 := by
          rw [← hk]
          have := ConcreteCategory.congr_hom
            (NatTrans.congr_app (join.inl_π K Δ[0]) (op ⦋d⦌)) k
          exact congrArg (fun u : Δ[1] _⦋d⦌ ↦ u i) this
        rw [hπ] at h0; rw [h0] at hi1; exact absurd hi1 (by decide)
    · right
      refine ⟨0, fun i hi1 heq ↦ ?_⟩
      have hge := ((mem_joinProdPiece_iff x).1 hxq i).2 (hπ.symm ▸ hi1)
      simp only [Fin.val_zero] at heq
      omega
  · rintro (⟨v, hvp, hv⟩ | ⟨w, hw⟩)
    · left
      refine (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inl ?_)
      rw [mem_boundary_iff_notMem_range]
      refine ⟨⟨v.1, by omega⟩, ?_⟩
      rintro ⟨i, hi⟩
      have hval : (x.2 i : ℕ) = v.1 := congrArg Fin.val hi
      rcases fin_two_eq_zero_or_one
          (((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i) with h0 | h1
      · exact hv i h0 hval
      · have hge := (hx i).2 (hπ.symm ▸ h1)
        omega
    · by_cases hw0 : w.1 = 0
      · by_cases hpn : p + 1 < n + 2
        · right
          refine ⟨⟨p + 1, hpn⟩, le_rfl,
            (mem_joinProdPiece_iff x).2 fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩
          · have hle := (hx i).1 h0; change (x.2 i : ℕ) ≤ p + 1; omega
          · have hge := (hx i).2 h1
            have hne := hw i (hπ ▸ h1)
            change p + 1 ≤ (x.2 i : ℕ)
            omega
        · left
          refine (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr ?_)
          have hall0 : ∀ i : Fin (d + 1), ((join.π K Δ[0]).app (op ⦋d⦌) x.1) i = 0 := by
            intro i
            rcases fin_two_eq_zero_or_one (((join.π K Δ[0]).app (op ⦋d⦌) x.1) i) with h0 | h1
            · exact h0
            · exfalso
              have hge := (hx i).2 h1
              have hne := hw i (hπ ▸ h1)
              have hlt := (x.2 i).isLt
              omega
          have hmem : x.1 ∈ (joinFiber (join.univ K Δ[0]).p 0).obj (op ⦋d⦌) := by
            rw [join.univ_p, mem_joinFiber_iff]; exact hall0
          exact ⟨(join.univ K Δ[0]).left.app (op ⦋d⦌) ⟨x.1, hmem⟩,
            ConcreteCategory.congr_hom
              (NatTrans.congr_app (join.univ_left_comp_inl K Δ[0]) (op ⦋d⦌)) ⟨x.1, hmem⟩⟩
      · left
        refine (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inl ?_)
        rw [mem_boundary_iff_notMem_range]
        refine ⟨⟨p + w.1, by omega⟩, ?_⟩
        rintro ⟨i, hi⟩
        have hval : (x.2 i : ℕ) = p + w.1 := congrArg Fin.val hi
        rcases fin_two_eq_zero_or_one
            (((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i) with h0 | h1
        · have hle := (hx i).1 (hπ.symm ▸ h0)
          omega
        · exact hw i h1 hval

private lemma right_part_boundary_iff {K : SSet.{u}} {n p : ℕ} (hp : p ≤ n + 1)
    {d : ℕ} (s : (join (K ⊗ Δ[p]) Δ[n + 1 - p]) _⦋d⦌) :
    (∃ w : Fin (n + 1 - p + 1),
      ∀ i : Fin (d + 1), ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1 →
        (((snd (join K Δ[0]) Δ[n + 1]).app (op ⦋d⦌)
          ((joinProdPieceToProd K n p hp).app (op ⦋d⦌) s)) i : ℕ) ≠ p + w.1) ↔
    (∀ (k : SimplexCategoryᵒᵖ) (y : (Δ[d] : SSet.{u}).obj k)
      (hy : y ∈ (joinFiber (join.objEquiv s).p 1).obj k),
      (join.objEquiv s).right.app k ⟨y, hy⟩ ∈ ∂Δ[n + 1 - p].obj k) := by
  constructor
  · rintro ⟨w, hw⟩ k y hy
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ m
    rw [mem_boundary_iff_notMem_range]
    refine ⟨w, ?_⟩
    rintro ⟨t, ht⟩
    have hy1 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) (y t) = 1 := by
      have hm := (mem_joinFiber_iff _ 1 _).1 hy t
      simpa [join.π_app, stdSimplex.hom_app_apply] using hm
    have hyne : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) (y t) ≠ 0 := by
      rw [hy1]; decide
    have hval := joinProdPieceToProd_snd_apply K n p hp s (y t)
    rw [dite_eq_right hyne] at hval
    have hyt_eq : (((join.objEquiv s).right.app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm (y t),
          obj₀Equiv_symm_mem_joinFiber_of_π hy1⟩) 0 : ℕ) = w.1 := by
      have hnat := NatTrans.naturality_apply
        (join.objEquiv s).right (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op
        (⟨y, hy⟩ : (joinFiber (join.objEquiv s).p 1 : SSet.{u}) _⦋m⦌)
      have hsub : (joinFiber (join.objEquiv s).p 1 : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op ⟨y, hy⟩ =
          ⟨stdSimplex.obj₀Equiv.symm (y t),
            obj₀Equiv_symm_mem_joinFiber_of_π hy1⟩ := by
        apply Subtype.ext; exact stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl
      rw [hsub] at hnat
      exact (congrArg (fun u : Δ[n + 1 - p] _⦋0⦌ ↦ (u 0 : ℕ)) hnat).trans
        (congrArg Fin.val ht)
    exact hw (y t) hy1 (hval.trans (by rw [hyt_eq]))
  · intro hR
    by_cases h1 : ∃ i : Fin (d + 1),
        ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1
    · let S : Finset (Fin (d + 1)) :=
        Finset.univ.filter fun i ↦
          ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 1
      have hSne : S.Nonempty :=
        let ⟨i, hi⟩ := h1; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let j := S.min' hSne
      have hj1 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) j = 1 :=
        (Finset.mem_filter.1 (S.min'_mem hSne)).2
      let y : Δ[d] _⦋d - j.1⦌ :=
        stdSimplex.objMk ⟨fun t ↦ ⟨j.1 + t.1, by
            have := j.isLt; have := t.isLt; simp only [SimplexCategory.len_mk] at *; omega⟩,
          fun _ _ hab ↦ by simp only [Fin.le_def] at hab ⊢; omega⟩
      have hy : y ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋d - j.1⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have hle : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) j ≤
            ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) (y t) :=
          stdSimplex.monotone_apply ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s)
            (show j ≤ y t from Fin.le_def.2 (Nat.le_add_right _ _))
        rw [hj1] at hle
        simpa [join.π_app, stdSimplex.hom_app_apply] using le_antisymm (Fin.le_last _) hle
      obtain ⟨w, hw_not⟩ := (mem_boundary_iff_notMem_range _).1 (hR (op ⦋d - j.1⦌) y hy)
      refine ⟨w, fun i hi1 heq ↦ ?_⟩
      have hji : j ≤ i := S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩)
      let t : Fin (d - j.1 + 1) :=
        ⟨i.1 - j.1, by have := i.isLt; have := Fin.le_def.1 hji; omega⟩
      apply hw_not; refine ⟨t, Fin.ext ?_⟩
      have hine : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i ≠ 0 := by
        rw [hi1]; decide
      have hval := joinProdPieceToProd_snd_apply K n p hp s i
      rw [dite_eq_right hine] at hval
      have hnat := NatTrans.naturality_apply
        (join.objEquiv s).right (SimplexCategory.const ⦋0⦌ ⦋d - j.1⦌ t).op
        (⟨y, hy⟩ : (joinFiber (join.objEquiv s).p 1 : SSet.{u}) _⦋d - j.1⦌)
      have hsub : (joinFiber (join.objEquiv s).p 1 : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋d - j.1⦌ t).op ⟨y, hy⟩ =
          ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π hi1⟩ := by
        apply Subtype.ext; refine stdSimplex.ext _ _ fun a ↦ ?_
        fin_cases a
        apply Fin.ext
        change j.1 + (i.1 - j.1) = i.1
        have := Fin.le_def.1 hji
        omega
      rw [hsub] at hnat
      have h0_eq := congrArg (fun u : Δ[n + 1 - p] _⦋0⦌ ↦ (u 0 : ℕ)) hnat
      change _ = (((join.objEquiv s).right.app (op ⦋d - j.1⦌) ⟨y, hy⟩) t : ℕ) at h0_eq
      have : p + (((join.objEquiv s).right.app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm i,
            obj₀Equiv_symm_mem_joinFiber_of_π hi1⟩) 0 : ℕ) = p + w.1 :=
        hval.symm.trans heq
      omega
    · exact ⟨0, fun i hi1 _ ↦ h1 ⟨i, hi1⟩⟩

private lemma preimage_joinProdStep_pos (K : SSet.{u}) (n p : ℕ) (hp0 : 0 < p)
    (hp : p ≤ n + 1) :
    (joinProdStep K n (p + 1)).preimage (joinProdPieceToProd K n p hp) =
      Subcomplex.unionJoin ((⊥ : K.Subcomplex).unionProd Λ[p, Fin.last p])
        ∂Δ[n + 1 - p] := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_joinProdStep_of_mem_piece_iff hp,
    Subcomplex.mem_unionJoin_iff, right_part_boundary_iff hp]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v, hvp, hv⟩ k y hy
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ m
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
    rw [mem_horn_iff_notMem_range]
    refine ⟨v, fun h ↦ by simp [Fin.ext_iff] at h; omega, ?_⟩
    rintro ⟨t, ht⟩
    have hy0 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) (y t) = 0 := by
      have hm := (mem_joinFiber_iff _ 0 _).1 hy t
      simpa [join.π_app, stdSimplex.hom_app_apply] using hm
    have hval := joinProdPieceToProd_snd_apply K n p hp s (y t)
    rw [dite_eq_left hy0] at hval
    have hyt_eq : ((snd K Δ[p]).app (op ⦋0⦌)
        ((join.objEquiv s).left.app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm (y t),
            obj₀Equiv_symm_mem_joinFiber_of_π hy0⟩) 0 : ℕ) = v.1 := by
      have hnat := NatTrans.naturality_apply
        ((join.objEquiv s).left ≫ snd K Δ[p]) (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op
        (⟨y, hy⟩ : (joinFiber (join.objEquiv s).p 0 : SSet.{u}) _⦋m⦌)
      have hsub : (joinFiber (join.objEquiv s).p 0 : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ t).op ⟨y, hy⟩ =
          ⟨stdSimplex.obj₀Equiv.symm (y t), obj₀Equiv_symm_mem_joinFiber_of_π hy0⟩ := by
        apply Subtype.ext; exact stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl
      rw [hsub] at hnat
      exact (congrArg (fun u : Δ[p] _⦋0⦌ ↦ (u 0 : ℕ)) hnat).trans (congrArg Fin.val ht)
    exact hv (y t) hy0 (hval.trans hyt_eq)
  · intro hL
    by_cases h0 : ∃ i : Fin (d + 1),
        ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0
    · let S : Finset (Fin (d + 1)) :=
        Finset.univ.filter fun i ↦
          ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) i = 0
      have hSne : S.Nonempty :=
        let ⟨i, hi⟩ := h0; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let j := S.max' hSne
      have hj0 : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) j = 0 :=
        (Finset.mem_filter.1 (S.max'_mem hSne)).2
      let y : Δ[d] _⦋j.1⦌ :=
        stdSimplex.objMk ⟨fun t ↦ ⟨t.1, by
            have := j.isLt; have := t.isLt; simp only [SimplexCategory.len_mk] at *; omega⟩,
          fun _ _ hab ↦ hab⟩
      have hy : y ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋j.1⦌) := by
        rw [mem_joinFiber_iff]; intro t
        have hle : ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) (y t) ≤
            ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s) j :=
          stdSimplex.monotone_apply ((join.π (K ⊗ Δ[p]) Δ[n + 1 - p]).app (op ⦋d⦌) s)
            (show y t ≤ j from Fin.le_def.2 (Nat.le_of_lt_succ t.isLt))
        rw [hj0] at hle
        simpa [join.π_app, stdSimplex.hom_app_apply] using le_antisymm hle (Fin.zero_le _)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 (hL (op ⦋j.1⦌) y hy) with hhorn | hbot
      · obtain ⟨v, hv_ne, hv_not⟩ := (mem_horn_iff_notMem_range _ _).1 hhorn
        refine ⟨v, by have := v.isLt; simp [Fin.ext_iff] at hv_ne; omega, fun i hi0 heq ↦ ?_⟩
        have hij : i ≤ j := S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩)
        let t : Fin (j.1 + 1) := ⟨i.1, Nat.lt_succ_of_le (Fin.le_def.1 hij)⟩
        apply hv_not; refine ⟨t, Fin.ext ?_⟩
        have hval := joinProdPieceToProd_snd_apply K n p hp s i
        rw [dite_eq_left hi0] at hval
        have hnat := NatTrans.naturality_apply
          ((join.objEquiv s).left ≫ snd K Δ[p]) (SimplexCategory.const ⦋0⦌ ⦋j.1⦌ t).op
          (⟨y, hy⟩ : (joinFiber (join.objEquiv s).p 0 : SSet.{u}) _⦋j.1⦌)
        have hsub : (joinFiber (join.objEquiv s).p 0 : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋j.1⦌ t).op ⟨y, hy⟩ =
            ⟨stdSimplex.obj₀Equiv.symm i, obj₀Equiv_symm_mem_joinFiber_of_π hi0⟩ := by
          apply Subtype.ext; exact stdSimplex.ext _ _ fun a ↦ by fin_cases a; exact Fin.ext rfl
        rw [hsub] at hnat
        have h0_eq := congrArg (fun u : Δ[p] _⦋0⦌ ↦ (u 0 : ℕ)) hnat
        exact h0_eq.symm.trans (hval.symm.trans heq)
      · exact False.elim hbot
    · exact ⟨0, hp0, fun i hi0 _ ↦ h0 ⟨i, hi0⟩⟩

private lemma preimage_joinProdStep_zero (K : SSet.{u}) (n : ℕ) :
    (joinProdStep K n 1).preimage (joinProdPieceToProd K n 0 (Nat.zero_le _)) =
      Subcomplex.range (join.map (𝟙 (K ⊗ Δ[0])) ∂Δ[n + 1].ι) := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  have hR := right_part_boundary_iff (K := K) (n := n) (p := 0) (Nat.zero_le _) s
  simp only [Nat.sub_zero] at hR
  rw [Subcomplex.preimage_obj, Set.mem_preimage, mem_joinProdStep_of_mem_piece_iff (Nat.zero_le _),
    join.mem_range_map_id_ι_iff, ← hR]
  exact ⟨fun h ↦ h.resolve_left (by rintro ⟨_, hlt, _⟩; exact Nat.not_lt_zero _ hlt),
    Or.inr⟩

private lemma exists_extend_joinProdStep_pos {K C : SSet.{u}} [Quasicategory C]
    {n p : ℕ} (hp0 : 0 < p) (hp : p ≤ n + 1)
    (g : (joinProdStep K n (p + 1) : SSet.{u}) ⟶ C) :
    ∃ g' : (joinProdStep K n p : SSet.{u}) ⟶ C,
      Subcomplex.homOfLE (by rw [joinProdStep_succ K n p hp]; exact le_sup_left) ≫ g' = g := by
  let A : (K ⊗ Δ[p]).Subcomplex := (⊥ : K.Subcomplex).unionProd Λ[p, Fin.last p]
  let W : (join (K ⊗ Δ[p]) Δ[n + 1 - p]).Subcomplex := A.unionJoin ∂Δ[n + 1 - p]
  let U : ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex :=
    joinProdStep K n (p + 1) ⊓ joinProdPiece K n p
  let e := joinProdPieceIso K n p hp
  have hpre : (joinProdStep K n (p + 1)).preimage (joinProdPieceToProd K n p hp) = W :=
    preimage_joinProdStep_pos K n p hp0 hp
  let fW : (W : SSet.{u}) ⟶ (joinProdStep K n (p + 1) : SSet.{u}) :=
    Subcomplex.lift (W.ι ≫ joinProdPieceToProd K n p hp) (by
      rintro d _ ⟨x, rfl⟩
      change _ ∈ ((joinProdStep K n (p + 1)).preimage (joinProdPieceToProd K n p hp)).obj d
      rw [hpre]
      exact x.2)
  have hfW_ι : fW ≫ (joinProdStep K n (p + 1)).ι = W.ι ≫ joinProdPieceToProd K n p hp :=
    Subcomplex.lift_ι _ _
  let u : (W : SSet.{u}) ⟶ C := fW ≫ g
  have hpushW := Subcomplex.unionJoin.isPushout A ∂Δ[n + 1 - p]
  let u₁ : join (A : SSet.{u}) Δ[n + 1 - p] ⟶ C := Subcomplex.unionJoin.ι₁ _ _ ≫ u
  let u₂ : join (K ⊗ Δ[p]) (∂Δ[n + 1 - p] : SSet.{u}) ⟶ C :=
    Subcomplex.unionJoin.ι₂ _ _ ≫ u
  let τ : Δ[n + 1 - p] ⟶ C := join.inr (A : SSet.{u}) Δ[n + 1 - p] ≫ u₁
  have hu₂_inr : join.inr (K ⊗ Δ[p]) (∂Δ[n + 1 - p] : SSet.{u}) ≫ u₂ =
      ∂Δ[n + 1 - p].ι ≫ τ := by
    calc join.inr (K ⊗ Δ[p]) _ ≫ u₂
        = join.inr (A : SSet.{u}) _ ≫ join.map A.ι (𝟙 _) ≫ u₂ := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = join.inr (A : SSet.{u}) _ ≫ join.map (𝟙 _) ∂Δ[n + 1 - p].ι ≫ u₁ := by
          dsimp [u₁, u₂]; rw [← hpushW.w_assoc]
      _ = ∂Δ[n + 1 - p].ι ≫ τ := by rw [join.inr_map_assoc]
  let top_s : (A : SSet.{u}) ⟶ slice τ := slice.homEquiv.symm ⟨u₁, rfl⟩
  let bot_s : K ⊗ Δ[p] ⟶ slice (∂Δ[n + 1 - p].ι ≫ τ) :=
    slice.homEquiv.symm ⟨u₂, hu₂_inr⟩
  let r_s : slice τ ⟶ slice (∂Δ[n + 1 - p].ι ≫ τ) :=
    slice.map ∂Δ[n + 1 - p].ι (𝟙 C) (by simp)
  have sq_s : CommSq top_s A.ι r_s bot_s := ⟨slice.hom_ext (by
    dsimp [top_s, bot_s, r_s, u₁, u₂]
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id, hpushW.w_assoc])⟩
  have hA_anodyne : rightAnodyneExtensions A.ι :=
    rightAnodyneExtensions_unionProd_ι (⊥ : K.Subcomplex) Λ[p, Fin.last p]
      (rightAnodyneExtensions.horn_ι (n := p) (i := Fin.last p)
        (by simp [Fin.lt_def, hp0]))
  rw [rightAnodyneExtensions_eq_llp] at hA_anodyne
  have : HasLiftingProperty A.ι r_s := hA_anodyne r_s RightFibration.mem
  let v : join (K ⊗ Δ[p]) Δ[n + 1 - p] ⟶ C := (slice.homEquiv sq_s.lift).1
  have hv_W : W.ι ≫ v = u := by
    refine hpushW.hom_ext ?_ ?_
    · rw [Subcomplex.unionJoin.ι₁_ι_assoc]
      have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq_s.fac_left
      rwa [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
    · rw [Subcomplex.unionJoin.ι₂_ι_assoc]
      have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq_s.fac_right
      rwa [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at h
  have hbicart : Subcomplex.BicartSq U (joinProdStep K n (p + 1)) (joinProdPiece K n p)
      (joinProdStep K n p) :=
    ⟨(joinProdStep_succ K n p hp).symm, rfl⟩
  have hU_compat : Subcomplex.homOfLE inf_le_left ≫ g =
      Subcomplex.homOfLE inf_le_right ≫ (e.inv ≫ v) := by
    have heq : e.inv ≫ joinProdPieceToProd K n p hp = (joinProdPiece K n p).ι := by
      have := congrArg (· ≫ (joinProdPiece K n p).ι) e.inv_hom_id
      simpa [e, joinProdPieceIso] using this
    let hU_right : U ≤ joinProdPiece K n p := inf_le_right
    let hU_left : U ≤ joinProdStep K n (p + 1) := inf_le_left
    let toW : (U : SSet.{u}) ⟶ (W : SSet.{u}) :=
      Subcomplex.lift (Subcomplex.homOfLE hU_right ≫ e.inv) (by
        rintro d _ ⟨x, rfl⟩
        rw [← hpre, Subcomplex.preimage_obj, Set.mem_preimage]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heq d) ⟨x.1, x.2.2⟩
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
        change (joinProdPieceToProd K n p hp).app d (e.inv.app d ⟨x.1, x.2.2⟩) ∈ _
        rw [h1]
        exact x.2.1)
    have htoW_ι : toW ≫ W.ι = Subcomplex.homOfLE hU_right ≫ e.inv := Subcomplex.lift_ι _ _
    have htoW_fW : toW ≫ fW = Subcomplex.homOfLE hU_left := by
      rw [← cancel_mono (joinProdStep K n (p + 1)).ι, Category.assoc, hfW_ι,
        reassoc_of% htoW_ι, heq, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι]
    calc Subcomplex.homOfLE inf_le_left ≫ g
        = toW ≫ fW ≫ g := by rw [← htoW_fW, Category.assoc]
      _ = toW ≫ W.ι ≫ v := by rw [hv_W]
      _ = Subcomplex.homOfLE inf_le_right ≫ (e.inv ≫ v) := by
          rw [← Category.assoc, htoW_ι, Category.assoc]
  exact ⟨hbicart.isPushout.desc g (e.inv ≫ v) hU_compat, hbicart.isPushout.inl_desc _ _ _⟩

/-- Every map from `joinProdBase K n` into a quasicategory `C` extends to `joinProdStep K n 1`. -/
lemma exists_extend_to_joinProdStepOne {K C : SSet.{u}} [Quasicategory C]
    {n : ℕ} (g : (joinProdBase K n : SSet.{u}) ⟶ C) :
    ∃ g₁ : (joinProdStep K n 1 : SSet.{u}) ⟶ C,
      Subcomplex.homOfLE (joinProdBase_le_joinProdStep K n 1) ≫ g₁ = g := by
  suffices h : ∀ r : ℕ, r ≤ n + 1 →
      ∃ gr : (joinProdStep K n (n + 2 - r) : SSet.{u}) ⟶ C,
        Subcomplex.homOfLE (joinProdBase_le_joinProdStep K n (n + 2 - r)) ≫ gr = g by
    obtain ⟨gr, hgr⟩ := h (n + 1) le_rfl
    have hle : joinProdStep K n 1 ≤ joinProdStep K n (n + 2 - (n + 1)) := by
      rw [show n + 2 - (n + 1) = 1 by omega]
    refine ⟨Subcomplex.homOfLE hle ≫ gr, ?_⟩
    rw [Subcomplex.homOfLE_comp_assoc, hgr]
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Subcomplex.homOfLE (joinProdStep_top_bound K n).le ≫ g, ?_⟩
    rw [← Category.assoc]
    have hid : Subcomplex.homOfLE (joinProdBase_le_joinProdStep K n (n + 2)) ≫
        Subcomplex.homOfLE (joinProdStep_top_bound K n).le = 𝟙 _ := by
      rw [← cancel_mono (joinProdBase K n).ι, Category.assoc, Subcomplex.homOfLE_ι,
        Subcomplex.homOfLE_ι, Category.id_comp]
    rw [hid, Category.id_comp]
  | succ r ih =>
    intro hr
    obtain ⟨gr, hgr⟩ := ih (by omega)
    let p : ℕ := n + 1 - r
    have hp0 : 0 < p := by dsimp [p]; omega
    have hp : p ≤ n + 1 := by dsimp [p]; omega
    have hstep_le : joinProdStep K n (p + 1) ≤ joinProdStep K n (n + 2 - r) := by
      rw [show p + 1 = n + 2 - r by dsimp [p]; omega]
    obtain ⟨gp, hgp⟩ :=
      exists_extend_joinProdStep_pos hp0 hp (Subcomplex.homOfLE hstep_le ≫ gr)
    have hstep_le' : joinProdStep K n (n + 2 - (r + 1)) ≤ joinProdStep K n p := by
      rw [show n + 2 - (r + 1) = p by dsimp [p]; omega]
    refine ⟨Subcomplex.homOfLE hstep_le' ≫ gp, ?_⟩
    have hbase : Subcomplex.homOfLE (joinProdBase_le_joinProdStep K n (n + 2 - (r + 1))) ≫
        Subcomplex.homOfLE hstep_le' =
        Subcomplex.homOfLE (joinProdBase_le_joinProdStep K n (p + 1)) ≫
          Subcomplex.homOfLE (by rw [joinProdStep_succ K n p hp]; exact le_sup_left) := by
      rw [← cancel_mono (joinProdStep K n p).ι]
      simp only [Category.assoc, Subcomplex.homOfLE_ι]
    rw [reassoc_of% hbase, hgp, Subcomplex.homOfLE_comp_assoc, hgr]

/-- Identification of the `0`-th filtration piece `joinProdPiece K n 0` with `K ⋆ Δ[n + 1]`. -/
noncomputable def joinPieceZeroIso (K : SSet.{u}) (n : ℕ) :
    join K Δ[n + 1] ≅ (joinProdPiece K n 0 : SSet.{u}) :=
  joinMapIso (fstStdSimplexZeroIso K).symm (Iso.refl Δ[n + 1]) ≪≫
    joinProdPieceIso K n 0 (Nat.zero_le _)

private lemma joinPieceZeroIso_hom_ι_fst (K : SSet.{u}) (n : ℕ) :
    (joinPieceZeroIso K n).hom ≫ (joinProdPiece K n 0).ι ≫ fst _ _ =
      join.map (𝟙 K) (stdSimplex.isTerminalObj₀.from Δ[n + 1]) := by
  simp only [joinPieceZeroIso, joinMapIso, joinProdPieceIso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, Category.assoc, Subcomplex.lift_ι_assoc, joinProdPieceToProd, lift_fst,
    ← join.map_comp]
  rw [← fstStdSimplexZeroIso_hom, Iso.inv_hom_id, Category.id_comp]
  rfl

lemma inl_comp_joinPieceZeroIso_hom_ι (K : SSet.{u}) (n : ℕ) :
    join.inl K Δ[n + 1] ≫ (joinPieceZeroIso K n).hom ≫ (joinProdPiece K n 0).ι =
      lift (join.inl K Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, joinPieceZeroIso_hom_ι_fst, join.inl_map, lift_fst,
      Category.id_comp]
  · rw [lift_snd]
    simp only [joinPieceZeroIso, joinMapIso, joinProdPieceIso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc, Subcomplex.lift_ι_assoc, joinProdPieceToProd, lift_snd]
    rw [join.inl_map_assoc, join.inl_map_assoc]
    have hcomp : (fstStdSimplexZeroIso K).inv ≫ snd K Δ[0] =
        stdSimplex.isTerminalObj₀.from K := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% hcomp]
    have h0 : join.inl (Δ[0] : SSet.{u}) Δ[n + 1] ≫ (join.stdSimplexIso 0 (n + 1)).hom ≫
        stdSimplex.map (glueHom n 0 (Nat.zero_le _)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) := by
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t
      rw [← Category.assoc, yonedaEquiv_comp_stdSimplex_map_apply,
        join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := n + 1)]
      exact Fin.ext rfl
    change stdSimplex.isTerminalObj₀.from K ≫
      (join.inl Δ[0] Δ[n + 1] ≫ (join.stdSimplexIso 0 (n + 1)).hom ≫
        stdSimplex.map (glueHom n 0 (Nat.zero_le _))) = _
    rw [h0, comp_const]

lemma inr_comp_joinPieceZeroIso_hom_ι (K : SSet.{u}) (n : ℕ) :
    join.inr K Δ[n + 1] ≫ (joinPieceZeroIso K n).hom ≫ (joinProdPiece K n 0).ι =
      lift (SSet.const ((join.inr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (𝟙 Δ[n + 1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, joinPieceZeroIso_hom_ι_fst, join.inr_map, lift_fst]
    rw [← comp_const (stdSimplex.isTerminalObj₀.from Δ[n + 1])]
    congr 1
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const]
    have h0 : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    change (join.inr K Δ[0]).app (op ⦋0⦌) (yonedaEquiv (𝟙 Δ[0])) = _
    rw [h0]
  · rw [lift_snd]
    simp only [joinPieceZeroIso, joinMapIso, joinProdPieceIso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc, Subcomplex.lift_ι_assoc, joinProdPieceToProd, lift_snd]
    rw [join.inr_map_assoc, Category.id_comp, join.inr_map_assoc]
    change 𝟙 Δ[n + 1] ≫ join.inr Δ[0] Δ[n + 1] ≫ (join.stdSimplexIso 0 (n + 1)).hom ≫
      stdSimplex.map (glueHom n 0 (Nat.zero_le _)) = _
    rw [Category.id_comp]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    rw [← Category.assoc, yonedaEquiv_comp_stdSimplex_map_apply,
      join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := n + 1)]
    apply Fin.ext
    rw [glueHom_apply]
    simp

lemma vertex_zero_comp_joinPieceZeroIso_hom_ι (K : SSet.{u}) (n : ℕ) :
    join.map (𝟙 K) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
      (joinPieceZeroIso K n).hom ≫ (joinProdPiece K n 0).ι =
      lift (𝟙 (join K Δ[0])) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, joinPieceZeroIso_hom_ι_fst, ← join.map_comp,
      Category.id_comp, lift_fst]
    have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫
        stdSimplex.isTerminalObj₀.from Δ[n + 1] = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h0, join.map_id]
  · rw [lift_snd]
    simp only [joinPieceZeroIso, joinMapIso, joinProdPieceIso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc, Subcomplex.lift_ι_assoc, joinProdPieceToProd, lift_snd]
    rw [← join.map_comp_assoc, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]
    change join.map ((fstStdSimplexZeroIso K).inv ≫ snd K Δ[0])
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ 𝟙 Δ[n + 1]) ≫
      (join.stdSimplexIso 0 (n + 1)).hom ≫ stdSimplex.map (glueHom n 0 (Nat.zero_le _)) = _
    rw [Category.comp_id]
    have hmap : join.map ((fstStdSimplexZeroIso K).inv ≫ snd K Δ[0])
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) =
        join.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫
          join.map (𝟙 Δ[0]) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) := by
      rw [← join.map_comp, Category.id_comp, Category.comp_id]
      congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hconst : join.map (𝟙 (Δ[0] : SSet.{u}))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
        (join.stdSimplexIso 0 (n + 1)).hom ≫ stdSimplex.map (glueHom n 0 (Nat.zero_le _)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) := by
      rw [← cancel_epi (join.stdSimplexIso 0 0).inv]
      apply yonedaEquiv.injective
      rw [comp_const]
      refine stdSimplex.ext _ _ fun t ↦ ?_
      have hconst_rhs : (yonedaEquiv
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) :
            Δ[0 + 0 + 1] ⟶ Δ[n + 1])) t = 0 := by
        have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) :
            Δ[0 + 0 + 1] ⟶ Δ[n + 1]) =
            stdSimplex.map (SimplexCategory.const ⦋0 + 0 + 1⦌ ⦋0⦌ 0) ≫
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) := by
          rw [comp_const]
        rw [h1, ← yonedaEquiv_naturality, yonedaEquiv_const]
        rfl
      rw [hconst_rhs]
      have hid0 : (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.map (𝟙 ⦋0⦌) :=
        (stdSimplex.map_id ⦋0⦌).symm
      rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp_stdSimplex_map_apply,
        Category.assoc, hid0,
        join.yonedaEquiv_stdSimplexIso_inv_map_hom (n₁ := 0) (n₂ := 0)
          (m₁ := 0) (m₂ := n + 1) (𝟙 ⦋0⦌)
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) t]
      fin_cases t <;> apply Fin.ext <;> rw [glueHom_apply] <;> simp
    rw [hmap, Category.assoc, hconst, comp_const]

lemma joinPieceZero_boundary_le (K : SSet.{u}) (n : ℕ) :
    Subcomplex.range (join.map (𝟙 K) ∂Δ[n + 1].ι ≫ (joinPieceZeroIso K n).hom ≫
      (joinProdPiece K n 0).ι) ≤ joinProdStep K n 1 := by
  rintro d _ ⟨x, rfl⟩
  have h1 : join.map (𝟙 K) ∂Δ[n + 1].ι ≫ (joinPieceZeroIso K n).hom ≫
      (joinProdPiece K n 0).ι =
      (join.map (fstStdSimplexZeroIso K).inv (𝟙 _) ≫
        join.map (𝟙 (K ⊗ Δ[0])) ∂Δ[n + 1].ι) ≫
        joinProdPieceToProd K n 0 (Nat.zero_le _) := by
    simp only [joinPieceZeroIso, joinMapIso, joinProdPieceIso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc, Subcomplex.lift_ι, ← join.map_comp_assoc, Category.id_comp,
      Category.comp_id]
  rw [h1]
  have hmem : (join.map (fstStdSimplexZeroIso K).inv (𝟙 _) ≫
      join.map (𝟙 (K ⊗ Δ[0])) ∂Δ[n + 1].ι).app d x ∈
      (Subcomplex.range (join.map (𝟙 (K ⊗ Δ[0])) ∂Δ[n + 1].ι)).obj d :=
    ⟨(join.map (fstStdSimplexZeroIso K).inv (𝟙 _)).app d x, rfl⟩
  rw [← preimage_joinProdStep_zero K n] at hmem
  exact hmem

/-- Extending a map on `joinProdStep K n 1` to the entire product `(K ⋆ Δ[0]) ⊗ Δ[n + 1]`
once its restriction to `K ⋆ ∂Δ[n + 1]` extends to `K ⋆ Δ[n + 1]`. -/
lemma exists_extend_of_extend_join {K C : SSet.{u}} {n : ℕ}
    (g₁ : (joinProdStep K n 1 : SSet.{u}) ⟶ C)
    (β : join K Δ[n + 1] ⟶ C)
    (hβ : join.map (𝟙 K) ∂Δ[n + 1].ι ≫ β =
      Subcomplex.lift (join.map (𝟙 K) ∂Δ[n + 1].ι ≫ (joinPieceZeroIso K n).hom ≫
        (joinProdPiece K n 0).ι) (joinPieceZero_boundary_le K n) ≫ g₁) :
    ∃ Φ : (join K Δ[0]) ⊗ Δ[n + 1] ⟶ C, (joinProdStep K n 1).ι ≫ Φ = g₁ := by
  let U := joinProdStep K n 1 ⊓ joinProdPiece K n 0
  have hbicart : Subcomplex.BicartSq U (joinProdStep K n 1) (joinProdPiece K n 0) ⊤ :=
    ⟨(joinProdStep_succ K n 0 (Nat.zero_le _)).symm.trans (joinProdStep_zero K n), rfl⟩
  have hcompat : Subcomplex.homOfLE inf_le_left ≫ g₁ =
      Subcomplex.homOfLE inf_le_right ≫ ((joinPieceZeroIso K n).inv ≫ β) := by
    let e0 := joinPieceZeroIso K n
    let hU_right : U ≤ joinProdPiece K n 0 := inf_le_right
    let hU_left : U ≤ joinProdStep K n 1 := inf_le_left
    have hrange : Subcomplex.range (Subcomplex.homOfLE hU_right ≫ e0.inv) ≤
        Subcomplex.range (join.map (𝟙 K) ∂Δ[n + 1].ι) := by
      rintro d _ ⟨x, rfl⟩
      have hx : ((joinProdPieceIso K n 0 (Nat.zero_le _)).inv.app d ⟨x.1, x.2.2⟩) ∈
          ((joinProdStep K n 1).preimage (joinProdPieceToProd K n 0 (Nat.zero_le _))).obj d := by
        rw [Subcomplex.preimage_obj, Set.mem_preimage]
        have heq : (joinProdPieceIso K n 0 (Nat.zero_le _)).inv ≫
            joinProdPieceToProd K n 0 (Nat.zero_le _) = (joinProdPiece K n 0).ι := by
          have := congrArg (· ≫ (joinProdPiece K n 0).ι)
            (joinProdPieceIso K n 0 (Nat.zero_le _)).inv_hom_id
          simpa [joinProdPieceIso] using this
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heq d) ⟨x.1, x.2.2⟩
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
        change (joinProdPieceToProd K n 0 (Nat.zero_le _)).app d
          ((joinProdPieceIso K n 0 (Nat.zero_le _)).inv.app d ⟨x.1, x.2.2⟩) ∈ _
        rw [h1]; exact x.2.1
      rw [preimage_joinProdStep_zero K n] at hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨(join.map (fstStdSimplexZeroIso K).hom (𝟙 _)).app d y, ?_⟩
      change (join.map (𝟙 K) ∂Δ[n + 1].ι).app d
        ((join.map (fstStdSimplexZeroIso K).hom (𝟙 _)).app d y) =
        (join.map (fstStdSimplexZeroIso K).hom (𝟙 _)).app d
          ((joinProdPieceIso K n 0 (Nat.zero_le _)).inv.app d ⟨x.1, x.2.2⟩)
      rw [← hy]
      have hcomm : join.map (fstStdSimplexZeroIso K).hom (𝟙 _) ≫
            join.map (𝟙 K) ∂Δ[n + 1].ι =
          join.map (𝟙 (K ⊗ Δ[0])) ∂Δ[n + 1].ι ≫
            join.map (fstStdSimplexZeroIso K).hom (𝟙 _) := by
        rw [← join.map_comp, ← join.map_comp, Category.comp_id, Category.id_comp,
          Category.id_comp, Category.comp_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm d) y
    have : Mono (join.map (𝟙 K) ∂Δ[n + 1].ι) := inferInstance
    let fU : (U : SSet.{u}) ⟶ join K (∂Δ[n + 1] : SSet.{u}) :=
      Subcomplex.lift (Subcomplex.homOfLE hU_right ≫ e0.inv) hrange ≫
        inv (Subcomplex.toRange (join.map (𝟙 K) ∂Δ[n + 1].ι))
    have hfU_comp : fU ≫ join.map (𝟙 K) ∂Δ[n + 1].ι =
        Subcomplex.homOfLE hU_right ≫ e0.inv := by
      have hinv : inv (Subcomplex.toRange (join.map (𝟙 K) ∂Δ[n + 1].ι)) ≫
          join.map (𝟙 K) ∂Δ[n + 1].ι =
          (Subcomplex.range (join.map (𝟙 K) ∂Δ[n + 1].ι)).ι := by
        rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
      dsimp [fU]
      rw [Category.assoc, hinv, Subcomplex.lift_ι]
    have hfU_left : fU ≫ Subcomplex.lift (join.map (𝟙 K) ∂Δ[n + 1].ι ≫ e0.hom ≫
        (joinProdPiece K n 0).ι) (joinPieceZero_boundary_le K n) =
        Subcomplex.homOfLE hU_left := by
      rw [← cancel_mono (joinProdStep K n 1).ι, Category.assoc, Subcomplex.lift_ι,
        reassoc_of% hfU_comp, e0.inv_hom_id_assoc, Subcomplex.homOfLE_ι,
        Subcomplex.homOfLE_ι]
    calc Subcomplex.homOfLE inf_le_left ≫ g₁
        = fU ≫ Subcomplex.lift (join.map (𝟙 K) ∂Δ[n + 1].ι ≫ e0.hom ≫
            (joinProdPiece K n 0).ι) (joinPieceZero_boundary_le K n) ≫ g₁ := by
          rw [← hfU_left, Category.assoc]
      _ = fU ≫ join.map (𝟙 K) ∂Δ[n + 1].ι ≫ β := by rw [hβ]
      _ = Subcomplex.homOfLE inf_le_right ≫ (e0.inv ≫ β) := by
          rw [reassoc_of% hfU_comp]
  let Φtop : ((⊤ : ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex) : SSet.{u}) ⟶ C :=
    hbicart.isPushout.desc g₁ ((joinPieceZeroIso K n).inv ≫ β) hcompat
  refine ⟨(Subcomplex.topIso _).inv ≫ Φtop, ?_⟩
  have hι : (joinProdStep K n 1).ι ≫ (Subcomplex.topIso _).inv =
      Subcomplex.homOfLE le_top := by
    rw [← cancel_mono (⊤ : ((join K Δ[0]) ⊗ Δ[n + 1]).Subcomplex).ι, Category.assoc,
      Subcomplex.topIso_inv_ι, Category.comp_id, Subcomplex.homOfLE_ι]
  rw [reassoc_of% hι]
  exact hbicart.isPushout.inl_desc _ _ _

lemma surjective_boundary_ι_app_zero' (n : ℕ) :
    Function.Surjective ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι.app (op ⦋0⦌)) :=
  fun y ↦ ⟨boundary.vertex n (stdSimplex.obj₀Equiv y), by
    change (boundary.vertex.{u} n (stdSimplex.obj₀Equiv y)).val = y
    rw [boundary.vertex_val, Equiv.symm_apply_apply]⟩

/-- The inclusion `join.inl K L : K ⟶ join K L` induces an isomorphism onto its range. -/
noncomputable def joinInlRangeIso (K L : SSet.{u}) :
    K ≅ (Subcomplex.range (join.inl K L) : SSet.{u}) where
  hom := Subcomplex.toRange (join.inl K L)
  inv := Subcomplex.lift (Subcomplex.range (join.inl K L)).ι (by
    rintro ⟨d⟩ _ ⟨⟨_, k, rfl⟩, rfl⟩
    induction d using SimplexCategory.rec with | _ d
    rw [join.univ_p, mem_joinFiber_iff]
    intro i
    have hπ := ConcreteCategory.congr_hom (NatTrans.congr_app (join.inl_π K L) (op ⦋d⦌)) k
    exact congrArg (fun u : Δ[1] _⦋d⦌ ↦ u i) hπ) ≫ (join.univ K L).left
  hom_inv_id := by
    ext ⟨d⟩ k
    exact join.univ_left_app_inl_app k _
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.range (join.inl K L)).ι, Category.assoc,
      Subcomplex.toRange_ι, Category.assoc, join.univ_left_comp_inl, Subcomplex.lift_ι,
      Category.id_comp]

@[simp] lemma joinInlRangeIso_hom (K L : SSet.{u}) :
    (joinInlRangeIso K L).hom = Subcomplex.toRange (join.inl K L) := by rfl

/-- Uncurrying a commutative boundary square against `pre (join.inl K Δ[0])` gives a map out of
`joinProdBase K n`. -/
lemma exists_base_map_of_commSq {K C : SSet.{u}} {n : ℕ}
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom (join K Δ[0])).obj C}
    {b : Δ[n + 1] ⟶ (ihom K).obj C}
    (hw : a ≫ (MonoidalClosed.pre (join.inl K Δ[0])).app C = ∂Δ[n + 1].ι ≫ b) :
    ∃ g : (joinProdBase K n : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] ≫ g =
        uncurry a ∧
      Subcomplex.unionProd.ι₂ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] ≫ g =
        ((joinInlRangeIso K Δ[0]).inv ▷ Δ[n + 1]) ≫ uncurry b := by
  let eL := joinInlRangeIso K Δ[0]
  have hpush := Subcomplex.unionProd.isPushout (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1]
  have hcompat :
      ((Subcomplex.range (join.inl K Δ[0])).ι ▷ (∂Δ[n + 1] : SSet.{u})) ≫ uncurry a =
      ((Subcomplex.range (join.inl K Δ[0]) : SSet.{u}) ◁ ∂Δ[n + 1].ι) ≫
        (eL.inv ▷ Δ[n + 1]) ≫ uncurry b := by
    rw [← cancel_epi (eL.hom ▷ (∂Δ[n + 1] : SSet.{u}))]
    rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      eL.hom_inv_id, id_whiskerRight, Category.id_comp]
    have heL : eL.hom ≫ (Subcomplex.range (join.inl K Δ[0])).ι = join.inl K Δ[0] :=
      Subcomplex.toRange_ι (join.inl K Δ[0])
    rw [heL, ← uncurry_pre_app, hw, uncurry_natural_left]
  refine ⟨hpush.desc (uncurry a) ((eL.inv ▷ Δ[n + 1]) ≫ uncurry b) hcompat,
    hpush.inl_desc _ _ _, hpush.inr_desc _ _ _⟩

/-- Currying an extension `Φ : (K ⋆ Δ[0]) ⊗ Δ[n + 1] ⟶ C` of `g : joinProdBase K n ⟶ C`
yields a lift in the original commutative boundary square. -/
lemma commSq_lift_of_extend {K C : SSet.{u}} {n : ℕ}
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom (join K Δ[0])).obj C}
    {b : Δ[n + 1] ⟶ (ihom K).obj C}
    {g : (joinProdBase K n : SSet.{u}) ⟶ C}
    (hg₁ : Subcomplex.unionProd.ι₁ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] ≫ g =
      uncurry a)
    (hg₂ : Subcomplex.unionProd.ι₂ (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1] ≫ g =
      ((joinInlRangeIso K Δ[0]).inv ▷ Δ[n + 1]) ≫ uncurry b)
    {Φ : (join K Δ[0]) ⊗ Δ[n + 1] ⟶ C} (hΦ : (joinProdBase K n).ι ≫ Φ = g) :
    ∂Δ[n + 1].ι ≫ curry Φ = a ∧
      curry Φ ≫ (MonoidalClosed.pre (join.inl K Δ[0])).app C = b := by
  dsimp [joinProdBase] at hΦ
  constructor
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry,
      ← Subcomplex.unionProd.ι₁_ι_assoc (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1],
      hΦ, hg₁]
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    have heL : (joinInlRangeIso K Δ[0]).hom ≫
        (Subcomplex.range (join.inl K Δ[0])).ι = join.inl K Δ[0] :=
      Subcomplex.toRange_ι (join.inl K Δ[0])
    rw [← heL, comp_whiskerRight_assoc,
      ← Subcomplex.unionProd.ι₂_ι_assoc (Subcomplex.range (join.inl K Δ[0])) ∂Δ[n + 1],
      hΦ, hg₂, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

end JoinProdFiltration

end SSet
