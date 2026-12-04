module

public import PaperLib.CategoryTheory.InfinityCategory.EssentialImage
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Coslice
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn
public import TauCeti.AlgebraicTopology.Quasicategory.Limit

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Trivial-Fibration Slice Criterion and Equivalence Permanence of Limits

This module establishes the trivial-fibration slice and coslice characterizations of terminal
vertices, initial vertices, limit cones, and colimit cocones in simplicial sets, proves that all
four universal predicates are replete (invariant under equivalence) in any quasicategory, and shows
that terminal and initial vertices of a quasicategory represent terminal and initial objects in its
homotopy category.

## Main declarations

- `SSet.isTerminalVertex_iff_rlp_π`, `SSet.isInitialVertex_iff_rlp_π`,
  `SSet.slice.isLimit_iff_rlp_π`, `SSet.coslice.isColimit_iff_rlp_π`: trivial-fibration slice and
  coslice characterizations of terminal/initial vertices and limit/colimit cones.
- `SSet.isReplete_isTerminalVertex`, `SSet.isTerminalVertex_iff_of_isEquivalence`,
  `SSet.isReplete_isInitialVertex`, `SSet.isInitialVertex_iff_of_isEquivalence`,
  `SSet.slice.isReplete_isLimit`, `SSet.slice.isLimit_iff_of_isEquivalence`,
  `SSet.coslice.isReplete_isColimit`, `SSet.coslice.isColimit_iff_of_isEquivalence`: repleteness
  and equivalence invariance of terminal/initial vertices and limit/colimit cones in a
  quasicategory.
- `SSet.IsTerminalVertex.isTerminalHomotopyCategory`,
  `SSet.IsTerminalVertex.nonempty_isTerminal_homotopyCategory`,
  `SSet.IsInitialVertex.isInitialHomotopyCategory`,
  `SSet.IsInitialVertex.nonempty_isInitial_homotopyCategory`: terminal and initial vertices of a
  quasicategory represent terminal and initial objects in its homotopy category.
- `SSet.stdSimplex.rlp_π_const_one_and_not_rlp_π_const_zero`: nontrivial positive and negative
  witnesses for the slice trivial-fibration criterion on `Δ[1]`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

private lemma boundary_le_preimage_unionJoin_boundary_bot (n : ℕ) :
    ∂Δ[n + 0 + 1] ≤
      (Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).preimage (join.stdSimplexIso n 0).inv := by
  have hobj {K L : SSet.{u}} {m : ℕ} (s : (join K L) _⦋m⦌) :
      join.objEquiv s = join.homEquiv (yonedaEquiv.symm s) :=
    (join.univ_precomp_yonedaEquiv_symm s).symm.trans (join.homEquiv_apply _).symm
  rw [boundary_eq_iSup, iSup_le_iff]
  intro i
  rw [stdSimplex.face_singleton_compl, Subcomplex.ofSimplex_le_iff]
  by_cases hi : (i : ℕ) ≤ n
  · obtain _ | n := n
    · obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
      have hδ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) ≫
          (join.stdSimplexIso 0 0).inv = join.inr Δ[0] Δ[0] :=
        join.δ_zero_comp_stdSimplexIso_inv
      rw [Subcomplex.preimage_obj, Set.mem_preimage, ← yonedaEquiv_map, ← yonedaEquiv_comp, hδ,
        Subcomplex.mem_unionJoin_iff]
      refine Or.inl fun k y hy ↦ ?_
      induction k using Opposite.rec with | op k
      induction k using SimplexCategory.rec with | _ m
      have h1 : yonedaEquiv (join.objEquiv (yonedaEquiv (join.inr (Δ[0] : SSet.{u}) Δ[0]))).p
          (y 0) = 0 := by
        have hm := (mem_joinFiber_iff _ _ y).1 hy 0
        rwa [stdSimplex.hom_app_apply] at hm
      rw [hobj, Equiv.symm_apply_apply, join.homEquiv_p, join.inr_π,
        stdSimplex.yonedaEquiv_eq_app_id, stdSimplex.const_app_apply] at h1
      exact absurd h1 (by decide)
    · let j : Fin (n + 2) := ⟨i, by omega⟩
      have hδ : (join.stdSimplexIso.{u} n 0).inv ≫
          join.map (stdSimplex.δ j) (𝟙 Δ[0]) =
          SSet.stdSimplex.{u}.map (SimplexCategory.δ i) ≫
            (join.stdSimplexIso (n + 1) 0).inv := by
        rw [Iso.eq_comp_inv]
        have hmap : (join.stdSimplexIso.{u} n 0).inv ≫
            join.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ j))
              (SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌)) ≫
            (join.stdSimplexIso (n + 1) 0).hom =
            SSet.stdSimplex.{u}.map (SimplexCategory.δ i) := by
          apply yonedaEquiv.injective
          refine stdSimplex.ext _ _ fun (k : Fin (n + 2)) ↦
            (join.yonedaEquiv_stdSimplexIso_inv_map_hom
              (SimplexCategory.δ j) (𝟙 ⦋0⦌) k).trans ?_
          rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
          by_cases hk : (k : ℕ) ≤ n
          · rw [dite_eq_left hk]
            apply Fin.ext
            change (j.succAbove ⟨k, by omega⟩ : ℕ) = (i.succAbove k : ℕ)
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, j]
            split_ifs <;> simp
          · rw [dite_eq_right hk]
            apply Fin.ext
            have hkn : (k : ℕ) = n + 1 := by omega
            have hlt : ¬ (k.castSucc < i) := by simp [Fin.lt_def]; omega
            have hid0 : ((𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom ⟨k - (n + 1), by dsimp; omega⟩ : ℕ) = 0 :=
              Nat.lt_one_iff.1 (Fin.isLt _)
            simp only [Fin.val_cast, Fin.val_natAdd, hid0]
            change n + 1 + 1 + 0 = (i.succAbove k : ℕ)
            rw [Fin.succAbove, ite_eq_right hlt, Fin.val_succ, hkn]
        rw [← SSet.stdSimplex.map_id ⦋0⦌, Category.assoc]
        exact hmap
      rw [Subcomplex.preimage_obj, Set.mem_preimage, ← yonedaEquiv_map, ← yonedaEquiv_comp, ← hδ]
      have hfac : (join.stdSimplexIso.{u} n 0).inv ≫
          join.map (stdSimplex.δ j) (𝟙 Δ[0]) =
          ((join.stdSimplexIso n 0).inv ≫ join.map (boundary.ι j) (𝟙 Δ[0])) ≫
            join.map ∂Δ[n + 1].ι (𝟙 Δ[0]) := by
        rw [Category.assoc, ← join.map_comp, boundary.ι_ι, Category.id_comp]
      rw [hfac, yonedaEquiv_comp]
      exact Subcomplex.range_join_map_ι_id_le_unionJoin _ _ _ ⟨_, rfl⟩
  · have hi' : i = Fin.last (n + 0 + 1) := Fin.ext (by simp; omega)
    subst hi'
    have hδ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.last (n + 0 + 1))) ≫
        (join.stdSimplexIso.{u} n 0).inv = join.inl Δ[n] Δ[0] := by
      rw [Iso.comp_inv_eq]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ Eq.trans ?_
        (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (m := 0) k).symm
      rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
      apply Fin.ext
      have hlt : k.castSucc < Fin.last (n + 0 + 1) := Fin.castSucc_lt_last k
      change ((Fin.last (n + 0 + 1)).succAbove k : ℕ) = k
      rw [Fin.succAbove, ite_eq_left hlt, Fin.val_castSucc]
    rw [Subcomplex.preimage_obj, Set.mem_preimage, ← yonedaEquiv_map, ← yonedaEquiv_comp, hδ,
      Subcomplex.mem_unionJoin_iff]
    refine Or.inr fun k y hy ↦ ?_
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ m
    have h1 : yonedaEquiv (join.objEquiv (yonedaEquiv (join.inl (Δ[n] : SSet.{u}) Δ[0]))).p
        (y 0) = 1 := by
      have hm := (mem_joinFiber_iff _ _ y).1 hy 0
      rwa [stdSimplex.hom_app_apply] at hm
    rw [hobj, Equiv.symm_apply_apply, join.homEquiv_p, join.inl_π,
      stdSimplex.yonedaEquiv_eq_app_id, stdSimplex.const_app_apply] at h1
    exact absurd h1 (by decide)

private lemma preimage_unionJoin_boundary_bot_ne_top (n : ℕ) :
    (Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).preimage (join.stdSimplexIso n 0).inv ≠ ⊤ := by
  have hobj {K L : SSet.{u}} {m : ℕ} (s : (join K L) _⦋m⦌) :
      join.objEquiv s = join.homEquiv (yonedaEquiv.symm s) :=
    (join.univ_precomp_yonedaEquiv_symm s).symm.trans (join.homEquiv_apply _).symm
  intro htop
  have hid : yonedaEquiv (𝟙 (Δ[n + 0 + 1] : SSet.{u})) ∈
      ((Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).preimage (join.stdSimplexIso n 0).inv).obj
        (op ⦋n + 0 + 1⦌) := by
    rw [htop]
    trivial
  rw [Subcomplex.preimage_obj, Set.mem_preimage, ← yonedaEquiv_comp, Category.id_comp,
    Subcomplex.mem_unionJoin_iff] at hid
  rcases hid with hA | hB
  · let f : ⦋n⦌ ⟶ ⦋n + 0 + 1⦌ := SimplexCategory.δ (Fin.last (n + 0 + 1))
    have hy : yonedaEquiv (SSet.stdSimplex.{u}.map f) ∈
        (joinFiber (join.objEquiv (yonedaEquiv (join.stdSimplexIso n 0).inv)).p 0).obj
          (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]
      intro t
      rw [stdSimplex.hom_app_apply, hobj, Equiv.symm_apply_apply, join.homEquiv_p,
        join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := n) (m := 0), yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]
      have hlt : (f.toOrderHom t : ℕ) ≤ n := by
        dsimp [f]
        have hlt' : t.castSucc < Fin.last (n + 0 + 1) := Fin.castSucc_lt_last t
        change ((Fin.last (n + 0 + 1)).succAbove t : ℕ) ≤ n
        rw [Fin.succAbove, ite_eq_left hlt', Fin.val_castSucc]
        omega
      exact ite_eq_left hlt
    have hmem := hA (op ⦋n⦌) (yonedaEquiv (SSet.stdSimplex.{u}.map f)) hy
    rw [mem_boundary_iff_notMem_range] at hmem
    obtain ⟨k, hk⟩ := hmem
    apply hk
    refine ⟨k, ?_⟩
    have h_inl : SSet.stdSimplex.{u}.map f ≫ (join.stdSimplexIso.{u} n 0).inv =
        join.inl Δ[n] Δ[0] := by
      rw [Iso.comp_inv_eq]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ Eq.trans ?_
        (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (m := 0) t).symm
      rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
      apply Fin.ext
      dsimp [f]
      have hlt' : t.castSucc < Fin.last (n + 0 + 1) := Fin.castSucc_lt_last t
      change ((Fin.last (n + 0 + 1)).succAbove t : ℕ) = t
      rw [Fin.succAbove, ite_eq_left hlt', Fin.val_castSucc]
    have hl := JoinData.precomp_yonedaEquiv_symm_left_app
      (join.objEquiv (yonedaEquiv (join.stdSimplexIso.{u} n 0).inv))
      (yonedaEquiv (SSet.stdSimplex.{u}.map f)) hy
    rw [Equiv.symm_apply_apply] at hl
    have hl2 : (join.objEquiv (yonedaEquiv (join.stdSimplexIso.{u} n 0).inv)).precomp
        (SSet.stdSimplex.{u}.map f) = join.homEquiv (join.inl Δ[n] Δ[0]) := by
      rw [hobj, ← join.homEquiv_comp, Equiv.symm_apply_apply, h_inl]
    have hy''' : (join.inl Δ[n] Δ[0]).app (op ⦋n⦌) (yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) ∈
        (joinFiber (join.univ Δ[n] Δ[0]).p 0).obj (op ⦋n⦌) := by
      rw [mem_joinFiber_iff]
      intro t
      rw [join.univ_p, ← NatTrans.comp_app_apply, join.inl_π, stdSimplex.const_app_apply]
    have hy_pre : yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) ∈
        (joinFiber ((join.univ Δ[n] Δ[0]).precomp (join.inl Δ[n] Δ[0])).p 0).obj (op ⦋n⦌) := hy'''
    have hy'' : yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) ∈
        (joinFiber (join.homEquiv (join.inl (Δ[n] : SSet.{u}) Δ[0])).p 0).obj (op ⦋n⦌) := by
      rwa [join.homEquiv_apply]
    have hy' : yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) ∈
        (joinFiber ((join.objEquiv (yonedaEquiv (join.stdSimplexIso n 0).inv)).precomp
          (SSet.stdSimplex.{u}.map f)).p 0).obj (op ⦋n⦌) := by
      rwa [hl2]
    rw [← hl hy', JoinData.congr_left_app hl2 (yonedaEquiv (𝟙 Δ[n])) hy' hy'',
      join.homEquiv_inl_left_app (yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) hy'',
      stdSimplex.yonedaEquiv_id_apply]
  · let g : ⦋0⦌ ⟶ ⦋n + 0 + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ (Fin.last (n + 0 + 1))
    have hy : yonedaEquiv (SSet.stdSimplex.{u}.map g) ∈
        (joinFiber (join.objEquiv (yonedaEquiv (join.stdSimplexIso n 0).inv)).p 1).obj
          (op ⦋0⦌) := by
      rw [mem_joinFiber_iff]
      intro t
      rw [stdSimplex.hom_app_apply, hobj, Equiv.symm_apply_apply, join.homEquiv_p,
        join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := n) (m := 0), yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]
      exact ite_eq_right (by dsimp [g]; simp)
    exact hB (op ⦋0⦌) (yonedaEquiv (SSet.stdSimplex.{u}.map g)) hy

private lemma preimage_unionJoin_boundary_bot (n : ℕ) :
    (Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).preimage (join.stdSimplexIso n 0).inv =
      ∂Δ[n + 0 + 1] :=
  (stdSimplex.eq_boundary_iff _).2
    ⟨boundary_le_preimage_unionJoin_boundary_bot n,
      preimage_unionJoin_boundary_bot_ne_top n⟩

/-- A vertex `x` of a simplicial set `X` is terminal if and only if the slice projection
`slice.π (SSet.const x) : X_{/x} ⟶ X` has the right lifting property with respect to all
monomorphisms. -/
theorem isTerminalVertex_iff_rlp_π {X : SSet.{u}} (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔ (monomorphisms SSet.{u}).rlp (slice.π (SSet.const x : Δ[0] ⟶ X)) := by
  have hrlp : (monomorphisms SSet.{u}).rlp (slice.π (SSet.const x : Δ[0] ⟶ X)) ↔
      modelCategoryQuillen.I.rlp (slice.π (SSet.const x : Δ[0] ⟶ X)) := by
    rw [rlp_monomorphisms]
  rw [hrlp, isTerminalVertex_iff]
  let p : Δ[0] ⟶ X := SSet.const x
  have hinr_eq (n : ℕ) : join.inr Δ[n] Δ[0] ≫ (join.stdSimplexIso.{u} n 0).hom =
      SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫
        SSet.stdSimplex.{u}.map (SimplexCategory.δ 0) := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦
      (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) t).trans ?_
    fin_cases t
    rw [← SSet.stdSimplex.map_comp, yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]
    apply Fin.ext
    change n + 1 = ((0 : Fin (n + 2)).succAbove (Fin.last n) : ℕ)
    rw [Fin.succAbove_zero, Fin.val_succ, Fin.val_last]
  constructor
  · intro hx _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    let E := join.stdSimplexIso.{u} n 0
    let U := Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    let I := Subcomplex.isoOfPreimageEq E (preimage_unionJoin_boundary_bot n)
    have hpush := Subcomplex.unionJoin.isPushout (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have hiso_inl : IsIso (join.inl (Δ[n] : SSet.{u}) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) :=
      join.isIso_inl (by rintro ⟨z⟩; exact z.2)
    let b' : join Δ[n] (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ⟶ X :=
      inv (join.inl Δ[n] (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) ≫ b
    have hw : join.map (𝟙 (∂Δ[n] : SSet.{u})) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫
        (slice.homEquiv a).1 = join.map ∂Δ[n].ι (𝟙 _) ≫ b' := by
      have := join.isIso_inl (K := (∂Δ[n] : SSet.{u}))
        (L := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) (by rintro ⟨z⟩; exact z.2)
      rw [← cancel_epi (join.inl (∂Δ[n] : SSet.{u}) (⊥ : (Δ[0] : SSet.{u}).Subcomplex)),
        join.inl_map_assoc, Category.id_comp, ← slice.comp_π, sq.w,
        join.inl_map_assoc, IsIso.hom_inv_id_assoc]
    let u : (U : SSet.{u}) ⟶ X := hpush.desc (slice.homEquiv a).1 b' hw
    let σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X := I.inv ≫ u
    have hsub : join.inr (∂Δ[n] : SSet.{u}) Δ[0] ≫ Subcomplex.unionJoin.ι₁ _ _ ≫ I.hom =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0 := by
      rw [← cancel_mono ∂Δ[n + 1].ι, Category.assoc, Category.assoc,
        Subcomplex.isoOfPreimageEq_hom_ι E (preimage_unionJoin_boundary_bot n),
        Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp,
        Category.assoc, boundary.ι_ι]
      exact hinr_eq n
    have hlast : X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ₀)) = x := by
      rw [yonedaEquiv_naturality, ← Category.assoc, ← hsub]
      dsimp [σ₀, u]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, IsPushout.inl_desc,
        (slice.homEquiv a).2]
      exact yonedaEquiv_const x
    obtain ⟨σ, hσ⟩ := hx σ₀ hlast
    have hlift_u : U.ι ≫ (E.hom ≫ σ) = u := by
      rw [← cancel_epi I.inv, ← Category.assoc,
        Subcomplex.isoOfPreimageEq_inv_ι E (preimage_unionJoin_boundary_bot n),
        Category.assoc, E.inv_hom_id_assoc, ← hσ]
    have h_inr : join.inr Δ[n] Δ[0] ≫ E.hom ≫ σ = p := by
      calc join.inr Δ[n] Δ[0] ≫ E.hom ≫ σ
          = join.inr (∂Δ[n] : SSet.{u}) Δ[0] ≫ Subcomplex.unionJoin.ι₁ _ _ ≫
              U.ι ≫ (E.hom ≫ σ) := by
            rw [Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp]
        _ = p := by rw [hlift_u, IsPushout.inl_desc, (slice.homEquiv a).2]
    refine ⟨⟨{ l := slice.homEquiv.symm ⟨E.hom ≫ σ, h_inr⟩
               fac_left := slice.hom_ext ?_
               fac_right := ?_ }⟩⟩
    · rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Subcomplex.unionJoin.ι₁_ι_assoc,
        hlift_u, IsPushout.inl_desc]
    · rw [slice.comp_π, Equiv.apply_symm_apply]
      have h2 : join.inl Δ[n] Δ[0] =
          join.inl Δ[n] (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≫
            Subcomplex.unionJoin.ι₂ _ _ ≫ U.ι := by
        rw [Subcomplex.unionJoin.ι₂_ι, join.inl_map, Category.id_comp]
      rw [h2, Category.assoc, Category.assoc, hlift_u, IsPushout.inr_desc]
      dsimp [b']
      rw [IsIso.hom_inv_id_assoc]
  · intro hrlp n σ₀ hlast
    let E := join.stdSimplexIso.{u} n 0
    let U := Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    let I := Subcomplex.isoOfPreimageEq E (preimage_unionJoin_boundary_bot n)
    let u : (U : SSet.{u}) ⟶ X := I.hom ≫ σ₀
    have hsub : join.inr (∂Δ[n] : SSet.{u}) Δ[0] ≫ Subcomplex.unionJoin.ι₁ _ _ ≫ I.hom =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0 := by
      rw [← cancel_mono ∂Δ[n + 1].ι, Category.assoc, Category.assoc,
        Subcomplex.isoOfPreimageEq_hom_ι E (preimage_unionJoin_boundary_bot n),
        Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp,
        Category.assoc, boundary.ι_ι]
      exact hinr_eq n
    have ha_p : join.inr (∂Δ[n] : SSet.{u}) Δ[0] ≫ Subcomplex.unionJoin.ι₁ _ _ ≫ u = p := by
      dsimp [u]
      rw [reassoc_of% hsub]
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, hlast, yonedaEquiv_const]
    let a : (∂Δ[n] : SSet.{u}) ⟶ slice p :=
      slice.homEquiv.symm ⟨Subcomplex.unionJoin.ι₁ _ _ ≫ u, ha_p⟩
    let b : Δ[n] ⟶ X :=
      join.inl Δ[n] (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≫ Subcomplex.unionJoin.ι₂ _ _ ≫ u
    have hpush := Subcomplex.unionJoin.isPushout (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    have sq : CommSq a ∂Δ[n].ι (slice.π p) b := ⟨by
      dsimp [a, b]
      rw [slice.comp_π, Equiv.apply_symm_apply,
        ← join.inl_map_assoc ∂Δ[n].ι (𝟙 ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})),
        ← hpush.w_assoc, join.inl_map_assoc, Category.id_comp]⟩
    have := hrlp _ ⟨n⟩
    let τ : join Δ[n] Δ[0] ⟶ X := (slice.homEquiv sq.lift).1
    refine ⟨E.inv ≫ τ, ?_⟩
    rw [← Subcomplex.isoOfPreimageEq_inv_ι_assoc E (preimage_unionJoin_boundary_bot n)]
    suffices hU : U.ι ≫ τ = u by
      rw [hU]
      dsimp [u]
      rw [I.inv_hom_id_assoc]
    refine hpush.hom_ext ?_ ?_
    · have h1 := congrArg (fun F ↦ (slice.homEquiv F).1) sq.fac_left
      rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h1
      rwa [Subcomplex.unionJoin.ι₁_ι_assoc]
    · have hiso_inl := join.isIso_inl (K := (Δ[n] : SSet.{u}))
        (L := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) (by rintro ⟨z⟩; exact z.2)
      rw [← cancel_epi (join.inl Δ[n] (⊥ : (Δ[0] : SSet.{u}).Subcomplex)),
        Subcomplex.unionJoin.ι₂_ι_assoc, join.inl_map_assoc, Category.id_comp,
        ← slice.comp_π, sq.fac_right]

/-- Dually, a vertex `x` of a simplicial set `X` is initial if and only if the coslice projection
`coslice.π (SSet.const x) : X_{x/} ⟶ X` has the right lifting property with respect to all
monomorphisms. -/
theorem isInitialVertex_iff_rlp_π {X : SSet.{u}} (x : X _⦋0⦌) :
    X.IsInitialVertex x ↔
      (monomorphisms SSet.{u}).rlp (coslice.π (SSet.const x : Δ[0] ⟶ X)) := by
  rw [isInitialVertex_iff_isTerminalVertex_op, isTerminalVertex_iff_rlp_π,
    ← opFunctor.rlp_monomorphisms_map_iff (coslice.π (SSet.const x : Δ[0] ⟶ X))]
  let p : Δ[0] ⟶ X := SSet.const x
  have hp : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map p ≫ 𝟙 X.op =
      SSet.const (X.opObjEquiv.symm x) := by
    rw [Category.comp_id]
    have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv =
        yonedaEquiv.symm (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply opObjEquiv.injective
      exact stdSimplex.ext _ _ fun t ↦ Fin.eq_zero _
    rw [h0, yonedaEquiv_symm_comp, ← yonedaEquiv_symm_zero (X.opObjEquiv.symm x)]
    congr 1
    simp [p, opFunctor_map, const_app]
  let e_top : opFunctor.obj (coslice p) ≅ slice (SSet.const (X.opObjEquiv.symm x)) :=
    asIso (coslice.opCosliceToSlice p) ≪≫
      slice.mapIso (stdSimplex.opIso ⦋0⦌).symm (Iso.refl X.op) hp
  have hcomm : e_top.inv ≫ opFunctor.map (coslice.π p) =
      slice.π (SSet.const (X.opObjEquiv.symm x)) ≫ (Iso.refl X.op).hom := by
    rw [Iso.inv_comp_eq]
    dsimp [e_top]
    rw [slice.mapIso_hom, Category.comp_id, Category.assoc, slice.map_π, Iso.refl_hom,
      Category.comp_id, coslice.opCosliceToSlice_π]
  exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk e_top.symm (Iso.refl X.op) hcomm)

/-- For a diagram `p : K ⟶ X`, a cone `c : (slice p) _⦋0⦌` is a limit cone if and only if the
iterated slice projection `slice.π (SSet.const c) : (X_{/p})_{/c} ⟶ X_{/p}` has the right lifting
property with respect to all monomorphisms. -/
theorem slice.isLimit_iff_rlp_π {K X : SSet.{u}} {p : K ⟶ X} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔
      (monomorphisms SSet.{u}).rlp (slice.π (SSet.const c : Δ[0] ⟶ slice p)) :=
  (slice.isLimit_iff c).trans (isTerminalVertex_iff_rlp_π c)

/-- For a diagram `p : K ⟶ X`, a cocone `c : (coslice p) _⦋0⦌` is a colimit cocone if and only if
the iterated coslice projection `coslice.π (SSet.const c) : (X_{p/})_{c/} ⟶ X_{p/}` has the right
lifting property with respect to all monomorphisms. -/
theorem coslice.isColimit_iff_rlp_π {K X : SSet.{u}} {p : K ⟶ X} (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit p c ↔
      (monomorphisms SSet.{u}).rlp (coslice.π (SSet.const c : Δ[0] ⟶ coslice p)) :=
  (coslice.isColimit_iff c).trans (isInitialVertex_iff_rlp_π c)

private def hornOneIso (i : Fin 2) : (Λ[1, i] : SSet.{u}) ≅ Δ[0] where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := Subcomplex.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (by
    rintro ⟨k⟩ _ ⟨y, rfl⟩
    induction k using SimplexCategory.rec with | _ m
    rw [mem_horn_iff_notMem_range]
    refine ⟨i.rev, by fin_cases i <;> decide, ?_⟩
    rintro ⟨t, ht⟩
    have hconst : (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i) : Δ[0] ⟶ Δ[1]).app _ y t = i := rfl
    rw [hconst] at ht
    fin_cases i <;> exact absurd ht (by decide))
  hom_inv_id := by
    rw [← cancel_mono Λ[1, i].ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      horn_one_ι_eq_const, comp_const]
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

private lemma rlp_slice_map_δ_one {C : SSet.{u}} [Quasicategory C] {x x' : C _⦋0⦌}
    (e : C.Edge x x') :
    (monomorphisms SSet.{u}).rlp
      (slice.map (p := yonedaEquiv.symm e.edge) (q := SSet.const x) (stdSimplex.δ 1) (𝟙 C)
        (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
          yonedaEquiv_symm_zero])) := by
  let σe : Δ[1] ⟶ C := yonedaEquiv.symm e.edge
  let i₁ : Δ[0] ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hi₁ : i₁ ≫ σe = SSet.const x := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]
  have hι₀ : (hornOneIso 0).inv ≫ Λ[1, 0].ι = i₁ := by
    rw [horn_one_ι_eq_const, comp_const]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    rfl
  have hiso₁ : slice.map i₁ (𝟙 C) (by rw [Category.comp_id, hi₁]) =
      slice.map (q := Λ[1, 0].ι ≫ σe) Λ[1, 0].ι (𝟙 C) (by simp) ≫
        (slice.mapIso (hornOneIso 0).symm (Iso.refl C)
          (by dsimp; rw [Category.comp_id, ← Category.assoc, hι₀, hi₁])).hom := by
    rw [slice.mapIso_hom, slice.map_comp]
    exact slice.hom_ext (by simp [hι₀])
  rw [hiso₁]
  refine (monomorphisms SSet.{u}).rlp.comp_mem _ _ (fun _ _ j hj ↦ ?_) (rlp_of_isIso _ _)
  have : Mono j := hj
  exact slice.hasLiftingProperty_map_horn_ι (i := (0 : Fin 2)) (by decide) σe j

private lemma rlp_slice_map_δ_zero_of_isEquivalence {C : SSet.{u}} [Quasicategory C]
    {x x' : C _⦋0⦌} (e : C.Edge x x') (he : e.IsEquivalence) :
    (monomorphisms SSet.{u}).rlp
      (slice.map (p := yonedaEquiv.symm e.edge) (q := SSet.const x') (stdSimplex.δ 0) (𝟙 C)
        (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
          yonedaEquiv_symm_zero])) := by
  let σe : Δ[1] ⟶ C := yonedaEquiv.symm e.edge
  let i₀ : Δ[0] ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have hi₀ : i₀ ≫ σe = SSet.const x' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]
  have hι₁ : (hornOneIso 1).inv ≫ Λ[1, 1].ι = i₀ := by
    rw [horn_one_ι_eq_const, comp_const]
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    rfl
  have hiso₀ : slice.map i₀ (𝟙 C) (by rw [Category.comp_id, hi₀]) =
      slice.map (q := Λ[1, 1].ι ≫ σe) Λ[1, 1].ι (𝟙 C) (by simp) ≫
        (slice.mapIso (hornOneIso 1).symm (Iso.refl C)
          (by dsimp; rw [Category.comp_id, ← Category.assoc, hι₁, hi₀])).hom := by
    rw [slice.mapIso_hom, slice.map_comp]
    exact slice.hom_ext (by simp [hι₁])
  rw [hiso₀]
  refine (monomorphisms SSet.{u}).rlp.comp_mem _ _ ?_ (rlp_of_isIso _ _)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let E := join.stdSimplexIso.{u} n 1
  let U := Subcomplex.unionJoin (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hfin : Fin.cast (by omega) (Fin.natAdd (n + 1) (1 : Fin 2)) = Fin.last (n + 1 + 1) := by
    apply Fin.ext
    simp
  have hU : U.preimage E.inv = Λ[n + 1 + 1, Fin.last (n + 1 + 1)] :=
    (join.preimage_unionJoin_boundary_horn n one_ne_zero (1 : Fin 2)).trans
      (congrArg (horn (n + 1 + 1)) hfin)
  let I := Subcomplex.isoOfPreimageEq E hU
  have hw : join.map ∂Δ[n].ι (𝟙 _) ≫ (slice.homEquiv b).1 =
      join.map (𝟙 _) Λ[1, 1].ι ≫ (slice.homEquiv a).1 := by
    simpa using (congrArg (fun F ↦ (slice.homEquiv F).1) sq.w).symm
  have hpush := Subcomplex.unionJoin.isPushout ∂Δ[n] Λ[1, 1]
  let u : (U : SSet.{u}) ⟶ C := hpush.desc (slice.homEquiv a).1 (slice.homEquiv b).1 hw.symm
  let σ₀ : (Λ[n + 1 + 1, Fin.last (n + 1 + 1)] : SSet.{u}) ⟶ C := I.inv ≫ u
  have he_last : (Edge.mk' (σ₀.app _ (horn.edge (n + 1 + 1) (Fin.last (n + 1 + 1))
      (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 1 + 1))
      (Fin.le_last _) (by simp)))).IsEquivalence := by
    have hedge : yonedaEquiv (join.inr (∂Δ[n] : SSet.{u}) Δ[1] ≫
        Subcomplex.unionJoin.ι₁ ∂Δ[n] Λ[1, 1] ≫ I.hom) =
        horn.edge (n + 1 + 1) (Fin.last (n + 1 + 1)) (Fin.castSucc (Fin.last (n + 1)))
          (Fin.last (n + 1 + 1)) (Fin.le_last _) (by simp) := by
      refine injective_of_mono (Subcomplex.ι.{u} Λ[n + 1 + 1, Fin.last (n + 1 + 1)] |>.app _) ?_
      rw [← yonedaEquiv_comp]
      have hcomp : (join.inr (∂Δ[n] : SSet.{u}) Δ[1] ≫
          Subcomplex.unionJoin.ι₁ ∂Δ[n] Λ[1, 1] ≫ I.hom) ≫
          Λ[n + 1 + 1, Fin.last (n + 1 + 1)].ι =
          join.inr Δ[n] Δ[1] ≫ E.hom := by
        rw [Category.assoc, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι E hU,
          Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp]
      rw [hcomp]
      refine stdSimplex.ext _ _ fun t ↦
        (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) t).trans ?_
      fin_cases t <;> apply Fin.ext <;> simp
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := e) ?_).2 he
    rw [Edge.mk'_edge, ← hedge]
    change σ₀.app _ (yonedaEquiv _) = e.edge
    rw [← yonedaEquiv_comp]
    dsimp [σ₀, u]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, IsPushout.inl_desc,
      (slice.homEquiv a).2]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling_last (n := n) σ₀ he_last
  have hlift_u : U.ι ≫ (E.hom ≫ σ) = u := by
    rw [← cancel_epi I.inv, ← Category.assoc, Subcomplex.isoOfPreimageEq_inv_ι E hU,
      Category.assoc, E.inv_hom_id_assoc, ← hσ]
  have h₁ : join.map ∂Δ[n].ι (𝟙 _) ≫ (E.hom ≫ σ) = (slice.homEquiv a).1 := by
    rw [← Subcomplex.unionJoin.ι₁_ι_assoc, hlift_u, IsPushout.inl_desc]
  have h₂ : join.map (𝟙 _) Λ[1, 1].ι ≫ (E.hom ≫ σ) = (slice.homEquiv b).1 := by
    rw [← Subcomplex.unionJoin.ι₂_ι_assoc, hlift_u, IsPushout.inr_desc]
  have hinr : join.inr Δ[n] Δ[1] ≫ (E.hom ≫ σ) = σe := by
    calc join.inr Δ[n] Δ[1] ≫ (E.hom ≫ σ)
        = join.inr (∂Δ[n] : SSet.{u}) Δ[1] ≫ join.map ∂Δ[n].ι (𝟙 Δ[1]) ≫ (E.hom ≫ σ) := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = σe := by rw [h₁, (slice.homEquiv a).2]
  exact ⟨⟨{ l := slice.homEquiv.symm ⟨E.hom ≫ σ, hinr⟩
            fac_left := slice.hom_ext (by
              rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, h₁])
            fac_right := slice.hom_ext (by
              rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, h₂]) }⟩⟩

/-- In a quasicategory `C`, the predicate `C.IsTerminalVertex` on vertices is replete: if
`e : C.Edge x x'` is an equivalence and `x` is terminal, then `x'` is terminal. -/
theorem isReplete_isTerminalVertex (C : SSet.{u}) [Quasicategory C] :
    C.IsReplete C.IsTerminalVertex := by
  rw [isReplete_iff]
  intro x x' e he hx
  let σe : Δ[1] ⟶ C := yonedaEquiv.symm e.edge
  let r₁ : slice σe ⟶ slice (SSet.const x) :=
    slice.map (stdSimplex.δ 1) (𝟙 C)
      (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        yonedaEquiv_symm_zero])
  let r₀ : slice σe ⟶ slice (SSet.const x') :=
    slice.map (stdSimplex.δ 0) (𝟙 C)
      (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        yonedaEquiv_symm_zero])
  have hrlp_r₁ : (monomorphisms SSet.{u}).rlp r₁ := rlp_slice_map_δ_one e
  have hrlp_r₀ : (monomorphisms SSet.{u}).rlp r₀ := rlp_slice_map_δ_zero_of_isEquivalence e he
  rw [isTerminalVertex_iff_rlp_π] at hx ⊢
  have hπ₁ : r₁ ≫ slice.π (SSet.const x) = slice.π σe := by
    dsimp [r₁]
    rw [slice.map_π, Category.comp_id]
  have hπ₀ : r₀ ≫ slice.π (SSet.const x') = slice.π σe := by
    dsimp [r₀]
    rw [slice.map_π, Category.comp_id]
  have hrlp_σe : (monomorphisms SSet.{u}).rlp (slice.π σe) := by
    rw [← hπ₁]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlp_r₁ hx
  have := isSplitEpi_of_rlp_monomorphisms hrlp_r₀
  let ret : CategoryTheory.RetractArrow (slice.π (SSet.const x')) (slice.π σe) :=
    { i := CategoryTheory.Arrow.homMk (section_ r₀) (𝟙 C) (by
        dsimp
        rw [Category.comp_id, ← hπ₀, ← Category.assoc, IsSplitEpi.id, Category.id_comp])
      r := CategoryTheory.Arrow.homMk r₀ (𝟙 C) (by
        dsimp
        rw [Category.comp_id, hπ₀])
      retract := CategoryTheory.Arrow.hom_ext _ _ (IsSplitEpi.id r₀) (Category.id_comp _) }
  exact (monomorphisms SSet.{u}).rlp.of_retract ret hrlp_σe

/-- In a quasicategory `C`, terminal vertices are invariant under equivalences: if
`e : C.Edge x x'` is an equivalence, then `x` is terminal if and only if `x'` is terminal. -/
theorem isTerminalVertex_iff_of_isEquivalence {C : SSet.{u}} [Quasicategory C] {x x' : C _⦋0⦌}
    (e : C.Edge x x') (he : e.IsEquivalence) :
    C.IsTerminalVertex x ↔ C.IsTerminalVertex x' :=
  (isReplete_isTerminalVertex C).iff_of_isEquivalence e he

/-- In a quasicategory `C`, the predicate `C.IsInitialVertex` on vertices is replete: if
`e : C.Edge x x'` is an equivalence and `x` is initial, then `x'` is initial. -/
theorem isReplete_isInitialVertex (C : SSet.{u}) [Quasicategory C] :
    C.IsReplete C.IsInitialVertex := by
  have : Quasicategory C.op := (quasicategory_op_iff C).2 inferInstance
  rw [isReplete_iff]
  intro x x' e he hx
  rw [isInitialVertex_iff_isTerminalVertex_op] at hx ⊢
  exact (isReplete_isTerminalVertex C.op).iff_of_isEquivalence (Edge.opEquiv e)
    ((Edge.isEquivalence_opEquiv_iff e).2 he) |>.2 hx

/-- In a quasicategory `C`, initial vertices are invariant under equivalences: if
`e : C.Edge x x'` is an equivalence, then `x` is initial if and only if `x'` is initial. -/
theorem isInitialVertex_iff_of_isEquivalence {C : SSet.{u}} [Quasicategory C] {x x' : C _⦋0⦌}
    (e : C.Edge x x') (he : e.IsEquivalence) :
    C.IsInitialVertex x ↔ C.IsInitialVertex x' :=
  (isReplete_isInitialVertex C).iff_of_isEquivalence e he

/-- For a diagram `p : K ⟶ C` in a quasicategory `C`, the limit-cone predicate `slice.IsLimit p` on
vertices of `C_{/p}` is replete in `C_{/p}`. -/
theorem slice.isReplete_isLimit {K C : SSet.{u}} [Quasicategory C] (p : K ⟶ C) :
    (slice p).IsReplete (slice.IsLimit p) := by
  have h : slice.IsLimit p = (slice p).IsTerminalVertex :=
    funext fun c ↦ propext (slice.isLimit_iff c)
  rw [h]
  exact isReplete_isTerminalVertex (slice p)

/-- For a diagram `p : K ⟶ C` in a quasicategory `C`, limit cones over `p` are invariant under
equivalences in `C_{/p}`. -/
theorem slice.isLimit_iff_of_isEquivalence {K C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}
    {c c' : (slice p) _⦋0⦌} (e : (slice p).Edge c c') (he : e.IsEquivalence) :
    slice.IsLimit p c ↔ slice.IsLimit p c' :=
  (slice.isReplete_isLimit p).iff_of_isEquivalence e he

/-- For a diagram `p : K ⟶ C` in a quasicategory `C`, the colimit-cocone predicate
`coslice.IsColimit p` on vertices of `C_{p/}` is replete in `C_{p/}`. -/
theorem coslice.isReplete_isColimit {K C : SSet.{u}} [Quasicategory C] (p : K ⟶ C) :
    (coslice p).IsReplete (coslice.IsColimit p) := by
  have h : coslice.IsColimit p = (coslice p).IsInitialVertex :=
    funext fun c ↦ propext (coslice.isColimit_iff c)
  rw [h]
  exact isReplete_isInitialVertex (coslice p)

/-- For a diagram `p : K ⟶ C` in a quasicategory `C`, colimit cocones under `p` are invariant under
equivalences in `C_{p/}`. -/
theorem coslice.isColimit_iff_of_isEquivalence {K C : SSet.{u}} [Quasicategory C] {p : K ⟶ C}
    {c c' : (coslice p) _⦋0⦌} (e : (coslice p).Edge c c') (he : e.IsEquivalence) :
    coslice.IsColimit p c ↔ coslice.IsColimit p c' :=
  (coslice.isReplete_isColimit p).iff_of_isEquivalence e he

/-- Every terminal vertex `x` of a quasicategory `C` represents a terminal object
`HomotopyCategory.mk x` in the homotopy category `C.HomotopyCategory`. -/
noncomputable def IsTerminalVertex.isTerminalHomotopyCategory {C : SSet.{u}} [Quasicategory C]
    {x : C _⦋0⦌} (hx : C.IsTerminalVertex x) :
    Limits.IsTerminal (HomotopyCategory.mk x) := by
  let C₂ := (truncation 2).obj C
  have hterm₂ : Limits.IsTerminal (Truncated.HomotopyCategory₂.mk (X := C₂) x) :=
    Limits.IsTerminal.ofUniqueHom
      (fun y ↦ Truncated.HomotopyCategory₂.homMk (hx.nonempty_edge y.1).some.toTruncated)
      (fun y f ↦ by
        obtain ⟨e₁, rfl⟩ := Truncated.HomotopyCategory₂.homMk_surjective f
        let e₂ := (hx.nonempty_edge y.1).some
        obtain ⟨c⟩ := hx.nonempty_compStruct (Edge.id y.1) (Edge.ofTruncated e₁) e₂
        have hfac := c.toTruncated.homotopyCategory₂_fac
        rw [Edge.toTruncated_id, Truncated.HomotopyCategory₂.homMk_id, Category.id_comp] at hfac
        exact hfac)
  exact Limits.IsTerminal.ofIso
    (hterm₂.isTerminalObj (Truncated.HomotopyCategory₂.toHomotopyCategory C₂))
    (eqToIso ((Truncated.HomotopyCategory₂.toHomotopyCategory_obj_mk C₂ x).trans rfl))

/-- Propositional form of `SSet.IsTerminalVertex.isTerminalHomotopyCategory`: a terminal vertex `x`
of a quasicategory `C` represents a terminal object in `C.HomotopyCategory`. -/
theorem IsTerminalVertex.nonempty_isTerminal_homotopyCategory {C : SSet.{u}} [Quasicategory C]
    {x : C _⦋0⦌} (hx : C.IsTerminalVertex x) :
    Nonempty (Limits.IsTerminal (HomotopyCategory.mk x)) :=
  ⟨hx.isTerminalHomotopyCategory⟩

/-- Every initial vertex `x` of a quasicategory `C` represents an initial object
`HomotopyCategory.mk x` in the homotopy category `C.HomotopyCategory`. -/
noncomputable def IsInitialVertex.isInitialHomotopyCategory {C : SSet.{u}} [Quasicategory C]
    {x : C _⦋0⦌} (hx : C.IsInitialVertex x) :
    Limits.IsInitial (HomotopyCategory.mk x) := by
  let C₂ := (truncation 2).obj C
  have hinit₂ : Limits.IsInitial (Truncated.HomotopyCategory₂.mk (X := C₂) x) :=
    Limits.IsInitial.ofUniqueHom
      (fun y ↦ Truncated.HomotopyCategory₂.homMk (hx.nonempty_edge y.1).some.toTruncated)
      (fun y f ↦ by
        obtain ⟨e₁, rfl⟩ := Truncated.HomotopyCategory₂.homMk_surjective f
        let e₂ := (hx.nonempty_edge y.1).some
        obtain ⟨c⟩ := hx.nonempty_compStruct (Edge.ofTruncated e₁) (Edge.id y.1) e₂
        have hfac := c.toTruncated.homotopyCategory₂_fac
        rw [Edge.toTruncated_id, Truncated.HomotopyCategory₂.homMk_id, Category.comp_id] at hfac
        exact hfac)
  exact Limits.IsInitial.ofIso
    (hinit₂.isInitialObj (Truncated.HomotopyCategory₂.toHomotopyCategory C₂))
    (eqToIso ((Truncated.HomotopyCategory₂.toHomotopyCategory_obj_mk C₂ x).trans rfl))

/-- Propositional form of `SSet.IsInitialVertex.isInitialHomotopyCategory`: an initial vertex `x`
of a quasicategory `C` represents an initial object in `C.HomotopyCategory`. -/
theorem IsInitialVertex.nonempty_isInitial_homotopyCategory {C : SSet.{u}} [Quasicategory C]
    {x : C _⦋0⦌} (hx : C.IsInitialVertex x) :
    Nonempty (Limits.IsInitial (HomotopyCategory.mk x)) :=
  ⟨hx.isInitialHomotopyCategory⟩

/-- Positive and negative witnesses on the nontrivial quasicategory `Δ[1]`: vertex `1` is terminal
(so `slice.π (const 1)` has the right lifting property against all monomorphisms) and vertex `0` is
initial (so `coslice.π (const 0)` has the right lifting property against all monomorphisms), whereas
vertex `0` is not terminal (so `slice.π (const 0)` does not have the right lifting property against
all monomorphisms). -/
theorem stdSimplex.rlp_π_const_one_and_not_rlp_π_const_zero :
    let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧
      (monomorphisms SSet.{u}).rlp (slice.π (SSet.const v₁ : Δ[0] ⟶ Δ[1])) ∧
      (monomorphisms SSet.{u}).rlp (coslice.π (SSet.const v₀ : Δ[0] ⟶ Δ[1])) ∧
      ¬ (monomorphisms SSet.{u}).rlp (slice.π (SSet.const v₀ : Δ[0] ⟶ Δ[1])) := by
  intro v₀ v₁
  have hnt : Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) :=
    ⟨v₀, v₁, fun h ↦ zero_ne_one (stdSimplex.obj₀Equiv.symm.injective h)⟩
  have hv₁ : (Δ[1] : SSet.{u}).IsTerminalVertex v₁ := stdSimplex.isTerminalVertex_last 1
  have hv₀_init : (Δ[1] : SSet.{u}).IsInitialVertex v₀ := stdSimplex.isInitialVertex_zero 1
  refine ⟨hnt, (isTerminalVertex_iff_rlp_π v₁).1 hv₁, (isInitialVertex_iff_rlp_π v₀).1 hv₀_init,
    fun h ↦ ?_⟩
  have hv₀_term : (Δ[1] : SSet.{u}).IsTerminalVertex v₀ := (isTerminalVertex_iff_rlp_π v₀).2 h
  obtain ⟨e⟩ := hv₀_term.nonempty_edge v₁
  have h0 : (e.edge 0 : ℕ) = 1 := congrArg (fun x ↦ (stdSimplex.obj₀Equiv x : ℕ)) e.src_eq
  have h1 : (e.edge 1 : ℕ) = 0 := congrArg (fun x ↦ (stdSimplex.obj₀Equiv x : ℕ)) e.tgt_eq
  have hle : (e.edge 0 : ℕ) ≤ (e.edge 1 : ℕ) :=
    (stdSimplex.objEquiv e.edge).toOrderHom.monotone (by decide)
  omega

end SSet
