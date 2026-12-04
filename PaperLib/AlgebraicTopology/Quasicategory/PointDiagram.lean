module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit

import PaperLib.AlgebraicTopology.Quasicategory.Limit

/-!
# Point Diagrams in Quasicategories

For an arbitrary simplicial set `C` and vertex `x : C _⦋0⦌`, this module constructs explicit
equivalences identifying the cones `(slice (SSet.const x)) _⦋0⦌` over the point diagram
`SSet.const x : Δ[0] ⟶ C` with `{e : C _⦋1⦌ // C.δ 0 e = x}` and `(y : C _⦋0⦌) × C.Edge y x`, and
dually identifying the cocones `(coslice (SSet.const x)) _⦋0⦌` with `{e : C _⦋1⦌ // C.δ 1 e = x}`
and `(y : C _⦋0⦌) × C.Edge x y`. When `C` is a quasicategory, a cone (respectively, cocone) over
`SSet.const x` is a limit cone (respectively, colimit cocone) if and only if its structural edge is
an equivalence in `C`; in particular, the identity cone `slice.idCone x` and identity cocone
`coslice.idCocone x` (`s₀(x)`) are a limit cone and colimit cocone.

## Main declarations

- `SSet.slice.constObj₀SubtypeEquiv`, `SSet.slice.constObj₀Equiv`, `SSet.slice.idCone`,
  `SSet.slice.isLimit_const_iff`, `SSet.slice.isLimit_idCone`: vertex equivalences and limit-cone
  characterization for point diagrams `SSet.const x : Δ[0] ⟶ C`.
- `SSet.coslice.constObj₀SubtypeEquiv`, `SSet.coslice.constObj₀Equiv`, `SSet.coslice.idCocone`,
  `SSet.coslice.isColimit_const_iff`, `SSet.coslice.isColimit_idCocone`: vertex equivalences and
  colimit-cocone characterization for point diagrams `SSet.const x : Δ[0] ⟶ C`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

section PointDiagrams

private lemma preimage_range_join_map_boundary_id_zero (n : ℕ) :
    (Subcomplex.range (join.map (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (𝟙 Δ[0]))).preimage
        (join.stdSimplexIso (n + 1) 0).inv =
      Λ[n + 2, Fin.last (n + 2)] := by
  have hobj {K L : SSet.{u}} {m : ℕ} (s : (join K L) _⦋m⦌) :
      join.objEquiv s = join.homEquiv (yonedaEquiv.symm s) :=
    (join.univ_precomp_yonedaEquiv_symm s).symm.trans (join.homEquiv_apply _).symm
  ext ⟨k⟩ x; induction k using SimplexCategory.rec with | _ d =>
  rw [Subcomplex.preimage_obj, Set.mem_preimage, join.mem_range_map_ι_id_iff,
    mem_horn_iff_notMem_range]
  set s := (join.stdSimplexIso (n + 1) 0).inv.app (op ⦋d⦌) x
  have hs_symm : yonedaEquiv.symm s = yonedaEquiv.symm x ≫ (join.stdSimplexIso (n + 1) 0).inv :=
    (yonedaEquiv_symm_comp x _).symm
  have hs_p (t : Fin (d + 1)) :
      yonedaEquiv (join.objEquiv s).p t = if (x t : ℕ) ≤ n + 1 then 0 else 1 := by
    rw [hobj, hs_symm, join.homEquiv_comp, JoinData.yonedaEquiv_precomp_p_apply,
      Equiv.apply_symm_apply, join.homEquiv_p]
    exact join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := n + 1) (m := 0) (x t)
  have hs_left {a : ℕ} (y : Δ[d] _⦋a⦌) (hy : y ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋a⦌))
      (u : Fin (a + 1)) :
      (((join.objEquiv s).left.app (op ⦋a⦌) ⟨y, hy⟩ u) : ℕ) = (x (y u) : ℕ) := by
    let t := y u
    have hpt : yonedaEquiv (join.objEquiv s).p t = 0 :=
      (stdSimplex.hom_app_apply _ y u).symm.trans ((mem_joinFiber_iff _ _ y).1 hy u)
    have hxt : (x t : ℕ) ≤ n + 1 := by
      by_contra h'; rw [hs_p t, ite_eq_right h'] at hpt; exact absurd hpt (by decide)
    let vt : Fin (n + 2) := ⟨(x t : ℕ), Nat.lt_succ_of_le hxt⟩
    have h_vt : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t) ≫ yonedaEquiv.symm s =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt) ≫
          join.inl Δ[n + 1] Δ[0] := by
      rw [← cancel_mono (join.stdSimplexIso (n + 1) 0).hom, Category.assoc, hs_symm,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun z ↦ ?_; fin_cases z
      rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, stdSimplex.obj_map_apply,
        yonedaEquiv_comp, stdSimplex.hom_app_apply, yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]
      exact Eq.trans (Fin.ext rfl)
        (join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := n + 1) (m := 0) vt).symm
    rw [stdSimplex.subcomplex_hom_app_apply (join.objEquiv s).left y hy u
      ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt)]
    have hjd : (join.objEquiv s).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)) =
        (join.homEquiv (join.inl (Δ[n + 1] : SSet.{u}) Δ[0])).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)) := by
      rw [hobj, ← join.homEquiv_comp, h_vt, join.homEquiv_comp]
    have hmem0 : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) ∈
        (joinFiber ((join.objEquiv s).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t))).p 0).obj (op ⦋0⦌) := by
      rw [mem_joinFiber_iff]; intro z; fin_cases z
      rw [stdSimplex.hom_app_apply, JoinData.yonedaEquiv_precomp_p_apply, yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]; exact hpt
    have hmem0' : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) ∈
        (joinFiber ((join.homEquiv (join.inl (Δ[n + 1] : SSet.{u}) Δ[0])).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt))).p 0).obj (op ⦋0⦌) := by
      rwa [← hjd]
    have hl := JoinData.congr_left_app hjd (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) hmem0 hmem0'
    rw [JoinData.precomp_left_app, JoinData.precomp_left_app] at hl
    have hid_t : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = stdSimplex.obj₀Equiv.{u}.symm t :=
      stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl
    have hid_vt : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = stdSimplex.obj₀Equiv.{u}.symm vt :=
      stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl
    have hmem_raw : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋0⦌) :=
      hmem0
    have hmem_raw' : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ∈
          (joinFiber (join.homEquiv (join.inl (Δ[n + 1] : SSet.{u}) Δ[0])).p 0).obj (op ⦋0⦌) :=
      hmem0'
    have hl1 : (join.objEquiv s).left.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.{u}.symm t,
          (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt⟩ =
        (join.objEquiv s).left.app (op ⦋0⦌) ⟨_, hmem_raw⟩ :=
      congrArg (fun p ↦ (join.objEquiv s).left.app (op ⦋0⦌) p) (Subtype.ext hid_t.symm)
    have hl2 : (join.homEquiv (join.inl (Δ[n + 1] : SSet.{u}) Δ[0])).left.app (op ⦋0⦌)
        ⟨_, hmem_raw'⟩ = stdSimplex.obj₀Equiv.{u}.symm vt :=
      (join.homEquiv_inl_left_app _ _).trans hid_vt
    exact congrArg (fun v : (Δ[n + 1] : SSet.{u}) _⦋0⦌ ↦ (v 0 : ℕ)) (hl1.trans (hl.trans hl2))
  constructor
  · intro hA
    by_cases hx0 : (x 0 : ℕ) ≤ n + 1
    · let S0 := Finset.univ.filter (fun t : Fin (d + 1) ↦ (x t : ℕ) ≤ n + 1)
      have hS0 : S0.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
      let tmax := S0.max' hS0
      let y0 : (Δ[d] : SSet.{u}) _⦋d⦌ :=
        stdSimplex.objMk ⟨fun t ↦ min t tmax, fun _ _ h ↦ min_le_min_right _ h⟩
      have hy0 : y0 ∈ (joinFiber (join.objEquiv s).p 0).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        rw [stdSimplex.hom_app_apply, hs_p, stdSimplex.objMk_apply]
        have hle1 : x (min t tmax) ≤ x tmax := stdSimplex.monotone_apply x (min_le_right _ _)
        have hle2 : (x tmax : ℕ) ≤ n + 1 := (Finset.mem_filter.1 (Finset.max'_mem S0 hS0)).2
        exact ite_eq_left ((Fin.le_def.1 hle1).trans hle2)
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 (hA (op ⦋d⦌) y0 hy0)
      refine ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne, fun ⟨t, ht⟩ ↦ hj ?_⟩
      have hxt : (x t : ℕ) ≤ n + 1 := by
        have hv : (x t : ℕ) = (j : ℕ) := (congrArg Fin.val ht).trans (Fin.val_castSucc j); omega
      have ht_le : t ≤ tmax := Finset.le_max' S0 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxt⟩)
      refine ⟨t, Fin.ext ?_⟩
      rw [hs_left y0 hy0 t, show y0 t = t from min_eq_left ht_le, ht, Fin.val_castSucc]
    · refine ⟨0, by simp, fun ⟨t, ht⟩ ↦ ?_⟩
      have hle : (x 0 : ℕ) ≤ (x t : ℕ) := Fin.le_def.1 (stdSimplex.monotone_apply x (Fin.zero_le t))
      have hvt : (x t : ℕ) = 0 := congrArg Fin.val ht
      exact hx0 (by omega)
  · rintro ⟨j, hj_ne, hjx⟩ k y hy
    induction k using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ a =>
    have hj_lt : j < Fin.last (n + 2) := lt_of_le_of_ne (Fin.le_last j) hj_ne
    rw [mem_boundary_iff_notMem_range]
    refine ⟨⟨(j : ℕ), by rw [Fin.lt_def, Fin.val_last] at hj_lt; omega⟩, fun ⟨u, hu⟩ ↦ hjx ?_⟩
    refine ⟨y u, Fin.ext ?_⟩
    have hval := hs_left y hy u; rw [hu] at hval; exact hval.symm

private def zeroAddIso (n : ℕ) : ⦋0 + (n + 1) + 1⦌ ≅ ⦋n + 2⦌ where
  hom := SimplexCategory.mkHom ⟨fun i ↦ ⟨(i : ℕ), by omega⟩, fun _ _ h ↦ h⟩
  inv := SimplexCategory.mkHom ⟨fun i ↦ ⟨(i : ℕ), by omega⟩, fun _ _ h ↦ h⟩
  hom_inv_id := by ext i : 3; rfl
  inv_hom_id := by ext i : 3; rfl

private noncomputable def stdSimplexZeroAddIso (n : ℕ) :
    (Δ[0 + (n + 1) + 1] : SSet.{u}) ≅ Δ[n + 2] :=
  SSet.stdSimplex.{u}.mapIso (zeroAddIso n)

private lemma yonedaEquiv_stdSimplexZeroAddIso_inv_apply (n : ℕ) (i : Fin (n + 3)) :
    ((yonedaEquiv (stdSimplexZeroAddIso.{u} n).inv i) : ℕ) = (i : ℕ) := by
  dsimp [stdSimplexZeroAddIso]; rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]; rfl

private lemma yonedaEquiv_stdSimplexZeroAddIso_hom_apply (n : ℕ) (i : Fin (0 + (n + 1) + 2)) :
    ((yonedaEquiv (stdSimplexZeroAddIso.{u} n).hom i) : ℕ) = (i : ℕ) := by
  dsimp [stdSimplexZeroAddIso]; rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]; rfl

private lemma preimage_range_join_map_id_boundary_zero (n : ℕ) :
    (Subcomplex.range (join.map (𝟙 Δ[0]) (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)).preimage
        ((stdSimplexZeroAddIso n).inv ≫ (join.stdSimplexIso 0 (n + 1)).inv) =
      Λ[n + 2, 0] := by
  have hobj {K L : SSet.{u}} {m : ℕ} (s : (join K L) _⦋m⦌) :
      join.objEquiv s = join.homEquiv (yonedaEquiv.symm s) :=
    (join.univ_precomp_yonedaEquiv_symm s).symm.trans (join.homEquiv_apply _).symm
  ext ⟨k⟩ x; induction k using SimplexCategory.rec with | _ d =>
  rw [Subcomplex.preimage_obj, Set.mem_preimage, join.mem_range_map_id_ι_iff,
    mem_horn_iff_notMem_range]
  let E : join (Δ[0] : SSet.{u}) Δ[n + 1] ≅ Δ[n + 2] :=
    join.stdSimplexIso 0 (n + 1) ≪≫ stdSimplexZeroAddIso n
  set s := E.inv.app (op ⦋d⦌) x
  have hs_symm : yonedaEquiv.symm s = yonedaEquiv.symm x ≫ E.inv :=
    (yonedaEquiv_symm_comp x _).symm
  have hs_p (t : Fin (d + 1)) :
      yonedaEquiv (join.objEquiv s).p t = if (x t : ℕ) = 0 then 0 else 1 := by
    rw [hobj, hs_symm, join.homEquiv_comp, JoinData.yonedaEquiv_precomp_p_apply,
      Equiv.apply_symm_apply, join.homEquiv_p]; dsimp [E]
    rw [Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply,
      join.yonedaEquiv_stdSimplexIso_inv_comp_π (n := 0) (m := n + 1),
      yonedaEquiv_stdSimplexZeroAddIso_inv_apply]; simp
  have hs_right {a : ℕ} (y : (Δ[d] : SSet.{u}) _⦋a⦌)
      (hy : y ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋a⦌)) (u : Fin (a + 1)) :
      (((join.objEquiv s).right.app (op ⦋a⦌) ⟨y, hy⟩ u) : ℕ) + 1 = (x (y u) : ℕ) := by
    let t := y u
    have hpt : yonedaEquiv (join.objEquiv s).p t = 1 :=
      (stdSimplex.hom_app_apply _ y u).symm.trans ((mem_joinFiber_iff _ _ y).1 hy u)
    have hxt : (x t : ℕ) ≠ 0 := by
      intro h'; rw [hs_p t, ite_eq_left h'] at hpt; exact absurd hpt (by decide)
    have hxt_lt : (x t : ℕ) < n + 3 := (x t).isLt
    let vt : Fin (n + 2) := ⟨(x t : ℕ) - 1, by omega⟩
    have h_vt : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t) ≫ yonedaEquiv.symm s =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt) ≫
          join.inr Δ[0] Δ[n + 1] := by
      rw [← cancel_mono E.hom, Category.assoc, hs_symm, Category.assoc, E.inv_hom_id,
        Category.comp_id, Category.assoc]
      apply yonedaEquiv.injective; refine stdSimplex.ext _ _ fun z ↦ ?_; fin_cases z
      rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, stdSimplex.obj_map_apply]; dsimp [E]
      rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
      apply Fin.ext; rw [yonedaEquiv_stdSimplexZeroAddIso_hom_apply]
      have h1 : yonedaEquiv ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt) ≫
          join.inr Δ[0] Δ[n + 1]) ≫ (join.stdSimplexIso 0 (n + 1)).hom) 0 =
          Fin.cast (by omega) (Fin.natAdd 1 vt) := by
        rw [Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply, yonedaEquiv_map,
          stdSimplex.objEquiv_symm_apply]
        exact join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := 0) (m := n + 1) vt
      rw [h1, Fin.val_cast, Fin.val_natAdd]; change (x t : ℕ) = 1 + ((x t : ℕ) - 1); omega
    rw [stdSimplex.subcomplex_hom_app_apply (join.objEquiv s).right y hy u
      ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt)]
    have hjd : (join.objEquiv s).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)) =
        (join.homEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n + 1])).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)) := by
      rw [hobj, ← join.homEquiv_comp, h_vt, join.homEquiv_comp]
    have hmem1 : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) ∈
        (joinFiber ((join.objEquiv s).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t))).p 1).obj (op ⦋0⦌) := by
      rw [mem_joinFiber_iff]; intro z; fin_cases z
      rw [stdSimplex.hom_app_apply, JoinData.yonedaEquiv_precomp_p_apply, yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]; exact hpt
    have hmem1' : yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) ∈
        (joinFiber ((join.homEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n + 1])).precomp
          (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt))).p 1).obj (op ⦋0⦌) := by
      rwa [← hjd]
    have hr := JoinData.congr_right_app hjd (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) hmem1 hmem1'
    rw [JoinData.precomp_right_app, JoinData.precomp_right_app] at hr
    have hid_t : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = stdSimplex.obj₀Equiv.{u}.symm t :=
      stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl
    have hid_vt : (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = stdSimplex.obj₀Equiv.{u}.symm vt :=
      stdSimplex.ext _ _ fun z ↦ by fin_cases z; rfl
    have hmem_raw : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋0⦌) :=
      hmem1
    have hmem_raw' : ((SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ vt)).app (op ⦋0⦌)
        (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ∈
          (joinFiber (join.homEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n + 1])).p 1).obj (op ⦋0⦌) :=
      hmem1'
    have hr1 : (join.objEquiv s).right.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.{u}.symm t,
          (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt⟩ =
        (join.objEquiv s).right.app (op ⦋0⦌) ⟨_, hmem_raw⟩ :=
      congrArg (fun p ↦ (join.objEquiv s).right.app (op ⦋0⦌) p) (Subtype.ext hid_t.symm)
    have hr2 : (join.homEquiv (join.inr (Δ[0] : SSet.{u}) Δ[n + 1])).right.app (op ⦋0⦌)
        ⟨_, hmem_raw'⟩ = stdSimplex.obj₀Equiv.{u}.symm vt :=
      (join.homEquiv_inr_right_app _ _).trans hid_vt
    have hr_eq : (join.objEquiv s).right.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.{u}.symm t,
          (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt⟩ = stdSimplex.obj₀Equiv.{u}.symm vt :=
      hr1.trans (hr.trans hr2)
    have hval1 : (((join.objEquiv s).right.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.{u}.symm t,
          (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hpt⟩ 0) : ℕ) = (vt : ℕ) :=
      (congrArg (fun v : (Δ[n + 1] : SSet.{u}) _⦋0⦌ ↦ (v 0 : ℕ)) hr_eq).trans rfl
    have hvt_def : (vt : ℕ) = (x (y u) : ℕ) - 1 := rfl
    rw [hval1, hvt_def]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hxt)
  constructor
  · intro hB
    by_cases hxl : (x (Fin.last d) : ℕ) ≠ 0
    · let S1 := Finset.univ.filter (fun t : Fin (d + 1) ↦ (x t : ℕ) ≠ 0)
      have hS1 : S1.Nonempty := ⟨Fin.last d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxl⟩⟩
      let tmin := S1.min' hS1
      let y1 : (Δ[d] : SSet.{u}) _⦋d⦌ :=
        stdSimplex.objMk ⟨fun t ↦ max t tmin, fun _ _ h ↦ max_le_max_right _ h⟩
      have hy1 : y1 ∈ (joinFiber (join.objEquiv s).p 1).obj (op ⦋d⦌) := by
        rw [mem_joinFiber_iff]; intro t
        rw [stdSimplex.hom_app_apply, hs_p, stdSimplex.objMk_apply]
        have hle1 : x tmin ≤ x (max t tmin) := stdSimplex.monotone_apply x (le_max_right _ _)
        have hne : (x tmin : ℕ) ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem S1 hS1)).2
        exact ite_eq_right (Nat.ne_of_gt
          (lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (Fin.le_def.1 hle1)))
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 (hB (op ⦋d⦌) y1 hy1)
      refine ⟨j.succ, Fin.succ_ne_zero j, fun ⟨t, ht⟩ ↦ hj ?_⟩
      have hxt_eq : (x t : ℕ) = (j : ℕ) + 1 := (congrArg Fin.val ht).trans (Fin.val_succ j)
      have ht_ge : tmin ≤ t :=
        Finset.min'_le S1 t (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
      refine ⟨t, Fin.ext ?_⟩
      have hval := hs_right y1 hy1 t
      rw [show y1 t = t from max_eq_left ht_ge, hxt_eq] at hval
      exact Nat.add_right_cancel hval
    · refine ⟨Fin.last (n + 2), by simp, fun ⟨t, ht⟩ ↦ ?_⟩
      have hle : (x t : ℕ) ≤ (x (Fin.last d) : ℕ) :=
        Fin.le_def.1 (stdSimplex.monotone_apply x (Fin.le_last t))
      have hvt : (x t : ℕ) = n + 2 := (congrArg Fin.val ht).trans (Fin.val_last (n + 2))
      have hvl : (x (Fin.last d) : ℕ) = 0 := Classical.not_not.1 hxl
      omega
  · rintro ⟨j, hj_ne, hjx⟩ k y hy
    induction k using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ a =>
    have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj_ne (Fin.ext h))
    rw [mem_boundary_iff_notMem_range]
    refine ⟨⟨(j : ℕ) - 1, by omega⟩, fun ⟨u, hu⟩ ↦ hjx ?_⟩
    refine ⟨y u, Fin.ext ?_⟩
    have hval := hs_right y hy u
    have hu' : (((join.objEquiv s).right.app (op ⦋a⦌) ⟨y, hy⟩ u) : ℕ) = (j : ℕ) - 1 :=
      congrArg Fin.val hu
    omega

private def edgeSubtypeSigmaEquivRight {C : SSet.{u}} (x : C _⦋0⦌) :
    {e : C _⦋1⦌ // C.δ 0 e = x} ≃ (y : C _⦋0⦌) × C.Edge y x where
  toFun s := ⟨C.δ 1 s.1, Edge.mk s.1 rfl s.2⟩
  invFun p := ⟨p.2.edge, p.2.tgt_eq⟩
  left_inv s := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨y, e⟩
    have hmk : ∀ (z : C _⦋0⦌) (hsrc : C.δ 1 e.edge = z) (hz : z = y),
        (⟨z, Edge.mk e.edge hsrc e.tgt_eq⟩ : (w : C _⦋0⦌) × C.Edge w x) = ⟨y, e⟩ := by
      rintro _ _ rfl; exact congrArg (Sigma.mk _) (Edge.ext rfl)
    exact hmk (C.δ 1 e.edge) rfl e.src_eq

private def edgeSubtypeSigmaEquivLeft {C : SSet.{u}} (x : C _⦋0⦌) :
    {e : C _⦋1⦌ // C.δ 1 e = x} ≃ (y : C _⦋0⦌) × C.Edge x y where
  toFun s := ⟨C.δ 0 s.1, Edge.mk s.1 s.2 rfl⟩
  invFun p := ⟨p.2.edge, p.2.src_eq⟩
  left_inv s := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨y, e⟩
    have hmk : ∀ (z : C _⦋0⦌) (htgt : C.δ 0 e.edge = z) (hz : z = y),
        (⟨z, Edge.mk e.edge e.src_eq htgt⟩ : (w : C _⦋0⦌) × C.Edge x w) = ⟨y, e⟩ := by
      rintro _ _ rfl; exact congrArg (Sigma.mk _) (Edge.ext rfl)
    exact hmk (C.δ 0 e.edge) rfl e.tgt_eq

namespace slice

/-- Canonical equivalence identifying `(slice (SSet.const x)) _⦋0⦌` with
`{e : C _⦋1⦌ // C.δ 0 e = x}`. -/
noncomputable def constObj₀SubtypeEquiv {C : SSet.{u}} (x : C _⦋0⦌) :
    (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ ≃ {e : C _⦋1⦌ // C.δ 0 e = x} where
  toFun c := ⟨yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1), by
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      (objEquiv c).2, yonedaEquiv_const]⟩
  invFun e := objEquiv.symm ⟨(join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.1, by
    rw [← join.δ_zero_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.2, yonedaEquiv_symm_zero]⟩
  left_inv c := objEquiv.injective (Subtype.ext (by
    change (objEquiv (objEquiv.symm _)).1 = (objEquiv c).1
    rw [Equiv.apply_symm_apply]
    change (join.stdSimplexIso 0 0).hom ≫
      yonedaEquiv.symm (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1)) = _
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
  right_inv e := Subtype.ext (by
    change yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv (objEquiv.symm _)).1) = e.1
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply])

/-- Canonical equivalence identifying the cones `(slice (SSet.const x)) _⦋0⦌` over a point diagram
`SSet.const x : Δ[0] ⟶ C` with pairs `(y, e)` consisting of a cone point `y : C _⦋0⦌` and an edge
`e : C.Edge y x`. -/
noncomputable def constObj₀Equiv {C : SSet.{u}} (x : C _⦋0⦌) :
    (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ ≃ (y : C _⦋0⦌) × C.Edge y x :=
  (constObj₀SubtypeEquiv x).trans (edgeSubtypeSigmaEquivRight x)

/-- The first component of `slice.constObj₀Equiv x c` is `(slice.π _).app _ c`. -/
@[simp]
lemma constObj₀Equiv_apply_fst {C : SSet.{u}} (x : C _⦋0⦌)
    (c : (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (constObj₀Equiv x c).1 = (π (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) c := by
  change C.δ 1 (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1)) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv, π_app]

/-- The underlying `1`-simplex of `(slice.constObj₀Equiv x c).2`. -/
@[simp]
lemma constObj₀Equiv_apply_snd_edge {C : SSet.{u}} (x : C _⦋0⦌)
    (c : (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (constObj₀Equiv x c).2.edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1) := by rfl

/-- Underlying join map of `(slice.constObj₀Equiv x).symm p`. -/
@[simp]
lemma constObj₀Equiv_symm_apply_coe {C : SSet.{u}} (x : C _⦋0⦌)
    (p : (y : C _⦋0⦌) × C.Edge y x) :
    (objEquiv ((constObj₀Equiv x).symm p)).1 =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm p.2.edge :=
  congrArg Subtype.val (Equiv.apply_symm_apply objEquiv _)

/-- The identity cone `s₀(x)` in `(slice (SSet.const x)) _⦋0⦌` over a vertex `x : C _⦋0⦌`. -/
noncomputable def idCone {C : SSet.{u}} (x : C _⦋0⦌) :
    (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ :=
  (constObj₀Equiv x).symm ⟨x, Edge.id x⟩

/-- Unfolding equation for `slice.idCone`. -/
lemma idCone_def {C : SSet.{u}} (x : C _⦋0⦌) :
    idCone x = (constObj₀Equiv x).symm ⟨x, Edge.id x⟩ := by rfl

/-- Evaluation of `slice.constObj₀Equiv` on `slice.idCone x`. -/
@[simp]
lemma constObj₀Equiv_idCone {C : SSet.{u}} (x : C _⦋0⦌) :
    constObj₀Equiv x (idCone x) = ⟨x, Edge.id x⟩ :=
  Equiv.apply_symm_apply (constObj₀Equiv x) _

/-- The cone point of `slice.idCone x` is `x`. -/
lemma π_app_idCone {C : SSet.{u}} (x : C _⦋0⦌) :
    (π (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) (idCone x) = x := by
  rw [← constObj₀Equiv_apply_fst, constObj₀Equiv_idCone]

/-- In a quasicategory `C`, a cone `c : (slice (SSet.const x)) _⦋0⦌` over a point diagram
`SSet.const x : Δ[0] ⟶ C` is a limit cone if and only if its structural edge
`(slice.constObj₀Equiv x c).2` is an equivalence in `C`. -/
theorem isLimit_const_iff {C : SSet.{u}} [Quasicategory C] {x : C _⦋0⦌}
    (c : (slice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    IsLimit (SSet.const x) c ↔ (constObj₀Equiv x c).2.IsEquivalence := by
  rw [isLimit_iff, isTerminalVertex_iff, Edge.isEquivalence_iff_hornFilling_last]
  have hMono (n : ℕ) :
      Mono (join.map (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (𝟙 Δ[0])) := inferInstance
  have hIsoR (n : ℕ) :
      IsIso (Subcomplex.toRange
        (join.map (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (𝟙 Δ[0]))) := inferInstance
  let J (n : ℕ) : join (∂Δ[n + 1] : SSet.{u}) Δ[0] ≅ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
    asIso (Subcomplex.toRange
      (join.map (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (𝟙 Δ[0]))) ≪≫
      Subcomplex.isoOfPreimageEq (join.stdSimplexIso (n + 1) 0)
        (preimage_range_join_map_boundary_id_zero n)
  have hJ_ι (n : ℕ) : (J n).hom ≫ Λ[n + 2, Fin.last (n + 2)].ι =
      join.map ∂Δ[n + 1].ι (𝟙 Δ[0]) ≫ (join.stdSimplexIso (n + 1) 0).hom := by
    dsimp [J]; rw [Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι, Subcomplex.toRange_ι_assoc]
  have hedge_J (n : ℕ) :
      (join.stdSimplexIso.{u} 0 0).inv ≫
        join.map (yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))) (𝟙 Δ[0]) ≫ (J n).hom =
      yonedaEquiv.symm (horn.edge (n + 2) (Fin.last (n + 2))
        (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp)) := by
    rw [← cancel_mono Λ[n + 2, Fin.last (n + 2)].ι, Category.assoc, Category.assoc, hJ_ι n,
      ← Category.assoc (join.map _ _), ← join.map_comp, Category.id_comp,
      show yonedaEquiv.symm (boundary.vertex.{u} n (Fin.last (n + 1))) ≫ ∂Δ[n + 1].ι =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) by
        apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        change (boundary.vertex.{u} n (Fin.last (n + 1))).val = _
        rw [boundary.vertex_val, yonedaEquiv_map]
        exact stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl]
    apply yonedaEquiv.injective
    have hhorn_ι : yonedaEquiv (yonedaEquiv.symm (horn.edge.{u} (n + 2) (Fin.last (n + 2))
          (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp)) ≫
        Λ[n + 2, Fin.last (n + 2)].ι) =
        stdSimplex.edge (n + 2) (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
          (Fin.le_last _) := by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hhorn_ι]
    refine stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h0 : yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))
            (𝟙 Δ[0]) ≫ (join.stdSimplexIso (n + 1) 0).hom) 0 =
          yonedaEquiv (stdSimplex.δ 1 ≫ (join.stdSimplexIso.{u} 0 0).inv ≫
            join.map (SSet.stdSimplex.{u}.map
              (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))
              (𝟙 Δ[0]) ≫ (join.stdSimplexIso (n + 1) 0).hom) 0 := by
        simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
      rw [h0, reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc,
        yonedaEquiv_comp, stdSimplex.hom_app_apply, yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply, stdSimplex.edge_apply_zero]
      exact (join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := n + 1) (m := 0)
        (Fin.last (n + 1))).trans (Fin.ext (by simp))
    · have h1 : yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))
            (𝟙 Δ[0]) ≫ (join.stdSimplexIso (n + 1) 0).hom) 1 =
          yonedaEquiv (stdSimplex.δ 0 ≫ (join.stdSimplexIso.{u} 0 0).inv ≫
            join.map (SSet.stdSimplex.{u}.map
              (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))))
              (𝟙 Δ[0]) ≫ (join.stdSimplexIso (n + 1) 0).hom) 0 := by
        simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
      rw [h1, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
        stdSimplex.edge_apply_one]
      exact (join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := n + 1) (m := 0) 0).trans
        (Fin.ext (by simp))
  refine ⟨fun hc n σ₀ hlast ↦ ?_, fun he n τ₀ hlast ↦ ?_⟩
  · let α : join (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ C := (J n).hom ≫ σ₀
    have h_edge : (join.stdSimplexIso.{u} 0 0).inv ≫
        join.map (yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))) (𝟙 Δ[0]) ≫ α =
        yonedaEquiv.symm (constObj₀Equiv x c).2.edge := by
      dsimp [α]; rw [← Category.assoc (join.map _ _), ← Category.assoc, hedge_J n]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hlast]
    have hα_inr : join.inr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ α = SSet.const x := by
      have h_tgt := stdSimplex.δ 0 ≫= h_edge
      rw [reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, join.inr_map_assoc, Category.id_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm, (constObj₀Equiv x c).2.tgt_eq,
        yonedaEquiv_symm_zero] at h_tgt
      exact h_tgt
    let τ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ slice (SSet.const x) := homEquiv.symm ⟨α, hα_inr⟩
    have hτ₀_last : (slice (SSet.const x)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
        (yonedaEquiv (boundary.ι 0 ≫ τ₀)) = c := by
      rw [boundary_last_vertex_eq τ₀]
      refine objEquiv.injective (Subtype.ext ?_); dsimp [τ₀]; rw [homEquiv_symm_app_coe]
      have hc_edge : (constObj₀Equiv x c).2.edge =
          yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1) := rfl
      rw [hc_edge, Equiv.symm_apply_apply] at h_edge
      rwa [← cancel_epi (join.stdSimplexIso 0 0).inv]
    obtain ⟨τ, hτ⟩ := hc τ₀ hτ₀_last
    refine ⟨(join.stdSimplexIso (n + 1) 0).inv ≫ (homEquiv τ).1, ?_⟩
    rw [← cancel_epi (J n).hom, ← Category.assoc, hJ_ι n, Category.assoc, Iso.hom_inv_id_assoc]
    have hτ' := congrArg (fun F ↦ (homEquiv F).1) hτ
    rw [homEquiv_comp_coe] at hτ'
    exact (congrArg Subtype.val (Equiv.apply_symm_apply homEquiv ⟨α, hα_inr⟩)).symm.trans hτ'
  · let σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C := (J n).inv ≫ (homEquiv τ₀).1
    have hσ₀_edge : σ₀.app (op ⦋1⦌) (horn.edge (n + 2) (Fin.last (n + 2))
        (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp)) =
        (constObj₀Equiv x c).2.edge := by
      have h1 : σ₀.app (op ⦋1⦌) (horn.edge (n + 2) (Fin.last (n + 2))
          (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp)) =
          yonedaEquiv (yonedaEquiv.symm (horn.edge (n + 2) (Fin.last (n + 2))
            (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
            (Fin.le_last _) (by simp)) ≫ σ₀) := by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1, ← hedge_J n]; dsimp [σ₀]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← objEquiv_app_coe]
      rw [boundary_last_vertex_eq τ₀] at hlast; rw [hlast]; rfl
    obtain ⟨σ, hσ⟩ := he n σ₀ hσ₀_edge
    have hσ_inr : join.inr Δ[n + 1] Δ[0] ≫ ((join.stdSimplexIso (n + 1) 0).hom ≫ σ) =
        SSet.const x := by
      have h_sub : join.inr Δ[n + 1] Δ[0] ≫ (join.stdSimplexIso (n + 1) 0).hom ≫ σ =
          join.inr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ join.map ∂Δ[n + 1].ι (𝟙 Δ[0]) ≫
            (join.stdSimplexIso (n + 1) 0).hom ≫ σ := by rw [join.inr_map_assoc, Category.id_comp]
      rw [h_sub, ← reassoc_of% (hJ_ι n), ← hσ]; dsimp [σ₀]
      rw [Iso.hom_inv_id_assoc, (homEquiv τ₀).2]
    refine ⟨homEquiv.symm ⟨(join.stdSimplexIso (n + 1) 0).hom ≫ σ, hσ_inr⟩, hom_ext ?_⟩
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← reassoc_of% (hJ_ι n), ← hσ]; dsimp [σ₀]
    rw [Iso.hom_inv_id_assoc]

/-- The identity cone `slice.idCone x` (`s₀(x)`) is a limit cone of `SSet.const x` in any
quasicategory `C`. -/
theorem isLimit_idCone {C : SSet.{u}} [Quasicategory C] (x : C _⦋0⦌) :
    IsLimit (SSet.const x) (idCone x) := by
  rw [isLimit_const_iff, constObj₀Equiv_idCone]; exact Edge.isEquivalence_id x

end slice

namespace coslice

/-- Canonical equivalence identifying `(coslice (SSet.const x)) _⦋0⦌` with
`{e : C _⦋1⦌ // C.δ 1 e = x}`. -/
noncomputable def constObj₀SubtypeEquiv {C : SSet.{u}} (x : C _⦋0⦌) :
    (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ ≃ {e : C _⦋1⦌ // C.δ 1 e = x} where
  toFun c := ⟨yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1), by
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      (objEquiv c).2, yonedaEquiv_const]⟩
  invFun e := objEquiv.symm ⟨(join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.1, by
    rw [← join.δ_one_comp_stdSimplexIso_inv, Category.assoc, Iso.inv_hom_id_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.2, yonedaEquiv_symm_zero]⟩
  left_inv c := objEquiv.injective (Subtype.ext (by
    change (objEquiv (objEquiv.symm _)).1 = (objEquiv c).1
    rw [Equiv.apply_symm_apply]
    change (join.stdSimplexIso 0 0).hom ≫
      yonedaEquiv.symm (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1)) = _
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
  right_inv e := Subtype.ext (by
    change yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv (objEquiv.symm _)).1) = e.1
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply])

/-- Canonical equivalence identifying the cocones `(coslice (SSet.const x)) _⦋0⦌` under a point
diagram `SSet.const x : Δ[0] ⟶ C` with pairs `(y, e)` consisting of a cone point `y : C _⦋0⦌` and an
edge `e : C.Edge x y`. -/
noncomputable def constObj₀Equiv {C : SSet.{u}} (x : C _⦋0⦌) :
    (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ ≃ (y : C _⦋0⦌) × C.Edge x y :=
  (constObj₀SubtypeEquiv x).trans (edgeSubtypeSigmaEquivLeft x)

/-- The first component of `coslice.constObj₀Equiv x c` is `(coslice.π _).app _ c`. -/
@[simp]
lemma constObj₀Equiv_apply_fst {C : SSet.{u}} (x : C _⦋0⦌)
    (c : (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (constObj₀Equiv x c).1 = (π (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) c := by
  change C.δ 0 (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1)) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv, π_app]

/-- The underlying `1`-simplex of `(coslice.constObj₀Equiv x c).2`. -/
@[simp]
lemma constObj₀Equiv_apply_snd_edge {C : SSet.{u}} (x : C _⦋0⦌)
    (c : (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    (constObj₀Equiv x c).2.edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1) := by rfl

/-- Underlying join map of `(coslice.constObj₀Equiv x).symm p`. -/
@[simp]
lemma constObj₀Equiv_symm_apply_coe {C : SSet.{u}} (x : C _⦋0⦌)
    (p : (y : C _⦋0⦌) × C.Edge x y) :
    (objEquiv ((constObj₀Equiv x).symm p)).1 =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm p.2.edge :=
  congrArg Subtype.val (Equiv.apply_symm_apply objEquiv _)

/-- The identity cocone `s₀(x)` in `(coslice (SSet.const x)) _⦋0⦌` under a vertex `x : C _⦋0⦌`. -/
noncomputable def idCocone {C : SSet.{u}} (x : C _⦋0⦌) :
    (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌ :=
  (constObj₀Equiv x).symm ⟨x, Edge.id x⟩

/-- Unfolding equation for `coslice.idCocone`. -/
lemma idCocone_def {C : SSet.{u}} (x : C _⦋0⦌) :
    idCocone x = (constObj₀Equiv x).symm ⟨x, Edge.id x⟩ := by rfl

/-- Evaluation of `coslice.constObj₀Equiv` on `coslice.idCocone x`. -/
@[simp]
lemma constObj₀Equiv_idCocone {C : SSet.{u}} (x : C _⦋0⦌) :
    constObj₀Equiv x (idCocone x) = ⟨x, Edge.id x⟩ :=
  Equiv.apply_symm_apply (constObj₀Equiv x) _

/-- The cone point of `coslice.idCocone x` is `x`. -/
lemma π_app_idCocone {C : SSet.{u}} (x : C _⦋0⦌) :
    (π (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) (idCocone x) = x := by
  rw [← constObj₀Equiv_apply_fst, constObj₀Equiv_idCocone]

/-- In a quasicategory `C`, a cocone `c : (coslice (SSet.const x)) _⦋0⦌` under a point diagram
`SSet.const x : Δ[0] ⟶ C` is a colimit cocone if and only if its structural edge
`(coslice.constObj₀Equiv x c).2` is an equivalence in `C`. -/
theorem isColimit_const_iff {C : SSet.{u}} [Quasicategory C] {x : C _⦋0⦌}
    (c : (coslice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌) :
    IsColimit (SSet.const x) c ↔ (constObj₀Equiv x c).2.IsEquivalence := by
  rw [isColimit_iff, isInitialVertex_iff, Edge.isEquivalence_iff_hornFilling_zero]
  let E (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[n + 1] ≅ Δ[n + 2] :=
    join.stdSimplexIso 0 (n + 1) ≪≫ stdSimplexZeroAddIso n
  have hMono (n : ℕ) :
      Mono (join.map (𝟙 Δ[0]) (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) := inferInstance
  have hIsoR (n : ℕ) :
      IsIso (Subcomplex.toRange
        (join.map (𝟙 Δ[0]) (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)) := inferInstance
  let J (n : ℕ) : join Δ[0] (∂Δ[n + 1] : SSet.{u}) ≅ (Λ[n + 2, 0] : SSet.{u}) :=
    asIso (Subcomplex.toRange
      (join.map (𝟙 Δ[0]) (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)) ≪≫
      Subcomplex.isoOfPreimageEq (E n) (preimage_range_join_map_id_boundary_zero n)
  have hJ_ι (n : ℕ) : (J n).hom ≫ Λ[n + 2, 0].ι =
      join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫ (E n).hom := by
    dsimp [J]; rw [Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι, Subcomplex.toRange_ι_assoc]
  have hedge_J (n : ℕ) :
      (join.stdSimplexIso.{u} 0 0).inv ≫
        join.map (𝟙 Δ[0]) (yonedaEquiv.symm (boundary.vertex n 0)) ≫ (J n).hom =
      yonedaEquiv.symm (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) := by
    rw [← cancel_mono Λ[n + 2, 0].ι, Category.assoc, Category.assoc, hJ_ι n,
      ← Category.assoc (join.map _ _), ← join.map_comp, Category.id_comp,
      show yonedaEquiv.symm (boundary.vertex.{u} n 0) ≫ ∂Δ[n + 1].ι =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) by
        apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        change (boundary.vertex.{u} n 0).val = _
        rw [boundary.vertex_val, yonedaEquiv_map]
        exact stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl]
    apply yonedaEquiv.injective
    have hhorn_ι : yonedaEquiv (yonedaEquiv.symm (horn.edge.{u} (n + 2) 0 0 1
          (Fin.zero_le _) (by simp)) ≫ Λ[n + 2, 0].ι) =
        stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _) := by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hhorn_ι]
    refine stdSimplex.ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · dsimp [E]
      rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
      apply Fin.ext
      rw [yonedaEquiv_stdSimplexZeroAddIso_hom_apply, stdSimplex.edge_apply_zero]
      have h0 : yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (𝟙 Δ[0]) (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
          (join.stdSimplexIso 0 (n + 1)).hom) 0 =
          yonedaEquiv (stdSimplex.δ 1 ≫ (join.stdSimplexIso.{u} 0 0).inv ≫
            join.map (𝟙 Δ[0]) (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
            (join.stdSimplexIso 0 (n + 1)).hom) 0 := by
        simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
      rw [Category.assoc, h0, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
        join.inl_map_assoc, Category.id_comp]
      exact congrArg Fin.val
        (join.yonedaEquiv_inl_comp_stdSimplexIso_hom.{u} (n := 0) (m := n + 1) 0)
    · dsimp [E]
      rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply]
      apply Fin.ext
      rw [yonedaEquiv_stdSimplexZeroAddIso_hom_apply, stdSimplex.edge_apply_one]
      have h1 : yonedaEquiv ((join.stdSimplexIso.{u} 0 0).inv ≫
          join.map (𝟙 Δ[0]) (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
          (join.stdSimplexIso 0 (n + 1)).hom) 1 =
          yonedaEquiv (stdSimplex.δ 0 ≫ (join.stdSimplexIso.{u} 0 0).inv ≫
            join.map (𝟙 Δ[0]) (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫
            (join.stdSimplexIso 0 (n + 1)).hom) 0 := by
        simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
      rw [Category.assoc, h1, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
        join.inr_map_assoc, yonedaEquiv_comp, stdSimplex.hom_app_apply, yonedaEquiv_map,
        stdSimplex.objEquiv_symm_apply]
      exact congrArg Fin.val
        (join.yonedaEquiv_inr_comp_stdSimplexIso_hom.{u} (n := 0) (m := n + 1) 0)
  refine ⟨fun hc n σ₀ hfirst ↦ ?_, fun he n τ₀ hfirst ↦ ?_⟩
  · let α : join Δ[0] (∂Δ[n + 1] : SSet.{u}) ⟶ C := (J n).hom ≫ σ₀
    have h_edge : (join.stdSimplexIso.{u} 0 0).inv ≫
        join.map (𝟙 Δ[0]) (yonedaEquiv.symm (boundary.vertex n 0)) ≫ α =
        yonedaEquiv.symm (constObj₀Equiv x c).2.edge := by
      dsimp [α]; rw [← Category.assoc (join.map _ _), ← Category.assoc, hedge_J n]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfirst]
    have hα_inl : join.inl Δ[0] (∂Δ[n + 1] : SSet.{u}) ≫ α = SSet.const x := by
      have h_src := stdSimplex.δ 1 ≫= h_edge
      rw [reassoc_of% join.δ_one_comp_stdSimplexIso_inv, join.inl_map_assoc, Category.id_comp,
        stdSimplex.δ_comp_yonedaEquiv_symm, (constObj₀Equiv x c).2.src_eq,
        yonedaEquiv_symm_zero] at h_src
      exact h_src
    let τ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ coslice (SSet.const x) := homEquiv.symm ⟨α, hα_inl⟩
    have hτ₀_first : τ₀.app (op ⦋0⦌) (boundary.vertex n 0) = c := by
      refine objEquiv.injective (Subtype.ext ?_); dsimp [τ₀]; rw [homEquiv_symm_app_coe]
      have hc_edge : (constObj₀Equiv x c).2.edge =
          yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ (objEquiv c).1) := rfl
      rw [hc_edge, Equiv.symm_apply_apply] at h_edge
      rwa [← cancel_epi (join.stdSimplexIso 0 0).inv]
    obtain ⟨τ, hτ⟩ := hc τ₀ hτ₀_first
    refine ⟨(E n).inv ≫ (homEquiv τ).1, ?_⟩
    rw [← cancel_epi (J n).hom, ← Category.assoc, hJ_ι n, Category.assoc, Iso.hom_inv_id_assoc]
    have hτ' := congrArg (fun F ↦ (homEquiv F).1) hτ
    rw [homEquiv_comp_coe] at hτ'
    exact (congrArg Subtype.val (Equiv.apply_symm_apply homEquiv ⟨α, hα_inl⟩)).symm.trans hτ'
  · let σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C := (J n).inv ≫ (homEquiv τ₀).1
    have hσ₀_edge : σ₀.app (op ⦋1⦌) (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
        (constObj₀Equiv x c).2.edge := by
      have h1 : σ₀.app (op ⦋1⦌) (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
          yonedaEquiv (yonedaEquiv.symm (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) ≫
            σ₀) := by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1, ← hedge_J n]; dsimp [σ₀]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← objEquiv_app_coe, hfirst]; rfl
    obtain ⟨σ, hσ⟩ := he n σ₀ hσ₀_edge
    have hσ_inl : join.inl Δ[0] Δ[n + 1] ≫ ((E n).hom ≫ σ) = SSet.const x := by
      have h_sub : join.inl Δ[0] Δ[n + 1] ≫ (E n).hom ≫ σ =
          join.inl Δ[0] (∂Δ[n + 1] : SSet.{u}) ≫ join.map (𝟙 Δ[0]) ∂Δ[n + 1].ι ≫
            (E n).hom ≫ σ := by rw [join.inl_map_assoc, Category.id_comp]
      rw [h_sub, ← reassoc_of% (hJ_ι n), ← hσ]; dsimp [σ₀]
      rw [Iso.hom_inv_id_assoc, (homEquiv τ₀).2]
    refine ⟨homEquiv.symm ⟨(E n).hom ≫ σ, hσ_inl⟩, hom_ext ?_⟩
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← reassoc_of% (hJ_ι n), ← hσ]; dsimp [σ₀]
    rw [Iso.hom_inv_id_assoc]

/-- The identity cocone `coslice.idCocone x` (`s₀(x)`) is a colimit cocone of `SSet.const x` in any
quasicategory `C`. -/
theorem isColimit_idCocone {C : SSet.{u}} [Quasicategory C] (x : C _⦋0⦌) :
    IsColimit (SSet.const x) (idCocone x) := by
  rw [isColimit_const_iff, constObj₀Equiv_idCocone]; exact Edge.isEquivalence_id x

end coslice

end PointDiagrams

end SSet
