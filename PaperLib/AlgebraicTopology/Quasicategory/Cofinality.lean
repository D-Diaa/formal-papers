module

public import PaperLib.AlgebraicTopology.Quasicategory.PointDiagram
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

import PaperLib.AlgebraicTopology.Quasicategory.Limit
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Terminal/Initial Vertex Anodyneness, Anodyne Cofinality, and the Final/Initial Vertex Theorems

Building on `PaperLib.AlgebraicTopology.Quasicategory.PointDiagram`, this module proves:
1. **Anodyneness and weak contractibility of terminal and initial vertices**: for any simplicial set
   `K`, if `k : K _⦋0⦌` is terminal then `SSet.const k : Δ[0] ⟶ K` is a right anodyne extension and
   `K` is weakly contractible; dually, if `k` is initial then `SSet.const k : Δ[0] ⟶ K` is a left
   anodyne extension and `K` is weakly contractible.
2. **Right and left anodyne cofinality**: for a quasicategory `C` and diagram `p : K ⟶ C`, right
   anodyne morphisms `f : L ⟶ K` induce trivial fibrations `coslice p ⟶ coslice (f ≫ p)`
   (preserving, reflecting, and lifting colimit cocones), and left anodyne morphisms `f : L ⟶ K`
   induce trivial fibrations `slice p ⟶ slice (f ≫ p)` (preserving, reflecting, and lifting limit
   cones).
3. **Final and initial vertex theorems**: if `k` is a terminal vertex of `K` then `p : K ⟶ C` admits
   a colimit cocone with cone point `p.app (op ⦋0⦌) k` and identity structural edge at `k`, and an
   arbitrary cocone of `p` is a colimit cocone iff its structural edge at `k` is an equivalence in
   `C`; dually for initial vertices `k` of `K` and limit cones of `p`, together with `[Nontrivial]`
   positive and negative witnesses on `Δ[1]`.

## Main declarations

- `SSet.IsTerminalVertex.rightAnodyneExtensions_const`,
  `SSet.IsTerminalVertex.isWeaklyContractible`,
  `SSet.IsInitialVertex.leftAnodyneExtensions_const`,
  `SSet.IsInitialVertex.isWeaklyContractible`: right/left anodyneness of terminal/initial vertex
  inclusions and weak contractibility of arbitrary simplicial sets with a terminal or initial
  vertex.
- `SSet.rightAnodyneExtensions.rlp_coslice_map`,
  `SSet.rightAnodyneExtensions.isColimit_iff_isColimit_map`,
  `SSet.rightAnodyneExtensions.exists_isColimit_lift`,
  `SSet.leftAnodyneExtensions.rlp_slice_map`,
  `SSet.leftAnodyneExtensions.isLimit_iff_isLimit_map`,
  `SSet.leftAnodyneExtensions.exists_isLimit_lift`: right and left anodyne cofinality for colimits
  and limits in quasicategories.
- `SSet.coslice.edgeAt`, `SSet.IsTerminalVertex.exists_isColimit_of_diagram`,
  `SSet.IsTerminalVertex.isColimit_iff_isEquivalence_edgeAt`,
  `SSet.slice.edgeAt`, `SSet.IsInitialVertex.exists_isLimit_of_diagram`,
  `SSet.IsInitialVertex.isLimit_iff_isEquivalence_edgeAt`,
  `SSet.stdSimplex.final_and_initial_vertex_witnesses`: the final and initial vertex theorems and
  `[Nontrivial]` witnesses.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### 1. Terminal and initial vertex inclusions are right/left anodyne & weak contractibility -/

section TerminalInitialAnodyne

private lemma mono_const {K : SSet.{u}} (k : K _⦋0⦌) : Mono (SSet.const k : Δ[0] ⟶ K) :=
  ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩

private noncomputable def cylinderToJoin (K : SSet.{u}) : K ⊗ Δ[1] ⟶ join K Δ[0] :=
  join.homEquiv.symm
    { p := snd K Δ[1]
      left := (joinFiber (snd K Δ[1]) 0).ι ≫ fst K Δ[1]
      right := stdSimplex.isTerminalObj₀.from _ }

private lemma ι₀_cylinderToJoin (K : SSet.{u}) :
    ι₀ ≫ cylinderToJoin K = join.inl K Δ[0] := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, cylinderToJoin, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx hx' ↦ ?_) (fun ⟨m⟩ x hx _ ↦ ?_)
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
  refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ x _ _ ↦ ?_)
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
    ((SSet.const k : Δ[0] ⟶ K) ▷ Δ[1]) ≫ cylinderToJoin K =
      cylinderToJoin Δ[0] ≫ join.map (SSet.const k) (𝟙 Δ[0]) := by
  apply join.homEquiv.injective
  rw [join.homEquiv_comp, join.homEquiv_comp_map, cylinderToJoin, cylinderToJoin,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine JoinData.ext (by simp) (fun ⟨m⟩ x hx hx' ↦ ?_) (fun ⟨m⟩ _ _ _ ↦ ?_)
  · cases m using SimplexCategory.rec with | _ n =>
    rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (whiskerRight_fst (SSet.const k) (Δ[1] : SSet.{u})) (op ⦋n⦌)) x
  · cases m using SimplexCategory.rec with | _ n =>
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

private lemma exists_retraction_cylinder_of_isTerminalVertex {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : K.IsTerminalVertex k) :
    ∃ H : K ⊗ Δ[1] ⟶ K,
      ι₀ ≫ H = 𝟙 K ∧ ι₁ ≫ H = SSet.const k ∧
        ((SSet.const k : Δ[0] ⟶ K) ▷ Δ[1]) ≫ H = SSet.const k := by
  let pk : Δ[0] ⟶ K := SSet.const k
  have hrlp := (isTerminalVertex_iff_rlp_π k).1 hk
  have : Mono pk := mono_const k
  have := hrlp _ (monomorphisms.infer_property pk)
  let id_f : Δ[0] ⟶ slice pk :=
    slice.homEquiv.symm ⟨SSet.const k, comp_const (join.inr Δ[0] Δ[0]) k⟩
  have hid_π : id_f ≫ slice.π pk = pk ≫ 𝟙 K := by
    rw [Category.comp_id, slice.comp_π, Equiv.apply_symm_apply, comp_const]
  let sq : CommSq id_f pk (slice.π pk) (𝟙 K) := ⟨hid_π⟩
  let η : join K Δ[0] ⟶ K := (slice.homEquiv sq.lift).1
  have hη_inl : join.inl K Δ[0] ≫ η = 𝟙 K := (slice.comp_π sq.lift).symm.trans sq.fac_right
  have hη_inr : join.inr K Δ[0] ≫ η = pk := (slice.homEquiv sq.lift).2
  have hη_k : join.map pk (𝟙 Δ[0]) ≫ η = SSet.const k := by
    have h1 := congrArg (fun F ↦ (slice.homEquiv F).1) sq.fac_left
    rw [slice.homEquiv_comp_coe] at h1
    exact h1.trans (congrArg Subtype.val (Equiv.apply_symm_apply slice.homEquiv _))
  refine ⟨cylinderToJoin K ≫ η, ?_, ?_, ?_⟩
  · rw [reassoc_of% (ι₀_cylinderToJoin K), hη_inl]
  · rw [reassoc_of% (ι₁_cylinderToJoin K), hη_inr, comp_const]
  · rw [reassoc_of% (const_whiskerRight_cylinderToJoin k), hη_k, comp_const]

private lemma isWeaklyContractible_of_homotopy_id_const {K : SSet.{u}} {k : K _⦋0⦌}
    (h : K ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ h = 𝟙 K) (h₁ : ι₁ ≫ h = SSet.const k) :
    IsWeaklyContractible K where
  exists_homotopyInverse Z _ := by
    refine ⟨evalAt k Z, ⟨.ofEq (congrArg _ (constMaps_evalAt K k Z))⟩, ?_⟩
    let φ : K ⊗ ((ihom K).obj Z ⊗ Δ[1]) ⟶ Z :=
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev K).app Z
    let hZ : (ihom K).obj Z ⊗ Δ[1] ⟶ (ihom K).obj Z := curry φ
    have hZ₀ : ι₀ ≫ hZ = 𝟙 ((ihom K).obj Z) := by
      have hi : K ◁ ι₀ ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) = fst K ((ihom K).obj Z) ≫ ι₀ := by
        ext : 1 <;> simp [ι₀]
      rw [← curry_natural_left]; dsimp [φ]
      rw [comp_lift_assoc, reassoc_of% hi, h₀, Category.comp_id]
      have hl : lift (fst K ((ihom K).obj Z)) (K ◁ ι₀ ≫ snd _ _ ≫ fst _ _) = 𝟙 _ := by
        ext : 1 <;> simp [ι₀]
      rw [hl, Category.id_comp, ← uncurry_id_eq_ev, curry_uncurry]
    have hZ₁ : ι₁ ≫ hZ = evalAt k Z ≫ constMaps K Z := by
      have hi : K ◁ ι₁ ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) = fst K ((ihom K).obj Z) ≫ ι₁ := by
        ext : 1 <;> simp [ι₁]
      rw [← curry_natural_left]; dsimp [φ]
      rw [comp_lift_assoc, reassoc_of% hi, h₁, comp_const]
      have hl : lift (SSet.const k) (K ◁ ι₁ ≫ snd _ _ ≫ fst _ _) =
          snd K ((ihom K).obj Z) ≫ lift (SSet.const k) (𝟙 _) := by ext : 1 <;> simp [ι₁]
      rw [reassoc_of% hl, ← evalAt_eq, ← evalAt_constMaps]
    let HZ : Homotopy (𝟙 ((ihom K).obj Z)) (evalAt k Z ≫ constMaps K Z) :=
      Homotopy.mk' hZ hZ₀ hZ₁
    let F := (ihom K).obj Z
    have : KanComplex F := inferInstance
    have : KanComplex ((ihom F).obj F) := inferInstance
    let e : ((ihom F).obj F).Edge ((ihomObj₀Equiv F F).symm (𝟙 F))
        ((ihomObj₀Equiv F F).symm (evalAt k Z ≫ constMaps K Z)) :=
      (ihomEdgeEquiv (𝟙 F) (evalAt k Z ≫ constMaps K Z)).symm HZ
    exact ⟨ihomEdgeEquiv (evalAt k Z ≫ constMaps K Z) (𝟙 F)
      (Edge.isEquivalence_of_kanComplex e).invStruct.inv⟩

/-- If `k` is a terminal vertex of an arbitrary simplicial set `K`, then the vertex inclusion
`SSet.const k : Δ[0] ⟶ K` is a right anodyne extension. -/
theorem IsTerminalVertex.rightAnodyneExtensions_const {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : K.IsTerminalVertex k) :
    rightAnodyneExtensions (SSet.const k : Δ[0] ⟶ K) := by
  obtain ⟨H, hH₀, hH₁, hHk⟩ := exists_retraction_cylinder_of_isTerminalVertex hk
  rw [rightAnodyneExtensions_eq_llp]
  intro E B q hq
  have : RightFibration q := ⟨hq⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  let A : K.Subcomplex := Subcomplex.ofSimplex k
  let U : (K ⊗ Δ[1]).Subcomplex := A.unionProd Λ[1, 1]
  have hU_anodyne : rightAnodyneExtensions U.ι :=
    rightAnodyneExtensions_unionProd_ι A Λ[1, 1]
      (rightAnodyneExtensions.horn_ι (n := 1) (i := (1 : Fin 2)) (by decide))
  rw [rightAnodyneExtensions_eq_llp] at hU_anodyne
  have : HasLiftingProperty U.ι q := hU_anodyne q hq
  let e₀ : E _⦋0⦌ := yonedaEquiv u
  have hu_eq : u = SSet.const e₀ :=
    (yonedaEquiv.symm_apply_apply u).symm.trans (yonedaEquiv_symm_zero e₀)
  have hq_e₀ : q.app (op ⦋0⦌) e₀ = v.app (op ⦋0⦌) k := by
    have hw := congrArg yonedaEquiv sq.w
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_const] at hw
  let tU : (U : SSet.{u}) ⟶ E := SSet.const e₀
  have hcommU : tU ≫ q = U.ι ≫ (H ≫ v) := by
    have htq : tU ≫ q = SSet.const (v.app (op ⦋0⦌) k) := by
      rw [← hq_e₀]; ext d _; exact NatTrans.naturality_apply q (d.unop.const ⦋0⦌ 0).op e₀
    rw [htq]; symm
    apply (Subcomplex.unionProd.isPushout A Λ[1, 1]).hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, comp_const, horn_one_ι_eq_const 1]
      have h1 : (K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1])) =
          fst K (Λ[1, 1] : SSet.{u}) ≫ ι₁ := by ext : 1 <;> simp [ι₁, comp_const]
      rw [reassoc_of% h1, reassoc_of% hH₁, const_comp, comp_const]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, comp_const]
      have hA : A.ι = stdSimplex.isTerminalObj₀.from (A : SSet.{u}) ≫ SSet.const k := by
        rw [comp_const]
        exact (Subcomplex.range_le_ofSimplex_iff A.ι k).1 (by rintro _ _ ⟨z, rfl⟩; exact z.2)
      have hA' : (A.ι ▷ (Δ[1] : SSet.{u})) =
          (stdSimplex.isTerminalObj₀.from (A : SSet.{u}) ▷ Δ[1]) ≫
            ((SSet.const k : Δ[0] ⟶ K) ▷ Δ[1]) := by rw [← comp_whiskerRight, ← hA]
      rw [reassoc_of% hA', reassoc_of% hHk, const_comp, comp_const]
  let sqU : CommSq tU U.ι q (H ≫ v) := ⟨hcommU⟩
  refine ⟨⟨{ l := ι₀ ≫ sqU.lift
             fac_left := by
               apply yonedaEquiv.injective
               let z₀ : (K ⊗ Δ[1]) _⦋0⦌ := yonedaEquiv (SSet.const k ≫ ι₀)
               have hz₀ : z₀ ∈ (A.unionProd Λ[1, 1]).obj (op ⦋0⦌) := by
                 refine (Subcomplex.mem_unionProd_iff A Λ[1, 1] z₀).2 (Or.inr ?_)
                 rw [Subcomplex.mem_ofSimplex₀_obj_iff, SimplexCategory.const_eq_id, op_id,
                   K.map_id, types_id_apply]
                 have hf : (fst K Δ[1]).app (op ⦋0⦌) z₀ =
                     yonedaEquiv ((SSet.const k ≫ ι₀) ≫ fst K Δ[1]) :=
                   (yonedaEquiv_comp (SSet.const k ≫ ι₀) (fst K Δ[1])).symm
                 change (fst K Δ[1]).app (op ⦋0⦌) z₀ = k
                 rw [hf, Category.assoc, ι₀, lift_fst, Category.comp_id, yonedaEquiv_const]
               let u₀ : (U : SSet.{u}) _⦋0⦌ := ⟨z₀, hz₀⟩
               have hfac := ConcreteCategory.congr_hom
                 (NatTrans.congr_app sqU.fac_left (op ⦋0⦌)) u₀
               have htU_u₀ : tU.app (op ⦋0⦌) u₀ = e₀ := by
                 rw [show tU = SSet.const e₀ from rfl, const_app,
                   SimplexCategory.const_eq_id, op_id, E.map_id]; rfl
               rw [← Category.assoc, yonedaEquiv_comp, hu_eq, yonedaEquiv_const]
               exact hfac.trans htU_u₀
             fac_right := by rw [Category.assoc, sqU.fac_right, reassoc_of% hH₀] }⟩⟩

/-- Any simplicial set `K` possessing a terminal vertex `k : K _⦋0⦌` is weakly contractible. -/
theorem IsTerminalVertex.isWeaklyContractible {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : K.IsTerminalVertex k) : IsWeaklyContractible K := by
  obtain ⟨H, hH₀, hH₁, -⟩ := exists_retraction_cylinder_of_isTerminalVertex hk
  exact isWeaklyContractible_of_homotopy_id_const H hH₀ hH₁

/-- Dually, if `k` is an initial vertex of an arbitrary simplicial set `K`, then the vertex
inclusion `SSet.const k : Δ[0] ⟶ K` is a left anodyne extension. -/
theorem IsInitialVertex.leftAnodyneExtensions_const {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : K.IsInitialVertex k) :
    leftAnodyneExtensions (SSet.const k : Δ[0] ⟶ K) := by
  rw [← rightAnodyneExtensions_op_iff]
  have hk_op : K.op.IsTerminalVertex (K.opObjEquiv.symm k) :=
    (isInitialVertex_iff_isTerminalVertex_op k).1 hk
  have hp : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const k : Δ[0] ⟶ K) =
      SSet.const (K.opObjEquiv.symm k) := by
    have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv =
        yonedaEquiv.symm (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) := by
      apply yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact opObjEquiv.injective (stdSimplex.ext _ _ fun _ ↦ Fin.eq_zero _)
    rw [h0, yonedaEquiv_symm_comp, ← yonedaEquiv_symm_zero (K.opObjEquiv.symm k)]
    congr 1; simp [opFunctor_map, const_app]
  have hw : (stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const (K.opObjEquiv.symm k) =
      opFunctor.map (SSet.const k : Δ[0] ⟶ K) ≫ (Iso.refl (opFunctor.obj K)).hom := by
    rw [Iso.refl_hom, Category.comp_id, ← hp, Iso.hom_inv_id_assoc]
  exact (rightAnodyneExtensions.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk (stdSimplex.opIso ⦋0⦌) (Iso.refl (opFunctor.obj K)) hw)).2
    hk_op.rightAnodyneExtensions_const

/-- Any simplicial set `K` possessing an initial vertex `k : K _⦋0⦌` is weakly contractible. -/
theorem IsInitialVertex.isWeaklyContractible {K : SSet.{u}} {k : K _⦋0⦌}
    (hk : K.IsInitialVertex k) : IsWeaklyContractible K := by
  let pk : Δ[0] ⟶ K := SSet.const k
  have hrlp := (isInitialVertex_iff_rlp_π k).1 hk
  have : Mono pk := mono_const k
  have := hrlp _ (monomorphisms.infer_property pk)
  let id_f : Δ[0] ⟶ coslice pk :=
    coslice.homEquiv.symm ⟨SSet.const k, comp_const (join.inl Δ[0] Δ[0]) k⟩
  have hid_π : id_f ≫ coslice.π pk = pk ≫ 𝟙 K := by
    rw [Category.comp_id, coslice.comp_π, Equiv.apply_symm_apply, comp_const]
  let sq : CommSq id_f pk (coslice.π pk) (𝟙 K) := ⟨hid_π⟩
  let η : join Δ[0] K ⟶ K := (coslice.homEquiv sq.lift).1
  have hη_inl : join.inl Δ[0] K ≫ η = pk := (coslice.homEquiv sq.lift).2
  have hη_inr : join.inr Δ[0] K ≫ η = 𝟙 K := (coslice.comp_π sq.lift).symm.trans sq.fac_right
  let ψ : K ⊗ Δ[1] ⟶ join Δ[0] K :=
    join.homEquiv.symm
      { p := snd K Δ[1]
        left := stdSimplex.isTerminalObj₀.from _
        right := (joinFiber (snd K Δ[1]) 1).ι ≫ fst K Δ[1] }
  have hψ₀ : ι₀ ≫ ψ = stdSimplex.isTerminalObj₀.from K ≫ join.inl Δ[0] K := by
    apply join.homEquiv.injective
    rw [join.homEquiv_comp, join.homEquiv_comp, Equiv.apply_symm_apply]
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
  have hψ₁ : ι₁ ≫ ψ = join.inr Δ[0] K := by
    apply join.homEquiv.injective
    rw [join.homEquiv_comp, Equiv.apply_symm_apply]
    refine JoinData.ext ?_ (fun ⟨m⟩ x hx _ ↦ ?_) (fun ⟨m⟩ x hx hx' ↦ ?_)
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
  exact IsWeaklyContractible.of_homotopy
    (Homotopy.mk' (ψ ≫ η)
      (by rw [reassoc_of% hψ₀, hη_inl, comp_const])
      (by rw [reassoc_of% hψ₁, hη_inr]))

end TerminalInitialAnodyne

/-! ### 2. Right and left anodyne cofinality -/

section AnodyneCofinality

/-- **Right Anodyne Cofinality (Trivial Fibration)**: for a quasicategory `C`, diagram `p : K ⟶ C`,
and right anodyne extension `f : L ⟶ K`, the cocone restriction
`coslice.map f (𝟙 C) _ : coslice p ⟶ coslice (f ≫ p)` is a trivial fibration. -/
theorem rightAnodyneExtensions.rlp_coslice_map {C K L : SSet.{u}} [Quasicategory C]
    (p : K ⟶ C) {f : L ⟶ K} (hf : rightAnodyneExtensions f) :
    (monomorphisms SSet.{u}).rlp
      (coslice.map f (𝟙 C) (by simp) : coslice p ⟶ coslice (f ≫ p)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α : join K (∂Δ[n] : SSet.{u}) ⟶ C := (coslice.homEquiv a).1
  let β : join L Δ[n] ⟶ C := (coslice.homEquiv b).1
  let τ : Δ[n] ⟶ C := join.inr L Δ[n] ≫ β
  have hw : join.map (𝟙 L) ∂Δ[n].ι ≫ β = join.map f (𝟙 (∂Δ[n] : SSet.{u})) ≫ α := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.w.symm
    rwa [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_map_coe, Category.comp_id] at h
  have hα_inr : join.inr K (∂Δ[n] : SSet.{u}) ≫ α = ∂Δ[n].ι ≫ τ := by
    calc join.inr K (∂Δ[n] : SSet.{u}) ≫ α
        = join.inr L (∂Δ[n] : SSet.{u}) ≫ join.map f (𝟙 (∂Δ[n] : SSet.{u})) ≫ α := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = join.inr L (∂Δ[n] : SSet.{u}) ≫ join.map (𝟙 L) ∂Δ[n].ι ≫ β := by rw [hw]
      _ = ∂Δ[n].ι ≫ τ := by rw [join.inr_map_assoc]
  let top_s : L ⟶ slice τ := slice.homEquiv.symm ⟨β, rfl⟩
  let bot_s : K ⟶ slice (∂Δ[n].ι ≫ τ) := slice.homEquiv.symm ⟨α, hα_inr⟩
  let r_s : slice τ ⟶ slice (∂Δ[n].ι ≫ τ) := slice.map ∂Δ[n].ι (𝟙 C) (by simp)
  have sq_s : CommSq top_s f r_s bot_s := ⟨slice.hom_ext (by
    dsimp [top_s, bot_s, r_s]
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id, hw])⟩
  have hr : rightAnodyneExtensions f := hf
  rw [rightAnodyneExtensions_eq_llp] at hr
  have : HasLiftingProperty f r_s := hr r_s RightFibration.mem
  let Φ : join K Δ[n] ⟶ C := (slice.homEquiv sq_s.lift).1
  have hΦ_L : join.map f (𝟙 Δ[n]) ≫ Φ = β := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq_s.fac_left
    rwa [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have hΦ_bd : join.map (𝟙 K) ∂Δ[n].ι ≫ Φ = α := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq_s.fac_right
    rwa [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at h
  have hΦ_inl : join.inl K Δ[n] ≫ Φ = p := by
    calc join.inl K Δ[n] ≫ Φ
        = join.inl K (∂Δ[n] : SSet.{u}) ≫ join.map (𝟙 K) ∂Δ[n].ι ≫ Φ := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = p := by rw [hΦ_bd, (coslice.homEquiv a).2]
  exact ⟨⟨{ l := coslice.homEquiv.symm ⟨Φ, hΦ_inl⟩
            fac_left := coslice.hom_ext (by
              rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hΦ_bd])
            fac_right := coslice.hom_ext (by
              rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id,
                hΦ_L]) }⟩⟩

/-- **Right Anodyne Cofinality (Preservation and Reflection of Colimits)**: along a right anodyne
extension `f : L ⟶ K`, a cocone `c` of `p : K ⟶ C` in a quasicategory `C` is a colimit cocone of `p`
if and only if its restriction along `f` is a colimit cocone of `f ≫ p`. -/
theorem rightAnodyneExtensions.isColimit_iff_isColimit_map {C K L : SSet.{u}} [Quasicategory C]
    {p : K ⟶ C} {f : L ⟶ K} (hf : rightAnodyneExtensions f) (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit p c ↔
      coslice.IsColimit (f ≫ p) ((coslice.map f (𝟙 C) (by simp)).app (op ⦋0⦌) c) := by
  rw [coslice.isColimit_iff, coslice.isColimit_iff]
  exact (isInitialVertex_map_iff_of_rlp_monomorphisms (hf.rlp_coslice_map p) c).symm

/-- **Right Anodyne Cofinality (Lifting of Colimits)**: along a right anodyne extension `f : L ⟶ K`,
every colimit cocone `c₀` of `f ≫ p` in a quasicategory `C` lifts to a colimit cocone `c` of `p`. -/
theorem rightAnodyneExtensions.exists_isColimit_lift {C K L : SSet.{u}} [Quasicategory C]
    {p : K ⟶ C} {f : L ⟶ K} (hf : rightAnodyneExtensions f)
    {c₀ : (coslice (f ≫ p)) _⦋0⦌} (hc₀ : coslice.IsColimit (f ≫ p) c₀) :
    ∃ c : (coslice p) _⦋0⦌,
      (coslice.map f (𝟙 C) (by simp)).app (op ⦋0⦌) c = c₀ ∧ coslice.IsColimit p c := by
  rw [coslice.isColimit_iff] at hc₀
  obtain ⟨c, hc_eq, hc_init⟩ :=
    exists_isInitialVertex_lift_of_rlp_monomorphisms (hf.rlp_coslice_map p) hc₀
  exact ⟨c, hc_eq, (coslice.isColimit_iff c).2 hc_init⟩

/-- **Left Anodyne Cofinality (Trivial Fibration)**: for a quasicategory `C`, diagram `p : K ⟶ C`,
and left anodyne extension `f : L ⟶ K`, the cone restriction
`slice.map f (𝟙 C) _ : slice p ⟶ slice (f ≫ p)` is a trivial fibration. -/
theorem leftAnodyneExtensions.rlp_slice_map {C K L : SSet.{u}} [Quasicategory C]
    (p : K ⟶ C) {f : L ⟶ K} (hf : leftAnodyneExtensions f) :
    (monomorphisms SSet.{u}).rlp
      (slice.map f (𝟙 C) (by simp) : slice p ⟶ slice (f ≫ p)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let α : join (∂Δ[n] : SSet.{u}) K ⟶ C := (slice.homEquiv a).1
  let β : join Δ[n] L ⟶ C := (slice.homEquiv b).1
  let τ : Δ[n] ⟶ C := join.inl Δ[n] L ≫ β
  have hw : join.map ∂Δ[n].ι (𝟙 L) ≫ β = join.map (𝟙 (∂Δ[n] : SSet.{u})) f ≫ α := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq.w.symm
    rwa [slice.homEquiv_comp_coe, slice.homEquiv_comp_map_coe, Category.comp_id] at h
  have hα_inl : join.inl (∂Δ[n] : SSet.{u}) K ≫ α = ∂Δ[n].ι ≫ τ := by
    calc join.inl (∂Δ[n] : SSet.{u}) K ≫ α
        = join.inl (∂Δ[n] : SSet.{u}) L ≫ join.map (𝟙 (∂Δ[n] : SSet.{u})) f ≫ α := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = join.inl (∂Δ[n] : SSet.{u}) L ≫ join.map ∂Δ[n].ι (𝟙 L) ≫ β := by rw [hw]
      _ = ∂Δ[n].ι ≫ τ := by rw [join.inl_map_assoc]
  let top_c : L ⟶ coslice τ := coslice.homEquiv.symm ⟨β, rfl⟩
  let bot_c : K ⟶ coslice (∂Δ[n].ι ≫ τ) := coslice.homEquiv.symm ⟨α, hα_inl⟩
  let r_c : coslice τ ⟶ coslice (∂Δ[n].ι ≫ τ) := coslice.map ∂Δ[n].ι (𝟙 C) (by simp)
  have sq_c : CommSq top_c f r_c bot_c := ⟨coslice.hom_ext (by
    dsimp [top_c, bot_c, r_c]
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id, hw])⟩
  have hl : leftAnodyneExtensions f := hf
  rw [leftAnodyneExtensions_eq_llp] at hl
  have : HasLiftingProperty f r_c := hl r_c LeftFibration.mem
  let Φ : join Δ[n] K ⟶ C := (coslice.homEquiv sq_c.lift).1
  have hΦ_L : join.map (𝟙 Δ[n]) f ≫ Φ = β := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq_c.fac_left
    rwa [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have hΦ_bd : join.map ∂Δ[n].ι (𝟙 K) ≫ Φ = α := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq_c.fac_right
    rwa [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at h
  have hΦ_inr : join.inr Δ[n] K ≫ Φ = p := by
    calc join.inr Δ[n] K ≫ Φ
        = join.inr (∂Δ[n] : SSet.{u}) K ≫ join.map ∂Δ[n].ι (𝟙 K) ≫ Φ := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = p := by rw [hΦ_bd, (slice.homEquiv a).2]
  exact ⟨⟨{ l := slice.homEquiv.symm ⟨Φ, hΦ_inr⟩
            fac_left := slice.hom_ext (by
              rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hΦ_bd])
            fac_right := slice.hom_ext (by
              rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id,
                hΦ_L]) }⟩⟩

/-- **Left Anodyne Cofinality (Preservation and Reflection of Limits)**: along a left anodyne
extension `f : L ⟶ K`, a cone `c` of `p : K ⟶ C` in a quasicategory `C` is a limit cone of `p` if
and only if its restriction along `f` is a limit cone of `f ≫ p`. -/
theorem leftAnodyneExtensions.isLimit_iff_isLimit_map {C K L : SSet.{u}} [Quasicategory C]
    {p : K ⟶ C} {f : L ⟶ K} (hf : leftAnodyneExtensions f) (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔
      slice.IsLimit (f ≫ p) ((slice.map f (𝟙 C) (by simp)).app (op ⦋0⦌) c) := by
  rw [slice.isLimit_iff, slice.isLimit_iff]
  exact (isTerminalVertex_map_iff_of_rlp_monomorphisms (hf.rlp_slice_map p) c).symm

/-- **Left Anodyne Cofinality (Lifting of Limits)**: along a left anodyne extension `f : L ⟶ K`,
every limit cone `c₀` of `f ≫ p` in a quasicategory `C` lifts to a limit cone `c` of `p`. -/
theorem leftAnodyneExtensions.exists_isLimit_lift {C K L : SSet.{u}} [Quasicategory C]
    {p : K ⟶ C} {f : L ⟶ K} (hf : leftAnodyneExtensions f)
    {c₀ : (slice (f ≫ p)) _⦋0⦌} (hc₀ : slice.IsLimit (f ≫ p) c₀) :
    ∃ c : (slice p) _⦋0⦌,
      (slice.map f (𝟙 C) (by simp)).app (op ⦋0⦌) c = c₀ ∧ slice.IsLimit p c := by
  rw [slice.isLimit_iff] at hc₀
  obtain ⟨c, hc_eq, hc_term⟩ :=
    exists_isTerminalVertex_lift_of_rlp_monomorphisms (hf.rlp_slice_map p) hc₀
  exact ⟨c, hc_eq, (slice.isLimit_iff c).2 hc_term⟩

end AnodyneCofinality

/-! ### 3. The final and initial vertex theorems and `[Nontrivial]` witnesses -/

section FinalAndInitialVertexTheorems

/-- Structural edge `p.app (op ⦋0⦌) k ⟶ (coslice.π p).app (op ⦋0⦌) c` of a cocone
`c : (coslice p) _⦋0⦌` at a vertex `k : K _⦋0⦌`. -/
noncomputable def coslice.edgeAt {K C : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌)
    (k : K _⦋0⦌) :
    C.Edge (p.app (op ⦋0⦌) k) ((coslice.π p).app (op ⦋0⦌) c) :=
  let ck : (coslice (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C)) _⦋0⦌ :=
    (coslice.map (p := p) (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C))
      (SSet.const k : Δ[0] ⟶ K) (𝟙 C) (by rw [Category.comp_id, const_comp])).app (op ⦋0⦌) c
  have hπ : (coslice.constObj₀Equiv (p.app (op ⦋0⦌) k) ck).1 =
      (coslice.π p).app (op ⦋0⦌) c := by
    rw [coslice.constObj₀Equiv_apply_fst]
    have hm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coslice.map_π (p := p)
        (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C)) (SSet.const k : Δ[0] ⟶ K) (𝟙 C)
        (by rw [Category.comp_id, const_comp])) (op ⦋0⦌)) c
    dsimp at hm; exact hm
  (coslice.constObj₀Equiv (p.app (op ⦋0⦌) k) ck).2.ofEq rfl hπ

/-- Unfolding equation for the underlying `1`-simplex of `coslice.edgeAt c k`. -/
lemma coslice.edgeAt_def {K C : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    (coslice.edgeAt c k).edge =
      (coslice.constObj₀Equiv (p.app (op ⦋0⦌) k)
        ((coslice.map (p := p) (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C))
          (SSet.const k : Δ[0] ⟶ K) (𝟙 C)
          (by rw [Category.comp_id, const_comp])).app (op ⦋0⦌) c)).2.edge := by rfl

/-- Underlying `1`-simplex of `coslice.edgeAt c k`. -/
@[simp, grind =]
lemma coslice.edgeAt_edge {K C : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌) (k : K _⦋0⦌) :
    (coslice.edgeAt c k).edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
        join.map (SSet.const k : Δ[0] ⟶ K) (𝟙 Δ[0]) ≫ (coslice.objEquiv c).1) := by
  change (coslice.constObj₀Equiv (p.app (op ⦋0⦌) k) _).2.edge = _
  rw [coslice.constObj₀Equiv_apply_snd_edge, coslice.objEquiv_apply, ← yonedaEquiv_symm_comp,
    coslice.homEquiv_comp_map_coe, Category.comp_id, ← coslice.objEquiv_apply]

/-- **Final Vertex Theorem (Existence)**: if `k` is a terminal vertex of `K`, then any diagram
`p : K ⟶ C` into a quasicategory `C` admits a colimit cocone `c` with cone point `p.app (op ⦋0⦌) k`
and identity structural edge `C.σ 0 (p.app (op ⦋0⦌) k)` at `k`. -/
theorem IsTerminalVertex.exists_isColimit_of_diagram {K C : SSet.{u}} [Quasicategory C]
    {k : K _⦋0⦌} (hk : K.IsTerminalVertex k) (p : K ⟶ C) :
    ∃ c : (coslice p) _⦋0⦌,
      coslice.IsColimit p c ∧
        (coslice.π p).app (op ⦋0⦌) c = p.app (op ⦋0⦌) k ∧
        (coslice.edgeAt c k).edge = C.σ 0 (p.app (op ⦋0⦌) k) := by
  let x : C _⦋0⦌ := p.app (op ⦋0⦌) k
  let px : Δ[0] ⟶ C := SSet.const x
  let fk : Δ[0] ⟶ K := SSet.const k
  have hf : rightAnodyneExtensions fk := hk.rightAnodyneExtensions_const
  have hcomp : fk ≫ p = px := const_comp k p
  let eIso : coslice (fk ≫ p) ≅ coslice px := eqToIso (congrArg coslice hcomp)
  let rMap : coslice p ⟶ coslice px :=
    coslice.map fk (𝟙 C) (by rw [Category.comp_id, hcomp])
  have hmap : rMap = coslice.map fk (𝟙 C) (by simp) ≫ eIso.hom :=
    (fun (q : Δ[0] ⟶ C) (hq : fk ≫ p = q) ↦
      show coslice.map fk (𝟙 C) (by rw [Category.comp_id, hq]) =
      coslice.map fk (𝟙 C) (by simp) ≫ (eqToIso (congrArg coslice hq)).hom by
      cases hq; exact (Category.comp_id _).symm) px hcomp
  have hrlp : (monomorphisms SSet.{u}).rlp rMap := by
    rw [hmap]; exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (hf.rlp_coslice_map p)
      (rlp_of_isIso _ _)
  have hid : (coslice px).IsInitialVertex (coslice.idCocone x) :=
    (coslice.isColimit_iff _).1 (coslice.isColimit_idCocone x)
  obtain ⟨c, hc_map, hc_init⟩ := exists_isInitialVertex_lift_of_rlp_monomorphisms hrlp hid
  refine ⟨c, (coslice.isColimit_iff c).2 hc_init, ?_, ?_⟩
  · have hm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coslice.map_π (p := p) (q := px) fk (𝟙 C)
        (by rw [Category.comp_id, hcomp])) (op ⦋0⦌)) c
    dsimp at hm
    exact hm.symm.trans ((congrArg ((coslice.π px).app (op ⦋0⦌)) hc_map).trans
      (coslice.π_app_idCocone x))
  · have hed : (coslice.edgeAt c k).edge =
        (coslice.constObj₀Equiv x (rMap.app (op ⦋0⦌) c)).2.edge := rfl
    rw [hed, hc_map, coslice.constObj₀Equiv_idCocone]; rfl

/-- **Final Vertex Theorem (Characterization)**: if `k` is a terminal vertex of `K`, then for any
diagram `p : K ⟶ C` into a quasicategory `C`, a cocone `c : (coslice p) _⦋0⦌` is a colimit cocone of
`p` if and only if its structural edge `coslice.edgeAt c k` at `k` is an equivalence in `C`. -/
theorem IsTerminalVertex.isColimit_iff_isEquivalence_edgeAt {K C : SSet.{u}} [Quasicategory C]
    {k : K _⦋0⦌} (hk : K.IsTerminalVertex k) {p : K ⟶ C} (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit p c ↔ (coslice.edgeAt c k).IsEquivalence := by
  let x : C _⦋0⦌ := p.app (op ⦋0⦌) k
  let px : Δ[0] ⟶ C := SSet.const x
  let fk : Δ[0] ⟶ K := SSet.const k
  have hf : rightAnodyneExtensions fk := hk.rightAnodyneExtensions_const
  have hcomp : fk ≫ p = px := const_comp k p
  let eIso : coslice (fk ≫ p) ≅ coslice px := eqToIso (congrArg coslice hcomp)
  let rMap : coslice p ⟶ coslice px :=
    coslice.map fk (𝟙 C) (by rw [Category.comp_id, hcomp])
  have hmap : rMap = coslice.map fk (𝟙 C) (by simp) ≫ eIso.hom :=
    (fun (q : Δ[0] ⟶ C) (hq : fk ≫ p = q) ↦
      show coslice.map fk (𝟙 C) (by rw [Category.comp_id, hq]) =
      coslice.map fk (𝟙 C) (by simp) ≫ (eqToIso (congrArg coslice hq)).hom by
      cases hq; exact (Category.comp_id _).symm) px hcomp
  rw [hf.isColimit_iff_isColimit_map c, coslice.isColimit_iff,
    ← isInitialVertex_iff_of_iso eIso _, ← coslice.isColimit_iff]
  have hck : eIso.hom.app (op ⦋0⦌) ((coslice.map fk (𝟙 C) (by simp)).app (op ⦋0⦌) c) =
      rMap.app (op ⦋0⦌) c := by rw [hmap]; rfl
  rw [hck, coslice.isColimit_const_iff]
  exact Edge.isEquivalence_iff_of_edge_eq rfl

/-- Structural edge `(slice.π p).app (op ⦋0⦌) c ⟶ p.app (op ⦋0⦌) k` of a cone `c : (slice p) _⦋0⦌`
at a vertex `k : K _⦋0⦌`. -/
noncomputable def slice.edgeAt {K C : SSet.{u}} {p : K ⟶ C} (c : (slice p) _⦋0⦌)
    (k : K _⦋0⦌) :
    C.Edge ((slice.π p).app (op ⦋0⦌) c) (p.app (op ⦋0⦌) k) :=
  let ck : (slice (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C)) _⦋0⦌ :=
    (slice.map (p := p) (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C))
      (SSet.const k : Δ[0] ⟶ K) (𝟙 C) (by rw [Category.comp_id, const_comp])).app (op ⦋0⦌) c
  have hπ : (slice.constObj₀Equiv (p.app (op ⦋0⦌) k) ck).1 =
      (slice.π p).app (op ⦋0⦌) c := by
    rw [slice.constObj₀Equiv_apply_fst]
    have hm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (slice.map_π (p := p)
        (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C)) (SSet.const k : Δ[0] ⟶ K) (𝟙 C)
        (by rw [Category.comp_id, const_comp])) (op ⦋0⦌)) c
    dsimp at hm; exact hm
  (slice.constObj₀Equiv (p.app (op ⦋0⦌) k) ck).2.ofEq hπ rfl

/-- Unfolding equation for the underlying `1`-simplex of `slice.edgeAt c k`. -/
lemma slice.edgeAt_def {K C : SSet.{u}} {p : K ⟶ C} (c : (slice p) _⦋0⦌) (k : K _⦋0⦌) :
    (slice.edgeAt c k).edge =
      (slice.constObj₀Equiv (p.app (op ⦋0⦌) k)
        ((slice.map (p := p) (q := (SSet.const (p.app (op ⦋0⦌) k) : Δ[0] ⟶ C))
          (SSet.const k : Δ[0] ⟶ K) (𝟙 C)
          (by rw [Category.comp_id, const_comp])).app (op ⦋0⦌) c)).2.edge := by rfl

/-- Underlying `1`-simplex of `slice.edgeAt c k`. -/
@[simp, grind =]
lemma slice.edgeAt_edge {K C : SSet.{u}} {p : K ⟶ C} (c : (slice p) _⦋0⦌) (k : K _⦋0⦌) :
    (slice.edgeAt c k).edge =
      yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
        join.map (𝟙 Δ[0]) (SSet.const k : Δ[0] ⟶ K) ≫ (slice.objEquiv c).1) := by
  change (slice.constObj₀Equiv (p.app (op ⦋0⦌) k) _).2.edge = _
  rw [slice.constObj₀Equiv_apply_snd_edge]
  have h_app : (slice.objEquiv c).1 =
      join.map (yonedaEquiv.symm c) (𝟙 K) ≫ (slice.homEquiv (𝟙 (slice p))).1 := by
    have h := slice.objEquiv_app_coe (𝟙 (slice p)) c
    rwa [NatTrans.id_app, types_id_apply] at h
  rw [slice.objEquiv_app_coe, slice.homEquiv_map_coe, Category.comp_id, ← join.map_comp_assoc,
    Category.comp_id, Category.id_comp,
    show join.map (yonedaEquiv.symm c) (SSet.const k : Δ[0] ⟶ K) =
      join.map (𝟙 Δ[0]) (SSet.const k : Δ[0] ⟶ K) ≫ join.map (yonedaEquiv.symm c) (𝟙 K) by
      rw [← join.map_comp, Category.comp_id, Category.id_comp],
    Category.assoc, ← h_app]

/-- **Initial Vertex Theorem (Existence)**: if `k` is an initial vertex of `K`, then any diagram
`p : K ⟶ C` into a quasicategory `C` admits a limit cone `c` with cone point `p.app (op ⦋0⦌) k` and
identity structural edge `C.σ 0 (p.app (op ⦋0⦌) k)` at `k`. -/
theorem IsInitialVertex.exists_isLimit_of_diagram {K C : SSet.{u}} [Quasicategory C]
    {k : K _⦋0⦌} (hk : K.IsInitialVertex k) (p : K ⟶ C) :
    ∃ c : (slice p) _⦋0⦌,
      slice.IsLimit p c ∧
        (slice.π p).app (op ⦋0⦌) c = p.app (op ⦋0⦌) k ∧
        (slice.edgeAt c k).edge = C.σ 0 (p.app (op ⦋0⦌) k) := by
  let x : C _⦋0⦌ := p.app (op ⦋0⦌) k
  let px : Δ[0] ⟶ C := SSet.const x
  let fk : Δ[0] ⟶ K := SSet.const k
  have hf : leftAnodyneExtensions fk := hk.leftAnodyneExtensions_const
  have hcomp : fk ≫ p = px := const_comp k p
  let eIso : slice (fk ≫ p) ≅ slice px := eqToIso (congrArg slice hcomp)
  let rMap : slice p ⟶ slice px :=
    slice.map fk (𝟙 C) (by rw [Category.comp_id, hcomp])
  have hmap : rMap = slice.map fk (𝟙 C) (by simp) ≫ eIso.hom :=
    (fun (q : Δ[0] ⟶ C) (hq : fk ≫ p = q) ↦ show slice.map fk (𝟙 C) (by rw [Category.comp_id, hq]) =
      slice.map fk (𝟙 C) (by simp) ≫ (eqToIso (congrArg slice hq)).hom by
      cases hq; exact (Category.comp_id _).symm) px hcomp
  have hrlp : (monomorphisms SSet.{u}).rlp rMap := by
    rw [hmap]; exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (hf.rlp_slice_map p)
      (rlp_of_isIso _ _)
  have hid : (slice px).IsTerminalVertex (slice.idCone x) :=
    (slice.isLimit_iff _).1 (slice.isLimit_idCone x)
  obtain ⟨c, hc_map, hc_term⟩ := exists_isTerminalVertex_lift_of_rlp_monomorphisms hrlp hid
  refine ⟨c, (slice.isLimit_iff c).2 hc_term, ?_, ?_⟩
  · have hm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (slice.map_π (p := p) (q := px) fk (𝟙 C)
        (by rw [Category.comp_id, hcomp])) (op ⦋0⦌)) c
    dsimp at hm
    exact hm.symm.trans ((congrArg ((slice.π px).app (op ⦋0⦌)) hc_map).trans
      (slice.π_app_idCone x))
  · have hed : (slice.edgeAt c k).edge =
        (slice.constObj₀Equiv x (rMap.app (op ⦋0⦌) c)).2.edge := rfl
    rw [hed, hc_map, slice.constObj₀Equiv_idCone]; rfl

/-- **Initial Vertex Theorem (Characterization)**: if `k` is an initial vertex of `K`, then for any
diagram `p : K ⟶ C` into a quasicategory `C`, a cone `c : (slice p) _⦋0⦌` is a limit cone of `p` if
and only if its structural edge `slice.edgeAt c k` at `k` is an equivalence in `C`. -/
theorem IsInitialVertex.isLimit_iff_isEquivalence_edgeAt {K C : SSet.{u}} [Quasicategory C]
    {k : K _⦋0⦌} (hk : K.IsInitialVertex k) {p : K ⟶ C} (c : (slice p) _⦋0⦌) :
    slice.IsLimit p c ↔ (slice.edgeAt c k).IsEquivalence := by
  let x : C _⦋0⦌ := p.app (op ⦋0⦌) k
  let px : Δ[0] ⟶ C := SSet.const x
  let fk : Δ[0] ⟶ K := SSet.const k
  have hf : leftAnodyneExtensions fk := hk.leftAnodyneExtensions_const
  have hcomp : fk ≫ p = px := const_comp k p
  let eIso : slice (fk ≫ p) ≅ slice px := eqToIso (congrArg slice hcomp)
  let rMap : slice p ⟶ slice px :=
    slice.map fk (𝟙 C) (by rw [Category.comp_id, hcomp])
  have hmap : rMap = slice.map fk (𝟙 C) (by simp) ≫ eIso.hom :=
    (fun (q : Δ[0] ⟶ C) (hq : fk ≫ p = q) ↦ show slice.map fk (𝟙 C) (by rw [Category.comp_id, hq]) =
      slice.map fk (𝟙 C) (by simp) ≫ (eqToIso (congrArg slice hq)).hom by
      cases hq; exact (Category.comp_id _).symm) px hcomp
  rw [hf.isLimit_iff_isLimit_map c, slice.isLimit_iff,
    ← isTerminalVertex_iff_of_iso eIso _, ← slice.isLimit_iff]
  have hck : eIso.hom.app (op ⦋0⦌) ((slice.map fk (𝟙 C) (by simp)).app (op ⦋0⦌) c) =
      rMap.app (op ⦋0⦌) c := by rw [hmap]; rfl
  rw [hck, slice.isLimit_const_iff]
  exact Edge.isEquivalence_iff_of_edge_eq rfl

/-- Positive and negative `[Nontrivial]` witnesses on `Δ[1]` for anodyne cofinality and the final
and initial vertex theorems: `SSet.const 1 : Δ[0] ⟶ Δ[1]` is right anodyne, `const 0`
is left anodyne (and not right anodyne), and `𝟙 Δ[1]` admits both a colimit cocone at `1` and a
limit cone at `0`, while the non-identity cone `0 ⟶ 1` over `1` is not a limit cone. -/
theorem stdSimplex.final_and_initial_vertex_witnesses :
    let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧
      rightAnodyneExtensions (SSet.const v₁ : Δ[0] ⟶ Δ[1]) ∧
      leftAnodyneExtensions (SSet.const v₀ : Δ[0] ⟶ Δ[1]) ∧
      ¬ rightAnodyneExtensions (SSet.const v₀ : Δ[0] ⟶ Δ[1]) ∧
      (∃ c : (coslice (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌,
        coslice.IsColimit (𝟙 (Δ[1] : SSet.{u})) c ∧
          (coslice.π (𝟙 (Δ[1] : SSet.{u}))).app (op ⦋0⦌) c = v₁) ∧
      (∃ c : (slice (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌,
        slice.IsLimit (𝟙 (Δ[1] : SSet.{u})) c ∧
          (slice.π (𝟙 (Δ[1] : SSet.{u}))).app (op ⦋0⦌) c = v₀) ∧
      (∃ c' : (slice (SSet.const v₁ : Δ[0] ⟶ Δ[1])) _⦋0⦌,
        ¬ slice.IsLimit (SSet.const v₁ : Δ[0] ⟶ Δ[1]) c') := by
  intro v₀ v₁
  have hv₁ : (Δ[1] : SSet.{u}).IsTerminalVertex v₁ := stdSimplex.isTerminalVertex_last 1
  have hv₀ : (Δ[1] : SSet.{u}).IsInitialVertex v₀ := stdSimplex.isInitialVertex_zero 1
  obtain ⟨c_colim, hc_colim, hc_colim_pt, -⟩ :=
    hv₁.exists_isColimit_of_diagram (𝟙 (Δ[1] : SSet.{u}))
  obtain ⟨c_lim, hc_lim, hc_lim_pt, -⟩ :=
    hv₀.exists_isLimit_of_diagram (𝟙 (Δ[1] : SSet.{u}))
  refine ⟨inferInstance, hv₁.rightAnodyneExtensions_const, hv₀.leftAnodyneExtensions_const,
    fun h_ra ↦ ?_, ⟨c_colim, hc_colim, hc_colim_pt⟩, ⟨c_lim, hc_lim, hc_lim_pt⟩, ?_⟩
  · have hcolim₀ := (h_ra.isColimit_iff_isColimit_map c_colim).1 hc_colim
    let f₀ : Δ[0] ⟶ Δ[1] := SSet.const v₀
    let eIso : coslice (f₀ ≫ 𝟙 Δ[1]) ≅ coslice f₀ :=
      eqToIso (congrArg coslice (Category.comp_id f₀))
    let d₀ : (coslice f₀) _⦋0⦌ :=
      eIso.hom.app (op ⦋0⦌) ((coslice.map f₀ (𝟙 Δ[1]) (by simp)).app (op ⦋0⦌) c_colim)
    have hd₀_colim : coslice.IsColimit f₀ d₀ := by
      rw [coslice.isColimit_iff, isInitialVertex_iff_of_iso eIso, ← coslice.isColimit_iff]
      exact hcolim₀
    have hd₀_eq : (coslice.constObj₀Equiv v₀ d₀).2.IsEquivalence :=
      (coslice.isColimit_const_iff d₀).1 hd₀_colim
    have hd₀_tgt : (coslice.constObj₀Equiv v₀ d₀).1 = v₁ := by
      rw [coslice.constObj₀Equiv_apply_fst]
      have hm1 : (coslice.π f₀).app (op ⦋0⦌) d₀ =
          (coslice.π (f₀ ≫ 𝟙 Δ[1])).app (op ⦋0⦌)
            ((coslice.map f₀ (𝟙 Δ[1]) (by simp)).app (op ⦋0⦌) c_colim) := by
        dsimp [d₀, eIso]
        generalize Category.comp_id f₀ = h; cases h; rfl
      have hm2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (coslice.map_π (p := 𝟙 (Δ[1] : SSet.{u})) (q := f₀ ≫ 𝟙 Δ[1])
          f₀ (𝟙 Δ[1]) (by simp)) (op ⦋0⦌)) c_colim
      dsimp at hm2
      exact hm1.trans (hm2.trans hc_colim_pt)
    have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) :=
      ⟨hd₀_eq.invStruct.inv.ofEq hd₀_tgt rfl⟩
    rw [stdSimplex.nonempty_edge_iff] at hne
    exact absurd hne (by decide)
  · let e₀₁ : (Δ[1] : SSet.{u}).Edge v₀ v₁ := Edge.mk (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
    refine ⟨(slice.constObj₀Equiv v₁).symm ⟨v₀, e₀₁⟩, fun hlim ↦ ?_⟩
    rw [slice.isLimit_const_iff, Equiv.apply_symm_apply] at hlim
    have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) := ⟨hlim.invStruct.inv⟩
    rw [stdSimplex.nonempty_edge_iff] at hne
    exact absurd hne (by decide)

end FinalAndInitialVertexTheorems

end SSet
