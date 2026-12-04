module

public import PaperLib.CategoryTheory.InfinityCategory.KanCore
public import PaperLib.CategoryTheory.InfinityCategory.TerminalPermanence
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Mapping-Space Fibers, Trivial-Fibration Invariance, and Binary Product Limits

This module identifies right and left mapping spaces of simplicial sets with slice and coslice
projection fibers, proves the 3-way contractibility equivalence for Kan complexes and the
contractibility of mapping spaces into terminal vertices and out of initial vertices, and
establishes trivial-fibration invariance and binary product decompositions for terminal/initial
vertices and limits/colimits.

## Main declarations

- `SSet.rightMappingSpace.fiberSliceIso`, `SSet.leftMappingSpace.fiberCosliceIso`: canonical
  isomorphisms identifying `X.rightMappingSpace x y` with `SSet.fiber (slice.π (SSet.const y)) x`
  and `X.leftMappingSpace x y` with `SSet.fiber (coslice.π (SSet.const x)) y`.
- `SSet.nonempty_shrinking_to_stdSimplex_zero_iff`,
  `SSet.rlp_monomorphisms_to_stdSimplex_zero_iff_nonempty_shrinking`,
  `SSet.nonempty_shrinking_to_stdSimplex_zero_iff_isWeaklyContractible`,
  `SSet.rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible`,
  `SSet.contractible_kanComplex_tfae`: 3-way contractibility TFAE for Kan complexes.
- `SSet.IsTerminalVertex.rlp_monomorphisms_rightMappingSpace`,
  `SSet.IsTerminalVertex.kanComplex_rightMappingSpace`,
  `SSet.IsTerminalVertex.isWeaklyContractible_rightMappingSpace`,
  `SSet.IsInitialVertex.rlp_monomorphisms_leftMappingSpace`,
  `SSet.IsInitialVertex.kanComplex_leftMappingSpace`,
  `SSet.IsInitialVertex.isWeaklyContractible_leftMappingSpace`: contractibility and Kan-complex
  structure of mapping spaces into terminal vertices and out of initial vertices.
- `SSet.isTerminalVertex_map_iff_of_rlp_monomorphisms`,
  `SSet.exists_isTerminalVertex_lift_of_rlp_monomorphisms`,
  `SSet.isInitialVertex_map_iff_of_rlp_monomorphisms`,
  `SSet.exists_isInitialVertex_lift_of_rlp_monomorphisms`,
  `SSet.isTerminalVertex_tensor_iff`, `SSet.isInitialVertex_tensor_iff`,
  `SSet.slice.prodIso`, `SSet.slice.isLimit_lift_iff`,
  `SSet.coslice.prodIso`, `SSet.coslice.isColimit_lift_iff`: trivial-fibration invariance/lifting
  and binary product decompositions of slices, coslices, limits, and colimits.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

private noncomputable def slice.isoOfIso {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ≅ K) (g : C ≅ D) (h : i.hom ≫ p ≫ g.hom = q) : slice p ≅ slice q where
  hom := slice.map i.hom g.hom h
  inv := slice.map i.inv g.inv (by rw [← h]; simp)
  hom_inv_id := slice.hom_ext (by simp)
  inv_hom_id := slice.hom_ext (by simp)

private noncomputable def opCosliceToSlice {K C : SSet.{u}} (p : K ⟶ C) :
    opFunctor.obj (coslice p) ⟶ slice (opFunctor.map p) :=
  slice.homEquiv.symm
    ⟨(join.opIso K (coslice p)).inv ≫ opFunctor.map (coslice.homEquiv (𝟙 (coslice p))).1, by
      rw [← join.opFunctor_map_inl_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc,
        ← opFunctor.map_comp, (coslice.homEquiv (𝟙 (coslice p))).2]⟩

private lemma opCosliceToSlice_π {K C : SSet.{u}} (p : K ⟶ C) :
    opCosliceToSlice p ≫ slice.π (opFunctor.map p) = opFunctor.map (coslice.π p) := by
  dsimp [opCosliceToSlice]
  rw [slice.comp_π, Equiv.apply_symm_apply, ← join.opFunctor_map_inr_comp_opIso_hom_assoc,
    Iso.hom_inv_id_assoc, ← opFunctor.map_comp, ← coslice.comp_π, Category.id_comp]

private lemma homEquiv_comp_opCosliceToSlice {Y K C : SSet.{u}} (p : K ⟶ C) (F : Y ⟶ coslice p) :
    (slice.homEquiv (opFunctor.map F ≫ opCosliceToSlice p)).1 =
      (join.opIso K Y).inv ≫ opFunctor.map (coslice.homEquiv F).1 := by
  dsimp [opCosliceToSlice]
  rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← cancel_epi (join.opIso K Y).hom,
    Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_id opFunctor K,
    ← join.opFunctor_map_map_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc, ← opFunctor.map_comp,
    ← coslice.homEquiv_comp_coe, Category.comp_id]

private local instance isIso_opCosliceToSlice {K C : SSet.{u}} (p : K ⟶ C) :
    IsIso (opCosliceToSlice p) := by
  refine isIso_of_yoneda_map_bijective _ fun Y ↦ ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
  · dsimp at h
    let f₁' : Y.op ⟶ coslice p := opFunctor.preimage (opFunctorCompOpFunctorIso.hom.app Y ≫ f₁)
    let f₂' : Y.op ⟶ coslice p := opFunctor.preimage (opFunctorCompOpFunctorIso.hom.app Y ≫ f₂)
    have hf₁ : f₁ = opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f₁' := by
      rw [Functor.map_preimage, Iso.inv_hom_id_app_assoc]
    have hf₂ : f₂ = opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f₂' := by
      rw [Functor.map_preimage, Iso.inv_hom_id_app_assoc]
    rw [hf₁, hf₂] at h ⊢; rw [Category.assoc, Category.assoc, cancel_epi] at h
    have h' := congrArg (fun F ↦ (slice.homEquiv F).1) h
    rw [homEquiv_comp_opCosliceToSlice, homEquiv_comp_opCosliceToSlice, cancel_epi] at h'
    rw [coslice.hom_ext (opFunctor.map_injective h')]
  · let τ' : join K Y.op ⟶ C := opFunctor.preimage ((join.opIso K Y.op).hom ≫
      join.map (opFunctorCompOpFunctorIso.hom.app Y) (𝟙 K.op) ≫ (slice.homEquiv g).1)
    have hτ' : join.inl K Y.op ≫ τ' = p := opFunctor.map_injective (by
      dsimp [τ']; rw [opFunctor.map_comp, Functor.map_preimage,
        join.opFunctor_map_inl_comp_opIso_hom_assoc, join.inr_map_assoc, Category.id_comp,
        (slice.homEquiv g).2])
    let f' : Y.op ⟶ coslice p := coslice.homEquiv.symm ⟨τ', hτ'⟩
    refine ⟨opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f', slice.hom_ext ?_⟩
    change (slice.homEquiv ((opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f') ≫
      opCosliceToSlice p)).1 = (slice.homEquiv g).1
    rw [Category.assoc, slice.homEquiv_comp_coe, homEquiv_comp_opCosliceToSlice]; dsimp [f', τ']
    rw [Equiv.apply_symm_apply, Functor.map_preimage, Iso.inv_hom_id_assoc,
      ← join.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]
    change join.map (𝟙 Y) (𝟙 K.op) ≫ (slice.homEquiv g).1 = (slice.homEquiv g).1
    rw [join.map_id, Category.id_comp]

/-! ### 1. Slice-fiber identification and contractibility of mapping spaces -/

section MappingFiberAndContractibility

private lemma inl_comp_stdSimplexIso_zero_hom (n : ℕ) :
    join.inl (Δ[n] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.last (n + 1))) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦
    (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (m := 0) k).trans ?_
  rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]; apply Fin.ext
  change (k : ℕ) = ((Fin.last (n + 1)).succAbove k : ℕ)
  rw [Fin.succAbove, ite_eq_left (Fin.castSucc_lt_last k), Fin.val_castSucc]

private lemma inr_comp_stdSimplexIso_zero_hom (n : ℕ) :
    join.inr (Δ[n] : SSet.{u}) Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun t ↦
    (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) t).trans ?_
  fin_cases t; rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply]; apply Fin.ext; simp

private lemma join_map_stdSimplexIso_zero_hom {n₁ n₂ : ℕ} (f : ⦋n₁⦌ ⟶ ⦋n₂⦌) :
    ((join.stdSimplexIso.{u} n₁ 0).inv ≫ join.map (SSet.stdSimplex.{u}.map f) (𝟙 Δ[0]) ≫
      (join.stdSimplexIso n₂ 0).hom : Δ[n₁ + 1] ⟶ Δ[n₂ + 1]) =
      SSet.stdSimplex.{u}.map (SimplexCategory.joinVertex.map f : ⦋n₁ + 1⦌ ⟶ ⦋n₂ + 1⦌) := by
  obtain ⟨g, hg⟩ : ∃ g : ⦋n₁ + 1⦌ ⟶ ⦋n₂ + 1⦌, SSet.stdSimplex.{u}.map g =
      (join.stdSimplexIso.{u} n₁ 0).inv ≫ join.map (SSet.stdSimplex.{u}.map f) (𝟙 Δ[0]) ≫
        (join.stdSimplexIso n₂ 0).hom := ⟨_, SSet.stdSimplex.map_preimage _⟩
  rw [← hg]; congr 1
  refine SimplexCategory.hom_ext_castSucc_last (m := ⦋n₁⦌) (fun i ↦ ?_) ?_
  · have h1 : SimplexCategory.const ⦋0⦌ ⦋n₁ + 1⦌ i.castSucc ≫ g =
        SimplexCategory.const ⦋0⦌ ⦋n₁⦌ i ≫ f ≫ SimplexCategory.δ (Fin.last (n₂ + 1)) := by
      apply SSet.stdSimplex.{u}.map_injective
      have hconst : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + 1⦌ i.castSucc) =
          SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ i) ≫
            SSet.stdSimplex.{u}.map (SimplexCategory.δ (Fin.last (n₁ + 1))) := by
        rw [← Functor.map_comp]; congr 1; ext t : 3; fin_cases t
        exact (Fin.succAbove_last_apply i).symm
      rw [Functor.map_comp, hg, hconst, ← inl_comp_stdSimplexIso_zero_hom, Category.assoc,
        Category.assoc, Iso.hom_inv_id_assoc, join.inl_map_assoc, inl_comp_stdSimplexIso_zero_hom,
        Functor.map_comp, Functor.map_comp]
    have h1' := congrArg (fun h ↦ h.toOrderHom 0) h1
    change g.toOrderHom i.castSucc = (Fin.last (n₂ + 1)).succAbove (f.toOrderHom i) at h1'
    rw [Fin.succAbove_last_apply] at h1'
    exact h1'.trans (SimplexCategory.joinVertex_map_castSucc f i).symm
  · have h2 : SimplexCategory.const ⦋0⦌ ⦋n₁ + 1⦌ (Fin.last (n₁ + 1)) ≫ g =
        SimplexCategory.const ⦋0⦌ ⦋n₂ + 1⦌ (Fin.last (n₂ + 1)) := by
      apply SSet.stdSimplex.{u}.map_injective
      rw [Functor.map_comp, hg, ← inr_comp_stdSimplexIso_zero_hom, Category.assoc,
        Iso.hom_inv_id_assoc, join.inr_map_assoc, Category.id_comp,
        inr_comp_stdSimplexIso_zero_hom]
    exact (congrArg (fun h ↦ h.toOrderHom 0) h2).trans (SimplexCategory.joinVertex_map_last f).symm

private noncomputable def fiberIsoOfArrowIso {E B E' B' : SSet.{u}} {q : E ⟶ B} {q' : E' ⟶ B'}
    (eE : E ≅ E') (eB : B ≅ B') (hw : eE.hom ≫ q' = q ≫ eB.hom) (b : B _⦋0⦌) :
    (fiber q b : SSet.{u}) ≅ (fiber q' (eB.hom.app (op ⦋0⦌) b) : SSet.{u}) :=
  have h1 : Subcomplex.range ((fiber q b).ι ≫ eE.hom) ≤ fiber q' (eB.hom.app (op ⦋0⦌) b) := by
    rw [range_le_fiber_iff, Category.assoc, hw, ← Category.assoc,
      show (fiber q b).ι ≫ q = SSet.const b from
        (range_le_fiber_iff _ q b).1 (by rintro _ _ ⟨z, rfl⟩; exact z.2)]
    ext d _; exact NatTrans.naturality_apply eB.hom (d.unop.const ⦋0⦌ 0).op b
  have h2 : Subcomplex.range ((fiber q' (eB.hom.app (op ⦋0⦌) b)).ι ≫ eE.inv) ≤ fiber q b := by
    have hwinv : eE.inv ≫ q = q' ≫ eB.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, eB.hom_inv_id, Category.comp_id]
    rw [range_le_fiber_iff, Category.assoc, hwinv, ← Category.assoc,
      show (fiber q' (eB.hom.app (op ⦋0⦌) b)).ι ≫ q' = _ from
        (range_le_fiber_iff _ q' _).1 (by rintro _ _ ⟨z, rfl⟩; exact z.2)]
    ext d _; exact (NatTrans.naturality_apply eB.inv (d.unop.const ⦋0⦌ 0).op _).trans
      (congrArg (B.map _) (Iso.hom_inv_id_app_apply eB (op ⦋0⦌) b))
  { hom := Subcomplex.lift ((fiber q b).ι ≫ eE.hom) h1
    inv := Subcomplex.lift ((fiber q' (eB.hom.app (op ⦋0⦌) b)).ι ≫ eE.inv) h2
    hom_inv_id := by
      rw [← cancel_mono (fiber q b).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
        Category.assoc, eE.hom_inv_id, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (fiber q' _).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
        Category.assoc, eE.inv_hom_id, Category.comp_id, Category.id_comp] }

namespace rightMappingSpace

private def coeSimplex {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌) : X _⦋n + 1⦌ := s.1

/-- Explicit `n`-simplex of `fiber (slice.π (SSet.const y)) x` attached to an `n`-simplex of
`X.rightMappingSpace x y`. -/
noncomputable def toFiberSliceSimplex {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x : SSet.{u}) _⦋n⦌ :=
  have hs := (mem_rightMappingSpace_iff (coeSimplex s)).1 s.2
  ⟨slice.objEquiv.symm ⟨(join.stdSimplexIso n 0).hom ≫
      (yonedaEquiv (X := X) (n := ⦋n + 1⦌)).symm (coeSimplex s), by
    rw [reassoc_of% inr_comp_stdSimplexIso_zero_hom,
      yonedaEquiv_symm_naturality_left (X := X) _ (coeSimplex s), hs.2, yonedaEquiv_symm_zero]⟩, by
    rw [mem_fiber_iff, slice.π_app, Equiv.apply_symm_apply,
      reassoc_of% inl_comp_stdSimplexIso_zero_hom,
      ← yonedaEquiv_naturality (SimplexCategory.δ (Fin.last (n + 1)))
        ((yonedaEquiv (X := X) (n := ⦋n + 1⦌)).symm (coeSimplex s)),
      Equiv.apply_symm_apply, ← SimplicialObject.δ_def, hs.1]⟩

/-- Underlying join map of `rightMappingSpace.toFiberSliceSimplex`. -/
@[simp]
lemma objEquiv_toFiberSliceSimplex_coe {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (s : (X.rightMappingSpace x y).obj (op ⦋n⦌)) :
    (slice.objEquiv (toFiberSliceSimplex s).1).1 =
      (join.stdSimplexIso n 0).hom ≫
        (yonedaEquiv (X := X) (n := ⦋n + 1⦌)).symm (s.1 : X _⦋n + 1⦌) :=
  congrArg Subtype.val (Equiv.apply_symm_apply slice.objEquiv _)

/-- Explicit `n`-simplex of `X.rightMappingSpace x y` attached to an `n`-simplex of
`fiber (slice.π (SSet.const y)) x`. -/
noncomputable def ofFiberSliceSimplex {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (σ : (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x : SSet.{u}) _⦋n⦌) :
    (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌ :=
  ⟨((yonedaEquiv (X := X) (n := ⦋n + 1⦌)) ((join.stdSimplexIso n 0).inv ≫ (slice.objEquiv σ.1).1) :
      X _⦋n + 1⦌), by
    have hπ : yonedaEquiv (join.inl Δ[n] Δ[0] ≫ (slice.objEquiv σ.1).1) =
        X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x := by
      simpa only [mem_fiber_iff, slice.π_app] using σ.2
    refine (mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hδ : stdSimplex.δ (Fin.last (n + 1)) ≫ (join.stdSimplexIso.{u} n 0).inv =
          join.inl Δ[n] Δ[0] := by rw [Iso.comp_inv_eq, inl_comp_stdSimplexIso_zero_hom]; rfl
      rw [hδ, hπ]
    · rw [yonedaEquiv_naturality, ← Category.assoc]
      have hc : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) ≫
          (join.stdSimplexIso.{u} n 0).inv = join.inr Δ[n] Δ[0] := by
        rw [Iso.comp_inv_eq, inr_comp_stdSimplexIso_zero_hom]
      rw [hc, (slice.objEquiv σ.1).2, yonedaEquiv_const]⟩

/-- Underlying `(n + 1)`-simplex of `rightMappingSpace.ofFiberSliceSimplex`. -/
@[simp]
lemma ofFiberSliceSimplex_coe {X : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}
    (σ : (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x).obj (op ⦋n⦌)) :
    ((ofFiberSliceSimplex σ).1 : X _⦋n + 1⦌) =
      (yonedaEquiv (X := X) (n := ⦋n + 1⦌)) ((join.stdSimplexIso n 0).inv ≫
        (slice.objEquiv σ.1).1) := by rfl

/-- Levelwise equivalence between `n`-simplices of `X.rightMappingSpace x y` and `n`-simplices of
`fiber (slice.π (SSet.const y)) x`. -/
noncomputable def fiberSliceObjEquiv {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌ ≃
      (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x : SSet.{u}) _⦋n⦌ where
  toFun := toFiberSliceSimplex
  invFun := ofFiberSliceSimplex
  left_inv s := by
    apply Subtype.ext
    change coeSimplex (ofFiberSliceSimplex (toFiberSliceSimplex s)) = coeSimplex s
    rw [show coeSimplex (ofFiberSliceSimplex (toFiberSliceSimplex s)) =
      (yonedaEquiv (X := X) (n := ⦋n + 1⦌)) ((join.stdSimplexIso n 0).inv ≫
        (slice.objEquiv (toFiberSliceSimplex s).1).1) from rfl,
      objEquiv_toFiberSliceSimplex_coe, Iso.inv_hom_id_assoc]
    exact Equiv.apply_symm_apply (yonedaEquiv (X := X) (n := ⦋n + 1⦌)) (coeSimplex s)
  right_inv σ := by
    apply Subtype.ext; refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [objEquiv_toFiberSliceSimplex_coe, ofFiberSliceSimplex_coe, Equiv.symm_apply_apply,
      Iso.hom_inv_id_assoc]

/-- Canonical isomorphism of simplicial sets identifying `X.rightMappingSpace x y` with the fiber
over `x` of the slice projection `slice.π (SSet.const y) : X_{/y} ⟶ X`. -/
noncomputable def fiberSliceIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    (X.rightMappingSpace x y : SSet.{u}) ≅
      (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x : SSet.{u}) :=
  NatIso.ofComponents
    (fun d ↦
      eqToIso (congrArg (X.rightMappingSpace x y : SSet.{u}).obj
        (congrArg op d.unop.mk_len.symm)) ≪≫
      (fiberSliceObjEquiv x y d.unop.len).toIso ≪≫
      eqToIso (congrArg (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x : SSet.{u}).obj
        (congrArg op d.unop.mk_len)))
    (by
      rintro ⟨m₁⟩ ⟨m₂⟩ f
      cases m₁ using SimplexCategory.rec with | _ n₁ =>
      cases m₂ using SimplexCategory.rec with | _ n₂ =>
      ext s; apply Subtype.ext; refine slice.objEquiv.injective (Subtype.ext ?_)
      change (slice.objEquiv (toFiberSliceSimplex
          (((X.rightMappingSpace x y : SSet.{u}).map f) s)).1).1 =
        (slice.objEquiv ((slice (SSet.const y : Δ[0] ⟶ X)).map f (toFiberSliceSimplex s).1)).1
      rw [slice.objEquiv_map_coe, objEquiv_toFiberSliceSimplex_coe,
        objEquiv_toFiberSliceSimplex_coe, ← cancel_epi (join.stdSimplexIso n₂ 0).inv,
        Iso.inv_hom_id_assoc, reassoc_of% (join_map_stdSimplexIso_zero_hom f.unop)]
      exact (yonedaEquiv_symm_naturality_left (X := X)
        (SimplexCategory.joinVertex.map f.unop : ⦋n₂ + 1⦌ ⟶ ⦋n₁ + 1⦌) (coeSimplex s)).symm)

/-- Unfolding equation for `rightMappingSpace.fiberSliceIso` on `n`-simplices. -/
lemma fiberSliceIso_def {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ) :
    (fiberSliceIso x y).app (op ⦋n⦌) = (fiberSliceObjEquiv x y n).toIso := by ext s; rfl

/-- Evaluation of `(rightMappingSpace.fiberSliceIso x y).hom` on an `n`-simplex. -/
@[simp]
lemma fiberSliceIso_hom_app {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (s : (X.rightMappingSpace x y).obj (op ⦋n⦌)) :
    dsimp% (fiberSliceIso x y).hom.app (op ⦋n⦌) s = toFiberSliceSimplex s := by rfl

/-- Evaluation of `(rightMappingSpace.fiberSliceIso x y).inv` on an `n`-simplex. -/
@[simp]
lemma fiberSliceIso_inv_app {X : SSet.{u}} (x y : X _⦋0⦌) {n : ℕ}
    (σ : (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x).obj (op ⦋n⦌)) :
    dsimp% (fiberSliceIso x y).inv.app (op ⦋n⦌) σ = ofFiberSliceSimplex σ := by rfl

/-- On vertices, `(fiberSliceIso x y).inv` sends a cone in the fiber over `x` to the edge
`(join.stdSimplexIso 0 0).inv ≫ τ` from `x` to `y`. -/
lemma obj₀Equiv_fiberSliceIso_inv_app {X : SSet.{u}} (x y : X _⦋0⦌)
    (σ : (fiber (slice.π (SSet.const y : Δ[0] ⟶ X)) x).obj (op ⦋0⦌)) :
    dsimp% (obj₀Equiv ((fiberSliceIso x y).inv.app (op ⦋0⦌) σ)).edge =
      (yonedaEquiv (X := X) (n := ⦋1⦌)) ((join.stdSimplexIso 0 0).inv ≫
        (slice.objEquiv σ.1).1) := by
  rw [fiberSliceIso_inv_app, obj₀Equiv_apply_edge, ofFiberSliceSimplex_coe]

end rightMappingSpace

namespace leftMappingSpace

private noncomputable def opFiberIso {E B : SSet.{u}} (q : E ⟶ B) (b : B _⦋0⦌) :
    opFunctor.obj (fiber q b : SSet.{u}) ≅
      (fiber (opFunctor.map q) (B.opObjEquiv.symm b) : SSet.{u}) :=
  NatIso.ofComponents
    (fun d ↦ opObjEquiv.toIso ≪≫
      (Equiv.subtypeEquiv opObjEquiv.symm (fun s ↦ by
        rw [mem_fiber_iff, mem_fiber_iff, opFunctor_map, Equiv.apply_symm_apply, op_map]
        change q.app d s = B.map (d.unop.const ⦋0⦌ 0).op b ↔
          B.opObjEquiv.symm (q.app d s) =
            B.opObjEquiv.symm (B.map (SimplexCategory.rev.map (d.unop.const ⦋0⦌ 0)).op
              (B.opObjEquiv (B.opObjEquiv.symm b)))
        have hrev : SimplexCategory.rev.map (d.unop.const ⦋0⦌ 0) = d.unop.const ⦋0⦌ 0 := by
          ext t : 3
          exact Fin.ext ((Nat.lt_one_iff.1 (Fin.isLt _)).trans
            (Nat.lt_one_iff.1 (Fin.isLt _)).symm)
        rw [Equiv.apply_symm_apply, B.opObjEquiv.symm.injective.eq_iff, hrev])).toIso)
    (by intro _ _ _; ext s; apply Subtype.ext; simp [op_map])

/-- Auxiliary opposite identification between `opFunctor.obj (fiber (coslice.π (SSet.const x)) y)`
and `fiber (slice.π (SSet.const (X.opObjEquiv.symm x))) (X.opObjEquiv.symm y)`. -/
noncomputable def opFiberCosliceIsoSlice {X : SSet.{u}} (x y : X _⦋0⦌) :
    opFunctor.obj (fiber (coslice.π (SSet.const x : Δ[0] ⟶ X)) y : SSet.{u}) ≅
      (fiber (slice.π (SSet.const (X.opObjEquiv.symm x) : Δ[0] ⟶ X.op))
        (X.opObjEquiv.symm y) : SSet.{u}) := by
  let p : Δ[0] ⟶ X := SSet.const x
  have hp : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map p ≫ 𝟙 X.op =
      SSet.const (X.opObjEquiv.symm x) := by
    rw [Category.comp_id]
    have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv =
        yonedaEquiv.symm (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) := by
      apply yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact opObjEquiv.injective (stdSimplex.ext _ _ fun _ ↦ Fin.eq_zero _)
    rw [h0, yonedaEquiv_symm_comp, ← yonedaEquiv_symm_zero (X.opObjEquiv.symm x)]
    congr 1; simp [p, opFunctor_map, const_app]
  let eSlice : opFunctor.obj (coslice p) ≅ slice (SSet.const (X.opObjEquiv.symm x)) :=
    asIso (opCosliceToSlice p) ≪≫ slice.isoOfIso (stdSimplex.opIso ⦋0⦌).symm (Iso.refl X.op) hp
  have hcomm : eSlice.hom ≫ slice.π (SSet.const (X.opObjEquiv.symm x)) =
      opFunctor.map (coslice.π p) ≫ (Iso.refl X.op).hom := by
    dsimp [eSlice, slice.isoOfIso]
    rw [Category.comp_id, Category.assoc, slice.map_π, Category.comp_id, opCosliceToSlice_π]
  exact opFiberIso (coslice.π p) y ≪≫ fiberIsoOfArrowIso eSlice (Iso.refl X.op) hcomm _

/-- Canonical isomorphism of simplicial sets identifying `X.leftMappingSpace x y` with the fiber
over `y` of the coslice projection `coslice.π (SSet.const x) : X_{x/} ⟶ X`. -/
noncomputable def fiberCosliceIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    X.leftMappingSpace x y ≅
      (fiber (coslice.π (SSet.const x : Δ[0] ⟶ X)) y : SSet.{u}) :=
  opFunctor.mapIso (rightMappingSpace.fiberSliceIso (X.opObjEquiv.symm y) (X.opObjEquiv.symm x) ≪≫
    (opFiberCosliceIsoSlice x y).symm) ≪≫
    opFunctorCompOpFunctorIso.app (fiber (coslice.π (SSet.const x : Δ[0] ⟶ X)) y : SSet.{u})

/-- Unfolding equation for `leftMappingSpace.fiberCosliceIso`. -/
lemma fiberCosliceIso_def {X : SSet.{u}} (x y : X _⦋0⦌) :
    fiberCosliceIso x y =
      opFunctor.mapIso
        (rightMappingSpace.fiberSliceIso (X.opObjEquiv.symm y) (X.opObjEquiv.symm x) ≪≫
          (opFiberCosliceIsoSlice x y).symm) ≪≫
        opFunctorCompOpFunctorIso.app
          (fiber (coslice.π (SSet.const x : Δ[0] ⟶ X)) y : SSet.{u}) := by rfl

/-- Every vertex in the image of `(fiberCosliceIso x y).hom` projects to `y` under `coslice.π`. -/
lemma fiberCosliceIso_hom_app_zero_π {X : SSet.{u}} (x y : X _⦋0⦌)
    (s : (X.leftMappingSpace x y) _⦋0⦌) :
    (coslice.π (SSet.const x : Δ[0] ⟶ X)).app (op ⦋0⦌)
        (((fiberCosliceIso x y).hom.app (op ⦋0⦌) s).1) = y := by
  simpa [SimplexCategory.const_eq_id] using
    (mem_fiber_iff (coslice.π (SSet.const x : Δ[0] ⟶ X)) y _).1
      (((fiberCosliceIso x y).hom.app (op ⦋0⦌) s).2)

/-- Simp normal form of `fiberCosliceIso_hom_app_zero_π`: the right join vertex of the cocone
associated to `s : (X.leftMappingSpace x y) _⦋0⦌` is `y`. -/
@[simp]
lemma yonedaEquiv_inr_fiberCosliceIso_hom_app_zero {X : SSet.{u}} (x y : X _⦋0⦌)
    (s : (X.leftMappingSpace x y) _⦋0⦌) :
    dsimp% yonedaEquiv (join.inr Δ[0] Δ[0] ≫
      (coslice.objEquiv (((fiberCosliceIso x y).hom.app (op ⦋0⦌) s).1)).1) = y := by
  rw [← coslice.π_app]
  exact fiberCosliceIso_hom_app_zero_π x y s

end leftMappingSpace

/-! ### 1(b)–(c). Contractibility of Kan complexes and mapping spaces -/

/-- A shrinking of the unique morphism `K ⟶ Δ[0]` is equivalent to a vertex `k₀ : K _⦋0⦌` together
with a simplicial homotopy from `SSet.const k₀` to `𝟙 K`. -/
theorem nonempty_shrinking_to_stdSimplex_zero_iff (K : SSet.{u}) :
    Nonempty (Shrinking (stdSimplex.isTerminalObj₀.from K)) ↔
      ∃ k₀ : K _⦋0⦌, Nonempty (Homotopy (SSet.const k₀) (𝟙 K)) := by
  refine ⟨fun ⟨sh⟩ ↦ ?_, fun ⟨k₀, ⟨H⟩⟩ ↦ ?_⟩
  · let k₀ : K _⦋0⦌ := sh.section_.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hconst : stdSimplex.isTerminalObj₀.from K ≫ sh.section_ = SSet.const k₀ := by
      ext ⟨m⟩ z; cases m using SimplexCategory.rec with | _ n =>
      have hz : (stdSimplex.isTerminalObj₀.from K).app (op ⦋n⦌) z =
          (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
            (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.ext _ _ fun _ ↦ Fin.eq_zero _
      change sh.section_.app (op ⦋n⦌)
        ((stdSimplex.isTerminalObj₀.from K).app (op ⦋n⦌) z) =
          K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op k₀
      rw [hz, NatTrans.naturality_apply]
    exact ⟨k₀, ⟨hconst ▸ sh.homotopy⟩⟩
  · exact ⟨{ section_ := SSet.const k₀
             section_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
             homotopy := (comp_const (stdSimplex.isTerminalObj₀.from K) k₀).symm ▸ H
             homotopy_h_comp := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩

/-- For any Kan complex `K`, the unique morphism `K ⟶ Δ[0]` is a trivial fibration if and only if it
admits a shrinking. -/
theorem rlp_monomorphisms_to_stdSimplex_zero_iff_nonempty_shrinking (K : SSet.{u})
    [KanComplex K] :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from K) ↔
      Nonempty (Shrinking (stdSimplex.isTerminalObj₀.from K)) := by
  have : Fibration (stdSimplex.isTerminalObj₀.from K) :=
    (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from K)
      stdSimplex.isTerminalObj₀).1 ‹_›
  rw [rlp_monomorphisms_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩

/-- For any Kan complex `K`, the unique morphism `K ⟶ Δ[0]` admits a shrinking if and only if `K` is
weakly contractible. -/
theorem nonempty_shrinking_to_stdSimplex_zero_iff_isWeaklyContractible (K : SSet.{u})
    [KanComplex K] :
    Nonempty (Shrinking (stdSimplex.isTerminalObj₀.from K)) ↔ IsWeaklyContractible K := by
  rw [nonempty_shrinking_to_stdSimplex_zero_iff]
  exact ⟨fun ⟨_, ⟨H⟩⟩ ↦ IsWeaklyContractible.of_homotopy H,
    fun _ ↦ IsWeaklyContractible.exists_homotopy_const (𝟙 K)⟩

/-- For any Kan complex `K`, the unique morphism `K ⟶ Δ[0]` is a trivial fibration if and only if
`K` is weakly contractible. -/
theorem rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible (K : SSet.{u})
    [KanComplex K] :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from K) ↔ IsWeaklyContractible K :=
  (rlp_monomorphisms_to_stdSimplex_zero_iff_nonempty_shrinking K).trans
    (nonempty_shrinking_to_stdSimplex_zero_iff_isWeaklyContractible K)

/-- **3-Way Contractibility Criterion for Kan Complexes**: for a Kan complex `K`, (1) the unique map
`K ⟶ Δ[0]` has the right lifting property against all monomorphisms, (2) `K ⟶ Δ[0]` admits a
shrinking homotopy, and (3) `K` is weakly contractible are equivalent. -/
theorem contractible_kanComplex_tfae (K : SSet.{u}) [KanComplex K] :
    List.TFAE
      [(monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from K),
       Nonempty (Shrinking (stdSimplex.isTerminalObj₀.from K)),
       IsWeaklyContractible K] := by
  tfae_have 1 ↔ 2 := rlp_monomorphisms_to_stdSimplex_zero_iff_nonempty_shrinking K
  tfae_have 2 ↔ 3 := nonempty_shrinking_to_stdSimplex_zero_iff_isWeaklyContractible K
  tfae_finish

private lemma rlp_monomorphisms_to_stdSimplex_zero_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from X) ↔
      (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from Y) :=
  (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk e (Iso.refl Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private lemma rlp_monomorphisms_fiber_to_stdSimplex_zero {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (monomorphisms SSet.{u}).rlp q) (b : B _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (fiber q b : SSet.{u})) := by
  have hfib : fiber q b = (Subcomplex.ofSimplex b).preimage q := by
    ext d s
    rw [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_ofSimplex₀_obj_iff]
  rw [hfib]
  have hfrom : (monomorphisms SSet.{u}).rlp ((Subcomplex.ofSimplex b).fromPreimage q) := by
    intro P Q i hi; have := hq i hi
    exact Subcomplex.hasLiftingProperty_fromPreimage i q (Subcomplex.ofSimplex b)
  let eB : (Subcomplex.ofSimplex b : SSet.{u}) ≅ Δ[0] :=
    IsTerminal.uniqueUpToIso (Subcomplex.isTerminalOfSimplex b) stdSimplex.isTerminalObj₀
  rw [show stdSimplex.isTerminalObj₀.from ((Subcomplex.ofSimplex b).preimage q : SSet.{u}) =
    (Subcomplex.ofSimplex b).fromPreimage q ≫ eB.hom from stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hfrom (rlp_of_isIso _ _)

/-- If `y` is a terminal vertex of an arbitrary simplicial set `X`, then for every vertex `x` of `X`
the unique map `X.rightMappingSpace x y ⟶ Δ[0]` is a trivial fibration. -/
theorem IsTerminalVertex.rlp_monomorphisms_rightMappingSpace {X : SSet.{u}} {y : X _⦋0⦌}
    (hy : X.IsTerminalVertex y) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (X.rightMappingSpace x y : SSet.{u})) :=
  (rlp_monomorphisms_to_stdSimplex_zero_of_iso (rightMappingSpace.fiberSliceIso x y)).2
    (rlp_monomorphisms_fiber_to_stdSimplex_zero ((isTerminalVertex_iff_rlp_π y).1 hy) x)

/-- If `y` is a terminal vertex of an arbitrary simplicial set `X`, then for every vertex `x` of `X`
the right mapping space `X.rightMappingSpace x y` is a Kan complex. -/
theorem IsTerminalVertex.kanComplex_rightMappingSpace {X : SSet.{u}} {y : X _⦋0⦌}
    (hy : X.IsTerminalVertex y) (x : X _⦋0⦌) :
    KanComplex (X.rightMappingSpace x y : SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from (X.rightMappingSpace x y : SSet.{u}))
    stdSimplex.isTerminalObj₀).2 ((rlp_monomorphisms_iff.1
      (hy.rlp_monomorphisms_rightMappingSpace x)).1)

/-- If `y` is a terminal vertex of an arbitrary simplicial set `X`, then for every vertex `x` of `X`
the right mapping space `X.rightMappingSpace x y` is weakly contractible. -/
theorem IsTerminalVertex.isWeaklyContractible_rightMappingSpace {X : SSet.{u}} {y : X _⦋0⦌}
    (hy : X.IsTerminalVertex y) (x : X _⦋0⦌) :
    IsWeaklyContractible (X.rightMappingSpace x y : SSet.{u}) :=
  have := hy.kanComplex_rightMappingSpace x
  (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible _).1
    (hy.rlp_monomorphisms_rightMappingSpace x)

/-- Dually, if `x` is an initial vertex of an arbitrary simplicial set `X`, then for every vertex
`y` of `X` the unique map `X.leftMappingSpace x y ⟶ Δ[0]` is a trivial fibration. -/
theorem IsInitialVertex.rlp_monomorphisms_leftMappingSpace {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from (X.leftMappingSpace x y)) :=
  (rlp_monomorphisms_to_stdSimplex_zero_of_iso (leftMappingSpace.fiberCosliceIso x y)).2
    (rlp_monomorphisms_fiber_to_stdSimplex_zero ((isInitialVertex_iff_rlp_π x).1 hx) y)

/-- If `x` is an initial vertex of an arbitrary simplicial set `X`, then for every vertex `y` of `X`
the left mapping space `X.leftMappingSpace x y` is a Kan complex. -/
theorem IsInitialVertex.kanComplex_leftMappingSpace {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (y : X _⦋0⦌) :
    KanComplex (X.leftMappingSpace x y) :=
  (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from (X.leftMappingSpace x y))
    stdSimplex.isTerminalObj₀).2 ((rlp_monomorphisms_iff.1
      (hx.rlp_monomorphisms_leftMappingSpace y)).1)

/-- If `x` is an initial vertex of an arbitrary simplicial set `X`, then for every vertex `y` of `X`
the left mapping space `X.leftMappingSpace x y` is weakly contractible. -/
theorem IsInitialVertex.isWeaklyContractible_leftMappingSpace {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (y : X _⦋0⦌) :
    IsWeaklyContractible (X.leftMappingSpace x y) :=
  have := hx.kanComplex_leftMappingSpace y
  (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible _).1
    (hx.rlp_monomorphisms_leftMappingSpace y)

/-- Positive and negative `[Nontrivial]` witnesses on `Δ[1]`: `rightMappingSpace 0 1` and
`leftMappingSpace 0 1` are weakly contractible Kan complexes, whereas `rightMappingSpace 1 0` is
empty and therefore not weakly contractible. -/
theorem stdSimplex.contractible_mappingSpace_witnesses :
    let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧
      IsWeaklyContractible ((Δ[1] : SSet.{u}).rightMappingSpace v₀ v₁ : SSet.{u}) ∧
      IsWeaklyContractible ((Δ[1] : SSet.{u}).leftMappingSpace v₀ v₁) ∧
      ¬ IsWeaklyContractible ((Δ[1] : SSet.{u}).rightMappingSpace v₁ v₀ : SSet.{u}) := by
  intro v₀ v₁
  refine ⟨inferInstance,
    (stdSimplex.isTerminalVertex_last 1).isWeaklyContractible_rightMappingSpace v₀,
    (stdSimplex.isInitialVertex_zero 1).isWeaklyContractible_leftMappingSpace v₁, fun h ↦ ?_⟩
  obtain ⟨s⟩ := h.nonempty
  have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) := ⟨rightMappingSpace.obj₀Equiv s⟩
  rw [stdSimplex.nonempty_edge_iff] at hne; exact absurd hne (by decide)

end MappingFiberAndContractibility

/-! ### 2. Trivial-fibration invariance and product decomposition of limits and colimits -/

section TrivialFibrationAndProducts

/-- For any boundary map `σ₀ : ∂Δ[n + 1] ⟶ X`, the last vertex of its `0`-th face
`boundary.ι 0 ≫ σ₀` agrees with the image under `σ₀` of `boundary.vertex n (Fin.last (n + 1))`. -/
lemma boundary_last_vertex_eq {X : SSet.{u}} {n : ℕ} (σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op (yonedaEquiv (boundary.ι 0 ≫ σ₀)) =
      σ₀.app (op ⦋0⦌) (boundary.vertex n (Fin.last (n + 1))) := by
  rw [yonedaEquiv_comp, ← NatTrans.naturality_apply, boundary.map_const_yonedaEquiv_ι]; congr 2

/-- Along any trivial fibration `q : E ⟶ B` between arbitrary simplicial sets, a vertex `e` of `E`
is terminal if and only if its image `q.app (op ⦋0⦌) e` is terminal in `B`. -/
theorem isTerminalVertex_map_iff_of_rlp_monomorphisms {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (monomorphisms SSet.{u}).rlp q) (e : E _⦋0⦌) :
    B.IsTerminalVertex (q.app (op ⦋0⦌) e) ↔ E.IsTerminalVertex e := by
  rw [isTerminalVertex_iff, isTerminalVertex_iff]
  refine ⟨fun hb n σ₀ hlast ↦ ?_, fun he n τ₀ hlast_b ↦ ?_⟩
  · obtain ⟨τ, hτ⟩ := hb (σ₀ ≫ q) (by
      rw [← Category.assoc, yonedaEquiv_comp, ← NatTrans.naturality_apply q, hlast])
    have := hq _ (monomorphisms.infer_property ∂Δ[n + 1].ι)
    exact ⟨(CommSq.mk hτ : CommSq σ₀ ∂Δ[n + 1].ι q τ).lift, (CommSq.fac_left _).symm⟩
  · let v_last : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundary.vertex n (Fin.last (n + 1))
    let V : (∂Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex v_last
    let t_V : (V : SSet.{u}) ⟶ E := SSet.const e
    have hv_b : τ₀.app (op ⦋0⦌) v_last = q.app (op ⦋0⦌) e :=
      (boundary_last_vertex_eq τ₀).symm.trans hlast_b
    have hcomm_V : t_V ≫ q = V.ι ≫ τ₀ := by
      have h1 : t_V ≫ q = SSet.const (q.app (op ⦋0⦌) e) := by
        ext d _; exact NatTrans.naturality_apply q (d.unop.const ⦋0⦌ 0).op e
      have h2 : V.ι ≫ τ₀ = SSet.const (q.app (op ⦋0⦌) e) := by
        rw [← Subcomplex.range_le_ofSimplex_iff]
        rintro d _ ⟨⟨z, hz⟩, rfl⟩; rw [Subcomplex.mem_ofSimplex₀_obj_iff] at hz ⊢
        change τ₀.app d z = _; rw [hz, NatTrans.naturality_apply τ₀, hv_b]
      exact h1.trans h2.symm
    have := hq _ (monomorphisms.infer_property V.ι)
    let sq_V : CommSq t_V V.ι q τ₀ := ⟨hcomm_V⟩
    obtain ⟨σ, hσ⟩ := he sq_V.lift (by
      rw [boundary_last_vertex_eq]
      have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app sq_V.fac_left (op ⦋0⦌))
        ⟨v_last, Subcomplex.mem_ofSimplex_obj v_last⟩
      exact hfac.trans (by simp [t_V, const_app]))
    exact ⟨σ ≫ q, by rw [← Category.assoc, ← hσ]; exact sq_V.fac_right.symm⟩

/-- Every terminal vertex of `B` lifts along any trivial fibration `q : E ⟶ B` to a terminal vertex
of `E`. -/
theorem exists_isTerminalVertex_lift_of_rlp_monomorphisms {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (monomorphisms SSet.{u}).rlp q) {b : B _⦋0⦌} (hb : B.IsTerminalVertex b) :
    ∃ e : E _⦋0⦌, q.app (op ⦋0⦌) e = b ∧ E.IsTerminalVertex e := by
  have := isSplitEpi_of_rlp_monomorphisms hq
  let e : E _⦋0⦌ := (section_ q).app (op ⦋0⦌) b
  have hqe : q.app (op ⦋0⦌) e = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsSplitEpi.id q) (op ⦋0⦌)) b
  exact ⟨e, hqe, (isTerminalVertex_map_iff_of_rlp_monomorphisms hq e).1 (hqe.symm ▸ hb)⟩

/-- Along any trivial fibration `q : E ⟶ B` between arbitrary simplicial sets, a vertex `e` of `E`
is initial if and only if its image `q.app (op ⦋0⦌) e` is initial in `B`. -/
theorem isInitialVertex_map_iff_of_rlp_monomorphisms {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (monomorphisms SSet.{u}).rlp q) (e : E _⦋0⦌) :
    B.IsInitialVertex (q.app (op ⦋0⦌) e) ↔ E.IsInitialVertex e := by
  have hrlp_op : (monomorphisms SSet.{u}).rlp (opFunctor.map q) := by
    rw [rlp_monomorphisms] at hq ⊢
    rintro _ _ _ ⟨n⟩
    exact (opEquivalence.toAdjunction.hasLiftingProperty_iff ∂Δ[n].ι q).1
      ((HasLiftingProperty.iff_of_arrow_iso_left
        (CategoryTheory.Arrow.isoMk (boundary.opIso n) (stdSimplex.opIso ⦋n⦌)
          (boundary.opIso_hom_ι n)) q).2 (hq _ ⟨n⟩))
  rw [isInitialVertex_iff_isTerminalVertex_op, isInitialVertex_iff_isTerminalVertex_op,
    show B.opObjEquiv.symm (q.app (op ⦋0⦌) e) =
      (opFunctor.map q).app (op ⦋0⦌) (E.opObjEquiv.symm e) by
      rw [opFunctor_map, Equiv.apply_symm_apply]]
  exact isTerminalVertex_map_iff_of_rlp_monomorphisms hrlp_op _

/-- Every initial vertex of `B` lifts along any trivial fibration `q : E ⟶ B` to an initial vertex
of `E`. -/
theorem exists_isInitialVertex_lift_of_rlp_monomorphisms {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (monomorphisms SSet.{u}).rlp q) {b : B _⦋0⦌} (hb : B.IsInitialVertex b) :
    ∃ e : E _⦋0⦌, q.app (op ⦋0⦌) e = b ∧ E.IsInitialVertex e := by
  have := isSplitEpi_of_rlp_monomorphisms hq
  let e : E _⦋0⦌ := (section_ q).app (op ⦋0⦌) b
  have hqe : q.app (op ⦋0⦌) e = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsSplitEpi.id q) (op ⦋0⦌)) b
  exact ⟨e, hqe, (isInitialVertex_map_iff_of_rlp_monomorphisms hq e).1 (hqe.symm ▸ hb)⟩

/-- A vertex `z` of a binary product `X ⊗ Y` of simplicial sets is terminal if and only if `z.1` is
terminal in `X` and `z.2` is terminal in `Y`. -/
theorem isTerminalVertex_tensor_iff {X Y : SSet.{u}} (z : (X ⊗ Y) _⦋0⦌) :
    (X ⊗ Y).IsTerminalVertex z ↔ X.IsTerminalVertex z.1 ∧ Y.IsTerminalVertex z.2 := by
  rw [isTerminalVertex_iff, isTerminalVertex_iff, isTerminalVertex_iff]
  refine ⟨fun hz ↦ ⟨fun n σ₁ h₁ ↦ ?_, fun n σ₂ h₂ ↦ ?_⟩, fun ⟨hz₁, hz₂⟩ n σ₀ hlast ↦ ?_⟩
  · let σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ⊗ Y := lift σ₁ (SSet.const z.2)
    have hp₁ : (σ₀ ≫ fst X Y).app (op ⦋0⦌) (boundary.vertex n (Fin.last (n + 1))) = z.1 := by
      rw [lift_fst, ← boundary_last_vertex_eq, h₁]
    have hp₂ : (σ₀ ≫ snd X Y).app (op ⦋0⦌) (boundary.vertex n (Fin.last (n + 1))) = z.2 := by
      rw [lift_snd]; simp [const_app]
    obtain ⟨σ, hσ⟩ := hz σ₀ ((boundary_last_vertex_eq σ₀).trans (Prod.ext hp₁ hp₂))
    exact ⟨σ ≫ fst X Y, by rw [← Category.assoc, ← hσ, lift_fst]⟩
  · let σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ⊗ Y := lift (SSet.const z.1) σ₂
    have hp₁ : (σ₀ ≫ fst X Y).app (op ⦋0⦌) (boundary.vertex n (Fin.last (n + 1))) = z.1 := by
      rw [lift_fst]; simp [const_app]
    have hp₂ : (σ₀ ≫ snd X Y).app (op ⦋0⦌) (boundary.vertex n (Fin.last (n + 1))) = z.2 := by
      rw [lift_snd, ← boundary_last_vertex_eq, h₂]
    obtain ⟨σ, hσ⟩ := hz σ₀ ((boundary_last_vertex_eq σ₀).trans (Prod.ext hp₁ hp₂))
    exact ⟨σ ≫ snd X Y, by rw [← Category.assoc, ← hσ, lift_snd]⟩
  · rw [boundary_last_vertex_eq] at hlast
    obtain ⟨σ₁, hσ₁⟩ := hz₁ (σ₀ ≫ fst X Y)
      ((boundary_last_vertex_eq _).trans (congrArg Prod.fst hlast))
    obtain ⟨σ₂, hσ₂⟩ := hz₂ (σ₀ ≫ snd X Y)
      ((boundary_last_vertex_eq _).trans (congrArg Prod.snd hlast))
    exact ⟨lift σ₁ σ₂, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, ← hσ₁]) (by rw [Category.assoc, lift_snd, ← hσ₂])⟩

/-- A vertex `z` of a binary product `X ⊗ Y` of simplicial sets is initial if and only if `z.1` is
initial in `X` and `z.2` is initial in `Y`. -/
theorem isInitialVertex_tensor_iff {X Y : SSet.{u}} (z : (X ⊗ Y) _⦋0⦌) :
    (X ⊗ Y).IsInitialVertex z ↔ X.IsInitialVertex z.1 ∧ Y.IsInitialVertex z.2 := by
  rw [isInitialVertex_iff_isTerminalVertex_op, isInitialVertex_iff_isTerminalVertex_op,
    isInitialVertex_iff_isTerminalVertex_op,
    ← isTerminalVertex_iff_of_iso (Functor.Monoidal.μIso opFunctor X Y).symm,
    isTerminalVertex_tensor_iff]; rfl

namespace slice

/-- Canonical isomorphism decomposing the slice `(X ⊗ Y)_{/lift p₁ p₂}` over a paired diagram into
the binary product `X_{/p₁} ⊗ Y_{/p₂}` of slices. -/
noncomputable def prodIso {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    slice (lift p₁ p₂) ≅ slice p₁ ⊗ slice p₂ where
  hom := lift (map (𝟙 K) (fst X Y) (by simp)) (map (𝟙 K) (snd X Y) (by simp))
  inv := homEquiv.symm
    ⟨lift (homEquiv (fst (slice p₁) (slice p₂))).1 (homEquiv (snd (slice p₁) (slice p₂))).1,
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, (homEquiv _).2, lift_fst])
        (by rw [Category.assoc, lift_snd, (homEquiv _).2, lift_snd])⟩
  hom_inv_id := by
    let f₁ : slice (lift p₁ p₂) ⟶ slice p₁ := map (𝟙 K) (fst X Y) (by simp)
    let f₂ : slice (lift p₁ p₂) ⟶ slice p₂ := map (𝟙 K) (snd X Y) (by simp)
    refine hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
      change join.map (lift f₁ f₂) (𝟙 K) ≫ (lift _ _ ≫ fst X Y) = _
      rw [lift_fst, ← homEquiv_comp_coe, lift_fst, homEquiv_map_coe, join.map_id, Category.id_comp]
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
      change join.map (lift f₁ f₂) (𝟙 K) ≫ (lift _ _ ≫ snd X Y) = _
      rw [lift_snd, ← homEquiv_comp_coe, lift_snd, homEquiv_map_coe, join.map_id, Category.id_comp]
  inv_hom_id := by
    let f₁ : slice (lift p₁ p₂) ⟶ slice p₁ := map (𝟙 K) (fst X Y) (by simp)
    let f₂ : slice (lift p₁ p₂) ⟶ slice p₂ := map (𝟙 K) (snd X Y) (by simp)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, show lift f₁ f₂ ≫ fst (slice p₁) (slice p₂) = f₁ from lift_fst f₁ f₂,
        Category.id_comp]
      exact hom_ext (by rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id,
        Category.id_comp, lift_fst])
    · rw [Category.assoc, show lift f₁ f₂ ≫ snd (slice p₁) (slice p₂) = f₂ from lift_snd f₁ f₂,
        Category.id_comp]
      exact hom_ext (by rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id,
        Category.id_comp, lift_snd])

/-- Unfolding equation for the forward morphism of `slice.prodIso`. -/
lemma prodIso_hom_def {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom =
      lift (map (𝟙 K) (fst X Y) (by simp)) (map (𝟙 K) (snd X Y) (by simp)) := by rfl

/-- First projection compatibility for `(slice.prodIso p₁ p₂).hom`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_fst {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom ≫ fst (slice p₁) (slice p₂) = map (𝟙 K) (fst X Y) (by simp) := lift_fst _ _

/-- Second projection compatibility for `(slice.prodIso p₁ p₂).hom`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_snd {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom ≫ snd (slice p₁) (slice p₂) = map (𝟙 K) (snd X Y) (by simp) := lift_snd _ _

/-- First projection compatibility for `(slice.prodIso p₁ p₂).inv`. -/
@[reassoc (attr := simp)]
lemma prodIso_inv_map_fst {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).inv ≫ map (𝟙 K) (fst X Y) (by simp) = fst (slice p₁) (slice p₂) := by
  rw [Iso.inv_comp_eq, prodIso_hom_fst]

/-- Second projection compatibility for `(slice.prodIso p₁ p₂).inv`. -/
@[reassoc (attr := simp)]
lemma prodIso_inv_map_snd {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).inv ≫ map (𝟙 K) (snd X Y) (by simp) = snd (slice p₁) (slice p₂) := by
  rw [Iso.inv_comp_eq, prodIso_hom_snd]

/-- A cone over `lift p₁ p₂ : K ⟶ X ⊗ Y` is a limit cone if and only if its two projections are
limit cones over `p₁` and `p₂`. -/
theorem isLimit_lift_iff {K X Y : SSet.{u}} {p₁ : K ⟶ X} {p₂ : K ⟶ Y}
    (c : (slice (lift p₁ p₂)) _⦋0⦌) :
    IsLimit (lift p₁ p₂) c ↔
      IsLimit p₁ ((map (𝟙 K) (fst X Y) (by simp)).app (op ⦋0⦌) c) ∧
        IsLimit p₂ ((map (𝟙 K) (snd X Y) (by simp)).app (op ⦋0⦌) c) := by
  rw [isLimit_iff, isLimit_iff, isLimit_iff, ← isTerminalVertex_iff_of_iso (prodIso p₁ p₂) c,
    isTerminalVertex_tensor_iff]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_fst p₁ p₂) _) c
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_snd p₁ p₂) _) c
  change IsTerminalVertex ((prodIso p₁ p₂).hom.app _ c).1 ∧
    IsTerminalVertex ((prodIso p₁ p₂).hom.app _ c).2 ↔ _
  rw [← h1, ← h2]; rfl

end slice

namespace coslice

/-- Canonical isomorphism decomposing the coslice `(X ⊗ Y)_{(lift p₁ p₂)/}` under a paired diagram
into the binary product `X_{p₁/} ⊗ Y_{p₂/}` of coslices. -/
noncomputable def prodIso {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    coslice (lift p₁ p₂) ≅ coslice p₁ ⊗ coslice p₂ where
  hom := lift (map (𝟙 K) (fst X Y) (by simp)) (map (𝟙 K) (snd X Y) (by simp))
  inv := homEquiv.symm
    ⟨lift (homEquiv (fst (coslice p₁) (coslice p₂))).1 (homEquiv (snd (coslice p₁) (coslice p₂))).1,
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, (homEquiv _).2, lift_fst])
        (by rw [Category.assoc, lift_snd, (homEquiv _).2, lift_snd])⟩
  hom_inv_id := by
    let f₁ : coslice (lift p₁ p₂) ⟶ coslice p₁ := map (𝟙 K) (fst X Y) (by simp)
    let f₂ : coslice (lift p₁ p₂) ⟶ coslice p₂ := map (𝟙 K) (snd X Y) (by simp)
    refine hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
      change join.map (𝟙 K) (lift f₁ f₂) ≫ (lift _ _ ≫ fst X Y) = _
      rw [lift_fst, ← homEquiv_comp_coe, lift_fst, ← Category.id_comp f₁, homEquiv_comp_map_coe,
        join.map_id, Category.id_comp]
    · rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
      change join.map (𝟙 K) (lift f₁ f₂) ≫ (lift _ _ ≫ snd X Y) = _
      rw [lift_snd, ← homEquiv_comp_coe, lift_snd, ← Category.id_comp f₂, homEquiv_comp_map_coe,
        join.map_id, Category.id_comp]
  inv_hom_id := by
    let f₁ : coslice (lift p₁ p₂) ⟶ coslice p₁ := map (𝟙 K) (fst X Y) (by simp)
    let f₂ : coslice (lift p₁ p₂) ⟶ coslice p₂ := map (𝟙 K) (snd X Y) (by simp)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, show lift f₁ f₂ ≫ fst (coslice p₁) (coslice p₂) = f₁ from lift_fst f₁ f₂,
        Category.id_comp]
      exact hom_ext (by rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id,
        Category.id_comp, lift_fst])
    · rw [Category.assoc, show lift f₁ f₂ ≫ snd (coslice p₁) (coslice p₂) = f₂ from lift_snd f₁ f₂,
        Category.id_comp]
      exact hom_ext (by rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id,
        Category.id_comp, lift_snd])

/-- Unfolding equation for the forward morphism of `coslice.prodIso`. -/
lemma prodIso_hom_def {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom =
      lift (map (𝟙 K) (fst X Y) (by simp)) (map (𝟙 K) (snd X Y) (by simp)) := by rfl

/-- First projection compatibility for `(coslice.prodIso p₁ p₂).hom`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_fst {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom ≫ fst (coslice p₁) (coslice p₂) = map (𝟙 K) (fst X Y) (by simp) :=
  lift_fst _ _

/-- Second projection compatibility for `(coslice.prodIso p₁ p₂).hom`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_snd {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).hom ≫ snd (coslice p₁) (coslice p₂) = map (𝟙 K) (snd X Y) (by simp) :=
  lift_snd _ _

/-- First projection compatibility for `(coslice.prodIso p₁ p₂).inv`. -/
@[reassoc (attr := simp)]
lemma prodIso_inv_map_fst {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).inv ≫ map (𝟙 K) (fst X Y) (by simp) = fst (coslice p₁) (coslice p₂) := by
  rw [Iso.inv_comp_eq, prodIso_hom_fst]

/-- Second projection compatibility for `(coslice.prodIso p₁ p₂).inv`. -/
@[reassoc (attr := simp)]
lemma prodIso_inv_map_snd {K X Y : SSet.{u}} (p₁ : K ⟶ X) (p₂ : K ⟶ Y) :
    (prodIso p₁ p₂).inv ≫ map (𝟙 K) (snd X Y) (by simp) = snd (coslice p₁) (coslice p₂) := by
  rw [Iso.inv_comp_eq, prodIso_hom_snd]

/-- A cocone under `lift p₁ p₂ : K ⟶ X ⊗ Y` is a colimit cocone if and only if its two projections
are colimit cocones under `p₁` and `p₂`. -/
theorem isColimit_lift_iff {K X Y : SSet.{u}} {p₁ : K ⟶ X} {p₂ : K ⟶ Y}
    (c : (coslice (lift p₁ p₂)) _⦋0⦌) :
    IsColimit (lift p₁ p₂) c ↔
      IsColimit p₁ ((map (𝟙 K) (fst X Y) (by simp)).app (op ⦋0⦌) c) ∧
        IsColimit p₂ ((map (𝟙 K) (snd X Y) (by simp)).app (op ⦋0⦌) c) := by
  rw [isColimit_iff, isColimit_iff, isColimit_iff, ← isInitialVertex_iff_of_iso (prodIso p₁ p₂) c,
    isInitialVertex_tensor_iff]
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_fst p₁ p₂) _) c
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_snd p₁ p₂) _) c
  change IsInitialVertex ((prodIso p₁ p₂).hom.app _ c).1 ∧
    IsInitialVertex ((prodIso p₁ p₂).hom.app _ c).2 ↔ _
  rw [← h1, ← h2]; rfl

end coslice

end TrivialFibrationAndProducts

end SSet
