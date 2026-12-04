/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.EilenbergMacLane.SimplicialModule
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import PaperLib.AlgebraicTopology.DGNerve.QuasiEquivalence
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Loop–Suspension Weak Homotopy Equivalence for Reduced Free Simplicial Modules

This module proves the loop–suspension weak homotopy equivalences
`R~[X] ⟶ Ω(R~[S¹ ∧ X])` (for any ring `R` and pointed simplicial set `X`) and
`M~[X] ⟶ Ω(M~[S¹ ∧ X])` (for any commutative ring `R`, `R`-module `M`, and pointed simplicial
set `X`).

For any additive endofunctor `T` of `ModuleCat R`, we assemble a morphism of degreewise short exact
sequences of simplicial `R`-modules comparing `T(R~[X]) ⟶ T(R~[I ∧ X]) ⟶ T(R~[S¹ ∧ X])` with the
path–loop sequence `Ω(G) ⟶ P(G) ⟶ G` for `G = T(R~[S¹ ∧ X])`. Both middle terms are simplicially
contractible via the interval maximum `maxSimplex`, so the connecting homomorphisms in alternating
face map homology are isomorphisms in every degree `k : ℕ`, making the loop–suspension map a
Dold–Kan quasi-isomorphism and hence a weak homotopy equivalence of underlying simplicial sets.
Specializing to `T = 𝟭` gives the general `[Ring R]` theorem; specializing to `T = (-) ⊗_R M` gives
the `[CommRing R]` module theorem.

## Main declarations

* `TauCeti.PointedSSet.isWeakHomotopyEquivalence_reducedFree_loopSuspension`: loop–suspension weak
  homotopy equivalence `R~[X] ⟶ Ω(R~[S¹ ∧ X])` for any ring `R`.
* `TauCeti.PointedSSet.isWeakHomotopyEquivalence_reducedFreeTensor_loopSuspension`: loop–suspension
  weak homotopy equivalence `M~[X] ⟶ Ω(M~[S¹ ∧ X])` for any commutative ring `R` and `R`-module
  `M`.
-/

public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory CartesianMonoidalCategory
  Limits Opposite Simplicial HomologicalComplex
open scoped TensorProduct ZeroObject

namespace TauCeti.PointedSSet

/-! ### 1. Dold–Kan acyclicity and short-exact comparison -/

section DoldKanHelpers

variable {R : Type} [Ring R]

private lemma whe_iff_of_comm {X₁ Y₁ X₂ Y₂ : SSet.{0}}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {u : X₁ ⟶ X₂} {v : Y₁ ⟶ Y₂}
    [SSet.IsWeakHomotopyEquivalence u] [SSet.IsWeakHomotopyEquivalence v]
    (h : f ≫ v = u ≫ g) :
    SSet.IsWeakHomotopyEquivalence f ↔ SSet.IsWeakHomotopyEquivalence g := by
  constructor <;> intro _
  · have : SSet.IsWeakHomotopyEquivalence (u ≫ g) := h ▸ inferInstance
    exact SSet.IsWeakHomotopyEquivalence.of_precomp u g
  · have : SSet.IsWeakHomotopyEquivalence (f ≫ v) := h.symm ▸ inferInstance
    exact SSet.IsWeakHomotopyEquivalence.of_postcomp f v

private lemma isWeakHomotopyEquivalence_iff_isIso_homologyMap_alternatingFaceMapComplex
    {G₁ G₂ : SimplicialObject (ModuleCat.{0} R)} (φ : G₁ ⟶ G₂) :
    SSet.IsWeakHomotopyEquivalence (Functor.whiskerRight φ (forget (ModuleCat.{0} R))) ↔
      ∀ k : ℕ, IsIso (HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map φ) k) := by
  let N := AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} R)
  let u (G : SimplicialObject (ModuleCat.{0} R)) : G ≅ Idempotents.DoldKan.Γ.obj (N.obj G) :=
    Abelian.DoldKan.equivalence.unitIso.app G
  have hcomm : Functor.whiskerRight φ (forget (ModuleCat.{0} R)) ≫
        (Functor.isoWhiskerRight (u G₂) _).hom =
      (Functor.isoWhiskerRight (u G₁) _).hom ≫
        Functor.whiskerRight (Idempotents.DoldKan.Γ.map (N.map φ)) (forget (ModuleCat.{0} R)) := by
    change Functor.whiskerRight φ _ ≫ Functor.whiskerRight (u G₂).hom _ =
      Functor.whiskerRight (u G₁).hom _ ≫ Functor.whiskerRight _ _
    rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
    exact congrArg (Functor.whiskerRight · (forget (ModuleCat.{0} R)))
      (Abelian.DoldKan.equivalence.unitIso.hom.naturality φ)
  rw [whe_iff_of_comm hcomm,
    ChainComplex.isWeakHomotopyEquivalence_doldKanΓ_iff_quasiIso, quasiIso_iff]
  refine forall_congr' fun k ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective,
    ConcreteCategory.isIso_iff_bijective]
  let e₁ := SimplicialObject.toNormalizedMooreComplexHomology G₁ k
  let e₂ := SimplicialObject.toNormalizedMooreComplexHomology G₂ k
  have hfn : ⇑(HomologicalComplex.homologyMap (N.map φ) k).hom =
      ⇑e₂ ∘ ⇑(HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map φ) k).hom ∘
        ⇑e₁.symm := funext fun x ↦ by
    have hx := e₁.apply_symm_apply x
    conv_lhs => rw [← hx]
    exact (SimplicialObject.toNormalizedMooreComplexHomology_homologyMap φ (e₁.symm x)).symm
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hfn]; exact e₂.bijective.comp (h.comp e₁.symm.bijective)⟩
  have hinv : ⇑(HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map φ) k).hom =
      ⇑e₂.symm ∘ ⇑(HomologicalComplex.homologyMap (N.map φ) k).hom ∘ ⇑e₁ := by
    funext y; simp [hfn]
  rw [hinv]; exact e₂.symm.bijective.comp (h.comp e₁.bijective)

private lemma isZero_homology_alternatingFaceMapComplex_of_homotopy
    (G : SimplicialObject (ModuleCat.{0} R))
    (H : SSet.Homotopy (SSet.const (0 : G _⦋0⦌)) (𝟙 (G ⋙ forget (ModuleCat.{0} R))))
    (k : ℕ) :
    IsZero
      (((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj G).homology k) := by
  let Z : SimplicialObject (ModuleCat.{0} R) := 0
  let φ : Z ⟶ G := 0; let ψ : G ⟶ Z := 0
  have hZsub (n : SimplexCategoryᵒᵖ) : Subsingleton (Z.obj n) := by
    have hz : IsZero (Z.obj n) := ((evaluation _ _).obj n).map_isZero (Limits.isZero_zero _)
    exact ⟨fun a b ↦ by
      have h0 : 𝟙 (Z.obj n) = 0 := hz.eq_of_src _ _
      exact (by simpa using congr_hom h0 a : a = 0).trans
        (by simpa using congr_hom h0 b : b = 0).symm⟩
  have hφψ : Functor.whiskerRight φ (forget (ModuleCat.{0} R)) ≫
      Functor.whiskerRight ψ (forget (ModuleCat.{0} R)) = 𝟙 _ := by
    ext n x; exact (hZsub n).elim _ _
  have hψφ : Functor.whiskerRight ψ (forget (ModuleCat.{0} R)) ≫
      Functor.whiskerRight φ (forget (ModuleCat.{0} R)) = SSet.const (0 : G _⦋0⦌) := by
    ext n x; exact (map_zero (G.map _).hom).symm
  have hwhe : SSet.IsWeakHomotopyEquivalence (Functor.whiskerRight φ (forget (ModuleCat.{0} R))) :=
    .of_homotopy _ (SSet.RelativeMorphism.Homotopy.ofEq (congrArg _ hφψ)) (hψφ ▸ H)
  have := (isWeakHomotopyEquivalence_iff_isIso_homologyMap_alternatingFaceMapComplex φ).1 hwhe k
  have hZ0 : IsZero
      (((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).obj Z).homology k) :=
    (homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) k).map_isZero
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map_isZero
        (Limits.isZero_zero _))
  exact hZ0.of_iso (asIso (HomologicalComplex.homologyMap
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map φ) k)).symm

private lemma isIso_homologyMap_of_acyclic_middle
    {S₁ S₂ : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (hmid₁ : ∀ k : ℕ, IsZero (S₁.X₂.homology k)) (hmid₂ : ∀ k : ℕ, IsZero (S₂.X₂.homology k))
    (h₃ : ∀ k : ℕ, IsIso (HomologicalComplex.homologyMap φ.τ₃ k)) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ.τ₁ k) := by
  have hδIso : ∀ {S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)} (hS : S.ShortExact)
      (_ : ∀ j : ℕ, IsZero (S.X₂.homology j)), IsIso (hS.δ (k + 1) k rfl) := fun hS hmid ↦ by
    have : Mono (hS.δ (k + 1) k rfl) :=
      (hS.homology_exact₃ (k + 1) k rfl).mono_g ((hmid (k + 1)).eq_of_src _ _)
    have : Epi (hS.δ (k + 1) k rfl) :=
      (hS.homology_exact₁ (k + 1) k rfl).epi_f ((hmid k).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have := hδIso hS₁ hmid₁; have := hδIso hS₂ hmid₂; have := h₃ (k + 1)
  have : IsIso (hS₁.δ (k + 1) k rfl ≫ HomologicalComplex.homologyMap φ.τ₁ k) := by
    rw [HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ (k + 1) k rfl]; infer_instance
  exact IsIso.of_isIso_comp_left (hS₁.δ (k + 1) k rfl) _

end DoldKanHelpers

/-! ### 2. Unified loop–suspension weak homotopy equivalence for `R~[X]` and `M~[X]` -/

section LoopSuspension

private lemma smashChoose_eval {X Y : PointedSSet.{0}} {M' : Type} [AddCommMonoid M']
    {n : SimplexCategoryᵒᵖ} (f : X.right.obj n → Y.right.obj n → M')
    (hl : ∀ y, f (X.point n) y = 0) (hr : ∀ x, f x (Y.point n) = 0)
    {x x' : X.right.obj n} {y y' : Y.right.obj n} (heq : smashMk x y = smashMk x' y') :
    f x' y' = f x y := by
  rcases smashMk_eq_smashMk_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg₂ f h1.symm h2.symm
  · exact (h2.elim (fun hx ↦ hx ▸ hl y') (fun hy ↦ hy ▸ hr x')).trans
      (h1.elim (fun hx ↦ hx ▸ hl y) (fun hy ↦ hy ▸ hr x)).symm

private noncomputable def smashReducedFreeLift {R : Type} [Ring R] {X Y Z : PointedSSet.{0}}
    {n : SimplexCategoryᵒᵖ} (f : X.right.obj n → Y.right.obj n → ReducedFreeModule R (Z.point n))
    (hl : ∀ y, f (X.point n) y = 0) (hr : ∀ x, f x (Y.point n) = 0) :
    ReducedFreeModule R ((X ⊗ Y).point n) →ₗ[R] ReducedFreeModule R (Z.point n) := by
  classical
  have hex (a : (X ⊗ Y).right.obj n) :
      ∃ p : X.right.obj n × Y.right.obj n, a = smashMk p.1 p.2 := by
    induction a using smashMk_induction with | h x y; exact ⟨(x, y), rfl⟩
  exact ReducedFreeModule.lift R (fun a ↦ f (hex a).choose.1 (hex a).choose.2)
    (by rw [point_tensorObj, smashChoose_eval f hl hr (hex _).choose_spec, hl])

private lemma smashReducedFreeLift_mk {R : Type} [Ring R] {X Y Z : PointedSSet.{0}}
    {n : SimplexCategoryᵒᵖ} (f : X.right.obj n → Y.right.obj n → ReducedFreeModule R (Z.point n))
    (hl : ∀ y, f (X.point n) y = 0) (hr : ∀ x, f x (Y.point n) = 0)
    (x : X.right.obj n) (y : Y.right.obj n) :
    smashReducedFreeLift f hl hr (ReducedFreeModule.mk R (smashMk x y)) = f x y := by
  classical
  dsimp only [smashReducedFreeLift]; rw [ReducedFreeModule.lift_mk]
  generalize_proofs hhex; exact smashChoose_eval f hl hr hhex.choose_spec

private noncomputable def intervalZeroIncl (X : PointedSSet.{0}) : X ⟶ interval ⊗ X :=
  Under.homMk
    { app n := ↾fun x ↦ smashMk (intervalZero n) x
      naturality _ _ g := by
        ext x; change smashMk (intervalZero _) _ = (interval ⊗ X).right.map g (smashMk _ x)
        rw [map_smashMk, map_intervalZero]; rfl }
    (by ext n a; simp [hom_app])

section AdditiveRing

variable {R : Type} [Ring R]

private noncomputable def reducedFreeSimplicialModuleMap {X Y : PointedSSet.{0}} (f : X ⟶ Y) :
    reducedFreeSimplicialModule R X ⟶ reducedFreeSimplicialModule R Y where
  app n := ModuleCat.ofHom (ReducedFreeModule.map R (f.right.app n ·) (app_point f n))
  naturality _ _ g := ModuleCat.hom_ext <| by
    dsimp only [reducedFreeSimplicialModule_obj, reducedFreeSimplicialModule_map]
    ext x; simp [NatTrans.naturality_apply f.right g x]

private lemma reducedFree_topRow_split (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ) :
    let i := ReducedFreeModule.map R ((intervalZeroIncl X).right.app n ·) (app_point _ n)
    let p := ReducedFreeModule.map R ((circleQuotient ▷ X).right.app n ·) (app_point _ n)
    ∃ (r : ReducedFreeModule R ((interval ⊗ X).point n) →ₗ[R] ReducedFreeModule R (X.point n))
      (s : ReducedFreeModule R ((circle ⊗ X).point n) →ₗ[R]
        ReducedFreeModule R ((interval ⊗ X).point n)),
      r ∘ₗ i = LinearMap.id ∧ p ∘ₗ s = LinearMap.id ∧ p ∘ₗ i = 0 ∧
        i ∘ₗ r + s ∘ₗ p = LinearMap.id := by
  classical
  intro i p
  let r := smashReducedFreeLift (R := R) (X := interval) (Y := X) (Z := X) (n := n)
    (fun t x ↦ if t = intervalZero n then ReducedFreeModule.mk R x else 0)
    (fun _ ↦ ite_eq_right (intervalZero_ne_point n).symm)
    (fun _ ↦ by split_ifs <;> simp)
  let s := smashReducedFreeLift (R := R) (X := circle) (Y := X) (Z := interval ⊗ X) (n := n)
    (fun u x ↦ ReducedFreeModule.mk R (smashMk (liftInterval n u) x))
    (fun _ ↦ by rw [liftInterval_point, smashMk_point_left, ReducedFreeModule.mk_self])
    (fun _ ↦ by rw [smashMk_point_right, ReducedFreeModule.mk_self])
  refine ⟨r, s, by ext x; simp [i, r, intervalZeroIncl, smashReducedFreeLift_mk], ?_, ?_, ?_⟩
  · ext a; induction a using smashMk_induction with | h u x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, p, s, smashReducedFreeLift_mk,
      ReducedFreeModule.map_mk, whiskerRight_app_smashMk, circleQuotient_liftInterval]
  · ext x; simp only [LinearMap.comp_apply, LinearMap.zero_apply, i, p, ReducedFreeModule.map_mk]
    change ReducedFreeModule.mk R
      ((circleQuotient ▷ X).right.app n (smashMk (intervalZero n) x)) = 0
    rw [whiskerRight_app_smashMk, circleQuotient_app_zero, smashMk_point_left,
      ReducedFreeModule.mk_self]
  · ext a; induction a using smashMk_induction with | h t x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, i, p, r, s,
      smashReducedFreeLift_mk, ReducedFreeModule.map_mk, whiskerRight_app_smashMk]
    by_cases hpt : t = interval.point n
    · subst hpt
      rw [ite_eq_right (intervalZero_ne_point n).symm, map_zero, zero_add, app_point,
        liftInterval_point]
    · by_cases hz : t = intervalZero n
      · subst hz
        rw [ite_eq_left rfl, ReducedFreeModule.map_mk, circleQuotient_app_zero, liftInterval_point,
          smashMk_point_left, ReducedFreeModule.mk_self, add_zero]; rfl
      · rw [ite_eq_right hz, map_zero, zero_add, liftInterval_circleQuotient ⟨hpt, hz⟩]

private lemma shortExact_bottomRow (G : SimplicialObject (ModuleCat.{0} R))
    (hG₀ : Subsingleton (G _⦋0⦌))
    (hzero : basedMapsPre circleQuotient G ≫ basedMapsEvalZero G = 0) :
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).mapShortComplex.obj
      (ShortComplex.mk (basedMapsPre circleQuotient G)
        (basedMapsEvalZero G) hzero)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro d
  refine
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun φ hφ ↦ ?_
      mono_f := (ModuleCat.mono_iff_injective _).2 fun ψ₁ ψ₂ hψ ↦ ?_
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun g ↦ ?_ }
  · have hφ0 (m : SimplexCategoryᵒᵖ) (f : op ⦋d⦌ ⟶ m) :
        basedMapsEval (φ : basedMapsType interval G (op ⦋d⦌)) f (intervalZero m) = 0 := by
      rw [← Category.id_comp f, ← map_intervalZero f,
        basedMapsEval_naturality (φ : basedMapsType interval G (op ⦋d⦌)) f (𝟙 _),
        show basedMapsEval (φ : basedMapsType interval G (op ⦋d⦌)) (𝟙 _) (intervalZero _) = 0 from
          (basedMapsEvalZero_app_apply G _).symm.trans hφ, map_zero]
    have hφlift (m : SimplexCategoryᵒᵖ) (f : op ⦋d⦌ ⟶ m) (t : interval.right.obj m) :
        basedMapsEval (φ : basedMapsType interval G (op ⦋d⦌)) f
            (liftInterval m (circleQuotient.right.app m t)) =
          basedMapsEval (φ : basedMapsType interval G (op ⦋d⦌)) f t := by
      by_cases hpt : t = interval.point m
      · subst hpt; rw [app_point, liftInterval_point]
      · by_cases hz : t = intervalZero m
        · subst hz; rw [circleQuotient_app_zero, liftInterval_point, basedMapsEval_point, hφ0]
        · rw [liftInterval_circleQuotient ⟨hpt, hz⟩]
    refine ⟨basedMapsMk (fun m f u ↦ basedMapsEval (φ : basedMapsType interval G (op ⦋d⦌)) f
        (liftInterval m u))
      (fun {m k} g f u ↦ by
        obtain ⟨t, rfl⟩ := circleQuotient_app_surjective m u
        rw [← NatTrans.naturality_apply circleQuotient.right g t, hφlift, hφlift,
          basedMapsEval_naturality (φ : basedMapsType interval G (op ⦋d⦌))])
      (fun m f ↦ by rw [liftInterval_point, basedMapsEval_point]),
      basedMapsType_ext fun m f t ↦ ?_⟩
    change basedMapsEval (((basedMapsPre circleQuotient G).app (op ⦋d⦌)).hom _) f t = _
    rw [basedMapsEval_basedMapsPre_app, basedMapsEval_mk]
    exact hφlift m f t
  · refine basedMapsType_ext fun m f u ↦ ?_
    obtain ⟨t, rfl⟩ := circleQuotient_app_surjective m u
    have h := congrArg (fun χ : basedMapsType interval G (op ⦋d⦌) ↦ basedMapsEval χ f t)
      (show ((basedMapsPre circleQuotient G).app (op ⦋d⦌)).hom ψ₁ =
        ((basedMapsPre circleQuotient G).app (op ⦋d⦌)).hom ψ₂ from hψ)
    simpa only [basedMapsEval_basedMapsPre_app] using h
  · let g' : G _⦋d⦌ := g
    let clamp {m : SimplexCategoryᵒᵖ} (f : op ⦋d⦌ ⟶ m) (t : interval.right.obj m) :
        op ⦋d⦌ ⟶ m :=
      Quiver.Hom.op (SimplexCategory.Hom.mk ⟨fun i ↦
        if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then 0 else f.unop.toOrderHom i,
        fun i j hij ↦ by
          dsimp only; split_ifs with hi hj hj
          · exact le_rfl
          · exact Fin.zero_le _
          · exact absurd (Fin.le_zero_iff.1
              (hj ▸ (SSet.stdSimplex.objEquiv t).toOrderHom.monotone hij)) hi
          · exact f.unop.toOrderHom.monotone hij⟩ : m.unop ⟶ ⦋d⦌)
    have hnat {m k : SimplexCategoryᵒᵖ} (u : m ⟶ k) (f : op ⦋d⦌ ⟶ m) (t : interval.right.obj m) :
        clamp (f ≫ u) (interval.right.map u t) = clamp f t ≫ u :=
      Quiver.Hom.unop_inj (by ext i; rfl)
    have hpt {m : SimplexCategoryᵒᵖ} (f : op ⦋d⦌ ⟶ m) : clamp f (interval.point m) = f :=
      Quiver.Hom.unop_inj <| by
        ext i; change (if (SSet.stdSimplex.objEquiv (interval.point m)).toOrderHom i = 0 then
          (0 : Fin (d + 1)) else f.unop.toOrderHom i).val = (f.unop.toOrderHom i).val
        rw [interval_point_apply]; simp
    have hcz : clamp (𝟙 (op ⦋d⦌)) (intervalZero (op ⦋d⦌)) =
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op ≫ (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj <| by
        ext i
        change (if (SSet.stdSimplex.objEquiv (intervalZero (op ⦋d⦌))).toOrderHom i = 0 then
          (0 : Fin (d + 1)) else (𝟙 (op ⦋d⦌)).unop.toOrderHom i).val = 0
        rw [intervalZero_apply]; rfl
    refine ⟨basedMapsMk (fun m f t ↦ (G.map f).hom g' - (G.map (clamp f t)).hom g')
      (fun {m k} u f t ↦ by
        rw [hnat, G.map_comp, G.map_comp]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_sub])
      (fun m f ↦ by rw [hpt, sub_self]), ?_⟩
    change ((basedMapsEvalZero G).app (op ⦋d⦌)).hom _ = g'
    rw [basedMapsEvalZero_app_apply, basedMapsEval_mk, G.map_id, hcz, G.map_comp]
    change g' - (G.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op).hom
      ((G.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op).hom g') = g'
    have hz0 : (G.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op).hom g' = 0 := hG₀.elim _ 0
    rw [hz0, map_zero, sub_zero]

private noncomputable def contractionBasedMapsInterval (G : SimplicialObject (ModuleCat.{0} R)) :
    SSet.Homotopy
      (SSet.const (0 : (basedMapsSimplicialModule interval G) _⦋0⦌))
      (𝟙 (basedMapsSimplicialModule interval G ⋙ forget (ModuleCat.{0} R))) := by
  let P := basedMapsSimplicialModule interval G
  let act (n : SimplexCategoryᵒᵖ) (φ : basedMapsType interval G n)
      (u : (Δ[1] : SSet.{0}).obj n) : basedMapsType interval G n :=
    basedMapsMk (fun m f s ↦ basedMapsEval φ f (maxSimplex s (interval.right.map f u)))
      (fun {m k} g f s ↦ by
        rw [← basedMapsEval_naturality φ g f, map_maxSimplex, Functor.map_comp, types_comp_apply])
      (fun m f ↦ by rw [maxSimplex_point_left, basedMapsEval_point])
  let step (n : SimplexCategoryᵒᵖ) (φ : basedMapsType interval G n)
      (u : (Δ[1] : SSet.{0}).obj n) : basedMapsType interval G n := φ - act n φ u
  refine SSet.Homotopy.mk'
    { app n := ↾fun p ↦ step n p.1 p.2
      naturality n m g := ConcreteCategory.hom_ext _ _ fun ⟨φ, u⟩ ↦
        basedMapsType_ext fun k f s ↦ by
          change basedMapsEval φ (g ≫ f) s - basedMapsEval φ (g ≫ f)
              (maxSimplex s (interval.right.map f (interval.right.map g u))) =
            basedMapsEval φ (g ≫ f) s - basedMapsEval φ (g ≫ f)
              (maxSimplex s (interval.right.map (g ≫ f) u))
          simp only [Functor.map_comp, types_comp_apply] } ?_ ?_
  · ext n φ
    change step n φ ((SSet.stdSimplex.δ (1 : Fin 2)).app n (SSet.stdSimplex.const 0 0 n)) =
      (P.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).hom 0
    rw [interval_δ_one_app, map_zero]
    refine basedMapsType_ext fun m f s ↦ ?_
    change basedMapsEval φ f s -
        basedMapsEval φ f (maxSimplex s (interval.right.map f (intervalZero n))) = 0
    rw [map_intervalZero, maxSimplex_zero_right, sub_self]
  · ext n φ
    change step n φ ((SSet.stdSimplex.δ (0 : Fin 2)).app n (SSet.stdSimplex.const 0 0 n)) = φ
    rw [interval_δ_zero_app]
    refine basedMapsType_ext fun m f s ↦ ?_
    change basedMapsEval φ f s -
        basedMapsEval φ f (maxSimplex s (interval.right.map f (interval.point n))) =
      basedMapsEval φ f s
    rw [map_intervalPoint, maxSimplex_point_right, basedMapsEval_point, sub_zero]

private noncomputable def curriedAdditiveAction (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R)
    [T.Additive] {K Y Z : PointedSSet.{0}} (α : K ⊗ Y ⟶ Z) :
    reducedFreeSimplicialModule R Y ⋙ T ⟶
      basedMapsSimplicialModule K (reducedFreeSimplicialModule R Z ⋙ T) where
  app n := ModuleCat.ofHom
    (X := T.obj ((reducedFreeSimplicialModule R Y).obj n))
    (Y := basedMapsType K (reducedFreeSimplicialModule R Z ⋙ T) n)
    { toFun := fun w ↦ basedMapsMk (G := reducedFreeSimplicialModule R Z ⋙ T)
        (fun m f k ↦ (T.map (ModuleCat.ofHom (ReducedFreeModule.map R
          (fun y ↦ α.right.app m (smashMk k (Y.right.map f y)))
          (by rw [map_point, smashMk_point_right, app_point])))).hom w)
        (fun {m m'} g f k ↦ by
          change (T.map _).hom w = (T.map _).hom ((T.map _).hom w)
          rw [← ModuleCat.comp_apply, ← T.map_comp]
          refine congrArg (fun u ↦ (T.map u).hom w) (ModuleCat.hom_ext <| by
            dsimp only [reducedFreeSimplicialModule_obj, reducedFreeSimplicialModule_map]; ext y
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              ReducedFreeModule.map_mk, ← map_smashMk, ← NatTrans.naturality_apply α.right g,
              Functor.map_comp, types_comp_apply]))
        (fun m f ↦ by
          have h0 : (ModuleCat.ofHom (ReducedFreeModule.map R
              (fun y ↦ α.right.app m (smashMk (K.point m) (Y.right.map f y)))
              (by rw [map_point, smashMk_point_right, app_point])) :
              (reducedFreeSimplicialModule R Y).obj n ⟶
                (reducedFreeSimplicialModule R Z).obj m) = 0 :=
            ModuleCat.hom_ext <| by ext y; simp
          rw [h0, T.map_zero]; rfl)
      map_add' w₁ w₂ := basedMapsType_ext fun _ _ _ ↦ by
        change (T.map _).hom (w₁ + w₂) = (T.map _).hom w₁ + (T.map _).hom w₂
        exact map_add _ w₁ w₂
      map_smul' r w := basedMapsType_ext fun _ _ _ ↦ by
        change (T.map _).hom (r • w) = r • (T.map _).hom w; exact map_smul _ r w }
  naturality n n' g := ModuleCat.hom_ext <| LinearMap.ext fun w ↦
    basedMapsType_ext fun k f s ↦ by
      change (T.map _).hom ((T.map _).hom w) = (T.map _).hom w
      rw [← ModuleCat.comp_apply, ← T.map_comp]
      refine congrArg (fun u ↦ (T.map u).hom w) (ModuleCat.hom_ext <| by
        dsimp only [reducedFreeSimplicialModule_obj, reducedFreeSimplicialModule_map]
        ext y; simp [Functor.map_comp])

private lemma shortExact_topRow_additive (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R) [T.Additive]
    (X : PointedSSet.{0})
    (hzero : Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)) T ≫
      Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)) T = 0) :
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).mapShortComplex.obj
      (ShortComplex.mk
        (Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)) T)
        (Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)) T)
        hzero)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro d
  obtain ⟨r, s, hri, hps, -, hsplit⟩ := reducedFree_topRow_split (R := R) X (op ⦋d⦌)
  let fi := (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)).app (op ⦋d⦌)
  let fp := (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)).app (op ⦋d⦌)
  let rM : (reducedFreeSimplicialModule R (interval ⊗ X)).obj (op ⦋d⦌) ⟶
      (reducedFreeSimplicialModule R X).obj (op ⦋d⦌) := ModuleCat.ofHom r
  let sM : (reducedFreeSimplicialModule R (circle ⊗ X)).obj (op ⦋d⦌) ⟶
      (reducedFreeSimplicialModule R (interval ⊗ X)).obj (op ⦋d⦌) := ModuleCat.ofHom s
  have hriT (x) : (T.map rM).hom ((T.map fi).hom x) = x := by
    rw [← ModuleCat.comp_apply, ← T.map_comp,
      show fi ≫ rM = 𝟙 _ from ModuleCat.hom_ext hri, T.map_id]; rfl
  have hpsT (z) : (T.map fp).hom ((T.map sM).hom z) = z := by
    rw [← ModuleCat.comp_apply, ← T.map_comp,
      show sM ≫ fp = 𝟙 _ from ModuleCat.hom_ext hps, T.map_id]; rfl
  have hsplitT (y) : (T.map fi).hom ((T.map rM).hom y) + (T.map sM).hom ((T.map fp).hom y) = y := by
    have hcomp : T.map (rM ≫ fi + fp ≫ sM) = 𝟙 _ := by
      rw [show rM ≫ fi + fp ≫ sM = 𝟙 _ from ModuleCat.hom_ext hsplit, T.map_id]
    have h := congrArg (fun f ↦ f.hom y) hcomp
    simpa only [T.map_add, T.map_comp, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using h
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦
        ⟨(T.map rM).hom y, by
          have h := hsplitT y; rw [show (T.map fp).hom y = 0 from hy, map_zero, add_zero] at h
          exact h⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 (Function.LeftInverse.injective hriT)
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Function.RightInverse.surjective hpsT) }

private noncomputable def contractionAdditiveInterval (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R)
    [T.Additive] (X : PointedSSet.{0}) :
    SSet.Homotopy
      (SSet.const (0 : (reducedFreeSimplicialModule R (interval ⊗ X) ⋙ T) _⦋0⦌))
      (𝟙 ((reducedFreeSimplicialModule R (interval ⊗ X) ⋙ T) ⋙ forget (ModuleCat.{0} R))) := by
  let actAt (n : SimplexCategoryᵒᵖ) (u : interval.right.obj n) :
      (reducedFreeSimplicialModule R (interval ⊗ X)).obj n ⟶
        (reducedFreeSimplicialModule R (interval ⊗ X)).obj n :=
    ModuleCat.ofHom <| smashReducedFreeLift
      (fun t x ↦ ReducedFreeModule.mk R (smashMk (maxSimplex t u) x))
      (fun _ ↦ by rw [maxSimplex_point_left, smashMk_point_left, ReducedFreeModule.mk_self])
      (fun _ ↦ by rw [smashMk_point_right, ReducedFreeModule.mk_self])
  let step (n : SimplexCategoryᵒᵖ)
      (w : T.obj ((reducedFreeSimplicialModule R (interval ⊗ X)).obj n))
      (u : interval.right.obj n) :
      T.obj ((reducedFreeSimplicialModule R (interval ⊗ X)).obj n) :=
    w - (T.map (actAt n u)).hom w
  refine SSet.Homotopy.mk'
    { app n := ↾fun p ↦ step n p.1 p.2
      naturality n m f := ConcreteCategory.hom_ext _ _ fun ⟨w, u⟩ ↦ by
        change step m ((T.map ((reducedFreeSimplicialModule R _).map f)).hom w)
            (interval.right.map f u) =
          (T.map ((reducedFreeSimplicialModule R _).map f)).hom (step n w u)
        simp only [step, map_sub]; congr 1
        rw [← ModuleCat.comp_apply, ← T.map_comp, ← ModuleCat.comp_apply, ← T.map_comp]
        refine congrArg (fun u ↦ (T.map u).hom w) (ModuleCat.hom_ext <| by
          dsimp only [reducedFreeSimplicialModule_obj, reducedFreeSimplicialModule_map]; ext a
          induction a using smashMk_induction with | h t x
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
            actAt, smashReducedFreeLift_mk, ReducedFreeModule.map_mk, map_smashMk]
          exact congrArg (fun z ↦ ReducedFreeModule.mk R (smashMk z _))
            (map_maxSimplex f t u).symm) } ?_ ?_
  · ext n w
    let w' : T.obj ((reducedFreeSimplicialModule R (interval ⊗ X)).obj n) := w
    change step n w' ((SSet.stdSimplex.δ (1 : Fin 2)).app n (SSet.stdSimplex.const 0 0 n)) =
      (T.map ((reducedFreeSimplicialModule R _).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op)).hom 0
    have hid : actAt n (intervalZero n) = 𝟙 _ := ModuleCat.hom_ext <| by
      dsimp only [reducedFreeSimplicialModule_obj]; ext a
      induction a using smashMk_induction with | h t x
      simp [actAt, smashReducedFreeLift_mk, maxSimplex_zero_right]
    rw [interval_δ_one_app, map_zero]
    change w' - (T.map (actAt n (intervalZero n))).hom w' = 0
    rw [hid, T.map_id]; exact sub_self w'
  · ext n w
    let w' : T.obj ((reducedFreeSimplicialModule R (interval ⊗ X)).obj n) := w
    change step n w' ((SSet.stdSimplex.δ (0 : Fin 2)).app n (SSet.stdSimplex.const 0 0 n)) = w'
    have hz : actAt n (interval.point n) = 0 := ModuleCat.hom_ext <| by
      dsimp only [reducedFreeSimplicialModule_obj]; ext a
      induction a using smashMk_induction with | h t x
      change smashReducedFreeLift _ _ _ (ReducedFreeModule.mk R (smashMk t x)) = 0
      rw [smashReducedFreeLift_mk, maxSimplex_point_right, smashMk_point_left,
        ReducedFreeModule.mk_self]
    rw [interval_δ_zero_app]
    change w' - (T.map (actAt n (interval.point n))).hom w' = w'
    rw [hz, T.map_zero]; exact sub_zero w'

private lemma isWeakHomotopyEquivalence_curriedAdditiveAction
    (T : ModuleCat.{0} R ⥤ ModuleCat.{0} R) [T.Additive] (X : PointedSSet.{0}) :
    SSet.IsWeakHomotopyEquivalence
      (Functor.whiskerRight (curriedAdditiveAction T (𝟙 (circle ⊗ X)))
        (forget (ModuleCat.{0} R))) := by
  let G := reducedFreeSimplicialModule R (circle ⊗ X) ⋙ T
  have hG₀ : Subsingleton (G _⦋0⦌) := by
    have hpt (a : (circle ⊗ X).right _⦋0⦌) : a = (circle ⊗ X).point (op ⦋0⦌) := by
      induction a using smashMk_induction with | h u x
      rw [subsingleton_circle_zero.elim u (circle.point (op ⦋0⦌)), smashMk_point_left]
    have hsub0 : Subsingleton ((reducedFreeSimplicialModule R (circle ⊗ X)) _⦋0⦌) :=
      ⟨fun a b ↦ by
        have h0 (v : ReducedFreeModule R ((circle ⊗ X).point (op ⦋0⦌))) : v = 0 := by
          induction v using ReducedFreeModule.induction_on with
          | zero => rfl
          | add _ _ hx hy => rw [hx, hy, add_zero]
          | smul_mk _ s => rw [hpt s, ReducedFreeModule.mk_self, smul_zero]
        exact (h0 a).trans (h0 b).symm⟩
    have hzero : IsZero ((reducedFreeSimplicialModule R (circle ⊗ X)) _⦋0⦌) :=
      { unique_to := fun Y ↦ ⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
          rw [hsub0.elim x 0, map_zero]; rfl⟩
        unique_from := fun Y ↦ ⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
          hsub0.elim _ _⟩ }
    have hT0 : IsZero (G _⦋0⦌) := T.map_isZero hzero
    exact ⟨fun a b ↦ by
      have hid : 𝟙 (G _⦋0⦌) = 0 := hT0.eq_of_src _ _
      exact (by simpa using congrArg (fun f ↦ f.hom a) hid : a = 0).trans
        (by simpa using congrArg (fun f ↦ f.hom b) hid : b = 0).symm⟩
  let hMap : interval ⊗ (interval ⊗ X) ⟶ circle ⊗ X :=
    (α_ interval interval X).inv ≫ ((intervalMax ≫ circleQuotient) ▷ X)
  let σMod := curriedAdditiveAction T (𝟙 (circle ⊗ X))
  have htop0 :
      Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)) T ≫
      Functor.whiskerRight
        (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)) T = 0 := by
    ext n : 1
    obtain ⟨-, -, -, -, hpi, -⟩ := reducedFree_topRow_split (R := R) X n
    let fi := (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)).app n
    let fp := (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)).app n
    change T.map fi ≫ T.map fp = 0
    rw [← T.map_comp, show fi ≫ fp = 0 from ModuleCat.hom_ext hpi, T.map_zero]
  have hbot0 : basedMapsPre circleQuotient G ≫ basedMapsEvalZero G = 0 := by
    ext n : 2; refine LinearMap.ext fun φ ↦ ?_
    change ((basedMapsEvalZero G).app n).hom (((basedMapsPre circleQuotient G).app n).hom φ) = 0
    rw [basedMapsEvalZero_app_apply, basedMapsEval_basedMapsPre_app, circleQuotient_app_zero,
      basedMapsEval_point]
  let φ : ShortComplex.mk
        (Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)) T)
        (Functor.whiskerRight (reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)) T)
        htop0 ⟶
      ShortComplex.mk (basedMapsPre circleQuotient G) (basedMapsEvalZero G) hbot0 :=
    { τ₁ := σMod
      τ₂ := curriedAdditiveAction T hMap
      τ₃ := 𝟙 G
      comm₁₂ := by
        ext n : 2; refine LinearMap.ext fun w ↦ basedMapsType_ext fun k f s ↦ ?_
        let u₁ : (reducedFreeSimplicialModule R X).obj n ⟶
            (reducedFreeSimplicialModule R (circle ⊗ X)).obj k :=
          ModuleCat.ofHom (ReducedFreeModule.map R
            (fun y ↦ smashMk (circleQuotient.right.app k s) (X.right.map f y))
            (by rw [X.map_point, smashMk_point_right]))
        let u₂ : (reducedFreeSimplicialModule R (interval ⊗ X)).obj n ⟶
            (reducedFreeSimplicialModule R (circle ⊗ X)).obj k :=
          ModuleCat.ofHom (ReducedFreeModule.map R
            (fun y ↦ hMap.right.app k (smashMk s ((interval ⊗ X).right.map f y)))
            (by rw [(interval ⊗ X).map_point, smashMk_point_right, app_point]))
        let u₃ := (reducedFreeSimplicialModuleMap (R := R) (intervalZeroIncl X)).app n
        change basedMapsEval (((basedMapsPre circleQuotient G).app n).hom ((σMod.app n).hom w))
          f s = (T.map u₂).hom ((T.map u₃).hom w)
        rw [basedMapsEval_basedMapsPre_app]
        change (T.map u₁).hom w = (T.map u₂).hom ((T.map u₃).hom w)
        rw [← ModuleCat.comp_apply, ← T.map_comp]
        refine congrArg (fun u ↦ (T.map u).hom w) (ModuleCat.hom_ext <| by
          dsimp only [u₁, u₂, u₃, reducedFreeSimplicialModule_obj, reducedFreeSimplicialModuleMap]
          ext x
          have hix : (interval ⊗ X).right.map f ((intervalZeroIncl X).right.app n x) =
              smashMk (intervalZero k) (X.right.map f x) :=
            (map_smashMk f (intervalZero n) x).trans (congrArg (smashMk · _) (map_intervalZero f))
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
            ReducedFreeModule.map_mk, hix, hMap, comp_right_app_apply, associator_inv_app_smashMk,
            whiskerRight_app_smashMk, intervalZero_def, intervalMax_app_smashMk_zero_right])
      comm₂₃ := by
        ext n : 2; refine LinearMap.ext fun w ↦ ?_
        change ((basedMapsEvalZero G).app n).hom
            (((curriedAdditiveAction T hMap).app n).hom w) =
          (T.map ((reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)).app n)).hom w
        rw [basedMapsEvalZero_app_apply]
        change (T.map (ModuleCat.ofHom (ReducedFreeModule.map R
            (fun y ↦ hMap.right.app n (smashMk (intervalZero n)
              ((interval ⊗ X).right.map (𝟙 n) y)))
            (by rw [(interval ⊗ X).map_point, smashMk_point_right, app_point])))).hom w =
          (T.map ((reducedFreeSimplicialModuleMap (R := R) (circleQuotient ▷ X)).app n)).hom w
        dsimp only [reducedFreeSimplicialModuleMap]
        refine congrArg (fun u ↦ (T.map u).hom w) (ModuleCat.hom_ext <| by
          dsimp only [reducedFreeSimplicialModule_obj]; ext a
          induction a using smashMk_induction with | h t x
          have hid : (interval ⊗ X).right.map (𝟙 n) (smashMk t x) = smashMk t x := by
            rw [(interval ⊗ X).right.map_id]; rfl
          simp only [ModuleCat.hom_ofHom, ReducedFreeModule.map_mk, hid, hMap,
            comp_right_app_apply, associator_inv_app_smashMk, whiskerRight_app_smashMk,
            intervalZero_def, intervalMax_app_smashMk_zero_left]) }
  let C := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)
  exact (isWeakHomotopyEquivalence_iff_isIso_homologyMap_alternatingFaceMapComplex σMod).2 <|
    isIso_homologyMap_of_acyclic_middle (C.mapShortComplex.map φ)
      (shortExact_topRow_additive T X htop0) (shortExact_bottomRow G hG₀ hbot0)
      (isZero_homology_alternatingFaceMapComplex_of_homotopy _ (contractionAdditiveInterval T X))
      (isZero_homology_alternatingFaceMapComplex_of_homotopy _ (contractionBasedMapsInterval G))
      (fun k ↦ by change IsIso (HomologicalComplex.homologyMap (C.map (𝟙 G)) k)
                  rw [C.map_id]; infer_instance)

end AdditiveRing

/-- **Loop–suspension weak homotopy equivalence for reduced free `R`-modules**: for every ring `R`
and every pointed simplicial set `X`, the adjoint loop–suspension morphism
`R~[X] ⟶ Ω(R~[S¹ ∧ X])` is a weak homotopy equivalence on underlying simplicial sets. -/
theorem isWeakHomotopyEquivalence_reducedFree_loopSuspension (R : Type) [Ring R]
    (X : PointedSSet.{0}) :
    SSet.IsWeakHomotopyEquivalence (MonoidalClosed.curry (reducedFreeAct R circle X)).right := by
  let G := reducedFreeSimplicialModule R (circle ⊗ X) ⋙ 𝟭 (ModuleCat.{0} R)
  let eX : (reducedFreeSimplicialModule R X ⋙ 𝟭 _) ⋙ forget (ModuleCat.{0} R) ≅
      ((reducedFree R).obj X).right :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eSX : simplicialModuleToPointed G ≅ (reducedFree R).obj (circle ⊗ X) :=
    Under.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)) (by ext; rfl)
  let eY : basedMapsSimplicialModule circle G ⋙ forget (ModuleCat.{0} R) ≅
      ((PointedSSet.ihom circle).obj ((reducedFree R).obj (circle ⊗ X))).right :=
    basedMapsForgetIso circle G ≪≫
      (Under.forget (Δ[0] : SSet.{0})).mapIso ((PointedSSet.ihom circle).mapIso eSX)
  refine (whe_iff_of_comm (u := eX.hom) (v := eY.hom) ?_).1
    (isWeakHomotopyEquivalence_curriedAdditiveAction (𝟭 (ModuleCat.{0} R)) X)
  ext n v m f s
  change eSX.hom.right.app m (basedMapsEval ((curriedAdditiveAction (𝟭 (ModuleCat.{0} R))
      (𝟙 (circle ⊗ X))).app n v : basedMapsType circle G n) f s) =
    (((MonoidalClosed.curry (reducedFreeAct R circle X)).right.app n v :
      (basedMaps circle ((reducedFree R).obj (circle ⊗ X))).obj n).1.app m f s)
  rw [curry_right_app_coe_app_apply, reducedFreeAct_app_smashMk, reducedFree_obj_map,
    ReducedFreeModule.map_map]
  rfl

section CommRingTensor

private noncomputable def rTensorFunctor (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj N := ModuleCat.of R (N ⊗[R] M)
  map f := ModuleCat.ofHom (LinearMap.rTensor M f.hom)
  map_id N := ModuleCat.hom_ext (LinearMap.rTensor_id M N)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp M g.hom f.hom)

private instance rTensorFunctor_additive (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] : (rTensorFunctor R M).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.rTensor_add M _ _)

/-- **Loop–suspension weak homotopy equivalence for reduced free modules with coefficients**:
for every commutative ring `R`, `R`-module `M`, and pointed simplicial set `X`, the adjoint
loop–suspension morphism `M~[X] ⟶ Ω(M~[S¹ ∧ X])` is a weak homotopy equivalence on underlying
simplicial sets. -/
theorem isWeakHomotopyEquivalence_reducedFreeTensor_loopSuspension (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] (X : PointedSSet.{0}) :
    SSet.IsWeakHomotopyEquivalence
      (MonoidalClosed.curry (reducedFreeι R circle ▷ (reducedFreeTensor R M).obj X ≫
        reducedFreeTensorAct R M circle X)).right := by
  let T := rTensorFunctor R M
  let G := reducedFreeSimplicialModule R (circle ⊗ X) ⋙ T
  let eX : (reducedFreeSimplicialModule R X ⋙ T) ⋙ forget (ModuleCat.{0} R) ≅
      ((reducedFreeTensor R M).obj X).right :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eSX : simplicialModuleToPointed G ≅ (reducedFreeTensor R M).obj (circle ⊗ X) :=
    Under.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)) (by ext; rfl)
  let eY : basedMapsSimplicialModule circle G ⋙ forget (ModuleCat.{0} R) ≅
      ((PointedSSet.ihom circle).obj ((reducedFreeTensor R M).obj (circle ⊗ X))).right :=
    basedMapsForgetIso circle G ≪≫
      (Under.forget (Δ[0] : SSet.{0})).mapIso ((PointedSSet.ihom circle).mapIso eSX)
  refine (whe_iff_of_comm (u := eX.hom) (v := eY.hom) ?_).1
    (isWeakHomotopyEquivalence_curriedAdditiveAction T X)
  ext n w m f s
  change eSX.hom.right.app m (basedMapsEval ((curriedAdditiveAction T
      (𝟙 (circle ⊗ X))).app n w : basedMapsType circle G n) f s) =
    (((MonoidalClosed.curry (reducedFreeι R circle ▷ (reducedFreeTensor R M).obj X ≫
        reducedFreeTensorAct R M circle X)).right.app n (eX.hom.app n w) :
      (basedMaps circle ((reducedFreeTensor R M).obj (circle ⊗ X))).obj n).1.app m f s)
  rw [curry_right_app_coe_app_apply, comp_right_app_apply, whiskerRight_app_smashMk,
    reducedFreeι_right_app, reducedFreeTensorAct_app_smashMk, reducedFreeTensor_obj_map,
    ← LinearMap.rTensor_comp_apply]
  refine congrArg (fun g ↦ LinearMap.rTensor M g (eX.hom.app n w)) ?_
  ext y; simp [ReducedFreeModule.map_mk]

end CommRingTensor

end LoopSuspension

end TauCeti.PointedSSet
