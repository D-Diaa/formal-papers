module

public import PaperLib.AlgebraicTopology.DGNerve.HomotopyLimits
public import TauCeti.CategoryTheory.DG.SingleObj
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
public import TauCeti.Algebra.Homology.Embedding.TruncLE
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.CategoryTheory.DG.CochainComplex.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Module.GradedModule.Trivial
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.CategoryTheory.Enriched.EnrichedCat
import TauCeti.Topology.PathSpace.Loop
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# DG Homotopy Pullback Cocone Fibers and Double-Loop Homology Coherence

This module connects enriched DG homotopy pullbacks
(`CategoryTheory.EnrichedFunctor.homotopyPullbackDGMap`, `homotopyPullbackDGFst`,
`homotopyPullbackDGSnd`, and `pathDG`) with shifted hom-complex fibers, zero-augmentation
single-object DG categories (`DGSingleObj`), and double-loop singular/cubical homology
Hurewicz isomorphisms.

## Main Results

- `homotopyPullbackDGMap_projection_natural`: naturality of `homotopyPullbackDGFst` and
  `homotopyPullbackDGSnd` with `homotopyPullbackDGMap` on objects, homotopy categories, and
  quasi-equivalence homology isomorphisms.
- `homotopyPullbackCoconeFiber`: shifted hom-complex kernel of `(fst, snd)` inside
  `homotopyPullbackHomComplex`, together with its shift-degree cohomology equivalence
  `coconeFiberHomologyLinearEquiv : (homotopyPullbackCoconeFiber F₁ F₂ X Y).homology n ≃ₗ[R]
  DGCohomology R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)`.
- `homotopyPullbackDGMap_pathSpace_fiber`: specialization of `homotopyPullbackDGMap` to
  `pathDG` and homotopy fibers over zero-augmentation single-object DG categories, commuting
  with projections and shift-degree homology on `homotopyPullbackCoconeFiber`.
- `doubleLoop_homologyAddEquiv_coherence`: unified coherence diagram across
  `TauCeti.doubleLoopSpaceHomologyAddEquiv`, `TauCeti.MooreLoopSpace.doubleHomologyAddEquiv`,
  `TauCeti.MooreLoopSpace.doubleCubicalHomologyAddEquiv`, `doubleFirstHomologyAddEquiv`,
  `doubleFirstCubicalHomologyAddEquiv`, and `CochainComplex` / `DGCohomology` via
  `ComplexShape.embeddingDownNat`.

All results are proved under standard Lean axioms.
-/

namespace AlgebraicTopology.MooreLoopSuspensionInterop

open CategoryTheory CategoryTheory.EnrichedFunctor TauCeti

universe v u u₁ u₂ u₃ u₄ u₅ u₆

public section

section ProjectionNaturality

/-- Object-level projection naturality of `homotopyPullbackDGMap` with respect to
`homotopyPullbackDGFst` and `homotopyPullbackDGSnd`, together with projection functoriality on
`dgMap` and homology-isomorphism transfer under quasi-equivalences. -/
theorem homotopyPullbackDGMap_projection_natural
    {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    {C₁' : Type u₄} {C₂' : Type u₅} {D' : Type u₆}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    [DGCategory R C₁'] [DGCategory R C₂'] [DGCategory R D']
    {F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
    {F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D}
    {F₁' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁' D'}
    {F₂' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂' D'}
    {G₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₁'}
    {G₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ C₂'}
    {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D'}
    (h₁ : F₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₁.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₁')
    (h₂ : F₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G₂.comp (CochainComplex (ModuleCat.{v} R) ℤ) F₂') :
    (∀ X : HomotopyPullbackDGObj F₁ F₂,
        ((homotopyPullbackDGMap h₁ h₂).comp (CochainComplex (ModuleCat.{v} R) ℤ)
            (homotopyPullbackDGFst F₁' F₂')).obj X =
          ((homotopyPullbackDGFst F₁ F₂).comp (CochainComplex (ModuleCat.{v} R) ℤ) G₁).obj X) ∧
      (∀ X : HomotopyPullbackDGObj F₁ F₂,
        ((homotopyPullbackDGMap h₁ h₂).comp (CochainComplex (ModuleCat.{v} R) ℤ)
            (homotopyPullbackDGSnd F₁' F₂')).obj X =
          ((homotopyPullbackDGSnd F₁ F₂).comp (CochainComplex (ModuleCat.{v} R) ℤ) G₂).obj X) ∧
      (∀ (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) (u : DGHom R n X Y),
        (homotopyPullbackDGFst F₁ F₂).dgMap n u = u.1 ∧
          (homotopyPullbackDGSnd F₁ F₂).dgMap n u = u.2.1) ∧
      (G₁.IsQuasiEquivalence → G₂.IsQuasiEquivalence → H.IsQuasiEquivalence →
        ∀ (X Y : HomotopyPullbackDGObj F₁ F₂),
          QuasiIso ((homotopyPullbackDGMap h₁ h₂).map X Y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    change (homotopyPullbackDGFst F₁' F₂').obj ((homotopyPullbackDGMap h₁ h₂).obj X) =
      G₁.obj ((homotopyPullbackDGFst F₁ F₂).obj X)
    rw [homotopyPullbackDGFst_obj, homotopyPullbackDGFst_obj, homotopyPullbackDGMap_obj_fst]
  · intro X
    change (homotopyPullbackDGSnd F₁' F₂').obj ((homotopyPullbackDGMap h₁ h₂).obj X) =
      G₂.obj ((homotopyPullbackDGSnd F₁ F₂).obj X)
    rw [homotopyPullbackDGSnd_obj, homotopyPullbackDGSnd_obj, homotopyPullbackDGMap_obj_snd]
  · intro X Y n u
    exact ⟨homotopyPullbackDGFst_dgMap F₁ F₂ n u, homotopyPullbackDGSnd_dgMap F₁ F₂ n u⟩
  · intro hG₁ hG₂ hH X Y
    have hqe := isQuasiEquivalence_homotopyPullbackDGMap h₁ h₂ hG₁ hG₂ hH
    exact quasiIso_map_of_isQuasiFullyFaithful
      ((EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj _).1 hqe).1
      X Y

end ProjectionNaturality

section CoconeFiber

/-- Shifted hom-complex kernel of the projections `(fst, snd)` inside
`homotopyPullbackHomComplex`. -/
@[expose]
noncomputable def homotopyPullbackCoconeFiber {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of
    (fun n : ℤ => ModuleCat.of R (DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)))
    (fun n => ModuleCat.ofHom
      ((castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1)).comp
        (-(dgDifferential R (n - 1)))))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.neg_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      have hcast :
          ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d ((n + 1) - 1) ((n + 1) - 1 + 1)).hom
              (castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1)
                (-(dgDifferential R (n - 1) w))) =
            castDeg R (by omega : (n - 1) + 1 + 1 = (n + 1) - 1 + 1)
              (((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d
                ((n - 1) + 1) ((n - 1) + 1 + 1)).hom (-(dgDifferential R (n - 1) w))) :=
        TauCeti.d_castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1)
          (by omega : (n - 1) + 1 + 1 = (n + 1) - 1 + 1) (-(dgDifferential R (n - 1) w))
      change (castDeg R (by omega : (n + 1 - 1) + 1 = (n + 1 + 1) - 1))
          (-(((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d
              ((n + 1) - 1) ((n + 1) - 1 + 1)).hom
            ((castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1))
              (-(dgDifferential R (n - 1) w))))) = 0
      rw [hcast]
      simp only [map_neg, neg_neg]
      have hsq :
          ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d
              ((n - 1) + 1) ((n - 1) + 1 + 1)).hom (dgDifferential R (n - 1) w) = 0 :=
        TauCeti.dgDifferential_dgDifferential R w
      rw [hsq]
      simp)

private theorem homotopyPullbackCoconeFiber_d_eq {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (i j : ℤ) (hij : i + 1 = j)
    (w : DGHom R (i - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) :
    ((homotopyPullbackCoconeFiber F₁ F₂ X Y).d i j).hom w =
      castDeg R (by omega : (i - 1) + 1 = j - 1) (-(dgDifferential R (i - 1) w)) := by
  subst hij
  dsimp only [homotopyPullbackCoconeFiber]
  rw [CochainComplex.of_d]
  rfl

@[simp]
theorem homotopyPullbackCoconeFiber_X {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    (homotopyPullbackCoconeFiber F₁ F₂ X Y).X n =
      ModuleCat.of R (DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) :=
  rfl

/-- Evaluation of the differential of `homotopyPullbackCoconeFiber` at `(n, n + 1)`. -/
theorem homotopyPullbackCoconeFiber_d_succ {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ)
    (w : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) :
    ((homotopyPullbackCoconeFiber F₁ F₂ X Y).d n (n + 1)).hom w =
      castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1) (-(dgDifferential R (n - 1) w)) :=
  homotopyPullbackCoconeFiber_d_eq F₁ F₂ X Y n (n + 1) rfl w

/-- Canonical cochain complex inclusion `w ↦ (0, 0, w)` of `homotopyPullbackCoconeFiber` into
`homotopyPullbackHomComplex`. -/
noncomputable def homotopyPullbackCoconeFiberIncl {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) :
    homotopyPullbackCoconeFiber F₁ F₂ X Y ⟶ homotopyPullbackHomComplex F₁ F₂ X Y where
  f n := ModuleCat.ofHom
    { toFun w := ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), w)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    let w' : DGHom R (i - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w
    rw [homotopyPullbackHomComplex_d_succ]
    change homotopyPullbackDiff F₁ F₂ X Y i (0, 0, w') =
      (0, 0, ((homotopyPullbackCoconeFiber F₁ F₂ X Y).d i (i + 1)).hom w')
    rw [homotopyPullbackCoconeFiber_d_succ F₁ F₂ X Y i w']
    refine Prod.ext (map_zero (dgDifferential R i))
      (Prod.ext (map_zero (dgDifferential R i)) ?_)
    have hd : ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (i - 1) ((i + 1) - 1)).hom w' =
        castDeg R (by omega : (i - 1) + 1 = (i + 1) - 1) (dgDifferential R (i - 1) w') := by
      have hd0 := TauCeti.d_castDeg R (X := F₁.obj X.fst) (Y := F₂.obj Y.snd)
        (a := i - 1) (b := i - 1) (a' := (i - 1) + 1) (b' := (i + 1) - 1) rfl (by omega) w'
      rw [TauCeti.castDeg_self] at hd0
      exact hd0
    change dgComp R (F₁.dgMap i (0 : DGHom R i X.fst Y.fst)) Y.equiv.hom
          (by omega : i + 0 = (i + 1) - 1) -
        dgComp R X.equiv.hom (F₂.dgMap i (0 : DGHom R i X.snd Y.snd))
          (by omega : 0 + i = (i + 1) - 1) -
        ((dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)).d (i - 1) ((i + 1) - 1)).hom w' =
      castDeg R (by omega : (i - 1) + 1 = (i + 1) - 1) (-(dgDifferential R (i - 1) w'))
    simp only [map_zero, TauCeti.zero_dgComp, TauCeti.dgComp_zero, sub_self, zero_sub, hd,
      map_neg]

/-- Evaluation of `homotopyPullbackCoconeFiberIncl` in degree `n`. -/
theorem homotopyPullbackCoconeFiberIncl_f {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ)
    (w : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)) :
    ((homotopyPullbackCoconeFiberIncl F₁ F₂ X Y).f n).hom w =
      ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), w) := by
  rw [homotopyPullbackCoconeFiberIncl]
  rfl

/-- Degreewise injectivity of `homotopyPullbackCoconeFiberIncl`. -/
theorem homotopyPullbackCoconeFiberIncl_injective {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    Function.Injective ((homotopyPullbackCoconeFiberIncl F₁ F₂ X Y).f n).hom := by
  intro w₁ w₂ h
  let w₁' : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w₁
  let w₂' : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w₂
  have h' : ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), w₁') =
      ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), w₂') := by
    exact h
  exact congrArg (fun p => p.2.2) h'

/-- The image of `homotopyPullbackCoconeFiberIncl` in degree `n` is precisely the joint kernel
of the two DG projections `homotopyPullbackDGFst` and `homotopyPullbackDGSnd`. -/
theorem range_homotopyPullbackCoconeFiberIncl {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    Set.range ((homotopyPullbackCoconeFiberIncl F₁ F₂ X Y).f n).hom =
      {u : HomotopyPullbackDGHom F₁ F₂ n X Y |
        (homotopyPullbackDGFst F₁ F₂).dgMap n (u : DGHom R n X Y) = 0 ∧
          (homotopyPullbackDGSnd F₁ F₂).dgMap n (u : DGHom R n X Y) = 0} := by
  ext u
  let u' : DGHom R n X Y := u
  constructor
  · rintro ⟨w, rfl⟩
    let w' : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w
    let z : DGHom R n X Y := ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), w')
    change (homotopyPullbackDGFst F₁ F₂).dgMap n z = 0 ∧
      (homotopyPullbackDGSnd F₁ F₂).dgMap n z = 0
    rw [homotopyPullbackDGFst_dgMap F₁ F₂ n z, homotopyPullbackDGSnd_dgMap F₁ F₂ n z]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have h1' : u'.1 = 0 := by
      have h : (homotopyPullbackDGFst F₁ F₂).dgMap n u' = 0 := h1
      rw [homotopyPullbackDGFst_dgMap F₁ F₂ n u'] at h
      exact h
    have h2' : u'.2.1 = 0 := by
      have h : (homotopyPullbackDGSnd F₁ F₂).dgMap n u' = 0 := h2
      rw [homotopyPullbackDGSnd_dgMap F₁ F₂ n u'] at h
      exact h
    refine ⟨u'.2.2, ?_⟩
    change ((0 : DGHom R n X.fst Y.fst), (0 : DGHom R n X.snd Y.snd), u'.2.2) = u'
    exact Prod.ext h1'.symm (Prod.ext h2'.symm rfl)

/-- Degreewise shift-degree cohomology identification for `homotopyPullbackCoconeFiber`:
`(homotopyPullbackCoconeFiber F₁ F₂ X Y).homology n ≃ₗ[R]
DGCohomology R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd)`. -/
noncomputable def coconeFiberHomologyLinearEquiv {R : Type v} [CommRing R]
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [DGCategory R C₁] [DGCategory R C₂] [DGCategory R D]
    (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D)
    (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₂ D)
    (X Y : HomotopyPullbackDGObj F₁ F₂) (n : ℤ) :
    (homotopyPullbackCoconeFiber F₁ F₂ X Y).homology n ≃ₗ[R]
      DGCohomology R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) :=
  let K := homotopyPullbackCoconeFiber F₁ F₂ X Y
  let L := dgHomComplex R (F₁.obj X.fst) (F₂.obj Y.snd)
  let e1 : K.X (n - 1) ≅ L.X (n - 2) :=
    L.XIsoOfEq (by omega : (n - 1) - 1 = n - 2)
  let e2 : K.X n ≅ L.X (n - 1) := Iso.refl _
  let e3 : K.X (n + 1) ≅ L.X n :=
    L.XIsoOfEq (by omega : (n + 1) - 1 = n)
  let sIso : K.sc' (n - 1) n (n + 1) ≅ L.sc' (n - 2) (n - 1) n :=
    ShortComplex.isoMk
      (Iso.mk (-e1.hom) (-e1.inv) (by simp) (by simp))
      e2
      (Iso.mk (-e3.hom) (-e3.inv) (by simp) (by simp))
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro w
        let w1 : DGHom R ((n - 1) - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w
        have h1 : (e1.hom).hom w1 =
            TauCeti.castDeg R (by omega : (n - 1) - 1 = n - 2) w1 := by
          rw [TauCeti.castDeg_def]
          rfl
        change (L.d (n - 2) (n - 1)).hom (-(e1.hom).hom w1) = (K.d (n - 1) n).hom w1
        rw [h1, map_neg, homotopyPullbackCoconeFiber_d_eq F₁ F₂ X Y (n - 1) n (by omega) w1]
        have hd := TauCeti.d_castDeg R (X := F₁.obj X.fst) (Y := F₂.obj Y.snd)
          (by omega : (n - 1) - 1 = n - 2) (by omega : ((n - 1) - 1) + 1 = n - 1) w1
        rw [hd, ← map_neg])
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro w
        let w0 : DGHom R (n - 1) (F₁.obj X.fst) (F₂.obj Y.snd) := w
        have hd : (L.d (n - 1) n).hom w0 =
            TauCeti.castDeg R (by omega : (n - 1) + 1 = n) (dgDifferential R (n - 1) w0) := by
          have hd0 := TauCeti.d_castDeg R (X := F₁.obj X.fst) (Y := F₂.obj Y.snd)
            (a := n - 1) (b := n - 1) (a' := (n - 1) + 1) (b' := n) rfl (by omega) w0
          rw [TauCeti.castDeg_self] at hd0
          exact hd0
        have hk : (K.d n (n + 1)).hom w0 =
            TauCeti.castDeg R (by omega : (n - 1) + 1 = (n + 1) - 1)
              (-(dgDifferential R (n - 1) w0)) :=
          homotopyPullbackCoconeFiber_d_eq F₁ F₂ X Y n (n + 1) rfl w0
        have hdef : ∀ z : DGHom R ((n + 1) - 1) (F₁.obj X.fst) (F₂.obj Y.snd),
            (e3.hom).hom z = TauCeti.castDeg R (by omega : (n + 1) - 1 = n) z := by
          intro z
          rw [TauCeti.castDeg_def]
          rfl
        change (L.d (n - 1) n).hom w0 = -(e3.hom).hom ((K.d n (n + 1)).hom w0)
        rw [hdef ((K.d n (n + 1)).hom w0), hk, map_neg, map_neg, neg_neg,
          TauCeti.castDeg_castDeg, hd])
  let hIso : K.homology n ≅ L.homology (n - 1) :=
    (K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp)).trans
      (((ShortComplex.homologyFunctor (ModuleCat.{v} R)).mapIso sIso).trans
        (L.homologyIsoSc' (n - 2) (n - 1) n (by simp; omega) (by simp)).symm)
  { toFun := hIso.hom.hom
    invFun := hIso.inv.hom
    map_add' := fun x y => map_add hIso.hom.hom x y
    map_smul' := fun r x => map_smul hIso.hom.hom r x
    left_inv := fun x => by
      change (hIso.hom ≫ hIso.inv).hom x = x
      rw [hIso.hom_inv_id]
      rfl
    right_inv := fun y => by
      change (hIso.inv ≫ hIso.hom).hom y = y
      rw [hIso.inv_hom_id]
      rfl }

end CoconeFiber

section PathSpaceAndZeroAugmentation

private theorem trivialGrading_subsingleton {R : Type v} [CommRing R] {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (DGHom R n
      (DGSingleObj.star (isDGAlgebra_trivialGrading R))
      (DGSingleObj.star (isDGAlgebra_trivialGrading R))) := by
  have hinj : Function.Injective (DGSingleObj.dgHomEquiv
      (h := isDGAlgebra_trivialGrading R)
      (DGSingleObj.star (isDGAlgebra_trivialGrading R))
      (DGSingleObj.star (isDGAlgebra_trivialGrading R)) n) :=
    (DGSingleObj.dgHomEquiv _ _ n).injective
  refine ⟨fun a b => hinj ?_⟩
  ext1
  have ha0 : (DGSingleObj.dgHomEquiv _ _ n a : R) = 0 := by
    have hmem := (DGSingleObj.dgHomEquiv _ _ n a).2
    rcases (TauCeti.mem_trivialGrading_iff (R := R) (A := R)).mp hmem with h0 | h0
    · exact absurd h0 hn
    · exact h0
  have hb0 : (DGSingleObj.dgHomEquiv _ _ n b : R) = 0 := by
    have hmem := (DGSingleObj.dgHomEquiv _ _ n b).2
    rcases (TauCeti.mem_trivialGrading_iff (R := R) (A := R)).mp hmem with h0 | h0
    · exact absurd h0 hn
    · exact h0
  rw [ha0, hb0]

/-- Degreewise linear map from the single-object trivial-grading DG category `DGSingleObj` to
`DGHom R n y₀ y₀`, given by scalar multiplication on `dgId R y₀` in degree `0` and `0`
otherwise. -/
@[expose]
noncomputable def dgPointMap (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) (X Y : DGSingleObj (isDGAlgebra_trivialGrading R)) (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n y₀ y₀ :=
  if hn : n = 0 then
    { toFun f :=
        castDeg R hn.symm
          ((DGSingleObj.dgHomEquiv (h := isDGAlgebra_trivialGrading R) X Y 0
              (castDeg R hn f) : R) • dgId R y₀)
      map_add' := fun f g => by simp [map_add, add_smul]
      map_smul' := fun r f => by simp [map_smul, mul_smul] }
  else 0

private theorem dgPointMap_zero (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) (X Y : DGSingleObj (isDGAlgebra_trivialGrading R)) (f : DGHom R 0 X Y) :
    dgPointMap R y₀ X Y 0 f =
      ((DGSingleObj.dgHomEquiv (h := isDGAlgebra_trivialGrading R) X Y 0 f : R) • dgId R y₀) := by
  simp [dgPointMap, TauCeti.castDeg_self]

private theorem dgPointMap_of_ne_zero (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) (X Y : DGSingleObj (isDGAlgebra_trivialGrading R)) {n : ℤ} (hn : n ≠ 0)
    (f : DGHom R n X Y) :
    dgPointMap R y₀ X Y n f = 0 := by
  simp [dgPointMap, hn]

/-- Basepoint DG functor from the single-object trivial-grading DG category `DGSingleObj`
to an arbitrary DG category `D`, picking an object `y₀ : D`. -/
@[expose]
noncomputable def dgPointFunctor (R : Type v) [CommRing R] (D : Type u) [DGCategory R D]
    (y₀ : D) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGSingleObj (isDGAlgebra_trivialGrading R)) D :=
  EnrichedFunctor.ofDGMap
    (fun _ => y₀)
    (fun {X Y} n => dgPointMap R y₀ X Y n)
    (by
      intro X Y n f
      by_cases hn : n = 0
      · subst hn
        rw [dgPointMap_of_ne_zero R y₀ X Y (by decide), dgPointMap_zero, map_smul,
          TauCeti.dgDifferential_dgId, smul_zero]
      · have hX : X = DGSingleObj.star (isDGAlgebra_trivialGrading R) := Subsingleton.elim _ _
        have hY : Y = DGSingleObj.star (isDGAlgebra_trivialGrading R) := Subsingleton.elim _ _
        subst hX
        subst hY
        have hsub := trivialGrading_subsingleton (R := R) hn
        rw [Subsingleton.elim f 0, map_zero, map_zero, map_zero, map_zero])
    (by
      intro X
      rw [dgPointMap_zero, DGSingleObj.dgHomEquiv_dgId, one_smul])
    (by
      intro X Y Z p q n f g hpq
      by_cases hp : p = 0
      · subst hp
        by_cases hq : q = 0
        · subst hq
          have hn : n = 0 := by omega
          subst hn
          rw [dgPointMap_zero, dgPointMap_zero, dgPointMap_zero, TauCeti.smul_dgComp,
            TauCeti.dgComp_smul, TauCeti.dgId_dgComp, smul_smul]
          congr 1
          have hcomp := DGSingleObj.dgHomEquiv_dgComp (h := isDGAlgebra_trivialGrading R)
            f g hpq
          simp only [zero_mul, Int.negOnePow_zero, one_smul] at hcomp
          rw [hcomp, mul_comm]
        · have hn : n ≠ 0 := by omega
          rw [dgPointMap_of_ne_zero R y₀ X Z hn, dgPointMap_of_ne_zero R y₀ Y Z hq,
            TauCeti.dgComp_zero]
      · rw [dgPointMap_of_ne_zero R y₀ X Y hp, TauCeti.zero_dgComp]
        by_cases hn : n = 0
        · subst hn
          have hX : X = DGSingleObj.star (isDGAlgebra_trivialGrading R) := Subsingleton.elim _ _
          have hY : Y = DGSingleObj.star (isDGAlgebra_trivialGrading R) := Subsingleton.elim _ _
          subst hX
          subst hY
          have hsub := trivialGrading_subsingleton (R := R) hp
          rw [Subsingleton.elim f 0, TauCeti.zero_dgComp, map_zero]
        · rw [dgPointMap_of_ne_zero R y₀ X Z hn])

private theorem dgPointFunctor_dgMap (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) {X Y : DGSingleObj (isDGAlgebra_trivialGrading R)} (n : ℤ) (f : DGHom R n X Y) :
    (dgPointFunctor R D y₀).dgMap n f = dgPointMap R y₀ X Y n f := by
  rw [EnrichedFunctor.dgMap_apply]
  rfl

@[simp]
theorem dgPointFunctor_obj (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) (X : DGSingleObj (isDGAlgebra_trivialGrading R)) :
    (dgPointFunctor R D y₀).obj X = y₀ :=
  rfl

/-- Action of `dgPointFunctor` on degree-`0` morphisms. -/
theorem dgPointFunctor_dgMap_zero (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) {X Y : DGSingleObj (isDGAlgebra_trivialGrading R)} (f : DGHom R 0 X Y) :
    (dgPointFunctor R D y₀).dgMap 0 f =
      ((DGSingleObj.dgHomEquiv (h := isDGAlgebra_trivialGrading R) X Y 0 f : R) • dgId R y₀) := by
  rw [dgPointFunctor_dgMap, dgPointMap_zero]

/-- Vanishing of `dgPointFunctor` on morphisms of nonzero degree. -/
theorem dgPointFunctor_dgMap_of_ne_zero (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]
    (y₀ : D) {X Y : DGSingleObj (isDGAlgebra_trivialGrading R)} {n : ℤ} (hn : n ≠ 0)
    (f : DGHom R n X Y) :
    (dgPointFunctor R D y₀).dgMap n f = 0 := by
  rw [dgPointFunctor_dgMap, dgPointMap_of_ne_zero R y₀ X Y hn]
  rfl

private theorem comp_eqToHom_of_f_heq {R : Type v} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{v} R) ℤ} {h : L = M}
    {φ : K ⟶ L} {ψ : K ⟶ M}
    (hfg : ∀ (n : ℤ) (f : K.X n), HEq ((φ.f n).hom f) ((ψ.f n).hom f)) :
    φ ≫ eqToHom h = ψ := by
  subst h
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  simpa using eq_of_heq (hfg n f)

/-- Functorial compatibility of `dgPointFunctor` with any DG functor `H : D ⥤ D'`. -/
theorem dgPointFunctor_comp {R : Type v} [CommRing R]
    {D : Type u₃} {D' : Type u₆} [DGCategory R D] [DGCategory R D']
    (H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D') (y₀ : D) :
    (dgPointFunctor R D y₀).comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ)
          (DGSingleObj (isDGAlgebra_trivialGrading R))).comp
        (CochainComplex (ModuleCat.{v} R) ℤ) (dgPointFunctor R D' (H.obj y₀)) := by
  have hobj : ∀ X,
      ((dgPointFunctor R D y₀).comp (CochainComplex (ModuleCat.{v} R) ℤ) H).obj X =
        ((EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ)
            (DGSingleObj (isDGAlgebra_trivialGrading R))).comp
          (CochainComplex (ModuleCat.{v} R) ℤ) (dgPointFunctor R D' (H.obj y₀))).obj X := by
    intro X
    dsimp only [EnrichedFunctor.comp, EnrichedFunctor.id, dgPointFunctor]
    rfl
  refine EnrichedFunctor.ext (V := CochainComplex (ModuleCat.{v} R) ℤ) hobj ?_
  intro A B
  refine comp_eqToHom_of_f_heq fun n f => ?_
  rw [← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply,
    EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap, EnrichedFunctor.id_dgMap]
  have hL : (dgPointFunctor R D y₀).dgMap n f = dgPointMap R y₀ A B n f :=
    dgPointFunctor_dgMap R y₀ n f
  have hR : (dgPointFunctor R D' (H.obj y₀)).dgMap n f = dgPointMap R (H.obj y₀) A B n f :=
    dgPointFunctor_dgMap R (H.obj y₀) n f
  have hEq : H.dgMap (X := y₀) (Y := y₀) n (dgPointMap R y₀ A B n f) =
      dgPointMap R (H.obj y₀) A B n f := by
    by_cases hn : n = 0
    · subst hn
      rw [dgPointMap_zero, dgPointMap_zero, map_smul, EnrichedFunctor.dgMap_dgId]
    · rw [dgPointMap_of_ne_zero R y₀ A B hn, dgPointMap_of_ne_zero R (H.obj y₀) A B hn, map_zero]
  exact heq_of_eq ((congrArg (H.dgMap (X := y₀) (Y := y₀) n) hL).trans (hEq.trans hR.symm))

/-- Specialization of `homotopyPullbackDGMap` to the DG homotopy fiber over a basepoint
via `dgPointFunctor` and zero-augmentation single-object DG categories (`DGSingleObj`). -/
theorem homotopyPullbackDGMap_pathSpace_fiber
    {R : Type v} [CommRing R]
    {C₁ : Type u₁} {D : Type u₃} {C₁' : Type u₄} {D' : Type u₆}
    [DGCategory R C₁] [DGCategory R D] [DGCategory R C₁'] [DGCategory R D']
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ D}
    {F' : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁' D'}
    {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C₁ C₁'}
    {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D D'}
    (h₁ : F.comp (CochainComplex (ModuleCat.{v} R) ℤ) H =
      G.comp (CochainComplex (ModuleCat.{v} R) ℤ) F')
    (y₀ : D) :
    (∀ (n : ℤ), n ≠ 0 →
        Subsingleton (DGHom R n
          (DGSingleObj.star (isDGAlgebra_trivialGrading R))
          (DGSingleObj.star (isDGAlgebra_trivialGrading R)))) ∧
      (∀ (X Y : HomotopyPullbackDGObj F (dgPointFunctor R D y₀)) (n : ℤ),
        Nonempty ((homotopyPullbackCoconeFiber F (dgPointFunctor R D y₀) X Y).homology n ≃ₗ[R]
            DGCohomology R (n - 1) (F.obj X.fst) y₀) ∧
          ((homotopyPullbackDGMap h₁ (dgPointFunctor_comp H y₀)).obj X).fst = G.obj X.fst ∧
          (G.IsQuasiEquivalence → H.IsQuasiEquivalence →
            QuasiIso ((homotopyPullbackDGMap h₁ (dgPointFunctor_comp H y₀)).map X Y))) ∧
      (∀ (x : D),
        let hId : (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D).comp
            (CochainComplex (ModuleCat.{v} R) ℤ) H =
          H.comp (CochainComplex (ModuleCat.{v} R) ℤ)
            (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) D') :=
          (EnrichedFunctor.id_comp H).trans (EnrichedFunctor.comp_id H).symm
        ((homotopyPullbackDGMap hId hId).obj ((pathDGDiag R D).obj x)).fst =
            ((pathDGDiag R D').obj (H.obj x)).fst ∧
          ((homotopyPullbackDGMap hId hId).obj ((pathDGDiag R D).obj x)).snd =
            ((pathDGDiag R D').obj (H.obj x)).snd) := by
  refine ⟨fun n hn => trivialGrading_subsingleton hn, ?_, ?_⟩
  · intro X Y n
    refine ⟨⟨coconeFiberHomologyLinearEquiv F (dgPointFunctor R D y₀) X Y n⟩, ?_, ?_⟩
    · exact homotopyPullbackDGMap_obj_fst h₁ (dgPointFunctor_comp H y₀) X
    · intro hG hH
      have hId : (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ)
          (DGSingleObj (isDGAlgebra_trivialGrading R))).IsQuasiEquivalence :=
        EnrichedFunctor.isQuasiEquivalence_id
      have hqe := isQuasiEquivalence_homotopyPullbackDGMap h₁ (dgPointFunctor_comp H y₀) hG hId hH
      exact quasiIso_map_of_isQuasiFullyFaithful
        ((EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj _).1 hqe).1
        X Y
  · intro x hId
    refine ⟨?_, ?_⟩
    · rw [homotopyPullbackDGMap_obj_fst, pathDGDiag_obj, pathDGDiag_obj]
    · rw [homotopyPullbackDGMap_obj_snd, pathDGDiag_obj, pathDGDiag_obj]

end PathSpaceAndZeroAugmentation

section DoubleLoopHomologyCoherence

/-- Unified coherence diagram for double-loop homology equivalences across
`TauCeti.doubleLoopSpaceHomologyAddEquiv`, `TauCeti.MooreLoopSpace.doubleHomologyAddEquiv`,
`TauCeti.MooreLoopSpace.doubleCubicalHomologyAddEquiv`, and `CochainComplex` embedding via
`ComplexShape.embeddingDownNat`. -/
theorem doubleLoop_homologyAddEquiv_coherence
    {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup.Pi (k + 2) X x))
    (a : Additive (HomotopyGroup.Pi (n + 4) X x)) :
    let f₂ : C(MooreLoopSpace (MooreLoopSpace X x) 1,
        LoopSpace (LoopSpace X x) (Path.refl x)) :=
      ((TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun.loopMap
          (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
            TauCeti.MooreLoopSpace.toPath_one])).comp
        (TauCeti.MooreLoopSpace.homotopyEquivPath (1 : MooreLoopSpace X x)).toFun
    (singularCubicalHomologyIso ℤ
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) (n + 2)).hom
          (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a) =
        TauCeti.MooreLoopSpace.doubleCubicalHomologyAddEquiv x n hX a ∧
      ContinuousMap.singularHomologyMap ℤ (n + 2) f₂
          (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a) =
        TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a ∧
      (HomologicalComplex.homologyMap
            (HomologicalComplex.extendMap
              ((singularChains ℤ).map (TopCat.ofHom f₂))
              ComplexShape.embeddingDownNat)
            (-((n + 2 : ℕ) : ℤ))).hom
          (((HomologicalComplex.extendHomologyIso
              ((singularChains ℤ).obj (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)))
              ComplexShape.embeddingDownNat
              (j := n + 2) (j' := -((n + 2 : ℕ) : ℤ)) rfl).inv).hom
            (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a)) =
        ((HomologicalComplex.extendHomologyIso
            ((singularChains ℤ).obj (TopCat.of (LoopSpace (LoopSpace X x) (Path.refl x))))
            ComplexShape.embeddingDownNat
            (j := n + 2) (j' := -((n + 2 : ℕ) : ℤ)) rfl).inv).hom
          (TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a) := by
  intro f₂
  have hcomp_moore :
      ContinuousMap.singularHomologyMap ℤ (n + 2) f₂
          (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a) =
        TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a := by
    rw [TauCeti.MooreLoopSpace.doubleHomologyAddEquiv_apply,
      TauCeti.MooreLoopSpace.homologyAddEquiv_apply,
      TauCeti.doubleLoopSpaceHomologyAddEquiv_apply,
      TauCeti.pathLoopSpaceHomologyAddEquiv_apply]
    let f₁ : C(MooreLoopSpace X x, LoopSpace X x) :=
      (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
    have hf₁ : f₁ (1 : MooreLoopSpace X x) = Path.refl x := by
      simp [f₁, TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
        TauCeti.MooreLoopSpace.toPath_one]
    have hf₂ : f₂ (1 : MooreLoopSpace (MooreLoopSpace X x) 1) = Path.refl (Path.refl x) := by
      simp [f₂, TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
        TauCeti.MooreLoopSpace.toPath_one, ContinuousMap.loopMap_refl]
    have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality
      (fun k hk =>
        (TauCeti.MooreLoopSpace.subsingleton_homotopyGroup_iff (1 : MooreLoopSpace X x) k).2
          ((TauCeti.MooreLoopSpace.subsingleton_homotopyGroup_iff x (k + 1)).2 (hX k hk)))
      (fun k hk =>
        (TauCeti.subsingleton_homotopyGroup_loopSpace_iff (Path.refl x) k).2
          ((TauCeti.subsingleton_homotopyGroup_loopSpace_iff x (k + 1)).2 (hX k hk)))
      f₂ hf₂
      (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
          (n + 1)).symm
        ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm (Additive.toMul a))))
    change ContinuousMap.singularHomologyMap ℤ (n + 2) f₂
        (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv _
          (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
              (n + 1)).symm
            ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm
              (Additive.toMul a))))) =
      HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv _
        (Additive.ofMul (HomotopyGroup.map f₂ hf₂
          ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x) (n + 1)).symm
            ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm
              (Additive.toMul a))))) at hnat
    change ContinuousMap.singularHomologyMap ℤ (n + 2) f₂
        (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv _
          (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
              (n + 1)).symm
            ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm
              (Additive.toMul a))))) =
      HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv _
        (Additive.ofMul ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm
          ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 2)).symm (Additive.toMul a))))
    rw [hnat]
    congr 2
    have hf1_hom : HomotopyGroup.map f₁ hf₁
        ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm (Additive.toMul a)) =
        (HomotopyGroup.pathLoopSpaceMulEquiv (n + 2)).symm (Additive.toMul a) := by
      have hdef := TauCeti.MooreLoopSpace.homotopyGroupMulEquiv_apply x (n + 2)
        ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm (Additive.toMul a))
      rw [MulEquiv.apply_symm_apply] at hdef
      exact (MulEquiv.eq_symm_apply (HomotopyGroup.pathLoopSpaceMulEquiv (n + 2))).2 hdef.symm
    let u := (TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 2)).symm (Additive.toMul a)
    have hcomp : HomotopyGroup.map f₂ hf₂
        ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
          (n + 1)).symm u) =
        HomotopyGroup.map (f₁.loopMap hf₁) (f₁.loopMap_refl hf₁)
          (HomotopyGroup.map
            (TauCeti.MooreLoopSpace.homotopyEquivPath (1 : MooreLoopSpace X x)).toFun
            (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
              TauCeti.MooreLoopSpace.toPath_one])
            ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
              (n + 1)).symm u)) :=
      (HomotopyGroup.map_comp_apply _ _ _ _ _).symm
    have hinner :
        HomotopyGroup.map
            (TauCeti.MooreLoopSpace.homotopyEquivPath (1 : MooreLoopSpace X x)).toFun
            (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
              TauCeti.MooreLoopSpace.toPath_one])
            ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
              (n + 1)).symm u) =
          (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm u := by
      have hdef := TauCeti.MooreLoopSpace.homotopyGroupMulEquiv_apply (1 : MooreLoopSpace X x)
        (n + 1) ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv (1 : MooreLoopSpace X x)
          (n + 1)).symm u)
      rw [MulEquiv.apply_symm_apply] at hdef
      exact (MulEquiv.eq_symm_apply (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1))).2 hdef.symm
    have houter :
        HomotopyGroup.map (f₁.loopMap hf₁) (f₁.loopMap_refl hf₁)
            ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm u) =
          (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm (HomotopyGroup.map f₁ hf₁ u) := by
      have hmap := ContinuousMap.pathLoopSpaceMulEquiv_map f₁ hf₁ (f₁.loopMap hf₁)
        (fun γ t => ContinuousMap.loopMap_apply f₁ hf₁ γ t) (n + 1)
        ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm u)
      rw [MulEquiv.apply_symm_apply] at hmap
      exact (MulEquiv.eq_symm_apply (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1))).2 hmap
    rw [hcomp, hinner, houter, hf1_hom]
  refine ⟨?_, hcomp_moore, ?_⟩
  · rw [TauCeti.MooreLoopSpace.doubleCubicalHomologyAddEquiv_apply,
      singularCubicalHomologyIso_hom]
  · set K := (singularChains ℤ).obj (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))
    set L := (singularChains ℤ).obj (TopCat.of (LoopSpace (LoopSpace X x) (Path.refl x)))
    set φ : K ⟶ L := (singularChains ℤ).map (TopCat.ofHom f₂)
    set eK := HomologicalComplex.extendHomologyIso K ComplexShape.embeddingDownNat
      (j := n + 2) (j' := -((n + 2 : ℕ) : ℤ)) rfl
    set eL := HomologicalComplex.extendHomologyIso L ComplexShape.embeddingDownNat
      (j := n + 2) (j' := -((n + 2 : ℕ) : ℤ)) rfl
    have hnat := HomologicalComplex.extendHomologyIso_hom_naturality φ
      ComplexShape.embeddingDownNat (j := n + 2) (j' := -((n + 2 : ℕ) : ℤ)) rfl
    have hinj : Function.Injective eL.hom.hom := by
      intro u v huv
      have := congrArg eL.inv.hom huv
      change (eL.hom ≫ eL.inv).hom u = (eL.hom ≫ eL.inv).hom v at this
      simpa [eL.hom_inv_id] using this
    apply hinj
    have hLHS :
        eL.hom.hom ((HomologicalComplex.homologyMap
            (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)
            (-((n + 2 : ℕ) : ℤ))).hom
          (eK.inv.hom (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a))) =
          (HomologicalComplex.homologyMap φ (n + 2)).hom
            (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a) := by
      change (eK.inv ≫ HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat) (-((n + 2 : ℕ) : ℤ)) ≫
          eL.hom).hom (TauCeti.MooreLoopSpace.doubleHomologyAddEquiv x n hX a) = _
      rw [hnat, ← Category.assoc, eK.inv_hom_id, Category.id_comp]
    have hRHS :
        eL.hom.hom (eL.inv.hom (TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a)) =
          TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a := by
      change (eL.inv ≫ eL.hom).hom (TauCeti.doubleLoopSpaceHomologyAddEquiv x n hX a) = _
      rw [eL.inv_hom_id]
      rfl
    rw [hLHS, hRHS]
    exact hcomp_moore

/-- Degree-`1` singular/cubical homology coherence for double Moore loop spaces
(`doubleFirstHomologyAddEquiv` vs. `doubleFirstCubicalHomologyAddEquiv`). -/
theorem doubleFirstLoop_homologyAddEquiv_coherence
    {X : Type} [TopologicalSpace X] (x : X) [Subsingleton (HomotopyGroup.Pi 2 X x)]
    (a : Additive (HomotopyGroup.Pi 3 X x)) :
    (singularCubicalHomologyIso ℤ
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) 1).hom
          (TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x a) =
        TauCeti.MooreLoopSpace.doubleFirstCubicalHomologyAddEquiv x a := by
  rw [TauCeti.MooreLoopSpace.doubleFirstCubicalHomologyAddEquiv_apply,
    singularCubicalHomologyIso_hom]

end DoubleLoopHomologyCoherence

section Witnesses

/-- Non-degenerate witness: the trivial-grading single-object DG category over `ℤ` has nontrivial
degree-`0` endomorphisms (`dgId ≠ 0`), vanishing nonzero-degree homs, and a canonical
shift-degree cohomology identification on its `pathDGDiag` cocone fiber. -/
theorem witness_dgPoint_coconeFiber_nontrivial :
    let h := isDGAlgebra_trivialGrading ℤ
    let s := DGSingleObj.star h
    let idF := EnrichedFunctor.id (CochainComplex (ModuleCat.{0} ℤ) ℤ) (DGSingleObj h)
    let x := (pathDGDiag ℤ (DGSingleObj h)).obj s
    Nontrivial (DGHom ℤ 0 s s) ∧
      Subsingleton (DGHom ℤ 1 s s) ∧
      Nonempty ((homotopyPullbackCoconeFiber idF idF x x).homology 1 ≃ₗ[ℤ]
        DGCohomology ℤ 0 s s) := by
  intro h s idF x
  have hnt0 : Nontrivial (DGHom ℤ 0 s s) := by
    refine ⟨⟨dgId ℤ s, 0, fun h0 => ?_⟩⟩
    have h1 := congrArg (fun u => (DGSingleObj.dgHomEquiv (h := h) s s 0 u : ℤ)) h0
    rw [DGSingleObj.dgHomEquiv_dgId, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨hnt0, trivialGrading_subsingleton (by decide), ?_⟩
  exact ⟨coconeFiberHomologyLinearEquiv idF idF x x 1⟩

end Witnesses

end

end AlgebraicTopology.MooreLoopSuspensionInterop
