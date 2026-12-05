/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSuspHomotopy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.Extension.Sphere

/-!
# Suspension Homology Isomorphisms, Cube Permutations, and Moore Smash Comultiplications

Following Neisendorfer (*Algebraic Methods in Unstable Homotopy Theory*, Ch. 1–2), Browder (LNM
**657**, 1978), and Hatcher (*Algebraic Topology*, §§2.2, 3.B), this module proves under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems, `0` `import all`):
1. `isIso_singularHomology_reducedSuspension_map` and `cubePermHomeo` with universal unit sign
   `cubePermSign e ∈ {1, -1}` (`cubePermHomeo_sphereFundClassGenCoeff`).
2. Suspension-level odd-prime Moore smash comultiplications `comulSuspRight`, `comulSuspIter`,
   and `comulSusp22`, with pointed-homotopy pinch laws and exact cross-product formulas
   (`comulSuspIter_fundClass`, `comulSusp22_fundClass`).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory Function Metric Set
  TauCeti Topology Topology.Homotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower
open SphereDegreeMap MooreSpace MooreModHomotopy MooreExponent MooreConeSmash ConeCofibration
  SphereSmashCross MooreSuspHomotopy
open scoped TensorProduct Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComul

private abbrev singH (M : ModuleCat.{0} ℤ) (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

/-- Left composition preserves pointed relative homotopy (`\label{lem:sct-msm-susp-iso}`). -/
theorem homotopicRel_comp_left {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a₀ : A} {f g : C(A, B)} (h : f.HomotopicRel g {a₀}) (l : C(B, C)) :
    (l.comp f).HomotopicRel (l.comp g) {a₀} := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := l.comp H.toContinuousMap
           map_zero_left _ := by simp
           map_one_left _ := by simp
           prop' t a ha := congrArg l (H.eq_fst t ha) }⟩

/-- Right composition with a basepoint-preserving map preserves pointed relative homotopy
(`\label{lem:sct-msm-susp-iso}`). -/
theorem homotopicRel_comp_right {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a₀ : A} {b₀ : B} {f g : C(B, C)} (h : f.HomotopicRel g {b₀})
    (r : C(A, B)) (hr : r a₀ = b₀) :
    (f.comp r).HomotopicRel (g.comp r) {a₀} := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := H.toContinuousMap.comp (ContinuousMap.prodMap (.id I) r)
           map_zero_left _ := by simp
           map_one_left _ := by simp
           prop' t a ha := by
             rw [mem_singleton_iff.1 ha]
             exact (congrArg (fun y ↦ H (t, y)) hr).trans
               ((H.eq_fst t (mem_singleton b₀)).trans (congrArg f hr.symm)) }⟩

/-- `ReducedSuspension.map` preserves pointed relative homotopy (`\label{lem:sct-msm-susp-iso}`). -/
theorem homotopicRel_reducedSuspension_map {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} {f g : C(A, B)} (hf : f a₀ = b₀) (hg : g a₀ = b₀)
    (h : f.HomotopicRel g {a₀}) :
    (ReducedSuspension.map f hf).HomotopicRel (ReducedSuspension.map g hg)
      {ReducedSuspension.basepoint a₀} := by
  obtain ⟨H⟩ := h
  let raw : C(I × (I × A), ReducedSuspension B b₀) :=
    ⟨fun p ↦ ReducedSuspension.mk b₀ (p.2.1, H (p.1, p.2.2)),
      (ReducedSuspension.mk b₀).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  let hMap : C(I × ReducedSuspension A a₀, ReducedSuspension B b₀) :=
    ReducedSuspension.liftProd (x₀ := a₀) raw
      (ContinuousMap.const I (ReducedSuspension.basepoint b₀))
      (fun s a ↦ ReducedSuspension.mk_zero b₀ (H (s, a)))
      (fun s a ↦ ReducedSuspension.mk_one b₀ (H (s, a)))
      (fun s t ↦ by
        change ReducedSuspension.mk b₀ (t, H (s, a₀)) = ReducedSuspension.basepoint b₀
        rw [H.eq_fst s (mem_singleton a₀), hf, ReducedSuspension.mk_basepoint])
  refine ⟨{ toContinuousMap := hMap
            map_zero_left u := by
              induction u with | hmk p =>
              change hMap (0, ReducedSuspension.mk a₀ p) = _
              rw [show hMap (0, ReducedSuspension.mk a₀ p) = raw (0, p) from
                ReducedSuspension.liftProd_mk _ _ _ _ _ 0 p,
                show raw (0, p) = ReducedSuspension.mk b₀ (p.1, H (0, p.2)) from rfl,
                H.apply_zero, ReducedSuspension.map_mk]
            map_one_left u := by
              induction u with | hmk p =>
              change hMap (1, ReducedSuspension.mk a₀ p) = _
              rw [show hMap (1, ReducedSuspension.mk a₀ p) = raw (1, p) from
                ReducedSuspension.liftProd_mk _ _ _ _ _ 1 p,
                show raw (1, p) = ReducedSuspension.mk b₀ (p.1, H (1, p.2)) from rfl,
                H.apply_one, ReducedSuspension.map_mk]
            prop' s u hu := by
              rw [mem_singleton_iff.1 hu]
              exact (ReducedSuspension.liftProd_basepoint _ _ _ _ _ s).trans
                (ReducedSuspension.map_basepoint f hf).symm }⟩

/-- Injectivity on homology induced by a homology isomorphism (`\label{lem:sct-msm-susp-iso}`). -/
theorem eq_of_isIso_homologyMap {M : ModuleCat.{0} ℤ} {X Y : TopCat.{0}} {n : ℕ}
    (f : X ⟶ Y) [IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map f)]
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).obj X}
    (h : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map f).hom x =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map f).hom y) : x = y :=
  (ModuleCat.mono_iff_injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map f)).1
    inferInstance h

private lemma homology_eq_of_homotopicRel {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {f g : C(A, B)} (h : f.HomotopicRel g S) (M : ModuleCat.{0} ℤ) (n : ℕ) :
    (singH M n).map (TopCat.ofHom f) = (singH M n).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g)
    { toFun := H, continuous_toFun := H.continuous,
      map_zero_left := H.apply_zero, map_one_left := H.apply_one } M n

/-- Naturality of the paired singular homology cross product on `f.prodMap g`
(`\label{lem:sct-msm-susp-iso}`). -/
theorem cross_mu_naturality_apply {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (f : C(A, C)) (g : C(B, D))
    (M : ModuleCat.{0} ℤ) (μ : M ⊗ M ⟶ M) (p q n : ℕ) (h : p + q = n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj M).obj (TopCat.of A))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj M).obj (TopCat.of B)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map
        (TopCat.ofHom (f.prodMap g))).hom
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of A) (TopCat.of B)
            M M p q n h ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map μ).app
            (TopCat.of A ⊗ TopCat.of B)).hom (x ⊗ₜ[ℤ] y)) =
      (TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of C) (TopCat.of D)
          M M p q n h ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map μ).app
          (TopCat.of C ⊗ TopCat.of D)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj M).map (TopCat.ofHom f)).hom x ⊗ₜ[ℤ]
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj M).map (TopCat.ofHom g)).hom y) := by
  have hnat : TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of A) (TopCat.of B)
        M M p q n h ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map μ).app (TopCat.of A ⊗ TopCat.of B) ≫
      (singH M n).map (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) =
    (((singH M p).map (TopCat.ofHom f)) ⊗ₘ ((singH M q).map (TopCat.ofHom g))) ≫
      TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of C) (TopCat.of D)
        M M p q n h ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map μ).app (TopCat.of C ⊗ TopCat.of D) := by
    rw [← ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map μ).naturality, ← Category.assoc,
      ← TopCat.singularHomologyCross_naturality, Category.assoc]
  have heq : (TopCat.ofHom (f.prodMap g) : TopCat.of (A × B) ⟶ TopCat.of (C × D)) =
      TopCat.ofHom f ⊗ₘ TopCat.ofHom g :=
    TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl
  have h1 := congrArg (fun ψ ↦ ψ.hom (x ⊗ₜ[ℤ] y)) hnat
  simp only [← heq, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h1
  exact h1

/-! ### 1. Reduced-Suspension Homology Isomorphism & Cube Coordinate Permutations -/

section SuspensionAndCubePermutations

/-- **Reduced-Suspension Homology Isomorphism Preservation** (`\label{lem:sct-msm-susp-iso}`):
if `f : (A, a₀) → (B, b₀)` between Hausdorff spaces with basepoint HEP induces an isomorphism on
`H_{n+1}(·; M)`, then `ReducedSuspension.map f hf` induces an isomorphism on `H_{n+2}(·; M)`. -/
theorem isIso_singularHomology_reducedSuspension_map (M : ModuleCat.{0} ℤ)
    {A B : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
    {a₀ : A} {b₀ : B}
    (hA : HasHomotopyExtensionProperty ({a₀} : Set A))
    (hB : HasHomotopyExtensionProperty ({b₀} : Set B))
    (f : C(A, B)) (hf : f a₀ = b₀) (n : ℕ)
    (hiso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj M).map
      (TopCat.ofHom f))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj M).map
      (TopCat.ofHom (ReducedSuspension.map f hf))) := by
  let e1 := reducedSingularHomologySuccIso M n
  let e2 := reducedSingularHomologySuccIso M (n + 1)
  have hred_f : IsIso ((reducedSingularHomologyFunctor M (n + 1)).map (TopCat.ofHom f)) := by
    have hnat := e1.hom.naturality (TopCat.ofHom f)
    have hcomp : IsIso ((reducedSingularHomologyFunctor M (n + 1)).map (TopCat.ofHom f) ≫
        e1.hom.app (TopCat.of B)) := by
      rw [hnat]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (e1.hom.app (TopCat.of B))
  have htop_f : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
      (TopCat.ofHom (TopologicalSuspension.map f))) := by
    have hnat := topologicalSuspensionReducedHomologyIso_hom_naturality M f (n + 1)
    have hcomp : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
        (TopCat.ofHom (TopologicalSuspension.map f)) ≫
        (topologicalSuspensionReducedHomologyIso M B (n + 1)).hom) := by
      rw [hnat]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (topologicalSuspensionReducedHomologyIso M B (n + 1)).hom
  have hqA : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
      (TopCat.ofHom (topSuspToRedSusp a₀))) := by
    let e := topSuspToRedSuspHomotopyEquiv a₀ hA
    rw [← topSuspToRedSuspHomotopyEquiv_toFun a₀ hA]
    simpa only [ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom] using
      (e.reducedSingularHomologyIso M (n + 2)).isIso_hom
  have hqB : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
      (TopCat.ofHom (topSuspToRedSusp b₀))) := by
    let e := topSuspToRedSuspHomotopyEquiv b₀ hB
    rw [← topSuspToRedSuspHomotopyEquiv_toFun b₀ hB]
    simpa only [ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom] using
      (e.reducedSingularHomologyIso M (n + 2)).isIso_hom
  have hsq : (topSuspToRedSusp b₀).comp (TopologicalSuspension.map f) =
      (ReducedSuspension.map f hf).comp (topSuspToRedSusp a₀) := by
    refine ContinuousMap.ext fun z ↦ ?_
    induction z using TopologicalSuspension.ind with
    | hnorth =>
      simp only [ContinuousMap.comp_apply, TopologicalSuspension.map_north, topSuspToRedSusp_north,
        ReducedSuspension.map_basepoint]
    | hsouth =>
      simp only [ContinuousMap.comp_apply, TopologicalSuspension.map_south, topSuspToRedSusp_south,
        ReducedSuspension.map_basepoint]
    | hmerid p =>
      rcases p with ⟨t, a⟩
      simp only [ContinuousMap.comp_apply, TopologicalSuspension.map_mkSusp,
        topSuspToRedSusp_mkSusp, ReducedSuspension.map_mk]
  have hred_susp : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
      (TopCat.ofHom (ReducedSuspension.map f hf))) := by
    have hcomp : IsIso ((reducedSingularHomologyFunctor M (n + 2)).map
          (TopCat.ofHom (topSuspToRedSusp a₀)) ≫
        (reducedSingularHomologyFunctor M (n + 2)).map
          (TopCat.ofHom (ReducedSuspension.map f hf))) := by
      rw [← Functor.map_comp, ← TopCat.ofHom_comp, ← hsq, TopCat.ofHom_comp, Functor.map_comp]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left
      ((reducedSingularHomologyFunctor M (n + 2)).map (TopCat.ofHom (topSuspToRedSusp a₀))) _
  have hnat2 := e2.hom.naturality (TopCat.ofHom (ReducedSuspension.map f hf))
  have hcomp2 : IsIso (e2.hom.app (TopCat.of (ReducedSuspension A a₀)) ≫
      (singH M (n + 2)).map (TopCat.ofHom (ReducedSuspension.map f hf))) := by
    rw [← hnat2]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (e2.hom.app (TopCat.of (ReducedSuspension A a₀))) _

private lemma isQuotientMap_cubeToSphere (n : ℕ) : IsQuotientMap (cubeToSphere (n + 1)) :=
  (cubeToSphere (n + 1)).continuous.isClosedMap.isQuotientMap (cubeToSphere (n + 1)).continuous
    (cubeToSphere_surjective (n + 1))

private def cubePermCube {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    C(I^(Fin (n + 1)), I^(Fin (n' + 1))) :=
  ⟨fun z i ↦ z (perm i), continuous_pi fun i ↦ continuous_apply (perm i)⟩

private lemma cubePermCube_mem_boundary_iff {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1))
    (z : I^(Fin (n + 1))) :
    cubePermCube perm z ∈ Cube.boundary (Fin (n' + 1)) ↔ z ∈ Cube.boundary (Fin (n + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨perm i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨perm.symm j, by simpa [cubePermCube] using hj⟩

private lemma factorsThrough_cubePerm {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    FactorsThrough ((cubeToSphere (n' + 1)).comp (cubePermCube perm)) (cubeToSphere (n + 1)) := by
  intro z₁ z₂ h
  rcases cubeToSphere_eq_cubeToSphere_iff.1 h with rfl | ⟨hb₁, hb₂⟩
  · rfl
  · exact cubeToSphere_eq_cubeToSphere_iff.2 (Or.inr
      ⟨(cubePermCube_mem_boundary_iff perm z₁).2 hb₁,
       (cubePermCube_mem_boundary_iff perm z₂).2 hb₂⟩)

private def cubePermMap {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    C(MooreSphere (n + 1), MooreSphere (n' + 1)) :=
  (isQuotientMap_cubeToSphere n).lift ((cubeToSphere (n' + 1)).comp (cubePermCube perm))
    (factorsThrough_cubePerm perm)

private lemma cubePermMap_cubeToSphere {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1))
    (z : I^(Fin (n + 1))) :
    cubePermMap perm (cubeToSphere (n + 1) z) = cubeToSphere (n' + 1) (fun i ↦ z (perm i)) :=
  DFunLike.congr_fun ((isQuotientMap_cubeToSphere n).lift_comp
    ((cubeToSphere (n' + 1)).comp (cubePermCube perm)) (factorsThrough_cubePerm perm)) z

/-- Pointed sphere homeomorphism induced by a cube coordinate equivalence
`perm : Fin (n' + 1) ≃ Fin (n + 1)` (`\label{def:sct-msm-cube-perm}`). -/
def cubePermHomeo {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    MooreSphere (n + 1) ≃ₜ MooreSphere (n' + 1) where
  toFun := cubePermMap perm
  invFun := cubePermMap perm.symm
  left_inv s := by
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 1) s
    rw [cubePermMap_cubeToSphere, cubePermMap_cubeToSphere]
    exact congrArg (cubeToSphere (n + 1)) (funext fun i ↦ by simp)
  right_inv s := by
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n' + 1) s
    rw [cubePermMap_cubeToSphere, cubePermMap_cubeToSphere]
    exact congrArg (cubeToSphere (n' + 1)) (funext fun i ↦ by simp)
  continuous_toFun := (cubePermMap perm).continuous
  continuous_invFun := (cubePermMap perm.symm).continuous

@[simp]
theorem cubePermHomeo_cubeToSphere {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1))
    (z : I^(Fin (n + 1))) :
    cubePermHomeo perm (cubeToSphere (n + 1) z) = cubeToSphere (n' + 1) (fun i ↦ z (perm i)) :=
  cubePermMap_cubeToSphere perm z

@[simp]
theorem cubePermHomeo_northPole {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    cubePermHomeo perm (sphereNorthPole (n + 1)) = sphereNorthPole (n' + 1) := by
  have hz1 : cubeToSphere (n + 1) (fun _ ↦ (0 : I)) = sphereNorthPole (n + 1) :=
    cubeToSphere_eq_sphereNorthPole_iff.2 ⟨0, Or.inl rfl⟩
  have hz2 : cubeToSphere (n' + 1) (fun _ ↦ (0 : I)) = sphereNorthPole (n' + 1) :=
    cubeToSphere_eq_sphereNorthPole_iff.2 ⟨0, Or.inl rfl⟩
  rw [← hz1, cubePermHomeo_cubeToSphere, hz2]

theorem cubePermHomeo_comp {n₀ n₁ n₂ : ℕ} (p₁ : Fin (n₂ + 1) ≃ Fin (n₁ + 1))
    (p₂ : Fin (n₁ + 1) ≃ Fin (n₀ + 1)) (s : MooreSphere (n₀ + 1)) :
    cubePermHomeo p₁ (cubePermHomeo p₂ s) = cubePermHomeo (p₁.trans p₂) s := by
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n₀ + 1) s
  rw [cubePermHomeo_cubeToSphere, cubePermHomeo_cubeToSphere, cubePermHomeo_cubeToSphere]
  rfl

private theorem cubePermHomeo_int_eq_sign_smul {n : ℕ} (perm : Fin (n + 1) ≃ Fin (n + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((singH (ModuleCat.of ℤ ℤ) (n + 1)).map (TopCat.ofHom (toCMap (cubePermHomeo perm)))).hom
          ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))).hom 1) =
        ε • ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))).hom 1) := by
  let M_Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let hN := GenLoop.hurewicz M_Z (sphereGenLoop (n + 1))
  have _ : IsIso hN := isIso_hurewicz_sphereGenLoop n M_Z
  let fP := (singH M_Z (n + 1)).map (TopCat.ofHom (toCMap (cubePermHomeo perm)))
  have _ : IsIso fP := (singH M_Z (n + 1)).map_isIso
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) (cubePermHomeo perm)).hom
  let Φ : M_Z ⟶ M_Z := hN ≫ fP ≫ inv hN
  have _ : IsIso (fP ≫ inv hN) := IsIso.comp_isIso
  have _ : IsIso Φ := IsIso.comp_isIso
  let ε : ℤ := Φ.hom 1
  have hεδ : ε * (inv Φ).hom 1 = 1 := by
    have h1 : (Φ ≫ inv Φ).hom 1 = 1 := by
      rw [IsIso.hom_inv_id]
      rfl
    have h2 : (inv Φ).hom ε = ε * (inv Φ).hom 1 := by
      simpa [zsmul_eq_mul, mul_one] using map_zsmul (inv Φ).hom ε (1 : ℤ)
    exact h2.symm.trans h1
  refine ⟨ε, Int.eq_one_or_neg_one_of_mul_eq_one hεδ, ?_⟩
  have h1 := congrArg (fun ψ ↦ ψ.hom (1 : ℤ)) (show Φ ≫ hN = hN ≫ fP by
    dsimp only [Φ]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have hm := map_zsmul hN.hom ε (1 : ℤ)
  rw [zsmul_eq_mul, mul_one] at hm
  exact h1.symm.trans hm

/-- Universal sign `cubePermSign perm ∈ {1, -1}` of `cubePermHomeo perm` on top integral sphere
homology (`\label{def:sct-msm-cube-perm}`). -/
def cubePermSign {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) : ℤ :=
  have hn : n' = n := Nat.succ_injective (by simpa using Fintype.card_congr perm)
  (cubePermHomeo_int_eq_sign_smul (hn ▸ perm)).choose

theorem cubePermSign_eq_one_or_neg_one {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    cubePermSign perm = 1 ∨ cubePermSign perm = -1 := by
  have hn : n' = n := Nat.succ_injective (by simpa using Fintype.card_congr perm)
  subst hn
  exact (cubePermHomeo_int_eq_sign_smul perm).choose_spec.1

theorem cubePermHomeo_sphereFundClassGenCoeff (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) (hn : n' = n) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj M).map
        (TopCat.ofHom ⟨cubePermHomeo perm, (cubePermHomeo perm).continuous⟩)).hom
      (sphereFundClassGenCoeff M q n) =
      hn ▸ (cubePermSign perm • sphereFundClassGenCoeff M q n') := by
  subst hn
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) (n' + 1)
  have hnat := (F.map q).naturality (TopCat.ofHom (toCMap (cubePermHomeo perm)))
  have h1 := congrArg
    (fun ψ ↦ ψ.hom ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n' + 1))).hom 1)) hnat.symm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  refine h1.trans ?_
  change ((F.map q).app (TopCat.of (MooreSphere (n' + 1)))).hom
    (((singH (ModuleCat.of ℤ ℤ) (n' + 1)).map (TopCat.ofHom (toCMap (cubePermHomeo perm)))).hom _) =
    _
  rw [(cubePermHomeo_int_eq_sign_smul perm).choose_spec.2, map_zsmul]
  rfl

private def finSnocEquiv {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    Fin (n' + 2) ≃ Fin (n + 2) :=
  (finSuccEquivLast (n := n' + 1)).trans ((Equiv.optionCongr perm).trans finSuccEquivLast.symm)

private lemma finSnocEquiv_castSucc {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1))
    (i : Fin (n' + 1)) :
    finSnocEquiv perm i.castSucc = (perm i).castSucc := by
  simp [finSnocEquiv]

private lemma finSnocEquiv_last {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    finSnocEquiv perm (Fin.last (n' + 1)) = Fin.last (n + 1) := by
  simp [finSnocEquiv]

private lemma sphereSuspHomeo_comp_cubePermHomeo {n n' : ℕ} (perm : Fin (n' + 1) ≃ Fin (n + 1)) :
    (toCMap (sphereSuspHomeo n')).comp
        (ReducedSuspension.map (toCMap (cubePermHomeo perm)) (cubePermHomeo_northPole perm)) =
      (toCMap (cubePermHomeo (finSnocEquiv perm))).comp (toCMap (sphereSuspHomeo n)) := by
  refine ReducedSuspension.hom_ext fun ⟨t, s⟩ ↦ ?_
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 1) s
  change sphereSuspHomeo n' (ReducedSuspension.map (toCMap (cubePermHomeo perm)) _ _) =
    cubePermHomeo (finSnocEquiv perm) (sphereSuspHomeo n _)
  rw [ReducedSuspension.map_mk]
  change sphereSuspHomeo n' (ReducedSuspension.mk _
    (t, cubePermHomeo perm (cubeToSphere (n + 1) z))) = _
  rw [cubePermHomeo_cubeToSphere, sphereSuspHomeo_mk_cubeToSphere, sphereSuspHomeo_mk_cubeToSphere,
    cubePermHomeo_cubeToSphere]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finSnocEquiv_last, Fin.snoc_last, Fin.snoc_last]
  · rw [finSnocEquiv_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private def swapLastTwoPerm (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private def swapLast2BlocksPerm (a : ℕ) : Equiv.Perm (Fin (a + 5)) :=
  Equiv.swap ⟨a + 1, by omega⟩ ⟨a + 3, by omega⟩ *
    Equiv.swap ⟨a + 2, by omega⟩ ⟨a + 4, by omega⟩

private def cycle22Perm : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (3 : Fin 4) * Equiv.swap (2 : Fin 4) (3 : Fin 4)

end SuspensionAndCubePermutations

/-! ### 2. Suspension-Level Comultiplications & Exact Cross-Product Sign Laws -/

section ComultiplicationsAndCrossSign

private abbrev MS (k d : ℕ) : Type := MooreSusp k d

private abbrev msBase (k d : ℕ) : MS k d := mooreSuspBase k d

private abbrev MC (k d : ℕ) : Type := MooreCone k d

private abbrev mcBase (k d : ℕ) : MC k d := mooreConeBase k d

/-- Pinch-smash comparison map `MooreSusp a d ∧ MooreCone m d → MooreSphere (a + 3 + (m + 2))`
(`\label{def:sct-msm-comul}`). -/
@[expose] def smashPinchMap (a m d : ℕ) :
    C(SmashProduct (MooreSusp a d) (mooreSuspBase a d) (MooreCone m d) (mooreConeBase m d),
      MooreSphere (a + 3 + (m + 2))) :=
  (⟨sphereSmashHomeo (a + 2) (m + 1), (sphereSmashHomeo (a + 2) (m + 1)).continuous⟩ : C(_, _)).comp
    (SmashProduct.map (mooreSuspPinchSphere a d) (mooreSuspPinchSphere_basepoint a d)
      (moorePinchSphereMapGen m d) (moorePinchSphereMapGen_basepoint m d))

@[simp]
theorem smashPinchMap_basepoint (a m d : ℕ) :
    smashPinchMap a m d (SmashProduct.basepoint (mooreSuspBase a d) (mooreConeBase m d)) =
      sphereNorthPole (a + 3 + (m + 2)) := by
  change sphereSmashHomeo (a + 2) (m + 1) (SmashProduct.map _ _ _ _ _) = _
  rw [SmashProduct.map_basepoint, sphereSmashHomeo_basepoint]

private lemma mooreConeSmashSuspS1Homeo_mk_mkBase (a d : ℕ) (y : MooreSphere (a + 1))
    (u' : I) (s : MooreSphere 1) :
    mooreConeSmashSuspS1Homeo a d
        (SmashProduct.mk (mcBase a d) (ReducedSuspension.basepoint (sphereNorthPole 1))
          (ReducedMappingCone.mkBase (sphereDegreeMap a d) (sphereDegreeMap_northPole a d) y,
            ReducedSuspension.mk (sphereNorthPole 1) (u', s))) =
      ReducedMappingCone.mkBase (sphereDegreeMap (a + 2) d) (sphereDegreeMap_northPole (a + 2) d)
        (sphereSuspHomeo (a + 1) (ReducedSuspension.mk (sphereNorthPole (a + 2))
          (u', sphereSuspHomeo a (ReducedSuspension.mk (sphereNorthPole (a + 1))
            ((cubeToSphere_surjective 1 s).choose 0, y))))) := by
  have hs : s = cubeToSphere 1 (fun _ ↦ (cubeToSphere_surjective 1 s).choose 0) := by
    have hspec := (cubeToSphere_surjective 1 s).choose_spec
    have hfun : (cubeToSphere_surjective 1 s).choose =
        fun _ ↦ (cubeToSphere_surjective 1 s).choose 0 :=
      funext fun i ↦ congrArg (cubeToSphere_surjective 1 s).choose (Subsingleton.elim i 0)
    rw [← hfun]
    exact hspec.symm
  conv_lhs => rw [hs]
  rw [mooreConeSmashSuspS1Homeo_apply, SmashProduct.reducedSuspensionRightHomeomorph_mk,
    ReducedSuspension.congrHomeomorph_mk, mooreConeSmashSphereOneHomeo_mk_cubeToSphere,
    reducedSuspensionMooreConeHomeo_mk_mkBase, reducedSuspensionMooreConeHomeo_mk_mkBase]

private lemma mooreConeSmashSuspS1Homeo_mk_mkCyl (a d : ℕ) (t : I) (z : I^(Fin (a + 1)))
    (u' s : I) :
    mooreConeSmashSuspS1Homeo a d
        (SmashProduct.mk (mcBase a d) (ReducedSuspension.basepoint (sphereNorthPole 1))
          (ReducedMappingCone.mkCyl (sphereDegreeMap a d) (sphereDegreeMap_northPole a d)
            (t, cubeToSphere (a + 1) z),
           ReducedSuspension.mk (sphereNorthPole 1) (u', cubeToSphere 1 (fun _ ↦ s)))) =
      ReducedMappingCone.mkCyl (sphereDegreeMap (a + 2) d) (sphereDegreeMap_northPole (a + 2) d)
        (t, cubeToSphere (a + 3)
          (Fin.snoc (α := fun _ ↦ I) (Fin.snoc (α := fun _ ↦ I) z s) u')) := by
  rw [mooreConeSmashSuspS1Homeo_apply, SmashProduct.reducedSuspensionRightHomeomorph_mk,
    ReducedSuspension.congrHomeomorph_mk, mooreConeSmashSphereOneHomeo_mk_cubeToSphere,
    reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere,
    reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere]

private lemma moorePinchSphereMapGen_mkCyl (k d : ℕ) (t : I) (z : I^(Fin (k + 1))) :
    moorePinchSphereMapGen k d
        (ReducedMappingCone.mkCyl (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)
          (t, cubeToSphere (k + 1) z)) =
      cubeToSphere (k + 2) (Fin.snoc (α := fun _ ↦ I) z t) := by
  change sphereSuspHomeo k (ReducedMappingCone.pinch _ _ _) = _
  rw [ReducedMappingCone.pinch_mkCyl, sphereSuspHomeo_mk_cubeToSphere]

private lemma moorePinchSphereMapGen_mkBase (k d : ℕ) (y : MooreSphere (k + 1)) :
    moorePinchSphereMapGen k d
        (ReducedMappingCone.mkBase (sphereDegreeMap k d) (sphereDegreeMap_northPole k d) y) =
      sphereNorthPole (k + 2) := by
  change sphereSuspHomeo k (ReducedMappingCone.pinch _ _ _) = _
  rw [ReducedMappingCone.pinch_mkBase, sphereSuspHomeo_basepoint]

private lemma smashPinchMap_zero_factor (a d : ℕ) :
    smashPinchMap a 0 d =
      (toCMap (cubePermHomeo (swapLast2BlocksPerm a))).comp
        ((mooreSuspPinchSphere (a + 2) d).comp
          ((ReducedSuspension.map (toCMap (mooreConeSmashSuspS1Homeo a d))
              (mooreConeSmashSuspS1Homeo_basepoint a d)).comp
            ((toCMap (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d)
                (ReducedSuspension.basepoint (sphereNorthPole 1)))).comp
              (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
                (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
                (ReducedMappingCone.pinch_basepoint _ _))))) := by
  refine SmashProduct.hom_ext fun ⟨u, c2⟩ ↦ ?_
  change ReducedSuspension (MC a d) (mcBase a d) at u
  induction u with | hmk p1 =>
  rcases p1 with ⟨τ, c1⟩
  induction c1 using ReducedMappingCone.ind with
  | base y1 =>
    induction c2 using ReducedMappingCone.ind with
    | base y2 =>
      change sphereSmashHomeo (a + 2) 1 (SmashProduct.map _ _ _ _ _) =
        cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
          (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionLeftHomeomorph _ _
            (SmashProduct.map _ _ _ _ _))))
      rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply,
        mooreSuspPinchSphere_mk_mkBase, moorePinchSphereMapGen_mkBase,
        SmashProduct.mk_basepoint_left, sphereSmashHomeo_basepoint,
        ReducedMappingCone.pinch_mkBase, SmashProduct.mk_basepoint_right,
        SmashProduct.reducedSuspensionLeftHomeomorph_basepoint, ReducedSuspension.map_basepoint,
        mooreSuspPinchSphere_basepoint, cubePermHomeo_northPole]
    | cyl q2 =>
      rcases q2 with ⟨u', s2⟩
      change sphereSmashHomeo (a + 2) 1 (SmashProduct.map _ _ _ _ _) =
        cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
          (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionLeftHomeomorph _ _
            (SmashProduct.map _ _ _ _ _))))
      rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply,
        mooreSuspPinchSphere_mk_mkBase, SmashProduct.mk_basepoint_left, sphereSmashHomeo_basepoint,
        ReducedMappingCone.pinch_mkCyl, SmashProduct.reducedSuspensionLeftHomeomorph_mk,
        ReducedSuspension.map_mk]
      change _ = cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
        (ReducedSuspension.mk _ (τ, mooreConeSmashSuspS1Homeo a d _)))
      rw [mooreConeSmashSuspS1Homeo_mk_mkBase, mooreSuspPinchSphere_mk_mkBase,
        cubePermHomeo_northPole]
  | cyl q1 =>
    rcases q1 with ⟨t, x1⟩
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (a + 1) x1
    induction c2 using ReducedMappingCone.ind with
    | base y2 =>
      change sphereSmashHomeo (a + 2) 1 (SmashProduct.map _ _ _ _ _) =
        cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
          (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionLeftHomeomorph _ _
            (SmashProduct.map _ _ _ _ _))))
      rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply,
        moorePinchSphereMapGen_mkBase, SmashProduct.mk_basepoint_right, sphereSmashHomeo_basepoint,
        ReducedMappingCone.pinch_mkBase, SmashProduct.mk_basepoint_right,
        SmashProduct.reducedSuspensionLeftHomeomorph_basepoint, ReducedSuspension.map_basepoint,
        mooreSuspPinchSphere_basepoint, cubePermHomeo_northPole]
    | cyl q2 =>
      rcases q2 with ⟨u', x2⟩
      obtain ⟨w, rfl⟩ := cubeToSphere_surjective 1 x2
      have hw : w = fun _ ↦ w 0 := funext fun i ↦ congrArg w (Subsingleton.elim i 0)
      rw [hw]
      set s : I := w 0
      change sphereSmashHomeo (a + 2) 1 (SmashProduct.map _ _ _ _ _) =
        cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
          (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionLeftHomeomorph _ _
            (SmashProduct.map _ _ _ _ _))))
      rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply,
        mooreSuspPinchSphere_mk_mkCyl, moorePinchSphereMapGen_mkCyl, sphereSmashHomeo_mk,
        sphereSmashMap_cubeToSphere, ReducedMappingCone.pinch_mkCyl,
        SmashProduct.reducedSuspensionLeftHomeomorph_mk, ReducedSuspension.map_mk]
      change _ = cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
        (ReducedSuspension.mk _ (τ, mooreConeSmashSuspS1Homeo a d _)))
      rw [mooreConeSmashSuspS1Homeo_mk_mkCyl, mooreSuspPinchSphere_mk_mkCyl,
        cubePermHomeo_cubeToSphere]
      congr 1
      funext i
      have hi : i.1 < a + 5 := i.2
      by_cases h0 : i.1 < a + 1
      · let j : Fin (a + 1) := ⟨i.1, h0⟩
        have hperm : swapLast2BlocksPerm a i = i := by
          have hne (k : ℕ) (hk : a + k < a + 5) (h1 : 1 ≤ k) : i ≠ ⟨a + k, hk⟩ :=
            Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le h0 (Nat.add_le_add_left h1 a)))
          simp [swapLast2BlocksPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
            hne 1 (by omega) (by omega), hne 2 (by omega) (by omega),
            hne 3 (by omega) (by omega), hne 4 (by omega) (by omega)]
        have hiL : i = Fin.castAdd 2 j.castSucc.castSucc := Fin.ext rfl
        have hiR : i = j.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
        rw [hperm]
        conv_lhs => rw [hiL]
        conv_rhs => rw [hiR]
        simp only [Fin.addCases_left, Fin.snoc_castSucc]
      · have hcases : i = ⟨a + 1, by omega⟩ ∨ i = ⟨a + 2, by omega⟩ ∨
            i = ⟨a + 3, by omega⟩ ∨ i = ⟨a + 4, by omega⟩ := by
          rcases (by omega : i.1 = a + 1 ∨ i.1 = a + 2 ∨ i.1 = a + 3 ∨ i.1 = a + 4) with
            h1 | h2 | h3 | h4
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Or.inl (Fin.ext h2))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h4)))
        rcases hcases with h1 | h2 | h3 | h4
        · rw [h1]
          have hperm : swapLast2BlocksPerm a ⟨a + 1, by omega⟩ = ⟨a + 3, by omega⟩ := by
            simp [swapLast2BlocksPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
              Fin.ext_iff]
          rw [hperm]
          have hL : (⟨a + 1, by omega⟩ : Fin (a + 5)) =
              Fin.castAdd 2 (Fin.last (a + 1)).castSucc := Fin.ext rfl
          have hR : (⟨a + 3, by omega⟩ : Fin (a + 5)) = (Fin.last (a + 3)).castSucc := Fin.ext rfl
          rw [hL, hR, Fin.addCases_left, Fin.snoc_castSucc, Fin.snoc_last,
            Fin.snoc_castSucc, Fin.snoc_last]
        · rw [h2]
          have hperm : swapLast2BlocksPerm a ⟨a + 2, by omega⟩ = ⟨a + 4, by omega⟩ := by
            simp [swapLast2BlocksPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
              Fin.ext_iff]
          rw [hperm]
          have hL : (⟨a + 2, by omega⟩ : Fin (a + 5)) = Fin.castAdd 2 (Fin.last (a + 2)) :=
            Fin.ext rfl
          have hR : (⟨a + 4, by omega⟩ : Fin (a + 5)) = Fin.last (a + 4) := Fin.ext rfl
          rw [hL, hR, Fin.addCases_left, Fin.snoc_last, Fin.snoc_last]
        · rw [h3]
          have hperm : swapLast2BlocksPerm a ⟨a + 3, by omega⟩ = ⟨a + 1, by omega⟩ := by
            simp [swapLast2BlocksPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
              Fin.ext_iff]
          rw [hperm]
          have hL : (⟨a + 3, by omega⟩ : Fin (a + 5)) = Fin.natAdd (a + 3) (0 : Fin 2) :=
            Fin.ext (by simp)
          have hR : (⟨a + 1, by omega⟩ : Fin (a + 5)) =
              (Fin.last (a + 1)).castSucc.castSucc.castSucc := Fin.ext rfl
          rw [hL, hR, Fin.addCases_right]
          change (Fin.snoc (α := fun _ ↦ I) (fun _ : Fin 1 ↦ s) u') (0 : Fin 1).castSucc = _
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last]
        · rw [h4]
          have hperm : swapLast2BlocksPerm a ⟨a + 4, by omega⟩ = ⟨a + 2, by omega⟩ := by
            simp [swapLast2BlocksPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
              Fin.ext_iff]
          rw [hperm]
          have hL : (⟨a + 4, by omega⟩ : Fin (a + 5)) = Fin.natAdd (a + 3) (Fin.last 1) :=
            Fin.ext (by simp)
          have hR : (⟨a + 2, by omega⟩ : Fin (a + 5)) =
              (Fin.last (a + 2)).castSucc.castSucc := Fin.ext rfl
          rw [hL, hR, Fin.addCases_right, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last]

private lemma smashPinchMap_succ_factor (a m d : ℕ) :
    smashPinchMap a (m + 1) d =
      (toCMap (cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))))).comp
        ((toCMap (sphereSuspHomeo (a + 3 + (m + 1)))).comp
          ((ReducedSuspension.map (smashPinchMap a m d) (smashPinchMap_basepoint a m d)).comp
            ((toCMap (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d))).comp
              (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
                (toCMap (reducedSuspensionMooreConeHomeo m d).symm)
                ((reducedSuspensionMooreConeHomeo m d).symm_apply_eq.2
                  (reducedSuspensionMooreConeHomeo_basepoint m d).symm))))) := by
  refine SmashProduct.hom_ext fun ⟨x, c⟩ ↦ ?_
  obtain ⟨u, rfl⟩ := (reducedSuspensionMooreConeHomeo m d).surjective c
  induction u with | hmk q =>
  rcases q with ⟨τ, c0⟩
  change sphereSmashHomeo (a + 2) (m + 2) (SmashProduct.map _ _ _ _ _) =
    cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))) (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionRightHomeomorph _ _
        (SmashProduct.map _ _ _ _ _))))
  rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply]
  change sphereSmashHomeo (a + 2) (m + 2) (SmashProduct.mk _ _
      (mooreSuspPinchSphere a d x, moorePinchSphereMapGen (m + 1) d _)) =
    cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))) (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionRightHomeomorph _ _
        (SmashProduct.mk _ _ (x, (reducedSuspensionMooreConeHomeo m d).symm
          (reducedSuspensionMooreConeHomeo m d (ReducedSuspension.mk _ (τ, c0))))))))
  rw [Homeomorph.symm_apply_apply, SmashProduct.reducedSuspensionRightHomeomorph_mk,
    ReducedSuspension.map_mk]
  obtain ⟨v, hv⟩ := cubeToSphere_surjective (a + 3) (mooreSuspPinchSphere a d x)
  induction c0 using ReducedMappingCone.ind with
  | base y =>
    rw [reducedSuspensionMooreConeHomeo_mk_mkBase, moorePinchSphereMapGen_mkBase,
      SmashProduct.mk_basepoint_right, sphereSmashHomeo_basepoint]
    change _ = cubePermHomeo _ (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.mk (sphereNorthPole (a + 3 + (m + 1) + 1))
        (τ, sphereSmashHomeo (a + 2) (m + 1) (SmashProduct.map _ _ _ _ _))))
    rw [SmashProduct.map_mk, moorePinchSphereMapGen_mkBase, SmashProduct.mk_basepoint_right,
      sphereSmashHomeo_basepoint]
    change _ = cubePermHomeo _ (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.mk (sphereNorthPole (a + 3 + (m + 1) + 1))
        (τ, sphereNorthPole (a + 3 + (m + 1) + 1))))
    rw [ReducedSuspension.mk_basepoint, sphereSuspHomeo_basepoint, cubePermHomeo_northPole]
    rfl
  | cyl r =>
    rcases r with ⟨t, s⟩
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (m + 1) s
    rw [reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere,
      moorePinchSphereMapGen_mkCyl, ← hv, sphereSmashHomeo_mk, sphereSmashMap_cubeToSphere]
    change _ = cubePermHomeo _ (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.mk (sphereNorthPole (a + 3 + (m + 1) + 1))
        (τ, sphereSmashHomeo (a + 2) (m + 1) (SmashProduct.map _ _ _ _ _))))
    rw [SmashProduct.map_mk, ← hv, moorePinchSphereMapGen_mkCyl, sphereSmashHomeo_mk,
      sphereSmashMap_cubeToSphere]
    change _ = cubePermHomeo _ (sphereSuspHomeo (a + 3 + (m + 1))
      (ReducedSuspension.mk (sphereNorthPole (a + 3 + (m + 1) + 1))
        (τ, cubeToSphere (a + 3 + (m + 1) + 1) _)))
    rw [sphereSuspHomeo_mk_cubeToSphere, cubePermHomeo_cubeToSphere]
    refine congrArg (cubeToSphere (a + 3 + (m + 1) + 2))
      (funext fun i : Fin (a + 3 + (m + 1) + 2) ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
    · have hperm : swapLastTwoPerm (a + 3 + (m + 1)) (Fin.last (a + 3 + (m + 1) + 1)) =
          (Fin.last (a + 3 + (m + 1))).castSucc := Equiv.swap_apply_right _ _
      rw [hperm, Fin.snoc_castSucc]
      have hL : Fin.last (a + 3 + (m + 1) + 1) = Fin.natAdd (a + 3) (Fin.last (m + 2)) :=
        Fin.ext (by
          simp only [Fin.val_last, Fin.val_natAdd]
          omega)
      have hR : Fin.last (a + 3 + (m + 1)) = Fin.natAdd (a + 3) (Fin.last (m + 1)) :=
        Fin.ext (by simp)
      rw [hL, hR, Fin.addCases_right, Fin.addCases_right, Fin.snoc_last, Fin.snoc_last]
    · have hperm : swapLastTwoPerm (a + 3 + (m + 1)) (Fin.last (a + 3 + (m + 1))).castSucc =
          Fin.last (a + 3 + (m + 1) + 1) := Equiv.swap_apply_left _ _
      rw [hperm, Fin.snoc_last]
      have hL : (Fin.last (a + 3 + (m + 1))).castSucc =
          Fin.natAdd (a + 3) (Fin.last (m + 1)).castSucc := Fin.ext (by simp)
      rw [hL, Fin.addCases_right, Fin.snoc_castSucc, Fin.snoc_last]
    · have hne1 : l.castSucc.castSucc ≠ (Fin.last (a + 3 + (m + 1))).castSucc := fun h ↦
        Fin.castSucc_ne_last l (Fin.castSucc_injective _ h)
      have hne2 : l.castSucc.castSucc ≠ Fin.last (a + 3 + (m + 1) + 1) :=
        Fin.castSucc_ne_last _
      have hperm : swapLastTwoPerm (a + 3 + (m + 1)) l.castSucc.castSucc = l.castSucc.castSucc :=
        Equiv.swap_apply_of_ne_of_ne hne1 hne2
      rw [hperm, Fin.snoc_castSucc]
      by_cases hl : l.1 < a + 3
      · let j : Fin (a + 3) := ⟨l.1, hl⟩
        have h1 : l.castSucc.castSucc = Fin.castAdd (m + 3) j := Fin.ext rfl
        have h2 : l.castSucc = Fin.castAdd (m + 2) j := Fin.ext rfl
        rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
      · have hlt : l.1 < a + 3 + (m + 1) := l.2
        let j : Fin (m + 1) := ⟨l.1 - (a + 3), by omega⟩
        have h1 : l.castSucc.castSucc = Fin.natAdd (a + 3) j.castSucc.castSucc :=
          Fin.ext (by simp [j]; omega)
        have h2 : l.castSucc = Fin.natAdd (a + 3) j.castSucc := Fin.ext (by simp [j]; omega)
        rw [h1, h2, Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]

/-- **Pinch-Smash Homology Isomorphism** (`\label{thm:sct-msm-pinch-iso}`):
for every odd `d`, every `a, m : ℕ`, and every `ℤ`-module `M` annihilated by `d`,
`smashPinchMap a m d` induces an isomorphism on `H_{a+m+5}(·; M)`. -/
theorem isIso_singularHomology_smashPinchMap (M : ModuleCat.{0} ℤ) (a m d : ℕ) (hd : Odd d)
    (hdM : (d : ℤ) • 𝟙 M = 0) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + 3 + (m + 2))).obj M).map
      (TopCat.ofHom (smashPinchMap a m d))) := by
  induction m with
  | zero =>
    rw [smashPinchMap_zero_factor a d]
    have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom
        (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.pinch_basepoint _ _)))) := by
      let eL1 := SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)
      let eL2 := SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d)
        (ReducedSuspension.basepoint (sphereNorthPole 1))
      let pMC := SmashProduct.map (ContinuousMap.id (MC a d)) (ContinuousMap.id_apply (mcBase a d))
        (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.pinch_basepoint _ _)
      have hpMC_iso : IsIso ((singH M (a + 4)).map (TopCat.ofHom pMC)) := by
        have htot := isIso_singularHomology_pinchRight_mooreConeSmash M a d hd
        have _ : IsIso ((singH M (a + 4)).map
            (TopCat.ofHom (toCMap (mooreConeSmashSuspS1Homeo a d)))) :=
          (singH M (a + 4)).map_isIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (mooreConeSmashSuspS1Homeo a d)).hom
        rw [TopCat.ofHom_comp, Functor.map_comp] at htot
        exact IsIso.of_isIso_comp_right _
          ((singH M (a + 4)).map (TopCat.ofHom (toCMap (mooreConeSmashSuspS1Homeo a d))))
      have hconj : SmashProduct.map (ContinuousMap.id (MS a d))
            (ContinuousMap.id_apply (msBase a d))
            (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
            (ReducedMappingCone.pinch_basepoint _ _) =
          (toCMap eL2.symm).comp ((ReducedSuspension.map pMC
            (SmashProduct.map_basepoint _ _ _ _)).comp (toCMap eL1)) := by
        refine SmashProduct.hom_ext fun ⟨u, c2⟩ ↦ ?_
        change ReducedSuspension (MC a d) (mcBase a d) at u
        induction u with | hmk p =>
        rcases p with ⟨τ, c1⟩
        apply eL2.injective
        change eL2 (SmashProduct.map _ _ _ _ _) =
          eL2 (eL2.symm (ReducedSuspension.map pMC _ (eL1 _)))
        rw [eL2.apply_symm_apply, SmashProduct.map_mk, ContinuousMap.id_apply]
        simp only [eL1, eL2, SmashProduct.reducedSuspensionLeftHomeomorph_mk,
          ReducedSuspension.map_mk, pMC, SmashProduct.map_mk, ContinuousMap.id_apply]
      have hhep1 := hasHomotopyExtensionProperty_smashProduct_basepoint
        (hasHomotopyExtensionProperty_mooreCone_basepoint a d) isClosed_singleton
        (hasHomotopyExtensionProperty_mooreCone_basepoint 0 d) isClosed_singleton
      have hhep2 := hasHomotopyExtensionProperty_smashProduct_basepoint
        (hasHomotopyExtensionProperty_mooreCone_basepoint a d) isClosed_singleton
        (hasHomotopyExtensionProperty_reducedSuspension_basepoint
          (hasHomotopyExtensionProperty_singleton_sphere 1 (sphereNorthPole 1)) isClosed_singleton)
        isClosed_singleton
      have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom
          (ReducedSuspension.map pMC (SmashProduct.map_basepoint _ _ _ _)))) :=
        isIso_singularHomology_reducedSuspension_map M hhep1 hhep2 pMC
          (SmashProduct.map_basepoint _ _ _ _) (a + 3) hpMC_iso
      have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom (toCMap eL1))) :=
        (singH M (a + 3 + 2)).map_isIso
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eL1).hom
      have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom (toCMap eL2.symm))) :=
        (singH M (a + 3 + 2)).map_isIso
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eL2.symm).hom
      rw [hconj, TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp]
      exact IsIso.comp_isIso
    have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom
        (toCMap (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d)
          (ReducedSuspension.basepoint (sphereNorthPole 1)))))) :=
      (singH M (a + 3 + 2)).map_isIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom
        (ReducedSuspension.map (toCMap (mooreConeSmashSuspS1Homeo a d))
          (mooreConeSmashSuspS1Homeo_basepoint a d)))) := by
      have heq : TopCat.ofHom (ReducedSuspension.map (toCMap (mooreConeSmashSuspS1Homeo a d))
            (mooreConeSmashSuspS1Homeo_basepoint a d)) =
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (ReducedSuspension.congrHomeomorph (mooreConeSmashSuspS1Homeo a d)
              (mooreConeSmashSuspS1Homeo_basepoint a d))).hom :=
        TopCat.hom_ext <| ReducedSuspension.hom_ext fun ⟨_, _⟩ ↦ by simp [toCMap]
      rw [heq]
      exact (singH M (a + 3 + 2)).map_isIso _
    have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom (mooreSuspPinchSphere (a + 2) d))) :=
      isIso_singularHomology_mooreSuspPinchSphere M (a + 2) d hdM
    have _ : IsIso ((singH M (a + 3 + 2)).map (TopCat.ofHom
        (toCMap (cubePermHomeo (swapLast2BlocksPerm a))))) :=
      (singH M (a + 3 + 2)).map_isIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    simp only [TopCat.ofHom_comp, Functor.map_comp]
    exact IsIso.comp_isIso
  | succ m ih =>
    rw [smashPinchMap_succ_factor a m d]
    have hhep1 := hasHomotopyExtensionProperty_smashProduct_basepoint
      (hasHomotopyExtensionProperty_reducedSuspension_basepoint
        (hasHomotopyExtensionProperty_mooreCone_basepoint a d) isClosed_singleton)
      isClosed_singleton
      (hasHomotopyExtensionProperty_mooreCone_basepoint m d) isClosed_singleton
    have hhep2 := hasHomotopyExtensionProperty_singleton_sphere (a + 3 + (m + 2))
      (sphereNorthPole (a + 3 + (m + 2)))
    have _ : IsIso ((singH M (a + 3 + (m + 1 + 2))).map (TopCat.ofHom
        (ReducedSuspension.map (smashPinchMap a m d) (smashPinchMap_basepoint a m d)))) :=
      isIso_singularHomology_reducedSuspension_map M hhep1 hhep2 (smashPinchMap a m d)
        (smashPinchMap_basepoint a m d) (a + 3 + (m + 1)) ih
    let eSm := SmashProduct.congrHomeomorph (Homeomorph.refl (MS a d))
      (show Homeomorph.refl (MS a d) (msBase a d) = msBase a d from rfl)
      (reducedSuspensionMooreConeHomeo m d).symm
      ((reducedSuspensionMooreConeHomeo m d).symm_apply_eq.2
        (reducedSuspensionMooreConeHomeo_basepoint m d).symm)
    have _ : IsIso ((singH M (a + 3 + (m + 1 + 2))).map (TopCat.ofHom
        (SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
          (toCMap (reducedSuspensionMooreConeHomeo m d).symm)
          ((reducedSuspensionMooreConeHomeo m d).symm_apply_eq.2
            (reducedSuspensionMooreConeHomeo_basepoint m d).symm)))) := by
      have heq : TopCat.ofHom (SmashProduct.map (ContinuousMap.id (MS a d))
            (ContinuousMap.id_apply (msBase a d))
            (toCMap (reducedSuspensionMooreConeHomeo m d).symm)
            ((reducedSuspensionMooreConeHomeo m d).symm_apply_eq.2
              (reducedSuspensionMooreConeHomeo_basepoint m d).symm)) =
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eSm).hom := by
        refine TopCat.hom_ext <| SmashProduct.hom_ext fun ⟨x, y⟩ ↦ ?_
        change SmashProduct.map (ContinuousMap.id (MS a d)) _
            (toCMap (reducedSuspensionMooreConeHomeo m d).symm) _ (SmashProduct.mk _ _ (x, y)) =
          SmashProduct.congrHomeomorph (Homeomorph.refl (MS a d)) _
            (reducedSuspensionMooreConeHomeo m d).symm _ (SmashProduct.mk _ _ (x, y))
        rw [SmashProduct.map_mk, SmashProduct.congrHomeomorph_mk]
        rfl
      rw [heq]
      exact (singH M (a + 3 + (m + 1 + 2))).map_isIso _
    have _ : IsIso ((singH M (a + 3 + (m + 1 + 2))).map (TopCat.ofHom
        (toCMap (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d))))) :=
      (singH M (a + 3 + (m + 1 + 2))).map_isIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    have _ : IsIso ((singH M (a + 3 + (m + 1 + 2))).map (TopCat.ofHom
        (toCMap (sphereSuspHomeo (a + 3 + (m + 1)))))) :=
      (singH M (a + 3 + (m + 1 + 2))).map_isIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    have _ : IsIso ((singH M (a + 3 + (m + 1 + 2))).map (TopCat.ofHom
        (toCMap (cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))))))) :=
      (singH M (a + 3 + (m + 1 + 2))).map_isIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    simp only [TopCat.ofHom_comp, Functor.map_comp]
    exact IsIso.comp_isIso

/-- Suspension-level right-factor Moore smash comultiplication
`MooreSusp (a + 2) d → MooreSusp a d ∧ MooreCone 0 d` for odd `d`
(`\label{def:sct-msm-comul}`). -/
def comulSuspRight (a : ℕ) {d : ℕ} (hd : Odd d) :
    C(MooreSusp (a + 2) d,
      SmashProduct (MooreSusp a d) (mooreSuspBase a d) (MooreCone 0 d) (mooreConeBase 0 d)) :=
  (toCMap (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm).comp
    (ReducedSuspension.map (mooreSmashComulRight a hd) (mooreSmashComulRight_basepoint a hd))

/-- Evaluation of `comulSuspRight` (`\label{def:sct-msm-comul}`). -/
theorem comulSuspRight_apply (a : ℕ) {d : ℕ} (hd : Odd d) (z : MooreSusp (a + 2) d) :
    comulSuspRight a hd z = (SmashProduct.reducedSuspensionLeftHomeomorph (mooreConeBase a d)
      (mooreConeBase 0 d)).symm (ReducedSuspension.map (mooreSmashComulRight a hd)
        (mooreSmashComulRight_basepoint a hd) z) := by rfl

@[simp]
theorem comulSuspRight_basepoint (a : ℕ) {d : ℕ} (hd : Odd d) :
    comulSuspRight a hd (mooreSuspBase (a + 2) d) =
      SmashProduct.basepoint (mooreSuspBase a d) (mooreConeBase 0 d) := by
  change (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm
    (ReducedSuspension.map (mooreSmashComulRight a hd) _ _) = _
  rw [ReducedSuspension.map_basepoint]
  exact (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm_apply_eq.2
    (SmashProduct.reducedSuspensionLeftHomeomorph_basepoint _ _).symm

private def comulSuspIterPair (a : ℕ) {d : ℕ} (hd : Odd d) : ∀ m : ℕ,
    { φ : C(MS (a + m + 2) d, SmashProduct (MS a d) (msBase a d) (MC m d) (mcBase m d)) //
      φ (msBase (a + m + 2) d) = SmashProduct.basepoint (msBase a d) (mcBase m d) }
  | 0 => ⟨comulSuspRight a hd, comulSuspRight_basepoint a hd⟩
  | m + 1 =>
    let prev := comulSuspIterPair a hd m
    let Φ := reducedSuspensionMooreConeHomeo (a + m + 2) d
    let eR := SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)
    ⟨((SmashProduct.map (ContinuousMap.id (MS a d)) (ContinuousMap.id_apply (msBase a d))
        (toCMap (reducedSuspensionMooreConeHomeo m d))
        (reducedSuspensionMooreConeHomeo_basepoint m d)).comp (toCMap eR.symm)).comp
      (ReducedSuspension.map (prev.1.comp (toCMap Φ.symm)) (by
        change prev.1 (Φ.symm (mcBase (a + m + 2 + 1) d)) = _
        rw [Φ.symm_apply_eq.2 (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm]
        exact prev.2)), by
      change SmashProduct.map _ _ _ _ (eR.symm (ReducedSuspension.map _ _ _)) = _
      rw [ReducedSuspension.map_basepoint,
        eR.symm_apply_eq.2 (SmashProduct.reducedSuspensionRightHomeomorph_basepoint _ _).symm,
        SmashProduct.map_basepoint]⟩

/-- Iterated suspension-level Moore smash comultiplication
`MooreSusp (a + m + 2) d → MooreSusp a d ∧ MooreCone m d` for odd `d`
(`\label{def:sct-msm-comul}`). -/
def comulSuspIter (a m : ℕ) {d : ℕ} (hd : Odd d) :
    C(MooreSusp (a + m + 2) d,
      SmashProduct (MooreSusp a d) (mooreSuspBase a d) (MooreCone m d) (mooreConeBase m d)) :=
  (comulSuspIterPair a hd m).1

@[simp]
theorem comulSuspIter_basepoint (a m : ℕ) {d : ℕ} (hd : Odd d) :
    comulSuspIter a m hd (mooreSuspBase (a + m + 2) d) =
      SmashProduct.basepoint (mooreSuspBase a d) (mooreConeBase m d) :=
  (comulSuspIterPair a hd m).2

/-- Base unfolding of `comulSuspIter a 0 hd` (`\label{def:sct-msm-comul}`). -/
theorem comulSuspIter_zero (a : ℕ) {d : ℕ} (hd : Odd d) :
    comulSuspIter a 0 hd = comulSuspRight a hd := by rfl

/-- Recursive unfolding of `comulSuspIter a (m + 1) hd` (`\label{def:sct-msm-comul}`). -/
theorem comulSuspIter_succ_apply (a m : ℕ) {d : ℕ} (hd : Odd d)
    (u : MooreSusp (a + (m + 1) + 2) d) :
    comulSuspIter a (m + 1) hd u =
      SmashProduct.map (ContinuousMap.id (MooreSusp a d)) (ContinuousMap.id_apply _)
        ⟨reducedSuspensionMooreConeHomeo m d, (reducedSuspensionMooreConeHomeo m d).continuous⟩
        (reducedSuspensionMooreConeHomeo_basepoint m d)
        ((SmashProduct.reducedSuspensionRightHomeomorph (mooreSuspBase a d)
            (mooreConeBase m d)).symm
          (ReducedSuspension.map
            ((comulSuspIter a m hd).comp
              ⟨(reducedSuspensionMooreConeHomeo (a + m + 2) d).symm,
                (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm.continuous⟩)
            (by
              change comulSuspIter a m hd
                ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm
                  (mcBase (a + m + 2 + 1) d)) = _
              rw [(reducedSuspensionMooreConeHomeo (a + m + 2) d).symm_apply_eq.2
                  (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm,
                comulSuspIter_basepoint]) u)) := by rfl

private def iterPerm (a : ℕ) : ∀ m : ℕ, Fin (a + 3 + (m + 2)) ≃ Fin (a + m + 2 + 3)
  | 0 => swapLast2BlocksPerm a
  | m + 1 =>
    (swapLastTwoPerm (a + 3 + (m + 1))).trans
      ((finSnocEquiv (iterPerm a m)).trans (swapLastTwoPerm (a + m + 2 + 2)))

private lemma sphereSuspHomeo_comp_mooreSuspPinchSphere (n d : ℕ) :
    ((toCMap (sphereSuspHomeo (n + 2))).comp
        (ReducedSuspension.map
          ((mooreSuspPinchSphere n d).comp (toCMap (reducedSuspensionMooreConeHomeo n d).symm))
          (by
            change mooreSuspPinchSphere n d ((reducedSuspensionMooreConeHomeo n d).symm _) = _
            rw [(reducedSuspensionMooreConeHomeo n d).symm_apply_eq.2
                (reducedSuspensionMooreConeHomeo_basepoint n d).symm,
              mooreSuspPinchSphere_basepoint]))) =
      (toCMap (cubePermHomeo (swapLastTwoPerm (n + 2)))).comp (mooreSuspPinchSphere (n + 1) d) := by
  refine ReducedSuspension.hom_ext fun ⟨τ', c⟩ ↦ ?_
  obtain ⟨u, rfl⟩ := (reducedSuspensionMooreConeHomeo n d).surjective c
  induction u with | hmk p =>
  rcases p with ⟨τ, c0⟩
  change sphereSuspHomeo (n + 2) (ReducedSuspension.map _ _ _) =
    cubePermHomeo (swapLastTwoPerm (n + 2)) (mooreSuspPinchSphere (n + 1) d _)
  rw [ReducedSuspension.map_mk]
  change sphereSuspHomeo (n + 2) (ReducedSuspension.mk _ (τ', mooreSuspPinchSphere n d
      ((reducedSuspensionMooreConeHomeo n d).symm
        (reducedSuspensionMooreConeHomeo n d (ReducedSuspension.mk _ (τ, c0)))))) = _
  rw [Homeomorph.symm_apply_apply]
  induction c0 using ReducedMappingCone.ind with
  | base y =>
    rw [mooreSuspPinchSphere_mk_mkBase, ReducedSuspension.mk_basepoint, sphereSuspHomeo_basepoint,
      reducedSuspensionMooreConeHomeo_mk_mkBase, mooreSuspPinchSphere_mk_mkBase,
      cubePermHomeo_northPole]
  | cyl q =>
    rcases q with ⟨t, x⟩
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 1) x
    rw [mooreSuspPinchSphere_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere,
      reducedSuspensionMooreConeHomeo_mk_mkCyl, sphereSuspHomeo_mk_cubeToSphere,
      mooreSuspPinchSphere_mk_mkCyl, cubePermHomeo_cubeToSphere]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
    · have hperm : swapLastTwoPerm (n + 2) (Fin.last (n + 3)) = (Fin.last (n + 2)).castSucc :=
        Equiv.swap_apply_right _ _
      rw [hperm, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    · have hperm : swapLastTwoPerm (n + 2) (Fin.last (n + 2)).castSucc = Fin.last (n + 3) :=
        Equiv.swap_apply_left _ _
      rw [hperm, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    · have hne1 : l.castSucc.castSucc ≠ (Fin.last (n + 2)).castSucc := fun h ↦
        Fin.castSucc_ne_last l (Fin.castSucc_injective _ h)
      have hne2 : l.castSucc.castSucc ≠ Fin.last (n + 3) := Fin.castSucc_ne_last _
      have hperm : swapLastTwoPerm (n + 2) l.castSucc.castSucc = l.castSucc.castSucc :=
        Equiv.swap_apply_of_ne_of_ne hne1 hne2
      rw [hperm, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem smashPinchMap_comp_comulSuspIter_homotopicRel (a m : ℕ) {d : ℕ} (hd : Odd d) :
    ((smashPinchMap a m d).comp (comulSuspIter a m hd)).HomotopicRel
      ((toCMap (cubePermHomeo (iterPerm a m))).comp (mooreSuspPinchSphere (a + m + 2) d))
      {mooreSuspBase (a + m + 2) d} := by
  induction m with
  | zero =>
    have hbp : ((toCMap (mooreConeSmashSuspS1Homeo a d)).comp
        ((SmashProduct.map (ContinuousMap.id (MC a d)) (ContinuousMap.id_apply (mcBase a d))
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.pinch_basepoint _ _)).comp (mooreSmashComulRight a hd)))
        (mcBase (a + 2) d) = mcBase (a + 2) d := by
      change mooreConeSmashSuspS1Homeo a d (SmashProduct.map _ _ _ _
        (mooreSmashComulRight a hd (mcBase (a + 2) d))) = _
      rw [mooreSmashComulRight_basepoint, SmashProduct.map_basepoint]
      exact mooreConeSmashSuspS1Homeo_basepoint a d
    have hcomp : (smashPinchMap a 0 d).comp (comulSuspRight a hd) =
        ((toCMap (cubePermHomeo (swapLast2BlocksPerm a))).comp
            (mooreSuspPinchSphere (a + 2) d)).comp
          (ReducedSuspension.map
            ((toCMap (mooreConeSmashSuspS1Homeo a d)).comp
              ((SmashProduct.map (ContinuousMap.id (MC a d)) (ContinuousMap.id_apply (mcBase a d))
                (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
                (ReducedMappingCone.pinch_basepoint _ _)).comp (mooreSmashComulRight a hd)))
            hbp) := by
      rw [smashPinchMap_zero_factor a d]
      refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
      change cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
        (ReducedSuspension.map _ _ (SmashProduct.reducedSuspensionLeftHomeomorph _ _
          (SmashProduct.map _ _ _ _ ((SmashProduct.reducedSuspensionLeftHomeomorph _ _).symm
            (ReducedSuspension.map (mooreSmashComulRight a hd) _ _)))))) =
        cubePermHomeo (swapLast2BlocksPerm a) (mooreSuspPinchSphere (a + 2) d
          (ReducedSuspension.map _ _ _))
      congr 2
      rw [ReducedSuspension.map_mk, ReducedSuspension.map_mk]
      change _ = ReducedSuspension.mk (mcBase (a + 2) d) (τ, mooreConeSmashSuspS1Homeo a d
        (SmashProduct.map (ContinuousMap.id (MC a d)) _
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)) _
          (mooreSmashComulRight a hd c)))
      generalize mooreSmashComulRight a hd c = w
      induction w with | hmk q =>
      rcases q with ⟨c1, c2⟩
      have hsymm : (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm
          (ReducedSuspension.mk _ (τ, SmashProduct.mk (mcBase a d) (mcBase 0 d) (c1, c2))) =
          SmashProduct.mk (msBase a d) (mcBase 0 d)
            (ReducedSuspension.mk (mcBase a d) (τ, c1), c2) :=
        (SmashProduct.reducedSuspensionLeftHomeomorph (mcBase a d) (mcBase 0 d)).symm_apply_eq.2
          (SmashProduct.reducedSuspensionLeftHomeomorph_mk (mcBase a d) (mcBase 0 d) τ c1 c2).symm
      rw [hsymm, SmashProduct.map_mk, ContinuousMap.id_apply,
        SmashProduct.reducedSuspensionLeftHomeomorph_mk, ReducedSuspension.map_mk,
        SmashProduct.map_mk, ContinuousMap.id_apply]
      rfl
    have hsec := homotopicRel_reducedSuspension_map hbp (ContinuousMap.id_apply (mcBase (a + 2) d))
      (pinchRight_comp_mooreSmashComulRight_homotopicRel a hd)
    have h1 := homotopicRel_comp_left hsec
      ((toCMap (cubePermHomeo (swapLast2BlocksPerm a))).comp (mooreSuspPinchSphere (a + 2) d))
    have hid : ((toCMap (cubePermHomeo (swapLast2BlocksPerm a))).comp
        (mooreSuspPinchSphere (a + 2) d)).comp
        (ReducedSuspension.map (ContinuousMap.id (MC (a + 2) d))
          (ContinuousMap.id_apply (mcBase (a + 2) d))) =
        (toCMap (cubePermHomeo (swapLast2BlocksPerm a))).comp (mooreSuspPinchSphere (a + 2) d) := by
      refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
      change cubePermHomeo _ (mooreSuspPinchSphere _ _ (ReducedSuspension.map _ _ _)) = _
      rw [ReducedSuspension.map_mk, ContinuousMap.id_apply]
      rfl
    rw [hid] at h1
    rw [← hcomp] at h1
    exact h1
  | succ m ih =>
    have hbp1 : (((smashPinchMap a m d).comp (comulSuspIter a m hd)).comp
        (toCMap (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm))
        (mcBase (a + m + 2 + 1) d) = sphereNorthPole (a + 3 + (m + 1) + 1) := by
      change smashPinchMap a m d (comulSuspIter a m hd
        ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm (mcBase (a + m + 2 + 1) d))) = _
      rw [(reducedSuspensionMooreConeHomeo (a + m + 2) d).symm_apply_eq.2
          (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm,
        comulSuspIter_basepoint, smashPinchMap_basepoint]
      rfl
    have hbp2 : (((toCMap (cubePermHomeo (iterPerm a m))).comp
        (mooreSuspPinchSphere (a + m + 2) d)).comp
        (toCMap (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm))
        (mcBase (a + m + 2 + 1) d) = sphereNorthPole (a + 3 + (m + 1) + 1) := by
      change cubePermHomeo (iterPerm a m) (mooreSuspPinchSphere (a + m + 2) d
        ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm (mcBase (a + m + 2 + 1) d))) = _
      rw [(reducedSuspensionMooreConeHomeo (a + m + 2) d).symm_apply_eq.2
          (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm,
        mooreSuspPinchSphere_basepoint, cubePermHomeo_northPole]
      rfl
    have hcomp : (smashPinchMap a (m + 1) d).comp (comulSuspIter a (m + 1) hd) =
        ((toCMap (cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))))).comp
          (toCMap (sphereSuspHomeo (a + 3 + (m + 1))))).comp
          (ReducedSuspension.map
            (((smashPinchMap a m d).comp (comulSuspIter a m hd)).comp
              (toCMap (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm)) hbp1) := by
      rw [smashPinchMap_succ_factor a m d]
      refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
      change cubePermHomeo _ (sphereSuspHomeo _ (ReducedSuspension.map (smashPinchMap a m d) _
        (SmashProduct.reducedSuspensionRightHomeomorph _ _ (SmashProduct.map _ _ _ _
          (SmashProduct.map _ _ _ _ ((SmashProduct.reducedSuspensionRightHomeomorph _ _).symm
            (ReducedSuspension.map _ _ _))))))) =
        cubePermHomeo _ (sphereSuspHomeo _ (ReducedSuspension.map _ _ _))
      congr 2
      rw [ReducedSuspension.map_mk]
      change ReducedSuspension.map (smashPinchMap a m d) _
          (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)
            (SmashProduct.map (ContinuousMap.id (MS a d)) _
              (toCMap (reducedSuspensionMooreConeHomeo m d).symm) _
              (SmashProduct.map (ContinuousMap.id (MS a d)) _
                (toCMap (reducedSuspensionMooreConeHomeo m d)) _
                ((SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)).symm
                  (ReducedSuspension.mk _ (τ, comulSuspIter a m hd
                    ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c))))))) =
        ReducedSuspension.map _ hbp1 (ReducedSuspension.mk (mcBase (a + m + 2 + 1) d) (τ, c))
      rw [ReducedSuspension.map_mk]
      change _ = ReducedSuspension.mk _ (τ, smashPinchMap a m d (comulSuspIter a m hd
        ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c)))
      generalize comulSuspIter a m hd
        ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c) = w
      induction w with | hmk q =>
      rcases q with ⟨x, c0⟩
      have hsymm : (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)).symm
          (ReducedSuspension.mk _ (τ, SmashProduct.mk (msBase a d) (mcBase m d) (x, c0))) =
          SmashProduct.mk (msBase a d) (ReducedSuspension.basepoint (mcBase m d))
            (x, ReducedSuspension.mk (mcBase m d) (τ, c0)) :=
        (SmashProduct.reducedSuspensionRightHomeomorph (msBase a d) (mcBase m d)).symm_apply_eq.2
          (SmashProduct.reducedSuspensionRightHomeomorph_mk (msBase a d) (mcBase m d) x τ c0).symm
      rw [hsymm, SmashProduct.map_mk, ContinuousMap.id_apply, SmashProduct.map_mk,
        ContinuousMap.id_apply]
      change ReducedSuspension.map (smashPinchMap a m d) _
        (SmashProduct.reducedSuspensionRightHomeomorph _ _ (SmashProduct.mk _ _
          (x, (reducedSuspensionMooreConeHomeo m d).symm
            (reducedSuspensionMooreConeHomeo m d (ReducedSuspension.mk _ (τ, c0)))))) = _
      rw [Homeomorph.symm_apply_apply, SmashProduct.reducedSuspensionRightHomeomorph_mk,
        ReducedSuspension.map_mk]
    have hr := homotopicRel_comp_right ih
      (toCMap (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm)
      ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm_apply_eq.2
        (reducedSuspensionMooreConeHomeo_basepoint (a + m + 2) d).symm)
    have hs := homotopicRel_comp_left (homotopicRel_reducedSuspension_map hbp1 hbp2 hr)
      ((toCMap (cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))))).comp
        (toCMap (sphereSuspHomeo (a + 3 + (m + 1)))))
    have hrhs : ((toCMap (cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1))))).comp
          (toCMap (sphereSuspHomeo (a + 3 + (m + 1))))).comp
          (ReducedSuspension.map
            (((toCMap (cubePermHomeo (iterPerm a m))).comp
                (mooreSuspPinchSphere (a + m + 2) d)).comp
              (toCMap (reducedSuspensionMooreConeHomeo (a + m + 2) d).symm)) hbp2) =
        (toCMap (cubePermHomeo (iterPerm a (m + 1)))).comp
          (mooreSuspPinchSphere (a + (m + 1) + 2) d) := by
      refine ReducedSuspension.hom_ext fun ⟨τ, c⟩ ↦ ?_
      change cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1)))
        (sphereSuspHomeo (a + 3 + (m + 1)) (ReducedSuspension.map _ _ _)) = _
      rw [ReducedSuspension.map_mk]
      have h1 := DFunLike.congr_fun
        (sphereSuspHomeo_comp_cubePermHomeo (iterPerm a m))
        (ReducedSuspension.mk (sphereNorthPole (a + m + 2 + 3))
          (τ, mooreSuspPinchSphere (a + m + 2) d
            ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c)))
      simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk,
        ReducedSuspension.map_mk] at h1
      change sphereSuspHomeo (a + 3 + (m + 1)) (ReducedSuspension.mk _
        (τ, cubePermHomeo (iterPerm a m) (mooreSuspPinchSphere (a + m + 2) d
          ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c)))) = _ at h1
      change cubePermHomeo (swapLastTwoPerm (a + 3 + (m + 1)))
        (sphereSuspHomeo (a + 3 + (m + 1)) (ReducedSuspension.mk _
          (τ, cubePermHomeo (iterPerm a m) (mooreSuspPinchSphere (a + m + 2) d
            ((reducedSuspensionMooreConeHomeo (a + m + 2) d).symm c))))) = _
      rw [h1]
      have h2 := DFunLike.congr_fun
        (sphereSuspHomeo_comp_mooreSuspPinchSphere (a + m + 2) d)
        (ReducedSuspension.mk (mcBase (a + m + 2 + 1) d) (τ, c))
      simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk,
        ReducedSuspension.map_mk] at h2
      rw [h2, cubePermHomeo_comp, cubePermHomeo_comp]
      rfl
    rw [hcomp]
    exact hrhs ▸ hs

/-- Universal unit sign `comulSuspIterSign a m ∈ {1, -1}` of `comulSuspIter a m hd` on top
homology (`\label{thm:sct-msm-comul-fund}`). -/
def comulSuspIterSign (a m : ℕ) : ℤ :=
  cubePermSign (iterPerm a m) * sphereSmashSign (a + 2) (m + 1)

theorem comulSuspIterSign_eq_one_or_neg_one (a m : ℕ) :
    comulSuspIterSign a m = 1 ∨ comulSuspIterSign a m = -1 := by
  dsimp only [comulSuspIterSign]
  rcases cubePermSign_eq_one_or_neg_one (iterPerm a m) with h1 | h1 <;>
  rcases sphereSmashSign_eq_one_or_neg_one (a + 2) (m + 1) with h2 | h2 <;>
  simp [h1, h2]

theorem comulSuspIterSign_mul_self (a m : ℕ) :
    comulSuspIterSign a m * comulSuspIterSign a m = 1 := by
  rcases comulSuspIterSign_eq_one_or_neg_one a m with h | h <;> simp [h]

private lemma eq_zsmul_of_isIso_pinch {M : ModuleCat.{0} ℤ} {X : TopCat.{0}}
    {n₁ n₂ : ℕ} (hn : n₂ = n₁) (f : X ⟶ TopCat.of (MooreSphere (n₂ + 1)))
    (hf : IsIso ((singH M (n₂ + 1)).map f)) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (c₁ c₂ : (singH M (n₁ + 1)).obj X) (ε₁ ε₂ s : ℤ) (hε : ε₁ = s * ε₂)
    (hL : ((singH M (n₁ + 1)).map f).hom c₁ =
      Eq.ndrec (motive := fun k ↦ (singH M (k + 1)).obj (TopCat.of (MooreSphere (n₂ + 1))))
        (ε₁ • sphereFundClassGenCoeff M q n₂) hn)
    (hR : ((singH M (n₁ + 1)).map f).hom c₂ =
      Eq.ndrec (motive := fun k ↦ (singH M (k + 1)).obj (TopCat.of (MooreSphere (n₂ + 1))))
        (ε₂ • sphereFundClassGenCoeff M q n₂) hn) :
    c₁ = s • c₂ := by
  subst hn
  exact eq_of_isIso_homologyMap f (by rw [map_zsmul, hL, hR, smul_smul, hε])

private lemma cross_naturality_smashPinch (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (a m d : ℕ) (hdM : (d : ℤ) • 𝟙 M = 0) {n₁ : ℕ} (hn : a + 3 + (m + 1) = n₁) :
    ((singH M (n₁ + 1)).map (TopCat.ofHom (smashPinchMap a m d))).hom
        (((singH M (n₁ + 1)).map
            (TopCat.ofHom (SmashProduct.mk (msBase a d) (mcBase m d)))).hom
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
              (TopCat.of (MS a d)) (TopCat.of (MC m d)) M M
              (a + 3) (m + 2) (n₁ + 1) (by omega) ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n₁ + 1)).map μ).app
              (TopCat.of (MS a d) ⊗ TopCat.of (MC m d))).hom
            (mooreSuspFundClassCoeff M q a d hdM ⊗ₜ[ℤ] mooreFundClassGenCoeff M q m d hdM))) =
      Eq.ndrec (motive := fun k ↦
          (singH M (k + 1)).obj (TopCat.of (MooreSphere (a + 3 + (m + 1) + 1))))
        (sphereSmashSign (a + 2) (m + 1) • sphereFundClassGenCoeff M q (a + 3 + (m + 1))) hn := by
  subst hn
  have hfac : (smashPinchMap a m d).comp (SmashProduct.mk (msBase a d) (mcBase m d)) =
      (sphereSmashMap (a + 2) (m + 1)).comp
        ((mooreSuspPinchSphere a d).prodMap (moorePinchSphereMapGen m d)) := by
    refine ContinuousMap.ext fun ⟨x, y⟩ ↦ ?_
    change sphereSmashHomeo (a + 2) (m + 1) (SmashProduct.map _ _ _ _ _) = _
    rw [SmashProduct.map_mk, sphereSmashHomeo_mk]
    rfl
  change ((singH M _).map (TopCat.ofHom (SmashProduct.mk (msBase a d) (mcBase m d))) ≫
    (singH M _).map (TopCat.ofHom (smashPinchMap a m d))).hom _ = _
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, Functor.map_comp]
  change ((singH M _).map (TopCat.ofHom (sphereSmashMap (a + 2) (m + 1)))).hom
    (((singH M _).map (TopCat.ofHom
      ((mooreSuspPinchSphere a d).prodMap (moorePinchSphereMapGen m d)))).hom _) = _
  rw [cross_mu_naturality_apply, mooreSuspPinchSphere_mooreSuspFundClassCoeff,
    moorePinchSphereMapGen_mooreFundClassGenCoeff]
  exact sphereSmashMap_coeffCross_eq_sign_smul M q μ hqμ (a + 2) (m + 1)

/-- **Fundamental-Class Cross-Product Law for `comulSuspIter`** (`\label{thm:sct-msm-comul-fund}`):
for every odd `d`, every `a, m : ℕ`, and any coefficient pairing `(M, q, μ)` with `d • 𝟙 M = 0`,
`comulSuspIter a m hd` sends `[MooreSusp (a + m + 2) d]_M` to
`comulSuspIterSign a m • (SmashProduct.mk)_* ([MooreSusp a d]_M ×_μ [MooreCone m d]_M)`. -/
theorem comulSuspIter_fundClass (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (a m d : ℕ) (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + m + 2 + 3)).obj M).map
        (TopCat.ofHom (comulSuspIter a m hd))).hom
      (mooreSuspFundClassCoeff M q (a + m + 2) d hdM) =
      comulSuspIterSign a m •
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + m + 2 + 3)).obj M).map
            (TopCat.ofHom (SmashProduct.mk (mooreSuspBase a d) (mooreConeBase m d)))).hom
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
              (TopCat.of (MooreSusp a d)) (TopCat.of (MooreCone m d)) M M
              (a + 3) (m + 2) (a + m + 2 + 3) (by omega) ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) (a + m + 2 + 3)).map μ).app
              (TopCat.of (MooreSusp a d) ⊗ TopCat.of (MooreCone m d))).hom
            (mooreSuspFundClassCoeff M q a d hdM ⊗ₜ[ℤ] mooreFundClassGenCoeff M q m d hdM))) := by
  have hn : a + 3 + (m + 1) = a + m + 2 + 2 := by omega
  have hL : ((singH M (a + m + 2 + 3)).map (TopCat.ofHom (smashPinchMap a m d))).hom
        (((singH M (a + m + 2 + 3)).map (TopCat.ofHom (comulSuspIter a m hd))).hom
          (mooreSuspFundClassCoeff M q (a + m + 2) d hdM)) =
      Eq.ndrec (motive := fun k ↦
          (singH M (k + 1)).obj (TopCat.of (MooreSphere (a + 3 + (m + 1) + 1))))
        (cubePermSign (iterPerm a m) • sphereFundClassGenCoeff M q (a + 3 + (m + 1))) hn := by
    have hH := homology_eq_of_homotopicRel (smashPinchMap_comp_comulSuspIter_homotopicRel a m hd)
      M (a + m + 2 + 3)
    have h1 : ((singH M (a + m + 2 + 3)).map (TopCat.ofHom (smashPinchMap a m d))).hom
          (((singH M (a + m + 2 + 3)).map (TopCat.ofHom (comulSuspIter a m hd))).hom
            (mooreSuspFundClassCoeff M q (a + m + 2) d hdM)) =
        ((singH M (a + m + 2 + 3)).map (TopCat.ofHom (toCMap (cubePermHomeo (iterPerm a m))))).hom
          (((singH M (a + m + 2 + 3)).map (TopCat.ofHom (mooreSuspPinchSphere (a + m + 2) d))).hom
            (mooreSuspFundClassCoeff M q (a + m + 2) d hdM)) := by
      change ((singH M _).map (TopCat.ofHom (comulSuspIter a m hd)) ≫
        (singH M _).map (TopCat.ofHom (smashPinchMap a m d))).hom _ =
        ((singH M _).map (TopCat.ofHom (mooreSuspPinchSphere (a + m + 2) d)) ≫
        (singH M _).map (TopCat.ofHom (toCMap (cubePermHomeo (iterPerm a m))))).hom _
      rw [← Functor.map_comp, ← Functor.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
      exact congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M q (a + m + 2) d hdM)) hH
    rw [h1, mooreSuspPinchSphere_mooreSuspFundClassCoeff]
    exact cubePermHomeo_sphereFundClassGenCoeff M q (iterPerm a m) hn
  have hR := cross_naturality_smashPinch M q μ hqμ a m d hdM hn
  have hε : cubePermSign (iterPerm a m) =
      comulSuspIterSign a m * sphereSmashSign (a + 2) (m + 1) := by
    dsimp only [comulSuspIterSign]
    rw [mul_assoc]
    rcases sphereSmashSign_eq_one_or_neg_one (a + 2) (m + 1) with hs | hs <;> simp [hs]
  exact eq_zsmul_of_isIso_pinch hn (TopCat.ofHom (smashPinchMap a m d))
    (isIso_singularHomology_smashPinchMap M a m d hd hdM) q _ _
    (cubePermSign (iterPerm a m)) (sphereSmashSign (a + 2) (m + 1)) (comulSuspIterSign a m)
    hε hL hR

/-- Suspension-level weight-`(2, 2)` Moore smash comultiplication
`MooreSusp 1 d → MooreCone 0 d ∧ MooreCone 0 d` for odd `d` (`\label{def:sct-msm-comul}`). -/
def comulSusp22 {d : ℕ} (hd : Odd d) :
    C(MooreSusp 1 d,
      SmashProduct (MooreCone 0 d) (mooreConeBase 0 d) (MooreCone 0 d) (mooreConeBase 0 d)) :=
  (mooreSmashComulRight 0 hd).comp (toCMap (reducedSuspensionMooreConeHomeo 1 d))

@[simp]
theorem comulSusp22_basepoint {d : ℕ} (hd : Odd d) :
    comulSusp22 hd (mooreSuspBase 1 d) =
      SmashProduct.basepoint (mooreConeBase 0 d) (mooreConeBase 0 d) := by
  change mooreSmashComulRight 0 hd (reducedSuspensionMooreConeHomeo 1 d _) = _
  rw [reducedSuspensionMooreConeHomeo_basepoint, mooreSmashComulRight_basepoint]

private def smashPinch22 (d : ℕ) :
    C(SmashProduct (MC 0 d) (mcBase 0 d) (MC 0 d) (mcBase 0 d), MooreSphere 4) :=
  (toCMap (sphereSmashHomeo 1 1)).comp
    (SmashProduct.map (moorePinchSphereMapGen 0 d) (moorePinchSphereMapGen_basepoint 0 d)
      (moorePinchSphereMapGen 0 d) (moorePinchSphereMapGen_basepoint 0 d))

private lemma smashPinch22_factor (d : ℕ) :
    smashPinch22 d =
      (toCMap (cubePermHomeo cycle22Perm)).comp
        ((moorePinchSphereMapGen 2 d).comp
          ((toCMap (mooreConeSmashSuspS1Homeo 0 d)).comp
            (SmashProduct.map (ContinuousMap.id (MC 0 d)) (ContinuousMap.id_apply (mcBase 0 d))
              (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
              (ReducedMappingCone.pinch_basepoint _ _)))) := by
  refine SmashProduct.hom_ext fun ⟨c1, c2⟩ ↦ ?_
  change sphereSmashHomeo 1 1 (SmashProduct.map _ _ _ _ (SmashProduct.mk _ _ (c1, c2))) =
    cubePermHomeo cycle22Perm (moorePinchSphereMapGen 2 d (mooreConeSmashSuspS1Homeo 0 d
      (SmashProduct.map _ _ _ _ (SmashProduct.mk _ _ (c1, c2)))))
  rw [SmashProduct.map_mk, SmashProduct.map_mk, ContinuousMap.id_apply]
  induction c1 using ReducedMappingCone.ind with
  | base y1 =>
    induction c2 using ReducedMappingCone.ind with
    | base y2 =>
      rw [moorePinchSphereMapGen_mkBase, SmashProduct.mk_basepoint_left, sphereSmashHomeo_basepoint,
        ReducedMappingCone.pinch_mkBase, SmashProduct.mk_basepoint_right,
        mooreConeSmashSuspS1Homeo_basepoint, moorePinchSphereMapGen_basepoint,
        cubePermHomeo_northPole]
    | cyl q2 =>
      rcases q2 with ⟨u', s2⟩
      rw [moorePinchSphereMapGen_mkBase, SmashProduct.mk_basepoint_left, sphereSmashHomeo_basepoint,
        ReducedMappingCone.pinch_mkCyl, mooreConeSmashSuspS1Homeo_mk_mkBase,
        moorePinchSphereMapGen_mkBase, cubePermHomeo_northPole]
  | cyl q1 =>
    rcases q1 with ⟨t, x1⟩
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective 1 x1
    induction c2 using ReducedMappingCone.ind with
    | base y2 =>
      rw [moorePinchSphereMapGen_mkBase, SmashProduct.mk_basepoint_right,
        sphereSmashHomeo_basepoint, ReducedMappingCone.pinch_mkBase,
        SmashProduct.mk_basepoint_right, mooreConeSmashSuspS1Homeo_basepoint,
        moorePinchSphereMapGen_basepoint, cubePermHomeo_northPole]
    | cyl q2 =>
      rcases q2 with ⟨u', x2⟩
      obtain ⟨w, rfl⟩ := cubeToSphere_surjective 1 x2
      have hw : w = fun _ ↦ w 0 := funext fun i ↦ congrArg w (Subsingleton.elim i 0)
      rw [hw, moorePinchSphereMapGen_mkCyl, moorePinchSphereMapGen_mkCyl, sphereSmashHomeo_mk,
        sphereSmashMap_cubeToSphere, ReducedMappingCone.pinch_mkCyl,
        mooreConeSmashSuspS1Homeo_mk_mkCyl, moorePinchSphereMapGen_mkCyl,
        cubePermHomeo_cubeToSphere]
      congr 1
      funext i
      fin_cases i <;> rfl

/-- Universal unit sign `comulSusp22Sign ∈ {1, -1}` of `comulSusp22 hd` on `H_4`
(`\label{thm:sct-msm-comul-fund}`). -/
def comulSusp22Sign : ℤ :=
  cubePermSign cycle22Perm * sphereSmashSign 1 1

theorem comulSusp22Sign_eq_one_or_neg_one : comulSusp22Sign = 1 ∨ comulSusp22Sign = -1 := by
  dsimp only [comulSusp22Sign]
  rcases cubePermSign_eq_one_or_neg_one cycle22Perm with h1 | h1 <;>
  rcases sphereSmashSign_eq_one_or_neg_one 1 1 with h2 | h2 <;>
  simp [h1, h2]

theorem comulSusp22_fundClass (M : ModuleCat.{0} ℤ) (q : ModuleCat.of ℤ ℤ ⟶ M)
    (μ : M ⊗ M ⟶ M) (hqμ : (λ_ (ModuleCat.of ℤ ℤ)).hom ≫ q = (q ⊗ₘ q) ≫ μ)
    (d : ℕ) (hd : Odd d) (hdM : (d : ℤ) • 𝟙 M = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj M).map
        (TopCat.ofHom (comulSusp22 hd))).hom
      (mooreSuspFundClassCoeff M q 1 d hdM) =
      comulSusp22Sign •
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj M).map
            (TopCat.ofHom (SmashProduct.mk (mooreConeBase 0 d) (mooreConeBase 0 d)))).hom
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
              (TopCat.of (MooreCone 0 d)) (TopCat.of (MooreCone 0 d)) M M 2 2 4 rfl ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map μ).app
              (TopCat.of (MooreCone 0 d) ⊗ TopCat.of (MooreCone 0 d))).hom
            (mooreFundClassGenCoeff M q 0 d hdM ⊗ₜ[ℤ] mooreFundClassGenCoeff M q 0 d hdM))) := by
  have _ : IsIso ((singH M 4).map (TopCat.ofHom (smashPinch22 d))) := by
    rw [smashPinch22_factor d]
    let g := (toCMap (mooreConeSmashSuspS1Homeo 0 d)).comp
      (SmashProduct.map (ContinuousMap.id (MC 0 d)) (ContinuousMap.id_apply (mcBase 0 d))
        (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.pinch_basepoint _ _))
    have _ : IsIso ((singH M 4).map (TopCat.ofHom g)) :=
      isIso_singularHomology_pinchRight_mooreConeSmash M 0 d hd
    have _ : IsIso ((singH M 4).map (TopCat.ofHom (moorePinchSphereMapGen 2 d))) :=
      isIso_singularHomology_moorePinchSphereMapGen M 2 d hdM
    have _ : IsIso ((singH M 4).map (TopCat.ofHom (toCMap (cubePermHomeo cycle22Perm)))) :=
      (singH M 4).map_isIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) _).hom
    change IsIso ((singH M 4).map (TopCat.ofHom
      ((toCMap (cubePermHomeo cycle22Perm)).comp ((moorePinchSphereMapGen 2 d).comp g))))
    rw [TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso
  apply eq_of_isIso_homologyMap (TopCat.ofHom (smashPinch22 d))
  have hhom : ((smashPinch22 d).comp (comulSusp22 hd)).HomotopicRel
      ((toCMap (cubePermHomeo cycle22Perm)).comp (mooreSuspPinchSphere 1 d))
      {mooreSuspBase 1 d} := by
    have hsec := homotopicRel_comp_left
      (pinchRight_comp_mooreSmashComulRight_homotopicRel 0 hd)
      ((toCMap (cubePermHomeo cycle22Perm)).comp (moorePinchSphereMapGen 2 d))
    have hsec' := homotopicRel_comp_right hsec (toCMap (reducedSuspensionMooreConeHomeo 1 d))
      (reducedSuspensionMooreConeHomeo_basepoint 1 d)
    have hL : (((toCMap (cubePermHomeo cycle22Perm)).comp (moorePinchSphereMapGen 2 d)).comp
          (((toCMap (mooreConeSmashSuspS1Homeo 0 d)).comp
            (SmashProduct.map (ContinuousMap.id (MC 0 d)) (ContinuousMap.id_apply (mcBase 0 d))
              (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
              (ReducedMappingCone.pinch_basepoint _ _))).comp (mooreSmashComulRight 0 hd))).comp
          (toCMap (reducedSuspensionMooreConeHomeo 1 d)) =
        (smashPinch22 d).comp (comulSusp22 hd) := by
      rw [smashPinch22_factor d]
      exact ContinuousMap.ext fun _ ↦ rfl
    have hR : (((toCMap (cubePermHomeo cycle22Perm)).comp (moorePinchSphereMapGen 2 d)).comp
          (ContinuousMap.id (MC 2 d))).comp (toCMap (reducedSuspensionMooreConeHomeo 1 d)) =
        (toCMap (cubePermHomeo cycle22Perm)).comp (mooreSuspPinchSphere 1 d) :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [← hL, ← hR]
    exact hsec'
  have hL : ((singH M 4).map (TopCat.ofHom (smashPinch22 d))).hom
        (((singH M 4).map (TopCat.ofHom (comulSusp22 hd))).hom
          (mooreSuspFundClassCoeff M q 1 d hdM)) =
      cubePermSign cycle22Perm • sphereFundClassGenCoeff M q 3 := by
    have hH := homology_eq_of_homotopicRel hhom M 4
    have h1 : ((singH M 4).map (TopCat.ofHom (smashPinch22 d))).hom
          (((singH M 4).map (TopCat.ofHom (comulSusp22 hd))).hom
            (mooreSuspFundClassCoeff M q 1 d hdM)) =
        ((singH M 4).map (TopCat.ofHom (toCMap (cubePermHomeo cycle22Perm)))).hom
          (((singH M 4).map (TopCat.ofHom (mooreSuspPinchSphere 1 d))).hom
            (mooreSuspFundClassCoeff M q 1 d hdM)) := by
      simpa only [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
        LinearMap.comp_apply] using
        congrArg (fun ψ ↦ ψ.hom (mooreSuspFundClassCoeff M q 1 d hdM)) hH
    rw [h1, mooreSuspPinchSphere_mooreSuspFundClassCoeff]
    exact cubePermHomeo_sphereFundClassGenCoeff M q cycle22Perm rfl
  have hR : ((singH M 4).map (TopCat.ofHom (smashPinch22 d))).hom
        (((singH M 4).map (TopCat.ofHom (SmashProduct.mk (mcBase 0 d) (mcBase 0 d)))).hom
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
              (TopCat.of (MC 0 d)) (TopCat.of (MC 0 d)) M M 2 2 4 rfl ≫
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map μ).app
              (TopCat.of (MC 0 d) ⊗ TopCat.of (MC 0 d))).hom
            (mooreFundClassGenCoeff M q 0 d hdM ⊗ₜ[ℤ] mooreFundClassGenCoeff M q 0 d hdM))) =
      sphereSmashSign 1 1 • sphereFundClassGenCoeff M q 3 := by
    have hfac : (smashPinch22 d).comp (SmashProduct.mk (mcBase 0 d) (mcBase 0 d)) =
        (sphereSmashMap 1 1).comp
          ((moorePinchSphereMapGen 0 d).prodMap (moorePinchSphereMapGen 0 d)) := by
      refine ContinuousMap.ext fun ⟨x, y⟩ ↦ ?_
      change sphereSmashHomeo 1 1 (SmashProduct.map _ _ _ _ _) = _
      rw [SmashProduct.map_mk, sphereSmashHomeo_mk]
      rfl
    change ((singH M 4).map (TopCat.ofHom (SmashProduct.mk (mcBase 0 d) (mcBase 0 d))) ≫
      (singH M 4).map (TopCat.ofHom (smashPinch22 d))).hom _ = _
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, hfac, TopCat.ofHom_comp, Functor.map_comp]
    change ((singH M 4).map (TopCat.ofHom (sphereSmashMap 1 1))).hom
      (((singH M 4).map (TopCat.ofHom
        ((moorePinchSphereMapGen 0 d).prodMap (moorePinchSphereMapGen 0 d)))).hom _) = _
    rw [cross_mu_naturality_apply, moorePinchSphereMapGen_mooreFundClassGenCoeff]
    exact sphereSmashMap_coeffCross_eq_sign_smul M q μ hqμ 1 1
  rw [map_zsmul, hL, hR, smul_smul, comulSusp22Sign, mul_assoc]
  rcases sphereSmashSign_eq_one_or_neg_one 1 1 with hs | hs <;> simp [hs]

end ComultiplicationsAndCrossSign

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSmashComul
