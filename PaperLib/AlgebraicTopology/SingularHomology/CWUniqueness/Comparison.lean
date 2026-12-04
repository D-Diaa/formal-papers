module

public import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.CharacteristicMap
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Triple

import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.DiskShifting
import PaperLib.AlgebraicTopology.SingularHomology.EilenbergSteenrod

/-!
# Eilenberg–Steenrod Comparison and Uniqueness on Relative CW Complexes

This module proves the Eilenberg–Steenrod comparison and uniqueness theorems for morphisms
`Φ : HP ⟶ HP'` between ordinary Eilenberg–Steenrod homology theories inducing an isomorphism on
`H_0(pt)`: first via five-lemma propagation on pairs and triples, then inductively on Euclidean
disk–boundary and closed-ball/sphere pairs, arbitrary disjoint unions of disks, consecutive and
base-relative skeletal pairs, finite-dimensional relative CW complexes, spaces of finite CW type,
and arbitrary Hausdorff CW complexes whose sequential skeletal colimit is preserved by both
theories.

## Main declarations

- `TopPair.HomologyPretheory.isIso_homₚ_iff_isIso_hom_of_isEmpty`,
  `TopPair.HomologyPretheory.isIso_homₚ_of_isIso_hom`,
  `TopPair.HomologyPretheory.isIso_hom_fst_of_isIso_hom_snd_of_isIso_homₚ`,
  `TopPair.HomologyPretheory.isIso_homₚ_totalPair_of_triple`: empty-subspace transfer and
  five-lemma comparison theorems for pairs and triples.
- `TopPair.HomologyPretheory.isIso_hom_pUnit`,
  `TopPair.HomologyPretheory.isIso_hom_of_contractibleSpace`,
  `TopPair.HomologyPretheory.isIso_homₚ_diskBoundaryPair`,
  `TopPair.HomologyPretheory.isIso_homₚ_closedBallSpherePair`,
  `TopPair.HomologyPretheory.isIso_homₚ_closedBallSpherePairZero`: Eilenberg–Steenrod comparison on
  points, contractible spaces, and disk–boundary / closed-ball–sphere pairs.
- `TopPair.HomologyPretheory.isIso_homₚ_sigmaDiskPair`,
  `TopPair.HomologyPretheory.isIso_homₚ_skeletonPair`,
  `TopPair.HomologyPretheory.isIso_homₚ_skeletonBasePair`,
  `TopPair.HomologyPretheory.isIso_homₚ_complexBasePair_of_exists_isEmpty_cell`,
  `TopPair.HomologyPretheory.isIso_homₚ_complexBasePair`,
  `TopPair.HomologyPretheory.isIso_hom_cwComplex_of_finiteDimensional`,
  `TopPair.HomologyPretheory.isIso_hom_of_finiteCWType`,
  `TopPair.HomologyPretheory.isIso_hom_cwComplex_of_preservesColimit`: Eilenberg–Steenrod
  uniqueness across disjoint unions of disks, skeletal pairs, finite-dimensional relative CW
  complexes, spaces of finite CW type, and colimit-preserving Hausdorff CW complexes.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Topology Topology.RelCWComplex

universe w v u

/-! ### Eilenberg–Steenrod comparison and uniqueness across disks, skeleta, and CW complexes -/

namespace TopPair.HomologyPretheory

section ComparisonGeneral

private lemma exact₂_of_epi_zero {A : Type u} [Category.{v} A] [Abelian A] {X₁ X₂ : A}
    (f : X₁ ⟶ X₂) [Epi f] :
    (ComposableArrows.mk₂ f (0 : X₂ ⟶ (0 : A))).Exact :=
  ((ShortComplex.exact_iff_epi (ShortComplex.mk f (0 : X₂ ⟶ (0 : A)) comp_zero) rfl).mpr
    inferInstance).exact_toComposableArrows

/-- Empty-subspace transfer for morphisms of homology pretheories: when `P.snd` is empty,
`(Φ.homₚ i).app P` is an isomorphism iff `(Φ.hom i).app P.fst` is. -/
lemma isIso_homₚ_iff_isIso_hom_of_isEmpty {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    {κ : Type*} {c : ComplexShape κ} {HP HP' : HomologyPretheory.{w} A c} (Φ : HP ⟶ HP')
    (P : TopPair.{w}) [IsEmpty P.snd] (i : κ) :
    IsIso ((Φ.homₚ i).app P) ↔ IsIso ((Φ.hom i).app P.fst) := by
  have := HP.isIso_hFstToHₚ_of_isEmpty i P
  have := HP'.isIso_hFstToHₚ_of_isEmpty i P
  have hcomm := Hom.hFstToHₚ_comm HP Φ i P
  exact ⟨fun _ ↦ IsIso.of_isIso_fac_right hcomm.symm, fun _ ↦ IsIso.of_isIso_fac_left hcomm⟩

private lemma isIso_of_five_lemma_mk₄ {A : Type u} [Category.{v} A] [Abelian A]
    {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : A}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃} {f₃ : X₃ ⟶ X₄}
    {g₀ : Y₀ ⟶ Y₁} {g₁ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃} {g₃ : Y₃ ⟶ Y₄}
    (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (α₂ : X₂ ⟶ Y₂) (α₃ : X₃ ⟶ Y₃) (α₄ : X₄ ⟶ Y₄)
    (w₀ : f₀ ≫ α₁ = α₀ ≫ g₀) (w₁ : f₁ ≫ α₂ = α₁ ≫ g₁)
    (w₂ : f₂ ≫ α₃ = α₂ ≫ g₂) (w₃ : f₃ ≫ α₄ = α₃ ≫ g₃)
    (hf₀₁ : (ComposableArrows.mk₂ f₀ f₁).Exact) (hf₁₂ : (ComposableArrows.mk₂ f₁ f₂).Exact)
    (hf₂₃ : (ComposableArrows.mk₂ f₂ f₃).Exact)
    (hg₀₁ : (ComposableArrows.mk₂ g₀ g₁).Exact) (hg₁₂ : (ComposableArrows.mk₂ g₁ g₂).Exact)
    (hg₂₃ : (ComposableArrows.mk₂ g₂ g₃).Exact)
    (hα₀ : Epi α₀) (hα₁ : IsIso α₁) (hα₃ : IsIso α₃) (hα₄ : Mono α₄) :
    IsIso α₂ := by
  let R₁ : ComposableArrows A 4 := ComposableArrows.mk₄ f₀ f₁ f₂ f₃
  let R₂ : ComposableArrows A 4 := ComposableArrows.mk₄ g₀ g₁ g₂ g₃
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₄ α₀ α₁ α₂ α₃ α₄ w₀ w₁ w₂ w₃
  have hR₁ : R₁.Exact :=
    ComposableArrows.exact_of_δ₀ hf₀₁ (ComposableArrows.exact_of_δ₀ hf₁₂ hf₂₃)
  have hR₂ : R₂.Exact :=
    ComposableArrows.exact_of_δ₀ hg₀₁ (ComposableArrows.exact_of_δ₀ hg₁₂ hg₂₃)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ hα₀ hα₁ hα₃ hα₄

section FiveLemmaPairAndTriple

variable {A : Type u} [Category.{v} A] [Abelian A]
  {HP HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)}
  [HP.HasPairSequence] [HP'.HasPairSequence]
  (Φ : HP ⟶ HP')

/-- Five-lemma comparison on a topological pair `P`: if `Φ.hom` is an isomorphism on `P.fst` and
`P.snd` in all degrees, then `Φ.homₚ` is an isomorphism on `P` in all degrees. -/
theorem isIso_homₚ_of_isIso_hom (P : TopPair.{w})
    (hfst : ∀ k : ℕ, IsIso ((Φ.hom k).app P.fst))
    (hsnd : ∀ k : ℕ, IsIso ((Φ.hom k).app P.snd)) (k : ℕ) :
    IsIso ((Φ.homₚ k).app P) := by
  cases k with
  | zero =>
    let R₁ := ComposableArrows.mk₂ ((HP.H 0).map P.map) (HP.hFstToHₚ 0 P)
    let R₂ := ComposableArrows.mk₂ ((HP'.H 0).map P.map) (HP'.hFstToHₚ 0 P)
    let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₂
      ((Φ.hom 0).app P.snd) ((Φ.hom 0).app P.fst) ((Φ.homₚ 0).app P)
      ((Φ.hom 0).naturality P.map) (Hom.hFstToHₚ_comm HP Φ 0 P)
    have := hsnd 0
    exact Abelian.isIso_of_epi_of_isIso φ (HP.exact_fst P 0) (HP'.exact_fst P 0)
      (HP.epi_hFstToHₚ_of_not_rel 0 (by simp) P)
      (HP'.epi_hFstToHₚ_of_not_rel 0 (by simp) P)
      (inferInstanceAs (Epi ((Φ.hom 0).app P.snd))) (hfst 0)
  | succ m =>
    have := hsnd (m + 1)
    have := hfst m
    exact isIso_of_five_lemma_mk₄
      ((Φ.hom (m + 1)).app P.snd) ((Φ.hom (m + 1)).app P.fst) ((Φ.homₚ (m + 1)).app P)
      ((Φ.hom m).app P.snd) ((Φ.hom m).app P.fst)
      ((Φ.hom (m + 1)).naturality P.map) (Hom.hFstToHₚ_comm HP Φ (m + 1) P)
      (Hom.w_app Φ (m + 1) m P) ((Φ.hom m).naturality P.map)
      (HP.exact_fst P (m + 1)) (HP.exact_pair P (m + 1) m rfl) (HP.exact_snd P (m + 1) m rfl)
      (HP'.exact_fst P (m + 1)) (HP'.exact_pair P (m + 1) m rfl) (HP'.exact_snd P (m + 1) m rfl)
      inferInstance (hfst (m + 1)) (hsnd m) inferInstance

/-- Five-lemma comparison on the ambient space `P.fst`: if `Φ.hom` is an isomorphism on `P.snd` and
`Φ.homₚ` is an isomorphism on `P` in all degrees, then `Φ.hom` is an isomorphism on `P.fst` in all
degrees. -/
theorem isIso_hom_fst_of_isIso_hom_snd_of_isIso_homₚ (P : TopPair.{w})
    (hsnd : ∀ k : ℕ, IsIso ((Φ.hom k).app P.snd))
    (hrel : ∀ k : ℕ, IsIso ((Φ.homₚ k).app P)) (k : ℕ) :
    IsIso ((Φ.hom k).app P.fst) := by
  cases k with
  | zero =>
    have := HP.epi_hFstToHₚ_of_not_rel 0 (by simp) P
    have := HP'.epi_hFstToHₚ_of_not_rel 0 (by simp) P
    have := hrel 1
    exact isIso_of_five_lemma_mk₄
      ((Φ.homₚ 1).app P) ((Φ.hom 0).app P.snd) ((Φ.hom 0).app P.fst)
      ((Φ.homₚ 0).app P) (𝟙 (0 : A))
      (Hom.w_app Φ 1 0 P) ((Φ.hom 0).naturality P.map)
      (Hom.hFstToHₚ_comm HP Φ 0 P) (zero_comp.trans comp_zero.symm)
      (HP.exact_snd P 1 0 rfl) (HP.exact_fst P 0) (exact₂_of_epi_zero _)
      (HP'.exact_snd P 1 0 rfl) (HP'.exact_fst P 0) (exact₂_of_epi_zero _)
      inferInstance (hsnd 0) (hrel 0) inferInstance
  | succ m =>
    have := hrel (m + 2)
    have := hsnd m
    exact isIso_of_five_lemma_mk₄
      ((Φ.homₚ (m + 2)).app P) ((Φ.hom (m + 1)).app P.snd) ((Φ.hom (m + 1)).app P.fst)
      ((Φ.homₚ (m + 1)).app P) ((Φ.hom m).app P.snd)
      (Hom.w_app Φ (m + 2) (m + 1) P) ((Φ.hom (m + 1)).naturality P.map)
      (Hom.hFstToHₚ_comm HP Φ (m + 1) P) (Hom.w_app Φ (m + 1) m P)
      (HP.exact_snd P (m + 2) (m + 1) rfl) (HP.exact_fst P (m + 1))
      (HP.exact_pair P (m + 1) m rfl)
      (HP'.exact_snd P (m + 2) (m + 1) rfl) (HP'.exact_fst P (m + 1))
      (HP'.exact_pair P (m + 1) m rfl)
      inferInstance (hsnd (m + 1)) (hrel (m + 1)) (inferInstanceAs (Mono ((Φ.hom m).app P.snd)))

/-- Five-lemma comparison on the total pair of a topological triple `T`: if `Φ.homₚ` is an
isomorphism on both `innerPair.obj T` and `outerPair.obj T` in all degrees, then it is an
isomorphism on `totalPair.obj T` in all degrees. -/
theorem isIso_homₚ_totalPair_of_triple (T : TauCeti.TopTriple.{w})
    (hinner : ∀ k : ℕ, IsIso ((Φ.homₚ k).app (TauCeti.TopTriple.innerPair.obj T)))
    (houter : ∀ k : ℕ, IsIso ((Φ.homₚ k).app (TauCeti.TopTriple.outerPair.obj T)))
    (k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.TopTriple.totalPair.obj T)) := by
  open TauCeti.TopTriple in
  cases k with
  | zero =>
    have := HP.epi_map_totalToOuter_of_not_rel 0 (by simp) T
    have := HP'.epi_map_totalToOuter_of_not_rel 0 (by simp) T
    have := houter 1
    exact isIso_of_five_lemma_mk₄
      ((Φ.homₚ 1).app (outerPair.obj T)) ((Φ.homₚ 0).app (innerPair.obj T))
      ((Φ.homₚ 0).app (totalPair.obj T)) ((Φ.homₚ 0).app (outerPair.obj T)) (𝟙 (0 : A))
      (Hom.tripleδ_comm HP Φ 1 0 T) ((Φ.homₚ 0).naturality (innerToTotal.app T))
      ((Φ.homₚ 0).naturality (totalToOuter.app T)) (zero_comp.trans comp_zero.symm)
      (HP.exact_triple_inner 1 0 rfl T) (HP.exact_triple_total 0 T) (exact₂_of_epi_zero _)
      (HP'.exact_triple_inner 1 0 rfl T) (HP'.exact_triple_total 0 T) (exact₂_of_epi_zero _)
      inferInstance (hinner 0) (houter 0) inferInstance
  | succ m =>
    have := houter (m + 2)
    have := hinner m
    exact isIso_of_five_lemma_mk₄
      ((Φ.homₚ (m + 2)).app (outerPair.obj T)) ((Φ.homₚ (m + 1)).app (innerPair.obj T))
      ((Φ.homₚ (m + 1)).app (totalPair.obj T)) ((Φ.homₚ (m + 1)).app (outerPair.obj T))
      ((Φ.homₚ m).app (innerPair.obj T))
      (Hom.tripleδ_comm HP Φ (m + 2) (m + 1) T)
      ((Φ.homₚ (m + 1)).naturality (innerToTotal.app T))
      ((Φ.homₚ (m + 1)).naturality (totalToOuter.app T))
      (Hom.tripleδ_comm HP Φ (m + 1) m T)
      (HP.exact_triple_inner (m + 2) (m + 1) rfl T)
      (HP.exact_triple_total (m + 1) T) (HP.exact_triple_outer (m + 1) m rfl T)
      (HP'.exact_triple_inner (m + 2) (m + 1) rfl T)
      (HP'.exact_triple_total (m + 1) T) (HP'.exact_triple_outer (m + 1) m rfl T)
      inferInstance (hinner (m + 1)) (houter (m + 1)) inferInstance

end FiveLemmaPairAndTriple

section ComparisonDisks

variable {A : Type u} [Category.{v} A] [Abelian A]
  {HP HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)}
  [HP.IsEilenbergSteenrod] [HP'.IsEilenbergSteenrod]
  (Φ : HP ⟶ HP') (hpt : IsIso ((Φ.hom 0).app (TopCat.of PUnit.{w + 1})))

include hpt

/-- If `Φ` is an isomorphism on `H_0(pt)`, then `(Φ.hom k).app (TopCat.of PUnit)` is an isomorphism
in every degree `k : ℕ`. -/
theorem isIso_hom_pUnit (k : ℕ) :
    IsIso ((Φ.hom k).app (TopCat.of PUnit.{w + 1})) := by
  cases k with
  | zero => exact hpt
  | succ m =>
    exact IsZero.isIso
      (HP.isZero_pUnit_of_gt_zero (m + 1) (Nat.succ_ne_zero m))
      (HP'.isZero_pUnit_of_gt_zero (m + 1) (Nat.succ_ne_zero m)) _

/-- If `Φ` is an isomorphism on `H_0(pt)`, then `(Φ.hom k).app (TopCat.of K)` is an isomorphism on
every contractible space `K` in every degree `k : ℕ`. -/
theorem isIso_hom_of_contractibleSpace (K : Type w) [TopologicalSpace K] [ContractibleSpace K]
    (k : ℕ) : IsIso ((Φ.hom k).app (TopCat.of K)) := by
  let π : TopCat.of K ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const K PUnit.unit)
  have := HP.isIso_H_pUnit_of_contractibleSpace π k
  have := HP'.isIso_H_pUnit_of_contractibleSpace π k
  have := isIso_hom_pUnit Φ hpt k
  exact IsIso.of_isIso_fac_right ((Φ.hom k).naturality π).symm

/-- Eilenberg–Steenrod comparison on disk–boundary pairs: if `(Φ.hom 0).app (TopCat.of PUnit)` is
an isomorphism, then `(Φ.homₚ k).app (diskBoundaryPair d)` is an isomorphism for all `d, k : ℕ`. -/
theorem isIso_homₚ_diskBoundaryPair :
    ∀ d k : ℕ, IsIso ((Φ.homₚ k).app (TauCeti.diskBoundaryPair.{w} d))
  | 0, k =>
    (isIso_homₚ_iff_isIso_hom_of_isEmpty Φ (TauCeti.diskBoundaryPair.{w} 0) k).mpr
      (isIso_hom_of_contractibleSpace Φ hpt (TopCat.disk.{w} 0) k)
  | 1, k => by
    refine isIso_homₚ_of_isIso_hom Φ (TauCeti.diskBoundaryPair.{w} 1)
      (fun j ↦ isIso_hom_of_contractibleSpace Φ hpt (TopCat.disk.{w} 1) j) (fun j ↦ ?_) k
    let eS := sigmaBoolObjIsoBiprod (HP.H j) (TopCat.of PUnit.{w + 1})
    let eS' := sigmaBoolObjIsoBiprod (HP'.H j) (TopCat.of PUnit.{w + 1})
    have := isIso_hom_pUnit Φ hpt j
    have hsq := sigmaBoolObjIsoBiprod_naturality (Φ.hom j) (TopCat.of PUnit.{w + 1})
    have hiso_biprod : IsIso (biprod.map ((Φ.hom j).app (TopCat.of PUnit.{w + 1}))
        ((Φ.hom j).app (TopCat.of PUnit.{w + 1}))) :=
      ⟨biprod.map (inv ((Φ.hom j).app (TopCat.of PUnit.{w + 1})))
        (inv ((Φ.hom j).app (TopCat.of PUnit.{w + 1}))),
        biprod.hom_ext' _ _ (biprod.hom_ext _ _ (by simp) (by simp))
          (biprod.hom_ext _ _ (by simp) (by simp)),
        biprod.hom_ext' _ _ (biprod.hom_ext _ _ (by simp) (by simp))
          (biprod.hom_ext _ _ (by simp) (by simp))⟩
    have : IsIso ((Φ.hom j).app (TopCat.of (Σ _ : ULift.{w} Bool, PUnit.{w + 1}))) := by
      rw [← hsq] at hiso_biprod
      have := IsIso.of_isIso_comp_left eS.inv
        ((Φ.hom j).app (TopCat.of (Σ _ : ULift.{w} Bool, PUnit.{w + 1})) ≫ eS'.hom)
      exact IsIso.of_isIso_comp_right _ eS'.hom
    change IsIso ((Φ.hom j).app (TopCat.diskBoundary.{w} 1))
    exact IsIso.of_isIso_fac_right ((Φ.hom j).naturality diskBoundaryOneIso.hom).symm
  | m + 2, k => by
    have ih := fun j ↦ isIso_homₚ_diskBoundaryPair (m + 1) j
    let Q := TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1)
    have : Subsingleton Q.snd := TauCeti.instSubsingletonSphereCWSkeletonSnd m
    have : Nonempty Q.snd := TauCeti.instNonemptySphereCWSkeletonSnd m
    have : ContractibleSpace Q.snd := inferInstance
    have hiso_Q : ∀ j : ℕ, IsIso ((Φ.homₚ j).app Q) := fun j ↦ by
      let u := (TauCeti.sigmaUniquePairIso (cell (TauCeti.sphereCWSet.{w} m) (m + 1))
          (TauCeti.diskBoundaryPair.{w} (m + 1))).hom ≫
        (TauCeti.sigmaDiskPairIsoSigma (cell (TauCeti.sphereCWSet.{w} m) (m + 1)) (m + 1)).inv ≫
        TauCeti.characteristicPairMap (TauCeti.sphereCWSet.{w} m) (m + 1)
      have := TauCeti.isIso_Hₚ_map_characteristicPairMap (TauCeti.sphereCWSet.{w} m) HP (m + 1) j
      have := TauCeti.isIso_Hₚ_map_characteristicPairMap (TauCeti.sphereCWSet.{w} m) HP' (m + 1) j
      have : IsIso ((HP.Hₚ j).map u) := by
        dsimp only [u]
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        infer_instance
      have : IsIso ((HP'.Hₚ j).map u) := by
        dsimp only [u]
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        infer_instance
      have := ih j
      exact IsIso.of_isIso_fac_left ((Φ.homₚ j).naturality u)
    have hiso_Q_fst : ∀ j : ℕ, IsIso ((Φ.hom j).app Q.fst) := fun j ↦
      isIso_hom_fst_of_isIso_hom_snd_of_isIso_homₚ Φ Q
        (fun l ↦ isIso_hom_of_contractibleSpace Φ hpt Q.snd l) hiso_Q j
    have hiso_bdry : ∀ j : ℕ, IsIso ((Φ.hom j).app (TopCat.diskBoundary.{w} (m + 2))) := fun j ↦ by
      have := hiso_Q_fst j
      exact IsIso.of_isIso_fac_left ((Φ.hom j).naturality (TauCeti.sphereCWSkeletonFstIso m).hom)
    exact isIso_homₚ_of_isIso_hom Φ (TauCeti.diskBoundaryPair.{w} (m + 2))
      (fun j ↦ isIso_hom_of_contractibleSpace Φ hpt (TopCat.disk.{w} (m + 2)) j) hiso_bdry k

/-- Eilenberg–Steenrod comparison on `TauCeti.closedBallSpherePair d`. -/
theorem isIso_homₚ_closedBallSpherePair (d k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.closedBallSpherePair.{w} d)) := by
  have := isIso_homₚ_diskBoundaryPair Φ hpt d k
  exact IsIso.of_isIso_fac_left
    ((Φ.homₚ k).naturality (TauCeti.diskBoundaryPairIsoClosedBallSphere.{w} d).hom)

end ComparisonDisks

section ComparisonDisksZero

variable {A : Type u} [Category.{v} A] [Abelian A]
  {HP HP' : HomologyPretheory.{0} A (ComplexShape.down ℕ)}
  [HP.IsEilenbergSteenrod] [HP'.IsEilenbergSteenrod]
  (Φ : HP ⟶ HP') (hpt : IsIso ((Φ.hom 0).app (TopCat.of PUnit)))

include hpt

/-- Eilenberg–Steenrod comparison on `TauCeti.closedBallSpherePairZero d`. -/
theorem isIso_homₚ_closedBallSpherePairZero (d k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.closedBallSpherePairZero d)) := by
  have := isIso_homₚ_diskBoundaryPair Φ hpt d k
  exact IsIso.of_isIso_fac_left
    ((Φ.homₚ k).naturality (TauCeti.diskBoundaryPairIsoClosedBallSphereZero d).hom)

end ComparisonDisksZero

end ComparisonGeneral

section ComparisonCW

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] [AB4OfSize.{w} A]
  {HP HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)}
  [HP.IsEilenbergSteenrod] [HP'.IsEilenbergSteenrod]
  (Φ : HP ⟶ HP') (hpt : IsIso ((Φ.hom 0).app (TopCat.of PUnit.{w + 1})))

include hpt

/-- Eilenberg–Steenrod comparison on arbitrary disjoint unions of disks
`TauCeti.sigmaDiskPair J d`. -/
theorem isIso_homₚ_sigmaDiskPair (J : Type w) (d k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.sigmaDiskPair J d)) := by
  let P : J → TopPair.{w} := fun _ ↦ TauCeti.diskBoundaryPair.{w} d
  have hisoP : ∀ j : J, IsIso ((Φ.homₚ k).app (P j)) :=
    fun _ ↦ isIso_homₚ_diskBoundaryPair Φ hpt d k
  have hsq : Limits.Sigma.map (fun j ↦ (Φ.homₚ k).app (P j)) ≫
      Sigma.desc (fun j ↦ (HP'.Hₚ k).map (TopPair.sigmaι P j)) =
      Sigma.desc (fun j ↦ (HP.Hₚ k).map (TopPair.sigmaι P j)) ≫
        (Φ.homₚ k).app (TopPair.sigma P) :=
    Limits.Sigma.hom_ext _ _ fun j ↦
      (Limits.Sigma.ι_map_assoc _ _ _).trans <|
        (((Φ.homₚ k).app (P j)) ≫= Sigma.ι_comp_desc _ j).trans <|
          ((Φ.homₚ k).naturality (TopPair.sigmaι P j)).symm.trans
            ((Sigma.ι_comp_desc (fun j ↦ (HP.Hₚ k).map (TopPair.sigmaι P j)) j =≫
              (Φ.homₚ k).app (TopPair.sigma P)).symm.trans (Category.assoc _ _ _))
  have : IsIso (Limits.Sigma.map fun j ↦ (Φ.homₚ k).app (P j)) :=
    ⟨Limits.Sigma.map fun j ↦ @inv _ _ _ _ ((Φ.homₚ k).app (P j)) (hisoP j),
      Limits.Sigma.hom_ext _ _ fun j ↦ by
        have := hisoP j
        simp,
      Limits.Sigma.hom_ext _ _ fun j ↦ by
        have := hisoP j
        simp⟩
  have := HP.isIso_sigmaDesc_Hₚ P k
  have := HP'.isIso_sigmaDesc_Hₚ P k
  have : IsIso ((Φ.homₚ k).app (TopPair.sigma P)) :=
    IsIso.of_isIso_fac_left hsq.symm
  exact IsIso.of_isIso_fac_right
    ((Φ.homₚ k).naturality (TauCeti.sigmaDiskPairIsoSigma J d).hom).symm

/-- Eilenberg–Steenrod comparison on consecutive skeletal pairs `(C^m, C^{m-1})` of any relative
CW complex in a Hausdorff space. -/
theorem isIso_homₚ_skeletonPair {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
    (C : Set X) [RelCWComplex C D] (m k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.skeletonPair C m)) := by
  have := isIso_homₚ_sigmaDiskPair Φ hpt (cell C m) m k
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap C HP m k
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap C HP' m k
  exact IsIso.of_isIso_fac_left ((Φ.homₚ k).naturality (TauCeti.characteristicPairMap C m))

/-- Eilenberg–Steenrod comparison on base-relative skeletal pairs `(C^m, D)` of any relative CW
complex in a Hausdorff space. -/
theorem isIso_homₚ_skeletonBasePair {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
    (C : Set X) [RelCWComplex C D] :
    ∀ m k : ℕ, IsIso ((Φ.homₚ k).app (TauCeti.skeletonBasePair C m))
  | 0, k => by
    have := isIso_homₚ_skeletonPair Φ hpt C 0 k
    have h0 : TauCeti.skeletonBasePair C 0 = TauCeti.skeletonPair C 0 := rfl
    rwa [h0]
  | m + 1, k =>
    isIso_homₚ_totalPair_of_triple Φ (TauCeti.skeletonBaseTriple C m)
      (fun j ↦ isIso_homₚ_skeletonBasePair C m j)
      (fun j ↦ isIso_homₚ_skeletonPair Φ hpt C (m + 1) j) k

/-- Eilenberg–Steenrod comparison on relative CW pairs `(C, D)` with no cells above some dimension
`M`. -/
theorem isIso_homₚ_complexBasePair_of_exists_isEmpty_cell {X : Type w} [TopologicalSpace X]
    [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
    (hfin : ∃ M : ℕ, ∀ m ≥ M, IsEmpty (cell C m)) (k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.complexBasePair C)) := by
  obtain ⟨M, hM⟩ := hfin
  have heq : (skeletonLT C ((M + 1 : ℕ) : ℕ∞) : Set X) = C :=
    TauCeti.skeletonLT_eq_complex_of_isEmpty_cell C (M + 1)
      fun m hm ↦ hM m (Nat.le_of_succ_le hm)
  have : IsIso (TauCeti.skeletonBasePairToComplex C M) :=
    TauCeti.isIso_skeletonBasePairToComplex_of_eq C M heq
  have := isIso_homₚ_skeletonBasePair Φ hpt C M k
  exact IsIso.of_isIso_fac_left ((Φ.homₚ k).naturality (TauCeti.skeletonBasePairToComplex C M))

/-- Eilenberg–Steenrod comparison on finite-dimensional relative CW pairs `(C, D)`. -/
theorem isIso_homₚ_complexBasePair {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
    (C : Set X) [RelCWComplex C D] [RelCWComplex.FiniteDimensional C] (k : ℕ) :
    IsIso ((Φ.homₚ k).app (TauCeti.complexBasePair C)) :=
  isIso_homₚ_complexBasePair_of_exists_isEmpty_cell Φ hpt C
    (Filter.eventually_atTop.mp RelCWComplex.FiniteDimensional.eventually_isEmpty_cell) k

/-- Eilenberg–Steenrod comparison on finite-dimensional absolute Hausdorff CW complexes. -/
theorem isIso_hom_cwComplex_of_finiteDimensional {X : Type w} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [RelCWComplex.FiniteDimensional C] (k : ℕ) :
    IsIso ((Φ.hom k).app (TopCat.of C)) :=
  (isIso_homₚ_iff_isIso_hom_of_isEmpty Φ (TauCeti.complexBasePair C) k).mp
    (isIso_homₚ_complexBasePair Φ hpt C k)

/-- Eilenberg–Steenrod uniqueness on spaces of finite CW type: for every space `Y` with
`[TauCeti.FiniteCWType Y]`, `(Φ.hom k).app (TopCat.of Y)` is an isomorphism in every degree `k`. -/
theorem isIso_hom_of_finiteCWType (Y : Type w) [TopologicalSpace Y] [TauCeti.FiniteCWType Y]
    (k : ℕ) : IsIso ((Φ.hom k).app (TopCat.of Y)) := by
  obtain ⟨Z, hTopZ, hT2Z, C, hCWC, hFinC, ⟨e⟩⟩ := TauCeti.FiniteCWType.exists_homotopyEquiv (X := Y)
  have := isIso_hom_cwComplex_of_finiteDimensional Φ hpt C k
  have := HP.isIso_H_map_of_homotopyEquiv e k
  have := HP'.isIso_H_map_of_homotopyEquiv e k
  exact IsIso.of_isIso_fac_right ((Φ.hom k).naturality (TopCat.ofHom e.toFun)).symm

/-- Eilenberg–Steenrod comparison on arbitrary Hausdorff CW complexes via sequential colimit
preservation: when both `HP.H k` and `HP'.H k` preserve the colimit of `TauCeti.skeletonFunctor C`,
`(Φ.hom k).app (TopCat.of C)` is an isomorphism. -/
theorem isIso_hom_cwComplex_of_preservesColimit {X : Type w} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] (k : ℕ)
    [PreservesColimit (TauCeti.skeletonFunctor C) (HP.H k)]
    [PreservesColimit (TauCeti.skeletonFunctor C) (HP'.H k)] :
    IsIso ((Φ.hom k).app (TopCat.of C)) := by
  have hiso_skel : ∀ j : ℕ, IsIso ((Φ.hom k).app ((TauCeti.skeletonFunctor C).obj j)) := by
    intro j
    cases j with
    | zero =>
      have : IsEmpty ((TauCeti.skeletonFunctor C).obj 0) :=
        inferInstanceAs (IsEmpty (TauCeti.complexBasePair C).snd)
      exact IsZero.isIso
        (HP.isZero_H_of_isEmpty _ k) (HP'.isZero_H_of_isEmpty _ k) _
    | succ m =>
      have : IsEmpty (TauCeti.skeletonBasePair C m).snd :=
        inferInstanceAs (IsEmpty (TauCeti.complexBasePair C).snd)
      exact (isIso_homₚ_iff_isIso_hom_of_isEmpty Φ (TauCeti.skeletonBasePair C m) k).mp
        (isIso_homₚ_skeletonBasePair Φ hpt C m k)
  let α : TauCeti.skeletonFunctor C ⋙ HP.H k ⟶ TauCeti.skeletonFunctor C ⋙ HP'.H k :=
    Functor.whiskerLeft (TauCeti.skeletonFunctor C) (Φ.hom k)
  have : ∀ j : ℕ, IsIso (α.app j) := hiso_skel
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have hc₁ : IsColimit ((HP.H k).mapCocone (TauCeti.skeletonCocone C)) :=
    isColimitOfPreserves (HP.H k) (TauCeti.isColimitSkeletonCocone C)
  have hc₂ : IsColimit ((HP'.H k).mapCocone (TauCeti.skeletonCocone C)) :=
    isColimitOfPreserves (HP'.H k) (TauCeti.isColimitSkeletonCocone C)
  have hc₁' : IsColimit ((Cocone.precompose (asIso α).hom).obj
      ((HP'.H k).mapCocone (TauCeti.skeletonCocone C))) :=
    (IsColimit.precomposeHomEquiv (asIso α)
      ((HP'.H k).mapCocone (TauCeti.skeletonCocone C))).symm hc₂
  let eColim : ((HP.H k).mapCocone (TauCeti.skeletonCocone C)).pt ≅
      ((HP'.H k).mapCocone (TauCeti.skeletonCocone C)).pt :=
    hc₁.coconePointUniqueUpToIso hc₁'
  have he : eColim.hom = (Φ.hom k).app (TopCat.of C) := by
    refine hc₁.hom_ext fun j ↦ ?_
    have hfac := hc₁.comp_coconePointUniqueUpToIso_hom hc₁' j
    dsimp only [eColim, Functor.mapCocone_pt, Functor.mapCocone_ι_app,
      Cocone.precompose_obj_pt, Cocone.precompose_obj_ι, NatTrans.comp_app,
      asIso_hom, α, Functor.whiskerLeft_app] at hfac ⊢
    exact hfac.trans ((Φ.hom k).naturality ((TauCeti.skeletonCocone C).ι.app j)).symm
  rw [← he]
  exact eColim.isIso_hom

end ComparisonCW

end TopPair.HomologyPretheory
