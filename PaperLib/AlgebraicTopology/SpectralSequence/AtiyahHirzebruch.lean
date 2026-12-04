/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.FilteredPretheory
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.HomologyPretheory
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import Mathlib.Algebra.Category.ModuleCat.AB
import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.CharacteristicMap
import PaperLib.AlgebraicTopology.SingularHomology.EilenbergSteenrod
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

/-!
# The Atiyah–Hirzebruch Spectral Sequence on CW Complexes

Specializing the filtered-space Verdier spectral object of
`PaperLib.AlgebraicTopology.SpectralSequence.FilteredPretheory` to the skeletal filtration
`TauCeti.preimageSkeleton C Subtype.val` of a CW complex `C ⊆ B` in a Hausdorff space `B` yields,
under standard Lean axioms, the functorial Atiyah–Hirzebruch homological spectral sequence
`PaperLib.AlgebraicTopology.SpectralSequence.atiyahHirzebruchSpectralSequence` (`r₀ = 1`).
Combining `AB4`-free coproduct additivity on Euclidean disk–boundary pairs with integer disk–sphere
dimension shifting identifies the cellular `E^1` page with `∐ _ : cell C p, K_q(pt)`,
establishes strong convergence on finite-dimensional CW complexes, proves point-concentrated and
even-degree parity collapse, gives the pretheory comparison theorem, and exhibits concrete
`[Nontrivial]` and `IsZero` witnesses on `S^2`.

## Main definitions

All definitions and results below live in `PaperLib.AlgebraicTopology.SpectralSequence`:

- `preimageSkeletonPairIsoSkeletonPair`: canonical isomorphism between consecutive skeletal
  filtration pairs and `TauCeti.skeletonPair C p`.
- `atiyahHirzebruchSpectralObject`, `atiyahHirzebruchSpectralObjectMap`,
  `atiyahHirzebruchSpectralSequence`, `atiyahHirzebruchSpectralSequenceMap`,
  `atiyahHirzebruchAbutmentIso`: Atiyah–Hirzebruch Verdier spectral object and `E^1` homological
  spectral sequence of a CW complex, functorial pretheory maps, and canonical abutment isomorphism.
- `atiyahHirzebruchPageXIsoGradedOfEqUniv`, `atiyahHirzebruchPageXIsoGradedOfIsEmptyCell`,
  `atiyahHirzebruchFirstPageXIso`: strong convergence and cellular `E^1` identification
  `E^1_{p, q} ≅ ∐ _ : cell C p, K_q(pt)`.
- `atiyahHirzebruchSecondPageXIsoOfPointConcentrated`,
  `atiyahHirzebruchSecondPageXIsoOfPointConcentratedOfIsEmptyCell`,
  `atiyahHirzebruchPageXIsoFirstPageOfEven`: point-concentrated `E^2` abutment isomorphism and
  even-degree parity survival from `E^1`.
- `atiyahHirzebruchHomIsoOfIsIsoPUnit`, `atiyahHirzebruchHomIsoOfIsIsoPUnitOfIsEmptyCell`:
  canonical comparison isomorphism on finite-dimensional CW complexes.
- `evenShiftedIntTheory`: degree-`2` shifted integral singular homology extraordinary pretheory.

## Main results

- `isIso_sigmaDesc_diskBoundaryPair`: `AB4`-free additivity of relative homology on disjoint unions
  of Euclidean disk–boundary pairs.
- `isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg`,
  `isZero_atiyahHirzebruchAbutmentFiltration_neg_one`,
  `isIso_atiyahHirzebruchAbutmentFiltrationIota_of_eq_univ`,
  `preimageSkeleton_eq_univ_of_isEmpty_cell`,
  `isIso_atiyahHirzebruchAbutmentFiltrationIota_of_isEmpty_cell`: negative-column vanishing and
  finite-dimensional filtration stabilization.
- `isZero_atiyahHirzebruch_firstPage_of_ne`,
  `atiyahHirzebruch_d_eq_zero_of_pointConcentrated`,
  `isZero_atiyahHirzebruch_firstPage_of_odd`, `atiyahHirzebruch_d_eq_zero_of_even`,
  `atiyahHirzebruchPageXIsoFirstPageOfEven_one`: point-concentrated collapse at `E^2` and
  even-degree parity collapse at `E^1`.
- `isIso_atiyahHirzebruchSpectralSequenceMap_of_isIso_pUnit`,
  `isIso_hom_cwComplex_of_isIso_pUnit`, `isIso_hom_cwComplex_of_isIso_pUnit_of_isEmpty_cell`:
  comparison theorem across AHSS pages (`r ≥ 1`) and finite-dimensional CW complexes for morphisms
  inducing an isomorphism on `PUnit`.
- `nontrivial_ahss_sphereTwo_zero_two`, `nontrivial_ahss_sphereTwo_two_two`,
  `isZero_ahss_sphereTwo_of_odd`: positive `[Nontrivial]` and negative (`IsZero`) AHSS witnesses
  on `S^2`.

## References

- M. F. Atiyah and F. Hirzebruch, *Vector bundles and homogeneous spaces*, Proc. Sympos. Pure
  Math., vol. 3, Amer. Math. Soc., Providence, RI, 1961, pp. 7–38,
  `doi:10.1090/pspum/003/0139181`.
- J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Univ. Press, 2000,
  `doi:10.1017/cbo9780511626289`.
- J. F. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate Studies in Mathematics,
  vol. 35, Amer. Math. Soc., Providence, RI, 2001, `doi:10.1090/gsm/035`, `ISBN 0-8218-2160-1`,
  `MR1841974`.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Metric Set Topology Topology.RelCWComplex
open CategoryTheory.Abelian TauCeti TopPair TopPair.HomologyPretheory

universe w v u

namespace PaperLib.AlgebraicTopology.SpectralSequence

/-! ### `AB4`-free additivity on disjoint unions of Euclidean disk–boundary pairs -/

section SigmaDiskAdditivity

private lemma isIso_sigmaDesc_topCat {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    {J : Type w} (G : TopCat.{w} ⥤ A) [PreservesColimitsOfShape (Discrete J) G]
    (X : J → TopCat.{w}) : IsIso (Sigma.desc fun j ↦ G.map (TopCat.sigmaι X j)) := by
  have hc := isColimitCofanMkObjOfIsColimit G X _ (TopCat.sigmaCofanIsColimit X)
  refine ⟨Cofan.IsColimit.desc hc (Sigma.ι fun j ↦ G.obj (X j)),
    Limits.Sigma.hom_ext _ _ fun j ↦ ?_, Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_⟩
  · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]; exact Cofan.IsColimit.fac hc _ j
  · rw [Cofan.IsColimit.fac_assoc, Sigma.ι_comp_desc]; exact (Category.comp_id _).symm

private lemma retract_iso_sigmaDesc {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]
    {J : Type w} {X₀ X₁ Y₀ Y₁ : A} (i₀ : X₀ ⟶ X₁) (r₀ : X₁ ⟶ X₀) (hi₀ : i₀ ≫ r₀ = 𝟙 X₀)
    (i₁ : Y₀ ⟶ Y₁) (r₁ : Y₁ ⟶ Y₀) (hi₁ : i₁ ≫ r₁ = 𝟙 Y₀) (hmono : Mono i₁)
    (dX : (∐ fun _ : J ↦ X₁) ⟶ Y₁) (hdX : IsIso dX) (d₀ : (∐ fun _ : J ↦ X₀) ⟶ Y₀)
    (hcomm_i : Limits.Sigma.map (fun _ : J ↦ i₀) ≫ dX = d₀ ≫ i₁)
    (hcomm_p : Limits.Sigma.map (fun _ : J ↦ r₀ ≫ i₀) ≫ dX = dX ≫ (r₁ ≫ i₁)) : IsIso d₀ := by
  have : Mono i₁ := hmono; have : IsIso dX := hdX
  have hr_comm : dX ≫ r₁ = Limits.Sigma.map (fun _ : J ↦ r₀) ≫ d₀ := by
    rw [← cancel_mono i₁, Category.assoc, ← hcomm_p, Category.assoc, ← hcomm_i, ← Category.assoc]
    congr 1; exact Limits.Sigma.hom_ext _ _ fun _ ↦ by
      rw [Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Category.assoc]
  refine ⟨i₁ ≫ inv dX ≫ Limits.Sigma.map (fun _ : J ↦ r₀), ?_, ?_⟩
  · rw [← Category.assoc, ← hcomm_i, Category.assoc, IsIso.hom_inv_id_assoc]
    exact Limits.Sigma.hom_ext _ _ fun _ ↦ by
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, hi₀,
        Category.id_comp, Category.comp_id]
  · have hinv : inv dX ≫ Limits.Sigma.map (fun _ : J ↦ r₀) ≫ d₀ = r₁ := by
      rw [IsIso.inv_comp_eq, hr_comm]
    rw [Category.assoc, Category.assoc, hinv, hi₁]

private lemma split_pairδ_retraction {A : Type u} [Category.{v} A] [Abelian A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ)) [K.HasPairSequence]
    (Q : TopPair.{w}) (n : ℤ) (σ : Q.fst ⟶ Q.snd)
    (hsec_n : (K.H n).map σ ≫ (K.H n).map Q.map = 𝟙 _)
    (hsec_nm1 : (K.H (n - 1)).map σ ≫ (K.H (n - 1)).map Q.map = 𝟙 _) :
    Mono ((K.δ n (n - 1)).app Q : (K.Hₚ n).obj Q ⟶ (K.H (n - 1)).obj Q.snd) ∧
      ∃ r : (K.H (n - 1)).obj Q.snd ⟶ (K.Hₚ n).obj Q,
        ((K.δ n (n - 1)).app Q : (K.Hₚ n).obj Q ⟶ (K.H (n - 1)).obj Q.snd) ≫ r = 𝟙 _ ∧
          r ≫ ((K.δ n (n - 1)).app Q : (K.Hₚ n).obj Q ⟶ (K.H (n - 1)).obj Q.snd) =
            𝟙 _ - (K.H (n - 1)).map Q.map ≫ (K.H (n - 1)).map σ := by
  let δQ : (K.Hₚ n).obj Q ⟶ (K.H (n - 1)).obj Q.snd := (K.δ n (n - 1)).app Q
  have : Epi ((K.H n).map Q.map) := epi_of_epi_fac hsec_n
  have hf : K.hFstToHₚ n Q = 0 := by
    rw [← cancel_epi ((K.H n).map Q.map), comp_zero]; exact (K.exact_fst Q n).toIsComplex.zero 0
  have hrel : (ComplexShape.down ℤ).Rel n (n - 1) := by change (n - 1) + 1 = n; lia
  have hmono : Mono δQ := ((K.exact_pair Q n (n - 1) hrel).exact 0).mono_g hf
  have hzero : δQ ≫ (K.H (n - 1)).map Q.map = 0 :=
    (K.exact_snd Q n (n - 1) hrel).toIsComplex.zero 0
  let S : ShortComplex A := ShortComplex.mk δQ ((K.H (n - 1)).map Q.map) hzero
  have hex : S.Exact := (K.exact_snd Q n (n - 1) hrel).exact 0
  have : Mono S.f := hmono
  let hker := hex.fIsKernel
  let p := 𝟙 ((K.H (n - 1)).obj Q.snd) - (K.H (n - 1)).map Q.map ≫ (K.H (n - 1)).map σ
  have hp : p ≫ S.g = 0 := by
    change p ≫ (K.H (n - 1)).map Q.map = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsec_nm1, Category.comp_id,
      sub_self]
  let r := hker.lift (KernelFork.ofι p hp)
  have hr_δ : r ≫ δQ = p := hker.fac (KernelFork.ofι p hp) WalkingParallelPair.zero
  have hδ_r : δQ ≫ r = 𝟙 _ := by
    rw [← cancel_mono δQ, Category.assoc, hr_δ, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, reassoc_of% hzero, zero_comp, sub_zero]
  exact ⟨hmono, r, hδ_r, hr_δ⟩

/-- Additivity of relative homology on arbitrary disjoint unions of Euclidean disk–boundary pairs
`TauCeti.diskBoundaryPair d`, without requiring `AB4`. -/
theorem isIso_sigmaDesc_diskBoundaryPair {A : Type u} [Category.{v} A] [Abelian A]
    [HasCoproducts.{w} A] (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))
    [K.IsHomotopyInvariant] [K.IsAdditive] [K.HasPairSequence] (J : Type w) (d : ℕ) (n : ℤ) :
    IsIso (Sigma.desc fun j : J ↦
      (K.Hₚ n).map (TopPair.sigmaι (fun _ : J ↦ TauCeti.diskBoundaryPair.{w} d) j)) := by
  cases d with
  | zero =>
    let P := TauCeti.diskBoundaryPair.{w} 0
    have : IsEmpty (TopPair.sigma (fun _ : J ↦ P)).snd := ⟨fun ⟨_, s⟩ ↦ isEmptyElim s⟩
    have := K.isIso_hFstToHₚ_of_isEmpty n P
    have := K.isIso_hFstToHₚ_of_isEmpty n (TopPair.sigma (fun _ : J ↦ P))
    let dFst : (∐ fun _ : J ↦ (K.H n).obj P.fst) ⟶
        (K.H n).obj (TopPair.sigma (fun _ : J ↦ P)).fst :=
      Sigma.desc fun j : J ↦ (K.H n).map (TopPair.Hom.fst (TopPair.sigmaι (fun _ : J ↦ P) j))
    have : IsIso dFst := isIso_sigmaDesc_topCat (K.H n) (fun _ : J ↦ P.fst)
    have : IsIso (Limits.Sigma.map fun _ : J ↦ K.hFstToHₚ n P) :=
      ⟨Limits.Sigma.map fun _ : J ↦ inv (K.hFstToHₚ n P),
        Limits.Sigma.hom_ext _ _ fun _ ↦ by simp, Limits.Sigma.hom_ext _ _ fun _ ↦ by simp⟩
    have hsq : Limits.Sigma.map (fun _ : J ↦ K.hFstToHₚ n P) ≫
        Sigma.desc (fun j : J ↦ (K.Hₚ n).map (TopPair.sigmaι (fun _ : J ↦ P) j)) =
        dFst ≫ K.hFstToHₚ n (TopPair.sigma (fun _ : J ↦ P)) :=
      Limits.Sigma.hom_ext _ _ fun j ↦ by
        dsimp only [dFst]; rw [Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact K.hFstToHₚ_naturality (TopPair.sigmaι (fun _ : J ↦ P) j) n
    exact IsIso.of_isIso_fac_left hsq
  | succ m =>
    let P := TauCeti.diskBoundaryPair.{w} (m + 1)
    let Fam : J → TopPair.{w} := fun _ ↦ P
    let s₀ : P.snd := Classical.arbitrary (TopCat.sphere.{w} m)
    let ιPt : TopCat.of PUnit.{w + 1} ⟶ P.snd := TopCat.ofHom (ContinuousMap.const _ s₀)
    let πPt : P.fst ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let σTop : (TopPair.sigma Fam).fst ⟶ (TopPair.sigma Fam).snd := TopCat.ofHom
      ⟨fun q ↦ ⟨q.1, s₀⟩, continuous_sigma fun j ↦
        (TopPair.Hom.snd (TopPair.sigmaι Fam j)).hom.continuous.comp continuous_const⟩
    have hsec_P : ∀ k : ℤ, (K.H k).map (πPt ≫ ιPt) ≫ (K.H k).map P.map = 𝟙 _ := fun k ↦ by
      have := K.isIso_H_to_pUnit_int πPt k
      rw [← cancel_mono ((K.H k).map πPt), Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, Category.id_comp]; congr 1
    have hsec_S : ∀ k : ℤ,
        (K.H k).map σTop ≫ (K.H k).map (TopPair.sigma Fam).map = 𝟙 _ := fun k ↦ by
      let dFst : (∐ fun _ : J ↦ (K.H k).obj P.fst) ⟶ (K.H k).obj (TopPair.sigma Fam).fst :=
        Sigma.desc fun j : J ↦ (K.H k).map (TopPair.Hom.fst (TopPair.sigmaι Fam j))
      have : IsIso dFst := isIso_sigmaDesc_topCat (K.H k) (fun _ : J ↦ P.fst)
      rw [← cancel_epi dFst, Category.comp_id]
      refine Limits.Sigma.hom_ext _ _ fun j ↦ ?_
      dsimp only [dFst]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, ← CategoryTheory.Functor.map_comp_assoc,
        ← CategoryTheory.Functor.map_comp, Category.assoc,
        show TopPair.Hom.fst (TopPair.sigmaι Fam j) ≫ (σTop ≫ (TopPair.sigma Fam).map) =
          ((πPt ≫ ιPt) ≫ P.map) ≫ TopPair.Hom.fst (TopPair.sigmaι Fam j) by ext; rfl,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp_assoc,
        reassoc_of% hsec_P k]
    obtain ⟨_, rP, hδ_rP, hrP_δ⟩ :=
      split_pairδ_retraction K P n (πPt ≫ ιPt) (hsec_P n) (hsec_P (n - 1))
    obtain ⟨hmonoS, rS, hδ_rS, hrS_δ⟩ :=
      split_pairδ_retraction K (TopPair.sigma Fam) n σTop (hsec_S n) (hsec_S (n - 1))
    let δP : (K.Hₚ n).obj P ⟶ (K.H (n - 1)).obj P.snd := (K.δ n (n - 1)).app P
    let δS : (K.Hₚ n).obj (TopPair.sigma Fam) ⟶ (K.H (n - 1)).obj (TopPair.sigma Fam).snd :=
      (K.δ n (n - 1)).app (TopPair.sigma Fam)
    let dSnd : (∐ fun _ : J ↦ (K.H (n - 1)).obj P.snd) ⟶
        (K.H (n - 1)).obj (TopPair.sigma Fam).snd :=
      Sigma.desc fun j : J ↦ (K.H (n - 1)).map (TopPair.Hom.snd (TopPair.sigmaι Fam j))
    refine retract_iso_sigmaDesc (X₁ := (K.H (n - 1)).obj P.snd)
      (Y₁ := (K.H (n - 1)).obj (TopPair.sigma Fam).snd) δP rP hδ_rP δS rS hδ_rS hmonoS dSnd
      (isIso_sigmaDesc_topCat (K.H (n - 1)) (fun _ : J ↦ P.snd))
      (Sigma.desc fun j : J ↦ (K.Hₚ n).map (TopPair.sigmaι Fam j))
      (Limits.Sigma.hom_ext _ _ fun j ↦ ?_) (Limits.Sigma.hom_ext _ _ fun j ↦ ?_)
    · rw [Limits.Sigma.ι_map_assoc]; dsimp only [dSnd]
      rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
      exact ((K.δ n (n - 1)).naturality (TopPair.sigmaι Fam j)).symm
    · rw [Limits.Sigma.ι_map_assoc,
        show rP ≫ δP = 𝟙 ((K.H (n - 1)).obj P.snd) - _ from hrP_δ,
        show rS ≫ δS = 𝟙 ((K.H (n - 1)).obj (TopPair.sigma Fam).snd) - _ from hrS_δ]
      dsimp only [dSnd]
      rw [Sigma.ι_comp_desc_assoc, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id, Sigma.ι_comp_desc]; congr 1
      have htop_snd : (P.map ≫ πPt ≫ ιPt) ≫ TopPair.Hom.snd (TopPair.sigmaι Fam j) =
          TopPair.Hom.snd (TopPair.sigmaι Fam j) ≫ ((TopPair.sigma Fam).map ≫ σTop) :=
        TopCat.ext fun _ ↦ Sigma.ext rfl (heq_of_eq rfl)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, htop_snd,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

end SigmaDiskAdditivity

/-! ### Atiyah–Hirzebruch spectral sequence, convergence, collapse, and comparison -/

section AtiyahHirzebruch

/-- Canonical isomorphism between consecutive stages of the skeletal filtration of `TopCat.of C`
and `TauCeti.skeletonPair C p`. -/
def preimageSkeletonPairIsoSkeletonPair {B : Type w} [TopologicalSpace B] [T2Space B]
    (C : Set B) [CWComplex C] (p : ℕ) :
    TopPair.ofInclusion (X := TopCat.of C)
      (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
        (show (p : ℤ) - 1 ≤ (p : ℤ) by lia)) ≅ TauCeti.skeletonPair C p := by
  have hp0 : (((p : ℤ) - 1 + 1).toNat : ℕ∞) = (p : ℕ∞) := by
    rw [show (p : ℤ) - 1 + 1 = (p : ℤ) by lia]; simp
  have hp1 : (((p : ℤ) + 1).toNat : ℕ∞) = ((p + 1 : ℕ) : ℕ∞) := by
    rw [show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  let P₀ := TopPair.ofInclusion (X := TopCat.of C)
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
      (show (p : ℤ) - 1 ≤ (p : ℤ) by lia))
  have hto : ∀ x : P₀.fst, x.1.1 ∈ skeletonLT C ((p + 1 : ℕ) : ℕ∞) := fun x ↦
    hp1 ▸ (TauCeti.mem_preimageSkeleton_iff (C := C) Subtype.val p x.1).mp x.2
  have hinv : ∀ y : (TauCeti.skeletonPair C p).fst,
      (⟨y.1, (skeletonLT C ((p + 1 : ℕ) : ℕ∞)).subset_complex y.2⟩ : C) ∈
        TauCeti.preimageSkeleton C (Subtype.val : C → B) p := fun y ↦ by
    rw [TauCeti.mem_preimageSkeleton_iff, hp1]; exact y.2
  have hsnd : ∀ x : P₀.snd, x.1.1 ∈ skeletonLT C (p : ℕ∞) := fun x ↦
    hp0 ▸ (TauCeti.mem_preimageSkeleton_iff (C := C) Subtype.val ((p : ℤ) - 1) x.1).mp x.2
  let eFst : P₀.fst ≅ (TauCeti.skeletonPair C p).fst :=
    TopCat.isoOfHomeo (X := P₀.fst) (Y := (TauCeti.skeletonPair C p).fst)
      { toFun := fun x ↦ ⟨x.1.1, hto x⟩
        invFun := fun y ↦ ⟨⟨y.1, (skeletonLT C ((p + 1 : ℕ) : ℕ∞)).subset_complex y.2⟩, hinv y⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hto
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk hinv }
  let f : P₀ ⟶ TauCeti.skeletonPair C p := TopPair.ofHom eFst.hom
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, hsnd x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk hsnd⟩)
    (TopCat.ext fun _ ↦ Subtype.ext rfl)
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso eFst.hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd f fun y ↦
    ⟨⟨⟨y.1, (skeletonLT C (p : ℕ∞)).subset_complex y.2⟩,
      by rw [TauCeti.mem_preimageSkeleton_iff, hp0]; exact y.2⟩, rfl⟩
  exact asIso f

section BasicAHSS

variable {A : Type u} [Category.{v} A] [Abelian A]
  (K : HomologyPretheory.{w} A (ComplexShape.down ℤ)) [K.HasPairSequence]
  {B : Type w} [TopologicalSpace B] [T2Space B] (C : Set B) [CWComplex C]

/-- Atiyah–Hirzebruch Verdier spectral object of a CW complex `C ⊆ B`. -/
@[expose] def atiyahHirzebruchSpectralObject : SpectralObject A EInt :=
  K.filteredSpectralObject (Y := TopCat.of C)
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B))

/-- Definitional unfolding of `atiyahHirzebruchSpectralObject`. -/
lemma atiyahHirzebruchSpectralObject_def : atiyahHirzebruchSpectralObject K C =
    K.filteredSpectralObject (Y := TopCat.of C)
      (TauCeti.monotone_preimageSkeleton (C := C) Subtype.val) := rfl

/-- Object evaluation of `atiyahHirzebruchSpectralObject` on an `EInt`-arrow. -/
lemma atiyahHirzebruchSpectralObject_H_obj (n : ℤ) {u v : EInt} (f : u ⟶ v) :
    ((atiyahHirzebruchSpectralObject K C).H n).obj (ComposableArrows.mk₁ f) =
      (K.Hₚ (-n)).obj (TopPair.ofInclusion (X := TopCat.of C) (monotone_filteredSetEInt
        (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) (leOfHom f))) := rfl

/-- Connecting morphism `δ` of `atiyahHirzebruchSpectralObject` as a triple boundary. -/
lemma atiyahHirzebruchSpectralObject_delta {u v u' : EInt} (f : u ⟶ v) (g : v ⟶ u')
    (n₀ n₁ : ℤ) (hn₁ : n₀ + 1 = n₁) :
    (atiyahHirzebruchSpectralObject K C).δ f g n₀ n₁ hn₁ =
      (K.tripleδ (-n₀) (-n₁)).app (TauCeti.TopTriple.ofInclusions (X := TopCat.of C)
        (monotone_filteredSetEInt
          (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) (leOfHom f))
        (monotone_filteredSetEInt
          (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) (leOfHom g))) := rfl

/-- Morphism of Atiyah–Hirzebruch spectral objects induced by `Φ : K ⟶ K'`. -/
@[expose] def atiyahHirzebruchSpectralObjectMap
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence] (Φ : K ⟶ K') :
    atiyahHirzebruchSpectralObject K C ⟶ atiyahHirzebruchSpectralObject K' C :=
  K.filteredSpectralObjectMap Φ (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B))

/-- Definitional unfolding of `atiyahHirzebruchSpectralObjectMap`. -/
lemma atiyahHirzebruchSpectralObjectMap_def
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence] (Φ : K ⟶ K') :
    atiyahHirzebruchSpectralObjectMap K C Φ = K.filteredSpectralObjectMap (Y := TopCat.of C) Φ
      (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) := rfl

/-- Component evaluation of `atiyahHirzebruchSpectralObjectMap` on an `EInt`-arrow. -/
lemma atiyahHirzebruchSpectralObjectMap_hom_app
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (n : ℤ) {u v : EInt} (f : u ⟶ v) :
    ((atiyahHirzebruchSpectralObjectMap K C Φ).hom n).app (ComposableArrows.mk₁ f) =
      (Φ.homₚ (-n)).app (TopPair.ofInclusion (X := TopCat.of C) (monotone_filteredSetEInt
        (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) (leOfHom f))) := rfl

/-- Functoriality of `atiyahHirzebruchSpectralObjectMap` on the identity morphism. -/
@[simp, grind =] lemma atiyahHirzebruchSpectralObjectMap_id :
    atiyahHirzebruchSpectralObjectMap K C (𝟙 K) = 𝟙 _ :=
  K.filteredSpectralObjectMap_id _

/-- Functoriality of `atiyahHirzebruchSpectralObjectMap` on compositions. -/
@[reassoc, simp, grind =] lemma atiyahHirzebruchSpectralObjectMap_comp
    {K' K'' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K'.HasPairSequence] [K''.HasPairSequence] (Φ : K ⟶ K') (Ψ : K' ⟶ K'') :
    atiyahHirzebruchSpectralObjectMap K C (Φ ≫ Ψ) =
      atiyahHirzebruchSpectralObjectMap K C Φ ≫ atiyahHirzebruchSpectralObjectMap K' C Ψ :=
  K.filteredSpectralObjectMap_comp Φ Ψ _

/-- Atiyah–Hirzebruch homological spectral sequence of a CW complex `C ⊆ B` (`r₀ = 1`). -/
@[expose] def atiyahHirzebruchSpectralSequence :
    SpectralSequence A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  K.filteredHomologicalSpectralSequence (Y := TopCat.of C)
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B))

/-- Definitional unfolding of `atiyahHirzebruchSpectralSequence`. -/
lemma atiyahHirzebruchSpectralSequence_def : atiyahHirzebruchSpectralSequence K C =
    K.filteredHomologicalSpectralSequence (Y := TopCat.of C)
      (TauCeti.monotone_preimageSkeleton (C := C) Subtype.val) := rfl

/-- Morphism of Atiyah–Hirzebruch spectral sequences induced by `Φ : K ⟶ K'`. -/
@[expose] def atiyahHirzebruchSpectralSequenceMap
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence] (Φ : K ⟶ K') :
    atiyahHirzebruchSpectralSequence K C ⟶ atiyahHirzebruchSpectralSequence K' C :=
  K.filteredHomologicalSpectralSequenceMap Φ
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B))

/-- Definitional unfolding of `atiyahHirzebruchSpectralSequenceMap`. -/
lemma atiyahHirzebruchSpectralSequenceMap_def
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence] (Φ : K ⟶ K') :
    atiyahHirzebruchSpectralSequenceMap K C Φ = K.filteredHomologicalSpectralSequenceMap
      (Y := TopCat.of C) Φ (TauCeti.monotone_preimageSkeleton (C := C) Subtype.val) := rfl

/-- Functoriality of `atiyahHirzebruchSpectralSequenceMap` on the identity morphism. -/
@[simp, grind =] lemma atiyahHirzebruchSpectralSequenceMap_id :
    atiyahHirzebruchSpectralSequenceMap K C (𝟙 K) = 𝟙 _ :=
  K.filteredHomologicalSpectralSequenceMap_id _

/-- Functoriality of `atiyahHirzebruchSpectralSequenceMap` on compositions. -/
@[reassoc, simp, grind =] lemma atiyahHirzebruchSpectralSequenceMap_comp
    {K' K'' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K'.HasPairSequence] [K''.HasPairSequence] (Φ : K ⟶ K') (Ψ : K' ⟶ K'') :
    atiyahHirzebruchSpectralSequenceMap K C (Φ ≫ Ψ) =
      atiyahHirzebruchSpectralSequenceMap K C Φ ≫ atiyahHirzebruchSpectralSequenceMap K' C Ψ :=
  K.filteredHomologicalSpectralSequenceMap_comp Φ Ψ _

/-- Canonical abutment isomorphism
`(atiyahHirzebruchSpectralObject K C).abutment (-m) ≅ K_m(C)`. -/
@[expose] def atiyahHirzebruchAbutmentIso (m : ℤ) :
    (atiyahHirzebruchSpectralObject K C).abutment (-m) ≅ (K.H m).obj (TopCat.of C) :=
  K.filteredAbutmentIso (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) m

/-- Definitional unfolding of `atiyahHirzebruchAbutmentIso`. -/
lemma atiyahHirzebruchAbutmentIso_def (m : ℤ) : atiyahHirzebruchAbutmentIso K C m =
    K.filteredAbutmentIso (Y := TopCat.of C)
      (TauCeti.monotone_preimageSkeleton (C := C) Subtype.val) m := rfl

private lemma isZero_ahss_page_X_of_preimageSkeleton_eq (r : ℤ) (hr : 1 ≤ r) {p : ℤ} (q : ℤ)
    (heq : TauCeti.preimageSkeleton C (Subtype.val : C → B) (p - 1) =
      TauCeti.preimageSkeleton C (Subtype.val : C → B) p) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page r hr).X (p, q)) := by
  let hmono := TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
  have : IsIso (TopPair.ofInclusion (X := TopCat.of C) (hmono (show p - 1 ≤ p by lia))).map :=
    isIso_ofInclusion_map_of_eq _ heq
  exact (atiyahHirzebruchSpectralSequence K C).isZero_page_X_of_le le_rfl
    ((K.isZero_Hₚ_of_isIso_map (p + q) _).of_iso
      (K.filteredHomologicalSpectralSequenceFirstPageXIso hmono p q)) r hr

/-- Negative-column vanishing: `E^r_{p, q} = 0` for all `p < 0` and `r ≥ 1`. -/
theorem isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg (r : ℤ) (hr : 1 ≤ r)
    {p : ℤ} (hp : p < 0) (q : ℤ) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page r hr).X (p, q)) :=
  isZero_ahss_page_X_of_preimageSkeleton_eq K C r hr q <| by
    rw [TauCeti.preimageSkeleton_eq_empty (C := C) _ (by lia),
      TauCeti.preimageSkeleton_eq_empty (C := C) _ hp]

/-- At `p = -1`, the skeletal abutment filtration `F_{-1}` vanishes in every degree. -/
theorem isZero_atiyahHirzebruchAbutmentFiltration_neg_one (n : ℤ) :
    IsZero ((atiyahHirzebruchSpectralObject K C).abutmentFiltration (-1) n) :=
  K.isZero_filteredAbutmentFiltration (Y := TopCat.of C)
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B))
    (TauCeti.preimageSkeleton_eq_empty (C := C) (Subtype.val : C → B) (by lia)) n

/-- When `preimageSkeleton C Subtype.val N = Set.univ`, `F_N ⟶ abutment` is an isomorphism. -/
theorem isIso_atiyahHirzebruchAbutmentFiltrationIota_of_eq_univ {N : ℕ}
    (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (n : ℤ) :
    IsIso ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationι N n) :=
  K.isIso_filteredAbutmentFiltrationι (Y := TopCat.of C)
    (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) hN n

/-- When `C` has no cells in dimensions `> N`, `preimageSkeleton C Subtype.val N = Set.univ`. -/
lemma preimageSkeleton_eq_univ_of_isEmpty_cell (N : ℕ)
    (hN : ∀ m > N, IsEmpty (cell C m)) :
    TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ := by
  have hskel := TauCeti.skeletonLT_eq_complex_of_isEmpty_cell C (N + 1) fun m hm ↦ hN m (by omega)
  ext x; simp only [TauCeti.mem_preimageSkeleton_iff, Set.mem_univ, iff_true]
  change (x : B) ∈ (skeletonLT C (((N : ℤ) + 1).toNat : ℕ∞) : Set B)
  rw [show (((N : ℤ) + 1).toNat : ℕ∞) = ((N + 1 : ℕ) : ℕ∞) by
    rw [show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast], hskel]
  exact x.2

private lemma isZero_ahss_page_X_of_gt {N : ℕ}
    (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ)
    (r : ℤ) (hr : 1 ≤ r) {p : ℤ} (hp : (N : ℤ) < p) (q : ℤ) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page r hr).X (p, q)) :=
  let hmono := TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
  isZero_ahss_page_X_of_preimageSkeleton_eq K C r hr q <|
    (Set.eq_univ_of_subset (hmono (by lia)) hN).trans
      (Set.eq_univ_of_subset (hmono (by lia)) hN).symm

/-- Strong convergence of the Atiyah–Hirzebruch spectral sequence when
`preimageSkeleton C Subtype.val N = Set.univ`: for `r > N + 1`, `E^r_{p, q}` is isomorphic to
`cokernel (abutmentFiltrationMap (p - 1) (-(p + q)))`. -/
def atiyahHirzebruchPageXIsoGradedOfEqUniv {N : ℕ}
    (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ)
    (r : ℤ) (hrN : (N : ℤ) + 1 < r) (p q : ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page r (by lia)).X (p, q) ≅
      cokernel ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap (p - 1) (-(p + q))) := by
  let hmono := TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
  by_cases hp_neg : p < 0
  · have hzL := isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K C r (by lia) hp_neg q
    have hzR : IsZero (cokernel
        ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap (p - 1) (-(p + q)))) :=
      IsZero.of_epi (cokernel.π _) (K.isZero_filteredAbutmentFiltration (Y := TopCat.of C) hmono
        (TauCeti.preimageSkeleton_eq_empty (C := C) Subtype.val (by lia)) (-(p + q)))
    exact { hom := 0, inv := 0, hom_inv_id := hzL.eq_of_src _ _, inv_hom_id := hzR.eq_of_src _ _ }
  · by_cases hp_gt : (N : ℤ) < p
    · have hzL := isZero_ahss_page_X_of_gt K C hN r (by lia) hp_gt q
      have : IsIso ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationι (p - 1) (-(p + q))) :=
        K.isIso_filteredAbutmentFiltrationι (Y := TopCat.of C) hmono
          (Set.eq_univ_of_subset (hmono (show (N : ℤ) ≤ p - 1 by lia)) hN) (-(p + q))
      have : IsIso
          ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationι (p - 1 + 1) (-(p + q))) :=
        K.isIso_filteredAbutmentFiltrationι (Y := TopCat.of C) hmono
          (Set.eq_univ_of_subset (hmono (show (N : ℤ) ≤ p - 1 + 1 by lia)) hN) (-(p + q))
      have : IsIso
          ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap (p - 1) (-(p + q))) :=
        IsIso.of_isIso_fac_right
          ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap_ι (p - 1) (-(p + q)))
      have hπ0 : cokernel.π ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap
          (p - 1) (-(p + q))) = 0 := by
        rw [← cancel_epi ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap
          (p - 1) (-(p + q))), cokernel.condition, comp_zero]
      have hzR := IsZero.of_epi_eq_zero _ hπ0
      exact { hom := 0, inv := 0, hom_inv_id := hzL.eq_of_src _ _, inv_hom_id := hzR.eq_of_src _ _ }
    · exact K.filteredHomologicalSpectralSequencePageXIsoGradedOfFinite (Y := TopCat.of C) hmono
        (a := -1) (b := N)
        (TauCeti.preimageSkeleton_eq_empty (C := C) (Subtype.val : C → B) (by lia)) hN
        r (by lia) p q (by lia) (by lia)

/-- When `∀ m > N, IsEmpty (cell C m)`, `F_N ⟶ abutment` is an isomorphism in every degree. -/
theorem isIso_atiyahHirzebruchAbutmentFiltrationIota_of_isEmpty_cell {N : ℕ}
    (hN : ∀ m > N, IsEmpty (cell C m)) (n : ℤ) :
    IsIso ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationι N n) :=
  isIso_atiyahHirzebruchAbutmentFiltrationIota_of_eq_univ K C
    (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) n

/-- Strong convergence of the Atiyah–Hirzebruch spectral sequence when
`∀ m > N, IsEmpty (cell C m)`. -/
@[expose] def atiyahHirzebruchPageXIsoGradedOfIsEmptyCell {N : ℕ}
    (hN : ∀ m > N, IsEmpty (cell C m)) (r : ℤ) (hrN : (N : ℤ) + 1 < r) (p q : ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page r (by lia)).X (p, q) ≅
      cokernel ((atiyahHirzebruchSpectralObject K C).abutmentFiltrationMap (p - 1) (-(p + q))) :=
  atiyahHirzebruchPageXIsoGradedOfEqUniv K C (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN)
    r hrN p q

/-- Definitional unfolding of `atiyahHirzebruchPageXIsoGradedOfIsEmptyCell`. -/
lemma atiyahHirzebruchPageXIsoGradedOfIsEmptyCell_def {N : ℕ}
    (hN : ∀ m > N, IsEmpty (cell C m)) (r : ℤ) (hrN : (N : ℤ) + 1 < r) (p q : ℤ) :
    atiyahHirzebruchPageXIsoGradedOfIsEmptyCell K C hN r hrN p q =
      atiyahHirzebruchPageXIsoGradedOfEqUniv K C (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN)
        r hrN p q := rfl

end BasicAHSS

section SingleStepHelper

private lemma isZero_abutmentFiltration_of_steps {A : Type u} [Category.{v} A] [Abelian A]
    {X : SpectralObject A EInt} {a n : ℤ} (hFa : IsZero (X.abutmentFiltration a n)) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → IsIso (X.abutmentFiltrationMap (a + j) n)) →
      IsZero (X.abutmentFiltration (a + k) n)
  | 0, _ => (Int.add_zero a).symm ▸ hFa
  | k + 1, hstep => by
    have := hstep k (Nat.lt_succ_self k)
    have hz := isZero_abutmentFiltration_of_steps hFa k fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    exact (show a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 by push_cast; ring) ▸
      hz.of_iso (asIso (X.abutmentFiltrationMap (a + k) n)).symm

private lemma isIso_abutmentFiltrationι_of_steps {A : Type u} [Category.{v} A] [Abelian A]
    {X : SpectralObject A EInt} {s n : ℤ} :
    ∀ d : ℕ, IsIso (X.abutmentFiltrationι (s + d) n) →
      (∀ j : ℕ, j < d → IsIso (X.abutmentFiltrationMap (s + j) n)) →
      IsIso (X.abutmentFiltrationι s n)
  | 0, htop, _ => (Int.add_zero s) ▸ htop
  | d + 1, htop, hstep => by
    have ih := isIso_abutmentFiltrationι_of_steps d
      ((show s + ((d + 1 : ℕ) : ℤ) = (s + 1) + d by push_cast; ring) ▸ htop) fun j hj ↦
        (show (s + 1) + (j : ℤ) = s + ((j + 1 : ℕ) : ℤ) by push_cast; ring) ▸
          hstep (j + 1) (Nat.succ_lt_succ hj)
    have h0 : IsIso (X.abutmentFiltrationMap s n) := (Int.add_zero s) ▸ hstep 0 (Nat.succ_pos d)
    rw [← X.abutmentFiltrationMap_ι s n]; infer_instance

private def singleStepFiltrationIso {A : Type u} [Category.{v} A] [Abelian A]
    {X : SpectralObject A EInt} {a b q₀ n : ℤ} (haq₀ : a ≤ q₀) (hq₀b : q₀ < b)
    (hFa : IsZero (X.abutmentFiltration a n)) (hFb : IsIso (X.abutmentFiltrationι b n))
    (hzero : ∀ q : ℤ, a ≤ q → q < b → q ≠ q₀ → IsZero (X.EInfty q n)) :
    cokernel (X.abutmentFiltrationMap q₀ n) ≅ X.abutment n := by
  have hiso_step : ∀ q : ℤ, a ≤ q → q < b → q ≠ q₀ → IsIso (X.abutmentFiltrationMap q n) := by
    intro q haq hqb hne
    have : Mono (X.abutmentFiltrationMap q n) := mono_of_mono_fac (X.abutmentFiltrationMap_ι q n)
    have hcz : IsZero (cokernel (X.abutmentFiltrationMap q n)) :=
      (hzero q haq hqb hne).of_iso (X.EInftyIsoCokernel q n).symm
    have : Epi (X.abutmentFiltrationMap q n) := ⟨fun g h hgh ↦ by
      let d := cokernel.desc (X.abutmentFiltrationMap q n) (g - h)
        (by rw [Preadditive.comp_sub, hgh, sub_self])
      have hsub : g - h = 0 := by
        rw [← cokernel.π_desc (X.abutmentFiltrationMap q n) (g - h)
          (by rw [Preadditive.comp_sub, hgh, sub_self])]
        change cokernel.π _ ≫ d = 0; rw [hcz.eq_of_src d 0, comp_zero]
      simpa [sub_eq_zero] using hsub⟩
    exact isIso_of_mono_of_epi _
  have hFq₀ : IsZero (X.abutmentFiltration q₀ n) := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q₀ - a by lia)
    exact (show q₀ = a + k by lia) ▸ isZero_abutmentFiltration_of_steps hFa k
      fun j hj ↦ hiso_step (a + j) (by lia) (by lia) (by lia)
  have : IsIso (cokernel.π (X.abutmentFiltrationMap q₀ n)) :=
    ⟨cokernel.desc (X.abutmentFiltrationMap q₀ n) (𝟙 _)
        (hFq₀.eq_of_src (X.abutmentFiltrationMap q₀ n ≫ 𝟙 _) 0),
      cokernel.π_desc _ _ _, coequalizer.hom_ext (by simp)⟩
  have : IsIso (X.abutmentFiltrationι (q₀ + 1) n) := by
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - (q₀ + 1) by lia)
    exact isIso_abutmentFiltrationι_of_steps d ((show (q₀ + 1) + (d : ℤ) = b by lia).symm ▸ hFb)
      fun j hj ↦ hiso_step ((q₀ + 1) + j) (by lia) (by lia) (by lia)
  exact (asIso (cokernel.π (X.abutmentFiltrationMap q₀ n))).symm ≪≫
    asIso (X.abutmentFiltrationι (q₀ + 1) n)

end SingleStepHelper

section CellularFirstPageAndCorollaries

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A]
  (K : HomologyPretheory.{w} A (ComplexShape.down ℤ)) [K.IsExtraordinaryEilenbergSteenrod]
  {B : Type w} [TopologicalSpace B] [T2Space B] (C : Set B) [CWComplex C]

/-- Cellular `E^1` isomorphism of the Atiyah–Hirzebruch spectral sequence:
`E^1_{p, q} ≅ ∐ _ : cell C p, K_q(pt)` for every `p : ℕ` and `q : ℤ`. -/
def atiyahHirzebruchFirstPageXIso (p : ℕ) (q : ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page 1).X (p, q) ≅
      ∐ fun _ : cell C p ↦ (K.H q).obj (TopCat.of PUnit.{w + 1}) := by
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap C K p ((p : ℤ) + q)
  have := isIso_sigmaDesc_diskBoundaryPair K (cell C p) p ((p : ℤ) + q)
  exact K.filteredHomologicalSpectralSequenceFirstPageXIso
      (TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)) p q ≪≫
    (K.Hₚ ((p : ℤ) + q)).mapIso (preimageSkeletonPairIsoSkeletonPair C p) ≪≫
    (asIso ((K.Hₚ ((p : ℤ) + q)).map (TauCeti.characteristicPairMap C p))).symm ≪≫
    (K.Hₚ ((p : ℤ) + q)).mapIso (TauCeti.sigmaDiskPairIsoSigma (cell C p) p) ≪≫
    (asIso (Sigma.desc fun j : cell C p ↦ (K.Hₚ ((p : ℤ) + q)).map
      (TopPair.sigmaι (fun _ : cell C p ↦ TauCeti.diskBoundaryPair.{w} p) j))).symm ≪≫
    Sigma.mapIso fun _ : cell C p ↦
      eqToIso (congrArg (fun m ↦ (K.Hₚ m).obj (TauCeti.diskBoundaryPair.{w} p))
        (Int.add_comm p q)) ≪≫ K.HₚDiskBoundaryPairIsoInt p q

private lemma isZero_ahss_firstPage_of_isEmpty_cell {p : ℕ} (hp : IsEmpty (cell C p)) (q : ℤ) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page 1).X (p, q)) :=
  ((IsZero.iff_id_eq_zero _).mpr (Limits.Sigma.hom_ext _ _ fun j ↦ hp.elim j)).of_iso
    (atiyahHirzebruchFirstPageXIso K C p q)

private lemma isZero_ahss_firstPage_of_isZero_pUnit {q : ℤ}
    (hq : IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1}))) (p : ℤ) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page 1).X (p, q)) := by
  by_cases hp : p < 0
  · exact isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K C 1 le_rfl hp q
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
    exact ((IsZero.iff_id_eq_zero _).mpr (Limits.Sigma.hom_ext _ _ fun _ ↦ hq.eq_of_src _ _)).of_iso
      (atiyahHirzebruchFirstPageXIso K C k q)

/-- **Point-concentrated collapse (row vanishing)**: if `K_q(pt) = 0` for all `q ≠ q₀`, then
`E^1_{p, q} = 0` for all `q ≠ q₀`. -/
theorem isZero_atiyahHirzebruch_firstPage_of_ne {q₀ : ℤ}
    (hpt : ∀ q ≠ q₀, IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (p : ℤ) {q : ℤ} (hq : q ≠ q₀) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page 1).X (p, q)) :=
  isZero_ahss_firstPage_of_isZero_pUnit K C (hpt q hq) p

/-- **Point-concentrated collapse (`d^r = 0` for `r ≥ 2`)**: if `K_q(pt) = 0` for all `q ≠ q₀`,
every differential `d^r` on page `r ≥ 2` vanishes identically. -/
theorem atiyahHirzebruch_d_eq_zero_of_pointConcentrated {q₀ : ℤ}
    (hpt : ∀ q ≠ q₀, IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page r (by lia)).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq'
  · have hshift : pq'.2 = pq.2 + r - 1 := by
      obtain ⟨p₁, q₁⟩ := pq; obtain ⟨p₂, q₂⟩ := pq'
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hrel; lia
    by_cases hpq : pq.2 = q₀
    · exact (atiyahHirzebruchSpectralSequence K C).page_d_eq_zero_of_le le_rfl
        (Or.inr (isZero_atiyahHirzebruch_firstPage_of_ne K C hpt pq'.1 (by lia))) r (by lia)
    · exact (atiyahHirzebruchSpectralSequence K C).page_d_eq_zero_of_le le_rfl
        (Or.inl (isZero_atiyahHirzebruch_firstPage_of_ne K C hpt pq.1 hpq)) r (by lia)
  · exact ((atiyahHirzebruchSpectralSequence K C).page r (by lia)).shape pq pq' hrel

/-- **Point-concentrated collapse (`E^2_{p, q₀} ≅ K_{p + q₀}(C)`)**: if `K_q(pt) = 0` for all
`q ≠ q₀` and `preimageSkeleton C Subtype.val N = Set.univ`, then
`E^2_{p, q₀} ≅ (K.H (p + q₀)).obj (TopCat.of C)` for every `p : ℤ`. -/
def atiyahHirzebruchSecondPageXIsoOfPointConcentrated {q₀ : ℤ}
    (hpt : ∀ q ≠ q₀, IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (p : ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page 2 (by lia)).X (p, q₀) ≅
      (K.H (p + q₀)).obj (TopCat.of C) := by
  -- Step 1: Identify `E^2_{p, q₀}` with a large convergent page `E^{rBig}_{p, q₀}`.
  let rBig : ℤ := max 2 ((N : ℤ) + 2)
  have hsurv := (atiyahHirzebruchSpectralSequence K C).pageXIsoOfLEOfIsZero
    (pq := (p, q₀)) (r := 2) (by lia) (fun s hrs pq' hrel ↦ by
      have hq' : pq'.2 ≠ q₀ := by
        obtain ⟨p', q'⟩ := pq'; rcases hrel with hrel | hrel <;>
          simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hrel <;> lia
      exact (atiyahHirzebruchSpectralSequence K C).isZero_page_X_of_le le_rfl
        (isZero_atiyahHirzebruch_firstPage_of_ne K C hpt pq'.1 hq') 2 (by lia))
    rBig (le_max_left _ _)
  -- Step 2: Collapse the finite filtration `[a, b]` around `p - 1` via vanishing of off-row `E^∞`.
  let a : ℤ := min (-1) (p - 1); let b : ℤ := max (N : ℤ) p
  let hmono := TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
  have hFa := K.isZero_filteredAbutmentFiltration (Y := TopCat.of C) hmono (a := a)
    (TauCeti.preimageSkeleton_eq_empty (C := C) Subtype.val (by dsimp [a]; lia)) (-(p + q₀))
  have hFb := K.isIso_filteredAbutmentFiltrationι (Y := TopCat.of C) hmono (b := b)
    (Set.eq_univ_of_subset (hmono (by dsimp [b]; lia)) hN) (-(p + q₀))
  have hzeroE : ∀ j : ℤ, a ≤ j → j < b → j ≠ p - 1 →
      IsZero ((atiyahHirzebruchSpectralObject K C).EInfty j (-(p + q₀))) := fun j _ _ hj_ne ↦ by
    let rJ : ℤ := max 2 ((b - a) + 3); let pqJ : ℤ × ℤ := (-(p + q₀) - j, j)
    have heInfty := (atiyahHirzebruchSpectralObject K C).spectralSequencePageXIsoEInfty
      rJ (le_max_left _ _) pqJ (-(p + q₀)) (by dsimp [pqJ]; lia)
      (K.isZero_filteredSpectralObject_H_bot_of_le (Y := TopCat.of C) hmono (a := -1)
        (TauCeti.preimageSkeleton_eq_empty (C := C) Subtype.val (by lia))
        (by dsimp [pqJ, rJ, a, b]; lia) _)
      (K.isZero_filteredSpectralObject_H_top_of_le (Y := TopCat.of C) hmono (b := N) hN
        (by dsimp [pqJ, rJ, a, b]; lia) _)
    exact ((atiyahHirzebruchSpectralSequence K C).isZero_page_X_of_le le_rfl
      (isZero_atiyahHirzebruch_firstPage_of_ne K C hpt (j + 1) (q := p + q₀ - (j + 1)) (by lia))
      (rJ - 1) (by dsimp [rJ]; lia)).of_iso
      ((K.filteredHomologicalSpectralSequencePageXIso (Y := TopCat.of C) hmono
          (rJ - 1) rJ (by dsimp [rJ]; lia) (by lia) (j + 1) (p + q₀ - (j + 1)) pqJ.1 pqJ.2
          (by dsimp [pqJ]; lia) (by dsimp [pqJ]; lia) ≪≫ heInfty).symm)
  -- Step 3: Compose survival, convergence, single-step abutment, and abutment identification.
  exact hsurv.symm ≪≫
    atiyahHirzebruchPageXIsoGradedOfEqUniv K C hN rBig (by dsimp [rBig]; lia) p q₀ ≪≫
    singleStepFiltrationIso (a := a) (b := b) (q₀ := p - 1) (by dsimp [a]; lia)
      (by dsimp [b]; lia) hFa hFb hzeroE ≪≫ atiyahHirzebruchAbutmentIso K C (p + q₀)

/-- **Point-concentrated collapse (`E^2_{p, q₀} ≅ K_{p + q₀}(C)`)** when
`∀ m > N, IsEmpty (cell C m)`. -/
@[expose] def atiyahHirzebruchSecondPageXIsoOfPointConcentratedOfIsEmptyCell {q₀ : ℤ}
    (hpt : ∀ q ≠ q₀, IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : ∀ m > N, IsEmpty (cell C m)) (p : ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page 2 (by lia)).X (p, q₀) ≅
      (K.H (p + q₀)).obj (TopCat.of C) :=
  atiyahHirzebruchSecondPageXIsoOfPointConcentrated K C hpt
    (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) p

/-- Definitional unfolding of `atiyahHirzebruchSecondPageXIsoOfPointConcentratedOfIsEmptyCell`. -/
lemma atiyahHirzebruchSecondPageXIsoOfPointConcentratedOfIsEmptyCell_def {q₀ : ℤ}
    (hpt : ∀ q ≠ q₀, IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : ∀ m > N, IsEmpty (cell C m)) (p : ℤ) :
    atiyahHirzebruchSecondPageXIsoOfPointConcentratedOfIsEmptyCell K C hpt hN p =
      atiyahHirzebruchSecondPageXIsoOfPointConcentrated K C hpt
        (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) p := rfl

/-- **Even-degree parity collapse (odd total-degree vanishing at `E^1`)**: if `K_q(pt) = 0` for
every odd `q` and `C` has no cells in odd dimensions, then `E^1_{p, q} = 0` whenever `p + q` is
odd. -/
theorem isZero_atiyahHirzebruch_firstPage_of_odd
    (hpt : ∀ q : ℤ, Odd q → IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (hcell : ∀ p : ℕ, Odd p → IsEmpty (cell C p)) {p q : ℤ} (hodd : Odd (p + q)) :
    IsZero (((atiyahHirzebruchSpectralSequence K C).page 1).X (p, q)) := by
  by_cases hp : p < 0
  · exact isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K C 1 le_rfl hp q
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk
    · obtain ⟨l, hl⟩ := hodd
      exact isZero_ahss_firstPage_of_isZero_pUnit K C (hpt q ⟨l - m, by lia⟩) (m + m : ℕ)
    · exact isZero_ahss_firstPage_of_isEmpty_cell K C (hcell k hk) q

/-- **Even-degree parity collapse (`d^r = 0` for all `r ≥ 1`)**: if `K_q(pt) = 0` for every odd
`q` and `C` has no cells in odd dimensions, then every differential `d^r` (`r ≥ 1`) vanishes
identically. -/
theorem atiyahHirzebruch_d_eq_zero_of_even
    (hpt : ∀ q : ℤ, Odd q → IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (hcell : ∀ p : ℕ, Odd p → IsEmpty (cell C p)) (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page r hr).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq'
  · have hsum : pq'.1 + pq'.2 = pq.1 + pq.2 - 1 := by
      obtain ⟨p₁, q₁⟩ := pq; obtain ⟨p₂, q₂⟩ := pq'
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at hrel; lia
    rcases Int.even_or_odd (pq.1 + pq.2) with ⟨m, hm⟩ | hodd
    · exact (atiyahHirzebruchSpectralSequence K C).page_d_eq_zero_of_le le_rfl
        (Or.inr (isZero_atiyahHirzebruch_firstPage_of_odd K C hpt hcell ⟨m - 1, by lia⟩)) r hr
    · exact (atiyahHirzebruchSpectralSequence K C).page_d_eq_zero_of_le le_rfl
        (Or.inl (isZero_atiyahHirzebruch_firstPage_of_odd K C hpt hcell hodd)) r hr
  · exact ((atiyahHirzebruchSpectralSequence K C).page r hr).shape pq pq' hrel

/-- **Even-degree parity collapse (`E^r_{p, q} ≅ E^1_{p, q}` for all `r ≥ 1`)**: if `K_q(pt) = 0`
for every odd `q` and `C` has no cells in odd dimensions, then `E^r_{p, q}` survives canonically
from `E^1_{p, q}` for all `r ≥ 1`. -/
def atiyahHirzebruchPageXIsoFirstPageOfEven
    (hpt : ∀ q : ℤ, Odd q → IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (hcell : ∀ p : ℕ, Odd p → IsEmpty (cell C p)) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    ((atiyahHirzebruchSpectralSequence K C).page r hr).X pq ≅
      ((atiyahHirzebruchSpectralSequence K C).page 1 le_rfl).X pq := by
  induction r, hr using Int.leInduction with
  | base => exact Iso.refl _
  | succ s hs ih =>
    exact ((atiyahHirzebruchSpectralSequence K C).iso s (s + 1) pq rfl hs).symm ≪≫
      (((atiyahHirzebruchSpectralSequence K C).page s hs).isoHomologyπ _ pq rfl
        (atiyahHirzebruch_d_eq_zero_of_even K C hpt hcell s hs _ pq)).symm ≪≫
      ((atiyahHirzebruchSpectralSequence K C).page s hs).iCyclesIso pq _ rfl
        (atiyahHirzebruch_d_eq_zero_of_even K C hpt hcell s hs pq _) ≪≫ ih

/-- At page `r = 1`, `atiyahHirzebruchPageXIsoFirstPageOfEven` is the identity isomorphism. -/
@[simp, grind =] lemma atiyahHirzebruchPageXIsoFirstPageOfEven_one
    (hpt : ∀ q : ℤ, Odd q → IsZero ((K.H q).obj (TopCat.of PUnit.{w + 1})))
    (hcell : ∀ p : ℕ, Odd p → IsEmpty (cell C p)) (pq : ℤ × ℤ) :
    atiyahHirzebruchPageXIsoFirstPageOfEven K C hpt hcell 1 le_rfl pq = Iso.refl _ := by
  rw [atiyahHirzebruchPageXIsoFirstPageOfEven, Int.leInduction_base]

private lemma isIso_homₚ_preimageSkeleton_of_isIso_pUnit
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    (k : ℕ) (q : ℤ) :
    IsIso ((Φ.homₚ ((k : ℤ) + q)).app (TopPair.ofInclusion (X := TopCat.of C)
      (TauCeti.monotone_preimageSkeleton (C := C) Subtype.val (show (k : ℤ) - 1 ≤ k by lia)))) := by
  let m : ℤ := (k : ℤ) + q
  let Fam : cell C k → TopPair.{w} := fun _ ↦ TauCeti.diskBoundaryPair.{w} k
  have hd : ∀ j : cell C k, IsIso ((Φ.homₚ m).app (Fam j)) :=
    fun _ ↦ isIso_homₚ_diskBoundaryPair_of_isIso_pUnit Φ hpt k m
  have : IsIso (Limits.Sigma.map fun j : cell C k ↦ (Φ.homₚ m).app (Fam j)) :=
    ⟨Limits.Sigma.map fun j ↦ @inv _ _ _ _ _ (hd j),
      Limits.Sigma.hom_ext _ _ fun j ↦ by have := hd j; simp,
      Limits.Sigma.hom_ext _ _ fun j ↦ by have := hd j; simp⟩
  have := isIso_sigmaDesc_diskBoundaryPair K (cell C k) k m
  have := isIso_sigmaDesc_diskBoundaryPair K' (cell C k) k m
  have : IsIso ((Φ.homₚ m).app (TopPair.sigma Fam)) :=
    IsIso.of_isIso_fac_left (f := Sigma.desc fun j ↦ (K.Hₚ m).map (TopPair.sigmaι Fam j))
      (h := Limits.Sigma.map (fun j ↦ (Φ.homₚ m).app (Fam j)) ≫
        Sigma.desc fun j ↦ (K'.Hₚ m).map (TopPair.sigmaι Fam j))
      (Limits.Sigma.hom_ext _ _ fun j ↦ by
        rw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
        exact (Φ.homₚ m).naturality (TopPair.sigmaι Fam j))
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap C K k m
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap C K' k m
  exact (isIso_homₚ_of_map Φ (preimageSkeletonPairIsoSkeletonPair C k).hom m).mpr
    ((isIso_homₚ_of_map Φ (TauCeti.characteristicPairMap C k) m).mp
      ((isIso_homₚ_of_map Φ (TauCeti.sigmaDiskPairIsoSigma (cell C k) k).hom m).mpr inferInstance))

/-- **Comparison theorem on AHSS pages**: if `Φ : K ⟶ K'` induces an isomorphism on `PUnit` in
every integer degree, then `Φ` induces an isomorphism on every page `r ≥ 1` of the AHSS of `C`. -/
theorem isIso_atiyahHirzebruchSpectralSequenceMap_of_isIso_pUnit
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((atiyahHirzebruchSpectralSequenceMap K C Φ).hom r hr).f pq) := by
  refine SpectralSequence.Hom.isIso_hom_f_of_le (atiyahHirzebruchSpectralSequenceMap K C Φ)
    1 le_rfl (fun ⟨p, q⟩ ↦ ?_) r hr pq
  by_cases hp : p < 0
  · exact ⟨0,
      (isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K C 1 le_rfl hp q).eq_of_src _ _,
      (isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K' C 1 le_rfl hp q).eq_of_src _ _⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
    exact K.isIso_filteredHomologicalSpectralSequenceMap_one_f (Y := TopCat.of C) Φ _ k q
      (isIso_homₚ_preimageSkeleton_of_isIso_pUnit K C Φ hpt k q)

/-- **Comparison theorem on finite-dimensional CW complexes**: if `Φ : K ⟶ K'` induces an
isomorphism on `PUnit` in every integer degree and `preimageSkeleton C Subtype.val N = Set.univ`,
then `(Φ.hom m).app (TopCat.of C)` is an isomorphism for every `m : ℤ`. -/
theorem isIso_hom_cwComplex_of_isIso_pUnit
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (m : ℤ) :
    IsIso ((Φ.hom m).app (TopCat.of C)) := by
  -- Step 1: Show `Φ` induces an isomorphism at every bidegree on the cohomological `E_2` page.
  let hmono := TauCeti.monotone_preimageSkeleton (C := C) (Subtype.val : C → B)
  have hiso_page : ∀ pq : ℤ × ℤ,
      IsIso (((SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
        (atiyahHirzebruchSpectralObjectMap K C Φ)).hom (1 + 1) le_rfl).f pq) := fun pq ↦ by
    obtain ⟨⟨p, q⟩, rfl⟩ := CochainComplex.homologicalFiltrationBidegreeEquiv.surjective pq
    by_cases hp : p < 0
    · have hz1 := (isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K C 1 le_rfl hp q).of_iso
        (K.filteredHomologicalSpectralSequencePageXIso (Y := TopCat.of C) hmono
          1 (1 + 1) le_rfl rfl p q _ _ rfl rfl).symm
      have hz2 := (isZero_atiyahHirzebruchSpectralSequence_page_X_of_neg K' C 1 le_rfl hp q).of_iso
        (K'.filteredHomologicalSpectralSequencePageXIso (Y := TopCat.of C) hmono
          1 (1 + 1) le_rfl rfl p q _ _ rfl rfl).symm
      rw [CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
      exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_tgt _ _⟩
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
      exact K.isIso_filteredSpectralSequence_two_f (Y := TopCat.of C) Φ hmono k q
        (isIso_homₚ_preimageSkeleton_of_isIso_pUnit K C Φ hpt k q)
  -- Step 2: Lift the page-2 isomorphism to the finite-filtration abutment and transfer to `C`.
  exact K.isIso_hom_of_isIso_filteredAbutment (Y := TopCat.of C) Φ hmono m
    (SpectralObject.isIso_hom_app_abutment_of_isIso_page
      (atiyahHirzebruchSpectralObjectMap K C Φ) (a := -1) (b := N) (-m)
      (fun k i _ _ hi ↦ K.isZero_filteredSpectralObject_H_bot_of_le (Y := TopCat.of C) hmono
        (TauCeti.preimageSkeleton_eq_empty (C := C) Subtype.val (by lia)) hi k)
      (fun k i _ _ hi ↦ K'.isZero_filteredSpectralObject_H_bot_of_le (Y := TopCat.of C) hmono
        (TauCeti.preimageSkeleton_eq_empty (C := C) Subtype.val (by lia)) hi k)
      (fun k _ _ _ hi ↦ K.isZero_filteredSpectralObject_H_top_of_le hmono hN hi k)
      (fun k _ _ _ hi ↦ K'.isZero_filteredSpectralObject_H_top_of_le hmono hN hi k)
      (1 + 1) le_rfl hiso_page)

/-- **Comparison theorem on finite-dimensional CW complexes** (`∀ m > N, IsEmpty (cell C m)`):
if `Φ : K ⟶ K'` induces an isomorphism on `PUnit` in every integer degree, then
`(Φ.hom m).app (TopCat.of C)` is an isomorphism for every `m : ℤ`. -/
theorem isIso_hom_cwComplex_of_isIso_pUnit_of_isEmpty_cell
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : ∀ m > N, IsEmpty (cell C m)) (m : ℤ) :
    IsIso ((Φ.hom m).app (TopCat.of C)) :=
  isIso_hom_cwComplex_of_isIso_pUnit K C Φ hpt
    (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) m

/-- Bundled isomorphism `(K.H m).obj (TopCat.of C) ≅ (K'.H m).obj (TopCat.of C)` induced by
`Φ : K ⟶ K'` when `Φ` is an isomorphism on `PUnit` and `C = C^{(N)}`. -/
@[expose] def atiyahHirzebruchHomIsoOfIsIsoPUnit
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (m : ℤ) :
    (K.H m).obj (TopCat.of C) ≅ (K'.H m).obj (TopCat.of C) :=
  have := isIso_hom_cwComplex_of_isIso_pUnit K C Φ hpt hN m
  asIso ((Φ.hom m).app (TopCat.of C))

/-- Definitional unfolding of `atiyahHirzebruchHomIsoOfIsIsoPUnit`. -/
lemma atiyahHirzebruchHomIsoOfIsIsoPUnit_def
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (m : ℤ) :
    atiyahHirzebruchHomIsoOfIsIsoPUnit K C Φ hpt hN m =
      @asIso _ _ _ _ ((Φ.hom m).app (TopCat.of C))
        (isIso_hom_cwComplex_of_isIso_pUnit K C Φ hpt hN m) := rfl

/-- Underlying forward morphism of `atiyahHirzebruchHomIsoOfIsIsoPUnit`. -/
@[simp, grind =] lemma atiyahHirzebruchHomIsoOfIsIsoPUnit_hom
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : TauCeti.preimageSkeleton C (Subtype.val : C → B) N = Set.univ) (m : ℤ) :
    (atiyahHirzebruchHomIsoOfIsIsoPUnit K C Φ hpt hN m).hom = (Φ.hom m).app (TopCat.of C) := rfl

/-- Bundled isomorphism `(K.H m).obj (TopCat.of C) ≅ (K'.H m).obj (TopCat.of C)` induced by
`Φ : K ⟶ K'` when `Φ` is an isomorphism on `PUnit` and `∀ k > N, IsEmpty (cell C k)`. -/
@[expose] def atiyahHirzebruchHomIsoOfIsIsoPUnitOfIsEmptyCell
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : ∀ k > N, IsEmpty (cell C k)) (m : ℤ) :
    (K.H m).obj (TopCat.of C) ≅ (K'.H m).obj (TopCat.of C) :=
  atiyahHirzebruchHomIsoOfIsIsoPUnit K C Φ hpt
    (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) m

/-- Definitional unfolding of `atiyahHirzebruchHomIsoOfIsIsoPUnitOfIsEmptyCell`. -/
lemma atiyahHirzebruchHomIsoOfIsIsoPUnitOfIsEmptyCell_def
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.IsExtraordinaryEilenbergSteenrod]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    {N : ℕ} (hN : ∀ k > N, IsEmpty (cell C k)) (m : ℤ) :
    atiyahHirzebruchHomIsoOfIsIsoPUnitOfIsEmptyCell K C Φ hpt hN m =
      atiyahHirzebruchHomIsoOfIsIsoPUnit K C Φ hpt
        (preimageSkeleton_eq_univ_of_isEmpty_cell C N hN) m := rfl

end CellularFirstPageAndCorollaries
end AtiyahHirzebruch

/-! ### Non-vacuity and non-tautology witnesses on `S^2` -/

section Witnesses

/-- Concrete `ℤ`-graded extraordinary homology theory whose point homology is `ℤ` in degree `2`
and `0` in all other degrees. -/
abbrev evenShiftedIntTheory : HomologyPretheory.{0} (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) :=
  ((singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).extendInt).shiftInt 2

private lemma isZero_evenShiftedIntTheory_pUnit_of_ne_two {q : ℤ} (hq : q ≠ 2) :
    IsZero ((evenShiftedIntTheory.H q).obj (TopCat.of PUnit)) := by
  change IsZero (((singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).extendInt.H (q - 2)).obj
    (TopCat.of PUnit))
  by_cases hneg : q - 2 < 0
  · exact (singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).isZero_extendInt_H_of_neg hneg _
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
    rw [hk, HomologyPretheory.extendInt_H_natCast]
    exact (singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).isZero_pUnit_of_gt_zero k (by lia)

private lemma nontrivial_of_iso_moduleCat {M N : ModuleCat.{0} ℤ} (e : M ≅ N) [Nontrivial M] :
    Nontrivial N :=
  let ⟨x, y, hxy⟩ := ‹Nontrivial M›
  ⟨e.hom x, e.hom y, fun h ↦ hxy (by simpa [← ConcreteCategory.comp_apply] using congrArg e.inv h)⟩

section SphereTwoWitnesses

private local instance instCWComplexSphereTwo :
    CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1)

private lemma isEmpty_cell_sphereTwo_of_odd (p : ℕ) (hp : Odd p) :
    IsEmpty (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) := by
  have h := TauCeti.nat_card_cell_sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1) p
  obtain ⟨k, rfl⟩ := hp
  have h0 : Nat.card (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (2 * k + 1)) = 0 := by
    rw [h]; simp [show 2 * k + 1 ≠ 2 by omega]
  by_contra hne; rw [not_isEmpty_iff] at hne
  have := (TauCeti.finite_sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1)).finite_cell
    (2 * k + 1); exact (Nat.card_pos.ne' h0).elim

private def uniqueCoprodIso {J : Type} [Unique J] (M : ModuleCat.{0} ℤ) : M ≅ ∐ fun _ : J ↦ M :=
  { hom := Sigma.ι (fun _ : J ↦ M) default, inv := Sigma.desc fun _ ↦ 𝟙 M
    hom_inv_id := Sigma.ι_comp_desc _ default
    inv_hom_id := Limits.Sigma.hom_ext _ _ fun j ↦ by
      rw [Unique.eq_default j, Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id] }

private lemma nonempty_unique_sphereTwo_cell (d : ℕ) (hd : d = 0 ∨ d = 2) :
    Nonempty (Unique (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) d)) := by
  have hcard : Nat.card (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) d) = 1 := by
    rw [TauCeti.nat_card_cell_sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1) d]
    rcases hd with rfl | rfl <;> simp
  obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp hcard
  exact ⟨@Unique.mk' _ ⟨hne.some⟩ hsub⟩

/-- Positive `[Nontrivial]` AHSS witness at bidegree `(0, 2)` on `S^2`. -/
theorem nontrivial_ahss_sphereTwo_zero_two :
    Nontrivial (((@atiyahHirzebruchSpectralSequence.{0, 0, 1} _ _ _
      evenShiftedIntTheory _ _ _ _ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (TauCeti.sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1))).page 1).X (0, 2)) := by
  obtain ⟨_⟩ := nonempty_unique_sphereTwo_cell 0 (Or.inl rfl)
  have : Nontrivial ((evenShiftedIntTheory.H 2).obj (TopCat.of PUnit)) :=
    nontrivial_singularHomologyPretheory_zero_pUnit
  exact nontrivial_of_iso_moduleCat (uniqueCoprodIso _ ≪≫
    (atiyahHirzebruchFirstPageXIso evenShiftedIntTheory
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 2).symm)

/-- Positive `[Nontrivial]` AHSS witness at bidegree `(2, 2)` on `S^2`, surviving unchanged to
every page `r ≥ 1` by even-parity collapse at `E^1`. -/
theorem nontrivial_ahss_sphereTwo_two_two (r : ℤ) (hr : 1 ≤ r) :
    Nontrivial (((@atiyahHirzebruchSpectralSequence.{0, 0, 1} _ _ _
      evenShiftedIntTheory _ _ _ _ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (TauCeti.sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1))).page r hr).X (2, 2)) := by
  obtain ⟨_⟩ := nonempty_unique_sphereTwo_cell 2 (Or.inr rfl)
  have : Nontrivial ((evenShiftedIntTheory.H 2).obj (TopCat.of PUnit)) :=
    nontrivial_singularHomologyPretheory_zero_pUnit
  let eSurv := atiyahHirzebruchPageXIsoFirstPageOfEven evenShiftedIntTheory
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (fun _ hm ↦ isZero_evenShiftedIntTheory_pUnit_of_ne_two (by obtain ⟨k, rfl⟩ := hm; lia))
    isEmpty_cell_sphereTwo_of_odd r hr (2, 2)
  exact nontrivial_of_iso_moduleCat (uniqueCoprodIso _ ≪≫
    (atiyahHirzebruchFirstPageXIso evenShiftedIntTheory
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 2).symm ≪≫ eSurv.symm)

/-- Negative (vanishing) AHSS witness on `S^2`: `E^r_{p, q} = 0` at every odd total degree
`Odd (p + q)` on every page `r ≥ 1`. -/
theorem isZero_ahss_sphereTwo_of_odd (r : ℤ) (hr : 1 ≤ r) {p q : ℤ} (hodd : Odd (p + q)) :
    IsZero (((@atiyahHirzebruchSpectralSequence.{0, 0, 1} _ _ _
      evenShiftedIntTheory _ _ _ _ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (TauCeti.sphereCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1))).page r hr).X (p, q)) :=
  (atiyahHirzebruchSpectralSequence evenShiftedIntTheory
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).isZero_page_X_of_le le_rfl
    (isZero_atiyahHirzebruch_firstPage_of_odd evenShiftedIntTheory
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun _ hm ↦ isZero_evenShiftedIntTheory_pUnit_of_ne_two (by obtain ⟨k, rfl⟩ := hm; lia))
      isEmpty_cell_sphereTwo_of_odd hodd) r hr

end SphereTwoWitnesses
end Witnesses
end PaperLib.AlgebraicTopology.SpectralSequence
