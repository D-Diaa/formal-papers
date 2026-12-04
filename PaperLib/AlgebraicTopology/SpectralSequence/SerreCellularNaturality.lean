/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.CategoryTheory.Monoidal.Tor

import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreDiskCross
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreLocalTriv
import all PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreSpectralEdge
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import all TauCeti.AlgebraicTopology.Cellular.Boundary
import all TauCeti.AlgebraicTopology.Cellular.LocalDegree
import all TauCeti.AlgebraicTopology.Cellular.Map
import all TauCeti.AlgebraicTopology.Cellular.Naturality
import all TauCeti.AlgebraicTopology.Singular.Excision
import all TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import all TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
import all TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
import all TauCeti.Topology.Category.TopCat.Fiber
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.CWComplex.Classical.Map
import all TauCeti.Topology.Homotopy.HurewiczFibration.Transport
import all TauCeti.Topology.MetricSpace.Pseudo.ULift
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.AlgebraicTopology.Cellular.Augmentation
import TauCeti.AlgebraicTopology.Cellular.Projective

/-!
# Cellular Page Naturality and Equivariant UCT for the Serre Spectral Sequence

Establishes naturality of the cellular `E¹`-page row identification and `E²`-page isomorphism of
the homological Serre spectral sequence under cellular fibration endomorphisms over a simply
connected CW complex, together with a natural Universal Coefficient Theorem for tensored
degreewise projective chain complexes of `ℤ`-modules.

## Main definitions

* `tensorRightEndo`: chain map on `K ⊗ M` induced by `(fK, ψM)`.
* `cokernelTensorRightIso`: natural right-exactness isomorphism `cokernel (f ▷ M) ≅ cokernel f ⊗ M`.
* `serreFirstPageRowMap`: cellular endomorphism of `serreFirstPageRow p ℤ q`.
* `rowHomologyIsoPageTwo`: isomorphism `H_k(serreFirstPageRow p ℤ q) ≅ E²_{k, q}(p)`.

## Main results

* `uctOfTensoredComplex`: equivariant Universal Coefficient Theorem for degreewise projective
  chain complexes of `ℤ`-modules.
* `cokernelTensorRightIso_naturality`, `isIso_singularHomology₀ε_of_pathConnected`.
* `serreFirstPageRow_naturality`: naturality of `E¹_{k, q} ≅ C_k(B; ℤ) ⊗ H_q(F; ℤ)`.
* `rowHomologyIsoPageTwo_naturality`: naturality of `H_k(E¹_{•, q}) ≅ E²_{k, q}`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.A.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
* J.-P. Serre, Ann. of Math. **54** (1951), 425–505.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open AlgebraicTopology ComposableArrows Metric Set Topology Topology.RelCWComplex unitInterval
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

namespace PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality

/-! ### Part E-1: Compact 2-Term Presentation UCT -/

/-- Chain map on `K ⊗ M` induced by a chain map `fK` and module map `ψM`. -/
@[expose] def tensorRightEndo (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) {M N : ModuleCat.{0} ℤ}
    (fK : K ⟶ K) (ψM : M ⟶ N) :
    ((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj K ⟶
      ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ)).obj K where
  f n := fK.f n ⊗ₘ ψM
  comm' i j _ := by
    change (fK.f i ⊗ₘ ψM) ≫ (K.d i j ▷ N) = (K.d i j ▷ M) ≫ (fK.f j ⊗ₘ ψM)
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, fK.comm i j]

/-- Degree-`n` component of `tensorRightEndo K fK ψM`. -/
@[simp]
theorem tensorRightEndo_f (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) {M N : ModuleCat.{0} ℤ}
    (fK : K ⟶ K) (ψM : M ⟶ N) (n : ℕ) :
    (tensorRightEndo K fK ψM).f n = fK.f n ⊗ₘ ψM := by rfl

/-- `tensorRightEndo` preserves identity morphisms. -/
@[simp]
theorem tensorRightEndo_id (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (M : ModuleCat.{0} ℤ) :
    tensorRightEndo K (𝟙 K) (𝟙 M) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [tensorRightEndo_f, HomologicalComplex.id_f, id_tensorHom_id]
  rfl

private lemma tensorLeft_rightExact {S : ShortComplex (ModuleCat.{0} ℤ)} (hSE : S.ShortExact)
    (H : ModuleCat.{0} ℤ) :
    (S.map (tensorLeft H)).Exact ∧ Epi (S.map (tensorLeft H)).g := by
  have hEx : Function.Exact S.f.hom S.g.hom := fun x ↦
    ⟨(ShortComplex.moduleCat_exact_iff S).1 hSE.exact x,
     fun ⟨a, ha⟩ ↦ by rw [← ha, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.zero]; rfl⟩
  have hSurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hSE.epi_g
  exact ⟨(ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ (lTensor_exact H hEx hSurj y).1 hy,
    (ModuleCat.epi_iff_surjective _).2 (LinearMap.lTensor_surjective H hSurj)⟩

/-- **Equivariant Universal Coefficient Theorem** for a degreewise projective `ℤ`-chain complex. -/
theorem uctOfTensoredComplex (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [∀ n, Module.Projective ℤ (K.X n)] (fK : K ⟶ K) (M : ModuleCat.{0} ℤ) (ψM : M ⟶ M)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ (ι : (K.homology r ⊗ M : ModuleCat.{0} ℤ) ⟶
          (((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology r)
      (π : (((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology r ⟶
          (((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology (r - 1))).obj M)),
      Function.Exact ι.hom π.hom ∧
      ι ≫ HomologicalComplex.homologyMap (tensorRightEndo K fK ψM) r =
        (HomologicalComplex.homologyMap fK r ⊗ₘ ψM) ≫ ι ∧
      HomologicalComplex.homologyMap (tensorRightEndo K fK ψM) r ≫ π =
        π ≫ (((Tor (ModuleCat.{0} ℤ) 1).map (HomologicalComplex.homologyMap fK (r - 1))).app M ≫
          ((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology (r - 1))).map ψM) := by
  let g : ModuleCat.of ℤ (M →₀ ℤ) ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination ℤ id)
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hEpi : Epi g := (ModuleCat.epi_iff_surjective g).2 fun m ↦
    ⟨Finsupp.single m 1, by
      change (Finsupp.linearCombination ℤ id) (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single, id_eq]
      exact M.isModule.one_smul m⟩
  have hSE : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel g)
  have hFree1 : Module.Free ℤ S.X₁ :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing (kernel.ι g).hom
      ((ModuleCat.mono_iff_injective (kernel.ι g)).1 inferInstance)
  have hP1 : Module.Projective ℤ S.X₁ := @Module.Projective.of_free ℤ _ S.X₁ _ _ hFree1
  have hP2 : Module.Projective ℤ S.X₂ := inferInstanceAs (Module.Projective ℤ (M →₀ ℤ))
  have : Projective S.X₁ := ModuleCat.projective_of_categoryTheory_projective _
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective _
  let τ₂ : ModuleCat.of ℤ (M →₀ ℤ) ⟶ ModuleCat.of ℤ (M →₀ ℤ) :=
    ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ ψM.hom)
  have hcomm₂₃ : τ₂ ≫ g = g ≫ ψM := by apply ModuleCat.hom_ext; ext m; simp [g, τ₂]
  let τ₁ : S.X₁ ⟶ S.X₁ := kernel.lift g (kernel.ι g ≫ τ₂)
    (by rw [Category.assoc, hcomm₂₃, kernel.condition_assoc, Limits.zero_comp])
  let τ : S ⟶ S := ⟨τ₁, τ₂, ψM, kernel.lift_ι _ _ _, hcomm₂₃⟩
  let TK (N : ModuleCat.{0} ℤ) :=
    ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  let SK : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk (tensorRightEndo K (𝟙 K) S.f) (tensorRightEndo K (𝟙 K) S.g) (by
      refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
      change (𝟙 (K.X n) ⊗ₘ S.f) ≫ (𝟙 (K.X n) ⊗ₘ S.g) = 0
      rw [id_tensorHom, id_tensorHom, ← whiskerLeft_comp, S.zero,
        MonoidalPreadditive.whiskerLeft_zero])
  have hSK_SE : SK.ShortExact := by
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro n
    have hFlat : Module.Flat ℤ (K.X n) := inferInstance
    have : Mono (S.map (tensorLeft (K.X n))).f := (ModuleCat.mono_iff_injective _).2 <|
      Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).1 hSE.mono_f)
    have ⟨hEx, hEg⟩ := tensorLeft_rightExact hSE (K.X n)
    have hSEn : (S.map (tensorLeft (K.X n))).ShortExact := ⟨hEx⟩
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [SK, tensorRightEndo, id_tensorHom])
        (by simp [SK, tensorRightEndo, id_tensorHom])) hSEn
  have hPresFlat : ∀ (P : ModuleCat.{0} ℤ), Module.Flat ℤ P → (tensorRight P).PreservesHomology :=
    fun P _ ↦ Functor.preservesHomology_of_map_exact (tensorRight P) fun T hT ↦
      (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦
        (Module.Flat.rTensor_exact P (fun x ↦ ⟨fun hx ↦
          (ShortComplex.moduleCat_exact_iff T).1 hT x hx,
          fun ⟨a, ha⟩ ↦ by rw [← ha, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, T.zero]; rfl⟩)
          y).1 hy
  have : (tensorRight S.X₁).PreservesHomology := hPresFlat S.X₁ inferInstance
  have : (tensorRight S.X₂).PreservesHomology := hPresFlat S.X₂ inferInstance
  let e1 (n : ℕ) := ((K.sc n).mapHomologyIso (tensorRight S.X₁)).symm
  let e2 (n : ℕ) := ((K.sc n).mapHomologyIso (tensorRight S.X₂)).symm
  have he_map : ∀ {P Q : ModuleCat.{0} ℤ} [Module.Flat ℤ P] [Module.Flat ℤ Q]
      [(tensorRight P).PreservesHomology] [(tensorRight Q).PreservesHomology]
      (α : P ⟶ Q) (n : ℕ),
      HomologicalComplex.homologyMap (tensorRightEndo K (𝟙 K) α) n ≫
          ((K.sc n).mapHomologyIso (tensorRight Q)).hom =
        ((K.sc n).mapHomologyIso (tensorRight P)).hom ≫ (K.homology n ◁ α) := by
    intro P Q _ _ _ _ α n
    have h := (K.sc n).homologyMap_mapNatTrans ((tensoringRight (ModuleCat.{0} ℤ)).map α)
    have hEq : (HomologicalComplex.shortComplexFunctor _ _ n).map (tensorRightEndo K (𝟙 K) α) =
        (K.sc n).mapNatTrans ((tensoringRight (ModuleCat.{0} ℤ)).map α) := by
      ext <;> simp [tensorRightEndo, id_tensorHom]
    change ShortComplex.homologyMap _ ≫ _ = _
    rw [hEq, h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have he_endo : ∀ {P : ModuleCat.{0} ℤ} [Module.Flat ℤ P] [(tensorRight P).PreservesHomology]
      (ψP : P ⟶ P) (n : ℕ),
      HomologicalComplex.homologyMap (tensorRightEndo K fK ψP) n ≫
          ((K.sc n).mapHomologyIso (tensorRight P)).hom =
        ((K.sc n).mapHomologyIso (tensorRight P)).hom ≫
          (HomologicalComplex.homologyMap fK n ⊗ₘ ψP) := by
    intro P _ _ ψP n
    have hsplit : tensorRightEndo K fK ψP =
        ((tensorRight P).mapHomologicalComplex _).map fK ≫ tensorRightEndo K (𝟙 K) ψP := by
      refine HomologicalComplex.hom_ext _ _ fun m ↦ ?_
      simp [tensorRightEndo, tensorHom_def]
    rw [hsplit, HomologicalComplex.homologyMap_comp, Category.assoc, he_map ψP n, ← Category.assoc]
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map fK) (tensorRight P)
    change (ShortComplex.homologyMap (((tensorRight P).mapShortComplex).map
        ((HomologicalComplex.shortComplexFunctor _ _ n).map fK)) ≫ _) ≫ _ = _
    rw [hnat, Category.assoc]; congr 1; exact (tensorHom_def _ _).symm
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have ⟨hExR, hEpiG⟩ := tensorLeft_rightExact hSE (K.homology (m + 1))
  have : Epi (K.homology (m + 1) ◁ S.g) := hEpiG
  have hfg0 : (K.homology (m + 1) ◁ S.f) ≫ ((e2 (m + 1)).hom ≫
      HomologicalComplex.homologyMap SK.g (m + 1)) = 0 := by
    rw [← cancel_epi (e1 (m + 1)).inv, ← Category.assoc]
    dsimp only [e1, e2, Iso.symm_inv, Iso.symm_hom]
    rw [← he_map S.f (m + 1), Category.assoc,
      ← Category.assoc ((K.sc (m + 1)).mapHomologyIso (tensorRight S.X₂)).hom,
      Iso.hom_inv_id, Category.id_comp, ← HomologicalComplex.homologyMap_comp, SK.zero,
      HomologicalComplex.homologyMap_zero, Limits.comp_zero]
  let ι : K.homology (m + 1) ⊗ M ⟶ (TK M).homology (m + 1) :=
    ShortComplex.Exact.desc hExR ((e2 (m + 1)).hom ≫
      HomologicalComplex.homologyMap SK.g (m + 1)) hfg0
  have hι_fac : (K.homology (m + 1) ◁ S.g) ≫ ι =
      (e2 (m + 1)).hom ≫ HomologicalComplex.homologyMap SK.g (m + 1) :=
    ShortComplex.Exact.g_desc hExR _ hfg0
  have hδ0 : hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv ≫ (K.homology m ◁ S.f) = 0 := by
    dsimp only [e1, Iso.symm_inv]
    exact (congrArg (hSK_SE.δ (m + 1) m rfl ≫ ·) (he_map S.f m).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hSK_SE.δ_comp (m + 1) m rfl)).trans (Limits.zero_comp)
  let π : (TK M).homology (m + 1) ⟶ ((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology m)).obj M :=
    kernel.lift (K.homology m ◁ S.f) (hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv)
      (by simpa only [Category.assoc] using hδ0) ≫ (hSE.torOneIsoKernel (K.homology m)).inv
  have hιπ0 : ι ≫ π = 0 := by
    rw [← cancel_epi (K.homology (m + 1) ◁ S.g), ← cancel_mono (hSE.torOneIsoKernel _).hom,
      ← cancel_mono (kernel.ι (K.homology m ◁ S.f))]
    simp only [π, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι, reassoc_of% hι_fac,
      Limits.zero_comp, Limits.comp_zero]
    rw [← Category.assoc (HomologicalComplex.homologyMap SK.g (m + 1))]
    exact (congrArg (fun u ↦ (e2 (m + 1)).hom ≫ u ≫ (e1 m).inv)
      (hSK_SE.comp_δ (m + 1) m rfl)).trans (by simp)
  have hEx_ιπ : Function.Exact ι.hom π.hom := fun y ↦
    ⟨fun hy ↦ by
      have hδy : (hSK_SE.δ (m + 1) m rfl).hom y = 0 := by
        have hcomp : π ≫ (hSE.torOneIsoKernel (K.homology m)).hom ≫
            kernel.ι (K.homology m ◁ S.f) = hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv := by
          simp [π]
        have h2 : (hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv).hom y = 0 := by
          rw [← hcomp]; simp [hy]
        exact (ModuleCat.mono_iff_injective (e1 m).inv).1 inferInstance (by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, map_zero] using h2)
      obtain ⟨z, hz⟩ := ((ShortComplex.moduleCat_exact_iff _).1
        (hSK_SE.homology_exact₃ (m + 1) m rfl)) y hδy
      refine ⟨(K.homology (m + 1) ◁ S.g).hom ((e2 (m + 1)).inv.hom z), ?_⟩
      have h3 := congrArg (fun φ : K.homology (m + 1) ⊗ S.X₂ ⟶ (TK M).homology (m + 1) ↦
        φ.hom ((e2 (m + 1)).inv.hom z)) hι_fac
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3 ⊢
      have he2z : (e2 (m + 1)).hom.hom ((e2 (m + 1)).inv.hom z) = z :=
        congrArg (fun u : SK.X₂.homology (m + 1) ⟶ SK.X₂.homology (m + 1) ↦ u.hom z)
          (e2 (m + 1)).inv_hom_id
      rw [h3, he2z, hz],
     fun ⟨z, hz⟩ ↦ by rw [← hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hιπ0]; rfl⟩
  let φSK : SK ⟶ SK :=
    { τ₁ := tensorRightEndo K fK τ₁, τ₂ := tensorRightEndo K fK τ₂, τ₃ := tensorRightEndo K fK ψM
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun n ↦ by
        change (fK.f n ⊗ₘ τ₁) ≫ (𝟙 (K.X n) ⊗ₘ S.f) = (𝟙 (K.X n) ⊗ₘ S.f) ≫ (fK.f n ⊗ₘ τ₂)
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          τ.comm₁₂]
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n ↦ by
        change (fK.f n ⊗ₘ τ₂) ≫ (𝟙 (K.X n) ⊗ₘ S.g) = (𝟙 (K.X n) ⊗ₘ S.g) ≫ (fK.f n ⊗ₘ ψM)
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          τ.comm₂₃] }
  refine ⟨ι, π, hEx_ιπ, ?_, ?_⟩
  · rw [← cancel_epi (K.homology (m + 1) ◁ S.g), reassoc_of% hι_fac,
      ← HomologicalComplex.homologyMap_comp, ← φSK.comm₂₃, HomologicalComplex.homologyMap_comp]
    have he2 : (e2 (m + 1)).hom ≫ HomologicalComplex.homologyMap φSK.τ₂ (m + 1) =
        (HomologicalComplex.homologyMap fK (m + 1) ⊗ₘ τ₂) ≫ (e2 (m + 1)).hom := by
      rw [← cancel_mono (e2 (m + 1)).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
      exact (congrArg ((e2 (m + 1)).hom ≫ ·) (he_endo τ₂ (m + 1))).trans (Iso.hom_inv_id_assoc _ _)
    rw [← Category.assoc, he2, Category.assoc, ← hι_fac, ← Category.assoc, ← Category.assoc]
    congr 1; simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
    rw [hcomm₂₃]
  · change HomologicalComplex.homologyMap (tensorRightEndo K fK ψM) (m + 1) ≫ π =
      π ≫ (((Tor (ModuleCat.{0} ℤ) 1).map (HomologicalComplex.homologyMap fK m)).app M ≫
        ((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology m)).map ψM)
    rw [← cancel_mono (hSE.torOneIsoKernel (K.homology m)).hom,
      ← cancel_mono (kernel.ι (K.homology m ◁ S.f))]
    have hT1 := hSE.Tor_obj_map_comp_torOneIsoKernel_hom_assoc hSE (K.homology m) τ
      (kernel.ι (K.homology m ◁ S.f))
    have hT2 := hSE.Tor_map_app_comp_torOneIsoKernel_hom_assoc
      (HomologicalComplex.homologyMap fK m)
      (kernel.map (K.homology m ◁ S.f) (K.homology m ◁ S.f) (K.homology m ◁ τ₁)
        (K.homology m ◁ τ₂) (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, τ.comm₁₂]) ≫
        kernel.ι (K.homology m ◁ S.f))
    have hLHS : (HomologicalComplex.homologyMap (tensorRightEndo K fK ψM) (m + 1) ≫ π) ≫
        (hSE.torOneIsoKernel (K.homology m)).hom ≫ kernel.ι (K.homology m ◁ S.f) =
        hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv ≫ (HomologicalComplex.homologyMap fK m ⊗ₘ τ₁) := by
      have hδ := HomologicalComplex.HomologySequence.δ_naturality φSK hSK_SE hSK_SE (m + 1) m rfl
      have h1 : (HomologicalComplex.homologyMap (tensorRightEndo K fK ψM) (m + 1) ≫ π) ≫
          (hSE.torOneIsoKernel (K.homology m)).hom ≫ kernel.ι (K.homology m ◁ S.f) =
          (HomologicalComplex.homologyMap φSK.τ₃ (m + 1) ≫ hSK_SE.δ (m + 1) m rfl) ≫
            (e1 m).inv := by
        simp only [π, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]; rfl
      exact h1.trans <| (congrArg (· ≫ (e1 m).inv) hδ.symm).trans <|
        (Category.assoc _ _ _).trans (congrArg (hSK_SE.δ (m + 1) m rfl ≫ ·) (he_endo τ₁ m))
    have hRHS : (π ≫ ((Tor (ModuleCat.{0} ℤ) 1).map (HomologicalComplex.homologyMap fK m)).app M ≫
        ((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology m)).map ψM) ≫
        (hSE.torOneIsoKernel (K.homology m)).hom ≫ kernel.ι (K.homology m ◁ S.f) =
        hSK_SE.δ (m + 1) m rfl ≫ (e1 m).inv ≫ (HomologicalComplex.homologyMap fK m ⊗ₘ τ₁) := by
      have h1 : (((Tor (ModuleCat.{0} ℤ) 1).map (HomologicalComplex.homologyMap fK m)).app M ≫
          ((Tor (ModuleCat.{0} ℤ) 1).obj (K.homology m)).map ψM) ≫
          (hSE.torOneIsoKernel (K.homology m)).hom ≫ kernel.ι (K.homology m ◁ S.f) =
          (hSE.torOneIsoKernel (K.homology m)).hom ≫ kernel.ι (K.homology m ◁ S.f) ≫
            (HomologicalComplex.homologyMap fK m ⊗ₘ τ₁) := by
        dsimp only [τ] at hT1
        rw [Category.assoc, hT1, hT2]
        simp only [kernel.map, kernel.lift_ι_assoc, kernel.lift_ι, Category.assoc, ← tensorHom_def]
      exact (Category.assoc π _ _).trans <| (congrArg (π ≫ ·) h1).trans <| by
        simp only [π, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι_assoc]
    exact hLHS.trans hRHS.symm

/-! ### Part E-2: Cellular First-Page Naturality (Unified Base+Total Probe) -/

private def cellMatrixEntry {B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)] {fB : B ⟶ B}
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ)))
    (k : ℕ) (j i : cell (univ : Set B) k) : ℤ :=
  (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
    (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
    TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
    (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
    cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i).hom (1 : ℤ)

private lemma intEnd_eq_smul_id (u : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    u = u.hom (1 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) :=
  ModuleCat.hom_ext <| LinearMap.ext fun n ↦ by
    have := map_zsmul u.hom n (1 : ℤ); simpa [smul_eq_mul, mul_comm] using this

private def preimageSkeletonPairEndo {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {fE : E ⟶ E} {fB : B ⟶ B} (sq : CommSq fE p p fB)
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ))) (k : ℕ) :
    TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k ⟶
      TauCeti.TopCat.preimageSkeletonPair p (univ : Set B) k :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun e ↦ ⟨fE e.1, by
        change p (fE e.1) ∈ (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B)
        rw [← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply]
        exact (TauCeti.isCellular_univ_iff.1 hf) (k + 1) e.2⟩,
      by fun_prop⟩)
    (TopCat.ofHom ⟨fun e ↦ ⟨fE e.1, by
        change p (fE e.1) ∈ (skeletonLT (univ : Set B) (k : ℕ∞) : Set B)
        rw [← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply]
        exact (TauCeti.isCellular_univ_iff.1 hf) k e.2⟩,
      by fun_prop⟩)
    (by ext e; rfl)

private lemma cellSummand_comp_fE_comp_probe {E B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace B] {p : E ⟶ B}
    (Λ : TauCeti.LiftingFunction p.hom) {fE : E ⟶ E} {fB : B ⟶ B} (sq : CommSq fE p p fB)
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ)))
    (k q : ℕ) (j i : cell (univ : Set B) k) :
    cellSummand Λ ℤ k q j ≫
      TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k + q) ≫
      probe Λ ℤ k q i =
    (cellMatrixEntry hf k j i •
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (sq.fiberMap (map k j 0)) ≫
      (scFiberTransIso Λ ℤ (fB (map k j 0)) (map k i 0) q).hom)) ≫
      (thetaBall ℤ k q (p.fiber (map k i 0))).hom := by
  let F_j := p.fiber (map k j 0); let F_i := p.fiber (map k i 0)
  let Tji := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
    (sq.fiberMap (map k j 0)) ≫ (scFiberTransIso Λ ℤ (fB (map k j 0)) (map k i 0) q).hom
  have hx0 : map k i 0 ∈ openCell (C := (univ : Set B)) k i :=
    PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.map_zero_mem_openCell k i
  let x_i : TauCeti.skeletonObj (univ : Set B) (k + 1) :=
    ⟨map k i 0, by exact_mod_cast openCell_subset_skeletonLT k i hx0⟩
  let U_i : Set (TauCeti.skeletonObj (univ : Set B) (k + 1)) :=
    Subtype.val ⁻¹' openCell (C := (univ : Set B)) k i
  let φ : diskTop.{0} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
    TopCat.ofHom ⟨fun x ↦ ⟨fB (TauCeti.TopCat.cellULiftMap (univ : Set B) k j x),
      (TauCeti.isCellular_univ_iff.1 hf) (k + 1) <| by
        rw [TauCeti.TopCat.cellULiftMap_apply]
        exact_mod_cast closedCell_subset_skeletonLT k j
          ⟨(x : ULiftRn.{0} k).down, mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2),
            rfl⟩⟩,
      (fB.hom.continuous.comp (TauCeti.TopCat.cellULiftMap (univ : Set B) k j).hom.continuous
        ).subtype_mk _⟩
  let W : Set (diskTop.{0} k) := φ ⁻¹' U_i; let K : Set (diskTop.{0} k) := φ ⁻¹' {x_i}
  have hSp : sphereSub.{0} k ⊆ Kᶜ := fun x hx hEq ↦ by
    have hfr : TauCeti.TopCat.cellULiftMap (univ : Set B) k j x ∈
        (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) := by
      rw [TauCeti.TopCat.cellULiftMap_apply]
      exact cellFrontier_subset_skeletonLT k j
        ⟨(x : ULiftRn.{0} k).down, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hx), rfl⟩
    have hmem := (TauCeti.isCellular_univ_iff.1 hf) k hfr
    have hxi : fB (TauCeti.TopCat.cellULiftMap (univ : Set B) k j x) = map k i 0 :=
      congrArg Subtype.val hEq
    exact TauCeti.notMem_skeletonLT_of_mem_openCell k hx0 (hxi ▸ hmem)
  let ψ : TopCat.of W ⟶ ballTop.{0} k :=
    TopCat.ofHom ⟨fun w ↦ openCellBallHomeo.{0} k i ⟨φ w.1, w.2⟩,
      (openCellBallHomeo.{0} k i).continuous.comp
        ((φ.hom.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2)⟩
  have hψ : Set.MapsTo ψ (Subtype.val ⁻¹' Kᶜ) (punctSub.{0} k) := fun w hw h0 ↦
    hw (Subtype.ext ((openCellBallHomeo_eq_zero_iff k i ⟨φ w.1, w.2⟩).1 h0))
  have hExcW := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of ℤ ℤ)
    ((TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i).preimage
      φ.hom.continuous) (isClosed_singleton.preimage φ.hom.continuous)
    (fun x hx ↦ show (φ x).1 ∈ openCell (C := (univ : Set B)) k i by
      rw [show φ x = x_i from hx]; exact hx0) k
  have hExcU := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    (U := U_i) (K := ({x_i} : Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) (ModuleCat.of ℤ ℤ)
    (TauCeti.isOpen_preimage_val_openCell (C := (univ : Set B)) k subset_rfl i) isClosed_singleton
    (fun y hy ↦ show (y : B) ∈ openCell (C := (univ : Set B)) k i by
      rw [show y = x_i from hy]; exact hx0) k
  have hExcB := isIso_singularHomologyMap_ballToDiskPair ℤ k (ModuleCat.of ℤ ℤ) k
  have hbase : (diskGenIso ℤ k).inv ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := sphereSub.{0} k) (B' := Kᶜ)
        (𝟙 (diskTop.{0} k)) hSp) (ModuleCat.of ℤ ℤ) k ≫
      inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ) (ModuleCat.of ℤ ℤ) k) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of ℤ ℤ) k =
      cellMatrixEntry hf k j i • (ballGenIso ℤ k).inv := by
    let eB : TopPair.ofSubset (punctSub.{0} k) ≅
        TopPair.ofSubset (X := TopCat.of U_i) (Subtype.val ⁻¹' ({x_i}ᶜ :
          Set (TauCeti.skeletonObj (univ : Set B) (k + 1)))) :=
      TopPair.ofSubsetIso (openCellBallHomeo.{0} k i).symm fun v ↦ by
        change (v : ULiftRn.{0} k) ≠ 0 ↔ (openCellBallHomeo.{0} k i).symm v ≠ x_i
        refine ⟨fun hv hEq ↦ hv ?_, fun hne h0 ↦ hne (Subtype.ext (by
          rw [coe_openCellBallHomeo_symm_apply, h0]; rfl))⟩
        have h0 := (openCellBallHomeo_eq_zero_iff k i ((openCellBallHomeo.{0} k i).symm v)).2
          (congrArg Subtype.val hEq)
        rwa [Homeomorph.apply_symm_apply] at h0
    let Biso := TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) eB k ≪≫
      asIso (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
        (ModuleCat.of ℤ ℤ) k)
    rw [← cancel_mono Biso.hom]
    have hRHS : (ballGenIso ℤ k).inv ≫ Biso.hom =
        TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx0 := by
      have hfχ : ∀ x : diskTop.{0} k, TauCeti.TopCat.cellULiftMap (univ : Set B) k i x ∈
          (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := fun x ↦ by
        rw [TauCeti.TopCat.cellULiftMap_apply]
        exact_mod_cast closedCell_subset_skeletonLT k i
          ⟨(x : ULiftRn.{0} k).down, mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 x.2),
            rfl⟩
      let fχ : diskTop.{0} k ⟶ TauCeti.skeletonObj (univ : Set B) (k + 1) :=
        TopCat.ofHom ⟨fun x ↦ ⟨TauCeti.TopCat.cellULiftMap (univ : Set B) k i x, hfχ x⟩,
          (TauCeti.TopCat.cellULiftMap (univ : Set B) k i).hom.continuous.subtype_mk hfχ⟩
      have hMapsχ : Set.MapsTo fχ (diskPunctSub.{0} k) ({x_i}ᶜ) := fun x hx hEq ↦ by
        have hEq' : map k i (x : ULiftRn.{0} k).down = map k i 0 :=
          (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i x).symm.trans
            (congrArg Subtype.val hEq)
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2) with hlt | heq1
        · have hv : (⟨(x : ULiftRn.{0} k).down, mem_ball_zero_iff.2 hlt⟩ : ball (0 : Fin k → ℝ) 1) =
              ⟨0, mem_ball_self one_pos⟩ :=
            (TauCeti.openCellHomeomorph k i).injective (Subtype.ext (by
              rw [TauCeti.openCellHomeomorph_apply, TauCeti.openCellHomeomorph_apply]; exact hEq'))
          exact hx (ULift.ext (congrArg Subtype.val hv))
        · exact TauCeti.notMem_skeletonLT_of_mem_openCell k hx0 <| hEq' ▸
            cellFrontier_subset_skeletonLT (C := (univ : Set B)) k i
              ⟨(x : ULiftRn.{0} k).down, mem_sphere_zero_iff_norm.2 heq1, rfl⟩
      let χ := TopPair.ofSubsetMap fχ hMapsχ
      have hball_χ : ballToDiskPair.{0} k ≫ χ =
          eB.hom ≫ TopPair.excisionMap (X :=
            TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ :=
        TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <|
          (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i _).trans
            ((congrArg (map k i) (congrArg ULift.down (coe_ballToDiskIncl_apply k v))).trans
              (coe_openCellBallHomeo_symm_apply k i v).symm)
      have hdisk_χ : (diskBoundaryPairIsoDisk.{0} k).hom ≫ sphereToPunctPair.{0} k ≫ χ =
          TauCeti.characteristicCellPairMap (univ : Set B) i ≫
            TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
              (TauCeti.notMem_skeletonLT_of_mem_openCell k hx0) :=
        TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
          ((TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k i _).trans
            ((congrArg (map k i) (coe_euclidToDiskHomeo_apply k z)).trans
              (congrArg (map k i) (TauCeti.coe_diskHomeomorphClosedBall_apply z)))).trans
            (TauCeti.coe_characteristicCellPairMap_fst_apply (univ : Set B) i z).symm
      have hBiso : (diskToBallBaseIso ℤ k k).hom ≫ Biso.hom =
          TopPair.singularHomologyMap (sphereToPunctPair.{0} k ≫ χ) (ModuleCat.of ℤ ℤ) k := by
        rw [diskToBallBaseIso_hom]
        dsimp only [Biso, Iso.trans_hom, asIso_hom]
        rw [TopPair.singularHomologyMapIso_hom, Category.assoc,
          ← TopPair.singularHomologyMap_comp, ← hball_χ,
          TopPair.singularHomologyMap_comp, IsIso.inv_hom_id_assoc,
          ← TopPair.singularHomologyMap_comp]
      rw [ballGenIso_inv, Category.assoc, hBiso, diskGenIso_inv, Category.assoc,
        ← TopPair.singularHomologyMap_comp, hdisk_χ, TauCeti.cellLocalClass_def]
    have hψB : TopPair.ofSubsetMap ψ hψ ≫ eB.hom ≫
        TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ =
        TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ ≫
          TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hx ↦ hx) :=
      TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun w ↦ by
        change ((openCellBallHomeo.{0} k i).symm (openCellBallHomeo.{0} k i ⟨φ w.1, w.2⟩)).1 = φ w.1
        rw [Homeomorph.symm_apply_apply]
    have hφ_fac : (diskBoundaryPairIsoDisk.{0} k).hom ≫
        TopPair.ofSubsetMap (B := sphereSub.{0} k) (B' := Kᶜ) (𝟙 (diskTop.{0} k)) hSp ≫
        TopPair.ofSubsetMap (B := Kᶜ) (B' := {x_i}ᶜ) φ (fun _ hx ↦ hx) =
        TauCeti.characteristicCellPairMap (univ : Set B) j ≫
          TauCeti.skeletonPairMap (univ : Set B) (univ : Set B) hf k ≫
          TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx0) :=
      TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
        congrArg fB (((TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k j _).trans
          ((congrArg (map k j) (coe_euclidToDiskHomeo_apply k z)).trans
            (congrArg (map k j) (TauCeti.coe_diskHomeomorphClosedBall_apply z)))).trans
          (TauCeti.coe_characteristicCellPairMap_fst_apply (univ : Set B) j z).symm)
    have hProjLoc : (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
        TopPair.singularHomologyMap (TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
          (TauCeti.notMem_skeletonLT_of_mem_openCell k hx0)) (ModuleCat.of ℤ ℤ) k =
        cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ≫
          TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx0 := by
      refine Sigma.hom_ext _ _ fun l ↦ ?_
      rw [iota_cellCoprodProj_assoc]
      by_cases hli : l = i
      · subst hli
        open TauCeti in
        rw [ite_eq_left rfl, Category.id_comp,
          ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc,
          ← TopPair.singularHomologyMap_comp, cellLocalClass_def]
      · rw [ite_eq_right hli, Limits.zero_comp]
        open TauCeti in
        exact
          ι_cellularChainGroupIso_inv_comp_singularHomologyMap_skeletonPairToComplSingleton_of_ne
            (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx0 hli
    have hψB' := congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) k) hψB
    simp only [TopPair.singularHomologyMap_comp] at hψB'
    have hBiso_hom : Biso.hom = TopPair.singularHomologyMap eB.hom (ModuleCat.of ℤ ℤ) k ≫
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := TauCeti.skeletonObj (univ : Set B) (k + 1)) U_i {x_i}ᶜ)
          (ModuleCat.of ℤ ℤ) k := rfl
    have hLHS1 : (diskGenIso ℤ k).inv ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (B := sphereSub.{0} k) (B' := Kᶜ)
          (𝟙 (diskTop.{0} k)) hSp) (ModuleCat.of ℤ ℤ) k ≫
        inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ)
          (ModuleCat.of ℤ ℤ) k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of ℤ ℤ) k ≫ Biso.hom =
        Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
          TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
          TopPair.singularHomologyMap (TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
            (TauCeti.notMem_skeletonLT_of_mem_openCell k hx0)) (ModuleCat.of ℤ ℤ) k := by
      rw [hBiso_hom, hψB', IsIso.inv_hom_id_assoc, diskGenIso_inv, Category.assoc,
        ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hφ_fac,
        TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
        ← Category.assoc _ (TopPair.singularHomologyMap (TauCeti.characteristicCellPairMap ..) ..),
        ← TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap,
        ← TauCeti.cellularChainGroupMap_def]
      exact Category.assoc _ _ _
    have hMid : TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k
      ≫
        TopPair.singularHomologyMap (TauCeti.skeletonPairToComplSingleton (univ : Set B) x_i
          (TauCeti.notMem_skeletonLT_of_mem_openCell k hx0)) (ModuleCat.of ℤ ℤ) k =
        TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
          cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ≫
          TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx0 := by
      rw [← hProjLoc, Iso.hom_inv_id_assoc]
    refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
      (congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _)).trans <| hLHS1.trans ?_
    refine (congrArg (Sigma.ι _ j ≫ (TauCeti.cellularChainGroupIso _ _ k).inv ≫ ·) hMid).trans ?_
    have hEnd := intEnd_eq_smul_id (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
      (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
      TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
      (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
      cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i)
    have hEnd' := congrArg (· ≫
      TauCeti.cellLocalClass (univ : Set B) (ModuleCat.of ℤ ℤ) x_i hx0) hEnd
    simp only [Category.assoc, Linear.smul_comp, Category.id_comp] at hEnd'
    exact hEnd'.trans (by rw [Linear.smul_comp, hRHS]; rfl)
  have hExcE := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of ℤ ℤ)
    (isOpen_openCellPreimageSet p k i) (isClosed_fiberPreimageSet p k i)
    (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  have hExcE2 := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) (isOpen_openCellPreimageSet p k i)
    (isClosed_fiberPreimageSet p k i) (fiberPreimageSet_subset_openCellPreimageSet p k i) (k + q)
  let g_j : diskTop.{0} k ⊗ F_j ⟶ skelPreimageObj p k :=
    TopPair.Hom.fst (cellTriv Λ k j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j ≫
      preimageSkeletonPairEndo sq hf k)
  have hg_val : ∀ (x : diskTop.{0} k) (e : F_j),
      (g_j (x, e)).1 = fE (Λ.transport (cellRadialPath k j x) e).1 := fun x e ↦
    congrArg fE ((TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply k j _).trans
      (cellTriv_fst_apply_snd Λ k j x e))
  have hpg : ∀ (x : diskTop.{0} k) (e : F_j), p (g_j (x, e)).1 = (φ x : B) := fun x e ↦ by
    rw [hg_val, ← ConcreteCategory.comp_apply, sq.w, ConcreteCategory.comp_apply,
      Λ.transport_apply_coe, Λ.apply_lift, Path.coe_toContinuousMap, (cellRadialPath k j x).target]
    exact congrArg fB (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k j x).symm
  have hMaps_gj : Set.MapsTo g_j (CartesianMonoidalCategory.fst (diskTop.{0} k) F_j ⁻¹' Kᶜ)
      (fiberPreimageSet p k i)ᶜ := fun z hz h0 ↦ hz (Subtype.ext ((hpg z.1 z.2).symm.trans h0))
  let g_jPair := TopPair.ofSubsetMap g_j hMaps_gj
  have hOpen_W : ∀ z : (TopCat.of W ⊗ F_j : TopCat.{0}), g_j (z.1.1,
    z.2) ∈ openCellPreimageSet p k i :=
    fun z ↦ show p (g_j (z.1.1, z.2)).1 ∈ openCell k i from (hpg z.1.1 z.2).symm ▸ z.1.2
  let f_jW : TopCat.of W ⊗ F_j ⟶ TopCat.of (openCellPreimageSet p k i) :=
    TopCat.ofHom ⟨fun z ↦ ⟨g_j (z.1.1, z.2), hOpen_W z⟩,
      (g_j.hom.continuous.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk hOpen_W⟩
  have hMaps_jW : Set.MapsTo f_jW
      (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ))
      (Subtype.val ⁻¹' (fiberPreimageSet p k i)ᶜ) := fun z hz h0 ↦
    hz (Subtype.ext ((hpg z.1.1 z.2).symm.trans h0))
  let g_jW := TopPair.ofSubsetMap f_jW hMaps_jW
  let τ : TopCat.of W ⊗ F_j ⟶ F_i :=
    TopPair.Hom.fst (g_jW ≫ openCellTriv Λ k i) ≫ CartesianMonoidalCategory.snd (ballTop.{0} k) F_i
  have hMapsSkew : Set.MapsTo
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
      (CartesianMonoidalCategory.fst (TopCat.of W) F_j ⁻¹' (Subtype.val ⁻¹' Kᶜ))
      (CartesianMonoidalCategory.fst (ballTop.{0} k) F_i ⁻¹' punctSub.{0} k) := fun _ hz ↦ hψ hz
  have hcompW : g_jW ≫ openCellTriv Λ k i =
      TopPair.ofSubsetMap
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst (TopCat.of W) F_j ≫ ψ) τ)
        hMapsSkew :=
    TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun z ↦ by
      refine Prod.ext ?_ rfl
      exact (openCellTriv_fst_apply Λ k i (f_jW z)).1.trans
        (congrArg (openCellBallHomeo.{0} k i) (Subtype.ext (Subtype.ext (hpg z.1.1 z.2))))
  have hT : ∀ w : TopCat.of W,
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const F_j w)) (𝟙 F_j) ≫ τ) =
      Tji := fun w ↦ by
    let γ₁ := cellRadialPath k j w.1
    have hEqEnd : map k i (ψ w : ULiftRn.{0} k).down =
        fB (map k j (w.1 : ULiftRn.{0} k).down) := by
      rw [← coe_openCellBallHomeo_symm_apply k i (ψ w)]
      change ((openCellBallHomeo.{0} k i).symm (openCellBallHomeo.{0} k i ⟨φ w.1, w.2⟩) : B) = _
      rw [Homeomorph.symm_apply_apply]
      exact congrArg fB (TauCeti.TopCat.cellULiftMap_apply (C := (univ : Set B)) k j w.1)
    let γ₂' : Path (fB (map k j (w.1 : ULiftRn.{0} k).down)) (map k i 0) :=
      (openCellRadialBackPath k i (ψ w)).cast hEqEnd.symm rfl
    have hslice : CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const F_j w))
        (𝟙 F_j) ≫ τ =
        TauCeti.fiberTransport Λ γ₁ ≫ sq.fiberMap (map k j (w.1 : ULiftRn.{0} k).down) ≫
          TauCeti.fiberTransport Λ γ₂' := by
      ext e
      change ((TopPair.Hom.fst (openCellTriv Λ k i) (f_jW (w, e))).2 : E) = _
      rw [(openCellTriv_fst_apply Λ k i (f_jW (w, e))).2]
      have hvEq : openCellBallHomeo.{0} k i
          ⟨⟨p (f_jW (w, e)).1.1, (f_jW (w, e)).1.2⟩, (f_jW (w, e)).2⟩ = ψ w :=
        congrArg (openCellBallHomeo.{0} k i) (Subtype.ext (Subtype.ext (hpg w.1 e)))
      have hmid : (f_jW (w, e)).1.1 = (sq.fiberMap _ (TauCeti.fiberTransport Λ γ₁ e)).1 :=
        (hg_val w.1 e).trans rfl
      change _ = (Λ.transport γ₂' _).1; rw [Λ.transport_apply_coe]
      exact congrFun (congrArg DFunLike.coe (Λ.lift_congr hmid (by rw [hvEq]; rfl) _ _)) 1
    rw [hslice, Functor.map_comp, Functor.map_comp,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ ℤ,
      singularHomologyMap_fiberTransport_eq_scFiberTransIso Λ ℤ,
      ← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ _ _ q γ₁,
      TauCeti.TopCat.fiberHomologyTransport_naturality_assoc
        (serreFibrations_of_liftingFunction Λ) _ q sq (serreFibrations_of_liftingFunction Λ) γ₁,
      fiberHomologyTransport_eq_scFiberTransIso Λ ℤ, scFiberTransIso_trans]
  have hskew := singularHomologyCrossRel_comp_skewMap_ball (R := ℤ) (V := ULiftRn.{0} k)
    one_pos ψ hψ τ q Tji hT
  have hskew' : TopCat.singularHomologyCrossRel (TopCat.of W) F_j (Subtype.val ⁻¹' Kᶜ)
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k q (k + q) rfl ≫
      TopPair.singularHomologyMap (g_jW ≫ openCellTriv Λ k i)
        (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) (k + q) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of ℤ ℤ) k ⊗ₘ Tji) ≫
        TopCat.singularHomologyCrossRel (ballTop.{0} k) F_i (punctSub.{0} k)
          (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k q (k + q) rfl := by
    rw [hcompW]; revert hskew; rw [finrank_uliftRn k]; exact id
  let incW : TopCat.of W ⟶ diskTop.{0} k :=
    TopPair.Hom.fst (TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ)
  have hmapW : Set.MapsTo incW (Subtype.val ⁻¹' Kᶜ) Kᶜ := fun _ hx ↦ hx
  have hExcComm : TopPair.ofSubsetMap (incW ⊗ₘ 𝟙 F_j)
      (TopCat.mapsTo_tensorHom_preimage_fst incW (𝟙 F_j) hmapW) ≫ g_jPair =
      g_jW ≫ TopPair.excisionMap (X := skelPreimageObj p k) (openCellPreimageSet p k i)
        (fiberPreimageSet p k i)ᶜ :=
    TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hlocal : TopCat.singularHomologyCrossRel (diskTop.{0} k) F_j Kᶜ (ModuleCat.of ℤ ℤ)
        (ModuleCat.of ℤ ℤ) k q (k + q) rfl ≫
      TopPair.singularHomologyMap g_jPair (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) (k + q) ≫
      inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
        (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) (k + q)) ≫
      TopPair.singularHomologyMap (openCellTriv Λ k i) (ModuleCat.of ℤ ℤ ⊗
        ModuleCat.of ℤ ℤ) (k + q) =
      ((inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ)
          (ModuleCat.of ℤ ℤ) k) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of ℤ ℤ) k) ⊗ₘ Tji) ≫
      TopCat.singularHomologyCrossRel (ballTop.{0} k) F_i (punctSub.{0} k)
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k q (k + q) rfl := by
    have hnatE := TopCat.singularHomologyCrossRel_naturality (TopCat.of W) F_j
      (Subtype.val ⁻¹' Kᶜ) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k q (k + q) rfl
      incW hmapW (𝟙 F_j)
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at hnatE
    have hExcPair : TopPair.ofSubsetMap (B := Subtype.val ⁻¹' Kᶜ) (B' := Kᶜ) incW hmapW =
        TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ :=
      TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _)
    rw [hExcPair] at hnatE
    rw [← cancel_epi (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := diskTop.{0} k) W Kᶜ) (ModuleCat.of ℤ ℤ) k ▷ _),
      ← Category.assoc, ← Category.assoc, ← Category.assoc, hnatE,
      Category.assoc, Category.assoc, Category.assoc,
      ← TopPair.singularHomologyMap_comp_assoc, hExcComm, TopPair.singularHomologyMap_comp_assoc,
      IsIso.hom_inv_id_assoc, ← TopPair.singularHomologyMap_comp, hskew',
      whiskerRight_comp_tensorHom_assoc, IsIso.hom_inv_id_assoc]
  have hfac : ((cellTriv Λ k j ≫ TauCeti.TopCat.cellDiskPullbackPairMap p (univ : Set B) k j) ≫
      preimageSkeletonPairEndo sq hf k) ≫ skelPairToComplFiber (p := p) k i =
      TopPair.ofSubsetMap (𝟙 (diskTop.{0} k) ⊗ₘ 𝟙 F_j)
        (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (diskTop.{0} k)) (𝟙 F_j) hSp) ≫ g_jPair :=
    TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hnatSp := TopCat.singularHomologyCrossRel_naturality (diskTop.{0} k) F_j (sphereSub.{0} k)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k q (k + q) rfl (𝟙 (diskTop.{0} k)) hSp (𝟙 F_j)
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at hnatSp
  have hlamExc : inv (TopPair.singularHomologyMap (TopPair.excisionMap (X := skelPreimageObj p k)
        (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ)
        (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) (k + q)) ≫ (coeffLamPair ℤ _ (k + q)).hom =
      (coeffLamPair ℤ _ (k + q)).hom ≫ inv (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := skelPreimageObj p k)
          (openCellPreimageSet p k i) (fiberPreimageSet p k i)ᶜ) (ModuleCat.of ℤ ℤ) (k + q)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (coeffLamPair_hom_naturality ℤ _ (k + q)).symm
  rw [cellSummand_def, probe_def, thetaDisk_hom]
  simp only [Category.assoc]
  rw [← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, hfac, TopPair.singularHomologyMap_comp_assoc,
    ← reassoc_of% (coeffLamPair_hom_naturality ℤ (TopPair.ofSubsetMap (𝟙 (diskTop.{0} k) ⊗ₘ 𝟙 F_j)
      (TopCat.mapsTo_tensorHom_preimage_fst (𝟙 (diskTop.{0} k)) (𝟙 F_j) hSp)) (k + q)),
    ← reassoc_of% (coeffLamPair_hom_naturality ℤ g_jPair (k + q)),
    ← reassoc_of% hlamExc, ← coeffLamPair_hom_naturality, ← reassoc_of% hnatSp,
    ← comp_whiskerRight_assoc, reassoc_of% hlocal,
    whiskerRight_comp_tensorHom_assoc, Category.assoc (diskGenIso ℤ k).inv, hbase, thetaBall_hom]
  have hsmul : (cellMatrixEntry hf k j i • (ballGenIso ℤ k).inv) ⊗ₘ Tji =
      (ModuleCat.of ℤ ℤ ◁ (cellMatrixEntry hf k j i • Tji)) ≫ ((ballGenIso ℤ k).inv ▷ _) := by
    have hR : ∀ {A B C : ModuleCat.{0} ℤ} (c : ℤ) (f : A ⟶ B), (c • f) ▷ C = c • (f ▷ C) := by
      intro A B C c f
      have hneg : (-f) ▷ C = -(f ▷ C) := eq_neg_of_add_eq_zero_left <| by
        rw [← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
          MonoidalPreadditive.zero_whiskerRight]
      induction c using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_smul, one_smul, add_smul, one_smul, MonoidalPreadditive.add_whiskerRight, ih]
      | pred n ih =>
        rw [sub_smul, one_smul, sub_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg,
          MonoidalPreadditive.add_whiskerRight, ih, hneg]
    have hL : ∀ {A B C : ModuleCat.{0} ℤ} (c : ℤ) (g : B ⟶ C), A ◁ (c • g) = c • (A ◁ g) := by
      intro A B C c g
      have hneg : A ◁ (-g) = -(A ◁ g) := eq_neg_of_add_eq_zero_left <| by
        rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel,
          MonoidalPreadditive.whiskerLeft_zero]
      induction c using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_smul, one_smul, add_smul, one_smul, MonoidalPreadditive.whiskerLeft_add, ih]
      | pred n ih =>
        rw [sub_smul, one_smul, sub_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg,
          MonoidalPreadditive.whiskerLeft_add, ih, hneg]
    rw [tensorHom_def, hR, hL, Linear.smul_comp, Linear.smul_comp, ← tensorHom_def, tensorHom_def']
  rw [hsmul]; simp only [Category.assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc]; rfl

/-- Induced chain endomorphism of `serreFirstPageRow p ℤ q` for a cellular fibration map. -/
def serreFirstPageRowMap {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {fE : E ⟶ E} {fB : B ⟶ B} (sq : CommSq fE p p fB)
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ))) (q : ℕ) :
    serreFirstPageRow p ℤ q ⟶ serreFirstPageRow p ℤ q where
  f k := ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
    (TauCeti.monotone_preimageSkeleton p) (TauCeti.monotone_preimageSkeleton p) fE
    (mapsTo_preimageSkeleton_of_isCellular sq hf)).hom 2 le_rfl).f
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
  comm' _ _ _ := ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
    (TauCeti.monotone_preimageSkeleton p) (TauCeti.monotone_preimageSkeleton p) fE
    (mapsTo_preimageSkeleton_of_isCellular sq hf)).hom 2 le_rfl).comm _ _

/-- **Cellular `E¹`-Page Naturality.** The lifting-function identification of the `q`-th
first-page
  row with `C_*(B; ℤ) ⊗ H_q(p⁻¹(b₀); ℤ)` is natural for cellular fibration maps. -/
theorem serreFirstPageRow_naturality {E B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace B] {p : E ⟶ B}
    (Λ : TauCeti.LiftingFunction p.hom) {fE : E ⟶ E} {fB : B ⟶ B} (sq : CommSq fE p p fB)
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ))) (b₀ : B) (q : ℕ) :
    let M := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (p.fiber b₀)
    let ψF : M ⟶ M := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
      (sq.fiberMap b₀) ≫ (scFiberTransIso Λ ℤ (fB b₀) b₀ q).hom
    let eRow := serreFirstPageRowIsoCellularChainComplexOfLifting Λ ℤ b₀ q ≪≫
      (cellularChainComplexTensorIso (univ : Set B) ℤ M).symm
    serreFirstPageRowMap sq hf q ≫ eRow.hom =
      eRow.hom ≫ tensorRightEndo (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of ℤ ℤ))
        (TauCeti.cellularChainComplexMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ)) ψF :=
          by
  intro M ψF eRow
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  have hstep : ((serreFirstPageRowMap sq hf q).f k) ≫ (serreFirstPageXIsoPreimagePair p ℤ k q).hom =
      (serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
        TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k + q)
          := by
    have hnat := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality
      (ModuleCat.of ℤ ℤ) (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) fE
      (mapsTo_preimageSkeleton_of_isCellular sq hf)
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1)
      rfl rfl (-((k + q : ℕ) : ℤ)) (by omega) (k + q) (by omega)
    have hEq := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
      (C := (univ : Set B)) (p := p) k ((k : ℤ) - 1) rfl
    have hP : TauCeti.filteredSpaceStepMap (TauCeti.monotone_preimageSkeleton (C :=
      (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) fE
        (mapsTo_preimageSkeleton_of_isCellular sq hf) (by omega : (k : ℤ) - 1 ≤ (k : ℤ) - 1 + 1) ≫
        eqToHom hEq = eqToHom hEq ≫ preimageSkeletonPairEndo sq hf k := by
      refine TopPair.hom_ext_of_fst _ ?_
      have hcoe : ∀ {A₁ B₁ A₂ B₂ : Set E} {h₁ : B₁ ⊆ A₁} {h₂ : B₂ ⊆ A₂}
          (hA : A₁ = A₂) (hB : B₁ = B₂) (he : TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂)
          (x : (TopPair.ofInclusion h₁).fst), (TopPair.Hom.fst (eqToHom he) x).1 = x.1 := by
        rintro A₁ B₁ _ _ _ _ rfl rfl _ _; rfl
      ext x; apply Subtype.ext; rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      change (TopPair.Hom.fst (eqToHom hEq) _).1 = fE (TopPair.Hom.fst (eqToHom hEq) x).1
      have hA : TauCeti.preimageSkeleton (univ : Set B) p ((k : ℤ) - 1 + 1) =
          p ⁻¹' (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) := by
        rw [TauCeti.preimageSkeleton_def]; congr 3
        exact_mod_cast (by omega : ((k : ℤ) - 1 + 1 + 1).toNat = k + 1)
      have hB : TauCeti.preimageSkeleton (univ : Set B) p ((k : ℤ) - 1) =
          p ⁻¹' (skeletonLT (univ : Set B) (k : ℕ∞) : Set B) := by
        rw [TauCeti.preimageSkeleton_def]; congr 3
        exact_mod_cast (by omega : ((k : ℤ) - 1 + 1).toNat = k)
      rw [hcoe hA hB hEq, hcoe hA hB hEq]; rfl
    have hPh := congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) (k + q)) hP
    simp only [TopPair.singularHomologyMap_comp] at hPh
    have hEqH : ∀ {P₁ P₂ : TopPair.{0}} (h : P₁ = P₂),
        TopPair.singularHomologyMap (eqToHom h) (ModuleCat.of ℤ ℤ) (k + q) =
          eqToHom (congrArg (fun P ↦ P.singularHomology (ModuleCat.of ℤ ℤ) (k + q)) h) := by
      rintro P₁ _ rfl; simp
    let eEq := eqToHom (congrArg (fun P ↦ P.singularHomology (ModuleCat.of ℤ ℤ) (k + q)) hEq)
    have hPh' : TopPair.singularHomologyMap
          (TauCeti.filteredSpaceStepMap (TauCeti.monotone_preimageSkeleton p)
            (TauCeti.monotone_preimageSkeleton p) fE (mapsTo_preimageSkeleton_of_isCellular sq hf)
            (Int.le_add_one (le_refl ((k : ℤ) - 1)))) (ModuleCat.of ℤ ℤ) (k + q) ≫ eEq =
        eEq ≫ TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k
          + q) := by
      simpa only [hEqH hEq] using hPh
    let α := (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of ℤ ℤ)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) ((k : ℤ) - 1) ((k : ℤ) - 1 + 1) rfl rfl
      (-((k + q : ℕ) : ℤ)) (by omega) (k + q) (by omega)).hom
    let fSS := ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) fE
      (mapsTo_preimageSkeleton_of_isCellular sq hf)).hom 2 le_rfl).f
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
    have hL1 : fSS ≫ (𝟙 _ ≫ α ≫ eEq) = (fSS ≫ α) ≫ eEq := by
      rw [Category.id_comp, Category.assoc]
    have hR1 : (𝟙 _ ≫ α ≫ eEq) ≫
          TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k + q)
            =
        α ≫ eEq ≫
          TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k + q)
            := by
      rw [Category.id_comp, Category.assoc]
    exact hL1.trans <| (congrArg (· ≫ eEq) hnat).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (α ≫ ·) hPh').trans hR1.symm
  let eFull : (∐ fun _ : cell (univ : Set B) k ↦ M) ≅
      TauCeti.cellularChainGroup (univ : Set B) (ModuleCat.of ℤ ℤ) k ⊗ M :=
    (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm) ≪≫
      asIso (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ)) ≪≫
      whiskerRightIso (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm M
  have heRow_f : eRow.hom.f k = (serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
      (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫
      eqToHom (congrArg (tensorRight M).obj
        (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm) := by
    have h1 : eRow.hom.f k = ((serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫
        (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫
        eqToHom (congrArg (tensorRight M).obj
          (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm)) ≫
        ((cellularChainComplexTensorIso (univ : Set B) ℤ M).hom.f k ≫
          (cellularChainComplexTensorIso (univ : Set B) ℤ M).inv.f k) := by
      simp only [Category.assoc]; rfl
    rw [h1, ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    exact Category.comp_id _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, heRow_f, reassoc_of% hstep]
  have hcast : eqToHom (congrArg (tensorRight M).obj
      (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm) ≫
      (tensorRightEndo (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of ℤ ℤ))
        (TauCeti.cellularChainComplexMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ)) ψF).f
          k =
      (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF) ≫
      eqToHom (congrArg (tensorRight M).obj
        (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm) := by
    have h1 : ∀ {X₁ X₂ : ModuleCat.{0} ℤ} (h : X₁ = X₂) (g : X₂ ⟶ X₂),
        eqToHom (congrArg (tensorRight M).obj h.symm) ≫ ((eqToHom h ≫ g ≫ eqToHom h.symm) ⊗ₘ ψF) =
          (g ⊗ₘ ψF) ≫ eqToHom (congrArg (tensorRight M).obj h.symm) := by
      rintro X₁ _ rfl g; simp
    exact h1 (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k) _
  have hmid : TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ)
        (k + q) ≫ (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom =
      (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫ eFull.hom ≫
        (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF)
          := by
    rw [← cancel_mono eFull.inv, ← cancel_epi (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    refine Sigma.hom_ext _ _ fun j ↦
      coprod_hom_ext_of_cellCoprodProj (univ : Set B) ℤ M k fun i ↦ ?_
    have hProj : (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv ≫
        cellCoprodProj (univ : Set B) ℤ M k i =
        probe Λ ℤ k q i ≫ (thetaBall ℤ k q (p.fiber (map k i 0))).inv ≫
          (scFiberTransIso Λ ℤ b₀ (map k i 0) q).inv := by
      rw [Iso.inv_comp_eq]; refine Sigma.hom_ext _ _ fun l ↦ ?_
      rw [iota_cellCoprodProj, iota_preimageSkeletonIsoCoprod_hom_assoc]
      by_cases hli : l = i
      · subst hli; rw [ite_eq_left rfl, ← Category.assoc (cellSummand ..),
          cellSummand_comp_probe_self, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      · rw [ite_eq_right hli, ← Category.assoc (cellSummand ..),
          cellSummand_comp_probe_of_ne Λ ℤ k q hli, zero_comp, comp_zero]
    have hL : Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
        ((preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom ≫
          TopPair.singularHomologyMap (preimageSkeletonPairEndo sq hf k) (ModuleCat.of ℤ ℤ) (k + q)
            ≫
          (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).inv) ≫ cellCoprodProj (univ : Set B) ℤ M k i =
        cellMatrixEntry hf k j i • ψF := by
      rw [Category.assoc, Category.assoc, hProj, ← Category.assoc (Sigma.ι _ j)]
      rw [show Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
        (preimageSkeletonIsoCoprod Λ ℤ b₀ k q).hom =
          (scFiberTransIso Λ ℤ b₀ (map k j 0) q).hom ≫ cellSummand Λ ℤ k q j from
          iota_preimageSkeletonIsoCoprod_hom Λ ℤ b₀ k q j]
      rw [Category.assoc (scFiberTransIso Λ ℤ b₀ (map k j 0) q).hom,
        ← Category.assoc (cellSummand Λ ℤ k q j),
        ← Category.assoc (cellSummand Λ ℤ k q j ≫ _),
        Category.assoc (cellSummand Λ ℤ k q j),
        cellSummand_comp_fE_comp_probe Λ sq hf k q j i,
        Category.assoc, Iso.hom_inv_id_assoc, Linear.smul_comp, Linear.comp_smul]
      congr 1
      let γ : Path b₀ (map k j 0) := (PathConnectedSpace.joined b₀ (map k j 0)).somePath
      rw [← fiberHomologyTransport_eq_scFiberTransIso Λ ℤ b₀ (map k j 0) q γ,
        ← Category.assoc,
        TauCeti.TopCat.fiberHomologyTransport_naturality_assoc
          (serreFibrations_of_liftingFunction Λ) _ q sq (serreFibrations_of_liftingFunction Λ) γ,
        fiberHomologyTransport_eq_scFiberTransIso Λ ℤ, scFiberTransIso_trans,
        show (scFiberTransIso Λ ℤ (fB b₀) (map k i 0) q).hom =
          (scFiberTransIso Λ ℤ (fB b₀) b₀ q).hom ≫ (scFiberTransIso Λ ℤ b₀ (map k i 0) q).hom from
          (scFiberTransIso_trans Λ ℤ (fB b₀) b₀ (map k i 0) q).symm,
        Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hR : Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
        (eFull.hom ≫ (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf
            (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF) ≫ eFull.inv) ≫ cellCoprodProj (univ : Set B) ℤ M k i =
        cellMatrixEntry hf k j i • ψF := by
      have hProjR : inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦
        ModuleCat.of ℤ ℤ)) ≫
          (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm).inv ≫ cellCoprodProj (univ : Set B) ℤ M k i =
          (cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ▷ M) ≫ (λ_ M).hom := by
        rw [← cancel_epi (sigmaComparison (tensorRight M) _)]
        refine Sigma.hom_ext _ _ fun l ↦ ?_
        simp only [IsIso.hom_inv_id_assoc, Sigma.ι_mapIso_inv_assoc, Iso.symm_inv,
          iota_cellCoprodProj]
        rw [reassoc_of% (ι_comp_sigmaComparison (tensorRight M) _ l)]
        change ((λ_ M).hom ≫ _) = (Sigma.ι _ l ▷ M) ≫
          (cellCoprodProj _ ℤ (ModuleCat.of ℤ ℤ) k i ▷ M) ≫ (λ_ M).hom
        rw [← comp_whiskerRight_assoc, iota_cellCoprodProj]; split_ifs <;> simp
      have hιs : Sigma.ι (fun _ : cell (univ : Set B) k ↦
        (tensorRight M).obj (ModuleCat.of ℤ ℤ)) j ≫
          sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) =
          (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ▷ M) :=
        ι_comp_sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j
      have hM : ((Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
          TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
          cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i) ⊗ₘ ψF) =
        ((cellMatrixEntry hf k j i • 𝟙 (ModuleCat.of ℤ ℤ)) ⊗ₘ ψF) := by
        congr 1; exact intEnd_eq_smul_id _
      have htail : (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ▷ M) ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ▷ M ≫
          (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ
            ψF) ≫
          (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M ≫
          (cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ▷ M) =
          ((cellMatrixEntry hf k j i • 𝟙 (ModuleCat.of ℤ ℤ)) ⊗ₘ ψF) := by
        refine (by simp only [tensorHom_comp_whiskerRight_assoc,
          tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, Category.assoc] :
            _ = (((Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ≫
              (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ≫
              TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ≫
              (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ≫
              cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i)) ⊗ₘ ψF)).trans hM
      have hstep1 : Sigma.ι (fun _ : cell (univ : Set B) k ↦ M) j ≫
          (eFull.hom ≫ (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf
            (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF) ≫ eFull.inv) ≫ cellCoprodProj (univ : Set B) ℤ M k i =
          (λ_ M).inv ≫ (Sigma.ι (fun _ : cell (univ : Set B) k ↦
            (tensorRight M).obj (ModuleCat.of ℤ ℤ)) j ≫
            sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ)) ≫
            (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ▷ M ≫
            (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ
              ψF) ≫
            (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M ≫
            (inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦
              ModuleCat.of ℤ ℤ)) ≫
              (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm).inv ≫
                cellCoprodProj (univ : Set B) ℤ M k i) := by
        simp only [eFull, Iso.trans_hom, Iso.trans_inv, asIso_hom, asIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom,
          Sigma.ι_mapIso_hom_assoc, Category.assoc]; rfl
      refine hstep1.trans ?_
      have hstep2 := congrArg (fun a ↦ (λ_ M).inv ≫ a ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ▷ M ≫
        (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF)
          ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M ≫
        (inv (sigmaComparison (tensorRight M) (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ)) ≫
          (Limits.Sigma.mapIso fun _ ↦ (λ_ M).symm).inv ≫
            cellCoprodProj (univ : Set B) ℤ M k i)) hιs
      refine hstep2.trans ?_
      have hstep3 := congrArg (fun b ↦ (λ_ M).inv ≫
        (Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ▷ M) ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ▷ M ≫
        (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ ψF)
          ≫
        (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M ≫ b) hProjR
      refine hstep3.trans ?_
      have hstep4 : (λ_ M).inv ≫
          ((Sigma.ι (fun _ : cell (univ : Set B) k ↦ ModuleCat.of ℤ ℤ) j ▷ M) ≫
            (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).inv ▷ M ≫
            (TauCeti.cellularChainGroupMap (univ : Set B) (univ : Set B) hf (ModuleCat.of ℤ ℤ) k ⊗ₘ
              ψF) ≫
            (TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of ℤ ℤ) k).hom ▷ M ≫
            (cellCoprodProj (univ : Set B) ℤ (ModuleCat.of ℤ ℤ) k i ▷ M)) ≫ (λ_ M).hom =
          (λ_ M).inv ≫ ((cellMatrixEntry hf k j i • 𝟙 (ModuleCat.of ℤ ℤ)) ⊗ₘ ψF) ≫ (λ_ M).hom :=
        congrArg (fun c ↦ (λ_ M).inv ≫ c ≫ (λ_ M).hom) htail
      have hstep5 : (λ_ M).inv ≫ ((cellMatrixEntry hf k j i • 𝟙 (ModuleCat.of ℤ ℤ)) ⊗ₘ ψF) ≫
          (λ_ M).hom = cellMatrixEntry hf k j i • ψF := by
        have hs : (cellMatrixEntry hf k j i • 𝟙 (ModuleCat.of ℤ ℤ)) ⊗ₘ ψF =
            cellMatrixEntry hf k j i • (𝟙 (ModuleCat.of ℤ ℤ) ⊗ₘ ψF) :=
          ModuleCat.hom_ext <| TensorProduct.ext' fun a y ↦ by
            change (cellMatrixEntry hf k j i • a) ⊗ₜ[ℤ] ψF.hom y =
              cellMatrixEntry hf k j i • (a ⊗ₜ[ℤ] ψF.hom y)
            exact TensorProduct.smul_tmul' _ _ _
        rw [hs, Linear.smul_comp, Linear.comp_smul, id_tensorHom]
        congr 1; exact (Iso.inv_comp_eq _).2 (MonoidalCategory.leftUnitor_naturality ψF)
      exact (by simp only [Category.assoc] : _ = _).trans (hstep4.trans hstep5)
    simpa only [Category.assoc] using hL.trans hR.symm
  have h1 := congrArg ((serreFirstPageXIsoPreimagePair p ℤ k q).hom ≫ · ≫
    eqToHom (congrArg (tensorRight M).obj
      (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of ℤ ℤ) k).symm)) hmid
  simpa only [Category.assoc, hcast] using h1

/-! ### Part E-3: Row Homology ↔ `E²_{k, q}` with Naturality -/

private def scHomologyIsoCokernel {S : ShortComplex (ModuleCat.{0} ℤ)} (hg : S.g = 0) :
    S.homology ≅ cokernel S.f :=
  have := S.isIso_homologyι hg
  asIso S.homologyι ≪≫ S.opcyclesIsoCokernel

private lemma scHomologyIsoCokernel_naturality {S T : ShortComplex (ModuleCat.{0} ℤ)}
    (φ : S ⟶ T) (hS : S.g = 0) (hT : T.g = 0) :
    ShortComplex.homologyMap φ ≫ (scHomologyIsoCokernel hT).hom =
      (scHomologyIsoCokernel hS).hom ≫ cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm := by
  have := S.isIso_homologyι hS; have := T.isIso_homologyι hT
  dsimp only [scHomologyIsoCokernel, Iso.trans_hom, asIso_hom]
  rw [ShortComplex.homologyι_naturality_assoc, Category.assoc]
  congr 1; rw [← cancel_epi S.pOpcycles, ShortComplex.p_opcyclesMap_assoc]
  simp [ShortComplex.opcyclesIsoCokernel]

private lemma complex_d_eq {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} ℤ) c) {a a' b b' : ι} (ha : a = a') (hb : b = b') :
    K.d a b = eqToHom (congrArg K.X ha) ≫ K.d a' b' ≫ eqToHom (congrArg K.X hb.symm) := by
  subst ha hb; simp

private def cokernelIsoOfSquare {A₁ A₂ B₁ B₂ : ModuleCat.{0} ℤ}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂)
    (h : e₁.hom ≫ g = f ≫ e₂.hom) : cokernel f ≅ cokernel g where
  hom := cokernel.desc f (e₂.hom ≫ cokernel.π g)
    (by rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero])
  inv := cokernel.desc g (e₂.inv ≫ cokernel.π f)
    (by rw [← cancel_epi e₁.hom, ← Category.assoc, h, Category.assoc,
          Iso.hom_inv_id_assoc, cokernel.condition, comp_zero])
  hom_inv_id := coequalizer.hom_ext (by simp)
  inv_hom_id := coequalizer.hom_ext (by simp)

private def rowToPageTwoHomologyIso {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (q : ℕ) :
    ∀ k : ℕ, (serreFirstPageRow p ℤ q).homology k ≅
      (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2).sc
        (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)).homology
  | 0 =>
    let E₂ := (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2
    let pq : ℤ × ℤ := (1 - (q : ℤ) - 2 * ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ) - 1)
    have hprevR : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' rfl
    have hprevE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev pq =
        (1 - (q : ℤ) - 2 * ((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (by simp [pq, ComplexShape.up'])
    have hX1 : ((serreFirstPageRow p ℤ q).sc 0).X₁ = (E₂.sc pq).X₁ := by
      change (serreFirstPageRow p ℤ q).X _ = E₂.X _; rw [hprevR, hprevE]; rfl
    have hX2 : ((serreFirstPageRow p ℤ q).sc 0).X₂ = (E₂.sc pq).X₂ := rfl
    have hcomm1 : (eqToIso hX1).hom ≫ (E₂.sc pq).f =
        ((serreFirstPageRow p ℤ q).sc 0).f ≫ (eqToIso hX2).hom := by
      change eqToHom hX1 ≫ E₂.d _ pq = (serreFirstPageRow p ℤ q).d _ 0 ≫ eqToHom hX2
      rw [complex_d_eq E₂ hprevE rfl, complex_d_eq (serreFirstPageRow p ℤ q) hprevR rfl,
        serreFirstPageRow_d]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, eqToHom_trans]; rfl
    have hgR : ((serreFirstPageRow p ℤ q).sc 0).g = 0 :=
      (serreFirstPageRow p ℤ q).shape 0 _ fun h ↦ by
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
    have hnextE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
        (1 - 2 * (-1 : ℤ) - (q : ℤ), (-1 : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
        (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
    have hgE : (E₂.sc pq).g = 0 :=
      (by change IsZero (E₂.X _); rw [hnextE]
          exact isZero_serreSpectralSequence_page_two_of_neg hp ℤ (Or.inl (by omega)) :
          IsZero ((E₂.sc pq).X₃)).eq_of_tgt _ _
    scHomologyIsoCokernel hgR ≪≫
      cokernelIsoOfSquare (eqToIso hX1) (eqToIso hX2) hcomm1 ≪≫
      (scHomologyIsoCokernel hgE).symm
  | m + 1 =>
    let E₂ := (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2
    let pq : ℤ × ℤ := (1 - (q : ℤ) - 2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ) - 1)
    have hprevR : (ComplexShape.down ℕ).prev (m + 1) = m + 2 := (ComplexShape.down ℕ).prev_eq' rfl
    have hprevE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev pq =
        (1 - (q : ℤ) - 2 * ((m + 2 : ℕ) : ℤ), ((m + 2 : ℕ) : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq'
        (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
    have hnextR : (ComplexShape.down ℕ).next (m + 1) = m := (ComplexShape.down ℕ).next_eq' rfl
    have hnextE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
        (1 - (q : ℤ) - 2 * (m : ℤ), (m : ℤ) - 1) :=
      (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
        (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
    have hX1 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₁ = (E₂.sc pq).X₁ := by
      change (serreFirstPageRow p ℤ q).X _ = E₂.X _; rw [hprevR, hprevE]; rfl
    have hX2 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₂ = (E₂.sc pq).X₂ := rfl
    have hX3 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₃ = (E₂.sc pq).X₃ := by
      change (serreFirstPageRow p ℤ q).X _ = E₂.X _; rw [hnextR, hnextE]; rfl
    ShortComplex.homologyMapIso <| ShortComplex.isoMk (eqToIso hX1) (eqToIso hX2) (eqToIso hX3)
      (by
        change eqToHom hX1 ≫ E₂.d _ pq =
          (serreFirstPageRow p ℤ q).d _ (m + 1) ≫ eqToHom hX2
        rw [complex_d_eq (serreFirstPageRow p ℤ q) hprevR rfl, serreFirstPageRow_d,
          complex_d_eq E₂ hprevE rfl]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans])
      (by
        change eqToHom hX2 ≫ E₂.d pq _ =
          (serreFirstPageRow p ℤ q).d (m + 1) _ ≫ eqToHom hX3
        rw [complex_d_eq (serreFirstPageRow p ℤ q) rfl hnextR, serreFirstPageRow_d,
          complex_d_eq E₂ rfl hnextE]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl)

/-- Isomorphism identifying the `k`-th homology of `serreFirstPageRow p ℤ q` with `E²_{k, q}`. -/
def rowHomologyIsoPageTwo {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (q k : ℕ) :
    (serreFirstPageRow p ℤ q).homology k ≅ ((homologicalSerreSS p ℤ).page 2 le_rfl).X (k, q) :=
  rowToPageTwoHomologyIso hp q k ≪≫
    (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).iso 2 3
      (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) rfl le_rfl ≪≫
    eqToIso (by rw [homologicalSerreSS_page_X]; congr 1; ext <;> omega)

/-- **Cellular `E²`-Page Row Naturality.** `rowHomologyIsoPageTwo` commutes with cellular
fibration
  endomorphisms. -/
theorem rowHomologyIsoPageTwo_naturality {E B : TopCat.{0}} [T2Space B]
    [CWComplex (univ : Set B)] {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    {fE : E ⟶ E} {fB : B ⟶ B} (sq : CommSq fE p p fB)
    (hf : TauCeti.IsCellular (univ : Set B) (univ : Set B)
      (TopCat.ofHom (fB.hom.restrictPreimage univ))) (q k : ℕ) :
    HomologicalComplex.homologyMap (serreFirstPageRowMap sq hf q) k ≫
      (rowHomologyIsoPageTwo hp q k).hom =
    (rowHomologyIsoPageTwo hp q k).hom ≫
      ((homologicalSerreSSMap sq hf ℤ).hom 2 le_rfl).f (k, q) := by
  let Φ := TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of ℤ ℤ)
    (TauCeti.monotone_preimageSkeleton p) (TauCeti.monotone_preimageSkeleton p) fE
    (mapsTo_preimageSkeleton_of_isCellular sq hf)
  let pq : ℤ × ℤ := (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)
  have hcast : ∀ {a b : ℤ × ℤ} (h : a = b),
      ((Φ.hom 3 (by omega)).f a) ≫ eqToHom (congrArg ((TauCeti.TopCat.serreSpectralSequence
          (univ : Set B) p ℤ).page 3 (by omega)).X h) =
        eqToHom (congrArg ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 3
          (by omega)).X h) ≫ ((Φ.hom 3 (by omega)).f b) := by
    rintro a _ rfl; simp
  have hH : HomologicalComplex.homologyMap (serreFirstPageRowMap sq hf q) k ≫
      (rowToPageTwoHomologyIso hp q k).hom =
      (rowToPageTwoHomologyIso hp q k).hom ≫
        HomologicalComplex.homologyMap (Φ.hom 2 le_rfl) pq := by
    cases k with
    | zero =>
      dsimp only [rowToPageTwoHomologyIso, Iso.trans_hom, Iso.symm_hom]
      have hzeroR : ((serreFirstPageRow p ℤ q).sc 0).g = 0 :=
        (serreFirstPageRow p ℤ q).shape 0 _ fun h ↦ by
          change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega
      have hzeroE : (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2).sc pq).g =
        0 := by
        have hnextE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
            (1 - 2 * (-1 : ℤ) - (q : ℤ), (-1 : ℤ) - 1) :=
          (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
            (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
        exact (by change IsZero (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page
          2).X _)
                  rw [hnextE]
                  exact isZero_serreSpectralSequence_page_two_of_neg hp ℤ (Or.inl (by omega)) :
            IsZero ((((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2).sc
              pq).X₃)).eq_of_tgt _ _
      have hnat1 := scHomologyIsoCokernel_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ 0).map (serreFirstPageRowMap sq hf q))
        hzeroR hzeroR
      have hnat2 := scHomologyIsoCokernel_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl))
        hzeroE hzeroE
      refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hnat1).trans ?_
      refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
      rw [← cancel_mono (scHomologyIsoCokernel hzeroE).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc]
      change _ = _ ≫ (scHomologyIsoCokernel hzeroE).inv ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2
          le_rfl)) ≫
          (scHomologyIsoCokernel hzeroE).hom
      rw [hnat2, Iso.inv_hom_id_assoc]
      let fR := ((serreFirstPageRow p ℤ q).sc 0).f
      let fE := (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2).sc pq).f
      let φR := (HomologicalComplex.shortComplexFunctor _ _ 0).map (serreFirstPageRowMap sq hf q)
      let φE := (HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)
      let eX₂ : ((serreFirstPageRow p ℤ q).sc 0).X₂ ≅
          (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2).sc pq).X₂ :=
        eqToIso rfl
      rw [← cancel_epi (cokernel.π fR)]
      dsimp only [cokernelIsoOfSquare]
      have hL1 : cokernel.π fR ≫ cokernel.map fR fR φR.τ₁ φR.τ₂ φR.comm₁₂.symm =
          φR.τ₂ ≫ cokernel.π fR := cokernel.π_desc _ _ _
      have hR2 : cokernel.π fE ≫ cokernel.map fE fE φE.τ₁ φE.τ₂ φE.comm₁₂.symm =
          φE.τ₂ ≫ cokernel.π fE := cokernel.π_desc _ _ _
      change (cokernel.π fR ≫ cokernel.map fR fR φR.τ₁ φR.τ₂ φR.comm₁₂.symm) ≫
          cokernel.desc fR (eX₂.hom ≫ cokernel.π fE) _ =
        (cokernel.π fR ≫ cokernel.desc fR (eX₂.hom ≫ cokernel.π fE) _) ≫
          cokernel.map fE fE φE.τ₁ φE.τ₂ φE.comm₁₂.symm
      rw [hL1, Category.assoc, cokernel.π_desc, Category.assoc, hR2]
      have hId : ∀ {A : ModuleCat.{0} ℤ} (u : A ⟶ A),
          u ≫ (eqToIso (rfl : A = A)).hom = (eqToIso (rfl : A = A)).hom ≫ u := fun _ ↦ by simp
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ cokernel.π fE) (hId ((Φ.hom 2 le_rfl).f pq))).trans (Category.assoc _ _ _)
    | succ m =>
      let E₂ := (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 2
      have hprevR : (ComplexShape.down ℕ).prev (m + 1) = m + 2 := (ComplexShape.down ℕ).prev_eq' rfl
      have hprevE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev pq =
          (1 - (q : ℤ) - 2 * ((m + 2 : ℕ) : ℤ), ((m + 2 : ℕ) : ℤ) - 1) :=
        (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq'
          (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
      have hnextR : (ComplexShape.down ℕ).next (m + 1) = m := (ComplexShape.down ℕ).next_eq' rfl
      have hnextE : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next pq =
          (1 - (q : ℤ) - 2 * (m : ℤ), (m : ℤ) - 1) :=
        (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
          (Prod.ext (by simp only [pq, Prod.fst_add]; omega)
          (by simp only [pq, Prod.snd_add]; omega))
      have hX1 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₁ = (E₂.sc pq).X₁ := by
        change (serreFirstPageRow p ℤ q).X _ = E₂.X _; rw [hprevR, hprevE]; rfl
      have hX2 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₂ = (E₂.sc pq).X₂ := rfl
      have hX3 : ((serreFirstPageRow p ℤ q).sc (m + 1)).X₃ = (E₂.sc pq).X₃ := by
        change (serreFirstPageRow p ℤ q).X _ = E₂.X _; rw [hnextR, hnextE]; rfl
      let isoSC : (serreFirstPageRow p ℤ q).sc (m + 1) ≅ E₂.sc pq :=
        ShortComplex.isoMk (eqToIso hX1) (eqToIso hX2) (eqToIso hX3)
          (by
            change eqToHom hX1 ≫ E₂.d _ pq =
              (serreFirstPageRow p ℤ q).d _ (m + 1) ≫ eqToHom hX2
            rw [complex_d_eq (serreFirstPageRow p ℤ q) hprevR rfl, serreFirstPageRow_d,
              complex_d_eq E₂ hprevE rfl]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
            rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans])
          (by
            change eqToHom hX2 ≫ E₂.d pq _ =
              (serreFirstPageRow p ℤ q).d (m + 1) _ ≫ eqToHom hX3
            rw [complex_d_eq (serreFirstPageRow p ℤ q) rfl hnextR, serreFirstPageRow_d,
              complex_d_eq E₂ rfl hnextE]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl)
      let φL := (HomologicalComplex.shortComplexFunctor _ _ (m + 1)).map (serreFirstPageRowMap sq
        hf q)
      let φR := (HomologicalComplex.shortComplexFunctor _ _ pq).map (Φ.hom 2 le_rfl)
      change ShortComplex.homologyMap φL ≫ ShortComplex.homologyMap isoSC.hom =
        ShortComplex.homologyMap isoSC.hom ≫ ShortComplex.homologyMap φR
      rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
      have hNatGen : ∀ {i : ℕ} {a : ℤ × ℤ} (h : (serreFirstPageRow p ℤ q).X i = E₂.X a),
          a = (1 - (q : ℤ) - 2 * (i : ℤ), (i : ℤ) - 1) →
          (serreFirstPageRowMap sq hf q).f i ≫ eqToHom h = eqToHom h ≫ (Φ.hom 2 le_rfl).f a := by
        intro i a h ha; subst ha
        change (Φ.hom 2 le_rfl).f _ ≫ 𝟙 _ = 𝟙 _ ≫ (Φ.hom 2 le_rfl).f _
        rw [Category.comp_id, Category.id_comp]
      congr 1; refine ShortComplex.Hom.ext ?_ ?_ ?_
      · exact hNatGen hX1 (by rw [hprevR, hprevE])
      · exact hNatGen hX2 rfl
      · exact hNatGen hX3 (by rw [hnextR, hnextE])
  dsimp only [rowHomologyIsoPageTwo, Iso.trans_hom, eqToIso.hom]
  have heq : pq = (1 - 2 * (k : ℤ) - (q : ℤ), (k : ℤ) - 1) := Prod.ext (by dsimp [pq]; omega) rfl
  have hobj : ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 3 (by omega)).X pq =
      ((homologicalSerreSS p ℤ).page 2 le_rfl).X (k, q) :=
    (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 3
      (by omega)).X) heq).trans (homologicalSerreSS_page_X p ℤ 2 le_rfl k q).symm
  have hcastEnd : (Φ.hom 3 (by omega)).f pq ≫ eqToHom hobj =
      eqToHom hobj ≫ ((homologicalSerreSSMap sq hf ℤ).hom 2 le_rfl).f (k, q) := by
    rw [show ((homologicalSerreSSMap sq hf ℤ).hom 2 le_rfl).f (k, q) =
        ((homologicalReindexMap 2 (by omega) Φ).hom 2 le_rfl).f (k, q) from rfl,
      homologicalReindexMap_hom_f]
    have h1 := hcast heq
    rw [show eqToHom hobj =
        eqToHom (congrArg (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).page 3
          (by omega)).X) heq) ≫ eqToHom (homologicalSerreSS_page_X p ℤ 2 le_rfl k q).symm from by
        simp,
      ← Category.assoc, h1, Category.assoc]
    rfl
  rw [← Category.assoc, ← Category.assoc, hH, Category.assoc, Category.assoc,
    ← Category.assoc (HomologicalComplex.homologyMap (Φ.hom 2 le_rfl) pq),
    Φ.comm 2 3 pq rfl le_rfl, Category.assoc]
  exact congrArg ((rowToPageTwoHomologyIso hp q k).hom ≫
    ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p ℤ).iso 2 3 pq rfl le_rfl).hom ≫ ·)
    hcastEnd


/-- Right-exactness isomorphism `cokernel (f ▷ M) ≅ cokernel f ⊗ M` in `ModuleCat ℤ`. -/
def cokernelTensorRightIso {A B M : ModuleCat.{0} ℤ} (f : A ⟶ B) :
    cokernel (f ▷ M) ≅ cokernel f ⊗ M := by
  have hEx0 : Function.Exact f.hom (cokernel.π f).hom := by
    have hE := (ShortComplex.moduleCat_exact_iff
      (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))).1
      (ShortComplex.exact_cokernel f)
    exact fun x ↦ ⟨hE x, fun ⟨a, ha⟩ ↦ by
      rw [← ha, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, cokernel.condition]; rfl⟩
  have hSurj0 : Function.Surjective (cokernel.π f).hom :=
    (ModuleCat.epi_iff_surjective (cokernel.π f)).1 inferInstance
  let S : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk (f ▷ M) (cokernel.π f ▷ M) (by rw [← comp_whiskerRight, cokernel.condition,
      MonoidalPreadditive.zero_whiskerRight])
  have hSEx : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 fun y hy ↦
    (rTensor_exact M hEx0 hSurj0 y).1 hy
  have : Epi S.g := (ModuleCat.epi_iff_surjective S.g).2 (LinearMap.rTensor_surjective M hSurj0)
  exact
    { hom := cokernel.desc (f ▷ M) (cokernel.π f ▷ M) S.zero
      inv := ShortComplex.Exact.desc hSEx (cokernel.π (f ▷ M)) (cokernel.condition (f ▷ M))
      hom_inv_id := by
        rw [← cancel_epi (cokernel.π (f ▷ M)), ← Category.assoc, cokernel.π_desc]
        exact (ShortComplex.Exact.g_desc hSEx _ _).trans (Category.comp_id _).symm
      inv_hom_id := by
        rw [← cancel_epi S.g, ← Category.assoc, ShortComplex.Exact.g_desc, cokernel.π_desc,
          Category.comp_id] }

/-- Naturality of `cokernelTensorRightIso` with respect to endomorphisms `(a, b, ψM)`. -/
theorem cokernelTensorRightIso_naturality {A B M : ModuleCat.{0} ℤ} (f : A ⟶ B)
    (a : A ⟶ A) (b : B ⟶ B) (w : f ≫ b = a ≫ f) (ψM : M ⟶ M) :
    cokernel.map (f ▷ M) (f ▷ M) (a ⊗ₘ ψM) (b ⊗ₘ ψM)
        (by rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, w]) ≫
        (cokernelTensorRightIso f).hom =
      (cokernelTensorRightIso f).hom ≫ (cokernel.map f f a b w ⊗ₘ ψM) := by
  rw [← cancel_epi (cokernel.π (f ▷ M))]
  dsimp only [cokernelTensorRightIso, cokernel.map]
  rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
    ← Category.assoc, cokernel.π_desc, tensorHom_comp_whiskerRight,
    whiskerRight_comp_tensorHom, cokernel.π_desc]

/-- For a path-connected space `X`, the augmentation `H₀(X; ℤ) ⟶ ℤ` is an isomorphism. -/
theorem isIso_singularHomology₀ε_of_pathConnected {X : TopCat.{0}} [PathConnectedSpace X] :
    IsIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ)) :=
  let x : X := Classical.choice inferInstance
  ⟨⟨TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) x,
    TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of ℤ ℤ) x,
    TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℤ ℤ) x⟩⟩


end PaperLib.AlgebraicTopology.SpectralSequence.SerreCellularNaturality

end
