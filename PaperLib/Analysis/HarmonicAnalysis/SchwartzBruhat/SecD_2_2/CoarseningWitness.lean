/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.IsotypeKernel
public import PaperLib.MeasureTheory.Group.MultiTranslate

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian

/-!
# Concrete Harmonic Analysis for Modulated Products `K × ℝ≥0ˣ` and `Circle × ℝ≥0ˣ`

Develops the product Hardy–Sobolev measure factorization, isometric `Prod.snd` pullback,
canonical `G`-equivariant dense continuous linear embedding of `SchwartzBruhatSpace` into
`HardySobolevSpace`, and character-multiplication / inversion continuity for modulated product
groups `G = K × ℝ≥0ˣ` with a compact second-countable Hausdorff abelian group `K`, together with
explicit realizations on `Circle × ℝ≥0ˣ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SchwartzBruhat.prodCompactHaar`, `PaperLib.SchwartzBruhat.prodCompactPullbackSnd`,
  `PaperLib.SchwartzBruhat.circleProdPullbackSnd`: Haar product measure on `K × ℝ≥0ˣ` and
  isometric pullback `H^{0, s}(ℝ≥0ˣ) →L[ℂ] H^{0, s}(K × ℝ≥0ˣ)` along `Prod.snd`.
* `PaperLib.SchwartzBruhat.prodCompactM`, `PaperLib.SchwartzBruhat.prodCompactSection`,
  `PaperLib.SchwartzBruhat.prodCompactModeEmbed`,
  `PaperLib.SchwartzBruhat.prodCompactToHardySobolev`, `PaperLib.SchwartzBruhat.circleM`,
  `PaperLib.SchwartzBruhat.circleSection`, `PaperLib.SchwartzBruhat.circleProdModeEmbed`,
  `PaperLib.SchwartzBruhat.circleProdPosRealToHardySobolev`: dense `G`-equivariant embeddings into
  `HardySobolevSpace` at `α = 0` for all `s : ℝ`.
* `PaperLib.SchwartzBruhat.prodCompactUnitChar`, `PaperLib.SchwartzBruhat.circleProdZPowChar`,
  `PaperLib.SchwartzBruhat.circleUnitCharacter`, `PaperLib.SchwartzBruhat.circleInvAut`,
  `PaperLib.SchwartzBruhat.circleInvOp`: unit-subgroup characters, circle-inversion automorphism,
  and induced Schwartz–Bruhat operator.
* `PaperLib.SchwartzBruhat.prodCompactCoarseningEquiv`,
  `PaperLib.SchwartzBruhat.circleProdPosRealCoarseningEquiv`: coarsening completion equivalence
  identifying the Hardy–Sobolev subspace completion of `SchwartzPosReal` with `G^1`-isotype
  coinvariants.

## Main results

* `PaperLib.SchwartzBruhat.hardySobolevMeasure_prodCompact`,
  `PaperLib.SchwartzBruhat.hardySobolevMeasure_circleProdPosReal`,
  `PaperLib.SchwartzBruhat.measurePreserving_snd_hardySobolev_prodCompact`,
  `PaperLib.SchwartzBruhat.measurePreserving_snd_hardySobolev`: product factorization of the
  Hardy–Sobolev measure at `α = 0` and measure preservation of `Prod.snd`.
* `PaperLib.SchwartzBruhat.prodCompactToHardySobolev_injective`,
  `PaperLib.SchwartzBruhat.prodCompactToHardySobolev_denseRange`,
  `PaperLib.SchwartzBruhat.prodCompactToHardySobolev_equivariant`,
  `PaperLib.SchwartzBruhat.prodCompactToHardySobolev_mulChar`,
  `PaperLib.SchwartzBruhat.continuous_induced_prodCompactMulChar`: injectivity, dense range,
  `G`-equivariance, and character-multiplication subspace continuity on `K × ℝ≥0ˣ`.
* `PaperLib.SchwartzBruhat.circleUnitCharacter_ne_one`,
  `PaperLib.SchwartzBruhat.autPushChar_circleUnitCharacter_ne`,
  `PaperLib.SchwartzBruhat.circleInvOp_equivariant`,
  `PaperLib.SchwartzBruhat.measurePreserving_circleInvAut_symm`,
  `PaperLib.SchwartzBruhat.continuous_induced_circleInvOp`,
  `PaperLib.SchwartzBruhat.circleProdPosReal_isotypeComparison`,
  `PaperLib.SchwartzBruhat.existsUnique_kernel_of_continuous_bilinear_circleProdPosReal`:
  nontrivial twisted-equivariant operator and covariant bilinear kernel theorem on
  `Circle × ℝ≥0ˣ`.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, 2015.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111** (1964), 143–211.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Springer, 1999.
* V. I. Bogachev, *Measure Theory*, Springer Berlin Heidelberg, 2007.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal TensorProduct Uniformity

namespace PaperLib.SchwartzBruhat

open _root_.SchwartzBruhat
open scoped PaperLib.SchwartzBruhat

/-! ### Section 1: Product factorization and isometric `Prod.snd` pullback on `K × ℝ≥0ˣ` -/

section ProductMeasure

private lemma sigmaCompactSpace_posReal : SigmaCompactSpace ℝ≥0ˣ :=
  expNNRealUnitsHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace

private lemma haarProb_eq_haarProbMeasure (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    TauCeti.haarProb K = Measure.haarProbMeasure K := by
  have h := normalized_haar_eq_haarProb (Measure.haarProbMeasure K)
  rw [measure_univ, inv_one, one_smul] at h
  exact h.symm

/-- Canonical product Haar measure `(Measure.haarProbMeasure K).prod posRealHaarMeasure` on
`K × ℝ≥0ˣ`. -/
noncomputable def prodCompactHaar (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    Measure (K × ℝ≥0ˣ) :=
  (Measure.haarProbMeasure K).prod posRealHaarMeasure

/-- Definitional characterization of `prodCompactHaar`. -/
theorem prodCompactHaar_def (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    prodCompactHaar K = (Measure.haarProbMeasure K).prod posRealHaarMeasure := by
  unfold prodCompactHaar; rfl

/-- `prodCompactHaar K` is a Haar measure on `K × ℝ≥0ˣ`. -/
instance isHaarMeasure_prodCompactHaar (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    (prodCompactHaar K).IsHaarMeasure := by
  unfold prodCompactHaar; infer_instance

/-- `circleProdPosRealHaar` agrees with `prodCompactHaar Circle`. -/
theorem circleProdPosRealHaar_eq_prodCompactHaar :
    circleProdPosRealHaar = prodCompactHaar Circle := by
  rw [circleProdPosRealHaar_def, prodCompactHaar_def, haarProb_eq_haarProbMeasure]

private lemma circleHaarEq :
    circleProdPosRealHaar = (Measure.haarProbMeasure Circle).prod posRealHaarMeasure :=
  circleProdPosRealHaar_eq_prodCompactHaar.trans (prodCompactHaar_def Circle)

/-- Product factorization of the Hardy–Sobolev measure on `K × ℝ≥0ˣ` at `α = 0` for any
measure `μK` on `K`. -/
theorem hardySobolevMeasure_prodCompact (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
    (μK : Measure K) (s : ℝ) :
    hardySobolevMeasure (ModulatedGroup.ofProdCompact K) (μK.prod posRealHaarMeasure) 0 s =
      μK.prod (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
  have hsc : SigmaCompactSpace ℝ≥0ˣ := sigmaCompactSpace_posReal
  have _ : SigmaFinite posRealHaarMeasure := inferInstance
  symm
  rw [hardySobolevMeasure_def, prod_withDensity_right
    (measurable_hardySobolevWeight ModulatedGroup.ofPosReal 0 s).ennreal_ofReal,
    hardySobolevMeasure_def]
  congr 1; ext z; simp only [hardySobolevWeight_def]; rfl

/-- Product factorization of the Hardy–Sobolev measure on `Circle × ℝ≥0ˣ` at `α = 0`:
`hardySobolevMeasure (ofProdCompact Circle) circleProdPosRealHaar 0 s` equals
`(Measure.haarProbMeasure Circle).prod (hardySobolevMeasure ofPosReal posRealHaarMeasure 0 s)`. -/
theorem hardySobolevMeasure_circleProdPosReal (s : ℝ) :
    hardySobolevMeasure (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar 0 s =
      (Measure.haarProbMeasure Circle).prod
        (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
  rw [circleProdPosRealHaar_eq_prodCompactHaar, prodCompactHaar_def]
  exact hardySobolevMeasure_prodCompact Circle (Measure.haarProbMeasure Circle) s

section ProdPullback

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] (μK : Measure K) [IsProbabilityMeasure μK]
  (μProd : Measure (K × ℝ≥0ˣ)) (hμ : μProd = μK.prod posRealHaarMeasure)

include μK hμ

/-- `Prod.snd : K × ℝ≥0ˣ → ℝ≥0ˣ` is measure-preserving between the Hardy–Sobolev weighted
measures at `α = 0` whenever `μProd = μK.prod posRealHaarMeasure` for a probability measure
`μK`. -/
theorem measurePreserving_snd_hardySobolev_prodCompact (s : ℝ) :
    MeasurePreserving (Prod.snd : K × ℝ≥0ˣ → ℝ≥0ˣ)
      (hardySobolevMeasure (ModulatedGroup.ofProdCompact K) μProd 0 s)
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
  subst hμ
  have hsc : SigmaCompactSpace ℝ≥0ˣ := sigmaCompactSpace_posReal
  have _ : IsLocallyFiniteMeasure
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
    rw [hardySobolevMeasure_def]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_hardySobolevWeight ModulatedGroup.ofPosReal 0 s)
  have _ : SigmaFinite (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :=
    inferInstance
  rw [hardySobolevMeasure_prodCompact K μK s]
  exact MeasureTheory.measurePreserving_snd

/-- Isometric `ℂ`-linear pullback along `Prod.snd : K × ℝ≥0ˣ → ℝ≥0ˣ` between Hardy–Sobolev
spaces at `α = 0`. -/
noncomputable def prodCompactPullbackSnd (s : ℝ) :
    HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s →L[ℂ]
      HardySobolevSpace (ModulatedGroup.ofProdCompact K) μProd 0 s :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Prod.snd : K × ℝ≥0ˣ → ℝ≥0ˣ)
    (measurePreserving_snd_hardySobolev_prodCompact K μK μProd hμ s)).toContinuousLinearMap

/-- `prodCompactPullbackSnd K μK μProd hμ s` preserves norms. -/
@[simp] theorem norm_prodCompactPullbackSnd (s : ℝ)
    (u : HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :
    ‖prodCompactPullbackSnd K μK μProd hμ s u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_snd_hardySobolev_prodCompact K μK μProd hμ s)

/-- Pointwise a.e. representative of `prodCompactPullbackSnd K μK μProd hμ s u`. -/
theorem coeFn_prodCompactPullbackSnd (s : ℝ)
    (u : HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :
    prodCompactPullbackSnd K μK μProd hμ s u =ᵐ[hardySobolevMeasure
        (ModulatedGroup.ofProdCompact K) μProd 0 s]
      fun p : K × ℝ≥0ˣ ↦ u p.2 :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_snd_hardySobolev_prodCompact K μK μProd hμ s)

end ProdPullback

/-- `Prod.snd : Circle × ℝ≥0ˣ → ℝ≥0ˣ` is measure-preserving between the Hardy–Sobolev weighted
measures at `α = 0`. -/
theorem measurePreserving_snd_hardySobolev (s : ℝ) :
    MeasurePreserving (Prod.snd : Circle × ℝ≥0ˣ → ℝ≥0ˣ)
      (hardySobolevMeasure (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar 0 s)
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :=
  measurePreserving_snd_hardySobolev_prodCompact Circle (Measure.haarProbMeasure Circle) _
    circleHaarEq s

/-- Isometric `ℂ`-linear pullback `Lp ℂ 2 (hardySobolevMeasure ofPosReal ...) →L[ℂ]
Lp ℂ 2 (hardySobolevMeasure (ofProdCompact Circle) ...)` along `Prod.snd`. -/
noncomputable def circleProdPullbackSnd (s : ℝ) :
    HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s →L[ℂ]
      HardySobolevSpace (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar 0 s :=
  prodCompactPullbackSnd Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s

/-- `circleProdPullbackSnd s` preserves norms. -/
@[simp] theorem norm_circleProdPullbackSnd (s : ℝ)
    (u : HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :
    ‖circleProdPullbackSnd s u‖ = ‖u‖ :=
  norm_prodCompactPullbackSnd Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s u

/-- Pointwise a.e. representative of `circleProdPullbackSnd s u`. -/
theorem coeFn_circleProdPullbackSnd (s : ℝ)
    (u : HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :
    circleProdPullbackSnd s u =ᵐ[hardySobolevMeasure (ModulatedGroup.ofProdCompact Circle)
      circleProdPosRealHaar 0 s] fun p : Circle × ℝ≥0ˣ ↦ u p.2 :=
  coeFn_prodCompactPullbackSnd Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s u

end ProductMeasure

/-! ### Section 2: Dense equivariant embedding `S(K × ℝ≥0ˣ) →L[ℂ] HardySobolevSpace` -/

section ProdCompactEmbedding

/-- The modulated group structure on `K × ℝ≥0ˣ` given by `ModulatedGroup.ofProdCompact`. -/
noncomputable abbrev prodCompactM (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : ModulatedGroup (K × ℝ≥0ˣ) :=
  ModulatedGroup.ofProdCompact K

/-- The canonical continuous homomorphic section `(prodCompactM K).moduleRange →ₜ* K × ℝ≥0ˣ`. -/
noncomputable abbrev prodCompactSection (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    (prodCompactM K).moduleRange →ₜ* (K × ℝ≥0ˣ) :=
  sectionRangeOfSection (prodCompactM K) (ModulatedGroup.ofProdCompactSection K)

/-- `prodCompactSection K` is a right inverse to `(prodCompactM K).moduleHomRange`. -/
theorem prodCompactSection_rightInverse (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    Function.RightInverse (prodCompactSection K) (prodCompactM K).moduleHomRange :=
  sectionRangeOfSection_rightInverse (prodCompactM K) (ModulatedGroup.ofProdCompactSection K)
    (ModulatedGroup.ofProdCompactSection_rightInverse K)

/-- The module range of `prodCompactM K` equals `⊤ : Subgroup ℝ≥0ˣ`. -/
theorem prodCompactModuleRange_eq_top (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : (prodCompactM K).moduleRange = ⊤ :=
  moduleRange_eq_top_of_section (prodCompactM K) (ModulatedGroup.ofProdCompactSection K)
    (ModulatedGroup.ofProdCompactSection_rightInverse K)

private lemma coeFn_lp_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (t : Finset ι) (F : ι → Lp ℂ 2 μ) :
    (∑ i ∈ t, F i : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℂ 2 μ).trans (ae_of_all μ fun _ ↦ rfl)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

section GeneralCompact

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μK : Measure K) [IsProbabilityMeasure μK]
  (μProd : Measure (K × ℝ≥0ˣ)) (hμ : μProd = μK.prod posRealHaarMeasure)

include μK hμ

/-- Single-mode continuous `ℂ`-linear embedding of
`SchwartzModuleRange (prodCompactM K).moduleRange` into
`HardySobolevSpace (prodCompactM K) μProd 0 s` at Fourier mode `ω`. -/
noncomputable def prodCompactModeEmbed (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup) :
    SchwartzModuleRange (prodCompactM K).moduleRange →L[ℂ]
      HardySobolevSpace (prodCompactM K) μProd 0 s :=
  ((hardySobolevMulChar (prodCompactM K) μProd 0 s
    ((prodCompactM K).extendCharRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) ω)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((prodCompactPullbackSnd K μK μProd hμ s).comp
      ((schwartzPosRealToHardySobolev s).comp
        (SchwartzModuleRange.equivPosReal
          (prodCompactModuleRange_eq_top K)).toContinuousLinearMap))

/-- Pointwise a.e. representative of `prodCompactModeEmbed K μK μProd hμ s ω φ`. -/
theorem coeFn_prodCompactModeEmbed (s : ℝ) (ω : PontryaginDual (prodCompactM K).unitSubgroup)
    (φ : SchwartzModuleRange (prodCompactM K).moduleRange) :
    prodCompactModeEmbed K μK μProd hμ s ω φ =ᵐ[hardySobolevMeasure (prodCompactM K) μProd 0 s]
      fun g ↦ SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω φ g := by
  let ψ : SchwartzPosReal :=
    SchwartzModuleRange.equivPosReal (prodCompactModuleRange_eq_top K) φ
  have h1 := coeFn_hardySobolevMulChar (prodCompactM K) μProd 0 s
    ((prodCompactM K).extendCharRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) ω)
    (prodCompactPullbackSnd K μK μProd hμ s (schwartzPosRealToHardySobolev s ψ))
  have h2 := coeFn_prodCompactPullbackSnd K μK μProd hμ s (schwartzPosRealToHardySobolev s ψ)
  have h3 := QuasiMeasurePreserving.ae_eq_comp
    (measurePreserving_snd_hardySobolev_prodCompact K μK μProd hμ s).quasiMeasurePreserving
    (coeFn_schwartzPosRealToHardySobolev s ψ)
  filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
  dsimp only [Function.comp_apply] at hg3
  change (hardySobolevMulChar (prodCompactM K) μProd 0 s
    ((prodCompactM K).extendCharRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) ω)
    (prodCompactPullbackSnd K μK μProd hμ s (schwartzPosRealToHardySobolev s ψ))) g = _
  rw [hg1, hg2, hg3, SchwartzBruhatSpace.singleCLM_apply]
  congr 1
  exact SchwartzModuleRange.equivPosReal_apply (prodCompactModuleRange_eq_top K) φ
    ((prodCompactM K).moduleHomRange g)

/-- Canonical continuous `ℂ`-linear injection of `SchwartzBruhatSpace` of `K × ℝ≥0ˣ` into
`HardySobolevSpace (ModulatedGroup.ofProdCompact K) μProd 0 s` for every `s : ℝ`. -/
noncomputable def prodCompactToHardySobolev (s : ℝ) :
    SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) →L[ℂ]
      HardySobolevSpace (prodCompactM K) μProd 0 s :=
  let L : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) →ₗ[ℂ]
      HardySobolevSpace (prodCompactM K) μProd 0 s :=
    { toFun := fun f ↦ f.coeff.sum (fun ω φ ↦ prodCompactModeEmbed K μK μProd hμ s ω φ)
      map_add' := fun f₁ f₂ ↦ by
        simp only [SchwartzBruhatSpace.add_coeff]
        exact Finsupp.sum_add_index' (fun ω ↦ map_zero (prodCompactModeEmbed K μK μProd hμ s ω))
          (fun ω x y ↦ map_add (prodCompactModeEmbed K μK μProd hμ s ω) x y)
      map_smul' := fun c f ↦ by
        simp only [SchwartzBruhatSpace.smul_complex_coeff, RingHom.id_apply]
        rw [Finsupp.sum_smul_index' (fun ω ↦ map_zero (prodCompactModeEmbed K μK μProd hμ s ω)),
          Finsupp.smul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ map_smul (prodCompactModeEmbed K μK μProd hμ s ω) c _ }
  { toLinearMap := L
    cont := by
      change Continuous L
      rw [SchwartzBruhatSpace.continuous_iff_continuous_comp_single]
      intro ω
      have hcomp : (L ∘
          SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
            (prodCompactSection_rightInverse K) ω) =
          prodCompactModeEmbed K μK μProd hμ s ω := by
        funext φ
        change (Finsupp.single ω φ).sum
          (fun ω' φ' ↦ prodCompactModeEmbed K μK μProd hμ s ω' φ') = _
        exact Finsupp.sum_single_index (map_zero (prodCompactModeEmbed K μK μProd hμ s ω))
      rw [hcomp]
      exact (prodCompactModeEmbed K μK μProd hμ s ω).continuous }

/-- Evaluation of `prodCompactToHardySobolev` on a single Fourier mode `singleCLM`. -/
@[simp] theorem prodCompactToHardySobolev_singleCLM (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup)
    (φ : SchwartzModuleRange (prodCompactM K).moduleRange) :
    prodCompactToHardySobolev K μK μProd hμ s
        (SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω φ) =
      prodCompactModeEmbed K μK μProd hμ s ω φ :=
  Finsupp.sum_single_index (map_zero (prodCompactModeEmbed K μK μProd hμ s ω))

/-- Pointwise a.e. representative of `prodCompactToHardySobolev K μK μProd hμ s f` equals `f`. -/
theorem coeFn_prodCompactToHardySobolev (s : ℝ)
    (f : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
      (prodCompactSection_rightInverse K)) :
    prodCompactToHardySobolev K μK μProd hμ s f =ᵐ[hardySobolevMeasure (prodCompactM K)
      μProd 0 s] f := by
  have hsum : prodCompactToHardySobolev K μK μProd hμ s f =
      ∑ ω ∈ f.coeff.support, prodCompactModeEmbed K μK μProd hμ s ω (f.coeff ω) := rfl
  rw [hsum]
  have hall : ∀ᵐ g ∂(hardySobolevMeasure (prodCompactM K) μProd 0 s),
      ∀ ω ∈ f.coeff.support, prodCompactModeEmbed K μK μProd hμ s ω (f.coeff ω) g =
        SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω (f.coeff ω) g :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun ω _ ↦
      coeFn_prodCompactModeEmbed K μK μProd hμ s ω (f.coeff ω)
  filter_upwards [coeFn_lp_finsetSum f.coeff.support
      (fun ω ↦ prodCompactModeEmbed K μK μProd hμ s ω (f.coeff ω)), hall] with g hg_sum hg_terms
  rw [hg_sum]
  have hf_sum : f g = ∑ ω ∈ f.coeff.support,
      SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω (f.coeff ω) g := by
    conv_lhs => rw [← SchwartzBruhatSpace.sum_singleCLM_coeffCLM f]
    let ev : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) →+ ℂ :=
      { toFun := fun h ↦ h g, map_zero' := zero_apply g, map_add' := fun h₁ h₂ ↦ add_apply h₁ h₂ g }
    exact map_sum ev _ _
  rw [hf_sum]
  exact Finset.sum_congr rfl fun ω hω ↦ hg_terms ω hω

/-- `prodCompactToHardySobolev K μK μProd hμ s` is injective whenever `μK` is a Haar measure. -/
theorem prodCompactToHardySobolev_injective [μK.IsHaarMeasure] (s : ℝ) :
    Function.Injective (prodCompactToHardySobolev K μK μProd hμ s) := by
  intro f₁ f₂ h
  have hae : (f₁ : K × ℝ≥0ˣ → ℂ) =ᵐ[hardySobolevMeasure (prodCompactM K) μProd 0 s] f₂ := by
    filter_upwards [coeFn_prodCompactToHardySobolev K μK μProd hμ s f₁,
      coeFn_prodCompactToHardySobolev K μK μProd hμ s f₂] with g hg1 hg2
    rw [← hg1, ← hg2, h]
  have hae_haar : (f₁ : K × ℝ≥0ˣ → ℂ) =ᵐ[μProd] f₂ :=
    (ae_hardySobolevMeasure_iff (prodCompactM K) μProd 0 s).mp hae
  have _ : μProd.IsHaarMeasure := by rw [hμ]; infer_instance
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hae_haar
    (ContinuousMapClass.map_continuous f₁) (ContinuousMapClass.map_continuous f₂))

/-- `prodCompactToHardySobolev K μK μProd hμ s` is `K × ℝ≥0ˣ`-equivariant for left
translations. -/
theorem prodCompactToHardySobolev_equivariant [μProd.IsMulLeftInvariant] (s : ℝ) (g : K × ℝ≥0ˣ)
    (f : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
      (prodCompactSection_rightInverse K)) :
    prodCompactToHardySobolev K μK μProd hμ s
        (schwartzBruhatLeftAction (prodCompactM K) (prodCompactSection K)
          (prodCompactSection_rightInverse K) g f) =
      hardySobolevLeftAction (prodCompactM K) μProd 0 s g
        (prodCompactToHardySobolev K μK μProd hμ s f) := by
  apply Lp.ext
  rw [hardySobolevLeftAction_apply]
  filter_upwards [coeFn_prodCompactToHardySobolev K μK μProd hμ s
      (schwartzBruhatLeftAction (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) g f),
    coeFn_hardySobolevLeftTranslate (prodCompactM K) μProd 0 s g
      (prodCompactToHardySobolev K μK μProd hμ s f),
    QuasiMeasurePreserving.ae_eq_comp
      (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure (prodCompactM K) μProd 0 s g)
      (coeFn_prodCompactToHardySobolev K μK μProd hμ s f)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [hx1, hx2, hx3, schwartzBruhatLeftAction_apply]

/-- `prodCompactToHardySobolev K μK μProd hμ s` intertwines `schwartzBruhatMulChar` with
`hardySobolevMulChar`. -/
theorem prodCompactToHardySobolev_mulChar (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup)
    (f : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
      (prodCompactSection_rightInverse K)) :
    prodCompactToHardySobolev K μK μProd hμ s
        (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω f) =
      hardySobolevMulChar (prodCompactM K) μProd 0 s
        ((prodCompactM K).extendCharRange (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω)
        (prodCompactToHardySobolev K μK μProd hμ s f) := by
  apply Lp.ext
  filter_upwards [coeFn_prodCompactToHardySobolev K μK μProd hμ s
      (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω f),
    coeFn_hardySobolevMulChar (prodCompactM K) μProd 0 s
      ((prodCompactM K).extendCharRange (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω)
      (prodCompactToHardySobolev K μK μProd hμ s f),
    coeFn_prodCompactToHardySobolev K μK μProd hμ s f] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, schwartzBruhatMulChar_apply]

/-- Multiplication by `χ` is an isometry for the `HardySobolevSpace` subspace norm. -/
@[simp] theorem norm_prodCompactToHardySobolev_mulChar (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup)
    (f : SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
      (prodCompactSection_rightInverse K)) :
    ‖prodCompactToHardySobolev K μK μProd hμ s
        (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω f)‖ =
      ‖prodCompactToHardySobolev K μK μProd hμ s f‖ := by
  rw [prodCompactToHardySobolev_mulChar, LinearIsometryEquiv.norm_map]

/-- Forward continuity of `schwartzBruhatMulChar` for the `HardySobolevSpace` subspace
topology. -/
theorem continuous_induced_prodCompactMulChar (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup) :
    @Continuous
      (SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K))
      (SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K))
      (TopologicalSpace.induced (prodCompactToHardySobolev K μK μProd hμ s) inferInstance)
      (TopologicalSpace.induced (prodCompactToHardySobolev K μK μProd hμ s) inferInstance)
      (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω) := by
  let _ : TopologicalSpace (SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
      (prodCompactSection_rightInverse K)) :=
    TopologicalSpace.induced (prodCompactToHardySobolev K μK μProd hμ s) inferInstance
  refine continuous_induced_rng.mpr ?_
  have hcomp : ((prodCompactToHardySobolev K μK μProd hμ s : _ → _) ∘
      (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω)) =
      (hardySobolevMulChar (prodCompactM K) μProd 0 s
        ((prodCompactM K).extendCharRange (prodCompactSection K)
          (prodCompactSection_rightInverse K) ω)) ∘
        (prodCompactToHardySobolev K μK μProd hμ s) :=
    funext fun f ↦ prodCompactToHardySobolev_mulChar K μK μProd hμ s ω f
  rw [hcomp]
  exact (hardySobolevMulChar (prodCompactM K) μProd 0 s
    ((prodCompactM K).extendCharRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) ω)).continuous.comp continuous_induced_dom

/-- Inverse continuity of `schwartzBruhatMulChar` for the `HardySobolevSpace` subspace
topology. -/
theorem continuous_induced_prodCompactMulChar_symm (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup) :
    @Continuous
      (SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K))
      (SchwartzBruhatSpace (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K))
      (TopologicalSpace.induced (prodCompactToHardySobolev K μK μProd hμ s) inferInstance)
      (TopologicalSpace.induced (prodCompactToHardySobolev K μK μProd hμ s) inferInstance)
      (schwartzBruhatMulChar (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) ω).symm := by
  rw [schwartzBruhatMulChar_symm]
  exact continuous_induced_prodCompactMulChar K μK μProd hμ s ω⁻¹

end GeneralCompact

/-- The modulated group structure on `Circle × ℝ≥0ˣ` given by `ModulatedGroup.ofProdCompact`. -/
noncomputable abbrev circleM : ModulatedGroup (Circle × ℝ≥0ˣ) :=
  prodCompactM Circle

/-- The canonical continuous homomorphic section `circleM.moduleRange →ₜ* Circle × ℝ≥0ˣ`. -/
noncomputable abbrev circleSection : circleM.moduleRange →ₜ* (Circle × ℝ≥0ˣ) :=
  prodCompactSection Circle

/-- `circleSection` is a right inverse to `circleM.moduleHomRange`. -/
theorem circleSection_rightInverse :
    Function.RightInverse circleSection circleM.moduleHomRange :=
  prodCompactSection_rightInverse Circle

/-- The module range of `circleM` equals `⊤ : Subgroup ℝ≥0ˣ`. -/
theorem circleModuleRange_eq_top : circleM.moduleRange = ⊤ :=
  prodCompactModuleRange_eq_top Circle

/-- Single-mode continuous `ℂ`-linear embedding of `SchwartzModuleRange circleM.moduleRange` into
`HardySobolevSpace circleM circleProdPosRealHaar 0 s` at Fourier frequency `ω`. -/
noncomputable def circleProdModeEmbed (s : ℝ) (ω : PontryaginDual circleM.unitSubgroup) :
    SchwartzModuleRange circleM.moduleRange →L[ℂ]
      HardySobolevSpace circleM circleProdPosRealHaar 0 s :=
  prodCompactModeEmbed Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s ω

/-- Pointwise a.e. representative of `circleProdModeEmbed s ω φ`. -/
theorem coeFn_circleProdModeEmbed (s : ℝ) (ω : PontryaginDual circleM.unitSubgroup)
    (φ : SchwartzModuleRange circleM.moduleRange) :
    circleProdModeEmbed s ω φ =ᵐ[hardySobolevMeasure circleM circleProdPosRealHaar 0 s]
      fun g ↦ SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse
        ω φ g :=
  coeFn_prodCompactModeEmbed Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s ω φ

/-- Canonical continuous `ℂ`-linear injection of `SchwartzBruhatSpace` of `Circle × ℝ≥0ˣ` into
`HardySobolevSpace (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar 0 s` for every
`s : ℝ`. -/
noncomputable def circleProdPosRealToHardySobolev (s : ℝ) :
    SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →L[ℂ]
      HardySobolevSpace circleM circleProdPosRealHaar 0 s :=
  prodCompactToHardySobolev Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s

/-- Evaluation of `circleProdPosRealToHardySobolev` on a single Fourier mode `singleCLM`. -/
@[simp] theorem circleProdPosRealToHardySobolev_singleCLM (s : ℝ)
    (ω : PontryaginDual circleM.unitSubgroup) (φ : SchwartzModuleRange circleM.moduleRange) :
    circleProdPosRealToHardySobolev s
        (SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω φ) =
      circleProdModeEmbed s ω φ :=
  prodCompactToHardySobolev_singleCLM Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s ω φ

/-- Pointwise a.e. representative of `circleProdPosRealToHardySobolev s f` equals `f`. -/
theorem coeFn_circleProdPosRealToHardySobolev (s : ℝ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    circleProdPosRealToHardySobolev s f =ᵐ[hardySobolevMeasure circleM circleProdPosRealHaar 0 s]
      f :=
  coeFn_prodCompactToHardySobolev Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s f

/-- `circleProdPosRealToHardySobolev s` is injective for every `s : ℝ`. -/
theorem circleProdPosRealToHardySobolev_injective (s : ℝ) :
    Function.Injective (circleProdPosRealToHardySobolev s) :=
  prodCompactToHardySobolev_injective Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s

/-- `circleProdPosRealToHardySobolev s` is `Circle × ℝ≥0ˣ`-equivariant for left translations. -/
theorem circleProdPosRealToHardySobolev_equivariant (s : ℝ) (g : Circle × ℝ≥0ˣ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    circleProdPosRealToHardySobolev s
        (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse g f) =
      hardySobolevLeftAction circleM circleProdPosRealHaar 0 s g
        (circleProdPosRealToHardySobolev s f) :=
  prodCompactToHardySobolev_equivariant Circle (Measure.haarProbMeasure Circle) _
    circleHaarEq s g f

/-- `circleProdPosRealToHardySobolev s` intertwines `schwartzBruhatMulChar` with
`hardySobolevMulChar`. -/
theorem circleProdPosRealToHardySobolev_mulChar (s : ℝ) (ω : PontryaginDual circleM.unitSubgroup)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    circleProdPosRealToHardySobolev s
        (schwartzBruhatMulChar circleM circleSection circleSection_rightInverse ω f) =
      hardySobolevMulChar circleM circleProdPosRealHaar 0 s
        (circleM.extendCharRange circleSection circleSection_rightInverse ω)
        (circleProdPosRealToHardySobolev s f) :=
  prodCompactToHardySobolev_mulChar Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s ω f

/-- Multiplication by `χ` is an isometry for the `HardySobolevSpace` subspace norm. -/
@[simp] theorem norm_circleProdPosRealToHardySobolev_mulChar (s : ℝ)
    (ω : PontryaginDual circleM.unitSubgroup)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    ‖circleProdPosRealToHardySobolev s
        (schwartzBruhatMulChar circleM circleSection circleSection_rightInverse ω f)‖ =
      ‖circleProdPosRealToHardySobolev s f‖ :=
  norm_prodCompactToHardySobolev_mulChar Circle (Measure.haarProbMeasure Circle) _
    circleHaarEq s ω f

/-- Forward continuity of `schwartzBruhatMulChar` for the `HardySobolevSpace` subspace topology. -/
theorem continuous_induced_circleProdMulChar (s : ℝ) (ω : PontryaginDual circleM.unitSubgroup) :
    @Continuous
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      (schwartzBruhatMulChar circleM circleSection circleSection_rightInverse ω) :=
  continuous_induced_prodCompactMulChar Circle (Measure.haarProbMeasure Circle) _
    circleHaarEq s ω

/-- Inverse continuity of `schwartzBruhatMulChar` for the `HardySobolevSpace` subspace topology. -/
theorem continuous_induced_circleProdMulChar_symm (s : ℝ)
    (ω : PontryaginDual circleM.unitSubgroup) :
    @Continuous
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      (schwartzBruhatMulChar circleM circleSection circleSection_rightInverse ω).symm :=
  continuous_induced_prodCompactMulChar_symm Circle (Measure.haarProbMeasure Circle) _
    circleHaarEq s ω

end ProdCompactEmbedding

/-! ### Section 3: Density of `prodCompactToHardySobolev K μK μProd hμ s` -/

section DenseRangeProof

/-- Pullback of a continuous character `χ : PontryaginDual K` to `(prodCompactM K).unitSubgroup`
via the first projection `(k, 1) ↦ χ k`. -/
noncomputable def prodCompactUnitChar (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (χ : PontryaginDual K) :
    PontryaginDual (prodCompactM K).unitSubgroup where
  toFun g := χ g.1.1
  map_one' := map_one χ
  map_mul' g₁ g₂ := map_mul χ g₁.1.1 g₂.1.1
  continuous_toFun := χ.continuous.comp (continuous_fst.comp continuous_subtype_val)

private theorem extendCharRange_prodCompactUnitChar {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (χ : PontryaginDual K) (g : K × ℝ≥0ˣ) :
    (((prodCompactM K).extendCharRange (prodCompactSection K)
        (prodCompactSection_rightInverse K) (prodCompactUnitChar K χ) g : Circle) : ℂ) =
      (χ g.1 : ℂ) := by
  have hfst : ((prodCompactM K).splitEquivRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) g).1.1 = (g.1, 1) := by
    rw [(prodCompactM K).coe_splitEquivRange_fst]
    have hsec : (prodCompactSection K ((prodCompactM K).moduleHomRange g) : K × ℝ≥0ˣ) =
        (1, g.2) := rfl
    rw [hsec]
    ext <;> simp
  have hunit : ((prodCompactM K).splitEquivRange (prodCompactSection K)
      (prodCompactSection_rightInverse K) g).1.1.1 = g.1 := by
    rw [hfst]
  rw [ModulatedGroup.extendCharRange_apply]
  exact congrArg (fun c : Circle ↦ (c : ℂ)) (congrArg χ hunit)

private lemma char_mul_memLp_mem_closure {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] (μK : Measure K) [IsProbabilityMeasure μK]
    (μProd : Measure (K × ℝ≥0ˣ)) (hμ : μProd = μK.prod posRealHaarMeasure)
    (s : ℝ) (χ : PontryaginDual K) {g : ℝ≥0ˣ → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∃ (hg_mem : MemLp (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) 2
        (hardySobolevMeasure (prodCompactM K) μProd 0 s)),
      hg_mem.toLp (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) ∈
        (prodCompactToHardySobolev K μK μProd hμ s).toLinearMap.range.topologicalClosure := by
  have _ : IsLocallyFiniteMeasure
      (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) := by
    rw [hardySobolevMeasure_def]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_hardySobolevWeight ModulatedGroup.ofPosReal 0 s)
  have hg0 : MemLp g 2 (hardySobolevMeasure ModulatedGroup.ofPosReal posRealHaarMeasure 0 s) :=
    hg_cont.memLp_of_hasCompactSupport hg_supp
  let χext := (prodCompactM K).extendCharRange (prodCompactSection K)
    (prodCompactSection_rightInverse K) (prodCompactUnitChar K χ)
  let T : HardySobolevSpace ModulatedGroup.ofPosReal posRealHaarMeasure 0 s →L[ℂ]
      HardySobolevSpace (prodCompactM K) μProd 0 s :=
    ((hardySobolevMulChar (prodCompactM K) μProd 0 s
      χext).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (prodCompactPullbackSnd K μK μProd hμ s)
  let u := T (hg0.toLp g)
  have hu_closure :
      u ∈ (prodCompactToHardySobolev K μK μProd hμ s).toLinearMap.range.topologicalClosure := by
    have himg : T '' Set.range (schwartzPosRealToHardySobolev s) ⊆
        Set.range (prodCompactToHardySobolev K μK μProd hμ s) := by
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨SchwartzBruhatSpace.singleCLM (prodCompactM K) (prodCompactSection K)
        (prodCompactSection_rightInverse K) (prodCompactUnitChar K χ)
        ((SchwartzModuleRange.equivPosReal (prodCompactModuleRange_eq_top K)).symm φ), ?_⟩
      rw [prodCompactToHardySobolev_singleCLM]
      simp only [prodCompactModeEmbed, T, χext, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    have hcl : T '' Set.univ ⊆
        (prodCompactToHardySobolev K μK μProd hμ s).toLinearMap.range.topologicalClosure := by
      rw [← (schwartzPosRealToHardySobolev_denseRange s).closure_range]
      exact (image_closure_subset_closure_image T.continuous).trans (closure_mono himg)
    exact hcl ⟨hg0.toLp g, Set.mem_univ _, rfl⟩
  have hmem : MemLp (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) 2
      (hardySobolevMeasure (prodCompactM K) μProd 0 s) := by
    have hcont_full : Continuous (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) :=
      (continuous_subtype_val.comp (χ.continuous.comp continuous_fst)).mul
        (hg_cont.comp continuous_snd)
    have hsupp_full : HasCompactSupport (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hg_supp) ?_
      rintro ⟨c, t⟩ hne
      refine ⟨Set.mem_univ c, subset_tsupport g ?_⟩
      intro ht0; apply hne; simp [ht0]
    have _ : IsLocallyFiniteMeasure μProd := by rw [hμ]; infer_instance
    have _ : IsLocallyFiniteMeasure
        (hardySobolevMeasure (prodCompactM K) μProd 0 s) := by
      rw [hardySobolevMeasure_def]
      exact IsLocallyFiniteMeasure.withDensity_ofReal
        (continuous_hardySobolevWeight (prodCompactM K) 0 s)
    exact hcont_full.memLp_of_hasCompactSupport hsupp_full
  refine ⟨hmem, ?_⟩
  have heq : hmem.toLp (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2) = u := by
    apply Lp.ext
    have h1 := coeFn_hardySobolevMulChar (prodCompactM K) μProd 0 s χext
      (prodCompactPullbackSnd K μK μProd hμ s (hg0.toLp g))
    have h2 := coeFn_prodCompactPullbackSnd K μK μProd hμ s (hg0.toLp g)
    have h3 := QuasiMeasurePreserving.ae_eq_comp
      (measurePreserving_snd_hardySobolev_prodCompact K μK μProd hμ s).quasiMeasurePreserving
      (MemLp.coeFn_toLp hg0)
    filter_upwards [MemLp.coeFn_toLp hmem, h1, h2, h3] with p hp h1p h2p h3p
    dsimp only [Function.comp_apply] at h3p
    change (hmem.toLp (fun p : K × ℝ≥0ˣ ↦ (χ p.1 : ℂ) * g p.2)) p =
      (hardySobolevMulChar (prodCompactM K) μProd 0 s χext
        (prodCompactPullbackSnd K μK μProd hμ s (hg0.toLp g))) p
    rw [hp, h1p, h2p, h3p, extendCharRange_prodCompactUnitChar χ p]
  rwa [heq]

/-- `prodCompactToHardySobolev K μK μProd hμ s` has dense range for every compact second-countable
Hausdorff abelian group `K`, every probability measure `μK` on `K`, and every `s : ℝ`. -/
theorem prodCompactToHardySobolev_denseRange (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] (μK : Measure K) [IsProbabilityMeasure μK]
    (μProd : Measure (K × ℝ≥0ˣ)) (hμ : μProd = μK.prod posRealHaarMeasure) (s : ℝ) :
    DenseRange (prodCompactToHardySobolev K μK μProd hμ s) := by
  subst hμ
  let ν := hardySobolevMeasure (prodCompactM K) (μK.prod posRealHaarMeasure) 0 s
  have _ : IsLocallyFiniteMeasure ν := by
    dsimp only [ν]; rw [hardySobolevMeasure_def]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_hardySobolevWeight (prodCompactM K) 0 s)
  have _ : ν.Regular :=
    regular_hardySobolevMeasure (prodCompactM K) (μK.prod posRealHaarMeasure) 0 s
  let V₀ : Submodule ℂ (HardySobolevSpace (prodCompactM K) (μK.prod posRealHaarMeasure) 0 s) :=
    (prodCompactToHardySobolev K μK (μK.prod posRealHaarMeasure) rfl s).toLinearMap.range
  let V : Submodule ℂ (HardySobolevSpace (prodCompactM K) (μK.prod posRealHaarMeasure) 0 s) :=
    V₀.topologicalClosure
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro u
  change u ∈ (V : Set (HardySobolevSpace (prodCompactM K) (μK.prod posRealHaarMeasure) 0 s))
  rw [← (V₀.isClosed_topologicalClosure).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  obtain ⟨F, hF_supp, hF_norm, hF_cont, hF_memLp⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hε2)
  have hF_dist : dist (hF_memLp.toLp F) u ≤ ε / 2 := by
    rw [dist_eq_norm, Lp.norm_def]
    have heq : ⇑(hF_memLp.toLp F - u) =ᵐ[ν] F - (u : K × ℝ≥0ˣ → ℂ) := by
      filter_upwards [Lp.coeFn_sub (hF_memLp.toLp F) u, MemLp.coeFn_toLp hF_memLp] with p h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae heq, eLpNorm_sub_comm]
    calc (eLpNorm ((u : K × ℝ≥0ˣ → ℂ) - F) 2 ν).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_norm
      _ = ε / 2 := ENNReal.toReal_ofReal hε2.le
  let K₂₀ : Set ℝ≥0ˣ := Prod.snd '' tsupport F
  have hK₂₀_comp : IsCompact K₂₀ := hF_supp.image continuous_snd
  have hlog_bd : Bornology.IsBounded (posRealLogEquiv '' K₂₀) :=
    (hK₂₀_comp.image posRealLogEquiv.continuous).isBounded
  obtain ⟨R₀, hR₀⟩ := hlog_bd.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hR_bound : ∀ t ∈ K₂₀, |posRealLogEquiv t| ≤ R := fun t ht ↦ by
    have hmem : posRealLogEquiv t ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  let K₂ : Set ℝ≥0ˣ := posRealLogEquiv.symm '' Set.Icc (-(R + 1)) (R + 1)
  have hK₂_comp : IsCompact K₂ := isCompact_Icc.image posRealLogEquiv.symm.continuous
  let Kset : Set (K × ℝ≥0ˣ) := (Set.univ : Set K) ×ˢ K₂
  have hK_comp : IsCompact Kset := isCompact_univ.prod hK₂_comp
  have _ : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_comp
  let η : ℝ≥0ˣ → ℝ := fun t ↦ max 0 (min 1 (R + 1 - |posRealLogEquiv t|))
  have hη_cont : Continuous η :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_abs.comp posRealLogEquiv.continuous)))
  have hη_bounds : ∀ t, 0 ≤ η t ∧ η t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hη_one : ∀ t, |posRealLogEquiv t| ≤ R → η t = 1 := fun t ht ↦ by
    have h1 : 1 ≤ R + 1 - |posRealLogEquiv t| := by linarith
    simp only [η, min_eq_left h1, max_eq_right zero_le_one]
  have hη_zero : ∀ t, t ∉ K₂ → η t = 0 := fun t ht ↦ by
    have hnot : ¬ |posRealLogEquiv t| ≤ R + 1 := fun hle ↦
      ht ⟨posRealLogEquiv t, abs_le.mp hle, posRealLogEquiv.symm_apply_apply t⟩
    have hlt : R + 1 - |posRealLogEquiv t| ≤ 0 := by linarith [not_le.mp hnot]
    simp only [η, min_eq_right (hlt.trans zero_le_one), max_eq_left hlt]
  have hF_mul_η : ∀ p : K × ℝ≥0ˣ, (η p.2 : ℂ) * F p = F p := fun p ↦ by
    by_cases hp : p ∈ tsupport F
    · have hp2 : p.2 ∈ K₂₀ := ⟨p, hp, rfl⟩
      rw [hη_one p.2 (hR_bound p.2 hp2), Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  let clampLog : ℝ≥0ˣ → K₂ := fun t ↦
    ⟨posRealLogEquiv.symm (max (-(R + 1)) (min (R + 1) (posRealLogEquiv t))),
      ⟨_, ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, rfl⟩⟩
  have hclamp_cont : Continuous clampLog :=
    (posRealLogEquiv.symm.continuous.comp (continuous_const.max
      (continuous_const.min posRealLogEquiv.continuous))).subtype_mk _
  have hclamp_eq : ∀ {t : ℝ≥0ˣ} (ht : t ∈ K₂), clampLog t = ⟨t, ht⟩ := by
    intro t ⟨x, hx, hxt⟩
    subst hxt
    apply Subtype.ext
    change posRealLogEquiv.symm (max (-(R + 1)) (min (R + 1) (posRealLogEquiv
      (posRealLogEquiv.symm x)))) = posRealLogEquiv.symm x
    rw [posRealLogEquiv.apply_symm_apply, min_eq_right hx.2, max_eq_right hx.1]
  let liftCutoff : C(Kset, ℂ) → (K × ℝ≥0ˣ → ℂ) := fun φ p ↦
    (η p.2 : ℂ) * φ ⟨(p.1, (clampLog p.2).1), ⟨Set.mem_univ p.1, (clampLog p.2).2⟩⟩
  have h_lift_cont : ∀ φ : C(Kset, ℂ), Continuous (liftCutoff φ) := fun φ ↦
    (Complex.continuous_ofReal.comp (hη_cont.comp continuous_snd)).mul
      (φ.continuous.comp ((continuous_fst.prodMk
        (continuous_subtype_val.comp (hclamp_cont.comp continuous_snd))).subtype_mk _))
  have h_lift_supp : ∀ φ : C(Kset, ℂ), HasCompactSupport (liftCutoff φ) := fun φ ↦ by
    refine HasCompactSupport.of_support_subset_isCompact hK_comp ?_
    rintro ⟨c, t⟩ hne
    refine ⟨Set.mem_univ c, ?_⟩
    by_contra ht
    apply hne
    change (η t : ℂ) * _ = 0
    rw [hη_zero t ht, Complex.ofReal_zero, zero_mul]
  have h_lift_mem : ∀ φ : C(Kset, ℂ), MemLp (liftCutoff φ) 2 ν := fun φ ↦
    (h_lift_cont φ).memLp_of_hasCompactSupport (h_lift_supp φ)
  let S_gen : Set C(Kset, ℂ) :=
    { p | ∃ (χ : PontryaginDual K) (k : ℕ), ∀ x : Kset,
      p x = (χ x.1.1 : ℂ) * ((posRealLogEquiv x.1.2 : ℂ) ^ k) }
  let M₀ : Submodule ℂ C(Kset, ℂ) := Submodule.span ℂ S_gen
  have h_one_M₀ : (1 : C(Kset, ℂ)) ∈ M₀ :=
    Submodule.subset_span ⟨1, 0, fun x ↦ by simp⟩
  let A : StarSubalgebra ℂ C(Kset, ℂ) :=
    { carrier := M₀
      zero_mem' := M₀.zero_mem
      add_mem' := fun ha hb ↦ M₀.add_mem ha hb
      one_mem' := h_one_M₀
      mul_mem' := fun {a b} ha hb ↦ by
        change a ∈ M₀ at ha; change b ∈ M₀ at hb
        induction ha using Submodule.span_induction with
        | mem p hp =>
          rcases hp with ⟨χ₁, k₁, hp⟩
          induction hb using Submodule.span_induction with
          | mem q hq =>
            rcases hq with ⟨χ₂, k₂, hq⟩
            exact Submodule.subset_span ⟨χ₁ * χ₂, k₁ + k₂, fun x ↦ by
              simp only [ContinuousMap.mul_apply, hp x, hq x, PontryaginDual.mul_apply,
                Circle.coe_mul, pow_add]
              ring⟩
          | zero => rw [mul_zero]; exact M₀.zero_mem
          | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact M₀.add_mem ih1 ih2
          | smul c _ _ ih => rw [mul_smul_comm]; exact M₀.smul_mem c ih
        | zero => rw [zero_mul]; exact M₀.zero_mem
        | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact M₀.add_mem ih1 ih2
        | smul c _ _ ih => rw [smul_mul_assoc]; exact M₀.smul_mem c ih
      algebraMap_mem' := fun c ↦ by
        change algebraMap ℂ C(Kset, ℂ) c ∈ M₀
        rw [Algebra.algebraMap_eq_smul_one]
        exact M₀.smul_mem c h_one_M₀
      star_mem' := fun {a} ha ↦ by
        change a ∈ M₀ at ha
        induction ha using Submodule.span_induction with
        | mem p hp =>
          rcases hp with ⟨χ, k, hp⟩
          exact Submodule.subset_span ⟨χ⁻¹, k, fun x ↦ by
            simp only [ContinuousMap.coe_star, Pi.star_apply, hp x, star_mul', star_pow,
              Complex.star_def, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
              PontryaginDual.inv_apply]⟩
        | zero => rw [star_zero]; exact M₀.zero_mem
        | add _ _ _ _ ih1 ih2 => rw [star_add]; exact M₀.add_mem ih1 ih2
        | smul c _ _ ih => rw [star_smul]; exact M₀.smul_mem (star c) ih }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    by_cases hc : x.1.1 = y.1.1
    · have ht : x.1.2 ≠ y.1.2 := fun h ↦ hne (Prod.ext hc h)
      let p₂ : C(Kset, ℂ) :=
        ⟨fun z ↦ (posRealLogEquiv z.1.2 : ℂ), Complex.continuous_ofReal.comp
          (posRealLogEquiv.continuous.comp (continuous_snd.comp continuous_subtype_val))⟩
      have hp₂ : p₂ ∈ A := Submodule.subset_span ⟨1, 1, fun z ↦ by simp [p₂]⟩
      refine ⟨p₂, ⟨p₂, hp₂, rfl⟩, ?_⟩
      change (posRealLogEquiv x.1.2 : ℂ) ≠ (posRealLogEquiv y.1.2 : ℂ)
      exact (Complex.ofReal_injective.comp posRealLogEquiv.injective).ne ht
    · obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne hc
      let p₁ : C(Kset, ℂ) :=
        ⟨fun z ↦ (χ z.1.1 : ℂ),
          continuous_subtype_val.comp
            (χ.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
      have hp₁ : p₁ ∈ A := Submodule.subset_span ⟨χ, 0, fun z ↦ by simp [p₁]⟩
      refine ⟨p₁, ⟨p₁, hp₁, rfl⟩, ?_⟩
      change (χ x.1.1 : ℂ) ≠ (χ y.1.1 : ℂ)
      exact Circle.coe_injective.ne hχ
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_in_V : ∀ φ ∈ A, (h_lift_mem φ).toLp (liftCutoff φ) ∈ V := by
    intro φ hφ
    change φ ∈ M₀ at hφ
    induction hφ using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨χ, k, hp⟩
      let g : ℝ≥0ˣ → ℂ := fun t ↦ (η t : ℂ) * (posRealLogEquiv t : ℂ) ^ k
      have hg_cont : Continuous g :=
        (Complex.continuous_ofReal.comp hη_cont).mul
          ((Complex.continuous_ofReal.comp posRealLogEquiv.continuous).pow k)
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact hK₂_comp ?_
        intro t hne; by_contra ht; apply hne
        simp only [g, hη_zero t ht, Complex.ofReal_zero, zero_mul]
      obtain ⟨hg_mem, hmem_V⟩ :=
        char_mul_memLp_mem_closure μK (μK.prod posRealHaarMeasure) rfl s χ hg_cont hg_supp
      have heq_fn : liftCutoff p = fun q : K × ℝ≥0ˣ ↦ (χ q.1 : ℂ) * g q.2 := by
        funext q
        rcases q with ⟨c, t⟩
        by_cases ht : t ∈ K₂
        · have hcl : (clampLog t).1 = t := congrArg Subtype.val (hclamp_eq ht)
          change (η t : ℂ) * p ⟨(c, (clampLog t).1), _⟩ = (χ c : ℂ) * ((η t : ℂ) *
            (posRealLogEquiv t : ℂ) ^ k)
          rw [hp]
          dsimp only
          rw [hcl]
          ring
        · change (η t : ℂ) * _ = (χ c : ℂ) * ((η t : ℂ) * _)
          rw [hη_zero t ht, Complex.ofReal_zero, zero_mul, zero_mul, mul_zero]
      have h_eq_lp : (h_lift_mem p).toLp (liftCutoff p) =
          hg_mem.toLp (fun q : K × ℝ≥0ˣ ↦ (χ q.1 : ℂ) * g q.2) := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_lift_mem p), MemLp.coeFn_toLp hg_mem] with q h1 h2
        rw [h1, h2, heq_fn]
      rwa [h_eq_lp]
    | zero =>
      have h0 : (h_lift_mem 0).toLp (liftCutoff 0) = 0 := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_lift_mem 0), Lp.coeFn_zero ℂ 2 ν] with q h1 h2
        rw [h1, h2]; simp [liftCutoff]
      rw [h0]; exact V.zero_mem
    | add p q hp hq ih1 ih2 =>
      have hadd : (h_lift_mem (p + q)).toLp (liftCutoff (p + q)) =
          (h_lift_mem p).toLp (liftCutoff p) + (h_lift_mem q).toLp (liftCutoff q) := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_lift_mem (p + q)),
          Lp.coeFn_add ((h_lift_mem p).toLp (liftCutoff p)) ((h_lift_mem q).toLp (liftCutoff q)),
          MemLp.coeFn_toLp (h_lift_mem p), MemLp.coeFn_toLp (h_lift_mem q)] with x h0 h1 h2 h3
        rw [h0, h1, Pi.add_apply, h2, h3]
        simp only [liftCutoff, ContinuousMap.add_apply, mul_add]
      rw [hadd]; exact V.add_mem ih1 ih2
    | smul c p hp ih =>
      have hsm : (h_lift_mem (c • p)).toLp (liftCutoff (c • p)) =
          c • (h_lift_mem p).toLp (liftCutoff p) := by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_lift_mem (c • p)),
          Lp.coeFn_smul c ((h_lift_mem p).toLp (liftCutoff p)),
          MemLp.coeFn_toLp (h_lift_mem p)] with x h0 h1 h2
        rw [h0, h1, Pi.smul_apply, h2, smul_eq_mul]
        simp only [liftCutoff, ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hsm]; exact V.smul_mem c ih
  let FK : C(Kset, ℂ) := ⟨fun x ↦ F x.1, hF_cont.comp continuous_subtype_val⟩
  have hFK_mem : FK ∈ (A.topologicalClosure : Set C(Kset, ℂ)) := by rw [hA_top]; trivial
  have hνK_lt : ν Kset < ∞ := hK_comp.measure_lt_top
  let M_K : ℝ := (ν Kset).toReal ^ (1 / 2 : ℝ)
  have hMK_nonneg : 0 ≤ M_K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ : ℝ := (ε / 3) / (1 + M_K)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have hδM_lt : δ * M_K < ε / 2 := by
    rw [show δ * M_K = (ε / 3) * (M_K / (1 + M_K)) by ring]
    have hfrac : M_K / (1 + M_K) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  obtain ⟨φ, hφA, hφ_dist⟩ := Metric.mem_closure_iff.mp hFK_mem δ hδ_pos
  rw [dist_comm, ContinuousMap.dist_lt_iff hδ_pos] at hφ_dist
  have hpt : ∀ p : K × ℝ≥0ˣ,
      ‖liftCutoff φ p - F p‖ ≤ ‖Kset.indicator (fun _ ↦ δ) p‖ := by
    intro p
    by_cases hpK : p ∈ Kset
    · have hp2 : p.2 ∈ K₂ := hpK.2
      have hcl : (clampLog p.2).1 = p.2 := congrArg Subtype.val (hclamp_eq hp2)
      have hl : liftCutoff φ p = (η p.2 : ℂ) * φ ⟨p, hpK⟩ := by
        change (η p.2 : ℂ) * φ ⟨(p.1, (clampLog p.2).1), _⟩ = _
        congr 2; exact Subtype.ext (Prod.ext rfl hcl)
      rw [hl, ← hF_mul_η p, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (hη_bounds p.2).1, Set.indicator_of_mem hpK, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc η p.2 * ‖φ ⟨p, hpK⟩ - F p‖
          ≤ 1 * ‖φ ⟨p, hpK⟩ - FK ⟨p, hpK⟩‖ :=
            mul_le_mul_of_nonneg_right (hη_bounds p.2).2 (norm_nonneg _)
        _ ≤ δ := by rw [one_mul, ← dist_eq_norm]; exact (hφ_dist ⟨p, hpK⟩).le
    · have hp2 : p.2 ∉ K₂ := fun h ↦ hpK ⟨Set.mem_univ p.1, h⟩
      have hη0 : η p.2 = 0 := hη_zero p.2 hp2
      have hl : liftCutoff φ p = 0 := by
        change (η p.2 : ℂ) * _ = 0
        rw [hη0, Complex.ofReal_zero, zero_mul]
      have hF0 : F p = 0 := by rw [← hF_mul_η p, hη0, Complex.ofReal_zero, zero_mul]
      rw [hl, hF0, sub_zero, norm_zero, Set.indicator_of_notMem hpK, norm_zero]
  have hnorm_diff : ‖(h_lift_mem φ).toLp (liftCutoff φ) - hF_memLp.toLp F‖ ≤ δ * M_K := by
    rw [Lp.norm_def]
    have hdiff_ae : ⇑((h_lift_mem φ).toLp (liftCutoff φ) - hF_memLp.toLp F) =ᵐ[ν]
        fun p ↦ liftCutoff φ p - F p := by
      filter_upwards [Lp.coeFn_sub ((h_lift_mem φ).toLp (liftCutoff φ)) (hF_memLp.toLp F),
        MemLp.coeFn_toLp (h_lift_mem φ), MemLp.coeFn_toLp hF_memLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have he1 := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) hdiff_ae
    have he2 := eLpNorm_mono_ae (p := (2 : ℝ≥0∞))
      ((h_lift_cont φ).sub hF_cont).aestronglyMeasurable (ae_of_all ν hpt)
    have he3 := eLpNorm_indicator_const (μ := ν) (p := (2 : ℝ≥0∞)) (c := δ)
      hK_comp.isClosed.measurableSet.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hνK_lt.ne))
      (he1.le.trans (he2.trans_eq he3))
    simpa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg hδ_pos.le, M_K,
      ENNReal.toReal_rpow] using hto
  refine ⟨(h_lift_mem φ).toLp (liftCutoff φ), hA_in_V φ hφA, ?_⟩
  rw [dist_eq_norm]
  calc ‖u - (h_lift_mem φ).toLp (liftCutoff φ)‖
      = ‖(u - hF_memLp.toLp F) + (hF_memLp.toLp F - (h_lift_mem φ).toLp (liftCutoff φ))‖ := by
        congr 1; abel
    _ ≤ ‖u - hF_memLp.toLp F‖ + ‖hF_memLp.toLp F - (h_lift_mem φ).toLp (liftCutoff φ)‖ :=
        norm_add_le _ _
    _ = dist (hF_memLp.toLp F) u + ‖(h_lift_mem φ).toLp (liftCutoff φ) - hF_memLp.toLp F‖ := by
        rw [norm_sub_rev u (hF_memLp.toLp F), ← dist_eq_norm (hF_memLp.toLp F) u,
          norm_sub_rev (hF_memLp.toLp F)]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hF_dist (hnorm_diff.trans_lt hδM_lt)
    _ = ε := add_halves ε

/-- The unitary character `(c, 1) ↦ c ^ n` on `circleM.unitSubgroup` for `n : ℤ`. -/
noncomputable def circleProdZPowChar (n : ℤ) : PontryaginDual circleM.unitSubgroup where
  toFun g := g.1.1 ^ n
  map_one' := one_zpow n
  map_mul' g₁ g₂ := mul_zpow g₁.1.1 g₂.1.1 n
  continuous_toFun := (continuous_zpow n).comp (continuous_fst.comp continuous_subtype_val)

/-- `circleProdPosRealToHardySobolev s` has dense range for every `s : ℝ`. -/
theorem circleProdPosRealToHardySobolev_denseRange (s : ℝ) :
    DenseRange (circleProdPosRealToHardySobolev s) :=
  prodCompactToHardySobolev_denseRange Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s

end DenseRangeProof

/-! ### Section 4: Coarsening equivalence, inversion operator, and isotype realizations -/

section ConcreteAutAndRealization

/-- Coarsening completion equivalence on `K × ℝ≥0ˣ`: for every compact second-countable
Hausdorff abelian group `K`, probability measure `μK`, Haar measure `μProd = μK × μ_{ℝ_{>0}}`,
`s : ℝ`, and unitary character `ω` of `(prodCompactM K).unitSubgroup`, the uniform completion of
`SchwartzPosReal` equipped with the `HardySobolevSpace` subspace topology is canonically
topologically isomorphic to the `ω`-isotype coinvariants of `HardySobolevSpace`. -/
noncomputable def prodCompactCoarseningEquiv (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] (μK : Measure K) [IsProbabilityMeasure μK]
    (μProd : Measure (K × ℝ≥0ˣ)) [μProd.IsHaarMeasure]
    (hμ : μProd = μK.prod posRealHaarMeasure) (s : ℝ)
    (ω : PontryaginDual (prodCompactM K).unitSubgroup) :
    UniformSpace.Completion
        (InducedSubspace
          ((prodCompactToHardySobolev K μK μProd hμ s).comp
            ((isotypeInvariants (prodCompactM K)
              (schwartzBruhatLeftAction (prodCompactM K) (prodCompactSection K)
                (prodCompactSection_rightInverse K)) 1).subtypeL.comp
              (schwartzPosRealEquivInvariants (prodCompactM K)
                (ModulatedGroup.ofProdCompactSection K)
                (ModulatedGroup.ofProdCompactSection_rightInverse K) 1).toContinuousLinearMap))
          (⊤ : Submodule ℂ SchwartzPosReal)) ≃L[ℂ]
      isotypeCoinvariants (prodCompactM K)
        (hardySobolevLeftAction (prodCompactM K) μProd 0 s)
        (hardySobolevLeftAction_isStronglyContinuous (prodCompactM K) μProd 0 s)
        (hardySobolevLeftAction_isUniformlyContinuousOn_of_isCompact (prodCompactM K)
          μProd 0 s (prodCompactM K).isCompact_unitSubgroup)
        ω :=
  schwartzPosRealCompletionEquivCoinvariants (prodCompactM K)
    (ModulatedGroup.ofProdCompactSection K) (ModulatedGroup.ofProdCompactSection_rightInverse K)
    (hardySobolevLeftAction (prodCompactM K) μProd 0 s)
    (hardySobolevLeftAction_continuous_uncurry (prodCompactM K) μProd 0 s)
    (prodCompactToHardySobolev K μK μProd hμ s)
    (prodCompactToHardySobolev_equivariant K μK μProd hμ s) ω
    (continuous_induced_prodCompactMulChar K μK μProd hμ s ω)
    (continuous_induced_prodCompactMulChar_symm K μK μProd hμ s ω)
    (prodCompactToHardySobolev_denseRange K μK μProd hμ s)

/-- The canonical nontrivial unitary character `(c, 1) ↦ c` on `circleM.unitSubgroup`. -/
noncomputable def circleUnitCharacter : PontryaginDual circleM.unitSubgroup :=
  circleProdZPowChar 1

/-- `circleUnitCharacter` is nontrivial on `circleM.unitSubgroup`. -/
theorem circleUnitCharacter_ne_one : circleUnitCharacter ≠ 1 := by
  intro h
  let c₀ : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let g₀ : circleM.unitSubgroup := ⟨(c₀, 1), rfl⟩
  have hev := congrArg (fun ω : PontryaginDual circleM.unitSubgroup ↦ ((ω g₀ : Circle) : ℂ)) h
  have h1 : (circleUnitCharacter g₀ : ℂ) = Complex.I := by
    change ((c₀ ^ (1 : ℤ) : Circle) : ℂ) = Complex.I
    rw [zpow_one]
  rw [h1] at hev
  have him := congrArg Complex.im hev
  simp at him

/-- Module-preserving topological group automorphism `(c, t) ↦ (c⁻¹, t)` of `Circle × ℝ≥0ˣ`. -/
@[expose] noncomputable def circleInvAut : (Circle × ℝ≥0ˣ) ≃ₜ* (Circle × ℝ≥0ˣ) where
  toFun p := (p.1⁻¹, p.2)
  invFun p := (p.1⁻¹, p.2)
  left_inv p := Prod.ext (inv_inv p.1) rfl
  right_inv p := Prod.ext (inv_inv p.1) rfl
  map_mul' p q := Prod.ext (mul_inv p.1 q.1) rfl
  continuous_toFun := (continuous_inv.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_inv.comp continuous_fst).prodMk continuous_snd

/-- `circleInvAut` preserves `circleM.moduleHom`. -/
theorem circleInvAut_moduleHom (g : Circle × ℝ≥0ˣ) :
    circleM.moduleHom (circleInvAut g) = circleM.moduleHom g := rfl

/-- Pushing `circleUnitCharacter` forward along `circleInvAut` produces a strictly distinct
unitary character of `circleM.unitSubgroup`. -/
theorem autPushChar_circleUnitCharacter_ne :
    circleM.autPushChar circleInvAut circleInvAut_moduleHom circleUnitCharacter ≠
      circleUnitCharacter := by
  intro h
  let c₀ : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let g₀ : circleM.unitSubgroup := ⟨(c₀, 1), rfl⟩
  have hev := congrArg (fun ω : PontryaginDual circleM.unitSubgroup ↦ ((ω g₀ : Circle) : ℂ)) h
  rw [ModulatedGroup.autPushChar_apply] at hev
  have h1 : (circleUnitCharacter ((circleM.autRestrictUnit circleInvAut
      circleInvAut_moduleHom).symm g₀) : ℂ) = -Complex.I := by
    change (((c₀⁻¹ : Circle) ^ (1 : ℤ) : Circle) : ℂ) = -Complex.I
    rw [zpow_one, Circle.coe_inv]
    exact Complex.inv_I
  have h2 : (circleUnitCharacter g₀ : ℂ) = Complex.I := by
    change ((c₀ ^ (1 : ℤ) : Circle) : ℂ) = Complex.I
    rw [zpow_one]
  rw [h1, h2] at hev
  have him := congrArg Complex.im hev
  norm_num at him

/-- Continuous `ℂ`-linear automorphism `(circleInvOp f)(c, t) = f(c⁻¹, t)` on
`SchwartzBruhatSpace circleM circleSection circleSection_rightInverse`. -/
noncomputable def circleInvOp :
    SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →L[ℂ]
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse :=
  let L : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →ₗ[ℂ]
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse :=
    { toFun := fun f ↦
        ⟨f.coeff.mapDomain (circleM.autPushChar circleInvAut circleInvAut_moduleHom)⟩
      map_add' := fun _ _ ↦ SchwartzBruhatSpace.ext_coeff Finsupp.mapDomain_add
      map_smul' := fun c f ↦
        SchwartzBruhatSpace.ext_coeff (Finsupp.mapDomain_smul c f.coeff) }
  { toLinearMap := L
    cont := by
      change Continuous L
      rw [SchwartzBruhatSpace.continuous_iff_continuous_comp_single]
      intro ω
      have hcomp : (L ∘
          SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω) =
          SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse
            (circleM.autPushChar circleInvAut circleInvAut_moduleHom ω) := by
        funext φ
        exact SchwartzBruhatSpace.ext_coeff Finsupp.mapDomain_single
      rw [hcomp]
      exact (SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse
        (circleM.autPushChar circleInvAut circleInvAut_moduleHom ω)).continuous }

/-- Action of `circleInvOp` on a single Fourier mode `singleCLM`. -/
@[simp] theorem circleInvOp_singleCLM (ω : PontryaginDual circleM.unitSubgroup)
    (φ : SchwartzModuleRange circleM.moduleRange) :
    circleInvOp
        (SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω φ) =
      SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse
        (circleM.autPushChar circleInvAut circleInvAut_moduleHom ω) φ :=
  SchwartzBruhatSpace.ext_coeff Finsupp.mapDomain_single

/-- Pointwise evaluation formula `(circleInvOp f) g = f (circleInvAut.symm g)`. -/
@[simp] theorem circleInvOp_apply
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
    (g : Circle × ℝ≥0ˣ) :
    circleInvOp f g = f (circleInvAut.symm g) := by
  have hconv : f = ∑ ω ∈ f.coeff.support,
      SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω
        (f.coeff ω) :=
    (SchwartzBruhatSpace.sum_singleCLM_coeffCLM f).symm
  conv_lhs => rw [hconv]
  conv_rhs => rw [hconv]
  rw [map_sum]
  let ev : Circle × ℝ≥0ˣ →
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →+ ℂ := fun p ↦
    { toFun := fun h ↦ h p, map_zero' := zero_apply p, map_add' := fun h₁ h₂ ↦ add_apply h₁ h₂ p }
  change (ev g) (∑ ω ∈ f.coeff.support,
      circleInvOp (SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse
        ω (f.coeff ω))) =
    (ev (circleInvAut.symm g)) (∑ ω ∈ f.coeff.support,
      SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω
        (f.coeff ω))
  rw [map_sum (ev g), map_sum (ev (circleInvAut.symm g))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  change circleInvOp (SchwartzBruhatSpace.singleCLM circleM circleSection
      circleSection_rightInverse ω (f.coeff ω)) g =
    (SchwartzBruhatSpace.singleCLM circleM circleSection circleSection_rightInverse ω
      (f.coeff ω)) (circleInvAut.symm g)
  rw [circleInvOp_singleCLM, SchwartzBruhatSpace.singleCLM_apply,
    SchwartzBruhatSpace.singleCLM_apply]
  have hmod : circleM.moduleHomRange (circleInvAut.symm g) = circleM.moduleHomRange g := rfl
  have hchar : circleM.extendCharRange circleSection circleSection_rightInverse
      (circleM.autPushChar circleInvAut circleInvAut_moduleHom ω) g =
      circleM.extendCharRange circleSection circleSection_rightInverse ω (circleInvAut.symm g) := by
    rw [ModulatedGroup.extendCharRange_apply, ModulatedGroup.extendCharRange_apply,
      ModulatedGroup.autPushChar_apply]
    congr 1
    apply Subtype.ext
    have hsec : (circleSection (circleM.moduleHomRange g) : Circle × ℝ≥0ˣ) = (1, g.2) := rfl
    have hsec2 :
        (circleSection (circleM.moduleHomRange (circleInvAut.symm g)) : Circle × ℝ≥0ˣ) =
          (1, g.2) := rfl
    have hinv_sec : circleInvAut.symm ((1 : Circle), g.2) = (1, g.2) := by
      apply Prod.ext
      · change (1 : Circle)⁻¹ = 1; exact inv_one
      · rfl
    rw [circleM.coe_autRestrictUnit_symm_apply, circleM.coe_splitEquivRange_fst,
      circleM.coe_splitEquivRange_fst, hsec, hsec2, map_mul, map_inv, hinv_sec]
  rw [hmod, hchar]

/-- Global twisted equivariance `circleInvOp (L_g f) = L_{circleInvAut g} (circleInvOp f)`. -/
theorem circleInvOp_equivariant (g : Circle × ℝ≥0ˣ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    circleInvOp (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse g f) =
      schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse
        (circleInvAut g) (circleInvOp f) := by
  ext x
  rw [circleInvOp_apply, schwartzBruhatLeftAction_apply, schwartzBruhatLeftAction_apply,
    circleInvOp_apply]
  congr 1
  rw [map_mul, map_inv, circleInvAut.symm_apply_apply]

private noncomputable def circleInvMulEquiv : Circle ≃ₜ* Circle where
  toFun c := c⁻¹
  invFun c := c⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

/-- `circleInvAut.symm` preserves `hardySobolevMeasure circleM circleProdPosRealHaar 0 s`
for every `s : ℝ`. -/
theorem measurePreserving_circleInvAut_symm (s : ℝ) :
    MeasurePreserving circleInvAut.symm
      (hardySobolevMeasure circleM circleProdPosRealHaar 0 s)
      (hardySobolevMeasure circleM circleProdPosRealHaar 0 s) := by
  have hhaar :
      MeasurePreserving circleInvAut.symm circleProdPosRealHaar circleProdPosRealHaar := by
    rw [circleProdPosRealHaar_eq_prodCompactHaar, prodCompactHaar_def]
    have hcirc : MeasurePreserving circleInvMulEquiv (Measure.haarProbMeasure Circle)
        (Measure.haarProbMeasure Circle) :=
      ⟨(map_continuous circleInvMulEquiv).measurable,
        Measure.map_haarProbMeasure_continuousMulEquiv circleInvMulEquiv⟩
    exact hcirc.prod (MeasurePreserving.id posRealHaarMeasure)
  have hmeas : Measurable (circleInvAut.symm : Circle × ℝ≥0ˣ → Circle × ℝ≥0ˣ) :=
    (map_continuous circleInvAut.symm).measurable
  have hemb : MeasurableEmbedding (circleInvAut.symm : Circle × ℝ≥0ˣ → Circle × ℝ≥0ˣ) :=
    circleInvAut.symm.toHomeomorph.measurableEmbedding
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, hardySobolevMeasure_def,
    withDensity_apply _ (hmeas hA), withDensity_apply _ hA]
  have hcomp :
      (Set.indicator (circleInvAut.symm ⁻¹' A) fun p ↦
        ENNReal.ofReal (hardySobolevWeight circleM 0 s p)) =
      fun p ↦ (Set.indicator A fun q ↦ ENNReal.ofReal (hardySobolevWeight circleM 0 s q))
        (circleInvAut.symm p) := by
    funext p
    by_cases hp : circleInvAut.symm p ∈ A
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hp), Set.indicator_of_mem hp]
      simp only [hardySobolevWeight_def]; rfl
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hp), Set.indicator_of_notMem hp]
  rw [← lintegral_indicator (hmeas hA), ← lintegral_indicator hA,
    hcomp, hhaar.lintegral_comp_emb hemb]

/-- `circleProdPosRealToHardySobolev s` intertwines `circleInvOp` with
`Lp.compMeasurePreservingₗᵢ ℂ circleInvAut.symm`. -/
theorem circleProdPosRealToHardySobolev_circleInvOp (s : ℝ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    circleProdPosRealToHardySobolev s (circleInvOp f) =
      Lp.compMeasurePreservingₗᵢ ℂ circleInvAut.symm (measurePreserving_circleInvAut_symm s)
        (circleProdPosRealToHardySobolev s f) := by
  apply Lp.ext
  filter_upwards [coeFn_circleProdPosRealToHardySobolev s (circleInvOp f),
    Lp.coeFn_compMeasurePreserving (circleProdPosRealToHardySobolev s f)
      (measurePreserving_circleInvAut_symm s),
    QuasiMeasurePreserving.ae_eq_comp
      (measurePreserving_circleInvAut_symm s).quasiMeasurePreserving
      (coeFn_circleProdPosRealToHardySobolev s f)] with p hp1 hp2 hp3
  dsimp only [Function.comp_apply] at hp2 hp3
  change (Lp.compMeasurePreservingₗᵢ ℂ circleInvAut.symm
      (measurePreserving_circleInvAut_symm s) (circleProdPosRealToHardySobolev s f)) p =
    (circleProdPosRealToHardySobolev s f) (circleInvAut.symm p) at hp2
  rw [hp1, hp2, hp3, circleInvOp_apply]

/-- `circleInvOp` is an isometry for the `HardySobolevSpace` subspace norm. -/
@[simp] theorem norm_circleProdPosRealToHardySobolev_circleInvOp (s : ℝ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :
    ‖circleProdPosRealToHardySobolev s (circleInvOp f)‖ =
      ‖circleProdPosRealToHardySobolev s f‖ := by
  rw [circleProdPosRealToHardySobolev_circleInvOp, LinearIsometry.norm_map]

/-- Continuity of `circleInvOp` for the `HardySobolevSpace` subspace topology. -/
theorem continuous_induced_circleInvOp (s : ℝ) :
    @Continuous
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      (TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance)
      circleInvOp := by
  let _ : TopologicalSpace
      (SchwartzBruhatSpace circleM circleSection circleSection_rightInverse) :=
    TopologicalSpace.induced (circleProdPosRealToHardySobolev s) inferInstance
  refine continuous_induced_rng.mpr ?_
  have hcomp : ((circleProdPosRealToHardySobolev s : _ → _) ∘ circleInvOp) =
      (Lp.compMeasurePreservingₗᵢ ℂ circleInvAut.symm
        (measurePreserving_circleInvAut_symm s)).toContinuousLinearMap ∘
        (circleProdPosRealToHardySobolev s) :=
    funext fun f ↦ circleProdPosRealToHardySobolev_circleInvOp s f
  rw [hcomp]
  exact (Lp.compMeasurePreservingₗᵢ ℂ circleInvAut.symm
    (measurePreserving_circleInvAut_symm s)).continuous.comp continuous_induced_dom

/-- Modulated isotype comparison and twisted-equivariant operator extension on `Circle × ℝ≥0ˣ`,
realized in `HardySobolevSpace circleM circleProdPosRealHaar 0 s` with nontrivial character
`circleUnitCharacter`, module-preserving inversion `circleInvAut`, and induced-continuous
operator `circleInvOp`. -/
theorem circleProdPosReal_isotypeComparison (s : ℝ)
    (f : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse)
    (u : HardySobolevSpace circleM circleProdPosRealHaar 0 s) :
    circleUnitCharacter ≠ 1 ∧
    circleM.autPushChar circleInvAut circleInvAut_moduleHom circleUnitCharacter ≠
      circleUnitCharacter ∧
    (isotypeAverageOp circleM (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
        (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
        (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s
          circleM.isCompact_unitSubgroup)
        circleUnitCharacter).ker.comap (circleProdPosRealToHardySobolev s).toLinearMap =
      (isotypeAverageOp circleM
        (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
        (schwartzBruhatLeftAction_isStronglyContinuous circleM circleSection
          circleSection_rightInverse)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup circleM circleSection
          circleSection_rightInverse) circleUnitCharacter).ker ∧
    (isotypeInvariants circleM (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
        circleUnitCharacter).comap (circleProdPosRealToHardySobolev s).toLinearMap =
      isotypeInvariants circleM
        (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
        circleUnitCharacter ∧
    DenseRange (inducedCoinvariantsMap circleM
      (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
      (schwartzBruhatLeftAction_isStronglyContinuous circleM circleSection
        circleSection_rightInverse)
      (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup circleM circleSection
        circleSection_rightInverse)
      (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
      (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
      (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s circleM.isCompact_unitSubgroup)
      (circleProdPosRealToHardySobolev s)
      (fun g x ↦ circleProdPosRealToHardySobolev_equivariant s g.1 x) circleUnitCharacter) ∧
    (∀ g : Circle × ℝ≥0ˣ,
      extendOfInduced (circleProdPosRealToHardySobolev s)
          (circleProdPosRealToHardySobolev_denseRange s) circleInvOp
          (continuous_induced_circleInvOp s)
          (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s g u) =
        hardySobolevLeftAction circleM circleProdPosRealHaar 0 s (circleInvAut g)
          (extendOfInduced (circleProdPosRealToHardySobolev s)
            (circleProdPosRealToHardySobolev_denseRange s) circleInvOp
            (continuous_induced_circleInvOp s) u)) ∧
    (extendedAutCoinvariantsOp circleM
        (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
        (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
        (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
        (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s circleM.isCompact_unitSubgroup)
        (circleProdPosRealToHardySobolev s) (circleProdPosRealToHardySobolev_denseRange s)
        (fun g x ↦ circleProdPosRealToHardySobolev_equivariant s g.1 x) circleInvOp
        (continuous_induced_circleInvOp s) circleInvAut circleInvAut_moduleHom
        (fun g x ↦ circleInvOp_equivariant g.1 x) circleUnitCharacter
        (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (extendOfInduced (circleProdPosRealToHardySobolev s)
        (circleProdPosRealToHardySobolev_denseRange s) circleInvOp
        (continuous_induced_circleInvOp s) u) ∧
      inducedAutCoinvariantsOp circleM
          (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
          (schwartzBruhatLeftAction_isStronglyContinuous circleM circleSection
            circleSection_rightInverse)
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup circleM circleSection
            circleSection_rightInverse)
          circleInvAut circleInvAut_moduleHom circleInvOp
          (fun g x ↦ circleInvOp_equivariant g.1 x) circleUnitCharacter
          (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk (circleInvOp f)) := by
  refine ⟨circleUnitCharacter_ne_one, autPushChar_circleUnitCharacter_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact schwartzBruhat_comap_ker_isotypeAverageOp circleM circleSection
      circleSection_rightInverse (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
      (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
      (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s circleM.isCompact_unitSubgroup)
      (circleProdPosRealToHardySobolev s) (circleProdPosRealToHardySobolev_injective s)
      (circleProdPosRealToHardySobolev_equivariant s) circleUnitCharacter
  · exact schwartzBruhat_comap_isotypeInvariants circleM circleSection circleSection_rightInverse
      (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
      (circleProdPosRealToHardySobolev s) (circleProdPosRealToHardySobolev_injective s)
      (circleProdPosRealToHardySobolev_equivariant s) circleUnitCharacter
  · exact schwartzBruhat_denseRange_inducedCoinvariantsMap circleM circleSection
      circleSection_rightInverse (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
      (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
      (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s circleM.isCompact_unitSubgroup)
      (circleProdPosRealToHardySobolev s) (circleProdPosRealToHardySobolev_equivariant s)
      circleUnitCharacter (circleProdPosRealToHardySobolev_denseRange s)
  · exact fun g ↦ schwartzBruhat_extendOfInduced_equivariant circleM circleSection
      circleSection_rightInverse (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
      (circleProdPosRealToHardySobolev s) (circleProdPosRealToHardySobolev_denseRange s)
      (circleProdPosRealToHardySobolev_equivariant s) circleInvOp
      (continuous_induced_circleInvOp s) circleInvAut circleInvOp_equivariant g u
  · exact ⟨rfl, rfl⟩

/-- Coarsening completion equivalence on `Circle × ℝ≥0ˣ`: for every `s : ℝ` and every unitary
character `ω` of `circleM.unitSubgroup`, the uniform completion of `SchwartzPosReal` equipped with
the `HardySobolevSpace` subspace topology is canonically topologically isomorphic to the
`ω`-isotype coinvariants of `HardySobolevSpace`. -/
noncomputable def circleProdPosRealCoarseningEquiv (s : ℝ)
    (ω : PontryaginDual circleM.unitSubgroup) :
    UniformSpace.Completion
        (InducedSubspace
          ((circleProdPosRealToHardySobolev s).comp
            ((isotypeInvariants circleM
              (schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse)
              1).subtypeL.comp
              (schwartzPosRealEquivInvariants circleM
                (ModulatedGroup.ofProdCompactSection Circle)
                (ModulatedGroup.ofProdCompactSection_rightInverse Circle) 1).toContinuousLinearMap))
          (⊤ : Submodule ℂ SchwartzPosReal)) ≃L[ℂ]
      isotypeCoinvariants circleM (hardySobolevLeftAction circleM circleProdPosRealHaar 0 s)
        (circleProdPosRealLeftAction_isStronglyContinuous 0 s)
        (circleProdPosRealLeftAction_isUniformlyContinuousOn 0 s circleM.isCompact_unitSubgroup)
        ω :=
  prodCompactCoarseningEquiv Circle (Measure.haarProbMeasure Circle) _ circleHaarEq s ω

/-- Covariant bilinear kernel theorem on `Circle × ℝ≥0ˣ`: every jointly continuous covariant
`ℂ`-bilinear form on `SchwartzBruhatSpace × SchwartzBruhatSpace` for the pair
`(circleUnitCharacter, circleM.autPushChar circleInvAut ... circleUnitCharacter)` admits a unique
kernel `K : SchwartzPosRealProd →L[ℂ] ℂ`. -/
theorem existsUnique_kernel_of_continuous_bilinear_circleProdPosReal
    (B : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →ₗ[ℂ]
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse →ₗ[ℂ] ℂ)
    (hB : Continuous (fun p :
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse ×
      SchwartzBruhatSpace circleM circleSection circleSection_rightInverse ↦ B p.1 p.2))
    (hB₁ : ∀ (g₁ : circleM.unitSubgroup) (f₁ f₂),
      B ((circleUnitCharacter g₁ : ℂ) •
          schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse g₁ f₁) f₂ =
        B f₁ f₂)
    (hB₂ : ∀ (g₂ : circleM.unitSubgroup) (f₁ f₂),
      B f₁ ((circleM.autPushChar circleInvAut circleInvAut_moduleHom circleUnitCharacter g₂ : ℂ) •
          schwartzBruhatLeftAction circleM circleSection circleSection_rightInverse g₂ f₂) =
        B f₁ f₂) :
    ∃! K : SchwartzPosRealProd →L[ℂ] ℂ,
      ∀ f₁ f₂ : SchwartzBruhatSpace circleM circleSection circleSection_rightInverse,
        B f₁ f₂ = K (SchwartzPosRealProd.prodMul
          ((schwartzPosRealEquivCoinvariants circleM (ModulatedGroup.ofProdCompactSection Circle)
            (ModulatedGroup.ofProdCompactSection_rightInverse Circle)
            circleUnitCharacter).symm (Submodule.Quotient.mk f₁))
          ((schwartzPosRealEquivCoinvariants circleM (ModulatedGroup.ofProdCompactSection Circle)
            (ModulatedGroup.ofProdCompactSection_rightInverse Circle)
            (circleM.autPushChar circleInvAut circleInvAut_moduleHom
              circleUnitCharacter)).symm (Submodule.Quotient.mk f₂))) :=
  existsUnique_kernel_of_continuous_bilinear_schwartzBruhat_isotype circleM
    (ModulatedGroup.ofProdCompactSection Circle)
    (ModulatedGroup.ofProdCompactSection_rightInverse Circle)
    circleUnitCharacter
    (circleM.autPushChar circleInvAut circleInvAut_moduleHom circleUnitCharacter)
    B hB hB₁ hB₂

end ConcreteAutAndRealization

end PaperLib.SchwartzBruhat
