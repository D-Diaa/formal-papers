/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicVectorSchwartz
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Multivariate Global Adelic Fourier Transform and Untwisted Vector Poisson Summation
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform NNReal NumberField
open scoped NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise Real
open scoped RealInnerProductSpace SchwartzMap nonZeroDivisors

namespace PaperLib
open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Fintype instance on real infinite places of $F$. -/
noncomputable local instance instFintypeIsRealAVP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Fintype instance on complex infinite places of $F$. -/
noncomputable local instance instFintypeIsComplexAVP {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical decidable equality on infinite places of $F$. -/
noncomputable local instance instDecidableEqInfPlaceAVP {F : Type*} [Field F] :
    DecidableEq (InfinitePlace F) :=
  Classical.typeDecidableEq _

noncomputable local instance instSecondCountableComplexAVP :
    SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

noncomputable local instance instSecondCountableMixedAVP {F : Type*} [Field F] [NumberField F] :
    SecondCountableTopology (euclidean.mixedSpace F) :=
  (euclidean.toMixed F).toHomeomorph.secondCountableTopology

section VecFourierAndPoisson

variable (F : Type*) [Field F] [NumberField F]

private abbrev EuclideanMixedVec (m : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin m ↦ euclidean.mixedSpace F)

noncomputable local instance instBorelSpaceMixedAVP :
    BorelSpace (euclidean.mixedSpace F) :=
  inferInstance

private instance instBorelSpaceEuclideanMixedVecAVP (m : ℕ) :
    BorelSpace (EuclideanMixedVec F m) :=
  PiLp.borelSpace 2

private instance instMeasureSpaceEuclideanMixedVecAVP (m : ℕ) :
    MeasureSpace (EuclideanMixedVec F m) :=
  measureSpaceOfInnerProductSpace

private instance instIsAddHaarEuclideanMixedVecAVP (m : ℕ) :
    IsAddHaarMeasure (volume : Measure (EuclideanMixedVec F m)) :=
  isAddHaarMeasure_basis_addHaar _

private def toMixedVecCLE (m : ℕ) :
    EuclideanMixedVec F m ≃L[ℝ] (Fin m → mixedSpace F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ euclidean.mixedSpace F)).trans
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin m ↦ euclidean.toMixed F)

private lemma volumePreserving_ofLp_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    ∀ (m : ℕ), MeasurePreserving (@WithLp.ofLp 2 (Fin m → E)) volume volume
  | 0 => by
    refine ⟨WithLp.measurable_ofLp 2 (Fin 0 → E), ?_⟩
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | hne
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]
      subst hs_univ
      rw [Measure.map_apply (WithLp.measurable_ofLp 2 (Fin 0 → E)) MeasurableSet.univ,
        Set.preimage_univ]
      let b₀ := stdOrthonormalBasis ℝ (PiLp 2 (fun _ : Fin 0 ↦ E))
      have hvol_par : (volume : Measure (PiLp 2 (fun _ : Fin 0 ↦ E))) (parallelepiped b₀) = 1 :=
        b₀.volume_parallelepiped
      have hne_par : (parallelepiped b₀).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, measure_empty] at hvol_par
          exact one_ne_zero hvol_par.symm
      have hb_univ : parallelepiped b₀ = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ by
          obtain ⟨y, hy⟩ := hne_par
          rwa [Subsingleton.elim x y]
      have hvolL : (volume : Measure (PiLp 2 (fun _ : Fin 0 ↦ E))) Set.univ = 1 := by
        rwa [← hb_univ]
      have hvolR : (volume : Measure (Fin 0 → E)) Set.univ = 1 := by
        have hpi : (Set.univ : Set (Fin 0 → E)) = Set.univ.pi fun _ : Fin 0 ↦ Set.univ := by
          ext
          simp
        rw [hpi, volume_pi_pi]
        simp
      rw [hvolL, hvolR]
  | m + 1 => by
    let splitIso : PiLp 2 (fun _ : Fin (m + 1) ↦ E) ≃ₗᵢ[ℝ]
        WithLp 2 (E × PiLp 2 (fun _ : Fin m ↦ E)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
        invFun := fun p ↦ WithLp.toLp 2
          (Fin.cons (α := fun _ : Fin (m + 1) ↦ E) p.ofLp.1 p.ofLp.2.ofLp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ WithLp.ofLp_injective 2 (Fin.cons_self_tail x.ofLp)
        right_inv := fun p ↦ by
          apply WithLp.ofLp_injective 2
          ext1
          · simp
          · apply WithLp.ofLp_injective 2
            simp
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
            PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
          rfl }
    have h1 := LinearIsometryEquiv.measurePreserving splitIso
    have h2 := WithLp.volume_preserving_ofLp E (PiLp 2 (fun _ : Fin m ↦ E))
    have h3 := (MeasurePreserving.id (volume : Measure E)).prod
      (volumePreserving_ofLp_pi (E := E) m)
    have h4 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm
    have hcomp := ((h4.comp h3).comp h2).comp h1
    refine ⟨WithLp.measurable_ofLp 2 (Fin (m + 1) → E), ?_⟩
    have hf : (WithLp.ofLp : PiLp 2 (fun _ : Fin (m + 1) ↦ E) → Fin (m + 1) → E) =
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm ∘
          Prod.map id (@WithLp.ofLp 2 (Fin m → E))) ∘ WithLp.ofLp) ∘ splitIso := by
      funext x
      exact ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) 0).symm_apply_apply
        x.ofLp).symm
    rw [hf]
    exact hcomp.map_eq

private lemma volumePreserving_toMixedVecCLE (m : ℕ) :
    MeasurePreserving (toMixedVecCLE F m) volume volume :=
  (measurePreserving_pi _ _ fun _ : Fin m ↦ euclidean.volumePreserving_toMixed F).comp
    (volumePreserving_ofLp_pi m)

/-- Archimedean $m$-variable Fourier transform on `𝓢(Fin m → mixedSpace F, ℂ)`. -/
def archVecFourierCLM (m : ℕ) :
    𝓢(Fin m → mixedSpace F, ℂ) →L[ℂ] 𝓢(Fin m → mixedSpace F, ℂ) :=
  (((2 : ℂ) ^ nrComplexPlaces F) ^ m) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((ContinuousLinearEquiv.piCongrRight fun _ : Fin m ↦ traceToEuclidean F).trans
          (toMixedVecCLE F m).symm)).comp
      ((SchwartzMap.fourierTransformCLM ℂ).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toMixedVecCLE F m))))

variable {F}

private abbrev vecCosetSetP {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c : Fin m → FiniteAdeleRing (𝓞 F) F) : Set (Fin m → FiniteAdeleRing (𝓞 F) F) :=
  Set.univ.pi fun i ↦
    c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))

private lemma mem_vecCosetSetP_iff {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c a : Fin m → FiniteAdeleRing (𝓞 F) F) :
    a ∈ vecCosetSetP I c ↔ ∀ i : Fin m, a i - c i ∈ finiteIdealSubgroup F I := by
  rw [Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ⟨fun ⟨z, hz, hza⟩ ↦ ?_, fun hi ↦ ?_⟩
  · rw [← hza]
    simpa only [vadd_eq_add, add_sub_cancel_left] using SetLike.mem_coe.mp hz
  · exact ⟨a i - c i, SetLike.mem_coe.mpr hi, by simp [vadd_eq_add]⟩

private lemma archVecFourierCLM_apply {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (v : Fin m → mixedSpace F) :
    archVecFourierCLM F m g v =
      (((2 : ℂ) ^ nrComplexPlaces F) ^ m) *
        ∫ u : Fin m → mixedSpace F,
          Real.fourierChar (-∑ i : Fin m, mixedInner F (u i) (traceToEuclidean F (v i))) •
            g u := by
  have hAM : IsAddHaarMeasure (volume : Measure ℂ) := inferInstance
  have : IsAddHaarMeasure (volume : Measure (mixedSpace F)) := inferInstance
  have : ∀ _ : Fin m, SigmaFinite (volume : Measure (mixedSpace F)) := fun _ ↦ inferInstance
  rw [archVecFourierCLM]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply]
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hmp := volumePreserving_toMixedVecCLE F m
  rw [← hmp.integral_comp (toMixedVecCLE F m).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let y : EuclideanMixedVec F m := (toMixedVecCLE F m).symm (fun i ↦ traceToEuclidean F (v i))
  have hy : ∀ i : Fin m, euclidean.toMixed F (y.ofLp i) = traceToEuclidean F (v i) := fun i ↦
    congrFun ((toMixedVecCLE F m).apply_symm_apply (fun j ↦ traceToEuclidean F (v j))) i
  have hinner : ⟪x, y⟫ =
      ∑ i : Fin m, mixedInner F (toMixedVecCLE F m x i) (traceToEuclidean F (v i)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪x.ofLp i, y.ofLp i⟫ =
      mixedInner F (euclidean.toMixed F (x.ofLp i)) (traceToEuclidean F (v i))
    rw [← mixedInner_toMixed, hy i]
  change Real.fourierChar (-⟪x, y⟫) • g (toMixedVecCLE F m x) = _
  rw [hinner]

private def mkAdele (a : InfiniteAdeleRing F) (b : FiniteAdeleRing (𝓞 F) F) :
    AdeleRing (𝓞 F) F :=
  (a, b)

@[simp]
private lemma mkAdele_fst (a : InfiniteAdeleRing F) (b : FiniteAdeleRing (𝓞 F) F) :
    (mkAdele a b).1 = a :=
  rfl

@[simp]
private lemma mkAdele_snd (a : InfiniteAdeleRing F) (b : FiniteAdeleRing (𝓞 F) F) :
    (mkAdele a b).2 = b :=
  rfl

private lemma adelicChar_neg_sum_mul {m : ℕ} (x y : Fin m → AdeleRing (𝓞 F) F) :
    adelicChar F (-(∑ i : Fin m, x i * y i)) =
      infAdeleChar F (-(∑ i : Fin m, (x i).1 * (y i).1)) *
        finAdeleChar F (-(∑ i : Fin m, (x i).2 * (y i).2)) := by
  have hfst : (-(∑ i : Fin m, x i * y i)).1 = -(∑ i : Fin m, (x i).1 * (y i).1) := by
    rw [Prod.fst_neg, Prod.fst_sum]
    rfl
  have hsnd : (-(∑ i : Fin m, x i * y i)).2 = -(∑ i : Fin m, (x i).2 * (y i).2) := by
    rw [Prod.snd_neg, Prod.snd_sum]
    rfl
  change infAdeleChar F (-(∑ i : Fin m, x i * y i)).1 *
    finAdeleChar F (-(∑ i : Fin m, x i * y i)).2 = _
  rw [hfst, hsnd]

private lemma infVecChar_eq_fourierChar {m : ℕ} (x y : Fin m → InfiniteAdeleRing F) :
    infAdeleChar F (-(∑ i : Fin m, x i * y i)) =
      (Real.fourierChar (-∑ i : Fin m,
        mixedInner F (InfiniteAdeleRing.ringEquiv_mixedSpace F (x i))
          (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F (y i)))) : ℂ) := by
  have h1D (a b : InfiniteAdeleRing F) :
      infAdeleChar F (-(a * b)) =
        (Real.fourierChar (-mixedInner F (InfiniteAdeleRing.ringEquiv_mixedSpace F a)
          (traceToEuclidean F (InfiniteAdeleRing.ringEquiv_mixedSpace F b))) : ℂ) := by
    rw [infAdeleChar_neg, infAdeleChar_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      ← Complex.inv_eq_conj (Circle.norm_coe _)]
  rw [map_neg_sum_eq_prod (infAdeleChar_zero F) (infAdeleChar_add F),
    map_neg_sum_eq_prod (φ := fun r : ℝ ↦ (Real.fourierChar r : ℂ))
      (by rw [AddChar.map_zero_eq_one, Circle.coe_one])
      (fun a b ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul])]
  exact Finset.prod_congr rfl fun i _ ↦ h1D (x i) (y i)

private lemma integral_infVecChar_mul {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (y_inf : Fin m → InfiniteAdeleRing F) :
    (∫ x_inf : Fin m → InfiniteAdeleRing F,
      infAdeleChar F (-(∑ i : Fin m, x_inf i * y_inf i)) *
        g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x_inf i))
      ∂(Measure.pi fun _ : Fin m ↦ infAdeleHaar F)) =
      archVecFourierCLM F m g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y_inf i)) := by
  let hhomeo : (Fin m → mixedSpace F) ≃ₜ (Fin m → InfiniteAdeleRing F) :=
    Homeomorph.piCongrRight fun _ : Fin m ↦ (InfiniteAdeleRing.homeomorphMixedSpace F).symm
  rw [pi_infAdeleHaar_eq_smul_map F m, integral_smul_measure,
    hhomeo.measurableEmbedding.integral_map]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, archVecFourierCLM_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [infVecChar_eq_fourierChar]
  have hu (i : Fin m) : InfiniteAdeleRing.ringEquiv_mixedSpace F (hhomeo u i) = u i := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.homeomorphMixedSpace F).symm (u i)) = u i
    rw [InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, RingEquiv.apply_symm_apply]
  simp_rw [hu, Circle.smul_def, smul_eq_mul]

private lemma integral_finVecChar_vecCosetSet {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c y_fin : Fin m → FiniteAdeleRing (𝓞 F) F) :
    (∫ x_fin : Fin m → FiniteAdeleRing (𝓞 F) F,
      finAdeleChar F (-(∑ i : Fin m, x_fin i * y_fin i)) *
        (vecCosetSetP I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) x_fin
      ∂(Measure.pi fun _ : Fin m ↦ finAdeleHaar F)) =
      finAdeleChar F (-(∑ i : Fin m, c i * y_fin i)) *
        (((finAdeleHaar F
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) ^ m) *
        (Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F (traceDualIdeal F I) :
            Set (FiniteAdeleRing (𝓞 F) F))).indicator
          (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) y_fin := by
  have hfin_char_prod (a b : Fin m → FiniteAdeleRing (𝓞 F) F) :
      finAdeleChar F (-(∑ i : Fin m, a i * b i)) =
        ∏ i : Fin m, finAdeleChar F (-(a i * b i)) :=
    map_neg_sum_eq_prod (by simp [finAdeleChar_zero]) (finAdeleChar_add F) (fun i ↦ a i * b i)
  have hfactor (x_fin : Fin m → FiniteAdeleRing (𝓞 F) F) :
      finAdeleChar F (-(∑ i : Fin m, x_fin i * y_fin i)) *
        (vecCosetSetP I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) x_fin =
        ∏ i : Fin m, (finAdeleChar F (-(x_fin i * y_fin i)) *
          (c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
            (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (x_fin i)) := by
    rw [hfin_char_prod x_fin y_fin, Finset.prod_mul_distrib]
    congr 1
    by_cases hx : x_fin ∈ vecCosetSetP I c
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (hx i trivial), Pi.one_apply]
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i : Fin m, x_fin i ∉
          c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) := by
        by_contra hall
        push Not at hall
        exact hx fun i _ ↦ hall i
      obtain ⟨i₀, hi₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  simp_rw [hfactor]
  have : SigmaFinite (finAdeleHaar F) := inferInstance
  rw [integral_fintype_prod_eq_prod (fun i z ↦
    finAdeleChar F (-(z * y_fin i)) *
      (c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
        (1 : FiniteAdeleRing (𝓞 F) F → ℂ) z)]
  have h1D (i : Fin m) :
      (∫ z : FiniteAdeleRing (𝓞 F) F,
        finAdeleChar F (-(z * y_fin i)) *
          (c i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
            (1 : FiniteAdeleRing (𝓞 F) F → ℂ) z ∂(finAdeleHaar F)) =
        finAdeleChar F (-(c i * y_fin i)) *
          ((finAdeleHaar F
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) *
          (finiteIdealSubgroup F (traceDualIdeal F I) :
            Set (FiniteAdeleRing (𝓞 F) F)).indicator
            (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (y_fin i) := by
    let S_I : Set (FiniteAdeleRing (𝓞 F) F) := finiteIdealSubgroup F I
    rw [← integral_add_right_eq_self _ (c i)]
    have hrew (u : FiniteAdeleRing (𝓞 F) F) :
        finAdeleChar F (-((u + c i) * y_fin i)) *
            (c i +ᵥ S_I).indicator (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (u + c i) =
          finAdeleChar F (-(c i * y_fin i)) *
            S_I.indicator (fun z ↦ finAdeleChar F (-(z * y_fin i))) u := by
      have hchar : finAdeleChar F (-((u + c i) * y_fin i)) =
          finAdeleChar F (-(c i * y_fin i)) * finAdeleChar F (-(u * y_fin i)) := by
        rw [← finAdeleChar_add]
        congr 1
        ring
      have hmem : u + c i ∈ c i +ᵥ S_I ↔ u ∈ finiteIdealSubgroup F I := by
        constructor
        · rintro ⟨w, hw, hwu⟩
          have hw' : w = u := add_right_cancel (by
            simpa only [vadd_eq_add, add_comm (c i) w] using hwu)
          rwa [← hw']
        · intro hu
          exact ⟨u, hu, add_comm (c i) u⟩
      by_cases hu : u ∈ finiteIdealSubgroup F I
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem (SetLike.mem_coe.mpr hu),
          Pi.one_apply, mul_one, hchar]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu),
          Set.indicator_of_notMem (show u ∉ S_I from hu), mul_zero, mul_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hrew),
      integral_const_mul, integral_indicator (measurableSet_finiteIdealSubgroup F I),
      integral_finAdeleChar_finiteIdealSubgroup F I (y_fin i)]
    by_cases hy : y_fin i ∈ finiteIdealSubgroup F (traceDualIdeal F I)
    · rw [ite_eq_left hy, Set.indicator_of_mem (SetLike.mem_coe.mpr hy), Pi.one_apply, mul_one]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h ↦ hy h), mul_zero, mul_zero]
  simp_rw [h1D]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← hfin_char_prod c y_fin]
  congr 1
  by_cases hy : ∀ i : Fin m, y_fin i ∈ finiteIdealSubgroup F (traceDualIdeal F I)
  · have hymem : y_fin ∈ Set.univ.pi fun _ : Fin m ↦
        (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) :=
      fun i _ ↦ hy i
    rw [Set.indicator_of_mem hymem, Pi.one_apply]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (hy i), Pi.one_apply]
  · push Not at hy
    have hynot : y_fin ∉ Set.univ.pi fun _ : Fin m ↦
        (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) := by
      intro hmem
      obtain ⟨i, hi⟩ := hy
      exact hi (hmem i trivial)
    rw [Set.indicator_of_notMem hynot]
    obtain ⟨i₀, hi₀⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)

private lemma adelicVecFourier_pureTensor_eq {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c : Fin m → FiniteAdeleRing (𝓞 F) F)
    (y : Fin m → AdeleRing (𝓞 F) F) :
    (∫ x : Fin m → AdeleRing (𝓞 F) F,
      adelicChar F (-(∑ i : Fin m, x i * y i)) *
        AdelicVecSchwartz.pureTensor g I c x ∂(adelicVecHaar F m)) =
      archVecFourierCLM F m g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y i).1) *
        (finAdeleChar F (-(∑ i : Fin m, c i * (y i).2)) *
          (((finAdeleHaar F
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) ^ m) *
          (Set.univ.pi fun _ : Fin m ↦
            (finiteIdealSubgroup F (traceDualIdeal F I) :
              Set (FiniteAdeleRing (𝓞 F) F))).indicator
            (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (y i).2)) := by
  let splitEquiv : (Fin m → AdeleRing (𝓞 F) F) ≃ᵐ
      (Fin m → InfiniteAdeleRing F) × (Fin m → FiniteAdeleRing (𝓞 F) F) :=
    MeasurableEquiv.arrowProdEquivProdArrow
      (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) (Fin m)
  have : SigmaFinite (infAdeleHaar F) := inferInstance
  have : SigmaFinite (finAdeleHaar F) := inferInstance
  have hmp : MeasurePreserving splitEquiv (adelicVecHaar F m)
      ((Measure.pi fun _ : Fin m ↦ infAdeleHaar F).prod
        (Measure.pi fun _ : Fin m ↦ finAdeleHaar F)) := by
    rw [adelicVecHaar_def]
    exact MeasureTheory.measurePreserving_arrowProdEquivProdArrow
      (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) (Fin m)
      (fun _ : Fin m ↦ infAdeleHaar F) (fun _ : Fin m ↦ finAdeleHaar F)
  rw [← hmp.symm.integral_comp splitEquiv.symm.measurableEmbedding]
  have hfun (p : (Fin m → InfiniteAdeleRing F) × (Fin m → FiniteAdeleRing (𝓞 F) F)) :
      adelicChar F (-(∑ i : Fin m, splitEquiv.symm p i * y i)) *
        AdelicVecSchwartz.pureTensor g I c (splitEquiv.symm p) =
        (infAdeleChar F (-(∑ i : Fin m, p.1 i * (y i).1)) *
          g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 i))) *
        (finAdeleChar F (-(∑ i : Fin m, p.2 i * (y i).2)) *
          (vecCosetSetP I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) p.2) := by
    rw [adelicChar_neg_sum_mul, AdelicVecSchwartz.pureTensor_apply]
    change (infAdeleChar F (-(∑ i : Fin m, p.1 i * (y i).1)) *
        finAdeleChar F (-(∑ i : Fin m, p.2 i * (y i).2))) *
      (g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (p.1 i)) *
        (vecCosetSetP I c).indicator (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) p.2) = _
    ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_prod_mul (μ := Measure.pi fun _ : Fin m ↦ infAdeleHaar F)
      (ν := Measure.pi fun _ : Fin m ↦ finAdeleHaar F)
      (fun x₁ ↦ infAdeleChar F (-(∑ i : Fin m, x₁ i * (y i).1)) *
        g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x₁ i)))
      (fun x₂ ↦ finAdeleChar F (-(∑ i : Fin m, x₂ i * (y i).2)) *
        (vecCosetSetP I c).indicator 1 x₂),
    integral_infVecChar_mul, integral_finVecChar_vecCosetSet]

private lemma integrable_adelicVecChar_mul {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (y : Fin m → AdeleRing (𝓞 F) F) :
    Integrable (fun x : Fin m → AdeleRing (𝓞 F) F ↦
      adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x) (adelicVecHaar F m) := by
  have hcont_sum : ∀ (s : Finset (Fin m)),
      Continuous (fun x : Fin m → AdeleRing (𝓞 F) F ↦ ∑ i ∈ s, x i * y i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).mul continuous_const).add ih
  have hcont_ch : Continuous (fun x : Fin m → AdeleRing (𝓞 F) F ↦
      adelicChar F (-(∑ i : Fin m, x i * y i))) :=
    (continuous_adelicChar F).comp (continuous_neg.comp (hcont_sum Finset.univ))
  refine Φ.integrable.norm.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (hcont_ch.mul Φ.continuous).aestronglyMeasurable
  · rw [norm_mul, norm_adelicChar F, one_mul, norm_norm]

/-- The $m$-variable global adelic Fourier transform on `AdelicVecSchwartz F m`. -/
def adelicVecFourier {m : ℕ} (Φ : AdelicVecSchwartz F m) : AdelicVecSchwartz F m where
  toFun y :=
    ∫ x : Fin m → AdeleRing (𝓞 F) F,
      adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x ∂(adelicVecHaar F m)
  exists_level := by
    obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
    rcases (AdelicVecSchwartz.hasLevel_iff Φ I J).mp h with ⟨hIJ, hsupp, _⟩
    obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
    have hanti : (traceDualIdeal F J : FractionalIdeal (𝓞 F)⁰ F) ≤ traceDualIdeal F I := by
      intro z hz
      rw [coe_traceDualIdeal, FractionalIdeal.mem_dual I.ne_zero]
      rw [coe_traceDualIdeal, FractionalIdeal.mem_dual J.ne_zero] at hz
      exact fun a ha ↦ hz a (hIJ ha)
    refine ⟨traceDualIdeal F J, traceDualIdeal F I, hanti, fun y ⟨i₀, hi₀⟩ ↦ ?_,
      fun y z hz ↦ ?_⟩
    · have hsum_int : (∫ x : Fin m → AdeleRing (𝓞 F) F,
          adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x ∂(adelicVecHaar F m)) =
          ∑ q ∈ R, ∫ x : Fin m → AdeleRing (𝓞 F) F,
            adelicChar F (-(∑ i : Fin m, x i * y i)) *
              AdelicVecSchwartz.pureTensor
                (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
                (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) x
            ∂(adelicVecHaar F m) := by
        have hfn : (fun x : Fin m → AdeleRing (𝓞 F) F ↦
            adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x) =
            fun x ↦ ∑ q ∈ R, adelicChar F (-(∑ i : Fin m, x i * y i)) *
              AdelicVecSchwartz.pureTensor
                (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
                (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) x := by
          funext x
          conv_lhs => rw [hΦ]
          rw [AdelicVecSchwartz.sum_apply, Finset.mul_sum]
        rw [hfn, integral_finsetSum R fun q _ ↦ integrable_adelicVecChar_mul _ y]
      rw [hsum_int]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [adelicVecFourier_pureTensor_eq]
      have hnot : (fun i ↦ (y i).2) ∉ Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) :=
        fun hmem ↦ hi₀ (hmem i₀ trivial)
      rw [Set.indicator_of_notMem hnot, mul_zero, mul_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxJ : ∀ i : Fin m, (x i).2 ∈ finiteIdealSubgroup F J
      · suffices hch :
            adelicChar F
              (-(∑ i : Fin m, x i * mkAdele (y i).1 ((y i).2 + z i))) =
            adelicChar F (-(∑ i : Fin m, x i * y i)) by
          exact congrArg (· * Φ x) hch
        have heq_sum :
            -(∑ i : Fin m, x i * mkAdele (y i).1 ((y i).2 + z i)) =
            -(∑ i : Fin m, x i * y i) +
              -(∑ i : Fin m, mkAdele 0 ((x i).2 * z i)) := by
          rw [← neg_add, ← Finset.sum_add_distrib]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Prod.ext ?_ ?_)
          · change (x i).1 * (y i).1 = (x i).1 * (y i).1 + 0
            simp
          · change (x i).2 * ((y i).2 + z i) = (x i).2 * (y i).2 + (x i).2 * z i
            ring
        rw [heq_sum, adelicChar_add]
        have htriv : adelicChar F (-(∑ i : Fin m, mkAdele 0 ((x i).2 * z i))) = 1 := by
          have hmem_diff : ∀ i : Fin m, (x i).2 * z i ∈
              finiteIdealSubgroup F (differentInv F) := by
            intro i
            have hmul := mul_mem_finiteIdealSubgroup (hxJ i) (hz i)
            have hprod_le : ((J * traceDualIdeal F J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
                FractionalIdeal (𝓞 F)⁰ F) ≤ differentInv F := by
              rw [Units.val_mul, FractionalIdeal.mul_le]
              intro a ha b hb
              rw [coe_differentInv, FractionalIdeal.mem_dual one_ne_zero]
              intro r hr
              rw [coe_traceDualIdeal, FractionalIdeal.mem_dual J.ne_zero] at hb
              have hra : r * a ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
                simpa using FractionalIdeal.mul_mem_mul hr ha
              have htr := hb (r * a) hra
              rw [Algebra.traceForm_apply] at htr ⊢
              have heq_mul : a * b * r = b * (r * a) := by ring
              rwa [heq_mul]
            exact finiteIdealSubgroup_mono F hprod_le hmul
          have hsum_mem : (∑ i : Fin m, (x i).2 * z i) ∈
              finiteIdealSubgroup F (differentInv F) :=
            AddSubgroup.sum_mem _ fun i _ ↦ hmem_diff i
          have hsnd0 : (-(∑ i : Fin m, mkAdele 0 ((x i).2 * z i))).2 =
              -(∑ i : Fin m, (x i).2 * z i) := by
            rw [Prod.snd_neg, Prod.snd_sum]
            rfl
          have hfst0 : (-(∑ i : Fin m, mkAdele 0 ((x i).2 * z i))).1 = 0 := by
            rw [Prod.fst_neg, Prod.fst_sum]
            simp
          change infAdeleChar F (-(∑ i : Fin m, mkAdele 0 ((x i).2 * z i))).1 *
            finAdeleChar F (-(∑ i : Fin m, mkAdele 0 ((x i).2 * z i))).2 = 1
          rw [hfst0, hsnd0, infAdeleChar_zero, one_mul]
          exact finAdeleChar_eq_one_of_mem F
            ((finiteIdealSubgroup F (differentInv F)).neg_mem hsum_mem)
        rw [htriv, mul_one]
      · push Not at hxJ
        rw [hsupp x hxJ, mul_zero, mul_zero]
  exists_archSlice a := by
    obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
    obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
    let g_a : 𝓢(Fin m → mixedSpace F, ℂ) :=
      ∑ q ∈ R,
        (finAdeleChar F (-(∑ i : Fin m,
            algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) * a i)) *
          (((finAdeleHaar F
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) ^ m) *
          (Set.univ.pi fun _ : Fin m ↦
            (finiteIdealSubgroup F (traceDualIdeal F I) :
              Set (FiniteAdeleRing (𝓞 F) F))).indicator
            (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) a) •
          archVecFourierCLM F m
            (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)))
    refine ⟨g_a, fun x_inf ↦ ?_⟩
    let ya : Fin m → AdeleRing (𝓞 F) F := fun i ↦ mkAdele (x_inf i) (a i)
    have hfn : (fun x : Fin m → AdeleRing (𝓞 F) F ↦
        adelicChar F (-(∑ i : Fin m, x i * ya i)) * Φ x) =
        fun x ↦ ∑ q ∈ R, adelicChar F (-(∑ i : Fin m, x i * ya i)) *
          AdelicVecSchwartz.pureTensor
            (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
            (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) x := by
      funext x
      have hΦx : Φ x = (∑ q ∈ R, AdelicVecSchwartz.pureTensor
          (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
          (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) x :=
        congrArg (fun Ψ : AdelicVecSchwartz F m ↦ Ψ x) hΦ
      rw [hΦx, AdelicVecSchwartz.sum_apply, Finset.mul_sum]
    change (∫ x : Fin m → AdeleRing (𝓞 F) F,
      adelicChar F (-(∑ i : Fin m, x i * ya i)) * Φ x ∂(adelicVecHaar F m)) = _
    rw [hfn, integral_finsetSum R fun q _ ↦ integrable_adelicVecChar_mul _ ya]
    have hsum_eval : ∀ (S : Finset (Fin m → F))
        (fn : (Fin m → F) → 𝓢(Fin m → mixedSpace F, ℂ)) (u : Fin m → mixedSpace F),
        (∑ q ∈ S, fn q) u = ∑ q ∈ S, fn q u := fun S fn u ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert b t hb ih => rw [Finset.sum_insert hb, add_apply, ih, Finset.sum_insert hb]
    dsimp only [g_a]
    rw [hsum_eval]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [adelicVecFourier_pureTensor_eq]
    dsimp only [ya, mkAdele_fst, mkAdele_snd]
    rw [_root_.smul_apply, smul_eq_mul, mul_comm]

/-- Integral formula for `adelicVecFourier Φ`. -/
theorem adelicVecFourier_apply {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (y : Fin m → AdeleRing (𝓞 F) F) :
    adelicVecFourier Φ y =
      ∫ x : Fin m → AdeleRing (𝓞 F) F,
        adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x ∂(adelicVecHaar F m) := by
  unfold adelicVecFourier
  rfl

/-- Evaluation of `adelicVecFourier Φ` at `0`. -/
theorem adelicVecFourier_apply_zero {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    adelicVecFourier Φ 0 = ∫ x : Fin m → AdeleRing (𝓞 F) F, Φ x ∂(adelicVecHaar F m) := by
  rw [adelicVecFourier_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp_rw [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, adelicChar_zero, one_mul]

/-- On a factorized product `piProd φ`, `adelicVecFourier` factors as the product of 1D
`adelicFourier (φ i)`. -/
theorem adelicVecFourier_piProd {m : ℕ} (φ : Fin m → AdelicSchwartz F) :
    adelicVecFourier (AdelicVecSchwartz.piProd φ) =
      AdelicVecSchwartz.piProd (fun i ↦ adelicFourier (φ i)) := by
  ext y
  rw [adelicVecFourier_apply, AdelicVecSchwartz.piProd_apply]
  have hfun (x : Fin m → AdeleRing (𝓞 F) F) :
      adelicChar F (-(∑ i : Fin m, x i * y i)) * AdelicVecSchwartz.piProd φ x =
        ∏ i : Fin m, (adelicChar F (-(x i * y i)) * φ i (x i)) := by
    rw [map_neg_sum_eq_prod (adelicChar_zero F) (adelicChar_add F) (fun i ↦ x i * y i),
      AdelicVecSchwartz.piProd_apply, Finset.prod_mul_distrib]
  simp_rw [hfun]
  have : SigmaFinite (adelicHaar F) := inferInstance
  rw [adelicVecHaar_def,
    integral_fintype_prod_eq_prod (fun i z ↦ adelicChar F (-(z * y i)) * φ i z)]
  exact Finset.prod_congr rfl fun i _ ↦ (adelicFourier_apply (φ i) (y i)).symm

@[simp]
theorem adelicVecFourier_add {m : ℕ} (Φ Ψ : AdelicVecSchwartz F m) :
    adelicVecFourier (Φ + Ψ) = adelicVecFourier Φ + adelicVecFourier Ψ := by
  ext y
  simp only [adelicVecFourier_apply, AdelicVecSchwartz.add_apply, mul_add]
  exact integral_add (integrable_adelicVecChar_mul Φ y) (integrable_adelicVecChar_mul Ψ y)

@[simp]
theorem adelicVecFourier_smul {m : ℕ} (c : ℂ) (Φ : AdelicVecSchwartz F m) :
    adelicVecFourier (c • Φ) = c • adelicVecFourier Φ := by
  ext y
  simp only [adelicVecFourier_apply, AdelicVecSchwartz.smul_apply]
  have hfn : (fun x : Fin m → AdeleRing (𝓞 F) F ↦
      adelicChar F (-(∑ i : Fin m, x i * y i)) * (c * Φ x)) =
      fun x ↦ c * (adelicChar F (-(∑ i : Fin m, x i * y i)) * Φ x) :=
    funext fun _ ↦ by ring
  rw [hfn, integral_const_mul]

@[simp]
theorem adelicVecFourier_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AdelicVecSchwartz F m) :
    adelicVecFourier (∑ r ∈ s, f r) = ∑ r ∈ s, adelicVecFourier (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y
    simp [adelicVecFourier_apply]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, adelicVecFourier_add, ih, Finset.sum_insert ha]

/-- **Multivariate Global Adelic Fourier Inversion**:
`adelicVecFourier (adelicVecFourier Φ) x = Φ (-x)`. -/
theorem adelicVecFourier_adelicVecFourier {m : ℕ} (Φ : AdelicVecSchwartz F m)
    (x : Fin m → AdeleRing (𝓞 F) F) :
    adelicVecFourier (adelicVecFourier Φ) x = Φ (-x) := by
  have harch_inv (g : 𝓢(Fin m → mixedSpace F, ℂ)) (v : Fin m → mixedSpace F) :
      archVecFourierCLM F m (archVecFourierCLM F m g) v = g (-v) := by
    let e := toMixedVecCLE F m
    let T : (Fin m → mixedSpace F) ≃L[ℝ] (Fin m → mixedSpace F) :=
      ContinuousLinearEquiv.piCongrRight fun _ : Fin m ↦ traceToEuclidean F
    let A : EuclideanMixedVec F m ≃L[ℝ] EuclideanMixedVec F m := (e.trans T).trans e.symm
    let gE : 𝓢(EuclideanMixedVec F m, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
    have hA_selfAdj : (A.symm : EuclideanMixedVec F m →L[ℝ] EuclideanMixedVec F m) =
        ContinuousLinearMap.adjoint
          (A.symm : EuclideanMixedVec F m →L[ℝ] EuclideanMixedVec F m) := by
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro u₁ u₂
      have hcomm (p₁ p₂ : EuclideanMixedVec F m) : ⟪A p₁, p₂⟫ = ⟪p₁, A p₂⟫ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mixedInner_toMixed, ← mixedInner_toMixed]
        have hp (p : EuclideanMixedVec F m) :
            euclidean.toMixed F ((A p).ofLp i) =
              traceToEuclidean F (euclidean.toMixed F (p.ofLp i)) :=
          congrFun (e.apply_symm_apply (T (e p))) i
        rw [hp p₁, hp p₂, mixedInner_def, mixedInner_def]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by simp
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [traceToEuclidean_apply_isComplex, map_mul, Complex.conj_ofNat,
            Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
            Complex.im_ofNat, Complex.conj_re, Complex.conj_im]
          ring
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
        (hcomm (A.symm u₁) (A.symm u₂)).symm
    have hdetA : |LinearMap.det A.toLinearEquiv.toLinearMap| =
        (4 : ℝ) ^ (m * nrComplexPlaces F) := by
      have hconj : LinearMap.det A.toLinearEquiv.toLinearMap =
          LinearMap.det (T : (Fin m → mixedSpace F) →ₗ[ℝ] (Fin m → mixedSpace F)) := by
        simpa [A, LinearEquiv.conj_apply] using
          LinearMap.det_conj (T : (Fin m → mixedSpace F) →ₗ[ℝ] (Fin m → mixedSpace F))
            e.symm.toLinearEquiv
      have hpi_det : ∀ (k : ℕ),
          |LinearMap.det ((ContinuousLinearEquiv.piCongrRight fun _ : Fin k ↦
            traceToEuclidean F) : (Fin k → mixedSpace F) →ₗ[ℝ] (Fin k → mixedSpace F))| =
            ((4 : ℝ) ^ nrComplexPlaces F) ^ k := by
        intro k
        induction k with
        | zero =>
          let L₀ := (Fin 0 → mixedSpace F) →ₗ[ℝ] (Fin 0 → mixedSpace F)
          have : Subsingleton L₀ := inferInstance
          rw [Subsingleton.elim
            ((ContinuousLinearEquiv.piCongrRight fun _ : Fin 0 ↦ traceToEuclidean F) : L₀)
            LinearMap.id, LinearMap.det_id, abs_one, pow_zero]
        | succ k ih =>
          let splitL : (Fin (k + 1) → mixedSpace F) ≃ₗ[ℝ]
              mixedSpace F × (Fin k → mixedSpace F) :=
            { toFun := fun u ↦ (u 0, Fin.tail u)
              invFun := fun p ↦ Fin.cons p.1 p.2
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun u ↦ Fin.cons_self_tail u
              right_inv := fun ⟨a, b⟩ ↦ by
                dsimp only
                rw [Fin.cons_zero, Fin.tail_cons] }
          let T_succ : (Fin (k + 1) → mixedSpace F) →ₗ[ℝ] (Fin (k + 1) → mixedSpace F) :=
            (ContinuousLinearEquiv.piCongrRight fun _ : Fin (k + 1) ↦ traceToEuclidean F)
          let T_k : (Fin k → mixedSpace F) →ₗ[ℝ] (Fin k → mixedSpace F) :=
            (ContinuousLinearEquiv.piCongrRight fun _ : Fin k ↦ traceToEuclidean F)
          have hprod : splitL.conj T_succ = LinearMap.prodMap (traceToEuclidean F) T_k := by
            apply LinearMap.ext
            intro p
            refine Prod.ext ?_ (funext fun j ↦ ?_)
            · change traceToEuclidean F
                (Fin.cons (α := fun _ : Fin (k + 1) ↦ mixedSpace F) p.1 p.2 0) =
                traceToEuclidean F p.1
              rw [Fin.cons_zero]
            · change traceToEuclidean F
                (Fin.cons (α := fun _ : Fin (k + 1) ↦ mixedSpace F) p.1 p.2 j.succ) =
                traceToEuclidean F (p.2 j)
              rw [Fin.cons_succ]
          have hd : LinearMap.det (splitL.conj T_succ) = LinearMap.det T_succ :=
            LinearMap.det_conj T_succ splitL
          rw [hprod, LinearMap.det_prodMap] at hd
          rw [← hd, abs_mul, abs_det_traceToEuclidean F, ih, pow_succ']
      rw [hconj, hpi_det m, ← pow_mul, mul_comm]
    obtain ⟨w, rfl⟩ := e.surjective v
    have hstep1 : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (archVecFourierCLM F m g) :
        EuclideanMixedVec F m → ℂ) =
        fun z ↦ (((2 : ℂ) ^ nrComplexPlaces F) ^ m) • 𝓕 (gE : EuclideanMixedVec F m → ℂ) (A z) := by
      funext z
      simp only [archVecFourierCLM, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      congr 2
    change (((2 : ℂ) ^ nrComplexPlaces F) ^ m) *
        (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (archVecFourierCLM F m g))) (A w) =
        g (-e w)
    rw [SchwartzMap.fourier_coe]
    have hstep2 : 𝓕 (fun z ↦ (((2 : ℂ) ^ nrComplexPlaces F) ^ m) •
        𝓕 (gE : EuclideanMixedVec F m → ℂ) (A z)) (A w) =
        (((2 : ℂ) ^ nrComplexPlaces F) ^ m) *
          𝓕 ((𝓕 (gE : EuclideanMixedVec F m → ℂ)) ∘ A) (A w) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      simp_rw [smul_comm _ (((2 : ℂ) ^ nrComplexPlaces F) ^ m), integral_smul, smul_eq_mul,
        Function.comp_apply]
    rw [hstep1, hstep2, ← mul_assoc,
      A.fourier_comp (f := (𝓕 (gE : EuclideanMixedVec F m → ℂ))) (A w),
      hdetA, ← hA_selfAdj]
    have hdouble : 𝓕 (𝓕 (gE : EuclideanMixedVec F m → ℂ)) ((A.symm : _ →L[ℝ] _) (A w)) =
        g (-e w) := by
      have hff := congrFun (gE.continuous.fourierInv_fourier_eq gE.integrable
        (𝓕 gE).integrable) (-w)
      rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hff
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        gE, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_neg]
        using hff
    have hcancel : ((((2 : ℂ) ^ nrComplexPlaces F) ^ m) *
        (((2 : ℂ) ^ nrComplexPlaces F) ^ m)) *
        ((((4 : ℝ) ^ (m * nrComplexPlaces F))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← pow_mul, Nat.mul_comm (nrComplexPlaces F) m, ← mul_pow,
        show (2 : ℂ) * 2 = 4 by norm_num, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      exact mul_inv_cancel₀ (pow_ne_zero (m * nrComplexPlaces F) (by norm_num : (4 : ℂ) ≠ 0))
    rw [Complex.real_smul, ← mul_assoc, hcancel, one_mul, hdouble]
  obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
  obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
  conv_lhs => rw [hΦ]
  conv_rhs => rw [hΦ]
  rw [adelicVecFourier_sum, adelicVecFourier_sum, AdelicVecSchwartz.sum_apply,
    AdelicVecSchwartz.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let c : Fin m → FiniteAdeleRing (𝓞 F) F :=
    fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)
  let g := Φ.archSlice c
  have hpure (y : Fin m → AdeleRing (𝓞 F) F) :
      adelicVecFourier (AdelicVecSchwartz.pureTensor g I c) y =
        archVecFourierCLM F m g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y i).1) *
          (finAdeleChar F (-(∑ i : Fin m, c i * (y i).2)) *
            (((finAdeleHaar F
              (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) ^ m) *
            (vecCosetSetP (traceDualIdeal F I) 0).indicator
              (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (y i).2)) := by
    rw [adelicVecFourier_apply, adelicVecFourier_pureTensor_eq]
    have h0 : vecCosetSetP (traceDualIdeal F I) 0 =
        Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F)) := by
      ext a
      simp [vecCosetSetP]
    rw [h0]
  rw [adelicVecFourier_apply]
  have hrew (y : Fin m → AdeleRing (𝓞 F) F) :
      adelicChar F (-(∑ i : Fin m, y i * x i)) *
        adelicVecFourier (AdelicVecSchwartz.pureTensor g I c) y =
        (((finAdeleHaar F
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) ^ m) *
          (adelicChar F
              (-(∑ i : Fin m, y i * mkAdele (x i).1 ((x i).2 + c i))) *
            AdelicVecSchwartz.pureTensor (archVecFourierCLM F m g) (traceDualIdeal F I) 0 y) := by
    rw [hpure y, AdelicVecSchwartz.pureTensor_apply]
    have hch : adelicChar F (-(∑ i : Fin m, y i * x i)) *
        finAdeleChar F (-(∑ i : Fin m, c i * (y i).2)) =
        adelicChar F
          (-(∑ i : Fin m, y i * mkAdele (x i).1 ((x i).2 + c i))) := by
      rw [adelicChar_neg_sum_mul, adelicChar_neg_sum_mul, mul_assoc, ← finAdeleChar_add]
      congr 2
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (y i).2 * (x i).2 + c i * (y i).2 = (y i).2 * ((x i).2 + c i)
      ring
    calc
      adelicChar F (-(∑ i : Fin m, y i * x i)) *
          (archVecFourierCLM F m g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y i).1) *
            (finAdeleChar F (-(∑ i : Fin m, c i * (y i).2)) *
              (((finAdeleHaar F
                (finiteIdealSubgroup F I : Set _)).toReal : ℂ) ^ m) *
              (vecCosetSetP (traceDualIdeal F I) 0).indicator 1 (fun i ↦ (y i).2))) =
        (((finAdeleHaar F (finiteIdealSubgroup F I : Set _)).toReal : ℂ) ^ m) *
          ((adelicChar F (-(∑ i : Fin m, y i * x i)) *
            finAdeleChar F (-(∑ i : Fin m, c i * (y i).2))) *
            (archVecFourierCLM F m g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (y i).1) *
              (vecCosetSetP (traceDualIdeal F I) 0).indicator 1 (fun i ↦ (y i).2))) := by ring
      _ = _ := by rw [hch]
  rw [integral_congr_ae (Filter.Eventually.of_forall hrew),
    integral_const_mul, adelicVecFourier_pureTensor_eq, harch_inv,
    traceDualIdeal_traceDualIdeal F I]
  have hch0 : finAdeleChar F
      (-(∑ i : Fin m, (0 : Fin m → FiniteAdeleRing (𝓞 F) F) i * ((x i).2 + c i))) = 1 := by
    simp_rw [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, finAdeleChar_zero]
  have hprod1 : (((finAdeleHaar F (finiteIdealSubgroup F I : Set _)).toReal : ℂ) ^ m) *
      (((finAdeleHaar F (finiteIdealSubgroup F (traceDualIdeal F I) : Set _)).toReal : ℂ) ^ m) =
      1 := by
    rw [← mul_pow]
    have h1 : ((finAdeleHaar F (finiteIdealSubgroup F I : Set _)).toReal : ℂ) *
        ((finAdeleHaar F (finiteIdealSubgroup F (traceDualIdeal F I) : Set _)).toReal : ℂ) = 1 := by
      exact_mod_cast finAdeleHaar_mul_traceDualIdeal F I
    rw [h1, one_pow]
  have hind : (Set.univ.pi fun _ : Fin m ↦
      (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
        (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (x i).2 + c i) =
      (vecCosetSetP I c).indicator
        (1 : (Fin m → FiniteAdeleRing (𝓞 F) F) → ℂ) (fun i ↦ (-x i).2) := by
    have hiff : (∀ i : Fin m, (x i).2 + c i ∈ finiteIdealSubgroup F I) ↔
        (fun i ↦ (-x i).2) ∈ vecCosetSetP I c := by
      rw [mem_vecCosetSetP_iff]
      refine forall_congr' fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have heq : (-x i).2 - c i = -((x i).2 + c i) := by
          change -(x i).2 - c i = -((x i).2 + c i)
          abel
        rw [heq]
        exact (finiteIdealSubgroup F I).neg_mem hi
      · have heq : (x i).2 + c i = -(-(x i).2 - c i) := by abel
        rw [heq]
        exact (finiteIdealSubgroup F I).neg_mem hi
    by_cases hx : ∀ i : Fin m, (x i).2 + c i ∈ finiteIdealSubgroup F I
    · rw [Set.indicator_of_mem (fun i _ ↦ hx i), Set.indicator_of_mem (hiff.mp hx),
        Pi.one_apply, Pi.one_apply]
    · have hnot : (fun i ↦ (x i).2 + c i) ∉ Set.univ.pi fun _ : Fin m ↦
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) :=
        fun hmem ↦ hx fun i ↦ hmem i trivial
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (mt hiff.mpr hx)]
  dsimp only [mkAdele_fst, mkAdele_snd]
  rw [hch0, one_mul, hind, AdelicVecSchwartz.pureTensor_apply]
  have hneg_map : (-fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) =
      fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (-x i).1 := by
    funext i
    exact (map_neg (InfiniteAdeleRing.ringEquiv_mixedSpace F) (x i).1).symm
  rw [hneg_map]
  linear_combination g (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (-x i).1) *
    (vecCosetSetP I c).indicator 1 (fun i ↦ (-x i).2) * hprod1

private abbrev euclideanIdealSubmodule (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule ℤ (euclidean.mixedSpace F) :=
  ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap

private def euclideanVecLattice (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule ℤ (EuclideanMixedVec F m) where
  carrier := { z | ∀ i : Fin m, z.ofLp i ∈ euclideanIdealSubmodule I }
  add_mem' ha hb i := (euclideanIdealSubmodule I).add_mem (ha i) (hb i)
  zero_mem' _ := (euclideanIdealSubmodule I).zero_mem
  smul_mem' c _ ha i := (euclideanIdealSubmodule I).smul_mem c (ha i)

private instance instDiscreteTopologyEuclideanVecLattice (m : ℕ)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    DiscreteTopology (euclideanVecLattice m I) := by
  classical
  let L₁ := euclideanIdealSubmodule I
  have : DiscreteTopology L₁ := inferInstance
  obtain ⟨δ, hδ_pos, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L₁)) 0 (Set.mem_singleton 0)
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_iff]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  have hz' : ‖z.1‖ < δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at hz
    exact hz
  ext i
  have hnorm_i : ‖z.1.ofLp i‖ < δ := (PiLp.norm_apply_le z.1 i).trans_lt hz'
  have hmem_i : (⟨z.1.ofLp i, z.2 i⟩ : L₁) ∈ Metric.ball (0 : L₁) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
    exact hnorm_i
  exact congrArg Subtype.val (hball₁ hmem_i)

private instance instIsZLatticeEuclideanVecLattice (m : ℕ)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsZLattice ℝ (euclideanVecLattice m I) where
  span_top := by
    classical
    rw [eq_top_iff]
    intro z _
    let L₁ := euclideanIdealSubmodule I
    have hspan₁ : Submodule.span ℝ (L₁ : Set (euclidean.mixedSpace F)) = ⊤ :=
      IsZLattice.span_top
    have hz_sum : z = ∑ i : Fin m, WithLp.toLp 2 (Pi.single i (z.ofLp i)) := by
      ext i
      simp [WithLp.ofLp_sum]
    rw [hz_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let f_i : euclidean.mixedSpace F →ₗ[ℝ] EuclideanMixedVec F m :=
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
        (LinearMap.single ℝ (fun _ : Fin m ↦ euclidean.mixedSpace F) i)
    have hmem₁ : z.ofLp i ∈ Submodule.span ℝ (L₁ : Set (euclidean.mixedSpace F)) := by
      rw [hspan₁]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem₁
    · intro u hu
      refine Submodule.subset_span ?_
      intro j
      change (Pi.single (M := fun _ : Fin m ↦ euclidean.mixedSpace F) i u) j ∈ L₁
      by_cases hij : j = i
      · subst hij
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hij]
        exact L₁.zero_mem
    · simp
    · intro a b _ _ ha hb
      change f_i (a + b) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      change f_i (r • a) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ r ha

private lemma mem_dual_euclideanVecLattice_iff (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : EuclideanMixedVec F m) :
    y ∈ ZLattice.dual (euclideanVecLattice m I) ↔
      ∀ i : Fin m, y.ofLp i ∈ ZLattice.dual (euclideanIdealSubmodule I) := by
  rw [ZLattice.mem_dual]
  constructor
  · intro hy i
    rw [ZLattice.mem_dual]
    intro u hu
    let z : EuclideanMixedVec F m := WithLp.toLp 2 (Pi.single i u)
    have hz : z ∈ euclideanVecLattice m I := fun j ↦ by
      by_cases hij : j = i
      · subst hij
        simpa [z] using hu
      · simp [z, Pi.single_eq_of_ne hij, (euclideanIdealSubmodule I).zero_mem]
    obtain ⟨n, hn⟩ := hy z hz
    refine ⟨n, ?_⟩
    rw [← hn, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hji
      simp [z, Pi.single_eq_of_ne hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · intro hy z hz
    have hex (i : Fin m) : ∃ n : ℤ, ⟪z.ofLp i, y.ofLp i⟫ = n := by
      rw [real_inner_comm]
      exact (ZLattice.mem_dual.mp (hy i)) (z.ofLp i) (hz i)
    choose n hn using hex
    refine ⟨∑ i : Fin m, n i, ?_⟩
    rw [real_inner_comm, PiLp.inner_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hn i

private def piIdealEquivVecLattice (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Fin m → (I : Set F)) ≃ euclideanVecLattice m I :=
  Equiv.ofBijective
    (fun a ↦ ⟨WithLp.toLp 2 (fun i ↦ (euclidean.toMixed F).symm (mixedEmbedding F (a i).1)),
      fun i ↦ by
        rw [euclideanIdealSubmodule, ZLattice.mem_comap]
        simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearEquiv.apply_symm_apply]
        exact (mem_idealLattice F I).mpr ⟨(a i).1, (a i).2, rfl⟩⟩)
    ⟨fun a₁ a₂ h ↦ funext fun i ↦ Subtype.ext <| mixedEmbedding_injective F <|
        (euclidean.toMixed F).symm.injective (congrArg (fun z : euclideanVecLattice m I ↦
          z.1.ofLp i) h),
      fun ⟨z, hz⟩ ↦ by
        have hex (i : Fin m) : ∃ b : (I : Set F),
            (euclidean.toMixed F).symm (mixedEmbedding F b.1) = z.ofLp i := by
          have hi := hz i
          rw [euclideanIdealSubmodule, ZLattice.mem_comap] at hi
          obtain ⟨q, hq, hzq⟩ := (mem_idealLattice F I).mp hi
          refine ⟨⟨q, hq⟩, ?_⟩
          apply (euclidean.toMixed F).injective
          simpa using hzq
        choose a ha using hex
        refine ⟨a, Subtype.ext ?_⟩
        ext i
        exact ha i⟩

private def piTraceDualEquivDualVecLattice (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Fin m → (traceDualIdeal F I : Set F)) ≃ ZLattice.dual (euclideanVecLattice m I) := by
  classical
  exact Equiv.ofBijective
    (fun y ↦ ⟨WithLp.toLp 2 (fun i ↦
        (euclidean.toMixed F).symm (traceToEuclidean F (mixedEmbedding F (y i).1))),
      (mem_dual_euclideanVecLattice_iff m I _).mpr fun i ↦ by
        rw [← comap_mixedDual F (idealLattice F I), ZLattice.mem_comap]
        simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearEquiv.apply_symm_apply]
        rw [mixedDual_idealLattice (coe_traceDualIdeal F I)]
        exact Submodule.mem_map_of_mem
          ((mem_idealLattice F (traceDualIdeal F I)).mpr ⟨(y i).1, (y i).2, rfl⟩)⟩)
    ⟨fun y₁ y₂ h ↦ funext fun i ↦ Subtype.ext <| mixedEmbedding_injective F <|
        (traceToEuclidean F).injective <| (euclidean.toMixed F).symm.injective <|
          congrArg (fun z : ZLattice.dual (euclideanVecLattice m I) ↦ z.1.ofLp i) h,
      fun ⟨z, hz⟩ ↦ by
        have hz' := (mem_dual_euclideanVecLattice_iff m I z).mp hz
        have hex (i : Fin m) : ∃ b : (traceDualIdeal F I : Set F),
            (euclidean.toMixed F).symm (traceToEuclidean F (mixedEmbedding F b.1)) = z.ofLp i := by
          have hi := hz' i
          rw [← comap_mixedDual F (idealLattice F I), ZLattice.mem_comap,
            mixedDual_idealLattice (coe_traceDualIdeal F I)] at hi
          obtain ⟨u, hu, hzu⟩ := Submodule.mem_map.mp hi
          obtain ⟨q, hq, rfl⟩ := (mem_idealLattice F (traceDualIdeal F I)).mp hu
          refine ⟨⟨q, hq⟩, ?_⟩
          apply (euclidean.toMixed F).injective
          simpa using hzu
        choose y hy using hex
        refine ⟨y, Subtype.ext ?_⟩
        ext i
        exact hy i⟩

private lemma covolume_inv_euclideanVecLattice (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (ZLattice.covolume (euclideanVecLattice m I) : ℂ)⁻¹ =
      (((2 ^ nrComplexPlaces F : ℂ) *
        ((finAdeleHaar F
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ)) ^ m) := by
  classical
  let L₁ := euclideanIdealSubmodule I
  let G₁ : 𝓢(euclidean.mixedSpace F, ℂ) :=
    SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  let Gm : 𝓢(EuclideanMixedVec F m, ℂ) :=
    SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hGm_prod (x : EuclideanMixedVec F m) : Gm x = ∏ i : Fin m, G₁ (x.ofLp i) := by
    simp only [Gm, G₁, SchwartzMap.gaussian_apply]
    rw [← Complex.exp_sum]
    congr 1
    have hnsq : (‖x‖ : ℂ) ^ 2 = ∑ i : Fin m, (‖x.ofLp i‖ : ℂ) ^ 2 := by
      exact_mod_cast PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ euclidean.mixedSpace F) x
    rw [hnsq, Finset.mul_sum]
  have hFGm_prod (y : EuclideanMixedVec F m) : 𝓕 (Gm : _ → ℂ) y =
      ∏ i : Fin m, 𝓕 (G₁ : _ → ℂ) (y.ofLp i) := by
    rw [Real.fourier_eq]
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → euclidean.mixedSpace F)).symm
        volume volume :=
      volumePreserving_ofLp_pi m
    let eLp := MeasurableEquiv.toLp 2 (Fin m → euclidean.mixedSpace F)
    have hmp' : MeasurePreserving eLp volume volume := hmp.symm
    rw [← hmp'.integral_comp eLp.measurableEmbedding]
    have hfn (u : Fin m → euclidean.mixedSpace F) :
        Real.fourierChar (-⟪eLp u, y⟫) • Gm (eLp u) =
          ∏ i : Fin m, (Real.fourierChar (-⟪u i, y.ofLp i⟫) • G₁ (u i)) := by
      have hsmul : ∀ (c : Circle) (z : ℂ), c • z = (c : ℂ) * z := fun _ _ ↦ rfl
      rw [hsmul, hGm_prod, PiLp.inner_apply]
      change (Real.fourierChar (-(∑ i : Fin m, ⟪u i, y.ofLp i⟫)) : ℂ) *
          (∏ i : Fin m, G₁ (u i)) = _
      rw [map_neg_sum_eq_prod (φ := fun r : ℝ ↦ (Real.fourierChar r : ℂ))
          (by rw [AddChar.map_zero_eq_one, Circle.coe_one])
          (fun a b ↦ by rw [AddChar.map_add_eq_mul, Circle.coe_mul])
          (fun i ↦ ⟪u i, y.ofLp i⟫),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    simp_rw [hfn]
    have : ∀ _ : Fin m, SigmaFinite (volume : Measure (euclidean.mixedSpace F)) :=
      fun _ ↦ inferInstance
    rw [integral_fintype_prod_volume_eq_prod (fun i v ↦
      Real.fourierChar (-⟪v, y.ofLp i⟫) • G₁ v)]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.fourier_eq G₁ (y.ofLp i)).symm
  let eL : (Fin m → L₁) ≃ euclideanVecLattice m I :=
    { toFun := fun f ↦ ⟨WithLp.toLp 2 (fun i ↦ (f i).1), fun i ↦ (f i).2⟩
      invFun := fun z i ↦ ⟨z.1.ofLp i, z.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eD : (Fin m → ZLattice.dual L₁) ≃ ZLattice.dual (euclideanVecLattice m I) :=
    { toFun := fun f ↦ ⟨WithLp.toLp 2 (fun i ↦ (f i).1),
        (mem_dual_euclideanVecLattice_iff m I _).mpr fun i ↦ (f i).2⟩
      invFun := fun z i ↦ ⟨z.1.ofLp i, (mem_dual_euclideanVecLattice_iff m I z.1).mp z.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hp1 := SchwartzMap.tsum_eq_tsum_dual_fourier G₁ L₁ 0
  have hpm := SchwartzMap.tsum_eq_tsum_dual_fourier Gm (euclideanVecLattice m I) 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hp1 hpm
  have hsum_L₁ : Summable (fun u : L₁ ↦ ‖G₁ u‖) := by
    simpa using ZLattice.summable_norm_poisson_left L₁ G₁ 0
  have hsum_D₁ : Summable (fun w : ZLattice.dual L₁ ↦ ‖𝓕 (G₁ : _ → ℂ) w‖) := by
    rw [← SchwartzMap.fourier_coe]
    simpa using ZLattice.summable_norm_poisson_left (ZLattice.dual L₁) (𝓕 G₁) 0
  have hlhs_m : (∑' ℓ : euclideanVecLattice m I, Gm ℓ) = (∑' u : L₁, G₁ u) ^ m := by
    rw [← eL.tsum_eq]
    simp_rw [eL, hGm_prod]
    exact tsum_pi_prod_eq_pow hsum_L₁ m
  have hrhs_m : (∑' w : ZLattice.dual (euclideanVecLattice m I), 𝓕 (Gm : _ → ℂ) w) =
      (∑' w : ZLattice.dual L₁, 𝓕 (G₁ : _ → ℂ) w) ^ m := by
    rw [← eD.tsum_eq]
    simp_rw [eD, hFGm_prod]
    exact tsum_pi_prod_eq_pow hsum_D₁ m
  have hG₁_sum_ne : (∑' u : L₁, G₁ u) ≠ 0 := by
    have hre (u : L₁) : (G₁ u).re = Real.exp (-Real.pi * ‖(u : euclidean.mixedSpace F)‖ ^ 2) := by
      simp only [G₁, SchwartzMap.gaussian_apply]
      have harg : -(Real.pi : ℂ) * (‖(u : euclidean.mixedSpace F)‖ : ℂ) ^ 2 =
          ((-Real.pi * ‖(u : euclidean.mixedSpace F)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hsum_re : Summable (fun u : L₁ ↦ (G₁ u).re) :=
      Complex.reCLM.summable hsum_L₁.of_norm
    have hge1 : (1 : ℝ) ≤ (∑' u : L₁, G₁ u).re := by
      rw [Complex.re_tsum hsum_L₁.of_norm]
      have h0 : (1 : ℝ) = (G₁ ((0 : L₁) : euclidean.mixedSpace F)).re := by
        rw [hre 0]
        simp
      rw [h0]
      exact Summable.le_tsum hsum_re 0 fun u _ ↦ by
        rw [hre u]
        exact (Real.exp_pos _).le
    intro h0
    rw [h0, Complex.zero_re] at hge1
    linarith
  have hD₁_sum_ne : (∑' w : ZLattice.dual L₁, 𝓕 (G₁ : _ → ℂ) w) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp1
    exact hG₁_sum_ne hp1
  rw [hlhs_m, hrhs_m, hp1, mul_pow] at hpm
  have hcov_eq : (ZLattice.covolume (euclideanVecLattice m I) : ℂ)⁻¹ =
      ((ZLattice.covolume L₁ : ℂ)⁻¹) ^ m :=
    mul_right_cancel₀ (pow_ne_zero m hD₁_sum_ne) hpm.symm
  have hcov₁ : (ZLattice.covolume L₁ : ℂ)⁻¹ =
      (2 ^ nrComplexPlaces F : ℂ) *
        ((finAdeleHaar F
          (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ) := by
    have h1 : ZLattice.covolume L₁ = ZLattice.covolume (idealLattice F I) :=
      ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed F)
    rw [h1]
    have hC : ((ZLattice.covolume (idealLattice F I))⁻¹ : ℂ) =
        (((2 ^ nrComplexPlaces F : ℝ) *
          (finAdeleHaar F
            (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal) : ℂ) := by
      exact_mod_cast (two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv F I).symm
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using hC
  rw [hcov_eq, hcov₁]

private lemma pureTensor_vec_algebraMap_add {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (q a : Fin m → F) :
    AdelicVecSchwartz.pureTensor g I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
        (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (q i + a i)) =
      (Set.univ.pi fun _ : Fin m ↦ (I : Set F)).indicator
        (fun b ↦ g (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))) a := by
  have hmem : (fun i ↦ (algebraMap F (AdeleRing (𝓞 F) F) (q i + a i)).2) ∈
      vecCosetSetP I (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)) ↔
      a ∈ Set.univ.pi fun _ : Fin m ↦ (I : Set F) := by
    rw [mem_vecCosetSetP_iff, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    rw [AdeleRing.algebraMap_snd_def, ← map_sub, add_sub_cancel_left,
      algebraMap_mem_finiteIdealSubgroup_iff]
  by_cases ha : a ∈ Set.univ.pi fun _ : Fin m ↦ (I : Set F)
  · rw [AdelicVecSchwartz.pureTensor_apply, Set.indicator_of_mem (hmem.mpr ha),
      Set.indicator_of_mem ha, Pi.one_apply, mul_one]
    congr 1
    funext i
    rw [AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      map_add]
  · rw [AdelicVecSchwartz.pureTensor_apply, Set.indicator_of_notMem (mt hmem.mp ha),
      Set.indicator_of_notMem ha, mul_zero]

private def univPiEquiv {α : Type*} (m : ℕ) (S : Set α) :
    (Set.univ.pi fun _ : Fin m ↦ S) ≃ (Fin m → S) where
  toFun a i := ⟨a.1 i, a.2 i trivial⟩
  invFun b := ⟨fun i ↦ (b i).1, fun i _ ↦ (b i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma summable_norm_pureTensor_vec {m : ℕ} (g : 𝓢(Fin m → mixedSpace F, ℂ))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (q : Fin m → F) :
    Summable (fun x : Fin m → F ↦
      ‖AdelicVecSchwartz.pureTensor g I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
        (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))‖) := by
  classical
  rw [← (Equiv.addLeft q).summable_iff]
  change Summable (fun a : Fin m → F ↦
    ‖AdelicVecSchwartz.pureTensor g I
      (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
      (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (q i + a i))‖)
  simp_rw [pureTensor_vec_algebraMap_add]
  have hnorm (a : Fin m → F) :
      ‖(Set.univ.pi fun _ : Fin m ↦ (I : Set F)).indicator
          (fun b ↦ g (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))) a‖ =
        (Set.univ.pi fun _ : Fin m ↦ (I : Set F)).indicator
          (fun b ↦ ‖g (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (b i))‖) a := by
    by_cases ha : a ∈ Set.univ.pi fun _ : Fin m ↦ (I : Set F)
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]
  simp_rw [hnorm]
  rw [← summable_subtype_iff_indicator, ← (univPiEquiv m (I : Set F)).symm.summable_iff,
    ← (piIdealEquivVecLattice m I).symm.summable_iff]
  let gE : 𝓢(EuclideanMixedVec F m, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toMixedVecCLE F m) g
  let vE : EuclideanMixedVec F m :=
    (toMixedVecCLE F m).symm (fun i ↦ mixedEmbedding F (q i))
  have hsumE := ZLattice.summable_norm_poisson_left (euclideanVecLattice m I) gE vE
  refine hsumE.congr fun ℓ ↦ ?_
  change ‖g (toMixedVecCLE F m (vE + ℓ.1))‖ = _
  rw [map_add, (toMixedVecCLE F m).apply_symm_apply]
  congr 2
  funext i
  have hℓ : toMixedVecCLE F m ℓ.1 i =
      mixedEmbedding F (((piIdealEquivVecLattice m I).symm ℓ) i).1 := by
    have h1 := congrArg (fun z : euclideanVecLattice m I ↦ z.1.ofLp i)
      ((piIdealEquivVecLattice m I).apply_symm_apply ℓ)
    change (euclidean.toMixed F).symm
      (mixedEmbedding F (((piIdealEquivVecLattice m I).symm ℓ) i).1) = ℓ.1.ofLp i at h1
    exact ((euclidean.toMixed F).toEquiv.eq_symm_apply).mp h1.symm
  rw [Pi.add_apply, hℓ]
  rfl

/-- Absolute summability of `Φ : AdelicVecSchwartz F m` over $F^m$. -/
theorem summable_norm_adelicVecSchwartz {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    Summable (fun x : Fin m → F ↦
      ‖Φ (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))‖) := by
  obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
  obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
  have hsum : Summable (fun x : Fin m → F ↦ ∑ q ∈ R,
      ‖AdelicVecSchwartz.pureTensor
        (Φ.archSlice (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))) I
        (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
        (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))‖) :=
    summable_sum fun q _ ↦ summable_norm_pureTensor_vec _ I q
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  conv_lhs => rw [hΦ]
  rw [AdelicVecSchwartz.sum_apply]
  exact norm_sum_le R _

/-- Summability of `Φ : AdelicVecSchwartz F m` over $F^m$. -/
theorem summable_adelicVecSchwartz {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    Summable (fun x : Fin m → F ↦
      Φ (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))) :=
  (summable_norm_adelicVecSchwartz Φ).of_norm

/-- **Untwisted Multivariate Global Adelic Poisson Summation Formula**:
`∑' x : Fin m → F, Φ x = ∑' y : Fin m → F, adelicVecFourier Φ y`. -/
theorem adelic_vec_poisson_summation_one {m : ℕ} (Φ : AdelicVecSchwartz F m) :
    (∑' x : Fin m → F, Φ (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))) =
      ∑' y : Fin m → F, adelicVecFourier Φ (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (y i)) := by
  classical
  have hpure (g : 𝓢(Fin m → mixedSpace F, ℂ)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (q : Fin m → F) :
      (∑' x : Fin m → F,
        AdelicVecSchwartz.pureTensor g I
          (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
          (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))) =
        ∑' y : Fin m → F,
          adelicVecFourier (AdelicVecSchwartz.pureTensor g I
            (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)))
            (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (y i)) := by
    let gE : 𝓢(EuclideanMixedVec F m, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toMixedVecCLE F m) g
    let vE : EuclideanMixedVec F m :=
      (toMixedVecCLE F m).symm (fun i ↦ mixedEmbedding F (q i))
    have hlhs : (∑' x : Fin m → F,
        AdelicVecSchwartz.pureTensor g I
          (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
          (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i))) =
        ∑' ℓ : euclideanVecLattice m I, gE (vE + ℓ.1) := by
      rw [← (Equiv.addLeft q).tsum_eq]
      change (∑' a : Fin m → F,
        AdelicVecSchwartz.pureTensor g I
          (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i))
          (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (q i + a i))) = _
      simp_rw [pureTensor_vec_algebraMap_add]
      rw [← tsum_subtype, ← (univPiEquiv m (I : Set F)).symm.tsum_eq,
        ← (piIdealEquivVecLattice m I).tsum_eq]
      refine tsum_congr fun a ↦ ?_
      change g (fun i ↦ mixedEmbedding F (q i) + mixedEmbedding F (a i).1) =
        g (toMixedVecCLE F m (vE + (piIdealEquivVecLattice m I a).1))
      rw [map_add, (toMixedVecCLE F m).apply_symm_apply]
      congr 1
    rw [hlhs, SchwartzMap.tsum_eq_tsum_dual_fourier gE (euclideanVecLattice m I) vE,
      covolume_inv_euclideanVecLattice m I, ← (piTraceDualEquivDualVecLattice m I).tsum_eq,
      ← tsum_mul_left]
    let wOf (z : Fin m → F) : EuclideanMixedVec F m :=
      WithLp.toLp 2 (fun i ↦
        (euclidean.toMixed F).symm (traceToEuclidean F (mixedEmbedding F (z i))))
    symm
    have hrhs_term (y : Fin m → F) :
        adelicVecFourier (AdelicVecSchwartz.pureTensor g I
            (fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)))
            (fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (y i)) =
          (Set.univ.pi fun _ : Fin m ↦ (traceDualIdeal F I : Set F)).indicator
            (fun z ↦
              (((2 ^ nrComplexPlaces F : ℂ) *
                ((finAdeleHaar F
                  (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).toReal : ℂ)) ^ m) *
                (𝓕 (gE : _ → ℂ) (wOf z) *
                  cexp (2 * π * Complex.I * ⟪vE, wOf z⟫))) y := by
      rw [adelicVecFourier_apply, adelicVecFourier_pureTensor_eq]
      have hfst : (fun i : Fin m ↦
          InfiniteAdeleRing.ringEquiv_mixedSpace F
            (algebraMap F (AdeleRing (𝓞 F) F) (y i)).1) =
          fun i ↦ mixedEmbedding F (y i) := by
        funext i
        rw [AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      rw [hfst]
      simp_rw [AdeleRing.algebraMap_snd_def]
      have harch_eq : archVecFourierCLM F m g (fun i ↦ mixedEmbedding F (y i)) =
          (((2 : ℂ) ^ nrComplexPlaces F) ^ m) * 𝓕 (gE : _ → ℂ) (wOf y) := by
        change (((2 : ℂ) ^ nrComplexPlaces F) ^ m) *
          𝓕 (gE : _ → ℂ)
            ((toMixedVecCLE F m).symm (fun i ↦ traceToEuclidean F (mixedEmbedding F (y i)))) = _
        rfl
      rw [harch_eq]
      have hmem : (fun i : Fin m ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (y i)) ∈
          (Set.univ.pi fun _ : Fin m ↦
            (finiteIdealSubgroup F (traceDualIdeal F I) : Set (FiniteAdeleRing (𝓞 F) F))) ↔
          y ∈ Set.univ.pi fun _ : Fin m ↦ (traceDualIdeal F I : Set F) := by
        rw [Set.mem_univ_pi, Set.mem_univ_pi]
        refine forall_congr' fun i ↦ ?_
        exact algebraMap_mem_finiteIdealSubgroup_iff F (y i) (traceDualIdeal F I)
      by_cases hy : y ∈ Set.univ.pi fun _ : Fin m ↦ (traceDualIdeal F I : Set F)
      · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, Pi.one_apply, mul_one]
        have hphase : finAdeleChar F (-(∑ i : Fin m,
              algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) *
                algebraMap F (FiniteAdeleRing (𝓞 F) F) (y i))) =
            cexp (2 * π * Complex.I * ⟪vE, wOf y⟫) := by
          have halg : -(∑ i : Fin m,
              algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) *
                algebraMap F (FiniteAdeleRing (𝓞 F) F) (y i)) =
              algebraMap F (FiniteAdeleRing (𝓞 F) F) (-(∑ i : Fin m, q i * y i)) := by
            rw [map_neg, _root_.map_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ (q i) (y i)).symm
          have htr : -(Algebra.trace ℚ F (-(∑ i : Fin m, q i * y i)) : ℝ) =
              ∑ i : Fin m, (Algebra.trace ℚ F (q i * y i) : ℝ) := by
            rw [map_neg, Rat.cast_neg, neg_neg, _root_.map_sum, Rat.cast_sum]
          have hin : ⟪vE, wOf y⟫ = ∑ i : Fin m, (Algebra.trace ℚ F (q i * y i) : ℝ) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mixedInner_toMixed]
            have hv_i : euclidean.toMixed F (vE.ofLp i) = mixedEmbedding F (q i) :=
              congrFun ((toMixedVecCLE F m).apply_symm_apply (fun j ↦ mixedEmbedding F (q j))) i
            have hw_i : euclidean.toMixed F ((wOf y).ofLp i) =
                traceToEuclidean F (mixedEmbedding F (y i)) :=
              (euclidean.toMixed F).apply_symm_apply _
            rw [hv_i, hw_i, ← mixedInner_mixedEmbedding_traceToEuclidean]
          rw [halg, finAdeleChar_algebraMap, htr, Real.fourierChar_apply, hin]
          congr 1
          push_cast
          ring
        rw [hphase, mul_pow]
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy,
          mul_zero, mul_zero]
    simp_rw [hrhs_term]
    rw [← tsum_subtype, ← (univPiEquiv m (traceDualIdeal F I : Set F)).symm.tsum_eq]
    rfl
  obtain ⟨I, J, h⟩ := Φ.exists_hasLevel
  obtain ⟨R, -, -, -, hΦ⟩ := Φ.exists_finite_coset_decomp h
  rw [hΦ, adelicVecFourier_sum]
  simp_rw [AdelicVecSchwartz.sum_apply]
  rw [Summable.tsum_finsetSum fun q _ ↦ summable_adelicVecSchwartz _,
    Summable.tsum_finsetSum fun q _ ↦ summable_adelicVecSchwartz _]
  exact Finset.sum_congr rfl fun q _ ↦ hpure _ I q

end VecFourierAndPoisson

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
