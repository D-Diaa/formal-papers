/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledUniqueness
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Orthogonal Rotational Symmetry of Coupled Parabolic–ODE Solutions

This module proves preservation of $\mathrm{O}(d)$ rotational symmetry for coupled parabolic–ODE
Cauchy problems: when the coupled system `(U, A, B)` is `O(d)`-equivariant and the initial profile
`u₀` is `O(d)`-invariant, every regular solution `(u, y)` on `[0, T)` admits a pointwise
`O(d)`-invariant almost-everywhere representative at every `t ∈ [0, T)`.

## Main declarations

- `TauCeti.PDE.regular_parabolicODE_solution_rotational_symmetry_proof`: existence of a pointwise
  `O(d)`-invariant almost-everywhere representative of `u t` for every `t ∈ [0, T)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma measurePreserving_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume volume :=
  R.measurePreserving

private lemma japaneseBracket_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    japaneseBracket (R v) = japaneseBracket v := by
  rw [japaneseBracket_apply, japaneseBracket_apply, R.norm_map]

private lemma memWeightedSpaceL_comp_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedSpaceL γ f) :
    MemWeightedSpaceL γ (f ∘ R) := by
  have hmp := measurePreserving_orth R
  have hemb : MeasurableEmbedding (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    R.toHomeomorph.measurableEmbedding
  refine ⟨?_, hf.2.comp_measurePreserving hmp⟩
  have h1 : Integrable ((fun v ↦ japaneseBracket v ^ γ * f v) ∘ R) volume :=
    (hmp.integrable_comp_emb hemb).mpr hf.1
  refine h1.congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [japaneseBracket_orth]

private lemma weightedSpaceLENorm_comp_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWeightedSpaceL γ f) :
    weightedSpaceLENorm γ (f ∘ R) = weightedSpaceLENorm γ f := by
  have hmp := measurePreserving_orth R
  rw [weightedSpaceLENorm_apply, weightedSpaceLENorm_apply]
  have h1 : eLpNorm (fun v ↦ japaneseBracket v ^ γ * (f ∘ R) v) 1 volume =
      eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume := by
    have heq : (fun v ↦ japaneseBracket v ^ γ * (f ∘ R) v) =
        (fun v ↦ japaneseBracket v ^ γ * f v) ∘ R :=
      funext fun v ↦ by dsimp only [Function.comp_apply]; rw [japaneseBracket_orth]
    rw [heq]
    exact eLpNorm_comp_measurePreserving hf.1.aestronglyMeasurable hmp
  have h2 : eLpNorm (f ∘ R) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hf.2.aestronglyMeasurable hmp
  rw [h1, h2]

private lemma memWholeSpaceSobolevH1_and_grad_comp_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWholeSpaceSobolevH1 f) :
    MemWholeSpaceSobolevH1 (f ∘ R) ∧
      wholeSpaceWeakGradient (f ∘ R) =ᵐ[volume]
        fun v ↦ R.symm (wholeSpaceWeakGradient f (R v)) := by
  obtain ⟨w, hw_val, hw_grad⟩ := hf.exists_w1p
  let g := R.toAffineIsometryEquiv
  have hUV : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      g ⁻¹' (⊤ : Opens (EuclideanSpace ℝ (Fin d))) := by simp
  let wR := TauCeti.W1p.compAffineIsometryEquivL g hUV w
  have hmp : MeasurePreserving (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := measurePreserving_orth R
  have hval_ae : (TauCeti.W1p.value wR : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f ∘ R := by
    have h1 : (TauCeti.W1p.value wR : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict univ]
        fun x ↦ TauCeti.W1p.value w (g x) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae g hUV w
    rw [Measure.restrict_univ] at h1
    exact h1.trans (hmp.quasiMeasurePreserving.ae_eq_comp hw_val)
  have hH1 : MemWholeSpaceSobolevH1 (f ∘ R) :=
    (memWholeSpaceSobolevH1_w1p_value wR).congr_ae hval_ae
  have hgrad_ae : wholeSpaceWeakGradient (f ∘ R) =ᵐ[volume]
      fun v ↦ R.symm (wholeSpaceWeakGradient f (R v)) := by
    have h1 : wholeSpaceWeakGradient (f ∘ R) =ᵐ[volume]
        wholeSpaceWeakGradient (TauCeti.W1p.value wR) :=
      (wholeSpaceWeakGradient_congr_ae hval_ae).symm
    have h2 : wholeSpaceWeakGradient (TauCeti.W1p.value wR) =ᵐ[volume] TauCeti.W1p.gradient wR :=
      wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (TauCeti.W1p.hasWeakFDerivOn wR)
    have h3 : (TauCeti.W1p.gradient wR :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict univ]
        fun x ↦ g.linearIsometryEquiv.symm (TauCeti.W1p.gradient w (g x)) :=
      TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g hUV w
    rw [Measure.restrict_univ] at h3
    have h4 : (fun v ↦ g.linearIsometryEquiv.symm (TauCeti.W1p.gradient w (g v))) =ᵐ[volume]
        fun v ↦ R.symm (wholeSpaceWeakGradient f (R v)) :=
      (hmp.quasiMeasurePreserving.ae_eq_comp hw_grad).mono fun v hv ↦ by
        exact congrArg R.symm hv
    exact (h1.trans h2).trans (h3.trans h4)
  exact ⟨hH1, hgrad_ae⟩

private lemma parabolicInitialSpaceENorm_comp_orth {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemParabolicInitialSpace f) :
    parabolicInitialSpaceENorm (f ∘ R) = parabolicInitialSpaceENorm f := by
  classical
  obtain ⟨hH1, hgrad⟩ := memWholeSpaceSobolevH1_and_grad_comp_orth R hf.2
  rw [parabolicInitialSpaceENorm_def, parabolicInitialSpaceENorm_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hH1 h,
    ite_eq_left_iff.mpr fun h ↦ absurd hf.2 h,
    weightedSpaceLENorm_comp_orth R hf.1]
  congr 1
  have hmp := measurePreserving_orth R
  have hg_asm : AEStronglyMeasurable (fun v ↦ wholeSpaceWeakGradient f (R v)) volume :=
    hf.2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable.comp_measurePreserving hmp
  calc eLpNorm (wholeSpaceWeakGradient (f ∘ R)) 2 volume
      = eLpNorm (fun v ↦ R.symm (wholeSpaceWeakGradient f (R v))) 2 volume :=
        eLpNorm_congr_ae hgrad
    _ = eLpNorm (fun v ↦ wholeSpaceWeakGradient f (R v)) 2 volume :=
        le_antisymm
          (eLpNorm_mono_ae (R.symm.continuous.comp_aestronglyMeasurable hg_asm)
            (Eventually.of_forall fun v ↦ (R.symm.norm_map _).le))
          (eLpNorm_mono_ae hg_asm
            (Eventually.of_forall fun v ↦ (R.symm.norm_map _).ge))
    _ = eLpNorm (wholeSpaceWeakGradient f) 2 volume :=
        eLpNorm_comp_measurePreserving hf.2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable hmp

private lemma gradient_comp_orth_symm {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ v) :
    gradient (fun w ↦ φ (R.symm w)) (R v) = R (gradient φ v) := by
  have hcomp : HasFDerivAt (fun w ↦ φ (R.symm w))
      ((fderiv ℝ φ v).comp R.symm.toContinuousLinearMap) (R v) := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ v) (R.symm (R v)) := by
      simpa using hφ.hasFDerivAt
    exact h1.comp (R v) R.symm.toContinuousLinearMap.hasFDerivAt
  have hgrad : HasGradientAt (fun w ↦ φ (R.symm w)) (R (gradient φ v)) (R v) := by
    change HasFDerivAt (fun w ↦ φ (R.symm w))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (R (gradient φ v))) (R v)
    convert hcomp using 1
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
    have hdual : inner ℝ (R (gradient φ v)) h = inner ℝ (gradient φ v) (R.symm h) := by
      calc inner ℝ (R (gradient φ v)) h
          = inner ℝ (R (gradient φ v)) (R (R.symm h)) := by rw [R.apply_symm_apply]
        _ = inner ℝ (gradient φ v) (R.symm h) := R.inner_map_map _ _
    rw [hdual, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      ← HasFDerivAt.fderiv hφ.hasGradientAt]
    rfl
  exact hgrad.gradient

private lemma isWeakParabolicDivSolutionOn_comp_orth {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hsym : IsRotationallySymmetricParabolicODE U A B)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hyU : ∀ t ∈ Ioo 0 T, y t ∈ U)
    (hweak : IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) u) :
    IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) (fun t v ↦ u t (R v)) := by
  have hmp := measurePreserving_orth R
  have hemb : MeasurableEmbedding (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    R.toHomeomorph.measurableEmbedding
  refine ⟨fun t ht ↦ (memWholeSpaceSobolevH1_and_grad_comp_orth R (hweak.1 t ht)).1,
    fun ψ hψ ↦ ?_⟩
  let e : ℝ × EuclideanSpace ℝ (Fin d) ≃ₜ ℝ × EuclideanSpace ℝ (Fin d) :=
    Homeomorph.prodCongr (Homeomorph.refl ℝ) R.symm.toHomeomorph
  let ψ' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ψ (p.1, R.symm p.2)
  have hψ'_test : IsSpacetimeTestFunctionOn T ψ' := by
    refine ⟨hψ.1.comp (contDiff_fst.prodMk
      (R.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)), ?_, ?_⟩
    · have hsupp : tsupport ψ' = e ⁻¹' tsupport ψ := by
        have hcomp : ψ' = ψ ∘ e := rfl
        rw [hcomp, tsupport, tsupport, Function.support_comp_eq_preimage, e.preimage_closure]
      rw [HasCompactSupport, hsupp]
      exact e.isCompact_preimage.mpr hψ.2.1
    · intro p hp
      have hsupp : tsupport ψ' = e ⁻¹' tsupport ψ := by
        have hcomp : ψ' = ψ ∘ e := rfl
        rw [hcomp, tsupport, tsupport, Function.support_comp_eq_preimage, e.preimage_closure]
      rw [hsupp] at hp
      exact ⟨(hψ.2.2 hp).1, trivial⟩
  obtain ⟨hint₁, hint₂, hid⟩ := hweak.2 ψ' hψ'_test
  have heq₁ : EqOn (fun t ↦ ∫ v, u t (R v) * deriv (fun s ↦ ψ (s, v)) t)
      (fun t ↦ ∫ w, u t w * deriv (fun s ↦ ψ' (s, w)) t) (Ioo 0 T) := fun t _ ↦ by
    dsimp only
    have hstep : (fun v ↦ u t (R v) * deriv (fun s ↦ ψ (s, v)) t) =
        fun v ↦ (fun w ↦ u t w * deriv (fun s ↦ ψ' (s, w)) t) (R v) := funext fun v ↦ by
      simp [ψ', R.symm_apply_apply]
    rw [hstep]
    exact hmp.integral_comp hemb (fun w ↦ u t w * deriv (fun s ↦ ψ' (s, w)) t)
  have heq₂ : EqOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (fun x ↦ u t (R x)) v)))
      (fun t ↦ ∫ w, inner ℝ (gradient (fun x ↦ ψ' (t, x)) w)
        ((A (y t) w).toEuclideanLin (wholeSpaceWeakGradient (u t) w))) (Ioo 0 T) := fun t ht ↦ by
    dsimp only
    have hgrad_ae := (memWholeSpaceSobolevH1_and_grad_comp_orth R (hweak.1 t ht)).2
    have hψ_diff : ∀ v, DifferentiableAt ℝ (fun x ↦ ψ (t, x)) v := fun v ↦
      (hψ.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) v
    have hcongr : (∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (fun x ↦ u t (R x)) v))) =
        ∫ v, inner ℝ (gradient (fun x ↦ ψ' (t, x)) (R v))
          ((A (y t) (R v)).toEuclideanLin (wholeSpaceWeakGradient (u t) (R v))) := by
      refine integral_congr_ae (hgrad_ae.mono fun v hv ↦ ?_)
      dsimp only
      have hv' : wholeSpaceWeakGradient (fun x ↦ u t (R x)) v =
          R.symm (wholeSpaceWeakGradient (u t) (R v)) := hv
      rw [← hsym.1 (y t) (hyU t ht) R v (gradient (fun w ↦ ψ (t, w)) v)
        (wholeSpaceWeakGradient (fun x ↦ u t (R x)) v)]
      rw [hv', R.apply_symm_apply, ← gradient_comp_orth_symm R (hψ_diff v)]
    rw [hcongr]
    exact hmp.integral_comp hemb
      (fun w ↦ inner ℝ (gradient (fun x ↦ ψ' (t, x)) w)
        ((A (y t) w).toEuclideanLin (wholeSpaceWeakGradient (u t) w)))
  refine ⟨hint₁.congr_fun heq₁.symm measurableSet_Ioo,
    hint₂.congr_fun heq₂.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq₁,
    setIntegral_congr_fun measurableSet_Ioo heq₂]
  exact hid

private lemma isRegularParabolicODESolutionOn_comp_orth {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsym : IsRotationallySymmetricParabolicODE U A B)
    (hu₀_sym : IsRotationallyInvariantProfile u₀)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T (fun t v ↦ u t (R v)) y := by
  have hmp := measurePreserving_orth R
  refine ⟨hsol.1, hsol.2.1, ?_, hsol.2.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext v; dsimp only; rw [hsol.2.2.1, hu₀_sym R v]
  · intro t ht
    rw [hsol.2.2.2.2.2.2.1 t ht]
    exact (hsym.2 R (u t) (hsol.2.2.2.2.2.2.2.1 t ht).1.1
      (y t) (hsol.2.2.2.1 t ⟨ht.1.le, ht.2⟩)).symm
  · intro t ht
    obtain ⟨hX, hnn⟩ := hsol.2.2.2.2.2.2.2.1 t ht
    refine ⟨⟨memWeightedSpaceL_comp_orth R hX.1,
      (memWholeSpaceSobolevH1_and_grad_comp_orth R hX.2).1⟩, ?_⟩
    exact hmp.quasiMeasurePreserving.ae hnn
  · intro t₀ ht₀
    refine (hsol.2.2.2.2.2.2.2.2.1 t₀ ht₀).congr' ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hmem : MemParabolicInitialSpace (u t - u t₀) :=
      (hsol.2.2.2.2.2.2.2.1 t ht).1.sub (hsol.2.2.2.2.2.2.2.1 t₀ ht₀).1
    exact (parabolicInitialSpaceENorm_comp_orth R hmem).symm
  · refine hsol.2.2.2.2.2.2.2.2.2.1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hsol.1] with t ht
    have hmem : MemWeightedSpaceL 1 (u t - u₀) :=
      (hsol.2.2.2.2.2.2.2.1 t ht).1.1.sub hinit.1.1
    have hsub : (fun v ↦ u t (R v)) - u₀ = (u t - u₀) ∘ R :=
      funext fun v ↦ by simp [hu₀_sym R v]
    rw [hsub]
    exact (weightedSpaceLENorm_comp_orth R hmem).symm
  · exact isWeakParabolicDivSolutionOn_comp_orth hsym R
      (fun t ht ↦ hsol.2.2.2.1 t ⟨ht.1.le, ht.2⟩) hsol.2.2.2.2.2.2.2.2.2.2

private lemma exists_orth_invariant_ae_rep {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    (hinv : ∀ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (f ∘ R) =ᵐ[volume] f) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      IsRotationallyInvariantProfile w ∧ f =ᵐ[volume] w := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦
    ⨍ y in Metric.closedBall x (δ k), f y ∂volume
  have hg_inv : ∀ k (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) x,
      g k (R x) = g k x := fun k R x ↦ by
    have hmp := measurePreserving_orth R
    have hemb : MeasurableEmbedding (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
      R.toHomeomorph.measurableEmbedding
    have hpre : R ⁻¹' Metric.closedBall (R x) (δ k) = Metric.closedBall x (δ k) := by
      ext z
      simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← map_sub, R.norm_map]
    have hvol : volume (Metric.closedBall (R x) (δ k)) = volume (Metric.closedBall x (δ k)) := by
      rw [← hpre, hmp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    have hint : (∫ y in Metric.closedBall (R x) (δ k), f y) =
        ∫ z in Metric.closedBall x (δ k), f z := by
      rw [← hmp.setIntegral_preimage_emb hemb f (Metric.closedBall (R x) (δ k)), hpre]
      exact setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet
        ((hinv R).mono fun z hz _ ↦ hz)
    simp only [g, setAverage_eq, Measure.real, hvol, hint]
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos one_pos (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ_pos)
  have hae_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hloc 1] with x hx
    exact hx (fun _ ↦ x) δ hδ_lim
      (Eventually.of_forall fun k ↦ Metric.mem_closedBall_self (by simpa using (hδ_pos k).le))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Filter.limUnder atTop (fun k ↦ g k x)
  refine ⟨w, fun R x ↦ ?_, hae_lim.mono fun x hx ↦ hx.limUnder_eq.symm⟩
  change Filter.limUnder atTop (fun k ↦ g k (R x)) = Filter.limUnder atTop (fun k ↦ g k x)
  exact congrArg (Filter.limUnder atTop) (funext fun k ↦ hg_inv k R x)

/-- Preservation of `O(d)` rotational symmetry along regular coupled parabolic–ODE solutions
(Part 3 of `coupled_parabolicODE_cauchy_wellPosedness`). -/
theorem regular_parabolicODE_solution_rotational_symmetry_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsym : IsRotationallySymmetricParabolicODE U A B)
    (hu₀_sym : IsRotationallyInvariantProfile u₀)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      IsRotationallyInvariantProfile w ∧ u t =ᵐ[volume] w := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact ⟨u₀, hu₀_sym, by rw [hsol.2.2.1]⟩
  · have ht_oo : t ∈ Ioo 0 T := ⟨ht_pos, ht.2⟩
    have hinv : ∀ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (u t ∘ R) =ᵐ[volume] u t := fun R ↦ by
      have hsolR := isRegularParabolicODESolutionOn_comp_orth hinit hsym hu₀_sym R hsol
      exact (regular_parabolicODE_solution_unique_proof hsys hinit hsol.1 hsolR hsol).2 t ht_oo
    exact exists_orth_invariant_ae_rep (hsol.2.2.2.2.2.2.2.1 t ht_oo).1.1.2 hinv

end TauCeti.PDE
