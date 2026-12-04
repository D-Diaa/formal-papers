/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LocalSpectral.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum
public import TauCeti.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Banach Transpose Duality, Similarity Invariance, and Dual Spectral Rigidity

This module develops Banach-transpose duality, continuous linear similarity invariance, affine
spectral mapping laws, and dual spectral rigidity for local spectral theory in Lean with standard
Lean axioms, following Laursen and Neumann (*An Introduction to Local Spectral Theory*, 2000,
Section 2.5 and Chapter 3).

## Main declarations

* `PaperLib.ContinuousLinearMap.apply_eq_zero_of_mem_glocalSubspace_disjoint`,
  `PaperLib.ContinuousLinearMap.glocalSubspace_precomp_le_orthogonalBilin`: **Laursen--Neumann
  Proposition 2.5.1** — for any disjoint closed subsets $F_1, F_2 \subseteq \mathbb{C}$ (possibly
  unbounded and without assuming SVEP), every $x \in \mathcal{X}_T(F_2)$ and every
  $\varphi \in \mathcal{X}_{T^*}(F_1)$ satisfy $\varphi(x) = 0$.
* `PaperLib.ContinuousLinearEquiv.localResolventSet_conj`,
  `PaperLib.ContinuousLinearEquiv.localSpectrum_conj`,
  `PaperLib.ContinuousLinearEquiv.hasSVEP_conj_iff`,
  `PaperLib.ContinuousLinearEquiv.spectralSubspace_conj`,
  `PaperLib.ContinuousLinearEquiv.glocalSubspace_conj`,
  `PaperLib.ContinuousLinearEquiv.hasDunfordPropertyC_conj_iff`,
  `PaperLib.ContinuousLinearEquiv.localSpectralRadius_conj`: full similarity invariance under any
  continuous linear equivalence $e : X \simeq_L Y$ via `e.conjContinuousAlgEquiv`.
* `PaperLib.ContinuousLinearMap.localResolventSet_smul_add_smul`,
  `PaperLib.ContinuousLinearMap.localSpectrum_smul_add_smul`,
  `PaperLib.ContinuousLinearMap.hasSVEP_smul_add_smul_iff`,
  `PaperLib.ContinuousLinearMap.hasDunfordPropertyC_smul_add_smul_iff`,
  `PaperLib.ContinuousLinearMap.localSpectralRadius_smul`,
  `PaperLib.ContinuousLinearMap.localSpectralRadius_neg_op`: affine transformation
  $c \cdot T + d \cdot I$ ($c \ne 0$) and negation invariance.
* `PaperLib.ContinuousLinearMap.injective_precomp_sub_smul_of_dense_glocalSubspace`,
  `PaperLib.ContinuousLinearMap.hasSVEP_precomp_of_dense_glocalSubspace`,
  `PaperLib.ContinuousLinearMap.spectralSubspace_precomp_eq_bot_of_ssubset`,
  `PaperLib.ContinuousLinearMap.hasDunfordPropertyC_precomp_of_dense_glocalSubspace`,
  `PaperLib.ContinuousLinearMap.localSpectrum_precomp_eq_spectrum`,
  `PaperLib.ContinuousLinearMap.localSpectralRadius_precomp_eq_spectralRadius`: dual spectral
  rigidity for $T^*$ when $\sigma(T)$ is non-singleton and $\mathcal{X}_T(\overline{W})$ is
  dense for every nonempty relatively open $W \subseteq \sigma(T)$.

## References

* Kjeld B. Laursen and Michael M. Neumann, *An Introduction to Local Spectral Theory*,
  London Mathematical Society Monographs, New Series, Vol. 20, Oxford University Press, 2000.
  DOI: `10.1093/oso/9780198523819.001.0001`.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace _root_.ContinuousLinearMap
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Disjoint Glocal Annihilator Duality (Laursen--Neumann Proposition 2.5.1) -/

namespace PaperLib.ContinuousLinearMap

section Duality

private lemma precomp_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (z : ℂ) :
    (precomp ℂ (T - z • (1 : E →L[ℂ] E)) : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) =
      precomp ℂ T - z • (1 : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) := by
  ext φ x
  simp only [precomp_apply, comp_apply, sub_apply, _root_.smul_apply, one_apply_eq_self,
    map_sub, map_smul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma mem_resolventSet_precomp_of_mem {T : X →L[ℂ] X} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    z ∈ resolventSet ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  have hz_not : z ∉ spectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
    rw [spectrum_precomp]
    exact spectrum.notMem_iff.mpr hz
  exact spectrum.notMem_iff.mp hz_not

private lemma precomp_resolvent_apply (T : X →L[ℂ] X) {z : ℂ} (hz : z ∈ resolventSet ℂ T)
    (φ : StrongDual ℂ X) (x : X) :
    resolvent (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) z φ x =
      φ (resolvent T z x) := by
  let Tstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
  have hz_dual : z ∈ resolventSet ℂ Tstar := mem_resolventSet_precomp_of_mem hz
  set y := resolvent T z x
  have hy : (algebraMap ℂ (X →L[ℂ] X) z - T) y = x := apply_ringInverse_apply hz x
  have hdual_eq : ((algebraMap ℂ (StrongDual ℂ X →L[ℂ] StrongDual ℂ X) z - Tstar) :
      StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (resolvent Tstar z φ) = φ :=
    apply_ringInverse_apply hz_dual φ
  have heval := DFunLike.congr_fun hdual_eq y
  rw [sub_apply, sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self,
    _root_.smul_apply, precomp_apply, comp_apply] at heval
  have hφy : z • (resolvent Tstar z φ y) - resolvent Tstar z φ (T y) =
      resolvent Tstar z φ ((algebraMap ℂ (X →L[ℂ] X) z - T) y) := by
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, _root_.smul_apply, one_apply_eq_self,
      map_sub, map_smul]
  rw [hφy, hy] at heval
  exact heval

/-- **Disjoint glocal annihilator duality** (Laursen--Neumann): let $F_1, F_2 \subseteq \mathbb{C}$
be closed and disjoint. Then for every $x \in \mathcal{X}_T(F_2)$ and every
$\varphi \in \mathcal{X}_{T^*}(F_1)$ (where $T^* = \mathrm{precomp}\, \mathbb{C}\, T$), one has
$\varphi(x) = 0$. Neither SVEP nor boundedness of $F_1, F_2$ is required. -/
theorem apply_eq_zero_of_mem_glocalSubspace_disjoint (T : X →L[ℂ] X) {F₁ F₂ : Set ℂ}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂)
    {x : X} (hx : x ∈ glocalSubspace T F₂)
    {φ : StrongDual ℂ X}
    (hφ : φ ∈ glocalSubspace (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) F₁) :
    φ x = 0 := by
  obtain ⟨f, hf, hsol_f⟩ := mem_glocalSubspace_iff.mp hx
  obtain ⟨g, hg, hsol_g⟩ := mem_glocalSubspace_iff.mp hφ
  let Tstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
  have hcover : ∀ z : ℂ, z ∈ F₂ᶜ ∨ z ∈ F₁ᶜ := fun z ↦ by
    by_cases hz₂ : z ∈ F₂
    · exact Or.inr (disjoint_left.mp hdisj.symm hz₂)
    · exact Or.inl hz₂
  have hoverlap : ∀ z ∈ F₂ᶜ ∩ F₁ᶜ, φ (f z) = g z x := by
    rintro z ⟨hz₂, hz₁⟩
    calc φ (f z) = ((Tstar - z • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) (g z)) (f z) := by
          rw [hsol_g z hz₁]
      _ = (precomp ℂ (T - z • (1 : X →L[ℂ] X)) (g z)) (f z) := by rw [precomp_sub_smul]
      _ = g z ((T - z • (1 : X →L[ℂ] X)) (f z)) := rfl
      _ = g z x := by rw [hsol_f z hz₂]
  let h : ℂ → ℂ := fun z ↦ by
    classical
    exact if z ∈ F₂ᶜ then φ (f z) else g z x
  have hh_eq_f : ∀ z ∈ F₂ᶜ, h z = φ (f z) := fun z hz ↦ by
    classical simp only [h, hz, ↓reduceIte]
  have hh_eq_g : ∀ z ∈ F₁ᶜ, h z = g z x := fun z hz₁ ↦ by
    classical
    by_cases hz₂ : z ∈ F₂ᶜ
    · simp only [h, hz₂, ↓reduceIte, hoverlap z ⟨hz₂, hz₁⟩]
    · simp only [h, hz₂, ↓reduceIte]
  have h_entire : Differentiable ℂ h := by
    intro z
    rcases hcover z with hz₂ | hz₁
    · have hdiff : DifferentiableOn ℂ (fun w ↦ φ (f w)) F₂ᶜ :=
        φ.differentiable.comp_differentiableOn hf
      exact (hdiff.congr hh_eq_f).differentiableAt (hF₂.isOpen_compl.mem_nhds hz₂)
    · have heval : Differentiable ℂ (fun ψ : StrongDual ℂ X ↦ ψ x) :=
        (_root_.ContinuousLinearMap.apply ℂ ℂ x).differentiable
      have hdiff : DifferentiableOn ℂ (fun w ↦ g w x) F₁ᶜ :=
        heval.comp_differentiableOn hg
      exact (hdiff.congr hh_eq_g).differentiableAt (hF₁.isOpen_compl.mem_nhds hz₁)
  have hh_res : ∀ z ∈ resolventSet ℂ T, h z = -φ (resolvent T z x) := by
    intro z hz
    rcases hcover z with hz₂ | hz₁
    · rw [hh_eq_f z hz₂, eq_neg_resolvent_apply_of_sub_smul_eq hz (hsol_f z hz₂), map_neg]
    · have hz_dual : z ∈ resolventSet ℂ Tstar := mem_resolventSet_precomp_of_mem hz
      have hgz := eq_neg_resolvent_apply_of_sub_smul_eq hz_dual (hsol_g z hz₁)
      rw [hh_eq_g z hz₁, hgz, neg_apply, precomp_resolvent_apply T hz φ x]
  have hh_tendsto : Tendsto h (Filter.cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hR : Tendsto (fun z : ℂ ↦ -φ (resolvent T z x)) (Bornology.cobounded ℂ) (𝓝 0) := by
      have h1 := ((_root_.ContinuousLinearMap.apply ℂ X x).continuous.tendsto 0).comp
        (spectrum.resolvent_tendsto_cobounded T (𝕜 := ℂ))
      simpa using (φ.continuous.tendsto 0 |>.comp h1).neg
    refine hR.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖T‖] with z hz
    have hz_res : z ∈ resolventSet ℂ T :=
      spectrum.mem_resolventSet_of_spectralRadius_lt
        ((spectralRadius_le_nnNorm (𝕜 := ℂ) T).trans_lt (ENNReal.coe_lt_coe.mpr hz))
    exact (hh_res z hz_res).symm
  let zseq : ℕ → ℂ := fun n ↦ ((‖T‖ + (n : ℝ) + 1 : ℝ) : ℂ)
  have hzseq_gt : ∀ n : ℕ, ‖T‖ < ‖zseq n‖ := fun n ↦ by
    have hpos : 0 < ‖T‖ + (n : ℝ) + 1 := by positivity
    simp only [zseq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    linarith
  have hzseq_ne : ∀ n : ℕ, zseq n ≠ 0 := fun n h0 ↦ by
    have := hzseq_gt n
    rw [h0, norm_zero] at this
    linarith [norm_nonneg T]
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (zseq n)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (fun n ↦ ?_) ?_
    · have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ‖T‖ + (n : ℝ) + 1 := by positivity
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos2.le]
      exact inv_anti₀ hpos1 (by linarith [norm_nonneg T])
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_one_sub_tendsto : Tendsto (fun n : ℕ ↦ Ring.inverse (1 - (zseq n)⁻¹ • T) x)
      atTop (𝓝 x) := by
    have hcont_at : ContinuousAt (fun w : ℂ ↦ Ring.inverse (1 - w • T) x) 0 := by
      have hp0 := (_root_.ContinuousLinearMap.apply ℂ X x).comp_hasFPowerSeriesOnBall
        (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ T)
      exact hp0.analyticAt.continuousAt
    have hcomp := hcont_at.tendsto.comp hinv_tendsto
    simpa only [zero_smul, sub_zero, Ring.inverse_one, one_apply_eq_self,
      Function.comp_def] using hcomp
  have hφ_seq : ∀ n : ℕ, φ (Ring.inverse (1 - (zseq n)⁻¹ • T) x) = 0 := by
    intro n
    have hgt := hzseq_gt n
    have hz_res : zseq n ∈ resolventSet ℂ T :=
      spectrum.mem_resolventSet_of_spectralRadius_lt
        ((spectralRadius_le_nnNorm (𝕜 := ℂ) T).trans_lt (ENNReal.coe_lt_coe.mpr hgt))
    have hnorm_lt : ‖(zseq n)⁻¹ • T‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (inv_mul_lt_iff₀ ((norm_nonneg T).trans_lt hgt)).mpr (by simpa using hgt)
    have hu : IsUnit (1 - (zseq n)⁻¹ • T) := isUnit_one_sub_of_norm_lt_one hnorm_lt
    have hres_id : zseq n • resolvent T (zseq n) x = Ring.inverse (1 - (zseq n)⁻¹ • T) x := by
      calc zseq n • resolvent T (zseq n) x
          = Ring.inverse (1 - (zseq n)⁻¹ • T)
              ((1 - (zseq n)⁻¹ • T) (zseq n • resolvent T (zseq n) x)) :=
            (ringInverse_apply_apply hu _).symm
        _ = Ring.inverse (1 - (zseq n)⁻¹ • T) x := by
            congr 1
            have hsub := sub_smul_neg_resolvent_apply T x hz_res
            rw [map_neg, sub_apply, smul_apply, one_apply_eq_self, neg_sub] at hsub
            rw [sub_apply, one_apply_eq_self, smul_apply, map_smul, inv_smul_smul₀ (hzseq_ne n)]
            exact hsub
    rw [← hres_id, map_smul, smul_eq_mul]
    have hhz := hh_res (zseq n) hz_res
    have hhz0 : h (zseq n) = 0 :=
      congrFun (h_entire.eq_const_of_tendsto_cocompact hh_tendsto) (zseq n)
    rw [hhz0] at hhz
    have hφ0 : φ (resolvent T (zseq n) x) = 0 := neg_eq_zero.mp hhz.symm
    rw [hφ0, mul_zero]
  have hlim_zero : Tendsto (fun n : ℕ ↦ φ (Ring.inverse (1 - (zseq n)⁻¹ • T) x))
      atTop (𝓝 0) := by
    simp only [hφ_seq, tendsto_const_nhds]
  have hlim_φx : Tendsto (fun n : ℕ ↦ φ (Ring.inverse (1 - (zseq n)⁻¹ • T) x))
      atTop (𝓝 (φ x)) :=
    (φ.continuous.tendsto x).comp h_one_sub_tendsto
  exact tendsto_nhds_unique hlim_φx hlim_zero

/-- Submodule annihilator form of disjoint glocal duality: for disjoint closed subsets
$F_1, F_2 \subseteq \mathbb{C}$, $\mathcal{X}_{T^*}(F_1)$ is contained in the annihilator of
$\mathcal{X}_T(F_2)$ under `topDualPairing ℂ X`. -/
theorem glocalSubspace_precomp_le_orthogonalBilin (T : X →L[ℂ] X) {F₁ F₂ : Set ℂ}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂) :
    glocalSubspace (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) F₁ ≤
      (glocalSubspace T F₂).orthogonalBilin (topDualPairing ℂ X).flip := by
  intro φ hφ x hx
  exact apply_eq_zero_of_mem_glocalSubspace_disjoint T hF₁ hF₂ hdisj hx hφ

end Duality

end PaperLib.ContinuousLinearMap

/-! ### 2. Similarity Invariance under Continuous Linear Equivalences -/

namespace PaperLib.ContinuousLinearEquiv

section Similarity

open PaperLib.ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma conjContinuousAlgEquiv_apply_apply (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (y : Y) :
    e.conjContinuousAlgEquiv T y = e (T (e.symm y)) := by
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  rfl

private lemma conjContinuousAlgEquiv_symm_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    e.symm.conjContinuousAlgEquiv (e.conjContinuousAlgEquiv T) = T := by
  ext x
  rw [conjContinuousAlgEquiv_apply_apply, conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_symm, e.symm_apply_apply, e.symm_apply_apply]

private lemma conjContinuousAlgEquiv_pow_apply (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (n : ℕ)
    (x : X) :
    ((e.conjContinuousAlgEquiv T) ^ n) (e x) = e ((T ^ n) x) := by
  rw [← map_pow, conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply]

private lemma localResolventSet_subset_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : X) :
    localResolventSet T x ⊆ localResolventSet (e.conjContinuousAlgEquiv T) (e x) := by
  intro z hz
  obtain ⟨U, hU, hzU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hz
  refine mem_localResolventSet_iff.mpr
    ⟨U, hU, hzU, e ∘ f, e.toContinuousLinearMap.differentiable.comp_differentiableOn hf,
      fun w hw ↦ ?_⟩
  have h := congrArg e (hsol w hw)
  simpa [Function.comp_apply, sub_apply, conjContinuousAlgEquiv_apply_apply] using h

/-- Similarity invariance of the local resolvent set: $\rho_{e T e^{-1}}(e x) = \rho_T(x)$. -/
@[simp]
theorem localResolventSet_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : X) :
    localResolventSet (e.conjContinuousAlgEquiv T) (e x) = localResolventSet T x := by
  refine Subset.antisymm ?_ (localResolventSet_subset_conj e T x)
  have h := localResolventSet_subset_conj e.symm (e.conjContinuousAlgEquiv T) (e x)
  rwa [conjContinuousAlgEquiv_symm_conj, e.symm_apply_apply] at h

/-- Similarity invariance of the local spectrum: $\sigma_{e T e^{-1}}(e x) = \sigma_T(x)$. -/
@[simp]
theorem localSpectrum_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : X) :
    localSpectrum (e.conjContinuousAlgEquiv T) (e x) = localSpectrum T x := by
  rw [localSpectrum_def, localResolventSet_conj, ← localSpectrum_def]

private lemma hasSVEP_conj_of_hasSVEP (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} (hT : T.HasSVEP) :
    (e.conjContinuousAlgEquiv T).HasSVEP := by
  rw [hasSVEP_iff_analyticOnNhd_global] at hT ⊢
  intro U hU g hg hsol z hz
  have h0 := hT U hU (e.symm ∘ g)
    (fun w hw ↦ (e.symm.toContinuousLinearMap.analyticAt _).comp (hg w hw))
    (fun w hw ↦ by
      apply e.injective
      rw [map_zero]
      simpa [Function.comp_apply, sub_apply, conjContinuousAlgEquiv_apply_apply] using hsol w hw)
    z hz
  simpa [Function.comp_apply] using congrArg e h0

/-- Similarity invariance of SVEP:
$(e T e^{-1}).\mathrm{HasSVEP} \leftrightarrow T.\mathrm{HasSVEP}$. -/
theorem hasSVEP_conj_iff (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    (e.conjContinuousAlgEquiv T).HasSVEP ↔ T.HasSVEP :=
  ⟨fun h ↦ by
    have h' := hasSVEP_conj_of_hasSVEP e.symm h
    rwa [conjContinuousAlgEquiv_symm_conj] at h',
   hasSVEP_conj_of_hasSVEP e⟩

/-- Similarity covariance of analytic spectral subspaces:
$X_{e T e^{-1}}(A) = e(X_T(A))$. -/
theorem spectralSubspace_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (A : Set ℂ) :
    spectralSubspace (e.conjContinuousAlgEquiv T) A = (spectralSubspace T A).map e.toLinearMap := by
  ext y
  simp only [mem_spectralSubspace_iff, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [← localSpectrum_conj e T (e.symm y), e.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    change localSpectrum (e.conjContinuousAlgEquiv T) (e x) ⊆ A
    rwa [localSpectrum_conj]

/-- Similarity covariance of glocal spectral subspaces:
$\mathcal{X}_{e T e^{-1}}(F) = e(\mathcal{X}_T(F))$. -/
theorem glocalSubspace_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (F : Set ℂ) :
    glocalSubspace (e.conjContinuousAlgEquiv T) F = (glocalSubspace T F).map e.toLinearMap := by
  ext y
  constructor
  · intro hy
    obtain ⟨g, hg, hsol⟩ := mem_glocalSubspace_iff.mp hy
    refine ⟨e.symm y, mem_glocalSubspace_iff.mpr ⟨e.symm ∘ g,
      e.symm.toContinuousLinearMap.differentiable.comp_differentiableOn hg, fun z hz ↦ ?_⟩,
      e.apply_symm_apply y⟩
    apply e.injective
    simpa [Function.comp_apply, sub_apply, conjContinuousAlgEquiv_apply_apply] using hsol z hz
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨f, hf, hsol⟩ := mem_glocalSubspace_iff.mp hx
    refine mem_glocalSubspace_iff.mpr
      ⟨e ∘ f, e.toContinuousLinearMap.differentiable.comp_differentiableOn hf, fun z hz ↦ ?_⟩
    have h := congrArg e (hsol z hz)
    simpa [Function.comp_apply, sub_apply, conjContinuousAlgEquiv_apply_apply] using h

/-- Similarity invariance of Dunford's property $(\mathrm{C})$. -/
theorem hasDunfordPropertyC_conj_iff (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    HasDunfordPropertyC (e.conjContinuousAlgEquiv T) ↔ HasDunfordPropertyC T := by
  rw [hasDunfordPropertyC_iff, hasDunfordPropertyC_iff]
  constructor
  · intro h F hF
    have hclosed := h F hF
    rw [spectralSubspace_conj] at hclosed
    exact e.toHomeomorph.isClosed_image.mp hclosed
  · intro h F hF
    rw [spectralSubspace_conj]
    exact e.toHomeomorph.isClosed_image.mpr (h F hF)

private lemma localSpectralRadius_conj_le (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius (e.conjContinuousAlgEquiv T) (e x) ≤ localSpectralRadius T x := by
  refine localSpectralRadius_le_of_nnnorm_pow_le
    (C := ‖e.toContinuousLinearMap‖₊) fun n ↦ ?_
  rw [conjContinuousAlgEquiv_pow_apply]
  exact e.toContinuousLinearMap.le_opNNNorm ((T ^ n) x)

/-- Similarity invariance of the local spectral radius:
$r_{e T e^{-1}}(e x) = r_T(x)$. -/
@[simp]
theorem localSpectralRadius_conj (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius (e.conjContinuousAlgEquiv T) (e x) = localSpectralRadius T x := by
  refine le_antisymm (localSpectralRadius_conj_le e T x) ?_
  have h := localSpectralRadius_conj_le e.symm (e.conjContinuousAlgEquiv T) (e x)
  rwa [conjContinuousAlgEquiv_symm_conj, e.symm_apply_apply] at h

end Similarity

end PaperLib.ContinuousLinearEquiv

/-! ### 3. Affine Spectral Mapping Laws ($c \cdot T + d \cdot I$ and $-T$) -/

namespace PaperLib.ContinuousLinearMap

section Affine

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma smul_sub_smul_eq (T : X →L[ℂ] X) (c d z : ℂ) :
    c • (T - z • (1 : X →L[ℂ] X)) =
      (c • T + d • (1 : X →L[ℂ] X)) - (c * z + d) • (1 : X →L[ℂ] X) := by
  ext v
  simp only [sub_apply, add_apply, _root_.smul_apply, one_apply_eq_self, smul_sub, add_smul,
    mul_smul]
  abel

private lemma smul_add_smul_sub_eq (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d u : ℂ) :
    ((c • T + d • (1 : X →L[ℂ] X)) - u • (1 : X →L[ℂ] X)) =
      c • (T - (c⁻¹ * (u - d)) • (1 : X →L[ℂ] X)) := by
  rw [smul_sub_smul_eq T c d (c⁻¹ * (u - d)), mul_inv_cancel_left₀ hc, sub_add_cancel]

/-- Affine transformation of the local resolvent set: for $c \ne 0$,
$\rho_{c T + d I}(x) = (\lambda \mapsto c \lambda + d)'' \rho_T(x)$. -/
theorem localResolventSet_smul_add_smul (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ) (x : X) :
    localResolventSet (c • T + d • (1 : X →L[ℂ] X)) x =
      (fun z : ℂ ↦ c * z + d) '' localResolventSet T x := by
  ext w
  constructor
  · intro hw
    obtain ⟨U, hU, hwU, f, hf, hsol⟩ := mem_localResolventSet_iff.mp hw
    let z₀ : ℂ := c⁻¹ * (w - d)
    have hz₀_eq : c * z₀ + d = w := by simp [z₀, mul_inv_cancel_left₀ hc]
    refine ⟨z₀, mem_localResolventSet_iff.mpr ⟨(fun z ↦ c * z + d) ⁻¹' U,
      hU.preimage ((continuous_const.mul continuous_id).add continuous_const),
      by simpa [z₀] using hz₀_eq.symm ▸ hwU, fun z ↦ c • f (c * z + d), ?_, fun z hz ↦ ?_⟩,
      hz₀_eq⟩
    · have haff : Differentiable ℂ (fun z : ℂ ↦ c * z + d) :=
        (differentiable_id.const_mul c).add_const d
      exact (hf.comp haff.differentiableOn fun _ hu ↦ hu).const_smul c
    · rw [map_smul, ← _root_.smul_apply, smul_sub_smul_eq T c d z]
      exact hsol (c * z + d) hz
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨V, hV, hzV, g, hg, hsol⟩ := mem_localResolventSet_iff.mp hz
    let invAff : ℂ → ℂ := fun u ↦ c⁻¹ * (u - d)
    have hinv_diff : Differentiable ℂ invAff :=
      (differentiable_id.sub_const d).const_mul c⁻¹
    have hpre_open : IsOpen (invAff ⁻¹' V) := hV.preimage hinv_diff.continuous
    have hw_mem : c * z + d ∈ invAff ⁻¹' V := by
      simpa [invAff, inv_mul_cancel_left₀ hc] using hzV
    refine mem_localResolventSet_iff.mpr ⟨invAff ⁻¹' V, hpre_open, hw_mem,
      fun u ↦ c⁻¹ • g (invAff u),
      (hg.comp hinv_diff.differentiableOn fun _ hu ↦ hu).const_smul c⁻¹, fun u hu ↦ ?_⟩
    rw [smul_add_smul_sub_eq T hc d u, _root_.smul_apply, map_smul, smul_inv_smul₀ hc]
    exact hsol (invAff u) hu

/-- Affine transformation of the local spectrum: for $c \ne 0$,
$\sigma_{c T + d I}(x) = (\lambda \mapsto c \lambda + d)'' \sigma_T(x)$. -/
theorem localSpectrum_smul_add_smul (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ) (x : X) :
    localSpectrum (c • T + d • (1 : X →L[ℂ] X)) x =
      (fun z : ℂ ↦ c * z + d) '' localSpectrum T x := by
  have hbij : Function.Bijective (fun z : ℂ ↦ c * z + d) :=
    ⟨fun z₁ z₂ h ↦ mul_left_cancel₀ hc (add_right_cancel h),
      fun w ↦ ⟨c⁻¹ * (w - d), by simp [mul_inv_cancel_left₀ hc]⟩⟩
  rw [localSpectrum_def, localResolventSet_smul_add_smul T hc d x, localSpectrum_def,
    ← image_compl_eq hbij]

/-- Local spectrum of the negated operator $-T$: $\sigma_{-T}(x) = -\sigma_T(x)$. -/
@[simp]
theorem localSpectrum_neg_op (T : X →L[ℂ] X) (x : X) :
    localSpectrum (-T) x = -localSpectrum T x := by
  have h := localSpectrum_smul_add_smul T (c := -1) (by norm_num) 0 x
  simpa [Set.image_neg_eq_neg] using h

/-- Affine invariance of SVEP: for $c \ne 0$, $(c T + d I)$ has SVEP iff $T$ has SVEP. -/
theorem hasSVEP_smul_add_smul_iff (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    (c • T + d • (1 : X →L[ℂ] X)).HasSVEP ↔ T.HasSVEP := by
  have himp : ∀ (S : X →L[ℂ] X) {a : ℂ} (_ : a ≠ 0) (b : ℂ),
      S.HasSVEP → (a • S + b • (1 : X →L[ℂ] X)).HasSVEP := by
    intro S a ha b hS
    rw [hasSVEP_iff_analyticOnNhd_global] at hS ⊢
    intro U hU f hf hsol w hw
    let aff : ℂ → ℂ := fun z ↦ a * z + b
    have haff_diff : Differentiable ℂ aff := (differentiable_id.const_mul a).add_const b
    have hpre_open : IsOpen (aff ⁻¹' U) := hU.preimage haff_diff.continuous
    let z₀ : ℂ := a⁻¹ * (w - b)
    have hz₀_eq : aff z₀ = w := by simp [aff, z₀, mul_inv_cancel_left₀ ha]
    have haff_an : AnalyticOnNhd ℂ aff univ :=
      (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
    have h0 := hS (aff ⁻¹' U) hpre_open (f ∘ aff)
      (fun z hz ↦ (hf (aff z) hz).comp (haff_an z (mem_univ z)))
      (fun z hz ↦ by
        have h_op : a • ((S - z • (1 : X →L[ℂ] X)) (f (aff z))) =
            ((a • S + b • (1 : X →L[ℂ] X)) - aff z • (1 : X →L[ℂ] X)) (f (aff z)) := by
          rw [← _root_.smul_apply, smul_sub_smul_eq S a b z]
        have hzero := hsol (aff z) hz
        rw [← h_op] at hzero
        exact (smul_eq_zero.mp hzero).resolve_left ha)
      z₀ (by simpa [hz₀_eq] using hw)
    simpa [Function.comp_apply, hz₀_eq] using h0
  refine ⟨fun h ↦ ?_, himp T hc d⟩
  have hback := himp (c • T + d • (1 : X →L[ℂ] X)) (inv_ne_zero hc) (-c⁻¹ * d) h
  have heq : c⁻¹ • (c • T + d • (1 : X →L[ℂ] X)) + (-c⁻¹ * d) • (1 : X →L[ℂ] X) = T := by
    ext v; simp [smul_add, smul_smul, inv_mul_cancel₀ hc]
  rwa [heq] at hback

/-- Negation invariance of SVEP: $(-T).\mathrm{HasSVEP} \leftrightarrow T.\mathrm{HasSVEP}$. -/
theorem hasSVEP_neg_iff (T : X →L[ℂ] X) :
    (-T).HasSVEP ↔ T.HasSVEP := by
  simpa using hasSVEP_smul_add_smul_iff T (c := -1) (by norm_num) 0

/-- Affine covariance of analytic spectral subspaces: for $c \ne 0$,
$X_{c T + d I}((\lambda \mapsto c \lambda + d)'' A) = X_T(A)$. -/
theorem spectralSubspace_smul_add_smul (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ)
    (A : Set ℂ) :
    spectralSubspace (c • T + d • (1 : X →L[ℂ] X)) ((fun z : ℂ ↦ c * z + d) '' A) =
      spectralSubspace T A := by
  have hinj : Function.Injective (fun z : ℂ ↦ c * z + d) :=
    fun z₁ z₂ h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  ext x
  rw [mem_spectralSubspace_iff, mem_spectralSubspace_iff, localSpectrum_smul_add_smul T hc d x,
    image_subset_image_iff hinj]

/-- Affine covariance of glocal spectral subspaces: for $c \ne 0$,
$\mathcal{X}_{c T + d I}((\lambda \mapsto c \lambda + d)'' F) = \mathcal{X}_T(F)$. -/
theorem glocalSubspace_smul_add_smul (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ) (F : Set ℂ) :
    glocalSubspace (c • T + d • (1 : X →L[ℂ] X)) ((fun z : ℂ ↦ c * z + d) '' F) =
      glocalSubspace T F := by
  let aff : ℂ → ℂ := fun z ↦ c * z + d
  let invAff : ℂ → ℂ := fun w ↦ c⁻¹ * (w - d)
  have hleft : ∀ z, invAff (aff z) = z := fun z ↦ by simp [aff, invAff, inv_mul_cancel_left₀ hc]
  have hright : ∀ w, aff (invAff w) = w := fun w ↦ by simp [aff, invAff, mul_inv_cancel_left₀ hc]
  have hcompl : (aff '' F)ᶜ = aff '' Fᶜ :=
    (image_compl_eq ⟨Function.LeftInverse.injective hleft,
      Function.RightInverse.surjective hright⟩).symm
  ext x
  rw [mem_glocalSubspace_iff, mem_glocalSubspace_iff]
  constructor
  · rintro ⟨g, hg, hsol⟩
    refine ⟨fun z ↦ c • g (aff z), ?_, fun z hz ↦ ?_⟩
    · have haff_diff : Differentiable ℂ aff := (differentiable_id.const_mul c).add_const d
      exact (hg.comp haff_diff.differentiableOn fun u hu ↦
        hcompl ▸ mem_image_of_mem aff hu).const_smul c
    · have hw_mem : aff z ∈ (aff '' F)ᶜ := hcompl ▸ mem_image_of_mem aff hz
      rw [map_smul, ← _root_.smul_apply, smul_sub_smul_eq T c d z]
      exact hsol (aff z) hw_mem
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun w ↦ c⁻¹ • f (invAff w), ?_, fun w hw ↦ ?_⟩
    · have hinv_diff : Differentiable ℂ invAff := (differentiable_id.sub_const d).const_mul c⁻¹
      refine (hf.comp hinv_diff.differentiableOn fun w hw ↦ ?_).const_smul c⁻¹
      exact fun hmem ↦ hw ⟨invAff w, hmem, hright w⟩
    · have hz_mem : invAff w ∈ Fᶜ := fun hmem ↦ hw ⟨invAff w, hmem, hright w⟩
      rw [smul_add_smul_sub_eq T hc d w, _root_.smul_apply, map_smul, smul_inv_smul₀ hc]
      exact hsol (invAff w) hz_mem

/-- Affine invariance of Dunford's property $(\mathrm{C})$: for $c \ne 0$,
$(c T + d I)$ has property $(\mathrm{C})$ iff $T$ does. -/
theorem hasDunfordPropertyC_smul_add_smul_iff (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    HasDunfordPropertyC (c • T + d • (1 : X →L[ℂ] X)) ↔ HasDunfordPropertyC T := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ c * z + d
      invFun := fun w ↦ c⁻¹ * (w - d)
      left_inv := fun z ↦ by simp [inv_mul_cancel_left₀ hc]
      right_inv := fun w ↦ by simp [mul_inv_cancel_left₀ hc]
      continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
      continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const) }
  rw [hasDunfordPropertyC_iff, hasDunfordPropertyC_iff]
  constructor
  · intro h F hF
    rw [← spectralSubspace_smul_add_smul T hc d F]
    exact h (e '' F) (e.isClosed_image.mpr hF)
  · intro h G hG
    have hG_eq : G = (fun z : ℂ ↦ c * z + d) '' (e.symm '' G) :=
      (e.toEquiv.image_symm_image G).symm
    rw [hG_eq, spectralSubspace_smul_add_smul T hc d (e.symm '' G)]
    exact h (e.symm '' G) (e.symm.isClosed_image.mpr hG)

/-- Negation invariance of Dunford's property $(\mathrm{C})$. -/
theorem hasDunfordPropertyC_neg_iff (T : X →L[ℂ] X) :
    HasDunfordPropertyC (-T) ↔ HasDunfordPropertyC T := by
  simpa using hasDunfordPropertyC_smul_add_smul_iff T (c := -1) (by norm_num) 0

/-- Homogeneous scaling of the local spectral radius:
$r_{c T}(x) = \|c\|_+ \cdot r_T(x)$ for every $c \in \mathbb{C}$. -/
theorem localSpectralRadius_smul (T : X →L[ℂ] X) (c : ℂ) (x : X) :
    localSpectralRadius (c • T) x = (‖c‖₊ : ℝ≥0∞) * localSpectralRadius T x := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, nnNorm_zero, ENNReal.coe_zero, zero_mul, localSpectralRadius_def]
    have htend : Tendsto (fun n : ℕ ↦ (‖((0 : X →L[ℂ] X) ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
      rw [zero_pow hn.ne', zero_apply, nnNorm_zero, ENNReal.coe_zero, one_div,
        ENNReal.zero_rpow_of_pos hpos]
    exact htend.limsup_eq
  · have hle : ∀ (a : ℂ) (_ : a ≠ 0) (S : X →L[ℂ] X),
        localSpectralRadius (a • S) x ≤ (‖a‖₊ : ℝ≥0∞) * localSpectralRadius S x := by
      intro a ha S
      have hev : (fun n : ℕ ↦ (‖((a • S) ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) =ᶠ[atTop]
          fun n : ℕ ↦ (‖a‖₊ : ℝ≥0∞) * (‖(S ^ n) x‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hexp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        rw [smul_pow, _root_.smul_apply, nnNorm_smul, ENNReal.coe_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hexp, nnNorm_pow, ENNReal.coe_pow,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn0, ENNReal.rpow_one]
      rw [localSpectralRadius_def, limsup_congr hev]
      refine (ENNReal.limsup_mul_le' (Or.inl ?_) (Or.inl ?_)).trans ?_
      · rw [limsup_const]; exact ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr ha)
      · rw [limsup_const]; exact ENNReal.coe_ne_top
      · rw [limsup_const, ← localSpectralRadius_def]
    refine le_antisymm (hle c hc T) ?_
    have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
    have hc_enn : (‖c‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_nn
    have hback := hle c⁻¹ (inv_ne_zero hc) (c • T)
    rw [inv_smul_smul₀ hc, nnNorm_inv, ENNReal.coe_inv hc_nn] at hback
    calc (‖c‖₊ : ℝ≥0∞) * localSpectralRadius T x
        ≤ (‖c‖₊ : ℝ≥0∞) * ((‖c‖₊ : ℝ≥0∞)⁻¹ * localSpectralRadius (c • T) x) := by gcongr
      _ = localSpectralRadius (c • T) x := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc_enn ENNReal.coe_ne_top, one_mul]

/-- Negating the operator preserves the local spectral radius: $r_{-T}(x) = r_T(x)$. -/
@[simp]
theorem localSpectralRadius_neg_op (T : X →L[ℂ] X) (x : X) :
    localSpectralRadius (-T) x = localSpectralRadius T x := by
  have h := localSpectralRadius_smul T (-1) x
  simpa using h

end Affine

/-! ### 4. Dual Spectral Rigidity from Dense Glocal Subspaces -/

section DualRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If $\mathcal{X}_T(\overline{W})$ is dense in $X$ for every nonempty relatively open subset
$W \subseteq \sigma(T)$, then for every closed subset $F \subseteq \mathbb{C}$ that does not
contain $\sigma(T)$, the dual glocal subspace $\mathcal{X}_{T^*}(F)$ is trivial. -/
theorem glocalSubspace_precomp_eq_bot_of_not_subset (T : X →L[ℂ] X)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    {F : Set ℂ} (hF : IsClosed F) (hnot : ¬ spectrum ℂ T ⊆ F) :
    glocalSubspace (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) F = ⊥ := by
  obtain ⟨z₀, hz₀_sp, hz₀_notF⟩ := not_subset.mp hnot
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl z₀ hz₀_notF
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hcb_sub : closedBall z₀ r ⊆ Fᶜ :=
    (closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
  let W : Set ℂ := spectrum ℂ T ∩ ball z₀ r
  have hW_ne : W.Nonempty := ⟨z₀, hz₀_sp, mem_ball_self hr_pos⟩
  have hclW_sub : closure W ⊆ Fᶜ :=
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall).trans
      hcb_sub
  have hdisj : Disjoint F (closure W) := disjoint_compl_right.mono_right hclW_sub
  let S : Set X := (glocalSubspace T (closure W) : Set X)
  have hdW : Dense S := hdense (ball z₀ r) isOpen_ball hW_ne
  refine eq_bot_iff.mpr fun φ hφ ↦ ?_
  rw [Submodule.mem_bot]
  have hsub_ker : S ⊆ {y : X | φ y = 0} := fun y hy ↦
    apply_eq_zero_of_mem_glocalSubspace_disjoint T hF isClosed_closure hdisj hy hφ
  have hcl : closure S ⊆ {y : X | φ y = 0} :=
    closure_minimal hsub_ker (isClosed_eq φ.continuous continuous_const)
  ext x
  exact hcl (hdW x)

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then $T^* - \mu \cdot I$
is injective for every $\mu \in \mathbb{C}$ (empty point spectrum of $T^*$). -/
theorem injective_precomp_sub_smul_of_dense_glocalSubspace (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    (μ : ℂ) :
    Function.Injective
      ((precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) -
        μ • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) := by
  let Tstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
  rw [← coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have hTφ : Tstar φ = μ • φ := by
    have h0 : (Tstar - μ • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) φ = 0 := hφ
    rwa [sub_apply, _root_.smul_apply, one_apply_eq_self, sub_eq_zero] at h0
  have hmem : φ ∈ glocalSubspace Tstar {μ} := mem_glocalSubspace_singleton_of_apply_eq_smul hTφ
  have hnot_sub : ¬ spectrum ℂ T ⊆ {μ} := by
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hcard
    intro hsub
    exact hne ((mem_singleton_iff.mp (hsub hz₁)).trans (mem_singleton_iff.mp (hsub hz₂)).symm)
  have hbot := glocalSubspace_precomp_eq_bot_of_not_subset T hdense isClosed_singleton hnot_sub
  rwa [hbot, Submodule.mem_bot] at hmem

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then $T^*$ has SVEP. -/
theorem hasSVEP_precomp_of_dense_glocalSubspace (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X)) :
    (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X).HasSVEP :=
  hasSVEP_of_pointSpectrum_eq_empty _
    (injective_precomp_sub_smul_of_dense_glocalSubspace T hcard hdense)

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then
$X_{T^*}(F) = \bot$ for every closed subset $F \subseteq \mathbb{C}$ with
$\sigma(T^*) \not\subseteq F$. -/
theorem spectralSubspace_precomp_eq_bot_of_not_subset (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    {F : Set ℂ} (hF : IsClosed F)
    (hnot : ¬ spectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) ⊆ F) :
    spectralSubspace (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) F = ⊥ := by
  have hSVEP := hasSVEP_precomp_of_dense_glocalSubspace T hcard hdense
  rw [← HasSVEP.glocalSubspace_eq_spectralSubspace hSVEP hF]
  rw [spectrum_precomp] at hnot
  exact glocalSubspace_precomp_eq_bot_of_not_subset T hdense hF hnot

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then
$X_{T^*}(F) = \bot$ for every closed proper subset $F \subsetneq \sigma(T^*)$. -/
theorem spectralSubspace_precomp_eq_bot_of_ssubset (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    {F : Set ℂ} (hF : IsClosed F)
    (hssub : F ⊂ spectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) :
    spectralSubspace (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) F = ⊥ :=
  spectralSubspace_precomp_eq_bot_of_not_subset T hcard hdense hF hssub.not_superset

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then $T^*$ has Dunford's
property $(\mathrm{C})$. -/
theorem hasDunfordPropertyC_precomp_of_dense_glocalSubspace (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X)) :
    HasDunfordPropertyC (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  let Tstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
  rw [hasDunfordPropertyC_iff]
  intro F hF
  by_cases hsub : spectrum ℂ Tstar ⊆ F
  · have htop : spectralSubspace Tstar F = ⊤ :=
      top_unique ((spectralSubspace_spectrum_eq_top Tstar).symm.trans_le
        (spectralSubspace_mono Tstar hsub))
    rw [htop, Submodule.top_coe]
    exact isClosed_univ
  · rw [spectralSubspace_precomp_eq_bot_of_not_subset T hcard hdense hF hsub, Submodule.bot_coe]
    exact isClosed_singleton

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then every nonzero
$\varphi \in X^*$ has maximal local spectrum $\sigma_{T^*}(\varphi) = \sigma(T^*)$. -/
theorem localSpectrum_precomp_eq_spectrum (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    {φ : StrongDual ℂ X} (hφ : φ ≠ 0) :
    localSpectrum (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
      spectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  let Tstar : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ T
  refine Subset.antisymm (localSpectrum_subset_spectrum Tstar φ) ?_
  by_contra hnot
  have hbot := spectralSubspace_precomp_eq_bot_of_not_subset T hcard hdense
    (isClosed_localSpectrum Tstar φ) hnot
  have hmem : φ ∈ spectralSubspace Tstar (localSpectrum Tstar φ) :=
    mem_spectralSubspace_iff.mpr Subset.rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact hφ hmem

/-- If $\sigma(T)$ contains at least two distinct points and $\mathcal{X}_T(\overline{W})$ is
dense in $X$ for every nonempty relatively open $W \subseteq \sigma(T)$, then every nonzero
$\varphi \in X^*$ has maximal local spectral radius $r_{T^*}(\varphi) = r(T^*)$. -/
theorem localSpectralRadius_precomp_eq_spectralRadius (T : X →L[ℂ] X)
    (hcard : ∃ z₁ ∈ spectrum ℂ T, ∃ z₂ ∈ spectrum ℂ T, z₁ ≠ z₂)
    (hdense : ∀ U : Set ℂ, IsOpen U → (spectrum ℂ T ∩ U).Nonempty →
      Dense (glocalSubspace T (closure (spectrum ℂ T ∩ U)) : Set X))
    {φ : StrongDual ℂ X} (hφ : φ ≠ 0) :
    localSpectralRadius (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
      spectralRadius ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) :=
  HasSVEP.localSpectralRadius_eq_spectralRadius_of_localSpectrum_eq
    (hasSVEP_precomp_of_dense_glocalSubspace T hcard hdense) hφ
    (localSpectrum_precomp_eq_spectrum T hcard hdense hφ)

end DualRigidity

end PaperLib.ContinuousLinearMap

end
