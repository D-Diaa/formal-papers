/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TorusMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Trigonometric-Schwartz Polynomials and Simultaneous $L^1$/$L^{q'}$ Approximation

This module develops finite space-time trigonometric-Schwartz polynomials
$$G(t, x) = \sum_{k \in F} e_k(t)\,\varphi_k(x)$$
on $\mathbb{T}_{\mathcal{T}} \times E$ (`PaperLib.Analysis.StokesOseenExterior.torusTrigPoly`)
for any finite-dimensional real inner product space $E$ (and specializes to $E = \mathbb{R}^3$ for
torus-space Fourier multipliers), strictly under standard Lean axioms:

1. **Fourier coefficient extraction and multiplier regularity**: exact product-measure Fourier
   integral, continuity and $L^\infty$ bounds for finite-sum multiplier actions, and the Fubini
   duality pairing formula on trigonometric-Schwartz polynomials.
2. **Uniform and simultaneous $L^1$/$L^{q'}$ approximation**: Stone--Weierstrass uniform
   approximation of compactly supported continuous functions on $\mathbb{T}_{\mathcal{T}} \times E$
   and simultaneous $L^1$/$L^{q'}$ approximation of bounded functions of finite-measure support.
3. **$L^q$ duality reduction**: bounding $L^q(\mathbb{T}_{\mathcal{T}} \times E)$ norms of
   finite-sum Fourier multipliers via pairings against trigonometric-Schwartz polynomials.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.torusTrigPoly_apply`,
  `PaperLib.Analysis.StokesOseenExterior.continuous_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_torusTrigPoly_prod`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_torusTrigPoly`: finite space-time
  trigonometric-Schwartz polynomials, continuity, and $L^p$ membership.
* `PaperLib.Analysis.StokesOseenExterior.integral_fourier_mul_fourierChar_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.continuous_torusTrigPoly_multiplier`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_top_torusTrigPoly_multiplier`,
  `PaperLib.Analysis.StokesOseenExterior.integral_torusTrigPoly_multiplier_mul_conj`:
  general-dimension Fourier extraction, multiplier regularity, and Fubini pairing identity.
* `PaperLib.Analysis.StokesOseenExterior.torusSpaceFourier_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.torusSpaceMultiplierOp_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.continuous_torusSpaceMultiplierOp_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_top_torusSpaceMultiplierOp_torusTrigPoly`,
  `PaperLib.Analysis.StokesOseenExterior.integral_mul_conj_torusTrigPoly`:
  three-dimensional `torusSpaceFourier` and `torusSpaceMultiplierOp` specializations.
* `PaperLib.Analysis.StokesOseenExterior.exists_torusTrigPoly_uniform_approx`,
  `PaperLib.Analysis.StokesOseenExterior.exists_torusTrigPoly_approx_prod`,
  `PaperLib.Analysis.StokesOseenExterior.exists_torusTrigPoly_approx`: uniform Stone--Weierstrass
  approximation and simultaneous $L^1$/$L^{q'}$ approximation.
* `PaperLib.Analysis.StokesOseenExterior.eLpNorm_torusTrigPoly_multiplier_le_of_pairing`,
* `PaperLib.Analysis.StokesOseenExterior.eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le_of_pairing`
  -- $L^q$ duality reductions from trigonometric-Schwartz pairings.

## References

* K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. (2) 81 (1965), 364--379.
* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $p$-adiques*, Bull. Soc. Math. France 89 (1961), 43--75.
* R. E. Edwards and G. I. Gaudry, *Littlewood--Paley and Multiplier Theory*, Springer, 1977.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003.
-/

public section

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

/-! ### Trigonometric-Schwartz Polynomials on $\mathbb{T}_{\mathcal{T}} \times E$ -/

section TorusTrigPoly

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite space-time trigonometric-Schwartz polynomial on $\mathbb{T}_{\mathcal{T}} \times E$:
$(t, x) \mapsto \sum_{k \in F} e_k(t)\,\varphi_k(x)$ with $\varphi_k \in \mathcal{S}(E,
\mathbb{C})$. -/
@[expose] def torusTrigPoly (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ))
    (p : AddCircle T × E) : ℂ :=
  ∑ k ∈ F, (fourier k p.1 : ℂ) * φ k p.2

/-- Pointwise evaluation formula for `torusTrigPoly`. -/
lemma torusTrigPoly_apply (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ))
    (p : AddCircle T × E) :
    torusTrigPoly T F φ p = ∑ k ∈ F, (fourier k p.1 : ℂ) * φ k p.2 := rfl

/-- Continuity of `torusTrigPoly T F φ` on $\mathbb{T}_{\mathcal{T}} \times E$. -/
lemma continuous_torusTrigPoly (T : ℝ) (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) :
    Continuous (torusTrigPoly T F φ) :=
  continuous_finsetSum F fun k _ ↦
    ((fourier k).continuous.comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)

end GeneralSpace

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every finite trigonometric-Schwartz polynomial belongs to $L^p(\mathbb{T}_{\mathcal{T}}
\times E)$ with respect to the product Haar--Lebesgue measure for all $p \in [0, \infty]$. -/
lemma memLp_torusTrigPoly_prod (T : ℝ) [Fact (0 < T)] (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ))
    (p : ℝ≥0∞) :
    MemLp (torusTrigPoly T F φ) p
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) := by
  have hfn : torusTrigPoly T F φ =
      fun q : AddCircle T × E ↦ ∑ k ∈ F, (fourier k q.1 : ℂ) * φ k q.2 := by
    ext q; exact torusTrigPoly_apply T F φ q
  rw [hfn]
  refine memLp_finsetSum F fun k _ ↦ ?_
  have hsnd : MeasurePreserving (Prod.snd : AddCircle T × E → E)
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) volume :=
    MeasureTheory.measurePreserving_snd
  have hφ : MemLp (fun q : AddCircle T × E ↦ φ k q.2) p
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) :=
    ((φ k).memLp p volume).comp_measurePreserving hsnd
  refine hφ.norm.mono'
    ((((fourier k).continuous.comp continuous_fst).mul
      ((φ k).continuous.comp continuous_snd)).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

private lemma integral_fourier_mul_fourier (T : ℝ) [Fact (0 < T)] (k ℓ : ℤ) :
    ∫ t : AddCircle T, (fourier (-k) t : ℂ) * (fourier ℓ t : ℂ)
        ∂(@AddCircle.haarAddCircle T _) =
      if k = ℓ then 1 else 0 := by
  have h : (∫ t : AddCircle T, (fourier (-k) t : ℂ) * (fourier ℓ t : ℂ)
        ∂(@AddCircle.haarAddCircle T _)) =
      fourierCoeff (fourier ℓ) k := rfl
  rw [h, fourierCoeff_fourier]
  by_cases hk : k = ℓ
  · subst hk; simp
  · simp [hk]

/-- Exact space-time Fourier integral of a finite trigonometric-Schwartz polynomial on
$\mathbb{T}_{\mathcal{T}} \times E$. -/
lemma integral_fourier_mul_fourierChar_torusTrigPoly (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    (φ : ℤ → 𝓢(E, ℂ)) (k : ℤ) (ξ : E) :
    (∫ p : AddCircle T × E,
        (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
          torusTrigPoly T F φ p
        ∂((@AddCircle.haarAddCircle T _).prod (volume : Measure E))) =
      if k ∈ F then 𝓕 (φ k) ξ else 0 := by
  have hfn : (fun p : AddCircle T × E ↦
        (fourier (-k) p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) *
          torusTrigPoly T F φ p) =
      fun p ↦ ∑ ℓ ∈ F, ((fourier (-k) p.1 : ℂ) * (fourier ℓ p.1 : ℂ)) *
        ((Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * φ ℓ p.2) := by
    ext p
    rw [torusTrigPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hfn, integral_finsetSum]
  · have hterm (ℓ : ℤ) :
        (∫ p : AddCircle T × E,
            ((fourier (-k) p.1 : ℂ) * (fourier ℓ p.1 : ℂ)) *
              ((Real.fourierChar (-inner ℝ p.2 ξ) : ℂ) * φ ℓ p.2)
            ∂((@AddCircle.haarAddCircle T _).prod (volume : Measure E))) =
          (if k = ℓ then 1 else 0) * 𝓕 (φ ℓ) ξ := by
      have hpm := MeasureTheory.integral_prod_mul
        (μ := @AddCircle.haarAddCircle T _) (ν := (volume : Measure E))
        (fun t : AddCircle T ↦ (fourier (-k) t : ℂ) * (fourier ℓ t : ℂ))
        (fun x : E ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ) * φ ℓ x)
      rw [hpm, integral_fourier_mul_fourier]
      congr 1
    simp_rw [hterm]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro ℓ _ hℓ; simp [Ne.symm hℓ]
      · intro hnk; exact absurd hk hnk
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hne : k ≠ ℓ := fun h ↦ hk (h ▸ hℓ)
      simp [hne]
  · intro ℓ _
    have h1 : Integrable (fun t : AddCircle T ↦ (fourier (-k) t : ℂ) * (fourier ℓ t : ℂ))
        (@AddCircle.haarAddCircle T _) :=
      ((fourier (-k)).continuous.mul (fourier ℓ).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : E ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ) * φ ℓ x)
        volume := by
      have hchar : Continuous (fun x : E ↦ (Real.fourierChar (-inner ℝ x ξ) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const).neg)
      refine (φ ℓ).integrable.norm.mono' (hchar.mul (φ ℓ).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]
    exact h1.mul_prod h2

/-- Continuity of the finite-sum Fourier multiplier action on trigonometric-Schwartz polynomials
over $\mathbb{T}_{\mathcal{T}} \times E$. -/
lemma continuous_torusTrigPoly_multiplier (T : ℝ)
    {m : ℤ → E → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M) (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) :
    Continuous (fun p : AddCircle T × E ↦
      ∑ k ∈ F, (fourier k p.1 : ℂ) *
        ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)) := by
  refine continuous_finsetSum F fun k _ ↦ ((fourier k).continuous.comp continuous_fst).mul ?_
  refine Continuous.comp (f := Prod.snd)
    (g := fun x : E ↦
      ∫ ξ : E, (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)) ?_
    continuous_snd
  refine continuous_of_dominated
    (bound := fun ξ : E ↦ C_M * ‖𝓕 (φ k) ξ‖) ?_ ?_ ?_ ?_
  · intro x
    have hchar : Continuous (fun ξ : E ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (Continuous.inner continuous_const continuous_id))
    exact hchar.aestronglyMeasurable.mul
      ((hm_meas k).mul (𝓕 (φ k)).continuous.aestronglyMeasurable)
  · intro x
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)
  · exact (𝓕 (φ k)).integrable.norm.const_mul C_M
  · refine Eventually.of_forall fun ξ ↦ ?_
    have hchar : Continuous (fun x : E ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const))
    exact hchar.mul continuous_const

/-- $L^\infty$ membership of the finite-sum Fourier multiplier action on trigonometric-Schwartz
polynomials over $\mathbb{T}_{\mathcal{T}} \times E$. -/
lemma memLp_top_torusTrigPoly_multiplier (T : ℝ) [Fact (0 < T)]
    {m : ℤ → E → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M) (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) :
    MemLp (fun p : AddCircle T × E ↦
        ∑ k ∈ F, (fourier k p.1 : ℂ) *
          ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ))
      (∞ : ℝ≥0∞) ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) := by
  refine memLp_top_of_bound
    (continuous_torusTrigPoly_multiplier T hm_meas hm_bdd F φ).aestronglyMeasurable
    (∑ k ∈ F, ∫ ξ : E, C_M * ‖𝓕 (φ k) ξ‖) (Eventually.of_forall fun p ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_l : Integrable (fun ξ : E ↦
      ‖(Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)‖) volume := by
    refine ((𝓕 (φ k)).integrable.norm.const_mul C_M).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · have hchar : Continuous (fun ξ : E ↦ (Real.fourierChar (inner ℝ p.2 ξ) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (Continuous.inner continuous_const continuous_id))
      exact (hchar.aestronglyMeasurable.mul
        ((hm_meas k).mul (𝓕 (φ k)).continuous.aestronglyMeasurable)).norm
    · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Circle.norm_coe, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)
  refine integral_mono hint_l ((𝓕 (φ k)).integrable.norm.const_mul C_M) fun ξ ↦ ?_
  rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)

/-- Fubini pairing formula on finite trigonometric-Schwartz polynomials over
$\mathbb{T}_{\mathcal{T}} \times E$:
$\int (T_m G)\,\overline{H}\,d\mu_{\mathcal{T}, E} =
 \sum_{k \in F_1 \cap F_2} \int_E m(k, \xi)\,\widehat{\varphi_k}(\xi)\,
 \overline{\widehat{\psi_k}(\xi)}\,d\xi$. -/
theorem integral_torusTrigPoly_multiplier_mul_conj (T : ℝ) [Fact (0 < T)]
    {m : ℤ → E → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M)
    (F₁ F₂ : Finset ℤ) (φ ψ : ℤ → 𝓢(E, ℂ)) :
    (∫ p : AddCircle T × E,
        (∑ k ∈ F₁, (fourier k p.1 : ℂ) *
          ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)) *
          conj (torusTrigPoly T F₂ ψ p)
        ∂((@AddCircle.haarAddCircle T _).prod (volume : Measure E))) =
      ∑ k ∈ F₁ ∩ F₂, ∫ ξ : E, m k ξ * 𝓕 (φ k) ξ * conj (𝓕 (ψ k) ξ) := by
  let μ : Measure (AddCircle T × E) := (@AddCircle.haarAddCircle T _).prod (volume : Measure E)
  let I : ℤ → E → ℂ := fun k x ↦
    ∫ ξ : E, (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)
  have hI_cont (k : ℤ) : Continuous (I k) := by
    refine continuous_of_dominated (bound := fun ξ : E ↦ C_M * ‖𝓕 (φ k) ξ‖) ?_ ?_ ?_ ?_
    · intro x
      have hchar : Continuous (fun ξ : E ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (Continuous.inner continuous_const continuous_id))
      exact hchar.aestronglyMeasurable.mul
        ((hm_meas k).mul (𝓕 (φ k)).continuous.aestronglyMeasurable)
    · intro x
      refine Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)
    · exact (𝓕 (φ k)).integrable.norm.const_mul C_M
    · refine Eventually.of_forall fun ξ ↦ ?_
      have hchar : Continuous (fun x : E ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (Continuous.inner continuous_id continuous_const))
      exact hchar.mul continuous_const
  have hI_bdd (k : ℤ) (x : E) : ‖I k x‖ ≤ ∫ ξ : E, C_M * ‖𝓕 (φ k) ξ‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ ((𝓕 (φ k)).integrable.norm.const_mul C_M) fun ξ ↦ ?_
    · refine ((𝓕 (φ k)).integrable.norm.const_mul C_M).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
      · have hchar : Continuous (fun ξ : E ↦ (Real.fourierChar (inner ℝ x ξ) : ℂ)) :=
          continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (Continuous.inner continuous_const continuous_id))
        exact (hchar.aestronglyMeasurable.mul
          ((hm_meas k).mul (𝓕 (φ k)).continuous.aestronglyMeasurable)).norm
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Circle.norm_coe, one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bdd k ξ) (norm_nonneg _)
  have hexpand : (fun p : AddCircle T × E ↦
        (∑ k ∈ F₁, (fourier k p.1 : ℂ) * I k p.2) *
          conj (torusTrigPoly T F₂ ψ p)) =
      fun p ↦ ∑ k ∈ F₁, ∑ ℓ ∈ F₂,
        ((fourier (-ℓ) p.1 : ℂ) * (fourier k p.1 : ℂ)) * (I k p.2 * conj (ψ ℓ p.2)) := by
    ext p
    rw [torusTrigPoly_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_mul, ← fourier_neg]
    ring
  have hterm_int (k ℓ : ℤ) :
      Integrable (fun p : AddCircle T × E ↦
          ((fourier (-ℓ) p.1 : ℂ) * (fourier k p.1 : ℂ)) * (I k p.2 * conj (ψ ℓ p.2)))
        μ := by
    have h1 : Integrable (fun t : AddCircle T ↦ (fourier (-ℓ) t : ℂ) * (fourier k t : ℂ))
        (@AddCircle.haarAddCircle T _) :=
      ((fourier (-ℓ)).continuous.mul (fourier k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : E ↦ I k x * conj (ψ ℓ x)) volume := by
      refine ((ψ ℓ).integrable.norm.const_mul (∫ ξ : E, C_M * ‖𝓕 (φ k) ξ‖)).mono'
        ((hI_cont k).mul (Complex.continuous_conj.comp (ψ ℓ).continuous)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hI_bdd k x) (norm_nonneg _)
    exact h1.mul_prod h2
  change (∫ p : AddCircle T × E,
      (∑ k ∈ F₁, (fourier k p.1 : ℂ) * I k p.2) * conj (torusTrigPoly T F₂ ψ p) ∂μ) = _
  rw [hexpand, integral_finsetSum F₁ (fun k _ ↦ integrable_finsetSum F₂ fun ℓ _ ↦ hterm_int k ℓ)]
  have hinner_sum (k : ℤ) :
      (∫ p, ∑ ℓ ∈ F₂,
          ((fourier (-ℓ) p.1 : ℂ) * (fourier k p.1 : ℂ)) * (I k p.2 * conj (ψ ℓ p.2)) ∂μ) =
        if k ∈ F₂ then ∫ x : E, I k x * conj (ψ k x) else 0 := by
    rw [integral_finsetSum F₂ fun ℓ _ ↦ hterm_int k ℓ]
    have hkl (ℓ : ℤ) :
        (∫ p, ((fourier (-ℓ) p.1 : ℂ) * (fourier k p.1 : ℂ)) * (I k p.2 * conj (ψ ℓ p.2)) ∂μ) =
          (if ℓ = k then 1 else 0) * ∫ x : E, I k x * conj (ψ ℓ x) := by
      have hpm := MeasureTheory.integral_prod_mul
        (μ := @AddCircle.haarAddCircle T _) (ν := (volume : Measure E))
        (fun t : AddCircle T ↦ (fourier (-ℓ) t : ℂ) * (fourier k t : ℂ))
        (fun x : E ↦ I k x * conj (ψ ℓ x))
      rw [hpm, integral_fourier_mul_fourier]
    simp_rw [hkl]
    by_cases hk : k ∈ F₂
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro ℓ _ hℓ; simp [hℓ]
      · intro hnk; exact absurd hk hnk
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ k := fun h ↦ hk (h ▸ hℓ)
      simp [hne]
  simp_rw [hinner_sum]
  rw [← Finset.sum_filter]
  have hfilt : F₁.filter (· ∈ F₂) = F₁ ∩ F₂ := by ext k; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap_int : Integrable (Function.uncurry fun x ξ : E ↦
      (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) * conj (ψ k x))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x ξ : E ↦
        (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) * conj (ψ k x))
        (volume.prod volume) := by
      have hchar : Continuous (fun p : E × E ↦
          (Real.fourierChar (inner ℝ p.1 p.2) : ℂ)) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (Continuous.inner continuous_fst continuous_snd))
      have hm2 : AEStronglyMeasurable (fun p : E × E ↦ m k p.2) (volume.prod volume) :=
        (hm_meas k).comp_snd
      have hF2 : Continuous (fun p : E × E ↦ 𝓕 (φ k) p.2) :=
        (𝓕 (φ k)).continuous.comp continuous_snd
      have hψ1 : Continuous (fun p : E × E ↦ conj (ψ k p.1)) :=
        Complex.continuous_conj.comp ((ψ k).continuous.comp continuous_fst)
      exact (hchar.aestronglyMeasurable.mul (hm2.mul hF2.aestronglyMeasurable)).mul
        hψ1.aestronglyMeasurable
    have hdom : Integrable (fun p : E × E ↦
        ‖ψ k p.1‖ * (C_M * ‖𝓕 (φ k) p.2‖)) (volume.prod volume) :=
      (ψ k).integrable.norm.mul_prod ((𝓕 (φ k)).integrable.norm.const_mul C_M)
    refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, RCLike.norm_conj]
    have hle := mul_le_mul_of_nonneg_right (hm_bdd k p.2) (norm_nonneg (𝓕 (φ k) p.2))
    have hle2 := mul_le_mul_of_nonneg_right hle (norm_nonneg (ψ k p.1))
    linarith
  have hpush : (∫ x : E, I k x * conj (ψ k x)) =
      ∫ x : E, ∫ ξ : E,
        (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) * conj (ψ k x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [I]
    rw [← integral_mul_const]
  rw [hpush, integral_integral_swap hswap_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfac : (fun x : E ↦
        (Real.fourierChar (inner ℝ x ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) * conj (ψ k x)) =
      fun x ↦ (m k ξ * 𝓕 (φ k) ξ) * ((Real.fourierChar (inner ℝ x ξ) : ℂ) * conj (ψ k x)) := by
    ext x; ring
  rw [hfac, integral_const_mul]
  congr 1
  have hconj : (∫ x : E, (Real.fourierChar (inner ℝ x ξ) : ℂ) * conj (ψ k x)) =
      conj (∫ x : E, (Real.fourierChar (-inner ℝ x ξ) : ℂ) * ψ k x) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, starRingEnd_self_apply]
  rw [hconj, SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul]

end GeneralInnerProduct

section Euclid3Bridge

open TauCeti.PDE

/-- Every finite trigonometric-Schwartz polynomial belongs to $L^p(\mathbb{T}_{\mathcal{T}}
\times \mathbb{R}^3)$ for every $p \in [0, \infty]$. -/
lemma memLp_torusTrigPoly (T : ℝ) [Fact (0 < T)] (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (p : ℝ≥0∞) :
    MemLp (torusTrigPoly T F φ) p (torusSpaceMeasure T) := by
  rw [torusSpaceMeasure_def]
  exact memLp_torusTrigPoly_prod T F φ p

/-- Exact space-time Fourier transform of a finite trigonometric-Schwartz polynomial on
$\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$. -/
lemma torusSpaceFourier_torusTrigPoly (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    (φ : ℤ → 𝓢(Euclid3, ℂ)) (k : ℤ) (ξ : Euclid3) :
    torusSpaceFourier T (torusTrigPoly T F φ) k ξ = if k ∈ F then 𝓕 (φ k) ξ else 0 := by
  rw [torusSpaceFourier_def, torusSpaceMeasure_def]
  exact integral_fourier_mul_fourierChar_torusTrigPoly T F φ k ξ

/-- Exact finite-sum multiplier formula for `torusSpaceMultiplierOp` on `torusTrigPoly`. -/
lemma torusSpaceMultiplierOp_torusTrigPoly (T : ℝ) [Fact (0 < T)] (m : ℤ → Euclid3 → ℂ)
    (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) (p : AddCircle T × Euclid3) :
    torusSpaceMultiplierOp T m (torusTrigPoly T F φ) p =
      ∑ k ∈ F, (fourier k p.1 : ℂ) *
        ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) := by
  rw [torusSpaceMultiplierOp_def]
  rw [tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp [torusSpaceFourier_torusTrigPoly, hk]
  · intro k hk
    have h0 : ∀ ξ : Euclid3,
        (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) *
          (m k ξ * torusSpaceFourier T (torusTrigPoly T F φ) k ξ) = 0 := by
      intro ξ; simp [torusSpaceFourier_torusTrigPoly, hk]
    simp [h0]

/-- Continuity of `torusSpaceMultiplierOp T m (torusTrigPoly T F φ)` for a measurable bounded
symbol $m$. -/
lemma continuous_torusSpaceMultiplierOp_torusTrigPoly (T : ℝ) [Fact (0 < T)]
    {m : ℤ → Euclid3 → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M) (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    Continuous (torusSpaceMultiplierOp T m (torusTrigPoly T F φ)) := by
  have hfn : torusSpaceMultiplierOp T m (torusTrigPoly T F φ) =
      fun p : AddCircle T × Euclid3 ↦
        ∑ k ∈ F, (fourier k p.1 : ℂ) *
          ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) :=
    funext (torusSpaceMultiplierOp_torusTrigPoly T m F φ)
  rw [hfn]
  exact continuous_torusTrigPoly_multiplier T hm_meas hm_bdd F φ

/-- $L^\infty$ membership of `torusSpaceMultiplierOp T m (torusTrigPoly T F φ)` for a measurable
bounded symbol $m$. -/
lemma memLp_top_torusSpaceMultiplierOp_torusTrigPoly (T : ℝ) [Fact (0 < T)]
    {m : ℤ → Euclid3 → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M) (F : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) :
    MemLp (torusSpaceMultiplierOp T m (torusTrigPoly T F φ)) (∞ : ℝ≥0∞) (torusSpaceMeasure T) := by
  have hfn : torusSpaceMultiplierOp T m (torusTrigPoly T F φ) =
      fun p : AddCircle T × Euclid3 ↦
        ∑ k ∈ F, (fourier k p.1 : ℂ) *
          ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) :=
    funext (torusSpaceMultiplierOp_torusTrigPoly T m F φ)
  rw [hfn, torusSpaceMeasure_def]
  exact memLp_top_torusTrigPoly_multiplier T hm_meas hm_bdd F φ

/-- Fubini pairing formula on finite trigonometric-Schwartz polynomials:
$\int (T_m G)\,\overline{H}\,d\mu_{\mathcal{T}} =
 \sum_{k \in F_1 \cap F_2} \int_{\mathbb{R}^3} m(k, \xi)\,\widehat{\varphi_k}(\xi)\,
 \overline{\widehat{\psi_k}(\xi)}\,d\xi$. -/
theorem integral_mul_conj_torusTrigPoly (T : ℝ) [Fact (0 < T)]
    {m : ℤ → Euclid3 → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M)
    (F₁ F₂ : Finset ℤ) (φ ψ : ℤ → 𝓢(Euclid3, ℂ)) :
    (∫ p, torusSpaceMultiplierOp T m (torusTrigPoly T F₁ φ) p *
        conj (torusTrigPoly T F₂ ψ p) ∂(torusSpaceMeasure T)) =
      ∑ k ∈ F₁ ∩ F₂, ∫ ξ : Euclid3, m k ξ * 𝓕 (φ k) ξ * conj (𝓕 (ψ k) ξ) := by
  have hfn : (fun p : AddCircle T × Euclid3 ↦
        torusSpaceMultiplierOp T m (torusTrigPoly T F₁ φ) p * conj (torusTrigPoly T F₂ ψ p)) =
      fun p ↦
        (∑ k ∈ F₁, (fourier k p.1 : ℂ) *
          ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)) *
          conj (torusTrigPoly T F₂ ψ p) := by
    ext p; rw [torusSpaceMultiplierOp_torusTrigPoly]
  rw [hfn, torusSpaceMeasure_def]
  exact integral_torusTrigPoly_multiplier_mul_conj T hm_meas hm_bdd F₁ F₂ φ ψ

end Euclid3Bridge

end TorusTrigPoly

/-! ### Simultaneous $L^1$/$L^{q'}$ Density and Duality Reduction -/

section DensityAndDuality

section GeneralDensityAndDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform approximation of a continuous function on $\mathbb{T}_{\mathcal{T}} \times E$
vanishing outside $\mathbb{T}_{\mathcal{T}} \times \overline{B}(0, R)$ by a
trigonometric-Schwartz polynomial supported in $\mathbb{T}_{\mathcal{T}} \times
\overline{B}(0, R + 1)$. -/
theorem exists_torusTrigPoly_uniform_approx (T : ℝ) [Fact (0 < T)] {R : ℝ} (hR : 0 < R)
    {f : AddCircle T × E → ℂ} (hf_cont : Continuous f)
    (hf_supp : ∀ p : AddCircle T × E, R < ‖p.2‖ → f p = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : Finset ℤ) (ψ : ℤ → 𝓢(E, ℂ)),
      (∀ p : AddCircle T × E, R + 1 < ‖p.2‖ → torusTrigPoly T F ψ p = 0) ∧
      (∀ p : AddCircle T × E, ‖f p - torusTrigPoly T F ψ p‖ ≤ η) := by
  let K := AddCircle T × Metric.closedBall (0 : E) (R + 1)
  let bK : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hbK_cd : ContDiff ℝ ∞ (fun x : E ↦ (bK x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bK.contDiff
  have hbK_cs : HasCompactSupport (fun x : E ↦ (bK x : ℂ)) :=
    bK.hasCompactSupport.comp_left Complex.ofReal_zero
  let χK : 𝓢(E, ℂ) := hbK_cs.toSchwartzMap hbK_cd
  have hχK_one : ∀ x ∈ Metric.closedBall (0 : E) (R + 1), χK x = 1 := by
    intro x hx
    have h1 : bK x = 1 := bK.one_of_mem_closedBall hx
    change (bK x : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := {g : C(K, ℂ) | ∃ (F : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)),
        ∀ p : K, g p = torusTrigPoly T F φ (p.1, p.2.1)}
      mul_mem' := by
        rintro g₁ g₂ ⟨F₁, φ₁, hg₁⟩ ⟨F₂, φ₂, hg₂⟩
        let F : Finset ℤ := (F₁ ×ˢ F₂).image (fun ab ↦ ab.1 + ab.2)
        let φ : ℤ → 𝓢(E, ℂ) := fun m ↦
          ∑ ab ∈ (F₁ ×ˢ F₂).filter (fun ab ↦ ab.1 + ab.2 = m),
            SchwartzMap.smulLeftCLM ℂ (φ₁ ab.1 : E → ℂ) (φ₂ ab.2)
        refine ⟨F, φ, fun p ↦ ?_⟩
        rw [ContinuousMap.mul_apply, hg₁ p, hg₂ p, torusTrigPoly_apply, torusTrigPoly_apply,
          torusTrigPoly_apply, Finset.sum_mul_sum, ← Finset.sum_product']
        have hstep : ∑ ab ∈ F₁ ×ˢ F₂,
              ((fourier ab.1 p.1 : ℂ) * φ₁ ab.1 p.2.1) *
                ((fourier ab.2 p.1 : ℂ) * φ₂ ab.2 p.2.1) =
            ∑ m ∈ F, ∑ ab ∈ (F₁ ×ˢ F₂).filter (fun ab ↦ ab.1 + ab.2 = m),
              ((fourier ab.1 p.1 : ℂ) * φ₁ ab.1 p.2.1) *
                ((fourier ab.2 p.1 : ℂ) * φ₂ ab.2 p.2.1) :=
          (Finset.sum_fiberwise_of_maps_to (fun ab hab ↦ Finset.mem_image_of_mem _ hab) _).symm
        rw [hstep]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hφm : φ m p.2.1 =
            ∑ ab ∈ (F₁ ×ˢ F₂).filter (fun ab ↦ ab.1 + ab.2 = m),
              φ₁ ab.1 p.2.1 * φ₂ ab.2 p.2.1 := by
          dsimp only [φ]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          rw [SchwartzMap.smulLeftCLM_apply_apply (φ₁ ab.1).hasTemperateGrowth, smul_eq_mul]
        rw [hφm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hadd : ab.1 + ab.2 = m := (Finset.mem_filter.mp hab).2
        have hfour : (fourier ab.1 p.1 : ℂ) * (fourier ab.2 p.1 : ℂ) = (fourier m p.1 : ℂ) := by
          rw [← hadd, ← fourier_add]
        calc ((fourier ab.1 p.1 : ℂ) * φ₁ ab.1 p.2.1) *
                ((fourier ab.2 p.1 : ℂ) * φ₂ ab.2 p.2.1)
            = ((fourier ab.1 p.1 : ℂ) * (fourier ab.2 p.1 : ℂ)) *
                (φ₁ ab.1 p.2.1 * φ₂ ab.2 p.2.1) := by ring
          _ = (fourier m p.1 : ℂ) * (φ₁ ab.1 p.2.1 * φ₂ ab.2 p.2.1) := by rw [hfour]
      add_mem' := by
        rintro g₁ g₂ ⟨F₁, φ₁, hg₁⟩ ⟨F₂, φ₂, hg₂⟩
        classical
        refine ⟨F₁ ∪ F₂,
          fun k ↦ (if k ∈ F₁ then φ₁ k else 0) + (if k ∈ F₂ then φ₂ k else 0), fun p ↦ ?_⟩
        rw [ContinuousMap.add_apply, hg₁ p, hg₂ p, torusTrigPoly_apply, torusTrigPoly_apply,
          torusTrigPoly_apply]
        have h1 : ∑ k ∈ F₁ ∪ F₂, (fourier k p.1 : ℂ) * (if k ∈ F₁ then φ₁ k else 0) p.2.1 =
            ∑ k ∈ F₁, (fourier k p.1 : ℂ) * φ₁ k p.2.1 := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          · intro k _ hk; simp [hk]
        have h2 : ∑ k ∈ F₁ ∪ F₂, (fourier k p.1 : ℂ) * (if k ∈ F₂ then φ₂ k else 0) p.2.1 =
            ∑ k ∈ F₂, (fourier k p.1 : ℂ) * φ₂ k p.2.1 := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          · intro k _ hk; simp [hk]
        rw [← h1, ← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_apply, mul_add]
      algebraMap_mem' := fun c ↦ by
        refine ⟨{0}, fun _ ↦ c • χK, fun p ↦ ?_⟩
        simp [torusTrigPoly_apply, hχK_one p.2.1 p.2.2]
      star_mem' := by
        rintro g ⟨F, φ, hg⟩
        refine ⟨F.image Neg.neg,
          fun k ↦ (φ (-k)).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ), fun p ↦ ?_⟩
        change star (g p) = _
        rw [hg p, torusTrigPoly_apply, torusTrigPoly_apply,
          Finset.sum_image (fun a _ b _ hab ↦ neg_inj.mp hab), star_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul, mul_comm, Complex.star_def, ← fourier_neg, neg_neg,
          SchwartzMap.postcompCLM_apply]
        rfl }
  have hA_sep : A.SeparatesPoints := by
    intro p₁ p₂ hp
    by_cases ht : p₁.1 ≠ p₂.1
    · let g : C(K, ℂ) := ⟨fun p ↦ torusTrigPoly T {1} (fun _ ↦ χK) (p.1, p.2.1),
        (continuous_torusTrigPoly T {1} (fun _ ↦ χK)).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
      refine ⟨g, ⟨g, ⟨{1}, fun _ ↦ χK, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
      change torusTrigPoly T {1} (fun _ ↦ χK) (p₁.1, p₁.2.1) ≠
        torusTrigPoly T {1} (fun _ ↦ χK) (p₂.1, p₂.2.1)
      simp only [torusTrigPoly_apply, Finset.sum_singleton, hχK_one p₁.2.1 p₁.2.2,
        hχK_one p₂.2.1 p₂.2.2, mul_one, fourier_one]
      contrapose ht
      rw [Circle.coe_inj] at ht
      exact AddCircle.injective_toCircle (Fact.out : 0 < T).ne' ht
    · push Not at ht
      have hx : p₁.2.1 ≠ p₂.2.1 := fun h ↦ hp (Prod.ext ht (Subtype.ext h))
      let v : E := p₁.2.1 - p₂.2.1
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hx
      let L : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
      have hL_tg : (L : E → ℂ).HasTemperateGrowth := L.hasTemperateGrowth
      let φv : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (L : E → ℂ) χK
      let g : C(K, ℂ) := ⟨fun p ↦ torusTrigPoly T {0} (fun _ ↦ φv) (p.1, p.2.1),
        (continuous_torusTrigPoly T {0} (fun _ ↦ φv)).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
      refine ⟨g, ⟨g, ⟨{0}, fun _ ↦ φv, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
      change torusTrigPoly T {0} (fun _ ↦ φv) (p₁.1, p₁.2.1) ≠
        torusTrigPoly T {0} (fun _ ↦ φv) (p₂.1, p₂.2.1)
      simp only [torusTrigPoly_apply, Finset.sum_singleton, fourier_zero, one_mul,
        φv, SchwartzMap.smulLeftCLM_apply_apply hL_tg, hχK_one p₁.2.1 p₁.2.2,
        hχK_one p₂.2.1 p₂.2.2, smul_eq_mul, mul_one, L, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Complex.ofRealCLM_apply]
      intro heq
      have hre : inner ℝ v p₁.2.1 = inner ℝ v p₂.2.1 := Complex.ofReal_injective heq
      have hv0 : inner ℝ v v = 0 := by
        rw [inner_sub_right, hre, sub_self]
      exact hv_ne (inner_self_eq_zero.mp hv0)
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let fK : C(K, ℂ) := ⟨fun p ↦ f (p.1, p.2.1),
    hf_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hfK_mem : fK ∈ closure (A : Set C(K, ℂ)) := by
    have : fK ∈ A.topologicalClosure := by rw [hdense]; trivial
    exact this
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hfK_mem η hη
  rcases hgA with ⟨F, φ, hg_eq⟩
  let bcut : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hbcut_cd : ContDiff ℝ ∞ (fun x : E ↦ (bcut x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bcut.contDiff
  have hbcut_cs : HasCompactSupport (fun x : E ↦ (bcut x : ℂ)) :=
    bcut.hasCompactSupport.comp_left Complex.ofReal_zero
  let χcut : 𝓢(E, ℂ) := hbcut_cs.toSchwartzMap hbcut_cd
  let ψ : ℤ → 𝓢(E, ℂ) := fun k ↦ SchwartzMap.smulLeftCLM ℂ (χcut : E → ℂ) (φ k)
  have hψ_poly (p : AddCircle T × E) :
      torusTrigPoly T F ψ p = (bcut p.2 : ℂ) * torusTrigPoly T F φ p := by
    rw [torusTrigPoly_apply, torusTrigPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have happly : ψ k p.2 = (bcut p.2 : ℂ) * φ k p.2 := by
      dsimp only [ψ]
      rw [SchwartzMap.smulLeftCLM_apply_apply χcut.hasTemperateGrowth, smul_eq_mul]
      rfl
    rw [happly]; ring
  refine ⟨F, ψ, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · rw [hψ_poly]
    have hb0 : bcut p.2 = 0 := bcut.zero_of_le_dist (by rw [dist_zero_right]; exact hp.le)
    simp [hb0]
  · rw [hψ_poly]
    by_cases hmem : ‖p.2‖ ≤ R + 1
    · have hpK : p.2 ∈ Metric.closedBall (0 : E) (R + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hf_eq : f p = (bcut p.2 : ℂ) * f p := by
        by_cases hRle : ‖p.2‖ ≤ R
        · have h1 : bcut p.2 = 1 :=
            bcut.one_of_mem_closedBall
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hRle)
          simp [h1]
        · rw [hf_supp p (not_le.mp hRle), mul_zero]
      rw [hf_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg bcut.nonneg]
      have hdist_pt : ‖f p - torusTrigPoly T F φ p‖ ≤ η := by
        have h1 := ContinuousMap.dist_apply_le_dist (f := fK) (g := g) ⟨p.1, ⟨p.2, hpK⟩⟩
        have h2 : dist (fK ⟨p.1, ⟨p.2, hpK⟩⟩) (g ⟨p.1, ⟨p.2, hpK⟩⟩) =
            ‖f p - torusTrigPoly T F φ p‖ := by
          rw [dist_eq_norm, hg_eq]
          rfl
        linarith
      exact (mul_le_mul_of_nonneg_right bcut.le_one (norm_nonneg _)).trans (by simpa using hdist_pt)
    · have hgt : R + 1 < ‖p.2‖ := not_le.mp hmem
      have hb0 : bcut p.2 = 0 := bcut.zero_of_le_dist (by rw [dist_zero_right]; exact hgt.le)
      rw [hf_supp p (by linarith), hb0, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      exact hη.le

variable [MeasurableSpace E] [BorelSpace E]

/-- Simultaneous $L^1$ and $L^{q'}$ approximation of any bounded function of finite-measure
support on $\mathbb{T}_{\mathcal{T}} \times E$ by trigonometric-Schwartz polynomials. -/
theorem exists_torusTrigPoly_approx_prod (T : ℝ) [Fact (0 < T)] {q' : ℝ} (hq' : 1 < q')
    {h : AddCircle T × E → ℂ} {s : Set (AddCircle T × E)}
    (hs : (@AddCircle.haarAddCircle T _).prod (volume : Measure E) s ≠ (∞ : ℝ≥0∞))
    (hsupp : ∀ p, p ∉ s → h p = 0)
    (htop : MemLp h (∞ : ℝ≥0∞) ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)))
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (F : Finset ℤ) (ψ : ℤ → 𝓢(E, ℂ)),
      eLpNorm (h - torusTrigPoly T F ψ) 1
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) ≤ δ ∧
      eLpNorm (h - torusTrigPoly T F ψ) (ENNReal.ofReal q')
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) ≤ δ := by
  let μ : Measure (AddCircle T × E) := (@AddCircle.haarAddCircle T _).prod (volume : Measure E)
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'
  have h1_le_q' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq'.le
  have hq'_ne_top : ENNReal.ofReal q' ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq'_ne_zero : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'_pos).ne'
  have hh1 : MemLp h 1 μ := htop.mono_exponent_of_measure_support_ne_top hsupp hs le_top
  have hhq' : MemLp h (ENNReal.ofReal q') μ :=
    htop.mono_exponent_of_measure_support_ne_top hsupp hs le_top
  let δ₃ : ℝ≥0∞ := min (δ / 3) 1
  have hδ₃_pos : 0 < δ₃ := lt_min (ENNReal.div_pos hδ (by norm_num)) zero_lt_one
  have hδ₃_ne_zero : δ₃ ≠ 0 := hδ₃_pos.ne'
  have hδ₃_ne_top : δ₃ ≠ (∞ : ℝ≥0∞) := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hδ₃_add : δ₃ + δ₃ + δ₃ ≤ δ := by
    have hle : δ₃ ≤ δ / 3 := min_le_left _ _
    calc δ₃ + δ₃ + δ₃ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hle hle) hle
      _ = 3 * (δ / 3) := by ring
      _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  let B : ℕ → Set (AddCircle T × E) :=
    fun n ↦ Set.univ ×ˢ Metric.closedBall (0 : E) (n : ℝ)
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  have htrunc_tendsto (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hhp : MemLp h p μ) :
      Tendsto (fun n : ℕ ↦ eLpNorm (h - (B n).indicator h) p μ) atTop (𝓝 0) := by
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hdiff (n : ℕ) : h - (B n).indicator h = (B n)ᶜ.indicator h := by
      ext x; by_cases hx : x ∈ B n <;> simp [hx]
    have hrewrite (n : ℕ) : eLpNorm (h - (B n).indicator h) p μ =
        (∫⁻ x, ‖(B n)ᶜ.indicator h x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
      rw [hdiff n, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (hhp.aestronglyMeasurable.indicator (hB_meas n).compl)]
    simp_rw [hrewrite]
    have hdom_lt : ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ ≠ (∞ : ℝ≥0∞) := by
      have hlt := hhp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hhp.aestronglyMeasurable] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hlt |>.ne
    have hlint : Tendsto (fun n : ℕ ↦ ∫⁻ x, ‖(B n)ᶜ.indicator h x‖ₑ ^ p.toReal ∂μ)
        atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence' (f := fun _ ↦ (0 : ℝ≥0∞))
        (fun x ↦ ‖h x‖ₑ ^ p.toReal)
        (fun n ↦ (hhp.aestronglyMeasurable.indicator (hB_meas n).compl).eNorm.pow_const p.toReal)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ (B n)ᶜ
          · simp [hx]
          · simp [hx, ENNReal.zero_rpow_of_pos hp_pos])
        hdom_lt
        (Eventually.of_forall fun x ↦
          tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x.2‖) fun n hn ↦ by
            have hxB : x ∈ B n := ⟨Set.mem_univ _, Metric.mem_closedBall.mpr <| by
              rw [dist_zero_right]; exact (Nat.le_ceil ‖x.2‖).trans (by exact_mod_cast hn)⟩
            simp [hxB, ENNReal.zero_rpow_of_pos hp_pos])
    have hpow : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) (𝓝 0) (𝓝 (0 ^ (1 / p.toReal))) :=
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hpow
    exact hpow.comp hlint
  have hev1 : ∀ᶠ n : ℕ in atTop, eLpNorm (h - (B n).indicator h) 1 μ ≤ δ₃ :=
    (htrunc_tendsto 1 one_ne_zero ENNReal.one_ne_top hh1).eventually (Iic_mem_nhds hδ₃_pos)
  have hevq' : ∀ᶠ n : ℕ in atTop,
      eLpNorm (h - (B n).indicator h) (ENNReal.ofReal q') μ ≤ δ₃ :=
    (htrunc_tendsto (ENNReal.ofReal q') hq'_ne_zero hq'_ne_top hhq').eventually
      (Iic_mem_nhds hδ₃_pos)
  obtain ⟨N, hN1, hNq'⟩ := (hev1.and hevq').exists
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let hN : AddCircle T × E → ℂ := (B N).indicator h
  have hhN_mem : MemLp hN (ENNReal.ofReal q') μ := hhq'.indicator (hB_meas N).nullMeasurableSet
  have hhN_supp : ∀ p : AddCircle T × E, R < ‖p.2‖ → hN p = 0 := by
    intro p hp
    have hnot : p ∉ B N := by
      rintro ⟨_, hball⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      linarith
    exact Set.indicator_of_notMem hnot h
  let BR1 : Set (AddCircle T × E) := Set.univ ×ˢ Metric.closedBall (0 : E) (R + 1)
  have hBR1_meas : MeasurableSet BR1 := MeasurableSet.univ.prod measurableSet_closedBall
  have hBR1_fin : μ BR1 < (∞ : ℝ≥0∞) := by
    dsimp only [μ, BR1]
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_closedBall_lt_top
  let BR2 : Set (AddCircle T × E) := Set.univ ×ˢ Metric.closedBall (0 : E) (R + 2)
  have hBR2_fin : μ BR2 < (∞ : ℝ≥0∞) := by
    dsimp only [μ, BR2]
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_closedBall_lt_top
  let q : ℝ := Real.conjExponent q'
  have hqq' : q'.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hq').2 rfl
  have hq_pos : 0 < q := zero_lt_one.trans hqq'.symm.lt
  let M1 : ℝ≥0∞ := max 1 ((μ BR1) ^ (1 / q))
  have hM1_ne_zero : M1 ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hM1_ne_top : M1 ≠ (∞ : ℝ≥0∞) :=
    max_lt ENNReal.one_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBR1_fin.ne) |>.ne
  obtain ⟨f₀, _, hf₀_le, hf₀_cont, _⟩ :=
    hhN_mem.exists_hasCompactSupport_eLpNorm_sub_le hq'_ne_top
      (ENNReal.div_pos hδ₃_ne_zero hM1_ne_top).ne'
  let b1 : ContDiffBump (0 : E) := ⟨R, R + 1, hR_pos, by linarith⟩
  let f : AddCircle T × E → ℂ := fun p ↦ (b1 p.2 : ℂ) * f₀ p
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp (b1.continuous.comp continuous_snd)).mul hf₀_cont
  have hf_supp : ∀ p : AddCircle T × E, R + 1 < ‖p.2‖ → f p = 0 := by
    intro p hp
    have hb0 : b1 p.2 = 0 := b1.zero_of_le_dist (by rw [dist_zero_right]; exact hp.le)
    simp [f, hb0]
  have hpt_le (p : AddCircle T × E) : ‖hN p - f p‖ ≤ ‖hN p - f₀ p‖ := by
    by_cases hp : ‖p.2‖ ≤ R
    · have hb1 : b1 p.2 = 1 :=
        b1.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)
      simp [f, hb1]
    · rw [hhN_supp p (not_le.mp hp), zero_sub, zero_sub, norm_neg, norm_neg]
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b1.nonneg]
      exact (mul_le_mul_of_nonneg_right b1.le_one (norm_nonneg _)).trans (by simp)
  have hdiff_q' : eLpNorm (hN - f) (ENNReal.ofReal q') μ ≤ δ₃ / M1 := by
    refine (eLpNorm_mono_ae (hhN_mem.aestronglyMeasurable.sub hf_cont.aestronglyMeasurable)
      (Eventually.of_forall hpt_le)).trans hf₀_le
  have hdiff_q'_le : eLpNorm (hN - f) (ENNReal.ofReal q') μ ≤ δ₃ :=
    hdiff_q'.trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (le_max_left _ _)))
  have hdiff_1_le : eLpNorm (hN - f) 1 μ ≤ δ₃ := by
    have hmeas : AEStronglyMeasurable (hN - f) μ :=
      hhN_mem.aestronglyMeasurable.sub hf_cont.aestronglyMeasurable
    have hzero : ∀ p, p ∉ BR1 → hN p - f p = 0 := by
      intro p hp
      have hgt : R + 1 < ‖p.2‖ := by
        by_contra hle
        exact hp ⟨Set.mem_univ _,
          by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle⟩
      rw [hhN_supp p (by linarith), hf_supp p hgt, sub_self]
    have hmul_eq : (fun p ↦ ‖(hN - f) p‖ₑ) =
        (fun p ↦ ‖(hN - f) p‖ₑ) * BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext p
      by_cases hp : p ∈ BR1 <;> simp [hp, Pi.sub_apply, hzero]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqq'
      (f := fun p ↦ ‖(hN - f) p‖ₑ) (g := BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      hmeas.eNorm (aemeasurable_const.indicator hBR1_meas)
    have hind_pow : (∫⁻ p, (BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ^ q ∂μ) = μ BR1 := by
      have heq : (fun p ↦ (BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ^ q) =
          BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext p; by_cases hp : p ∈ BR1 <;> simp [hp, ENNReal.zero_rpow_of_pos hq_pos]
      rw [heq, lintegral_indicator_const hBR1_meas, one_mul]
    have hq'_norm : (∫⁻ p, ‖(hN - f) p‖ₑ ^ q' ∂μ) ^ (1 / q') =
        eLpNorm (hN - f) (ENNReal.ofReal q') μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_ne_zero hq'_ne_top hmeas,
        ENNReal.toReal_ofReal hq'_pos.le]
    calc eLpNorm (hN - f) 1 μ
        = ∫⁻ p, ‖(hN - f) p‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm hmeas
      _ = ∫⁻ p, ((fun p ↦ ‖(hN - f) p‖ₑ) * BR1.indicator (fun _ ↦ (1 : ℝ≥0∞))) p ∂μ := by
          rw [← hmul_eq]
      _ ≤ (∫⁻ p, ‖(hN - f) p‖ₑ ^ q' ∂μ) ^ (1 / q') *
          (∫⁻ p, (BR1.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ^ q ∂μ) ^ (1 / q) := hholder
      _ = eLpNorm (hN - f) (ENNReal.ofReal q') μ * (μ BR1) ^ (1 / q) := by
          rw [hq'_norm, hind_pow]
      _ ≤ (δ₃ / M1) * M1 := mul_le_mul hdiff_q' (le_max_right _ _) zero_le zero_le
      _ = δ₃ := ENNReal.div_mul_cancel hM1_ne_zero hM1_ne_top
  let M2 : ℝ≥0∞ := max 1 (max (μ BR2) ((μ BR2) ^ (1 / q')))
  have hM2_ne_zero : M2 ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hM2_ne_top : M2 ≠ (∞ : ℝ≥0∞) :=
    max_lt ENNReal.one_lt_top
      (max_lt hBR2_fin (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBR2_fin.ne)) |>.ne
  let η : ℝ := (δ₃ / M2).toReal
  have hη_pos : 0 < η :=
    ENNReal.toReal_pos (ENNReal.div_pos hδ₃_ne_zero hM2_ne_top).ne'
      (ENNReal.div_lt_top hδ₃_ne_top hM2_ne_zero).ne
  have hη_ofReal : ENNReal.ofReal η = δ₃ / M2 :=
    ENNReal.ofReal_toReal (ENNReal.div_lt_top hδ₃_ne_top hM2_ne_zero).ne
  obtain ⟨F, ψ, hψ_supp, hψ_unif⟩ :=
    exists_torusTrigPoly_uniform_approx T (by linarith : 0 < R + 1) hf_cont hf_supp hη_pos
  have hH_bound (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
      eLpNorm (f - torusTrigPoly T F ψ) p μ ≤ ENNReal.ofReal η * (μ BR2) ^ (1 / p.toReal) := by
    have hsupp_diff : ∀ x, x ∉ BR2 → f x - torusTrigPoly T F ψ x = 0 := by
      intro x hx
      have hgt : R + 2 < ‖x.2‖ := by
        by_contra hle
        exact hx ⟨Set.mem_univ _,
          by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle⟩
      have hgt1 : R + 1 + 1 < ‖x.2‖ := by linarith
      rw [hf_supp x (by linarith), hψ_supp x hgt1, sub_self]
    have hle_ind (x : AddCircle T × E) :
        ‖f x - torusTrigPoly T F ψ x‖ ≤ ‖BR2.indicator (fun _ ↦ (η : ℝ)) x‖ := by
      by_cases hx : x ∈ BR2
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hη_pos.le]
        exact hψ_unif x
      · rw [hsupp_diff x hx, norm_zero]
        exact norm_nonneg _
    have hmeas : AEStronglyMeasurable (f - torusTrigPoly T F ψ) μ :=
      (hf_cont.sub (continuous_torusTrigPoly T F ψ)).aestronglyMeasurable
    calc eLpNorm (f - torusTrigPoly T F ψ) p μ
        ≤ eLpNorm (BR2.indicator (fun _ ↦ (η : ℝ))) p μ :=
          eLpNorm_mono_ae hmeas (Eventually.of_forall hle_ind)
      _ = ENNReal.ofReal η * (μ BR2) ^ (1 / p.toReal) := by
          rw [eLpNorm_indicator_const
            (MeasurableSet.univ.prod measurableSet_closedBall).nullMeasurableSet hp0 hp_top,
            ← ofReal_norm, Real.norm_of_nonneg hη_pos.le]
  have hH1 : eLpNorm (f - torusTrigPoly T F ψ) 1 μ ≤ δ₃ := by
    calc eLpNorm (f - torusTrigPoly T F ψ) 1 μ
        ≤ ENNReal.ofReal η * (μ BR2) ^ (1 / (1 : ℝ≥0∞).toReal) :=
          hH_bound 1 one_ne_zero ENNReal.one_ne_top
      _ = (δ₃ / M2) * μ BR2 := by simp [hη_ofReal]
      _ ≤ (δ₃ / M2) * M2 := by
          have hle : μ BR2 ≤ M2 := (le_max_left _ _).trans (le_max_right _ _)
          gcongr
      _ = δ₃ := ENNReal.div_mul_cancel hM2_ne_zero hM2_ne_top
  have hHq' : eLpNorm (f - torusTrigPoly T F ψ) (ENNReal.ofReal q') μ ≤ δ₃ := by
    calc eLpNorm (f - torusTrigPoly T F ψ) (ENNReal.ofReal q') μ
        ≤ ENNReal.ofReal η * (μ BR2) ^ (1 / (ENNReal.ofReal q').toReal) :=
          hH_bound (ENNReal.ofReal q') hq'_ne_zero hq'_ne_top
      _ = (δ₃ / M2) * (μ BR2) ^ (1 / q') := by
          rw [hη_ofReal, ENNReal.toReal_ofReal hq'_pos.le]
      _ ≤ (δ₃ / M2) * M2 := by
          have hle : (μ BR2) ^ (1 / q') ≤ M2 := (le_max_right _ _).trans (le_max_right _ _)
          gcongr
      _ = δ₃ := ENNReal.div_mul_cancel hM2_ne_zero hM2_ne_top
  refine ⟨F, ψ, ?_, ?_⟩
  · have hsplit : h - torusTrigPoly T F ψ =
        (h - hN) + (hN - f) + (f - torusTrigPoly T F ψ) := by ext p; simp
    rw [hsplit]
    calc eLpNorm ((h - hN) + (hN - f) + (f - torusTrigPoly T F ψ)) 1 μ
        ≤ eLpNorm ((h - hN) + (hN - f)) 1 μ + eLpNorm (f - torusTrigPoly T F ψ) 1 μ :=
          eLpNorm_add_le le_rfl
      _ ≤ (eLpNorm (h - hN) 1 μ + eLpNorm (hN - f) 1 μ) +
            eLpNorm (f - torusTrigPoly T F ψ) 1 μ :=
          add_le_add_left (eLpNorm_add_le le_rfl) _
      _ ≤ δ₃ + δ₃ + δ₃ := add_le_add (add_le_add hN1 hdiff_1_le) hH1
      _ ≤ δ := hδ₃_add
  · have hsplit : h - torusTrigPoly T F ψ =
        (h - hN) + (hN - f) + (f - torusTrigPoly T F ψ) := by ext p; simp
    rw [hsplit]
    calc eLpNorm ((h - hN) + (hN - f) + (f - torusTrigPoly T F ψ)) (ENNReal.ofReal q') μ
        ≤ eLpNorm ((h - hN) + (hN - f)) (ENNReal.ofReal q') μ +
          eLpNorm (f - torusTrigPoly T F ψ) (ENNReal.ofReal q') μ :=
          eLpNorm_add_le h1_le_q'
      _ ≤ (eLpNorm (h - hN) (ENNReal.ofReal q') μ + eLpNorm (hN - f) (ENNReal.ofReal q') μ) +
          eLpNorm (f - torusTrigPoly T F ψ) (ENNReal.ofReal q') μ :=
          add_le_add_left (eLpNorm_add_le h1_le_q') _
      _ ≤ δ₃ + δ₃ + δ₃ := add_le_add (add_le_add hNq' hdiff_q'_le) hHq'
      _ ≤ δ := hδ₃_add

/-- Duality reduction on trigonometric-Schwartz polynomials over $\mathbb{T}_{\mathcal{T}}
\times E$: if the finite-sum multiplier output $T_m G$ satisfies a pairing bound
$\|\int (T_m G)\,\overline{H}\,d\mu_{\mathcal{T}, E}\| \le C \|H\|_{L^{q'}}$ against all
trigonometric-Schwartz polynomials $H$, then $\|T_m G\|_{L^q} \le C$. -/
theorem eLpNorm_torusTrigPoly_multiplier_le_of_pairing (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 < q) {m : ℤ → E → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M)
    (F₁ : Finset ℤ) (φ : ℤ → 𝓢(E, ℂ)) {C : ℝ≥0∞} (hC_top : C ≠ (∞ : ℝ≥0∞))
    (hpair : ∀ (F₂ : Finset ℤ) (ψ : ℤ → 𝓢(E, ℂ)),
      ‖∫ p : AddCircle T × E,
          (∑ k ∈ F₁, (fourier k p.1 : ℂ) *
            ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)) *
          conj (torusTrigPoly T F₂ ψ p)
          ∂((@AddCircle.haarAddCircle T _).prod (volume : Measure E))‖ₑ ≤
        C * eLpNorm (torusTrigPoly T F₂ ψ) (ENNReal.ofReal (Real.conjExponent q))
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure E))) :
    eLpNorm (fun p : AddCircle T × E ↦
        ∑ k ∈ F₁, (fourier k p.1 : ℂ) *
          ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ))
        (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod (volume : Measure E)) ≤ C := by
  let μ : Measure (AddCircle T × E) := (@AddCircle.haarAddCircle T _).prod (volume : Measure E)
  let TG : AddCircle T × E → ℂ := fun p ↦
    ∑ k ∈ F₁, (fourier k p.1 : ℂ) *
      ∫ ξ : E, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ)
  let q' : ℝ := Real.conjExponent q
  have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq'_gt1 : 1 < q' := hqq'.symm.lt
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'_gt1
  have h1_le_q' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq'_gt1.le
  have hHolder_enn : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal q') := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hqq'.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hTG_cont : Continuous TG := continuous_torusTrigPoly_multiplier T hm_meas hm_bdd F₁ φ
  have hTG_top : MemLp TG (∞ : ℝ≥0∞) μ := memLp_top_torusTrigPoly_multiplier T hm_meas hm_bdd F₁ φ
  refine @AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le _ ℂ _ μ _ ℂ _ _ _
    (ENNReal.ofReal q) (ENNReal.ofReal q') hHolder_enn ENNReal.ofReal_ne_top TG
    hTG_cont.aestronglyMeasurable C fun h s hs hsupp htop ↦ ?_
  have hinner_eq : ‖∫ p, inner ℂ (TG p) (h p) ∂μ‖ₑ = ‖∫ p, TG p * conj (h p) ∂μ‖ₑ := by
    have hconj : conj (∫ p, inner ℂ (TG p) (h p) ∂μ) = ∫ p, TG p * conj (h p) ∂μ := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp [RCLike.inner_apply, map_mul, mul_comm]
    rw [← hconj, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  rw [hinner_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let K : ℝ≥0∞ := eLpNorm TG (∞ : ℝ≥0∞) μ + C + 1
  have hK_ne_zero : K ≠ 0 := by simp [K]
  have hK_ne_top : K ≠ (∞ : ℝ≥0∞) :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hTG_top.eLpNorm_ne_top, hC_top⟩,
      ENNReal.one_ne_top⟩
  let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / K
  have hδ_ne_zero : δ ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hK_ne_top).ne'
  obtain ⟨F₂, ψ, hH1, hHq'⟩ :=
    exists_torusTrigPoly_approx_prod T hq'_gt1 hs hsupp htop hδ_ne_zero
  let H := torusTrigPoly T F₂ ψ
  have hh1 : MemLp h 1 μ := htop.mono_exponent_of_measure_support_ne_top hsupp hs le_top
  have hH_mem1 : MemLp H 1 μ := memLp_torusTrigPoly_prod T F₂ ψ 1
  have hmem_conj {u : AddCircle T × E → ℂ} (hu : MemLp u 1 μ) :
      MemLp (fun p ↦ conj (u p)) 1 μ :=
    hu.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ (RCLike.norm_conj _).le)
  have hint1 : Integrable (fun p ↦ TG p * conj (H p)) μ :=
    hTG_top.integrable_mul (hmem_conj hH_mem1)
  have hint2 : Integrable (fun p ↦ TG p * conj ((h - H) p)) μ :=
    hTG_top.integrable_mul (hmem_conj (hh1.sub hH_mem1))
  have hsplit : (∫ p, TG p * conj (h p) ∂μ) =
      (∫ p, TG p * conj (H p) ∂μ) + (∫ p, TG p * conj ((h - H) p) ∂μ) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [Pi.sub_apply, map_sub, mul_sub]
  have hH_norm : eLpNorm H (ENNReal.ofReal q') μ ≤ eLpNorm h (ENNReal.ofReal q') μ + δ := by
    have heq : H = h + (-(h - H)) := by ext p; simp
    rw [heq]
    calc eLpNorm (h + -(h - H)) (ENNReal.ofReal q') μ
        ≤ eLpNorm h (ENNReal.ofReal q') μ + eLpNorm (-(h - H)) (ENNReal.ofReal q') μ :=
          eLpNorm_add_le h1_le_q'
      _ = eLpNorm h (ENNReal.ofReal q') μ + eLpNorm (h - H) (ENNReal.ofReal q') μ := by
          rw [eLpNorm_neg]
      _ ≤ eLpNorm h (ENNReal.ofReal q') μ + δ := by gcongr
  have herr : ‖∫ p, TG p * conj ((h - H) p) ∂μ‖ₑ ≤ eLpNorm TG (∞ : ℝ≥0∞) μ * δ := by
    have hconj_eLp : eLpNorm (fun p ↦ conj ((h - H) p)) 1 μ = eLpNorm (h - H) 1 μ := by
      refine eLpNorm_congr_norm_ae
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (htop.aestronglyMeasurable.sub (continuous_torusTrigPoly T F₂ ψ).aestronglyMeasurable))
        (htop.aestronglyMeasurable.sub (continuous_torusTrigPoly T F₂ ψ).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ RCLike.norm_conj _)
    calc ‖∫ p, TG p * conj ((h - H) p) ∂μ‖ₑ
        ≤ eLpNorm TG (∞ : ℝ≥0∞) μ * eLpNorm (fun p ↦ conj ((h - H) p)) 1 μ :=
          TauCeti.enorm_integral_mul_le
      _ = eLpNorm TG (∞ : ℝ≥0∞) μ * eLpNorm (h - H) 1 μ := by rw [hconj_eLp]
      _ ≤ eLpNorm TG (∞ : ℝ≥0∞) μ * δ := by gcongr
  calc ‖∫ p, TG p * conj (h p) ∂μ‖ₑ
      ≤ ‖∫ p, TG p * conj (H p) ∂μ‖ₑ + ‖∫ p, TG p * conj ((h - H) p) ∂μ‖ₑ := by
        rw [hsplit]; exact eNorm_add_le _ _
    _ ≤ C * eLpNorm H (ENNReal.ofReal q') μ + eLpNorm TG (∞ : ℝ≥0∞) μ * δ :=
        add_le_add (hpair F₂ ψ) herr
    _ ≤ C * (eLpNorm h (ENNReal.ofReal q') μ + δ) + eLpNorm TG (∞ : ℝ≥0∞) μ * δ := by gcongr
    _ = C * eLpNorm h (ENNReal.ofReal q') μ + (eLpNorm TG (∞ : ℝ≥0∞) μ + C) * δ := by ring
    _ ≤ C * eLpNorm h (ENNReal.ofReal q') μ + K * δ := by
        have hle : eLpNorm TG (∞ : ℝ≥0∞) μ + C ≤ K := le_add_right le_rfl
        gcongr
    _ = C * eLpNorm h (ENNReal.ofReal q') μ + ε := by
        rw [ENNReal.mul_div_cancel hK_ne_zero hK_ne_top]

end GeneralDensityAndDuality

section Euclid3DensityAndDuality

open TauCeti.PDE

/-- Simultaneous $L^1$ and $L^{q'}$ approximation of any bounded function of finite-measure
support on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$ by trigonometric-Schwartz polynomials. -/
theorem exists_torusTrigPoly_approx (T : ℝ) [Fact (0 < T)] {q' : ℝ} (hq' : 1 < q')
    {h : AddCircle T × Euclid3 → ℂ} {s : Set (AddCircle T × Euclid3)}
    (hs : torusSpaceMeasure T s ≠ (∞ : ℝ≥0∞)) (hsupp : ∀ p, p ∉ s → h p = 0)
    (htop : MemLp h (∞ : ℝ≥0∞) (torusSpaceMeasure T)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (F : Finset ℤ) (ψ : ℤ → 𝓢(Euclid3, ℂ)),
      eLpNorm (h - torusTrigPoly T F ψ) 1 (torusSpaceMeasure T) ≤ δ ∧
      eLpNorm (h - torusTrigPoly T F ψ) (ENNReal.ofReal q') (torusSpaceMeasure T) ≤ δ := by
  rw [torusSpaceMeasure_def] at hs htop ⊢
  exact exists_torusTrigPoly_approx_prod T hq' hs hsupp htop hδ

/-- Duality reduction on trigonometric-Schwartz polynomials: if $T_m G$ satisfies a pairing bound
$\|\int (T_m G)\,\overline{H}\,d\mu_{\mathcal{T}}\| \le C \|H\|_{L^{q'}}$ against all
trigonometric-Schwartz polynomials $H$, then $\|T_m G\|_{L^q} \le C$. -/
theorem eLpNorm_torusSpaceMultiplierOp_torusTrigPoly_le_of_pairing (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 < q) {m : ℤ → Euclid3 → ℂ} {C_M : ℝ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ C_M)
    (F₁ : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ)) {C : ℝ≥0∞} (hC_top : C ≠ (∞ : ℝ≥0∞))
    (hpair : ∀ (F₂ : Finset ℤ) (ψ : ℤ → 𝓢(Euclid3, ℂ)),
      ‖∫ p, torusSpaceMultiplierOp T m (torusTrigPoly T F₁ φ) p *
          conj (torusTrigPoly T F₂ ψ p) ∂(torusSpaceMeasure T)‖ₑ ≤
        C * eLpNorm (torusTrigPoly T F₂ ψ) (ENNReal.ofReal (Real.conjExponent q))
          (torusSpaceMeasure T)) :
    eLpNorm (torusSpaceMultiplierOp T m (torusTrigPoly T F₁ φ)) (ENNReal.ofReal q)
        (torusSpaceMeasure T) ≤ C := by
  have hfn : torusSpaceMultiplierOp T m (torusTrigPoly T F₁ φ) =
      fun p : AddCircle T × Euclid3 ↦
        ∑ k ∈ F₁, (fourier k p.1 : ℂ) *
          ∫ ξ : Euclid3, (Real.fourierChar (inner ℝ p.2 ξ) : ℂ) * (m k ξ * 𝓕 (φ k) ξ) :=
    funext (torusSpaceMultiplierOp_torusTrigPoly T m F₁ φ)
  rw [hfn, torusSpaceMeasure_def]
  refine eLpNorm_torusTrigPoly_multiplier_le_of_pairing T hq hm_meas hm_bdd F₁ φ hC_top ?_
  intro F₂ ψ
  have hp := hpair F₂ ψ
  simpa only [hfn, torusSpaceMeasure_def] using hp

end Euclid3DensityAndDuality

end DensityAndDuality

end PaperLib.Analysis.StokesOseenExterior
