/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenMultipliers
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Trigonometric-Schwartz Polynomials and Slicewise Multipliers on $\mathbb{T}_T \times \mathbb{R}^d$

This module provides general-dimension space-time isometries, $L^1 \cap L^2$ Fourier multiplier
agreement, and trigonometric-Schwartz polynomial multiplier bounds on
$\mathbb{T}_T \times \mathbb{R}^d$ for arbitrary period $T > 0$ and spatial dimension
$d \in \mathbb{N}$:

1. **Space-time isometry and $L^1 \cap L^2$ Fourier multiplier agreement**: isometric embedding
   `spaceTimeEmbed` of $\mathbb{R} \times \mathbb{R}^d$ into $\mathbb{R}^{d+1}$, its linear
   isometry equivalence `spaceTimeEmbedLI`, continuous linear equivalence `spaceTimeEmbedCLE`,
   spatial projection `spacePart`, specialization lemmas for `spaceTimeToEuclid4` at $d = 3$, and
   a.e. identification of `Lp.fourierMultiplierCLM` with `𝓕⁻ (m * 𝓕 f)` for
   $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with $m \cdot \mathcal{F} f \in L^1$.
2. **Trigonometric-Schwartz polynomials, slicewise multipliers, and steady-mode projection**:
   $L^q(\mathbb{T}_T \times \mathbb{R}^d)$ membership and norm bounds for spatial multipliers and
   the $k = 0$ steady-mode projection on `trigPolyEval T I φ`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

/-! ### Section 1: Space-Time Isometry and $L^1 \cap L^2$ Fourier Multiplier Agreement -/

section SpaceTimeIsometryAndFourier

/-- Canonical isometric embedding $(\eta, \xi) \mapsto (\eta, \xi_0, \dots, \xi_{d-1})$ of
$\mathbb{R} \times \mathbb{R}^d$ into $\mathbb{R}^{d+1}$. -/
def spaceTimeEmbed {d : ℕ} (η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons η ξ.ofLp)

/-- Temporal coordinate of `spaceTimeEmbed η ξ`. -/
@[simp]
lemma spaceTimeEmbed_zero {d : ℕ} (η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    spaceTimeEmbed η ξ 0 = η := by rfl

/-- Spatial coordinates of `spaceTimeEmbed η ξ`. -/
@[simp]
lemma spaceTimeEmbed_succ {d : ℕ} (η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spaceTimeEmbed η ξ i.succ = ξ i := by rfl

/-- Inner product decomposition along `spaceTimeEmbed`. -/
lemma inner_spaceTimeEmbed {d : ℕ} (t η : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (spaceTimeEmbed t x) (spaceTimeEmbed η ξ) = t * η + inner ℝ x ξ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [spaceTimeEmbed_zero, spaceTimeEmbed_succ, RCLike.inner_apply, conj_trivial]
  ring

/-- Isometric squared-norm identity $\|(\eta, \xi)\|_{\mathbb{R}^{d+1}}^2 = \eta^2 + \|\xi\|^2$. -/
lemma norm_spaceTimeEmbed_sq {d : ℕ} (η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖spaceTimeEmbed η ξ‖ ^ 2 = η ^ 2 + ‖ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spaceTimeEmbed, real_inner_self_eq_norm_sq]
  ring

/-- At $d = 3$, `spaceTimeEmbed` coincides with `spaceTimeToEuclid4`. -/
lemma spaceTimeEmbed_eq_spaceTimeToEuclid4 (η : ℝ) (ξ : Euclid3) :
    spaceTimeEmbed η ξ = spaceTimeToEuclid4 η ξ := by
  ext i
  fin_cases i <;> rfl

/-- Spatial projection $\mathbb{R}^{d+1} \to \mathbb{R}^d$ dropping the leading temporal
coordinate. -/
def spacePart {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.tail z.ofLp)

/-- Coordinate evaluation of `spacePart`. -/
@[simp]
lemma spacePart_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    spacePart z i = z i.succ := by rfl

/-- `spacePart` recovers the spatial component of `spaceTimeEmbed`. -/
@[simp]
lemma spacePart_spaceTimeEmbed {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spacePart (spaceTimeEmbed t x) = x := by
  ext i
  rfl

/-- Reconstructing `z : ℝ^{d+1}` from `z 0` and `spacePart z`. -/
@[simp]
lemma spaceTimeEmbed_zero_spacePart {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceTimeEmbed (z 0) (spacePart z) = z := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- Linear isometry equivalence between `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` and
`EuclideanSpace ℝ (Fin (d + 1))` realizing `spaceTimeEmbed`. -/
def spaceTimeEmbedLI (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { toFun := fun p ↦ spaceTimeEmbed (WithLp.ofLp p).1 (WithLp.ofLp p).2
    invFun := fun w ↦ WithLp.toLp 2 (w 0, spacePart w)
    map_add' := fun p q ↦ by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    map_smul' := fun r p ↦ by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    left_inv := fun p ↦ by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · ext j; rfl
    right_inv := fun w ↦ spaceTimeEmbed_zero_spacePart w
    norm_map' := fun p ↦ by
      have hsq : ‖spaceTimeEmbed (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [norm_spaceTimeEmbed_sq, WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      change ‖spaceTimeEmbed (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ = ‖p‖
      nlinarith [norm_nonneg (spaceTimeEmbed (WithLp.ofLp p).1 (WithLp.ofLp p).2),
        norm_nonneg p] }

/-- Evaluation of `spaceTimeEmbedLI`. -/
@[simp]
lemma spaceTimeEmbedLI_apply {d : ℕ} (η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    spaceTimeEmbedLI d (WithLp.toLp 2 (η, ξ)) = spaceTimeEmbed η ξ := by rfl

/-- Continuous linear equivalence `(ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ
(Fin (d + 1))` realizing `Function.uncurry spaceTimeEmbed`. -/
def spaceTimeEmbedCLE (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.trans
    (spaceTimeEmbedLI d).toContinuousLinearEquiv

/-- Evaluation of `spaceTimeEmbedCLE`. -/
@[simp]
lemma spaceTimeEmbedCLE_apply {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceTimeEmbedCLE d p = spaceTimeEmbed p.1 p.2 := by rfl

/-- `Function.uncurry spaceTimeEmbed` is a measurable embedding. -/
lemma measurableEmbedding_spaceTimeEmbed (d : ℕ) :
    MeasurableEmbedding (Function.uncurry (@spaceTimeEmbed d)) := by
  have heq : Function.uncurry (@spaceTimeEmbed d) = spaceTimeEmbedCLE d :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]
  exact (spaceTimeEmbedCLE d).toHomeomorph.measurableEmbedding

/-- `Function.uncurry spaceTimeEmbed` preserves Lebesgue volume between
$\mathbb{R} \times \mathbb{R}^d$ and $\mathbb{R}^{d+1}$. -/
lemma volume_preserving_spaceTimeEmbed (d : ℕ) :
    MeasurePreserving (Function.uncurry (@spaceTimeEmbed d)) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (WithLp.toLp 2 : ℝ × EuclideanSpace ℝ (Fin d) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
      (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin d))
  have h2 : MeasurePreserving (spaceTimeEmbedLI d) volume volume :=
    (spaceTimeEmbedLI d).measurePreserving
  exact h2.comp h1

/-- Continuity of `spacePart`. -/
lemma continuous_spacePart {d : ℕ} : Continuous (@spacePart d) := by
  have heq : (@spacePart d) = fun z ↦ ((spaceTimeEmbedCLE d).symm z).2 := by
    ext z j; rfl
  rw [heq]
  exact continuous_snd.comp (spaceTimeEmbedCLE d).symm.continuous

/-- `Function.uncurry spaceTimeToEuclid4` is a measurable embedding. -/
lemma measurableEmbedding_spaceTimeToEuclid4 :
    MeasurableEmbedding (Function.uncurry spaceTimeToEuclid4) := by
  have heq : Function.uncurry spaceTimeToEuclid4 = Function.uncurry (@spaceTimeEmbed 3) :=
    funext fun ⟨η, ξ⟩ ↦ (spaceTimeEmbed_eq_spaceTimeToEuclid4 η ξ).symm
  rw [heq]
  exact measurableEmbedding_spaceTimeEmbed 3

/-- `Function.uncurry spaceTimeToEuclid4` preserves Lebesgue volume between
$\mathbb{R} \times \mathbb{R}^3$ and $\mathbb{R}^4$. -/
lemma volume_preserving_spaceTimeToEuclid4 :
    MeasurePreserving (Function.uncurry spaceTimeToEuclid4) (volume.prod volume) volume := by
  have heq : Function.uncurry spaceTimeToEuclid4 = Function.uncurry (@spaceTimeEmbed 3) :=
    funext fun ⟨η, ξ⟩ ↦ (spaceTimeEmbed_eq_spaceTimeToEuclid4 η ξ).symm
  rw [heq]
  exact volume_preserving_spaceTimeEmbed 3

/-- `spacePart` recovers the spatial component of `spaceTimeToEuclid4`. -/
@[simp]
lemma spacePart_spaceTimeToEuclid4 (t : ℝ) (x : Euclid3) :
    spacePart (spaceTimeToEuclid4 t x) = x := by
  rw [← spaceTimeEmbed_eq_spaceTimeToEuclid4, spacePart_spaceTimeEmbed]

/-- Reconstructing `z : ℝ⁴` from `z 0` and `spacePart z`. -/
@[simp]
lemma spaceTimeToEuclid4_zero_spacePart (z : EuclideanSpace ℝ (Fin 4)) :
    spaceTimeToEuclid4 (z 0) (spacePart z) = z := by
  rw [← spaceTimeEmbed_eq_spaceTimeToEuclid4, spaceTimeEmbed_zero_spacePart]

/-- Inner product decomposition along `spaceTimeToEuclid4`. -/
lemma inner_spaceTimeToEuclid4 (t η : ℝ) (x ξ : Euclid3) :
    inner ℝ (spaceTimeToEuclid4 t x) (spaceTimeToEuclid4 η ξ) = t * η + inner ℝ x ξ := by
  rw [← spaceTimeEmbed_eq_spaceTimeToEuclid4, ← spaceTimeEmbed_eq_spaceTimeToEuclid4,
    inner_spaceTimeEmbed]

/-- For $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, the $L^2$ Fourier transform agrees a.e.
with the pointwise Fourier integral `𝓕 f`. -/
lemma coeFn_fourier_toLp_eq_of_integrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont_f : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)).locallyIntegrable one_le_two)
    hcont_f.locallyIntegrable fun g hg_diff hg_supp ↦ ?_
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_diff)
  have hψ_apply : ∀ ξ, ψ ξ = (g ξ : ℂ) := fun ξ ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  have hlhs : ∫ ξ, g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      inner ℂ (ψ.toLp 2 volume) (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, hψ_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.real_smul]
  rw [hlhs]
  have hpl : inner ℂ (ψ.toLp 2 volume) (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) =
      inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
    rw [← SchwartzMap.toLp_fourierInv_eq ψ,
      ← Lp.inner_fourier_eq (𝓕⁻ (ψ.toLp 2 volume)) (hf2.toLp f),
      FourierInvPair.fourier_fourierInv_eq]
  rw [hpl, L2.inner_def]
  have hstep1 : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℂ) x)
        ((hf2.toLp f : EuclideanSpace ℝ (Fin d) → ℂ) x) =
      ∫ x, starRingEnd ℂ (𝓕⁻ ψ x) * f x := by
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ ψ).coeFn_toLp 2 volume, hf2.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hstep1]
  have hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (g ξ : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp hg_diff.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left Complex.ofReal_zero)
  have hjoint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g p.2 : ℂ) * (Complex.exp (↑(-2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) * f p.1))
      (volume.prod volume) := by
    have hprod_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖f p.1‖ * ‖(g p.2 : ℂ)‖) (volume.prod volume) :=
      hf1.norm.mul_prod hg_int.norm
    have hcont_g : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ (g ξ : ℂ) :=
      Complex.ofRealCLM.continuous.comp hg_diff.continuous
    have hcont_exp : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner continuous_snd))).mul continuous_const)
    refine hprod_int.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (hcont_g.aestronglyMeasurable.comp_snd).mul
        (hcont_exp.aestronglyMeasurable.mul hf1.aestronglyMeasurable.comp_fst)
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
  have hconj : ∀ x : EuclideanSpace ℝ (Fin d),
      starRingEnd ℂ (𝓕⁻ ψ x) * f x =
        ∫ ξ, (g ξ : ℂ) * (Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * f x) := by
    intro x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have heq_in : (fun ξ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • ψ ξ) =
        fun ξ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) * (g ξ : ℂ) := by
      ext ξ; rw [smul_eq_mul, hψ_apply]
    rw [heq_in, ← integral_conj, ← integral_mul_const]
    congr 1; ext ξ
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, real_inner_comm]
    have hexp : (↑(2 * Real.pi * inner ℝ x ξ) : ℂ) * -Complex.I =
        ↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I := by push_cast; ring
    rw [hexp]; ring
  simp_rw [hconj]
  rw [integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [integral_const_mul, Complex.real_smul, Real.fourier_eq']
  congr 1

/-- For $m \in L^\infty(\mathbb{R}^d)$ and $f \in L^1 \cap L^2(\mathbb{R}^d)$ with
$m \cdot \mathcal{F} f \in L^1(\mathbb{R}^d)$, `Lp.fourierMultiplierCLM` agrees a.e. with
`𝓕⁻ (fun ξ ↦ m ξ * 𝓕 f ξ)`. -/
lemma coeFn_fourierMultiplierCLM_toLp_eq_of_integrable {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : MemLp m ∞ volume)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hmf : Integrable (fun ξ ↦ m ξ * 𝓕 f ξ) volume) :
    (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (hf2.toLp f) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * 𝓕 f ξ) := by
  have hcont_op : Continuous (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 f ξ)) := by
    have hfeq : 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 f ξ) = fun x ↦ 𝓕 (fun ξ ↦ m ξ * 𝓕 f ξ) (-x) :=
      funext fun x ↦ Real.fourierInv_eq_fourier_neg _ x
    rw [hfeq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hmf).comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont_op.locallyIntegrable
    fun g hg_diff hg_supp ↦ ?_
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_diff)
  have hψ_apply : ∀ x, ψ x = (g x : ℂ) := fun x ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hlhs : ∫ x, g x •
      (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (hf2.toLp f) :
        EuclideanSpace ℝ (Fin d) → ℂ) x =
      inner ℂ (ψ.toLp 2 volume) (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (hf2.toLp f)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
    rw [hx, hψ_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.real_smul]
  rw [hlhs, Lp.inner_fourierMultiplierCLM_apply]
  have hfside : ∫ ξ, (hm.toLp m : EuclideanSpace ℝ (Fin d) → ℂ) ξ *
        inner ℂ ((𝓕 (ψ.toLp 2 volume) : Lp ℂ 2 volume) ξ)
          ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) ξ) =
      ∫ ξ, (starRingEnd ℂ (𝓕 ψ ξ)) * (m ξ * 𝓕 f ξ) := by
    refine integral_congr_ae ?_
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [hm.coeFn_toLp, (𝓕 ψ).coeFn_toLp 2 volume,
      coeFn_fourier_toLp_eq_of_integrable hf1 hf2] with ξ h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply]
    ring
  rw [hfside]
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp hg_diff.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left Complex.ofReal_zero)
  have hjoint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g p.1 : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) *
          (m p.2 * 𝓕 f p.2))) (volume.prod volume) := by
    have hprod_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(g p.1 : ℂ)‖ * ‖m p.2 * 𝓕 f p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hmf.norm
    have hcont_g : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ) :=
      Complex.ofRealCLM.continuous.comp hg_diff.continuous
    have hcont_exp : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
    refine hprod_int.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (hcont_g.aestronglyMeasurable.comp_fst).mul
        (hcont_exp.aestronglyMeasurable.mul hmf.aestronglyMeasurable.comp_snd)
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrhs : ∫ x, g x • 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 f ξ) x =
      ∫ x, ∫ ξ, (g x : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
        (m ξ * 𝓕 f ξ)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.fourierInv_eq', Complex.real_smul, ← integral_const_mul]
    rfl
  rw [hrhs, integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hconj : starRingEnd ℂ (𝓕 ψ ξ) =
      ∫ x, (g x : ℂ) * Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    congr 1; ext x
    rw [smul_eq_mul, hψ_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, real_inner_comm]
    have hexp : (↑(-2 * Real.pi * inner ℝ ξ x) : ℂ) * -Complex.I =
        ↑(2 * Real.pi * inner ℝ ξ x) * Complex.I := by push_cast; ring
    rw [hexp, mul_comm]
  rw [hconj, ← integral_mul_const]
  congr 1; ext x; ring

end SpaceTimeIsometryAndFourier

/-! ### Section 2: Trigonometric-Schwartz Polynomials and Slicewise Multipliers -/

section TrigPolySpatialMultipliers

/-- Evaluation of a finite trigonometric-Schwartz polynomial on $\mathbb{T}_T \times \mathbb{R}^d$:
$(t, x) \mapsto \sum_{k \in I} e^{2\pi i k t / T} \varphi_k(x)$. -/
def trigPolyEval {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ I, (fourier k p.1 : ℂ) * φ k p.2

/-- Definitional unfolding of `trigPolyEval`. -/
lemma trigPolyEval_def {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    trigPolyEval T I φ p = ∑ k ∈ I, (fourier k p.1 : ℂ) * φ k p.2 := by rfl

/-- Action of a $d$-dimensional spatial Fourier multiplier $m(\xi)$ on a trigonometric-Schwartz
polynomial on $\mathbb{T}_T \times \mathbb{R}^d$. -/
def trigPolySpatialMultiplier {d : ℕ} (T : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ I, (fourier k p.1 : ℂ) * euclideanFourierMultiplierOp m (φ k) p.2

/-- Definitional unfolding of `trigPolySpatialMultiplier`. -/
lemma trigPolySpatialMultiplier_def {d : ℕ} (T : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    trigPolySpatialMultiplier T m I φ p =
      ∑ k ∈ I, (fourier k p.1 : ℂ) * euclideanFourierMultiplierOp m (φ k) p.2 := by rfl

/-- Action of a $(d+1)$-dimensional space-time Fourier multiplier $M(\eta, \xi)$ on a
trigonometric-Schwartz polynomial on $\mathbb{T}_T \times \mathbb{R}^d$, where mode
$k \in \mathbb{Z}$ acts with spatial symbol $\xi \mapsto M(k / T, \xi)$. -/
def trigPolyMultiplier {d : ℕ} (T : ℝ) (M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ I, (fourier k p.1 : ℂ) *
    euclideanFourierMultiplierOp (fun ξ ↦ M (spaceTimeEmbed ((k : ℝ) / T) ξ)) (φ k) p.2

/-- Definitional unfolding of `trigPolyMultiplier`. -/
lemma trigPolyMultiplier_def {d : ℕ} (T : ℝ) (M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    trigPolyMultiplier T M I φ p =
      ∑ k ∈ I, (fourier k p.1 : ℂ) *
        euclideanFourierMultiplierOp (fun ξ ↦ M (spaceTimeEmbed ((k : ℝ) / T) ξ)) (φ k) p.2 := by
  rfl

/-- Steady-mode ($k = 0$) projection of a trigonometric-Schwartz polynomial on
$\mathbb{T}_T \times \mathbb{R}^d$. -/
def trigPolySteadyEval {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  if (0 : ℤ) ∈ I then φ 0 p.2 else 0

/-- Definitional unfolding of `trigPolySteadyEval`. -/
lemma trigPolySteadyEval_def {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    trigPolySteadyEval T I φ p = if (0 : ℤ) ∈ I then φ 0 p.2 else 0 := by rfl

private lemma euclideanFourierMultiplierOp_smul_right {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (c : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp m (c • φ) = c • euclideanFourierMultiplierOp m φ := by
  ext x
  rw [euclideanFourierMultiplierOp_apply, Pi.smul_apply, smul_eq_mul,
    euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [FourierSMul.fourier_smul, smul_apply, smul_eq_mul, Circle.smul_def]
  rw [← integral_const_mul]
  congr 1; ext ξ; ring

private lemma euclideanFourierMultiplierOp_add_right {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    {φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (h₁ : Integrable (fun ξ ↦ m ξ * 𝓕 φ₁ ξ) volume)
    (h₂ : Integrable (fun ξ ↦ m ξ * 𝓕 φ₂ ξ) volume) :
    euclideanFourierMultiplierOp m (φ₁ + φ₂) =
      euclideanFourierMultiplierOp m φ₁ + euclideanFourierMultiplierOp m φ₂ := by
  ext x
  rw [euclideanFourierMultiplierOp_apply, Pi.add_apply, euclideanFourierMultiplierOp_apply,
    euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hint (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (hφ : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume) :
      Integrable (fun ξ ↦ Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 φ ξ)) volume := by
    refine hφ.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable).smul hφ.aestronglyMeasurable
    · simp [Circle.smul_def, Circle.norm_coe]
  rw [← integral_add (hint φ₁ h₁) (hint φ₂ h₂)]
  congr 1; ext ξ
  simp only [FourierAdd.fourier_add, add_apply, Circle.smul_def, smul_eq_mul]
  ring

private lemma euclideanFourierMultiplierOp_finset_sum_right {d : ℕ} {ι : Type*}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (s : Finset ι)
    (φ : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hint : ∀ i ∈ s, Integrable (fun ξ ↦ m ξ * 𝓕 (φ i) ξ) volume) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanFourierMultiplierOp m (∑ i ∈ s, φ i) x =
      ∑ i ∈ s, euclideanFourierMultiplierOp m (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, euclideanFourierMultiplierOp_apply,
        Real.fourierInv_eq]
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int : Integrable (fun ξ ↦ m ξ * 𝓕 (φ a) ξ) volume :=
        hint a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ξ ↦ m ξ * 𝓕 (∑ i ∈ s, φ i) ξ) volume := by
        have hfs : 𝓕 (∑ i ∈ s, φ i) = ∑ i ∈ s, 𝓕 (φ i) :=
          map_sum (SchwartzMap.fourierTransformCLM ℂ) φ s
        have heq : (fun ξ ↦ m ξ * 𝓕 (∑ i ∈ s, φ i) ξ) =
            fun ξ ↦ ∑ i ∈ s, m ξ * 𝓕 (φ i) ξ := by
          ext ξ
          rw [hfs, sum_apply, Finset.mul_sum]
        rw [heq]
        exact integrable_finsetSum s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
      rw [euclideanFourierMultiplierOp_add_right ha_int hs_int, Pi.add_apply,
        ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)]

/-- Continuity of `trigPolyEval T I φ` on $\mathbb{T}_T \times \mathbb{R}^d$. -/
lemma continuous_trigPolyEval {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Continuous (trigPolyEval T I φ) :=
  continuous_finsetSum I fun k _ ↦
    ((fourier k).continuous.comp continuous_fst).mul
      ((φ k).continuous.comp continuous_snd)

/-- Every trigonometric-Schwartz polynomial belongs to $L^q(\mathbb{T}_T \times \mathbb{R}^d)$
for every $T > 0$, $d \in \mathbb{N}$, and $q \ge 1$. -/
lemma memLp_trigPolyEval {d : ℕ} (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (trigPolyEval T I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hm_eval : Measurable fun p ↦ ‖trigPolyEval T I φ p‖ₑ ^ q :=
    (continuous_trigPolyEval T I φ).measurable.eNorm.pow_const q
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_trigPolyEval T I φ).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le,
    MeasureTheory.lintegral_prod _ hm_eval.aemeasurable]
  let S : ℝ≥0∞ :=
    ∑ k ∈ I, eLpNorm (φ k : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume
  have hslice_le : ∀ t : AddCircle T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolyEval T I φ (t, x)‖ₑ ^ q) ≤ S ^ q := by
    intro t
    have hcont_t : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ trigPolyEval T I φ (t, x) :=
      (continuous_trigPolyEval T I φ).comp (continuous_const.prodMk continuous_id)
    have hsub : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖trigPolyEval T I φ (t, x)‖ₑ ≤ ∑ k ∈ I, ‖φ k x‖ₑ := fun x ↦ by
      rw [trigPolyEval_def]
      calc ‖∑ k ∈ I, (fourier k t : ℂ) * φ k x‖ₑ
          ≤ ∑ k ∈ I, ‖(fourier k t : ℂ) * φ k x‖ₑ := eNorm_sum_le _ _
        _ = ∑ k ∈ I, ‖φ k x‖ₑ := Finset.sum_congr rfl fun k _ ↦ by
            rw [eNorm_mul, fourier_apply, ← ofReal_norm, Circle.norm_coe,
              ENNReal.ofReal_one, one_mul]
    have hnorm : eLpNorm (fun x ↦ trigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume ≤ S := by
      calc eLpNorm (fun x ↦ trigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume
          ≤ eLpNorm (fun x ↦ ∑ k ∈ I, ‖φ k x‖) (ENNReal.ofReal q) volume := by
            refine eLpNorm_mono_eNorm hcont_t.aestronglyMeasurable fun x ↦ ?_
            refine (hsub x).trans (le_of_eq ?_)
            rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
            exact Finset.sum_congr rfl fun _ _ ↦ (ofReal_norm _).symm
        _ ≤ ∑ k ∈ I, eLpNorm (fun x ↦ ‖φ k x‖) (ENNReal.ofReal q) volume := by
            have hsum_fn : (fun x ↦ ∑ k ∈ I, ‖φ k x‖) = ∑ k ∈ I, fun x ↦ ‖φ k x‖ := by
              ext x
              exact (Finset.sum_apply x I (fun k (y : EuclideanSpace ℝ (Fin d)) ↦ ‖φ k y‖)).symm
            rw [hsum_fn]
            exact eLpNorm_sum_le hp1
        _ = S := Finset.sum_congr rfl fun k _ ↦
            eLpNorm_norm (φ k) (φ k).continuous.aestronglyMeasurable
    have hrpow : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolyEval T I φ (t, x)‖ₑ ^ q) =
        (eLpNorm (fun x ↦ trigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont_t.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    rw [hrpow]
    exact ENNReal.rpow_le_rpow hnorm hq0.le
  have hS_lt : S < ⊤ :=
    ENNReal.sum_lt_top.2 fun k _ ↦ ((φ k).memLp (ENNReal.ofReal q) volume).eLpNorm_lt_top
  have hint_le : (∫⁻ t : AddCircle T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolyEval T I φ (t, x)‖ₑ ^ q
        ∂volume ∂(@AddCircle.haarAddCircle T _)) ≤ S ^ q := by
    calc _ ≤ ∫⁻ _t : AddCircle T, S ^ q ∂(@AddCircle.haarAddCircle T _) :=
            lintegral_mono hslice_le
      _ = S ^ q := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / q)).trans_lt
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]; exact hS_lt)

/-- Slicewise $L^q(\mathbb{T}_T \times \mathbb{R}^d)$ bound for a $d$-dimensional Euclidean Fourier
multiplier acting on trigonometric-Schwartz polynomials. -/
theorem memLp_and_lpNorm_trigPolySpatialMultiplier_le {d : ℕ} (T : ℝ) [Fact (0 < T)] {q C : ℝ}
    (hq : 1 ≤ q) {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q q C m)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (trigPolySpatialMultiplier T m I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      lpNorm (trigPolySpatialMultiplier T m I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        C * lpNorm (trigPolyEval T I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨hC0, hm_op⟩ := isEuclideanLpMultiplier_iff.1 hm
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcont_k : ∀ k : ℤ, Continuous (euclideanFourierMultiplierOp m (φ k)) := fun k ↦ by
    have hfeq : euclideanFourierMultiplierOp m (φ k) =
        fun x ↦ 𝓕 (fun ξ ↦ m ξ * 𝓕 (φ k) ξ) (-x) :=
      funext fun x ↦ by rw [euclideanFourierMultiplierOp_apply, Real.fourierInv_eq_fourier_neg]
    rw [hfeq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hm_op (φ k)).1).comp continuous_neg
  have hcont : Continuous (trigPolySpatialMultiplier T m I φ) :=
    continuous_finsetSum I fun k _ ↦
      ((fourier k).continuous.comp continuous_fst).mul
        ((hcont_k k).comp continuous_snd)
  have hslice_eq : ∀ t : AddCircle T,
      let ψt : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ k ∈ I, (fourier k t : ℂ) • φ k
      (fun x ↦ trigPolyEval T I φ (t, x)) = (ψt : EuclideanSpace ℝ (Fin d) → ℂ) ∧
      (fun x ↦ trigPolySpatialMultiplier T m I φ (t, x)) = euclideanFourierMultiplierOp m ψt := by
    intro t ψt
    refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
    · simp [trigPolyEval_def, ψt, sum_apply, smul_apply, smul_eq_mul]
    · have hint : ∀ k ∈ I,
          Integrable (fun ξ ↦ m ξ * 𝓕 ((fourier k t : ℂ) • φ k) ξ) volume :=
        fun k _ ↦ by
          have heq : (fun ξ ↦ m ξ * 𝓕 ((fourier k t : ℂ) • φ k) ξ) =
              fun ξ ↦ (fourier k t : ℂ) * (m ξ * 𝓕 (φ k) ξ) := by
            ext ξ; simp only [FourierSMul.fourier_smul, smul_apply, smul_eq_mul]; ring
          rw [heq]
          exact (hm_op (φ k)).1.const_mul _
      rw [trigPolySpatialMultiplier_def,
        euclideanFourierMultiplierOp_finset_sum_right I _ hint x]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [euclideanFourierMultiplierOp_smul_right, Pi.smul_apply, smul_eq_mul]
  have hslice_eLp : ∀ t : AddCircle T,
      eLpNorm (fun x ↦ trigPolySpatialMultiplier T m I φ (t, x)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ trigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume := by
    intro t
    let ψt : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ k ∈ I, (fourier k t : ℂ) • φ k
    have ⟨h1, h2⟩ := hslice_eq t
    rw [h1, h2]
    have hbd := (hm_op ψt).2.2
    have hfin1 : eLpNorm (euclideanFourierMultiplierOp m ψt) (ENNReal.ofReal q) volume ≠ ⊤ :=
      (hm_op ψt).2.1.eLpNorm_lt_top.ne
    have hfin2 :
        eLpNorm (ψt : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume ≠ ⊤ :=
      (ψt.memLp (ENNReal.ofReal q) volume).eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal hbd
  have hslice_lint : ∀ t : AddCircle T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolySpatialMultiplier T m I φ (t, x)‖ₑ ^ q) ≤
        ENNReal.ofReal C ^ q *
          (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolyEval T I φ (t, x)‖ₑ ^ q) := by
    intro t
    have hmeas1 :
        AEStronglyMeasurable (fun x ↦ trigPolySpatialMultiplier T m I φ (t, x)) volume :=
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (fun x ↦ trigPolyEval T I φ (t, x)) volume :=
      ((continuous_trigPolyEval T I φ).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hpow := ENNReal.rpow_le_rpow (hslice_eLp t) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas2,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow
  have heLp_le :
      eLpNorm (trigPolySpatialMultiplier T m I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C *
          eLpNorm (trigPolyEval T I φ) (ENNReal.ofReal q)
            ((@AddCircle.haarAddCircle T _).prod
              (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_trigPolyEval T I φ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le,
      MeasureTheory.lintegral_prod _ (hcont.measurable.eNorm.pow_const q).aemeasurable,
      MeasureTheory.lintegral_prod _
        ((continuous_trigPolyEval T I φ).measurable.eNorm.pow_const q).aemeasurable]
    have hint : (∫⁻ t : AddCircle T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖trigPolySpatialMultiplier T m I φ (t, x)‖ₑ ^ q ∂volume
          ∂(@AddCircle.haarAddCircle T _)) ≤
        ENNReal.ofReal C ^ q * ∫⁻ t : AddCircle T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖trigPolyEval T I φ (t, x)‖ₑ ^ q ∂volume ∂(@AddCircle.haarAddCircle T _) := by
      have hm_in : Measurable fun t : AddCircle T ↦
          ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolyEval T I φ (t, x)‖ₑ ^ q :=
        ((continuous_trigPolyEval T I φ).measurable.eNorm.pow_const q).lintegral_prod_right'
      rw [← lintegral_const_mul _ hm_in]
      exact lintegral_mono hslice_lint
    calc _ ≤ (ENNReal.ofReal C ^ q * ∫⁻ t : AddCircle T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖trigPolyEval T I φ (t, x)‖ₑ ^ q ∂volume ∂(@AddCircle.haarAddCircle T _)) ^
              (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal C * (∫⁻ t : AddCircle T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖trigPolyEval T I φ (t, x)‖ₑ ^ q ∂volume ∂(@AddCircle.haarAddCircle T _)) ^
            (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q),
            ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hmem_in : MemLp (trigPolyEval T I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    memLp_trigPolyEval T hq I φ
  have hmem_out : MemLp (trigPolySpatialMultiplier T m I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_in.eLpNorm_lt_top)
  refine ⟨hmem_out, ?_⟩
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_in.eLpNorm_lt_top).ne heLp_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

private lemma integral_haarAddCircle_fourier (T : ℝ) [Fact (0 < T)] (k : ℤ) :
    ∫ t : AddCircle T, (fourier k t : ℂ) ∂(@AddCircle.haarAddCircle T _) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have horth := (@orthonormal_fourier T _).2 (Ne.symm hk)
    dsimp only at horth
    rw [L2.inner_def] at horth
    have heq : (∫ t : AddCircle T,
          inner ℂ ((fourierLp (T := T) 2 0 : AddCircle T → ℂ) t)
            ((fourierLp (T := T) 2 k : AddCircle T → ℂ) t)
          ∂(@AddCircle.haarAddCircle T _)) =
        ∫ t : AddCircle T, (fourier k t : ℂ)
          ∂(@AddCircle.haarAddCircle T _) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := T) 2 0,
        coeFn_fourierLp (T := T) 2 k] with t h0 hk'
      rw [h0, hk', RCLike.inner_apply, fourier_zero]
      simp
    exact heq.symm.trans horth

/-- $L^q(\mathbb{T}_T \times \mathbb{R}^d)$ boundedness (with norm $1$) of the steady-mode
projection `trigPolySteadyEval`. -/
theorem memLp_and_lpNorm_trigPolySteadyEval_le {d : ℕ} (T : ℝ) [Fact (0 < T)] {q : ℝ}
    (hq : 1 ≤ q) (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (trigPolySteadyEval T I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      lpNorm (trigPolySteadyEval T I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        lpNorm (trigPolyEval T I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hcont : Continuous (trigPolySteadyEval T I φ) := by
    by_cases h0 : (0 : ℤ) ∈ I
    · have heq : trigPolySteadyEval T I φ = fun p ↦ φ 0 p.2 :=
        funext fun p ↦ by simp [trigPolySteadyEval_def, h0]
      rw [heq]; exact (φ 0).continuous.comp continuous_snd
    · have heq : trigPolySteadyEval T I φ = 0 :=
        funext fun p ↦ by simp [trigPolySteadyEval_def, h0]
      rw [heq]; exact continuous_const
  have havg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ t : AddCircle T, trigPolyEval T I φ (t, x) ∂(@AddCircle.haarAddCircle T _) =
        trigPolySteadyEval T I φ (0, x) := by
    intro x
    have hsum : ∫ t : AddCircle T, ∑ k ∈ I, (fourier k t : ℂ) * φ k x
        ∂(@AddCircle.haarAddCircle T _) =
        ∑ k ∈ I, ∫ t : AddCircle T, (fourier k t : ℂ) * φ k x
          ∂(@AddCircle.haarAddCircle T _) :=
      integral_finsetSum I fun k _ ↦
        ((fourier k).continuous.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [show (fun t ↦ trigPolyEval T I φ (t, x)) = fun t ↦ ∑ k ∈ I, (fourier k t : ℂ) * φ k x
      from rfl, hsum]
    have hterm : ∀ k ∈ I,
        (∫ t : AddCircle T, (fourier k t : ℂ) * φ k x ∂(@AddCircle.haarAddCircle T _)) =
          if k = 0 then φ 0 x else 0 := fun k _ ↦ by
      rw [integral_mul_const, integral_haarAddCircle_fourier]
      split_ifs with hk
      · subst hk; rw [one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', trigPolySteadyEval_def]
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖trigPolySteadyEval T I φ (0, x)‖ₑ ^ q ≤
        ∫⁻ t : AddCircle T, ‖trigPolyEval T I φ (t, x)‖ₑ ^ q
          ∂(@AddCircle.haarAddCircle T _) := by
    intro x
    have hmeas_x : AEStronglyMeasurable (fun t ↦ trigPolyEval T I φ (t, x))
        (@AddCircle.haarAddCircle T _) :=
      ((continuous_trigPolyEval T I φ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hnorm_le : ‖trigPolySteadyEval T I φ (0, x)‖ₑ ≤
        eLpNorm (fun t ↦ trigPolyEval T I φ (t, x)) 1 (@AddCircle.haarAddCircle T _) := by
      rw [← havg x, eLpNorm_one_eq_lintegral_eNorm hmeas_x]
      exact eNorm_integral_le_lintegral_eNorm _
    have hexp : eLpNorm (fun t ↦ trigPolyEval T I φ (t, x)) 1 (@AddCircle.haarAddCircle T _) ≤
        eLpNorm (fun t ↦ trigPolyEval T I φ (t, x)) (ENNReal.ofReal q)
          (@AddCircle.haarAddCircle T _) :=
      eLpNorm_le_eLpNorm_of_exponent_le hp1
    have hpow := ENNReal.rpow_le_rpow (hnorm_le.trans hexp) hq0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_x,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one] at hpow
    exact hpow
  have heLp_le : eLpNorm (trigPolySteadyEval T I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
      eLpNorm (trigPolyEval T I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have hm_eval : Measurable fun p ↦ ‖trigPolyEval T I φ p‖ₑ ^ q :=
      (continuous_trigPolyEval T I φ).measurable.eNorm.pow_const q
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_trigPolyEval T I φ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le,
      MeasureTheory.lintegral_prod _ (hcont.measurable.eNorm.pow_const q).aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_eval.aemeasurable]
    have hconst : (∫⁻ t : AddCircle T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖trigPolySteadyEval T I φ (t, x)‖ₑ ^ q ∂volume ∂(@AddCircle.haarAddCircle T _)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolySteadyEval T I φ (0, x)‖ₑ ^ q := by
      have heq : ∀ t : AddCircle T,
          (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolySteadyEval T I φ (t, x)‖ₑ ^ q) =
            ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖trigPolySteadyEval T I φ (0, x)‖ₑ ^ q := fun t ↦
        lintegral_congr fun x ↦ by simp [trigPolySteadyEval_def]
      simp_rw [heq]
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst]
    exact ENNReal.rpow_le_rpow (lintegral_mono hpt_le) (by positivity)
  have hmem_in : MemLp (trigPolyEval T I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    memLp_trigPolyEval T hq I φ
  refine ⟨heLp_le.trans_lt hmem_in.eLpNorm_lt_top, ?_⟩
  exact ENNReal.toReal_mono hmem_in.eLpNorm_lt_top.ne heLp_le

end TrigPolySpatialMultipliers

end PaperLib.Analysis.StokesOseenExterior
