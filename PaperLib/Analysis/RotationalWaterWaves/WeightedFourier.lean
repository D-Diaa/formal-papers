/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted Fourier $L^1$ Banach Spaces $W_m(E)$

This file develops the weighted Fourier $L^1$ Banach spaces
$$W_m(E) := L^1\bigl(\mathbb{R}, E; (1 + |k|)^m\,dk\bigr)$$
used to close the Groves--Wahlén small-amplitude solitary wave contraction mapping.

We establish the basic $L^1$ API, bounded embeddings $W_{m_2}(E) \hookrightarrow W_{m_1}(E)$,
pointwise operator and scalar multipliers (including frequency differentiation $2\pi i k$ and
decay-boosting multipliers), the inverse Fourier transform $\mathcal{F}^{-1} : W_m(E) \to
C^m_0(\mathbb{R}, E)$ with uniform derivative bounds and Riemann--Lebesgue decay, and the evenness
and Hermitian-symmetry reflections `wfReflect` and `wfConjReflect`.
-/

public section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped FourierTransform NNReal ENNReal Real

namespace WaterWave

/-! ### Weighted Measure and Banach Space $W_m(E)$ -/

/-- The polynomial weight $k \mapsto (1 + |k|)^m$ as a nonnegative real function. -/
noncomputable def wfWeight (m : ℕ) (k : ℝ) : ℝ≥0 :=
  ⟨(1 + |k|) ^ m, by positivity⟩

@[fun_prop]
lemma continuous_wfWeight (m : ℕ) : Continuous (wfWeight m) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma measurable_wfWeight (m : ℕ) : Measurable (wfWeight m) :=
  (continuous_wfWeight m).measurable

lemma wfWeight_coe (m : ℕ) (k : ℝ) : (wfWeight m k : ℝ) = (1 + |k|) ^ m := by
  unfold wfWeight; rfl

lemma wfWeight_pos (m : ℕ) (k : ℝ) : (0 : ℝ) < wfWeight m k := by
  rw [wfWeight_coe]; positivity

lemma one_le_wfWeight (m : ℕ) (k : ℝ) : (1 : ℝ) ≤ wfWeight m k := by
  rw [wfWeight_coe]
  exact one_le_pow₀ (by linarith [abs_nonneg k])

lemma wfWeight_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : ℝ) :
    (wfWeight m₁ k : ℝ) ≤ wfWeight m₂ k := by
  simp only [wfWeight_coe]
  exact pow_le_pow_right₀ (by linarith [abs_nonneg k]) h

lemma wfWeight_submul (m : ℕ) (t u : ℝ) :
    (wfWeight m (t + u) : ℝ) ≤ wfWeight m t * wfWeight m u := by
  simp only [wfWeight_coe, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have htri : |t + u| ≤ |t| + |u| := abs_add_le t u
  have hprod : 0 ≤ |t| * |u| := by positivity
  nlinarith

lemma wfWeight_neg (m : ℕ) (k : ℝ) : wfWeight m (-k) = wfWeight m k := by
  ext; simp [wfWeight_coe, abs_neg]

/-- The weighted Lebesgue measure $(1 + |k|)^m\,dk$ on $\mathbb{R}$. -/
noncomputable def wfMeas (m : ℕ) : Measure ℝ :=
  volume.withDensity fun k ↦ (wfWeight m k : ℝ≥0∞)

lemma wfMeas_def (m : ℕ) :
    wfMeas m = volume.withDensity fun k ↦ (wfWeight m k : ℝ≥0∞) := by
  unfold wfMeas; rfl

/-- The weighted Fourier $L^1$ Banach space $W_m(E) = L^1(\mathbb{R}, E; (1 + |k|)^m\,dk)$. -/
noncomputable abbrev WeightedFourier (E : Type*) [NormedAddCommGroup E] (m : ℕ) :=
  Lp E 1 (wfMeas m)

/-- The weighted measure `wfMeas m` has the exact same null sets as Lebesgue measure. -/
theorem ae_wfMeas_iff {m : ℕ} {p : ℝ → Prop} :
    (∀ᵐ k ∂wfMeas m, p k) ↔ ∀ᵐ k ∂volume, p k := by
  rw [wfMeas_def, ae_withDensity_iff (measurable_wfWeight m).coe_nnreal_ennreal]
  refine ⟨fun h ↦ h.mono fun k hk ↦ hk ?_, fun h ↦ h.mono fun k hk _ ↦ hk⟩
  exact ENNReal.coe_ne_zero.mpr (by exact_mod_cast (wfWeight_pos m k).ne')

section BasicGroup

variable {E : Type*} [NormedAddCommGroup E]

theorem wf_integrable_wfMeas {m : ℕ} (f : WeightedFourier E m) :
    Integrable (fun k ↦ f k) (wfMeas m) :=
  L1.integrable_coeFn f

theorem wf_ext_ae {m : ℕ} {f g : WeightedFourier E m}
    (h : (fun k ↦ f k) =ᵐ[volume] fun k ↦ g k) : f = g :=
  Lp.ext (ae_wfMeas_iff.mpr h)

theorem wf_add_ae {m : ℕ} (f g : WeightedFourier E m) :
    (fun k ↦ (f + g) k) =ᵐ[volume] fun k ↦ f k + g k :=
  ae_wfMeas_iff.mp (Lp.coeFn_add f g)

theorem wf_sub_ae {m : ℕ} (f g : WeightedFourier E m) :
    (fun k ↦ (f - g) k) =ᵐ[volume] fun k ↦ f k - g k :=
  ae_wfMeas_iff.mp (Lp.coeFn_sub f g)

theorem wf_neg_ae {m : ℕ} (f : WeightedFourier E m) :
    (fun k ↦ (-f) k) =ᵐ[volume] fun k ↦ -(f k) :=
  ae_wfMeas_iff.mp (Lp.coeFn_neg f)

theorem wf_zero_ae {m : ℕ} :
    (fun k ↦ (0 : WeightedFourier E m) k) =ᵐ[volume] fun _ ↦ (0 : E) :=
  ae_wfMeas_iff.mp (Lp.coeFn_zero E 1 (wfMeas m))

end BasicGroup

section BasicSpace

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

theorem wf_smul_ae {m : ℕ} (c : ℂ) (f : WeightedFourier E m) :
    (fun k ↦ (c • f) k) =ᵐ[volume] fun k ↦ c • f k :=
  ae_wfMeas_iff.mp (Lp.coeFn_smul c f)

theorem integrable_wfMeas_iff {m : ℕ} {f : ℝ → E} :
    Integrable f (wfMeas m) ↔ Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume := by
  simpa only [wfMeas_def, wfWeight_coe] using
    integrable_withDensity_iff_integrable_coe_smul (μ := volume) (measurable_wfWeight m) (g := f)

omit [NormedSpace ℂ E] in
theorem wf_norm_eq {m : ℕ} (f : WeightedFourier E m) :
    ‖f‖ = ∫ k, (1 + |k|) ^ m * ‖f k‖ := by
  let g : ℝ → ℝ := fun k ↦ ‖f k‖
  calc ‖f‖ = ∫ k, g k ∂wfMeas m := L1.norm_eq_integral_norm f
    _ = ∫ k, wfWeight m k • g k ∂volume := by
        rw [wfMeas_def, integral_withDensity_eq_integral_smul (measurable_wfWeight m)]
    _ = ∫ k, (1 + |k|) ^ m * ‖f k‖ := by
        simp only [g, NNReal.smul_def, smul_eq_mul, wfWeight_coe]

theorem wf_integrable_weight_smul {m : ℕ} (f : WeightedFourier E m) :
    Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume :=
  integrable_wfMeas_iff.mp (wf_integrable_wfMeas f)

theorem wf_integrable_weight_mul_norm {m : ℕ} (f : WeightedFourier E m) :
    Integrable (fun k ↦ (1 + |k|) ^ m * ‖f k‖) volume := by
  have h := (wf_integrable_weight_smul f).norm
  refine h.congr (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem wf_aestronglyMeasurable {m : ℕ} (f : WeightedFourier E m) :
    AEStronglyMeasurable (fun k ↦ f k) volume := by
  have h := (wf_integrable_weight_smul f).aestronglyMeasurable
  have hinv : Continuous fun k : ℝ ↦ ((1 + |k|) ^ m)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun k ↦ (wfWeight_pos m k).ne'
  refine (hinv.aestronglyMeasurable.smul h).congr (ae_of_all _ fun k ↦ ?_)
  change ((1 + |k|) ^ m)⁻¹ • (1 + |k|) ^ m • f k = f k
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem wf_integrable {m : ℕ} (f : WeightedFourier E m) :
    Integrable (fun k ↦ f k) volume := by
  refine (wf_integrable_weight_mul_norm f).mono' (wf_aestronglyMeasurable f)
    (ae_of_all _ fun k ↦ ?_)
  calc ‖f k‖ = 1 * ‖f k‖ := (one_mul _).symm
    _ ≤ (1 + |k|) ^ m * ‖f k‖ :=
      mul_le_mul_of_nonneg_right (one_le_wfWeight m k) (norm_nonneg _)

theorem wf_integrable_pow_norm {m : ℕ} (f : WeightedFourier E m) {j : ℕ} (hj : j ≤ m) :
    Integrable (fun k ↦ ‖k‖ ^ j * ‖f k‖) volume := by
  refine (wf_integrable_weight_mul_norm f).mono'
    (((by fun_prop : Continuous fun k : ℝ ↦ ‖k‖ ^ j).aestronglyMeasurable).mul
      (wf_aestronglyMeasurable f).norm) (ae_of_all _ fun k ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hk : ‖k‖ ^ j ≤ (1 + |k|) ^ m := by
    calc ‖k‖ ^ j = |k| ^ j := by rw [Real.norm_eq_abs]
      _ ≤ (1 + |k|) ^ j := pow_le_pow_left₀ (abs_nonneg k) (by linarith) j
      _ ≤ (1 + |k|) ^ m := wfWeight_mono hj k
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- Construct an element of `WeightedFourier E m` from a function with `(1 + |k|)^m • f k ∈ L¹`. -/
noncomputable def wfOfIntegrable {m : ℕ} {f : ℝ → E}
    (hf : Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume) : WeightedFourier E m :=
  (integrable_wfMeas_iff.mpr hf).toL1 f

theorem wfOfIntegrable_ae_eq {m : ℕ} {f : ℝ → E}
    (hf : Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume) :
    (fun k ↦ wfOfIntegrable hf k) =ᵐ[volume] f :=
  ae_wfMeas_iff.mp (integrable_wfMeas_iff.mpr hf).coeFn_toL1

theorem wfOfIntegrable_norm {m : ℕ} {f : ℝ → E}
    (hf : Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume) :
    ‖wfOfIntegrable hf‖ = ∫ k, (1 + |k|) ^ m * ‖f k‖ := by
  rw [wf_norm_eq]
  refine integral_congr_ae ?_
  filter_upwards [wfOfIntegrable_ae_eq hf] with k hk
  rw [hk]

/-! ### Embeddings and Pointwise Operator Multipliers -/

private lemma wfEmbed_integrable {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : WeightedFourier E m₂) :
    Integrable (fun k ↦ (1 + |k|) ^ m₁ • f k) volume := by
  refine (wf_integrable_weight_mul_norm f).mono'
    (((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ m₁).aestronglyMeasurable).smul
      (wf_aestronglyMeasurable f)) (ae_of_all _ fun k ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (wfWeight_mono h k) (norm_nonneg _)

/-- Continuous embedding `W_{m₂}(E) →L[ℂ] W_{m₁}(E)` for `m₁ ≤ m₂`, of norm `≤ 1`. -/
noncomputable def wfEmbed {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    WeightedFourier E m₂ →L[ℂ] WeightedFourier E m₁ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ wfOfIntegrable (wfEmbed_integrable h f)
      map_add' := fun f g ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfEmbed_integrable h (f + g)),
          wfOfIntegrable_ae_eq (wfEmbed_integrable h f),
          wfOfIntegrable_ae_eq (wfEmbed_integrable h g), wf_add_ae f g,
          wf_add_ae (wfOfIntegrable (wfEmbed_integrable h f))
            (wfOfIntegrable (wfEmbed_integrable h g))] with k h1 h2 h3 h4 h5
        rw [h1, h4, h5, h2, h3]
      map_smul' := fun c f ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfEmbed_integrable h (c • f)),
          wfOfIntegrable_ae_eq (wfEmbed_integrable h f), wf_smul_ae c f,
          wf_smul_ae c (wfOfIntegrable (wfEmbed_integrable h f))] with k h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, h4, h2] }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, wfOfIntegrable_norm, wf_norm_eq]
      refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ by positivity)
        (wf_integrable_weight_mul_norm f) (ae_of_all _ fun k ↦ ?_)
      exact mul_le_mul_of_nonneg_right (wfWeight_mono h k) (norm_nonneg _)

theorem wfEmbed_ae_eq {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : WeightedFourier E m₂) :
    (fun k ↦ wfEmbed h f k) =ᵐ[volume] fun k ↦ f k :=
  wfOfIntegrable_ae_eq (wfEmbed_integrable h f)

theorem norm_wfEmbed_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : WeightedFourier E m₂) :
    ‖wfEmbed h f‖ ≤ ‖f‖ := by
  have h1 : ‖wfEmbed (E := E) h‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖wfEmbed h f‖ ≤ ‖wfEmbed (E := E) h‖ * ‖f‖ := (wfEmbed h).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma wfMulOp_integrable {m d : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂))
    (hT_meas : ∀ f : ℝ → E₁, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun k ↦ T k (f k)) volume)
    (C : ℝ) (hT_bd : ∀ k, ‖T k‖ ≤ C * (1 + |k|) ^ d)
    (f : WeightedFourier E₁ (m + d)) :
    Integrable (fun k ↦ (1 + |k|) ^ m • T k (f k)) volume := by
  refine ((wf_integrable_weight_mul_norm f).const_mul C).mono'
    (((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ m).aestronglyMeasurable).smul
      (hT_meas (fun k ↦ f k) (wf_aestronglyMeasurable f))) (ae_of_all _ fun k ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 + |k|) ^ m * ‖T k (f k)‖
      ≤ (1 + |k|) ^ m * (‖T k‖ * ‖f k‖) :=
        mul_le_mul_of_nonneg_left ((T k).le_opNorm _) (by positivity)
    _ ≤ (1 + |k|) ^ m * (C * (1 + |k|) ^ d * ‖f k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hT_bd k) (norm_nonneg _)) (by positivity)
    _ = C * ((1 + |k|) ^ (m + d) * ‖f k‖) := by rw [pow_add]; ring

/-- Pointwise action of a bounded operator family `T : ℝ → (E₁ →L[ℂ] E₂)` with polynomial growth
`‖T k‖ ≤ C * (1 + |k|)^d` as a bounded linear operator `W_{m+d}(E₁) →L[ℂ] W_m(E₂)`. -/
noncomputable def wfMulOp {m d : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂))
    (hT_meas : ∀ f : ℝ → E₁, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun k ↦ T k (f k)) volume)
    (C : ℝ) (_hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C * (1 + |k|) ^ d) :
    WeightedFourier E₁ (m + d) →L[ℂ] WeightedFourier E₂ m :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ wfOfIntegrable (wfMulOp_integrable T hT_meas C hT_bd f)
      map_add' := fun f g ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd (f + g)),
          wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd f),
          wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd g),
          wf_add_ae f g,
          wf_add_ae (wfOfIntegrable (wfMulOp_integrable T hT_meas C hT_bd f))
            (wfOfIntegrable (wfMulOp_integrable T hT_meas C hT_bd g))] with k h1 h2 h3 h4 h5
        rw [h1, h4, map_add, h5, h2, h3]
      map_smul' := fun c f ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd (c • f)),
          wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd f),
          wf_smul_ae c f,
          wf_smul_ae c (wfOfIntegrable (wfMulOp_integrable T hT_meas C hT_bd f))] with
            k h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, map_smul, h4, h2] }
    C fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [wfOfIntegrable_norm, wf_norm_eq, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ by positivity)
        ((wf_integrable_weight_mul_norm f).const_mul C) (ae_of_all _ fun k ↦ ?_)
      calc (1 + |k|) ^ m * ‖T k (f k)‖
          ≤ (1 + |k|) ^ m * (‖T k‖ * ‖f k‖) :=
            mul_le_mul_of_nonneg_left ((T k).le_opNorm _) (by positivity)
        _ ≤ (1 + |k|) ^ m * (C * (1 + |k|) ^ d * ‖f k‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hT_bd k) (norm_nonneg _)) (by positivity)
        _ = C * ((1 + |k|) ^ (m + d) * ‖f k‖) := by rw [pow_add]; ring

theorem wfMulOp_ae_eq {m d : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂))
    (hT_meas : ∀ f : ℝ → E₁, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun k ↦ T k (f k)) volume)
    (C : ℝ) (hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C * (1 + |k|) ^ d)
    (f : WeightedFourier E₁ (m + d)) :
    (fun k ↦ wfMulOp T hT_meas C hC hT_bd f k) =ᵐ[volume] fun k ↦ T k (f k) :=
  wfOfIntegrable_ae_eq (wfMulOp_integrable T hT_meas C hT_bd f)

theorem norm_wfMulOp_le {m d : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂))
    (hT_meas : ∀ f : ℝ → E₁, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun k ↦ T k (f k)) volume)
    (C : ℝ) (hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C * (1 + |k|) ^ d)
    (f : WeightedFourier E₁ (m + d)) :
    ‖wfMulOp T hT_meas C hC hT_bd f‖ ≤ C * ‖f‖ := by
  have h1 : ‖wfMulOp (m := m) (d := d) T hT_meas C hC hT_bd‖ ≤ C :=
    LinearMap.mkContinuous_norm_le _ hC _
  exact ((wfMulOp T hT_meas C hC hT_bd).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg f))

/-- Pointwise application of a fixed continuous linear map `L : E₁ →L[ℂ] E₂` on `W_m`. -/
noncomputable def wfMapCLM {m : ℕ} (L : E₁ →L[ℂ] E₂) :
    WeightedFourier E₁ m →L[ℂ] WeightedFourier E₂ m :=
  wfMulOp (m := m) (d := 0) (fun _ ↦ L) (fun _ hf ↦ L.continuous.comp_aestronglyMeasurable hf)
    ‖L‖ (norm_nonneg L) (fun _ ↦ by simp)

theorem wfMapCLM_ae_eq {m : ℕ} (L : E₁ →L[ℂ] E₂) (f : WeightedFourier E₁ m) :
    (fun k ↦ wfMapCLM L f k) =ᵐ[volume] fun k ↦ L (f k) := by
  unfold wfMapCLM
  exact wfMulOp_ae_eq (m := m) (d := 0) _ _ _ _ _ f

theorem norm_wfMapCLM_le {m : ℕ} (L : E₁ →L[ℂ] E₂) (f : WeightedFourier E₁ m) :
    ‖wfMapCLM L f‖ ≤ ‖L‖ * ‖f‖ := by
  unfold wfMapCLM
  exact norm_wfMulOp_le (m := m) (d := 0) _ _ _ _ _ f

/-- Pointwise action of a bounded continuous operator family `T : ℝ → (E₁ →L[ℂ] E₂)` on `W_m`. -/
noncomputable def wfMulOp₀ {m : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂)) (hT_cont : Continuous T)
    (C : ℝ) (hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C) :
    WeightedFourier E₁ m →L[ℂ] WeightedFourier E₂ m :=
  wfMulOp (m := m) (d := 0) T
    (fun _ hf ↦ isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hT_cont.aestronglyMeasurable.prodMk hf))
    C hC (fun k ↦ by simpa using hT_bd k)

theorem wfMulOp₀_ae_eq {m : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂)) (hT_cont : Continuous T)
    (C : ℝ) (hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C) (f : WeightedFourier E₁ m) :
    (fun k ↦ wfMulOp₀ T hT_cont C hC hT_bd f k) =ᵐ[volume] fun k ↦ T k (f k) := by
  unfold wfMulOp₀
  exact wfMulOp_ae_eq (m := m) (d := 0) _ _ _ _ _ f

theorem norm_wfMulOp₀_le {m : ℕ} (T : ℝ → (E₁ →L[ℂ] E₂)) (hT_cont : Continuous T)
    (C : ℝ) (hC : 0 ≤ C) (hT_bd : ∀ k, ‖T k‖ ≤ C) (f : WeightedFourier E₁ m) :
    ‖wfMulOp₀ T hT_cont C hC hT_bd f‖ ≤ C * ‖f‖ := by
  unfold wfMulOp₀
  exact norm_wfMulOp_le (m := m) (d := 0) _ _ _ _ _ f

private lemma wfScalarBoost_integrable {m d : ℕ} (g : ℝ → ℂ)
    (hg_meas : AEStronglyMeasurable g volume)
    (C : ℝ) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C) (f : WeightedFourier E m) :
    Integrable (fun k ↦ (1 + |k|) ^ (m + d) • (g k • f k)) volume := by
  refine ((wf_integrable_weight_mul_norm f).const_mul C).mono'
    (((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ (m + d)).aestronglyMeasurable).smul
      (hg_meas.smul (wf_aestronglyMeasurable f))) (ae_of_all _ fun k ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), pow_add]
  calc (1 + |k|) ^ m * (1 + |k|) ^ d * (‖g k‖ * ‖f k‖)
      = (‖g k‖ * (1 + |k|) ^ d) * ((1 + |k|) ^ m * ‖f k‖) := by ring
    _ ≤ C * ((1 + |k|) ^ m * ‖f k‖) :=
        mul_le_mul_of_nonneg_right (hg_bd k) (by positivity)

/-- Scalar multiplier `f ↦ (k ↦ g k • f k)` gaining `d` orders of decay `W_m(E) →L[ℂ] W_{m+d}(E)`
when `‖g k‖ * (1 + |k|)^d ≤ C`. -/
noncomputable def wfScalarBoost {m d : ℕ} (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (C : ℝ) (_hC : 0 ≤ C) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C) :
    WeightedFourier E m →L[ℂ] WeightedFourier E (m + d) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ wfOfIntegrable (wfScalarBoost_integrable g hg_meas C hg_bd f)
      map_add' := fun f g' ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd (f + g')),
          wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd f),
          wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd g'),
          wf_add_ae f g',
          wf_add_ae (wfOfIntegrable (wfScalarBoost_integrable g hg_meas C hg_bd f))
            (wfOfIntegrable (wfScalarBoost_integrable g hg_meas C hg_bd g'))] with
              k h1 h2 h3 h4 h5
        rw [h1, h4, smul_add, h5, h2, h3]
      map_smul' := fun c f ↦ wf_ext_ae <| by
        filter_upwards [wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd (c • f)),
          wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd f),
          wf_smul_ae c f,
          wf_smul_ae c (wfOfIntegrable (wfScalarBoost_integrable g hg_meas C hg_bd f))] with
            k h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, smul_comm, h4, h2] }
    C fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [wfOfIntegrable_norm, wf_norm_eq, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ by positivity)
        ((wf_integrable_weight_mul_norm f).const_mul C) (ae_of_all _ fun k ↦ ?_)
      dsimp only
      rw [norm_smul, pow_add]
      calc (1 + |k|) ^ m * (1 + |k|) ^ d * (‖g k‖ * ‖f k‖)
          = (‖g k‖ * (1 + |k|) ^ d) * ((1 + |k|) ^ m * ‖f k‖) := by ring
        _ ≤ C * ((1 + |k|) ^ m * ‖f k‖) :=
            mul_le_mul_of_nonneg_right (hg_bd k) (by positivity)

theorem wfScalarBoost_ae_eq {m d : ℕ} (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C) (f : WeightedFourier E m) :
    (fun k ↦ wfScalarBoost g hg_meas C hC hg_bd f k) =ᵐ[volume] fun k ↦ g k • f k :=
  wfOfIntegrable_ae_eq (wfScalarBoost_integrable g hg_meas C hg_bd f)

theorem norm_wfScalarBoost_le {m d : ℕ} (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hg_bd : ∀ k, ‖g k‖ * (1 + |k|) ^ d ≤ C) (f : WeightedFourier E m) :
    ‖wfScalarBoost g hg_meas C hC hg_bd f‖ ≤ C * ‖f‖ := by
  rw [wf_norm_eq, wf_norm_eq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ by positivity)
    ((wf_integrable_weight_mul_norm f).const_mul C) ?_
  filter_upwards [wfScalarBoost_ae_eq g hg_meas C hC hg_bd f] with k hk
  rw [hk, norm_smul, pow_add]
  calc (1 + |k|) ^ m * (1 + |k|) ^ d * (‖g k‖ * ‖f k‖)
      = (‖g k‖ * (1 + |k|) ^ d) * ((1 + |k|) ^ m * ‖f k‖) := by ring
    _ ≤ C * ((1 + |k|) ^ m * ‖f k‖) :=
        mul_le_mul_of_nonneg_right (hg_bd k) (by positivity)

/-- Frequency differentiation multiplier `f ↦ (k ↦ (2π i k) • f k)` from `W_{m+1}(E)` to `W_m(E)`.
-/
noncomputable def wfMulFreq (m : ℕ) :
    WeightedFourier E (m + 1) →L[ℂ] WeightedFourier E m :=
  wfMulOp (m := m) (d := 1)
    (fun k ↦ ((2 * Real.pi * Complex.I * (k : ℂ)) • ContinuousLinearMap.id ℂ E))
    (fun _ hf ↦
      (Continuous.aestronglyMeasurable
        (show Continuous fun k : ℝ ↦ (2 * Real.pi * Complex.I * (k : ℂ)) by fun_prop)).smul hf)
    (2 * Real.pi) (by positivity) fun k ↦ by
      rw [norm_smul, pow_one]
      have hnorm : ‖(2 * Real.pi * Complex.I * (k : ℂ))‖ = 2 * Real.pi * |k| := by
        simp [abs_of_pos Real.pi_pos]
      rw [hnorm]
      calc 2 * Real.pi * |k| * ‖ContinuousLinearMap.id ℂ E‖
          ≤ 2 * Real.pi * |k| * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
        _ = 2 * Real.pi * |k| := mul_one _
        _ ≤ 2 * Real.pi * (1 + |k|) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem wfMulFreq_ae_eq {m : ℕ} (f : WeightedFourier E (m + 1)) :
    (fun k ↦ wfMulFreq m f k) =ᵐ[volume] fun k ↦ (2 * Real.pi * Complex.I * (k : ℂ)) • f k := by
  unfold wfMulFreq
  filter_upwards [wfMulOp_ae_eq (E₁ := E) (E₂ := E) (m := m) (d := 1) _ _ _ _ _ f] with k hk
  exact hk

theorem norm_wfMulFreq_le {m : ℕ} (f : WeightedFourier E (m + 1)) :
    ‖wfMulFreq m f‖ ≤ (2 * Real.pi) * ‖f‖ := by
  unfold wfMulFreq
  exact norm_wfMulOp_le (E₁ := E) (E₂ := E) (m := m) (d := 1) _ _ _ _ _ f

end BasicSpace

/-! ### Inverse Fourier Transform, Differentiation, and Symmetries -/

section InverseFourier

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Inverse Fourier transform $\mathcal{F}^{-1} f(x) = \int_{\mathbb{R}} e^{2\pi i k x} f(k)\,dk$
on $W_m(E)$. -/
noncomputable def wfInv {m : ℕ} (f : WeightedFourier E m) (x : ℝ) : E :=
  𝓕⁻ (fun k ↦ f k) x

lemma wfInv_def {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    wfInv f x = 𝓕⁻ (fun k ↦ f k) x := by
  unfold wfInv; rfl

lemma wfInv_eq_fourier_neg {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    wfInv f x = 𝓕 (fun k ↦ f k) (-x) := by
  rw [wfInv_def]
  exact Real.fourierInv_eq_fourier_neg (fun k ↦ f k) x

lemma wfInv_eq_integral {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    wfInv f x = ∫ k : ℝ, Real.fourierChar (k * x) • f k := by
  rw [wfInv_eq_fourier_neg, Real.fourier_real_eq]
  congr 1; ext k
  rw [mul_neg, neg_neg]

lemma wfInv_ofIntegrable {m : ℕ} {f : ℝ → E}
    (hf : Integrable (fun k ↦ (1 + |k|) ^ m • f k) volume) (x : ℝ) :
    wfInv (wfOfIntegrable hf) x = 𝓕⁻ f x := by
  rw [wfInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae (wfOfIntegrable_ae_eq hf) (-x)

@[simp]
lemma wfInv_zero {m : ℕ} (x : ℝ) : wfInv (0 : WeightedFourier E m) x = 0 := by
  rw [wfInv_eq_integral]
  have h : (fun k : ℝ ↦ Real.fourierChar (k * x) • (0 : WeightedFourier E m) k) =ᵐ[volume]
      fun _ ↦ (0 : E) := by
    filter_upwards [wf_zero_ae (E := E) (m := m)] with k hk
    rw [hk, smul_zero]
  rw [integral_congr_ae h, integral_zero]

private lemma integrable_fourierChar_smul {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    Integrable (fun k : ℝ ↦ Real.fourierChar (k * x) • f k) volume := by
  refine (wf_integrable f).norm.mono' ?_ (ae_of_all _ fun k ↦ by simp [Circle.norm_smul])
  have hc : Continuous fun k : ℝ ↦ Real.fourierChar (k * x) :=
    Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)
  exact hc.aestronglyMeasurable.smul (wf_aestronglyMeasurable f)

lemma wfInv_add {m : ℕ} (f g : WeightedFourier E m) (x : ℝ) :
    wfInv (f + g) x = wfInv f x + wfInv g x := by
  simp only [wfInv_eq_integral]
  have h : (fun k : ℝ ↦ Real.fourierChar (k * x) • (f + g) k) =ᵐ[volume]
      fun k ↦ Real.fourierChar (k * x) • f k + Real.fourierChar (k * x) • g k := by
    filter_upwards [wf_add_ae f g] with k hk
    rw [hk, smul_add]
  rw [integral_congr_ae h, integral_add (integrable_fourierChar_smul f x)
    (integrable_fourierChar_smul g x)]

lemma wfInv_smul {m : ℕ} (c : ℂ) (f : WeightedFourier E m) (x : ℝ) :
    wfInv (c • f) x = c • wfInv f x := by
  simp only [wfInv_eq_integral]
  have h : (fun k : ℝ ↦ Real.fourierChar (k * x) • (c • f) k) =ᵐ[volume]
      fun k ↦ c • (Real.fourierChar (k * x) • f k) := by
    filter_upwards [wf_smul_ae c f] with k hk
    rw [hk, Circle.smul_def, Circle.smul_def, smul_comm]
  rw [integral_congr_ae h, integral_smul]

lemma wfInv_neg {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    wfInv (-f) x = -wfInv f x := by
  have h := wfInv_smul (-1 : ℂ) f x
  simpa using h

lemma wfInv_sub {m : ℕ} (f g : WeightedFourier E m) (x : ℝ) :
    wfInv (f - g) x = wfInv f x - wfInv g x := by
  rw [sub_eq_add_neg, wfInv_add, wfInv_neg, sub_eq_add_neg]

lemma wfInv_embed {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : WeightedFourier E m₂) (x : ℝ) :
    wfInv (wfEmbed h f) x = wfInv f x := by
  rw [wfInv_eq_fourier_neg, wfInv_eq_fourier_neg]
  exact Real.fourier_congr_ae (wfEmbed_ae_eq h f) (-x)

lemma wfInv_mapCLM [CompleteSpace E₁] [CompleteSpace E₂] {m : ℕ} (L : E₁ →L[ℂ] E₂)
    (f : WeightedFourier E₁ m) (x : ℝ) :
    wfInv (wfMapCLM L f) x = L (wfInv f x) := by
  rw [wfInv_eq_integral, wfInv_eq_integral,
    ← L.integral_comp_comm (integrable_fourierChar_smul f x)]
  refine integral_congr_ae ?_
  filter_upwards [wfMapCLM_ae_eq L f] with k hk
  rw [hk, Circle.smul_def, Circle.smul_def, map_smul]

theorem norm_wfInv_le {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    ‖wfInv f x‖ ≤ ‖f‖ := by
  rw [wfInv_eq_fourier_neg, wf_norm_eq]
  refine (Real.norm_fourier_le_integral_norm (fun k ↦ f k) (-x)).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ norm_nonneg _)
    (wf_integrable_weight_mul_norm f) (ae_of_all _ fun k ↦ ?_)
  calc ‖f k‖ = 1 * ‖f k‖ := (one_mul _).symm
    _ ≤ (1 + |k|) ^ m * ‖f k‖ :=
      mul_le_mul_of_nonneg_right (one_le_wfWeight m k) (norm_nonneg _)

/-- Smoothness: `wfInv f` is `C^m` on `ℝ` for every `f ∈ W_m(E)`. -/
theorem contDiff_wfInv {m : ℕ} (f : WeightedFourier E m) :
    ContDiff ℝ (m : ℕ∞) (wfInv f) := by
  have heq : wfInv f = (𝓕 (fun k ↦ f k)) ∘ Neg.neg := by
    ext x; exact wfInv_eq_fourier_neg f x
  rw [heq]
  exact (Real.contDiff_fourier (N := (m : ℕ∞)) fun n hn ↦
    wf_integrable_pow_norm f (by exact_mod_cast hn)).comp contDiff_neg

theorem continuous_wfInv {m : ℕ} (f : WeightedFourier E m) :
    Continuous (wfInv f) :=
  (contDiff_wfInv f).continuous

/-- Differentiation theorem: `(wfInv f)' x = wfInv (wfMulFreq m f) x` for `f ∈ W_{m+1}(E)`. -/
theorem hasDerivAt_wfInv {m : ℕ} (f : WeightedFourier E (m + 1)) (x : ℝ) :
    HasDerivAt (wfInv f) (wfInv (wfMulFreq m f) x) x := by
  have heq : wfInv f = fun t ↦ 𝓕 (fun k ↦ f k) (-t) := by
    ext t; exact wfInv_eq_fourier_neg f t
  rw [heq]
  have hf1 : Integrable (fun k : ℝ ↦ ‖k‖ * ‖f k‖) volume := by
    simpa only [pow_one] using wf_integrable_pow_norm f (j := 1) (Nat.le_add_left 1 m)
  have hfd := (Real.hasFDerivAt_fourier (wf_integrable f) hf1 (-x)).comp_hasDerivAt x
    (hasDerivAt_neg x)
  refine hfd.congr_deriv ?_
  have hsmul_int : Integrable
      (VectorFourier.fourierSMulRight (innerSL ℝ) (fun k ↦ f k)) volume := by
    refine (hf1.const_mul (2 * Real.pi)).mono' ?_ (ae_of_all _ fun k ↦ ?_)
    · have hc : Continuous fun k : ℝ ↦
          (ContinuousLinearMap.smulRightL ℝ ℝ E) (innerSL ℝ k) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ E).continuous.comp (innerSL ℝ).continuous
      have h1 : Continuous fun _ : ℝ ↦ -(2 * Real.pi * Complex.I) := continuous_const
      have h2 : AEStronglyMeasurable
          (fun k : ℝ ↦ (innerSL ℝ k).smulRight (f k)) volume :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hc.aestronglyMeasurable.prodMk (wf_aestronglyMeasurable f))
      exact h1.aestronglyMeasurable.smul h2
    · rw [VectorFourier.fourierSMulRight, norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have hconst : ‖-(2 * Real.pi * Complex.I)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have hinner : ‖(innerSL ℝ k : ℝ →L[ℝ] ℝ)‖ ≤ ‖k‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) fun y ↦ ?_
        rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, norm_mul, mul_comm]
      rw [hconst]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinner (norm_nonneg _)) (by positivity)
  rw [Real.fourier_continuousLinearMap_apply hsmul_int, wfInv_eq_fourier_neg]
  refine (Real.fourier_congr_ae ?_ (-x)).symm
  filter_upwards [wfMulFreq_ae_eq f] with k hk
  rw [hk, VectorFourier.fourierSMulRight_apply, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, neg_one_mul, ← Complex.coe_smul, smul_smul]
  congr 1
  simp [mul_comm]

theorem deriv_wfInv {m : ℕ} (f : WeightedFourier E (m + 1)) :
    deriv (wfInv f) = wfInv (wfMulFreq m f) := by
  ext x; exact (hasDerivAt_wfInv f x).deriv

/-- Uniform derivative bound `‖iteratedDeriv j (wfInv f) x‖ ≤ (2π)^j ‖f‖` for `j ≤ m`. -/
theorem norm_iteratedDeriv_wfInv_le :
    ∀ {j m : ℕ}, j ≤ m → ∀ (f : WeightedFourier E m) (x : ℝ),
      ‖iteratedDeriv j (wfInv f) x‖ ≤ (2 * Real.pi) ^ j * ‖f‖
  | 0, _, _, f, x => by
    simpa only [iteratedDeriv_zero, pow_zero, one_mul] using norm_wfInv_le f x
  | j + 1, m, hjm, f, x => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.lt_of_succ_le hjm))
    rw [iteratedDeriv_succ', deriv_wfInv]
    have hj' : j ≤ m' := by omega
    calc ‖iteratedDeriv j (wfInv (wfMulFreq m' f)) x‖
        ≤ (2 * Real.pi) ^ j * ‖wfMulFreq m' f‖ := norm_iteratedDeriv_wfInv_le hj' _ x
      _ ≤ (2 * Real.pi) ^ j * ((2 * Real.pi) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_wfMulFreq_le f) (by positivity)
      _ = (2 * Real.pi) ^ (j + 1) * ‖f‖ := by rw [pow_succ]; ring

/-- Riemann–Lebesgue decay: `wfInv f x → 0` as `|x| → ∞`. -/
theorem tendsto_wfInv_cocompact {m : ℕ} (f : WeightedFourier E m) :
    Tendsto (wfInv f) (cocompact ℝ) (𝓝 0) := by
  have heq : wfInv f = (𝓕 (fun k ↦ f k)) ∘ Neg.neg := by
    ext x; exact wfInv_eq_fourier_neg f x
  rw [heq]
  have hneg : Tendsto (fun x : ℝ ↦ -x) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  exact (Real.zero_at_infty_fourier (fun k ↦ f k)).comp hneg

private lemma wfReflect_integrable {m : ℕ} (f : WeightedFourier E m) :
    Integrable (fun k : ℝ ↦ (1 + |k|) ^ m • f (-k)) volume := by
  have h := (wf_integrable_weight_smul f).comp_neg
  refine h.congr (ae_of_all _ fun k ↦ ?_)
  simp only [abs_neg]

/-- Evenness reflection `(wfReflect f)(k) = f(-k)` on `W_m(E)`. -/
noncomputable def wfReflect {m : ℕ} :
    WeightedFourier E m →L[ℂ] WeightedFourier E m :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ wfOfIntegrable (wfReflect_integrable f)
      map_add' := fun f g ↦ wf_ext_ae <| by
        have hadd : (fun k : ℝ ↦ (f + g) (-k)) =ᵐ[volume] fun k ↦ f (-k) + g (-k) :=
          (wf_add_ae f g).comp_tendsto
            (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
        filter_upwards [wfOfIntegrable_ae_eq (wfReflect_integrable (f + g)),
          wfOfIntegrable_ae_eq (wfReflect_integrable f),
          wfOfIntegrable_ae_eq (wfReflect_integrable g), hadd,
          wf_add_ae (wfOfIntegrable (wfReflect_integrable f))
            (wfOfIntegrable (wfReflect_integrable g))] with k h1 h2 h3 h4 h5
        rw [h1, h4, h5, h2, h3]
      map_smul' := fun c f ↦ wf_ext_ae <| by
        have hsmul : (fun k : ℝ ↦ (c • f) (-k)) =ᵐ[volume] fun k ↦ c • f (-k) :=
          (wf_smul_ae c f).comp_tendsto
            (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
        filter_upwards [wfOfIntegrable_ae_eq (wfReflect_integrable (c • f)),
          wfOfIntegrable_ae_eq (wfReflect_integrable f), hsmul,
          wf_smul_ae c (wfOfIntegrable (wfReflect_integrable f))] with k h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, h4, h2] }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, wfOfIntegrable_norm, wf_norm_eq]
      have h : (∫ k : ℝ, (1 + |k|) ^ m * ‖f (-k)‖) = ∫ k : ℝ, (1 + |k|) ^ m * ‖f k‖ := by
        simpa only [abs_neg] using
          integral_neg_eq_self (fun k : ℝ ↦ (1 + |k|) ^ m * ‖f k‖) (volume : Measure ℝ)
      exact h.le

theorem wfReflect_ae_eq {m : ℕ} (f : WeightedFourier E m) :
    (fun k ↦ wfReflect f k) =ᵐ[volume] fun k ↦ f (-k) :=
  wfOfIntegrable_ae_eq (wfReflect_integrable f)

theorem norm_wfReflect {m : ℕ} (f : WeightedFourier E m) :
    ‖wfReflect f‖ = ‖f‖ := by
  change ‖wfOfIntegrable (wfReflect_integrable f)‖ = ‖f‖
  rw [wfOfIntegrable_norm, wf_norm_eq]
  simpa only [abs_neg] using
    integral_neg_eq_self (fun k : ℝ ↦ (1 + |k|) ^ m * ‖f k‖) (volume : Measure ℝ)

theorem wfReflect_invol {m : ℕ} (f : WeightedFourier E m) :
    wfReflect (wfReflect f) = f := by
  refine wf_ext_ae ?_
  have h1 : (fun k : ℝ ↦ wfReflect f (-k)) =ᵐ[volume] fun k ↦ f (-(-k)) :=
    (wfReflect_ae_eq f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfReflect f), h1] with k hk1 hk2
  simpa only [neg_neg] using hk1.trans hk2

theorem wfInv_wfReflect {m : ℕ} (f : WeightedFourier E m) (x : ℝ) :
    wfInv (wfReflect f) x = wfInv f (-x) := by
  rw [wfInv_eq_integral, wfInv_eq_integral]
  have h : (fun k : ℝ ↦ Real.fourierChar (k * x) • wfReflect f k) =ᵐ[volume]
      fun k ↦ Real.fourierChar ((-k) * (-x)) • f (-k) := by
    filter_upwards [wfReflect_ae_eq f] with k hk
    rw [hk, neg_mul_neg]
  rw [integral_congr_ae h]
  exact integral_neg_eq_self (fun k : ℝ ↦ Real.fourierChar (k * (-x)) • f k) (volume : Measure ℝ)

private lemma wfConjReflect_integrable {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) :
    Integrable (fun k : ℝ ↦ (1 + |k|) ^ m • J (f (-k))) volume := by
  have h := (wf_integrable_weight_mul_norm f).comp_neg
  refine h.mono' ?_ (ae_of_all _ fun k ↦ ?_)
  · exact ((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ m).aestronglyMeasurable).smul
      (J.continuous.comp_aestronglyMeasurable
        ((wf_aestronglyMeasurable f).comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving))
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hJ, abs_neg]

/-- Conjugate reflection `(wfConjReflect J hJ f)(k) = J (f (-k))` for an isometric
conjugate-linear involution `J : E →L⋆[ℂ] E`. Fixed points correspond to `J`-invariant
(real-valued) functions under `wfInv`. -/
noncomputable def wfConjReflect {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) : WeightedFourier E m :=
  wfOfIntegrable (wfConjReflect_integrable J hJ f)

theorem wfConjReflect_ae_eq {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) :
    (fun k ↦ wfConjReflect J hJ f k) =ᵐ[volume] fun k ↦ J (f (-k)) :=
  wfOfIntegrable_ae_eq (wfConjReflect_integrable J hJ f)

theorem norm_wfConjReflect {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) :
    ‖wfConjReflect J hJ f‖ = ‖f‖ := by
  rw [wfConjReflect, wfOfIntegrable_norm, wf_norm_eq]
  simp_rw [hJ]
  simpa only [abs_neg] using
    integral_neg_eq_self (fun k : ℝ ↦ (1 + |k|) ^ m * ‖f k‖) (volume : Measure ℝ)

theorem wfConjReflect_add {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f g : WeightedFourier E m) :
    wfConjReflect J hJ (f + g) = wfConjReflect J hJ f + wfConjReflect J hJ g := by
  refine wf_ext_ae ?_
  have hadd : (fun k : ℝ ↦ (f + g) (-k)) =ᵐ[volume] fun k ↦ f (-k) + g (-k) :=
    (wf_add_ae f g).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (f + g), wfConjReflect_ae_eq J hJ f,
    wfConjReflect_ae_eq J hJ g, hadd,
    wf_add_ae (wfConjReflect J hJ f) (wfConjReflect J hJ g)] with k h1 h2 h3 h4 h5
  rw [h1, h4, map_add, h5, h2, h3]

theorem wfConjReflect_smul {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (c : ℂ) (f : WeightedFourier E m) :
    wfConjReflect J hJ (c • f) = (starRingEnd ℂ c) • wfConjReflect J hJ f := by
  refine wf_ext_ae ?_
  have hsmul : (fun k : ℝ ↦ (c • f) (-k)) =ᵐ[volume] fun k ↦ c • f (-k) :=
    (wf_smul_ae c f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (c • f), wfConjReflect_ae_eq J hJ f, hsmul,
    wf_smul_ae (starRingEnd ℂ c) (wfConjReflect J hJ f)] with k h1 h2 h3 h4
  rw [h1, h3, map_smulₛₗ, h4, h2]

@[simp]
theorem wfConjReflect_zero (m : ℕ) (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    wfConjReflect (m := m) J hJ 0 = 0 := by
  refine wf_ext_ae ?_
  have hz : (fun k : ℝ ↦ (0 : WeightedFourier E m) (-k)) =ᵐ[volume] fun _ ↦ (0 : E) :=
    (wf_zero_ae (E := E) (m := m)).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (0 : WeightedFourier E m), hz,
    wf_zero_ae (E := E) (m := m)] with k h1 h2 h3
  rw [h1, h2, map_zero, h3]

theorem wfConjReflect_neg {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) :
    wfConjReflect J hJ (-f) = -wfConjReflect J hJ f := by
  have h := wfConjReflect_smul J hJ (-1 : ℂ) f
  simpa using h

theorem wfConjReflect_sub {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f g : WeightedFourier E m) :
    wfConjReflect J hJ (f - g) = wfConjReflect J hJ f - wfConjReflect J hJ g := by
  rw [sub_eq_add_neg, wfConjReflect_add, wfConjReflect_neg, sub_eq_add_neg]

theorem wfInv_wfConjReflect [CompleteSpace E] {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (f : WeightedFourier E m) (x : ℝ) :
    wfInv (wfConjReflect J hJ f) x = J (wfInv f x) := by
  let Jℝ : E →L[ℝ] E :=
    { toFun := J
      map_add' := map_add J
      map_smul' := fun r v ↦ by
        change J ((r : ℂ) • v) = (r : ℂ) • J v
        rw [map_smulₛₗ, Complex.conj_ofReal]
      cont := J.continuous }
  rw [wfInv_eq_integral, wfInv_eq_integral]
  change (∫ k : ℝ, Real.fourierChar (k * x) • wfConjReflect J hJ f k) =
    Jℝ (∫ k : ℝ, Real.fourierChar (k * x) • f k)
  rw [← Jℝ.integral_comp_comm (integrable_fourierChar_smul f x)]
  have hneg : (∫ k : ℝ, Jℝ (Real.fourierChar ((-k) * x) • f (-k))) =
      ∫ k : ℝ, Jℝ (Real.fourierChar (k * x) • f k) :=
    integral_neg_eq_self (fun k : ℝ ↦ Jℝ (Real.fourierChar (k * x) • f k)) (volume : Measure ℝ)
  rw [← hneg]
  refine integral_congr_ae ?_
  filter_upwards [wfConjReflect_ae_eq J hJ f] with k hk
  change Real.fourierChar (k * x) • wfConjReflect J hJ f k =
    J (Real.fourierChar ((-k) * x) • f (-k))
  rw [hk, Circle.smul_def, Circle.smul_def, map_smulₛₗ]
  congr 1
  rw [neg_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, starRingEnd_self_apply]

end InverseFourier

end WaterWave
