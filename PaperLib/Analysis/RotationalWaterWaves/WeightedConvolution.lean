/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import PaperLib.Analysis.RotationalWaterWaves.WeightedFourier
public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Fourier.Decay
public import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Convolution Banach Algebras on $W_m$ and Weighted Hyperbolic Secant Profiles

This file equips the weighted Fourier $L^1$ spaces `WeightedFourier` with:

1. **Submultiplicative bilinear convolution** `wfConv` with bound
   $\|f \star_B g\|_{W_m} \le \|B\|\,\|f\|_{W_m}\,\|g\|_{W_m}$ and
   $\mathcal{F}^{-1}(f \star_B g)(x) = B(\mathcal{F}^{-1} f(x), \mathcal{F}^{-1} g(x))$.
2. **Commutative Banach algebra multiplication** `wfMul` on $W_m(R)$ for any commutative Banach
   $\mathbb{C}$-algebra $R$ (in particular $\mathbb{C}$ and `StripSlice`), together with the
   **perturbative Neumann inverse** `wfNeumannInv` satisfying exact algebraic and pointwise
   inversion, sharp norm and Lipschitz bounds, and preservation of evenness and Hermitian symmetry.
3. **Weighted hyperbolic secant profiles** `weightedSechW` showing that
   $x \mapsto e^{\alpha x}/(e^{\beta x} + e^{-\beta x})$ lies in $\mathcal{F}^{-1}(W_m(\mathbb{C}))$
   for every $m \in \mathbb{N}$ whenever $|\alpha| < \beta$, with Hermitian symmetry and (for
   $\alpha = 0$) evenness.
-/

public section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped Convolution FourierTransform NNReal ENNReal Real

namespace WaterWave

/-! ### Submultiplicative Bilinear Convolution on $W_m$ -/

section ConvolutionAlgebra

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]

private lemma wfConv_integrable_weighted {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    Integrable (fun k ↦ (1 + |k|) ^ m •
      ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k) volume ∧
    (∫ k, (1 + |k|) ^ m * ‖((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k‖) ≤
      ‖B‖ * ‖f‖ * ‖g‖ := by
  let h1 : ℝ → ℝ := fun t ↦ (1 + |t|) ^ m * ‖f t‖
  let h2 : ℝ → ℝ := fun u ↦ (1 + |u|) ^ m * ‖g u‖
  have hh1 : Integrable h1 volume := wf_integrable_weight_mul_norm f
  have hh2 : Integrable h2 volume := wf_integrable_weight_mul_norm g
  have hconv_dom : Integrable (h1 ⋆[mul ℝ ℝ, volume] h2) volume :=
    hh1.integrable_convolution (mul ℝ ℝ) hh2
  have hae_ex : ∀ᵐ k ∂volume, ConvolutionExistsAt h1 h2 k (mul ℝ ℝ) volume :=
    hh1.ae_convolution_exists (mul ℝ ℝ) hh2
  have hmeas_conv : AEStronglyMeasurable
      (fun k ↦ ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k) volume :=
    (wf_aestronglyMeasurable f).convolution B (wf_aestronglyMeasurable g)
  have hpt : ∀ᵐ k ∂volume,
      (1 + |k|) ^ m * ‖((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k‖ ≤
        ‖B‖ * (h1 ⋆[mul ℝ ℝ, volume] h2) k := by
    filter_upwards [hae_ex] with k hk
    have hk_int : Integrable (fun t ↦ ‖B‖ * (h1 t * h2 (k - t))) volume :=
      hk.const_mul ‖B‖
    calc (1 + |k|) ^ m * ‖((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k‖
        = (1 + |k|) ^ m * ‖∫ t, B (f t) (g (k - t))‖ := rfl
      _ ≤ (1 + |k|) ^ m * ∫ t, ‖B (f t) (g (k - t))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ t, (1 + |k|) ^ m * ‖B (f t) (g (k - t))‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ t, ‖B‖ * (h1 t * h2 (k - t)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ by positivity) hk_int
            (ae_of_all _ fun t ↦ ?_)
          have hw : (1 + |k|) ^ m ≤ (1 + |t|) ^ m * (1 + |k - t|) ^ m := by
            simpa only [add_sub_cancel, wfWeight_coe] using wfWeight_submul m t (k - t)
          have hB : ‖B (f t) (g (k - t))‖ ≤ ‖B‖ * ‖f t‖ * ‖g (k - t)‖ := B.le_opNorm₂ (f t) _
          calc (1 + |k|) ^ m * ‖B (f t) (g (k - t))‖
              ≤ ((1 + |t|) ^ m * (1 + |k - t|) ^ m) * (‖B‖ * ‖f t‖ * ‖g (k - t)‖) :=
                mul_le_mul hw hB (norm_nonneg _) (by positivity)
            _ = ‖B‖ * (h1 t * h2 (k - t)) := by dsimp only [h1, h2]; ring
      _ = ‖B‖ * (h1 ⋆[mul ℝ ℝ, volume] h2) k := by
          rw [integral_const_mul]; rfl
  have hint : Integrable (fun k ↦ (1 + |k|) ^ m •
      ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k) volume := by
    refine (hconv_dom.const_mul ‖B‖).mono'
      (((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ m).aestronglyMeasurable).smul
        hmeas_conv) ?_
    filter_upwards [hpt] with k hk
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hk
  refine ⟨hint, ?_⟩
  have hint_norm : Integrable (fun k ↦ (1 + |k|) ^ m *
      ‖((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k‖) volume := by
    refine hint.norm.congr (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ∫ k, (1 + |k|) ^ m * ‖((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k‖
      ≤ ∫ k, ‖B‖ * (h1 ⋆[mul ℝ ℝ, volume] h2) k :=
        integral_mono_ae hint_norm (hconv_dom.const_mul ‖B‖) hpt
    _ = ‖B‖ * ∫ k, (h1 ⋆[mul ℝ ℝ, volume] h2) k := integral_const_mul _ _
    _ = ‖B‖ * ((∫ t, h1 t) * (∫ u, h2 u)) := by
        rw [integral_convolution (mul ℝ ℝ) hh1 hh2]; rfl
    _ = ‖B‖ * ‖f‖ * ‖g‖ := by rw [← wf_norm_eq f, ← wf_norm_eq g, mul_assoc]

/-- Submultiplicative bilinear convolution on $W_m$ induced by `B : E₁ →L[ℂ] E₂ →L[ℂ] E₃`. -/
noncomputable def wfConv {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) : WeightedFourier E₃ m :=
  wfOfIntegrable (wfConv_integrable_weighted B f g).1

theorem wfConv_ae_eq {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    (fun k ↦ wfConv B f g k) =ᵐ[volume]
      fun k ↦ ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) k :=
  wfOfIntegrable_ae_eq _

theorem norm_wfConv_le {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    ‖wfConv B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  rw [wfConv, wfOfIntegrable_norm]
  exact (wfConv_integrable_weighted B f g).2

theorem wfInv_wfConv [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace E₃]
    {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) (x : ℝ) :
    wfInv (wfConv B f g) x = B (wfInv f x) (wfInv g x) := by
  rw [wfConv, wfInv_ofIntegrable, Real.fourierInv_eq_fourier_neg,
    Real.fourier_bilin_convolution_eq B (wf_integrable f) (wf_integrable g) (-x),
    ← wfInv_eq_fourier_neg, ← wfInv_eq_fourier_neg]

private lemma convolution_congr_ae_left (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    {f₁ f₂ : ℝ → E₁} {g : ℝ → E₂} (hf : f₁ =ᵐ[volume] f₂) (k : ℝ) :
    (f₁ ⋆[B, volume] g) k = (f₂ ⋆[B, volume] g) k := by
  refine integral_congr_ae ?_
  filter_upwards [hf] with t ht
  rw [ht]

private lemma convolution_congr_ae_right (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    {f : ℝ → E₁} {g₁ g₂ : ℝ → E₂} (hg : g₁ =ᵐ[volume] g₂) (k : ℝ) :
    (f ⋆[B, volume] g₁) k = (f ⋆[B, volume] g₂) k := by
  refine integral_congr_ae ?_
  have hg' : (fun t : ℝ ↦ g₁ (k - t)) =ᵐ[volume] fun t ↦ g₂ (k - t) :=
    hg.comp_tendsto
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) k).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hg'] with t ht
  rw [ht]

theorem wfConv_add_left {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f₁ f₂ : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfConv B (f₁ + f₂) g = wfConv B f₁ g + wfConv B f₂ g := by
  refine wf_ext_ae ?_
  have h1 := (wf_integrable f₁).ae_convolution_exists B (wf_integrable g)
  have h2 := (wf_integrable f₂).ae_convolution_exists B (wf_integrable g)
  filter_upwards [wfConv_ae_eq B (f₁ + f₂) g, wfConv_ae_eq B f₁ g, wfConv_ae_eq B f₂ g,
    wf_add_ae (wfConv B f₁ g) (wfConv B f₂ g), h1, h2] with k hk hk1 hk2 hadd hex1 hex2
  rw [hk, hadd, hk1, hk2, convolution_congr_ae_left B (wf_add_ae f₁ f₂)]
  change ∫ t, B (f₁ t + f₂ t) (g (k - t)) =
    (∫ t, B (f₁ t) (g (k - t))) + ∫ t, B (f₂ t) (g (k - t))
  simp_rw [map_add, add_apply]
  exact integral_add hex1 hex2

theorem wfConv_add_right {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g₁ g₂ : WeightedFourier E₂ m) :
    wfConv B f (g₁ + g₂) = wfConv B f g₁ + wfConv B f g₂ := by
  refine wf_ext_ae ?_
  have h1 := (wf_integrable f).ae_convolution_exists B (wf_integrable g₁)
  have h2 := (wf_integrable f).ae_convolution_exists B (wf_integrable g₂)
  filter_upwards [wfConv_ae_eq B f (g₁ + g₂), wfConv_ae_eq B f g₁, wfConv_ae_eq B f g₂,
    wf_add_ae (wfConv B f g₁) (wfConv B f g₂), h1, h2] with k hk hk1 hk2 hadd hex1 hex2
  rw [hk, hadd, hk1, hk2, convolution_congr_ae_right B (wf_add_ae g₁ g₂)]
  change ∫ t, B (f t) (g₁ (k - t) + g₂ (k - t)) =
    (∫ t, B (f t) (g₁ (k - t))) + ∫ t, B (f t) (g₂ (k - t))
  simp_rw [map_add]
  exact integral_add hex1 hex2

theorem wfConv_smul_left {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (c : ℂ) (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfConv B (c • f) g = c • wfConv B f g := by
  refine wf_ext_ae ?_
  filter_upwards [wfConv_ae_eq B (c • f) g, wfConv_ae_eq B f g,
    wf_smul_ae c (wfConv B f g)] with k hk1 hk2 hsmul
  rw [hk1, hsmul, hk2, convolution_congr_ae_left B (wf_smul_ae c f)]
  change ∫ t, B (c • f t) (g (k - t)) = c • ∫ t, B (f t) (g (k - t))
  simp_rw [map_smul, smul_apply, integral_smul]

theorem wfConv_smul_right {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (c : ℂ) (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfConv B f (c • g) = c • wfConv B f g := by
  refine wf_ext_ae ?_
  filter_upwards [wfConv_ae_eq B f (c • g), wfConv_ae_eq B f g,
    wf_smul_ae c (wfConv B f g)] with k hk1 hk2 hsmul
  rw [hk1, hsmul, hk2, convolution_congr_ae_right B (wf_smul_ae c g)]
  change ∫ t, B (f t) (c • g (k - t)) = c • ∫ t, B (f t) (g (k - t))
  simp_rw [map_smul, integral_smul]

theorem wfConv_zero_left {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (g : WeightedFourier E₂ m) : wfConv B 0 g = 0 := by
  simpa using wfConv_smul_left B (0 : ℂ) 0 g

theorem wfConv_zero_right {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) : wfConv B f 0 = 0 := by
  simpa using wfConv_smul_right B (0 : ℂ) f 0

theorem wfConv_sub_left {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f₁ f₂ : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfConv B (f₁ - f₂) g = wfConv B f₁ g - wfConv B f₂ g := by
  rw [sub_eq_add_neg, wfConv_add_left, ← neg_one_smul ℂ f₂, wfConv_smul_left, neg_one_smul,
    sub_eq_add_neg]

theorem wfConv_sub_right {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g₁ g₂ : WeightedFourier E₂ m) :
    wfConv B f (g₁ - g₂) = wfConv B f g₁ - wfConv B f g₂ := by
  rw [sub_eq_add_neg, wfConv_add_right, ← neg_one_smul ℂ g₂, wfConv_smul_right, neg_one_smul,
    sub_eq_add_neg]

theorem wfReflect_wfConv {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfReflect (wfConv B f g) = wfConv B (wfReflect f) (wfReflect g) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfConv B f g (-k)) =ᵐ[volume]
      fun k ↦ ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) (-k) :=
    (wfConv_ae_eq B f g).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfConv B f g), href,
    wfConv_ae_eq B (wfReflect f) (wfReflect g)] with k h1 h2 h3
  rw [h1, h2, h3, convolution_congr_ae_left B (wfReflect_ae_eq f),
    convolution_congr_ae_right B (wfReflect_ae_eq g)]
  change (∫ t, B (f t) (g (-k - t))) = ∫ t, B (f (-t)) (g (-(k - t)))
  rw [← integral_neg_eq_self (fun t ↦ B (f t) (g (-k - t))) (volume : Measure ℝ)]
  congr 1; ext t; congr 2; ring

theorem wfConjReflect_wfConv [CompleteSpace E₃] {m : ℕ} (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (J₃ : E₃ →L⋆[ℂ] E₃) (hJ₃ : ∀ v, ‖J₃ v‖ = ‖v‖)
    (hJB : ∀ u v, J₃ (B u v) = B (J₁ u) (J₂ v))
    (f : WeightedFourier E₁ m) (g : WeightedFourier E₂ m) :
    wfConjReflect J₃ hJ₃ (wfConv B f g) =
      wfConv B (wfConjReflect J₁ hJ₁ f) (wfConjReflect J₂ hJ₂ g) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfConv B f g (-k)) =ᵐ[volume]
      fun k ↦ ((fun t ↦ f t) ⋆[B, volume] (fun u ↦ g u)) (-k) :=
    (wfConv_ae_eq B f g).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  have hex : ∀ᵐ k : ℝ ∂volume,
      ConvolutionExistsAt (fun t ↦ f t) (fun u ↦ g u) (-k) B volume :=
    (Measure.measurePreserving_neg
      (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae.eventually
      ((wf_integrable f).ae_convolution_exists B (wf_integrable g))
  filter_upwards [wfConjReflect_ae_eq J₃ hJ₃ (wfConv B f g), href, hex,
    wfConv_ae_eq B (wfConjReflect J₁ hJ₁ f) (wfConjReflect J₂ hJ₂ g)] with k h1 h2 h3 h4
  rw [h1, h2, h4, convolution_congr_ae_left B (wfConjReflect_ae_eq J₁ hJ₁ f),
    convolution_congr_ae_right B (wfConjReflect_ae_eq J₂ hJ₂ g)]
  let J₃ℝ : E₃ →L[ℝ] E₃ :=
    { toFun := J₃
      map_add' := map_add J₃
      map_smul' := fun r v ↦ by
        change J₃ ((r : ℂ) • v) = (r : ℂ) • J₃ v
        rw [map_smulₛₗ, Complex.conj_ofReal]
      cont := J₃.continuous }
  change J₃ℝ (∫ t, B (f t) (g (-k - t))) =
    ∫ t, B (J₁ (f (-t))) (J₂ (g (-(k - t))))
  rw [← J₃ℝ.integral_comp_comm h3,
    ← integral_neg_eq_self _ (volume : Measure ℝ)]
  congr 1; ext t
  change J₃ (B (f (-t)) (g (-k - -t))) = _
  rw [hJB]; congr 3; ring

/-! ### Commutative Banach Algebra Multiplication and Neumann Series Inverse -/

section BanachAlg

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]

/-- Convolution multiplication on $W_m(R)$ for a commutative Banach $\mathbb{C}$-algebra $R$. -/
noncomputable def wfMul {m : ℕ}
    (f g : WeightedFourier R m) : WeightedFourier R m :=
  wfConv (mul ℂ R) f g

lemma wfMul_def {m : ℕ} (f g : WeightedFourier R m) :
    wfMul f g = wfConv (mul ℂ R) f g := by
  unfold wfMul; rfl

theorem norm_wfMul_le {m : ℕ} (f g : WeightedFourier R m) :
    ‖wfMul f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [wfMul_def]
  calc ‖wfConv (mul ℂ R) f g‖ ≤ ‖mul ℂ R‖ * ‖f‖ * ‖g‖ := norm_wfConv_le (mul ℂ R) f g
    _ ≤ 1 * ‖f‖ * ‖g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (opNorm_mul_le ℂ R) (norm_nonneg f)) (norm_nonneg g)
    _ = ‖f‖ * ‖g‖ := by ring

theorem wfInv_wfMul [CompleteSpace R] {m : ℕ} (f g : WeightedFourier R m) (x : ℝ) :
    wfInv (wfMul f g) x = wfInv f x * wfInv g x := by
  rw [wfMul_def]
  exact wfInv_wfConv (mul ℂ R) f g x

theorem wfMul_comm {m : ℕ} (f g : WeightedFourier R m) :
    wfMul f g = wfMul g f := by
  refine wf_ext_ae ?_
  rw [wfMul_def, wfMul_def]
  filter_upwards [wfConv_ae_eq (mul ℂ R) f g, wfConv_ae_eq (mul ℂ R) g f] with k h1 h2
  rw [h1, h2]
  have hflip : (mul ℂ R).flip = mul ℂ R := by
    ext a b; exact mul_comm b a
  exact congrFun (convolution_symm (mul ℂ R) hflip) k

theorem wfMul_assoc [CompleteSpace R] {m : ℕ} (f g h : WeightedFourier R m) :
    wfMul (wfMul f g) h = wfMul f (wfMul g h) := by
  refine wf_ext_ae ?_
  have hfg := (wf_integrable f).ae_convolution_exists (mul ℂ R) (wf_integrable g)
  have hgk_n := (wf_integrable g).norm.ae_convolution_exists (mul ℝ ℝ) (wf_integrable h).norm
  have hfgk_n := (wf_integrable f).norm.ae_convolution_exists (mul ℝ ℝ)
    ((wf_integrable g).norm.integrable_convolution (mul ℝ ℝ) (wf_integrable h).norm)
  filter_upwards [wfConv_ae_eq (mul ℂ R) (wfMul f g) h, wfConv_ae_eq (mul ℂ R) f (wfMul g h),
    hfgk_n] with k h1 h2 h3
  rw [wfMul_def (wfMul f g) h, wfMul_def f (wfMul g h), h1, h2, wfMul_def f g, wfMul_def g h,
    convolution_congr_ae_left (mul ℂ R) (wfConv_ae_eq (mul ℂ R) f g),
    convolution_congr_ae_right (mul ℂ R) (wfConv_ae_eq (mul ℂ R) g h)]
  exact convolution_assoc (mul ℂ R) (mul ℂ R) (mul ℂ R) (mul ℂ R)
    (fun a b c ↦ mul_assoc a b c) (wf_aestronglyMeasurable f) (wf_aestronglyMeasurable g)
    (wf_aestronglyMeasurable h) hfg hgk_n h3

theorem wfMul_add_left {m : ℕ} (f₁ f₂ g : WeightedFourier R m) :
    wfMul (f₁ + f₂) g = wfMul f₁ g + wfMul f₂ g := by
  simp only [wfMul_def]; exact wfConv_add_left (mul ℂ R) f₁ f₂ g

theorem wfMul_add_right {m : ℕ} (f g₁ g₂ : WeightedFourier R m) :
    wfMul f (g₁ + g₂) = wfMul f g₁ + wfMul f g₂ := by
  simp only [wfMul_def]; exact wfConv_add_right (mul ℂ R) f g₁ g₂

theorem wfMul_sub_left {m : ℕ} (f₁ f₂ g : WeightedFourier R m) :
    wfMul (f₁ - f₂) g = wfMul f₁ g - wfMul f₂ g := by
  simp only [wfMul_def]; exact wfConv_sub_left (mul ℂ R) f₁ f₂ g

theorem wfMul_sub_right {m : ℕ} (f g₁ g₂ : WeightedFourier R m) :
    wfMul f (g₁ - g₂) = wfMul f g₁ - wfMul f g₂ := by
  simp only [wfMul_def]; exact wfConv_sub_right (mul ℂ R) f g₁ g₂

theorem wfMul_smul_left {m : ℕ} (c : ℂ) (f g : WeightedFourier R m) :
    wfMul (c • f) g = c • wfMul f g := by
  simp only [wfMul_def]; exact wfConv_smul_left (mul ℂ R) c f g

theorem wfMul_smul_right {m : ℕ} (c : ℂ) (f g : WeightedFourier R m) :
    wfMul f (c • g) = c • wfMul f g := by
  simp only [wfMul_def]; exact wfConv_smul_right (mul ℂ R) c f g

@[simp]
theorem wfMul_zero_left {m : ℕ} (g : WeightedFourier R m) : wfMul 0 g = 0 := by
  rw [wfMul_def]; exact wfConv_zero_left (mul ℂ R) g

@[simp]
theorem wfMul_zero_right {m : ℕ} (f : WeightedFourier R m) : wfMul f 0 = 0 := by
  rw [wfMul_def]; exact wfConv_zero_right (mul ℂ R) f

theorem wfMapCLM_mulLeft_wfMul [CompleteSpace R] {m : ℕ} (a : R) (f g : WeightedFourier R m) :
    wfMapCLM (mul ℂ R a) (wfMul f g) = wfMul (wfMapCLM (mul ℂ R a) f) g := by
  refine wf_ext_ae ?_
  have hex := (wf_integrable f).ae_convolution_exists (mul ℂ R) (wf_integrable g)
  filter_upwards [wfMapCLM_ae_eq (mul ℂ R a) (wfMul f g), wfConv_ae_eq (mul ℂ R) f g,
    wfConv_ae_eq (mul ℂ R) (wfMapCLM (mul ℂ R a) f) g, hex] with k h1 h2 h3 h4
  rw [h1, wfMul_def, wfMul_def, h2, h3,
    convolution_congr_ae_left (mul ℂ R) (wfMapCLM_ae_eq (mul ℂ R a) f)]
  change (mul ℂ R a) (∫ t, (mul ℂ R) (f t) (g (k - t))) = ∫ t, (a * f t) * g (k - t)
  rw [← (mul ℂ R a).integral_comp_comm h4]
  congr 1; ext t; exact (mul_assoc a (f t) (g (k - t))).symm

theorem wfMapCLM_mulLeft_comp {m : ℕ} (a b : R) (f : WeightedFourier R m) :
    wfMapCLM (mul ℂ R a) (wfMapCLM (mul ℂ R b) f) = wfMapCLM (mul ℂ R (a * b)) f := by
  refine wf_ext_ae ?_
  filter_upwards [wfMapCLM_ae_eq (mul ℂ R a) (wfMapCLM (mul ℂ R b) f),
    wfMapCLM_ae_eq (mul ℂ R b) f, wfMapCLM_ae_eq (mul ℂ R (a * b)) f] with k h1 h2 h3
  rw [h1, h2, h3]; exact (mul_assoc a b (f k)).symm

theorem wfMapCLM_mulLeft_one {m : ℕ} (f : WeightedFourier R m) :
    wfMapCLM (mul ℂ R 1) f = f := by
  refine wf_ext_ae ?_
  filter_upwards [wfMapCLM_ae_eq (mul ℂ R 1) f] with k hk
  simpa using hk

/-- Left convolution multiplication by `f` as a bounded linear operator `W_m(R) →L[ℂ] W_m(R)`. -/
noncomputable def wfMulCLM {m : ℕ} (f : WeightedFourier R m) :
    WeightedFourier R m →L[ℂ] WeightedFourier R m :=
  LinearMap.mkContinuous
    { toFun := wfMul f
      map_add' := wfMul_add_right f
      map_smul' := fun c g ↦ wfMul_smul_right c f g }
    ‖f‖ (norm_wfMul_le f)

lemma wfMulCLM_apply {m : ℕ} (f g : WeightedFourier R m) :
    wfMulCLM f g = wfMul f g := by
  unfold wfMulCLM; rfl

/-- Positive convolution powers `wfPow w n = w^{⋆(n+1)}` in $W_m(R)$. -/
noncomputable def wfPow {m : ℕ} (w : WeightedFourier R m) :
    ℕ → WeightedFourier R m
  | 0 => w
  | n + 1 => wfMul w (wfPow w n)

theorem norm_wfPow_le {m : ℕ} (w : WeightedFourier R m) :
    ∀ n : ℕ, ‖wfPow w n‖ ≤ ‖w‖ ^ (n + 1)
  | 0 => by simp [wfPow]
  | n + 1 => by
      calc ‖wfPow w (n + 1)‖ = ‖wfMul w (wfPow w n)‖ := rfl
        _ ≤ ‖w‖ * ‖wfPow w n‖ := norm_wfMul_le w _
        _ ≤ ‖w‖ * ‖w‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (norm_wfPow_le w n) (norm_nonneg w)
        _ = ‖w‖ ^ (n + 2) := (pow_succ' ‖w‖ (n + 1)).symm

/-- Perturbative Neumann series inverse `h ∈ W_m(R)` such that
`(u₀ + wfInv g x) * (u₀_inv + wfInv h x) = 1` whenever `u₀ * u₀_inv = 1` and
`‖u₀_inv‖ * ‖g‖ < 1`. -/
noncomputable def wfNeumannInv {m : ℕ} (u₀_inv : R)
    (g : WeightedFourier R m) : WeightedFourier R m :=
  let w := wfMapCLM (mul ℂ R u₀_inv) g
  wfMapCLM (mul ℂ R u₀_inv) (∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n)

private lemma wfNeumannInv_summable [CompleteSpace R] {m : ℕ} {u₀_inv : R}
    {g : WeightedFourier R m} (hsmall : ‖u₀_inv‖ * ‖g‖ < 1) :
    let w := wfMapCLM (mul ℂ R u₀_inv) g
    ‖w‖ ≤ ‖u₀_inv‖ * ‖g‖ ∧
    Summable (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1)) • wfPow w n) := by
  intro w
  have hw : ‖w‖ ≤ ‖u₀_inv‖ * ‖g‖ := by
    calc ‖w‖ ≤ ‖mul ℂ R u₀_inv‖ * ‖g‖ := norm_wfMapCLM_le (mul ℂ R u₀_inv) g
      _ ≤ ‖u₀_inv‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (opNorm_mul_apply_le ℂ R u₀_inv) (norm_nonneg g)
  have hw1 : ‖w‖ < 1 := hw.trans_lt hsmall
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left ‖w‖
    simpa only [pow_succ'] using this
  refine ⟨hw, hgeom.of_norm_bounded fun n ↦ ?_⟩
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_wfPow_le w n

/-- Exact algebraic inverse identity in `R × W_m(R)`:
`u₀ * h + u₀_inv * g + g * h = 0`. -/
theorem wfNeumannInv_eq [CompleteSpace R] {m : ℕ} {u₀ u₀_inv : R} (hinv : u₀ * u₀_inv = 1)
    {g : WeightedFourier R m} (hsmall : ‖u₀_inv‖ * ‖g‖ < 1) :
    wfMapCLM (mul ℂ R u₀) (wfNeumannInv u₀_inv g) +
      wfMapCLM (mul ℂ R u₀_inv) g +
      wfMul g (wfNeumannInv u₀_inv g) = 0 := by
  let w := wfMapCLM (mul ℂ R u₀_inv) g
  let S := ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n
  have hsum := (wfNeumannInv_summable hsmall).2
  have hS : S + w + wfMul w S = 0 := by
    have hshift : S = ((-1 : ℂ) ^ 1) • wfPow w 0 +
        ∑' n : ℕ, ((-1 : ℂ) ^ (n + 2)) • wfPow w (n + 1) :=
      hsum.tsum_eq_zero_add
    have hmul : wfMul w S = ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w (n + 1) := by
      rw [← wfMulCLM_apply, (wfMulCLM w).map_tsum hsum]
      congr 1; ext n
      rw [wfMulCLM_apply, wfMul_smul_right]; rfl
    have hneg : ∑' n : ℕ, ((-1 : ℂ) ^ (n + 2)) • wfPow w (n + 1) = -wfMul w S := by
      rw [hmul, ← tsum_neg]
      congr 1; ext n
      rw [pow_succ, mul_neg_one, neg_smul]
    have hS_eq : S = -w + -wfMul w S :=
      calc S = ((-1 : ℂ) ^ 1) • wfPow w 0 +
              ∑' n : ℕ, ((-1 : ℂ) ^ (n + 2)) • wfPow w (n + 1) := hshift
        _ = -w + -wfMul w S := by rw [hneg, pow_one, neg_one_smul]; rfl
    calc S + w + wfMul w S = (-w + -wfMul w S) + w + wfMul w S := by rw [← hS_eq]
      _ = 0 := by abel
  have h1 : wfMapCLM (mul ℂ R u₀) (wfNeumannInv u₀_inv g) = S := by
    rw [wfNeumannInv, wfMapCLM_mulLeft_comp, hinv, wfMapCLM_mulLeft_one]
  have h2 : wfMul g (wfNeumannInv u₀_inv g) = wfMul w S := by
    rw [wfNeumannInv, wfMul_comm g, ← wfMapCLM_mulLeft_wfMul, wfMul_comm S g,
      wfMapCLM_mulLeft_wfMul]
  rw [h1, h2]
  exact hS

/-- Pointwise inverse identity `(u₀ + wfInv g x) * (u₀_inv + wfInv (wfNeumannInv u₀_inv g) x) = 1`.
-/
theorem wfInv_wfNeumannInv_mul [CompleteSpace R] {m : ℕ} {u₀ u₀_inv : R} (hinv : u₀ * u₀_inv = 1)
    {g : WeightedFourier R m} (hsmall : ‖u₀_inv‖ * ‖g‖ < 1) (x : ℝ) :
    (u₀ + wfInv g x) * (u₀_inv + wfInv (wfNeumannInv u₀_inv g) x) = 1 := by
  have heq := congrArg (fun f ↦ wfInv f x) (wfNeumannInv_eq hinv hsmall)
  simp only [wfInv_add, wfInv_zero, wfInv_mapCLM, wfInv_wfMul, mul_apply'] at heq
  calc (u₀ + wfInv g x) * (u₀_inv + wfInv (wfNeumannInv u₀_inv g) x)
      = u₀ * u₀_inv + (u₀ * wfInv (wfNeumannInv u₀_inv g) x +
          u₀_inv * wfInv g x + wfInv g x * wfInv (wfNeumannInv u₀_inv g) x) := by ring
    _ = 1 + 0 := by rw [hinv, heq]
    _ = 1 := add_zero 1

theorem norm_wfNeumannInv_le [CompleteSpace R] {m : ℕ} {u₀_inv : R} {g : WeightedFourier R m}
    {r : ℝ} (hr : ‖u₀_inv‖ * ‖g‖ ≤ r) (hr1 : r < 1) :
    ‖wfNeumannInv u₀_inv g‖ ≤ ‖u₀_inv‖ ^ 2 * ‖g‖ / (1 - r) := by
  have hsmall : ‖u₀_inv‖ * ‖g‖ < 1 := hr.trans_lt hr1
  obtain ⟨hw, _⟩ := wfNeumannInv_summable hsmall
  let w := wfMapCLM (mul ℂ R u₀_inv) g
  have hw1 : ‖w‖ < 1 := hw.trans_lt hsmall
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left ‖w‖
    simpa only [pow_succ'] using this
  have hterm_le : ∀ n : ℕ, ‖((-1 : ℂ) ^ (n + 1)) • wfPow w n‖ ≤ ‖w‖ ^ (n + 1) := fun n ↦ by
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_wfPow_le w n
  have hsum_norm : Summable (fun n : ℕ ↦ ‖((-1 : ℂ) ^ (n + 1)) • wfPow w n‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hS : ‖∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n‖ ≤ ‖w‖ / (1 - ‖w‖) := by
    calc ‖∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n‖
        ≤ ∑' n : ℕ, ‖((-1 : ℂ) ^ (n + 1)) • wfPow w n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ‖w‖ ^ (n + 1) := hsum_norm.tsum_le_tsum hterm_le hgeom
      _ = ‖w‖ * ∑' n : ℕ, ‖w‖ ^ n := by
          simp_rw [pow_succ']
          exact tsum_mul_left
      _ = ‖w‖ / (1 - ‖w‖) := by
          rw [tsum_geometric_of_lt_one (norm_nonneg w) hw1, div_eq_mul_inv]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1w : 1 - r ≤ 1 - ‖w‖ := by linarith
  calc ‖wfNeumannInv u₀_inv g‖
      ≤ ‖mul ℂ R u₀_inv‖ * ‖∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n‖ :=
        norm_wfMapCLM_le (mul ℂ R u₀_inv) _
    _ ≤ ‖u₀_inv‖ * (‖w‖ / (1 - ‖w‖)) :=
        mul_le_mul (opNorm_mul_apply_le ℂ R u₀_inv) hS (norm_nonneg _) (norm_nonneg u₀_inv)
    _ ≤ ‖u₀_inv‖ * ((‖u₀_inv‖ * ‖g‖) / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u₀_inv)
        exact div_le_div₀ (by positivity) hw h1r h1w
    _ = ‖u₀_inv‖ ^ 2 * ‖g‖ / (1 - r) := by ring

/-- Sharp Lipschitz bound for `wfNeumannInv` on the ball `‖u₀_inv‖ * ‖g‖ ≤ r < 1`. -/
theorem norm_wfNeumannInv_sub_le [CompleteSpace R] {m : ℕ} {u₀ u₀_inv : R} (hinv : u₀ * u₀_inv = 1)
    {g₁ g₂ : WeightedFourier R m} {r : ℝ}
    (hr₁ : ‖u₀_inv‖ * ‖g₁‖ ≤ r) (hr₂ : ‖u₀_inv‖ * ‖g₂‖ ≤ r) (hr1 : r < 1) :
    ‖wfNeumannInv u₀_inv g₁ - wfNeumannInv u₀_inv g₂‖ ≤
      (‖u₀_inv‖ / (1 - r)) ^ 2 * ‖g₁ - g₂‖ := by
  let h₁ := wfNeumannInv u₀_inv g₁
  let h₂ := wfNeumannInv u₀_inv g₂
  let d := h₁ - h₂
  let Δg := g₁ - g₂
  have heq1 := wfNeumannInv_eq hinv (hr₁.trans_lt hr1)
  have heq2 := wfNeumannInv_eq hinv (hr₂.trans_lt hr1)
  have hsub : wfMapCLM (mul ℂ R u₀) d + wfMul g₂ d =
      -(wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁) := by
    have hdiff : (wfMapCLM (mul ℂ R u₀) h₁ + wfMapCLM (mul ℂ R u₀_inv) g₁ + wfMul g₁ h₁) -
        (wfMapCLM (mul ℂ R u₀) h₂ + wfMapCLM (mul ℂ R u₀_inv) g₂ + wfMul g₂ h₂) = 0 := by
      rw [heq1, heq2, sub_self]
    have hbilin : wfMul g₁ h₁ - wfMul g₂ h₂ = wfMul Δg h₁ + wfMul g₂ d := by
      rw [wfMul_sub_left, wfMul_sub_right]; abel
    have hl1 : wfMapCLM (mul ℂ R u₀) h₁ - wfMapCLM (mul ℂ R u₀) h₂ =
        wfMapCLM (mul ℂ R u₀) d := (map_sub _ _ _).symm
    have hl2 : wfMapCLM (mul ℂ R u₀_inv) g₁ - wfMapCLM (mul ℂ R u₀_inv) g₂ =
        wfMapCLM (mul ℂ R u₀_inv) Δg := (map_sub _ _ _).symm
    rw [eq_neg_iff_add_eq_zero]
    calc wfMapCLM (mul ℂ R u₀) d + wfMul g₂ d + (wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁)
        = (wfMapCLM (mul ℂ R u₀) h₁ + wfMapCLM (mul ℂ R u₀_inv) g₁ + wfMul g₁ h₁) -
            (wfMapCLM (mul ℂ R u₀) h₂ + wfMapCLM (mul ℂ R u₀_inv) g₂ + wfMul g₂ h₂) := by
          rw [← hl1, ← hl2]
          have : wfMul g₂ d + wfMul Δg h₁ = wfMul g₁ h₁ - wfMul g₂ h₂ := by
            rw [hbilin]; abel
          calc wfMapCLM (mul ℂ R u₀) h₁ - wfMapCLM (mul ℂ R u₀) h₂ + wfMul g₂ d +
                (wfMapCLM (mul ℂ R u₀_inv) g₁ - wfMapCLM (mul ℂ R u₀_inv) g₂ + wfMul Δg h₁)
              = (wfMapCLM (mul ℂ R u₀) h₁ - wfMapCLM (mul ℂ R u₀) h₂) +
                  (wfMapCLM (mul ℂ R u₀_inv) g₁ - wfMapCLM (mul ℂ R u₀_inv) g₂) +
                  (wfMul g₂ d + wfMul Δg h₁) := by abel
            _ = _ := by rw [this]; abel
      _ = 0 := hdiff
  let L : WeightedFourier R m → WeightedFourier R m :=
    fun v ↦ wfMapCLM (mul ℂ R u₀_inv) v + wfMul h₂ v
  have hLd : L (wfMapCLM (mul ℂ R u₀) d + wfMul g₂ d) = d := by
    dsimp only [L]
    rw [map_add, wfMapCLM_mulLeft_comp, mul_comm u₀_inv u₀, hinv, wfMapCLM_mulLeft_one,
      wfMapCLM_mulLeft_wfMul u₀_inv g₂ d, wfMul_add_right, wfMul_comm h₂ (wfMapCLM (mul ℂ R u₀) d),
      ← wfMapCLM_mulLeft_wfMul u₀ d h₂, wfMul_comm d h₂, wfMapCLM_mulLeft_wfMul u₀ h₂ d,
      ← wfMul_assoc h₂ g₂ d, wfMul_comm h₂ g₂]
    have hfact : wfMul (wfMapCLM (mul ℂ R u₀_inv) g₂) d + wfMul (wfMapCLM (mul ℂ R u₀) h₂) d +
        wfMul (wfMul g₂ h₂) d = 0 := by
      rw [← wfMul_add_left, ← wfMul_add_left]
      have h0 : wfMapCLM (mul ℂ R u₀_inv) g₂ + wfMapCLM (mul ℂ R u₀) h₂ + wfMul g₂ h₂ = 0 := by
        simpa only [add_comm (wfMapCLM (mul ℂ R u₀_inv) g₂)] using heq2
      rw [h0, wfMul_zero_left]
    calc d + wfMul (wfMapCLM (mul ℂ R u₀_inv) g₂) d +
          (wfMul (wfMapCLM (mul ℂ R u₀) h₂) d + wfMul (wfMul g₂ h₂) d)
        = d + (wfMul (wfMapCLM (mul ℂ R u₀_inv) g₂) d + wfMul (wfMapCLM (mul ℂ R u₀) h₂) d +
            wfMul (wfMul g₂ h₂) d) := by abel
      _ = d := by rw [hfact, add_zero]
  have hd_eq : d = -L (wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁) := by
    rw [← hLd, hsub]
    dsimp only [L]
    have hneg_mul : ∀ v : WeightedFourier R m, wfMul h₂ (-v) = -wfMul h₂ v := fun v ↦ by
      rw [← neg_one_smul ℂ v, wfMul_smul_right, neg_one_smul]
    rw [map_neg, hneg_mul, neg_add]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbd1 : ‖u₀_inv‖ + ‖h₁‖ ≤ ‖u₀_inv‖ / (1 - r) := by
    have hnorm := norm_wfNeumannInv_le hr₁ hr1
    have hnum : ‖u₀_inv‖ ^ 2 * ‖g₁‖ ≤ ‖u₀_inv‖ * r := by
      calc ‖u₀_inv‖ ^ 2 * ‖g₁‖ = ‖u₀_inv‖ * (‖u₀_inv‖ * ‖g₁‖) := by ring
        _ ≤ ‖u₀_inv‖ * r := mul_le_mul_of_nonneg_left hr₁ (norm_nonneg u₀_inv)
    have hdiv : ‖h₁‖ ≤ ‖u₀_inv‖ * r / (1 - r) :=
      hnorm.trans (div_le_div_of_nonneg_right hnum h1r.le)
    calc ‖u₀_inv‖ + ‖h₁‖ ≤ ‖u₀_inv‖ + ‖u₀_inv‖ * r / (1 - r) := by linarith
      _ = ‖u₀_inv‖ / (1 - r) := by field_simp [h1r.ne']; ring
  have hbd2 : ‖u₀_inv‖ + ‖h₂‖ ≤ ‖u₀_inv‖ / (1 - r) := by
    have hnorm := norm_wfNeumannInv_le hr₂ hr1
    have hnum : ‖u₀_inv‖ ^ 2 * ‖g₂‖ ≤ ‖u₀_inv‖ * r := by
      calc ‖u₀_inv‖ ^ 2 * ‖g₂‖ = ‖u₀_inv‖ * (‖u₀_inv‖ * ‖g₂‖) := by ring
        _ ≤ ‖u₀_inv‖ * r := mul_le_mul_of_nonneg_left hr₂ (norm_nonneg u₀_inv)
    have hdiv : ‖h₂‖ ≤ ‖u₀_inv‖ * r / (1 - r) :=
      hnorm.trans (div_le_div_of_nonneg_right hnum h1r.le)
    calc ‖u₀_inv‖ + ‖h₂‖ ≤ ‖u₀_inv‖ + ‖u₀_inv‖ * r / (1 - r) := by linarith
      _ = ‖u₀_inv‖ / (1 - r) := by field_simp [h1r.ne']; ring
  have hL_bd : ∀ v : WeightedFourier R m, ‖L v‖ ≤ (‖u₀_inv‖ + ‖h₂‖) * ‖v‖ := fun v ↦ by
    calc ‖L v‖ ≤ ‖wfMapCLM (mul ℂ R u₀_inv) v‖ + ‖wfMul h₂ v‖ := norm_add_le _ _
      _ ≤ ‖mul ℂ R u₀_inv‖ * ‖v‖ + ‖h₂‖ * ‖v‖ :=
          add_le_add (norm_wfMapCLM_le _ v) (norm_wfMul_le h₂ v)
      _ ≤ ‖u₀_inv‖ * ‖v‖ + ‖h₂‖ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (opNorm_mul_apply_le ℂ R u₀_inv) (norm_nonneg v))
            le_rfl
      _ = (‖u₀_inv‖ + ‖h₂‖) * ‖v‖ := by ring
  have hR_bd : ‖wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁‖ ≤ (‖u₀_inv‖ + ‖h₁‖) * ‖Δg‖ := by
    calc ‖wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁‖
        ≤ ‖wfMapCLM (mul ℂ R u₀_inv) Δg‖ + ‖wfMul Δg h₁‖ := norm_add_le _ _
      _ ≤ ‖mul ℂ R u₀_inv‖ * ‖Δg‖ + ‖Δg‖ * ‖h₁‖ :=
          add_le_add (norm_wfMapCLM_le _ Δg) (norm_wfMul_le Δg h₁)
      _ ≤ ‖u₀_inv‖ * ‖Δg‖ + ‖Δg‖ * ‖h₁‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (opNorm_mul_apply_le ℂ R u₀_inv) (norm_nonneg Δg))
            le_rfl
      _ = (‖u₀_inv‖ + ‖h₁‖) * ‖Δg‖ := by ring
  calc ‖d‖ = ‖L (wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁)‖ := by rw [hd_eq, norm_neg]
    _ ≤ (‖u₀_inv‖ + ‖h₂‖) * ‖wfMapCLM (mul ℂ R u₀_inv) Δg + wfMul Δg h₁‖ := hL_bd _
    _ ≤ (‖u₀_inv‖ + ‖h₂‖) * ((‖u₀_inv‖ + ‖h₁‖) * ‖Δg‖) :=
        mul_le_mul_of_nonneg_left hR_bd (by positivity)
    _ ≤ (‖u₀_inv‖ / (1 - r)) * ((‖u₀_inv‖ / (1 - r)) * ‖Δg‖) :=
        mul_le_mul hbd2 (mul_le_mul_of_nonneg_right hbd1 (norm_nonneg Δg))
          (by positivity) (by positivity)
    _ = (‖u₀_inv‖ / (1 - r)) ^ 2 * ‖Δg‖ := by ring

theorem wfReflect_wfMapCLM {m : ℕ} {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (L : F₁ →L[ℂ] F₂) (f : WeightedFourier F₁ m) :
    wfReflect (wfMapCLM L f) = wfMapCLM L (wfReflect f) := by
  refine wf_ext_ae ?_
  have h1 : (fun k : ℝ ↦ wfMapCLM L f (-k)) =ᵐ[volume] fun k ↦ L (f (-k)) :=
    (wfMapCLM_ae_eq L f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfMapCLM L f), h1, wfMapCLM_ae_eq L (wfReflect f),
    wfReflect_ae_eq f] with k hk1 hk2 hk3 hk4
  rw [hk1, hk2, hk3, hk4]

theorem wfReflect_wfMul {m : ℕ} (f g : WeightedFourier R m) :
    wfReflect (wfMul f g) = wfMul (wfReflect f) (wfReflect g) := by
  simp only [wfMul_def]; exact wfReflect_wfConv (mul ℂ R) f g

theorem wfReflect_wfPow {m : ℕ} (w : WeightedFourier R m) :
    ∀ n : ℕ, wfReflect (wfPow w n) = wfPow (wfReflect w) n
  | 0 => rfl
  | n + 1 => by simp only [wfPow, wfReflect_wfMul, wfReflect_wfPow w n]

theorem wfReflect_wfNeumannInv [CompleteSpace R] {m : ℕ} {u₀_inv : R} {g : WeightedFourier R m}
    (hsmall : ‖u₀_inv‖ * ‖g‖ < 1) :
    wfReflect (wfNeumannInv u₀_inv g) = wfNeumannInv u₀_inv (wfReflect g) := by
  have hsum := (wfNeumannInv_summable hsmall).2
  rw [wfNeumannInv, wfNeumannInv, wfReflect_wfMapCLM, wfReflect.map_tsum hsum]
  congr 1; congr 1; ext n
  rw [map_smul, wfReflect_wfPow, wfReflect_wfMapCLM]

theorem wfConjReflect_wfMapCLM_mulLeft {m : ℕ}
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJmul : ∀ a b, J (a * b) = J a * J b)
    (a : R) (f : WeightedFourier R m) :
    wfConjReflect J hJ (wfMapCLM (mul ℂ R a) f) =
      wfMapCLM (mul ℂ R (J a)) (wfConjReflect J hJ f) := by
  refine wf_ext_ae ?_
  have h1 : (fun k : ℝ ↦ wfMapCLM (mul ℂ R a) f (-k)) =ᵐ[volume] fun k ↦ (mul ℂ R a) (f (-k)) :=
    (wfMapCLM_ae_eq (mul ℂ R a) f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (wfMapCLM (mul ℂ R a) f), h1,
    wfMapCLM_ae_eq (mul ℂ R (J a)) (wfConjReflect J hJ f),
    wfConjReflect_ae_eq J hJ f] with k hk1 hk2 hk3 hk4
  rw [hk1, hk2, hk3, hk4]
  exact hJmul a (f (-k))

theorem wfConjReflect_wfMul [CompleteSpace R] {m : ℕ}
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJmul : ∀ a b, J (a * b) = J a * J b)
    (f g : WeightedFourier R m) :
    wfConjReflect J hJ (wfMul f g) =
      wfMul (wfConjReflect J hJ f) (wfConjReflect J hJ g) := by
  simp only [wfMul_def]
  exact wfConjReflect_wfConv (mul ℂ R) J hJ J hJ J hJ hJmul f g

theorem wfConjReflect_wfPow [CompleteSpace R] {m : ℕ}
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJmul : ∀ a b, J (a * b) = J a * J b)
    (w : WeightedFourier R m) :
    ∀ n : ℕ, wfConjReflect J hJ (wfPow w n) = wfPow (wfConjReflect J hJ w) n
  | 0 => rfl
  | n + 1 => by
      simp only [wfPow, wfConjReflect_wfMul J hJ hJmul, wfConjReflect_wfPow J hJ hJmul w n]

theorem wfConjReflect_wfNeumannInv [CompleteSpace R] {m : ℕ}
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJmul : ∀ a b, J (a * b) = J a * J b)
    {u₀_inv : R} {g : WeightedFourier R m} (hsmall : ‖u₀_inv‖ * ‖g‖ < 1) :
    wfConjReflect J hJ (wfNeumannInv u₀_inv g) =
      wfNeumannInv (J u₀_inv) (wfConjReflect J hJ g) := by
  let w := wfMapCLM (mul ℂ R u₀_inv) g
  have hsum := (wfNeumannInv_summable hsmall).2
  have hJ_cont : Continuous (wfConjReflect (m := m) J hJ) := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, ← wfConjReflect_sub, norm_wfConjReflect, ← dist_eq_norm]
    exact hy
  have htsum : wfConjReflect J hJ (∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n) =
      ∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow (wfConjReflect J hJ w) n := by
    have h1 := hsum.hasSum
    have h2 : HasSum (fun n : ℕ ↦ wfConjReflect J hJ (((-1 : ℂ) ^ (n + 1)) • wfPow w n))
        (wfConjReflect J hJ (∑' n : ℕ, ((-1 : ℂ) ^ (n + 1)) • wfPow w n)) := by
      have hfin : ∀ s : Finset ℕ,
          ∑ n ∈ s, wfConjReflect J hJ (((-1 : ℂ) ^ (n + 1)) • wfPow w n) =
            wfConjReflect J hJ (∑ n ∈ s, ((-1 : ℂ) ^ (n + 1)) • wfPow w n) := by
        intro s
        refine Finset.induction_on s (by simp [wfConjReflect_zero]) fun a s ha ih ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wfConjReflect_add]
      rw [HasSum] at h1 ⊢
      have ht := (hJ_cont.tendsto _).comp h1
      simpa only [Function.comp_def, hfin] using ht
    rw [h2.tsum_eq.symm]
    congr 1; ext n
    rw [wfConjReflect_smul, wfConjReflect_wfPow J hJ hJmul]
    have hstar : starRingEnd ℂ ((-1 : ℂ) ^ (n + 1)) = (-1 : ℂ) ^ (n + 1) := by simp
    rw [hstar]
  rw [wfNeumannInv, wfNeumannInv, wfConjReflect_wfMapCLM_mulLeft J hJ hJmul, htsum,
    wfConjReflect_wfMapCLM_mulLeft J hJ hJmul]

end BanachAlg

end ConvolutionAlgebra

/-! ### Weighted Hyperbolic Secant Profiles in $W_m(\mathbb{C})$ -/

section WeightedSech

/-- Real-valued weighted hyperbolic secant $x \mapsto e^{\alpha x}/(e^{\beta x} + e^{-\beta x})$.
-/
noncomputable def weightedSechR (α β x : ℝ) : ℝ :=
  Real.exp (α * x) / (Real.exp (β * x) + Real.exp (-β * x))

/-- Scaled hyperbolic tangent $x \mapsto (e^{\beta x} - e^{-\beta x})/(e^{\beta x} + e^{-\beta x})$.
-/
noncomputable def weightedTanhR (β x : ℝ) : ℝ :=
  (Real.exp (β * x) - Real.exp (-β * x)) / (Real.exp (β * x) + Real.exp (-β * x))

/-- Complex-valued weighted hyperbolic secant
$x \mapsto e^{\alpha x}/(e^{\beta x} + e^{-\beta x})$. -/
noncomputable def weightedSech (α β x : ℝ) : ℂ :=
  ((weightedSechR α β x : ℝ) : ℂ)

lemma weightedSechR_def (α β x : ℝ) :
    weightedSechR α β x = Real.exp (α * x) / (Real.exp (β * x) + Real.exp (-β * x)) := by
  unfold weightedSechR; rfl

lemma weightedSech_def (α β x : ℝ) :
    weightedSech α β x = ((weightedSechR α β x : ℝ) : ℂ) := by
  unfold weightedSech; rfl

lemma weightedSechR_pos (α β x : ℝ) : 0 < weightedSechR α β x :=
  div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

lemma weightedSechR_nonneg (α β x : ℝ) : 0 ≤ weightedSechR α β x :=
  (weightedSechR_pos α β x).le

lemma weightedSechR_zero_neg (β x : ℝ) : weightedSechR 0 β (-x) = weightedSechR 0 β x := by
  simp only [weightedSechR_def, zero_mul, neg_zero, mul_neg, neg_mul, neg_neg, add_comm]

lemma weightedSech_zero_neg (β x : ℝ) : weightedSech 0 β (-x) = weightedSech 0 β x := by
  simp only [weightedSech_def, weightedSechR_zero_neg]

lemma abs_weightedTanhR_le_one (β x : ℝ) : |weightedTanhR β x| ≤ 1 := by
  have hd : 0 < Real.exp (β * x) + Real.exp (-β * x) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [weightedTanhR, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  constructor <;> linarith [Real.exp_pos (β * x), Real.exp_pos (-β * x)]

lemma weightedSechR_le_exp {α β : ℝ} (hαβ : |α| < β) (x : ℝ) :
    weightedSechR α β x ≤ Real.exp (-((β - |α|) * |x|)) := by
  have hβ : 0 < β := (abs_nonneg α).trans_lt hαβ
  have hden : Real.exp (β * |x|) ≤ Real.exp (β * x) + Real.exp (-β * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-β * x)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (β * x)]
  have hnum : Real.exp (α * x) ≤ Real.exp (|α| * |x|) := by
    refine Real.exp_le_exp.mpr ?_
    calc α * x ≤ |α * x| := le_abs_self _
      _ = |α| * |x| := abs_mul α x
  calc weightedSechR α β x
      = Real.exp (α * x) / (Real.exp (β * x) + Real.exp (-β * x)) := weightedSechR_def α β x
    _ ≤ Real.exp (|α| * |x|) / Real.exp (β * |x|) :=
        div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _) hden
    _ = Real.exp (|α| * |x| - β * |x|) := (Real.exp_sub _ _).symm
    _ = Real.exp (-((β - |α|) * |x|)) := by congr 1; ring

lemma hasDerivAt_weightedSechR (α β x : ℝ) :
    HasDerivAt (weightedSechR α β) ((α - β * weightedTanhR β x) * weightedSechR α β x) x := by
  have hden_pos : 0 < Real.exp (β * x) + Real.exp (-β * x) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hnum : HasDerivAt (fun t ↦ Real.exp (α * t)) (Real.exp (α * x) * α) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
  have h1 : HasDerivAt (fun t ↦ Real.exp (β * t)) (Real.exp (β * x) * β) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
  have h2 : HasDerivAt (fun t ↦ Real.exp (-β * t)) (Real.exp (-β * x) * (-β)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-β)).exp
  have hden : HasDerivAt (fun t ↦ Real.exp (β * t) + Real.exp (-β * t))
      (Real.exp (β * x) * β + Real.exp (-β * x) * (-β)) x := h1.add h2
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  simp only [weightedTanhR, weightedSechR_def]
  field_simp [hden_pos.ne']
  ring

lemma hasDerivAt_weightedTanhR (β x : ℝ) :
    HasDerivAt (weightedTanhR β) (β * (1 - weightedTanhR β x ^ 2)) x := by
  have hden_pos : 0 < Real.exp (β * x) + Real.exp (-β * x) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : HasDerivAt (fun t ↦ Real.exp (β * t)) (Real.exp (β * x) * β) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).exp
  have h2 : HasDerivAt (fun t ↦ Real.exp (-β * t)) (Real.exp (-β * x) * (-β)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-β)).exp
  have hnum : HasDerivAt (fun t ↦ Real.exp (β * t) - Real.exp (-β * t))
      (Real.exp (β * x) * β - Real.exp (-β * x) * (-β)) x := h1.sub h2
  have hden : HasDerivAt (fun t ↦ Real.exp (β * t) + Real.exp (-β * t))
      (Real.exp (β * x) * β + Real.exp (-β * x) * (-β)) x := h1.add h2
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  simp only [weightedTanhR]
  field_simp [hden_pos.ne']
  ring

lemma contDiff_weightedSechR (α β : ℝ) (N : ℕ∞) :
    ContDiff ℝ N (weightedSechR α β) := by
  unfold weightedSechR
  refine ContDiff.div ?_ ?_ fun x ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  · exact (contDiff_const.mul contDiff_id).exp
  · exact ((contDiff_const.mul contDiff_id).exp).add ((contDiff_const.mul contDiff_id).exp)

lemma contDiff_weightedSech (α β : ℝ) (N : ℕ∞) :
    ContDiff ℝ N (weightedSech α β) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_weightedSechR α β N)

/-- Every derivative of `weightedSechR α β` is a polynomial in `weightedTanhR β` times
`weightedSechR α β`. -/
lemma exists_poly_iteratedDeriv_weightedSechR (α β : ℝ) :
    ∀ n : ℕ, ∃ P : Polynomial ℝ,
      ∀ x : ℝ, iteratedDeriv n (weightedSechR α β) x =
        P.eval (weightedTanhR β x) * weightedSechR α β x
  | 0 => ⟨1, fun x ↦ by simp⟩
  | n + 1 => by
      obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_weightedSechR α β n
      refine ⟨P.derivative * (Polynomial.C β * (1 - Polynomial.X ^ 2)) +
        P * (Polynomial.C α - Polynomial.C β * Polynomial.X), fun x ↦ ?_⟩
      rw [iteratedDeriv_succ, funext hP]
      have hdP : HasDerivAt (fun t ↦ P.eval (weightedTanhR β t))
          (P.derivative.eval (weightedTanhR β x) * (β * (1 - weightedTanhR β x ^ 2))) x :=
        (P.hasDerivAt (weightedTanhR β x)).comp x (hasDerivAt_weightedTanhR β x)
      have hprod : HasDerivAt (fun t ↦ P.eval (weightedTanhR β t) * weightedSechR α β t)
          (P.derivative.eval (weightedTanhR β x) * (β * (1 - weightedTanhR β x ^ 2)) *
            weightedSechR α β x +
            P.eval (weightedTanhR β x) *
              ((α - β * weightedTanhR β x) * weightedSechR α β x)) x :=
        hdP.mul (hasDerivAt_weightedSechR α β x)
      rw [hprod.deriv]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      ring

private lemma iteratedDeriv_ofReal_comp {f : ℝ → ℝ} :
    ∀ n : ℕ, ContDiff ℝ n f →
      ∀ x : ℝ, iteratedDeriv n (fun t ↦ (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ)
  | 0, _, x => by simp
  | n + 1, hf, x => by
      have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
      have hprev : iteratedDeriv n (fun u ↦ (f u : ℂ)) =
          fun t ↦ ((iteratedDeriv n f t : ℝ) : ℂ) := funext (iteratedDeriv_ofReal_comp n hfn)
      rw [iteratedDeriv_succ, hprev, iteratedDeriv_succ]
      have hd : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) x) x :=
        (hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt
      exact (hd.ofReal_comp).deriv

lemma integrable_iteratedFDeriv_weightedSech {α β : ℝ} (hαβ : |α| < β) (n : ℕ) :
    Integrable (iteratedFDeriv ℝ n (weightedSech α β)) volume := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_weightedSechR α β n
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn P.continuous.continuousOn
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hdec : Integrable (fun x : ℝ ↦ max C 0 * Real.exp (-((β - |α|) * |x|))) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hαβ)).const_mul (max C 0)
  have hcont : Continuous (iteratedFDeriv ℝ n (weightedSech α β)) :=
    (contDiff_weightedSech α β n).continuous_iteratedFDeriv le_rfl
  refine hdec.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcoe : iteratedDeriv n (weightedSech α β) x =
      ((iteratedDeriv n (weightedSechR α β) x : ℝ) : ℂ) :=
    iteratedDeriv_ofReal_comp n (contDiff_weightedSechR α β n) x
  rw [hcoe, Complex.norm_real, hP x, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (weightedSechR_nonneg α β x)]
  have ht : weightedTanhR β x ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_weightedTanhR_le_one β x)
  have hPbd : |P.eval (weightedTanhR β x)| ≤ max C 0 := by
    have h1 := hC _ ht
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left C 0)
  exact mul_le_mul hPbd (weightedSechR_le_exp hαβ x) (weightedSechR_nonneg α β x) hC0

private lemma integrable_weighted_fourier_weightedSech {α β : ℝ} (hαβ : |α| < β) (m : ℕ) :
    Integrable (fun k : ℝ ↦ (1 + |k|) ^ m • 𝓕 (weightedSech α β) k) volume := by
  have hint0 : Integrable (weightedSech α β) volume := by
    have h0 := integrable_iteratedFDeriv_weightedSech hαβ 0
    have hcont : Continuous (weightedSech α β) := (contDiff_weightedSech α β 0).continuous
    refine h0.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_iteratedFDeriv_zero]
  have hcont_F : Continuous (𝓕 (weightedSech α β)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint0
  let I₀ : ℝ := ∫ x : ℝ, ‖iteratedFDeriv ℝ 0 (weightedSech α β) x‖
  let Im : ℝ := ∫ x : ℝ, ‖iteratedFDeriv ℝ (m + 2) (weightedSech α β) x‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun x ↦ norm_nonneg _
  have hIm_nn : 0 ≤ Im := integral_nonneg fun x ↦ norm_nonneg _
  let C : ℝ := max (2 ^ (m + 1) * I₀) ((2 ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) * Im)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hdom : Integrable (fun k : ℝ ↦ C * (1 + k ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono'
    (((by fun_prop : Continuous fun k : ℝ ↦ (1 + |k|) ^ m).aestronglyMeasurable).smul
      hcont_F.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < 1 + k ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases le_or_gt |k| 1 with hk | hk
  · have hF0 : ‖𝓕 (weightedSech α β) k‖ ≤ I₀ := by
      have h := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := 0)
        (fun n hn ↦ (Nat.not_lt_zero n hn).elim)
        (fun n _ ↦ integrable_iteratedFDeriv_weightedSech hαβ n) k
      simpa only [pow_zero, one_mul] using h
    have h1 : (1 + |k|) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    have h2 : 1 + k ^ 2 ≤ 2 := by
      have hsq : k ^ 2 ≤ 1 := by
        calc k ^ 2 = |k| ^ 2 := (sq_abs k).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg k) hk 2
          _ = 1 := one_pow 2
      linarith
    calc (1 + |k|) ^ m * ‖𝓕 (weightedSech α β) k‖ * (1 + k ^ 2)
        = (1 + |k|) ^ m * (1 + k ^ 2) * ‖𝓕 (weightedSech α β) k‖ := by ring
      _ ≤ (2 ^ m * 2) * I₀ :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hF0
            (norm_nonneg _) (by positivity)
      _ = 2 ^ (m + 1) * I₀ := by rw [pow_succ]
      _ ≤ C := le_max_left _ _
  · have hFm : (2 * Real.pi * |k|) ^ (m + 2) * ‖𝓕 (weightedSech α β) k‖ ≤ Im := by
      have h := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := m + 2)
        (fun n hn ↦ (contDiff_weightedSech α β ((m + 2 : ℕ) : ℕ∞)).differentiable_iteratedFDeriv
          (mod_cast hn))
        (fun n _ ↦ integrable_iteratedFDeriv_weightedSech hαβ n) k
      simpa only [Real.norm_eq_abs] using h
    have h1 : (1 + |k|) ^ m ≤ (2 * |k|) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have h2 : 1 + k ^ 2 ≤ 2 * |k| ^ 2 := by
      have hsq : 1 ≤ |k| ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
          _ ≤ |k| ^ 2 := pow_le_pow_left₀ zero_le_one hk.le 2
      rw [← sq_abs k]; linarith
    have h2pi : 0 < (2 * Real.pi) ^ (m + 2) := by positivity
    have hpoly : (1 + |k|) ^ m * (1 + k ^ 2) ≤
        (2 ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) * (2 * Real.pi * |k|) ^ (m + 2) := by
      calc (1 + |k|) ^ m * (1 + k ^ 2)
          ≤ (2 * |k|) ^ m * (2 * |k| ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 ^ (m + 1) * |k| ^ (m + 2) := by
            rw [mul_pow, pow_succ, pow_add]; ring
        _ = (2 ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) * (2 * Real.pi * |k|) ^ (m + 2) := by
            rw [mul_pow (2 * Real.pi) |k| (m + 2)]
            field_simp [h2pi.ne']
    calc (1 + |k|) ^ m * ‖𝓕 (weightedSech α β) k‖ * (1 + k ^ 2)
        = (1 + |k|) ^ m * (1 + k ^ 2) * ‖𝓕 (weightedSech α β) k‖ := by ring
      _ ≤ (2 ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) *
            ((2 * Real.pi * |k|) ^ (m + 2) * ‖𝓕 (weightedSech α β) k‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ ≤ (2 ^ (m + 1) / (2 * Real.pi) ^ (m + 2)) * Im :=
          mul_le_mul_of_nonneg_left hFm (by positivity)
      _ ≤ C := le_max_right _ _

/-- Complex conjugation as a continuous conjugate-linear map `ℂ →L⋆[ℂ] ℂ`. -/
noncomputable def complexConjSLM : ℂ →L⋆[ℂ] ℂ :=
  { toFun := starRingEnd ℂ
    map_add' := map_add (starRingEnd ℂ)
    map_smul' := fun c z ↦ map_mul (starRingEnd ℂ) c z
    cont := Complex.continuous_conj }

@[simp]
lemma complexConjSLM_apply (z : ℂ) : complexConjSLM z = starRingEnd ℂ z := by
  unfold complexConjSLM; rfl

lemma norm_complexConjSLM (z : ℂ) : ‖complexConjSLM z‖ = ‖z‖ := Complex.norm_conj z

/-- The weighted hyperbolic secant `x ↦ e^{αx}/(e^{βx} + e^{-βx})` represented as an element
of `WeightedFourier ℂ m` for every `m : ℕ` whenever `|α| < β`. -/
noncomputable def weightedSechW {α β : ℝ} (hαβ : |α| < β) (m : ℕ) : WeightedFourier ℂ m :=
  wfOfIntegrable (integrable_weighted_fourier_weightedSech hαβ m)

theorem wfInv_weightedSechW {α β : ℝ} (hαβ : |α| < β) (m : ℕ) (x : ℝ) :
    wfInv (weightedSechW hαβ m) x = weightedSech α β x := by
  rw [weightedSechW, wfInv_ofIntegrable]
  have hint : Integrable (weightedSech α β) volume := by
    have h0 := integrable_iteratedFDeriv_weightedSech hαβ 0
    refine h0.norm.mono' (contDiff_weightedSech α β 0).continuous.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_iteratedFDeriv_zero]
  have hintF : Integrable (𝓕 (weightedSech α β)) volume :=
    (wf_integrable (weightedSechW hαβ m)).congr (wfOfIntegrable_ae_eq _)
  exact congrFun ((contDiff_weightedSech α β 0).continuous.fourierInv_fourier_eq hint hintF) x

/-- `weightedSechW` is Hermitian (conjugate-symmetric), reflecting real-valuedness of
`weightedSech`. -/
theorem wfConjReflect_weightedSechW {α β : ℝ} (hαβ : |α| < β) (m : ℕ) :
    wfConjReflect complexConjSLM norm_complexConjSLM
      (weightedSechW hαβ m) = weightedSechW hαβ m := by
  refine wf_ext_ae ?_
  have h0 : (fun k : ℝ ↦ weightedSechW hαβ m k) =ᵐ[volume] fun k ↦ 𝓕 (weightedSech α β) k :=
    wfOfIntegrable_ae_eq (integrable_weighted_fourier_weightedSech hαβ m)
  have h1 : (fun k : ℝ ↦ weightedSechW hαβ m (-k)) =ᵐ[volume] fun k ↦ 𝓕 (weightedSech α β) (-k) :=
    h0.comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq _ _ (weightedSechW hαβ m), h1, h0] with k hk1 hk2 hk3
  rw [hk1, hk2, hk3, Real.fourier_real_eq, Real.fourier_real_eq]
  have hint : Integrable (weightedSech α β) volume := by
    have h0' := integrable_iteratedFDeriv_weightedSech hαβ 0
    refine h0'.norm.mono' (contDiff_weightedSech α β 0).continuous.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_iteratedFDeriv_zero]
  have hi : Integrable
      (fun v : ℝ ↦ Real.fourierChar (-(v * (-k))) • weightedSech α β v) volume := by
    refine hint.norm.mono' ?_ (ae_of_all _ fun v ↦ by simp [Circle.norm_smul])
    have hc : Continuous fun v : ℝ ↦ Real.fourierChar (-(v * (-k))) :=
      Real.continuous_fourierChar.comp (by fun_prop)
    exact hc.aestronglyMeasurable.smul (contDiff_weightedSech α β 0).continuous.aestronglyMeasurable
  let Jℝ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  change Jℝ (∫ v : ℝ, Real.fourierChar (-(v * (-k))) • weightedSech α β v) = _
  rw [← Jℝ.integral_comp_comm hi]
  congr 1; ext v
  change (starRingEnd ℂ) (Real.fourierChar (-(v * (-k))) • weightedSech α β v) = _
  simp only [Circle.smul_def, smul_eq_mul, weightedSech_def, map_mul, Complex.conj_ofReal]
  congr 1
  rw [mul_neg, neg_neg, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- When `α = 0`, `weightedSechW` is reflection-invariant, reflecting evenness of `sech(β x)`. -/
theorem wfReflect_weightedSechW_zero {β : ℝ} (hβ : |(0 : ℝ)| < β) (m : ℕ) :
    wfReflect (weightedSechW hβ m) = weightedSechW hβ m := by
  refine wf_ext_ae ?_
  have h0 : (fun k : ℝ ↦ weightedSechW hβ m k) =ᵐ[volume] fun k ↦ 𝓕 (weightedSech 0 β) k :=
    wfOfIntegrable_ae_eq (integrable_weighted_fourier_weightedSech hβ m)
  have h1 : (fun k : ℝ ↦ weightedSechW hβ m (-k)) =ᵐ[volume] fun k ↦ 𝓕 (weightedSech 0 β) (-k) :=
    h0.comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (weightedSechW hβ m), h1, h0] with k hk1 hk2 hk3
  rw [hk1, hk2, hk3, Real.fourier_real_eq, Real.fourier_real_eq,
    ← integral_neg_eq_self _ (volume : Measure ℝ)]
  congr 1; ext v
  rw [weightedSech_zero_neg, neg_mul_neg]

end WeightedSech

end WaterWave
