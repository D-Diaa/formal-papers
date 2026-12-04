module

public import PaperLib.Probability.SingularSPDE.PamEquation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Periodic Multiplier Kernels, Bernstein Bounds, and Besov–Hölder Embeddings on $\mathbb{T}^2$

Under standard Lean axioms, harmonic analysis primitives on the 2-torus $\mathbb{T}^2 =
(\mathbb{R}/\mathbb{Z})^2$
for the 2D parabolic Anderson model:
* Exact Euclidean convolution representation of periodic Fourier multipliers on trigonometric
  polynomials via Schwartz inverse Fourier transforms (without needing periodization).
* Dilation-invariant $L^1$ and weighted $\|z\|^\alpha$ kernel moment bounds and commutator bounds.
* Exact Littlewood–Paley partial-sum identity $\sum_{i=-1}^{j-1} \phi_i(\xi) = \chi(2^{-j}\xi)$,
  uniform $L^\infty$ bounds for $\Delta_j$ and $S_N$, and spectral disjointness.
* Bernstein inequalities for $\partial_m$ and $\Delta$, Besov-to-Hölder regularity for
  $0 < \alpha < 1$, and rapid Fourier decay of mollified distributions.
-/

@[expose] public section

open Filter MeasureTheory Metric Topology UnitAddTorus
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace ProbabilityTheory

/-! ### Section 1: Torus Projection and Euclidean Multiplier Convolution -/

section EuclideanMultiplier

/-- Canonical quotient projection $\mathbb{R}^2 \to \mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$. -/
def torusProj (x : EuclideanSpace ℝ (Fin 2)) : UnitAddTorus (Fin 2) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

@[simp] theorem torusProj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    torusProj x i = (x.ofLp i : UnitAddCircle) := rfl

theorem torusProj_zero : torusProj (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i; simp [torusProj]

theorem torusProj_add (x y : EuclideanSpace ℝ (Fin 2)) :
    torusProj (x + y) = torusProj x + torusProj y := by
  ext i; simp [torusProj, QuotientAddGroup.mk_add]

theorem torusProj_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext i; simp [torusProj, QuotientAddGroup.mk_sub]

theorem continuous_torusProj : Continuous torusProj :=
  continuous_pi fun i ↦
    QuotientAddGroup.continuous_mk.comp ((EuclideanSpace.proj i).continuous)

theorem surjective_torusProj : Function.Surjective torusProj := fun y ↦ by
  have h : ∀ i : Fin 2, ∃ r : ℝ, (r : UnitAddCircle) = y i := fun i ↦
    QuotientAddGroup.mk_surjective (y i)
  choose r hr using h
  refine ⟨WithLp.toLp 2 r, funext fun i ↦ ?_⟩
  simpa [torusProj] using hr i

theorem mFourier_torusProj (k : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    mFourier k (torusProj x) =
      Complex.exp (2 * Real.pi * Complex.I * (@inner ℝ _ _ x (torusFreqVec k) : ℂ)) := by
  have hinner : @inner ℝ _ _ x (torusFreqVec k) = ∑ i : Fin 2, (k i : ℝ) * x.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [torusFreqVec_apply]
  rw [hinner, mFourier, ContinuousMap.coe_mk]
  simp only [torusProj_apply, fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem mFourier_torusProj_sub (k : Fin 2 → ℤ) (u z : EuclideanSpace ℝ (Fin 2)) :
    mFourier k (torusProj (u - z)) =
      mFourier k (torusProj u) *
        Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ z (torusFreqVec k) : ℂ)) := by
  rw [mFourier_torusProj, mFourier_torusProj, inner_sub_left, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_mFourier_two (k : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

theorem mFourier_add_mode (k₁ k₂ : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    mFourier (k₁ + k₂) x = mFourier k₁ x * mFourier k₂ x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_add

/-- **Single-mode Euclidean multiplier identity**: convolving `mFourier k` on $\mathbb{T}^2$ against
the $\mathbb{R}^2$ inverse Fourier transform `𝓕⁻ σ` of a Schwartz symbol multiplies by `σ(k)`. -/
theorem integral_fourierInv_mul_mFourier (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (k : Fin 2 → ℤ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∫ z : EuclideanSpace ℝ (Fin 2),
        (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) * mFourier k (torusProj (u - z)) =
      σ (torusFreqVec k) * mFourier k (torusProj u) := by
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) * mFourier k (torusProj (u - z)) =
        mFourier k (torusProj u) *
          (Real.fourierChar (-(@inner ℝ _ _ z (torusFreqVec k))) •
            (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z)) := fun z ↦ by
    rw [mFourier_torusProj_sub, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hexp :
        Complex.exp ((2 * Real.pi * -@inner ℝ _ _ z (torusFreqVec k) : ℝ) * Complex.I) =
          Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ z (torusFreqVec k) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [h1, integral_const_mul, ← Real.fourier_eq]
  have hinv : 𝓕 (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ)) (torusFreqVec k) =
      σ (torusFreqVec k) := by
    have h : 𝓕 (𝓕⁻ σ) = σ := FourierTransform.fourier_fourierInv_eq σ
    rw [← SchwartzMap.fourierInv_coe σ, ← SchwartzMap.fourier_coe (𝓕⁻ σ), h]
  rw [hinv, mul_comm]

/-- **Trigonometric-polynomial Euclidean multiplier identity**. -/
theorem integral_fourierInv_mul_trigPoly (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∫ z : EuclideanSpace ℝ (Fin 2),
        (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
          (∑ k ∈ S, c k * mFourier k (torusProj (u - z))) =
      ∑ k ∈ S, σ (torusFreqVec k) * c k * mFourier k (torusProj u) := by
  have hre : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        (∑ k ∈ S, c k * mFourier k (torusProj (u - z)))) =
      fun z ↦ ∑ k ∈ S, c k * ((𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        mFourier k (torusProj (u - z))) := funext fun z ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hK : Integrable (𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    have hi : Integrable (fun z ↦ (𝓕⁻ σ) z) volume := (𝓕⁻ σ).integrable
    exact hi.congr (Filter.Eventually.of_forall fun z ↦
      congr_fun (SchwartzMap.fourierInv_coe σ) z)
  have hint : ∀ k ∈ S, Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      c k * ((𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        mFourier k (torusProj (u - z)))) volume := fun k _ ↦ by
    refine (hK.norm.const_mul ‖c k‖).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
          c k * ((𝓕⁻ σ) z * mFourier k (torusProj (u - z)))) :=
        continuous_const.mul ((𝓕⁻ σ).continuous.mul
          ((mFourier k).continuous.comp (continuous_torusProj.comp
            (continuous_const.sub continuous_id))))
      exact hcont.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun z ↦ by simp [SchwartzMap.fourierInv_coe])
    · rw [norm_mul, norm_mul, norm_mFourier_two, mul_one]
  rw [hre, integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_fourierInv_mul_mFourier]; ring

/-- Uniform $L^\infty$ multiplier bound on trigonometric polynomials via `∫ ‖𝓕⁻ σ‖`. -/
theorem norm_trigPoly_multiplier_le (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (S : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖∑ k ∈ S, c k * mFourier k y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖∑ k ∈ S, σ (torusFreqVec k) * c k * mFourier k x‖ ≤
      (∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) * M := by
  obtain ⟨u, rfl⟩ := surjective_torusProj x
  rw [← integral_fourierInv_mul_trigPoly σ S c u]
  have hK : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) volume := by
    have hi : Integrable (fun z ↦ ‖(𝓕⁻ σ) z‖) volume := (𝓕⁻ σ).integrable.norm
    exact hi.congr (Filter.Eventually.of_forall fun z ↦ by simp [SchwartzMap.fourierInv_coe])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖(𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
          (∑ k ∈ S, c k * mFourier k (torusProj (u - z)))‖
      ≤ ∫ z, ‖𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z‖ * M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hK.mul_const M) (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    _ = (∫ z, ‖𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) * M := integral_mul_const M _

/-- Build a Schwartz function from a smooth compactly supported symbol. -/
noncomputable def compSuppToSchwartz {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  hcs.toSchwartzMap hcd

@[simp] theorem compSuppToSchwartz_apply {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ξ : EuclideanSpace ℝ (Fin 2)) :
    compSuppToSchwartz hcd hcs ξ = f ξ :=
  hcs.toSchwartzMap_toFun hcd ξ

/-- Scale-invariant $L^\infty$ multiplier bound for dilated compactly supported smooth symbols
`ξ ↦ σ (c • ξ)` ($c \ne 0$). -/
theorem norm_trigPoly_multiplier_comp_smul_le {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {c : ℝ} (hc : c ≠ 0)
    (S : Finset (Fin 2 → ℤ)) (coef : (Fin 2 → ℤ) → ℂ) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖∑ k ∈ S, coef k * mFourier k y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖∑ k ∈ S, f (c • torusFreqVec k) * coef k * mFourier k x‖ ≤
      (∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ f z‖) * M := by
  have hcd_c : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ f (c • ξ)) :=
    hcd.comp (contDiff_const_smul c)
  have hcs_c : HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ f (c • ξ)) :=
    hcs.comp_homeomorph (Homeomorph.smul (Units.mk0 c hc))
  let σc := compSuppToSchwartz hcd_c hcs_c
  have hcoe : (σc : EuclideanSpace ℝ (Fin 2) → ℂ) = fun ξ ↦ f (c • ξ) :=
    funext (compSuppToSchwartz_apply hcd_c hcs_c)
  have hbd := norm_trigPoly_multiplier_le σc S coef hM x
  simp only [hcoe] at hbd
  rwa [TauCeti.integral_norm_fourierInv_comp_smul f hc] at hbd

/-- Integrability of `‖y‖ ^ α * ‖𝓕⁻ σ y‖` for any `α ≥ 0` and Schwartz function `σ`. -/
theorem integrable_norm_rpow_mul_fourierInv (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖y‖ ^ α * ‖𝓕⁻ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) y‖) volume := by
  let k : ℕ := Nat.ceil α
  have hk_ge : α ≤ (k : ℝ) := Nat.le_ceil α
  have hint_top : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖y‖ ^ k) * ‖(𝓕⁻ σ) y‖) volume := by
    have h0 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖(𝓕⁻ σ) y‖) volume :=
      (𝓕⁻ σ).integrable.norm
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ k * ‖(𝓕⁻ σ) y‖) volume := by
      simpa using (𝓕⁻ σ).integrable_pow_mul volume k
    exact (h0.add h1).congr (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.add_apply]; ring)
  refine hint_top.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact (((continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul
      (𝓕⁻ σ).continuous.norm).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [SchwartzMap.fourierInv_coe])
  · rw [Real.norm_of_nonneg (by positivity), SchwartzMap.fourierInv_coe]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · calc ‖y‖ ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow (norm_nonneg _) hy hα
        _ = 1 := Real.one_rpow α
        _ ≤ 1 + ‖y‖ ^ k := le_add_of_nonneg_right (by positivity)
    · calc ‖y‖ ^ α ≤ ‖y‖ ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy.le hk_ge
        _ = ‖y‖ ^ k := Real.rpow_natCast ‖y‖ k
        _ ≤ 1 + ‖y‖ ^ k := le_add_of_nonneg_left zero_le_one

/-- Exact dilation scaling for the weighted `‖z‖ ^ α` kernel moment of `𝓕⁻ (f (c • ·))`. -/
theorem integral_norm_rpow_mul_fourierInv_comp_smul (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {c α : ℝ} (hc : 0 < c) :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ α * ‖𝓕⁻ (fun ξ ↦ f (c • ξ)) z‖ =
      c ^ α * ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ α * ‖𝓕⁻ f y‖ := by
  simp_rw [TauCeti.fourierInv_comp_smul f c, norm_smul, norm_inv, Real.norm_eq_abs, abs_abs]
  have hre : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖z‖ ^ α * (|c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))|⁻¹ * ‖𝓕⁻ f (c⁻¹ • z)‖) =
        (c ^ α * |c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))|⁻¹) *
          (‖c⁻¹ • z‖ ^ α * ‖𝓕⁻ f (c⁻¹ • z)‖) := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), Real.mul_rpow (by positivity)
      (norm_nonneg z), Real.inv_rpow hc.le]
    have hcp : c ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
    field_simp [hcp]
  simp_rw [hre, integral_const_mul,
    Measure.integral_comp_inv_smul volume (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ α * ‖𝓕⁻ f y‖),
    smul_eq_mul, ← mul_assoc]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hc.ne')), mul_one]

/-- **Trigonometric-polynomial commutator bound** for a dilated compactly supported smooth symbol
`ξ ↦ f (c • ξ)` ($c > 0$). Used in the proof of the GIP three-term commutator estimate. -/
theorem norm_trigPoly_commutator_comp_smul_le {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (SF SG : Finset (Fin 2 → ℤ)) (cF cG : (Fin 2 → ℤ) → ℂ) {K M : ℝ}
    (hF : ∀ u z : EuclideanSpace ℝ (Fin 2),
      ‖(∑ k₁ ∈ SF, cF k₁ * mFourier k₁ (torusProj (u - z))) -
        (∑ k₁ ∈ SF, cF k₁ * mFourier k₁ (torusProj u))‖ ≤ K * ‖z‖ ^ α)
    (hG : ∀ y : UnitAddTorus (Fin 2), ‖∑ k₂ ∈ SG, cG k₂ * mFourier k₂ y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖(∑ k₁ ∈ SF, ∑ k₂ ∈ SG, f (c • torusFreqVec (k₁ + k₂)) * (cF k₁ * cG k₂) *
        mFourier (k₁ + k₂) x) -
      (∑ k₁ ∈ SF, cF k₁ * mFourier k₁ x) *
        (∑ k₂ ∈ SG, f (c • torusFreqVec k₂) * cG k₂ * mFourier k₂ x)‖ ≤
      c ^ α * (∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ α * ‖𝓕⁻ f y‖) * K * M := by
  obtain ⟨u, rfl⟩ := surjective_torusProj x
  have hcd_c : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ f (c • ξ)) :=
    hcd.comp (contDiff_const_smul c)
  have hcs_c : HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ f (c • ξ)) :=
    hcs.comp_homeomorph (Homeomorph.smul (Units.mk0 c hc.ne'))
  let σc := compSuppToSchwartz hcd_c hcs_c
  have hcoe : (σc : EuclideanSpace ℝ (Fin 2) → ℂ) = fun ξ ↦ f (c • ξ) :=
    funext (compSuppToSchwartz_apply hcd_c hcs_c)
  let F : UnitAddTorus (Fin 2) → ℂ := fun y ↦ ∑ k₁ ∈ SF, cF k₁ * mFourier k₁ y
  let G : UnitAddTorus (Fin 2) → ℂ := fun y ↦ ∑ k₂ ∈ SG, cG k₂ * mFourier k₂ y
  have hK : Integrable (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    have hi : Integrable (fun z ↦ (𝓕⁻ σc) z) volume := (𝓕⁻ σc).integrable
    exact hi.congr (Filter.Eventually.of_forall fun z ↦
      congr_fun (SchwartzMap.fourierInv_coe σc) z)
  have hKn : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) volume := hK.norm
  -- Express both terms as integrals against `𝓕⁻ σc`
  have hprod_int : ∫ z : EuclideanSpace ℝ (Fin 2),
      (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) * (F (torusProj (u - z)) * G (torusProj (u - z))) =
      ∑ k₁ ∈ SF, ∑ k₂ ∈ SG, f (c • torusFreqVec (k₁ + k₂)) * (cF k₁ * cG k₂) *
        mFourier (k₁ + k₂) (torusProj u) := by
    have hre : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
          (F (torusProj (u - z)) * G (torusProj (u - z)))) =
        fun z ↦ ∑ k₁ ∈ SF, ∑ k₂ ∈ SG, (cF k₁ * cG k₂) *
          ((𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
            mFourier (k₁ + k₂) (torusProj (u - z))) := funext fun z ↦ by
      dsimp only [F, G]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [mFourier_add_mode]; ring
    have hint : ∀ k₁ ∈ SF, ∀ k₂ ∈ SG, Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (cF k₁ * cG k₂) * ((𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
          mFourier (k₁ + k₂) (torusProj (u - z)))) volume := fun k₁ _ k₂ _ ↦ by
      refine (hKn.const_mul ‖cF k₁ * cG k₂‖).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
      · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
            (cF k₁ * cG k₂) * ((𝓕⁻ σc) z * mFourier (k₁ + k₂) (torusProj (u - z)))) :=
          continuous_const.mul ((𝓕⁻ σc).continuous.mul
            ((mFourier (k₁ + k₂)).continuous.comp (continuous_torusProj.comp
              (continuous_const.sub continuous_id))))
        exact hcont.aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun z ↦ by simp [SchwartzMap.fourierInv_coe])
      · rw [norm_mul, norm_mul, norm_mul, norm_mFourier_two, mul_one]
    rw [hre, integral_finsetSum SF fun k₁ hk₁ ↦
      integrable_finsetSum SG fun k₂ hk₂ ↦ hint k₁ hk₁ k₂ hk₂]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [integral_finsetSum SG fun k₂ hk₂ ↦ hint k₁ hk₁ k₂ hk₂]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [integral_const_mul, integral_fourierInv_mul_mFourier, hcoe]; ring
  have hG_int : ∫ z : EuclideanSpace ℝ (Fin 2),
      (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) * (F (torusProj u) * G (torusProj (u - z))) =
      F (torusProj u) * ∑ k₂ ∈ SG, f (c • torusFreqVec k₂) * cG k₂ * mFourier k₂ (torusProj u) := by
    have hre : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) * (F (torusProj u) * G (torusProj (u - z)))) =
        fun z ↦ F (torusProj u) *
          ((𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) * G (torusProj (u - z))) :=
      funext fun z ↦ by ring
    rw [hre, integral_const_mul, integral_fourierInv_mul_trigPoly σc SG cG u]
    simp only [hcoe]
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        (F (torusProj (u - z)) * G (torusProj (u - z)))) volume := by
    have hFcont : Continuous F :=
      continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (mFourier _).continuous
    have hGcont : Continuous G :=
      continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (mFourier _).continuous
    obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn hFcont.continuousOn
    refine (hKn.mul_const (max 0 BF * max 0 M)).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (𝓕⁻ σc) z * (F (torusProj (u - z)) * G (torusProj (u - z)))) :=
        (𝓕⁻ σc).continuous.mul
          ((hFcont.comp (continuous_torusProj.comp (continuous_const.sub continuous_id))).mul
           (hGcont.comp (continuous_torusProj.comp (continuous_const.sub continuous_id))))
      exact hcont.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun z ↦ by simp [SchwartzMap.fourierInv_coe])
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_mul ((hBF _ (Set.mem_univ _)).trans (le_max_right 0 BF))
        ((hG _).trans (le_max_right 0 M)) (norm_nonneg _) (le_max_left 0 BF)
  have hint_G : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        (F (torusProj u) * G (torusProj (u - z)))) volume := by
    have hGcont : Continuous G :=
      continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (mFourier _).continuous
    refine (hKn.mul_const (‖F (torusProj u)‖ * max 0 M)).mono' ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (𝓕⁻ σc) z * (F (torusProj u) * G (torusProj (u - z)))) :=
        (𝓕⁻ σc).continuous.mul
          (continuous_const.mul (hGcont.comp (continuous_torusProj.comp
            (continuous_const.sub continuous_id))))
      exact hcont.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun z ↦ by simp [SchwartzMap.fourierInv_coe])
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left ((hG _).trans (le_max_right 0 M)) (norm_nonneg _)
  have hsub : (∑ k₁ ∈ SF, ∑ k₂ ∈ SG, f (c • torusFreqVec (k₁ + k₂)) * (cF k₁ * cG k₂) *
      mFourier (k₁ + k₂) (torusProj u)) -
      F (torusProj u) * (∑ k₂ ∈ SG, f (c • torusFreqVec k₂) * cG k₂ * mFourier k₂ (torusProj u)) =
      ∫ z : EuclideanSpace ℝ (Fin 2), (𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
        ((F (torusProj (u - z)) - F (torusProj u)) * G (torusProj (u - z))) := by
    rw [← hprod_int, ← hG_int, ← integral_sub hint_prod hint_G]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  rw [hsub]
  have hK0 : 0 ≤ K := by
    have := hF u 0
    simp only [sub_zero, sub_self, norm_zero] at this
    by_cases hα0 : α = 0
    · subst hα0; simpa using this
    · have := hF u (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)))
      have hpos : (0 : ℝ) < ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ α :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
          have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at this) α
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) hpos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hG 0)
  have hint_wt : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (‖z‖ ^ α * ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) * (K * M)) volume :=
    (integrable_norm_rpow_mul_fourierInv σc hα).mul_const (K * M)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖(𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z) *
          ((F (torusProj (u - z)) - F (torusProj u)) * G (torusProj (u - z)))‖
      ≤ ∫ z, (‖z‖ ^ α * ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) * (K * M) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_wt (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [norm_mul, norm_mul]
        have h1 : ‖F (torusProj (u - z)) - F (torusProj u)‖ * ‖G (torusProj (u - z))‖ ≤
            (K * ‖z‖ ^ α) * M :=
          mul_le_mul (hF u z) (hG _) (norm_nonneg _) (by positivity)
        calc ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖ *
              (‖F (torusProj (u - z)) - F (torusProj u)‖ * ‖G (torusProj (u - z))‖)
            ≤ ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖ * ((K * ‖z‖ ^ α) * M) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = (‖z‖ ^ α * ‖𝓕⁻ (σc : EuclideanSpace ℝ (Fin 2) → ℂ) z‖) * (K * M) := by ring
    _ = (∫ z, ‖z‖ ^ α * ‖𝓕⁻ (fun ξ ↦ f (c • ξ)) z‖) * (K * M) := by
        rw [integral_mul_const, hcoe]
    _ = c ^ α * (∫ y, ‖y‖ ^ α * ‖𝓕⁻ f y‖) * K * M := by
        rw [integral_norm_rpow_mul_fourierInv_comp_smul f hc]; ring

end EuclideanMultiplier

/-! ### Section 2: Littlewood–Paley Identities, Smooth Cutoffs, and Uniform Block Bounds -/

section LittlewoodPaleyKernels

/-- **Exact Littlewood–Paley partial-sum identity**: for every dyadic Littlewood–Paley partition
`(χ, ϱ)` and every $j \in \mathbb{N}$, $\sum_{i=-1}^{j-1} \phi_i(\xi) = \chi(2^{-j}\xi)$. -/
theorem sum_lpSymbol_Icc_eq_chi_dilate {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), lpSymbol χ ϱ i ξ =
      χ (((2 : ℝ) ^ (-(j : ℤ))) • ξ) := by
  have h1 := hLP.2.2.2.2 ξ
  have h2 := hLP.2.2.2.2 (((2 : ℝ) ^ (-(j : ℤ))) • ξ)
  have htail : HasSum (fun n : ℕ ↦ ϱ (((2 : ℝ) ^ (-((n + j : ℕ) : ℤ))) • ξ))
      ((1 - χ ξ) - ∑ m ∈ Finset.range j, ϱ (((2 : ℝ) ^ (-(m : ℤ))) • ξ)) :=
    (hasSum_nat_add_iff' j).mpr h1
  have h2' : HasSum (fun n : ℕ ↦ ϱ (((2 : ℝ) ^ (-((n + j : ℕ) : ℤ))) • ξ))
      (1 - χ (((2 : ℝ) ^ (-(j : ℤ))) • ξ)) :=
    h2.congr_fun fun n ↦ by
      rw [smul_smul]; congr 2
      rw [show (-((n + j : ℕ) : ℤ)) = -(n : ℤ) + -(j : ℤ) by omega, zpow_add₀ (by norm_num)]
  have heq : 1 - χ (((2 : ℝ) ^ (-(j : ℤ))) • ξ) =
      (1 - χ ξ) - ∑ m ∈ Finset.range j, ϱ (((2 : ℝ) ^ (-(m : ℤ))) • ξ) :=
    h2'.unique htail
  have hsum_range : ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), lpSymbol χ ϱ i ξ =
      χ ξ + ∑ m ∈ Finset.range j, ϱ (((2 : ℝ) ^ (-(m : ℤ))) • ξ) := by
    have hsplit : Finset.Icc (-1 : ℤ) ((j : ℤ) - 1) =
        insert (-1 : ℤ) ((Finset.range j).image (fun m : ℕ ↦ (m : ℤ))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases eq_or_lt_of_le hlo with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨i.toNat, by omega, by omega⟩
      · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), lpSymbol_neg_one,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    exact congrArg (χ ξ + ·)
      (Finset.sum_congr rfl fun m _ ↦ lpSymbol_of_nonneg χ ϱ (Nat.cast_nonneg m) ξ)
  rw [hsum_range]; linarith

/-- Equivalent `Finset.range` form: for $N \ge 1$,
$\sum_{n=0}^{N-1} \phi_{n-1}(\xi) = \chi(2^{-(N-1)} \xi)$. -/
theorem sum_lpSymbol_range_eq_chi_dilate {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {N : ℕ} (hN : 1 ≤ N) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∑ n ∈ Finset.range N, lpSymbol χ ϱ ((n : ℤ) - 1) ξ =
      χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • ξ) := by
  rw [← sum_lpSymbol_Icc_eq_chi_dilate hLP (N - 1) ξ]
  symm
  refine Finset.sum_nbij (fun i ↦ (i + 1).toNat) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
    dsimp only at h; omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    exact ⟨(n : ℤ) - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega

/-- Smooth radial ball cutoff equal to `1` on `‖ξ‖ ≤ r₁` and `0` on `r₂ ≤ ‖ξ‖` ($0 < r_1 < r_2$). -/
noncomputable def pamBallCutoff (r₁ r₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖ξ‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

theorem contDiff_pamBallCutoff (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (pamBallCutoff r₁ r₂) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem pamBallCutoff_eq_one {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ ≤ r₁) : pamBallCutoff r₁ r₂ ξ = 1 :=
  Real.smoothTransition.one_of_one_le <| (le_div_iff₀ (by nlinarith)).mpr <| by
    nlinarith [norm_nonneg ξ]

theorem pamBallCutoff_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : r₂ ≤ ‖ξ‖) : pamBallCutoff r₁ r₂ ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by nlinarith)

/-- Smooth enlarged annulus cutoff `annulusCutoff` equal to `1` on `3/4 ≤ ‖ξ‖ ≤ 8/3` and
supported in `1/2 ≤ ‖ξ‖ ≤ 4`. -/
noncomputable def pamAnnulusCutoff (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pamBallCutoff (8 / 3) (7 / 2) ξ * (1 - pamBallCutoff (5 / 8) (3 / 4) ξ)

theorem contDiff_pamAnnulusCutoff : ContDiff ℝ ∞ pamAnnulusCutoff :=
  (contDiff_pamBallCutoff _ _).mul (contDiff_const.sub (contDiff_pamBallCutoff _ _))

theorem pamAnnulusCutoff_eq_one {ξ : EuclideanSpace ℝ (Fin 2)}
    (hlo : 3 / 4 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 8 / 3) : pamAnnulusCutoff ξ = 1 := by
  rw [pamAnnulusCutoff, pamBallCutoff_eq_one (by norm_num) (by norm_num) hhi,
    pamBallCutoff_eq_zero (by norm_num) (by norm_num) hlo]; ring

theorem pamAnnulusCutoff_eq_zero_of_norm_le {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ‖ξ‖ ≤ 5 / 8) : pamAnnulusCutoff ξ = 0 := by
  rw [pamAnnulusCutoff, pamBallCutoff_eq_one (by norm_num) (by norm_num) hξ]; ring

theorem pamAnnulusCutoff_eq_zero_of_le_norm {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : 7 / 2 ≤ ‖ξ‖) : pamAnnulusCutoff ξ = 0 := by
  rw [pamAnnulusCutoff, pamBallCutoff_eq_zero (by norm_num) (by norm_num) hξ]; ring

theorem tsupport_pamAnnulusCutoff_subset :
    tsupport pamAnnulusCutoff ⊆ {ξ : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} :=
  closure_minimal (fun ξ hξ ↦ by
    simp only [Set.mem_ofPred_eq]
    exact ⟨by by_contra h; exact hξ (pamAnnulusCutoff_eq_zero_of_norm_le (by linarith)),
      by by_contra h; exact hξ (pamAnnulusCutoff_eq_zero_of_le_norm (by linarith))⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

theorem hasCompactSupport_pamAnnulusCutoff : HasCompactSupport pamAnnulusCutoff :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (tsupport_pamAnnulusCutoff_subset (subset_tsupport _ hξ)).2

theorem hasCompactSupport_ofReal_lpChi {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (χ ξ : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4 / 3)) fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hLP.2.2.1 (subset_tsupport χ (by simpa [Function.mem_support] using hξ))

theorem hasCompactSupport_ofReal_lpRho {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ϱ ξ : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (8 / 3)) fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hLP.2.2.2.1 (subset_tsupport ϱ (by simpa [Function.mem_support] using hξ))).2

/-- Universal $L^1$-kernel constant for a dyadic Littlewood–Paley partition `(χ, ϱ)`. -/
noncomputable def lpKernelConst (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  1 + (∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) z‖) +
    (∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) z‖)

theorem lpKernelConst_pos (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 < lpKernelConst χ ϱ := by
  unfold lpKernelConst
  have h1 : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  linarith

/-- Uniform $L^\infty$ bound for `torusLPBlock χ ϱ j` on any distribution with finite Fourier
support (i.e., a trigonometric polynomial). -/
theorem norm_torusLPBlock_le_of_finite_freq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℤ) (hj : -1 ≤ j)
    {u : TorusDistribution 2} {S : Finset (Fin 2 → ℤ)}
    (huS : ∀ k : Fin 2 → ℤ, k ∉ S → u.val k = 0) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖∑ k ∈ S, u.val k * mFourier k y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖torusLPBlock χ ϱ j u x‖ ≤ lpKernelConst χ ϱ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hrewrite : torusLPBlock χ ϱ j u x =
      ∑ k ∈ S, (lpSymbol χ ϱ j (torusFreqVec k) : ℂ) * u.val k * mFourier k x := by
    rw [torusLPBlock_def]
    refine Finset.sum_subset_zero_on_sdiff (s₁ := torusFreqCube 2 j ∩ S) (s₂ := torusFreqCube 2 j)
      Finset.inter_subset_left (fun k hk ↦ ?_) (fun _ _ ↦ rfl) |>.symm.trans ?_
    · simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hk
      rw [huS k (hk.2 hk.1), mul_zero, zero_mul]
    · exact Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
        (fun k hk ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hk
          have hnot : k ∉ torusFreqCube 2 j := fun h ↦ hk.2 h hk.1
          rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hnot,
            Complex.ofReal_zero, zero_mul, zero_mul])
        (fun _ _ ↦ rfl)
  rw [hrewrite]
  rcases eq_or_lt_of_le hj with rfl | hjgt
  · simp_rw [lpSymbol_neg_one]
    have hcd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (χ ξ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hLP.1
    have hcs := hasCompactSupport_ofReal_lpChi hLP
    have hbd := norm_trigPoly_multiplier_comp_smul_le hcd hcs (c := 1) one_ne_zero S u.val hM x
    simp only [one_smul] at hbd
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    have h2 : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    unfold lpKernelConst; linarith
  · have hj0 : 0 ≤ j := by omega
    simp_rw [lpSymbol_of_nonneg χ ϱ hj0]
    have hcd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ϱ ξ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hLP.2.1
    have hcs := hasCompactSupport_ofReal_lpRho hLP
    have hc : (2 : ℝ) ^ (-j) ≠ 0 := (zpow_pos two_pos (-j)).ne'
    have hbd := norm_trigPoly_multiplier_comp_smul_le hcd hcs hc S u.val hM x
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    have h1 : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (χ ξ : ℂ)) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    unfold lpKernelConst; linarith

/-- Definitional expansion of `torusLPPartialSum`. -/
theorem torusLPPartialSum_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (N : ℕ)
    (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)) :
    torusLPPartialSum χ ϱ N u x = ∑ n ∈ Finset.range N, torusLPBlock χ ϱ ((n : ℤ) - 1) u x := rfl

/-- Definitional expansion of `torusContinuousRep`. -/
theorem pamContRep_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : TorusDistribution 2) (x : UnitAddTorus (Fin 2)) :
    torusContinuousRep χ ϱ u x = ∑' n : ℕ, torusLPBlock χ ϱ ((n : ℤ) - 1) u x := rfl

/-- Definitional expansion of `mollifierFourierTransform`. -/
theorem mollifierFourierTransform_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ζ : EuclideanSpace ℝ (Fin 2)) :
    mollifierFourierTransform φ ζ = ∫ x : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-2 * Real.pi * Complex.I * (@inner ℝ _ _ ζ x : ℂ)) * (φ x : ℂ) := rfl

/-- Uniform $L^\infty$ bound for `torusLPPartialSum χ ϱ N` ($N \ge 1$) on finite-frequency
distributions. -/
theorem norm_torusLPPartialSum_le_of_finite_freq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {N : ℕ} (hN : 1 ≤ N)
    {u : TorusDistribution 2} {S : Finset (Fin 2 → ℤ)}
    (huS : ∀ k : Fin 2 → ℤ, k ∉ S → u.val k = 0) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖∑ k ∈ S, u.val k * mFourier k y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖torusLPPartialSum χ ϱ N u x‖ ≤ lpKernelConst χ ϱ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hrewrite : torusLPPartialSum χ ϱ N u x =
      ∑ k ∈ S, (χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) : ℂ) *
        u.val k * mFourier k x := by
    rw [torusLPPartialSum_apply]
    have hblk : ∀ n ∈ Finset.range N, torusLPBlock χ ϱ ((n : ℤ) - 1) u x =
        ∑ k ∈ S, (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * u.val k * mFourier k x := by
      intro n _
      rw [torusLPBlock_def]
      refine Finset.sum_subset_zero_on_sdiff (s₁ := torusFreqCube 2 ((n : ℤ) - 1) ∩ S)
        Finset.inter_subset_left (fun k hk ↦ ?_) (fun _ _ ↦ rfl) |>.symm.trans ?_
      · simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hk
        rw [huS k (hk.2 hk.1), mul_zero, zero_mul]
      · exact Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
          (fun k hk ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hk
            have hnot : k ∉ torusFreqCube 2 ((n : ℤ) - 1) := fun h ↦ hk.2 h hk.1
            rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot,
              Complex.ofReal_zero, zero_mul, zero_mul])
          (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hblk, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
      sum_lpSymbol_range_eq_chi_dilate hLP hN]
  rw [hrewrite]
  have hcd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (χ ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hLP.1
  have hcs := hasCompactSupport_ofReal_lpChi hLP
  have hc : (2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ)) ≠ 0 := (zpow_pos two_pos _).ne'
  have hbd := norm_trigPoly_multiplier_comp_smul_le hcd hcs hc S u.val hM x
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have h2 : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖𝓕⁻ (fun ξ ↦ (ϱ ξ : ℂ)) z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  unfold lpKernelConst; linarith

/-- Uniform $L^\infty$ bound for a single Littlewood–Paley block applied to a block product
`torusBlockMulDist χ ϱ i j u v`. -/
theorem norm_torusLPBlock_torusBlockMulDist_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {k i j : ℤ} (hk : -1 ≤ k)
    (u v : TorusDistribution 2) (x : UnitAddTorus (Fin 2)) :
    ‖torusLPBlock χ ϱ k (torusBlockMulDist χ ϱ i j u v) x‖ ≤
      lpKernelConst χ ϱ * torusLPBlockSupNorm χ ϱ i u * torusLPBlockSupNorm χ ϱ j v := by
  let R : ℤ := 3 * (2 : ℤ) ^ i.toNat + 3 * (2 : ℤ) ^ j.toNat
  let Q : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc (-R) R)
  have huS : ∀ m : Fin 2 → ℤ, m ∉ Q → (torusBlockMulDist χ ϱ i j u v).val m = 0 := fun m hm ↦ by
    rw [torusBlockMulDist_val hLP, torusBlockMulHat_def]
    simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hm
    rcases hm with ⟨idx, hidx⟩
    have habs : R < |m idx| := (not_and_or.mp hidx).elim
      (fun h ↦ (lt_neg.mp (not_le.mp h)).trans_le (neg_le_abs _))
      fun h ↦ (not_le.mp h).trans_le (le_abs_self _)
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hk₁' := (mem_torusFreqCube_iff i k₁).mp hk₁ idx
    have hnot : m - k₁ ∉ torusFreqCube 2 j := fun hmem ↦ by
      have hk₂' := (mem_torusFreqCube_iff j (m - k₁)).mp hmem idx
      have htri : |m idx| ≤ |k₁ idx| + |(m - k₁) idx| := by
        simpa [Pi.sub_apply] using abs_add_le (k₁ idx) (m idx - k₁ idx)
      have h1 := abs_le.mpr hk₁'; have h2 := abs_le.mpr hk₂'; omega
    rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hnot,
      Complex.ofReal_zero, mul_zero, zero_mul]
  have hsum_eq : ∀ y : UnitAddTorus (Fin 2),
      ∑ m ∈ Q, (torusBlockMulDist χ ϱ i j u v).val m * mFourier m y =
        torusLPBlock χ ϱ i u y * torusLPBlock χ ϱ j v y := fun y ↦ by
    rw [torusLPBlock_def, torusLPBlock_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hcongr : ∀ m ∈ Q, (torusBlockMulDist χ ϱ i j u v).val m * mFourier m y =
        ∑ k₁ ∈ torusFreqCube 2 i,
          (lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
            (lpSymbol χ ϱ j (torusFreqVec (m - k₁)) : ℂ) * v.val (m - k₁) * mFourier m y := by
      intro m _
      rw [torusBlockMulDist_val hLP, torusBlockMulHat_def, Finset.sum_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hsub : (torusFreqCube 2 j).image (fun k₂ ↦ k₁ + k₂) ⊆ Q := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k₂, hk₂, rfl⟩
      simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
      intro idx
      have h1 := (mem_torusFreqCube_iff i k₁).mp hk₁ idx
      have h2 := (mem_torusFreqCube_iff j k₂).mp hk₂ idx
      omega
    rw [← Finset.sum_subset hsub (fun m _ hm ↦ by
      have hnot : m - k₁ ∉ torusFreqCube 2 j := fun hmem ↦
        hm (Finset.mem_image.mpr ⟨m - k₁, hmem, add_sub_cancel k₁ m⟩)
      rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP j hnot,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_mul]),
      Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [add_sub_cancel_left, mFourier_add_mode]; ring
  have hM : ∀ y : UnitAddTorus (Fin 2),
      ‖∑ m ∈ Q, (torusBlockMulDist χ ϱ i j u v).val m * mFourier m y‖ ≤
        torusLPBlockSupNorm χ ϱ i u * torusLPBlockSupNorm χ ϱ j v := fun y ↦ by
    rw [hsum_eq y, norm_mul]
    exact mul_le_mul (norm_torusLPBlock_le_supNorm χ ϱ i u y)
      (norm_torusLPBlock_le_supNorm χ ϱ j v y) (norm_nonneg _)
      (torusLPBlockSupNorm_nonneg χ ϱ i u)
  exact (norm_torusLPBlock_le_of_finite_freq hLP k hk huS hM x).trans_eq (mul_assoc _ _ _).symm

/-- Spectral norm lower and upper bounds on the support of `lpSymbol χ ϱ j`. -/
theorem norm_mem_tsupport_lpSymbol_nonneg {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {j : ℤ} (hj : 0 ≤ j)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : lpSymbol χ ϱ j ξ ≠ 0) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
  rw [lpSymbol_of_nonneg χ ϱ hj] at hξ
  have hm := hLP.2.2.2.1 (subset_tsupport ϱ hξ)
  simp only [Set.mem_ofPred_eq, norm_smul, zpow_neg, norm_inv,
    Real.norm_of_nonneg (zpow_pos (two_pos (α := ℝ)) _).le,
    le_inv_mul_iff₀ (zpow_pos (two_pos (α := ℝ)) j),
    inv_mul_le_iff₀ (zpow_pos (two_pos (α := ℝ)) j)] at hm
  exact ⟨by linarith, by linarith⟩

theorem norm_mem_tsupport_lpSymbol_neg_one {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : lpSymbol χ ϱ (-1) ξ ≠ 0) : ‖ξ‖ ≤ 4 / 3 := by
  rw [lpSymbol_neg_one] at hξ
  exact hLP.2.2.1 (subset_tsupport χ hξ)

/-- Spectral disjointness of non-adjacent Littlewood–Paley symbols (`|i - j| ≥ 2`). -/
theorem lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {i j : ℤ} (hij : 2 ≤ |i - j|)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    lpSymbol χ ϱ i ξ * lpSymbol χ ϱ j ξ = 0 := by
  by_contra hne
  have hi := left_ne_zero_of_mul hne
  have hj := right_ne_zero_of_mul hne
  have hi_ge : -1 ≤ i := by
    by_contra hlt; exact hi (lpSymbol_of_lt_neg_one χ ϱ (by omega) ξ)
  have hj_ge : -1 ≤ j := by
    by_contra hlt; exact hj (lpSymbol_of_lt_neg_one χ ϱ (by omega) ξ)
  wlog hle : i ≤ j generalizing i j
  · exact this (by rw [abs_sub_comm]; exact hij) (by rwa [mul_comm]) hj hi hj_ge hi_ge (by omega)
  have hij' : 2 ≤ j - i := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hij
  have hj0 : 0 ≤ j := by omega
  have hjb := norm_mem_tsupport_lpSymbol_nonneg hLP hj0 hj
  rcases eq_or_lt_of_le hi_ge with rfl | higt
  · have hib := norm_mem_tsupport_lpSymbol_neg_one hLP hi
    have hpow : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ j :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    norm_num at hpow; linarith
  · have hib := norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hi
    have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ j :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    rw [zpow_add₀ (by norm_num)] at hpow
    have hi_pos : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
    norm_num at hpow; linarith

/-- On the support of `lpSymbol χ ϱ j`, the three neighboring symbols sum to `1`. -/
theorem sum_lpSymbol_neighbors_eq_one {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {j : ℤ} (hj : -1 ≤ j)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : lpSymbol χ ϱ j ξ ≠ 0) :
    ∑ m ∈ Finset.Icc (max (-1 : ℤ) (j - 1)) (j + 1), lpSymbol χ ϱ m ξ = 1 := by
  have hs := (hasSum_lpSymbol_shifted hLP ξ).tsum_eq
  let S : Finset ℕ := (Finset.Icc (max (-1 : ℤ) (j - 1)) (j + 1)).image (fun m ↦ (m + 1).toNat)
  have hts : ∑' n : ℕ, lpSymbol χ ϱ ((n : ℤ) - 1) ξ =
      ∑ n ∈ S, lpSymbol χ ϱ ((n : ℤ) - 1) ξ := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hge : 2 ≤ |((n : ℤ) - 1) - j| := by
      by_contra hlt
      apply hn
      refine Finset.mem_image.mpr ⟨(n : ℤ) - 1, Finset.mem_Icc.mpr ?_, by omega⟩
      have := abs_lt.mp (not_le.mp hlt); omega
    have hmul := lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge ξ
    exact (mul_eq_zero.mp hmul).resolve_right hξ
  rw [hts] at hs
  rw [← hs]
  symm
  refine Finset.sum_image (fun a ha b hb h ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega) |>.trans ?_
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm; congr 1; omega

/-- Pointwise bound on `torusContinuousRep` for `u ∈ C^α` ($\alpha > 0$). -/
theorem norm_torusContinuousRep_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ} (hα : 0 < α)
    {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u) (x : UnitAddTorus (Fin 2)) :
    ‖torusContinuousRep χ ϱ u x‖ ≤
      ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α u := by
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hsum_tail : HasSum (fun j : ℕ ↦ torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ j)
      (torusBesovNorm χ ϱ α u * (1 - (2 : ℝ) ^ (-α))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hr).mul_left _
  have hbound : ∀ n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) u x‖ ≤
      if n = 0 then torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α
      else torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (n - 1) := fun n ↦ by
    cases n with
    | zero =>
      simpa using hu.norm_torusLPBlock_le (j := -1) le_rfl x
    | succ m =>
      have h := hu.norm_torusLPBlock_le (j := (m : ℤ)) (by omega) x
      simpa [Nat.add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        mul_comm, neg_mul] using h
  have hsum_rhs : HasSum (fun n : ℕ ↦
      if n = 0 then torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α
      else torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (n - 1))
      (torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α +
        torusBesovNorm χ ϱ α u * (1 - (2 : ℝ) ^ (-α))⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, add_sub_cancel_left]
    exact hsum_tail
  have hsum_norm : Summable (fun n : ℕ ↦ ‖torusLPBlock χ ϱ ((n : ℤ) - 1) u x‖) :=
    hsum_rhs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc ‖torusContinuousRep χ ϱ u x‖
      ≤ ∑' n : ℕ, ‖torusLPBlock χ ϱ ((n : ℤ) - 1) u x‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ torusBesovNorm χ ϱ α u * (2 : ℝ) ^ α +
        torusBesovNorm χ ϱ α u * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        hsum_norm.tsum_le_tsum hbound hsum_rhs.summable |>.trans_eq hsum_rhs.tsum_eq
    _ = ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α u := by ring

/-- Pointwise uniform convergence of `torusLPPartialSum χ ϱ N u` to `torusContinuousRep χ ϱ u`
for `u ∈ C^α` ($\alpha > 0$). -/
theorem norm_torusLPPartialSum_sub_rep_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hα : 0 < α) {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    {N : ℕ} (hN : 1 ≤ N) (x : UnitAddTorus (Fin 2)) :
    ‖torusLPPartialSum χ ϱ N u x - torusContinuousRep χ ϱ u x‖ ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u := by
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hsum_u : Summable (fun n : ℕ ↦ torusLPBlock χ ϱ ((n : ℤ) - 1) u x) := by
    refine Summable.of_norm ?_
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (torusBesovNorm χ ϱ α u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, mul_comm] using
        hu.norm_torusLPBlock_le (j := (j : ℤ)) (by omega) x
  have htail_eq : torusContinuousRep χ ϱ u x - torusLPPartialSum χ ϱ N u x =
      ∑' m : ℕ, torusLPBlock χ ϱ (((m + N : ℕ) : ℤ) - 1) u x := by
    rw [pamContRep_apply, torusLPPartialSum_apply]
    exact eq_sub_of_add_eq' (hsum_u.sum_add_tsum_nat_add N) |>.symm
  rw [← norm_neg, neg_sub, htail_eq]
  have hsum_tail_bd : HasSum (fun m : ℕ ↦
      (torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (N - 1)) * ((2 : ℝ) ^ (-α)) ^ m)
      ((torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (N - 1)) * (1 - (2 : ℝ) ^ (-α))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hr).mul_left _
  have hbd : ∀ m : ℕ, ‖torusLPBlock χ ϱ (((m + N : ℕ) : ℤ) - 1) u x‖ ≤
      (torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (N - 1)) * ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
    have h := hu.norm_torusLPBlock_le (j := (((m + N : ℕ) : ℤ) - 1)) (by omega) x
    refine h.trans_eq ?_
    rw [mul_assoc, ← pow_add, show (N - 1) + m = m + N - 1 by omega, ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le]
    congr 2; push_cast [Nat.cast_sub (by omega : 1 ≤ m + N)]; ring
  have hsn : Summable (fun m : ℕ ↦ ‖torusLPBlock χ ϱ (((m + N : ℕ) : ℤ) - 1) u x‖) :=
    hsum_tail_bd.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  calc ‖∑' m : ℕ, torusLPBlock χ ϱ (((m + N : ℕ) : ℤ) - 1) u x‖
      ≤ ∑' m : ℕ, ‖torusLPBlock χ ϱ (((m + N : ℕ) : ℤ) - 1) u x‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ (torusBesovNorm χ ϱ α u * ((2 : ℝ) ^ (-α)) ^ (N - 1)) * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        hsn.tsum_le_tsum hbd hsum_tail_bd.summable |>.trans_eq hsum_tail_bd.tsum_eq
    _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u := by ring

/-- Exact Fourier-polynomial representation of `torusLPPartialSum χ ϱ N u` ($N \ge 1$) on
`torusFreqCube 2 (N - 1)`. -/
theorem torusLPPartialSum_eq_trigPoly {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {N : ℕ} (hN : 1 ≤ N) (u : TorusDistribution 2)
    (x : UnitAddTorus (Fin 2)) :
    torusLPPartialSum χ ϱ N u x =
      ∑ k ∈ torusFreqCube 2 ((N - 1 : ℕ) : ℤ),
        (χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) : ℂ) * u.val k * mFourier k x := by
  rw [torusLPPartialSum_apply]
  have hsub : ∀ n ∈ Finset.range N, torusFreqCube 2 ((n : ℤ) - 1) ⊆
      torusFreqCube 2 ((N - 1 : ℕ) : ℤ) := fun n hn k hk ↦ by
    rw [Finset.mem_range] at hn
    rw [mem_torusFreqCube_iff] at hk ⊢
    intro i
    have hpow : (2 : ℤ) ^ ((n : ℤ) - 1).toNat ≤ (2 : ℤ) ^ (N - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hki := hk i
    simp only [Int.toNat_natCast]
    constructor <;> linarith
  have hblk : ∀ n ∈ Finset.range N, torusLPBlock χ ϱ ((n : ℤ) - 1) u x =
      ∑ k ∈ torusFreqCube 2 ((N - 1 : ℕ) : ℤ),
        (lpSymbol χ ϱ ((n : ℤ) - 1) (torusFreqVec k) : ℂ) * u.val k * mFourier k x := by
    intro n hn
    rw [torusLPBlock_def]
    exact Finset.sum_subset (hsub n hn) fun k _ hnot ↦ by
      rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot,
        Complex.ofReal_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hblk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_lpSymbol_range_eq_chi_dilate hLP hN]

/-- For `u ∈ C^α` ($\alpha > 0$) with `‖torusContinuousRep χ ϱ u y‖ ≤ M` everywhere, every
Littlewood–Paley block `Δ_j u` is bounded by `lpKernelConst χ ϱ * M`. -/
theorem norm_torusLPBlock_le_of_rep_bound {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα : 0 < α) {u : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖torusContinuousRep χ ϱ u y‖ ≤ M)
    {j : ℤ} (hj : -1 ≤ j) (x : UnitAddTorus (Fin 2)) :
    ‖torusLPBlock χ ϱ j u x‖ ≤ lpKernelConst χ ϱ * M := by
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  -- For any `N ≥ j.toNat + 3`, `χ(2^{-(N-1)} k) = 1` on `supp (lpSymbol j)`.
  have hbd_N : ∀ N : ℕ, j.toNat + 3 ≤ N →
      ‖torusLPBlock χ ϱ j u x‖ ≤
        lpKernelConst χ ϱ *
          (M + (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u) := by
    intro N hN
    let Q := torusFreqCube 2 ((N - 1 : ℕ) : ℤ)
    let c : (Fin 2 → ℤ) → ℂ := fun k ↦
      (χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) : ℂ) * u.val k
    let v : TorusDistribution 2 :=
      torusDistOfFourierSeq fun k ↦ if k ∈ Q then c k else 0
    have hv_temp : IsTemperateFourierSeq (fun k ↦ if k ∈ Q then c k else 0) :=
      isTemperateFourierSeq_of_bounded (C := ∑ m ∈ Q, ‖c m‖)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun k ↦ by
          split_ifs with hk
          · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk
          · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hv_val : ∀ k, v.val k = if k ∈ Q then c k else 0 := fun k ↦
      congr_fun (torusDistOfFourierSeq_val_of_temperate hv_temp) k
    have hv_eq : torusLPBlock χ ϱ j v x = torusLPBlock χ ϱ j u x := by
      rw [torusLPBlock_def, torusLPBlock_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hsym : lpSymbol χ ϱ j (torusFreqVec k) = 0
      · rw [hsym]; simp
      · have hkQ : k ∈ Q := by
          rw [mem_torusFreqCube_iff] at hk ⊢; intro idx
          have hpow : (2 : ℤ) ^ j.toNat ≤ (2 : ℤ) ^ (N - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hki := hk idx; simp only [Int.toNat_natCast]; constructor <;> linarith
        have hchi1 : χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) = 1 := by
          rw [← sum_lpSymbol_range_eq_chi_dilate hLP (by omega : 1 ≤ N)]
          have hsum1 := (hasSum_lpSymbol_shifted hLP (torusFreqVec k)).tsum_eq
          rw [← hsum1]
          symm
          refine tsum_eq_sum fun n hn ↦ ?_
          rw [Finset.mem_range, not_lt] at hn
          have hge : 2 ≤ |((n : ℤ) - 1) - j| := by
            rw [abs_of_nonneg (by omega)]; omega
          exact (mul_eq_zero.mp
            (lpSymbol_mul_lpSymbol_eq_zero_of_abs_sub_ge_two hLP hge _)).resolve_right hsym
        rw [hv_val k, ite_eq_left hkQ]
        dsimp only [c]; rw [hchi1, Complex.ofReal_one, one_mul]
    rw [← hv_eq]
    refine norm_torusLPBlock_le_of_finite_freq hLP j hj (S := Q)
      (fun k hk ↦ by rw [hv_val k, ite_eq_right hk]) (fun y ↦ ?_) x
    have hpoly : ∑ k ∈ Q, v.val k * mFourier k y = torusLPPartialSum χ ϱ N u y := by
      rw [torusLPPartialSum_eq_trigPoly hLP (by omega : 1 ≤ N) u y]
      refine Finset.sum_congr rfl fun k hk ↦ by rw [hv_val k, ite_eq_left hk]
    rw [hpoly]
    have hdiff := norm_torusLPPartialSum_sub_rep_le hα hu (by omega : 1 ≤ N) y
    have h1 : ‖torusLPPartialSum χ ϱ N u y‖ ≤
        ‖torusContinuousRep χ ϱ u y‖ +
          ‖torusLPPartialSum χ ϱ N u y - torusContinuousRep χ ϱ u y‖ := by
      have := norm_add_le (torusContinuousRep χ ϱ u y)
        (torusLPPartialSum χ ϱ N u y - torusContinuousRep χ ϱ u y)
      simpa using this
    linarith [hM y]
  have htend : Tendsto (fun N : ℕ ↦ lpKernelConst χ ϱ *
      (M + (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u))
      atTop (𝓝 (lpKernelConst χ ϱ * M)) := by
    have hg : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ (N - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
        (tendsto_sub_atTop_nat 1)
    have h1 : Tendsto (fun N : ℕ ↦
        (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u)
        atTop (𝓝 0) := by
      simpa using (hg.const_mul (1 - (2 : ℝ) ^ (-α))⁻¹).mul_const (torusBesovNorm χ ϱ α u)
    simpa using (h1.const_add M).const_mul (lpKernelConst χ ϱ)
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨j.toNat + 3, hbd_N⟩)

/-- For `u ∈ C^α` ($\alpha > 0$) with `‖torusContinuousRep χ ϱ u y‖ ≤ M` everywhere, every
Littlewood–Paley partial sum `S_N u` ($N \ge 1$) satisfies `‖S_N u x‖ ≤ lpKernelConst χ ϱ * M`. -/
theorem norm_torusLPPartialSum_le_of_rep_bound {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα : 0 < α) {u : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖torusContinuousRep χ ϱ u y‖ ≤ M)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (x : UnitAddTorus (Fin 2)) :
    ‖torusLPPartialSum χ ϱ N₀ u x‖ ≤ lpKernelConst χ ϱ * M := by
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hbd_N : ∀ N : ℕ, N₀ + 3 ≤ N →
      ‖torusLPPartialSum χ ϱ N₀ u x‖ ≤
        lpKernelConst χ ϱ *
          (M + (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u) := by
    intro N hN
    let Q := torusFreqCube 2 ((N - 1 : ℕ) : ℤ)
    let c : (Fin 2 → ℤ) → ℂ := fun k ↦
      (χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) : ℂ) * u.val k
    let v : TorusDistribution 2 :=
      torusDistOfFourierSeq fun k ↦ if k ∈ Q then c k else 0
    have hv_temp : IsTemperateFourierSeq (fun k ↦ if k ∈ Q then c k else 0) :=
      isTemperateFourierSeq_of_bounded (C := ∑ m ∈ Q, ‖c m‖)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun k ↦ by
          split_ifs with hk
          · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk
          · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hv_val : ∀ k, v.val k = if k ∈ Q then c k else 0 := fun k ↦
      congr_fun (torusDistOfFourierSeq_val_of_temperate hv_temp) k
    have hv_eq : torusLPPartialSum χ ϱ N₀ v x = torusLPPartialSum χ ϱ N₀ u x := by
      rw [torusLPPartialSum_eq_trigPoly hLP hN₀, torusLPPartialSum_eq_trigPoly hLP hN₀]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hsym : χ (((2 : ℝ) ^ (-((N₀ - 1 : ℕ) : ℤ))) • torusFreqVec k) = 0
      · rw [hsym]; simp
      · have hkQ : k ∈ Q := by
          rw [mem_torusFreqCube_iff] at hk ⊢; intro idx
          have hpow : (2 : ℤ) ^ (N₀ - 1) ≤ (2 : ℤ) ^ (N - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hki := hk idx; simp only [Int.toNat_natCast] at hki ⊢
          constructor <;> linarith
        have hchi1 : χ (((2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ))) • torusFreqVec k) = 1 := by
          have hk_le : ‖torusFreqVec k‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (N₀ - 1) := by
            have hm := hLP.2.2.1 (subset_tsupport χ hsym)
            simp only [Set.mem_ofPred_eq, norm_smul, zpow_neg, zpow_natCast, norm_inv,
              Real.norm_of_nonneg (pow_pos (two_pos (α := ℝ)) _).le,
              inv_mul_le_iff₀ (pow_pos (two_pos (α := ℝ)) _)] at hm
            linarith
          rw [← sum_lpSymbol_range_eq_chi_dilate hLP (by omega : 1 ≤ N)]
          have hsum1 := (hasSum_lpSymbol_shifted hLP (torusFreqVec k)).tsum_eq
          rw [← hsum1]
          symm
          refine tsum_eq_sum fun n hn ↦ ?_
          rw [Finset.mem_range, not_lt] at hn
          by_contra hne
          have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hne).1
          have hpow : (2 : ℝ) ^ (((N₀ - 1 : ℕ) : ℤ) + 3) ≤ (2 : ℝ) ^ ((n : ℤ) - 1) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_add₀ (by norm_num), zpow_natCast] at hpow
          have hp : (0 : ℝ) < (2 : ℝ) ^ (N₀ - 1) := pow_pos two_pos _
          norm_num at hpow; linarith
        rw [hv_val k, ite_eq_left hkQ]
        dsimp only [c]; rw [hchi1, Complex.ofReal_one, one_mul]
    rw [← hv_eq]
    refine norm_torusLPPartialSum_le_of_finite_freq hLP hN₀ (S := Q)
      (fun k hk ↦ by rw [hv_val k, ite_eq_right hk]) (fun y ↦ ?_) x
    have hpoly : ∑ k ∈ Q, v.val k * mFourier k y = torusLPPartialSum χ ϱ N u y := by
      rw [torusLPPartialSum_eq_trigPoly hLP (by omega : 1 ≤ N) u y]
      refine Finset.sum_congr rfl fun k hk ↦ by rw [hv_val k, ite_eq_left hk]
    rw [hpoly]
    have hdiff := norm_torusLPPartialSum_sub_rep_le hα hu (by omega : 1 ≤ N) y
    have h1 : ‖torusLPPartialSum χ ϱ N u y‖ ≤
        ‖torusContinuousRep χ ϱ u y‖ +
          ‖torusLPPartialSum χ ϱ N u y - torusContinuousRep χ ϱ u y‖ := by
      have := norm_add_le (torusContinuousRep χ ϱ u y)
        (torusLPPartialSum χ ϱ N u y - torusContinuousRep χ ϱ u y)
      simpa using this
    linarith [hM y]
  have htend : Tendsto (fun N : ℕ ↦ lpKernelConst χ ϱ *
      (M + (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u))
      atTop (𝓝 (lpKernelConst χ ϱ * M)) := by
    have hg : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ (N - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
        (tendsto_sub_atTop_nat 1)
    have h1 : Tendsto (fun N : ℕ ↦
        (1 - (2 : ℝ) ^ (-α))⁻¹ * ((2 : ℝ) ^ (-α)) ^ (N - 1) * torusBesovNorm χ ϱ α u)
        atTop (𝓝 0) := by
      simpa using (hg.const_mul (1 - (2 : ℝ) ^ (-α))⁻¹).mul_const (torusBesovNorm χ ϱ α u)
    simpa using (h1.const_add M).const_mul (lpKernelConst χ ϱ)
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N₀ + 3, hbd_N⟩)

/-- Mollifying any tempered periodic distribution by a smooth compactly supported radial mollifier
at scale `ε > 0` yields a smooth periodic distribution (`IsSmoothTorusDist`). -/
theorem isSmoothTorusDist_torusMollify {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsRadialSmoothMollifier 2 φ) {ε : ℝ} (hε : 0 < ε) (u : TorusDistribution 2) :
    IsSmoothTorusDist (torusMollify φ ε u) := fun M ↦ by
  obtain ⟨N, C₀, hC₀, hu⟩ := u.2
  have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ.1
  have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ x : ℂ)) :=
    hφ.2.1.comp_left Complex.ofReal_zero
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hcd hcs (M + N)
  have hfourier_eq : ∀ ζ : EuclideanSpace ℝ (Fin 2),
      mollifierFourierTransform φ ζ = 𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (φ x : ℂ)) ζ :=
    fun ζ ↦ by
      rw [mollifierFourierTransform_apply, Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_comm]
      congr 2; push_cast; ring
  have hC₁0 : 0 ≤ C₁ := by
    have h0 := hC₁ 0
    exact le_trans (by positivity) h0
  let s : ℝ := max 1 ε⁻¹
  have hs1 : 1 ≤ s := le_max_left _ _
  have hse : ε⁻¹ ≤ s := le_max_right _ _
  have hs0 : 0 ≤ s := by linarith
  refine ⟨C₁ * C₀ * s ^ (M + N), by positivity, fun k ↦ ?_⟩
  have hscale : 1 + ‖torusFreqVec k‖ ≤ s * (1 + ‖ε • torusFreqVec k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_add, mul_one, ← mul_assoc]
    have h1 : 1 ≤ s := hs1
    have h2 : 1 ≤ s * ε := by
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ ≤ s * ε := mul_le_mul_of_nonneg_right hse hε.le
    have h3 : ‖torusFreqVec k‖ ≤ s * ε * ‖torusFreqVec k‖ :=
      le_mul_of_one_le_left (norm_nonneg _) h2
    linarith
  have hpow : (1 + ‖torusFreqVec k‖) ^ (M + N) ≤
      s ^ (M + N) * (1 + ‖ε • torusFreqVec k‖) ^ (M + N) := by
    calc (1 + ‖torusFreqVec k‖) ^ (M + N)
        ≤ (s * (1 + ‖ε • torusFreqVec k‖)) ^ (M + N) :=
          pow_le_pow_left₀ (by positivity) hscale _
      _ = s ^ (M + N) * (1 + ‖ε • torusFreqVec k‖) ^ (M + N) := mul_pow _ _ _
  have hdec := hC₁ (ε • torusFreqVec k)
  rw [← hfourier_eq] at hdec
  rw [torusMollify_val, norm_mul]
  calc (1 + ‖torusFreqVec k‖) ^ M *
        (‖mollifierFourierTransform φ (ε • torusFreqVec k)‖ * ‖u.val k‖)
      ≤ (1 + ‖torusFreqVec k‖) ^ M *
          (‖mollifierFourierTransform φ (ε • torusFreqVec k)‖ *
            (C₀ * (1 + ‖torusFreqVec k‖) ^ N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)) (by positivity)
    _ = C₀ * ((1 + ‖torusFreqVec k‖) ^ (M + N) *
          ‖mollifierFourierTransform φ (ε • torusFreqVec k)‖) := by rw [pow_add]; ring
    _ ≤ C₀ * ((s ^ (M + N) * (1 + ‖ε • torusFreqVec k‖) ^ (M + N)) *
          ‖mollifierFourierTransform φ (ε • torusFreqVec k)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) hC₀
    _ = C₀ * s ^ (M + N) *
          ((1 + ‖ε • torusFreqVec k‖) ^ (M + N) *
            ‖mollifierFourierTransform φ (ε • torusFreqVec k)‖) := by ring
    _ ≤ C₀ * s ^ (M + N) * C₁ :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = C₁ * C₀ * s ^ (M + N) := by ring

end LittlewoodPaleyKernels

end ProbabilityTheory

