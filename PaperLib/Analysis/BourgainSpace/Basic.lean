/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Two-Branch Bourgain Spaces and Continuous Time Embedding

Foundational theory of two-branch Bourgain spaces $X_{s,b}(\gamma)$ for continuous, nonnegative,
polynomially bounded dispersion relations $\gamma : \mathbb{R} \to \mathbb{R}$, with the
even-in-$\tau$ two-branch weight
$w_{\gamma,s,b}(\tau,\xi) = (1 + |2\pi|\tau| - \gamma(2\pi\xi)|)^b (1 + |2\pi\xi|)^s$ under
Mathlib's $2\pi$-normalized Fourier transform (as distinct from the one-branch weight
$(1 + |2\pi\tau - \gamma(2\pi\xi)|)^b (1 + |2\pi\xi|)^s$).

## Main declarations
* `MeasureTheory.HasPolyDispersion`: polynomial-growth nonnegative dispersion relations.
* `MeasureTheory.bourgainWeight`, `MeasureTheory.BourgainSpace`, `BourgainSpace.toFreqL2ₗᵢ`,
  `BourgainSpace.fourierFun`: two-branch weight and Hilbert space $X_{s,b}(\gamma)$.
* `MeasureTheory.BourgainSpace.ofSchwartz`, `denseRange_ofSchwartz`, `toDistr`, `toDistr_injective`,
  `inclusion`, `not_surjective_inclusion_of_lt`: Schwartz density, distribution embedding, and
  contractive order inclusions.
* `MeasureTheory.BourgainSpace.evalTimeAt`, `evalTimeCLM`: continuous embedding
  $X_{s,b} \hookrightarrow C_b(\mathbb{R}, H^s(\mathbb{R}))$ for $b > 1/2$.
* `MeasureTheory.BourgainSpace.restrictKernel`, `MeasureTheory.BourgainSpaceRestrict`,
  `BourgainSpaceRestrict.norm_mkQ_eq_sInf`, `toContinuousMapCLM`, `BourgainSpace.timeShiftₗᵢ`:
  localized restriction spaces $X_{s,b}^T$ and isometric time shifts.
-/

public section

noncomputable section

open FourierTransform Complex
open scoped SchwartzMap BesselPotentialSpace ENNReal RealInnerProductSpace Topology ContDiff

namespace MeasureTheory

/-! ### Private `L²` helpers -/

private theorem eLpNorm_two_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hf.aestronglyMeasurable.norm.pow 2)]
  congr 1; exact lintegral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast])

private theorem norm_integral_mul_le_eLpNorm_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have hsq {u : α → ℂ} (hu : MemLp u 2 μ) :
      (∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = (eLpNorm u 2 μ).toReal := by
    simp_rw [Real.rpow_two]
    rw [← eLpNorm_two_toReal_sq hu, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [hsq hf, hsq hg] at hcs
  exact (norm_integral_le_integral_norm _).trans ((by simp_rw [norm_mul] : _ = _).trans_le hcs)

private theorem norm_cexp_two_pi_I_mul (a b : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * a * b) * z‖ = ‖z‖ := by
  rw [norm_mul, show (2 * Real.pi * Complex.I * a * b : ℂ) = ((2 * Real.pi * (a * b) : ℝ) : ℂ) * I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem ae_ae_prod_right {P : ℝ × ℝ → Prop} (h : ∀ᵐ p : ℝ × ℝ ∂volume, P p) :
    ∀ᵐ ξ : ℝ ∂volume, ∀ᵐ τ : ℝ ∂volume, P (τ, ξ) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private def mulLp (m : ℝ × ℝ → ℂ)
    (hm : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), MemLp (fun p ↦ m p * f p) 2 volume) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun f := (hm f).toLp _
  map_add' f g := Lp.ext (by
    filter_upwards [(hm (f + g)).coeFn_toLp, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _),
      (hm f).coeFn_toLp, (hm g).coeFn_toLp, Lp.coeFn_add f g] with p h1 h2 hf hg hfg
    rw [h1, h2, Pi.add_apply, hf, hg, hfg, Pi.add_apply, mul_add])
  map_smul' c f := Lp.ext (by
    filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _),
      (hm f).coeFn_toLp, Lp.coeFn_smul c f] with p h1 h2 hf hcf
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, hf, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

/-! ### Spacetime Fourier transform on `𝓢(ℝ × ℝ, ℂ)` -/

section SpacetimeFourier

/-- Canonical continuous linear equivalence between `𝓢(ℝ × ℝ, ℂ)` and `𝓢(WithLp 2 (ℝ × ℝ), ℂ)`. -/
def schwartzProdToWithLpCLE : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  { toLinearEquiv :=
      { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul, invFun := g
        left_inv _ := by ext p; rfl
        right_inv _ := by ext p; rfl }
    continuous_toFun := f.continuous, continuous_invFun := g.continuous }

@[simp] theorem schwartzProdToWithLpCLE_apply (φ : 𝓢(ℝ × ℝ, ℂ)) (p : WithLp 2 (ℝ × ℝ)) :
    schwartzProdToWithLpCLE φ p = φ (WithLp.ofLp p) := by rfl
@[simp] theorem schwartzProdToWithLpCLE_symm_apply (φ : 𝓢(WithLp 2 (ℝ × ℝ), ℂ)) (p : ℝ × ℝ) :
    schwartzProdToWithLpCLE.symm φ p = φ (WithLp.toLp 2 p) := by rfl

instance instFourierTransformSchwartzProd : FourierTransform 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun φ ↦ schwartzProdToWithLpCLE.symm (𝓕 (schwartzProdToWithLpCLE φ))⟩
instance instFourierTransformInvSchwartzProd : FourierTransformInv 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun φ ↦ schwartzProdToWithLpCLE.symm (𝓕⁻ (schwartzProdToWithLpCLE φ))⟩
instance instFourierAddSchwartzProd : FourierAdd 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun _ _ ↦ by change schwartzProdToWithLpCLE.symm _ = _; simp [FourierTransform.fourier_add]; rfl⟩
instance instFourierSMulSchwartzProd : FourierSMul ℂ 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun _ _ ↦ by
    change schwartzProdToWithLpCLE.symm _ = _; simp [FourierTransform.fourier_smul]; rfl⟩
instance instContinuousFourierSchwartzProd : ContinuousFourier 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨schwartzProdToWithLpCLE.symm.continuous.comp
    ((FourierTransform.continuous_fourier (E := 𝓢(WithLp 2 (ℝ × ℝ), ℂ))).comp
      schwartzProdToWithLpCLE.continuous)⟩
instance instFourierInvAddSchwartzProd : FourierInvAdd 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun _ _ ↦ by
    change schwartzProdToWithLpCLE.symm _ = _; simp [FourierTransform.fourierInv_add]; rfl⟩
instance instFourierInvSMulSchwartzProd : FourierInvSMul ℂ 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun _ _ ↦ by
    change schwartzProdToWithLpCLE.symm _ = _; simp [FourierTransform.fourierInv_smul]; rfl⟩
instance instContinuousFourierInvSchwartzProd : ContinuousFourierInv 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨schwartzProdToWithLpCLE.symm.continuous.comp
    ((FourierTransform.continuous_fourierInv (E := 𝓢(WithLp 2 (ℝ × ℝ), ℂ))).comp
      schwartzProdToWithLpCLE.continuous)⟩
instance instFourierPairSchwartzProd : FourierPair 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun φ ↦ by change schwartzProdToWithLpCLE.symm (𝓕⁻ (schwartzProdToWithLpCLE
    (schwartzProdToWithLpCLE.symm (𝓕 (schwartzProdToWithLpCLE φ))))) = φ; simp⟩
instance instFourierInvPairSchwartzProd : FourierInvPair 𝓢(ℝ × ℝ, ℂ) 𝓢(ℝ × ℝ, ℂ) :=
  ⟨fun φ ↦ by change schwartzProdToWithLpCLE.symm (𝓕 (schwartzProdToWithLpCLE
    (schwartzProdToWithLpCLE.symm (𝓕⁻ (schwartzProdToWithLpCLE φ))))) = φ; simp⟩

/-- Explicit integral formula for the spacetime Fourier transform on `𝓢(ℝ × ℝ, ℂ)`. -/
theorem fourier_schwartzProd_apply (φ : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    𝓕 φ p =
      ∫ q : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * (q.1 * p.1 + q.2 * p.2)) * φ q := by
  change (𝓕 (schwartzProdToWithLpCLE φ)) (WithLp.toLp 2 p) = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun v ↦ by
    dsimp only
    rw [show inner ℝ v (WithLp.toLp 2 p) = (WithLp.ofLp v).1 * p.1 + (WithLp.ofLp v).2 * p.2 by
      simp [WithLp.prod_inner_apply, mul_comm], schwartzProdToWithLpCLE_apply, smul_eq_mul]
    congr 2; push_cast; ring)

/-- Parseval pairing identity `∫ (𝓕 φ) p * (𝓕⁻ ψ) p = ∫ φ p * ψ p` on `𝓢(ℝ × ℝ, ℂ)`. -/
theorem integral_fourier_mul_fourierInv (φ ψ : 𝓢(ℝ × ℝ, ℂ)) :
    ∫ p : ℝ × ℝ, 𝓕 φ p * 𝓕⁻ ψ p = ∫ p : ℝ × ℝ, φ p * ψ p := by
  have hcomp (g : ℝ × ℝ → ℂ) : ∫ p : ℝ × ℝ, g p = ∫ v : WithLp 2 (ℝ × ℝ), g (WithLp.ofLp v) :=
    ((WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding g).symm
  rw [hcomp (fun p ↦ 𝓕 φ p * 𝓕⁻ ψ p), hcomp (fun p ↦ φ p * ψ p)]
  have h1 : ∫ v : WithLp 2 (ℝ × ℝ), 𝓕 φ (WithLp.ofLp v) * 𝓕⁻ ψ (WithLp.ofLp v) =
      ∫ v : WithLp 2 (ℝ × ℝ),
        (𝓕 (schwartzProdToWithLpCLE φ)) v * (𝓕⁻ (schwartzProdToWithLpCLE ψ)) v :=
    integral_congr_ae (.of_forall fun v ↦ by
      change (𝓕 (schwartzProdToWithLpCLE φ)) (WithLp.toLp 2 (WithLp.ofLp v)) *
        (𝓕⁻ (schwartzProdToWithLpCLE ψ)) (WithLp.toLp 2 (WithLp.ofLp v)) = _; simp)
  rw [h1]
  simpa [FourierTransform.fourier_fourierInv_eq] using
    SchwartzMap.integral_bilin_fourier_eq (schwartzProdToWithLpCLE φ)
      (𝓕⁻ (schwartzProdToWithLpCLE ψ)) (ContinuousLinearMap.mul ℂ ℂ)

end SpacetimeFourier

/-! ### Dispersion relations of polynomial growth -/

section PolyDispersion

/-- A dispersion relation `γ : ℝ → ℝ` is continuous, nonnegative, and polynomially bounded. -/
class HasPolyDispersion (γ : ℝ → ℝ) : Prop where
  /-- Continuity of the dispersion relation. -/
  continuous : Continuous γ
  /-- Nonnegativity of the dispersion relation. -/
  nonneg : ∀ ξ : ℝ, 0 ≤ γ ξ
  /-- Polynomial upper bound in `1 + |ξ|`. -/
  poly_bound : ∃ C > 0, ∃ N : ℕ, ∀ ξ : ℝ, γ ξ ≤ C * (1 + |ξ|) ^ N

/-- The quadratic dispersion relation `ξ ↦ ξ ^ 2` satisfies `HasPolyDispersion`. -/
instance hasPolyDispersion_sq : HasPolyDispersion (fun ξ : ℝ ↦ ξ ^ 2) where
  continuous := continuous_pow 2
  nonneg := sq_nonneg
  poly_bound := ⟨1, one_pos, 2, fun ξ ↦ by rw [one_mul, ← sq_abs]; nlinarith [abs_nonneg ξ]⟩
theorem exists_hasPolyDispersion : ∃ γ : ℝ → ℝ, HasPolyDispersion γ :=
  ⟨fun ξ ↦ ξ ^ 2, hasPolyDispersion_sq⟩
/-- The constant function `-1` does not satisfy `HasPolyDispersion`. -/
theorem not_hasPolyDispersion_const_neg_one : ¬ HasPolyDispersion (fun _ : ℝ ↦ (-1 : ℝ)) :=
  fun h ↦ by linarith [h.nonneg 0]
theorem exists_not_hasPolyDispersion : ∃ γ : ℝ → ℝ, ¬ HasPolyDispersion γ :=
  ⟨fun _ ↦ -1, not_hasPolyDispersion_const_neg_one⟩

end PolyDispersion

/-! ### Two-branch Bourgain weight and Hilbert space -/

section BourgainWeight

/-- Two-branch Bourgain weight `w_{γ, s, b}(τ, ξ) = (1 + |2π|τ| - γ(2πξ)|)^b (1 + |2πξ|)^s`.
This is the even-in-`τ` two-branch weight, distinct from the one-branch weight
`(1 + |2πτ - γ(2πξ)|)^b (1 + |2πξ|)^s`. -/
def bourgainWeight (γ : ℝ → ℝ) (s b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)|) ^ b * (1 + |2 * Real.pi * p.2|) ^ s

theorem bourgainWeight_def (γ : ℝ → ℝ) (s b : ℝ) :
    bourgainWeight γ s b = fun p : ℝ × ℝ ↦
      (1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)|) ^ b * (1 + |2 * Real.pi * p.2|) ^ s := by
  rfl
@[simp, grind =] theorem bourgainWeight_apply (γ : ℝ → ℝ) (s b : ℝ) (p : ℝ × ℝ) :
    bourgainWeight γ s b p =
      (1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)|) ^ b * (1 + |2 * Real.pi * p.2|) ^ s := by
  rfl
theorem bourgainWeight_pos (γ : ℝ → ℝ) (s b : ℝ) (p : ℝ × ℝ) : 0 < bourgainWeight γ s b p := by
  rw [bourgainWeight_apply]; positivity
theorem bourgainWeight_inv (γ : ℝ → ℝ) (s b : ℝ) (p : ℝ × ℝ) :
    (bourgainWeight γ s b p)⁻¹ = bourgainWeight γ (-s) (-b) p := by
  rw [bourgainWeight_apply, bourgainWeight_apply, mul_inv,
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
theorem bourgainWeight_mul (γ : ℝ → ℝ) (s₁ s₂ b₁ b₂ : ℝ) (p : ℝ × ℝ) :
    bourgainWeight γ s₁ b₁ p * bourgainWeight γ s₂ b₂ p =
      bourgainWeight γ (s₁ + s₂) (b₁ + b₂) p := by
  simp only [bourgainWeight_apply]
  rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
theorem bourgainWeight_mono (γ : ℝ → ℝ) {s s' b b' : ℝ} (hs : s ≤ s') (hb : b ≤ b') (p : ℝ × ℝ) :
    bourgainWeight γ s b p ≤ bourgainWeight γ s' b' p := by
  simp only [bourgainWeight_apply]; gcongr
  · linarith [abs_nonneg (2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2))]
  · linarith [abs_nonneg (2 * Real.pi * p.2)]

theorem continuous_bourgainWeight (γ : ℝ → ℝ) [HasPolyDispersion γ] (s b : ℝ) :
    Continuous (bourgainWeight γ s b) := by
  rw [bourgainWeight_def]
  have h1 : Continuous fun p : ℝ × ℝ ↦ 1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)| :=
    continuous_const.add (continuous_abs.comp ((continuous_const.mul
      (continuous_abs.comp continuous_fst)).sub
      (HasPolyDispersion.continuous.comp (continuous_const.mul continuous_snd))))
  have h2 : Continuous fun p : ℝ × ℝ ↦ 1 + |2 * Real.pi * p.2| :=
    continuous_const.add (continuous_abs.comp (continuous_const.mul continuous_snd))
  exact (h1.rpow_const fun _ ↦ Or.inl (by positivity)).mul
    (h2.rpow_const fun _ ↦ Or.inl (by positivity))
theorem measurable_bourgainWeight (γ : ℝ → ℝ) [HasPolyDispersion γ] (s b : ℝ) :
    Measurable (bourgainWeight γ s b) := (continuous_bourgainWeight γ s b).measurable

/-- Polynomial upper bound for `bourgainWeight γ s b`. -/
theorem exists_bourgainWeight_le_poly (γ : ℝ → ℝ) [HasPolyDispersion γ] (s b : ℝ) :
    ∃ C > 0, ∃ M : ℕ, ∀ p : ℝ × ℝ, bourgainWeight γ s b p ≤ C * (1 + ‖p‖) ^ M := by
  obtain ⟨C₀, hC₀, N, hN⟩ := HasPolyDispersion.poly_bound (γ := γ)
  have h2pi_gt : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  set Ks := ⌈s⌉₊; set Kb := ⌈b⌉₊; set K := max 1 N
  set C₁ : ℝ := 2 * Real.pi + C₀ * (2 * Real.pi) ^ N
  refine ⟨C₁ ^ Kb * (2 * Real.pi) ^ Ks, by positivity, K * Kb + Ks, fun p ↦ ?_⟩
  have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  have h1p : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
  have hd_le : 1 + |2 * Real.pi * p.2| ≤ 2 * Real.pi * (1 + ‖p‖) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith
  have hd_rpow : (1 + |2 * Real.pi * p.2|) ^ s ≤ (2 * Real.pi) ^ Ks * (1 + ‖p‖) ^ Ks :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (2 * Real.pi * p.2)])
      (Nat.le_ceil s)).trans (by rw [Real.rpow_natCast, ← mul_pow]; gcongr)
  have hγ_le : γ (2 * Real.pi * p.2) ≤ C₀ * (2 * Real.pi) ^ N * (1 + ‖p‖) ^ K :=
    (hN _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd_le N) hC₀.le).trans
      (by rw [mul_pow, ← mul_assoc]; gcongr; exact le_max_right 1 N))
  have ha_le : 1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)| ≤ C₁ * (1 + ‖p‖) ^ K := by
    have htri := abs_sub (2 * Real.pi * |p.1|) (γ (2 * Real.pi * p.2))
    rw [abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg p.1)),
      abs_of_nonneg (HasPolyDispersion.nonneg (γ := γ) _)] at htri
    have h1pow : 1 + ‖p‖ ≤ (1 + ‖p‖) ^ K := by
      simpa only [pow_one] using pow_le_pow_right₀ h1p (le_max_left 1 N)
    simpa [C₁, add_mul] using (by nlinarith : 1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)| ≤
      2 * Real.pi * (1 + ‖p‖) ^ K + C₀ * (2 * Real.pi) ^ N * (1 + ‖p‖) ^ K)
  have ha_rpow : (1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)|) ^ b ≤
      C₁ ^ Kb * (1 + ‖p‖) ^ (K * Kb) :=
    (Real.rpow_le_rpow_of_exponent_le
      (by linarith [abs_nonneg (2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2))])
      (Nat.le_ceil b)).trans (by rw [Real.rpow_natCast, pow_mul, ← mul_pow]; gcongr)
  rw [bourgainWeight_apply]
  exact (mul_le_mul ha_rpow hd_rpow (by positivity) (by positivity)).trans_eq
    (by rw [pow_add]; ring)

/-- Polynomial upper bound for the reciprocal `(bourgainWeight γ s b)⁻¹`. -/
theorem exists_bourgainWeight_inv_le_poly (γ : ℝ → ℝ) [HasPolyDispersion γ] (s b : ℝ) :
    ∃ C > 0, ∃ M : ℕ, ∀ p : ℝ × ℝ, (bourgainWeight γ s b p)⁻¹ ≤ C * (1 + ‖p‖) ^ M := by
  simpa only [bourgainWeight_inv] using exists_bourgainWeight_le_poly γ (-s) (-b)

end BourgainWeight

/-- The two-branch Bourgain space `X_{s, b}(γ)`, represented by `w_{γ, s, b} · 𝓕 u ∈ L²(ℝ × ℝ)`. -/
@[ext]
structure BourgainSpace (γ : ℝ → ℝ) (s b : ℝ) where
  /-- The weighted spacetime-frequency `L²` representative `w_{γ, s, b} · 𝓕 u`. -/
  toFreqL2 : Lp ℂ 2 (volume : Measure (ℝ × ℝ))

namespace BourgainSpace

section HilbertSpace

variable {γ : ℝ → ℝ} {s b : ℝ}

instance : Zero (BourgainSpace γ s b) where zero := ⟨0⟩
instance : Add (BourgainSpace γ s b) where add u v := ⟨u.toFreqL2 + v.toFreqL2⟩
instance : Sub (BourgainSpace γ s b) where sub u v := ⟨u.toFreqL2 - v.toFreqL2⟩
instance : Neg (BourgainSpace γ s b) where neg u := ⟨-u.toFreqL2⟩
instance {R : Type*} [SMul R (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))] :
    SMul R (BourgainSpace γ s b) where smul c u := ⟨c • u.toFreqL2⟩
theorem injective_toFreqL2 : Function.Injective (toFreqL2 (γ := γ) (s := s) (b := b)) :=
  fun _ _ h ↦ BourgainSpace.ext h
instance : AddCommGroup (BourgainSpace γ s b) :=
  fast_instance% injective_toFreqL2.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `toFreqL2` as an additive homomorphism. -/
@[expose] def toFreqL2AddMonoidHom : BourgainSpace γ s b →+ Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  ⟨⟨toFreqL2, rfl⟩, fun _ _ ↦ rfl⟩
instance : Module ℂ (BourgainSpace γ s b) :=
  fast_instance% injective_toFreqL2.module ℂ toFreqL2AddMonoidHom (fun _ _ ↦ rfl)
/-- `toFreqL2` as a complex linear map. -/
@[expose] def toFreqL2ₗ : BourgainSpace γ s b →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  { toFun := toFreqL2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
instance : NormedAddCommGroup (BourgainSpace γ s b) :=
  fast_instance% NormedAddCommGroup.induced (BourgainSpace γ s b)
    (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) toFreqL2ₗ injective_toFreqL2

@[simp] theorem toFreqL2_zero : (0 : BourgainSpace γ s b).toFreqL2 = 0 := rfl
@[simp] theorem toFreqL2_add (u v : BourgainSpace γ s b) :
    (u + v).toFreqL2 = u.toFreqL2 + v.toFreqL2 := rfl
@[simp] theorem toFreqL2_sub (u v : BourgainSpace γ s b) :
    (u - v).toFreqL2 = u.toFreqL2 - v.toFreqL2 := rfl
@[simp] theorem toFreqL2_neg (u : BourgainSpace γ s b) : (-u).toFreqL2 = -u.toFreqL2 := rfl
@[simp] theorem toFreqL2_smul (c : ℂ) (u : BourgainSpace γ s b) :
    (c • u).toFreqL2 = c • u.toFreqL2 := rfl
@[simp] theorem norm_eq_norm_toFreqL2 (u : BourgainSpace γ s b) : ‖u‖ = ‖u.toFreqL2‖ := rfl

instance : NormedSpace ℂ (BourgainSpace γ s b) where
  norm_smul_le c u := by rw [norm_eq_norm_toFreqL2, toFreqL2_smul, norm_smul, norm_eq_norm_toFreqL2]
instance : InnerProductSpace ℂ (BourgainSpace γ s b) where
  inner u v := inner ℂ u.toFreqL2 v.toFreqL2
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.toFreqL2
  conj_inner_symm u v := inner_conj_symm u.toFreqL2 v.toFreqL2
  add_left u v w := inner_add_left u.toFreqL2 v.toFreqL2 w.toFreqL2
  smul_left u v c := inner_smul_left u.toFreqL2 v.toFreqL2 c

/-- The canonical linear isometry equivalence `BourgainSpace γ s b ≃ₗᵢ[ℂ] L²(ℝ × ℝ, ℂ)`. -/
def toFreqL2ₗᵢ : BourgainSpace γ s b ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  { toFreqL2ₗ with invFun := fun f ↦ ⟨f⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
                   norm_map' := fun _ ↦ rfl }
@[simp] theorem toFreqL2ₗᵢ_apply (u : BourgainSpace γ s b) : toFreqL2ₗᵢ u = u.toFreqL2 := by rfl
@[simp] theorem toFreqL2ₗᵢ_symm_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (toFreqL2ₗᵢ (γ := γ) (s := s) (b := b)).symm f = ⟨f⟩ := by rfl
instance : CompleteSpace (BourgainSpace γ s b) :=
  (toFreqL2ₗᵢ (γ := γ) (s := s) (b := b)).toIsometryEquiv.completeSpace

/-- Unweighted spacetime-frequency function `𝓕 u(τ, ξ) = w_{γ, s, b}(τ, ξ)⁻¹ · u.toFreqL2(τ, ξ)`. -/
def fourierFun (u : BourgainSpace γ s b) (p : ℝ × ℝ) : ℂ :=
  ((bourgainWeight γ s b p : ℝ) : ℂ)⁻¹ * u.toFreqL2 p
theorem fourierFun_def (u : BourgainSpace γ s b) :
    u.fourierFun = fun p ↦ ((bourgainWeight γ s b p : ℝ) : ℂ)⁻¹ * u.toFreqL2 p := by rfl
@[simp, grind =] theorem fourierFun_apply (u : BourgainSpace γ s b) (p : ℝ × ℝ) :
    u.fourierFun p = ((bourgainWeight γ s b p : ℝ) : ℂ)⁻¹ * u.toFreqL2 p := by rfl

end HilbertSpace

/-! ### Schwartz inclusion, density, tempered distribution embedding, and order inclusions -/

section SchwartzAndDistr

variable {γ : ℝ → ℝ} [HasPolyDispersion γ] {s b s' b' : ℝ}

private theorem exists_norm_bourgainWeight_mul_le_seminorm (s b : ℝ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(ℝ × ℝ, ℂ),
      MemLp (fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p) 2 volume ∧
        (eLpNorm (fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p) 2 volume).toReal ≤
          C * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) ψ := by
  obtain ⟨C₀, hC₀, M, hM⟩ := exists_bourgainWeight_le_poly γ s b
  set l : ℕ := (volume : Measure (ℝ × ℝ)).integrablePower
  set I : ℝ := ∫ p : ℝ × ℝ, (1 + ‖p‖) ^ (-(l : ℝ))
  have hI_int : Integrable (fun p : ℝ × ℝ ↦ (1 + ‖p‖) ^ (-(l : ℝ))) volume :=
    Measure.integrable_pow_neg_integrablePower volume
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  refine ⟨M + l, C₀ * 2 ^ (M + l) * Real.sqrt I, by positivity, fun ψ ↦ ?_⟩
  set S : ℝ := (Finset.Iic (M + l, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) ψ
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  have hpt (p : ℝ × ℝ) : ‖((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p‖ ≤
      C₀ * 2 ^ (M + l) * S * (1 + ‖p‖) ^ (-(l : ℝ)) := by
    have hdec : (1 + ‖p‖) ^ (M + l) * ‖ψ p‖ ≤ 2 ^ (M + l) * S := by
      simpa only [norm_iteratedFDeriv_zero] using
        ψ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + l, 0)) le_rfl le_rfl p
    have hsplit : (1 + ‖p‖) ^ M = (1 + ‖p‖) ^ (-(l : ℝ)) * (1 + ‖p‖) ^ (M + l) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le]
    calc bourgainWeight γ s b p * ‖ψ p‖ ≤ C₀ * (1 + ‖p‖) ^ M * ‖ψ p‖ := by gcongr; exact hM p
      _ = C₀ * (1 + ‖p‖) ^ (-(l : ℝ)) * ((1 + ‖p‖) ^ (M + l) * ‖ψ p‖) := by rw [hsplit]; ring
      _ ≤ C₀ * (1 + ‖p‖) ^ (-(l : ℝ)) * (2 ^ (M + l) * S) := by gcongr
      _ = C₀ * 2 ^ (M + l) * S * (1 + ‖p‖) ^ (-(l : ℝ)) := by ring
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p) volume :=
    ((Complex.continuous_ofReal.comp (continuous_bourgainWeight γ s b)).mul
      ψ.continuous).aestronglyMeasurable
  have hsq_le (p : ℝ × ℝ) : ‖((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p‖ ^ 2 ≤
      (C₀ * 2 ^ (M + l) * S) ^ 2 * (1 + ‖p‖) ^ (-(l : ℝ)) := by
    have h1 : (1 + ‖p‖) ^ (-(l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg p]) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
    rw [mul_pow, sq ((1 + ‖p‖) ^ (-(l : ℝ)))] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) h1) (sq_nonneg _))
  have hsq_int :
      Integrable (fun p : ℝ × ℝ ↦ ‖((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p‖ ^ 2) volume :=
    (hI_int.const_mul _).mono' (hmeas.norm.pow 2)
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le p)
  have hmem := (memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int
  refine ⟨hmem, ?_⟩
  have heLp_sq := eLpNorm_two_toReal_sq hmem
  have hint_le : ∫ p : ℝ × ℝ, ‖((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p‖ ^ 2 ≤
      (C₀ * 2 ^ (M + l) * Real.sqrt I * S) ^ 2 :=
    (integral_mono hsq_int (hI_int.const_mul _) hsq_le).trans_eq (by
      rw [integral_const_mul]
      have := Real.sq_sqrt hI_nn; nlinarith [mul_pow (C₀ * 2 ^ (M + l) * S) (Real.sqrt I) 2])
  change (eLpNorm _ 2 volume).toReal ≤ C₀ * 2 ^ (M + l) * Real.sqrt I * S
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm
    (fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p) 2 volume),
    mul_nonneg (by positivity : 0 ≤ C₀ * 2 ^ (M + l) * Real.sqrt I) hS_nn]

private theorem memLp_bourgainWeight_mul_schwartz (s b : ℝ) (ψ : 𝓢(ℝ × ℝ, ℂ)) :
    MemLp (fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * ψ p) 2 volume :=
  ((exists_norm_bourgainWeight_mul_le_seminorm (γ := γ) s b).choose_spec.choose_spec.2 ψ).1

/-- Continuous inclusion `𝓢(ℝ × ℝ, ℂ) →L[ℂ] BourgainSpace γ s b` via `w_{γ, s, b} · 𝓕 φ`. -/
def ofSchwartz : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] BourgainSpace γ s b :=
  let m := memLp_bourgainWeight_mul_schwartz (γ := γ) s b
  (SchwartzMap.mkCLMtoNormedSpace (fun ψ ↦ (⟨(m ψ).toLp _⟩ : BourgainSpace γ s b))
    (fun ψ₁ ψ₂ ↦ BourgainSpace.ext (Lp.ext (by
      filter_upwards [(m (ψ₁ + ψ₂)).coeFn_toLp, Lp.coeFn_add ((m ψ₁).toLp _) ((m ψ₂).toLp _),
        (m ψ₁).coeFn_toLp, (m ψ₂).coeFn_toLp] with p hp hadd h1 h2
      rw [hp, toFreqL2_add, hadd, Pi.add_apply, h1, h2, add_apply, mul_add])))
    (fun c ψ ↦ BourgainSpace.ext (Lp.ext (by
      filter_upwards [(m (c • ψ)).coeFn_toLp, Lp.coeFn_smul c ((m ψ).toLp _), (m ψ).coeFn_toLp]
        with p hp hsm h
      simp only [RingHom.id_apply]
      rw [hp, toFreqL2_smul, hsm, Pi.smul_apply, h, smul_apply, smul_eq_mul, smul_eq_mul]; ring)))
    (by
      obtain ⟨k, C, hC, hbound⟩ := exists_norm_bourgainWeight_mul_le_seminorm (γ := γ) s b
      exact ⟨Finset.Iic (k, 0), C, hC, fun ψ ↦ by
        rw [norm_eq_norm_toFreqL2, Lp.norm_toLp]; exact (hbound ψ).2⟩)).comp
    (FourierTransform.fourierCLM ℂ 𝓢(ℝ × ℝ, ℂ))
theorem coeFn_toFreqL2_ofSchwartz (φ : 𝓢(ℝ × ℝ, ℂ)) :
    (ofSchwartz (γ := γ) (s := s) (b := b) φ).toFreqL2 =ᵐ[volume]
      fun p : ℝ × ℝ ↦ ((bourgainWeight γ s b p : ℝ) : ℂ) * 𝓕 φ p :=
  (memLp_bourgainWeight_mul_schwartz (γ := γ) s b (𝓕 φ)).coeFn_toLp
theorem fourierFun_ofSchwartz_ae (φ : 𝓢(ℝ × ℝ, ℂ)) :
    (ofSchwartz (γ := γ) (s := s) (b := b) φ).fourierFun =ᵐ[volume] fun p ↦ 𝓕 φ p :=
  (coeFn_toFreqL2_ofSchwartz (γ := γ) (s := s) (b := b) φ).mono fun p hp ↦ by
    rw [fourierFun_apply, hp, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (bourgainWeight_pos γ s b p).ne')]

private theorem exists_closedBall_tail_lt (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) {η : ℝ}
    (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧
      ∫ p : ℝ × ℝ, (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ.indicator (fun p ↦ ‖f p‖ ^ 2) p < η := by
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
      (Metric.closedBall (0 : ℝ × ℝ) (n + 1 : ℝ))ᶜ.indicator (fun p ↦ ‖f p‖ ^ 2) p)
      Filter.atTop (nhds 0) := by
    rw [← integral_zero (ℝ × ℝ) ℝ]
    exact tendsto_integral_of_dominated_convergence (fun p ↦ ‖f p‖ ^ 2)
      (fun _ ↦ hsq.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl)
      hsq (fun n ↦ .of_forall fun p ↦ by
        by_cases hp : p ∈ (Metric.closedBall (0 : ℝ × ℝ) (n + 1 : ℝ))ᶜ <;> simp [hp])
      (.of_forall fun p ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈‖p‖⌉₊) fun n hn ↦
        Set.indicator_of_notMem (by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]
          linarith [(Nat.le_ceil ‖p‖).trans (Nat.cast_le.mpr hn)]) _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) η hη
  refine ⟨N + 1, by positivity, ?_⟩
  have hnn : 0 ≤ ∫ p : ℝ × ℝ,
      (Metric.closedBall (0 : ℝ × ℝ) (N + 1 : ℝ))ᶜ.indicator (fun p ↦ ‖f p‖ ^ 2) p :=
    integral_nonneg fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  simpa [Real.dist_eq, abs_of_nonneg hnn] using hN N le_rfl

private theorem aestronglyMeasurable_fourierFun (u : BourgainSpace γ s b) :
    AEStronglyMeasurable u.fourierFun volume :=
  ((Complex.continuous_ofReal.comp (continuous_bourgainWeight γ s b)).inv₀ fun p ↦
    Complex.ofReal_ne_zero.mpr (bourgainWeight_pos γ s b p).ne').aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u.toFreqL2)

/-- **Density of Schwartz functions in `BourgainSpace γ s b`.** -/
theorem denseRange_ofSchwartz : DenseRange (ofSchwartz (γ := γ) (s := s) (b := b)) := by
  intro u; rw [Metric.mem_closure_range_iff]; intro ε hε
  obtain ⟨R, hR, htail⟩ := exists_closedBall_tail_lt u.toFreqL2 (by positivity : 0 < (ε / 2) ^ 2)
  set B := Metric.closedBall (0 : ℝ × ℝ) R; set B' := Metric.closedBall (0 : ℝ × ℝ) (R + 1)
  have hB_m : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB'_c : IsCompact B' := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ :=
    hB'_c.exists_bound_of_continuousOn (continuous_bourgainWeight γ s b).continuousOn
  obtain ⟨M₁, hM₁⟩ :=
    hB'_c.exists_bound_of_continuousOn (continuous_bourgainWeight γ (-s) (-b)).continuousOn
  set M := max M₀ 1; set M' := max M₁ 1
  have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
  have hw_le {p} (hp : p ∈ B') : bourgainWeight γ s b p ≤ M :=
    ((Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le).symm.trans_le (hM₀ p hp)).trans
      (le_max_left _ _)
  have hwinv_le {p} (hp : p ∈ B') : (bourgainWeight γ s b p)⁻¹ ≤ M' := by
    have := hM₁ p hp
    rw [← bourgainWeight_inv, Real.norm_of_nonneg (inv_nonneg.mpr (bourgainWeight_pos γ s b p).le)]
      at this
    exact this.trans (le_max_left _ _)
  set h : ℝ × ℝ → ℂ := B.indicator u.fourierFun
  have hh_mem : MemLp h 2 volume := ((Lp.memLp u.toFreqL2).norm.const_mul M').mono'
    ((aestronglyMeasurable_fourierFun u).indicator hB_m) (.of_forall fun p ↦ by
      by_cases hp : p ∈ B
      · simp only [h, Set.indicator_of_mem hp, fourierFun_apply, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le]
        exact mul_le_mul_of_nonneg_right
          (hwinv_le (Metric.closedBall_subset_closedBall (by linarith) hp)) (norm_nonneg _)
      · simp only [h, Set.indicator_of_notMem hp, norm_zero]
        exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (norm_nonneg _))
  obtain ⟨ψ₀, hψ₀⟩ := (Metric.mem_closure_range_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := ℝ × ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top (hh_mem.toLp h))) (ε / (2 * M)) (by positivity)
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  set ψFun : ℝ × ℝ → ℂ := fun p ↦ ((χ p.1 * χ p.2 : ℝ) : ℂ) * ψ₀ p
  have hsupp : Function.support ψFun ⊆ B' := fun p hp ↦ by
    rw [Function.mem_support] at hp
    have hbnd (x : ℝ) (hx : χ x ≠ 0) : ‖x‖ ≤ R + 1 := by
      have hx' : x ∈ Metric.ball (0 : ℝ) (R + 1) := χ.support_eq ▸ Function.mem_support.mpr hx
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hx' : ‖x‖ < R + 1).le
    simpa [B', Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] using
      ⟨hbnd p.1 fun h0 ↦ hp (by simp [ψFun, h0]), hbnd p.2 fun h0 ↦ hp (by simp [ψFun, h0])⟩
  set ψ : 𝓢(ℝ × ℝ, ℂ) := (HasCompactSupport.of_support_subset_isCompact hB'_c hsupp).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp
      ((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd))).mul (ψ₀.smooth ⊤))
  refine ⟨𝓕⁻ ψ, ?_⟩
  have hf₁_mem := (Lp.memLp u.toFreqL2).indicator hB_m.nullMeasurableSet
  set f₁ := hf₁_mem.toLp _
  have hdist1 : ‖(ofSchwartz (γ := γ) (s := s) (b := b) (𝓕⁻ ψ)).toFreqL2 - f₁‖ < ε / 2 := by
    have hae_le : ∀ᵐ p : ℝ × ℝ ∂volume,
        ‖((ofSchwartz (γ := γ) (s := s) (b := b) (𝓕⁻ ψ)).toFreqL2 - f₁) p‖ ≤
          ‖((M : ℂ) • (ψ₀.toLp 2 volume - hh_mem.toLp h)) p‖ := by
      filter_upwards [Lp.coeFn_sub ((ofSchwartz (γ := γ) (s := s) (b := b) (𝓕⁻ ψ)).toFreqL2) f₁,
        coeFn_toFreqL2_ofSchwartz (γ := γ) (s := s) (b := b) (𝓕⁻ ψ), hf₁_mem.coeFn_toLp,
        Lp.coeFn_smul (M : ℂ) (ψ₀.toLp 2 volume - hh_mem.toLp h),
        Lp.coeFn_sub (ψ₀.toLp 2 volume) (hh_mem.toLp h), ψ₀.coeFn_toLp 2 volume,
        hh_mem.coeFn_toLp] with p hsub1 hof hf1 hsm hsub2 hψ0 hh
      rw [hsub1, Pi.sub_apply, hof, hf1, FourierTransform.fourier_fourierInv_eq, hsm, Pi.smul_apply,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le, hsub2, Pi.sub_apply,
        hψ0, hh]
      change ‖((bourgainWeight γ s b p : ℝ) : ℂ) * ψFun p - B.indicator (u.toFreqL2 : ℝ × ℝ → ℂ) p‖
        ≤ M * ‖ψ₀ p - h p‖
      by_cases hpB : p ∈ B
      · have hpm : max ‖p.1‖ ‖p.2‖ ≤ R := by
          simpa [B, Metric.mem_closedBall, dist_zero_right, Prod.norm_def] using hpB
        have hp1 : p.1 ∈ Metric.closedBall (0 : ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_left _ _).trans hpm
        have hp2 : p.2 ∈ Metric.closedBall (0 : ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_right _ _).trans hpm
        rw [show ((bourgainWeight γ s b p : ℝ) : ℂ) * ψFun p -
            B.indicator (u.toFreqL2 : ℝ × ℝ → ℂ) p =
            ((bourgainWeight γ s b p : ℝ) : ℂ) * (ψ₀ p - h p) by
            simp only [ψFun, χ.one_of_mem_closedBall hp1, χ.one_of_mem_closedBall hp2, mul_one,
              Complex.ofReal_one, one_mul, h, Set.indicator_of_mem hpB, fourierFun_apply]
            rw [mul_sub, mul_inv_cancel_left₀
              (Complex.ofReal_ne_zero.mpr (bourgainWeight_pos γ s b p).ne')],
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le]
        exact mul_le_mul_of_nonneg_right
          (hw_le (Metric.closedBall_subset_closedBall (by linarith) hpB)) (norm_nonneg _)
      · by_cases hpB' : p ∈ B'
        · simp only [ψFun, h, Set.indicator_of_notMem hpB, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le,
            Real.norm_of_nonneg (mul_nonneg χ.nonneg χ.nonneg)]
          exact mul_le_mul (hw_le hpB') (mul_le_of_le_one_left (norm_nonneg _)
            (by simpa using mul_le_mul χ.le_one χ.le_one χ.nonneg zero_le_one))
            (mul_nonneg (mul_nonneg χ.nonneg χ.nonneg) (norm_nonneg _)) hM.le
        · have h0 : ψFun p = 0 := not_not.mp fun hne ↦ hpB' (hsupp (Function.mem_support.mpr hne))
          simp only [h0, mul_zero, Set.indicator_of_notMem hpB, sub_zero, norm_zero]
          exact mul_nonneg hM.le (norm_nonneg _)
    have hψ₀' : ‖ψ₀.toLp 2 volume - hh_mem.toLp h‖ < ε / (2 * M) := by
      rw [dist_comm] at hψ₀; simpa [dist_eq_norm, SchwartzMap.toLpCLM_apply] using hψ₀
    exact ((Lp.norm_le_norm_of_ae_le hae_le).trans_eq (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM.le])).trans_lt
      ((mul_lt_mul_of_pos_left hψ₀' hM).trans_eq (by field_simp))
  have hdist2 : ‖f₁ - u.toFreqL2‖ < ε / 2 := by
    have hsq_eq : ‖f₁ - u.toFreqL2‖ ^ 2 =
        ∫ p : ℝ × ℝ, Bᶜ.indicator (fun p ↦ ‖u.toFreqL2 p‖ ^ 2) p := by
      rw [Lp.norm_def, eLpNorm_two_toReal_sq (Lp.memLp (f₁ - u.toFreqL2))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f₁ u.toFreqL2, hf₁_mem.coeFn_toLp] with p hsub hf1
      rw [hsub, Pi.sub_apply, hf1]; by_cases hp : p ∈ B <;> simp [hp]
    nlinarith [norm_nonneg (f₁ - u.toFreqL2)]
  rw [dist_comm, dist_eq_norm, norm_eq_norm_toFreqL2, toFreqL2_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ f₁ _).trans_lt (by linarith)

private theorem integrable_fourierFun_mul_fourierInv (u : BourgainSpace γ s b) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ u.fourierFun p * 𝓕⁻ φ p) volume ∧
      ‖∫ p : ℝ × ℝ, u.fourierFun p * 𝓕⁻ φ p‖ ≤
        ‖u‖ * (eLpNorm (fun p : ℝ × ℝ ↦
          ((bourgainWeight γ (-s) (-b) p : ℝ) : ℂ) * 𝓕⁻ φ p) 2 volume).toReal := by
  have hg := memLp_bourgainWeight_mul_schwartz (γ := γ) (-s) (-b) (𝓕⁻ φ)
  rw [show (fun p : ℝ × ℝ ↦ u.fourierFun p * 𝓕⁻ φ p) =
      fun p : ℝ × ℝ ↦ u.toFreqL2 p * (((bourgainWeight γ (-s) (-b) p : ℝ) : ℂ) * 𝓕⁻ φ p) by
      ext p; rw [fourierFun_apply, ← bourgainWeight_inv, Complex.ofReal_inv]; ring]
  exact ⟨(Lp.memLp u.toFreqL2).integrable_mul hg, by
    simpa [norm_eq_norm_toFreqL2, Lp.norm_def] using
      norm_integral_mul_le_eLpNorm_two (Lp.memLp u.toFreqL2) hg⟩

private def toDistrEvalCLM (φ : 𝓢(ℝ × ℝ, ℂ)) : BourgainSpace γ s b →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ p : ℝ × ℝ, u.fourierFun p * 𝓕⁻ φ p
      map_add' := fun u v ↦ by
        rw [← integral_add (integrable_fourierFun_mul_fourierInv u φ).1
          (integrable_fourierFun_mul_fourierInv v φ).1]
        exact integral_congr_ae ((Lp.coeFn_add u.toFreqL2 v.toFreqL2).mono fun p hp ↦ by
          dsimp only; simp only [fourierFun_apply, toFreqL2_add, hp, Pi.add_apply]; ring)
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c u.toFreqL2).mono fun p hp ↦ by
          dsimp only; simp only [fourierFun_apply, toFreqL2_smul, hp, Pi.smul_apply, smul_eq_mul]
          ring) }
    (eLpNorm (fun p : ℝ × ℝ ↦ ((bourgainWeight γ (-s) (-b) p : ℝ) : ℂ) * 𝓕⁻ φ p) 2 volume).toReal
    fun u ↦ (integrable_fourierFun_mul_fourierInv u φ).2.trans_eq (mul_comm _ _)

/-- Continuous embedding `BourgainSpace γ s b →L[ℂ] 𝓢'(ℝ × ℝ, ℂ)` via `∫ u.fourierFun · 𝓕⁻ φ`. -/
def toDistr : BourgainSpace γ s b →L[ℂ] 𝓢'(ℝ × ℝ, ℂ) where
  toFun u := ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    ((SchwartzMap.mkCLMtoNormedSpace (fun ψ ↦ ∫ p : ℝ × ℝ, u.fourierFun p * ψ p)
      (fun ψ₁ ψ₂ ↦ by
        have h1 := (integrable_fourierFun_mul_fourierInv u (𝓕 ψ₁)).1
        have h2 := (integrable_fourierFun_mul_fourierInv u (𝓕 ψ₂)).1
        simp only [FourierTransform.fourierInv_fourier_eq] at h1 h2
        simpa only [add_apply, mul_add] using integral_add h1 h2)
      (fun c ψ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun p ↦ by ring))
      (by
        obtain ⟨k, C, hC, hbound⟩ := exists_norm_bourgainWeight_mul_le_seminorm (γ := γ) (-s) (-b)
        refine ⟨Finset.Iic (k, 0), ‖u‖ * C, by positivity, fun ψ ↦ ?_⟩
        have h := (integrable_fourierFun_mul_fourierInv u (𝓕 ψ)).2
        simp only [FourierTransform.fourierInv_fourier_eq] at h
        exact h.trans ((mul_le_mul_of_nonneg_left (hbound ψ).2 (norm_nonneg u)).trans_eq
          (mul_assoc _ _ _).symm))).comp (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ × ℝ, ℂ)))
  map_add' u v := by ext φ; exact (toDistrEvalCLM (γ := γ) (s := s) (b := b) φ).map_add u v
  map_smul' c u := by ext φ; exact (toDistrEvalCLM (γ := γ) (s := s) (b := b) φ).map_smul c u
  cont := PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦
    (toDistrEvalCLM (γ := γ) (s := s) (b := b) φ).continuous

@[simp] theorem toDistr_apply (u : BourgainSpace γ s b) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    toDistr u φ = ∫ p : ℝ × ℝ, u.fourierFun p * 𝓕⁻ φ p := by rfl

@[simp] theorem toDistr_ofSchwartz (φ : 𝓢(ℝ × ℝ, ℂ)) :
    toDistr (ofSchwartz (γ := γ) (s := s) (b := b) φ) =
      SchwartzMap.toTemperedDistributionCLM (ℝ × ℝ) ℂ volume φ := by
  ext ψ
  have h1 : ∫ p : ℝ × ℝ, (ofSchwartz (γ := γ) (s := s) (b := b) φ).fourierFun p * 𝓕⁻ ψ p =
      ∫ p : ℝ × ℝ, 𝓕 φ p * 𝓕⁻ ψ p :=
    integral_congr_ae ((fourierFun_ofSchwartz_ae φ).mono fun p hp ↦ by dsimp only; rw [hp])
  rw [toDistr_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume) φ ψ,
    h1, integral_fourier_mul_fourierInv]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- The tempered-distribution embedding `BourgainSpace.toDistr` is injective. -/
theorem toDistr_injective : Function.Injective (toDistr (γ := γ) (s := s) (b := b)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hloc : LocallyIntegrable u.fourierFun volume := fun x ↦ by
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      (continuous_bourgainWeight γ (-s) (-b)).continuousOn
    refine ((((Lp.memLp u.toFreqL2).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall x 1)).norm.const_mul (max M 0)).mono'
      (aestronglyMeasurable_fourierFun u).restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with p hp
    rw [fourierFun_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (bourgainWeight_pos γ s b p).le]
    have hMp := hM p hp
    rw [← bourgainWeight_inv, Real.norm_of_nonneg (inv_nonneg.mpr (bourgainWeight_pos γ s b p).le)]
      at hMp
    exact mul_le_mul_of_nonneg_right (hMp.trans (le_max_left _ _)) (norm_nonneg _)
  have hae : u.fourierFun =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc ↦ by
      set φ : 𝓢(ℝ × ℝ, ℂ) :=
        (hψc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (by fun_prop)
      have h0 := DFunLike.congr_fun hu (𝓕 φ)
      rw [toDistr_apply, FourierTransform.fourierInv_fourier_eq] at h0
      simpa [φ, Complex.coe_smul, mul_comm] using h0
  apply BourgainSpace.ext; apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with p hp h0
  rw [toFreqL2_zero, h0, Pi.zero_apply]; rw [Pi.zero_apply, fourierFun_apply] at hp
  exact (mul_eq_zero.mp hp).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (bourgainWeight_pos γ s b p).ne'))

omit [HasPolyDispersion γ] in
private theorem norm_bourgainWeight_sub_mul_le (hs : s ≤ s') (hb : b ≤ b') (p : ℝ × ℝ) (z : ℂ) :
    ‖((bourgainWeight γ (s - s') (b - b') p : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  have hr : bourgainWeight γ (s - s') (b - b') p ≤ 1 := by
    simpa [bourgainWeight_apply] using
      bourgainWeight_mono γ (sub_nonpos.mpr hs) (sub_nonpos.mpr hb) p
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (bourgainWeight_pos γ (s - s') (b - b') p).le]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

private theorem memLp_inclusion_mul (hs : s ≤ s') (hb : b ≤ b')
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (fun p : ℝ × ℝ ↦ ((bourgainWeight γ (s - s') (b - b') p : ℝ) : ℂ) * f p) 2 volume :=
  (Lp.memLp f).of_le ((Complex.continuous_ofReal.comp
    (continuous_bourgainWeight γ (s - s') (b - b'))).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (.of_forall fun p ↦ norm_bourgainWeight_sub_mul_le hs hb p _)

/-- Contractive monotonicity inclusion `BourgainSpace γ s' b' →L[ℂ] BourgainSpace γ s b`. -/
def inclusion (hs : s ≤ s') (hb : b ≤ b') : BourgainSpace γ s' b' →L[ℂ] BourgainSpace γ s b :=
  let L := mulLp (fun p : ℝ × ℝ ↦ ((bourgainWeight γ (s - s') (b - b') p : ℝ) : ℂ))
    (memLp_inclusion_mul hs hb)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L u.toFreqL2⟩
      map_add' := fun u v ↦ BourgainSpace.ext (L.map_add u.toFreqL2 v.toFreqL2)
      map_smul' := fun c u ↦ BourgainSpace.ext (L.map_smul c u.toFreqL2) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_eq_norm_toFreqL2]
      exact Lp.norm_le_norm_of_ae_le ((memLp_inclusion_mul hs hb u.toFreqL2).coeFn_toLp.mono
        fun p hp ↦ by
          change ‖(memLp_inclusion_mul hs hb u.toFreqL2).toLp _ p‖ ≤ ‖u.toFreqL2 p‖
          rw [hp]; exact norm_bourgainWeight_sub_mul_le hs hb p _)

theorem coeFn_toFreqL2_inclusion (hs : s ≤ s') (hb : b ≤ b') (u : BourgainSpace γ s' b') :
    (inclusion hs hb u).toFreqL2 =ᵐ[volume]
      fun p : ℝ × ℝ ↦ ((bourgainWeight γ (s - s') (b - b') p : ℝ) : ℂ) * u.toFreqL2 p :=
  (memLp_inclusion_mul hs hb u.toFreqL2).coeFn_toLp
theorem fourierFun_inclusion_ae (hs : s ≤ s') (hb : b ≤ b') (u : BourgainSpace γ s' b') :
    (inclusion hs hb u).fourierFun =ᵐ[volume] u.fourierFun :=
  (coeFn_toFreqL2_inclusion hs hb u).mono fun p hp ↦ by
    rw [fourierFun_apply, fourierFun_apply, hp, ← mul_assoc]; congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    rw [bourgainWeight_inv, bourgainWeight_inv, bourgainWeight_mul]; congr 1 <;> ring
theorem norm_inclusion_le_one (hs : s ≤ s') (hb : b ≤ b') :
    ‖(inclusion (γ := γ) hs hb : BourgainSpace γ s' b' →L[ℂ] BourgainSpace γ s b)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_eq_norm_toFreqL2, norm_eq_norm_toFreqL2]
    exact Lp.norm_le_norm_of_ae_le ((coeFn_toFreqL2_inclusion hs hb u).mono fun p hp ↦ by
      rw [hp]; exact norm_bourgainWeight_sub_mul_le hs hb p _)
@[simp] theorem toDistr_inclusion (hs : s ≤ s') (hb : b ≤ b') (u : BourgainSpace γ s' b') :
    toDistr (inclusion hs hb u) = toDistr u := by
  ext φ; rw [toDistr_apply, toDistr_apply]
  exact integral_congr_ae ((fourierFun_inclusion_ae hs hb u).mono fun p hp ↦ by dsimp only; rw [hp])
@[simp] theorem inclusion_ofSchwartz (hs : s ≤ s') (hb : b ≤ b') (φ : 𝓢(ℝ × ℝ, ℂ)) :
    inclusion hs hb (ofSchwartz (γ := γ) (s := s') (b := b') φ) =
      ofSchwartz (γ := γ) (s := s) (b := b) φ := toDistr_injective (by simp)
@[simp] theorem inclusion_self (u : BourgainSpace γ s b) : inclusion le_rfl le_rfl u = u :=
  toDistr_injective (by simp)
@[simp] theorem inclusion_comp {s'' b'' : ℝ} (hs₁ : s ≤ s') (hb₁ : b ≤ b')
    (hs₂ : s' ≤ s'') (hb₂ : b' ≤ b'') (u : BourgainSpace γ s'' b'') :
    inclusion hs₁ hb₁ (inclusion hs₂ hb₂ u) = inclusion (hs₁.trans hs₂) (hb₁.trans hb₂) u :=
  toDistr_injective (by simp)

/-- Whenever `b < b'`, the monotonicity inclusion `inclusion hs hb.le` is not surjective. -/
theorem not_surjective_inclusion_of_lt (hs : s ≤ s') (hb : b < b') :
    ¬ Function.Surjective (inclusion (γ := γ) hs hb.le) := by
  intro hsurj
  set δ := b' - b; have hδ : 0 < δ := sub_pos.mpr hb
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((HasPolyDispersion.continuous (γ := γ)).comp (continuous_const.mul continuous_id)).continuousOn
  set K := max K₀ 0; set a := max 1 (K / Real.pi)
  have hγ_le {ξ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : γ (2 * Real.pi * ξ) ≤ K :=
    ((Real.norm_of_nonneg (HasPolyDispersion.nonneg (γ := γ) _)).symm.trans_le (hK₀ ξ hξ)).trans
      (le_max_left _ _)
  have ha1 : 1 ≤ a := le_max_left _ _; have ha_pos : 0 < a := one_pos.trans_le ha1
  set S : Set (ℝ × ℝ) := Set.Ioi a ×ˢ Set.Icc (0 : ℝ) 1
  have hS_m : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Icc
  set g : ℝ × ℝ → ℂ := S.indicator fun p ↦ ((p.1 ^ (-(1 + δ) / 2) : ℝ) : ℂ)
  have hg_mem : MemLp g 2 volume := by
    have hmeas : AEStronglyMeasurable g volume := (aestronglyMeasurable_indicator_iff hS_m).2
      (ContinuousOn.aestronglyMeasurable (fun p hp ↦ (Complex.continuous_ofReal.continuousAt.comp
        (ContinuousAt.rpow_const continuousAt_fst
          (Or.inl (ha_pos.trans hp.1).ne'))).continuousWithinAt) hS_m)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have h1 : IntegrableOn (fun τ : ℝ ↦ (τ ^ (-(1 + δ) / 2)) ^ 2) (Set.Ioi a) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := -(1 + δ)) (by linarith) ha_pos).congr_fun (fun τ hτ ↦ by
        dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_pos.trans hτ).le]
        congr 1; push_cast; ring) measurableSet_Ioi
    have h2 : Integrable ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    exact ((h1.integrable_indicator measurableSet_Ioi).mul_prod h2).congr (.of_forall fun p ↦ by
      by_cases hp : p ∈ S
      · simp only [g, Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
          mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp only [g, Set.indicator_of_notMem hp, norm_zero, sq, zero_mul]
        by_cases h1p : p.1 ∈ Set.Ioi a
        · simp [Set.indicator_of_notMem (fun h2p ↦ hp ⟨h1p, h2p⟩)]
        · simp [Set.indicator_of_notMem h1p])
  obtain ⟨v, hv⟩ := hsurj ⟨hg_mem.toLp g⟩
  have hv_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v.toFreqL2)).1
    (Lp.memLp v.toFreqL2)
  have hv_eq_lp : (inclusion hs hb.le v).toFreqL2 = hg_mem.toLp g := congrArg toFreqL2 hv
  have hlow : ∀ᵐ p : ℝ × ℝ ∂volume,
      S.indicator (fun p ↦ p.1 ^ (-1 : ℝ)) p ≤ ‖v.toFreqL2 p‖ ^ 2 := by
    filter_upwards [coeFn_toFreqL2_inclusion hs hb.le v, hv_eq_lp ▸ hg_mem.coeFn_toLp]
      with p hinc hg_ae
    by_cases hp : p ∈ S
    · have hp1_gt1 : 1 < p.1 := ha1.trans_lt hp.1; have hp1_pos : 0 < p.1 := one_pos.trans hp1_gt1
      have hK_le : K ≤ Real.pi * p.1 := by
        have := (div_le_iff₀ Real.pi_pos).mp ((le_max_right 1 (K / Real.pi)).trans hp.1.le)
        linarith
      have hge : p.1 ≤ 1 + |2 * Real.pi * |p.1| - γ (2 * Real.pi * p.2)| := by
        have : p.1 ≤ 2 * Real.pi * p.1 - γ (2 * Real.pi * p.2) := by
          nlinarith [Real.pi_gt_three, hγ_le hp.2]
        rw [abs_of_pos hp1_pos, abs_of_nonneg (by linarith)]; linarith
      have hr_inv : p.1 ^ δ ≤ (bourgainWeight γ (s - s') (b - b') p)⁻¹ := by
        rw [bourgainWeight_inv, bourgainWeight_apply, neg_sub, neg_sub]
        simpa using mul_le_mul (Real.rpow_le_rpow hp1_pos.le hge hδ.le)
          (Real.one_le_rpow (by nlinarith [Real.pi_pos, abs_nonneg p.2]) (sub_nonneg.mpr hs))
          zero_le_one (by positivity)
      have hv_eq : ‖v.toFreqL2 p‖ = (bourgainWeight γ (s - s') (b - b') p)⁻¹ * ‖g p‖ := by
        have hw0 := bourgainWeight_pos γ (s - s') (b - b') p
        have hnorm := congrArg norm (hinc.symm.trans hg_ae)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le] at hnorm
        rw [← hnorm, inv_mul_cancel_left₀ hw0.ne']
      rw [Set.indicator_of_mem hp, hv_eq, mul_pow,
        show ‖g p‖ = p.1 ^ (-(1 + δ) / 2) by
          rw [show g p = ((p.1 ^ (-(1 + δ) / 2) : ℝ) : ℂ) from Set.indicator_of_mem hp _,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp1_pos.le _)]]
      calc p.1 ^ (-1 : ℝ) ≤ p.1 ^ (δ - 1) :=
            Real.rpow_le_rpow_of_exponent_le hp1_gt1.le (by linarith)
        _ = (p.1 ^ δ) ^ 2 * (p.1 ^ (-(1 + δ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp1_pos.le,
              ← Real.rpow_mul hp1_pos.le, ← Real.rpow_add hp1_pos]; congr 1; push_cast; ring
        _ ≤ _ := by gcongr
    · rw [Set.indicator_of_notMem hp]; exact sq_nonneg _
  have hdiv : Integrable (S.indicator fun p : ℝ × ℝ ↦ p.1 ^ (-1 : ℝ)) volume :=
    hv_sq.mono' ((aestronglyMeasurable_indicator_iff hS_m).2 (ContinuousOn.aestronglyMeasurable
      (fun p hp ↦ (ContinuousAt.rpow_const continuousAt_fst
        (Or.inl (ha_pos.trans hp.1).ne')).continuousWithinAt) hS_m))
      (hlow.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg
          (fun p (hp : p ∈ S) ↦ Real.rpow_nonneg (ha_pos.trans hp.1).le _) p)]; exact hp)
  have hex : ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun τ : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ p.1 ^ (-1 : ℝ)) (τ, ξ)) volume := by
    by_contra hnone; push Not at hnone
    exact (by simp : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ 0)
      (measure_mono_null (fun ξ hξ ↦ hnone ξ hξ) hdiv.swap.prod_right_ae)
  obtain ⟨ξ, hξ, hint⟩ := hex
  have hIoi : Integrable ((Set.Ioi a).indicator fun τ : ℝ ↦ τ ^ (-1 : ℝ)) volume :=
    hint.congr (.of_forall fun τ ↦ by
      by_cases hτ : τ ∈ Set.Ioi a
      · simp [S, Set.indicator_of_mem hτ, Set.indicator_of_mem (Set.mk_mem_prod hτ hξ)]
      · simp [S, Set.indicator_of_notMem hτ, Set.indicator_of_notMem (fun h : (τ, ξ) ∈ S ↦ hτ h.1)])
  exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl
    ((integrable_indicator_iff measurableSet_Ioi).1 hIoi)

end SchwartzAndDistr

/-! ### Continuous embedding into `C_b(ℝ, H^s(ℝ))` for `b > 1/2` -/

section TimeEmbedding

variable {γ : ℝ → ℝ} [HasPolyDispersion γ] {s b s' b' : ℝ}

private theorem one_add_sq_rpow_le_four_pi (s ξ : ℝ) :
    (1 + ξ ^ 2) ^ (s / 2) ≤ (4 * Real.pi) ^ |s| * (1 + |2 * Real.pi * ξ|) ^ s := by
  set A : ℝ := (1 + ξ ^ 2) ^ (1 / 2 : ℝ); set B : ℝ := 1 + |2 * Real.pi * ξ|
  have hA : 0 < A := (by positivity); have hB : 0 < B := (by positivity)
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hB_eq : B = 1 + 2 * Real.pi * |ξ| := by
    simp [B, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hAB : A ≤ B := by
    have hsq : 1 + ξ ^ 2 ≤ B ^ 2 :=
      (by nlinarith [sq_abs ξ, abs_nonneg ξ] : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2).trans
        (pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg ξ]) 2)
    exact (Real.rpow_le_rpow (by positivity) hsq (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num)
  have hBA : B ≤ 4 * Real.pi * A := by
    have hA2 : A ^ 2 = 1 + ξ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hB_eq]; nlinarith [hA, abs_nonneg ξ, sq_abs ξ, sq_nonneg (1 - |ξ|)]
  rw [show (1 + ξ ^ 2) ^ (s / 2) = A ^ s by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2)]; congr 1; ring]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact (Real.rpow_le_rpow hA.le hAB hs).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith) hs))
  · rw [abs_of_neg hs]
    have hle : (4 * Real.pi) ^ s * A ^ s ≤ B ^ s := by
      rw [← Real.mul_rpow (by positivity) hA.le]; exact Real.rpow_le_rpow_of_nonpos hB hBA hs.le
    have hmul := mul_le_mul_of_nonneg_left hle
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (-s))
    rwa [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi),
      neg_add_cancel, Real.rpow_zero, one_mul] at hmul

private theorem integrable_one_add_abs_two_pi_rpow {b : ℝ} (hb : 1 / 2 < b) :
    Integrable (fun τ : ℝ ↦ (1 + |2 * Real.pi * τ|) ^ (-2 * b)) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 * b))) volume :=
    integrable_one_add_norm (E := ℝ) (r := 2 * b) (by simpa using (by linarith : (1 : ℝ) < 2 * b))
  simpa only [Function.comp_apply, Real.norm_eq_abs, neg_mul] using
    h1.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
private theorem integral_one_add_abs_two_pi_rpow_pos {b : ℝ} (hb : 1 / 2 < b) :
    0 < ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b) :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (Continuous.rpow_const (continuous_const.add (continuous_abs.comp (continuous_const.mul
      continuous_id))) fun _ ↦ Or.inl (by positivity))
    (integrable_one_add_abs_two_pi_rpow hb) (fun _ ↦ by positivity) (by simp)

private theorem integrable_and_integral_branch_le {b : ℝ} (hb : 1 / 2 < b) (c : ℝ) :
    Integrable (fun τ : ℝ ↦ (1 + |2 * Real.pi * |τ| - c|) ^ (-2 * b)) volume ∧
      ∫ τ : ℝ, (1 + |2 * Real.pi * |τ| - c|) ^ (-2 * b) ≤
        2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpos : Integrable (fun τ : ℝ ↦ (1 + |2 * Real.pi * τ - c|) ^ (-2 * b)) volume :=
    ((integrable_one_add_abs_two_pi_rpow hb).comp_sub_right (c / (2 * Real.pi))).congr
      (.of_forall fun τ ↦ by dsimp only [Function.comp_apply]; congr 3; field_simp)
  have hneg : Integrable (fun τ : ℝ ↦ (1 + |2 * Real.pi * (-τ) - c|) ^ (-2 * b)) volume :=
    hpos.comp_neg
  have hpt (τ : ℝ) : (1 + |2 * Real.pi * |τ| - c|) ^ (-2 * b) ≤
      (1 + |2 * Real.pi * τ - c|) ^ (-2 * b) + (1 + |2 * Real.pi * (-τ) - c|) ^ (-2 * b) := by
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ]; exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_neg hτ]; exact le_add_of_nonneg_left (by positivity)
  have hint : Integrable (fun τ : ℝ ↦ (1 + |2 * Real.pi * |τ| - c|) ^ (-2 * b)) volume :=
    (hpos.add hneg).mono' ((continuous_const.add (continuous_abs.comp ((continuous_const.mul
      (continuous_abs.comp continuous_id)).sub continuous_const))).rpow_const
      fun x ↦ Or.inl (by change 1 + |2 * Real.pi * |x| - c| ≠ 0; positivity)).aestronglyMeasurable
      (.of_forall fun τ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt τ)
  have hint_pos : ∫ τ : ℝ, (1 + |2 * Real.pi * τ - c|) ^ (-2 * b) =
      ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b) := by
    rw [← integral_sub_right_eq_self (fun τ : ℝ ↦ (1 + |2 * Real.pi * τ|) ^ (-2 * b))
      (c / (2 * Real.pi))]
    exact integral_congr_ae (.of_forall fun τ ↦ by dsimp only; congr 3; field_simp)
  refine ⟨hint, (integral_mono hint (hpos.add hneg) hpt).trans_eq ?_⟩
  dsimp only [Pi.add_apply]
  rw [integral_add hpos hneg,
    integral_neg_eq_self (fun τ : ℝ ↦ (1 + |2 * Real.pi * τ - c|) ^ (-2 * b)), hint_pos]; ring

private def evalTimeConst (s b : ℝ) : ℝ :=
  (4 * Real.pi) ^ |s| * Real.sqrt (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b))
private theorem evalTimeConst_pos (s : ℝ) {b : ℝ} (hb : 1 / 2 < b) : 0 < evalTimeConst s b := by
  have := integral_one_add_abs_two_pi_rpow_pos hb; dsimp [evalTimeConst]; positivity
private def evalTimeFreq (t : ℝ) (u : BourgainSpace γ s b) (ξ : ℝ) : ℂ :=
  (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
    ∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * t * τ) * u.fourierFun (τ, ξ)

omit [HasPolyDispersion γ] in
private theorem integrable_fourierFun_slice_ae (hb : 1 / 2 < b) (u : BourgainSpace γ s b) :
    ∀ᵐ ξ : ℝ ∂volume,
      Integrable (fun τ : ℝ ↦ u.fourierFun (τ, ξ)) volume ∧
      (∫ τ : ℝ, ‖u.fourierFun (τ, ξ)‖) ^ 2 ≤
        (1 + |2 * Real.pi * ξ|) ^ (-2 * s) *
          (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b)) *
          ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2 := by
  have hsq : Integrable (fun p : ℝ × ℝ ↦ ‖u.toFreqL2 p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.toFreqL2)).1 (Lp.memLp u.toFreqL2)
  filter_upwards [hsq.swap.prod_right_ae,
    (Lp.aestronglyMeasurable u.toFreqL2).prodMk_right] with ξ hξ_sq hξ_meas
  have hmem_u : MemLp (fun τ : ℝ ↦ u.toFreqL2 (τ, ξ)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hξ_meas).2 hξ_sq
  obtain ⟨hbr_int, hbr_le⟩ := integrable_and_integral_branch_le hb (γ (2 * Real.pi * ξ))
  set w : ℝ → ℂ := fun τ ↦ (((1 + |2 * Real.pi * |τ| - γ (2 * Real.pi * ξ)|) ^ (-b) : ℝ) : ℂ)
  have hw_sq (τ : ℝ) : ‖w τ‖ ^ 2 = (1 + |2 * Real.pi * |τ| - γ (2 * Real.pi * ξ)|) ^ (-2 * b) := by
    simp only [w, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hmem_w : MemLp w 2 volume :=
    (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.comp ((continuous_const.add
      (continuous_abs.comp ((continuous_const.mul (continuous_abs.comp continuous_id)).sub
        continuous_const))).rpow_const fun x ↦
        Or.inl (by change 1 + |2 * Real.pi * |x| - γ (2 * Real.pi * ξ)| ≠ 0; positivity)))
      |>.aestronglyMeasurable)).2 (hbr_int.congr (.of_forall fun τ ↦ (hw_sq τ).symm))
  have hfac (τ : ℝ) : u.fourierFun (τ, ξ) =
      (((1 + |2 * Real.pi * ξ|) ^ (-s) : ℝ) : ℂ) * (w τ * u.toFreqL2 (τ, ξ)) := by
    rw [fourierFun_apply, ← Complex.ofReal_inv, bourgainWeight_inv, bourgainWeight_apply,
      Complex.ofReal_mul]; ring
  refine ⟨((hmem_w.integrable_mul hmem_u).const_mul _).congr (.of_forall fun τ ↦ (hfac τ).symm), ?_⟩
  have hnorm_eq : ∫ τ : ℝ, ‖u.fourierFun (τ, ξ)‖ =
      (1 + |2 * Real.pi * ξ|) ^ (-s) * ∫ τ : ℝ, ‖w τ‖ * ‖u.toFreqL2 (τ, ξ)‖ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun τ ↦ by
      dsimp only; rw [hfac τ, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (by simpa using hmem_w) (by simpa using hmem_u)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs; simp_rw [Real.rpow_two, hw_sq] at hcs
  have hcs_sq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_sq
  rw [hnorm_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show -s * ((2 : ℕ) : ℝ) = -2 * s by push_cast; ring,
    mul_assoc ((1 + |2 * Real.pi * ξ|) ^ (-2 * s))]
  exact mul_le_mul_of_nonneg_left
    (hcs_sq.trans (mul_le_mul_of_nonneg_right hbr_le (integral_nonneg fun _ ↦ sq_nonneg _)))
    (by positivity : (0 : ℝ) ≤ (1 + |2 * Real.pi * ξ|) ^ (-2 * s))

omit [HasPolyDispersion γ] in
private theorem norm_evalTimeFreq_sq_le (hb : 1 / 2 < b) (t : ℝ) (u : BourgainSpace γ s b)
    {ξ : ℝ} (hξ : (∫ τ : ℝ, ‖u.fourierFun (τ, ξ)‖) ^ 2 ≤
      (1 + |2 * Real.pi * ξ|) ^ (-2 * s) *
        (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b)) *
        ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2) :
    ‖evalTimeFreq t u ξ‖ ^ 2 ≤ evalTimeConst s b ^ 2 * ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2 := by
  have hnorm : ‖evalTimeFreq t u ξ‖ ≤ (1 + ξ ^ 2) ^ (s / 2) * ∫ τ : ℝ, ‖u.fourierFun (τ, ξ)‖ := by
    rw [evalTimeFreq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun τ ↦ norm_cexp_two_pi_I_mul t τ _))) (by positivity)
  have hcmp := pow_le_pow_left₀ (by positivity) (one_add_sq_rpow_le_four_pi s ξ) 2
  rw [mul_pow] at hcmp
  have hC2 : evalTimeConst s b ^ 2 =
      ((4 * Real.pi) ^ |s|) ^ 2 * (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b)) := by
    dsimp [evalTimeConst]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (integral_one_add_abs_two_pi_rpow_pos hb).le)]
  have hcancel : ((1 + |2 * Real.pi * ξ|) ^ s) ^ 2 * (1 + |2 * Real.pi * ξ|) ^ (-2 * s) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
      show s * ((2 : ℕ) : ℝ) + -2 * s = 0 by push_cast; ring, Real.rpow_zero]
  rw [hC2]
  calc ‖evalTimeFreq t u ξ‖ ^ 2
      ≤ ((1 + ξ ^ 2) ^ (s / 2)) ^ 2 * (∫ τ : ℝ, ‖u.fourierFun (τ, ξ)‖) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (((4 * Real.pi) ^ |s|) ^ 2 * ((1 + |2 * Real.pi * ξ|) ^ s) ^ 2) *
          ((1 + |2 * Real.pi * ξ|) ^ (-2 * s) * (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b)) *
            ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2) := mul_le_mul hcmp hξ (sq_nonneg _) (by positivity)
    _ = ((4 * Real.pi) ^ |s|) ^ 2 *
          (((1 + |2 * Real.pi * ξ|) ^ s) ^ 2 * (1 + |2 * Real.pi * ξ|) ^ (-2 * s)) *
          (2 * ∫ τ : ℝ, (1 + |2 * Real.pi * τ|) ^ (-2 * b)) *
          ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2 := by ring
    _ = _ := by rw [hcancel, mul_one, mul_assoc]

private theorem memLp_evalTimeFreq_and_bound (hb : 1 / 2 < b) (t : ℝ) (u : BourgainSpace γ s b) :
    MemLp (evalTimeFreq t u) 2 volume ∧
      (eLpNorm (evalTimeFreq t u) 2 volume).toReal ≤ evalTimeConst s b * ‖u‖ := by
  have hsq : Integrable (fun p : ℝ × ℝ ↦ ‖u.toFreqL2 p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.toFreqL2)).1 (Lp.memLp u.toFreqL2)
  have hmeas : AEStronglyMeasurable (evalTimeFreq t u) volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_pow 2)).rpow_const
      fun x ↦ Or.inl (by change 1 + x ^ 2 ≠ 0; positivity))).aestronglyMeasurable.mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable.mul
        (aestronglyMeasurable_fourierFun u)).prod_swap.integral_prod_right'
  have hae_le : ∀ᵐ ξ : ℝ ∂volume,
      ‖evalTimeFreq t u ξ‖ ^ 2 ≤ evalTimeConst s b ^ 2 * ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2 :=
    (integrable_fourierFun_slice_ae hb u).mono fun _ ⟨_, hξ⟩ ↦ norm_evalTimeFreq_sq_le hb t u hξ
  have hrhs_int := hsq.swap.integral_prod_left.const_mul (evalTimeConst s b ^ 2)
  have hmem : MemLp (evalTimeFreq t u) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmeas).2 (hrhs_int.mono' (hmeas.norm.pow 2)
      (hae_le.mono fun _ hξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ))
  refine ⟨hmem, ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ ‖u.toFreqL2 p‖ ^ 2
  have hfub : ∫ ξ : ℝ, ∫ τ : ℝ, f (τ, ξ) = ∫ p : ℝ × ℝ, f p := by
    rw [Measure.volume_eq_prod]
    exact (integral_prod_symm f (by simpa [f, Measure.volume_eq_prod] using hsq)).symm
  have hsq_le :
      (eLpNorm (evalTimeFreq t u) 2 volume).toReal ^ 2 ≤ (evalTimeConst s b * ‖u‖) ^ 2 := by
    rw [eLpNorm_two_toReal_sq hmem, mul_pow, norm_eq_norm_toFreqL2, Lp.norm_def,
      eLpNorm_two_toReal_sq (Lp.memLp u.toFreqL2)]
    exact (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hmeas).1 hmem) hrhs_int
      hae_le).trans_eq (by
        rw [integral_const_mul]; dsimp only [Function.comp_apply, Prod.swap_prod_mk]; rw [hfub])
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (evalTimeFreq t u) 2 volume),
    mul_nonneg (evalTimeConst_pos s hb).le (norm_nonneg u)]

private theorem eq_of_fourier_toLp_ae {x y : H^{s}(ℝ)}
    (h : (𝓕 x.toLp : Lp ℂ 2 volume) =ᵐ[volume] (𝓕 y.toLp : Lp ℂ 2 volume)) : x = y :=
  BesselPotentialSpace.injective_toLp ℝ ℂ s 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext h))
private def evalTimeAtAux (hb : 1 / 2 < b) (t : ℝ) (u : BourgainSpace γ s b) : H^{s}(ℝ) :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ s 2).symm (𝓕⁻ ((memLp_evalTimeFreq_and_bound hb t u).1.toLp _))
private theorem coeFn_fourier_evalTimeAtAux (hb : 1 / 2 < b) (t : ℝ) (u : BourgainSpace γ s b) :
    (𝓕 (evalTimeAtAux hb t u).toLp : Lp ℂ 2 volume) =ᵐ[volume] evalTimeFreq t u := by
  have heq : 𝓕 (evalTimeAtAux hb t u).toLp = (memLp_evalTimeFreq_and_bound hb t u).1.toLp _ := by
    rw [evalTimeAtAux, ← BesselPotentialSpace.toLpₗᵢ_apply,
      (BesselPotentialSpace.toLpₗᵢ ℝ ℂ s 2).apply_symm_apply,
      FourierTransform.fourier_fourierInv_eq]
  rw [heq]; exact (memLp_evalTimeFreq_and_bound hb t u).1.coeFn_toLp

/-- Time-slice evaluation `BourgainSpace γ s b →L[ℂ] H^{s}(ℝ)` at `t : ℝ` for `b > 1/2`. -/
def evalTimeAt (hb : 1 / 2 < b) (t : ℝ) : BourgainSpace γ s b →L[ℂ] H^{s}(ℝ) :=
  LinearMap.mkContinuous
    { toFun := evalTimeAtAux hb t
      map_add' := fun u v ↦ eq_of_fourier_toLp_ae (by
        rw [BesselPotentialSpace.toLp_add, FourierTransform.fourier_add]
        filter_upwards [coeFn_fourier_evalTimeAtAux hb t (u + v),
          Lp.coeFn_add (𝓕 (evalTimeAtAux hb t u).toLp) (𝓕 (evalTimeAtAux hb t v).toLp),
          coeFn_fourier_evalTimeAtAux hb t u, coeFn_fourier_evalTimeAtAux hb t v,
          integrable_fourierFun_slice_ae hb u, integrable_fourierFun_slice_ae hb v,
          ae_ae_prod_right (Lp.coeFn_add u.toFreqL2 v.toFreqL2)] with ξ h1 hadd hu hv ⟨hui, _⟩
            ⟨hvi, _⟩ huv
        rw [h1, hadd, Pi.add_apply, hu, hv, evalTimeFreq, evalTimeFreq, evalTimeFreq, ← mul_add]
        have hmi (w : BourgainSpace γ s b)
            (hw : Integrable (fun τ : ℝ ↦ w.fourierFun (τ, ξ)) volume) :
            Integrable (fun τ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t * τ) *
              w.fourierFun (τ, ξ)) volume :=
          hw.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
            (.of_forall fun τ ↦ (norm_cexp_two_pi_I_mul t τ _).le)
        congr 1; rw [← integral_add (hmi u hui) (hmi v hvi)]
        exact integral_congr_ae (huv.mono fun τ hτ ↦ by
          dsimp only; rw [fourierFun_apply, fourierFun_apply, fourierFun_apply, toFreqL2_add, hτ,
            Pi.add_apply]; ring))
      map_smul' := fun c u ↦ eq_of_fourier_toLp_ae (by
        rw [RingHom.id_apply, BesselPotentialSpace.toLp_smul, FourierTransform.fourier_smul]
        filter_upwards [coeFn_fourier_evalTimeAtAux hb t (c • u),
          Lp.coeFn_smul c (𝓕 (evalTimeAtAux hb t u).toLp), coeFn_fourier_evalTimeAtAux hb t u,
          ae_ae_prod_right (Lp.coeFn_smul c u.toFreqL2)] with ξ h1 hsm hu hcu
        rw [h1, hsm, Pi.smul_apply, hu, evalTimeFreq, evalTimeFreq, smul_eq_mul, mul_left_comm]
        congr 1; rw [← integral_const_mul]
        exact integral_congr_ae (hcu.mono fun τ hτ ↦ by
          dsimp only; rw [fourierFun_apply, fourierFun_apply, toFreqL2_smul, hτ, Pi.smul_apply,
            smul_eq_mul]; ring)) }
    (evalTimeConst s b) fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, evalTimeAtAux, LinearIsometryEquiv.norm_map,
        ← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq, Lp.norm_toLp]
      exact (memLp_evalTimeFreq_and_bound hb t u).2

/-- Exact a.e. Fourier-side formula for `(evalTimeAt hb t u).toLp`. -/
theorem coeFn_fourier_evalTimeAt_toLp (hb : 1 / 2 < b) (t : ℝ) (u : BourgainSpace γ s b) :
    (𝓕 (evalTimeAt hb t u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * t * τ) * u.fourierFun (τ, ξ) :=
  coeFn_fourier_evalTimeAtAux hb t u

/-- Uniform-in-time norm bound for `evalTimeAt` with constant independent of `t` and `γ`. -/
theorem exists_norm_evalTimeAt_le (hb : 1 / 2 < b) :
    ∃ C > 0, ∀ (t : ℝ) (u : BourgainSpace γ s b), ‖evalTimeAt hb t u‖ ≤ C * ‖u‖ :=
  ⟨evalTimeConst s b, evalTimeConst_pos s hb, fun t u ↦
    (evalTimeAt hb t).le_of_opNorm_le
      (LinearMap.mkContinuous_norm_le _ (evalTimeConst_pos s hb).le _) u⟩

/-- Time continuity of `t ↦ evalTimeAt hb t u` in `H^{s}(ℝ)` for `b > 1/2`. -/
theorem continuous_evalTimeAt (hb : 1 / 2 < b) (u : BourgainSpace γ s b) :
    Continuous (fun t : ℝ ↦ evalTimeAt hb t u) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.toFreqL2)).1
    (Lp.memLp u.toFreqL2)
  have htend_sq : Filter.Tendsto (fun t : ℝ ↦ ‖evalTimeAt hb t u - evalTimeAt hb t₀ u‖ ^ 2)
      (nhds t₀) (nhds 0) := by
    have heq (t : ℝ) : ‖evalTimeAt hb t u - evalTimeAt hb t₀ u‖ ^ 2 =
        ∫ ξ : ℝ, ‖evalTimeFreq t u ξ - evalTimeFreq t₀ u ξ‖ ^ 2 := by
      rw [← BesselPotentialSpace.norm_fourier_toLp_eq, BesselPotentialSpace.toLp_sub,
        show 𝓕 ((evalTimeAt hb t u).toLp - (evalTimeAt hb t₀ u).toLp) =
          𝓕 (evalTimeAt hb t u).toLp - 𝓕 (evalTimeAt hb t₀ u).toLp from
          (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _,
        Lp.norm_def, eLpNorm_two_toReal_sq (Lp.memLp _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (𝓕 (evalTimeAt hb t u).toLp) (𝓕 (evalTimeAt hb t₀ u).toLp),
        coeFn_fourier_evalTimeAt_toLp hb t u,
        coeFn_fourier_evalTimeAt_toLp hb t₀ u] with ξ hsub ht ht0
      rw [hsub, Pi.sub_apply, ht, ht0]; rfl
    simp_rw [heq]; rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ ↦ 4 * evalTimeConst s b ^ 2 * ∫ τ : ℝ, ‖u.toFreqL2 (τ, ξ)‖ ^ 2)
      (.of_forall fun t ↦ ((memLp_evalTimeFreq_and_bound hb t u).1.sub
        (memLp_evalTimeFreq_and_bound hb t₀ u).1).aestronglyMeasurable.norm.pow 2)
      (.of_forall fun t ↦ (integrable_fourierFun_slice_ae hb u).mono fun ξ ⟨_, hξ⟩ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_sub_le (evalTimeFreq t u ξ) (evalTimeFreq t₀ u ξ),
          norm_evalTimeFreq_sq_le hb t u hξ, norm_evalTimeFreq_sq_le hb t₀ u hξ,
          sq_nonneg (‖evalTimeFreq t u ξ‖ - ‖evalTimeFreq t₀ u ξ‖),
          norm_nonneg (evalTimeFreq t u ξ - evalTimeFreq t₀ u ξ),
          norm_nonneg (evalTimeFreq t u ξ), norm_nonneg (evalTimeFreq t₀ u ξ)])
      (hsq.swap.integral_prod_left.const_mul _) ?_
    filter_upwards [integrable_fourierFun_slice_ae hb u] with ξ ⟨hξ_int, _⟩
    have hinner : Filter.Tendsto (fun t : ℝ ↦ ∫ τ : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * t * τ) * u.fourierFun (τ, ξ)) (nhds t₀)
        (nhds (∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * t₀ * τ) * u.fourierFun (τ, ξ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖u.fourierFun (τ, ξ)‖)
        (.of_forall fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).aestronglyMeasurable.mul hξ_int.aestronglyMeasurable)
        (.of_forall fun t ↦ .of_forall fun τ ↦ (norm_cexp_two_pi_I_mul t τ _).le) hξ_int.norm
        (.of_forall fun τ ↦ ((Complex.continuous_exp.comp ((continuous_const.mul
          Complex.continuous_ofReal).mul continuous_const)).mul continuous_const).continuousAt)
    have hsub := ((hinner.const_mul (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ)).sub_const
      (evalTimeFreq t₀ u ξ)).norm.pow 2
    rw [show ‖(((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * t₀ * τ) * u.fourierFun (τ, ξ)) -
        evalTimeFreq t₀ u ξ‖ ^ 2 = 0 by simp [evalTimeFreq]] at hsub
    exact hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Continuous embedding `BourgainSpace γ s b →L[ℂ] C_b(ℝ, H^{s}(ℝ))` for `b > 1/2`. -/
def evalTimeCLM (hb : 1 / 2 < b) :
    BourgainSpace γ s b →L[ℂ] BoundedContinuousFunction ℝ H^{s}(ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun t ↦ evalTimeAt hb t u, continuous_evalTimeAt hb u⟩
        (2 * (evalTimeConst s b * ‖u‖)) fun t₁ t₂ ↦ by
          have hb_le (t : ℝ) : ‖evalTimeAt hb t u‖ ≤ evalTimeConst s b * ‖u‖ :=
            (evalTimeAt hb t).le_of_opNorm_le
              (LinearMap.mkContinuous_norm_le _ (evalTimeConst_pos s hb).le _) u
          change dist (evalTimeAt hb t₁ u) (evalTimeAt hb t₂ u) ≤ _
          rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hb_le t₁, hb_le t₂])
      map_add' := fun u v ↦ BoundedContinuousFunction.ext fun t ↦ map_add (evalTimeAt hb t) u v
      map_smul' := fun c u ↦ BoundedContinuousFunction.ext fun t ↦
        map_smul (evalTimeAt hb t) c u }
    (evalTimeConst s b) fun u ↦
      (BoundedContinuousFunction.norm_le (mul_nonneg (evalTimeConst_pos s hb).le (norm_nonneg u))).2
        fun t ↦ (evalTimeAt hb t).le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ (evalTimeConst_pos s hb).le _) u

@[simp] theorem evalTimeCLM_apply (hb : 1 / 2 < b) (u : BourgainSpace γ s b) (t : ℝ) :
    evalTimeCLM hb u t = evalTimeAt hb t u := by rfl

private theorem norm_cexp_neg_two_pi_I_mul (a : ℝ) (z : ℂ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * a) * z‖ = ‖z‖ := by
  rw [norm_mul, show -2 * Real.pi * Complex.I * (a : ℂ) = ((-2 * Real.pi * a : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem fourier_sliceRightCLM (φ : 𝓢(ℝ × ℝ, ℂ)) (t ξ : ℝ) :
    𝓕 (SchwartzMap.sliceRightCLM ℂ t φ) ξ =
      ∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * t * τ) * 𝓕 φ (τ, ξ) := by
  set f : ℝ → ℂ := fun r ↦ 𝓕 (SchwartzMap.sliceRightCLM ℂ r φ) ξ
  have hf_eq (r : ℝ) :
      f r = ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) * φ (r, x) := by
    simp only [f, SchwartzMap.fourier_coe, Real.fourier_eq', SchwartzMap.sliceRightCLM_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; congr 2; push_cast; ring)
  have hdec (ψ : 𝓢(ℝ × ℝ, ℂ)) : ∃ C ≥ 0, ∀ (a b : ℝ),
      ‖ψ (a, b)‖ ≤ C * (1 + |a|) ^ (-2 : ℝ) ∧ ‖ψ (a, b)‖ ≤ C * (1 + |b|) ^ (-2 : ℝ) := by
    set S := (Finset.Iic (2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
    refine ⟨4 * S, by positivity, fun a b ↦ ?_⟩
    have h0 : (1 + ‖(a, b)‖) ^ 2 * ‖ψ (a, b)‖ ≤ 4 * S := by
      simpa only [norm_iteratedFDeriv_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) le_rfl le_rfl (a, b)
    have hstep {z : ℝ} (hz : |z| ≤ ‖(a, b)‖) : ‖ψ (a, b)‖ ≤ 4 * S * (1 + |z|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)).trans h0
    exact ⟨hstep (by simp [Real.norm_eq_abs]), hstep (by simp [Real.norm_eq_abs])⟩
  have hdom_int : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) volume := by
    simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (r := 2) (by norm_num)
  have hf_cont : Continuous f := by
    obtain ⟨C, _, hC⟩ := hdec φ
    rw [show f = fun r ↦ ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x * ξ)) * φ (r, x) from
      funext hf_eq]
    exact continuous_of_dominated
      (fun r ↦ (Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))).aestronglyMeasurable
        |>.mul (φ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun r ↦ .of_forall fun x ↦ by
        rw [← Complex.ofReal_mul, norm_cexp_neg_two_pi_I_mul]; exact (hC r x).2)
      (hdom_int.const_mul C) (.of_forall fun x ↦ continuous_const.mul
        (φ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hf_int : Integrable f volume :=
    φ.integrable.norm.integral_prod_left.mono' hf_cont.aestronglyMeasurable (.of_forall fun r ↦ by
      rw [hf_eq r]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← Complex.ofReal_mul, norm_cexp_neg_two_pi_I_mul])))
  have hFf (τ : ℝ) : 𝓕 f τ = 𝓕 φ (τ, ξ) := by
    rw [Real.fourier_eq', fourier_schwartzProd_apply]
    have hprod_int : Integrable (fun q : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (q.1 * τ + q.2 * ξ)) * φ q) volume :=
      φ.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
        (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))).mul
        φ.continuous).aestronglyMeasurable (.of_forall fun q ↦ by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
            norm_cexp_neg_two_pi_I_mul])
    rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hprod_int)]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only; rw [hf_eq r, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; simp [RCLike.inner_apply]; ring)
  have hFf_int : Integrable (𝓕 f) volume := by
    obtain ⟨C, _, hC⟩ := hdec (𝓕 φ)
    rw [show 𝓕 f = fun τ ↦ 𝓕 φ (τ, ξ) from funext hFf]
    exact (hdom_int.const_mul C).mono'
      ((𝓕 φ).continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (.of_forall fun τ ↦ (hC τ ξ).1)
  change f t = _
  rw [← congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t, Real.fourierInv_eq']
  exact integral_congr_ae (.of_forall fun τ ↦ by
    dsimp only; rw [hFf τ, smul_eq_mul]; congr 2; simp [RCLike.inner_apply]; ring)

@[simp] theorem evalTimeAt_ofSchwartz (hb : 1 / 2 < b) (t : ℝ) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    evalTimeAt hb t (ofSchwartz (γ := γ) (s := s) (b := b) φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.sliceRightCLM ℂ t φ) :=
  eq_of_fourier_toLp_ae (by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    filter_upwards [coeFn_fourier_evalTimeAt_toLp (γ := γ) hb t
        (ofSchwartz (γ := γ) (s := s) (b := b) φ),
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 (SchwartzMap.sliceRightCLM ℂ t φ))).coeFn_toLp 2 volume,
      ae_ae_prod_right (fourierFun_ofSchwartz_ae (γ := γ) (s := s) (b := b) φ)] with ξ h1 h2 hφ
    rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul, Real.norm_eq_abs,
      sq_abs, fourier_sliceRightCLM φ t ξ]
    congr 1; exact integral_congr_ae (hφ.mono fun τ hτ ↦ by dsimp only; rw [hτ]))

theorem evalTimeAt_inclusion (hs : s ≤ s') (hb : b ≤ b') (hb₀ : 1 / 2 < b) (t : ℝ)
    (u : BourgainSpace γ s' b') :
    BesselPotentialSpace.inclusion hs (evalTimeAt (hb₀.trans_le hb) t u) =
      evalTimeAt hb₀ t (inclusion hs hb u) :=
  congrFun ((denseRange_ofSchwartz (γ := γ) (s := s') (b := b')).equalizer
    ((BesselPotentialSpace.inclusion hs).comp (evalTimeAt (hb₀.trans_le hb) t)).continuous
    ((evalTimeAt hb₀ t).comp (inclusion hs hb)).continuous (funext fun φ ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, evalTimeAt_ofSchwartz,
        inclusion_ofSchwartz]
      exact BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_inclusion, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM]))) u

end TimeEmbedding

/-! ### Localized restriction space `BourgainSpaceRestrict` and time-shift isometry -/

section RestrictAndShift

variable {γ : ℝ → ℝ} [HasPolyDispersion γ] {s b : ℝ}

/-- Closed subspace of `BourgainSpace γ s b` of elements whose time trace vanishes on `[0, T]`. -/
def restrictKernel (hb : 1 / 2 < b) (T : ℝ) : Submodule ℂ (BourgainSpace γ s b) where
  carrier := { u | ∀ t ∈ Set.Icc 0 T, evalTimeAt hb t u = 0 }
  add_mem' hu hv t ht := by rw [map_add, hu t ht, hv t ht, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hu t ht := by rw [map_smul, hu t ht, smul_zero]
@[simp] theorem mem_restrictKernel_iff (hb : 1 / 2 < b) (T : ℝ) (u : BourgainSpace γ s b) :
    u ∈ restrictKernel (γ := γ) (s := s) (b := b) hb T ↔
      ∀ t ∈ Set.Icc 0 T, evalTimeAt hb t u = 0 := Iff.rfl
theorem isClosed_restrictKernel (hb : 1 / 2 < b) (T : ℝ) :
    IsClosed (restrictKernel (γ := γ) (s := s) (b := b) hb T : Set (BourgainSpace γ s b)) := by
  rw [show (restrictKernel (γ := γ) (s := s) (b := b) hb T : Set (BourgainSpace γ s b)) =
      ⋂ t ∈ Set.Icc 0 T, (evalTimeAt hb t) ⁻¹' {0} by ext u; simp [mem_restrictKernel_iff]]
  exact isClosed_biInter fun t _ ↦ isClosed_singleton.preimage (evalTimeAt hb t).continuous

end RestrictAndShift

section TimeShift

variable {γ : ℝ → ℝ} {s b : ℝ}

private theorem memLp_timeShift_mul (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t₀ * p.1) * f p) 2 volume :=
  (Lp.memLp f).of_le ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (.of_forall fun p ↦ (norm_cexp_two_pi_I_mul t₀ p.1 _).le)
private def timeShiftLp (t₀ : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  mulLp (fun p ↦ Complex.exp (2 * Real.pi * Complex.I * t₀ * p.1)) (memLp_timeShift_mul t₀)
private theorem timeShiftLp_comp (t₁ t₂ : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    timeShiftLp t₁ (timeShiftLp t₂ f) = timeShiftLp (t₁ + t₂) f := Lp.ext (by
  filter_upwards [(memLp_timeShift_mul t₁ (timeShiftLp t₂ f)).coeFn_toLp,
    (memLp_timeShift_mul t₂ f).coeFn_toLp, (memLp_timeShift_mul (t₁ + t₂) f).coeFn_toLp]
    with p h1 h2 h12
  change (memLp_timeShift_mul t₁ _).toLp _ p = (memLp_timeShift_mul (t₁ + t₂) f).toLp _ p
  rw [h1, h12]; change Complex.exp _ * (memLp_timeShift_mul t₂ f).toLp _ p = _
  rw [h2, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
private theorem timeShiftLp_zero (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    timeShiftLp 0 f = f := Lp.ext (by
  filter_upwards [(memLp_timeShift_mul 0 f).coeFn_toLp] with p hp
  change (memLp_timeShift_mul 0 f).toLp _ p = f p; rw [hp]; simp)

/-- Isometric time-translation operator `BourgainSpace γ s b ≃ₗᵢ[ℂ] BourgainSpace γ s b`. -/
def timeShiftₗᵢ (t₀ : ℝ) : BourgainSpace γ s b ≃ₗᵢ[ℂ] BourgainSpace γ s b where
  toFun u := ⟨timeShiftLp t₀ u.toFreqL2⟩
  invFun u := ⟨timeShiftLp (-t₀) u.toFreqL2⟩
  left_inv u := BourgainSpace.ext (by
    dsimp only; rw [timeShiftLp_comp, neg_add_cancel, timeShiftLp_zero])
  right_inv u := BourgainSpace.ext (by
    dsimp only; rw [timeShiftLp_comp, add_neg_cancel, timeShiftLp_zero])
  map_add' u v := BourgainSpace.ext ((timeShiftLp t₀).map_add u.toFreqL2 v.toFreqL2)
  map_smul' c u := BourgainSpace.ext ((timeShiftLp t₀).map_smul c u.toFreqL2)
  norm_map' u := by
    rw [norm_eq_norm_toFreqL2, norm_eq_norm_toFreqL2]
    change ‖(memLp_timeShift_mul t₀ u.toFreqL2).toLp _‖ = ‖u.toFreqL2‖
    have hpt : ∀ᵐ p : ℝ × ℝ ∂volume,
        ‖(memLp_timeShift_mul t₀ u.toFreqL2).toLp _ p‖ = ‖u.toFreqL2 p‖ :=
      (memLp_timeShift_mul t₀ u.toFreqL2).coeFn_toLp.mono fun p hp ↦ by
        rw [hp, norm_cexp_two_pi_I_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hpt.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hpt.mono fun _ h ↦ h.symm.le))
theorem coeFn_toFreqL2_timeShiftₗᵢ (t₀ : ℝ) (u : BourgainSpace γ s b) :
    (timeShiftₗᵢ t₀ u).toFreqL2 =ᵐ[volume]
      fun p : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t₀ * p.1) * u.toFreqL2 p :=
  (memLp_timeShift_mul t₀ u.toFreqL2).coeFn_toLp
@[simp] theorem timeShiftₗᵢ_zero (u : BourgainSpace γ s b) : timeShiftₗᵢ 0 u = u :=
  BourgainSpace.ext (timeShiftLp_zero u.toFreqL2)
@[simp] theorem timeShiftₗᵢ_add (t₁ t₂ : ℝ) (u : BourgainSpace γ s b) :
    timeShiftₗᵢ (t₁ + t₂) u = timeShiftₗᵢ t₁ (timeShiftₗᵢ t₂ u) :=
  BourgainSpace.ext (timeShiftLp_comp t₁ t₂ u.toFreqL2).symm
@[simp] theorem evalTimeAt_timeShiftₗᵢ [HasPolyDispersion γ] (hb : 1 / 2 < b) (t t₀ : ℝ)
    (u : BourgainSpace γ s b) :
    evalTimeAt hb t (timeShiftₗᵢ t₀ u) = evalTimeAt hb (t + t₀) u :=
  eq_of_fourier_toLp_ae (by
    filter_upwards [coeFn_fourier_evalTimeAt_toLp hb t (timeShiftₗᵢ t₀ u),
      coeFn_fourier_evalTimeAt_toLp hb (t + t₀) u,
      ae_ae_prod_right (coeFn_toFreqL2_timeShiftₗᵢ t₀ u)] with ξ h1 h2 hsh
    rw [h1, h2]; congr 1
    refine integral_congr_ae (hsh.mono fun τ hτ ↦ ?_)
    dsimp only; rw [fourierFun_apply, fourierFun_apply, hτ]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * t * τ) *
        Complex.exp (2 * Real.pi * Complex.I * t₀ * τ) =
        Complex.exp (2 * Real.pi * Complex.I * ((t + t₀ : ℝ) : ℂ) * τ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring)

end TimeShift
end BourgainSpace

/-- Localized restriction space `X_{s, b}^T = BourgainSpace γ s b ⧸ restrictKernel hb T`. -/
abbrev BourgainSpaceRestrict (γ : ℝ → ℝ) [HasPolyDispersion γ] (s b T : ℝ) (hb : 1 / 2 < b) :
    Type :=
  BourgainSpace γ s b ⧸ BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T

namespace BourgainSpaceRestrict

variable {γ : ℝ → ℝ} [HasPolyDispersion γ] {s b T : ℝ} {hb : 1 / 2 < b}

instance instNormedAddCommGroup : NormedAddCommGroup (BourgainSpaceRestrict γ s b T hb) :=
  @Submodule.Quotient.normedAddCommGroup _ _ _ _ _ _ (BourgainSpace.isClosed_restrictKernel hb T)

/-- Infimum characterization of the restriction norm on `BourgainSpaceRestrict γ s b T hb`. -/
theorem norm_mkQ_eq_sInf (u : BourgainSpace γ s b) :
    ‖((BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T).mkQ u :
        BourgainSpaceRestrict γ s b T hb)‖ =
      sInf (norm '' { w : BourgainSpace γ s b | ∀ t ∈ Set.Icc 0 T,
        BourgainSpace.evalTimeAt hb t w = BourgainSpace.evalTimeAt hb t u }) := by
  have hq := quotient_norm_mk_eq
    (BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T).toAddSubgroup u
  change ‖QuotientAddGroup.mk'
    (BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T).toAddSubgroup u‖ = _
  rw [hq]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_toAddSubgroup,
    BourgainSpace.mem_restrictKernel_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨u + k, fun t ht ↦ by rw [map_add, hk t ht, add_zero], h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨w - u, fun t ht ↦ by rw [map_sub, hw t ht, sub_self], by simpa using h⟩⟩

/-- Injective continuous embedding `BourgainSpaceRestrict γ s b T hb →L[ℂ] C([0, T], H^s)`. -/
def toContinuousMapCLM (hb : 1 / 2 < b) (T : ℝ) :
    BourgainSpaceRestrict γ s b T hb →L[ℂ] C(Set.Icc (0 : ℝ) T, H^{s}(ℝ)) :=
  let L : BourgainSpace γ s b →ₗ[ℂ] C(Set.Icc (0 : ℝ) T, H^{s}(ℝ)) :=
    { toFun := fun u ↦ ⟨fun t ↦ BourgainSpace.evalTimeAt hb t.1 u,
        (BourgainSpace.continuous_evalTimeAt hb u).comp continuous_subtype_val⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun t ↦ map_add (BourgainSpace.evalTimeAt hb t.1) u v
      map_smul' := fun c u ↦ ContinuousMap.ext fun t ↦
        map_smul (BourgainSpace.evalTimeAt hb t.1) c u }
  have hker : BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T ≤ LinearMap.ker L :=
    fun u hu ↦ ContinuousMap.ext fun t ↦ hu t.1 t.2
  LinearMap.mkContinuous
    (Submodule.liftQ (BourgainSpace.restrictKernel (γ := γ) (s := s) (b := b) hb T) L hker)
    (BourgainSpace.evalTimeConst s b) fun q ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      have hC := BourgainSpace.evalTimeConst_pos s hb
      obtain ⟨u, rfl, hu⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hC)
      have hle : ‖L u‖ ≤ BourgainSpace.evalTimeConst s b * ‖u‖ :=
        (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg u))).2 fun t ↦
          (BourgainSpace.evalTimeAt hb t.1).le_of_opNorm_le
            (LinearMap.mkContinuous_norm_le _ hC.le _) u
      calc ‖Submodule.liftQ _ L hker (Submodule.Quotient.mk u)‖ = ‖L u‖ := rfl
        _ ≤ BourgainSpace.evalTimeConst s b * ‖u‖ := hle
        _ ≤ BourgainSpace.evalTimeConst s b * (‖(Submodule.Quotient.mk u :
              BourgainSpaceRestrict γ s b T hb)‖ + ε / BourgainSpace.evalTimeConst s b) :=
            mul_le_mul_of_nonneg_left hu.le hC.le
        _ = _ := by field_simp
@[simp] theorem toContinuousMapCLM_mkQ (hb : 1 / 2 < b) (T : ℝ) (u : BourgainSpace γ s b)
    (t : Set.Icc (0 : ℝ) T) :
    toContinuousMapCLM (γ := γ) (s := s) (b := b) hb T
      (Submodule.Quotient.mk u : BourgainSpaceRestrict γ s b T hb) t =
      BourgainSpace.evalTimeAt hb t.1 u := by rfl

/-- The continuous trace map `BourgainSpaceRestrict.toContinuousMapCLM` is injective. -/
theorem toContinuousMapCLM_injective (hb : 1 / 2 < b) (T : ℝ) :
    Function.Injective (toContinuousMapCLM (γ := γ) (s := s) (b := b) hb T) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]; intro t ht
  have h0 : toContinuousMapCLM (γ := γ) (s := s) (b := b) hb T
      (Submodule.Quotient.mk u : BourgainSpaceRestrict γ s b T hb) ⟨t, ht⟩ = 0 :=
    by simpa using DFunLike.congr_fun hq ⟨t, ht⟩
  exact (toContinuousMapCLM_mkQ hb T u ⟨t, ht⟩).symm.trans h0

end BourgainSpaceRestrict
end MeasureTheory
