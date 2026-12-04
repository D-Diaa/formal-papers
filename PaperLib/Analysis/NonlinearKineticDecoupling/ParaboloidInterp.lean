module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidMajorant
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Complex `(ℓ², L^p)` Interpolation for Paraboloid Decoupling

This module proves complex Riesz–Thorin interpolation for the `(ℓ², L^p)` paraboloid decoupling
constant between `p₀ = 2` and any finite `p₁ ≥ 2`.

## Proof architecture

1. **Young's `L¹ * L^p → L^p` convolution inequality** (`eLpNorm_conv_le`, `memLp_conv`) for
   continuous kernels on `ℝ^{d+1}`, proved in ~30 lines from `lintegral_mul_rpow_le` and Tonelli.
2. **Rescaled cap reproducing kernels** (`capReproKernel hN k`): for each `k : Fin d → Fin N`,
   `ψ_k = N^{-(d+2)} • parabolicPullback c_k (N⁻¹) (unitReproKernel d)` satisfies
   `𝓕 ψ_k = 1` on `paraboloidCap d N k`, `supp (𝓕 ψ_k) ⊆ paraboloidCapTol d N a_d b_d k`, and
   `∫⁻ ‖ψ_k‖ₑ = ∫⁻ ‖unitReproKernel d‖ₑ` independently of `k` and `N`.
3. **Mixed-norm `(ℓ², L^p) → L^p` complex interpolation** for `T(u) = ∑ k, u k ⋆ ψ_k` on
   finite tuples of simple functions, using Hadamard's three-lines theorem
   (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`) and `TauCeti`'s
   simple-function `L^p` duality (`MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top`).
4. **Density and reproducing identity**: passing from simple functions to arbitrary
   `f_k ∈ fourierSupportedIn (paraboloidCap d N k)` via `f_k =ᵐ f_k ⋆ ψ_k` yields
   `hasLpDecoupling_paraboloidCap_interp_of_theta` and `hasLpDecoupling_paraboloidCap_interp`.

## Main declarations

* `MeasureTheory.eLpNorm_conv_le`, `MeasureTheory.memLp_conv`.
* `MeasureTheory.capReproKernel`, `MeasureTheory.interpDecouplingConst`.
* `MeasureTheory.hasLpDecoupling_paraboloidCap_interp_of_theta`,
  `MeasureTheory.hasLpDecoupling_paraboloidCap_interp`.
-/

open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace Convolution
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Young's `L¹ * L^p → L^p` convolution inequality -/

section ConvolutionYoung

variable {d : ℕ}

/-- Convolution with a continuous kernel preserves strong measurability on `ℝ^{d + 1}`. -/
lemma stronglyMeasurable_conv {g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hg : AEStronglyMeasurable g volume) (hψ : Continuous ψ) :
    StronglyMeasurable (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) := by
  let g' := hg.mk g
  have hEq : (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) = fun x ↦ ∫ y, g' y * ψ (x - y) := by
    ext x
    rw [convolution_def]
    refine integral_congr_ae (hg.ae_eq_mk.mono fun y hy ↦ ?_)
    simp [g', hy]
  rw [hEq]
  have hjoint : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦
        g' p.2 * ψ (p.1 - p.2)) :=
    (hg.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
      (hψ.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  exact hjoint.integral_prod_right'

/-- **Young's `L¹ * L^p → L^p` convolution inequality** (`1 ≤ p < ∞`) for continuous kernels. -/
theorem eLpNorm_conv_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hg : AEStronglyMeasurable g volume) (hψ : Continuous ψ) :
    eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) p volume ≤
      (∫⁻ y, ‖ψ y‖ₑ) * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hptop hp1
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 ≤ r - 1 := by linarith
  set W : ℝ≥0∞ := ∫⁻ u, ‖ψ u‖ₑ
  let g' := hg.mk g
  have hmeas_ψ : Measurable (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖ψ u‖ₑ) :=
    hψ.eNorm.measurable
  have hpt : ∀ x, ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ^ r ≤
      W ^ (r - 1) * ∫⁻ y, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ := by
    intro x
    have h1 : ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ≤ ∫⁻ y, ‖g' y‖ₑ * ‖ψ (x - y)‖ₑ := by
      rw [convolution_def]
      calc ‖∫ y, (ContinuousLinearMap.mul ℂ ℂ) (g y) (ψ (x - y))‖ₑ
          ≤ ∫⁻ y, ‖g y * ψ (x - y)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm (f := fun y ↦ g y * ψ (x - y))
        _ = ∫⁻ y, ‖g' y‖ₑ * ‖ψ (x - y)‖ₑ :=
            lintegral_congr_ae (hg.ae_eq_mk.mono fun y hy ↦ by
              dsimp only [g']; rw [hy, eNorm_mul])
    have hhold := lintegral_mul_rpow_le (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) hr1
      (f := fun y ↦ ‖g' y‖ₑ) (w := fun y ↦ ‖ψ (x - y)‖ₑ)
      hg.stronglyMeasurable_mk.eNorm.aemeasurable
      (hmeas_ψ.comp (measurable_const.sub measurable_id)).aemeasurable
    have hw_eq : ∫⁻ y, ‖ψ (x - y)‖ₑ = W :=
      lintegral_sub_left_eq_self (fun u ↦ ‖ψ u‖ₑ) x
    calc ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ^ r
        ≤ (∫⁻ y, ‖g' y‖ₑ * ‖ψ (x - y)‖ₑ) ^ r := ENNReal.rpow_le_rpow h1 hr0.le
      _ ≤ (∫⁻ y, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ) * (∫⁻ y, ‖ψ (x - y)‖ₑ) ^ (r - 1) := hhold
      _ = W ^ (r - 1) * ∫⁻ y, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ := by rw [hw_eq, mul_comm]
  have hjoint : Measurable (fun p : EuclideanSpace ℝ (Fin (d + 1)) ×
      EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖g' p.2‖ₑ ^ r * ‖ψ (p.1 - p.2)‖ₑ) :=
    ((hg.stronglyMeasurable_mk.eNorm.pow_const r).comp measurable_snd).mul
      (hmeas_ψ.comp (measurable_fst.sub measurable_snd))
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
    (f := fun x y ↦ ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ) hjoint.aemeasurable
  have hW_int : ∫⁻ x, ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ^ r ≤
      W ^ r * ∫⁻ y, ‖g y‖ₑ ^ r := by
    rcases eq_or_ne W ∞ with hWtop | hWne
    · by_cases hg0 : ∫⁻ y, ‖g y‖ₑ ^ r = 0
      · have hae : g =ᵐ[volume] 0 := by
          have h1 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
              ‖g y‖ₑ ^ r = 0 :=
            (lintegral_eq_zero_iff' (hg.eNorm.pow_const r)).1 hg0
          filter_upwards [h1] with y hy
          have h2 : ‖g y‖ₑ = 0 := by
            by_contra hne
            exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hne) hr0.le).ne' hy
          exact eNorm_eq_zero.1 h2
        have hconv0 : ∀ x, (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x = 0 := fun x ↦ by
          rw [convolution_def]
          exact integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [hy])
        simp [hconv0, ENNReal.zero_rpow_of_pos hr0]
      · rw [hWtop, ENNReal.top_rpow_of_pos hr0, ENNReal.top_mul hg0]
        exact le_top
    · have hWpow : W ^ (r - 1) * W = W ^ r := by
        have hadd := ENNReal.rpow_add_of_nonneg (x := W) (r - 1) 1 hrm1 zero_le_one
        rw [sub_add_cancel, ENNReal.rpow_one] at hadd
        exact hadd.symm
      calc ∫⁻ x, ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ^ r
          ≤ ∫⁻ x, W ^ (r - 1) * ∫⁻ y, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ := lintegral_mono hpt
        _ = W ^ (r - 1) * ∫⁻ x, ∫⁻ y, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hrm1 hWne)
        _ = W ^ (r - 1) * ∫⁻ y, ∫⁻ x, ‖g' y‖ₑ ^ r * ‖ψ (x - y)‖ₑ := by rw [hswap]
        _ = W ^ (r - 1) * ∫⁻ y, ‖g' y‖ₑ ^ r * W := by
            congr 1
            refine lintegral_congr fun y ↦ ?_
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le eNorm_ne_top),
              lintegral_sub_right_eq_self (fun u ↦ ‖ψ u‖ₑ) y]
        _ = W ^ (r - 1) * (W * ∫⁻ y, ‖g' y‖ₑ ^ r) := by
            congr 1
            rw [← lintegral_const_mul' _ _ hWne]
            exact lintegral_congr fun y ↦ mul_comm _ _
        _ = (W ^ (r - 1) * W) * ∫⁻ y, ‖g' y‖ₑ ^ r := by ring
        _ = W ^ r * ∫⁻ y, ‖g y‖ₑ ^ r := by
            rw [hWpow]
            congr 1
            exact lintegral_congr_ae (hg.ae_eq_mk.symm.mono fun y hy ↦ by
              dsimp only [g']; rw [hy])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (stronglyMeasurable_conv hg hψ).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg]
  calc (∫⁻ x, ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) x‖ₑ ^ r) ^ (1 / r)
      ≤ (W ^ r * ∫⁻ y, ‖g y‖ₑ ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hW_int (one_div_nonneg.2 hr0.le)
    _ = W ^ (r * (1 / r)) * (∫⁻ y, ‖g y‖ₑ ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr0.le), ← ENNReal.rpow_mul]
    _ = W * (∫⁻ y, ‖g y‖ₑ ^ r) ^ (1 / r) := by
        rw [mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- Convolution with an integrable continuous kernel maps `L^p` into `L^p` (`1 ≤ p < ∞`). -/
lemma memLp_conv {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    {g ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hg : MemLp g p volume) (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ volume) :
    MemLp (g ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) p volume :=
  (eLpNorm_conv_le hp1 hptop hg.aestronglyMeasurable hψ_cont).trans_lt
    (ENNReal.mul_lt_top hψ_int.2 hg.eLpNorm_lt_top)

/-- Pointwise linearity of convolution against a bounded continuous kernel on `L¹` functions. -/
lemma conv_add_of_integrable {f₁ f₂ ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hψ_cont : Continuous ψ) (hψ_bdd : BddAbove (Set.range fun x ↦ ‖ψ x‖)) :
    (f₁ + f₂) ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ =
      f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ + f₂ ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ := by
  obtain ⟨M, hM⟩ := hψ_bdd
  have hMle : ∀ z, ‖ψ z‖ ≤ M := fun z ↦ hM ⟨z, rfl⟩
  have hint : ∀ (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))),
      Integrable f volume → Integrable (fun y ↦ f y * ψ (x - y)) volume := fun f x hf ↦ by
    refine Integrable.mono' (hf.norm.const_mul (max M 0))
      (hf.aestronglyMeasurable.mul
        (hψ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hMle (x - y)).trans (le_max_left M 0)) (norm_nonneg _)
  ext x
  simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.mul_apply', add_mul]
  exact integral_add (hint f₁ x hf₁) (hint f₂ x hf₂)

/-- Pointwise complex scalar homogeneity in the left factor of convolution on `ℝ^{d + 1}`. -/
lemma conv_smul_of_integrable {f ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (c : ℂ) :
    (c • f) ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ =
      c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) := by
  ext x
  simp only [Pi.smul_apply, convolution_def, ContinuousLinearMap.mul_apply', smul_eq_mul,
    mul_assoc, integral_const_mul]

/-- Convolution with a bounded continuous kernel distributes over finite sums of `L¹` functions. -/
lemma conv_finset_sum_of_integrable {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin (d + 1)) → ℂ} {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume)
    (hψ_cont : Continuous ψ) (hψ_bdd : BddAbove (Set.range fun x ↦ ‖ψ x‖)) :
    (∑ i ∈ s, f i) ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ =
      ∑ i ∈ s, (f i ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) := by
  classical
  induction s using Finset.induction with
  | empty => ext x; simp [convolution_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      conv_add_of_integrable (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hψ_cont hψ_bdd,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Reproducing convolution identity for a bounded continuous integrable kernel `ψ` with
`𝓕 ψ = 1` on a bounded set `S`. -/
lemma ae_eq_convolution_of_fourier_eq_one_bounded
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hS : Bornology.IsBounded S)
    {f ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : f ∈ fourierSupportedIn S)
    (hψ_int : Integrable ψ volume) (hψ_cont : Continuous ψ)
    (hψ_bdd : BddAbove (Set.range fun x ↦ ‖ψ x‖))
    (hψ_one : ∀ ξ ∈ S, 𝓕 ψ ξ = 1) :
    f =ᵐ[volume] f ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ := by
  have hFf : Integrable (𝓕 f) volume := integrable_fourier_of_fourierSupportedIn_bounded hS hf
  have hconv_int : Integrable (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) volume :=
    hf.1.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hψ_int
  have hFconv : 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) = 𝓕 f := by
    ext ξ
    rw [Real.fourier_mul_convolution_eq hf.1 hψ_int]
    by_cases hξ : ξ ∈ S
    · rw [hψ_one ξ hξ, mul_one]
    · rw [hf.2 ξ hξ, zero_mul]
  have hcont_conv : Continuous (f ⋆[ContinuousLinearMap.mul ℂ ℂ] ψ) :=
    hψ_bdd.continuous_convolution_right_of_integrable
      (L := ContinuousLinearMap.mul ℂ ℂ) hf.1 hψ_cont
  have hinv_conv := hcont_conv.fourierInv_fourier_eq hconv_int (hFconv ▸ hFf)
  rw [← hinv_conv, hFconv]
  exact ae_eq_fourierInv_fourier_of_bounded hS hf

end ConvolutionYoung

/-! ### Rescaled cap reproducing kernels -/

section CapReproKernel

/-- Frequency center `k / N` of the paraboloid cap `paraboloidCap d N k`. -/
noncomputable def capCenter {d N : ℕ} (k : Fin d → Fin N) : Fin d → ℝ :=
  fun i ↦ ((k i : ℕ) : ℝ) / (N : ℝ)

/-- Rescaled reproducing kernel `ψ_k` adapted to `paraboloidCap d N k`:
`𝓕 ψ_k = 1` on `paraboloidCap d N k`, `𝓕 ψ_k = 0` outside an `O_d(1)`-enlarged cap, and
`∫⁻ ‖ψ_k‖ₑ = ∫⁻ ‖unitReproKernel d‖ₑ` independently of `k` and `N`. -/
noncomputable def capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  ((((N : ℝ)⁻¹) ^ (d + 2) : ℝ) : ℂ) *
    parabolicPullback (capCenter k) (inv_ne_zero (Nat.cast_pos.2 hN).ne')
      (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x

/-- Pointwise extended norm of the rescaled cap reproducing kernel `capReproKernel hN k`. -/
@[simp] lemma enorm_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖capReproKernel hN k x‖ₑ =
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ (d + 2)) *
        ‖unitReproKernel d
          (parabolicRescaleCLE (capCenter k) (inv_ne_zero (Nat.cast_pos.2 hN).ne') x)‖ₑ := by
  have hpos : 0 ≤ ((N : ℝ)⁻¹) ^ (d + 2) := by positivity
  rw [capReproKernel, eNorm_mul, enorm_parabolicPullback]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Continuity of the rescaled cap reproducing kernel `capReproKernel hN k`. -/
lemma continuous_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    Continuous (capReproKernel hN k) :=
  continuous_const.mul (continuous_parabolicPullback _ _ (unitReproKernel d).continuous)

/-- Uniform pointwise norm bound for the rescaled cap reproducing kernel `capReproKernel hN k`. -/
lemma bddAbove_norm_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    BddAbove (Set.range fun x ↦ ‖capReproKernel hN k x‖) := by
  obtain ⟨C, hC⟩ := (unitReproKernel d).decay' 0 0
  refine ⟨((N : ℝ)⁻¹) ^ (d + 2) * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hpos : 0 ≤ ((N : ℝ)⁻¹) ^ (d + 2) := by positivity
  simp only [capReproKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
    norm_parabolicPullback]
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have h1 := hC (parabolicRescaleCLE (capCenter k) (inv_ne_zero (Nat.cast_pos.2 hN).ne') x)
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  exact h1

/-- Scale- and cap-independent `L¹` norm of `capReproKernel hN k`. -/
lemma lintegral_enorm_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    ∫⁻ x, ‖capReproKernel hN k x‖ₑ = ∫⁻ y, ‖unitReproKernel d y‖ₑ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hσpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hNpos
  simp_rw [enorm_capReproKernel]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_parabolicRescaleCLE (capCenter k) hσpos (fun y ↦ ‖unitReproKernel d y‖ₑ),
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hσpos (d + 2)).le,
    mul_inv_cancel₀ (pow_ne_zero (d + 2) hσpos.ne'), ENNReal.ofReal_one, one_mul]

/-- Integrability of the rescaled cap reproducing kernel `capReproKernel hN k`. -/
lemma integrable_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    Integrable (capReproKernel hN k) volume := by
  refine ⟨(continuous_capReproKernel hN k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_enorm_capReproKernel]
  exact ((unitReproKernel d).integrable (μ := volume)).2

/-- Fourier transform of `capReproKernel hN k` expressed via `paraboloidFreqMap`. -/
lemma fourier_capReproKernel {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (capReproKernel hN k) ξ =
      𝓕 (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (paraboloidFreqMap (capCenter k) (N : ℝ)⁻¹ ξ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hσpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hNpos
  have hsc : 𝓕 (capReproKernel hN k) ξ =
      ((((N : ℝ)⁻¹) ^ (d + 2) : ℝ) : ℂ) *
        𝓕 (parabolicPullback (capCenter k) hσpos.ne'
          (unitReproKernel d : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ξ := by
    simp only [Real.fourier_eq, capReproKernel]
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hsc, fourier_parabolicPullback, abs_of_pos (pow_pos hσpos (d + 2)),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero (d + 2) hσpos.ne'), Complex.ofReal_one, one_mul]

/-- The Fourier transform of `capReproKernel hN k` equals `1` on `paraboloidCap d N k`. -/
lemma fourier_capReproKernel_eq_one {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} (hξ : ξ ∈ paraboloidCap d N k) :
    𝓕 (capReproKernel hN k) ξ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hσpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hNpos
  rw [mem_paraboloidCap_iff] at hξ
  rw [fourier_capReproKernel]
  refine fourier_unitReproKernel_eq_one d (paraboloidFreqMap_mem_closedBall (capCenter k) hσpos
    (fun i ↦ ?_) hξ.2)
  have hi := hξ.1 i
  rw [abs_le]
  constructor
  · simp only [capCenter]; linarith
  · simp only [capCenter]
    have hhi2 : ξ (Fin.castSucc i) < (((k i : ℕ) : ℝ) + 1) / (N : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hi.2
    have : (((k i : ℕ) : ℝ) + 1) / (N : ℝ) - ((k i : ℕ) : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      field_simp; ring
    linarith

/-- Enlarged paraboloid cap tolerance parameters for `capReproKernel`. -/
def interpTolA (d : ℕ) : ℝ := (d : ℝ) + 3

/-- Enlarged vertical paraboloid cap tolerance parameter for `capReproKernel`. -/
def interpTolB (d : ℕ) : ℝ := ((d : ℝ) + 3) + (d : ℝ) * ((d : ℝ) + 3) ^ 2

/-- The Fourier transform of `capReproKernel hN k` vanishes outside the enlarged cap
`paraboloidCapTol d N (interpTolA d) (interpTolB d) k`. -/
lemma fourier_capReproKernel_eq_zero {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∉ paraboloidCapTol d N (interpTolA d) (interpTolB d) k) :
    𝓕 (capReproKernel hN k) ξ = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hσpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hNpos
  rw [fourier_capReproKernel]
  refine fourier_unitReproKernel_eq_zero d fun hball ↦ hξ ?_
  set η := paraboloidFreqMap (capCenter k) (N : ℝ)⁻¹ ξ
  have hη_lt : ‖η‖ < (d : ℝ) + 3 := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have hη_le : ‖η‖ ≤ (d : ℝ) + 3 := hη_lt.le
  have hcoord : ∀ i : Fin d, |ξ (Fin.castSucc i) - capCenter k i| ≤ ((d : ℝ) + 3) / (N : ℝ) := by
    intro i
    have h1 : |η (Fin.castSucc i)| ≤ (d : ℝ) + 3 :=
      (PiLp.norm_apply_le η (Fin.castSucc i)).trans hη_le
    simp only [η, paraboloidFreqMap_castSucc, inv_inv, abs_mul, abs_of_pos hNpos] at h1
    rwa [le_div_iff₀' hNpos]
  rw [mem_paraboloidCapTol_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi := abs_le.1 (hcoord i)
    simp only [capCenter, interpTolA] at hi ⊢
    constructor
    · linarith
    · push_cast
      have h1 : (((k i : ℕ) : ℝ) + 1) / (N : ℝ) =
          ((k i : ℕ) : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by ring
      have hpos1 : (0 : ℝ) < 1 / (N : ℝ) := div_pos zero_lt_one hNpos
      linarith
  · have hlast : |η (Fin.last d)| ≤ (d : ℝ) + 3 :=
      (PiLp.norm_apply_le η (Fin.last d)).trans hη_le
    simp only [η, paraboloidFreqMap_last, inv_pow, inv_inv, abs_mul,
      abs_of_pos (pow_pos hNpos 2)] at hlast
    have hlast' : |ξ (Fin.last d) - 2 * ∑ i : Fin d, capCenter k i * ξ (Fin.castSucc i) +
        ∑ i : Fin d, (capCenter k i) ^ 2| ≤ ((d : ℝ) + 3) / (N : ℝ) ^ 2 := by
      rwa [le_div_iff₀' (pow_pos hNpos 2)]
    have hid : ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 =
        (ξ (Fin.last d) - 2 * ∑ i : Fin d, capCenter k i * ξ (Fin.castSucc i) +
          ∑ i : Fin d, (capCenter k i) ^ 2) -
        ∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2 := by
      have hsq : ∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2 =
          ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 -
          2 * ∑ i : Fin d, capCenter k i * ξ (Fin.castSucc i) +
          ∑ i : Fin d, (capCenter k i) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hm : ∀ i : Fin d, 2 * ξ (Fin.castSucc i) * capCenter k i =
            2 * (capCenter k i * ξ (Fin.castSucc i)) := fun i ↦ by ring
        simp_rw [hm, ← Finset.mul_sum]
      linarith
    have hsum_sq : |∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2| ≤
        (d : ℝ) * ((d : ℝ) + 3) ^ 2 / (N : ℝ) ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hnn : 0 ≤ ((d : ℝ) + 3) / (N : ℝ) := by positivity
      calc ∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2
          ≤ ∑ _i : Fin d, (((d : ℝ) + 3) / (N : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (ξ (Fin.castSucc i) - capCenter k i)])
                (hcoord i)
        _ = (d : ℝ) * ((d : ℝ) + 3) ^ 2 / (N : ℝ) ^ 2 := by
            simp [div_pow, mul_div_assoc]
    rw [hid]
    calc |(ξ (Fin.last d) - 2 * ∑ i : Fin d, capCenter k i * ξ (Fin.castSucc i) +
            ∑ i : Fin d, (capCenter k i) ^ 2) -
            ∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2|
        ≤ |ξ (Fin.last d) - 2 * ∑ i : Fin d, capCenter k i * ξ (Fin.castSucc i) +
            ∑ i : Fin d, (capCenter k i) ^ 2| +
            |∑ i : Fin d, (ξ (Fin.castSucc i) - capCenter k i) ^ 2| := abs_sub _ _
      _ ≤ ((d : ℝ) + 3) / (N : ℝ) ^ 2 + (d : ℝ) * ((d : ℝ) + 3) ^ 2 / (N : ℝ) ^ 2 :=
          add_le_add hlast' hsum_sq
      _ = interpTolB d * ((N : ℝ)⁻¹) ^ 2 := by simp only [interpTolB]; ring

/-- Convolution of an `L¹` function with `capReproKernel hN k` is Fourier-supported in the
enlarged cap `paraboloidCapTol d N (interpTolA d) (interpTolB d) k`. -/
lemma conv_capReproKernel_mem_fourierSupportedIn {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hf : Integrable f volume) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k ∈
      fourierSupportedIn (paraboloidCapTol d N (interpTolA d) (interpTolB d) k) := by
  refine ⟨hf.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
    (integrable_capReproKernel hN k), fun ξ hξ ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hf (integrable_capReproKernel hN k),
    fourier_capReproKernel_eq_zero hN k hξ, mul_zero]

/-- Constant `interpDecouplingConst d` appearing in complex `(ℓ², L^p)` paraboloid decoupling
interpolation. -/
noncomputable def interpDecouplingConst (d : ℕ) : ℝ≥0∞ :=
  max 1 (((Nat.ceil (2 * interpTolA d + 2) +
      Nat.ceil (Real.sqrt (interpTolB d)) + 2 : ℕ) : ℝ≥0∞) ^ ((d : ℝ) / 2) *
    ∫⁻ y, ‖unitReproKernel d y‖ₑ)

/-- The complex interpolation decoupling constant `interpDecouplingConst d` is at least `1`. -/
lemma one_le_interpDecouplingConst (d : ℕ) : 1 ≤ interpDecouplingConst d := le_max_left _ _

/-- Finiteness of the complex interpolation decoupling constant `interpDecouplingConst d`. -/
lemma interpDecouplingConst_ne_top (d : ℕ) : interpDecouplingConst d ≠ ∞ := by
  refine max_ne_top ENNReal.one_ne_top ?_
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _))
    ((unitReproKernel d).integrable (μ := volume)).2.ne

end CapReproKernel

/-! ### Complex `(ℓ², L^p) → L^p` interpolation on simple function tuples -/

private noncomputable def interpPowSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private lemma interpPowSign_one (c : ℂ) : interpPowSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [interpPowSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [interpPowSign, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]

private lemma interpPowSign_zero_right (w : ℂ) : interpPowSign w 0 = 0 := by
  simp [interpPowSign]

private lemma norm_interpPowSign_le (w c : ℂ) : ‖interpPowSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [interpPowSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [interpPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private lemma norm_interpPowSign_le_exp (w c : ℂ) :
    ‖interpPowSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [interpPowSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [interpPowSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    gcongr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def interpSlope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (interpSlope a₀ a₁ θ : ℂ)

private lemma re_interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re = 1 + (z.re - θ) * interpSlope a₀ a₁ θ := by
  simp [interpExpo]

private lemma interpExpo_self (a₀ a₁ θ : ℝ) : interpExpo a₀ a₁ θ θ = 1 := by
  simp [interpExpo]

private lemma re_interpExpo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_interpExpo, interpSlope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring

private lemma re_interpExpo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (interpExpo a₀ a₁ θ z).re := by
  have h := re_interpExpo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by
    have := sub_pos.2 hθ1; positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_interpExpo, interpSlope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1; have := sub_nonneg.2 hz.2; positivity
    nlinarith

private lemma abs_re_interpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(interpExpo a₀ a₁ θ z).re| ≤ 1 + |interpSlope a₀ a₁ θ| := by
  rw [re_interpExpo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc |1 + (z.re - θ) * interpSlope a₀ a₁ θ|
      ≤ |(1 : ℝ)| + |(z.re - θ) * interpSlope a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |interpSlope a₀ a₁ θ| := by rw [abs_one, abs_mul]; gcongr
    _ = 1 + |interpSlope a₀ a₁ θ| := by ring

private lemma norm_interpPowSign_expo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖interpPowSign (interpExpo a₀ a₁ θ z) c‖ ≤
      Real.exp ((1 + |interpSlope a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_interpPowSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_interpExpo_le hθ hz) (abs_nonneg _)))

private noncomputable def interpFiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private lemma interpFiberInd_apply {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    interpFiberInd u c x = if u x = c then 1 else 0 := by
  simp only [interpFiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c),
    SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private lemma smul_interpFiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • interpFiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [interpFiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private lemma map_apply_eq_sum_fiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * interpFiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_interpFiberInd, _root_.smul_apply, smul_eq_mul]

private lemma map_interpPowSign_one {γ : Type*} [MeasurableSpace γ] (u : SimpleFunc γ ℂ) :
    u.map (interpPowSign 1) = u :=
  SimpleFunc.ext fun x ↦ interpPowSign_one (u x)

private lemma ofReal_re_interpExpo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_interpExpo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ z
  have hnn := re_interpExpo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [TauCeti.inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs,
    ← ENNReal.ofReal_mul hnn, hre,
    ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1,
    ENNReal.ofReal_toReal h₀, ENNReal.ofReal_toReal h₁]

private lemma eLpNorm_map_interpPowSign_le_one {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (u : SimpleFunc γ ℂ) {s t : ℝ≥0∞} {w : ℂ} (hw : 0 ≤ w.re)
    (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (interpPowSign w)) t ρ ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_interpPowSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private lemma eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_zero {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (u : SimpleFunc γ ℂ) {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (interpPowSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_interpPowSign_le_one u
    (re_interpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private lemma eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_one {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (u : SimpleFunc γ ℂ) {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (interpPowSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_interpPowSign_le_one u
    (re_interpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private lemma memLp_interpFiberInd {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (interpPowSign w)) t ρ) : MemLp (interpFiberInd u c) t ρ := by
  have hne : interpPowSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 := div_ne_zero hc (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    simpa [interpPowSign] using this
  refine hu.of_le_mul (interpFiberInd u c).aestronglyMeasurable (c := ‖interpPowSign w c‖⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  rw [interpFiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]; positivity

/-- Endpoint `(ℓ², L^s) → L^s` bound for the cap-convolution operator `∑ k, u k ⋆ ψ_k`
on simple function tuples (`1 ≤ s < ∞`). -/
private lemma eLpNorm_sum_capConv_le_of_decoupling {d N : ℕ} (hN : 1 ≤ N)
    {s D : ℝ≥0∞} (hs1 : 1 ≤ s) (hstop : s ≠ ∞)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 s D volume)
    (u : (Fin d → Fin N) → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
    (hu : ∀ k, MemLp (u k) s volume) :
    eLpNorm (∑ k : Fin d → Fin N,
      (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) s volume ≤
      interpDecouplingConst d * D *
        finsetLpMixedNorm Finset.univ 2 s (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
          volume := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  have ha : 0 ≤ interpTolA d := by simp only [interpTolA]; positivity
  have hb : 1 ≤ interpTolB d := by
    simp only [interpTolB]
    have h0 : 0 ≤ (d : ℝ) * ((d : ℝ) + 3) ^ 2 := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have htol := hasLpDecoupling_paraboloidCapTol hN ha hb hs1 hdec
  set g : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      capReproKernel hN k
  have hg_mem : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin N)),
      g k ∈ fourierSupportedIn (paraboloidCapTol d N (interpTolA d) (interpTolB d) k) := fun k _ ↦
    conv_capReproKernel_mem_fourierSupportedIn hN k ((SimpleFunc.memLp_iff_integrable hs0 hstop).1
      (hu k))
  have hg_lp : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin N)), MemLp (g k) s volume := fun k _ ↦
    memLp_conv hs1 hstop (hu k) (continuous_capReproKernel hN k) (integrable_capReproKernel hN k)
  have hdec_apply := htol g hg_lp hg_mem
  set W : ℝ≥0∞ := ∫⁻ y, ‖unitReproKernel d y‖ₑ
  have hmix_le : finsetLpMixedNorm Finset.univ 2 s g volume ≤
      W * finsetLpMixedNorm Finset.univ 2 s
        (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hcoord : ∀ k : Fin d → Fin N,
        eLpNorm (g k) s volume ^ (2 : ℝ) ≤
          W ^ (2 : ℝ) * eLpNorm (u k) s volume ^ (2 : ℝ) := fun k ↦ by
      have h1 : eLpNorm (g k) s volume ≤ W * eLpNorm (u k) s volume := by
        simpa only [W, lintegral_enorm_capReproKernel] using
          eLpNorm_conv_le hs1 hstop (u k).aestronglyMeasurable (continuous_capReproKernel hN k)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      exact ENNReal.rpow_le_rpow h1 (by norm_num)
    calc (∑ k : Fin d → Fin N, eLpNorm (g k) s volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (∑ k : Fin d → Fin N, W ^ (2 : ℝ) * eLpNorm (u k) s volume ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦ hcoord k) (by norm_num)
      _ = (W ^ (2 : ℝ) * ∑ k : Fin d → Fin N, eLpNorm (u k) s volume ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2) := by rw [← Finset.mul_sum]
      _ = W * (∑ k : Fin d → Fin N, eLpNorm (u k) s volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  set Lc : ℝ≥0∞ := ((Nat.ceil (2 * interpTolA d + 2) +
    Nat.ceil (Real.sqrt (interpTolB d)) + 2 : ℕ) : ℝ≥0∞) ^ ((d : ℝ) / 2)
  have hC_le : Lc * W ≤ interpDecouplingConst d := le_max_right 1 _
  calc eLpNorm (∑ k : Fin d → Fin N, g k) s volume
      ≤ Lc * D * finsetLpMixedNorm Finset.univ 2 s g volume := hdec_apply
    _ ≤ Lc * D * (W * finsetLpMixedNorm Finset.univ 2 s
          (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume) :=
        mul_le_mul_right hmix_le _
    _ = (Lc * W) * D * finsetLpMixedNorm Finset.univ 2 s
          (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by ring
    _ ≤ interpDecouplingConst d * D * finsetLpMixedNorm Finset.univ 2 s
          (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume :=
        mul_le_mul_left (mul_le_mul_left hC_le _) _

/-- **Mixed-norm three-lines estimate** on normalized simple function tuples. -/
private lemma norm_integral_capConv_mul_le_of_le_one {d N : ℕ} (hN : 1 ≤ N)
    {p p₁ D₁ : ℝ≥0∞} (hp₁_ge2 : 2 ≤ p₁) (hp₁_top : p₁ ≠ ∞) (hD₁_top : D₁ ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hdec₁ : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p₁ D₁ volume)
    (u : (Fin d → Fin N) → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
    (g : SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
    (hu : finsetLpMixedNorm Finset.univ 2 p
      (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume ≤ 1)
    (hg : eLpNorm g p.conjExponent volume ≤ 1) :
    ‖∫ y, (∑ k : Fin d → Fin N,
      ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) y) * g y‖ ≤
      (interpDecouplingConst d).toReal * D₁.toReal ^ θ := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_two.trans_le hp₁_ge2).ne'
  have hp₁1 : 1 ≤ p₁ := one_le_two.trans hp₁_ge2
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq one_le_two hp₁1 (Set.Ioo_subset_Icc_self hθ) hpθ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p ≠ ∞ := by
    intro htop
    have h := (TauCeti.eq_top_iff_of_inv_eq hθ hpθ).1 htop
    exact ENNReal.ofNat_ne_top h.1
  set q₀' : ℝ≥0∞ := (2 : ℝ≥0∞).conjExponent
  set q₁' : ℝ≥0∞ := p₁.conjExponent
  set q' : ℝ≥0∞ := p.conjExponent
  have hq₀_conj : (2 : ℝ≥0∞).HolderConjugate q₀' := ENNReal.HolderConjugate.conjExponent one_le_two
  have hq₁_conj : p₁.HolderConjugate q₁' := ENNReal.HolderConjugate.conjExponent hp₁1
  have hq_conj : p.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hp1
  have hq₀'0 : q₀' ≠ 0 := hq₀_conj.symm.ne_zero
  have hq₁'0 : q₁' ≠ 0 := hq₁_conj.symm.ne_zero
  have hq'θ : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹ :=
    TauCeti.inv_conjExponent_eq_of_inv_eq one_le_two hp₁1 (Set.Ioo_subset_Icc_self hθ) hpθ
  -- Coordinate norms `a k = ‖u k‖_p ≤ 1` and normalized simple functions `v k`
  have hu_coord : ∀ k : Fin d → Fin N, eLpNorm (u k) p volume ≤ 1 := fun k ↦ by
    have h1 : eLpNorm (u k) p volume ^ (2 : ℝ) ≤
        ∑ j : Fin d → Fin N, eLpNorm (u j) p volume ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ eLpNorm (u j) p volume ^ (2 : ℝ))
        (fun _ _ ↦ zero_le) (Finset.mem_univ k)
    have h2 : eLpNorm (u k) p volume ≤
        finsetLpMixedNorm Finset.univ 2 p
          (fun j ↦ (u j : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      calc eLpNorm (u k) p volume
          = (eLpNorm (u k) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
        _ ≤ (∑ j : Fin d → Fin N, eLpNorm (u j) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow h1 (by norm_num)
    exact h2.trans hu
  set a : (Fin d → Fin N) → ℝ := fun k ↦ (eLpNorm (u k) p volume).toReal
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ ENNReal.toReal_nonneg
  have ha_ne_top : ∀ k, eLpNorm (u k) p volume ≠ ∞ := fun k ↦
    ((hu_coord k).trans_lt ENNReal.one_lt_top).ne
  let v : (Fin d → Fin N) → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
    fun k ↦ if a k = 0 then 0 else (((a k)⁻¹ : ℝ) : ℂ) • u k
  have hv_le : ∀ k, eLpNorm (v k) p volume ≤ 1 := fun k ↦ by
    by_cases hak : a k = 0
    · simp [v, hak]
    · have hak_pos : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm hak)
      have hne0 : eLpNorm (u k) p volume ≠ 0 := by
        intro h0; exact hak (by simp [a, h0])
      have hof : ENNReal.ofReal (a k) = eLpNorm (u k) p volume :=
        ENNReal.ofReal_toReal (ha_ne_top k)
      simp only [v, hak, ↓reduceIte, FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hak_pos.le),
        ENNReal.ofReal_inv_of_pos hak_pos, hof, ENNReal.inv_mul_cancel hne0 (ha_ne_top k), le_refl]
  have hav_conv : ∀ k y,
      ((((a k : ℝ) : ℂ) • v k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) y =
      ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) y := fun k y ↦ by
    by_cases hak : a k = 0
    · have h0 : eLpNorm (u k) p volume = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 hak |>.resolve_right (ha_ne_top k)
      have hae : (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff hp0).1 h0
      simp only [v, hak, ↓reduceIte, smul_zero, FunLike.coe_zero, convolution_def, Pi.zero_apply,
        map_zero, zero_apply, integral_zero]
      symm
      exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    · have heq : (((a k : ℝ) : ℂ) • v k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
          (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by
        ext z
        simp only [v, hak, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hak, Complex.ofReal_one, one_mul]
      rw [heq]
  -- Analytic families on the closed strip `0 ≤ Re z ≤ 1`
  set P : ℂ → ℂ := interpExpo ((2 : ℝ≥0∞)⁻¹).toReal (p₁⁻¹).toReal θ
  set Q : ℂ → ℂ := interpExpo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ
  let uz : (Fin d → Fin N) → ℂ → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
    fun k z ↦ ((a k : ℝ) : ℂ) • (v k).map (interpPowSign (P z))
  let gz : ℂ → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
    fun z ↦ g.map (interpPowSign (Q z))
  -- Integrability of every fiber pairing (via `L² × L²`)
  have hfib_v : ∀ k, ∀ c ∈ (v k).range, c ≠ 0 →
      MemLp (interpFiberInd (v k) c) 2 volume := fun k c _ hc ↦
    memLp_interpFiberInd (v k) (w := P 0) hc <| memLp_iff.2 <|
      (eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_zero (v k) two_ne_zero hp₁0 hθ hpθ
        (hv_le k) (by simp)).trans_lt ENNReal.one_lt_top
  have hfib_g : ∀ d₀ ∈ g.range, d₀ ≠ 0 → MemLp (interpFiberInd g d₀) q₀' volume := fun d₀ _ hd₀ ↦
    memLp_interpFiberInd g (w := Q 0) hd₀ <| memLp_iff.2 <|
      (eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_zero g hq₀'0 hq₁'0 hθ hq'θ hg
        (by simp)).trans_lt ENNReal.one_lt_top
  have hfib_int : ∀ k, ∀ c ∈ (v k).range, c ≠ 0 → ∀ d₀ ∈ g.range, d₀ ≠ 0 →
      Integrable (fun y ↦
        ((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y *
        interpFiberInd g d₀ y) volume := fun k c hc hc0 d₀ hd₀ hd₀0 ↦
    (memLp_conv one_le_two ENNReal.ofNat_ne_top (hfib_v k c hc hc0)
      (continuous_capReproKernel hN k) (integrable_capReproKernel hN k)).integrable_mul
      (hfib_g d₀ hd₀ hd₀0)
  -- Holomorphic exponential sum `Φ(z)`
  let I : (Fin d → Fin N) → ℂ → ℂ → ℂ := fun k c d₀ ↦
    ∫ y, ((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y * interpFiberInd g d₀ y
  let Φ : ℂ → ℂ := fun z ↦
    ∑ k : Fin d → Fin N, ((a k : ℝ) : ℂ) *
      ∑ c ∈ (v k).range, ∑ d₀ ∈ g.range,
        interpPowSign (P z) c * interpPowSign (Q z) d₀ * I k c d₀
  have hΦ : ∀ z : ℂ, Φ z = ∫ y, (∑ k : Fin d → Fin N,
      ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) y) * gz z y := by
    intro z
    have hconv_k : ∀ k : Fin d → Fin N,
        ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          capReproKernel hN k) =
        fun y ↦ ((a k : ℝ) : ℂ) * ∑ c ∈ (v k).range, interpPowSign (P z) c *
          ((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y := fun k ↦ by
      have hmap : ((v k).map (interpPowSign (P z)) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
          ∑ c ∈ (v k).range,
            interpPowSign (P z) c • (interpFiberInd (v k) c :
              EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by
        ext x
        rw [map_apply_eq_sum_fiberInd, Finset.sum_apply]
        simp_rw [Pi.smul_apply, smul_eq_mul]
      have hterm_int : ∀ c ∈ (v k).range,
          Integrable (interpPowSign (P z) c •
            (interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by
        intro c hc
        rcases eq_or_ne c 0 with rfl | hc0
        · simp [interpPowSign_zero_right]
        · exact ((SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).1
            (hfib_v k c hc hc0)).smul _
      have hconv_v : (((v k).map (interpPowSign (P z)) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) =
          ∑ c ∈ (v k).range, interpPowSign (P z) c •
            ((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) := by
        rw [hmap, conv_finset_sum_of_integrable (v k).range hterm_int
          (continuous_capReproKernel hN k) (bddAbove_norm_capReproKernel hN k)]
        refine Finset.sum_congr rfl fun c _ ↦ conv_smul_of_integrable _
      ext y
      change ((((a k : ℝ) : ℂ) •
        ((v k).map (interpPowSign (P z)) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y = _
      rw [conv_smul_of_integrable, Pi.smul_apply, smul_eq_mul, hconv_v, Finset.sum_apply]
      congr 1
    have hterm : ∀ k : Fin d → Fin N, ∀ c ∈ (v k).range, ∀ d₀ ∈ g.range,
        Integrable (fun y ↦ ((a k : ℝ) : ℂ) * (interpPowSign (P z) c * interpPowSign (Q z) d₀ *
          (((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y *
            interpFiberInd g d₀ y))) volume := by
      intro k c hc d₀ hd₀
      rcases eq_or_ne c 0 with rfl | hc0
      · simp [interpPowSign_zero_right]
      rcases eq_or_ne d₀ 0 with rfl | hd₀0
      · simp [interpPowSign_zero_right]
      exact ((hfib_int k c hc hc0 d₀ hd₀ hd₀0).const_mul _).const_mul _
    have hpt_eq : (fun y ↦ (∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y) * gz z y) =
        fun y ↦ ∑ k : Fin d → Fin N, ∑ c ∈ (v k).range, ∑ d₀ ∈ g.range,
          ((a k : ℝ) : ℂ) * (interpPowSign (P z) c * interpPowSign (Q z) d₀ *
            (((interpFiberInd (v k) c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y *
              interpFiberInd g d₀ y)) := by
      ext y
      simp_rw [hconv_k, gz, map_apply_eq_sum_fiberInd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d₀ _ ↦ by ring
    rw [hpt_eq, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun d₀ hd₀ ↦ hterm k c hc d₀ hd₀]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun c hc ↦
      integrable_finsetSum _ fun d₀ hd₀ ↦ hterm k c hc d₀ hd₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [integral_finsetSum _ fun d₀ hd₀ ↦ hterm k c hc d₀ hd₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
  have hdiff : Differentiable ℂ Φ := by
    simp only [Φ, P, Q, interpExpo, interpPowSign]
    fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ k : Fin d → Fin N, ‖((a k : ℝ) : ℂ)‖ *
      ∑ c ∈ (v k).range, ∑ d₀ ∈ g.range,
        Real.exp ((1 + |interpSlope ((2 : ℝ≥0∞)⁻¹).toReal (p₁⁻¹).toReal θ|) * |Real.log ‖c‖|) *
        Real.exp ((1 + |interpSlope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ|) * |Real.log ‖d₀‖|) *
        ‖I k c d₀‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₀ _ ↦ ?_))) (norm_nonneg _)
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_interpPowSign_expo_le hθ hz' c
    · exact norm_interpPowSign_expo_le hθ hz' d₀
  -- Endpoint bounds on `Re z = 0` and `Re z = 1`
  have ha_mix : (∑ k : Fin d → Fin N, ENNReal.ofReal (a k) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ 1 := by
    have heq : ∀ k, ENNReal.ofReal (a k) = eLpNorm (u k) p volume := fun k ↦
      ENNReal.ofReal_toReal (ha_ne_top k)
    simp_rw [heq]
    simpa only [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat] using hu
  have hb₀ : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (interpDecouplingConst d).toReal := by
    intro z hz
    have hre : z.re = 0 := hz
    rw [hΦ]
    have huz_le : ∀ k, eLpNorm (uz k z) 2 volume ≤ ENNReal.ofReal (a k) := fun k ↦ by
      have hv2 := eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_zero (v k) two_ne_zero hp₁0 hθ hpθ
        (hv_le k) hre
      simp only [uz, FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (ha_nn k)]
      exact (mul_le_mul_right hv2 _).trans_eq (mul_one _)
    have huz_mem : ∀ k, MemLp (uz k z) 2 volume := fun k ↦
      memLp_iff.2 ((huz_le k).trans_lt ENNReal.ofReal_lt_top)
    have huz_mix : finsetLpMixedNorm Finset.univ 2 2
        (fun k ↦ (uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume ≤ 1 := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      exact (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow (huz_le k) (by norm_num)) (by norm_num)).trans ha_mix
    have hgz_le : eLpNorm (gz z) q₀' volume ≤ 1 :=
      eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_zero g hq₀'0 hq₁'0 hθ hq'θ hg hre
    have hdec₀ := hasLpDecoupling_paraboloidCap_two d N
    have hT0 := eLpNorm_sum_capConv_le_of_decoupling hN one_le_two ENNReal.ofNat_ne_top hdec₀
      (fun k ↦ uz k z) huz_mem
    have hsum_fn : (fun y ↦ ∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y) =
        ∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) := by
      ext y; simp [Finset.sum_apply]
    have hen : ‖∫ y, (∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y) * gz z y‖ₑ ≤ interpDecouplingConst d := by
      calc ‖∫ y, (∑ k : Fin d → Fin N,
              ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
                capReproKernel hN k) y) * gz z y‖ₑ
          ≤ eLpNorm (∑ k : Fin d → Fin N,
              ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
                capReproKernel hN k)) 2 volume * eLpNorm (gz z) q₀' volume := by
            rw [← hsum_fn]
            exact TauCeti.enorm_integral_mul_le (p := 2) (q := q₀')
        _ ≤ (interpDecouplingConst d * 1 * 1) * 1 := by
            refine mul_le_mul' (hT0.trans (mul_le_mul_right huz_mix _)) hgz_le
        _ = interpDecouplingConst d := by simp
    rw [← ENNReal.ofReal_toReal (interpDecouplingConst_ne_top d), ← ofReal_norm] at hen
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hen
  have hb₁ : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)},
      ‖Φ z‖ ≤ (interpDecouplingConst d).toReal * D₁.toReal := by
    intro z hz
    have hre : z.re = 1 := hz
    rw [hΦ]
    have huz_le : ∀ k, eLpNorm (uz k z) p₁ volume ≤ ENNReal.ofReal (a k) := fun k ↦ by
      have hv1 := eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_one (v k) two_ne_zero hp₁0 hθ hpθ
        (hv_le k) hre
      simp only [uz, FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (ha_nn k)]
      exact (mul_le_mul_right hv1 _).trans_eq (mul_one _)
    have huz_mem : ∀ k, MemLp (uz k z) p₁ volume := fun k ↦
      memLp_iff.2 ((huz_le k).trans_lt ENNReal.ofReal_lt_top)
    have huz_mix : finsetLpMixedNorm Finset.univ 2 p₁
        (fun k ↦ (uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume ≤ 1 := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      exact (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow (huz_le k) (by norm_num)) (by norm_num)).trans ha_mix
    have hgz_le : eLpNorm (gz z) q₁' volume ≤ 1 :=
      eLpNorm_map_interpPowSign_expo_le_one_of_re_eq_one g hq₀'0 hq₁'0 hθ hq'θ hg hre
    have hT1 := eLpNorm_sum_capConv_le_of_decoupling hN hp₁1 hp₁_top hdec₁ (fun k ↦ uz k z) huz_mem
    have hsum_fn : (fun y ↦ ∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y) =
        ∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) := by
      ext y; simp [Finset.sum_apply]
    have hen : ‖∫ y, (∑ k : Fin d → Fin N,
          ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y) * gz z y‖ₑ ≤ interpDecouplingConst d * D₁ := by
      calc ‖∫ y, (∑ k : Fin d → Fin N,
              ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
                capReproKernel hN k) y) * gz z y‖ₑ
          ≤ eLpNorm (∑ k : Fin d → Fin N,
              ((uz k z : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
                capReproKernel hN k)) p₁ volume * eLpNorm (gz z) q₁' volume := by
            rw [← hsum_fn]
            exact TauCeti.enorm_integral_mul_le (p := p₁) (q := q₁')
        _ ≤ (interpDecouplingConst d * D₁ * 1) * 1 := by
            refine mul_le_mul' (hT1.trans (mul_le_mul_right huz_mix _)) hgz_le
        _ = interpDecouplingConst d * D₁ := by simp
    have hmul_ne : interpDecouplingConst d * D₁ ≠ ∞ :=
      ENNReal.mul_ne_top (interpDecouplingConst_ne_top d) hD₁_top
    rw [← ENNReal.ofReal_toReal hmul_ne, ENNReal.toReal_mul, ← ofReal_norm] at hen
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)).1 hen
  -- Apply Hadamard's three-lines theorem at `z = θ`
  have hkey := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by
      simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ.1.le, hθ.2.le])
    hdiff.diffContOnCl hbdd hb₀ hb₁
  have hΦθ : Φ (θ : ℂ) = ∫ y, (∑ k : Fin d → Fin N,
      ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) y) * g y := by
    rw [hΦ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hgzθ : gz (θ : ℂ) = g := by simp only [gz, Q, interpExpo_self, map_interpPowSign_one]
    rw [hgzθ]
    refine congrArg (· * g y) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have huzθ : uz k (θ : ℂ) = ((a k : ℝ) : ℂ) • v k := by
      simp only [uz, P, interpExpo_self, map_interpPowSign_one]
    rw [huzθ]
    exact hav_conv k y
  rw [hΦθ] at hkey
  have hC0 : 0 ≤ (interpDecouplingConst d).toReal := ENNReal.toReal_nonneg
  have hCpos : 0 < (interpDecouplingConst d).toReal :=
    ENNReal.toReal_pos ((zero_lt_one.trans_le (one_le_interpDecouplingConst d)).ne')
      (interpDecouplingConst_ne_top d)
  have hD0 : 0 ≤ D₁.toReal := ENNReal.toReal_nonneg
  have hrhs : (interpDecouplingConst d).toReal ^ (1 - θ) *
      ((interpDecouplingConst d).toReal * D₁.toReal) ^ θ =
      (interpDecouplingConst d).toReal * D₁.toReal ^ θ := by
    rw [Real.mul_rpow hC0 hD0, ← mul_assoc, ← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one]
  simpa [hrhs] using hkey

/-- Interpolated `(ℓ², L^p) → L^p` bound for `∑ k, u k ⋆ ψ_k` on all simple function tuples
in `L^p`. -/
private lemma eLpNorm_sum_capConv_le_simple {d N : ℕ} (hN : 1 ≤ N)
    {p p₁ D₁ : ℝ≥0∞} (hp₁_ge2 : 2 ≤ p₁) (hp₁_top : p₁ ≠ ∞) (hD₁_top : D₁ ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hdec₁ : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p₁ D₁ volume)
    (u : (Fin d → Fin N) → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
    (hu : ∀ k, MemLp (u k) p volume) :
    eLpNorm (∑ k : Fin d → Fin N,
      (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        capReproKernel hN k) p volume ≤
      interpDecouplingConst d * D₁ ^ θ *
        finsetLpMixedNorm Finset.univ 2 p
          (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by
  have hp₁1 : 1 ≤ p₁ := one_le_two.trans hp₁_ge2
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq one_le_two hp₁1 (Set.Ioo_subset_Icc_self hθ) hpθ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p ≠ ∞ := by
    intro htop
    exact ENNReal.ofNat_ne_top ((TauCeti.eq_top_iff_of_inv_eq hθ hpθ).1 htop).1
  have hq_conj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1
  have hq'0 : p.conjExponent ≠ 0 := hq_conj.symm.ne_zero
  set H : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := ∑ k : Fin d → Fin N,
    ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      capReproKernel hN k)
  have hH_mem : MemLp H p volume :=
    memLp_finsetSum' Finset.univ fun k _ ↦
      memLp_conv hp1 hptop (hu k) (continuous_capReproKernel hN k) (integrable_capReproKernel hN k)
  refine hH_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := p.conjExponent) hptop
    fun g hg_mem ↦ ?_
  set A : ℝ≥0∞ := finsetLpMixedNorm Finset.univ 2 p
    (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume
  set B : ℝ≥0∞ := eLpNorm g p.conjExponent volume
  have hA_ne_top : A ≠ ∞ := by
    rw [show A = (∑ k : Fin d → Fin N, eLpNorm (u k) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) by
      simp only [A, finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofNat]]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.2 fun k _ ↦ ?_)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hu k).eLpNorm_lt_top.ne
  have hB_ne_top : B ≠ ∞ := hg_mem.eLpNorm_lt_top.ne
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hH0 : ∀ x, H x = 0 := fun x ↦ by
      simp only [H, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : eLpNorm (u k) p volume = 0 := by
        have hle : eLpNorm (u k) p volume ≤ A := by
          rw [show A = (∑ j : Fin d → Fin N, eLpNorm (u j) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) by
            simp only [A, finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
              ENNReal.toReal_ofNat]]
          have h1 : eLpNorm (u k) p volume ^ (2 : ℝ) ≤
              ∑ j : Fin d → Fin N, eLpNorm (u j) p volume ^ (2 : ℝ) :=
            Finset.single_le_sum (f := fun j ↦ eLpNorm (u j) p volume ^ (2 : ℝ))
              (fun _ _ ↦ zero_le) (Finset.mem_univ k)
          calc eLpNorm (u k) p volume
              = (eLpNorm (u k) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
                rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
            _ ≤ _ := ENNReal.rpow_le_rpow h1 (by norm_num)
        exact nonpos_iff_eq_zero.1 (hle.trans_eq hA0)
      have hae : (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff hp0).1 hk0
      rw [convolution_def]
      exact integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [hy])
    simp [hH0]
  rcases eq_or_ne B 0 with hB0 | hB0
  · have hae : (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hq'0).1 hB0
    rw [integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [hy])]
    simp
  set a : ℝ := A.toReal
  set b : ℝ := B.toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hA_ne_top
  have hb : 0 < b := ENNReal.toReal_pos hB0 hB_ne_top
  let u' : (Fin d → Fin N) → SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
    fun k ↦ ((a⁻¹ : ℝ) : ℂ) • u k
  let g' : SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ := ((b⁻¹ : ℝ) : ℂ) • g
  have hu' : finsetLpMixedNorm Finset.univ 2 p
      (fun k ↦ (u' k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume ≤ 1 := by
    have hsmul : finsetLpMixedNorm Finset.univ 2 p
        (fun k ↦ (u' k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume =
        ‖((a⁻¹ : ℝ) : ℂ)‖ₑ * A :=
      finsetLpMixedNorm_const_smul ((a⁻¹ : ℝ) : ℂ) Finset.univ 2 p
        (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume
    rw [hsmul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
      ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_toReal hA_ne_top,
      ENNReal.inv_mul_cancel hA0 hA_ne_top]
  have hg' : eLpNorm g' p.conjExponent volume ≤ 1 := by
    rw [show (g' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
      ((b⁻¹ : ℝ) : ℂ) • (g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hB_ne_top, ENNReal.inv_mul_cancel hB0 hB_ne_top]
  have hkey := norm_integral_capConv_mul_le_of_le_one hN hp₁_ge2 hp₁_top hD₁_top hθ hpθ hdec₁
    u' g' hu' hg'
  have hscale : ∫ y, (∑ k : Fin d → Fin N,
        ((u' k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          capReproKernel hN k) y) * g' y =
      ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, H y * g y := by
    rw [← integral_const_mul]
    congr 1; ext y
    have hsum : ∑ k : Fin d → Fin N,
          ((u' k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k) y = ((a⁻¹ : ℝ) : ℂ) * H y := by
      simp only [u', H, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((((a⁻¹ : ℝ) : ℂ) • (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) y = _
      rw [conv_smul_of_integrable, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    simp only [g', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hkey
  have hle : ‖∫ y, H y * g y‖ ≤ (interpDecouplingConst d).toReal * D₁.toReal ^ θ * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 hkey).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have hC0 : 0 ≤ (interpDecouplingConst d).toReal := ENNReal.toReal_nonneg
  have hDθ0 : 0 ≤ D₁.toReal ^ θ := Real.rpow_nonneg ENNReal.toReal_nonneg θ
  calc ‖∫ y, H y * g y‖ₑ = ENNReal.ofReal ‖∫ y, H y * g y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((interpDecouplingConst d).toReal * D₁.toReal ^ θ * a * b) :=
        ENNReal.ofReal_le_ofReal hle
    _ = interpDecouplingConst d * D₁ ^ θ * A * B := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hC0, ENNReal.ofReal_toReal (interpDecouplingConst_ne_top d),
          ENNReal.ofReal_toReal hA_ne_top, ENNReal.ofReal_toReal hB_ne_top,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ.1.le,
          ENNReal.ofReal_toReal hD₁_top]

/-! ### Main `(ℓ², L^p)` paraboloid decoupling interpolation theorems -/

/-- **Complex `(ℓ², L^p)` interpolation for paraboloid decoupling** with explicit exponent `θ`:
if `2 ≤ p₁ < ∞`, `θ ∈ (0, 1)`, and `1 / p = (1 - θ) / 2 + θ / p₁`, then `(ℓ², L^{p₁})`
paraboloid decoupling with finite constant `D₁` implies `(ℓ², L^p)` decoupling with constant
`interpDecouplingConst d * D₁ ^ θ`. -/
theorem hasLpDecoupling_paraboloidCap_interp_of_theta {d N : ℕ} (hN : 1 ≤ N)
    {p p₁ D₁ : ℝ≥0∞} (hp₁_ge2 : 2 ≤ p₁) (hp₁_top : p₁ ≠ ∞) (hD₁_top : D₁ ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hdec₁ : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p₁ D₁ volume) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p
      (interpDecouplingConst d * D₁ ^ θ) volume := by
  have hp₁1 : 1 ≤ p₁ := one_le_two.trans hp₁_ge2
  have hp₁0 : p₁ ≠ 0 := (zero_lt_two.trans_le hp₁_ge2).ne'
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq one_le_two hp₁1 (Set.Ioo_subset_Icc_self hθ) hpθ
  have hptop : p ≠ ∞ := by
    intro htop
    exact ENNReal.ofNat_ne_top ((TauCeti.eq_top_iff_of_inv_eq hθ hpθ).1 htop).1
  intro f hf_lp hf_supp
  -- Handle `D₁ = 0` separately
  rcases eq_or_ne D₁ 0 with rfl | _hD₁0
  · have hf_lp₁ : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin N)), MemLp (f k) p₁ volume := fun k _ ↦
      memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hN k) (hf_supp k (by simp)) hp₁1
    have h0 : eLpNorm (∑ k : Fin d → Fin N, f k) p₁ volume = 0 :=
      nonpos_iff_eq_zero.1 ((hdec₁ f hf_lp₁ hf_supp).trans_eq (zero_mul _))
    have hae : (∑ k : Fin d → Fin N, f k) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp₁0).1 h0
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact zero_le
  set C : ℝ≥0∞ := interpDecouplingConst d * D₁ ^ θ
  set W : ℝ≥0∞ := ∫⁻ y, ‖unitReproKernel d y‖ₑ
  have hC_ne_top : C ≠ ∞ := ENNReal.mul_ne_top (interpDecouplingConst_ne_top d)
    (ENNReal.rpow_ne_top_of_nonneg hθ.1.le hD₁_top)
  have hW_ne_top : W ≠ ∞ := ((unitReproKernel d).integrable (μ := volume)).2.ne
  -- Reproducing identity `f k =ᵐ f k ⋆ ψ_k`
  have hrepro : ∀ k : Fin d → Fin N,
      f k =ᵐ[volume] f k ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k := fun k ↦
    ae_eq_convolution_of_fourier_eq_one_bounded (isBounded_paraboloidCap hN k)
      (hf_supp k (Finset.mem_univ k)) (integrable_capReproKernel hN k)
      (continuous_capReproKernel hN k) (bddAbove_norm_capReproKernel hN k)
      (fun ξ hξ ↦ fourier_capReproKernel_eq_one hN k hξ)
  -- Approximate each `f k` in `L^p` by a simple function `u k`
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set Mcard : ℕ := Fintype.card (Fin d → Fin N)
  have hMpos : 0 < Mcard := Fintype.card_pos_iff.2 ⟨fun _ ↦ ⟨0, hN⟩⟩
  set Kscale : ℝ≥0∞ := (Mcard : ℝ≥0∞) * (W + C) + 1
  have hKpos : Kscale ≠ 0 := by simp [Kscale]
  have hKtop : Kscale ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.add_ne_top.2 ⟨hW_ne_top, hC_ne_top⟩), ENNReal.one_ne_top⟩
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / Kscale
  have hδ0 : δ ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hKtop).ne'
  have happrox : ∀ k : Fin d → Fin N,
      ∃ u : SimpleFunc (EuclideanSpace ℝ (Fin (d + 1))) ℂ,
        eLpNorm (f k - (u : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) p volume < δ ∧
        MemLp u p volume := fun k ↦
    (hf_lp k (Finset.mem_univ k)).exists_simpleFunc_eLpNorm_sub_lt hptop hδ0
  choose u hu_lt hu_mem using happrox
  have hsum_ae : (∑ k : Fin d → Fin N, f k) =ᵐ[volume]
      (∑ k : Fin d → Fin N,
        ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          capReproKernel hN k)) +
      (∑ k : Fin d → Fin N,
        ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          capReproKernel hN k)) := by
    have h1 : (∑ k : Fin d → Fin N, f k) =ᵐ[volume]
        ∑ k : Fin d → Fin N, f k ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k := by
      have hae := (Filter.eventually_all.2 hrepro)
      filter_upwards [hae] with x hx
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hx k
    refine h1.trans (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk_int : Integrable (f k) volume := (hf_supp k (Finset.mem_univ k)).1
    have huk_int : Integrable (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) volume :=
      (SimpleFunc.memLp_iff_integrable (zero_lt_one.trans_le hp1).ne' hptop).1 (hu_mem k)
    have hadd := conv_add_of_integrable (hfk_int.sub huk_int) huk_int
      (continuous_capReproKernel hN k) (bddAbove_norm_capReproKernel hN k)
    have hsub : (f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) +
        (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) = f k := sub_add_cancel _ _
    rw [hsub] at hadd
    exact congrFun hadd x
  have herr_le : eLpNorm (∑ k : Fin d → Fin N,
        ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          capReproKernel hN k)) p volume ≤ (Mcard : ℝ≥0∞) * W * δ := by
    calc eLpNorm (∑ k : Fin d → Fin N,
            ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
              capReproKernel hN k)) p volume
        ≤ ∑ k : Fin d → Fin N, eLpNorm
            ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
              capReproKernel hN k) p volume := eLpNorm_sum_le hp1
      _ ≤ ∑ k : Fin d → Fin N, W * δ := Finset.sum_le_sum fun k _ ↦ by
          have h1 : eLpNorm ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
              ⋆[ContinuousLinearMap.mul ℂ ℂ] capReproKernel hN k) p volume ≤
              W * eLpNorm (f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) p volume := by
            simpa only [W, lintegral_enorm_capReproKernel] using
              eLpNorm_conv_le hp1 hptop ((hf_lp k (Finset.mem_univ k)).aestronglyMeasurable.sub
                (u k).aestronglyMeasurable) (continuous_capReproKernel hN k)
          exact h1.trans (mul_le_mul_right (hu_lt k).le W)
      _ = (Mcard : ℝ≥0∞) * W * δ := by simp [Mcard, mul_assoc]
  have hmix_u : finsetLpMixedNorm Finset.univ 2 p
        (fun k ↦ (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume ≤
      finsetLpMixedNorm Finset.univ 2 p f volume + (Mcard : ℝ≥0∞) * δ := by
    have hcoord : ∀ k : Fin d → Fin N,
        eLpNorm (u k) p volume ≤ eLpNorm (f k) p volume + δ := fun k ↦ by
      have htri : eLpNorm (u k) p volume ≤
          eLpNorm (f k) p volume +
            eLpNorm (f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) p volume := by
        calc eLpNorm (u k) p volume
            = eLpNorm (f k + -(f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))) p volume := by
              congr 1; ext x; simp
          _ ≤ eLpNorm (f k) p volume +
                eLpNorm (-(f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))) p volume :=
              eLpNorm_add_le hp1
          _ = eLpNorm (f k) p volume +
                eLpNorm (f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) p volume := by
              rw [eLpNorm_neg]
      exact htri.trans (add_le_add le_rfl (hu_lt k).le)
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hMink := ENNReal.Lp_add_le (s := (Finset.univ : Finset (Fin d → Fin N)))
      (f := fun k ↦ eLpNorm (f k) p volume) (g := fun _ ↦ δ) (p := (2 : ℝ)) one_le_two
    have hl1 : (∑ k : Fin d → Fin N, eLpNorm (u k) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (∑ k : Fin d → Fin N, (eLpNorm (f k) p volume + δ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
      ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow (hcoord k) (by norm_num)) (by norm_num)
    have hδsum : (∑ _k : Fin d → Fin N, δ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ (Mcard : ℝ≥0∞) * δ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one]
      have hM1 : (1 : ℝ≥0∞) ≤ (Mcard : ℝ≥0∞) := by exact_mod_cast hMpos
      have hMle : (Mcard : ℝ≥0∞) ^ ((1 : ℝ) / 2) ≤ (Mcard : ℝ≥0∞) := by
        calc (Mcard : ℝ≥0∞) ^ ((1 : ℝ) / 2) ≤ (Mcard : ℝ≥0∞) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          _ = (Mcard : ℝ≥0∞) := ENNReal.rpow_one _
      exact mul_le_mul_left hMle _
    exact (hl1.trans hMink).trans (add_le_add le_rfl hδsum)
  have hmain := eLpNorm_sum_capConv_le_simple hN hp₁_ge2 hp₁_top hD₁_top hθ hpθ hdec₁ u hu_mem
  have hKδ : ((Mcard : ℝ≥0∞) * W + C * (Mcard : ℝ≥0∞)) * δ ≤ (ε : ℝ≥0∞) := by
    have hle : (Mcard : ℝ≥0∞) * W + C * (Mcard : ℝ≥0∞) ≤ Kscale := by
      calc (Mcard : ℝ≥0∞) * W + C * (Mcard : ℝ≥0∞)
          = (Mcard : ℝ≥0∞) * (W + C) := by ring
        _ ≤ (Mcard : ℝ≥0∞) * (W + C) + 1 := le_self_add
    calc ((Mcard : ℝ≥0∞) * W + C * (Mcard : ℝ≥0∞)) * δ
        ≤ Kscale * ((ε : ℝ≥0∞) / Kscale) := mul_le_mul_left hle _
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hKpos hKtop
  calc eLpNorm (∑ k : Fin d → Fin N, f k) p volume
      = eLpNorm ((∑ k : Fin d → Fin N,
          ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k)) +
        (∑ k : Fin d → Fin N,
          ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k))) p volume := eLpNorm_congr_ae hsum_ae
    _ ≤ eLpNorm (∑ k : Fin d → Fin N,
          ((f k - (u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k)) p volume +
        eLpNorm (∑ k : Fin d → Fin N,
          ((u k : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            capReproKernel hN k)) p volume := eLpNorm_add_le hp1
    _ ≤ (Mcard : ℝ≥0∞) * W * δ +
        C * (finsetLpMixedNorm Finset.univ 2 p f volume + (Mcard : ℝ≥0∞) * δ) :=
        add_le_add herr_le (hmain.trans (mul_le_mul_right hmix_u C))
    _ = C * finsetLpMixedNorm Finset.univ 2 p f volume +
        ((Mcard : ℝ≥0∞) * W + C * (Mcard : ℝ≥0∞)) * δ := by ring
    _ ≤ C * finsetLpMixedNorm Finset.univ 2 p f volume + (ε : ℝ≥0∞) :=
        add_le_add le_rfl hKδ

/-- **Complex `(ℓ², L^p)` interpolation for paraboloid decoupling** for all `2 ≤ p ≤ p₁ < ∞`:
if `D₁ ≥ 1` (or more generally with `max 1 D₁`), `(ℓ², L^{p₁})` paraboloid decoupling with
constant `D₁` transfers to `(ℓ², L^p)` decoupling with constant
`interpDecouplingConst d * max 1 D₁`. -/
theorem hasLpDecoupling_paraboloidCap_interp {d N : ℕ} (hN : 1 ≤ N)
    {p p₁ D₁ : ℝ≥0∞} (hp₂ : 2 ≤ p) (hpp₁ : p ≤ p₁) (hp₁_top : p₁ ≠ ∞) (hD₁_top : D₁ ≠ ∞)
    (hdec₁ : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p₁ D₁ volume) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p
      (interpDecouplingConst d * max 1 D₁) volume := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp_gt2
  · have h2 := hasLpDecoupling_paraboloidCap_two d N
    refine h2.mono_const ?_
    calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ interpDecouplingConst d * max 1 D₁ :=
          mul_le_mul' (one_le_interpDecouplingConst d) (le_max_left 1 D₁)
  rcases eq_or_lt_of_le hpp₁ with rfl | hp_lt
  · refine hdec₁.mono_const ?_
    calc D₁ = 1 * D₁ := (one_mul D₁).symm
      _ ≤ interpDecouplingConst d * max 1 D₁ :=
          mul_le_mul' (one_le_interpDecouplingConst d) (le_max_right 1 D₁)
  obtain ⟨θ, hθ, hpθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo two_ne_zero ⟨hp_gt2, hp_lt⟩
  have hinterp := hasLpDecoupling_paraboloidCap_interp_of_theta hN (hp₂.trans hpp₁) hp₁_top
    hD₁_top hθ hpθ hdec₁
  refine hinterp.mono_const (mul_le_mul_right ?_ _)
  calc D₁ ^ θ ≤ (max 1 D₁) ^ θ := ENNReal.rpow_le_rpow (le_max_right 1 D₁) hθ.1.le
    _ ≤ (max 1 D₁) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 D₁) hθ.2.le
    _ = max 1 D₁ := ENNReal.rpow_one _

end

end MeasureTheory
