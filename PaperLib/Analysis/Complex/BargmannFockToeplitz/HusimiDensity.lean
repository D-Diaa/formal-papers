module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-!
# The Husimi Phase-Space Density and Superlevel Distribution on the Bargmann–Fock Space

For a Gaussian scale parameter `α > 0` and an entire square-integrable function
`f : Complex.BargmannFockSpace α`, this module develops the Husimi phase-space density
`husimiDensity α f z = (α / π) * ‖f z‖ ^ 2 * exp (-α * ‖z‖ ^ 2)` and the analytic and
measure-theoretic properties of its superlevel sets:
1. **Husimi density API**: defines `husimiDensity α f`, proves smoothness (`ContDiff ℝ ∞`), planar
   Lebesgue integrability, mass identity `∫ z, husimiDensity α f z = ‖f‖ ^ 2`, set-integral bridge
   to `Complex.gaussianPlanarMeasure α`, and pointwise reproducing bound `(α / π) * ‖f‖ ^ 2`.
2. **Decay at infinity, compact superlevels, and global maximizer**: proves `C₀(ℂ)` decay along
   `Filter.cocompact ℂ` via Hilbert-basis approximation by `fockMonomial α`, compactness of
   `{z | t ≤ husimiDensity α f z}` for `t > 0`, and global maximum attainment for `f ≠ 0`.
3. **Logarithmic Laplacian and Lebesgue-null positive level sets**: constructs the logarithmic
   gradient vector field `husimiLogGrad α f` on `{z | f z ≠ 0}`, proves
   `Δ (log ∘ husimiDensity α f) z = -4 * α` on `{f ≠ 0}`, and deduces
   `volume {z | husimiDensity α f z = t} = 0` for every `t > 0`.
4. **Superlevel distribution function**: proves finiteness of `{z | t < husimiDensity α f z}` for
   `t > 0`, vanishing above `z_max`, open-band difference identity, strict decrease on `Ioc 0 M`,
   and continuity on `Ioi 0`.

## Main declarations

- `PaperLib.Complex.BargmannFockSpace.husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_def`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_apply`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_zero`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_eq_mul_norm_inner_fockNormKernel_sq`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_nonneg`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_pos_iff`,
  `PaperLib.Complex.BargmannFockSpace.contDiff_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.continuous_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.integrable_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.setIntegral_husimiDensity_eq`,
  `PaperLib.Complex.BargmannFockSpace.integral_husimiDensity_eq_norm_sq`,
  `PaperLib.Complex.BargmannFockSpace.husimiDensity_le_div_pi_mul_norm_sq`
- `PaperLib.Complex.BargmannFockSpace.tendsto_husimiDensity_cocompact`,
  `PaperLib.Complex.BargmannFockSpace.isCompact_husimiDensity_ge`,
  `PaperLib.Complex.BargmannFockSpace.exists_isMaxOn_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.husimiLogGrad`,
  `PaperLib.Complex.BargmannFockSpace.husimiLogGrad_def`,
  `PaperLib.Complex.BargmannFockSpace.contDiffOn_husimiLogGrad`,
  `PaperLib.Complex.BargmannFockSpace.hasFDerivAt_husimiDensity_of_ne_zero`,
  `PaperLib.Complex.BargmannFockSpace.norm_fderiv_husimiDensity_eq`,
  `PaperLib.Complex.BargmannFockSpace.hasFDerivAt_husimiLogGrad`,
  `PaperLib.Complex.BargmannFockSpace.trace_fderiv_husimiLogGrad`,
  `PaperLib.Complex.BargmannFockSpace.laplacian_log_husimiDensity`,
  `PaperLib.Complex.BargmannFockSpace.volume_husimiDensity_eq_zero`
- `PaperLib.Complex.BargmannFockSpace.volume_husimiDensity_gt_lt_top`,
  `PaperLib.Complex.BargmannFockSpace.volume_husimiDensity_gt_ne_top`,
  `PaperLib.Complex.BargmannFockSpace.volume_real_husimiDensity_gt_eq_zero_of_isMaxOn`,
  `PaperLib.Complex.BargmannFockSpace.volume_real_husimiDensity_Ioo_eq_sub`,
  `PaperLib.Complex.BargmannFockSpace.strictAntiOn_volume_real_husimiDensity_gt`,
  `PaperLib.Complex.BargmannFockSpace.continuousOn_volume_real_husimiDensity_gt`

## References

- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform.
  Part I*, Comm. Pure Appl. Math. (1961). DOI: 10.1002/cpa.3160140303.
- E. H. Lieb, *Proof of an entropy conjecture of Wehrl*, Comm. Math. Phys. (1978).
  DOI: 10.1007/bf01940328.
- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
- F. Nicola and P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  Invent. Math. 230 (2022), no. 1, 1–30. DOI: 10.1007/s00222-022-01119-8.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace InnerProductSpace Laplacian
open scoped Real ENNReal ContDiff Gradient Topology ComplexConjugate

namespace PaperLib.Complex.BargmannFockSpace

open _root_.Complex _root_.Complex.BargmannFockSpace

/-! ### 1. Husimi Phase-Space Density and Basic Integrals -/

/-- The Husimi phase-space density `u_α(z) = (α / π) * ‖f z‖ ^ 2 * exp (-α * ‖z‖ ^ 2)` of an
element `f : BargmannFockSpace α` with respect to planar Lebesgue measure. -/
def husimiDensity (α : ℝ) [Fact (0 < α)] (f : BargmannFockSpace α) (z : ℂ) : ℝ :=
  (α / Real.pi) * ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)

/-- Logarithmic gradient vector field `V(z) = 2 * conj (f'(z) / f(z)) - (2 * α) • z` of
`husimiDensity α f` on `{z | f z ≠ 0}`. -/
def husimiLogGrad (α : ℝ) [Fact (0 < α)] (f : BargmannFockSpace α) (z : ℂ) : ℂ :=
  2 * conj (deriv (f : ℂ → ℂ) z / f z) - (2 * α : ℝ) • z

section HusimiTheory

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `PaperLib.Complex.BargmannFockSpace.husimiDensity`. -/
theorem husimiDensity_def (f : BargmannFockSpace α) (z : ℂ) :
    husimiDensity α f z = (α / Real.pi) * ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by rfl

/-- Pointwise evaluation of `PaperLib.Complex.BargmannFockSpace.husimiDensity`. -/
@[simp, grind =] theorem husimiDensity_apply (f : BargmannFockSpace α) (z : ℂ) :
    husimiDensity α f z = (α / Real.pi) * ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by rfl

/-- The Husimi density of `0 : BargmannFockSpace α` vanishes identically. -/
theorem husimiDensity_zero (z : ℂ) : husimiDensity α (0 : BargmannFockSpace α) z = 0 := by
  simp

/-- Representation of `husimiDensity α f z` via the normalized reproducing kernel inner product. -/
theorem husimiDensity_eq_mul_norm_inner_fockNormKernel_sq (f : BargmannFockSpace α) (z : ℂ) :
    husimiDensity α f z = (α / Real.pi) * ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2 := by
  rw [husimiDensity_apply, inner_fockNormKernel_left, norm_mul, _root_.Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc]
  congr 2; congr 1; ring

/-- Nonnegativity of the Husimi density `husimiDensity α f z`. -/
theorem husimiDensity_nonneg (f : BargmannFockSpace α) (z : ℂ) : 0 ≤ husimiDensity α f z := by
  have hpos : 0 < α := hα.out
  rw [husimiDensity_apply]
  positivity

/-- Strict positivity of `husimiDensity α f z` holds if and only if `f z ≠ 0`. -/
theorem husimiDensity_pos_iff (f : BargmannFockSpace α) (z : ℂ) :
    0 < husimiDensity α f z ↔ f z ≠ 0 := by
  have hpos : 0 < α := hα.out
  rw [husimiDensity_apply]
  constructor
  · intro h hz; simp [hz] at h
  · intro hz; positivity

private lemma contDiff_norm_sq_complex : ContDiff ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) =
      fun w : ℂ ↦ (_root_.Complex.reCLM w) ^ 2 + (_root_.Complex.imCLM w) ^ 2 := by
    ext w
    rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    simp [sq]
  rw [heq]
  fun_prop

/-- Smoothness (`C^∞` over `ℝ`) of the Husimi density `husimiDensity α f`. -/
@[fun_prop] theorem contDiff_husimiDensity (f : BargmannFockSpace α) :
    ContDiff ℝ ∞ (husimiDensity α f) := by
  have hf_smooth : ContDiff ℝ ∞ (f : ℂ → ℂ) := f.differentiable.contDiff.restrict_scalars ℝ
  have hfnorm : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖f z‖ ^ 2) := contDiff_norm_sq_complex.comp hf_smooth
  have hexp : ContDiff ℝ ∞ (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_norm_sq_complex)
  change ContDiff ℝ ∞ (fun z : ℂ ↦ (α / Real.pi) * ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
  exact (contDiff_const.mul hfnorm).mul hexp

/-- Continuity of the Husimi density `husimiDensity α f`. -/
@[fun_prop] theorem continuous_husimiDensity (f : BargmannFockSpace α) :
    Continuous (husimiDensity α f) :=
  (contDiff_husimiDensity f).continuous

/-- Planar Lebesgue integrability of `husimiDensity α f`. -/
theorem integrable_husimiDensity (f : BargmannFockSpace α) :
    Integrable (husimiDensity α f) volume := by
  have hpos : 0 < α := hα.out
  refine ((integrable_gaussianPlanarMeasure_iff hpos.le).mp f.integrable_norm_sq).congr
    (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [husimiDensity_apply, smul_eq_mul]
  ring

/-- Set-integral identity relating `husimiDensity α f` against planar Lebesgue `volume` to
`‖f z‖ ^ 2` against `Complex.gaussianPlanarMeasure α`. -/
theorem setIntegral_husimiDensity_eq (f : BargmannFockSpace α) (Ω : Set ℂ) :
    (∫ z in Ω, husimiDensity α f z) = ∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
  have hpos : 0 < α := hα.out
  rw [gaussianPlanarMeasure_def,
    setIntegral_withDensity_eq_setIntegral_toReal_smul' Ω (measurable_gaussianPlanarDensity α)
      (ae_of_all _ (gaussianPlanarDensity_lt_top α))]
  congr 1; ext z
  rw [toReal_gaussianPlanarDensity hpos.le, husimiDensity_apply, smul_eq_mul]
  ring

/-- Total planar Lebesgue integral of `husimiDensity α f` equals `‖f‖ ^ 2`. -/
theorem integral_husimiDensity_eq_norm_sq (f : BargmannFockSpace α) :
    (∫ z : ℂ, husimiDensity α f z) = ‖f‖ ^ 2 := by
  rw [← setIntegral_univ, setIntegral_husimiDensity_eq f univ, setIntegral_univ,
    f.norm_sq_eq_integral]

/-- Pointwise reproducing upper bound `husimiDensity α f z ≤ (α / π) * ‖f‖ ^ 2`. -/
theorem husimiDensity_le_div_pi_mul_norm_sq (f : BargmannFockSpace α) (z : ℂ) :
    husimiDensity α f z ≤ (α / Real.pi) * ‖f‖ ^ 2 := by
  have hpos : 0 < α := hα.out
  rw [husimiDensity_eq_mul_norm_inner_fockNormKernel_sq f z]
  gcongr
  calc ‖⟪fockNormKernel α z, f⟫_ℂ‖
      ≤ ‖fockNormKernel α z‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ := by rw [norm_fockNormKernel, one_mul]

/-! ### 2. Decay at Infinity, Compact Superlevel Sets, and Global Maximizer -/

private lemma tendsto_inner_fockNormKernel_fockMonomial_cocompact (n : ℕ) :
    Tendsto (fun z : ℂ ↦ ⟪fockNormKernel α z, fockMonomial α n⟫_ℂ) (cocompact ℂ) (𝓝 0) := by
  have hpos : 0 < α := hα.out
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlin0 : Tendsto (fun s : ℝ ↦ s ^ n * Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hlin : Tendsto (fun r : ℝ ↦ r ^ n * Real.exp (-(α / 2) * r)) atTop (𝓝 0) := by
    have hmul :=
      (hlin0.comp (tendsto_id.const_mul_atTop (half_pos hpos))).const_mul ((α / 2)⁻¹ ^ n)
    rw [mul_zero] at hmul
    refine hmul.congr fun r ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ (half_pos hpos).ne', neg_mul]
  have hcomp : Tendsto (fun z : ℂ ↦
      Real.sqrt (α ^ n / n.factorial) * (‖z‖ ^ n * Real.exp (-(α / 2) * ‖z‖)))
      (cocompact ℂ) (𝓝 0) := by
    simpa using (hlin.comp tendsto_norm_cocompact_atTop).const_mul (Real.sqrt (α ^ n / n.factorial))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcomp
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  rw [inner_fockNormKernel_left, fockMonomial_apply, mul_assoc, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ Real.exp (-(α / 2) * ‖z‖) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith
  gcongr

private lemma tendsto_inner_fockNormKernel_cocompact (f : BargmannFockSpace α) :
    Tendsto (fun z : ℂ ↦ ⟪fockNormKernel α z, f⟫_ℂ) (cocompact ℂ) (𝓝 0) := by
  let b := fockMonomialBasis α
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp (b.hasSum_repr f) (ε / 2) (half_pos hε)).exists
  let p : BargmannFockSpace α := ∑ n ∈ F, (b.repr f n) • b n
  have hfp : ‖f - p‖ < ε / 2 := by simpa [p, dist_eq_norm'] using hF
  have hp_lim : Tendsto (fun z : ℂ ↦ ⟪fockNormKernel α z, p⟫_ℂ) (cocompact ℂ) (𝓝 0) := by
    have hsum : (fun z : ℂ ↦ ⟪fockNormKernel α z, p⟫_ℂ) =
        fun z : ℂ ↦ ∑ n ∈ F, (b.repr f n) * ⟪fockNormKernel α z, fockMonomial α n⟫_ℂ := by
      ext z; simp [p, b, inner_sum, inner_smul_right]
    rw [hsum]
    clear p hfp hsum hF
    induction F using Finset.cons_induction with
    | empty => simp
    | cons n s hn ih =>
      simp_rw [Finset.sum_cons]
      simpa using ((tendsto_inner_fockNormKernel_fockMonomial_cocompact (α := α) n).const_mul
        (b.repr f n)).add ih
  filter_upwards [Metric.tendsto_nhds.mp hp_lim (ε / 2) (half_pos hε)] with z hz
  rw [dist_zero_right] at hz ⊢
  calc ‖⟪fockNormKernel α z, f⟫_ℂ‖
      = ‖⟪fockNormKernel α z, f - p⟫_ℂ + ⟪fockNormKernel α z, p⟫_ℂ‖ := by
        rw [← inner_add_right, sub_add_cancel]
    _ ≤ ‖⟪fockNormKernel α z, f - p⟫_ℂ‖ + ‖⟪fockNormKernel α z, p⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖fockNormKernel α z‖ * ‖f - p‖ + ‖⟪fockNormKernel α z, p⟫_ℂ‖ := by
        gcongr; exact norm_inner_le_norm _ _
    _ = ‖f - p‖ + ‖⟪fockNormKernel α z, p⟫_ℂ‖ := by rw [norm_fockNormKernel, one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hfp hz
    _ = ε := add_halves ε

/-- `C₀(ℂ)` decay at infinity of the Husimi density: `husimiDensity α f z → 0` along
`Filter.cocompact ℂ`. -/
theorem tendsto_husimiDensity_cocompact (f : BargmannFockSpace α) :
    Tendsto (husimiDensity α f) (cocompact ℂ) (𝓝 0) := by
  have h := ((tendsto_inner_fockNormKernel_cocompact f).norm.pow 2).const_mul (α / Real.pi)
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero] at h
  exact h.congr fun z ↦ (husimiDensity_eq_mul_norm_inner_fockNormKernel_sq f z).symm

/-- For every `t > 0`, the closed superlevel set `{z : ℂ | t ≤ husimiDensity α f z}` is compact.
-/
theorem isCompact_husimiDensity_ge (f : BargmannFockSpace α) {t : ℝ} (ht : 0 < t) :
    IsCompact {z : ℂ | t ≤ husimiDensity α f z} := by
  have hev : ∀ᶠ z in cocompact ℂ, husimiDensity α f z < t :=
    (tendsto_husimiDensity_cocompact f).eventually (Iio_mem_nhds ht)
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hev
  refine hK.of_isClosed_subset (isClosed_le continuous_const (continuous_husimiDensity f)) ?_
  intro z hz
  by_contra hzK
  have hlt : husimiDensity α f z < t := by simpa using hsub hzK
  have hge : t ≤ husimiDensity α f z := hz
  linarith

/-- Every nonzero `f : BargmannFockSpace α` attains a strictly positive global maximum of its
Husimi density `husimiDensity α f` on `ℂ`. -/
theorem exists_isMaxOn_husimiDensity {f : BargmannFockSpace α} (hf : f ≠ 0) :
    ∃ z_max : ℂ, IsMaxOn (husimiDensity α f) univ z_max ∧ 0 < husimiDensity α f z_max := by
  have hex : ∃ z₀ : ℂ, 0 < husimiDensity α f z₀ := by
    by_contra! hle
    have hzero : husimiDensity α f = 0 :=
      funext fun z ↦ le_antisymm (hle z) (husimiDensity_nonneg f z)
    have hnorm : ‖f‖ ^ 2 = 0 := by
      rw [← integral_husimiDensity_eq_norm_sq f, hzero, Pi.zero_def, integral_zero]
    exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  obtain ⟨z₀, hz₀⟩ := hex
  let K : Set ℂ := {z : ℂ | husimiDensity α f z₀ ≤ husimiDensity α f z}
  have hz₀K : z₀ ∈ K := by simp [K]
  obtain ⟨z_max, hzK, hmaxK⟩ := (isCompact_husimiDensity_ge f hz₀).exists_isMaxOn ⟨z₀, hz₀K⟩
    (continuous_husimiDensity f).continuousOn
  have hzK_le : husimiDensity α f z₀ ≤ husimiDensity α f z_max := hzK
  refine ⟨z_max, fun z _ ↦ ?_, hz₀.trans_le hzK_le⟩
  by_cases hz : z ∈ K
  · exact hmaxK hz
  · have hlt : husimiDensity α f z < husimiDensity α f z₀ := not_le.mp hz
    exact hlt.le.trans hzK_le

/-! ### 3. Logarithmic Gradient, Laplacian `-4 * α`, and Null Positive Level Sets -/

/-- Definitional equation for `PaperLib.Complex.BargmannFockSpace.husimiLogGrad`. -/
theorem husimiLogGrad_def (f : BargmannFockSpace α) (z : ℂ) :
    husimiLogGrad α f z = 2 * conj (deriv (f : ℂ → ℂ) z / f z) - (2 * α : ℝ) • z := by rfl

private lemma contDiff_deriv_coe (f : BargmannFockSpace α) :
    ContDiff ℂ ∞ (deriv (f : ℂ → ℂ)) := by
  simpa using (f.differentiable.contDiff (n := ∞)).iterate_deriv 1

private lemma differentiable_deriv_coe (f : BargmannFockSpace α) :
    Differentiable ℂ (deriv (f : ℂ → ℂ)) :=
  (contDiff_deriv_coe f).differentiable (by simp)

/-- Smoothness (`C^∞` over `ℝ`) of `husimiLogGrad α f` on `{z : ℂ | f z ≠ 0}`. -/
theorem contDiffOn_husimiLogGrad (f : BargmannFockSpace α) :
    ContDiffOn ℝ ∞ (husimiLogGrad α f) {z : ℂ | f z ≠ 0} := by
  have hf_c : ContDiff ℂ ∞ (f : ℂ → ℂ) := f.differentiable.contDiff
  have hquot : ContDiffOn ℂ ∞ (fun z : ℂ ↦ deriv (f : ℂ → ℂ) z / f z) {z : ℂ | f z ≠ 0} :=
    (contDiff_deriv_coe f).contDiffOn.div hf_c.contDiffOn fun _ hz ↦ hz
  have hconj : ContDiffOn ℝ ∞ (fun z : ℂ ↦ conj (deriv (f : ℂ → ℂ) z / f z)) {z : ℂ | f z ≠ 0} :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hquot.restrict_scalars ℝ)
  exact (contDiffOn_const.mul hconj).sub
    ((contDiffOn_const (c := (2 * α : ℝ))).smul contDiffOn_id)

private lemma hasFDerivAt_holomorphic_real {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HasFDerivAt g (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight (deriv g z)) z := by
  refine (hg.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext h
  rw [hg.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- Real Fréchet derivative of `husimiDensity α f` at any point where `f z ≠ 0`. -/
theorem hasFDerivAt_husimiDensity_of_ne_zero (f : BargmannFockSpace α) {z : ℂ} (hfz : f z ≠ 0) :
    HasFDerivAt (husimiDensity α f)
      (husimiDensity α f z • innerSL ℝ (husimiLogGrad α f z)) z := by
  have hf_fderiv := hasFDerivAt_holomorphic_real (f.differentiable z)
  have hfnorm : HasFDerivAt (fun w : ℂ ↦ ‖f w‖ ^ 2)
      ((2 • innerSL ℝ (f z)).comp
        (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight (deriv (f : ℂ → ℂ) z))) z :=
    (hasStrictFDerivAt_norm_sq (f z)).hasFDerivAt.comp z hf_fderiv
  have hq : HasFDerivAt (fun w : ℂ ↦ -α * ‖w‖ ^ 2) ((-α) • (2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-α)
  have hexp : HasFDerivAt (fun w : ℂ ↦ Real.exp (-α * ‖w‖ ^ 2))
      (Real.exp (-α * ‖z‖ ^ 2) • ((-α) • (2 • innerSL ℝ z))) z := hq.exp
  have hprod : HasFDerivAt (husimiDensity α f) _ z :=
    (hfnorm.const_mul (α / Real.pi)).mul hexp
  refine hprod.congr_fderiv ?_
  ext h
  have h1 : ⟪f z, h * deriv (f : ℂ → ℂ) z⟫_ℝ =
      ‖f z‖ ^ 2 * ⟪conj (deriv (f : ℂ → ℂ) z / f z), h⟫_ℝ := by
    have hfz2 : ((‖f z‖ ^ 2 : ℝ) : ℂ) = conj (f z) * f z := by
      rw [Complex.ofReal_pow, Complex.conj_mul']
    have hc : conj (f z) * (h * deriv (f : ℂ → ℂ) z) =
        ((‖f z‖ ^ 2 : ℝ) : ℂ) * (deriv (f : ℂ → ℂ) z / f z * h) := by
      rw [hfz2]
      field_simp [hfz]
    have hre := congrArg Complex.re hc
    rw [Complex.re_ofReal_mul] at hre
    simpa [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc] using hre
  simp only [husimiDensity_apply, husimiLogGrad, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, inner_sub_left, inner_smul_left]
  have h2m : (2 : ℂ) * conj (deriv (f : ℂ → ℂ) z / f z) =
      (2 : ℝ) • conj (deriv (f : ℂ → ℂ) z / f z) := by
    rw [Complex.real_smul]; norm_num
  rw [h2m, inner_smul_left, h1]
  simp only [conj_trivial]
  ring

/-- Operator norm identity `‖fderiv ℝ (husimiDensity α f) z‖ = husimiDensity α f z * ‖V z‖`
on `{z : ℂ | f z ≠ 0}`. -/
theorem norm_fderiv_husimiDensity_eq (f : BargmannFockSpace α) {z : ℂ} (hfz : f z ≠ 0) :
    ‖fderiv ℝ (husimiDensity α f) z‖ = husimiDensity α f z * ‖husimiLogGrad α f z‖ := by
  have hdual : innerSL ℝ (husimiLogGrad α f z) = toDual ℝ ℂ (husimiLogGrad α f z) := rfl
  rw [(hasFDerivAt_husimiDensity_of_ne_zero f hfz).fderiv, norm_smul,
    Real.norm_of_nonneg (husimiDensity_nonneg f z), hdual, (toDual ℝ ℂ).norm_map]

/-- Real Fréchet derivative of `husimiLogGrad α f` at any point where `f z ≠ 0`. -/
theorem hasFDerivAt_husimiLogGrad (f : BargmannFockSpace α) {z : ℂ} (hfz : f z ≠ 0) :
    HasFDerivAt (husimiLogGrad α f)
      ((2 : ℝ) • (Complex.conjCLE.toContinuousLinearMap.comp
          (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight
            (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z))) -
        (2 * α : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z :=
    (differentiable_deriv_coe f z).div (f.differentiable z) hfz
  have hg_fderiv := hasFDerivAt_holomorphic_real hg_diff
  have hconj : HasFDerivAt (fun w : ℂ ↦ conj (deriv (f : ℂ → ℂ) w / f w))
      (Complex.conjCLE.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight
          (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z))) z :=
    Complex.conjCLE.hasFDerivAt.comp z hg_fderiv
  have h2 : HasFDerivAt (fun w : ℂ ↦ 2 * conj (deriv (f : ℂ → ℂ) w / f w))
      ((2 : ℝ) • (Complex.conjCLE.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight
          (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z)))) z := by
    refine (hconj.const_smul (2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.smul_apply, Complex.real_smul]; norm_num
  exact h2.sub ((hasFDerivAt_id z).const_smul (2 * α : ℝ))

/-- Constant negative divergence `LinearMap.trace ℝ ℂ (fderiv ℝ (husimiLogGrad α f) z) = -4 * α`
at every point where `f z ≠ 0`. -/
theorem trace_fderiv_husimiLogGrad (f : BargmannFockSpace α) {z : ℂ} (hfz : f z ≠ 0) :
    LinearMap.trace ℝ ℂ (fderiv ℝ (husimiLogGrad α f) z : ℂ →ₗ[ℝ] ℂ) = -4 * α := by
  let L : ℂ →L[ℝ] ℂ :=
    (2 : ℝ) • (Complex.conjCLE.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).smulRight
          (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z))) -
      (2 * α : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hfL : fderiv ℝ (husimiLogGrad α f) z = L := (hasFDerivAt_husimiLogGrad f hfz).fderiv
  rw [hfL, LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  have hb0 : Complex.orthonormalBasisOneI 0 = 1 := by simp [Complex.coe_orthonormalBasisOneI]
  have hb1 : Complex.orthonormalBasisOneI 1 = I := by simp [Complex.coe_orthonormalBasisOneI]
  rw [hb0, hb1]
  change ⟪(1 : ℂ), L 1⟫_ℝ + ⟪I, L I⟫_ℝ = -4 * α
  dsimp only [L]
  have h1 : L 1 = 2 * conj (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z) - (2 * α : ℝ) := by
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hI : L I =
      2 * conj (deriv (fun w : ℂ ↦ deriv (f : ℂ → ℂ) w / f w) z * I) - (2 * α : ℝ) • I := by
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      smul_eq_mul, mul_comm]
  rw [h1, hI, Complex.inner, Complex.inner]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, map_mul, Complex.conj_I, mul_neg, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.real_smul, Complex.neg_re, Complex.neg_im, neg_zero]
  ring

/-- Away from the zeros of `f`, the planar Laplacian of `log ∘ husimiDensity α f` is identically
equal to `-4 * α`. -/
theorem laplacian_log_husimiDensity (f : BargmannFockSpace α) {z : ℂ} (hfz : f z ≠ 0) :
    Δ (fun w : ℂ ↦ Real.log (husimiDensity α f w)) z = -4 * α := by
  have hopen : IsOpen {w : ℂ | f w ≠ 0} := isOpen_ne_fun f.continuous continuous_const
  have hfderiv_eq : fderiv ℝ (fun w : ℂ ↦ Real.log (husimiDensity α f w)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ innerSL ℝ (husimiLogGrad α f w) := by
    filter_upwards [hopen.mem_nhds hfz] with w hfw
    have hu_pos : 0 < husimiDensity α f w := (husimiDensity_pos_iff f w).mpr hfw
    have hlog : HasFDerivAt (fun ζ : ℂ ↦ Real.log (husimiDensity α f ζ))
        ((husimiDensity α f w)⁻¹ • (husimiDensity α f w • innerSL ℝ (husimiLogGrad α f w))) w :=
      (Real.hasDerivAt_log hu_pos.ne').comp_hasFDerivAt w
        (hasFDerivAt_husimiDensity_of_ne_zero f hfw)
    rw [smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul] at hlog
    exact hlog.fderiv
  have hV_diff : DifferentiableAt ℝ (husimiLogGrad α f) z :=
    (hasFDerivAt_husimiLogGrad f hfz).differentiableAt
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun w : ℂ ↦ Real.log (husimiDensity α f w))) z :=
    (((toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp z
      hV_diff).congr_of_eventuallyEq hfderiv_eq)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd_diff]
  have h1 : (fun w : ℂ ↦ fderiv ℝ (fun ζ : ℂ ↦ Real.log (husimiDensity α f ζ)) w 1) =ᶠ[𝓝 z]
      fun w : ℂ ↦ ⟪husimiLogGrad α f w, (1 : ℂ)⟫_ℝ :=
    hfderiv_eq.mono fun w hw ↦ by
      change (fderiv ℝ (fun ζ : ℂ ↦ Real.log (husimiDensity α f ζ)) w) 1 =
        innerSL ℝ (husimiLogGrad α f w) 1
      rw [hw]
  have hI : (fun w : ℂ ↦ fderiv ℝ (fun ζ : ℂ ↦ Real.log (husimiDensity α f ζ)) w I) =ᶠ[𝓝 z]
      fun w : ℂ ↦ ⟪husimiLogGrad α f w, I⟫_ℝ :=
    hfderiv_eq.mono fun w hw ↦ by
      change (fderiv ℝ (fun ζ : ℂ ↦ Real.log (husimiDensity α f ζ)) w) I =
        innerSL ℝ (husimiLogGrad α f w) I
      rw [hw]
  rw [h1.fderiv_eq, hI.fderiv_eq]
  have hd1 : fderiv ℝ (fun w : ℂ ↦ ⟪husimiLogGrad α f w, (1 : ℂ)⟫_ℝ) z 1 =
      ⟪(1 : ℂ), fderiv ℝ (husimiLogGrad α f) z 1⟫_ℝ := by
    have hfun : (fun w : ℂ ↦ ⟪husimiLogGrad α f w, (1 : ℂ)⟫_ℝ) =
        ⇑(innerSL ℝ (1 : ℂ)) ∘ husimiLogGrad α f := by
      ext w; exact real_inner_comm (1 : ℂ) _
    rw [hfun, ((innerSL ℝ (1 : ℂ)).hasFDerivAt.comp z hV_diff.hasFDerivAt).fderiv]; rfl
  have hdI : fderiv ℝ (fun w : ℂ ↦ ⟪husimiLogGrad α f w, I⟫_ℝ) z I =
      ⟪I, fderiv ℝ (husimiLogGrad α f) z I⟫_ℝ := by
    have hfun : (fun w : ℂ ↦ ⟪husimiLogGrad α f w, I⟫_ℝ) =
        ⇑(innerSL ℝ I) ∘ husimiLogGrad α f := by
      ext w; exact real_inner_comm I _
    rw [hfun, ((innerSL ℝ I).hasFDerivAt.comp z hV_diff.hasFDerivAt).fderiv]; rfl
  rw [hd1, hdI, ← trace_fderiv_husimiLogGrad f hfz,
    LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  have hb0 : Complex.orthonormalBasisOneI 0 = 1 := by simp [Complex.coe_orthonormalBasisOneI]
  have hb1 : Complex.orthonormalBasisOneI 1 = I := by simp [Complex.coe_orthonormalBasisOneI]
  rw [hb0, hb1]; rfl

/-- Every strictly positive level set `{z : ℂ | husimiDensity α f z = t}` (`t > 0`) has planar
Lebesgue measure zero. -/
theorem volume_husimiDensity_eq_zero (f : BargmannFockSpace α) {t : ℝ} (ht : 0 < t) :
    volume {z : ℂ | husimiDensity α f z = t} = 0 := by
  let U : Opens ℂ := ⟨{z : ℂ | f z ≠ 0}, isOpen_ne_fun f.continuous continuous_const⟩
  have hsub : {z : ℂ | husimiDensity α f z = t} ⊆ (U : Set ℂ) := fun z hz ↦
    (husimiDensity_pos_iff f z).mp (hz ▸ ht)
  have hu_ae := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn (mu := volume) (Omega := U)
    ((contDiff_husimiDensity f).of_le (by simp)).contDiffOn t
  have hV_c1 : ContDiffOn ℝ 1 (husimiLogGrad α f) U :=
    (contDiffOn_husimiLogGrad f).of_le (by simp)
  have hre_ae := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn (mu := volume) (Omega := U)
    (w := fun w : ℂ ↦ (husimiLogGrad α f w).re)
    (Complex.reCLM.contDiff.comp_contDiffOn hV_c1) 0
  have him_ae := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn (mu := volume) (Omega := U)
    (w := fun w : ℂ ↦ (husimiLogGrad α f w).im)
    (Complex.imCLM.contDiff.comp_contDiffOn hV_c1) 0
  have hae : ∀ᵐ z ∂volume.restrict (U : Set ℂ), husimiDensity α f z ≠ t := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hu_ae, hre_ae, him_ae]
      with z hzU hgu hgre hgim hzt
    have hgrad_u : ∇ (husimiDensity α f) z = husimiDensity α f z • husimiLogGrad α f z := by
      apply (toDual ℝ ℂ).injective
      rw [toDual_gradient, (hasFDerivAt_husimiDensity_of_ne_zero f hzU).fderiv, map_smul]; rfl
    have hVz : husimiLogGrad α f z = 0 := by
      have h0 := hgu hzt
      rw [hgrad_u, hzt, smul_eq_zero] at h0
      exact h0.resolve_left ht.ne'
    have hfre : fderiv ℝ (fun w : ℂ ↦ (husimiLogGrad α f w).re) z = 0 := by
      rw [← toDual_gradient, hgre (by simp [hVz]), map_zero]
    have hfim : fderiv ℝ (fun w : ℂ ↦ (husimiLogGrad α f w).im) z = 0 := by
      rw [← toDual_gradient, hgim (by simp [hVz]), map_zero]
    have hVd : DifferentiableAt ℝ (husimiLogGrad α f) z :=
      (hasFDerivAt_husimiLogGrad f hzU).differentiableAt
    have hfV : fderiv ℝ (husimiLogGrad α f) z = 0 := by
      ext h
      apply Complex.ext
      · have hcomp := (Complex.reCLM.hasFDerivAt.comp z hVd.hasFDerivAt).fderiv
        exact DFunLike.congr_fun (hcomp.symm.trans hfre) h
      · have hcomp := (Complex.imCLM.hasFDerivAt.comp z hVd.hasFDerivAt).fderiv
        exact DFunLike.congr_fun (hcomp.symm.trans hfim) h
    have htr := trace_fderiv_husimiLogGrad f hzU
    rw [hfV, ContinuousLinearMap.toLinearMap_zero, map_zero] at htr
    have hpos : 0 < α := hα.out
    linarith
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hae
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with z hz hzt
  exact hz (hsub hzt) hzt

/-! ### 4. Superlevel Distribution Finiteness, Strict Decrease, and Continuity -/

/-- Every strict superlevel set `{z : ℂ | t < husimiDensity α f z}` (`t > 0`) has finite planar
Lebesgue measure. -/
theorem volume_husimiDensity_gt_lt_top (f : BargmannFockSpace α) {t : ℝ} (ht : 0 < t) :
    volume {z : ℂ | t < husimiDensity α f z} < (∞ : ℝ≥0∞) :=
  (measure_mono fun _ hz ↦ (mem_ofPred_eq.mp hz).le).trans_lt
    (isCompact_husimiDensity_ge f ht).measure_lt_top

/-- Non-infinity of `volume {z : ℂ | t < husimiDensity α f z}` for `t > 0`. -/
theorem volume_husimiDensity_gt_ne_top (f : BargmannFockSpace α) {t : ℝ} (ht : 0 < t) :
    volume {z : ℂ | t < husimiDensity α f z} ≠ (∞ : ℝ≥0∞) :=
  (volume_husimiDensity_gt_lt_top f ht).ne

/-- Above any global maximum `z_max` of `husimiDensity α f`, the strict superlevel measure vanishes.
-/
theorem volume_real_husimiDensity_gt_eq_zero_of_isMaxOn (f : BargmannFockSpace α) {z_max : ℂ}
    (hmax : IsMaxOn (husimiDensity α f) univ z_max) {t : ℝ}
    (ht : husimiDensity α f z_max ≤ t) :
    volume.real {z : ℂ | t < husimiDensity α f z} = 0 := by
  have hemp : {z : ℂ | t < husimiDensity α f z} = ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hmax (mem_univ z)).trans ht
  rw [hemp, measureReal_empty]

/-- Planar Lebesgue measure of an open Husimi level band `{z | a < u z ∧ u z < b}` (`0 < a < b`)
equals the difference of strict superlevel measures. -/
theorem volume_real_husimiDensity_Ioo_eq_sub (f : BargmannFockSpace α) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    volume.real {z : ℂ | a < husimiDensity α f z ∧ husimiDensity α f z < b} =
      volume.real {z : ℂ | a < husimiDensity α f z} -
        volume.real {z : ℂ | b < husimiDensity α f z} := by
  let u := husimiDensity α f
  have hb : 0 < b := ha.trans hab
  let Bnd : Set ℂ := {z | a < u z ∧ u z < b}
  let Eqb : Set ℂ := {z | u z = b}
  let Gtb : Set ℂ := {z | b < u z}
  have hBnd_m : MeasurableSet Bnd :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet.inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const).measurableSet
  have hEqb_m : MeasurableSet Eqb :=
    (isClosed_eq (continuous_husimiDensity f) continuous_const).measurableSet
  have hGtb_m : MeasurableSet Gtb :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  have hpart : {z : ℂ | a < u z} = Bnd ∪ (Eqb ∪ Gtb) := by
    ext z; simp only [Bnd, Eqb, Gtb, mem_ofPred_eq, mem_union]
    refine ⟨fun hza ↦ ?_, ?_⟩
    · rcases lt_trichotomy (u z) b with hlt | heq | hgt
      · exact Or.inl ⟨hza, hlt⟩
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr hgt)
    · rintro (⟨hza, -⟩ | rfl | hgt); exacts [hza, hab, hab.trans hgt]
  have hdisj1 : Disjoint Bnd (Eqb ∪ Gtb) := Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases hz2 with hz2 | hz2
    · exact (hz1.2 : u _ < b).ne hz2
    · exact ((hz1.2 : u _ < b).trans hz2).false
  have hdisj2 : Disjoint Eqb Gtb :=
    Set.disjoint_left.mpr fun _ (hz1 : u _ = b) (hz2 : b < u _) ↦ hz2.ne' hz1
  have hvol : volume {z : ℂ | a < u z} = volume Bnd + volume Gtb := by
    rw [hpart, measure_union hdisj1 (hEqb_m.union hGtb_m), measure_union hdisj2 hGtb_m,
      volume_husimiDensity_eq_zero f hb, zero_add]
  have hBnd_fin : volume Bnd ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (volume_husimiDensity_gt_ne_top f ha) (measure_mono fun _ hz ↦ hz.1)
  have hreal := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_add hBnd_fin (volume_husimiDensity_gt_ne_top f hb)] at hreal
  simpa only [measureReal_def, u, Bnd, Gtb] using eq_sub_of_add_eq hreal.symm

/-- Strict monotonicity (`StrictAntiOn`) of `t ↦ volume.real {z : ℂ | t < husimiDensity α f z}` on
`Ioc 0 (husimiDensity α f z_max)` for any reference point `z_max : ℂ`. -/
theorem strictAntiOn_volume_real_husimiDensity_gt (f : BargmannFockSpace α) (z_max : ℂ) :
    StrictAntiOn (fun t : ℝ ↦ volume.real {z : ℂ | t < husimiDensity α f z})
      (Ioc 0 (husimiDensity α f z_max)) := by
  intro a ha b hb hab
  let u := husimiDensity α f
  have hmid_pos : 0 < (a + b) / 2 := by linarith [ha.1]
  have hev : ∀ᶠ z in cocompact ℂ, u z < (a + b) / 2 :=
    (tendsto_husimiDensity_cocompact f).eventually (Iio_mem_nhds hmid_pos)
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball z_max
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 ≤ r := by positivity
  have hnotK : z_max + (r : ℂ) ∉ K := fun hzK ↦ by
    have hlt : dist (z_max + (r : ℂ)) z_max < R := hR hzK
    rw [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hr_pos] at hlt
    linarith [le_max_left R 0]
  have hur : u (z_max + (r : ℂ)) < (a + b) / 2 := by simpa [u] using hsub hnotK
  have hu0 : (a + b) / 2 < u (z_max + ((0 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_zero, add_zero]
    linarith [hb.2]
  have hγ_cont : ContinuousOn (fun s : ℝ ↦ u (z_max + (s : ℂ))) (Icc 0 r) :=
    ((continuous_husimiDensity f).comp
      (continuous_const.add Complex.continuous_ofReal)).continuousOn
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc' hr_pos hγ_cont ⟨hur.le, hu0.le⟩
  let Bnd : Set ℂ := {z : ℂ | a < u z ∧ u z < b}
  have hBnd_open : IsOpen Bnd :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const)
  have hBnd_ne : Bnd.Nonempty := ⟨z_max + (s : ℂ), by simp [Bnd, hs_eq]; constructor <;> linarith⟩
  have hBnd_pos : 0 < volume Bnd := hBnd_open.measure_pos volume hBnd_ne
  have hBnd_fin : volume Bnd ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (volume_husimiDensity_gt_ne_top f ha.1) (measure_mono fun _ hz ↦ hz.1)
  have hreal_pos : 0 < volume.real Bnd := ENNReal.toReal_pos hBnd_pos.ne' hBnd_fin
  have hsub_eq := volume_real_husimiDensity_Ioo_eq_sub f ha.1 hab
  linarith

/-- Continuity of the superlevel distribution `t ↦ volume.real {z : ℂ | t < husimiDensity α f z}`
on `Ioi 0`. -/
theorem continuousOn_volume_real_husimiDensity_gt (f : BargmannFockSpace α) :
    ContinuousOn (fun t : ℝ ↦ volume.real {z : ℂ | t < husimiDensity α f z}) (Ioi 0) := by
  let u := husimiDensity α f
  let μ : ℝ → ℝ := fun t ↦ volume.real {z : ℂ | t < u z}
  have hanti : AntitoneOn μ (Ioi 0) := fun x hx _ _ hxy ↦
    measureReal_mono (fun _ hz ↦ hxy.trans_lt hz) (volume_husimiDensity_gt_ne_top f hx)
  refine fun t₀ ht₀ ↦ (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  have ht₀_pos : 0 < t₀ := ht₀
  let s : ℕ → ℝ := fun n ↦ t₀ + 1 / ((n : ℝ) + 1)
  have hs_mono : Monotone fun n ↦ {z : ℂ | s n < u z} := fun i j hij _ hz ↦ by
    have hle : s j ≤ s i := by dsimp only [s]; gcongr
    exact hle.trans_lt hz
  have hs_union : (⋃ n : ℕ, {z : ℂ | s n < u z}) = {z : ℂ | t₀ < u z} := by
    ext z; simp only [mem_iUnion, mem_ofPred_eq, s]
    refine ⟨fun ⟨n, hn⟩ ↦ (lt_add_of_pos_right t₀ (by positivity)).trans hn, fun hz ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    exact ⟨n, by linarith⟩
  have hs_lim : Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ t₀)) := by
    have hm := tendsto_measure_iUnion_atTop (μ := volume) hs_mono
    rw [hs_union] at hm
    exact (ENNReal.tendsto_toReal (volume_husimiDensity_gt_ne_top f ht₀_pos)).comp hm
  let r : ℕ → ℝ := fun n ↦ t₀ - (t₀ / 2) / ((n : ℝ) + 1)
  have hr_pos : ∀ n, t₀ / 2 ≤ r n := fun n ↦ by
    have hle : (t₀ / 2) / ((n : ℝ) + 1) ≤ t₀ / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [r]; linarith
  have hr_anti : Antitone fun n ↦ {z : ℂ | r n < u z} := fun i j hij _ hz ↦ by
    have hle : r i ≤ r j := by dsimp only [r]; gcongr
    exact hle.trans_lt hz
  have hr_inter : (⋂ n : ℕ, {z : ℂ | r n < u z}) = {z : ℂ | t₀ ≤ u z} := by
    ext z; simp only [mem_iInter, mem_ofPred_eq, r]
    refine ⟨fun hz ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun hz n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ (half_pos ht₀_pos))
      have h1 : (t₀ / 2) / ((n : ℝ) + 1) < δ := by
        have hm := mul_lt_mul_of_pos_left hn (half_pos ht₀_pos)
        rwa [mul_div_cancel₀ _ (half_pos ht₀_pos).ne', mul_one_div] at hm
      linarith [hz n]
    · have hpos_sub : 0 < (t₀ / 2) / ((n : ℝ) + 1) := by positivity
      linarith
  have hge_vol : volume {z : ℂ | t₀ ≤ u z} = volume {z : ℂ | t₀ < u z} := by
    have hunion : {z : ℂ | t₀ ≤ u z} = {z : ℂ | t₀ < u z} ∪ {z : ℂ | u z = t₀} := by
      ext z; simp [le_iff_lt_or_eq, eq_comm]
    rw [hunion,
      measure_union (Set.disjoint_left.mpr fun _ (h1 : t₀ < u _) (h2 : u _ = t₀) ↦ h1.ne' h2)
        (isClosed_eq (continuous_husimiDensity f) continuous_const).measurableSet,
      volume_husimiDensity_eq_zero f ht₀_pos, add_zero]
  have hr_lim : Tendsto (fun n ↦ μ (r n)) atTop (𝓝 (μ t₀)) := by
    have hm := tendsto_measure_iInter_atTop (μ := volume)
      (fun _ ↦
        (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet.nullMeasurableSet)
      hr_anti ⟨0, volume_husimiDensity_gt_ne_top f ((half_pos ht₀_pos).trans_le (hr_pos 0))⟩
    rw [hr_inter, hge_vol] at hm
    exact (ENNReal.tendsto_toReal (volume_husimiDensity_gt_ne_top f ht₀_pos)).comp hm
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_nhds.mp hs_lim ε hε).exists
  obtain ⟨n₂, hn₂⟩ := (Metric.tendsto_nhds.mp hr_lim ε hε).exists
  rw [Real.dist_eq] at hn₁ hn₂
  let δ : ℝ := min (s n₁ - t₀) (t₀ - r n₂)
  have hδ1 : 0 < s n₁ - t₀ := by dsimp only [s]; simp only [add_sub_cancel_left]; positivity
  have hδ2 : 0 < t₀ - r n₂ := by dsimp only [r]; simp only [sub_sub_cancel]; positivity
  have hδ : 0 < δ := lt_min hδ1 hδ2
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have htr : r n₂ < t := by linarith [min_le_right (s n₁ - t₀) (t₀ - r n₂), (abs_lt.mp ht).1]
  have hts : t < s n₁ := by linarith [min_le_left (s n₁ - t₀) (t₀ - r n₂), (abs_lt.mp ht).2]
  have hr_mem : r n₂ ∈ Ioi (0 : ℝ) := (half_pos ht₀_pos).trans_le (hr_pos n₂)
  have ht_mem : t ∈ Ioi (0 : ℝ) := (mem_Ioi.mp hr_mem).trans htr
  have hle1 : μ (s n₁) ≤ μ t := hanti ht_mem ((mem_Ioi.mp ht_mem).trans hts) hts.le
  have hle2 : μ t ≤ μ (r n₂) := hanti hr_mem ht_mem htr.le
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hn₁).1], by linarith [(abs_lt.mp hn₂).2]⟩

end HusimiTheory

end PaperLib.Complex.BargmannFockSpace
