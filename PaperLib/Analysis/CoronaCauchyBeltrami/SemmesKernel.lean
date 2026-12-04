module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesPompeiu
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Global Beurling Identity and Off-Support Kernel Representation

This module establishes the global Beurling operator identities needed for the trace-convergence
argument in `SemmesTrace`:

1. **Elementary Cauchy-squared real-line integrals**:
   `∫ x : ℝ, ((x - u) ^ 2 + v ^ 2)⁻¹ = π / |v|` and
   `∫ x : ℝ, (‖(x : ℂ) + y * I - w‖ ^ 2)⁻¹ = π / |y - w.im|`.
2. **Differentiation of the Cauchy transform away from the support**:
   if `f ∈ L¹(volume)` vanishes a.e. outside `S` and `d ≤ ‖w₀ - z‖` for all `z ∈ S`, then
   `HasDerivAt (TauCeti.cauchyTransform f) (-(π : ℂ)⁻¹ * ∫ z, ((w₀ - z) ^ 2)⁻¹ * f z) w₀`,
   with the corresponding `O(1 / ‖w‖)` and `O(1 / ‖w‖²)` decay bounds outside `closedBall 0 (2R)`.
3. **Global Beurling identity for compact Beltrami solutions**:
   `TauCeti.beurlingL2 ℂ (∂̄ ρ) = ∂ ρ - 1` in `L²(volume)`.
4. **Off-support kernel representation for `beurlingL2`**:
   if `f ∈ L²(volume)` vanishes a.e. outside a bounded set `S ⊆ closedBall 0 R`, then on every
   measurable set `U` at distance `≥ d > 0` from `S`,
   `(TauCeti.beurlingL2 ℂ (hf.toLp f)) z =ᵐ -(π : ℂ)⁻¹ * ∫ w, ((z - w) ^ 2)⁻¹ * f w`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace Complex

open PaperLib.Complex

/-! ### 1. Elementary Real-Line Poisson and Cauchy-Squared Integrals -/

section PoissonIntegrals

/-- Exact real-line integral `∫ x : ℝ, ((x - u) ^ 2 + v ^ 2)⁻¹ = π / |v|` for `v ≠ 0`. -/
theorem integrable_and_integral_inv_add_sq (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ ((x - u) ^ 2 + v ^ 2)⁻¹) volume ∧
      ∫ x : ℝ, ((x - u) ^ 2 + v ^ 2)⁻¹ = Real.pi / |v| := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hinv_ne : v⁻¹ ≠ 0 := inv_ne_zero hv
  have hbase : Integrable (fun t : ℝ ↦ (1 + (v⁻¹ * t) ^ 2)⁻¹) volume :=
    integrable_inv_one_add_mul_sq hinv_ne
  have heq : ∀ t : ℝ, (t ^ 2 + v ^ 2)⁻¹ = (v ^ 2)⁻¹ * (1 + (v⁻¹ * t) ^ 2)⁻¹ := fun t ↦ by
    have : t ^ 2 + v ^ 2 = v ^ 2 * (1 + (v⁻¹ * t) ^ 2) := by
      field_simp [hv]
      ring
    rw [this, mul_inv]
  have h0_int : Integrable (fun t : ℝ ↦ (t ^ 2 + v ^ 2)⁻¹) volume := by
    have : (fun t : ℝ ↦ (t ^ 2 + v ^ 2)⁻¹) = fun t ↦ (v ^ 2)⁻¹ * (1 + (v⁻¹ * t) ^ 2)⁻¹ :=
      funext heq
    rw [this]
    exact hbase.const_mul (v ^ 2)⁻¹
  have hshift_int : Integrable (fun x : ℝ ↦ ((x - u) ^ 2 + v ^ 2)⁻¹) volume :=
    h0_int.comp_sub_right u
  refine ⟨hshift_int, ?_⟩
  have hval0 : ∫ t : ℝ, (t ^ 2 + v ^ 2)⁻¹ = Real.pi / |v| := by
    have hfun : (fun t : ℝ ↦ (t ^ 2 + v ^ 2)⁻¹) = fun t ↦ (v ^ 2)⁻¹ * (1 + (v⁻¹ * t) ^ 2)⁻¹ :=
      funext heq
    rw [hfun, integral_const_mul, integral_univ_inv_one_add_mul_sq v⁻¹, abs_inv]
    have habs : 0 < |v| := abs_pos.mpr hv
    have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [hsq]
    field_simp [habs.ne']
  rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ (t ^ 2 + v ^ 2)⁻¹) u]
  exact hval0

/-- Exact horizontal-line integral of `‖(x + y * I) - w‖⁻²` for `y ≠ w.im`. -/
theorem integrable_and_integral_norm_sub_sq_inv (w : ℂ) {y : ℝ} (hy : y ≠ w.im) :
    Integrable (fun x : ℝ ↦ (‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2)⁻¹) volume ∧
      ∫ x : ℝ, (‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2)⁻¹ = Real.pi / |y - w.im| := by
  have heq : ∀ x : ℝ, ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2 = (x - w.re) ^ 2 + (y - w.im) ^ 2 :=
    fun x ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
  have hfun : (fun x : ℝ ↦ (‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2)⁻¹) =
      fun x : ℝ ↦ ((x - w.re) ^ 2 + (y - w.im) ^ 2)⁻¹ := funext fun x ↦ by rw [heq x]
  rw [hfun]
  exact integrable_and_integral_inv_add_sq w.re (sub_ne_zero.mpr hy)

end PoissonIntegrals

/-! ### 2. Differentiation and Decay Bounds of the Cauchy Transform Away from Support -/

section CauchyTransformExterior

/-- Outside a set `S` carrying `f ∈ L¹(volume)` (up to null sets), `TauCeti.cauchyTransform f` is
complex-differentiable with derivative `-(π : ℂ)⁻¹ * ∫ z, ((w₀ - z) ^ 2)⁻¹ * f z`. -/
theorem hasDerivAt_cauchyTransform_of_ae_support_subset {f : ℂ → ℂ} (hf : Integrable f volume)
    {S : Set ℂ} (hsupp : ∀ᵐ z : ℂ ∂volume, z ∉ S → f z = 0)
    {w₀ : ℂ} {d : ℝ} (hd : 0 < d) (hsep : ∀ z ∈ S, d ≤ ‖w₀ - z‖) :
    HasDerivAt (TauCeti.cauchyTransform f)
      (-(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, ((w₀ - z) ^ 2)⁻¹ * f z) w₀ := by
  let F : ℂ → ℂ → ℂ := fun w z ↦ (w - z)⁻¹ * f z
  let F' : ℂ → ℂ → ℂ := fun w z ↦ -((w - z) ^ 2)⁻¹ * f z
  let r : ℝ := d / 2
  have hr : 0 < r := half_pos hd
  have hdist : ∀ w ∈ ball w₀ r, ∀ z ∈ S, d / 2 ≤ ‖w - z‖ := fun w hw z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := hsep z hz
    have htri : ‖w₀ - z‖ ≤ ‖w₀ - w‖ + ‖w - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w₀ - w) (w - z)
    rw [norm_sub_rev w₀ w] at htri
    simp only [r] at hw
    linarith
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
    refine Eventually.of_forall fun w ↦ ?_
    exact ((measurable_const.sub measurable_id).inv).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume := by
    refine (hf.norm.const_mul d⁻¹).mono'
      (((measurable_const.sub measurable_id).inv).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with z hz
    by_cases hzS : z ∈ S
    · simp only [F, norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (hsep z hzS)) (norm_nonneg _)
    · simp only [F, hz hzS, mul_zero, norm_zero]
      positivity
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume :=
    (((measurable_const.sub measurable_id).pow_const 2).inv.neg).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hbound_int : Integrable (fun z : ℂ ↦ (2 / d) ^ 2 * ‖f z‖) volume :=
    hf.norm.const_mul ((2 / d) ^ 2)
  have hbound : ∀ᵐ z : ℂ ∂volume, ∀ w ∈ ball w₀ r, ‖F' w z‖ ≤ (2 / d) ^ 2 * ‖f z‖ := by
    filter_upwards [hsupp] with z hz w hw
    by_cases hzS : z ∈ S
    · have hge : d / 2 ≤ ‖w - z‖ := hdist w hw z hzS
      simp only [F', norm_mul, norm_neg, norm_inv, norm_pow]
      have hsq : (d / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by gcongr
      have hinv : (‖w - z‖ ^ 2)⁻¹ ≤ (2 / d) ^ 2 := by
        have h1 : (‖w - z‖ ^ 2)⁻¹ ≤ ((d / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
        have h2 : ((d / 2) ^ 2)⁻¹ = (2 / d) ^ 2 := by field_simp [hd.ne']
        exact h1.trans_eq h2
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · simp only [F', hz hzS, mul_zero, norm_zero]
      positivity
  have hdiff : ∀ᵐ z : ℂ ∂volume, ∀ w ∈ ball w₀ r, HasDerivAt (fun x ↦ F x z) (F' w z) w := by
    filter_upwards [hsupp] with z hz w hw
    by_cases hzS : z ∈ S
    · have hne : w - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hd) (hdist w hw z hzS))
      have hd1 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-((w - z) ^ 2)⁻¹) w := by
        have hsub : HasDerivAt (fun x : ℂ ↦ x - z) 1 w := (hasDerivAt_id w).sub_const z
        convert hsub.inv hne using 1
        ring
      exact hd1.mul_const (f z)
    · have h0 : f z = 0 := hz hzS
      simp only [F, F', h0, mul_zero]
      exact hasDerivAt_const w (0 : ℂ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hr) hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hneg : ∫ z : ℂ, F' w₀ z = -∫ z : ℂ, ((w₀ - z) ^ 2)⁻¹ * f z := by
    have : F' w₀ = fun z ↦ -(((w₀ - z) ^ 2)⁻¹ * f z) := funext fun z ↦ by simp [F']
    rw [this, integral_neg]
  have hT_eq : TauCeti.cauchyTransform f = fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z : ℂ, F w z :=
    funext fun w ↦ by rw [TauCeti.cauchyTransform_apply]; rfl
  rw [hT_eq]
  have hsc := hmain.const_mul (Real.pi : ℂ)⁻¹
  rw [hneg, mul_neg, ← neg_mul] at hsc
  exact hsc

/-- `O(1 / ‖w‖)` decay bound for `TauCeti.cauchyTransform f` outside `closedBall 0 (2 * R)`. -/
theorem norm_cauchyTransform_le_of_ae_support_closedBall {f : ℂ → ℂ} (hf : Integrable f volume)
    {R : ℝ} (hsupp : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R → f z = 0)
    {w : ℂ} (hw_pos : 0 < ‖w‖) (hw : 2 * R ≤ ‖w‖) :
    ‖TauCeti.cauchyTransform f w‖ ≤ 2 * Real.pi⁻¹ * (∫ z : ℂ, ‖f z‖) / ‖w‖ := by
  rw [TauCeti.cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hle_ae : ∀ᵐ z : ℂ ∂volume, ‖(w - z)⁻¹ • f z‖ ≤ (2 / ‖w‖) * ‖f z‖ := by
    filter_upwards [hsupp] with z hz
    by_cases hm : z ∈ closedBall (0 : ℂ) R
    · rw [mem_closedBall_zero_iff] at hm
      have hge : ‖w‖ / 2 ≤ ‖w - z‖ := by
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
        linarith
      rw [smul_eq_mul, norm_mul, norm_inv]
      have hinv : ‖w - z‖⁻¹ ≤ 2 / ‖w‖ := by
        have h1 : ‖w - z‖⁻¹ ≤ (‖w‖ / 2)⁻¹ := inv_anti₀ (half_pos hw_pos) hge
        have h2 : (‖w‖ / 2)⁻¹ = 2 / ‖w‖ := by field_simp [hw_pos.ne']
        exact h1.trans_eq h2
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · rw [hz hm, smul_zero, norm_zero]
      positivity
  have hint_bd : ‖∫ z : ℂ, (w - z)⁻¹ • f z‖ ≤ (2 / ‖w‖) * ∫ z : ℂ, ‖f z‖ := by
    calc ‖∫ z : ℂ, (w - z)⁻¹ • f z‖
        ≤ ∫ z : ℂ, (2 / ‖w‖) * ‖f z‖ :=
          norm_integral_le_of_norm_le (hf.norm.const_mul (2 / ‖w‖)) hle_ae
      _ = (2 / ‖w‖) * ∫ z : ℂ, ‖f z‖ := integral_const_mul _ _
  calc Real.pi⁻¹ * ‖∫ z : ℂ, (w - z)⁻¹ • f z‖
      ≤ Real.pi⁻¹ * ((2 / ‖w‖) * ∫ z : ℂ, ‖f z‖) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = 2 * Real.pi⁻¹ * (∫ z : ℂ, ‖f z‖) / ‖w‖ := by ring

/-- `O(1 / ‖w‖²)` decay bound for `deriv (TauCeti.cauchyTransform f)` outside
`closedBall 0 (2 * R)`. -/
theorem norm_deriv_cauchyTransform_le_of_ae_support_closedBall {f : ℂ → ℂ}
    (hf : Integrable f volume) {R : ℝ}
    (hsupp : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R → f z = 0)
    {w : ℂ} (hw_pos : 0 < ‖w‖) (hw : 2 * R ≤ ‖w‖) :
    ‖deriv (TauCeti.cauchyTransform f) w‖ ≤ 4 * Real.pi⁻¹ * (∫ z : ℂ, ‖f z‖) / ‖w‖ ^ 2 := by
  have hsep : ∀ z ∈ closedBall (0 : ℂ) R, ‖w‖ / 2 ≤ ‖w - z‖ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    linarith
  have hd := hasDerivAt_cauchyTransform_of_ae_support_subset hf hsupp (half_pos hw_pos) hsep
  rw [hd.deriv, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hle_ae : ∀ᵐ z : ℂ ∂volume, ‖((w - z) ^ 2)⁻¹ * f z‖ ≤ (4 / ‖w‖ ^ 2) * ‖f z‖ := by
    filter_upwards [hsupp] with z hz
    by_cases hm : z ∈ closedBall (0 : ℂ) R
    · have hge : ‖w‖ / 2 ≤ ‖w - z‖ := hsep z hm
      rw [norm_mul, norm_inv, norm_pow]
      have hsq : (‖w‖ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by gcongr
      have hinv : (‖w - z‖ ^ 2)⁻¹ ≤ 4 / ‖w‖ ^ 2 := by
        have h1 : (‖w - z‖ ^ 2)⁻¹ ≤ ((‖w‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
        have h2 : ((‖w‖ / 2) ^ 2)⁻¹ = 4 / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']; ring
        exact h1.trans_eq h2
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · rw [hz hm, mul_zero, norm_zero]
      positivity
  have hint_bd : ‖∫ z : ℂ, ((w - z) ^ 2)⁻¹ * f z‖ ≤ (4 / ‖w‖ ^ 2) * ∫ z : ℂ, ‖f z‖ := by
    calc ‖∫ z : ℂ, ((w - z) ^ 2)⁻¹ * f z‖
        ≤ ∫ z : ℂ, (4 / ‖w‖ ^ 2) * ‖f z‖ :=
          norm_integral_le_of_norm_le (hf.norm.const_mul (4 / ‖w‖ ^ 2)) hle_ae
      _ = (4 / ‖w‖ ^ 2) * ∫ z : ℂ, ‖f z‖ := integral_const_mul _ _
  calc Real.pi⁻¹ * ‖∫ z : ℂ, ((w - z) ^ 2)⁻¹ * f z‖
      ≤ Real.pi⁻¹ * ((4 / ‖w‖ ^ 2) * ∫ z : ℂ, ‖f z‖) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = 4 * Real.pi⁻¹ * (∫ z : ℂ, ‖f z‖) / ‖w‖ ^ 2 := by ring

end CauchyTransformExterior

/-! ### 3. Global Beurling Identity for Compact Beltrami Solutions -/

section GlobalBeurlingIdentity

/-- **Global `L²` Beurling identity for a compact Beltrami solution**: for `ν := ∂̄ ρ`,
both `ν` and `∂ ρ - 1` belong to `L²(volume)`, and `beurlingL2 ℂ ν = ∂ ρ - 1` in `L²(volume)`. -/
theorem beurlingL2_planarWirtingerDerivBar_beltrami {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) :
    ∃ (hν : MemLp (planarWirtingerDerivBar (ρ : ℂ → ℂ)) 2 volume)
      (hdz : MemLp (fun z : ℂ ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) 2 volume),
      TauCeti.beurlingL2 ℂ (hν.toLp (planarWirtingerDerivBar (ρ : ℂ → ℂ))) =
        hdz.toLp (fun z : ℂ ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) := by
  let ν : ℂ → ℂ := planarWirtingerDerivBar (ρ : ℂ → ℂ)
  let u : ℂ → ℂ := fun z ↦ ρ z - z
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hp : 1 < p := hG.1
  have h2p_pos : 0 < 2 * p := by linarith
  have h2p_gt2 : 2 < 2 * p := by linarith
  obtain ⟨R, hR⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_ν : Function.support ν ⊆ closedBall (0 : ℂ) R' := by
    intro w hw
    by_contra hnot
    have hnot_tsupp : w ∉ tsupport μ := fun hmem ↦
      hnot (closedBall_subset_closedBall (le_max_left R 1) (hR hmem))
    have hdiffC : DifferentiableAt ℂ (ρ : ℂ → ℂ) w :=
      hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hnot_tsupp)
    exact hw (planarWirtingerDerivBar_of_differentiableAt hdiffC)
  have hu_eq : u = TauCeti.cauchyTransform ν := funext fun z ↦ by
    have hrep := beltrami_eq_id_add_cauchyTransform hρ hG z
    simp only [u, ν]
    linear_combination hrep
  have hdz_loc_int : ∀ S_R : ℝ, 0 < S_R →
      IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ ^ 2)
        (closedBall (0 : ℂ) S_R) volume := fun S_R hSR ↦ by
    have hsub : closedBall (0 : ℂ) S_R ⊆ axisSquare (0 : ℂ) (2 * S_R) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_axisSquare_iff, sub_zero]
      exact ⟨(Complex.abs_re_le_norm z).trans (by linarith),
        (Complex.abs_im_le_norm z).trans (by linarith)⟩
    have hw_2p := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG
      (0 : ℂ) (2 * S_R)
    have hmeas_dz : Measurable (planarWirtingerDeriv (ρ : ℂ → ℂ)) := by
      have heq : planarWirtingerDeriv (ρ : ℂ → ℂ) = fun z ↦
          (2 : ℂ)⁻¹ * (fderiv ℝ (ρ : ℂ → ℂ) z 1 - I * fderiv ℝ (ρ : ℂ → ℂ) z I) :=
        funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
      rw [heq]
      have hm1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
      have hmI := (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
      exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
    have hmem2p : MemLp (planarWirtingerDeriv (ρ : ℂ → ℂ)) (ENNReal.ofReal (2 * p))
        (volume.restrict (closedBall (0 : ℂ) S_R)) := by
      refine (integrable_norm_rpow_iff hmeas_dz.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr h2p_pos).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal h2p_pos.le]
      exact hw_2p.mono_set hsub
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) S_R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * p) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal h2p_gt2.le
    exact (hmem2p.mono_exponent hle).norm.integrable_sq
  have hν_meas : AEStronglyMeasurable ν volume :=
    (measurable_planarWirtingerDerivBar (ρ : ℂ → ℂ)).aestronglyMeasurable
  have hν_mem2 : MemLp ν 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hν_meas).mpr ?_
    have hind : Integrable ((closedBall (0 : ℂ) R').indicator
        (fun z : ℂ ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (hdz_loc_int R' hR'_pos)
    refine hind.mono' (hν_meas.norm.pow 2) ?_
    filter_upwards [hρ.ae_planarWirtingerDerivBar_eq,
      hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : z ∈ closedBall (0 : ℂ) R'
    · rw [indicator_of_mem hz]
      simp only [ν]
      rw [hbel, norm_mul]
      have h1 : ‖μ z‖ * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ ≤
          ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ := by
        have := mul_le_mul_of_nonneg_right (hμ.trans hk.lt_one.le)
          (norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z))
        simpa using this
      exact pow_le_pow_left₀
        (mul_nonneg (norm_nonneg (μ z)) (norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z))) h1 2
    · rw [indicator_of_notMem hz]
      have h0 : ν z = 0 := by
        by_contra hne
        exact hz (hsupp_ν hne)
      simp [h0]
  have hν_int : Integrable ν volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn ν (closedBall (0 : ℂ) R') volume :=
      (hν_mem2.restrict _).integrable one_le_two
    have hind : Integrable ((closedBall (0 : ℂ) R').indicator ν) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr h1
    refine hind.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ closedBall (0 : ℂ) R'
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      symm
      by_contra hne
      exact hz (hsupp_ν hne)
  have hν_ae_supp : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R' → ν z = 0 :=
    Eventually.of_forall fun z hz ↦ by
      by_contra hne
      exact hz (hsupp_ν hne)
  have hm_dz : Measurable (planarWirtingerDeriv (ρ : ℂ → ℂ)) := by
    have heq : planarWirtingerDeriv (ρ : ℂ → ℂ) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ (ρ : ℂ → ℂ) z 1 - I * fderiv ℝ (ρ : ℂ → ℂ) z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    have hm1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
      (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    have hmI := (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
      (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
  have hdz_sub_eq_out : ∀ z : ℂ, 2 * R' ≤ ‖z‖ →
      planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1 = deriv (TauCeti.cauchyTransform ν) z := by
    intro z hz
    have hnot_tsupp : z ∉ tsupport μ := fun hmem ↦ by
      have hm := hR hmem
      rw [mem_closedBall_zero_iff] at hm
      linarith [le_max_left R 1]
    have hdiff_ρ : DifferentiableAt ℂ (ρ : ℂ → ℂ) z :=
      hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hnot_tsupp)
    have hdiff_u : DifferentiableAt ℂ u z := hdiff_ρ.sub differentiableAt_id
    rw [planarWirtingerDeriv_of_differentiableAt hdiff_ρ, ← hu_eq]
    have hd : HasDerivAt u (deriv (ρ : ℂ → ℂ) z - 1) z :=
      hdiff_ρ.hasDerivAt.sub (hasDerivAt_id z)
    exact hd.deriv.symm
  have hdz_mem2 : MemLp (fun z : ℂ ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) volume :=
      (hm_dz.sub measurable_const).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    set B := closedBall (0 : ℂ) (2 * R')
    have hin : IntegrableOn
        (fun z : ℂ ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ ^ 2) B volume := by
      have h1 := hdz_loc_int (2 * R') (by positivity)
      have hc : IntegrableOn (fun _ : ℂ ↦ (2 : ℝ)) B volume :=
        integrableOn_const measure_closedBall_lt_top.ne
      refine ((h1.const_mul 2).add hc).mono' (hmeas.norm.pow 2).restrict
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le (planarWirtingerDeriv (ρ : ℂ → ℂ) z) 1
      rw [norm_one] at htri
      change ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ ^ 2 ≤
        2 * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ ^ 2 + 2
      nlinarith [norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z),
        norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1),
        sq_nonneg (‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ - 1)]
    have hout : IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ ^ 2)
        Bᶜ volume := by
      set M_d : ℝ := 4 * Real.pi⁻¹ * ∫ w : ℂ, ‖ν w‖
      have hMd_nn : 0 ≤ M_d := by
        have : 0 ≤ ∫ w : ℂ, ‖ν w‖ := integral_nonneg fun _ ↦ norm_nonneg _
        positivity
      have hjb : Integrable (fun z : ℂ ↦ ((1 : ℝ) + ‖z‖ ^ 2) ^ ((-4 : ℝ) / 2)) volume := by
        have hlt : (Module.finrank ℝ ℂ : ℝ) < 4 := by rw [Complex.finrank_real_complex]; norm_num
        exact integrable_rpow_neg_one_add_norm_sq hlt
      refine (hjb.integrableOn.const_mul (4 * M_d ^ 2)).mono' (hmeas.norm.pow 2).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz
      have hbd := norm_deriv_cauchyTransform_le_of_ae_support_closedBall hν_int
        hν_ae_supp hz_pos hz.le
      rw [Real.norm_of_nonneg (sq_nonneg _), hdz_sub_eq_out z hz.le]
      have hsq_bd : ‖deriv (TauCeti.cauchyTransform ν) z‖ ^ 2 ≤ M_d ^ 2 / ‖z‖ ^ 4 := by
        have h1 : ‖deriv (TauCeti.cauchyTransform ν) z‖ ^ 2 ≤ (M_d / ‖z‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
        calc ‖deriv (TauCeti.cauchyTransform ν) z‖ ^ 2 ≤ (M_d / ‖z‖ ^ 2) ^ 2 := h1
          _ = M_d ^ 2 / ‖z‖ ^ 4 := by ring
      have h1_le_z2 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [le_max_right R 1]
      have hinv4 : (‖z‖ ^ 4)⁻¹ ≤ 4 * ((1 : ℝ) + ‖z‖ ^ 2) ^ ((-4 : ℝ) / 2) := by
        have hexp : ((1 : ℝ) + ‖z‖ ^ 2) ^ ((-4 : ℝ) / 2) = (((1 : ℝ) + ‖z‖ ^ 2) ^ 2)⁻¹ := by
          norm_num
        rw [hexp]
        have hden : (1 + ‖z‖ ^ 2) ^ 2 ≤ 4 * ‖z‖ ^ 4 := by nlinarith
        have hpos1 : 0 < ‖z‖ ^ 4 := by positivity
        have hpos2 : 0 < (1 + ‖z‖ ^ 2) ^ 2 := by positivity
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have hdiv : 1 ≤ 4 * ‖z‖ ^ 4 / (1 + ‖z‖ ^ 2) ^ 2 := (one_le_div hpos2).mpr hden
        calc 1 ≤ 4 * ‖z‖ ^ 4 / (1 + ‖z‖ ^ 2) ^ 2 := hdiv
          _ = 4 * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖z‖ ^ 4 := by ring
      calc ‖deriv (TauCeti.cauchyTransform ν) z‖ ^ 2
          ≤ M_d ^ 2 / ‖z‖ ^ 4 := hsq_bd
        _ = M_d ^ 2 * (‖z‖ ^ 4)⁻¹ := div_eq_mul_inv _ _
        _ ≤ M_d ^ 2 * (4 * ((1 : ℝ) + ‖z‖ ^ 2) ^ ((-4 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hinv4 (sq_nonneg _)
        _ = 4 * M_d ^ 2 * ((1 : ℝ) + ‖z‖ ^ 2) ^ ((-4 : ℝ) / 2) := by ring
    rw [← integrableOn_univ, ← union_compl_self B]
    exact hin.union hout
  -- Cutoff approximation: `w_n = χ_n • u` with `R_n = 2 * R' + n + 1`.
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_sm : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M_b, hMb⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (hb_sm.continuous_fderiv (by simp)).continuousOn
  set C_b : ℝ := max M_b 0
  have hCb_nn : 0 ≤ C_b := le_max_right _ _
  have hfd_b_le : ∀ z : ℂ, ‖fderiv ℝ (b : ℂ → ℝ) z‖ ≤ C_b := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) 2
    · exact (hMb z hz).trans (le_max_left _ _)
    · have hzero : (b : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen (closedBall (0 : ℂ) 2)ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hz] with y hy
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
        exact b.zero_of_le_dist (by simpa [dist_eq_norm] using hy.le)
      rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hCb_nn
  set M_u : ℝ := 2 * Real.pi⁻¹ * ∫ w : ℂ, ‖ν w‖
  have hMu_nn : 0 ≤ M_u := by
    have : 0 ≤ ∫ w : ℂ, ‖ν w‖ := integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hwk_ρ : TauCeti.HasWeakFDerivOn volume ⊤ (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) :=
    hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn
  have hwk_id : TauCeti.HasWeakFDerivOn volume ⊤ (fun z : ℂ ↦ z)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
    have hfderiv_id : fderiv ℝ (fun z : ℂ ↦ z) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ :=
      funext fun z ↦ (hasFDerivAt_id z).fderiv
    have hloc : LocallyIntegrableOn (fderiv ℝ (fun z : ℂ ↦ z)) (⊤ : Opens ℂ) volume := by
      rw [hfderiv_id]
      exact continuousOn_const.locallyIntegrableOn isOpen_univ.measurableSet
    have h := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
      hloc fun z _ ↦ differentiableAt_id
    rwa [hfderiv_id] at h
  have hwk_u : TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) := by
    have hsub := hwk_ρ.sub hwk_id
    refine (hsub.congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv ?_
    have hdiff_ae := hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
    rw [Measure.restrict_univ] at hdiff_ae
    filter_upwards [ae_restrict_of_ae hdiff_ae] with z hz
    simp only [Pi.sub_apply]
    exact (hz.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv.symm
  have hdiff_u_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z = fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ ∧
      planarWirtingerDeriv u z = planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1 ∧
      planarWirtingerDerivBar u z = ν z := by
    have hdiff_ae := hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
    rw [Measure.restrict_univ] at hdiff_ae
    filter_upwards [hdiff_ae] with z hz
    have hdu : DifferentiableAt ℝ u z := hz.sub differentiableAt_id
    have hfd : fderiv ℝ u z = fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ :=
      (hz.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
    refine ⟨hdu, hfd, ?_, ?_⟩
    · rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd]
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq]
      ring_nf; rw [Complex.I_sq]; ring
    · simp only [ν]
      rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hfd]
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq]
      ring_nf; rw [Complex.I_sq]; ring
  let Rn : ℕ → ℝ := fun n ↦ 2 * R' + (n : ℝ) + 1
  have hRn_pos : ∀ n : ℕ, 0 < Rn n := fun n ↦ by simp only [Rn]; positivity
  have hRn_ge : ∀ n : ℕ, 2 * R' ≤ Rn n := fun n ↦ by
    simp only [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let χ : ℕ → ℂ → ℝ := fun n z ↦ b ((Rn n)⁻¹ • z)
  let w : ℕ → ℂ → ℂ := fun n z ↦ χ n z • u z
  have hχ_sm : ∀ n : ℕ, ContDiff ℝ ∞ (χ n) := fun n ↦
    hb_sm.comp (contDiff_id.const_smul (Rn n)⁻¹)
  have hχ_one : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ Rn n → χ n z = 1 := fun n z hz ↦ by
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hRn_pos n).le)]
    exact (inv_mul_le_iff₀ (hRn_pos n)).mpr (by simpa [b] using hz)
  have hχ_zero : ∀ (n : ℕ) (z : ℂ), 2 * Rn n ≤ ‖z‖ → χ n z = 0 := fun n z hz ↦ by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hRn_pos n).le)]
    exact (le_inv_mul_iff₀ (hRn_pos n)).mpr (by linarith)
  have hχ_01 : ∀ (n : ℕ) (z : ℂ), 0 ≤ χ n z ∧ χ n z ≤ 1 := fun n z ↦
    ⟨b.nonneg, b.le_one⟩
  have hχ_fderiv_norm : ∀ (n : ℕ) (z : ℂ), ‖fderiv ℝ (χ n) z‖ ≤ C_b / Rn n := fun n z ↦ by
    have hsm : HasFDerivAt (fun x : ℂ ↦ (Rn n)⁻¹ • x)
        ((Rn n)⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul (Rn n)⁻¹
    have hcomp := ((hb_sm.differentiable (by simp) _).hasFDerivAt).comp z hsm
    rw [show χ n = (b : ℂ → ℝ) ∘ fun x : ℂ ↦ (Rn n)⁻¹ • x from rfl, hcomp.fderiv]
    calc ‖(fderiv ℝ (b : ℂ → ℝ) ((Rn n)⁻¹ • z)).comp ((Rn n)⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
        ≤ ‖fderiv ℝ (b : ℂ → ℝ) ((Rn n)⁻¹ • z)‖ * ‖(Rn n)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_b * (Rn n)⁻¹ := by
          have h1 : ‖(Rn n)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ (Rn n)⁻¹ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hRn_pos n).le)]
            exact mul_le_of_le_one_right (inv_nonneg.mpr (hRn_pos n).le)
              ContinuousLinearMap.norm_id_le
          exact mul_le_mul (hfd_b_le _) h1 (norm_nonneg _) hCb_nn
      _ = C_b / Rn n := div_eq_mul_inv _ _
  have hχ_fderiv_zero_in : ∀ (n : ℕ) (z : ℂ), ‖z‖ < Rn n → fderiv ℝ (χ n) z = 0 := fun n z hz ↦ by
    have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with y hy
      rw [mem_ball, dist_zero_right] at hy
      exact hχ_one n y hy.le
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hχ_fderiv_zero_out : ∀ (n : ℕ) (z : ℂ), 2 * Rn n < ‖z‖ → fderiv ℝ (χ n) z = 0 :=
    fun n z hz ↦ by
      have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen (closedBall (0 : ℂ) (2 * Rn n))ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds (by simpa [mem_closedBall_zero_iff] using hz)] with y hy
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
        exact hχ_zero n y hy.le
      rw [hev.fderiv_eq, fderiv_const_apply]
  -- For each `n`, prove `w n ∈ W^{1,2}(ℂ)` and compute its `L²` errors.
  have hbeurl_n : ∀ n : ℕ, ∃ (hb : MemLp (planarWirtingerDerivBar (w n)) 2 volume)
      (hd : MemLp (planarWirtingerDeriv (w n)) 2 volume),
      TauCeti.beurlingL2 ℂ (hb.toLp (planarWirtingerDerivBar (w n))) =
        hd.toLp (planarWirtingerDeriv (w n)) ∧
      ‖hb.toLp (planarWirtingerDerivBar (w n)) - hν_mem2.toLp ν‖ ≤
        (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n ∧
      (∀ᵐ z : ℂ ∂volume,
        ‖planarWirtingerDeriv (w n) z - (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖ ≤
          (closedBall (0 : ℂ) (2 * Rn n)).indicator (fun _ ↦ C_b * M_u / (Rn n) ^ 2) z) := by
    intro n
    have hw_cont : Continuous (w n) := (hχ_sm n).continuous.smul (ρ.continuous.sub continuous_id)
    have hw_cpt : HasCompactSupport (w n) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * Rn n)) fun z hz ↦ by
        rw [mem_closedBall_zero_iff, not_le] at hz
        simp [w, hχ_zero n z hz.le]
    have hw_mem2 : MemLp (w n) 2 volume := hw_cont.memLp_of_hasCompactSupport hw_cpt
    have hfd_w_ae : ∀ᵐ z : ℂ ∂volume,
        fderiv ℝ (w n) z = (fderiv ℝ (χ n) z).smulRight (u z) + χ n z • fderiv ℝ u z := by
      filter_upwards [hdiff_u_ae] with z hz
      have h1 := ((hχ_sm n).differentiable (by simp) z).hasFDerivAt
      exact (h1.smul hz.1.hasFDerivAt).fderiv.trans (add_comm _ _)
    have hwk_w : TauCeti.HasWeakFDerivOn volume ⊤ (w n) (fderiv ℝ (w n)) := by
      have hprod := hasWeakFDerivOn_smul_of_contDiff (hχ_sm n) hwk_u
      exact hprod.congr_ae_deriv (ae_restrict_of_ae (hfd_w_ae.mono fun _ h ↦ h.symm))
    have hsmul0 : ∀ v : ℂ, ContinuousLinearMap.smulRight (0 : ℂ →L[ℝ] ℝ) v = 0 := fun v ↦ by
      ext x; simp
    have herr_pt : ∀ z : ℂ,
        ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ ≤
          (closedBall (0 : ℂ) (2 * Rn n)).indicator (fun _ ↦ C_b * M_u / (Rn n) ^ 2) z := by
      intro z
      by_cases hlt : ‖z‖ < Rn n
      · rw [hχ_fderiv_zero_in n z hlt, hsmul0, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
      · push Not at hlt
        by_cases hgt : 2 * Rn n < ‖z‖
        · rw [hχ_fderiv_zero_out n z hgt, hsmul0, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) _
        · push Not at hgt
          rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hgt)]
          have hu_bd : ‖u z‖ ≤ M_u / Rn n := by
            have h2R : 2 * R' ≤ ‖z‖ := (hRn_ge n).trans hlt
            have hz_pos : 0 < ‖z‖ := (hRn_pos n).trans_le hlt
            have h1 := norm_cauchyTransform_le_of_ae_support_closedBall hν_int
              hν_ae_supp hz_pos h2R
            rw [← hu_eq] at h1
            exact h1.trans (div_le_div_of_nonneg_left hMu_nn (hRn_pos n) hlt)
          have hsr_le : ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ ≤ ‖fderiv ℝ (χ n) z‖ * ‖u z‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
              rw [ContinuousLinearMap.smulRight_apply, norm_smul]
              calc ‖fderiv ℝ (χ n) z v‖ * ‖u z‖
                  ≤ (‖fderiv ℝ (χ n) z‖ * ‖v‖) * ‖u z‖ :=
                    mul_le_mul_of_nonneg_right ((fderiv ℝ (χ n) z).le_opNorm v) (norm_nonneg _)
                _ = ‖fderiv ℝ (χ n) z‖ * ‖u z‖ * ‖v‖ := by ring
          calc ‖(fderiv ℝ (χ n) z).smulRight (u z)‖
              ≤ ‖fderiv ℝ (χ n) z‖ * ‖u z‖ := hsr_le
            _ ≤ (C_b / Rn n) * (M_u / Rn n) :=
                mul_le_mul (hχ_fderiv_norm n z) hu_bd (norm_nonneg _) (by positivity)
            _ = C_b * M_u / (Rn n) ^ 2 := by rw [div_mul_div_comm, sq]
    have hind_mem2 : MemLp ((closedBall (0 : ℂ) (2 * Rn n)).indicator
        (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume :=
      memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
        (.inr measure_closedBall_lt_top.ne)
    have hDw_mem2 : MemLp (fderiv ℝ (w n)) 2 volume := by
      have hm : AEStronglyMeasurable (fderiv ℝ (w n)) volume :=
        (measurable_fderiv ℝ (w n)).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      have hterm1 : IntegrableOn
          (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ ^ 2)
          (closedBall (0 : ℂ) (2 * Rn n)) volume := by
        have hdz2 := hdz_loc_int (2 * Rn n) (by positivity)
        have hc : IntegrableOn (fun _ : ℂ ↦ (2 : ℝ)) (closedBall (0 : ℂ) (2 * Rn n)) volume :=
          integrableOn_const measure_closedBall_lt_top.ne
        have hdom := ((hdz2.const_mul (2 * (1 + k) ^ 2)).add hc)
        have hmeas_sub : AEStronglyMeasurable
            (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ ^ 2)
            (volume.restrict (closedBall (0 : ℂ) (2 * Rn n))) :=
          (((measurable_fderiv ℝ (ρ : ℂ → ℂ)).sub
            measurable_const).aestronglyMeasurable.norm.pow 2).restrict
        refine hdom.mono' hmeas_sub ?_
        filter_upwards [ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq,
          ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hbel hμ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hfρ : ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤ (1 + k) * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ := by
          have ha := norm_fderiv_le_add_wirtinger (ρ : ℂ → ℂ) z
          rw [hbel, norm_mul] at ha
          have := mul_le_mul_of_nonneg_right hμ
            (norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z))
          linarith
        have hid : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have htri : ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ ≤
            (1 + k) * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ + 1 :=
          (norm_sub_le _ _).trans (add_le_add hfρ hid)
        change ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ ^ 2 ≤
          2 * (1 + k) ^ 2 * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ ^ 2 + 2
        nlinarith [norm_nonneg (fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ),
          hk.nonneg, norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z),
          sq_nonneg ((1 + k) * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ - 1)]
      have hterm1_gl : Integrable ((closedBall (0 : ℂ) (2 * Rn n)).indicator
          (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr hterm1
      refine ((hind_mem2.norm.integrable_sq.const_mul 2).add (hterm1_gl.const_mul 2)).mono'
        (hm.norm.pow 2) ?_
      filter_upwards [hfd_w_ae, hdiff_u_ae] with z hfd hu_a
      rw [Real.norm_of_nonneg (sq_nonneg _), hfd]
      have h1 := herr_pt z
      have hsq2 : ‖χ n z • fderiv ℝ u z‖ ^ 2 ≤
          (closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun y ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) y - ContinuousLinearMap.id ℝ ℂ‖ ^ 2) z := by
        by_cases hz : z ∈ closedBall (0 : ℂ) (2 * Rn n)
        · rw [indicator_of_mem hz]
          have h2 : ‖χ n z • fderiv ℝ u z‖ ≤
              ‖fderiv ℝ (ρ : ℂ → ℂ) z - ContinuousLinearMap.id ℝ ℂ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hχ_01 n z).1, hu_a.2.1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 n z).2
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz]
          rw [mem_closedBall_zero_iff, not_le] at hz
          rw [hχ_zero n z hz.le, zero_smul, norm_zero, zero_pow two_ne_zero]
      have hsq1 : ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ ^ 2 ≤
          ‖(closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2) z‖ ^ 2 := by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have htri := norm_add_le ((fderiv ℝ (χ n) z).smulRight (u z)) (χ n z • fderiv ℝ u z)
      change ‖(fderiv ℝ (χ n) z).smulRight (u z) + χ n z • fderiv ℝ u z‖ ^ 2 ≤
        2 * ‖(closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2) z‖ ^ 2 +
          2 * (closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun y ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) y - ContinuousLinearMap.id ℝ ℂ‖ ^ 2) z
      nlinarith [norm_nonneg ((fderiv ℝ (χ n) z).smulRight (u z) + χ n z • fderiv ℝ u z),
        norm_nonneg ((fderiv ℝ (χ n) z).smulRight (u z)),
        norm_nonneg (χ n z • fderiv ℝ u z),
        sq_nonneg (‖(fderiv ℝ (χ n) z).smulRight (u z)‖ - ‖χ n z • fderiv ℝ u z‖)]
    have hbar_w_mem2 : MemLp (planarWirtingerDerivBar (w n)) 2 volume := by
      have hm : AEStronglyMeasurable (planarWirtingerDerivBar (w n)) volume :=
        (measurable_planarWirtingerDerivBar (w n)).aestronglyMeasurable
      exact hDw_mem2.mono hm (Eventually.of_forall fun z ↦
        norm_planarWirtingerDerivBar_le_fderiv (w n) z)
    have hdz_w_mem2 : MemLp (planarWirtingerDeriv (w n)) 2 volume := by
      have hm : AEStronglyMeasurable (planarWirtingerDeriv (w n)) volume := by
        have heq : planarWirtingerDeriv (w n) = fun z ↦
            (2 : ℂ)⁻¹ * (fderiv ℝ (w n) z 1 - I * fderiv ℝ (w n) z I) :=
          funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
        rw [heq]
        have hm1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
          (measurable_fderiv ℝ (w n))
        have hmI := (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
          (measurable_fderiv ℝ (w n))
        exact ((hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹).aestronglyMeasurable
      exact hDw_mem2.mono hm (Eventually.of_forall fun z ↦
        norm_planarWirtingerDeriv_le_fderiv (w n) z)
    have hid_n := beurlingL2_planarWirtingerDerivBar_eq_planarWirtingerDeriv hw_mem2 hDw_mem2
      hwk_w hbar_w_mem2 hdz_w_mem2
    have hbar_err_ae : ∀ᵐ z : ℂ ∂volume,
        ‖planarWirtingerDerivBar (w n) z - ν z‖ ≤
          (closedBall (0 : ℂ) (2 * Rn n)).indicator (fun _ ↦ C_b * M_u / (Rn n) ^ 2) z := by
      filter_upwards [hfd_w_ae, hdiff_u_ae] with z hfd hu_a
      have hχ_ν : (χ n z : ℂ) * ν z = ν z := by
        by_cases hm : z ∈ closedBall (0 : ℂ) R'
        · rw [mem_closedBall_zero_iff] at hm
          rw [hχ_one n z (hm.trans (by linarith [hRn_ge n]))]
          simp
        · have h0 : ν z = 0 := by by_contra hne; exact hm (hsupp_ν hne)
          simp [h0]
      have hdiff_eq : planarWirtingerDerivBar (w n) z - ν z =
          (2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z + I * ((fderiv ℝ (χ n) z I : ℂ) * u z)) := by
        rw [planarWirtingerDerivBar_eq_fderiv, hfd]
        have hbar_u : (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 + I * fderiv ℝ u z I) = ν z := by
          rw [← planarWirtingerDerivBar_eq_fderiv]; exact hu_a.2.2.2
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, Complex.real_smul]
        calc (2 : ℂ)⁻¹ * ((↑(fderiv ℝ (χ n) z 1) * u z + ↑(χ n z) * fderiv ℝ u z 1) +
              I * (↑(fderiv ℝ (χ n) z I) * u z + ↑(χ n z) * fderiv ℝ u z I)) - ν z
            = (2 : ℂ)⁻¹ * (↑(fderiv ℝ (χ n) z 1) * u z + I * (↑(fderiv ℝ (χ n) z I) * u z)) +
                ((χ n z : ℂ) * ((2 : ℂ)⁻¹ * (fderiv ℝ u z 1 + I * fderiv ℝ u z I)) - ν z) := by
              ring
          _ = _ := by rw [hbar_u, hχ_ν, sub_self, add_zero]
      rw [hdiff_eq]
      have hnorm_le : ‖(2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z +
            I * ((fderiv ℝ (χ n) z I : ℂ) * u z))‖ ≤
          ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
        have h1 : ‖(fderiv ℝ (χ n) z 1 : ℂ) * u z‖ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
          have := ((fderiv ℝ (χ n) z).smulRight (u z)).le_opNorm (1 : ℂ)
          simpa [ContinuousLinearMap.smulRight_apply, Complex.real_smul, norm_one, mul_one] using
            this
        have h2 : ‖(fderiv ℝ (χ n) z I : ℂ) * u z‖ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
          have := ((fderiv ℝ (χ n) z).smulRight (u z)).le_opNorm I
          simpa [ContinuousLinearMap.smulRight_apply, Complex.real_smul, norm_I, mul_one] using this
        calc ‖(2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z +
              I * ((fderiv ℝ (χ n) z I : ℂ) * u z))‖
            = (2 : ℝ)⁻¹ * ‖(fderiv ℝ (χ n) z 1 : ℂ) * u z +
                I * ((fderiv ℝ (χ n) z I : ℂ) * u z)‖ := by
              rw [norm_mul, norm_inv]; norm_num
          _ ≤ (2 : ℝ)⁻¹ * (‖(fderiv ℝ (χ n) z 1 : ℂ) * u z‖ +
                ‖(fderiv ℝ (χ n) z I : ℂ) * u z‖) := by
              have htri := norm_add_le ((fderiv ℝ (χ n) z 1 : ℂ) * u z)
                (I * ((fderiv ℝ (χ n) z I : ℂ) * u z))
              rw [norm_mul I, norm_I, one_mul] at htri
              exact mul_le_mul_of_nonneg_left htri (by positivity)
          _ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by linarith
      exact hnorm_le.trans (herr_pt z)
    have hdz_err_ae : ∀ᵐ z : ℂ ∂volume,
        ‖planarWirtingerDeriv (w n) z - (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖ ≤
          (closedBall (0 : ℂ) (2 * Rn n)).indicator (fun _ ↦ C_b * M_u / (Rn n) ^ 2) z := by
      filter_upwards [hfd_w_ae, hdiff_u_ae] with z hfd hu_a
      have hdiff_eq : planarWirtingerDeriv (w n) z -
            (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) =
          (2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z - I * ((fderiv ℝ (χ n) z I : ℂ) * u z)) := by
        rw [planarWirtingerDeriv_eq_fderiv, hfd]
        have hdz_u : (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 - I * fderiv ℝ u z I) =
            planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1 := by
          rw [← planarWirtingerDeriv_eq_fderiv]; exact hu_a.2.2.1
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, Complex.real_smul]
        calc (2 : ℂ)⁻¹ * ((↑(fderiv ℝ (χ n) z 1) * u z + ↑(χ n z) * fderiv ℝ u z 1) -
              I * (↑(fderiv ℝ (χ n) z I) * u z + ↑(χ n z) * fderiv ℝ u z I)) -
              (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)
            = (2 : ℂ)⁻¹ * (↑(fderiv ℝ (χ n) z 1) * u z - I * (↑(fderiv ℝ (χ n) z I) * u z)) +
                ((χ n z : ℂ) * ((2 : ℂ)⁻¹ * (fderiv ℝ u z 1 - I * fderiv ℝ u z I)) -
                  (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)) := by ring
          _ = _ := by rw [hdz_u, sub_self, add_zero]
      rw [hdiff_eq]
      have hnorm_le : ‖(2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z -
            I * ((fderiv ℝ (χ n) z I : ℂ) * u z))‖ ≤
          ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
        have h1 : ‖(fderiv ℝ (χ n) z 1 : ℂ) * u z‖ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
          have := ((fderiv ℝ (χ n) z).smulRight (u z)).le_opNorm (1 : ℂ)
          simpa [ContinuousLinearMap.smulRight_apply, Complex.real_smul, norm_one, mul_one] using
            this
        have h2 : ‖(fderiv ℝ (χ n) z I : ℂ) * u z‖ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by
          have := ((fderiv ℝ (χ n) z).smulRight (u z)).le_opNorm I
          simpa [ContinuousLinearMap.smulRight_apply, Complex.real_smul, norm_I, mul_one] using this
        calc ‖(2 : ℂ)⁻¹ * ((fderiv ℝ (χ n) z 1 : ℂ) * u z -
              I * ((fderiv ℝ (χ n) z I : ℂ) * u z))‖
            = (2 : ℝ)⁻¹ * ‖(fderiv ℝ (χ n) z 1 : ℂ) * u z -
                I * ((fderiv ℝ (χ n) z I : ℂ) * u z)‖ := by
              rw [norm_mul, norm_inv]; norm_num
          _ ≤ (2 : ℝ)⁻¹ * (‖(fderiv ℝ (χ n) z 1 : ℂ) * u z‖ +
                ‖(fderiv ℝ (χ n) z I : ℂ) * u z‖) := by
              have htri := norm_sub_le ((fderiv ℝ (χ n) z 1 : ℂ) * u z)
                (I * ((fderiv ℝ (χ n) z I : ℂ) * u z))
              rw [norm_mul I, norm_I, one_mul] at htri
              exact mul_le_mul_of_nonneg_left htri (by positivity)
          _ ≤ ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ := by linarith
      exact hnorm_le.trans (herr_pt z)
    have hvol_ball : (volume (closedBall (0 : ℂ) (2 * Rn n))).toReal =
        Real.pi * (2 * Rn n) ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Rn n), ENNReal.coe_toReal,
        NNReal.coe_real_pi]
      ring
    have hind_norm : (eLpNorm ((closedBall (0 : ℂ) (2 * Rn n)).indicator
        (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume).toReal =
        (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n := by
      rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet two_ne_zero
        ENNReal.ofNat_ne_top]
      have hc_nn : 0 ≤ C_b * M_u / (Rn n) ^ 2 := by positivity
      simp only [Real.eNorm_eq_ofReal hc_nn, ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, ← ENNReal.toReal_rpow, hvol_ball]
      have hsqrt : (Real.pi * (2 * Rn n) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi * (2 * Rn n) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_sq (by positivity : 0 ≤ 2 * Rn n)]
      rw [hsqrt]
      field_simp [(hRn_pos n).ne']
    have hbar_L2 : ‖hbar_w_mem2.toLp (planarWirtingerDerivBar (w n)) - hν_mem2.toLp ν‖ ≤
        (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n := by
      rw [Lp.norm_def]
      have hsub_ae : (⇑(hbar_w_mem2.toLp (planarWirtingerDerivBar (w n)) - hν_mem2.toLp ν))
          =ᵐ[volume] fun z ↦ planarWirtingerDerivBar (w n) z - ν z := by
        filter_upwards [Lp.coeFn_sub (hbar_w_mem2.toLp (planarWirtingerDerivBar (w n)))
          (hν_mem2.toLp ν), hbar_w_mem2.coeFn_toLp, hν_mem2.coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have heLp : eLpNorm (hbar_w_mem2.toLp (planarWirtingerDerivBar (w n)) - hν_mem2.toLp ν)
          2 volume ≤ eLpNorm ((closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume := by
        rw [eLpNorm_congr_ae hsub_ae]
        exact eLpNorm_mono_ae (hbar_w_mem2.aestronglyMeasurable.sub hν_meas)
          (hbar_err_ae.mono fun z hz ↦ by
            rwa [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)])
      exact (ENNReal.toReal_mono hind_mem2.eLpNorm_lt_top.ne heLp).trans_eq hind_norm
    exact ⟨hbar_w_mem2, hdz_w_mem2, hid_n, hbar_L2, hdz_err_ae⟩
  choose hb_n hd_n hid_n hbar_bd hdz_err using hbeurl_n
  -- Pass to `n → ∞` in `L²(volume)`.
  have hRn_tendsto : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n)
      atTop (𝓝 0) := by
    have hRn_top : Tendsto Rn atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ by simp only [Rn]; linarith [hR'_pos])
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hinv : Tendsto (fun n : ℕ ↦ (Rn n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hRn_top
    simpa [div_eq_mul_inv] using hinv.const_mul (2 * Real.sqrt Real.pi * C_b * M_u)
  have hbar_tendsto : Tendsto (fun n ↦ (hb_n n).toLp (planarWirtingerDerivBar (w n)))
      atTop (𝓝 (hν_mem2.toLp ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbar_bd hRn_tendsto
  have hlhs_tendsto : Tendsto (fun n ↦ TauCeti.beurlingL2 ℂ
        ((hb_n n).toLp (planarWirtingerDerivBar (w n))))
      atTop (𝓝 (TauCeti.beurlingL2 ℂ (hν_mem2.toLp ν))) :=
    ((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hbar_tendsto
  have hrhs_tendsto : Tendsto (fun n ↦ (hd_n n).toLp (planarWirtingerDeriv (w n)))
      atTop (𝓝 (hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Split `∂ w_n - (∂ ρ - 1) = (∂ w_n - χ_n (∂ ρ - 1)) + (χ_n - 1) (∂ ρ - 1)`.
    let g_χ : ℕ → ℂ → ℂ := fun n z ↦ (χ n z : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)
    have hg_mem : ∀ n : ℕ, MemLp (g_χ n) 2 volume := fun n ↦
      hdz_mem2.mono
        (((Complex.continuous_ofReal.comp (hχ_sm n).continuous).aestronglyMeasurable).mul
          hdz_mem2.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
        simp only [g_χ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_01 n z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 n z).2)
    have hpart1 : ∀ n : ℕ,
        ‖(hd_n n).toLp (planarWirtingerDeriv (w n)) - (hg_mem n).toLp (g_χ n)‖ ≤
          (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n := fun n ↦ by
      rw [Lp.norm_def]
      have hsub_ae : (⇑((hd_n n).toLp (planarWirtingerDeriv (w n)) - (hg_mem n).toLp (g_χ n)))
          =ᵐ[volume] fun z ↦ planarWirtingerDeriv (w n) z - g_χ n z := by
        filter_upwards [Lp.coeFn_sub ((hd_n n).toLp (planarWirtingerDeriv (w n)))
          ((hg_mem n).toLp (g_χ n)), (hd_n n).coeFn_toLp, (hg_mem n).coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hind_mem2 : MemLp ((closedBall (0 : ℂ) (2 * Rn n)).indicator
          (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume :=
        memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
          (.inr measure_closedBall_lt_top.ne)
      have hvol_ball : (volume (closedBall (0 : ℂ) (2 * Rn n))).toReal =
          Real.pi * (2 * Rn n) ^ 2 := by
        rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Rn n), ENNReal.coe_toReal,
          NNReal.coe_real_pi]
        ring
      have hind_norm : (eLpNorm ((closedBall (0 : ℂ) (2 * Rn n)).indicator
          (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume).toReal =
          (2 * Real.sqrt Real.pi * C_b * M_u) / Rn n := by
        rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet two_ne_zero
          ENNReal.ofNat_ne_top]
        have hc_nn : 0 ≤ C_b * M_u / (Rn n) ^ 2 := by positivity
        simp only [Real.eNorm_eq_ofReal hc_nn, ENNReal.toReal_ofNat]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, ← ENNReal.toReal_rpow, hvol_ball]
        have hsqrt : (Real.pi * (2 * Rn n) ^ 2) ^ (1 / 2 : ℝ) =
            Real.sqrt Real.pi * (2 * Rn n) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le,
            Real.sqrt_sq (by positivity : 0 ≤ 2 * Rn n)]
        rw [hsqrt]
        field_simp [(hRn_pos n).ne']
      have heLp : eLpNorm ((hd_n n).toLp (planarWirtingerDeriv (w n)) - (hg_mem n).toLp (g_χ n))
          2 volume ≤ eLpNorm ((closedBall (0 : ℂ) (2 * Rn n)).indicator
            (fun _ : ℂ ↦ C_b * M_u / (Rn n) ^ 2)) 2 volume := by
        rw [eLpNorm_congr_ae hsub_ae]
        exact eLpNorm_mono_ae ((hd_n n).aestronglyMeasurable.sub (hg_mem n).aestronglyMeasurable)
          ((hdz_err n).mono fun z hz ↦ by
            rwa [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)])
      exact (ENNReal.toReal_mono hind_mem2.eLpNorm_lt_top.ne heLp).trans_eq hind_norm
    have hpart2 : Tendsto (fun n ↦ ‖(hg_mem n).toLp (g_χ n) -
          hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖) atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun n : ℕ ↦
            ∫ z : ℂ, ‖g_χ n z - (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖ ^ 2)
          atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (bound := fun z ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ ^ 2)
          (fun n ↦ (((hg_mem n).aestronglyMeasurable.sub hdz_mem2.aestronglyMeasurable).norm.pow 2))
          hdz_mem2.norm.integrable_sq
          (fun n ↦ Eventually.of_forall fun z ↦ ?_)
          (Eventually.of_forall fun z ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have heq : g_χ n z - (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) =
              ((χ n z - 1 : ℝ) : ℂ) * (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) := by
            simp only [g_χ, Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have habs : |χ n z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_01 n z).1],
            by linarith [(hχ_01 n z).2]⟩
          have h1 : |χ n z - 1| * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ ≤
              ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1‖ := by
            simpa using mul_le_mul_of_nonneg_right habs (norm_nonneg _)
          exact pow_le_pow_left₀
            (mul_nonneg (abs_nonneg (χ n z - 1))
              (norm_nonneg (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1))) h1 2
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
          have hle : ‖z‖ ≤ Rn n := by
            have := (Nat.le_ceil ‖z‖).trans (Nat.cast_le.mpr hn)
            simp only [Rn]; linarith
          simp [g_χ, hχ_one n z hle]
      rw [integral_zero] at hsq_tend
      have heq_norm : ∀ n : ℕ, ‖(hg_mem n).toLp (g_χ n) -
            hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖ =
          Real.sqrt (∫ z : ℂ,
            ‖g_χ n z - (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)‖ ^ 2) := fun n ↦ by
        rw [Lp.norm_def]
        have hsub_ae : (⇑((hg_mem n).toLp (g_χ n) -
              hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1))) =ᵐ[volume]
            fun z ↦ g_χ n z - (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) := by
          filter_upwards [Lp.coeFn_sub ((hg_mem n).toLp (g_χ n))
            (hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1)),
            (hg_mem n).coeFn_toLp, hdz_mem2.coeFn_toLp] with z h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hmem_sub : MemLp (fun z ↦ g_χ n z - (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1))
            2 volume := (hg_mem n).sub hdz_mem2
        rw [eLpNorm_congr_ae hsub_ae, hmem_sub.eLpNorm_eq_integral_rpow_norm two_ne_zero
          ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
          ← one_div, ← Real.sqrt_eq_rpow]
      simp_rw [heq_norm]
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hRn_tendsto.add hpart2)
    have htri := norm_add_le
      ((hd_n n).toLp (planarWirtingerDeriv (w n)) - (hg_mem n).toLp (g_χ n))
      ((hg_mem n).toLp (g_χ n) - hdz_mem2.toLp (fun z ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1))
    rw [sub_add_sub_cancel] at htri
    exact htri.trans (add_le_add (hpart1 n) le_rfl)
  refine ⟨hν_mem2, hdz_mem2, ?_⟩
  exact tendsto_nhds_unique (by simpa only [hid_n] using hlhs_tendsto) hrhs_tendsto

end GlobalBeurlingIdentity

/-! ### 4. Off-Support Kernel Formula for `beurlingL2` -/

section OffSupportKernel

/-- **Off-support kernel representation for `beurlingL2`**: if `f ∈ L²(volume)` vanishes a.e.
outside a bounded set `S ⊆ closedBall 0 R`, then on every measurable set `U` separated from `S`
by distance `d > 0`, `beurlingL2 ℂ f` agrees a.e. on `U` with the classical integral operator
`z ↦ -(π : ℂ)⁻¹ * ∫ w, ((z - w) ^ 2)⁻¹ * f w`. -/
theorem beurlingL2_ae_eq_kernel_off_support {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    {S U : Set ℂ} {R d : ℝ} (hU : MeasurableSet U) (hd : 0 < d)
    (hSR : S ⊆ closedBall (0 : ℂ) R)
    (hsupp : ∀ᵐ w : ℂ ∂volume, w ∉ S → f w = 0)
    (hsep : ∀ z ∈ U, ∀ w ∈ S, d ≤ ‖z - w‖) :
    (fun z : ℂ ↦ (TauCeti.beurlingL2 ℂ (hf.toLp f)) z) =ᵐ[volume.restrict U]
      fun z : ℂ ↦ -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * f w := by
  -- Shrinking smooth bump functions `φ n` of outer radius `r_n = d / (4 * (n + 1))`.
  let rn : ℕ → ℝ := fun n ↦ d / (4 * ((n : ℝ) + 1))
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n ↦ by simp only [rn]; positivity
  have hrn_le : ∀ n : ℕ, rn n ≤ d / 4 := fun n ↦ by
    simp only [rn]
    have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left hd.le (by positivity) h1
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨rn n / 2, rn n, half_pos (hrn_pos n), half_lt_self (hrn_pos n)⟩
  have hφ_tend : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [φ, rn, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (d / 4)
  let fn : ℕ → ℂ → ℂ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  -- Smoothness, compact support, and thickened support `S_thick := {w | ∃ s ∈ S, ‖w - s‖ ≤ d / 4}`.
  set S_thick : Set ℂ := {w : ℂ | ∃ s ∈ S, ‖w - s‖ ≤ d / 4}
  have hS_sub_thick : S ⊆ S_thick := fun s hs ↦
    ⟨s, hs, by simp only [sub_self, norm_zero]; positivity⟩
  have hS_thick_ball : S_thick ⊆ closedBall (0 : ℂ) (R + d / 4) := fun w ⟨s, hs, hws⟩ ↦ by
    rw [mem_closedBall_zero_iff]
    have hsR : ‖s‖ ≤ R := mem_closedBall_zero_iff.mp (hSR hs)
    have htri : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by simpa using norm_add_le (w - s) s
    linarith
  have hfn_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (fn n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed (hf.locallyIntegrable one_le_two)
  have hfn_zero_out : ∀ (n : ℕ) (w : ℂ), w ∉ S_thick → fn n w = 0 := fun n w hw ↦ by
    simp only [fn, convolution_def, ContinuousLinearMap.lsmul_apply]
    have hae : ∀ᵐ y : ℂ ∂volume, (φ n).normed volume y • f (w - y) = 0 := by
      have hshift : ∀ᵐ y : ℂ ∂volume, w - y ∉ S → f (w - y) = 0 :=
        (volume.measurePreserving_sub_left w).quasiMeasurePreserving.ae hsupp
      filter_upwards [hshift] with y hy
      by_cases hyb : y ∈ ball (0 : ℂ) (rn n)
      · have hnotS : w - y ∉ S := fun hmem ↦ by
          apply hw
          refine ⟨w - y, hmem, ?_⟩
          rw [mem_ball_zero_iff] at hyb
          have : w - (w - y) = y := by ring
          rw [this]
          exact hyb.le.trans (hrn_le n)
        rw [hy hnotS, smul_zero]
      · rw [mem_ball_zero_iff, not_lt] at hyb
        have h0 : (φ n).normed volume y = 0 := by
          simp only [ContDiffBump.normed_def]
          rw [(φ n).zero_of_le_dist (by simpa [φ, dist_zero_right] using hyb), zero_div]
        rw [h0, zero_smul]
    rw [integral_congr_ae hae, integral_zero]
  have hfn_cpt : ∀ n : ℕ, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + d / 4)) fun w hw ↦
      hfn_zero_out n w fun hmem ↦ hw (hS_thick_ball hmem)
  have hfn_mem2 : ∀ n : ℕ, MemLp (fn n) 2 volume := fun n ↦
    (hfn_smooth n).continuous.memLp_of_hasCompactSupport (hfn_cpt n)
  have hfn_int : ∀ n : ℕ, Integrable (fn n) volume := fun n ↦
    (hfn_smooth n).continuous.integrable_of_hasCompactSupport (hfn_cpt n)
  -- `fn n` represents `TauCeti.normedBumpLp` and converges to `f` in `L²(volume)`.
  have hfn_toLp : ∀ n : ℕ, (hfn_mem2 n).toLp (fn n) =
      TauCeti.normedBumpLp (F := ℂ) ENNReal.ofNat_ne_top (φ n) volume (hf.toLp f) := fun n ↦ by
    apply Lp.ext
    exact (hfn_mem2 n).coeFn_toLp.trans
      (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hf).symm
  have hfn_tend_L2 : Tendsto (fun n ↦ (hfn_mem2 n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) := by
    simp_rw [hfn_toLp]
    exact TauCeti.tendsto_normedBumpLp ENNReal.ofNat_ne_top hφ_tend (hf.toLp f)
  have hB_tend : Tendsto (fun n ↦ TauCeti.beurlingL2 ℂ ((hfn_mem2 n).toLp (fn n))) atTop
      (𝓝 (TauCeti.beurlingL2 ℂ (hf.toLp f))) :=
    ((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hfn_tend_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hB_tend).exists_seq_tendsto_ae
  -- For each `n`, `beurlingL2 (fn n)` agrees a.e. with `∂ (cauchyTransform (fn n))`.
  have hfn_beurl : ∀ n : ℕ, (fun z : ℂ ↦ (TauCeti.beurlingL2 ℂ ((hfn_mem2 n).toLp (fn n))) z)
      =ᵐ[volume] fun z : ℂ ↦ TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (fn n)) z 1 := fun n ↦
    ((hfn_cpt n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2 (hfn_smooth n)).symm
  have hall_beurl : ∀ᵐ z : ℂ ∂volume, ∀ n : ℕ,
      (TauCeti.beurlingL2 ℂ ((hfn_mem2 (ns n)).toLp (fn (ns n)))) z =
        TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (fn (ns n))) z 1 :=
    ae_all_iff.mpr fun n ↦ hfn_beurl (ns n)
  -- For `z ∈ U`, `‖z - w‖ ≥ d / 2` on `S_thick`, so `wirtingerDeriv (T (fn n))` is the kernel.
  have hsep_thick : ∀ z ∈ U, ∀ w ∈ S_thick, d / 2 ≤ ‖z - w‖ := fun z hz w ⟨s, hs, hws⟩ ↦ by
    have hzs := hsep z hz s hs
    have htri : ‖z - s‖ ≤ ‖z - w‖ + ‖w - s‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - s)
    linarith
  have hf_int : Integrable f volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn f (closedBall (0 : ℂ) R) volume := (hf.restrict _).integrable one_le_two
    have hind : Integrable ((closedBall (0 : ℂ) R).indicator f) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr h1
    refine hind.congr ?_
    filter_upwards [hsupp] with w hw
    by_cases hmem : w ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      exact (hw fun hs ↦ hmem (hSR hs)).symm
  -- Kernel convergence for every `z ∈ U`: `∫ ((z - w) ^ 2)⁻¹ * fn (ns n) w → ...`.
  have hker_tend : ∀ z ∈ U,
      Tendsto (fun n : ℕ ↦ -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * fn (ns n) w)
        atTop (𝓝 (-(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * f w)) := by
    intro z hz
    set B := closedBall (0 : ℂ) (R + d / 4)
    have hkern_f : Integrable (fun w : ℂ ↦ ((z - w) ^ 2)⁻¹ * f w) volume := by
      refine (hf_int.norm.const_mul ((2 / d) ^ 2)).mono'
        (((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable.mul
          hf.aestronglyMeasurable) ?_
      filter_upwards [hsupp] with w hw
      by_cases hm : w ∈ S
      · rw [norm_mul, norm_inv, norm_pow]
        have hge : d / 2 ≤ ‖z - w‖ := hsep_thick z hz w (hS_sub_thick hm)
        have hsq : (d / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := by gcongr
        have hinv : (‖z - w‖ ^ 2)⁻¹ ≤ (2 / d) ^ 2 :=
          (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp [hd.ne'])
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      · rw [hw hm, mul_zero, norm_zero]; positivity
    have hkern_fn : ∀ n : ℕ, Integrable (fun w : ℂ ↦ ((z - w) ^ 2)⁻¹ * fn n w) volume := fun n ↦ by
      refine ((hfn_int n).norm.const_mul ((2 / d) ^ 2)).mono'
        (((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable.mul
          (hfn_mem2 n).aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      by_cases hm : w ∈ S_thick
      · rw [norm_mul, norm_inv, norm_pow]
        have hge : d / 2 ≤ ‖z - w‖ := hsep_thick z hz w hm
        have hsq : (d / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := by gcongr
        have hinv : (‖z - w‖ ^ 2)⁻¹ ≤ (2 / d) ^ 2 :=
          (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp [hd.ne'])
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      · rw [hfn_zero_out n w hm, mul_zero, norm_zero]; positivity
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_n : ∀ m : ℕ,
        ‖(∫ w : ℂ, ((z - w) ^ 2)⁻¹ * fn m w) - ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * f w‖ ≤
          (2 / d) ^ 2 * Real.sqrt (volume B).toReal * ‖(hfn_mem2 m).toLp (fn m) - hf.toLp f‖ := by
      intro m
      rw [← integral_sub (hkern_fn m) hkern_f]
      have hsub_ae : ∀ᵐ w : ℂ ∂volume,
          ‖((z - w) ^ 2)⁻¹ * fn m w - ((z - w) ^ 2)⁻¹ * f w‖ ≤
            (2 / d) ^ 2 * (B.indicator (fun _ ↦ (1 : ℝ)) w * ‖fn m w - f w‖) := by
        filter_upwards [hsupp] with w hw
        rw [← mul_sub, norm_mul, norm_inv, norm_pow]
        by_cases hm : w ∈ S_thick
        · rw [indicator_of_mem (hS_thick_ball hm), one_mul]
          have hge : d / 2 ≤ ‖z - w‖ := hsep_thick z hz w hm
          have hsq : (d / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := by gcongr
          have hinv : (‖z - w‖ ^ 2)⁻¹ ≤ (2 / d) ^ 2 :=
            (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp [hd.ne'])
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        · have hfn0 : fn m w = 0 := hfn_zero_out m w hm
          have hf0 : f w = 0 := hw fun hs ↦ hm (hS_sub_thick hs)
          simp only [hfn0, hf0, sub_self, norm_zero, mul_zero]
          positivity
      have h1_mem : MemLp (B.indicator (fun _ : ℂ ↦ (1 : ℝ))) (ENNReal.ofReal 2) volume := by
        rw [show ENNReal.ofReal 2 = 2 by norm_num]
        exact memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
          (.inr measure_closedBall_lt_top.ne)
      have hdiff_mem : MemLp (fun w : ℂ ↦ ‖fn m w - f w‖) (ENNReal.ofReal 2) volume := by
        rw [show ENNReal.ofReal 2 = 2 by norm_num]
        exact ((hfn_mem2 m).sub hf).norm
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hpq
        (Eventually.of_forall fun w ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) w)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h1_mem hdiff_mem
      have hprod_int : Integrable (fun w : ℂ ↦ B.indicator (fun _ ↦ (1 : ℝ)) w * ‖fn m w - f w‖)
          volume := by
        have h1m : MemLp (B.indicator (fun _ : ℂ ↦ (1 : ℝ))) 2 volume :=
          memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
            (.inr measure_closedBall_lt_top.ne)
        exact h1m.integrable_mul (((hfn_mem2 m).sub hf).norm)
      have hB_sq : (∫ w : ℂ, B.indicator (fun _ : ℂ ↦ (1 : ℝ)) w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          Real.sqrt (volume B).toReal := by
        have heq : (fun w : ℂ ↦ B.indicator (fun _ : ℂ ↦ (1 : ℝ)) w ^ (2 : ℝ)) =
            B.indicator (fun _ : ℂ ↦ (1 : ℝ)) := funext fun w ↦ by
          by_cases hw : w ∈ B <;> simp [hw]
        rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, ← Real.sqrt_eq_rpow]
      have hdiff_lp : (∫ w : ℂ, ‖fn m w - f w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          ‖(hfn_mem2 m).toLp (fn m) - hf.toLp f‖ := by
        rw [Lp.norm_def]
        have hsub2 : (⇑((hfn_mem2 m).toLp (fn m) - hf.toLp f)) =ᵐ[volume]
            fun w ↦ fn m w - f w := by
          filter_upwards [Lp.coeFn_sub ((hfn_mem2 m).toLp (fn m)) (hf.toLp f),
            (hfn_mem2 m).coeFn_toLp, hf.coeFn_toLp] with w h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hmem_s : MemLp (fun w ↦ fn m w - f w) 2 volume := (hfn_mem2 m).sub hf
        rw [eLpNorm_congr_ae hsub2, hmem_s.eLpNorm_eq_integral_rpow_norm two_ne_zero
          ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
      calc ‖∫ w : ℂ, (((z - w) ^ 2)⁻¹ * fn m w - ((z - w) ^ 2)⁻¹ * f w)‖
          ≤ ∫ w : ℂ, (2 / d) ^ 2 * (B.indicator (fun _ ↦ (1 : ℝ)) w * ‖fn m w - f w‖) :=
            norm_integral_le_of_norm_le (hprod_int.const_mul _) hsub_ae
        _ = (2 / d) ^ 2 * ∫ w : ℂ, B.indicator (fun _ ↦ (1 : ℝ)) w * ‖fn m w - f w‖ :=
            integral_const_mul _ _
        _ ≤ (2 / d) ^ 2 *
              ((∫ w : ℂ, B.indicator (fun _ : ℂ ↦ (1 : ℝ)) w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
                (∫ w : ℂ, ‖fn m w - f w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (2 / d) ^ 2 * Real.sqrt (volume B).toReal *
              ‖(hfn_mem2 m).toLp (fn m) - hf.toLp f‖ := by
            rw [hB_sq, hdiff_lp]; ring
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖(hfn_mem2 (ns n)).toLp (fn (ns n)) - hf.toLp f‖)
        atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hfn_tend_L2).comp hns_mono.tendsto_atTop
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound_n (ns n))
      (by simpa using hnorm_tend.const_mul ((2 / d) ^ 2 * Real.sqrt (volume B).toReal))
  -- Combine subsequence a.e. limit with kernel limit on `U`.
  filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hns_ae, ae_restrict_of_ae hall_beurl]
    with z hzU hlim hbeurl
  have hker_eq : ∀ n : ℕ,
      TauCeti.wirtingerDeriv (TauCeti.cauchyTransform (fn (ns n))) z 1 =
        -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * fn (ns n) w := fun n ↦ by
    have hd' := hasDerivAt_cauchyTransform_of_ae_support_subset (hfn_int (ns n))
      (Eventually.of_forall fun w hw ↦ hfn_zero_out (ns n) w hw) (half_pos hd) (hsep_thick z hzU)
    rw [← planarWirtingerDeriv_apply, planarWirtingerDeriv_of_hasDerivAt hd']
  have hseq : ∀ n : ℕ, (TauCeti.beurlingL2 ℂ ((hfn_mem2 (ns n)).toLp (fn (ns n)))) z =
      -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * fn (ns n) w := fun n ↦
    (hbeurl n).trans (hker_eq n)
  exact tendsto_nhds_unique (by simpa only [hseq] using hlim) (hker_tend z hzU)

end OffSupportKernel

end Complex
