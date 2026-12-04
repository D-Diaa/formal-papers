module

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.PolyaSzego

import PaperLib.Analysis.FractionalSobolev.SingularConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Optimal Inhomogeneous Fractional Gagliardo–Nirenberg Inequality and Attainment

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, fractional order `0 < s` with `2 * s < N`, singular weight
exponent `0 < b < 2 * s`, and subcritical exponent
`max 1 (2 - 2 * b / N) < m < (2 * N - 2 * b) / (N - 2 * s)`, this module establishes the sharp
inhomogeneous fractional Gagliardo–Nirenberg inequality and its variational attainment:

1. **Scaling exponents and full-range singular weak continuity**:
   `inhomogGNExp E s b m = (N * (m - 2) + 2 * b) / (2 * m * s) ∈ (0, 1)` governs the exact
   dilation and amplitude invariance of the Gagliardo–Nirenberg quotient, and the singular energy
   `u ↦ ∫ x, ‖x‖ ^ (-b) * |u x| ^ m` is integrable, uniformly bounded, and weakly sequentially
   continuous across the full admissible range `max 1 (2 - 2 * b / N) < m < 2^*_s(b)`.
2. **Sharp inequality, attainment, sign-definiteness, and symmetric-decreasing optimizer**:
   `inhomogGNConst E s b m > 0` is the optimal constant in
   `∫ x, ‖x‖ ^ (-b) * |u x| ^ m ≤ inhomogGNConst E s b m * [u]_{H^s}^{m θ} * ‖u‖_{L²}^{m (1 - θ)}`,
   attained by a normalized optimizer `Q : RealFracSobolev E s` with `[Q]_{H^s} = ‖Q‖_{L²} = 1`.
   When `0 < s < 1`, every optimizer is sign-definite a.e. and `symmRearr hs₀ hs₁ Q` yields a
   nonnegative radial nonincreasing normalized optimizer.

See `PaperLib.Analysis.FractionalSobolev.InhomogGroundState` for the Euler–Lagrange equation,
ground-state PDE, Pohozaev–Nehari identities, `L^∞`, `O(‖x‖^{-N - 2s})` tail decay, continuity,
strict positivity, and mass-critical specialization.

## Main declarations

* `TauCeti.RealFracSobolev.inhomogGNExp`, `TauCeti.RealFracSobolev.inhomogGNExp_def`,
  `TauCeti.RealFracSobolev.inhomogGNExp_pos`, `TauCeti.RealFracSobolev.inhomogGNExp_lt_one`,
  `TauCeti.RealFracSobolev.inhomogGNExp_massCritical`.
* `TauCeti.RealFracSobolev.fracDirichletForm_dilate`,
  `TauCeti.RealFracSobolev.inner_toLp_dilate`,
  `TauCeti.RealFracSobolev.integral_norm_neg_rpow_mul_abs_rpow_dilate`,
  `TauCeti.RealFracSobolev.integral_norm_neg_rpow_mul_abs_rpow_smul`,
  `TauCeti.RealFracSobolev.exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_gt`,
  `TauCeti.RealFracSobolev.integrable_norm_neg_rpow_mul_abs_rpow_of_gt`,
  `TauCeti.RealFracSobolev.tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak_of_gt`.
* `TauCeti.RealFracSobolev.inhomogGNQuotient`, `TauCeti.RealFracSobolev.inhomogGNQuotient_def`,
  `TauCeti.RealFracSobolev.inhomogGNQuotient_smul`,
  `TauCeti.RealFracSobolev.inhomogGNQuotient_dilate`,
  `TauCeti.RealFracSobolev.inhomogGNConst`, `TauCeti.RealFracSobolev.inhomogGNConst_def`,
  `TauCeti.RealFracSobolev.inhomogGNConst_pos`,
  `TauCeti.RealFracSobolev.integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst`,
  `TauCeti.RealFracSobolev.exists_inhomogGN_optimizer`,
  `TauCeti.RealFracSobolev.sign_ae_of_inhomogGN_optimizer`,
  `TauCeti.RealFracSobolev.exists_symmRearr_inhomogGN_optimizer`,
  `TauCeti.RealFracSobolev.exists_inhomogGN_counterexample_of_lt`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal _root_.Real Topology

/-! ### 1. Exponents, Dilation Identities, and Full-Range Singular Weak Continuity -/

section Exponents

/-- The interpolation exponent `θ = (N * (m - 2) + 2 * b) / (2 * m * s)` in the inhomogeneous
fractional Gagliardo–Nirenberg inequality on a finite-dimensional real vector space `E`. -/
def inhomogGNExp (E : Type*) [AddCommGroup E] [Module ℝ E] (s b m : ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) * (m - 2) + 2 * b) / (2 * m * s)

/-- Definitional formula for `RealFracSobolev.inhomogGNExp`. -/
theorem inhomogGNExp_def (E : Type*) [AddCommGroup E] [Module ℝ E] (s b m : ℝ) :
    inhomogGNExp E s b m = ((Module.finrank ℝ E : ℝ) * (m - 2) + 2 * b) / (2 * m * s) :=
  by rfl

/-- Positivity of `inhomogGNExp E s b m` when `0 < s`, `0 < dim E`, `0 < m`, and
`2 - 2 * b / dim E < m`. -/
theorem inhomogGNExp_pos {E : Type*} [AddCommGroup E] [Module ℝ E] {s b m : ℝ}
    (hs : 0 < s) (hN : 0 < (Module.finrank ℝ E : ℝ)) (hm : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m) :
    0 < inhomogGNExp E s b m := by
  rw [inhomogGNExp_def]
  refine div_pos ?_ (by positivity)
  have h1 : (2 - 2 * b / (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) <
      m * (Module.finrank ℝ E : ℝ) := mul_lt_mul_of_pos_right hm_low hN
  rw [sub_mul, div_mul_cancel₀ _ hN.ne'] at h1
  linarith

/-- Strict upper bound `inhomogGNExp E s b m < 1` when `0 < s`, `2 * s < dim E`, `0 < m`, and
`m < (2 * dim E - 2 * b) / (dim E - 2 * s)`. -/
theorem inhomogGNExp_lt_one {E : Type*} [AddCommGroup E] [Module ℝ E] {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hm : 0 < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    inhomogGNExp E s b m < 1 := by
  rw [inhomogGNExp_def, div_lt_one (by positivity)]
  have hsub : 0 < (Module.finrank ℝ E : ℝ) - 2 * s := sub_pos.mpr hN
  have h1 : m * ((Module.finrank ℝ E : ℝ) - 2 * s) < 2 * (Module.finrank ℝ E : ℝ) - 2 * b :=
    (lt_div_iff₀ hsub).mp hm_high
  linarith

/-- In the mass-critical case `β² = (2 * s - b) / dim E` and `m = 2 + 2 * β²`, we have
`θ = (1 + β²)⁻¹`, `m * θ = 2`, `m * (1 - θ) = 2 * β²`, and `1 - θ = β² / (1 + β²)`. -/
theorem inhomogGNExp_massCritical {E : Type*} [AddCommGroup E] [Module ℝ E] {s b : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb : b < 2 * s) :
    let βsq : ℝ := (2 * s - b) / (Module.finrank ℝ E : ℝ)
    let m : ℝ := 2 + 2 * βsq
    inhomogGNExp E s b m = (1 + βsq)⁻¹ ∧
      m * inhomogGNExp E s b m = 2 ∧
      m * (1 - inhomogGNExp E s b m) = 2 * βsq ∧
      1 - inhomogGNExp E s b m = βsq / (1 + βsq) := by
  intro βsq m
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hβ_pos : 0 < βsq := div_pos (sub_pos.mpr hb) hN_pos
  have h1β_pos : 0 < 1 + βsq := by linarith
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hθ : inhomogGNExp E s b m = (1 + βsq)⁻¹ := by
    rw [inhomogGNExp_def]
    dsimp [m, βsq]
    field_simp [hN_pos.ne', hs.ne', h1β_pos.ne']
    ring
  refine ⟨hθ, ?_, ?_, ?_⟩
  · rw [hθ]; dsimp [m]; field_simp [h1β_pos.ne']
  · rw [hθ]; dsimp [m]; field_simp [h1β_pos.ne']; ring
  · rw [hθ]; field_simp [h1β_pos.ne']; ring

end Exponents

section ScalingAndSingularWeak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem qmp_smul {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun x : E ↦ r • x) (volume : Measure E) (volume : Measure E) := by
  refine ⟨(continuous_const_smul r).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure E) hr.ne']
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private theorem dilate_add {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u v : RealFracSobolev E s) :
    (u + v).dilate hs hr = u.dilate hs hr + v.dilate hs hr := by
  apply toLp_injective
  refine Lp.ext ?_
  have h1 := dilate_toLp_ae hs hr (u + v)
  have h2 := dilate_toLp_ae hs hr u
  have h3 := dilate_toLp_ae hs hr v
  have h4 := (qmp_smul (E := E) hr).ae_eq_comp
    ((toLp_add u v).symm ▸ Lp.coeFn_add u.toLp v.toLp)
  filter_upwards [h1, h2, h3, h4, Lp.coeFn_add (u.dilate hs hr).toLp (v.dilate hs hr).toLp]
    with x hx1 hx2 hx3 hx4 hx5
  rw [toLp_add, hx5, Pi.add_apply, hx1, hx2, hx3]
  exact hx4

private theorem dilate_sub {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u v : RealFracSobolev E s) :
    (u - v).dilate hs hr = u.dilate hs hr - v.dilate hs hr := by
  apply toLp_injective
  refine Lp.ext ?_
  have h1 := dilate_toLp_ae hs hr (u - v)
  have h2 := dilate_toLp_ae hs hr u
  have h3 := dilate_toLp_ae hs hr v
  have h4 := (qmp_smul (E := E) hr).ae_eq_comp
    ((toLp_sub u v).symm ▸ Lp.coeFn_sub u.toLp v.toLp)
  filter_upwards [h1, h2, h3, h4, Lp.coeFn_sub (u.dilate hs hr).toLp (v.dilate hs hr).toLp]
    with x hx1 hx2 hx3 hx4 hx5
  rw [toLp_sub, hx5, Pi.sub_apply, hx1, hx2, hx3]
  exact hx4

private theorem dilate_dilate_inv {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u : RealFracSobolev E s) :
    (u.dilate hs (inv_pos.mpr hr)).dilate hs hr = u := by
  apply toLp_injective
  refine Lp.ext ?_
  have h1 := dilate_toLp_ae hs hr (u.dilate hs (inv_pos.mpr hr))
  have h2 := (qmp_smul (E := E) hr).ae_eq_comp (dilate_toLp_ae hs (inv_pos.mpr hr) u)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, inv_smul_smul₀ hr.ne']

/-- Bilinear scaling of `fracDirichletForm` under spatial dilation `u ↦ (x ↦ u (r • x))`. -/
theorem fracDirichletForm_dilate {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u v : RealFracSobolev E s) :
    (u.dilate hs hr).fracDirichletForm (v.dilate hs hr) =
      r ^ (2 * s - (Module.finrank ℝ E : ℝ)) * u.fracDirichletForm v := by
  have hpol : ∀ a b : RealFracSobolev E s,
      4 * a.fracDirichletForm b = (a + b).fracSeminormSq - (a - b).fracSeminormSq := fun a b ↦ by
    rw [fracSeminormSq_def, fracSeminormSq_def, fracDirichletForm_add_left,
      fracDirichletForm_add_right, fracDirichletForm_add_right, fracDirichletForm_sub_left,
      fracDirichletForm_sub_right, fracDirichletForm_sub_right, fracDirichletForm_symm b a]
    ring
  have h1 := hpol (u.dilate hs hr) (v.dilate hs hr)
  rw [← dilate_add hs hr, ← dilate_sub hs hr, fracSeminormSq_dilate hs hr,
    fracSeminormSq_dilate hs hr, ← mul_sub, ← hpol u v] at h1
  linarith

/-- Bilinear scaling of the `L²` inner product under spatial dilation `u ↦ (x ↦ u (r • x))`. -/
theorem inner_toLp_dilate {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u v : RealFracSobolev E s) :
    ⟪(u.dilate hs hr).toLp, (v.dilate hs hr).toLp⟫_ℝ =
      r ^ (-(Module.finrank ℝ E : ℝ)) * ⟪u.toLp, v.toLp⟫_ℝ := by
  have hpol : ∀ a b : RealFracSobolev E s,
      4 * ⟪a.toLp, b.toLp⟫_ℝ = ‖(a + b).toLp‖ ^ 2 - ‖(a - b).toLp‖ ^ 2 := fun a b ↦ by
    rw [toLp_add, toLp_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := hpol (u.dilate hs hr) (v.dilate hs hr)
  rw [← dilate_add hs hr, ← dilate_sub hs hr, norm_toLp_dilate_sq hs hr,
    norm_toLp_dilate_sq hs hr, ← mul_sub, ← hpol u v] at h1
  linarith

/-- Exact scaling of `∫ x, ‖x‖ ^ (-b) * |u x| ^ m` under spatial dilation `u ↦ (x ↦ u (r • x))`. -/
theorem integral_norm_neg_rpow_mul_abs_rpow_dilate {s b m : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r)
    (u : RealFracSobolev E s) :
    (∫ x : E, ‖x‖ ^ (-b) * |(u.dilate hs hr).toLp x| ^ m) =
      r ^ (b - (Module.finrank ℝ E : ℝ)) * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
  have hcongr : (∫ x : E, ‖x‖ ^ (-b) * |(u.dilate hs hr).toLp x| ^ m) =
      ∫ x : E, ‖x‖ ^ (-b) * |u.toLp (r • x)| ^ m :=
    integral_congr_ae ((dilate_toLp_ae hs hr u).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  have hsub := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y : E ↦ ‖y‖ ^ (-b) * |u.toLp y| ^ m) r (hR := hr.le)
  have hpt : ∀ x : E, ‖r • x‖ ^ (-b) * |u.toLp (r • x)| ^ m =
      r ^ (-b) * (‖x‖ ^ (-b) * |u.toLp (r • x)| ^ m) := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x), mul_assoc]
  have h1 : (∫ x : E, ‖r • x‖ ^ (-b) * |u.toLp (r • x)| ^ m) =
      r ^ (-b) * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp (r • x)| ^ m := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall hpt)
  rw [h1, smul_eq_mul] at hsub
  have hr_neg : r ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos hr (-b)).ne'
  have hpow : r ^ (-b) * r ^ (b - (Module.finrank ℝ E : ℝ)) =
      (r ^ (Module.finrank ℝ E))⁻¹ := by
    rw [← Real.rpow_add hr, show -b + (b - (Module.finrank ℝ E : ℝ)) =
        -(Module.finrank ℝ E : ℝ) by ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  calc (∫ x : E, ‖x‖ ^ (-b) * |u.toLp (r • x)| ^ m)
      = (r ^ (-b))⁻¹ * (r ^ (-b) * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp (r • x)| ^ m) := by
        rw [inv_mul_cancel_left₀ hr_neg]
    _ = (r ^ (-b))⁻¹ * ((r ^ (Module.finrank ℝ E))⁻¹ * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) := by
        rw [hsub]
    _ = ((r ^ (-b))⁻¹ * (r ^ (Module.finrank ℝ E))⁻¹) * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
        rw [mul_assoc]
    _ = r ^ (b - (Module.finrank ℝ E : ℝ)) * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
        congr 1
        rw [← hpow, inv_mul_cancel_left₀ hr_neg]

/-- Exact homogeneity of `∫ x, ‖x‖ ^ (-b) * |u x| ^ m` under scalar multiplication `c • u`. -/
theorem integral_norm_neg_rpow_mul_abs_rpow_smul {s b m : ℝ} (c : ℝ) (u : RealFracSobolev E s) :
    (∫ x : E, ‖x‖ ^ (-b) * |(c • u).toLp x| ^ m) =
      |c| ^ m * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
  have hcongr : (∫ x : E, ‖x‖ ^ (-b) * |(c • u).toLp x| ^ m) =
      ∫ x : E, |c| ^ m * (‖x‖ ^ (-b) * |u.toLp x| ^ m) := by
    refine integral_congr_ae ?_
    filter_upwards [toLp_smul c u ▸ Lp.coeFn_smul c u.toLp] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [hcongr, integral_const_mul]

/-- **Full-range uniform singular power integral bound**: for `0 < s`, `2 * s < dim E`, `0 < b`,
and `2 - 2 * b / dim E < m < (2 * dim E - 2 * b) / (dim E - 2 * s)` with `0 < m`, there exists
`C > 0` such that `x ↦ ‖x‖ ^ (-b) * |u x| ^ m` is integrable with integral `≤ C * ‖u‖ ^ m`. -/
theorem exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_gt {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ m) volume ∧
      (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) ≤ C * ‖u‖ ^ m := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hlow1 : 2 * N / (N * m + 2 * b) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := mul_lt_mul_of_pos_right hm_low hN_pos
    rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at h1
    linarith
  have hhigh1 : 1 < critExp E s * N / (N * m + critExp E s * b) := by
    have hcrit_pos : 0 < critExp E s := critExp_pos hs hN
    rw [one_lt_div (by positivity)]
    have h1 : m * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hm_high
    rw [critExp_def]
    dsimp [N] at *
    field_simp [hsub_pos.ne']
    nlinarith
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le (E := E) hs hN hb0 hm0 hlow1 hhigh1
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hmem1 : MemLp (fun x : E ↦ |u.toLp x| ^ m * ‖x‖ ^ (-b)) 1 volume := by
    simpa only [ENNReal.ofReal_one] using
      memLp_abs_rpow_mul_norm_neg_rpow hs hN hb0 hm0 hlow1 hhigh1 u
  have hint' : Integrable (fun x : E ↦ |u.toLp x| ^ m * ‖x‖ ^ (-b)) volume :=
    memLp_one_iff_integrable.mp hmem1
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ m) volume := by
    simpa only [mul_comm] using hint'
  refine ⟨hint, ?_⟩
  have hbd := (hC u).2
  rw [ENNReal.ofReal_one] at hbd
  have hnn : ∀ x : E, 0 ≤ |u.toLp x| ^ m * ‖x‖ ^ (-b) := fun x ↦ by positivity
  have heq : (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) =
      (eLpNorm (fun x : E ↦ |u.toLp x| ^ m * ‖x‖ ^ (-b)) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint'.aestronglyMeasurable,
      show (fun x : E ↦ ‖|u.toLp x| ^ m * ‖x‖ ^ (-b)‖ₑ) =
        fun x : E ↦ ENNReal.ofReal (|u.toLp x| ^ m * ‖x‖ ^ (-b)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hnn x),
      ← ofReal_integral_eq_lintegral_ofReal hint' (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  exact heq.trans_le hbd

/-- Full-range integrability of `x ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ m` on `E`. -/
theorem integrable_norm_neg_rpow_mul_abs_rpow_of_gt {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ m) volume :=
  (exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_gt hs hN hb0 hm0 hm_low hm_high).choose_spec.2
    u |>.1

/-- **Full-range weak sequential continuity of the singular power integral**: for `0 < s`,
`2 * s < dim E`, `0 < b < 2 * s`, and `max 1 (2 - 2 * b / dim E) < m < 2^*_s(b)`, weak
convergence `u n ⇀ u₀` in `RealFracSobolev E s` implies
`∫ x, ‖x‖ ^ (-b) * |u n x| ^ m → ∫ x, ‖x‖ ^ (-b) * |u₀ x| ^ m`. -/
theorem tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak_of_gt {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s)
    (hm1 : 1 < m) (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |(u n).toLp x| ^ m) atTop
      (𝓝 (∫ x : E, ‖x‖ ^ (-b) * |u₀.toLp x| ^ m)) := by
  by_cases hm2 : 2 ≤ m
  · exact tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak hs hN hb0 hm2 hm_high hweak
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hNb_pos : 0 < N - b := by linarith
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hm_lt2 : m < 2 := not_le.mp hm2
  -- Choose `q ∈ (max 2 (m * N / (N - b)), critExp E s)` for compact interior convergence.
  have hcrit_gt2 : 2 < critExp E s := two_lt_critExp hs hN
  have hq_low_lt : max 2 (m * N / (N - b)) < critExp E s := by
    refine max_lt hcrit_gt2 ?_
    rw [critExp_def, div_lt_div_iff₀ hNb_pos hsub_pos]
    have h1 := (lt_div_iff₀ hsub_pos).mp hm_high
    dsimp [N] at *; nlinarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hq_low_lt
  have hq_ge2 : 2 ≤ q := (le_max_left _ _).trans hq_gt.le
  have hq_pos : 0 < q := by linarith
  have hq_gt_m : m < q := hm_lt2.trans_le hq_ge2
  have hbm'_lt_N : b * ((q / m) / (q / m - 1)) < N := by
    have hr1 : 0 < q / m - 1 := sub_pos.mpr ((one_lt_div hm_pos).mpr hq_gt_m)
    have hr_gt : N / (N - b) < q / m := by
      rw [div_lt_div_iff₀ hNb_pos hm_pos]
      have := (div_lt_iff₀ hNb_pos).mp ((le_max_right _ _).trans_lt hq_gt)
      linarith
    have h1 : N < (q / m) * (N - b) := (div_lt_iff₀ hNb_pos).mp hr_gt
    rw [← mul_div_assoc, div_lt_iff₀ hr1]; nlinarith
  -- Choose a reduced exterior weight `b' = b - δ ∈ (0, b)` preserving `2 - 2 * b' / N < m`.
  have hgap : 0 < N * m + 2 * b - 2 * N := by
    have h1 := mul_lt_mul_of_pos_right hm_low hN_pos
    rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne'] at h1
    linarith
  set δ : ℝ := min (b / 2) ((N * m + 2 * b - 2 * N) / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hb0) (by positivity)
  set b' : ℝ := b - δ
  have hb'_pos : 0 < b' := by
    have : δ ≤ b / 2 := min_le_left _ _
    dsimp [b']; linarith
  have hm_low' : 2 - 2 * b' / N < m := by
    have hδ_le : δ ≤ (N * m + 2 * b - 2 * N) / 4 := min_le_right _ _
    have h1 : 2 * N - 2 * b' < N * m := by dsimp [b']; linarith
    have h2 : (2 * N - 2 * b') / N < m := (div_lt_iff₀ hN_pos).mpr (by linarith)
    rwa [sub_div, mul_div_cancel_right₀ 2 hN_pos.ne'] at h2
  have hm_high' : m < (2 * N - 2 * b') / (N - 2 * s) :=
    hm_high.trans ((div_lt_div_iff_of_pos_right hsub_pos).mpr (by dsimp [b']; linarith))
  obtain ⟨C', hC'_pos, hC'⟩ :=
    exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_gt (E := E) hs hN hb'_pos hm_pos hm_low'
      hm_high'
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  set M₀ : ℝ := max (max M ‖u₀‖) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_norm_le : ∀ n, ‖u n‖ ≤ M₀ := fun n ↦
    (hM (u n) (mem_range_self n)).trans ((le_max_left M ‖u₀‖).trans (le_max_left _ _))
  have hu₀_norm_le : ‖u₀‖ ≤ M₀ := (le_max_right M ‖u₀‖).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K_tail : ℝ := 2 * C' * M₀ ^ m
  have hK_tail_pos : 0 < K_tail := by positivity
  set R : ℝ := max 1 ((2 * K_tail / ε) ^ (1 / δ) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_small : R ^ (-δ) * K_tail < ε / 2 := by
    have hR_gt : (2 * K_tail / ε) ^ (1 / δ) < R := (lt_add_one _).trans_le (le_max_right _ _)
    have hRδ : 2 * K_tail / ε < R ^ δ := by
      have := Real.rpow_lt_rpow (by positivity) hR_gt hδ_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos δ)]
    linarith [(div_lt_iff₀ hε).mp hRδ]
  -- Interior convergence on `ball 0 R` via `L^q(ball 0 R)` compactness + `L^{q/m}` superposition.
  set r : ℝ := q / m
  have hr_gt1 : 1 < r := (one_lt_div hm_pos).mpr hq_gt_m
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  set r' : ℝ := r / (r - 1)
  have hr'_pos : 0 < r' := div_pos hr_pos hr1_pos
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal r') (ENNReal.ofReal r) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hr'_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hr'_pos.le) (inv_nonneg.mpr hr_pos.le),
      inv_one, ← ENNReal.ofReal_one]
    congr 1; dsimp [r']; field_simp [hr_pos.ne', hr1_pos.ne']; ring
  have hint_q := tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs hN hq_ge2 hq_lt R hweak
  have hmr_eq : m * r = q := by dsimp [r]; field_simp [hm_pos.ne']
  have heLp_q : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ (u n).toLp x - u₀.toLp x)
      (ENNReal.ofReal (m * r)) (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
    rw [hmr_eq]
    have h1 : ∀ n, eLpNorm (fun x : E ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal q)
        (volume.restrict (ball (0 : E) R)) =
        ENNReal.ofReal (∫ x in ball (0 : E) R, |(u n).toLp x - u₀.toLp x| ^ q) ^ (1 / q) :=
      fun n ↦ by
        have hd_mem : MemLp (fun x : E ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal q)
            (volume.restrict (ball (0 : E) R)) :=
          ((memLp_of_le_critExp hs hN hq_ge2 hq_lt.le (u n - u₀)).restrict _).ae_eq
            (ae_restrict_of_ae (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp))
        have hd_int : Integrable (fun x : E ↦ |(u n).toLp x - u₀.toLp x| ^ q)
            (volume.restrict (ball (0 : E) R)) := by
          simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
            hd_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
            ENNReal.ofReal_ne_top hd_mem.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le]
        have hlin : (∫⁻ x in ball (0 : E) R, ‖(u n).toLp x - u₀.toLp x‖ₑ ^ q) =
            ENNReal.ofReal (∫ x in ball (0 : E) R, |(u n).toLp x - u₀.toLp x| ^ q) := by
          rw [ofReal_integral_eq_lintegral_ofReal hd_int (.of_forall fun _ ↦ by positivity)]
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
        rw [hlin]
    simp_rw [h1]
    have hof : Tendsto (fun n ↦ ENNReal.ofReal (∫ x in ball (0 : E) R,
        |(u n).toLp x - u₀.toLp x| ^ q)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_q
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)] using
      ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto (0 : ℝ≥0∞)).comp hof
  have hu₀_mem : MemLp (u₀.toLp : E → ℝ) (ENNReal.ofReal (m * r))
      (volume.restrict (ball (0 : E) R)) := by
    rw [hmr_eq]; exact (memLp_of_le_critExp hs hN hq_ge2 hq_lt.le u₀).restrict _
  have hpdiff := tendsto_eLpNorm_abs_rpow_sub_zero hm1.le hr_gt1.le
    (fun n ↦ (Lp.aestronglyMeasurable (u n).toLp).restrict) hu₀_mem heLp_q
  have hw_r' : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal r')
      (volume.restrict (ball (0 : E) R)) :=
    memLp_norm_neg_rpow_ball hr'_pos hbm'_lt_N
  have hball_tend : Tendsto (fun n ↦ ∫ x in ball (0 : E) R,
      ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)) atTop (𝓝 0) := by
    have hprod_eLp : Tendsto (fun n ↦ eLpNorm
        (fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)) 1
        (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
      have hrhs0 : Tendsto (fun n ↦
          eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal r')
            (volume.restrict (ball (0 : E) R)) *
          eLpNorm (fun x : E ↦ |(u n).toLp x| ^ m - |u₀.toLp x| ^ m) (ENNReal.ofReal r)
            (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hpdiff (Or.inr hw_r'.eLpNorm_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hg_meas : AEStronglyMeasurable (fun x : E ↦ |(u n).toLp x| ^ m - |u₀.toLp x| ^ m)
          (volume.restrict (ball (0 : E) R)) :=
        (((Lp.aestronglyMeasurable (u n).toLp).restrict.norm.aemeasurable.pow_const m)
          |>.aestronglyMeasurable).sub
          (((Lp.aestronglyMeasurable u₀.toLp).restrict.norm.aemeasurable.pow_const m)
            |>.aestronglyMeasurable)
      simpa only [ENNReal.coe_one, one_mul] using
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := volume.restrict (ball (0 : E) R))
          (p := ENNReal.ofReal r') (q := ENNReal.ofReal r) (r := 1)
          (· * ·) (1 : ℝ≥0) (by fun_prop) hw_r'.aestronglyMeasurable hg_meas
          (.of_forall fun _ ↦ by simp [norm_mul])
    have hnorm_tend : Tendsto (fun n ↦ (eLpNorm
        (fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)) 1
        (volume.restrict (ball (0 : E) R))).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprod_eLp
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h1 := (integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm_pos hm_low hm_high
      (u n)).integrableOn (s := ball (0 : E) R)
    have h2 := (integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm_pos hm_low hm_high
      u₀).integrableOn (s := ball (0 : E) R)
    have hint_d : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m))
        (ball (0 : E) R) volume :=
      (h1.sub h2).congr_fun (fun x _ ↦ (mul_sub _ _ _).symm) isOpen_ball.measurableSet
    calc ‖∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖
        ≤ ∫ x in ball (0 : E) R, ‖‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖ :=
          norm_integral_le_integral_norm _
      _ = (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)) 1
            (volume.restrict (ball (0 : E) R))).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hint_d.aestronglyMeasurable]
          have hlin : (∫⁻ x in ball (0 : E) R,
                ‖‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖ₑ) =
              ENNReal.ofReal (∫ x in ball (0 : E) R,
                ‖‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_d.norm (.of_forall fun _ ↦ norm_nonneg _)]
            refine lintegral_congr fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
          rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hball_tend (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hint_n := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm_pos hm_low hm_high (u n)
  have hint_0 := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm_pos hm_low hm_high u₀
  have hsub_eq : (fun x : E ↦ ‖x‖ ^ (-b) * |(u n).toLp x| ^ m - ‖x‖ ^ (-b) * |u₀.toLp x| ^ m) =
      fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m) := by ext x; ring
  have hint_diff : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m))
      volume := hsub_eq ▸ hint_n.sub hint_0
  rw [Real.dist_eq, ← integral_sub hint_n hint_0,
    show (∫ x : E, (‖x‖ ^ (-b) * |(u n).toLp x| ^ m - ‖x‖ ^ (-b) * |u₀.toLp x| ^ m)) =
      ∫ x : E, ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m) from
      integral_congr_ae (.of_forall fun x ↦ (mul_sub _ _ _).symm),
    ← integral_add_compl (isOpen_ball (x := (0 : E)) (ε := R)).measurableSet hint_diff]
  have hball_n : |∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)| <
      ε / 2 := by simpa [Real.dist_eq] using hN₀ n hn
  have hcompl_n : |∫ x in (ball (0 : E) R)ᶜ,
      ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)| ≤ R ^ (-δ) * K_tail := by
    obtain ⟨hint'_n, hbd'_n⟩ := hC' (u n)
    obtain ⟨hint'_0, hbd'_0⟩ := hC' u₀
    have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : E) R)ᶜ,
        ‖‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖ ≤
          R ^ (-δ) * (‖x‖ ^ (-b') * |(u n).toLp x| ^ m + ‖x‖ ^ (-b') * |u₀.toLp x| ^ m) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
      have hx_pos : 0 < ‖x‖ := hR_pos.trans_le hx
      have hw_split : ‖x‖ ^ (-b) = ‖x‖ ^ (-δ) * ‖x‖ ^ (-b') := by
        rw [← Real.rpow_add hx_pos]; congr 1; dsimp [b']; ring
      have hwR : ‖x‖ ^ (-δ) ≤ R ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos hR_pos hx (neg_nonpos.mpr hδ_pos.le)
      have habs : |(|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)| ≤
          |(u n).toLp x| ^ m + |u₀.toLp x| ^ m :=
        (abs_sub _ _).trans <| by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) m),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) m)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        hw_split, mul_assoc, ← mul_add]
      exact mul_le_mul hwR
        (mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg (norm_nonneg x) _))
        (by positivity) (by positivity)
    calc |∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)|
        = ‖∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (ball (0 : E) R)ᶜ, ‖‖x‖ ^ (-b) * (|(u n).toLp x| ^ m - |u₀.toLp x| ^ m)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (ball (0 : E) R)ᶜ,
            R ^ (-δ) * (‖x‖ ^ (-b') * |(u n).toLp x| ^ m + ‖x‖ ^ (-b') * |u₀.toLp x| ^ m) :=
          integral_mono_ae hint_diff.integrableOn.norm
            (((hint'_n.add hint'_0).const_mul (R ^ (-δ))).integrableOn) hpt
      _ ≤ ∫ x : E,
            R ^ (-δ) * (‖x‖ ^ (-b') * |(u n).toLp x| ^ m + ‖x‖ ^ (-b') * |u₀.toLp x| ^ m) :=
          setIntegral_le_integral ((hint'_n.add hint'_0).const_mul (R ^ (-δ)))
            (.of_forall fun _ ↦ by positivity)
      _ = R ^ (-δ) * ((∫ x : E, ‖x‖ ^ (-b') * |(u n).toLp x| ^ m) +
            ∫ x : E, ‖x‖ ^ (-b') * |u₀.toLp x| ^ m) := by
          rw [integral_const_mul, integral_add hint'_n hint'_0]
      _ ≤ R ^ (-δ) * K_tail := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ‖u n‖ ^ m ≤ M₀ ^ m :=
            Real.rpow_le_rpow (norm_nonneg _) (hu_norm_le n) hm_pos.le
          have h2 : ‖u₀‖ ^ m ≤ M₀ ^ m :=
            Real.rpow_le_rpow (norm_nonneg _) hu₀_norm_le hm_pos.le
          dsimp [K_tail]; nlinarith
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hball_n (hcompl_n.trans htail_small.le)
    |>.trans_eq (add_halves ε))

end ScalingAndSingularWeak

/-! ### 2. Inhomogeneous Gagliardo–Nirenberg Quotient, Sharp Inequality, and Attainment -/

section GagliardoNirenbergQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inhomogeneous fractional Gagliardo–Nirenberg Rayleigh quotient
`[u]_{H^s}^{m θ} * ‖u‖_{L²}^{m (1 - θ)} / ∫ x, ‖x‖ ^ (-b) * |u x| ^ m`, where
`θ = inhomogGNExp E s b m`. -/
def inhomogGNQuotient (s b m : ℝ) (u : RealFracSobolev E s) : ℝ :=
  let θ := inhomogGNExp E s b m
  (u.fracSeminormSq ^ (m * θ / 2) * ‖u.toLp‖ ^ (m * (1 - θ))) /
    ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m

/-- Definitional formula for `RealFracSobolev.inhomogGNQuotient`. -/
theorem inhomogGNQuotient_def (s b m : ℝ) (u : RealFracSobolev E s) :
    inhomogGNQuotient s b m u =
      (u.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) *
          ‖u.toLp‖ ^ (m * (1 - inhomogGNExp E s b m))) /
        ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m :=
  by rfl

end GagliardoNirenbergQuotient

/-- The optimal inhomogeneous fractional Gagliardo–Nirenberg constant `C_GN`: the reciprocal of
the infimum of `inhomogGNQuotient s b m` over nonzero `u : RealFracSobolev E s`. -/
def inhomogGNConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s b m : ℝ) : ℝ :=
  (sInf (inhomogGNQuotient s b m '' {u : RealFracSobolev E s | u ≠ 0}))⁻¹

/-- Definitional formula for `RealFracSobolev.inhomogGNConst`. -/
theorem inhomogGNConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s b m : ℝ) :
    inhomogGNConst E s b m =
      (sInf (inhomogGNQuotient s b m '' {u : RealFracSobolev E s | u ≠ 0}))⁻¹ :=
  by rfl

section GagliardoNirenbergAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positivity of `∫ x, ‖x‖ ^ (-b) * |u x| ^ m` whenever `u ≠ 0` and the singular integral is
integrable. -/
theorem integral_norm_neg_rpow_mul_abs_rpow_pos {s b m : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : RealFracSobolev E s} (hu : u ≠ 0) :
    0 < ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
  have hint := integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs hN hb0 hm0 hm_low hm_high u
  have hnn : 0 ≤ᵐ[volume] fun x : E ↦ ‖x‖ ^ (-b) * |u.toLp x| ^ m :=
    .of_forall fun _ ↦ by positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm ?_)
  intro hzero
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have hu_ae0 : (u.toLp : E → ℝ) =ᵐ[volume] 0 := by
    have hN_pos : 0 < Module.finrank ℝ E := by
      exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
    have : Nontrivial E := Module.finrank_pos_iff.mp hN_pos
    have hnozero : ∀ᵐ x : E ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : E))
    filter_upwards [hae, hnozero] with x hx hx0
    have hw_pos : 0 < ‖x‖ ^ (-b) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) (-b)
    have hpow0 : |u.toLp x| ^ m = 0 := (mul_eq_zero.mp hx).resolve_left hw_pos.ne'
    have habs0 : |u.toLp x| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hm0.ne').mp hpow0
    exact abs_eq_zero.mp habs0
  exact hu (toLp_injective (Lp.ext (hu_ae0.trans (Lp.coeFn_zero ℝ 2 volume).symm)))

/-- Positivity of `fracSeminormSq u` and `‖u.toLp‖` for every nonzero `u : RealFracSobolev E s`. -/
theorem fracSeminormSq_pos_of_ne_zero {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {u : RealFracSobolev E s} (hu : u ≠ 0) :
    0 < u.fracSeminormSq ∧ 0 < ‖u.toLp‖ := by
  have hu_toLp : u.toLp ≠ 0 := fun h ↦ hu (toLp_injective (by simpa using h))
  refine ⟨lt_of_le_of_ne (fracSeminormSq_nonneg u) (Ne.symm fun hsq0 ↦ ?_),
    norm_pos_iff.mpr hu_toLp⟩
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs hN
  have htoReal0 : (eLpNorm u.toLp (critExpENN E s) volume).toReal = 0 := by
    have h1 := hC u; rw [hsq0, mul_zero] at h1
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have hcrit_ne0 : critExpENN E s ≠ 0 := by
    rw [critExpENN_def]; exact (ENNReal.ofReal_pos.mpr (critExp_pos hs hN)).ne'
  have heLp0 : eLpNorm u.toLp (critExpENN E s) volume = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right
      (memLp_critExp hs hN u).eLpNorm_ne_top
  have huae : (u.toLp : E → ℝ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hcrit_ne0).mp heLp0
  exact hu_toLp (Lp.ext (huae.trans (Lp.coeFn_zero ℝ 2 volume).symm))

/-- Scalar multiplication invariance of `inhomogGNQuotient`. -/
@[simp]
theorem inhomogGNQuotient_smul {s b m c : ℝ} (hc : c ≠ 0) (u : RealFracSobolev E s) :
    inhomogGNQuotient s b m (c • u) = inhomogGNQuotient s b m u := by
  set θ := inhomogGNExp E s b m
  have hca : 0 < |c| := abs_pos.mpr hc
  have hint_smul : (∫ x : E, ‖x‖ ^ (-b) * |(c • u).toLp x| ^ m) =
      |c| ^ m * ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m :=
    integral_norm_neg_rpow_mul_abs_rpow_smul c u
  rw [inhomogGNQuotient_def, inhomogGNQuotient_def, fracSeminormSq_smul, toLp_smul, norm_smul,
    Real.norm_eq_abs, ← toLp_smul c u, hint_smul,
    Real.mul_rpow (sq_nonneg c) (fracSeminormSq_nonneg u),
    Real.mul_rpow (abs_nonneg c) (norm_nonneg u.toLp),
    show (c ^ 2) ^ (m * θ / 2) = |c| ^ (m * θ) by
      rw [← sq_abs c, ← Real.rpow_natCast |c| 2, ← Real.rpow_mul (abs_nonneg c)]
      congr 1; push_cast; ring,
    show |c| ^ (m * θ) * u.fracSeminormSq ^ (m * θ / 2) *
        (|c| ^ (m * (1 - θ)) * ‖u.toLp‖ ^ (m * (1 - θ))) =
      |c| ^ m * (u.fracSeminormSq ^ (m * θ / 2) * ‖u.toLp‖ ^ (m * (1 - θ))) by
      rw [mul_mul_mul_comm, ← Real.rpow_add hca,
        show m * θ + m * (1 - θ) = m by ring],
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hca m).ne']

/-- Spatial dilation invariance of `inhomogGNQuotient` (`0 < s`, `0 < m`). -/
@[simp]
theorem inhomogGNQuotient_dilate {s b m : ℝ} (hs : 0 < s) (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (u : RealFracSobolev E s) :
    inhomogGNQuotient s b m (u.dilate hs.le hr) = inhomogGNQuotient s b m u := by
  set θ := inhomogGNExp E s b m
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hnorm_dil : ‖(u.dilate hs.le hr).toLp‖ = r ^ (-N / 2) * ‖u.toLp‖ := by
    calc ‖(u.dilate hs.le hr).toLp‖
        = Real.sqrt (‖(u.dilate hs.le hr).toLp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (r ^ (-N) * ‖u.toLp‖ ^ 2) := by rw [norm_toLp_dilate_sq hs.le hr u]
      _ = Real.sqrt ((r ^ (-N / 2)) ^ 2 * ‖u.toLp‖ ^ 2) := by
          congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
      _ = r ^ (-N / 2) * ‖u.toLp‖ := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _))]
  rw [inhomogGNQuotient_def, inhomogGNQuotient_def, fracSeminormSq_dilate hs.le hr, hnorm_dil,
    integral_norm_neg_rpow_mul_abs_rpow_dilate hs.le hr,
    Real.mul_rpow (Real.rpow_nonneg hr.le _) (fracSeminormSq_nonneg u),
    Real.mul_rpow (Real.rpow_nonneg hr.le _) (norm_nonneg u.toLp),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
    show r ^ ((2 * s - N) * (m * θ / 2)) * u.fracSeminormSq ^ (m * θ / 2) *
        (r ^ (-N / 2 * (m * (1 - θ))) * ‖u.toLp‖ ^ (m * (1 - θ))) =
      (r ^ ((2 * s - N) * (m * θ / 2)) * r ^ (-N / 2 * (m * (1 - θ)))) *
        (u.fracSeminormSq ^ (m * θ / 2) * ‖u.toLp‖ ^ (m * (1 - θ))) by ring,
    ← Real.rpow_add hr]
  have hexp : (2 * s - N) * (m * θ / 2) + -N / 2 * (m * (1 - θ)) = b - N := by
    dsimp [θ, N]; rw [inhomogGNExp_def]; field_simp [hs.ne', hm.ne']; ring
  rw [hexp, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne']

private theorem exists_normalized_dilate {s b m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hN : 2 * s < Module.finrank ℝ E) {u : RealFracSobolev E s} (hu : u ≠ 0) :
    ∃ u' : RealFracSobolev E s, u' ≠ 0 ∧ u'.fracSeminormSq = 1 ∧ ‖u'.toLp‖ = 1 ∧
      inhomogGNQuotient s b m u' = inhomogGNQuotient s b m u := by
  obtain ⟨hsemi_pos, hnorm_pos⟩ := fracSeminormSq_pos_of_ne_zero hs hN hu
  set r : ℝ := (‖u.toLp‖ ^ 2 / u.fracSeminormSq) ^ (1 / (2 * s))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hnorm_pos) hsemi_pos) _
  set ud := u.dilate hs.le hr_pos
  have hr_2s : r ^ (2 * s) = ‖u.toLp‖ ^ 2 / u.fracSeminormSq := by
    dsimp [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hsemi_eq_norm : ud.fracSeminormSq = ‖ud.toLp‖ ^ 2 := by
    rw [fracSeminormSq_dilate hs.le hr_pos, norm_toLp_dilate_sq hs.le hr_pos,
      show 2 * s - (Module.finrank ℝ E : ℝ) = 2 * s + -(Module.finrank ℝ E : ℝ) by ring,
      Real.rpow_add hr_pos, hr_2s]
    field_simp [hsemi_pos.ne']
  have hud_ne : ud ≠ 0 := by
    intro h0
    have hnorm0 : ‖ud.toLp‖ = 0 := by rw [h0, toLp_zero, norm_zero]
    rw [← sq_eq_zero_iff, norm_toLp_dilate_sq hs.le hr_pos] at hnorm0
    have hpos : 0 < r ^ (-(Module.finrank ℝ E : ℝ)) * ‖u.toLp‖ ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hr_pos _) (sq_pos_of_pos hnorm_pos)
    linarith
  have hnorm_ud_pos : 0 < ‖ud.toLp‖ := (fracSeminormSq_pos_of_ne_zero hs hN hud_ne).2
  set c : ℝ := ‖ud.toLp‖⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hnorm_ud_pos.ne'
  refine ⟨c • ud, smul_ne_zero hc_ne hud_ne, ?_, ?_, ?_⟩
  · rw [fracSeminormSq_smul, hsemi_eq_norm, ← mul_pow, inv_mul_cancel₀ hnorm_ud_pos.ne', one_pow]
  · rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_ud_pos)]
    exact inv_mul_cancel₀ hnorm_ud_pos.ne'
  · rw [inhomogGNQuotient_smul hc_ne, inhomogGNQuotient_dilate hs hm hr_pos]

private theorem exists_inhomogGNQuotient_lower_bound {s b m : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : RealFracSobolev E s, u ≠ 0 → L ≤ inhomogGNQuotient s b m u := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_norm_neg_rpow_mul_abs_rpow_le_of_gt (E := E) hs hN hb0 hm0 hm_low hm_high
  refine ⟨(C * (2 : ℝ) ^ (m / 2))⁻¹, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨u', _, hu'_semi, hu'_norm, hu'_eq⟩ := exists_normalized_dilate hs hm0 hN hu
  rw [← hu'_eq, inhomogGNQuotient_def, hu'_semi, hu'_norm, Real.one_rpow, Real.one_rpow, one_mul]
  have hu'_norm_sq : ‖u'‖ ^ 2 = 2 := by rw [norm_sq_eq, hu'_semi, hu'_norm]; norm_num
  have hnorm_u' : ‖u'‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u'), hu'_norm_sq]
  have hden_pos : 0 < ∫ x : E, ‖x‖ ^ (-b) * |u'.toLp x| ^ m :=
    integral_norm_neg_rpow_mul_abs_rpow_pos hs hN hb0 hm0 hm_low hm_high fun h0 ↦ by
      rw [h0, norm_zero] at hu'_norm_sq; linarith
  have hden_le : (∫ x : E, ‖x‖ ^ (-b) * |u'.toLp x| ^ m) ≤ C * (2 : ℝ) ^ (m / 2) := by
    refine (hC u').2.trans_eq ?_
    rw [hnorm_u', Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  rw [one_div, inv_le_inv₀ (by positivity) hden_pos]
  exact hden_le

/-- Positive lower bound and finiteness for `inhomogGNQuotient` across the admissible range. -/
theorem inhomogGNConst_pos {s b m : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    0 < inhomogGNConst E s b m := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  obtain ⟨L, hL_pos, hL⟩ :=
    exists_inhomogGNQuotient_lower_bound (E := E) hs hN hb0 hm0 hm_low hm_high
  obtain ⟨u₀, hu₀, _⟩ :=
    exists_nonzero_supported_in_open (E := E) (s := s) isOpen_univ univ_nonempty
  set S : Set ℝ := inhomogGNQuotient s b m '' {u : RealFracSobolev E s | u ≠ 0}
  have hS_ne : S.Nonempty := ⟨inhomogGNQuotient s b m u₀, u₀, hu₀, rfl⟩
  have hinf_pos : 0 < sInf S := lt_of_lt_of_le hL_pos (le_csInf hS_ne fun y ⟨u, hu, hy⟩ ↦
    hy ▸ hL u hu)
  rw [inhomogGNConst_def]
  exact inv_pos.mpr hinf_pos

/-- **Sharp inhomogeneous fractional Gagliardo–Nirenberg inequality**: for `0 < s`,
`2 * s < dim E`, `0 < b`, and `0 < m` with `2 - 2 * b / dim E < m < 2^*_s(b)`, every
`u : RealFracSobolev E s` satisfies
`∫ x, ‖x‖ ^ (-b) * |u x| ^ m ≤ inhomogGNConst E s b m * [u]_{H^s}^{m θ} * ‖u‖_{L²}^{m (1 - θ)}`.
-/
theorem integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst {s b m : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    (∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m) ≤
      inhomogGNConst E s b m * u.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) *
        ‖u.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ∫ x : E, ‖x‖ ^ (-b) * |(0 : RealFracSobolev E s).toLp x| ^ m = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [toLp_zero (E := E) (s := s) ▸ Lp.coeFn_zero ℝ 2 volume] with x hx
      rw [hx]; simp [Real.zero_rpow hm0.ne']
    rw [h0]
    exact mul_nonneg (mul_nonneg (inhomogGNConst_pos hs hN hb0 hm0 hm_low hm_high).le
      (Real.rpow_nonneg (fracSeminormSq_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  · obtain ⟨L, _, hL⟩ :=
      exists_inhomogGNQuotient_lower_bound (E := E) hs hN hb0 hm0 hm_low hm_high
    set S : Set ℝ := inhomogGNQuotient s b m '' {v : RealFracSobolev E s | v ≠ 0}
    have hS_bdd : BddBelow S := ⟨L, fun y ⟨v, hv, hy⟩ ↦ hy ▸ hL v hv⟩
    have hinf_le : sInf S ≤ inhomogGNQuotient s b m u := csInf_le hS_bdd ⟨u, hu, rfl⟩
    have hinf_pos : 0 < sInf S := by
      have hpos := inhomogGNConst_pos (E := E) hs hN hb0 hm0 hm_low hm_high
      rw [inhomogGNConst_def] at hpos; exact inv_pos.mp hpos
    have hden_pos : 0 < ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m :=
      integral_norm_neg_rpow_mul_abs_rpow_pos hs hN hb0 hm0 hm_low hm_high hu
    rw [inhomogGNQuotient_def] at hinf_le
    have h1 := (le_div_iff₀ hden_pos).mp hinf_le
    have h2 := (le_inv_mul_iff₀ hinf_pos).mpr h1
    rw [inhomogGNConst_def]
    linarith [mul_assoc (sInf S)⁻¹ (u.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2))
      (‖u.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)))]

/-- **Attainment of the optimal inhomogeneous fractional Gagliardo–Nirenberg constant**: for
`0 < s`, `2 * s < dim E`, `0 < b < 2 * s`, and `max 1 (2 - 2 * b / dim E) < m < 2^*_s(b)`, there
exists a normalized optimizer `Q : RealFracSobolev E s` with `Q ≠ 0`, `Q.fracSeminormSq = 1`,
`‖Q.toLp‖ = 1`, and `∫ x, ‖x‖ ^ (-b) * |Q x| ^ m = inhomogGNConst E s b m`. -/
theorem exists_inhomogGN_optimizer {s b m : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hbs : b < 2 * s) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ Q : RealFracSobolev E s, Q ≠ 0 ∧ Q.fracSeminormSq = 1 ∧ ‖Q.toLp‖ = 1 ∧
      (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) = inhomogGNConst E s b m := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hθ_pos : 0 < inhomogGNExp E s b m := inhomogGNExp_pos hs hN_pos hm0 hm_low
  have hθ_lt1 : inhomogGNExp E s b m < 1 := inhomogGNExp_lt_one hs hN hm0 hm_high
  set S : Set ℝ := inhomogGNQuotient s b m '' {u : RealFracSobolev E s | u ≠ 0}
  have hcgn_pos : 0 < inhomogGNConst E s b m :=
    inhomogGNConst_pos hs hN hb0 hm0 hm_low hm_high
  have hinf_pos : 0 < sInf S := by
    rw [inhomogGNConst_def] at hcgn_pos; exact inv_pos.mp hcgn_pos
  have hseq : ∀ n : ℕ, ∃ u : RealFracSobolev E s, u ≠ 0 ∧ u.fracSeminormSq = 1 ∧ ‖u.toLp‖ = 1 ∧
      inhomogGNQuotient s b m u < sInf S + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨u₀, hu₀, _⟩ :=
      exists_nonzero_supported_in_open (E := E) (s := s) isOpen_univ univ_nonempty
    have hS_ne : S.Nonempty := ⟨inhomogGNQuotient s b m u₀, u₀, hu₀, rfl⟩
    obtain ⟨y, ⟨v, hv, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    obtain ⟨u, hu, hu_semi, hu_norm, hu_eq⟩ :=
      exists_normalized_dilate (b := b) (m := m) hs hm0 hN hv
    exact ⟨u, hu, hu_semi, hu_norm, hu_eq.symm ▸ hy_lt⟩
  choose u hu_ne hu_semi hu_norm hu_quot using hseq
  have hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M := ⟨Real.sqrt 2, fun n ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq, hu_semi n, hu_norm n]; norm_num⟩
  obtain ⟨Q, φ, hφ, hweak⟩ := exists_weak_tendsto_subseq hbdd
  have hquot_lim : Tendsto (fun n ↦ inhomogGNQuotient s b m (u (φ n))) atTop (𝓝 (sInf S)) := by
    have hinv_tend : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).comp hφ.tendsto_atTop
    have hrhs_tend : Tendsto (fun n : ℕ ↦ sInf S + ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 (sInf S)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun n ↦ csInf_le ⟨0, fun y ⟨w, _, hy⟩ ↦ hy ▸ by
        rw [inhomogGNQuotient_def]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (fracSeminormSq_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ by positivity)⟩
        ⟨u (φ n), hu_ne (φ n), rfl⟩) (fun n ↦ (hu_quot (φ n)).le)
  have hden_eq : ∀ n, ∫ x : E, ‖x‖ ^ (-b) * |(u (φ n)).toLp x| ^ m =
      (inhomogGNQuotient s b m (u (φ n)))⁻¹ := fun n ↦ by
    rw [inhomogGNQuotient_def, hu_semi, hu_norm, Real.one_rpow, Real.one_rpow, one_mul, one_div,
      inv_inv]
  have hden_tend : Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |(u (φ n)).toLp x| ^ m) atTop
      (𝓝 (inhomogGNConst E s b m)) := by
    simp_rw [hden_eq]; rw [inhomogGNConst_def]; exact hquot_lim.inv₀ hinf_pos.ne'
  have hQ_den : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) = inhomogGNConst E s b m :=
    tendsto_nhds_unique (tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak_of_gt hs hN hb0 hbs hm1
      hm_low hm_high hweak) hden_tend
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hzero : ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hQ0 ▸ toLp_zero (E := E) (s := s) ▸ Lp.coeFn_zero ℝ 2 volume] with x hx
      rw [hx]; simp [Real.zero_rpow hm0.ne']
    linarith
  have hQ_semi_le : Q.fracSeminormSq ≤ 1 := le_of_tendsto (tendsto_fracSeminormSq_sub_of_weak hweak)
    (.of_forall fun n ↦ by rw [hu_semi]; linarith [fracSeminormSq_nonneg (u (φ n) - Q)])
  have hQ_norm_le : ‖Q.toLp‖ ≤ 1 := by
    have hsq : ‖Q.toLp‖ ^ 2 ≤ 1 := le_of_tendsto (tendsto_toLp_norm_sq_sub_of_weak hweak)
      (.of_forall fun n ↦ by rw [hu_norm, one_pow]; linarith [sq_nonneg ‖(u (φ n) - Q).toLp‖])
    nlinarith [norm_nonneg Q.toLp]
  have hGN_Q := integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst hs hN hb0 hm0 hm_low hm_high Q
  rw [hQ_den] at hGN_Q
  have hsemi_rpow_le : Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) ≤ 1 :=
    Real.rpow_le_one (fracSeminormSq_nonneg Q) hQ_semi_le (by positivity)
  have hnorm_rpow_le : ‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg Q.toLp) hQ_norm_le (mul_nonneg hm0.le (sub_nonneg.mpr hθ_lt1.le))
  have hprod_ge : 1 ≤ Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) *
      ‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) :=
    (mul_le_mul_iff_right₀ hcgn_pos).mp (by
      linarith [mul_assoc (inhomogGNConst E s b m)
        (Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2))
        (‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)))])
  have hsemi_rpow_eq : Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) = 1 :=
    le_antisymm hsemi_rpow_le (hprod_ge.trans (mul_le_of_le_one_right
      (Real.rpow_nonneg (fracSeminormSq_nonneg Q) _) hnorm_rpow_le))
  have hnorm_rpow_eq : ‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) = 1 :=
    le_antisymm hnorm_rpow_le (hprod_ge.trans (mul_le_of_le_one_left
      (Real.rpow_nonneg (norm_nonneg Q.toLp) _) hsemi_rpow_le))
  obtain ⟨hQ_semi_pos, hQ_norm_pos⟩ := fracSeminormSq_pos_of_ne_zero hs hN hQ_ne
  refine ⟨Q, hQ_ne, ?_, ?_, hQ_den⟩
  · by_contra hne
    have := Real.rpow_lt_one hQ_semi_pos.le (lt_of_le_of_ne hQ_semi_le hne)
      (by positivity : 0 < m * inhomogGNExp E s b m / 2)
    linarith
  · by_contra hne
    have := Real.rpow_lt_one hQ_norm_pos.le (lt_of_le_of_ne hQ_norm_le hne)
      (mul_pos hm0 (sub_pos.mpr hθ_lt1))
    linarith

private theorem aemeasurable_comp_add_swap {g : E → ℝ} (hg : AEMeasurable g volume) :
    AEMeasurable (fun p : E × E ↦ g (p.2 + p.1)) (volume.prod volume) :=
  ((hg.comp_fst).comp_quasiMeasurePreserving
    (measurePreserving_add_prod volume volume).quasiMeasurePreserving).comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap).quasiMeasurePreserving

private theorem sq_sub_sq_abs_sub' (a b : ℝ) :
    (a - b) ^ 2 - (|a| - |b|) ^ 2 =
      4 * (max a 0 * max (-b) 0 + max (-a) 0 * max b 0) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_right (neg_nonpos.mpr hb),
      max_eq_right (neg_nonpos.mpr ha)]; ring
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_left ha, max_eq_left (neg_nonneg.mpr hb),
      max_eq_right (neg_nonpos.mpr ha)]; ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha),
      max_eq_left hb]; ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right ha, max_eq_right hb]; ring

/-- Gagliardo sign-rigidity: if `fracSeminormSq (RealFracSobolev.abs hs hs₁ w) = fracSeminormSq w`
(`0 < s < 1`, `2 * s < dim E`), then `(0 ≤ᵐ w.toLp) ∨ (w.toLp ≤ᵐ 0)`. -/
private theorem nonneg_ae_or_nonpos_ae_of_fracSeminormSq_abs_eq {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (w : RealFracSobolev E s)
    (heq : fracSeminormSq (RealFracSobolev.abs hs hs₁ w) = fracSeminormSq w) :
    (0 ≤ᵐ[volume] (w.toLp : E → ℝ)) ∨ ((w.toLp : E → ℝ) ≤ᵐ[volume] 0) := by
  have hN_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
  have : Nontrivial E := Module.finrank_pos_iff.mp hN_pos
  set f : Lp ℝ 2 (volume : Measure E) := w.toLp
  set fa : Lp ℝ 2 (volume : Measure E) := (RealFracSobolev.abs hs hs₁ w).toLp
  have hgag_eq : gagliardoLIntegral s fa = gagliardoLIntegral s f := by
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ (RealFracSobolev.abs hs hs₁ w),
      gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ w, heq]
  have hgag_fin : gagliardoLIntegral s fa ≠ ⊤ := by
    rw [gagliardoLIntegral_eq_mul_fracSeminormSq hs hs₁ (RealFracSobolev.abs hs hs₁ w)]
    exact ENNReal.mul_ne_top (gagliardoConst_ne_top hs hs₁) ENNReal.ofReal_ne_top
  set α : ℝ := -((Module.finrank ℝ E : ℝ) + 2 * s)
  let G : E → ℝ≥0∞ := fun h ↦ ‖h‖ₑ ^ α * ∫⁻ x : E, ‖fa (x + h) - fa x‖ₑ ^ 2
  let F : E → ℝ≥0∞ := fun h ↦ ‖h‖ₑ ^ α * ∫⁻ x : E, ‖f (x + h) - f x‖ₑ ^ 2
  have hG_meas : AEMeasurable G volume := by
    have hm : AEMeasurable (Function.uncurry fun h x : E ↦ ‖fa (x + h) - fa x‖ₑ ^ 2)
        (volume.prod volume) :=
      ((aemeasurable_comp_add_swap (Lp.aestronglyMeasurable fa).aemeasurable).sub
        (Lp.aestronglyMeasurable fa).aemeasurable.comp_snd).eNorm.pow_const 2
    exact (measurable_id.eNorm.pow_const α).aemeasurable.mul hm.lintegral_prod_right'
  have hGF_le : G ≤ F := fun h ↦ by
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [abs_toLp_ae hs hs₁ w,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (abs_toLp_ae hs hs₁ w)] with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx]; gcongr
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub (f (x + h)) (f x))
  have hG_fin : ∫⁻ h : E, G h ≠ ⊤ := by rwa [← gagliardoLIntegral_def]
  have hsub_zero : ∫⁻ h : E, (F h - G h) = 0 := by
    rw [lintegral_sub' hG_meas hG_fin (.of_forall hGF_le),
      ← gagliardoLIntegral_def s f, ← gagliardoLIntegral_def s fa, hgag_eq, tsub_self]
  let P : E → E → ℝ≥0∞ := fun h x ↦
    ENNReal.ofReal (4 * (max (f (x + h)) 0 * max (-f x) 0 + max (-f (x + h)) 0 * max (f x) 0))
  have hP_meas : ∀ h : E, AEMeasurable (P h) volume := fun h ↦
    ENNReal.measurable_ofReal.comp_aemeasurable <| aemeasurable_const.mul
      ((((Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving).max aemeasurable_const
        |>.mul ((Lp.aestronglyMeasurable f).aemeasurable.neg.max aemeasurable_const)).add
        ((((Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume h).quasiMeasurePreserving).neg.max aemeasurable_const
          |>.mul ((Lp.aestronglyMeasurable f).aemeasurable.max aemeasurable_const))))
  have hP_le : ∀ᵐ h : E ∂volume, ‖h‖ₑ ^ α * (∫⁻ x : E, P h x) ≤ F h - G h := by
    filter_upwards [(ae_lt_top' hG_meas hG_fin).mono fun _ h ↦ h.ne] with h hG_top
    have hpt : ∀ᵐ x : E ∂volume, ‖fa (x + h) - fa x‖ₑ ^ 2 + P h x = ‖f (x + h) - f x‖ₑ ^ 2 := by
      filter_upwards [abs_toLp_ae hs hs₁ w,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (abs_toLp_ae hs hs₁ w)] with x hx hxh
      simp only [Function.comp_apply] at hxh
      have hsq_r : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (_root_.abs_nonneg _), sq_abs]
      rw [hxh, hx, hsq_r, hsq_r, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
      congr 1; linarith [sq_sub_sq_abs_sub' (f (x + h)) (f x)]
    have hsum := (lintegral_add_right' _ (hP_meas h)).symm.trans (lintegral_congr_ae hpt)
    have heq_FG : ‖h‖ₑ ^ α * (∫⁻ x : E, P h x) + G h = F h := by
      dsimp only [F, G]; rw [add_comm, ← mul_add, hsum]
    exact (ENNReal.add_le_add_iff_right hG_top).mp (heq_FG.le.trans le_tsub_add)
  have hf_add := aemeasurable_comp_add_swap (Lp.aestronglyMeasurable f).aemeasurable
  have hf_snd : AEMeasurable (fun p : E × E ↦ f p.2) (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).aemeasurable.comp_snd
  have hQ_meas : AEMeasurable
      (fun p : E × E ↦ ‖p.1‖ₑ ^ α * ENNReal.ofReal (max (f (p.2 + p.1)) 0 * max (-f p.2) 0))
      (volume.prod volume) :=
    (measurable_fst.eNorm.pow_const α).aemeasurable.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hf_add.max aemeasurable_const).mul (hf_snd.neg.max aemeasurable_const)))
  have hQ_int_zero :
      ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ α * ENNReal.ofReal (max (f (x + h)) 0 * max (-f x) 0) = 0 := by
    refine le_antisymm ?_ (by positivity)
    rw [← hsub_zero]
    refine lintegral_mono_ae (hP_le.mono fun h hPh ↦ ?_)
    calc (∫⁻ x : E, ‖h‖ₑ ^ α * ENNReal.ofReal (max (f (x + h)) 0 * max (-f x) 0))
        ≤ ∫⁻ x : E, ‖h‖ₑ ^ α * P h x := lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (by
              have h1 : 0 ≤ max (f (x + h)) 0 * max (-f x) 0 := by positivity
              have h2 : 0 ≤ max (-f (x + h)) 0 * max (f x) 0 := by positivity
              linarith)) (by positivity)
      _ = ‖h‖ₑ ^ α * ∫⁻ x : E, P h x := lintegral_const_mul'' _ (hP_meas h)
      _ ≤ F h - G h := hPh
  have hQ_ae : ∀ᵐ p : E × E ∂(volume.prod volume),
      ‖p.1‖ₑ ^ α * ENNReal.ofReal (max (f (p.2 + p.1)) 0 * max (-f p.2) 0) = 0 := by
    rwa [← lintegral_prod _ hQ_meas, lintegral_eq_zero_iff' hQ_meas] at hQ_int_zero
  have hprod_ae : ∀ᵐ p : E × E ∂(volume.prod volume),
      ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0) = 0 := by
    filter_upwards [hQ_ae, Measure.quasiMeasurePreserving_fst.ae
      (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with p hp hp0
    have hof := (mul_eq_zero.mp hp).resolve_left
      (ENNReal.rpow_pos (eNorm_pos.mpr hp0) eNorm_ne_top).ne'
    rwa [ENNReal.ofReal_mul (le_max_right _ _)] at hof
  have hM_prod : AEMeasurable
      (fun p : E × E ↦ ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0))
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (hf_add.max aemeasurable_const)).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable (hf_snd.neg.max aemeasurable_const))
  have hm_neg : AEMeasurable (fun y : E ↦ ENNReal.ofReal (max (-f y) 0)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.aestronglyMeasurable f).aemeasurable.neg.max aemeasurable_const)
  have hprod_int :
      (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) * (∫⁻ x : E, ENNReal.ofReal (max (-f x) 0)) = 0 := by
    have h0 : ∫⁻ p : E × E,
        ENNReal.ofReal (max (f (p.2 + p.1)) 0) * ENNReal.ofReal (max (-f p.2) 0)
        ∂(volume.prod volume) = 0 := (lintegral_eq_zero_iff' hM_prod).mpr hprod_ae
    rw [lintegral_prod_symm _ hM_prod] at h0
    have hinner : ∀ x : E,
        (∫⁻ h : E, ENNReal.ofReal (max (f (x + h)) 0) * ENNReal.ofReal (max (-f x) 0)) =
          (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) * ENNReal.ofReal (max (-f x) 0) := fun x ↦ by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      congr 1; simpa only [add_comm x] using
        lintegral_add_right_eq_self (fun y : E ↦ ENNReal.ofReal (max (f y) 0)) x
    simp_rw [hinner] at h0
    rwa [lintegral_const_mul'' (∫⁻ y : E, ENNReal.ofReal (max (f y) 0)) hm_neg] at h0
  rcases mul_eq_zero.mp hprod_int with hpos0 | hneg0
  · right
    have hm : AEMeasurable (fun y : E ↦ ENNReal.ofReal (max (f y) 0)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable f).aemeasurable.max aemeasurable_const)
    filter_upwards [(lintegral_eq_zero_iff' hm).mp hpos0] with y hy
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff] at hy; exact hy.1
  · left
    filter_upwards [(lintegral_eq_zero_iff' hm_neg).mp hneg0] with x hx
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff, neg_nonpos] at hx; exact hx.1

/-- **Sign-definiteness of Gagliardo–Nirenberg optimizers**: when `0 < s < 1`, `2 * s < dim E`,
and `0 < b < 2 * s`, every optimizer `Q` satisfies `0 ≤ᵐ Q.toLp` or `Q.toLp ≤ᵐ 0`. -/
theorem sign_ae_of_inhomogGN_optimizer {s b m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hm0 : 0 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {Q : RealFracSobolev E s} (hQ_ne : Q ≠ 0)
    (hQ_eq : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) =
      inhomogGNConst E s b m * Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) *
        ‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m))) :
    (0 ≤ᵐ[volume] (Q.toLp : E → ℝ)) ∨ ((Q.toLp : E → ℝ) ≤ᵐ[volume] 0) := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hcgn_pos : 0 < inhomogGNConst E s b m :=
    inhomogGNConst_pos hs₀ hN hb0 hm0 hm_low hm_high
  obtain ⟨_, hQ_norm_pos⟩ := fracSeminormSq_pos_of_ne_zero hs₀ hN hQ_ne
  set Qa := RealFracSobolev.abs hs₀ hs₁ Q
  have hGN_Qa := integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst hs₀ hN hb0 hm0 hm_low
    hm_high Qa
  have hint_eq : (∫ x : E, ‖x‖ ^ (-b) * |Qa.toLp x| ^ m) =
      ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m :=
    integral_congr_ae
      ((abs_toLp_ae hs₀ hs₁ Q).mono fun x hx ↦ by dsimp only; rw [hx, abs_abs])
  rw [hint_eq, hQ_eq, norm_toLp_abs hs₀ hs₁] at hGN_Qa
  have hsemi_le := fracSeminormSq_abs_le hs₀ hs₁ Q
  have htheta_pos : 0 < m * inhomogGNExp E s b m / 2 :=
    half_pos (mul_pos hm0 (inhomogGNExp_pos hs₀ hN_pos hm0 hm_low))
  have hsemi_ge : Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) ≤
      Qa.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) := by
    have hc_pos : 0 < inhomogGNConst E s b m * ‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) :=
      mul_pos hcgn_pos (Real.rpow_pos_of_pos hQ_norm_pos _)
    nlinarith [mul_assoc (inhomogGNConst E s b m)
      (Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2))
      (‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m))),
      mul_assoc (inhomogGNConst E s b m)
        (Qa.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2))
        (‖Q.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)))]
  have hsemi_eq : Qa.fracSeminormSq = Q.fracSeminormSq := by
    refine le_antisymm hsemi_le ?_
    by_contra hlt
    have := Real.rpow_lt_rpow (fracSeminormSq_nonneg _) (not_le.mp hlt) htheta_pos
    linarith
  exact nonneg_ae_or_nonpos_ae_of_fracSeminormSq_abs_eq hs₀ hs₁ hN Q hsemi_eq

/-- **Existence of a nonnegative radial nonincreasing normalized optimizer**: when `0 < s < 1`,
`2 * s < dim E`, `0 < b < 2 * s`, and `max 1 (2 - 2 * b / dim E) < m < 2^*_s(b)`, there exists
`Q : RealFracSobolev E s` with `Q ≠ 0`, `Q.fracSeminormSq = 1`, `‖Q.toLp‖ = 1`,
`0 ≤ᵐ Q.toLp`, `Q.toLp =ᵐ symmRearrFun Q`, and
`∫ x, ‖x‖ ^ (-b) * |Q x| ^ m = inhomogGNConst E s b m`. -/
theorem exists_symmRearr_inhomogGN_optimizer {s b m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) /
      ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ Q : RealFracSobolev E s, Q ≠ 0 ∧ Q.fracSeminormSq = 1 ∧ ‖Q.toLp‖ = 1 ∧
      (0 ≤ᵐ[volume] (Q.toLp : E → ℝ)) ∧ (Q.toLp =ᵐ[volume] symmRearrFun Q) ∧
      (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) = inhomogGNConst E s b m := by
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hθ_pos : 0 < inhomogGNExp E s b m := inhomogGNExp_pos hs₀ hN_pos hm0 hm_low
  obtain ⟨Q₀, hQ₀_ne, hQ₀_semi, hQ₀_norm, hQ₀_den⟩ :=
    exists_inhomogGN_optimizer (E := E) hs₀ hN hb0 hbs hm1 hm_low hm_high
  set Q := symmRearr hs₀ hs₁ Q₀
  have hQ_norm : ‖Q.toLp‖ = 1 := by rw [norm_symmRearr_toLp hs₀ hs₁, hQ₀_norm]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    rw [h0, toLp_zero, norm_zero] at hQ_norm; norm_num at hQ_norm
  have hQ_semi_le : Q.fracSeminormSq ≤ 1 :=
    (fracSeminormSq_symmRearr_le hs₀ hs₁ Q₀).trans_eq hQ₀_semi
  have hQ_den_ge : inhomogGNConst E s b m ≤ ∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m := by
    have hint_rearr : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * symmRearrFun Q₀ x ^ m) volume :=
      (integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs₀ hN hb0 hm0 hm_low hm_high Q).congr
        ((symmRearr_toLp_ae hs₀ hs₁ Q₀).mono fun x hx ↦ by
          dsimp only; rw [hx, abs_of_nonneg (symmRearrFun_nonneg Q₀ x)])
    have hhl := integral_norm_rpow_mul_symmRearrFun_le hb0 hm0 Q₀
      (integrable_norm_neg_rpow_mul_abs_rpow_of_gt hs₀ hN hb0 hm0 hm_low hm_high Q₀) hint_rearr
    have hcongr : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) =
        ∫ x : E, ‖x‖ ^ (-b) * symmRearrFun Q₀ x ^ m :=
      integral_congr_ae ((symmRearr_toLp_ae hs₀ hs₁ Q₀).mono fun x hx ↦ by
        dsimp only; rw [hx, abs_of_nonneg (symmRearrFun_nonneg Q₀ x)])
    rw [hcongr]; exact hQ₀_den.symm.le.trans hhl
  have hGN_Q :=
    integral_norm_neg_rpow_mul_abs_rpow_le_inhomogGNConst hs₀ hN hb0 hm0 hm_low hm_high Q
  rw [hQ_norm, Real.one_rpow, mul_one] at hGN_Q
  have hcgn_pos := inhomogGNConst_pos (E := E) hs₀ hN hb0 hm0 hm_low hm_high
  have hsemi_rpow_ge : 1 ≤ Q.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) :=
    (mul_le_mul_iff_right₀ hcgn_pos).mp (by rw [mul_one]; exact hQ_den_ge.trans hGN_Q)
  have hQ_semi : Q.fracSeminormSq = 1 := by
    obtain ⟨hpos, _⟩ := fracSeminormSq_pos_of_ne_zero hs₀ hN hQ_ne
    by_contra hne
    have := Real.rpow_lt_one hpos.le (lt_of_le_of_ne hQ_semi_le hne)
      (by positivity : 0 < m * inhomogGNExp E s b m / 2)
    linarith
  have hQ_den : (∫ x : E, ‖x‖ ^ (-b) * |Q.toLp x| ^ m) = inhomogGNConst E s b m :=
    le_antisymm (hGN_Q.trans (by rw [hQ_semi, Real.one_rpow, mul_one])) hQ_den_ge
  have hQ_nn : 0 ≤ᵐ[volume] (Q.toLp : E → ℝ) :=
    (symmRearr_toLp_ae hs₀ hs₁ Q₀).mono fun x hx ↦ hx ▸ symmRearrFun_nonneg Q₀ x
  have hQ_symm : Q.toLp =ᵐ[volume] symmRearrFun Q := by
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
    have hsch : (fun x : E ↦ ENNReal.ofReal |Q.toLp x|) =ᵐ[volume]
        TauCeti.schwarzRearrangement volume (fun y : E ↦ ENNReal.ofReal |Q₀.toLp y|) := by
      filter_upwards [symmRearr_toLp_ae hs₀ hs₁ Q₀,
        compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx hx0
      rw [hx, abs_of_nonneg (symmRearrFun_nonneg Q₀ x), symmRearrFun_apply]
      have hbr : 0 < volume (ball (0 : E) ‖x‖) :=
        Metric.measure_ball_pos volume 0 (norm_pos_iff.mpr hx0)
      have hfin : (∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) ≠ ⊤ := by
        have h2 := (Lp.memLp Q₀.toLp).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable Q₀.toLp)] at h2
        simp only [ENNReal.toReal_ofNat, one_div] at h2
        intro htop2
        have hpt : (∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) =
            ∫⁻ y : E, ‖Q₀.toLp y‖ₑ ^ (2 : ℝ) :=
          lintegral_congr fun y ↦ by simp [Real.eNorm_eq_ofReal_abs]
        rw [hpt] at htop2
        rw [htop2, ENNReal.top_rpow_of_pos (by norm_num)] at h2; exact h2.ne rfl
      set c : ℝ≥0∞ := ((∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) /
        volume (ball (0 : E) ‖x‖)) ^ (2 : ℝ)⁻¹ + 1
      have hc_fin : c ≠ ⊤ := ENNReal.add_ne_top.2
        ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top hfin hbr.ne'),
          ENNReal.one_ne_top⟩
      have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one le_add_self
      refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top hc_fin ?_)
      rw [TauCeti.schwarzRearrangement_def]
      refine iSup₂_le fun t ht ↦ le_of_not_gt fun hct ↦ ?_
      have hm_abs : AEMeasurable (fun y : E ↦ ENNReal.ofReal |Q₀.toLp y|) volume :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (Lp.aestronglyMeasurable Q₀.toLp).norm.aemeasurable
      have hcheb := (measure_mono (fun (y : E)
          (hy : y ∈ {y : E | t < ENNReal.ofReal |Q₀.toLp y|}) ↦
          ENNReal.rpow_le_rpow (hct.trans hy).le zero_le_two)).trans
        (meas_ge_le_lintegral_div (hm_abs.pow_const 2) (ENNReal.rpow_pos hc_pos hc_fin).ne'
          (ENNReal.rpow_ne_top_of_nonneg zero_le_two hc_fin))
      have hcp_ge : (∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) /
          volume (ball (0 : E) ‖x‖) ≤ c ^ (2 : ℝ) := by
        calc _ = (((∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) /
                volume (ball (0 : E) ‖x‖)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
          _ ≤ c ^ (2 : ℝ) := ENNReal.rpow_le_rpow le_self_add zero_le_two
      have hle : (∫⁻ y : E, ENNReal.ofReal |Q₀.toLp y| ^ (2 : ℝ)) / c ^ (2 : ℝ) ≤
          volume (ball (0 : E) ‖x‖) := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.rpow_pos hc_pos hc_fin).ne')
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg zero_le_two hc_fin)), mul_comm]
        exact (ENNReal.div_le_iff_le_mul (Or.inl hbr.ne') (Or.inl measure_ball_lt_top.ne)).1 hcp_ge
      exact ht.not_ge (hcheb.trans hle)
    have hidemp := (TauCeti.schwarzRearrangement_congr_ae volume hsch).trans
      (TauCeti.schwarzRearrangement_schwarzRearrangement volume
        (fun y : E ↦ ENNReal.ofReal |Q₀.toLp y|))
    filter_upwards [symmRearr_toLp_ae hs₀ hs₁ Q₀] with x hx
    rw [hx, symmRearrFun_apply, symmRearrFun_apply, hidemp]
  exact ⟨Q, hQ_ne, hQ_semi, hQ_norm, hQ_nn, hQ_symm, hQ_den⟩

/-- **Optimality of `inhomogGNConst E s b m`**: for every `C < inhomogGNConst E s b m`, there
exists `u : RealFracSobolev E s` violating the inequality with constant `C`. -/
theorem exists_inhomogGN_counterexample_of_lt {s b m C : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) (hm1 : 1 < m)
    (hm_low : 2 - 2 * b / (Module.finrank ℝ E : ℝ) < m)
    (hm_high : m < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hC : C < inhomogGNConst E s b m) :
    ∃ u : RealFracSobolev E s,
      C * u.fracSeminormSq ^ (m * inhomogGNExp E s b m / 2) *
        ‖u.toLp‖ ^ (m * (1 - inhomogGNExp E s b m)) <
      ∫ x : E, ‖x‖ ^ (-b) * |u.toLp x| ^ m := by
  obtain ⟨Q, _, hsemi, hnorm, hden⟩ :=
    exists_inhomogGN_optimizer (E := E) hs hN hb0 hbs hm1 hm_low hm_high
  refine ⟨Q, ?_⟩
  rw [hsemi, hnorm, hden, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
  exact hC

end GagliardoNirenbergAttainment

end TauCeti.RealFracSobolev
