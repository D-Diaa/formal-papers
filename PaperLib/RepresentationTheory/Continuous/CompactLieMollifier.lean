module

public import PaperLib.RepresentationTheory.Continuous.CompactLieAhlfors
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Group.Integral

/-!
# Constructive Radial Smooth Bump Mollifiers on Compact Lie Groups

This module constructs the radial smooth bump mollifier family
`φ_r(g) = c_r * φ̃(r ^ (-1 / n) * ρ(g))` (normalized so `∫ g, φ_r g ∂haarProb G = 1`) associated to
a radial smooth bump `φ̃ : ContDiffBump (0 : ℝ)` and a continuous symmetric conjugation-invariant
locally $n$-Ahlfors regular gauge `ρ : G → ℝ` on a compact Hausdorff topological group `G`
(and in particular `TauCeti.IrrepModel.traceDist Δ` on any positive-dimensional compact Hausdorff
smooth Lie group `G`).

## Main declarations

* `TauCeti.radialMollifierNorm`, `TauCeti.radialMollifierNorm_def`,
  `TauCeti.radialMollifier`, `TauCeti.radialMollifier_def`, `TauCeti.radialMollifier_apply`:
  normalization constant `c_r` and radial bump mollifier `φ_r(g) = c_r * φ̃(r ^ (-1 / n) * ρ g)`.
* `TauCeti.radialMollifier_nonneg`, `TauCeti.continuous_radialMollifier`,
  `TauCeti.integrable_radialMollifier`, `TauCeti.radialMollifier_inv`,
  `TauCeti.radialMollifier_conj`, `TauCeti.integral_radialMollifier`,
  `TauCeti.radialMollifier_one`, `TauCeti.abs_radialMollifier_le`:
  pointwise nonnegativity, continuity, integrability, symmetry, class-function invariance, unit
  integral, and attainment of the supremum `c_r` at `1 : G`.
* `TauCeti.radialMollifier_sup_bounds`, `TauCeti.radialMollifier_l2_bounds`,
  `TauCeti.radialMollifier_conv_comm`, `TauCeti.radialMollifier_tail_decay`,
  `TauCeti.radialMollifier_l1_translate_le`, `TauCeti.radialMollifier_l1_mul_inv_le`:
  the five structural estimates for radial smooth bump mollifiers:
  (1) `c_r ≍ r⁻¹`, (2) `‖φ_r‖₂ ≍ r⁻¹/²`, (3) convolution commutativity `φ_r * φ_s = φ_s * φ_r`,
  (4) super-polynomial tail decay `∫_{ρ ≥ t^{1/n}} φ_r ≤ C_N (r / t)^N`, and
  (5) `L¹`-translation Lipschitz bounds `∫ |φ_r(h⁻¹ * g) - φ_r(g)| ≤ C' * ρ(h) / r^{1/n}`.
* `TauCeti.IrrepModel.exists_traceDist_radialMollifier_bounds`:
  specialization to `TauCeti.IrrepModel.traceDist Δ` on any positive-dimensional compact Hausdorff
  smooth Lie group `G` (`0 < Module.finrank ℝ E`).
* `TauCeti.exists_circle_radialMollifier_bounds`,
  `TauCeti.not_exists_radialMollifier_sup_blowup_zmod2`:
  positive `[Nontrivial]` witness on `Circle` ($n = 1$) and negative witness on
  `Multiplicative (ZMod 2)` ($n = 0$).
-/

@[expose] public section

open Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace TauCeti

/-! ### 1. Radial Bump Lipschitz Helper and Mollifier Definitions -/

section MollifierDefs

private lemma exists_lipschitz_contDiffBump (φ : ContDiffBump (0 : ℝ)) :
    ∃ L_φ > 0, ∀ x y : ℝ, |φ x - φ y| ≤ L_φ * |x - y| := by
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ (φ : ℝ → ℝ) x) :=
    (φ.contDiff (n := (1 : ℕ))).differentiable one_ne_zero
  have hcont_fderiv : Continuous (fderiv ℝ (fun x : ℝ ↦ (φ : ℝ → ℝ) x)) :=
    (φ.contDiff (n := (1 : ℕ))).continuous_fderiv one_ne_zero
  have hsupp_zero : ∀ x : ℝ, φ.rOut < |x| → fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x = 0 := by
    intro x hx
    have hev : (fun t : ℝ ↦ (φ : ℝ → ℝ) t) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {t : ℝ | φ.rOut < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact φ.zero_of_le_dist (by simpa [Real.dist_eq] using ht.le)
    rw [hev.fderiv_eq]; simp
  obtain ⟨x_max, -, hx_max⟩ := (isCompact_closedBall (0 : ℝ) φ.rOut).exists_isMaxOn
    ⟨0, mem_closedBall_self φ.rOut_pos.le⟩ (continuous_norm.comp hcont_fderiv).continuousOn
  let M : ℝ := ‖fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x_max‖ + 1
  have hM_pos : 0 < M := by positivity
  have hbound : ∀ x : ℝ, ‖fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x‖₊ ≤ ⟨M, hM_pos.le⟩ := by
    intro x
    change ‖fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x‖ ≤ M
    by_cases hx : |x| ≤ φ.rOut
    · have hx_mem : x ∈ closedBall (0 : ℝ) φ.rOut := by
        simpa [mem_closedBall, Real.dist_eq] using hx
      have hle : ‖fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x‖ ≤
          ‖fderiv ℝ (fun t : ℝ ↦ (φ : ℝ → ℝ) t) x_max‖ := isMaxOn_iff.mp hx_max x hx_mem
      linarith
    · push Not at hx
      rw [hsupp_zero x hx, norm_zero]
      exact hM_pos.le
  have hlip : LipschitzWith ⟨M, hM_pos.le⟩ (fun x : ℝ ↦ (φ : ℝ → ℝ) x) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff hbound
  refine ⟨M, hM_pos, fun x y ↦ ?_⟩
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Normalization constant `c_r = (∫ g, φ (r ^ (-1 / n) * ρ g) ∂haarProb G)⁻¹` of the radial
bump mollifier at scale `r` and dimension `n`. -/
noncomputable def radialMollifierNorm (φ : ContDiffBump (0 : ℝ)) (ρ : G → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G)⁻¹

/-- Definitional unfolding of `TauCeti.radialMollifierNorm`. -/
theorem radialMollifierNorm_def (φ : ContDiffBump (0 : ℝ)) (ρ : G → ℝ) (n : ℕ) (r : ℝ) :
    radialMollifierNorm φ ρ n r = (∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G)⁻¹ := rfl

/-- Constructive radial smooth bump mollifier
`φ_r(g) = radialMollifierNorm φ ρ n r * φ(r ^ (-1 / n) * ρ g)` at scale `r` and dimension `n`. -/
noncomputable def radialMollifier (φ : ContDiffBump (0 : ℝ)) (ρ : G → ℝ) (n : ℕ) (r : ℝ)
    (g : G) : ℝ :=
  radialMollifierNorm φ ρ n r * φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)

/-- Definitional unfolding of `TauCeti.radialMollifier`. -/
theorem radialMollifier_def (φ : ContDiffBump (0 : ℝ)) (ρ : G → ℝ) (n : ℕ) (r : ℝ) :
    radialMollifier φ ρ n r =
      fun g ↦ radialMollifierNorm φ ρ n r * φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) := rfl

/-- Pointwise evaluation formula for `TauCeti.radialMollifier`. -/
@[simp]
theorem radialMollifier_apply (φ : ContDiffBump (0 : ℝ)) (ρ : G → ℝ) (n : ℕ) (r : ℝ) (g : G) :
    radialMollifier φ ρ n r g =
      radialMollifierNorm φ ρ n r * φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) := rfl

private lemma integral_radialBump_pos (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ1 : ρ 1 = 0) (n : ℕ) (r : ℝ) :
    0 < ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G := by
  let f : G → ℝ := fun g ↦ φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)
  have hf_cont : Continuous f := φ.continuous.comp (continuous_const.mul hρ_cont)
  have hf_int : Integrable f (haarProb G) := hf_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  let U : Set G := {g : G | |r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g| < φ.rIn}
  have hU_open : IsOpen U := isOpen_lt (continuous_const.mul hρ_cont).abs continuous_const
  have h1U : (1 : G) ∈ U := by
    change |r ^ (-(1 : ℝ) / (n : ℝ)) * ρ 1| < φ.rIn
    simpa [hρ1] using φ.rIn_pos
  have hμU_pos : 0 < (haarProb G U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_pos (haarProb G) ⟨1, h1U⟩).ne' (measure_lt_top _ _).ne
  have h1_le : ∀ g ∈ U, (1 : ℝ) ≤ f g := fun g hg ↦ by
    have hg' : |r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g| < φ.rIn := hg
    have hmem : r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g ∈ closedBall (0 : ℝ) φ.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hg'.le
    rw [show f g = 1 from φ.one_of_mem_closedBall hmem]
  have hset_le : (haarProb G U).toReal ≤ ∫ g in U, f g ∂haarProb G := by
    have hconst : ∫ _ in U, (1 : ℝ) ∂haarProb G = (haarProb G U).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := (measure_lt_top _ _).ne))
      hf_int.integrableOn hU_open.measurableSet h1_le
  exact hμU_pos.trans_le (hset_le.trans (setIntegral_le_integral hf_int
    (ae_of_all _ fun g ↦ φ.nonneg)))

/-- The normalization constant `radialMollifierNorm φ ρ n r` is strictly positive whenever `ρ` is
continuous and vanishes at `1`. -/
theorem radialMollifierNorm_pos (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ1 : ρ 1 = 0) (n : ℕ) (r : ℝ) :
    0 < radialMollifierNorm φ ρ n r :=
  inv_pos.mpr (integral_radialBump_pos φ hρ_cont hρ1 n r)

/-- Nonnegativity of `radialMollifier φ ρ n r`. -/
theorem radialMollifier_nonneg (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ1 : ρ 1 = 0) (n : ℕ) (r : ℝ) (g : G) :
    0 ≤ radialMollifier φ ρ n r g :=
  mul_nonneg (radialMollifierNorm_pos φ hρ_cont hρ1 n r).le φ.nonneg

/-- Continuity of `radialMollifier φ ρ n r`. -/
theorem continuous_radialMollifier (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (n : ℕ) (r : ℝ) :
    Continuous (radialMollifier φ ρ n r) :=
  continuous_const.mul (φ.continuous.comp (continuous_const.mul hρ_cont))

/-- Integrability of `radialMollifier φ ρ n r` with respect to `TauCeti.haarProb G`. -/
theorem integrable_radialMollifier (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (n : ℕ) (r : ℝ) :
    Integrable (radialMollifier φ ρ n r) (haarProb G) :=
  (continuous_radialMollifier φ hρ_cont n r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Inversion symmetry `φ_r(g⁻¹) = φ_r(g)` when `ρ` is symmetric. -/
theorem radialMollifier_inv (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_inv : ∀ g : G, ρ g⁻¹ = ρ g) (n : ℕ) (r : ℝ) (g : G) :
    radialMollifier φ ρ n r g⁻¹ = radialMollifier φ ρ n r g := by
  simp only [radialMollifier_apply, hρ_inv]

/-- Conjugation invariance (class-function property) `φ_r(h * g * h⁻¹) = φ_r(g)` when `ρ` is
conjugation-invariant. -/
theorem radialMollifier_conj (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_conj : ∀ h g : G, ρ (h * g * h⁻¹) = ρ g) (n : ℕ) (r : ℝ) (h g : G) :
    radialMollifier φ ρ n r (h * g * h⁻¹) = radialMollifier φ ρ n r g := by
  simp only [radialMollifier_apply, hρ_conj]

/-- Unit-integral normalization `∫ g, radialMollifier φ ρ n r g ∂haarProb G = 1`. -/
theorem integral_radialMollifier (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ1 : ρ 1 = 0) (n : ℕ) (r : ℝ) :
    ∫ g, radialMollifier φ ρ n r g ∂haarProb G = 1 := by
  have hpos := integral_radialBump_pos φ hρ_cont hρ1 n r
  simp only [radialMollifier_def, radialMollifierNorm_def, integral_const_mul]
  exact inv_mul_cancel₀ hpos.ne'

/-- Evaluation at the identity: `φ_r(1) = radialMollifierNorm φ ρ n r` when `ρ 1 = 0`. -/
theorem radialMollifier_one (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ1 : ρ 1 = 0) (n : ℕ)
    (r : ℝ) :
    radialMollifier φ ρ n r 1 = radialMollifierNorm φ ρ n r := by
  have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  simp [radialMollifier_apply, hρ1, h0]

/-- Uniform pointwise bound `|φ_r(g)| ≤ radialMollifierNorm φ ρ n r` (attained at `g = 1`). -/
theorem abs_radialMollifier_le (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ1 : ρ 1 = 0) (n : ℕ) (r : ℝ) (g : G) :
    |radialMollifier φ ρ n r g| ≤ radialMollifierNorm φ ρ n r := by
  have hc := (radialMollifierNorm_pos φ hρ_cont hρ1 n r).le
  rw [abs_of_nonneg (radialMollifier_nonneg φ hρ_cont hρ1 n r g), radialMollifier_apply]
  exact (mul_le_mul_of_nonneg_left φ.le_one hc).trans_eq (mul_one _)

end MollifierDefs

/-! ### 2. The Five Ruzhansky–Wirth Mollifier Estimates -/

section MollifierEstimates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private lemma rpow_inv_nat_pow {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (r ^ ((1 : ℝ) / (n : ℝ))) ^ n = r := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div_mul_cancel hn', Real.rpow_one]

private lemma rpow_neg_inv_mul_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ)) = 1 := by
  rw [← Real.rpow_add hr, show -(1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 0 by ring, Real.rpow_zero]

private lemma integral_radialBump_bounds (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) {n : ℕ} (hn : 0 < n)
    {r₀ c₁ c₂ : ℝ} (hr₀ : 0 < r₀) (hc₂ : 0 < c₂)
    (hloc : ∀ s ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * s ^ n) ≤ haarProb G {x : G | ρ x < s} ∧
      haarProb G {x : G | ρ x < s} ≤ ENNReal.ofReal (c₂ * s ^ n))
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ (r₀ / φ.rOut) ^ n) :
    c₁ * φ.rIn ^ n * r ≤ ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G ∧
    ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G ≤ c₂ * φ.rOut ^ n * r := by
  let f : G → ℝ := fun g ↦ φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)
  have hf_int : Integrable f (haarProb G) :=
    (φ.continuous.comp (continuous_const.mul hρ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs_out_pos : 0 < φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) := by
    have := φ.rOut_pos; positivity
  have hs_in_pos : 0 < φ.rIn * r ^ ((1 : ℝ) / (n : ℝ)) := by
    have := φ.rIn_pos; positivity
  have hr_pow : r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ / φ.rOut := by
    have h1 : (r ^ ((1 : ℝ) / (n : ℝ))) ^ n ≤ (r₀ / φ.rOut) ^ n := by
      rwa [rpow_inv_nat_pow hr_pos hn]
    exact le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hr₀.le φ.rOut_pos.le) h1
  have hs_out_le : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ :=
    (mul_le_mul_of_nonneg_left hr_pow φ.rOut_pos.le).trans_eq (mul_div_cancel₀ r₀ φ.rOut_pos.ne')
  have hs_in_le : φ.rIn * r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ :=
    (mul_le_mul_of_nonneg_right φ.rIn_lt_rOut.le (by positivity)).trans hs_out_le
  let B_in : Set G := {g : G | ρ g < φ.rIn * r ^ ((1 : ℝ) / (n : ℝ))}
  let B_out : Set G := {g : G | ρ g < φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))}
  have hBin_meas : MeasurableSet B_in := (isOpen_Iio.preimage hρ_cont).measurableSet
  have hBout_meas : MeasurableSet B_out := (isOpen_Iio.preimage hρ_cont).measurableSet
  refine ⟨?_, ?_⟩
  · have h1_on : ∀ g ∈ B_in, (1 : ℝ) ≤ f g := fun g hg ↦ by
      have harg : r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g ≤ φ.rIn := by
        calc r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g
            ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * (φ.rIn * r ^ ((1 : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hg.le (by positivity)
          _ = φ.rIn * (r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ))) := by ring
          _ = φ.rIn := by rw [rpow_neg_inv_mul_pos hr_pos n, mul_one]
      have hmem : r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g ∈ closedBall (0 : ℝ) φ.rIn := by
        rw [mem_closedBall, Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn g))]
        exact harg
      rw [show f g = 1 from φ.one_of_mem_closedBall hmem]
    have hmeas_lo : c₁ * φ.rIn ^ n * r ≤ (haarProb G B_in).toReal := by
      have h := (hloc (φ.rIn * r ^ ((1 : ℝ) / (n : ℝ))) ⟨hs_in_pos, hs_in_le⟩).1
      rw [← ENNReal.ofReal_toReal (measure_lt_top (haarProb G) B_in).ne] at h
      have h' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
      rwa [mul_pow, rpow_inv_nat_pow hr_pos hn, ← mul_assoc] at h'
    calc c₁ * φ.rIn ^ n * r ≤ (haarProb G B_in).toReal := hmeas_lo
      _ = ∫ _ in B_in, (1 : ℝ) ∂haarProb G := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ ≤ ∫ g in B_in, f g ∂haarProb G :=
          setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top _ _).ne))
            hf_int.integrableOn hBin_meas h1_on
      _ ≤ ∫ g, f g ∂haarProb G :=
          setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ φ.nonneg)
  · have hzero_out : ∀ g ∉ B_out, f g = 0 := fun g hg ↦ by
      have hge : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g := not_lt.mp hg
      have harg : φ.rOut ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := by
        calc φ.rOut = φ.rOut * (r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ))) := by
              rw [rpow_neg_inv_mul_pos hr_pos n, mul_one]
          _ = r ^ (-(1 : ℝ) / (n : ℝ)) * (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) := by ring
          _ ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := mul_le_mul_of_nonneg_left hge (by positivity)
      exact φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn g))]
        exact harg)
    have hmeas_hi : (haarProb G B_out).toReal ≤ c₂ * φ.rOut ^ n * r := by
      have h := (hloc (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ⟨hs_out_pos, hs_out_le⟩).2
      rw [← ENNReal.ofReal_toReal (measure_lt_top (haarProb G) B_out).ne] at h
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
      rwa [mul_pow, rpow_inv_nat_pow hr_pos hn, ← mul_assoc] at h'
    calc ∫ g, f g ∂haarProb G
        = ∫ g in B_out, f g ∂haarProb G :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
      _ ≤ ∫ _ in B_out, (1 : ℝ) ∂haarProb G :=
          setIntegral_mono_on hf_int.integrableOn
            (integrableOn_const (hs := (measure_lt_top _ _).ne)) hBout_meas fun _ _ ↦ φ.le_one
      _ = (haarProb G B_out).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ ≤ c₂ * φ.rOut ^ n * r := hmeas_hi

/-- **Property (1) (supremum / normalization scaling `c_r ≍ r⁻¹`)**: under local $n$-dimensional
Ahlfors regularity (`0 < n`), there exist `r₁, a₁, a₂ > 0` such that for all `r ∈ (0, r₁]`,
`a₁ * r⁻¹ ≤ radialMollifierNorm φ ρ n r ≤ a₂ * r⁻¹` (with `|φ_r g| ≤ radialMollifierNorm φ ρ n r`
attained at `g = 1`). -/
theorem radialMollifier_sup_bounds (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) {n : ℕ} (hn : 0 < n)
    (hloc : ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * s ^ n) ≤ haarProb G {x : G | ρ x < s} ∧
      haarProb G {x : G | ρ x < s} ≤ ENNReal.ofReal (c₂ * s ^ n)) :
    ∃ r₁ > 0, ∃ a₁ > 0, ∃ a₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      a₁ * r⁻¹ ≤ radialMollifierNorm φ ρ n r ∧ radialMollifierNorm φ ρ n r ≤ a₂ * r⁻¹ := by
  obtain ⟨r₀, hr₀, c₁, hc₁, c₂, hc₂, hloc⟩ := hloc
  have hIn := φ.rIn_pos; have hOut := φ.rOut_pos
  refine ⟨(r₀ / φ.rOut) ^ n, by positivity, (c₂ * φ.rOut ^ n)⁻¹, by positivity,
    (c₁ * φ.rIn ^ n)⁻¹, by positivity, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := integral_radialBump_bounds φ hρ_cont hρ_nn hn hr₀ hc₂ hloc hr_pos hr_le
  have hI_pos : 0 < ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G :=
    lt_of_lt_of_le (by positivity) hlo
  rw [radialMollifierNorm_def]
  refine ⟨?_, ?_⟩
  · calc (c₂ * φ.rOut ^ n)⁻¹ * r⁻¹ = (c₂ * φ.rOut ^ n * r)⁻¹ := (mul_inv _ _).symm
      _ ≤ (∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G)⁻¹ := inv_anti₀ hI_pos hhi
  · calc (∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb G)⁻¹
        ≤ (c₁ * φ.rIn ^ n * r)⁻¹ := inv_anti₀ (by positivity) hlo
      _ = (c₁ * φ.rIn ^ n)⁻¹ * r⁻¹ := mul_inv _ _

/-- **Property (2) ($L^2$-norm scaling `‖φ_r‖₂ ≍ r⁻¹/²`)**: under local $n$-dimensional Ahlfors
regularity (`0 < n`), there exist `r₁, b₁, b₂ > 0` such that for all `r ∈ (0, r₁]`,
`b₁ * r ^ (-1 / 2) ≤ √(∫ g, (φ_r g)^2 ∂haarProb G) ≤ b₂ * r ^ (-1 / 2)`. -/
theorem radialMollifier_l2_bounds (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ1 : ρ 1 = 0) {n : ℕ} (hn : 0 < n)
    (hloc : ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * s ^ n) ≤ haarProb G {x : G | ρ x < s} ∧
      haarProb G {x : G | ρ x < s} ≤ ENNReal.ofReal (c₂ * s ^ n)) :
    ∃ r₁ > 0, ∃ b₁ > 0, ∃ b₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      b₁ * r ^ (-(1 : ℝ) / 2) ≤ Real.sqrt (∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G) ∧
      Real.sqrt (∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G) ≤ b₂ * r ^ (-(1 : ℝ) / 2) := by
  obtain ⟨r₀, hr₀, c₁, hc₁, c₂, hc₂, hloc⟩ := hloc
  have hIn := φ.rIn_pos; have hOut := φ.rOut_pos
  refine ⟨(r₀ / φ.rOut) ^ n, by positivity, Real.sqrt (c₂ * φ.rOut ^ n)⁻¹, by positivity,
    Real.sqrt (c₁ * φ.rIn ^ n)⁻¹, by positivity, fun r ⟨hr_pos, hr_le⟩ ↦ ?_⟩
  obtain ⟨hlo, -⟩ := integral_radialBump_bounds φ hρ_cont hρ_nn hn hr₀ hc₂ hloc hr_pos hr_le
  let c_r := radialMollifierNorm φ ρ n r
  have hc_hi : c_r ≤ (c₁ * φ.rIn ^ n * r)⁻¹ := inv_anti₀ (by positivity) hlo
  have hφ_int : Integrable (radialMollifier φ ρ n r) (haarProb G) :=
    integrable_radialMollifier φ hρ_cont n r
  have hφ2_int : Integrable (fun g ↦ (radialMollifier φ ρ n r g) ^ 2) (haarProb G) :=
    ((continuous_radialMollifier φ hρ_cont n r).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsqrt_inv : Real.sqrt r⁻¹ = r ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hr_pos.le]; norm_num
  have hsq_hi : ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G ≤ (c₁ * φ.rIn ^ n)⁻¹ * r⁻¹ := by
    have hpt : ∀ g : G, (radialMollifier φ ρ n r g) ^ 2 ≤ c_r * radialMollifier φ ρ n r g :=
      fun g ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (abs_radialMollifier_le φ hρ_cont hρ1 n r g))
          (radialMollifier_nonneg φ hρ_cont hρ1 n r g)
    calc ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G
        ≤ ∫ g, c_r * radialMollifier φ ρ n r g ∂haarProb G :=
          integral_mono hφ2_int (hφ_int.const_mul c_r) hpt
      _ = c_r := by
          rw [integral_const_mul, integral_radialMollifier φ hρ_cont hρ1 n r, mul_one]
      _ ≤ (c₁ * φ.rIn ^ n * r)⁻¹ := hc_hi
      _ = (c₁ * φ.rIn ^ n)⁻¹ * r⁻¹ := mul_inv _ _
  have hsq_lo : (c₂ * φ.rOut ^ n)⁻¹ * r⁻¹ ≤ ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G := by
    have hr_pow : r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ / φ.rOut :=
      le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hr₀.le hOut.le)
        (by rwa [rpow_inv_nat_pow hr_pos hn])
    have hs_out_le : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ :=
      (mul_le_mul_of_nonneg_left hr_pow hOut.le).trans_eq (mul_div_cancel₀ r₀ hOut.ne')
    let B_out : Set G := {g : G | ρ g < φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))}
    have hBout_meas : MeasurableSet B_out := (isOpen_Iio.preimage hρ_cont).measurableSet
    have hzero_out : ∀ g ∉ B_out, radialMollifier φ ρ n r g = 0 := fun g hg ↦ by
      have hge : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g := not_lt.mp hg
      have harg : φ.rOut ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := by
        calc φ.rOut = φ.rOut * (r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ))) := by
              rw [rpow_neg_inv_mul_pos hr_pos n, mul_one]
          _ = r ^ (-(1 : ℝ) / (n : ℝ)) * (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) := by ring
          _ ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := mul_le_mul_of_nonneg_left hge (by positivity)
      have h0 : φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn g))]
        exact harg)
      simp [radialMollifier_apply, h0]
    have hmeas_hi : (haarProb G B_out).toReal ≤ c₂ * φ.rOut ^ n * r := by
      have h := (hloc (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ⟨by positivity, hs_out_le⟩).2
      rw [← ENNReal.ofReal_toReal (measure_lt_top (haarProb G) B_out).ne] at h
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
      rwa [mul_pow, rpow_inv_nat_pow hr_pos hn, ← mul_assoc] at h'
    have hcs : (1 : ℝ) ≤ (haarProb G B_out).toReal *
        ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G := by
      have h1 : ∫ g in B_out, radialMollifier φ ρ n r g ∂haarProb G = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
          integral_radialMollifier φ hρ_cont hρ1 n r]
      set J : ℝ := ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G
      set m : ℝ := (haarProb G B_out).toReal
      have hm_pos : 0 < m := ENNReal.toReal_pos
        ((isOpen_Iio.preimage hρ_cont).measure_pos _
          ⟨1, by change ρ 1 < _; rw [hρ1]; positivity⟩).ne'
        (measure_lt_top _ _).ne
      have hquad : 0 ≤ ∫ g in B_out, (radialMollifier φ ρ n r g - 1 / m) ^ 2 ∂haarProb G :=
        setIntegral_nonneg hBout_meas fun _ _ ↦ sq_nonneg _
      have hexp : ∫ g in B_out, (radialMollifier φ ρ n r g - 1 / m) ^ 2 ∂haarProb G =
          (∫ g in B_out, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G) - 1 / m := by
        have hrew : ∀ g : G, (radialMollifier φ ρ n r g - 1 / m) ^ 2 =
            ((radialMollifier φ ρ n r g) ^ 2 - (2 / m) * radialMollifier φ ρ n r g) +
              (1 / m) ^ 2 := fun g ↦ by ring
        simp_rw [hrew]
        have hci1 : IntegrableOn (fun _ : G ↦ (1 / m) ^ 2) B_out (haarProb G) :=
          integrableOn_const (hs := (measure_lt_top _ _).ne)
        have hdiff_int : IntegrableOn
            (fun g : G ↦ (radialMollifier φ ρ n r g) ^ 2 - (2 / m) * radialMollifier φ ρ n r g)
            B_out (haarProb G) := hφ2_int.integrableOn.sub (hφ_int.integrableOn.const_mul (2 / m))
        rw [integral_add hdiff_int hci1,
          integral_sub hφ2_int.integrableOn (hφ_int.integrableOn.const_mul (2 / m)),
          integral_const_mul, h1, setIntegral_const, smul_eq_mul, Measure.real]
        have hm_ne : m ≠ 0 := hm_pos.ne'
        field_simp; ring
      have hle_J : ∫ g in B_out, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G ≤ J :=
        setIntegral_le_integral hφ2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      have h1m_le : 1 / m ≤ J := by linarith
      exact (div_le_iff₀ hm_pos).mp h1m_le |>.trans_eq (mul_comm J m)
    have hJ_nn : 0 ≤ ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1_le : (1 : ℝ) ≤ (c₂ * φ.rOut ^ n * r) *
        ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G :=
      hcs.trans (mul_le_mul_of_nonneg_right hmeas_hi hJ_nn)
    calc (c₂ * φ.rOut ^ n)⁻¹ * r⁻¹ = (c₂ * φ.rOut ^ n * r)⁻¹ := (mul_inv _ _).symm
      _ ≤ ∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G :=
          (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1_le
  refine ⟨?_, ?_⟩
  · calc Real.sqrt (c₂ * φ.rOut ^ n)⁻¹ * r ^ (-(1 : ℝ) / 2)
        = Real.sqrt ((c₂ * φ.rOut ^ n)⁻¹ * r⁻¹) := by
          rw [← hsqrt_inv, ← Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt (∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G) := Real.sqrt_le_sqrt hsq_lo
  · calc Real.sqrt (∫ g, (radialMollifier φ ρ n r g) ^ 2 ∂haarProb G)
        ≤ Real.sqrt ((c₁ * φ.rIn ^ n)⁻¹ * r⁻¹) := Real.sqrt_le_sqrt hsq_hi
      _ = Real.sqrt (c₁ * φ.rIn ^ n)⁻¹ * r ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_mul (by positivity), hsqrt_inv]

/-- **Property (3) (convolution commutativity `φ_r * φ_s = φ_s * φ_r`)**: whenever `ρ` is
conjugation-invariant, radial mollifiers at any two scales `r, s` commute under group convolution
with respect to `TauCeti.haarProb G`. -/
theorem radialMollifier_conv_comm (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_conj : ∀ h g : G, ρ (h * g * h⁻¹) = ρ g) (n : ℕ) (r s : ℝ) (g : G) :
    ∫ y, radialMollifier φ ρ n r (g * y⁻¹) * radialMollifier φ ρ n s y ∂haarProb G =
      ∫ y, radialMollifier φ ρ n s (g * y⁻¹) * radialMollifier φ ρ n r y ∂haarProb G := by
  have h1 : ∫ y, radialMollifier φ ρ n r (g * y⁻¹) * radialMollifier φ ρ n s y ∂haarProb G =
      ∫ y, radialMollifier φ ρ n r (g * y) * radialMollifier φ ρ n s y⁻¹ ∂haarProb G := by
    rw [← integral_inv_eq_self
      (fun y ↦ radialMollifier φ ρ n r (g * y⁻¹) * radialMollifier φ ρ n s y) (haarProb G)]
    simp only [inv_inv]
  rw [h1, ← integral_mul_left_eq_self
    (fun y ↦ radialMollifier φ ρ n r (g * y) * radialMollifier φ ρ n s y⁻¹) g⁻¹]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change radialMollifier φ ρ n r (g * (g⁻¹ * y)) * radialMollifier φ ρ n s (g⁻¹ * y)⁻¹ =
    radialMollifier φ ρ n s (g * y⁻¹) * radialMollifier φ ρ n r y
  have hconj : radialMollifier φ ρ n s ((g⁻¹ * y)⁻¹) = radialMollifier φ ρ n s (g * y⁻¹) := by
    rw [mul_inv_rev, inv_inv]
    have heq : y⁻¹ * g = y⁻¹ * (g * y⁻¹) * (y⁻¹)⁻¹ := by group
    rw [heq, radialMollifier_conj φ hρ_conj]
  rw [mul_inv_cancel_left, hconj, mul_comm]

/-- **Property (4) (super-polynomial tail decay)**: for every `N : ℕ`, there exists `C_N > 0`
(explicitly `C_N = (φ.rOut ^ n) ^ N`) such that for all `r > 0` and `t > 0`,
`∫ g in {g | t ^ (1 / n) ≤ ρ g}, φ_r g ∂haarProb G ≤ C_N * (r / t) ^ N`. -/
theorem radialMollifier_tail_decay (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ1 : ρ 1 = 0) {n : ℕ} (hn : 0 < n)
    (N : ℕ) :
    ∃ C_N > 0, ∀ r > 0, ∀ t > 0,
      ∫ g in {g : G | t ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g},
        radialMollifier φ ρ n r g ∂haarProb G ≤ C_N * (r / t) ^ N := by
  have hOut := φ.rOut_pos
  refine ⟨(φ.rOut ^ n) ^ N, by positivity, fun r hr t ht ↦ ?_⟩
  by_cases hcase : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ t ^ ((1 : ℝ) / (n : ℝ))
  · have hzero : ∀ g ∈ {g : G | t ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g},
        radialMollifier φ ρ n r g = 0 := fun g hg ↦ by
      have hge : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g := hcase.trans hg
      have harg : φ.rOut ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := by
        calc φ.rOut = φ.rOut * (r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ))) := by
              rw [rpow_neg_inv_mul_pos hr n, mul_one]
          _ = r ^ (-(1 : ℝ) / (n : ℝ)) * (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) := by ring
          _ ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := mul_le_mul_of_nonneg_left hge (by positivity)
      have h0 : φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn g))]
        exact harg)
      simp [radialMollifier_apply, h0]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    positivity
  · push Not at hcase
    have hpow : t < φ.rOut ^ n * r := by
      have hlt := pow_lt_pow_left₀ hcase (by positivity) hn.ne'
      rwa [mul_pow, rpow_inv_nat_pow ht hn, rpow_inv_nat_pow hr hn] at hlt
    have h1_le : (1 : ℝ) ≤ φ.rOut ^ n * (r / t) := by
      rw [mul_div_assoc', le_div_iff₀ ht]; linarith
    have h1_leN : (1 : ℝ) ≤ (φ.rOut ^ n) ^ N * (r / t) ^ N := by
      rw [← mul_pow]; exact one_le_pow₀ h1_le
    calc ∫ g in {g : G | t ^ ((1 : ℝ) / (n : ℝ)) ≤ ρ g},
          radialMollifier φ ρ n r g ∂haarProb G
        ≤ ∫ g, radialMollifier φ ρ n r g ∂haarProb G :=
          setIntegral_le_integral (integrable_radialMollifier φ hρ_cont n r)
            (ae_of_all _ fun g ↦ radialMollifier_nonneg φ hρ_cont hρ1 n r g)
      _ = 1 := integral_radialMollifier φ hρ_cont hρ1 n r
      _ ≤ (φ.rOut ^ n) ^ N * (r / t) ^ N := h1_leN

/-- **Property (5a) (`L¹` right-translation Lipschitz bound)**: under local $n$-dimensional Ahlfors
regularity (`0 < n`) and right-translation Lipschitzness `|ρ (g * h⁻¹) - ρ g| ≤ L * ρ h`, there
exist `r₁ > 0` and `C' > 0` such that for all `r ∈ (0, r₁]` and `h : G`,
`∫ g, |φ_r (g * h⁻¹) - φ_r g| ∂haarProb G ≤ C' * ρ h / r ^ (1 / n)`. -/
theorem radialMollifier_l1_mul_inv_le (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ1 : ρ 1 = 0) {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L) (hρ_lip : ∀ g h : G, |ρ (g * h⁻¹) - ρ g| ≤ L * ρ h)
    (hloc : ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * s ^ n) ≤ haarProb G {x : G | ρ x < s} ∧
      haarProb G {x : G | ρ x < s} ≤ ENNReal.ofReal (c₂ * s ^ n)) :
    ∃ r₁ > 0, ∃ C' > 0, ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ h : G,
      ∫ g, |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g| ∂haarProb G ≤
        C' * ρ h / r ^ ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨r₀, hr₀, c₁, hc₁, c₂, hc₂, hloc⟩ := hloc
  obtain ⟨L_φ, hLφ_pos, hLφ⟩ := exists_lipschitz_contDiffBump φ
  have hIn := φ.rIn_pos; have hOut := φ.rOut_pos
  let C' : ℝ := 2 * (c₂ * φ.rOut ^ n) / (c₁ * φ.rIn ^ n) * L_φ * L
  refine ⟨(r₀ / φ.rOut) ^ n, by positivity, C', by positivity, fun r ⟨hr_pos, hr_le⟩ h ↦ ?_⟩
  obtain ⟨hlo, -⟩ := integral_radialBump_bounds φ hρ_cont hρ_nn hn hr₀ hc₂ hloc hr_pos hr_le
  have hc_pos : 0 < radialMollifierNorm φ ρ n r := radialMollifierNorm_pos φ hρ_cont hρ1 n r
  have hc_hi : radialMollifierNorm φ ρ n r ≤ (c₁ * φ.rIn ^ n * r)⁻¹ :=
    inv_anti₀ (by positivity) hlo
  let s_r : ℝ := φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))
  have hs_pos : 0 < s_r := by positivity
  have hs_le : s_r ≤ r₀ := by
    have hr_pow : r ^ ((1 : ℝ) / (n : ℝ)) ≤ r₀ / φ.rOut :=
      le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hr₀.le hOut.le)
        (by rwa [rpow_inv_nat_pow hr_pos hn])
    exact (mul_le_mul_of_nonneg_left hr_pow hOut.le).trans_eq (mul_div_cancel₀ r₀ hOut.ne')
  let B : Set G := {g : G | ρ g < s_r}
  let Bh : Set G := {g : G | ρ (g * h⁻¹) < s_r}
  have hB_open : IsOpen B := isOpen_Iio.preimage hρ_cont
  have hBh_open : IsOpen Bh :=
    isOpen_Iio.preimage (hρ_cont.comp (continuous_id.mul continuous_const))
  let S : Set G := B ∪ Bh
  have hS_meas : MeasurableSet S := (hB_open.union hBh_open).measurableSet
  have hzero_S : ∀ g ∉ S,
      |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g| = 0 := fun g hg ↦ by
    have hgB : s_r ≤ ρ g := not_lt.mp fun h1 ↦ hg (Or.inl h1)
    have hgBh : s_r ≤ ρ (g * h⁻¹) := not_lt.mp fun h1 ↦ hg (Or.inr h1)
    have hvan : ∀ x : G, s_r ≤ ρ x → radialMollifier φ ρ n r x = 0 := fun x hx ↦ by
      have harg : φ.rOut ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ x := by
        calc φ.rOut = φ.rOut * (r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ))) := by
              rw [rpow_neg_inv_mul_pos hr_pos n, mul_one]
          _ = r ^ (-(1 : ℝ) / (n : ℝ)) * s_r := by dsimp [s_r]; ring
          _ ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ x := mul_le_mul_of_nonneg_left hx (by positivity)
      have h0 : φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ x) = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hρ_nn x))]
        exact harg)
      simp [radialMollifier_apply, h0]
    rw [hvan g hgB, hvan (g * h⁻¹) hgBh, sub_self, abs_zero]
  let M : ℝ := radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * L * ρ h
  have hpt : ∀ g : G, |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g| ≤ M :=
    fun g ↦ by
      rw [radialMollifier_apply, radialMollifier_apply, ← mul_sub, abs_mul,
        abs_of_pos hc_pos]
      calc radialMollifierNorm φ ρ n r *
            |φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ (g * h⁻¹)) - φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)|
          ≤ radialMollifierNorm φ ρ n r *
            (L_φ * |r ^ (-(1 : ℝ) / (n : ℝ)) * ρ (g * h⁻¹) - r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g|) :=
            mul_le_mul_of_nonneg_left (hLφ _ _) hc_pos.le
        _ = radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) *
            |ρ (g * h⁻¹) - ρ g| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ (-(1 : ℝ) / (n : ℝ)))]
            ring
        _ ≤ M := by
            have hcoeff : 0 ≤ radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) := by
              positivity
            calc radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) *
                  |ρ (g * h⁻¹) - ρ g|
                ≤ radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * (L * ρ h) :=
                  mul_le_mul_of_nonneg_left (hρ_lip g h) hcoeff
              _ = M := by dsimp [M]; ring
  have hmeas_S : (haarProb G S).toReal ≤ 2 * (c₂ * φ.rOut ^ n * r) := by
    have hBh_eq : haarProb G Bh = haarProb G B := measure_preimage_mul_right (haarProb G) h⁻¹ B
    have hB_le : (haarProb G B).toReal ≤ c₂ * φ.rOut ^ n * r := by
      have h1 := (hloc s_r ⟨hs_pos, hs_le⟩).2
      rw [← ENNReal.ofReal_toReal (measure_lt_top (haarProb G) B).ne] at h1
      have h1' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      dsimp [s_r] at h1'
      rwa [mul_pow, rpow_inv_nat_pow hr_pos hn, ← mul_assoc] at h1'
    have hsub : haarProb G S ≤ haarProb G B + haarProb G Bh := measure_union_le B Bh
    rw [hBh_eq] at hsub
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(measure_lt_top _ _).ne,
      (measure_lt_top _ _).ne⟩) hsub
    rw [ENNReal.toReal_add (measure_lt_top _ _).ne (measure_lt_top _ _).ne] at hto
    linarith
  have hint_abs : Integrable
      (fun g ↦ |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g|) (haarProb G) :=
    (((continuous_radialMollifier φ hρ_cont n r).comp
      (continuous_id.mul continuous_const)).sub
      (continuous_radialMollifier φ hρ_cont n r)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpow_neg : r ^ (-(1 : ℝ) / (n : ℝ)) = (r ^ ((1 : ℝ) / (n : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg hr_pos.le, neg_div]
  calc ∫ g, |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g| ∂haarProb G
      = ∫ g in S, |radialMollifier φ ρ n r (g * h⁻¹) - radialMollifier φ ρ n r g| ∂haarProb G :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_S).symm
    _ ≤ ∫ _ in S, M ∂haarProb G :=
        setIntegral_mono_on hint_abs.integrableOn
          (integrableOn_const (hs := (measure_lt_top _ _).ne)) hS_meas fun g _ ↦ hpt g
    _ = (haarProb G S).toReal * M := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ (2 * (c₂ * φ.rOut ^ n * r)) * M :=
        mul_le_mul_of_nonneg_right hmeas_S (by dsimp [M]; have := hρ_nn h; positivity)
    _ ≤ (2 * (c₂ * φ.rOut ^ n * r)) *
        ((c₁ * φ.rIn ^ n * r)⁻¹ * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * L * ρ h) := by
        dsimp [M]
        have hnn : 0 ≤ L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * L * ρ h := by
          have := hρ_nn h; positivity
        have h1 : radialMollifierNorm φ ρ n r * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * L * ρ h ≤
            (c₁ * φ.rIn ^ n * r)⁻¹ * L_φ * r ^ (-(1 : ℝ) / (n : ℝ)) * L * ρ h := by
          have := mul_le_mul_of_nonneg_right hc_hi hnn
          linarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C' * ρ h / r ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [hpow_neg]; dsimp [C']
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hc1_ne : c₁ ≠ 0 := hc₁.ne'
        have hIn_ne : φ.rIn ^ n ≠ 0 := (pow_pos hIn n).ne'
        have hrpow_ne : r ^ ((1 : ℝ) / (n : ℝ)) ≠ 0 :=
          (by positivity : 0 < r ^ ((1 : ℝ) / (n : ℝ))).ne'
        field_simp

/-- **Property (5b) (`L¹` left-translation Lipschitz bound)**: under local $n$-dimensional Ahlfors
regularity (`0 < n`), conjugation invariance, and `|ρ (g * h⁻¹) - ρ g| ≤ L * ρ h`, there exist
`r₁ > 0` and `C' > 0` such that for all `r ∈ (0, r₁]` and `h : G`,
`∫ g, |φ_r (h⁻¹ * g) - φ_r g| ∂haarProb G ≤ C' * ρ h / r ^ (1 / n)`. -/
theorem radialMollifier_l1_translate_le (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ g : G, 0 ≤ ρ g) (hρ1 : ρ 1 = 0)
    (hρ_conj : ∀ h g : G, ρ (h * g * h⁻¹) = ρ g) {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L) (hρ_lip : ∀ g h : G, |ρ (g * h⁻¹) - ρ g| ≤ L * ρ h)
    (hloc : ∃ r₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ Ioc (0 : ℝ) r₀,
      ENNReal.ofReal (c₁ * s ^ n) ≤ haarProb G {x : G | ρ x < s} ∧
      haarProb G {x : G | ρ x < s} ≤ ENNReal.ofReal (c₂ * s ^ n)) :
    ∃ r₁ > 0, ∃ C' > 0, ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ h : G,
      ∫ g, |radialMollifier φ ρ n r (h⁻¹ * g) - radialMollifier φ ρ n r g| ∂haarProb G ≤
        C' * ρ h / r ^ ((1 : ℝ) / (n : ℝ)) := by
  obtain ⟨r₁, hr₁, C', hC', hbd⟩ :=
    radialMollifier_l1_mul_inv_le φ hρ_cont hρ_nn hρ1 hn hL hρ_lip hloc
  refine ⟨r₁, hr₁, C', hC', fun r hr h ↦ ?_⟩
  have heq : ∀ g : G, radialMollifier φ ρ n r (h⁻¹ * g) = radialMollifier φ ρ n r (g * h⁻¹) :=
    fun g ↦ by
      have h1 : h⁻¹ * g = h⁻¹ * (g * h⁻¹) * (h⁻¹)⁻¹ := by group
      rw [h1, radialMollifier_conj φ hρ_conj]
  simp_rw [heq]
  exact hbd r hr h

end MollifierEstimates

/-! ### 3. Specialization to `traceDist` on Positive-Dimensional Compact Lie Groups -/

section TraceDistMollifier

namespace IrrepModel

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Reverse triangle inequality `|traceDist Δ (g * h⁻¹) - traceDist Δ g| ≤ traceDist Δ h`. -/
theorem abs_traceDist_mul_inv_sub_le {k : ℕ} (Δ : Fin k → IrrepModel ℂ G) (g h : G) :
    |traceDist Δ (g * h⁻¹) - traceDist Δ g| ≤ traceDist Δ h := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := traceDist_mul_le Δ g h⁻¹
    rw [traceDist_inv] at h1; linarith
  · have h2 := traceDist_mul_le Δ (g * h⁻¹) h
    rw [inv_mul_cancel_right] at h2; linarith

include E in
variable (E) in
/-- **All five radial bump mollifier estimates for `traceDist Δ`**: on a compact Hausdorff smooth
Lie group `G` modeled on an $n$-dimensional real normed space `E` (`0 < n = Module.finrank ℝ E`),
for any finite jointly faithful unitary family `Δ` and radial smooth bump
`φ : ContDiffBump (0 : ℝ)`, the family `φ_r(g) = radialMollifier φ (traceDist Δ) n r g` satisfies
unit integral, `c_r ≍ r⁻¹`, `‖φ_r‖₂ ≍ r⁻¹/²`, convolution commutativity, super-polynomial tail
decay, and both left- and right-translation `L¹` Lipschitz bounds. -/
theorem exists_traceDist_radialMollifier_bounds (φ : ContDiffBump (0 : ℝ))
    (hn : 0 < Module.finrank ℝ E) {k : ℕ} {Δ : Fin k → IrrepModel ℂ G}
    (hΔ : IsJointlyFaithful Δ) :
    let n := Module.finrank ℝ E
    (∀ r > 0, ∫ g, radialMollifier φ (traceDist Δ) n r g ∂haarProb G = 1) ∧
    (∃ r₁ > 0, ∃ a₁ > 0, ∃ a₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      a₁ * r⁻¹ ≤ radialMollifierNorm φ (traceDist Δ) n r ∧
      radialMollifierNorm φ (traceDist Δ) n r ≤ a₂ * r⁻¹) ∧
    (∃ r₁ > 0, ∃ b₁ > 0, ∃ b₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      b₁ * r ^ (-(1 : ℝ) / 2) ≤
        Real.sqrt (∫ g, (radialMollifier φ (traceDist Δ) n r g) ^ 2 ∂haarProb G) ∧
      Real.sqrt (∫ g, (radialMollifier φ (traceDist Δ) n r g) ^ 2 ∂haarProb G) ≤
        b₂ * r ^ (-(1 : ℝ) / 2)) ∧
    (∀ r s g,
      ∫ y, radialMollifier φ (traceDist Δ) n r (g * y⁻¹) *
          radialMollifier φ (traceDist Δ) n s y ∂haarProb G =
        ∫ y, radialMollifier φ (traceDist Δ) n s (g * y⁻¹) *
          radialMollifier φ (traceDist Δ) n r y ∂haarProb G) ∧
    (∀ N : ℕ, ∃ C_N > 0, ∀ r > 0, ∀ t > 0,
      ∫ g in {g : G | t ^ ((1 : ℝ) / (n : ℝ)) ≤ traceDist Δ g},
        radialMollifier φ (traceDist Δ) n r g ∂haarProb G ≤ C_N * (r / t) ^ N) ∧
    (∃ r₁ > 0, ∃ C' > 0, ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ h : G,
      ∫ g, |radialMollifier φ (traceDist Δ) n r (h⁻¹ * g) -
          radialMollifier φ (traceDist Δ) n r g| ∂haarProb G ≤
        C' * traceDist Δ h / r ^ ((1 : ℝ) / (n : ℝ))) := by
  have hloc := exists_local_ahlfors_traceDist (G := G) E hΔ
  have hlip : ∀ g h : G, |traceDist Δ (g * h⁻¹) - traceDist Δ g| ≤ 1 * traceDist Δ h :=
    fun g h ↦ by simpa only [one_mul] using abs_traceDist_mul_inv_sub_le Δ g h
  refine ⟨fun r _ ↦ integral_radialMollifier φ (continuous_traceDist Δ) (traceDist_one Δ) _ r,
    radialMollifier_sup_bounds φ (continuous_traceDist Δ) (traceDist_nonneg Δ) hn hloc,
    radialMollifier_l2_bounds φ (continuous_traceDist Δ) (traceDist_nonneg Δ) (traceDist_one Δ)
      hn hloc,
    fun r s g ↦ radialMollifier_conv_comm φ (traceDist_conj Δ) _ r s g,
    fun N ↦ radialMollifier_tail_decay φ (continuous_traceDist Δ) (traceDist_nonneg Δ)
      (traceDist_one Δ) hn N,
    radialMollifier_l1_translate_le φ (continuous_traceDist Δ) (traceDist_nonneg Δ)
      (traceDist_one Δ) (traceDist_conj Δ) hn one_pos hlip hloc⟩

end IrrepModel

end TraceDistMollifier

/-! ### 4. Domain-Authentic Witnesses -/

section MollifierWitnesses

/-- Positive witness: on `Circle` ($n = 1$) with its standard character family and the smooth radial
bump `⟨1, 2, zero_lt_one, one_lt_two⟩`, the radial mollifiers satisfy `c_r ≍ r⁻¹` and the `L¹`
translation Lipschitz estimate `∫ |φ_r(h⁻¹ * g) - φ_r(g)| ≤ C' * ρ(h) / r`. -/
theorem exists_circle_radialMollifier_bounds {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] :
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let ρ : Circle → ℝ := IrrepModel.traceDist (fun _ : Fin 1 ↦ circleZPowIrrepModel 1)
    (∃ r₁ > 0, ∃ a₁ > 0, ∃ a₂ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      a₁ * r⁻¹ ≤ radialMollifierNorm φ ρ 1 r ∧ radialMollifierNorm φ ρ 1 r ≤ a₂ * r⁻¹) ∧
    (∃ r₁ > 0, ∃ C' > 0, ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ h : Circle,
      ∫ g, |radialMollifier φ ρ 1 r (h⁻¹ * g) - radialMollifier φ ρ 1 r g| ∂haarProb Circle ≤
        C' * ρ h / r) := by
  let _ : MeasurableSpace Circle := mC
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  have hall := IrrepModel.exists_traceDist_radialMollifier_bounds (G := Circle)
    (EuclideanSpace ℝ (Fin 1)) φ hn IrrepModel.isJointlyFaithful_circle_id
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  refine ⟨?_, ?_⟩
  · simpa only [h1] using hall.2.1
  · obtain ⟨r₁, hr₁, C', hC', hbd⟩ := hall.2.2.2.2.2
    refine ⟨r₁, hr₁, C', hC', fun r hr h ↦ ?_⟩
    simpa only [h1, Nat.cast_one, div_one, Real.rpow_one] using hbd r hr h

/-- Negative witness: on the nontrivial $0$-dimensional compact discrete group
`Multiplicative (ZMod 2)`, no radial bump mollifier with `ρ 1 = 0` exhibits `r⁻¹` supremum blowup
as `r → 0⁺`, because `∫ φ(r^{-1/n} ρ(g)) ≥ haarProb {1} = 1 / 2 > 0` forces `c_r ≤ 2` uniformly. -/
theorem not_exists_radialMollifier_sup_blowup_zmod2
    {mZ : MeasurableSpace (Multiplicative (ZMod 2))} [@BorelSpace (Multiplicative (ZMod 2)) _ mZ]
    (φ : ContDiffBump (0 : ℝ)) {ρ : Multiplicative (ZMod 2) → ℝ} (hρ1 : ρ 1 = 0) (n : ℕ) :
    ¬ ∃ r₁ > 0, ∃ a₁ > 0, ∀ r ∈ Ioc (0 : ℝ) r₁,
      a₁ * r⁻¹ ≤ radialMollifierNorm φ ρ n r := by
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := mZ
  rintro ⟨r₁, hr₁, a₁, ha₁, hbd⟩
  have h1_pos : (0 : ℝ) < (haarProb (Multiplicative (ZMod 2)) {1}).toReal :=
    ENNReal.toReal_pos ((isOpen_discrete _).measure_pos _ ⟨1, rfl⟩).ne' (measure_lt_top _ _).ne
  set p : ℝ := (haarProb (Multiplicative (ZMod 2)) {1}).toReal
  let r : ℝ := min r₁ (a₁ * p / 2)
  have hr_pos : 0 < r := lt_min hr₁ (by positivity)
  have hI_ge : p ≤ ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb (Multiplicative (ZMod 2)) := by
    have hf_int : Integrable (fun g : Multiplicative (ZMod 2) ↦
        φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)) (haarProb (Multiplicative (ZMod 2))) :=
      (continuous_of_discreteTopology).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    calc p = ∫ _ in ({1} : Set (Multiplicative (ZMod 2))), (1 : ℝ)
            ∂haarProb (Multiplicative (ZMod 2)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      _ = ∫ g in ({1} : Set (Multiplicative (ZMod 2))), φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g)
            ∂haarProb (Multiplicative (ZMod 2)) := by
          refine setIntegral_congr_fun (isOpen_discrete _).measurableSet fun g hg ↦ ?_
          rw [mem_singleton_iff.mp hg, hρ1, mul_zero, h0]
      _ ≤ ∫ g, φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) ∂haarProb (Multiplicative (ZMod 2)) :=
          setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ φ.nonneg)
  have hc_le : radialMollifierNorm φ ρ n r ≤ p⁻¹ := by
    rw [radialMollifierNorm_def]; exact inv_anti₀ h1_pos hI_ge
  have hlo : a₁ * r⁻¹ ≤ p⁻¹ := (hbd r ⟨hr_pos, min_le_left _ _⟩).trans hc_le
  have hr_le : r ≤ a₁ * p / 2 := min_le_right _ _
  have hcontra : (2 : ℝ) * p⁻¹ ≤ a₁ * r⁻¹ := by
    rw [le_mul_inv_iff₀ hr_pos]
    have hp_ne : p ≠ 0 := h1_pos.ne'
    have h2 : 2 * p⁻¹ * (a₁ * p / 2) = a₁ := by field_simp
    calc 2 * p⁻¹ * r ≤ 2 * p⁻¹ * (a₁ * p / 2) := mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = a₁ := h2
  linarith [inv_pos.mpr h1_pos]

end MollifierWitnesses

end TauCeti
