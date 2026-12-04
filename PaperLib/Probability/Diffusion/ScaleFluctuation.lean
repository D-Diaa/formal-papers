module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Diffusion Scale Triples and Perturbed Sub-Gaussian Rate Functionals

This module develops the general analytical theory (under standard Lean axioms) of regularly
bounded volume, time, and lower-order fluctuation scale triples `(v, Ψ, h)` for diffusions on
metric measure spaces, together with their exact inverse scaling laws and perturbed
Legendre–Fenchel sub-Gaussian off-diagonal rate functionals:

1. **Regularly bounded diffusion scale triples (`ProbabilityTheory.IsDiffusionScaleTriple`)**:
   couples continuous strictly increasing unbounded scale bijections `v, Ψ : [0, ∞) → [0, ∞)`
   satisfying two-sided polynomial-growth ratio bounds with exponents `0 < α₁ ≤ α₂` and
   `1 < β₁ ≤ β₂` alongside a continuous non-increasing fluctuation function `h : (0, ∞) → [1, ∞)`
   satisfying `h(s) / h(t) ≤ C_h (t / s)^{ε_h}` for `0 < s ≤ t`.
2. **Inverse time-scale bijection (`ProbabilityTheory.scaleHomeomorphInv`)**:
   generalized inverse on `[0, ∞)`, exact two-sided left/right inverse identities, strict
   monotonicity, and the two-sided inverse ratio inequality
   `C_Ψ^{-1 / β₂} (t / s)^{1 / β₂} ≤ Ψ⁻¹(t) / Ψ⁻¹(s) ≤ C_Ψ^{1 / β₁} (t / s)^{1 / β₁}`.
3. **Canonical power-logarithmic scale triple (`ProbabilityTheory.powerScaleFun`,
   `ProbabilityTheory.logFluctuationFun`, `ProbabilityTheory.isDiffusionScaleTriple_power_log`)**:
   proves that `(r^α, r^β, log(e + r⁻¹))` satisfies `IsDiffusionScaleTriple` for every `α > 0`,
   `β > 1`, and `ε_h > 0` with explicit constant `C_h = 2 + (e ε_h)⁻¹`, together with the
   sharpness counterexample `ProbabilityTheory.not_isDiffusionScaleTriple_linear` at `β = 1`.
4. **Perturbed Legendre–Fenchel sub-Gaussian rate (`ProbabilityTheory.perturbedSubGaussianRate`,
   `ProbabilityTheory.powerSubGaussianConst`)**:
   defines `Φ_κ(r, t) = sup_{s > 0} (r / Ψ⁻¹(s h(s)^κ) - t / s)`, proves boundedness above,
   strict positivity, spatial scaling ratio upper bound, the exact Young–Legendre closed form
   `Φ_0(r, t) = c_β (r^β / t)^{1 / (β - 1)}` for `Ψ(r) = r^β`, the perturbed power lower bound,
   and the general scale-triple comparison bound between `Φ_κ` and `Φ_0`.

## Main declarations

* `ProbabilityTheory.IsDiffusionScaleTriple`: regularly bounded volume, exit-time, and fluctuation
  scale triple `(v, Ψ, h)`.
* `ProbabilityTheory.scaleHomeomorphInv`: inverse of a continuous strictly increasing unbounded
  scale function on `[0, ∞)`.
* `ProbabilityTheory.IsDiffusionScaleTriple.scaleHomeomorphInv_ratio_lower`,
  `ProbabilityTheory.IsDiffusionScaleTriple.scaleHomeomorphInv_ratio_upper`: two-sided power-ratio
  estimates for `Ψ⁻¹`.
* `ProbabilityTheory.powerScaleFun`, `ProbabilityTheory.logFluctuationFun`,
  `ProbabilityTheory.isDiffusionScaleTriple_power_log`,
  `ProbabilityTheory.not_isDiffusionScaleTriple_linear`: canonical power-logarithmic scale triple
  and `β > 1` sharpness counterexample.
* `ProbabilityTheory.powerSubGaussianConst`, `ProbabilityTheory.perturbedSubGaussianRate`:
  Legendre–Fenchel sub-Gaussian rate functional and Young–Legendre prefactor.
* `ProbabilityTheory.perturbedSubGaussianRate_power_zero`,
  `ProbabilityTheory.le_perturbedSubGaussianRate_power`,
  `ProbabilityTheory.IsDiffusionScaleTriple.perturbedSubGaussianRate_zero_ratio_upper`,
  `ProbabilityTheory.IsDiffusionScaleTriple.le_perturbedSubGaussianRate`: exact power-law
  evaluation, spatial ratio bound, and general perturbed rate lower bounds.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Regular Diffusion Scale Triples and Inverse Scale Bijections -/

/-- A triple of scale functions `(v, Ψ, h)` for volume growth, exit-time scaling, and lower-order
fluctuations on a metric measure space: `v` and `Ψ` map `[0, ∞)` continuously, strictly
monotonically, and unboundedly onto `[0, ∞)` with `v(0) = Ψ(0) = 0` and two-sided polynomial ratio
bounds (`0 < α₁ ≤ α₂`, `1 < β₁ ≤ β₂`), while `h : (0, ∞) → [1, ∞)` is continuous, antitone, and
satisfies the upper ratio bound `h(s) / h(t) ≤ C_h (t / s)^{ε_h}` for `0 < s ≤ t`. -/
structure IsDiffusionScaleTriple (v Ψ h : ℝ → ℝ)
    (C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ) : Prop where
  /-- Positivity of the volume ratio constant `C_v`. -/
  C_v_pos : 0 < C_v
  /-- Positivity of the lower volume exponent `α₁`. -/
  α₁_pos : 0 < α₁
  /-- Ordering `α₁ ≤ α₂` of the volume exponents. -/
  α_le : α₁ ≤ α₂
  /-- Positivity of the time-scale ratio constant `C_Ψ`. -/
  C_Ψ_pos : 0 < C_Ψ
  /-- Superlinear lower walk-dimension bound `1 < β₁`. -/
  one_lt_β₁ : 1 < β₁
  /-- Ordering `β₁ ≤ β₂` of the time-scale exponents. -/
  β_le : β₁ ≤ β₂
  /-- Positivity of the fluctuation ratio constant `C_h`. -/
  C_h_pos : 0 < C_h
  /-- Positivity of the fluctuation growth exponent `ε_h`. -/
  ε_h_pos : 0 < ε_h
  /-- Anchoring `v(0) = 0`. -/
  v_zero : v 0 = 0
  /-- Continuity of `v` on `[0, ∞)`. -/
  v_continuousOn : ContinuousOn v (Ici 0)
  /-- Strict monotonicity of `v` on `[0, ∞)`. -/
  v_strictMonoOn : StrictMonoOn v (Ici 0)
  /-- Unboundedness `v(r) → ∞` as `r → ∞`. -/
  v_tendsto_atTop : Tendsto v atTop atTop
  /-- Anchoring `Ψ(0) = 0`. -/
  Ψ_zero : Ψ 0 = 0
  /-- Continuity of `Ψ` on `[0, ∞)`. -/
  Ψ_continuousOn : ContinuousOn Ψ (Ici 0)
  /-- Strict monotonicity of `Ψ` on `[0, ∞)`. -/
  Ψ_strictMonoOn : StrictMonoOn Ψ (Ici 0)
  /-- Unboundedness `Ψ(r) → ∞` as `r → ∞`. -/
  Ψ_tendsto_atTop : Tendsto Ψ atTop atTop
  /-- Continuity of `h` on `(0, ∞)`. -/
  h_continuousOn : ContinuousOn h (Ioi 0)
  /-- Antitonicity of `h` on `(0, ∞)`. -/
  h_antitoneOn : AntitoneOn h (Ioi 0)
  /-- Lower bound `1 ≤ h(r)` on `(0, ∞)`. -/
  one_le_h : ∀ ⦃r : ℝ⦄, 0 < r → 1 ≤ h r
  /-- Lower polynomial ratio estimate for `v`. -/
  v_ratio_lower : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → C_v⁻¹ * (t / s) ^ α₁ ≤ v t / v s
  /-- Upper polynomial ratio estimate for `v`. -/
  v_ratio_upper : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → v t / v s ≤ C_v * (t / s) ^ α₂
  /-- Lower polynomial ratio estimate for `Ψ`. -/
  Ψ_ratio_lower : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → C_Ψ⁻¹ * (t / s) ^ β₁ ≤ Ψ t / Ψ s
  /-- Upper polynomial ratio estimate for `Ψ`. -/
  Ψ_ratio_upper : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → Ψ t / Ψ s ≤ C_Ψ * (t / s) ^ β₂
  /-- Upper polynomial ratio estimate for the fluctuation factor `h`. -/
  h_ratio_upper : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → h s / h t ≤ C_h * (t / s) ^ ε_h

/-- Logical equivalence characterization of `IsDiffusionScaleTriple`. -/
theorem isDiffusionScaleTriple_iff (v Ψ h : ℝ → ℝ) (C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ) :
    IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h ↔
      0 < C_v ∧ 0 < α₁ ∧ α₁ ≤ α₂ ∧ 0 < C_Ψ ∧ 1 < β₁ ∧ β₁ ≤ β₂ ∧ 0 < C_h ∧ 0 < ε_h ∧
      v 0 = 0 ∧ ContinuousOn v (Ici 0) ∧ StrictMonoOn v (Ici 0) ∧ Tendsto v atTop atTop ∧
      Ψ 0 = 0 ∧ ContinuousOn Ψ (Ici 0) ∧ StrictMonoOn Ψ (Ici 0) ∧ Tendsto Ψ atTop atTop ∧
      ContinuousOn h (Ioi 0) ∧ AntitoneOn h (Ioi 0) ∧ (∀ ⦃r : ℝ⦄, 0 < r → 1 ≤ h r) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → C_v⁻¹ * (t / s) ^ α₁ ≤ v t / v s) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → v t / v s ≤ C_v * (t / s) ^ α₂) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → C_Ψ⁻¹ * (t / s) ^ β₁ ≤ Ψ t / Ψ s) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → Ψ t / Ψ s ≤ C_Ψ * (t / s) ^ β₂) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → h s / h t ≤ C_h * (t / s) ^ ε_h) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩

/-- Strict positivity `0 < v(r)` for `r > 0`. -/
theorem IsDiffusionScaleTriple.v_pos {v Ψ h : ℝ → ℝ} {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {r : ℝ} (hr : 0 < r) :
    0 < v r := by
  rw [← H.v_zero]
  exact H.v_strictMonoOn (le_refl 0) hr.le hr

/-- Strict positivity `0 < Ψ(r)` for `r > 0`. -/
theorem IsDiffusionScaleTriple.Ψ_pos {v Ψ h : ℝ → ℝ} {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {r : ℝ} (hr : 0 < r) :
    0 < Ψ r := by
  rw [← H.Ψ_zero]
  exact H.Ψ_strictMonoOn (le_refl 0) hr.le hr

/-- Strict positivity `0 < h(r)` for `r > 0`. -/
theorem IsDiffusionScaleTriple.h_pos {v Ψ h : ℝ → ℝ} {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {r : ℝ} (hr : 0 < r) :
    0 < h r :=
  lt_of_lt_of_le zero_lt_one (H.one_le_h hr)

/-- Lower bound `1 ≤ C_Ψ` deduced by setting `s = t = 1` in `Ψ_ratio_upper`. -/
theorem IsDiffusionScaleTriple.one_le_C_Ψ {v Ψ h : ℝ → ℝ} {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) :
    1 ≤ C_Ψ := by
  have hup := H.Ψ_ratio_upper zero_lt_one le_rfl
  have hp := H.Ψ_pos zero_lt_one
  rw [div_self hp.ne', div_self one_ne_zero, one_rpow, mul_one] at hup
  exact hup

/-- Lower bound `1 ≤ C_h` deduced by setting `s = t = 1` in `h_ratio_upper`. -/
theorem IsDiffusionScaleTriple.one_le_C_h {v Ψ h : ℝ → ℝ} {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) :
    1 ≤ C_h := by
  have hup := H.h_ratio_upper zero_lt_one le_rfl
  have hp := H.h_pos zero_lt_one
  rw [div_self hp.ne', div_self one_ne_zero, one_rpow, mul_one] at hup
  exact hup

/-- Generalized inverse on `[0, ∞)` of a non-negative scale function `Ψ`, taking value `0` on
`(-∞, 0]`. -/
def scaleHomeomorphInv (Ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then sInf {r : ℝ | 0 ≤ r ∧ u ≤ Ψ r} else 0

/-- Definitional expansion of `scaleHomeomorphInv`. -/
theorem scaleHomeomorphInv_def (Ψ : ℝ → ℝ) (u : ℝ) :
    scaleHomeomorphInv Ψ u = if 0 < u then sInf {r : ℝ | 0 ≤ r ∧ u ≤ Ψ r} else 0 := by
  rfl

@[simp, grind =]
theorem scaleHomeomorphInv_of_nonpos (Ψ : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    scaleHomeomorphInv Ψ u = 0 := by
  simp [scaleHomeomorphInv, not_lt.mpr hu]

/-- Evaluation of `scaleHomeomorphInv` at `0`. -/
@[grind =]
theorem scaleHomeomorphInv_zero (Ψ : ℝ → ℝ) : scaleHomeomorphInv Ψ 0 = 0 :=
  scaleHomeomorphInv_of_nonpos Ψ le_rfl

private lemma exists_preimage_of_scale_axioms {Ψ : ℝ → ℝ} (h0 : Ψ 0 = 0)
    (hcont : ContinuousOn Ψ (Ici 0)) (htop : Tendsto Ψ atTop atTop) {u : ℝ} (hu : 0 ≤ u) :
    ∃ r ≥ 0, Ψ r = u := by
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp htop u).exists_forall_of_atTop
  set M := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  have huΨM : u ≤ Ψ M := hR M (le_max_left R 0)
  have hmem : u ∈ Icc (Ψ 0) (Ψ M) := ⟨by simpa [h0] using hu, huΨM⟩
  obtain ⟨r, hrIcc, hΨr⟩ := intermediate_value_Icc hM0 (hcont.mono Icc_subset_Ici_self) hmem
  exact ⟨r, hrIcc.1, hΨr⟩

private lemma scaleHomeomorphInv_eq_of_apply_eq {Ψ : ℝ → ℝ} (hmono : StrictMonoOn Ψ (Ici 0))
    {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) (hΨr : Ψ r = u) :
    scaleHomeomorphInv Ψ u = r := by
  have hset : {x : ℝ | 0 ≤ x ∧ u ≤ Ψ x} = Ici r := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Ici, ← hΨr]
    constructor
    · rintro ⟨hx0, hle⟩
      exact (hmono.le_iff_le hr hx0).mp hle
    · intro hrx
      have hx0 : 0 ≤ x := hr.trans hrx
      exact ⟨hx0, (hmono.le_iff_le hr hx0).mpr hrx⟩
  simp [scaleHomeomorphInv, hu, hset, csInf_Ici]

/-- Right-inverse identity `Ψ(Ψ⁻¹(u)) = u` on `[0, ∞)`. -/
theorem IsDiffusionScaleTriple.apply_scaleHomeomorphInv {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {u : ℝ} (hu : 0 ≤ u) :
    Ψ (scaleHomeomorphInv Ψ u) = u := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [H.Ψ_zero]
  · obtain ⟨r, hr0, hΨr⟩ :=
      exists_preimage_of_scale_axioms H.Ψ_zero H.Ψ_continuousOn H.Ψ_tendsto_atTop hu
    rw [scaleHomeomorphInv_eq_of_apply_eq H.Ψ_strictMonoOn hr0 hupos hΨr, hΨr]

/-- Left-inverse identity `Ψ⁻¹(Ψ(r)) = r` on `[0, ∞)`. -/
theorem IsDiffusionScaleTriple.scaleHomeomorphInv_apply_self {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {r : ℝ} (hr : 0 ≤ r) :
    scaleHomeomorphInv Ψ (Ψ r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [H.Ψ_zero]
  · exact scaleHomeomorphInv_eq_of_apply_eq H.Ψ_strictMonoOn hr (H.Ψ_pos hrpos) rfl

/-- Non-negativity `0 ≤ Ψ⁻¹(u)` for all `u ∈ ℝ`. -/
theorem IsDiffusionScaleTriple.scaleHomeomorphInv_nonneg {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) (u : ℝ) :
    0 ≤ scaleHomeomorphInv Ψ u := by
  by_cases hu : 0 < u
  · obtain ⟨r, hr0, hΨr⟩ :=
      exists_preimage_of_scale_axioms H.Ψ_zero H.Ψ_continuousOn H.Ψ_tendsto_atTop hu.le
    rw [scaleHomeomorphInv_eq_of_apply_eq H.Ψ_strictMonoOn hr0 hu hΨr]
    exact hr0
  · simp [scaleHomeomorphInv_of_nonpos Ψ (not_lt.mp hu)]

/-- Strict positivity `0 < Ψ⁻¹(u)` for `u > 0`. -/
theorem IsDiffusionScaleTriple.scaleHomeomorphInv_pos {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {u : ℝ} (hu : 0 < u) :
    0 < scaleHomeomorphInv Ψ u := by
  have h0 : 0 ≤ scaleHomeomorphInv Ψ u := H.scaleHomeomorphInv_nonneg u
  rcases eq_or_lt_of_le h0 with heq | hlt
  · exfalso
    have hΨ := H.apply_scaleHomeomorphInv hu.le
    rw [← heq, H.Ψ_zero] at hΨ
    linarith
  · exact hlt

/-- Strict monotonicity of `scaleHomeomorphInv Ψ` on `[0, ∞)`. -/
theorem IsDiffusionScaleTriple.strictMonoOn_scaleHomeomorphInv {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) :
    StrictMonoOn (scaleHomeomorphInv Ψ) (Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hnot
  push Not at hnot
  have hle := H.Ψ_strictMonoOn.monotoneOn (H.scaleHomeomorphInv_nonneg u₂)
    (H.scaleHomeomorphInv_nonneg u₁) hnot
  rw [H.apply_scaleHomeomorphInv hu₂, H.apply_scaleHomeomorphInv hu₁] at hle
  linarith

/-- Lower power-ratio bound `C_Ψ^{-1 / β₂} (t / s)^{1 / β₂} ≤ Ψ⁻¹(t) / Ψ⁻¹(s)` for `0 < s ≤ t`. -/
theorem IsDiffusionScaleTriple.scaleHomeomorphInv_ratio_lower {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    C_Ψ ^ (-(1 / β₂)) * (t / s) ^ (1 / β₂) ≤
      scaleHomeomorphInv Ψ t / scaleHomeomorphInv Ψ s := by
  have ht : 0 < t := hs.trans_le hst
  set a := scaleHomeomorphInv Ψ s
  set b := scaleHomeomorphInv Ψ t
  have ha : 0 < a := H.scaleHomeomorphInv_pos hs
  have hab : a ≤ b := H.strictMonoOn_scaleHomeomorphInv.monotoneOn hs.le ht.le hst
  have hβ₂_pos : 0 < β₂ := (zero_lt_one.trans H.one_lt_β₁).trans_le H.β_le
  have hup := H.Ψ_ratio_upper ha hab
  rw [H.apply_scaleHomeomorphInv ht.le, H.apply_scaleHomeomorphInv hs.le] at hup
  have hdiv : C_Ψ⁻¹ * (t / s) ≤ (b / a) ^ β₂ := by
    have hC : 0 < C_Ψ := H.C_Ψ_pos
    calc C_Ψ⁻¹ * (t / s) ≤ C_Ψ⁻¹ * (C_Ψ * (b / a) ^ β₂) :=
          mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hC.le)
      _ = (b / a) ^ β₂ := inv_mul_cancel_left₀ hC.ne' _
  have hba_nn : 0 ≤ b / a := div_nonneg (ha.le.trans hab) ha.le
  have hts_nn : 0 ≤ t / s := div_nonneg ht.le hs.le
  have hpow := rpow_le_rpow (mul_nonneg (inv_nonneg.mpr H.C_Ψ_pos.le) hts_nn) hdiv
    (div_pos zero_lt_one hβ₂_pos).le
  rw [mul_rpow (inv_nonneg.mpr H.C_Ψ_pos.le) hts_nn, inv_rpow H.C_Ψ_pos.le,
    ← rpow_neg H.C_Ψ_pos.le, ← rpow_mul hba_nn, mul_one_div_cancel hβ₂_pos.ne',
    rpow_one] at hpow
  exact hpow

/-- Upper power-ratio bound `Ψ⁻¹(t) / Ψ⁻¹(s) ≤ C_Ψ^{1 / β₁} (t / s)^{1 / β₁}` for `0 < s ≤ t`. -/
theorem IsDiffusionScaleTriple.scaleHomeomorphInv_ratio_upper {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    scaleHomeomorphInv Ψ t / scaleHomeomorphInv Ψ s ≤
      C_Ψ ^ (1 / β₁) * (t / s) ^ (1 / β₁) := by
  have ht : 0 < t := hs.trans_le hst
  set a := scaleHomeomorphInv Ψ s
  set b := scaleHomeomorphInv Ψ t
  have ha : 0 < a := H.scaleHomeomorphInv_pos hs
  have hab : a ≤ b := H.strictMonoOn_scaleHomeomorphInv.monotoneOn hs.le ht.le hst
  have hβ₁_pos : 0 < β₁ := zero_lt_one.trans H.one_lt_β₁
  have hlow := H.Ψ_ratio_lower ha hab
  rw [H.apply_scaleHomeomorphInv ht.le, H.apply_scaleHomeomorphInv hs.le] at hlow
  have hmul : (b / a) ^ β₁ ≤ C_Ψ * (t / s) := by
    have hC : 0 < C_Ψ := H.C_Ψ_pos
    calc (b / a) ^ β₁ = C_Ψ * (C_Ψ⁻¹ * (b / a) ^ β₁) :=
          (mul_inv_cancel_left₀ hC.ne' _).symm
      _ ≤ C_Ψ * (t / s) := mul_le_mul_of_nonneg_left hlow hC.le
  have hba_nn : 0 ≤ b / a := div_nonneg (ha.le.trans hab) ha.le
  have hts_nn : 0 ≤ t / s := div_nonneg ht.le hs.le
  have hpow := rpow_le_rpow (rpow_nonneg hba_nn β₁) hmul (div_pos zero_lt_one hβ₁_pos).le
  rw [← rpow_mul hba_nn, mul_one_div_cancel hβ₁_pos.ne', rpow_one,
    mul_rpow H.C_Ψ_pos.le hts_nn] at hpow
  exact hpow

/-! ### 2. Canonical Power-Logarithmic Scale Triple and Sharpness -/

/-- Homogeneous power scale function `r ↦ r^γ` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
def powerScaleFun (γ r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ γ else 0

/-- Definitional expansion of `powerScaleFun`. -/
theorem powerScaleFun_def (γ r : ℝ) :
    powerScaleFun γ r = if 0 ≤ r then r ^ γ else 0 := by
  rfl

@[simp, grind =]
theorem powerScaleFun_of_nonneg (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    powerScaleFun γ r = r ^ γ := by
  simp [powerScaleFun, hr]

/-- Evaluation of `powerScaleFun γ` at `0` for `0 < γ`. -/
@[grind =]
theorem powerScaleFun_zero {γ : ℝ} (hγ : 0 < γ) : powerScaleFun γ 0 = 0 := by
  simp [powerScaleFun, zero_rpow hγ.ne']

/-- Standard logarithmic fluctuation factor `h(r) = log(e + r⁻¹)` on `(0, ∞)` (extended by `1` on
`(-∞, 0]`). -/
def logFluctuationFun (r : ℝ) : ℝ :=
  if 0 < r then Real.log (Real.exp 1 + r⁻¹) else 1

/-- Definitional expansion of `logFluctuationFun`. -/
theorem logFluctuationFun_def (r : ℝ) :
    logFluctuationFun r = if 0 < r then Real.log (Real.exp 1 + r⁻¹) else 1 := by
  rfl

@[simp, grind =]
theorem logFluctuationFun_of_pos {r : ℝ} (hr : 0 < r) :
    logFluctuationFun r = Real.log (Real.exp 1 + r⁻¹) := by
  simp [logFluctuationFun, hr]

/-- Lower bound `1 ≤ logFluctuationFun r` for all `r ∈ ℝ`. -/
theorem one_le_logFluctuationFun (r : ℝ) : 1 ≤ logFluctuationFun r := by
  by_cases hr : 0 < r
  · rw [logFluctuationFun_of_pos hr]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + r⁻¹) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [inv_pos.mpr hr])
  · simp [logFluctuationFun, hr]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  calc Real.log 2 ≤ Real.log (Real.exp 1) := by
        apply Real.log_le_log zero_lt_two
        linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = 1 := Real.log_exp 1

/-- For any `α > 0`, `β > 1`, and `ε_h > 0`, the power-logarithmic triple
`(r^α, r^β, log(e + r⁻¹))` forms a valid `IsDiffusionScaleTriple` with `C_v = C_Ψ = 1` and
explicit fluctuation constant `C_h = 2 + (e ε_h)⁻¹`. -/
theorem isDiffusionScaleTriple_power_log {α β ε_h : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hε : 0 < ε_h) :
    IsDiffusionScaleTriple (powerScaleFun α) (powerScaleFun β) logFluctuationFun
      1 α α 1 β β (2 + (Real.exp 1 * ε_h)⁻¹) ε_h := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hCh_pos : 0 < 2 + (Real.exp 1 * ε_h)⁻¹ := by positivity
  have hpow_cont : ∀ {γ : ℝ}, 0 < γ → ContinuousOn (powerScaleFun γ) (Ici 0) := by
    intro γ hγ
    refine (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hγ.le).congr ?_
    intro x hx
    exact powerScaleFun_of_nonneg γ hx
  have hpow_mono : ∀ {γ : ℝ}, 0 < γ → StrictMonoOn (powerScaleFun γ) (Ici 0) := by
    intro γ hγ x hx y hy hxy
    rw [powerScaleFun_of_nonneg γ hx, powerScaleFun_of_nonneg γ hy]
    exact rpow_lt_rpow hx hxy hγ
  have hpow_top : ∀ {γ : ℝ}, 0 < γ → Tendsto (powerScaleFun γ) atTop atTop := by
    intro γ hγ
    refine (tendsto_rpow_atTop hγ).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (powerScaleFun_of_nonneg γ hx).symm
  have hpow_ratio : ∀ {γ : ℝ}, 0 < γ → ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t →
      powerScaleFun γ t / powerScaleFun γ s = (t / s) ^ γ := by
    intro γ _ s t hs hst
    have ht : 0 < t := hs.trans_le hst
    rw [powerScaleFun_of_nonneg γ ht.le, powerScaleFun_of_nonneg γ hs.le,
      div_rpow ht.le hs.le]
  refine
    { C_v_pos := zero_lt_one
      α₁_pos := hα
      α_le := le_rfl
      C_Ψ_pos := zero_lt_one
      one_lt_β₁ := hβ
      β_le := le_rfl
      C_h_pos := hCh_pos
      ε_h_pos := hε
      v_zero := powerScaleFun_zero hα
      v_continuousOn := hpow_cont hα
      v_strictMonoOn := hpow_mono hα
      v_tendsto_atTop := hpow_top hα
      Ψ_zero := powerScaleFun_zero hβ0
      Ψ_continuousOn := hpow_cont hβ0
      Ψ_strictMonoOn := hpow_mono hβ0
      Ψ_tendsto_atTop := hpow_top hβ0
      h_continuousOn := ?_
      h_antitoneOn := ?_
      one_le_h := fun _ _ ↦ one_le_logFluctuationFun _
      v_ratio_lower := fun s t hs hst ↦ by simp [hpow_ratio hα hs hst]
      v_ratio_upper := fun s t hs hst ↦ by simp [hpow_ratio hα hs hst]
      Ψ_ratio_lower := fun s t hs hst ↦ by simp [hpow_ratio hβ0 hs hst]
      Ψ_ratio_upper := fun s t hs hst ↦ by simp [hpow_ratio hβ0 hs hst]
      h_ratio_upper := ?_ }
  · refine (ContinuousOn.log (continuousOn_const.add (continuousOn_id.inv₀ fun x hx ↦ ne_of_gt hx))
      fun x hx ↦ ?_).congr fun x hx ↦ logFluctuationFun_of_pos hx
    exact (add_pos (Real.exp_pos 1) (inv_pos.mpr hx)).ne'
  · intro s hs t ht hst
    rw [logFluctuationFun_of_pos hs, logFluctuationFun_of_pos ht]
    apply Real.log_le_log (add_pos (Real.exp_pos 1) (inv_pos.mpr ht))
    exact add_le_add_right (inv_anti₀ hs hst) (Real.exp 1)
  · intro s t hs hst
    have ht : 0 < t := hs.trans_le hst
    have hht_ge : 1 ≤ logFluctuationFun t := one_le_logFluctuationFun t
    have huts_ge : 1 ≤ t / s := (one_le_div hs).mpr hst
    have hpow_ge : 1 ≤ (t / s) ^ ε_h := one_le_rpow huts_ge hε.le
    by_cases hse : (Real.exp 1)⁻¹ ≤ s
    · rw [logFluctuationFun_of_pos hs]
      have hsinv : s⁻¹ ≤ Real.exp 1 := by
        simpa using inv_anti₀ (inv_pos.mpr (Real.exp_pos 1)) hse
      have hlog_le_two : Real.log (Real.exp 1 + s⁻¹) ≤ 2 := by
        calc Real.log (Real.exp 1 + s⁻¹)
            ≤ Real.log (2 * Real.exp 1) := by
              apply Real.log_le_log (add_pos (Real.exp_pos 1) (inv_pos.mpr hs))
              linarith
          _ = Real.log 2 + Real.log (Real.exp 1) :=
              Real.log_mul two_ne_zero (Real.exp_pos 1).ne'
          _ = Real.log 2 + 1 := by rw [Real.log_exp]
          _ ≤ 2 := by linarith [log_two_le_one]
      have he_inv_nn : 0 ≤ (Real.exp 1 * ε_h)⁻¹ := by positivity
      calc Real.log (Real.exp 1 + s⁻¹) / logFluctuationFun t
          ≤ Real.log (Real.exp 1 + s⁻¹) / 1 :=
            div_le_div_of_nonneg_left (zero_le_one.trans (by
              rw [← logFluctuationFun_of_pos hs]; exact one_le_logFluctuationFun s))
              zero_lt_one hht_ge
        _ ≤ 2 := by linarith
        _ ≤ (2 + (Real.exp 1 * ε_h)⁻¹) * 1 := by linarith
        _ ≤ (2 + (Real.exp 1 * ε_h)⁻¹) * (t / s) ^ ε_h :=
            mul_le_mul_of_nonneg_left hpow_ge hCh_pos.le
    · push Not at hse
      rw [logFluctuationFun_of_pos hs, logFluctuationFun_of_pos ht]
      set a := Real.exp 1 + s⁻¹
      set b := Real.exp 1 + t⁻¹
      have hb_pos : 0 < b := add_pos (Real.exp_pos 1) (inv_pos.mpr ht)
      have ha_pos : 0 < a := add_pos (Real.exp_pos 1) (inv_pos.mpr hs)
      have hba : b ≤ a := add_le_add_right (inv_anti₀ hs hst) (Real.exp 1)
      have hlogb_ge : 1 ≤ Real.log b := by
        simpa [b, logFluctuationFun_of_pos ht] using hht_ge
      have hlogb_pos : 0 < Real.log b := zero_lt_one.trans_le hlogb_ge
      have hquot_le : a / b ≤ 2 * (t / s) := by
        rw [div_le_iff₀ hb_pos]
        have hes : Real.exp 1 * s ≤ 1 := by
          have := mul_lt_mul_of_pos_left hse (Real.exp_pos 1)
          rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at this
          exact this.le
        have hcalc : a * s = Real.exp 1 * s + 1 := by
          simp [a, add_mul, inv_mul_cancel₀ hs.ne']
        have hcalc2 : 2 * (t / s) * b * s = 2 * Real.exp 1 * t + 2 := by
          simp only [b]
          field_simp [hs.ne', ht.ne']
        nlinarith [Real.exp_pos 1]
      have hlog_div : Real.log a / Real.log b ≤ 2 + Real.log (t / s) := by
        have hsplit : Real.log a / Real.log b = 1 + Real.log (a / b) / Real.log b := by
          rw [Real.log_div ha_pos.ne' hb_pos.ne']
          field_simp [hlogb_pos.ne']
          ring
        have hlog_ab_nonneg : 0 ≤ Real.log (a / b) :=
          Real.log_nonneg ((one_le_div hb_pos).mpr hba)
        calc Real.log a / Real.log b
            = 1 + Real.log (a / b) / Real.log b := hsplit
          _ ≤ 1 + Real.log (a / b) / 1 :=
              add_le_add_right (div_le_div_of_nonneg_left hlog_ab_nonneg zero_lt_one hlogb_ge) 1
          _ = 1 + Real.log (a / b) := by ring
          _ ≤ 1 + Real.log (2 * (t / s)) :=
              add_le_add_right (Real.log_le_log (div_pos ha_pos hb_pos) hquot_le) 1
          _ = 1 + Real.log 2 + Real.log (t / s) := by
              rw [Real.log_mul two_ne_zero (div_pos ht hs).ne']; ring
          _ ≤ 2 + Real.log (t / s) := by linarith [log_two_le_one]
      have hlog_u : Real.log (t / s) ≤ (Real.exp 1 * ε_h)⁻¹ * (t / s) ^ ε_h := by
        set y := (Real.exp 1)⁻¹ * (t / s) ^ ε_h
        have hy_pos : 0 < y := mul_pos (inv_pos.mpr (Real.exp_pos 1))
          (rpow_pos_of_pos (div_pos ht hs) ε_h)
        have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
        have h2 : Real.log y = -1 + ε_h * Real.log (t / s) := by
          simp only [y]
          rw [Real.log_mul (inv_ne_zero (Real.exp_pos 1).ne')
            (rpow_pos_of_pos (div_pos ht hs) ε_h).ne',
            Real.log_inv, Real.log_exp, Real.log_rpow (div_pos ht hs)]
        have h3 : ε_h * Real.log (t / s) ≤ y := by linarith
        calc Real.log (t / s) = ε_h⁻¹ * (ε_h * Real.log (t / s)) := by
              rw [inv_mul_cancel_left₀ hε.ne']
          _ ≤ ε_h⁻¹ * y := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε.le)
          _ = (Real.exp 1 * ε_h)⁻¹ * (t / s) ^ ε_h := by
              simp only [y, mul_inv_rev]; ring
      calc Real.log a / Real.log b
          ≤ 2 + Real.log (t / s) := hlog_div
        _ ≤ 2 * (t / s) ^ ε_h + (Real.exp 1 * ε_h)⁻¹ * (t / s) ^ ε_h :=
            add_le_add (by linarith) hlog_u
        _ = (2 + (Real.exp 1 * ε_h)⁻¹) * (t / s) ^ ε_h := by ring

/-- Hypothesis sharpness: at ballistic walk exponent `β = 1` (`Ψ(r) = r`), no choice of constants
makes `(v, id, h)` an `IsDiffusionScaleTriple` with `β₂ = 1`. -/
theorem not_isDiffusionScaleTriple_linear (v h : ℝ → ℝ) (C_v α₁ α₂ C_Ψ β₁ C_h ε_h : ℝ) :
    ¬ IsDiffusionScaleTriple v (powerScaleFun 1) h C_v α₁ α₂ C_Ψ β₁ 1 C_h ε_h := by
  intro H
  linarith [H.one_lt_β₁, H.β_le]

@[simp, grind =]
theorem scaleHomeomorphInv_powerScaleFun {β : ℝ} (hβ : 1 < β) {u : ℝ} (hu : 0 ≤ u) :
    scaleHomeomorphInv (powerScaleFun β) u = u ^ (1 / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have H := isDiffusionScaleTriple_power_log zero_lt_one hβ zero_lt_one
  have hr0 : 0 ≤ u ^ (1 / β) := rpow_nonneg hu (1 / β)
  have hΨ : powerScaleFun β (u ^ (1 / β)) = u := by
    rw [powerScaleFun_of_nonneg β hr0, ← rpow_mul hu, one_div_mul_cancel hβ0.ne', rpow_one]
  conv_lhs => rw [← hΨ]
  exact H.scaleHomeomorphInv_apply_self hr0

/-! ### 3. Perturbed Legendre–Fenchel Sub-Gaussian Rate Functional -/

/-- Exact Young–Legendre prefactor `c_β = (β - 1) β^{-β / (β - 1)}` for the sub-Gaussian rate of
the power time-scale `Ψ(r) = r^β`. -/
def powerSubGaussianConst (β : ℝ) : ℝ :=
  (β - 1) * β ^ (-β / (β - 1))

/-- Definitional expansion of `powerSubGaussianConst`. -/
theorem powerSubGaussianConst_def (β : ℝ) :
    powerSubGaussianConst β = (β - 1) * β ^ (-β / (β - 1)) := by
  rfl

/-- Positivity `0 < c_β` for `β > 1`. -/
theorem powerSubGaussianConst_pos {β : ℝ} (hβ : 1 < β) :
    0 < powerSubGaussianConst β := by
  rw [powerSubGaussianConst]
  exact mul_pos (sub_pos.mpr hβ) (rpow_pos_of_pos (zero_lt_one.trans hβ) _)

/-- Equivalent difference identity `c_β = β^{-1 / (β - 1)} - β^{-β / (β - 1)}` for `β > 1`. -/
theorem powerSubGaussianConst_eq_sub {β : ℝ} (hβ : 1 < β) :
    powerSubGaussianConst β = β ^ (-1 / (β - 1)) - β ^ (-β / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hexp : -1 / (β - 1) = 1 + (-β / (β - 1)) := by
    field_simp [hβ1]
    ring
  rw [powerSubGaussianConst, hexp, rpow_add hβ0, rpow_one]
  ring

/-- Perturbed Legendre–Fenchel sub-Gaussian rate functional
`Φ_κ(r, t) = sup_{s > 0} (r / Ψ⁻¹(s h(s)^κ) - t / s)`. -/
def perturbedSubGaussianRate (Ψ h : ℝ → ℝ) (κ r t : ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦ r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s) '' Ioi 0)

/-- Definitional expansion of `perturbedSubGaussianRate`. -/
theorem perturbedSubGaussianRate_def (Ψ h : ℝ → ℝ) (κ r t : ℝ) :
    perturbedSubGaussianRate Ψ h κ r t =
      sSup ((fun s : ℝ ↦ r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s) '' Ioi 0) := by
  rfl

/-- On-diagonal vanishing `Φ_κ(0, t) = 0` for `t > 0`. -/
@[simp, grind =]
theorem perturbedSubGaussianRate_zero_left (Ψ h : ℝ → ℝ) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    perturbedSubGaussianRate Ψ h κ 0 t = 0 := by
  rw [perturbedSubGaussianRate]
  apply le_antisymm
  · apply csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _)
    rintro _ ⟨s, hs, rfl⟩
    simp only [zero_div, zero_sub, neg_nonpos]
    exact div_nonneg ht.le hs.le
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set s := 2 * t / ε
    have hs : 0 < s := by positivity
    have hlt : 0 < (0 / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s) + ε := by
      have hts : t / s = ε / 2 := by
        simp only [s]
        field_simp [ht.ne', hε.ne']
      simp only [zero_div, zero_sub, hts]
      linarith
    have hbdd : BddAbove ((fun u : ℝ ↦ 0 / scaleHomeomorphInv Ψ (u * h u ^ κ) - t / u) '' Ioi 0) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; simp [div_nonneg ht.le hu.le]⟩
    have hmem : 0 / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s ∈
        (fun u : ℝ ↦ 0 / scaleHomeomorphInv Ψ (u * h u ^ κ) - t / u) '' Ioi 0 := ⟨s, hs, rfl⟩
    linarith [le_csSup hbdd hmem]

private lemma rpow_one_add_inv_sub_one {x β : ℝ} (hx : 0 < x) (hβ : 1 < β) :
    x * x ^ (1 / (β - 1)) = x ^ (β / (β - 1)) := by
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hexp : 1 + 1 / (β - 1) = β / (β - 1) := by
    field_simp [hβ1]
    ring
  rw [← hexp, rpow_add hx, rpow_one]

private lemma pointwise_power_young_le {β r t s : ℝ} (hβ : 1 < β) (hr : 0 ≤ r) (ht : 0 < t)
    (hs : 0 < s) :
    r / (s ^ (1 / β)) - t / s ≤ powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_div, zero_sub, neg_le_iff_add_nonneg]
    exact add_nonneg (mul_nonneg (powerSubGaussianConst_pos hβ).le (by
      rw [zero_rpow (zero_lt_one.trans hβ).ne', zero_div,
        zero_rpow (div_pos zero_lt_one (sub_pos.mpr hβ)).ne'])) (div_nonneg ht.le hs.le)
  · have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
    set q := β / (β - 1)
    have hpq : β.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hβ, ?_⟩
      dsimp [q]
      field_simp [hβ0.ne', hβ1.ne']
      ring
    set A := (t * β / s) ^ (1 / β)
    set B := r * (t * β) ^ (-1 / β)
    have hA0 : 0 ≤ A := rpow_nonneg (by positivity) _
    have hB0 : 0 ≤ B := mul_nonneg hr_pos.le (rpow_nonneg (by positivity) _)
    have hyoung := Real.young_inequality_of_nonneg hA0 hB0 hpq
    have hAB : A * B = r / s ^ (1 / β) := by
      dsimp [A, B]
      rw [div_rpow (mul_pos ht hβ0).le hs.le]
      have hcancel : (t * β) ^ (1 / β) * (t * β) ^ (-1 / β) = 1 := by
        rw [← rpow_add (mul_pos ht hβ0)]
        have : 1 / β + -1 / β = 0 := by ring
        rw [this, rpow_zero]
      calc ((t * β) ^ (1 / β) / s ^ (1 / β)) * (r * (t * β) ^ (-1 / β))
          = r * ((t * β) ^ (1 / β) * (t * β) ^ (-1 / β)) / s ^ (1 / β) := by ring
        _ = r / s ^ (1 / β) := by rw [hcancel, mul_one]
    have hAp : A ^ β / β = t / s := by
      dsimp [A]
      rw [← rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', rpow_one]
      field_simp [hβ0.ne', hs.ne']
    have hBq : B ^ q / q = powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)) := by
      dsimp [B, q]
      rw [mul_rpow hr_pos.le (rpow_nonneg (by positivity) _),
        ← rpow_mul (by positivity), div_rpow (rpow_nonneg hr_pos.le β) ht.le,
        ← rpow_mul hr_pos.le, mul_one_div, div_eq_inv_mul, inv_div]
      have hexp1 : -1 / β * (β / (β - 1)) = -1 / (β - 1) := by
        field_simp [hβ0.ne', hβ1.ne']
      rw [hexp1, mul_rpow ht.le hβ0.le]
      have ht_eq : (t ^ (1 / (β - 1)))⁻¹ = t ^ (-1 / (β - 1)) := by
        rw [← rpow_neg ht.le, neg_div]
      have hβ_eq : (β - 1) / β * β ^ (-1 / (β - 1)) = powerSubGaussianConst β := by
        rw [powerSubGaussianConst]
        have hpow_b : β⁻¹ * β ^ (-1 / (β - 1)) = β ^ (-β / (β - 1)) := by
          rw [← rpow_neg_one β, ← rpow_add hβ0]
          congr 1
          field_simp [hβ1.ne']
          ring
        calc (β - 1) / β * β ^ (-1 / (β - 1))
            = (β - 1) * (β⁻¹ * β ^ (-1 / (β - 1))) := by ring
          _ = (β - 1) * β ^ (-β / (β - 1)) := by rw [hpow_b]
      rw [div_eq_mul_inv (r ^ (β / (β - 1))), ht_eq]
      calc (β - 1) / β * (r ^ (β / (β - 1)) * (t ^ (-1 / (β - 1)) * β ^ (-1 / (β - 1))))
          = ((β - 1) / β * β ^ (-1 / (β - 1))) * (r ^ (β / (β - 1)) * t ^ (-1 / (β - 1))) := by
            ring
        _ = powerSubGaussianConst β * (r ^ (β / (β - 1)) * t ^ (-1 / (β - 1))) := by rw [hβ_eq]
    linarith

/-- Exact closed-form evaluation `Φ_0(r, t) = c_β (r^β / t)^{1 / (β - 1)}` for the power scale
`Ψ(r) = r^β` (`β > 1`, `r ≥ 0`, `t > 0`). -/
theorem perturbedSubGaussianRate_power_zero (h : ℝ → ℝ) {β r t : ℝ} (hβ : 1 < β) (hr : 0 ≤ r)
    (ht : 0 < t) :
    perturbedSubGaussianRate (powerScaleFun β) h 0 r t =
      powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [perturbedSubGaussianRate_zero_left _ _ _ ht, zero_rpow hβ0.ne', zero_div,
      zero_rpow (div_pos zero_lt_one hβ1).ne', mul_zero]
  · rw [perturbedSubGaussianRate]
    have hbdd : BddAbove
        ((fun s : ℝ ↦ r / scaleHomeomorphInv (powerScaleFun β) (s * h s ^ (0 : ℝ)) - t / s) ''
          Ioi 0) := by
      refine ⟨powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_pos : 0 < s := hs
      dsimp only
      rw [rpow_zero, mul_one, scaleHomeomorphInv_powerScaleFun hβ hs_pos.le]
      exact pointwise_power_young_le hβ hr_pos.le ht hs_pos
    apply le_antisymm
    · apply csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _)
      rintro _ ⟨s, hs, rfl⟩
      have hs_pos : 0 < s := hs
      dsimp only
      rw [rpow_zero, mul_one, scaleHomeomorphInv_powerScaleFun hβ hs_pos.le]
      exact pointwise_power_young_le hβ hr_pos.le ht hs_pos
    · set s₀ := β ^ (β / (β - 1)) * (t / r) ^ (β / (β - 1))
      have hs₀ : 0 < s₀ := mul_pos (rpow_pos_of_pos hβ0 _) (rpow_pos_of_pos (div_pos ht hr_pos) _)
      have hval : r / scaleHomeomorphInv (powerScaleFun β) (s₀ * h s₀ ^ (0 : ℝ)) - t / s₀ =
          powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)) := by
        rw [rpow_zero, mul_one, scaleHomeomorphInv_powerScaleFun hβ hs₀.le]
        dsimp [s₀]
        rw [mul_rpow (rpow_nonneg hβ0.le _) (rpow_nonneg (div_nonneg ht.le hr_pos.le) _),
          ← rpow_mul hβ0.le, ← rpow_mul (div_nonneg ht.le hr_pos.le)]
        have hexp_b : β / (β - 1) * (1 / β) = 1 / (β - 1) := by
          field_simp [hβ0.ne', hβ1.ne']
        rw [hexp_b, div_rpow ht.le hr_pos.le, div_rpow (rpow_nonneg hr_pos.le β) ht.le,
          ← rpow_mul hr_pos.le]
        have hexp_r : β * (1 / (β - 1)) = β / (β - 1) := by ring
        rw [hexp_r, powerSubGaussianConst_eq_sub hβ]
        have hr_comb := rpow_one_add_inv_sub_one hr_pos hβ
        have ht_comb := rpow_one_add_inv_sub_one ht hβ
        have hterm1 : r / (β ^ (1 / (β - 1)) * (t ^ (1 / (β - 1)) / r ^ (1 / (β - 1)))) =
            β ^ (-1 / (β - 1)) * (r ^ (β / (β - 1)) / t ^ (1 / (β - 1))) := by
          rw [neg_div, rpow_neg hβ0.le]
          field_simp [(rpow_pos_of_pos hβ0 _).ne', (rpow_pos_of_pos ht _).ne',
            (rpow_pos_of_pos hr_pos _).ne']
          linarith [hr_comb]
        have hterm2 : t / (β ^ (β / (β - 1)) * (t / r) ^ (β / (β - 1))) =
            β ^ (-β / (β - 1)) * (r ^ (β / (β - 1)) / t ^ (1 / (β - 1))) := by
          rw [div_rpow ht.le hr_pos.le, neg_div, rpow_neg hβ0.le]
          field_simp [(rpow_pos_of_pos hβ0 _).ne', (rpow_pos_of_pos ht _).ne',
            (rpow_pos_of_pos hr_pos _).ne']
          linarith [ht_comb]
        rw [hterm1, hterm2]
        ring
      rw [← hval]
      exact le_csSup hbdd ⟨s₀, hs₀, rfl⟩

/-- Upper boundedness of the defining supremum for `perturbedSubGaussianRate` under any
`IsDiffusionScaleTriple`. -/
theorem IsDiffusionScaleTriple.bddAbove_perturbedSubGaussianRate {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h)
    {κ r t : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (ht : 0 < t) :
    BddAbove ((fun s : ℝ ↦ r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s) '' Ioi 0) := by
  have hΨ1_pos : 0 < scaleHomeomorphInv Ψ 1 := H.scaleHomeomorphInv_pos zero_lt_one
  have hCΨ_pos : 0 < C_Ψ := H.C_Ψ_pos
  have hβ₁ : 1 < β₁ := H.one_lt_β₁
  have hβ₂ : 1 < β₂ := H.one_lt_β₁.trans_le H.β_le
  set r₁ := r * (scaleHomeomorphInv Ψ 1)⁻¹ * C_Ψ ^ (1 / β₁)
  set r₂ := r * (scaleHomeomorphInv Ψ 1)⁻¹ * C_Ψ ^ (1 / β₂)
  have hr₁_nn : 0 ≤ r₁ := mul_nonneg (mul_nonneg hr (inv_nonneg.mpr hΨ1_pos.le))
    (rpow_nonneg hCΨ_pos.le _)
  have hr₂_nn : 0 ≤ r₂ := mul_nonneg (mul_nonneg hr (inv_nonneg.mpr hΨ1_pos.le))
    (rpow_nonneg hCΨ_pos.le _)
  refine ⟨max (powerSubGaussianConst β₁ * (r₁ ^ β₁ / t) ^ (1 / (β₁ - 1)))
    (powerSubGaussianConst β₂ * (r₂ ^ β₂ / t) ^ (1 / (β₂ - 1))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs_pos : 0 < s := hs
  dsimp only
  have hhs : 1 ≤ h s := H.one_le_h hs_pos
  have hhpow : 1 ≤ h s ^ κ := one_le_rpow hhs hκ
  have hsh : s ≤ s * h s ^ κ := le_mul_of_one_le_right hs_pos.le hhpow
  have hmono : scaleHomeomorphInv Ψ s ≤ scaleHomeomorphInv Ψ (s * h s ^ κ) :=
    H.strictMonoOn_scaleHomeomorphInv.monotoneOn hs_pos.le
      (mul_pos hs_pos (zero_lt_one.trans_le hhpow)).le hsh
  have hstep1 : r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s ≤
      r / scaleHomeomorphInv Ψ s - t / s :=
    sub_le_sub_right (div_le_div_of_nonneg_left hr (H.scaleHomeomorphInv_pos hs_pos) hmono) (t / s)
  by_cases hs1 : 1 ≤ s
  · have hlow := H.scaleHomeomorphInv_ratio_lower zero_lt_one hs1
    rw [div_one] at hlow
    have hinv_ge : scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₂)) * s ^ (1 / β₂) ≤
        scaleHomeomorphInv Ψ s := by
      have := mul_le_mul_of_nonneg_left hlow hΨ1_pos.le
      calc scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₂)) * s ^ (1 / β₂)
          = scaleHomeomorphInv Ψ 1 * (C_Ψ ^ (-(1 / β₂)) * s ^ (1 / β₂)) := by ring
        _ ≤ scaleHomeomorphInv Ψ 1 * (scaleHomeomorphInv Ψ s / scaleHomeomorphInv Ψ 1) := this
        _ = scaleHomeomorphInv Ψ s := mul_div_cancel₀ _ hΨ1_pos.ne'
    have hdiv_le : r / scaleHomeomorphInv Ψ s ≤ r₂ / s ^ (1 / β₂) := by
      have hden_pos : 0 < scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₂)) * s ^ (1 / β₂) :=
        mul_pos (mul_pos hΨ1_pos (rpow_pos_of_pos hCΨ_pos _)) (rpow_pos_of_pos hs_pos _)
      calc r / scaleHomeomorphInv Ψ s
          ≤ r / (scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₂)) * s ^ (1 / β₂)) :=
            div_le_div_of_nonneg_left hr hden_pos hinv_ge
        _ = r₂ / s ^ (1 / β₂) := by
            dsimp [r₂]
            rw [rpow_neg hCΨ_pos.le]
            field_simp [hΨ1_pos.ne', (rpow_pos_of_pos hCΨ_pos _).ne',
              (rpow_pos_of_pos hs_pos _).ne']
    exact (hstep1.trans (sub_le_sub_right hdiv_le _)).trans
      ((pointwise_power_young_le hβ₂ hr₂_nn ht hs_pos).trans (le_max_right _ _))
  · push Not at hs1
    have hup := H.scaleHomeomorphInv_ratio_upper hs_pos hs1.le
    have hinv_ge : scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₁)) * s ^ (1 / β₁) ≤
        scaleHomeomorphInv Ψ s := by
      have hpos_s : 0 < scaleHomeomorphInv Ψ s := H.scaleHomeomorphInv_pos hs_pos
      have hpos_c : 0 < C_Ψ ^ (1 / β₁) := rpow_pos_of_pos hCΨ_pos _
      have hpos_s_pow : 0 < s ^ (1 / β₁) := rpow_pos_of_pos hs_pos _
      rw [div_le_iff₀ hpos_s, div_rpow zero_le_one hs_pos.le, one_rpow] at hup
      rw [rpow_neg hCΨ_pos.le]
      calc scaleHomeomorphInv Ψ 1 * (C_Ψ ^ (1 / β₁))⁻¹ * s ^ (1 / β₁)
          ≤ (C_Ψ ^ (1 / β₁) * (1 / s ^ (1 / β₁)) * scaleHomeomorphInv Ψ s) *
              (C_Ψ ^ (1 / β₁))⁻¹ * s ^ (1 / β₁) := by gcongr
        _ = scaleHomeomorphInv Ψ s := by
            field_simp [hpos_c.ne', hpos_s_pow.ne']
    have hdiv_le : r / scaleHomeomorphInv Ψ s ≤ r₁ / s ^ (1 / β₁) := by
      have hden_pos : 0 < scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₁)) * s ^ (1 / β₁) :=
        mul_pos (mul_pos hΨ1_pos (rpow_pos_of_pos hCΨ_pos _)) (rpow_pos_of_pos hs_pos _)
      calc r / scaleHomeomorphInv Ψ s
          ≤ r / (scaleHomeomorphInv Ψ 1 * C_Ψ ^ (-(1 / β₁)) * s ^ (1 / β₁)) :=
            div_le_div_of_nonneg_left hr hden_pos hinv_ge
        _ = r₁ / s ^ (1 / β₁) := by
            dsimp [r₁]
            rw [rpow_neg hCΨ_pos.le]
            field_simp [hΨ1_pos.ne', (rpow_pos_of_pos hCΨ_pos _).ne',
              (rpow_pos_of_pos hs_pos _).ne']
    exact (hstep1.trans (sub_le_sub_right hdiv_le _)).trans
      ((pointwise_power_young_le hβ₁ hr₁_nn ht hs_pos).trans (le_max_left _ _))

/-- Perturbed power-scaling lower bound: for `Ψ(r) = r^β` (`β > 1`) and any antitone
`h : (0, ∞) → [1, ∞)` with upper-bounded supremum,
`c_β (r^β / t)^{1 / (β - 1)} h((t / r)^{β / (β - 1)})^{-κ / (β - 1)} ≤ Φ_κ(r, t)` for all
`κ ≥ 0` and `r, t > 0`. -/
theorem le_perturbedSubGaussianRate_power {h : ℝ → ℝ} {β κ r t : ℝ} (hβ : 1 < β)
    (h_anti : AntitoneOn h (Ioi 0)) (h_ge_one : ∀ ⦃u : ℝ⦄, 0 < u → 1 ≤ h u)
    (h_bdd : BddAbove
      ((fun s : ℝ ↦ r / scaleHomeomorphInv (powerScaleFun β) (s * h s ^ κ) - t / s) '' Ioi 0))
    (hκ : 0 ≤ κ) (hr : 0 < r) (ht : 0 < t) :
    powerSubGaussianConst β * (r ^ β / t) ^ (1 / (β - 1)) *
        h ((t / r) ^ (β / (β - 1))) ^ (-κ / (β - 1)) ≤
      perturbedSubGaussianRate (powerScaleFun β) h κ r t := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  set u₀ := (t / r) ^ (β / (β - 1))
  have hu₀_pos : 0 < u₀ := rpow_pos_of_pos (div_pos ht hr) _
  have hhu₀_ge : 1 ≤ h u₀ := h_ge_one hu₀_pos
  have hhu₀_pos : 0 < h u₀ := zero_lt_one.trans_le hhu₀_ge
  set s := β ^ (β / (β - 1)) * u₀ * h u₀ ^ (κ / (β - 1))
  have hs_ge_u₀ : u₀ ≤ s := by
    have hb_ge : 1 ≤ β ^ (β / (β - 1)) := one_le_rpow hβ.le (by positivity)
    have hh_ge : 1 ≤ h u₀ ^ (κ / (β - 1)) := one_le_rpow hhu₀_ge (div_nonneg hκ hβ1.le)
    calc u₀ = 1 * u₀ * 1 := by ring
      _ ≤ β ^ (β / (β - 1)) * u₀ * h u₀ ^ (κ / (β - 1)) := by gcongr
  have hs_pos : 0 < s := hu₀_pos.trans_le hs_ge_u₀
  have hhs_ge : 1 ≤ h s := h_ge_one hs_pos
  have hhs_pos : 0 < h s := zero_lt_one.trans_le hhs_ge
  have hhs_le : h s ≤ h u₀ := h_anti hu₀_pos hs_pos hs_ge_u₀
  have harg_nn : 0 ≤ s * h s ^ κ := mul_nonneg hs_pos.le (rpow_nonneg hhs_pos.le κ)
  have hmem : r / scaleHomeomorphInv (powerScaleFun β) (s * h s ^ κ) - t / s ∈
      (fun w : ℝ ↦ r / scaleHomeomorphInv (powerScaleFun β) (w * h w ^ κ) - t / w) '' Ioi 0 :=
    ⟨s, hs_pos, rfl⟩
  refine le_trans ?_ (le_csSup h_bdd hmem)
  rw [scaleHomeomorphInv_powerScaleFun hβ harg_nn, mul_rpow hs_pos.le (rpow_nonneg hhs_pos.le κ),
    ← rpow_mul hhs_pos.le]
  have hhs_pow_le : (h s) ^ (κ * (1 / β)) ≤ (h u₀) ^ (κ * (1 / β)) :=
    rpow_le_rpow hhs_pos.le hhs_le (by positivity)
  have hstep1 : r / (s ^ (1 / β) * h u₀ ^ (κ * (1 / β))) - t / s ≤
      r / (s ^ (1 / β) * h s ^ (κ * (1 / β))) - t / s := by
    gcongr
  refine le_trans ?_ hstep1
  apply le_of_eq
  have hr_comb := rpow_one_add_inv_sub_one hr hβ
  have ht_comb := rpow_one_add_inv_sub_one ht hβ
  have hexp_b : β / (β - 1) * (1 / β) = 1 / (β - 1) := by field_simp [hβ0.ne', hβ1.ne']
  have hexp_h : κ / (β - 1) * (1 / β) + κ * (1 / β) = κ / (β - 1) := by
    field_simp [hβ0.ne', hβ1.ne']; ring
  have hexp_r : β * (1 / (β - 1)) = β / (β - 1) := by ring
  have hs_pow : s ^ (1 / β) * h u₀ ^ (κ * (1 / β)) =
      β ^ (1 / (β - 1)) * (t ^ (1 / (β - 1)) / r ^ (1 / (β - 1))) * h u₀ ^ (κ / (β - 1)) := by
    dsimp [s, u₀]
    rw [mul_rpow (mul_nonneg (rpow_nonneg hβ0.le _) (rpow_nonneg (div_nonneg ht.le hr.le) _))
        (rpow_nonneg hhu₀_pos.le _),
      mul_rpow (rpow_nonneg hβ0.le _) (rpow_nonneg (div_nonneg ht.le hr.le) _),
      ← rpow_mul hβ0.le, ← rpow_mul (div_nonneg ht.le hr.le), ← rpow_mul hhu₀_pos.le,
      hexp_b, mul_assoc (_ * _), ← rpow_add hhu₀_pos, hexp_h, div_rpow ht.le hr.le]
  rw [hs_pow, div_rpow (rpow_nonneg hr.le β) ht.le, ← rpow_mul hr.le, hexp_r,
    powerSubGaussianConst_eq_sub hβ]
  have hh_inv : h ((t / r) ^ (β / (β - 1))) ^ (-κ / (β - 1)) = (h u₀ ^ (κ / (β - 1)))⁻¹ := by
    change h u₀ ^ (-κ / (β - 1)) = _
    rw [neg_div, rpow_neg hhu₀_pos.le]
  have hb1_inv : β ^ (-1 / (β - 1)) = (β ^ (1 / (β - 1)))⁻¹ := by
    rw [neg_div, rpow_neg hβ0.le]
  have hb2_inv : β ^ (-β / (β - 1)) = (β ^ (β / (β - 1)))⁻¹ := by
    rw [neg_div, rpow_neg hβ0.le]
  have hs_unfold : s =
      β ^ (β / (β - 1)) * (t ^ (β / (β - 1)) / r ^ (β / (β - 1))) * h u₀ ^ (κ / (β - 1)) := by
    dsimp [s, u₀]
    rw [div_rpow ht.le hr.le]
  rw [hh_inv, hb1_inv, hb2_inv, hs_unfold]
  field_simp [(rpow_pos_of_pos hβ0 _).ne', (rpow_pos_of_pos ht _).ne',
    (rpow_pos_of_pos hr _).ne', (rpow_pos_of_pos hhu₀_pos _).ne']
  linear_combination
    β ^ (β / (β - 1)) * t ^ (β / (β - 1)) * hr_comb.symm -
      β ^ (1 / (β - 1)) * r ^ (β / (β - 1)) * ht_comb.symm

/-- Strict positivity `0 < Φ_κ(r, t)` for all `r, t > 0` and `κ ≥ 0` under any
`IsDiffusionScaleTriple`. -/
theorem IsDiffusionScaleTriple.perturbedSubGaussianRate_pos {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h)
    {κ r t : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (ht : 0 < t) :
    0 < perturbedSubGaussianRate Ψ h κ r t := by
  have hβ₁ : 1 < β₁ := H.one_lt_β₁
  have hlim : Tendsto (fun s : ℝ ↦ s * (s * h 1 ^ κ) ^ (-(1 / β₁))) atTop atTop := by
    have hc : 0 < (h 1 ^ κ) ^ (-(1 / β₁)) :=
      rpow_pos_of_pos (rpow_pos_of_pos (H.h_pos zero_lt_one) κ) _
    have hexp_pos : 0 < 1 - 1 / β₁ := by
      have : 1 / β₁ < 1 := (div_lt_one (zero_lt_one.trans hβ₁)).mpr hβ₁
      linarith
    have hfun : ∀ᶠ s : ℝ in atTop,
        s * (s * h 1 ^ κ) ^ (-(1 / β₁)) = (h 1 ^ κ) ^ (-(1 / β₁)) * s ^ (1 - 1 / β₁) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [mul_rpow hs.le (rpow_nonneg (H.h_pos zero_lt_one).le κ)]
      have hs_pow : s * s ^ (-(1 / β₁)) = s ^ (1 - 1 / β₁) := by
        have : 1 - 1 / β₁ = 1 + -(1 / β₁) := by ring
        rw [this, rpow_add hs, rpow_one]
      calc s * (s ^ (-(1 / β₁)) * (h 1 ^ κ) ^ (-(1 / β₁)))
          = (h 1 ^ κ) ^ (-(1 / β₁)) * (s * s ^ (-(1 / β₁))) := by ring
        _ = (h 1 ^ κ) ^ (-(1 / β₁)) * s ^ (1 - 1 / β₁) := by rw [hs_pow]
    exact ((tendsto_rpow_atTop hexp_pos).const_mul_atTop hc).congr'
      (hfun.mono fun _ hx ↦ hx.symm)
  set target := 2 * t * scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) / r
  obtain ⟨S, hS⟩ := (tendsto_atTop.mp hlim target).exists_forall_of_atTop
  set s := max S 1
  have hs1 : 1 ≤ s := le_max_right S 1
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have htarget_le : target ≤ s * (s * h 1 ^ κ) ^ (-(1 / β₁)) := hS s (le_max_left S 1)
  have hhs_le : h s ≤ h 1 := H.h_antitoneOn zero_lt_one hs_pos hs1
  have hsh_le : s * h s ^ κ ≤ s * h 1 ^ κ :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (H.h_pos hs_pos).le hhs_le hκ) hs_pos.le
  have hsh_ge1 : 1 ≤ s * h s ^ κ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ s * h s ^ κ := mul_le_mul hs1 (one_le_rpow (H.one_le_h hs_pos) hκ) zero_le_one hs_pos.le
  have hup := H.scaleHomeomorphInv_ratio_upper zero_lt_one (hsh_ge1.trans hsh_le)
  rw [div_one] at hup
  have hΨ_le : scaleHomeomorphInv Ψ (s * h s ^ κ) ≤
      scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁) := by
    have hmono := H.strictMonoOn_scaleHomeomorphInv.monotoneOn
      (zero_le_one.trans hsh_ge1) (zero_le_one.trans (hsh_ge1.trans hsh_le)) hsh_le
    have hΨ1_pos := H.scaleHomeomorphInv_pos zero_lt_one
    calc scaleHomeomorphInv Ψ (s * h s ^ κ)
        ≤ scaleHomeomorphInv Ψ (s * h 1 ^ κ) := hmono
      _ = scaleHomeomorphInv Ψ 1 * (scaleHomeomorphInv Ψ (s * h 1 ^ κ) / scaleHomeomorphInv Ψ 1) :=
          (mul_div_cancel₀ _ hΨ1_pos.ne').symm
      _ ≤ scaleHomeomorphInv Ψ 1 * (C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁)) :=
          mul_le_mul_of_nonneg_left hup hΨ1_pos.le
      _ = scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁) := by ring
  have hpos_val : 0 < r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s := by
    have hΨ_pos := H.scaleHomeomorphInv_pos (zero_lt_one.trans_le hsh_ge1)
    have hden_pos : 0 < scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁) :=
      mul_pos (mul_pos (H.scaleHomeomorphInv_pos zero_lt_one) (rpow_pos_of_pos H.C_Ψ_pos _))
        (rpow_pos_of_pos (mul_pos hs_pos (rpow_pos_of_pos (H.h_pos zero_lt_one) κ)) _)
    have hdiv_ge : 2 * (t / s) ≤ r / scaleHomeomorphInv Ψ (s * h s ^ κ) := by
      calc 2 * (t / s)
          ≤ r / (scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁)) := by
            rw [le_div_iff₀ hden_pos]
            dsimp [target] at htarget_le
            rw [rpow_neg (mul_nonneg hs_pos.le (rpow_nonneg (H.h_pos zero_lt_one).le κ)),
              div_le_iff₀ hr] at htarget_le
            have hsp_pos : 0 < (s * h 1 ^ κ) ^ (1 / β₁) :=
              rpow_pos_of_pos (mul_pos hs_pos (rpow_pos_of_pos (H.h_pos zero_lt_one) κ)) _
            have hmul := mul_le_mul_of_nonneg_right htarget_le hsp_pos.le
            have hsimp :
                s * ((s * h 1 ^ κ) ^ (1 / β₁))⁻¹ * r * (s * h 1 ^ κ) ^ (1 / β₁) = s * r := by
              field_simp [hsp_pos.ne']
            rw [hsimp] at hmul
            calc 2 * (t / s) *
                  (scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) * (s * h 1 ^ κ) ^ (1 / β₁))
                = (2 * t * scaleHomeomorphInv Ψ 1 * C_Ψ ^ (1 / β₁) *
                    (s * h 1 ^ κ) ^ (1 / β₁)) / s := by
                  ring
              _ ≤ (s * r) / s := div_le_div_of_nonneg_right hmul hs_pos.le
              _ = r := mul_div_cancel_left₀ r hs_pos.ne'
        _ ≤ r / scaleHomeomorphInv Ψ (s * h s ^ κ) :=
            div_le_div_of_nonneg_left hr.le hΨ_pos hΨ_le
    linarith [div_pos ht hs_pos]
  exact hpos_val.trans_le
    (le_csSup (H.bddAbove_perturbedSubGaussianRate hκ hr.le ht) ⟨s, hs_pos, rfl⟩)

/-- Spatial scaling upper bound for the unperturbed rate functional `Φ_0`:
`Φ_0(r, t) ≤ C_Ψ^{1 / (β₁ - 1)} (r / r')^{β₁ / (β₁ - 1)} Φ_0(r', t)` for `0 < r' ≤ r` and
`t > 0`. -/
theorem IsDiffusionScaleTriple.perturbedSubGaussianRate_zero_ratio_upper {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h)
    {r' r t : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (ht : 0 < t) :
    perturbedSubGaussianRate Ψ h 0 r t ≤
      C_Ψ ^ (1 / (β₁ - 1)) * (r / r') ^ (β₁ / (β₁ - 1)) *
        perturbedSubGaussianRate Ψ h 0 r' t := by
  have hr : 0 < r := hr'.trans_le hrr
  have hβ₁ : 1 < β₁ := H.one_lt_β₁
  have hβ₁_0 : 0 < β₁ := zero_lt_one.trans hβ₁
  have hβ₁_sub : 0 < β₁ - 1 := sub_pos.mpr hβ₁
  set K := C_Ψ ^ (1 / (β₁ - 1)) * (r / r') ^ (β₁ / (β₁ - 1))
  have hK_ge1 : 1 ≤ K := by
    have h1 : 1 ≤ C_Ψ ^ (1 / (β₁ - 1)) := one_le_rpow H.one_le_C_Ψ (by positivity)
    have h2 : 1 ≤ (r / r') ^ (β₁ / (β₁ - 1)) :=
      one_le_rpow ((one_le_div hr').mpr hrr) (by positivity)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C_Ψ ^ (1 / (β₁ - 1)) * (r / r') ^ (β₁ / (β₁ - 1)) := mul_le_mul h1 h2 zero_le_one
          (rpow_nonneg H.C_Ψ_pos.le _)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  rw [perturbedSubGaussianRate_def Ψ h 0 r t]
  apply csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _)
  rintro _ ⟨u, hu, rfl⟩
  have hu_pos : 0 < u := hu
  dsimp only
  rw [rpow_zero, mul_one]
  set u' := K * u
  have hu'_ge : u ≤ u' := le_mul_of_one_le_left hu_pos.le hK_ge1
  have hu'_pos : 0 < u' := hu_pos.trans_le hu'_ge
  have hup := H.scaleHomeomorphInv_ratio_upper hu_pos hu'_ge
  have hu'_div : u' / u = K := mul_div_cancel_right₀ K hu_pos.ne'
  rw [hu'_div] at hup
  have hΨ_le : scaleHomeomorphInv Ψ u' ≤ K * (r' / r) * scaleHomeomorphInv Ψ u := by
    have hΨu_pos := H.scaleHomeomorphInv_pos hu_pos
    have hK_pow : C_Ψ ^ (1 / β₁) * K ^ (1 / β₁) = K * (r' / r) := by
      dsimp [K]
      rw [mul_rpow (rpow_nonneg H.C_Ψ_pos.le _) (rpow_nonneg (div_nonneg hr.le hr'.le) _),
        ← rpow_mul H.C_Ψ_pos.le, ← rpow_mul (div_nonneg hr.le hr'.le)]
      have hc_exp : 1 / β₁ + 1 / (β₁ - 1) * (1 / β₁) = 1 / (β₁ - 1) := by
        field_simp [hβ₁_0.ne', hβ₁_sub.ne']; ring
      have hr_exp : β₁ / (β₁ - 1) * (1 / β₁) = 1 / (β₁ - 1) := by
        field_simp [hβ₁_0.ne', hβ₁_sub.ne']
      rw [← mul_assoc, ← rpow_add H.C_Ψ_pos, hc_exp, hr_exp]
      have hrr_pow : (r / r') ^ (1 / (β₁ - 1)) = (r / r') ^ (β₁ / (β₁ - 1)) * (r' / r) := by
        have hpos_div : 0 < r / r' := div_pos hr hr'
        have hexp_diff : β₁ / (β₁ - 1) = 1 / (β₁ - 1) + 1 := by
          field_simp [hβ₁_sub.ne']; ring
        rw [hexp_diff, rpow_add hpos_div, rpow_one]
        field_simp [hr.ne', hr'.ne']
      rw [hrr_pow]
      ring
    have h1 := (div_le_iff₀ hΨu_pos).mp hup
    linarith [mul_comm (K * (r' / r)) (scaleHomeomorphInv Ψ u),
      congrArg (· * scaleHomeomorphInv Ψ u) hK_pow]
  have hval_le : r / scaleHomeomorphInv Ψ u - t / u ≤
      K * (r' / scaleHomeomorphInv Ψ (u' * h u' ^ (0 : ℝ)) - t / u') := by
    rw [rpow_zero, mul_one]
    have hΨu'_pos := H.scaleHomeomorphInv_pos hu'_pos
    have hΨu_pos := H.scaleHomeomorphInv_pos hu_pos
    have hdiv_ge : r / scaleHomeomorphInv Ψ u ≤ K * (r' / scaleHomeomorphInv Ψ u') := by
      have h1 : r' / (K * (r' / r) * scaleHomeomorphInv Ψ u) ≤ r' / scaleHomeomorphInv Ψ u' :=
        div_le_div_of_nonneg_left hr'.le hΨu'_pos hΨ_le
      have h2 : K * (r' / (K * (r' / r) * scaleHomeomorphInv Ψ u)) =
          r / scaleHomeomorphInv Ψ u := by
        field_simp [hK_pos.ne', hr.ne', hr'.ne', hΨu_pos.ne']
      linarith [mul_le_mul_of_nonneg_left h1 hK_pos.le]
    have ht_eq : K * (t / u') = t / u := by
      dsimp [u']
      field_simp [hK_pos.ne', hu_pos.ne']
    linarith
  refine hval_le.trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
  exact le_csSup (H.bddAbove_perturbedSubGaussianRate le_rfl hr'.le ht) ⟨u', hu'_pos, rfl⟩

/-- General comparison bound between `Φ_κ(r, t)` and `Φ_0(r, t)` for any `IsDiffusionScaleTriple`:
for every `κ ≥ 0`, there exists a constant `c > 0` (independent of `r, t`) such that
`c Φ_0(r, t) h((t / r)^{β₁ / (β₁ - 1)})^{-κ / (β₁ - 1)} ≤ Φ_κ(r, t)` for all `r > 0` and `t > 0`. -/
theorem IsDiffusionScaleTriple.le_perturbedSubGaussianRate {v Ψ h : ℝ → ℝ}
    {C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h : ℝ}
    (H : IsDiffusionScaleTriple v Ψ h C_v α₁ α₂ C_Ψ β₁ β₂ C_h ε_h) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c > 0, ∀ ⦃r t : ℝ⦄, 0 < r → 0 < t →
      c * perturbedSubGaussianRate Ψ h 0 r t *
          h ((t / r) ^ (β₁ / (β₁ - 1))) ^ (-κ / (β₁ - 1)) ≤
        perturbedSubGaussianRate Ψ h κ r t := by
  have hβ₁ : 1 < β₁ := H.one_lt_β₁
  have hβ₁_0 : 0 < β₁ := zero_lt_one.trans hβ₁
  have hβ₁_sub : 0 < β₁ - 1 := sub_pos.mpr hβ₁
  have hCΨ_pos : 0 < C_Ψ := H.C_Ψ_pos
  have hΨ1_pos : 0 < scaleHomeomorphInv Ψ 1 := H.scaleHomeomorphInv_pos zero_lt_one
  set κ' := κ / (β₁ - 1)
  have hκ'_nn : 0 ≤ κ' := div_nonneg hκ hβ₁_sub.le
  set cΨ' := min ((C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1) ^ (β₁ / (β₁ - 1))) 1
  have hcΨ'_pos : 0 < cΨ' :=
    lt_min (rpow_pos_of_pos (mul_pos (rpow_pos_of_pos hCΨ_pos _) hΨ1_pos) _) zero_lt_one
  have hcΨ'_le1 : cΨ' ≤ 1 := min_le_right _ _
  set M_h := max (C_h * cΨ' ^ (-ε_h)) (h cΨ')
  have hM_h_ge1 : 1 ≤ M_h := (H.one_le_h hcΨ'_pos).trans (le_max_right _ _)
  have hM_h_pos : 0 < M_h := zero_lt_one.trans_le hM_h_ge1
  set c := (2 * C_Ψ ^ (2 / (β₁ - 1)))⁻¹ * M_h ^ (-κ')
  have hc_pos : 0 < c :=
    mul_pos (inv_pos.mpr (mul_pos zero_lt_two (rpow_pos_of_pos hCΨ_pos _)))
      (rpow_pos_of_pos hM_h_pos _)
  refine ⟨c, hc_pos, ?_⟩
  intro r t hr ht
  set r' := C_Ψ ^ (-(1 / β₁)) * r
  have hr'_pos : 0 < r' := mul_pos (rpow_pos_of_pos hCΨ_pos _) hr
  have hr'_le_r : r' ≤ r := by
    have : C_Ψ ^ (-(1 / β₁)) ≤ 1 := by
      rw [rpow_neg hCΨ_pos.le]
      exact inv_le_one_of_one_le₀ (one_le_rpow H.one_le_C_Ψ (by positivity))
    calc C_Ψ ^ (-(1 / β₁)) * r ≤ 1 * r := mul_le_mul_of_nonneg_right this hr.le
      _ = r := one_mul r
  -- Step 1: Pick u > 0 almost attaining Φ_0(r', t) > 0:
  have hΦ0_r'_pos : 0 < perturbedSubGaussianRate Ψ h 0 r' t :=
    H.perturbedSubGaussianRate_pos le_rfl hr'_pos ht
  obtain ⟨y, ⟨u, hu_pos, rfl⟩, hy_gt⟩ :=
    exists_lt_of_lt_csSup ((nonempty_Ioi (a := (0 : ℝ))).image _)
      (half_lt_self hΦ0_r'_pos : perturbedSubGaussianRate Ψ h 0 r' t / 2 <
        perturbedSubGaussianRate Ψ h 0 r' t)
  dsimp only at hy_gt
  rw [rpow_zero, mul_one] at hy_gt
  -- Step 2: Surjectivity of s ↦ s * h(s)^{-κ'} onto (0, ∞) via IVT:
  have hu_pos' : 0 < u := hu_pos
  have hs_exists : ∃ s > 0, s * h s ^ (-κ') = u := by
    set a := u / 2
    have ha_pos : 0 < a := half_pos hu_pos'
    set b := max 1 (u * (h 1) ^ κ')
    have hb_ge1 : 1 ≤ b := le_max_left _ _
    have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge1
    have hab : a ≤ b := by
      have hh1_ge : 1 ≤ (h 1) ^ κ' := one_le_rpow (H.one_le_h zero_lt_one) hκ'_nn
      have hu_le : u ≤ b := (le_mul_of_one_le_right hu_pos'.le hh1_ge).trans (le_max_right _ _)
      exact (half_lt_self hu_pos').le.trans hu_le
    have hfa_le : a * h a ^ (-κ') ≤ u := by
      have hha_le1 : h a ^ (-κ') ≤ 1 := by
        rw [rpow_neg (H.h_pos ha_pos).le]
        exact inv_le_one_of_one_le₀ (one_le_rpow (H.one_le_h ha_pos) hκ'_nn)
      calc a * h a ^ (-κ') ≤ a * 1 := mul_le_mul_of_nonneg_left hha_le1 ha_pos.le
        _ = u / 2 := mul_one a
        _ ≤ u := (half_lt_self hu_pos').le
    have hfb_ge : u ≤ b * h b ^ (-κ') := by
      have hhb_le : h b ≤ h 1 := H.h_antitoneOn zero_lt_one hb_pos hb_ge1
      have hpow_ge : (h 1) ^ (-κ') ≤ (h b) ^ (-κ') := by
        rw [rpow_neg (H.h_pos zero_lt_one).le, rpow_neg (H.h_pos hb_pos).le]
        exact inv_anti₀ (rpow_pos_of_pos (H.h_pos hb_pos) _)
          (rpow_le_rpow (H.h_pos hb_pos).le hhb_le hκ'_nn)
      have hb_ge_u : u * (h 1) ^ κ' ≤ b := le_max_right _ _
      calc u = u * (h 1) ^ κ' * (h 1) ^ (-κ') := by
            rw [mul_assoc, ← rpow_add (H.h_pos zero_lt_one), add_neg_cancel, rpow_zero, mul_one]
        _ ≤ b * (h b) ^ (-κ') := mul_le_mul hb_ge_u hpow_ge
            (rpow_nonneg (H.h_pos zero_lt_one).le _) hb_pos.le
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha_pos.trans_le hx.1
    have hcont_g : ContinuousOn (fun s : ℝ ↦ s * h s ^ (-κ')) (Icc a b) :=
      continuousOn_id.mul
        ((H.h_continuousOn.mono hsub).rpow_const fun x hx ↦
          Or.inl (H.h_pos (hsub hx)).ne')
    obtain ⟨s, hsIcc, hsu⟩ := intermediate_value_Icc hab hcont_g ⟨hfa_le, hfb_ge⟩
    exact ⟨s, ha_pos.trans_le hsIcc.1, hsu⟩
  obtain ⟨s, hs_pos, hsu⟩ := hs_exists
  -- Step 3: Relate r' * h(s)^{-κ'} / Ψ⁻¹(u) - t / s to Φ_κ(r, t):
  have hhs_ge1 : 1 ≤ h s := H.one_le_h hs_pos
  have hhs_pos : 0 < h s := zero_lt_one.trans_le hhs_ge1
  have hu_le_sh : u ≤ s * h s ^ κ := by
    rw [← hsu]
    refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
    exact rpow_le_rpow_of_exponent_le hhs_ge1 (by linarith)
  have hinv_up := H.scaleHomeomorphInv_ratio_upper hu_pos hu_le_sh
  have hterm_le : r' * h s ^ (-κ') / scaleHomeomorphInv Ψ u ≤
      r / scaleHomeomorphInv Ψ (s * h s ^ κ) := by
    have hdiv_arg : s * h s ^ κ / u = h s ^ (κ + κ') := by
      rw [← hsu, mul_div_mul_left _ _ hs_pos.ne', div_eq_mul_inv,
        ← rpow_neg hhs_pos.le, neg_neg, ← rpow_add hhs_pos]
    have hexp_sum : (κ + κ') * (1 / β₁) = κ' := by
      dsimp [κ']
      field_simp [hβ₁_0.ne', hβ₁_sub.ne']
      ring
    rw [hdiv_arg, ← rpow_mul hhs_pos.le, hexp_sum] at hinv_up
    have hΨu_pos := H.scaleHomeomorphInv_pos hu_pos
    have hΨsh_pos := H.scaleHomeomorphInv_pos (hu_pos.trans_le hu_le_sh)
    have h1 : scaleHomeomorphInv Ψ (s * h s ^ κ) ≤
        C_Ψ ^ (1 / β₁) * h s ^ κ' * scaleHomeomorphInv Ψ u :=
      (div_le_iff₀ hΨu_pos).mp hinv_up
    have hrr' : C_Ψ ^ (1 / β₁) * r' = r := by
      dsimp [r']
      rw [← mul_assoc, ← rpow_add hCΨ_pos, add_neg_cancel, rpow_zero, one_mul]
    rw [div_le_div_iff₀ hΨu_pos hΨsh_pos]
    calc r' * h s ^ (-κ') * scaleHomeomorphInv Ψ (s * h s ^ κ)
        ≤ r' * h s ^ (-κ') * (C_Ψ ^ (1 / β₁) * h s ^ κ' * scaleHomeomorphInv Ψ u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C_Ψ ^ (1 / β₁) * r') * (h s ^ (-κ') * h s ^ κ') * scaleHomeomorphInv Ψ u := by ring
      _ = r * scaleHomeomorphInv Ψ u := by
          rw [hrr', ← rpow_add hhs_pos, neg_add_cancel, rpow_zero, mul_one]
  have ht_eq : t / u * h s ^ (-κ') = t / s := by
    rw [← hsu]
    field_simp [hs_pos.ne', (rpow_pos_of_pos hhs_pos (-κ')).ne']
  have hΦk_ge : perturbedSubGaussianRate Ψ h 0 r' t / 2 * h s ^ (-κ') ≤
      perturbedSubGaussianRate Ψ h κ r t := by
    have h1 := mul_lt_mul_of_pos_right hy_gt (rpow_pos_of_pos hhs_pos (-κ'))
    have h2 : (r' / scaleHomeomorphInv Ψ u - t / u) * h s ^ (-κ') ≤
        r / scaleHomeomorphInv Ψ (s * h s ^ κ) - t / s := by
      rw [sub_mul, div_mul_eq_mul_div, ht_eq]
      exact sub_le_sub_right hterm_le _
    exact (h1.le.trans h2).trans
      (le_csSup (H.bddAbove_perturbedSubGaussianRate hκ hr.le ht) ⟨s, hs_pos, rfl⟩)
  -- Step 4: Combine with Φ_0(r, t) ≤ C_Ψ^{2 / (β₁ - 1)} Φ_0(r', t):
  have hΦ0_ratio := H.perturbedSubGaussianRate_zero_ratio_upper hr'_pos hr'_le_r ht
  have hrr'_ratio : C_Ψ ^ (1 / (β₁ - 1)) * (r / r') ^ (β₁ / (β₁ - 1)) = C_Ψ ^ (2 / (β₁ - 1)) := by
    have hdiv : r / r' = C_Ψ ^ (1 / β₁) := by
      dsimp [r']
      rw [rpow_neg hCΨ_pos.le]
      field_simp [hr.ne', (rpow_pos_of_pos hCΨ_pos _).ne']
    rw [hdiv, ← rpow_mul hCΨ_pos.le]
    have hexp : 1 / β₁ * (β₁ / (β₁ - 1)) = 1 / (β₁ - 1) := by
      field_simp [hβ₁_0.ne', hβ₁_sub.ne']
    rw [hexp, ← rpow_add hCΨ_pos]
    congr 1; ring
  rw [hrr'_ratio] at hΦ0_ratio
  -- Step 5: Lower bound s ≥ u > cΨ' * min(t / r', 1)^{β₁ / (β₁ - 1)}:
  have hu_gt : cΨ' * (min (t / r') 1) ^ (β₁ / (β₁ - 1)) < u := by
    by_cases hu1 : 1 < u
    · have hmin_le : (min (t / r') 1) ^ (β₁ / (β₁ - 1)) ≤ 1 :=
        rpow_le_one (le_min (div_nonneg ht.le hr'_pos.le) zero_le_one) (min_le_right _ _)
          (by positivity)
      calc cΨ' * (min (t / r') 1) ^ (β₁ / (β₁ - 1)) ≤ 1 * 1 :=
            mul_le_mul hcΨ'_le1 hmin_le (rpow_nonneg (le_min (div_nonneg ht.le hr'_pos.le)
              zero_le_one) _) zero_le_one
        _ < u := by linarith
    · push Not at hu1
      have hpos_diff : 0 < r' / scaleHomeomorphInv Ψ u - t / u :=
        (half_pos hΦ0_r'_pos).trans hy_gt
      have hΨu_lt : scaleHomeomorphInv Ψ u / u < r' / t := by
        have hΨu_pos := H.scaleHomeomorphInv_pos hu_pos
        have h1 : t / u < r' / scaleHomeomorphInv Ψ u := sub_pos.mp hpos_diff
        rw [div_lt_div_iff₀ hu_pos hΨu_pos] at h1
        rw [div_lt_div_iff₀ hu_pos ht]
        linarith
      have hup_u1 := H.scaleHomeomorphInv_ratio_upper hu_pos hu1
      have hΨu_ge : (cΨ' / u) ^ ((β₁ - 1) / β₁) ≤ scaleHomeomorphInv Ψ u / u := by
        have hΨu_pos := H.scaleHomeomorphInv_pos hu_pos
        have h1 : C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 * u ^ (1 / β₁) ≤
            scaleHomeomorphInv Ψ u := by
          rw [div_le_iff₀ hΨu_pos, div_rpow zero_le_one hu_pos'.le, one_rpow] at hup_u1
          rw [rpow_neg hCΨ_pos.le]
          have hc_pos : 0 < C_Ψ ^ (1 / β₁) := rpow_pos_of_pos hCΨ_pos _
          have hu_pow_pos : 0 < u ^ (1 / β₁) := rpow_pos_of_pos hu_pos' _
          calc (C_Ψ ^ (1 / β₁))⁻¹ * scaleHomeomorphInv Ψ 1 * u ^ (1 / β₁)
              ≤ (C_Ψ ^ (1 / β₁))⁻¹ *
                  (C_Ψ ^ (1 / β₁) * (1 / u ^ (1 / β₁)) * scaleHomeomorphInv Ψ u) *
                    u ^ (1 / β₁) := by
                gcongr
            _ = scaleHomeomorphInv Ψ u := by field_simp [hc_pos.ne', hu_pow_pos.ne']
        have hcΨ'_pow : cΨ' ^ ((β₁ - 1) / β₁) ≤ C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 := by
          have hle : cΨ' ≤ (C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1) ^ (β₁ / (β₁ - 1)) :=
            min_le_left _ _
          have hp := rpow_le_rpow hcΨ'_pos.le hle (by positivity : 0 ≤ (β₁ - 1) / β₁)
          rw [← rpow_mul (by positivity)] at hp
          have hexp : β₁ / (β₁ - 1) * ((β₁ - 1) / β₁) = 1 := by
            field_simp [hβ₁_0.ne', hβ₁_sub.ne']
          rwa [hexp, rpow_one] at hp
        rw [div_rpow hcΨ'_pos.le hu_pos'.le]
        calc cΨ' ^ ((β₁ - 1) / β₁) / u ^ ((β₁ - 1) / β₁)
            ≤ (C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1) / u ^ ((β₁ - 1) / β₁) :=
              div_le_div_of_nonneg_right hcΨ'_pow (rpow_nonneg hu_pos'.le _)
          _ = (C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 * u ^ (1 / β₁)) / u := by
              have hu_split : u = u ^ (1 / β₁) * u ^ ((β₁ - 1) / β₁) := by
                rw [← rpow_add hu_pos']
                have : 1 / β₁ + (β₁ - 1) / β₁ = 1 := by field_simp [hβ₁_0.ne']; ring
                rw [this, rpow_one]
              have hu_ne : u ^ ((β₁ - 1) / β₁) ≠ 0 := (rpow_pos_of_pos hu_pos' _).ne'
              rw [div_eq_div_iff hu_ne hu_pos'.ne']
              calc C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 * u
                  = C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 *
                      (u ^ (1 / β₁) * u ^ ((β₁ - 1) / β₁)) := by rw [← hu_split]
                _ = C_Ψ ^ (-(1 / β₁)) * scaleHomeomorphInv Ψ 1 * u ^ (1 / β₁) *
                      u ^ ((β₁ - 1) / β₁) := by ring
          _ ≤ scaleHomeomorphInv Ψ u / u := div_le_div_of_nonneg_right h1 hu_pos'.le
      have hlt_rt : (cΨ' / u) ^ ((β₁ - 1) / β₁) < r' / t := hΨu_ge.trans_lt hΨu_lt
      have hp := rpow_lt_rpow (rpow_nonneg (div_nonneg hcΨ'_pos.le hu_pos.le) _) hlt_rt
        (div_pos hβ₁_0 hβ₁_sub)
      rw [← rpow_mul (div_nonneg hcΨ'_pos.le hu_pos.le)] at hp
      have hexp : (β₁ - 1) / β₁ * (β₁ / (β₁ - 1)) = 1 := by field_simp [hβ₁_0.ne', hβ₁_sub.ne']
      rw [hexp, rpow_one, div_lt_iff₀ hu_pos] at hp
      have hinv_rt : (r' / t) ^ (β₁ / (β₁ - 1)) * (t / r') ^ (β₁ / (β₁ - 1)) = 1 := by
        rw [← mul_rpow (div_nonneg hr'_pos.le ht.le) (div_nonneg ht.le hr'_pos.le)]
        have : r' / t * (t / r') = 1 := by field_simp [hr'_pos.ne', ht.ne']
        rw [this, one_rpow]
      have hu_gt_tr : cΨ' * (t / r') ^ (β₁ / (β₁ - 1)) < u := by
        have hm := mul_lt_mul_of_pos_right hp (rpow_pos_of_pos (div_pos ht hr'_pos) (β₁ / (β₁ - 1)))
        calc cΨ' * (t / r') ^ (β₁ / (β₁ - 1))
            < (r' / t) ^ (β₁ / (β₁ - 1)) * u * (t / r') ^ (β₁ / (β₁ - 1)) := hm
          _ = u * ((r' / t) ^ (β₁ / (β₁ - 1)) * (t / r') ^ (β₁ / (β₁ - 1))) := by ring
          _ = u := by rw [hinv_rt, mul_one]
      have hmin_le_tr : (min (t / r') 1) ^ (β₁ / (β₁ - 1)) ≤ (t / r') ^ (β₁ / (β₁ - 1)) :=
        rpow_le_rpow (le_min (div_nonneg ht.le hr'_pos.le) zero_le_one) (min_le_left _ _)
          (by positivity)
      exact (mul_le_mul_of_nonneg_left hmin_le_tr hcΨ'_pos.le).trans_lt hu_gt_tr
  have hu_le_s : u ≤ s := by
    rw [← hsu]
    have hpow_le1 : h s ^ (-κ') ≤ 1 := by
      rw [rpow_neg hhs_pos.le]
      exact inv_le_one_of_one_le₀ (one_le_rpow hhs_ge1 hκ'_nn)
    calc s * h s ^ (-κ') ≤ s * 1 := mul_le_mul_of_nonneg_left hpow_le1 hs_pos.le
      _ = s := mul_one s
  have hs_gt : cΨ' * (min (t / r') 1) ^ (β₁ / (β₁ - 1)) < s := hu_gt.trans_le hu_le_s
  -- Step 6: Upper bound h(s) ≤ M_h * h((t / r)^{β₁ / (β₁ - 1)}):
  set u₀ := (t / r) ^ (β₁ / (β₁ - 1))
  have hu₀_pos : 0 < u₀ := rpow_pos_of_pos (div_pos ht hr) _
  have hhu₀_ge1 : 1 ≤ h u₀ := H.one_le_h hu₀_pos
  have hhu₀_pos : 0 < h u₀ := zero_lt_one.trans_le hhu₀_ge1
  have hhs_le_Mh : h s ≤ M_h * h u₀ := by
    by_cases htr' : t ≤ r'
    · have hmin_eq : min (t / r') 1 = t / r' := min_eq_left ((div_le_one hr'_pos).mpr htr')
      rw [hmin_eq] at hs_gt
      have hu₀_le_tr' : u₀ ≤ (t / r') ^ (β₁ / (β₁ - 1)) :=
        rpow_le_rpow (div_nonneg ht.le hr.le)
          (div_le_div_of_nonneg_left ht.le hr'_pos hr'_le_r) (by positivity)
      have hcΨ_u₀_pos : 0 < cΨ' * u₀ := mul_pos hcΨ'_pos hu₀_pos
      have hcΨ_u₀_lt_s : cΨ' * u₀ < s :=
        (mul_le_mul_of_nonneg_left hu₀_le_tr' hcΨ'_pos.le).trans_lt hs_gt
      have hanti1 : h s ≤ h (cΨ' * u₀) := H.h_antitoneOn hcΨ_u₀_pos hs_pos hcΨ_u₀_lt_s.le
      have hcΨ_u₀_le : cΨ' * u₀ ≤ u₀ := mul_le_of_le_one_left hu₀_pos.le hcΨ'_le1
      have hrat := H.h_ratio_upper hcΨ_u₀_pos hcΨ_u₀_le
      have hdiv_c : u₀ / (cΨ' * u₀) = cΨ'⁻¹ := by field_simp [hcΨ'_pos.ne', hu₀_pos.ne']
      rw [hdiv_c, inv_rpow hcΨ'_pos.le, ← rpow_neg hcΨ'_pos.le] at hrat
      have h1 : h (cΨ' * u₀) ≤ C_h * cΨ' ^ (-ε_h) * h u₀ := (div_le_iff₀ hhu₀_pos).mp hrat
      exact hanti1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hhu₀_pos.le))
    · push Not at htr'
      have hmin_eq : min (t / r') 1 = 1 := min_eq_right ((one_le_div hr'_pos).mpr htr'.le)
      rw [hmin_eq, one_rpow, mul_one] at hs_gt
      have hanti2 : h s ≤ h cΨ' := H.h_antitoneOn hcΨ'_pos hs_pos hs_gt.le
      calc h s ≤ h cΨ' := hanti2
        _ ≤ M_h * 1 := by linarith [le_max_right (C_h * cΨ' ^ (-ε_h)) (h cΨ')]
        _ ≤ M_h * h u₀ := mul_le_mul_of_nonneg_left hhu₀_ge1 hM_h_pos.le
  -- Step 7: Raise h(s) ≤ M_h * h(u₀) to -κ' and conclude:
  have hpow_ge : M_h ^ (-κ') * h u₀ ^ (-κ') ≤ h s ^ (-κ') := by
    rw [rpow_neg hM_h_pos.le, rpow_neg hhu₀_pos.le, rpow_neg hhs_pos.le,
      ← mul_inv, ← mul_rpow hM_h_pos.le hhu₀_pos.le]
    exact inv_anti₀ (rpow_pos_of_pos hhs_pos _) (rpow_le_rpow hhs_pos.le hhs_le_Mh hκ'_nn)
  have hexp_eq : h ((t / r) ^ (β₁ / (β₁ - 1))) ^ (-κ / (β₁ - 1)) = h u₀ ^ (-κ') := by
    change h u₀ ^ (-κ / (β₁ - 1)) = h u₀ ^ (-κ')
    dsimp [κ']
    rw [neg_div]
  rw [hexp_eq]
  have hCΨ2_pos : 0 < C_Ψ ^ (2 / (β₁ - 1)) := rpow_pos_of_pos hCΨ_pos _
  have hΦ0_r_nn : 0 ≤ perturbedSubGaussianRate Ψ h 0 r t :=
    (H.perturbedSubGaussianRate_pos le_rfl hr ht).le
  calc c * perturbedSubGaussianRate Ψ h 0 r t * h u₀ ^ (-κ')
      = (2 * C_Ψ ^ (2 / (β₁ - 1)))⁻¹ * perturbedSubGaussianRate Ψ h 0 r t *
          (M_h ^ (-κ') * h u₀ ^ (-κ')) := by
        dsimp [c]; ring
    _ ≤ (2 * C_Ψ ^ (2 / (β₁ - 1)))⁻¹ *
          (C_Ψ ^ (2 / (β₁ - 1)) * perturbedSubGaussianRate Ψ h 0 r' t) * h s ^ (-κ') :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hΦ0_ratio (by positivity))
          hpow_ge
          (mul_nonneg (rpow_nonneg hM_h_pos.le _) (rpow_nonneg hhu₀_pos.le _))
          (by positivity)
    _ = perturbedSubGaussianRate Ψ h 0 r' t / 2 * h s ^ (-κ') := by
        field_simp [hCΨ2_pos.ne']
    _ ≤ perturbedSubGaussianRate Ψ h κ r t := hΦk_ge

end ProbabilityTheory
