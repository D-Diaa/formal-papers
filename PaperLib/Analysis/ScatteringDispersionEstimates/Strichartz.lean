module

public import TauCeti.Analysis.PDE.Schrodinger.Basic

import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import TauCeti.Analysis.PDE.Strichartz.TTStar
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Strichartz Admissible Pairs, Abstract Dispersive `TT*` Bounds, and Schrödinger Estimates

This module develops `σ`-admissible Strichartz exponent pairs, abstract dispersive decay for
families of bounded operators on `L²(X, μ)`, Riesz–Thorin interpolated `L^{r'} → L^r` time-pairing
bounds, retarded and interval-localized `TT*` estimates, and non-endpoint Strichartz estimates for
the free multi-dimensional Schrödinger propagator `S(t) = exp(itΔ)` across all spatial dimensions
`d ≥ 1`.

## Main declarations

* `TauCeti.IsStrichartzAdmissible`: `σ`-admissible Strichartz exponent pairs `(q, r)` satisfying
  `0 < σ`, `2 ≤ q`, `2 ≤ r`, `1 / q + σ / r = σ / 2`, and `(σ, q, r) ≠ (1, 2, ∞)`.
* `TauCeti.diagonalStrichartzExponent`: the diagonal Strichartz exponent `2 + 2 / σ` at which time
  and space integrability coincide.
* `TauCeti.HasDispersiveDecay`: abstract dispersive decay of rate `σ > 0` with `L¹ → L^∞` constant
  `M₀` and `L²` operator norm bound `M₁`.
* `TauCeti.HasDispersiveDecay.eLpNorm_adjoint_le`: Riesz–Thorin interpolated `L^{r'} → L^r` decay
  of the time pairings `U(s) U(t)*` at decay exponent `2 / q`.
* `TauCeti.exists_setLIntegral_enorm_inner_adjoint_le`,
  `TauCeti.exists_enorm_intervalIntegral_adjoint_le`,
  `TauCeti.exists_enorm_intervalIntegral_apply_adjoint_le`: retarded bilinear `TT*`, interval
  dual Strichartz, and uniform-in-time retarded Duhamel estimates.
* `TauCeti.hasDispersiveDecay_schrodingerPropagator`: dispersive decay of rate `d / 2` for the free
  Schrödinger propagator on a nontrivial `d`-dimensional real inner product space.
* `TauCeti.exists_enorm_integral_schrodingerPropagator_neg_le_of_admissible`,
  `TauCeti.exists_enorm_integral_inner_schrodingerPropagator_le_of_admissible`,
  `TauCeti.exists_enorm_intervalIntegral_schrodingerPropagator_neg_le_of_admissible`,
  `TauCeti.exists_enorm_intervalIntegral_schrodingerPropagator_sub_le_of_admissible`:
  multi-dimensional homogeneous, dual, interval-localized, and retarded Duhamel Strichartz
  estimates for the free Schrödinger propagator at every non-endpoint `(d / 2)`-admissible pair.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

/-! ### Admissible Strichartz exponent pairs and abstract dispersive decay -/

/-- An exponent pair `(q, r) ∈ [2, ∞] × [2, ∞]` is **`σ`-admissible** (in the sense of Strichartz
and Keel–Tao) if `0 < σ`, `2 ≤ q`, `2 ≤ r`, the scaling identity `1 / q + σ / r = σ / 2` holds in
`ℝ≥0∞`, and the critical two-dimensional endpoint `(σ, q, r) = (1, 2, ∞)` is excluded. -/
def IsStrichartzAdmissible (σ : ℝ) (q r : ℝ≥0∞) : Prop :=
  0 < σ ∧ 2 ≤ q ∧ 2 ≤ r ∧ q⁻¹ + ENNReal.ofReal σ * r⁻¹ = ENNReal.ofReal (σ / 2) ∧
    ¬ (σ = 1 ∧ q = 2 ∧ r = ∞)

/-- Definitional equality for `IsStrichartzAdmissible`. -/
theorem isStrichartzAdmissible_def (σ : ℝ) (q r : ℝ≥0∞) :
    IsStrichartzAdmissible σ q r =
      (0 < σ ∧ 2 ≤ q ∧ 2 ≤ r ∧ q⁻¹ + ENNReal.ofReal σ * r⁻¹ = ENNReal.ofReal (σ / 2) ∧
        ¬ (σ = 1 ∧ q = 2 ∧ r = ∞)) :=
  rfl

/-- Unfolding characterization of `IsStrichartzAdmissible`. -/
@[simp, grind =]
theorem isStrichartzAdmissible_iff {σ : ℝ} {q r : ℝ≥0∞} :
    IsStrichartzAdmissible σ q r ↔
      0 < σ ∧ 2 ≤ q ∧ 2 ≤ r ∧ q⁻¹ + ENNReal.ofReal σ * r⁻¹ = ENNReal.ofReal (σ / 2) ∧
        ¬ (σ = 1 ∧ q = 2 ∧ r = ∞) :=
  Iff.rfl

/-- A `σ`-admissible Strichartz pair has positive dispersive decay rate `0 < σ`. -/
theorem IsStrichartzAdmissible.sigma_pos {σ : ℝ} {q r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ q r) : 0 < σ :=
  h.1

/-- A `σ`-admissible Strichartz pair satisfies `2 ≤ q`. -/
theorem IsStrichartzAdmissible.two_le_time {σ : ℝ} {q r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ q r) : 2 ≤ q :=
  h.2.1

/-- A `σ`-admissible Strichartz pair satisfies `2 ≤ r`. -/
theorem IsStrichartzAdmissible.two_le_space {σ : ℝ} {q r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ q r) : 2 ≤ r :=
  h.2.2.1

/-- A `σ`-admissible Strichartz pair satisfies
`q⁻¹ + ENNReal.ofReal σ * r⁻¹ = ENNReal.ofReal (σ / 2)`. -/
theorem IsStrichartzAdmissible.inv_eq {σ : ℝ} {q r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ q r) :
    q⁻¹ + ENNReal.ofReal σ * r⁻¹ = ENNReal.ofReal (σ / 2) :=
  h.2.2.2.1

/-- A `σ`-admissible Strichartz pair avoids the forbidden endpoint `(σ, q, r) = (1, 2, ∞)`. -/
theorem IsStrichartzAdmissible.ne_endpoint_one_two_top {σ : ℝ} {q r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ q r) : ¬ (σ = 1 ∧ q = 2 ∧ r = ∞) :=
  h.2.2.2.2

/-- A family of bounded operators `U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` on `L²(X, μ)` **has dispersive
decay of rate `σ`** with dispersive constant `M₀` and energy bound `M₁` if `0 < σ`, `‖U t‖ ≤ M₁`
for all `t ∈ ℝ`, and the time pairings satisfy
`‖U s ((U t)† g)‖_{L^∞(μ)} ≤ M₀ * ‖s - t‖ₑ ^ (-σ) * ‖g‖_{L¹(μ)}` for all `s ≠ t` and all
integrable `g ∈ L²(X, μ)`. -/
def HasDispersiveDecay {X : Type*} [MeasurableSpace X] (μ : Measure X) (σ : ℝ) (M₀ M₁ : ℝ≥0)
    (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  0 < σ ∧ (∀ t, ‖U t‖ ≤ M₁) ∧ ∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ, Integrable g μ →
    eLpNorm (U s (((U t)†) g)) ∞ μ ≤ M₀ * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ

/-- Definitional equality for `HasDispersiveDecay`. -/
theorem hasDispersiveDecay_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (σ : ℝ)
    (M₀ M₁ : ℝ≥0) (U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    HasDispersiveDecay μ σ M₀ M₁ U =
      (0 < σ ∧ (∀ t, ‖U t‖ ≤ M₁) ∧ ∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ, Integrable g μ →
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ M₀ * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) :=
  rfl

/-- Unfolding characterization of `HasDispersiveDecay`. -/
@[simp, grind =]
theorem hasDispersiveDecay_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}
    {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} :
    HasDispersiveDecay μ σ M₀ M₁ U ↔
      0 < σ ∧ (∀ t, ‖U t‖ ≤ M₁) ∧ ∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ, Integrable g μ →
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ M₀ * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ :=
  Iff.rfl

/-- A family with dispersive decay has positive decay exponent `0 < σ`. -/
theorem HasDispersiveDecay.sigma_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}
    {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (h : HasDispersiveDecay μ σ M₀ M₁ U) :
    0 < σ :=
  h.1

/-- Uniform `L²` operator-norm bound `‖U t‖ ≤ M₁` for a family with dispersive decay. -/
theorem HasDispersiveDecay.norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}
    {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (h : HasDispersiveDecay μ σ M₀ M₁ U)
    (t : ℝ) : ‖U t‖ ≤ M₁ :=
  h.2.1 t

/-- Pointwise-in-time `L¹ → L^∞` pairing decay for a family with dispersive decay. -/
theorem HasDispersiveDecay.eLpNorm_top_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}
    {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (h : HasDispersiveDecay μ σ M₀ M₁ U)
    {s t : ℝ} (hst : s ≠ t) (g : Lp ℂ 2 μ) (hg : Integrable g μ) :
    eLpNorm (U s (((U t)†) g)) ∞ μ ≤ M₀ * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ :=
  h.2.2 s t hst g hg

/-! ### Properties, scaling, diagonal exponents, and witnesses of admissible pairs -/

/-- At infinite time integrability `q = ∞`, a pair `(∞, r)` is `σ`-admissible if and only if
`0 < σ` and `r = 2` (the energy-conservation endpoint). -/
@[simp high]
theorem isStrichartzAdmissible_top_left_iff {σ : ℝ} {r : ℝ≥0∞} :
    IsStrichartzAdmissible σ ∞ r ↔ 0 < σ ∧ r = 2 := by
  rw [isStrichartzAdmissible_iff]
  constructor
  · rintro ⟨hσ, -, -, hinv, -⟩
    refine ⟨hσ, ?_⟩
    rw [ENNReal.inv_top, zero_add] at hinv
    have hdiv : ENNReal.ofReal (σ / 2) = ENNReal.ofReal σ * (2 : ℝ≥0∞)⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [hdiv] at hinv
    have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.2 hσ).ne'
    have hr_inv : r⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      calc r⁻¹ = (ENNReal.ofReal σ)⁻¹ * (ENNReal.ofReal σ * r⁻¹) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hσ0 ENNReal.ofReal_ne_top, one_mul]
        _ = (ENNReal.ofReal σ)⁻¹ * (ENNReal.ofReal σ * (2 : ℝ≥0∞)⁻¹) := by rw [hinv]
        _ = (2 : ℝ≥0∞)⁻¹ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hσ0 ENNReal.ofReal_ne_top, one_mul]
    exact inv_inj.1 hr_inv
  · rintro ⟨hσ, rfl⟩
    refine ⟨hσ, le_top, le_rfl, ?_, by simp⟩
    rw [ENNReal.inv_top, zero_add, div_eq_mul_inv, ENNReal.ofReal_mul hσ.le,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The energy pair `(∞, 2)` is `σ`-admissible for every `σ > 0`. -/
theorem isStrichartzAdmissible_top_two {σ : ℝ} (hσ : 0 < σ) :
    IsStrichartzAdmissible σ ∞ 2 :=
  isStrichartzAdmissible_top_left_iff.2 ⟨hσ, rfl⟩

/-- Characterization of `IsStrichartzAdmissible` for finite exponents `q, r : ℝ≥0` in terms of real
arithmetic `1 / q + σ / r = σ / 2`. -/
theorem isStrichartzAdmissible_coe_iff {σ : ℝ} {q r : ℝ≥0} :
    IsStrichartzAdmissible σ (q : ℝ≥0∞) (r : ℝ≥0∞) ↔
      0 < σ ∧ 2 ≤ q ∧ 2 ≤ r ∧ (q : ℝ)⁻¹ + σ / (r : ℝ) = σ / 2 := by
  rw [isStrichartzAdmissible_iff]
  constructor
  · rintro ⟨hσ, hq, hr, hinv, -⟩
    have hq2 : (2 : ℝ≥0) ≤ q := by exact_mod_cast hq
    have hr2 : (2 : ℝ≥0) ≤ r := by exact_mod_cast hr
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le hq2).ne'
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le hr2).ne'
    refine ⟨hσ, hq2, hr2, ?_⟩
    have htoReal := congrArg ENNReal.toReal hinv
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hr0)),
      ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hσ.le, ENNReal.toReal_inv, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by positivity), ← div_eq_mul_inv] at htoReal
    exact htoReal
  · rintro ⟨hσ, hq2, hr2, hrel⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_two.trans_le hq2
    have hr0 : (0 : ℝ) < r := by exact_mod_cast zero_lt_two.trans_le hr2
    refine ⟨hσ, by exact_mod_cast hq2, by exact_mod_cast hr2, ?_, by simp⟩
    rw [← hrel, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_coe_nnreal,
      div_eq_mul_inv, ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_inv_of_pos hr0,
      ENNReal.ofReal_coe_nnreal]

/-- **Riesz–Thorin / `TT*` scaling identity**: for every `σ`-admissible pair `(q, r)` with finite
time exponent `q : ℝ≥0`, the `TT*` time-decay exponent `2 / q` equals the Riesz–Thorin interpolated
dispersive exponent `σ * (1 - 2 / r)`. -/
theorem IsStrichartzAdmissible.two_div_eq {σ : ℝ} {q : ℝ≥0} {r : ℝ≥0∞}
    (h : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    (2 : ℝ) / (q : ℝ) = σ * (1 - 2 * (r⁻¹).toReal) := by
  have hσ := h.sigma_pos
  have hq0 : (q : ℝ≥0∞) ≠ 0 := (zero_lt_two.trans_le h.two_le_time).ne'
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le h.two_le_space).ne'
  have htoReal := congrArg ENNReal.toReal h.inv_eq
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hr0)),
    ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hσ.le, ENNReal.toReal_ofReal (by positivity)] at htoReal
  rw [div_eq_mul_inv]
  linarith

/-- The **diagonal Strichartz exponent** `2 + 2 / σ` (as a nonnegative real) associated with
dispersive decay rate `σ > 0`, where time and space integrability coincide (`q = r`). -/
noncomputable def diagonalStrichartzExponent (σ : ℝ) : ℝ≥0 :=
  (2 + 2 / σ).toNNReal

/-- Definitional equality for `diagonalStrichartzExponent`. -/
theorem diagonalStrichartzExponent_def (σ : ℝ) :
    diagonalStrichartzExponent σ = (2 + 2 / σ).toNNReal :=
  rfl

/-- Real coercion of `diagonalStrichartzExponent σ` when `0 < σ`. -/
@[simp]
theorem coe_diagonalStrichartzExponent {σ : ℝ} (hσ : 0 < σ) :
    (diagonalStrichartzExponent σ : ℝ) = 2 + 2 / σ :=
  Real.coe_toNNReal _ (by positivity)

/-- For every `σ > 0`, the diagonal Strichartz exponent is strictly greater than `2`, hence always
lies in the non-endpoint regime. -/
theorem two_lt_diagonalStrichartzExponent {σ : ℝ} (hσ : 0 < σ) :
    (2 : ℝ≥0) < diagonalStrichartzExponent σ := by
  rw [← NNReal.coe_lt_coe, coe_diagonalStrichartzExponent hσ, NNReal.coe_ofNat]
  linarith [div_pos two_pos hσ]

/-- For every `σ > 0`, the equal-exponent pair `(2 + 2 / σ, 2 + 2 / σ)` is `σ`-admissible. -/
theorem isStrichartzAdmissible_diagonal {σ : ℝ} (hσ : 0 < σ) :
    IsStrichartzAdmissible σ (diagonalStrichartzExponent σ) (diagonalStrichartzExponent σ) := by
  have hd := (two_lt_diagonalStrichartzExponent hσ).le
  rw [isStrichartzAdmissible_coe_iff]
  refine ⟨hσ, hd, hd, ?_⟩
  rw [coe_diagonalStrichartzExponent hσ]
  have hpos : 0 < 2 + 2 / σ := by positivity
  field_simp
  ring

/-- The one-dimensional Schrödinger `L⁴_t L^∞_x` pair `(4, ∞)` is `(1 / 2)`-admissible. -/
theorem isStrichartzAdmissible_half_four_top :
    IsStrichartzAdmissible (1 / 2) 4 ∞ := by
  rw [isStrichartzAdmissible_iff]
  refine ⟨by norm_num, by norm_num, le_top, ?_, by simp⟩
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.inv_top, mul_zero, add_zero, h4]
  congr 1
  norm_num

/-- The two-dimensional diagonal Schrödinger `L⁴_{t,x}` pair `(4, 4)` is `1`-admissible. -/
theorem isStrichartzAdmissible_one_four_four :
    IsStrichartzAdmissible 1 4 4 := by
  simpa using (isStrichartzAdmissible_coe_iff (σ := 1) (q := 4) (r := 4)).2
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The three-dimensional Keel–Tao endpoint pair `(2, 6)` is `(3 / 2)`-admissible. -/
theorem isStrichartzAdmissible_three_halves_two_six :
    IsStrichartzAdmissible (3 / 2) 2 6 := by
  simpa using (isStrichartzAdmissible_coe_iff (σ := 3 / 2) (q := 2) (r := 6)).2
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The critical two-dimensional endpoint `(2, ∞)` is **not** `1`-admissible. -/
theorem not_isStrichartzAdmissible_one_two_top :
    ¬ IsStrichartzAdmissible 1 2 ∞ := by
  simp [isStrichartzAdmissible_iff]

/-- The pair `(2, 2)` fails the scaling law for `σ = 1 / 2` and hence is not
`(1 / 2)`-admissible. -/
theorem not_isStrichartzAdmissible_half_two_two :
    ¬ IsStrichartzAdmissible (1 / 2) 2 2 := by
  intro h
  have h' : IsStrichartzAdmissible (1 / 2) ((2 : ℝ≥0) : ℝ≥0∞) ((2 : ℝ≥0) : ℝ≥0∞) := by
    simpa using h
  have hrel := (isStrichartzAdmissible_coe_iff.1 h').2.2.2
  norm_num at hrel

/-! ### Abstract dispersive-to-Strichartz and retarded `TT*` estimates -/

section AbstractDispersive

/-- If a continuous linear operator on `L²(X, μ)` maps every integrable `L²` function to `0` in
`L^∞`, then it vanishes identically on `L²(X, μ)` by density of finite-measure simple functions. -/
private theorem clm_eq_zero_of_eLpNorm_top_le_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (h₀ : ∀ g : Lp ℂ 2 μ, Integrable g μ → eLpNorm (T g) ∞ μ ≤ 0) :
    T = 0 := by
  have hsf : ∀ f : Lp.simpleFunc ℂ 2 μ, T f = 0 := by
    refine Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top ?_ ?_
    · intro c s hs hμs
      have hint : Integrable (indicatorConstLp 2 hs hμs.ne c) μ := by
        rw [integrable_congr (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c))]
        exact (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne (by simp))
      have hT0 : eLpNorm (T (indicatorConstLp 2 hs hμs.ne c)) ∞ μ = 0 :=
        nonpos_iff_eq_zero.1 (h₀ _ hint)
      exact Lp.ext (((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hT0).trans
        (Lp.coeFn_zero ℂ 2 μ).symm)
    · intro f g hf hg _ hTf hTg
      change T (f.toLp hf + g.toLp hg) = 0
      rw [map_add, hTf, hTg, add_zero]
  ext1 f
  have hclosed : IsClosed {g : Lp ℂ 2 μ | T g = 0} :=
    isClosed_eq T.continuous continuous_const
  have hsub : (Lp.simpleFunc ℂ 2 μ : Set (Lp ℂ 2 μ)) ⊆ {g | T g = 0} :=
    fun g hg ↦ hsf ⟨g, hg⟩
  exact hclosed.closure_subset_iff.2 hsub
    ((Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top) f)

/-- **Interpolated `L^{r'} → L^r` time-pairing bound.** If `U` has dispersive decay of rate `σ`
with constants `(M₀, M₁)` and `(q, r)` is `σ`-admissible with `q < ∞` and `r'` Hölder conjugate to
`r`, then for all `s ≠ t` and all `g ∈ L²(X, μ)`,
`‖U s ((U t)† g)‖_r ≤ M₀ ^ (1 - 2 / r) * M₁ ^ (4 / r) * |s - t| ^ (-2 / q) * ‖g‖_{r'}`. -/
theorem HasDispersiveDecay.eLpNorm_adjoint_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U) {q : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) {s t : ℝ} (hst : s ≠ t) (g : Lp ℂ 2 μ) :
    eLpNorm (U s (((U t)†) g)) r μ ≤
      ((M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal) : ℝ≥0) : ℝ≥0∞) *
        ‖s - t‖ₑ ^ (-(2 / (q : ℝ))) * eLpNorm g r' μ := by
  set T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (U s).comp ((U t)†)
  have hT_norm : ‖T‖ ≤ (M₁ ^ 2 : ℝ≥0) := by
    calc ‖(U s).comp ((U t)†)‖ ≤ ‖U s‖ * ‖(U t)†‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖U s‖ * ‖U t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (M₁ : ℝ) * M₁ := mul_le_mul (hU.norm_le s) (hU.norm_le t) (norm_nonneg _) M₁.coe_nonneg
      _ = ((M₁ ^ 2 : ℝ≥0) : ℝ) := by push_cast; ring
  have hst0 : ‖s - t‖₊ ≠ 0 := nnNorm_ne_zero_iff.2 (sub_ne_zero.2 hst)
  set N₀ : ℝ≥0 := M₀ * ‖s - t‖₊ ^ (-σ)
  have hN₀ : (N₀ : ℝ≥0∞) = M₀ * ‖s - t‖ₑ ^ (-σ) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hst0, eNorm_eq_nnNorm]
  have hT_top : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (T f) ∞ μ ≤ N₀ * eLpNorm f 1 μ := by
    intro f hf
    rw [hN₀]
    exact hU.eLpNorm_top_le hst f hf
  by_cases hg : MemLp g r' μ
  · refine (T.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm hT_top hT_norm hadm.two_le_space g
      hg).trans_eq ?_
    have hexp : (-σ) * (1 - 2 * (r⁻¹).toReal) = -(2 / (q : ℝ)) := by
      rw [hadm.two_div_eq]
      ring
    have hconst : N₀ ^ (1 - 2 * (r⁻¹).toReal) * (M₁ ^ 2) ^ (2 * (r⁻¹).toReal) =
        (M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal)) *
          ‖s - t‖₊ ^ (-(2 / (q : ℝ))) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, hexp, ← NNReal.rpow_natCast M₁ 2,
        ← NNReal.rpow_mul]
      ring_nf
    rw [hconst, ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hst0, eNorm_eq_nnNorm]
  · rcases eq_or_ne M₀ 0 with rfl | hM₀
    · have hzero : T = 0 := clm_eq_zero_of_eLpNorm_top_le_zero T fun f hf ↦ by
        simpa [N₀] using hT_top f hf
      have hTg : U s (((U t)†) g) = 0 := DFunLike.congr_fun hzero g
      rw [hTg, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      exact zero_le
    rcases eq_or_ne M₁ 0 with rfl | hM₁
    · have hzero : T = 0 := norm_le_zero_iff.1 (by simpa using hT_norm)
      have hTg : U s (((U t)†) g) = 0 := DFunLike.congr_fun hzero g
      rw [hTg, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      exact zero_le
    have hg_top : eLpNorm g r' μ = ∞ := by
      by_contra hne
      exact hg (lt_top_iff_ne_top.2 hne)
    have hM_pos : 0 < M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal) :=
      mul_pos (NNReal.rpow_pos (pos_iff_ne_zero.2 hM₀))
        (NNReal.rpow_pos (pos_iff_ne_zero.2 hM₁))
    have hker_ne : ‖s - t‖ₑ ^ (-(2 / (q : ℝ))) ≠ 0 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_rpow_of_ne_zero hst0]
      exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos (pos_iff_ne_zero.2 hst0)).ne'
    have hprod_ne :
        ((M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal) : ℝ≥0) : ℝ≥0∞) *
          ‖s - t‖ₑ ^ (-(2 / (q : ℝ))) ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.2 hM_pos.ne') hker_ne
    rw [hg_top, ENNReal.mul_top hprod_ne]
    exact le_top

end AbstractDispersive

section RetardedTTStar

variable {𝕜 X E H : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {r r' : ℝ≥0∞} [r'.HolderConjugate r]

/-- **Retarded bilinear `TT*` estimate** over an arbitrary time region `Ω ⊆ ℝ × ℝ`. Let
`2 < q < ∞` with Hölder conjugate `p`. For any family `U(t) : H → L²(X, μ)` satisfying the
`L^{r'} → L^r` pairing decay `‖U(s) U(t)* g‖_r ≤ A |s - t| ^ (-2 / q) ‖g‖_{r'}` (`s ≠ t`), the
restricted double integral over `(s, t) ∈ Ω` satisfies
`∫⁻ s, ∫⁻ t in {t | (s, t) ∈ Ω}, ‖⟪U(s)* F(s), U(t)* G(t)⟫‖ₑ`
is bounded by `C A ‖F‖_{L^p L^{r'}} ‖G‖_{L^p L^{r'}}`,
with `C` independent of `U`, `A`, `Ω`, `F`, and `G`. -/
theorem exists_setLIntegral_enorm_inner_adjoint_le {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → H →L[𝕜] Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ (Ω : Set (ℝ × ℝ)) (F G : ℝ → Lp E 2 μ), AEStronglyMeasurable F → AEStronglyMeasurable G →
        ∫⁻ s, ∫⁻ t in {t | (s, t) ∈ Ω}, ‖⟪((U s)†) (F s), ((U t)†) (G t)⟫_𝕜‖ₑ ≤
          C * A * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p *
            eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_lintegral_lintegral_enorm_inner_adjoint_le (𝕜 := 𝕜) (H := H) (E := E)
    (μ := μ) (r := r) (r' := r') hq hpq
  refine ⟨C, fun U A hU Ω F G hF hG ↦ ?_⟩
  exact (lintegral_mono fun s ↦ setLIntegral_le_lintegral _ _).trans (hC U A hU F G hF hG)

/-- **Interval-localized dual homogeneous Strichartz estimate.** Let `2 < q < ∞` with Hölder
conjugate `p` and `[NormedSpace ℝ H]`. For any family `U(t) : H → L²(X, μ)` with pairing decay
`‖U(s) U(t)* g‖_r ≤ A |s - t| ^ (-2 / q) ‖g‖_{r'}` (`s ≠ t`), any `t₁, t₂ ∈ ℝ`, and any almost
everywhere strongly measurable `F : ℝ → L²(X, μ)` with `s ↦ U(s)* F(s)` interval-integrable on
`t₁..t₂`,
`‖∫ s in t₁..t₂, U(s)* F(s)‖ₑ ≤ C A ^ (1 / 2) ‖𝟙_{uIoc t₁ t₂} · ‖F‖_{r'}‖_{L^p}`. -/
theorem exists_enorm_intervalIntegral_adjoint_le [NormedSpace ℝ H] {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → H →L[𝕜] Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ (t₁ t₂ : ℝ) (F : ℝ → Lp E 2 μ), AEStronglyMeasurable F →
        IntervalIntegrable (fun s ↦ ((U s)†) (F s)) volume t₁ t₂ →
        ‖∫ s in t₁..t₂, ((U s)†) (F s)‖ₑ ≤
          C * A ^ (2⁻¹ : ℝ) *
            eLpNorm (fun s ↦ (Set.uIoc t₁ t₂).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p
              volume := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le (𝕜 := 𝕜) (H := H) (E := E) (μ := μ)
    (r := r) (r' := r') hq hpq
  refine ⟨C, fun U A hU t₁ t₂ F hF hUF ↦ ?_⟩
  set I := Set.uIoc t₁ t₂
  set F' : ℝ → Lp E 2 μ := I.indicator F
  have hF' : AEStronglyMeasurable F' := hF.indicator measurableSet_uIoc
  have hcomp : (fun s ↦ ((U s)†) (F' s)) = I.indicator (fun s ↦ ((U s)†) (F s)) := by
    ext1 s
    by_cases hs : s ∈ I <;> simp [F', hs]
  have hUF' : Integrable (fun s ↦ ((U s)†) (F' s)) volume := by
    rw [hcomp, integrable_indicator_iff measurableSet_uIoc]
    exact intervalIntegrable_iff.1 hUF
  have hint_eq : ‖∫ s in t₁..t₂, ((U s)†) (F s)‖ₑ = ‖∫ s, ((U s)†) (F' s)‖ₑ := by
    rw [hcomp, integral_indicator measurableSet_uIoc]
    rcases le_total t₁ t₂ with hle | hge
    · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
    · rw [intervalIntegral.integral_of_ge hge, eNorm_neg, Set.uIoc_comm, Set.uIoc_of_le hge]
  have hnorm_eq : (fun s ↦ eLpNorm (F' s) r' μ) =
      fun s ↦ I.indicator (fun τ ↦ eLpNorm (F τ) r' μ) s := by
    ext1 s
    by_cases hs : s ∈ I
    · simp [F', hs]
    · dsimp only [F']
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs,
        eLpNorm_congr_ae (Lp.coeFn_zero E 2 μ), eLpNorm_zero]
  rw [hint_eq, ← hnorm_eq]
  exact hC U A hU F' hF' hUF'

/-- **Uniform-in-time retarded Duhamel `L²` bound.** Let `2 < q < ∞` with Hölder conjugate `p` and
`[NormedSpace ℝ E]`. For any family `U : ℝ → Lp E 2 μ →L[𝕜] Lp E 2 μ` with `‖U t‖ ≤ M₁` and
`L^{r'} → L^r` pairing decay `‖U(s) U(t)* g‖_r ≤ A |s - t| ^ (-2 / q) ‖g‖_{r'}` (`s ≠ t`), any
`t₀, t ∈ ℝ`, and any almost everywhere strongly measurable `F : ℝ → Lp E 2 μ` with
`s ↦ U(s)* F(s)` interval-integrable on `t₀..t`,
`‖∫ s in t₀..t, U t (U(s)* F(s))‖ₑ ≤ C M₁ A ^ (1 / 2) ‖F‖_{L^p L^{r'}}`,
with `C` independent of `U`, `M₁`, `A`, `t₀`, `t`, and `F`. -/
theorem exists_enorm_intervalIntegral_apply_adjoint_le [NormedSpace ℝ E] {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → Lp E 2 μ →L[𝕜] Lp E 2 μ) (M₁ : ℝ≥0) (A : ℝ≥0∞),
      (∀ t, ‖U t‖ ≤ M₁) →
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ (t₀ t : ℝ) (F : ℝ → Lp E 2 μ), AEStronglyMeasurable F →
        IntervalIntegrable (fun s ↦ ((U s)†) (F s)) volume t₀ t →
        ‖∫ s in t₀..t, U t (((U s)†) (F s))‖ₑ ≤
          C * M₁ * A ^ (2⁻¹ : ℝ) * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume := by
  obtain ⟨C, hC⟩ := exists_enorm_intervalIntegral_adjoint_le (𝕜 := 𝕜) (H := Lp E 2 μ) (E := E)
    (μ := μ) (r := r) (r' := r') hq hpq
  refine ⟨C, fun U M₁ A hM₁ hU t₀ t F hF hUF ↦ ?_⟩
  rw [(U t).intervalIntegral_comp_comm hUF]
  have hop : ‖U t (∫ s in t₀..t, ((U s)†) (F s))‖ₑ ≤
      M₁ * ‖∫ s in t₀..t, ((U s)†) (F s)‖ₑ := by
    refine (U t).le_of_opENorm_le ?_ _
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM₁ t)
  have hmeas_ind : AEStronglyMeasurable
      (fun s ↦ (Set.uIoc t₀ t).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) volume :=
    ((hF.aemeasurable_eLpNorm_Lp .rfl r').aestronglyMeasurable).indicator measurableSet_uIoc
  have hind : eLpNorm (fun s ↦ (Set.uIoc t₀ t).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p volume ≤
      eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume := by
    refine eLpNorm_mono_eNorm hmeas_ind fun s ↦ ?_
    simp only [eNorm_eq_self]
    by_cases hs : s ∈ Set.uIoc t₀ t <;> simp [hs]
  calc ‖U t (∫ s in t₀..t, ((U s)†) (F s))‖ₑ
      ≤ M₁ * ‖∫ s in t₀..t, ((U s)†) (F s)‖ₑ := hop
    _ ≤ M₁ * (C * A ^ (2⁻¹ : ℝ) *
          eLpNorm (fun s ↦ (Set.uIoc t₀ t).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p volume) := by
        gcongr
        exact hC U A hU t₀ t F hF hUF
    _ ≤ M₁ * (C * A ^ (2⁻¹ : ℝ) * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume) := by
        gcongr
    _ = C * M₁ * A ^ (2⁻¹ : ℝ) * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume := by ring

end RetardedTTStar

section AbstractStrichartz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {σ : ℝ} {M₀ M₁ : ℝ≥0}
  {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

/-- **Abstract non-endpoint dual homogeneous Strichartz estimate.** If `U` has dispersive decay of
rate `σ` and `(q, r)` is `σ`-admissible with `2 < q < ∞`, `p` Hölder conjugate to `q`, and `r'`
Hölder conjugate to `r`, then `‖∫ s, U(s)* F(s)‖₂ ≤ C ‖F‖_{L^p_t L^{r'}_x}`. -/
theorem HasDispersiveDecay.exists_enorm_integral_adjoint_le
    (hU : HasDispersiveDecay μ σ M₀ M₁ U) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F →
      Integrable (fun s ↦ ((U s)†) (F s)) →
      ‖∫ s, ((U s)†) (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_enorm_integral_adjoint_le (𝕜 := ℂ) (H := Lp ℂ 2 μ) (E := ℂ)
    (X := X) (μ := μ) (r := r) (r' := r') hq hpq
  set A : ℝ≥0 := M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal)
  refine ⟨C * (A ^ (2⁻¹ : ℝ)), fun F hF hUF ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  exact hC U A (fun s t hst g ↦ hU.eLpNorm_adjoint_le hadm hst g) F hF hUF

/-- **Abstract non-endpoint homogeneous Strichartz estimate in weak form.** Under dispersive decay
of rate `σ` and a non-endpoint `σ`-admissible pair `(q, r)` (`2 < q < ∞`),
`|∫ ⟪U t f, G t⟫ dt| ≤ C ‖f‖₂ ‖G‖_{L^p_t L^{r'}_x}`. -/
theorem HasDispersiveDecay.exists_enorm_integral_inner_apply_le
    (hU : HasDispersiveDecay μ σ M₀ M₁ U) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 μ) (G : ℝ → Lp ℂ 2 μ), AEStronglyMeasurable G →
      Integrable (fun t ↦ ((U t)†) (G t)) →
      ‖∫ t, ⟪U t f, G t⟫_ℂ‖ₑ ≤ C * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_enorm_integral_inner_apply_le (𝕜 := ℂ) (H := Lp ℂ 2 μ) (E := ℂ)
    (X := X) (μ := μ) (r := r) (r' := r') hq hpq
  set A : ℝ≥0 := M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal)
  refine ⟨C * (A ^ (2⁻¹ : ℝ)), fun f G hG hUG ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  exact hC U A (fun s t hst g ↦ hU.eLpNorm_adjoint_le hadm hst g) f G hG hUG

/-- **Abstract non-endpoint interval-localized dual Strichartz estimate** for a family `U` with
dispersive decay of rate `σ`. -/
theorem HasDispersiveDecay.exists_enorm_intervalIntegral_adjoint_le
    (hU : HasDispersiveDecay μ σ M₀ M₁ U) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₁ t₂ : ℝ) (F : ℝ → Lp ℂ 2 μ), AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ ((U s)†) (F s)) volume t₁ t₂ →
      ‖∫ s in t₁..t₂, ((U s)†) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ (Set.uIoc t₁ t₂).indicator (fun τ ↦ eLpNorm (F τ) r' μ) s) p
          volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_enorm_intervalIntegral_adjoint_le (𝕜 := ℂ) (H := Lp ℂ 2 μ)
    (E := ℂ) (X := X) (μ := μ) (r := r) (r' := r') hq hpq
  set A : ℝ≥0 := M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal)
  refine ⟨C * (A ^ (2⁻¹ : ℝ)), fun t₁ t₂ F hF hUF ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  exact hC U A (fun s t hst g ↦ hU.eLpNorm_adjoint_le hadm hst g) t₁ t₂ F hF hUF

/-- **Abstract uniform-in-time retarded Duhamel bound** for a family `U` with dispersive decay of
rate `σ`. -/
theorem HasDispersiveDecay.exists_enorm_intervalIntegral_apply_adjoint_le
    (hU : HasDispersiveDecay μ σ M₀ M₁ U) {p q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q)
    (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₀ t : ℝ) (F : ℝ → Lp ℂ 2 μ), AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ ((U s)†) (F s)) volume t₀ t →
      ‖∫ s in t₀..t, U t (((U s)†) (F s))‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_enorm_intervalIntegral_apply_adjoint_le (𝕜 := ℂ) (E := ℂ)
    (X := X) (μ := μ) (r := r) (r' := r') hq hpq
  set A : ℝ≥0 := M₀ ^ (1 - 2 * (r⁻¹).toReal) * M₁ ^ (4 * (r⁻¹).toReal)
  refine ⟨C * M₁ * (A ^ (2⁻¹ : ℝ)), fun t₀ t F hF hUF ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  exact hC U M₁ A hU.norm_le (fun s t hst g ↦ hU.eLpNorm_adjoint_le hadm hst g) t₀ t F hF hUF

end AbstractStrichartz

/-! ### Multi-dimensional free Schrödinger dispersive decay and Strichartz estimates -/

section SchrodingerStrichartz

private theorem nontrivial_of_admissible_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q r : ℝ≥0∞}
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q r) :
    Nontrivial E := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) := by linarith [hadm.sigma_pos]
  have hfin : 0 < Module.finrank ℝ E := by exact_mod_cast hpos
  exact Module.nontrivial_of_finrank_pos hfin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem schrodingerPropagator_sub_apply (t s : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (t - s) f =
      schrodingerPropagator ℂ t (schrodingerPropagator ℂ (-s) f) := by
  rw [sub_eq_add_neg, schrodingerPropagator_def, schrodingerPropagator_def,
    schrodingerPropagator_def, phasePropagator_add_apply]

/-- **Multi-dimensional Schrödinger dispersive decay.** On a nontrivial `d`-dimensional real inner
product space `E` (`d = Module.finrank ℝ E ≥ 1`), the free Schrödinger propagator
`schrodingerPropagator ℂ` has dispersive decay of rate `d / 2` with dispersive constant
`(4π) ^ (-d / 2)` and unitary norm bound `1`. -/
theorem hasDispersiveDecay_schrodingerPropagator [Nontrivial E] :
    HasDispersiveDecay (volume : Measure E) ((Module.finrank ℝ E : ℝ) / 2)
      ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal 1
      (schrodingerPropagator ℂ) := by
  have hd : 0 < (Module.finrank ℝ E : ℝ) / 2 := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    positivity
  refine ⟨hd, fun t ↦ ?_, fun s t hst g hg ↦ ?_⟩
  · rw [schrodingerPropagator_def]
    simpa using norm_phasePropagator_le (E := E) (F := ℂ) laplacianSymbol t
  · have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
    have hk : (((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal : ℝ≥0∞) *
          ‖s - t‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2)) =
        ENNReal.ofReal ((4 * Real.pi * |s - t|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by
      rw [ENNReal.ofNNReal_toNNReal, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_pos (abs_pos.2 hst'), ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (by positivity) (abs_nonneg _), neg_div]
    rw [adjoint_schrodingerPropagator, ← schrodingerPropagator_sub_apply, hk]
    exact eLpNorm_schrodingerPropagator_le hst' g hg

/-- On any finite-dimensional Borel inner product space `E` (in particular every nontrivial
Euclidean space), the constant identity family does **not** satisfy `HasDispersiveDecay` for any
parameters `(σ, M₀, M₁)`, witnessing non-triviality of `HasDispersiveDecay`. -/
theorem not_hasDispersiveDecay_const_id (σ : ℝ) (M₀ M₁ : ℝ≥0) :
    ¬ HasDispersiveDecay (volume : Measure E) σ M₀ M₁
      (fun _ ↦ ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E))) := by
  intro h
  have hσ : 0 < σ := h.sigma_pos
  set B : Set E := Metric.ball (0 : E) 1
  have hs : MeasurableSet B := measurableSet_ball
  have hpos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
  have hfin : volume B < ∞ := measure_ball_lt_top
  set g : Lp ℂ 2 (volume : Measure E) := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
  have hcoe : (g : E → ℂ) =ᵐ[volume] B.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hg_int : Integrable g volume := by
    rw [integrable_congr hcoe]
    exact (integrable_indicator_iff hs).2 (integrableOn_const hfin.ne (by simp))
  have hg_top : eLpNorm g ∞ volume = 1 := by
    rw [eLpNorm_congr_ae hcoe,
      eLpNorm_indicator_const' hs.nullMeasurableSet hpos.ne' ENNReal.top_ne_zero]
    simp
  have hg_one : eLpNorm g 1 volume = volume B := by
    rw [eLpNorm_congr_ae hcoe,
      eLpNorm_indicator_const hs.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
    simp
  set A : ℝ≥0 := M₀ * (volume B).toNNReal + 2
  have hA_pos : (0 : ℝ≥0) < A := by positivity
  set s : ℝ := (A : ℝ) ^ (1 / σ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hA_pos) _
  have hbound := h.eLpNorm_top_le (s := s) (t := 0) hs_pos.ne' g hg_int
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_zero, hg_top,
    hg_one] at hbound
  have hs_pow : ‖s‖ₑ ^ (-σ) = ((A⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hexp : 1 / σ * -σ = -1 := by field_simp
    rw [← ofReal_norm, Real.norm_of_nonneg hs_pos.le, ENNReal.ofReal_rpow_of_pos hs_pos,
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one,
      ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  rw [hs_pow, ← ENNReal.coe_toNNReal hfin.ne, ← ENNReal.coe_mul, ← ENNReal.coe_mul] at hbound
  have hle : (1 : ℝ≥0) ≤ M₀ * A⁻¹ * (volume B).toNNReal := by exact_mod_cast hbound
  have hlt : M₀ * A⁻¹ * (volume B).toNNReal < 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one hA_pos]
    exact lt_add_of_pos_right _ two_pos
  exact hlt.not_ge hle

/-- Interval integrability of the retarded Schrödinger integrand `s ↦ S(t - s) F(s)` is equivalent
to interval integrability of `s ↦ S(-s) F(s)`. -/
theorem intervalIntegrable_schrodingerPropagator_sub_iff (t₀ t : ℝ)
    (F : ℝ → Lp ℂ 2 (volume : Measure E)) :
    IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (t - s) (F s)) volume t₀ t ↔
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) volume t₀ t := by
  constructor
  · intro h
    have hcomp : IntervalIntegrable
        (fun s ↦ schrodingerPropagator (E := E) ℂ (-t) (schrodingerPropagator ℂ (t - s) (F s)))
        volume t₀ t :=
      ⟨(schrodingerPropagator (E := E) ℂ (-t)).integrable_comp h.1,
        (schrodingerPropagator (E := E) ℂ (-t)).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [schrodingerPropagator_sub_apply, schrodingerPropagator_def,
      schrodingerPropagator_def, phasePropagator_neg_apply_phasePropagator_apply]
  · intro h
    have hcomp : IntervalIntegrable
        (fun s ↦ schrodingerPropagator (E := E) ℂ t (schrodingerPropagator ℂ (-s) (F s)))
        volume t₀ t :=
      ⟨(schrodingerPropagator (E := E) ℂ t).integrable_comp h.1,
        (schrodingerPropagator (E := E) ℂ t).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [← schrodingerPropagator_sub_apply]

/-- **Multi-dimensional dual homogeneous Schrödinger Strichartz estimate** at any non-endpoint
`(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`):
`‖∫ s, S(-s) F(s) ds‖₂ ≤ C ‖F‖_{L^p_t L^{r'}_x}`. -/
theorem exists_enorm_integral_schrodingerPropagator_neg_le_of_admissible {p q : ℝ≥0}
    {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      Integrable (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) →
      ‖∫ s, schrodingerPropagator ℂ (-s) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' (volume : Measure E)) p volume := by
  have := nontrivial_of_admissible_finrank hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator (E := E)).exists_enorm_integral_adjoint_le
      (r' := r') hq hpq hadm
  refine ⟨C, fun F hF hSF ↦ ?_⟩
  simpa only [adjoint_schrodingerPropagator] using hC F hF
    (by simpa only [adjoint_schrodingerPropagator] using hSF)

/-- **Multi-dimensional homogeneous Schrödinger Strichartz estimate in weak form** at any
non-endpoint `(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`):
`|∫ ⟪S(t) f, G(t)⟫ dt| ≤ C ‖f‖₂ ‖G‖_{L^p_t L^{r'}_x}`. -/
theorem exists_enorm_integral_inner_schrodingerPropagator_le_of_admissible {p q : ℝ≥0}
    {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable G →
      Integrable (fun t ↦ schrodingerPropagator ℂ (-t) (G t)) →
      ‖∫ t, ⟪schrodingerPropagator ℂ t f, G t⟫_ℂ‖ₑ ≤
        C * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' (volume : Measure E)) p volume := by
  have := nontrivial_of_admissible_finrank hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator (E := E)).exists_enorm_integral_inner_apply_le
      (r' := r') hq hpq hadm
  refine ⟨C, fun f G hG hSG ↦ ?_⟩
  exact hC f G hG (by simpa only [adjoint_schrodingerPropagator] using hSG)

/-- **Multi-dimensional interval-localized dual Schrödinger Strichartz estimate** at any
non-endpoint `(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`):
`‖∫ s in t₁..t₂, S(-s) F(s) ds‖₂ ≤ C ‖𝟙_{uIoc t₁ t₂} · ‖F‖_{r'}‖_{L^p_t}`. -/
theorem exists_enorm_intervalIntegral_schrodingerPropagator_neg_le_of_admissible {p q : ℝ≥0}
    {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₁ t₂ : ℝ) (F : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) volume t₁ t₂ →
      ‖∫ s in t₁..t₂, schrodingerPropagator ℂ (-s) (F s)‖ₑ ≤
        C * eLpNorm
          (fun s ↦ (Set.uIoc t₁ t₂).indicator (fun τ ↦ eLpNorm (F τ) r' (volume : Measure E)) s)
          p volume := by
  have := nontrivial_of_admissible_finrank hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator (E := E)).exists_enorm_intervalIntegral_adjoint_le
      (r' := r') hq hpq hadm
  refine ⟨C, fun t₁ t₂ F hF hSF ↦ ?_⟩
  simpa only [adjoint_schrodingerPropagator] using hC t₁ t₂ F hF
    (by simpa only [adjoint_schrodingerPropagator] using hSF)

/-- **Multi-dimensional uniform-in-time retarded Duhamel Schrödinger `L²` estimate** at any
non-endpoint `(d / 2)`-admissible pair `(q, r)` (`2 < q < ∞`):
`‖∫ s in t₀..t, S(t - s) F(s) ds‖₂ ≤ C ‖F‖_{L^p_t L^{r'}_x}`. -/
theorem exists_enorm_intervalIntegral_schrodingerPropagator_sub_le_of_admissible {p q : ℝ≥0}
    {r r' : ℝ≥0∞} (hq : 2 < q) (hpq : p.HolderConjugate q) [r'.HolderConjugate r]
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ (t₀ t : ℝ) (F : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable F →
      IntervalIntegrable (fun s ↦ schrodingerPropagator ℂ (t - s) (F s)) volume t₀ t →
      ‖∫ s in t₀..t, schrodingerPropagator ℂ (t - s) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r' (volume : Measure E)) p volume := by
  have := nontrivial_of_admissible_finrank hadm
  obtain ⟨C, hC⟩ :=
    (hasDispersiveDecay_schrodingerPropagator
      (E := E)).exists_enorm_intervalIntegral_apply_adjoint_le (r' := r') hq hpq hadm
  refine ⟨C, fun t₀ t F hF hSF ↦ ?_⟩
  have hSF' : IntervalIntegrable (fun s ↦ ((schrodingerPropagator (E := E) ℂ s)†) (F s))
      volume t₀ t := by
    simpa only [adjoint_schrodingerPropagator] using
      (intervalIntegrable_schrodingerPropagator_sub_iff t₀ t F).1 hSF
  simpa only [adjoint_schrodingerPropagator, ← schrodingerPropagator_sub_apply] using
    hC t₀ t F hF hSF'

end SchrodingerStrichartz

end TauCeti
