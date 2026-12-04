module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Logarithmic Continuity, Modulus of Continuity, Hölder Spaces, and Multiplicative Haar Integrals

Develops pointwise and uniform logarithmic continuity, the logarithmic modulus of continuity,
logarithmic Hölder classes on `(0, ∞)`, and exponential / multiplicative Haar change-of-variables
formulas for integrals with respect to `du / u` on `(0, ∞)` under standard Lean axioms.

## Main declarations

* `Real.IsLogContinuousAt`, `Real.IsLogUniformContinuousOn`, `Real.IsLogUniformContinuous`:
  logarithmic continuity, exponential pull-back, and equivalence with uniform continuity on compact
  subsets of `(0, ∞)`.
* `Real.logModulusOn`, `Real.logModulus`, `Real.MemLogHolder`: logarithmic modulus of continuity,
  vanishing at `0⁺`, monotonicity, scaling bounds, and logarithmic Hölder spaces.
* `MeasureTheory.setIntegral_Ioi_div_eq_integral_comp_exp`,
  `MeasureTheory.integrableOn_Ioi_div_iff_integrable_comp_exp`,
  `MeasureTheory.haar_integral_comp_pow_exp`, `MeasureTheory.integrableOn_comp_pow_exp_iff`,
  `MeasureTheory.setIntegral_Ioi_div_comp_div`, `MeasureTheory.integrableOn_Ioi_div_comp_div_iff`:
  exponential substitution and multiplicative Haar invariance on `((0, ∞), du / u)`.
-/

public section

namespace Real

/-! ### 1. Pointwise and Uniform Logarithmic Continuity -/

/-- Logarithmic continuity of `h : ℝ → ℝ` at a point `z`. -/
def IsLogContinuousAt (h : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ ε > 0, ∃ ς > 0, ∀ u > 0, |Real.log u - Real.log z| ≤ ς → |h u - h z| < ε

/-- Definitional unfolding of `Real.IsLogContinuousAt`. -/
theorem isLogContinuousAt_def (h : ℝ → ℝ) (z : ℝ) :
    IsLogContinuousAt h z = (∀ ε > 0, ∃ ς > 0, ∀ u > 0,
      |Real.log u - Real.log z| ≤ ς → |h u - h z| < ε) := by rfl

/-- Logical equivalence unfolding `Real.IsLogContinuousAt`. -/
@[simp, grind =] theorem isLogContinuousAt_iff {h : ℝ → ℝ} {z : ℝ} :
    IsLogContinuousAt h z ↔ ∀ ε > 0, ∃ ς > 0, ∀ u > 0,
      |Real.log u - Real.log z| ≤ ς → |h u - h z| < ε := by rfl

/-- Logarithmic continuity at `z > 0` depends only on the values on `(0, ∞)`. -/
theorem IsLogContinuousAt.congr {h₁ h₂ : ℝ → ℝ} {z : ℝ} (hh : IsLogContinuousAt h₁ z)
    (hz : 0 < z) (heq : Set.EqOn h₁ h₂ (Set.Ioi 0)) : IsLogContinuousAt h₂ z := by
  intro ε hε; obtain ⟨ς, hς, hδ⟩ := hh ε hε
  exact ⟨ς, hς, fun u hu huv ↦ by rw [← heq hu, ← heq hz]; exact hδ u hu huv⟩

/-- At any `z > 0`, logarithmic continuity is equivalent to continuity within `(0, ∞)`. -/
theorem isLogContinuousAt_iff_continuousWithinAt {h : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    IsLogContinuousAt h z ↔ ContinuousWithinAt h (Set.Ioi 0) z := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro hh ε hε
    obtain ⟨ς, hς, hδ⟩ := hh ε hε
    obtain ⟨δ, hδ_pos, hlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log hz.ne') ς hς
    exact ⟨δ, hδ_pos, fun u hu hd ↦
      by simpa [Real.dist_eq] using hδ u hu (by simpa [Real.dist_eq] using (hlog hd).le)⟩
  · intro hc ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := hc ε hε
    obtain ⟨ς, hς_pos, hexp⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt δ hδ_pos
    refine ⟨ς / 2, half_pos hς_pos, fun u hu huv ↦ ?_⟩
    have h1 := hexp (by rw [Real.dist_eq]; exact huv.trans_lt (half_lt_self hς_pos))
    rw [Real.exp_log hu, Real.exp_log hz] at h1
    simpa [Real.dist_eq] using hball hu h1

/-- Logarithmic uniform continuity of `h : ℝ → ℝ` on a subset `S ⊆ ℝ`. -/
def IsLogUniformContinuousOn (h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ ς > 0, ∀ w₁ ∈ S, ∀ w₂ ∈ S, |Real.log w₁ - Real.log w₂| ≤ ς → |h w₁ - h w₂| < ε

/-- Definitional unfolding of `Real.IsLogUniformContinuousOn`. -/
theorem isLogUniformContinuousOn_def (h : ℝ → ℝ) (S : Set ℝ) :
    IsLogUniformContinuousOn h S = (∀ ε > 0, ∃ ς > 0, ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      |Real.log w₁ - Real.log w₂| ≤ ς → |h w₁ - h w₂| < ε) := by rfl

/-- Monotonicity of `Real.IsLogUniformContinuousOn` with respect to set inclusion. -/
theorem IsLogUniformContinuousOn.mono {h : ℝ → ℝ} {S T : Set ℝ}
    (hh : IsLogUniformContinuousOn h T) (hST : S ⊆ T) : IsLogUniformContinuousOn h S := by
  intro ε hε; obtain ⟨ς, hς, hδ⟩ := hh ε hε
  exact ⟨ς, hς, fun w₁ hw₁ w₂ hw₂ hw ↦ hδ w₁ (hST hw₁) w₂ (hST hw₂) hw⟩

/-- Global logarithmic uniform continuity of `h : ℝ → ℝ` on `(0, ∞)`. -/
def IsLogUniformContinuous (h : ℝ → ℝ) : Prop :=
  IsLogUniformContinuousOn h (Set.Ioi 0)

/-- Definitional unfolding of `Real.IsLogUniformContinuous`. -/
theorem isLogUniformContinuous_def (h : ℝ → ℝ) :
    IsLogUniformContinuous h = IsLogUniformContinuousOn h (Set.Ioi 0) := by rfl

/-- `h` is logarithmically uniformly continuous iff `t ↦ h (exp t)` is uniformly continuous. -/
theorem isLogUniformContinuous_iff_uniformContinuous_comp_exp {h : ℝ → ℝ} :
    IsLogUniformContinuous h ↔ UniformContinuous (fun t : ℝ ↦ h (Real.exp t)) := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro hh ε hε
    obtain ⟨ς, hς, hδ⟩ := hh ε hε
    exact ⟨ς, hς, fun s t hst ↦ by
      simpa [Real.dist_eq] using hδ (Real.exp s) (Real.exp_pos s) (Real.exp t) (Real.exp_pos t)
        (by rw [Real.log_exp, Real.log_exp]; exact (Real.dist_eq s t ▸ hst).le)⟩
  · intro huc ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := huc ε hε
    refine ⟨δ / 2, half_pos hδ_pos, fun w₁ hw₁ w₂ hw₂ hw ↦ ?_⟩
    have h1 := hball (by rw [Real.dist_eq]; exact hw.trans_lt (half_lt_self hδ_pos))
    rwa [Real.dist_eq, Real.exp_log hw₁, Real.exp_log hw₂] at h1

/-- Logarithmic uniform continuity on `(0, ∞)` implies pointwise logarithmic continuity. -/
theorem IsLogUniformContinuous.isLogContinuousAt {h : ℝ → ℝ} (hh : IsLogUniformContinuous h)
    {z : ℝ} (hz : 0 < z) : IsLogContinuousAt h z := by
  intro ε hε; obtain ⟨ς, hς, hδ⟩ := hh ε hε
  exact ⟨ς, hς, fun u hu huv ↦ hδ u hu z hz huv⟩

/-- On compact `K ⊆ (0, ∞)`, log-uniform continuity and uniform continuity are equivalent. -/
theorem isLogUniformContinuousOn_iff_uniformContinuousOn_of_isCompact {h : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hKpos : K ⊆ Set.Ioi 0) :
    IsLogUniformContinuousOn h K ↔ UniformContinuousOn h K := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro hh ε hε
    obtain ⟨ς, hς, hδ⟩ := hh ε hε
    have hlog_uc := hK.uniformContinuousOn_of_continuous
      (Real.continuousOn_log.mono fun x hx ↦ (hKpos hx).ne')
    obtain ⟨δ, hδ_pos, hlog_ball⟩ := Metric.uniformContinuousOn_iff.mp hlog_uc ς hς
    exact ⟨δ, hδ_pos, fun x hx y hy hxy ↦ by
      simpa [Real.dist_eq] using
        hδ x hx y hy (by simpa [Real.dist_eq] using (hlog_ball x hx y hy hxy).le)⟩
  · intro huc ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := huc ε hε
    have hLK := hK.image_of_continuousOn (Real.continuousOn_log.mono fun x hx ↦ (hKpos hx).ne')
    have hexp_uc := hLK.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
    obtain ⟨ς, hς_pos, hexp_ball⟩ := Metric.uniformContinuousOn_iff.mp hexp_uc δ hδ_pos
    refine ⟨ς / 2, half_pos hς_pos, fun x hx y hy hxy ↦ ?_⟩
    have h1 := hexp_ball (Real.log x) ⟨x, hx, rfl⟩ (Real.log y) ⟨y, hy, rfl⟩
      (by rw [Real.dist_eq]; exact hxy.trans_lt (half_lt_self hς_pos))
    rw [Real.exp_log (hKpos hx), Real.exp_log (hKpos hy)] at h1
    simpa [Real.dist_eq] using hball x hx y hy h1

/-- On `[a, b]` with `0 < a`, log-uniform continuity and uniform continuity are equivalent. -/
theorem isLogUniformContinuousOn_Icc_iff_uniformContinuousOn {h : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) :
    IsLogUniformContinuousOn h (Set.Icc a b) ↔ UniformContinuousOn h (Set.Icc a b) :=
  isLogUniformContinuousOn_iff_uniformContinuousOn_of_isCompact isCompact_Icc
    (fun _ hx ↦ ha.trans_le hx.1)

/-! ### 2. Logarithmic Modulus of Continuity -/

/-- Logarithmic modulus of continuity of `h : ℝ → ℝ` over a subset `S ⊆ ℝ` at scale `ς`. -/
noncomputable def logModulusOn (h : ℝ → ℝ) (S : Set ℝ) (ς : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ s ∈ S, ∃ t ∈ S, |Real.log s - Real.log t| ≤ ς ∧ d = |h s - h t|}

/-- Definitional unfolding of `Real.logModulusOn`. -/
theorem logModulusOn_def (h : ℝ → ℝ) (S : Set ℝ) (ς : ℝ) :
    logModulusOn h S ς = sSup {d : ℝ | ∃ s ∈ S, ∃ t ∈ S,
      |Real.log s - Real.log t| ≤ ς ∧ d = |h s - h t|} := by rfl

/-- Logarithmic modulus of continuity of `h : ℝ → ℝ` on `(0, ∞)` at scale `ς`. -/
noncomputable def logModulus (h : ℝ → ℝ) (ς : ℝ) : ℝ :=
  logModulusOn h (Set.Ioi 0) ς

/-- Definitional unfolding of `Real.logModulus`. -/
theorem logModulus_def (h : ℝ → ℝ) (ς : ℝ) :
    logModulus h ς = logModulusOn h (Set.Ioi 0) ς := by rfl

private theorem logModulus_set_nonempty (h : ℝ → ℝ) {ς : ℝ} (hς : 0 ≤ ς) :
    {d : ℝ | ∃ s ∈ Set.Ioi (0 : ℝ), ∃ t ∈ Set.Ioi (0 : ℝ),
      |Real.log s - Real.log t| ≤ ς ∧ d = |h s - h t|}.Nonempty :=
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, by simpa using hς, by simp⟩

private theorem logModulus_set_bddAbove {h : ℝ → ℝ} (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) (ς : ℝ) :
    BddAbove {d : ℝ | ∃ s ∈ Set.Ioi (0 : ℝ), ∃ t ∈ Set.Ioi (0 : ℝ),
      |Real.log s - Real.log t| ≤ ς ∧ d = |h s - h t|} := by
  obtain ⟨M, _, hM⟩ := hb
  refine ⟨2 * M, fun d ⟨s, hs, t, ht, _, hd⟩ ↦ ?_⟩
  rw [hd]; linarith [abs_sub (h s) (h t), hM s hs, hM t ht]

/-- At scale `0`, the logarithmic modulus of continuity on `(0, ∞)` vanishes. -/
@[simp] theorem logModulus_zero (h : ℝ → ℝ) : logModulus h 0 = 0 := by
  have hzero : ∀ d ∈ {d : ℝ | ∃ s ∈ Set.Ioi (0 : ℝ), ∃ t ∈ Set.Ioi (0 : ℝ),
      |Real.log s - Real.log t| ≤ 0 ∧ d = |h s - h t|}, d = 0 := by
    rintro d ⟨s, hs, t, ht, hlog, rfl⟩
    have hst : s = t := by
      rw [← Real.exp_log hs, ← Real.exp_log ht, sub_eq_zero.mp (abs_nonpos_iff.mp hlog)]
    simp [hst]
  exact le_antisymm (Real.sSup_le (fun d hd ↦ (hzero d hd).le) le_rfl)
    (le_csSup ⟨0, fun d hd ↦ (hzero d hd).le⟩ ⟨1, zero_lt_one, 1, zero_lt_one, by simp, by simp⟩)

/-- Nonnegativity of `Real.logModulus h ς` for `0 ≤ ς`. -/
theorem logModulus_nonneg {h : ℝ → ℝ} {ς : ℝ} (hς : 0 ≤ ς) : 0 ≤ logModulus h ς :=
  Real.sSup_nonneg' ⟨0, ⟨1, zero_lt_one, 1, zero_lt_one, by simpa using hς, by simp⟩, le_rfl⟩

/-- Upper bound `logModulus h ς ≤ C` from a uniform pairwise oscillation bound on `(0, ∞)`. -/
theorem logModulus_le_of_forall {h : ℝ → ℝ} {ς C : ℝ} (hς : 0 ≤ ς) (hC : 0 ≤ C)
    (hbound : ∀ s > 0, ∀ t > 0, |Real.log s - Real.log t| ≤ ς → |h s - h t| ≤ C) :
    logModulus h ς ≤ C := by
  rw [← max_eq_left hC]
  exact (csSup_le (logModulus_set_nonempty h hς) (by
    rintro d ⟨s, hs, t, ht, hlog, rfl⟩; exact hbound s hs t ht hlog)).trans (le_max_left C 0)

/-- Pointwise oscillation bound `|h s - h t| ≤ logModulus h ς` whenever `|log s - log t| ≤ ς`. -/
theorem abs_sub_le_logModulus {h : ℝ → ℝ} {s t ς : ℝ} (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M)
    (hs : 0 < s) (ht : 0 < t) (hlog : |Real.log s - Real.log t| ≤ ς) :
    |h s - h t| ≤ logModulus h ς :=
  le_csSup (logModulus_set_bddAbove hb ς) ⟨s, hs, t, ht, hlog, rfl⟩

/-- Monotonicity of `Real.logModulus h` on `[0, ∞)` when `h` is bounded on `(0, ∞)`. -/
theorem logModulus_mono {h : ℝ → ℝ} {ς₁ ς₂ : ℝ} (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M)
    (hς₁ : 0 ≤ ς₁) (h12 : ς₁ ≤ ς₂) : logModulus h ς₁ ≤ logModulus h ς₂ :=
  logModulus_le_of_forall hς₁ (logModulus_nonneg (hς₁.trans h12))
    fun _ hs _ ht hlog ↦ abs_sub_le_logModulus hb hs ht (hlog.trans h12)

/-- For logarithmically uniformly continuous `h`, `logModulus h ς → 0` as `ς → 0⁺`. -/
theorem tendsto_logModulus_nhdsGT_zero {h : ℝ → ℝ} (hh : IsLogUniformContinuous h) :
    Filter.Tendsto (logModulus h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := hh (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun ς hς_pos hς_dist ↦ ?_⟩
  have hς_lt : ς < δ := by simpa [Real.dist_eq, abs_of_pos hς_pos] using hς_dist
  have hle : logModulus h ς ≤ ε / 2 := logModulus_le_of_forall hς_pos.le (half_pos hε).le
    fun s hs t ht hlog ↦ (huc s hs t ht (hlog.trans hς_lt.le)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (logModulus_nonneg hς_pos.le)]
  exact hle.trans_lt (half_lt_self hε)

private theorem logModulus_nat_mul_le {h : ℝ → ℝ} (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M)
    {ς : ℝ} (hς : 0 ≤ ς) : ∀ m : ℕ, logModulus h ((m : ℝ) * ς) ≤ (m : ℝ) * logModulus h ς
  | 0 => by simp
  | m + 1 => by
    refine logModulus_le_of_forall (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (logModulus_nonneg hς)) fun s hs t ht hlog ↦ ?_
    let mid : ℝ := Real.log t + ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Real.log s - Real.log t)
    let w : ℝ := Real.exp mid
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h_wt : |Real.log w - Real.log t| ≤ (m : ℝ) * ς := by
      have hdiff : Real.log w - Real.log t =
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Real.log s - Real.log t) := by
        simp [w, Real.log_exp, mid]
      rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) hm1_pos.le)]
      calc ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * |Real.log s - Real.log t|
        _ ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * ς) := by gcongr
        _ = (m : ℝ) * ς := by field_simp
    have h_sw : |Real.log s - Real.log w| ≤ ς := by
      have hdiff : Real.log s - Real.log w =
          (1 / ((m + 1 : ℕ) : ℝ)) * (Real.log s - Real.log t) := by
        simp [w, Real.log_exp, mid]; field_simp; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / ((m + 1 : ℕ) : ℝ)) * |Real.log s - Real.log t|
        _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * ς) := by gcongr
        _ = ς := by field_simp
    calc |h s - h t| = |(h s - h w) + (h w - h t)| := by ring_nf
      _ ≤ |h s - h w| + |h w - h t| := abs_add_le _ _
      _ ≤ logModulus h ς + logModulus h ((m : ℝ) * ς) := add_le_add
        (abs_sub_le_logModulus hb hs (Real.exp_pos mid) h_sw)
        (abs_sub_le_logModulus hb (Real.exp_pos mid) ht h_wt)
      _ ≤ logModulus h ς + (m : ℝ) * logModulus h ς :=
        add_le_add le_rfl (logModulus_nat_mul_le hb hς m)
      _ = ((m + 1 : ℕ) : ℝ) * logModulus h ς := by push_cast; ring

/-- Scaling inequality `logModulus h (β * ς) ≤ (β + 1) * logModulus h ς`. -/
theorem logModulus_mul_le {h : ℝ → ℝ} {β ς : ℝ} (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M)
    (hβ : 0 < β) (hς : 0 < ς) : logModulus h (β * ς) ≤ (β + 1) * logModulus h ς := by
  let m : ℕ := ⌊β⌋₊ + 1
  have hβ_lt : β < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one β
  have hm_le : (m : ℝ) ≤ β + 1 := by dsimp [m]; push_cast; linarith [Nat.floor_le hβ.le]
  calc logModulus h (β * ς)
    _ ≤ logModulus h ((m : ℝ) * ς) :=
      logModulus_mono hb (mul_pos hβ hς).le (mul_le_mul_of_nonneg_right hβ_lt.le hς.le)
    _ ≤ (m : ℝ) * logModulus h ς := logModulus_nat_mul_le hb hς.le m
    _ ≤ (β + 1) * logModulus h ς := mul_le_mul_of_nonneg_right hm_le (logModulus_nonneg hς.le)

/-- Extended scaling bound `logModulus h δ ≤ (1 + δ / ς) * logModulus h ς` for `δ ≥ 0, ς > 0`. -/
theorem logModulus_le_one_add_div_mul {h : ℝ → ℝ} {ς δ : ℝ}
    (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) (hς : 0 < ς) (hδ : 0 ≤ δ) :
    logModulus h δ ≤ (1 + δ / ς) * logModulus h ς := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp [logModulus_nonneg hς.le]
  · calc logModulus h δ = logModulus h ((δ / ς) * ς) := by rw [div_mul_cancel₀ δ hς.ne']
      _ ≤ (δ / ς + 1) * logModulus h ς := logModulus_mul_le hb (div_pos hδ_pos hς) hς
      _ = (1 + δ / ς) * logModulus h ς := by ring

/-- Pointwise oscillation bound in terms of `logModulus h ς` for `s, t > 0` and `ς > 0`. -/
theorem abs_sub_le_logModulus_mul {h : ℝ → ℝ} {ς s t : ℝ}
    (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) (hς : 0 < ς) (hs : 0 < s) (ht : 0 < t) :
    |h s - h t| ≤ logModulus h ς * (1 + |Real.log s - Real.log t| / ς) :=
  (abs_sub_le_logModulus hb hs ht le_rfl).trans
    ((logModulus_le_one_add_div_mul hb hς (abs_nonneg _)).trans_eq (mul_comm _ _))

/-! ### 3. Logarithmic Hölder Spaces -/

/-- Membership in the logarithmic Hölder space of order `α` on `(0, ∞)`. -/
def MemLogHolder (α : ℝ) (h : ℝ → ℝ) : Prop :=
  IsLogUniformContinuous h ∧ (∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) ∧
    ∃ L > 0, ∀ z > 0, ∀ y > 0, |h z - h y| ≤ L * |Real.log z - Real.log y| ^ α

/-- Definitional unfolding of `Real.MemLogHolder`. -/
theorem memLogHolder_def (α : ℝ) (h : ℝ → ℝ) :
    MemLogHolder α h = (IsLogUniformContinuous h ∧ (∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) ∧
      ∃ L > 0, ∀ z > 0, ∀ y > 0, |h z - h y| ≤ L * |Real.log z - Real.log y| ^ α) := by
  rfl

/-- Boundedness plus a logarithmic Hölder bound of order `α > 0` implies `Real.MemLogHolder α`. -/
theorem memLogHolder_of_bound {α L : ℝ} {h : ℝ → ℝ} (hα : 0 < α)
    (hb : ∃ M ≥ 0, ∀ z > 0, |h z| ≤ M) (hL : 0 < L)
    (hbound : ∀ z > 0, ∀ y > 0, |h z - h y| ≤ L * |Real.log z - Real.log y| ^ α) :
    MemLogHolder α h := by
  refine ⟨?_, hb, L, hL, hbound⟩
  intro ε hε
  let ς : ℝ := (ε / (2 * L)) ^ (1 / α)
  have hbase : 0 < ε / (2 * L) := div_pos hε (mul_pos zero_lt_two hL)
  refine ⟨ς, Real.rpow_pos_of_pos hbase (1 / α), fun w₁ hw₁ w₂ hw₂ hw ↦ ?_⟩
  have hς_pow : ς ^ α = ε / (2 * L) := by
    dsimp [ς]; rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  calc |h w₁ - h w₂| ≤ L * |Real.log w₁ - Real.log w₂| ^ α := hbound w₁ hw₁ w₂ hw₂
    _ ≤ L * ς ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hw hα.le) hL.le
    _ = ε / 2 := by rw [hς_pow]; field_simp
    _ < ε := half_lt_self hε

/-- Every `h ∈ MemLogHolder α` with `0 ≤ α` admits a power-law bound on `Real.logModulus h`. -/
theorem logModulus_le_of_memLogHolder {α : ℝ} {h : ℝ → ℝ} (hh : MemLogHolder α h)
    (hα : 0 ≤ α) : ∃ L > 0, ∀ ς ≥ 0, logModulus h ς ≤ L * ς ^ α := by
  obtain ⟨_, _, L, hL, hbound⟩ := hh
  refine ⟨L, hL, fun ς hς ↦ logModulus_le_of_forall hς
    (mul_nonneg hL.le (Real.rpow_nonneg hς α)) fun s hs t ht hlog ↦ ?_⟩
  exact (hbound s hs t ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hlog hα) hL.le)

/-- Antitonicity of logarithmic Hölder spaces `Real.MemLogHolder` in the exponent `0 ≤ α ≤ β`. -/
theorem MemLogHolder.mono {α β : ℝ} {h : ℝ → ℝ} (hh : MemLogHolder β h) (hα : 0 ≤ α)
    (hαβ : α ≤ β) : MemLogHolder α h := by
  obtain ⟨huc, ⟨M, hM0, hM⟩, L, hL, hbound⟩ := hh
  let L' : ℝ := max L (2 * M)
  have hL'_pos : 0 < L' := hL.trans_le (le_max_left _ _)
  refine ⟨huc, ⟨M, hM0, hM⟩, L', hL'_pos, fun z hz y hy ↦ ?_⟩
  by_cases hd0 : |Real.log z - Real.log y| = 0
  · have hzy : z = y := by
      rw [← Real.exp_log hz, ← Real.exp_log hy, sub_eq_zero.mp (abs_eq_zero.mp hd0)]
    rw [hzy, sub_self, abs_zero]
    exact mul_nonneg hL'_pos.le (Real.rpow_nonneg (abs_nonneg _) α)
  · have hd_pos : 0 < |Real.log z - Real.log y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
    by_cases hd1 : |Real.log z - Real.log y| ≤ 1
    · exact ((hbound z hz y hy).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hαβ) hL.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le α))
    · push Not at hd1
      calc |h z - h y| ≤ M + M := (abs_sub (h z) (h y)).trans (add_le_add (hM z hz) (hM y hy))
        _ ≤ L' * 1 := by dsimp [L']; linarith [le_max_right L (2 * M)]
        _ ≤ L' * |Real.log z - Real.log y| ^ α :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1.le hα) hL'_pos.le

end Real

namespace MeasureTheory

/-! ### 4. Multiplicative Haar Change-of-Variables Formulas on `(0, ∞)` -/

private theorem comp_mul_exp_rpow_eq (g : ℝ → ℝ) {c p : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ g (c * (Real.exp t) ^ p)) = fun t : ℝ ↦ g (Real.exp (p * t + Real.log c)) := by
  ext t
  rw [Real.exp_add, Real.exp_log hc, mul_comm, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
    mul_comm t p]

/-- Change of variables `u = exp t` for `(0, ∞)` integrals with weight `1 / u`:
`∫ u in Ioi 0, g u / u = ∫ t, g (exp t)`. -/
theorem setIntegral_Ioi_div_eq_integral_comp_exp (g : ℝ → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), g u / u = ∫ t : ℝ, g (Real.exp t) := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), g u / u =
      ∫ u in Set.Ioi (0 : ℝ), u⁻¹ • g (Real.exp (Real.log u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [Real.exp_log hu, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hcongr, integral_comp_log_Ioi_zero (fun t ↦ g (Real.exp t))]

/-- Integrability equivalence under `u = exp t` for `(0, ∞)` integrals with weight `1 / u`. -/
theorem integrableOn_Ioi_div_iff_integrable_comp_exp (g : ℝ → ℝ) :
    IntegrableOn (fun u ↦ g u / u) (Set.Ioi (0 : ℝ)) volume ↔
      Integrable (fun t : ℝ ↦ g (Real.exp t)) volume :=
  (integrableOn_congr_fun (fun u hu ↦ by
    rw [Real.exp_log hu, smul_eq_mul, div_eq_mul_inv, mul_comm]) measurableSet_Ioi).trans
    (integrableOn_comp_log_Ioi_zero (fun t ↦ g (Real.exp t)))

/-- Haar invariance on `((0, ∞), du / u)` for power-and-dilation substitution `u ↦ c * u ^ p`:
for `c > 0` and `p ≠ 0`, `|p| * ∫ u in Ioi 0, g (c * u ^ p) / u = ∫ v in Ioi 0, g v / v`. -/
theorem haar_integral_comp_pow_exp (g : ℝ → ℝ) {c p : ℝ} (hc : 0 < c) (hp : p ≠ 0) :
    |p| * ∫ u in Set.Ioi (0 : ℝ), g (c * u ^ p) / u = ∫ v in Set.Ioi (0 : ℝ), g v / v := by
  rw [setIntegral_Ioi_div_eq_integral_comp_exp (fun u ↦ g (c * u ^ p)),
    setIntegral_Ioi_div_eq_integral_comp_exp g, comp_mul_exp_rpow_eq g hc]
  have h1 : ∫ t : ℝ, g (Real.exp (p * t + Real.log c)) =
      |p|⁻¹ * ∫ s : ℝ, g (Real.exp (s + Real.log c)) := by
    simpa [smul_eq_mul] using
      Measure.integral_comp_mul_left (fun s ↦ g (Real.exp (s + Real.log c))) p
  rw [h1, integral_add_right_eq_self (fun s ↦ g (Real.exp s)) (Real.log c), ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hp), one_mul]

/-- Integrability equivalence for `u ↦ g (c * u ^ p) / u` vs `v ↦ g v / v` on `(0, ∞)`. -/
theorem integrableOn_comp_pow_exp_iff (g : ℝ → ℝ) {c p : ℝ} (hc : 0 < c) (hp : p ≠ 0) :
    IntegrableOn (fun u ↦ g (c * u ^ p) / u) (Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn (fun v ↦ g v / v) (Set.Ioi (0 : ℝ)) volume := by
  rw [integrableOn_Ioi_div_iff_integrable_comp_exp (fun u ↦ g (c * u ^ p)),
    integrableOn_Ioi_div_iff_integrable_comp_exp g, comp_mul_exp_rpow_eq g hc]
  exact (integrable_comp_mul_left_iff (fun s ↦ g (Real.exp (s + Real.log c))) hp).trans
    ⟨fun h ↦ by simpa using h.comp_add_right (-Real.log c), fun h ↦ h.comp_add_right (Real.log c)⟩

/-- Haar-measure invariance of `(0, ∞)` integrals under `u ↦ z / u` for `z > 0`:
`∫ u in Ioi 0, g (z / u) / u = ∫ v in Ioi 0, g v / v`. -/
theorem setIntegral_Ioi_div_comp_div (g : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ u in Set.Ioi (0 : ℝ), g (z / u) / u = ∫ v in Set.Ioi (0 : ℝ), g v / v := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [show z / u = z * u ^ (-1 : ℝ) by rw [Real.rpow_neg_one, ← div_eq_mul_inv]]]
  simpa using haar_integral_comp_pow_exp g hz (by norm_num : (-1 : ℝ) ≠ 0)

/-- Integrability invariance of `(0, ∞)` integrals with weight `1 / u` under `u ↦ z / u`. -/
theorem integrableOn_Ioi_div_comp_div_iff (g : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u ↦ g (z / u) / u) (Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn (fun v ↦ g v / v) (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_congr_fun (fun u _ ↦ by
    rw [show z / u = z * u ^ (-1 : ℝ) by rw [Real.rpow_neg_one, ← div_eq_mul_inv]])
    measurableSet_Ioi).trans
    (integrableOn_comp_pow_exp_iff g hz (by norm_num : (-1 : ℝ) ≠ 0))

end MeasureTheory
