module

public import PaperLib.Probability.Exchangeability.Symmetrization
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Conformal Risk Control and Split Conformal Prediction

Finite-sample risk control guarantees for monotone non-increasing bounded losses under
exchangeability (Angelopoulos--Bates--Fisch--Lei--Schuster, 2024, Theorem 1) together with the
split conformal prediction specialization for miscoverage losses and its exact order-statistic
quantile characterization via `TauCeti.orderStatistic`.

## Main declarations

- **Empirical risk and CRC threshold**:
  - `PaperLib.Statistics.ConformalRiskControl.empiricalRisk`: empirical calibration risk
    `\hat{R}_n(\rho) = (1 / n) ∑_{i : Fin n} L i \rho`.
  - `PaperLib.Statistics.ConformalRiskControl.crcRiskUpper`: finite-sample CRC upper bound
    `((n : ℝ) / (n + 1)) * empiricalRisk L ρ + β / (n + 1)`.
  - `PaperLib.Statistics.ConformalRiskControl.crcThreshold`: calibrated threshold
    `\hat{\rho} = \inf \{ \rho \in I \mid (n/(n+1)) \hat{R}_n(\rho) + \beta/(n+1) \le \alpha \}`
    over a threshold domain `I ⊆ ℝ`.
  - `PaperLib.Statistics.ConformalRiskControl.crcRiskUpper_crcThreshold_le`: right-continuity
    attainment of the CRC criterion at `\hat{\rho}`.
- **Finite-sample Conformal Risk Control**:
  - `PaperLib.Statistics.ConformalRiskControl.augmentedEmpiricalRisk`,
    `PaperLib.Statistics.ConformalRiskControl.crcOracleThreshold`: permutation-invariant
    `(n + 1)`-sample empirical risk and oracle threshold `\tilde{\rho}`.
  - `PaperLib.Statistics.ConformalRiskControl.crc_deterministic_bound`: core deterministic
    leave-one-out comparison lemma showing `L (Fin.last n) \hat{\rho} ≤ L (Fin.last n) \tilde{\rho}`
    and `augmentedEmpiricalRisk L \tilde{\rho} ≤ α`.
  - `PaperLib.Statistics.ConformalRiskControl.integral_crc_le`: **Conformal Risk Control Theorem**
    (Angelopoulos et al. 2024, Theorem 1): for an exchangeable family of random observations
    `(Z_1, ..., Z_{n+1})` and antitone, right-continuous losses bounded above by `\beta` on `I`,
    `∫ ω, loss (Z ω (Fin.last n)) (\hat{\rho}(ω)) ∂μ ≤ \alpha`.
- **Split Conformal Prediction and Empirical Quantile Characterization**:
  - `PaperLib.Statistics.ConformalRiskControl.miscoverageLoss`: binary miscoverage indicator
    `1_{s > \rho}` for a real nonconformity score `s`.
  - `PaperLib.Statistics.ConformalRiskControl.splitConformalRank`,
    `PaperLib.Statistics.ConformalRiskControl.empiricalQuantileThreshold`: order-statistic
    empirical quantile threshold `TauCeti.orderStatistic ⟨⌈(n + 1)(1 - α)⌉₊ - 1, _⟩ s`.
  - `PaperLib.Statistics.ConformalRiskControl.crcRiskUpper_miscoverageLoss_le_iff`,
    `PaperLib.Statistics.ConformalRiskControl.crcThreshold_miscoverageLoss_eq_empiricalQuantile`,
    `PaperLib.Statistics.ConformalRiskControl.augmentedEmpiricalRisk_miscoverageLoss_le_iff`:
    exact equivalence between the CRC feasibility criterion and the empirical quantile threshold.
  - `PaperLib.Statistics.ConformalRiskControl.splitConformal_coverage_ge`,
    `PaperLib.Statistics.ConformalRiskControl.splitConformal_coverage_ge_nonneg`,
    `PaperLib.Statistics.ConformalRiskControl.splitConformal_coverage_ge_of_measurable`:
    finite-sample split conformal coverage guarantees
    `1 - α ≤ μ.real {ω | S ω (Fin.last n) ≤ \hat{\rho}(ω)}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace PaperLib.Statistics.ConformalRiskControl

/-! ### Empirical Risk and CRC Threshold Definitions -/

section DeterministicDefs

variable {n : ℕ}

/-- Empirical calibration risk `\hat{R}_n(\rho) = (1 / n) ∑_{i : Fin n} L i \rho`
over `n` calibration loss functions `L : Fin n → ℝ → ℝ`. -/
noncomputable def empiricalRisk (L : Fin n → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∑ i : Fin n, L i ρ) / (n : ℝ)

/-- Definitional formula for `empiricalRisk`. -/
theorem empiricalRisk_def (L : Fin n → ℝ → ℝ) (ρ : ℝ) :
    empiricalRisk L ρ = (∑ i : Fin n, L i ρ) / (n : ℝ) := (rfl)

@[simp, grind =] theorem empiricalRisk_zero (L : Fin 0 → ℝ → ℝ) (ρ : ℝ) :
    empiricalRisk L ρ = 0 := by
  simp [empiricalRisk_def]

/-- Nonnegativity of `empiricalRisk` when each loss is nonnegative. -/
theorem empiricalRisk_nonneg {L : Fin n → ℝ → ℝ} {ρ : ℝ} (hL : ∀ i, 0 ≤ L i ρ) :
    0 ≤ empiricalRisk L ρ :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hL i) (Nat.cast_nonneg n)

/-- Upper bound on `empiricalRisk` when each loss is bounded above by `β`. -/
theorem empiricalRisk_le {L : Fin n → ℝ → ℝ} {ρ β : ℝ} (hn : 0 < n) (hL : ∀ i, L i ρ ≤ β) :
    empiricalRisk L ρ ≤ β := by
  rw [empiricalRisk_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc ∑ i : Fin n, L i ρ ≤ ∑ _i : Fin n, β := Finset.sum_le_sum fun i _ ↦ hL i
    _ = β * (n : ℝ) := by simp [mul_comm]

/-- Antitonicity of `empiricalRisk` when each loss curve is antitone in `ρ`. -/
theorem empiricalRisk_antitone {L : Fin n → ℝ → ℝ} (hL : ∀ i, Antitone (L i)) :
    Antitone (empiricalRisk L) := by
  intro ρ₁ ρ₂ hρ
  rw [empiricalRisk_def, empiricalRisk_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hL i hρ) (Nat.cast_nonneg n)

/-- The finite-sample CRC criterion value
`((n : ℝ) / (n + 1)) * empiricalRisk L ρ + β / (n + 1)`, which simplifies to
`(∑ i : Fin n, L i ρ + β) / (n + 1)` when `0 < n`. -/
noncomputable def crcRiskUpper (L : Fin n → ℝ → ℝ) (β ρ : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) * empiricalRisk L ρ + β / ((n : ℝ) + 1)

/-- Definitional formula for `crcRiskUpper`. -/
theorem crcRiskUpper_def (L : Fin n → ℝ → ℝ) (β ρ : ℝ) :
    crcRiskUpper L β ρ = ((n : ℝ) / ((n : ℝ) + 1)) * empiricalRisk L ρ + β / ((n : ℝ) + 1) := (rfl)

/-- Closed-form simplification of `crcRiskUpper` as `(∑ i, L i ρ + β) / (n + 1)` for `0 < n`. -/
theorem crcRiskUpper_eq_sum_add_div {L : Fin n → ℝ → ℝ} (hn : 0 < n) (β ρ : ℝ) :
    crcRiskUpper L β ρ = ((∑ i : Fin n, L i ρ) + β) / ((n : ℝ) + 1) := by
  rw [crcRiskUpper_def, empiricalRisk_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]

/-- For `0 < n`, `crcRiskUpper L β ρ ≤ α` is equivalent to
`empiricalRisk L ρ ≤ α - (β - α) / n`. -/
theorem crcRiskUpper_le_iff_empiricalRisk_le {L : Fin n → ℝ → ℝ} (hn : 0 < n) (β α ρ : ℝ) :
    crcRiskUpper L β ρ ≤ α ↔ empiricalRisk L ρ ≤ α - (β - α) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [crcRiskUpper_def]
  constructor <;> intro h
  · have h1 : (n : ℝ) * empiricalRisk L ρ + β ≤ α * ((n : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h hn1_pos.le
      have hne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
      field_simp [hne] at this
      linarith
    have h2 : (n : ℝ) * empiricalRisk L ρ ≤ (n : ℝ) * α - (β - α) := by linarith
    rw [le_sub_iff_add_le]
    have h3 : (n : ℝ) * (empiricalRisk L ρ + (β - α) / (n : ℝ)) ≤ (n : ℝ) * α := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hne]
      linarith
    exact le_of_mul_le_mul_left h3 hn_pos
  · have h1 : (n : ℝ) * empiricalRisk L ρ ≤ (n : ℝ) * α - (β - α) := by
      have := mul_le_mul_of_nonneg_left h hn_pos.le
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hne] at this
      linarith
    have h2 : ((n : ℝ) * empiricalRisk L ρ + β) / ((n : ℝ) + 1) ≤ α := by
      rw [div_le_iff₀ hn1_pos]
      linarith
    have hne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
    calc ((n : ℝ) / ((n : ℝ) + 1)) * empiricalRisk L ρ + β / ((n : ℝ) + 1)
        = ((n : ℝ) * empiricalRisk L ρ + β) / ((n : ℝ) + 1) := by field_simp [hne]
      _ ≤ α := h2

/-- Antitonicity of `crcRiskUpper` in `ρ` when each loss curve is antitone. -/
theorem crcRiskUpper_antitone {L : Fin n → ℝ → ℝ} (hL : ∀ i, Antitone (L i)) (β : ℝ) :
    Antitone (crcRiskUpper L β) := by
  intro ρ₁ ρ₂ hρ
  rw [crcRiskUpper_def, crcRiskUpper_def]
  have hfac : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith [mul_le_mul_of_nonneg_left (empiricalRisk_antitone hL hρ) hfac]

/-- Set of feasible thresholds in a domain `I ⊆ ℝ` satisfying the finite-sample CRC inequality. -/
def crcFeasibleSet (I : Set ℝ) (L : Fin n → ℝ → ℝ) (β α : ℝ) : Set ℝ :=
  {ρ ∈ I | crcRiskUpper L β ρ ≤ α}

/-- Definitional characterization of `crcFeasibleSet`. -/
@[simp, grind =] theorem mem_crcFeasibleSet_iff {I : Set ℝ} {L : Fin n → ℝ → ℝ}
    {β α ρ : ℝ} :
    ρ ∈ crcFeasibleSet I L β α ↔ ρ ∈ I ∧ crcRiskUpper L β ρ ≤ α := Iff.rfl

/-- The Conformal Risk Control threshold
`\hat{\rho} = \inf \{ \rho \in I \mid (n/(n+1)) \hat{R}_n(\rho) + \beta/(n+1) \le \alpha \}`. -/
noncomputable def crcThreshold (I : Set ℝ) (L : Fin n → ℝ → ℝ) (β α : ℝ) : ℝ :=
  sInf (crcFeasibleSet I L β α)

/-- Definitional formula for `crcThreshold`. -/
theorem crcThreshold_def (I : Set ℝ) (L : Fin n → ℝ → ℝ) (β α : ℝ) :
    crcThreshold I L β α = sInf (crcFeasibleSet I L β α) := (rfl)

/-- Any feasible threshold `ρ ∈ I` bounds `crcThreshold I L β α` from above when `I` is bounded
below. -/
theorem crcThreshold_le {I : Set ℝ} {L : Fin n → ℝ → ℝ} {β α ρ : ℝ}
    (hI_bdd : BddBelow I) (hρI : ρ ∈ I) (hρ : crcRiskUpper L β ρ ≤ α) :
    crcThreshold I L β α ≤ ρ :=
  csInf_le (hI_bdd.mono fun _ hx ↦ hx.1) ⟨hρI, hρ⟩

/-- Lower bound on `crcThreshold` when every `ρ ∈ crcFeasibleSet I L β α` is at least `c`. -/
theorem le_crcThreshold {I : Set ℝ} {L : Fin n → ℝ → ℝ} {β α c : ℝ}
    (hne : (crcFeasibleSet I L β α).Nonempty)
    (hc : ∀ ρ ∈ crcFeasibleSet I L β α, c ≤ ρ) :
    c ≤ crcThreshold I L β α :=
  le_csInf hne hc

/-- `crcThreshold` is antitone in the risk tolerance `α`: larger tolerance permits smaller
thresholds. -/
theorem crcThreshold_antitone_alpha {I : Set ℝ} {L : Fin n → ℝ → ℝ} {β α₁ α₂ : ℝ}
    (hI_bdd : BddBelow I) (hne₁ : (crcFeasibleSet I L β α₁).Nonempty) (hα : α₁ ≤ α₂) :
    crcThreshold I L β α₂ ≤ crcThreshold I L β α₁ := by
  refine csInf_le_csInf (hI_bdd.mono fun _ hx ↦ hx.1) hne₁ fun ρ hρ ↦ ?_
  exact ⟨hρ.1, hρ.2.trans hα⟩

/-- Pointwise smaller loss curves yield a smaller or equal CRC threshold. -/
theorem crcThreshold_le_of_loss_le {I : Set ℝ} {L₁ L₂ : Fin n → ℝ → ℝ} {β α : ℝ}
    (hI_bdd : BddBelow I) (hne₂ : (crcFeasibleSet I L₂ β α).Nonempty)
    (hL : ∀ i ρ, ρ ∈ I → L₁ i ρ ≤ L₂ i ρ) :
    crcThreshold I L₁ β α ≤ crcThreshold I L₂ β α := by
  refine csInf_le_csInf (hI_bdd.mono fun _ hx ↦ hx.1) hne₂ fun ρ hρ ↦ ⟨hρ.1, ?_⟩
  have hR : empiricalRisk L₁ ρ ≤ empiricalRisk L₂ ρ := by
    rw [empiricalRisk_def, empiricalRisk_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hL i ρ hρ.1) (Nat.cast_nonneg n)
  have hfac : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  calc crcRiskUpper L₁ β ρ
      = ((n : ℝ) / ((n : ℝ) + 1)) * empiricalRisk L₁ ρ + β / ((n : ℝ) + 1) := rfl
    _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * empiricalRisk L₂ ρ + β / ((n : ℝ) + 1) := by
        linarith [mul_le_mul_of_nonneg_left hR hfac]
    _ ≤ α := hρ.2

/-- If `f : ℝ → ℝ` is continuous from the right at `a` (i.e., `ContinuousWithinAt f (Ici a) a`)
and `f x ≤ α` for all `x` in a nonempty set `S` with `sInf S = a`, then `f a ≤ α`. -/
private lemma le_of_continuousWithinAt_Ici_sInf {f : ℝ → ℝ} {S : Set ℝ} {α : ℝ}
    (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hf_rc : ContinuousWithinAt f (Ici (sInf S)) (sInf S))
    (hf_le : ∀ x ∈ S, f x ≤ α) :
    f (sInf S) ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpre : f ⁻¹' Ioi α ∈ 𝓝[Ici (sInf S)] (sInf S) := hf_rc (isOpen_Ioi.mem_nhds hlt)
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ⟩ := hpre
  obtain ⟨x, hxS, hx_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
  have hx_ge : sInf S ≤ x := csInf_le hS_bdd hxS
  have hx_ball : x ∈ Metric.ball (sInf S) δ ∩ Ici (sInf S) := by
    refine ⟨?_, hx_ge⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]
    linarith
  have hx_gt : α < f x := hδ hx_ball
  exact not_lt_of_ge (hf_le x hxS) hx_gt

private lemma continuousWithinAt_finset_sum_univ {m : ℕ} {s : Set ℝ} {a : ℝ}
    {f : Fin m → ℝ → ℝ} (hf : ∀ i, ContinuousWithinAt (f i) s a) :
    ContinuousWithinAt (fun ρ ↦ ∑ i : Fin m, f i ρ) s a := by
  have h : ∀ t : Finset (Fin m), ContinuousWithinAt (fun ρ ↦ ∑ i ∈ t, f i ρ) s a := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuousWithinAt_const
    | @insert i t hi ih =>
      exact ((hf i).add ih).congr (fun _ _ ↦ Finset.sum_insert hi) (Finset.sum_insert hi)
  exact h Finset.univ

/-- Right-continuity attainment of the CRC criterion at `crcThreshold I L β α`. -/
theorem crcRiskUpper_crcThreshold_le {I : Set ℝ} {L : Fin n → ℝ → ℝ} {β α : ℝ}
    (hI_bdd : BddBelow I) (hne : (crcFeasibleSet I L β α).Nonempty)
    (hrc : ∀ i, ContinuousWithinAt (L i) (Ici (crcThreshold I L β α)) (crcThreshold I L β α)) :
    crcRiskUpper L β (crcThreshold I L β α) ≤ α := by
  have hS_bdd : BddBelow (crcFeasibleSet I L β α) := hI_bdd.mono fun _ hx ↦ hx.1
  have hcont_sum : ContinuousWithinAt (fun ρ ↦ ∑ i : Fin n, L i ρ)
      (Ici (crcThreshold I L β α)) (crcThreshold I L β α) :=
    continuousWithinAt_finset_sum_univ hrc
  have hcont_risk : ContinuousWithinAt (crcRiskUpper L β)
      (Ici (crcThreshold I L β α)) (crcThreshold I L β α) := by
    unfold crcRiskUpper empiricalRisk
    exact ((continuousWithinAt_const.mul (hcont_sum.div_const _)).add continuousWithinAt_const)
  exact le_of_continuousWithinAt_Ici_sInf hne hS_bdd hcont_risk fun _ hx ↦ hx.2

end DeterministicDefs

/-! ### Deterministic Leave-One-Out Comparison (Angelopoulos et al. 2024, Proof of Theorem 1) -/

section DeterministicCRC

/-- Augmented `(n + 1)`-sample empirical risk
`R_{n+1}(\rho) = (1 / (n + 1)) ∑_{i : Fin (n + 1)} L i \rho`. -/
noncomputable def augmentedEmpiricalRisk {n : ℕ} (L : Fin (n + 1) → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (∑ i : Fin (n + 1), L i ρ) / ((n : ℝ) + 1)

/-- Definitional formula for `augmentedEmpiricalRisk`. -/
theorem augmentedEmpiricalRisk_def {n : ℕ} (L : Fin (n + 1) → ℝ → ℝ) (ρ : ℝ) :
    augmentedEmpiricalRisk L ρ = (∑ i : Fin (n + 1), L i ρ) / ((n : ℝ) + 1) := (rfl)

/-- Permutation invariance of `augmentedEmpiricalRisk` under any permutation of `Fin (n + 1)`. -/
theorem augmentedEmpiricalRisk_comp_perm {n : ℕ} (L : Fin (n + 1) → ℝ → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (ρ : ℝ) :
    augmentedEmpiricalRisk (fun i ↦ L (σ i)) ρ = augmentedEmpiricalRisk L ρ := by
  rw [augmentedEmpiricalRisk_def, augmentedEmpiricalRisk_def]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ L i ρ)

/-- The permutation-invariant oracle CRC threshold
`\tilde{\rho} = \inf \{ \rho \in I \mid R_{n+1}(\rho) \le \alpha \}` formed using all
`n + 1` loss curves (calibration plus test). -/
noncomputable def crcOracleThreshold {n : ℕ} (I : Set ℝ) (L : Fin (n + 1) → ℝ → ℝ)
    (α : ℝ) : ℝ :=
  sInf {ρ ∈ I | augmentedEmpiricalRisk L ρ ≤ α}

/-- Definitional formula for `crcOracleThreshold`. -/
theorem crcOracleThreshold_def {n : ℕ} (I : Set ℝ) (L : Fin (n + 1) → ℝ → ℝ) (α : ℝ) :
    crcOracleThreshold I L α = sInf {ρ ∈ I | augmentedEmpiricalRisk L ρ ≤ α} := (rfl)

/-- Permutation invariance of `crcOracleThreshold` under any permutation of `Fin (n + 1)`. -/
theorem crcOracleThreshold_comp_perm {n : ℕ} (I : Set ℝ) (L : Fin (n + 1) → ℝ → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (α : ℝ) :
    crcOracleThreshold I (fun i ↦ L (σ i)) α = crcOracleThreshold I L α := by
  rw [crcOracleThreshold_def, crcOracleThreshold_def]
  congr 1
  ext ρ
  simp [augmentedEmpiricalRisk_comp_perm]

/-- For `0 < n`, `augmentedEmpiricalRisk L ρ ≤ crcRiskUpper (L ∘ Fin.castSucc) β ρ`
whenever the `(n + 1)`-th loss `L (Fin.last n) ρ` is at most `β`. -/
theorem augmentedEmpiricalRisk_le_crcRiskUpper {n : ℕ} (hn : 0 < n)
    {L : Fin (n + 1) → ℝ → ℝ} {β ρ : ℝ} (hlast : L (Fin.last n) ρ ≤ β) :
    augmentedEmpiricalRisk L ρ ≤ crcRiskUpper (fun i : Fin n ↦ L i.castSucc) β ρ := by
  rw [augmentedEmpiricalRisk_def, crcRiskUpper_eq_sum_add_div hn, Fin.sum_univ_castSucc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Key deterministic comparison: `\tilde{\rho} \le \hat{\rho}` whenever the `(n + 1)`-th loss is
bounded above by `β` on `I`. -/
theorem crcOracleThreshold_le_crcThreshold {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} {L : Fin (n + 1) → ℝ → ℝ} {β α : ℝ}
    (hI_bdd : BddBelow I)
    (hne : (crcFeasibleSet I (fun i : Fin n ↦ L i.castSucc) β α).Nonempty)
    (hlast : ∀ ρ ∈ I, L (Fin.last n) ρ ≤ β) :
    crcOracleThreshold I L α ≤ crcThreshold I (fun i : Fin n ↦ L i.castSucc) β α := by
  rw [crcOracleThreshold_def, crcThreshold_def]
  refine csInf_le_csInf (hI_bdd.mono fun _ hx ↦ hx.1) hne fun ρ hρ ↦ ⟨hρ.1, ?_⟩
  exact (augmentedEmpiricalRisk_le_crcRiskUpper hn (hlast ρ hρ.1)).trans hρ.2

/-- Right-continuity attainment for `augmentedEmpiricalRisk` at `crcOracleThreshold`. -/
theorem augmentedEmpiricalRisk_crcOracleThreshold_le {n : ℕ}
    {I : Set ℝ} {L : Fin (n + 1) → ℝ → ℝ} {α : ℝ}
    (hI_bdd : BddBelow I)
    (hne : {ρ ∈ I | augmentedEmpiricalRisk L ρ ≤ α}.Nonempty)
    (hrc : ∀ i, ContinuousWithinAt (L i)
      (Ici (crcOracleThreshold I L α)) (crcOracleThreshold I L α)) :
    augmentedEmpiricalRisk L (crcOracleThreshold I L α) ≤ α := by
  have hS_bdd : BddBelow {ρ ∈ I | augmentedEmpiricalRisk L ρ ≤ α} :=
    hI_bdd.mono fun _ hx ↦ hx.1
  have hcont : ContinuousWithinAt (augmentedEmpiricalRisk L)
      (Ici (crcOracleThreshold I L α)) (crcOracleThreshold I L α) := by
    unfold augmentedEmpiricalRisk
    exact (continuousWithinAt_finset_sum_univ hrc).div_const _
  exact le_of_continuousWithinAt_Ici_sInf hne hS_bdd hcont fun _ hx ↦ hx.2

/-- Core deterministic CRC inequality: under antitonicity, right-continuity, and the upper bound
`L (Fin.last n) ≤ β` on `I`, the test loss at `\hat{\rho}` is bounded above by the test loss at
the permutation-invariant oracle threshold `\tilde{\rho}`, whose `(n + 1)`-sample average is at
most `α`. -/
theorem crc_deterministic_bound {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} {L : Fin (n + 1) → ℝ → ℝ} {β α : ℝ}
    (hI_bdd : BddBelow I)
    (hne : (crcFeasibleSet I (fun i : Fin n ↦ L i.castSucc) β α).Nonempty)
    (hanti : Antitone (L (Fin.last n)))
    (hlast : ∀ ρ ∈ I, L (Fin.last n) ρ ≤ β)
    (hrc : ∀ i, ContinuousWithinAt (L i)
      (Ici (crcOracleThreshold I L α)) (crcOracleThreshold I L α)) :
    L (Fin.last n) (crcThreshold I (fun i : Fin n ↦ L i.castSucc) β α) ≤
      L (Fin.last n) (crcOracleThreshold I L α) ∧
    augmentedEmpiricalRisk L (crcOracleThreshold I L α) ≤ α := by
  have hle : crcOracleThreshold I L α ≤ crcThreshold I (fun i : Fin n ↦ L i.castSucc) β α :=
    crcOracleThreshold_le_crcThreshold hn hI_bdd hne hlast
  have hne_oracle : {ρ ∈ I | augmentedEmpiricalRisk L ρ ≤ α}.Nonempty := by
    obtain ⟨ρ, hρI, hρ_le⟩ := hne
    exact ⟨ρ, hρI, (augmentedEmpiricalRisk_le_crcRiskUpper hn (hlast ρ hρI)).trans hρ_le⟩
  exact ⟨hanti hle, augmentedEmpiricalRisk_crcOracleThreshold_le hI_bdd hne_oracle hrc⟩

end DeterministicCRC

/-! ### Exchangeable Finite-Sample Conformal Risk Control Theorem -/

section ExchangeableCRC

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- **Conformal Risk Control Theorem** (Angelopoulos--Bates--Fisch--Lei--Schuster, 2024,
Theorem 1): let `Z : Ω → Fin (n + 1) → S` be an exchangeable family of `n + 1` random
observations on a probability space `(Ω, μ)` (`0 < n`), and let `loss : S → ℝ → ℝ` be a loss
function such that for every observation `z : S`,
1. `ρ ↦ loss z ρ` is antitone (monotone non-increasing) and bounded above by `β` on `I`,
2. `ρ ↦ loss z ρ` is right-continuous on `ℝ`, and
3. `I ⊆ ℝ` is bounded below and `crcFeasibleSet I (fun i ↦ loss (Z ω i.castSucc)) β α` is
   nonempty for every `ω`.

Then the expected test loss evaluated at the calibration-selected threshold
`\hat{\rho}(ω) = crcThreshold I (fun i ↦ loss (Z ω i.castSucc)) β α` satisfies
`∫ ω, loss (Z ω (Fin.last n)) (\hat{\rho}(ω)) ∂μ ≤ α`. -/
theorem integral_crc_le {n : ℕ} (hn : 0 < n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Fin (n + 1) → S} (hZ_exch : IsExchangeable Z μ) (hZ_meas : AEMeasurable Z μ)
    {I : Set ℝ} (hI_bdd : BddBelow I)
    (loss : S → ℝ → ℝ) {β α : ℝ}
    (hanti : ∀ z, Antitone (loss z))
    (hbound : ∀ z ρ, ρ ∈ I → loss z ρ ≤ β)
    (hrc : ∀ z ρ, ContinuousWithinAt (loss z) (Ici ρ) ρ)
    (hne : ∀ ω, (crcFeasibleSet I (fun i : Fin n ↦ loss (Z ω i.castSucc)) β α).Nonempty)
    (hint_hat : Integrable (fun ω ↦
      loss (Z ω (Fin.last n))
        (crcThreshold I (fun i : Fin n ↦ loss (Z ω i.castSucc)) β α)) μ)
    (hmeas_oracle : AEStronglyMeasurable (fun (zs : Fin (n + 1) → S) ↦
      loss (zs (Fin.last n)) (crcOracleThreshold I (fun i ↦ loss (zs i)) α))
      (Measure.map Z μ))
    (hint_oracle : Integrable (fun ω ↦
      loss (Z ω (Fin.last n)) (crcOracleThreshold I (fun i ↦ loss (Z ω i)) α)) μ) :
    ∫ ω, loss (Z ω (Fin.last n))
      (crcThreshold I (fun i : Fin n ↦ loss (Z ω i.castSucc)) β α) ∂μ ≤ α := by
  let ρHat : Ω → ℝ := fun ω ↦ crcThreshold I (fun i : Fin n ↦ loss (Z ω i.castSucc)) β α
  let ρTilde : (Fin (n + 1) → S) → ℝ := fun zs ↦ crcOracleThreshold I (fun i ↦ loss (zs i)) α
  let F : (Fin (n + 1) → S) → ℝ := fun zs ↦ loss (zs (Fin.last n)) (ρTilde zs)
  -- Step 1: Pointwise bound by the oracle threshold loss
  have hpt : ∀ ω, loss (Z ω (Fin.last n)) (ρHat ω) ≤ F (Z ω) := fun ω ↦
    (crc_deterministic_bound hn hI_bdd (hne ω) (hanti (Z ω (Fin.last n)))
      (fun ρ hρ ↦ hbound (Z ω (Fin.last n)) ρ hρ)
      (fun i ↦ hrc (Z ω i) _)).1
  have hstep1 : ∫ ω, loss (Z ω (Fin.last n)) (ρHat ω) ∂μ ≤ ∫ ω, F (Z ω) ∂μ :=
    integral_mono hint_hat hint_oracle hpt
  -- Step 2: By exchangeability, every coordinate has the same expected oracle loss as `Fin.last n`
  have hcoord : ∀ i : Fin (n + 1),
      ∫ ω, loss (Z ω i) (ρTilde (Z ω)) ∂μ = ∫ ω, F (Z ω) ∂μ := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
    have hperm_eq : ∀ ω,
        loss (Z ω i) (ρTilde (Z ω)) = F (fun j ↦ Z ω (σ j)) := by
      intro ω
      change loss (Z ω i) (crcOracleThreshold I (fun j ↦ loss (Z ω j)) α) =
        loss (Z ω (σ (Fin.last n))) (crcOracleThreshold I (fun j ↦ loss (Z ω (σ j))) α)
      rw [crcOracleThreshold_comp_perm I (fun j ↦ loss (Z ω j)) σ α]
      simp [σ]
    simp_rw [hperm_eq]
    exact hZ_exch.integral_comp_perm_eq hZ_meas hmeas_oracle σ
  have hint_coord : ∀ i : Fin (n + 1),
      Integrable (fun ω ↦ loss (Z ω i) (ρTilde (Z ω))) μ := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
    have hperm_eq : (fun ω ↦ loss (Z ω i) (ρTilde (Z ω))) =
        (fun ω ↦ F (fun j ↦ Z ω (σ j))) := by
      funext ω
      change loss (Z ω i) (crcOracleThreshold I (fun j ↦ loss (Z ω j)) α) =
        loss (Z ω (σ (Fin.last n))) (crcOracleThreshold I (fun j ↦ loss (Z ω (σ j))) α)
      rw [crcOracleThreshold_comp_perm I (fun j ↦ loss (Z ω j)) σ α]
      simp [σ]
    rw [hperm_eq]
    exact (hZ_exch.integrable_comp_perm_iff hZ_meas hmeas_oracle σ).mpr hint_oracle
  -- Step 3: Average over all `n + 1` coordinates and apply the deterministic upper bound `≤ α`
  have hsum_int_and_eq :
      Integrable (fun ω ↦ ∑ i : Fin (n + 1), loss (Z ω i) (ρTilde (Z ω))) μ ∧
      ∫ ω, (∑ i : Fin (n + 1), loss (Z ω i) (ρTilde (Z ω))) ∂μ =
        ∑ i : Fin (n + 1), ∫ ω, loss (Z ω i) (ρTilde (Z ω)) ∂μ := by
    have haux : ∀ t : Finset (Fin (n + 1)),
        Integrable (fun ω ↦ ∑ i ∈ t, loss (Z ω i) (ρTilde (Z ω))) μ ∧
        ∫ ω, (∑ i ∈ t, loss (Z ω i) (ρTilde (Z ω))) ∂μ =
          ∑ i ∈ t, ∫ ω, loss (Z ω i) (ρTilde (Z ω)) ∂μ := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hit ih =>
        obtain ⟨hint_t, heq_t⟩ := ih
        simp_rw [Finset.sum_insert hit]
        exact ⟨(hint_coord i).add hint_t, by rw [integral_add (hint_coord i) hint_t, heq_t]⟩
    exact haux Finset.univ
  have havg_eq : ∫ ω, F (Z ω) ∂μ =
      ∫ ω, augmentedEmpiricalRisk (fun i ↦ loss (Z ω i)) (ρTilde (Z ω)) ∂μ := by
    have hsum : ∑ i : Fin (n + 1), ∫ ω, loss (Z ω i) (ρTilde (Z ω)) ∂μ =
        ((n : ℝ) + 1) * ∫ ω, F (Z ω) ∂μ := by
      simp_rw [hcoord]
      simp [Finset.sum_const, Finset.card_univ]
    have hsum_int : ∫ ω, (∑ i : Fin (n + 1), loss (Z ω i) (ρTilde (Z ω))) ∂μ =
        ((n : ℝ) + 1) * ∫ ω, F (Z ω) ∂μ := by
      rw [hsum_int_and_eq.2, hsum]
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc ∫ ω, F (Z ω) ∂μ
        = (((n : ℝ) + 1) * ∫ ω, F (Z ω) ∂μ) / ((n : ℝ) + 1) := by
            field_simp [hn1_ne]
      _ = (∫ ω, (∑ i : Fin (n + 1), loss (Z ω i) (ρTilde (Z ω))) ∂μ) / ((n : ℝ) + 1) := by
            rw [hsum_int]
      _ = ∫ ω, (∑ i : Fin (n + 1), loss (Z ω i) (ρTilde (Z ω))) / ((n : ℝ) + 1) ∂μ := by
            rw [integral_div]
      _ = ∫ ω, augmentedEmpiricalRisk (fun i ↦ loss (Z ω i)) (ρTilde (Z ω)) ∂μ := rfl
  have hint_aug : Integrable
      (fun ω ↦ augmentedEmpiricalRisk (fun i ↦ loss (Z ω i)) (ρTilde (Z ω))) μ :=
    hsum_int_and_eq.1.div_const _
  have haug_le : ∀ ω,
      augmentedEmpiricalRisk (fun i ↦ loss (Z ω i)) (ρTilde (Z ω)) ≤ α := fun ω ↦
    (crc_deterministic_bound hn hI_bdd (hne ω) (hanti (Z ω (Fin.last n)))
      (fun ρ hρ ↦ hbound (Z ω (Fin.last n)) ρ hρ)
      (fun i ↦ hrc (Z ω i) _)).2
  have hstep2 : ∫ ω, F (Z ω) ∂μ ≤ α := by
    rw [havg_eq]
    calc ∫ ω, augmentedEmpiricalRisk (fun i ↦ loss (Z ω i)) (ρTilde (Z ω)) ∂μ
        ≤ ∫ _ω, α ∂μ := integral_mono hint_aug (integrable_const α) haug_le
      _ = α := by simp
  exact hstep1.trans hstep2

end ExchangeableCRC

/-! ### Split Conformal Prediction Specialization -/

section SplitConformal

/-- Binary miscoverage indicator loss `1_{s > \rho}` for a real nonconformity score `s`. -/
noncomputable def miscoverageLoss (s ρ : ℝ) : ℝ :=
  if s > ρ then 1 else 0

/-- Definitional formula for `miscoverageLoss`. -/
theorem miscoverageLoss_def (s ρ : ℝ) :
    miscoverageLoss s ρ = if s > ρ then 1 else 0 := (rfl)

@[simp, grind =] theorem miscoverageLoss_of_gt {s ρ : ℝ} (h : ρ < s) :
    miscoverageLoss s ρ = 1 := ite_eq_left h

@[simp, grind =] theorem miscoverageLoss_of_le {s ρ : ℝ} (h : s ≤ ρ) :
    miscoverageLoss s ρ = 0 := ite_eq_right (not_lt_of_ge h)

/-- `miscoverageLoss s ρ` takes values in `[0, 1]`. -/
theorem miscoverageLoss_nonneg (s ρ : ℝ) : 0 ≤ miscoverageLoss s ρ := by
  unfold miscoverageLoss; split_ifs <;> norm_num

/-- `miscoverageLoss s ρ ≤ 1`. -/
theorem miscoverageLoss_le_one (s ρ : ℝ) : miscoverageLoss s ρ ≤ 1 := by
  unfold miscoverageLoss; split_ifs <;> norm_num

/-- `miscoverageLoss s` is antitone (monotone non-increasing) in `ρ`. -/
theorem antitone_miscoverageLoss (s : ℝ) : Antitone (miscoverageLoss s) := by
  intro ρ₁ ρ₂ hρ
  unfold miscoverageLoss
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; linarith
  · norm_num
  · exact le_rfl

/-- `miscoverageLoss s` is right-continuous at every `ρ : ℝ`: for `ρ' ≥ ρ` sufficiently close to
`ρ`, `miscoverageLoss s ρ' = miscoverageLoss s ρ`. -/
theorem continuousWithinAt_miscoverageLoss (s ρ : ℝ) :
    ContinuousWithinAt (miscoverageLoss s) (Ici ρ) ρ := by
  by_cases h : ρ < s
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (miscoverageLoss_of_gt h)
    filter_upwards [Ico_mem_nhdsGE h] with ρ' hρ'
    exact miscoverageLoss_of_gt hρ'.2
  · push Not at h
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (miscoverageLoss_of_le h)
    filter_upwards [self_mem_nhdsWithin] with ρ' hρ'
    exact miscoverageLoss_of_le (h.trans hρ')

/-- Relating the miscoverage loss to the indicator of the miscoverage event `{ω | ρ ω < S ω}`. -/
theorem miscoverageLoss_eq_indicator {Ω : Type*} (S ρ : Ω → ℝ) (ω : Ω) :
    miscoverageLoss (S ω) (ρ ω) = Set.indicator {ω' | ρ ω' < S ω'} (fun _ ↦ (1 : ℝ)) ω := by
  unfold miscoverageLoss
  by_cases h : ρ ω < S ω
  · simp [h]
  · simp [h]

/-- Exact relation between expected miscoverage loss and coverage probability
`μ.real {ω | S ω ≤ ρ ω} = 1 - ∫ ω, miscoverageLoss (S ω) (ρ ω) ∂μ`. -/
theorem real_coverage_eq_one_sub_integral_miscoverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S ρ : Ω → ℝ}
    (hmeas : MeasurableSet {ω | ρ ω < S ω}) :
    μ.real {ω | S ω ≤ ρ ω} = 1 - ∫ ω, miscoverageLoss (S ω) (ρ ω) ∂μ := by
  have hcompl : {ω | S ω ≤ ρ ω} = {ω | ρ ω < S ω}ᶜ := by
    ext ω; simp [not_lt]
  have hint : ∫ ω, miscoverageLoss (S ω) (ρ ω) ∂μ = μ.real {ω | ρ ω < S ω} := by
    simp_rw [miscoverageLoss_eq_indicator]
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  rw [hcompl, hint, probReal_compl_eq_one_sub hmeas]

/-- **Split Conformal Prediction Coverage Guarantee**: for an exchangeable family of real
nonconformity scores `S : Ω → Fin (n + 1) → ℝ` (`0 < n`), calibrating the threshold by
`crcThreshold I (fun i ↦ miscoverageLoss (S ω i.castSucc)) 1 α` guarantees
`μ.real {ω | S ω (Fin.last n) ≤ \hat{\rho}(ω)} ≥ 1 - α`. -/
theorem splitConformal_coverage_ge {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Fin (n + 1) → ℝ} (hS_exch : IsExchangeable S μ) (hS_meas : AEMeasurable S μ)
    {I : Set ℝ} (hI_bdd : BddBelow I) {α : ℝ}
    (hne : ∀ ω, (crcFeasibleSet I (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α).Nonempty)
    (hmeas_event : MeasurableSet {ω |
      crcThreshold I (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α < S ω (Fin.last n)})
    (hmeas_oracle : AEStronglyMeasurable (fun (zs : Fin (n + 1) → ℝ) ↦
      miscoverageLoss (zs (Fin.last n))
        (crcOracleThreshold I (fun i ↦ miscoverageLoss (zs i)) α))
      (Measure.map S μ))
    (hint_oracle : Integrable (fun ω ↦
      miscoverageLoss (S ω (Fin.last n))
        (crcOracleThreshold I (fun i ↦ miscoverageLoss (S ω i)) α)) μ) :
    1 - α ≤ μ.real {ω | S ω (Fin.last n) ≤
      crcThreshold I (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α} := by
  have hint_hat : Integrable (fun ω ↦
      miscoverageLoss (S ω (Fin.last n))
        (crcThreshold I (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α)) μ := by
    simp_rw [miscoverageLoss_eq_indicator (fun ω ↦ S ω (Fin.last n))
      (fun ω ↦ crcThreshold I (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α)]
    exact (integrable_const (1 : ℝ)).indicator hmeas_event
  have hle := integral_crc_le hn hS_exch hS_meas hI_bdd miscoverageLoss
    antitone_miscoverageLoss (fun z ρ _ ↦ miscoverageLoss_le_one z ρ)
    continuousWithinAt_miscoverageLoss hne hint_hat hmeas_oracle hint_oracle
  rw [real_coverage_eq_one_sub_integral_miscoverage hmeas_event]
  linarith

/-! ### Empirical Quantile Characterization of Split Conformal Prediction -/

/-- The 1-indexed order-statistic rank `⌈(n + 1) * (1 - α)⌉₊` for split conformal calibration
with `n` calibration scores and miscoverage tolerance `α`. -/
noncomputable def splitConformalRank (n : ℕ) (α : ℝ) : ℕ :=
  ⌈((n : ℝ) + 1) * (1 - α)⌉₊

/-- Definitional formula for `splitConformalRank`. -/
theorem splitConformalRank_def (n : ℕ) (α : ℝ) :
    splitConformalRank n α = ⌈((n : ℝ) + 1) * (1 - α)⌉₊ := (rfl)

/-- When `α < 1`, the split conformal rank `⌈(n + 1) * (1 - α)⌉₊` is at least `1`. -/
theorem one_le_splitConformalRank (n : ℕ) {α : ℝ} (hα_hi : α < 1) :
    1 ≤ splitConformalRank n α := by
  rw [splitConformalRank_def]
  have h1 : 0 < 1 - α := sub_pos.mpr hα_hi
  have hpos : 0 < ((n : ℝ) + 1) * (1 - α) := by positivity
  exact Nat.ceil_pos.mpr hpos

/-- When `1 / (n + 1) ≤ α`, the split conformal rank `⌈(n + 1) * (1 - α)⌉₊` is at most `n`. -/
theorem splitConformalRank_le (n : ℕ) {α : ℝ} (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) :
    splitConformalRank n α ≤ n := by
  rw [splitConformalRank_def, Nat.ceil_le]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ ((n : ℝ) + 1) * α := by
    have := mul_le_mul_of_nonneg_left hα_lo hn1.le
    rwa [mul_one_div_cancel hn1.ne'] at this
  linarith

/-- Under `1 / (n + 1) ≤ α < 1`, the 0-indexed rank `splitConformalRank n α - 1` lies strictly
below `n`. -/
theorem splitConformalRank_sub_one_lt {n : ℕ} {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) :
    splitConformalRank n α - 1 < n := by
  have hlo : 1 ≤ splitConformalRank n α := one_le_splitConformalRank n hα_hi
  have hhi : splitConformalRank n α ≤ n := splitConformalRank_le n hα_lo
  omega

/-- Split conformal empirical quantile threshold: the `⌈(n + 1)(1 - α)⌉`-th smallest calibration
nonconformity score (0-indexed at `splitConformalRank n α - 1`) via `TauCeti.orderStatistic`. -/
noncomputable def empiricalQuantileThreshold {n : ℕ} (_hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) (s : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic
    ⟨splitConformalRank n α - 1, splitConformalRank_sub_one_lt hα_lo hα_hi⟩ s

/-- Definitional formula for `empiricalQuantileThreshold`. -/
theorem empiricalQuantileThreshold_def {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) (s : Fin n → ℝ) :
    empiricalQuantileThreshold hn hα_lo hα_hi s =
      TauCeti.orderStatistic
        ⟨splitConformalRank n α - 1, splitConformalRank_sub_one_lt hα_lo hα_hi⟩ s := (rfl)

/-- Borel measurability of `empiricalQuantileThreshold` directly from
`TauCeti.measurable_orderStatistic`. -/
@[fun_prop]
theorem measurable_empiricalQuantileThreshold {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) :
    Measurable (empiricalQuantileThreshold hn hα_lo hα_hi) :=
  TauCeti.measurable_orderStatistic _

/-- Nonnegativity of `empiricalQuantileThreshold` when all calibration scores are nonnegative. -/
theorem empiricalQuantileThreshold_nonneg {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ empiricalQuantileThreshold hn hα_lo hα_hi s := by
  rw [empiricalQuantileThreshold_def, TauCeti.orderStatistic_def]
  exact hs _

private lemma sum_miscoverageLoss_eq_card_sub {m : ℕ} (s : Fin m → ℝ) (ρ : ℝ) :
    ∑ i : Fin m, miscoverageLoss (s i) ρ =
      (m : ℝ) - ((Finset.univ.filter fun i ↦ s i ≤ ρ).card : ℝ) := by
  have hsum : ∑ i : Fin m, miscoverageLoss (s i) ρ =
      ((Finset.univ.filter fun i ↦ ρ < s i).card : ℝ) := by
    simp [miscoverageLoss_def, Finset.sum_boole]
  have hpart : (Finset.univ.filter fun i : Fin m ↦ s i ≤ ρ).card +
      (Finset.univ.filter fun i : Fin m ↦ ρ < s i).card = m := by
    have hcompl : (Finset.univ.filter fun i : Fin m ↦ ρ < s i) =
        (Finset.univ.filter fun i : Fin m ↦ ¬ s i ≤ ρ) := by
      ext i; simp [not_le]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [hsum]
  have hpartR : ((Finset.univ.filter fun i : Fin m ↦ s i ≤ ρ).card : ℝ) +
      ((Finset.univ.filter fun i : Fin m ↦ ρ < s i).card : ℝ) = (m : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- Exact order-statistic equivalence for the split conformal CRC criterion:
`crcRiskUpper (fun i ↦ miscoverageLoss (s i)) 1 ρ ≤ α` holds if and only if
`empiricalQuantileThreshold hn hα_lo hα_hi s ≤ ρ`. -/
theorem crcRiskUpper_miscoverageLoss_le_iff {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) (s : Fin n → ℝ) (ρ : ℝ) :
    crcRiskUpper (fun i ↦ miscoverageLoss (s i)) 1 ρ ≤ α ↔
      empiricalQuantileThreshold hn hα_lo hα_hi s ≤ ρ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [crcRiskUpper_eq_sum_add_div hn, div_le_iff₀ hn1, sum_miscoverageLoss_eq_card_sub]
  rw [empiricalQuantileThreshold_def, TauCeti.orderStatistic_le_iff]
  have hrank_pos : 1 ≤ splitConformalRank n α := one_le_splitConformalRank n hα_hi
  have hiff_real : ((n : ℝ) - ((Finset.univ.filter fun i ↦ s i ≤ ρ).card : ℝ)) + 1 ≤
      α * ((n : ℝ) + 1) ↔
      ((n : ℝ) + 1) * (1 - α) ≤ ((Finset.univ.filter fun i ↦ s i ≤ ρ).card : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hiff_real, ← Nat.ceil_le, ← splitConformalRank_def]
  dsimp only
  omega

/-- Whenever `I` contains `[empiricalQuantileThreshold hn hα_lo hα_hi s, ∞)`, the CRC feasible set
for miscoverage losses is exactly `[empiricalQuantileThreshold hn hα_lo hα_hi s, ∞)`. -/
theorem crcFeasibleSet_miscoverageLoss_eq_Ici {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) {I : Set ℝ} {s : Fin n → ℝ}
    (hI : Ici (empiricalQuantileThreshold hn hα_lo hα_hi s) ⊆ I) :
    crcFeasibleSet I (fun i ↦ miscoverageLoss (s i)) 1 α =
      Ici (empiricalQuantileThreshold hn hα_lo hα_hi s) := by
  ext ρ
  simp only [mem_crcFeasibleSet_iff, crcRiskUpper_miscoverageLoss_le_iff hn hα_lo hα_hi, mem_Ici]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hI h, h⟩⟩

/-- Exact identification of `crcThreshold` with `empiricalQuantileThreshold` for miscoverage losses
whenever `I` contains `[empiricalQuantileThreshold hn hα_lo hα_hi s, ∞)` (in particular for
`I = Set.univ`, and for `I = Ici 0` when all calibration scores are nonnegative). -/
theorem crcThreshold_miscoverageLoss_eq_empiricalQuantile {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) {I : Set ℝ} {s : Fin n → ℝ}
    (hI : Ici (empiricalQuantileThreshold hn hα_lo hα_hi s) ⊆ I) :
    crcThreshold I (fun i ↦ miscoverageLoss (s i)) 1 α =
      empiricalQuantileThreshold hn hα_lo hα_hi s := by
  rw [crcThreshold_def, crcFeasibleSet_miscoverageLoss_eq_Ici hn hα_lo hα_hi hI, csInf_Ici]

/-- Exact order-statistic equivalence for the `(n + 1)`-sample augmented empirical risk of
miscoverage losses: `augmentedEmpiricalRisk (fun i ↦ miscoverageLoss (s i)) ρ ≤ α` holds if and
only if the `(splitConformalRank n α - 1)`-th order statistic of `s : Fin (n + 1) → ℝ` is at
most `ρ`. -/
theorem augmentedEmpiricalRisk_miscoverageLoss_le_iff {n : ℕ} {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) (s : Fin (n + 1) → ℝ) (ρ : ℝ) :
    augmentedEmpiricalRisk (fun i ↦ miscoverageLoss (s i)) ρ ≤ α ↔
      TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.lt_succ_of_lt (splitConformalRank_sub_one_lt hα_lo hα_hi)⟩ s ≤ ρ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [augmentedEmpiricalRisk_def, div_le_iff₀ hn1, sum_miscoverageLoss_eq_card_sub]
  rw [TauCeti.orderStatistic_le_iff]
  have hrank_pos : 1 ≤ splitConformalRank n α := one_le_splitConformalRank n hα_hi
  have hiff_real : ((n + 1 : ℕ) : ℝ) - ((Finset.univ.filter fun i ↦ s i ≤ ρ).card : ℝ) ≤
      α * ((n : ℝ) + 1) ↔
      ((n : ℝ) + 1) * (1 - α) ≤ ((Finset.univ.filter fun i ↦ s i ≤ ρ).card : ℝ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [hiff_real, ← Nat.ceil_le, ← splitConformalRank_def]
  change splitConformalRank n α ≤ (Finset.univ.filter fun i ↦ s i ≤ ρ).card ↔
    splitConformalRank n α - 1 < (Finset.univ.filter fun i ↦ s i ≤ ρ).card
  omega

/-- Closed-form identification of `crcOracleThreshold (Ici c)` for miscoverage losses as the
maximum of `c` and the `(splitConformalRank n α - 1)`-th order statistic of the `n + 1` scores. -/
theorem crcOracleThreshold_Ici_miscoverageLoss {n : ℕ} {α : ℝ}
    (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) (c : ℝ) (s : Fin (n + 1) → ℝ) :
    crcOracleThreshold (Ici c) (fun i ↦ miscoverageLoss (s i)) α =
      max c (TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.lt_succ_of_lt (splitConformalRank_sub_one_lt hα_lo hα_hi)⟩ s) := by
  rw [crcOracleThreshold_def]
  have hset : {ρ ∈ Ici c | augmentedEmpiricalRisk (fun i ↦ miscoverageLoss (s i)) ρ ≤ α} =
      Ici (max c (TauCeti.orderStatistic ⟨splitConformalRank n α - 1,
        Nat.lt_succ_of_lt (splitConformalRank_sub_one_lt hα_lo hα_hi)⟩ s)) := by
    ext ρ
    simp only [mem_ofPred_eq, mem_Ici, max_le_iff,
      augmentedEmpiricalRisk_miscoverageLoss_le_iff hα_lo hα_hi]
  rw [hset, csInf_Ici]

/-- Measurability-clean Split Conformal Prediction coverage guarantee for nonnegative exchangeable
nonconformity scores calibrated via `crcThreshold (Ici 0)`. -/
theorem splitConformal_coverage_ge_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Fin (n + 1) → ℝ} (hS_exch : IsExchangeable S μ) (hS_meas : Measurable S)
    (hS_nonneg : ∀ ω i, 0 ≤ S ω i)
    {α : ℝ} (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) :
    1 - α ≤ μ.real {ω | S ω (Fin.last n) ≤
      crcThreshold (Ici 0) (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α} := by
  have hq_nonneg : ∀ ω, 0 ≤ empiricalQuantileThreshold hn hα_lo hα_hi
      (fun i : Fin n ↦ S ω i.castSucc) := fun ω ↦
    empiricalQuantileThreshold_nonneg hn hα_lo hα_hi fun i ↦ hS_nonneg ω i.castSucc
  have hfeas_eq : ∀ ω,
      crcFeasibleSet (Ici 0) (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α =
        Ici (empiricalQuantileThreshold hn hα_lo hα_hi (fun i : Fin n ↦ S ω i.castSucc)) :=
    fun ω ↦ crcFeasibleSet_miscoverageLoss_eq_Ici hn hα_lo hα_hi (Ici_subset_Ici.mpr (hq_nonneg ω))
  have hthresh_eq : ∀ ω,
      crcThreshold (Ici 0) (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α =
        empiricalQuantileThreshold hn hα_lo hα_hi (fun i : Fin n ↦ S ω i.castSucc) :=
    fun ω ↦ crcThreshold_miscoverageLoss_eq_empiricalQuantile hn hα_lo hα_hi
      (Ici_subset_Ici.mpr (hq_nonneg ω))
  have hne : ∀ ω, (crcFeasibleSet (Ici 0)
      (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α).Nonempty := by
    intro ω; rw [hfeas_eq ω]; exact nonempty_Ici
  have hcal_meas : Measurable (fun ω ↦
      empiricalQuantileThreshold hn hα_lo hα_hi (fun i : Fin n ↦ S ω i.castSucc)) :=
    (measurable_empiricalQuantileThreshold hn hα_lo hα_hi).comp
      (Measurable.of_eval fun i : Fin n ↦ (measurable_pi_apply i.castSucc).comp hS_meas)
  have hlast_meas : Measurable (fun ω ↦ S ω (Fin.last n)) :=
    (measurable_pi_apply (Fin.last n)).comp hS_meas
  have hmeas_event : MeasurableSet {ω |
      crcThreshold (Ici 0) (fun i : Fin n ↦ miscoverageLoss (S ω i.castSucc)) 1 α <
        S ω (Fin.last n)} := by
    simp_rw [hthresh_eq]
    exact measurableSet_lt hcal_meas hlast_meas
  have hora_meas_map : Measurable (fun zs : Fin (n + 1) → ℝ ↦
      crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (zs i)) α) := by
    simp_rw [crcOracleThreshold_Ici_miscoverageLoss hα_lo hα_hi]
    exact measurable_const.max (TauCeti.measurable_orderStatistic _)
  have hora_set_meas : MeasurableSet {zs : Fin (n + 1) → ℝ |
      crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (zs i)) α < zs (Fin.last n)} :=
    measurableSet_lt hora_meas_map (measurable_pi_apply (Fin.last n))
  have hmeas_oracle_fun : Measurable (fun zs : Fin (n + 1) → ℝ ↦
      miscoverageLoss (zs (Fin.last n))
        (crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (zs i)) α)) := by
    have heq : (fun zs : Fin (n + 1) → ℝ ↦
        miscoverageLoss (zs (Fin.last n))
          (crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (zs i)) α)) =
        Set.indicator {zs : Fin (n + 1) → ℝ |
          crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (zs i)) α < zs (Fin.last n)}
          (fun _ ↦ (1 : ℝ)) := by
      funext zs
      exact miscoverageLoss_eq_indicator (fun v : Fin (n + 1) → ℝ ↦ v (Fin.last n))
        (fun v ↦ crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (v i)) α) zs
    rw [heq]
    exact measurable_const.indicator hora_set_meas
  have hint_oracle : Integrable (fun ω ↦
      miscoverageLoss (S ω (Fin.last n))
        (crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (S ω i)) α)) μ := by
    simp_rw [miscoverageLoss_eq_indicator (fun ω ↦ S ω (Fin.last n))
      (fun ω ↦ crcOracleThreshold (Ici 0) (fun i ↦ miscoverageLoss (S ω i)) α)]
    exact (integrable_const (1 : ℝ)).indicator (hora_set_meas.preimage hS_meas)
  exact splitConformal_coverage_ge hn hS_exch hS_meas.aemeasurable bddBelow_Ici
    hne hmeas_event hmeas_oracle_fun.aestronglyMeasurable hint_oracle

private noncomputable def posLift (x : ℝ) : ℝ :=
  if 0 ≤ x then x + 1 else (1 + |x|)⁻¹

private lemma posLift_nonneg (x : ℝ) : 0 ≤ posLift x := by
  unfold posLift
  split_ifs with hx
  · linarith
  · positivity

private lemma posLift_strictMono : StrictMono posLift := by
  intro x y hxy
  unfold posLift
  split_ifs with hx hy hy
  · linarith
  · linarith
  · have hpos : 0 < |x| := abs_pos.mpr (by linarith)
    have hlt1 : (1 + |x|)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  · have habs : |y| < |x| := by
      rw [abs_of_neg (not_le.mp hx), abs_of_neg (not_le.mp hy)]
      linarith
    exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma continuous_posLift : Continuous posLift := by
  unfold posLift
  refine Continuous.if_le (by fun_prop) (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)
    continuous_const continuous_id ?_
  intro x hx
  simp [← hx]

/-- **Measurability-clean Split Conformal Prediction Coverage Theorem**: for any measurable
exchangeable family of real nonconformity scores `S : Ω → Fin (n + 1) → ℝ` (`0 < n`) and any
level `α` with `1 / (n + 1) ≤ α < 1`, the test score `S ω (Fin.last n)` falls at or below the
empirical quantile threshold `empiricalQuantileThreshold hn hα_lo hα_hi (S ω ∘ Fin.castSucc)` with
probability at least `1 - α`. -/
theorem splitConformal_coverage_ge_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Fin (n + 1) → ℝ} (hS_exch : IsExchangeable S μ) (hS_meas : Measurable S)
    {α : ℝ} (hα_lo : 1 / ((n : ℝ) + 1) ≤ α) (hα_hi : α < 1) :
    1 - α ≤ μ.real {ω | S ω (Fin.last n) ≤
      empiricalQuantileThreshold hn hα_lo hα_hi (fun i : Fin n ↦ S ω i.castSucc)} := by
  let S' : Ω → Fin (n + 1) → ℝ := fun ω i ↦ posLift (S ω i)
  have hlift_meas : Measurable posLift := continuous_posLift.measurable
  have hvec_meas : Measurable (fun x : Fin (n + 1) → ℝ ↦ fun i ↦ posLift (x i)) :=
    Measurable.of_eval fun i ↦ hlift_meas.comp (measurable_pi_apply i)
  have hS'_meas : Measurable S' := hvec_meas.comp hS_meas
  have hS'_exch : IsExchangeable S' μ := by
    rw [isExchangeable_iff]
    intro σ
    have hcomp : (fun ω j ↦ S' ω (σ j)) =
        (fun x : Fin (n + 1) → ℝ ↦ fun i ↦ posLift (x i)) ∘ (fun ω j ↦ S ω (σ j)) := rfl
    have hperm_meas : Measurable (fun ω j ↦ S ω (σ j)) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply (σ j)).comp hS_meas
    rw [hcomp, ← Measure.map_map hvec_meas hperm_meas, hS_exch.map_comp_perm σ,
      Measure.map_map hvec_meas hS_meas]
    rfl
  have hcov := splitConformal_coverage_ge_nonneg hn hS'_exch hS'_meas
    (fun ω i ↦ posLift_nonneg (S ω i)) hα_lo hα_hi
  have hevent : {ω | S' ω (Fin.last n) ≤
      crcThreshold (Ici 0) (fun i : Fin n ↦ miscoverageLoss (S' ω i.castSucc)) 1 α} =
      {ω | S ω (Fin.last n) ≤
        empiricalQuantileThreshold hn hα_lo hα_hi (fun i : Fin n ↦ S ω i.castSucc)} := by
    ext ω
    have hq_nonneg : 0 ≤ empiricalQuantileThreshold hn hα_lo hα_hi
        (fun i : Fin n ↦ S' ω i.castSucc) :=
      empiricalQuantileThreshold_nonneg hn hα_lo hα_hi fun i ↦ posLift_nonneg (S ω i.castSucc)
    rw [mem_ofPred_eq, mem_ofPred_eq,
      crcThreshold_miscoverageLoss_eq_empiricalQuantile hn hα_lo hα_hi
        (Ici_subset_Ici.mpr hq_nonneg)]
    rw [empiricalQuantileThreshold_def, empiricalQuantileThreshold_def]
    change posLift (S ω (Fin.last n)) ≤
      TauCeti.orderStatistic _ (posLift ∘ fun i : Fin n ↦ S ω i.castSucc) ↔ _
    rw [TauCeti.orderStatistic_comp_of_monotone posLift posLift_strictMono.monotone]
    exact posLift_strictMono.le_iff_le
  rwa [← hevent]

end SplitConformal

/-! ### Nontrivial Witnesses and Tightness -/

section Witnesses

/-- Nontrivial 2-sample (`n = 1`) deterministic witness illustrating exactness of the CRC
threshold and the leave-one-out inequality: for `L = ![miscoverageLoss 1, miscoverageLoss 3]`,
`I = Ici 0`, `β = 1`, `α = 1 / 2`, we have `crcThreshold I (L ∘ castSucc) 1 (1/2) = 1`,
`crcOracleThreshold I L (1/2) = 1`, and `augmentedEmpiricalRisk L 1 = 1/2`. -/
private theorem exists_crc_tight_witness :
    let L : Fin 2 → ℝ → ℝ := ![miscoverageLoss 1, miscoverageLoss 3]
    crcThreshold (Ici 0) (fun i : Fin 1 ↦ L i.castSucc) 1 (1 / 2) = 1 ∧
      crcOracleThreshold (Ici 0) L (1 / 2) = 1 ∧
      augmentedEmpiricalRisk L 1 = 1 / 2 := by
  intro L
  have hL0 : ∀ ρ, L 0 ρ = miscoverageLoss 1 ρ := fun _ ↦ rfl
  have hL1 : ∀ ρ, L 1 ρ = miscoverageLoss 3 ρ := fun _ ↦ rfl
  have hfeas_cal : crcFeasibleSet (Ici 0) (fun i : Fin 1 ↦ L i.castSucc) 1 (1 / 2) = Ici 1 := by
    ext ρ
    simp only [mem_crcFeasibleSet_iff, mem_Ici, crcRiskUpper_eq_sum_add_div Nat.one_pos,
      Fin.sum_univ_one, Nat.cast_one]
    have h0 : L (0 : Fin 1).castSucc ρ = miscoverageLoss 1 ρ := rfl
    rw [h0]
    by_cases h : 1 ≤ ρ
    · rw [miscoverageLoss_of_le h]
      exact ⟨fun _ ↦ h, fun _ ↦ ⟨by linarith, by norm_num⟩⟩
    · push Not at h
      rw [miscoverageLoss_of_gt h]
      exact ⟨fun ⟨_, h'⟩ ↦ by linarith, fun h' ↦ by linarith⟩
  have hfeas_ora : {ρ ∈ Ici (0 : ℝ) | augmentedEmpiricalRisk L ρ ≤ 1 / 2} = Ici 1 := by
    ext ρ
    simp only [mem_ofPred_eq, mem_Ici, augmentedEmpiricalRisk_def, Nat.cast_one]
    rw [Fin.sum_univ_two, hL0, hL1]
    by_cases h1 : 1 ≤ ρ
    · rw [miscoverageLoss_of_le h1]
      have h3 : miscoverageLoss 3 ρ ≤ 1 := miscoverageLoss_le_one 3 ρ
      exact ⟨fun _ ↦ h1, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · push Not at h1
      have h3 : ρ < 3 := by linarith
      rw [miscoverageLoss_of_gt h1, miscoverageLoss_of_gt h3]
      exact ⟨fun ⟨_, h'⟩ ↦ by linarith, fun h' ↦ by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [crcThreshold_def, hfeas_cal, csInf_Ici]
  · rw [crcOracleThreshold_def, hfeas_ora, csInf_Ici]
  · rw [augmentedEmpiricalRisk_def, Fin.sum_univ_two, hL0, hL1]
    rw [miscoverageLoss_of_le le_rfl, miscoverageLoss_of_gt (by norm_num : (1 : ℝ) < 3)]
    norm_num

/-- Concrete 2-sample (`n = 1`) exchangeable probability-space witness on `Bool` with the uniform
measure swapping `(1, 3)` and `(3, 1)`: all hypotheses of
`splitConformal_coverage_ge_of_measurable` and `splitConformal_coverage_ge_nonneg` are jointly
satisfied on a non-degenerate exchangeable distribution, and the coverage probability equals
`1 - α = 1 / 2` with exact tightness. -/
private theorem exists_splitConformal_exchangeable_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (S : Bool → Fin 2 → ℝ),
      IsExchangeable S μ ∧
      Measurable S ∧
      (∀ b i, 0 ≤ S b i) ∧
      S false ≠ S true ∧
      μ.real {b | S b (Fin.last 1) ≤
        empiricalQuantileThreshold Nat.one_pos
          (by norm_num : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
          (fun i : Fin 1 ↦ S b i.castSucc)} = 1 / 2 := by
  let μ : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac false) + ((1 / 2 : ℝ≥0∞) • Measure.dirac true)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1
  let S : Bool → Fin 2 → ℝ := fun b ↦ if b then ![3, 1] else ![1, 3]
  have hS_meas : Measurable S := measurable_of_countable S
  have hnot_map : Measure.map Bool.not μ = μ := by
    have hnot_meas : Measurable Bool.not := measurable_of_countable Bool.not
    ext s hs
    rw [Measure.map_apply hnot_meas hs]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (hnot_meas hs), Measure.dirac_apply' _ hs]
    have hf : (Bool.not ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) false = s.indicator 1 true := by
      by_cases ht : true ∈ s <;> simp [ht]
    have ht : (Bool.not ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) true = s.indicator 1 false := by
      by_cases hf' : false ∈ s <;> simp [hf']
    rw [hf, ht, add_comm]
  have hS_exch : IsExchangeable S μ := by
    rw [isExchangeable_iff]
    intro σ
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        have hlt := (σ 1).isLt
        omega
      have hσ : (fun b i ↦ S b (σ i)) = S := by
        funext b i
        fin_cases i
        · simp [h0]
        · simp [h1]
      rw [hσ]
    · have h0' : σ 0 = 1 := by
        have hlt := (σ 0).isLt
        ext; omega
      have h1' : σ 1 = 0 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0'] at hne
        have hlt := (σ 1).isLt
        ext; omega
      have hσ : (fun b i ↦ S b (σ i)) = S ∘ Bool.not := by
        funext b i
        cases b <;> fin_cases i <;> simp [S, h0', h1']
      rw [hσ, ← Measure.map_map hS_meas (measurable_of_countable Bool.not), hnot_map]
  have hS_nonneg : ∀ b i, 0 ≤ S b i := by
    intro b i
    cases b <;> fin_cases i <;> norm_num [S]
  have hS_ne : S false ≠ S true := by
    intro h
    have h0 := congrFun h 0
    norm_num [S] at h0
  have hα_lo : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) := by norm_num
  have hα_hi : (1 / 2 : ℝ) < 1 := by norm_num
  have hq : ∀ s : Fin 1 → ℝ, empiricalQuantileThreshold Nat.one_pos hα_lo hα_hi s = s 0 := by
    intro s
    rw [empiricalQuantileThreshold_def, TauCeti.orderStatistic_def]
    congr 1
    exact Subsingleton.elim _ _
  have hevent : {b : Bool | S b (Fin.last 1) ≤
      empiricalQuantileThreshold Nat.one_pos hα_lo hα_hi (fun i : Fin 1 ↦ S b i.castSucc)} =
      {true} := by
    ext b
    rw [mem_ofPred_eq, mem_singleton_iff, hq]
    cases b <;> norm_num [S]
  have hcov : μ.real {b | S b (Fin.last 1) ≤
      empiricalQuantileThreshold Nat.one_pos hα_lo hα_hi (fun i : Fin 1 ↦ S b i.castSucc)} =
      1 / 2 := by
    rw [hevent, measureReal_def]
    simp [μ]
  exact ⟨μ, hprob, S, hS_exch, hS_meas, hS_nonneg, hS_ne, hcov⟩

end Witnesses

end PaperLib.Statistics.ConformalRiskControl
