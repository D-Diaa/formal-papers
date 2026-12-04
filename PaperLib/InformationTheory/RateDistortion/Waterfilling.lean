module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reverse Waterfilling Rate-Distortion Function and AM--GM Coordinate-Scaling Gap

Foundational definitions and algebraic/analytic properties for parallel Gaussian reverse
waterfilling and high-rate coordinate-scaling penalties, proved under standard Lean axioms:

1. **Reverse waterfilling threshold (`InformationTheory.waterfillingLevel`)**: existence and
   uniqueness (`InformationTheory.existsUnique_waterfillingLevel`) of the positive threshold
   $\tau > 0$ solving $\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$ in the
   active regime $0 < D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$, saturation
   $\tau = \max\{\max_i(\sigma^2 \lambda_i), D\}$ above the average variance, positivity, and
   high-rate simplification $\tau = D$ when $D < \min_i(\sigma^2 \lambda_i)$.
2. **Reverse waterfilling rate-distortion function (`InformationTheory.waterfillingRate`)**:
   $R_{\mathrm{WF}}(D, \sigma^2, \lambda) = \frac{1}{n} \sum_{i=0}^{n-1} \frac{1}{2}
   \log_2 \max\{1, \sigma^2 \lambda_i / \tau\}$, nonnegativity, vanishing above the average
   variance, invariance across positive solutions of the threshold equation, high-rate closed form
   `InformationTheory.highRateWaterfilling` (`waterfillingRate_eq_highRateWaterfilling`), and the
   convex-duality lower bounds `InformationTheory.waterfillingRate_le_of_sum_le` and
   `InformationTheory.waterfillingRate_le_of_nonneg_sum_le`.
3. **AM--GM coordinate-scaling rate penalty (`InformationTheory.amgmRateGap`)**:
   $\frac{1}{2} \log_2 \bigl((\frac{1}{n} \sum_{i=0}^{n-1} u_i^2) /
   (\prod_{i=0}^{n-1} u_i)^{2/n}\bigr) \ge 0$, equality characterization $u_0 = \cdots = u_{n-1}$,
   and concrete two-coordinate witnesses.

## Main declarations

- `InformationTheory.waterfillingLevel`, `InformationTheory.waterfillingLevel_def`,
  `InformationTheory.existsUnique_waterfillingLevel`, `InformationTheory.waterfillingLevel_nonneg`,
  `InformationTheory.waterfillingLevel_pos`, `InformationTheory.waterfillingLevel_eq_max_of_le`,
  `InformationTheory.waterfillingLevel_spec`, `InformationTheory.waterfillingLevel_eq_of_eq`,
  `InformationTheory.waterfillingLevel_lt_sup'`,
  `InformationTheory.waterfillingLevel_eq_of_forall_lt`,
  `InformationTheory.waterfillingLevel_sum_min_le`.
- `InformationTheory.waterfillingRate`, `InformationTheory.waterfillingRate_def`,
  `InformationTheory.waterfillingRate_nonneg`, `InformationTheory.waterfillingRate_eq_zero_of_le`,
  `InformationTheory.waterfillingRate_eq_of_eq`, `InformationTheory.highRateWaterfilling`,
  `InformationTheory.highRateWaterfilling_def`,
  `InformationTheory.waterfillingRate_eq_highRateWaterfilling`,
  `InformationTheory.waterfillingRate_le_of_nonneg_sum_le`,
  `InformationTheory.waterfillingRate_le_of_sum_le`,
  `InformationTheory.waterfillingLevel_witness_one_four`,
  `InformationTheory.waterfillingRate_witness_one_four_pos`.
- `InformationTheory.amgmRateGap`, `InformationTheory.amgmRateGap_def`,
  `InformationTheory.amgmRateGap_nonneg`, `InformationTheory.amgmRateGap_eq_zero_iff`,
  `InformationTheory.amgmRateGap_const`, `InformationTheory.amgmRateGap_const_two`,
  `InformationTheory.amgmRateGap_one_two_eq`, `InformationTheory.amgmRateGap_one_two_pos`.
-/

@[expose] public section

open Finset

noncomputable section

namespace InformationTheory

/-! ### Reverse waterfilling threshold and rate-distortion function -/

section Waterfilling

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

private lemma logb_two_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x :=
  div_pos (Real.log_pos hx) log_two_pos

private lemma sum_min_strictMonoOn_Iic_sup {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    {τ₁ τ₂ : ℝ} (hlt : τ₁ < τ₂)
    (hτ₁ : τ₁ < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v) :
    (∑ i : Fin n, min (v i) τ₁) / (n : ℝ) < (∑ i : Fin n, min (v i) τ₂) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine div_lt_div_of_pos_right ?_ hn_pos
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v
  refine Finset.sum_lt_sum (fun i _ ↦ min_le_min_left (v i) hlt.le) ⟨i₀, Finset.mem_univ _, ?_⟩
  rw [← hi₀, min_eq_right hτ₁.le]
  exact lt_min hτ₁ hlt

/-- **Existence and uniqueness of the active waterfilling threshold**: for $n \ge 1$,
$\sigma^2 > 0$, $\lambda_i \ge 0$, and $0 < D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$,
there exists a unique $\tau > 0$ such that
$\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$. -/
theorem existsUnique_waterfillingLevel {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hlam : ∀ i, 0 ≤ lam i) (hD_pos : 0 < D)
    (hD_lt : D < (∑ i : Fin n, σSq * lam i) / (n : ℝ)) :
    ∃! τ : ℝ, 0 < τ ∧ (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D := by
  let v : Fin n → ℝ := fun i ↦ σSq * lam i
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ mul_nonneg hσ.le (hlam i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne v
  have hv_le_M : ∀ i, v i ≤ M := fun i ↦ Finset.le_sup' v (Finset.mem_univ i)
  obtain ⟨i₀, _, _⟩ := Finset.exists_mem_eq_sup' hne v
  have hM_nonneg : 0 ≤ M := le_trans (hv_nonneg i₀) (hv_le_M i₀)
  let f : ℝ → ℝ := fun τ ↦ (∑ i : Fin n, min (v i) τ) / (n : ℝ)
  have hf_cont : Continuous f := by fun_prop
  have hf_zero : f 0 = 0 := by
    simp [f, min_eq_right (hv_nonneg _)]
  have hf_M : f M = (∑ i : Fin n, v i) / (n : ℝ) := by
    simp [f, min_eq_left (hv_le_M _)]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
    intermediate_value_Icc hM_nonneg hf_cont.continuousOn
      ⟨hf_zero ▸ hD_pos.le, hf_M ▸ hD_lt.le⟩
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 fun h ↦ by
    rw [← h, hf_zero] at hτ_eq
    exact hD_pos.ne hτ_eq
  have hlt_M : ∀ τ' : ℝ, f τ' = D → τ' < M := fun τ' hτ' ↦ by
    by_contra! hM_le
    have hf_eq_M : f τ' = f M := by
      simp [f, min_eq_left (le_trans (hv_le_M _) hM_le), min_eq_left (hv_le_M _)]
    linarith [hf_M]
  refine ⟨τ, ⟨hτ_pos, hτ_eq⟩, fun τ' ⟨_, hτ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · exact absurd (hτ'_eq.trans hτ_eq.symm)
      (sum_min_strictMonoOn_Iic_sup hn v hlt (hlt_M τ' hτ'_eq)).ne
  · rfl
  · exact absurd (hτ_eq.trans hτ'_eq.symm)
      (sum_min_strictMonoOn_Iic_sup hn v hgt (hlt_M τ hτ_eq)).ne

/-- Reverse waterfilling threshold $\tau$ for $n$ parallel Gaussian channels with base variance
$\sigma^2 > 0$, eigenvalue weights $\lambda_0, \ldots, \lambda_{n-1} \ge 0$, and target average
distortion $D > 0$. When $\frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i \le D$, all channels are
inactive and $\tau = \max\{\max_i(\sigma^2 \lambda_i), D\}$; when
$D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$, $\tau > 0$ is the unique root of
$\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$. Outside the standing domain
($n = 0$, $\sigma^2 \le 0$, $D \le 0$, or some $\lambda_i < 0$), it defaults to `0`. -/
noncomputable def waterfillingLevel {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < σSq ∧ 0 < D ∧ ∀ i, 0 ≤ lam i then
    let M : ℝ := Finset.univ.sup' ⟨⟨0, h.1⟩, Finset.mem_univ _⟩ (fun i ↦ σSq * lam i)
    if (∑ i : Fin n, σSq * lam i) / (n : ℝ) ≤ D then
      max M D
    else
      Classical.epsilon fun τ : ℝ ↦
        0 < τ ∧ (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D
  else
    0

/-- Definitional unfolding of `InformationTheory.waterfillingLevel`. -/
theorem waterfillingLevel_def {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) :
    waterfillingLevel σSq D lam =
      if h : 0 < n ∧ 0 < σSq ∧ 0 < D ∧ ∀ i, 0 ≤ lam i then
        let M : ℝ := Finset.univ.sup' ⟨⟨0, h.1⟩, Finset.mem_univ _⟩ (fun i ↦ σSq * lam i)
        if (∑ i : Fin n, σSq * lam i) / (n : ℝ) ≤ D then
          max M D
        else
          Classical.epsilon fun τ : ℝ ↦
            0 < τ ∧ (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D
      else
        0 := rfl

/-- The reverse waterfilling threshold is strictly positive whenever $n \ge 1$, $\sigma^2 > 0$,
$D > 0$, and $\lambda_i \ge 0$ for all $i$. -/
theorem waterfillingLevel_pos {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i) :
    0 < waterfillingLevel σSq D lam := by
  rw [waterfillingLevel_def, dite_eq_left ⟨hn, hσ, hD, hlam⟩]
  split_ifs with hle
  · exact lt_of_lt_of_le hD (le_max_right _ _)
  · exact (Classical.epsilon_spec
      (existsUnique_waterfillingLevel hn hσ hlam hD (lt_of_not_ge hle)).exists).1

/-- The reverse waterfilling threshold is always nonnegative. -/
theorem waterfillingLevel_nonneg {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) :
    0 ≤ waterfillingLevel σSq D lam := by
  by_cases h : 0 < n ∧ 0 < σSq ∧ 0 < D ∧ ∀ i, 0 ≤ lam i
  · exact (waterfillingLevel_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · simp [waterfillingLevel_def, h]

/-- In the inactive regime $\frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i \le D$, the
waterfilling threshold equals $\max\{\max_i(\sigma^2 \lambda_i), D\}$. -/
theorem waterfillingLevel_eq_max_of_le {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hle : (∑ i : Fin n, σSq * lam i) / (n : ℝ) ≤ D) :
    waterfillingLevel σSq D lam =
      max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ σSq * lam i)) D := by
  rw [waterfillingLevel_def, dite_eq_left ⟨hn, hσ, hD, hlam⟩, ite_eq_left hle]

/-- In the active regime $D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$, the
waterfilling threshold $\tau = \mathrm{waterfillingLevel}(\sigma^2, D, \lambda)$ satisfies
$\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$. -/
theorem waterfillingLevel_spec {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hD_lt : D < (∑ i : Fin n, σSq * lam i) / (n : ℝ)) :
    (∑ i : Fin n, min (σSq * lam i) (waterfillingLevel σSq D lam)) / (n : ℝ) = D := by
  rw [waterfillingLevel_def, dite_eq_left ⟨hn, hσ, hD, hlam⟩, ite_eq_right (not_le_of_gt hD_lt)]
  exact (Classical.epsilon_spec
    (existsUnique_waterfillingLevel hn hσ hlam hD hD_lt).exists).2

/-- Any positive $\tau$ solving $\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$
in the active regime $D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$ equals
`waterfillingLevel σSq D lam`. -/
theorem waterfillingLevel_eq_of_eq {n : ℕ} {σSq D τ : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hD_lt : D < (∑ i : Fin n, σSq * lam i) / (n : ℝ))
    (hτ_pos : 0 < τ) (hτ_eq : (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D) :
    waterfillingLevel σSq D lam = τ :=
  (existsUnique_waterfillingLevel hn hσ hlam hD hD_lt).unique
    ⟨waterfillingLevel_pos hn hσ hD hlam, waterfillingLevel_spec hn hσ hD hlam hD_lt⟩
    ⟨hτ_pos, hτ_eq⟩

/-- In the active regime $D < \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$, the
waterfilling threshold is strictly below $\max_i(\sigma^2 \lambda_i)$. -/
theorem waterfillingLevel_lt_sup' {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hD_lt : D < (∑ i : Fin n, σSq * lam i) / (n : ℝ)) :
    waterfillingLevel σSq D lam <
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ σSq * lam i) := by
  by_contra! hM_le
  have hmin : ∀ i : Fin n,
      min (σSq * lam i) (waterfillingLevel σSq D lam) = σSq * lam i := fun i ↦ min_eq_left
    (le_trans (Finset.le_sup' (fun j ↦ σSq * lam j) (Finset.mem_univ i)) hM_le)
  have hspec := waterfillingLevel_spec hn hσ hD hlam hD_lt
  simp only [hmin] at hspec
  linarith

/-- In the high-rate regime where $D < \sigma^2 \lambda_i$ for all $i$, the waterfilling
threshold equals $D$. -/
@[simp, grind =]
theorem waterfillingLevel_eq_of_forall_lt {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hHR : ∀ i : Fin n, D < σSq * lam i) :
    waterfillingLevel σSq D lam = D := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_lt : D < (∑ i : Fin n, σSq * lam i) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    have hsum : ∑ _ : Fin n, D < ∑ i : Fin n, σSq * lam i :=
      Finset.sum_lt_sum (fun i _ ↦ (hHR i).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hHR _⟩
    simpa [mul_comm] using hsum
  refine waterfillingLevel_eq_of_eq hn hσ hD hlam hD_lt hD ?_
  have hmin : ∀ i : Fin n, min (σSq * lam i) D = D := fun i ↦ min_eq_right (hHR i).le
  simp [hmin, hn_pos.ne']

/-- Across both active and inactive regimes, the clipped average distortion at
`waterfillingLevel σSq D lam` never exceeds $D$. -/
theorem waterfillingLevel_sum_min_le {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i) :
    (∑ i : Fin n, min (σSq * lam i) (waterfillingLevel σSq D lam)) / (n : ℝ) ≤ D := by
  rcases le_or_gt ((∑ i : Fin n, σSq * lam i) / (n : ℝ)) D with hle | hlt
  · rw [waterfillingLevel_eq_max_of_le hn hσ hD hlam hle]
    have hmin : ∀ i : Fin n,
        min (σSq * lam i)
          (max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ σSq * lam j)) D) =
          σSq * lam i := fun i ↦ min_eq_left
      (le_trans (Finset.le_sup' (fun j ↦ σSq * lam j) (Finset.mem_univ i)) (le_max_left _ _))
    simpa [hmin] using hle
  · exact (waterfillingLevel_spec hn hσ hD hlam hlt).le

/-- Reverse waterfilling rate-distortion function (in bits per source coordinate):
$R_{\mathrm{WF}}(D, \sigma^2, \lambda) = \frac{1}{n} \sum_{i=0}^{n-1} \frac{1}{2}
\log_2 \max\{1, \sigma^2 \lambda_i / \tau\}$, where $\tau = \mathrm{waterfillingLevel}(\sigma^2, D,
\lambda)$. -/
noncomputable def waterfillingRate {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n,
    2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / waterfillingLevel σSq D lam))) / (n : ℝ)

/-- Definitional unfolding of `InformationTheory.waterfillingRate`. -/
theorem waterfillingRate_def {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) :
    waterfillingRate σSq D lam =
      (∑ i : Fin n,
        2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / waterfillingLevel σSq D lam))) / (n : ℝ) :=
  rfl

/-- The reverse waterfilling rate-distortion function is always nonnegative. -/
theorem waterfillingRate_nonneg {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) :
    0 ≤ waterfillingRate σSq D lam := by
  rw [waterfillingRate_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg n)
  exact mul_nonneg (by norm_num) (logb_two_nonneg_of_one_le (le_max_left _ _))

/-- When $D \ge \frac{1}{n} \sum_{i=0}^{n-1} \sigma^2 \lambda_i$, the reverse waterfilling rate
vanishes: $R_{\mathrm{WF}}(D, \sigma^2, \lambda) = 0$. -/
@[simp, grind =]
theorem waterfillingRate_eq_zero_of_le {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hle : (∑ i : Fin n, σSq * lam i) / (n : ℝ) ≤ D) :
    waterfillingRate σSq D lam = 0 := by
  rw [waterfillingRate_def, waterfillingLevel_eq_max_of_le hn hσ hD hlam hle]
  set M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ σSq * lam i)
  have hMD_pos : 0 < max M D := lt_of_lt_of_le hD (le_max_right M D)
  have hterm : ∀ i : Fin n, max 1 (σSq * lam i / max M D) = 1 := fun i ↦ by
    refine max_eq_left ((div_le_one hMD_pos).mpr ?_)
    exact le_trans (Finset.le_sup' (fun j ↦ σSq * lam j) (Finset.mem_univ i)) (le_max_left M D)
  simp_rw [hterm]
  simp

/-- Any positive threshold $\tau > 0$ satisfying
$\frac{1}{n} \sum_{i=0}^{n-1} \min(\sigma^2 \lambda_i, \tau) = D$ computes
$R_{\mathrm{WF}}(D, \sigma^2, \lambda)$ directly. -/
theorem waterfillingRate_eq_of_eq {n : ℕ} {σSq D τ : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hτ_pos : 0 < τ) (hτ_eq : (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D) :
    waterfillingRate σSq D lam =
      (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / τ))) / (n : ℝ) := by
  rcases le_or_gt ((∑ i : Fin n, σSq * lam i) / (n : ℝ)) D with hle | hlt
  · rw [waterfillingRate_eq_zero_of_le hn hσ hD hlam hle]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_le : ∑ i : Fin n, σSq * lam i ≤ ∑ i : Fin n, min (σSq * lam i) τ := by
      have h1 : ∑ i : Fin n, σSq * lam i ≤ D * n := (div_le_iff₀ hn_pos).mp hle
      have h2 : ∑ i : Fin n, min (σSq * lam i) τ = D * n := (div_eq_iff hn_pos.ne').mp hτ_eq
      linarith
    have hdiff_zero : ∑ i : Fin n, (σSq * lam i - min (σSq * lam i) τ) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hle_sum : ∑ i : Fin n, min (σSq * lam i) τ ≤ ∑ i : Fin n, σSq * lam i :=
        Finset.sum_le_sum fun i _ ↦ min_le_left (σSq * lam i) τ
      linarith
    have hle_τ : ∀ i : Fin n, σSq * lam i ≤ τ := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (min_le_left (σSq * lam j) τ)).mp hdiff_zero i (Finset.mem_univ i)
      exact min_eq_left_iff.mp (sub_eq_zero.mp hi).symm
    have hterm : ∀ i : Fin n, max 1 (σSq * lam i / τ) = 1 := fun i ↦
      max_eq_left ((div_le_one hτ_pos).mpr (hle_τ i))
    simp [hterm]
  · rw [waterfillingRate_def, waterfillingLevel_eq_of_eq hn hσ hD hlam hlt hτ_pos hτ_eq]

/-- High-rate asymptotic closed form for reverse waterfilling:
$R_{\mathrm{HighRate}}(D, \sigma^2, \lambda) =
\frac{1}{2} \log_2 \Bigl(\frac{\sigma^2 (\prod_{i=0}^{n-1} \lambda_i)^{1/n}}{D}\Bigr)$. -/
noncomputable def highRateWaterfilling {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (σSq * (∏ i : Fin n, lam i) ^ ((1 : ℝ) / n) / D)

/-- Definitional unfolding of `InformationTheory.highRateWaterfilling`. -/
theorem highRateWaterfilling_def {n : ℕ} (σSq D : ℝ) (lam : Fin n → ℝ) :
    highRateWaterfilling σSq D lam =
      2⁻¹ * Real.logb 2 (σSq * (∏ i : Fin n, lam i) ^ ((1 : ℝ) / n) / D) := rfl

/-- **High-rate reduction**: when $0 < D < \sigma^2 \lambda_i$ for every $i$,
$R_{\mathrm{WF}}(D, \sigma^2, \lambda) = R_{\mathrm{HighRate}}(D, \sigma^2, \lambda)$. -/
theorem waterfillingRate_eq_highRateWaterfilling {n : ℕ} {σSq D : ℝ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hHR : ∀ i : Fin n, D < σSq * lam i) :
    waterfillingRate σSq D lam = highRateWaterfilling σSq D lam := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦
    pos_of_mul_pos_right (lt_trans hD (hHR i)) hσ.le
  have hterm : ∀ i : Fin n,
      max 1 (σSq * lam i / waterfillingLevel σSq D lam) = σSq * lam i / D := fun i ↦ by
    rw [waterfillingLevel_eq_of_forall_lt hn hσ hD hlam_nonneg hHR]
    exact max_eq_right ((one_lt_div hD).mpr (hHR i)).le
  rw [waterfillingRate_def, highRateWaterfilling_def]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_assoc]
  congr 1
  have hsum_log : (∑ i : Fin n, Real.logb 2 (σSq * lam i / D)) =
      Real.logb 2 (∏ i : Fin n, (σSq * lam i / D)) := by
    simp_rw [Real.logb, ← Finset.sum_div]
    rw [← Real.log_prod (f := fun i : Fin n ↦ σSq * lam i / D) fun i _ ↦
      (div_pos (mul_pos hσ (hlam_pos i)) hD).ne']
  rw [hsum_log]
  have hprod_eq : (∏ i : Fin n, (σSq * lam i / D)) =
      (σSq * (∏ i : Fin n, lam i) ^ ((1 : ℝ) / n) / D) ^ (n : ℝ) := by
    have hP_pos : 0 < ∏ i : Fin n, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    have hσD_pos : 0 < σSq / D := div_pos hσ hD
    have h1 : (∏ i : Fin n, (σSq * lam i / D)) = (σSq / D) ^ n * ∏ i : Fin n, lam i := by
      simp_rw [mul_div_right_comm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (σSq * (∏ i : Fin n, lam i) ^ ((1 : ℝ) / n) / D) ^ (n : ℝ) =
        (σSq / D) ^ n * ∏ i : Fin n, lam i := by
      rw [mul_div_right_comm, Real.mul_rpow hσD_pos.le (Real.rpow_nonneg hP_pos.le _),
        Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    exact h1.trans h2.symm
  rw [hprod_eq, Real.logb, Real.log_rpow (div_pos (mul_pos hσ
    (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hlam_pos i) _)) hD),
    mul_div_assoc, ← Real.logb, mul_div_cancel_left₀ _ hn_pos.ne']

private lemma pointwise_waterfilling_duality {v τ d : ℝ}
    (hτ : 0 < τ) (hd : 0 ≤ d) (hd0 : d = 0 → v = 0) :
    (min v τ - d) / τ ≤ Real.log (max 1 (v / d)) - Real.log (max 1 (v / τ)) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hv0 := hd0 rfl
    simp [hv0, min_eq_left hτ.le]
  rcases lt_or_ge τ v with hτv | hvτ
  · have hv_pos : 0 < v := lt_trans hτ hτv
    have hmax1 : Real.log (v / d) ≤ Real.log (max 1 (v / d)) :=
      Real.log_le_log (div_pos hv_pos hd_pos) (le_max_right _ _)
    have hmax2 : max 1 (v / τ) = v / τ := max_eq_right ((one_lt_div hτ).mpr hτv).le
    have hlog_eq : Real.log (v / d) - Real.log (v / τ) = Real.log (τ / d) := by
      rw [Real.log_div hv_pos.ne' hd_pos.ne', Real.log_div hv_pos.ne' hτ.ne',
        Real.log_div hτ.ne' hd_pos.ne']
      ring
    have hlog_ineq : 1 - (τ / d)⁻¹ ≤ Real.log (τ / d) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hτ hd_pos)
    have harith : (min v τ - d) / τ = 1 - (τ / d)⁻¹ := by
      rw [min_eq_right hτv.le, inv_div]
      field_simp [hτ.ne', hd_pos.ne']
    rw [hmax2]
    linarith
  · have hmax2 : max 1 (v / τ) = 1 := max_eq_left ((div_le_one hτ).mpr hvτ)
    rw [hmax2, Real.log_one, sub_zero, min_eq_left hvτ]
    rcases le_or_gt v d with hvd | hdv
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvd) hτ.le)
        (Real.log_nonneg (le_max_left _ _))
    · have hv_pos : 0 < v := lt_trans hd_pos hdv
      have hmax1 : max 1 (v / d) = v / d := max_eq_right ((one_lt_div hd_pos).mpr hdv).le
      have hdiv_le : (v - d) / τ ≤ (v - d) / v :=
        div_le_div_of_nonneg_left (sub_pos.mpr hdv).le hv_pos hvτ
      have hlog_ineq : 1 - (v / d)⁻¹ ≤ Real.log (v / d) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hv_pos hd_pos)
      have harith : (v - d) / v = 1 - (v / d)⁻¹ := by
        rw [inv_div]
        field_simp [hv_pos.ne', hd_pos.ne']
      rw [hmax1]
      linarith

/-- **Convex duality lower bound (nonnegative distortions)**: for any $d_0, \ldots, d_{n-1} \ge 0$
with $d_i = 0 \implies \lambda_i = 0$ and $\frac{1}{n} \sum_{i=0}^{n-1} d_i \le D$,
$R_{\mathrm{WF}}(D, \sigma^2, \lambda) \le
\frac{1}{n} \sum_{i=0}^{n-1} \frac{1}{2} \log_2 \max\{1, \sigma^2 \lambda_i / d_i\}$. -/
theorem waterfillingRate_le_of_nonneg_sum_le {n : ℕ} {σSq D : ℝ} {lam d : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hd_nonneg : ∀ i, 0 ≤ d i) (hd_zero : ∀ i, d i = 0 → lam i = 0)
    (hd_sum : (∑ i : Fin n, d i) / (n : ℝ) ≤ D) :
    waterfillingRate σSq D lam ≤
      (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / d i))) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt ((∑ i : Fin n, σSq * lam i) / (n : ℝ)) D with hle | hlt
  · rw [waterfillingRate_eq_zero_of_le hn hσ hD hlam hle]
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hn_pos.le
    exact mul_nonneg (by norm_num) (logb_two_nonneg_of_one_le (le_max_left _ _))
  · set τ := waterfillingLevel σSq D lam
    have hτ_pos : 0 < τ := waterfillingLevel_pos hn hσ hD hlam
    have hτ_eq : (∑ i : Fin n, min (σSq * lam i) τ) / (n : ℝ) = D :=
      waterfillingLevel_spec hn hσ hD hlam hlt
    have hpt : ∀ i : Fin n,
        (min (σSq * lam i) τ - d i) / τ ≤
          Real.log (max 1 (σSq * lam i / d i)) - Real.log (max 1 (σSq * lam i / τ)) :=
      fun i ↦ pointwise_waterfilling_duality hτ_pos (hd_nonneg i)
        fun hdi ↦ by simp [hd_zero i hdi]
    have hsum_pt : (∑ i : Fin n, (min (σSq * lam i) τ - d i) / τ) ≤
        ∑ i : Fin n,
          (Real.log (max 1 (σSq * lam i / d i)) - Real.log (max 1 (σSq * lam i / τ))) :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    have hlhs_nonneg : 0 ≤ ∑ i : Fin n, (min (σSq * lam i) τ - d i) / τ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      refine div_nonneg ?_ hτ_pos.le
      have h1 : ∑ i : Fin n, min (σSq * lam i) τ = D * n := (div_eq_iff hn_pos.ne').mp hτ_eq
      have h2 : ∑ i : Fin n, d i ≤ D * n := (div_le_iff₀ hn_pos).mp hd_sum
      linarith
    have hlog_sum_le :
        (∑ i : Fin n, Real.log (max 1 (σSq * lam i / τ))) ≤
          ∑ i : Fin n, Real.log (max 1 (σSq * lam i / d i)) := by
      rw [Finset.sum_sub_distrib] at hsum_pt
      linarith
    have hscale : 0 ≤ (2⁻¹ / Real.log 2) / (n : ℝ) :=
      div_nonneg (div_nonneg (by norm_num) log_two_pos.le) hn_pos.le
    have hscaled := mul_le_mul_of_nonneg_right hlog_sum_le hscale
    have hrewrite : ∀ g : Fin n → ℝ,
        (∑ i : Fin n, Real.log (max 1 (g i))) * ((2⁻¹ / Real.log 2) / (n : ℝ)) =
          (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (g i))) / (n : ℝ) := fun g ↦ by
      rw [mul_div_assoc', Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.logb]
      ring
    rw [waterfillingRate_def, ← hrewrite (fun i ↦ σSq * lam i / τ),
      ← hrewrite (fun i ↦ σSq * lam i / d i)]
    exact hscaled

/-- **Convex duality lower bound (positive distortions)**: for any $d_0, \ldots, d_{n-1} > 0$
satisfying $\frac{1}{n} \sum_{i=0}^{n-1} d_i \le D$,
$R_{\mathrm{WF}}(D, \sigma^2, \lambda) \le
\frac{1}{n} \sum_{i=0}^{n-1} \frac{1}{2} \log_2 \max\{1, \sigma^2 \lambda_i / d_i\}$. -/
theorem waterfillingRate_le_of_sum_le {n : ℕ} {σSq D : ℝ} {lam d : Fin n → ℝ}
    (hn : 0 < n) (hσ : 0 < σSq) (hD : 0 < D) (hlam : ∀ i, 0 ≤ lam i)
    (hd_pos : ∀ i, 0 < d i) (hd_sum : (∑ i : Fin n, d i) / (n : ℝ) ≤ D) :
    waterfillingRate σSq D lam ≤
      (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / d i))) / (n : ℝ) :=
  waterfillingRate_le_of_nonneg_sum_le hn hσ hD hlam (fun i ↦ (hd_pos i).le)
    (fun i hdi ↦ absurd hdi (hd_pos i).ne') hd_sum

/-- Active waterfilling benchmark witness: for $\sigma^2 = 1$, $\lambda = (1, 4)$, and $D = 2$,
coordinate $0$ is inactive ($\sigma^2 \lambda_0 = 1 < 3$) and coordinate $1$ is active
($\sigma^2 \lambda_1 = 4 > 3$), giving `waterfillingLevel 1 2 ![1, 4] = 3`. -/
theorem waterfillingLevel_witness_one_four :
    waterfillingLevel 1 2 (![1, 4] : Fin 2 → ℝ) = 3 := by
  have hlam : ∀ i : Fin 2, 0 ≤ (![1, 4] i : ℝ) := fun i ↦ by fin_cases i <;> norm_num
  have hD_lt : (2 : ℝ) < (∑ i : Fin 2, 1 * (![1, 4] i : ℝ)) / (2 : ℝ) := by
    norm_num [Fin.sum_univ_two]
  have hτ_eq : (∑ i : Fin 2, min (1 * (![1, 4] i : ℝ)) 3) / (2 : ℝ) = 2 := by
    norm_num [Fin.sum_univ_two]
  exact waterfillingLevel_eq_of_eq (by norm_num) (by norm_num) (by norm_num) hlam hD_lt
    (by norm_num) hτ_eq

/-- Active waterfilling rate witness: for $\sigma^2 = 1$, $\lambda = (1, 4)$, and $D = 2$,
the reverse waterfilling rate is strictly positive. -/
theorem waterfillingRate_witness_one_four_pos :
    0 < waterfillingRate 1 2 (![1, 4] : Fin 2 → ℝ) := by
  rw [waterfillingRate_def, waterfillingLevel_witness_one_four, Fin.sum_univ_two]
  have h0 : max (1 : ℝ) (1 * (![1, 4] 0 : ℝ) / 3) = 1 := by norm_num
  have h1 : max (1 : ℝ) (1 * (![1, 4] 1 : ℝ) / 3) = 4 / 3 := by norm_num
  rw [h0, h1, Real.logb_one, mul_zero, zero_add]
  exact div_pos (mul_pos (by norm_num) (logb_two_pos_of_one_lt (by norm_num))) (by norm_num)

end Waterfilling

/-! ### AM--GM coordinate-scaling rate penalty -/

section AMGMRateGap

/-- AM--GM coordinate-scaling rate penalty (in bits per coordinate) for a tuple
$u : \mathrm{Fin}\,n \to \mathbb{R}$:
$\frac{1}{2} \log_2 \Bigl(\frac{\frac{1}{n} \sum_{i=0}^{n-1} u_i^2}
{(\prod_{i=0}^{n-1} u_i)^{2/n}}\Bigr)$. -/
noncomputable def amgmRateGap {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (((∑ i : Fin n, u i ^ 2) / (n : ℝ)) / (∏ i : Fin n, u i) ^ ((2 : ℝ) / n))

/-- Definitional unfolding of `InformationTheory.amgmRateGap`. -/
theorem amgmRateGap_def {n : ℕ} (u : Fin n → ℝ) :
    amgmRateGap u =
      2⁻¹ * Real.logb 2
        (((∑ i : Fin n, u i ^ 2) / (n : ℝ)) / (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) :=
  rfl

private lemma amgm_geom_eq_rpow_prod {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    (∏ i ∈ Finset.univ, (u i ^ 2) ^ ((1 : ℝ) / n)) = (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) := by
  have hterm : ∀ i : Fin n, (u i ^ 2) ^ ((1 : ℝ) / n) = u i ^ ((2 : ℝ) / n) := fun i ↦ by
    rw [← Real.rpow_two (u i), ← Real.rpow_mul (hu i).le, mul_one_div]
  rw [Finset.prod_congr rfl (fun i _ ↦ hterm i),
    ← Real.finsetProd_rpow Finset.univ u (fun i _ ↦ (hu i).le)]

private lemma amgm_arith_eq_sum_div {n : ℕ} (u : Fin n → ℝ) :
    (∑ i ∈ Finset.univ, ((1 : ℝ) / n) * u i ^ 2) = (∑ i : Fin n, u i ^ 2) / (n : ℝ) := by
  rw [← Finset.mul_sum, one_div_mul_eq_div]

/-- **Nonnegativity of the AM--GM coordinate-scaling rate penalty**: for $n \ge 1$ and
$u_0, \ldots, u_{n-1} > 0$, `0 ≤ amgmRateGap u`. -/
theorem amgmRateGap_nonneg {n : ℕ} {u : Fin n → ℝ} (hn : 0 < n) (hu : ∀ i, 0 < u i) :
    0 ≤ amgmRateGap u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((1 : ℝ) / n) :=
    fun _ _ ↦ one_div_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _ ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / n) = 1 := by
    simp [hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / n)
    (fun i ↦ u i ^ 2) hw_nonneg hw_sum fun i _ ↦ sq_nonneg (u i)
  rw [amgm_geom_eq_rpow_prod hu, amgm_arith_eq_sum_div] at hamgm
  have hG_pos : 0 < (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hu i) _
  rw [amgmRateGap_def]
  exact mul_nonneg (by norm_num) (logb_two_nonneg_of_one_le ((one_le_div hG_pos).mpr hamgm))

/-- **Equality characterization of the AM--GM coordinate-scaling rate penalty**: for $n \ge 1$ and
$u_0, \ldots, u_{n-1} > 0$, `amgmRateGap u = 0 ↔ ∀ i j, u i = u j`. -/
theorem amgmRateGap_eq_zero_iff {n : ℕ} {u : Fin n → ℝ} (hn : 0 < n) (hu : ∀ i, 0 < u i) :
    amgmRateGap u = 0 ↔ ∀ i j, u i = u j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let G : ℝ := (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)
  let A : ℝ := (∑ i : Fin n, u i ^ 2) / (n : ℝ)
  have hG_pos : 0 < G := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hu i) _
  have hA_pos : 0 < A :=
    div_pos (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hu i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩) hn_pos
  have hAG_pos : 0 < A / G := div_pos hA_pos hG_pos
  have hAG_ne_neg_one : A / G ≠ -1 := by linarith
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ((1 : ℝ) / n) :=
    fun _ _ ↦ one_div_pos.mpr hn_pos
  have hw_sum : ∑ _ ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / n) = 1 := by
    simp [hn_pos.ne']
  have hamgm_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
    (fun _ ↦ (1 : ℝ) / n) (fun i ↦ u i ^ 2) hw_pos hw_sum fun i _ ↦ sq_nonneg (u i)
  rw [amgm_geom_eq_rpow_prod hu, amgm_arith_eq_sum_div] at hamgm_iff
  change 2⁻¹ * Real.logb 2 (A / G) = 0 ↔ ∀ i j, u i = u j
  rw [mul_eq_zero]
  have hhalf : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or, Real.logb, div_eq_zero_iff, log_two_pos.ne', or_false,
    Real.log_eq_zero, hAG_pos.ne', hAG_ne_neg_one, div_eq_one_iff_eq hG_pos.ne']
  rw [eq_comm (a := A) (b := G), hamgm_iff]
  refine ⟨fun h i j ↦ (sq_eq_sq₀ (hu i).le (hu j).le).mp (h i (Finset.mem_univ _) j
    (Finset.mem_univ _)), fun h i _ j _ ↦ congrArg (· ^ 2) (h i j)⟩

/-- On a positive constant tuple of length $n \ge 1$, the AM--GM coordinate-scaling rate penalty
vanishes. -/
@[simp]
theorem amgmRateGap_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    amgmRateGap (fun _ : Fin n ↦ c) = 0 :=
  (amgmRateGap_eq_zero_iff hn fun _ ↦ hc).mpr fun _ _ ↦ rfl

/-- On equal coordinates `![2, 2]`, the AM--GM coordinate-scaling rate penalty vanishes. -/
@[simp, grind =]
theorem amgmRateGap_const_two : amgmRateGap (![2, 2] : Fin 2 → ℝ) = 0 := by
  have h : (![2, 2] : Fin 2 → ℝ) = fun _ ↦ 2 := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  exact amgmRateGap_const (by norm_num) (by norm_num)

/-- Exact closed form of the AM--GM coordinate-scaling rate penalty on `![1, 2]`:
`amgmRateGap ![1, 2] = 2⁻¹ * Real.logb 2 (5 / 4)`. -/
theorem amgmRateGap_one_two_eq :
    amgmRateGap (![1, 2] : Fin 2 → ℝ) = 2⁻¹ * Real.logb 2 (5 / 4) := by
  rw [amgmRateGap_def]
  have hsum : (∑ i : Fin 2, (![1, 2] i : ℝ) ^ 2) = 5 := by
    norm_num [Fin.sum_univ_two]
  have hprod : (∏ i : Fin 2, (![1, 2] i : ℝ)) = 2 := by
    norm_num [Fin.prod_univ_two]
  rw [hsum, hprod]
  norm_num

/-- Separation witness: on unequal positive coordinates `![1, 2]`, the AM--GM coordinate-scaling
rate penalty is strictly positive. -/
theorem amgmRateGap_one_two_pos : 0 < amgmRateGap (![1, 2] : Fin 2 → ℝ) := by
  rw [amgmRateGap_one_two_eq]
  exact mul_pos (by norm_num) (logb_two_pos_of_one_lt (by norm_num))

end AMGMRateGap

end InformationTheory
