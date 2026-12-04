module

public import PaperLib.Probability.BrownianMotion.Planar.Correlated

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Moments.Covariance

/-!
# Two-Sided Correlated Planar Brownian Motion for Mated-CRT Maps

Develops the theory (under standard Lean axioms) of two-sided correlated planar Brownian motions
$(L_t, R_t)_{t \in \mathbb{R}}$ encoding pairs of continuum random trees in Liouville quantum
gravity ($\gamma \in (0, 2)$):

1. **Mated-CRT correlation parameter (`matedCRTCorrelation`)**:
   $\rho_\gamma = -\cos(\pi \gamma^2 / 4)$, benchmark evaluations at
   $\gamma \in \{0, \sqrt{2}, 2\}$, evenness, global $[-1, 1]$ bounds, and strict $(-1, 1)$ bounds
   for $\gamma \in (0, 2)$.
2. **Two-sided Brownian covariance kernel (`twoSidedTimeCov`)**:
   piecewise covariance kernel $K(s, t)$ equal to $\min(s, t)$ on $[0, \infty)^2$, $\min(-s, -t)$
   on $(-\infty, 0]^2$, and $0$ across opposite half-lines, together with symmetry, diagonal $|t|$
   identity, reflection invariance, and nonnegative scaling homogeneity.
3. **Correlated two-sided Brownian motion (`IsCorrelatedTwoSidedBrownian`)**:
   axiomatization combining forward and backward `IsCorrelatedBrownian` halves, joint Gaussianity on
   `Bool × ℝ`, and vanishing cross-covariance between nonnegative and nonpositive times, with full
   API covering coordinate symmetry, time reflection, negation, almost-sure path continuity on all
   of $\mathbb{R}$, all-time covariance formulas, and correlation uniqueness.
4. **Canonical Wiener-space construction (under standard Lean axioms) and sharpness witnesses**:
   explicit Cholesky gluing (`stdTwoSidedBrownianLeft`, `stdTwoSidedBrownianRight`) on the
   `Nontrivial` four-coordinate glued Wiener space `Fin 4 → ℕ → C(unitInterval, ℝ)` under
   `piGluedWienerMeasure (Fin 4)`, proving `isCorrelatedTwoSidedBrownian_std`,
   `exists_nontrivial_isCorrelatedTwoSidedBrownian`, `exists_nontrivial_matedCRT_brownian`, and the
   sharpness counterexample `not_isCorrelatedTwoSidedBrownian_one_uncorrelated`.

## Main declarations

* `ProbabilityTheory.matedCRTCorrelation`, `ProbabilityTheory.matedCRTCorrelation_mem_Icc`,
  `ProbabilityTheory.matedCRTCorrelation_mem_Ioo`,
  `ProbabilityTheory.abs_matedCRTCorrelation_lt_one`
* `ProbabilityTheory.twoSidedTimeCov`, `ProbabilityTheory.twoSidedTimeCov_self`,
  `ProbabilityTheory.twoSidedTimeCov_mul_left`
* `ProbabilityTheory.IsCorrelatedTwoSidedBrownian`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.symm`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.time_reflect`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.ae_continuous_left`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.ae_continuous_right`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.cov_left_left`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.cov_right_right`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.cov_left_right`,
  `ProbabilityTheory.IsCorrelatedTwoSidedBrownian.eq_of_isCorrelatedTwoSidedBrownian`
* `ProbabilityTheory.stdTwoSidedBrownianLeft`, `ProbabilityTheory.stdTwoSidedBrownianRight`,
  `ProbabilityTheory.isCorrelatedTwoSidedBrownian_std`,
  `ProbabilityTheory.exists_nontrivial_isCorrelatedTwoSidedBrownian`,
  `ProbabilityTheory.exists_nontrivial_matedCRT_brownian`,
  `ProbabilityTheory.not_isCorrelatedTwoSidedBrownian_one_uncorrelated`
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Mated-CRT Correlation Parameter -/

section Correlation

/-- Correlation $-\cos(\pi \gamma^2 / 4)$ between the two linear Brownian motions $(L_t, R_t)$ in
the mating-of-trees encoding with Liouville quantum gravity parameter $\gamma \in \mathbb{R}$. -/
def matedCRTCorrelation (γ : ℝ) : ℝ :=
  -Real.cos (Real.pi * γ ^ 2 / 4)

/-- Definitional unfolding of `matedCRTCorrelation`. -/
theorem matedCRTCorrelation_def (γ : ℝ) :
    matedCRTCorrelation γ = -Real.cos (Real.pi * γ ^ 2 / 4) := rfl

/-- At $\gamma = 0$, `matedCRTCorrelation 0 = -1`. -/
@[simp, grind =]
theorem matedCRTCorrelation_zero : matedCRTCorrelation 0 = -1 := by
  simp [matedCRTCorrelation]

/-- At $\gamma = \sqrt{2}$, the mated-CRT Brownian motions are uncorrelated (`0`). -/
@[simp, grind =]
theorem matedCRTCorrelation_sqrt_two : matedCRTCorrelation (Real.sqrt 2) = 0 := by
  rw [matedCRTCorrelation, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two, neg_zero]

/-- At $\gamma = 2$, `matedCRTCorrelation 2 = 1`. -/
@[simp, grind =]
theorem matedCRTCorrelation_two : matedCRTCorrelation 2 = 1 := by
  rw [matedCRTCorrelation, show Real.pi * (2 : ℝ) ^ 2 / 4 = Real.pi by ring, Real.cos_pi, neg_neg]

/-- Evenness of `matedCRTCorrelation`. -/
@[simp, grind =]
theorem matedCRTCorrelation_neg (γ : ℝ) :
    matedCRTCorrelation (-γ) = matedCRTCorrelation γ := by
  simp [matedCRTCorrelation]

/-- For every $\gamma \in \mathbb{R}$, `matedCRTCorrelation γ ∈ [-1, 1]`. -/
theorem matedCRTCorrelation_mem_Icc (γ : ℝ) :
    matedCRTCorrelation γ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [matedCRTCorrelation]
  exact ⟨by linarith [Real.cos_le_one (Real.pi * γ ^ 2 / 4)],
    by linarith [Real.neg_one_le_cos (Real.pi * γ ^ 2 / 4)]⟩

private lemma pi_mul_sq_div_four_mem_Ioo {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    Real.pi * γ ^ 2 / 4 ∈ Set.Ioo 0 Real.pi := by
  have hsq : γ ^ 2 < 4 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by positivity, by
    calc Real.pi * γ ^ 2 / 4 < Real.pi * 4 / 4 := by gcongr
      _ = Real.pi := by ring⟩

/-- For $\gamma \in (0, 2)$, `-1 < matedCRTCorrelation γ`. -/
theorem neg_one_lt_matedCRTCorrelation {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    -1 < matedCRTCorrelation γ := by
  rw [matedCRTCorrelation, neg_lt_neg_iff]
  have hIoo := pi_mul_sq_div_four_mem_Ioo h₀ h₂
  have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
    (Set.Ioo_subset_Icc_self hIoo) hIoo.1
  rwa [Real.cos_zero] at hlt

/-- For $\gamma \in (0, 2)$, `matedCRTCorrelation γ < 1`. -/
theorem matedCRTCorrelation_lt_one {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    matedCRTCorrelation γ < 1 := by
  rw [matedCRTCorrelation]
  have hIoo := pi_mul_sq_div_four_mem_Ioo h₀ h₂
  have hlt := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hIoo)
    (Set.right_mem_Icc.mpr Real.pi_pos.le) hIoo.2
  rw [Real.cos_pi] at hlt
  linarith

/-- For $\gamma \in (0, 2)$, `matedCRTCorrelation γ ∈ (-1, 1)`. -/
theorem matedCRTCorrelation_mem_Ioo {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    matedCRTCorrelation γ ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_matedCRTCorrelation h₀ h₂, matedCRTCorrelation_lt_one h₀ h₂⟩

/-- For $\gamma \in (0, 2)$, `|matedCRTCorrelation γ| < 1`. -/
theorem abs_matedCRTCorrelation_lt_one {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    |matedCRTCorrelation γ| < 1 :=
  abs_lt.mpr (matedCRTCorrelation_mem_Ioo h₀ h₂)

end Correlation

/-! ### 2. Two-Sided Brownian Time-Covariance Kernel -/

section TwoSidedTimeCov

/-- Two-sided Brownian time-covariance kernel $K(s, t)$: $\min(s, t)$ when $s, t \ge 0$,
$\min(-s, -t)$ when $s, t \le 0$, and $0$ when $s$ and $t$ have strictly opposite signs. -/
def twoSidedTimeCov (s t : ℝ) : ℝ :=
  if 0 ≤ s ∧ 0 ≤ t then min s t else if s ≤ 0 ∧ t ≤ 0 then min (-s) (-t) else 0

/-- Definitional unfolding of `twoSidedTimeCov`. -/
theorem twoSidedTimeCov_def (s t : ℝ) :
    twoSidedTimeCov s t =
      if 0 ≤ s ∧ 0 ≤ t then min s t else if s ≤ 0 ∧ t ≤ 0 then min (-s) (-t) else 0 := rfl

/-- Symmetry of `twoSidedTimeCov`. -/
theorem twoSidedTimeCov_comm (s t : ℝ) : twoSidedTimeCov s t = twoSidedTimeCov t s := by
  simp only [twoSidedTimeCov, and_comm, min_comm]

/-- Diagonal evaluation `twoSidedTimeCov t t = |t|`. -/
@[simp, grind =]
theorem twoSidedTimeCov_self (t : ℝ) : twoSidedTimeCov t t = |t| := by
  by_cases ht : 0 ≤ t
  · simp [twoSidedTimeCov, ht, abs_of_nonneg ht]
  · have ht' : t < 0 := not_le.mp ht
    simp [twoSidedTimeCov, ht, ht'.le, abs_of_neg ht']

/-- Vanishing of `twoSidedTimeCov` at `s = 0`. -/
@[simp, grind =]
theorem twoSidedTimeCov_zero_left (t : ℝ) : twoSidedTimeCov 0 t = 0 := by
  by_cases ht : 0 ≤ t
  · simp [twoSidedTimeCov, ht]
  · have ht' : t < 0 := not_le.mp ht
    have hnn : 0 ≤ -t := by linarith
    simp [twoSidedTimeCov, ht, ht'.le, hnn]

/-- Vanishing of `twoSidedTimeCov` at `t = 0`. -/
@[simp, grind =]
theorem twoSidedTimeCov_zero_right (s : ℝ) : twoSidedTimeCov s 0 = 0 := by
  rw [twoSidedTimeCov_comm, twoSidedTimeCov_zero_left]

/-- Nonnegativity of `twoSidedTimeCov` for all $s, t \in \mathbb{R}$. -/
theorem twoSidedTimeCov_nonneg (s t : ℝ) : 0 ≤ twoSidedTimeCov s t := by
  dsimp only [twoSidedTimeCov]
  split_ifs with h1 h2
  · exact le_min h1.1 h1.2
  · exact le_min (neg_nonneg.mpr h2.1) (neg_nonneg.mpr h2.2)
  · exact le_rfl

/-- Evaluation of `twoSidedTimeCov` on `[0, ∞)²`. -/
theorem twoSidedTimeCov_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    twoSidedTimeCov s t = min s t := by
  simp [twoSidedTimeCov, hs, ht]

/-- Evaluation of `twoSidedTimeCov` on `(-∞, 0]²`. -/
theorem twoSidedTimeCov_of_nonpos {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    twoSidedTimeCov s t = min (-s) (-t) := by
  rcases eq_or_lt_of_le hs with rfl | hs_neg
  · simp [neg_nonneg.mpr ht]
  · have hnot : ¬ (0 ≤ s ∧ 0 ≤ t) := fun h ↦ not_lt_of_ge h.1 hs_neg
    simp [twoSidedTimeCov, hnot, hs, ht]

/-- Vanishing of `twoSidedTimeCov` for $s \ge 0$ and $t \le 0$. -/
theorem twoSidedTimeCov_of_nonneg_of_nonpos {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) :
    twoSidedTimeCov s t = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le ht with rfl | ht_neg
    · simp
    · have h1 : ¬ (0 ≤ s ∧ 0 ≤ t) := fun h ↦ not_lt_of_ge h.2 ht_neg
      have h2 : ¬ (s ≤ 0 ∧ t ≤ 0) := fun h ↦ not_lt_of_ge h.1 hs_pos
      simp [twoSidedTimeCov, h1, h2]

/-- Vanishing of `twoSidedTimeCov` for $s \le 0$ and $t \ge 0$. -/
theorem twoSidedTimeCov_of_nonpos_of_nonneg {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t) :
    twoSidedTimeCov s t = 0 := by
  rw [twoSidedTimeCov_comm, twoSidedTimeCov_of_nonneg_of_nonpos ht hs]

/-- Simultaneous time-reflection invariance of `twoSidedTimeCov`. -/
@[simp, grind =]
theorem twoSidedTimeCov_neg_neg (s t : ℝ) :
    twoSidedTimeCov (-s) (-t) = twoSidedTimeCov s t := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [twoSidedTimeCov_of_nonpos (neg_nonpos.mpr hs) (neg_nonpos.mpr ht),
      twoSidedTimeCov_of_nonneg hs ht, neg_neg, neg_neg]
  · rw [twoSidedTimeCov_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (neg_nonneg.mpr ht),
      twoSidedTimeCov_of_nonneg_of_nonpos hs ht]
  · rw [twoSidedTimeCov_of_nonneg_of_nonpos (neg_nonneg.mpr hs) (neg_nonpos.mpr ht),
      twoSidedTimeCov_of_nonpos_of_nonneg hs ht]
  · rw [twoSidedTimeCov_of_nonneg (neg_nonneg.mpr hs) (neg_nonneg.mpr ht),
      twoSidedTimeCov_of_nonpos hs ht]

/-- Positive scaling homogeneity `twoSidedTimeCov (c * s) (c * t) = c * twoSidedTimeCov s t` for
$c \ge 0$. -/
theorem twoSidedTimeCov_mul_left {c : ℝ} (hc : 0 ≤ c) (s t : ℝ) :
    twoSidedTimeCov (c * s) (c * t) = c * twoSidedTimeCov s t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
    · rw [twoSidedTimeCov_of_nonneg (mul_nonneg hc hs) (mul_nonneg hc ht),
        twoSidedTimeCov_of_nonneg hs ht, mul_min_of_nonneg s t hc]
    · rw [twoSidedTimeCov_of_nonneg_of_nonpos (mul_nonneg hc hs)
        (mul_nonpos_of_nonneg_of_nonpos hc ht), twoSidedTimeCov_of_nonneg_of_nonpos hs ht, mul_zero]
    · rw [twoSidedTimeCov_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hs)
        (mul_nonneg hc ht), twoSidedTimeCov_of_nonpos_of_nonneg hs ht, mul_zero]
    · rw [twoSidedTimeCov_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hs)
        (mul_nonpos_of_nonneg_of_nonpos hc ht), twoSidedTimeCov_of_nonpos hs ht,
        show -(c * s) = c * (-s) by ring, show -(c * t) = c * (-t) by ring,
        mul_min_of_nonneg (-s) (-t) hc]

end TwoSidedTimeCov

/-! ### 3. Correlated Two-Sided Planar Brownian Motion -/

section TwoSidedBrownian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A pair of processes $(L_t, R_t)_{t \in \mathbb{R}}$ on $(\Omega, P)$ is a $\rho$-correlated
two-sided planar Brownian motion if its forward restriction $(L_t, R_t)_{t \ge 0}$ and backward
restriction $(L_{-t}, R_{-t})_{t \ge 0}$ are $\rho$-correlated one-sided planar Brownian motions,
the combined two-sided pair is jointly Gaussian, and all forward-backward cross-covariances vanish.
-/
structure IsCorrelatedTwoSidedBrownian (ρ : ℝ) (L R : ℝ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Forward restriction $(L_t, R_t)_{t \ge 0}$ is `IsCorrelatedBrownian ρ`. -/
  forward : IsCorrelatedBrownian ρ (fun t : ℝ≥0 ↦ L (t : ℝ)) (fun t : ℝ≥0 ↦ R (t : ℝ)) P
  /-- Backward restriction $(L_{-t}, R_{-t})_{t \ge 0}$ is `IsCorrelatedBrownian ρ`. -/
  backward : IsCorrelatedBrownian ρ (fun t : ℝ≥0 ↦ L (-(t : ℝ))) (fun t : ℝ≥0 ↦ R (-(t : ℝ))) P
  /-- Joint Gaussianity of $(L, R)$ indexed by `Bool × ℝ`. -/
  isGaussianProcess : IsGaussianProcess (fun p : Bool × ℝ ↦ bif p.1 then L p.2 else R p.2) P
  /-- Vanishing cross-covariances between nonnegative and nonpositive time evaluations. -/
  cov_nonneg_nonpos_zero :
    ∀ s t : ℝ≥0,
      cov[L (s : ℝ), L (-(t : ℝ)); P] = 0 ∧
      cov[L (s : ℝ), R (-(t : ℝ)); P] = 0 ∧
      cov[R (s : ℝ), L (-(t : ℝ)); P] = 0 ∧
      cov[R (s : ℝ), R (-(t : ℝ)); P] = 0

/-- Definitional `↔` characterization of `IsCorrelatedTwoSidedBrownian`. -/
@[simp low, grind =]
theorem isCorrelatedTwoSidedBrownian_iff {ρ : ℝ} {L R : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsCorrelatedTwoSidedBrownian ρ L R P ↔
      IsCorrelatedBrownian ρ (fun t : ℝ≥0 ↦ L (t : ℝ)) (fun t : ℝ≥0 ↦ R (t : ℝ)) P ∧
      IsCorrelatedBrownian ρ (fun t : ℝ≥0 ↦ L (-(t : ℝ))) (fun t : ℝ≥0 ↦ R (-(t : ℝ))) P ∧
      IsGaussianProcess (fun p : Bool × ℝ ↦ bif p.1 then L p.2 else R p.2) P ∧
      ∀ s t : ℝ≥0,
        cov[L (s : ℝ), L (-(t : ℝ)); P] = 0 ∧
        cov[L (s : ℝ), R (-(t : ℝ)); P] = 0 ∧
        cov[R (s : ℝ), L (-(t : ℝ)); P] = 0 ∧
        cov[R (s : ℝ), R (-(t : ℝ)); P] = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsCorrelatedTwoSidedBrownian

variable {ρ : ℝ} {L R : ℝ → Ω → ℝ} {P : Measure Ω}

/-- Extract `ρ ∈ [-1, 1]` from `IsCorrelatedTwoSidedBrownian`. -/
theorem mem_Icc (h : IsCorrelatedTwoSidedBrownian ρ L R P) : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
  h.forward.toIsCorrelatedPreBrownian.mem_Icc

/-- Extract `IsProbabilityMeasure P` from `IsCorrelatedTwoSidedBrownian`. -/
protected theorem isProbabilityMeasure (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    IsProbabilityMeasure P :=
  h.forward.toIsCorrelatedPreBrownian.isProbabilityMeasure

/-- Swapping `L` and `R` preserves `IsCorrelatedTwoSidedBrownian ρ`. -/
theorem symm (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    IsCorrelatedTwoSidedBrownian ρ R L P where
  forward := h.forward.symm
  backward := h.backward.symm
  isGaussianProcess :=
    (h.isGaussianProcess.comp_right fun p : Bool × ℝ ↦ (!p.1, p.2)).congr fun p ↦
      Eventually.of_forall fun _ ↦ by cases h1 : p.1 <;> simp [h1]
  cov_nonneg_nonpos_zero s t :=
    let ⟨hLL, hLR, hRL, hRR⟩ := h.cov_nonneg_nonpos_zero s t
    ⟨hRR, hRL, hLR, hLL⟩

/-- Reflecting time `t ↦ -t` preserves `IsCorrelatedTwoSidedBrownian ρ`. -/
theorem time_reflect (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    IsCorrelatedTwoSidedBrownian ρ (fun t ↦ L (-t)) (fun t ↦ R (-t)) P where
  forward := h.backward
  backward := by simpa only [neg_neg] using h.forward
  isGaussianProcess :=
    (h.isGaussianProcess.comp_right fun p : Bool × ℝ ↦ (p.1, -p.2)).congr fun p ↦
      Eventually.of_forall fun _ ↦ by cases h1 : p.1 <;> simp [h1]
  cov_nonneg_nonpos_zero s t := by
    obtain ⟨hLL, hLR, hRL, hRR⟩ := h.cov_nonneg_nonpos_zero t s
    simpa only [neg_neg] using
      ⟨by rw [covariance_comm, hLL], by rw [covariance_comm, hRL],
       by rw [covariance_comm, hLR], by rw [covariance_comm, hRR]⟩

/-- Negating the second coordinate negates the correlation in `IsCorrelatedTwoSidedBrownian`. -/
theorem neg_right (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    IsCorrelatedTwoSidedBrownian (-ρ) L (-R) P where
  forward := h.forward.neg_right
  backward := h.backward.neg_right
  isGaussianProcess := by
    have := h.isProbabilityMeasure
    refine h.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    let φ : (↥({p} : Finset (Bool × ℝ)) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun z := if p.1 then z ⟨p, mem_singleton_self p⟩ else -z ⟨p, mem_singleton_self p⟩
        map_add' _ _ := by cases p.1 <;> simp [Pi.add_apply]; ring
        map_smul' _ _ := by cases p.1 <;> simp [Pi.smul_apply] }
    exact ⟨{p}, φ.toContinuousLinearMap, fun _ ↦ by cases h1 : p.1 <;> simp [φ, h1]⟩
  cov_nonneg_nonpos_zero s t := by
    obtain ⟨hLL, hLR, hRL, hRR⟩ := h.cov_nonneg_nonpos_zero s t
    exact ⟨hLL,
      by rw [show (-R) (-(t : ℝ)) = -(R (-(t : ℝ))) from rfl, covariance_neg_right, hLR, neg_zero],
      by rw [show (-R) (s : ℝ) = -(R (s : ℝ)) from rfl, covariance_neg_left, hRL, neg_zero],
      by rw [show (-R) (s : ℝ) = -(R (s : ℝ)) from rfl,
             show (-R) (-(t : ℝ)) = -(R (-(t : ℝ))) from rfl,
             covariance_neg_left, covariance_neg_right, hRR, neg_zero, neg_zero]⟩

/-- Negating the first coordinate negates the correlation in `IsCorrelatedTwoSidedBrownian`. -/
theorem neg_left (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    IsCorrelatedTwoSidedBrownian (-ρ) (-L) R P :=
  h.symm.neg_right.symm

/-- Almost-sure pinning `L 0 =ᵐ[P] 0` at time `0`. -/
theorem ae_eval_zero_left (h : IsCorrelatedTwoSidedBrownian ρ L R P) : L 0 =ᵐ[P] 0 :=
  h.forward.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.eval_zero_ae_eq_zero.mono
    fun _ hω ↦ hω

/-- Almost-sure pinning `R 0 =ᵐ[P] 0` at time `0`. -/
theorem ae_eval_zero_right (h : IsCorrelatedTwoSidedBrownian ρ L R P) : R 0 =ᵐ[P] 0 :=
  h.symm.ae_eval_zero_left

private lemma continuous_of_forward_backward {g : ℝ → ℝ}
    (hf : Continuous fun t : ℝ≥0 ↦ g (t : ℝ))
    (hb : Continuous fun t : ℝ≥0 ↦ g (-(t : ℝ))) : Continuous g := by
  let clampNN : ℝ → ℝ≥0 := fun x ↦ ⟨max x 0, le_max_right x 0⟩
  have hclamp : Continuous clampNN := (continuous_id.max continuous_const).subtype_mk _
  have heq : g = fun x : ℝ ↦
      if (0 : ℝ) ≤ x then g ((clampNN x : ℝ≥0) : ℝ)
      else g (-((clampNN (-x) : ℝ≥0) : ℝ)) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte, clampNN, max_eq_left hx]
      rfl
    · have hneg : 0 ≤ -x := by linarith
      simp only [hx, ↓reduceIte, clampNN, max_eq_left hneg]
      change g x = g (-(-x))
      rw [neg_neg]
  rw [heq]
  exact continuous_if_le continuous_const continuous_id
    (hf.comp hclamp).continuousOn (hb.comp (hclamp.comp continuous_neg)).continuousOn
    (fun x hx ↦ by
      subst hx
      change g (max 0 0) = g (-(max (-0) 0))
      simp)

/-- Almost-sure sample-path continuity of `L` on all of $\mathbb{R}$. -/
theorem ae_continuous_left (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    ∀ᵐ ω ∂P, Continuous (L · ω) := by
  filter_upwards [h.forward.ae_continuous_fst, h.backward.ae_continuous_fst] with ω hf hb
  exact continuous_of_forward_backward hf hb

/-- Almost-sure sample-path continuity of `R` on all of $\mathbb{R}$. -/
theorem ae_continuous_right (h : IsCorrelatedTwoSidedBrownian ρ L R P) :
    ∀ᵐ ω ∂P, Continuous (R · ω) :=
  h.symm.ae_continuous_left

/-- All-time auto-covariance `cov[L s, L t; P] = twoSidedTimeCov s t` for $s, t \in \mathbb{R}$. -/
theorem cov_left_left (h : IsCorrelatedTwoSidedBrownian ρ L R P) (s t : ℝ) :
    cov[L s, L t; P] = twoSidedTimeCov s t := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    have hcov := h.forward.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.covariance_eval s' t'
    rw [NNReal.coe_min] at hcov
    rw [twoSidedTimeCov_of_nonneg hs ht]
    exact hcov
  · let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨-t, neg_nonneg.mpr ht⟩
    have ht_eq : -(t' : ℝ) = t := neg_neg t
    have h0 := (h.cov_nonneg_nonpos_zero s' t').1
    rw [ht_eq] at h0
    rw [twoSidedTimeCov_of_nonneg_of_nonpos hs ht]
    exact h0
  · let s' : ℝ≥0 := ⟨-s, neg_nonneg.mpr hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    have hs_eq : -(s' : ℝ) = s := neg_neg s
    have h0 := (h.cov_nonneg_nonpos_zero t' s').1
    rw [hs_eq] at h0
    rw [twoSidedTimeCov_of_nonpos_of_nonneg hs ht, covariance_comm]
    exact h0
  · let s' : ℝ≥0 := ⟨-s, neg_nonneg.mpr hs⟩
    let t' : ℝ≥0 := ⟨-t, neg_nonneg.mpr ht⟩
    have hs_eq : -(s' : ℝ) = s := neg_neg s
    have ht_eq : -(t' : ℝ) = t := neg_neg t
    have hcov := h.backward.toIsCorrelatedPreBrownian.isPreBrownianReal_fst.covariance_eval s' t'
    rw [hs_eq, ht_eq, NNReal.coe_min] at hcov
    rw [twoSidedTimeCov_of_nonpos hs ht]
    exact hcov

/-- All-time auto-covariance `cov[R s, R t; P] = twoSidedTimeCov s t` for $s, t \in \mathbb{R}$. -/
theorem cov_right_right (h : IsCorrelatedTwoSidedBrownian ρ L R P) (s t : ℝ) :
    cov[R s, R t; P] = twoSidedTimeCov s t :=
  h.symm.cov_left_left s t

/-- All-time cross-covariance `cov[L s, R t; P] = ρ * twoSidedTimeCov s t` for
$s, t \in \mathbb{R}$. -/
theorem cov_left_right (h : IsCorrelatedTwoSidedBrownian ρ L R P) (s t : ℝ) :
    cov[L s, R t; P] = ρ * twoSidedTimeCov s t := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    rw [twoSidedTimeCov_of_nonneg hs ht]
    exact h.forward.toIsCorrelatedPreBrownian.cov_eq s' t'
  · let s' : ℝ≥0 := ⟨s, hs⟩
    let t' : ℝ≥0 := ⟨-t, neg_nonneg.mpr ht⟩
    have ht_eq : -(t' : ℝ) = t := neg_neg t
    have h0 := (h.cov_nonneg_nonpos_zero s' t').2.1
    rw [ht_eq] at h0
    rw [twoSidedTimeCov_of_nonneg_of_nonpos hs ht, mul_zero]
    exact h0
  · let s' : ℝ≥0 := ⟨-s, neg_nonneg.mpr hs⟩
    let t' : ℝ≥0 := ⟨t, ht⟩
    have hs_eq : -(s' : ℝ) = s := neg_neg s
    have h0 := (h.cov_nonneg_nonpos_zero t' s').2.2.1
    rw [hs_eq] at h0
    rw [twoSidedTimeCov_of_nonpos_of_nonneg hs ht, mul_zero, covariance_comm]
    exact h0
  · let s' : ℝ≥0 := ⟨-s, neg_nonneg.mpr hs⟩
    let t' : ℝ≥0 := ⟨-t, neg_nonneg.mpr ht⟩
    have hs_eq : -(s' : ℝ) = s := neg_neg s
    have ht_eq : -(t' : ℝ) = t := neg_neg t
    have hcov := h.backward.toIsCorrelatedPreBrownian.cov_eq s' t'
    rw [hs_eq, ht_eq] at hcov
    rw [twoSidedTimeCov_of_nonpos hs ht]
    exact hcov

/-- All-time cross-covariance `cov[R s, L t; P] = ρ * twoSidedTimeCov s t` for
$s, t \in \mathbb{R}$. -/
theorem cov_right_left (h : IsCorrelatedTwoSidedBrownian ρ L R P) (s t : ℝ) :
    cov[R s, L t; P] = ρ * twoSidedTimeCov s t := by
  rw [covariance_comm, h.cov_left_right t s, twoSidedTimeCov_comm]

/-- Correlation uniqueness: if $(L, R)$ is both $\rho_1$-correlated and $\rho_2$-correlated under
$P$, then $\rho_1 = \rho_2$. -/
theorem eq_of_isCorrelatedTwoSidedBrownian {ρ₁ ρ₂ : ℝ}
    (h₁ : IsCorrelatedTwoSidedBrownian ρ₁ L R P)
    (h₂ : IsCorrelatedTwoSidedBrownian ρ₂ L R P) : ρ₁ = ρ₂ := by
  have hc₁ := h₁.cov_left_right 1 1
  have hc₂ := h₂.cov_left_right 1 1
  rw [twoSidedTimeCov_self, abs_of_pos zero_lt_one, mul_one] at hc₁ hc₂
  exact hc₁.symm.trans hc₂

end IsCorrelatedTwoSidedBrownian

end TwoSidedBrownian

/-! ### 4. Canonical ZFC Realization on Four-Coordinate Glued Wiener Space and Sharpness -/

section CanonicalRealization

/-- First coordinate $L^{\mathrm{std}}_t$ of the canonical two-sided Brownian motion on
`Fin 4 → ℕ → C(unitInterval, ℝ)`, using coordinate `0` for $t \ge 0$ and coordinate `2` for
$t < 0$. -/
def stdTwoSidedBrownianLeft (t : ℝ) (ω : Fin 4 → ℕ → C(unitInterval, ℝ)) : ℝ :=
  if 0 ≤ t then piGluedWienerProcess (Fin 4) 0 (Real.toNNReal t) ω
  else piGluedWienerProcess (Fin 4) 2 (Real.toNNReal (-t)) ω

/-- Definitional unfolding of `stdTwoSidedBrownianLeft`. -/
theorem stdTwoSidedBrownianLeft_def :
    stdTwoSidedBrownianLeft = fun t ω ↦
      if 0 ≤ t then piGluedWienerProcess (Fin 4) 0 (Real.toNNReal t) ω
      else piGluedWienerProcess (Fin 4) 2 (Real.toNNReal (-t)) ω := rfl

/-- Pointwise evaluation of `stdTwoSidedBrownianLeft`. -/
@[simp, grind =]
theorem stdTwoSidedBrownianLeft_apply (t : ℝ) (ω : Fin 4 → ℕ → C(unitInterval, ℝ)) :
    stdTwoSidedBrownianLeft t ω =
      if 0 ≤ t then piGluedWienerProcess (Fin 4) 0 (Real.toNNReal t) ω
      else piGluedWienerProcess (Fin 4) 2 (Real.toNNReal (-t)) ω := rfl

/-- Second coordinate $R^{\mathrm{std}}_{\rho, t}$ of the canonical $\rho$-correlated two-sided
Brownian motion on `Fin 4 → ℕ → C(unitInterval, ℝ)`, using Cholesky combination on coordinates
`(0, 1)` for $t \ge 0$ and coordinates `(2, 3)` for $t < 0$. -/
def stdTwoSidedBrownianRight (ρ : ℝ) (t : ℝ) (ω : Fin 4 → ℕ → C(unitInterval, ℝ)) : ℝ :=
  if 0 ≤ t then
    correlatedBMCoord ρ (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 0 else 1))
      (Real.toNNReal t) ω
  else
    correlatedBMCoord ρ (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 2 else 3))
      (Real.toNNReal (-t)) ω

/-- Definitional unfolding of `stdTwoSidedBrownianRight`. -/
theorem stdTwoSidedBrownianRight_def (ρ : ℝ) :
    stdTwoSidedBrownianRight ρ = fun t ω ↦
      if 0 ≤ t then
        correlatedBMCoord ρ
          (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 0 else 1))
          (Real.toNNReal t) ω
      else
        correlatedBMCoord ρ
          (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 2 else 3))
          (Real.toNNReal (-t)) ω := rfl

/-- Pointwise evaluation of `stdTwoSidedBrownianRight`. -/
@[simp, grind =]
theorem stdTwoSidedBrownianRight_apply (ρ : ℝ) (t : ℝ)
    (ω : Fin 4 → ℕ → C(unitInterval, ℝ)) :
    stdTwoSidedBrownianRight ρ t ω =
      if 0 ≤ t then
        correlatedBMCoord ρ
          (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 0 else 1))
          (Real.toNNReal t) ω
      else
        correlatedBMCoord ρ
          (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 2 else 3))
          (Real.toNNReal (-t)) ω := rfl

private lemma isIndepBrownian_subpair {e : Fin 2 → Fin 4} (he : Function.Injective e) :
    IsIndepBrownian (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (e i))
      (piGluedWienerMeasure (Fin 4)) := by
  have hW4 := isIndepBrownian_piGluedWienerProcess (Fin 4)
  rw [isIndepBrownian_iff]
  refine ⟨?_, fun i ↦ hW4.ae_continuous (e i)⟩
  rw [isIndepPreBrownian_iff]
  exact ⟨hW4.toIsIndepPreBrownian.isProbabilityMeasure,
    fun i ↦ hW4.toIsIndepPreBrownian.coord (e i),
    hW4.toIsIndepPreBrownian.iIndepFun.precomp he⟩

private lemma stdTwoSidedBrownianLeft_coe_nnreal (t : ℝ≥0) :
    stdTwoSidedBrownianLeft (t : ℝ) = piGluedWienerProcess (Fin 4) 0 t := by
  ext ω
  simp [stdTwoSidedBrownianLeft_apply, t.coe_nonneg]

private lemma stdTwoSidedBrownianLeft_neg_coe_nnreal (t : ℝ≥0) :
    stdTwoSidedBrownianLeft (-(t : ℝ)) = piGluedWienerProcess (Fin 4) 2 t := by
  ext ω
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · simp [stdTwoSidedBrownianLeft_apply]
  · have hneg : ¬ (0 ≤ -(t : ℝ)) := not_le.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr ht_pos))
    simp [stdTwoSidedBrownianLeft_apply, hneg]

private lemma stdTwoSidedBrownianRight_coe_nnreal (ρ : ℝ) (t : ℝ≥0) :
    stdTwoSidedBrownianRight ρ (t : ℝ) =
      correlatedBMCoord ρ
        (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 0 else 1)) t := by
  ext ω
  simp [stdTwoSidedBrownianRight_apply, t.coe_nonneg]

private lemma stdTwoSidedBrownianRight_neg_coe_nnreal (ρ : ℝ) (t : ℝ≥0) :
    stdTwoSidedBrownianRight ρ (-(t : ℝ)) =
      correlatedBMCoord ρ
        (fun i : Fin 2 ↦ piGluedWienerProcess (Fin 4) (if i = 0 then 2 else 3)) t := by
  ext ω
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · simp [stdTwoSidedBrownianRight_apply, correlatedBMCoord_apply]
  · have hneg : ¬ (0 ≤ -(t : ℝ)) := not_le.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr ht_pos))
    simp [stdTwoSidedBrownianRight_apply, hneg]

/-- **Canonical ZFC realization**: for every $\rho \in [-1, 1]$,
`(stdTwoSidedBrownianLeft, stdTwoSidedBrownianRight ρ)` is a $\rho$-correlated two-sided planar
Brownian motion under `piGluedWienerMeasure (Fin 4)`. -/
theorem isCorrelatedTwoSidedBrownian_std {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsCorrelatedTwoSidedBrownian ρ stdTwoSidedBrownianLeft (stdTwoSidedBrownianRight ρ)
      (piGluedWienerMeasure (Fin 4)) := by
  let P := piGluedWienerMeasure (Fin 4)
  let W := piGluedWienerProcess (Fin 4)
  have hW4 := isIndepPreBrownian_piGluedWienerProcess (Fin 4)
  have hf_ind : IsIndepBrownian (fun i : Fin 2 ↦ W (if i = 0 then 0 else 1)) P :=
    isIndepBrownian_subpair (e := fun i : Fin 2 ↦ if i = 0 then (0 : Fin 4) else 1) (by decide)
  have hb_ind : IsIndepBrownian (fun i : Fin 2 ↦ W (if i = 0 then 2 else 3)) P :=
    isIndepBrownian_subpair (e := fun i : Fin 2 ↦ if i = 0 then (2 : Fin 4) else 3) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf := PaperLib.ProbabilityTheory.IsIndepBrownian.isCorrelatedBrownian_correlatedBMCoord
      hf_ind hρ
    have hfL : (fun t : ℝ≥0 ↦ stdTwoSidedBrownianLeft (t : ℝ)) = W 0 :=
      funext stdTwoSidedBrownianLeft_coe_nnreal
    have hfR : (fun t : ℝ≥0 ↦ stdTwoSidedBrownianRight ρ (t : ℝ)) =
        correlatedBMCoord ρ (fun i : Fin 2 ↦ W (if i = 0 then 0 else 1)) :=
      funext (stdTwoSidedBrownianRight_coe_nnreal ρ)
    rw [hfL, hfR]
    exact hf
  · have hb := PaperLib.ProbabilityTheory.IsIndepBrownian.isCorrelatedBrownian_correlatedBMCoord
      hb_ind hρ
    have hbL : (fun t : ℝ≥0 ↦ stdTwoSidedBrownianLeft (-(t : ℝ))) = W 2 :=
      funext stdTwoSidedBrownianLeft_neg_coe_nnreal
    have hbR : (fun t : ℝ≥0 ↦ stdTwoSidedBrownianRight ρ (-(t : ℝ))) =
        correlatedBMCoord ρ (fun i : Fin 2 ↦ W (if i = 0 then 2 else 3)) :=
      funext (stdTwoSidedBrownianRight_neg_coe_nnreal ρ)
    rw [hbL, hbR]
    exact hb
  · refine hW4.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦ ?_
    classical
    by_cases hp2 : 0 ≤ p.2
    · let u : ℝ≥0 := Real.toNNReal p.2
      cases p.1 with
      | true =>
        exact ⟨{(0, u)},
          { toFun z := z ⟨(0, u), by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp
            cont := by fun_prop },
          fun ω ↦ by simp [stdTwoSidedBrownianLeft_apply, hp2, u]⟩
      | false =>
        exact ⟨{(0, u), (1, u)},
          { toFun z := ρ * z ⟨(0, u), by simp⟩ + Real.sqrt (1 - ρ ^ 2) * z ⟨(1, u), by simp⟩
            map_add' _ _ := by simp; ring
            map_smul' _ _ := by simp; ring
            cont := by fun_prop },
          fun ω ↦ by simp [stdTwoSidedBrownianRight_apply, hp2, correlatedBMCoord_apply, u]⟩
    · let u : ℝ≥0 := Real.toNNReal (-p.2)
      cases p.1 with
      | true =>
        exact ⟨{(2, u)},
          { toFun z := z ⟨(2, u), by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp
            cont := by fun_prop },
          fun ω ↦ by simp [stdTwoSidedBrownianLeft_apply, hp2, u]⟩
      | false =>
        exact ⟨{(2, u), (3, u)},
          { toFun z := ρ * z ⟨(2, u), by simp⟩ + Real.sqrt (1 - ρ ^ 2) * z ⟨(3, u), by simp⟩
            map_add' _ _ := by simp; ring
            map_smul' _ _ := by simp; ring
            cont := by fun_prop },
          fun ω ↦ by simp [stdTwoSidedBrownianRight_apply, hp2, correlatedBMCoord_apply, u]⟩
  · intro s t
    rw [stdTwoSidedBrownianLeft_coe_nnreal, stdTwoSidedBrownianLeft_neg_coe_nnreal,
      stdTwoSidedBrownianRight_coe_nnreal, stdTwoSidedBrownianRight_neg_coe_nnreal]
    let r : ℝ := Real.sqrt (1 - ρ ^ 2)
    have hm (i : Fin 4) (u : ℝ≥0) : MemLp (W i u) 2 P := (hW4.coord i).memLp_eval u (by simp)
    have hcov02 : cov[W 0 s, W 2 t; P] = 0 := hW4.covariance_eval_of_ne (by decide) s t
    have hcov03 : cov[W 0 s, W 3 t; P] = 0 := hW4.covariance_eval_of_ne (by decide) s t
    have hcov12 : cov[W 1 s, W 2 t; P] = 0 := hW4.covariance_eval_of_ne (by decide) s t
    have hcov13 : cov[W 1 s, W 3 t; P] = 0 := hW4.covariance_eval_of_ne (by decide) s t
    have hRf : correlatedBMCoord ρ (fun i : Fin 2 ↦ W (if i = 0 then 0 else 1)) s =
        (fun ω ↦ ρ * W 0 s ω) + (fun ω ↦ r * W 1 s ω) := by
      ext ω; simp [correlatedBMCoord_apply, r]
    have hRb : correlatedBMCoord ρ (fun i : Fin 2 ↦ W (if i = 0 then 2 else 3)) t =
        (fun ω ↦ ρ * W 2 t ω) + (fun ω ↦ r * W 3 t ω) := by
      ext ω; simp [correlatedBMCoord_apply, r]
    refine ⟨hcov02, ?_, ?_, ?_⟩
    · rw [hRb, covariance_add_right (hm 0 s) ((hm 2 t).const_mul ρ) ((hm 3 t).const_mul r),
        covariance_const_mul_right, covariance_const_mul_right, hcov02, hcov03]
      simp
    · rw [hRf, covariance_add_left ((hm 0 s).const_mul ρ) ((hm 1 s).const_mul r) (hm 2 t),
        covariance_const_mul_left, covariance_const_mul_left, hcov02, hcov12]
      simp
    · rw [hRf, hRb, covariance_add_left ((hm 0 s).const_mul ρ) ((hm 1 s).const_mul r)
          (((hm 2 t).const_mul ρ).add ((hm 3 t).const_mul r)),
        covariance_add_right ((hm 0 s).const_mul ρ) ((hm 2 t).const_mul ρ) ((hm 3 t).const_mul r),
        covariance_add_right ((hm 1 s).const_mul r) ((hm 2 t).const_mul ρ) ((hm 3 t).const_mul r),
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        hcov02, hcov03, hcov12, hcov13]
      simp

/-- **Positive `[Nontrivial]` witness**: for every $\rho \in [-1, 1]$, there exists a `Nontrivial`
probability space carrying a $\rho$-correlated two-sided planar Brownian motion. -/
theorem exists_nontrivial_isCorrelatedTwoSidedBrownian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L R : ℝ → Ω → ℝ),
      Nontrivial Ω ∧ IsCorrelatedTwoSidedBrownian ρ L R P :=
  ⟨Fin 4 → ℕ → C(unitInterval, ℝ), inferInstance, piGluedWienerMeasure (Fin 4),
    stdTwoSidedBrownianLeft, stdTwoSidedBrownianRight ρ, inferInstance,
    isCorrelatedTwoSidedBrownian_std hρ⟩

/-- **Mated-CRT two-sided Brownian existence**: for every $\gamma \in (0, 2)$, there exists a
`Nontrivial` probability space carrying a `matedCRTCorrelation γ`-correlated two-sided planar
Brownian motion with correlation strictly in $(-1, 1)$. -/
theorem exists_nontrivial_matedCRT_brownian {γ : ℝ} (h₀ : 0 < γ) (h₂ : γ < 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L R : ℝ → Ω → ℝ),
      Nontrivial Ω ∧ |matedCRTCorrelation γ| < 1 ∧
        IsCorrelatedTwoSidedBrownian (matedCRTCorrelation γ) L R P :=
  let ⟨Ω, mΩ, P, L, R, hnt, hBM⟩ :=
    exists_nontrivial_isCorrelatedTwoSidedBrownian (matedCRTCorrelation_mem_Icc γ)
  ⟨Ω, mΩ, P, L, R, hnt, abs_matedCRTCorrelation_lt_one h₀ h₂, hBM⟩

/-- **Negative sharpness witness**: the uncorrelated canonical two-sided Brownian pair
`(stdTwoSidedBrownianLeft, stdTwoSidedBrownianRight 0)` is not a `1`-correlated two-sided planar
Brownian motion under `piGluedWienerMeasure (Fin 4)`. -/
theorem not_isCorrelatedTwoSidedBrownian_one_uncorrelated :
    Nontrivial (Fin 4 → ℕ → C(unitInterval, ℝ)) ∧
      ¬ IsCorrelatedTwoSidedBrownian 1 stdTwoSidedBrownianLeft (stdTwoSidedBrownianRight 0)
          (piGluedWienerMeasure (Fin 4)) := by
  refine ⟨inferInstance, fun h1 ↦ ?_⟩
  have h0 : IsCorrelatedTwoSidedBrownian 0 stdTwoSidedBrownianLeft (stdTwoSidedBrownianRight 0)
      (piGluedWienerMeasure (Fin 4)) :=
    isCorrelatedTwoSidedBrownian_std ⟨by norm_num, by norm_num⟩
  have heq := h0.eq_of_isCorrelatedTwoSidedBrownian h1
  norm_num at heq

end CanonicalRealization

end ProbabilityTheory
