/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.GaussianBetaEnsemble
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Confining Potential β-Ensembles, Linear Statistics, Anisotropy, and Ullman Laws

This module develops the general measure-theoretic foundation for one-dimensional log-gases
(**confining potential β-ensembles**) on `Fin N → ℝ`, their empirical fluctuation observables
(linear statistics and divided-difference anisotropy), and the explicit **Freud / Ullman**
equilibrium distribution family on `[-1, 1]`, proved under standard Lean axioms:

1. **General confining potential β-ensemble**: for any potential `V : ℝ → ℝ`, particle count `N`,
   and inverse temperature `β`, we define the unnormalized log-gas weight
   `logGasWeight V N β x = (∏_{i < j} |x_i - x_j|^β) * exp(-(β N / 2) ∑_i V(x_i))`, partition
   function `logGasPartition V N β`, normalized density `logGasDensity V N β`, and canonical Gibbs
   measure `logGasMeasure V N β`. Under any continuous power-confining lower bound
   `c * |t|^p - C ≤ V t` (`p > 0, c > 0`), we prove Lebesgue integrability, strict positivity of
   the partition function, and the `IsProbabilityMeasure` property, together with permutation
   invariance and exact specialization to `GaussianBetaEnsemble` when `V(t) = t^2 / 2`.
2. **Empirical measure, linear statistics, divided differences, and anisotropy**: we define the
   empirical measure `logGasEmpiricalMeasure x`, centered linear statistics `linearStat μ f x`,
   extended divided difference `dividedDiff f s t`, signed empirical discrepancy
   `signedEmpiricalDiff μ x g`, double-integral fluctuation functional `logGasAnisotropy μ f x`,
   logarithmic energy functional `logEnergyFunctional V μ`, and differential entropy
   `differentialEntropy μ`, proving constant-shift invariance of `linearStat` and the sharp
   deterministic Lipschitz bound `|logGasAnisotropy μ f x| ≤ 4 * N^2 * M` whenever `|f'| ≤ M`.
3. **Freud potentials and Ullman equilibrium distributions**: we define the Freud normalization
   constant `freudConst p = Γ(p/2) Γ(1/2) / Γ((p+1)/2)`, the Freud potential
   `freudPotential p x = c_p |x|^p`, the Ullman equilibrium density `ullmanDensity p` on
   `[-1, 1]` (continuous on `[-1, 1]` for `p > 1`, diverging at `x = 0` for `0 < p ≤ 1`), and
   the Ullman measure `ullmanMeasure p`, proving `freudConst 2 = 2`, exact recovery of Wigner's
   semicircle density `(2 / π) √(1 - x^2)` at `p = 2`, and the closed-form even-moment formula
   `∫ x, x^(2k) ∂(ullmanMeasure p) = 2^(-2k) * C(2k, k) * p / (p + 2k)` (which at `k = 0`
   establishes `IsProbabilityMeasure (ullmanMeasure p)` for every `p > 0`).

## Main declarations

* `ProbabilityTheory.logGasWeight`, `ProbabilityTheory.logGasPartition`,
  `ProbabilityTheory.logGasDensity`, `ProbabilityTheory.logGasMeasure`: general 1D β-ensemble
  Gibbs distribution on `Fin N → ℝ`.
* `ProbabilityTheory.integrable_logGasWeight_of_rpow_lower_bound`,
  `ProbabilityTheory.logGasPartition_pos_of_rpow_lower_bound`,
  `ProbabilityTheory.isProbabilityMeasure_logGasMeasure_of_rpow_lower_bound`: integrability,
  partition positivity, and probability normalization under power confinement.
* `ProbabilityTheory.logGasEmpiricalMeasure`, `ProbabilityTheory.linearStat`,
  `ProbabilityTheory.dividedDiff`, `ProbabilityTheory.signedEmpiricalDiff`,
  `ProbabilityTheory.logGasAnisotropy`, `ProbabilityTheory.logEnergyFunctional`,
  `ProbabilityTheory.differentialEntropy`: canonical log-gas observables and functionals.
* `ProbabilityTheory.freudConst`, `ProbabilityTheory.freudPotential`,
  `ProbabilityTheory.ullmanDensity`, `ProbabilityTheory.ullmanMeasure`,
  `ProbabilityTheory.integral_even_pow_ullmanMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_ullmanMeasure`: Freud-weight constants, Ullman density and
  probability measure, semicircle specialization at `p = 2`, and exact even moments.

## References

* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren der
  mathematischen Wissenschaften, vol. 316, Springer, 1997, Sections IV.5–IV.6.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Section 2.6.
* K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Math. J. 91
  (1998), 151–204.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. General Confining Potential β-Ensembles -/

section ConfiningGibbs

/-- Unnormalized `N`-particle log-gas weight
`(∏_{i < j} |x_i - x_j|^β) * exp(-(β N / 2) ∑_i V(x_i))` on `Fin N → ℝ`. -/
def logGasWeight (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) *
    Real.exp (-((β * (N : ℝ)) / 2) * ∑ i : Fin N, V (x i))

/-- Definitional expansion of `ProbabilityTheory.logGasWeight`. -/
theorem logGasWeight_def (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    logGasWeight V N β x =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) *
        Real.exp (-((β * (N : ℝ)) / 2) * ∑ i : Fin N, V (x i)) := rfl

/-- The `0`-particle log-gas weight is identically `1`. -/
@[simp]
theorem logGasWeight_zero (V : ℝ → ℝ) (β : ℝ) (x : Fin 0 → ℝ) :
    logGasWeight V 0 β x = 1 := by
  simp [logGasWeight_def]

/-- The log-gas weight is everywhere nonnegative. -/
theorem logGasWeight_nonneg (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    0 ≤ logGasWeight V N β x := by
  rw [logGasWeight_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Real.exp_nonneg _)

/-- On injective particle configurations, `logGasWeight V N β x` is strictly positive. -/
theorem logGasWeight_pos_of_injective (V : ℝ → ℝ) {N : ℕ} {β : ℝ} {x : Fin N → ℝ}
    (hx : Function.Injective x) :
    0 < logGasWeight V N β x := by
  rw [logGasWeight_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_) (Real.exp_pos _)
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij))) β

/-- For `β > 0`, `logGasWeight V N β x` vanishes whenever two particles coincide. -/
theorem logGasWeight_eq_zero_of_eq (V : ℝ → ℝ) {N : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin N → ℝ}
    {i j : Fin N} (hij : i < j) (hxy : x i = x j) :
    logGasWeight V N β x = 0 := by
  rw [logGasWeight_def]
  have hprod : ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, |x a - x b| ^ β = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) ?_
    simp [hxy, Real.zero_rpow hβ.ne']
  rw [hprod, zero_mul]

/-- For continuous `V` and `β > 0`, `logGasWeight V N β` is continuous on `Fin N → ℝ`. -/
@[fun_prop]
theorem continuous_logGasWeight {V : ℝ → ℝ} (hV : Continuous V) (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    Continuous (logGasWeight V N β) := by
  have heq : logGasWeight V N β = fun x ↦
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) *
        Real.exp (-((β * (N : ℝ)) / 2) * ∑ i : Fin N, V (x i)) := funext (logGasWeight_def V N β)
  rw [heq]
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd Finset.univ fun i _ ↦
      continuous_finsetProd (Finset.Ioi i) fun j _ ↦ ?_
    exact ((continuous_apply i).sub (continuous_apply j)).abs.rpow_const fun _ ↦ Or.inr hβ.le
  · refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact continuous_finsetSum Finset.univ fun i _ ↦ hV.comp (continuous_apply i)

private lemma prod_abs_sub_rpow_perm {N : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (σ i) - x (σ j)| ^ β) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hbi : ∀ y : Fin N → ℝ,
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y i - y j| ^ β) = ∏ p ∈ S, |y p.1 - y p.2| ^ β := by
    intro y; rw [Finset.prod_sigma']
    exact Finset.prod_nbij (fun s ↦ (s.1, s.2))
      (fun s hs ↦ by simp [S, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2])
      (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simp [(Finset.mem_filter.mp hp).2], rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbi (fun i ↦ x (σ i)), hbi x]
  let φ : Fin N × Fin N → Fin N × Fin N := fun p ↦
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.prod_bij (fun p _ ↦ φ p) ?_ ?_ ?_ ?_
  · intro p hp
    have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (Finset.mem_filter.mp hp).2.ne
    dsimp [φ]; split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := (Finset.mem_filter.mp hp₁).2
    have hp₂' := (Finset.mem_filter.mp hp₂).2
    dsimp [φ] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
    · have ha : p₁.1 = p₂.2 := σ.injective (Prod.mk.inj heq).1
      have hb : p₁.2 = p₂.1 := σ.injective (Prod.mk.inj heq).2
      rw [ha, hb] at hp₁'; exact absurd hp₁' (lt_asymm hp₂')
    · have ha : p₁.2 = p₂.1 := σ.injective (Prod.mk.inj heq).1
      have hb : p₁.1 = p₂.2 := σ.injective (Prod.mk.inj heq).2
      rw [ha, hb] at hp₁'; exact absurd hp₂' (lt_asymm hp₁')
    · exact Prod.ext (σ.injective (Prod.mk.inj heq).2) (σ.injective (Prod.mk.inj heq).1)
  · intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    by_cases hlt : σ.symm q.1 < σ.symm q.2
    · refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      dsimp [φ]; simp [hq']
    · have hne : σ.symm q.1 ≠ σ.symm q.2 := σ.symm.injective.ne hq'.ne
      have hgt : σ.symm q.2 < σ.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨(σ.symm q.2, σ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      dsimp [φ]; simp [not_lt_of_gt hq']
  · intro p _; dsimp [φ]; split_ifs
    · rfl
    · rw [abs_sub_comm]

/-- Permutation symmetry of `logGasWeight`. -/
theorem logGasWeight_comp_perm (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) :
    logGasWeight V N β (x ∘ σ) = logGasWeight V N β x := by
  rw [logGasWeight_def, logGasWeight_def]
  simp only [Function.comp_apply]
  rw [prod_abs_sub_rpow_perm, Equiv.sum_comp σ (fun i ↦ V (x i))]

/-- Partition function `Z_N(V, β) = ∫_{\mathbb{R}^N} logGasWeight V N β x dx`. -/
def logGasPartition (V : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, logGasWeight V N β x

/-- Definitional expansion of `ProbabilityTheory.logGasPartition`. -/
theorem logGasPartition_def (V : ℝ → ℝ) (N : ℕ) (β : ℝ) :
    logGasPartition V N β = ∫ x : Fin N → ℝ, logGasWeight V N β x := rfl

/-- Normalized density `(logGasPartition V N β)⁻¹ * logGasWeight V N β x`. -/
def logGasDensity (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (logGasPartition V N β)⁻¹ * logGasWeight V N β x

/-- Definitional expansion of `ProbabilityTheory.logGasDensity`. -/
theorem logGasDensity_def (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    logGasDensity V N β x = (logGasPartition V N β)⁻¹ * logGasWeight V N β x := rfl

/-- Nonnegativity of `logGasPartition`. -/
theorem logGasPartition_nonneg (V : ℝ → ℝ) (N : ℕ) (β : ℝ) :
    0 ≤ logGasPartition V N β :=
  integral_nonneg (logGasWeight_nonneg V N β)

/-- Nonnegativity of `logGasDensity`. -/
theorem logGasDensity_nonneg (V : ℝ → ℝ) (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    0 ≤ logGasDensity V N β x :=
  mul_nonneg (inv_nonneg.mpr (logGasPartition_nonneg V N β)) (logGasWeight_nonneg V N β x)

/-- Canonical `N`-particle Gibbs probability measure on `Fin N → ℝ` with potential `V`. -/
def logGasMeasure (V : ℝ → ℝ) (N : ℕ) (β : ℝ) : Measure (Fin N → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (logGasDensity V N β x)

/-- Definitional expansion of `ProbabilityTheory.logGasMeasure`. -/
theorem logGasMeasure_def (V : ℝ → ℝ) (N : ℕ) (β : ℝ) :
    logGasMeasure V N β =
      volume.withDensity fun x ↦ ENNReal.ofReal (logGasDensity V N β x) := rfl

/-- Exact bridge to `GaussianBetaEnsemble`: for `V(t) = t^2 / 2`, `logGasWeight` equals
`gbeWeight`. -/
theorem logGasWeight_half_sq_eq_gbeWeight (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    logGasWeight (fun t ↦ t ^ 2 / 2) N β x = gbeWeight N β x := by
  rw [logGasWeight_def, gbeWeight_def, mul_comm]
  congr 2
  rw [← Finset.sum_div]
  ring

/-- For `V(t) = t^2 / 2`, `logGasPartition` equals `gbePartition`. -/
theorem logGasPartition_half_sq_eq_gbePartition (N : ℕ) (β : ℝ) :
    logGasPartition (fun t ↦ t ^ 2 / 2) N β = gbePartition N β := by
  rw [logGasPartition_def]
  simp_rw [logGasWeight_half_sq_eq_gbeWeight]
  rfl

/-- For `V(t) = t^2 / 2`, `logGasMeasure` equals `gbeMeasure`. -/
theorem logGasMeasure_half_sq_eq_gbeMeasure (N : ℕ) (β : ℝ) :
    logGasMeasure (fun t ↦ t ^ 2 / 2) N β = gbeMeasure N β := by
  change (volume.withDensity fun x ↦ ENNReal.ofReal (logGasDensity (fun t ↦ t ^ 2 / 2) N β x)) =
    volume.withDensity fun x ↦ ENNReal.ofReal (gbeDensity N β x)
  congr 1; ext x
  rw [logGasDensity_def, gbeDensity_def, logGasPartition_half_sq_eq_gbePartition,
    logGasWeight_half_sq_eq_gbeWeight]

private lemma rpow_le_const_mul_exp_rpow {p β ε : ℝ} (hp : 0 < p) (hβ : 0 < β) (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) :
    t ^ β ≤ ((β / (p * ε)) ^ (β / p)) * Real.exp (ε * t ^ p) := by
  by_cases ht0 : t = 0
  · subst ht0; rw [Real.zero_rpow hβ.ne']; positivity
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos htpos p
  set u : ℝ := p * ε * t ^ p / β
  have hu : 0 < u := by positivity
  have hlog : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
  have hmul : (β / p) * Real.log u ≤ ε * t ^ p := by
    have hEq : (β / p) * u = ε * t ^ p := by dsimp [u]; field_simp [hp.ne', hβ.ne']
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ β / p)]
  have hexp := Real.exp_le_exp.mpr hmul
  rw [mul_comm (β / p), ← Real.rpow_def_of_pos hu] at hexp
  have hlhs : u ^ (β / p) = ((p * ε / β) ^ (β / p)) * t ^ β := by
    rw [show u = (p * ε / β) * t ^ p by dsimp [u]; ring, Real.mul_rpow (by positivity) htp.le,
      ← Real.rpow_mul ht, mul_div_cancel₀ _ hp.ne']
  rw [hlhs] at hexp
  have hinv : ((p * ε / β) ^ (β / p))⁻¹ = (β / (p * ε)) ^ (β / p) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hpos_c : 0 < (p * ε / β) ^ (β / p) := Real.rpow_pos_of_pos (by positivity) _
  calc t ^ β = ((p * ε / β) ^ (β / p))⁻¹ * (((p * ε / β) ^ (β / p)) * t ^ β) := by
        field_simp [hpos_c.ne']
    _ ≤ ((p * ε / β) ^ (β / p))⁻¹ * Real.exp (ε * t ^ p) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hpos_c.le)
    _ = ((β / (p * ε)) ^ (β / p)) * Real.exp (ε * t ^ p) := by rw [hinv]

private lemma abs_sub_rpow_le_two_rpow_mul_add {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    |u - v| ^ p ≤ (2 : ℝ) ^ p * (|u| ^ p + |v| ^ p) := by
  have h1 : |u - v| ≤ 2 * max |u| |v| := by
    have hsub : |u - v| ≤ |u| + |v| := by simpa [Real.norm_eq_abs] using norm_sub_le u v
    linarith [le_max_left |u| |v|, le_max_right |u| |v|]
  calc |u - v| ^ p
      ≤ (2 * max |u| |v|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    _ = (2 : ℝ) ^ p * (max |u| |v|) ^ p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (2 : ℝ) ^ p * (|u| ^ p + |v| ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases |u| |v| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.rpow_nonneg (abs_nonneg v) p]
        · linarith [Real.rpow_nonneg (abs_nonneg u) p]

private lemma integrable_exp_neg_mul_abs_rpow {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t| ^ p)) (volume : Measure ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / p)
  have hmp : 2 ≤ (m : ℝ) * p := by
    have := (div_lt_iff₀ hp).mp hm
    linarith
  set B : ℝ := 2 + 2 * (Nat.factorial m : ℝ) / a ^ m
  have hdom : Integrable (fun t : ℝ ↦ B * (1 + t ^ 2)⁻¹) (volume : Measure ℝ) :=
    integrable_inv_one_add_sq.const_mul B
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-a * |t| ^ p)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases ht1 : |t| ≤ 1
  · have hsq : 1 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht1 2
      linarith
    have hexp_le : Real.exp (-a * |t| ^ p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg t) p])
    have hB : 2 ≤ B := by
      dsimp [B]
      have : 0 ≤ 2 * (Nat.factorial m : ℝ) / a ^ m := by positivity
      linarith
    exact hexp_le.trans ((le_mul_inv_iff₀ (by positivity)).mpr (by nlinarith))
  · push Not at ht1
    have ht_pos : 0 < |t| := lt_trans zero_lt_one ht1
    have hpow_ge : 1 + t ^ 2 ≤ 2 * |t| ^ ((m : ℝ) * p) := by
      have h1 : |t| ^ (2 : ℝ) ≤ |t| ^ ((m : ℝ) * p) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le hmp
      have h2 : |t| ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_ofNat, sq_abs]
      have h3 : 1 ≤ t ^ 2 := by
        have : 1 ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ ht1 zero_le_one two_ne_zero
        rw [sq_abs] at this; linarith
      linarith
    have hterm : (a * |t| ^ p) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (a * |t| ^ p) :=
      Real.pow_div_factorial_le_exp (a * |t| ^ p) (by positivity) m
    have hrew : (a * |t| ^ p) ^ m = a ^ m * |t| ^ ((m : ℝ) * p) := by
      rw [mul_pow, ← Real.rpow_natCast (|t| ^ p) m, ← Real.rpow_mul ht_pos.le, mul_comm p]
    rw [hrew] at hterm
    have hfac_pos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_ge : (a ^ m / (2 * (Nat.factorial m : ℝ))) * (1 + t ^ 2) ≤
        Real.exp (a * |t| ^ p) := by
      calc (a ^ m / (2 * (Nat.factorial m : ℝ))) * (1 + t ^ 2)
          ≤ (a ^ m / (2 * (Nat.factorial m : ℝ))) * (2 * |t| ^ ((m : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        _ = (a ^ m * |t| ^ ((m : ℝ) * p)) / (Nat.factorial m : ℝ) := by
            field_simp [hfac_pos.ne']
        _ ≤ Real.exp (a * |t| ^ p) := hterm
    have hB_ge : 2 * (Nat.factorial m : ℝ) / a ^ m ≤ B := by dsimp [B]; linarith
    have hexp_inv : Real.exp (-a * |t| ^ p) = (Real.exp (a * |t| ^ p))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    rw [hexp_inv]
    calc (Real.exp (a * |t| ^ p))⁻¹
        ≤ ((a ^ m / (2 * (Nat.factorial m : ℝ))) * (1 + t ^ 2))⁻¹ :=
          inv_anti₀ (by positivity) hexp_ge
      _ = (2 * (Nat.factorial m : ℝ) / a ^ m) * (1 + t ^ 2)⁻¹ := by
          rw [mul_inv, inv_div]
      _ ≤ B * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hB_ge (by positivity)

private lemma sum_pair_rpow_le_card_mul_sum {N : ℕ} (p : ℝ) (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p) ≤
      (N : ℝ) * ∑ k : Fin N, |x k| ^ p := by
  have h1 : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p) ≤
      ∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) / 2 := by
    have hsym : ∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) =
        2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p) +
          ∑ i : Fin N, (|x i| ^ p + |x i| ^ p) := by
      have hsplit : ∀ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) =
          (∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p)) +
          (∑ j ∈ Finset.Iio i, (|x i| ^ p + |x j| ^ p)) +
          (|x i| ^ p + |x i| ^ p) := fun i ↦ by
        have hd1 : Disjoint (Finset.Ioi i) (Finset.Iio i) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
        have hd2 : Disjoint (Finset.Ioi i ∪ Finset.Iio i) {i} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        have hun : (Finset.Ioi i ∪ Finset.Iio i) ∪ {i} = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
            Finset.mem_singleton, Finset.mem_univ, iff_true]
          rcases lt_trichotomy i j with h | rfl | h <;> tauto
        rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
      have hsum_sp : ∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) =
          (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p)) +
          (∑ i : Fin N, ∑ j ∈ Finset.Iio i, (|x i| ^ p + |x j| ^ p)) +
          ∑ i : Fin N, (|x i| ^ p + |x i| ^ p) := by
        trans ∑ i : Fin N, ((∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p)) +
            (∑ j ∈ Finset.Iio i, (|x i| ^ p + |x j| ^ p)) + (|x i| ^ p + |x i| ^ p))
        · exact Finset.sum_congr rfl fun i _ ↦ hsplit i
        · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, (|x i| ^ p + |x j| ^ p) =
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (|x i| ^ p + |x j| ^ p) := by
        trans ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1),
            (|x q.1| ^ p + |x q.2| ^ p)
        · rw [Finset.sum_sigma']
          exact Finset.sum_nbij (fun s ↦ (s.1, s.2))
            (fun s hs ↦ by simp [Finset.mem_filter, Finset.mem_Iio.mp (Finset.mem_sigma.mp hs).2])
            (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
            (fun q hq ↦ ⟨⟨q.1, q.2⟩, by simp [(Finset.mem_filter.mp hq).2], rfl⟩) (fun _ _ ↦ rfl)
        · trans ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2),
              (|x q.1| ^ p + |x q.2| ^ p)
          · exact Finset.sum_nbij Prod.swap (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2])
              (fun _ _ _ _ h ↦ Prod.swap_injective h)
              (fun q hq ↦ ⟨q.swap, by simp [(Finset.mem_filter.mp hq).2], by simp⟩)
              (fun _ _ ↦ by simp [add_comm])
          · symm; rw [Finset.sum_sigma']
            exact Finset.sum_nbij (fun s ↦ (s.1, s.2))
              (fun s hs ↦ by simp [Finset.mem_filter, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2])
              (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
              (fun q hq ↦ ⟨⟨q.1, q.2⟩, by simp [(Finset.mem_filter.mp hq).2], rfl⟩) (fun _ _ ↦ rfl)
      rw [hsum_sp, hswap]; ring
    have hdiag : 0 ≤ ∑ i : Fin N, (|x i| ^ p + |x i| ^ p) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hdiv : ∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) / 2 =
        (∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p)) / 2 := by simp_rw [← Finset.sum_div]
    rw [hdiv, hsym]; linarith
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (|x i| ^ p + |x j| ^ p) / 2 =
      (N : ℝ) * ∑ k : Fin N, |x k| ^ p := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  linarith

/-- For any continuous confining potential satisfying `c * |t|^p - C ≤ V t` (`p > 0, c > 0`),
`logGasWeight V N β` is Lebesgue-integrable on `Fin N → ℝ` for `N ≥ 1` and `β > 0`. -/
theorem integrable_logGasWeight_of_rpow_lower_bound {V : ℝ → ℝ} (hV : Continuous V)
    {N : ℕ} {β p c C : ℝ} (hN : 0 < N) (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c)
    (hconf : ∀ t : ℝ, c * |t| ^ p - C ≤ V t) :
    Integrable (logGasWeight V N β) (volume : Measure (Fin N → ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set ε : ℝ := β * c / (4 * (2 : ℝ) ^ p)
  have hε : 0 < ε := by positivity
  set K : ℝ := (β / (p * ε)) ^ (β / p)
  have hK : 0 ≤ K := by positivity
  set a : ℝ := β * (N : ℝ) * c / 4
  have ha : 0 < a := by positivity
  set Mtot : ℝ := (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
    Real.exp (((β * (N : ℝ)) / 2) * ((N : ℝ) * C))
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-a * |t| ^ p)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_abs_rpow ha hp
  have hprod_int : Integrable (fun x : Fin N → ℝ ↦ ∏ k : Fin N, Real.exp (-a * |x k| ^ p))
      (volume : Measure (Fin N → ℝ)) := by
    change Integrable (fun x : Fin N → ℝ ↦ ∏ k : Fin N, Real.exp (-a * |x k| ^ p))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
    exact Integrable.fintype_prod fun _ : Fin N ↦ h1d
  refine (hprod_int.const_mul Mtot).mono' (continuous_logGasWeight hV N hβ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (logGasWeight_nonneg V N β x), logGasWeight_def]
  have hvand : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) ≤
      (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
        Real.exp ((β * (N : ℝ) * c / 4) * ∑ k : Fin N, |x k| ^ p) := by
    have hstep : ∀ i j : Fin N,
        |x i - x j| ^ β ≤ K * Real.exp (ε * (2 : ℝ) ^ p * (|x i| ^ p + |x j| ^ p)) := fun i j ↦ by
      calc |x i - x j| ^ β
          ≤ K * Real.exp (ε * |x i - x j| ^ p) :=
            rpow_le_const_mul_exp_rpow hp hβ hε _ (abs_nonneg _)
        _ ≤ K * Real.exp (ε * ((2 : ℝ) ^ p * (|x i| ^ p + |x j| ^ p))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (abs_sub_rpow_le_two_rpow_mul_add hp _ _) hε.le)) hK
        _ = K * Real.exp (ε * (2 : ℝ) ^ p * (|x i| ^ p + |x j| ^ p)) := by ring_nf
    calc (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)
        ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            (K * Real.exp (ε * (2 : ℝ) ^ p * (|x i| ^ p + |x j| ^ p))) := by
          gcongr with i _ j _; exact hstep i j
      _ = (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
            Real.exp (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
              ε * (2 : ℝ) ^ p * (|x i| ^ p + |x j| ^ p)) := by
          simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
            Real.exp ((β * (N : ℝ) * c / 4) * ∑ k : Fin N, |x k| ^ p) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hK)
          simp_rw [← Finset.mul_sum]
          have hε2 : ε * (2 : ℝ) ^ p = β * c / 4 := by
            dsimp [ε]; field_simp [show (2 : ℝ) ^ p ≠ 0 by positivity]
          rw [hε2]; nlinarith [sum_pair_rpow_le_card_mul_sum p x, mul_pos hβ hc]
  have hpot : -((β * (N : ℝ)) / 2) * ∑ i : Fin N, V (x i) ≤
      -((β * (N : ℝ) * c) / 2) * (∑ i : Fin N, |x i| ^ p) +
        ((β * (N : ℝ)) / 2) * ((N : ℝ) * C) := by
    have hsum : (c * ∑ i : Fin N, |x i| ^ p) - (N : ℝ) * C ≤ ∑ i : Fin N, V (x i) := by
      calc (c * ∑ i : Fin N, |x i| ^ p) - (N : ℝ) * C
          = ∑ i : Fin N, (c * |x i| ^ p - C) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, V (x i) := Finset.sum_le_sum fun i _ ↦ hconf (x i)
    nlinarith [mul_pos hβ hNpos]
  have hKn : 0 ≤ ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hK
  calc (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) *
          Real.exp (-((β * (N : ℝ)) / 2) * ∑ i : Fin N, V (x i))
      ≤ ((∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
            Real.exp ((β * (N : ℝ) * c / 4) * ∑ k : Fin N, |x k| ^ p)) *
          Real.exp (-((β * (N : ℝ) * c) / 2) * (∑ i : Fin N, |x i| ^ p) +
            ((β * (N : ℝ)) / 2) * ((N : ℝ) * C)) :=
        mul_le_mul hvand (Real.exp_le_exp.mpr hpot) (Real.exp_nonneg _)
          (mul_nonneg hKn (Real.exp_nonneg _))
    _ = Mtot * Real.exp (∑ k : Fin N, (-a * |x k| ^ p)) := by
        dsimp [Mtot, a]
        have hexp : Real.exp ((β * (N : ℝ) * c / 4) * ∑ k : Fin N, |x k| ^ p) *
            Real.exp (-((β * (N : ℝ) * c) / 2) * (∑ i : Fin N, |x i| ^ p) +
              ((β * (N : ℝ)) / 2) * ((N : ℝ) * C)) =
            Real.exp (((β * (N : ℝ)) / 2) * ((N : ℝ) * C)) *
              Real.exp (∑ k : Fin N, (-(β * (N : ℝ) * c / 4) * |x k| ^ p)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Finset.mul_sum]; congr 1; ring
        calc _ = (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, K) *
              (Real.exp ((β * (N : ℝ) * c / 4) * ∑ k : Fin N, |x k| ^ p) *
                Real.exp (-((β * (N : ℝ) * c) / 2) * (∑ i : Fin N, |x i| ^ p) +
                  ((β * (N : ℝ)) / 2) * ((N : ℝ) * C))) := by ring
          _ = _ := by rw [hexp]; ring
    _ = Mtot * ∏ k : Fin N, Real.exp (-a * |x k| ^ p) := by rw [Real.exp_sum]

/-- Under a continuous power-confining lower bound, the partition function `logGasPartition V N β`
is strictly positive. -/
theorem logGasPartition_pos_of_rpow_lower_bound {V : ℝ → ℝ} (hV : Continuous V)
    {N : ℕ} {β p c C : ℝ} (hN : 0 < N) (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c)
    (hconf : ∀ t : ℝ, c * |t| ^ p - C ≤ V t) :
    0 < logGasPartition V N β := by
  rw [logGasPartition_def]
  have hint := integrable_logGasWeight_of_rpow_lower_bound hV hN hβ hp hc hconf
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (logGasWeight_nonneg V N β)) hint]
  let x₀ : Fin N → ℝ := fun i ↦ (i.val : ℝ)
  have hx₀ : Function.Injective x₀ := fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hpos := logGasWeight_pos_of_injective V (β := β) hx₀
  exact (continuous_logGasWeight hV N hβ).isOpen_support.measure_pos volume
    ⟨x₀, ne_of_gt hpos⟩

/-- Under a continuous power-confining lower bound, `logGasMeasure V N β` is a probability
measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_logGasMeasure_of_rpow_lower_bound {V : ℝ → ℝ} (hV : Continuous V)
    {N : ℕ} {β p c C : ℝ} (hN : 0 < N) (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c)
    (hconf : ∀ t : ℝ, c * |t| ^ p - C ≤ V t) :
    IsProbabilityMeasure (logGasMeasure V N β) := by
  constructor
  rw [logGasMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_logGasWeight_of_rpow_lower_bound hV hN hβ hp hc hconf
  have hZpos := logGasPartition_pos_of_rpow_lower_bound hV hN hβ hp hc hconf
  have hdens_int : Integrable (logGasDensity V N β) volume := hint.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hdens_int (ae_of_all _ (logGasDensity_nonneg V N β))]
  dsimp [logGasDensity]
  rw [integral_const_mul, ← logGasPartition_def, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]

/-- Expectation under `logGasMeasure V N β` equals the normalized Lebesgue integral against
`logGasWeight V N β`. -/
theorem integral_logGasMeasure_eq {V : ℝ → ℝ} (hV : Continuous V) {N : ℕ} {β : ℝ} (hβ : 0 < β)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (Fin N → ℝ) → E) :
    ∫ x, G x ∂(logGasMeasure V N β) =
      (logGasPartition V N β)⁻¹ • ∫ x, logGasWeight V N β x • G x := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (logGasDensity V N β x)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_logGasWeight hV N hβ)).measurable
  rw [logGasMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (logGasDensity_nonneg V N β _), logGasDensity_def,
    mul_smul, integral_smul]

end ConfiningGibbs

/-! ### 2. Empirical Measure, Linear Statistics, Divided Differences, and Anisotropy -/

section Observables

/-- Empirical particle measure `μ_N = N⁻¹ ∑_{i=1}^N δ_{x_i}` on `ℝ`. -/
def logGasEmpiricalMeasure {N : ℕ} (x : Fin N → ℝ) : Measure ℝ :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i)

/-- Definitional expansion of `ProbabilityTheory.logGasEmpiricalMeasure`. -/
theorem logGasEmpiricalMeasure_def {N : ℕ} (x : Fin N → ℝ) :
    logGasEmpiricalMeasure x = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) := rfl

/-- For `N ≥ 1`, `logGasEmpiricalMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_logGasEmpiricalMeasure {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    IsProbabilityMeasure (logGasEmpiricalMeasure x) := by
  constructor
  have hsum : ∀ s : Finset (Fin N), (∑ i ∈ s, Measure.dirac (x i)) Set.univ = s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
  rw [logGasEmpiricalMeasure_def, smul_apply, hsum Finset.univ, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)]

/-- Integral of any function against `logGasEmpiricalMeasure x`. -/
theorem integral_logGasEmpiricalMeasure {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(logGasEmpiricalMeasure x) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) := by
  have hsum : ∀ s : Finset (Fin N),
      Integrable f (∑ i ∈ s, Measure.dirac (x i)) ∧
        ∫ t, f t ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hda : Integrable f (Measure.dirac (x a)) := integrable_dirac (by simp)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨hda.add_measure ih.1, by rw [integral_add_measure hda ih.1, integral_dirac, ih.2]⟩
  rw [logGasEmpiricalMeasure_def, integral_smul_measure, (hsum Finset.univ).2, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- Centered linear statistic `L_N(f) = ∑_{i=1}^N f(x_i) - N ∫ f dμ`. -/
def linearStat {N : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, f (x i)) - (N : ℝ) * ∫ t, f t ∂μ

/-- Definitional expansion of `ProbabilityTheory.linearStat`. -/
theorem linearStat_def {N : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin N → ℝ) :
    linearStat μ f x = (∑ i : Fin N, f (x i)) - (N : ℝ) * ∫ t, f t ∂μ := rfl

/-- Constant-shift invariance of `linearStat` when `μ` is a probability measure. -/
theorem linearStat_add_const {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) (c : ℝ) (x : Fin N → ℝ) :
    linearStat μ (fun t ↦ f t + c) x = linearStat μ f x := by
  rw [linearStat_def, linearStat_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_add hf (integrable_const c),
    integral_const, probReal_univ, one_smul]
  ring

/-- `linearStat` vanishes on constant test functions for any probability measure `μ`. -/
@[simp]
theorem linearStat_const {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (x : Fin N → ℝ) :
    linearStat μ (fun _ ↦ c) x = 0 := by
  rw [linearStat_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul]
  ring

/-- Diagonal-extended divided difference `(f s - f t) / (s - t)` for `s ≠ t` and `f'(s)` on the
diagonal `s = t`. -/
def dividedDiff (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  if s = t then deriv f s else (f s - f t) / (s - t)

/-- Definitional expansion of `ProbabilityTheory.dividedDiff`. -/
theorem dividedDiff_def (f : ℝ → ℝ) (s t : ℝ) :
    dividedDiff f s t = if s = t then deriv f s else (f s - f t) / (s - t) := rfl

/-- Diagonal evaluation of `dividedDiff`. -/
@[simp]
theorem dividedDiff_self (f : ℝ → ℝ) (s : ℝ) : dividedDiff f s s = deriv f s := by
  simp [dividedDiff_def]

/-- Off-diagonal evaluation of `dividedDiff`. -/
theorem dividedDiff_of_ne (f : ℝ → ℝ) {s t : ℝ} (h : s ≠ t) :
    dividedDiff f s t = (f s - f t) / (s - t) := by
  simp [dividedDiff_def, h]

/-- Symmetry of `dividedDiff`. -/
theorem dividedDiff_comm (f : ℝ → ℝ) (s t : ℝ) :
    dividedDiff f s t = dividedDiff f t s := by
  by_cases h : s = t
  · subst h; rfl
  · rw [dividedDiff_of_ne f h, dividedDiff_of_ne f (Ne.symm h), ← neg_sub t s, div_neg,
      ← neg_div, neg_sub]

/-- Mean-value bound on `dividedDiff`: if `f` is differentiable on `ℝ` with `|f'(u)| ≤ M`
everywhere, then `|dividedDiff f s t| ≤ M` for all `s, t ∈ ℝ`. -/
theorem abs_dividedDiff_le_of_abs_deriv_le {f : ℝ → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ u : ℝ, |deriv f u| ≤ M) (s t : ℝ) :
    |dividedDiff f s t| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (deriv f 0)).trans (hM 0)
  by_cases h : s = t
  · subst h; rw [dividedDiff_self]; exact hM s
  · rw [dividedDiff_of_ne f h, abs_div]
    have hmv : ‖f s - f t‖ ≤ M * ‖s - t‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hf u)
        (fun u _ ↦ by simpa [Real.norm_eq_abs] using hM u) (mem_univ t) (mem_univ s)
    simp only [Real.norm_eq_abs] at hmv
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr hmv

/-- Signed empirical discrepancy `N⁻¹ ∑_{i=1}^N g(x_i) - ∫ g dμ = ∫ g d(μ_N - μ)`. -/
def signedEmpiricalDiff {N : ℕ} (μ : Measure ℝ) (x : Fin N → ℝ) (g : ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (∑ i : Fin N, g (x i)) - ∫ t, g t ∂μ

/-- Definitional expansion of `ProbabilityTheory.signedEmpiricalDiff`. -/
theorem signedEmpiricalDiff_def {N : ℕ} (μ : Measure ℝ) (x : Fin N → ℝ) (g : ℝ → ℝ) :
    signedEmpiricalDiff μ x g = (N : ℝ)⁻¹ * (∑ i : Fin N, g (x i)) - ∫ t, g t ∂μ := rfl

private lemma abs_signedEmpiricalDiff_le {N : ℕ} (hN : 0 < N) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : Fin N → ℝ) {g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t : ℝ, |g t| ≤ B) :
    |signedEmpiricalDiff μ x g| ≤ 2 * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [signedEmpiricalDiff_def]
  have h1 : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (x i)| ≤ B := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hs : |∑ i : Fin N, g (x i)| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, g (x i)|
          ≤ ∑ i : Fin N, |g (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ ↦ hg (x i)
        _ = (N : ℝ) * B := by simp [nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (x i)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNpos.le)
      _ = B := inv_mul_cancel_left₀ hNpos.ne' B
  have h2 : |∫ t, g t ∂μ| ≤ B := by
    by_cases hint : Integrable g μ
    · calc |∫ t, g t ∂μ|
          ≤ ∫ t, |g t| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _t, B ∂μ := integral_mono hint.abs (integrable_const B) hg
        _ = B := by simp
    · rw [integral_undef hint, abs_zero]; exact hB
  calc |(N : ℝ)⁻¹ * (∑ i : Fin N, g (x i)) - ∫ t, g t ∂μ|
      ≤ |(N : ℝ)⁻¹ * (∑ i : Fin N, g (x i))| + |∫ t, g t ∂μ| := abs_sub _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- Double-integral log-gas anisotropy functional
`A_N(f) = N^2 ∬ dividedDiff f s t d(μ_N - μ)(s) d(μ_N - μ)(t)`. -/
def logGasAnisotropy {N : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) ^ 2 *
    signedEmpiricalDiff μ x (fun s ↦ signedEmpiricalDiff μ x (fun t ↦ dividedDiff f s t))

/-- Definitional expansion of `ProbabilityTheory.logGasAnisotropy`. -/
theorem logGasAnisotropy_def {N : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin N → ℝ) :
    logGasAnisotropy μ f x =
      (N : ℝ) ^ 2 *
        signedEmpiricalDiff μ x (fun s ↦ signedEmpiricalDiff μ x (fun t ↦ dividedDiff f s t)) :=
  rfl

/-- Deterministic Lipschitz bound on the anisotropy functional: for `N ≥ 1`, any probability
measure `μ`, and any differentiable `f : ℝ → ℝ` with `|f'(u)| ≤ M` everywhere,
`|logGasAnisotropy μ f x| ≤ 4 * N^2 * M`. -/
theorem abs_logGasAnisotropy_le_four_mul_sq_mul {N : ℕ} (hN : 0 < N) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ u : ℝ, |deriv f u| ≤ M) (x : Fin N → ℝ) :
    |logGasAnisotropy μ f x| ≤ 4 * (N : ℝ) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (deriv f 0)).trans (hM 0)
  rw [logGasAnisotropy_def, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hinner : ∀ s : ℝ, |signedEmpiricalDiff μ x (fun t ↦ dividedDiff f s t)| ≤ 2 * M :=
    fun s ↦ abs_signedEmpiricalDiff_le hN μ x hM0
      (fun t ↦ abs_dividedDiff_le_of_abs_deriv_le hf hM s t)
  have houter : |signedEmpiricalDiff μ x
      (fun s ↦ signedEmpiricalDiff μ x (fun t ↦ dividedDiff f s t))| ≤ 2 * (2 * M) :=
    abs_signedEmpiricalDiff_le hN μ x (by positivity) hinner
  nlinarith [sq_nonneg (N : ℝ)]

/-- Logarithmic energy functional `E_V(μ) = ∫ V(x) dμ(x) - ∬ log |x - y| dμ(x) dμ(y)`. -/
def logEnergyFunctional (V : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  (∫ x, V x ∂μ) - ∫ x, (∫ y, Real.log |x - y| ∂μ) ∂μ

/-- Definitional expansion of `ProbabilityTheory.logEnergyFunctional`. -/
theorem logEnergyFunctional_def (V : ℝ → ℝ) (μ : Measure ℝ) :
    logEnergyFunctional V μ = (∫ x, V x ∂μ) - ∫ x, (∫ y, Real.log |x - y| ∂μ) ∂μ := rfl

/-- Differential entropy `Ent[μ] = -∫ log (dμ/dx)(x) dμ(x)` of a measure on `ℝ` with respect to
Lebesgue measure. -/
def differentialEntropy (μ : Measure ℝ) : ℝ :=
  -∫ x, Real.log ((μ.rnDeriv volume x).toReal) ∂μ

/-- Definitional expansion of `ProbabilityTheory.differentialEntropy`. -/
theorem differentialEntropy_def (μ : Measure ℝ) :
    differentialEntropy μ = -∫ x, Real.log ((μ.rnDeriv volume x).toReal) ∂μ := rfl

end Observables

/-! ### 3. Freud Potential and Ullman Equilibrium Distribution -/

section FreudUllman

/-- Freud potential normalization constant `c_p = Γ(p/2) Γ(1/2) / Γ((p+1)/2)` calibrating the
equilibrium support to `[-1, 1]`. -/
def freudConst (p : ℝ) : ℝ :=
  Real.Gamma (p / 2) * Real.Gamma (1 / 2) / Real.Gamma ((p + 1) / 2)

/-- Definitional expansion of `ProbabilityTheory.freudConst`. -/
theorem freudConst_def (p : ℝ) :
    freudConst p = Real.Gamma (p / 2) * Real.Gamma (1 / 2) / Real.Gamma ((p + 1) / 2) := rfl

/-- Strict positivity of `freudConst p` for `p > 0`. -/
theorem freudConst_pos {p : ℝ} (hp : 0 < p) : 0 < freudConst p := by
  rw [freudConst_def]
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by norm_num)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- At `p = 2`, the Freud constant equals `2`. -/
@[simp]
theorem freudConst_two : freudConst 2 = 2 := by
  rw [freudConst_def]
  norm_num [Real.Gamma_one]
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  rw [h32]
  have hg : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hg]

/-- Freud potential `V_p(x) = c_p |x|^p`. -/
def freudPotential (p : ℝ) (x : ℝ) : ℝ :=
  freudConst p * |x| ^ p

/-- Definitional expansion of `ProbabilityTheory.freudPotential`. -/
theorem freudPotential_def (p : ℝ) (x : ℝ) :
    freudPotential p x = freudConst p * |x| ^ p := rfl

/-- Evenness of `freudPotential p`. -/
@[simp]
theorem freudPotential_neg (p : ℝ) (x : ℝ) :
    freudPotential p (-x) = freudPotential p x := by
  simp [freudPotential_def]

/-- Nonnegativity of `freudPotential p` for `p > 0`. -/
theorem freudPotential_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ freudPotential p x :=
  mul_nonneg (freudConst_pos hp).le (Real.rpow_nonneg (abs_nonneg x) p)

/-- At `p = 2`, the Freud potential is `2 x^2`. -/
@[simp]
theorem freudPotential_two (x : ℝ) : freudPotential 2 x = 2 * x ^ 2 := by
  rw [freudPotential_def, freudConst_two, Real.rpow_ofNat, sq_abs]

/-- Ullman equilibrium density on `[-1, 1]` associated with `freudPotential p`. For `p > 1`, it is
continuous on `[-1, 1]` with removable-singularity value `p / ((p - 1) π)` at `x = 0`; for
`0 < p ≤ 1`, the density diverges as `x → 0` (the value at the single point `x = 0` does not affect
`ullmanMeasure p`). -/
def ullmanDensity (p : ℝ) (x : ℝ) : ℝ :=
  if x = 0 then p / ((p - 1) * Real.pi)
  else if |x| ≤ 1 then
    (p * |x| ^ (p - 1) / Real.pi) * ∫ y in Ioc |x| 1, y ^ (-p) / Real.sqrt (1 - y ^ 2)
  else 0

/-- Definitional expansion of `ProbabilityTheory.ullmanDensity`. -/
theorem ullmanDensity_def (p : ℝ) (x : ℝ) :
    ullmanDensity p x =
      if x = 0 then p / ((p - 1) * Real.pi)
      else if |x| ≤ 1 then
        (p * |x| ^ (p - 1) / Real.pi) * ∫ y in Ioc |x| 1, y ^ (-p) / Real.sqrt (1 - y ^ 2)
      else 0 := rfl

/-- Evaluation of `ullmanDensity` for `0 < |x| ≤ 1` in interval-integral form. -/
theorem ullmanDensity_of_ne_zero_of_abs_le_one (p : ℝ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    ullmanDensity p x =
      (p * |x| ^ (p - 1) / Real.pi) * ∫ y in |x|..1, y ^ (-p) / Real.sqrt (1 - y ^ 2) := by
  rw [ullmanDensity_def, intervalIntegral.integral_of_le hx1]
  simp only [hx0, hx1, ↓reduceIte]

/-- Evenness of `ullmanDensity p`. -/
@[simp]
theorem ullmanDensity_neg (p : ℝ) (x : ℝ) :
    ullmanDensity p (-x) = ullmanDensity p x := by
  simp [ullmanDensity_def, neg_eq_zero]

/-- Vanishing of `ullmanDensity p` outside `(-1, 1)` (including at `±1`). -/
theorem ullmanDensity_eq_zero_of_one_le_abs (p : ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    ullmanDensity p x = 0 := by
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hx; linarith
  rw [ullmanDensity_def]; simp only [hx0, ↓reduceIte]
  by_cases hle : |x| ≤ 1
  · simp [le_antisymm hle hx]
  · simp [hle]

/-- Nonnegativity of `ullmanDensity p` on `ℝ \ {0}` for `p > 0`. -/
theorem ullmanDensity_nonneg_of_ne_zero {p : ℝ} (hp : 0 < p) {x : ℝ} (hx0 : x ≠ 0) :
    0 ≤ ullmanDensity p x := by
  rw [ullmanDensity_def]; simp only [hx0, ↓reduceIte]
  split_ifs with hx1
  · refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_)
    exact div_nonneg (Real.rpow_nonneg (lt_of_lt_of_le (abs_pos.mpr hx0) hy.1.le).le _)
      (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Nonnegativity of `ullmanDensity p` everywhere on `ℝ` for `1 < p`. -/
theorem ullmanDensity_nonneg {p : ℝ} (hp : 1 < p) (x : ℝ) :
    0 ≤ ullmanDensity p x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [ullmanDensity_def]; simp only [↓reduceIte]
    have hp1 : 0 < p - 1 := by linarith
    positivity
  · exact ullmanDensity_nonneg_of_ne_zero (lt_trans zero_lt_one hp) hx0

private lemma integral_Ioc_inv_sq_sqrt_one_sub_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ y in Ioc a 1, y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) = Real.sqrt (1 - a ^ 2) / a := by
  set F : ℝ → ℝ := fun y ↦ -Real.sqrt (1 - y ^ 2) / y
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) y := by
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * y)) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
        (-(2 * y) / (2 * Real.sqrt (1 - y ^ 2))) y := hsub.sqrt h1y.ne'
    have hq : HasDerivAt F
        ((-(-(2 * y) / (2 * Real.sqrt (1 - y ^ 2))) * y - (-Real.sqrt (1 - y ^ 2)) * 1) /
          y ^ 2) y := (hsq.neg).div (hasDerivAt_id y) hy0
    refine hq.congr_deriv ?_
    have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y
    have hsq_eq : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) = 1 - y ^ 2 :=
      Real.mul_self_sqrt h1y.le
    have hy2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.1.le, Real.rpow_natCast]
    rw [hy2]; field_simp [hy0, hsqrt_pos.ne']; nlinarith [hsq_eq]
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - a) / ((n : ℝ) + 2)
  have hb_tend : Tendsto b atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hb_mem : ∀ n : ℕ, a < b n ∧ b n < 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (1 - a) / ((n : ℝ) + 2) < 1 - a :=
      div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < (1 - a) / ((n : ℝ) + 2) := div_pos (by linarith) hn
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hcov : AECover (volume.restrict (Ioc a 1)) atTop (fun n ↦ Ioc a (b n)) :=
    aecover_Ioc_of_Ioc tendsto_const_nhds hb_tend
  have hint_n : ∀ n : ℕ,
      IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) (Ioc a (b n)) volume := by
    intro n
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) (Icc a (b n)) :=
      ContinuousOn.div
        (ContinuousOn.rpow_const continuousOn_id fun _ hy ↦ Or.inl (lt_of_lt_of_le ha0 hy.1).ne')
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2)))
        fun _ hy ↦ (Real.sqrt_pos.mpr (by nlinarith [ha0, hy.1, hy.2, (hb_mem n).2])).ne'
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval_n : ∀ n : ℕ,
      (∫ y in Ioc a (b n), y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) = F (b n) - F a := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (hb_mem n).1.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_mem n).1.le).mpr (hint_n n))
    rw [uIcc_of_le (hb_mem n).1.le] at hy
    exact hderiv y ⟨lt_of_lt_of_le ha0 hy.1, lt_of_le_of_lt hy.2 (hb_mem n).2⟩
  have hF_tend : Tendsto (fun n : ℕ ↦ F (b n) - F a) atTop (𝓝 (0 - F a)) := by
    have hcont1 : ContinuousAt F 1 :=
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).neg.continuousAt
        ).div continuousAt_id one_ne_zero
    have hF1 : F 1 = 0 := by simp [F]
    simpa [hF1] using (hcont1.tendsto.comp hb_tend).sub_const (F a)
  have hlim : (∫ y in Ioc a 1, y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)) = 0 - F a := by
    refine hcov.integral_eq_of_tendsto_of_nonneg_ae (0 - F a) ?_
      (fun n ↦ (hint_n n).mono_measure Measure.restrict_le_self) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact div_nonneg (Real.rpow_nonneg (lt_trans ha0 hy.1).le _) (Real.sqrt_nonneg _)
    · have heq_n : ∀ n : ℕ,
          (∫ y in Ioc a (b n), y ^ (-2 : ℝ) / Real.sqrt (1 - y ^ 2)
              ∂volume.restrict (Ioc a 1)) = F (b n) - F a := fun n ↦ by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (hb_mem n).2.le), hval_n n]
      simp_rw [heq_n]; exact hF_tend
  rw [hlim]; dsimp [F]; ring

/-- Exact specialization at `p = 2`: `ullmanDensity 2` equals Wigner's semicircle density
`(2 / π) √(1 - x^2)` everywhere on `ℝ`. -/
theorem ullmanDensity_two (x : ℝ) :
    ullmanDensity 2 x = if |x| ≤ 1 then (2 / Real.pi) * Real.sqrt (1 - x ^ 2) else 0 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [ullmanDensity_def]; simp; ring
  · by_cases hx1 : |x| < 1
    · rw [ullmanDensity_def]; simp only [hx0, hx1.le, ↓reduceIte]
      rw [integral_Ioc_inv_sq_sqrt_one_sub_sq (abs_pos.mpr hx0) hx1]
      have habs : |x| ≠ 0 := (abs_pos.mpr hx0).ne'
      norm_num; field_simp [habs, Real.pi_ne_zero]
    · push Not at hx1
      rw [ullmanDensity_eq_zero_of_one_le_abs 2 hx1]
      by_cases heq : |x| ≤ 1
      · have hsq : x ^ 2 = 1 := by rw [← sq_abs, le_antisymm heq hx1]; norm_num
        simp [heq, hsq]
      · simp [heq]

/-- Canonical Ullman equilibrium measure `μ_V` on `ℝ` with density `ullmanDensity p`. -/
def ullmanMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ullmanDensity p x)

/-- Definitional expansion of `ProbabilityTheory.ullmanMeasure`. -/
theorem ullmanMeasure_def (p : ℝ) :
    ullmanMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (ullmanDensity p x) := rfl

private lemma prod_odd_div_even_eq_choose (k : ℕ) :
    (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) =
      (2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 2 by ring]
    have hc1 : Nat.choose (2 * n + 2) (n + 1) * (n + 1) =
        (2 * n + 2) * Nat.choose (2 * n + 1) n :=
      (Nat.add_one_mul_choose_eq (2 * n + 1) n).symm
    have hc2 : Nat.choose (2 * n + 1) n * (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
      have h := (Nat.add_one_mul_choose_eq (2 * n) n).symm
      have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
        simpa [show 2 * n + 1 - n = n + 1 by omega] using
          Nat.choose_symm (by omega : n ≤ 2 * n + 1)
      rwa [hsym] at h
    have hmul : (Nat.choose (2 * n + 2) (n + 1) : ℝ) * (2 * (n : ℝ) + 2) =
        4 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
      have hc1' : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n :=
        Nat.mul_right_cancel (Nat.succ_pos n) (by linarith [hc1])
      have hnat : Nat.choose (2 * n + 2) (n + 1) * (2 * n + 2) =
          4 * (2 * n + 1) * Nat.choose (2 * n) n := by
        calc Nat.choose (2 * n + 2) (n + 1) * (2 * n + 2)
            = 4 * (Nat.choose (2 * n + 1) n * (n + 1)) := by rw [hc1']; ring
          _ = 4 * (2 * n + 1) * Nat.choose (2 * n) n := by rw [hc2]; ring
      exact_mod_cast hnat
    have hzpow : (2 : ℝ) ^ (-(2 * ((n + 1 : ℕ) : ℤ))) = (2 : ℝ) ^ (-(2 * (n : ℤ))) / 4 := by
      rw [show -(2 * ((n + 1 : ℕ) : ℤ)) = -(2 * (n : ℤ)) - 2 by push_cast; ring,
        zpow_sub₀ (by norm_num)]; norm_num
    rw [hzpow]
    have hn2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    calc (2 : ℝ) ^ (-(2 * (n : ℤ))) * (Nat.choose (2 * n) n : ℝ) *
            ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))
        = ((2 : ℝ) ^ (-(2 * (n : ℤ))) / (4 * (2 * (n : ℝ) + 2))) *
            (4 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ)) := by field_simp [hn2]
      _ = (2 : ℝ) ^ (-(2 * (n : ℤ))) / 4 * (Nat.choose (2 * n + 2) (n + 1) : ℝ) := by
          rw [← hmul]; field_simp [hn2]

private lemma integral_Ioo_even_pow_div_sqrt_one_sub_sq (k : ℕ) :
    (∫ y in Ioo (0 : ℝ) 1, y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) =
      (Real.pi / 2) * (2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) := by
  let Φ : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..θ, Real.sin t ^ (2 * k)
  let G : ℝ → ℝ := fun y ↦ Φ (Real.arcsin y)
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (Real.sin θ ^ (2 * k)) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_sin.pow (2 * k)).intervalIntegrable 0 θ)
      ((Real.continuous_sin.pow (2 * k)).stronglyMeasurableAtFilter volume (𝓝 θ))
      (Real.continuous_sin.pow (2 * k)).continuousAt
  have hG_cont : Continuous G :=
    (continuous_iff_continuousAt.mpr fun θ ↦ (hΦ_deriv θ).continuousAt).comp Real.continuous_arcsin
  have hG_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) y := fun y hy ↦ by
    have hd := (hΦ_deriv (Real.arcsin y)).comp y
      (Real.hasDerivAt_arcsin (by linarith [hy.1] : y ≠ -1) (by linarith [hy.2] : y ≠ 1))
    refine hd.congr_deriv ?_
    rw [Real.sin_arcsin (by linarith [hy.1]) hy.2.le]; ring
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_tend : Tendsto b atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hb_mem : ∀ n : ℕ, (1 / 3 : ℝ) < b n ∧ b n < 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := div_pos zero_lt_one hn
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
  have hab : ∀ n : ℕ, 0 < a n ∧ a n < b n := fun n ↦ by
    have ha_le : a n ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨div_pos zero_lt_one (by positivity), lt_of_le_of_lt ha_le (hb_mem n).1⟩
  have hcov : AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop (fun n ↦ Ioc (a n) (b n)) :=
    aecover_Ioo_of_Ioc ha_tend hb_tend
  have hint_n : ∀ n : ℕ,
      IntegrableOn (fun y : ℝ ↦ y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) (Ioc (a n) (b n)) volume := by
    intro n
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (2 * k) / Real.sqrt (1 - y ^ 2))
        (Icc (a n) (b n)) := by
      refine ContinuousOn.div (continuousOn_pow _)
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2))) ?_
      intro y hy
      exact (Real.sqrt_pos.mpr (by nlinarith [(hab n).1, hy.1, hy.2, (hb_mem n).2])).ne'
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval_n : ∀ n : ℕ,
      (∫ y in Ioc (a n) (b n), y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) = G (b n) - G (a n) := by
    intro n
    rw [← intervalIntegral.integral_of_le (hab n).2.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n).2.le).mpr (hint_n n))
    rw [uIcc_of_le (hab n).2.le] at hy
    exact hG_deriv y ⟨lt_of_lt_of_le (hab n).1 hy.1, lt_of_le_of_lt hy.2 (hb_mem n).2⟩
  have hlim : (∫ y in Ioo (0 : ℝ) 1, y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) = G 1 - G 0 := by
    refine hcov.integral_eq_of_tendsto_of_nonneg_ae (G 1 - G 0) ?_
      (fun n ↦ (hint_n n).mono_measure Measure.restrict_le_self) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact div_nonneg (pow_nonneg hy.1.le _) (Real.sqrt_nonneg _)
    · have hsub_n : ∀ n : ℕ, Ioc (a n) (b n) ⊆ Ioo (0 : ℝ) 1 := fun n y hy ↦
        ⟨lt_of_lt_of_le (hab n).1 hy.1.le, lt_of_le_of_lt hy.2 (hb_mem n).2⟩
      have heq_n : ∀ n : ℕ,
          (∫ y in Ioc (a n) (b n), y ^ (2 * k) / Real.sqrt (1 - y ^ 2)
              ∂volume.restrict (Ioo (0 : ℝ) 1)) = G (b n) - G (a n) := fun n ↦ by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (hsub_n n), hval_n n]
      simp_rw [heq_n]
      exact (hG_cont.continuousAt.tendsto.comp hb_tend).sub
        (hG_cont.continuousAt.tendsto.comp ha_tend)
  rw [hlim]
  have hG0 : G 0 = 0 := by simp [G, Φ]
  have hG1 : G 1 = Φ (Real.pi / 2) := by simp [G]
  rw [hG0, hG1, sub_zero]
  have hhalf : 2 * Φ (Real.pi / 2) = ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * k) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_sin.pow (2 * k)).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      ((Real.continuous_sin.pow (2 * k)).intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    have hsym : (∫ t in (Real.pi / 2)..Real.pi, Real.sin t ^ (2 * k)) = Φ (Real.pi / 2) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.sin u ^ (2 * k))
        Real.pi (a := 0) (b := Real.pi / 2)
      simp only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_sub] at hc
      exact hc.symm
    dsimp [Φ] at hsym ⊢
    dsimp only [Pi.pow_apply] at hsplit
    linarith [hsplit, hsym]
  have heven := integral_sin_pow_even k
  rw [prod_odd_div_even_eq_choose k] at heven
  linarith

private lemma measurable_ullmanDensity (p : ℝ) : Measurable (ullmanDensity p) := by
  let T : Set (ℝ × ℝ) := {xy | 0 < |xy.1| ∧ |xy.1| < xy.2 ∧ xy.2 ≤ 1}
  have hT : MeasurableSet T :=
    ((continuous_abs.comp continuous_fst).isOpen_preimage _ isOpen_Ioi).measurableSet.inter
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (continuous_const (y := (1 : ℝ)))).measurableSet)
  let K : ℝ × ℝ → ℝ≥0∞ :=
    T.indicator fun xy ↦ ENNReal.ofReal (xy.2 ^ (-p) / Real.sqrt (1 - xy.2 ^ 2))
  have hK : Measurable K :=
    Measurable.indicator
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_snd.pow_const (-p)).div
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (measurable_snd.pow_const 2))))) hT
  have hint_eq : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 →
      (∫ y in Ioc |x| 1, y ^ (-p) / Real.sqrt (1 - y ^ 2)) = (∫⁻ y, K (x, y)).toReal := by
    intro x hx0 hx1
    have hslice : (fun y : ℝ ↦ K (x, y)) =
        (Ioc |x| 1).indicator fun y ↦ ENNReal.ofReal (y ^ (-p) / Real.sqrt (1 - y ^ 2)) := by
      ext y; by_cases hy : y ∈ Ioc |x| 1
      · have hm : (x, y) ∈ T := ⟨abs_pos.mpr hx0, hy.1, hy.2⟩; simp [K, hm, hy]
      · have hnot : (x, y) ∉ T := fun hm ↦ hy ⟨hm.2.1, hm.2.2⟩; simp [K, hnot, hy]
    rw [hslice, lintegral_indicator measurableSet_Ioc]
    by_cases hlt : |x| < 1
    · have hbase : IntegrableOn (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2))
          (Ioo (0 : ℝ) 1) volume := by
        have h1 := integral_Ioo_even_pow_div_sqrt_one_sub_sq 0
        simp only [mul_zero, pow_zero] at h1
        by_contra hnot; rw [integral_undef hnot] at h1; simp at h1; linarith [Real.pi_pos]
      have hioc : IntegrableOn (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) (Ioc |x| 1) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo (hb := by simp)).mpr
          (hbase.mono_set (Ioo_subset_Ioo_left (abs_pos.mpr hx0).le))
      have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-p) / Real.sqrt (1 - y ^ 2))
          (Ioc |x| 1) volume := by
        refine (hioc.const_mul (max (|x| ^ (-p)) 1)).mono'
          (((measurable_id.pow_const (-p)).div
            (Real.continuous_sqrt.measurable.comp
              (measurable_const.sub (measurable_id.pow_const 2)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hypos : 0 < y := lt_trans (abs_pos.mpr hx0) hy.1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hypos.le _)
          (Real.sqrt_nonneg _))]
        have hle_m : y ^ (-p) ≤ max (|x| ^ (-p)) 1 := by
          by_cases hp0 : 0 ≤ p
          · refine le_trans ?_ (le_max_left _ _)
            rw [Real.rpow_neg hypos.le, Real.rpow_neg (abs_pos.mpr hx0).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (abs_pos.mpr hx0) p)
              (Real.rpow_le_rpow (abs_nonneg x) hy.1.le hp0)
          · push Not at hp0
            have h1p : y ^ (-p) ≤ 1 := by
              simpa using Real.rpow_le_rpow hypos.le hy.2 (by linarith : 0 ≤ -p)
            exact h1p.trans (le_max_right _ _)
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hle_m (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hnn : 0 ≤ ∫ y in Ioc |x| 1, y ^ (-p) / Real.sqrt (1 - y ^ 2) :=
        setIntegral_nonneg measurableSet_Ioc fun y hy ↦
          div_nonneg (Real.rpow_nonneg (lt_trans (abs_pos.mpr hx0) hy.1).le _) (Real.sqrt_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint, ENNReal.toReal_ofReal hnn]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact div_nonneg (Real.rpow_nonneg (lt_trans (abs_pos.mpr hx0) hy.1).le _)
        (Real.sqrt_nonneg _)
    · simp [le_antisymm hx1 (not_lt.mp hlt)]
  have heq_fn : ullmanDensity p = fun x ↦
      if x = 0 then p / ((p - 1) * Real.pi)
      else if |x| ≤ 1 then (p * |x| ^ (p - 1) / Real.pi) * (∫⁻ y, K (x, y)).toReal
      else 0 := by
    ext x; by_cases hx0 : x = 0
    · simp [ullmanDensity_def, hx0]
    · by_cases hx1 : |x| ≤ 1 <;> simp [ullmanDensity_def, hx0, hx1, hint_eq]
  rw [heq_fn]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measurable.ite
    ((isClosed_le continuous_abs (continuous_const (y := (1 : ℝ)))).measurableSet)
    ?_ measurable_const
  exact ((measurable_const.mul (continuous_abs.measurable.pow_const (p - 1))).div_const
    Real.pi).mul hK.lintegral_prod_right'.ennreal_toReal

/-- Closed-form even moments of the Ullman equilibrium measure (`p > 0`, `k ∈ ℕ`):
`∫ x, x^(2k) ∂(ullmanMeasure p) = 2^(-2k) * C(2k, k) * (p / (p + 2k))`. -/
theorem integral_even_pow_ullmanMeasure {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k) ∂(ullmanMeasure p)) =
      (2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) * (p / (p + 2 * (k : ℝ))) := by
  have hmeas_d : Measurable (ullmanDensity p) := measurable_ullmanDensity p
  have hmeas_enn : Measurable (fun x ↦ ENNReal.ofReal (ullmanDensity p x)) :=
    ENNReal.continuous_ofReal.measurable.comp hmeas_d
  have hnn_ae : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ ullmanDensity p x := by
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with x hx
    exact ullmanDensity_nonneg_of_ne_zero hp hx
  let D : Set (ℝ × ℝ) := {xy | 0 < xy.1 ∧ xy.1 < xy.2 ∧ xy.2 < 1}
  have hD : MeasurableSet D :=
    (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_Iio.preimage continuous_snd).measurableSet)
  let F : ℝ × ℝ → ℝ≥0∞ := D.indicator fun xy ↦
    ENNReal.ofReal ((2 * p / Real.pi) * xy.1 ^ (2 * (k : ℝ) + p - 1) *
      (xy.2 ^ (-p) / Real.sqrt (1 - xy.2 ^ 2)))
  have hF_meas : Measurable F :=
    Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp <|
      (measurable_const.mul (measurable_fst.pow_const _)).mul
        ((measurable_snd.pow_const (-p)).div
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (measurable_snd.pow_const 2))))) hD
  have h_y_slice : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫⁻ y : ℝ, F (x, y)) = ENNReal.ofReal (2 * x ^ (2 * k) * ullmanDensity p x) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have habs : |x| = x := abs_of_pos hx.1
    have h1 : (fun y : ℝ ↦ F (x, y)) =
        (Ioo x 1).indicator fun y ↦
          ENNReal.ofReal ((2 * p * x ^ (2 * k) * x ^ (p - 1) / Real.pi) *
            (y ^ (-p) / Real.sqrt (1 - y ^ 2))) := by
      ext y; by_cases hy : y ∈ Ioo x 1
      · have hm : (x, y) ∈ D := ⟨hx.1, hy.1, hy.2⟩
        simp only [F, Set.indicator_of_mem hm, Set.indicator_of_mem hy]; congr 1
        rw [show 2 * (k : ℝ) + p - 1 = ((2 * k : ℕ) : ℝ) + (p - 1) by push_cast; ring,
          Real.rpow_add hx.1, Real.rpow_natCast]; ring
      · have hm : (x, y) ∉ D := fun h ↦ hy ⟨h.2.1, h.2.2⟩; simp [F, hm, hy]
    rw [h1, lintegral_indicator measurableSet_Ioo]
    have hc_nn : 0 ≤ 2 * p * x ^ (2 * k) * x ^ (p - 1) / Real.pi := by
      have : 0 ≤ x ^ (2 * k) := pow_nonneg hx.1.le _
      have : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx.1.le _
      positivity
    simp_rw [ENNReal.ofReal_mul hc_nn]
    have hmy : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (-p) / Real.sqrt (1 - y ^ 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const (-p)).div
          (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))
    rw [lintegral_const_mul _ hmy,
      show (∫⁻ y in Ioo x 1, ENNReal.ofReal (y ^ (-p) / Real.sqrt (1 - y ^ 2))) =
        ∫⁻ y in Ioc x 1, ENNReal.ofReal (y ^ (-p) / Real.sqrt (1 - y ^ 2)) by
        rw [← restrict_Ioo_eq_restrict_Ioc]]
    have hint_y : IntegrableOn (fun y : ℝ ↦ y ^ (-p) / Real.sqrt (1 - y ^ 2)) (Ioc x 1) volume := by
      have hbase : IntegrableOn (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) (Ioo (0 : ℝ) 1) volume := by
        have h0 := integral_Ioo_even_pow_div_sqrt_one_sub_sq 0
        simp only [mul_zero, pow_zero] at h0
        by_contra hnot; rw [integral_undef hnot] at h0; simp at h0; linarith [Real.pi_pos]
      have hioc : IntegrableOn (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) (Ioc x 1) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo (hb := by simp)).mpr
          (hbase.mono_set (Ioo_subset_Ioo_left hx.1.le))
      refine (hioc.const_mul (x ^ (-p))).mono'
        (((measurable_id.pow_const (-p)).div
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (measurable_id.pow_const 2)))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hypos : 0 < y := lt_trans hx.1 hy.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hypos.le _)
        (Real.sqrt_nonneg _))]
      have hle_p : y ^ (-p) ≤ x ^ (-p) := by
        rw [Real.rpow_neg hypos.le, Real.rpow_neg hx.1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx.1 p) (Real.rpow_le_rpow hx.1.le hy.1.le hp.le)
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hle_p (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y, ← ENNReal.ofReal_mul hc_nn]
    · congr 1
      rw [ullmanDensity_def]; simp only [hx0, habs, hx.2.le, ↓reduceIte]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact div_nonneg (Real.rpow_nonneg (lt_trans hx.1 hy.1).le _) (Real.sqrt_nonneg _)
  have h_x_slice : ∀ y ∈ Ioo (0 : ℝ) 1,
      (∫⁻ x : ℝ, F (x, y)) =
        ENNReal.ofReal ((2 * p / ((p + 2 * (k : ℝ)) * Real.pi)) *
          (y ^ (2 * k) / Real.sqrt (1 - y ^ 2))) := by
    intro y hy
    have h1 : (fun x : ℝ ↦ F (x, y)) =
        (Ioo 0 y).indicator fun x ↦
          ENNReal.ofReal (((2 * p / Real.pi) * (y ^ (-p) / Real.sqrt (1 - y ^ 2))) *
            x ^ (2 * (k : ℝ) + p - 1)) := by
      ext x; by_cases hx : x ∈ Ioo 0 y
      · have hm : (x, y) ∈ D := ⟨hx.1, hx.2, hy.2⟩
        simp only [F, Set.indicator_of_mem hm, Set.indicator_of_mem hx]; congr 1; ring
      · have hm : (x, y) ∉ D := fun h ↦ hx ⟨h.1, h.2.1⟩; simp [F, hm, hx]
    rw [h1, lintegral_indicator measurableSet_Ioo]
    have hc_nn : 0 ≤ (2 * p / Real.pi) * (y ^ (-p) / Real.sqrt (1 - y ^ 2)) :=
      mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hy.1.le _) (Real.sqrt_nonneg _))
    have hexp_gt : -1 < 2 * (k : ℝ) + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint_x : IntegrableOn (fun x : ℝ ↦ x ^ (2 * (k : ℝ) + p - 1)) (Ioc 0 y) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp_gt)
    rw [restrict_Ioo_eq_restrict_Ioc]
    simp_rw [ENNReal.ofReal_mul hc_nn]
    have hmx : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * (k : ℝ) + p - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)
    rw [lintegral_const_mul _ hmx, ← ofReal_integral_eq_lintegral_ofReal hint_x,
      ← intervalIntegral.integral_of_le hy.1.le, integral_rpow (Or.inl hexp_gt),
      Real.zero_rpow (by linarith : 2 * (k : ℝ) + p - 1 + 1 ≠ 0), sub_zero,
      ← ENNReal.ofReal_mul hc_nn]
    · congr 1
      rw [show 2 * (k : ℝ) + p - 1 + 1 = p + 2 * (k : ℝ) by ring]
      have hyp_cancel : y ^ (-p) * y ^ (p + 2 * (k : ℝ)) = y ^ (2 * k) := by
        rw [← Real.rpow_add hy.1, show -p + (p + 2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
      have hden_ne : p + 2 * (k : ℝ) ≠ 0 := by positivity
      calc ((2 * p / Real.pi) * (y ^ (-p) / Real.sqrt (1 - y ^ 2))) *
              (y ^ (p + 2 * (k : ℝ)) / (p + 2 * (k : ℝ)))
          = (2 * p / ((p + 2 * (k : ℝ)) * Real.pi)) *
              ((y ^ (-p) * y ^ (p + 2 * (k : ℝ))) / Real.sqrt (1 - y ^ 2)) := by
            field_simp [Real.pi_ne_zero, hden_ne]
        _ = (2 * p / ((p + 2 * (k : ℝ)) * Real.pi)) *
              (y ^ (2 * k) / Real.sqrt (1 - y ^ 2)) := by rw [hyp_cancel]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.rpow_nonneg hx.1.le _
  have htonelli : (∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x, y)) = ∫⁻ y : ℝ, ∫⁻ x : ℝ, F (x, y) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hlhs : (∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x, y)) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * x ^ (2 * k) * ullmanDensity p x) := by
    have hsupp : (fun x : ℝ ↦ ∫⁻ y : ℝ, F (x, y)) =
        (Ioo (0 : ℝ) 1).indicator fun x ↦
          ENNReal.ofReal (2 * x ^ (2 * k) * ullmanDensity p x) := by
      ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, h_y_slice x hx]
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ y : ℝ, F (x, y) = 0 := fun y ↦ by
          have hm : (x, y) ∉ D := fun h ↦ hx ⟨h.1, lt_trans h.2.1 h.2.2⟩; simp [F, hm]
        simp_rw [hzero]; simp
    rw [hsupp, lintegral_indicator measurableSet_Ioo]
  have hrhs : (∫⁻ y : ℝ, ∫⁻ x : ℝ, F (x, y)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) *
        (p / (p + 2 * (k : ℝ)))) := by
    have hsupp : (fun y : ℝ ↦ ∫⁻ x : ℝ, F (x, y)) =
        (Ioo (0 : ℝ) 1).indicator fun y ↦
          ENNReal.ofReal ((2 * p / ((p + 2 * (k : ℝ)) * Real.pi)) *
            (y ^ (2 * k) / Real.sqrt (1 - y ^ 2))) := by
      ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy, h_x_slice y hy]
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ x : ℝ, F (x, y) = 0 := fun x ↦ by
          have hm : (x, y) ∉ D := fun h ↦ hy ⟨lt_trans h.1 h.2.1, h.2.2⟩; simp [F, hm]
        simp_rw [hzero]; simp
    rw [hsupp, lintegral_indicator measurableSet_Ioo]
    have hc_nn : 0 ≤ 2 * p / ((p + 2 * (k : ℝ)) * Real.pi) := by positivity
    have hint_yk : IntegrableOn (fun y : ℝ ↦ y ^ (2 * k) / Real.sqrt (1 - y ^ 2))
        (Ioo (0 : ℝ) 1) volume := by
      have h0 := integral_Ioo_even_pow_div_sqrt_one_sub_sq k
      by_contra hnot; rw [integral_undef hnot] at h0
      have hc_pos : (0 : ℝ) < Nat.choose (2 * k) k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos_r : 0 < (Real.pi / 2) * (2 : ℝ) ^ (-(2 * (k : ℤ))) *
          (Nat.choose (2 * k) k : ℝ) := by positivity
      linarith
    have hint_tot := hint_yk.const_mul (2 * p / ((p + 2 * (k : ℝ)) * Real.pi))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tot]
    · congr 1
      rw [integral_const_mul, integral_Ioo_even_pow_div_sqrt_one_sub_sq k]
      have hden_ne : p + 2 * (k : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hden_ne]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact mul_nonneg hc_nn (div_nonneg (pow_nonneg hy.1.le _) (Real.sqrt_nonneg _))
  have hlhs_full : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * x ^ (2 * k) * ullmanDensity p x) := by
    have hsplit : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) =
        (∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) +
        (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) := by
      have hae : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) =ᵐ[volume]
          (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1).indicator
            (fun x ↦ ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) := by
        have hnull : volume ({-1, 0, 1} : Set ℝ) = 0 :=
          Set.Finite.measure_zero (by simp) volume
        filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
        by_cases hmem : x ∈ Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hge1 : 1 ≤ |x| := by
            by_contra hlt1; push Not at hlt1; rw [abs_lt] at hlt1
            rcases lt_trichotomy x 0 with hneg | rfl | hpos
            · exact hmem (Or.inl ⟨hlt1.1, hneg⟩)
            · exact hx (by simp)
            · exact hmem (Or.inr ⟨hpos, hlt1.2⟩)
          simp [ullmanDensity_eq_zero_of_one_le_abs p hge1]
      rw [lintegral_congr_ae hae,
        lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
        lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr
          fun _ (hx1 : _ ∈ Ioo (-1 : ℝ) 0) (hx2 : _ ∈ Ioo (0 : ℝ) 1) ↦ lt_asymm hx1.2 hx2.1)]
    have hneg_eq : (∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) =
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      let g : ℝ → ℝ≥0∞ :=
        (Ioo (-1 : ℝ) 0).indicator fun x ↦ ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)
      have hmap : ∫⁻ x, g x = ∫⁻ x, g (-x) := by
        conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        exact (Homeomorph.neg ℝ).measurableEmbedding.lintegral_map _
      refine hmap.trans (lintegral_congr fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hnx : -x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        simp [g, hx, hnx, pow_mul, ullmanDensity_neg]
      · have hnx : -x ∉ Ioo (-1 : ℝ) 0 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [g, hx, hnx]
    rw [hsplit, hneg_eq, ← two_mul]
    simp_rw [show ∀ x : ℝ, (2 : ℝ) * x ^ (2 * k) * ullmanDensity p x =
        2 * (x ^ (2 * k) * ullmanDensity p x) from fun _ ↦ by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmd : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_id.pow_const _).mul hmeas_d)
    rw [lintegral_const_mul _ hmd, ENNReal.ofReal_ofNat]
  have heq_lint : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) *
        (p / (p + 2 * (k : ℝ)))) :=
    hlhs_full.trans ((hlhs.symm.trans htonelli).trans hrhs)
  have hint_prod : Integrable (fun x : ℝ ↦ x ^ (2 * k) * ullmanDensity p x) volume := by
    refine ⟨((measurable_id.pow_const _).mul hmeas_d).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_eq' : (fun x : ℝ ↦ ‖x ^ (2 * k) * ullmanDensity p x‖ₑ) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (x ^ (2 * k) * ullmanDensity p x) := by
      filter_upwards [hnn_ae] with x hx
      have hxk : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hxk hx)]
    rw [lintegral_congr_ae hae_eq', heq_lint]; exact ENNReal.ofReal_lt_top
  rw [ullmanMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_enn
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae_smul : (fun x : ℝ ↦ (ENNReal.ofReal (ullmanDensity p x)).toReal • x ^ (2 * k)) =ᵐ[volume]
      fun x ↦ x ^ (2 * k) * ullmanDensity p x := by
    filter_upwards [hnn_ae] with x hx; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hae_smul]
  have hnn_int : 0 ≤ᵐ[volume] fun x : ℝ ↦ x ^ (2 * k) * ullmanDensity p x := by
    filter_upwards [hnn_ae] with x hx
    have hxk : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
    exact mul_nonneg hxk hx
  have hof := (ofReal_integral_eq_lintegral_ofReal hint_prod hnn_int).trans heq_lint
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ (-(2 * (k : ℤ))) * (Nat.choose (2 * k) k : ℝ) *
      (p / (p + 2 * (k : ℝ))) := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_int) hrhs_nn).mp hof

/-- For every `p > 0`, `ullmanMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ullmanMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (ullmanMeasure p) := by
  constructor
  have h0 := integral_even_pow_ullmanMeasure hp 0
  have h1 : (2 : ℝ) ^ (-(2 * ((0 : ℕ) : ℤ))) * (Nat.choose (2 * 0) 0 : ℝ) *
      (p / (p + 2 * ((0 : ℕ) : ℝ))) = 1 := by simp [div_self hp.ne']
  rw [h1] at h0
  rw [ullmanMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hmeas_enn : Measurable (fun x ↦ ENNReal.ofReal (ullmanDensity p x)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_ullmanDensity p)
  rw [ullmanMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_enn
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h0
  simp only [mul_zero, pow_zero, smul_eq_mul, mul_one] at h0
  have hnn_ae : 0 ≤ᵐ[volume] fun x ↦ (ENNReal.ofReal (ullmanDensity p x)).toReal :=
    ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hint : Integrable (fun x ↦ (ENNReal.ofReal (ullmanDensity p x)).toReal) volume := by
    by_contra hnot; rw [integral_undef hnot] at h0; norm_num at h0
  have hl := ofReal_integral_eq_lintegral_ofReal hint hnn_ae
  rw [h0, ENNReal.ofReal_one] at hl
  refine (lintegral_congr fun x ↦ ?_).trans hl.symm
  by_cases hx : 0 ≤ ullmanDensity p x
  · simp [ENNReal.toReal_ofReal hx]
  · push Not at hx; simp [ENNReal.ofReal_of_nonpos hx.le]

/-- Odd moments of `ullmanMeasure p` vanish by symmetry (`p > 0`). -/
theorem integral_odd_pow_ullmanMeasure {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k + 1) ∂(ullmanMeasure p)) = 0 := by
  have _ := isProbabilityMeasure_ullmanMeasure hp
  have hmeas_enn : Measurable (fun x ↦ ENNReal.ofReal (ullmanDensity p x)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_ullmanDensity p)
  rw [ullmanMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_enn
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : ℝ → ℝ := fun x ↦ (ENNReal.ofReal (ullmanDensity p x)).toReal • x ^ (2 * k + 1)
  have hodd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    dsimp [g]; rw [ullmanDensity_neg, Odd.neg_pow ⟨k, rfl⟩, mul_neg]
  have hneg : ∫ x, g x = ∫ x, g (-x) := by
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    exact (Homeomorph.neg ℝ).measurableEmbedding.integral_map g
  simp_rw [hodd, integral_neg] at hneg
  linarith

end FreudUllman

end ProbabilityTheory
