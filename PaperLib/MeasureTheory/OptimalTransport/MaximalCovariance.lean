/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ConvexOrder.Coupling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.ConvexOrder.MultidimStrassen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Maximal Covariance and Martingale Value Functional

This module defines the martingale coupling set `PaperLib.ProbabilityTheory.martingaleCouplings`
($\mathcal{M}(\mu, \nu)$), the **maximal covariance** `PaperLib.MeasureTheory.maximalCovariance`
$$\mathrm{MCov}(p, q) = \sup_{\lambda \in \Pi(p, q)} \int \langle y, w \rangle \, \lambda(dy, dw)$$
for probability measures $p, q$ with finite second moments on a real inner product space $E$,
optimal covariance couplings `PaperLib.MeasureTheory.IsMaximalCovarianceCoupling`, and the
martingale maximal-covariance value functional `PaperLib.MeasureTheory.martingaleMCovValue`
($P_q(\mu, \nu) = \sup_{\pi \in \mathcal{M}(\mu, \nu)} \int \mathrm{MCov}(\pi_x, q) \, \mu(dx)$).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.martingaleCouplings`: the set $\mathcal{M}(\mu, \nu)$ of martingale
  couplings between $\mu$ and $\nu$.
* `PaperLib.MeasureTheory.maximalCovariance`: the maximal covariance functional
  $\mathrm{MCov}(p, q)$ over couplings of $p$ and $q$.
* `PaperLib.MeasureTheory.IsMaximalCovarianceCoupling`: predicate expressing that a coupling $\pi$
  of $p$ and $q$ attains `PaperLib.MeasureTheory.maximalCovariance p q`.
* `PaperLib.MeasureTheory.martingaleMCovValue`: the martingale maximal-covariance value
  functional $P_q(\mu, \nu)$.

## Main results

* `PaperLib.ProbabilityTheory.martingaleCouplings_def`,
  `PaperLib.ProbabilityTheory.mem_martingaleCouplings_iff`,
  `PaperLib.ProbabilityTheory.diagonalCoupling_mem_martingaleCouplings`,
  `PaperLib.ProbabilityTheory.martingaleCouplings_nonempty_iff`: basic properties, diagonal
  membership, and Strassen nonemptiness characterization for `martingaleCouplings`.
* `PaperLib.MeasureTheory.integrable_inner_of_isCoupling`,
  `PaperLib.MeasureTheory.abs_integral_inner_le_sqrt_mul_sqrt`,
  `PaperLib.MeasureTheory.bddAbove_maximalCovariance`,
  `PaperLib.MeasureTheory.integral_inner_le_maximalCovariance`,
  `PaperLib.MeasureTheory.maximalCovariance_le`,
  `PaperLib.MeasureTheory.maximalCovariance_comm`,
  `PaperLib.MeasureTheory.IsMaximalCovarianceCoupling.swap`,
  `PaperLib.MeasureTheory.maximalCovariance_le_sqrt_mul_sqrt`,
  `PaperLib.MeasureTheory.abs_maximalCovariance_le_sqrt_mul_sqrt`,
  `PaperLib.MeasureTheory.maximalCovariance_nonneg_of_integral_eq_zero_left`,
  `PaperLib.MeasureTheory.maximalCovariance_nonneg_of_integral_eq_zero_right`: integrability,
  Cauchy--Schwarz bounds, symmetry, and zero-mean nonnegativity.
* `PaperLib.MeasureTheory.maximalCovariance_dirac_left`,
  `PaperLib.MeasureTheory.maximalCovariance_dirac_right`,
  `PaperLib.MeasureTheory.maximalCovariance_dirac_dirac`,
  `PaperLib.MeasureTheory.maximalCovariance_dirac_zero_left`,
  `PaperLib.MeasureTheory.maximalCovariance_dirac_zero_right`,
  `PaperLib.MeasureTheory.isMaximalCovarianceCoupling_map_prodMk`,
  `PaperLib.MeasureTheory.isMaximalCovarianceCoupling_dirac_dirac`,
  `PaperLib.MeasureTheory.maximalCovariance_self`,
  `PaperLib.MeasureTheory.isMaximalCovarianceCoupling_diagonalCoupling`,
  `PaperLib.MeasureTheory.maximalCovariance_map_add_const_left`,
  `PaperLib.MeasureTheory.maximalCovariance_map_add_const_right`: Dirac evaluations,
  self-covariance, optimal coupling attainment, and translation equivariance.
* `PaperLib.MeasureTheory.concave_maximalCovariance_left`,
  `PaperLib.MeasureTheory.concave_maximalCovariance_right`,
  `PaperLib.MeasureTheory.abs_maximalCovariance_sub_le_left`,
  `PaperLib.MeasureTheory.abs_maximalCovariance_sub_le_right`: marginal concavity and
  $W_2$-Lipschitz continuity.
* `PaperLib.MeasureTheory.integral_maximalCovariance_condKernel_le_sqrt_mul_sqrt`,
  `PaperLib.MeasureTheory.bddAbove_martingaleMCovValue`,
  `PaperLib.MeasureTheory.martingaleMCovValue_le_sqrt_mul_sqrt`,
  `PaperLib.MeasureTheory.integral_maximalCovariance_condKernel_le_martingaleMCovValue`,
  `PaperLib.MeasureTheory.martingaleMCovValue_dirac_left`: Cauchy--Schwarz upper bounds,
  admissibility lower bound, and Dirac evaluation for `martingaleMCovValue`.
* `PaperLib.MeasureTheory.exists_pos_maximalCovariance_fin_two`,
  `PaperLib.MeasureTheory.exists_zero_maximalCovariance_fin_two`: positive and zero covariance
  examples in `ℝ²`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, Ch. 1, Ch. 6, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Progress in Nonlinear
  Differential Equations and Their Applications 87, Birkhäuser, 2015, §1.3, §5.1,
  doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 8–9,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

optimal transport, maximal covariance, martingale coupling, Wasserstein distance, Strassen theorem
-/

public section

noncomputable section

namespace PaperLib

open _root_.MeasureTheory _root_.ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section MartingaleCouplings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The set $\mathcal{M}(\mu, \nu)$ of martingale couplings between $\mu$ and $\nu$. -/
@[expose] def martingaleCouplings (μ ν : Measure E) : Set (Measure (E × E)) :=
  { π : Measure (E × E) | IsMartingaleCouplingMeasure π μ ν }

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.martingaleCouplings`. -/
theorem martingaleCouplings_def (μ ν : Measure E) :
    martingaleCouplings μ ν = { π : Measure (E × E) | IsMartingaleCouplingMeasure π μ ν } :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.martingaleCouplings`. -/
@[simp]
theorem mem_martingaleCouplings_iff {μ ν : Measure E} {π : Measure (E × E)} :
    π ∈ martingaleCouplings μ ν ↔ IsMartingaleCouplingMeasure π μ ν :=
  Iff.rfl

/-- The diagonal coupling belongs to `martingaleCouplings μ μ` when `μ` has finite first
moment. -/
theorem diagonalCoupling_mem_martingaleCouplings [CompleteSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : Integrable (id : E → E) μ) :
    μ.diagonalCoupling ∈ martingaleCouplings μ μ :=
  isMartingaleCouplingMeasure_diagonalCoupling hμ

end MartingaleCouplings

section MartingaleCouplingsStrassen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strassen existence equivalence for `PaperLib.ProbabilityTheory.martingaleCouplings`. -/
theorem martingaleCouplings_nonempty_iff {μ ν : Measure E} [IsProbabilityMeasure μ] :
    (martingaleCouplings μ ν).Nonempty ↔ ConvexOrder μ ν := by
  change (∃ π : Measure (E × E), IsMartingaleCouplingMeasure π μ ν) ↔ ConvexOrder μ ν
  exact exists_isMartingaleCouplingMeasure_iff_convexOrder (μ := μ) (ν := ν)

end MartingaleCouplingsStrassen

end ProbabilityTheory

namespace MeasureTheory

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Maximal covariance** between probability measures $p$ and $q$ on a real inner product space:
$\mathrm{MCov}(p, q) =
\sup_{\lambda \in \Pi(p, q)} \int \langle y, w \rangle \, \lambda(dy, dw)$. -/
@[expose] def maximalCovariance (p q : Measure E) : ℝ :=
  sSup { v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π p q ∧
    Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
    ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v }

/-- Definitional unfolding of `PaperLib.MeasureTheory.maximalCovariance`. -/
theorem maximalCovariance_def (p q : Measure E) :
    maximalCovariance p q =
      sSup { v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π p q ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v } :=
  rfl

/-- Predicate expressing that `π` is a coupling of `p` and `q` attaining `maximalCovariance p q`. -/
@[expose] def IsMaximalCovarianceCoupling (π : Measure (E × E)) (p q : Measure E) : Prop :=
  TauCeti.IsCoupling π p q ∧
    Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
    ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = maximalCovariance p q

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsMaximalCovarianceCoupling`. -/
theorem isMaximalCovarianceCoupling_def (π : Measure (E × E)) (p q : Measure E) :
    IsMaximalCovarianceCoupling π p q =
      (TauCeti.IsCoupling π p q ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = maximalCovariance p q) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsMaximalCovarianceCoupling`. -/
theorem isMaximalCovarianceCoupling_iff {π : Measure (E × E)} {p q : Measure E} :
    IsMaximalCovarianceCoupling π p q ↔
      TauCeti.IsCoupling π p q ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = maximalCovariance p q :=
  Iff.rfl

/-- An optimal covariance coupling is a coupling of its marginals. -/
theorem IsMaximalCovarianceCoupling.isCoupling {π : Measure (E × E)} {p q : Measure E}
    (h : IsMaximalCovarianceCoupling π p q) : TauCeti.IsCoupling π p q :=
  h.1

/-- Under an optimal covariance coupling, `(y, w) ↦ ⟪y, w⟫` is integrable. -/
theorem IsMaximalCovarianceCoupling.integrable_inner {π : Measure (E × E)} {p q : Measure E}
    (h : IsMaximalCovarianceCoupling π p q) : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π :=
  h.2.1

/-- An optimal covariance coupling attains `maximalCovariance p q`. -/
theorem IsMaximalCovarianceCoupling.integral_inner_eq {π : Measure (E × E)} {p q : Measure E}
    (h : IsMaximalCovarianceCoupling π p q) :
    ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = maximalCovariance p q :=
  h.2.2

/-- **Martingale maximal-covariance value** $P_q(\mu, \nu)$:
$\sup_{\pi \in \mathcal{M}(\mu, \nu)} \int \mathrm{MCov}(\pi_x, q) \, \mu(dx)$. -/
@[expose] def martingaleMCovValue [StandardBorelSpace E] (μ ν q : Measure E) : ℝ :=
  sSup { v : ℝ | ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ ∧
      ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ = v }

/-- Definitional unfolding of `PaperLib.MeasureTheory.martingaleMCovValue`. -/
theorem martingaleMCovValue_def [StandardBorelSpace E] (μ ν q : Measure E) :
    martingaleMCovValue μ ν q =
      sSup { v : ℝ | ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
        let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
        Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ ∧
          ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ = v } :=
  rfl

end Definitions

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private theorem mul_le_half_weighted_sq {a b t : ℝ} (ht : 0 < t) :
    a * b ≤ (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by
  have hsq : 0 ≤ (Real.sqrt t * a - Real.sqrt t⁻¹ * b) ^ 2 := sq_nonneg _
  have hsqrt_mul : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
    rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
  have hcross : 2 * (Real.sqrt t * Real.sqrt t⁻¹) * (a * b) ≤
      (Real.sqrt t) ^ 2 * a ^ 2 + (Real.sqrt t⁻¹) ^ 2 * b ^ 2 := by
    linarith
  rw [hsqrt_mul, Real.sq_sqrt ht.le, Real.sq_sqrt (inv_nonneg.mpr ht.le)] at hcross
  linarith

private theorem aestronglyMeasurable_inner_prod
    [BorelSpace E] [SecondCountableTopology E] (π : Measure (E × E)) :
    AEStronglyMeasurable (fun z : E × E ↦ ⟪z.1, z.2⟫) π :=
  (continuous_fst.inner continuous_snd).aestronglyMeasurable

omit [InnerProductSpace ℝ E] in
private theorem memLp_id_of_integrable_norm_sq [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} (hint : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    MemLp (id : E → E) 2 μ :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint

omit [InnerProductSpace ℝ E] in
private theorem hasFiniteMoment_of_memLp_id [BorelSpace E] [SecondCountableTopology E]
    {r : ℝ≥0∞} {μ : Measure E} (hμ : MemLp (id : E → E) r μ) :
    TauCeti.HasFiniteMoment r μ :=
  TauCeti.hasFiniteMoment_def.mpr ⟨0, (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 hμ⟩

omit [InnerProductSpace ℝ E] in
private theorem memLp_id_map_add_const [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : MemLp (id : E → E) 2 μ) (a : E) :
    MemLp (id : E → E) 2 (μ.map (· + a)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id
    (continuous_add_const a).measurable.aemeasurable).mpr (hμ.add (memLp_const a))

/-- Over any coupling of two second-moment measures, the inner product `(y, w) ↦ ⟪y, w⟫` is
integrable. -/
theorem integrable_inner_of_isCoupling [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} {p q : Measure E} (hπ : TauCeti.IsCoupling π p q)
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π := by
  have h1 : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) π :=
    hπ.integrable_comp_fst (hp.integrable_norm_pow two_ne_zero)
  have h2 : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) π :=
    hπ.integrable_comp_snd (hq.integrable_norm_pow two_ne_zero)
  refine ((h1.add h2).div_const 2).mono' (aestronglyMeasurable_inner_prod π) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have hcs : |⟪z.1, z.2⟫| ≤ ‖z.1‖ * ‖z.2‖ := abs_real_inner_le_norm z.1 z.2
  have ham : 2 * (‖z.1‖ * ‖z.2‖) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    simpa only [mul_assoc] using two_mul_le_add_sq ‖z.1‖ ‖z.2‖
  dsimp
  linarith

private theorem abs_le_sqrt_mul_sqrt_of_half_weighted
    {C A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → C ≤ (t * A + t⁻¹ * B) / 2) :
    C ≤ Real.sqrt A * Real.sqrt B := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hsmall := h ((B + 1) / C) (div_pos (by linarith) hlt)
    have hinv : ((B + 1) / C)⁻¹ = C / (B + 1) := inv_div _ _
    rw [mul_zero, zero_add, hinv] at hsmall
    have hmul : C / (B + 1) * B = B * C / (B + 1) := by ring
    have hb0 : 0 ≤ B * C / (B + 1) := by positivity
    have h1 : B * C / (B + 1) < C := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · subst hB0
      rw [Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have hsmall := h (C / (A + 1)) (div_pos hlt (by linarith))
      rw [mul_zero, add_zero] at hsmall
      have hmul : C / (A + 1) * A = A * C / (A + 1) := by ring
      have ha0 : 0 ≤ A * C / (A + 1) := by positivity
      have h1 : A * C / (A + 1) < C := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t : ℝ := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      have hbound := h t ht
      have hsimp : (t * A + t⁻¹ * B) / 2 = Real.sqrt A * Real.sqrt B := by
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hsB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        dsimp [t]
        rw [inv_div]
        field_simp [hsA_ne, hsB_ne]
        nlinarith [hsqA, hsqB]
      linarith

omit [MeasurableSpace E] in
private theorem abs_integral_inner_le_sqrt_mul_sqrt_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → E}
    (hfg : Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    |∫ ω, ⟪f ω, g ω⟫ ∂μ| ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  refine abs_le_sqrt_mul_sqrt_of_half_weighted
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro t ht
  have hint_bound : Integrable (fun ω ↦ (t * ‖f ω‖ ^ 2 + t⁻¹ * ‖g ω‖ ^ 2) / 2) μ :=
    ((hf2.const_mul t).add (hg2.const_mul t⁻¹)).div_const 2
  have hpt : ∀ ω, |⟪f ω, g ω⟫| ≤ (t * ‖f ω‖ ^ 2 + t⁻¹ * ‖g ω‖ ^ 2) / 2 := fun ω ↦
    (abs_real_inner_le_norm (f ω) (g ω)).trans (mul_le_half_weighted_sq ht)
  calc |∫ ω, ⟪f ω, g ω⟫ ∂μ|
      ≤ ∫ ω, |⟪f ω, g ω⟫| ∂μ := by
          simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs
    _ ≤ ∫ ω, (t * ‖f ω‖ ^ 2 + t⁻¹ * ‖g ω‖ ^ 2) / 2 ∂μ :=
          integral_mono hfg.abs hint_bound hpt
    _ = (t * ∫ ω, ‖f ω‖ ^ 2 ∂μ + t⁻¹ * ∫ ω, ‖g ω‖ ^ 2 ∂μ) / 2 := by
          rw [integral_div, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]

/-- Cauchy--Schwarz bound for the inner product integral over any coupling of two second-moment
measures. -/
theorem abs_integral_inner_le_sqrt_mul_sqrt [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} {p q : Measure E} (hπ : TauCeti.IsCoupling π p q)
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    |∫ z : E × E, ⟪z.1, z.2⟫ ∂π| ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂q) := by
  have hp2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) p := hp.integrable_norm_pow two_ne_zero
  have hq2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) q := hq.integrable_norm_pow two_ne_zero
  have hle := abs_integral_inner_le_sqrt_mul_sqrt_aux
    (integrable_inner_of_isCoupling hπ hp hq)
    (hπ.integrable_comp_fst hp2) (hπ.integrable_comp_snd hq2)
  rwa [hπ.integral_comp_fst hp2.aestronglyMeasurable,
    hπ.integral_comp_snd hq2.aestronglyMeasurable] at hle

/-- The admissible set in `PaperLib.MeasureTheory.maximalCovariance` is bounded above for
second-moment measures. -/
theorem bddAbove_maximalCovariance [BorelSpace E] [SecondCountableTopology E]
    {p q : Measure E} (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    BddAbove { v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π p q ∧
      Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
      ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v } := by
  refine ⟨Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂q), ?_⟩
  rintro v ⟨π, hπ, -, rfl⟩
  exact (le_abs_self _).trans (abs_integral_inner_le_sqrt_mul_sqrt hπ hp hq)

/-- Every coupling of `p` and `q` has inner-product integral at most `maximalCovariance p q`. -/
theorem integral_inner_le_maximalCovariance [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} {p q : Measure E} (hπ : TauCeti.IsCoupling π p q)
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    ∫ z : E × E, ⟪z.1, z.2⟫ ∂π ≤ maximalCovariance p q := by
  rw [maximalCovariance_def]
  exact le_csSup (bddAbove_maximalCovariance hp hq)
    ⟨π, hπ, integrable_inner_of_isCoupling hπ hp hq, rfl⟩

/-- If every admissible coupling has inner-product integral at most `c`, then
`maximalCovariance p q ≤ c`. -/
theorem maximalCovariance_le {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [BorelSpace E] [SecondCountableTopology E]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) {c : ℝ}
    (h : ∀ π : Measure (E × E), TauCeti.IsCoupling π p q →
      Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π → ∫ z : E × E, ⟪z.1, z.2⟫ ∂π ≤ c) :
    maximalCovariance p q ≤ c := by
  rw [maximalCovariance_def]
  have hprod : TauCeti.IsCoupling (p.prod q) p q := TauCeti.isCoupling_prod p q
  refine csSup_le ⟨_, ⟨p.prod q, hprod, integrable_inner_of_isCoupling hprod hp hq, rfl⟩⟩ ?_
  rintro v ⟨π, hπ, hint, rfl⟩
  exact h π hπ hint

/-- Symmetry of maximal covariance: `maximalCovariance p q = maximalCovariance q p`. -/
theorem maximalCovariance_comm [BorelSpace E] [SecondCountableTopology E] (p q : Measure E) :
    maximalCovariance p q = maximalCovariance q p := by
  have swap_side : ∀ (a b : Measure E) (v : ℝ),
      (∃ π : Measure (E × E), TauCeti.IsCoupling π a b ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v) →
      (∃ π : Measure (E × E), TauCeti.IsCoupling π b a ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v) := by
    rintro a b v ⟨π, hπ, hint, rfl⟩
    refine ⟨π.map Prod.swap, hπ.swap, ?_, ?_⟩
    · have hint' : Integrable (fun z : E × E ↦ ⟪z.2, z.1⟫) π := by
        simpa only [real_inner_comm] using hint
      exact (integrable_map_measure (aestronglyMeasurable_inner_prod (π.map Prod.swap))
        measurable_swap.aemeasurable).mpr hint'
    · rw [integral_map measurable_swap.aemeasurable
        (aestronglyMeasurable_inner_prod (π.map Prod.swap))]
      exact integral_congr_ae (ae_of_all π fun z ↦ real_inner_comm z.1 z.2)
  have heq :
      { v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π p q ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v } =
      { v : ℝ | ∃ π : Measure (E × E), TauCeti.IsCoupling π q p ∧
        Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π ∧
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = v } := by
    ext v
    exact ⟨swap_side p q v, swap_side q p v⟩
  rw [maximalCovariance_def, maximalCovariance_def, heq]

/-- Coordinate swapping preserves optimal covariance couplings. -/
theorem IsMaximalCovarianceCoupling.swap [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} {p q : Measure E} (h : IsMaximalCovarianceCoupling π p q) :
    IsMaximalCovarianceCoupling (π.map Prod.swap) q p := by
  refine ⟨h.isCoupling.swap, ?_, ?_⟩
  · have hint' : Integrable (fun z : E × E ↦ ⟪z.2, z.1⟫) π := by
      simpa only [real_inner_comm] using h.integrable_inner
    exact (integrable_map_measure (aestronglyMeasurable_inner_prod (π.map Prod.swap))
      measurable_swap.aemeasurable).mpr hint'
  · rw [integral_map measurable_swap.aemeasurable
      (aestronglyMeasurable_inner_prod (π.map Prod.swap)),
      integral_congr_ae (ae_of_all π fun z ↦ by
        simp only [Prod.fst_swap, Prod.snd_swap]
        exact real_inner_comm z.1 z.2),
      h.integral_inner_eq, maximalCovariance_comm]

/-- Cauchy--Schwarz upper bound on `maximalCovariance`. -/
theorem maximalCovariance_le_sqrt_mul_sqrt
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [BorelSpace E] [SecondCountableTopology E]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    maximalCovariance p q ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂q) :=
  maximalCovariance_le hp hq fun _ hπ _ ↦
    (le_abs_self _).trans (abs_integral_inner_le_sqrt_mul_sqrt hπ hp hq)

/-- Absolute Cauchy--Schwarz bound on `maximalCovariance`. -/
theorem abs_maximalCovariance_le_sqrt_mul_sqrt
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    [BorelSpace E] [SecondCountableTopology E]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) :
    |maximalCovariance p q| ≤
      Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂q) := by
  refine abs_le.mpr ⟨?_, maximalCovariance_le_sqrt_mul_sqrt hp hq⟩
  have hprod : TauCeti.IsCoupling (p.prod q) p q := TauCeti.isCoupling_prod p q
  have hlow : -(Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂q)) ≤
      ∫ z : E × E, ⟪z.1, z.2⟫ ∂(p.prod q) :=
    (abs_le.mp (abs_integral_inner_le_sqrt_mul_sqrt hprod hp hq)).1
  exact hlow.trans (integral_inner_le_maximalCovariance hprod hp hq)

/-- If `p` has mean zero, then `0 ≤ maximalCovariance p q`. -/
theorem maximalCovariance_nonneg_of_integral_eq_zero_left
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q)
    (hp0 : ∫ x : E, x ∂p = 0) :
    0 ≤ maximalCovariance p q := by
  have hprod : TauCeti.IsCoupling (p.prod q) p q := TauCeti.isCoupling_prod p q
  have hint : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) (p.prod q) :=
    integrable_inner_of_isCoupling hprod hp hq
  have hcalc : ∫ z : E × E, ⟪z.1, z.2⟫ ∂(p.prod q) = ⟪∫ x : E, x ∂p, ∫ y : E, y ∂q⟫ := by
    rw [integral_prod _ hint]
    have hinner : ∀ x : E, ∫ y : E, ⟪x, y⟫ ∂q = ⟪∫ y : E, y ∂q, x⟫ := fun x ↦ by
      simpa [real_inner_comm] using (innerSL ℝ x).integral_comp_comm (hq.integrable one_le_two)
    rw [integral_congr_ae (ae_of_all p hinner)]
    simpa [real_inner_comm] using
      (innerSL ℝ (∫ y : E, y ∂q)).integral_comp_comm (hp.integrable one_le_two)
  calc (0 : ℝ) = ⟪(0 : E), ∫ y : E, y ∂q⟫ := (inner_zero_left _).symm
    _ = ⟪∫ x : E, x ∂p, ∫ y : E, y ∂q⟫ := by rw [hp0]
    _ = ∫ z : E × E, ⟪z.1, z.2⟫ ∂(p.prod q) := hcalc.symm
    _ ≤ maximalCovariance p q := integral_inner_le_maximalCovariance hprod hp hq

/-- If `q` has mean zero, then `0 ≤ maximalCovariance p q`. -/
theorem maximalCovariance_nonneg_of_integral_eq_zero_right
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q)
    (hq0 : ∫ y : E, y ∂q = 0) :
    0 ≤ maximalCovariance p q := by
  rw [maximalCovariance_comm]
  exact maximalCovariance_nonneg_of_integral_eq_zero_left hq hp hq0

/-- Evaluation of `maximalCovariance` against a Dirac measure on the left. -/
theorem maximalCovariance_dirac_left [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (x : E) {q : Measure E} [IsProbabilityMeasure q] (hq : MemLp (id : E → E) 2 q) :
    maximalCovariance (Measure.dirac x) q = ⟪x, ∫ y : E, y ∂q⟫ := by
  have hdx : MemLp (id : E → E) 2 (Measure.dirac x) :=
    (TauCeti.hasFiniteMoment_dirac 2 x).memLp_id
  have hcoup : TauCeti.IsCoupling (q.map (Prod.mk x)) (Measure.dirac x) q :=
    TauCeti.isCoupling_map_prodMk x q
  have hval : ∫ z : E × E, ⟪z.1, z.2⟫ ∂(q.map (Prod.mk x)) = ⟪x, ∫ y : E, y ∂q⟫ := by
    rw [integral_map measurable_prodMk_left.aemeasurable
      (aestronglyMeasurable_inner_prod (q.map (Prod.mk x)))]
    exact (innerSL ℝ x).integral_comp_comm (hq.integrable one_le_two)
  refine le_antisymm ?_ ?_
  · refine maximalCovariance_le hdx hq ?_
    intro π hπ _
    rw [hπ.eq_map_prodMk, hval]
  · rw [← hval]
    exact integral_inner_le_maximalCovariance hcoup hdx hq

/-- Evaluation of `maximalCovariance` against a Dirac measure on the right. -/
theorem maximalCovariance_dirac_right [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp (id : E → E) 2 p) (y : E) :
    maximalCovariance p (Measure.dirac y) = ⟪∫ x : E, x ∂p, y⟫ := by
  rw [maximalCovariance_comm, maximalCovariance_dirac_left y hp, real_inner_comm]

/-- Maximal covariance between two Dirac measures equals the inner product of their centers. -/
@[simp]
theorem maximalCovariance_dirac_dirac [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (x y : E) :
    maximalCovariance (Measure.dirac x) (Measure.dirac y) = ⟪x, y⟫ := by
  have hdy : MemLp (id : E → E) 2 (Measure.dirac y) :=
    (TauCeti.hasFiniteMoment_dirac 2 y).memLp_id
  rw [maximalCovariance_dirac_left x hdy, integral_dirac' _ _ (by fun_prop)]

/-- Maximal covariance with `Measure.dirac 0` on the left vanishes. -/
theorem maximalCovariance_dirac_zero_left [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {q : Measure E} [IsProbabilityMeasure q]
    (hq : MemLp (id : E → E) 2 q) :
    maximalCovariance (Measure.dirac 0) q = 0 := by
  rw [maximalCovariance_dirac_left 0 hq, inner_zero_left]

/-- Maximal covariance with `Measure.dirac 0` on the right vanishes. -/
theorem maximalCovariance_dirac_zero_right [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {p : Measure E} [IsProbabilityMeasure p]
    (hp : MemLp (id : E → E) 2 p) :
    maximalCovariance p (Measure.dirac 0) = 0 := by
  rw [maximalCovariance_dirac_right hp 0, inner_zero_right]

/-- The pushforward `q.map (Prod.mk x)` is an optimal covariance coupling for `Measure.dirac x`
and `q`. -/
theorem isMaximalCovarianceCoupling_map_prodMk
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (x : E) {q : Measure E} [IsProbabilityMeasure q] (hq : MemLp (id : E → E) 2 q) :
    IsMaximalCovarianceCoupling (q.map (Prod.mk x)) (Measure.dirac x) q := by
  have hcoup : TauCeti.IsCoupling (q.map (Prod.mk x)) (Measure.dirac x) q :=
    TauCeti.isCoupling_map_prodMk x q
  refine ⟨hcoup,
    integrable_inner_of_isCoupling hcoup (TauCeti.hasFiniteMoment_dirac 2 x).memLp_id hq, ?_⟩
  have hval : ∫ z : E × E, ⟪z.1, z.2⟫ ∂(q.map (Prod.mk x)) = ⟪x, ∫ y : E, y ∂q⟫ := by
    rw [integral_map measurable_prodMk_left.aemeasurable
      (aestronglyMeasurable_inner_prod (q.map (Prod.mk x)))]
    exact (innerSL ℝ x).integral_comp_comm (hq.integrable one_le_two)
  rw [hval, maximalCovariance_dirac_left x hq]

/-- `Measure.dirac (x, y)` is an optimal covariance coupling of `Measure.dirac x` and
`Measure.dirac y`. -/
theorem isMaximalCovarianceCoupling_dirac_dirac
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] (x y : E) :
    IsMaximalCovarianceCoupling (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) := by
  refine ⟨TauCeti.isCoupling_dirac_dirac x y,
    integrable_inner_of_isCoupling (TauCeti.isCoupling_dirac_dirac x y)
      (TauCeti.hasFiniteMoment_dirac 2 x).memLp_id
      (TauCeti.hasFiniteMoment_dirac 2 y).memLp_id, ?_⟩
  rw [integral_dirac' _ _ (by fun_prop), maximalCovariance_dirac_dirac]

/-- Self-maximal covariance equals the second moment $\int \|x\|^2 \, dp(x)$. -/
theorem maximalCovariance_self [BorelSpace E] [SecondCountableTopology E]
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp (id : E → E) 2 p) :
    maximalCovariance p p = ∫ x : E, ‖x‖ ^ 2 ∂p := by
  refine le_antisymm ?_ ?_
  · calc maximalCovariance p p
        ≤ Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) * Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) :=
          maximalCovariance_le_sqrt_mul_sqrt hp hp
      _ = ∫ x : E, ‖x‖ ^ 2 ∂p := Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hdiag : TauCeti.IsCoupling p.diagonalCoupling p p := p.isCoupling_diagonalCoupling
    have hmp : MeasurePreserving (fun x : E ↦ (x, x)) p p.diagonalCoupling :=
      p.measurePreserving_diagonal
    have hint : ∫ z : E × E, ⟪z.1, z.2⟫ ∂p.diagonalCoupling = ∫ x : E, ‖x‖ ^ 2 ∂p := by
      have hm_diag : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
      rw [← hmp.map_eq, integral_map hm_diag.aemeasurable (aestronglyMeasurable_inner_prod _)]
      exact integral_congr_ae (ae_of_all p fun x ↦ real_inner_self_eq_norm_sq x)
    rw [← hint]
    exact integral_inner_le_maximalCovariance hdiag hp hp

/-- The diagonal coupling `p.diagonalCoupling` is an optimal covariance coupling of `p` with
itself. -/
theorem isMaximalCovarianceCoupling_diagonalCoupling [BorelSpace E] [SecondCountableTopology E]
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp (id : E → E) 2 p) :
    IsMaximalCovarianceCoupling p.diagonalCoupling p p := by
  have hdiag : TauCeti.IsCoupling p.diagonalCoupling p p := p.isCoupling_diagonalCoupling
  refine ⟨hdiag, integrable_inner_of_isCoupling hdiag hp hp, ?_⟩
  have hm_diag : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [← p.measurePreserving_diagonal.map_eq,
    integral_map hm_diag.aemeasurable (aestronglyMeasurable_inner_prod _),
    integral_congr_ae (ae_of_all p fun x ↦ real_inner_self_eq_norm_sq x),
    maximalCovariance_self hp]

/-- Translation equivariance in the left marginal:
`maximalCovariance (p.map (· + a)) q = maximalCovariance p q + ⟪a, ∫ y, y ∂q⟫`. -/
theorem maximalCovariance_map_add_const_left
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) (a : E) :
    maximalCovariance (p.map (· + a)) q = maximalCovariance p q + ⟪a, ∫ y : E, y ∂q⟫ := by
  have hp_shift_prob : IsProbabilityMeasure (p.map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_add_const a).measurable.aemeasurable).mpr
      inferInstance
  have hp_shift : MemLp (id : E → E) 2 (p.map (· + a)) := memLp_id_map_add_const hp a
  have hshift : ∀ (r : Measure E) [IsProbabilityMeasure r]
      (hr : MemLp (id : E → E) 2 r) (b : E),
      maximalCovariance r q + ⟪b, ∫ y : E, y ∂q⟫ ≤ maximalCovariance (r.map (· + b)) q := by
    intro r _ hr b
    refine add_le_of_le_sub_right (maximalCovariance_le hr hq fun π hπ hint ↦ ?_)
    have hmap : TauCeti.IsCoupling (π.map (Prod.map (· + b) id)) (r.map (· + b)) q := by
      simpa only [Measure.map_id] using hπ.map (continuous_add_const b).measurable measurable_id
    have hle := integral_inner_le_maximalCovariance hmap (memLp_id_map_add_const hr b) hq
    have hcalc : ∫ z : E × E, ⟪z.1, z.2⟫ ∂(π.map (Prod.map (· + b) id)) =
        ∫ z : E × E, ⟪z.1, z.2⟫ ∂π + ⟪b, ∫ y : E, y ∂q⟫ := by
      rw [integral_map ((continuous_add_const b).measurable.prodMap measurable_id).aemeasurable
        (aestronglyMeasurable_inner_prod _)]
      have hsnd : Integrable (fun z : E × E ↦ ⟪b, z.2⟫) π :=
        hπ.integrable_comp_snd ((innerSL ℝ b).integrable_comp (hq.integrable one_le_two))
      have hcongr : (fun z : E × E ↦ ⟪(Prod.map (· + b) id z).1, (Prod.map (· + b) id z).2⟫) =
          (fun z : E × E ↦ ⟪z.1, z.2⟫ + ⟪b, z.2⟫) := by
        ext z
        simp [inner_add_left]
      have hsnd_eq : ∫ z : E × E, ⟪b, z.2⟫ ∂π = ⟪b, ∫ y : E, y ∂q⟫ := by
        rw [hπ.integral_comp_snd (f := fun y : E ↦ ⟪b, y⟫)
          (continuous_const.inner continuous_id).aestronglyMeasurable]
        exact (innerSL ℝ b).integral_comp_comm (hq.integrable one_le_two)
      rw [hcongr, integral_add hint hsnd, hsnd_eq]
    linarith
  refine le_antisymm ?_ (hshift p hp a)
  have hback := hshift (p.map (· + a)) hp_shift (-a)
  have hmap_back : (p.map (· + a)).map (· + (-a)) = p := by
    rw [Measure.map_map (continuous_add_const (-a)).measurable
      (continuous_add_const a).measurable]
    have hid : ((fun x : E ↦ x + (-a)) ∘ (fun x : E ↦ x + a)) = id := by
      ext x
      simp
    rw [hid, Measure.map_id]
  rw [hmap_back, inner_neg_left] at hback
  linarith

/-- Translation equivariance in the right marginal:
`maximalCovariance p (q.map (· + a)) = maximalCovariance p q + ⟪∫ x, x ∂p, a⟫`. -/
theorem maximalCovariance_map_add_const_right
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p q : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (id : E → E) 2 p) (hq : MemLp (id : E → E) 2 q) (a : E) :
    maximalCovariance p (q.map (· + a)) = maximalCovariance p q + ⟪∫ x : E, x ∂p, a⟫ := by
  rw [maximalCovariance_comm p (q.map (· + a)), maximalCovariance_comm p q,
    maximalCovariance_map_add_const_left hq hp a, real_inner_comm]

/-- Concavity of `maximalCovariance` in the left probability marginal. -/
theorem concave_maximalCovariance_left [BorelSpace E] [SecondCountableTopology E]
    {p₁ p₂ q : Measure E} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    [IsProbabilityMeasure q]
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂)
    (hq : MemLp (id : E → E) 2 q) {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ) * maximalCovariance p₁ q + (b : ℝ) * maximalCovariance p₂ q ≤
      maximalCovariance (a • p₁ + b • p₂) q := by
  have hp_mix : MemLp (id : E → E) 2 (a • p₁ + b • p₂) :=
    (hp₁.smul_measure ENNReal.coe_ne_top).add_measure (hp₂.smul_measure ENNReal.coe_ne_top)
  have hcomb : ∀ (π₁ π₂ : Measure (E × E)),
      TauCeti.IsCoupling π₁ p₁ q → Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π₁ →
      TauCeti.IsCoupling π₂ p₂ q → Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π₂ →
      (a : ℝ) * ∫ z : E × E, ⟪z.1, z.2⟫ ∂π₁ + (b : ℝ) * ∫ z : E × E, ⟪z.1, z.2⟫ ∂π₂ ≤
        maximalCovariance (a • p₁ + b • p₂) q := by
    intro π₁ π₂ hπ₁ hint₁ hπ₂ hint₂
    have hcoup : TauCeti.IsCoupling ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) (a • p₁ + b • p₂) q := by
      have hraw := (hπ₁.smul (a : ℝ≥0∞)).add (hπ₂.smul (b : ℝ≥0∞))
      have hq_eq : a • q + b • q = q := by
        rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, ← add_smul]
        have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
        rw [hab', one_smul]
      simpa only [Measure.coe_nnreal_smul, hq_eq] using hraw
    have hval : ∫ z : E × E, ⟪z.1, z.2⟫ ∂((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) =
        (a : ℝ) * ∫ z : E × E, ⟪z.1, z.2⟫ ∂π₁ + (b : ℝ) * ∫ z : E × E, ⟪z.1, z.2⟫ ∂π₂ := by
      rw [integral_add_measure (hint₁.smul_measure ENNReal.coe_ne_top)
        (hint₂.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
      simp [smul_eq_mul]
    rw [← hval]
    exact integral_inner_le_maximalCovariance hcoup hp_mix hq
  have h1 : ∀ π₂, TauCeti.IsCoupling π₂ p₂ q → Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π₂ →
      (a : ℝ) * maximalCovariance p₁ q ≤
        maximalCovariance (a • p₁ + b • p₂) q - (b : ℝ) * ∫ z : E × E, ⟪z.1, z.2⟫ ∂π₂ := by
    intro π₂ hπ₂ hint₂
    by_cases ha : a = 0
    · subst ha
      simp only [NNReal.coe_zero, zero_mul]
      have hb : b = 1 := by simpa using hab
      subst hb
      have hp_eq : (0 : ℝ≥0) • p₁ + (1 : ℝ≥0) • p₂ = p₂ := by simp
      rw [hp_eq, NNReal.coe_one, one_mul, sub_nonneg]
      exact integral_inner_le_maximalCovariance hπ₂ hp₂ hq
    · have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
      rw [← le_div_iff₀' ha_pos]
      refine maximalCovariance_le hp₁ hq fun π₁ hπ₁ hint₁ ↦ ?_
      rw [le_div_iff₀' ha_pos]
      linarith [hcomb π₁ π₂ hπ₁ hint₁ hπ₂ hint₂]
  by_cases hb : b = 0
  · subst hb
    simp only [NNReal.coe_zero, zero_mul, add_zero]
    have ha : a = 1 := by simpa using hab
    subst ha
    simp
  · have hb_pos : (0 : ℝ) < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
    have h2 : (b : ℝ) * maximalCovariance p₂ q ≤
        maximalCovariance (a • p₁ + b • p₂) q - (a : ℝ) * maximalCovariance p₁ q := by
      rw [← le_div_iff₀' hb_pos]
      refine maximalCovariance_le hp₂ hq fun π₂ hπ₂ hint₂ ↦ ?_
      rw [le_div_iff₀' hb_pos]
      linarith [h1 π₂ hπ₂ hint₂]
    linarith

/-- Concavity of `maximalCovariance` in the right probability marginal. -/
theorem concave_maximalCovariance_right [BorelSpace E] [SecondCountableTopology E]
    {p q₁ q₂ : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure q₂]
    (hp : MemLp (id : E → E) 2 p) (hq₁ : MemLp (id : E → E) 2 q₁)
    (hq₂ : MemLp (id : E → E) 2 q₂) {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ) * maximalCovariance p q₁ + (b : ℝ) * maximalCovariance p q₂ ≤
      maximalCovariance p (a • q₁ + b • q₂) := by
  rw [maximalCovariance_comm p q₁, maximalCovariance_comm p q₂,
    maximalCovariance_comm p (a • q₁ + b • q₂)]
  exact concave_maximalCovariance_left hq₁ hq₂ hp hab

omit [InnerProductSpace ℝ E] in
private theorem integrable_norm_sub_sq_of_isCoupling
    [BorelSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {p₁ p₂ : Measure E} [IsFiniteMeasure p₁]
    (hγ : TauCeti.IsCoupling γ p₁ p₂)
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
    (hγ.fst_eq ▸ hasFiniteMoment_of_memLp_id hp₁)
    (hγ.snd_eq ▸ hasFiniteMoment_of_memLp_id hp₂)

omit [InnerProductSpace ℝ E] in
private theorem sqrt_integral_norm_sub_sq_eq_toReal_eLpNorm_edist
    [BorelSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {p₁ p₂ : Measure E} [IsFiniteMeasure p₁]
    (hγ : TauCeti.IsCoupling γ p₁ p₂)
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂) :
    Real.sqrt (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ) =
      (eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ).toReal := by
  have hdiff : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_norm_sub_sq_of_isCoupling hγ hp₁ hp₂
  have hlint := TauCeti.lintegral_edist_sq_eq_ofReal_integral hdiff
  have haem : AEMeasurable (fun z : E × E ↦ edist z.1 z.2) γ :=
    (continuous_fst.edist continuous_snd).measurable.aemeasurable
  have heLp_sq : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ ^ (2 : ℕ) =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ) := by
    have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by norm_num) haem
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hr
    rw [hr, ← hlint]
  have hreal : (eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ).toReal ^ 2 =
      ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    have hto := congrArg ENNReal.toReal heLp_sq
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto
  rw [← hreal, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem maximalCovariance_sub_le_of_coupling
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p₁ p₂ q : Measure E} [IsProbabilityMeasure p₁] [IsProbabilityMeasure q]
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂)
    (hq : MemLp (id : E → E) 2 q)
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ p₁ p₂) :
    maximalCovariance p₁ q - maximalCovariance p₂ q ≤
      (eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ).toReal *
        Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [← sqrt_integral_norm_sub_sq_eq_toReal_eLpNorm_edist hγ hp₁ hp₂]
  refine sub_le_iff_le_add'.mpr (maximalCovariance_le hp₁ hq fun π hπ hint ↦ ?_)
  -- Step 1: Glue `π ∈ Π(p₁, q)` and `γ ∈ Π(p₁, p₂)` along `p₁` and project to `π' ∈ Π(p₂, q)`.
  obtain ⟨η, hη₁, hη₂⟩ :=
    Measure.exists_glue_of_fst_eq π (hπ.fst_eq.trans hγ.fst_eq.symm)
  let φ : E × E × E → E × E := fun w ↦ (w.2.2, w.2.1)
  have hφ : Measurable φ :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  let π' : Measure (E × E) := η.map φ
  have hπ' : TauCeti.IsCoupling π' p₂ q := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hφ]
      have hcomp : Prod.fst ∘ φ = Prod.snd ∘ Prod.map id Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
        hη₂, ← Measure.snd, hγ.snd_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd hφ]
      have hcomp : Prod.snd ∘ φ = Prod.snd ∘ Prod.map id Prod.fst := rfl
      rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
        hη₁, ← Measure.snd, hπ.snd_eq]
  have hint' : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) π' :=
    integrable_inner_of_isCoupling hπ' hp₂ hq
  have hsub_le : ∫ z : E × E, ⟪z.1, z.2⟫ ∂π' ≤ maximalCovariance p₂ q :=
    integral_inner_le_maximalCovariance hπ' hp₂ hq
  -- Step 2: Pull back integrability and integrals from `π`, `π'`, `γ`, `q` to `η`.
  have hdiff_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_norm_sub_sq_of_isCoupling hγ hp₁ hp₂
  have hq2 : Integrable (fun w : E ↦ ‖w‖ ^ 2) q := hq.integrable_norm_pow two_ne_zero
  have hπ2 : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) π := hπ.integrable_comp_snd hq2
  have h1_int : Integrable (fun w : E × E × E ↦ ⟪w.1, w.2.1⟫) η := by
    have hcomp : (fun w : E × E × E ↦ ⟪w.1, w.2.1⟫) =
        (fun z : E × E ↦ ⟪z.1, z.2⟫) ∘ Prod.map id Prod.fst := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_id.prodMap measurable_fst).aemeasurable).mp ?_
    · rw [hη₁]; exact aestronglyMeasurable_inner_prod π
    · rw [hη₁]; exact hint
  have h2_int : Integrable (fun w : E × E × E ↦ ⟪w.2.2, w.2.1⟫) η :=
    (integrable_map_measure (aestronglyMeasurable_inner_prod π') hφ.aemeasurable).mp hint'
  have h1_eq : ∫ z : E × E, ⟪z.1, z.2⟫ ∂π = ∫ w : E × E × E, ⟪w.1, w.2.1⟫ ∂η := by
    rw [← hη₁, integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      (aestronglyMeasurable_inner_prod _)]
    rfl
  have h2_eq : ∫ z : E × E, ⟪z.1, z.2⟫ ∂π' = ∫ w : E × E × E, ⟪w.2.2, w.2.1⟫ ∂η := by
    rw [integral_map hφ.aemeasurable (aestronglyMeasurable_inner_prod _)]
  have hnorm_diff_η : Integrable (fun w : E × E × E ↦ ‖w.1 - w.2.2‖ ^ 2) η := by
    have hcomp : (fun w : E × E × E ↦ ‖w.1 - w.2.2‖ ^ 2) =
        (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) ∘ Prod.map id Prod.snd := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_id.prodMap measurable_snd).aemeasurable).mp ?_
    · rw [hη₂]; exact hdiff_int.aestronglyMeasurable
    · rw [hη₂]; exact hdiff_int
  have hnorm_diff_eq : ∫ w : E × E × E, ‖w.1 - w.2.2‖ ^ 2 ∂η =
      ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    have hdiff_aesm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
        (η.map (Prod.map id Prod.snd)) := by
      rw [hη₂]; exact hdiff_int.aestronglyMeasurable
    rw [← hη₂, integral_map (measurable_id.prodMap measurable_snd).aemeasurable hdiff_aesm]
    rfl
  have hnorm_q_η : Integrable (fun w : E × E × E ↦ ‖w.2.1‖ ^ 2) η := by
    have hcomp : (fun w : E × E × E ↦ ‖w.2.1‖ ^ 2) =
        (fun z : E × E ↦ ‖z.2‖ ^ 2) ∘ Prod.map id Prod.fst := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_id.prodMap measurable_fst).aemeasurable).mp ?_
    · rw [hη₁]; exact hπ2.aestronglyMeasurable
    · rw [hη₁]; exact hπ2
  have hnorm_q_eq : ∫ w : E × E × E, ‖w.2.1‖ ^ 2 ∂η = ∫ w : E, ‖w‖ ^ 2 ∂q := by
    have hπ2_aesm : AEStronglyMeasurable (fun z : E × E ↦ ‖z.2‖ ^ 2)
        (η.map (Prod.map id Prod.fst)) := by
      rw [hη₁]; exact hπ2.aestronglyMeasurable
    rw [← hπ.integral_comp_snd hq2.aestronglyMeasurable, ← hη₁,
      integral_map (measurable_id.prodMap measurable_fst).aemeasurable hπ2_aesm]
    rfl
  -- Step 3: Apply Cauchy–Schwarz to the difference integral on `η`.
  have hint_gap : Integrable (fun w : E × E × E ↦ ⟪w.1 - w.2.2, w.2.1⟫) η :=
    (h1_int.sub h2_int).congr (ae_of_all η fun w ↦ (inner_sub_left _ _ _).symm)
  have hgap := abs_integral_inner_le_sqrt_mul_sqrt_aux hint_gap hnorm_diff_η hnorm_q_η
  rw [hnorm_diff_eq, hnorm_q_eq] at hgap
  have hdiff_eq : ∫ z : E × E, ⟪z.1, z.2⟫ ∂π - ∫ z : E × E, ⟪z.1, z.2⟫ ∂π' =
      ∫ w : E × E × E, ⟪w.1 - w.2.2, w.2.1⟫ ∂η := by
    rw [h1_eq, h2_eq, ← integral_sub h1_int h2_int]
    exact integral_congr_ae (ae_of_all η fun w ↦ (inner_sub_left _ _ _).symm)
  have hgap' := (abs_le.mp hgap).2
  linarith

omit [InnerProductSpace ℝ E] in
private theorem wassersteinEDist_two_ne_top
    [BorelSpace E] [SecondCountableTopology E]
    {p₁ p₂ : Measure E} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂) :
    TauCeti.wassersteinEDist 2 p₁ p₂ ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (continuous_fst.edist continuous_snd).measurable
    (hasFiniteMoment_of_memLp_id hp₁)).mp (hasFiniteMoment_of_memLp_id hp₂)

private theorem maximalCovariance_sub_le_wasserstein
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p₁ p₂ q : Measure E} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    [IsProbabilityMeasure q]
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂)
    (hq : MemLp (id : E → E) 2 q) :
    maximalCovariance p₁ q - maximalCovariance p₂ q ≤
      (TauCeti.wassersteinEDist 2 p₁ p₂).toReal * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q) := by
  have hne : TauCeti.wassersteinEDist 2 p₁ p₂ ≠ ⊤ := wassersteinEDist_two_ne_top hp₁ hp₂
  let w : ℝ := (TauCeti.wassersteinEDist 2 p₁ p₂).toReal
  let Q : ℝ := Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q)
  by_cases hQ : Q = 0
  · obtain ⟨γ, hγ⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hne
    simpa [hQ, Q] using maximalCovariance_sub_le_of_coupling hp₁ hp₂ hq hγ
  · have hQ_pos : 0 < Q := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hQ)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / Q
    have hδ : 0 < δ := div_pos hε hQ_pos
    have hw_lt : TauCeti.wassersteinEDist 2 p₁ p₂ < ENNReal.ofReal (w + δ) := by
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hw_lt
    have hγ_real : (eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ).toReal ≤ w + δ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hγ_lt.le
    have hsub := maximalCovariance_sub_le_of_coupling hp₁ hp₂ hq hγ
    calc maximalCovariance p₁ q - maximalCovariance p₂ q
        ≤ (eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 γ).toReal * Q := hsub
      _ ≤ (w + δ) * Q := mul_le_mul_of_nonneg_right hγ_real hQ_pos.le
      _ = w * Q + ε := by dsimp [δ]; field_simp [hQ_pos.ne']

/-- $W_2$-Lipschitz continuity of `maximalCovariance` in the left marginal. -/
theorem abs_maximalCovariance_sub_le_left
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p₁ p₂ q : Measure E} [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    [IsProbabilityMeasure q]
    (hp₁ : MemLp (id : E → E) 2 p₁) (hp₂ : MemLp (id : E → E) 2 p₂)
    (hq : MemLp (id : E → E) 2 q) :
    |maximalCovariance p₁ q - maximalCovariance p₂ q| ≤
      (TauCeti.wassersteinEDist 2 p₁ p₂).toReal * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q) := by
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 :=
    (continuous_fst.edist continuous_snd).measurable
  refine abs_sub_le_iff.mpr ⟨maximalCovariance_sub_le_wasserstein hp₁ hp₂ hq, ?_⟩
  rw [TauCeti.wassersteinEDist_comm hd 2 p₁ p₂]
  exact maximalCovariance_sub_le_wasserstein hp₂ hp₁ hq

/-- $W_2$-Lipschitz continuity of `maximalCovariance` in the right marginal. -/
theorem abs_maximalCovariance_sub_le_right
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p q₁ q₂ : Measure E} [IsProbabilityMeasure p] [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure q₂]
    (hp : MemLp (id : E → E) 2 p) (hq₁ : MemLp (id : E → E) 2 q₁)
    (hq₂ : MemLp (id : E → E) 2 q₂) :
    |maximalCovariance p q₁ - maximalCovariance p q₂| ≤
      (TauCeti.wassersteinEDist 2 q₁ q₂).toReal * Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂p) := by
  rw [maximalCovariance_comm p q₁, maximalCovariance_comm p q₂]
  exact abs_maximalCovariance_sub_le_left hq₁ hq₂ hp

/-- Every admissible martingale coupling for `PaperLib.MeasureTheory.martingaleMCovValue`
satisfies the Cauchy--Schwarz upper bound
`Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ν) * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q)`. -/
theorem integral_maximalCovariance_condKernel_le_sqrt_mul_sqrt
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν q : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (hν : MemLp (id : E → E) 2 ν) (hq : MemLp (id : E → E) 2 q)
    {π : Measure (E × E)} (hπ : IsMartingaleCouplingMeasure π μ ν)
    (hint : let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ) :
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ ≤
      Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ν) * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q) := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hν2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := hν.integrable_norm_pow two_ne_zero
  have hπ_snd : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) π := hπ.isCoupling.integrable_comp_snd hν2
  have hae_mem : ∀ᵐ x ∂μ, Integrable (fun y : E ↦ ‖y‖ ^ 2) (π.condKernel x) := by
    have hae := hπ_snd.condKernel_ae
    rwa [hπ.fst_eq] at hae
  have hcond_eq : ∫ x : E, (∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x)) ∂μ =
      ∫ y : E, ‖y‖ ^ 2 ∂ν := by
    have hck := Measure.integral_condKernel hπ_snd
    rw [hπ.fst_eq] at hck
    rw [hck, hπ.isCoupling.integral_comp_snd hν2.aestronglyMeasurable]
  have hint_sq : Integrable (fun x : E ↦ ∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x)) μ := by
    have hck := hπ_snd.integral_condKernel
    rwa [hπ.fst_eq] at hck
  refine abs_le_sqrt_mul_sqrt_of_half_weighted
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) ?_
  intro t ht
  have hae_le : ∀ᵐ x ∂μ,
      maximalCovariance (π.condKernel x) q ≤
        (t * ∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x) + t⁻¹ * ∫ w : E, ‖w‖ ^ 2 ∂q) / 2 := by
    filter_upwards [hae_mem] with x hx
    have hcs := maximalCovariance_le_sqrt_mul_sqrt (memLp_id_of_integrable_norm_sq hx) hq
    have hsq := mul_le_half_weighted_sq
      (a := Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x)))
      (b := Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q)) ht
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hcs.trans hsq
  have hint_rhs : Integrable (fun x : E ↦
      (t * ∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x) + t⁻¹ * ∫ w : E, ‖w‖ ^ 2 ∂q) / 2) μ :=
    ((hint_sq.const_mul t).add (integrable_const _)).div_const 2
  calc ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ
      ≤ ∫ x : E,
          (t * ∫ y : E, ‖y‖ ^ 2 ∂(π.condKernel x) + t⁻¹ * ∫ w : E, ‖w‖ ^ 2 ∂q) / 2 ∂μ :=
        integral_mono_ae hint hint_rhs hae_le
    _ = (t * ∫ y : E, ‖y‖ ^ 2 ∂ν + t⁻¹ * ∫ w : E, ‖w‖ ^ 2 ∂q) / 2 := by
        rw [integral_div, integral_add (hint_sq.const_mul t) (integrable_const _),
          integral_const_mul, hcond_eq, integral_const]
        simp [Measure.real]

/-- Upper bound on the admissible set of `PaperLib.MeasureTheory.martingaleMCovValue`. -/
theorem bddAbove_martingaleMCovValue
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν q : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (hν : MemLp (id : E → E) 2 ν) (hq : MemLp (id : E → E) 2 q) :
    BddAbove { v : ℝ | ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
      let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ ∧
        ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ = v } := by
  refine ⟨Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ν) * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q), ?_⟩
  rintro v ⟨π, hπ, hint_mcov, rfl⟩
  exact integral_maximalCovariance_condKernel_le_sqrt_mul_sqrt hν hq hπ hint_mcov

/-- Cauchy--Schwarz upper bound on `PaperLib.MeasureTheory.martingaleMCovValue`. -/
theorem martingaleMCovValue_le_sqrt_mul_sqrt
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν q : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (hν : MemLp (id : E → E) 2 ν) (hq : MemLp (id : E → E) 2 q) :
    martingaleMCovValue μ ν q ≤
      Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ν) * Real.sqrt (∫ w : E, ‖w‖ ^ 2 ∂q) := by
  rw [martingaleMCovValue_def]
  set S : Set ℝ :=
    { v : ℝ | ∃ (π : Measure (E × E)) (hπ : IsMartingaleCouplingMeasure π μ ν),
      let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ ∧
        ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ = v }
  by_cases hS : S.Nonempty
  · refine csSup_le hS ?_
    rintro v ⟨π, hπ, hint_mcov, rfl⟩
    exact integral_maximalCovariance_condKernel_le_sqrt_mul_sqrt hν hq hπ hint_mcov
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Every admissible martingale coupling gives at most `martingaleMCovValue μ ν q`. -/
theorem integral_maximalCovariance_condKernel_le_martingaleMCovValue
    [StandardBorelSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν q : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (hν : MemLp (id : E → E) 2 ν) (hq : MemLp (id : E → E) 2 q)
    {π : Measure (E × E)} (hπ : IsMartingaleCouplingMeasure π μ ν)
    (hint : let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      Integrable (fun x : E ↦ maximalCovariance (π.condKernel x) q) μ) :
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    ∫ x : E, maximalCovariance (π.condKernel x) q ∂μ ≤ martingaleMCovValue μ ν q := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  rw [martingaleMCovValue_def]
  exact le_csSup (bddAbove_martingaleMCovValue hν hq) ⟨π, hπ, hint, rfl⟩

/-- When the initial measure is a Dirac mass at the mean of `ν`,
`martingaleMCovValue (Measure.dirac x) ν q = maximalCovariance ν q`. -/
theorem martingaleMCovValue_dirac_left
    [StandardBorelSpace E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (x : E) {ν q : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure q]
    (hν : MemLp (id : E → E) 2 ν) (hq : MemLp (id : E → E) 2 q)
    (hmean : ∫ y : E, y ∂ν = x) :
    martingaleMCovValue (Measure.dirac x) ν q = maximalCovariance ν q := by
  have condKernel_eq_of : ∀ (π : Measure (E × E))
      (hπ : IsMartingaleCouplingMeasure π (Measure.dirac x) ν),
      let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      π.condKernel x = ν := by
    intro π hπ
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hcomp := hπ.isCoupling.condKernel_comp
    rwa [Measure.dirac_bind (Kernel.measurable _)] at hcomp
  have hprod_mart : IsMartingaleCouplingMeasure ((Measure.dirac x).prod ν) (Measure.dirac x) ν := by
    have hcomp : (Kernel.const E ν) ∘ₘ (Measure.dirac x) = ν :=
      Measure.dirac_bind (Kernel.measurable _) x
    have hmart := isMartingaleCouplingMeasure_compProd_of_ae
      (μ := Measure.dirac x) (integrable_dirac eNorm_lt_top)
      (Kernel.const E ν)
      (by rw [ae_dirac_iff (by measurability)]; exact hmean)
      (by rw [hcomp]; exact hν.integrable one_le_two)
    rwa [Measure.compProd_const, hcomp] at hmart
  have hmem_prod : ∃ v, v ∈ { v : ℝ | ∃ (π : Measure (E × E))
      (hπ : IsMartingaleCouplingMeasure π (Measure.dirac x) ν),
      let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      Integrable (fun z : E ↦ maximalCovariance (π.condKernel z) q) (Measure.dirac x) ∧
        ∫ z : E, maximalCovariance (π.condKernel z) q ∂(Measure.dirac x) = v } ∧
      v = maximalCovariance ν q := by
    let _ : IsFiniteMeasure ((Measure.dirac x).prod ν) := hprod_mart.isFiniteMeasure
    refine ⟨∫ z : E, maximalCovariance
        (((Measure.dirac x).prod ν).condKernel z) q ∂(Measure.dirac x),
      ⟨(Measure.dirac x).prod ν, hprod_mart, integrable_dirac eNorm_lt_top, rfl⟩, ?_⟩
    rw [integral_dirac _ x, condKernel_eq_of _ hprod_mart]
  refine le_antisymm ?_ ?_
  · rw [martingaleMCovValue_def]
    rcases hmem_prod with ⟨v₀, hv₀, -⟩
    refine csSup_le ⟨v₀, hv₀⟩ ?_
    rintro v ⟨π, hπ, -, rfl⟩
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    rw [integral_dirac _ x, condKernel_eq_of π hπ]
  · rcases hmem_prod with ⟨v₀, hv₀, hv₀_eq⟩
    rw [← hv₀_eq, martingaleMCovValue_def]
    exact le_csSup (bddAbove_martingaleMCovValue hν hq) hv₀

end BasicAPI

section Examples

/-- Non-vacuity example: in `ℝ²`, there exist probability measures with strictly positive
`maximalCovariance`. -/
theorem exists_pos_maximalCovariance_fin_two :
    ∃ p q : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure p ∧ IsProbabilityMeasure q ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 p ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 q ∧
      0 < maximalCovariance p q := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨Measure.dirac e0, Measure.dirac e0, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact (TauCeti.hasFiniteMoment_dirac 2 e0).memLp_id
  · exact (TauCeti.hasFiniteMoment_dirac 2 e0).memLp_id
  · rw [maximalCovariance_dirac_dirac, real_inner_self_eq_norm_sq]
    have hnorm : ‖e0‖ = 1 := by simp [e0]
    rw [hnorm]
    norm_num

/-- Sharp zero-covariance example in `ℝ²`. -/
theorem exists_zero_maximalCovariance_fin_two :
    ∃ p q : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure p ∧ IsProbabilityMeasure q ∧
      p ≠ q ∧ maximalCovariance p q = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨Measure.dirac 0, Measure.dirac e0, inferInstance, inferInstance, ?_, ?_⟩
  · intro heq
    have hdir := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {0}) heq
    have hne : e0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
      have hnorm : ‖e0‖ = 1 := by simp [e0]
      intro h0
      simp [h0] at hnorm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at hdir
  · rw [maximalCovariance_dirac_dirac, inner_zero_left]

end Examples

end MeasureTheory

end PaperLib
