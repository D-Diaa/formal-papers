/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.SuperBrownianMotion.HistoricalLogLaplace
public import PaperLib.Probability.SuperBrownianMotion.Process
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Historical Critical Super-Brownian Motion, Perkins' Modulus, and Ancestral Extinction

Formalizes:

1. **Perkins' Lévy modulus function and uniform modulus path set**:
   `PaperLib.ProbabilityTheory.perkinsModulus`, `historicalModulusSet`, and
   `historicalModulusSet_anti_delta`.
2. **Inhomogeneous historical critical binary-branching super-Brownian motion (`IsHistoricalSBM`)**:
   the canonical textbook Markov log-Laplace characterization on
   `SkorokhodSpace (EuclideanSpace ℝ (Fin d))` driven by the stopped Brownian path dynamics and
   historical mild log-Laplace equation `IsHistoricalMildLogLaplaceSolOn` (Dawson–Perkins 1991;
   Etheridge 2000; Le Gall 1999).
3. **Derived probabilistic theorems** (all proved from `IsHistoricalSBM` without smuggling):
   - One-time historical log-Laplace functional (`IsHistoricalSBM.logLaplace`);
   - $\tau$-ancestral log-Laplace functional (`IsHistoricalSBM.ancestral_laplace`);
   - Almost-sure post-$\tau$ path continuity of all historical supports
     (`IsHistoricalSBM.ae_continuousOn_Ioi_null`);
   - Ancestral absorption for open sets (`IsHistoricalSBM.ancestral_absorption_isOpen`) and
     general Borel sets (`IsHistoricalSBM.ancestral_absorption`);
   - **Perkins' ancestral extinction law** for all dimensions $d \in \mathbb{N}$ and Borel sets $A$
     (`IsHistoricalSBM.ancestral_extinction_prob`);
   - Spatial terminal projection to `ProbabilityTheory.IsCriticalSBM`
     (`IsHistoricalSBM.isCriticalSBM_terminal`), Wiener first-moment formula
     (`IsHistoricalSBM.firstMoment_terminal`), and a.s. terminal singleton vanishing
     (`IsHistoricalSBM.ae_terminal_singleton_eq_zero`).
4. **Base-case existence and hypothesis-sharpness witnesses**:
   `exists_isHistoricalSBM_zero`, `historicalModulusSet_eq_empty_of_neg`,
   `exists_not_isStoppedFiniteMeasure_ancestral_ne`, `eq_add_one_of_uncapped_log_modulus`, and
   `apply_eq_zero_of_uncapped_log_modulus`.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Perkins' Lévy Modulus Function and Uniform Modulus Path Set -/

section PerkinsModulus

/-- Perkins' Lévy modulus function $u \mapsto \sqrt{|u| \max(\log(1/|u|), 1)}$ on $\mathbb{R}$. -/
@[expose]
noncomputable def perkinsModulus (u : ℝ) : ℝ :=
  Real.sqrt (|u| * max (Real.log (1 / |u|)) 1)

lemma perkinsModulus_def (u : ℝ) :
    perkinsModulus u = Real.sqrt (|u| * max (Real.log (1 / |u|)) 1) := rfl

@[simp]
lemma perkinsModulus_zero : perkinsModulus 0 = 0 := by simp [perkinsModulus]

@[simp]
lemma perkinsModulus_neg (u : ℝ) : perkinsModulus (-u) = perkinsModulus u := by
  simp [perkinsModulus]

/-- Perkins' modulus function takes non-negative values everywhere. -/
lemma perkinsModulus_nonneg (u : ℝ) : 0 ≤ perkinsModulus u := Real.sqrt_nonneg _

/-- Perkins' modulus function is strictly positive for nonzero $u \in \mathbb{R}$. -/
lemma perkinsModulus_pos {u : ℝ} (hu : u ≠ 0) : 0 < perkinsModulus u := by
  rw [perkinsModulus_def]
  exact Real.sqrt_pos.mpr
    (mul_pos (abs_pos.mpr hu) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

private lemma abs_mul_max_log_eq_max_neg_mul_log (u : ℝ) :
    |u| * max (Real.log (1 / |u|)) 1 = max (-(|u| * Real.log |u|)) |u| := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpos : 0 < |u| := abs_pos.mpr hu
    rw [one_div, Real.log_inv]
    rcases le_total 1 (-Real.log |u|) with hle | hle
    · rw [max_eq_left hle, max_eq_left]
      · ring
      · rw [neg_mul_eq_mul_neg]; exact le_mul_of_one_le_right hpos.le hle
    · rw [max_eq_right hle, mul_one, max_eq_right]
      rw [neg_mul_eq_mul_neg]; exact mul_le_of_le_one_right hpos.le hle

/-- For $|u| \le e^{-1}$, Perkins' modulus equals $\sqrt{|u| \cdot |\log |u||}$. -/
theorem perkinsModulus_eq_sqrt_abs_mul_abs_log {u : ℝ} (hu : |u| ≤ Real.exp (-1)) :
    perkinsModulus u = Real.sqrt (|u| * |Real.log (|u|)|) := by
  rw [perkinsModulus_def]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hpos : 0 < |u| := abs_pos.mpr hu0
    have hlog : Real.log |u| ≤ -1 := (Real.log_le_iff_le_exp hpos).mpr hu
    have hlog_inv : 1 ≤ Real.log (1 / |u|) := by rw [one_div, Real.log_inv]; linarith
    have habs_log : |Real.log (|u|)| = -Real.log (|u|) := abs_of_nonpos (by linarith)
    rw [max_eq_left hlog_inv, one_div, Real.log_inv, habs_log]

/-- For $|u| \le e^{-1}$, Perkins' modulus equals $\sqrt{|u \log |u||}$. -/
theorem perkinsModulus_eq_sqrt_abs_mul_log {u : ℝ} (hu : |u| ≤ Real.exp (-1)) :
    perkinsModulus u = Real.sqrt (|u * Real.log (|u|)|) := by
  rw [perkinsModulus_eq_sqrt_abs_mul_abs_log hu, abs_mul]

/-- Perkins' modulus function is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_perkinsModulus_Ici : MonotoneOn perkinsModulus (Set.Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ max (-(x * Real.log x)) x
  have hg_eq : ∀ x : ℝ, 0 ≤ x → perkinsModulus x = Real.sqrt (g x) := fun x hx ↦ by
    rw [perkinsModulus_def, abs_mul_max_log_eq_max_neg_mul_log, abs_of_nonneg hx]
  have hg_left : ∀ x ∈ Set.Icc (0 : ℝ) (Real.exp (-1)), g x = -(x * Real.log x) := fun x hx ↦ by
    dsimp only [g]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp
    · have hlog : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx_pos).mpr hx.2
      exact max_eq_left (by nlinarith)
  have hg_right : ∀ x ∈ Set.Ici (Real.exp (-1)), g x = x := fun x hx ↦ by
    dsimp only [g]
    have hlog : -1 ≤ Real.log x := (Real.le_log_iff_exp_le ((Real.exp_pos (-1)).trans_le hx)).mpr hx
    exact max_eq_right (by nlinarith [(Real.exp_pos (-1)).trans_le hx])
  have hg_mono_left : MonotoneOn g (Set.Icc 0 (Real.exp (-1))) := fun x hx y hy hxy ↦ by
    rw [hg_left x hx, hg_left y hy, neg_le_neg_iff]
    exact Real.mul_log_strictAntiOn.antitoneOn hx hy hxy
  have hg_mono_right : MonotoneOn g (Set.Ici (Real.exp (-1))) := fun x hx y hy hxy ↦ by
    rw [hg_right x hx, hg_right y hy]; exact hxy
  intro x hx y hy hxy
  rw [hg_eq x hx, hg_eq y hy]
  refine Real.sqrt_le_sqrt ?_
  rcases le_total x (Real.exp (-1)) with hx1 | hx1
  · rcases le_total y (Real.exp (-1)) with hy1 | hy1
    · exact hg_mono_left ⟨hx, hx1⟩ ⟨hy, hy1⟩ hxy
    · exact (hg_mono_left ⟨hx, hx1⟩ ⟨(Real.exp_pos (-1)).le, le_rfl⟩ hx1).trans
        (hg_mono_right le_rfl hy1 hy1)
  · exact hg_mono_right hx1 (hx1.trans hxy) hxy

/-- Perkins' modulus function is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_perkinsModulus : Continuous perkinsModulus := by
  have heq : perkinsModulus = fun u ↦ Real.sqrt (max (-(|u| * Real.log |u|)) |u|) := by
    ext u; rw [perkinsModulus_def, abs_mul_max_log_eq_max_neg_mul_log]
  rw [heq]
  exact Real.continuous_sqrt.comp
    ((Real.continuous_mul_log.comp continuous_abs).neg.max continuous_abs)

/-- The set of continuous paths $y \in D([0, \infty), E)$ satisfying Perkins' uniform modulus of
continuity with constant $c$ at lag threshold $\delta$. -/
@[expose]
def historicalModulusSet {E : Type*} [PseudoMetricSpace E] (c δ : ℝ) :
    Set (SkorokhodSpace E) :=
  {y | Continuous (fun t : ℝ≥0 ↦ y t) ∧ ∀ r s : ℝ≥0, 0 < (r : ℝ) → 0 < (s : ℝ) →
    |(r : ℝ) - (s : ℝ)| ≤ δ → dist (y r) (y s) ≤ c * perkinsModulus ((r : ℝ) - (s : ℝ))}

lemma historicalModulusSet_def {E : Type*} [PseudoMetricSpace E] (c δ : ℝ) :
    historicalModulusSet (E := E) c δ =
      {y | Continuous (fun t : ℝ≥0 ↦ y t) ∧ ∀ r s : ℝ≥0, 0 < (r : ℝ) → 0 < (s : ℝ) →
        |(r : ℝ) - (s : ℝ)| ≤ δ → dist (y r) (y s) ≤ c * perkinsModulus ((r : ℝ) - (s : ℝ))} := rfl

lemma mem_historicalModulusSet_iff {E : Type*} [PseudoMetricSpace E] {c δ : ℝ}
    {y : SkorokhodSpace E} :
    y ∈ historicalModulusSet c δ ↔
      Continuous (fun t : ℝ≥0 ↦ y t) ∧ ∀ r s : ℝ≥0, 0 < (r : ℝ) → 0 < (s : ℝ) →
        |(r : ℝ) - (s : ℝ)| ≤ δ → dist (y r) (y s) ≤ c * perkinsModulus ((r : ℝ) - (s : ℝ)) :=
  Iff.rfl

/-- Every constant path lies in `historicalModulusSet c δ` whenever $c \ge 0$. -/
theorem const_mem_historicalModulusSet {E : Type*} [PseudoMetricSpace E]
    {c δ : ℝ} (hc : 0 ≤ c) (x : E) :
    SkorokhodSpace.const x ∈ historicalModulusSet c δ :=
  ⟨by simpa using (_root_.continuous_const : Continuous (fun _ : ℝ≥0 ↦ x)),
    fun _ _ _ _ _ ↦ by simpa using mul_nonneg hc (perkinsModulus_nonneg _)⟩

/-- `historicalModulusSet c δ` is antitone in the lag threshold $\delta$. -/
theorem historicalModulusSet_anti_delta {E : Type*} [PseudoMetricSpace E]
    {c δ₁ δ₂ : ℝ} (hδ : δ₂ ≤ δ₁) :
    historicalModulusSet (E := E) c δ₁ ⊆ historicalModulusSet c δ₂ :=
  fun _ ⟨hy_cont, hy_mod⟩ ↦ ⟨hy_cont, fun r s hr hs hrs ↦ hy_mod r s hr hs (hrs.trans hδ)⟩

end PerkinsModulus

/-! ### 2. Historical Critical Super-Brownian Motion and Derived Probabilistic Theorems -/

section HistoricalSBM

/-- Canonical Markov log-Laplace characterization of an inhomogeneous historical critical
binary-branching ($\psi(u) = u^2$) super-Brownian motion $\{H_s\}_{s \ge \tau}$ on
$D([0, \infty), \mathbb{R}^d)$ under probability measure $Q$, started at time $\tau \ge 0$ from
$\mu \in M^\tau_F(D(\mathbb{R}_+, \mathbb{R}^d))$. -/
structure IsHistoricalSBM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (τ : ℝ≥0) (μ : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d))))
    (Q : Measure Ω)
    (H : ℝ≥0 → Ω → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))) : Prop where
  /-- The underlying law $Q$ is a probability measure. -/
  isProbabilityMeasure_Q : IsProbabilityMeasure Q
  /-- The initial measure $\mu$ is a finite measure concentrated on paths stopped at $\tau$. -/
  isStoppedFiniteMeasure_init : IsStoppedFiniteMeasure τ μ
  /-- For every $s \ge \tau$, $H_s$ is measurable and $M^s_F$-valued. -/
  measurable_and_stopped :
    ∀ s : ℝ≥0, τ ≤ s → Measurable (H s) ∧ ∀ ω, IsStoppedFiniteMeasure s (H s ω)
  /-- Almost surely under $Q$, $H_\tau = \mu$. -/
  ae_init : ∀ᵐ ω ∂Q, H τ ω = μ
  /-- Weak path continuity on $[\tau, \infty)$ against bounded continuous test functionals. -/
  continuousOn_integral :
    ∀ Φ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ,
      Continuous Φ → (∃ C, ∀ y, |Φ y| ≤ C) →
      ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ ∫ y, Φ y ∂(H s ω)) (Set.Ici τ)
  /-- Time-inhomogeneous Markov log-Laplace transition identity with respect to the natural
  filtration and the historical mild log-Laplace equation on $[s_1, s_2]$. -/
  markov_logLaplace :
    ∀ (s₁ s₂ : ℝ≥0), τ ≤ s₁ → s₁ ≤ s₂ →
      ∀ (k : ℕ) (u : Fin k → ℝ≥0), (∀ i, τ ≤ u i ∧ u i ≤ s₁) →
        ∀ (G : (Fin k → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))) → ℝ) (MG : ℝ),
          Measurable G → (∀ ν, |G ν| ≤ MG) →
          ∀ (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) (MF : ℝ)
            (V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ),
            Measurable F → (∀ y, 0 ≤ F y ∧ F y ≤ MF) →
            IsHistoricalMildLogLaplaceSolOn d s₁ s₂ F V →
            ∫ ω, G (fun i ↦ H (u i) ω) * Real.exp (-∫ y, F y ∂(H s₂ ω)) ∂Q =
              ∫ ω, G (fun i ↦ H (u i) ω) * Real.exp (-∫ z, V s₁ z ∂(H s₁ ω)) ∂Q

lemma isHistoricalSBM_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (τ : ℝ≥0) (μ : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d))))
    (Q : Measure Ω)
    (H : ℝ≥0 → Ω → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))) :
    IsHistoricalSBM τ μ Q H ↔
      IsProbabilityMeasure Q ∧
      IsStoppedFiniteMeasure τ μ ∧
      (∀ s : ℝ≥0, τ ≤ s → Measurable (H s) ∧ ∀ ω, IsStoppedFiniteMeasure s (H s ω)) ∧
      (∀ᵐ ω ∂Q, H τ ω = μ) ∧
      (∀ Φ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ,
        Continuous Φ → (∃ C, ∀ y, |Φ y| ≤ C) →
        ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ ∫ y, Φ y ∂(H s ω)) (Set.Ici τ)) ∧
      (∀ (s₁ s₂ : ℝ≥0), τ ≤ s₁ → s₁ ≤ s₂ →
        ∀ (k : ℕ) (u : Fin k → ℝ≥0), (∀ i, τ ≤ u i ∧ u i ≤ s₁) →
          ∀ (G : (Fin k → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))) → ℝ) (MG : ℝ),
            Measurable G → (∀ ν, |G ν| ≤ MG) →
            ∀ (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) (MF : ℝ)
              (V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ),
              Measurable F → (∀ y, 0 ≤ F y ∧ F y ≤ MF) →
              IsHistoricalMildLogLaplaceSolOn d s₁ s₂ F V →
              ∫ ω, G (fun i ↦ H (u i) ω) * Real.exp (-∫ y, F y ∂(H s₂ ω)) ∂Q =
                ∫ ω, G (fun i ↦ H (u i) ω) * Real.exp (-∫ z, V s₁ z ∂(H s₁ ω)) ∂Q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Spatial terminal projection $X_t := H_t \circ \pi_t^{-1}$ ($t \ge 0$) of a historical
process. -/
@[expose]
noncomputable def terminalProjection {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {Ω : Type*} (H : ℝ≥0 → Ω → Measure (SkorokhodSpace E)) (t : ℝ) (ω : Ω) : Measure E :=
  (H (Real.toNNReal t) ω).map (fun y ↦ y (Real.toNNReal t))

lemma terminalProjection_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {Ω : Type*} (H : ℝ≥0 → Ω → Measure (SkorokhodSpace E)) (t : ℝ) (ω : Ω) :
    terminalProjection H t ω = (H (Real.toNNReal t) ω).map (fun y ↦ y (Real.toNNReal t)) := rfl

namespace IsHistoricalSBM

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {τ : ℝ≥0} {μ : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))}
  {Q : Measure Ω} {H : ℝ≥0 → Ω → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))}

/-- **One-time historical log-Laplace functional** derived from `IsHistoricalSBM.markov_logLaplace`:
$$\int_\Omega \exp\Bigl(-\int F\,dH_t\Bigr)\,dQ = \exp\Bigl(-\int V(\tau, z)\,d\mu(z)\Bigr).$$ -/
theorem logLaplace (hH : IsHistoricalSBM τ μ Q H) {t : ℝ≥0} (hτt : τ ≤ t)
    {MF : ℝ} {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    {V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF_m : Measurable F) (hF_b : ∀ y, 0 ≤ F y ∧ F y ≤ MF)
    (hV : IsHistoricalMildLogLaplaceSolOn d τ t F V) :
    ∫ ω, Real.exp (-∫ y, F y ∂(H t ω)) ∂Q = Real.exp (-∫ z, V τ z ∂μ) := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  have hmk := hH.markov_logLaplace τ t le_rfl hτt 0 Fin.elim0 (fun i ↦ i.elim0)
    (fun _ ↦ 1) 1 measurable_const (fun _ ↦ by norm_num) F MF V hF_m hF_b hV
  simp only [one_mul] at hmk
  rw [hmk]
  have hcongr : (fun ω ↦ Real.exp (-∫ z, V τ z ∂(H τ ω))) =ᵐ[Q]
      fun _ ↦ Real.exp (-∫ z, V τ z ∂μ) := by
    filter_upwards [hH.ae_init] with ω hω; rw [hω]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Derived $\tau$-ancestral log-Laplace functional**: for any bounded nonnegative Borel
$\phi : D(\mathbb{R}_+, \mathbb{R}^d) \to [0, M]$ and $t \ge \tau$,
$$\mathbb{E}_Q\bigl[\exp(-\langle \phi \circ \mathrm{stopAt}\;\tau, H_t\rangle)\bigr]
  = \exp\!\left(-\int \frac{\phi(w^\tau)}{1 + (t - \tau)\phi(w^\tau)}\,d\mu(w)\right).$$ -/
theorem ancestral_laplace (hH : IsHistoricalSBM τ μ Q H) {M : ℝ}
    {ϕ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_b : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ M)
    {t : ℝ≥0} (hτt : τ ≤ t) :
    ∫ ω, Real.exp (-∫ y, ϕ (stopAt τ y) ∂(H t ω)) ∂Q =
      Real.exp (-∫ w, ϕ (stopAt τ w) / (1 + ((t : ℝ) - (τ : ℝ)) * ϕ (stopAt τ w)) ∂μ) :=
  hH.logLaplace hτt (hϕ_m.comp (measurable_stopAt τ)) (fun y ↦ hϕ_b (stopAt τ y))
    (isHistoricalMildLogLaplaceSolOn_ancestral hϕ_m hϕ_b)

private lemma measure_open_eq_zero_of_weak_continuousOn
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {t₀ : ℝ≥0} {ν : ℝ≥0 → Measure X}
    (hfin : ∀ s ≥ t₀, IsFiniteMeasure (ν s))
    (hcont : ∀ Φ : X → ℝ, Continuous Φ → (∃ C, ∀ x, |Φ x| ≤ C) →
      ContinuousOn (fun s : ℝ≥0 ↦ ∫ x, Φ x ∂(ν s)) (Set.Ici t₀))
    {U : Set X} (hU : IsOpen U)
    (hnull : ∀ q : ℚ≥0, t₀ ≤ (q : ℝ≥0) → ν (q : ℝ≥0) U = 0) :
    ∀ s ≥ t₀, ν s U = 0 := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hdense : ∀ s ≥ t₀, ∃ q : ℕ → ℚ≥0,
      (∀ n, t₀ ≤ (q n : ℝ≥0)) ∧ Tendsto (fun n ↦ (q n : ℝ≥0)) atTop (𝓝 s) := fun s hs ↦ by
    have hstep : ∀ n : ℕ, ∃ q : ℚ≥0,
        s ≤ (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hr_nn : 0 ≤ r := by exact_mod_cast (NNReal.coe_nonneg s).trans hr1.le
      refine ⟨⟨r, hr_nn⟩, NNReal.coe_le_coe.mp hr1.le, hr2⟩
    choose q hq1 hq2 using hstep
    refine ⟨q, fun n ↦ hs.trans (hq1 n), ?_⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (s : ℝ)) atTop (𝓝 (s : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ NNReal.coe_le_coe.mpr (hq1 n)) (fun n ↦ (hq2 n).le)
  intro s hs
  have : IsFiniteMeasure (ν s) := hfin s hs
  obtain ⟨q, hq_ge, hq_lim⟩ := hdense s hs
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = Set.univ := by rw [← compl_empty, ← hUc, compl_compl]
    have hcont1 := hcont (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩
    have hlim := (hcont1 s hs).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall fun n ↦ hq_ge n))
    have hzero : ∀ n, ∫ _, (1 : ℝ) ∂(ν (q n : ℝ≥0)) = 0 := fun n ↦ by
      have : IsFiniteMeasure (ν (q n : ℝ≥0)) := hfin _ (hq_ge n)
      have h0 : ν (q n : ℝ≥0) Set.univ = 0 := hU_univ ▸ hnull (q n) (hq_ge n)
      simp [Measure.real, h0]
    have hval : ∫ _, (1 : ℝ) ∂(ν s) = 0 := by
      have hconst0 : Tendsto (fun n ↦ ∫ _, (1 : ℝ) ∂(ν (q n : ℝ≥0))) atTop (𝓝 (0 : ℝ)) := by
        simp [hzero]
      exact tendsto_nhds_unique hlim hconst0
    have hreal : (ν s).real Set.univ = 0 := by simpa [Measure.real] using hval
    rw [hU_univ]
    exact (measureReal_eq_zero_iff (measure_ne_top (ν s) Set.univ)).mp hreal
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    let Φ : ℕ → X → ℝ := fun k x ↦ min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ)
    have hΦ_cont : ∀ k, Continuous (Φ k) := fun k ↦
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
    have hΦ_bdd : ∀ k x, 0 ≤ Φ k x ∧ Φ k x ≤ 1 := fun k x ↦
      ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg), min_le_left _ _⟩
    have hΦ_int0 : ∀ k, ∫ x, Φ k x ∂(ν s) = 0 := fun k ↦ by
      have hcontk := hcont (Φ k) (hΦ_cont k) ⟨1, fun x ↦ by
        rw [abs_of_nonneg (hΦ_bdd k x).1]; exact (hΦ_bdd k x).2⟩
      have hlim := (hcontk s hs).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
          (Eventually.of_forall fun n ↦ hq_ge n))
      have hq0 : ∀ n, ∫ x, Φ k x ∂(ν (q n : ℝ≥0)) = 0 := fun n ↦ by
        have hae : Φ k =ᵐ[ν (q n : ℝ≥0)] (fun _ ↦ 0) := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) (hnull (q n) (hq_ge n))
          by_contra hxU
          have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
          exact hx (by simp [Φ, h0])
        rw [integral_congr_ae hae, integral_zero]
      exact tendsto_nhds_unique hlim (by
        change Tendsto (fun n ↦ ∫ x, Φ k x ∂(ν (q n : ℝ≥0))) atTop (𝓝 0)
        simp [hq0])
    have hΦ_tendsto : ∀ x : X,
        Tendsto (fun k : ℕ ↦ Φ k x) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hpos : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx)
        have hdiv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * Metric.infDist x Uᶜ) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hpos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hdiv.eventually_ge_atTop (1 : ℝ)] with k hk
        exact (min_eq_left hk).symm
      · rw [Set.indicator_of_notMem hx]
        have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
        simp [Φ, h0]
    have hlim_dct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hΦ_cont k).measurable.aestronglyMeasurable) (integrable_const (1 : ℝ) (μ := ν s))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bdd k x).1]; exact (hΦ_bdd k x).2)
      (Eventually.of_forall hΦ_tendsto)
    have h_int_U : ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν s) = (ν s).real U := by
      change ∫ x, U.indicator (1 : X → ℝ) x ∂(ν s) = (ν s).real U
      exact integral_indicator_one (μ := ν s) hU.measurableSet
    have hreal : (ν s).real U = 0 := by
      rw [← h_int_U]
      exact tendsto_nhds_unique hlim_dct (by simp [hΦ_int0])
    exact (measureReal_eq_zero_iff (measure_ne_top (ν s) U)).mp hreal

private lemma ae_measure_eq_zero_of_integral_exp_eq_one
    {s : ℝ≥0} (hH : IsHistoricalSBM τ μ Q H) (hs : τ ≤ s)
    {S : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))} (hS : MeasurableSet S)
    (hlap : ∫ ω, Real.exp (-∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y ∂(H s ω)) ∂Q = 1) :
    ∀ᵐ ω ∂Q, H s ω S = 0 := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  have hmeas_H : Measurable (H s) := (hH.measurable_and_stopped s hs).1
  have hfin_H : ∀ ω, IsFiniteMeasure (H s ω) := fun ω ↦ ((hH.measurable_and_stopped s hs).2 ω).1
  have hcongr : (fun ω ↦ Real.exp (-∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y ∂(H s ω))) =
      fun ω ↦ Real.exp (-(H s ω).real S) := by
    ext ω
    have : IsFiniteMeasure (H s ω) := hfin_H ω
    have h1 : ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y ∂(H s ω) = (H s ω).real S := by
      change ∫ y, S.indicator (1 : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) y ∂(H s ω) = _
      exact integral_indicator_one hS
    rw [h1]
  rw [hcongr] at hlap
  have hint_f : Integrable (fun ω ↦ Real.exp (-(H s ω).real S)) Q := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact (Real.continuous_exp.measurable.comp (measurable_neg.comp
        (ENNReal.measurable_toReal.comp
          ((Measure.measurable_coe hS).comp hmeas_H)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
  have h_diff : ∫ ω, ((1 : ℝ) - Real.exp (-(H s ω).real S)) ∂Q = 0 := by
    rw [integral_sub (integrable_const 1) hint_f, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hlap, sub_self]
  have h_nn : ∀ ω, 0 ≤ (1 : ℝ) - Real.exp (-(H s ω).real S) := fun ω ↦ by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measureReal_nonneg (μ := H s ω) (s := S)))]
  have hae := (integral_eq_zero_iff_of_nonneg h_nn ((integrable_const 1).sub hint_f)).mp h_diff
  filter_upwards [hae] with ω hω
  have : IsFiniteMeasure (H s ω) := hfin_H ω
  have hsub : (1 : ℝ) - Real.exp (-(H s ω).real S) = 0 := hω
  have hexp1 : Real.exp (-(H s ω).real S) = 1 := (sub_eq_zero.mp hsub).symm
  have h0 : -(H s ω).real S = 0 := (Real.exp_eq_one_iff (-(H s ω).real S)).mp hexp1
  have h0' : (H s ω).real S = 0 := neg_eq_zero.mp h0
  exact (measureReal_eq_zero_iff (measure_ne_top (H s ω) S)).mp h0'

/-- Almost surely under `IsHistoricalSBM`, for ALL times $s \ge \tau$ simultaneously, $H_s$ assigns
zero mass to paths that are discontinuous on $(\tau, \infty)$. -/
theorem ae_continuousOn_Ioi_null (hH : IsHistoricalSBM τ μ Q H) :
    ∀ᵐ ω ∂Q, ∀ s : ℝ≥0, τ ≤ s →
      H s ω {y : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) | ¬ ContinuousOn y (Set.Ioi τ)} = 0 := by
  let N : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) := {y | ¬ ContinuousOn y (Set.Ioi τ)}
  have hN_open : IsOpen N := (isClosed_continuousOn_Ioi τ).isOpen_compl
  have hfixed : ∀ s : ℝ≥0, τ ≤ s → ∀ᵐ ω ∂Q, H s ω N = 0 := fun s hs ↦ by
    have hF_m : Measurable (N.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hN_open.measurableSet
    have hF_b : ∀ y, 0 ≤ N.indicator (fun _ ↦ (1 : ℝ)) y ∧ N.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 :=
      fun y ↦ by by_cases hy : y ∈ N <;> simp [hy]
    obtain ⟨V, hV⟩ := exists_isHistoricalMildLogLaplaceSolOn τ s hF_m hF_b
    have hVτ : ∀ z, V τ z = 0 := fun z ↦ by
      have heq := hV.2.2.2 τ le_rfl hs z
      have hrhs0 : historicalBrownianExpect d τ s (N.indicator (fun _ ↦ (1 : ℝ))) z = 0 := by
        rw [historicalBrownianExpect_def]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
        have hcont : ContinuousOn (stopAt s (appendContinuousPath τ z w)) (Set.Ioi τ) :=
          (continuousOn_Ici_stopAt_appendContinuousPath hs z w).mono Set.Ioi_subset_Ici_self
        have hnot : stopAt s (appendContinuousPath τ z w) ∉ N := by simp [N, hcont]
        exact Set.indicator_of_notMem hnot _
      have hint_nn : 0 ≤ ∫ r in (τ : ℝ)..(s : ℝ),
          historicalBrownianExpect d τ (Real.toNNReal r) (fun y ↦ V (Real.toNNReal r) y ^ 2) z :=
        intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hs) fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      linarith [hV.2.1 τ le_rfl hs z]
    have hlap := hH.logLaplace hs hF_m hF_b hV
    simp only [hVτ, integral_zero, neg_zero, Real.exp_zero] at hlap
    exact ae_measure_eq_zero_of_integral_exp_eq_one hH hs hN_open.measurableSet hlap
  have hrat : ∀ᵐ ω ∂Q, ∀ q : ℚ≥0, τ ≤ (q : ℝ≥0) → H (q : ℝ≥0) ω N = 0 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : τ ≤ (q : ℝ≥0)
    · filter_upwards [hfixed (q : ℝ≥0) hq] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  filter_upwards [hrat] with ω hω
  exact measure_open_eq_zero_of_weak_continuousOn
    (fun s hs ↦ ((hH.measurable_and_stopped s hs).2 ω).1)
    (fun Φ hΦ hC ↦ hH.continuousOn_integral Φ hΦ hC ω) hN_open hω

/-- **Derived ancestral absorption for open sets**: for any open set $U \subseteq D(\mathbb{R}_+,
\mathbb{R}^d)$ and $t \ge \tau$, zero $\tau$-ancestral mass in $U$ at time $t$ persists for all
$s \ge t$ almost surely. -/
theorem ancestral_absorption_isOpen (hH : IsHistoricalSBM τ μ Q H)
    {U : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))} (hU : IsOpen U)
    {t : ℝ≥0} (hτt : τ ≤ t) :
    ∀ᵐ ω ∂Q, H t ω {y | stopAt τ y ∈ U} = 0 →
      ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ U} = 0 := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  let S : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) := {y | stopAt τ y ∈ U}
  have hS_meas : MeasurableSet S := measurable_stopAt τ hU.measurableSet
  have hmeas_Ht : Measurable (H t) := (hH.measurable_and_stopped t hτt).1
  let G : (Fin 1 → Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))) → ℝ :=
    fun ν ↦ ({ν₀ : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) | ν₀ S = 0}).indicator
      (fun _ ↦ (1 : ℝ)) (ν 0)
  have hG_m : Measurable G :=
    (measurable_const.indicator
      ((Measure.measurable_coe hS_meas) (measurableSet_singleton 0))).comp (measurable_pi_apply 0)
  have hG_b : ∀ ν, |G ν| ≤ 1 := fun ν ↦ by
    dsimp only [G]
    by_cases h : ν 0 S = 0 <;> simp [h]
  have hfixed : ∀ s : ℝ≥0, t ≤ s → ∀ᵐ ω ∂Q, H t ω S = 0 → H s ω S = 0 := fun s hts ↦ by
    have hτs : τ ≤ s := hτt.trans hts
    have hmeas_Hs : Measurable (H s) := (hH.measurable_and_stopped s hτs).1
    have hfin_Hs : ∀ ω, IsFiniteMeasure (H s ω) := fun ω ↦ ((hH.measurable_and_stopped s hτs).2 ω).1
    let ϕ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hϕ_m : Measurable ϕ := measurable_const.indicator hS_meas
    have hϕ_b : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1 := fun y ↦ by by_cases hy : y ∈ S <;> simp [ϕ, hy]
    have hF_eq : (fun y ↦ ϕ (stopAt t y)) = ϕ := by
      ext y
      have hstop : stopAt τ (stopAt t y) = stopAt τ y := by rw [stopAt_stopAt, min_eq_right hτt]
      by_cases hy : stopAt τ y ∈ U
      · simp [ϕ, S, hstop, hy]
      · simp [ϕ, S, hstop, hy]
    have hV_sol := isHistoricalMildLogLaplaceSolOn_ancestral (τ₀ := t) (t := s) hϕ_m hϕ_b
    have hmk := hH.markov_logLaplace t s hτt hts 1 (fun _ ↦ t) (fun _ ↦ ⟨hτt, le_rfl⟩)
      G 1 hG_m hG_b (fun y ↦ ϕ (stopAt t y)) 1
      (fun r z ↦ ϕ (stopAt t z) / (1 + ((s : ℝ) - (r : ℝ)) * ϕ (stopAt t z)))
      (hϕ_m.comp (measurable_stopAt t)) (fun y ↦ hϕ_b (stopAt t y)) hV_sol
    have hrhs_eq :
        ∫ ω, G (fun _ ↦ H t ω) * Real.exp (-∫ z,
            ϕ (stopAt t z) / (1 + ((s : ℝ) - (t : ℝ)) * ϕ (stopAt t z)) ∂(H t ω)) ∂Q =
        ∫ ω, G (fun _ ↦ H t ω) ∂Q := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases h0 : H t ω S = 0
      · have hae :
            (fun z ↦ ϕ (stopAt t z) / (1 + ((s : ℝ) - (t : ℝ)) * ϕ (stopAt t z))) =ᵐ[H t ω]
              (fun _ ↦ 0) := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun z hz ↦ ?_) h0
          by_contra hzS
          have hzt : stopAt t z ∉ S := by
            have hstop : stopAt τ (stopAt t z) = stopAt τ z := by
              rw [stopAt_stopAt, min_eq_right hτt]
            simpa [S, hstop] using hzS
          exact hz (by simp [ϕ, hzt])
        change G (fun _ ↦ H t ω) * Real.exp (-∫ z,
            ϕ (stopAt t z) / (1 + ((s : ℝ) - (t : ℝ)) * ϕ (stopAt t z)) ∂(H t ω)) = _
        rw [integral_congr_ae hae, integral_zero, neg_zero, Real.exp_zero, mul_one]
      · have hG0 : G (fun _ ↦ H t ω) = 0 := by simp [G, h0]
        simp [hG0]
    have hlhs_eq :
        ∫ ω, G (fun _ ↦ H t ω) * Real.exp (-∫ y, ϕ (stopAt t y) ∂(H s ω)) ∂Q =
        ∫ ω, G (fun _ ↦ H t ω) * Real.exp (-(H s ω).real S) ∂Q := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have : IsFiniteMeasure (H s ω) := hfin_Hs ω
      have h1 : ∫ y, ϕ (stopAt t y) ∂(H s ω) = (H s ω).real S := by
        rw [hF_eq]
        change ∫ y, S.indicator (1 : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) y ∂(H s ω) = _
        exact integral_indicator_one hS_meas
      change G (fun _ ↦ H t ω) * Real.exp (-∫ y, ϕ (stopAt t y) ∂(H s ω)) = _
      rw [h1]
    rw [hlhs_eq, hrhs_eq] at hmk
    have hint1 : Integrable (fun ω ↦ G (fun _ ↦ H t ω)) Q :=
      Integrable.of_bound
        (hG_m.comp (measurable_pi_iff.mpr fun _ ↦ hmeas_Ht)).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hG_b (fun _ ↦ H t ω))
    have hint2 : Integrable (fun ω ↦ G (fun _ ↦ H t ω) * Real.exp (-(H s ω).real S)) Q := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · exact ((hG_m.comp (measurable_pi_iff.mpr fun _ ↦ hmeas_Ht)).mul
          (Real.continuous_exp.measurable.comp (measurable_neg.comp (ENNReal.measurable_toReal.comp
            ((Measure.measurable_coe hS_meas).comp hmeas_Hs))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hG_b (fun _ ↦ H t ω))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    have hdiff0 :
        ∫ ω, (G (fun _ ↦ H t ω) - G (fun _ ↦ H t ω) * Real.exp (-(H s ω).real S)) ∂Q = 0 := by
      rw [integral_sub hint1 hint2, hmk, sub_self]
    have hnn :
        ∀ ω, 0 ≤ G (fun _ ↦ H t ω) - G (fun _ ↦ H t ω) * Real.exp (-(H s ω).real S) := fun ω ↦ by
      have hG_nn : 0 ≤ G (fun _ ↦ H t ω) := by
        dsimp only [G]; by_cases h : H t ω S = 0 <;> simp [h]
      have hexp_le : Real.exp (-(H s ω).real S) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
      nlinarith
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hint1.sub hint2)).mp hdiff0
    filter_upwards [hae] with ω hω ht0
    have : IsFiniteMeasure (H s ω) := hfin_Hs ω
    have hG1 : G (fun _ ↦ H t ω) = 1 := by simp [G, ht0]
    have hexp1 : Real.exp (-(H s ω).real S) = 1 := by
      have h1 : G (fun _ ↦ H t ω) - G (fun _ ↦ H t ω) * Real.exp (-(H s ω).real S) = 0 := hω
      rw [hG1, one_mul] at h1; linarith
    have h0 : (H s ω).real S = 0 := by
      have hlog := congrArg Real.log hexp1
      simpa [Real.log_exp, Real.log_one] using hlog
    exact (measureReal_eq_zero_iff (measure_ne_top (H s ω) S)).mp h0
  have hrat : ∀ᵐ ω ∂Q, H t ω S = 0 → ∀ q : ℚ≥0, t ≤ (q : ℝ≥0) → H (q : ℝ≥0) ω S = 0 := by
    have hall : ∀ᵐ ω ∂Q, ∀ q : ℚ≥0, t ≤ (q : ℝ≥0) → H t ω S = 0 → H (q : ℝ≥0) ω S = 0 := by
      rw [ae_all_iff]
      intro q
      by_cases hq : t ≤ (q : ℝ≥0)
      · filter_upwards [hfixed (q : ℝ≥0) hq] with ω hω _ ht0; exact hω ht0
      · exact Eventually.of_forall fun _ h ↦ (hq h).elim
    filter_upwards [hall] with ω hω ht0 q hq
    exact hω q hq ht0
  let C : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) := {y | ContinuousOn y (Set.Ioi τ)}
  have hcont_sub : Continuous (C.domRestrict (stopAt (E := EuclideanSpace ℝ (Fin d)) τ)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_stopAt_continuousOn_Ioi τ)
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (hU.preimage hcont_sub)
  have hW_inter : W ∩ C = S ∩ C := by
    ext y
    constructor
    · rintro ⟨hyW, hyC⟩
      have hmem : (⟨y, hyC⟩ : C) ∈ Subtype.val ⁻¹' W := hyW
      rw [hW_eq] at hmem
      exact ⟨hmem, hyC⟩
    · rintro ⟨hyS, hyC⟩
      have hmem : (⟨y, hyC⟩ : C) ∈ C.domRestrict (stopAt τ) ⁻¹' U := hyS
      rw [← hW_eq] at hmem
      exact ⟨hmem, hyC⟩
  filter_upwards [hrat, hH.ae_continuousOn_Ioi_null] with ω hω_rat hω_cont ht0
  have hSW : ∀ s : ℝ≥0, t ≤ s → H s ω W = H s ω S := fun s hts ↦ by
    have hnull : H s ω Cᶜ = 0 := hω_cont s (hτt.trans hts)
    have h1 : H s ω W = H s ω (W ∩ C) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc H s ω W ≤ H s ω (W ∩ C ∪ Cᶜ) := measure_mono fun y hy ↦ by
              by_cases h : y ∈ C
              · exact Or.inl ⟨hy, h⟩
              · exact Or.inr h
        _ ≤ H s ω (W ∩ C) + H s ω Cᶜ := measure_union_le _ _
        _ = H s ω (W ∩ C) := by rw [hnull, add_zero]
    have h2 : H s ω S = H s ω (S ∩ C) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc H s ω S ≤ H s ω (S ∩ C ∪ Cᶜ) := measure_mono fun y hy ↦ by
              by_cases h : y ∈ C
              · exact Or.inl ⟨hy, h⟩
              · exact Or.inr h
        _ ≤ H s ω (S ∩ C) + H s ω Cᶜ := measure_union_le _ _
        _ = H s ω (S ∩ C) := by rw [hnull, add_zero]
    rw [h1, hW_inter, ← h2]
  have hW_all := measure_open_eq_zero_of_weak_continuousOn
    (fun s hs ↦ ((hH.measurable_and_stopped s (hτt.trans hs)).2 ω).1)
    (fun Φ hΦ hC ↦ (hH.continuousOn_integral Φ hΦ hC ω).mono (Set.Ici_subset_Ici.mpr hτt))
    hW_open (fun q hq ↦ by rw [hSW (q : ℝ≥0) hq]; exact hω_rat ht0 q hq)
  intro s hts
  rw [← hSW s hts]
  exact hW_all s hts

private lemma probReal_ancestral_eq_zero_at_time (hH : IsHistoricalSBM τ μ Q H)
    {t : ℝ≥0} (hτt : τ < t)
    {A : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A) :
    Q.real {ω | H t ω {y | stopAt τ y ∈ A} = 0} =
      Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  have : IsFiniteMeasure μ := hH.isStoppedFiniteMeasure_init.1
  let S : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) := {y | stopAt τ y ∈ A}
  have hS_meas : MeasurableSet S := measurable_stopAt τ hA
  let E_t : Set Ω := {ω | H t ω S = 0}
  have hmeas_H : Measurable (H t) := (hH.measurable_and_stopped t hτt.le).1
  have hfin_H : ∀ ω, IsFiniteMeasure (H t ω) := fun ω ↦ ((hH.measurable_and_stopped t hτt.le).2 ω).1
  have hEt_meas : MeasurableSet E_t :=
    (Measure.measurable_coe hS_meas |>.comp hmeas_H) (measurableSet_singleton 0)
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-((n : ℝ) + 1) * (H t ω).real S)
  have hF_laplace : ∀ n : ℕ, ∫ ω, F n ω ∂Q =
      Real.exp (-(((n : ℝ) + 1) / (1 + ((t : ℝ) - (τ : ℝ)) * ((n : ℝ) + 1))) * μ.real A) := by
    intro n
    let θ : ℝ := (n : ℝ) + 1
    let ϕ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ := A.indicator (fun _ ↦ θ)
    have hϕ_m : Measurable ϕ := measurable_const.indicator hA
    have hϕ_b : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ θ := fun y ↦ by
      dsimp only [ϕ]; by_cases hy : y ∈ A <;> simp [hy, show (0 : ℝ) ≤ θ by positivity]
    have hlap := hH.ancestral_laplace hϕ_m hϕ_b hτt.le
    have hlhs : ∫ ω, Real.exp (-∫ y, ϕ (stopAt τ y) ∂(H t ω)) ∂Q = ∫ ω, F n ω ∂Q := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have : IsFiniteMeasure (H t ω) := hfin_H ω
      have hind : (fun y ↦ ϕ (stopAt τ y)) = S.indicator (fun _ ↦ θ) := by
        ext y; dsimp only [ϕ, S]; by_cases hy : stopAt τ y ∈ A <;> simp [hy]
      have hint : ∫ y, ϕ (stopAt τ y) ∂(H t ω) = θ * (H t ω).real S := by
        change ∫ y, (fun z ↦ ϕ (stopAt τ z)) y ∂(H t ω) = _
        rw [hind, integral_indicator_const θ hS_meas, smul_eq_mul, mul_comm]
      dsimp only [F, θ]
      rw [hint, neg_mul]
    have hrhs : ∫ w, ϕ (stopAt τ w) / (1 + ((t : ℝ) - (τ : ℝ)) * ϕ (stopAt τ w)) ∂μ =
        (θ / (1 + ((t : ℝ) - (τ : ℝ)) * θ)) * μ.real A := by
      have hae_stop : ∀ᵐ w ∂μ, stopAt τ w = w := by
        rw [ae_iff]; simpa [not_not] using hH.isStoppedFiniteMeasure_init.2
      have hcongr : ∀ᵐ w ∂μ, ϕ (stopAt τ w) / (1 + ((t : ℝ) - (τ : ℝ)) * ϕ (stopAt τ w)) =
          A.indicator (fun _ ↦ θ / (1 + ((t : ℝ) - (τ : ℝ)) * θ)) w := by
        filter_upwards [hae_stop] with w hw
        rw [hw]; by_cases hwA : w ∈ A <;> simp [ϕ, hwA]
      rw [integral_congr_ae hcongr, integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    rw [← hlhs, hlap, hrhs]; dsimp only [θ]; ring_nf
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) Q := fun n ↦
    (Real.continuous_exp.measurable.comp (measurable_const.mul (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hS_meas).comp hmeas_H)))).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂Q, ‖F n ω‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        measureReal_nonneg)
  have hF_tendsto : ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 (E_t.indicator (fun _ ↦ (1 : ℝ)) ω)) :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [F]
      by_cases hω : ω ∈ E_t
      · have h0 : (H t ω).real S = 0 := by simp [E_t] at hω; simp [Measure.real, hω]
        simp [h0, hω]
      · have hne : H t ω S ≠ 0 := by simpa [E_t] using hω
        have : IsFiniteMeasure (H t ω) := hfin_H ω
        have hpos : 0 < (H t ω).real S := ENNReal.toReal_pos hne (measure_ne_top _ _)
        rw [Set.indicator_of_notMem hω]
        refine Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
          ((tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hpos)).congr fun n ↦ ?_)
        dsimp only [Function.comp_def]
        ring
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ ω, F n ω ∂Q) atTop (𝓝 (Q.real E_t)) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const 1) hF_bound hF_tendsto
    have h_int_one : ∫ ω, E_t.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q = Q.real E_t := by
      change ∫ ω, E_t.indicator (1 : Ω → ℝ) ω ∂Q = Q.real E_t
      exact integral_indicator_one hEt_meas
    simpa [h_int_one] using hlim
  have hRHS : Tendsto (fun n : ℕ ↦
      Real.exp (-(((n : ℝ) + 1) / (1 + ((t : ℝ) - (τ : ℝ)) * ((n : ℝ) + 1))) * μ.real A))
      atTop (𝓝 (Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))))) := by
    have hdt : (0 : ℝ) < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hτt)
    have hden : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + ((t : ℝ) - (τ : ℝ)))
        atTop (𝓝 ((t : ℝ) - (τ : ℝ))) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add tendsto_const_nhds
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (1 + ((t : ℝ) - (τ : ℝ)) * ((n : ℝ) + 1)))
        atTop (𝓝 (1 / ((t : ℝ) - (τ : ℝ)))) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / (1 + ((t : ℝ) - (τ : ℝ)) * ((n : ℝ) + 1))) =
          fun n : ℕ ↦ 1 / (1 / ((n : ℝ) + 1) + ((t : ℝ) - (τ : ℝ))) := by
        ext n
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]
      rw [heq]; exact tendsto_const_nhds.div hden hdt.ne'
    have hlim_exp := Real.continuous_exp.continuousAt.tendsto.comp
      ((hfrac.neg).mul_const (μ.real A))
    have h_eq : Real.exp (-(1 / ((t : ℝ) - (τ : ℝ))) * μ.real A) =
        Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) := by ring_nf
    rw [h_eq] at hlim_exp
    exact hlim_exp.congr' (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_def])
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ hF_laplace n) hRHS

/-- **Perkins' ancestral extinction law** for historical critical binary-branching super-Brownian
motion on $\mathbb{R}^d$ (all $d \in \mathbb{N}$): for any $\tau < t$ and any Borel set
$A \subseteq D([0, \infty), \mathbb{R}^d)$,
$$Q(\forall s \ge t,\ H_s(\{y \mid y^\tau \in A\}) = 0) = \exp(-\mu(A)/(t - \tau)).$$ -/
theorem ancestral_extinction_prob (hH : IsHistoricalSBM τ μ Q H) {t : ℝ≥0} (hτt : τ < t)
    {A : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A) :
    Q.real {ω | ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ A} = 0} =
      Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  have : IsFiniteMeasure μ := hH.isStoppedFiniteMeasure_init.1
  let E_ext : Set Ω := {ω | ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ A} = 0}
  let E_t : Set Ω := {ω | H t ω {y | stopAt τ y ∈ A} = 0}
  have hupper : Q.real E_ext ≤ Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) := by
    rw [← hH.probReal_ancestral_eq_zero_at_time hτt hA]
    exact measureReal_mono (fun ω hω ↦ hω t le_rfl)
  have hlower_open : ∀ U : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))),
      IsOpen U → A ⊆ U → Real.exp (-μ.real U / ((t : ℝ) - (τ : ℝ))) ≤ Q.real E_ext := by
    intro U hU hAU
    let E_extU : Set Ω := {ω | ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ U} = 0}
    let E_tU : Set Ω := {ω | H t ω {y | stopAt τ y ∈ U} = 0}
    have hQ_eqU : Q E_extU = Q E_tU := by
      refine le_antisymm (measure_mono (fun ω hω ↦ hω t le_rfl)) ?_
      have hdiff_null : Q (E_tU \ E_extU) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hH.ancestral_absorption_isOpen hU hτt.le] with ω hω hmem
        exact hmem.2 (hω hmem.1)
      calc Q E_tU ≤ Q (E_extU ∪ (E_tU \ E_extU)) := measure_mono fun ω hω ↦ by
            by_cases h : ω ∈ E_extU
            · exact Or.inl h
            · exact Or.inr ⟨hω, h⟩
        _ ≤ Q E_extU + Q (E_tU \ E_extU) := measure_union_le _ _
        _ = Q E_extU := by rw [hdiff_null, add_zero]
    have hsub : E_extU ⊆ E_ext := fun ω hω s hs ↦
      measure_mono_null (fun y (hy : y ∈ {z | stopAt τ z ∈ A}) ↦
        show y ∈ {z | stopAt τ z ∈ U} from hAU hy) (hω s hs)
    calc Real.exp (-μ.real U / ((t : ℝ) - (τ : ℝ)))
        = Q.real E_tU := (hH.probReal_ancestral_eq_zero_at_time hτt hU.measurableSet).symm
      _ = Q.real E_extU := congrArg ENNReal.toReal hQ_eqU.symm
      _ ≤ Q.real E_ext := measureReal_mono hsub
  have hlower : Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) ≤ Q.real E_ext := by
    let _ : MetricSpace (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :=
      TopologicalSpace.metrizableSpaceMetric _
    have hdt : (0 : ℝ) < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hτt)
    have hopen_seq : ∀ n : ℕ, ∃ U : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))),
        A ⊆ U ∧ IsOpen U ∧ μ U < μ A + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
      A.exists_isOpen_lt_add (measure_ne_top μ A)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    choose U hAU hU_open hU_lt using hopen_seq
    have hμU_lim : Tendsto (fun n : ℕ ↦ μ.real (U n)) atTop (𝓝 (μ.real A)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ μ.real A) atTop (𝓝 (μ.real A))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ measureReal_mono (hAU n)) (fun n ↦ ?_)
      have h1 : μ.real (U n) ≤ μ.real A + 1 / ((n : ℝ) + 1) := by
        have h1' : (μ (U n)).toReal ≤ (μ A + ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
            (hU_lt n).le
        rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at h1'
      simpa only [one_div] using h1
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-μ.real (U n) / ((t : ℝ) - (τ : ℝ))))
        atTop (𝓝 (Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((hμU_lim.neg).div_const _)
    exact le_of_tendsto hexp_lim
      (Eventually.of_forall fun n ↦ hlower_open (U n) (hU_open n) (hAU n))
  exact le_antisymm hupper hlower

/-- **Derived ancestral absorption for general Borel sets**: for any Borel set $A \subseteq
D(\mathbb{R}_+, \mathbb{R}^d)$ and $t > \tau$, zero $\tau$-ancestral mass in $A$ at time $t$
persists for all $s \ge t$ almost surely. -/
theorem ancestral_absorption (hH : IsHistoricalSBM τ μ Q H) {t : ℝ≥0} (hτt : τ < t)
    {A : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂Q, H t ω {y | stopAt τ y ∈ A} = 0 →
      ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ A} = 0 := by
  have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
  have : IsFiniteMeasure μ := hH.isStoppedFiniteMeasure_init.1
  let S : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) := {y | stopAt τ y ∈ A}
  let E_ext : Set Ω := {ω | ∀ s : ℝ≥0, t ≤ s → H s ω S = 0}
  let E_t : Set Ω := {ω | H t ω S = 0}
  have hmeas_H : Measurable (H t) := (hH.measurable_and_stopped t hτt.le).1
  have hdiff0 : Q (E_t \ E_ext) = 0 := by
    let _ : MetricSpace (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :=
      TopologicalSpace.metrizableSpaceMetric _
    have hopen_seq : ∀ n : ℕ, ∃ U : Set (SkorokhodSpace (EuclideanSpace ℝ (Fin d))),
        A ⊆ U ∧ IsOpen U ∧ μ U < μ A + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
      A.exists_isOpen_lt_add (measure_ne_top μ A)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    choose U hAU hU_open hU_lt using hopen_seq
    have hle_n : ∀ n : ℕ, Q.real (E_t \ E_ext) ≤
        Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) -
          Real.exp (-μ.real (U n) / ((t : ℝ) - (τ : ℝ))) := fun n ↦ by
      let E_tU : Set Ω := {ω | H t ω {y | stopAt τ y ∈ U n} = 0}
      let E_extU : Set Ω := {ω | ∀ s : ℝ≥0, t ≤ s → H s ω {y | stopAt τ y ∈ U n} = 0}
      have hEtU_meas : MeasurableSet E_tU :=
        ((Measure.measurable_coe (measurable_stopAt τ (hU_open n).measurableSet)).comp hmeas_H)
          (measurableSet_singleton 0)
      have hsub_t : E_tU ⊆ E_t := fun ω hω ↦
        measure_mono_null (fun y (hy : y ∈ S) ↦
          show y ∈ {z | stopAt τ z ∈ U n} from hAU n hy) hω
      have hsub_ext : E_extU ⊆ E_ext := fun ω hω s hs ↦
        measure_mono_null (fun y (hy : y ∈ S) ↦
          show y ∈ {z | stopAt τ z ∈ U n} from hAU n hy) (hω s hs)
      have hnullU : Q (E_tU \ E_extU) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hH.ancestral_absorption_isOpen (hU_open n) hτt.le] with ω hω hmem
        exact hmem.2 (hω hmem.1)
      have hcov : E_t \ E_ext ⊆ (E_t \ E_tU) ∪ (E_tU \ E_extU) := fun ω ⟨h1, h2⟩ ↦ by
        by_cases hU : ω ∈ E_tU
        · exact Or.inr ⟨hU, fun h ↦ h2 (hsub_ext h)⟩
        · exact Or.inl ⟨h1, hU⟩
      have hQle : Q (E_t \ E_ext) ≤ Q (E_t \ E_tU) :=
        calc Q (E_t \ E_ext) ≤ Q ((E_t \ E_tU) ∪ (E_tU \ E_extU)) := measure_mono hcov
          _ ≤ Q (E_t \ E_tU) + Q (E_tU \ E_extU) := measure_union_le _ _
          _ = Q (E_t \ E_tU) := by rw [hnullU, add_zero]
      have hreal_le : Q.real (E_t \ E_ext) ≤ Q.real (E_t \ E_tU) :=
        ENNReal.toReal_mono (measure_ne_top _ _) hQle
      rw [measureReal_sdiff hsub_t hEtU_meas (measure_ne_top Q E_t),
        hH.probReal_ancestral_eq_zero_at_time hτt hA,
        hH.probReal_ancestral_eq_zero_at_time hτt (hU_open n).measurableSet] at hreal_le
      exact hreal_le
    have hμU_lim : Tendsto (fun n : ℕ ↦ μ.real (U n)) atTop (𝓝 (μ.real A)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ μ.real A) atTop (𝓝 (μ.real A))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ measureReal_mono (hAU n)) (fun n ↦ ?_)
      have h1 : μ.real (U n) ≤ μ.real A + 1 / ((n : ℝ) + 1) := by
        have h1' : (μ (U n)).toReal ≤ (μ A + ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
            (hU_lt n).le
        rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at h1'
      simpa only [one_div] using h1
    have hlim0 : Tendsto (fun n : ℕ ↦ Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) -
        Real.exp (-μ.real (U n) / ((t : ℝ) - (τ : ℝ)))) atTop (𝓝 0) := by
      have hlim_sub : Tendsto (fun n : ℕ ↦ Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) -
          Real.exp (-μ.real (U n) / ((t : ℝ) - (τ : ℝ)))) atTop
          (𝓝 (Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))) -
            Real.exp (-μ.real A / ((t : ℝ) - (τ : ℝ))))) :=
        tendsto_const_nhds.sub
          (Real.continuous_exp.continuousAt.tendsto.comp ((hμU_lim.neg).div_const _))
      rwa [sub_self] at hlim_sub
    have hreal0 : Q.real (E_t \ E_ext) = 0 :=
      le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hle_n)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top Q _)).mp hreal0
  rw [measure_eq_zero_iff_ae_notMem] at hdiff0
  filter_upwards [hdiff0] with ω hω ht0
  by_contra hnot
  exact hω ⟨ht0, hnot⟩

/-- **Spatial terminal projection theorem**: if $H$ is a historical critical super-Brownian motion
started at time $0$ from $m \circ \mathrm{const}^{-1}$ ($m$ finite on $\mathbb{R}^d$), then its
spatial terminal projection $X_t := H_t \circ \pi_t^{-1}$ satisfies
`ProbabilityTheory.IsCriticalSBM m Q X`. -/
theorem isCriticalSBM_terminal {m : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure m]
    (hH : IsHistoricalSBM 0 (m.map SkorokhodSpace.const) Q H) :
    IsCriticalSBM m Q (terminalProjection H) where
  isProbabilityMeasure_P := hH.isProbabilityMeasure_Q
  measurable_X t _ :=
    (Measure.measurable_map _ (SkorokhodSpace.measurable_eval_of_separable (Real.toNNReal t))).comp
      (hH.measurable_and_stopped (Real.toNNReal t) (zero_le : (0 : ℝ≥0) ≤ _)).1
  ae_init := by
    filter_upwards [hH.ae_init] with ω hω
    simp only [terminalProjection, Real.toNNReal_zero, hω]
    rw [Measure.map_map (SkorokhodSpace.measurable_eval_of_separable 0) measurable_const_path]
    simp [Function.comp_def]
  laplace_functional M ϕ hϕ_m hϕ_b t ht := by
    have : IsProbabilityMeasure Q := hH.isProbabilityMeasure_Q
    have ht_coe : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
    have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ (hϕ_b x).1
    have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ (hϕ_b x).2
    have hV := isHistoricalMildLogLaplaceSolOn_terminal (τ₀ := 0) (t := Real.toNNReal t) hϕ_m hϕ_b
    have hlap := hH.logLaplace (zero_le : (0 : ℝ≥0) ≤ Real.toNNReal t)
      (hϕ_m.comp (SkorokhodSpace.measurable_eval_of_separable (Real.toNNReal t)))
      (fun y ↦ hϕ_b (y (Real.toNNReal t))) hV
    have hmeas_H : Measurable (H (Real.toNNReal t)) :=
      (hH.measurable_and_stopped (Real.toNNReal t) (zero_le : (0 : ℝ≥0) ≤ _)).1
    have hfin_H : ∀ ω, IsFiniteMeasure (H (Real.toNNReal t) ω) :=
      fun ω ↦ ((hH.measurable_and_stopped (Real.toNNReal t) (zero_le : (0 : ℝ≥0) ≤ _)).2 ω).1
    have hsol := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_le
    have hlog_m : Measurable (logLaplaceSol ϕ t) :=
      hsol.1.comp (measurable_const.prodMk measurable_id)
    have hlog_nn : ∀ x, 0 ≤ logLaplaceSol ϕ t x :=
      fun x ↦ logLaplaceSol_nonneg hϕ_m hϕ_nn hϕ_le ht x
    have hlog_int : Integrable (logLaplaceSol ϕ t) m :=
      Integrable.of_bound hlog_m.aestronglyMeasurable (max M 0) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hlog_nn x)]
        exact (logLaplaceSol_le hϕ_m hϕ_nn hϕ_le ht x).trans (le_max_left M 0))
    have hrhs_m : ∫ z, logLaplaceSol ϕ (((Real.toNNReal t : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)) (z 0)
        ∂(m.map SkorokhodSpace.const) = ∫ x, logLaplaceSol ϕ t x ∂m := by
      simp only [ht_coe, NNReal.coe_zero, sub_zero]
      change ∫ z, (logLaplaceSol ϕ t ∘ fun w : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦ w 0) z
          ∂(m.map SkorokhodSpace.const) = ∫ x, logLaplaceSol ϕ t x ∂m
      rw [integral_map measurable_const_path.aemeasurable
        (hlog_m.comp (SkorokhodSpace.measurable_eval_of_separable 0)).aestronglyMeasurable]
      simp
    rw [hrhs_m] at hlap
    have hexpNeg_ofReal : ∀ r : ℝ, 0 ≤ r →
        (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := fun r hr ↦ by
      let y : ℝ≥0 := ⟨r, hr⟩
      have hcoe : ENNReal.ofReal r = (y : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr
      rw [hcoe, ENNReal.expNeg_coe]
      rfl
    rw [Measure.laplaceFunctional_def]
    have hlhs_l :
        (∫⁻ ω, ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (ϕ x) ∂terminalProjection H t ω) ∂Q) =
          ENNReal.ofReal
            (∫ ω, Real.exp (-∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω)) ∂Q) := by
      have hpt : ∀ ω,
          (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (ϕ x) ∂terminalProjection H t ω) : ℝ≥0∞) =
            ENNReal.ofReal
              (Real.exp (-∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω))) := fun ω ↦ by
        have : IsFiniteMeasure (H (Real.toNNReal t) ω) := hfin_H ω
        have hm_ev := SkorokhodSpace.measurable_eval_of_separable (E := EuclideanSpace ℝ (Fin d))
          (Real.toNNReal t)
        have hint_y : Integrable (fun y ↦ ϕ (y (Real.toNNReal t))) (H (Real.toNNReal t) ω) :=
          Integrable.of_bound (hϕ_m.comp hm_ev).aestronglyMeasurable (max M 0)
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hϕ_nn _)]
              exact (hϕ_le _).trans (le_max_left M 0))
        rw [terminalProjection]
        have hlin : ∫⁻ x, ENNReal.ofReal (ϕ x)
              ∂(H (Real.toNNReal t) ω).map (fun y ↦ y (Real.toNNReal t)) =
            ∫⁻ y, ENNReal.ofReal (ϕ (y (Real.toNNReal t))) ∂(H (Real.toNNReal t) ω) :=
          lintegral_map (ENNReal.measurable_ofReal.comp hϕ_m) hm_ev
        rw [hlin,
          ← ofReal_integral_eq_lintegral_ofReal hint_y (Eventually.of_forall fun _ ↦ hϕ_nn _),
          hexpNeg_ofReal _ (integral_nonneg fun _ ↦ hϕ_nn _)]
      simp_rw [hpt]
      have hint_Q : Integrable
          (fun ω ↦ Real.exp (-∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω))) Q := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
        · have hm_lin : Measurable (fun ω ↦
              ∫⁻ y, ENNReal.ofReal (ϕ (y (Real.toNNReal t))) ∂(H (Real.toNNReal t) ω)) :=
            (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hϕ_m.comp
              (SkorokhodSpace.measurable_eval_of_separable (Real.toNNReal t))))).comp hmeas_H
          have hm_int :
              (fun ω ↦ ∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω)) =
              fun ω ↦ (∫⁻ y, ENNReal.ofReal (ϕ (y (Real.toNNReal t)))
                ∂(H (Real.toNNReal t) ω)).toReal := by
            ext ω
            have : IsFiniteMeasure (H (Real.toNNReal t) ω) := hfin_H ω
            have hm_ev :=
              SkorokhodSpace.measurable_eval_of_separable (E := EuclideanSpace ℝ (Fin d))
                (Real.toNNReal t)
            have hint_y : Integrable (fun y ↦ ϕ (y (Real.toNNReal t))) (H (Real.toNNReal t) ω) :=
              Integrable.of_bound (hϕ_m.comp hm_ev).aestronglyMeasurable
                (max M 0) (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hϕ_nn _)]
                  exact (hϕ_le _).trans (le_max_left M 0))
            rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hϕ_nn _)
              hint_y.aestronglyMeasurable]
          have hfn_eq :
              (fun ω ↦ Real.exp (-∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω))) =
              fun ω ↦ Real.exp (-(∫⁻ y, ENNReal.ofReal (ϕ (y (Real.toNNReal t)))
                ∂(H (Real.toNNReal t) ω)).toReal) := by
            ext ω; rw [congrFun hm_int ω]
          rw [hfn_eq]
          exact (Real.continuous_exp.measurable.comp
            (measurable_neg.comp (ENNReal.measurable_toReal.comp hm_lin))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hϕ_nn _))
      exact (ofReal_integral_eq_lintegral_ofReal hint_Q
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    change (∫⁻ ω, ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (ϕ x) ∂terminalProjection H t ω) ∂Q) = _
    have hlap' : ∫ ω, Real.exp (-∫ y, ϕ (y (Real.toNNReal t)) ∂(H (Real.toNNReal t) ω)) ∂Q =
        Real.exp (-∫ x, logLaplaceSol ϕ t x ∂m) := hlap
    rw [hlhs_l, hlap',
      ← ofReal_integral_eq_lintegral_ofReal hlog_int (Eventually.of_forall hlog_nn),
      hexpNeg_ofReal _ (integral_nonneg hlog_nn)]

/-- **Derived Wiener first-moment formula** for terminal positions at $t \ge 0$:
$$\int_\Omega (H_t \circ \pi_t^{-1})(A)\,dQ = \int_{\mathbb{R}^d} (P_t \mathbf{1}_A)(x)\,dm(x).$$ -/
theorem firstMoment_terminal {m : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure m]
    (hH : IsHistoricalSBM 0 (m.map SkorokhodSpace.const) Q H)
    {t : ℝ≥0} {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ ω, (H t ω).map (fun y ↦ y t) A ∂Q =
      ENNReal.ofReal (∫ x, sbmHeatSemigroup (t : ℝ) (A.indicator 1) x ∂m) := by
  have hX := hH.isCriticalSBM_terminal
  have h1 := hX.lintegral_measure_set_eq hA (NNReal.coe_nonneg t)
  simpa [terminalProjection] using h1

/-- **Derived terminal singleton vanishing**: for $d \ge 1$ and $t > 0$, a historical critical
super-Brownian motion on $\mathbb{R}^d$ started from $m \circ \mathrm{const}^{-1}$ assigns zero
mass to any terminal singleton $\{x\}$ almost surely. -/
theorem ae_terminal_singleton_eq_zero (hd : 1 ≤ d)
    {m : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure m]
    (hH : IsHistoricalSBM 0 (m.map SkorokhodSpace.const) Q H)
    {t : ℝ≥0} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q, H t ω {y | y t = x} = 0 := by
  have hfm := hH.firstMoment_terminal (t := t) (measurableSet_singleton x)
  have hvol_zero : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 := by
    have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa using Nat.pos_of_ne_zero (by omega)
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.finrank_pos_iff.mp hpos
    have : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      Measure.IsAddHaarMeasure.nullSingletonClass volume
    exact measure_singleton x
  have hP0 : ∀ z : EuclideanSpace ℝ (Fin d),
      sbmHeatSemigroup (t : ℝ) (({x} : Set (EuclideanSpace ℝ (Fin d))).indicator 1) z = 0 :=
    fun z ↦ by
      rw [sbmHeatSemigroup_of_pos (NNReal.coe_pos.mpr ht)]
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), y ∉ ({x} : Set _) := by
        rw [ae_iff]; simpa using hvol_zero
      filter_upwards [hae] with y hy
      simp [Set.indicator_of_notMem hy]
  simp only [hP0, integral_zero, ENNReal.ofReal_zero] at hfm
  have hmeas_ev := SkorokhodSpace.measurable_eval_of_separable (E := EuclideanSpace ℝ (Fin d)) t
  have hmeas_set : Measurable (fun ω ↦ (H t ω).map (fun y ↦ y t) {x}) :=
    ((Measure.measurable_coe (measurableSet_singleton x)).comp
      (Measure.measurable_map _ hmeas_ev)).comp (hH.measurable_and_stopped t ht.le).1
  have hae0 := (lintegral_eq_zero_iff hmeas_set).mp hfm
  filter_upwards [hae0] with ω hω
  have hpre : (H t ω).map (fun y ↦ y t) {x} = H t ω {y | y t = x} := by
    rw [Measure.map_apply hmeas_ev (measurableSet_singleton x)]; rfl
  exact hpre ▸ hω

end IsHistoricalSBM

end HistoricalSBM

/-! ### 3. Base-Case Existence and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Base-case existence witness: for $\mu = 0$ and any $\tau \ge 0$, $d \in \mathbb{N}$, the
identically zero process $H \equiv 0$ over `Bool` equipped with the uniform probability measure
satisfies `IsHistoricalSBM` and Perkins' modulus of continuity with constant $\Delta \equiv 2$. -/
theorem exists_isHistoricalSBM_zero (τ : ℝ≥0) (d : ℕ) :
    ∃ (Q : Measure Bool),
      IsHistoricalSBM (d := d) τ (0 : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d))))
        Q (fun _ _ ↦ 0) ∧
      (∀ c : ℝ, ∀ ω : Bool,
        (0 : Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d)))).support ⊆
          historicalModulusSet c ((fun _ : Bool ↦ (2 : ℝ)) ω)) ∧
      ∀ r : ℝ, r ≤ 1 → Q {ω : Bool | ((fun _ : Bool ↦ (2 : ℝ)) ω) ≤ r} = 0 := by
  let Q : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), one_div, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact
      { isProbabilityMeasure_Q := hQ_prob
        isStoppedFiniteMeasure_init := isStoppedFiniteMeasure_zero τ
        measurable_and_stopped :=
          fun s _ ↦ ⟨measurable_const, fun _ ↦ isStoppedFiniteMeasure_zero s⟩
        ae_init := Eventually.of_forall fun _ ↦ rfl
        continuousOn_integral := fun _ _ _ _ ↦ by
          simp only [integral_zero_measure]; exact continuousOn_const
        markov_logLaplace := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
          simp only [integral_zero_measure, neg_zero, Real.exp_zero, mul_one] }
  · intro c ω; rw [Measure.support_zero]; exact Set.empty_subset _
  · intro r hr
    have hset : {ω : Bool | ((fun _ : Bool ↦ (2 : ℝ)) ω) ≤ r} = ∅ := by
      ext ω; simp [not_le.mpr (by linarith : r < 2)]
    rw [hset, measure_empty]

/-- Sharpness witness: whenever $c < 0$ and $\delta > 0$, `historicalModulusSet c δ` is empty. -/
theorem historicalModulusSet_eq_empty_of_neg {c δ : ℝ} (hc : c < 0) (hδ : 0 < δ) :
    historicalModulusSet (E := ℝ) c δ = ∅ := by
  ext y
  simp only [mem_historicalModulusSet_iff, mem_empty_iff_false, iff_false, not_and, not_forall,
    not_le]
  intro _
  let r : ℝ≥0 := 1
  let s : ℝ≥0 := 1 + Real.toNNReal (min (δ / 2) 1)
  have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
  have hs_coe : (s : ℝ) = 1 + min (δ / 2) 1 := by
    dsimp only [s]; rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hmin_pos.le]
  have hdiff_ne : (r : ℝ) - (s : ℝ) ≠ 0 := by rw [hs_coe]; simp only [r, NNReal.coe_one]; linarith
  have hdiff_le : |(r : ℝ) - (s : ℝ)| ≤ δ := by
    rw [hs_coe]; simp only [r, NNReal.coe_one]
    rw [show (1 : ℝ) - (1 + min (δ / 2) 1) = -min (δ / 2) 1 by ring, abs_neg, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans (half_le_self hδ.le)
  refine ⟨r, s, by simp [r], by rw [hs_coe]; linarith, hdiff_le, ?_⟩
  exact (mul_neg_of_neg_of_pos hc (perkinsModulus_pos hdiff_ne)).trans_le dist_nonneg

/-- Sharpness witness for the `IsStoppedFiniteMeasure` hypothesis in Perkins' ancestral extinction
law: the Dirac mass at $t \mapsto t$ is a finite Borel measure on `SkorokhodSpace ℝ` failing
`IsStoppedFiniteMeasure 0`, and for $A = \{\mathrm{const}(0)\}$ we have
$\int \mathbf{1}_A(w^0)\,d\mu = 1 \neq 0 = \mu(A)$. -/
theorem exists_not_isStoppedFiniteMeasure_ancestral_ne :
    ∃ (μ : Measure (SkorokhodSpace ℝ)) (A : Set (SkorokhodSpace ℝ)),
      IsFiniteMeasure μ ∧ ¬ IsStoppedFiniteMeasure 0 μ ∧ MeasurableSet A ∧
        ∫ w, A.indicator (fun _ ↦ (1 : ℝ)) (stopAt 0 w) ∂μ ≠ μ.real A := by
  let idPath : SkorokhodSpace ℝ :=
    SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩
  let μ : Measure (SkorokhodSpace ℝ) := Measure.dirac idPath
  let A : Set (SkorokhodSpace ℝ) := {SkorokhodSpace.const 0}
  have hid_stop : stopAt 0 idPath = SkorokhodSpace.const 0 := by ext t; simp [idPath]
  have hid_ne : stopAt 0 idPath ≠ idPath := fun h ↦ by
    have h1 := DFunLike.congr_fun h 1; simp [idPath] at h1
  have hnot_stopped : ¬ IsStoppedFiniteMeasure 0 μ := fun h ↦ by
    have h0 := h.2
    have hmeas_open : MeasurableSet {y : SkorokhodSpace ℝ | stopAt 0 y ≠ y} :=
      (isClosed_stoppedPathSlice 0).isOpen_compl.measurableSet
    change Measure.dirac idPath {y : SkorokhodSpace ℝ | stopAt 0 y ≠ y} = 0 at h0
    rw [Measure.dirac_apply' _ hmeas_open] at h0
    have hmem : idPath ∈ {y : SkorokhodSpace ℝ | stopAt 0 y ≠ y} := hid_ne
    rw [Set.indicator_of_mem hmem] at h0
    exact one_ne_zero h0
  have hA_meas : MeasurableSet A := by
    have h0 : A = (fun y : SkorokhodSpace ℝ ↦ y 1) ⁻¹' {0} ∩ stoppedPathSlice ℝ 0 := by
      ext y
      simp only [A, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage,
        mem_stoppedPathSlice_iff]
      constructor
      · rintro rfl; exact ⟨rfl, const_stopAt 0 0⟩
      · rintro ⟨hy1, hy_stop⟩
        have hy0 : y 0 = 0 := by simpa using (DFunLike.congr_fun hy_stop 1).trans hy1
        ext t; simpa [hy0] using (DFunLike.congr_fun hy_stop t).symm
    rw [h0]
    exact (SkorokhodSpace.measurable_eval_of_separable 1 (measurableSet_singleton 0)).inter
      (isClosed_stoppedPathSlice 0).measurableSet
  have hμA : μ.real A = 0 := by
    have hnot : idPath ∉ A := fun h ↦ hid_ne (hid_stop.trans (Set.mem_singleton_iff.mp h).symm)
    rw [Measure.real, Measure.dirac_apply' _ hA_meas]; simp [hnot]
  have hint : ∫ w, A.indicator (fun _ ↦ (1 : ℝ)) (stopAt 0 w) ∂μ = 1 := by
    have hm : StronglyMeasurable
        (fun w : SkorokhodSpace ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (stopAt 0 w)) :=
      ((measurable_const.indicator hA_meas).comp (measurable_stopAt 0)).stronglyMeasurable
    rw [integral_dirac' _ _ hm]; simp [A, hid_stop]
  refine ⟨μ, A, inferInstance, hnot_stopped, hA_meas, ?_⟩
  rw [hint, hμA]; exact one_ne_zero

/-- Sharpness witness for capping $\log(1/|u|)$ at $1$ in `perkinsModulus`: if a path
$y \in D([0, \infty), \mathbb{R})$ satisfies the uncapped modulus bound
$|y_r - y_s| \le c \sqrt{|(r - s)\log|r - s||}$ up to lag $\Delta \ge 1$, then $y(s + 1) = y(s)$
for every $s > 0$. -/
theorem eq_add_one_of_uncapped_log_modulus {y : SkorokhodSpace ℝ} {c Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hy : ∀ r s : ℝ≥0, 0 < (r : ℝ) → 0 < (s : ℝ) → |(r : ℝ) - (s : ℝ)| ≤ Δ →
      |y r - y s| ≤ c * Real.sqrt (|((r : ℝ) - (s : ℝ)) * Real.log (|(r : ℝ) - (s : ℝ)|)|))
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    y (s + 1) = y s := by
  have hr : 0 < ((s + 1 : ℝ≥0) : ℝ) := by positivity
  have hdiff : |((s + 1 : ℝ≥0) : ℝ) - (s : ℝ)| = 1 := by
    rw [NNReal.coe_add, NNReal.coe_one, add_sub_cancel_left, abs_one]
  have hbound := hy (s + 1) s hr hs (hdiff.le.trans hΔ)
  rw [hdiff, Real.log_one, mul_zero, abs_zero, Real.sqrt_zero, mul_zero] at hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-- Consequence of `eq_add_one_of_uncapped_log_modulus`: any continuous stopped path
$y \in D_t(\mathbb{R}_+, \mathbb{R})$ with $t \le 1$ and $y(0) = 0$ satisfying the uncapped
modulus bound at lag $\Delta \ge 1$ must vanish at time $t$. -/
theorem apply_eq_zero_of_uncapped_log_modulus {y : SkorokhodSpace ℝ} {c Δ : ℝ} {t : ℝ≥0}
    (hΔ : 1 ≤ Δ)
    (hy : ∀ r s : ℝ≥0, 0 < (r : ℝ) → 0 < (s : ℝ) → |(r : ℝ) - (s : ℝ)| ≤ Δ →
      |y r - y s| ≤ c * Real.sqrt (|((r : ℝ) - (s : ℝ)) * Real.log (|(r : ℝ) - (s : ℝ)|)|))
    (hy_slice : y ∈ stoppedPathSlice ℝ t) (ht1 : (t : ℝ) ≤ 1)
    (hy_cont : Continuous (fun s : ℝ≥0 ↦ y s)) (hy0 : y 0 = 0) :
    y t = 0 := by
  have hconst : ∀ s : ℝ≥0, 0 < (s : ℝ) → y s = y t := fun s hs ↦ by
    have hstep := eq_add_one_of_uncapped_log_modulus hΔ hy hs
    have hstop : y (s + 1) = y t := by
      have ht_le : t ≤ s + 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
        linarith [NNReal.coe_nonneg s, ht1]
      have hy_eq : stopAt t y = y := (mem_stoppedPathSlice_iff t y).mp hy_slice
      simpa [stopAt_apply, min_eq_right ht_le] using (DFunLike.congr_fun hy_eq (s + 1)).symm
    exact hstep.symm.trans hstop
  have hseq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ y (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (y 0)) :=
    (hy_cont.continuousAt (x := 0)).tendsto.comp hseq
  have hval : (fun n : ℕ ↦ y (1 / ((n : ℝ≥0) + 1))) = fun _ ↦ y t := by
    ext n; exact hconst _ (by positivity)
  rw [hval, hy0] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end Witnesses

end PaperLib.ProbabilityTheory
