/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.BowenPotential.Witnesses
import TauCeti.Dynamics.Flow.Basic

/-!
# Flow Gibbs Measures, Topological Pressure Identification, and Livšic–Gibbs Rigidity

This module develops quantitative two-sided flow Gibbs Bowen-ball bounds, flow Gibbs measures,
separated and spanning partition sum bounds, uniqueness and topological pressure identification for
flow Gibbs measures, stability under bounded flow cohomology, Livšic–Gibbs periodic-orbit and
dense-forward-orbit coboundary rigidity, and `[Nontrivial]` Haar vs. Dirac witnesses on
`UnitAddCircle`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.HasFlowGibbsBoundsOn`: quantitative two-sided flow Gibbs Bowen-ball bounds on
  a subset $\Lambda \subseteq X$ for potential $\varphi$ and pressure parameter $P$ at scale
  $\varepsilon > 0$ with constants $0 < c_1 \le c_2$.
* `PaperLib.Dynamics.IsFlowGibbsMeasureOn`: invariant probability measure on $X$ supported on
  $\Lambda$ satisfying quantitative two-sided flow Gibbs bounds on every small scale
  $\varepsilon \in (0, \varepsilon_0)$.

## Main results

* `PaperLib.Dynamics.flowFinitePartitionSum_le_of_hasFlowGibbsBoundsOn`,
  `PaperLib.Dynamics.flowPartitionSup_le_of_hasFlowGibbsBoundsOn`,
  `PaperLib.Dynamics.le_flowFinitePartitionSum_of_hasFlowGibbsBoundsOn`: separated upper bounds and
  spanning lower bounds on finite partition sums under quantitative Gibbs bounds.
* `PaperLib.Dynamics.HasFlowGibbsBoundsOn.pressure_eq`,
  `PaperLib.Dynamics.IsFlowGibbsMeasureOn.pressure_unique`,
  `PaperLib.Dynamics.IsFlowGibbsMeasureOn.of_isFlowCohomologousOn`,
  `PaperLib.Dynamics.isFlowGibbsMeasureOn_iff_of_isFlowCohomologousOn`,
  `PaperLib.Dynamics.flowPressureAt_eq_of_hasFlowGibbsBoundsOn`,
  `PaperLib.Dynamics.IsFlowGibbsMeasureOn.flowTopologicalPressure_eq`: uniqueness of pressure,
  bounded-cohomology invariance, and identification with `Dynamics.flowTopologicalPressure`.
* `PaperLib.Dynamics.exists_abs_birkhoff_diff_le_of_common_gibbs`,
  `PaperLib.Dynamics.birkhoff_diff_eq_period_mul_of_common_gibbs`,
  `PaperLib.Dynamics.coboundary_on_invariant_of_dense_forwardOrbit`,
  `PaperLib.Dynamics.isFlowCohomologousOn_of_dense_forwardOrbit`: Livšic–Gibbs periodic-orbit and
  dense-forward-orbit coboundary rigidity.
* `PaperLib.Dynamics.hasFlowGibbsBoundsOn_unitCircleRotFlow_volume`,
  `PaperLib.Dynamics.isFlowGibbsMeasureOn_unitCircleRotFlow_volume`,
  `PaperLib.Dynamics.exists_nontrivial_isFlowGibbsMeasureOn`,
  `PaperLib.Dynamics.not_hasFlowGibbsBoundsOn_unitCircleRotFlow_dirac`,
  `PaperLib.Dynamics.not_isFlowGibbsMeasureOn_unitCircleRotFlow_dirac`,
  `PaperLib.Dynamics.exists_nontrivial_not_isFlowGibbsMeasureOn`: `[Nontrivial]` positive and
  negative witnesses on `UnitAddCircle`.

## References

* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, Lecture Notes in
  Mathematics **470**, Springer-Verlag, Berlin, 1975, `doi:10.1007/bfb0081279`.
* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. **29** (1975),
  no. 3, 181–202, `doi:10.1007/bf01389848`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, Cambridge,
  1995, `doi:10.1017/cbo9780511809187`.

## Tags

gibbs measure, bowen ball, topological pressure, flow cohomology, livsic rigidity
-/

public section

open MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

section FlowGibbsMeasures

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Quantitative two-sided flow Gibbs Bowen-ball bounds (`HasFlowGibbsBoundsOn`) on
$\Lambda \subseteq X$ for potential $\varphi$ and pressure parameter $P$ at scale $\varepsilon > 0$
with constants $0 < c_1 \le c_2$: for all $T \ge 0$ and $v \in \Lambda$,
$c_1 e^{\varphi^T(v) - T P} \le \mu_{\mathbb{R}}(B_T(v, \varepsilon)) \le
c_2 e^{\varphi^T(v) - T P}$. -/
@[expose]
def HasFlowGibbsBoundsOn (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (P ε c₁ c₂ : ℝ)
    (μ : Measure X) : Prop :=
  0 < ε ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ,
    c₁ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) ≤ μ.real (flowBowenBall g T v ε) ∧
      μ.real (flowBowenBall g T v ε) ≤ c₂ * Real.exp (flowBirkhoffIntegral g φ T v - T * P)

/-- Definitional equality for `PaperLib.Dynamics.HasFlowGibbsBoundsOn`. -/
lemma hasFlowGibbsBoundsOn_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (P ε c₁ c₂ : ℝ)
    (μ : Measure X) :
    HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ =
      (0 < ε ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ,
        c₁ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) ≤ μ.real (flowBowenBall g T v ε) ∧
          μ.real (flowBowenBall g T v ε) ≤
            c₂ * Real.exp (flowBirkhoffIntegral g φ T v - T * P)) := rfl

/-- Characterization of `PaperLib.Dynamics.HasFlowGibbsBoundsOn`. -/
lemma hasFlowGibbsBoundsOn_iff {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} :
    HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ ↔
      0 < ε ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ,
        c₁ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) ≤ μ.real (flowBowenBall g T v ε) ∧
          μ.real (flowBowenBall g T v ε) ≤
            c₂ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) := Iff.rfl

/-- The Bowen-ball scale $\varepsilon$ in `HasFlowGibbsBoundsOn` is strictly positive. -/
lemma HasFlowGibbsBoundsOn.scale_pos {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ) : 0 < ε := h.1

/-- The lower Gibbs constant $c_1$ in `HasFlowGibbsBoundsOn` is strictly positive. -/
lemma HasFlowGibbsBoundsOn.lowerConst_pos {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ) : 0 < c₁ := h.2.1

/-- In `HasFlowGibbsBoundsOn`, the lower constant $c_1$ is at most the upper constant $c_2$. -/
lemma HasFlowGibbsBoundsOn.lowerConst_le_upperConst {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P ε c₁ c₂ : ℝ} {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ) :
    c₁ ≤ c₂ := h.2.2.1

/-- The upper Gibbs constant $c_2$ in `HasFlowGibbsBoundsOn` is strictly positive. -/
lemma HasFlowGibbsBoundsOn.upperConst_pos {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ) : 0 < c₂ :=
  h.lowerConst_pos.trans_le h.lowerConst_le_upperConst

/-- Lower Bowen-ball bound extracted from `HasFlowGibbsBoundsOn`. -/
lemma HasFlowGibbsBoundsOn.lower_bound {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ)
    {T : ℝ} (hT : 0 ≤ T) {v : X} (hv : v ∈ Λ) :
    c₁ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) ≤ μ.real (flowBowenBall g T v ε) :=
  (h.2.2.2 T hT v hv).1

/-- Upper Bowen-ball bound extracted from `HasFlowGibbsBoundsOn`. -/
lemma HasFlowGibbsBoundsOn.upper_bound {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ}
    {μ : Measure X} (h : HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ)
    {T : ℝ} (hT : 0 ≤ T) {v : X} (hv : v ∈ Λ) :
    μ.real (flowBowenBall g T v ε) ≤ c₂ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) :=
  (h.2.2.2 T hT v hv).2

/-- A measure $\mu$ on $X$ is a flow Gibbs measure on $\Lambda \subseteq X$ for potential $\varphi$
and pressure parameter $P$ (`IsFlowGibbsMeasureOn`) if $\mu$ is a probability measure preserved by
$g^t$ for every $t \in \mathbb{R}$, $\mu(X \setminus \Lambda) = 0$, and there exists
$\varepsilon_0 > 0$ such that `PaperLib.Dynamics.HasFlowGibbsBoundsOn` holds at every scale
$\varepsilon \in (0, \varepsilon_0)$. -/
@[expose]
def IsFlowGibbsMeasureOn (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (P : ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧ μ Λᶜ = 0 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ c₁ c₂ : ℝ, HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ

/-- Definitional equality for `PaperLib.Dynamics.IsFlowGibbsMeasureOn`. -/
lemma isFlowGibbsMeasureOn_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (P : ℝ)
    (μ : Measure X) :
    IsFlowGibbsMeasureOn g Λ φ P μ =
      (IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧ μ Λᶜ = 0 ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ c₁ c₂ : ℝ,
          HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ) := rfl

/-- Characterization of `PaperLib.Dynamics.IsFlowGibbsMeasureOn`. -/
lemma isFlowGibbsMeasureOn_iff {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ} {P : ℝ} {μ : Measure X} :
    IsFlowGibbsMeasureOn g Λ φ P μ ↔
      IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧ μ Λᶜ = 0 ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ c₁ c₂ : ℝ,
          HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ := Iff.rfl

/-- Every flow Gibbs measure is a probability measure. -/
lemma IsFlowGibbsMeasureOn.isProbabilityMeasure {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P : ℝ} {μ : Measure X} (h : IsFlowGibbsMeasureOn g Λ φ P μ) :
    IsProbabilityMeasure μ := h.1

/-- Every flow Gibbs measure is preserved by the time-$t$ map $g^t$. -/
lemma IsFlowGibbsMeasureOn.measurePreserving {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P : ℝ} {μ : Measure X} (h : IsFlowGibbsMeasureOn g Λ φ P μ) (t : ℝ) :
    MeasurePreserving (g t) μ μ := h.2.1 t

/-- Every flow Gibbs measure on $\Lambda$ assigns measure zero to $\Lambda^c$. -/
lemma IsFlowGibbsMeasureOn.measure_compl_eq_zero {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P : ℝ} {μ : Measure X} (h : IsFlowGibbsMeasureOn g Λ φ P μ) :
    μ Λᶜ = 0 := h.2.2.1

/-- The support set $\Lambda$ of a flow Gibbs measure is nonempty. -/
lemma IsFlowGibbsMeasureOn.nonempty {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P : ℝ} {μ : Measure X} (h : IsFlowGibbsMeasureOn g Λ φ P μ) :
    Λ.Nonempty := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · have : IsProbabilityMeasure μ := h.isProbabilityMeasure
    have h0 := h.measure_compl_eq_zero
    rw [compl_empty, measure_univ] at h0
    exact absurd h0 one_ne_zero
  · exact hne

/-- Quantitative small-scale Bowen-ball bounds extracted from `IsFlowGibbsMeasureOn`. -/
lemma IsFlowGibbsMeasureOn.exists_scale_bounds {g : ℝ → X → X} {Λ : Set X} {φ : X → ℝ}
    {P : ℝ} {μ : Measure X} (h : IsFlowGibbsMeasureOn g Λ φ P μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ c₁ c₂ : ℝ, HasFlowGibbsBoundsOn g Λ φ P ε c₁ c₂ μ :=
  h.2.2.2

/-- Two flow Gibbs measures on $\Lambda$ share a common positive scale $\varepsilon$ at which
both satisfy quantitative two-sided Bowen-ball bounds. -/
private lemma exists_common_scale_bounds {g : ℝ → X → X} {Λ : Set X} {φ₁ φ₂ : X → ℝ}
    {P₁ P₂ : ℝ} {μ₁ μ₂ : Measure X}
    (h₁ : IsFlowGibbsMeasureOn g Λ φ₁ P₁ μ₁) (h₂ : IsFlowGibbsMeasureOn g Λ φ₂ P₂ μ₂) :
    ∃ ε c₁ c₂ d₁ d₂ : ℝ,
      HasFlowGibbsBoundsOn g Λ φ₁ P₁ ε c₁ c₂ μ₁ ∧
      HasFlowGibbsBoundsOn g Λ φ₂ P₂ ε d₁ d₂ μ₂ := by
  rcases h₁.exists_scale_bounds with ⟨ε₁, hε₁, hb₁⟩
  rcases h₂.exists_scale_bounds with ⟨ε₂, hε₂, hb₂⟩
  set ε := min ε₁ ε₂ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₁ hε₂)
  obtain ⟨c₁, c₂, hc⟩ :=
    hb₁ ε ⟨hε_pos, (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)⟩
  obtain ⟨d₁, d₂, hd⟩ :=
    hb₂ ε ⟨hε_pos, (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)⟩
  exact ⟨ε, c₁, c₂, d₁, d₂, hc, hd⟩

/-- At a common scale $\varepsilon$ on a nonempty set $\Lambda$, quantitative flow Gibbs bounds
uniquely determine the pressure parameter $P_1 = P_2$. -/
theorem HasFlowGibbsBoundsOn.pressure_eq {g : ℝ → X → X} {Λ : Set X} (hΛ : Λ.Nonempty)
    {φ : X → ℝ} {P₁ P₂ ε c₁ c₂ d₁ d₂ : ℝ} {μ : Measure X}
    (h₁ : HasFlowGibbsBoundsOn g Λ φ P₁ ε c₁ c₂ μ)
    (h₂ : HasFlowGibbsBoundsOn g Λ φ P₂ ε d₁ d₂ μ) :
    P₁ = P₂ := by
  rcases hΛ with ⟨v₀, hv₀⟩
  have hle_of : ∀ {Q₁ Q₂ a₁ b₂ : ℝ}, 0 < a₁ →
      (∀ T : ℝ, 0 ≤ T →
        a₁ * Real.exp (flowBirkhoffIntegral g φ T v₀ - T * Q₁) ≤
          b₂ * Real.exp (flowBirkhoffIntegral g φ T v₀ - T * Q₂)) → Q₂ ≤ Q₁ := by
    intro Q₁ Q₂ a₁ b₂ ha₁ hineq
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.log (b₂ / a₁) / (Q₂ - Q₁))
    set S : ℝ := ((max N 1 : ℕ) : ℝ)
    have hS_pos : 0 < S := by positivity
    have hS_ineq := hineq S hS_pos.le
    have hexp_eq : ∀ Q : ℝ, Real.exp (flowBirkhoffIntegral g φ S v₀ - S * Q) =
        Real.exp (flowBirkhoffIntegral g φ S v₀) * Real.exp (-S * Q) := fun Q ↦ by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_eq Q₁, hexp_eq Q₂] at hS_ineq
    have hcancel : a₁ * Real.exp (-S * Q₁) ≤ b₂ * Real.exp (-S * Q₂) := by
      have hpos := Real.exp_pos (flowBirkhoffIntegral g φ S v₀)
      nlinarith
    have hratio : Real.exp (S * (Q₂ - Q₁)) ≤ b₂ / a₁ := by
      rw [le_div_iff₀ ha₁]
      have hmul := mul_le_mul_of_nonneg_right hcancel (Real.exp_nonneg (S * Q₂))
      have he1 : a₁ * Real.exp (-S * Q₁) * Real.exp (S * Q₂) =
          a₁ * Real.exp (S * (Q₂ - Q₁)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      have he2 : b₂ * Real.exp (-S * Q₂) * Real.exp (S * Q₂) = b₂ := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      rw [he1, he2] at hmul
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hratio
    rw [Real.log_exp] at hlog
    have hS_ge : (N : ℝ) ≤ S := Nat.cast_le.mpr (le_max_left N 1)
    linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp (hN_gt.trans_le hS_ge)]
  exact le_antisymm
    (hle_of h₂.lowerConst_pos fun T hT ↦ (h₂.lower_bound hT hv₀).trans (h₁.upper_bound hT hv₀))
    (hle_of h₁.lowerConst_pos fun T hT ↦ (h₁.lower_bound hT hv₀).trans (h₂.upper_bound hT hv₀))

/-- The pressure parameter $P$ of a flow Gibbs measure
`PaperLib.Dynamics.IsFlowGibbsMeasureOn` is unique. -/
theorem IsFlowGibbsMeasureOn.pressure_unique {g : ℝ → X → X} {Λ : Set X}
    {φ : X → ℝ} {P₁ P₂ : ℝ} {μ : Measure X}
    (h₁ : IsFlowGibbsMeasureOn g Λ φ P₁ μ) (h₂ : IsFlowGibbsMeasureOn g Λ φ P₂ μ) :
    P₁ = P₂ := by
  obtain ⟨_, _, _, _, _, hc, hd⟩ := exists_common_scale_bounds h₁ h₂
  exact hc.pressure_eq h₁.nonempty hd

/-- Bounded flow cohomology `Dynamics.IsFlowCohomologousOn` on a forward-invariant subset $\Lambda$
preserves `PaperLib.Dynamics.IsFlowGibbsMeasureOn` with the same pressure parameter $P$. -/
theorem IsFlowGibbsMeasureOn.of_isFlowCohomologousOn {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ : X → ℝ} (hcoh : IsFlowCohomologousOn g Λ ψ φ)
    {P : ℝ} {μ : Measure X} (hG : IsFlowGibbsMeasureOn g Λ φ P μ) :
    IsFlowGibbsMeasureOn g Λ ψ P μ := by
  rcases hcoh with ⟨η, B, hB, hcob⟩
  rcases hG with ⟨hprob, hpres, hsupp, ε₀, hε₀, hbnds⟩
  set B' := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hb_u : ∀ u ∈ Λ, |η u| ≤ B' := fun u hu ↦ (hB u hu).trans (le_max_left B 0)
  refine ⟨hprob, hpres, hsupp, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨c₁, c₂, hc⟩ := hbnds ε hε
  refine ⟨c₁ * Real.exp (-2 * B'), c₂ * Real.exp (2 * B'), hc.scale_pos,
    mul_pos hc.lowerConst_pos (Real.exp_pos _), ?_, fun T hT v hv ↦ ?_⟩
  · exact mul_le_mul hc.lowerConst_le_upperConst (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_nonneg _) hc.upperConst_pos.le
  · have hdiff := hcob T v hv
    have h1 := hb_u (g T v) (hinv hT hv)
    have h2 := hb_u v hv
    rw [abs_le] at h1 h2
    have hlo_ψ : flowBirkhoffIntegral g ψ T v - T * P - 2 * B' ≤
        flowBirkhoffIntegral g φ T v - T * P := by linarith
    have hhi_ψ : flowBirkhoffIntegral g φ T v - T * P ≤
        flowBirkhoffIntegral g ψ T v - T * P + 2 * B' := by linarith
    refine ⟨?_, ?_⟩
    · calc c₁ * Real.exp (-2 * B') * Real.exp (flowBirkhoffIntegral g ψ T v - T * P)
          = c₁ * Real.exp (flowBirkhoffIntegral g ψ T v - T * P - 2 * B') := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ c₁ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo_ψ) hc.lowerConst_pos.le
        _ ≤ μ.real (flowBowenBall g T v ε) := hc.lower_bound hT hv
    · calc μ.real (flowBowenBall g T v ε)
          ≤ c₂ * Real.exp (flowBirkhoffIntegral g φ T v - T * P) := hc.upper_bound hT hv
        _ ≤ c₂ * Real.exp (flowBirkhoffIntegral g ψ T v - T * P + 2 * B') :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi_ψ) hc.upperConst_pos.le
        _ = c₂ * Real.exp (2 * B') * Real.exp (flowBirkhoffIntegral g ψ T v - T * P) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Two-sided invariance of `PaperLib.Dynamics.IsFlowGibbsMeasureOn` under
`Dynamics.IsFlowCohomologousOn` on a forward-invariant subset $\Lambda$. -/
theorem isFlowGibbsMeasureOn_iff_of_isFlowCohomologousOn {g : ℝ → X → X} {Λ : Set X}
    (hinv : IsForwardInvariant g Λ) {ψ φ : X → ℝ} (hcoh : IsFlowCohomologousOn g Λ ψ φ)
    (P : ℝ) (μ : Measure X) :
    IsFlowGibbsMeasureOn g Λ ψ P μ ↔ IsFlowGibbsMeasureOn g Λ φ P μ :=
  ⟨fun hψ ↦ hψ.of_isFlowCohomologousOn hinv hcoh.symm,
    fun hφ ↦ hφ.of_isFlowCohomologousOn hinv hcoh⟩

/-- **Livšic–Gibbs Uniform Birkhoff Difference Bound**: if a single measure $\mu$ satisfies
`PaperLib.Dynamics.IsFlowGibbsMeasureOn` on $\Lambda$ for both $(\varphi, P_\varphi)$ and
$(\psi, P_\psi)$, then there exists $M \ge 0$ such that
$|(\varphi^T(v) - \psi^T(v)) - T (P_\varphi - P_\psi)| \le M$ for all $T \ge 0$ and
$v \in \Lambda$. -/
theorem exists_abs_birkhoff_diff_le_of_common_gibbs {g : ℝ → X → X} {Λ : Set X}
    {φ ψ : X → ℝ} {Pφ Pψ : ℝ} {μ : Measure X}
    (hφ : IsFlowGibbsMeasureOn g Λ φ Pφ μ) (hψ : IsFlowGibbsMeasureOn g Λ ψ Pψ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 ≤ T → ∀ v ∈ Λ,
      |(flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g ψ T v) - T * (Pφ - Pψ)| ≤ M := by
  obtain ⟨_, c₁, c₂, d₁, d₂, hc, hd⟩ := exists_common_scale_bounds hφ hψ
  set M := max (max |Real.log (d₂ / c₁)| |Real.log (c₂ / d₁)|) 0
  refine ⟨M, le_max_right _ _, fun T hT v hv ↦ ?_⟩
  set A := flowBirkhoffIntegral g φ T v - T * Pφ
  set B := flowBirkhoffIntegral g ψ T v - T * Pψ
  have hrew : (flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g ψ T v) - T * (Pφ - Pψ) =
      A - B := by ring
  rw [hrew, abs_le]
  have h1 : A - B ≤ Real.log (d₂ / c₁) := by
    have hle : c₁ * Real.exp A ≤ d₂ * Real.exp B :=
      (hc.lower_bound hT hv).trans (hd.upper_bound hT hv)
    have hdiv : Real.exp (A - B) ≤ d₂ / c₁ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos B) hc.lowerConst_pos]
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
  have h2 : B - A ≤ Real.log (c₂ / d₁) := by
    have hle : d₁ * Real.exp B ≤ c₂ * Real.exp A :=
      (hd.lower_bound hT hv).trans (hc.upper_bound hT hv)
    have hdiv : Real.exp (B - A) ≤ c₂ / d₁ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos A) hd.lowerConst_pos]
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
  have hm1 : Real.log (d₂ / c₁) ≤ M :=
    (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hm2 : Real.log (c₂ / d₁) ≤ M :=
    (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨by linarith, by linarith⟩

/-- **Livšic–Gibbs Periodic-Orbit Rigidity**: if a single measure $\mu$ is a flow Gibbs measure on
$\Lambda$ for both $(\varphi, P_\varphi)$ and $(\psi, P_\psi)$ along a continuous flow $\phi$ and
$\varphi, \psi$ are orbit-continuous, then every periodic point $v \in \Lambda$ with $p > 0$ and
$\phi^p(v) = v$ satisfies $\varphi^p(v) - \psi^p(v) = p (P_\varphi - P_\psi)$. -/
theorem birkhoff_diff_eq_period_mul_of_common_gibbs {ϕ : Flow ℝ X} {Λ : Set X}
    {φ ψ : X → ℝ} (hφo : IsOrbitContinuous ϕ φ) (hψo : IsOrbitContinuous ϕ ψ)
    {Pφ Pψ : ℝ} {μ : Measure X}
    (hφ : IsFlowGibbsMeasureOn ϕ Λ φ Pφ μ) (hψ : IsFlowGibbsMeasureOn ϕ Λ ψ Pψ μ)
    {v : X} (hv : v ∈ Λ) {p : ℝ} (hp : 0 < p) (hper : ϕ p v = v) :
    flowBirkhoffIntegral ϕ φ p v - flowBirkhoffIntegral ϕ ψ p v = p * (Pφ - Pψ) := by
  obtain ⟨M, _, hbnd⟩ := exists_abs_birkhoff_diff_le_of_common_gibbs hφ hψ
  set D := (flowBirkhoffIntegral ϕ φ p v - flowBirkhoffIntegral ϕ ψ p v) - p * (Pφ - Pψ)
  suffices hD : D = 0 by linarith
  by_contra hne
  have habs_pos : 0 < |D| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (M / |D|)
  have hb_n := hbnd ((n : ℝ) * p) (mul_nonneg (Nat.cast_nonneg n) hp.le) v hv
  rw [flowBirkhoffIntegral_nat_mul_period ϕ.map_add hφo hper n,
    flowBirkhoffIntegral_nat_mul_period ϕ.map_add hψo hper n] at hb_n
  have hfactor : (n : ℝ) * flowBirkhoffIntegral ϕ φ p v -
      (n : ℝ) * flowBirkhoffIntegral ϕ ψ p v - (n : ℝ) * p * (Pφ - Pψ) = (n : ℝ) * D := by ring
  rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hb_n
  linarith [(div_lt_iff₀ habs_pos).mp hn]

end FlowGibbsMeasures

section TopologicalPressureIdentification

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma inv_mul_exp_cancel {c : ℝ} (hc : c ≠ 0) (T P S : ℝ) :
    c⁻¹ * Real.exp (T * P) * (c * Real.exp (-T * P) * S) = S := by
  have he : Real.exp (T * P) * Real.exp (-T * P) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [show c⁻¹ * Real.exp (T * P) * (c * Real.exp (-T * P) * S) =
    (c⁻¹ * c) * (Real.exp (T * P) * Real.exp (-T * P)) * S by ring,
    inv_mul_cancel₀ hc, he, one_mul, one_mul]

/-- Upper bound $Z_T(\varphi, E) \le c_1^{-1} e^{T P}$ on finite $(T, 2\varepsilon)$-separated
partition sums inside $\Lambda$ from a probability measure satisfying
`PaperLib.Dynamics.HasFlowGibbsBoundsOn` at scale $\varepsilon$. -/
theorem flowFinitePartitionSum_le_of_hasFlowGibbsBoundsOn (ϕ : Flow ℝ X)
    {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hG : HasFlowGibbsBoundsOn ϕ Λ φ P ε c₁ c₂ μ) {T : ℝ} (hT : 0 ≤ T)
    {E : Finset X} (hEsub : (E : Set X) ⊆ Λ) (hEsep : IsFlowSeparated ϕ T (2 * ε) E) :
    flowFinitePartitionSum ϕ φ T E ≤ c₁⁻¹ * Real.exp (T * P) := by
  have hc₁ : 0 < c₁ := hG.lowerConst_pos
  have hdisj : (E : Set X).PairwiseDisjoint (fun v ↦ flowBowenBall ϕ T v ε) :=
    fun v₁ hv₁ v₂ hv₂ hne ↦ disjoint_flowBowenBall ϕ (hEsep hv₁ hv₂ hne)
  have hmeas : ∀ v ∈ E, MeasurableSet (flowBowenBall ϕ T v ε) :=
    fun v _ ↦ (isOpen_flowBowenBall ϕ T v ε).measurableSet
  have hsum_le : ∑ v ∈ E, μ.real (flowBowenBall ϕ T v ε) ≤ 1 := by
    have heq_u : (μ (⋃ v ∈ E, flowBowenBall ϕ T v ε)).toReal =
        ∑ v ∈ E, μ.real (flowBowenBall ϕ T v ε) := by
      rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum (fun v _ ↦ measure_ne_top μ _)]
      rfl
    rw [← heq_u]
    have hle1 : μ (⋃ v ∈ E, flowBowenBall ϕ T v ε) ≤ 1 :=
      measure_univ (μ := μ) ▸ measure_mono (subset_univ _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one
  have hlb : c₁ * Real.exp (-T * P) * flowFinitePartitionSum ϕ φ T E ≤ 1 := by
    refine le_trans ?_ hsum_le
    rw [flowFinitePartitionSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hexp : c₁ * Real.exp (-T * P) * Real.exp (flowBirkhoffIntegral ϕ φ T v) =
        c₁ * Real.exp (flowBirkhoffIntegral ϕ φ T v - T * P) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [hexp]
    exact hG.lower_bound hT (hEsub hv)
  have hmul := mul_le_mul_of_nonneg_left hlb
    (mul_nonneg (inv_nonneg.mpr hc₁.le) (Real.exp_nonneg (T * P)))
  rwa [inv_mul_exp_cancel hc₁.ne' T P _, mul_one] at hmul

private lemma bddAbove_and_flowPartitionSup_le_of_hasFlowGibbsBoundsOn (ϕ : Flow ℝ X)
    {Λ : Set X} {φ : X → ℝ} {P ε δ c₁ c₂ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hG : HasFlowGibbsBoundsOn ϕ Λ φ P ε c₁ c₂ μ) (h2ε : 2 * ε ≤ δ) {T : ℝ} (hT : 0 ≤ T) :
    BddAbove ((flowFinitePartitionSum ϕ φ T) ''
        {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated ϕ T δ E}) ∧
      flowPartitionSup ϕ Λ φ T δ ≤ c₁⁻¹ * Real.exp (T * P) := by
  have hub_fin : ∀ E : Finset X, (E : Set X) ⊆ Λ → IsFlowSeparated ϕ T δ E →
      flowFinitePartitionSum ϕ φ T E ≤ c₁⁻¹ * Real.exp (T * P) := fun E hEsub hEsep ↦
    flowFinitePartitionSum_le_of_hasFlowGibbsBoundsOn ϕ hG hT hEsub
      (hEsep.mono Subset.rfl h2ε)
  refine ⟨⟨c₁⁻¹ * Real.exp (T * P), fun _ ⟨E, ⟨hEsub, hEsep⟩, hEq⟩ ↦ hEq ▸ hub_fin E hEsub hEsep⟩,
    ?_⟩
  exact csSup_le
    ⟨0, ∅, ⟨by simp only [Finset.coe_empty, empty_subset],
      by simp only [Finset.coe_empty, isFlowSeparated_empty]⟩,
      flowFinitePartitionSum_empty ϕ φ T⟩
    fun _ ⟨E, ⟨hEsub, hEsep⟩, hEq⟩ ↦ hEq ▸ hub_fin E hEsub hEsep

/-- Upper bound $N(\varphi, \Lambda, T, 2\varepsilon) \le c_1^{-1} e^{T P}$ on separated partition
suprema from `PaperLib.Dynamics.HasFlowGibbsBoundsOn` at scale $\varepsilon$. -/
theorem flowPartitionSup_le_of_hasFlowGibbsBoundsOn (ϕ : Flow ℝ X)
    {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hG : HasFlowGibbsBoundsOn ϕ Λ φ P ε c₁ c₂ μ) {T : ℝ} (hT : 0 ≤ T) :
    flowPartitionSup ϕ Λ φ T (2 * ε) ≤ c₁⁻¹ * Real.exp (T * P) :=
  (bddAbove_and_flowPartitionSup_le_of_hasFlowGibbsBoundsOn ϕ hG le_rfl hT).2

/-- Lower bound $c_2^{-1} e^{T P} \le Z_T(\varphi, F)$ on finite $(T, \varepsilon)$-spanning
partition sums inside $\Lambda$ from a probability measure supported on $\Lambda$ satisfying
`PaperLib.Dynamics.HasFlowGibbsBoundsOn` at scale $\varepsilon$. -/
theorem le_flowFinitePartitionSum_of_hasFlowGibbsBoundsOn (ϕ : Flow ℝ X)
    {Λ : Set X} {φ : X → ℝ} {P ε c₁ c₂ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ Λᶜ = 0) (hG : HasFlowGibbsBoundsOn ϕ Λ φ P ε c₁ c₂ μ)
    {T : ℝ} (hT : 0 ≤ T) {F : Finset X} (hFsub : (F : Set X) ⊆ Λ)
    (hFspan : IsFlowSpanning ϕ T ε Λ F) :
    c₂⁻¹ * Real.exp (T * P) ≤ flowFinitePartitionSum ϕ φ T F := by
  have hc₂ : 0 < c₂ := hG.upperConst_pos
  let U : Set X := ⋃ w ∈ F, flowBowenBall ϕ T w ε
  have hcov : Λ ⊆ U := by simpa [U, isFlowSpanning_iff] using hFspan
  have hUmeas : MeasurableSet U :=
    Finset.measurableSet_biUnion F fun w _ ↦ (isOpen_flowBowenBall ϕ T w ε).measurableSet
  have hUc_null : μ Uᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hcov) hsupp
  have hU_one : μ U = 1 := (prob_compl_eq_zero_iff hUmeas).mp hUc_null
  have h1_le_sum : 1 ≤ ∑ w ∈ F, μ.real (flowBowenBall ϕ T w ε) := by
    have hle_enn : μ U ≤ ∑ w ∈ F, μ (flowBowenBall ϕ T w ε) := measure_biUnion_finset_le F _
    have hfin_sum : (∑ w ∈ F, μ (flowBowenBall ϕ T w ε)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun w _ ↦ measure_ne_top μ _
    have hto := ENNReal.toReal_mono hfin_sum hle_enn
    rw [hU_one, ENNReal.toReal_one, ENNReal.toReal_sum (fun w _ ↦ measure_ne_top μ _)] at hto
    exact hto
  have hsum_le : ∑ w ∈ F, μ.real (flowBowenBall ϕ T w ε) ≤
      c₂ * Real.exp (-T * P) * flowFinitePartitionSum ϕ φ T F := by
    rw [flowFinitePartitionSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hexp : c₂ * Real.exp (-T * P) * Real.exp (flowBirkhoffIntegral ϕ φ T w) =
        c₂ * Real.exp (flowBirkhoffIntegral ϕ φ T w - T * P) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [hexp]
    exact hG.upper_bound hT (hFsub hw)
  have hmul := mul_le_mul_of_nonneg_left (h1_le_sum.trans hsum_le)
    (mul_nonneg (inv_nonneg.mpr hc₂.le) (Real.exp_nonneg (T * P)))
  rwa [mul_one, inv_mul_exp_cancel hc₂.ne' T P _] at hmul

private lemma sInf_sSup_Ici_le_of_bounds {f : ℝ → ℝ} {B P M : ℝ} (hM : 0 ≤ M)
    (hlo : ∀ T : ℝ, 1 ≤ T → B ≤ f T) (hhi : ∀ T : ℝ, 0 < T → f T ≤ P + M / T) :
    sInf ((fun T₀ : ℝ ↦ sSup (f '' Ici T₀)) '' Ioi 0) ≤ P := by
  have hsup_ub : ∀ T₀ : ℝ, 0 < T₀ → sSup (f '' Ici T₀) ≤ P + M / T₀ := fun T₀ hT₀ ↦
    csSup_le (nonempty_Ici.image _) fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸
      (hhi T (hT₀.trans_le hT)).trans
        (add_le_add_right (div_le_div_of_nonneg_left hM hT₀ hT) P)
  have h_bdd : BddBelow ((fun T₀ : ℝ ↦ sSup (f '' Ici T₀)) '' Ioi 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨T₀, hT₀, rfl⟩
    have hb : BddAbove (f '' Ici T₀) := ⟨P + M / T₀, fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸
      (hhi T (hT₀.trans_le hT)).trans
        (add_le_add_right (div_le_div_of_nonneg_left hM hT₀ hT) P)⟩
    exact (hlo (max T₀ 1) (le_max_right T₀ 1)).trans
      (le_csSup hb ⟨max T₀ 1, le_max_left T₀ 1, rfl⟩)
  by_contra hlt
  push Not at hlt
  set η := (sInf ((fun T₀ : ℝ ↦ sSup (f '' Ici T₀)) '' Ioi 0) - P) / 2 with hη_def
  have hη : 0 < η := by positivity
  set T₀ := max 1 (M / η + 1)
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hinf_le : sInf ((fun T₀ : ℝ ↦ sSup (f '' Ici T₀)) '' Ioi 0) ≤ sSup (f '' Ici T₀) :=
    csInf_le h_bdd ⟨T₀, hT₀_pos, rfl⟩
  have hMT₀ : M / T₀ ≤ η := by
    have hgt : M / η < T₀ := (lt_add_one _).trans_le (le_max_right _ _)
    have hmul := (div_lt_iff₀ hη).mp hgt
    exact (div_le_iff₀ hT₀_pos).mpr (by linarith)
  linarith [hsup_ub T₀ hT₀_pos, hη_def]

private lemma log_partition_div_le {S d T P M : ℝ} (hS : 0 < S) (hd : 0 < d) (hT : 0 < T)
    (hub : S ≤ d⁻¹ * Real.exp (T * P)) (hM : Real.log d⁻¹ ≤ M) :
    Real.log S / T ≤ P + M / T := by
  have hlog := Real.log_le_log hS hub
  rw [Real.log_mul (inv_pos.mpr hd).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hdiv :=
    div_le_div_of_nonneg_right (hlog.trans (by linarith : Real.log d⁻¹ + T * P ≤ M + T * P)) hT.le
  have hsplit : (M + T * P) / T = P + M / T := by
    rw [add_div, mul_div_cancel_left₀ P hT.ne', add_comm]
  exact hdiv.trans_eq hsplit

/-- Scale-$\delta$ pressure identity: if $\Lambda \subseteq X$ is compact and nonempty and a
probability measure $\mu$ with $\mu(\Lambda^c) = 0$ satisfies
`PaperLib.Dynamics.HasFlowGibbsBoundsOn` at both $\delta$ and $\delta / 2$ for $(\varphi, P)$,
then `Dynamics.flowPressureAt` at scale $\delta$ equals $P$. -/
theorem flowPressureAt_eq_of_hasFlowGibbsBoundsOn (ϕ : Flow ℝ X)
    {Λ : Set X} (hK : IsCompact Λ) (hΛ : Λ.Nonempty) {φ : X → ℝ}
    {P δ c₁ c₂ d₁ d₂ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ Λᶜ = 0)
    (hδ : HasFlowGibbsBoundsOn ϕ Λ φ P δ c₁ c₂ μ)
    (hδ2 : HasFlowGibbsBoundsOn ϕ Λ φ P (δ / 2) d₁ d₂ μ) :
    flowPressureAt ϕ Λ φ δ = P := by
  have hδ_pos : 0 < δ := hδ.scale_pos
  have hc₂ : 0 < c₂ := hδ.upperConst_pos
  have hd₁ : 0 < d₁ := hδ2.lowerConst_pos
  set M := max (Real.log d₁⁻¹) 0
  set L := max (-Real.log c₂⁻¹) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hL_nn : 0 ≤ L := le_max_right _ _
  let f : ℝ → ℝ := fun T ↦ Real.log (flowPartitionSup ϕ Λ φ T δ) / T
  -- Step 1: Two-sided asymptotic pinch `P - L / T ≤ f T ≤ P + M / T` for all `T > 0`.
  have hpinch : ∀ T : ℝ, 0 < T → P - L / T ≤ f T ∧ f T ≤ P + M / T := by
    intro T hT
    obtain ⟨hbdd_T, hsep_ub⟩ :=
      bddAbove_and_flowPartitionSup_le_of_hasFlowGibbsBoundsOn ϕ hδ2 (δ := δ) (by linarith) hT.le
    obtain ⟨E₀s, hE₀sub, hE₀fin, hE₀sep, hE₀span⟩ :=
      exists_finite_isFlowSeparated_and_isFlowSpanning_of_isCompact ϕ hK T hδ_pos
    let E₀ : Finset X := hE₀fin.toFinset
    have hE₀coe : (E₀ : Set X) = E₀s := hE₀fin.coe_toFinset
    have hsep_lb : c₂⁻¹ * Real.exp (T * P) ≤ flowPartitionSup ϕ Λ φ T δ :=
      (le_flowFinitePartitionSum_of_hasFlowGibbsBoundsOn ϕ hsupp hδ hT.le
        (hE₀coe ▸ hE₀sub) (hE₀coe ▸ hE₀span)).trans
        (le_csSup hbdd_T ⟨E₀, ⟨hE₀coe ▸ hE₀sub, hE₀coe ▸ hE₀sep⟩, rfl⟩)
    have hpos_sep := flowPartitionSup_pos hΛ φ T δ hbdd_T
    refine ⟨?_, log_partition_div_le hpos_sep hd₁ hT hsep_ub (le_max_left _ _)⟩
    have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hc₂) (Real.exp_pos _)) hsep_lb
    rw [Real.log_mul (inv_pos.mpr hc₂).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hlo : -L + T * P ≤ Real.log c₂⁻¹ + T * P := by
      linarith [neg_le.mp (le_max_left (-Real.log c₂⁻¹) 0)]
    have hdiv := div_le_div_of_nonneg_right (hlo.trans hlog) hT.le
    have hsplit : (-L + T * P) / T = P - L / T := by
      rw [add_div, mul_div_cancel_left₀ P hT.ne', neg_div, add_comm, sub_eq_add_neg]
    exact hsplit ▸ hdiv
  -- Step 2: Deduce `flowPressureAt ≤ P` and `P ≤ flowPressureAt` from the pinch.
  rw [flowPressureAt_def]
  refine le_antisymm (sInf_sSup_Ici_le_of_bounds (B := P - L) hM_nn
    (fun T hT ↦ by linarith [div_le_self hL_nn hT, (hpinch T (zero_lt_one.trans_le hT)).1])
    (fun T hT ↦ (hpinch T hT).2)) ?_
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨T₀, hT₀, rfl⟩
  by_contra hlt
  push Not at hlt
  set η := (P - sSup (f '' Ici T₀)) / 2 with hη_def
  have hη : 0 < η := by positivity
  set T₁ := max (max T₀ 1) (L / η + 1)
  have hT₀T₁ : T₀ ≤ T₁ := (le_max_left T₀ 1).trans (le_max_left _ _)
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le ((le_max_right T₀ 1).trans (le_max_left _ _))
  have hLT₁ : L / T₁ ≤ η := by
    have hgt : L / η < T₁ := (lt_add_one _).trans_le (le_max_right _ _)
    have hmul := (div_lt_iff₀ hη).mp hgt
    exact (div_le_iff₀ hT₁_pos).mpr (by linarith)
  have hbdd₀ : BddAbove (f '' Ici T₀) := ⟨P + M / T₀, fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸
    (hpinch T (hT₀.trans_le hT)).2.trans
      (add_le_add_right (div_le_div_of_nonneg_left hM_nn hT₀ hT) P)⟩
  have hfT₁_le : f T₁ ≤ sSup (f '' Ici T₀) := le_csSup hbdd₀ ⟨T₁, hT₀T₁, rfl⟩
  linarith [(hpinch T₁ hT₁_pos).1, hη_def]

/-- **Topological Pressure Identification for Flow Gibbs Measures**: on any compact nonempty
forward-invariant subset $\Lambda \subseteq X$ under a continuous flow $\phi$, if $\varphi$ is
orbit-continuous and bounded below on $\Lambda$ and admits a flow Gibbs measure
`PaperLib.Dynamics.IsFlowGibbsMeasureOn` with parameter $P$, then
`Dynamics.flowTopologicalPressure` equals $P$. -/
theorem IsFlowGibbsMeasureOn.flowTopologicalPressure_eq {ϕ : Flow ℝ X}
    {Λ : Set X} (hK : IsCompact Λ) (hΛ : Λ.Nonempty) (hinv : IsForwardInvariant ϕ Λ)
    {φ : X → ℝ} (hφo : IsOrbitContinuous ϕ φ) (hφ_bdd : BddBelow (φ '' Λ))
    {P : ℝ} {μ : Measure X} (hG : IsFlowGibbsMeasureOn ϕ Λ φ P μ) :
    flowTopologicalPressure ϕ Λ φ = P := by
  have instProb : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  have hsupp : μ Λᶜ = 0 := hG.measure_compl_eq_zero
  rcases hG.exists_scale_bounds with ⟨ε₀, hε₀, hbounds⟩
  rcases hφ_bdd with ⟨B, hB⟩
  rcases hΛ with ⟨v₀, hv₀⟩
  -- Step 1: Upper bound `flowPressureAt ϕ Λ φ δ ≤ P` for every scale `δ > 0`.
  have h_eps_ub : ∀ δ : ℝ, 0 < δ → flowPressureAt ϕ Λ φ δ ≤ P := by
    intro δ hδ
    set ε := min δ ε₀ / 3 with hε_def
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < ε₀ := by linarith [min_le_right δ ε₀, hε_def]
    have h2ε_le : 2 * ε ≤ δ := by linarith [min_le_left δ ε₀, hε_def]
    obtain ⟨c₁, c₂, hc⟩ := hbounds ε ⟨hε_pos, hε_lt⟩
    have hc₁ : 0 < c₁ := hc.lowerConst_pos
    set M := max (Real.log c₁⁻¹) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let f : ℝ → ℝ := fun T ↦ Real.log (flowPartitionSup ϕ Λ φ T δ) / T
    have hpinch : ∀ T : ℝ, 0 < T → B ≤ f T ∧ f T ≤ P + M / T := by
      intro T hT
      obtain ⟨hbdd_T, hsep_ub⟩ :=
        bddAbove_and_flowPartitionSup_le_of_hasFlowGibbsBoundsOn ϕ hc h2ε_le hT.le
      have hbirk_lo : T * B ≤ flowBirkhoffIntegral ϕ φ T v₀ := by
        have hconst : T * B = ∫ _ in (0 : ℝ)..T, B := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [hconst, flowBirkhoffIntegral_def]
        exact intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
          (hφo.intervalIntegrable v₀ 0 T) fun t ht ↦ hB ⟨ϕ t v₀, hinv ht.1 hv₀, rfl⟩
      have hsep_lb : Real.exp (T * B) ≤ flowPartitionSup ϕ Λ φ T δ := by
        have hmem : ({v₀} : Finset X) ∈
            {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated ϕ T δ E} :=
          ⟨by simp only [Finset.coe_singleton, singleton_subset_iff, hv₀],
            by simp only [Finset.coe_singleton, isFlowSeparated_singleton]⟩
        exact (Real.exp_le_exp.mpr hbirk_lo).trans
          ((flowFinitePartitionSum_singleton ϕ φ T v₀).symm.le.trans
            (le_csSup hbdd_T ⟨{v₀}, hmem, rfl⟩))
      have hpos_sep := (Real.exp_pos (T * B)).trans_le hsep_lb
      refine ⟨?_, log_partition_div_le hpos_sep hc₁ hT hsep_ub (le_max_left _ _)⟩
      have hlog := Real.log_le_log (Real.exp_pos _) hsep_lb
      rw [Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hT.le
      rwa [mul_div_cancel_left₀ B hT.ne'] at hdiv
    rw [flowPressureAt_def]
    exact sInf_sSup_Ici_le_of_bounds hM_nn
      (fun T hT ↦ (hpinch T (zero_lt_one.trans_le hT)).1)
      (fun T hT ↦ (hpinch T hT).2)
  -- Step 2: Match the supremum over `δ > 0` by evaluating at `δ₀ = ε₀ / 2`.
  rw [flowTopologicalPressure_def]
  have h_bddAbove : BddAbove ((flowPressureAt ϕ Λ φ) '' Ioi 0) :=
    ⟨P, fun _ ⟨δ, hδ, hEq⟩ ↦ hEq ▸ h_eps_ub δ hδ⟩
  refine le_antisymm (csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _)
    fun _ ⟨δ, hδ, hEq⟩ ↦ hEq ▸ h_eps_ub δ hδ) ?_
  set δ₀ := ε₀ / 2 with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := half_pos hε₀
  obtain ⟨c₁, c₂, hc⟩ := hbounds δ₀ ⟨hδ₀_pos, half_lt_self hε₀⟩
  obtain ⟨d₁, d₂, hd⟩ := hbounds (δ₀ / 2) ⟨half_pos hδ₀_pos, by linarith [hδ₀_def]⟩
  have heq₀ := flowPressureAt_eq_of_hasFlowGibbsBoundsOn ϕ hK ⟨v₀, hv₀⟩ hsupp hc hd
  exact heq₀ ▸ le_csSup h_bddAbove ⟨δ₀, hδ₀_pos, rfl⟩

end TopologicalPressureIdentification

section DenseOrbitRigidity

variable {X : Type*} [TopologicalSpace X]

/-- **Livšic Dense-Orbit Coboundary Extension**: if $\Lambda \subseteq X$ is $\phi$-invariant under
a continuous flow $\phi$, $\varphi, \psi, \eta : X \to \mathbb{R}$ are continuous, $v_0 \in X$ has
forward orbit dense in $\Lambda$ (`Λ ⊆ closure (ϕ.forwardOrbit v₀)`), and
$\varphi^s(v_0) - \psi^s(v_0) = \eta(\phi^s(v_0)) - \eta(v_0)$ for all $s \ge 0$, then
$\varphi^t(v) - \psi^t(v) = \eta(\phi^t(v)) - \eta(v)$ for all $t \in \mathbb{R}$ and
$v \in \Lambda$. -/
theorem coboundary_on_invariant_of_dense_forwardOrbit {ϕ : Flow ℝ X} {Λ : Set X}
    (hinv : IsInvariant ϕ Λ) {φ ψ η : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hη : Continuous η)
    {v₀ : X} (hdense : Λ ⊆ closure (ϕ.forwardOrbit v₀))
    (horb : ∀ s : ℝ, 0 ≤ s →
      flowBirkhoffIntegral ϕ φ s v₀ - flowBirkhoffIntegral ϕ ψ s v₀ = η (ϕ s v₀) - η v₀) :
    ∀ t : ℝ, ∀ v ∈ Λ,
      flowBirkhoffIntegral ϕ φ t v - flowBirkhoffIntegral ϕ ψ t v = η (ϕ t v) - η v := by
  have hφo : IsOrbitContinuous ϕ φ := hφ.isOrbitContinuous ϕ
  have hψo : IsOrbitContinuous ϕ ψ := hψ.isOrbitContinuous ϕ
  have hcont_birk : ∀ {f : X → ℝ}, Continuous f → ∀ t : ℝ,
      Continuous (fun v : X ↦ flowBirkhoffIntegral ϕ f t v) := fun {f} hf t ↦ by
    have huc : Continuous (Function.uncurry fun (v : X) (τ : ℝ) ↦ f (ϕ τ v)) :=
      hf.comp (ϕ.continuous continuous_snd continuous_fst)
    simpa [flowBirkhoffIntegral_def] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' huc 0 t
  have hpos_t : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Λ,
      flowBirkhoffIntegral ϕ φ t v - flowBirkhoffIntegral ϕ ψ t v = η (ϕ t v) - η v := by
    intro t ht
    have hclosed : IsClosed {v : X |
        flowBirkhoffIntegral ϕ φ t v - flowBirkhoffIntegral ϕ ψ t v = η (ϕ t v) - η v} :=
      isClosed_eq ((hcont_birk hφ t).sub (hcont_birk hψ t))
        ((hη.comp (ϕ.continuous continuous_const continuous_id)).sub hη)
    have himg : ϕ.forwardOrbit v₀ ⊆ {v : X |
        flowBirkhoffIntegral ϕ φ t v - flowBirkhoffIntegral ϕ ψ t v = η (ϕ t v) - η v} := by
      rw [Flow.forwardOrbit_eq_range_nonneg]
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      rw [Set.mem_ofPred]
      have hst : 0 ≤ s + t := add_nonneg hs ht
      have hc1 := flowBirkhoffIntegral_add ϕ.map_add hφo s t v₀
      have hc2 := flowBirkhoffIntegral_add ϕ.map_add hψo s t v₀
      have ho_s := horb s hs
      have ho_st := horb (s + t) hst
      rw [add_comm s t, ϕ.map_add t s v₀, add_comm t s] at ho_st
      dsimp only
      linarith
    exact fun v hv ↦ hclosed.closure_subset_iff.mpr himg (hdense hv)
  intro t v hv
  rcases le_total 0 t with ht | ht
  · exact hpos_t t ht v hv
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have h1 := hpos_t (-t) hnt (ϕ t v) (hinv t hv)
    have hn_φ := flowBirkhoffIntegral_neg_apply ϕ.map_add hφo t v
    have hn_ψ := flowBirkhoffIntegral_neg_apply ϕ.map_add hψo t v
    rw [ϕ.map_neg_apply_map t v] at h1
    linarith

/-- On a compact $\phi$-invariant subset $\Lambda \subseteq X$, continuous coboundary matching along
a forward orbit dense in $\Lambda$ yields bounded flow cohomology
`Dynamics.IsFlowCohomologousOn`. -/
theorem isFlowCohomologousOn_of_dense_forwardOrbit {ϕ : Flow ℝ X} {Λ : Set X}
    (hK : IsCompact Λ) (hinv : IsInvariant ϕ Λ) {φ ψ η : X → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hη : Continuous η)
    {v₀ : X} (hdense : Λ ⊆ closure (ϕ.forwardOrbit v₀))
    (horb : ∀ s : ℝ, 0 ≤ s →
      flowBirkhoffIntegral ϕ φ s v₀ - flowBirkhoffIntegral ϕ ψ s v₀ = η (ϕ s v₀) - η v₀) :
    IsFlowCohomologousOn ϕ Λ φ ψ := by
  have hB : ∃ B : ℝ, ∀ u ∈ Λ, |η u| ≤ B := by
    rcases Λ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ h ↦ False.elim h⟩
    · obtain ⟨u₀, _, hmax⟩ := hK.exists_isMaxOn hne hη.norm.continuousOn
      exact ⟨|η u₀|, fun u hu ↦ by simpa [Real.norm_eq_abs] using hmax hu⟩
  rcases hB with ⟨B, hB⟩
  exact ⟨η, B, hB, coboundary_on_invariant_of_dense_forwardOrbit hinv hφ hψ hη hdense horb⟩

end DenseOrbitRigidity

section Witnesses

/-- Positive `[Nontrivial]` witness for `PaperLib.Dynamics.HasFlowGibbsBoundsOn` on
`UnitAddCircle`: for every continuous $\varphi : \mathrm{UnitAddCircle} \to \mathbb{R}$ and every
$\varepsilon > 0$, Haar `volume` satisfies two-sided Bowen-ball Gibbs bounds with pressure
$\int \varphi\,\mathrm{d}\mathrm{vol}$. -/
theorem hasFlowGibbsBoundsOn_unitCircleRotFlow_volume {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, HasFlowGibbsBoundsOn unitCircleRotFlow (univ : Set UnitAddCircle) φ
      (∫ x : UnitAddCircle, φ x) ε c₁ c₂ (volume : Measure UnitAddCircle) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set B := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hbnd : ∀ x : UnitAddCircle, |φ x| ≤ B := fun x ↦
    (Real.norm_eq_abs (φ x) ▸ hM x (mem_univ x)).trans (le_max_left M 0)
  set m := (volume : Measure UnitAddCircle).real (Metric.ball (0 : UnitAddCircle) ε)
  have hm_pos : 0 < m := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_ne_zero (volume : Measure UnitAddCircle)
      ⟨0, Metric.mem_ball_self hε⟩) (measure_ne_top _ _)
  refine ⟨m * Real.exp (-2 * B), m * Real.exp (2 * B), hε,
    mul_pos hm_pos (Real.exp_pos _),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm_pos.le,
    fun T _ v _ ↦ ?_⟩
  have hvol_eq : (volume : Measure UnitAddCircle).real (flowBowenBall unitCircleRotFlow T v ε) =
      m := by
    rw [flowBowenBall_unitCircleRotFlow]; dsimp only [m]
    have hpre : Metric.ball v ε = (fun z : UnitAddCircle ↦ -v + z) ⁻¹' Metric.ball 0 ε := by
      ext w
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm]
      rw [show -v + w - 0 = w - v by abel]
    rw [Measure.real, Measure.real, hpre,
      ← Measure.map_apply (measurable_const_add (-v)) Metric.isOpen_ball.measurableSet,
      map_add_left_eq_self]
  rw [hvol_eq]
  have habs := abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le hφ hbnd T v
  rw [abs_le] at habs
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-2 * B + (flowBirkhoffIntegral unitCircleRotFlow φ T v -
        T * ∫ x : UnitAddCircle, φ x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc m * Real.exp (-2 * B) *
          Real.exp (flowBirkhoffIntegral unitCircleRotFlow φ T v -
            T * ∫ x : UnitAddCircle, φ x)
        = m * Real.exp (-2 * B + (flowBirkhoffIntegral unitCircleRotFlow φ T v -
            T * ∫ x : UnitAddCircle, φ x)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hexp hm_pos.le
      _ = m := mul_one m
  · have hexp : 1 ≤ Real.exp (2 * B + (flowBirkhoffIntegral unitCircleRotFlow φ T v -
        T * ∫ x : UnitAddCircle, φ x)) := Real.one_le_exp (by linarith)
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * Real.exp (2 * B + (flowBirkhoffIntegral unitCircleRotFlow φ T v -
            T * ∫ x : UnitAddCircle, φ x)) := mul_le_mul_of_nonneg_left hexp hm_pos.le
      _ = m * Real.exp (2 * B) *
          Real.exp (flowBirkhoffIntegral unitCircleRotFlow φ T v -
            T * ∫ x : UnitAddCircle, φ x) := by rw [mul_assoc, ← Real.exp_add]

/-- Positive `[Nontrivial]` witness for `PaperLib.Dynamics.IsFlowGibbsMeasureOn` on
`UnitAddCircle`: Haar `volume` is a flow Gibbs measure on `Set.univ` for every continuous
$\varphi : \mathrm{UnitAddCircle} \to \mathbb{R}$ with pressure
$\int \varphi\,\mathrm{d}\mathrm{vol}$. -/
theorem isFlowGibbsMeasureOn_unitCircleRotFlow_volume {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) :
    IsFlowGibbsMeasureOn unitCircleRotFlow (univ : Set UnitAddCircle) φ
      (∫ x : UnitAddCircle, φ x) (volume : Measure UnitAddCircle) :=
  ⟨⟨UnitAddCircle.measure_univ⟩,
    fun t ↦ measurePreserving_add_left volume (t : UnitAddCircle),
    by rw [compl_univ, measure_empty],
    1, zero_lt_one, fun _ hε ↦ hasFlowGibbsBoundsOn_unitCircleRotFlow_volume hφ hε.1⟩

/-- Existential `[Nontrivial]` positive witness for `PaperLib.Dynamics.IsFlowGibbsMeasureOn`. -/
theorem exists_nontrivial_isFlowGibbsMeasureOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (ϕ : Flow ℝ X) (Λ : Set X) (φ : X → ℝ) (P : ℝ) (μ : Measure X),
      IsFlowGibbsMeasureOn ϕ Λ φ P μ :=
  ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, unitCircleRotFlow, univ,
    0, ∫ _ : UnitAddCircle, (0 : ℝ), volume,
    isFlowGibbsMeasureOn_unitCircleRotFlow_volume continuous_const⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.Dynamics.HasFlowGibbsBoundsOn` on
`UnitAddCircle`: for every $\varepsilon \le 1 / 2$ and all $(\varphi, P, c_1, c_2)$, point mass
`MeasureTheory.Measure.dirac` at $0$ fails `HasFlowGibbsBoundsOn` on `Set.univ`. -/
theorem not_hasFlowGibbsBoundsOn_unitCircleRotFlow_dirac {φ : UnitAddCircle → ℝ}
    {P ε c₁ c₂ : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ HasFlowGibbsBoundsOn unitCircleRotFlow (univ : Set UnitAddCircle) φ P ε c₁ c₂
      (Measure.dirac 0) := by
  intro hG
  let v : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hlo := hG.lower_bound le_rfl (mem_univ v)
  have hnorm : ‖v‖ = 1 / 2 := by
    simpa [v] using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hnotMem : (0 : UnitAddCircle) ∉ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_zero_left, hnorm]
    exact not_lt.mpr hε
  have hzero : (Measure.dirac (0 : UnitAddCircle)).real (flowBowenBall unitCircleRotFlow 0 v ε) =
      0 := by
    rw [flowBowenBall_unitCircleRotFlow, Measure.real,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      Set.indicator_of_notMem hnotMem, ENNReal.toReal_zero]
  rw [hzero] at hlo
  linarith [mul_pos hG.lowerConst_pos
    (Real.exp_pos (flowBirkhoffIntegral unitCircleRotFlow φ 0 v - 0 * P))]

/-- Negative `[Nontrivial]` witness for `PaperLib.Dynamics.IsFlowGibbsMeasureOn` on
`UnitAddCircle`: `MeasureTheory.Measure.dirac` at $0$ fails `IsFlowGibbsMeasureOn` on `Set.univ`
for `(0, 0)`. -/
theorem not_isFlowGibbsMeasureOn_unitCircleRotFlow_dirac :
    ¬ IsFlowGibbsMeasureOn unitCircleRotFlow (univ : Set UnitAddCircle) 0 0 (Measure.dirac 0) := by
  intro hG
  rcases hG.exists_scale_bounds with ⟨ε₀, hε₀, hbnds⟩
  set ε := min ε₀ 1 / 2 with hε_def
  have hε_pos : 0 < ε := half_pos (lt_min hε₀ zero_lt_one)
  have hε_lt : ε < ε₀ := (half_lt_self (lt_min hε₀ zero_lt_one)).trans_le (min_le_left _ _)
  have hε_le : ε ≤ 1 / 2 := by linarith [min_le_right ε₀ 1, hε_def]
  obtain ⟨c₁, c₂, hc⟩ := hbnds ε ⟨hε_pos, hε_lt⟩
  exact not_hasFlowGibbsBoundsOn_unitCircleRotFlow_dirac hε_le hc

/-- Existential `[Nontrivial]` negative witness for `PaperLib.Dynamics.IsFlowGibbsMeasureOn` by a
Borel probability measure. -/
theorem exists_nontrivial_not_isFlowGibbsMeasureOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (ϕ : Flow ℝ X) (Λ : Set X) (φ : X → ℝ) (P : ℝ) (μ : Measure X),
      IsProbabilityMeasure μ ∧ ¬ IsFlowGibbsMeasureOn ϕ Λ φ P μ :=
  ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, unitCircleRotFlow, univ,
    0, 0, Measure.dirac 0, inferInstance, not_isFlowGibbsMeasureOn_unitCircleRotFlow_dirac⟩

end Witnesses

end PaperLib.Dynamics
