module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Bernstein–Markov Distortion and Rescaled Volume Invariance

Let $X$ be a compact topological space with a finite Borel measure $\mu$, and let $L \to X$ be a
continuous (or smooth) Hermitian line bundle over an arithmetic variety of relative dimension $d$.
Following Zhang (1995) and Yuan (2008), we compare the supremum norm $\lVert s \rVert_{\sup}$ and
the $L^2(\mu)$-norm $\lVert s \rVert_{L^2(\mu)}$ on global section spaces $H^0(X, L^{\otimes m})$.
Compactness gives $\lVert u \rVert_{L^2(\mu)} \le \sqrt{\mu(X)} \lVert u \rVert_{\sup}$ on
$C(X, E)$ with constant equality; forward $L^2$-to-$\sup$ distortion is polynomial
(`HasPolySupDistortion`, $D_m \le C(m+1)^n$) for smooth metrics and subexponential
(`HasBernsteinMarkovProperty`, $\frac{1}{m}\log D_m \to 0$) for continuous metrics via uniform
continuity. Weighting by $\mathrm{rk}(m) \le A(m+1)^d$ gives $O(m \log m)$ ($d = 1$) and
$O(m^d \log m) = o(m^{d+1})$, preserving rescaled limits and $\limsup$, whereas exponential
distortion $\exp(c m)$ ($c > 0$) shifts the rescaled volume by $c \ne 0$.

## Main declarations

- `l2NormSq`, `l2Norm`, `integral_norm_sq_le_toReal_univ_mul_norm_sq`,
  `sqrt_integral_norm_sq_le`, `integral_norm_sq_const`,
  `sqrt_integral_norm_sq_le_norm_of_isProbabilityMeasure`, `log_norm_sub_log_l2Norm_const_eq_zero`.
- `HasPolySupDistortion`, `HasBernsteinMarkovProperty`, `HasPolySupDistortion.log_le`,
  `hasBernsteinMarkovProperty_iff_forall_pos_log_le`,
  `HasPolySupDistortion.hasBernsteinMarkovProperty`.
- `sectionLogDistortion`, `totalSpaceLogDistortion`, `HasPolySupDistortion.mul_log_le_linear`,
  `HasPolySupDistortion.isBigO_mul_log_pow`,
  `HasBernsteinMarkovProperty.tendsto_mul_log_div_pow_succ`,
  `HasBernsteinMarkovProperty.tendsto_totalSpaceLogDistortion_div_pow_succ`,
  `HasBernsteinMarkovProperty.tendsto_rescaled_iff`,
  `HasBernsteinMarkovProperty.limsup_rescaled_eq`.
- `fubiniStudyP1Distortion`, `fubiniStudyPnDistortion`, `subexpSqrtDistortion`,
  `expSupDistortion`, `hasPolySupDistortion_fubiniStudyPn`,
  `hasBernsteinMarkovProperty_subexpSqrt`, `not_hasPolySupDistortion_subexpSqrt`,
  `not_hasBernsteinMarkovProperty_expSupDistortion`, `tendsto_rescaled_log_expSupDistortion`.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.BernsteinMarkov

open Filter MeasureTheory Asymptotics
open scoped Topology

/-! ### 1. Continuous $L^2$-vs-$\sup$ Reverse Bounds on Compact Measure Spaces -/

section ReverseBoundDefs
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

/-- Squared $L^2(\mu)$-norm $\int_X \lVert u(x) \rVert^2 \, d\mu(x)$ of $u \in C(X, E)$. -/
noncomputable def l2NormSq (μ : Measure X) (u : C(X, E)) : ℝ := ∫ x, ‖u x‖ ^ 2 ∂μ

/-- Unfolding simp lemma for `l2NormSq`. -/
@[simp]
theorem l2NormSq_apply (μ : Measure X) (u : C(X, E)) : l2NormSq μ u = ∫ x, ‖u x‖ ^ 2 ∂μ := rfl

/-- $L^2(\mu)$-seminorm $\bigl(\int_X \lVert u(x) \rVert^2 \, d\mu(x)\bigr)^{1/2}$ on $C(X, E)$. -/
noncomputable def l2Norm (μ : Measure X) (u : C(X, E)) : ℝ := Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ)

/-- Unfolding simp lemma for `l2Norm`. -/
@[simp]
theorem l2Norm_apply (μ : Measure X) (u : C(X, E)) :
    l2Norm μ u = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) := rfl

/-- The $L^2(\mu)$-seminorm of a continuous map is nonnegative. -/
theorem l2Norm_nonneg (μ : Measure X) (u : C(X, E)) : 0 ≤ l2Norm μ u := Real.sqrt_nonneg _

/-- Squaring `l2Norm μ u` recovers `l2NormSq μ u`. -/
theorem l2Norm_sq_eq (μ : Measure X) (u : C(X, E)) : l2Norm μ u ^ 2 = l2NormSq μ u :=
  Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg ‖u x‖)
end ReverseBoundDefs

private lemma norm_const_continuousMap_eq {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [NormedAddCommGroup E] (c : E) : ‖ContinuousMap.const X c‖ = ‖c‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le (ContinuousMap.const X c) (norm_nonneg c)]
    intro _
    exact le_rfl
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    simpa using (ContinuousMap.const X c).norm_coe_le_norm x₀

section ReverseBound

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E]

/-- Reverse $L^2$-vs-$\sup$ squared bound on compact $X$:
$\int_X \lVert u(x) \rVert^2 \, d\mu \le \mu(X) \lVert u \rVert^2$. -/
theorem integral_norm_sq_le_toReal_univ_mul_norm_sq
    (μ : Measure X) [IsFiniteMeasure μ] (u : C(X, E)) :
    ∫ x, ‖u x‖ ^ 2 ∂μ ≤ (μ Set.univ).toReal * ‖u‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
    (u.continuous.norm.pow 2).integrable_of_compactSpace
  have hconst : Integrable (fun _ : X ↦ ‖u‖ ^ 2) μ :=
    continuous_const.integrable_of_compactSpace
  calc
    ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ∫ _ : X, ‖u‖ ^ 2 ∂μ :=
      integral_mono hint hconst fun x ↦
        pow_le_pow_left₀ (norm_nonneg (u x)) (u.norm_coe_le_norm x) 2
    _ = (μ Set.univ).toReal * ‖u‖ ^ 2 := by
      rw [integral_const, measureReal_def, smul_eq_mul]

/-- Unbundled continuous-function reverse $L^2$-vs-$\sup$ squared bound on compact $X$. -/
theorem integral_norm_sq_le_of_continuous
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    ∫ x, ‖f x‖ ^ 2 ∂μ ≤ (μ Set.univ).toReal * ‖ContinuousMap.mk f hf‖ ^ 2 :=
  integral_norm_sq_le_toReal_univ_mul_norm_sq μ (ContinuousMap.mk f hf)

/-- `l2NormSq` form of the reverse $L^2$-vs-$\sup$ squared bound. -/
theorem l2NormSq_le_toReal_univ_mul_norm_sq (μ : Measure X) [IsFiniteMeasure μ] (u : C(X, E)) :
    l2NormSq μ u ≤ (μ Set.univ).toReal * ‖u‖ ^ 2 :=
  integral_norm_sq_le_toReal_univ_mul_norm_sq μ u

/-- Square-root reverse $L^2$-vs-$\sup$ bound on compact $X$:
$\bigl(\int_X \lVert u(x) \rVert^2 \, d\mu\bigr)^{1/2} \le \sqrt{\mu(X)} \, \lVert u \rVert$. -/
theorem sqrt_integral_norm_sq_le (μ : Measure X) [IsFiniteMeasure μ] (u : C(X, E)) :
    Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ Real.sqrt (μ Set.univ).toReal * ‖u‖ := by
  calc
    Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ Real.sqrt ((μ Set.univ).toReal * ‖u‖ ^ 2) :=
      Real.sqrt_le_sqrt (integral_norm_sq_le_toReal_univ_mul_norm_sq μ u)
    _ = Real.sqrt (μ Set.univ).toReal * Real.sqrt (‖u‖ ^ 2) :=
      Real.sqrt_mul ENNReal.toReal_nonneg (‖u‖ ^ 2)
    _ = Real.sqrt (μ Set.univ).toReal * ‖u‖ := by rw [Real.sqrt_sq (norm_nonneg u)]

/-- Unbundled continuous-function square-root reverse $L^2$-vs-$\sup$ bound on compact $X$. -/
theorem sqrt_integral_norm_sq_le_of_continuous
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ Real.sqrt (μ Set.univ).toReal * ‖ContinuousMap.mk f hf‖ :=
  sqrt_integral_norm_sq_le μ (ContinuousMap.mk f hf)

/-- `l2Norm` form of the reverse $L^2$-vs-$\sup$ bound. -/
theorem l2Norm_le_sqrt_toReal_univ_mul_norm (μ : Measure X) [IsFiniteMeasure μ] (u : C(X, E)) :
    l2Norm μ u ≤ Real.sqrt (μ Set.univ).toReal * ‖u‖ :=
  sqrt_integral_norm_sq_le μ u

/-- On nonempty compact $X$, constant maps achieve equality in the squared $L^2$-vs-$\sup$ bound. -/
theorem integral_norm_sq_const [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] (c : E) :
    ∫ x, ‖(ContinuousMap.const X c) x‖ ^ 2 ∂μ =
      (μ Set.univ).toReal * ‖ContinuousMap.const X c‖ ^ 2 := by
  apply le_antisymm (integral_norm_sq_le_toReal_univ_mul_norm_sq μ (ContinuousMap.const X c))
  rw [norm_const_continuousMap_eq c]
  simp only [ContinuousMap.const_apply, integral_const, measureReal_def, smul_eq_mul, le_rfl]

/-- On nonempty compact $X$, constant maps achieve equality in the square-root bound. -/
theorem sqrt_integral_norm_sq_const [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] (c : E) :
    Real.sqrt (∫ x, ‖(ContinuousMap.const X c) x‖ ^ 2 ∂μ) =
      Real.sqrt (μ Set.univ).toReal * ‖ContinuousMap.const X c‖ := by
  rw [integral_norm_sq_const μ c, Real.sqrt_mul ENNReal.toReal_nonneg]
  rw [Real.sqrt_sq (norm_nonneg (ContinuousMap.const X c))]

/-- `l2Norm` equality on constant continuous maps over nonempty compact $X$. -/
theorem l2Norm_const [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] (c : E) :
    l2Norm μ (ContinuousMap.const X c) =
      Real.sqrt (μ Set.univ).toReal * ‖ContinuousMap.const X c‖ :=
  sqrt_integral_norm_sq_const μ c

/-- Under a probability measure $\mu(X) = 1$, $\int_X \lVert u(x) \rVert^2 \, d\mu \le
\lVert u \rVert^2$. -/
theorem integral_norm_sq_le_norm_sq_of_isProbabilityMeasure
    (μ : Measure X) [IsProbabilityMeasure μ] (u : C(X, E)) : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ ‖u‖ ^ 2 := by
  simpa [measure_univ] using integral_norm_sq_le_toReal_univ_mul_norm_sq μ u

/-- Under a probability measure $\mu(X) = 1$, $\lVert u \rVert_{L^2(\mu)} \le \lVert u \rVert$. -/
theorem sqrt_integral_norm_sq_le_norm_of_isProbabilityMeasure
    (μ : Measure X) [IsProbabilityMeasure μ] (u : C(X, E)) :
    Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ ‖u‖ := by
  simpa [measure_univ] using sqrt_integral_norm_sq_le μ u

/-- `l2Norm` contraction $\lVert u \rVert_{L^2(\mu)} \le \lVert u \rVert$ under a probability
measure. -/
theorem l2Norm_le_norm_of_isProbabilityMeasure
    (μ : Measure X) [IsProbabilityMeasure μ] (u : C(X, E)) : l2Norm μ u ≤ ‖u‖ :=
  sqrt_integral_norm_sq_le_norm_of_isProbabilityMeasure μ u

/-- Zero reverse log-distortion under a probability measure when $0 < \lVert u \rVert_{L^2}$. -/
theorem log_l2Norm_le_log_norm_of_isProbabilityMeasure
    (μ : Measure X) [IsProbabilityMeasure μ] (u : C(X, E)) (hu : 0 < l2Norm μ u) :
    Real.log (l2Norm μ u) ≤ Real.log ‖u‖ :=
  Real.log_le_log hu (l2Norm_le_norm_of_isProbabilityMeasure μ u)

/-- Nonzero constant sections have positive $L^2(\mu)$-norm and exact zero logarithmic distortion
under any probability measure on nonempty compact $X$. -/
theorem log_norm_sub_log_l2Norm_const_eq_zero [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] {c : E} (hc : c ≠ 0) :
    0 < l2Norm μ (ContinuousMap.const X c) ∧
      Real.log ‖ContinuousMap.const X c‖ - Real.log (l2Norm μ (ContinuousMap.const X c)) = 0 := by
  have hl2 : l2Norm μ (ContinuousMap.const X c) = ‖ContinuousMap.const X c‖ := by
    rw [l2Norm_const μ c]
    simp [measure_univ]
  refine ⟨?_, by rw [hl2, sub_self]⟩
  rw [hl2, norm_const_continuousMap_eq c]
  exact norm_pos_iff.mpr hc

end ReverseBound

/-! ### 2. Polynomial and Subexponential Bernstein–Markov Regimes -/

/-- Polynomial $L^2$-to-$\sup$ distortion regime: $1 \le C$ and $1 \le D(m) \le C (m + 1)^n$. -/
def HasPolySupDistortion (D : ℕ → ℝ) (C : ℝ) (n : ℕ) : Prop :=
  1 ≤ C ∧ ∀ m : ℕ, 1 ≤ D m ∧ D m ≤ C * ((m : ℝ) + 1) ^ n

/-- Unfolding simp iff for `HasPolySupDistortion`. -/
@[simp]
theorem hasPolySupDistortion_iff (D : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    HasPolySupDistortion D C n ↔
      1 ≤ C ∧ ∀ m : ℕ, 1 ≤ D m ∧ D m ≤ C * ((m : ℝ) + 1) ^ n := Iff.rfl

/-- Subexponential Bernstein–Markov property: $1 \le D(m)$ and $\frac{\log D(m)}{m} \to 0$. -/
def HasBernsteinMarkovProperty (D : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ D m) ∧ Tendsto (fun m : ℕ ↦ Real.log (D m) / (m : ℝ)) atTop (𝓝 0)

/-- Unfolding simp iff for `HasBernsteinMarkovProperty`. -/
@[simp]
theorem hasBernsteinMarkovProperty_iff (D : ℕ → ℝ) :
    HasBernsteinMarkovProperty D ↔
      (∀ m : ℕ, 1 ≤ D m) ∧ Tendsto (fun m : ℕ ↦ Real.log (D m) / (m : ℝ)) atTop (𝓝 0) := Iff.rfl

/-- Constant lower bound $1 \le C$ from `HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.one_le_const {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) : 1 ≤ C := hD.1

/-- Termwise lower bound $1 \le D(m)$ from `HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.one_le {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) (m : ℕ) : 1 ≤ D m := (hD.2 m).1

/-- Strict positivity $0 < D(m)$ from `HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.pos {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) (m : ℕ) : 0 < D m := lt_of_lt_of_le zero_lt_one (hD.one_le m)

/-- Polynomial upper bound $D(m) \le C (m + 1)^n$ from `HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.le_mul_pow {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) (m : ℕ) : D m ≤ C * ((m : ℝ) + 1) ^ n := (hD.2 m).2

/-- Nonnegativity $0 \le \log D(m)$ under `HasPolySupDistortion`. -/
theorem HasPolySupDistortion.log_nonneg {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) (m : ℕ) : 0 ≤ Real.log (D m) :=
  Real.log_nonneg (hD.one_le m)

/-- Logarithmic distortion bound $\log D(m) \le \log C + n \log(m + 1)$ under
`HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.log_le {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) (m : ℕ) :
    Real.log (D m) ≤ Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hD.one_le_const
  have hm : 0 < (m : ℝ) + 1 := by positivity
  calc
    Real.log (D m) ≤ Real.log (C * ((m : ℝ) + 1) ^ n) :=
      Real.log_le_log (hD.pos m) (hD.le_mul_pow m)
    _ = Real.log C + Real.log (((m : ℝ) + 1) ^ n) :=
      Real.log_mul (ne_of_gt hC) (ne_of_gt (pow_pos hm n))
    _ = Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1) := by rw [Real.log_pow]

/-- Termwise lower bound $1 \le D(m)$ from `HasBernsteinMarkovProperty D`. -/
theorem HasBernsteinMarkovProperty.one_le {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) (m : ℕ) : 1 ≤ D m := hD.1 m

/-- Strict positivity $0 < D(m)$ from `HasBernsteinMarkovProperty D`. -/
theorem HasBernsteinMarkovProperty.pos {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) (m : ℕ) : 0 < D m :=
  lt_of_lt_of_le zero_lt_one (hD.one_le m)

/-- Nonnegativity $0 \le \log D(m)$ from `HasBernsteinMarkovProperty D`. -/
theorem HasBernsteinMarkovProperty.log_nonneg {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) (m : ℕ) : 0 ≤ Real.log (D m) :=
  Real.log_nonneg (hD.one_le m)

/-- Subexponential limit $\frac{\log D(m)}{m} \to 0$ from `HasBernsteinMarkovProperty D`. -/
theorem HasBernsteinMarkovProperty.tendsto_log_div {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) :
    Tendsto (fun m : ℕ ↦ Real.log (D m) / (m : ℝ)) atTop (𝓝 0) := hD.2

/-- **$\varepsilon$-Uniform-Continuity Criterion** (Zhang 1995, Lemma 1.6; Yuan 2008, Lemma 2.5):
if $1 \le D(m)$ for all $m$ and $\forall \varepsilon > 0, \exists B_\varepsilon, \forall m,
\log D(m) \le m \varepsilon + B_\varepsilon$, then `HasBernsteinMarkovProperty D` holds. -/
theorem hasBernsteinMarkovProperty_of_forall_pos_log_le {D : ℕ → ℝ} (h1 : ∀ m : ℕ, 1 ≤ D m)
    (hub : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ m : ℕ, Real.log (D m) ≤ (m : ℝ) * ε + B) :
    HasBernsteinMarkovProperty D := by
  refine ⟨h1, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨B, hB⟩ := hub (δ / 2) (half_pos hδ)
  let B' : ℝ := max B 0
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * B' / δ))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm_ge : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm_pos : 0 < (m : ℝ) :=
    lt_of_lt_of_le (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left 1 _) hN)) hm_ge
  have hdiv_nonneg : 0 ≤ Real.log (D m) / (m : ℝ) :=
    div_nonneg (Real.log_nonneg (h1 m)) (le_of_lt hm_pos)
  have hB'_div : B' / (m : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hm_pos]
    have hm_bound : 2 * B' / δ < (m : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right 1 _) hN) hm_ge
    linarith [(div_lt_iff₀ hδ).mp hm_bound]
  have hdiv_lt : Real.log (D m) / (m : ℝ) < δ := by
    calc
      Real.log (D m) / (m : ℝ) ≤ ((m : ℝ) * (δ / 2) + B') / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hB m, le_max_left B 0]) (le_of_lt hm_pos)
      _ = δ / 2 + B' / (m : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ (δ / 2) (ne_of_gt hm_pos)]
      _ < δ := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  exact hdiv_lt

/-- Converse of Zhang's criterion: every `HasBernsteinMarkovProperty` sequence satisfies an
affine bound $\log D(m) \le m \varepsilon + B_\varepsilon$ for every $\varepsilon > 0$. -/
theorem HasBernsteinMarkovProperty.forall_pos_exists_log_le {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ m : ℕ, Real.log (D m) ≤ (m : ℝ) * ε + B := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hD.tendsto_log_div) ε hε
  let K : ℕ := max M 1
  refine ⟨∑ j ∈ Finset.range K, Real.log (D j), fun m ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range K, Real.log (D j) :=
    Finset.sum_nonneg fun j _ ↦ hD.log_nonneg j
  by_cases hmK : m < K
  · have hle_sum := Finset.single_le_sum (fun j _ ↦ hD.log_nonneg j) (Finset.mem_range.mpr hmK)
    linarith [mul_nonneg (Nat.cast_nonneg m) (le_of_lt hε)]
  · push Not at hmK
    have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hmK
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdist := hM m (le_trans (le_max_left M 1) hmK)
    rw [Real.dist_eq, sub_zero] at hdist
    have hdiv_le : Real.log (D m) / (m : ℝ) ≤ ε := le_of_lt (lt_of_le_of_lt (le_abs_self _) hdist)
    linarith [(div_le_iff₀ hm_pos).mp hdiv_le]

/-- Equivalence between `HasBernsteinMarkovProperty` and Zhang's $\varepsilon$-linear logarithmic
growth condition when $1 \le D(m)$ for all $m$. -/
theorem hasBernsteinMarkovProperty_iff_forall_pos_log_le {D : ℕ → ℝ} (h1 : ∀ m : ℕ, 1 ≤ D m) :
    HasBernsteinMarkovProperty D ↔
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ m : ℕ, Real.log (D m) ≤ (m : ℝ) * ε + B :=
  ⟨fun hD _ hε ↦ hD.forall_pos_exists_log_le hε, hasBernsteinMarkovProperty_of_forall_pos_log_le h1⟩

private lemma log_nat_add_one_le_mul_add {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ (m : ℝ) * s + (s - 1 - Real.log s) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hs hm)
  rw [Real.log_mul (ne_of_gt hs) (ne_of_gt hm)] at hlog
  linarith

/-- Every polynomial sup-distortion sequence satisfies `HasBernsteinMarkovProperty`. -/
theorem HasPolySupDistortion.hasBernsteinMarkovProperty {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) : HasBernsteinMarkovProperty D := by
  refine hasBernsteinMarkovProperty_of_forall_pos_log_le hD.one_le fun ε hε ↦ ?_
  let s : ℝ := ε / ((n : ℝ) + 1)
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < s := div_pos hε hn1
  refine ⟨Real.log C + (n : ℝ) * (s - 1 - Real.log s), fun m ↦ ?_⟩
  have hmul_n := mul_le_mul_of_nonneg_left (log_nat_add_one_le_mul_add hs m) (Nat.cast_nonneg n)
  have hns_le : (n : ℝ) * s ≤ ε := by
    calc
      (n : ℝ) * s ≤ ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (le_of_lt hs)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hn1)
  linarith [hD.log_le m, mul_le_mul_of_nonneg_left hns_le (Nat.cast_nonneg m)]

/-- Direct limit projection $\frac{\log D(m)}{m} \to 0$ from `HasPolySupDistortion D C n`. -/
theorem HasPolySupDistortion.tendsto_log_div {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) :
    Tendsto (fun m : ℕ ↦ Real.log (D m) / (m : ℝ)) atTop (𝓝 0) :=
  hD.hasBernsteinMarkovProperty.tendsto_log_div

/-! ### 3. Total Section-Space Determinant / Covolume Distortion & Volume Transfer -/

/-- Pure rank-weighted logarithmic distortion $\mathrm{rk}(m) \log D(m)$. -/
noncomputable def sectionLogDistortion (rk : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ) : ℝ :=
  (rk m : ℝ) * Real.log (D m)

/-- Unfolding simp lemma for `sectionLogDistortion`. -/
@[simp]
theorem sectionLogDistortion_apply (rk : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ) :
    sectionLogDistortion rk D m = (rk m : ℝ) * Real.log (D m) := rfl

/-- Total $N_m$-dimensional logarithmic ball-volume / covolume distortion
$\mathrm{rk}(m) \log\bigl(D(m) + \sqrt{\mathrm{rk}(m)}\bigr)$. -/
noncomputable def totalSpaceLogDistortion (rk : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ) : ℝ :=
  (rk m : ℝ) * Real.log (D m + (rk m : ℝ).sqrt)

/-- Unfolding simp lemma for `totalSpaceLogDistortion`. -/
@[simp]
theorem totalSpaceLogDistortion_apply (rk : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ) :
    totalSpaceLogDistortion rk D m = (rk m : ℝ) * Real.log (D m + (rk m : ℝ).sqrt) := rfl

/-- Whenever $1 \le D(m)$, $\mathrm{rk}(m)\log D(m) \le \mathrm{totalSpaceLogDistortion}(m)$. -/
theorem sectionLogDistortion_le_totalSpaceLogDistortion
    (rk : ℕ → ℕ) {D : ℕ → ℝ} {m : ℕ} (h1 : 1 ≤ D m) :
    (rk m : ℝ) * Real.log (D m) ≤ totalSpaceLogDistortion rk D m :=
  mul_le_mul_of_nonneg_left
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) (by linarith [Real.sqrt_nonneg (rk m : ℝ)]))
    (Nat.cast_nonneg (rk m))

private lemma nonneg_of_rk_pow_bound {rk : ℕ → ℕ} {d : ℕ} {A : ℝ}
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) : 0 ≤ A := by
  simpa using le_trans (Nat.cast_nonneg (rk 0)) (hrk 0)

/-- Explicit $O(m^d \log m)$ upper bound on $\mathrm{rk}(m) \log D(m)$ under
`HasPolySupDistortion D C n` and $\mathrm{rk}(m) \le A (m + 1)^d$. -/
theorem HasPolySupDistortion.mul_log_le_pow {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) (m : ℕ) :
    (rk m : ℝ) * Real.log (D m) ≤
      A * ((m : ℝ) + 1) ^ d * (Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1)) :=
  mul_le_mul (hrk m) (hD.log_le m) (hD.log_nonneg m)
    (mul_nonneg (nonneg_of_rk_pow_bound hrk) (by positivity))

/-- Explicit linear-rank ($d = 1$) $O(m \log m)$ upper bound on $\mathrm{rk}(m) \log D(m)$. -/
theorem HasPolySupDistortion.mul_log_le_linear {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1)) (m : ℕ) :
    (rk m : ℝ) * Real.log (D m) ≤
      A * ((m : ℝ) + 1) * (Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1)) := by
  have hrk1 : ∀ k : ℕ, (rk k : ℝ) ≤ A * ((k : ℝ) + 1) ^ 1 := fun k ↦ by simpa [pow_one] using hrk k
  simpa [pow_one] using hD.mul_log_le_pow 1 A hrk1 m

/-- Landau big-$O$ bound $\mathrm{rk}(m) \log D(m) = O(m^d \log m)$ as $m \to \infty$ for all
$d \in \mathbb{N}$ under `HasPolySupDistortion D C n` and $\mathrm{rk}(m) \le A (m + 1)^d$. -/
theorem HasPolySupDistortion.isBigO_mul_log_pow {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) :
    (fun m : ℕ ↦ (rk m : ℝ) * Real.log (D m)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ d * Real.log (m : ℝ)) := by
  have hA : 0 ≤ A := nonneg_of_rk_pow_bound hrk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := A * (2 ^ d : ℝ) * (Real.log C / Real.log 2 + 2 * (n : ℝ))
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_two hm2
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log zero_lt_two hm2
  have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlog2_pos hlogm_ge
  have hpow_le : ((m : ℝ) + 1) ^ d ≤ (2 ^ d : ℝ) * (m : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hlog_m1_le : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) := by
    have hsq := Real.log_le_log (by positivity) (by nlinarith : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at hsq
  have hdiv_nonneg : 0 ≤ Real.log C / Real.log 2 :=
    div_nonneg (Real.log_nonneg hD.one_le_const) (le_of_lt hlog2_pos)
  have hlogC_le : Real.log C ≤ Real.log C / Real.log 2 * Real.log (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlogm_ge hdiv_nonneg
    rwa [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1
  have hlog_tot :
      Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1) ≤
        (Real.log C / Real.log 2 + 2 * (n : ℝ)) * Real.log (m : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hlog_m1_le (Nat.cast_nonneg n)]
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg (rk m)) (hD.log_nonneg m)),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hm_pos) d) (le_of_lt hlogm_pos))]
  calc
    (rk m : ℝ) * Real.log (D m)
        ≤ A * ((m : ℝ) + 1) ^ d * (Real.log C + (n : ℝ) * Real.log ((m : ℝ) + 1)) :=
      hD.mul_log_le_pow d A hrk m
    _ ≤ A * ((2 ^ d : ℝ) * (m : ℝ) ^ d) *
          ((Real.log C / Real.log 2 + 2 * (n : ℝ)) * Real.log (m : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hA) hlog_tot
        (le_trans (hD.log_nonneg m) (hD.log_le m)) (mul_nonneg hA (by positivity))
    _ = K * ((m : ℝ) ^ d * Real.log (m : ℝ)) := by
      dsimp only [K]
      ring

/-- Landau big-$O$ bound $\mathrm{rk}(m) \log D(m) = O(m \log m)$ in the linear-rank regime. -/
theorem HasPolySupDistortion.isBigO_mul_log_linear {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1)) :
    (fun m : ℕ ↦ (rk m : ℝ) * Real.log (D m)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) := by
  have hrk1 : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ 1 := fun m ↦ by simpa [pow_one] using hrk m
  simpa [pow_one] using hD.isBigO_mul_log_pow 1 A hrk1

/-- General dimension-$d$ subexponential distortion theorem (Yuan 2008, Lemma 2.5): under ONLY
`HasBernsteinMarkovProperty D` and $\mathrm{rk}(m) \le A (m + 1)^d$,
$\lim_{m \to \infty} \frac{\mathrm{rk}(m) \log D(m)}{m^{d+1}} = 0$. -/
theorem HasBernsteinMarkovProperty.tendsto_mul_log_div_pow_succ {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) :
    Tendsto (fun m : ℕ ↦ (rk m : ℝ) * Real.log (D m) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
  have hA : 0 ≤ A := nonneg_of_rk_pow_bound hrk
  have hupper_lim :
      Tendsto (fun m : ℕ ↦ A * (2 ^ d : ℝ) * (Real.log (D m) / (m : ℝ))) atTop (𝓝 0) := by
    simpa using hD.tendsto_log_div.const_mul (A * (2 ^ d : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg (rk m)) (hD.log_nonneg m)) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
    have hpow_pos : 0 < (m : ℝ) ^ d := pow_pos hm_pos d
    have hpow_le : ((m : ℝ) + 1) ^ d ≤ (2 ^ d : ℝ) * (m : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hrk_le : (rk m : ℝ) ≤ A * (2 ^ d : ℝ) * (m : ℝ) ^ d := by
      have hmul := mul_le_mul_of_nonneg_left hpow_le hA
      linarith [hrk m]
    calc
      (rk m : ℝ) * Real.log (D m) / ((m : ℝ) ^ (d + 1))
          ≤ (A * (2 ^ d : ℝ) * (m : ℝ) ^ d * Real.log (D m)) / ((m : ℝ) ^ d * (m : ℝ)) := by
        rw [pow_succ]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrk_le (hD.log_nonneg m))
          (le_of_lt (mul_pos hpow_pos hm_pos))
      _ = A * (2 ^ d : ℝ) * (Real.log (D m) / (m : ℝ)) := by
        have hne : (m : ℝ) ^ d ≠ 0 := ne_of_gt hpow_pos
        field_simp [hne]

/-- Polynomial-regime dimension-$d$ corollary: $\frac{\mathrm{rk}(m) \log D(m)}{m^{d+1}} \to 0$. -/
theorem HasPolySupDistortion.tendsto_mul_log_div_pow_succ {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) :
    Tendsto (fun m : ℕ ↦ (rk m : ℝ) * Real.log (D m) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) :=
  hD.hasBernsteinMarkovProperty.tendsto_mul_log_div_pow_succ d A hrk

/-- Curve / linear-rank ($d = 1$) rescaled limit $\frac{\mathrm{rk}(m) \log D(m)}{m^2} \to 0$. -/
theorem HasPolySupDistortion.tendsto_mul_log_div_sq {D : ℕ → ℝ} {C : ℝ} {n : ℕ}
    (hD : HasPolySupDistortion D C n) {rk : ℕ → ℕ} (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ ↦ (rk m : ℝ) * Real.log (D m) / ((m : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hrk1 : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ 1 := fun m ↦ by simpa [pow_one] using hrk m
  exact hD.tendsto_mul_log_div_pow_succ 1 A hrk1

/-- Full covolume distortion asymptotic: under `HasBernsteinMarkovProperty D` and
$\mathrm{rk}(m) \le A (m + 1)^d$, $\frac{\mathrm{totalSpaceLogDistortion}(m)}{m^{d+1}} \to 0$. -/
theorem HasBernsteinMarkovProperty.tendsto_totalSpaceLogDistortion_div_pow_succ {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) :
    Tendsto (fun m : ℕ ↦ totalSpaceLogDistortion rk D m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
  have hA : 0 ≤ A := nonneg_of_rk_pow_bound hrk
  let R : ℕ → ℝ := fun m ↦ (A + 2) * ((m : ℝ) + 1) ^ d
  have hR_poly : HasPolySupDistortion R (A + 2) d := by
    refine ⟨by linarith, fun m ↦ ⟨?_, le_rfl⟩⟩
    have hp : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    nlinarith
  have hDeff_bm : HasBernsteinMarkovProperty (fun m ↦ D m + (rk m : ℝ).sqrt) := by
    refine ⟨fun m ↦ by linarith [hD.one_le m, Real.sqrt_nonneg (rk m : ℝ)], ?_⟩
    have hsum : Tendsto (fun m : ℕ ↦ Real.log (D m) / (m : ℝ) + Real.log (R m) / (m : ℝ))
        atTop (𝓝 0) := by simpa using hD.tendsto_log_div.add hR_poly.tendsto_log_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      exact div_nonneg
        (Real.log_nonneg (by linarith [hD.one_le m, Real.sqrt_nonneg (rk m : ℝ)]))
        (Nat.cast_nonneg m)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      have hsqrt_le : (rk m : ℝ).sqrt ≤ (rk m : ℝ) + 1 := by
        linarith [sq_nonneg ((rk m : ℝ).sqrt - 1 / 2), Real.sq_sqrt (Nat.cast_nonneg (rk m))]
      have hpow1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ d :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have h1_sqrt_le : 1 + (rk m : ℝ).sqrt ≤ R m := by
        dsimp only [R]
        nlinarith [hrk m]
      have hprod_bound : D m + (rk m : ℝ).sqrt ≤ D m * R m :=
        le_trans (by nlinarith [hD.one_le m, Real.sqrt_nonneg (rk m : ℝ)] :
            D m + (rk m : ℝ).sqrt ≤ D m * (1 + (rk m : ℝ).sqrt))
          (mul_le_mul_of_nonneg_left h1_sqrt_le (le_of_lt (hD.pos m)))
      have hlog_le : Real.log (D m + (rk m : ℝ).sqrt) ≤ Real.log (D m) + Real.log (R m) := by
        rw [← Real.log_mul (ne_of_gt (hD.pos m)) (ne_of_gt (hR_poly.pos m))]
        exact Real.log_le_log (by linarith [hD.pos m, Real.sqrt_nonneg (rk m : ℝ)]) hprod_bound
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg m)
  exact hDeff_bm.tendsto_mul_log_div_pow_succ d A hrk

private lemma eventually_le_add_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (huv : Tendsto (fun m : ℕ ↦ u m - v m) atTop (𝓝 0))
    {a ε : ℝ} (hε : 0 < ε) (ha : ∀ᶠ m in atTop, v m ≤ a) : ∀ᶠ m in atTop, u m ≤ a + ε := by
  filter_upwards [Metric.tendsto_nhds.mp huv ε hε, ha] with m hm hvm
  rw [Real.dist_eq, sub_zero] at hm
  linarith [le_of_lt (lt_of_le_of_lt (le_abs_self _) hm)]

private lemma csInf_eventually_le_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (huv : Tendsto (fun m : ℕ ↦ u m - v m) atTop (𝓝 0))
    (hbdd : BddBelow { a : ℝ | ∀ᶠ m in atTop, u m ≤ a })
    (hne : ({ b : ℝ | ∀ᶠ m in atTop, v m ≤ b }).Nonempty) :
    sInf { a : ℝ | ∀ᶠ m in atTop, u m ≤ a } ≤ sInf { b : ℝ | ∀ᶠ m in atTop, v m ≤ b } := by
  let Su : Set ℝ := { a : ℝ | ∀ᶠ m in atTop, u m ≤ a }
  let Sv : Set ℝ := { b : ℝ | ∀ᶠ m in atTop, v m ≤ b }
  change sInf Su ≤ sInf Sv
  by_contra hnot
  push Not at hnot
  let ε : ℝ := (sInf Su - sInf Sv) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hle_inf : sInf Su - ε ≤ sInf Sv := le_csInf hne fun b hb ↦ by
    linarith [csInf_le hbdd (eventually_le_add_of_tendsto_sub_zero huv hε hb)]
  dsimp only [ε] at hle_inf
  linarith

private lemma bddBelow_eventually_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (huv : Tendsto (fun m : ℕ ↦ u m - v m) atTop (𝓝 0))
    (hbdd : BddBelow { a : ℝ | ∀ᶠ m in atTop, u m ≤ a }) :
    BddBelow { b : ℝ | ∀ᶠ m in atTop, v m ≤ b } := by
  obtain ⟨L, hL⟩ := hbdd
  exact ⟨L - 1, fun b hb ↦ by
    linarith [hL (eventually_le_add_of_tendsto_sub_zero huv zero_lt_one hb)]⟩

private lemma limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (huv : Tendsto (fun m : ℕ ↦ u m - v m) atTop (𝓝 0)) : limsup u atTop = limsup v atTop := by
  have hvu : Tendsto (fun m : ℕ ↦ v m - u m) atTop (𝓝 0) := by simpa [neg_sub] using huv.neg
  rw [Filter.limsup_eq, Filter.limsup_eq]
  let Su : Set ℝ := { a : ℝ | ∀ᶠ m in atTop, u m ≤ a }
  let Sv : Set ℝ := { a : ℝ | ∀ᶠ m in atTop, v m ≤ a }
  change sInf Su = sInf Sv
  by_cases hne_u : Su.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne_u
    have hne_v : Sv.Nonempty := ⟨a₀ + 1, eventually_le_add_of_tendsto_sub_zero hvu zero_lt_one ha₀⟩
    by_cases hbdd_u : BddBelow Su
    · have hbdd_v : BddBelow Sv := bddBelow_eventually_le_of_tendsto_sub_zero huv hbdd_u
      exact le_antisymm
        (csInf_eventually_le_le_of_tendsto_sub_zero huv hbdd_u hne_v)
        (csInf_eventually_le_le_of_tendsto_sub_zero hvu hbdd_v ⟨a₀, ha₀⟩)
    · have hnbdd_v : ¬ BddBelow Sv := fun hbv ↦
        hbdd_u (bddBelow_eventually_le_of_tendsto_sub_zero hvu hbv)
      rw [Real.sInf_of_not_bddBelow hbdd_u, Real.sInf_of_not_bddBelow hnbdd_v]
  · have hne_v : ¬ Sv.Nonempty := fun ⟨b₀, hb₀⟩ ↦
      hne_u ⟨b₀ + 1, eventually_le_add_of_tendsto_sub_zero huv zero_lt_one hb₀⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne_u, Set.not_nonempty_iff_eq_empty.mp hne_v]

private lemma tendsto_sub_div_pow_succ_of_abs_le {E_seq hSup hL2 : ℕ → ℝ} {d : ℕ}
    (herr : Tendsto (fun m : ℕ ↦ E_seq m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0))
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ E_seq m) :
    Tendsto
      (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1)) - hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
  have hneg_err : Tendsto (fun m : ℕ ↦ -(E_seq m / ((m : ℝ) ^ (d + 1)))) atTop (𝓝 0) := by
    simpa using herr.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_err herr ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [← sub_div]
    have hdiv := div_le_div_of_nonneg_right
      (neg_le_of_abs_le (hdiff m)) (by positivity : 0 ≤ (m : ℝ) ^ (d + 1))
    rwa [neg_div] at hdiv
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (le_of_abs_le (hdiff m)) (by positivity)

private lemma tendsto_iff_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hsub : Tendsto (fun m : ℕ ↦ u m - v m) atTop (𝓝 0)) (L : ℝ) :
    Tendsto u atTop (𝓝 L) ↔ Tendsto v atTop (𝓝 L) := by
  constructor
  · intro hu
    have hv_eq : v = fun m ↦ u m - (u m - v m) := funext fun _ ↦ by ring
    rw [hv_eq]
    simpa using hu.sub hsub
  · intro hv
    have hu_eq : u = fun m ↦ v m + (u m - v m) := funext fun _ ↦ by ring
    rw [hu_eq]
    simpa using hv.add hsub

/-- Rescaled difference decay: $\frac{h_{\sup}(m)}{m^{d+1}} - \frac{h_{L^2}(m)}{m^{d+1}} \to 0$. -/
theorem HasBernsteinMarkovProperty.tendsto_sub_div_pow_succ_zero {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ (rk m : ℝ) * Real.log (D m)) :
    Tendsto
      (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1)) - hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) :=
  tendsto_sub_div_pow_succ_of_abs_le (hD.tendsto_mul_log_div_pow_succ d A hrk) hdiff

/-- **Rescaled Euler-Characteristic / Volume Limit Transfer**: $h_{\sup}(m)/m^{d+1}$ and
$h_{L^2}(m)/m^{d+1}$ share the exact same limit $L$. -/
theorem HasBernsteinMarkovProperty.tendsto_rescaled_iff {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ (rk m : ℝ) * Real.log (D m)) (L : ℝ) :
    Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) ↔
      Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) :=
  tendsto_iff_of_tendsto_sub_zero (hD.tendsto_sub_div_pow_succ_zero d A hrk hdiff) L

/-- **Rescaled Arithmetic Volume $\limsup$ Invariance**:
$\limsup_{m \to \infty} \frac{h_{\sup}(m)}{m^{d+1}} =
\limsup_{m \to \infty} \frac{h_{L^2}(m)}{m^{d+1}}$. -/
theorem HasBernsteinMarkovProperty.limsup_rescaled_eq {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ (rk m : ℝ) * Real.log (D m)) :
    limsup (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop =
      limsup (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop :=
  limsup_eq_of_tendsto_sub_zero (hD.tendsto_sub_div_pow_succ_zero d A hrk hdiff)

/-- Rescaled limit transfer under the full `totalSpaceLogDistortion` ball-covolume bound. -/
theorem HasBernsteinMarkovProperty.tendsto_rescaled_iff_of_totalSpaceLogDistortion {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ totalSpaceLogDistortion rk D m) (L : ℝ) :
    Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) ↔
      Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 L) :=
  tendsto_iff_of_tendsto_sub_zero
    (tendsto_sub_div_pow_succ_of_abs_le
      (hD.tendsto_totalSpaceLogDistortion_div_pow_succ d A hrk) hdiff) L

/-- Rescaled $\limsup$ equality under the full `totalSpaceLogDistortion` ball-covolume bound. -/
theorem HasBernsteinMarkovProperty.limsup_rescaled_eq_of_totalSpaceLogDistortion {D : ℕ → ℝ}
    (hD : HasBernsteinMarkovProperty D) {rk : ℕ → ℕ} (d : ℕ) (A : ℝ)
    (hrk : ∀ m : ℕ, (rk m : ℝ) ≤ A * ((m : ℝ) + 1) ^ d) {hSup hL2 : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, |hSup m - hL2 m| ≤ totalSpaceLogDistortion rk D m) :
    limsup (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop =
      limsup (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop :=
  limsup_eq_of_tendsto_sub_zero
    (tendsto_sub_div_pow_succ_of_abs_le
      (hD.tendsto_totalSpaceLogDistortion_div_pow_succ d A hrk) hdiff)

/-! ### 4. Concrete Non-Vacuity Witnesses and Exponential-Distortion Counterexample -/

/-- Classical $\mathbb{P}^1$ Fubini–Study Bergman peak distortion factor $D(m) = m + 1$. -/
def fubiniStudyP1Distortion (m : ℕ) : ℝ := (m : ℝ) + 1

/-- Unfolding simp lemma for `fubiniStudyP1Distortion`. -/
@[simp]
theorem fubiniStudyP1Distortion_apply (m : ℕ) : fubiniStudyP1Distortion m = (m : ℝ) + 1 := rfl

/-- Classical $\mathbb{P}^n$ Fubini–Study Bergman peak distortion factor
$D_n(m) = \binom{m + n}{n}$. -/
def fubiniStudyPnDistortion (n m : ℕ) : ℝ := (Nat.choose (m + n) n : ℝ)

/-- Unfolding simp lemma for `fubiniStudyPnDistortion`. -/
@[simp]
theorem fubiniStudyPnDistortion_apply (n m : ℕ) :
    fubiniStudyPnDistortion n m = (Nat.choose (m + n) n : ℝ) := rfl

/-- Trivial zero-distortion sequence $D(m) = 1$ satisfies `HasPolySupDistortion` with $(1, 0)$. -/
theorem hasPolySupDistortion_const_one : HasPolySupDistortion (fun _ ↦ (1 : ℝ)) 1 0 := by
  refine ⟨le_rfl, fun _ ↦ ⟨le_rfl, ?_⟩⟩
  norm_num

/-- Concrete producer 1 for `HasPolySupDistortion`: $\mathbb{P}^1$ Fubini–Study distortion
$D(m) = m + 1$ has parameters $(1, 1)$. -/
theorem hasPolySupDistortion_fubiniStudyP1 : HasPolySupDistortion fubiniStudyP1Distortion 1 1 := by
  refine ⟨le_rfl, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [fubiniStudyP1Distortion_apply]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [fubiniStudyP1Distortion_apply, pow_one, one_mul]

/-- Concrete producer 1 for `HasBernsteinMarkovProperty`: $\mathbb{P}^1$ Fubini–Study distortion. -/
theorem hasBernsteinMarkovProperty_fubiniStudyP1 :
    HasBernsteinMarkovProperty fubiniStudyP1Distortion :=
  hasPolySupDistortion_fubiniStudyP1.hasBernsteinMarkovProperty

private lemma nat_choose_add_le_pow (n : ℕ) : ∀ m : ℕ, Nat.choose (m + n) n ≤ (m + 1) ^ n := by
  induction n with
  | zero => exact fun _ ↦ by simp
  | succ k ihk =>
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have heq : m + 1 + (k + 1) = (m + (k + 1)) + 1 := by omega
      rw [heq, Nat.choose_succ_succ']
      change Nat.choose (m + (k + 1)) k + Nat.choose (m + (k + 1)) (k + 1) ≤ (m + 2) ^ (k + 1)
      have h1 : Nat.choose (m + (k + 1)) k ≤ (m + 2) ^ k := by
        rw [show m + (k + 1) = (m + 1) + k by omega]
        exact ihk (m + 1)
      have h2 : (m + 1) ^ (k + 1) ≤ (m + 1) * (m + 2) ^ k := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (by omega) k)
      have h3 : (m + 2) ^ k + (m + 1) * (m + 2) ^ k = (m + 2) ^ (k + 1) := by
        rw [pow_succ']
        ring
      omega

/-- Concrete producer 2 for `HasPolySupDistortion`: $\mathbb{P}^n$ Fubini–Study distortion
$D_n(m) = \binom{m + n}{n}$ has parameters $(1, n)$. -/
theorem hasPolySupDistortion_fubiniStudyPn (n : ℕ) :
    HasPolySupDistortion (fubiniStudyPnDistortion n) 1 n := by
  refine ⟨le_rfl, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [fubiniStudyPnDistortion_apply]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left n m)
  · rw [fubiniStudyPnDistortion_apply, one_mul]
    exact_mod_cast nat_choose_add_le_pow n m

/-- Concrete producer 2 for `HasBernsteinMarkovProperty`: $\mathbb{P}^n$ Fubini–Study distortion. -/
theorem hasBernsteinMarkovProperty_fubiniStudyPn (n : ℕ) :
    HasBernsteinMarkovProperty (fubiniStudyPnDistortion n) :=
  (hasPolySupDistortion_fubiniStudyPn n).hasBernsteinMarkovProperty

/-- Strictly subexponential Bernstein–Markov witness $D(m) = \exp(\sqrt{m})$. -/
noncomputable def subexpSqrtDistortion (m : ℕ) : ℝ := Real.exp (Real.sqrt (m : ℝ))

/-- Unfolding simp lemma for `subexpSqrtDistortion`. -/
@[simp]
theorem subexpSqrtDistortion_apply (m : ℕ) :
    subexpSqrtDistortion m = Real.exp (Real.sqrt (m : ℝ)) := rfl

/-- Concrete producer 3 for `HasBernsteinMarkovProperty`: $D(m) = \exp(\sqrt{m})$. -/
theorem hasBernsteinMarkovProperty_subexpSqrt :
    HasBernsteinMarkovProperty subexpSqrtDistortion := by
  refine hasBernsteinMarkovProperty_of_forall_pos_log_le
    (fun m ↦ Real.one_le_exp (Real.sqrt_nonneg (m : ℝ))) fun ε hε ↦ ?_
  refine ⟨1 / (4 * ε), fun m ↦ ?_⟩
  rw [subexpSqrtDistortion_apply, Real.log_exp]
  have hsq_nonneg : 0 ≤ (2 * ε * Real.sqrt (m : ℝ) - 1) ^ 2 := sq_nonneg _
  have hexpand :
      4 * ε * ((m : ℝ) * ε + 1 / (4 * ε) - Real.sqrt (m : ℝ)) =
        (2 * ε * Real.sqrt (m : ℝ) - 1) ^ 2 := by
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    field_simp [hε_ne]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]
  have hprod_nonneg : 0 ≤ 4 * ε * ((m : ℝ) * ε + 1 / (4 * ε) - Real.sqrt (m : ℝ)) := by
    rw [hexpand]
    exact hsq_nonneg
  linarith [nonneg_of_mul_nonneg_right hprod_nonneg (by positivity : 0 < 4 * ε)]

/-- Separation theorem: $D(m) = \exp(\sqrt{m})$ fails `HasPolySupDistortion` for ALL $(C, n)$. -/
theorem not_hasPolySupDistortion_subexpSqrt (C : ℝ) (n : ℕ) :
    ¬ HasPolySupDistortion subexpSqrtDistortion C n := by
  intro hpoly
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hpoly.one_le_const
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (C * (2 ^ n : ℝ) * ((2 * n + 1).factorial : ℝ)))
  have hk_pos : 0 < (k : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hk)
  have hk_gt : C * (2 ^ n : ℝ) * ((2 * n + 1).factorial : ℝ) < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hm_bound := hpoly.le_mul_pow (k ^ 2)
  rw [subexpSqrtDistortion_apply] at hm_bound
  have hsqrt_k : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (le_of_lt hk_pos)
  rw [hsqrt_k] at hm_bound
  have hpow_upper : C * (((k ^ 2 : ℕ) : ℝ) + 1) ^ n ≤ C * (2 ^ n : ℝ) * (k : ℝ) ^ (2 * n) := by
    have hk_sq_add : ((k ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ) ^ 2 := by
      push_cast
      nlinarith [lt_of_le_of_lt (le_max_left _ _) hk]
    calc
      C * (((k ^ 2 : ℕ) : ℝ) + 1) ^ n ≤ C * (2 * (k : ℝ) ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_sq_add n) (le_of_lt hC_pos)
      _ = C * (2 ^ n : ℝ) * (k : ℝ) ^ (2 * n) := by
        rw [mul_pow, ← pow_mul]
        ring
  have htaylor := Real.pow_div_factorial_le_exp (k : ℝ) (le_of_lt hk_pos) (2 * n + 1)
  have hcomb := le_trans htaylor (le_trans hm_bound hpow_upper)
  have hfac_pos : 0 < ((2 * n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * n + 1))
  have hmul_fac := (div_le_iff₀ hfac_pos).mp hcomb
  rw [pow_succ (k : ℝ) (2 * n)] at hmul_fac
  have hrew :
      C * (2 ^ n : ℝ) * (k : ℝ) ^ (2 * n) * ((2 * n + 1).factorial : ℝ) =
        (k : ℝ) ^ (2 * n) * (C * (2 ^ n : ℝ) * ((2 * n + 1).factorial : ℝ)) := by ring
  rw [hrew] at hmul_fac
  linarith [le_of_mul_le_mul_left hmul_fac (pow_pos hk_pos (2 * n))]

/-- Exponential distortion sequence $D_{\mathrm{bad}}(m) = \exp(c m)$. -/
noncomputable def expSupDistortion (c : ℝ) (m : ℕ) : ℝ := Real.exp (c * (m : ℝ))

/-- Unfolding simp lemma for `expSupDistortion`. -/
@[simp]
theorem expSupDistortion_apply (c : ℝ) (m : ℕ) :
    expSupDistortion c m = Real.exp (c * (m : ℝ)) := rfl

/-- For $c \ge 0$, `expSupDistortion c m` satisfies $1 \le D_{\mathrm{bad}}(m)$. -/
theorem one_le_expSupDistortion_of_nonneg (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    1 ≤ expSupDistortion c m := Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg m))

/-- **Sharpness Counterexample (Part 1)**: for $c > 0$, `expSupDistortion c` fails
`HasBernsteinMarkovProperty`. -/
theorem not_hasBernsteinMarkovProperty_expSupDistortion (c : ℝ) (hc : 0 < c) :
    ¬ HasBernsteinMarkovProperty (expSupDistortion c) := by
  intro hbm
  have hconst_c :
      Tendsto (fun m : ℕ ↦ Real.log (expSupDistortion c m) / (m : ℝ)) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [expSupDistortion_apply, Real.log_exp]
    exact (mul_div_cancel_right₀ c hm_ne).symm
  linarith [tendsto_nhds_unique hconst_c hbm.tendsto_log_div]

/-- **Sharpness Counterexample (Part 2)**: for `expSupDistortion c`, the rescaled distortion
$\frac{(m + 1)^d \log D_{\mathrm{bad}}(m)}{m^{d+1}}$ converges to $c$ ($\ne 0$ when $c > 0$). -/
theorem tendsto_rescaled_log_expSupDistortion (c : ℝ) (d : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (((m : ℝ) + 1) ^ d * Real.log (expSupDistortion c m)) / ((m : ℝ) ^ (d + 1)))
      atTop (𝓝 c) := by
  have h1_div : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmul : Tendsto (fun m : ℕ ↦ c * ((1 : ℝ) + 1 / (m : ℝ)) ^ d) atTop (𝓝 c) := by
    simpa using (h1_div.pow d).const_mul c
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expSupDistortion_apply, Real.log_exp]
  have hbase : (1 : ℝ) + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm_ne]
  rw [hbase, div_pow, pow_succ]
  field_simp [hm_ne]

/-- **Sharpness Counterexample (Part 3 — Rescaled Volume Shift)**: if $c > 0$ and
$h_{\sup}(m) = h_{L^2}(m) + (m + 1)^d \log D_{\mathrm{bad}}(m)$ with $h_{L^2}(m) / m^{d+1} \to V$,
then $h_{\sup}(m) / m^{d+1} \to V + c \ne V$. -/
theorem tendsto_rescaled_shifted_expSupDistortion (c V : ℝ) (hc : 0 < c) (d : ℕ)
    {hSup hL2 : ℕ → ℝ}
    (hshift : ∀ m : ℕ, hSup m = hL2 m + ((m : ℝ) + 1) ^ d * Real.log (expSupDistortion c m))
    (hL2_lim : Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 V)) :
    Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 (V + c)) ∧ V + c ≠ V := by
  refine ⟨?_, by linarith⟩
  refine (hL2_lim.add (tendsto_rescaled_log_expSupDistortion c d)).congr' ?_
  filter_upwards with m
  rw [hshift m, add_div]

end AlgebraicGeometry.Arakelov.BernsteinMarkov
