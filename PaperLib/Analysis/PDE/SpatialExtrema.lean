module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Spatial Extrema, Constantin–Escher Envelope Differentiation, and 1D Inequalities

One-dimensional spatial extremum analysis for periodic and vanishing-at-infinity profiles,
Constantin–Escher differentiation and Lipschitz/Rademacher regularity of running spatial
infimum/supremum envelopes, periodic mean-zero antiderivatives with sharp $L^\infty$–$L^1$,
$L^\infty$–$L^2$, and $L^\infty$–$L^4$ Poincaré estimates, interval $L^2$–$L^4$ and $L^3$–$L^4$
Hölder and cubic extremum bounds, and the whole-line $C^1$ Agmon inequality.

## Main definitions

* `PaperLib.PDE.spatialInf`, `PaperLib.PDE.spatialSup`, `PaperLib.PDE.spatialSupNorm`,
  `PaperLib.PDE.timeSpatialInf`, `PaperLib.PDE.timeSpatialSup`, `PaperLib.PDE.HasZeroPeriodMean`,
  `PaperLib.PDE.VanishesAtInfty`: global spatial extrema, envelopes, and boundary predicates.
* `PaperLib.PDE.zeroBasedPrimitive`, `PaperLib.PDE.periodicMeanZeroAntideriv`: zero-based
  and normalized periodic mean-zero antiderivatives.

## Main results

* `PaperLib.PDE.exists_isMinOn_of_periodic`, `PaperLib.PDE.exists_isMaxOn_of_periodic`,
  `PaperLib.PDE.exists_spatialInf_eq_of_periodic`,
  `PaperLib.PDE.exists_spatialSup_eq_of_periodic`,
  `PaperLib.PDE.bddBelow_range_of_periodic`, `PaperLib.PDE.bddAbove_range_of_periodic`,
  `PaperLib.PDE.bddAbove_abs_range_of_periodic`: periodic attainment and boundedness.
* `PaperLib.PDE.exists_spatialInf_eq_of_vanishesAtInfty_of_neg`,
  `PaperLib.PDE.exists_spatialInf_eq_of_vanishesAtInfty_of_spatialInf_neg`,
  `PaperLib.PDE.exists_spatialSup_eq_of_vanishesAtInfty_of_pos`,
  `PaperLib.PDE.exists_spatialSup_eq_of_vanishesAtInfty_of_spatialSup_pos`,
  `PaperLib.PDE.bddBelow_range_of_vanishesAtInfty`,
  `PaperLib.PDE.bddAbove_range_of_vanishesAtInfty`,
  `PaperLib.PDE.bddAbove_abs_range_of_vanishesAtInfty`: vanishing-at-infinity attainment & bounds.
* `PaperLib.PDE.deriv_eq_zero_of_isMin`, `PaperLib.PDE.deriv_eq_zero_of_isMax`,
  `PaperLib.PDE.exists_zero_of_hasZeroPeriodMean`,
  `PaperLib.PDE.spatialInf_nonpos_of_periodic_hasZeroPeriodMean`,
  `PaperLib.PDE.spatialSup_nonneg_of_periodic_hasZeroPeriodMean`: Fermat & zero-mean lemmas.
* `PaperLib.PDE.constantin_escher_min_deriv_eq`,
  `PaperLib.PDE.constantin_escher_min_deriv_eq_of_Ioo`,
  `PaperLib.PDE.constantin_escher_max_deriv_eq`,
  `PaperLib.PDE.constantin_escher_max_deriv_eq_of_Ioo`,
  `PaperLib.PDE.constantin_escher_timeSpatialInf_periodic`,
  `PaperLib.PDE.constantin_escher_timeSpatialSup_periodic`,
  `PaperLib.PDE.constantin_escher_timeSpatialInf_vanishesAtInfty`,
  `PaperLib.PDE.constantin_escher_timeSpatialSup_vanishesAtInfty`: Constantin–Escher envelope laws.
* `PaperLib.PDE.lipschitzOnWith_timeSpatialInf_of_deriv_le`,
  `PaperLib.PDE.lipschitzOnWith_timeSpatialSup_of_deriv_le`,
  `PaperLib.PDE.absolutelyContinuousOnInterval_timeSpatialInf_of_deriv_le`,
  `PaperLib.PDE.absolutelyContinuousOnInterval_timeSpatialSup_of_deriv_le`,
  `PaperLib.PDE.ae_differentiableAt_timeSpatialInf_of_deriv_le`,
  `PaperLib.PDE.ae_differentiableAt_timeSpatialSup_of_deriv_le`,
  `PaperLib.PDE.timeSpatialInf_regularity_of_deriv_le`,
  `PaperLib.PDE.timeSpatialSup_regularity_of_deriv_le`: Lipschitz, absolute continuity, and
  almost-everywhere Rademacher differentiability of spatial extremum envelopes.
* `PaperLib.PDE.abs_le_half_integral_abs_deriv_of_periodic_zeroMean`,
  `PaperLib.PDE.abs_periodicMeanZeroAntideriv_le_half_integral_abs`,
  `PaperLib.PDE.sq_le_quarter_mul_integral_deriv_sq_of_periodic_zeroMean`,
  `PaperLib.PDE.sq_le_quarter_mul_sqrt_integral_deriv_pow_four_of_periodic_zeroMean`: sharp
  periodic Poincaré inequalities.
* `PaperLib.PDE.sq_integral_sq_le_mul_integral_pow_four`,
  `PaperLib.PDE.abs_integral_cube_pow_four_le`,
  `PaperLib.PDE.spatialInf_mul_integral_sq_le_integral_cube`,
  `PaperLib.PDE.integral_cube_le_spatialSup_mul_integral_sq`: interval Hölder & cubic bounds.
* `PaperLib.PDE.integrable_abs_mul_deriv_of_sq_integrable`,
  `PaperLib.PDE.sq_le_integral_abs_mul_deriv_of_vanishesAtInfty`,
  `PaperLib.PDE.sq_le_half_add_integral_sq_of_vanishesAtInfty`,
  `PaperLib.PDE.sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_of_vanishesAtInfty`:
  whole-line 1D Agmon inequalities.

## References

* A. Constantin and J. Escher, *Wave breaking for nonlinear nonlocal shallow water equations*,
  Acta Math. **181** (1998), 229–243, DOI `10.1007/bf02392586`.
* A. Constantin and J. Escher, *Well-posedness, global existence, and blowup phenomena for a
  periodic quasi-linear hyperbolic equation*, Comm. Pure Appl. Math. **51** (1998), 475–504,
  DOI `10.1002/(sici)1097-0312(199805)51:5<475::aid-cpa2>3.0.co;2-5`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, DOI `10.1090/gsm/019`.
* H. Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011, DOI `10.1007/978-0-387-70914-7`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Set Filter Topology MeasureTheory

/-! ### Spatial extrema and periodic / vanishing-at-infinity predicates -/

section Definitions

/-- Global spatial infimum $\inf_{x \in \mathbb{R}} f(x)$ of a real-valued profile `f : ℝ → ℝ`. -/
def spatialInf (f : ℝ → ℝ) : ℝ := sInf (Set.range f)

@[grind =]
theorem spatialInf_def (f : ℝ → ℝ) : spatialInf f = sInf (Set.range f) := by rfl

/-- If the range of `f` is bounded below, then `spatialInf f ≤ f x` for every `x : ℝ`. -/
theorem spatialInf_le {f : ℝ → ℝ} (hbdd : BddBelow (Set.range f)) (x : ℝ) :
    spatialInf f ≤ f x := csInf_le hbdd ⟨x, rfl⟩

/-- Any global lower bound `c` for `f` satisfies `c ≤ spatialInf f`. -/
theorem le_spatialInf {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ spatialInf f :=
  le_csInf (Set.range_nonempty f) (Set.forall_mem_range.mpr h)

/-- Global spatial supremum $\sup_{x \in \mathbb{R}} f(x)$ of a real-valued profile `f : ℝ → ℝ`. -/
def spatialSup (f : ℝ → ℝ) : ℝ := sSup (Set.range f)

@[grind =]
theorem spatialSup_def (f : ℝ → ℝ) : spatialSup f = sSup (Set.range f) := by rfl

/-- If the range of `f` is bounded above, then `f x ≤ spatialSup f` for every `x : ℝ`. -/
theorem le_spatialSup {f : ℝ → ℝ} (hbdd : BddAbove (Set.range f)) (x : ℝ) :
    f x ≤ spatialSup f := le_csSup hbdd ⟨x, rfl⟩

/-- Any global upper bound `c` for `f` satisfies `spatialSup f ≤ c`. -/
theorem spatialSup_le {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : spatialSup f ≤ c :=
  csSup_le (Set.range_nonempty f) (Set.forall_mem_range.mpr h)

/-- Global spatial supremum norm $\sup_{x \in \mathbb{R}} |f(x)|$ of `f : ℝ → ℝ`. -/
def spatialSupNorm (f : ℝ → ℝ) : ℝ := sSup (Set.range fun x ↦ |f x|)

@[grind =]
theorem spatialSupNorm_def (f : ℝ → ℝ) :
    spatialSupNorm f = sSup (Set.range fun x ↦ |f x|) := by rfl

/-- If `x ↦ |f x|` is bounded above, then `|f x| ≤ spatialSupNorm f` for every `x : ℝ`. -/
theorem abs_le_spatialSupNorm {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x|)) (x : ℝ) :
    |f x| ≤ spatialSupNorm f := le_csSup hbdd ⟨x, rfl⟩

/-- The spatial supremum norm `spatialSupNorm f` is always nonnegative. -/
theorem spatialSupNorm_nonneg (f : ℝ → ℝ) : 0 ≤ spatialSupNorm f :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun x ↦ abs_nonneg (f x))

/-- Any global upper bound `c` for `|f|` satisfies `spatialSupNorm f ≤ c`. -/
theorem spatialSupNorm_le {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    spatialSupNorm f ≤ c := csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)

/-- Time-dependent spatial infimum envelope $t \mapsto \inf_{x \in \mathbb{R}} u(t, x)$. -/
def timeSpatialInf (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := spatialInf (u t)

@[grind =]
theorem timeSpatialInf_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    timeSpatialInf u t = spatialInf (u t) := by rfl

/-- Time-dependent spatial supremum envelope $t \mapsto \sup_{x \in \mathbb{R}} u(t, x)$. -/
def timeSpatialSup (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := spatialSup (u t)

@[grind =]
theorem timeSpatialSup_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    timeSpatialSup u t = spatialSup (u t) := by rfl

/-- Predicate stating that `f : ℝ → ℝ` is interval-integrable on `[0, L]` with zero integral over
the period interval `[0, L]`. -/
def HasZeroPeriodMean (L : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 L ∧ ∫ x in (0 : ℝ)..L, f x = 0

@[grind =]
theorem hasZeroPeriodMean_def (L : ℝ) (f : ℝ → ℝ) :
    HasZeroPeriodMean L f ↔ IntervalIntegrable f volume 0 L ∧ ∫ x in (0 : ℝ)..L, f x = 0 :=
  Iff.rfl

theorem HasZeroPeriodMean.intervalIntegrable {L : ℝ} {f : ℝ → ℝ} (h : HasZeroPeriodMean L f) :
    IntervalIntegrable f volume 0 L := h.1

theorem HasZeroPeriodMean.integral_eq_zero {L : ℝ} {f : ℝ → ℝ} (h : HasZeroPeriodMean L f) :
    ∫ x in (0 : ℝ)..L, f x = 0 := h.2

/-- Predicate stating that `f : ℝ → ℝ` tends to `0` at both $+\infty$ and $-\infty$. -/
def VanishesAtInfty (f : ℝ → ℝ) : Prop :=
  Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0)

@[grind =]
theorem vanishesAtInfty_def (f : ℝ → ℝ) :
    VanishesAtInfty f ↔ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := Iff.rfl

end Definitions

/-! ### Attainment of extrema and Fermat critical points -/

section Attainment

/-- Any `x : ℝ` can be shifted by an integer multiple of `L > 0` into `[x₀, x₀ + L]`. -/
private lemma periodic_exists_mem_Icc_shift {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (x₀ x : ℝ) :
    ∃ y ∈ Icc x₀ (x₀ + L), f y = f x := by
  let k : ℤ := ⌊(x - x₀) / L⌋
  refine ⟨x - (k : ℝ) * L, ⟨?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ hL).mp (Int.floor_le ((x - x₀) / L))]
  · linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x - x₀) / L))]
  · conv_rhs => rw [show x = (x - (k : ℝ) * L) + (k : ℝ) * L by ring]
    simpa [mul_comm] using (hper.int_mul k (x - (k : ℝ) * L)).symm

/-- From `VanishesAtInfty f` and `ε > 0`, extract `R ≥ c` so that `|f x| < ε` outside `[-R, R]`. -/
private lemma vanishesAtInfty_eventually_abs_lt {f : ℝ → ℝ}
    (hvan : VanishesAtInfty f) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ R ≥ c, ∀ x, x ∉ Icc (-R) R → |f x| < ε := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hvan.1 ε hε)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hvan.2 ε hε)
  let R : ℝ := max (max R₁ (-R₂)) c
  refine ⟨R, le_max_right _ _, fun x hx ↦ ?_⟩
  simp only [mem_Icc, not_and_or, not_le] at hx
  have h1 : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : -R₂ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hx with hlt | hgt
  · simpa [Real.dist_eq] using hR₂ x (by linarith)
  · simpa [Real.dist_eq] using hR₁ x (by linarith)

/-- A continuous `L`-periodic function (`L > 0`) attains its global minimum on `[0, L]`. -/
theorem exists_isMinOn_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, f x₀ = spatialInf f ∧ ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hcont.continuousOn
  have hglobal : ∀ x, f x₀ ≤ f x := fun x ↦ by
    obtain ⟨y, hy, hfy⟩ := periodic_exists_mem_Icc_shift hL hper 0 x
    rw [zero_add] at hy; rw [← hfy]; exact hmin hy
  refine ⟨x₀, hx₀, le_antisymm (le_spatialInf hglobal)
    (spatialInf_le ⟨f x₀, Set.forall_mem_range.mpr hglobal⟩ x₀), hglobal⟩

/-- A continuous `L`-periodic function (`L > 0`) attains its global maximum on `[0, L]`. -/
theorem exists_isMaxOn_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, f x₀ = spatialSup f ∧ ∀ x, f x ≤ f x₀ := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hcont.continuousOn
  have hglobal : ∀ x, f x ≤ f x₀ := fun x ↦ by
    obtain ⟨y, hy, hfy⟩ := periodic_exists_mem_Icc_shift hL hper 0 x
    rw [zero_add] at hy; rw [← hfy]; exact hmax hy
  refine ⟨x₀, hx₀, le_antisymm
    (le_spatialSup ⟨f x₀, Set.forall_mem_range.mpr hglobal⟩ x₀) (spatialSup_le hglobal), hglobal⟩

/-- A continuous `L`-periodic function (`L > 0`) attains `spatialInf f` on `ℝ`. -/
theorem exists_spatialInf_eq_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    ∃ x₀, f x₀ = spatialInf f ∧ ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, _, hEq, hmin⟩ := exists_isMinOn_of_periodic hL hper hcont; exact ⟨x₀, hEq, hmin⟩

/-- A continuous `L`-periodic function (`L > 0`) attains `spatialSup f` on `ℝ`. -/
theorem exists_spatialSup_eq_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    ∃ x₀, f x₀ = spatialSup f ∧ ∀ x, f x ≤ f x₀ := by
  obtain ⟨x₀, _, hEq, hmax⟩ := exists_isMaxOn_of_periodic hL hper hcont; exact ⟨x₀, hEq, hmax⟩

/-- The range of a continuous `L`-periodic function (`L > 0`) is bounded below. -/
theorem bddBelow_range_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    BddBelow (Set.range f) := by
  obtain ⟨x₀, _, hmin⟩ := exists_spatialInf_eq_of_periodic hL hper hcont
  exact ⟨f x₀, Set.forall_mem_range.mpr hmin⟩

/-- The range of a continuous `L`-periodic function (`L > 0`) is bounded above. -/
theorem bddAbove_range_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    BddAbove (Set.range f) := by
  obtain ⟨x₀, _, hmax⟩ := exists_spatialSup_eq_of_periodic hL hper hcont
  exact ⟨f x₀, Set.forall_mem_range.mpr hmax⟩

/-- The range of `x ↦ |f x|` is bounded above for a continuous `L`-periodic function (`L > 0`). -/
theorem bddAbove_abs_range_of_periodic {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    BddAbove (Set.range fun x ↦ |f x|) :=
  bddAbove_range_of_periodic hL (fun x ↦ congrArg abs (hper x)) hcont.abs

/-- A continuous function vanishing at $\pm \infty$ has globally bounded absolute value. -/
theorem bddAbove_abs_range_of_vanishesAtInfty {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) :
    BddAbove (Set.range fun x ↦ |f x|) := by
  obtain ⟨R, hR0, hR⟩ := vanishesAtInfty_eventually_abs_lt hvan one_pos 0
  obtain ⟨x₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.abs.continuousOn
  refine ⟨max |f x₀| 1, Set.forall_mem_range.mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact le_trans (hmax hx) (le_max_left _ _)
  · exact le_trans (hR x hx).le (le_max_right _ _)

/-- The range of a continuous function vanishing at $\pm \infty$ is bounded below. -/
theorem bddBelow_range_of_vanishesAtInfty {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) : BddBelow (Set.range f) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_range_of_vanishesAtInfty hcont hvan
  exact ⟨-M, Set.forall_mem_range.mpr fun x ↦ (abs_le.mp (hM ⟨x, rfl⟩)).1⟩

/-- The range of a continuous function vanishing at $\pm \infty$ is bounded above. -/
theorem bddAbove_range_of_vanishesAtInfty {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) : BddAbove (Set.range f) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_range_of_vanishesAtInfty hcont hvan
  exact ⟨M, Set.forall_mem_range.mpr fun x ↦ (abs_le.mp (hM ⟨x, rfl⟩)).2⟩

/-- A continuous function vanishing at $\pm \infty$ that takes a strictly negative value attains
its global minimum `spatialInf f` on `ℝ`. -/
theorem exists_spatialInf_eq_of_vanishesAtInfty_of_neg {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) (hneg : ∃ x, f x < 0) :
    ∃ x₀, f x₀ = spatialInf f ∧ ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₁, hx₁⟩ := hneg
  obtain ⟨R, hRx₁, hR⟩ := vanishesAtInfty_eventually_abs_lt hvan (by linarith : 0 < -f x₁ / 2) |x₁|
  have hR0 : 0 ≤ R := le_trans (abs_nonneg x₁) hRx₁
  obtain ⟨x₀, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : -R ≤ R)) hcont.continuousOn
  have hfx₀_le : f x₀ ≤ f x₁ := hmin (abs_le.mp hRx₁)
  have hglobal : ∀ x, f x₀ ≤ f x := fun x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · exact hmin hx
    · linarith [(abs_lt.mp (hR x hx)).1]
  refine ⟨x₀, le_antisymm (le_spatialInf hglobal)
    (spatialInf_le ⟨f x₀, Set.forall_mem_range.mpr hglobal⟩ x₀), hglobal⟩

/-- Variant of `exists_spatialInf_eq_of_vanishesAtInfty_of_neg` assuming `spatialInf f < 0`. -/
theorem exists_spatialInf_eq_of_vanishesAtInfty_of_spatialInf_neg {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) (hinf : spatialInf f < 0) :
    ∃ x₀, f x₀ = spatialInf f ∧ ∀ x, f x₀ ≤ f x := by
  have hneg : ∃ x, f x < 0 := by
    by_contra h; push Not at h; linarith [le_spatialInf h]
  exact exists_spatialInf_eq_of_vanishesAtInfty_of_neg hcont hvan hneg

/-- A continuous function vanishing at $\pm \infty$ that takes a strictly positive value attains
its global maximum `spatialSup f` on `ℝ`. -/
theorem exists_spatialSup_eq_of_vanishesAtInfty_of_pos {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) (hpos : ∃ x, 0 < f x) :
    ∃ x₀, f x₀ = spatialSup f ∧ ∀ x, f x ≤ f x₀ := by
  have hvan_neg : VanishesAtInfty (fun x ↦ -f x) :=
    ⟨by simpa using hvan.1.neg, by simpa using hvan.2.neg⟩
  obtain ⟨x₁, hx₁⟩ := hpos
  obtain ⟨x₀, _, hmin⟩ :=
    exists_spatialInf_eq_of_vanishesAtInfty_of_neg hcont.neg hvan_neg ⟨x₁, neg_lt_zero.mpr hx₁⟩
  have hglobal : ∀ x, f x ≤ f x₀ := fun x ↦ neg_le_neg_iff.mp (hmin x)
  refine ⟨x₀, le_antisymm
    (le_spatialSup ⟨f x₀, Set.forall_mem_range.mpr hglobal⟩ x₀) (spatialSup_le hglobal), hglobal⟩

/-- Variant of `exists_spatialSup_eq_of_vanishesAtInfty_of_pos` assuming `0 < spatialSup f`. -/
theorem exists_spatialSup_eq_of_vanishesAtInfty_of_spatialSup_pos {f : ℝ → ℝ}
    (hcont : Continuous f) (hvan : VanishesAtInfty f) (hsup : 0 < spatialSup f) :
    ∃ x₀, f x₀ = spatialSup f ∧ ∀ x, f x ≤ f x₀ := by
  have hpos : ∃ x, 0 < f x := by
    by_contra h; push Not at h; linarith [spatialSup_le h]
  exact exists_spatialSup_eq_of_vanishesAtInfty_of_pos hcont hvan hpos

/-- Fermat's critical-point condition at a global minimum on `ℝ`. -/
theorem deriv_eq_zero_of_isMin {f : ℝ → ℝ} {d x₀ : ℝ}
    (hd : HasDerivAt f d x₀) (hmin : ∀ x, f x₀ ≤ f x) : d = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin) hd

/-- Fermat's critical-point condition at a global maximum on `ℝ`. -/
theorem deriv_eq_zero_of_isMax {f : ℝ → ℝ} {d x₀ : ℝ}
    (hd : HasDerivAt f d x₀) (hmax : ∀ x, f x ≤ f x₀) : d = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hd

/-- A continuous function with zero integral over `[0, L]` (`L > 0`) vanishes on `[0, L]`. -/
theorem exists_zero_of_hasZeroPeriodMean {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hcont : Continuous f) (hmean : HasZeroPeriodMean L f) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, f x₀ = 0 := by
  obtain ⟨x_min, hx_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hcont.continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hcont.continuousOn
  have hmin_le : f x_min ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hL.le intervalIntegrable_const
      (hcont.intervalIntegrable 0 L) fun x hx ↦ hmin hx
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hmean.2] at hmono; nlinarith
  have hmax_ge : 0 ≤ f x_max := by
    by_contra hneg; push Not at hneg
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hL.le
      (hcont.intervalIntegrable 0 L) intervalIntegrable_const fun x hx ↦ hmax hx
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hmean.2] at hmono; nlinarith
  have hsub : uIcc x_min x_max ⊆ Icc 0 L := uIcc_subset_Icc hx_min hx_max
  obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_uIcc (a := x_min) (b := x_max)
    (hcont.continuousOn.mono hsub) (mem_uIcc_of_le hmin_le hmax_ge)
  exact ⟨x₀, hsub hx₀, hfx₀⟩

/-- A continuous `L`-periodic (`L > 0`) zero-mean function has nonpositive global infimum. -/
theorem spatialInf_nonpos_of_periodic_hasZeroPeriodMean {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f)
    (hmean : HasZeroPeriodMean L f) : spatialInf f ≤ 0 := by
  obtain ⟨x₀, _, hx₀⟩ := exists_zero_of_hasZeroPeriodMean hL hcont hmean
  exact (spatialInf_le (bddBelow_range_of_periodic hL hper hcont) x₀).trans_eq hx₀

/-- A continuous `L`-periodic (`L > 0`) zero-mean function has nonnegative global supremum. -/
theorem spatialSup_nonneg_of_periodic_hasZeroPeriodMean {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f)
    (hmean : HasZeroPeriodMean L f) : 0 ≤ spatialSup f := by
  obtain ⟨x₀, _, hx₀⟩ := exists_zero_of_hasZeroPeriodMean hL hcont hmean
  exact hx₀.symm.trans_le (le_spatialSup (bddAbove_range_of_periodic hL hper hcont) x₀)

end Attainment

/-! ### Constantin–Escher envelope derivative theorems -/

section ConstantinEscher

/-- Constantin–Escher lower-envelope derivative identity: if `m(s) ≤ u(s, x₀)` near `t` with
equality `m(t) = u(t, x₀)`, then any derivatives of `m` and `s ↦ u(s, x₀)` at `t` agree. -/
theorem constantin_escher_min_deriv_eq {u : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {t x₀ dm du : ℝ}
    (hm : HasDerivAt m dm t) (hu : HasDerivAt (fun s ↦ u s x₀) du t)
    (hle : ∀ᶠ s in 𝓝 t, m s ≤ u s x₀) (heq : m t = u t x₀) : dm = du := by
  have hmin : IsLocalMin (fun s ↦ u s x₀ - m s) t := by
    filter_upwards [hle] with s hs; linarith
  linarith [hmin.hasDerivAt_eq_zero (hu.sub hm)]

/-- Open-interval variant of `constantin_escher_min_deriv_eq` on `Ioo a b`. -/
theorem constantin_escher_min_deriv_eq_of_Ioo {u : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    {a b t x₀ dm du : ℝ} (ht : t ∈ Ioo a b)
    (hm : HasDerivAt m dm t) (hu : HasDerivAt (fun s ↦ u s x₀) du t)
    (hle : ∀ s ∈ Ioo a b, m s ≤ u s x₀) (heq : m t = u t x₀) : dm = du :=
  constantin_escher_min_deriv_eq hm hu
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hle) heq

/-- Constantin–Escher upper-envelope derivative identity: if `u(s, x₀) ≤ M(s)` near `t` with
equality `M(t) = u(t, x₀)`, then any derivatives of `M` and `s ↦ u(s, x₀)` at `t` agree. -/
theorem constantin_escher_max_deriv_eq {u : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {t x₀ dM du : ℝ}
    (hM : HasDerivAt M dM t) (hu : HasDerivAt (fun s ↦ u s x₀) du t)
    (hle : ∀ᶠ s in 𝓝 t, u s x₀ ≤ M s) (heq : M t = u t x₀) : dM = du := by
  have hmin : IsLocalMin (fun s ↦ M s - u s x₀) t := by
    filter_upwards [hle] with s hs; linarith
  linarith [hmin.hasDerivAt_eq_zero (hM.sub hu)]

/-- Open-interval variant of `constantin_escher_max_deriv_eq` on `Ioo a b`. -/
theorem constantin_escher_max_deriv_eq_of_Ioo {u : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {a b t x₀ dM du : ℝ} (ht : t ∈ Ioo a b)
    (hM : HasDerivAt M dM t) (hu : HasDerivAt (fun s ↦ u s x₀) du t)
    (hle : ∀ s ∈ Ioo a b, u s x₀ ≤ M s) (heq : M t = u t x₀) : dM = du :=
  constantin_escher_max_deriv_eq hM hu
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hle) heq

/-- Constantin–Escher theorem for `timeSpatialInf u` of a periodic profile `u t`. -/
theorem constantin_escher_timeSpatialInf_periodic {u : ℝ → ℝ → ℝ} {ux ut : ℝ → ℝ}
    {L t dm : ℝ} (hL : 0 < L) (hper : Function.Periodic (u t) L)
    (hbdd : ∀ᶠ s in 𝓝 t, BddBelow (Set.range (u s)))
    (hdm : HasDerivAt (timeSpatialInf u) dm t)
    (hux : ∀ x, HasDerivAt (u t) (ux x) x)
    (hut : ∀ x, HasDerivAt (fun s ↦ u s x) (ut x) t) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, timeSpatialInf u t = u t x₀ ∧ ux x₀ = 0 ∧ dm = ut x₀ := by
  have hcont : Continuous (u t) := continuous_iff_continuousAt.mpr fun x ↦ (hux x).continuousAt
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_isMinOn_of_periodic hL hper hcont
  have hteq : timeSpatialInf u t = u t x₀ := (timeSpatialInf_apply u t).trans heq.symm
  refine ⟨x₀, hx₀, hteq, deriv_eq_zero_of_isMin (hux x₀) hmin, ?_⟩
  refine constantin_escher_min_deriv_eq hdm (hut x₀) ?_ hteq
  filter_upwards [hbdd] with s hs; rw [timeSpatialInf_apply]; exact spatialInf_le hs x₀

/-- Constantin–Escher theorem for `timeSpatialSup u` of a periodic profile `u t`. -/
theorem constantin_escher_timeSpatialSup_periodic {u : ℝ → ℝ → ℝ} {ux ut : ℝ → ℝ}
    {L t dM : ℝ} (hL : 0 < L) (hper : Function.Periodic (u t) L)
    (hbdd : ∀ᶠ s in 𝓝 t, BddAbove (Set.range (u s)))
    (hdM : HasDerivAt (timeSpatialSup u) dM t)
    (hux : ∀ x, HasDerivAt (u t) (ux x) x)
    (hut : ∀ x, HasDerivAt (fun s ↦ u s x) (ut x) t) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, timeSpatialSup u t = u t x₀ ∧ ux x₀ = 0 ∧ dM = ut x₀ := by
  have hcont : Continuous (u t) := continuous_iff_continuousAt.mpr fun x ↦ (hux x).continuousAt
  obtain ⟨x₀, hx₀, heq, hmax⟩ := exists_isMaxOn_of_periodic hL hper hcont
  have hteq : timeSpatialSup u t = u t x₀ := (timeSpatialSup_apply u t).trans heq.symm
  refine ⟨x₀, hx₀, hteq, deriv_eq_zero_of_isMax (hux x₀) hmax, ?_⟩
  refine constantin_escher_max_deriv_eq hdM (hut x₀) ?_ hteq
  filter_upwards [hbdd] with s hs; rw [timeSpatialSup_apply]; exact le_spatialSup hs x₀

/-- Constantin–Escher theorem for `timeSpatialInf u` when `u t` vanishes at $\pm \infty$ and
takes a negative value. -/
theorem constantin_escher_timeSpatialInf_vanishesAtInfty {u : ℝ → ℝ → ℝ} {ux ut : ℝ → ℝ}
    {t dm : ℝ} (hvan : VanishesAtInfty (u t)) (hneg : ∃ x, u t x < 0)
    (hbdd : ∀ᶠ s in 𝓝 t, BddBelow (Set.range (u s)))
    (hdm : HasDerivAt (timeSpatialInf u) dm t)
    (hux : ∀ x, HasDerivAt (u t) (ux x) x)
    (hut : ∀ x, HasDerivAt (fun s ↦ u s x) (ut x) t) :
    ∃ x₀, timeSpatialInf u t = u t x₀ ∧ ux x₀ = 0 ∧ dm = ut x₀ := by
  have hcont : Continuous (u t) := continuous_iff_continuousAt.mpr fun x ↦ (hux x).continuousAt
  obtain ⟨x₀, heq, hmin⟩ := exists_spatialInf_eq_of_vanishesAtInfty_of_neg hcont hvan hneg
  have hteq : timeSpatialInf u t = u t x₀ := (timeSpatialInf_apply u t).trans heq.symm
  refine ⟨x₀, hteq, deriv_eq_zero_of_isMin (hux x₀) hmin, ?_⟩
  refine constantin_escher_min_deriv_eq hdm (hut x₀) ?_ hteq
  filter_upwards [hbdd] with s hs; rw [timeSpatialInf_apply]; exact spatialInf_le hs x₀

/-- Constantin–Escher theorem for `timeSpatialSup u` when `u t` vanishes at $\pm \infty$ and
takes a positive value. -/
theorem constantin_escher_timeSpatialSup_vanishesAtInfty {u : ℝ → ℝ → ℝ} {ux ut : ℝ → ℝ}
    {t dM : ℝ} (hvan : VanishesAtInfty (u t)) (hpos : ∃ x, 0 < u t x)
    (hbdd : ∀ᶠ s in 𝓝 t, BddAbove (Set.range (u s)))
    (hdM : HasDerivAt (timeSpatialSup u) dM t)
    (hux : ∀ x, HasDerivAt (u t) (ux x) x)
    (hut : ∀ x, HasDerivAt (fun s ↦ u s x) (ut x) t) :
    ∃ x₀, timeSpatialSup u t = u t x₀ ∧ ux x₀ = 0 ∧ dM = ut x₀ := by
  have hcont : Continuous (u t) := continuous_iff_continuousAt.mpr fun x ↦ (hux x).continuousAt
  obtain ⟨x₀, heq, hmax⟩ := exists_spatialSup_eq_of_vanishesAtInfty_of_pos hcont hvan hpos
  have hteq : timeSpatialSup u t = u t x₀ := (timeSpatialSup_apply u t).trans heq.symm
  refine ⟨x₀, hteq, deriv_eq_zero_of_isMax (hux x₀) hmax, ?_⟩
  refine constantin_escher_max_deriv_eq hdM (hut x₀) ?_ hteq
  filter_upwards [hbdd] with s hs; rw [timeSpatialSup_apply]; exact le_spatialSup hs x₀

/-- Mean-value increment bound on `uIcc a b` for `s ↦ u s x` with `|∂_t u| ≤ L`. -/
private lemma abs_sub_le_of_deriv_le_uIcc {u ut : ℝ → ℝ → ℝ} {a b L : ℝ}
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L)
    {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) (x : ℝ) :
    |u t x - u s x| ≤ L * |t - s| := by
  simpa [Real.norm_eq_abs] using
    (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hut x r hr).hasDerivWithinAt)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hbound x r hr) hs ht

/-- Uniform-in-space time-derivative bound implies `L`-Lipschitz regularity of `timeSpatialInf u`
on `uIcc a b`. -/
theorem lipschitzOnWith_timeSpatialInf_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddBelow (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    LipschitzOnWith L.toNNReal (timeSpatialInf u) (uIcc a b) := by
  have hle : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      timeSpatialInf u s - L * |t - s| ≤ timeSpatialInf u t := fun s hs t ht ↦ by
    rw [timeSpatialInf_apply, timeSpatialInf_apply]
    refine le_spatialInf fun x ↦ ?_
    have h1 := spatialInf_le (hbdd s hs) x
    have h2 := (abs_le.mp (abs_sub_le_of_deriv_le_uIcc hut hbound hs ht x)).1
    linarith
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL, abs_le]
  have hst := hle s hs t ht
  rw [abs_sub_comm] at hst
  have hts := hle t ht s hs
  exact ⟨by linarith, by linarith⟩

/-- Uniform-in-space time-derivative bound implies `L`-Lipschitz regularity of `timeSpatialSup u`
on `uIcc a b`. -/
theorem lipschitzOnWith_timeSpatialSup_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddAbove (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    LipschitzOnWith L.toNNReal (timeSpatialSup u) (uIcc a b) := by
  have hle : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      timeSpatialSup u t ≤ timeSpatialSup u s + L * |t - s| := fun s hs t ht ↦ by
    rw [timeSpatialSup_apply, timeSpatialSup_apply]
    refine spatialSup_le fun x ↦ ?_
    have h1 := le_spatialSup (hbdd s hs) x
    have h2 := (abs_le.mp (abs_sub_le_of_deriv_le_uIcc hut hbound hs ht x)).2
    linarith
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL, abs_le]
  have hst := hle s hs t ht
  rw [abs_sub_comm] at hst
  have hts := hle t ht s hs
  exact ⟨by linarith, by linarith⟩

/-- Uniform-in-space time-derivative bound implies absolute continuity of `timeSpatialInf u` on
`uIcc a b`. -/
theorem absolutelyContinuousOnInterval_timeSpatialInf_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddBelow (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    AbsolutelyContinuousOnInterval (timeSpatialInf u) a b :=
  (lipschitzOnWith_timeSpatialInf_of_deriv_le hL hbdd hut hbound).absolutelyContinuousOnInterval

/-- Uniform-in-space time-derivative bound implies absolute continuity of `timeSpatialSup u` on
`uIcc a b`. -/
theorem absolutelyContinuousOnInterval_timeSpatialSup_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddAbove (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    AbsolutelyContinuousOnInterval (timeSpatialSup u) a b :=
  (lipschitzOnWith_timeSpatialSup_of_deriv_le hL hbdd hut hbound).absolutelyContinuousOnInterval

/-- Uniform-in-space time-derivative bound implies almost-everywhere differentiability of
`timeSpatialInf u` on `uIcc a b`. -/
theorem ae_differentiableAt_timeSpatialInf_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddBelow (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ (timeSpatialInf u) t :=
  (absolutelyContinuousOnInterval_timeSpatialInf_of_deriv_le hL hbdd hut hbound).ae_differentiableAt

/-- Uniform-in-space time-derivative bound implies almost-everywhere differentiability of
`timeSpatialSup u` on `uIcc a b`. -/
theorem ae_differentiableAt_timeSpatialSup_of_deriv_le {u ut : ℝ → ℝ → ℝ}
    {a b L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ t ∈ uIcc a b, BddAbove (Set.range (u t)))
    (hut : ∀ x : ℝ, ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hbound : ∀ x : ℝ, ∀ t ∈ uIcc a b, |ut t x| ≤ L) :
    ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ (timeSpatialSup u) t :=
  (absolutelyContinuousOnInterval_timeSpatialSup_of_deriv_le hL hbdd hut hbound).ae_differentiableAt

/-- Local Lipschitz regularity on every compact subinterval `[0, b] ⊆ [0, T)` upgrades to
continuity on `[0, T)`, absolute continuity on every compact subinterval, and a.e.
differentiability on `(0, T)`. -/
private lemma regularity_Ico_of_lipschitzOn_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hlip : ∀ b ∈ Ico 0 T, ∃ L : NNReal, LipschitzOnWith L f (Icc 0 b)) :
    ContinuousOn f (Ico 0 T) ∧
      (∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, AbsolutelyContinuousOnInterval f a b) ∧
      (∀ᵐ t, t ∈ Ioo 0 T → DifferentiableAt ℝ f t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    set b : ℝ := (t + T) / 2
    have htb : t < b := by dsimp [b]; linarith [ht.2]
    have hb : b ∈ Ico 0 T := ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.2]⟩
    obtain ⟨L, hL⟩ := hlip b hb
    have hmem : Icc 0 b ∈ 𝓝[Ico 0 T] t :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, le_of_lt hs1⟩⟩
    exact (hL.continuousOn t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem
  · intro a ha b hb
    set c : ℝ := max a b
    have hc : c ∈ Ico 0 T := ⟨le_trans ha.1 (le_max_left a b), max_lt ha.2 hb.2⟩
    obtain ⟨L, hL⟩ := hlip c hc
    exact (hL.mono (uIcc_subset_Icc ⟨ha.1, le_max_left a b⟩
      ⟨hb.1, le_max_right a b⟩)).absolutelyContinuousOnInterval
  · let b : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
    have hbn_ae : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc 0 (b n) → DifferentiableAt ℝ f t := fun n ↦ by
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT (by linarith [hden])
      have hdiv_lt : T / ((n : ℝ) + 2) < T :=
        (div_lt_iff₀ (by linarith [hden])).mpr (by nlinarith [hden])
      have hb : b n ∈ Ico 0 T :=
        ⟨by dsimp [b]; linarith [hdiv_lt], by dsimp [b]; linarith [hdiv_pos]⟩
      obtain ⟨L, hL⟩ := hlip (b n) hb
      have hAC : AbsolutelyContinuousOnInterval f 0 (b n) :=
        ((uIcc_of_le hb.1).symm ▸ hL).absolutelyContinuousOnInterval
      simpa [uIcc_of_le hb.1] using hAC.ae_differentiableAt
    filter_upwards [ae_all_iff.mpr hbn_ae] with t ht htIoo
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (T - t))
    have hsub_pos : 0 < T - t := sub_pos.mpr htIoo.2
    have hden_pos : 0 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : t ≤ b n := by
      have h1 : T / (T - t) < (n : ℝ) + 2 := lt_trans hn (by linarith)
      have h2 : T / ((n : ℝ) + 2) < T - t :=
        (div_lt_iff₀ hden_pos).mpr (by nlinarith [(div_lt_iff₀ hsub_pos).mp h1])
      dsimp [b]; linarith
    exact ht n ⟨htIoo.1.le, hle⟩

/-- Open-horizon continuity, local absolute continuity, and Rademacher almost-everywhere
differentiability of `timeSpatialInf u` on `[0, T)` under locally uniform time-derivative bounds. -/
theorem timeSpatialInf_regularity_of_deriv_le {u ut : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hbdd : ∀ t ∈ Ico 0 T, BddBelow (Set.range (u t)))
    (hut : ∀ t ∈ Ico 0 T, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hloc : ∀ b ∈ Ico 0 T, ∃ L ≥ 0, ∀ t ∈ Icc 0 b, ∀ x : ℝ, |ut t x| ≤ L) :
    ContinuousOn (timeSpatialInf u) (Ico 0 T) ∧
      (∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, AbsolutelyContinuousOnInterval (timeSpatialInf u) a b) ∧
      (∀ᵐ t, t ∈ Ioo 0 T → DifferentiableAt ℝ (timeSpatialInf u) t) := by
  refine regularity_Ico_of_lipschitzOn_Icc hT fun b hb ↦ ?_
  obtain ⟨L, hL, hbound⟩ := hloc b hb
  have hsub : uIcc 0 b ⊆ Ico 0 T := by
    rw [uIcc_of_le hb.1]; exact fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
  refine ⟨L.toNNReal, ?_⟩
  rw [← uIcc_of_le hb.1]
  exact lipschitzOnWith_timeSpatialInf_of_deriv_le hL (fun t ht ↦ hbdd t (hsub ht))
    (fun x t ht ↦ hut t (hsub ht) x) (fun x t ht ↦ hbound t (uIcc_of_le hb.1 ▸ ht) x)

/-- Open-horizon continuity, local absolute continuity, and Rademacher almost-everywhere
differentiability of `timeSpatialSup u` on `[0, T)` under locally uniform time-derivative bounds. -/
theorem timeSpatialSup_regularity_of_deriv_le {u ut : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hbdd : ∀ t ∈ Ico 0 T, BddAbove (Set.range (u t)))
    (hut : ∀ t ∈ Ico 0 T, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hloc : ∀ b ∈ Ico 0 T, ∃ L ≥ 0, ∀ t ∈ Icc 0 b, ∀ x : ℝ, |ut t x| ≤ L) :
    ContinuousOn (timeSpatialSup u) (Ico 0 T) ∧
      (∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, AbsolutelyContinuousOnInterval (timeSpatialSup u) a b) ∧
      (∀ᵐ t, t ∈ Ioo 0 T → DifferentiableAt ℝ (timeSpatialSup u) t) := by
  refine regularity_Ico_of_lipschitzOn_Icc hT fun b hb ↦ ?_
  obtain ⟨L, hL, hbound⟩ := hloc b hb
  have hsub : uIcc 0 b ⊆ Ico 0 T := by
    rw [uIcc_of_le hb.1]; exact fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
  refine ⟨L.toNNReal, ?_⟩
  rw [← uIcc_of_le hb.1]
  exact lipschitzOnWith_timeSpatialSup_of_deriv_le hL (fun t ht ↦ hbdd t (hsub ht))
    (fun x t ht ↦ hut t (hsub ht) x) (fun x t ht ↦ hbound t (uIcc_of_le hb.1 ▸ ht) x)

end ConstantinEscher

/-! ### Periodic zero-mean antiderivatives and sharp Poincaré / Hölder / Agmon inequalities -/

section PeriodicAntiderivAndInequalities

/-- Interval Cauchy–Schwarz inequality for continuous functions on `[a, b]` (`a ≤ b`). -/
private lemma sq_intervalIntegral_mul_le {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A : ℝ := ∫ x in a..b, f x ^ 2
  set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
    have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
      (hf.mul hg).intervalIntegrable a b
    have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b := (hg.pow 2).intervalIntegrable a b
    have hfun : (fun x ↦ (t * f x + g x) ^ 2) =
        (fun x ↦ (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) := by ext x; ring
    rw [hfun,
      intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hlin : 0 ≤ 2 * (-(C + 1) / (2 * B)) * B + C := by
        simpa [← hA0] using hquad (-(C + 1) / (2 * B))
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBne]
      linarith
    rw [← hA0, hB0]; norm_num
  · have hmin := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    exact ((div_le_iff₀ hApos).mp (by linarith : B ^ 2 / A ≤ C)).trans_eq (mul_comm C A)

/-- Zero-based antiderivative $x \mapsto \int_0^x f(y)\,dy$. -/
def zeroBasedPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y

@[grind =]
theorem zeroBasedPrimitive_def (f : ℝ → ℝ) (x : ℝ) :
    zeroBasedPrimitive f x = ∫ y in (0 : ℝ)..x, f y := by rfl

/-- The zero-based primitive vanishes at `0`. -/
@[simp]
theorem zeroBasedPrimitive_zero (f : ℝ → ℝ) : zeroBasedPrimitive f 0 = 0 := by
  simp [zeroBasedPrimitive_def]

/-- Fundamental theorem of calculus for `zeroBasedPrimitive` when `f` is continuous. -/
theorem hasDerivAt_zeroBasedPrimitive {f : ℝ → ℝ} (hcont : Continuous f) (x : ℝ) :
    HasDerivAt (zeroBasedPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- If `f` is continuous, `L`-periodic, and has zero period mean over `[0, L]`, then
`zeroBasedPrimitive f` is `L`-periodic. -/
theorem periodic_zeroBasedPrimitive_of_hasZeroPeriodMean {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hcont : Continuous f) (hmean : HasZeroPeriodMean L f) :
    Function.Periodic (zeroBasedPrimitive f) L := fun x ↦ by
  simp only [zeroBasedPrimitive_def]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 L) (hcont.intervalIntegrable L (x + L))).symm
  have hshift : ∫ y in L..(x + L), f y = ∫ y in (0 : ℝ)..x, f y := by
    have hcomp := intervalIntegral.integral_comp_add_right f L (a := (0 : ℝ)) (b := x)
    rw [zero_add] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun y _ ↦ hper y)
  rw [hsplit, hmean.2, zero_add, hshift]

/-- Unique `L`-periodic antiderivative of a zero-mean `L`-periodic function normalized to have
zero mean over `[0, L]` (valid for `L > 0`). -/
def periodicMeanZeroAntideriv (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  zeroBasedPrimitive f x - L⁻¹ * ∫ y in (0 : ℝ)..L, zeroBasedPrimitive f y

@[grind =]
theorem periodicMeanZeroAntideriv_def (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicMeanZeroAntideriv L f x =
      zeroBasedPrimitive f x - L⁻¹ * ∫ y in (0 : ℝ)..L, zeroBasedPrimitive f y := by rfl

/-- Derivative of `periodicMeanZeroAntideriv L f` equals `f x` at every `x : ℝ`. -/
theorem hasDerivAt_periodicMeanZeroAntideriv {L : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous f) (x : ℝ) :
    HasDerivAt (periodicMeanZeroAntideriv L f) (f x) x :=
  (hasDerivAt_zeroBasedPrimitive hcont x).sub_const _

/-- Periodicity of `periodicMeanZeroAntideriv L f` for a continuous, `L`-periodic, zero-mean `f`. -/
theorem periodic_periodicMeanZeroAntideriv {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hcont : Continuous f) (hmean : HasZeroPeriodMean L f) :
    Function.Periodic (periodicMeanZeroAntideriv L f) L := fun x ↦ by
  simp only [periodicMeanZeroAntideriv_def]
  rw [periodic_zeroBasedPrimitive_of_hasZeroPeriodMean hper hcont hmean x]

/-- For `L > 0` and continuous `f`, `periodicMeanZeroAntideriv L f` has zero mean over `[0, L]`. -/
theorem hasZeroPeriodMean_periodicMeanZeroAntideriv {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hcont : Continuous f) :
    HasZeroPeriodMean L (periodicMeanZeroAntideriv L f) := by
  have hFcont : Continuous (zeroBasedPrimitive f) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_zeroBasedPrimitive hcont x).continuousAt
  refine ⟨(hFcont.sub continuous_const).intervalIntegrable 0 L, ?_⟩
  simp only [periodicMeanZeroAntideriv_def]
  rw [intervalIntegral.integral_sub (hFcont.intervalIntegrable 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hL.ne']; ring

/-- Sharp periodic $L^\infty$–$L^1$ estimate: if `u` is `L`-periodic (`L > 0`) with zero period
mean and continuous derivative `u'`, then `|u x| ≤ (1 / 2) * ∫ y in 0..L, |u' y|` for all `x`. -/
theorem abs_le_half_integral_abs_deriv_of_periodic_zeroMean {L : ℝ} {u u' : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic u L) (hmean : HasZeroPeriodMean L u)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hcont' : Continuous u') (x : ℝ) :
    |u x| ≤ (1 / 2) * ∫ y in (0 : ℝ)..L, |u' y| := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun y ↦ (hu y).continuousAt
  obtain ⟨x₀, _, hx₀⟩ := exists_zero_of_hasZeroPeriodMean hL hcont_u hmean
  obtain ⟨x₁, hx₁, hux₁⟩ := periodic_exists_mem_Icc_shift hL hper x₀ x
  have hper_abs : Function.Periodic (fun y ↦ |u' y|) L := fun y ↦ by
    have hd := hper.deriv y; rw [(hu (y + L)).deriv, (hu y).deriv] at hd; exact congrArg abs hd
  have hleft : |u x₁| ≤ ∫ y in x₀..x₁, |u' y| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hu y) (hcont'.intervalIntegrable x₀ x₁)
    rw [hx₀, sub_zero] at hftc; rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hx₁.1
  have hright : |u x₁| ≤ ∫ y in x₁..(x₀ + L), |u' y| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hu y) (hcont'.intervalIntegrable x₁ (x₀ + L))
    rw [hper x₀, hx₀, zero_sub] at hftc
    rw [show |u x₁| = |∫ y in x₁..(x₀ + L), u' y| by rw [hftc, abs_neg]]
    exact intervalIntegral.abs_integral_le_integral_abs hx₁.2
  have hsum : (∫ y in x₀..x₁, |u' y|) + (∫ y in x₁..(x₀ + L), |u' y|) =
      ∫ y in (0 : ℝ)..L, |u' y| := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont'.abs.intervalIntegrable _ _) (hcont'.abs.intervalIntegrable _ _)]
    simpa [zero_add] using hper_abs.intervalIntegral_add_eq x₀ 0
  rw [← hux₁]; linarith

/-- Specialization of `abs_le_half_integral_abs_deriv_of_periodic_zeroMean` to
`periodicMeanZeroAntideriv L f`. -/
theorem abs_periodicMeanZeroAntideriv_le_half_integral_abs {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f)
    (hmean : HasZeroPeriodMean L f) (x : ℝ) :
    |periodicMeanZeroAntideriv L f x| ≤ (1 / 2) * ∫ y in (0 : ℝ)..L, |f y| :=
  abs_le_half_integral_abs_deriv_of_periodic_zeroMean hL
    (periodic_periodicMeanZeroAntideriv hper hcont hmean)
    (hasZeroPeriodMean_periodicMeanZeroAntideriv hL hcont)
    (hasDerivAt_periodicMeanZeroAntideriv (L := L) hcont) hcont x

/-- Sharp periodic midpoint Poincaré inequality: `u x ^ 2 ≤ (L / 4) * ∫ y in 0..L, u' y ^ 2`. -/
theorem sq_le_quarter_mul_integral_deriv_sq_of_periodic_zeroMean {L : ℝ} {u u' : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic u L) (hmean : HasZeroPeriodMean L u)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hcont' : Continuous u') (x : ℝ) :
    u x ^ 2 ≤ (L / 4) * ∫ y in (0 : ℝ)..L, u' y ^ 2 := by
  have h1 := abs_le_half_integral_abs_deriv_of_periodic_zeroMean hL hper hmean hu hcont' x
  have hsq1 : u x ^ 2 ≤ (1 / 4) * (∫ y in (0 : ℝ)..L, |u' y|) ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg _) h1, sq_abs (u x)]
  have hcs := sq_intervalIntegral_mul_le (f := fun _ ↦ (1 : ℝ)) hL.le continuous_const hcont'.abs
  have hcs' : (∫ y in (0 : ℝ)..L, |u' y|) ^ 2 ≤ L * ∫ y in (0 : ℝ)..L, u' y ^ 2 := by
    simpa [one_mul, one_pow, sq_abs, intervalIntegral.integral_const, smul_eq_mul] using hcs
  nlinarith

/-- Interval $L^2$–$L^4$ Cauchy–Schwarz inequality on `[0, L]` (`0 ≤ L`):
`(∫ x in 0..L, f x ^ 2) ^ 2 ≤ L * ∫ x in 0..L, f x ^ 4`. -/
theorem sq_integral_sq_le_mul_integral_pow_four {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : Continuous f) :
    (∫ x in (0 : ℝ)..L, f x ^ 2) ^ 2 ≤ L * ∫ x in (0 : ℝ)..L, f x ^ 4 := by
  have hcs := sq_intervalIntegral_mul_le (f := fun _ ↦ (1 : ℝ)) hL continuous_const (hf.pow 2)
  have hpow : (fun x ↦ (f x ^ 2) ^ 2) = (fun x ↦ f x ^ 4) := by ext x; ring
  simpa [one_mul, one_pow, hpow, intervalIntegral.integral_const, smul_eq_mul] using hcs

/-- Periodic $L^\infty$–$L^4$ Poincaré bound:
`u x ^ 2 ≤ (L / 4) * √(L * ∫ y in 0..L, u' y ^ 4)`. -/
theorem sq_le_quarter_mul_sqrt_integral_deriv_pow_four_of_periodic_zeroMean
    {L : ℝ} {u u' : ℝ → ℝ} (hL : 0 < L) (hper : Function.Periodic u L)
    (hmean : HasZeroPeriodMean L u) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hcont' : Continuous u') (x : ℝ) :
    u x ^ 2 ≤ (L / 4) * Real.sqrt (L * ∫ y in (0 : ℝ)..L, u' y ^ 4) := by
  have h2 := sq_le_quarter_mul_integral_deriv_sq_of_periodic_zeroMean hL hper hmean hu hcont' x
  have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..L, u' y ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hsqrt : ∫ y in (0 : ℝ)..L, u' y ^ 2 ≤ Real.sqrt (L * ∫ y in (0 : ℝ)..L, u' y ^ 4) := by
    rw [← Real.sqrt_sq hint_nn]
    exact Real.sqrt_le_sqrt (sq_integral_sq_le_mul_integral_pow_four hL.le hcont')
  exact h2.trans (mul_le_mul_of_nonneg_left hsqrt (by linarith))

/-- Interval $L^3$–$L^4$ Hölder inequality on `[0, L]` (`0 ≤ L`):
`|∫ x in 0..L, f x ^ 3| ^ 4 ≤ L * (∫ x in 0..L, f x ^ 4) ^ 3`. -/
theorem abs_integral_cube_pow_four_le {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : Continuous f) :
    |∫ x in (0 : ℝ)..L, f x ^ 3| ^ 4 ≤ L * (∫ x in (0 : ℝ)..L, f x ^ 4) ^ 3 := by
  have habs : |∫ x in (0 : ℝ)..L, f x ^ 3| ≤ ∫ x in (0 : ℝ)..L, |f x| * f x ^ 2 :=
    (intervalIntegral.abs_integral_le_integral_abs hL).trans_eq
      (intervalIntegral.integral_congr fun x _ ↦ by
        rw [abs_pow, show |f x| ^ 3 = |f x| * |f x| ^ 2 by ring, sq_abs])
  have hcs1 : (∫ x in (0 : ℝ)..L, |f x| * f x ^ 2) ^ 2 ≤
      (∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, f x ^ 4) := by
    have hpow : (fun x ↦ (f x ^ 2) ^ 2) = (fun x ↦ f x ^ 4) := by ext x; ring
    simpa [sq_abs, hpow] using sq_intervalIntegral_mul_le hL hf.abs (hf.pow 2)
  have hstep :=
    pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs1) 2
  rw [show |∫ x in (0 : ℝ)..L, f x ^ 3| ^ 4 = (|∫ x in (0 : ℝ)..L, f x ^ 3| ^ 2) ^ 2 by ring]
  calc
    (|∫ x in (0 : ℝ)..L, f x ^ 3| ^ 2) ^ 2
        ≤ ((∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, f x ^ 4)) ^ 2 := hstep
    _ = (∫ x in (0 : ℝ)..L, f x ^ 2) ^ 2 * (∫ x in (0 : ℝ)..L, f x ^ 4) ^ 2 := by ring
    _ ≤ (L * ∫ x in (0 : ℝ)..L, f x ^ 4) * (∫ x in (0 : ℝ)..L, f x ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_right (sq_integral_sq_le_mul_integral_pow_four hL hf) (sq_nonneg _)
    _ = L * (∫ x in (0 : ℝ)..L, f x ^ 4) ^ 3 := by ring

/-- Cubic lower comparison for a continuous `L`-periodic function (`L > 0`):
`spatialInf f * ∫ x in 0..L, f x ^ 2 ≤ ∫ x in 0..L, f x ^ 3`. -/
theorem spatialInf_mul_integral_sq_le_integral_cube {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    spatialInf f * ∫ x in (0 : ℝ)..L, f x ^ 2 ≤ ∫ x in (0 : ℝ)..L, f x ^ 3 := by
  have hbdd := bddBelow_range_of_periodic hL hper hcont
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL.le
    ((hcont.pow 2).const_mul _ |>.intervalIntegrable 0 L)
    ((hcont.pow 3).intervalIntegrable 0 L) fun x _ ↦ ?_
  calc
    spatialInf f * f x ^ 2 ≤ f x * f x ^ 2 :=
      mul_le_mul_of_nonneg_right (spatialInf_le hbdd x) (sq_nonneg _)
    _ = f x ^ 3 := by ring

/-- Cubic upper comparison for a continuous `L`-periodic function (`L > 0`):
`∫ x in 0..L, f x ^ 3 ≤ spatialSup f * ∫ x in 0..L, f x ^ 2`. -/
theorem integral_cube_le_spatialSup_mul_integral_sq {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic f L) (hcont : Continuous f) :
    ∫ x in (0 : ℝ)..L, f x ^ 3 ≤ spatialSup f * ∫ x in (0 : ℝ)..L, f x ^ 2 := by
  have hbdd := bddAbove_range_of_periodic hL hper hcont
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL.le
    ((hcont.pow 3).intervalIntegrable 0 L)
    ((hcont.pow 2).const_mul _ |>.intervalIntegrable 0 L) fun x _ ↦ ?_
  calc
    f x ^ 3 = f x * f x ^ 2 := by ring
    _ ≤ spatialSup f * f x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_spatialSup hbdd x) (sq_nonneg _)

/-- Whole-line $L^1$ integrability of `x ↦ |g x * g' x|` from square-integrability of continuous
functions `g` and `g'`. -/
theorem integrable_abs_mul_deriv_of_sq_integrable {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hg'2 : Integrable (fun x ↦ g' x ^ 2)) :
    Integrable (fun x ↦ |g x * g' x|) := by
  refine ((hg2.add hg'2).const_mul (1 / 2)).mono'
    (hg.mul hg').abs.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_mul]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|g x| - |g' x|), sq_abs (g x), sq_abs (g' x)]

/-- Whole-line 1D Agmon $L^\infty$–$L^1$ inequality: if `g` is $C^1$ with derivative `g'`,
vanishes at $\pm \infty$, and both `g^2` and `(g')^2` are integrable, then
`g x ^ 2 ≤ ∫ y, |g y * g' y|` for all `x : ℝ`. -/
theorem sq_le_integral_abs_mul_deriv_of_vanishesAtInfty {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hcont' : Continuous g') (hvan : VanishesAtInfty g)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hg'2 : Integrable (fun x ↦ g' x ^ 2)) (x : ℝ) :
    g x ^ 2 ≤ ∫ y, |g y * g' y| := by
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hint := integrable_abs_mul_deriv_of_sq_integrable hcont_g hcont' hg2 hg'2
  have hsq_deriv : ∀ y, HasDerivAt (fun z ↦ g z ^ 2) (2 * (g y * g' y)) y := fun y ↦
    (((hg y).mul (hg y)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ sq (g z))
      ).congr_deriv (by ring)
  have hcont_prod : Continuous (fun y ↦ 2 * (g y * g' y)) :=
    continuous_const.mul (hcont_g.mul hcont')
  have hbound : ∀ n : ℕ,
      2 * g x ^ 2 - g (x - (n : ℝ)) ^ 2 - g (x + (n : ℝ)) ^ 2 ≤ 2 * ∫ y, |g y * g' y| := fun n ↦ by
    set a : ℝ := x - (n : ℝ)
    set b : ℝ := x + (n : ℝ)
    have hax : a ≤ x := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hxb : x ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hleft : g x ^ 2 - g a ^ 2 ≤ 2 * ∫ y in a..x, |g y * g' y| := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hsq_deriv y) (hcont_prod.intervalIntegrable a x)
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hax (hcont_prod.intervalIntegrable a x)
        (((hcont_g.mul hcont').abs.const_mul 2).intervalIntegrable a x) fun y _ ↦ by
          linarith [le_abs_self (g y * g' y)]
    have hright : g x ^ 2 - g b ^ 2 ≤ 2 * ∫ y in x..b, |g y * g' y| := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hsq_deriv y) (hcont_prod.intervalIntegrable x b)
      rw [show g x ^ 2 - g b ^ 2 = ∫ y in x..b, -(2 * (g y * g' y)) by
        rw [intervalIntegral.integral_neg, hftc]; ring, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hxb (hcont_prod.neg.intervalIntegrable x b)
        (((hcont_g.mul hcont').abs.const_mul 2).intervalIntegrable x b) fun y _ ↦ by
          linarith [neg_le_abs (g y * g' y)]
    have hcombine : (∫ y in a..x, |g y * g' y|) + (∫ y in x..b, |g y * g' y|) =
        ∫ y in a..b, |g y * g' y| :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hcont_g.mul hcont').abs.intervalIntegrable a x)
        ((hcont_g.mul hcont').abs.intervalIntegrable x b)
    have hset : ∫ y in a..b, |g y * g' y| ≤ ∫ y, |g y * g' y| := by
      rw [intervalIntegral.integral_of_le (hax.trans hxb)]
      exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ abs_nonneg _)
    linarith
  have htend_sub : Tendsto (fun n : ℕ ↦ x - (n : ℝ)) atTop atBot := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_left atTop x
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have htend_lhs :
      Tendsto (fun n : ℕ ↦ 2 * g x ^ 2 - g (x - (n : ℝ)) ^ 2 - g (x + (n : ℝ)) ^ 2)
        atTop (𝓝 (2 * g x ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ g (x - (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using (hvan.2.comp htend_sub).pow 2
    have h2 : Tendsto (fun n : ℕ ↦ g (x + (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using (hvan.1.comp (Filter.tendsto_atTop_add_const_left atTop x
        tendsto_natCast_atTop_atTop)).pow 2
    simpa using ((tendsto_const_nhds (x := 2 * g x ^ 2)).sub h1).sub h2
  linarith [le_of_tendsto htend_lhs (Eventually.of_forall hbound)]

/-- Whole-line multiplicative 1D Agmon inequality:
`g x ^ 2 ≤ √(∫ y, g y ^ 2) * √(∫ y, g' y ^ 2)`. -/
theorem sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_of_vanishesAtInfty {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hcont' : Continuous g') (hvan : VanishesAtInfty g)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hg'2 : Integrable (fun x ↦ g' x ^ 2)) (x : ℝ) :
    g x ^ 2 ≤ Real.sqrt (∫ y, g y ^ 2) * Real.sqrt (∫ y, g' y ^ 2) := by
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hint := integrable_abs_mul_deriv_of_sq_integrable hcont_g hcont' hg2 hg'2
  have h1 := sq_le_integral_abs_mul_deriv_of_vanishesAtInfty hg hcont' hvan hg2 hg'2 x
  set A : ℝ := ∫ y, g y ^ 2
  set B : ℝ := ∫ y, g' y ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hscale : ∀ t > 0, ∫ y, |g y * g' y| ≤ (t / 2) * A + (1 / (2 * t)) * B := fun t ht ↦ by
    have hdom : Integrable (fun y ↦ (t / 2) * g y ^ 2 + (1 / (2 * t)) * g' y ^ 2) :=
      (hg2.const_mul (t / 2)).add (hg'2.const_mul (1 / (2 * t)))
    have hle : ∫ y, |g y * g' y| ≤ ∫ y, ((t / 2) * g y ^ 2 + (1 / (2 * t)) * g' y ^ 2) :=
      integral_mono hint hdom fun y ↦ by
        have hdiv : 2 * t * |g y * g' y| ≤ t ^ 2 * g y ^ 2 + g' y ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (t * |g y| - |g' y|), sq_abs (g y), sq_abs (g' y)]
        have h : |g y * g' y| ≤ (t ^ 2 * g y ^ 2 + g' y ^ 2) / (2 * t) :=
          (le_div_iff₀ (by linarith : 0 < 2 * t)).mpr (by linarith)
        have hrw : (t ^ 2 * g y ^ 2 + g' y ^ 2) / (2 * t) =
            (t / 2) * g y ^ 2 + (1 / (2 * t)) * g' y ^ 2 := by field_simp [ht.ne']
        linarith
    rw [integral_add (hg2.const_mul (t / 2)) (hg'2.const_mul (1 / (2 * t))),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  have hcs : ∫ y, |g y * g' y| ≤ Real.sqrt A * Real.sqrt B := by
    rcases hA.eq_or_lt with hA0 | hApos
    · rw [← hA0, Real.sqrt_zero, zero_mul]
      by_contra hpos; push Not at hpos
      have h := hscale ((B + 1) / (∫ y, |g y * g' y|)) (div_pos (by linarith) hpos)
      rw [← hA0, mul_zero, zero_add] at h
      have hsimp : 1 / (2 * ((B + 1) / (∫ y, |g y * g' y|))) * B =
          (∫ y, |g y * g' y|) * (B / (2 * (B + 1))) := by
        field_simp [hpos.ne', (show B + 1 ≠ 0 by linarith)]
      have hfrac : B / (2 * (B + 1)) < 1 :=
        (div_lt_one (by linarith : 0 < 2 * (B + 1))).mpr (by linarith)
      nlinarith
    · rcases hB.eq_or_lt with hB0 | hBpos
      · rw [← hB0, Real.sqrt_zero, mul_zero]
        by_contra hpos; push Not at hpos
        have h := hscale ((∫ y, |g y * g' y|) / A) (div_pos hpos hApos)
        rw [← hB0, mul_zero, add_zero] at h
        have hsimp : ((∫ y, |g y * g' y|) / A) / 2 * A = (∫ y, |g y * g' y|) / 2 := by
          field_simp [hApos.ne']
        linarith
      · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
        have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
        have h := hscale (Real.sqrt B / Real.sqrt A) (div_pos hsB hsA)
        have hsimp :
            (Real.sqrt B / Real.sqrt A) / 2 * A +
              1 / (2 * (Real.sqrt B / Real.sqrt A)) * B = Real.sqrt A * Real.sqrt B := by
          field_simp [hsA.ne', hsB.ne']; nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
        linarith
  exact h1.trans hcs

/-- Whole-line $H^1$ Sobolev embedding bound:
`g x ^ 2 ≤ (1 / 2) * ((∫ y, g y ^ 2) + ∫ y, g' y ^ 2)`. -/
theorem sq_le_half_add_integral_sq_of_vanishesAtInfty {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hcont' : Continuous g') (hvan : VanishesAtInfty g)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (hg'2 : Integrable (fun x ↦ g' x ^ 2)) (x : ℝ) :
    g x ^ 2 ≤ (1 / 2) * ((∫ y, g y ^ 2) + ∫ y, g' y ^ 2) := by
  have h1 := sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_of_vanishesAtInfty
    hg hcont' hvan hg2 hg'2 x
  have hA : 0 ≤ ∫ y, g y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ y, g' y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [sq_nonneg (Real.sqrt (∫ y, g y ^ 2) - Real.sqrt (∫ y, g' y ^ 2)),
    Real.sq_sqrt hA, Real.sq_sqrt hB]

end PeriodicAntiderivAndInequalities

/-! ### Positive witnesses and sharpness counterexamples -/

section Witnesses

private lemma sin_two_pi_three_quarters : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
  rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

/-- Positive witness for periodic extrema and zero period mean: $f(x) = \sin(2\pi x)$ is
$1$-periodic, has zero mean on $[0, 1]$, and attains `spatialInf = -1` and `spatialSup = 1`. -/
private theorem witness_periodic_sin_extrema :
    let f : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
    Function.Periodic f 1 ∧ HasZeroPeriodMean 1 f ∧
      spatialInf f = -1 ∧ spatialSup f = 1 := by
  intro f
  have hper : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi _
  have hmean : HasZeroPeriodMean 1 f := by
    have hcont : Continuous f := Real.continuous_sin.comp (continuous_const.mul continuous_id)
    refine ⟨hcont.intervalIntegrable 0 1, ?_⟩
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ -Real.cos (2 * Real.pi * y) / (2 * Real.pi)) (f x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x h1).const_mul (-1)
        |>.div_const (2 * Real.pi)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      refine (h2.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only [Function.comp_apply]; ring)).congr_deriv ?_
      dsimp [f]; field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [Real.cos_two_pi]
  have hinf : spatialInf f = -1 := le_antisymm
    ((spatialInf_le ⟨-1, Set.forall_mem_range.mpr fun x ↦ Real.neg_one_le_sin _⟩ (3 / 4)).trans_eq
      sin_two_pi_three_quarters)
    (le_spatialInf fun x ↦ Real.neg_one_le_sin _)
  have hsup : spatialSup f = 1 := le_antisymm
    (spatialSup_le fun x ↦ Real.sin_le_one _)
    (by
      have hval : f (1 / 4) = 1 := by
        dsimp [f]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact hval.symm.trans_le
        (le_spatialSup (f := f) ⟨1, Set.forall_mem_range.mpr fun x ↦ Real.sin_le_one _⟩ (1 / 4)))
  exact ⟨hper, hmean, hinf, hsup⟩

/-- Negative witness showing `HasZeroPeriodMean 1` is non-tautological. -/
private theorem witness_not_hasZeroPeriodMean_const :
    ¬ HasZeroPeriodMean 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  simp [hasZeroPeriodMean_def]

/-- Negative witness showing `VanishesAtInfty` is non-tautological. -/
private theorem witness_not_vanishesAtInfty_const : ¬ VanishesAtInfty (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [vanishesAtInfty_def]; rintro ⟨h, _⟩
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Concrete Constantin–Escher witness: for $u(t, x) = t + \sin(2\pi x)$, the spatial infimum
envelope is `t - 1` with time derivative `1 = ∂_t u(t, 3/4)`. -/
private theorem witness_constantin_escher_sin (t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun s x ↦ s + Real.sin (2 * Real.pi * x)
    timeSpatialInf u t = t - 1 ∧ HasDerivAt (timeSpatialInf u) 1 t := by
  intro u
  have hinf_eq : ∀ s : ℝ, timeSpatialInf u s = s - 1 := fun s ↦ by
    rw [timeSpatialInf_apply]
    refine le_antisymm ?_ (le_spatialInf fun x ↦ by
      dsimp [u]; linarith [Real.neg_one_le_sin (2 * Real.pi * x)])
    calc
      spatialInf (u s) ≤ u s (3 / 4) :=
        spatialInf_le ⟨s - 1, Set.forall_mem_range.mpr fun x ↦ by
          dsimp [u]; linarith [Real.neg_one_le_sin (2 * Real.pi * x)]⟩ (3 / 4)
      _ = s - 1 := by dsimp [u]; rw [sin_two_pi_three_quarters]; ring
  exact ⟨hinf_eq t, ((hasDerivAt_id t).sub_const 1).congr_of_eventuallyEq
    (Eventually.of_forall hinf_eq)⟩

/-- Positive witness for vanishing-at-infinity supremum attainment and the 1D Agmon inequality:
$g(x) = e^{-x^2}$ vanishes at $\pm \infty$, attains `spatialSup g = 1`, and satisfies Agmon. -/
private theorem witness_vanishesAtInfty_gaussian_agmon :
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    VanishesAtInfty g ∧ spatialSup g = 1 ∧
      ∀ x, g x ^ 2 ≤ Real.sqrt (∫ y, g y ^ 2) * Real.sqrt (∫ y, (-2 * y * g y) ^ 2) := by
  intro g
  have hvan : VanishesAtInfty g := by
    have htop : Tendsto (fun x : ℝ ↦ -(x ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hbot : Tendsto (fun x : ℝ ↦ -(x ^ 2)) atBot atBot := by
      have h : (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ (-x) ^ 2) := by ext x; ring
      exact tendsto_neg_atTop_atBot.comp (h ▸ (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_neg_atBot_atTop)
    exact ⟨Real.tendsto_exp_atBot.comp htop, Real.tendsto_exp_atBot.comp hbot⟩
  have hsup : spatialSup g = 1 := le_antisymm
    (spatialSup_le fun x ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    ((show (1 : ℝ) = g 0 by simp [g]).trans_le (le_spatialSup (f := g)
      ⟨1, Set.forall_mem_range.mpr fun x ↦
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩ 0))
  have hg : ∀ x, HasDerivAt g (-2 * x * g x) x := fun x ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-2 * x) x :=
      (((hasDerivAt_pow 2 x).const_mul (-1)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by ring)).congr_deriv (by ring)
    exact h2.exp.congr_deriv (by dsimp [g]; ring)
  have hcont' : Continuous (fun x ↦ -2 * x * g x) :=
    (continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_pow 2).neg)
  have hg2 : Integrable (fun x ↦ g x ^ 2) := by
    have hfun : (fun x : ℝ ↦ g x ^ 2) = (fun x : ℝ ↦ Real.exp (-(2 : ℝ) * x ^ 2)) := by
      ext x; dsimp [g]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hfun]; exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hg'2 : Integrable (fun x ↦ (-2 * x * g x) ^ 2) := by
    refine ((integrable_exp_neg_mul_sq one_pos).const_mul 4).mono'
      (hcont'.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
    have hexp : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) ^ 2 = Real.exp (-(1 : ℝ) * x ^ 2) := by
      rw [pow_two (Real.exp (-(x ^ 2))), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp [g]
    calc
      (-2 * x * Real.exp (-(x ^ 2))) ^ 2 = 4 * (x ^ 2 * Real.exp (-(x ^ 2)) ^ 2) := by ring
      _ ≤ 4 * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by norm_num)
      _ = 4 * Real.exp (-(1 : ℝ) * x ^ 2) := by rw [hexp]
  exact ⟨hvan, hsup, fun x ↦
    sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_of_vanishesAtInfty hg hcont' hvan hg2 hg'2 x⟩

/-- Sharpness counterexample for `exists_spatialInf_eq_of_vanishesAtInfty_of_neg`:
$g(x) = e^{-x^2}$ vanishes at $\pm \infty$ with `spatialInf g = 0`, yet never attains `0`. -/
private theorem counterexample_vanishesAtInfty_inf_unattained :
    let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    Continuous g ∧ VanishesAtInfty g ∧ spatialInf g = 0 ∧ ¬ ∃ x, g x = spatialInf g := by
  intro g
  have hvan : VanishesAtInfty g := witness_vanishesAtInfty_gaussian_agmon.1
  have hinf : spatialInf g = 0 := le_antisymm
    (ge_of_tendsto' hvan.1 fun x ↦
      spatialInf_le ⟨0, Set.forall_mem_range.mpr fun y ↦ (Real.exp_pos _).le⟩ x)
    (le_spatialInf fun x ↦ (Real.exp_pos _).le)
  exact ⟨Real.continuous_exp.comp (continuous_pow 2).neg, hvan, hinf,
    fun ⟨x, hx⟩ ↦ (Real.exp_pos _).ne' (hinf ▸ hx)⟩

end Witnesses

end PaperLib.PDE

end
