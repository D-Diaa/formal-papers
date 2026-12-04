module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Monte Carlo $L^p$ ($p \ge 2$) Sample-Average Error Bounds and Unit-Cube Moments

This module develops reusable probabilistic $L^p$ tools for Monte Carlo error analysis and
Euclidean integration:

1. **First-moment & $L^p$ realization + Lyapunov monotonicity**: realization of an integrable
   variable at or below its mean, Lyapunov $L^p \le L^q$ monotonicity on probability spaces, $L^p$
   norm/magnitude realization, and realization extraction preserving an a.e. predicate.
2. **Euclidean unit cube $[0, 1]^d$ and its uniform probability measure**: compactness,
   measurability, unit Lebesgue volume, `ProbabilityTheory.euclideanUnitCubeMeasure`, the moment
   bound $(\int_{[0, 1]^d} \|x\|^q\,\mathrm{d}x)^{1/q} \le d^{1/2}$, and unit-cube Lyapunov.
3. **Rio / Marcinkiewicz–Zygmund $L^p$ ($p \ge 2$) inequality and Monte Carlo error**: two-step
   $L^p$ smoothness (via $t \mapsto (\mathbb{E}[|X + t Y|^p] + \varepsilon)^{2/p}$ and Hölder),
   finite-sum and sample-average $L^p$ bounds, and Fubini bounds on $P \otimes \nu$.
4. **Non-vacuity and sharpness witnesses**: membership/non-membership on $[0, 1]^1$, exact $p = 2$
   Rademacher sharpness on `Fin 2 → Bool`, and a counterexample without mean zero.

## Main declarations

* `ProbabilityTheory.rpow_integral_norm_rpow_le_of_le`,
  `ProbabilityTheory.rpow_integral_abs_rpow_mono`,
  `ProbabilityTheory.exists_rpow_integral_norm_rpow_le`,
  `ProbabilityTheory.exists_rpow_integral_abs_rpow_le`,
  `ProbabilityTheory.exists_le_of_rpow_integral_rpow_le`,
  `ProbabilityTheory.exists_mem_and_le_of_rpow_integral_rpow_le`.
* `ProbabilityTheory.euclideanUnitCube`, `ProbabilityTheory.euclideanUnitCubeMeasure`,
  `ProbabilityTheory.volume_euclideanUnitCube`,
  `ProbabilityTheory.integral_euclideanUnitCubeMeasure`,
  `ProbabilityTheory.memLp_norm_euclideanUnitCubeMeasure`,
  `ProbabilityTheory.rpow_integral_norm_euclideanUnitCubeMeasure_le`,
  `ProbabilityTheory.rpow_setIntegral_euclideanUnitCube_abs_rpow_le_of_le`.
* `ProbabilityTheory.rpow_integral_abs_add_rpow_le_of_indepFun_mean_zero`,
  `ProbabilityTheory.rpow_integral_abs_sum_le_of_iIndepFun_mean_zero`,
  `ProbabilityTheory.rpow_integral_abs_integral_sub_sampleAvg_le`,
  `ProbabilityTheory.rpow_integral_abs_integral_sub_sampleAvg_le_two_mul_p`,
  `ProbabilityTheory.integrable_abs_integral_sub_sampleAvg_rpow_prod`,
  `ProbabilityTheory.rpow_integral_prod_abs_integral_sub_sampleAvg_le`,
  `ProbabilityTheory.rpow_integral_integral_abs_integral_sub_sampleAvg_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### First-moment and $L^p$ realization existence, plus Lyapunov monotonicity -/

section RealizationAndLyapunov

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma lpNorm_ofReal_eq_rpow_integral_norm_rpow [NormedAddCommGroup E] {f : Ω → E} {p : ℝ}
    (hp : 0 < p) (hf : AEStronglyMeasurable f P) :
    lpNorm f (ENNReal.ofReal p) P = (∫ ω, ‖f ω‖ ^ p ∂P) ^ (1 / p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]

/-- **Lyapunov $L^p \le L^q$ inequality** for normed-space-valued random variables: on a probability
space $(\Omega, P)$, if $0 < p \le q$ and $f \in L^q(P)$, then
$(\int_\Omega \|f\|^p\,\mathrm{d}P)^{1/p} \le (\int_\Omega \|f\|^q\,\mathrm{d}P)^{1/q}$. -/
theorem rpow_integral_norm_rpow_le_of_le [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {f : Ω → E} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hf : MemLp f (ENNReal.ofReal q) P) :
    (∫ ω, ‖f ω‖ ^ p ∂P) ^ (1 / p) ≤ (∫ ω, ‖f ω‖ ^ q ∂P) ^ (1 / q) := by
  rw [← lpNorm_ofReal_eq_rpow_integral_norm_rpow hp hf.aestronglyMeasurable,
    ← lpNorm_ofReal_eq_rpow_integral_norm_rpow (hp.trans_le hpq) hf.aestronglyMeasurable,
    ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))

/-- **Lyapunov $L^p \le L^q$ inequality** for real-valued random variables on a probability space:
for $0 < p \le q$ and $f \in L^q(P)$,
$(\int_\Omega |f|^p\,\mathrm{d}P)^{1/p} \le (\int_\Omega |f|^q\,\mathrm{d}P)^{1/q}$. -/
theorem rpow_integral_abs_rpow_mono [IsProbabilityMeasure P] {f : Ω → ℝ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hf : MemLp f (ENNReal.ofReal q) P) :
    (∫ ω, |f ω| ^ p ∂P) ^ (1 / p) ≤ (∫ ω, |f ω| ^ q ∂P) ^ (1 / q) := by
  simpa only [Real.norm_eq_abs] using rpow_integral_norm_rpow_le_of_le hp hpq hf

/-- **$L^p$ realization preserving an almost-everywhere event**: on a probability space
$(\Omega, P)$, if $S$ holds $P$-almost everywhere, $g \ge 0$, $g^p$ is $P$-integrable for $p > 0$,
and $(\int_\Omega g^p\,\mathrm{d}P)^{1/p} \le \varepsilon$, then there exists $\omega \in \Omega$
with $S(\omega)$ and $g(\omega) \le \varepsilon$. -/
theorem exists_mem_and_le_of_rpow_integral_rpow_le [IsProbabilityMeasure P] {g : Ω → ℝ}
    {S : Ω → Prop} {p ε : ℝ} (hp : 0 < p) (hS : ∀ᵐ ω ∂P, S ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_int : Integrable (fun ω ↦ (g ω) ^ p) P) (hbound : (∫ ω, (g ω) ^ p ∂P) ^ (1 / p) ≤ ε) :
    ∃ ω, S ω ∧ g ω ≤ ε := by
  obtain ⟨ω, hω_not, hω_le⟩ := MeasureTheory.exists_notMem_null_le_integral hg_int (ae_iff.mp hS)
  refine ⟨ω, by simpa using hω_not, ?_⟩
  calc g ω = ((g ω) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (hg_nonneg ω), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ ε := (Real.rpow_le_rpow (Real.rpow_nonneg (hg_nonneg ω) p) hω_le (by positivity)).trans
        hbound

/-- **$L^p$ realization from an integral bound**: on a probability space $(\Omega, P)$, if
$g \ge 0$, $g^p$ is $P$-integrable for $p > 0$, and $(\int_\Omega g^p\,\mathrm{d}P)^{1/p} \le
\varepsilon$, then there exists $\omega \in \Omega$ with $g(\omega) \le \varepsilon$. -/
theorem exists_le_of_rpow_integral_rpow_le [IsProbabilityMeasure P] {g : Ω → ℝ} {p ε : ℝ}
    (hp : 0 < p) (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable (fun ω ↦ (g ω) ^ p) P)
    (hbound : (∫ ω, (g ω) ^ p ∂P) ^ (1 / p) ≤ ε) : ∃ ω, g ω ≤ ε :=
  let ⟨ω, _, hω⟩ := exists_mem_and_le_of_rpow_integral_rpow_le hp
    (ae_of_all P fun _ ↦ trivial) hg_nonneg hg_int hbound
  ⟨ω, hω⟩

/-- **$L^p$ norm realization** for normed-space-valued random variables: on a probability space
$(\Omega, P)$, if $p > 0$ and $f \in L^p(P)$, then there exists $\omega \in \Omega$ with
$\|f(\omega)\| \le (\int_\Omega \|f\|^p\,\mathrm{d}P)^{1/p}$. -/
theorem exists_rpow_integral_norm_rpow_le [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {f : Ω → E} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    ∃ ω, ‖f ω‖ ≤ (∫ ω', ‖f ω'‖ ^ p ∂P) ^ (1 / p) := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  exact exists_le_of_rpow_integral_rpow_le hp (fun ω ↦ norm_nonneg (f ω)) hint le_rfl

/-- **$L^p$ magnitude realization** for real-valued random variables: on a probability space
$(\Omega, P)$, if $p > 0$ and $f \in L^p(P)$, then there exists $\omega \in \Omega$ with
$|f(\omega)| \le (\int_\Omega |f|^p\,\mathrm{d}P)^{1/p}$. -/
theorem exists_rpow_integral_abs_rpow_le [IsProbabilityMeasure P] {f : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    ∃ ω, |f ω| ≤ (∫ ω', |f ω'| ^ p ∂P) ^ (1 / p) := by
  simpa only [Real.norm_eq_abs] using exists_rpow_integral_norm_rpow_le hp hf

end RealizationAndLyapunov

/-! ### Euclidean unit cube $[0, 1]^d$ and its uniform probability measure -/

section EuclideanUnitCube

/-- The closed Euclidean unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}

/-- Definitional expansion of `ProbabilityTheory.euclideanUnitCube`. -/
theorem euclideanUnitCube_def (d : ℕ) :
    euclideanUnitCube d = {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `ProbabilityTheory.euclideanUnitCube`. -/
@[simp, grind =]
theorem mem_euclideanUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanUnitCube d ↔ ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Preimage identification of `ProbabilityTheory.euclideanUnitCube` under `WithLp.ofLp`. -/
theorem euclideanUnitCube_eq_preimage_univ_pi (d : ℕ) :
    euclideanUnitCube d = WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1) :=
  Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩

/-- The origin belongs to `ProbabilityTheory.euclideanUnitCube d`. -/
theorem zero_mem_euclideanUnitCube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ euclideanUnitCube d := fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- `ProbabilityTheory.euclideanUnitCube d` is nonempty for every $d \in \mathbb{N}$. -/
theorem nonempty_euclideanUnitCube (d : ℕ) : (euclideanUnitCube d).Nonempty :=
  ⟨0, zero_mem_euclideanUnitCube d⟩

/-- `ProbabilityTheory.euclideanUnitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_euclideanUnitCube (d : ℕ) : IsCompact (euclideanUnitCube d) := by
  rw [show euclideanUnitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1) from
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨_, hy, h⟩ i ↦ h ▸ hy i trivial⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- `ProbabilityTheory.euclideanUnitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_euclideanUnitCube (d : ℕ) : IsClosed (euclideanUnitCube d) :=
  (isCompact_euclideanUnitCube d).isClosed

/-- `ProbabilityTheory.euclideanUnitCube d` is Borel measurable. -/
theorem measurableSet_euclideanUnitCube (d : ℕ) : MeasurableSet (euclideanUnitCube d) :=
  (isClosed_euclideanUnitCube d).measurableSet

/-- Every point $x \in [0, 1]^d$ satisfies $\|x\| \le \sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_euclideanUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanUnitCube d) : ‖x‖ ≤ √(d : ℝ) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := sum_le_sum fun i _ ↦ by
        rw [Real.norm_of_nonneg (hx i).1]; nlinarith [(hx i).1, (hx i).2]
    _ = (d : ℝ) := by simp

/-- The $d$-dimensional Lebesgue volume of `ProbabilityTheory.euclideanUnitCube d` equals $1$. -/
@[simp]
theorem volume_euclideanUnitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclideanUnitCube d) = 1 := by
  rw [euclideanUnitCube_eq_preimage_univ_pi,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

/-- The uniform probability measure on the closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$,
defined by restricting Lebesgue measure to `ProbabilityTheory.euclideanUnitCube d`. -/
noncomputable def euclideanUnitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (euclideanUnitCube d)

/-- Definitional expansion of `ProbabilityTheory.euclideanUnitCubeMeasure`. -/
theorem euclideanUnitCubeMeasure_def (d : ℕ) :
    euclideanUnitCubeMeasure d = volume.restrict (euclideanUnitCube d) := rfl

/-- `ProbabilityTheory.euclideanUnitCubeMeasure d` is a probability measure on
`EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureEuclideanUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (euclideanUnitCubeMeasure d) :=
  ⟨by rw [euclideanUnitCubeMeasure_def, Measure.restrict_apply_univ, volume_euclideanUnitCube]⟩

/-- Integration against `ProbabilityTheory.euclideanUnitCubeMeasure d` coincides with the set
integral over `ProbabilityTheory.euclideanUnitCube d`. -/
@[simp]
theorem integral_euclideanUnitCubeMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂euclideanUnitCubeMeasure d = ∫ x in euclideanUnitCube d, f x := rfl

/-- The Euclidean norm $x \mapsto \|x\|$ belongs to $L^p$ under
`ProbabilityTheory.euclideanUnitCubeMeasure d` for every exponent $p \in [0, \infty]$. -/
theorem memLp_norm_euclideanUnitCubeMeasure (d : ℕ) (p : ℝ≥0∞) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) p (euclideanUnitCubeMeasure d) := by
  refine MemLp.of_bound (by fun_prop) √(d : ℝ) ?_
  filter_upwards [ae_restrict_mem (measurableSet_euclideanUnitCube d)] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg x)]; exact norm_le_sqrt_of_mem_euclideanUnitCube hx

/-- For every $d \in \mathbb{N}$ and $q > 0$, the $L^q$ norm of $x \mapsto \|x\|$ on the Euclidean
unit cube $[0, 1]^d$ satisfies
$\bigl(\int_{[0, 1]^d} \|x\|^q\,\mathrm{d}x\bigr)^{1/q} \le d^{1/2}$. -/
theorem rpow_integral_norm_euclideanUnitCubeMeasure_le (d : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ x, ‖x‖ ^ q ∂euclideanUnitCubeMeasure d) ^ (1 / q) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
      (euclideanUnitCubeMeasure d) := by
    have h := (memLp_norm_euclideanUnitCubeMeasure d (ENNReal.ofReal q)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_of_nonneg (norm_nonneg _)] using h
  have hle : ∫ x, ‖x‖ ^ q ∂euclideanUnitCubeMeasure d ≤ ((d : ℝ) ^ (1 / 2 : ℝ)) ^ q := by
    have hae : ∀ᵐ x ∂euclideanUnitCubeMeasure d, ‖x‖ ^ q ≤ ((d : ℝ) ^ (1 / 2 : ℝ)) ^ q := by
      filter_upwards [ae_restrict_mem (measurableSet_euclideanUnitCube d)] with x hx
      exact Real.rpow_le_rpow (norm_nonneg x)
        (Real.sqrt_eq_rpow (d : ℝ) ▸ norm_le_sqrt_of_mem_euclideanUnitCube hx) hq.le
    exact (integral_mono_ae hint (integrable_const _) hae).trans (by simp)
  calc (∫ x, ‖x‖ ^ q ∂euclideanUnitCubeMeasure d) ^ (1 / q)
      ≤ (((d : ℝ) ^ (1 / 2 : ℝ)) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hle
          (by positivity)
    _ = (d : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _),
          mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Lyapunov $L^p \le L^q$ inequality on the Euclidean unit cube $[0, 1]^d$: for $0 < p \le q$ and
$f \in L^q([0, 1]^d)$,
$\bigl(\int_{[0, 1]^d} |f(x)|^p\,\mathrm{d}x\bigr)^{1/p} \le
\bigl(\int_{[0, 1]^d} |f(x)|^q\,\mathrm{d}x\bigr)^{1/q}$. -/
theorem rpow_setIntegral_euclideanUnitCube_abs_rpow_le_of_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) (euclideanUnitCubeMeasure d)) :
    (∫ x in euclideanUnitCube d, |f x| ^ p) ^ (1 / p) ≤
      (∫ x in euclideanUnitCube d, |f x| ^ q) ^ (1 / q) := by
  simpa only [← integral_euclideanUnitCubeMeasure] using
    rpow_integral_abs_rpow_mono hp hpq hf

end EuclideanUnitCube

/-! ### Rio / Marcinkiewicz–Zygmund $L^p$ ($p \ge 2$) inequality and Monte Carlo error bounds -/

section RioMarcinkiewiczZygmund

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |s| ^ (p - 2) * s) s := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hd := (hasDerivAt_neg s).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')
    refine (hd.congr_of_eventuallyEq
      ((eventually_lt_nhds hs).mono fun x hx ↦ by dsimp only; rw [abs_of_neg hx])).congr_deriv ?_
    rw [abs_of_neg hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hs),
      Real.rpow_one]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow (by linarith : p ≠ 0), zero_add, sub_zero, mul_zero,
      smul_eq_mul]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        (by fun_prop : Continuous fun t : ℝ ↦ |t| ^ (p - 1)).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (p - 1)) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      show p = 1 + (p - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one,
      inv_mul_cancel_left₀ ht_pos.ne']; simp
  · have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * s ^ (p - 1)) s := by
      simpa using (hasDerivAt_id s).rpow_const (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun x hx ↦ by dsimp only; rw [abs_of_pos hx])).congr_deriv ?_
    rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]; ring

private lemma hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |s| ^ (p - 2)) s := by
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 s] fun x : ℝ ↦ -((-x) ^ (p - 1)) :=
      (eventually_lt_nhds hs).mono fun x hx ↦ by
        dsimp only; rw [abs_of_neg hx, show p - 1 = (p - 2) + 1 by ring,
          Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]; ring
    refine ((((hasDerivAt_neg s).rpow_const (p := p - 1)
      (Or.inl (neg_pos.mpr hs).ne')).fun_neg).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hs, show (p - 1) - 1 = p - 2 by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow hp2.ne', zero_add, mul_zero, sub_zero, smul_eq_mul]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp2.ne'] using
        (by fun_prop : Continuous fun t : ℝ ↦ |t| ^ (p - 2)).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds
    refine hlim.congr' <| eventually_nhdsWithin_of_forall fun t ht ↦ by
      dsimp only
      rw [← mul_assoc, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ (mem_compl_singleton_iff.mp ht),
        mul_one]
  · have hev : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ (p - 1) :=
      (eventually_gt_nhds hs).mono fun x hx ↦ by
        dsimp only; rw [abs_of_pos hx, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx,
          Real.rpow_one]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * s ^ ((p - 1) - 1)) s := by
      simpa using (hasDerivAt_id s).rpow_const (p := p - 1) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hs, show (p - 1) - 1 = p - 2 by ring]

private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma hasDerivAt_integral_abs_add_mul_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ} (hp : 2 < p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω, |X ω + t * Y ω| ^ p ∂P)
      (∫ ω, p * |X ω + t₀ * Y ω| ^ (p - 2) * (X ω + t₀ * Y ω) * Y ω ∂P) t₀ ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂P)
      (∫ ω, p * (p - 1) * |X ω + t₀ * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P) t₀ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hdom : Integrable (fun ω ↦ (|X ω| + |Y ω|) ^ p) P := by
    have h : MemLp (fun ω ↦ ‖X ω‖ + ‖Y ω‖) (ENNReal.ofReal p) P := hX.norm.add hY.norm
    exact (integrable_abs_rpow_of_memLp hp0 (by simpa only [Real.norm_eq_abs] using h)).congr
      (ae_of_all P fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
  have hlin : ∀ t : ℝ, MemLp (fun ω ↦ X ω + t * Y ω) (ENNReal.ofReal p) P := fun t ↦
    hX.add (hY.const_mul t)
  have hcont_rpow : Continuous (fun r : ℝ ↦ |r| ^ (p - 2)) := by fun_prop
  have hF1_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω ↦ p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω) P := fun t ↦
    ((aestronglyMeasurable_const.mul
      (hcont_rpow.comp_aestronglyMeasurable (hlin t).aestronglyMeasurable)).mul
      (hlin t).aestronglyMeasurable).mul hY.aestronglyMeasurable
  have habs_add : ∀ (ω : Ω) {t : ℝ}, t ∈ Metric.ball t₀ 1 →
      |X ω + t * Y ω| ≤ 2 * (|X ω| + |Y ω|) := fun ω {t} ht ↦ by
    have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have ht₀_abs : |t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht₀.1], ht₀.2⟩
    have ht_le : |t| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    calc |X ω + t * Y ω| ≤ |X ω| + |t| * |Y ω| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |X ω| + 2 * |Y ω| := by gcongr
      _ ≤ 2 * (|X ω| + |Y ω|) := by linarith [abs_nonneg (X ω)]
  have hbound1 : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ 1,
      ‖p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω‖ ≤
        p * (2 : ℝ) ^ (p - 1) * (|X ω| + |Y ω|) ^ p := ae_of_all P fun ω t ht ↦ by
    have hS : 0 ≤ |X ω| + |Y ω| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hlin_le := habs_add ω ht
    have hprod : |X ω + t * Y ω| ^ (p - 2) * |X ω + t * Y ω| = |X ω + t * Y ω| ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
      rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc p, hprod]
    calc p * |X ω + t * Y ω| ^ (p - 1) * |Y ω|
        ≤ p * (2 * (|X ω| + |Y ω|)) ^ (p - 1) * (|X ω| + |Y ω|) := by
          gcongr; linarith [abs_nonneg (X ω)]
      _ = p * (2 : ℝ) ^ (p - 1) * (|X ω| + |Y ω|) ^ p := by
          have hpow : (|X ω| + |Y ω|) ^ (p - 1) * (|X ω| + |Y ω|) = (|X ω| + |Y ω|) ^ p := by
            conv_rhs => rw [show p = (p - 1) + 1 by ring]
            rw [Real.rpow_add' hS (by linarith), Real.rpow_one]
          rw [Real.mul_rpow (by positivity) hS, ← hpow]; ring
  have hbound2 : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ 1,
      ‖p * (p - 1) * |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2‖ ≤
        p * (p - 1) * (2 : ℝ) ^ (p - 2) * (|X ω| + |Y ω|) ^ p := ae_of_all P fun ω t ht ↦ by
    have hS : 0 ≤ |X ω| + |Y ω| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hlin_le := habs_add ω ht
    have hY2 : Y ω ^ 2 ≤ (|X ω| + |Y ω|) ^ 2 := by
      rw [← sq_abs (Y ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (X ω)]) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc p * (p - 1) * |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2
        ≤ p * (p - 1) * (2 * (|X ω| + |Y ω|)) ^ (p - 2) * (|X ω| + |Y ω|) ^ 2 := by gcongr
      _ = p * (p - 1) * (2 : ℝ) ^ (p - 2) * (|X ω| + |Y ω|) ^ p := by
          have hpow : (|X ω| + |Y ω|) ^ (p - 2) * (|X ω| + |Y ω|) ^ 2 = (|X ω| + |Y ω|) ^ p := by
            rw [← Real.rpow_two, ← Real.rpow_add' hS (by linarith)]; congr 1; ring
          rw [Real.mul_rpow (by positivity) hS, ← hpow]; ring
  have hinner : ∀ (ω : Ω) (t : ℝ), HasDerivAt (fun s : ℝ ↦ X ω + s * Y ω) (Y ω) t := fun ω t ↦ by
    simpa using ((hasDerivAt_id t).mul_const (Y ω)).const_add (X ω)
  have hstep1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (integrable_abs_rpow_of_memLp hp0 (hlin t)).aestronglyMeasurable)
    (integrable_abs_rpow_of_memLp hp0 (hlin t₀)) (hF1_meas t₀)
    hbound1 (hdom.const_mul (p * (2 : ℝ) ^ (p - 1))) (ae_of_all P fun ω t _ ↦ by
      simpa [Function.comp_def] using (hasDerivAt_abs_rpow hp (X ω + t * Y ω)).comp t (hinner ω t))
  have hstep2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) (Eventually.of_forall hF1_meas) hstep1.1
    ((aestronglyMeasurable_const.mul
      (hcont_rpow.comp_aestronglyMeasurable (hlin t₀).aestronglyMeasurable)).mul
      (show AEStronglyMeasurable (fun ω ↦ Y ω ^ 2) P from hY.aestronglyMeasurable.pow 2))
    hbound2 (hdom.const_mul (p * (p - 1) * (2 : ℝ) ^ (p - 2))) (ae_of_all P fun ω t _ ↦ by
      have hsc := (((hasDerivAt_abs_rpow_mul hp (X ω + t * Y ω)).comp t (hinner ω t)).const_mul
        p).mul_const (Y ω)
      exact (hsc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]; ring)).congr_deriv (by ring))
  exact ⟨hstep1.2, hstep2.2⟩

private lemma integral_abs_rpow_mul_sq_le_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {p : ℝ} (hp : 2 < p)
    (hU : MemLp U (ENNReal.ofReal p) P) (hV : MemLp V (ENNReal.ofReal p) P) :
    ∫ ω, |U ω| ^ (p - 2) * V ω ^ 2 ∂P ≤
      (∫ ω, |U ω| ^ p ∂P) ^ ((p - 2) / p) * (∫ ω, |V ω| ^ p ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set r : ℝ := p / (p - 2)
  set s : ℝ := p / 2
  have hconj : r.HolderConjugate s := Real.holderConjugate_iff.mpr
    ⟨by rw [lt_div_iff₀ hp2]; linarith, by simp only [r, s]; field_simp [hp0.ne', hp2.ne']; ring⟩
  have hUr_eq : ∀ ω, (|U ω| ^ (p - 2)) ^ r = |U ω| ^ p := fun ω ↦ by
    rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; simp only [r]; field_simp [hp2.ne']
  have hVs_eq : ∀ ω, (V ω ^ 2) ^ s = |V ω| ^ p := fun ω ↦ by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; simp only [s]; push_cast; field_simp
  have hUr : MemLp (fun ω ↦ |U ω| ^ (p - 2)) (ENNReal.ofReal r) P := by
    rw [← integrable_norm_rpow_iff
      ((by fun_prop : Continuous fun x : ℝ ↦ |x| ^ (p - 2)).comp_aestronglyMeasurable
        hU.aestronglyMeasurable) (ENNReal.ofReal_pos.mpr hconj.pos).ne' ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hconj.nonneg, Real.norm_eq_abs]
    exact (integrable_abs_rpow_of_memLp hp0 hU).congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hUr_eq])
  have hVs : MemLp (fun ω ↦ V ω ^ 2) (ENNReal.ofReal s) P := by
    rw [← integrable_norm_rpow_iff
      (show AEStronglyMeasurable (fun ω ↦ V ω ^ 2) P from hV.aestronglyMeasurable.pow 2)
      (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne' ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hconj.symm.nonneg, Real.norm_eq_abs]
    exact (integrable_abs_rpow_of_memLp hp0 hV).congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [abs_of_nonneg (sq_nonneg (V ω)), hVs_eq])
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) (p - 2))
    (ae_of_all P fun ω ↦ sq_nonneg (V ω)) hUr hVs
  simp_rw [hUr_eq, hVs_eq] at hhold
  rwa [show 1 / r = (p - 2) / p by simp only [r]; field_simp [hp0.ne', hp2.ne'],
    show 1 / s = 2 / p by simp only [s]; field_simp [hp0.ne']] at hhold

/-- **Two-step Rio $L^p$ smoothness inequality** ($p \ge 2$): for independent real-valued random
variables $X, Y \in L^p(P)$ on a probability space $(\Omega, P)$ with $\mathbb{E}[Y] = 0$,
$\bigl(\mathbb{E}[|X + Y|^p]\bigr)^{2/p} \le \bigl(\mathbb{E}[|X|^p]\bigr)^{2/p} +
(p - 1)\,\bigl(\mathbb{E}[|Y|^p]\bigr)^{2/p}$. -/
theorem rpow_integral_abs_add_rpow_le_of_indepFun_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P)
    (hXY : X ⟂ᵢ[P] Y) (hYmean : ∫ ω, Y ω ∂P = 0) :
    (∫ ω, |X ω + Y ω| ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, |X ω| ^ p ∂P) ^ (2 / p) + (p - 1) * (∫ ω, |Y ω| ^ p ∂P) ^ (2 / p) := by
  rcases hp.eq_or_lt with rfl | hp2
  · norm_num only [Real.rpow_two, sq_abs, Real.rpow_one, one_mul]
    have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := by
      simpa only [Real.rpow_two, sq_abs] using integrable_abs_rpow_of_memLp two_pos hX
    have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := by
      simpa only [Real.rpow_two, sq_abs] using integrable_abs_rpow_of_memLp two_pos hY
    have hXY_int : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P :=
      (hXY.integrable_mul (hX.integrable (by norm_num)) (hY.integrable (by norm_num))).const_mul 2
    have hcross : ∫ ω, X ω * Y ω ∂P = 0 := by
      have h := hXY.integral_fun_comp_mul_comp hX.aestronglyMeasurable.aemeasurable
        hY.aestronglyMeasurable.aemeasurable (f := id) (g := id)
        aestronglyMeasurable_id aestronglyMeasurable_id
      dsimp only [id_eq] at h; rw [h, hYmean, mul_zero]
    rw [show (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ (X ω ^ 2 + 2 * (X ω * Y ω)) + Y ω ^ 2 by
      ext ω; ring, integral_add (show Integrable (fun ω ↦ X ω ^ 2 + 2 * (X ω * Y ω)) P from
        hX2.add hXY_int) hY2, integral_add hX2 hXY_int, integral_const_mul, hcross]
    linarith
  · have hp0 : 0 < p := by linarith
    have hpp1 : 0 ≤ p * (p - 1) := by nlinarith
    set h : ℝ → ℝ := fun t ↦ ∫ ω, |X ω + t * Y ω| ^ p ∂P
    set h1 : ℝ → ℝ := fun t ↦ ∫ ω, p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂P
    set h2 : ℝ → ℝ := fun t ↦ ∫ ω, p * (p - 1) * |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P
    set c : ℝ := (∫ ω, |Y ω| ^ p ∂P) ^ (2 / p)
    have hc_nonneg : 0 ≤ c :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    have hh_nonneg : ∀ t : ℝ, 0 ≤ h t := fun _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hh1_zero : h1 0 = 0 := by
      have hfac := hXY.integral_fun_comp_mul_comp hX.aestronglyMeasurable.aemeasurable
        hY.aestronglyMeasurable.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ p * |x| ^ (p - 2) * x).aestronglyMeasurable
        aestronglyMeasurable_id
      dsimp only [id_eq] at hfac; simp only [h1, zero_mul, add_zero]; rw [hfac, hYmean, mul_zero]
    have hstep_eps : ∀ ε : ℝ, 0 < ε →
        (h 1 + ε) ^ (2 / p) ≤ (h 0 + ε) ^ (2 / p) + (p - 1) * c := fun ε hε ↦ by
      set u : ℝ → ℝ := fun t ↦ (h t + ε) ^ (2 / p)
      set u1 : ℝ → ℝ := fun t ↦ (2 / p) * (h t + ε) ^ (2 / p - 1) * h1 t
      set v : ℝ → ℝ := fun t ↦ u t - (p - 1) * c * t ^ 2
      set v1 : ℝ → ℝ := fun t ↦ u1 t - 2 * (p - 1) * c * t
      have hv_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (v1 t) t := fun t ht ↦ by
        have hd := (hasDerivAt_integral_abs_add_mul_rpow hp2 hX hY ht).1
        have hpos : 0 < h t + ε := by linarith [hh_nonneg t]
        have hu : HasDerivAt u (u1 t) t :=
          ((hd.add_const ε).rpow_const (p := 2 / p) (Or.inl hpos.ne')).congr_deriv
            (by simp only [u1, h, h1]; ring)
        exact hu.sub (((hasDerivAt_pow 2 t).const_mul ((p - 1) * c)).congr_deriv (by ring))
      have hv1_deriv_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt v1 d t ∧ d ≤ 0 :=
        fun t ht ↦ by
          have ⟨hd1, hd2⟩ := hasDerivAt_integral_abs_add_mul_rpow hp2 hX hY ht
          have hpos : 0 < h t + ε := by linarith [hh_nonneg t]
          have hrpow_d : HasDerivAt (fun s : ℝ ↦ (h s + ε) ^ (2 / p - 1))
              ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t) t :=
            (((hd1.add_const ε).rpow_const (p := 2 / p - 1) (Or.inl hpos.ne')).congr_deriv <| by
              change h1 t * (2 / p - 1) * (h t + ε) ^ (2 / p - 1 - 1) = _
              rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring]; ring)
          have hu1_d : HasDerivAt u1
              ((2 / p) * ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t * h1 t +
                (h t + ε) ^ (2 / p - 1) * h2 t)) t := by
            have hmul := (hrpow_d.fun_mul hd2).const_mul (2 / p)
            rw [show (fun s : ℝ ↦ (2 / p) * ((h s + ε) ^ (2 / p - 1) * h1 s)) = u1 by
              ext s; simp only [u1]; ring] at hmul
            exact hmul.congr_deriv (by change (2 / p) * (_ * h1 t + _ * h2 t) = _; ring)
          refine ⟨_, hu1_d.sub (by simpa using (hasDerivAt_id t).const_mul (2 * (p - 1) * c)), ?_⟩
          have hterm1 : (2 / p) * ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t * h1 t) ≤ 0 := by
            have hle := mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr ((div_le_one hp0).mpr hp2.le))
              (mul_nonneg (Real.rpow_nonneg hpos.le (2 / p - 2)) (mul_self_nonneg (h1 t)))
            nlinarith [div_pos two_pos hp0]
          have hh2_eps : h2 t ≤ p * (p - 1) * (h t + ε) ^ ((p - 2) / p) * c := by
            have hhold := integral_abs_rpow_mul_sq_le_holder hp2 (hX.add (hY.const_mul t)) hY
            have hmono := Real.rpow_le_rpow (hh_nonneg t) (by linarith : h t ≤ h t + ε)
              (by positivity : 0 ≤ (p - 2) / p)
            rw [show h2 t = p * (p - 1) * ∫ ω, |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P by
              simp only [h2, ← integral_const_mul, mul_assoc]]
            calc p * (p - 1) * ∫ ω, |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P
                ≤ p * (p - 1) * ((h t) ^ ((p - 2) / p) * c) := mul_le_mul_of_nonneg_left hhold hpp1
              _ ≤ p * (p - 1) * (h t + ε) ^ ((p - 2) / p) * c := by
                  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmono hpp1) hc_nonneg
          have hexp_cancel : (h t + ε) ^ (2 / p - 1) * (h t + ε) ^ ((p - 2) / p) = 1 := by
            rw [← Real.rpow_add hpos, show 2 / p - 1 + (p - 2) / p = 0 by
              field_simp [hp0.ne']; ring, Real.rpow_zero]
          have hterm2 : (2 / p) * ((h t + ε) ^ (2 / p - 1) * h2 t) ≤ 2 * (p - 1) * c :=
            calc (2 / p) * ((h t + ε) ^ (2 / p - 1) * h2 t)
                ≤ (2 / p) * ((h t + ε) ^ (2 / p - 1) *
                    (p * (p - 1) * (h t + ε) ^ ((p - 2) / p) * c)) := by gcongr
              _ = (2 / p) * (p * (p - 1) * c) *
                    ((h t + ε) ^ (2 / p - 1) * (h t + ε) ^ ((p - 2) / p)) := by ring
              _ = 2 * (p - 1) * c := by rw [hexp_cancel, mul_one]; field_simp [hp0.ne']
          linarith
      have hv1_anti : AntitoneOn v1 (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hv1_deriv_nonpos t ht).choose_spec.1.continuousAt.continuousWithinAt)
        (fun t ht ↦ ((hv1_deriv_nonpos t (interior_subset ht)).choose_spec.1).differentiableAt
          |>.differentiableWithinAt)
        (fun t ht ↦ by
          have ⟨hd, hle⟩ := (hv1_deriv_nonpos t (interior_subset ht)).choose_spec; rwa [hd.deriv])
      have hv_anti : AntitoneOn v (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hv_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hv_deriv t (interior_subset ht)).deriv]
          have h0 : v1 0 = 0 := by simp [v1, u1, hh1_zero]
          linarith [hv1_anti ⟨le_rfl, zero_le_one⟩ (interior_subset ht) (interior_subset ht).1])
      have hv10 : v 1 ≤ v 0 := hv_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      simp only [v, u, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at hv10
      linarith
    have hlim : ∀ a : ℝ, Tendsto (fun ε : ℝ ↦ (a + ε) ^ (2 / p)) (𝓝[>] 0) (𝓝 (a ^ (2 / p))) :=
      fun a ↦ by
        simpa using ((continuous_const.add continuous_id).rpow_const
          fun _ ↦ Or.inr (by positivity : 0 ≤ 2 / p)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    simpa [h, c] using le_of_tendsto_of_tendsto (hlim (h 1)) ((hlim (h 0)).add tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ hstep_eps ε hε)

private lemma rpow_two_div_integral_abs_sum_le_of_iIndepFun_mean_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    {X : Fin M → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin M, MemLp (X i) (ENNReal.ofReal p) P)
    (hindep : iIndepFun X P) (hmean : ∀ i : Fin M, ∫ ω, X i ω ∂P = 0) (s : Finset (Fin M)) :
    (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (2 / p) ≤
      (p - 1) * ∑ i ∈ s, (∫ ω, |X i ω| ^ p ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne', Real.zero_rpow (div_pos two_pos hp0).ne']
  | @insert j t hjt ih =>
    have hSt_eq : (∑ i ∈ t, X i) = fun ω ↦ ∑ i ∈ t, X i ω := by ext ω; simp
    have htwo := rpow_integral_abs_add_rpow_le_of_indepFun_mean_zero hp
      (hSt_eq ▸ memLp_finsetSum' t fun i _ ↦ hX i) (hX j)
      (hSt_eq ▸ hindep.indepFun_finsetSum_of_notMem₀
        (fun i ↦ (hX i).aestronglyMeasurable.aemeasurable) hjt) (hmean j)
    rw [show ∫ ω, |∑ i ∈ insert j t, X i ω| ^ p ∂P = ∫ ω, |(∑ i ∈ t, X i ω) + X j ω| ^ p ∂P from
      integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [sum_insert hjt, add_comm]),
      sum_insert hjt, mul_add]; linarith

/-- **Rio / Marcinkiewicz–Zygmund $L^p$ ($p \ge 2$) inequality** for finite sums of mutually
independent mean-zero real random variables:
$\bigl(\mathbb{E}[|\sum_{i=1}^M X_i|^p]\bigr)^{1/p} \le
\sqrt{p - 1}\,\bigl(\sum_{i=1}^M (\mathbb{E}[|X_i|^p])^{2/p}\bigr)^{1/2}$. -/
theorem rpow_integral_abs_sum_le_of_iIndepFun_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {X : Fin M → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin M, MemLp (X i) (ENNReal.ofReal p) P)
    (hindep : iIndepFun X P) (hmean : ∀ i : Fin M, ∫ ω, X i ω ∂P = 0) :
    (∫ ω, |∑ i : Fin M, X i ω| ^ p ∂P) ^ (1 / p) ≤
      √(p - 1) * (∑ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have h1 := rpow_two_div_integral_abs_sum_le_of_iIndepFun_mean_zero hp hX hindep hmean univ
  have hnonneg : 0 ≤ ∫ ω, |∑ i : Fin M, X i ω| ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum_nonneg : 0 ≤ ∑ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (2 / p) :=
    sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  calc (∫ ω, |∑ i : Fin M, X i ω| ^ p ∂P) ^ (1 / p)
      = ((∫ ω, |∑ i : Fin M, X i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hnonneg]; congr 1; field_simp [hp0.ne']
    _ ≤ ((p - 1) * ∑ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) h1 (by positivity)
    _ = √(p - 1) * (∑ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by linarith) hsum_nonneg, ← Real.sqrt_eq_rpow]

/-- **Monte Carlo $L^p$ ($p \ge 2$) sample-average error bound**: for $M \ge 1$ mutually independent
random variables $(X_i)_{i \in \mathrm{Fin}\,M}$ in $L^p(P)$ with common mean
$\mathbb{E}[X_i] = \mathbb{E}[X_{i_0}]$ and uniform $L^p$ bound $\|X_i\|_p \le C$,
$\bigl(\mathbb{E}[|\mathbb{E}[X_{i_0}] - M^{-1}\sum_{i} X_i|^p]\bigr)^{1/p} \le
2\sqrt{p - 1}\,M^{-1/2}\,C$. -/
theorem rpow_integral_abs_integral_sub_sampleAvg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (i₀ : Fin M) {X : Fin M → Ω → ℝ}
    {p C : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin M, MemLp (X i) (ENNReal.ofReal p) P) (hindep : iIndepFun X P)
    (hmean : ∀ i : Fin M, ∫ ω, X i ω ∂P = ∫ ω, X i₀ ω ∂P)
    (hbound : ∀ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (1 / p) ≤ C) :
    (∫ ω, |(∫ ω', X i₀ ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω| ^ p ∂P) ^ (1 / p) ≤
      2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr i₀.pos
  have hC_nonneg : 0 ≤ C :=
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _).trans
      (hbound i₀)
  set m : ℝ := ∫ ω', X i₀ ω' ∂P
  set Y : Fin M → Ω → ℝ := fun i ω ↦ m - X i ω
  have hY_Lp : ∀ i : Fin M, MemLp (Y i) (ENNReal.ofReal p) P := fun i ↦ (memLp_const m).sub (hX i)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ x ↦ m - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hY_mean : ∀ i : Fin M, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [integral_sub (integrable_const m) ((hX i).integrable h1p), integral_const, probReal_univ,
      one_smul, hmean i, sub_self]
  have hm_le : |m| ≤ C :=
    calc |m| = ‖∫ ω', X i₀ ω' ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω', ‖X i₀ ω'‖ ∂P := norm_integral_le_integral_norm _
      _ = (∫ ω', |X i₀ ω'| ^ (1 : ℝ) ∂P) ^ (1 / (1 : ℝ)) := by simp [Real.norm_eq_abs]
      _ ≤ C := (rpow_integral_abs_rpow_mono zero_lt_one (by linarith) (hX i₀)).trans (hbound i₀)
  have hY_bound : ∀ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (1 / p) ≤ 2 * C := fun i ↦ by
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(memLp_const m).eLpNorm_ne_top, (hX i).eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (f := fun _ : Ω ↦ m) (g := X i) (μ := P) h1p)
    rw [ENNReal.toReal_add (memLp_const m).eLpNorm_ne_top (hX i).eLpNorm_ne_top] at hreal
    change lpNorm (Y i) (ENNReal.ofReal p) P ≤
      lpNorm (fun _ : Ω ↦ m) (ENNReal.ofReal p) P + lpNorm (X i) (ENNReal.ofReal p) P at hreal
    rw [lpNorm_ofReal_eq_rpow_integral_norm_rpow hp0 (hY_Lp i).aestronglyMeasurable,
      lpNorm_ofReal_eq_rpow_integral_norm_rpow hp0 aestronglyMeasurable_const,
      lpNorm_ofReal_eq_rpow_integral_norm_rpow hp0 (hX i).aestronglyMeasurable] at hreal
    simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hreal
    rw [← Real.rpow_mul (abs_nonneg m), mul_one_div_cancel hp0.ne', Real.rpow_one] at hreal
    linarith [hbound i]
  have hrew : (fun ω ↦ |m - (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω| ^ p) =
      fun ω ↦ ((M : ℝ)⁻¹) ^ p * |∑ i : Fin M, Y i ω| ^ p := by
    ext ω
    have hdiff : m - (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω = (M : ℝ)⁻¹ * ∑ i : Fin M, Y i ω := by
      simp only [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [inv_mul_cancel_left₀ hMpos.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hMpos),
      Real.mul_rpow (inv_nonneg.mpr hMpos.le) (abs_nonneg _)]
  have hrio := rpow_integral_abs_sum_le_of_iIndepFun_mean_zero hp hY_Lp hY_indep hY_mean
  have hsum_rpow : (∑ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
      (M : ℝ) ^ (1 / 2 : ℝ) * (2 * C) := by
    have hsum_le : ∑ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (2 / p) ≤ (M : ℝ) * (2 * C) ^ 2 := by
      have hterm : ∀ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (2 / p) ≤ (2 * C) ^ 2 := fun i ↦ by
        rw [show (2 : ℝ) / p = (1 / p) * 2 by ring,
          Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p), Real.rpow_two]
        exact pow_le_pow_left₀
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
          (hY_bound i) 2
      simpa using sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) ↦ hterm i
    calc (∑ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ)
        ≤ ((M : ℝ) * (2 * C) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
          (sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
          hsum_le (by positivity)
      _ = (M : ℝ) ^ (1 / 2 : ℝ) * (2 * C) := by
          rw [Real.mul_rpow hMpos.le (sq_nonneg _), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]; norm_num
  have hMpow : (M : ℝ)⁻¹ * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hMpos]; norm_num
  rw [hrew, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hMpos.le) p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (inv_nonneg.mpr hMpos.le), mul_one_div_cancel hp0.ne', Real.rpow_one]
  calc (M : ℝ)⁻¹ * (∫ ω, |∑ i : Fin M, Y i ω| ^ p ∂P) ^ (1 / p)
      ≤ (M : ℝ)⁻¹ * (√(p - 1) * (∑ i : Fin M, (∫ ω, |Y i ω| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrio (inv_nonneg.mpr hMpos.le)
    _ ≤ (M : ℝ)⁻¹ * (√(p - 1) * ((M : ℝ) ^ (1 / 2 : ℝ) * (2 * C))) := by gcongr
    _ = 2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * C := by rw [← hMpow]; ring

/-- Corollary of `ProbabilityTheory.rpow_integral_abs_integral_sub_sampleAvg_le` replacing
$2\sqrt{p - 1}$ by the linear upper bound $2 p$ (via $\sqrt{p - 1} \le p / 2 \le p$ for $p \ge 2$).
-/
theorem rpow_integral_abs_integral_sub_sampleAvg_le_two_mul_p {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (i₀ : Fin M) {X : Fin M → Ω → ℝ}
    {p C : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin M, MemLp (X i) (ENNReal.ofReal p) P) (hindep : iIndepFun X P)
    (hmean : ∀ i : Fin M, ∫ ω, X i ω ∂P = ∫ ω, X i₀ ω ∂P)
    (hbound : ∀ i : Fin M, (∫ ω, |X i ω| ^ p ∂P) ^ (1 / p) ≤ C) :
    (∫ ω, |(∫ ω', X i₀ ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω| ^ p ∂P) ^ (1 / p) ≤
      2 * p * (M : ℝ) ^ (-(1 / 2 : ℝ)) * C := by
  have hC_nonneg : 0 ≤ C :=
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _).trans
      (hbound i₀)
  have hsqrt : √(p - 1) ≤ p := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hMpow : 0 ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  exact (rpow_integral_abs_integral_sub_sampleAvg_le i₀ hp hX hindep hmean hbound).trans (by gcongr)

end RioMarcinkiewiczZygmund

/-! ### Space-integrated Fubini Monte Carlo $L^p$ bounds on $P \otimes \nu$ -/

section ProductMonteCarlo

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure P] [SFinite ν]
  {M : ℕ} {X : Fin M → E → Ω → ℝ} {p : ℝ} {C : E → ℝ}

private lemma prod_sampleAvg_err_integrable_and_le (i₀ : Fin M) (hp : 2 ≤ p)
    (hXmeas : ∀ i : Fin M, AEStronglyMeasurable (fun z : Ω × E ↦ X i z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ i : Fin M, MemLp (X i x) (ENNReal.ofReal p) P)
    (hindep : ∀ x : E, iIndepFun (fun i ↦ X i x) P)
    (hmean : ∀ x : E, ∀ i : Fin M, ∫ ω, X i x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ i : Fin M, (∫ ω, |X i x ω| ^ p ∂P) ^ (1 / p) ≤ C x)
    (hC_int : Integrable (fun x : E ↦ (C x) ^ p) ν) :
    Integrable
      (fun z : Ω × E ↦
        |(∫ ω', X i₀ z.2 ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i z.2 z.1| ^ p) (P.prod ν) ∧
    (∫ z : Ω × E,
        |(∫ ω', X i₀ z.2 ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i z.2 z.1| ^ p ∂(P.prod ν)) ^
        (1 / p) ≤
      2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (C x) ^ p ∂ν) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set K : ℝ := 2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ))
  set F : Ω × E → ℝ :=
    fun z ↦ |(∫ ω', X i₀ z.2 ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i z.2 z.1| ^ p
  have hK_nonneg : 0 ≤ K := by positivity
  have hF_nn : ∀ z : Ω × E, 0 ≤ F z := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hF_meas : AEStronglyMeasurable F (P.prod ν) := by
    have hmean_m := (hXmeas i₀).prod_swap.integral_prod_right'
    have hsum_m := Finset.aestronglyMeasurable_fun_sum univ fun i _ ↦ hXmeas i
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
      (hmean_m.comp_snd.sub (aestronglyMeasurable_const.mul hsum_m))
  have hC_nonneg : ∀ x : E, 0 ≤ C x := fun x ↦
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _).trans
      (hbound x i₀)
  have hslice_int : ∀ x : E, Integrable (fun ω : Ω ↦ F (ω, x)) P := fun x ↦ by
    have h : (∑ i : Fin M, X i x) = fun ω ↦ ∑ i : Fin M, X i x ω := by ext ω; simp
    have hsumLp : MemLp (fun ω ↦ ∑ i : Fin M, X i x ω) (ENNReal.ofReal p) P :=
      h ▸ memLp_finsetSum' (univ : Finset (Fin M)) fun i _ ↦ hX x i
    exact integrable_abs_rpow_of_memLp hp0
      ((memLp_const (∫ ω', X i₀ x ω' ∂P)).sub (hsumLp.const_mul (M : ℝ)⁻¹))
  have hslice_le : ∀ x : E, ∫ ω : Ω, F (ω, x) ∂P ≤ K ^ p * (C x) ^ p := fun x ↦ by
    have hnn : 0 ≤ ∫ ω, F (ω, x) ∂P := integral_nonneg fun ω ↦ hF_nn (ω, x)
    calc ∫ ω, F (ω, x) ∂P
        = ((∫ ω, F (ω, x) ∂P) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ (K * C x) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
          (rpow_integral_abs_integral_sub_sampleAvg_le i₀ hp (hX x) (hindep x) (hmean x)
            (hbound x)) hp0.le
      _ = K ^ p * (C x) ^ p := Real.mul_rpow hK_nonneg (hC_nonneg x)
  have hlin : ∫⁻ z : Ω × E, ENNReal.ofReal (F z) ∂(P.prod ν) ≤
      ENNReal.ofReal (K ^ p * ∫ x : E, (C x) ^ p ∂ν) := by
    rw [lintegral_prod_symm (f := fun z ↦ ENNReal.ofReal (F z))
      (ENNReal.measurable_ofReal.comp_aemeasurable hF_meas.aemeasurable)]
    calc ∫⁻ x : E, ∫⁻ ω : Ω, ENNReal.ofReal (F (ω, x)) ∂P ∂ν
        = ∫⁻ x : E, ENNReal.ofReal (∫ ω : Ω, F (ω, x) ∂P) ∂ν :=
          lintegral_congr fun x ↦ (ofReal_integral_eq_lintegral_ofReal (hslice_int x)
            (ae_of_all P fun ω ↦ hF_nn (ω, x))).symm
      _ ≤ ∫⁻ x : E, ENNReal.ofReal (K ^ p * (C x) ^ p) ∂ν :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hslice_le x)
      _ = ENNReal.ofReal (K ^ p * ∫ x : E, (C x) ^ p ∂ν) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hC_int.const_mul (K ^ p))
            (ae_of_all ν fun x ↦ mul_nonneg (Real.rpow_nonneg hK_nonneg p)
              (Real.rpow_nonneg (hC_nonneg x) p))]
  have hint : Integrable F (P.prod ν) := ⟨hF_meas, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all (P.prod ν) hF_nn)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hCint_nn : 0 ≤ ∫ x : E, (C x) ^ p ∂ν :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hC_nonneg x) p
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all (P.prod ν) hF_nn)] at hlin
  have hprod_le := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hK_nonneg p) hCint_nn)).mp hlin
  calc (∫ z : Ω × E, F z ∂(P.prod ν)) ^ (1 / p)
      ≤ (K ^ p * ∫ x : E, (C x) ^ p ∂ν) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg hF_nn) hprod_le (by positivity)
    _ = K * (∫ x : E, (C x) ^ p ∂ν) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK_nonneg p) hCint_nn,
          ← Real.rpow_mul hK_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Joint product-space integrability of the $p$-th power Monte Carlo sample-average error on
$P \otimes \nu$ under pointwise $L^p$ bounds $C(x)$ with $C^p \in L^1(\nu)$. -/
theorem integrable_abs_integral_sub_sampleAvg_rpow_prod (i₀ : Fin M) (hp : 2 ≤ p)
    (hXmeas : ∀ i : Fin M, AEStronglyMeasurable (fun z : Ω × E ↦ X i z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ i : Fin M, MemLp (X i x) (ENNReal.ofReal p) P)
    (hindep : ∀ x : E, iIndepFun (fun i ↦ X i x) P)
    (hmean : ∀ x : E, ∀ i : Fin M, ∫ ω, X i x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ i : Fin M, (∫ ω, |X i x ω| ^ p ∂P) ^ (1 / p) ≤ C x)
    (hC_int : Integrable (fun x : E ↦ (C x) ^ p) ν) :
    Integrable (fun z : Ω × E ↦
      |(∫ ω', X i₀ z.2 ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i z.2 z.1| ^ p) (P.prod ν) :=
  (prod_sampleAvg_err_integrable_and_le i₀ hp hXmeas hX hindep hmean hbound hC_int).1

/-- **Product-space Monte Carlo $L^p$ ($p \ge 2$) error bound** on $P \otimes \nu$:
$\bigl(\int_{\Omega \times E} |\mathbb{E}[X_{i_0}(x)] - M^{-1}\sum_i X_i(x, \omega)|^p\,
\mathrm{d}(P \otimes \nu)\bigr)^{1/p} \le
2\sqrt{p - 1}\,M^{-1/2}\,\bigl(\int_E C(x)^p\,\nu(\mathrm{d}x)\bigr)^{1/p}$. -/
theorem rpow_integral_prod_abs_integral_sub_sampleAvg_le (i₀ : Fin M) (hp : 2 ≤ p)
    (hXmeas : ∀ i : Fin M, AEStronglyMeasurable (fun z : Ω × E ↦ X i z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ i : Fin M, MemLp (X i x) (ENNReal.ofReal p) P)
    (hindep : ∀ x : E, iIndepFun (fun i ↦ X i x) P)
    (hmean : ∀ x : E, ∀ i : Fin M, ∫ ω, X i x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ i : Fin M, (∫ ω, |X i x ω| ^ p ∂P) ^ (1 / p) ≤ C x)
    (hC_int : Integrable (fun x : E ↦ (C x) ^ p) ν) :
    (∫ z : Ω × E, |(∫ ω', X i₀ z.2 ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i z.2 z.1| ^ p
        ∂(P.prod ν)) ^ (1 / p) ≤
      2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (C x) ^ p ∂ν) ^ (1 / p) :=
  (prod_sampleAvg_err_integrable_and_le i₀ hp hXmeas hX hindep hmean hbound hC_int).2

/-- **Iterated space-integrated Monte Carlo $L^p$ ($p \ge 2$) error bound** (Fubini form):
$\bigl(\mathbb{E}_P\bigl[\int_E |\mathbb{E}[X_{i_0}(x)] - M^{-1}\sum_i X_i(x, \omega)|^p\,
\nu(\mathrm{d}x)\bigr]\bigr)^{1/p} \le
2\sqrt{p - 1}\,M^{-1/2}\,\bigl(\int_E C(x)^p\,\nu(\mathrm{d}x)\bigr)^{1/p}$. -/
theorem rpow_integral_integral_abs_integral_sub_sampleAvg_le (i₀ : Fin M) (hp : 2 ≤ p)
    (hXmeas : ∀ i : Fin M, AEStronglyMeasurable (fun z : Ω × E ↦ X i z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ i : Fin M, MemLp (X i x) (ENNReal.ofReal p) P)
    (hindep : ∀ x : E, iIndepFun (fun i ↦ X i x) P)
    (hmean : ∀ x : E, ∀ i : Fin M, ∫ ω, X i x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ i : Fin M, (∫ ω, |X i x ω| ^ p ∂P) ^ (1 / p) ≤ C x)
    (hC_int : Integrable (fun x : E ↦ (C x) ^ p) ν) :
    (∫ ω : Ω, (∫ x : E,
        |(∫ ω', X i₀ x ω' ∂P) - (M : ℝ)⁻¹ * ∑ i : Fin M, X i x ω| ^ p ∂ν) ∂P) ^ (1 / p) ≤
      2 * √(p - 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (C x) ^ p ∂ν) ^ (1 / p) := by
  have h := prod_sampleAvg_err_integrable_and_le i₀ hp hXmeas hX hindep hmean hbound hC_int
  rw [← integral_prod _ h.1]; exact h.2

end ProductMonteCarlo

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive membership witness on the nontrivial Euclidean space `EuclideanSpace ℝ (Fin 1)`:
the midpoint $1/2$ lies in `ProbabilityTheory.euclideanUnitCube 1`. -/
theorem half_mem_euclideanUnitCube_one :
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ euclideanUnitCube 1 :=
  fun _ ↦ by constructor <;> norm_num

/-- Negative membership witness on `EuclideanSpace ℝ (Fin 1)`:
the point $2$ does not lie in `ProbabilityTheory.euclideanUnitCube 1`. -/
theorem two_notMem_euclideanUnitCube_one :
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∉ euclideanUnitCube 1 :=
  fun h ↦ by have h0 := (h 0).2; norm_num at h0

/-- Exact sharpness witness at $p = 2$ for the Rio / Marcinkiewicz–Zygmund $L^p$ inequality:
on the nontrivial four-point product probability space `Fin 2 → Bool`, two independent symmetric
Rademacher variables satisfy all hypotheses of
`ProbabilityTheory.rpow_integral_abs_sum_le_of_iIndepFun_mean_zero` and achieve exact equality
$\bigl(\mathbb{E}[|X_0 + X_1|^2]\bigr)^{1/2} = \sqrt{2} =
\sqrt{2 - 1}\,\bigl(\sum_{i=0}^1 (\mathbb{E}[|X_i|^2])^{2/2}\bigr)^{1/2}$. -/
theorem exists_sharp_rpow_integral_abs_sum_rademacher :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P) (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      (∀ i, MemLp (X i) (ENNReal.ofReal 2) P) ∧ iIndepFun X P ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∫ ω, |∑ i : Fin 2, X i ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
        √((2 : ℝ) - 1) * (∑ i : Fin 2, (∫ ω, |X i ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ))) ^
          (1 / 2 : ℝ) := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ0 : Measure Bool := bernoulliMeasure true false pHalf
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ0)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ r (ω i)
  have hX_meas : ∀ i : Fin 2, Measurable (X i) := fun i ↦
    (measurable_of_finite r).comp (measurable_pi_apply i)
  have hX_Lp : ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal 2) P := fun i ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable 1 <| ae_of_all P fun ω ↦ by
      cases h : ω i <;> simp [X, r, h]
  have hindep : iIndepFun X P := iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ0) (X := fun _ b ↦ r b)
    (fun _ ↦ (measurable_of_finite r).aemeasurable)
  have hmean : ∀ i : Fin 2, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    rw [show ∫ ω, X i ω ∂P = ∫ b, r b ∂μ0 by
      rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ0) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_finite r).aestronglyMeasurable], integral_bernoulliMeasure]
    simp [r, pHalf]; norm_num
  have hsq : ∀ i : Fin 2, ∫ ω, |X i ω| ^ (2 : ℝ) ∂P = 1 := fun i ↦ by
    rw [show (fun ω ↦ |X i ω| ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) by
      ext ω; cases h : ω i <;> simp [X, r, h], integral_const, probReal_univ, one_smul]
  have hcross : ∫ ω, X 0 ω * X 1 ω ∂P = 0 := by
    have h := (hindep.indepFun (by decide : (0 : Fin 2) ≠ 1)).integral_fun_comp_mul_comp
      (hX_meas 0).aemeasurable (hX_meas 1).aemeasurable (f := id) (g := id)
      aestronglyMeasurable_id aestronglyMeasurable_id
    dsimp only [id_eq] at h; rw [h, hmean 0, hmean 1, mul_zero]
  have hsum_sq : ∫ ω, |∑ i : Fin 2, X i ω| ^ (2 : ℝ) ∂P = 2 := by
    rw [show (fun ω ↦ |∑ i : Fin 2, X i ω| ^ (2 : ℝ)) =
        fun ω ↦ (|X 0 ω| ^ (2 : ℝ) + 2 * (X 0 ω * X 1 ω)) + |X 1 ω| ^ (2 : ℝ) by
      ext ω; rw [Fin.sum_univ_two, Real.rpow_two, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs,
        sq_abs]; ring,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      hsq 0, hsq 1, hcross]; norm_num
  refine ⟨P, inferInstance, X, hX_Lp, hindep, hmean, ?_⟩
  rw [hsum_sq, Fin.sum_univ_two, hsq 0, hsq 1]; norm_num

/-- Sharpness of the mean-zero hypothesis in
`ProbabilityTheory.rpow_integral_abs_add_rpow_le_of_indepFun_mean_zero`: on the nontrivial
probability space `Bool` with symmetric Bernoulli measure, the independent constant random
variables $X = Y \equiv 1$ violate the $p = 2$ two-step bound ($4 > 2$). -/
theorem exists_counterexample_two_step_without_mean_zero :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X Y : Bool → ℝ),
      MemLp X (ENNReal.ofReal 2) P ∧ MemLp Y (ENNReal.ofReal 2) P ∧ X ⟂ᵢ[P] Y ∧
      (∫ ω, |X ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) +
        ((2 : ℝ) - 1) * (∫ ω, |Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) <
      (∫ ω, |X ω + Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨P, inferInstance, fun _ ↦ 1, fun _ ↦ 1, memLp_const 1, memLp_const 1,
    indepFun_const_left 1 _, ?_⟩
  simp only [integral_const, probReal_univ, one_smul]; norm_num

end Witnesses

end ProbabilityTheory
