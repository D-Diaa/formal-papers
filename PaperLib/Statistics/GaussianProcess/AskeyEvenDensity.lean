module

public import PaperLib.Statistics.GaussianProcess.AskeyResidualTransform

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Even-Dimension Askey Mixing Density and Abel Differential Identity

For an integer $m \ge 1$, let $Q_\alpha$ denote `ProbabilityTheory.askeyResidualTransform α` with
$\alpha = m - 1/2$, and define the residual kernel $R_m(z) = (1 - z)^{m + 1/2} Q_\alpha(z)$ on
$(0, 1)$, together with its signed $m$-th derivative $F_m(z) = (-1)^m R_m^{(m)}(z)$, its factored
polynomial-derivative envelopes $\widetilde{F}_m, \widetilde{H}_m$, the gamma factor
$\gamma_m = \prod_{i=0}^{m-1} (i + 1/2)$, and the Abel mixing density
$$g_{2m}(y) = \frac{1}{\pi \gamma_m} \int_0^1 \sqrt{\frac{1 - v}{v}}
  \left(\frac{1}{2}\widetilde{F}_m\bigl(y + (1 - y)v\bigr) +
    \widetilde{H}_m\bigl(y + (1 - y)v\bigr)\right)\,\mathrm{d}v.$$
This module proves nonnegativity, continuity on $(0, 1)$, the boundary bound $g_{2m}(y) \le
C\,y^{-m}$, integrability of $s^{2m+1} g_{2m}(s^2)$ on $(0, 1)$, and the Abel integral identity
$$J_m(y) := \int_y^1 (z - y)^{-1/2} F_m(z)\,\mathrm{d}z
  = \pi\,\gamma_m \int_y^1 g_{2m}(s)\,\mathrm{d}s, \qquad y \in (0, 1).$$

## Main declarations

* `ProbabilityTheory.askeyEvenResidual`: the residual kernel $R_m(z)$.
* `ProbabilityTheory.askeyEvenGamma`: the normalization product $\gamma_m$.
* `ProbabilityTheory.askeyEvenDensity`: the nonnegative mixing density $g_{2m}(y)$.
* `ProbabilityTheory.integrableOn_askeyEvenDensity`: integrability of $s^{2m+1} g_{2m}(s^2)$.
* `ProbabilityTheory.askeyEvenAbelTransform`: the half-order Abel transform $J_m(y)$.
* `ProbabilityTheory.askeyEvenAbelTransform_eq_integral_density`: the differential integral
  identity $J_m(y) = \pi\,\gamma_m \int_y^1 g_{2m}(s)\,\mathrm{d}s$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace ProbabilityTheory

section Helpers

private lemma contDiffAt_one_sub_rpow_of_ne {p x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ p) x :=
  (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_ne_zero.mpr hx.symm)

private lemma iteratedDeriv_one_sub_rpow (p : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ p) x =
      (-1 : ℝ) ^ n * (∏ i ∈ Finset.range n, (p - (i : ℝ))) * (1 - x) ^ (p - (n : ℝ)) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hev : deriv (fun t : ℝ ↦ (1 - t) ^ p) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (-p) * (1 - t) ^ (p - 1) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with t (ht : t ≠ 1)
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (sub_ne_zero.mpr ht.symm))).comp
        t hsub
      exact (hpow.congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul (-p) (contDiffAt_one_sub_rpow_of_ne hx n), ih (p - 1)]
    have hprod : p * ∏ i ∈ Finset.range n, (p - 1 - (i : ℝ)) =
        ∏ i ∈ Finset.range (n + 1), (p - (i : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    calc (-p) * ((-1 : ℝ) ^ n * (∏ i ∈ Finset.range n, (p - 1 - (i : ℝ))) *
          (1 - x) ^ (p - 1 - (n : ℝ)))
        = (-1 : ℝ) ^ (n + 1) * (p * ∏ i ∈ Finset.range n, (p - 1 - (i : ℝ))) *
            (1 - x) ^ (p - 1 - (n : ℝ)) := by rw [pow_succ]; ring
      _ = (-1 : ℝ) ^ (n + 1) * (∏ i ∈ Finset.range (n + 1), (p - (i : ℝ))) *
            (1 - x) ^ (p - ((n + 1 : ℕ) : ℝ)) := by
          rw [hprod]; congr 2; push_cast; ring

private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hcd : ContDiffOn ℝ ∞ f U) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k f) U
  | 0 => by simpa using hcd
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiffOn_iteratedDeriv_of_isOpen hU hcd k).deriv_of_isOpen (m := ∞) hU (by simp)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hcd : ContDiffAt ℝ (k + 1) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  have huniq : UniqueDiffOn ℝ (insert x (Set.univ : Set ℝ)) := by simp
  have hwithin : DifferentiableWithinAt ℝ (iteratedDerivWithin k f Set.univ) Set.univ x :=
    hcd.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self k) huniq
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    simpa only [iteratedDerivWithin_univ] using hwithin.differentiableAt Filter.univ_mem
  exact hdiff.hasDerivAt

private lemma intervalIntegrable_inv_sqrt_mul_sqrt_one_sub :
    IntervalIntegrable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v)) volume 0 1 := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (1 / 2 : ℝ)) (b := 3 / 2)
    (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine hbeta.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
  rw [Set.uIoc_of_le zero_le_one] at hv
  rw [Real.sqrt_div (sub_nonneg.mpr hv.2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hv.1.le, mul_comm, ← div_eq_mul_inv]

private lemma intervalIntegrable_inv_sqrt_mul_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) * g v) volume 0 1 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas_oo : AEStronglyMeasurable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) * g v)
      (volume.restrict (Set.Ioo 0 1)) := by
    have hcont_sqrt : ContinuousOn (fun v : ℝ ↦ Real.sqrt ((1 - v) / v)) (Set.Ioo 0 1) :=
      ((continuous_const.sub continuous_id).continuousOn.div (continuousOn_id (s := Set.Ioo 0 1))
        fun v (hv : v ∈ Set.Ioo (0 : ℝ) 1) ↦ hv.1.ne').sqrt
    exact (hcont_sqrt.mul (hg.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  have hmeas_cc : AEStronglyMeasurable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) * g v)
      (volume.restrict (Set.Icc 0 1)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hint_dom : IntegrableOn (fun v : ℝ ↦ B * Real.sqrt ((1 - v) / v))
      (Set.Icc (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      intervalIntegrable_inv_sqrt_mul_sqrt_one_sub).const_mul B
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine hint_dom.mono' hmeas_cc ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hsqrt_nn : 0 ≤ Real.sqrt ((1 - v) / v) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_nn]
  calc Real.sqrt ((1 - v) / v) * |g v|
      ≤ Real.sqrt ((1 - v) / v) * B := mul_le_mul_of_nonneg_left (hB v hv) hsqrt_nn
    _ = B * Real.sqrt ((1 - v) / v) := mul_comm _ _

private lemma mem_Icc_of_mem_Icc_mem_Icc {y y₀ v : ℝ} (hy0 : y₀ ≤ y) (hy1 : y ≤ 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : y + (1 - y) * v ∈ Set.Icc y₀ 1 :=
  ⟨by nlinarith [hy0, hy1, hv.1, hv.2], by nlinarith [hy1, hv.1, hv.2]⟩

private lemma continuousOn_intervalIntegral_weighted {K : ℝ → ℝ}
    (hK : ContinuousOn K (Set.Ioi 0)) :
    ContinuousOn (fun y : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..1,
      Real.sqrt ((1 - v) / v) * K (y + (1 - y) * v)) (Set.Ioo (0 : ℝ) 1) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro y hy
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hy2_pos : 0 < y / 2 := by linarith [hy.1]
  have hu_ev : ∀ᶠ n in atTop, u n ∈ Set.Ioo (y / 2) 1 :=
    hu.eventually (isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], hy.2⟩)
  have hsub : Set.Icc (y / 2) 1 ⊆ Set.Ioi (0 : ℝ) := fun w hw ↦ lt_of_lt_of_le hy2_pos hw.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.mono hsub)
  have hdom : IntegrableOn (fun v : ℝ ↦ B * Real.sqrt ((1 - v) / v)) (Set.Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_inv_sqrt_mul_sqrt_one_sub).const_mul B
  have heq_Ioo (z : ℝ) :
      (∫ v : ℝ in (0 : ℝ)..1, Real.sqrt ((1 - v) / v) * K (z + (1 - z) * v)) =
        ∫ v : ℝ in Set.Ioo (0 : ℝ) 1, Real.sqrt ((1 - v) / v) * K (z + (1 - z) * v) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [heq_Ioo]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ ↦ B * Real.sqrt ((1 - v) / v)) ?_ ?_ hdom ?_
  · filter_upwards [hu_ev] with n hn
    have hcont_g : ContinuousOn (fun v : ℝ ↦ K (u n + (1 - u n) * v)) (Set.Icc 0 1) :=
      hK.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun v hv ↦ lt_of_lt_of_le hy2_pos (mem_Icc_of_mem_Icc_mem_Icc hn.1.le hn.2.le hv).1
    have hsqrt_c : ContinuousOn (fun v : ℝ ↦ Real.sqrt ((1 - v) / v)) (Set.Ioo 0 1) :=
      ((continuous_const.sub continuous_id).continuousOn.div (continuousOn_id (s := Set.Ioo 0 1))
        fun v (hv : v ∈ Set.Ioo (0 : ℝ) 1) ↦ hv.1.ne').sqrt
    exact (hsqrt_c.mul (hcont_g.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [hu_ev] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hw := mem_Icc_of_mem_Icc_mem_Icc hn.1.le hn.2.le ⟨hv.1.le, hv.2.le⟩
    have hsqrt_nn : 0 ≤ Real.sqrt ((1 - v) / v) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_nn]
    calc Real.sqrt ((1 - v) / v) * |K (u n + (1 - u n) * v)|
        ≤ Real.sqrt ((1 - v) / v) * B := mul_le_mul_of_nonneg_left (hB _ hw) hsqrt_nn
      _ = B * Real.sqrt ((1 - v) / v) := mul_comm _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hw_y : y + (1 - y) * v ∈ Set.Ioi (0 : ℝ) :=
      lt_of_lt_of_le hy.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv.1.le, hv.2.le⟩).1
    have hcont_at : ContinuousAt K (y + (1 - y) * v) :=
      (hK _ hw_y).continuousAt (isOpen_Ioi.mem_nhds hw_y)
    have hlin : Tendsto (fun n : ℕ ↦ u n + (1 - u n) * v) atTop (𝓝 (y + (1 - y) * v)) :=
      hu.add ((tendsto_const_nhds.sub hu).mul_const v)
    exact ((hcont_at.tendsto.comp hlin).const_mul (Real.sqrt ((1 - v) / v)))

end Helpers

section PublicDefs

/-- Even-dimension Askey residual kernel $R_m(z) = (1 - z)^{m + 1/2} Q_{m - 1/2}(z)$. -/
noncomputable def askeyEvenResidual (m : ℕ) (z : ℝ) : ℝ :=
  (1 - z) ^ ((m : ℝ) + 1 / 2) * askeyResidualTransform ((m : ℝ) - 1 / 2) z

/-- Definitional unfolding of `ProbabilityTheory.askeyEvenResidual`. -/
theorem askeyEvenResidual_def (m : ℕ) (z : ℝ) :
    askeyEvenResidual m z =
      (1 - z) ^ ((m : ℝ) + 1 / 2) * askeyResidualTransform ((m : ℝ) - 1 / 2) z := by
  unfold askeyEvenResidual; rfl

@[simp]
theorem askeyEvenResidual_one (m : ℕ) : askeyEvenResidual m 1 = 0 := by
  have hexp : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
  rw [askeyEvenResidual_def, sub_self, Real.zero_rpow hexp, zero_mul]

/-- Normalization constant $\gamma_m = \prod_{i=0}^{m-1} (i + 1/2)$ in Abel's inversion for
even dimension $d = 2m$. -/
noncomputable def askeyEvenGamma (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.askeyEvenGamma`. -/
theorem askeyEvenGamma_def (m : ℕ) :
    askeyEvenGamma m = ∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2) := by
  unfold askeyEvenGamma; rfl

@[simp]
theorem askeyEvenGamma_zero : askeyEvenGamma 0 = 1 := by
  simp [askeyEvenGamma_def]

/-- Positivity of `ProbabilityTheory.askeyEvenGamma`. -/
theorem askeyEvenGamma_pos (m : ℕ) : 0 < askeyEvenGamma m :=
  Finset.prod_pos fun _ _ ↦ by positivity

/-- Factorization $\gamma_m = \frac{1}{2} \prod_{i=1}^{m-1} (i + 1/2)$ for $m \ge 1$. -/
theorem askeyEvenGamma_eq_half_mul_Ico {m : ℕ} (hm : 1 ≤ m) :
    askeyEvenGamma m = (1 / 2 : ℝ) * ∏ i ∈ Finset.Ico 1 m, ((i : ℝ) + 1 / 2) := by
  rw [askeyEvenGamma_def, Finset.prod_range_eq_mul_Ico _ hm]
  simp

/-- Nonnegative mixing density $g_{2m}(y)$ for the even-dimension Askey kernel representation. -/
noncomputable def askeyEvenDensity (m : ℕ) (y : ℝ) : ℝ :=
  (Real.pi * askeyEvenGamma m)⁻¹ * ∫ v : ℝ in (0 : ℝ)..1,
    Real.sqrt ((1 - v) / v) *
      ((1 / 2 : ℝ) * (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (∏ r ∈ Finset.range i, ((m : ℝ) + 1 / 2 - (r : ℝ))) *
          (1 - (y + (1 - y) * v)) ^ (m - i) * ((-1 : ℝ) ^ (m - i) *
            iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2))
              (y + (1 - y) * v))) +
        ∑ i ∈ Finset.range (m + 2),
          ((m + 1).choose i : ℝ) * (∏ r ∈ Finset.range i, ((m : ℝ) + 1 / 2 - (r : ℝ))) *
            (1 - (y + (1 - y) * v)) ^ (m + 1 - i) * ((-1 : ℝ) ^ (m + 1 - i) *
              iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2))
                (y + (1 - y) * v)))

/-- Half-order Abel integral transform of the signed derivative $(-1)^m R_m^{(m)}$:
$J_m(y) = \int_y^1 (z - y)^{-1/2} (-1)^m R_m^{(m)}(z)\,\mathrm{d}z$. -/
noncomputable def askeyEvenAbelTransform (m : ℕ) (y : ℝ) : ℝ :=
  ∫ z : ℝ in y..1,
    (z - y) ^ (-(1 / 2 : ℝ)) * ((-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z)

/-- Definitional unfolding of `ProbabilityTheory.askeyEvenAbelTransform`. -/
theorem askeyEvenAbelTransform_def (m : ℕ) (y : ℝ) :
    askeyEvenAbelTransform m y =
      ∫ z : ℝ in y..1,
        (z - y) ^ (-(1 / 2 : ℝ)) * ((-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z) := by
  unfold askeyEvenAbelTransform; rfl

@[simp]
theorem askeyEvenAbelTransform_one (m : ℕ) : askeyEvenAbelTransform m 1 = 0 := by
  simp [askeyEvenAbelTransform_def]

end PublicDefs

section PrivateTheory

private noncomputable def coeffHalf (m i : ℕ) : ℝ :=
  ∏ r ∈ Finset.range i, ((m : ℝ) + 1 / 2 - (r : ℝ))

private noncomputable def Ftilde (m : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * coeffHalf m i * (1 - w) ^ (m - i) *
      ((-1 : ℝ) ^ (m - i) *
        iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) w)

private noncomputable def Htilde (m : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 2),
    ((m + 1).choose i : ℝ) * coeffHalf m i * (1 - w) ^ (m + 1 - i) *
      ((-1 : ℝ) ^ (m + 1 - i) *
        iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) w)

private noncomputable def Fm (m : ℕ) (z : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z

private noncomputable def PhiEven (m : ℕ) (y : ℝ) : ℝ :=
  ∫ v : ℝ in (0 : ℝ)..1, Real.sqrt ((1 - v) / v) * Ftilde m (y + (1 - y) * v)

private lemma askeyEvenDensity_eq_gEven (m : ℕ) (y : ℝ) :
    askeyEvenDensity m y = (Real.pi * askeyEvenGamma m)⁻¹ * ∫ v : ℝ in (0 : ℝ)..1,
      Real.sqrt ((1 - v) / v) *
        ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v)) := by
  unfold askeyEvenDensity Ftilde Htilde coeffHalf; rfl

private lemma alphaEven_nonneg {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) ≤ (m : ℝ) - 1 / 2 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma coeffHalf_nonneg {m i : ℕ} (hi : i ≤ m + 1) : 0 ≤ coeffHalf m i := by
  refine Finset.prod_nonneg fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
  linarith

/-- Divided-difference representation of `askeyEvenResidual m` on $(0, 1)$. -/
theorem askeyEvenResidual_eq_sub {m : ℕ} {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    askeyEvenResidual m z = (1 - Real.sqrt z) ^ ((m : ℝ) - 1 / 2) -
      (2 : ℝ) ^ (-((m : ℝ) - 1 / 2)) * (1 - z) ^ ((m : ℝ) - 1 / 2) := by
  have h1mz : 0 < 1 - z := sub_pos.mpr hz.2
  have hsqrt_lt : Real.sqrt z < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hz.1.le hz.2
  have h1ms : 0 < 1 - Real.sqrt z := sub_pos.mpr hsqrt_lt
  have h1ps : 0 < 1 + Real.sqrt z := by positivity
  have hfac : (1 - Real.sqrt z) * (1 + Real.sqrt z) = 1 - z := by
    nlinarith [Real.mul_self_sqrt hz.1.le]
  have hpow_fac : (1 - z) ^ ((m : ℝ) - 1 / 2) =
      (1 - Real.sqrt z) ^ ((m : ℝ) - 1 / 2) * (1 + Real.sqrt z) ^ ((m : ℝ) - 1 / 2) := by
    rw [← hfac, Real.mul_rpow h1ms.le h1ps.le]
  have hadd_pow : (1 - z) ^ ((m : ℝ) + 1 / 2) = (1 - z) ^ ((m : ℝ) - 1 / 2) * (1 - z) := by
    rw [show (m : ℝ) + 1 / 2 = ((m : ℝ) - 1 / 2) + 1 by ring, Real.rpow_add h1mz, Real.rpow_one]
  rw [askeyEvenResidual_def, hadd_pow, mul_assoc, one_sub_mul_askeyResidualTransform hz.1,
    mul_sub, hpow_fac, mul_assoc, Real.rpow_neg h1ps.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos h1ps _).ne', mul_one, ← hpow_fac]
  ring

/-- Arbitrary-order differentiability of `askeyEvenResidual m` on $(0, 1)$ for $m \ge 1$. -/
theorem contDiffAt_askeyEvenResidual {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) :
    ContDiffAt ℝ n (askeyEvenResidual m) z := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  have hcd_q : ContDiffAt ℝ n (askeyResidualTransform ((m : ℝ) - 1 / 2)) z :=
    (hcm.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hz.1)).of_le (by simp)
  have heq : askeyEvenResidual m =
      fun t : ℝ ↦ (1 - t) ^ ((m : ℝ) + 1 / 2) * askeyResidualTransform ((m : ℝ) - 1 / 2) t := by
    ext t; exact askeyEvenResidual_def m t
  rw [heq]
  exact (contDiffAt_one_sub_rpow_of_ne hz.2.ne n).mul hcd_q

private lemma contDiffOn_Ftilde {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (Ftilde m) (Set.Ioi 0) := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  unfold Ftilde
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hpoly : ContDiffOn ℝ ∞ (fun w : ℝ ↦ (1 - w) ^ (m - i)) (Set.Ioi 0) :=
    ((contDiff_const.sub contDiff_id).pow (m - i)).contDiffOn
  have hq := contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioi hcm.contDiffOn (m - i)
  exact (contDiffOn_const.mul hpoly).mul (contDiffOn_const.mul hq)

private lemma contDiffOn_Htilde {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (Htilde m) (Set.Ioi 0) := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  unfold Htilde
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hpoly : ContDiffOn ℝ ∞ (fun w : ℝ ↦ (1 - w) ^ (m + 1 - i)) (Set.Ioi 0) :=
    ((contDiff_const.sub contDiff_id).pow (m + 1 - i)).contDiffOn
  have hq := contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioi hcm.contDiffOn (m + 1 - i)
  exact (contDiffOn_const.mul hpoly).mul (contDiffOn_const.mul hq)

private lemma Ftilde_nonneg {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ Ftilde m w := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  unfold Ftilde
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (coeffHalf_nonneg (Nat.le_succ_of_le hi))) (pow_nonneg (sub_nonneg.mpr hw.2) _))
    (hcm.neg_one_pow_mul_iteratedDeriv_nonneg (m - i) hw.1)

private lemma Htilde_nonneg {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ Htilde m w := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  unfold Htilde
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (coeffHalf_nonneg hi)) (pow_nonneg (sub_nonneg.mpr hw.2) _))
    (hcm.neg_one_pow_mul_iteratedDeriv_nonneg (m + 1 - i) hw.1)

private lemma Fm_eq_sqrt_mul_Ftilde {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Fm m z = Real.sqrt (1 - z) * Ftilde m z := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  have hcd_q : ContDiffAt ℝ m (askeyResidualTransform ((m : ℝ) - 1 / 2)) z :=
    (hcm.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hz.1)).of_le (by simp)
  have hmul : askeyEvenResidual m = (fun t : ℝ ↦ (1 - t) ^ ((m : ℝ) + 1 / 2)) *
      askeyResidualTransform ((m : ℝ) - 1 / 2) := by
    ext t; exact askeyEvenResidual_def m t
  rw [Fm, hmul, iteratedDeriv_mul (contDiffAt_one_sub_rpow_of_ne hz.2.ne m) hcd_q,
    Finset.mul_sum, Ftilde, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [iteratedDeriv_one_sub_rpow ((m : ℝ) + 1 / 2) i hz.2.ne]
  have hpow_neg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (m - i) := by
    have hk : m = (m - i) + i := by omega
    nth_rw 1 [hk, pow_add]
    rw [mul_assoc, ← pow_add, show i + i = 2 * i by ring, pow_mul]; norm_num
  have h1mz : 0 < 1 - z := sub_pos.mpr hz.2
  have hexp : (m : ℝ) + 1 / 2 - (i : ℝ) = 1 / 2 + ((m - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi]; ring
  rw [hexp, Real.rpow_add h1mz, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  calc (-1 : ℝ) ^ m * ((m.choose i : ℝ) * ((-1 : ℝ) ^ i * coeffHalf m i *
        (Real.sqrt (1 - z) * (1 - z) ^ (m - i))) *
          iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)
      = Real.sqrt (1 - z) * ((m.choose i : ℝ) * coeffHalf m i * (1 - z) ^ (m - i) *
          (((-1 : ℝ) ^ m * (-1 : ℝ) ^ i) *
            iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)) := by
          dsimp [coeffHalf]; ring
    _ = Real.sqrt (1 - z) * ((m.choose i : ℝ) * coeffHalf m i * (1 - z) ^ (m - i) *
          ((-1 : ℝ) ^ (m - i) *
            iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)) := by
          rw [hpow_neg]

/-- Continuity on $(0, 1)$ of the signed derivative $(-1)^m R_m^{(m)}$. -/
theorem continuousOn_signedIteratedDeriv_askeyEvenResidual {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun z : ℝ ↦ (-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z)
      (Set.Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun z : ℝ ↦ Real.sqrt (1 - z) * Ftilde m z) (Set.Ioo 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.sqrt.mul
      ((contDiffOn_Ftilde hm).continuousOn.mono Set.Ioo_subset_Ioi_self)
  exact hcont.congr fun z hz ↦ Fm_eq_sqrt_mul_Ftilde hm hz

/-- Uniform bound on $(t, 1)$ for $(-1)^m R_m^{(m)}$ whenever $t \in (0, 1)$ and $m \ge 1$. -/
theorem exists_bound_signedIteratedDeriv_askeyEvenResidual {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Set.Ioo t 1,
      |(-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) z| ≤ B := by
  have hsub : Set.Icc t 1 ⊆ Set.Ioi (0 : ℝ) := fun w hw ↦ lt_of_lt_of_le ht.1 hw.1
  obtain ⟨BF, hBF⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((contDiffOn_Ftilde hm).continuousOn.mono hsub)
  have hBF0 : 0 ≤ BF := le_trans (abs_nonneg _) (hBF t ⟨le_rfl, ht.2.le⟩)
  refine ⟨BF, hBF0, fun z hz ↦ ?_⟩
  have hz_oo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht.1 hz.1, hz.2⟩
  change |Fm m z| ≤ BF
  rw [Fm_eq_sqrt_mul_Ftilde hm hz_oo, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt1 : Real.sqrt (1 - z) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hz.1, ht.1]⟩
  calc Real.sqrt (1 - z) * |Ftilde m z|
      ≤ 1 * BF := mul_le_mul hsqrt1 (hBF z ⟨hz.1.le, hz.2.le⟩) (abs_nonneg _) zero_le_one
    _ = BF := one_mul _

private lemma neg_deriv_Fm_eq {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    -deriv (Fm m) z = (1 - z) ^ (-(1 / 2 : ℝ)) * Htilde m z := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  have hcd_q : ContDiffAt ℝ (m + 1) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z :=
    (hcm.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hz.1)).of_le (by simp)
  have hev_deriv :
      deriv (Fm m) z = (-1 : ℝ) ^ m * iteratedDeriv (m + 1) (askeyEvenResidual m) z := by
    have hmul : Fm m = fun t ↦ (-1 : ℝ) ^ m * iteratedDeriv m (askeyEvenResidual m) t := rfl
    rw [hmul, deriv_const_mul _ (hasDerivAt_iteratedDeriv_of_contDiffAt
      (contDiffAt_askeyEvenResidual hm hz (m + 1))).differentiableAt,
      (hasDerivAt_iteratedDeriv_of_contDiffAt
        (contDiffAt_askeyEvenResidual hm hz (m + 1))).deriv]
  have hneg : -deriv (Fm m) z =
      (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (askeyEvenResidual m) z := by
    rw [hev_deriv, pow_succ]; ring
  have hmul_rm : askeyEvenResidual m = (fun t : ℝ ↦ (1 - t) ^ ((m : ℝ) + 1 / 2)) *
      askeyResidualTransform ((m : ℝ) - 1 / 2) := by
    ext t; exact askeyEvenResidual_def m t
  rw [hneg, hmul_rm, iteratedDeriv_mul (contDiffAt_one_sub_rpow_of_ne hz.2.ne (m + 1)) hcd_q,
    Finset.mul_sum, Htilde, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [iteratedDeriv_one_sub_rpow ((m : ℝ) + 1 / 2) i hz.2.ne]
  have hpow_neg : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (m + 1 - i) := by
    have hk : m + 1 = (m + 1 - i) + i := by omega
    nth_rw 1 [hk, pow_add]
    rw [mul_assoc, ← pow_add, show i + i = 2 * i by ring, pow_mul]; norm_num
  have h1mz : 0 < 1 - z := sub_pos.mpr hz.2
  have hexp : (m : ℝ) + 1 / 2 - (i : ℝ) = -(1 / 2 : ℝ) + ((m + 1 - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi]; push_cast; ring
  rw [hexp, Real.rpow_add h1mz, Real.rpow_natCast]
  calc (-1 : ℝ) ^ (m + 1) * (((m + 1).choose i : ℝ) * ((-1 : ℝ) ^ i * coeffHalf m i *
        ((1 - z) ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (m + 1 - i))) *
          iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)
      = (1 - z) ^ (-(1 / 2 : ℝ)) * (((m + 1).choose i : ℝ) * coeffHalf m i *
          (1 - z) ^ (m + 1 - i) * (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ i) *
            iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)) := by
          dsimp [coeffHalf]; ring
    _ = (1 - z) ^ (-(1 / 2 : ℝ)) * (((m + 1).choose i : ℝ) * coeffHalf m i *
          (1 - z) ^ (m + 1 - i) * ((-1 : ℝ) ^ (m + 1 - i) *
            iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)) := by
          rw [hpow_neg]

private lemma one_sub_mul_deriv_Ftilde {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - w) * deriv (Ftilde m) w = (1 / 2 : ℝ) * Ftilde m w - Htilde m w := by
  have hcd_F := contDiffOn_Ftilde hm
  have hcd_H := contDiffOn_Htilde hm
  have hoo_eq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (1 - z) * deriv (Ftilde m) z = (1 / 2 : ℝ) * Ftilde m z - Htilde m z := by
    intro z hz
    have h1mz : 0 < 1 - z := sub_pos.mpr hz.2
    have hsqrt_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz
    have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t))
        (-(1 / (2 * Real.sqrt (1 - z)))) z := by
      have harg : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
      exact ((Real.hasDerivAt_sqrt h1mz.ne').comp z harg).congr_deriv (by ring)
    have hFtilde_deriv : HasDerivAt (Ftilde m) (deriv (Ftilde m) z) z :=
      (hcd_F.contDiffAt (isOpen_Ioi.mem_nhds hz.1)).differentiableAt (by simp) |>.hasDerivAt
    have hev : Fm m =ᶠ[𝓝 z] fun t : ℝ ↦ Real.sqrt (1 - t) * Ftilde m t := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact Fm_eq_sqrt_mul_Ftilde hm ht
    have hFm_deriv : deriv (Fm m) z =
        -(1 / (2 * Real.sqrt (1 - z))) * Ftilde m z + Real.sqrt (1 - z) * deriv (Ftilde m) z :=
      ((hsqrt_deriv.mul hFtilde_deriv).congr_of_eventuallyEq hev).deriv
    have hneg_eq := neg_deriv_Fm_eq hm hz
    rw [hFm_deriv] at hneg_eq
    have hmul := congrArg (fun x ↦ Real.sqrt (1 - z) * x) hneg_eq
    have hrpow_id : Real.sqrt (1 - z) * (1 - z) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1mz]; norm_num
    have hsq : Real.sqrt (1 - z) * Real.sqrt (1 - z) = 1 - z := Real.mul_self_sqrt h1mz.le
    have hleft_eq : Real.sqrt (1 - z) * -(-(1 / (2 * Real.sqrt (1 - z))) * Ftilde m z +
        Real.sqrt (1 - z) * deriv (Ftilde m) z) =
        (1 / 2 : ℝ) * Ftilde m z - (1 - z) * deriv (Ftilde m) z := by
      have hsub1 : Real.sqrt (1 - z) * (1 / (2 * Real.sqrt (1 - z)) * Ftilde m z) =
          (1 / 2 : ℝ) * Ftilde m z := by field_simp [hsqrt_pos.ne']
      calc Real.sqrt (1 - z) * -(-(1 / (2 * Real.sqrt (1 - z))) * Ftilde m z +
            Real.sqrt (1 - z) * deriv (Ftilde m) z)
          = Real.sqrt (1 - z) * (1 / (2 * Real.sqrt (1 - z)) * Ftilde m z) -
              (Real.sqrt (1 - z) * Real.sqrt (1 - z)) * deriv (Ftilde m) z := by ring
        _ = (1 / 2 : ℝ) * Ftilde m z - (1 - z) * deriv (Ftilde m) z := by rw [hsub1, hsq]
    have hright_eq : Real.sqrt (1 - z) * ((1 - z) ^ (-(1 / 2 : ℝ)) * Htilde m z) = Htilde m z := by
      rw [← mul_assoc, hrpow_id, one_mul]
    linarith [hmul.trans hright_eq |>.symm.trans hleft_eq]
  rcases lt_or_eq_of_le hw.2 with hw1 | rfl
  · exact hoo_eq w ⟨hw.1, hw1⟩
  · have hcd_deriv : ContDiffOn ℝ ∞ (deriv (Ftilde m)) (Set.Ioi 0) :=
      hcd_F.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)
    have hcont_deriv : ContinuousAt (deriv (Ftilde m)) 1 :=
      hcd_deriv.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have hcont_lhs : ContinuousAt (fun z : ℝ ↦ (1 - z) * deriv (Ftilde m) z) 1 :=
      (continuous_const.sub continuous_id).continuousAt.mul hcont_deriv
    have hcont_rhs : ContinuousAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Ftilde m z - Htilde m z) 1 :=
      (continuousAt_const.mul (hcd_F.continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds zero_lt_one))).sub
        (hcd_H.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one))
    have ht_ev : (fun z : ℝ ↦ (1 - z) * deriv (Ftilde m) z) =ᶠ[𝓝[<] 1]
        fun z : ℝ ↦ (1 / 2 : ℝ) * Ftilde m z - Htilde m z := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
      exact hoo_eq z hz
    exact tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' ht_ev.symm)

/-- Vanishing boundary limit $\lim_{z \to 1^-} R_m^{(j)}(z) = 0$ for all $j \le m$. -/
theorem tendsto_iteratedDeriv_askeyEvenResidual_zero {m : ℕ} (hm : 1 ≤ m) {j : ℕ}
    (hj : j ≤ m) :
    Tendsto (iteratedDeriv j (askeyEvenResidual m)) (𝓝[<] 1) (𝓝 0) := by
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  let G : ℝ → ℝ := fun z ↦ ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * (-1 : ℝ) ^ i * coeffHalf m i *
      (1 - z) ^ ((m : ℝ) + 1 / 2 - (i : ℝ)) *
      iteratedDeriv (j - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z
  have hev : iteratedDeriv j (askeyEvenResidual m) =ᶠ[𝓝[<] 1] G := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
    have hcd_q : ContDiffAt ℝ j (askeyResidualTransform ((m : ℝ) - 1 / 2)) z :=
      (hcm.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hz.1)).of_le (by simp)
    have hmul : askeyEvenResidual m = (fun t : ℝ ↦ (1 - t) ^ ((m : ℝ) + 1 / 2)) *
        askeyResidualTransform ((m : ℝ) - 1 / 2) := by
      ext t; exact askeyEvenResidual_def m t
    rw [hmul, iteratedDeriv_mul (contDiffAt_one_sub_rpow_of_ne hz.2.ne j) hcd_q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_one_sub_rpow ((m : ℝ) + 1 / 2) i hz.2.ne]
    dsimp [coeffHalf]; ring
  have hG_tend : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _ ∈ Finset.range (j + 1), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have hexp_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 - (i : ℝ) := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi.trans hj
      linarith
    have hpow_tend : Tendsto (fun z : ℝ ↦ (1 - z) ^ ((m : ℝ) + 1 / 2 - (i : ℝ))) (𝓝 1) (𝓝 0) := by
      have h0 : (1 - (1 : ℝ)) ^ ((m : ℝ) + 1 / 2 - (i : ℝ)) = 0 := by
        rw [sub_self, Real.zero_rpow hexp_pos.ne']
      rw [← h0]
      exact (Continuous.rpow_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inr hexp_pos.le)).continuousAt.tendsto
    have hq_cont : ContinuousAt
        (iteratedDeriv (j - i) (askeyResidualTransform ((m : ℝ) - 1 / 2))) 1 :=
      (contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioi
        hcm.contDiffOn (j - i)).continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have hterm : Tendsto (fun z : ℝ ↦ (j.choose i : ℝ) * (-1 : ℝ) ^ i * coeffHalf m i *
          (1 - z) ^ ((m : ℝ) + 1 / 2 - (i : ℝ)) *
          iteratedDeriv (j - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) z)
        (𝓝 1) (𝓝 ((j.choose i : ℝ) * (-1 : ℝ) ^ i * coeffHalf m i * 0 *
          iteratedDeriv (j - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) 1)) :=
      ((tendsto_const_nhds.mul hpow_tend).mul hq_cont.tendsto)
    simp only [mul_zero, zero_mul] at hterm
    exact hterm.mono_left nhdsWithin_le_nhds
  exact hG_tend.congr' hev.symm

private lemma abs_iteratedDeriv_askeyResidualTransform_le_m {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk : k ≤ m + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv k (askeyResidualTransform ((m : ℝ) - 1 / 2)) w| ≤
        C * w ^ (-((m : ℝ) + 1 / 2)) := by
  have hα := alphaEven_nonneg hm
  cases k with
  | zero =>
    refine ⟨(m : ℝ) - 1 / 2, hα, fun w hw ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (askeyResidualTransform_nonneg hα hw.1)]
    have h1 : (1 : ℝ) ≤ w ^ (-((m : ℝ) + 1 / 2)) := by
      calc (1 : ℝ) = w ^ (0 : ℝ) := (Real.rpow_zero w).symm
        _ ≤ w ^ (-((m : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 (by linarith [show (0 : ℝ) ≤ m by positivity])
    calc askeyResidualTransform ((m : ℝ) - 1 / 2) w
        ≤ (m : ℝ) - 1 / 2 := askeyResidualTransform_le hα hw.1
      _ = ((m : ℝ) - 1 / 2) * 1 := (mul_one _).symm
      _ ≤ ((m : ℝ) - 1 / 2) * w ^ (-((m : ℝ) + 1 / 2)) := mul_le_mul_of_nonneg_left h1 hα
  | succ j =>
    obtain ⟨D, hD0, hD⟩ := abs_iteratedDeriv_askeyResidualTransform_le hα (j + 1) (Nat.succ_pos j)
    refine ⟨D, hD0, fun w hw ↦ ?_⟩
    have hexp : -((m : ℝ) + 1 / 2) ≤ 1 / 2 - ((j + 1 : ℕ) : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at this ⊢; linarith
    exact (hD w hw).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 hexp) hD0)

private lemma Ftilde_Htilde_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      (1 / 2 : ℝ) * Ftilde m w + Htilde m w ≤ M * w ^ (-((m : ℝ) + 1 / 2)) := by
  let DF (k : ℕ) : ℝ :=
    if hk : k ≤ m + 1 then (abs_iteratedDeriv_askeyResidualTransform_le_m hm hk).choose else 0
  have hDF0 (k : ℕ) : 0 ≤ DF k := by
    dsimp [DF]; split_ifs with hk
    · exact (abs_iteratedDeriv_askeyResidualTransform_le_m hm hk).choose_spec.1
    · exact le_rfl
  let MF : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * coeffHalf m i * DF (m - i)
  let MH : ℝ :=
    ∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * coeffHalf m i * DF (m + 1 - i)
  have hMF0 : 0 ≤ MF := Finset.sum_nonneg fun i hi ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (coeffHalf_nonneg (Nat.le_succ_of_le hi))) (hDF0 _)
  have hMH0 : 0 ≤ MH := Finset.sum_nonneg fun i hi ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coeffHalf_nonneg hi)) (hDF0 _)
  have hcm := isCompletelyMonotoneOnIoi_askeyResidualTransform (alphaEven_nonneg hm)
  have hterm_bd (k : ℕ) (hk : k ≤ m + 1) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
      (-1 : ℝ) ^ k * iteratedDeriv k (askeyResidualTransform ((m : ℝ) - 1 / 2)) w ≤
        DF k * w ^ (-((m : ℝ) + 1 / 2)) := by
    have hnn := hcm.neg_one_pow_mul_iteratedDeriv_nonneg k hw.1
    have hbd := (abs_iteratedDeriv_askeyResidualTransform_le_m hm hk).choose_spec.2 w hw
    simp only [DF, hk, ↓reduceDIte]
    rw [← abs_of_nonneg hnn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbd
  refine ⟨(1 / 2 : ℝ) * MF + MH, by positivity, fun w hw ↦ ?_⟩
  have hF_bd : Ftilde m w ≤ MF * w ^ (-((m : ℝ) + 1 / 2)) := by
    rw [Ftilde, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have hpow1 : (1 - w) ^ (m - i) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hw.2) (by linarith [hw.1])
    have hc_nn : 0 ≤ (m.choose i : ℝ) * coeffHalf m i :=
      mul_nonneg (Nat.cast_nonneg _) (coeffHalf_nonneg (Nat.le_succ_of_le hi))
    calc (m.choose i : ℝ) * coeffHalf m i * (1 - w) ^ (m - i) *
          ((-1 : ℝ) ^ (m - i) *
            iteratedDeriv (m - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) w)
        ≤ (m.choose i : ℝ) * coeffHalf m i * 1 * (DF (m - i) * w ^ (-((m : ℝ) + 1 / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hc_nn)
            (hterm_bd (m - i) (Nat.le_succ_of_le (Nat.sub_le m i)) hw)
            (hcm.neg_one_pow_mul_iteratedDeriv_nonneg _ hw.1) (mul_nonneg hc_nn zero_le_one)
      _ = (m.choose i : ℝ) * coeffHalf m i * DF (m - i) * w ^ (-((m : ℝ) + 1 / 2)) := by ring
  have hH_bd : Htilde m w ≤ MH * w ^ (-((m : ℝ) + 1 / 2)) := by
    rw [Htilde, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have hpow1 : (1 - w) ^ (m + 1 - i) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hw.2) (by linarith [hw.1])
    have hc_nn : 0 ≤ ((m + 1).choose i : ℝ) * coeffHalf m i :=
      mul_nonneg (Nat.cast_nonneg _) (coeffHalf_nonneg hi)
    calc ((m + 1).choose i : ℝ) * coeffHalf m i * (1 - w) ^ (m + 1 - i) *
          ((-1 : ℝ) ^ (m + 1 - i) *
            iteratedDeriv (m + 1 - i) (askeyResidualTransform ((m : ℝ) - 1 / 2)) w)
        ≤ ((m + 1).choose i : ℝ) * coeffHalf m i * 1 *
            (DF (m + 1 - i) * w ^ (-((m : ℝ) + 1 / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hc_nn)
            (hterm_bd (m + 1 - i) (Nat.sub_le (m + 1) i) hw)
            (hcm.neg_one_pow_mul_iteratedDeriv_nonneg _ hw.1) (mul_nonneg hc_nn zero_le_one)
      _ = ((m + 1).choose i : ℝ) * coeffHalf m i * DF (m + 1 - i) *
            w ^ (-((m : ℝ) + 1 / 2)) := by ring
  linarith

/-- Nonnegativity of `askeyEvenDensity m` on $(0, 1)$ for $m \ge 1$. -/
theorem askeyEvenDensity_nonneg {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ askeyEvenDensity m y := by
  rw [askeyEvenDensity_eq_gEven]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (askeyEvenGamma_pos m).le))
    (intervalIntegral.integral_nonneg zero_le_one fun v hv ↦ ?_)
  have hw : y + (1 - y) * v ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hy.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).1,
      (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).2⟩
  exact mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (by norm_num) (Ftilde_nonneg hm hw)) (Htilde_nonneg hm hw))

/-- Continuity of `askeyEvenDensity m` on $(0, 1)$ for $m \ge 1$. -/
theorem continuousOn_askeyEvenDensity {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (askeyEvenDensity m) (Set.Ioo (0 : ℝ) 1) := by
  have heq : askeyEvenDensity m = fun y : ℝ ↦ (Real.pi * askeyEvenGamma m)⁻¹ *
      ∫ v : ℝ in (0 : ℝ)..1, Real.sqrt ((1 - v) / v) *
        ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v)) := by
    ext y; exact askeyEvenDensity_eq_gEven m y
  rw [heq]
  have hK : ContinuousOn (fun w : ℝ ↦ (1 / 2 : ℝ) * Ftilde m w + Htilde m w) (Set.Ioi 0) :=
    (continuousOn_const.mul (contDiffOn_Ftilde hm).continuousOn).add
      (contDiffOn_Htilde hm).continuousOn
  exact continuousOn_const.mul (continuousOn_intervalIntegral_weighted hK)

/-- Boundary growth bound $g_{2m}(y) \le C\,y^{-m}$ on $(0, 1)$ for $m \ge 1$. -/
theorem askeyEvenDensity_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Ioo (0 : ℝ) 1, askeyEvenDensity m y ≤ C * y ^ (-(m : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := Ftilde_Htilde_le hm
  let c₀ : ℝ := (Real.pi * askeyEvenGamma m)⁻¹ * M
  have hc₀ : 0 ≤ c₀ := by positivity [askeyEvenGamma_pos m]
  let C : ℝ := c₀ * max (2 * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)))
    (2 + (2 : ℝ) ^ ((m : ℝ) + 1 / 2) / (m : ℝ))
  refine ⟨C, by positivity, fun y hy ↦ ?_⟩
  have hK_cont : ContinuousOn
      (fun v : ℝ ↦ (1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))
      (Set.Icc 0 1) :=
    ((continuousOn_const.mul (contDiffOn_Ftilde hm).continuousOn).add
      (contDiffOn_Htilde hm).continuousOn).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun v hv ↦ lt_of_lt_of_le hy.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).1
  have hint_g := intervalIntegrable_inv_sqrt_mul_continuousOn hK_cont
  have hsqrt_le (v : ℝ) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
      Real.sqrt ((1 - v) / v) ≤ v ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (sub_nonneg.mpr hv.2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      div_eq_mul_inv, ← Real.rpow_neg hv.1.le]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hv.1.le _)
      (Real.rpow_le_one (sub_nonneg.mpr hv.2) (by linarith [hv.1]) (by norm_num))
  by_cases hy_half : 1 / 2 ≤ y
  · have hbound : (∫ v : ℝ in (0 : ℝ)..1, Real.sqrt ((1 - v) / v) *
          ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))) ≤
        (M * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2))) * ∫ v : ℝ in (0 : ℝ)..1, v ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_g
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
          (by norm_num)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      by_cases hv0 : v = 0
      · subst hv0; simp [Real.zero_rpow]
      · have hv_oc : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2⟩
        have hw : y + (1 - y) * v ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hy.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).1,
            (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).2⟩
        have hw_rpow : (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2)) ≤
            (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num)
            (le_trans hy_half (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le hv).1)
            (by linarith [show (0 : ℝ) ≤ m by positivity])
        calc Real.sqrt ((1 - v) / v) *
              ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))
            ≤ v ^ (-(1 / 2 : ℝ)) * (M * (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2))) :=
              mul_le_mul (hsqrt_le v hv_oc) (hM _ hw)
                (add_nonneg (mul_nonneg (by norm_num) (Ftilde_nonneg hm hw)) (Htilde_nonneg hm hw))
                (Real.rpow_nonneg hv.1 _)
          _ ≤ v ^ (-(1 / 2 : ℝ)) * (M * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_rpow hM0)
                (Real.rpow_nonneg hv.1 _)
          _ = M * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)) * v ^ (-(1 / 2 : ℝ)) := by ring
    have hint_half : (∫ v : ℝ in (0 : ℝ)..1, v ^ (-(1 / 2 : ℝ))) = 2 := by
      rw [integral_rpow (by norm_num)]; norm_num [Real.zero_rpow]
    have hy_ge1 : (1 : ℝ) ≤ y ^ (-(m : ℝ)) := by
      rw [← Real.rpow_zero y]
      exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le
        (by linarith [show (0 : ℝ) ≤ m by positivity])
    rw [askeyEvenDensity_eq_gEven]
    calc (Real.pi * askeyEvenGamma m)⁻¹ * _
        ≤ (Real.pi * askeyEvenGamma m)⁻¹ * (M * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2)) * 2) :=
          mul_le_mul_of_nonneg_left (hbound.trans_eq (by rw [hint_half]))
            (by positivity [askeyEvenGamma_pos m])
      _ = c₀ * (2 * (1 / 2 : ℝ) ^ (-((m : ℝ) + 1 / 2))) * 1 := by dsimp [c₀]; ring
      _ ≤ C * y ^ (-(m : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hc₀) hy_ge1 zero_le_one
            (by positivity)
  · push Not at hy_half
    have h0y_int : IntervalIntegrable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) *
        ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))) volume 0 y :=
      hint_g.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hy.1.le]
        exact Set.Icc_subset_Icc_right hy.2.le)
    have hy1_int : IntervalIntegrable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) *
        ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))) volume y 1 :=
      hint_g.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hy.2.le]
        exact Set.Icc_subset_Icc_left hy.1.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0y_int hy1_int
    have hleft : (∫ v : ℝ in (0 : ℝ)..y, Real.sqrt ((1 - v) / v) *
          ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))) ≤
        (M * y ^ (-((m : ℝ) + 1 / 2))) * ∫ v : ℝ in (0 : ℝ)..y, v ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hy.1.le h0y_int
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y) (r := -(1 / 2 : ℝ))
          (by norm_num)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      by_cases hv0 : v = 0
      · subst hv0; simp [Real.zero_rpow]
      · have hv_oc : v ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2.trans hy.2.le⟩
        have hw : y + (1 - y) * v ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hy.1
              (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv.1, hv.2.trans hy.2.le⟩).1,
            (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv.1, hv.2.trans hy.2.le⟩).2⟩
        have hw_rpow : (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2)) ≤ y ^ (-((m : ℝ) + 1 / 2)) :=
          Real.rpow_le_rpow_of_nonpos hy.1
            (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv.1, hv.2.trans hy.2.le⟩).1
            (by linarith [show (0 : ℝ) ≤ m by positivity])
        calc Real.sqrt ((1 - v) / v) *
              ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))
            ≤ v ^ (-(1 / 2 : ℝ)) * (M * (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2))) :=
              mul_le_mul (hsqrt_le v hv_oc) (hM _ hw)
                (add_nonneg (mul_nonneg (by norm_num) (Ftilde_nonneg hm hw)) (Htilde_nonneg hm hw))
                (Real.rpow_nonneg hv.1 _)
          _ ≤ v ^ (-(1 / 2 : ℝ)) * (M * y ^ (-((m : ℝ) + 1 / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_rpow hM0)
                (Real.rpow_nonneg hv.1 _)
          _ = M * y ^ (-((m : ℝ) + 1 / 2)) * v ^ (-(1 / 2 : ℝ)) := by ring
    have hleft_val : (M * y ^ (-((m : ℝ) + 1 / 2))) * ∫ v : ℝ in (0 : ℝ)..y, v ^ (-(1 / 2 : ℝ)) =
        M * (2 * y ^ (-(m : ℝ))) := by
      rw [integral_rpow (by norm_num), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero,
        show y ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * y ^ (1 / 2 : ℝ) by ring]
      calc M * y ^ (-((m : ℝ) + 1 / 2)) * (2 * y ^ (1 / 2 : ℝ))
          = M * (2 * (y ^ (-((m : ℝ) + 1 / 2)) * y ^ (1 / 2 : ℝ))) := by ring
        _ = M * (2 * y ^ (-(m : ℝ))) := by rw [← Real.rpow_add hy.1]; congr 3; ring
    have h0_notin : (0 : ℝ) ∉ Set.uIcc y 1 := by
      rw [Set.uIcc_of_le hy.2.le]; intro h0; linarith [hy.1, h0.1]
    have hright : (∫ v : ℝ in y..1, Real.sqrt ((1 - v) / v) *
          ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))) ≤
        (M * (2 : ℝ) ^ ((m : ℝ) + 1 / 2)) * ∫ v : ℝ in y..1, v ^ (-((m : ℝ) + 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hy.2.le hy1_int
        ((intervalIntegral.intervalIntegrable_rpow (a := y) (b := 1)
          (Or.inr h0_notin)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hy.1 hv.1
      have hw : y + (1 - y) * v ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hy.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv_pos.le, hv.2⟩).1,
          (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy.2.le ⟨hv_pos.le, hv.2⟩).2⟩
      have hw_rpow : (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2)) ≤
          ((1 / 2 : ℝ) * v) ^ (-((m : ℝ) + 1 / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hy.1, hy_half, hv.1])
          (by linarith [show (0 : ℝ) ≤ m by positivity])
      have hhalf_mul : ((1 / 2 : ℝ) * v) ^ (-((m : ℝ) + 1 / 2)) =
          (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * v ^ (-((m : ℝ) + 1 / 2)) := by
        rw [Real.mul_rpow (by norm_num) hv_pos.le, one_div, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num), inv_inv]
      have hv_combine : v ^ (-(1 / 2 : ℝ)) * v ^ (-((m : ℝ) + 1 / 2)) = v ^ (-((m : ℝ) + 1)) := by
        rw [← Real.rpow_add hv_pos]; congr 1; ring
      calc Real.sqrt ((1 - v) / v) *
            ((1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v) + Htilde m (y + (1 - y) * v))
          ≤ v ^ (-(1 / 2 : ℝ)) * (M * (y + (1 - y) * v) ^ (-((m : ℝ) + 1 / 2))) :=
            mul_le_mul (hsqrt_le v ⟨hv_pos, hv.2⟩) (hM _ hw)
              (add_nonneg (mul_nonneg (by norm_num) (Ftilde_nonneg hm hw)) (Htilde_nonneg hm hw))
              (Real.rpow_nonneg hv_pos.le _)
        _ ≤ v ^ (-(1 / 2 : ℝ)) * (M * ((2 : ℝ) ^ ((m : ℝ) + 1 / 2) * v ^ (-((m : ℝ) + 1 / 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_rpow.trans_eq hhalf_mul) hM0)
              (Real.rpow_nonneg hv_pos.le _)
        _ = M * (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * v ^ (-((m : ℝ) + 1)) := by
            rw [← hv_combine]; ring
    have hright_val : (M * (2 : ℝ) ^ ((m : ℝ) + 1 / 2)) * ∫ v : ℝ in y..1, v ^ (-((m : ℝ) + 1)) ≤
        M * ((2 : ℝ) ^ ((m : ℝ) + 1 / 2) / (m : ℝ) * y ^ (-(m : ℝ))) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩),
        show -((m : ℝ) + 1) + 1 = -(m : ℝ) by ring, Real.one_rpow,
        show (1 - y ^ (-(m : ℝ))) / -(m : ℝ) = (y ^ (-(m : ℝ)) - 1) / (m : ℝ) by ring]
      have hle_m : (y ^ (-(m : ℝ)) - 1) / (m : ℝ) ≤ y ^ (-(m : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hm_pos.le
      calc M * (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * ((y ^ (-(m : ℝ)) - 1) / (m : ℝ))
          ≤ M * (2 : ℝ) ^ ((m : ℝ) + 1 / 2) * (y ^ (-(m : ℝ)) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_m (by positivity)
        _ = M * ((2 : ℝ) ^ ((m : ℝ) + 1 / 2) / (m : ℝ) * y ^ (-(m : ℝ))) := by ring
    rw [askeyEvenDensity_eq_gEven, ← hsplit]
    calc _
        ≤ (Real.pi * askeyEvenGamma m)⁻¹ * (M * (2 * y ^ (-(m : ℝ))) +
            M * ((2 : ℝ) ^ ((m : ℝ) + 1 / 2) / (m : ℝ) * y ^ (-(m : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hleft.trans_eq hleft_val) (hright.trans hright_val))
            (by positivity [askeyEvenGamma_pos m])
      _ = c₀ * (2 + (2 : ℝ) ^ ((m : ℝ) + 1 / 2) / (m : ℝ)) * y ^ (-(m : ℝ)) := by
          dsimp [c₀]; ring
      _ ≤ C * y ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hc₀)
            (Real.rpow_nonneg hy.1.le _)

/-- Integrability of $s \mapsto s^{2m + 1} g_{2m}(s^2)$ on $(0, 1)$ for $m \ge 1$. -/
theorem integrableOn_askeyEvenDensity {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun s : ℝ ↦ s ^ (2 * m + 1) * askeyEvenDensity m (s ^ 2))
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨C, hC0, hC⟩ := askeyEvenDensity_le hm
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (2 * m + 1) * askeyEvenDensity m (s ^ 2))
      (Set.Ioo 0 1) :=
    (continuous_pow (2 * m + 1)).continuousOn.mul
      ((continuousOn_askeyEvenDensity hm).comp (continuous_pow 2).continuousOn fun s hs ↦
        ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩)
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (askeyEvenDensity_nonneg hm hs2))]
  have hpow_eq : s ^ (2 * m + 1) * (s ^ 2) ^ (-(m : ℝ)) = s := by
    rw [← Real.rpow_natCast s (2 * m + 1), ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
    have hexp : ((2 * m + 1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * -(m : ℝ) = 1 := by push_cast; ring
    rw [hexp, Real.rpow_one]
  calc s ^ (2 * m + 1) * askeyEvenDensity m (s ^ 2)
      ≤ s ^ (2 * m + 1) * (C * (s ^ 2) ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC _ hs2) (pow_nonneg hs.1.le _)
    _ = C * s := by rw [← mul_left_comm, hpow_eq]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hs.2.le hC0
    _ = C := mul_one _

private lemma JEven_eq_one_sub_mul_PhiEven {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    askeyEvenAbelTransform m y = (1 - y) * PhiEven m y := by
  have h1my : 0 < 1 - y := sub_pos.mpr hy.2
  have hsub_eq := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1) (c := 1 - y) (d := y)
    (f := fun z : ℝ ↦ (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z)
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub_eq
  rw [askeyEvenAbelTransform_def]
  change (∫ z : ℝ in y..1, (z - y) ^ (-(1 / 2 : ℝ)) * Fm m z) = (1 - y) * PhiEven m y
  rw [← hsub_eq, PhiEven]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hae] with v hv1 hv
  rw [Set.uIoc_of_le zero_le_one] at hv
  have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
  have hz_oo : (1 - y) * v + y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [hy.1, hy.2, hv_oo.1, hv_oo.2], by nlinarith [hy.1, hy.2, hv_oo.1, hv_oo.2]⟩
  rw [Fm_eq_sqrt_mul_Ftilde hm hz_oo]
  have hdiff1 : (1 - y) * v + y - y = (1 - y) * v := by ring
  have hdiff2 : 1 - ((1 - y) * v + y) = (1 - y) * (1 - v) := by ring
  have hlin : (1 - y) * v + y = y + (1 - y) * v := by ring
  have hcancel : (1 - y) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - y) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1my]; norm_num
  rw [hdiff1, hdiff2, hlin, Real.mul_rpow h1my.le hv_oo.1.le, Real.sqrt_mul h1my.le (1 - v),
    Real.sqrt_div (sub_nonneg.mpr hv_oo.2.le), Real.sqrt_eq_rpow (1 - v), Real.sqrt_eq_rpow v,
    show (1 - v) ^ (1 / 2 : ℝ) / v ^ (1 / 2 : ℝ) =
      (1 - v) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) by rw [div_eq_mul_inv, ← Real.rpow_neg hv_oo.1.le]]
  calc ((1 - y) ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) *
        (Real.sqrt (1 - y) * (1 - v) ^ (1 / 2 : ℝ) * Ftilde m (y + (1 - y) * v))
      = ((1 - y) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - y)) *
          ((1 - v) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) * Ftilde m (y + (1 - y) * v)) := by ring
    _ = (1 - v) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) * Ftilde m (y + (1 - y) * v) := by
        rw [hcancel, one_mul]

private lemma hasDerivAt_JEven {m : ℕ} (hm : 1 ≤ m) {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (askeyEvenAbelTransform m)
      (-(Real.pi * askeyEvenGamma m * askeyEvenDensity m y₀)) y₀ := by
  have hcd_F := contDiffOn_Ftilde hm
  have hcd_F' : ContDiffOn ℝ ∞ (deriv (Ftilde m)) (Set.Ioi 0) :=
    hcd_F.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)
  let s : Set ℝ := Set.Ioo (y₀ / 2) ((y₀ + 1) / 2)
  have hs : s ∈ 𝓝 y₀ := isOpen_Ioo.mem_nhds ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hy2_pos : 0 < y₀ / 2 := by linarith [hy₀.1]
  have hsub : Set.Icc (y₀ / 2) 1 ⊆ Set.Ioi (0 : ℝ) := fun w hw ↦ lt_of_lt_of_le hy2_pos hw.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcd_F'.continuousOn.mono hsub)
  let F : ℝ → ℝ → ℝ := fun y v ↦ Real.sqrt ((1 - v) / v) * Ftilde m (y + (1 - y) * v)
  let F' : ℝ → ℝ → ℝ := fun y v ↦
    Real.sqrt ((1 - v) / v) * ((1 - v) * deriv (Ftilde m) (y + (1 - y) * v))
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs] with y hy
    have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2, hy₀.2]⟩
    have hcont : ContinuousOn (F y) (Set.Ioo 0 1) := by
      have hsqrt_c : ContinuousOn (fun v : ℝ ↦ Real.sqrt ((1 - v) / v)) (Set.Ioo 0 1) :=
        ((continuous_const.sub continuous_id).continuousOn.div (continuousOn_id (s := Set.Ioo 0 1))
          fun v (hv : v ∈ Set.Ioo (0 : ℝ) 1) ↦ hv.1.ne').sqrt
      have hf_c : ContinuousOn (fun v : ℝ ↦ Ftilde m (y + (1 - y) * v)) (Set.Ioo 0 1) :=
        hcd_F.continuousOn.comp
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun v hv ↦ lt_of_lt_of_le hy_oo.1
            (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy_oo.2.le ⟨hv.1.le, hv.2.le⟩).1
      exact hsqrt_c.mul hf_c
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable (F y₀) volume 0 1 := by
    refine intervalIntegrable_inv_sqrt_mul_continuousOn ?_
    exact hcd_F.continuousOn.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun v hv ↦ lt_of_lt_of_le hy₀.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy₀.2.le hv).1
  have hF'_meas : AEStronglyMeasurable (F' y₀) (volume.restrict (Set.uIoc 0 1)) := by
    have hcont : ContinuousOn (F' y₀) (Set.Ioo 0 1) := by
      have hsqrt_c : ContinuousOn (fun v : ℝ ↦ Real.sqrt ((1 - v) / v)) (Set.Ioo 0 1) :=
        ((continuous_const.sub continuous_id).continuousOn.div (continuousOn_id (s := Set.Ioo 0 1))
          fun v (hv : v ∈ Set.Ioo (0 : ℝ) 1) ↦ hv.1.ne').sqrt
      have hf'_c : ContinuousOn (fun v : ℝ ↦ (1 - v) * deriv (Ftilde m) (y₀ + (1 - y₀) * v))
          (Set.Ioo 0 1) :=
        (continuous_const.sub continuous_id).continuousOn.mul
          (hcd_F'.continuousOn.comp
            (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
            fun v hv ↦ lt_of_lt_of_le hy₀.1
              (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy₀.2.le ⟨hv.1.le, hv.2.le⟩).1)
      exact hsqrt_c.mul hf'_c
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ v ∂volume, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ s,
      ‖F' y v‖ ≤ B * Real.sqrt ((1 - v) / v) := by
    refine Eventually.of_forall fun v hv y hy ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hw := mem_Icc_of_mem_Icc_mem_Icc hy.1.le (by linarith [hy.2, hy₀.2]) ⟨hv.1.le, hv.2⟩
    have h1mv : |1 - v| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]; linarith [hv.1]
    have hsqrt_nn : 0 ≤ Real.sqrt ((1 - v) / v) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsqrt_nn]
    calc Real.sqrt ((1 - v) / v) * (|1 - v| * |deriv (Ftilde m) (y + (1 - y) * v)|)
        ≤ Real.sqrt ((1 - v) / v) * (1 * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1mv (hB _ hw) (abs_nonneg _) zero_le_one) hsqrt_nn
      _ = B * Real.sqrt ((1 - v) / v) := by ring
  have hdiff : ∀ᵐ v ∂volume, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ s,
      HasDerivAt (fun x : ℝ ↦ F x v) (F' y v) y := by
    refine Eventually.of_forall fun v hv y hy ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hw_pos : 0 < y + (1 - y) * v :=
      lt_of_lt_of_le hy2_pos
        (mem_Icc_of_mem_Icc_mem_Icc hy.1.le (by linarith [hy.2, hy₀.2]) ⟨hv.1.le, hv.2⟩).1
    have hF_diff : HasDerivAt (Ftilde m) (deriv (Ftilde m) (y + (1 - y) * v)) (y + (1 - y) * v) :=
      (hcd_F.contDiffAt (isOpen_Ioi.mem_nhds hw_pos)).differentiableAt (by simp) |>.hasDerivAt
    have harg : HasDerivAt (fun x : ℝ ↦ x + (1 - x) * v) (1 - v) y :=
      ((hasDerivAt_id y).add (((hasDerivAt_id y).const_sub 1).mul_const v)).congr_deriv (by ring)
    exact ((hF_diff.comp y harg).const_mul (Real.sqrt ((1 - v) / v))).congr_deriv (by
      dsimp [F']; ring)
  have hPhi_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    hF_meas hF_int hF'_meas hbound (intervalIntegrable_inv_sqrt_mul_sqrt_one_sub.const_mul B)
    hdiff).2
  have hprod_deriv : HasDerivAt (fun y : ℝ ↦ (1 - y) * PhiEven m y)
      ((-1 : ℝ) * PhiEven m y₀ + (1 - y₀) * ∫ v : ℝ in (0 : ℝ)..1, F' y₀ v) y₀ :=
    ((hasDerivAt_id y₀).const_sub 1).mul hPhi_deriv
  have hev_J : askeyEvenAbelTransform m =ᶠ[𝓝 y₀] fun y : ℝ ↦ (1 - y) * PhiEven m y := by
    filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
    exact JEven_eq_one_sub_mul_PhiEven hm hy
  refine (hprod_deriv.congr_of_eventuallyEq hev_J).congr_deriv ?_
  have hint_F'0 : IntervalIntegrable (F' y₀) volume 0 1 := by
    refine intervalIntegrable_inv_sqrt_mul_continuousOn ?_
    exact (continuous_const.sub continuous_id).continuousOn.mul
      (hcd_F'.continuousOn.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun v hv ↦ lt_of_lt_of_le hy₀.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy₀.2.le hv).1)
  have heq_comb : (-1 : ℝ) * PhiEven m y₀ + (1 - y₀) * ∫ v : ℝ in (0 : ℝ)..1, F' y₀ v =
      -(∫ v : ℝ in (0 : ℝ)..1, Real.sqrt ((1 - v) / v) *
        ((1 / 2 : ℝ) * Ftilde m (y₀ + (1 - y₀) * v) + Htilde m (y₀ + (1 - y₀) * v))) := by
    rw [PhiEven, ← intervalIntegral.integral_const_mul (-1 : ℝ),
      ← intervalIntegral.integral_const_mul (1 - y₀),
      ← intervalIntegral.integral_add (hF_int.const_mul _) (hint_F'0.const_mul _),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with v hv
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hw_oc : y₀ + (1 - y₀) * v ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hy₀.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy₀.2.le ⟨hv.1.le, hv.2⟩).1,
        (mem_Icc_of_mem_Icc_mem_Icc le_rfl hy₀.2.le ⟨hv.1.le, hv.2⟩).2⟩
    have hode := one_sub_mul_deriv_Ftilde hm hw_oc
    have h1mw : 1 - (y₀ + (1 - y₀) * v) = (1 - y₀) * (1 - v) := by ring
    dsimp only [F, F']
    calc (-1 : ℝ) * (Real.sqrt ((1 - v) / v) * Ftilde m (y₀ + (1 - y₀) * v)) +
          (1 - y₀) * (Real.sqrt ((1 - v) / v) * ((1 - v) * deriv (Ftilde m) (y₀ + (1 - y₀) * v)))
        = Real.sqrt ((1 - v) / v) * (-Ftilde m (y₀ + (1 - y₀) * v) +
            (1 - (y₀ + (1 - y₀) * v)) * deriv (Ftilde m) (y₀ + (1 - y₀) * v)) := by
          rw [h1mw]; ring
      _ = -(Real.sqrt ((1 - v) / v) *
            ((1 / 2 : ℝ) * Ftilde m (y₀ + (1 - y₀) * v) + Htilde m (y₀ + (1 - y₀) * v))) := by
          rw [hode]; ring
  rw [heq_comb, askeyEvenDensity_eq_gEven]
  have hcancel : Real.pi * askeyEvenGamma m * (Real.pi * askeyEvenGamma m)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_pos Real.pi_pos (askeyEvenGamma_pos m)).ne'
  rw [← mul_assoc, hcancel, one_mul]

/-- Differential integral identity $J_m(y) = \pi\,\gamma_m \int_y^1 g_{2m}(s)\,\mathrm{d}s$
on $(0, 1)$ for $m \ge 1$. -/
theorem askeyEvenAbelTransform_eq_integral_density {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (askeyEvenDensity m) volume y 1 ∧
      askeyEvenAbelTransform m y =
        Real.pi * askeyEvenGamma m * ∫ s : ℝ in y..1, askeyEvenDensity m s := by
  obtain ⟨C, hC0, hC⟩ := askeyEvenDensity_le hm
  have hint_g : IntervalIntegrable (askeyEvenDensity m) volume y 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.2.le]
    refine (integrableOn_const (C := C * y ^ (-(m : ℝ))) (hs := measure_Ioo_lt_top.ne)).mono'
      ((continuousOn_askeyEvenDensity hm).mono (Set.Ioo_subset_Ioo_left hy.1.le)
        |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hy.1 hs.1, hs.2⟩
    rw [Real.norm_of_nonneg (askeyEvenDensity_nonneg hm hs_oo)]
    exact (hC s hs_oo).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy.1 hs.1.le (by linarith [show (0 : ℝ) ≤ m by positivity])) hC0)
  have hderiv : ∀ s ∈ Set.Ioo y 1,
      HasDerivAt (askeyEvenAbelTransform m)
        (-(Real.pi * askeyEvenGamma m * askeyEvenDensity m s)) s :=
    fun s hs ↦ hasDerivAt_JEven hm ⟨lt_trans hy.1 hs.1, hs.2⟩
  have ha : Tendsto (askeyEvenAbelTransform m) (𝓝[>] y) (𝓝 (askeyEvenAbelTransform m y)) :=
    (hasDerivAt_JEven hm hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (askeyEvenAbelTransform m) (𝓝[<] 1) (𝓝 0) := by
    have hcd_F := contDiffOn_Ftilde hm
    have hsub : Set.Icc (y / 2) 1 ⊆ Set.Ioi (0 : ℝ) := fun w hw ↦
      lt_of_lt_of_le (by linarith [hy.1]) hw.1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcd_F.continuousOn.mono hsub)
    have hbound_ev : ∀ᶠ b in 𝓝[<] 1, ‖askeyEvenAbelTransform m b‖ ≤ (1 - b) * (2 * B) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hy.1, hy.2] : (y / 2) < 1)] with b hb
      have hb_oo : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by linarith [hy.1]) hb.1, hb.2⟩
      rw [JEven_eq_one_sub_mul_PhiEven hm hb_oo, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hb.2.le)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hb.2.le)
      have hint_b : IntervalIntegrable (fun v : ℝ ↦ Real.sqrt ((1 - v) / v) *
          Ftilde m (b + (1 - b) * v)) volume 0 1 := by
        refine intervalIntegrable_inv_sqrt_mul_continuousOn ?_
        exact hcd_F.continuousOn.comp
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun v hv ↦ lt_of_lt_of_le hb_oo.1 (mem_Icc_of_mem_Icc_mem_Icc le_rfl hb.2.le hv).1
      have hnorm : |PhiEven m b| ≤ ∫ v : ℝ in (0 : ℝ)..1,
          |Real.sqrt ((1 - v) / v) * Ftilde m (b + (1 - b) * v)| := by
        simpa [Real.norm_eq_abs, PhiEven] using
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
            (f := fun v : ℝ ↦ Real.sqrt ((1 - v) / v) * Ftilde m (b + (1 - b) * v))
      have hmono : (∫ v : ℝ in (0 : ℝ)..1, |Real.sqrt ((1 - v) / v) * Ftilde m (b + (1 - b) * v)|) ≤
          ∫ v : ℝ in (0 : ℝ)..1, B * v ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_b.abs
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
            (by norm_num)).const_mul B) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        by_cases hv0 : v = 0
        · subst hv0; simp [Real.zero_rpow]
        · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
          have hsqrt_le : Real.sqrt ((1 - v) / v) ≤ v ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_div (sub_nonneg.mpr hv.2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              div_eq_mul_inv, ← Real.rpow_neg hv.1]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hv.1 _)
              (Real.rpow_le_one (sub_nonneg.mpr hv.2) (by linarith) (by norm_num))
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt ((1 - v) / v) * |Ftilde m (b + (1 - b) * v)|
              ≤ v ^ (-(1 / 2 : ℝ)) * B := mul_le_mul hsqrt_le
                (hB _ (mem_Icc_of_mem_Icc_mem_Icc hb.1.le hb.2.le hv))
                (abs_nonneg _) (Real.rpow_nonneg hv_pos.le _)
            _ = B * v ^ (-(1 / 2 : ℝ)) := mul_comm _ _
      have hint_val : (∫ v : ℝ in (0 : ℝ)..1, B * v ^ (-(1 / 2 : ℝ))) = 2 * B := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (by norm_num)]
        norm_num [Real.zero_rpow]; ring
      exact hnorm.trans (hmono.trans_eq hint_val)
    have h0_tend : Tendsto (fun b : ℝ ↦ (1 - b) * (2 * B)) (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun b : ℝ ↦ (1 - b) * (2 * B)) 1 :=
        ((continuous_const.sub continuous_id).mul_const (2 * B)).continuousAt
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev h0_tend)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy.2 hderiv
    ((hint_g.const_mul (Real.pi * askeyEvenGamma m)).neg) ha hb
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  exact ⟨hint_g, by linarith⟩

end PrivateTheory

end ProbabilityTheory

end
