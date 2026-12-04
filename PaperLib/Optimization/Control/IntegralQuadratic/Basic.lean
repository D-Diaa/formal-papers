module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vector $\mathcal{L}_2$/$\mathcal{L}_\infty$ Signals, Virtual Filters, and Hard IQCs

Continuous-time vector-valued signal spaces $\mathcal{L}_2([0, \infty), \mathbb{R}^d)$ and
$\mathcal{L}_\infty([0, \infty), \mathbb{R}^d)$, Euclidean norm triangle inequalities (including the
relative $\mathcal{L}_2$ tracking error bound
$\|y - \hat{y}\|_2 < \frac{2\gamma}{1-\gamma}\|\hat{y}\|_2$),
continuous-time LTI virtual filters $\Psi$, frequency-domain and hard finite-horizon time-domain
Integral Quadratic Constraints (IQCs), direct-sum filter composition
$\Psi_\delta \oplus \Psi_\epsilon$, and concrete static sector and norm-bounded hard IQC
multipliers.

## Main declarations

- **Vector signal spaces & norms**: `PaperLib.Dynamics.truncatedVecL2EnergySq`,
  `PaperLib.Dynamics.vecL2EnergySq`, `PaperLib.Dynamics.IsVecL2Signal`,
  `PaperLib.Dynamics.vecL2Norm`, `PaperLib.Dynamics.vecLInfNorm`,
  `PaperLib.Dynamics.vecL2Norm_add_le`, `PaperLib.Dynamics.sq_vecL2Norm_sumElim`,
  `PaperLib.Dynamics.relativeError_lt_of_rise_le`,
  `PaperLib.Dynamics.vecL2Norm_le_of_truncated_le`.
- **Virtual filters & Hard IQCs**: `PaperLib.Dynamics.VirtualFilter`,
  `PaperLib.Dynamics.VirtualFilter.IsTrajectory`,
  `PaperLib.Dynamics.VirtualFilter.directSum`, `PaperLib.Dynamics.HasFrequencyIQC`,
  `PaperLib.Dynamics.HasHardIQC`, `PaperLib.Dynamics.HasHardIQC.directSum_integral_nonneg`.
- **Canonical static multipliers**: `PaperLib.Dynamics.staticSectorMultiplier`,
  `PaperLib.Dynamics.hasHardIQC_staticSector`, `PaperLib.Dynamics.staticNormMultiplier`,
  `PaperLib.Dynamics.hasHardIQC_staticNorm`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
- G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, doi:10.1201/b15060.
- L. Lessard, B. Recht, and A. Packard, *Analysis and design of optimization algorithms via
  integral quadratic constraints*, SIAM J. Optim. 26(1), 57–95, 2016, doi:10.1137/15M1009597.
- M. Fazlyab, A. Ribeiro, M. Morari, and V. M. Preciado, *Analysis of optimization algorithms via
  integral quadratic constraints: nonstrongly convex problems*, SIAM J. Optim. 28(3), 2654–2689,
  2018, doi:10.1137/17M1136845.
-/

public section

open scoped ENNReal

namespace PaperLib.Dynamics

open Matrix MeasureTheory Set

/-! ### 1. Vector-valued continuous-time $\mathcal{L}_2$ and $\mathcal{L}_\infty$ signal spaces -/

section VecSignals

variable {d : Type*} [Fintype d]

/-- Instantaneous squared Euclidean norm $\sum_{i \in d} u_i(t)^2$ of a vector signal. -/
def vecNormSq (u : d → ℝ) : ℝ := ∑ i : d, (u i) ^ 2

theorem vecNormSq_def (u : d → ℝ) : vecNormSq u = ∑ i : d, (u i) ^ 2 := by rfl

@[simp, grind =]
theorem vecNormSq_zero : vecNormSq (0 : d → ℝ) = 0 := by simp [vecNormSq]

theorem vecNormSq_nonneg (u : d → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)

theorem vecNormSq_neg (u : d → ℝ) : vecNormSq (-u) = vecNormSq u := by
  simp [vecNormSq]

theorem vecNormSq_smul (c : ℝ) (u : d → ℝ) : vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

@[simp, grind =]
theorem vecNormSq_sumElim {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (u₁ : d₁ → ℝ) (u₂ : d₂ → ℝ) :
    vecNormSq (Sum.elim u₁ u₂) = vecNormSq u₁ + vecNormSq u₂ := by
  simp [vecNormSq, Fintype.sum_sum_type]

theorem vecNormSq_dotProduct_self (u : d → ℝ) : vecNormSq u = dotProduct u u := by
  simp [vecNormSq, dotProduct, sq]

/-- Finite-horizon squared $\mathcal{L}_2[0, T]$ energy $\int_0^T \|u(t)\|_2^2\,dt$. -/
noncomputable def truncatedVecL2EnergySq (u : ℝ → d → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, vecNormSq (u t)

theorem truncatedVecL2EnergySq_def (u : ℝ → d → ℝ) (T : ℝ) :
    truncatedVecL2EnergySq u T = ∫ t in (0 : ℝ)..T, vecNormSq (u t) := by rfl

@[simp, grind =]
theorem truncatedVecL2EnergySq_zero (T : ℝ) :
    truncatedVecL2EnergySq (0 : ℝ → d → ℝ) T = 0 := by
  simp [truncatedVecL2EnergySq]

@[simp, grind =]
theorem truncatedVecL2EnergySq_zero_right (u : ℝ → d → ℝ) :
    truncatedVecL2EnergySq u 0 = 0 := by
  simp [truncatedVecL2EnergySq]

theorem truncatedVecL2EnergySq_nonneg (u : ℝ → d → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ truncatedVecL2EnergySq u T :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ vecNormSq_nonneg (u t)

/-- Infinite-horizon squared $\mathcal{L}_2[0, \infty)$ energy
$\int_{[0, \infty)} \|u(t)\|_2^2\,dt$. -/
noncomputable def vecL2EnergySq (u : ℝ → d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecNormSq (u t))

theorem vecL2EnergySq_def (u : ℝ → d → ℝ) :
    vecL2EnergySq u = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecNormSq (u t)) := by rfl

@[simp, grind =]
theorem vecL2EnergySq_zero : vecL2EnergySq (0 : ℝ → d → ℝ) = 0 := by
  simp [vecL2EnergySq]

theorem vecL2EnergySq_neg (u : ℝ → d → ℝ) : vecL2EnergySq (-u) = vecL2EnergySq u := by
  simp [vecL2EnergySq, vecNormSq_neg]

theorem vecL2EnergySq_smul (c : ℝ) (u : ℝ → d → ℝ) :
    vecL2EnergySq (fun t ↦ c • u t) = ENNReal.ofReal (c ^ 2) * vecL2EnergySq u := by
  have h : (fun t ↦ ENNReal.ofReal (vecNormSq (c • u t))) =
      fun t ↦ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (vecNormSq (u t)) := by
    ext t
    rw [vecNormSq_smul, ENNReal.ofReal_mul (sq_nonneg c)]
  simp only [vecL2EnergySq, h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Stacked block-signal squared energy decomposes additively:
$\|u_1 \oplus u_2\|_{\mathcal{L}_2}^2 = \|u_1\|_{\mathcal{L}_2}^2 + \|u_2\|_{\mathcal{L}_2}^2$. -/
theorem vecL2EnergySq_sumElim {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    {u₁ : ℝ → d₁ → ℝ} {u₂ : ℝ → d₂ → ℝ}
    (hu₁ : AEMeasurable (fun t ↦ ENNReal.ofReal (vecNormSq (u₁ t)))
      (volume.restrict (Set.Ici 0))) :
    vecL2EnergySq (fun t ↦ Sum.elim (u₁ t) (u₂ t)) = vecL2EnergySq u₁ + vecL2EnergySq u₂ := by
  simp only [vecL2EnergySq, vecNormSq_sumElim]
  have heq : (fun t ↦ ENNReal.ofReal (vecNormSq (u₁ t) + vecNormSq (u₂ t))) =
      fun t ↦ ENNReal.ofReal (vecNormSq (u₁ t)) + ENNReal.ofReal (vecNormSq (u₂ t)) := by
    ext t
    exact ENNReal.ofReal_add (vecNormSq_nonneg (u₁ t)) (vecNormSq_nonneg (u₂ t))
  rw [heq, lintegral_add_left' hu₁]

theorem ofReal_truncatedVecL2EnergySq_le_vecL2EnergySq {u : ℝ → d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable (fun t ↦ vecNormSq (u t)) volume 0 T) :
    ENNReal.ofReal (truncatedVecL2EnergySq u T) ≤ vecL2EnergySq u := by
  rw [truncatedVecL2EnergySq, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hu)
      (Filter.Eventually.of_forall fun t ↦ vecNormSq_nonneg (u t))]
  exact lintegral_mono_set fun _ ht ↦ le_of_lt ht.1

/-- Membership in $\mathcal{L}_2([0, \infty), \mathbb{R}^d)$: strongly measurable on `[0, ∞)`
with finite total squared Euclidean energy. -/
def IsVecL2Signal (u : ℝ → d → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧ vecL2EnergySq u < ⊤

@[grind =]
theorem isVecL2Signal_iff (u : ℝ → d → ℝ) :
    IsVecL2Signal u ↔
      AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧ vecL2EnergySq u < ⊤ := Iff.rfl

private lemma aestronglyMeasurable_vecNormSq {e : Type*} [Fintype e] {u : ℝ → e → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ici 0))) :
    AEStronglyMeasurable (fun t ↦ vecNormSq (u t)) (volume.restrict (Set.Ici 0)) := by
  have hfn : (fun t ↦ vecNormSq (u t)) = ∑ i : e, fun t ↦ u t i ^ 2 := by
    ext t
    simp [vecNormSq]
  rw [hfn]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_aestronglyMeasurable hu).pow 2

theorem isVecL2Signal_zero : IsVecL2Signal (0 : ℝ → d → ℝ) :=
  ⟨aestronglyMeasurable_const, by simp⟩

theorem IsVecL2Signal.neg {u : ℝ → d → ℝ} (hu : IsVecL2Signal u) : IsVecL2Signal (-u) :=
  ⟨hu.1.neg, by simpa [vecL2EnergySq_neg] using hu.2⟩

theorem IsVecL2Signal.smul {u : ℝ → d → ℝ} (hu : IsVecL2Signal u) (c : ℝ) :
    IsVecL2Signal (fun t ↦ c • u t) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  rw [vecL2EnergySq_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2

theorem IsVecL2Signal.add {u₁ u₂ : ℝ → d → ℝ}
    (hu₁ : IsVecL2Signal u₁) (hu₂ : IsVecL2Signal u₂) :
    IsVecL2Signal (u₁ + u₂) := by
  refine ⟨hu₁.1.add hu₂.1, ?_⟩
  have hmeas : AEMeasurable (fun t ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (vecNormSq (u₁ t)))
      (volume.restrict (Set.Ici 0)) :=
    ((aestronglyMeasurable_vecNormSq hu₁.1).aemeasurable.ennreal_ofReal).const_mul 2
  have hmul : ∀ v : ℝ → d → ℝ, (∫⁻ t in Set.Ici (0 : ℝ),
      2 * ENNReal.ofReal (vecNormSq (v t))) = 2 * vecL2EnergySq v :=
    fun _ ↦ lintegral_const_mul' _ _ (by simp)
  have hle : vecL2EnergySq (u₁ + u₂) ≤ 2 * vecL2EnergySq u₁ + 2 * vecL2EnergySq u₂ := by
    rw [← hmul u₁, ← hmul u₂, ← lintegral_add_left' hmeas]
    refine lintegral_mono fun t ↦ ?_
    have hn1 : 0 ≤ vecNormSq (u₁ t) := vecNormSq_nonneg (u₁ t)
    have hn2 : 0 ≤ vecNormSq (u₂ t) := vecNormSq_nonneg (u₂ t)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hn1) (mul_nonneg (by norm_num) hn2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [vecNormSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u₁ t i - u₂ t i)]
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hu₁.2, ENNReal.mul_lt_top (by simp) hu₂.2⟩)

theorem IsVecL2Signal.sub {u₁ u₂ : ℝ → d → ℝ}
    (hu₁ : IsVecL2Signal u₁) (hu₂ : IsVecL2Signal u₂) :
    IsVecL2Signal (u₁ - u₂) := by
  simpa only [sub_eq_add_neg] using hu₁.add hu₂.neg

theorem IsVecL2Signal.sumElim {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    {u₁ : ℝ → d₁ → ℝ} {u₂ : ℝ → d₂ → ℝ}
    (hu₁ : IsVecL2Signal u₁) (hu₂ : IsVecL2Signal u₂) :
    IsVecL2Signal (fun t ↦ Sum.elim (u₁ t) (u₂ t)) := by
  have hcont : Continuous (fun p : (d₁ → ℝ) × (d₂ → ℝ) ↦ Sum.elim p.1 p.2) :=
    continuous_pi fun x ↦ by
      rcases x with i | j
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
  refine ⟨hcont.comp_aestronglyMeasurable (hu₁.1.prodMk hu₂.1), ?_⟩
  rw [vecL2EnergySq_sumElim (aestronglyMeasurable_vecNormSq hu₁.1).aemeasurable.ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨hu₁.2, hu₂.2⟩

/-- Real-valued $\mathcal{L}_2([0, \infty), \mathbb{R}^d)$ norm
$\|u\|_2 = \bigl(\int_{[0, \infty)} \|u(t)\|_2^2\,dt\bigr)^{1/2}$. -/
noncomputable def vecL2Norm (u : ℝ → d → ℝ) : ℝ :=
  Real.sqrt (vecL2EnergySq u).toReal

theorem vecL2Norm_def (u : ℝ → d → ℝ) :
    vecL2Norm u = Real.sqrt (vecL2EnergySq u).toReal := by rfl

@[simp, grind =]
theorem vecL2Norm_zero : vecL2Norm (0 : ℝ → d → ℝ) = 0 := by
  simp [vecL2Norm]

theorem vecL2Norm_nonneg (u : ℝ → d → ℝ) : 0 ≤ vecL2Norm u :=
  Real.sqrt_nonneg _

theorem sq_vecL2Norm (u : ℝ → d → ℝ) : vecL2Norm u ^ 2 = (vecL2EnergySq u).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- Pythagorean decomposition of the squared $\mathcal{L}_2$ norm for stacked signals:
$\|u_1 \oplus u_2\|_2^2 = \|u_1\|_2^2 + \|u_2\|_2^2$. -/
theorem sq_vecL2Norm_sumElim {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    {u₁ : ℝ → d₁ → ℝ} {u₂ : ℝ → d₂ → ℝ}
    (hu₁ : IsVecL2Signal u₁) (hu₂ : IsVecL2Signal u₂) :
    vecL2Norm (fun t ↦ Sum.elim (u₁ t) (u₂ t)) ^ 2 = vecL2Norm u₁ ^ 2 + vecL2Norm u₂ ^ 2 := by
  rw [sq_vecL2Norm,
    vecL2EnergySq_sumElim (aestronglyMeasurable_vecNormSq hu₁.1).aemeasurable.ennreal_ofReal,
    ENNReal.toReal_add hu₁.2.ne hu₂.2.ne, sq_vecL2Norm, sq_vecL2Norm]

/-- Triangle inequality for `vecL2Norm` on `IsVecL2Signal`. -/
theorem vecL2Norm_add_le {u₁ u₂ : ℝ → d → ℝ}
    (hu₁ : IsVecL2Signal u₁) (hu₂ : IsVecL2Signal u₂) :
    vecL2Norm (u₁ + u₂) ≤ vecL2Norm u₁ + vecL2Norm u₂ := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hm₁ : AEStronglyMeasurable (fun t ↦ Real.sqrt (vecNormSq (u₁ t))) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_vecNormSq hu₁.1)
  have hm₂ : AEStronglyMeasurable (fun t ↦ Real.sqrt (vecNormSq (u₂ t))) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_vecNormSq hu₂.1)
  have h1_nn : ∀ t, 0 ≤ Real.sqrt (vecNormSq (u₁ t)) := fun t ↦ Real.sqrt_nonneg _
  have h2_nn : ∀ t, 0 ≤ Real.sqrt (vecNormSq (u₂ t)) := fun t ↦ Real.sqrt_nonneg _
  have hsum_nn : ∀ t, 0 ≤ Real.sqrt (vecNormSq ((u₁ + u₂) t)) := fun t ↦ Real.sqrt_nonneg _
  have hpt : ∀ t, Real.sqrt (vecNormSq ((u₁ + u₂) t)) ≤
      Real.sqrt (vecNormSq (u₁ t)) + Real.sqrt (vecNormSq (u₂ t)) := by
    intro t
    have hdot : (dotProduct (u₁ t) (u₂ t)) ^ 2 ≤ vecNormSq (u₁ t) * vecNormSq (u₂ t) := by
      simp only [vecNormSq, dotProduct]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u₁ t) (u₂ t)
    have hcs : |dotProduct (u₁ t) (u₂ t)| ≤
        Real.sqrt (vecNormSq (u₁ t)) * Real.sqrt (vecNormSq (u₂ t)) := by
      rw [← Real.sqrt_mul (vecNormSq_nonneg (u₁ t))]
      exact Real.abs_le_sqrt hdot
    have hexp : vecNormSq ((u₁ + u₂) t) =
        vecNormSq (u₁ t) + 2 * dotProduct (u₁ t) (u₂ t) + vecNormSq (u₂ t) := by
      simp only [vecNormSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hle_abs := le_abs_self (dotProduct (u₁ t) (u₂ t))
    calc vecNormSq ((u₁ + u₂) t)
        = vecNormSq (u₁ t) + 2 * dotProduct (u₁ t) (u₂ t) + vecNormSq (u₂ t) := hexp
      _ ≤ vecNormSq (u₁ t) + 2 * (Real.sqrt (vecNormSq (u₁ t)) * Real.sqrt (vecNormSq (u₂ t))) +
            vecNormSq (u₂ t) := by linarith
      _ = (Real.sqrt (vecNormSq (u₁ t)) + Real.sqrt (vecNormSq (u₂ t))) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]
            ring
  have hlint1 : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecNormSq (u₁ t))) =
      ∫⁻ a : ℝ, ENNReal.ofReal (Real.sqrt (vecNormSq (u₁ a))) ^ 2 ∂μ := by
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_pow (h1_nn t), Real.sq_sqrt (vecNormSq_nonneg _)]
  have hlint2 : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (vecNormSq (u₂ t))) =
      ∫⁻ a : ℝ, ENNReal.ofReal (Real.sqrt (vecNormSq (u₂ a))) ^ 2 ∂μ := by
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_pow (h2_nn t), Real.sq_sqrt (vecNormSq_nonneg _)]
  have hmink :
      (∫⁻ a : ℝ, ((fun x ↦ ENNReal.ofReal (Real.sqrt (vecNormSq (u₁ x)))) +
        fun x ↦ ENNReal.ofReal (Real.sqrt (vecNormSq (u₂ x)))) a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ a : ℝ, ENNReal.ofReal (Real.sqrt (vecNormSq (u₁ a))) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ a : ℝ, ENNReal.ofReal (Real.sqrt (vecNormSq (u₂ a))) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using
      ENNReal.lintegral_Lp_add_le hm₁.aemeasurable.ennreal_ofReal
        hm₂.aemeasurable.ennreal_ofReal one_le_two
  have hleft : vecL2EnergySq (u₁ + u₂) ^ (1 / 2 : ℝ) ≤
      (∫⁻ a : ℝ, ((fun x ↦ ENNReal.ofReal (Real.sqrt (vecNormSq (u₁ x)))) +
        fun x ↦ ENNReal.ofReal (Real.sqrt (vecNormSq (u₂ x)))) a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t ↦ ?_) (by norm_num)
    simp only [Pi.add_apply, ENNReal.rpow_two, ← ENNReal.ofReal_add (h1_nn t) (h2_nn t),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ √(vecNormSq (u₁ t)) + √(vecNormSq (u₂ t)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sq_sqrt (vecNormSq_nonneg (u₁ t + u₂ t))]
    exact pow_le_pow_left₀ (hsum_nn t) (hpt t) 2
  have hpow2 : ∀ X : ℝ → ℝ≥0∞, (∫⁻ a : ℝ, X a ^ (2 : ℝ) ∂μ) = ∫⁻ a : ℝ, X a ^ (2 : ℕ) ∂μ :=
    fun X ↦ lintegral_congr fun t ↦ by simp
  have hchain : (vecL2EnergySq (u₁ + u₂)) ^ (1 / 2 : ℝ) ≤
      (vecL2EnergySq u₁) ^ (1 / 2 : ℝ) + (vecL2EnergySq u₂) ^ (1 / 2 : ℝ) := by
    have htr := hleft.trans hmink
    rw [hpow2, hpow2] at htr
    rw [vecL2EnergySq_def u₁, vecL2EnergySq_def u₂, hlint1, hlint2]
    exact htr
  have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hu₁.2.ne,
     ENNReal.rpow_lt_top_of_nonneg (by positivity) hu₂.2.ne⟩).ne hchain
  rw [ENNReal.toReal_add (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu₁.2.ne).ne
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu₂.2.ne).ne] at hreal
  simpa only [vecL2Norm, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow] using hreal

/-- Monotone supremum characterization of infinite-horizon $\mathcal{L}_2$ energy:
$\|u\|_{\mathcal{L}_2}^2 = \sup_{n \in \mathbb{N}} \int_{(0, n]} \|u(t)\|_2^2\,dt$. -/
theorem vecL2EnergySq_eq_iSup_lintegral {u : ℝ → d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ici 0))) :
    vecL2EnergySq u =
      ⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) n, ENNReal.ofReal (vecNormSq (u t)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hμ_eq : volume.restrict (Set.Ici (0 : ℝ)) = μ :=
    (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (vecNormSq (u t))
  have hg : AEMeasurable g μ := by
    rw [← hμ_eq]
    exact (aestronglyMeasurable_vecNormSq hu).aemeasurable.ennreal_ofReal
  obtain ⟨g₀, hg₀_meas, hg_ae⟩ := hg
  let f : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ Set.indicator (Set.Iic (n : ℝ)) g₀ t
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦ hg₀_meas.indicator measurableSet_Iic
  have hf_mono : Monotone f := fun m n hmn t ↦
    Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
      (fun _ ↦ bot_le) t
  have hf_sup : ∀ t, g₀ t = ⨆ n : ℕ, f n t := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine le_antisymm (le_iSup_of_le n (by simp [f, Set.mem_Iic.mpr hn]))
      (iSup_le fun k ↦ Set.indicator_le_self _ _ t)
  have hlint : vecL2EnergySq u = ⨆ n : ℕ, ∫⁻ t, f n t ∂μ := by
    rw [vecL2EnergySq, hμ_eq]
    calc ∫⁻ t, g t ∂μ = ∫⁻ t, g₀ t ∂μ := lintegral_congr_ae hg_ae
      _ = ∫⁻ t, (⨆ n : ℕ, f n t) ∂μ := lintegral_congr hf_sup
      _ = ⨆ n : ℕ, ∫⁻ t, f n t ∂μ := lintegral_iSup hf_meas hf_mono
  rw [hlint]
  refine iSup_congr fun n ↦ ?_
  have hcongr_ioc : (∫⁻ t in Set.Ioc (0 : ℝ) n, g t) = ∫⁻ t in Set.Ioc (0 : ℝ) n, g₀ t :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hg_ae)
  rw [hcongr_ioc, lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
  rfl

/-- For an `IsVecL2Signal u` and `T ≥ 0`, the real truncated squared $\mathcal{L}_2$ energy
agrees with the Lebesgue integral of `ENNReal.ofReal (vecNormSq (u t))` over `(0, T]`. -/
theorem IsVecL2Signal.ofReal_truncatedVecL2EnergySq_eq {u : ℝ → d → ℝ}
    (hu : IsVecL2Signal u) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (truncatedVecL2EnergySq u T) =
      ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (vecNormSq (u t)) := by
  have hint : IntegrableOn (fun t ↦ vecNormSq (u t)) (Set.Ioc 0 T) := by
    refine ⟨(aestronglyMeasurable_vecNormSq hu.1).mono_set (fun _ ht ↦ le_of_lt ht.1), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t ↦ vecNormSq_nonneg (u t))]
    exact lt_of_le_of_lt (lintegral_mono_set fun _ ht ↦ le_of_lt ht.1) hu.2
  rw [truncatedVecL2EnergySq, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun t ↦ vecNormSq_nonneg (u t))]

/-- Infinite-horizon $\mathcal{L}_2$-norm comparison from finite-horizon energy bounds: if
`z` and `η` belong to $\mathcal{L}_2$, `c ≥ 0`, and
`truncatedVecL2EnergySq z T ≤ c * truncatedVecL2EnergySq η T` for all `T ≥ 0`, then
`vecL2Norm z ≤ Real.sqrt c * vecL2Norm η`. -/
theorem vecL2Norm_le_of_truncated_le {n_z n_η : Type*} [Fintype n_z] [Fintype n_η]
    {z : ℝ → n_z → ℝ} {η : ℝ → n_η → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hz : IsVecL2Signal z) (hη : IsVecL2Signal η)
    (hbound : ∀ T : ℝ, 0 ≤ T → truncatedVecL2EnergySq z T ≤ c * truncatedVecL2EnergySq η T) :
    vecL2Norm z ≤ Real.sqrt c * vecL2Norm η := by
  have hle : vecL2EnergySq z ≤ ENNReal.ofReal c * vecL2EnergySq η := by
    rw [vecL2EnergySq_eq_iSup_lintegral hz.1]
    refine iSup_le fun n ↦ ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← hz.ofReal_truncatedVecL2EnergySq_eq hn]
    calc ENNReal.ofReal (truncatedVecL2EnergySq z n)
        ≤ ENNReal.ofReal (c * truncatedVecL2EnergySq η n) :=
          ENNReal.ofReal_le_ofReal (hbound n hn)
      _ = ENNReal.ofReal c * ENNReal.ofReal (truncatedVecL2EnergySq η n) :=
          ENNReal.ofReal_mul hc
      _ ≤ ENNReal.ofReal c * vecL2EnergySq η :=
          mul_le_mul_of_nonneg_left
            (hη.ofReal_truncatedVecL2EnergySq_eq hn ▸
              lintegral_mono_set fun _ ht ↦ le_of_lt ht.1)
            bot_le
  have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hη.2).ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← Real.sq_sqrt hc] at hreal
  rw [vecL2Norm, vecL2Norm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hreal

/-- **Relative $\mathcal{L}_2$ tracking error bound**: for any two
$\mathcal{L}_2([0, \infty), \mathbb{R}^d)$ signals `y` and `yHat` with `0 < γ < 1` and
`0 < vecL2Norm yHat`, if
`vecL2Norm (y - yHat) ≤ γ * Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2)`,
then `vecL2Norm (y - yHat) < (2 * γ / (1 - γ)) * vecL2Norm yHat`. -/
theorem relativeError_lt_of_rise_le {y yHat : ℝ → d → ℝ}
    (hy : IsVecL2Signal y) (hyHat : IsVecL2Signal yHat) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hyHat_pos : 0 < vecL2Norm yHat)
    (hrise : vecL2Norm (y - yHat) ≤ γ * Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2)) :
    vecL2Norm (y - yHat) < (2 * γ / (1 - γ)) * vecL2Norm yHat := by
  have htri : vecL2Norm y ≤ vecL2Norm (y - yHat) + vecL2Norm yHat := by
    have hadd : y = (y - yHat) + yHat := by ext t i; simp
    calc vecL2Norm y = vecL2Norm ((y - yHat) + yHat) := by rw [← hadd]
      _ ≤ vecL2Norm (y - yHat) + vecL2Norm yHat := vecL2Norm_add_le (hy.sub hyHat) hyHat
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rcases eq_or_lt_of_le (vecL2Norm_nonneg y) with hy0 | hy_pos
  · have hrad : Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2) = vecL2Norm yHat := by
      rw [← hy0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hyHat_pos.le]
    rw [hrad] at hrise
    have hstrict : γ < 2 * γ / (1 - γ) := by
      rw [lt_div_iff₀ h1γ]
      nlinarith
    exact hrise.trans_lt (mul_lt_mul_of_pos_right hstrict hyHat_pos)
  · have hsq_lt : vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2 < (vecL2Norm y + vecL2Norm yHat) ^ 2 := by
      nlinarith
    have hpos : 0 < vecL2Norm y + vecL2Norm yHat := by linarith
    have hrad_lt : Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2) <
        vecL2Norm y + vecL2Norm yHat :=
      (Real.sqrt_lt' hpos).mpr hsq_lt
    have hlt : vecL2Norm (y - yHat) < γ * (vecL2Norm (y - yHat) + 2 * vecL2Norm yHat) := by
      calc vecL2Norm (y - yHat)
          ≤ γ * Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2) := hrise
        _ < γ * (vecL2Norm y + vecL2Norm yHat) := mul_lt_mul_of_pos_left hrad_lt hγ0
        _ ≤ γ * ((vecL2Norm (y - yHat) + vecL2Norm yHat) + vecL2Norm yHat) :=
            mul_le_mul_of_nonneg_left (by linarith) hγ0.le
        _ = γ * (vecL2Norm (y - yHat) + 2 * vecL2Norm yHat) := by ring
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1γ]
    nlinarith

/-- Non-strict version of `relativeError_lt_of_rise_le` for all `0 ≤ γ < 1` and all
$\mathcal{L}_2$ signals `y, yHat`. -/
theorem relativeError_le_of_rise_le {y yHat : ℝ → d → ℝ}
    (hy : IsVecL2Signal y) (hyHat : IsVecL2Signal yHat) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrise : vecL2Norm (y - yHat) ≤ γ * Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2)) :
    vecL2Norm (y - yHat) ≤ (2 * γ / (1 - γ)) * vecL2Norm yHat := by
  have htri : vecL2Norm y ≤ vecL2Norm (y - yHat) + vecL2Norm yHat := by
    have hadd : y = (y - yHat) + yHat := by ext t i; simp
    calc vecL2Norm y = vecL2Norm ((y - yHat) + yHat) := by rw [← hadd]
      _ ≤ vecL2Norm (y - yHat) + vecL2Norm yHat := vecL2Norm_add_le (hy.sub hyHat) hyHat
  have hrad_le : Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2) ≤
      vecL2Norm y + vecL2Norm yHat := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (vecL2Norm_nonneg y) (vecL2Norm_nonneg yHat), ?_⟩
    nlinarith [vecL2Norm_nonneg y, vecL2Norm_nonneg yHat]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hle : vecL2Norm (y - yHat) ≤ γ * (vecL2Norm (y - yHat) + 2 * vecL2Norm yHat) := by
    calc vecL2Norm (y - yHat)
        ≤ γ * Real.sqrt (vecL2Norm y ^ 2 + vecL2Norm yHat ^ 2) := hrise
      _ ≤ γ * (vecL2Norm y + vecL2Norm yHat) := mul_le_mul_of_nonneg_left hrad_le hγ0
      _ ≤ γ * (vecL2Norm (y - yHat) + 2 * vecL2Norm yHat) :=
          mul_le_mul_of_nonneg_left (by linarith) hγ0
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
  nlinarith

/-- Essential peak Euclidean norm $\|u\|_\infty = \sup_{t \ge 0} \|u(t)\|_2$ of a signal. -/
noncomputable def vecLInfNorm (u : ℝ → d → ℝ) : ℝ :=
  Real.sqrt (sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = vecNormSq (u t)})

theorem vecLInfNorm_def (u : ℝ → d → ℝ) :
    vecLInfNorm u = Real.sqrt (sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = vecNormSq (u t)}) := by rfl

@[simp, grind =]
theorem vecLInfNorm_zero : vecLInfNorm (0 : ℝ → d → ℝ) = 0 := by
  have hs : {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = vecNormSq ((0 : ℝ → d → ℝ) t)} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.trans (by simp), fun h ↦ ⟨0, le_rfl, h.trans (by simp)⟩⟩
  rw [vecLInfNorm, hs, csSup_singleton, Real.sqrt_zero]

theorem vecLInfNorm_nonneg (u : ℝ → d → ℝ) : 0 ≤ vecLInfNorm u :=
  Real.sqrt_nonneg _

/-- Pointwise Euclidean norm squared is bounded by `vecLInfNorm u ^ 2` whenever `u` is bounded. -/
theorem vecNormSq_le_sq_vecLInfNorm {u : ℝ → d → ℝ}
    (hbdd : BddAbove {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ v = vecNormSq (u t)})
    {t : ℝ} (ht : 0 ≤ t) :
    vecNormSq (u t) ≤ vecLInfNorm u ^ 2 := by
  have hle : vecNormSq (u t) ≤ sSup {v : ℝ | ∃ τ : ℝ, 0 ≤ τ ∧ v = vecNormSq (u τ)} :=
    le_csSup hbdd ⟨t, ht, rfl⟩
  have hs0 : 0 ≤ sSup {v : ℝ | ∃ τ : ℝ, 0 ≤ τ ∧ v = vecNormSq (u τ)} :=
    le_trans (vecNormSq_nonneg (u t)) hle
  rw [vecLInfNorm, Real.sq_sqrt hs0]
  exact hle

/-- If `vecNormSq (u t) ≤ c ^ 2` for all `t ≥ 0` with `0 ≤ c`, then `vecLInfNorm u ≤ c`. -/
theorem vecLInfNorm_le_of_forall_normSq_le {u : ℝ → d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ t : ℝ, 0 ≤ t → vecNormSq (u t) ≤ c ^ 2) :
    vecLInfNorm u ≤ c := by
  rw [vecLInfNorm, Real.sqrt_le_iff]
  refine ⟨hc, csSup_le ⟨vecNormSq (u 0), 0, le_rfl, rfl⟩ ?_⟩
  rintro v ⟨t, ht, rfl⟩
  exact hle t ht

/-- Strict `vecLInfNorm u < c` from a uniform strict margin `∀ t ≥ 0, vecNormSq (u t) ≤ r`
with `r < c ^ 2` and `0 < c`. -/
theorem vecLInfNorm_lt_of_forall_normSq_le {u : ℝ → d → ℝ} {r c : ℝ} (hc : 0 < c)
    (hrc : r < c ^ 2) (hle : ∀ t : ℝ, 0 ≤ t → vecNormSq (u t) ≤ r) :
    vecLInfNorm u < c := by
  rw [vecLInfNorm, Real.sqrt_lt' hc]
  exact lt_of_le_of_lt (csSup_le ⟨vecNormSq (u 0), 0, le_rfl, rfl⟩
    (by rintro v ⟨t, ht, rfl⟩; exact hle t ht)) hrc

end VecSignals

/-! ### 2. Continuous-time LTI virtual filters and hard IQCs -/

section VirtualFilters

/-- Continuous-time LTI virtual filter $\Psi$ mapping external input $p$ and uncertainty output
$q$ to constrained residual output $r$ via state $\psi(0) = 0$,
$\dot{\psi} = A \psi + B_1 q + B_2 p$, $r = C \psi + D_1 q + D_2 p$. -/
@[ext]
structure VirtualFilter (n_ψ n_p n_q n_r : Type*) : Type _ where
  /-- State dynamics matrix $A$. -/
  A : Matrix n_ψ n_ψ ℝ
  /-- Uncertainty-input matrix $B_1$ multiplying $q(t)$. -/
  B₁ : Matrix n_ψ n_q ℝ
  /-- Plant-input matrix $B_2$ multiplying $p(t)$. -/
  B₂ : Matrix n_ψ n_p ℝ
  /-- State-to-output matrix $C$. -/
  C : Matrix n_r n_ψ ℝ
  /-- Uncertainty-feedthrough matrix $D_1$ multiplying $q(t)$. -/
  D₁ : Matrix n_r n_q ℝ
  /-- Plant-feedthrough matrix $D_2$ multiplying $p(t)$. -/
  D₂ : Matrix n_r n_p ℝ

/-- A state-output pair `(ψ, r)` is a zero-initial-condition trajectory of `Ψ` driven by
signals `(p, q)` on `[0, ∞)` if `ψ 0 = 0`, $\dot{\psi}(t) = A \psi(t) + B_1 q(t) + B_2 p(t)$,
and $r(t) = C \psi(t) + D_1 q(t) + D_2 p(t)$ for all `t ≥ 0`. -/
def VirtualFilter.IsTrajectory {n_ψ n_p n_q n_r : Type*}
    [Fintype n_ψ] [Fintype n_p] [Fintype n_q]
    (Ψ : VirtualFilter n_ψ n_p n_q n_r)
    (p : ℝ → n_p → ℝ) (q : ℝ → n_q → ℝ)
    (ψ : ℝ → n_ψ → ℝ) (r : ℝ → n_r → ℝ) : Prop :=
  ψ 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i : n_ψ,
      HasDerivAt (fun τ ↦ ψ τ i)
        ((Ψ.A *ᵥ ψ t + Ψ.B₁ *ᵥ q t + Ψ.B₂ *ᵥ p t) i) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      r t = Ψ.C *ᵥ ψ t + Ψ.D₁ *ᵥ q t + Ψ.D₂ *ᵥ p t)

theorem VirtualFilter.isTrajectory_def {n_ψ n_p n_q n_r : Type*}
    [Fintype n_ψ] [Fintype n_p] [Fintype n_q]
    (Ψ : VirtualFilter n_ψ n_p n_q n_r)
    (p : ℝ → n_p → ℝ) (q : ℝ → n_q → ℝ)
    (ψ : ℝ → n_ψ → ℝ) (r : ℝ → n_r → ℝ) :
    Ψ.IsTrajectory p q ψ r ↔
      ψ 0 = 0 ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i : n_ψ,
          HasDerivAt (fun τ ↦ ψ τ i)
            ((Ψ.A *ᵥ ψ t + Ψ.B₁ *ᵥ q t + Ψ.B₂ *ᵥ p t) i) t) ∧
        (∀ t : ℝ, 0 ≤ t →
          r t = Ψ.C *ᵥ ψ t + Ψ.D₁ *ᵥ q t + Ψ.D₂ *ᵥ p t) := Iff.rfl

/-- Block-diagonal direct sum $\Psi_1 \oplus \Psi_2$ of two virtual filters, stacking
states $\psi = [\psi_1^T, \psi_2^T]^T$, inputs $p = [p_1^T, p_2^T]^T$, $q = [q_1^T, q_2^T]^T$,
and outputs $r = [r_1^T, r_2^T]^T$. -/
def VirtualFilter.directSum {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁)
    (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    VirtualFilter (n_ψ₁ ⊕ n_ψ₂) (n_p₁ ⊕ n_p₂) (n_q₁ ⊕ n_q₂) (n_r₁ ⊕ n_r₂) where
  A := Matrix.fromBlocks Ψ₁.A 0 0 Ψ₂.A
  B₁ := Matrix.fromBlocks Ψ₁.B₁ 0 0 Ψ₂.B₁
  B₂ := Matrix.fromBlocks Ψ₁.B₂ 0 0 Ψ₂.B₂
  C := Matrix.fromBlocks Ψ₁.C 0 0 Ψ₂.C
  D₁ := Matrix.fromBlocks Ψ₁.D₁ 0 0 Ψ₂.D₁
  D₂ := Matrix.fromBlocks Ψ₁.D₂ 0 0 Ψ₂.D₂

@[simp, grind =]
theorem VirtualFilter.directSum_A {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).A = Matrix.fromBlocks Ψ₁.A 0 0 Ψ₂.A := by rfl

@[simp, grind =]
theorem VirtualFilter.directSum_B₁ {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).B₁ = Matrix.fromBlocks Ψ₁.B₁ 0 0 Ψ₂.B₁ := by rfl

@[simp, grind =]
theorem VirtualFilter.directSum_B₂ {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).B₂ = Matrix.fromBlocks Ψ₁.B₂ 0 0 Ψ₂.B₂ := by rfl

@[simp, grind =]
theorem VirtualFilter.directSum_C {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).C = Matrix.fromBlocks Ψ₁.C 0 0 Ψ₂.C := by rfl

@[simp, grind =]
theorem VirtualFilter.directSum_D₁ {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).D₁ = Matrix.fromBlocks Ψ₁.D₁ 0 0 Ψ₂.D₁ := by rfl

@[simp, grind =]
theorem VirtualFilter.directSum_D₂ {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    (Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁) (Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂) :
    (Ψ₁.directSum Ψ₂).D₂ = Matrix.fromBlocks Ψ₁.D₂ 0 0 Ψ₂.D₂ := by rfl

private lemma fromBlocks_diag_mulVec {a₁ b₁ a₂ b₂ : Type*} [Fintype b₁] [Fintype b₂]
    (M₁ : Matrix a₁ b₁ ℝ) (M₂ : Matrix a₂ b₂ ℝ) (x₁ : b₁ → ℝ) (x₂ : b₂ → ℝ) :
    Matrix.fromBlocks M₁ (0 : Matrix a₁ b₂ ℝ) (0 : Matrix a₂ b₁ ℝ) M₂ *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (M₁ *ᵥ x₁) (M₂ *ᵥ x₂) := by
  ext x
  rcases x with i | j <;> simp [fromBlocks_mulVec]

private lemma dotProduct_sumElim {a₁ a₂ : Type*} [Fintype a₁] [Fintype a₂]
    (x₁ y₁ : a₁ → ℝ) (x₂ y₂ : a₂ → ℝ) :
    dotProduct (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = dotProduct x₁ y₁ + dotProduct x₂ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Stacking trajectories `(ψ₁, r₁)` of `Ψ₁` and `(ψ₂, r₂)` of `Ψ₂` produces a trajectory of
`Ψ₁.directSum Ψ₂` on the stacked inputs. -/
theorem VirtualFilter.IsTrajectory.directSum
    {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    [Fintype n_ψ₁] [Fintype n_p₁] [Fintype n_q₁]
    [Fintype n_ψ₂] [Fintype n_p₂] [Fintype n_q₂]
    {Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁}
    {Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂}
    {p₁ : ℝ → n_p₁ → ℝ} {q₁ : ℝ → n_q₁ → ℝ} {ψ₁ : ℝ → n_ψ₁ → ℝ} {r₁ : ℝ → n_r₁ → ℝ}
    {p₂ : ℝ → n_p₂ → ℝ} {q₂ : ℝ → n_q₂ → ℝ} {ψ₂ : ℝ → n_ψ₂ → ℝ} {r₂ : ℝ → n_r₂ → ℝ}
    (h₁ : Ψ₁.IsTrajectory p₁ q₁ ψ₁ r₁) (h₂ : Ψ₂.IsTrajectory p₂ q₂ ψ₂ r₂) :
    (Ψ₁.directSum Ψ₂).IsTrajectory
      (fun t ↦ Sum.elim (p₁ t) (p₂ t))
      (fun t ↦ Sum.elim (q₁ t) (q₂ t))
      (fun t ↦ Sum.elim (ψ₁ t) (ψ₂ t))
      (fun t ↦ Sum.elim (r₁ t) (r₂ t)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rcases x with i | j <;> simp [h₁.1, h₂.1]
  · intro t ht x
    rcases x with i | j
    · simpa [fromBlocks_diag_mulVec] using h₁.2.1 t ht i
    · simpa [fromBlocks_diag_mulVec] using h₂.2.1 t ht j
  · intro t ht
    simp only [VirtualFilter.directSum_C, VirtualFilter.directSum_D₁,
      VirtualFilter.directSum_D₂, fromBlocks_diag_mulVec]
    rw [h₁.2.2 t ht, h₂.2.2 t ht]
    ext x
    rcases x with i | j <;> simp

/-- Frequency-domain Integral Quadratic Constraint defined by a Hermitian multiplier
$\Phi(j\omega)$ on Fourier-domain signals $(\hat{p}, \hat{q})$. -/
def HasFrequencyIQC {n_p n_q : Type*} [Fintype n_p] [Fintype n_q]
    (Φ : ℝ → Matrix (n_p ⊕ n_q) (n_p ⊕ n_q) ℂ)
    (Δ : (ℝ → n_p → ℝ) → (ℝ → n_q → ℝ)) : Prop :=
  ∀ (p : ℝ → n_p → ℝ) (pHat : ℝ → n_p → ℂ) (qHat : ℝ → n_q → ℂ),
    IsVecL2Signal p →
    IsVecL2Signal (Δ p) →
    0 ≤ ∫ ω : ℝ,
      Complex.re (dotProduct (star (Sum.elim (pHat ω) (qHat ω)))
        (Φ ω *ᵥ Sum.elim (pHat ω) (qHat ω)))

theorem hasFrequencyIQC_def {n_p n_q : Type*} [Fintype n_p] [Fintype n_q]
    (Φ : ℝ → Matrix (n_p ⊕ n_q) (n_p ⊕ n_q) ℂ)
    (Δ : (ℝ → n_p → ℝ) → (ℝ → n_q → ℝ)) :
    HasFrequencyIQC Φ Δ ↔
      ∀ (p : ℝ → n_p → ℝ) (pHat : ℝ → n_p → ℂ) (qHat : ℝ → n_q → ℂ),
        IsVecL2Signal p → IsVecL2Signal (Δ p) →
        0 ≤ ∫ ω : ℝ,
          Complex.re (dotProduct (star (Sum.elim (pHat ω) (qHat ω)))
            (Φ ω *ᵥ Sum.elim (pHat ω) (qHat ω))) := Iff.rfl

/-- Time-domain **Hard IQC**: for every trajectory `(ψ, r)` of `Ψ` driven by `(p, q)` and every
finite horizon `T ≥ 0`, $\int_0^T r(\tau)^T \mathcal{M} r(\tau)\,d\tau \ge 0$ (whenever the
quadratic form integrand is interval-integrable on `[0, T]`). -/
def HasHardIQC {n_ψ n_p n_q n_r : Type*}
    [Fintype n_ψ] [Fintype n_p] [Fintype n_q] [Fintype n_r]
    (Ψ : VirtualFilter n_ψ n_p n_q n_r) (M : Matrix n_r n_r ℝ)
    (p : ℝ → n_p → ℝ) (q : ℝ → n_q → ℝ) : Prop :=
  ∀ (ψ : ℝ → n_ψ → ℝ) (r : ℝ → n_r → ℝ) (T : ℝ),
    Ψ.IsTrajectory p q ψ r →
    0 ≤ T →
    IntervalIntegrable (fun τ ↦ dotProduct (r τ) (M *ᵥ r τ)) volume 0 T →
    0 ≤ ∫ τ in (0 : ℝ)..T, dotProduct (r τ) (M *ᵥ r τ)

theorem hasHardIQC_def {n_ψ n_p n_q n_r : Type*}
    [Fintype n_ψ] [Fintype n_p] [Fintype n_q] [Fintype n_r]
    (Ψ : VirtualFilter n_ψ n_p n_q n_r) (M : Matrix n_r n_r ℝ)
    (p : ℝ → n_p → ℝ) (q : ℝ → n_q → ℝ) :
    HasHardIQC Ψ M p q ↔
      ∀ (ψ : ℝ → n_ψ → ℝ) (r : ℝ → n_r → ℝ) (T : ℝ),
        Ψ.IsTrajectory p q ψ r →
        0 ≤ T →
        IntervalIntegrable (fun τ ↦ dotProduct (r τ) (M *ᵥ r τ)) volume 0 T →
        0 ≤ ∫ τ in (0 : ℝ)..T, dotProduct (r τ) (M *ᵥ r τ) := Iff.rfl

/-- **Combined Hard IQC Theorem**: if `(p₁, q₁)` satisfies hard IQC `(Ψ₁, M₁)` and
`(p₂, q₂)` satisfies hard IQC `(Ψ₂, M₂)`, then for any trajectories `(ψ₁, r₁)` and `(ψ₂, r₂)` and
any horizon `T ≥ 0`, the stacked residual `r = r₁ ⊕ r₂` satisfies
$\int_0^T r(\tau)^T \mathrm{diag}(M_1, M_2) r(\tau)\,d\tau \ge 0$. -/
theorem HasHardIQC.combined_integral_nonneg
    {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    [Fintype n_ψ₁] [Fintype n_p₁] [Fintype n_q₁] [Fintype n_r₁]
    [Fintype n_ψ₂] [Fintype n_p₂] [Fintype n_q₂] [Fintype n_r₂]
    {Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁} {M₁ : Matrix n_r₁ n_r₁ ℝ}
    {Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂} {M₂ : Matrix n_r₂ n_r₂ ℝ}
    {p₁ : ℝ → n_p₁ → ℝ} {q₁ : ℝ → n_q₁ → ℝ}
    {p₂ : ℝ → n_p₂ → ℝ} {q₂ : ℝ → n_q₂ → ℝ}
    (hIQC₁ : HasHardIQC Ψ₁ M₁ p₁ q₁) (hIQC₂ : HasHardIQC Ψ₂ M₂ p₂ q₂)
    {ψ₁ : ℝ → n_ψ₁ → ℝ} {r₁ : ℝ → n_r₁ → ℝ}
    {ψ₂ : ℝ → n_ψ₂ → ℝ} {r₂ : ℝ → n_r₂ → ℝ}
    (htraj₁ : Ψ₁.IsTrajectory p₁ q₁ ψ₁ r₁) (htraj₂ : Ψ₂.IsTrajectory p₂ q₂ ψ₂ r₂)
    {T : ℝ} (hT : 0 ≤ T)
    (hi₁ : IntervalIntegrable (fun τ ↦ dotProduct (r₁ τ) (M₁ *ᵥ r₁ τ)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun τ ↦ dotProduct (r₂ τ) (M₂ *ᵥ r₂ τ)) volume 0 T) :
    0 ≤ ∫ τ in (0 : ℝ)..T,
      dotProduct (Sum.elim (r₁ τ) (r₂ τ))
        (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ Sum.elim (r₁ τ) (r₂ τ)) := by
  have hsplit : (fun τ : ℝ ↦ dotProduct (Sum.elim (r₁ τ) (r₂ τ))
      (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ Sum.elim (r₁ τ) (r₂ τ))) =
      fun τ : ℝ ↦ dotProduct (r₁ τ) (M₁ *ᵥ r₁ τ) + dotProduct (r₂ τ) (M₂ *ᵥ r₂ τ) := by
    ext τ
    rw [fromBlocks_diag_mulVec, dotProduct_sumElim]
  rw [hsplit, intervalIntegral.integral_add hi₁ hi₂]
  exact add_nonneg (hIQC₁ ψ₁ r₁ T htraj₁ hT hi₁) (hIQC₂ ψ₂ r₂ T htraj₂ hT hi₂)

/-- Left projection of a trajectory `(ψ, r)` of `Ψ₁.directSum Ψ₂` is a trajectory of `Ψ₁`. -/
theorem VirtualFilter.IsTrajectory.inl
    {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    [Fintype n_ψ₁] [Fintype n_p₁] [Fintype n_q₁]
    [Fintype n_ψ₂] [Fintype n_p₂] [Fintype n_q₂]
    {Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁}
    {Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂}
    {p₁ : ℝ → n_p₁ → ℝ} {q₁ : ℝ → n_q₁ → ℝ}
    {p₂ : ℝ → n_p₂ → ℝ} {q₂ : ℝ → n_q₂ → ℝ}
    {ψ : ℝ → n_ψ₁ ⊕ n_ψ₂ → ℝ} {r : ℝ → n_r₁ ⊕ n_r₂ → ℝ}
    (htraj : (Ψ₁.directSum Ψ₂).IsTrajectory
      (fun t ↦ Sum.elim (p₁ t) (p₂ t))
      (fun t ↦ Sum.elim (q₁ t) (q₂ t)) ψ r) :
    Ψ₁.IsTrajectory p₁ q₁ (fun t i ↦ ψ t (Sum.inl i)) (fun t i ↦ r t (Sum.inl i)) := by
  have hdecomp : ∀ t, ψ t = Sum.elim (fun i ↦ ψ t (Sum.inl i)) (fun j ↦ ψ t (Sum.inr j)) :=
    fun t ↦ by ext x; rcases x with i | j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i
    exact congr_fun htraj.1 (Sum.inl i)
  · intro t ht i
    have hd := htraj.2.1 t ht (Sum.inl i)
    rw [hdecomp t, VirtualFilter.directSum_A, VirtualFilter.directSum_B₁,
      VirtualFilter.directSum_B₂, fromBlocks_diag_mulVec, fromBlocks_diag_mulVec,
      fromBlocks_diag_mulVec] at hd
    simpa using hd
  · intro t ht
    ext i
    have hr := congr_fun (htraj.2.2 t ht) (Sum.inl i)
    rw [hdecomp t, VirtualFilter.directSum_C, VirtualFilter.directSum_D₁,
      VirtualFilter.directSum_D₂, fromBlocks_diag_mulVec, fromBlocks_diag_mulVec,
      fromBlocks_diag_mulVec] at hr
    simpa using hr

/-- Right projection of a trajectory `(ψ, r)` of `Ψ₁.directSum Ψ₂` is a trajectory of `Ψ₂`. -/
theorem VirtualFilter.IsTrajectory.inr
    {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    [Fintype n_ψ₁] [Fintype n_p₁] [Fintype n_q₁]
    [Fintype n_ψ₂] [Fintype n_p₂] [Fintype n_q₂]
    {Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁}
    {Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂}
    {p₁ : ℝ → n_p₁ → ℝ} {q₁ : ℝ → n_q₁ → ℝ}
    {p₂ : ℝ → n_p₂ → ℝ} {q₂ : ℝ → n_q₂ → ℝ}
    {ψ : ℝ → n_ψ₁ ⊕ n_ψ₂ → ℝ} {r : ℝ → n_r₁ ⊕ n_r₂ → ℝ}
    (htraj : (Ψ₁.directSum Ψ₂).IsTrajectory
      (fun t ↦ Sum.elim (p₁ t) (p₂ t))
      (fun t ↦ Sum.elim (q₁ t) (q₂ t)) ψ r) :
    Ψ₂.IsTrajectory p₂ q₂ (fun t j ↦ ψ t (Sum.inr j)) (fun t j ↦ r t (Sum.inr j)) := by
  have hdecomp : ∀ t, ψ t = Sum.elim (fun i ↦ ψ t (Sum.inl i)) (fun j ↦ ψ t (Sum.inr j)) :=
    fun t ↦ by ext x; rcases x with i | j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · ext j
    exact congr_fun htraj.1 (Sum.inr j)
  · intro t ht j
    have hd := htraj.2.1 t ht (Sum.inr j)
    rw [hdecomp t, VirtualFilter.directSum_A, VirtualFilter.directSum_B₁,
      VirtualFilter.directSum_B₂, fromBlocks_diag_mulVec, fromBlocks_diag_mulVec,
      fromBlocks_diag_mulVec] at hd
    simpa using hd
  · intro t ht
    ext j
    have hr := congr_fun (htraj.2.2 t ht) (Sum.inr j)
    rw [hdecomp t, VirtualFilter.directSum_C, VirtualFilter.directSum_D₁,
      VirtualFilter.directSum_D₂, fromBlocks_diag_mulVec, fromBlocks_diag_mulVec,
      fromBlocks_diag_mulVec] at hr
    simpa using hr

/-- **Combined Hard IQC Trajectory Theorem**: if `(p₁, q₁)` satisfies hard IQC `(Ψ₁, M₁)` and
`(p₂, q₂)` satisfies hard IQC `(Ψ₂, M₂)`, then any trajectory `(ψ, r)` of the combined filter
`Ψ₁.directSum Ψ₂` with integrable block quadratic forms satisfies
$\int_0^T r(\tau)^T \mathrm{diag}(M_1, M_2) r(\tau)\,d\tau \ge 0$ for all `T ≥ 0`. -/
theorem HasHardIQC.directSum_integral_nonneg
    {n_ψ₁ n_p₁ n_q₁ n_r₁ n_ψ₂ n_p₂ n_q₂ n_r₂ : Type*}
    [Fintype n_ψ₁] [Fintype n_p₁] [Fintype n_q₁] [Fintype n_r₁]
    [Fintype n_ψ₂] [Fintype n_p₂] [Fintype n_q₂] [Fintype n_r₂]
    {Ψ₁ : VirtualFilter n_ψ₁ n_p₁ n_q₁ n_r₁} {M₁ : Matrix n_r₁ n_r₁ ℝ}
    {Ψ₂ : VirtualFilter n_ψ₂ n_p₂ n_q₂ n_r₂} {M₂ : Matrix n_r₂ n_r₂ ℝ}
    {p₁ : ℝ → n_p₁ → ℝ} {q₁ : ℝ → n_q₁ → ℝ}
    {p₂ : ℝ → n_p₂ → ℝ} {q₂ : ℝ → n_q₂ → ℝ}
    (hIQC₁ : HasHardIQC Ψ₁ M₁ p₁ q₁) (hIQC₂ : HasHardIQC Ψ₂ M₂ p₂ q₂)
    {ψ : ℝ → n_ψ₁ ⊕ n_ψ₂ → ℝ} {r : ℝ → n_r₁ ⊕ n_r₂ → ℝ}
    (htraj : (Ψ₁.directSum Ψ₂).IsTrajectory
      (fun t ↦ Sum.elim (p₁ t) (p₂ t)) (fun t ↦ Sum.elim (q₁ t) (q₂ t)) ψ r)
    {T : ℝ} (hT : 0 ≤ T)
    (hi₁ : IntervalIntegrable
      (fun τ ↦ dotProduct (fun i ↦ r τ (Sum.inl i)) (M₁ *ᵥ fun i ↦ r τ (Sum.inl i)))
      volume 0 T)
    (hi₂ : IntervalIntegrable
      (fun τ ↦ dotProduct (fun j ↦ r τ (Sum.inr j)) (M₂ *ᵥ fun j ↦ r τ (Sum.inr j)))
      volume 0 T) :
    0 ≤ ∫ τ in (0 : ℝ)..T, dotProduct (r τ) (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ r τ) := by
  have hr : ∀ τ, r τ = Sum.elim (fun i ↦ r τ (Sum.inl i)) (fun j ↦ r τ (Sum.inr j)) :=
    fun τ ↦ by ext x; rcases x with i | j <;> rfl
  have hint_eq : (∫ τ in (0 : ℝ)..T, dotProduct (r τ) (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ r τ)) =
      ∫ τ in (0 : ℝ)..T,
        dotProduct (Sum.elim (fun i ↦ r τ (Sum.inl i)) (fun j ↦ r τ (Sum.inr j)))
          (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ
            Sum.elim (fun i ↦ r τ (Sum.inl i)) (fun j ↦ r τ (Sum.inr j))) :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [← hr τ]
  rw [hint_eq]
  exact HasHardIQC.combined_integral_nonneg hIQC₁ hIQC₂ htraj.inl htraj.inr hT hi₁ hi₂

/-- Canonical static readout filter mapping `p : Unit → ℝ` and `q : Unit → ℝ` directly to
`r = [p, q]ᵀ : Unit ⊕ Unit → ℝ`. -/
def staticDirectFilter : VirtualFilter Empty Unit Unit (Unit ⊕ Unit) where
  A := 0
  B₁ := 0
  B₂ := 0
  C := 0
  D₁ := Matrix.of fun r _ ↦ match r with | Sum.inl _ => 0 | Sum.inr _ => 1
  D₂ := Matrix.of fun r _ ↦ match r with | Sum.inl _ => 1 | Sum.inr _ => 0

@[simp, grind =]
theorem staticDirectFilter_C : staticDirectFilter.C = 0 := by rfl

@[simp, grind =]
theorem staticDirectFilter_D₁_inl (u : Unit) :
    staticDirectFilter.D₁ (Sum.inl ()) u = 0 := by rfl

@[simp, grind =]
theorem staticDirectFilter_D₁_inr (u : Unit) :
    staticDirectFilter.D₁ (Sum.inr ()) u = 1 := by rfl

@[simp, grind =]
theorem staticDirectFilter_D₂_inl (u : Unit) :
    staticDirectFilter.D₂ (Sum.inl ()) u = 1 := by rfl

@[simp, grind =]
theorem staticDirectFilter_D₂_inr (u : Unit) :
    staticDirectFilter.D₂ (Sum.inr ()) u = 0 := by rfl

/-- Symmetric sector IQC multiplier $\mathcal{M}_{\mathrm{sec}}(\alpha, \beta)$ on `Unit ⊕ Unit`,
satisfying $[p, q] \mathcal{M}_{\mathrm{sec}} [p, q]^T = (q - \alpha p)(\beta p - q)$. -/
noncomputable def staticSectorMultiplier (α β : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => -(α * β)
    | Sum.inl _, Sum.inr _ => (α + β) / 2
    | Sum.inr _, Sum.inl _ => (α + β) / 2
    | Sum.inr _, Sum.inr _ => -1

theorem staticSectorMultiplier_isSymm (α β : ℝ) :
    (staticSectorMultiplier α β).IsSymm := by
  ext x y
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [staticSectorMultiplier]

/-- Quadratic form identity for `staticSectorMultiplier α β`:
$[p, q]\,\mathcal{M}_{\mathrm{sec}}(\alpha, \beta)\,[p, q]^T = (q - \alpha p)(\beta p - q)$. -/
theorem dotProduct_staticSectorMultiplier (α β p q : ℝ) :
    dotProduct (Sum.elim (fun _ : Unit ↦ p) (fun _ : Unit ↦ q))
      (staticSectorMultiplier α β *ᵥ Sum.elim (fun _ : Unit ↦ p) (fun _ : Unit ↦ q)) =
      (q - α * p) * (β * p - q) := by
  simp [dotProduct, Matrix.mulVec, staticSectorMultiplier]
  ring

/-- Any memoryless nonlinearity satisfying the sector condition
$\alpha p(t) \le q(t) \le \beta p(t)$ on $[0, \infty)$ satisfies the hard IQC
`(staticDirectFilter, staticSectorMultiplier α β)`. -/
theorem hasHardIQC_staticSector (α β : ℝ) (p q : ℝ → Unit → ℝ)
    (hsec : ∀ t : ℝ, 0 ≤ t → α * p t () ≤ q t () ∧ q t () ≤ β * p t ()) :
    HasHardIQC staticDirectFilter (staticSectorMultiplier α β) p q := by
  intro ψ r T htraj hT _
  refine intervalIntegral.integral_nonneg hT fun τ hτ ↦ ?_
  have hr : r τ = Sum.elim (fun _ : Unit ↦ p τ ()) (fun _ : Unit ↦ q τ ()) := by
    rw [htraj.2.2 τ hτ.1]
    ext x
    rcases x with u | u <;> cases u <;> simp [Matrix.mulVec, dotProduct]
  rw [hr, dotProduct_staticSectorMultiplier]
  exact mul_nonneg (sub_nonneg.mpr (hsec τ hτ.1).1) (sub_nonneg.mpr (hsec τ hτ.1).2)

/-- Symmetric norm-bound multiplier $\mathcal{M}_{\mathrm{norm}}(c) =
\begin{bmatrix} c^2 & 0 \\ 0 & -1 \end{bmatrix}$ on `Unit ⊕ Unit`. -/
def staticNormMultiplier (c : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => c ^ 2
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => -1

@[simp, grind =]
theorem staticNormMultiplier_inl_inl (c : ℝ) :
    staticNormMultiplier c (Sum.inl ()) (Sum.inl ()) = c ^ 2 := by rfl

@[simp, grind =]
theorem staticNormMultiplier_inl_inr (c : ℝ) :
    staticNormMultiplier c (Sum.inl ()) (Sum.inr ()) = 0 := by rfl

@[simp, grind =]
theorem staticNormMultiplier_inr_inl (c : ℝ) :
    staticNormMultiplier c (Sum.inr ()) (Sum.inl ()) = 0 := by rfl

@[simp, grind =]
theorem staticNormMultiplier_inr_inr (c : ℝ) :
    staticNormMultiplier c (Sum.inr ()) (Sum.inr ()) = -1 := by rfl

theorem staticNormMultiplier_isSymm (c : ℝ) : (staticNormMultiplier c).IsSymm := by
  ext x y
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [staticNormMultiplier]

/-- Quadratic form identity for `staticNormMultiplier c`:
$[p, q]\,\mathcal{M}_{\mathrm{norm}}(c)\,[p, q]^T = c^2 p^2 - q^2$. -/
theorem dotProduct_staticNormMultiplier (c p q : ℝ) :
    dotProduct (Sum.elim (fun _ : Unit ↦ p) (fun _ : Unit ↦ q))
      (staticNormMultiplier c *ᵥ Sum.elim (fun _ : Unit ↦ p) (fun _ : Unit ↦ q)) =
      c ^ 2 * p ^ 2 - q ^ 2 := by
  simp [dotProduct, Matrix.mulVec, staticNormMultiplier]
  ring

/-- Any nonlinearity satisfying `q t () ^ 2 ≤ c ^ 2 * p t () ^ 2` for `t ≥ 0` satisfies the
hard IQC `(staticDirectFilter, staticNormMultiplier c)`. -/
theorem hasHardIQC_staticNorm (c : ℝ) (p q : ℝ → Unit → ℝ)
    (hbd : ∀ t : ℝ, 0 ≤ t → q t () ^ 2 ≤ c ^ 2 * p t () ^ 2) :
    HasHardIQC staticDirectFilter (staticNormMultiplier c) p q := by
  intro ψ r T htraj hT _
  refine intervalIntegral.integral_nonneg hT fun τ hτ ↦ ?_
  have hr : r τ = Sum.elim (fun _ : Unit ↦ p τ ()) (fun _ : Unit ↦ q τ ()) := by
    rw [htraj.2.2 τ hτ.1]
    ext x
    rcases x with u | u <;> cases u <;> simp [Matrix.mulVec, dotProduct]
  rw [hr, dotProduct_staticNormMultiplier]
  exact sub_nonneg.mpr (hbd τ hτ.1)

end VirtualFilters

end PaperLib.Dynamics
