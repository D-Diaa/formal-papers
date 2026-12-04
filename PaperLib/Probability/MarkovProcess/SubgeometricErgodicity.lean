module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import PaperLib.Probability.MarkovChain.FosterDrift

/-!
# Subgeometric Polynomial $f$-Variation Ergodicity for Markov Kernels and Semigroups

Standard Lean axioms formalization of quantitative polynomial $f$-variation convergence for
discrete-time Markov kernels and continuous-time Markov semigroups satisfying a polynomial
subgeometric Foster–Lyapunov drift condition and small-set Doeblin minorization:

1. **Time-shifted concave coupling and two-point polynomial decay**
   (`PaperLib.Probability.efVariationDist_pow_le_of_subgeometric_drift`):
   using an explicit Doeblin-coupled Markov kernel on `S × S` and the concave time-shifted
   Lyapunov family $r \mapsto (r^{1 - \alpha} + \delta n)^{1 / (1 - \alpha)}$, proves
   $\bar{d}_{W^\eta}(\kappa^n(x, \cdot), \kappa^n(y, \cdot)) \le
   C (1 + W(x) + W(y)) (n + 1)^{-(1 - \eta) / (1 - \alpha)}$ for every $\eta \in [0, 1)$.
2. **Discrete-time stationary polynomial $f$-variation ergodicity**
   (`PaperLib.Probability.efVariationDist_pow_invariant_le_of_subgeometric_drift`):
   combining the Foster–Lyapunov invariant moment bound $\int W^\alpha \,\mathrm{d}\pi \le B_1/c_1$
   with tail truncation at $u = (n + 1)^{1 / (1 - \alpha)}$ yields
   $\bar{d}_{W^\eta}(\kappa^n(x, \cdot), \pi) \le C W(x) (n + 1)^{-(\alpha - \eta) / (1 - \alpha)}$
   for every $\eta \in [0, \alpha)$.
3. **Continuous-time Markov semigroup lifting**
   (`PaperLib.Probability.efVariationDist_semigroup_invariant_le_of_subgeometric_drift`):
   lifts discrete-time polynomial $f$-variation ergodicity along the unit-step skeleton `P 1`
   under short-time Lyapunov growth control on `[0, 1]` to all $t \ge 0$.

## Main results

* `PaperLib.Probability.isMarkovKernel_pow`
* `PaperLib.Probability.efVariationDist_pow_le_of_subgeometric_drift`
* `PaperLib.Probability.efVariationDist_pow_invariant_le_of_subgeometric_drift`
* `PaperLib.Probability.efVariationDist_semigroup_invariant_le_of_subgeometric_drift`

## References

* R. Douc, G. Fort, and A. Guillin, *Subgeometric rates of convergence of $f$-ergodic strong
  Markov processes*, Stochastic Process. Appl. 119 (2009), no. 3, 897–923, Theorems 3.2 and 3.4,
  DOI: `10.1016/j.spa.2008.03.007`.
* G. Fort and G. O. Roberts, *Subgeometric ergodicity of strong Markov processes*, Ann. Appl.
  Probab. 15 (2005), no. 2, 1565–1589, DOI: `10.1214/105051605000000115`.
* O. Butkovsky, *Subgeometric rates of convergence of Markov processes in the Wasserstein metric*,
  Ann. Appl. Probab. 24 (2014), no. 2, 526–552, Theorem 2.1, DOI: `10.1214/13-AAP922`.
* M. Hairer and J. C. Mattingly, *Yet Another Look at Harris' Ergodic Theorem for Markov Chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Birkhäuser, 2011,
  DOI: `10.1007/978-3-0348-0021-1_7`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.Probability

/-! ### 1. Time-Shifted Concave Power Functions and Elementary Inequalities -/

section ConcavePower

private def shiftedPower (q A r : ℝ) : ℝ := (r ^ q + A) ^ (1 / q)

private lemma shiftedPower_nonneg {q A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) :
    0 ≤ shiftedPower q A r :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hr q) hA) (1 / q)

private lemma shiftedPower_zero_add {q r : ℝ} (hq0 : 0 < q) (hr : 0 ≤ r) :
    shiftedPower q 0 r = r := by
  rw [shiftedPower, add_zero, ← Real.rpow_mul hr, mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma shiftedPower_mono_r {q A r₁ r₂ : ℝ} (hq0 : 0 < q) (hA : 0 ≤ A) (hr₁ : 0 ≤ r₁)
    (hle : r₁ ≤ r₂) : shiftedPower q A r₁ ≤ shiftedPower q A r₂ :=
  Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hr₁ q) hA)
    (add_le_add (Real.rpow_le_rpow hr₁ hle hq0.le) le_rfl) (div_nonneg zero_le_one hq0.le)

private lemma continuousOn_shiftedPower {q A : ℝ} (hq0 : 0 < q) :
    ContinuousOn (shiftedPower q A) (Ici 0) :=
  (((continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).add continuous_const).rpow_const
    fun _ ↦ Or.inr (div_nonneg zero_le_one hq0.le)).continuousOn

private lemma hasDerivAt_shiftedPower {q A r : ℝ} (hq0 : 0 < q) (hA : 0 ≤ A) (hr : 0 < r) :
    HasDerivAt (shiftedPower q A) ((r ^ q + A) ^ (1 / q - 1) * r ^ (q - 1)) r := by
  have hbase_pos : 0 < r ^ q + A := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hr q) hA
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ q + A) (q * r ^ (q - 1)) r := by
    simpa using (Real.hasDerivAt_rpow_const (p := q) (Or.inl hr.ne')).add_const A
  have h2 := Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl hbase_pos.ne')
  refine (h2.comp r h1).congr_deriv ?_
  field_simp [hq0.ne']

private lemma deriv_shiftedPower_eq {q A x : ℝ} (hq0 : 0 < q) (hA : 0 ≤ A) (hx : 0 < x) :
    deriv (shiftedPower q A) x = (1 + A * x ^ (-q)) ^ ((1 - q) / q) := by
  rw [(hasDerivAt_shiftedPower hq0 hA hx).deriv]
  have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hfac : x ^ q + A = x ^ q * (1 + A * x ^ (-q)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (x ^ q) A, mul_assoc,
      ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
  have hexp : 1 / q - 1 = (1 - q) / q := by field_simp [hq0.ne']
  rw [hfac, Real.mul_rpow hxq_pos.le (by positivity), hexp, ← Real.rpow_mul hx.le,
    mul_assoc, mul_comm ((1 + A * x ^ (-q)) ^ ((1 - q) / q)) (x ^ (q - 1)), ← mul_assoc,
    ← Real.rpow_add hx, show q * ((1 - q) / q) + (q - 1) = 0 by field_simp [hq0.ne']; ring,
    Real.rpow_zero, one_mul]

private lemma concaveOn_shiftedPower {q A : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 ≤ A) :
    ConcaveOn ℝ (Ici 0) (shiftedPower q A) := by
  refine concaveOn_of_deriv2_nonpos (convex_Ici 0) (continuousOn_shiftedPower hq0) ?_ ?_ ?_
  · rw [interior_Ici]
    exact fun r hr ↦ (hasDerivAt_shiftedPower hq0 hA hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    refine DifferentiableOn.congr (fun r (hr : 0 < r) ↦ ?_)
      fun r hr ↦ deriv_shiftedPower_eq hq0 hA hr
    have hpos : 0 < 1 + A * r ^ (-q) := by positivity
    have h1 : DifferentiableAt ℝ (fun x : ℝ ↦ 1 + A * x ^ (-q)) r :=
      (differentiableAt_const 1).add ((differentiableAt_const A).mul
        (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr.ne')).differentiableAt)
    exact ((Real.hasDerivAt_rpow_const (p := (1 - q) / q)
      (Or.inl hpos.ne')).differentiableAt.comp r h1).differentiableWithinAt
  · rw [interior_Ici]
    intro r (hr : 0 < r)
    have hloc : deriv (shiftedPower q A) =ᶠ[nhds r]
        fun x : ℝ ↦ (1 + A * x ^ (-q)) ^ ((1 - q) / q) :=
      Filter.mem_of_superset (Ioi_mem_nhds hr) fun x (hx : 0 < x) ↦
        deriv_shiftedPower_eq hq0 hA hx
    change deriv (deriv (shiftedPower q A)) r ≤ 0
    rw [hloc.deriv_eq]
    have hpos : 0 < 1 + A * r ^ (-q) := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + A * x ^ (-q)) (A * ((-q) * r ^ (-q - 1))) r := by
      simpa using ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr.ne')).const_mul A).const_add 1
    have h2 := Real.hasDerivAt_rpow_const (p := (1 - q) / q) (Or.inl hpos.ne')
    rw [show (fun x : ℝ ↦ (1 + A * x ^ (-q)) ^ ((1 - q) / q)) =
      (fun y : ℝ ↦ y ^ ((1 - q) / q)) ∘ (fun x : ℝ ↦ 1 + A * x ^ (-q)) from rfl,
      (h2.comp r h1).deriv]
    have h1mq : 0 < 1 - q := sub_pos.mpr hq1
    have hnonneg : 0 ≤ A * (q * r ^ (-q - 1)) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma concaveOn_rpow_of_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ q) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simpa [Real.rpow_zero] using concaveOn_const (1 : ℝ) (convex_Ici (0 : ℝ))
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
  · exact ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [Real.rpow_one, smul_eq_mul, le_rfl]⟩
  refine concaveOn_of_deriv2_nonpos (convex_Ici 0)
    (continuous_id.rpow_const fun _ ↦ Or.inr hq0).continuousOn ?_ ?_ ?_
  · rw [interior_Ici]
    exact fun r (hr : 0 < r) ↦
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl hr.ne')).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact DifferentiableOn.congr (fun r (hr : 0 < r) ↦ ((Real.hasDerivAt_rpow_const (p := q - 1)
      (Or.inl hr.ne')).differentiableAt.const_mul q).differentiableWithinAt)
      fun r (hr : 0 < r) ↦ (Real.hasDerivAt_rpow_const (p := q) (Or.inl hr.ne')).deriv
  · rw [interior_Ici]
    intro r (hr : 0 < r)
    have hloc : deriv (fun u : ℝ ↦ u ^ q) =ᶠ[nhds r] fun u : ℝ ↦ q * u ^ (q - 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds hr) fun u (hu : 0 < u) ↦
        (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).deriv
    change deriv (deriv (fun u : ℝ ↦ u ^ q)) r ≤ 0
    rw [hloc.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hr.ne')).const_mul q).deriv]
    have h1 : 0 ≤ q * r ^ (q - 1 - 1) := by positivity
    nlinarith

private lemma shiftedPower_le_linear {q A r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) :
    shiftedPower q A r ≤ (2 : ℝ) ^ (1 / q - 1) * (r + A ^ (1 / q)) := by
  have hmid := (convexOn_rpow ((one_le_div hq0).mpr hq1.le)).2 (Real.rpow_nonneg hr q) hA
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2) * r ^ q + (1 / 2) * A = (r ^ q + A) / 2 by ring,
    Real.div_rpow (add_nonneg (Real.rpow_nonneg hr q) hA) (by norm_num),
    ← Real.rpow_mul hr, mul_one_div_cancel hq0.ne', Real.rpow_one] at hmid
  have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / q))).mp hmid
  have h2pow : (2 : ℝ) ^ (1 / q - 1) = (1 / 2) * (2 : ℝ) ^ (1 / q) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  calc shiftedPower q A r ≤ ((1 / 2) * r + (1 / 2) * A ^ (1 / q)) * (2 : ℝ) ^ (1 / q) := hmul
    _ = (2 : ℝ) ^ (1 / q - 1) * (r + A ^ (1 / q)) := by rw [h2pow]; ring

private lemma mul_shiftedPower_le {q A c r : ℝ} (hq0 : 0 < q) (hA : 0 ≤ A)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r) :
    c * shiftedPower q A r ≤ shiftedPower q A (c * r) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · simpa using shiftedPower_nonneg hA le_rfl
  · have hcq : c ^ q ≤ 1 := Real.rpow_le_one hc0 hc1 hq0.le
    have hceq : c = (c ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul hc0, mul_one_div_cancel hq0.ne', Real.rpow_one]
    unfold shiftedPower
    conv_lhs => rw [hceq]
    rw [← Real.mul_rpow (Real.rpow_nonneg hc0 q) (add_nonneg (Real.rpow_nonneg hr q) hA),
      mul_add, ← Real.mul_rpow hc0 hr]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (div_nonneg zero_le_one hq0.le)

private lemma shiftedPower_step {α lam δ A r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hδ : δ = lam * (1 - α)) (hA : 0 ≤ A) (hr : 0 < r)
    (hsub : 0 < r - lam * r ^ α) :
    shiftedPower (1 - α) (A + δ) (r - lam * r ^ α) ≤ shiftedPower (1 - α) A r := by
  set q : ℝ := 1 - α
  have hq0 : 0 < q := sub_pos.mpr hα1
  set x : ℝ := r - lam * r ^ α
  have hlt : x < r := by dsimp only [x]; linarith [mul_pos hlam (Real.rpow_pos_of_pos hr α)]
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ u ^ q) hlt
    ((continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn)
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (hsub.trans hu.1).ne')).differentiableAt.differentiableWithinAt)
  have hξ_pos : 0 < ξ := hsub.trans hξ.1
  rw [(Real.hasDerivAt_rpow_const (p := q) (Or.inl hξ_pos.ne')).deriv,
    eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  have hder_ge : q * r ^ (q - 1) ≤ q * ξ ^ (q - 1) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by dsimp only [q]; linarith)) hq0.le
  have hdiff_ge : q * r ^ (q - 1) * (r - x) ≤ r ^ q - x ^ q :=
    hslope ▸ mul_le_mul_of_nonneg_right hder_ge (sub_pos.mpr hlt).le
  have hpow_cancel : r ^ (q - 1) * r ^ α = 1 := by
    rw [← Real.rpow_add hr, show q - 1 + α = 0 by dsimp only [q]; ring, Real.rpow_zero]
  have hprod : q * r ^ (q - 1) * (r - x) = δ := by
    rw [hδ, show r - x = lam * r ^ α by dsimp only [x]; ring]
    calc q * r ^ (q - 1) * (lam * r ^ α) = lam * q * (r ^ (q - 1) * r ^ α) := by ring
      _ = lam * q := by rw [hpow_cancel, mul_one]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg hsub.le q) (add_nonneg hA (hδ ▸ mul_nonneg hlam.le hq0.le)))
    (by linarith) (div_nonneg zero_le_one hq0.le)

private lemma rpow_mul_le_shiftedPower {α η A r : ℝ} (hα1 : α < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hA : 0 < A) (hr : 0 < r) :
    r ^ η * A ^ ((1 - η) / (1 - α)) ≤ shiftedPower (1 - α) A r := by
  have hq0 : 0 < 1 - α := sub_pos.mpr hα1
  have hrq : 0 < r ^ (1 - α) := Real.rpow_pos_of_pos hr (1 - α)
  have hsum : 0 < r ^ (1 - α) + A := add_pos hrq hA
  have h1 : r ^ η ≤ (r ^ (1 - α) + A) ^ (η / (1 - α)) := by
    rw [show r ^ η = (r ^ (1 - α)) ^ (η / (1 - α)) by
      rw [← Real.rpow_mul hr.le, mul_div_cancel₀ _ hq0.ne']]
    exact Real.rpow_le_rpow hrq.le (le_add_of_nonneg_right hA.le) (div_nonneg hη0 hq0.le)
  have h2 : A ^ ((1 - η) / (1 - α)) ≤ (r ^ (1 - α) + A) ^ ((1 - η) / (1 - α)) :=
    Real.rpow_le_rpow hA.le (le_add_of_nonneg_left hrq.le) (div_nonneg (by linarith) hq0.le)
  calc r ^ η * A ^ ((1 - η) / (1 - α))
      ≤ (r ^ (1 - α) + A) ^ (η / (1 - α)) * (r ^ (1 - α) + A) ^ ((1 - η) / (1 - α)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (r ^ (1 - α) + A) ^ (η / (1 - α) + (1 - η) / (1 - α)) := (Real.rpow_add hsum _ _).symm
    _ = shiftedPower (1 - α) A r := by unfold shiftedPower; congr 1; field_simp [hq0.ne']; ring

private lemma le_rpow_self_of_unit {t α : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα1 : α ≤ 1) :
    t ≤ t ^ α := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact Real.rpow_nonneg le_rfl α
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hα1

private lemma rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    rcases eq_or_lt_of_le hα0 with rfl | hαpos
    · norm_num
    · simp [Real.zero_rpow hαpos.ne']
  · have h1 := le_rpow_self_of_unit (div_nonneg ha hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hα1
    have h2 := le_rpow_self_of_unit (div_nonneg hb hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hα1
    have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos α)] at hsum
    exact hsum

end ConcavePower

/-! ### 2. Explicit Doeblin-Coupled Markov Kernel on `S × S` -/

section DoeblinCoupledKernel

variable {S : Type*} [MeasurableSpace S]

/-- Every iterated power `κ ^ n` of a Markov kernel `κ : Kernel S S` is a Markov kernel. -/
theorem isMarkovKernel_pow {κ : Kernel S S} [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def]; infer_instance
  | succ k ih => rw [pow_succ']; exact Kernel.IsMarkovKernel.comp κ (κ ^ k)

private def residualKernel (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {γ : ℝ} {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C γ ν) :
    Kernel S S where
  toFun x := by
    classical
    exact if x ∈ C then (ENNReal.ofReal (1 - γ))⁻¹ • (κ x - ENNReal.ofReal γ • ν) else κ x
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have := hmin.isProbabilityMeasure
    have : IsFiniteMeasure (ENNReal.ofReal γ • ν) :=
      ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
    have heq : (fun x : S ↦ (if x ∈ C then
          (ENNReal.ofReal (1 - γ))⁻¹ • (κ x - ENNReal.ofReal γ • ν) else κ x) A) =
        fun x : S ↦ if x ∈ C then
          (ENNReal.ofReal (1 - γ))⁻¹ * (κ x A - ENNReal.ofReal γ * ν A) else κ x A := by
      funext x; by_cases hx : x ∈ C
      · simp only [hx, ↓reduceIte, _root_.smul_apply, smul_eq_mul,
          Measure.sub_apply hA (hmin.smul_le hx)]
      · simp [hx]
    rw [heq]
    exact Measurable.ite hC
      (measurable_const.mul ((κ.measurable_coe hA).sub measurable_const)) (κ.measurable_coe hA)

private lemma residualKernel_mixture {κ : Kernel S S} {C : Set S}
    (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) {x : S} (hx : x ∈ C) :
    ENNReal.ofReal γ • ν + ENNReal.ofReal (1 - γ) • residualKernel κ hC hmin x = κ x := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal γ • ν) :=
    ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
  simp only [residualKernel, Kernel.coe_mk, hx, ↓reduceIte, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ1)).ne' ENNReal.ofReal_ne_top,
    one_smul]
  rw [add_comm, Measure.sub_add_cancel_of_le (hmin.smul_le hx)]

private lemma isMarkovKernel_residualKernel (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) :
    IsMarkovKernel (residualKernel κ hC hmin) := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal γ • ν) :=
    ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
  constructor; intro x; constructor
  by_cases hx : x ∈ C
  · simp only [residualKernel, Kernel.coe_mk, hx, ↓reduceIte, _root_.smul_apply, smul_eq_mul,
      Measure.sub_apply MeasurableSet.univ (hmin.smul_le hx), measure_univ, mul_one]
    rw [show (1 : ℝ≥0∞) - ENNReal.ofReal γ = ENNReal.ofReal (1 - γ) by
      rw [ENNReal.ofReal_sub 1 hmin.eps_nonneg, ENNReal.ofReal_one]]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ1)).ne'
      ENNReal.ofReal_ne_top
  · simp [residualKernel, hx]

private def diagMap (x : S) : S × S := (x, x)

private lemma measurable_diagMap : Measurable (diagMap (S := S)) :=
  measurable_id.prodMk measurable_id

private def doeblinCouplingKernel (κ : Kernel S S) [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {C : Set S} (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) :
    Kernel (S × S) (S × S) where
  toFun p := by
    classical
    let Rκ := residualKernel κ hC hmin
    exact if p.1 = p.2 then (κ p.1).map diagMap
      else if p.1 ∈ C ∧ p.2 ∈ C then
        ENNReal.ofReal γ • ν.map diagMap + ENNReal.ofReal (1 - γ) • (Rκ p.1).prod (Rκ p.2)
      else (κ p.1).prod (κ p.2)
  measurable' := by
    classical
    let Rκ := residualKernel κ hC hmin
    have : IsMarkovKernel Rκ := isMarkovKernel_residualKernel κ hC hγ1 hmin
    have hC2 : MeasurableSet {p : S × S | p.1 ∈ C ∧ p.2 ∈ C} :=
      (hC.preimage measurable_fst).inter (hC.preimage measurable_snd)
    have hdiag_meas : Measurable (fun p : S × S ↦ (κ p.1).map diagMap) :=
      (Measure.measurable_map _ measurable_diagMap).comp (κ.measurable.comp measurable_fst)
    have hprod_Rκ : Measurable (fun p : S × S ↦ (Rκ p.1).prod (Rκ p.2)) := by
      have hk :=
        ((Rκ.comap Prod.fst measurable_fst) ×ₖ (Rκ.comap Prod.snd measurable_snd)).measurable
      convert hk using 1; funext p; simp [Kernel.prod_apply, Kernel.comap_apply]
    have hprod_κ : Measurable (fun p : S × S ↦ (κ p.1).prod (κ p.2)) := by
      have hk :=
        ((κ.comap Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd)).measurable
      convert hk using 1; funext p; simp [Kernel.prod_apply, Kernel.comap_apply]
    have hmid_meas : Measurable (fun p : S × S ↦
        ENNReal.ofReal γ • ν.map diagMap + ENNReal.ofReal (1 - γ) • (Rκ p.1).prod (Rκ p.2)) :=
      Measure.measurable_of_measurable_coe _ fun A hA ↦ by
        simp only [add_apply, _root_.smul_apply, smul_eq_mul]
        exact measurable_const.add
          (measurable_const.mul ((Measure.measurable_coe hA).comp hprod_Rκ))
    exact Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      have heq : (fun p : S × S ↦ (if p.1 = p.2 then (κ p.1).map diagMap
            else if p.1 ∈ C ∧ p.2 ∈ C then
              ENNReal.ofReal γ • ν.map diagMap + ENNReal.ofReal (1 - γ) • (Rκ p.1).prod (Rκ p.2)
            else (κ p.1).prod (κ p.2)) A) =
          fun p : S × S ↦ if p ∈ {q : S × S | q.1 = q.2} then ((κ p.1).map diagMap) A
            else if p ∈ {q : S × S | q.1 ∈ C ∧ q.2 ∈ C} then
              (ENNReal.ofReal γ • ν.map diagMap +
                ENNReal.ofReal (1 - γ) • (Rκ p.1).prod (Rκ p.2)) A
            else ((κ p.1).prod (κ p.2)) A := by
        funext p; by_cases h1 : p.1 = p.2 <;> by_cases h2 : p.1 ∈ C ∧ p.2 ∈ C <;> simp [h1, h2]
      rw [heq]
      exact Measurable.ite hdiag ((Measure.measurable_coe hA).comp hdiag_meas)
        (Measurable.ite hC2 ((Measure.measurable_coe hA).comp hmid_meas)
          ((Measure.measurable_coe hA).comp hprod_κ))

private lemma isMarkovKernel_doeblinCouplingKernel (κ : Kernel S S) [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {C : Set S} (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) :
    IsMarkovKernel (doeblinCouplingKernel κ hdiag hC hγ1 hmin) := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsMarkovKernel (residualKernel κ hC hmin) :=
    isMarkovKernel_residualKernel κ hC hγ1 hmin
  constructor; intro p; constructor
  simp only [doeblinCouplingKernel, Kernel.coe_mk]
  split_ifs
  · rw [Measure.map_apply measurable_diagMap MeasurableSet.univ, preimage_univ, measure_univ]
  · simp only [add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_diagMap MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hmin.eps_nonneg (sub_nonneg.mpr hγ1.le), add_sub_cancel,
      ENNReal.ofReal_one]
  · exact measure_univ

private lemma doeblinCouplingKernel_map_fst (κ : Kernel S S) [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {C : Set S} (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) (p : S × S) :
    (doeblinCouplingKernel κ hdiag hC hγ1 hmin p).map Prod.fst = κ p.1 := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsMarkovKernel (residualKernel κ hC hmin) :=
    isMarkovKernel_residualKernel κ hC hγ1 hmin
  simp only [doeblinCouplingKernel, Kernel.coe_mk]
  split_ifs with h1 h2
  · rw [Measure.map_map measurable_fst measurable_diagMap]; exact Measure.map_id
  · ext A hA
    rw [Measure.map_apply measurable_fst hA, add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.map_apply measurable_diagMap (hA.preimage measurable_fst),
      show diagMap ⁻¹' (Prod.fst ⁻¹' A) = A from rfl,
      show Prod.fst ⁻¹' A = A ×ˢ univ by ext x; simp, Measure.prod_prod, measure_univ, mul_one,
      ← residualKernel_mixture hC hγ1 hmin h2.1, add_apply, _root_.smul_apply, _root_.smul_apply]
  · rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma doeblinCouplingKernel_map_snd (κ : Kernel S S) [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {C : Set S} (hC : MeasurableSet C) {γ : ℝ} (hγ1 : γ < 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C γ ν) (p : S × S) :
    (doeblinCouplingKernel κ hdiag hC hγ1 hmin p).map Prod.snd = κ p.2 := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsMarkovKernel (residualKernel κ hC hmin) :=
    isMarkovKernel_residualKernel κ hC hγ1 hmin
  simp only [doeblinCouplingKernel, Kernel.coe_mk]
  split_ifs with h1 h2
  · rw [Measure.map_map measurable_snd measurable_diagMap,
      show Prod.snd ∘ diagMap = id from rfl, Measure.map_id, h1]
  · ext A hA
    rw [Measure.map_apply measurable_snd hA, add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.map_apply measurable_diagMap (hA.preimage measurable_snd),
      show diagMap ⁻¹' (Prod.snd ⁻¹' A) = A from rfl,
      show Prod.snd ⁻¹' A = univ ×ˢ A by ext x; simp, Measure.prod_prod, measure_univ, one_mul,
      ← residualKernel_mixture hC hγ1 hmin h2.2, add_apply, _root_.smul_apply, _root_.smul_apply]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma coupling_pow_map_proj {κ : Kernel S S} {Q : Kernel (S × S) (S × S)}
    {proj : S × S → S} (hproj : Measurable proj) (h1 : ∀ p, (Q p).map proj = κ (proj p))
    (n : ℕ) (p : S × S) :
    ((Q ^ n) p).map proj = (κ ^ n) (proj p) := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.one_def, Kernel.id_apply, Kernel.id_apply]
    exact Measure.map_dirac' hproj p
  | succ n ih =>
    ext A hA
    rw [pow_succ, pow_succ, Measure.map_apply hproj hA]
    change (((Q ^ n) ∘ₖ Q) p) (proj ⁻¹' A) = (((κ ^ n) ∘ₖ κ) (proj p)) A
    rw [Kernel.comp_apply' _ _ _ (hA.preimage hproj), Kernel.comp_apply' _ _ _ hA]
    have hcongr : ∀ q : S × S, (Q ^ n) q (proj ⁻¹' A) = (κ ^ n) (proj q) A := fun q ↦ by
      rw [← Measure.map_apply hproj hA, ih q]
    simp_rw [hcongr]
    rw [← lintegral_map ((κ ^ n).measurable_coe hA) hproj, h1 p]

private lemma integral_sub_eq_jordan {μ₁ μ₂ : Measure S}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {g : S → ℝ}
    (hg1 : Integrable g μ₁) (hg2 : Integrable g μ₂) :
    ∫ x, g x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart -
      ∫ x, g x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart =
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ := by
  set σ := μ₁ ⊓ μ₂
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hμ₁_eq : σ + (μ₁ - σ) = μ₁ := add_comm σ _ ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σ + (μ₂ - σ) = μ₂ := add_comm σ _ ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hgσ : Integrable g σ := hg1.mono_measure inf_le_left
  have hgP : Integrable g (μ₁ - σ) := hg1.mono_measure Measure.sub_le
  have hgN : Integrable g (μ₂ - σ) := hg2.mono_measure Measure.sub_le
  have h1 : ∫ x, g x ∂μ₁ = ∫ x, g x ∂σ + ∫ x, g x ∂(μ₁ - σ) := by
    conv_lhs => rw [← hμ₁_eq]
    exact integral_add_measure hgσ hgP
  have h2 : ∫ x, g x ∂μ₂ = ∫ x, g x ∂σ + ∫ x, g x ∂(μ₂ - σ) := by
    conv_lhs => rw [← hμ₂_eq]
    exact integral_add_measure hgσ hgN
  rw [← sub_inf_eq_toJordanDecomposition_posPart, ← sub_inf_left_eq_toJordanDecomposition_negPart]
  change ∫ x, g x ∂(μ₁ - σ) - ∫ x, g x ∂(μ₂ - σ) = ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂
  linarith

private lemma efVariationDist_le_coupling_lintegral {μ₁ μ₂ : Measure S}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {μc : Measure (S × S)}
    (hfst : μc.map Prod.fst = μ₁) (hsnd : μc.map Prod.snd = μ₂)
    {f : S → ℝ} (hf1 : Integrable f μ₁) (hf2 : Integrable f μ₂) :
    MeasureTheory.efVariationDist f μ₁ μ₂ ≤
      ∫⁻ z, ENNReal.ofReal (({p : S × S | p.1 = p.2}ᶜ).indicator (fun q ↦ f q.1 + f q.2) z)
        ∂μc := by
  refine MeasureTheory.efVariationNorm_le fun g hg hgle _hint ↦ ?_
  have hg1 : Integrable g μ₁ := hf1.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  have hg2 : Integrable g μ₂ := hf2.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  have hg1c : Integrable (fun z : S × S ↦ g z.1) μc :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mp (hfst ▸ hg1)
  have hg2c : Integrable (fun z : S × S ↦ g z.2) μc :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mp (hsnd ▸ hg2)
  rw [integral_sub_eq_jordan hg1 hg2, ← hfst, ← hsnd,
    integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable, ← integral_sub hg1c hg2c]
  calc ENNReal.ofReal |∫ z, (g z.1 - g z.2) ∂μc|
      ≤ ENNReal.ofReal (∫ z, |g z.1 - g z.2| ∂μc) :=
        ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = ∫⁻ z, ENNReal.ofReal |g z.1 - g z.2| ∂μc :=
        ofReal_integral_eq_lintegral_ofReal (hg1c.sub hg2c).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    _ ≤ ∫⁻ z, ENNReal.ofReal (({p : S × S | p.1 = p.2}ᶜ).indicator (fun q ↦ f q.1 + f q.2) z)
          ∂μc := by
        refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
        by_cases hz : z.1 = z.2
        · simp [hz]
        · have hmem : z ∈ ({p : S × S | p.1 = p.2}ᶜ : Set (S × S)) := hz
          rw [indicator_of_mem hmem]
          exact (abs_sub _ _).trans (add_le_add (hgle z.1) (hgle z.2))

end DoeblinCoupledKernel

/-! ### 3. Discrete-Time Two-Point and Stationary Polynomial Ergodicity -/

section DiscreteSubgeometric

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_pow_of_subgeometric_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {W : S → ℝ} (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x)
    {α c₁ B₁ : ℝ} (hc₁ : 0 < c₁) (hB₁ : 0 ≤ B₁)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁)
    (n : ℕ) (x : S) :
    Integrable W ((κ ^ n) x) ∧ ∫ y, W y ∂((κ ^ n) x) ≤ W x + B₁ * (n : ℝ) := by
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ zero_le_one.trans (hW_ge1 z)
  have hstep1 : ∀ z, ∫ y, W y ∂(κ z) ≤ W z + B₁ := fun z ↦ by
    have hpow : 0 ≤ c₁ * (W z) ^ α := mul_nonneg hc₁.le (Real.rpow_nonneg (hW_nn z) α)
    linarith [(hdrift z).2]
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    refine ⟨⟨hW_meas.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [HasFiniteIntegral, lintegral_dirac' x hW_meas.eNorm]
      exact eNorm_lt_top
    · rw [integral_dirac' _ _ hW_meas.stronglyMeasurable]; simp
  | succ n ih =>
    have hκ : (κ ^ (n + 1)) x = ⇑κ ∘ₘ ((κ ^ n) x) := by
      rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ n) x
    have : IsProbabilityMeasure ((κ ^ n) x) := (isMarkovKernel_pow n).isProbabilityMeasure x
    obtain ⟨hWn_int, hWn_le⟩ := ih x
    have hlint : ∫⁻ z, ENNReal.ofReal (W z) ∂(⇑κ ∘ₘ ((κ ^ n) x)) ≤
        ENNReal.ofReal (W x + B₁ * ((n + 1 : ℕ) : ℝ)) := by
      rw [Measure.lintegral_bind κ.measurable.aemeasurable hW_meas.ennreal_ofReal.aemeasurable]
      have hcongr : ∀ y, ∫⁻ z, ENNReal.ofReal (W z) ∂(κ y) ≤ ENNReal.ofReal (W y + B₁) :=
        fun y ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hdrift y).1 (ae_of_all _ hW_nn)]
          exact ENNReal.ofReal_le_ofReal (hstep1 y)
      calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (W z) ∂(κ y) ∂((κ ^ n) x)
          ≤ ∫⁻ y, ENNReal.ofReal (W y + B₁) ∂((κ ^ n) x) := lintegral_mono hcongr
        _ = ENNReal.ofReal (∫ y, (W y + B₁) ∂((κ ^ n) x)) :=
            (ofReal_integral_eq_lintegral_ofReal (hWn_int.add (integrable_const B₁))
              (ae_of_all _ fun y ↦ add_nonneg (hW_nn y) hB₁)).symm
        _ ≤ ENNReal.ofReal (W x + B₁ * ((n + 1 : ℕ) : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add hWn_int (integrable_const B₁), integral_const, probReal_univ, one_smul]
            push_cast; linarith
    have hint : Integrable W (⇑κ ∘ₘ ((κ ^ n) x)) := by
      refine ⟨hW_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    rw [hκ]
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hW_nn)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (hW_nn x) (mul_nonneg hB₁ (Nat.cast_nonneg _)))).mp hlint

private lemma integrable_rpow_of_le_one {μ : Measure S} {W : S → ℝ}
    (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x) {η : ℝ} (hη1 : η ≤ 1)
    (hW_int : Integrable W μ) :
    Integrable (fun y ↦ (W y) ^ η) μ :=
  hW_int.mono' (hW_meas.pow_const η).aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hW_ge1 y)) η)]
    exact Real.rpow_le_self_of_one_le (hW_ge1 y) hη1)

private lemma integral_rpow_le_of_le_one {μ : Measure S} [IsProbabilityMeasure μ] {W : S → ℝ}
    (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hW_int : Integrable W μ) :
    ∫ y, (W y) ^ η ∂μ ≤ (∫ y, W y ∂μ) ^ η := by
  have hW_nn : ∀ y, 0 ≤ W y := fun y ↦ zero_le_one.trans (hW_ge1 y)
  have hconc := concaveOn_rpow_of_le_one hη0 hη1
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ η) (Ici (0 : ℝ)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hη0).continuousOn
  exact hconc.le_map_integral hcont isClosed_Ici (ae_of_all _ hW_nn) hW_int
    (integrable_rpow_of_le_one hW_meas hW_ge1 hη1 hW_int)

private lemma doeblinCoupling_shiftedPower_iter {κ : Kernel S S} [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {W : S → ℝ} (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x)
    {α c₁ B₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁) (hB₁ : 0 ≤ B₁)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁)
    {R γ' : ℝ} {ν : Measure S} (hR : 0 < R) (hR_drift : 4 * B₁ ≤ c₁ * R ^ α)
    (hγ'_pos : 0 < γ') (hγ'_lt1 : γ' < 1)
    (hC_meas : MeasurableSet {x : S | W x ≤ R})
    (hmin' : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} γ' ν) :
    let β : ℝ := min (γ' / (4 * (B₁ + 1))) 1
    let lam : ℝ := min (1 / 2)
      (min (γ' / (2 * (1 + 2 * β * R) ^ α)) (β * c₁ / 2 * (2 : ℝ) ^ (-α)))
    let δ : ℝ := lam * (1 - α)
    let Q := doeblinCouplingKernel κ hdiag hC_meas hγ'_lt1 hmin'
    ∀ (m : ℕ) (p : S × S),
      ∫⁻ z, ENNReal.ofReal (({q : S × S | q.1 = q.2}ᶜ).indicator
        (fun q ↦ shiftedPower (1 - α) (δ * (m : ℝ)) (1 + β * (W q.1 + W q.2))) z)
        ∂((Q ^ m) p) ≤
        ENNReal.ofReal (({q : S × S | q.1 = q.2}ᶜ).indicator
          (fun q ↦ 1 + β * (W q.1 + W q.2)) p) := by
  classical
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ zero_le_one.trans (hW_ge1 z)
  set Cset : Set S := {x | W x ≤ R}
  have := hmin'.isProbabilityMeasure
  set Rκ := residualKernel κ hC_meas hmin'
  have : IsMarkovKernel Rκ := isMarkovKernel_residualKernel κ hC_meas hγ'_lt1 hmin'
  set Q := doeblinCouplingKernel κ hdiag hC_meas hγ'_lt1 hmin'
  have : IsMarkovKernel Q := isMarkovKernel_doeblinCouplingKernel κ hdiag hC_meas hγ'_lt1 hmin'
  set β : ℝ := min (γ' / (4 * (B₁ + 1))) 1
  have hβ_pos : 0 < β := lt_min (div_pos hγ'_pos (by linarith)) zero_lt_one
  have hβ_le1 : β ≤ 1 := min_le_right _ _
  have h2βB : 2 * β * B₁ ≤ γ' / 2 := by
    have h1 : 4 * (B₁ + 1) * β ≤ γ' := (le_div_iff₀' (by linarith)).mp (min_le_left _ _)
    nlinarith
  set q : ℝ := 1 - α
  have hq0 : 0 < q := sub_pos.mpr hα1
  have hq1 : q < 1 := sub_lt_self 1 hα0
  set lam : ℝ := min (1 / 2)
    (min (γ' / (2 * (1 + 2 * β * R) ^ α)) (β * c₁ / 2 * (2 : ℝ) ^ (-α)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (lt_min
    (div_pos hγ'_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) α))) (by positivity))
  have hlam_half : lam ≤ 1 / 2 := min_le_left _ _
  set δ : ℝ := lam * q
  have hδ_pos : 0 < δ := mul_pos hlam_pos hq0
  let fLin : S × S → ℝ := fun z ↦ 1 + β * (W z.1 + W z.2)
  have hfLin_meas : Measurable fLin :=
    measurable_const.add (measurable_const.mul
      ((hW_meas.comp measurable_fst).add (hW_meas.comp measurable_snd)))
  have hfLin_ge1 : ∀ z, 1 ≤ fLin z := fun z ↦ by
    dsimp only [fLin]; linarith [mul_nonneg hβ_pos.le (add_nonneg (hW_nn z.1) (hW_nn z.2))]
  have hfLin_pos : ∀ z, 0 < fLin z := fun z ↦ zero_lt_one.trans_le (hfLin_ge1 z)
  let G : ℝ → S × S → ℝ := fun A z ↦ if z.1 = z.2 then 0 else shiftedPower q A (fLin z)
  have hG_meas : ∀ A, Measurable (G A) := fun A ↦
    Measurable.ite hdiag measurable_const
      (((hfLin_meas.pow_const q).add measurable_const).pow_const (1 / q))
  have hRκ_int : ∀ x ∈ Cset, Integrable W (Rκ x) ∧
      (1 - γ') * ∫ y, W y ∂(Rκ x) ≤ ∫ y, W y ∂(κ x) := fun x hx ↦ by
    have hle_m : ENNReal.ofReal (1 - γ') • Rκ x ≤ κ x := by
      rw [← residualKernel_mixture hC_meas hγ'_lt1 hmin' hx]
      exact Measure.le_add_left le_rfl
    have h1mγ : 0 < 1 - γ' := sub_pos.mpr hγ'_lt1
    have hRκ_i : Integrable W (Rκ x) := by
      refine ⟨hW_meas.aestronglyMeasurable, ?_⟩
      have hfin := ((hdrift x).1.mono_measure hle_m).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn), lintegral_smul_measure,
        smul_eq_mul] at hfin
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn)]
      rcases ENNReal.mul_lt_top_iff.mp hfin with ⟨_, h⟩ | h | h
      · exact h
      · exact absurd h (ENNReal.ofReal_pos.mpr h1mγ).ne'
      · rw [h]; exact ENNReal.zero_lt_top
    refine ⟨hRκ_i, ?_⟩
    have h1 : ∫⁻ y, ENNReal.ofReal (W y) ∂(ENNReal.ofReal (1 - γ') • Rκ x) ≤
        ∫⁻ y, ENNReal.ofReal (W y) ∂(κ x) := lintegral_mono' hle_m le_rfl
    rw [lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hRκ_i (ae_of_all _ hW_nn),
      ← ofReal_integral_eq_lintegral_ofReal (hdrift x).1 (ae_of_all _ hW_nn),
      ← ENNReal.ofReal_mul h1mγ.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hW_nn)).mp h1
  have hjensen_prod : ∀ {A : ℝ} (hA : 0 ≤ A) {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂], Integrable W μ₁ → Integrable W μ₂ →
      ∫⁻ z, ENNReal.ofReal (G A z) ∂(μ₁.prod μ₂) ≤
        ENNReal.ofReal (shiftedPower q A (1 + β * (∫ y, W y ∂μ₁ + ∫ y, W y ∂μ₂))) := by
    intro A hA μ₁ μ₂ _ _ hW1 hW2
    have hW1p : Integrable (fun z : S × S ↦ W z.1) (μ₁.prod μ₂) := hW1.comp_fst μ₂
    have hW2p : Integrable (fun z : S × S ↦ W z.2) (μ₁.prod μ₂) := hW2.comp_snd μ₁
    have hsum_int : Integrable (fun z : S × S ↦ β * (W z.1 + W z.2)) (μ₁.prod μ₂) :=
      (hW1p.add hW2p).const_mul β
    have hfLin_int : Integrable fLin (μ₁.prod μ₂) := (integrable_const 1).add hsum_int
    have hsp_int : Integrable (fun z ↦ shiftedPower q A (fLin z)) (μ₁.prod μ₂) := by
      refine (((hfLin_int.add (integrable_const (A ^ (1 / q)))).const_mul
        ((2 : ℝ) ^ (1 / q - 1)))).mono'
        (((hfLin_meas.pow_const q).add measurable_const).pow_const (1 / q)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (shiftedPower_nonneg hA (hfLin_pos z).le)]
      exact shiftedPower_le_linear hq0 hq1 hA (hfLin_pos z).le
    have hint_1 : ∫ z : S × S, W z.1 ∂(μ₁.prod μ₂) = ∫ y, W y ∂μ₁ := by
      rw [integral_prod _ hW1p]; simp [integral_const, probReal_univ]
    have hint_2 : ∫ z : S × S, W z.2 ∂(μ₁.prod μ₂) = ∫ y, W y ∂μ₂ := by
      rw [integral_prod_symm _ hW2p]; simp [integral_const, probReal_univ]
    have hint_fLin : ∫ z, fLin z ∂(μ₁.prod μ₂) = 1 + β * (∫ y, W y ∂μ₁ + ∫ y, W y ∂μ₂) := by
      dsimp only [fLin]
      rw [integral_add (integrable_const 1) hsum_int, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_add hW1p hW2p, hint_1, hint_2]
    have hjen := (concaveOn_shiftedPower hq0 hq1 hA).le_map_integral
      (continuousOn_shiftedPower hq0) isClosed_Ici (ae_of_all _ fun z ↦ (hfLin_pos z).le)
      hfLin_int hsp_int
    rw [hint_fLin] at hjen
    calc ∫⁻ z, ENNReal.ofReal (G A z) ∂(μ₁.prod μ₂)
        ≤ ∫⁻ z, ENNReal.ofReal (shiftedPower q A (fLin z)) ∂(μ₁.prod μ₂) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (by
            by_cases hz : z.1 = z.2
            · simp only [G, hz, ↓reduceIte]
              exact shiftedPower_nonneg hA (hfLin_pos z).le
            · simp only [G, hz, ↓reduceIte, le_rfl])
      _ = ENNReal.ofReal (∫ z, shiftedPower q A (fLin z) ∂(μ₁.prod μ₂)) :=
          (ofReal_integral_eq_lintegral_ofReal hsp_int
            (ae_of_all _ fun z ↦ shiftedPower_nonneg hA (hfLin_pos z).le)).symm
      _ ≤ ENNReal.ofReal (shiftedPower q A (1 + β * (∫ y, W y ∂μ₁ + ∫ y, W y ∂μ₂))) :=
          ENNReal.ofReal_le_ofReal hjen
  have hone_step : ∀ (A : ℝ), 0 ≤ A → ∀ p : S × S,
      ∫⁻ z, ENNReal.ofReal (G (A + δ) z) ∂(Q p) ≤ ENNReal.ofReal (G A p) := by
    intro A hA p
    have hAδ : 0 ≤ A + δ := add_nonneg hA hδ_pos.le
    by_cases hdiag_p : p.1 = p.2
    · have hQ_eq : Q p = (κ p.1).map diagMap := by simp [Q, doeblinCouplingKernel, hdiag_p]
      rw [hQ_eq, lintegral_map (hG_meas (A + δ)).ennreal_ofReal measurable_diagMap]
      simp [diagMap, G]
    · have hGA_eq : G A p = shiftedPower q A (fLin p) := by simp [G, hdiag_p]
      have hsub_pos : 0 < fLin p - lam * (fLin p) ^ α := by
        have hpow_le : (fLin p) ^ α ≤ fLin p := Real.rpow_le_self_of_one_le (hfLin_ge1 p) hα1.le
        nlinarith [hfLin_ge1 p]
      have hstep_sp := shiftedPower_step hα0 hα1 hlam_pos rfl hA (hfLin_pos p) hsub_pos
      by_cases hC_p : p.1 ∈ Cset ∧ p.2 ∈ Cset
      · have hQ_eq : Q p = ENNReal.ofReal γ' • ν.map diagMap +
            ENNReal.ofReal (1 - γ') • (Rκ p.1).prod (Rκ p.2) := by
          simp [Q, doeblinCouplingKernel, hdiag_p, hC_p, Rκ]
        rw [hQ_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          smul_eq_mul, smul_eq_mul,
          lintegral_map (hG_meas (A + δ)).ennreal_ofReal measurable_diagMap]
        have h0 : ∀ x, ENNReal.ofReal (G (A + δ) (diagMap x)) = 0 := fun x ↦ by simp [diagMap, G]
        simp only [h0, lintegral_const, zero_mul, mul_zero, zero_add]
        obtain ⟨hR1_int, hR1_le⟩ := hRκ_int p.1 hC_p.1
        obtain ⟨hR2_int, hR2_le⟩ := hRκ_int p.2 hC_p.2
        have h1mγ_pos : 0 < 1 - γ' := sub_pos.mpr hγ'_lt1
        have hmul_le : (1 - γ') * (1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2))) ≤
            fLin p - lam * (fLin p) ^ α := by
          have hdrift_sum : ∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2) ≤ W p.1 + W p.2 + 2 * B₁ := by
            have hp1 : 0 ≤ c₁ * (W p.1) ^ α :=
              mul_nonneg hc₁.le (Real.rpow_nonneg (hW_nn p.1) α)
            have hp2 : 0 ≤ c₁ * (W p.2) ^ α :=
              mul_nonneg hc₁.le (Real.rpow_nonneg (hW_nn p.2) α)
            linarith [(hdrift p.1).2, (hdrift p.2).2]
          have hρ_le_R : fLin p ≤ 1 + 2 * β * R := by
            dsimp only [fLin]; have h1 : W p.1 ≤ R := hC_p.1; have h2 : W p.2 ≤ R := hC_p.2
            nlinarith
          have hlam_bound : lam * (fLin p) ^ α ≤ γ' / 2 := by
            have h1 : lam ≤ γ' / (2 * (1 + 2 * β * R) ^ α) :=
              (min_le_right _ _).trans (min_le_left _ _)
            have hpow : (fLin p) ^ α ≤ (1 + 2 * β * R) ^ α :=
              Real.rpow_le_rpow (hfLin_pos p).le hρ_le_R hα0.le
            calc lam * (fLin p) ^ α
                ≤ (γ' / (2 * (1 + 2 * β * R) ^ α)) * (1 + 2 * β * R) ^ α :=
                  mul_le_mul h1 hpow (Real.rpow_nonneg (hfLin_pos p).le α) (by positivity)
              _ = γ' / 2 := by
                  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < 1 + 2 * β * R) α)]
          have hstep_lin : (1 - γ') * (1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2))) =
              (1 - γ') + β * ((1 - γ') * ∫ y, W y ∂(Rκ p.1) + (1 - γ') * ∫ y, W y ∂(Rκ p.2)) := by
            ring
          have hβ_sum : β * ((1 - γ') * ∫ y, W y ∂(Rκ p.1) + (1 - γ') * ∫ y, W y ∂(Rκ p.2)) ≤
              β * (W p.1 + W p.2 + 2 * B₁) :=
            mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
          have hβ_exp : β * (W p.1 + W p.2 + 2 * B₁) = β * (W p.1 + W p.2) + 2 * β * B₁ := by ring
          have hfLin_def : fLin p = 1 + β * (W p.1 + W p.2) := rfl
          linarith
        have hmean_nn : 0 ≤ 1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2)) :=
          add_nonneg zero_le_one (mul_nonneg hβ_pos.le
            (add_nonneg (integral_nonneg hW_nn) (integral_nonneg hW_nn)))
        calc ENNReal.ofReal (1 - γ') *
                ∫⁻ z, ENNReal.ofReal (G (A + δ) z) ∂((Rκ p.1).prod (Rκ p.2))
            ≤ ENNReal.ofReal (1 - γ') * ENNReal.ofReal (shiftedPower q (A + δ)
                (1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2)))) :=
              mul_le_mul_right (hjensen_prod hAδ hR1_int hR2_int) _
          _ = ENNReal.ofReal ((1 - γ') * shiftedPower q (A + δ)
                (1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2)))) :=
              (ENNReal.ofReal_mul h1mγ_pos.le).symm
          _ ≤ ENNReal.ofReal (shiftedPower q (A + δ)
                ((1 - γ') * (1 + β * (∫ y, W y ∂(Rκ p.1) + ∫ y, W y ∂(Rκ p.2))))) :=
              ENNReal.ofReal_le_ofReal
                (mul_shiftedPower_le hq0 hAδ h1mγ_pos.le (by linarith) hmean_nn)
          _ ≤ ENNReal.ofReal (shiftedPower q (A + δ) (fLin p - lam * (fLin p) ^ α)) :=
              ENNReal.ofReal_le_ofReal
                (shiftedPower_mono_r hq0 hAδ (mul_nonneg h1mγ_pos.le hmean_nn) hmul_le)
          _ ≤ ENNReal.ofReal (G A p) := by rw [hGA_eq]; exact ENNReal.ofReal_le_ofReal hstep_sp
      · have hQ_eq : Q p = (κ p.1).prod (κ p.2) := by
          simp [Q, doeblinCouplingKernel, hdiag_p, hC_p]
        rw [hQ_eq]
        have hout : R < W p.1 ∨ R < W p.2 := by
          change ¬(W p.1 ≤ R ∧ W p.2 ≤ R) at hC_p; simpa only [not_and_or, not_le] using hC_p
        have hR_le_sum : R ^ α ≤ (W p.1) ^ α + (W p.2) ^ α := by
          rcases hout with h1 | h2
          · exact (Real.rpow_le_rpow hR.le h1.le hα0.le).trans
              (le_add_of_nonneg_right (Real.rpow_nonneg (hW_nn p.2) α))
          · exact (Real.rpow_le_rpow hR.le h2.le hα0.le).trans
              (le_add_of_nonneg_left (Real.rpow_nonneg (hW_nn p.1) α))
        have h2B_le : 2 * B₁ ≤ (c₁ / 2) * ((W p.1) ^ α + (W p.2) ^ α) := by
          have := mul_le_mul_of_nonneg_left hR_le_sum hc₁.le; linarith
        have hsum_drift : ∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2) ≤
            W p.1 + W p.2 - (c₁ / 2) * ((W p.1) ^ α + (W p.2) ^ α) := by
          linarith [(hdrift p.1).2, (hdrift p.2).2]
        have hρ_le_2W : fLin p / 2 ≤ W p.1 + W p.2 := by
          dsimp only [fLin]; have : 2 ≤ W p.1 + W p.2 := by linarith [hW_ge1 p.1, hW_ge1 p.2]
          nlinarith
        have hpow_ge : (2 : ℝ) ^ (-α) * (fLin p) ^ α ≤ (W p.1) ^ α + (W p.2) ^ α := by
          have h1 : (fLin p / 2) ^ α = (2 : ℝ) ^ (-α) * (fLin p) ^ α := by
            rw [Real.div_rpow (hfLin_pos p).le zero_le_two, Real.rpow_neg zero_le_two,
              div_eq_inv_mul]
          rw [← h1]
          exact (Real.rpow_le_rpow (div_nonneg (hfLin_pos p).le zero_le_two) hρ_le_2W hα0.le).trans
            (rpow_add_le_add_rpow (hW_nn p.1) (hW_nn p.2) hα0.le hα1.le)
        have hmean_le : 1 + β * (∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2)) ≤
            fLin p - lam * (fLin p) ^ α := by
          have hlam_out : lam ≤ β * c₁ / 2 * (2 : ℝ) ^ (-α) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h1 : lam * (fLin p) ^ α ≤ (β * c₁ / 2) * ((2 : ℝ) ^ (-α) * (fLin p) ^ α) := by
            have := mul_le_mul_of_nonneg_right hlam_out (Real.rpow_nonneg (hfLin_pos p).le α)
            linarith
          have h2 : (β * c₁ / 2) * ((2 : ℝ) ^ (-α) * (fLin p) ^ α) ≤
              (β * c₁ / 2) * ((W p.1) ^ α + (W p.2) ^ α) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          have h3 : β * (∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2)) ≤
              β * (W p.1 + W p.2) - (β * c₁ / 2) * ((W p.1) ^ α + (W p.2) ^ α) := by
            have := mul_le_mul_of_nonneg_left hsum_drift hβ_pos.le; linarith
          have hfLin_def : fLin p = 1 + β * (W p.1 + W p.2) := rfl
          linarith
        have hmean_nn : 0 ≤ 1 + β * (∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2)) :=
          add_nonneg zero_le_one (mul_nonneg hβ_pos.le
            (add_nonneg (integral_nonneg hW_nn) (integral_nonneg hW_nn)))
        calc ∫⁻ z, ENNReal.ofReal (G (A + δ) z) ∂((κ p.1).prod (κ p.2))
            ≤ ENNReal.ofReal (shiftedPower q (A + δ)
                (1 + β * (∫ y, W y ∂(κ p.1) + ∫ y, W y ∂(κ p.2)))) :=
              hjensen_prod hAδ (hdrift p.1).1 (hdrift p.2).1
          _ ≤ ENNReal.ofReal (shiftedPower q (A + δ) (fLin p - lam * (fLin p) ^ α)) :=
              ENNReal.ofReal_le_ofReal (shiftedPower_mono_r hq0 hAδ hmean_nn hmean_le)
          _ ≤ ENNReal.ofReal (G A p) := by rw [hGA_eq]; exact ENNReal.ofReal_le_ofReal hstep_sp
  have hind : ∀ (m k : ℕ) (p : S × S),
      ∫⁻ z, ENNReal.ofReal (G (δ * ((k + m : ℕ) : ℝ)) z) ∂((Q ^ m) p) ≤
        ENNReal.ofReal (G (δ * (k : ℝ)) p) := by
    intro m; induction m with
    | zero =>
      intro k p; rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        lintegral_dirac' p (hG_meas _).ennreal_ofReal, add_zero]
    | succ m ih =>
      intro k p; rw [pow_succ']
      change ∫⁻ z, ENNReal.ofReal (G (δ * ((k + (m + 1) : ℕ) : ℝ)) z) ∂((Q ∘ₖ (Q ^ m)) p) ≤ _
      rw [Kernel.lintegral_comp Q (Q ^ m) p (hG_meas _).ennreal_ofReal]
      refine (lintegral_mono fun u ↦ ?_).trans (ih k p)
      rw [show δ * ((k + (m + 1) : ℕ) : ℝ) = δ * ((k + m : ℕ) : ℝ) + δ by push_cast; ring]
      exact hone_step (δ * ((k + m : ℕ) : ℝ)) (mul_nonneg hδ_pos.le (Nat.cast_nonneg _)) u
  dsimp only; intro m p
  have h := hind m 0 p; simp only [zero_add, Nat.cast_zero, mul_zero] at h
  have hL : (fun z : S × S ↦ ENNReal.ofReal (({q : S × S | q.1 = q.2}ᶜ).indicator
      (fun q ↦ shiftedPower (1 - α) (δ * (m : ℝ)) (1 + β * (W q.1 + W q.2))) z)) =
      fun z ↦ ENNReal.ofReal (G (δ * (m : ℝ)) z) := by
    funext z; by_cases hz : z.1 = z.2 <;> simp [G, fLin, q, hz, indicator_of_mem]
  rw [hL]; refine h.trans_eq ?_
  by_cases hp : p.1 = p.2
  · simp [G, hp]
  · simp [G, hp, fLin, shiftedPower_zero_add hq0 (hfLin_pos p).le]

/-- **Discrete-Time Two-Point Subgeometric Coupling Decay**: under polynomial Foster–Lyapunov
drift `∫ W ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁` (`0 < α < 1`, `c₁ > 0`, `B₁ ≥ 0`) and small-set
Doeblin minorization on `{x | W x ≤ R}` (`0 < R`, `4 * B₁ ≤ c₁ * R ^ α`, `0 < γ`), for every
`η ∈ [0, 1)` there exists `C > 0` such that
`efVariationDist (fun z ↦ (W z) ^ η) ((κ ^ n) x) ((κ ^ n) y) ≤
  ENNReal.ofReal (C * (1 + W x + W y) * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α)))`. -/
theorem efVariationDist_pow_le_of_subgeometric_drift {κ : Kernel S S} [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {W : S → ℝ} (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x)
    {α c₁ B₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁) (hB₁ : 0 ≤ B₁)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁)
    {R γ : ℝ} {ν : Measure S} (hR : 0 < R) (hR_drift : 4 * B₁ ≤ c₁ * R ^ α) (hγ : 0 < γ)
    (hmin : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} γ ν)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ C > 0, ∀ (x y : S) (n : ℕ),
      let _ : IsProbabilityMeasure ((κ ^ n) x) := (isMarkovKernel_pow n).isProbabilityMeasure x
      let _ : IsProbabilityMeasure ((κ ^ n) y) := (isMarkovKernel_pow n).isProbabilityMeasure y
      MeasureTheory.efVariationDist (fun z ↦ (W z) ^ η) ((κ ^ n) x) ((κ ^ n) y) ≤
        ENNReal.ofReal (C * (1 + W x + W y) * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α))) := by
  classical
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ zero_le_one.trans (hW_ge1 z)
  have hC_meas : MeasurableSet {x : S | W x ≤ R} := measurableSet_le hW_meas measurable_const
  set γ' : ℝ := min γ (1 / 2)
  have hγ'_pos : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'_lt1 : γ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hmin' : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} γ' ν :=
    hmin.mono_eps hγ'_pos.le (min_le_left _ _)
  set Q := doeblinCouplingKernel κ hdiag hC_meas hγ'_lt1 hmin'
  have : IsMarkovKernel Q := isMarkovKernel_doeblinCouplingKernel κ hdiag hC_meas hγ'_lt1 hmin'
  set β : ℝ := min (γ' / (4 * (B₁ + 1))) 1
  have hβ_pos : 0 < β := lt_min (div_pos hγ'_pos (by linarith)) zero_lt_one
  have hβ_le1 : β ≤ 1 := min_le_right _ _
  set q : ℝ := 1 - α
  have hq0 : 0 < q := sub_pos.mpr hα1
  set lam : ℝ := min (1 / 2)
    (min (γ' / (2 * (1 + 2 * β * R) ^ α)) (β * c₁ / 2 * (2 : ℝ) ^ (-α)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (lt_min
    (div_pos hγ'_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) α))) (by positivity))
  set δ : ℝ := lam * q
  have hδ_pos : 0 < δ := mul_pos hlam_pos hq0
  have hiter := doeblinCoupling_shiftedPower_iter hdiag hW_meas hW_ge1 hα0 hα1 hc₁ hB₁ hdrift
    hR hR_drift hγ'_pos hγ'_lt1 hC_meas hmin'
  set C : ℝ := max 1 (2 * β ^ (-η) * (2 / δ) ^ ((1 - η) / q))
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun x y n ↦ ?_⟩
  have hPn_x : IsProbabilityMeasure ((κ ^ n) x) := (isMarkovKernel_pow n).isProbabilityMeasure x
  have hPn_y : IsProbabilityMeasure ((κ ^ n) y) := (isMarkovKernel_pow n).isProbabilityMeasure y
  rcases n with _ | m
  · have hx0 : (κ ^ 0) x = Measure.dirac x := by rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have hy0 : (κ ^ 0) y = Measure.dirac y := by rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    calc MeasureTheory.efVariationDist (fun z ↦ (W z) ^ η) ((κ ^ 0) x) ((κ ^ 0) y)
        ≤ (∫⁻ z, ENNReal.ofReal ((W z) ^ η) ∂((κ ^ 0) x)) +
            ∫⁻ z, ENNReal.ofReal ((W z) ^ η) ∂((κ ^ 0) y) :=
          MeasureTheory.efVariationDist_le_add_lintegral _ _ _
      _ = ENNReal.ofReal ((W x) ^ η + (W y) ^ η) := by
          rw [hx0, hy0, lintegral_dirac' x (hW_meas.pow_const η).ennreal_ofReal,
            lintegral_dirac' y (hW_meas.pow_const η).ennreal_ofReal,
            ENNReal.ofReal_add (Real.rpow_nonneg (hW_nn x) η) (Real.rpow_nonneg (hW_nn y) η)]
      _ ≤ ENNReal.ofReal (C * (1 + W x + W y) * (((0 : ℕ) : ℝ) + 1) ^ (-(1 - η) / (1 - α))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
          have hWx : (W x) ^ η ≤ W x := Real.rpow_le_self_of_one_le (hW_ge1 x) hη1.le
          have hWy : (W y) ^ η ≤ W y := Real.rpow_le_self_of_one_le (hW_ge1 y) hη1.le
          have h1C : 1 ≤ C := le_max_left _ _
          nlinarith [hW_ge1 x, hW_ge1 y]
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hQn_prob : IsProbabilityMeasure ((Q ^ n) (x, y)) :=
      (isMarkovKernel_pow n).isProbabilityMeasure (x, y)
    have hfst : ((Q ^ n) (x, y)).map Prod.fst = (κ ^ n) x :=
      coupling_pow_map_proj measurable_fst
        (doeblinCouplingKernel_map_fst κ hdiag hC_meas hγ'_lt1 hmin') n (x, y)
    have hsnd : ((Q ^ n) (x, y)).map Prod.snd = (κ ^ n) y :=
      coupling_pow_map_proj measurable_snd
        (doeblinCouplingKernel_map_snd κ hdiag hC_meas hγ'_lt1 hmin') n (x, y)
    have hWx_int : Integrable (fun z ↦ (W z) ^ η) ((κ ^ n) x) :=
      integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
        (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n x).1
    have hWy_int : Integrable (fun z ↦ (W z) ^ η) ((κ ^ n) y) :=
      integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
        (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n y).1
    let Gn : S × S → ℝ := ({p : S × S | p.1 = p.2}ᶜ).indicator
      (fun p ↦ shiftedPower q (δ * (n : ℝ)) (1 + β * (W p.1 + W p.2)))
    have hGn_meas : Measurable Gn :=
      ((((measurable_const.add (measurable_const.mul
        ((hW_meas.comp measurable_fst).add (hW_meas.comp measurable_snd)))).pow_const q).add
        measurable_const).pow_const (1 / q)).indicator hdiag.compl
    have hbound_n : ∫⁻ z, ENNReal.ofReal (Gn z) ∂((Q ^ n) (x, y)) ≤
        ENNReal.ofReal (1 + W x + W y) := by
      refine (hiter n (x, y)).trans (ENNReal.ofReal_le_ofReal ?_)
      by_cases hxy : x = y
      · simp [hxy]; linarith [hW_nn y]
      · have hmem : (x, y) ∈ ({p : S × S | p.1 = p.2}ᶜ : Set (S × S)) := hxy
        rw [indicator_of_mem hmem]; nlinarith [hW_nn x, hW_nn y]
    set scale : ℝ := 2 * β ^ (-η) * (δ * (n : ℝ)) ^ (-(1 - η) / q)
    have hscale_nn : 0 ≤ scale := by positivity
    have hpt_le : ∀ z : S × S,
        ({p : S × S | p.1 = p.2}ᶜ).indicator (fun p ↦ (W p.1) ^ η + (W p.2) ^ η) z ≤
          scale * Gn z := fun z ↦ by
      by_cases hz : z.1 = z.2
      · simp [hz, Gn]
      · have hmem : z ∈ ({p : S × S | p.1 = p.2}ᶜ : Set (S × S)) := hz
        rw [indicator_of_mem hmem]
        set r : ℝ := 1 + β * (W z.1 + W z.2)
        have hr_pos : 0 < r := by
          dsimp only [r]; linarith [mul_nonneg hβ_pos.le (add_nonneg (hW_nn z.1) (hW_nn z.2))]
        have hGn_eq : Gn z = shiftedPower q (δ * (n : ℝ)) r := by
          dsimp only [Gn]; rw [indicator_of_mem hmem]
        have hW1_le : W z.1 ≤ β⁻¹ * r := by
          dsimp only [r]; rw [inv_mul_eq_div, le_div_iff₀ hβ_pos]; nlinarith [hW_nn z.2]
        have hW2_le : W z.2 ≤ β⁻¹ * r := by
          dsimp only [r]; rw [inv_mul_eq_div, le_div_iff₀ hβ_pos]; nlinarith [hW_nn z.1]
        have hpow_sum : (W z.1) ^ η + (W z.2) ^ η ≤ 2 * β ^ (-η) * r ^ η := by
          have h1 : (W z.1) ^ η ≤ (β⁻¹ * r) ^ η := Real.rpow_le_rpow (hW_nn z.1) hW1_le hη0
          have h2 : (W z.2) ^ η ≤ (β⁻¹ * r) ^ η := Real.rpow_le_rpow (hW_nn z.2) hW2_le hη0
          rw [Real.mul_rpow (inv_nonneg.mpr hβ_pos.le) hr_pos.le,
            Real.inv_rpow hβ_pos.le, ← Real.rpow_neg hβ_pos.le] at h1 h2
          linarith
        have hsp := rpow_mul_le_shiftedPower hα1 hη0 hη1 (mul_pos hδ_pos hn_pos) hr_pos
        rw [← hGn_eq] at hsp
        have hA_pos : 0 < δ * (n : ℝ) := mul_pos hδ_pos hn_pos
        have hmul_cancel : (δ * (n : ℝ)) ^ (-(1 - η) / q) * (δ * (n : ℝ)) ^ ((1 - η) / q) = 1 := by
          rw [← Real.rpow_add hA_pos, show -(1 - η) / q + (1 - η) / q = 0 by ring, Real.rpow_zero]
        have hρ_le : r ^ η ≤ (δ * (n : ℝ)) ^ (-(1 - η) / q) * Gn z := by
          calc r ^ η
              = (δ * (n : ℝ)) ^ (-(1 - η) / q) * (r ^ η * (δ * (n : ℝ)) ^ ((1 - η) / q)) := by
                rw [mul_left_comm, hmul_cancel, mul_one]
            _ ≤ (δ * (n : ℝ)) ^ (-(1 - η) / q) * Gn z :=
                mul_le_mul_of_nonneg_left hsp (by positivity)
        calc (W z.1) ^ η + (W z.2) ^ η
            ≤ 2 * β ^ (-η) * r ^ η := hpow_sum
          _ ≤ 2 * β ^ (-η) * ((δ * (n : ℝ)) ^ (-(1 - η) / q) * Gn z) :=
              mul_le_mul_of_nonneg_left hρ_le (by positivity)
          _ = scale * Gn z := by dsimp only [scale]; ring
    have hscale_le : scale ≤ C * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α)) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hδn : (δ / 2) * ((n : ℝ) + 1) ≤ δ * (n : ℝ) := by nlinarith
      have hexp_neg : -(1 - η) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
      have hpow_le : (δ * (n : ℝ)) ^ (-(1 - η) / q) ≤
          (2 / δ) ^ ((1 - η) / q) * ((n : ℝ) + 1) ^ (-(1 - η) / q) := by
        calc (δ * (n : ℝ)) ^ (-(1 - η) / q)
            ≤ ((δ / 2) * ((n : ℝ) + 1)) ^ (-(1 - η) / q) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hδ_pos) (by linarith)) hδn hexp_neg
          _ = (δ / 2) ^ (-(1 - η) / q) * ((n : ℝ) + 1) ^ (-(1 - η) / q) :=
              Real.mul_rpow (half_pos hδ_pos).le (by linarith)
          _ = (2 / δ) ^ ((1 - η) / q) * ((n : ℝ) + 1) ^ (-(1 - η) / q) := by
              rw [show -(1 - η) / q = -((1 - η) / q) by ring, Real.rpow_neg (by positivity),
                ← Real.inv_rpow (by positivity), inv_div]
      have hC_ge : 2 * β ^ (-η) * (2 / δ) ^ ((1 - η) / q) ≤ C := le_max_right _ _
      calc scale
          ≤ 2 * β ^ (-η) * ((2 / δ) ^ ((1 - η) / q) * ((n : ℝ) + 1) ^ (-(1 - η) / q)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 * β ^ (-η) * (2 / δ) ^ ((1 - η) / q)) * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α)) := by
            dsimp only [q]; ring
        _ ≤ C * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α)) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
    calc MeasureTheory.efVariationDist (fun z ↦ (W z) ^ η) ((κ ^ n) x) ((κ ^ n) y)
        ≤ ∫⁻ z, ENNReal.ofReal
            (({p : S × S | p.1 = p.2}ᶜ).indicator (fun p ↦ (W p.1) ^ η + (W p.2) ^ η) z)
            ∂((Q ^ n) (x, y)) :=
          efVariationDist_le_coupling_lintegral hfst hsnd hWx_int hWy_int
      _ ≤ ∫⁻ z, ENNReal.ofReal (scale * Gn z) ∂((Q ^ n) (x, y)) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpt_le z)
      _ = ENNReal.ofReal scale * ∫⁻ z, ENNReal.ofReal (Gn z) ∂((Q ^ n) (x, y)) := by
          simp_rw [ENNReal.ofReal_mul hscale_nn]
          exact lintegral_const_mul _ hGn_meas.ennreal_ofReal
      _ ≤ ENNReal.ofReal scale * ENNReal.ofReal (1 + W x + W y) :=
          mul_le_mul_right hbound_n _
      _ = ENNReal.ofReal (scale * (1 + W x + W y)) := (ENNReal.ofReal_mul hscale_nn).symm
      _ ≤ ENNReal.ofReal (C * (1 + W x + W y) * ((n : ℝ) + 1) ^ (-(1 - η) / (1 - α))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := mul_le_mul_of_nonneg_right hscale_le
            (show (0 : ℝ) ≤ 1 + W x + W y by linarith [hW_nn x, hW_nn y])
          linarith

/-- **Discrete-Time Stationary Polynomial $f$-Variation Ergodicity** (Douc–Fort–Guillin 2009 /
Butkovsky 2014): under polynomial Foster–Lyapunov drift `∫ W ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁`
(`0 < α < 1`, `c₁ > 0`, `B₁ ≥ 0`) and small-set Doeblin minorization on `{x | W x ≤ R}`
(`0 < R`, `4 * B₁ ≤ c₁ * R ^ α`, `0 < γ`), any `κ`-invariant probability measure `π` satisfies
`Integrable (fun x ↦ (W x) ^ α) π` and, for every `η ∈ [0, α)`, there exists `C > 0` such that
`efVariationDist (fun y ↦ (W y) ^ η) ((κ ^ n) x) π ≤
  ENNReal.ofReal (C * W x * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α)))`. -/
theorem efVariationDist_pow_invariant_le_of_subgeometric_drift {κ : Kernel S S} [IsMarkovKernel κ]
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {W : S → ℝ} (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x)
    {α c₁ B₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁) (hB₁ : 0 ≤ B₁)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ W x - c₁ * (W x) ^ α + B₁)
    {R γ : ℝ} {ν : Measure S} (hR : 0 < R) (hR_drift : 4 * B₁ ≤ c₁ * R ^ α) (hγ : 0 < γ)
    (hmin : IsSmallSetDoeblinMinorized κ {x | W x ≤ R} γ ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η < α) :
    Integrable (fun x ↦ (W x) ^ α) π ∧
      ∃ C > 0, ∀ (x : S) (n : ℕ),
        let _ : IsProbabilityMeasure ((κ ^ n) x) := (isMarkovKernel_pow n).isProbabilityMeasure x
        MeasureTheory.efVariationDist (fun y ↦ (W y) ^ η) ((κ ^ n) x) π ≤
          ENNReal.ofReal (C * W x * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α))) := by
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ zero_le_one.trans (hW_ge1 z)
  have hη1 : η < 1 := hηα.trans hα1
  have hq0 : 0 < 1 - α := sub_pos.mpr hα1
  have hWα_int : Integrable (fun x ↦ (W x) ^ α) π := by
    have hlint : ∫⁻ x, ENNReal.ofReal (c₁ * (W x) ^ α) ∂π ≤ ∫⁻ _, ENNReal.ofReal B₁ ∂π := by
      refine Kernel.lintegral_ofReal_le_of_foster_invariant κ hπ
        ((hW_meas.pow_const α).const_mul c₁) hW_meas fun x ↦ ?_
      rw [Kernel.transitionOp_apply,
        ← ofReal_integral_eq_lintegral_ofReal (hdrift x).1 (ae_of_all _ hW_nn),
        ← ENNReal.ofReal_add (mul_nonneg hc₁.le (Real.rpow_nonneg (hW_nn x) α))
          (integral_nonneg hW_nn), ← ENNReal.ofReal_add (hW_nn x) hB₁]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hdrift x).2])
    rw [lintegral_const, measure_univ, mul_one] at hlint
    have hmul : ∫⁻ x, ENNReal.ofReal (c₁ * (W x) ^ α) ∂π =
        ENNReal.ofReal c₁ * ∫⁻ x, ENNReal.ofReal ((W x) ^ α) ∂π := by
      simp_rw [ENNReal.ofReal_mul hc₁.le]
      exact lintegral_const_mul _ (hW_meas.pow_const α).ennreal_ofReal
    rw [hmul] at hlint
    have hle : ∫⁻ x, ENNReal.ofReal ((W x) ^ α) ∂π ≤ ENNReal.ofReal (B₁ / c₁) := by
      rw [ENNReal.ofReal_div_of_pos hc₁]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc₁).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    refine ⟨(hW_meas.pow_const α).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ Real.rpow_nonneg (hW_nn x) α)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hWα_int, ?_⟩
  set M : ℝ := ∫ y, (W y) ^ α ∂π
  have hM_nn : 0 ≤ M := integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) α
  have hWη_π : Integrable (fun y ↦ (W y) ^ η) π :=
    hWα_int.mono' (hW_meas.pow_const η).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hW_nn y) η)]
      exact Real.rpow_le_rpow_of_exponent_le (hW_ge1 y) hηα.le)
  obtain ⟨C₁, hC₁_pos, hpair⟩ := efVariationDist_pow_le_of_subgeometric_drift
    hdiag hW_meas hW_ge1 hα0 hα1 hc₁ hB₁ hdrift hR hR_drift hγ hmin hη0 hη1
  set C : ℝ := C₁ * (2 + M) + M * (2 + 2 * max 1 (B₁ ^ η))
  have hC_pos : 0 < C := by
    have h1 : 0 < C₁ * (2 + M) := mul_pos hC₁_pos (by linarith)
    have h2 : 0 ≤ M * (2 + 2 * max 1 (B₁ ^ η)) :=
      mul_nonneg hM_nn (by linarith [le_max_left (1 : ℝ) (B₁ ^ η)])
    linarith
  refine ⟨C, hC_pos, fun x n ↦ ?_⟩
  have hWx_nn : 0 ≤ W x := hW_nn x
  have : IsMarkovKernel (κ ^ n) := isMarkovKernel_pow n
  have hPn_x : IsProbabilityMeasure ((κ ^ n) x) := (isMarkovKernel_pow n).isProbabilityMeasure x
  have hWη_x : Integrable (fun z ↦ (W z) ^ η) ((κ ^ n) x) :=
    integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
      (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n x).1
  refine MeasureTheory.efVariationNorm_le fun g hg hgle _hint ↦ ?_
  have hg_x : Integrable g ((κ ^ n) x) := hWη_x.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  have hg_π : Integrable g π := hWη_π.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  rw [integral_sub_eq_jordan hg_x hg_π]
  have hinv_n : ⇑(κ ^ n) ∘ₘ π = π := hπ.pow n
  have hg_comp : Integrable g (⇑(κ ^ n) ∘ₘ π) := hinv_n.symm ▸ hg_π
  have hπ_int_g : ∫ y, g y ∂π = ∫ y, (∫ z, g z ∂((κ ^ n) y)) ∂π := by
    conv_lhs => rw [← hinv_n]
    exact Measure.integral_bind (κ ^ n).measurable.aemeasurable hg_comp
  have hker_int : Integrable (fun y ↦ ∫ z, g z ∂((κ ^ n) y)) π := by
    have h' : Integrable g (((κ ^ n) ∘ₖ Kernel.const Unit π) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [Kernel.const_apply] using h'.integral_comp
  have hdiff_int : ∫ z, g z ∂((κ ^ n) x) - ∫ y, g y ∂π =
      ∫ y, (∫ z, g z ∂((κ ^ n) x) - ∫ z, g z ∂((κ ^ n) y)) ∂π := by
    rw [hπ_int_g, integral_sub (integrable_const _) hker_int, integral_const, probReal_univ,
      one_smul]
  set np1 : ℝ := (n : ℝ) + 1
  have hnp1_ge1 : 1 ≤ np1 := by dsimp only [np1]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnp1_pos : 0 < np1 := zero_lt_one.trans_le hnp1_ge1
  set u : ℝ := np1 ^ (1 / (1 - α))
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hnp1_ge1 (div_nonneg zero_le_one hq0.le)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  set A : Set S := {y | W y ≤ u}
  have hA_meas : MeasurableSet A := measurableSet_le hW_meas measurable_const
  let F : S → ℝ := fun y ↦ |∫ z, g z ∂((κ ^ n) x) - ∫ z, g z ∂((κ ^ n) y)|
  have hF_int : Integrable F π := ((integrable_const _).sub hker_int).abs
  have hFA_bound : ∀ y ∈ A, F y ≤ C₁ * (1 + W x + W y) * np1 ^ (-(1 - η) / (1 - α)) := by
    intro y _hy
    have hWy_nn : 0 ≤ W y := hW_nn y
    have hPn_y : IsProbabilityMeasure ((κ ^ n) y) := (isMarkovKernel_pow n).isProbabilityMeasure y
    have hWη_y : Integrable (fun z ↦ (W z) ^ η) ((κ ^ n) y) :=
      integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
        (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n y).1
    have hg_y : Integrable g ((κ ^ n) y) := hWη_y.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
    have htv_int := MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable
      hg_x hg_y
    have h1 := (MeasureTheory.le_efVariationNorm hg hgle htv_int).trans (hpair x y n)
    rw [integral_sub_eq_jordan hg_x hg_y] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hWA_int : IntegrableOn W A π := by
    refine (integrableOn_const (C := u) (measure_ne_top π A)).mono' hW_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn y)]
    exact hy
  have hWA_le : ∫ y in A, W y ∂π ≤ M * np1 := by
    have hu1α : u ^ (1 - α) = np1 := by
      dsimp only [u]; rw [← Real.rpow_mul hnp1_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    calc ∫ y in A, W y ∂π
        ≤ ∫ y in A, u ^ (1 - α) * (W y) ^ α ∂π := by
          refine setIntegral_mono_on hWA_int (hWα_int.const_mul _).integrableOn hA_meas
            fun y hy ↦ ?_
          have hpow_le := Real.rpow_le_rpow (hW_nn y) hy hq0.le
          have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (hW_nn y) α)
          have hadd : (W y) ^ (1 - α) * (W y) ^ α = W y := by
            rw [← Real.rpow_add (zero_lt_one.trans_le (hW_ge1 y)), sub_add_cancel, Real.rpow_one]
          linarith
      _ = u ^ (1 - α) * ∫ y in A, (W y) ^ α ∂π := integral_const_mul _ _
      _ ≤ u ^ (1 - α) * M := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hWα_int
              (ae_of_all _ fun y ↦ Real.rpow_nonneg (hW_nn y) α)) (by positivity)
      _ = M * np1 := by rw [hu1α, mul_comm]
  have hint_A_le : ∫ y in A, F y ∂π ≤ C₁ * (2 + M) * W x * np1 ^ (-(α - η) / (1 - α)) := by
    have hdom_int : IntegrableOn (fun y ↦ C₁ * (1 + W x + W y) * np1 ^ (-(1 - η) / (1 - α))) A π :=
      (((integrableOn_const (measure_ne_top π A)).add hWA_int).const_mul C₁).mul_const _
    have h1 := setIntegral_mono_on hF_int.integrableOn hdom_int hA_meas hFA_bound
    have h2 : ∫ y in A, C₁ * (1 + W x + W y) * np1 ^ (-(1 - η) / (1 - α)) ∂π =
        C₁ * np1 ^ (-(1 - η) / (1 - α)) * ((1 + W x) * π.real A + ∫ y in A, W y ∂π) := by
      have hre : (fun y ↦ C₁ * (1 + W x + W y) * np1 ^ (-(1 - η) / (1 - α))) =
          fun y ↦ (C₁ * np1 ^ (-(1 - η) / (1 - α))) * ((1 + W x) + W y) := by funext y; ring
      rw [hre, integral_const_mul, integral_add (integrableOn_const (measure_ne_top π A)) hWA_int,
        setIntegral_const, smul_eq_mul, mul_comm (π.real A)]
    have hπA_le1 : π.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have hexp_le : np1 ^ (-(1 - η) / (1 - α)) ≤ np1 ^ (-(α - η) / (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hnp1_ge1 (div_le_div_of_nonneg_right (by linarith) hq0.le)
    have hexp_mul : np1 ^ (-(1 - η) / (1 - α)) * np1 = np1 ^ (-(α - η) / (1 - α)) := by
      rw [← Real.rpow_add_one hnp1_pos.ne']; congr 1; field_simp [hq0.ne']; ring
    have hsum_le : (1 + W x) * π.real A + ∫ y in A, W y ∂π ≤ 2 * W x + M * np1 := by
      have h1Wx : 1 + W x ≤ 2 * W x := by linarith [hW_ge1 x]
      nlinarith [hW_ge1 x, measureReal_nonneg (μ := π) (s := A)]
    calc ∫ y in A, F y ∂π
        ≤ C₁ * np1 ^ (-(1 - η) / (1 - α)) * (2 * W x + M * np1) := by
          rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = C₁ * (2 * W x) * np1 ^ (-(1 - η) / (1 - α)) +
            C₁ * M * (np1 ^ (-(1 - η) / (1 - α)) * np1) := by ring
      _ ≤ C₁ * (2 * W x) * np1 ^ (-(α - η) / (1 - α)) +
            C₁ * M * W x * np1 ^ (-(α - η) / (1 - α)) := by
          rw [hexp_mul]
          have hfirst := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ C₁ * (2 * W x))
          have hsec : C₁ * M * np1 ^ (-(α - η) / (1 - α)) ≤
              C₁ * M * W x * np1 ^ (-(α - η) / (1 - α)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hW_ge1 x, mul_nonneg hC₁_pos.le hM_nn])
              (by positivity)
          linarith
      _ = C₁ * (2 + M) * W x * np1 ^ (-(α - η) / (1 - α)) := by ring
  have hPn_rpow_le : ∀ z : S, ∫ w, (W w) ^ η ∂((κ ^ n) z) ≤ (W z) ^ η + (B₁ * (n : ℝ)) ^ η := by
    intro z
    have hPn_z : IsProbabilityMeasure ((κ ^ n) z) := (isMarkovKernel_pow n).isProbabilityMeasure z
    obtain ⟨hWz_int, hWz_le⟩ :=
      integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n z
    calc ∫ w, (W w) ^ η ∂((κ ^ n) z)
        ≤ (∫ w, W w ∂((κ ^ n) z)) ^ η :=
          integral_rpow_le_of_le_one hW_meas hW_ge1 hη0 hη1.le hWz_int
      _ ≤ (W z + B₁ * (n : ℝ)) ^ η := Real.rpow_le_rpow (integral_nonneg hW_nn) hWz_le hη0
      _ ≤ (W z) ^ η + (B₁ * (n : ℝ)) ^ η :=
          rpow_add_le_add_rpow (hW_nn z) (mul_nonneg hB₁ (Nat.cast_nonneg _)) hη0 hη1.le
  have hFAc_bound : ∀ y ∈ Aᶜ, F y ≤ ((W x) ^ η + 2 * (B₁ * (n : ℝ)) ^ η) + (W y) ^ η := by
    intro y _hy
    have hPn_y : IsProbabilityMeasure ((κ ^ n) y) := (isMarkovKernel_pow n).isProbabilityMeasure y
    have hWη_y : Integrable (fun z ↦ (W z) ^ η) ((κ ^ n) y) :=
      integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
        (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift n y).1
    have hg_y : Integrable g ((κ ^ n) y) := hWη_y.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
    have hx_le := abs_integral_le_integral_abs.trans (integral_mono hg_x.abs hWη_x hgle)
    have hy_le := abs_integral_le_integral_abs.trans (integral_mono hg_y.abs hWη_y hgle)
    calc F y ≤ |∫ z, g z ∂((κ ^ n) x)| + |∫ z, g z ∂((κ ^ n) y)| := abs_sub _ _
      _ ≤ ((W x) ^ η + (B₁ * (n : ℝ)) ^ η) + ((W y) ^ η + (B₁ * (n : ℝ)) ^ η) :=
          add_le_add (hx_le.trans (hPn_rpow_le x)) (hy_le.trans (hPn_rpow_le y))
      _ = ((W x) ^ η + 2 * (B₁ * (n : ℝ)) ^ η) + (W y) ^ η := by ring
  have hπAc_le : π.real Aᶜ ≤ M * np1 ^ (-α / (1 - α)) := by
    have huα : u ^ (-α) = np1 ^ (-α / (1 - α)) := by
      dsimp only [u]; rw [← Real.rpow_mul hnp1_pos.le]; congr 1; ring
    have hmarkov : u ^ α * π.real Aᶜ ≤ M := by
      calc u ^ α * π.real Aᶜ
          = ∫ _y in Aᶜ, u ^ α ∂π := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Aᶜ, (W y) ^ α ∂π :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top π Aᶜ))
              hWα_int.integrableOn hA_meas.compl fun y hy ↦
                Real.rpow_le_rpow hu_pos.le (not_le.mp hy).le hα0.le
        _ ≤ M := setIntegral_le_integral hWα_int
              (ae_of_all _ fun y ↦ Real.rpow_nonneg (hW_nn y) α)
    calc π.real Aᶜ
        = u ^ (-α) * (u ^ α * π.real Aᶜ) := by
          rw [← mul_assoc, ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ u ^ (-α) * M := mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = M * np1 ^ (-α / (1 - α)) := by rw [huα, mul_comm]
  have hWηAc_le : ∫ y in Aᶜ, (W y) ^ η ∂π ≤ M * np1 ^ (-(α - η) / (1 - α)) := by
    have huαη : u ^ (-(α - η)) = np1 ^ (-(α - η) / (1 - α)) := by
      dsimp only [u]; rw [← Real.rpow_mul hnp1_pos.le]; congr 1; ring
    calc ∫ y in Aᶜ, (W y) ^ η ∂π
        ≤ ∫ y in Aᶜ, u ^ (-(α - η)) * (W y) ^ α ∂π := by
          refine setIntegral_mono_on hWη_π.integrableOn (hWα_int.const_mul _).integrableOn
            hA_meas.compl fun y hy ↦ ?_
          have hpow := Real.rpow_le_rpow_of_nonpos hu_pos (not_le.mp hy).le
            (show -(α - η) ≤ 0 by linarith)
          have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hW_nn y) α)
          have hadd : (W y) ^ (-(α - η)) * (W y) ^ α = (W y) ^ η := by
            rw [← Real.rpow_add (zero_lt_one.trans_le (hW_ge1 y))]; congr 1; ring
          linarith
      _ = u ^ (-(α - η)) * ∫ y in Aᶜ, (W y) ^ α ∂π := integral_const_mul _ _
      _ ≤ u ^ (-(α - η)) * M := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hWα_int
              (ae_of_all _ fun y ↦ Real.rpow_nonneg (hW_nn y) α)) (by positivity)
      _ = M * np1 ^ (-(α - η) / (1 - α)) := by rw [huαη, mul_comm]
  have hBn_bound : (B₁ * (n : ℝ)) ^ η ≤ max 1 (B₁ ^ η) * np1 ^ η := by
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · simp
    · rw [Real.mul_rpow hB₁ (Nat.cast_nonneg _)]
      exact mul_le_mul (le_max_right 1 (B₁ ^ η))
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [np1]; linarith) hη0)
        (by positivity) (by linarith [le_max_left (1 : ℝ) (B₁ ^ η)])
  have hint_Ac_le : ∫ y in Aᶜ, F y ∂π ≤
      M * (2 + 2 * max 1 (B₁ ^ η)) * W x * np1 ^ (-(α - η) / (1 - α)) := by
    have hdom_int : IntegrableOn
        (fun y ↦ ((W x) ^ η + 2 * (B₁ * (n : ℝ)) ^ η) + (W y) ^ η) Aᶜ π :=
      (integrableOn_const (measure_ne_top π Aᶜ)).add hWη_π.integrableOn
    have h1 := setIntegral_mono_on hF_int.integrableOn hdom_int hA_meas.compl hFAc_bound
    rw [integral_add (integrableOn_const (measure_ne_top π Aᶜ)) hWη_π.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (π.real Aᶜ)] at h1
    have hWx_rpow : (W x) ^ η ≤ W x := Real.rpow_le_self_of_one_le (hW_ge1 x) hη1.le
    have h1_le_Wx : 1 ≤ W x := hW_ge1 x
    have hexp1 : np1 ^ (-α / (1 - α)) ≤ np1 ^ (-(α - η) / (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hnp1_ge1 (div_le_div_of_nonneg_right (by linarith) hq0.le)
    have hexp2 : np1 ^ η * np1 ^ (-α / (1 - α)) ≤ np1 ^ (-(α - η) / (1 - α)) := by
      rw [← Real.rpow_add hnp1_pos]
      refine Real.rpow_le_rpow_of_exponent_le hnp1_ge1 ?_
      rw [le_div_iff₀ hq0]
      have hdiv : -α / (1 - α) * (1 - α) = -α := div_mul_cancel₀ (-α) hq0.ne'
      nlinarith [mul_nonneg hη0 hα0.le]
    have hterm1 : (W x) ^ η * π.real Aᶜ ≤ M * W x * np1 ^ (-(α - η) / (1 - α)) := by
      calc (W x) ^ η * π.real Aᶜ
          ≤ W x * (M * np1 ^ (-α / (1 - α))) :=
            mul_le_mul hWx_rpow hπAc_le measureReal_nonneg hWx_nn
        _ = M * W x * np1 ^ (-α / (1 - α)) := by ring
        _ ≤ M * W x * np1 ^ (-(α - η) / (1 - α)) :=
            mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hM_nn hWx_nn)
    have hterm2 : 2 * (B₁ * (n : ℝ)) ^ η * π.real Aᶜ ≤
        M * (2 * max 1 (B₁ ^ η)) * W x * np1 ^ (-(α - η) / (1 - α)) := by
      have hmax_nn : 0 ≤ max 1 (B₁ ^ η) := zero_le_one.trans (le_max_left _ _)
      calc 2 * (B₁ * (n : ℝ)) ^ η * π.real Aᶜ
          ≤ 2 * (max 1 (B₁ ^ η) * np1 ^ η) * (M * np1 ^ (-α / (1 - α))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hBn_bound zero_le_two) hπAc_le
              measureReal_nonneg (by positivity)
        _ = M * (2 * max 1 (B₁ ^ η)) * (np1 ^ η * np1 ^ (-α / (1 - α))) := by ring
        _ ≤ M * (2 * max 1 (B₁ ^ η)) * np1 ^ (-(α - η) / (1 - α)) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ ≤ M * (2 * max 1 (B₁ ^ η)) * W x * np1 ^ (-(α - η) / (1 - α)) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [mul_nonneg hM_nn (mul_nonneg zero_le_two hmax_nn)]) (by positivity)
    have hterm3 : ∫ y in Aᶜ, (W y) ^ η ∂π ≤ M * W x * np1 ^ (-(α - η) / (1 - α)) :=
      hWηAc_le.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    linarith
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hdiff_int]
  calc |∫ y, (∫ z, g z ∂((κ ^ n) x) - ∫ z, g z ∂((κ ^ n) y)) ∂π|
      ≤ ∫ y, F y ∂π := abs_integral_le_integral_abs
    _ = (∫ y in A, F y ∂π) + ∫ y in Aᶜ, F y ∂π := (integral_add_compl hA_meas hF_int).symm
    _ ≤ C₁ * (2 + M) * W x * np1 ^ (-(α - η) / (1 - α)) +
          M * (2 + 2 * max 1 (B₁ ^ η)) * W x * np1 ^ (-(α - η) / (1 - α)) :=
        add_le_add hint_A_le hint_Ac_le
    _ = C * W x * np1 ^ (-(α - η) / (1 - α)) := by dsimp only [C]; ring

end DiscreteSubgeometric

/-! ### 4. Continuous-Time Markov Semigroup Lifting -/

section SemigroupSubgeometric

variable {S : Type*} [MeasurableSpace S]

/-- **Continuous-Time Semigroup Polynomial $f$-Variation Ergodicity** (Douc–Fort–Guillin 2009):
for a continuous-time Markov semigroup `P : ℝ → Kernel S S` with measurable diagonal and invariant
probability measure `π`, if the unit-step skeleton `P 1` satisfies polynomial Foster–Lyapunov drift
and small-set Doeblin minorization on `{x | W x ≤ R}` and `P r` satisfies short-time linear
Lyapunov control `∫ W ∂(P r x) ≤ C_short * W x` on `[0, 1]`, then for every `η ∈ [0, α)` there
exists `C > 0` such that
`efVariationDist (fun y ↦ (W y) ^ η) (P t x) π ≤
  ENNReal.ofReal (C * W x * (t + 1) ^ (-(α - η) / (1 - α)))` for all `x : S` and `t ≥ 0`. -/
theorem efVariationDist_semigroup_invariant_le_of_subgeometric_drift
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    (hdiag : MeasurableSet {p : S × S | p.1 = p.2})
    {W : S → ℝ} (hW_meas : Measurable W) (hW_ge1 : ∀ x, 1 ≤ W x)
    {α c₁ B₁ C_short : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁) (hB₁ : 0 ≤ B₁)
    (hC_short : 0 < C_short)
    (hdrift1 : ∀ x, Integrable W (P 1 x) ∧ ∫ y, W y ∂(P 1 x) ≤ W x - c₁ * (W x) ^ α + B₁)
    (hshort : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, Integrable W (P r x) ∧ ∫ y, W y ∂(P r x) ≤ C_short * W x)
    {R γ : ℝ} {ν : Measure S} (hR : 0 < R) (hR_drift : 4 * B₁ ≤ c₁ * R ^ α) (hγ : 0 < γ)
    (hmin : IsSmallSetDoeblinMinorized (P 1) {x | W x ≤ R} γ ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : ∀ t ≥ 0, (P t).Invariant π)
    {η : ℝ} (hη0 : 0 ≤ η) (hηα : η < α) :
    Integrable (fun x ↦ (W x) ^ α) π ∧
      ∃ C > 0, ∀ (x : S) (t : ℝ) (ht : 0 ≤ t),
        let _ : IsProbabilityMeasure (P t x) := (hP.isMarkovKernel ht).isProbabilityMeasure x
        MeasureTheory.efVariationDist (fun y ↦ (W y) ^ η) (P t x) π ≤
          ENNReal.ofReal (C * W x * (t + 1) ^ (-(α - η) / (1 - α))) := by
  have : IsMarkovKernel (P 1) := hP.isMarkovKernel zero_le_one
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ zero_le_one.trans (hW_ge1 z)
  have hη1 : η < 1 := hηα.trans hα1
  have hq0 : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨hWα_π, C₀, hC₀_pos, hdisc⟩ := efVariationDist_pow_invariant_le_of_subgeometric_drift
    hdiag hW_meas hW_ge1 hα0 hα1 hc₁ hB₁ hdrift1 hR hR_drift hγ hmin (hπ 1 zero_le_one) hη0 hηα
  have hWη_π : Integrable (fun y ↦ (W y) ^ η) π :=
    hWα_π.mono' (hW_meas.pow_const η).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hW_nn y) η)]
      exact Real.rpow_le_rpow_of_exponent_le (hW_ge1 y) hηα.le)
  set C : ℝ := C₀ * C_short * (2 : ℝ) ^ ((α - η) / (1 - α))
  have hC_pos : 0 < C := by positivity
  refine ⟨hWα_π, C, hC_pos, fun x t ht ↦ ?_⟩
  have hWx_nn : 0 ≤ W x := hW_nn x
  have hPt_markov : IsMarkovKernel (P t) := hP.isMarkovKernel ht
  have hPt_prob : IsProbabilityMeasure (P t x) := hPt_markov.isProbabilityMeasure x
  set n : ℕ := ⌊t⌋₊
  set r : ℝ := t - (n : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le ht)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)
  have hPr_markov : IsMarkovKernel (P r) := hP.isMarkovKernel hr0
  have hPr_prob : IsProbabilityMeasure (P r x) := hPr_markov.isProbabilityMeasure x
  have hPn_markov : IsMarkovKernel ((P 1) ^ n) := isMarkovKernel_pow n
  have hPt_eq : P t x = ⇑((P 1) ^ n) ∘ₘ (P r x) := by
    have hsplit : t = r + (n : ℝ) * 1 := by dsimp only [r]; ring
    have h1 := hP.add_eq_comp hr0 (mul_nonneg (Nat.cast_nonneg n) zero_le_one)
    rw [← hsplit, hP.mul_nat_eq_pow zero_le_one n] at h1
    rw [h1, Kernel.comp_apply]
  obtain ⟨hWr_int, hWr_le⟩ := hshort r ⟨hr0, hr1.le⟩ x
  have hW_Pt : Integrable W (P t x) := by
    rw [hPt_eq]
    have hlint : ∫⁻ y, ENNReal.ofReal (W y) ∂(⇑((P 1) ^ n) ∘ₘ (P r x)) ≤
        ENNReal.ofReal (C_short * W x + B₁ * (n : ℝ)) := by
      rw [Measure.lintegral_bind ((P 1) ^ n).measurable.aemeasurable
        hW_meas.ennreal_ofReal.aemeasurable]
      calc ∫⁻ z, ∫⁻ y, ENNReal.ofReal (W y) ∂(((P 1) ^ n) z) ∂(P r x)
          ≤ ∫⁻ z, ENNReal.ofReal (W z + B₁ * (n : ℝ)) ∂(P r x) := lintegral_mono fun z ↦ by
            obtain ⟨hWz_int, hWz_le⟩ :=
              integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift1 n z
            rw [← ofReal_integral_eq_lintegral_ofReal hWz_int (ae_of_all _ hW_nn)]
            exact ENNReal.ofReal_le_ofReal hWz_le
        _ = ENNReal.ofReal (∫ z, (W z + B₁ * (n : ℝ)) ∂(P r x)) :=
            (ofReal_integral_eq_lintegral_ofReal (hWr_int.add (integrable_const _))
              (ae_of_all _ fun z ↦ add_nonneg (hW_nn z) (mul_nonneg hB₁ (Nat.cast_nonneg _)))).symm
        _ ≤ ENNReal.ofReal (C_short * W x + B₁ * (n : ℝ)) := ENNReal.ofReal_le_ofReal <| by
            rw [integral_add hWr_int (integrable_const _), integral_const, probReal_univ, one_smul]
            linarith
    exact ⟨hW_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn)).mpr (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hWη_Pt : Integrable (fun y ↦ (W y) ^ η) (P t x) :=
    integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le hW_Pt
  refine MeasureTheory.efVariationNorm_le fun g hg hgle _hint ↦ ?_
  have hg_Pt : Integrable g (P t x) := hWη_Pt.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  have hg_π : Integrable g π := hWη_π.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
  rw [integral_sub_eq_jordan hg_Pt hg_π]
  have hg_comp : Integrable g (⇑((P 1) ^ n) ∘ₘ (P r x)) := hPt_eq ▸ hg_Pt
  have hker_int : Integrable (fun z ↦ ∫ y, g y ∂(((P 1) ^ n) z)) (P r x) := by
    have h' : Integrable g ((((P 1) ^ n) ∘ₖ Kernel.const Unit (P r x)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [Kernel.const_apply] using h'.integral_comp
  have hdiff_eq : ∫ y, g y ∂(P t x) - ∫ y, g y ∂π =
      ∫ z, (∫ y, g y ∂(((P 1) ^ n) z) - ∫ y, g y ∂π) ∂(P r x) := by
    rw [hPt_eq, Measure.integral_bind ((P 1) ^ n).measurable.aemeasurable hg_comp,
      integral_sub hker_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hpt : ∀ z : S,
      |∫ y, g y ∂(((P 1) ^ n) z) - ∫ y, g y ∂π| ≤
        C₀ * W z * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α)) := fun z ↦ by
    have hWz_nn : 0 ≤ W z := hW_nn z
    have hPn_z : IsProbabilityMeasure (((P 1) ^ n) z) := hPn_markov.isProbabilityMeasure z
    have hWη_z : Integrable (fun y ↦ (W y) ^ η) (((P 1) ^ n) z) :=
      integrable_rpow_of_le_one hW_meas hW_ge1 hη1.le
        (integrable_pow_of_subgeometric_drift hW_meas hW_ge1 hc₁ hB₁ hdrift1 n z).1
    have hg_z : Integrable g (((P 1) ^ n) z) :=
      hWη_z.mono' hg.aestronglyMeasurable (ae_of_all _ hgle)
    have htv_z :=
      MeasureTheory.integrable_totalVariation_toSignedMeasure_sub_of_integrable hg_z hg_π
    have h1 := (MeasureTheory.le_efVariationNorm hg hgle htv_z).trans (hdisc z n)
    rw [integral_sub_eq_jordan hg_z hg_π] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hpow_cmp : ((n : ℝ) + 1) ^ (-(α - η) / (1 - α)) ≤
      (2 : ℝ) ^ ((α - η) / (1 - α)) * (t + 1) ^ (-(α - η) / (1 - α)) := by
    have hle : (t + 1) / 2 ≤ (n : ℝ) + 1 := by linarith [Nat.lt_floor_add_one t]
    have hexp_np : -(α - η) / (1 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
    calc ((n : ℝ) + 1) ^ (-(α - η) / (1 - α))
        ≤ ((t + 1) / 2) ^ (-(α - η) / (1 - α)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hle hexp_np
      _ = (2 : ℝ) ^ ((α - η) / (1 - α)) * (t + 1) ^ (-(α - η) / (1 - α)) := by
          rw [Real.div_rpow (by linarith) zero_le_two,
            show -(α - η) / (1 - α) = -((α - η) / (1 - α)) by ring,
            Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hdiff_eq]
  have hdom_int : Integrable (fun z ↦ C₀ * W z * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α))) (P r x) :=
    (hWr_int.const_mul C₀).mul_const _
  calc |∫ z, (∫ y, g y ∂(((P 1) ^ n) z) - ∫ y, g y ∂π) ∂(P r x)|
      ≤ ∫ z, |∫ y, g y ∂(((P 1) ^ n) z) - ∫ y, g y ∂π| ∂(P r x) := abs_integral_le_integral_abs
    _ ≤ ∫ z, C₀ * W z * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α)) ∂(P r x) :=
        integral_mono (hker_int.sub (integrable_const _)).abs hdom_int hpt
    _ = C₀ * (∫ z, W z ∂(P r x)) * ((n : ℝ) + 1) ^ (-(α - η) / (1 - α)) := by
        rw [integral_mul_const, integral_const_mul]
    _ ≤ C₀ * (C_short * W x) * ((2 : ℝ) ^ ((α - η) / (1 - α)) * (t + 1) ^ (-(α - η) / (1 - α))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWr_le hC₀_pos.le) hpow_cmp (by positivity)
          (by positivity)
    _ = C * W x * (t + 1) ^ (-(α - η) / (1 - α)) := by dsimp only [C]; ring

end SemigroupSubgeometric

end PaperLib.Probability

end
