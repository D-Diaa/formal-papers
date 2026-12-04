module

public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted History $L^2_g(\mathbb{R}_+; E)$ Spaces and Inflow Transport Semigroups

Canonical Banach- and Hilbert-valued weighted history spaces $L^2_g(\mathbb{R}_+; E)$ on
$(0, \infty)$ with Lebesgue density $g$, constant-history embeddings, Bochner coupling operators,
and the exponentially decaying weighted right-shift (inflow history transport) $C_0$-semigroup,
together with its exponential stability and generator dissipativity.

## Main declarations

* `le_mul_exp_neg_of_ac_deriv_add_le`, `le_eval_zero_mul_exp_neg_of_ac_deriv_add_le`:
  exponential kernel decay from an AC differential inequality `g' + λ g ≤ 0`.
* `weightedHistoryMeasure`, `WeightedHistorySpace`, `isFiniteMeasure_weightedHistoryMeasure`,
  `inner_weightedHistorySpace_eq`, `norm_sq_weightedHistorySpace_eq`: weighted $L^2_g$ carrier.
* `weightedHistoryConst`, `coeFn_weightedHistoryConst`, `norm_weightedHistoryConst`,
  `norm_weightedHistoryConst_le`: constant-history embedding.
* `weightedHistoryCouple`, `weightedHistoryCouple_apply`, `norm_weightedHistoryCouple_le`,
  `map_weightedHistoryCouple_clm`, `inner_weightedHistoryCouple_left`,
  `adjoint_weightedHistoryCouple`, `adjoint_weightedHistoryConst`: Bochner coupling and duality.
* `weightedHistoryShiftSemigroup`, `coeFn_weightedHistoryShiftSemigroup`,
  `norm_weightedHistoryShiftSemigroup_le`, `hasGrowthBound_weightedHistoryShiftSemigroup`,
  `weightedHistoryShiftExpShiftContraction`,
  `isUniformlyExponentiallyStable_weightedHistoryShiftSemigroup`,
  `mem_resolventSet_generator_weightedHistoryShiftSemigroup`,
  `inner_generator_weightedHistoryShiftSemigroup_le`: weighted right-shift $C_0$-semigroup,
  exponential stability, and generator dissipativity.

## References

* C. M. Dafermos, "Asymptotic stability in viscoelasticity", *Arch. Ration. Mech. Anal.* 37(4)
  (1970), 297–308, `doi:10.1007/bf00251609`.
* V. V. Chepyzhov and V. Pata, "Some remarks on stability of semigroups arising from linear
  viscoelasticity", *Asymptot. Anal.* (2006), `doi:10.3233/asy-2006-731`.
* R. H. Fabiano and K. Ito, "Semigroup Theory and Numerical Approximation for Equations in Linear
  Viscoelasticity", *SIAM J. Math. Anal.* (1990), `doi:10.1137/0521021`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, `doi:10.1007/b97696`.
* W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Springer, 2011, `doi:10.1007/978-3-0348-0087-7`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PaperLib.Semigroups.WeightedHistory

/-! ### 1. Exponential decay from differential inequality and weighted $L^2_g$ carrier -/

/-- **Exponential kernel bound from an AC differential inequality.** If `g : ℝ → ℝ` is
nonnegative on `[0, ∞)`, locally absolutely continuous on `[0, R]` for all `R > 0`, and
satisfies `deriv g s + lam * g s ≤ 0` almost everywhere on `(0, ∞)` with `0 ≤ lam`, then
`g (s + t) ≤ Real.exp (-lam * t) * g s` for all `s ≥ 0` and `t ≥ 0`. -/
theorem le_mul_exp_neg_of_ac_deriv_add_le {g : ℝ → ℝ} {lam : ℝ}
    (_hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_ac : ∀ R > 0, AbsolutelyContinuousOnInterval g 0 R)
    (_hlam : 0 ≤ lam)
    (hg_deriv : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), deriv g s + lam * g s ≤ 0) :
    ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s := by
  intro s hs t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hR : 0 < s + t := add_pos_of_nonneg_of_pos hs ht_pos
  have hsub : uIcc s (s + t) ⊆ uIcc 0 (s + t) := by
    rw [uIcc_of_le (le_add_of_nonneg_right ht_pos.le), uIcc_of_le hR.le]
    exact Set.Icc_subset_Icc hs le_rfl
  obtain ⟨K, hK⟩ := (by fun_prop : ContDiff ℝ 1
      (fun x : ℝ ↦ Real.exp (lam * x))).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_uIcc s (s + t)) isCompact_uIcc
  have hderiv_exp : ∀ x : ℝ, deriv (fun u : ℝ ↦ Real.exp (lam * u)) x =
      lam * Real.exp (lam * x) := fun x ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (Real.exp (lam * x) * lam) x := by
      have h1 := ((hasDerivAt_id x).const_mul lam).exp
      simpa [Function.comp_def] using h1
    rw [hd.deriv]; ring
  have hsub_Ioi : volume.restrict (Set.Ioc s (s + t)) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
    Measure.restrict_mono (fun x (hx : x ∈ Set.Ioc s (s + t)) ↦ hs.trans_lt hx.1) le_rfl
  have hint : ∫ x in s..(s + t),
      (deriv (fun u : ℝ ↦ Real.exp (lam * u)) x * g x + Real.exp (lam * x) * deriv g x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right ht_pos.le)]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_mono hsub_Ioi hg_deriv] with x hx
    rw [hderiv_exp x, show lam * Real.exp (lam * x) * g x + Real.exp (lam * x) * deriv g x =
      Real.exp (lam * x) * (deriv g x + lam * g x) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx
  rw [AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    hK.absolutelyContinuousOnInterval ((hg_ac (s + t) hR).mono hsub)] at hint
  have hmul : Real.exp (lam * (s + t)) * g (s + t) ≤ Real.exp (lam * s) * g s := by linarith
  calc g (s + t)
      = Real.exp (-(lam * (s + t))) * (Real.exp (lam * (s + t)) * g (s + t)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(lam * (s + t))) * (Real.exp (lam * s) * g s) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = Real.exp (-lam * t) * g s := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Specialized exponential upper bound `g s ≤ g 0 * Real.exp (-lam * s)` for `s ≥ 0`. -/
theorem le_eval_zero_mul_exp_neg_of_ac_deriv_add_le {g : ℝ → ℝ} {lam : ℝ}
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_ac : ∀ R > 0, AbsolutelyContinuousOnInterval g 0 R)
    (hlam : 0 ≤ lam)
    (hg_deriv : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), deriv g s + lam * g s ≤ 0) :
    ∀ s ≥ 0, g s ≤ g 0 * Real.exp (-lam * s) := fun s hs ↦ by
  simpa only [zero_add, mul_comm (g 0)] using
    le_mul_exp_neg_of_ac_deriv_add_le hg_nn hg_ac hlam hg_deriv 0 le_rfl s hs

/-- Weighted Lebesgue measure on `(0, ∞)` with density `ENNReal.ofReal (g s)`. -/
def weightedHistoryMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (g s))

/-- Definitional unfolding of `weightedHistoryMeasure`. -/
theorem weightedHistoryMeasure_def (g : ℝ → ℝ) :
    weightedHistoryMeasure g =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (g s)) := by
  rw [weightedHistoryMeasure]

/-- When `g` is integrable on `(0, ∞)`, `weightedHistoryMeasure g` is a finite measure. -/
theorem isFiniteMeasure_weightedHistoryMeasure {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    IsFiniteMeasure (weightedHistoryMeasure g) :=
  isFiniteMeasure_withDensity_ofReal hg_int.hasFiniteIntegral

/-- Total mass of `weightedHistoryMeasure g` for nonnegative integrable `g`. -/
theorem weightedHistoryMeasure_univ {g : ℝ → ℝ} (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    weightedHistoryMeasure g Set.univ = ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), g s) := by
  rw [weightedHistoryMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int ((ae_restrict_mem measurableSet_Ioi).mono hg_nn)]

/-- Real total mass `(weightedHistoryMeasure g).real Set.univ = ∫ s in Ioi 0, g s`. -/
theorem weightedHistoryMeasure_real_univ {g : ℝ → ℝ} (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    (weightedHistoryMeasure g).real Set.univ = ∫ s in Set.Ioi (0 : ℝ), g s := by
  rw [Measure.real_def, weightedHistoryMeasure_univ hg_nn hg_int,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hg_nn)]

/-- Canonical weighted history space `L²_g(ℝ₊; E) := Lp E 2 (weightedHistoryMeasure g)`. -/
abbrev WeightedHistorySpace (g : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (weightedHistoryMeasure g)

/-- Almost-everywhere statements on `(0, ∞)` pass to `weightedHistoryMeasure g`. -/
theorem ae_weightedHistoryMeasure_of_ae_Ioi {g : ℝ → ℝ} {p : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), p s) :
    ∀ᵐ s ∂weightedHistoryMeasure g, p s :=
  withDensity_absolutelyContinuous _ _ hp

/-- When `g > 0` on `(0, ∞)`, `weightedHistoryMeasure g`-a.e. statements hold Lebesgue-a.e. on
`(0, ∞)`. -/
theorem ae_Ioi_of_ae_weightedHistoryMeasure {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_pos : ∀ s > 0, 0 < g s) {p : ℝ → Prop}
    (hp : ∀ᵐ s ∂weightedHistoryMeasure g, p s) :
    ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), p s := by
  rw [weightedHistoryMeasure_def, ae_withDensity_iff' hg_meas.aemeasurable.ennreal_ofReal] at hp
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
  exact hs (ENNReal.ofReal_pos.mpr (hg_pos s hs_pos)).ne'

/-- When `g > 0` on `(0, ∞)`, `volume.restrict (Set.Ioi 0) ≪ weightedHistoryMeasure g`. -/
theorem ae_Ioi_of_weightedHistoryMeasure_ac {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_pos : ∀ s > 0, 0 < g s) :
    volume.restrict (Set.Ioi (0 : ℝ)) ≪ weightedHistoryMeasure g :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
    rw [weightedHistoryMeasure_def, withDensity_apply_eq_zero'
      hg_meas.aemeasurable.ennreal_ofReal] at h0
    have heq : ({x | ENNReal.ofReal (g x) ≠ 0} ∩ s : Set ℝ) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hpos : x ∈ {y | ENNReal.ofReal (g y) ≠ 0} :=
        (ENNReal.ofReal_pos.mpr (hg_pos x hx)).ne'
      simp only [Set.mem_inter_iff, hpos, true_and]
    rwa [← measure_congr heq]

private lemma weightedHistoryMeasure_ae_mul_congr {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) {F : Type*} {φ ψ : ℝ → F}
    (h : φ =ᵐ[weightedHistoryMeasure g] ψ) {G : Type*} (op : ℝ → F → G)
    (hzero : ∀ s > 0, g s = 0 → op s (φ s) = op s (ψ s)) :
    (fun s ↦ op s (φ s)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ op s (ψ s) := by
  rw [EventuallyEq, weightedHistoryMeasure_def,
    ae_withDensity_iff' hg_meas.aemeasurable.ennreal_ofReal] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
  rcases (hg_nn s hs_pos).eq_or_lt with h0 | hpos
  · exact hzero s hs_pos h0.symm
  · rw [hs (ENNReal.ofReal_pos.mpr hpos).ne']

private lemma integral_weightedHistory_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) (f : ℝ → F) :
    ∫ s, f s ∂weightedHistoryMeasure g = ∫ s in Set.Ioi (0 : ℝ), g s • f s := by
  rw [weightedHistoryMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hg_meas.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nn s hs)]

private lemma lintegral_weightedHistory_eq {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (weightedHistoryMeasure g)) :
    ∫⁻ s, f s ∂weightedHistoryMeasure g = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (g s) * f s := by
  rw [weightedHistoryMeasure_def] at hf ⊢
  exact lintegral_withDensity_eq_lintegral_mul₀' hg_meas.aemeasurable.ennreal_ofReal hf

private lemma integrable_weightedHistory_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) {f : ℝ → F} (hf : Integrable f (weightedHistoryMeasure g)) :
    IntegrableOn (fun s ↦ g s • f s) (Set.Ioi (0 : ℝ)) volume := by
  rw [weightedHistoryMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    hg_meas.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hf
  refine hf.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.toReal_ofReal (hg_nn s hs)]

/-- Integrability of `s ↦ g s * ‖σ s‖ ^ 2` on `(0, ∞)` for `σ : WeightedHistorySpace g E`. -/
theorem integrableOn_mul_norm_sq_weightedHistorySpace {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) (σ : WeightedHistorySpace g E) :
    IntegrableOn (fun s ↦ g s * ‖σ s‖ ^ 2) (Set.Ioi (0 : ℝ)) volume :=
  integrable_weightedHistory_of hg_meas hg_nn ((Lp.memLp σ).integrable_norm_pow two_ne_zero)

/-- Integrability of `s ↦ g s * ⟪σ₁ s, σ₂ s⟫_ℝ` on `(0, ∞)`. -/
theorem integrableOn_mul_inner_weightedHistorySpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) (σ₁ σ₂ : WeightedHistorySpace g E) :
    IntegrableOn (fun s ↦ g s * ⟪σ₁ s, σ₂ s⟫_ℝ) (Set.Ioi (0 : ℝ)) volume :=
  integrable_weightedHistory_of hg_meas hg_nn (L2.integrable_inner (𝕜 := ℝ) σ₁ σ₂)

/-- Integrability of `s ↦ g s • σ s` on `(0, ∞)` when `g` is nonnegative and integrable. -/
theorem integrableOn_smul_weightedHistorySpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ} (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (σ : WeightedHistorySpace g E) :
    IntegrableOn (fun s ↦ g s • σ s) (Set.Ioi (0 : ℝ)) volume := by
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  exact integrable_weightedHistory_of hg_int.aestronglyMeasurable hg_nn
    ((Lp.memLp σ).integrable one_le_two)

/-- Exact weighted inner product formula in `WeightedHistorySpace g E`. -/
theorem inner_weightedHistorySpace_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) (σ₁ σ₂ : WeightedHistorySpace g E) :
    ⟪σ₁, σ₂⟫_ℝ = ∫ s in Set.Ioi (0 : ℝ), g s * ⟪σ₁ s, σ₂ s⟫_ℝ := by
  rw [L2.inner_def, integral_weightedHistory_eq hg_meas hg_nn]
  simp only [smul_eq_mul]

/-- Exact weighted squared norm formula in `WeightedHistorySpace g E`. -/
theorem norm_sq_weightedHistorySpace_eq {E : Type*} [NormedAddCommGroup E] {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s > 0, 0 ≤ g s) (σ : WeightedHistorySpace g E) :
    ‖σ‖ ^ 2 = ∫ s in Set.Ioi (0 : ℝ), g s * ‖σ s‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, integral_weightedHistory_eq hg_meas hg_nn]
  simp only [smul_eq_mul]

section ConstAndCouple

variable {g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]

private lemma norm_toLp_const_weightedHistory (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (v : E) :
    have : IsFiniteMeasure (weightedHistoryMeasure g) :=
      isFiniteMeasure_weightedHistoryMeasure hg_int
    ‖(memLp_const (μ := weightedHistoryMeasure g) (p := 2) v).toLp (fun _ ↦ v)‖ =
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) * ‖v‖ := by
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp ?_
  rw [MemLp.norm_toLp_sq, integral_const, weightedHistoryMeasure_real_univ hg_nn hg_int,
    smul_eq_mul, mul_pow, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi hg_nn)]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Constant-history embedding `E →L[ℝ] WeightedHistorySpace g E` sending `v` to the class of
`s ↦ v`. -/
def weightedHistoryConst (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    E →L[ℝ] WeightedHistorySpace g E :=
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_const (μ := weightedHistoryMeasure g) (p := 2) v).toLp (fun _ ↦ v)
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := weightedHistoryMeasure g)
            (p := 2) (v₁ + v₂)),
          Lp.coeFn_add ((memLp_const v₁).toLp (fun _ ↦ v₁)) ((memLp_const v₂).toLp (fun _ ↦ v₂)),
          MemLp.coeFn_toLp (memLp_const v₁), MemLp.coeFn_toLp (memLp_const v₂)] with s h1 h2 h3 h4
        simp only [Pi.add_apply] at h2; rw [h1, h2, h3, h4]
      map_smul' := fun r v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := weightedHistoryMeasure g)
            (p := 2) (r • v)),
          Lp.coeFn_smul r ((memLp_const v).toLp (fun _ ↦ v)),
          MemLp.coeFn_toLp (memLp_const v)] with s h1 h2 h3
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 ⊢; rw [h1, h2, h3] }
    (Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s))
    (fun v ↦ (norm_toLp_const_weightedHistory hg_nn hg_int v).le)

/-- Pointwise a.e. action of `weightedHistoryConst`. -/
theorem coeFn_weightedHistoryConst (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (v : E) :
    (weightedHistoryConst hg_nn hg_int v : ℝ → E) =ᵐ[weightedHistoryMeasure g] fun _ ↦ v := by
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  rw [weightedHistoryConst]
  exact MemLp.coeFn_toLp (memLp_const (μ := weightedHistoryMeasure g) (p := 2) v)

/-- Exact norm of `weightedHistoryConst hg_nn hg_int v`. -/
theorem norm_weightedHistoryConst (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (v : E) :
    ‖weightedHistoryConst hg_nn hg_int v‖ =
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) * ‖v‖ := by
  rw [weightedHistoryConst]
  exact norm_toLp_const_weightedHistory hg_nn hg_int v

/-- Operator norm bound for `weightedHistoryConst`. -/
theorem norm_weightedHistoryConst_le (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    ‖weightedHistoryConst (E := E) hg_nn hg_int‖ ≤
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) := by
  rw [weightedHistoryConst]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Exact operator norm of `weightedHistoryConst` when `E` is nontrivial. -/
theorem norm_weightedHistoryConst_of_nontrivial [Nontrivial E] (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    ‖weightedHistoryConst (E := E) hg_nn hg_int‖ =
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) := by
  refine le_antisymm (norm_weightedHistoryConst_le hg_nn hg_int) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := (weightedHistoryConst hg_nn hg_int).le_opNorm v
  rw [norm_weightedHistoryConst] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv)

private lemma norm_integral_weightedHistory_le (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (σ : WeightedHistorySpace g E) :
    ‖∫ s in Set.Ioi (0 : ℝ), g s • σ s‖ ≤
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) * ‖σ‖ := by
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  rw [← integral_weightedHistory_eq hg_int.aestronglyMeasurable hg_nn (σ : ℝ → E)]
  calc ‖∫ s, σ s ∂weightedHistoryMeasure g‖
      ≤ ∫ s, ‖σ s‖ ∂weightedHistoryMeasure g := norm_integral_le_integral_norm _
    _ ≤ ((weightedHistoryMeasure g Set.univ) ^
          (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖σ‖ := Lp.integral_norm_le_mul_norm σ
    _ = Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) * ‖σ‖ := by
        have hint_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), g s :=
          setIntegral_nonneg measurableSet_Ioi hg_nn
        rw [weightedHistoryMeasure_univ hg_nn hg_int, ENNReal.toReal_ofNat,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _), Real.sqrt_eq_rpow]

/-- Weighted history coupling operator `WeightedHistorySpace g E →L[ℝ] E` given by the Bochner
integral `σ ↦ ∫ s in Set.Ioi 0, g s • σ s`. -/
def weightedHistoryCouple (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    WeightedHistorySpace g E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ ∫ s in Set.Ioi (0 : ℝ), g s • σ s
      map_add' := fun σ₁ σ₂ ↦ by
        have hcongr := weightedHistoryMeasure_ae_mul_congr hg_int.aestronglyMeasurable hg_nn
          (Lp.coeFn_add σ₁ σ₂) (fun s x ↦ g s • x) (fun s _ h0 ↦ by simp [h0])
        rw [integral_congr_ae (hcongr.mono fun s hs ↦ by simpa [Pi.add_apply, smul_add] using hs)]
        exact integral_add (integrableOn_smul_weightedHistorySpace hg_nn hg_int σ₁)
          (integrableOn_smul_weightedHistorySpace hg_nn hg_int σ₂)
      map_smul' := fun r σ ↦ by
        have hcongr := weightedHistoryMeasure_ae_mul_congr hg_int.aestronglyMeasurable hg_nn
          (Lp.coeFn_smul r σ) (fun s x ↦ g s • x) (fun s _ h0 ↦ by simp [h0])
        rw [RingHom.id_apply, integral_congr_ae
          (hcongr.mono fun s hs ↦ by simpa [Pi.smul_apply, smul_comm (g s)] using hs),
          integral_smul] }
    (Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s))
    (norm_integral_weightedHistory_le hg_nn hg_int)

/-- Evaluation formula for `weightedHistoryCouple`. -/
theorem weightedHistoryCouple_apply (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (σ : WeightedHistorySpace g E) :
    weightedHistoryCouple hg_nn hg_int σ = ∫ s in Set.Ioi (0 : ℝ), g s • σ s := by
  rw [weightedHistoryCouple]; rfl

/-- Cauchy–Schwarz norm bound `‖weightedHistoryCouple hg_nn hg_int σ‖ ≤ √(∫ g) * ‖σ‖`. -/
theorem norm_weightedHistoryCouple_le (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) (σ : WeightedHistorySpace g E) :
    ‖weightedHistoryCouple hg_nn hg_int σ‖ ≤
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) * ‖σ‖ := by
  rw [weightedHistoryCouple_apply]
  exact norm_integral_weightedHistory_le hg_nn hg_int σ

/-- Operator norm bound for `weightedHistoryCouple`. -/
theorem norm_weightedHistoryCouple_opNorm_le (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    ‖weightedHistoryCouple (E := E) hg_nn hg_int‖ ≤
      Real.sqrt (∫ s in Set.Ioi (0 : ℝ), g s) := by
  rw [weightedHistoryCouple]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Commutation of `weightedHistoryCouple` with a continuous linear map `L : E →L[ℝ] F` via
pointwise `L²` composition `L.compLpL 2 (weightedHistoryMeasure g)`. -/
theorem map_weightedHistoryCouple_clm [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hg_nn : ∀ s > 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (L : E →L[ℝ] F) (σ : WeightedHistorySpace g E) :
    L (weightedHistoryCouple hg_nn hg_int σ) =
      weightedHistoryCouple hg_nn hg_int (L.compLpL 2 (weightedHistoryMeasure g) σ) := by
  rw [weightedHistoryCouple_apply, weightedHistoryCouple_apply,
    ← L.integral_comp_comm (integrableOn_smul_weightedHistorySpace hg_nn hg_int σ)]
  have hcongr := weightedHistoryMeasure_ae_mul_congr hg_int.aestronglyMeasurable hg_nn
    (L.coeFn_compLpL σ) (fun s x ↦ g s • x) (fun s _ h0 ↦ by simp [h0])
  exact integral_congr_ae
    (hcongr.mono fun s hs ↦ by simpa only [Function.comp_apply, map_smul] using hs.symm)

/-- Integral form of commutation of `weightedHistoryCouple` with a continuous linear map. -/
theorem map_weightedHistoryCouple_clm_eq_integral [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hg_nn : ∀ s > 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (L : E →L[ℝ] F) (σ : WeightedHistorySpace g E) :
    L (weightedHistoryCouple hg_nn hg_int σ) = ∫ s in Set.Ioi (0 : ℝ), g s • L (σ s) := by
  rw [weightedHistoryCouple_apply,
    ← L.integral_comp_comm (integrableOn_smul_weightedHistorySpace hg_nn hg_int σ)]
  simp only [map_smul]

end NormedSpace

section InnerProduct

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space adjointness between `weightedHistoryCouple` and `weightedHistoryConst`. -/
theorem inner_weightedHistoryCouple_left (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (σ : WeightedHistorySpace g E) (v : E) :
    ⟪weightedHistoryCouple hg_nn hg_int σ, v⟫_ℝ =
      ⟪σ, weightedHistoryConst hg_nn hg_int v⟫_ℝ := by
  rw [weightedHistoryCouple_apply,
    inner_weightedHistorySpace_eq hg_int.aestronglyMeasurable hg_nn, real_inner_comm]
  change (innerSL ℝ v) (∫ s in Set.Ioi (0 : ℝ), g s • σ s) = _
  rw [← (innerSL ℝ v).integral_comp_comm (integrableOn_smul_weightedHistorySpace hg_nn hg_int σ)]
  have hcongr := weightedHistoryMeasure_ae_mul_congr hg_int.aestronglyMeasurable hg_nn
    (coeFn_weightedHistoryConst hg_nn hg_int v) (fun s x ↦ g s * ⟪σ s, x⟫_ℝ)
    (fun s _ h0 ↦ by simp [h0])
  refine integral_congr_ae (hcongr.mono fun s hs ↦ ?_)
  dsimp only [Function.comp_apply] at hs ⊢
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (σ s) v, hs]

/-- The Hilbert-space adjoint of `weightedHistoryCouple` is `weightedHistoryConst`. -/
@[simp]
theorem adjoint_weightedHistoryCouple (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    ContinuousLinearMap.adjoint (weightedHistoryCouple (E := E) hg_nn hg_int) =
      weightedHistoryConst hg_nn hg_int := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v σ
  rw [real_inner_comm, ← inner_weightedHistoryCouple_left hg_nn hg_int σ v, real_inner_comm]

/-- The Hilbert-space adjoint of `weightedHistoryConst` is `weightedHistoryCouple`. -/
@[simp]
theorem adjoint_weightedHistoryConst (hg_nn : ∀ s > 0, 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    ContinuousLinearMap.adjoint (weightedHistoryConst (E := E) hg_nn hg_int) =
      weightedHistoryCouple hg_nn hg_int := by
  rw [← adjoint_weightedHistoryCouple hg_nn hg_int, ContinuousLinearMap.adjoint_adjoint]

end InnerProduct

end ConstAndCouple

/-! ### 2. Weighted right-shift semigroup, exponential stability, and dissipativity -/

section ShiftSemigroup

variable {g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]

private def historyShiftRaw (t : ℝ≥0) (f : ℝ → E) (s : ℝ) : E :=
  if (t : ℝ) < s then f (s - t) else 0

private lemma measurePreserving_sub_Ioi (t : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - t)
      (volume.restrict (Set.Ioi t)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpre : (fun s : ℝ ↦ s - t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi t := by ext s; simp
  rw [← hpre]
  exact (measurePreserving_sub_right volume t).restrict_preimage_emb
    (MeasurableEquiv.subRight t).measurableEmbedding (Set.Ioi (0 : ℝ))

private lemma historyShiftRaw_congr_ae {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) {f₁ f₂ : ℝ → E} (h : f₁ =ᵐ[weightedHistoryMeasure g] f₂) :
    historyShiftRaw t f₁ =ᵐ[weightedHistoryMeasure g] historyShiftRaw t f₂ := by
  rw [EventuallyEq, weightedHistoryMeasure_def,
    ae_withDensity_iff' hg_meas.aemeasurable.ennreal_ofReal] at h ⊢
  have hcomp : ∀ᵐ s ∂volume.restrict (Set.Ioi (t : ℝ)),
      ENNReal.ofReal (g (s - t)) ≠ 0 → f₁ (s - t) = f₂ (s - t) :=
    (measurePreserving_sub_Ioi (t : ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hcomp)] with s _ hsub hgs
  dsimp only [historyShiftRaw]
  split_ifs with hlt
  · have hpos_s : 0 < g s := by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hgs
    have hdec := hg_decay (s - t) (sub_pos.mpr hlt).le (t : ℝ) t.coe_nonneg
    rw [sub_add_cancel] at hdec
    have hpos_sub : 0 < g (s - t) := by
      by_contra hle
      rw [not_lt] at hle
      rw [le_antisymm hle (hg_nn _ (sub_pos.mpr hlt).le), mul_zero] at hdec
      exact hpos_s.not_ge hdec
    exact hsub hlt (ENNReal.ofReal_pos.mpr hpos_sub).ne'
  · rfl

private lemma aestronglyMeasurable_historyShiftRaw {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    AEStronglyMeasurable (historyShiftRaw t σ) (weightedHistoryMeasure g) := by
  let σm : ℝ → E := (Lp.aestronglyMeasurable σ).mk σ
  have hsm : StronglyMeasurable (historyShiftRaw t σm) :=
    StronglyMeasurable.ite (measurableSet_lt measurable_const measurable_id)
      ((Lp.aestronglyMeasurable σ).stronglyMeasurable_mk.comp_measurable
        (measurable_id.sub measurable_const))
      stronglyMeasurable_const
  exact hsm.aestronglyMeasurable.congr
    (historyShiftRaw_congr_ae hg_meas hg_nn hg_decay t
      (Lp.aestronglyMeasurable σ).ae_eq_mk.symm)

private lemma eLpNorm_historyShiftRaw_le {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    eLpNorm (historyShiftRaw t σ) 2 (weightedHistoryMeasure g) ≤
      ENNReal.ofReal (Real.exp (-(lam / 2) * (t : ℝ))) *
        eLpNorm σ 2 (weightedHistoryMeasure g) := by
  have hae := aestronglyMeasurable_historyShiftRaw hg_meas hg_nn hg_decay t σ
  have h_eLp : ∀ (f : ℝ → E) (μ : Measure ℝ), AEStronglyMeasurable f μ →
      eLpNorm f 2 μ = (∫⁻ s, (‖f s‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun f μ hf ↦ by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, eLpNorm']; simp
  rw [h_eLp _ _ hae, h_eLp _ _ (Lp.aestronglyMeasurable σ)]
  have hlin : ∫⁻ s, (‖historyShiftRaw t σ s‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g ≤
      ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) *
        ∫⁻ u, (‖σ u‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g := by
    rw [lintegral_weightedHistory_eq hg_meas (hae.eNorm.pow_const _),
      lintegral_weightedHistory_eq hg_meas ((Lp.aestronglyMeasurable σ).eNorm.pow_const _)]
    have hbd : ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (g s) * (‖historyShiftRaw t σ s‖ₑ) ^ (2 : ℝ) ≤
        ∫⁻ s in Set.Ioi (t : ℝ), ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) *
          (ENNReal.ofReal (g (s - t)) * (‖σ (s - t)‖ₑ) ^ (2 : ℝ)) := by
      rw [← lintegral_indicator (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))),
        ← lintegral_indicator (measurableSet_Ioi : MeasurableSet (Set.Ioi (t : ℝ)))]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : (0 : ℝ) < s
      · rw [Set.indicator_of_mem hs]
        dsimp only [historyShiftRaw]
        by_cases hlt : (t : ℝ) < s
        · simp only [hlt, ↓reduceIte]
          rw [Set.indicator_of_mem (show s ∈ Set.Ioi (t : ℝ) from hlt)]
          have hdec := hg_decay (s - t) (sub_pos.mpr hlt).le (t : ℝ) t.coe_nonneg
          rw [sub_add_cancel] at hdec
          have hmul : ENNReal.ofReal (g s) ≤
              ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) * ENNReal.ofReal (g (s - t)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal hdec
          rw [← mul_assoc]
          gcongr
        · simp only [hlt, ↓reduceIte, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos, mul_zero]
          exact zero_le
      · rw [Set.indicator_of_notMem hs]; exact zero_le
    refine hbd.trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact (measurePreserving_sub_Ioi (t : ℝ)).lintegral_comp_emb
      (MeasurableEquiv.subRight (t : ℝ)).measurableEmbedding
      (fun s ↦ ENNReal.ofReal (g s) * (‖σ s‖ₑ) ^ (2 : ℝ))
  calc (∫⁻ s, (‖historyShiftRaw t σ s‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) *
          ∫⁻ u, (‖σ u‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) ^ (1 / 2 : ℝ) *
          (∫⁻ u, (‖σ u‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.exp (-(lam / 2) * (t : ℝ))) *
          (∫⁻ u, (‖σ u‖ₑ) ^ (2 : ℝ) ∂weightedHistoryMeasure g) ^ (1 / 2 : ℝ) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
        congr 2; ring

private lemma memLp_historyShiftRaw {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    MemLp (historyShiftRaw t σ) 2 (weightedHistoryMeasure g) :=
  (eLpNorm_historyShiftRaw_le hg_meas hg_nn hg_decay t σ).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top σ)))

section NormedSpaceShift

variable [NormedSpace ℝ E]

private def historyShiftOp {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) : WeightedHistorySpace g E →L[ℝ] WeightedHistorySpace g E :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ (memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ).toLp
        (historyShiftRaw t σ)
      map_add' := fun σ₁ σ₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t
            (σ₁ + σ₂)),
          Lp.coeFn_add ((memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ₁).toLp _)
            ((memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ₂).toLp _),
          MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ₁),
          MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ₂),
          historyShiftRaw_congr_ae hg_meas hg_nn hg_decay t (Lp.coeFn_add σ₁ σ₂)]
          with s h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2; rw [h1, h2, h3, h4, h5]
        dsimp only [historyShiftRaw]; split_ifs <;> simp
      map_smul' := fun r σ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t (r • σ)),
          Lp.coeFn_smul r ((memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ).toLp _),
          MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ),
          historyShiftRaw_congr_ae hg_meas hg_nn hg_decay t (Lp.coeFn_smul r σ)]
          with s h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 ⊢; rw [h1, h2, h3, h4]
        dsimp only [historyShiftRaw]; split_ifs <;> simp }
    (Real.exp (-(lam / 2) * (t : ℝ)))
    (fun σ ↦ by
      change ‖(memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top σ))
        (eLpNorm_historyShiftRaw_le hg_meas hg_nn hg_decay t σ))

private lemma coeFn_historyShiftOp {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    (historyShiftOp hg_meas hg_nn hg_decay t σ : ℝ → E) =ᵐ[weightedHistoryMeasure g]
      historyShiftRaw t σ :=
  MemLp.coeFn_toLp (memLp_historyShiftRaw hg_meas hg_nn hg_decay t σ)

private lemma historyShiftOp_zero {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s) :
    historyShiftOp (E := E) hg_meas hg_nn hg_decay 0 =
      ContinuousLinearMap.id ℝ (WeightedHistorySpace g E) := by
  apply ContinuousLinearMap.ext; intro σ; apply Lp.ext
  filter_upwards [coeFn_historyShiftOp hg_meas hg_nn hg_decay 0 σ,
    ae_weightedHistoryMeasure_of_ae_Ioi (g := g) (ae_restrict_mem measurableSet_Ioi)]
    with s hs hpos
  simp [hs, historyShiftRaw, Set.mem_Ioi.mp hpos]

private lemma historyShiftOp_add {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    (s t : ℝ≥0) :
    historyShiftOp (E := E) hg_meas hg_nn hg_decay (s + t) =
      (historyShiftOp hg_meas hg_nn hg_decay s).comp
        (historyShiftOp hg_meas hg_nn hg_decay t) := by
  apply ContinuousLinearMap.ext; intro σ; apply Lp.ext
  filter_upwards [coeFn_historyShiftOp hg_meas hg_nn hg_decay (s + t) σ,
    coeFn_historyShiftOp hg_meas hg_nn hg_decay s (historyShiftOp hg_meas hg_nn hg_decay t σ),
    historyShiftRaw_congr_ae hg_meas hg_nn hg_decay s
      (coeFn_historyShiftOp hg_meas hg_nn hg_decay t σ)] with u h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h2 ⊢; rw [h1, h2, h3]
  dsimp only [historyShiftRaw]
  by_cases hs : (s : ℝ) < u
  · by_cases ht : (t : ℝ) < u - s
    · simp [hs, ht, show (s : ℝ) + t < u by linarith, sub_sub]
    · simp [hs, ht, show ¬ (s : ℝ) + t < u by linarith]
  · simp [hs, show ¬ (s : ℝ) + t < u by linarith [t.coe_nonneg]]

private lemma dense_compactSupport_continuous_weightedHistory
    (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    Dense {σ : WeightedHistorySpace g E |
      ∃ φ : ℝ → E, HasCompactSupport φ ∧ Continuous φ ∧
        (σ : ℝ → E) =ᵐ[weightedHistoryMeasure g] φ} := by
  have : IsFiniteMeasure (weightedHistoryMeasure g) := isFiniteMeasure_weightedHistoryMeasure hg_int
  rw [Metric.dense_iff]; intro σ ε hε
  obtain ⟨φ, hφsupp, hφeLp, hφcont, hφmem⟩ :=
    (Lp.memLp σ).exists_hasCompactSupport_eLpNorm_sub_le (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
      (ε := ENNReal.ofReal (ε / 2))
  refine ⟨hφmem.toLp φ, ?_, ⟨φ, hφsupp, hφcont, MemLp.coeFn_toLp hφmem⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, Lp.norm_def]
  have hsub : ((σ - hφmem.toLp φ : WeightedHistorySpace g E) : ℝ → E) =ᵐ[
      weightedHistoryMeasure g] (σ : ℝ → E) - φ := by
    filter_upwards [Lp.coeFn_sub σ (hφmem.toLp φ), MemLp.coeFn_toLp hφmem] with s h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  rw [eLpNorm_congr_ae hsub]
  have hle : (eLpNorm ((σ : ℝ → E) - φ) 2 (weightedHistoryMeasure g)).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hφeLp).trans_eq (ENNReal.toReal_ofReal (by linarith))
  linarith

private lemma historyShiftOp_continuousAt_zero_of_compactSupport {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)
    {σ : WeightedHistorySpace g E} {φ : ℝ → E}
    (hφsupp : HasCompactSupport φ) (hφcont : Continuous φ)
    (hσφ : (σ : ℝ → E) =ᵐ[weightedHistoryMeasure g] φ) :
    ContinuousAt (fun t : ℝ≥0 ↦ historyShiftOp hg_meas hg_nn hg_decay t σ) 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M, hM⟩ := hφsupp.exists_bound_of_continuous hφcont
  set G : ℝ := ∫ s in Set.Ioi (0 : ℝ), g s
  have hG_nn : 0 ≤ G := setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hg_nn s hs.le
  set η : ℝ := ε / (2 * Real.sqrt (G + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    (hφsupp.uniformContinuous_of_continuous hφcont) η hη_pos
  have hg0 : 0 ≤ g 0 := hg_nn 0 le_rfl
  set δ₂ : ℝ := ε ^ 2 / (4 * (g 0 * M ^ 2 + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun {t} ht ↦ ?_⟩
  rw [historyShiftOp_zero, ContinuousLinearMap.id_apply, dist_eq_norm]
  have ht_lt : (t : ℝ) < min δ₁ δ₂ := by
    simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht
  have hsq : ‖historyShiftOp hg_meas hg_nn hg_decay t σ - σ‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_weightedHistorySpace_eq hg_meas (fun s hs ↦ hg_nn s hs.le)]
    have hsub := (Lp.coeFn_sub (historyShiftOp hg_meas hg_nn hg_decay t σ) σ).trans
      ((coeFn_historyShiftOp hg_meas hg_nn hg_decay t σ).sub hσφ)
    have hcongr := (historyShiftRaw_congr_ae hg_meas hg_nn hg_decay t hσφ).sub
      (EventuallyEq.rfl (f := φ))
    have hae := (weightedHistoryMeasure_ae_mul_congr hg_meas (fun s hs ↦ hg_nn s hs.le)
      (hsub.trans hcongr) (fun s x ↦ g s * ‖x‖ ^ 2) (fun s _ h0 ↦ by simp [h0])).mono
      fun s (hs : g s * ‖(historyShiftOp hg_meas hg_nn hg_decay t σ - σ) s‖ ^ 2 =
        g s * ‖historyShiftRaw t φ s - φ s‖ ^ 2) ↦ hs
    have hg_Ioc : IntegrableOn (fun s ↦ g s * M ^ 2) (Set.Ioc 0 (t : ℝ)) volume :=
      (hg_int.mono_set (fun _ (hs : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hs.1)).mul_const (M ^ 2)
    have hsplit_int : IntegrableOn (fun s ↦ g s * η ^ 2) (Set.Ioi (0 : ℝ)) volume :=
      hg_int.mul_const (η ^ 2)
    have h_ind_int : IntegrableOn ((Set.Ioc 0 (t : ℝ)).indicator (fun s ↦ g s * M ^ 2))
        (Set.Ioi (0 : ℝ)) volume := by
      change Integrable ((Set.Ioc 0 (t : ℝ)).indicator (fun s ↦ g s * M ^ 2))
        (volume.restrict (Set.Ioi (0 : ℝ)))
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact hg_Ioc.mono_measure Measure.restrict_le_self
    have hlhs_int := integrableOn_mul_norm_sq_weightedHistorySpace hg_meas
      (fun s hs ↦ hg_nn s hs.le) (historyShiftOp hg_meas hg_nn hg_decay t σ - σ)
    rw [integral_congr_ae hae]
    calc ∫ s in Set.Ioi (0 : ℝ), g s * ‖historyShiftRaw t φ s - φ s‖ ^ 2
        ≤ ∫ s in Set.Ioi (0 : ℝ),
            ((Set.Ioc 0 (t : ℝ)).indicator (fun s ↦ g s * M ^ 2) s + g s * η ^ 2) := by
          refine setIntegral_mono_on (hlhs_int.congr hae) (h_ind_int.add hsplit_int)
            measurableSet_Ioi fun s hs ↦ ?_
          have hgs := hg_nn s hs.le
          dsimp only [historyShiftRaw]
          split_ifs with hlt
          · have hdist : dist (s - (t : ℝ)) s < δ₁ := by
              simpa [Real.dist_eq, abs_of_nonneg t.coe_nonneg] using
                ht_lt.trans_le (min_le_left _ _)
            have hnorm_sq : ‖φ (s - t) - φ s‖ ^ 2 ≤ η ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using (hδ₁ hdist).le) 2
            have hind_nn : 0 ≤ (Set.Ioc 0 (t : ℝ)).indicator (fun s ↦ g s * M ^ 2) s :=
              Set.indicator_nonneg (fun u (hu : u ∈ Set.Ioc 0 (t : ℝ)) ↦
                mul_nonneg (hg_nn u hu.1.le) (sq_nonneg M)) s
            nlinarith [mul_le_mul_of_nonneg_left hnorm_sq hgs]
          · have hmem : s ∈ Set.Ioc 0 (t : ℝ) := ⟨hs, not_lt.mp hlt⟩
            have hnorm_sq : ‖0 - φ s‖ ^ 2 ≤ M ^ 2 := by
              rw [zero_sub, norm_neg]; exact pow_le_pow_left₀ (norm_nonneg _) (hM s) 2
            rw [Set.indicator_of_mem hmem]
            nlinarith [mul_le_mul_of_nonneg_left hnorm_sq hgs, mul_nonneg hgs (sq_nonneg η)]
      _ = (∫ s in Set.Ioc 0 (t : ℝ), g s * M ^ 2) + ∫ s in Set.Ioi (0 : ℝ), g s * η ^ 2 := by
          rw [integral_add h_ind_int hsplit_int, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_self_of_subset_left (fun _ (hs : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hs.1)]
      _ ≤ (∫ _ in Set.Ioc 0 (t : ℝ), g 0 * M ^ 2) + G * η ^ 2 := by
          refine add_le_add ?_ (by rw [integral_mul_const])
          refine setIntegral_mono_on hg_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s hs ↦ ?_
          have hdec : g s ≤ g 0 := by
            simpa only [zero_add] using
              (hg_decay 0 le_rfl s hs.1.le).trans (mul_le_of_le_one_left (hg_nn 0 le_rfl)
                (Real.exp_le_one_iff.mpr
                  (by rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam hs.1.le)))
          exact mul_le_mul_of_nonneg_right hdec (sq_nonneg M)
      _ = (t : ℝ) * (g 0 * M ^ 2) + G * (ε ^ 2 / (4 * (G + 1))) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul]
          dsimp only [η]
          rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), show (2 : ℝ) ^ 2 = 4 by norm_num]
      _ < ε ^ 2 := by
          have h1 : (t : ℝ) * (g 0 * M ^ 2) ≤ (t : ℝ) * (g 0 * M ^ 2 + 1) := by gcongr; linarith
          have h2 : (t : ℝ) * (g 0 * M ^ 2 + 1) < δ₂ * (g 0 * M ^ 2 + 1) :=
            mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) (by positivity)
          have h3 : δ₂ * (g 0 * M ^ 2 + 1) = ε ^ 2 / 4 := by
            dsimp only [δ₂]; field_simp [show (g 0 * M ^ 2 + 1 : ℝ) ≠ 0 by positivity]
          have h4 : G * (ε ^ 2 / (4 * (G + 1))) ≤ ε ^ 2 / 4 := by
            rw [show G * (ε ^ 2 / (4 * (G + 1))) = (G / (G + 1)) * (ε ^ 2 / 4) by field_simp]
            exact mul_le_of_le_one_left (by positivity)
              ((div_le_one (by linarith)).mpr (by linarith))
          nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (historyShiftOp hg_meas hg_nn hg_decay t σ - σ)]

/-- **Weighted right-shift (inflow history transport) $C_0$-semigroup** on
`WeightedHistorySpace g E`, acting a.e. by `σ_t(s) = if t < s then σ (s - t) else 0`. -/
def weightedHistoryShiftSemigroup {lam : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hlam : 0 ≤ lam)
    (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s) :
    StronglyContinuousSemigroup (WeightedHistorySpace g E) :=
  StronglyContinuousSemigroup.ofDense (historyShiftOp hg_meas hg_nn hg_decay)
    (historyShiftOp_zero hg_meas hg_nn hg_decay)
    (historyShiftOp_add hg_meas hg_nn hg_decay)
    ⟨1, zero_lt_one, 1, fun t _ ↦
      (LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _).trans
        (Real.exp_le_one_iff.mpr (by
          rw [neg_mul, neg_nonpos]; exact mul_nonneg (div_nonneg hlam zero_le_two) t.coe_nonneg))⟩
    (dense_compactSupport_continuous_weightedHistory hg_int)
    (fun _ ⟨_, hφsupp, hφcont, hσφ⟩ ↦
      historyShiftOp_continuousAt_zero_of_compactSupport hg_meas hg_nn hg_int hlam hg_decay
        hφsupp hφcont hσφ)

section ShiftProperties

variable {lam : ℝ}
  (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
  (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
  (hlam : 0 ≤ lam)
  (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)

/-- Pointwise a.e. action of `weightedHistoryShiftSemigroup` wrt `weightedHistoryMeasure g`. -/
theorem coeFn_weightedHistoryShiftSemigroup (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay t σ : ℝ → E) =ᵐ[
      weightedHistoryMeasure g] fun s ↦ if (t : ℝ) < s then σ (s - t) else 0 := by
  rw [weightedHistoryShiftSemigroup, StronglyContinuousSemigroup.ofDense_apply]
  exact coeFn_historyShiftOp hg_meas hg_nn hg_decay t σ

/-- Pointwise a.e. action of `realOperator` for `weightedHistoryShiftSemigroup` at `t ≥ 0`. -/
theorem coeFn_weightedHistoryShiftSemigroup_realOperator {t : ℝ} (ht : 0 ≤ t)
    (σ : WeightedHistorySpace g E) :
    ((weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).realOperator t σ :
      ℝ → E) =ᵐ[weightedHistoryMeasure g] fun s ↦ if t < s then σ (s - t) else 0 := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  filter_upwards [coeFn_weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay
    t.toNNReal σ] with s hs
  simpa only [Real.coe_toNNReal t ht] using hs

/-- Pointwise a.e. action on `(0, ∞)` wrt Lebesgue measure when `g > 0` on `(0, ∞)`. -/
theorem coeFn_weightedHistoryShiftSemigroup_ae_Ioi (hg_pos : ∀ s > 0, 0 < g s) (t : ℝ≥0)
    (σ : WeightedHistorySpace g E) :
    (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay t σ : ℝ → E) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦ if (t : ℝ) < s then σ (s - t) else 0 :=
  ae_Ioi_of_ae_weightedHistoryMeasure hg_meas hg_pos
    (coeFn_weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay t σ)

/-- Operator norm bound `‖S(t)‖ ≤ Real.exp (-(lam / 2) * t)` for `weightedHistoryShiftSemigroup`. -/
theorem opNorm_weightedHistoryShiftSemigroup_le (t : ℝ≥0) :
    ‖weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay t‖ ≤
      Real.exp (-(lam / 2) * (t : ℝ)) := by
  rw [weightedHistoryShiftSemigroup, StronglyContinuousSemigroup.ofDense_apply, historyShiftOp]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

/-- Vector norm exponential decay `‖S(t) σ‖ ≤ Real.exp (-(lam / 2) * t) * ‖σ‖`. -/
theorem norm_weightedHistoryShiftSemigroup_le (t : ℝ≥0) (σ : WeightedHistorySpace g E) :
    ‖weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay t σ‖ ≤
      Real.exp (-(lam / 2) * (t : ℝ)) * ‖σ‖ :=
  ((weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay t).le_opNorm σ).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_weightedHistoryShiftSemigroup_le hg_meas hg_nn hg_int hlam hg_decay t)
      (norm_nonneg σ))

/-- `weightedHistoryShiftSemigroup` satisfies the exponential growth bound `(-(lam / 2), 1)`. -/
theorem hasGrowthBound_weightedHistoryShiftSemigroup :
    (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay).HasGrowthBound
      (-(lam / 2)) 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, one_mul]
    exact (opNorm_weightedHistoryShiftSemigroup_le hg_meas hg_nn hg_int hlam hg_decay
      t.toNNReal).trans_eq (by rw [Real.coe_toNNReal t ht])

/-- Exponentially rescaled contraction semigroup `(S.expShift (-(lam / 2)))` associated to
`weightedHistoryShiftSemigroup`. -/
def weightedHistoryShiftExpShiftContraction : ContractionSemigroup (WeightedHistorySpace g E) :=
  (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).expShiftContraction
    (-(lam / 2))
    (hasGrowthBound_weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay)

/-- Underlying `C₀`-semigroup of `weightedHistoryShiftExpShiftContraction`. -/
@[simp]
theorem weightedHistoryShiftExpShiftContraction_toStronglyContinuousSemigroup :
    (weightedHistoryShiftExpShiftContraction (E := E) hg_meas hg_nn hg_int hlam
      hg_decay).toStronglyContinuousSemigroup =
      (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).expShift (-(lam / 2)) := by
  rw [weightedHistoryShiftExpShiftContraction,
    StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup]

/-- Uniform exponential stability of `weightedHistoryShiftSemigroup` when `0 < lam`. -/
theorem isUniformlyExponentiallyStable_weightedHistoryShiftSemigroup (hlam_pos : 0 < lam) :
    (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
      hg_decay).IsUniformlyExponentiallyStable :=
  (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff _).mpr
    ⟨lam / 2, half_pos hlam_pos, 1,
      hasGrowthBound_weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay⟩

/-- Every `μ > -(lam / 2)` belongs to the resolvent set of the generator of
`weightedHistoryShiftSemigroup`. -/
theorem mem_resolventSet_generator_weightedHistoryShiftSemigroup [CompleteSpace E]
    {μ : ℝ} (hμ : -(lam / 2) < μ) :
    μ ∈ LinearPMap.resolventSet
      (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay).generator :=
  (weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).mem_resolventSet_generator
    (hasGrowthBound_weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay) hμ

end ShiftProperties

end NormedSpaceShift

section InnerProductShift

private lemma linearPMap_apply_eq_of_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : A.domain} {y : B.domain} (hxy : (x : X) = y) :
    A x = B y := by
  subst h; exact congrArg A (Subtype.ext hxy)

variable [InnerProductSpace ℝ E] {lam : ℝ}
  (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
  (hg_nn : ∀ s ≥ 0, 0 ≤ g s) (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
  (hlam : 0 ≤ lam)
  (hg_decay : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) ≤ Real.exp (-lam * t) * g s)

/-- Generator dissipativity / monotonicity: for every `σ` in the domain of `S.generator`,
`⟪S.generator σ, σ⟫_ℝ ≤ -(lam / 2) * ‖σ‖ ^ 2`. -/
theorem inner_generator_weightedHistoryShiftSemigroup_le
    (σ : (weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam
      hg_decay).generator.domain) :
    ⟪(weightedHistoryShiftSemigroup hg_meas hg_nn hg_int hlam hg_decay).generator σ,
      (σ : WeightedHistorySpace g E)⟫_ℝ ≤
      -(lam / 2) * ‖(σ : WeightedHistorySpace g E)‖ ^ 2 := by
  let S := weightedHistoryShiftSemigroup (E := E) hg_meas hg_nn hg_int hlam hg_decay
  let C := weightedHistoryShiftExpShiftContraction (E := E) hg_meas hg_nn hg_int hlam hg_decay
  have hgen : C.toStronglyContinuousSemigroup.generator =
      LinearPMap.subScalar S.generator (-(lam / 2)) := by
    rw [weightedHistoryShiftExpShiftContraction_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.generator_expShift]
  have hmem : (σ : WeightedHistorySpace g E) ∈
      C.toStronglyContinuousSemigroup.generator.domain := by
    rw [hgen, LinearPMap.subScalar_domain]; exact σ.2
  have hnonpos := C.real_inner_generator_nonpos ⟨(σ : WeightedHistorySpace g E), hmem⟩
  have hcongr := linearPMap_apply_eq_of_eq hgen
    (x := ⟨(σ : WeightedHistorySpace g E), hmem⟩)
    (y := ⟨(σ : WeightedHistorySpace g E), by rw [LinearPMap.subScalar_domain]; exact σ.2⟩) rfl
  have hsub : C.toStronglyContinuousSemigroup.generator ⟨(σ : WeightedHistorySpace g E), hmem⟩ =
      S.generator σ + (lam / 2) • (σ : WeightedHistorySpace g E) := by
    rw [hcongr, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonpos
  linarith

end InnerProductShift

end ShiftSemigroup

end PaperLib.Semigroups.WeightedHistory

end
