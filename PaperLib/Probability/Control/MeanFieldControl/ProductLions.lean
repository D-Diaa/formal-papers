module

public import PaperLib.Probability.Control.MeanFieldControl.IntegralFunctional
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Lions Differential Calculus on Product Measures and Second Moments

Lions calculus (`PaperLib.Probability.Control.MeanFieldControl.LionsCalculus`) for the second
moment and $n$-fold product-measure functionals on `TauCeti.WassersteinSpace 2 E`:
`wassersteinMomentSq` ($C^2$, $C^{1,2}$, local-boundedness sharpness), `wassersteinPiIntegral`
($W_1$/$W_2$ Lipschitz stability), Lions $C^1$, $C^2$, $C^{1,2}_b$, and
$C^{1,2}_{\mathrm{b,loc}}$ regularity via `Function.update`, and witnesses.

## Main declarations
- `wassersteinMomentSq`, `isLionsC2On_wassersteinMomentSq`, `isLionsTimeC12On_wassersteinMomentSq`,
  `not_isLionsTimeC12LocOn_wassersteinMomentSq`.
- `wassersteinPiIntegral`, `abs_wassersteinPiIntegral_sub_le_wassersteinEDist_one`,
  `abs_wassersteinPiIntegral_sub_le_wassersteinSpace_two`.
- `isLionsC1On_wassersteinPiIntegral`, `isLionsC2On_wassersteinPiIntegral`,
  `isLionsTimeC12BddOn_wassersteinPiIntegral`, `isLionsTimeC12LocOn_wassersteinPiIntegral`.
- `isLionsC2On_sin_prod`, `isLionsTimeC12BddOn_cos_sin_prod`,
  `not_hasLionsDerivOnSpace_wassersteinPiIntegral_abs`.

## References
- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I*,
  Springer, 2018 (doi:10.1007/978-3-319-58920-6).
- R. Buckdahn, J. Li, S. Peng, and C. Rainer, *Ann. Probab.* 45(2):824–878, 2017
  (doi:10.1214/15-aop1076).
- R. Carmona and F. Delarue, *Ann. Probab.* 43(5):2647–2700, 2015 (doi:10.1214/14-aop946).
-/

public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "P₂(" d ")" => TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))
local notation "M(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation "μΠ(" d ", " n ", " μ ")" =>
  Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E(d)) : Measure E(d))

/-! ### Second-moment functional and Lions `C²` regularity -/

section SecondMoment
section General

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The second moment $M_2(\mu) = \int_E \|x\|^2\,\mathrm{d}\mu$ on `WassersteinSpace 2 E`. -/
@[expose] def wassersteinMomentSq (μ : TauCeti.WassersteinSpace 2 E) : ℝ :=
  wassersteinIntegral μ (fun x ↦ ‖x‖ ^ 2)

theorem wassersteinMomentSq_def (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinMomentSq μ = wassersteinIntegral μ (fun x ↦ ‖x‖ ^ 2) := rfl

theorem wassersteinMomentSq_apply (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinMomentSq μ = wassersteinIntegral μ (fun x ↦ ‖x‖ ^ 2) := rfl

/-- The second moment functional `wassersteinMomentSq μ` is nonnegative. -/
theorem wassersteinMomentSq_nonneg (μ : TauCeti.WassersteinSpace 2 E) :
    0 ≤ wassersteinMomentSq μ := integral_nonneg fun _ ↦ sq_nonneg _

/-- The second moment of a Dirac mass `wassersteinDirac x` equals `‖x‖ ^ 2`. -/
@[grind =] theorem wassersteinMomentSq_dirac [BorelSpace E] (x : E) :
    wassersteinMomentSq (wassersteinDirac x) = ‖x‖ ^ 2 := by
  rw [wassersteinMomentSq_apply, wassersteinIntegral_dirac]
end General

/-- **Second-moment Lions $C^2$ regularity**: $M_2(\mu) = \int \|x\|^2\,\mathrm{d}\mu$ has
$\partial_\mu M_2(\mu; x) = 2x$, $\partial_x \partial_\mu M_2 = 2I_d$, $\partial_\mu^2 M_2 = 0$. -/
theorem isLionsC2On_wassersteinMomentSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} : IsLionsC2On P (wassersteinMomentSq (E := E(d)))
      (fun _ x ↦ (2 : ℝ) • x) (fun _ _ ↦ (2 : ℝ) • (1 : M(d))) (fun _ _ _ ↦ 0) := by
  have hφ : ∀ x : E(d), HasFDerivAt (fun y : E(d) ↦ ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
    intro x; rw [hasFDerivAt_iff_isLittleO_nhds_zero, show
      (fun h : E(d) ↦ ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - innerSL ℝ ((2 : ℝ) • x) h) = fun h ↦ ‖h‖ ^ 2 by
      ext h; rw [norm_add_sq_real, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
      ring, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E(d)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hlin : (Matrix.toEuclideanLin ((2 : ℝ) • (1 : M(d)))).toContinuousLinearMap =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E(d) := by ext v i; simp [Matrix.toEuclideanLin]
  exact isLionsC2On_wassersteinIntegral P hφ (fun x ↦ by
      rw [hlin]; exact ((2 : ℝ) • ContinuousLinearMap.id ℝ E(d)).hasFDerivAt (x := x))
    continuous_const (M₂ := 2) fun _ ↦ by
      rw [hlin, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E(d))]

/-- **Parabolic $C^{1,2}$ regularity of the second moment** on $[0, T] \times \mathcal{P}_2$. -/
theorem isLionsTimeC12On_wassersteinMomentSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) {d : ℕ} :
    IsLionsTimeC12On P T (fun _ μ ↦ wassersteinMomentSq (E := E(d)) μ) (fun _ _ ↦ 0)
      (fun _ _ x ↦ (2 : ℝ) • x) (fun _ _ _ ↦ (2 : ℝ) • (1 : M(d))) (fun _ _ _ _ ↦ 0) := by
  have hc2 := isLionsC2On_wassersteinMomentSq P (d := d)
  exact ⟨hc2.1.1.comp continuous_snd |>.continuousOn, fun _ _ ↦ hc2,
    fun _ _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt, continuousOn_const,
    hc2.1.2.1.comp continuous_snd |>.continuousOn, hc2.2.2.2.1.comp continuous_snd |>.continuousOn,
    hc2.2.2.2.2.comp continuous_snd |>.continuousOn⟩

/-- **Sharpness for the second moment**: when `0 < d` and `0 ≤ T`, $(t, \mu) \mapsto M_2(\mu)$
fails `IsLionsTimeC12LocOn P T` because `‖(2 : ℝ) • x‖` is unbounded in `x`. -/
theorem not_isLionsTimeC12LocOn_wassersteinMomentSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (hd : 0 < d) :
    ¬ IsLionsTimeC12LocOn P T (fun _ μ ↦ wassersteinMomentSq (E := E(d)) μ) (fun _ _ ↦ 0)
      (fun _ _ x ↦ (2 : ℝ) • x) (fun _ _ _ ↦ (2 : ℝ) • (1 : M(d))) (fun _ _ _ _ ↦ 0) := by
  intro hloc; obtain ⟨U, hU, C, hC⟩ := hloc.2 (wassersteinDirac 0)
  let x : E(d) := EuclideanSpace.single ⟨0, hd⟩ (|C| + 1)
  have hbound :=
    (hC (wassersteinDirac 0) (mem_of_mem_nhds hU) 0 ⟨le_rfl, hT⟩ x 0 ⟨0, hd⟩ ⟨0, hd⟩).2.1
  have hnorm : ‖(2 : ℝ) • x‖ = 2 * (|C| + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [x, abs_of_pos (by positivity : 0 < |C| + 1)]
  linarith [hnorm ▸ hbound, le_abs_self C, abs_nonneg C]

end SecondMoment

/-! ### `n`-fold product measure functional and `W₁` stability -/

section ProductIntegral
section Basic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Expectation of `u : (Fin n → E) → ℝ` against $\mu^{\otimes n}$ for $\mu \in \mathcal{P}_2$. -/
@[expose] def wassersteinPiIntegral (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E)
    (u : (Fin n → E) → ℝ) : ℝ :=
  ∫ x, u x ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E))

theorem wassersteinPiIntegral_def (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E)
    (u : (Fin n → E) → ℝ) : wassersteinPiIntegral n μ u =
      ∫ x, u x ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) := rfl

theorem wassersteinPiIntegral_apply (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E)
    (u : (Fin n → E) → ℝ) : wassersteinPiIntegral n μ u =
      ∫ x, u x ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) := rfl

theorem wassersteinPiIntegral_zero (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E) :
    wassersteinPiIntegral n μ 0 = 0 := by simp [wassersteinPiIntegral_apply]

/-- Integrating against the $0$-fold product measure evaluates `u` at `Fin.elim0`. -/
@[grind =] theorem wassersteinPiIntegral_fin_zero (μ : TauCeti.WassersteinSpace 2 E)
    (u : (Fin 0 → E) → ℝ) : wassersteinPiIntegral 0 μ u = u Fin.elim0 := by
  rw [wassersteinPiIntegral_apply, Measure.pi_of_empty _ Fin.elim0, integral_dirac]

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (x : α) :
    Measure.pi (fun _ : ι ↦ (Measure.dirac x : Measure α)) = Measure.dirac (fun _ ↦ x) := by
  refine Measure.pi_eq (μ := fun _ : ι ↦ (Measure.dirac x : Measure α)) fun s hs ↦ ?_
  classical
  rw [Measure.dirac_apply' _ (.univ_pi hs), show ∏ i : ι, (Measure.dirac x : Measure α) (s i) =
    ∏ i : ι, (if x ∈ s i then 1 else 0) from Finset.prod_congr rfl fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i)]; by_cases hi : x ∈ s i <;> simp [hi], Finset.prod_boole]
  by_cases h : ∀ i : ι, x ∈ s i <;> simp [h]

/-- Integrating `u` against `(wassersteinDirac x)^{⊗ n}` evaluates `u` at `fun _ ↦ x`. -/
@[grind =] theorem wassersteinPiIntegral_dirac [BorelSpace E] (n : ℕ) (x : E)
    (u : (Fin n → E) → ℝ) : wassersteinPiIntegral n (wassersteinDirac x) u = u (fun _ ↦ x) := by
  simp_rw [wassersteinPiIntegral_apply, wassersteinDirac_toMeasure, measure_pi_dirac,
    integral_dirac]

/-- Pointwise congruence for `wassersteinPiIntegral`. -/
theorem wassersteinPiIntegral_congr (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E)
    {u v : (Fin n → E) → ℝ} (h : ∀ x, u x = v x) :
    wassersteinPiIntegral n μ u = wassersteinPiIntegral n μ v := integral_congr_ae (.of_forall h)

/-- Uniform bound on `|wassersteinPiIntegral n μ u|` from a uniform pointwise bound on `|u|`. -/
theorem abs_wassersteinPiIntegral_le_of_bound (n : ℕ) (μ : TauCeti.WassersteinSpace 2 E)
    {u : (Fin n → E) → ℝ} {C : ℝ} (h : ∀ x, |u x| ≤ C) : |wassersteinPiIntegral n μ u| ≤ C := by
  rw [wassersteinPiIntegral_apply]
  set μn := Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)
  by_cases hint : Integrable u μn
  · exact abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const C) h).trans_eq (by simp))
  · rw [integral_undef hint, abs_zero]; exact (abs_nonneg (u 0)).trans (h 0)

end Basic
section Stability
section Helpers

private lemma nonneg_of_pi_lipschitz {E : Type*} [NormedAddCommGroup E] [Nontrivial E] {n : ℕ}
    {u : (Fin n → E) → ℝ} {L : Fin n → ℝ}
    (hu : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, L i * ‖x i - z i‖) (i : Fin n) : 0 ≤ L i := by
  obtain ⟨e₀, e₁, hne⟩ := exists_pair_ne E
  have h0 := hu (Function.update (0 : Fin n → E) i (e₁ - e₀)) (0 : Fin n → E)
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
  simp only [Function.update_self, Pi.zero_apply, sub_zero] at h0
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0)
    (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))

private lemma continuous_of_pi_lipschitz {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {u : (Fin n → E) → ℝ} {L : Fin n → ℝ}
    (hu : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, L i * ‖x i - z i‖) : Continuous u := by
  let K : ℝ≥0 := ⟨∑ i : Fin n, |L i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun z x ↦ ?_).continuous
  rw [Real.dist_eq]; change |u z - u x| ≤ (∑ i : Fin n, |L i|) * dist z x
  exact (hu z x).trans ((Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (dist_eq_norm z x ▸ norm_le_pi_norm (z - x) i)
        (abs_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

private lemma integrable_of_pi_lipschitz [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (μ : TauCeti.WassersteinSpace 2 E) {u : (Fin n → E) → ℝ} {L : Fin n → ℝ}
    (hu : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, L i * ‖x i - z i‖) :
    Integrable u (Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) := by
  set μm : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  have h1 : Integrable (fun x : E ↦ ‖x‖) μm :=
    ((memLp_norm_of_wassersteinSpace μ).mono_exponent one_le_two).integrable le_rfl
  refine ((integrable_const |u 0|).add (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_comp_eval (μ := fun _ : Fin n ↦ μm) (i := i) h1).const_mul |L i|)).mono'
    (continuous_of_pi_lipschitz hu).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have hsub := hu x 0; simp only [Pi.zero_apply, sub_zero] at hsub
  have habs_sum : ∑ i : Fin n, L i * ‖x i‖ ≤ ∑ i : Fin n, |L i| * ‖x i‖ :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (u x) (u 0)]

private lemma measure_eq_of_subsingleton [Subsingleton E] (μ ν : TauCeti.WassersteinSpace 2 E) :
    ((μ : ProbabilityMeasure E) : Measure E) = ((ν : ProbabilityMeasure E) : Measure E) := by
  ext s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · simp [Set.eq_univ_iff_forall.2 fun y ↦ (Subsingleton.elim y x) ▸ hx]

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- **Coordinatewise $W_1$-Lipschitz stability of `wassersteinPiIntegral`**: if
`|u x - u z| ≤ ∑ i, L i * ‖x i - z i‖`, then
`|wassersteinPiIntegral n μ u - wassersteinPiIntegral n ν u| ≤ (∑ i, L i) * W₁(μ, ν)`. -/
theorem abs_wassersteinPiIntegral_sub_le_wassersteinEDist_one (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace 2 E) {u : (Fin n → E) → ℝ} {L : Fin n → ℝ}
    (hu : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, L i * ‖x i - z i‖) :
    |wassersteinPiIntegral n μ u - wassersteinPiIntegral n ν u| ≤ (∑ i : Fin n, L i) *
      (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
        ((ν : ProbabilityMeasure E) : Measure E)).toReal := by
  by_cases hE : Subsingleton E
  · have hEq := measure_eq_of_subsingleton μ ν
    rw [wassersteinPiIntegral_apply, wassersteinPiIntegral_apply, hEq, sub_self, abs_zero,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero,
      mul_zero]
  · rw [not_subsingleton_iff_nontrivial] at hE
    have hLsum_nn : 0 ≤ ∑ i : Fin n, L i := Finset.sum_nonneg fun i _ ↦ nonneg_of_pi_lipschitz hu i
    have hne1 : TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
        ((ν : ProbabilityMeasure E) : Measure E) ≠ ∞ :=
      ne_top_of_le_ne_top (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
        (TauCeti.wassersteinEDist_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _)
    have hle_of_lt : ∀ c : ℝ≥0∞, TauCeti.wassersteinEDist 1
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) < c →
        c ≠ ∞ → |wassersteinPiIntegral n μ u - wassersteinPiIntegral n ν u| ≤
          (∑ i : Fin n, L i) * c.toReal := fun c hc hc_top ↦ by
      obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hc
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      set Pπ : Measure (Fin n → E × E) := Measure.pi fun _ : Fin n ↦ π
      have hmp1 : MeasurePreserving (fun (z : Fin n → E × E) i ↦ (z i).1) Pπ
          (Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) :=
        ⟨measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i),
          (Measure.pi_map_pi (f := fun _ : Fin n ↦ (Prod.fst : E × E → E)) fun _ ↦
            measurable_fst.aemeasurable).trans (congrArg Measure.pi (funext fun _ ↦ hπ.fst_eq))⟩
      have hmp2 : MeasurePreserving (fun (z : Fin n → E × E) i ↦ (z i).2) Pπ
          (Measure.pi fun _ : Fin n ↦ ((ν : ProbabilityMeasure E) : Measure E)) :=
        ⟨measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i),
          (Measure.pi_map_pi (f := fun _ : Fin n ↦ (Prod.snd : E × E → E)) fun _ ↦
            measurable_snd.aemeasurable).trans (congrArg Measure.pi (funext fun _ ↦ hπ.snd_eq))⟩
      have hint1 : Integrable (fun z : Fin n → E × E ↦ u fun i ↦ (z i).1) Pπ :=
        hmp1.integrable_comp_of_integrable (integrable_of_pi_lipschitz μ hu)
      have hint2 : Integrable (fun z : Fin n → E × E ↦ u fun i ↦ (z i).2) Pπ :=
        hmp2.integrable_comp_of_integrable (integrable_of_pi_lipschitz ν hu)
      have hmeas_norm : AEStronglyMeasurable (fun q : E × E ↦ ‖q.1 - q.2‖) π :=
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      have hEq : eLpNorm (fun q : E × E ↦ ‖q.1 - q.2‖) 1 π =
          eLpNorm (fun q : E × E ↦ edist q.1 q.2) 1 π := eLpNorm_congr_eNorm_ae hmeas_norm
        measurable_edist.aestronglyMeasurable (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])
      have hdist_int : Integrable (fun q : E × E ↦ ‖q.1 - q.2‖) π :=
        memLp_one_iff_integrable.mp ((hEq ▸ hπlt).trans (lt_top_iff_ne_top.2 hc_top))
      have hnorm1 : ∫ q : E × E, ‖q.1 - q.2‖ ∂π =
          (eLpNorm (fun q : E × E ↦ edist q.1 q.2) 1 π).toReal := by
        rw [← hEq, eLpNorm_one_eq_lintegral_eNorm hmeas_norm,
          ← ofReal_integral_norm_eq_lintegral_eNorm hdist_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (norm_nonneg _))).symm
      have hsum_int : ∀ i : Fin n, Integrable (fun z : Fin n → E × E ↦ L i * ‖(z i).1 - (z i).2‖)
          Pπ := fun i ↦ (integrable_comp_eval (μ := fun _ : Fin n ↦ π) hdist_int).const_mul (L i)
      have hu_cont := continuous_of_pi_lipschitz hu
      rw [wassersteinPiIntegral_apply, wassersteinPiIntegral_apply, ← hmp1.map_eq, ← hmp2.map_eq,
        integral_map hmp1.measurable.aemeasurable (hmp1.map_eq.symm ▸ hu_cont.aestronglyMeasurable),
        integral_map hmp2.measurable.aemeasurable (hmp2.map_eq.symm ▸ hu_cont.aestronglyMeasurable),
        ← integral_sub hint1 hint2]
      refine (abs_integral_le_integral_abs.trans (integral_mono (hint1.sub hint2).abs
        (integrable_finsetSum Finset.univ fun i _ ↦ hsum_int i) fun _ ↦ hu _ _)).trans ?_
      rw [integral_finsetSum Finset.univ fun i _ ↦ hsum_int i,
        show (∑ i : Fin n, ∫ z, L i * ‖(z i).1 - (z i).2‖ ∂Pπ) =
          (∑ i : Fin n, L i) * (eLpNorm (fun q : E × E ↦ edist q.1 q.2) 1 π).toReal by
          rw [Finset.sum_mul, ← hnorm1]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_const_mul, integral_comp_eval (μ := fun _ : Fin n ↦ π) hmeas_norm]]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hc_top hπlt.le) hLsum_nn
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hL0 : (∑ i : Fin n, L i) = 0
    · have h0 := hle_of_lt _ (ENNReal.lt_add_right hne1 one_ne_zero)
        (ENNReal.add_ne_top.2 ⟨hne1, ENNReal.one_ne_top⟩)
      simp only [hL0, zero_mul] at h0 ⊢; linarith
    · set δ := ε / ∑ i : Fin n, L i
      have hδpos : 0 < δ := div_pos hε (lt_of_le_of_ne hLsum_nn (Ne.symm hL0))
      have h := hle_of_lt _ (ENNReal.lt_add_right hne1 (ENNReal.ofReal_pos.2 hδpos).ne')
        (ENNReal.add_ne_top.2 ⟨hne1, ENNReal.ofReal_ne_top (r := δ)⟩)
      rw [ENNReal.toReal_add hne1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδpos.le] at h
      exact h.trans_eq (by rw [mul_add, mul_div_cancel₀ _ hL0])

/-- **Coordinatewise $W_2$-Lipschitz stability of `wassersteinPiIntegral`**: since $W_1 \le W_2$,
any coordinatewise Lipschitz `u` yields a `(∑ i, L i)`-Lipschitz functional on $\mathcal{P}_2$. -/
theorem abs_wassersteinPiIntegral_sub_le_wassersteinSpace_two [CompleteSpace E] (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace 2 E) {u : (Fin n → E) → ℝ} {L : Fin n → ℝ}
    (hu : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, L i * ‖x i - z i‖) :
    |wassersteinPiIntegral n μ u - wassersteinPiIntegral n ν u| ≤
      (∑ i : Fin n, L i) * dist μ ν := by
  by_cases hLsum : 0 ≤ ∑ i : Fin n, L i
  · refine (abs_wassersteinPiIntegral_sub_le_wassersteinEDist_one n μ ν hu).trans
      (mul_le_mul_of_nonneg_left ?_ hLsum)
    rw [TauCeti.WassersteinSpace.dist_def]
    exact ENNReal.toReal_mono
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
      (TauCeti.wassersteinEDist_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _)
  · have hE : Subsingleton E := by
      by_contra hns; rw [not_subsingleton_iff_nontrivial] at hns
      exact hLsum (Finset.sum_nonneg fun i _ ↦ nonneg_of_pi_lipschitz hu i)
    have hEq := measure_eq_of_subsingleton μ ν
    rw [wassersteinPiIntegral_apply, wassersteinPiIntegral_apply, hEq, sub_self, abs_zero,
      TauCeti.WassersteinSpace.dist_def, hEq,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero,
      mul_zero]

end Stability
end ProductIntegral

/-! ### Lions `C¹`, `C²`, and `C^{1,2}_b` regularity of `n`-fold product functionals -/

section ProductLions
section Helpers

private lemma measurePreserving_pi_update {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → Ω) × Ω ↦ Function.update p.1 i p.2)
      ((Measure.pi fun _ : Fin n ↦ P).prod P) (Measure.pi fun _ : Fin n ↦ P) := by
  classical
  have hm : Measurable (fun p : (Fin n → Ω) × Ω ↦ Function.update p.1 i p.2) :=
    measurable_pi_iff.2 fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hk]; exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun p : (Fin n → Ω) × Ω ↦ Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨ωbar, ω₀⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.update_apply]
    refine ⟨fun h ↦ ⟨fun k ↦ ?_, by simpa using h i⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
    · by_cases hk : k = i
      · simp [hk]
      · simpa [hk] using h k
    · by_cases hk : k = i
      · simpa [hk] using h2
      · simpa [hk] using h1 k
  rw [Measure.map_apply hm (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul Finset.univ (fun k ↦ P (s k)) (Finset.mem_univ i)]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ P (Function.update s i Set.univ k))
    (Finset.mem_univ i), Function.update_self, measure_univ, one_mul]
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma continuous_pi_update {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) {g : X → Fin n → α} {v : X → α}
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun p : X ↦ Function.update (g p) i (v p)) :=
  continuous_pi fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact hv
    · simp only [Function.update_of_ne hk]; exact (continuous_apply k).comp hg

private lemma norm_sub_le_sum_of_hasFDerivAt_update {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → E(d)) → F}
    {D : Fin n → (Fin n → E(d)) → (E(d) →L[ℝ] F)} {M : ℝ}
    (hf : ∀ i x, HasFDerivAt (fun y ↦ f (Function.update x i y)) (D i x) (x i))
    (hM : ∀ i x, ‖D i x‖ ≤ M) (x z : Fin n → E(d)) :
    ‖f x - f z‖ ≤ ∑ i : Fin n, max M 0 * ‖x i - z i‖ := by
  classical
  let w : ℕ → Fin n → E(d) := fun k j ↦ if j.1 < k then x j else z j
  have hw0 : w 0 = z := by ext j; simp [w]
  have hwn : w n = x := by ext j; simp [w, j.isLt]
  have hstep : ∀ k : Fin n, ‖f (w (k.1 + 1)) - f (w k.1)‖ ≤ max M 0 * ‖x k - z k‖ := fun k ↦ by
    have hupd1 : w (k.1 + 1) = Function.update (w k.1) k (x k) := by
      ext j; by_cases hj : j = k
      · subst hj; simp [w, Function.update_self]
      · simp [w, hj, le_iff_lt_or_eq, show j.1 ≠ k.1 from fun h ↦ hj (Fin.ext h)]
    have hupd0 : w k.1 = Function.update (w k.1) k (z k) := by
      ext j; by_cases hj : j = k <;> simp [w, hj]
    rw [hupd1]; nth_rw 2 [hupd0]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y' ↦ f (Function.update (w k.1) k y'))
      (f' := fun y ↦ D k (Function.update (w k.1) k y)) (fun y _ ↦ ?_)
      (fun _ _ ↦ (hM k _).trans (le_max_left M 0)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
    have h1 := hf k (Function.update (w k.1) k y); simp only [Function.update_self] at h1
    rw [show (fun y' ↦ f (Function.update (Function.update (w k.1) k y) k y')) =
      fun y' ↦ f (Function.update (w k.1) k y') by ext; rw [Function.update_idem]] at h1
    exact h1.hasFDerivWithinAt
  rw [show f x - f z = ∑ k ∈ Finset.range n, (f (w (k + 1)) - f (w k)) by
    rw [Finset.sum_range_sub (fun k ↦ f (w k)) n, hwn, hw0]]
  exact (norm_sum_le _ _).trans ((Fin.sum_univ_eq_sum_range _ n).symm.trans_le
    (Finset.sum_le_sum fun k _ ↦ hstep k))

private lemma pi_taylor_remainder_bound {d n : ℕ}
    {u : (Fin n → E(d)) → ℝ} {grad : Fin n → (Fin n → E(d)) → E(d)}
    (hu_grad : ∀ i x, HasFDerivAt (fun y ↦ u (Function.update x i y)) (innerSL ℝ (grad i x)) (x i))
    (hgrad_cont : ∀ i, Continuous (grad i)) (x h : Fin n → E(d)) :
    |u (x + h) - u x - ∑ k : Fin n, ⟪grad k x, h k⟫| ≤
      ∑ k : Fin n, (∫ s in (0 : ℝ)..1, ‖grad k (Function.update
        (fun j : Fin n ↦ if j.1 < k.1 then x j + h j else x j) k (x k + s • h k)) -
        grad k x‖) * ‖h k‖ := by
  classical
  let w : ℕ → Fin n → E(d) := fun m j ↦ if j.1 < m then x j + h j else x j
  have hw0 : w 0 = x := by ext j; simp [w]
  have hwn : w n = x + h := by ext j; simp [w, j.isLt]
  rw [show u (x + h) - u x = ∑ k : Fin n, (u (w (k.1 + 1)) - u (w k.1)) by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ u (w (m + 1)) - u (w m)) n,
      Finset.sum_range_sub (fun m ↦ u (w m)) n, hwn, hw0], ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  let g : ℝ → ℝ := fun s ↦ u (Function.update (w k.1) k (x k + s • h k))
  let g' : ℝ → ℝ := fun s ↦ ⟪grad k (Function.update (w k.1) k (x k + s • h k)), h k⟫
  have hg1 : g 1 = u (w (k.1 + 1)) := by
    dsimp only [g]; congr 1; ext j; by_cases hj : j = k
    · subst hj; simp [w, Function.update_self]
    · simp [w, hj, le_iff_lt_or_eq, show j.1 ≠ k.1 from fun e ↦ hj (Fin.ext e)]
  have hg0 : g 0 = u (w k.1) := by
    dsimp only [g]; congr 1; ext j; by_cases hj : j = k <;> simp [w, hj]
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hupd := hu_grad k (Function.update (w k.1) k (x k + s • h k))
    simp only [Function.update_self] at hupd
    rw [show (fun y ↦ u (Function.update (Function.update (w k.1) k (x k + s • h k)) k y)) =
      fun y ↦ u (Function.update (w k.1) k y) by ext; rw [Function.update_idem]] at hupd
    simpa [Function.comp_def, g, g', innerSL_apply_apply] using
      (hupd.comp s (((hasDerivAt_id s).smul_const (h k)).const_add (x k)).hasFDerivAt).hasDerivAt
  have hcont_upd : Continuous (fun s : ℝ ↦ Function.update (w k.1) k (x k + s • h k)) :=
    continuous_pi_update k continuous_const (continuous_const.add (continuous_id.smul
      continuous_const))
  have hg'_cont : Continuous g' := ((hgrad_cont k).comp hcont_upd).inner continuous_const
  have hdiff_int : u (w (k.1 + 1)) - u (w k.1) - ⟪grad k x, h k⟫ =
      ∫ s in (0 : ℝ)..1, ⟪grad k (Function.update (w k.1) k (x k + s • h k)) - grad k x, h k⟫ := by
    rw [← hg1, ← hg0, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      hg'_cont.continuousOn.intervalIntegrable, show ⟪grad k x, h k⟫ = ∫ _ in (0 : ℝ)..1,
      ⟪grad k x, h k⟫ by simp, ← intervalIntegral.integral_sub
      hg'_cont.continuousOn.intervalIntegrable intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [g', inner_sub_left]
  have hnorm_cont : Continuous (fun s : ℝ ↦
      ‖grad k (Function.update (w k.1) k (x k + s • h k)) - grad k x‖ * ‖h k‖) :=
    ((((hgrad_cont k).comp hcont_upd).sub continuous_const).norm).mul continuous_const
  rw [hdiff_int, intervalIntegral.integral_of_le zero_le_one]
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    abs_nonneg _) (hnorm_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ abs_real_inner_le_norm _ _)).trans_eq
    (by rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const]))

private def piProbabilityMeasure (d n : ℕ) (μ : P₂(d)) : ProbabilityMeasure (Fin n → E(d)) :=
  ProbabilityMeasure.pi fun _ : Fin n ↦ (μ : ProbabilityMeasure E(d))

private lemma piProbabilityMeasure_toMeasure (d n : ℕ) (μ : P₂(d)) :
    (piProbabilityMeasure d n μ).toMeasure =
      Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E(d)) : Measure E(d)) :=
  ProbabilityMeasure.toMeasure_pi _

private lemma continuous_piProbabilityMeasure (d n : ℕ) : Continuous (piProbabilityMeasure d n) :=
  ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun _ ↦ TauCeti.WassersteinSpace.continuous_toProbabilityMeasure)

private lemma tendsto_integral_pi_of_tendsto {d n : ℕ} {f : (Fin n → E(d)) → ℝ}
    (hf_cont : Continuous f) {B : ℝ} (hf_bdd : ∀ x, |f x| ≤ B)
    {μs : ℕ → P₂(d)} {μ₀ : P₂(d)} (hμ : Tendsto μs atTop (𝓝 μ₀)) :
    Tendsto (fun m ↦ ∫ xbar, f xbar ∂(piProbabilityMeasure d n (μs m)).toMeasure)
      atTop (𝓝 (∫ xbar, f xbar ∂(piProbabilityMeasure d n μ₀).toMeasure)) := by
  let g : BoundedContinuousFunction (Fin n → E(d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont (max B 0) fun x ↦ by
      simpa [Real.norm_eq_abs] using (hf_bdd x).trans (le_max_left B 0)
  change Tendsto ((fun ν : ProbabilityMeasure (Fin n → E(d)) ↦
      ∫ xbar, g xbar ∂ν.toMeasure) ∘ piProbabilityMeasure d n ∘ μs)
    atTop (𝓝 (∫ xbar, g xbar ∂(piProbabilityMeasure d n μ₀).toMeasure))
  exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto
    (piProbabilityMeasure d n μ₀)).comp
      (((continuous_piProbabilityMeasure d n).tendsto μ₀).comp hμ)

private lemma isTightMeasureSet_pi_of_tendsto {d n : ℕ} {μs : ℕ → P₂(d)} {μ₀ : P₂(d)}
    (hμ : Tendsto μs atTop (𝓝 μ₀)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure (Fin n → E(d))) : Measure (Fin n → E(d))) |
      ν ∈ insert (piProbabilityMeasure d n μ₀)
        (Set.range fun m ↦ piProbabilityMeasure d n (μs m))} :=
  isTightMeasureSet_of_isCompact_closure ((((continuous_piProbabilityMeasure d n).tendsto μ₀).comp
    hμ).isCompact_insert_range.closure_of_subset Set.Subset.rfl)

private lemma exists_ball_uniform_sub_lt_of_isCompact {X : Type*} [MetricSpace X] {d n : ℕ}
    {S : Set X} {p₀ : X} (hp₀ : p₀ ∈ S) {F : X → (Fin n → E(d)) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ)) {K : Set (Fin n → E(d))}
    (hKc : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ S, ∀ x ∈ K, dist p p₀ < δ → |F p x - F p₀ x| < ε := by
  have hcover : ∀ y ∈ K, ∃ r > 0, ∀ p ∈ S, ∀ x : Fin n → E(d),
      dist p p₀ < r → dist x y < r → |F p x - F p₀ y| < ε / 2 := fun y _ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.1
      (hF_cont (p₀, y) ⟨hp₀, trivial⟩) (ε / 2) (half_pos hε)
    exact ⟨r, hr, fun p hp x hdp hdx ↦ by
      simpa [Function.uncurry, Real.dist_eq] using
        hball (x := (p, x)) ⟨hp, trivial⟩ (by simpa [Prod.dist_eq] using max_lt hdp hdx)⟩
  choose r hr_pos hr_ball using fun y : K ↦ hcover y.1 y.2
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : K ↦ Metric.ball y.1 (r y / 2))
    (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
      Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ _ x hx _ ↦ False.elim (by simpa using ht hx)⟩
  · refine ⟨t.inf' hne fun y ↦ r y / 2, (Finset.lt_inf'_iff _).2 fun y _ ↦ half_pos (hr_pos y),
      fun p hp x hx hdp ↦ ?_⟩
    obtain ⟨y₀, hy₀t, hy₀⟩ := Set.mem_iUnion₂.1 (ht hx)
    have h1 := hr_ball y₀ p hp x (hdp.trans_le ((Finset.inf'_le _ hy₀t).trans
      (half_le_self (hr_pos y₀).le))) ((Metric.mem_ball.1 hy₀).trans (half_lt_self (hr_pos y₀)))
    have h2 := hr_ball y₀ p₀ hp₀ x (by simpa using hr_pos y₀)
      ((Metric.mem_ball.1 hy₀).trans (half_lt_self (hr_pos y₀)))
    linarith [abs_sub_le (F p x) (F p₀ y₀.1) (F p₀ x), abs_sub_comm (F p₀ x) (F p₀ y₀.1)]

private lemma abs_integral_sub_le_of_compact_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} {K : Set α} (hK : MeasurableSet K) {B₀ ε₁ η : ℝ}
    (hε₁ : 0 ≤ ε₁) (hB₀ : 0 ≤ B₀) (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_bdd : ∀ x, |f x| ≤ B₀) (hg_bdd : ∀ x, |g x| ≤ B₀) (hK_diff : ∀ x ∈ K, |f x - g x| ≤ ε₁)
    (hK_meas : μ.real Kᶜ ≤ η) : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε₁ + 2 * B₀ * η := by
  rw [← integral_sub hf_int hg_int]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hf_int.sub hg_int).abs
    (((integrable_const ε₁).indicator hK).add ((integrable_const (2 * B₀)).indicator hK.compl))
    fun x ↦ ?_).trans ?_)
  · dsimp only [Pi.sub_apply, Pi.add_apply]; by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx),
        add_zero]; exact hK_diff x hx
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx), zero_add]
      exact (abs_sub _ _).trans (by linarith [hf_bdd x, hg_bdd x])
  · simp only [Pi.add_apply]
    rw [integral_add ((integrable_const _).indicator hK) ((integrable_const _).indicator hK.compl),
      integral_indicator hK, integral_indicator hK.compl, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_comm _ ε₁, mul_comm _ (2 * B₀)]
    exact add_le_add ((mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := K))
      hε₁).trans_eq (mul_one ε₁)) (mul_le_mul_of_nonneg_left hK_meas (by positivity))

private lemma continuousOn_integral_pi_scalar {X : Type*} [MetricSpace X] {d n : ℕ}
    {S : Set X} {F : X → (Fin n → E(d)) → ℝ} {B : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hF_bdd : ∀ p ∈ S, ∀ x, |F p x| ≤ B) :
    ContinuousOn (fun q : X × P₂(d) ↦ ∫ xbar : Fin n → E(d), F q.1 xbar
      ∂(Measure.pi fun _ : Fin n ↦ ((q.2 : ProbabilityMeasure E(d)) : Measure E(d))))
      (S ×ˢ Set.univ) := by
  classical
  simp_rw [← piProbabilityMeasure_toMeasure]
  set B₀ : ℝ := max B 0 + 1
  have hB₀_pos : 0 < B₀ := by positivity
  have hF_bdd' : ∀ p ∈ S, ∀ x, |F p x| ≤ B₀ := fun p hp x ↦
    (hF_bdd p hp x).trans (by dsimp only [B₀]; linarith [le_max_left B 0])
  rintro ⟨p₀, μ₀⟩ ⟨hp₀, _⟩
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]; intro u hu
  obtain ⟨hu_tend, hu_mem⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hu_mem
  have hFp₀_cont : Continuous (F p₀) :=
    hF_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hp₀, trivial⟩
  have huμ : Tendsto (fun m ↦ (u m).2) atTop (𝓝 μ₀) := (continuous_snd.tendsto _).comp hu_tend
  have hfixed := tendsto_integral_pi_of_tendsto hFp₀_cont (hF_bdd' p₀ hp₀) huμ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hKc, hK_compl⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_pi_of_tendsto huμ) (ENNReal.ofReal (ε / (8 * B₀)))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_ball_uniform_sub_lt_of_isCompact hp₀ hF_cont hKc (by positivity : 0 < ε / 4)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ((continuous_fst.tendsto _).comp hu_tend) δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hfixed (ε / 4) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun m hm ↦ ?_⟩
  have hp : (u m).1 ∈ S := (hN₀ m (le_trans (le_max_left _ _) hm)).1
  set μm : Measure (Fin n → E(d)) := (piProbabilityMeasure d n (u m).2).toMeasure
  have hKm : μm.real Kᶜ ≤ ε / (8 * B₀) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / (8 * B₀))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl μm ⟨_, Or.inr ⟨m, rfl⟩, rfl⟩)
  have hint_m : Integrable (F (u m).1) μm := (integrable_const B₀).mono'
    (hF_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hp, trivial⟩).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa using hF_bdd' (u m).1 hp x)
  have hint_0 : Integrable (F p₀) μm := (integrable_const B₀).mono'
    hFp₀_cont.aestronglyMeasurable (.of_forall fun x ↦ by simpa using hF_bdd' p₀ hp₀ x)
  have hdiff1 : |∫ x, F (u m).1 x ∂μm - ∫ x, F p₀ x ∂μm| ≤ ε / 2 :=
    (abs_integral_sub_le_of_compact_bound μm hKc.isClosed.measurableSet (by positivity) hB₀_pos.le
      hint_m hint_0 (hF_bdd' _ hp) (hF_bdd' _ hp₀) (fun x hx ↦ (hδ _ hp x hx
      (hN₁ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm))).le) hKm).trans_eq
      (by field_simp [hB₀_pos.ne']; ring)
  have hdiff2 : |∫ x, F p₀ x ∂μm - ∫ x, F p₀ x ∂(piProbabilityMeasure d n μ₀).toMeasure| <
      ε / 4 := by
    simpa [Real.dist_eq] using hN₂ m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  rw [Real.dist_eq]; dsimp only [Function.comp_apply]
  exact (abs_sub_le _ (∫ x, F p₀ x ∂μm) _).trans_lt (by linarith [hdiff1, hdiff2])

private lemma continuousOn_integral_pi_euclidean {X : Type*} [MetricSpace X] {d n : ℕ}
    {S : Set X} {F : X → (Fin n → E(d)) → E(d)} {B : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hF_bdd : ∀ p ∈ S, ∀ x, ‖F p x‖ ≤ B) :
    ContinuousOn (fun q : X × P₂(d) ↦ ∫ xbar, F q.1 xbar ∂μΠ(d, n, q.2)) (S ×ˢ Set.univ) := by
  refine ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp_continuousOn
    (continuousOn_pi.2 fun k ↦ continuousOn_integral_pi_scalar (F := fun p xbar ↦ F p xbar k)
      ((EuclideanSpace.proj k).continuous.comp_continuousOn hF_cont) fun p hp x ↦
        (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ k).trans
          (hF_bdd p hp x)))).congr fun q hq ↦ ?_
  ext k; have hFc : Continuous (F q.1) :=
    hF_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hq.1, trivial⟩
  have hint : Integrable (F q.1) μΠ(d, n, q.2) :=
    (integrable_const (max B 0)).mono' hFc.aestronglyMeasurable
      (.of_forall fun x ↦ (hF_bdd q.1 hq.1 x).trans (le_max_left B 0))
  exact ((EuclideanSpace.proj k).integral_comp_comm hint).symm

private lemma continuousOn_integral_pi_matrix {X : Type*} [MetricSpace X] {d n : ℕ}
    {S : Set X} {F : X → (Fin n → E(d)) → M(d)} {B : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hF_bdd : ∀ p ∈ S, ∀ x k l, |F p x k l| ≤ B) :
    ContinuousOn (fun q : X × P₂(d) ↦ Matrix.of fun k l ↦ ∫ xbar, F q.1 xbar k l ∂μΠ(d, n, q.2))
      (S ×ˢ Set.univ) :=
  continuousOn_pi.2 fun k ↦ continuousOn_pi.2 fun l ↦
    continuousOn_integral_pi_scalar (F := fun p xbar ↦ F p xbar k l)
      ((show Continuous fun A : M(d) ↦ A k l from
        (continuous_apply l).comp (continuous_apply k)).comp_continuousOn hF_cont)
      fun p hp x ↦ hF_bdd p hp x k l

private lemma matrix_entry_abs_le {d : ℕ} {A : M(d)} {M : ℝ}
    (hM : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ M) (k l : Fin d) :
    |A k l| ≤ max M 0 := by
  let el : E(d) := EuclideanSpace.single l 1
  have hmul : (Matrix.toEuclideanLin A).toContinuousLinearMap el k = A k l := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, el, Pi.single_apply]
  have hel : ‖el‖ = 1 := by simp [el]
  exact ((Real.norm_eq_abs _).symm.le.trans (hmul ▸ PiLp.norm_apply_le _ k)).trans
    (((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm el).trans
      (by rw [hel, mul_one]; exact hM.trans (le_max_left M 0)))

private lemma matrix_row_norm_le {d : ℕ} {A : M(d)} {M : ℝ}
    (hM : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ M) (k : Fin d) :
    ‖(WithLp.toLp 2 fun l : Fin d ↦ A k l : E(d))‖ ≤ max M 0 := by
  let v : E(d) := WithLp.toLp 2 fun l : Fin d ↦ A k l
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact le_max_right M 0
  · have hin : ⟪v, v⟫ = (Matrix.toEuclideanLin A).toContinuousLinearMap v k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [v, Matrix.toEuclideanLin, Matrix.mulVec]
    have hsq : ‖v‖ * ‖v‖ ≤ max M 0 * ‖v‖ := by
      rw [← sq, ← real_inner_self_eq_norm_sq, hin]
      exact ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        (PiLp.norm_apply_le _ k))).trans (((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm
          v).trans (mul_le_mul_of_nonneg_right (hM.trans (le_max_left M 0)) (norm_nonneg v)))
    exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))

private lemma isLionsC1On_finset_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → P₂(d) → ℝ)
    (df : ι → P₂(d) → E(d) → E(d)) (hf : ∀ i ∈ s, IsLionsC1On P (f i) (df i)) :
    IsLionsC1On P (fun μ ↦ ∑ i ∈ s, f i μ) (fun μ x ↦ ∑ i ∈ s, df i μ x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨continuous_const, continuous_const,
      by simpa using hasLionsDerivOnSpace_const P (E := E(d)) 0⟩
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.1.add ih'.1, ha'.2.1.add ih'.2.1, ha'.2.2.add ih'.2.2⟩

private def remIntegrandFn {d n : ℕ} (g : (Fin n → E(d)) → E(d)) (k : Fin n)
    (p : (Fin n → E(d)) × (Fin n → E(d))) (s : ℝ) : ℝ :=
  ‖g (Function.update (fun j : Fin n ↦ if j.1 < k.1 then p.1 j + p.2 j else p.1 j)
    k (p.1 k + s • p.2 k)) - g p.1‖

private lemma continuous_remIntegrand {d n : ℕ} {g : (Fin n → E(d)) → E(d)} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (k : Fin n) :
    Continuous (fun p : (Fin n → E(d)) × (Fin n → E(d)) ↦
      ∫ s in (0 : ℝ)..1, remIntegrandFn g k p s) := by
  classical
  have hmeas : ∀ p : (Fin n → E(d)) × (Fin n → E(d)),
      Continuous (fun s : ℝ ↦ remIntegrandFn g k p s) := fun p ↦ by
    have hc : Continuous (fun s : ℝ ↦ Function.update
        (fun j : Fin n ↦ if j.1 < k.1 then p.1 j + p.2 j else p.1 j) k (p.1 k + s • p.2 k)) :=
      continuous_pi_update k continuous_const
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ((hg.comp hc).sub continuous_const).norm
  have hslice : ∀ s : ℝ, Continuous (fun p : (Fin n → E(d)) × (Fin n → E(d)) ↦
      remIntegrandFn g k p s) := fun s ↦ by
    have hbase : Continuous (fun p : (Fin n → E(d)) × (Fin n → E(d)) ↦
        fun j : Fin n ↦ if j.1 < k.1 then p.1 j + p.2 j else p.1 j) :=
      continuous_pi fun j ↦ by
        split_ifs
        · exact ((continuous_apply j).comp continuous_fst).add
            ((continuous_apply j).comp continuous_snd)
        · exact (continuous_apply j).comp continuous_fst
    have hval : Continuous (fun p : (Fin n → E(d)) × (Fin n → E(d)) ↦ p.1 k + s • p.2 k) :=
      ((continuous_apply k).comp continuous_fst).add
        (((continuous_apply k).comp continuous_snd).const_smul s)
    exact ((hg.comp (continuous_pi_update k hbase hval)).sub (hg.comp continuous_fst)).norm
  refine intervalIntegral.continuous_of_dominated_interval (F := remIntegrandFn g k)
    (bound := fun _ ↦ 2 * max M 0) (fun p ↦ (hmeas p).aestronglyMeasurable)
    (fun p ↦ .of_forall fun s _ ↦ ?_) intervalIntegrable_const (.of_forall fun s _ ↦ hslice s)
  have hnn : 0 ≤ remIntegrandFn g k p s := norm_nonneg _
  rw [Real.norm_of_nonneg hnn, remIntegrandFn]
  exact (norm_sub_le _ _).trans ((add_le_add ((hM _).trans (le_max_left M 0))
    ((hM p.1).trans (le_max_left M 0))).trans_eq (two_mul _).symm)

private lemma remIntegrand_bounds {d n : ℕ} {g : (Fin n → E(d)) → E(d)}
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (k : Fin n) (x h : Fin n → E(d)) :
    0 ≤ (∫ s in (0 : ℝ)..1, remIntegrandFn g k (x, h) s) ∧
      (∫ s in (0 : ℝ)..1, remIntegrandFn g k (x, h) s) ≤ 2 * M := by
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, remIntegrandFn g k (x, h) s :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * M)
    (f := remIntegrandFn g k (x, h)) fun s _ ↦ by
      have hnn' : 0 ≤ remIntegrandFn g k (x, h) s := norm_nonneg _
      rw [Real.norm_of_nonneg hnn', remIntegrandFn]
      exact (norm_sub_le _ _).trans ((add_le_add (hM _) (hM x)).trans_eq (two_mul M).symm)
  rw [Real.norm_of_nonneg hnn] at h1; exact ⟨hnn, by simpa using h1⟩

private lemma remIntegrandFn_zero {d n : ℕ} (g : (Fin n → E(d)) → E(d)) (k : Fin n)
    (x : Fin n → E(d)) (s : ℝ) : remIntegrandFn g k (x, 0) s = 0 := by
  dsimp only [remIntegrandFn]
  rw [show Function.update (fun j : Fin n ↦ if j.1 < k.1 then x j + (0 : Fin n → E(d)) j else x j)
      k (x k + s • (0 : Fin n → E(d)) k) = x by ext j; by_cases hj : j = k <;> simp [hj],
    sub_self, norm_zero]

end Helpers

/-- **Lions $C^1$ regularity of $n$-fold product-measure functionals**: for any $u$ with
bounded continuous partial gradients `grad`, $\mu \mapsto \int u\,\mathrm{d}\mu^{\otimes n}$ has
$\partial_\mu F(\mu; x) = \sum_i \int \nabla_{x_i} u(\bar{x} \mid_i x)\,\mu^{\otimes n}$. -/
theorem isLionsC1On_wassersteinPiIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (n : ℕ) {u : (Fin n → E(d)) → ℝ}
    {grad : Fin n → (Fin n → E(d)) → E(d)}
    (hu_grad : ∀ i x, HasFDerivAt (fun y ↦ u (Function.update x i y)) (innerSL ℝ (grad i x)) (x i))
    (hgrad_cont : ∀ i, Continuous (grad i)) {M₁ : ℝ} (hM₁ : ∀ i x, ‖grad i x‖ ≤ M₁) :
    IsLionsC1On P (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u)
      (fun μ x ↦ ∑ i : Fin n, ∫ xbar, grad i (Function.update xbar i x) ∂μΠ(d, n, μ)) := by
  classical
  set M₁' : ℝ := max M₁ 0; have hM₁'_nn : 0 ≤ M₁' := le_max_right M₁ 0
  have hM₁' : ∀ i x, ‖grad i x‖ ≤ M₁' := fun i x ↦ (hM₁ i x).trans (le_max_left M₁ 0)
  have hu_lip : ∀ x z, |u x - u z| ≤ ∑ i : Fin n, M₁' * ‖x i - z i‖ := by
    simpa [max_eq_left hM₁'_nn] using norm_sub_le_sum_of_hasFDerivAt_update (M := M₁')
      (D := fun i x ↦ innerSL ℝ (grad i x)) hu_grad fun i x ↦
      ContinuousLinearMap.opNorm_le_bound _ hM₁'_nn fun v ↦ by
        simpa [innerSL_apply_apply, Real.norm_eq_abs] using
          (abs_real_inner_le_norm (grad i x) v).trans
            (mul_le_mul_of_nonneg_right (hM₁' i x) (norm_nonneg v))
  let K₁ : ℝ≥0 := ⟨n * M₁', mul_nonneg (Nat.cast_nonneg n) hM₁'_nn⟩
  have hf_cont : Continuous (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u) :=
    (LipschitzWith.of_dist_le_mul (K := K₁) fun μ ν ↦ by
      rw [Real.dist_eq]
      change |wassersteinPiIntegral n μ u - wassersteinPiIntegral n ν u| ≤ (n * M₁') * dist μ ν
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        abs_wassersteinPiIntegral_sub_le_wassersteinSpace_two n μ ν hu_lip).continuous
  have hc_term : ∀ i : Fin n, Continuous (fun p : E(d) × P₂(d) ↦
      ∫ xbar : Fin n → E(d), grad i (Function.update xbar i p.1) ∂μΠ(d, n, p.2)) := fun i ↦ by
    have hc := continuousOn_integral_pi_euclidean (S := (Set.univ : Set E(d)))
      (F := fun x xbar ↦ grad i (Function.update xbar i x))
      ((hgrad_cont i).comp (continuous_pi_update i continuous_snd continuous_fst)).continuousOn
      fun _ _ _ ↦ hM₁' i _
    rwa [Set.univ_prod_univ, continuousOn_univ] at hc
  have hdf_cont : Continuous (Function.uncurry fun (μ : P₂(d)) (x : E(d)) ↦
      ∑ i : Fin n, ∫ xbar : Fin n → E(d), grad i (Function.update xbar i x) ∂μΠ(d, n, μ)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (hc_term i).comp (continuous_snd.prodMk continuous_fst)
  refine ⟨hf_cont, hdf_cont, fun θ ↦ ?_⟩
  set df : P₂(d) → E(d) → E(d) := fun μ x ↦
    ∑ i : Fin n, ∫ xbar : Fin n → E(d), grad i (Function.update xbar i x) ∂μΠ(d, n, μ)
  have h_int_norm_le : ∀ (μ : P₂(d)) (i : Fin n) (x : E(d)),
      ‖∫ xbar : Fin n → E(d), grad i (Function.update xbar i x) ∂μΠ(d, n, μ)‖ ≤ M₁' :=
    fun μ i x ↦ (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M₁')
      (.of_forall fun _ ↦ hM₁' i _)).trans_eq (by simp)
  have hmem : MemLp (fun ω ↦ df (wassersteinLawOfLp P θ) (θ ω)) 2 P := MemLp.of_bound
    ((hdf_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable θ)) (n * M₁') (.of_forall fun ω ↦ (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ h_int_norm_le _ i (θ ω)).trans_eq (by simp)))
  refine ⟨hmem, ?_⟩
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hm_eval : ∀ ϑ : Lp E(d) 2 P, AEMeasurable (fun ωbar : Fin n → Ω ↦ fun i ↦ ϑ (ωbar i)) Pn :=
    fun ϑ ↦ AEMeasurable.of_eval fun i ↦
      (Lp.aestronglyMeasurable ϑ).aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
  have hm_law : ∀ ϑ : Lp E(d) 2 P,
      Pn.map (fun ωbar i ↦ ϑ (ωbar i)) = μΠ(d, n, wassersteinLawOfLp P ϑ) := fun ϑ ↦ by
    rw [Measure.pi_map_pi fun _ ↦ (Lp.aestronglyMeasurable ϑ).aemeasurable]
    simp_rw [wassersteinLawOfLp_toMeasure]
  have h_lift_eq : ∀ ϑ : Lp E(d) 2 P,
      wassersteinLift P (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u) ϑ =
        ∫ ωbar : Fin n → Ω, u (fun i ↦ ϑ (ωbar i)) ∂Pn := fun ϑ ↦ by
    rw [wassersteinLift_apply, wassersteinPiIntegral_apply, ← hm_law ϑ]
    exact integral_map (hm_eval ϑ) (continuous_of_pi_lipschitz hu_lip).aestronglyMeasurable
  have hi_u : ∀ ϑ : Lp E(d) 2 P,
      Integrable (fun ωbar : Fin n → Ω ↦ u (fun i ↦ ϑ (ωbar i))) Pn := fun ϑ ↦ by
    have h1 := integrable_of_pi_lipschitz (wassersteinLawOfLp P ϑ) hu_lip
    rw [← hm_law ϑ] at h1; exact (integrable_map_measure h1.aestronglyMeasurable (hm_eval ϑ)).1 h1
  have hterm_int : ∀ (η : Lp E(d) 2 P) (i : Fin n), Integrable (fun ωbar : Fin n → Ω ↦
      ⟪grad i (fun k ↦ θ (ωbar k)), η (ωbar i)⟫) Pn := fun η i ↦ by
    have hηi : MemLp (fun ωbar : Fin n → Ω ↦ η (ωbar i)) 2 Pn :=
      (Lp.memLp η).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) i)
    have hgi : MemLp (fun ωbar : Fin n → Ω ↦ grad i (fun k ↦ θ (ωbar k))) 2 Pn := MemLp.of_bound
      ((hgrad_cont i).comp_aestronglyMeasurable (hm_eval θ).aestronglyMeasurable) M₁'
      (.of_forall fun _ ↦ hM₁' i _)
    exact (L2.integrable_inner (hgi.toLp _) (hηi.toLp _)).congr
      ((hgi.coeFn_toLp.and hηi.coeFn_toLp).mono fun _ ⟨hg, hη⟩ ↦ by dsimp only; rw [hg, hη])
  have h_inner_eq : ∀ η : Lp E(d) 2 P, innerSL ℝ (hmem.toLp _) η =
      ∫ ωbar : Fin n → Ω, ∑ i : Fin n, ⟪grad i (fun k ↦ θ (ωbar k)), η (ωbar i)⟫ ∂Pn := fun η ↦ by
    have hl2 : innerSL ℝ (hmem.toLp _) η =
        ∫ ω₀ : Ω, ⟪df (wassersteinLawOfLp P θ) (θ ω₀), η ω₀⟫ ∂P := by
      rw [innerSL_apply_apply, L2.inner_def]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun _ hω₀ ↦ by dsimp only; rw [hω₀])
    rw [hl2]
    have hterm_eq : ∀ i : Fin n,
        (∫ ω₀ : Ω, ⟪∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
            ∂μΠ(d, n, wassersteinLawOfLp P θ), η ω₀⟫ ∂P) =
          ∫ ωbar : Fin n → Ω, ⟪grad i (fun k ↦ θ (ωbar k)), η (ωbar i)⟫ ∂Pn := fun i ↦ by
      have h_in : ∀ ω₀ : Ω, ⟪∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
          ∂μΠ(d, n, wassersteinLawOfLp P θ), η ω₀⟫ = ∫ ωbar : Fin n → Ω,
          ⟪grad i (Function.update (fun k ↦ θ (ωbar k)) i (θ ω₀)), η ω₀⟫ ∂Pn := fun ω₀ ↦ by
        have hmap_upd : ∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
            ∂μΠ(d, n, wassersteinLawOfLp P θ) = ∫ ωbar : Fin n → Ω,
            grad i (Function.update (fun k ↦ θ (ωbar k)) i (θ ω₀)) ∂Pn := by
          rw [← hm_law θ]; exact integral_map (hm_eval θ) ((hgrad_cont i).comp
            (continuous_pi_update i continuous_id continuous_const)).aestronglyMeasurable
        have hg_int : Integrable (fun ωbar : Fin n → Ω ↦
            grad i (Function.update (fun k ↦ θ (ωbar k)) i (θ ω₀))) Pn :=
          (integrable_const M₁').mono' (((hgrad_cont i).comp
            (continuous_pi_update i continuous_id continuous_const)).comp_aestronglyMeasurable
            (hm_eval θ).aestronglyMeasurable) (.of_forall fun _ ↦ hM₁' i _)
        rw [hmap_upd, real_inner_comm, ← integral_inner hg_int (η ω₀)]
        exact integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
      simp_rw [h_in]
      have hheq : ∀ p : (Fin n → Ω) × Ω,
          ⟪grad i (fun k ↦ θ (Function.update p.1 i p.2 k)), η (Function.update p.1 i p.2 i)⟫ =
            ⟪grad i (Function.update (fun k ↦ θ (p.1 k)) i (θ p.2)), η p.2⟫ := fun p ↦ by
        rw [show (fun k ↦ θ (Function.update p.1 i p.2 k)) =
          Function.update (fun k ↦ θ (p.1 k)) i (θ p.2) by ext k; by_cases hk : k = i <;> simp [hk],
          Function.update_self]
      have hmp := measurePreserving_pi_update P n i
      rw [← integral_prod_symm _
        ((hmp.integrable_comp_of_integrable (hterm_int η i)).congr (.of_forall hheq))]
      refine (integral_congr_ae (.of_forall fun p ↦ (hheq p).symm)).trans ?_
      symm; conv_lhs => dsimp only [Pn]; rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hterm_int η i).aestronglyMeasurable)
    have houter_int : ∀ i : Fin n, Integrable (fun ω₀ : Ω ↦
        ⟪∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
            ∂μΠ(d, n, wassersteinLawOfLp P θ), η ω₀⟫) P := fun i ↦ by
      have hgi : MemLp (fun ω₀ ↦ ∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
          ∂μΠ(d, n, wassersteinLawOfLp P θ)) 2 P :=
        MemLp.of_bound (((hc_term i).comp (continuous_id.prodMk
          continuous_const)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ))
          M₁' (.of_forall fun ω₀ ↦ h_int_norm_le _ i (θ ω₀))
      exact (L2.integrable_inner (hgi.toLp _) η).congr
        (hgi.coeFn_toLp.mono fun _ hg ↦ by dsimp only; rw [hg])
    rw [show (fun ω₀ : Ω ↦ ⟪df (wassersteinLawOfLp P θ) (θ ω₀), η ω₀⟫) = fun ω₀ : Ω ↦ ∑ i : Fin n,
      ⟪∫ xbar : Fin n → E(d), grad i (Function.update xbar i (θ ω₀))
        ∂μΠ(d, n, wassersteinLawOfLp P θ), η ω₀⟫ by ext; simp [df, sum_inner],
      integral_finsetSum Finset.univ fun i _ ↦ houter_int i]
    simp_rw [hterm_eq]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hterm_int η i]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let remFn : Fin n → (Fin n → E(d)) × (Fin n → E(d)) → ℝ :=
    fun k p ↦ ∫ s in (0 : ℝ)..1, remIntegrandFn (grad k) k p s
  have hremFn_cont : ∀ k : Fin n, Continuous (remFn k) := fun k ↦
    continuous_remIntegrand (hgrad_cont k) (hM₁' k) k
  let remCoeff : Fin n → Lp E(d) 2 P → ℝ := fun k η ↦
    (∫ ωbar : Fin n → Ω, (remFn k (fun j ↦ θ (ωbar j), fun j ↦ η (ωbar j))) ^ 2 ∂Pn) ^ (1 / 2 : ℝ)
  have hrem_memLp : ∀ (k : Fin n) (η : Lp E(d) 2 P),
      MemLp (fun ωbar : Fin n → Ω ↦ remFn k (fun j ↦ θ (ωbar j), fun j ↦ η (ωbar j))) 2 Pn :=
    fun k η ↦ MemLp.of_bound ((hremFn_cont k).comp_aestronglyMeasurable
      ((hm_eval θ).aestronglyMeasurable.prodMk (hm_eval η).aestronglyMeasurable)) (2 * M₁')
      (.of_forall fun _ ↦ by
        obtain ⟨hnn, hle⟩ := remIntegrand_bounds (hM₁' k) k _ _; rwa [Real.norm_of_nonneg hnn])
  have hrem_bound : ∀ η : Lp E(d) 2 P,
      ‖wassersteinLift P (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u) (θ + η) -
        wassersteinLift P (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u) θ -
        innerSL ℝ (hmem.toLp _) η‖ ≤ (∑ k : Fin n, remCoeff k η) * ‖η‖ := fun η ↦ by
    rw [h_lift_eq (θ + η), h_lift_eq θ, h_inner_eq η, Real.norm_eq_abs]
    have hae_add : ∀ᵐ ωbar ∂Pn,
        (fun i : Fin n ↦ (θ + η) (ωbar i)) = fun i : Fin n ↦ θ (ωbar i) + η (ωbar i) :=
      Measure.ae_eq_pi fun _ ↦ Lp.coeFn_add θ η
    have hi_add' : Integrable (fun ωbar : Fin n → Ω ↦ u (fun i ↦ θ (ωbar i) + η (ωbar i))) Pn :=
      (hi_u (θ + η)).congr (hae_add.mono fun _ hω ↦ by dsimp only; rw [hω])
    have hi_lin := integrable_finsetSum Finset.univ fun i _ ↦ hterm_int η i
    have hi_diff : Integrable (fun ωbar : Fin n → Ω ↦
        u (fun i ↦ θ (ωbar i) + η (ωbar i)) - u (fun i ↦ θ (ωbar i))) Pn := hi_add'.sub (hi_u θ)
    have h_ae_eq : ∫ ωbar : Fin n → Ω, u (fun i ↦ (θ + η) (ωbar i)) ∂Pn =
        ∫ ωbar : Fin n → Ω, u (fun i ↦ θ (ωbar i) + η (ωbar i)) ∂Pn :=
      integral_congr_ae (hae_add.mono fun _ hω ↦ by dsimp only; rw [hω])
    rw [h_ae_eq, ← integral_sub hi_add' (hi_u θ), ← integral_sub hi_diff hi_lin]
    have hη_memLp : ∀ k : Fin n, MemLp (fun ωbar : Fin n → Ω ↦ ‖η (ωbar k)‖) 2 Pn := fun k ↦
      ((Lp.memLp η).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) k)).norm
    have h_cs : ∀ k : Fin n,
        ∫ ωbar : Fin n → Ω, remFn k (fun j ↦ θ (ωbar j), fun j ↦ η (ωbar j)) * ‖η (ωbar k)‖ ∂Pn ≤
          remCoeff k η * ‖η‖ := fun k ↦ by
      have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (μ := Pn) (f := fun ωbar : Fin n → Ω ↦ remFn k (fun j ↦ θ (ωbar j), fun j ↦ η (ωbar j)))
        (g := fun ωbar : Fin n → Ω ↦ ‖η (ωbar k)‖)
        (.of_forall fun _ ↦ (remIntegrand_bounds (hM₁' k) k _ _).1)
        (.of_forall fun _ ↦ norm_nonneg _) (by simpa [ENNReal.ofReal_ofNat] using hrem_memLp k η)
        (by simpa [ENNReal.ofReal_ofNat] using hη_memLp k)
      have hη_norm : (∫ ωbar : Fin n → Ω, ‖η (ωbar k)‖ ^ 2 ∂Pn) ^ (1 / 2 : ℝ) = ‖η‖ := by
        rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) (i := k) (f := fun ω ↦ ‖η ω‖ ^ 2)
          ((Lp.aestronglyMeasurable η).norm.pow 2), Lp.norm_def,
          (Lp.memLp η).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
      simpa only [Real.rpow_two, hη_norm] using hmul
    have h_int_prod : ∀ k : Fin n, Integrable (fun ωbar : Fin n → Ω ↦
        remFn k (fun j ↦ θ (ωbar j), fun j ↦ η (ωbar j)) * ‖η (ωbar k)‖) Pn := fun k ↦
      (hrem_memLp k η).integrable_mul (hη_memLp k)
    exact abs_integral_le_integral_abs.trans ((integral_mono (hi_diff.sub hi_lin).abs
      (integrable_finsetSum Finset.univ fun k _ ↦ h_int_prod k)
      fun ωbar ↦ pi_taylor_remainder_bound hu_grad hgrad_cont
        (fun j ↦ θ (ωbar j)) (fun j ↦ η (ωbar j))).trans
      ((integral_finsetSum Finset.univ fun k _ ↦ h_int_prod k).trans_le
        ((Finset.sum_le_sum fun k _ ↦ h_cs k).trans_eq (Finset.sum_mul _ _ _).symm)))
  have hrem_tendsto : ∀ k : Fin n, Tendsto (remCoeff k) (𝓝 0) (𝓝 0) := fun k ↦ by
    have hrpow : Tendsto (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    refine hrpow.comp (tendsto_of_subseq_tendsto fun ηs hηs ↦ ?_)
    obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hηs).exists_seq_tendsto_ae
    have hae0 : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ηs (ms m) ω) atTop (𝓝 0) := by
      filter_upwards [hae, Lp.coeFn_zero E(d) 2 P] with ω hω h0; simpa [h0] using hω
    have hae_pi : ∀ᵐ ωbar ∂Pn, Tendsto (fun m ↦ fun j : Fin n ↦ ηs (ms m) (ωbar j)) atTop (𝓝 0) :=
      (ae_all_iff.2 fun j ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ P)
        (i := j)).eventually hae0).mono fun _ hω ↦ tendsto_pi_nhds.2 hω
    refine ⟨ms, ?_⟩; rw [show (0 : ℝ) = ∫ _ : Fin n → Ω, (0 : ℝ) ∂Pn by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M₁') ^ 2)
      (fun m ↦ (hrem_memLp k (ηs (ms m))).aestronglyMeasurable.pow 2) (integrable_const _)
      (fun m ↦ .of_forall fun _ ↦ by
        obtain ⟨hnn, hle⟩ := remIntegrand_bounds (hM₁' k) k _ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hnn hle 2)
      (hae_pi.mono fun ωbar hω ↦ ?_)
    have hcont_at := ((hremFn_cont k).tendsto (fun j ↦ θ (ωbar j), (0 : Fin n → E(d)))).comp
      (tendsto_const_nhds.prodMk_nhds hω)
    rw [show remFn k (fun j ↦ θ (ωbar j), 0) = 0 by simp [remFn, remIntegrandFn_zero]] at hcont_at
    simpa using hcont_at.pow 2
  have hsum_tend : Tendsto (fun η ↦ ∑ k : Fin n, remCoeff k η) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hrem_tendsto k
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hsum_tend.eventually (gt_mem_nhds hc)] with η hη
  exact (hrem_bound η).trans (mul_le_mul_of_nonneg_right hη.le (norm_nonneg η))

/-- **Lions $\mathbb{C}^2$ regularity of $n$-fold product-measure functionals**: if $u$ has
bounded partial gradients `grad` and bounded continuous partial Jacobians `hess`, then
$\mu \mapsto \int u\,\mathrm{d}\mu^{\otimes n}$ belongs to $\mathbb{C}^2(\mathcal{P}_2)$ with
iterated derivatives integrated against $\mu^{\otimes n}$ via `Function.update`. -/
theorem isLionsC2On_wassersteinPiIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (n : ℕ) {u : (Fin n → E(d)) → ℝ}
    {grad : Fin n → (Fin n → E(d)) → E(d)} {hess : Fin n → Fin n → (Fin n → E(d)) → M(d)}
    (hu_grad : ∀ i x, HasFDerivAt (fun y ↦ u (Function.update x i y)) (innerSL ℝ (grad i x)) (x i))
    (hgrad_hess : ∀ i j x, HasFDerivAt (fun y ↦ grad i (Function.update x j y))
      (Matrix.toEuclideanLin (hess i j x)).toContinuousLinearMap (x j))
    (hhess_cont : ∀ i j, Continuous (hess i j)) {M₁ M₂ : ℝ} (hM₁ : ∀ i x, ‖grad i x‖ ≤ M₁)
    (hM₂ : ∀ i j x, ‖(Matrix.toEuclideanLin (hess i j x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsC2On P (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ u)
      (fun μ x ↦ ∑ i : Fin n, ∫ xbar, grad i (Function.update xbar i x) ∂μΠ(d, n, μ))
      (fun μ x ↦ ∑ i : Fin n, Matrix.of fun k l ↦ ∫ xbar,
        hess i i (Function.update xbar i x) k l ∂μΠ(d, n, μ))
      (fun μ x y ↦ ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else Matrix.of fun k l ↦ ∫ xbar,
        hess i j (Function.update (Function.update xbar i x) j y) k l ∂μΠ(d, n, μ)) := by
  classical
  set M₁' : ℝ := max M₁ 0; set M₂' : ℝ := max M₂ 0
  have hM₂' : ∀ i j x, ‖(Matrix.toEuclideanLin (hess i j x)).toContinuousLinearMap‖ ≤ M₂' :=
    fun i j x ↦ (hM₂ i j x).trans (le_max_left M₂ 0)
  have hgrad_cont : ∀ i, Continuous (grad i) := fun i ↦ by
    have hlip := norm_sub_le_sum_of_hasFDerivAt_update (hgrad_hess i) (hM₂ i)
    exact ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_pi fun k ↦
      continuous_of_pi_lipschitz fun x z ↦ (Real.norm_eq_abs _).symm.le.trans
        ((PiLp.norm_apply_le _ k).trans (hlip x z)))).congr fun _ ↦ rfl
  have hhess_entry : ∀ i j x k l, |hess i j x k l| ≤ M₂' :=
    fun i j x k l ↦ matrix_entry_abs_le (hM₂ i j x) k l
  refine ⟨isLionsC1On_wassersteinPiIntegral P n hu_grad hgrad_cont hM₁, fun k x ↦ ?_,
    fun μ x ↦ ?_, ?_, ?_⟩
  · have hterm : ∀ i : Fin n, IsLionsC1On P
        (fun μ : P₂(d) ↦ wassersteinPiIntegral n μ (fun xbar ↦ grad i (Function.update xbar i x) k))
        (fun μ y ↦ ∑ j : Fin n, ∫ xbar : Fin n → E(d), (if i = j then (0 : E(d)) else
          WithLp.toLp 2 fun l ↦ hess i j (Function.update (Function.update xbar j y) i x) k l)
            ∂μΠ(d, n, μ)) :=
      fun i ↦ isLionsC1On_wassersteinPiIntegral P n
        (u := fun xbar ↦ grad i (Function.update xbar i x) k)
        (grad := fun j z ↦ if i = j then 0 else WithLp.toLp 2 fun l ↦
          hess i j (Function.update z i x) k l)
        (fun j z ↦ by
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, map_zero]
            rw [show (fun y ↦ grad i (Function.update (Function.update z i y) i x) k) =
              fun _ ↦ grad i (Function.update z i x) k by ext; rw [Function.update_idem]]
            exact hasFDerivAt_const _ _
          · simp only [hij, ↓reduceIte]
            rw [show (fun y ↦ grad i (Function.update (Function.update z j y) i x) k) = fun y ↦
              (EuclideanSpace.proj k) (grad i (Function.update (Function.update z i x) j y)) by
              ext; rw [Function.update_comm (Ne.symm hij)]; rfl]
            exact ((EuclideanSpace.proj (𝕜 := ℝ) k : E(d) →L[ℝ] ℝ).hasFDerivAt.comp (z j) (by
              simpa [Function.update_of_ne (Ne.symm hij)] using
                hgrad_hess i j (Function.update z i x))).congr_fderiv (ContinuousLinearMap.ext
              fun v ↦ by simp [innerSL_apply_apply, PiLp.inner_apply, Matrix.toEuclideanLin,
                Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]))
        (fun j ↦ by
          by_cases hij : i = j
          · simp [hij, continuous_const]
          · simp only [hij, ↓reduceIte]
            exact (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_pi fun l ↦
              (show Continuous fun A : M(d) ↦ A k l from
                (continuous_apply l).comp (continuous_apply k)).comp
                ((hhess_cont i j).comp (continuous_pi_update i continuous_id continuous_const))))
        (M₁ := M₂') fun j z ↦ by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, norm_zero]; exact le_max_right M₂ 0
          · simp only [hij, ↓reduceIte]; exact matrix_row_norm_le (hM₂ i j _) k
    have hsum := isLionsC1On_finset_sum P Finset.univ _ _ fun i _ ↦ hterm i
    have hf_eq : (fun μ : P₂(d) ↦ ∑ i : Fin n, wassersteinPiIntegral n μ
          (fun xbar ↦ grad i (Function.update xbar i x) k)) = fun μ : P₂(d) ↦
        (∑ i : Fin n, ∫ xbar : Fin n → E(d), grad i (Function.update xbar i x) ∂μΠ(d, n, μ)) k := by
      ext μ; change _ = (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ i : Fin n, _)
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [wassersteinPiIntegral_apply]
      have hint : Integrable (fun xbar : Fin n → E(d) ↦
          grad i (Function.update xbar i x)) μΠ(d, n, μ) :=
        (integrable_const M₁').mono' (((hgrad_cont i).comp (continuous_pi_update i continuous_id
          continuous_const)).aestronglyMeasurable)
          (.of_forall fun _ ↦ (hM₁ i _).trans (le_max_left M₁ 0))
      exact (EuclideanSpace.proj k).integral_comp_comm hint
    have hdf_eq : (fun (μ : P₂(d)) (y : E(d)) ↦ ∑ i : Fin n, ∑ j : Fin n, ∫ xbar : Fin n → E(d),
          (if i = j then (0 : E(d)) else WithLp.toLp 2 fun l ↦
            hess i j (Function.update (Function.update xbar j y) i x) k l) ∂μΠ(d, n, μ)) =
        fun (μ : P₂(d)) (y : E(d)) ↦ WithLp.toLp 2 fun l ↦ (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : M(d)) else Matrix.of fun k' l' ↦ ∫ xbar : Fin n → E(d),
            hess i j (Function.update (Function.update xbar i x) j y) k' l' ∂μΠ(d, n, μ)) k l := by
      ext μ y l; change (EuclideanSpace.proj (𝕜 := ℝ) l) (∑ i : Fin n, _) = _
      rw [map_sum]; simp only [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, Matrix.of_apply]
        simp_rw [fun xbar : Fin n → E(d) ↦ Function.update_comm (Ne.symm hij) y x xbar]
        have hint : Integrable (fun xbar : Fin n → E(d) ↦ WithLp.toLp 2 fun l' ↦
            hess i j (Function.update (Function.update xbar i x) j y) k l') μΠ(d, n, μ) :=
          (integrable_const M₂').mono' (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l' ↦
            (show Continuous fun A : M(d) ↦ A k l' from (continuous_apply l').comp
              (continuous_apply k)).comp ((hhess_cont i j).comp
                (continuous_pi_update j (continuous_pi_update i continuous_id continuous_const)
                  continuous_const)))).aestronglyMeasurable)
          (.of_forall fun _ ↦ matrix_row_norm_le (hM₂ i j _) k)
        exact ((EuclideanSpace.proj l).integral_comp_comm hint).symm
    rwa [hf_eq, hdf_eq] at hsum
  · have hstep : ∀ i : Fin n, HasFDerivAt
        (fun x' ↦ ∫ xbar : Fin n → E(d), grad i (Function.update xbar i x') ∂μΠ(d, n, μ))
        (Matrix.toEuclideanLin (Matrix.of fun k l ↦ ∫ xbar : Fin n → E(d),
          hess i i (Function.update xbar i x) k l ∂μΠ(d, n, μ))).toContinuousLinearMap x :=
      fun i ↦ by
        let toCLM : M(d) →L[ℝ] (E(d) →L[ℝ] E(d)) :=
          (LinearMap.toContinuousLinearMap.toLinearMap.comp
            Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap
        have hhess_meas : AEStronglyMeasurable (fun xbar : Fin n → E(d) ↦
            toCLM (hess i i (Function.update xbar i x))) μΠ(d, n, μ) :=
          (toCLM.continuous.comp ((hhess_cont i i).comp
            (continuous_pi_update i continuous_id continuous_const))).aestronglyMeasurable
        refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μΠ(d, n, μ))
          (s := Set.univ) (x₀ := x) (F := fun x' xbar ↦ grad i (Function.update xbar i x'))
          (F' := fun x' xbar ↦ toCLM (hess i i (Function.update xbar i x')))
          (bound := fun _ ↦ M₂') Filter.univ_mem (.of_forall fun _ ↦ ((hgrad_cont i).comp
            (continuous_pi_update i continuous_id continuous_const)).aestronglyMeasurable)
          ((integrable_const M₁').mono' (((hgrad_cont i).comp
            (continuous_pi_update i continuous_id continuous_const)).aestronglyMeasurable)
            (.of_forall fun _ ↦ (hM₁ i _).trans (le_max_left M₁ 0)))
          hhess_meas (.of_forall fun _ _ _ ↦ hM₂' i i _) (integrable_const M₂')
          (.of_forall fun xbar x' _ ↦ by
            simpa [Function.update_self, Function.update_idem, toCLM] using
              hgrad_hess i i (Function.update xbar i x'))).congr_fderiv ?_
        ext v k
        have hint_clm : Integrable (fun xbar : Fin n → E(d) ↦
            toCLM (hess i i (Function.update xbar i x))) μΠ(d, n, μ) :=
          (integrable_const M₂').mono' hhess_meas (.of_forall fun _ ↦ hM₂' i i _)
        have heval : ((∫ xbar : Fin n → E(d), toCLM (hess i i (Function.update xbar i x))
            ∂μΠ(d, n, μ)) v) k = ∫ xbar : Fin n → E(d),
            (toCLM (hess i i (Function.update xbar i x)) v) k ∂μΠ(d, n, μ) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) k : E(d) →L[ℝ] ℝ).comp
            (ContinuousLinearMap.apply ℝ E(d) v)).integral_comp_comm hint_clm).symm
        rw [heval]
        have hlin_apply : ∀ A : M(d), ((Matrix.toEuclideanLin A) v) k = ∑ l : Fin d, A k l * v l :=
          fun A ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp_rw [show ∀ xbar : Fin n → E(d), (toCLM (hess i i (Function.update xbar i x)) v) k =
          ∑ l : Fin d, hess i i (Function.update xbar i x) k l * v l from fun _ ↦ hlin_apply _]
        change _ = ((Matrix.toEuclideanLin _) v) k; rw [hlin_apply]; simp only [Matrix.of_apply]
        have hint_e : ∀ l : Fin d, Integrable (fun xbar : Fin n → E(d) ↦
            hess i i (Function.update xbar i x) k l * v l) μΠ(d, n, μ) := fun l ↦ by
          have hcont_kl : Continuous (fun xbar : Fin n → E(d) ↦
              hess i i (Function.update xbar i x) k l) :=
            (show Continuous fun A : M(d) ↦ A k l from (continuous_apply l).comp
              (continuous_apply k)).comp ((hhess_cont i i).comp
                (continuous_pi_update i continuous_id continuous_const))
          exact ((integrable_const M₂').mono' hcont_kl.aestronglyMeasurable (.of_forall fun xbar ↦
            by
              simpa [Real.norm_eq_abs] using hhess_entry i i (Function.update xbar i x) k l)
            ).mul_const (v l)
        rw [integral_finsetSum Finset.univ fun l _ ↦ hint_e l]
        exact Finset.sum_congr rfl fun l _ ↦ integral_mul_const (v l) _
    simpa [map_sum] using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hstep i
  · refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hc := continuousOn_integral_pi_matrix (S := (Set.univ : Set E(d)))
      (F := fun x xbar ↦ hess i i (Function.update xbar i x))
      (((hhess_cont i i).comp (continuous_pi_update i continuous_snd continuous_fst)).continuousOn)
      fun _ _ _ k l ↦ hhess_entry i i _ k l
    rw [Set.univ_prod_univ, continuousOn_univ] at hc
    exact hc.comp (continuous_snd.prodMk continuous_fst)
  · refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij, continuous_const]
    · simp only [hij, ↓reduceIte]
      have hc := continuousOn_integral_pi_matrix (S := (Set.univ : Set (E(d) × E(d))))
        (F := fun xy xbar ↦ hess i j (Function.update (Function.update xbar i xy.1) j xy.2))
        (((hhess_cont i j).comp (continuous_pi_update j
          (continuous_pi_update i continuous_snd (continuous_fst.comp continuous_fst))
          (continuous_snd.comp continuous_fst))).continuousOn) fun _ _ _ k l ↦ hhess_entry i j _ k l
      rw [Set.univ_prod_univ, continuousOn_univ] at hc
      exact hc.comp (continuous_snd.prodMk continuous_fst)

/-- **Parabolic $C^{1,2}_b$ regularity of time-dependent $n$-fold product functionals**: if $u$
has jointly continuous, uniformly bounded `ut`, `grad`, and `hess` on $[0, T]$, then
$(t, \mu) \mapsto \int u(t, \cdot)\,\mathrm{d}\mu^{\otimes n}$ satisfies `IsLionsTimeC12BddOn`. -/
theorem isLionsTimeC12BddOn_wassersteinPiIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) {d : ℕ} (n : ℕ) {u ut : ℝ → (Fin n → E(d)) → ℝ}
    {grad : ℝ → Fin n → (Fin n → E(d)) → E(d)} {hess : ℝ → Fin n → Fin n → (Fin n → E(d)) → M(d)}
    (hu_t : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ u s x) (ut t x) (Set.Icc 0 T) t)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ i x,
      HasFDerivAt (fun y ↦ u t (Function.update x i y)) (innerSL ℝ (grad t i x)) (x i))
    (hgrad_hess : ∀ t ∈ Set.Icc 0 T, ∀ i j x, HasFDerivAt (fun y ↦ grad t i (Function.update x j y))
      (Matrix.toEuclideanLin (hess t i j x)).toContinuousLinearMap (x j))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc 0 T ×ˢ Set.univ))
    (hgrad_cont : ∀ i, ContinuousOn (Function.uncurry fun t x ↦ grad t i x) (Set.Icc 0 T ×ˢ .univ))
    (hhess_cont : ∀ i j, ContinuousOn (Function.uncurry fun t x ↦ hess t i j x)
      (Set.Icc 0 T ×ˢ .univ)) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ t ∈ Set.Icc 0 T, ∀ x, |ut t x| ≤ M₀)
    (hM₁ : ∀ t ∈ Set.Icc 0 T, ∀ i x, ‖grad t i x‖ ≤ M₁) (hM₂ : ∀ t ∈ Set.Icc 0 T, ∀ i j x,
      ‖(Matrix.toEuclideanLin (hess t i j x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsTimeC12BddOn P T (fun t μ ↦ wassersteinPiIntegral n μ (u t))
      (fun t μ ↦ wassersteinPiIntegral n μ (ut t))
      (fun t μ x ↦ ∑ i : Fin n, ∫ xbar, grad t i (Function.update xbar i x) ∂μΠ(d, n, μ))
      (fun t μ x ↦ ∑ i : Fin n, Matrix.of fun k l ↦ ∫ xbar,
        hess t i i (Function.update xbar i x) k l ∂μΠ(d, n, μ))
      (fun t μ x y ↦ ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else Matrix.of fun k l ↦ ∫ xbar,
        hess t i j (Function.update (Function.update xbar i x) j y) k l ∂μΠ(d, n, μ)) := by
  classical
  set M₀' : ℝ := max M₀ 0; set M₁' : ℝ := max M₁ 0; set M₂' : ℝ := max M₂ 0
  have hM₀'_nn : 0 ≤ M₀' := le_max_right M₀ 0; have hM₁'_nn : 0 ≤ M₁' := le_max_right M₁ 0
  have hM₂'_nn : 0 ≤ M₂' := le_max_right M₂ 0
  have hu_t_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x, |u s x - u t x| ≤ M₀' * |s - t| :=
    fun t ht s hs x ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hu_t x r hr)
        (fun r hr ↦ by rw [Real.norm_eq_abs]; exact (hM₀ r hr x).trans (le_max_left M₀ 0))
        (convex_Icc 0 T) ht hs
  have hu_x_lip : ∀ t ∈ Set.Icc 0 T, ∀ x z, |u t x - u t z| ≤ ∑ i : Fin n, M₁' * ‖x i - z i‖ :=
    fun t ht x z ↦ by
      simpa [max_eq_left hM₁'_nn] using norm_sub_le_sum_of_hasFDerivAt_update (M := M₁')
        (D := fun i y ↦ innerSL ℝ (grad t i y)) (hu_grad t ht) (fun i y ↦
          ContinuousLinearMap.opNorm_le_bound _ hM₁'_nn fun v ↦ by
            simpa [innerSL_apply_apply, Real.norm_eq_abs] using
              (abs_real_inner_le_norm (grad t i y) v).trans
                (mul_le_mul_of_nonneg_right ((hM₁ t ht i y).trans (le_max_left M₁ 0))
                  (norm_nonneg v))) x z
  have hf_cont : ContinuousOn (Function.uncurry fun t (μ : P₂(d)) ↦ wassersteinPiIntegral n μ (u t))
      (Set.Icc 0 T ×ˢ Set.univ) := by
    let K : ℝ≥0 := ⟨M₀' + n * M₁', by positivity⟩
    refine (LipschitzOnWith.of_dist_le_mul (K := K)
      fun ⟨t, μ⟩ ⟨ht, _⟩ ⟨t₀, μ₀⟩ ⟨ht₀, _⟩ ↦ ?_).continuousOn
    have hint_t := integrable_of_pi_lipschitz μ (hu_x_lip t ht)
    have hint_t0 := integrable_of_pi_lipschitz μ (hu_x_lip t₀ ht₀)
    have hdist_t : |t - t₀| ≤ dist (t, μ) (t₀, μ₀) := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hdist_μ : dist μ μ₀ ≤ dist (t, μ) (t₀, μ₀) := by rw [Prod.dist_eq]; exact le_max_right _ _
    have h1 : |wassersteinPiIntegral n μ (u t) - wassersteinPiIntegral n μ (u t₀)| ≤
        M₀' * dist (t, μ) (t₀, μ₀) := by
      rw [wassersteinPiIntegral_apply, wassersteinPiIntegral_apply, ← integral_sub hint_t hint_t0]
      exact (abs_integral_le_integral_abs.trans ((integral_mono (hint_t.sub hint_t0).abs
        (integrable_const (M₀' * |t - t₀|)) fun x ↦ hu_t_lip t₀ ht₀ t ht x).trans_eq
        (by simp))).trans (mul_le_mul_of_nonneg_left hdist_t hM₀'_nn)
    have h2_base : |wassersteinPiIntegral n μ (u t₀) - wassersteinPiIntegral n μ₀ (u t₀)| ≤
        (n * M₁') * dist μ μ₀ := by
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        abs_wassersteinPiIntegral_sub_le_wassersteinSpace_two n μ μ₀ (hu_x_lip t₀ ht₀)
    have h2 : |wassersteinPiIntegral n μ (u t₀) - wassersteinPiIntegral n μ₀ (u t₀)| ≤
        (n * M₁') * dist (t, μ) (t₀, μ₀) :=
      h2_base.trans (mul_le_mul_of_nonneg_left hdist_μ (by positivity))
    rw [Function.uncurry_apply_pair, Real.dist_eq]
    change |wassersteinPiIntegral n μ (u t) - wassersteinPiIntegral n μ₀ (u t₀)| ≤
      (M₀' + n * M₁') * dist (t, μ) (t₀, μ₀)
    exact ((abs_sub_le _ (wassersteinPiIntegral n μ (u t₀)) _).trans
      (add_le_add h1 h2)).trans_eq (add_mul _ _ _).symm
  have hdt : ∀ (μ : P₂(d)), ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun s ↦ wassersteinPiIntegral n μ (u s)) (wassersteinPiIntegral n μ (ut t))
      (Set.Icc 0 T) t := fun μ t ht ↦ by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hcongr : ∀ᶠ s in 𝓝[Set.Icc 0 T \ {t}] t,
        slope (fun r ↦ wassersteinPiIntegral n μ (u r)) t s =
          ∫ xbar : Fin n → E(d), slope (fun r ↦ u r xbar) t s ∂μΠ(d, n, μ) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [slope_def_field, wassersteinPiIntegral_apply,
        ← integral_sub (integrable_of_pi_lipschitz μ (hu_x_lip s hs.1))
          (integrable_of_pi_lipschitz μ (hu_x_lip t ht)), ← integral_div]
    rw [tendsto_congr' hcongr, wassersteinPiIntegral_apply]
    refine tendsto_integral_filter_of_norm_le_const (μ := μΠ(d, n, μ)) ?_ ⟨M₀', ?_⟩
      (.of_forall fun xbar ↦ hasDerivWithinAt_iff_tendsto_slope.1 (hu_t xbar t ht))
    · filter_upwards [self_mem_nhdsWithin] with s hs; simp_rw [slope_def_field]
      exact (((continuous_of_pi_lipschitz (hu_x_lip s hs.1)).sub
        (continuous_of_pi_lipschitz (hu_x_lip t ht))).div_const (s - t)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs; refine .of_forall fun xbar ↦ ?_
      rw [slope_def_field, Real.norm_eq_abs, abs_div]
      exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs.2))).2 (hu_t_lip t ht s hs.1 xbar)
  have hhess_entry : ∀ t ∈ Set.Icc 0 T, ∀ i j x k l, |hess t i j x k l| ≤ M₂' :=
    fun t ht i j x k l ↦ matrix_entry_abs_le (hM₂ t ht i j x) k l
  have hswap1 : Continuous fun p : ℝ × P₂(d) × E(d) ↦ ((p.1, p.2.2), p.2.1) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  have hswap2 : Continuous fun p : ℝ × P₂(d) × E(d) × E(d) ↦ ((p.1, p.2.2), p.2.1) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  refine ⟨⟨hf_cont, fun t ht ↦ isLionsC2On_wassersteinPiIntegral P n (hu_grad t ht)
      (hgrad_hess t ht) (fun i j ↦ (hhess_cont i j).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩) (hM₁ t ht) (hM₂ t ht),
    hdt, continuousOn_integral_pi_scalar hut_cont hM₀,
    continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_integral_pi_euclidean
      (S := Set.Icc 0 T ×ˢ (Set.univ : Set E(d)))
      (F := fun tx xbar ↦ grad tx.1 i (Function.update xbar i tx.2)) ((hgrad_cont i).comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_pi_update i continuous_snd
          (continuous_snd.comp continuous_fst))).continuousOn fun p hp ↦ ⟨hp.1.1, trivial⟩)
      fun p hp _ ↦ (hM₁ p.1 hp.1 i _).trans (le_max_left M₁ 0)).comp hswap1.continuousOn
        fun p hp ↦ ⟨⟨hp.1, trivial⟩, trivial⟩,
    continuousOn_finsetSum Finset.univ fun i _ ↦ (continuousOn_integral_pi_matrix
      (S := Set.Icc 0 T ×ˢ (Set.univ : Set E(d)))
      (F := fun tx xbar ↦ hess tx.1 i i (Function.update xbar i tx.2)) ((hhess_cont i i).comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_pi_update i continuous_snd
          (continuous_snd.comp continuous_fst))).continuousOn fun p hp ↦ ⟨hp.1.1, trivial⟩)
      fun p hp _ k l ↦ hhess_entry p.1 hp.1 i i _ k l).comp hswap1.continuousOn
        fun p hp ↦ ⟨⟨hp.1, trivial⟩, trivial⟩,
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦ by
      by_cases hij : i = j
      · simp [hij, continuousOn_const]
      · simp only [hij, ↓reduceIte]
        exact (continuousOn_integral_pi_matrix (S := Set.Icc 0 T ×ˢ (Set.univ : Set (E(d) × E(d))))
          (F := fun txy xbar ↦ hess txy.1 i j
            (Function.update (Function.update xbar i txy.2.1) j txy.2.2)) ((hhess_cont i j).comp
              ((continuous_fst.comp continuous_fst).prodMk (continuous_pi_update j
                (continuous_pi_update i continuous_snd (continuous_fst.comp (continuous_snd.comp
                  continuous_fst))) (continuous_snd.comp (continuous_snd.comp
                    continuous_fst)))).continuousOn fun p hp ↦ ⟨hp.1.1, trivial⟩)
          fun p hp _ k l ↦ hhess_entry p.1 hp.1 i j _ k l).comp hswap2.continuousOn
          fun p hp ↦ ⟨⟨hp.1, trivial⟩, trivial⟩⟩,
    max M₀' (max (n * M₁') (max (n * M₂') (n ^ 2 * M₂'))), fun t ht μ x y k l ↦ ⟨
      (abs_wassersteinPiIntegral_le_of_bound n μ fun xbar ↦
        (hM₀ t ht xbar).trans (le_max_left M₀ 0)).trans (le_max_left _ _),
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦ M₁') fun i _ ↦
        (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M₁') (.of_forall fun _ ↦
            (hM₁ t ht i _).trans (le_max_left M₁ 0))).trans_eq (by simp))).trans_eq
        (by simp))).trans ((le_max_left _ _).trans (le_max_right _ _)), by
        simp only [Matrix.sum_apply, Matrix.of_apply]
        exact ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin n ↦ M₂')
          fun i _ ↦ abs_wassersteinPiIntegral_le_of_bound n μ fun _ ↦
            hhess_entry t ht i i _ k l).trans_eq (by simp))).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), by
        simp only [Matrix.sum_apply]
        have hj_le : ∀ (i j : Fin n), |(if i = j then (0 : M(d)) else Matrix.of fun k' l' ↦
            ∫ xbar, hess t i j (Function.update (Function.update xbar i x) j y) k' l'
              ∂μΠ(d, n, μ)) k l| ≤ M₂' := fun i j ↦ by
          by_cases hij : i = j
          · simp [hij, hM₂'_nn]
          · simp only [hij, ↓reduceIte, Matrix.of_apply]
            exact abs_wassersteinPiIntegral_le_of_bound n μ fun _ ↦ hhess_entry t ht i j _ k l
        exact ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ : Fin n ↦ (n : ℝ) * M₂') fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ : Fin n ↦ M₂') fun j _ ↦ hj_le i j).trans_eq
            (by simp))).trans_eq (by simp; ring))).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩

/-- **Local parabolic $C^{1,2}_{\mathrm{b,loc}}$ regularity of time-dependent $n$-fold product
functionals** via `IsLionsTimeC12BddOn.toLoc`. -/
theorem isLionsTimeC12LocOn_wassersteinPiIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) {d : ℕ} (n : ℕ) {u ut : ℝ → (Fin n → E(d)) → ℝ}
    {grad : ℝ → Fin n → (Fin n → E(d)) → E(d)} {hess : ℝ → Fin n → Fin n → (Fin n → E(d)) → M(d)}
    (hu_t : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ u s x) (ut t x) (Set.Icc 0 T) t)
    (hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ i x,
      HasFDerivAt (fun y ↦ u t (Function.update x i y)) (innerSL ℝ (grad t i x)) (x i))
    (hgrad_hess : ∀ t ∈ Set.Icc 0 T, ∀ i j x, HasFDerivAt (fun y ↦ grad t i (Function.update x j y))
      (Matrix.toEuclideanLin (hess t i j x)).toContinuousLinearMap (x j))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc 0 T ×ˢ Set.univ))
    (hgrad_cont : ∀ i, ContinuousOn (Function.uncurry fun t x ↦ grad t i x) (Set.Icc 0 T ×ˢ .univ))
    (hhess_cont : ∀ i j, ContinuousOn (Function.uncurry fun t x ↦ hess t i j x)
      (Set.Icc 0 T ×ˢ .univ)) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ t ∈ Set.Icc 0 T, ∀ x, |ut t x| ≤ M₀)
    (hM₁ : ∀ t ∈ Set.Icc 0 T, ∀ i x, ‖grad t i x‖ ≤ M₁) (hM₂ : ∀ t ∈ Set.Icc 0 T, ∀ i j x,
      ‖(Matrix.toEuclideanLin (hess t i j x)).toContinuousLinearMap‖ ≤ M₂) :
    IsLionsTimeC12LocOn P T (fun t μ ↦ wassersteinPiIntegral n μ (u t))
      (fun t μ ↦ wassersteinPiIntegral n μ (ut t))
      (fun t μ x ↦ ∑ i : Fin n, ∫ xbar, grad t i (Function.update xbar i x) ∂μΠ(d, n, μ))
      (fun t μ x ↦ ∑ i : Fin n, Matrix.of fun k l ↦ ∫ xbar,
        hess t i i (Function.update xbar i x) k l ∂μΠ(d, n, μ))
      (fun t μ x y ↦ ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else Matrix.of fun k l ↦ ∫ xbar,
        hess t i j (Function.update (Function.update xbar i x) j y) k l ∂μΠ(d, n, μ)) :=
  (isLionsTimeC12BddOn_wassersteinPiIntegral P T n hu_t hu_grad hgrad_hess
    hut_cont hgrad_cont hhess_cont hM₀ hM₁ hM₂).toLoc

end ProductLions

/-! ### Positive and negative product-measure witnesses -/

section Witnesses

private lemma abs_mul_three_le_one {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b * c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have hab : |a| * |b| ≤ 1 := by nlinarith [abs_nonneg a, abs_nonneg b]
  nlinarith [abs_nonneg c]

/-- **Positive two-particle parabolic witness**: for $n = 2, d = 1$,
$V(t, \mu) = \int \cos(t)\sin(x_0)\sin(x_1)\,\mathrm{d}\mu^{\otimes 2}$ satisfies
`IsLionsTimeC12BddOn P T`. -/
theorem isLionsTimeC12BddOn_cos_sin_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) :
    IsLionsTimeC12BddOn P T
      (fun t (μ : P₂(1)) ↦ wassersteinPiIntegral 2 μ
        (fun x ↦ Real.cos t * Real.sin (x 0 0) * Real.sin (x 1 0)))
      (fun t (μ : P₂(1)) ↦ wassersteinPiIntegral 2 μ
        (fun x ↦ -Real.sin t * Real.sin (x 0 0) * Real.sin (x 1 0)))
      (fun t (μ : P₂(1)) x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * Real.cos t * Real.cos (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)))
      (fun t (μ : P₂(1)) x ↦ Matrix.of fun _ _ : Fin 1 ↦
        -2 * Real.cos t * Real.sin (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)))
      (fun t (_ : P₂(1)) x y ↦ Matrix.of fun _ _ : Fin 1 ↦
        2 * Real.cos t * Real.cos (x 0) * Real.cos (y 0)) := by
  let grad : ℝ → Fin 2 → (Fin 2 → E(1)) → E(1) := fun t i x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
    if i = 0 then Real.cos t * Real.cos (x 0 0) * Real.sin (x 1 0)
    else Real.cos t * Real.sin (x 0 0) * Real.cos (x 1 0)
  let hess : ℝ → Fin 2 → Fin 2 → (Fin 2 → E(1)) → M(1) := fun t i j x ↦
    Matrix.of fun _ _ : Fin 1 ↦ if i = j then -Real.cos t * Real.sin (x 0 0) * Real.sin (x 1 0)
      else Real.cos t * Real.cos (x 0 0) * Real.cos (x 1 0)
  let hproj : E(1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let htoLp : ℝ →L[ℝ] E(1) := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have hgrad_c : ∀ t i, Continuous (grad t i) := fun t i ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ by dsimp only [grad]; split_ifs <;> fun_prop)
  have hgrad_norm : ∀ (t : ℝ) (i : Fin 2) (x : Fin 2 → E(1)), ‖grad t i x‖ ≤ 1 := fun t i x ↦ by
    rw [EuclideanSpace.norm_eq]; fin_cases i <;>
    simpa [grad, Real.norm_eq_abs, sq_abs] using abs_mul_three_le_one (Real.abs_cos_le_one _)
      (by first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _)
      (by first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _)
  have hmain := isLionsTimeC12BddOn_wassersteinPiIntegral P T 2
    (u := fun t x ↦ Real.cos t * Real.sin (x 0 0) * Real.sin (x 1 0))
    (ut := fun t x ↦ -Real.sin t * Real.sin (x 0 0) * Real.sin (x 1 0))
    (grad := grad) (hess := hess) (M₀ := 1) (M₁ := 1) (M₂ := 1)
    (fun x t _ ↦ by simpa [mul_assoc] using (((Real.hasDerivAt_cos t).mul_const
      (Real.sin (x 0 0))).mul_const (Real.sin (x 1 0))).hasDerivWithinAt)
    (fun t _ i x ↦ by
      have hsc : ∀ {φ : ℝ → ℝ} {c : ℝ} {z : E(1)}, HasDerivAt φ c (hproj z) →
          HasFDerivAt (fun y : E(1) ↦ φ (hproj y)) (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ c))
            z := fun hd ↦ (hd.comp_hasFDerivAt _ (hproj.hasFDerivAt (x := _))).congr_fderiv
          (by ext v; simp [hproj, innerSL_apply_apply, PiLp.inner_apply, mul_comm])
      fin_cases i
      · exact (hsc (((Real.hasDerivAt_sin (x 0 0)).const_mul (Real.cos t)).mul_const
          (Real.sin (x 1 0)))).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp [hproj])
      · exact (hsc ((Real.hasDerivAt_sin (x 1 0)).const_mul
          (Real.cos t * Real.sin (x 0 0)))).congr_of_eventuallyEq
          (.of_forall fun _ ↦ by simp [hproj, mul_assoc]))
    (fun t _ i j x ↦ by
      have hvec : ∀ {g : (Fin 2 → E(1)) → E(1)} {φ : ℝ → ℝ} {c c' : ℝ},
          HasDerivAt φ c (hproj (x j)) → c = c' →
          (∀ y : E(1), g (Function.update x j y) = htoLp (φ (hproj y))) →
          HasFDerivAt (fun y : E(1) ↦ g (Function.update x j y))
            (Matrix.toEuclideanLin (Matrix.of fun _ _ : Fin 1 ↦ c')).toContinuousLinearMap (x j) :=
        fun {g φ c c'} hd hcc hfg ↦ ((htoLp.hasFDerivAt.comp (x j)
          (hd.comp_hasFDerivAt (x j) (hproj.hasFDerivAt (x := x j)))).congr_fderiv
            (by subst hcc; ext v k; fin_cases k; simp [htoLp, hproj, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct])).congr_of_eventuallyEq
          (.of_forall hfg)
      fin_cases i <;> fin_cases j
      · exact hvec (((Real.hasDerivAt_cos (x 0 0)).const_mul (Real.cos t)).mul_const
          (Real.sin (x 1 0))) (by simp) fun _ ↦ by ext k; fin_cases k; simp [grad, htoLp, hproj]
      · exact hvec ((Real.hasDerivAt_sin (x 1 0)).const_mul (Real.cos t * Real.cos (x 0 0)))
          (by simp) fun _ ↦ by ext k; fin_cases k; simp [grad, htoLp, hproj, mul_assoc]
      · exact hvec (((Real.hasDerivAt_sin (x 0 0)).const_mul (Real.cos t)).mul_const
          (Real.cos (x 1 0))) (by simp) fun _ ↦ by ext k; fin_cases k; simp [grad, htoLp, hproj]
      · exact hvec ((Real.hasDerivAt_cos (x 1 0)).const_mul (Real.cos t * Real.sin (x 0 0)))
          (by simp) fun _ ↦ by ext k; fin_cases k; simp [grad, htoLp, hproj, mul_assoc])
    (by dsimp only [Function.uncurry]; fun_prop :
      Continuous (Function.uncurry fun t (x : Fin 2 → E(1)) ↦
        -Real.sin t * Real.sin (x 0 0) * Real.sin (x 1 0))).continuousOn
    (fun i ↦ by fin_cases i <;> exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by
      dsimp only [Function.uncurry, grad]; split_ifs <;> fun_prop)).continuousOn)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> exact (continuous_pi fun _ ↦ continuous_pi
      fun _ ↦ by dsimp only [Function.uncurry, hess, Matrix.of_apply]; split_ifs <;>
        fun_prop).continuousOn)
    (fun t _ x ↦ by simpa only [neg_mul] using (abs_neg _).trans_le (abs_mul_three_le_one
      (Real.abs_sin_le_one t) (Real.abs_sin_le_one (x 0 0)) (Real.abs_sin_le_one (x 1 0))))
    (fun t _ i x ↦ hgrad_norm t i x)
    (fun t _ i j x ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      have hentry : |hess t i j x 0 0| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> dsimp only [hess, Matrix.of_apply] <;> first
          | simpa only [↓reduceIte, neg_mul] using (abs_neg _).trans_le (abs_mul_three_le_one
              (Real.abs_cos_le_one t) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
          | exact abs_mul_three_le_one (Real.abs_cos_le_one t) (Real.abs_cos_le_one _)
              (Real.abs_cos_le_one _)
      rw [show ‖(Matrix.toEuclideanLin (hess t i j x)).toContinuousLinearMap v‖ =
          |hess t i j x 0 0| * |v 0| by
        rw [EuclideanSpace.norm_eq]; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Real.norm_eq_abs, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))], one_mul]
      exact (mul_le_mul_of_nonneg_right hentry (abs_nonneg _)).trans
        (by rw [one_mul]; exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v 0)))
  have heval_sin : ∀ (μ : P₂(1)) (i : Fin 2),
      (∫ xbar : Fin 2 → E(1), Real.sin (xbar i 0) ∂μΠ(1, 2, μ)) =
        wassersteinIntegral μ (fun z ↦ Real.sin (z 0)) := fun μ i ↦ integral_comp_eval
    (μ := fun _ : Fin 2 ↦ ((μ : ProbabilityMeasure E(1)) : Measure E(1))) (i := i)
    (f := fun z : E(1) ↦ Real.sin (z 0))
    (Real.continuous_sin.comp hproj.continuous).aestronglyMeasurable
  have hdμ_eq : (fun t (μ : P₂(1)) x ↦ ∑ i : Fin 2, ∫ xbar : Fin 2 → E(1),
        grad t i (Function.update xbar i x) ∂μΠ(1, 2, μ)) = fun t (μ : P₂(1)) x ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * Real.cos t * Real.cos (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)) := by
    ext t μ x k; fin_cases k
    have hint : ∀ i : Fin 2, Integrable (fun xbar : Fin 2 → E(1) ↦
        grad t i (Function.update xbar i x)) μΠ(1, 2, μ) := fun i ↦ (integrable_const 1).mono'
      ((hgrad_c t i).comp
        (continuous_pi_update i continuous_id continuous_const)).aestronglyMeasurable
      (.of_forall fun _ ↦ hgrad_norm t i _)
    have hlhs : (∑ i : Fin 2, ∫ xbar : Fin 2 → E(1), grad t i (Function.update xbar i x)
        ∂μΠ(1, 2, μ)) 0 =
        (∫ xbar : Fin 2 → E(1), (grad t 0 (Function.update xbar 0 x)) 0 ∂μΠ(1, 2, μ)) +
        (∫ xbar : Fin 2 → E(1), (grad t 1 (Function.update xbar 1 x)) 0 ∂μΠ(1, 2, μ)) := by
      rw [Fin.sum_univ_two, PiLp.add_apply]
      exact congrArg₂ (· + ·) (hproj.integral_comp_comm (hint 0)).symm
        (hproj.integral_comp_comm (hint 1)).symm
    simpa only [Fin.zero_eta, PiLp.toLp_apply] using hlhs.trans (by
      simp only [grad, ↓reduceIte, (by decide : ¬ (1 : Fin 2) = 0),
        Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), integral_const_mul,
        integral_mul_const, heval_sin μ 0, heval_sin μ 1]; ring)
  have hdx_eq : (fun t (μ : P₂(1)) x ↦ ∑ i : Fin 2, Matrix.of fun k l ↦
        ∫ xbar : Fin 2 → E(1), hess t i i (Function.update xbar i x) k l ∂μΠ(1, 2, μ)) =
      fun t (μ : P₂(1)) x ↦ Matrix.of fun _ _ : Fin 1 ↦
        -2 * Real.cos t * Real.sin (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)) := by
    ext t μ x k l; fin_cases k; fin_cases l
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.of_apply, hess, ↓reduceIte,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), integral_const_mul, integral_mul_const,
      heval_sin μ 0, heval_sin μ 1]; ring
  have hd2_eq : (fun t (μ : P₂(1)) x y ↦ ∑ i : Fin 2, ∑ j : Fin 2, if i = j then (0 : M(1)) else
        Matrix.of fun k l ↦ ∫ xbar : Fin 2 → E(1),
          hess t i j (Function.update (Function.update xbar i x) j y) k l ∂μΠ(1, 2, μ)) =
      fun t (_ : P₂(1)) x y ↦ Matrix.of fun _ _ : Fin 1 ↦
        2 * Real.cos t * Real.cos (x 0) * Real.cos (y 0) := by
    ext t μ x y k l; fin_cases k; fin_cases l; simp [Fin.sum_univ_two, hess]; ring
  rwa [hdμ_eq, hdx_eq, hd2_eq] at hmain

/-- **Positive two-particle stationary witness**: for $n = 2, d = 1$,
$\mu \mapsto \int \sin(x_0)\sin(x_1)\,\mathrm{d}\mu^{\otimes 2}$ belongs to
$\mathbb{C}^2(\mathcal{P}_2(\mathbb{R}^1))$. -/
theorem isLionsC2On_sin_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : IsLionsC2On P
      (fun μ : P₂(1) ↦ wassersteinPiIntegral 2 μ (fun x ↦ Real.sin (x 0 0) * Real.sin (x 1 0)))
      (fun μ x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * Real.cos (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)))
      (fun μ x ↦ Matrix.of fun _ _ : Fin 1 ↦
        -2 * Real.sin (x 0) * wassersteinIntegral μ (fun z ↦ Real.sin (z 0)))
      (fun _ x y ↦ Matrix.of fun _ _ : Fin 1 ↦ 2 * Real.cos (x 0) * Real.cos (y 0)) := by
  simpa [Real.cos_zero, one_mul] using
    (isLionsTimeC12BddOn_cos_sin_prod P 1).1.2.1 0 ⟨le_rfl, zero_le_one⟩

/-- **Negative product-measure witness**: for $n = 1, d = 1$,
$\mu \mapsto \mathcal{I}_1(\mu; x \mapsto |x_0|)$ fails `HasLionsDerivOnSpace P`. -/
theorem not_hasLionsDerivOnSpace_wassersteinPiIntegral_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : ¬ ∃ df : P₂(1) → E(1) → E(1), HasLionsDerivOnSpace P
      (fun μ : P₂(1) ↦ wassersteinPiIntegral 1 μ (fun x : Fin 1 → E(1) ↦ |x 0 0|)) df := by
  rw [show (fun μ : P₂(1) ↦ wassersteinPiIntegral 1 μ (fun x : Fin 1 → E(1) ↦ |x 0 0|)) =
      fun μ : P₂(1) ↦ wassersteinIntegral μ (fun z : E(1) ↦ |z 0|) from funext fun μ ↦
    integral_comp_eval (μ := fun _ : Fin 1 ↦ ((μ : ProbabilityMeasure E(1)) : Measure E(1)))
      (i := 0) (f := fun z : E(1) ↦ |z 0|)
      (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 1)).continuous).aestronglyMeasurable]
  exact not_hasLionsDerivOnSpace_abs_coord P zero_lt_one

end Witnesses
end PaperLib.ProbabilityTheory
