module

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Jordan
public import PaperLib.AlgebraicGeometry.Real.RealDessin.Valency

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Split Real Rational Maps: Local Vertex Valency, Finiteness, and Branch Arcs

Local vertex valency, branch-component finiteness, arc-component correspondence, and nested-branch
Jordan separation for regular split real rational maps
$\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$:

* Every simple finite real non-special critical point $c \in \mathbb{R}$ has a unique incident
  upper-half-plane branch component ($\mathrm{val}_+(c) = 1$).
* Every special point $r_k \in \mathbb{RP}^1$ (zero or pole of order $|\lambda_k|$) has exactly
  $|\lambda_k| - 1$ incident upper-half-plane branch components
  ($\mathrm{val}_+(r_k) = |\lambda_k| - 1$), separated globally by the distinct integer levels of
  the harmonic argument $\Theta$.
* When $|\iota| \ge 2$ and all finite non-special critical points are real, the collection of all
  upper-half-plane branch components is finite, `AreDessinNeighbors` is characterized both by
  positivity of `upperPairBranchCount` and by existence of an `IsUpperBranchArc`, every
  `IsUpperBranchArc` parametrizes a unique upper branch component, and any other upper branch
  component incident to $(u, v)$ stays inside the Jordan `enclosedRegion` of an affine branch arc
  joining $u < v$.

## Main declarations

* `RealDessin.SplitRatMap.deriv_deriv_evalComplex_ofReal`
* `RealDessin.SplitRatMap.existsUnique_incidentUpperComponent_of_simpleCrit`
* `RealDessin.SplitRatMap.ncard_incidentUpperComponent_of_simpleCrit`
* `RealDessin.SplitRatMap.finite_incidentUpperComponents_of_simpleCrit`
* `RealDessin.SplitRatMap.finite_incidentUpperComponents_projRoot`
* `RealDessin.SplitRatMap.ncard_incidentUpperComponent_projRoot`
* `RealDessin.SplitRatMap.finite_upperBranchComponents`
* `RealDessin.SplitRatMap.finite_incidentUpperComponents`
* `RealDessin.SplitRatMap.finite_upperPairBranchSet`
* `RealDessin.SplitRatMap.areDessinNeighbors_iff_upperPairBranchCount_pos`
* `RealDessin.SplitRatMap.image_connectedComponentIn_eq_of_isUpperBranchArc`
* `RealDessin.SplitRatMap.connectedComponentIn_mem_upperPairBranchSet_of_isUpperBranchArc`
* `RealDessin.SplitRatMap.areDessinNeighbors_iff_exists_isUpperBranchArc`
* `RealDessin.SplitRatMap.subset_enclosedRegion_of_incident_Ioo`
* `RealDessin.SplitRatMap.exists_vertexValency_witnesses`
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial unitInterval

namespace RealDessin

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

/-! ### Shared polar coordinates and continuity of monotone root selectors -/

private lemma hasDerivAt_ofReal_complex (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) θ := by
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun s : ℝ ↦ (s : ℂ) := funext fun _ ↦ rfl
  simpa [heq] using (Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt

private lemma hasDerivAt_polar (x₀ r θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x₀ : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
      ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_ofReal_complex θ).mul_const Complex.I
  exact ((hlin.cexp.const_mul (r : ℂ)).const_add (x₀ : ℂ)).congr_deriv (by ring)

private lemma norm_polar_sub (x₀ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (x₀ : ℂ)‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma polar_mem_ball_inter_upperHalfSet (x₀ : ℝ) {ε r θ : ℝ}
    (hr : r ∈ Set.Ioo 0 ε) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
      Metric.ball (x₀ : ℂ) ε ∩ upperHalfSet := by
  refine ⟨by rw [Metric.mem_ball, dist_eq_norm, norm_polar_sub x₀ hr.1 θ]; exact hr.2, ?_⟩
  rw [mem_upperHalfSet_iff, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma exists_polar_of_mem_ball_inter_upperHalfSet (x₀ : ℝ) {ε : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (x₀ : ℂ) ε ∩ upperHalfSet) :
    ∃ r ∈ Set.Ioo 0 ε, ∃ θ ∈ Set.Ioo 0 Real.pi,
      z = (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  set w : ℂ := z - (x₀ : ℂ)
  have hwim : 0 < w.im := by simpa [w, Complex.sub_im] using (mem_upperHalfSet_iff z).mp hz.2
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ hwim.ne' (by simp [h0])
  have hr_lt : ‖w‖ < ε := by simpa [w, Metric.mem_ball, dist_eq_norm] using hz.1
  have hθ_pos : 0 < Complex.arg w := by
    by_contra hle; push Not at hle
    have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le
    rw [Complex.sin_arg] at hsin_le; linarith [div_pos hwim hr_pos]
  have hθ_lt : Complex.arg w < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp hpi).2]
  exact ⟨‖w‖, ⟨hr_pos, hr_lt⟩, Complex.arg w, ⟨hθ_pos, hθ_lt⟩, by
    rw [Complex.norm_mul_exp_arg_mul_I w, add_sub_cancel]⟩

private lemma continuousOn_unique_root_of_strictMono {F : ℝ → ℝ → ℝ} {a b ε : ℝ} {θ : ℝ → ℝ}
    (hF_cont : ∀ s ∈ Set.Ioo a b, ContinuousOn (fun r ↦ F r s) (Set.Ioo 0 ε))
    (hF_mono : ∀ r ∈ Set.Ioo 0 ε, StrictMonoOn (F r) (Set.Ioo a b))
    (hθ_mem : ∀ r ∈ Set.Ioo 0 ε, θ r ∈ Set.Ioo a b)
    (hθ_zero : ∀ r ∈ Set.Ioo 0 ε, F r (θ r) = 0) :
    ContinuousOn θ (Set.Ioo 0 ε) := by
  intro r₀ hr₀; rw [Metric.continuousWithinAt_iff]; intro η hη
  set η' : ℝ := min (η / 2) (min ((θ r₀ - a) / 2) ((b - θ r₀) / 2))
  have h1 := (hθ_mem r₀ hr₀).1; have h2 := (hθ_mem r₀ hr₀).2
  have hη'_pos : 0 < η' := by positivity
  have hη'a : η' ≤ (θ r₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'b : η' ≤ (b - θ r₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hs₁ : θ r₀ - η' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hs₂ : θ r₀ + η' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hneg := hθ_zero r₀ hr₀ ▸ hF_mono r₀ hr₀ hs₁ (hθ_mem r₀ hr₀) (by linarith)
  have hpos := hθ_zero r₀ hr₀ ▸ hF_mono r₀ hr₀ (hθ_mem r₀ hr₀) hs₂ (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hF_cont _ hs₁ r₀ hr₀).eventually (Iio_mem_nhds hneg)).and
      ((hF_cont _ hs₂ r₀ hr₀).eventually (Ioi_mem_nhds hpos)))
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  obtain ⟨hr_neg, hr_pos⟩ := hball ⟨Metric.mem_ball.mpr hdist, hr⟩
  have hlt₁ : θ r₀ - η' < θ r := by
    by_contra hle; push Not at hle
    linarith [hθ_zero r hr ▸ (hF_mono r hr).monotoneOn (hθ_mem r hr) hs₁ hle]
  have hlt₂ : θ r < θ r₀ + η' := by
    by_contra hle; push Not at hle
    linarith [hθ_zero r hr ▸ (hF_mono r hr).monotoneOn hs₂ (hθ_mem r hr) hle]
  rw [Real.dist_eq, abs_lt]
  have hη'_lt : η' < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  exact ⟨by linarith, by linarith⟩

private lemma coe_mem_closure_polar_curve {x₀ ε : ℝ} (hε : 0 < ε) {θ : ℝ → ℝ} {B : Set ℂ}
    (hsub : ∀ r ∈ Set.Ioo 0 ε, (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) ∈ B) :
    embedRealProj (x₀ : OnePoint ℝ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' B) := by
  rw [embedRealProj_coe, mem_closure_iff]; intro U hU hxU
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp
    (OnePoint.isOpenEmbedding_coe.continuous.isOpen_preimage U hU) (x₀ : ℂ) hxU
  let r : ℝ := min (ε / 2) (δ / 2)
  have hr_mem : r ∈ Set.Ioo 0 ε :=
    ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
  refine ⟨((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) : OnePoint ℂ), hδ_sub ?_,
    ⟨_, hsub r hr_mem, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_polar_sub x₀ hr_mem.1]
  exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)

private lemma polar_curve_subset_connectedComponentIn {φ : SplitRatMap ι} {x₀ ε : ℝ} (hε : 0 < ε)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Set.Ioo 0 ε))
    (hup : ∀ r ∈ Set.Ioo 0 ε,
      (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) ∈ φ.upperDessinSet) :
    (fun r : ℝ ↦ (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I)) '' Set.Ioo 0 ε ⊆
      connectedComponentIn φ.upperDessinSet
        ((x₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.exp ((θ (ε / 2) : ℂ) * Complex.I)) :=
  ((convex_Ioo 0 ε).isPreconnected.image _ (continuousOn_const.add
    (Complex.continuous_ofReal.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const)))))
    |>.subset_connectedComponentIn ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, rfl⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact hup r hr)

private lemma exists_mem_ball_of_mem_incidentUpperComponents {φ : SplitRatMap ι} {x₀ ε : ℝ}
    (hε : 0 < ε) {B : Set ℂ} (hB : B ∈ φ.incidentUpperComponents (x₀ : OnePoint ℝ)) :
    ∃ z ∈ B, z ∈ Metric.ball (x₀ : ℂ) ε := by
  obtain ⟨_, ⟨z, hz_ball, rfl⟩, ⟨w, hwB, hwz⟩⟩ := mem_closure_iff.mp
    ((mem_incidentUpperComponents_iff φ _ B).mp hB).2 _
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    ⟨(x₀ : ℂ), Metric.mem_ball_self hε, (embedRealProj_coe x₀).symm⟩
  exact ⟨z, OnePoint.coe_injective hwz ▸ hwB, hz_ball⟩

/-! ### Local valency at simple finite real non-special critical points -/

section SimpleCritValency

private lemma deriv_evalComplex_ofReal {φ : SplitRatMap ι} {x : ℝ}
    (hx : ∀ k : ι, φ.factorEval k (x : ℂ) ≠ 0) :
    deriv φ.evalComplex (x : ℂ) = ((deriv φ.evalReal x : ℝ) : ℂ) := by
  have hc : HasDerivAt (fun t : ℝ ↦ φ.evalComplex (t : ℂ)) (deriv φ.evalComplex (x : ℂ)) x :=
    ((φ.hasDerivAt_evalComplex hx).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      |>.comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hr : HasDerivAt (fun t : ℝ ↦ ((φ.evalReal t : ℝ) : ℂ))
      ((deriv φ.evalReal x : ℝ) : ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((φ.hasDerivAt_evalReal fun k h0 ↦ hx k (by rw [factorEval_ofReal, h0, Complex.ofReal_zero]))
        |>.differentiableAt.hasDerivAt.hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
  rw [show (fun t : ℝ ↦ φ.evalComplex (t : ℂ)) = fun t : ℝ ↦ ((φ.evalReal t : ℝ) : ℂ)
    from funext φ.evalComplex_ofReal] at hc
  exact hc.unique hr

/-- At any finite real non-special point $x \in \mathbb{R}$, the second complex derivative
$\varphi''(x)$ equals the coercion of the second real derivative. -/
theorem deriv_deriv_evalComplex_ofReal {φ : SplitRatMap ι} {x : ℝ}
    (hx : ∀ k : ι, φ.factorEval k (x : ℂ) ≠ 0) :
    deriv (deriv φ.evalComplex) (x : ℂ) = ((deriv (deriv φ.evalReal) x : ℝ) : ℂ) := by
  have hfac_ev : ∀ᶠ t : ℝ in 𝓝 x, ∀ k : ι, φ.factorEval k (t : ℂ) ≠ 0 :=
    Filter.eventually_all.mpr fun k ↦
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal) :
        Continuous (fun t : ℝ ↦ (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * (t : ℂ))).congr
        fun t ↦ (φ.factorEval_def k (t : ℂ)).symm).continuousAt.eventually_ne (hx k)
  have hcomp : HasDerivAt (fun t : ℝ ↦ deriv φ.evalComplex (t : ℂ))
      (deriv (deriv φ.evalComplex) (x : ℂ)) x :=
    ((φ.analyticAt_evalComplex hx).deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      |>.comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hcompR := hcomp.congr_of_eventuallyEq
    (hfac_ev.mono fun t ht ↦ (deriv_evalComplex_ofReal ht).symm)
  have hre : HasDerivAt (deriv φ.evalReal) (deriv (deriv φ.evalComplex) (x : ℂ)).re x := by
    simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp x hcompR.hasFDerivAt).hasDerivAt
  have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (deriv φ.evalComplex) (x : ℂ)).im x := by
    simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp x hcompR.hasFDerivAt).hasDerivAt
  exact Complex.ext (by simp [hre.deriv]) (by simp [him.unique (hasDerivAt_const x (0 : ℝ))])

private lemma exists_cubic_remainder_of_simpleCrit {φ : SplitRatMap ι} {c : ℝ}
    (hc_crit : φ.IsNonSpecialCritPoint (c : ℂ)) :
    ∃ f₃ : ℂ → ℂ, AnalyticAt ℂ f₃ (c : ℂ) ∧
      ∀ z : ℂ, φ.evalComplex z = ((φ.evalReal c : ℝ) : ℂ) +
        (((deriv (deriv φ.evalReal) c / 2 : ℝ) : ℂ) * (z - (c : ℂ)) ^ 2) +
        (z - (c : ℂ)) ^ 3 * f₃ z := by
  obtain ⟨hfac, hd0⟩ := (isNonSpecialCritPoint_iff φ _).mp hc_crit
  let f₁ : ℂ → ℂ := dslope φ.evalComplex (c : ℂ)
  let f₂ : ℂ → ℂ := dslope f₁ (c : ℂ)
  have hana₂ : AnalyticAt ℂ f₂ (c : ℂ) :=
    ((φ.analyticAt_evalComplex hfac).dslope (c : ℂ)).dslope (c : ℂ)
  have hquad : ∀ z : ℂ, φ.evalComplex z = ((φ.evalReal c : ℝ) : ℂ) + (z - (c : ℂ)) ^ 2 * f₂ z :=
    fun z ↦ by
      have h1 := sub_smul_dslope φ.evalComplex (c : ℂ) z
      have h2 := sub_smul_dslope f₁ (c : ℂ) z
      rw [smul_eq_mul, φ.evalComplex_ofReal c] at h1
      rw [smul_eq_mul, show f₁ (c : ℂ) = 0 by simp [f₁, dslope_same, hd0], sub_zero] at h2
      linear_combination -h1 - (z - (c : ℂ)) * h2
  have hf₂c : f₂ (c : ℂ) = ((deriv (deriv φ.evalReal) c / 2 : ℝ) : ℂ) := by
    have hsq_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ (w - (c : ℂ)) ^ 2) (2 * (z - (c : ℂ))) z :=
      fun z ↦ by
        have hsub : HasDerivAt (fun w : ℂ ↦ w - (c : ℂ)) 1 z := (hasDerivAt_id z).sub_const (c : ℂ)
        simpa [sq] using (hsub.fun_mul hsub).congr_deriv (by ring : 1 * (z - ↑c) + (z - ↑c) * 1 = _)
    have hd_ev : ∀ᶠ z in 𝓝 (c : ℂ),
        deriv φ.evalComplex z = 2 * (z - (c : ℂ)) * f₂ z + (z - (c : ℂ)) ^ 2 * deriv f₂ z := by
      filter_upwards [hana₂.eventually_analyticAt] with z hz
      have hadd := ((hsq_d z).fun_mul hz.differentiableAt.hasDerivAt).const_add
        ((φ.evalReal c : ℝ) : ℂ)
      rw [show (fun w : ℂ ↦ ((φ.evalReal c : ℝ) : ℂ) + (w - (c : ℂ)) ^ 2 * f₂ w) = φ.evalComplex
        from funext fun w ↦ (hquad w).symm] at hadd
      exact hadd.deriv
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * (w - (c : ℂ)) * f₂ w) (2 * f₂ (c : ℂ)) (c : ℂ) :=
      ((((hasDerivAt_id (c : ℂ)).sub_const (c : ℂ)).const_mul (2 : ℂ)).fun_mul
        hana₂.differentiableAt.hasDerivAt).congr_deriv (by dsimp; ring)
    have h2' : HasDerivAt (fun w : ℂ ↦ (w - (c : ℂ)) ^ 2 * deriv f₂ w) 0 (c : ℂ) :=
      ((hsq_d (c : ℂ)).fun_mul hana₂.deriv.differentiableAt.hasDerivAt).congr_deriv (by ring)
    have hdd : deriv (deriv φ.evalComplex) (c : ℂ) = 2 * f₂ (c : ℂ) :=
      (((h1.fun_add h2').congr_deriv (by ring)).congr_of_eventuallyEq hd_ev).deriv
    rw [deriv_deriv_evalComplex_ofReal hfac] at hdd
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); rw [← hdd]; push_cast; ring
  refine ⟨dslope f₂ (c : ℂ), hana₂.dslope (c : ℂ), fun z ↦ ?_⟩
  have h1 := sub_smul_dslope f₂ (c : ℂ) z; rw [smul_eq_mul, hf₂c] at h1
  rw [hquad z]; linear_combination -(z - (c : ℂ)) ^ 2 * h1

private lemma sin_two_theta_perturb_unique_root {G : ℝ → ℝ} {r M M' : ℝ}
    (hG0 : G 0 = 0) (hGpi : G Real.pi = 0) (hrM : r * M < 1 / 2) (hrM' : r * M' < 1 / 2)
    (hr_pos : 0 < r) (hG_val : ∀ θ : ℝ, |G θ - Real.sin (2 * θ)| ≤ r * M)
    (hG_deriv : ∀ θ : ℝ, ∃ dE : ℝ, HasDerivAt G (2 * Real.cos (2 * θ) + r * dE) θ ∧ |dE| ≤ M') :
    (∀ θ ∈ Set.Ioc 0 (Real.pi / 3), 0 < G θ) ∧
    (∀ θ ∈ Set.Ico (2 * Real.pi / 3) Real.pi, G θ < 0) ∧
    StrictAntiOn G (Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) := by
  have hsqrt : (1 : ℝ) / 2 < Real.sqrt 3 / 2 := by
    linarith [(Real.lt_sqrt zero_le_one).mpr (by norm_num : (1 : ℝ) ^ 2 < 3)]
  have hd_bd : ∀ {dE : ℝ}, |dE| ≤ M' → |r * dE| < 1 / 2 := fun hle ↦ by
    rw [abs_mul, abs_of_pos hr_pos]; nlinarith
  have hcont : ∀ s : ℝ, ContinuousAt G s := fun s ↦ (hG_deriv s).choose_spec.1.continuousAt
  have hsin_ge : ∀ x : ℝ, Real.pi / 3 ≤ x → x ≤ 2 * Real.pi / 3 →
      Real.sqrt 3 / 2 ≤ Real.sin x := fun x h1 h2 ↦ by
    rw [← Real.sin_pi_div_three]; by_cases hmid : x ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid h1
    · push Not at hmid; rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, ?_⟩
  · by_cases hle : θ ≤ Real.pi / 6
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 6))
        (fun s _ ↦ (hcont s).continuousWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs; obtain ⟨dE, hdG, hdE_le⟩ := hG_deriv s; rw [hdG.deriv]
          have hcos : 1 / 2 ≤ Real.cos (2 * s) := Real.cos_pi_div_three ▸
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [Real.pi_pos])
              (by linarith [hs.2])
          linarith [(abs_lt.mp (hd_bd hdE_le)).1]
      rw [← hG0]; exact hmono ⟨le_rfl, by positivity⟩ ⟨hθ.1.le, hle⟩ hθ.1
    · push Not at hle
      linarith [hsin_ge (2 * θ) (by linarith) (by linarith [hθ.2]), (abs_le.mp (hG_val θ)).1]
  · by_cases hge : 5 * Real.pi / 6 ≤ θ
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc (5 * Real.pi / 6) Real.pi)
        (fun s _ ↦ (hcont s).continuousWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs; obtain ⟨dE, hdG, hdE_le⟩ := hG_deriv s; rw [hdG.deriv]
          have hcos : 1 / 2 ≤ Real.cos (2 * s) := by
            rw [← Real.cos_two_pi_sub (2 * s), ← Real.cos_pi_div_three]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hs.2])
              (by linarith [Real.pi_pos]) (by linarith [hs.1])
          linarith [(abs_lt.mp (hd_bd hdE_le)).1]
      rw [← hGpi]; exact hmono ⟨hge, hθ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
    · push Not at hge
      have h1 := hsin_ge (2 * Real.pi - 2 * θ) (by linarith) (by linarith [hθ.1])
      rw [Real.sin_two_pi_sub] at h1; linarith [(abs_le.mp (hG_val θ)).2]
  · refine strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / 3) (2 * Real.pi / 3))
      (fun s _ ↦ (hcont s).continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs; obtain ⟨dE, hdG, hdE_le⟩ := hG_deriv s; rw [hdG.deriv]
    have h1 : 1 / 2 ≤ Real.cos (Real.pi - 2 * s) := by
      rw [← Real.cos_pi_div_three]; by_cases hle : 2 * s ≤ Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [hs.1])
      · push Not at hle; rw [← Real.cos_neg (Real.pi - 2 * s)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [hs.2])
    rw [Real.cos_pi_sub] at h1; linarith [(abs_lt.mp (hd_bd hdE_le)).2]

private lemma simpleCrit_polar_deriv {f₃ : ℂ → ℂ} {c B₂ r₀ M₀ M₁ r θ : ℝ}
    (hr : r ∈ Set.Ioo 0 r₀)
    (hana : AnalyticAt ℂ f₃ ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (hM0 : ‖f₃ ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ max M₀ 0)
    (hM1 : ‖deriv f₃ ((c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ max M₁ 0) :
    ∃ dE : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.sin (2 * s) + r *
        ((Complex.exp ((3 * s : ℝ) * Complex.I) *
          f₃ ((c : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))).im / B₂))
      (2 * Real.cos (2 * θ) + r * dE) θ ∧
      |dE| ≤ (3 * max M₀ 0 + r₀ * max M₁ 0) / |B₂| := by
  let zPol : ℝ → ℂ := fun s ↦ (c : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (2 * Real.cos (2 * θ)) θ := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
  have hexp3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (((3 * s : ℝ) : ℂ) * Complex.I))
      (3 * Complex.I * Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I)) θ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((3 * s : ℝ) : ℂ)) (3 : ℂ) θ := by
      simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp θ
        ((hasDerivAt_id θ).const_mul (3 : ℝ)).hasFDerivAt).hasDerivAt
    exact (h1.mul_const Complex.I).cexp.congr_deriv (by ring)
  have hf₃_comp : HasDerivAt (fun s : ℝ ↦ f₃ (zPol s))
      (deriv f₃ (zPol θ) * ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ :=
    (hana.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      |>.comp θ (hasDerivAt_polar c r θ).hasFDerivAt).hasDerivAt.congr_deriv (by simp; ring)
  let w : ℂ := 3 * Complex.I * Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) * f₃ (zPol θ) +
    Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) *
      (deriv f₃ (zPol θ) * ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
  have him_d : HasDerivAt
      (fun s : ℝ ↦ (Complex.exp (((3 * s : ℝ) : ℂ) * Complex.I) * f₃ (zPol s)).im) w.im θ :=
    (Complex.imCLM.hasFDerivAt.comp θ (hexp3.fun_mul hf₃_comp).hasFDerivAt).hasDerivAt.congr_deriv
      (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        Complex.imCLM_apply])
  refine ⟨w.im / B₂, hsin.fun_add ((him_d.div_const B₂).const_mul r), ?_⟩
  rw [abs_div]; refine div_le_div_of_nonneg_right ?_ (abs_nonneg B₂)
  calc |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    _ ≤ ‖3 * Complex.I * Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) * f₃ (zPol θ)‖ +
        ‖Complex.exp (((3 * θ : ℝ) : ℂ) * Complex.I) *
          (deriv f₃ (zPol θ) * ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))‖ :=
        norm_add_le _ _
    _ = 3 * ‖f₃ (zPol θ)‖ + r * ‖deriv f₃ (zPol θ)‖ := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; ring
    _ ≤ 3 * max M₀ 0 + r₀ * max M₁ 0 := by
        nlinarith [le_max_right M₁ 0, hr.1.le, hr.2.le, norm_nonneg (deriv f₃ (zPol θ))]

/-- Every simple finite real non-special critical point of a regular split real rational map has a
unique incident upper-half-plane branch component. -/
theorem existsUnique_incidentUpperComponent_of_simpleCrit {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {c : ℝ} (hc_crit : φ.IsNonSpecialCritPoint (c : ℂ))
    (hc_simple : deriv (deriv φ.evalComplex) (c : ℂ) ≠ 0) :
    ∃! B, B ∈ φ.incidentUpperComponents (c : OnePoint ℝ) := by
  classical
  obtain ⟨f₃, hana₃, hcubic⟩ := exists_cubic_remainder_of_simpleCrit hc_crit
  set B₂ : ℝ := deriv (deriv φ.evalReal) c / 2
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hc_simple <| by
    rw [deriv_deriv_evalComplex_ofReal ((isNonSpecialCritPoint_iff φ _).mp hc_crit).1]
    simp [show deriv (deriv φ.evalReal) c = 0 by dsimp only [B₂] at h0; linarith]
  obtain ⟨r₁, hr₁_pos, hr₁_ana⟩ := Metric.eventually_nhds_iff.mp hana₃.eventually_analyticAt
  set r₀ : ℝ := r₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hr₀_sub := Metric.closedBall_subset_ball (x := (c : ℂ)) (half_lt_self hr₁_pos)
  have hf₃_cont : ContinuousOn f₃ (Metric.closedBall (c : ℂ) r₀) := fun z hz ↦
    (hr₁_ana (Metric.mem_ball.mp (hr₀_sub hz))).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (c : ℂ) r₀).exists_bound_of_continuousOn hf₃_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (c : ℂ) r₀).exists_bound_of_continuousOn
    (fun z hz ↦ (hr₁_ana (Metric.mem_ball.mp (hr₀_sub hz))).deriv.continuousAt.continuousWithinAt)
  set M : ℝ := max M₀ 0 / |B₂|; set M' : ℝ := (3 * max M₀ 0 + r₀ * max M₁ 0) / |B₂|
  set ε : ℝ := min r₀ (min (1 / (2 * (M + 1))) (1 / (2 * (M' + 1))))
  have hε_pos : 0 < ε := by positivity
  have hεM : ε * M < 1 / 2 := by
    have : ε * (2 * (M + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith [show 0 ≤ M by positivity]
  have hεM' : ε * M' < 1 / 2 := by
    have : ε * (2 * (M' + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [show 0 ≤ M' by positivity]
  let zPol : ℝ → ℝ → ℂ := fun r θ ↦ (c : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let G : ℝ → ℝ → ℝ := fun r θ ↦
    Real.sin (2 * θ) + r * ((Complex.exp ((3 * θ : ℝ) * Complex.I) * f₃ (zPol r θ)).im / B₂)
  have hzPol_cb : ∀ r ∈ Set.Ioo 0 ε, ∀ θ : ℝ, zPol r θ ∈ Metric.closedBall (c : ℂ) r₀ :=
    fun r hr θ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_polar_sub c hr.1 θ]
      exact hr.2.le.trans (min_le_left _ _)
  have him_eq : ∀ r ∈ Set.Ioo 0 ε, ∀ θ : ℝ,
      (φ.evalComplex (zPol r θ)).im = B₂ * r ^ 2 * G r θ := fun r hr θ ↦ by
    have hpow : ∀ n : ℕ, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
        ((r ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := fun n ↦ by
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hz := hcubic (zPol r θ)
    rw [show zPol r θ - (c : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [zPol],
      hpow 2, hpow 3] at hz
    have him := congr_arg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, mul_assoc, Nat.cast_ofNat] at him
    rw [him]; dsimp only [G]; field_simp [hB₂_ne]
  have hG_deriv : ∀ r ∈ Set.Ioo 0 ε, ∀ θ : ℝ,
      ∃ dE : ℝ, HasDerivAt (G r) (2 * Real.cos (2 * θ) + r * dE) θ ∧ |dE| ≤ M' := fun r hr θ ↦
    simpleCrit_polar_deriv ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
      (hr₁_ana (Metric.mem_ball.mp (hr₀_sub (hzPol_cb r hr θ))))
      ((hM₀ _ (hzPol_cb r hr θ)).trans (le_max_left _ _))
      ((hM₁ _ (hzPol_cb r hr θ)).trans (le_max_left _ _))
  have hG_zero_of_real : ∀ r ∈ Set.Ioo 0 ε, ∀ (θ x : ℝ), zPol r θ = (x : ℂ) → G r θ = 0 :=
    fun r hr θ x hx ↦ by
      have h1 := him_eq r hr θ
      rw [hx, φ.evalComplex_ofReal, Complex.ofReal_im] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hB₂_ne (pow_ne_zero 2 hr.1.ne'))
  have hG_props : ∀ r ∈ Set.Ioo 0 ε,
      (∀ θ ∈ Set.Ioc 0 (Real.pi / 3), 0 < G r θ) ∧
      (∀ θ ∈ Set.Ico (2 * Real.pi / 3) Real.pi, G r θ < 0) ∧
      StrictAntiOn (G r) (Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) := fun r hr ↦ by
    refine sin_two_theta_perturb_unique_root (r := r) (M := M) (M' := M')
      (hG_zero_of_real r hr 0 (c + r) (by simp [zPol]))
      (hG_zero_of_real r hr Real.pi (c - r) (by simp [zPol, Complex.exp_pi_mul_I]; ring))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr.2.le (by positivity)) hεM)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr.2.le (by positivity)) hεM') hr.1
      (fun θ ↦ ?_) (hG_deriv r hr)
    rw [show G r θ - Real.sin (2 * θ) = r *
      ((Complex.exp ((3 * θ : ℝ) * Complex.I) * f₃ (zPol r θ)).im / B₂) by dsimp only [G]; ring,
      abs_mul, abs_of_pos hr.1]
    refine mul_le_mul_of_nonneg_left ?_ hr.1.le
    rw [abs_div]; refine div_le_div_of_nonneg_right ?_ (abs_nonneg B₂)
    calc _ ≤ ‖Complex.exp ((3 * θ : ℝ) * Complex.I) * f₃ (zPol r θ)‖ := Complex.abs_im_le_norm _
      _ = ‖f₃ (zPol r θ)‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ max M₀ 0 := (hM₀ _ (hzPol_cb r hr θ)).trans (le_max_left _ _)
  have hroot_ex : ∀ r ∈ Set.Ioo 0 ε,
      ∃ θ ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3), G r θ = 0 := fun r hr ↦ by
    have hp := (hG_props r hr).1 _ ⟨by positivity, le_rfl⟩
    have hn := (hG_props r hr).2.1 _ ⟨le_rfl, by linarith [Real.pi_pos]⟩
    obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
      (fun s _ ↦ (hG_deriv r hr s).choose_spec.1.continuousAt.continuousWithinAt) ⟨hn.le, hp.le⟩
    exact ⟨θ, ⟨lt_of_le_of_ne hθ_Icc.1 (fun h ↦ hp.ne' (h ▸ hθ_eq)),
      lt_of_le_of_ne hθ_Icc.2 (fun h ↦ hn.ne (h ▸ hθ_eq))⟩, hθ_eq⟩
  let θ_fn : ℝ → ℝ := fun r ↦ if hr : r ∈ Set.Ioo 0 ε then (hroot_ex r hr).choose else Real.pi / 2
  have hθ_mem : ∀ r ∈ Set.Ioo 0 ε, θ_fn r ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3) := fun r hr ↦ by
    simp only [θ_fn, hr, dite_true]; exact (hroot_ex r hr).choose_spec.1
  have hθ_zero : ∀ r ∈ Set.Ioo 0 ε, G r (θ_fn r) = 0 := fun r hr ↦ by
    simp only [θ_fn, hr, dite_true]; exact (hroot_ex r hr).choose_spec.2
  have hθ_unique : ∀ r ∈ Set.Ioo 0 ε, ∀ θ ∈ Set.Ioo 0 Real.pi, G r θ = 0 → θ = θ_fn r :=
    fun r hr θ hθ hG0_θ ↦ (hG_props r hr).2.2.injOn
      ⟨by by_contra hle; push Not at hle; exact ((hG_props r hr).1 θ ⟨hθ.1, hle.le⟩).ne' hG0_θ,
       by by_contra hge; push Not at hge; exact ((hG_props r hr).2.1 θ ⟨hge.le, hθ.2⟩).ne hG0_θ⟩
      ⟨(hθ_mem r hr).1.le, (hθ_mem r hr).2.le⟩ (hG0_θ.trans (hθ_zero r hr).symm)
  have hθ_cont : ContinuousOn θ_fn (Set.Ioo 0 ε) :=
    continuousOn_unique_root_of_strictMono (F := fun r s ↦ -G r s)
      (fun s _ ↦ (continuousOn_const.add (continuousOn_id.mul
        ((Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
          (hf₃_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul
            continuousOn_const)) fun r hr ↦ hzPol_cb r hr s))).div_const B₂))).neg)
      (fun r hr s₁ hs₁ s₂ hs₂ hlt ↦
        neg_lt_neg ((hG_props r hr).2.2 ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩ hlt))
      hθ_mem (fun r hr ↦ by rw [hθ_zero r hr, neg_zero])
  let γ : ℝ → ℂ := fun r ↦ zPol r (θ_fn r)
  have hγ_mem : ∀ r ∈ Set.Ioo 0 ε, γ r ∈ Metric.ball (c : ℂ) ε ∩ φ.upperDessinSet := fun r hr ↦ by
    have hpol := polar_mem_ball_inter_upperHalfSet c hr (θ := θ_fn r)
      ⟨by linarith [(hθ_mem r hr).1, Real.pi_pos], by linarith [(hθ_mem r hr).2, Real.pi_pos]⟩
    refine ⟨hpol.1, (mem_upperDessinSet_iff φ (γ r)).mpr ⟨(mem_upperHalfSet_iff _).mp hpol.2, ?_⟩⟩
    rw [mem_dessinSet_iff, evalProj_coe_of_im_ne_zero hφ ((mem_upperHalfSet_iff _).mp hpol.2).ne',
      coe_mem_realProjLine_iff, him_eq r hr (θ_fn r), hθ_zero r hr, mul_zero]
  have hball_eq : Metric.ball (c : ℂ) ε ∩ φ.upperDessinSet = γ '' Set.Ioo 0 ε := Set.ext fun z ↦
    ⟨fun ⟨hz_ball, hz_up⟩ ↦ by
      obtain ⟨r, hr, θ, hθ, rfl⟩ := exists_polar_of_mem_ball_inter_upperHalfSet c
        ⟨hz_ball, upperDessinSet_subset_upperHalfSet φ hz_up⟩
      have hz_up' := (mem_upperDessinSet_iff φ _).mp hz_up
      have him0 : (φ.evalComplex (zPol r θ)).im = 0 := by
        have h1 := (mem_dessinSet_iff φ _).mp hz_up'.2
        rwa [evalProj_coe_of_im_ne_zero hφ hz_up'.1.ne', coe_mem_realProjLine_iff] at h1
      rw [him_eq r hr θ] at him0
      have hG0_θ := (mul_eq_zero.mp him0).resolve_left (mul_ne_zero hB₂_ne (pow_ne_zero 2 hr.1.ne'))
      exact ⟨r, hr, by simp only [γ, hθ_unique r hr θ hθ hG0_θ]; rfl⟩,
     fun ⟨r, hr, h⟩ ↦ h ▸ hγ_mem r hr⟩
  have hmid : ε / 2 ∈ Set.Ioo 0 ε := ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  let B₀ : Set ℂ := connectedComponentIn φ.upperDessinSet (γ (ε / 2))
  have hB₀_comp := connectedComponentIn_mem_upperBranchComponents (hγ_mem _ hmid).2
  have hS_sub_B₀ : γ '' Set.Ioo 0 ε ⊆ B₀ :=
    polar_curve_subset_connectedComponentIn hε_pos hθ_cont fun r hr ↦ (hγ_mem r hr).2
  refine ⟨B₀, (mem_incidentUpperComponents_iff φ _ B₀).mpr
    ⟨hB₀_comp, coe_mem_closure_polar_curve hε_pos fun r hr ↦ hS_sub_B₀ ⟨r, hr, rfl⟩⟩, fun B hB ↦ ?_⟩
  have hB_comp := ((mem_incidentUpperComponents_iff φ _ B).mp hB).1
  obtain ⟨z, hzB, hz_ball⟩ := exists_mem_ball_of_mem_incidentUpperComponents hε_pos hB
  exact (disjoint_or_eq_of_mem_upperBranchComponents hB_comp hB₀_comp).resolve_left
    (Set.not_disjoint_iff.mpr ⟨z, hzB, hS_sub_B₀ <| hball_eq ▸
      ⟨hz_ball, subset_upperDessinSet_of_mem_upperBranchComponents hB_comp hzB⟩⟩)

/-- Every simple finite real non-special critical point of a regular split real rational map has
exactly $1$ incident upper-half-plane branch component. -/
theorem ncard_incidentUpperComponent_of_simpleCrit {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {c : ℝ} (hc_crit : φ.IsNonSpecialCritPoint (c : ℂ))
    (hc_simple : deriv (deriv φ.evalComplex) (c : ℂ) ≠ 0) :
    (φ.incidentUpperComponents (c : OnePoint ℝ)).ncard = 1 := by
  obtain ⟨B₀, hB₀, huniq⟩ := existsUnique_incidentUpperComponent_of_simpleCrit hφ hc_crit hc_simple
  rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hB₀, huniq⟩, Set.ncard_singleton]

/-- The set of upper-half-plane branch components incident to a simple finite real non-special
critical point is finite. -/
theorem finite_incidentUpperComponents_of_simpleCrit {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {c : ℝ} (hc_crit : φ.IsNonSpecialCritPoint (c : ℂ))
    (hc_simple : deriv (deriv φ.evalComplex) (c : ℂ) ≠ 0) :
    (φ.incidentUpperComponents (c : OnePoint ℝ)).Finite := by
  obtain ⟨B₀, hB₀, huniq⟩ := existsUnique_incidentUpperComponent_of_simpleCrit hφ hc_crit hc_simple
  rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hB₀, huniq⟩]; exact Set.finite_singleton B₀

end SimpleCritValency

/-! ### Local valency at special points (zeros and poles) -/

section SpecialPointValency

private lemma arg_mul_exp_ofReal_mul_I {b r θ : ℝ} (hb : b ≠ 0) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.arg ((b : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      θ + ((if 0 < b then (0 : ℤ) else -1 : ℤ) : ℝ) * Real.pi := by
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · rw [ite_eq_right (not_lt.mpr hb_neg.le)]
    have hexp : Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [show ((θ - Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    have hmul : (b : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (((-b) * r : ℝ) : ℂ) * Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [hexp]; push_cast; ring
    rw [hmul, Complex.arg_real_mul _ (mul_pos (neg_pos.mpr hb_neg) hr), Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩]
    push_cast; ring
  · rw [ite_eq_left hb_pos]
    have hmul : (b : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((b * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
    rw [hmul, Complex.arg_real_mul _ (mul_pos hb_pos hr), Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩]; push_cast; ring

private lemma tendsto_arg_linear_upperHalf (a b x : ℝ) (hne : a + b * x ≠ 0) :
    Tendsto (fun z : ℂ ↦ Complex.arg ((a : ℂ) + (b : ℂ) * z)) (𝓝[upperHalfSet] (x : ℂ))
      (𝓝 ((((let _ := Classical.propDecidable
          if 0 < a + b * x then (0 : ℤ) else if 0 ≤ b then 1 else -1) : ℤ) : ℝ) * Real.pi)) := by
  let f : ℂ → ℂ := fun z ↦ (a : ℂ) + (b : ℂ) * z
  have hf_cont : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hfx : f (x : ℂ) = ((a + b * x : ℝ) : ℂ) := by simp [f]
  have harcsin : Tendsto (fun z ↦ Real.arcsin ((-f z).im / ‖f z‖))
      (𝓝[upperHalfSet] (x : ℂ)) (𝓝 0) := by
    have hdiv := (Complex.continuous_im.comp hf_cont.neg).continuousAt.tendsto.div
      (continuous_norm.comp hf_cont).continuousAt.tendsto
      (norm_ne_zero_iff.mpr (by rw [hfx]; exact Complex.ofReal_ne_zero.mpr hne))
    simp only [Function.comp_apply, Pi.neg_apply, Complex.neg_im, hfx, Complex.ofReal_im,
      neg_zero, zero_div] at hdiv
    exact Real.arcsin_zero ▸
      (Real.continuous_arcsin.tendsto 0).comp (hdiv.mono_left nhdsWithin_le_nhds)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    have hre_ev : ∀ᶠ z in 𝓝 (x : ℂ), ((a : ℂ) + (b : ℂ) * z).re < 0 :=
      (Complex.continuous_re.comp hf_cont).continuousAt.eventually
        (Iio_mem_nhds (show (f (x : ℂ)).re < 0 by rw [hfx, Complex.ofReal_re]; exact hneg))
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · rw [ite_eq_right (not_le.mpr hb_neg)]; push_cast
      refine (show (0 : ℝ) - Real.pi = (-1 : ℝ) * Real.pi by ring) ▸
        (harcsin.sub tendsto_const_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hre_ev, self_mem_nhdsWithin] with z hre hz_up
      rw [Complex.arg, ite_eq_right (not_le.mpr hre), ite_eq_right (not_le.mpr (by
        simpa [f] using mul_neg_of_neg_of_pos hb_neg ((mem_upperHalfSet_iff z).mp hz_up)))]
    · rw [ite_eq_left le_rfl]; push_cast; rw [one_mul,
        show (fun z : ℂ ↦ Complex.arg ((a : ℂ) + (0 : ℂ) * z)) = fun _ ↦ Real.pi from
          funext fun z ↦ by simp only [zero_mul, add_zero]; exact
            Complex.arg_ofReal_of_neg (by simpa using hneg)]
      exact tendsto_const_nhds
    · rw [ite_eq_left hb_pos.le]; push_cast; rw [one_mul]
      refine (zero_add Real.pi ▸ harcsin.add tendsto_const_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hre_ev, self_mem_nhdsWithin] with z hre hz_up
      rw [Complex.arg, ite_eq_right (not_le.mpr hre), ite_eq_left (by
        simpa [f] using (mul_pos hb_pos ((mem_upperHalfSet_iff z).mp hz_up)).le)]
  · rw [ite_eq_left hpos]; push_cast; rw [zero_mul]
    have hcont := (Complex.continuousAt_arg
      (Or.inl (by rw [hfx, Complex.ofReal_re]; exact hpos))).comp hf_cont.continuousAt
    exact ((show (Complex.arg ∘ f) (x : ℂ) = 0 by
      rw [Function.comp_apply, hfx]; exact Complex.arg_ofReal_of_nonneg hpos.le) ▸
      hcont.tendsto).mono_left nhdsWithin_le_nhds

omit [Fintype ι] in
private lemma hasDerivAt_arg_factorEval_polar (φ : SplitRatMap ι) (k : ι) {x₀ ε r θ : ℝ}
    (hne : φ.constCoeff k + φ.linCoeff k * x₀ ≠ 0) (hr : r ∈ Set.Ioo 0 ε)
    (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hnorm : |φ.constCoeff k + φ.linCoeff k * x₀| / 2 ≤
      ‖φ.factorEval k ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :
    ∃ dk : ℝ, HasDerivAt
      (fun s : ℝ ↦ (φ.mult k : ℝ) *
        Complex.arg (φ.factorEval k ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))))
      dk θ ∧
      |dk| ≤ |(φ.mult k : ℝ)| *
        (2 * |φ.linCoeff k| / |φ.constCoeff k + φ.linCoeff k * x₀|) * r := by
  let zPol : ℝ → ℂ := fun s ↦ (x₀ : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
  by_cases hbk : φ.linCoeff k = 0
  · refine ⟨0, ?_, by simp [hbk]⟩
    rw [show (fun s : ℝ ↦ (φ.mult k : ℝ) * Complex.arg (φ.factorEval k (zPol s))) =
      fun _ ↦ (φ.mult k : ℝ) * Complex.arg (φ.constCoeff k : ℂ)
      from funext fun s ↦ by simp [factorEval_def, hbk]]
    exact hasDerivAt_const θ _
  · let g : ℝ → ℂ := fun s ↦ φ.factorEval k (zPol s)
    let w : ℂ := (φ.linCoeff k : ℂ) * ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
    have hg_d : HasDerivAt g w θ := by
      rw [show g = fun s ↦ (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * zPol s
        from funext fun s ↦ φ.factorEval_def k (zPol s)]
      exact ((hasDerivAt_polar x₀ r θ).const_mul (φ.linCoeff k : ℂ)).const_add _
    have hslit : g θ ∈ Complex.slitPlane := Or.inr <| by
      change (φ.factorEval k (zPol θ)).im ≠ 0
      rw [factorEval_def, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
      exact mul_ne_zero hbk
        ((mem_upperHalfSet_iff _).mp (polar_mem_ball_inter_upperHalfSet x₀ hr hθ).2).ne'
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Complex.log (g s)) (w / g θ) θ :=
      ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ |>.comp θ
        hg_d.hasFDerivAt).hasDerivAt.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
    have harg_d : HasDerivAt (fun s : ℝ ↦ Complex.arg (g s)) (w / g θ).im θ := by
      simpa [Function.comp_def, Complex.log_im] using
        (Complex.imCLM.hasFDerivAt.comp θ hlog_d.hasFDerivAt).hasDerivAt
    refine ⟨_, harg_d.const_mul (φ.mult k : ℝ), ?_⟩
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |(w / g θ).im| ≤ ‖w / g θ‖ := Complex.abs_im_le_norm _
      _ = |φ.linCoeff k| * r / ‖g θ‖ := by
          simp only [w, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
            Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ |φ.linCoeff k| * r / (|φ.constCoeff k + φ.linCoeff k * x₀| / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hr.1.le)
            (half_pos (abs_pos.mpr hne)) hnorm
      _ = 2 * |φ.linCoeff k| / |φ.constCoeff k + φ.linCoeff k * x₀| * r := by ring

private lemma harmonicArg_circle_monotone_and_limits {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {k₀ : ι} {x₀ : ℝ} (hroot : φ.projRoot k₀ = (x₀ : OnePoint ℝ)) (hpos : 0 < φ.mult k₀) :
    ∃ (ε : ℝ) (m₀ : ℤ), 0 < ε ∧
      (∀ r ∈ Set.Ioo 0 ε,
        StrictMonoOn (fun θ : ℝ ↦ φ.harmonicArg
            ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ioo 0 Real.pi) ∧
        Tendsto (fun θ : ℝ ↦ φ.harmonicArg
            ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[Set.Ioo 0 Real.pi] 0) (𝓝 ((m₀ : ℝ) * Real.pi)) ∧
        Tendsto (fun θ : ℝ ↦ φ.harmonicArg
            ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[Set.Ioo 0 Real.pi] Real.pi) (𝓝 (((m₀ + φ.mult k₀ : ℤ) : ℝ) * Real.pi))) := by
  classical
  have hb₀ : φ.linCoeff k₀ ≠ 0 := fun hb ↦
    OnePoint.coe_ne_infty x₀ (hroot.symm.trans (projRoot_of_linCoeff_eq_zero hb))
  have hx₀_eq : x₀ = -φ.constCoeff k₀ / φ.linCoeff k₀ :=
    OnePoint.coe_injective (hroot.symm.trans (projRoot_of_linCoeff_ne_zero hb₀))
  have hfac_k₀ : ∀ z : ℂ, φ.factorEval k₀ z = (φ.linCoeff k₀ : ℂ) * (z - (x₀ : ℂ)) := fun z ↦ by
    rw [factorEval_def, hx₀_eq]; push_cast; field_simp [hb₀]; ring
  let S_err : Finset ι := Finset.univ.erase k₀
  have hne_err : ∀ k ∈ S_err, φ.constCoeff k + φ.linCoeff k * x₀ ≠ 0 := fun k hk h0 ↦ by
    have hEq := (factorEval_eq_zero_iff (hφ.factor_nontrivial k) (x₀ : ℂ)).mp
      (by rw [factorEval_ofReal, h0, Complex.ofReal_zero])
    rw [← embedRealProj_coe, ← hroot] at hEq
    exact (Finset.mem_erase.mp hk).1 (hφ.projRoot_injective (embedRealProj_injective hEq.symm))
  let ε₁ : ℝ := if hne : S_err.Nonempty then
    S_err.inf' hne fun k ↦ |φ.constCoeff k + φ.linCoeff k * x₀| / (2 * (|φ.linCoeff k| + 1)) else 1
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      exact fun k hk ↦ div_pos (abs_pos.mpr (hne_err k hk)) (by positivity)
    · exact zero_lt_one
  let C : ℝ := ∑ k ∈ S_err,
    |(φ.mult k : ℝ)| * (2 * |φ.linCoeff k| / |φ.constCoeff k + φ.linCoeff k * x₀|)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
  set ε : ℝ := min ε₁ (1 / (2 * (C + 1)))
  have hε_pos : 0 < ε := by positivity
  have hεC : ε * C < 1 / 2 := by
    have h1 : ε * (2 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have hsmall_err : ∀ k ∈ S_err, ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      |φ.linCoeff k| * t ≤ |φ.constCoeff k + φ.linCoeff k * x₀| / 2 := fun k hk t ht0 htε ↦ by
    have hεk : ε ≤ |φ.constCoeff k + φ.linCoeff k * x₀| / (2 * (|φ.linCoeff k| + 1)) :=
      (min_le_left _ _).trans <| by
        dsimp only [ε₁]; rw [dite_eq_left ⟨k, hk⟩]; exact Finset.inf'_le _ hk
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|φ.linCoeff k| + 1))).mp (htε.trans hεk)
    nlinarith [abs_nonneg (φ.linCoeff k)]
  let zPol : ℝ → ℝ → ℂ := fun r θ ↦ (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let c₀ : ℤ := if 0 < φ.linCoeff k₀ then 0 else -1
  let bArgInt : ι → ℤ := fun k ↦
    if 0 < φ.constCoeff k + φ.linCoeff k * x₀ then 0 else if 0 ≤ φ.linCoeff k then 1 else -1
  let leadInt : ℤ := if 0 < φ.leadConst then 0 else 1
  let m₀ : ℤ := leadInt + φ.mult k₀ * c₀ + ∑ k ∈ S_err, φ.mult k * bArgInt k
  have hlead_eq : φ.leadArg = (leadInt : ℝ) * Real.pi := by
    dsimp only [leadInt]; split_ifs with hc
    · rw [leadArg_of_pos hc]; simp
    · rw [leadArg_of_neg (lt_of_le_of_ne (not_lt.mp hc) hφ.leadConst_ne_zero)]; simp
  have hnorm_err : ∀ k ∈ S_err, ∀ r ∈ Set.Ioo 0 ε, ∀ θ : ℝ,
      |φ.constCoeff k + φ.linCoeff k * x₀| / 2 ≤ ‖φ.factorEval k (zPol r θ)‖ := fun k hk r hr θ ↦ by
    have hsmall := hsmall_err k hk r hr.1.le hr.2.le
    have htri := norm_sub_norm_le ((φ.constCoeff k + φ.linCoeff k * x₀ : ℝ) : ℂ)
      (-(φ.linCoeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    have heq_sub : ((φ.constCoeff k + φ.linCoeff k * x₀ : ℝ) : ℂ) -
        -(φ.linCoeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        φ.factorEval k (zPol r θ) := by rw [factorEval_def]; dsimp only [zPol]; push_cast; ring
    rw [heq_sub, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one] at htri
    linarith
  have hsign_same : ∀ k ∈ S_err, ∀ y : ℝ, |y - x₀| < ε →
      (φ.constCoeff k + φ.linCoeff k * y ≠ 0) ∧
      (0 < φ.constCoeff k + φ.linCoeff k * y ↔ 0 < φ.constCoeff k + φ.linCoeff k * x₀) := by
    intro k hk y hy
    have hdiff : |φ.linCoeff k * (y - x₀)| < |φ.constCoeff k + φ.linCoeff k * x₀| := by
      rw [abs_mul]; linarith [hsmall_err k hk |y - x₀| (abs_nonneg _) hy.le,
        abs_pos.mpr (hne_err k hk)]
    have hdecomp : φ.constCoeff k + φ.linCoeff k * y =
        (φ.constCoeff k + φ.linCoeff k * x₀) + φ.linCoeff k * (y - x₀) := by ring
    rcases lt_or_gt_of_ne (hne_err k hk) with hneg | hpos_k
    · rw [abs_of_neg hneg] at hdiff
      have hy_neg : φ.constCoeff k + φ.linCoeff k * y < 0 := by linarith [(abs_lt.mp hdiff).2]
      exact ⟨hy_neg.ne, by simp [not_lt.mpr hy_neg.le, not_lt.mpr hneg.le]⟩
    · rw [abs_of_pos hpos_k] at hdiff
      have hy_pos : 0 < φ.constCoeff k + φ.linCoeff k * y := by linarith [(abs_lt.mp hdiff).1]
      exact ⟨hy_pos.ne', by simp [hy_pos, hpos_k]⟩
  refine ⟨ε, m₀, hε_pos, fun r hr ↦ ?_⟩
  have hk₀_arg : ∀ θ ∈ Set.Ioo 0 Real.pi,
      Complex.arg (φ.factorEval k₀ (zPol r θ)) = θ + (c₀ : ℝ) * Real.pi := fun θ hθ ↦ by
    rw [hfac_k₀ (zPol r θ), show zPol r θ - (x₀ : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [zPol],
      arg_mul_exp_ofReal_mul_I hb₀ hr.1 hθ]
  have hharm_split : (fun s : ℝ ↦ φ.harmonicArg (zPol r s)) = fun s ↦ φ.leadArg +
      ((φ.mult k₀ : ℝ) * Complex.arg (φ.factorEval k₀ (zPol r s)) +
      ∑ k ∈ S_err, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k (zPol r s))) :=
    funext fun s ↦ by rw [harmonicArg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hderiv_pos : ∀ θ ∈ Set.Ioo 0 Real.pi,
      ∃ dR : ℝ, HasDerivAt (fun s : ℝ ↦ φ.harmonicArg (zPol r s)) ((φ.mult k₀ : ℝ) + dR) θ ∧
        |dR| ≤ C * r := by
    intro θ hθ
    have hterm_k₀ : HasDerivAt
        (fun s : ℝ ↦ (φ.mult k₀ : ℝ) * Complex.arg (φ.factorEval k₀ (zPol r s)))
        (φ.mult k₀ : ℝ) θ :=
      (by simpa using ((hasDerivAt_id θ).add_const _).const_mul (φ.mult k₀ : ℝ) :
        HasDerivAt (fun s : ℝ ↦ (φ.mult k₀ : ℝ) * (s + (c₀ : ℝ) * Real.pi)) (φ.mult k₀ : ℝ) θ)
        |>.congr_of_eventuallyEq <|
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds hθ) fun s hs ↦ congr_arg _ (hk₀_arg s hs)
    have hterm_err : ∀ k ∈ S_err, ∃ dk : ℝ,
        HasDerivAt (fun s : ℝ ↦ (φ.mult k : ℝ) * Complex.arg (φ.factorEval k (zPol r s))) dk θ ∧
        |dk| ≤ |(φ.mult k : ℝ)| *
          (2 * |φ.linCoeff k| / |φ.constCoeff k + φ.linCoeff k * x₀|) * r := fun k hk ↦
      hasDerivAt_arg_factorEval_polar φ k (hne_err k hk) hr hθ (hnorm_err k hk r hr θ)
    let dFun : ι → ℝ := fun k ↦ if hk : k ∈ S_err then (hterm_err k hk).choose else 0
    have hsum_d : HasDerivAt
        (fun s : ℝ ↦ ∑ k ∈ S_err, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k (zPol r s)))
        (∑ k ∈ S_err, dFun k) θ := HasDerivAt.fun_sum (u := S_err) fun k hk ↦ by
      simp only [dFun, hk, dite_true]; exact (hterm_err k hk).choose_spec.1
    refine ⟨∑ k ∈ S_err, dFun k, hharm_split ▸ (hterm_k₀.fun_add hsum_d).const_add φ.leadArg, ?_⟩
    calc |∑ k ∈ S_err, dFun k| ≤ ∑ k ∈ S_err, |dFun k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S_err, |(φ.mult k : ℝ)| *
            (2 * |φ.linCoeff k| / |φ.constCoeff k + φ.linCoeff k * x₀|) * r :=
          Finset.sum_le_sum fun k hk ↦ by
            simp only [dFun, hk, dite_true]; exact (hterm_err k hk).choose_spec.2
      _ = C * r := by rw [← Finset.sum_mul]
  have hmono : StrictMonoOn (fun θ : ℝ ↦ φ.harmonicArg (zPol r θ)) (Set.Ioo 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
      (fun θ hθ ↦ (hderiv_pos θ hθ).choose_spec.1.continuousAt.continuousWithinAt) fun θ hθ ↦ by
        rw [interior_Ioo] at hθ; obtain ⟨dR, hd, hdR⟩ := hderiv_pos θ hθ; rw [hd.deriv]
        have hmult_ge : (1 : ℝ) ≤ (φ.mult k₀ : ℝ) := by exact_mod_cast hpos
        have hCr : C * r < 1 / 2 :=
          lt_of_le_of_lt (mul_comm C r ▸ mul_le_mul_of_nonneg_right hr.2.le hC_nn) hεC
        linarith [(abs_le.mp hdR).1]
  have hpol_cont : Continuous (zPol r) :=
    continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hlim_tot : ∀ (w y : ℝ) (shift : ℤ), zPol r w = (y : ℂ) → |y - x₀| < ε →
      w = (shift : ℝ) * Real.pi →
      Tendsto (fun θ : ℝ ↦ φ.harmonicArg (zPol r θ))
        (𝓝[Set.Ioo 0 Real.pi] w) (𝓝 (((m₀ + φ.mult k₀ * shift : ℤ) : ℝ) * Real.pi)) := by
    intro w y shift hwy hy hw_eq
    have hpol_t : Tendsto (zPol r) (𝓝[Set.Ioo 0 Real.pi] w) (𝓝[upperHalfSet] (y : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hwy ▸ hpol_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun θ hθ ↦ (polar_mem_ball_inter_upperHalfSet x₀ hr hθ).2)
    have hlim_err : Tendsto
        (fun θ : ℝ ↦ ∑ k ∈ S_err, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k (zPol r θ)))
        (𝓝[Set.Ioo 0 Real.pi] w) (𝓝 (∑ k ∈ S_err, (φ.mult k : ℝ) * ((bArgInt k : ℝ) * Real.pi))) :=
      tendsto_finsetSum S_err fun k hk ↦ by
        have htk := (tendsto_arg_linear_upperHalf (φ.constCoeff k) (φ.linCoeff k) y
          (hsign_same k hk y hy).1).comp hpol_t
        have hbd_eq : ((let _ := Classical.propDecidable
              if 0 < φ.constCoeff k + φ.linCoeff k * y then (0 : ℤ)
              else if 0 ≤ φ.linCoeff k then 1 else -1 : ℤ) : ℝ) = (bArgInt k : ℝ) := by
          congr 1; dsimp only [bArgInt]; have hs := (hsign_same k hk y hy).2
          by_cases hp : 0 < φ.constCoeff k + φ.linCoeff k * x₀
          · rw [ite_eq_left (hs.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h ↦ hp (hs.mp h)), ite_eq_right hp]
        rw [hbd_eq] at htk
        simpa only [Function.comp_def, factorEval_def] using tendsto_const_nhds.mul htk
    have hk₀_t : Tendsto (fun θ : ℝ ↦ (φ.mult k₀ : ℝ) * Complex.arg (φ.factorEval k₀ (zPol r θ)))
        (𝓝[Set.Ioo 0 Real.pi] w) (𝓝 ((φ.mult k₀ : ℝ) * (((c₀ + shift : ℤ) : ℝ) * Real.pi))) := by
      have h1 : Tendsto (fun θ : ℝ ↦ (φ.mult k₀ : ℝ) * (θ + (c₀ : ℝ) * Real.pi))
          (𝓝[Set.Ioo 0 Real.pi] w) (𝓝 ((φ.mult k₀ : ℝ) * (((c₀ + shift : ℤ) : ℝ) * Real.pi))) := by
        rw [show (φ.mult k₀ : ℝ) * (((c₀ + shift : ℤ) : ℝ) * Real.pi) =
            (φ.mult k₀ : ℝ) * (w + (c₀ : ℝ) * Real.pi) by rw [hw_eq]; push_cast; ring]
        exact tendsto_const_nhds.mul
          ((tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)
      exact h1.congr' (eventually_nhdsWithin_of_forall fun θ hθ ↦ congr_arg _ (hk₀_arg θ hθ).symm)
    have hsum := tendsto_const_nhds (x := φ.leadArg) |>.add (hk₀_t.add hlim_err)
    have hval_eq : φ.leadArg + ((φ.mult k₀ : ℝ) * (((c₀ + shift : ℤ) : ℝ) * Real.pi) +
        ∑ k ∈ S_err, (φ.mult k : ℝ) * ((bArgInt k : ℝ) * Real.pi)) =
        ((m₀ + φ.mult k₀ * shift : ℤ) : ℝ) * Real.pi := by
      rw [hlead_eq]; dsimp only [m₀]; push_cast
      rw [show ∑ k ∈ S_err, (φ.mult k : ℝ) * ((bArgInt k : ℝ) * Real.pi) =
          (∑ k ∈ S_err, (φ.mult k : ℝ) * (bArgInt k : ℝ)) * Real.pi by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    rwa [← hharm_split, hval_eq] at hsum
  refine ⟨hmono, ?_, ?_⟩
  · simpa using hlim_tot 0 (x₀ + r) 0 (by simp [zPol])
      (by simpa [abs_of_pos hr.1] using hr.2) (by simp)
  · simpa using hlim_tot Real.pi (x₀ - r) 1
      (by simp [zPol, Complex.exp_pi_mul_I]; ring)
      (by simpa [abs_neg, abs_of_pos hr.1] using hr.2) (by simp)

private lemma incidentUpperComponents_projRoot_fin_pos {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {k₀ : ι} {x₀ : ℝ} (hroot : φ.projRoot k₀ = (x₀ : OnePoint ℝ)) (hpos : 0 < φ.mult k₀) :
    (φ.incidentUpperComponents (x₀ : OnePoint ℝ)).Finite ∧
      (φ.incidentUpperComponents (x₀ : OnePoint ℝ)).ncard = (φ.mult k₀).natAbs - 1 := by
  classical
  obtain ⟨ε, m₀, hε_pos, hcircle⟩ := harmonicArg_circle_monotone_and_limits hφ hroot hpos
  let zPol : ℝ → ℝ → ℂ := fun r θ ↦ (x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let f : ℝ → ℝ → ℝ := fun r θ ↦ φ.harmonicArg (zPol r θ)
  have hnb0 : (𝓝[Set.Ioo 0 Real.pi] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; simp [Real.pi_pos.le])
  have hnbpi : (𝓝[Set.Ioo 0 Real.pi] Real.pi).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; simp [Real.pi_pos.le])
  have hf_bounds : ∀ r ∈ Set.Ioo 0 ε, ∀ θ ∈ Set.Ioo 0 Real.pi,
      (m₀ : ℝ) * Real.pi < f r θ ∧ f r θ < ((m₀ + φ.mult k₀ : ℤ) : ℝ) * Real.pi := by
    intro r hr θ hθ; obtain ⟨hmono, ht0, htpi⟩ := hcircle r hr; constructor
    · have hhalf : θ / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hle := le_of_tendsto ht0 <| Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ioo 0 Real.pi) (Iio_mem_nhds (half_pos hθ.1))) fun _ hs ↦
          (hmono hs.1 hhalf hs.2).le
      linarith [hmono hhalf hθ (half_lt_self hθ.1)]
    · have hmid : (θ + Real.pi) / 2 ∈ Set.Ioo 0 Real.pi :=
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      have hle := ge_of_tendsto htpi <| Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ioo 0 Real.pi)
          (Ioi_mem_nhds (show (θ + Real.pi) / 2 < Real.pi by linarith [hθ.2]))) fun _ hs ↦
          (hmono hmid hs.1 hs.2).le
      linarith [hmono hθ hmid (by linarith [hθ.2])]
  set d : ℕ := (φ.mult k₀).natAbs
  have hd_eq : (d : ℤ) = φ.mult k₀ := Int.natAbs_of_nonneg hpos.le
  let mLevel : Fin (d - 1) → ℤ := fun j ↦ m₀ + (j.1 : ℤ) + 1
  have hmLevel_lt : ∀ j : Fin (d - 1), m₀ < mLevel j ∧ mLevel j < m₀ + φ.mult k₀ := fun j ↦ by
    dsimp only [mLevel]; omega
  have hroot_ex : ∀ (j : Fin (d - 1)), ∀ r ∈ Set.Ioo 0 ε,
      ∃ θ ∈ Set.Ioo 0 Real.pi, f r θ = (mLevel j : ℝ) * Real.pi := fun j r hr ↦ by
    obtain ⟨hmono, ht0, htpi⟩ := hcircle r hr
    have hlt1 := mul_lt_mul_of_pos_right (show (m₀ : ℝ) < (mLevel j : ℝ) by
      exact_mod_cast (hmLevel_lt j).1) Real.pi_pos
    have hlt2 := mul_lt_mul_of_pos_right (show (mLevel j : ℝ) < ((m₀ + φ.mult k₀ : ℤ) : ℝ) by
      exact_mod_cast (hmLevel_lt j).2) Real.pi_pos
    obtain ⟨θ₁, hθ₁_lt, hθ₁_mem⟩ :=
      ((ht0.eventually (Iio_mem_nhds hlt1)).and self_mem_nhdsWithin).exists
    obtain ⟨θ₂, hθ₂_gt, hθ₂_mem⟩ :=
      ((htpi.eventually (Ioi_mem_nhds hlt2)).and self_mem_nhdsWithin).exists
    have hθ₁₂ : θ₁ ≤ θ₂ := by by_contra hgt; push Not at hgt; linarith [hmono hθ₂_mem hθ₁_mem hgt]
    have hpol_c : Continuous (zPol r) := continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    have hcont : ContinuousOn (f r) (Set.Icc θ₁ θ₂) :=
      (continuousOn_harmonicArg_upperHalfSet φ).comp hpol_c.continuousOn fun s hs ↦
        (polar_mem_ball_inter_upperHalfSet x₀ hr
          ⟨lt_of_lt_of_le hθ₁_mem.1 hs.1, lt_of_le_of_lt hs.2 hθ₂_mem.2⟩).2
    obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc hθ₁₂ hcont ⟨hθ₁_lt.le, hθ₂_gt.le⟩
    exact ⟨θ, ⟨lt_of_lt_of_le hθ₁_mem.1 hθ_Icc.1, lt_of_le_of_lt hθ_Icc.2 hθ₂_mem.2⟩, hθ_eq⟩
  let θ_fn : Fin (d - 1) → ℝ → ℝ := fun j r ↦
    if hr : r ∈ Set.Ioo 0 ε then (hroot_ex j r hr).choose else Real.pi / 2
  have hθ_mem : ∀ j, ∀ r ∈ Set.Ioo 0 ε, θ_fn j r ∈ Set.Ioo 0 Real.pi := fun j r hr ↦ by
    simp only [θ_fn, hr, dite_true]; exact (hroot_ex j r hr).choose_spec.1
  have hθ_eq : ∀ j, ∀ r ∈ Set.Ioo 0 ε, f r (θ_fn j r) = (mLevel j : ℝ) * Real.pi := fun j r hr ↦ by
    simp only [θ_fn, hr, dite_true]; exact (hroot_ex j r hr).choose_spec.2
  have hθ_cont : ∀ j : Fin (d - 1), ContinuousOn (θ_fn j) (Set.Ioo 0 ε) := fun j ↦
    continuousOn_unique_root_of_strictMono (F := fun r s ↦ f r s - (mLevel j : ℝ) * Real.pi)
      (fun s hs ↦ ((continuousOn_harmonicArg_upperHalfSet φ).comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun r hr ↦ (polar_mem_ball_inter_upperHalfSet x₀ hr hs).2).sub continuousOn_const)
      (fun r hr s₁ hs₁ s₂ hs₂ hlt ↦ sub_lt_sub_right ((hcircle r hr).1 hs₁ hs₂ hlt) _)
      (hθ_mem j) (fun r hr ↦ by rw [hθ_eq j r hr, sub_self])
  let γ : Fin (d - 1) → ℝ → ℂ := fun j r ↦ zPol r (θ_fn j r)
  have hγ_up : ∀ j, ∀ r ∈ Set.Ioo 0 ε, γ j r ∈ φ.upperDessinSet := fun j r hr ↦ by
    have hpol := polar_mem_ball_inter_upperHalfSet x₀ hr (hθ_mem j r hr)
    refine (mem_upperDessinSet_iff φ (γ j r)).mpr ⟨(mem_upperHalfSet_iff _).mp hpol.2, ?_⟩
    exact (mem_dessinSet_coe_iff_exists_harmonicArg_eq_int_mul_pi hφ.leadConst_ne_zero
      (factorEval_ne_zero_of_im_ne_zero hφ ((mem_upperHalfSet_iff _).mp hpol.2).ne')).mpr
      ⟨mLevel j, hθ_eq j r hr⟩
  have hmid : ε / 2 ∈ Set.Ioo 0 ε := ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  let B_fn : Fin (d - 1) → Set ℂ := fun j ↦ connectedComponentIn φ.upperDessinSet (γ j (ε / 2))
  have hγ_sub_B : ∀ j, ∀ r ∈ Set.Ioo 0 ε, γ j r ∈ B_fn j := fun j r hr ↦
    polar_curve_subset_connectedComponentIn hε_pos (hθ_cont j) (hγ_up j) ⟨r, hr, rfl⟩
  have hB_inc : ∀ j : Fin (d - 1), B_fn j ∈ φ.incidentUpperComponents (x₀ : OnePoint ℝ) := fun j ↦
    (mem_incidentUpperComponents_iff φ _ (B_fn j)).mpr
      ⟨connectedComponentIn_mem_upperBranchComponents (hγ_up j _ hmid),
        coe_mem_closure_polar_curve hε_pos (hγ_sub_B j)⟩
  have hB_inj : Function.Injective B_fn := fun j₁ j₂ hEq ↦ by
    have hmem : γ j₁ (ε / 2) ∈ B_fn j₁ := mem_connectedComponentIn (hγ_up j₁ _ hmid)
    rw [hEq] at hmem
    have harg := harmonicArg_eq_on_connectedComponentIn hφ hmem
    change f (ε / 2) (θ_fn j₁ (ε / 2)) = f (ε / 2) (θ_fn j₂ (ε / 2)) at harg
    rw [hθ_eq j₁ _ hmid, hθ_eq j₂ _ hmid] at harg
    have hm_eq : mLevel j₁ = mLevel j₂ := by exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' harg
    exact Fin.ext (by dsimp only [mLevel] at hm_eq; omega)
  have hrange_eq : Set.range B_fn = φ.incidentUpperComponents (x₀ : OnePoint ℝ) := Set.ext fun B ↦
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ hB_inc j, fun hB ↦ by
      have hB_comp := ((mem_incidentUpperComponents_iff φ _ B).mp hB).1
      obtain ⟨z, hzB, hz_ball⟩ := exists_mem_ball_of_mem_incidentUpperComponents hε_pos hB
      obtain ⟨r, hr, θ, hθ, rfl⟩ := exists_polar_of_mem_ball_inter_upperHalfSet x₀
        ⟨hz_ball, upperDessinSet_subset_upperHalfSet φ
          (subset_upperDessinSet_of_mem_upperBranchComponents hB_comp hzB)⟩
      obtain ⟨m, hm⟩ := exists_harmonicArg_eq_int_mul_pi_on_upperBranchComponent hφ hB_comp
      have hmz : f r θ = (m : ℝ) * Real.pi := hm.1 _ hzB
      obtain ⟨hlow, hhigh⟩ := hf_bounds r hr θ hθ; rw [hmz] at hlow hhigh
      have hm_gt : m₀ < m := by exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp hlow
      have hm_lt : m < m₀ + φ.mult k₀ := by
        exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp hhigh
      let j : Fin (d - 1) := ⟨(m - m₀ - 1).toNat, by omega⟩
      have hmj : mLevel j = m := by dsimp only [mLevel, j]; omega
      have hθ_eq_j := (hcircle r hr).1.injOn hθ (hθ_mem j r hr)
        (by change f r θ = f r (θ_fn j r); rw [hmz, hθ_eq j r hr, hmj])
      exact ⟨j, ((disjoint_or_eq_of_mem_upperBranchComponents hB_comp
        ((mem_incidentUpperComponents_iff φ _ _).mp (hB_inc j)).1).resolve_left
        (Set.not_disjoint_iff.mpr ⟨zPol r θ, hzB, hθ_eq_j ▸ hγ_sub_B j r hr⟩)).symm⟩⟩
  rw [← hrange_eq]
  exact ⟨Set.finite_range B_fn, by
    rw [Set.ncard_range_of_injective hB_inj, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

private lemma incidentUpperComponents_projRoot_aux {φ : SplitRatMap ι} (hφ : φ.IsRegular) (k : ι) :
    (φ.incidentUpperComponents (φ.projRoot k)).Finite ∧
      (φ.incidentUpperComponents (φ.projRoot k)).ncard = (φ.mult k).natAbs - 1 := by
  have hfin : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ (j : ι) (x : ℝ),
      ψ.projRoot j = (x : OnePoint ℝ) →
      (ψ.incidentUpperComponents (x : OnePoint ℝ)).Finite ∧
        (ψ.incidentUpperComponents (x : OnePoint ℝ)).ncard = (ψ.mult j).natAbs - 1 :=
    fun ψ hψ j x hroot ↦ (lt_or_gt_of_ne (hψ.mult_ne_zero j)).elim
      (fun hneg ↦ by
        simpa [incidentUpperComponents_inv hψ, Int.natAbs_neg] using
          incidentUpperComponents_projRoot_fin_pos hψ.inv (k₀ := j) (x₀ := x)
            ((projRoot_inv ψ j).trans hroot) (by simp [hneg]))
      (incidentUpperComponents_projRoot_fin_pos hψ hroot)
  cases hpk : φ.projRoot k with
  | infty =>
    let ψ := φ.mobiusPullback rotMatrix
    have hψ_root : ψ.projRoot k = ((0 : ℝ) : OnePoint ℝ) := by
      rw [projRoot_mobiusPullback rotMatrix (hφ.factor_nontrivial k), hpk]
      have h1 := congr_arg (mobiusActionReal rotMatrix⁻¹) mobiusActionReal_rotMatrix_zero
      rw [mobiusActionReal_inv_mobiusActionReal] at h1; exact h1.symm
    have hres := hfin ψ (hφ.mobiusPullback rotMatrix) k 0 hψ_root
    have himg := incidentUpperComponents_mobiusPullback_eq hφ isPosDet_rotMatrix
      ((0 : ℝ) : OnePoint ℝ)
    have hcard := ncard_incidentUpperComponents_mobiusPullback hφ isPosDet_rotMatrix
      ((0 : ℝ) : OnePoint ℝ)
    rw [mobiusActionReal_rotMatrix_zero] at himg hcard
    exact ⟨himg ▸ hres.1.image _, hcard.symm.trans (by simpa [ψ] using hres.2)⟩
  | coe x => exact hfin φ hφ k x hpk

/-- The set of upper-half-plane branch components incident to any special point $r_k$ of a regular
split real rational map is finite. -/
theorem finite_incidentUpperComponents_projRoot {φ : SplitRatMap ι} (hφ : φ.IsRegular) (k : ι) :
    (φ.incidentUpperComponents (φ.projRoot k)).Finite :=
  (incidentUpperComponents_projRoot_aux hφ k).1

/-- Every special point $r_k$ (zero or pole of order $|\lambda_k|$) of a regular split real
rational map has exactly $|\lambda_k| - 1$ incident upper-half-plane branch components. -/
theorem ncard_incidentUpperComponent_projRoot {φ : SplitRatMap ι} (hφ : φ.IsRegular) (k : ι) :
    (φ.incidentUpperComponents (φ.projRoot k)).ncard = (φ.mult k).natAbs - 1 :=
  (incidentUpperComponents_projRoot_aux hφ k).2

end SpecialPointValency

/-! ### Global finiteness, branch-arc correspondence, and nested-branch Jordan separation -/

section FinitenessAndArcs

/-- When $|\iota| \ge 2$ and all finite non-special critical points of a regular split real rational
map are real, the collection of all upper-half-plane branch components is finite. -/
theorem finite_upperBranchComponents {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0) :
    φ.upperBranchComponents.Finite := by
  classical
  let V_dom : Set (OnePoint ℝ) :=
    Set.range φ.projRoot ∪ {r : OnePoint ℝ | φ.IsProjNonSpecialCritPoint r}
  have hV_fin : V_dom.Finite := (Set.finite_range φ.projRoot).union <|
    (Set.Finite.insert ∞ (((finite_nonSpecialCritPoint hφ hm).preimage
      Complex.ofReal_injective.injOn).image ((↑) : ℝ → OnePoint ℝ))).subset fun r hr ↦ by
      cases r with
      | infty => exact Set.mem_insert ∞ _
      | coe x =>
        exact Set.mem_insert_of_mem ∞ ⟨x, (isProjNonSpecialCritPoint_coe φ x).mp hr, rfl⟩
  let fReal : ℝ → OnePoint ℂ := fun y ↦ ((y : ℂ) : OnePoint ℂ)
  have hfReal_inj : Function.Injective fReal := fun _ _ h ↦
    Complex.ofReal_injective (OnePoint.coe_injective h)
  let W : Set ℝ := insert 0 (fReal ⁻¹' (φ.evalProj '' (embedRealProj '' V_dom)))
  have hW_fin : W.Finite :=
    (((hV_fin.image embedRealProj).image φ.evalProj).preimage hfReal_inj.injOn).insert 0
  let Wf : Finset ℝ := hW_fin.toFinset
  have hWf_ne : Wf.Nonempty := ⟨0, hW_fin.mem_toFinset.mpr (Set.mem_insert 0 _)⟩
  let S_val : Set ℝ := ({Wf.min' hWf_ne - 1, Wf.max' hWf_ne + 1} : Set ℝ) ∪
    (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) '' (W ×ˢ W)
  have hS_fin : S_val.Finite :=
    ((Set.finite_singleton _).insert _).union ((hW_fin.prod hW_fin).image _)
  let F : Set ℂ := ⋃ v ∈ S_val, ((↑) : ℂ → OnePoint ℂ) ⁻¹' (φ.evalProj ⁻¹' {fReal v})
  have hF_fin : F.Finite := hS_fin.biUnion fun v _ ↦
    (finite_preimage_evalProj_singleton hφ hm (fReal v)).preimage OnePoint.coe_injective.injOn
  refine (hF_fin.image (connectedComponentIn φ.upperDessinSet)).subset fun B hB ↦ ?_
  obtain ⟨J, e, hJ_ne, hJ_open, hJ_ord, hJ_sign, he, hre_eq⟩ :=
    exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hB
  obtain ⟨p, q, γ, _, hγ_arc, hγ_int, hγ_img, _, hp_v, hq_v⟩ :=
    exists_endpoints_of_mem_upperBranchComponents hφ hm hreal hB
  rcases (isUpperBranchArc_iff φ p q γ).mp hγ_arc with ⟨_, hγ0, hγ1, _⟩
  have heval_B : ∀ z (hz : z ∈ B), φ.evalProj (z : OnePoint ℂ) = fReal (e ⟨z, hz⟩ : ℝ) :=
    fun z hz ↦ by
      rw [evalProj_coe_of_im_ne_zero hφ ((mem_upperDessinSet_iff φ z).mp
        (subset_upperDessinSet_of_mem_upperBranchComponents hB hz)).1.ne',
        hre_eq z hz, ← he ⟨z, hz⟩]
  have hbd_in_W : ∀ y₀ ∈ closure J, y₀ ∉ J → y₀ ∈ W := fun y₀ hy₀_cl hy₀_not ↦ by
    have hK_cl := (isCompact_univ.image ((φ.continuous_evalProj hφ).comp γ.continuous)).isClosed
    have hfJ_sub : fReal '' J ⊆ (φ.evalProj ∘ γ) '' Set.univ := by
      rintro _ ⟨y, hy, rfl⟩; set u : B := e.symm ⟨y, hy⟩
      have hu_img : (u.1 : OnePoint ℂ) ∈
          γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := hγ_img ▸ ⟨u.1, u.2, rfl⟩
      rcases hu_img with ⟨t, _, ht_eq⟩
      exact ⟨t, Set.mem_univ t, by
        change φ.evalProj (γ t) = fReal y; rw [ht_eq, heval_B u.1 u.2, e.apply_symm_apply]⟩
    rcases (hK_cl.closure_subset_iff.mpr hfJ_sub)
        (image_closure_subset_closure_image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
          ⟨y₀, hy₀_cl, rfl⟩) with ⟨t, _, ht_eq⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [show t = 0 from Subtype.ext ht0.symm, Function.comp_apply, hγ0] at ht_eq
      exact Set.mem_insert_of_mem 0 ⟨embedRealProj p,
        ⟨p, hp_v.elim (fun ⟨k, hk⟩ ↦ Or.inl ⟨k, hk.symm⟩) Or.inr, rfl⟩, ht_eq⟩
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · rw [show t = 1 from Subtype.ext ht1, Function.comp_apply, hγ1] at ht_eq
        exact Set.mem_insert_of_mem 0 ⟨embedRealProj q,
          ⟨q, hq_v.elim (fun ⟨k, hk⟩ ↦ Or.inl ⟨k, hk.symm⟩) Or.inr, rfl⟩, ht_eq⟩
      · exfalso; obtain ⟨z, hzB, hzt⟩ := hγ_int t ht0 ht1
        rw [Function.comp_apply, hzt, heval_B z hzB] at ht_eq
        exact hy₀_not (hfReal_inj ht_eq ▸ (e ⟨z, hzB⟩).2)
  have hsInf_not : ∀ hbb : BddBelow J, sInf J ∉ J := fun hbb hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open _ hmem
    linarith [csInf_le hbb (hball (show sInf J - δ / 2 ∈ Metric.ball (sInf J) δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ))]
  have hsSup_not : ∀ hba : BddAbove J, sSup J ∉ J := fun hba hmem ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open _ hmem
    linarith [le_csSup hba (hball (show sSup J + δ / 2 ∈ Metric.ball (sSup J) δ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ))]
  have hv_ex : ∃ v ∈ S_val, v ∈ J := by
    by_cases hbb : BddBelow J
    · have haW := hbd_in_W (sInf J) (csInf_mem_closure hJ_ne hbb) (hsInf_not hbb)
      by_cases hba : BddAbove J
      · have hbW := hbd_in_W (sSup J) (csSup_mem_closure hJ_ne hba) (hsSup_not hba)
        have ⟨x, hx⟩ := hJ_ne
        have hax := lt_of_le_of_ne (csInf_le hbb hx) (fun h ↦ hsInf_not hbb (h ▸ hx))
        have hxb := lt_of_le_of_ne (le_csSup hba hx) (fun h ↦ hsSup_not hba (h ▸ hx))
        obtain ⟨y₁, hy₁, hy₁m⟩ := exists_lt_of_csInf_lt hJ_ne
          (show sInf J < (sInf J + sSup J) / 2 by linarith)
        obtain ⟨y₂, hy₂, hmy₂⟩ := exists_lt_of_lt_csSup hJ_ne
          (show (sInf J + sSup J) / 2 < sSup J by linarith)
        exact ⟨_, Or.inr ⟨(sInf J, sSup J), ⟨haW, hbW⟩, rfl⟩, hJ_ord.out hy₁ hy₂ ⟨hy₁m.le, hmy₂.le⟩⟩
      · have ha_lt : sInf J < Wf.max' hWf_ne + 1 := by
          linarith [Finset.le_max' Wf (sInf J) (hW_fin.mem_toFinset.mpr haW)]
        obtain ⟨y₁, hy₁, hy₁t⟩ := exists_lt_of_csInf_lt hJ_ne ha_lt
        obtain ⟨y₂, hy₂, hty₂⟩ := not_bddAbove_iff.mp hba (Wf.max' hWf_ne + 1)
        exact ⟨_, Or.inl (Set.mem_insert_of_mem _ rfl), hJ_ord.out hy₁ hy₂ ⟨hy₁t.le, hty₂.le⟩⟩
    · have hba : BddAbove J := by
        by_contra hna
        obtain ⟨y₁, hy₁, hy₁0⟩ := not_bddBelow_iff.mp hbb 0
        obtain ⟨y₂, hy₂, h0y₂⟩ := not_bddAbove_iff.mp hna 0
        have h0J := hJ_ord.out hy₁ hy₂ ⟨hy₁0.le, h0y₂.le⟩
        exact hJ_sign.elim (fun h ↦ lt_irrefl 0 (h h0J)) (fun h ↦ lt_irrefl 0 (h h0J))
      have hbW := hbd_in_W (sSup J) (csSup_mem_closure hJ_ne hba) (hsSup_not hba)
      have hbot_lt : Wf.min' hWf_ne - 1 < sSup J := by
        linarith [Finset.min'_le Wf (sSup J) (hW_fin.mem_toFinset.mpr hbW)]
      obtain ⟨y₁, hy₁, hy₁b⟩ := not_bddBelow_iff.mp hbb (Wf.min' hWf_ne - 1)
      obtain ⟨y₂, hy₂, hby₂⟩ := exists_lt_of_lt_csSup hJ_ne hbot_lt
      exact ⟨_, Or.inl (Set.mem_insert _ _), hJ_ord.out hy₁ hy₂ ⟨hy₁b.le, hby₂.le⟩⟩
  obtain ⟨v, hvS, hvJ⟩ := hv_ex
  set z : ℂ := (e.symm ⟨v, hvJ⟩).1; have hzB : z ∈ B := (e.symm ⟨v, hvJ⟩).2
  have hzF : z ∈ F := Set.mem_biUnion hvS <| by
    change φ.evalProj (z : OnePoint ℂ) = fReal v; rw [heval_B z hzB, e.apply_symm_apply]
  rcases (mem_upperBranchComponents_iff φ B).mp hB with ⟨z₀, _, hB_eq⟩
  exact ⟨z, hzF, by rw [hB_eq]; exact (connectedComponentIn_eq (hB_eq ▸ hzB)).symm⟩

/-- Every real projective point has only finitely many incident upper-half-plane branch components
when $|\iota| \ge 2$ and all finite non-special critical points are real. -/
theorem finite_incidentUpperComponents {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    (p : OnePoint ℝ) : (φ.incidentUpperComponents p).Finite :=
  (finite_upperBranchComponents hφ hm hreal).subset fun _ h ↦
    ((mem_incidentUpperComponents_iff φ p _).mp h).1

/-- For any two real projective points $p, q$, the set of upper-half-plane branch components
joining $p$ and $q$ is finite when $|\iota| \ge 2$ and all finite non-special critical points are
real. -/
theorem finite_upperPairBranchSet {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    (p q : OnePoint ℝ) : (φ.upperPairBranchSet p q).Finite :=
  (finite_incidentUpperComponents hφ hm hreal p).subset fun _ h ↦
    ((mem_upperPairBranchSet_iff φ p q _).mp h).2.1

/-- Two real projective points $p, q$ are dessin neighbors if and only if their upper-half-plane
branch count is positive (assuming $|\iota| \ge 2$ and all finite non-special critical points are
real). -/
theorem areDessinNeighbors_iff_upperPairBranchCount_pos {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    (p q : OnePoint ℝ) :
    φ.AreDessinNeighbors p q ↔ 0 < φ.upperPairBranchCount p q := by
  rw [areDessinNeighbors_def, upperPairBranchCount_def,
    Set.ncard_pos (finite_upperPairBranchSet hφ hm hreal p q)]

/-- The interior of any upper-half-plane branch arc $\gamma$ coincides with the embedded image of
the unique upper-half-plane branch component containing an interior point of $\gamma$. -/
theorem image_connectedComponentIn_eq_of_isUpperBranchArc {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0) {p q : OnePoint ℝ}
    {γ : C(unitInterval, OnePoint ℂ)} (hγ : φ.IsUpperBranchArc p q γ) {t₀ : unitInterval} {z₀ : ℂ}
    (ht₀0 : (0 : ℝ) < (t₀ : ℝ)) (ht₀1 : (t₀ : ℝ) < 1) (hz₀ : γ t₀ = (z₀ : OnePoint ℂ)) :
    ((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn φ.upperDessinSet z₀ =
      γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := by
  classical
  rcases (isUpperBranchArc_iff φ p q γ).mp hγ with ⟨hγ_inj, hγ0, hγ1, hγ_int⟩
  have hz₀_up : z₀ ∈ φ.upperDessinSet := by
    obtain ⟨w, hw, hw_eq⟩ := hγ_int t₀ ht₀0 ht₀1
    exact OnePoint.coe_injective (hw_eq.symm.trans hz₀) ▸ hw
  let B : Set ℂ := connectedComponentIn φ.upperDessinSet z₀
  have hB_comp : B ∈ φ.upperBranchComponents :=
    connectedComponentIn_mem_upperBranchComponents hz₀_up
  let lift : ℝ → ℂ := fun s ↦
    if hs : s ∈ Set.Ioo (0 : ℝ) 1 then (hγ_int ⟨s, hs.1.le, hs.2.le⟩ hs.1 hs.2).choose else z₀
  have hlift_spec : ∀ s (hs : s ∈ Set.Ioo (0 : ℝ) 1),
      lift s ∈ φ.upperDessinSet ∧ γ ⟨s, hs.1.le, hs.2.le⟩ = (lift s : OnePoint ℂ) := fun s hs ↦ by
    simp only [lift, hs, dite_true]; exact (hγ_int ⟨s, hs.1.le, hs.2.le⟩ hs.1 hs.2).choose_spec
  have hlift_eq : ∀ (t : unitInterval) (z : ℂ), (0 : ℝ) < t → (t : ℝ) < 1 →
      γ t = (z : OnePoint ℂ) → lift t.1 = z := fun t z h0 h1 htz ↦
    OnePoint.coe_injective ((hlift_spec t.1 ⟨h0, h1⟩).2.symm.trans htz)
  have hlift_cont : ContinuousOn lift (Set.Ioo (0 : ℝ) 1) := by
    let clamp : ℝ → unitInterval := fun s ↦ ⟨max 0 (min 1 s), by simp, by simp⟩
    have hclamp_cont : Continuous clamp :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr <|
      (γ.continuous.comp hclamp_cont).continuousOn.congr fun s hs ↦ ?_
    have hcl : clamp s = ⟨s, hs.1.le, hs.2.le⟩ :=
      Subtype.ext (by dsimp only [clamp]; rw [min_eq_right hs.2.le, max_eq_right hs.1.le])
    change (lift s : OnePoint ℂ) = γ (clamp s); rw [hcl]; exact (hlift_spec s hs).2.symm
  have hlift_sub_B : lift '' Set.Ioo (0 : ℝ) 1 ⊆ B :=
    ((convex_Ioo (0 : ℝ) 1).isPreconnected.image lift hlift_cont).subset_connectedComponentIn
      ⟨(t₀ : ℝ), ⟨ht₀0, ht₀1⟩, hlift_eq t₀ z₀ ht₀0 ht₀1 hz₀⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact (hlift_spec s hs).1)
  have hlift_img_eq : ((↑) : ℂ → OnePoint ℂ) '' (lift '' Set.Ioo (0 : ℝ) 1) =
      γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := Set.ext fun P ↦
    ⟨fun ⟨_, ⟨s, hs, h1⟩, h2⟩ ↦ ⟨⟨s, hs.1.le, hs.2.le⟩, hs, (hlift_spec s hs).2.trans (h1 ▸ h2)⟩,
     fun ⟨t, ht, h⟩ ↦ ⟨lift t.1, ⟨t.1, ht, rfl⟩, (hlift_spec t.1 ht).2.symm.trans h⟩⟩
  obtain ⟨J, e, _, _, _, _, he, _⟩ :=
    exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hB_comp
  let U : Set B := {u : B | u.1 ∈ lift '' Set.Ioo (0 : ℝ) 1}
  have hU_ne : U.Nonempty := ⟨⟨z₀, mem_connectedComponentIn hz₀_up⟩,
    ⟨(t₀ : ℝ), ⟨ht₀0, ht₀1⟩, hlift_eq t₀ z₀ ht₀0 ht₀1 hz₀⟩⟩
  have hU_closed : IsClosed U := by
    have hU_eq : U = (fun u : B ↦ (u.1 : OnePoint ℂ)) ⁻¹' Set.range γ := Set.ext fun u ↦
      ⟨fun ⟨s, hs, hs_eq⟩ ↦ ⟨⟨s, hs.1.le, hs.2.le⟩, (hlift_spec s hs).2.trans (by rw [hs_eq])⟩,
       fun ⟨t, ht_eq⟩ ↦ by
        have him_pos := ((mem_upperDessinSet_iff φ u.1).mp
          (subset_upperDessinSet_of_mem_upperBranchComponents hB_comp u.2)).1
        have hnot_end : ∀ (b : unitInterval) (r : OnePoint ℝ), γ b = embedRealProj r → t ≠ b :=
          fun b r hγb htb ↦ him_pos.ne' <| (coe_mem_realProjLine_iff u.1).mp <| by
            dsimp only at ht_eq; rw [← ht_eq, htb, hγb]; exact embedRealProj_mem_realProjLine r
        have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h ↦ hnot_end 0 p hγ0 (Subtype.ext h.symm)
        have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h ↦ hnot_end 1 q hγ1 (Subtype.ext h)
        exact ⟨t.1, ⟨ht0, ht1⟩, hlift_eq t u.1 ht0 ht1 ht_eq⟩⟩
    rw [hU_eq]
    exact (isCompact_range γ.continuous).isClosed.preimage
      (OnePoint.continuous_coe.comp continuous_subtype_val)
  have hU_open : IsOpen U := by
    let g : ℝ → ℝ := fun s ↦ (φ.evalComplex (lift s)).re
    have heval_cont : ContinuousOn φ.evalComplex B := fun z hz ↦
      (φ.analyticAt_evalComplex (factorEval_ne_zero_of_im_ne_zero hφ
        ((mem_upperDessinSet_iff φ z).mp
          (subset_upperDessinSet_of_mem_upperBranchComponents hB_comp hz)).1.ne'))
        |>.continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn <| heval_cont.comp hlift_cont fun s hs ↦
        hlift_sub_B ⟨s, hs, rfl⟩
    have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ hEq ↦ by
      have hsub : e ⟨lift s₁, hlift_sub_B ⟨s₁, hs₁, rfl⟩⟩ =
          e ⟨lift s₂, hlift_sub_B ⟨s₂, hs₂, rfl⟩⟩ := Subtype.ext (by rw [he, he]; exact hEq)
      exact congr_arg Subtype.val (hγ_inj ((hlift_spec s₁ hs₁).2.trans
        ((congr_arg ((↑) : ℂ → OnePoint ℂ) (congr_arg Subtype.val (e.injective hsub))).trans
          (hlift_spec s₂ hs₂).2.symm)))
    have hg_open : IsOpen (g '' Set.Ioo (0 : ℝ) 1) := by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hs₁_mem : s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hs0, by linarith⟩
      have hs₂_mem : (s + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hIcc_sub : Set.Icc (s / 2) ((s + 1) / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨lt_of_lt_of_le hs₁_mem.1 ht.1, lt_of_le_of_lt ht.2 hs₂_mem.2⟩
      rcases hg_cont.strictMonoOn_of_injOn_Ioo zero_lt_one hg_inj with hmono | hanti
      · refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds
            ⟨hmono hs₁_mem ⟨hs0, hs1⟩ (by linarith), hmono ⟨hs0, hs1⟩ hs₂_mem (by linarith)⟩) ?_
        rw [← (hg_cont.mono hIcc_sub).image_Ioo_of_strictMonoOn (by linarith) (hmono.mono hIcc_sub)]
        exact Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc_sub)
      · refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds
            ⟨hanti ⟨hs0, hs1⟩ hs₂_mem (by linarith), hanti hs₁_mem ⟨hs0, hs1⟩ (by linarith)⟩) ?_
        rw [← (hg_cont.mono hIcc_sub).image_Ioo_of_strictAntiOn (by linarith) (hanti.mono hIcc_sub)]
        exact Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc_sub)
    have hU_pre : U = (fun u : B ↦ (e u : ℝ)) ⁻¹' (g '' Set.Ioo (0 : ℝ) 1) := Set.ext fun u ↦
      ⟨fun ⟨s, hs, hs_eq⟩ ↦ ⟨s, hs, by dsimp only [g]; rw [hs_eq, ← he u]⟩,
       fun ⟨s, hs, hs_eq⟩ ↦ ⟨s, hs, congr_arg Subtype.val <| e.injective <|
        (Subtype.ext (by rw [he]; exact hs_eq) : e ⟨lift s, hlift_sub_B ⟨s, hs, rfl⟩⟩ = e u)⟩⟩
    rw [hU_pre]; exact hg_open.preimage (continuous_subtype_val.comp e.continuous)
  have _ : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_of_mem_upperBranchComponents hB_comp)
  have hU_univ := (isClopen_iff.mp ⟨hU_closed, hU_open⟩).resolve_left hU_ne.ne_empty
  have hB_eq : B = lift '' Set.Ioo (0 : ℝ) 1 :=
    subset_antisymm (fun z hzB ↦ by
      have hmem : (⟨z, hzB⟩ : B) ∈ U := hU_univ ▸ Set.mem_univ _; exact hmem) hlift_sub_B
  rw [← hlift_img_eq, ← hB_eq]

/-- The upper-half-plane branch component parametrized by an upper branch arc from $p$ to $q$
belongs to `φ.upperPairBranchSet p q`. -/
theorem connectedComponentIn_mem_upperPairBranchSet_of_isUpperBranchArc {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {p q : OnePoint ℝ} {γ : C(unitInterval, OnePoint ℂ)} (hγ : φ.IsUpperBranchArc p q γ)
    {t₀ : unitInterval} {z₀ : ℂ} (ht₀0 : (0 : ℝ) < (t₀ : ℝ)) (ht₀1 : (t₀ : ℝ) < 1)
    (hz₀ : γ t₀ = (z₀ : OnePoint ℂ)) :
    connectedComponentIn φ.upperDessinSet z₀ ∈ φ.upperPairBranchSet p q := by
  rcases (isUpperBranchArc_iff φ p q γ).mp hγ with ⟨hγ_inj, hγ0, hγ1, hγ_int⟩
  have hz₀_up : z₀ ∈ φ.upperDessinSet := by
    obtain ⟨w, hw, hw_eq⟩ := hγ_int t₀ ht₀0 ht₀1
    exact OnePoint.coe_injective (hw_eq.symm.trans hz₀) ▸ hw
  have himg := image_connectedComponentIn_eq_of_isUpperBranchArc hφ hreal hγ ht₀0 ht₀1 hz₀
  have hpq : p ≠ q := fun hEq ↦ zero_ne_one <| congr_arg Subtype.val <|
    hγ_inj (hγ0.trans ((congr_arg embedRealProj hEq).trans hγ1.symm))
  have hcl_all : ∀ w : unitInterval,
      w ∈ closure {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := fun w ↦ by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg_eq : Subtype.val '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} =
        Set.Ioo (0 : ℝ) 1 := Set.ext fun x ↦
      ⟨fun ⟨_, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨⟨x, hx.1.le, hx.2.le⟩, hx, rfl⟩⟩
    rw [himg_eq, closure_Ioo zero_ne_one]; exact w.2
  have hcl_end : ∀ w : unitInterval,
      γ w ∈ closure (((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn φ.upperDessinSet z₀) :=
    fun w ↦ by rw [himg]; exact image_closure_subset_closure_image γ.continuous ⟨w, hcl_all w, rfl⟩
  exact (mem_upperPairBranchSet_iff φ p q _).mpr
    ⟨hpq, (mem_incidentUpperComponents_iff φ p _).mpr
      ⟨connectedComponentIn_mem_upperBranchComponents hz₀_up, hγ0 ▸ hcl_end 0⟩,
      (mem_incidentUpperComponents_iff φ q _).mpr
      ⟨connectedComponentIn_mem_upperBranchComponents hz₀_up, hγ1 ▸ hcl_end 1⟩⟩

/-- Two real projective points $p, q$ are dessin neighbors if and only if they are joined by a
simple upper-half-plane branch arc (when $|\iota| \ge 2$ and all finite non-special critical points
are real). -/
theorem areDessinNeighbors_iff_exists_isUpperBranchArc {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    (p q : OnePoint ℝ) :
    φ.AreDessinNeighbors p q ↔ ∃ γ : C(unitInterval, OnePoint ℂ), φ.IsUpperBranchArc p q γ := by
  constructor
  · intro hN
    rcases (areDessinNeighbors_def φ p q).mp hN with ⟨B, hB⟩
    rcases (mem_upperPairBranchSet_iff φ p q B).mp hB with ⟨hpq, hpB, hqB⟩
    rcases (mem_incidentUpperComponents_iff φ p B).mp hpB with ⟨hB_comp, hp_cl⟩
    obtain ⟨p', q', γ, _, hγ_arc, _, _, hcl_inter, _, _⟩ :=
      exists_endpoints_of_mem_upperBranchComponents hφ hm hreal hB_comp
    have hmem : ∀ r, embedRealProj r ∈ closure (((↑) : ℂ → OnePoint ℂ) '' B) →
        r = p' ∨ r = q' := fun r hr ↦
      (hcl_inter ▸ ⟨hr, embedRealProj_mem_realProjLine r⟩ :
        embedRealProj r ∈ ({embedRealProj p', embedRealProj q'} : Set _)).imp
        (fun h ↦ embedRealProj_injective h) (fun h ↦ embedRealProj_injective h)
    rcases hmem p hp_cl with rfl | rfl <;>
      rcases hmem q ((mem_incidentUpperComponents_iff φ q B).mp hqB).2 with rfl | rfl
    · exact (hpq rfl).elim
    · exact ⟨γ, hγ_arc⟩
    · exact ⟨_, hγ_arc.symm⟩
    · exact (hpq rfl).elim
  · rintro ⟨γ, hγ⟩
    obtain ⟨z₀, _, hz₀⟩ := ((isUpperBranchArc_iff φ p q γ).mp hγ).2.2.2
      ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    exact (areDessinNeighbors_def φ p q).mpr ⟨connectedComponentIn φ.upperDessinSet z₀,
      connectedComponentIn_mem_upperPairBranchSet_of_isUpperBranchArc hφ hreal hγ
        (by norm_num) (by norm_num) hz₀⟩

/-- Nested-branch Jordan separation: if $\gamma : [0, 1] \to \mathbb{C}$ parametrizes an
upper-half-plane branch component $B$ between $u < v$, then any other upper-half-plane branch
component $B' \neq B$ incident to some $x \in (u, v)$ lies inside `enclosedRegion γ u v`, has all
finite real endpoints in $[u, v]$, and is not incident to $\infty$. -/
theorem subset_enclosedRegion_of_incident_Ioo {φ : SplitRatMap ι} {u v x : ℝ} (huv : u < v)
    (hx : x ∈ Set.Ioo u v) {B B' : Set ℂ} (hB : B ∈ φ.upperBranchComponents)
    (hB' : B' ∈ φ.incidentUpperComponents (x : OnePoint ℝ)) (hne : B' ≠ B)
    {γ : C(unitInterval, ℂ)} (hγ0 : γ 0 = (u : ℂ)) (hγ1 : γ 1 = (v : ℂ))
    (hγ_int : ∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ B) :
    (((↑) : ℂ → OnePoint ℂ) '' B' ⊆ enclosedRegion γ u v) ∧
    (∀ y : ℝ, B' ∈ φ.incidentUpperComponents (y : OnePoint ℝ) → y ∈ Set.Icc u v) ∧
    B' ∉ φ.incidentUpperComponents ∞ := by
  have hγ_im : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (γ t).im := fun t ht0 ht1 ↦
    ((mem_upperDessinSet_iff φ (γ t)).mp (subset_upperDessinSet_of_mem_upperBranchComponents hB
      (hγ_int t (lt_of_le_of_ne t.2.1 fun h ↦ ht0 (Subtype.ext h.symm))
        (lt_of_le_of_ne t.2.2 fun h ↦ ht1 (Subtype.ext h))))).1
  rcases (mem_incidentUpperComponents_iff φ _ B').mp hB' with ⟨hB'_comp, hB'_cl⟩
  have hdisj : ((↑) : ℂ → OnePoint ℂ) '' B' ⊆ (((↑) : ℂ → OnePoint ℂ) '' conjLoopSet γ)ᶜ := by
    rintro _ ⟨w, hwB', rfl⟩ ⟨w', hw'L, hw_eq⟩
    obtain rfl : w = w' := (OnePoint.coe_injective hw_eq).symm
    have hw_im : 0 < w.im := ((mem_upperDessinSet_iff φ w).mp
      (subset_upperDessinSet_of_mem_upperBranchComponents hB'_comp hwB')).1
    rcases conjLoopSet_mem_cases_of_notMem_lowerHalf hγ0 hγ1 hγ_im hw'L
      (fun hl ↦ lt_asymm hw_im ((mem_lowerHalfSet_iff w).mp hl)) with hwu | hwv | ⟨t, ht0, ht1, htw⟩
    · simp [hwu] at hw_im
    · simp [hwv] at hw_im
    · exact hne ((disjoint_or_eq_of_mem_upperBranchComponents hB'_comp hB).resolve_left
        (Set.not_disjoint_iff.mpr ⟨w, hwB', htw ▸ hγ_int t
          (lt_of_le_of_ne t.2.1 fun h ↦ ht0 (Subtype.ext h.symm))
          (lt_of_le_of_ne t.2.2 fun h ↦ ht1 (Subtype.ext h))⟩))
  obtain ⟨_, hp_enc, ⟨z₀, hz₀B', rfl⟩⟩ := mem_closure_iff.mp hB'_cl _
    (isOpen_enclosedRegion γ u v)
    (by rw [embedRealProj_coe]; exact mem_enclosedRegion_of_mem_Ioo hγ0 hγ1 hγ_im hx)
  have hsub_enc : ((↑) : ℂ → OnePoint ℂ) '' B' ⊆ enclosedRegion γ u v := by
    rw [enclosedRegion_def] at hp_enc ⊢; rw [connectedComponentIn_eq hp_enc]
    exact ((isPreconnected_of_mem_upperBranchComponents hB'_comp).image _
      OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨z₀, hz₀B', rfl⟩ hdisj
  refine ⟨hsub_enc, fun y hy ↦ mem_Icc_of_real_mem_closure_enclosedRegion huv hγ0 hγ1 hγ_im <|
      closure_mono hsub_enc (embedRealProj_coe y ▸
        ((mem_incidentUpperComponents_iff φ _ B').mp hy).2), fun hinf ↦ ?_⟩
  rcases closure_enclosedRegion_subset γ u v (closure_mono hsub_enc
      (embedRealProj_infty ▸ ((mem_incidentUpperComponents_iff φ ∞ B').mp hinf).2)) with
    hE | ⟨_, _, hcoe⟩
  · exact infty_notMem_enclosedRegion hγ0 hγ1 hγ_im hE
  · exact OnePoint.coe_ne_infty _ hcoe

end FinitenessAndArcs

/-! ### Non-vacuity witness -/

section Witnesses

private noncomputable def valencyWitnessMap : SplitRatMap (Fin 3) :=
  ⟨9, ![0, 1, 1], ![-1, -1, 1], ![1, -2, 1]⟩

private lemma isRegular_valencyWitnessMap : valencyWitnessMap.IsRegular := by
  have hroot : ∀ k : Fin 3, valencyWitnessMap.projRoot k =
      ((-valencyWitnessMap.constCoeff k / valencyWitnessMap.linCoeff k : ℝ) : OnePoint ℝ) :=
    fun k ↦ projRoot_of_linCoeff_ne_zero (by fin_cases k <;> norm_num [valencyWitnessMap])
  rw [isRegular_iff]
  refine ⟨by norm_num [valencyWitnessMap], fun k ↦ by fin_cases k <;> simp [valencyWitnessMap],
    fun k ↦ by fin_cases k <;> simp [valencyWitnessMap], by decide, fun k₁ k₂ h ↦ ?_⟩
  rw [hroot k₁, hroot k₂, OnePoint.coe_eq_coe] at h
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (norm_num [valencyWitnessMap] at h)

/-- Concrete non-vacuity witness on `SplitRatMap (Fin 3)`:
$\varphi(z) = 9 (-z)(1 + z) / (1 - z)^2$ is regular, has all finite non-special critical points
real with unique simple critical point $c = -1/3$ of upper valency $1$, has pole $r_1 = 1$ of
order $2$ (upper valency $1$) and simple zero $r_0 = 0$ (upper valency $0$), and has $r_1$ and
$-1/3$ as dessin neighbors. -/
theorem exists_vertexValency_witnesses :
    ∃ φ : SplitRatMap (Fin 3), φ.IsRegular ∧
      (∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0) ∧
      φ.IsNonSpecialCritPoint ((-1 / 3 : ℝ) : ℂ) ∧
      deriv (deriv φ.evalComplex) ((-1 / 3 : ℝ) : ℂ) ≠ 0 ∧
      (φ.incidentUpperComponents ((-1 / 3 : ℝ) : OnePoint ℝ)).ncard = 1 ∧
      (φ.incidentUpperComponents (φ.projRoot 1)).ncard = 1 ∧
      (φ.incidentUpperComponents (φ.projRoot 0)).ncard = 0 ∧
      φ.AreDessinNeighbors (φ.projRoot 1) ((-1 / 3 : ℝ) : OnePoint ℝ) := by
  let φ := valencyWitnessMap
  have hφ : φ.IsRegular := isRegular_valencyWitnessMap
  have hm : 2 ≤ Fintype.card (Fin 3) := by decide
  have hc_crit : φ.IsNonSpecialCritPoint ((-1 / 3 : ℝ) : ℂ) := by
    rw [isNonSpecialCritPoint_iff_aeval_eq_zero hφ, aeval_logDerivNumPoly,
      show φ.finFactorSet = Finset.univ by
        ext k; rw [mem_finFactorSet_iff]; fin_cases k <;> simp [φ, valencyWitnessMap],
      Fin.sum_univ_three,
      show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    norm_num [φ, valencyWitnessMap, factorEval_def]
  have hS_crit : ∀ x ∈ ({(-1 / 3 : ℝ)} : Set ℝ), φ.IsNonSpecialCritPoint (x : ℂ) := by
    rintro x rfl; exact hc_crit
  have hS_card : ({(-1 / 3 : ℝ)} : Set ℝ).ncard = Fintype.card (Fin 3) - 2 := by simp
  have hcrit_eq := all_crit_real_of_ncard_real_crit_eq hφ hm hS_crit hS_card
  have hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0 := fun z hz ↦ by
    have hz' : z ∈ {w : ℂ | φ.IsNonSpecialCritPoint w} := hz
    rw [hcrit_eq] at hz'; rcases hz' with ⟨x, _, rfl⟩; simp
  have hc_simple : deriv (deriv φ.evalComplex) ((-1 / 3 : ℝ) : ℂ) ≠ 0 := by
    rw [deriv_deriv_evalComplex_ofReal ((isNonSpecialCritPoint_iff φ _).mp hc_crit).1,
      ne_eq, Complex.ofReal_eq_zero]
    exact deriv_deriv_evalReal_ne_zero_of_ncard_real_crit_eq hφ hm hS_crit hS_card rfl
  have hval_k := fun k ↦ ncard_incidentUpperComponent_projRoot hφ k
  have hnot_inf := not_isProjNonSpecialCritPoint_infty_of_ncard_real_crit_eq hφ hm hS_crit hS_card
  have hneigh : φ.AreDessinNeighbors (φ.projRoot 1) ((-1 / 3 : ℝ) : OnePoint ℝ) := by
    obtain ⟨B, hBc, _⟩ := existsUnique_incidentUpperComponent_of_simpleCrit hφ hc_crit hc_simple
    rcases (mem_incidentUpperComponents_iff φ _ B).mp hBc with ⟨hB_comp, hBc_cl⟩
    obtain ⟨p, q, _, hpq, _, _, _, hcl_inter, _, _⟩ :=
      exists_endpoints_of_mem_upperBranchComponents hφ hm hreal hB_comp
    have hother_eq : ∀ r : OnePoint ℝ, B ∈ φ.incidentUpperComponents r →
        r ≠ ((-1 / 3 : ℝ) : OnePoint ℝ) → r = φ.projRoot 1 := fun r hr hne_c ↦ by
      have hrv : (∃ k : Fin 3, r = φ.projRoot k) ∨ φ.IsProjNonSpecialCritPoint r := by
        by_contra hnot; push Not at hnot
        rw [incidentUpperComponents_eq_empty_of_not_special_not_crit hφ hnot.1 hnot.2] at hr
        exact hr
      rcases hrv with ⟨k, rfl⟩ | hrc
      · fin_cases k
        · have hpos := (Set.ncard_pos (finite_incidentUpperComponents_projRoot hφ 0)).mpr ⟨B, hr⟩
          rw [hval_k 0] at hpos; simp [φ, valencyWitnessMap] at hpos
        · rfl
        · have hpos := (Set.ncard_pos (finite_incidentUpperComponents_projRoot hφ 2)).mpr ⟨B, hr⟩
          rw [hval_k 2] at hpos; simp [φ, valencyWitnessMap] at hpos
      · exfalso; cases r with
        | infty => exact hnot_inf hrc
        | coe x =>
          have hx' : (x : ℂ) ∈ {w : ℂ | φ.IsNonSpecialCritPoint w} :=
            (isProjNonSpecialCritPoint_coe φ x).mp hrc
          rw [hcrit_eq] at hx'; rcases hx' with ⟨y, rfl, hxy⟩
          exact hne_c (congr_arg ((↑) : ℝ → OnePoint ℝ) (Complex.ofReal_injective hxy.symm))
    have hinc_end : ∀ r, embedRealProj r ∈ ({embedRealProj p, embedRealProj q} : Set _) →
        B ∈ φ.incidentUpperComponents r := fun r hr ↦
      (mem_incidentUpperComponents_iff φ r B).mpr ⟨hB_comp, (hcl_inter ▸ hr).1⟩
    have hfinish : ∀ r, r ≠ ((-1 / 3 : ℝ) : OnePoint ℝ) → B ∈ φ.incidentUpperComponents r →
        φ.AreDessinNeighbors (φ.projRoot 1) ((-1 / 3 : ℝ) : OnePoint ℝ) := fun r hne hr ↦ by
      have hr1 := hother_eq r hr hne
      exact (areDessinNeighbors_def φ _ _).mpr
        ⟨B, (mem_upperPairBranchSet_iff φ _ _ B).mpr ⟨hr1 ▸ hne, hr1 ▸ hr, hBc⟩⟩
    rcases (hcl_inter ▸ ⟨hBc_cl, embedRealProj_mem_realProjLine _⟩ :
        embedRealProj ((-1 / 3 : ℝ) : OnePoint ℝ) ∈
          ({embedRealProj p, embedRealProj q} : Set _)) with hcp | hcq
    · exact hfinish q ((embedRealProj_injective hcp).symm ▸ hpq.symm) (hinc_end q (Or.inr rfl))
    · exact hfinish p ((embedRealProj_injective hcq).symm ▸ hpq) (hinc_end p (Or.inl rfl))
  exact ⟨φ, hφ, hreal, hc_crit, hc_simple, ncard_incidentUpperComponent_of_simpleCrit hφ hc_crit
    hc_simple, by simpa [φ, valencyWitnessMap] using hval_k 1,
    by simpa [φ, valencyWitnessMap] using hval_k 0, hneigh⟩

end Witnesses

end SplitRatMap

end RealDessin
