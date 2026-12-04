module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsVariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.LargeDeviations.CramerLowerTail
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Central Limit Theorem and Moderate Deviations for Ruelle–Gibbs Equilibria

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential `ψ` on
a finite-alphabet topological Markov shift `OneSidedMarkovSpace T`, this module develops the
probabilistic limit theorems driven by Gordin's martingale-difference decomposition and the
normalized Ruelle transfer operator `normalizedTransferOp`:

1. **Reversed-filtration conditional expectation identity**: for every bounded measurable observable
   `f`, `ν[f ∘ (σ_T^+)^[k] | comap ((σ_T^+)^[k + 1])] =ᵐ[ν] (L̃ f) ∘ (σ_T^+)^[k + 1]`, yielding the
   martingale-difference and conditional-variance identities for `gordinDefect`.
2. **Central limit theorem for Hölder observables and Gibbs cylinder information**: reversing
   Gordin's martingale sum into a bounded-jump martingale difference array, identifying the
   predictable quadratic variation via Birkhoff's pointwise ergodic theorem, and removing the
   bounded coboundary via Slutsky's theorem establishes convergence in distribution to
   `gaussianReal 0 ⟨asymptoticVariance σ_T^+ f ν, _⟩` (and pointwise Gaussian CDF convergence when
   `0 < asymptoticVariance`), together with the corresponding CLT for centered log cylinder
   measures `Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) + h_ν * n`.
3. **Exact exponential martingale identity, $\forall \varepsilon$ quartic-error CGF bounds, and
   moderate deviations**: an inductive transfer-operator identity gives the exact compensated
   exponential martingale `∫ exp (t * S_n M - ∑_{k < n} log (L̃ (exp (t * M)) ∘ σ^{k+1})) dν = 1`,
   which combines with Hölder's inequality (`p = 1 + ε`, `r = 1 - ε`), the Poisson decomposition of
   `L̃ (M^2) - σ^2`, and the antitone Azuma–Hoeffding CGF bound to produce $\forall \varepsilon \in
   (0, 1)$ two-sided quartic-error CGF bounds and logarithmic moderate deviation principles for both
   centered Birkhoff sums and Gibbs cylinder information.
4. **Concrete `[Nontrivial]` witnesses**: fair binary Bernoulli shift `bernoulliOneSidedFinTwo`
   with `f = 1_{[0]}` (`σ^2 = 1 / 4 > 0`) witnessing both the Gaussian CDF CLT and moderate
   deviations, alongside a nonzero coboundary witness with `σ^2 = 0` converging in distribution to
   `gaussianReal 0 0`.

## Main declarations
- Reversed-filtration conditional expectation:
  `Dynamics.IsRuelleGibbsEquilibrium.condExp_comp_iterate_eq_normalizedTransferOp`,
  `Dynamics.IsRuelleGibbsEquilibrium.condExp_gordinDefect_comp_iterate_eq_zero`,
  `Dynamics.IsRuelleGibbsEquilibrium.condExp_gordinDefect_sq_comp_iterate`.
- Central limit theorems:
  `Dynamics.IsRuelleGibbsEquilibrium.tendstoInDistribution_birkhoffSum_div_sqrt`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_measureReal_birkhoffSum_div_sqrt_le`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendstoInDistribution_log_cylinder_add_entropy_div_sqrt`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_measureReal_log_cylinder_add_entropy_div_sqrt_le`.
- Exponential martingale, CGF bounds, and moderate deviations:
  `Dynamics.IsRuelleGibbsEquilibrium.integral_exp_gordinDefect_sub_log_normalizedTransferOp_eq_one`,
  `Dynamics.IsRuelleGibbsEquilibrium.forall_eps_cgf_bounds_birkhoffSum_gordinDefect`,
  `Dynamics.IsRuelleGibbsEquilibrium.forall_eps_cgf_bounds_birkhoffSum_centered`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_inv_sq_mul_log_prob_birkhoffSum_ge`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_inv_sq_mul_log_prob_log_cylinder_ge`.
- Concrete `[Nontrivial]` witnesses:
  `Dynamics.bernoulli_fin_two_cylinder_clt_and_modDev_witness`,
  `Dynamics.bernoulli_fin_two_coboundary_degenerate_clt_witness`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### Private Analytical and Transfer-Operator Helpers -/

section PrivateHelpers

private lemma integrable_of_abs_le_clt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

private lemma memLp_of_abs_le_clt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : MemLp f p μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

private lemma abs_exp_sub_quadratic_le_cube {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have hb := Real.exp_bound hu (n := 3) (by norm_num)
  rw [show ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  exact hb.trans
    (mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) 3) (by norm_num [Nat.factorial]))

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hb := Real.abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith : |-u| < 1) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at hb
  rw [show |Real.log (1 + u) - u| = |-u + Real.log (1 + u)| by rw [sub_eq_neg_add]]
  refine hb.trans ?_; rw [sq_abs]
  calc u ^ 2 / (1 - |u|) ≤ u ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
    _ = 2 * u ^ 2 := by ring

private lemma tendsto_measureReal_norm_div_sqrt_ge_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {W : ℕ → Ω → ℝ} {B : ℝ} (hB : ∀ n x, |W n x| ≤ B) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ.real {x | ε ≤ ‖W n x / Real.sqrt (n : ℝ)‖}) atTop (𝓝 0) := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ max B 0 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n _ hlt
  have hemp : {x : Ω | ε ≤ ‖W n x / Real.sqrt (n : ℝ)‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] at hx
      have hle : |W n x| / Real.sqrt (n : ℝ) ≤ max B 0 / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right ((hB n x).trans (le_max_left B 0)) (Real.sqrt_nonneg (n : ℝ))
      linarith
  rw [hemp, measureReal_empty]

private lemma integrable_exp_mul_of_abs_le_clt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {c M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ Real.exp (c * f x)) μ :=
  integrable_of_abs_le_clt ((measurable_const.mul hf).exp) (B := Real.exp (|c| * M)) fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)

private lemma tendsto_measureReal_le_gaussian_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hX_meas : ∀ n, AEMeasurable (X n) μ)
    (hdist : let _ : IsProbabilityMeasure (gaussianReal 0 ⟨σSq, hσ.le⟩) :=
        instIsProbabilityMeasureGaussianReal _ _
      TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ μ)
        (gaussianReal 0 ⟨σSq, hσ.le⟩)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real {x | X n x ≤ t}) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi * σSq))⁻¹ *
        ∫ x in Set.Iic t, Real.exp (-(x ^ 2) / (2 * σSq)))) := by
  let v : ℝ≥0 := ⟨σSq, hσ.le⟩
  let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal _ _
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hσ.ne'
  have hsup := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) hv hX_meas HasLaw.id).mp hdist
  have hcdf_eq : cdf (gaussianReal 0 v) t = (Real.sqrt (2 * Real.pi * σSq))⁻¹ *
      ∫ x in Set.Iic t, Real.exp (-(x ^ 2) / (2 * σSq)) := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Iic t),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 v x)]
    simp_rw [gaussianPDFReal_def, sub_zero]; rw [integral_const_mul]; rfl
  rw [← hcdf_eq, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup; rw [Real.norm_eq_abs]
  exact le_csSup ((bddAbove_range_abs_measureReal_le_sub μ (gaussianReal 0 v) (X n) id).mono <| by
    rintro _ ⟨r, rfl⟩; exact ⟨r, by dsimp only; rw [cdf_eq_real]; rfl⟩) ⟨t, rfl⟩

end PrivateHelpers

section BranchWeightHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

private lemma sum_branchWeight_ruelle_eq_one_clt (x : OneSidedMarkovSpace T) :
    ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x = 1 := by
  have h1 := sftBranchTransferOp_ruelleNormalizedWeight_eq (T := T) (ψ := ψ) (lam := lam)
    (fun y ↦ (H.eigenfunc_pos y).ne') (fun _ ↦ 1) x
  rw [normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
    H.sftTransferOp_eigenfunc x, sftBranchTransferOp_def] at h1
  rwa [show (∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x * 1) =
    ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x from
    Finset.sum_congr rfl fun _ _ ↦ mul_one _] at h1

private lemma branchWeight_ruelle_nonneg_clt (a : ι) (x : OneSidedMarkovSpace T) :
    0 ≤ branchWeight T (ruelleNormalizedWeight T ψ lam h) a x :=
  branchWeight_nonneg
    (fun y ↦ (ruelleNormalizedWeight_pos H.eigval_pos H.eigenfunc_pos y).le) a x

private lemma abs_normalizedTransferOp_le_clt {f : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x : OneSidedMarkovSpace T) :
    |normalizedTransferOp T ψ lam h f x| ≤ B := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : ι, |branchWeight T (ruelleNormalizedWeight T ψ lam h) a x *
          f (oneSidedInverseBranch T a x)|
      ≤ ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x * B :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg (branchWeight_ruelle_nonneg_clt H a x)]
          exact mul_le_mul_of_nonneg_left (hB _) (branchWeight_ruelle_nonneg_clt H a x)
    _ = B := by rw [← Finset.sum_mul, sum_branchWeight_ruelle_eq_one_clt H x, one_mul]

private lemma normalizedTransferOp_ge_const_clt {f : OneSidedMarkovSpace T → ℝ} {c : ℝ}
    (hc : ∀ y, c ≤ f y) (x : OneSidedMarkovSpace T) :
    c ≤ normalizedTransferOp T ψ lam h f x := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def]
  calc c = (∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x) * c := by
        rw [sum_branchWeight_ruelle_eq_one_clt H x, one_mul]
    _ = ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x * c := Finset.sum_mul _ _ _
    _ ≤ ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x *
          f (oneSidedInverseBranch T a x) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hc _) (branchWeight_ruelle_nonneg_clt H a x)

private lemma normalizedTransferOp_le_const_clt {f : OneSidedMarkovSpace T → ℝ} {c : ℝ}
    (hc : ∀ y, f y ≤ c) (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h f x ≤ c := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def]
  calc ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x *
          f (oneSidedInverseBranch T a x)
      ≤ ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x * c :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hc _) (branchWeight_ruelle_nonneg_clt H a x)
    _ = c := by rw [← Finset.sum_mul, sum_branchWeight_ruelle_eq_one_clt H x, one_mul]

private lemma normalizedTransferOp_linear_comb_clt (f₁ f₂ : OneSidedMarkovSpace T → ℝ) (a b : ℝ)
    (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h (fun y ↦ a * f₁ y + b * f₂ y) x =
      a * normalizedTransferOp T ψ lam h f₁ x + b * normalizedTransferOp T ψ lam h f₂ x := by
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    ← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def, sftBranchTransferOp_def, sftBranchTransferOp_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_log_normalizedTransferOp_exp_gordinDefect_le
    {f : OneSidedMarkovSpace T → ℝ} {B s : ℝ}
    (hB_pos : 0 < B) (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B) (hsB : |s| * B ≤ 1 / 4)
    (y : OneSidedMarkovSpace T) :
    |Real.log (normalizedTransferOp T ψ lam h
        (fun z ↦ Real.exp (s * gordinDefect T ψ lam h ν f z)) y) -
      (s ^ 2 / 2) * normalizedTransferOp T ψ lam h
        (fun z ↦ gordinDefect T ψ lam h ν f z ^ 2) y| ≤ 3 * B ^ 3 * |s| ^ 3 := by
  let M := gordinDefect T ψ lam h ν f
  let rem : OneSidedMarkovSpace T → ℝ :=
    fun z ↦ Real.exp (s * M z) - (1 + s * M z + (s * M z) ^ 2 / 2)
  have hrem_bd : ∀ z, |rem z| ≤ |s| ^ 3 * B ^ 3 := fun z ↦ by
    have hz1 : |s * M z| ≤ 1 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (hM_bd z) (abs_nonneg s)]
    exact (abs_exp_sub_quadratic_le_cube hz1).trans <| by
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM_bd z) 3)
        (pow_nonneg (abs_nonneg s) 3)
  have hexp_eq : (fun z ↦ Real.exp (s * M z)) =
      fun z ↦ 1 * (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) z +
        1 * (s * M z + 1 * ((s ^ 2 / 2) * M z ^ 2 + 1 * rem z)) := funext fun z ↦ by
    dsimp only [rem]; ring
  have hL_rem : normalizedTransferOp T ψ lam h (fun z ↦ Real.exp (s * M z)) y - 1 -
      (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y =
      normalizedTransferOp T ψ lam h rem y := by
    rw [hexp_eq, normalizedTransferOp_linear_comb_clt H,
      normalizedTransferOp_one H.eigval_pos.ne' (fun z ↦ (H.eigenfunc_pos z).ne')
        H.sftTransferOp_eigenfunc y,
      normalizedTransferOp_linear_comb_clt H M
        (fun z ↦ (s ^ 2 / 2) * M z ^ 2 + 1 * rem z) s 1 y,
      H.normalizedTransferOp_gordinDefect f y,
      normalizedTransferOp_linear_comb_clt H (fun z ↦ M z ^ 2) rem (s ^ 2 / 2) 1 y]; ring
  let u : ℝ := normalizedTransferOp T ψ lam h (fun z ↦ Real.exp (s * M z)) y - 1
  have hu_diff : |u - (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y| ≤
      |s| ^ 3 * B ^ 3 := by
    dsimp only [u]; rw [hL_rem]; exact abs_normalizedTransferOp_le_clt H hrem_bd y
  have hLM2_bd : |normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y| ≤ B ^ 2 :=
    abs_normalizedTransferOp_le_clt H (fun z ↦ by
      rw [abs_pow, sq_le_sq, abs_abs, abs_of_pos hB_pos]; exact hM_bd z) y
  have hu_le : |u| ≤ s ^ 2 * B ^ 2 := by
    have htri := abs_add_le (u - (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y)
      ((s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y)
    rw [sub_add_cancel] at htri
    have hq_le : |(s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y| ≤
        s ^ 2 * B ^ 2 / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left hLM2_bd (by positivity)).trans_eq (by ring)
    have h3_le : |s| ^ 3 * B ^ 3 ≤ s ^ 2 * B ^ 2 / 2 := by
      rw [show |s| ^ 3 * B ^ 3 = (|s| * B) * (|s| ^ 2 * B ^ 2) by ring, sq_abs]
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg B)]
    linarith
  have hu_half : |u| ≤ 1 / 2 := by
    have hsq : s ^ 2 * B ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs s, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsB 2
    linarith [show (1 / 4 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
  have hlog_u := abs_log_one_add_sub_le hu_half
  rw [show 1 + u = normalizedTransferOp T ψ lam h (fun z ↦ Real.exp (s * M z)) y by
    dsimp only [u]; ring] at hlog_u
  have hu2_le : 2 * u ^ 2 ≤ 2 * B ^ 3 * |s| ^ 3 := by
    have h1 : u ^ 2 ≤ (s ^ 2 * B ^ 2) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
    have h2 : (s ^ 2 * B ^ 2) ^ 2 = (|s| * B) * (B ^ 3 * |s| ^ 3) := by rw [← sq_abs s]; ring
    linarith [h2 ▸ h1, mul_le_of_le_one_left (by positivity : 0 ≤ B ^ 3 * |s| ^ 3)
      (by linarith : |s| * B ≤ 1)]
  have htri := abs_add_le
    (Real.log (normalizedTransferOp T ψ lam h (fun z ↦ Real.exp (s * M z)) y) - u)
    (u - (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y)
  rw [sub_add_sub_cancel] at htri
  linarith [show |s| ^ 3 * B ^ 3 = B ^ 3 * |s| ^ 3 by ring]

private lemma A_abs_bd_of_M_bd {f : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B) (n : ℕ) (s : ℝ)
    (x : OneSidedMarkovSpace T) :
    |∑ k ∈ Finset.range n, Real.log (normalizedTransferOp T ψ lam h
      (fun y ↦ Real.exp (s * gordinDefect T ψ lam h ν f y)) ((oneSidedMarkovShift T)^[k + 1] x))| ≤
      (n : ℝ) * (|s| * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
    have hbd (y : OneSidedMarkovSpace T) : |s * gordinDefect T ψ lam h ν f y| ≤ |s| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM_bd y) (abs_nonneg s)
    have hlo := normalizedTransferOp_ge_const_clt H
      (fun y ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd y)).1) ((oneSidedMarkovShift T)^[k + 1] x)
    have hhi := normalizedTransferOp_le_const_clt H
      (fun y ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd y)).2) ((oneSidedMarkovShift T)^[k + 1] x)
    exact abs_le.mpr ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo,
      by simpa only [Real.log_exp] using
        Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi⟩).trans_eq (by simp)

end BranchWeightHelpers

private lemma abs_birkhoffSum_gordinDefect_le
    {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {T : ι → ι → Prop} {ψ h : OneSidedMarkovSpace T → ℝ} {lam : ℝ}
    {ν : Measure (OneSidedMarkovSpace T)} {f : OneSidedMarkovSpace T → ℝ} {B : ℝ}
    (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B) (n : ℕ) (x : OneSidedMarkovSpace T) :
    |birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n x| ≤ (n : ℝ) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ hM_bd _).trans_eq (by simp)

private lemma cgf_quartic_coeff_bound {B Bv BD ε p : ℝ} (hB_pos : 0 < B) (hBv_nn : 0 ≤ Bv)
    (hε0 : 0 < ε) (hp_pos : 0 < p) (hp_le2 : p ≤ 2) (n : ℕ) (t : ℝ) :
    (3 * B ^ 3 * p ^ 2) * (n : ℝ) * |t| ^ 3 + (BD ^ 2 * p ^ 3 / (8 * ε)) * (n : ℝ) * t ^ 4 +
        (Bv * p) * t ^ 2 ≤
      (12 * B ^ 3) * (n : ℝ) * |t| ^ 3 + (BD ^ 2 / ε) * (n : ℝ) * t ^ 4 + (2 * Bv) * t ^ 2 := by
  have hc3 : 3 * B ^ 3 * p ^ 2 ≤ 12 * B ^ 3 := by
    have : p ^ 2 ≤ 4 := by nlinarith
    nlinarith [pow_pos hB_pos 3]
  have hc4 : BD ^ 2 * p ^ 3 / (8 * ε) ≤ BD ^ 2 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε0]
    have hp3 : p ^ 3 ≤ 8 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hp3 (mul_nonneg (sq_nonneg BD) hε0.le)]
  have hc1 : Bv * p ≤ 2 * Bv := (mul_le_mul_of_nonneg_left hp_le2 hBv_nn).trans_eq (mul_comm _ _)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc3 (Nat.cast_nonneg n)) (by positivity))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg n)) (by positivity)))
    (mul_le_mul_of_nonneg_right hc1 (sq_nonneg t))

namespace IsRuelleGibbsEquilibrium

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-! ### Private Transfer-Operator & Gordin Helpers -/

private lemma measurable_normalizedTransferOp_clt {f : OneSidedMarkovSpace T → ℝ}
    (hf : Measurable f) : Measurable (normalizedTransferOp T ψ lam h f) := by
  have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  rw [show normalizedTransferOp T ψ lam h f =
      fun x ↦ lam⁻¹ * (h x)⁻¹ * sftTransferOp T ψ (fun y ↦ h y * f y) x from
    funext (normalizedTransferOp_def T ψ lam h f)]
  exact (measurable_const.mul hh_m.inv).mul
    (measurable_sftTransferOp (H.isOneSidedHolder_potential.measurable H.rho_lt_one) (hh_m.mul hf))

private lemma isOneSidedHolder_normalizedTransferOp_clt {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    IsOneSidedHolder ρ (normalizedTransferOp T ψ lam h f) := by
  obtain ⟨_, _, _, _, hgap⟩ := H.exists_oneSidedHolderNorm_normalizedTransferOp_le
  rw [show normalizedTransferOp T ψ lam h f =
      (fun x ↦ (normalizedTransferOp T ψ lam h)^[1] f x - ∫ y, f y ∂ν) +
        (fun _ ↦ ∫ y, f y ∂ν) from funext fun x ↦ by
      simp only [Pi.add_apply, Function.iterate_one, sub_add_cancel]]
  exact (hgap f hf 1).1.add (isOneSidedHolder_const H.rho_pos _)

private lemma gordin_birkhoffSum_decomp_clt {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    let v := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
    IsOneSidedHolder ρ v ∧
      ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν =
          birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n x +
            (v ((oneSidedMarkovShift T)^[n] x) - v x) := by
  intro v; let σ₁ := oneSidedMarkovShift T; let u := poissonOneSided T ψ lam h ν f
  have hpois : ∀ x, u x - v x = f x - ∫ y, f y ∂ν := H.poissonOneSided_sub_normalizedTransferOp hf
  refine ⟨by
      rw [show v = u - (f - fun _ ↦ ∫ y, f y ∂ν) from funext fun x ↦ by
        simp only [Pi.sub_apply]; linarith [hpois x]]
      exact (H.isOneSidedHolder_poissonOneSided hf).sub
        (hf.sub (isOneSidedHolder_const H.rho_pos _)),
    fun n x ↦ ?_⟩
  let f₀ : OneSidedMarkovSpace T → ℝ := fun y ↦ f y - ∫ z, f z ∂ν
  have h1 : birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν = birkhoffSum σ₁ f₀ n x := by
    simp only [f₀, birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have h2 : f₀ = gordinDefect T ψ lam h ν f + (fun y ↦ v (σ₁ y) - v y) := funext fun y ↦ by
    simp only [Pi.add_apply, f₀]; linarith [hpois y, gordinDefect_def T ψ lam h ν f y]
  rw [h1, h2, birkhoffSum_add_apply, IsDiscreteCoboundaryWith.birkhoffSum_eq (fun _ ↦ rfl) n x]

private lemma exists_cylinder_log_decomp_clt [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    let σ₁ := oneSidedMarkovShift T
    let R : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦
      (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) -
        (birkhoffSum σ₁ ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν)
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, Measurable (R n)) ∧ (∀ n x, |R n x| ≤ B) ∧
      ∀ n x,
        Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
            (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ) =
          (birkhoffSum σ₁ ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν) + R n x := by
  intro σ₁ R
  obtain ⟨C₁, C₂, hC₁_pos, hC₁_le, hbds⟩ := H.gibbs_cylinder_bounds hprim
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁_le
  let B : ℝ := max |Real.log C₁| |Real.log C₂|
  have hR_meas : ∀ n : ℕ, Measurable (R n) := fun n ↦ by
    have hpre_m : Measurable (oneSidedPrefixWord (T := T) n) := Measurable.of_eval fun j ↦ by
      simpa only [oneSidedPrefixWord_apply] using measurable_val_apply_oneSided T j.1
    have hval_m : Measurable (fun w : Fin n → ι ↦ Real.log (ν.real (oneSidedCylinder T w))) := by
      intro s _
      rw [← Set.biUnion_of_singleton
        ((fun w : Fin n → ι ↦ Real.log (ν.real (oneSidedCylinder T w))) ⁻¹' s)]
      refine MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ ?_
      rw [show ({w} : Set (Fin n → ι)) = ⋂ j : Fin n, (fun u : Fin n → ι ↦ u j) ⁻¹' {w j} by
        ext u; simp [funext_iff]]
      exact MeasurableSet.iInter fun j ↦
        (measurableSet_singleton (w j)).preimage (measurable_pi_apply j)
    have hS_m : Measurable (birkhoffSum σ₁ ψ n) := Finset.measurable_sum _ fun k _ ↦
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one).comp
        ((measurable_oneSidedMarkovShift T).iterate k)
    exact ((hval_m.comp hpre_m).add measurable_const).sub (hS_m.sub measurable_const)
  refine ⟨B, le_trans (abs_nonneg _) (le_max_left _ _), hR_meas, fun n x ↦ ?_,
    fun n x ↦ by dsimp only [R]; ring⟩
  have h := hbds n (oneSidedPrefixWord n x) x (mem_oneSidedCylinder_oneSidedPrefixWord n x)
  have hpos_rhs : 0 < lam⁻¹ ^ n * Real.exp (birkhoffSum σ₁ ψ n x) :=
    mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) n) (Real.exp_pos _)
  have hpos_cyl : 0 < ν.real (oneSidedCylinder T (oneSidedPrefixWord n x)) :=
    (mul_pos hC₁_pos hpos_rhs).trans_le h.1
  have hlog_rhs : Real.log (lam⁻¹ ^ n * Real.exp (birkhoffSum σ₁ ψ n x)) =
      birkhoffSum σ₁ ψ n x - (n : ℝ) * Real.log lam := by
    rw [Real.log_mul (pow_pos (inv_pos.mpr H.eigval_pos) n).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_inv, Real.log_exp]; ring
  have hlo : Real.log C₁ ≤ R n x := by
    have h1 := Real.log_le_log (mul_pos hC₁_pos hpos_rhs) h.1
    rw [Real.log_mul hC₁_pos.ne' hpos_rhs.ne', hlog_rhs] at h1
    dsimp only [R]; rw [H.sftTopologicalPressure_eq_log_eigval]; linarith
  have hhi : R n x ≤ Real.log C₂ := by
    have h2 := Real.log_le_log hpos_cyl h.2
    rw [Real.log_mul hC₂_pos.ne' hpos_rhs.ne', hlog_rhs] at h2
    dsimp only [R]; rw [H.sftTopologicalPressure_eq_log_eigval]; linarith
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log C₁), le_max_left |Real.log C₁| |Real.log C₂|],
    by linarith [le_abs_self (Real.log C₂), le_max_right |Real.log C₁| |Real.log C₂|]⟩

/-! ### 1. Reversed-Filtration Conditional Expectation Identity for `normalizedTransferOp` -/

/-- **Reversed-filtration conditional expectation identity**: for every bounded measurable
observable `f : OneSidedMarkovSpace T → ℝ` and every `k : ℕ`, the conditional expectation of
`f ∘ (σ_T^+)^[k]` given `comap ((σ_T^+)^[k + 1])` under `ν` equals
`(normalizedTransferOp T ψ lam h f) ∘ (σ_T^+)^[k + 1]` almost everywhere. -/
theorem condExp_comp_iterate_eq_normalizedTransferOp
    {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) (hf_bdd : ∃ Bf : ℝ, ∀ x, |f x| ≤ Bf)
    (k : ℕ) :
    ν[fun x ↦ f ((oneSidedMarkovShift T)^[k] x) |
        MeasurableSpace.comap ((oneSidedMarkovShift T)^[k + 1]) inferInstance] =ᵐ[ν]
      fun x ↦ normalizedTransferOp T ψ lam h f ((oneSidedMarkovShift T)^[k + 1] x) := by
  have := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  obtain ⟨Bf, hBf⟩ := hf_bdd
  let σ₁ := oneSidedMarkovShift T
  let g := normalizedTransferOp T ψ lam h f
  have hm : MeasurableSpace.comap (σ₁^[k + 1]) inferInstance ≤
      (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) :=
    MeasurableSpace.comap_iterate_le (measurable_oneSidedMarkovShift T) (k + 1)
  have hg_m : Measurable g := measurable_normalizedTransferOp_clt H hf
  have hfk_int : Integrable (fun x ↦ f (σ₁^[k] x)) ν :=
    integrable_of_abs_le_clt (hf.comp ((measurable_oneSidedMarkovShift T).iterate k))
      fun x ↦ hBf _
  have hgk_int : Integrable (fun x ↦ g (σ₁^[k + 1] x)) ν :=
    integrable_of_abs_le_clt (hg_m.comp ((measurable_oneSidedMarkovShift T).iterate (k + 1)))
      fun x ↦ abs_normalizedTransferOp_le_clt H hBf _
  have hgk_sm : StronglyMeasurable[MeasurableSpace.comap (σ₁^[k + 1]) inferInstance]
      (fun x ↦ g (σ₁^[k + 1] x)) :=
    stronglyMeasurable_comp_iterate_comap hg_m.stronglyMeasurable (k + 1)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfk_int
    (fun _ _ _ ↦ hgk_int.integrableOn) (fun s hs _ ↦ ?_) hgk_sm.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  let indA : OneSidedMarkovSpace T → ℝ := A.indicator (fun _ ↦ 1)
  have hindA_m : Measurable indA := measurable_const.indicator hA
  have hindA_bd : ∀ y, |indA y| ≤ (1 : ℝ) := fun y ↦ by
    by_cases hy : y ∈ A <;> simp [indA, hy]
  have hpre_m : MeasurableSet (σ₁^[k + 1] ⁻¹' A) :=
    ((measurable_oneSidedMarkovShift T).iterate (k + 1)) hA
  have hL_eq : ∫ x in σ₁^[k + 1] ⁻¹' A, g (σ₁^[k + 1] x) ∂ν = ∫ y, g y * indA y ∂ν := by
    have hfun : (σ₁^[k + 1] ⁻¹' A).indicator (fun x ↦ g (σ₁^[k + 1] x)) =
        fun x ↦ (fun y ↦ g y * indA y) (σ₁^[k + 1] x) := funext fun x ↦ by
      by_cases hx : x ∈ σ₁^[k + 1] ⁻¹' A
      · dsimp only [indA]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mp hx), mul_one]
      · dsimp only [indA]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show σ₁^[k + 1] x ∉ A from hx),
          mul_zero]
    rw [← integral_indicator hpre_m, hfun]
    have hm := integral_map (μ := ν)
      ((measurable_oneSidedMarkovShift T).iterate (k + 1)).aemeasurable
      (f := fun y ↦ g y * indA y) (hg_m.mul hindA_m).aestronglyMeasurable
    rwa [(hmp.iterate (k + 1)).map_eq, Eq.comm] at hm
  have hR_eq : ∫ x in σ₁^[k + 1] ⁻¹' A, f (σ₁^[k] x) ∂ν = ∫ y, f y * indA (σ₁ y) ∂ν := by
    have hfun : (σ₁^[k + 1] ⁻¹' A).indicator (fun x ↦ f (σ₁^[k] x)) =
        fun x ↦ (fun y ↦ f y * indA (σ₁ y)) (σ₁^[k] x) := funext fun x ↦ by
      have hiter : σ₁ (σ₁^[k] x) = σ₁^[k + 1] x := (Function.iterate_succ_apply' σ₁ k x).symm
      by_cases hx : x ∈ σ₁^[k + 1] ⁻¹' A
      · dsimp only [indA]
        rw [Set.indicator_of_mem hx, hiter, Set.indicator_of_mem (Set.mem_preimage.mp hx), mul_one]
      · dsimp only [indA]
        rw [Set.indicator_of_notMem hx, hiter,
          Set.indicator_of_notMem (show σ₁^[k + 1] x ∉ A from hx), mul_zero]
    rw [← integral_indicator hpre_m, hfun]
    have hm := integral_map (μ := ν) ((measurable_oneSidedMarkovShift T).iterate k).aemeasurable
      (f := fun y ↦ f y * indA (σ₁ y))
      (hf.mul (hindA_m.comp (measurable_oneSidedMarkovShift T))).aestronglyMeasurable
    rwa [(hmp.iterate k).map_eq, Eq.comm] at hm
  rw [hL_eq, hR_eq]
  simpa only [Function.iterate_one] using
    H.integral_normalizedTransferOp_iterate_mul hf ⟨Bf, hBf⟩ hindA_m ⟨1, hindA_bd⟩ 1

/-- **Martingale-difference property of shifted Gordin defects**: for every `ρ`-Hölder observable
`f` and every `k : ℕ`,
`ν[gordinDefect f ∘ (σ_T^+)^[k] | comap ((σ_T^+)^[k + 1])] =ᵐ[ν] 0`. -/
theorem condExp_gordinDefect_comp_iterate_eq_zero
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) (k : ℕ) :
    ν[fun x ↦ gordinDefect T ψ lam h ν f ((oneSidedMarkovShift T)^[k] x) |
        MeasurableSpace.comap ((oneSidedMarkovShift T)^[k + 1]) inferInstance] =ᵐ[ν] 0 := by
  have hM_hol := H.isOneSidedHolder_gordinDefect hf
  refine (H.condExp_comp_iterate_eq_normalizedTransferOp
    (hM_hol.measurable H.rho_lt_one)
    ⟨oneSidedSupNorm _, abs_apply_le_oneSidedSupNorm hM_hol⟩ k).trans ?_
  exact .of_forall fun x ↦ H.normalizedTransferOp_gordinDefect f _

/-- **Predictable conditional variance of shifted Gordin defects**: for every `ρ`-Hölder
observable `f` and every `k : ℕ`,
`ν[(gordinDefect f ∘ (σ_T^+)^[k])^2 | comap ((σ_T^+)^[k + 1])] =ᵐ[ν]
  (L̃ ((gordinDefect f)^2)) ∘ (σ_T^+)^[k + 1]`. -/
theorem condExp_gordinDefect_sq_comp_iterate
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) (k : ℕ) :
    ν[fun x ↦ gordinDefect T ψ lam h ν f ((oneSidedMarkovShift T)^[k] x) ^ 2 |
        MeasurableSpace.comap ((oneSidedMarkovShift T)^[k + 1]) inferInstance] =ᵐ[ν]
      fun x ↦ normalizedTransferOp T ψ lam h
        (fun y ↦ gordinDefect T ψ lam h ν f y ^ 2) ((oneSidedMarkovShift T)^[k + 1] x) := by
  have hM_hol := H.isOneSidedHolder_gordinDefect hf
  have hM2_hol : IsOneSidedHolder ρ (fun y ↦ gordinDefect T ψ lam h ν f y ^ 2) := by
    rw [show (fun y ↦ gordinDefect T ψ lam h ν f y ^ 2) =
      gordinDefect T ψ lam h ν f * gordinDefect T ψ lam h ν f from funext fun _ ↦ sq _]
    exact hM_hol.mul hM_hol
  exact H.condExp_comp_iterate_eq_normalizedTransferOp (hM2_hol.measurable H.rho_lt_one)
    ⟨oneSidedSupNorm _, abs_apply_le_oneSidedSupNorm hM2_hol⟩ k

/-! ### 2. Central Limit Theorem for Hölder Observables and Gibbs Cylinder Information -/

/-- **Central limit theorem for one-sided Hölder observables**: under a Ruelle–Gibbs equilibrium
`ν`, the normalized centered Birkhoff sums `(S_n f - n * ∫ f dν) / √n` of any `ρ`-Hölder
observable `f` converge in distribution to `gaussianReal 0 ⟨asymptoticVariance σ_T^+ f ν, _⟩`. -/
theorem tendstoInDistribution_birkhoffSum_div_sqrt
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hZ : HasLaw Z (gaussianReal 0
      ⟨asymptoticVariance (oneSidedMarkovShift T) f ν, H.asymptoticVariance_nonneg hf⟩) P') :
    let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
    TendstoInDistribution
      (fun n x ↦ (birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) /
        Real.sqrt (n : ℝ))
      atTop Z (fun _ ↦ ν) P' := by
  let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  let σ₁ := oneSidedMarkovShift T
  let M := gordinDefect T ψ lam h ν f
  let v := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
  obtain ⟨hv_hol, hbirk_eq⟩ := gordin_birkhoffSum_decomp_clt H hf
  have hM_hol : IsOneSidedHolder ρ M := H.isOneSidedHolder_gordinDefect hf
  have hM_m : Measurable M := hM_hol.measurable H.rho_lt_one
  have hv_m : Measurable v := hv_hol.measurable H.rho_lt_one
  let 𝒢 : ℕ → MeasurableSpace (OneSidedMarkovSpace T) :=
    fun r ↦ MeasurableSpace.comap (σ₁^[r]) inferInstance
  have h𝒢_anti : Antitone 𝒢 :=
    MeasurableSpace.comap_iterate_antitone (measurable_oneSidedMarkovShift T)
  have h𝒢_le : ∀ r, 𝒢 r ≤ (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) :=
    MeasurableSpace.comap_iterate_le (measurable_oneSidedMarkovShift T)
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) := fun n ↦
    { seq := fun j ↦ if j ≤ n then 𝒢 (n - j) else inferInstance
      mono' := fun i j hij ↦ by
        by_cases hj : j ≤ n
        · have hi := hij.trans hj
          simp only [hi, hj, ↓reduceIte]
          exact h𝒢_anti (by omega)
        · by_cases hi : i ≤ n
          · simp only [hi, hj, ↓reduceIte]; exact h𝒢_le _
          · simp [hi, hj]
      le' := fun j ↦ by
        by_cases hj : j ≤ n
        · simp only [hj, ↓reduceIte]; exact h𝒢_le _
        · simp [hj] }
  let ξ : ℕ → ℕ → OneSidedMarkovSpace T → ℝ :=
    fun n j x ↦ M (σ₁^[n - 1 - j] x) / Real.sqrt (n : ℝ)
  have hmda : IsMartingaleDiffArray ξ ℱ id (fun _ ↦ ν) :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      simp only [id_eq] at hj
      have hℱ1 : ℱ n (j + 1) = 𝒢 (n - 1 - j) := by
        dsimp only [ℱ]; rw [ite_eq_left (Nat.succ_le_of_lt hj)]; congr 1; omega
      have hℱ0 : ℱ n j = 𝒢 (n - 1 - j + 1) := by
        dsimp only [ℱ]; rw [ite_eq_left hj.le]; congr 1; omega
      have hsm : StronglyMeasurable[ℱ n (j + 1)] (ξ n j) := by
        rw [hℱ1]
        have hcomp : StronglyMeasurable[𝒢 (n - 1 - j)] (fun x ↦ M (σ₁^[n - 1 - j] x)) :=
          stronglyMeasurable_comp_iterate_comap hM_m.stronglyMeasurable (n - 1 - j)
        exact (continuous_id.div_const _).comp_stronglyMeasurable hcomp
      have hξ_m : Measurable (ξ n j) :=
        (hM_m.comp ((measurable_oneSidedMarkovShift T).iterate _)).div_const _
      have hξ_bd : ∀ x, |ξ n j x| ≤ oneSidedSupNorm M / Real.sqrt (n : ℝ) := fun x ↦ by
        dsimp only [ξ]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_div_of_nonneg_right (abs_apply_le_oneSidedSupNorm hM_hol _)
          (Real.sqrt_nonneg _)
      have hce : ν[ξ n j | ℱ n j] =ᵐ[ν] 0 := by
        rw [hℱ0, show ξ n j = (Real.sqrt (n : ℝ))⁻¹ • fun x ↦ M (σ₁^[n - 1 - j] x) from
          funext fun x ↦ by simp [ξ, div_eq_inv_mul]]
        filter_upwards [condExp_smul (μ := ν) (Real.sqrt (n : ℝ))⁻¹
            (fun x ↦ M (σ₁^[n - 1 - j] x)) (𝒢 (n - 1 - j + 1)),
          H.condExp_gordinDefect_comp_iterate_eq_zero hf (n - 1 - j)] with x h1 h2
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
        rw [h1, h2, mul_zero]
      exact ⟨hsm, memLp_of_abs_le_clt hξ_m hξ_bd, integrable_of_abs_le_clt hξ_m hξ_bd, hce⟩
  let q : OneSidedMarkovSpace T → ℝ :=
    fun y ↦ normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) (σ₁ y)
  have hM2_m : Measurable (fun z ↦ M z ^ 2) := hM_m.pow_const 2
  have hM2_bd : ∀ z, |M z ^ 2| ≤ oneSidedSupNorm M ^ 2 := fun z ↦ by
    rw [abs_pow, sq_le_sq, abs_abs, abs_of_nonneg (oneSidedSupNorm_nonneg M)]
    exact abs_apply_le_oneSidedSupNorm hM_hol z
  have hq_m : Measurable q :=
    (measurable_normalizedTransferOp_clt H hM2_m).comp (measurable_oneSidedMarkovShift T)
  have hq_int : Integrable q ν :=
    integrable_of_abs_le_clt hq_m fun y ↦ abs_normalizedTransferOp_le_clt H hM2_bd _
  have hq_mean : ∫ y, q y ∂ν = asymptoticVariance σ₁ f ν := by
    dsimp only [q]
    rw [← integral_map (measurable_oneSidedMarkovShift T).aemeasurable
        (measurable_normalizedTransferOp_clt H hM2_m).aestronglyMeasurable, hmp.map_eq,
      H.integral_normalizedTransferOp_eq hM2_m ⟨_, hM2_bd⟩, H.asymptoticVariance_eq_gordin_l2_sq hf]
  have hV_ae_eq (n : ℕ) :
      rowPredictableQuadVar ξ ℱ id (fun _ ↦ ν) n =ᵐ[ν] birkhoffAverage ℝ σ₁ q n := by
    have hall : ∀ j : Fin n, ∀ᵐ x ∂ν,
        (ν[fun y ↦ ξ n j.1 y ^ 2 | ℱ n j.1]) x =
          (n : ℝ)⁻¹ * q (σ₁^[n - 1 - j.1] x) := fun j ↦ by
      have hℱ0 : ℱ n j.1 = 𝒢 (n - 1 - j.1 + 1) := by
        dsimp only [ℱ]; rw [ite_eq_left j.2.le]; congr 1; omega
      have hsq_fn : (fun y ↦ ξ n j.1 y ^ 2) =
          (n : ℝ)⁻¹ • fun y ↦ M (σ₁^[n - 1 - j.1] y) ^ 2 := funext fun y ↦ by
        simp only [ξ, Pi.smul_apply, smul_eq_mul]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]
      rw [hℱ0, hsq_fn]
      filter_upwards [condExp_smul (μ := ν) (n : ℝ)⁻¹ (fun y ↦ M (σ₁^[n - 1 - j.1] y) ^ 2)
          (𝒢 (n - 1 - j.1 + 1)),
        H.condExp_gordinDefect_sq_comp_iterate hf (n - 1 - j.1)] with x h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, h2]
      dsimp only [q]
      rw [Function.iterate_succ_apply']
    filter_upwards [eventually_all.mpr hall] with x hx
    rw [rowPredictableQuadVar_def, id_eq, birkhoffAverage, smul_eq_mul, birkhoffSum]
    calc ∑ j ∈ Finset.range n, (ν[fun y ↦ ξ n j y ^ 2 | ℱ n j]) x
        = ∑ j ∈ Finset.range n, (n : ℝ)⁻¹ * q (σ₁^[n - 1 - j] x) :=
          Finset.sum_congr rfl fun j hj ↦ hx ⟨j, Finset.mem_range.mp hj⟩
      _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, q (σ₁^[n - 1 - j] x) := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, q (σ₁^[k] x) := by
          rw [Finset.sum_range_reflect (fun k ↦ q (σ₁^[k] x)) n]
  let vVar : ℝ≥0 := ⟨asymptoticVariance σ₁ f ν, H.asymptoticVariance_nonneg hf⟩
  have hV_ae : ∀ᵐ x ∂ν, Tendsto (fun n ↦ rowPredictableQuadVar ξ ℱ id (fun _ ↦ ν) n x)
      atTop (𝓝 (vVar : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hV_ae_eq,
      H.ergodic_nu.ae_tendsto_birkhoffAverage_integral hq_int] with x heq hlim
    rw [hq_mean] at hlim
    exact hlim.congr fun n ↦ (heq n).symm
  have hM_lim : Tendsto (fun n : ℕ ↦ oneSidedSupNorm M / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmart_clt := hmda.tendstoInDistribution_sum_of_ae_tendsto (v := vVar) hM_lim
    (fun n j _ ↦ .of_forall fun x ↦ by
      dsimp only [ξ]
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (abs_apply_le_oneSidedSupNorm hM_hol _) (Real.sqrt_nonneg _))
    hV_ae hZ
  have hsum_eq : (fun n x ↦ ∑ j ∈ Finset.range (id n), ξ n j x) =
      fun n x ↦ birkhoffSum σ₁ M n x / Real.sqrt (n : ℝ) := by
    ext n x
    simp only [id_eq, ξ, ← Finset.sum_div, birkhoffSum]
    rw [Finset.sum_range_reflect (fun k ↦ M (σ₁^[k] x)) n]
  rw [hsum_eq] at hmart_clt
  let W : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ v (σ₁^[n] x) - v x
  have hW_m (n : ℕ) : Measurable (fun x ↦ W n x / Real.sqrt (n : ℝ)) :=
    ((hv_m.comp ((measurable_oneSidedMarkovShift T).iterate n)).sub hv_m).div_const _
  have hW_bd (n : ℕ) (x : OneSidedMarkovSpace T) : |W n x| ≤ 2 * oneSidedSupNorm v :=
    ((abs_sub _ _).trans (add_le_add (abs_apply_le_oneSidedSupNorm hv_hol _)
      (abs_apply_le_oneSidedSupNorm hv_hol _))).trans_eq (two_mul _).symm
  have hadd := hmart_clt.add_of_tendstoInMeasure_zero
    (W := fun n x ↦ W n x / Real.sqrt (n : ℝ))
    (fun n ↦ (hW_m n).aemeasurable) (tendsto_measureReal_norm_div_sqrt_ge_zero ν hW_bd)
  have hfinal_eq : (fun n x ↦ birkhoffSum σ₁ M n x / Real.sqrt (n : ℝ) +
        W n x / Real.sqrt (n : ℝ)) =
      fun n x ↦ (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) / Real.sqrt (n : ℝ) := by
    ext n x; rw [← add_div, ← hbirk_eq n x]
  rwa [hfinal_eq] at hadd

/-- **Pointwise Gaussian CDF central limit theorem for non-degenerate Hölder observables**: when
`0 < asymptoticVariance (oneSidedMarkovShift T) f ν`, the sublevel probabilities of
`(S_n f - n * ∫ f dν) / √n` converge pointwise to the centered Gaussian CDF integral with variance
`asymptoticVariance (oneSidedMarkovShift T) f ν`. -/
theorem tendsto_measureReal_birkhoffSum_div_sqrt_le
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ν.real {x | (birkhoffSum (oneSidedMarkovShift T) f n x -
        (n : ℝ) * ∫ y, f y ∂ν) / Real.sqrt (n : ℝ) ≤ t})
      atTop (𝓝 ((Real.sqrt (2 * Real.pi * asymptoticVariance (oneSidedMarkovShift T) f ν))⁻¹ *
        ∫ x in Set.Iic t,
          Real.exp (-(x ^ 2) / (2 * asymptoticVariance (oneSidedMarkovShift T) f ν)))) := by
  let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
  let _ : IsProbabilityMeasure (gaussianReal 0
      ⟨asymptoticVariance (oneSidedMarkovShift T) f ν, H.asymptoticVariance_nonneg hf⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  exact tendsto_measureReal_le_gaussian_integral hvar (fun n ↦ (((Finset.measurable_sum _ fun k _ ↦
    (hf.measurable H.rho_lt_one).comp ((measurable_oneSidedMarkovShift T).iterate k)).sub
    measurable_const).div_const _).aemeasurable) (H.tendstoInDistribution_birkhoffSum_div_sqrt hf
      (Z := id) (P' := gaussianReal 0 ⟨asymptoticVariance (oneSidedMarkovShift T) f ν,
        H.asymptoticVariance_nonneg hf⟩) HasLaw.id) t

/-- **Central limit theorem for Gibbs cylinder information**: under primitivity of the transition
matrix, `(Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) + h_ν * n) / √n` with
`h_ν = sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν` converges in distribution to
`gaussianReal 0 ⟨asymptoticVariance (oneSidedMarkovShift T) ψ ν, _⟩`. -/
theorem tendstoInDistribution_log_cylinder_add_entropy_div_sqrt [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ⟨asymptoticVariance (oneSidedMarkovShift T) ψ ν,
        H.asymptoticVariance_nonneg H.isOneSidedHolder_potential⟩) P') :
    let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
    TendstoInDistribution
      (fun n x ↦ (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop Z (fun _ ↦ ν) P' := by
  let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
  obtain ⟨B, _, hR_m, hR_bd, hdecomp⟩ := exists_cylinder_log_decomp_clt H hprim
  let R : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦
    (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) -
      (birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν)
  have hbase := H.tendstoInDistribution_birkhoffSum_div_sqrt H.isOneSidedHolder_potential hZ
  have hadd := hbase.add_of_tendstoInMeasure_zero
    (W := fun n x ↦ R n x / Real.sqrt (n : ℝ))
    (fun n ↦ ((hR_m n).div_const _).aemeasurable)
    (tendsto_measureReal_norm_div_sqrt_ge_zero ν hR_bd)
  have heq : (fun n x ↦
        (birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν) / Real.sqrt (n : ℝ) +
          R n x / Real.sqrt (n : ℝ)) =
      fun n x ↦ (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) / Real.sqrt (n : ℝ) := by
    ext n x; rw [← add_div, ← hdecomp n x]
  rwa [heq] at hadd

/-- **Pointwise Gaussian CDF central limit theorem for Gibbs cylinder information**: under
primitivity and strictly positive variance `0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν`,
the sublevel probabilities of `(Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
h_ν * n) / √n` converge pointwise to the centered Gaussian CDF integral with variance
`asymptoticVariance (oneSidedMarkovShift T) ψ ν`. -/
theorem tendsto_measureReal_log_cylinder_add_entropy_div_sqrt_le [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ν.real {x |
        (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) / Real.sqrt (n : ℝ) ≤ t})
      atTop (𝓝 ((Real.sqrt (2 * Real.pi * asymptoticVariance (oneSidedMarkovShift T) ψ ν))⁻¹ *
        ∫ x in Set.Iic t,
          Real.exp (-(x ^ 2) / (2 * asymptoticVariance (oneSidedMarkovShift T) ψ ν)))) := by
  let _ : IsProbabilityMeasure ν := H.isProbabilityMeasure_nu
  let _ : IsProbabilityMeasure (gaussianReal 0
      ⟨asymptoticVariance (oneSidedMarkovShift T) ψ ν,
        H.asymptoticVariance_nonneg H.isOneSidedHolder_potential⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  obtain ⟨_, _, hR_m, _, hdecomp⟩ := exists_cylinder_log_decomp_clt H hprim
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x ↦
      (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) / Real.sqrt (n : ℝ)) ν := fun n ↦ by
    have hS_m : Measurable (fun x ↦
        birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν) :=
      (Finset.measurable_sum _ fun k _ ↦
        (H.isOneSidedHolder_potential.measurable H.rho_lt_one).comp
          ((measurable_oneSidedMarkovShift T).iterate k)).sub measurable_const
    rw [show (fun x ↦ (Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) / Real.sqrt (n : ℝ)) =
        fun x ↦ ((birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν) +
          ((Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
            (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) -
          (birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν))) /
          Real.sqrt (n : ℝ) from funext fun x ↦ by rw [← hdecomp n x]]
    exact ((hS_m.add (hR_m n)).div_const _).aemeasurable
  exact tendsto_measureReal_le_gaussian_integral hvar hmeas
    (H.tendstoInDistribution_log_cylinder_add_entropy_div_sqrt hprim (Z := id)
      (P' := gaussianReal 0
        ⟨asymptoticVariance (oneSidedMarkovShift T) ψ ν,
          H.asymptoticVariance_nonneg H.isOneSidedHolder_potential⟩)
      HasLaw.id) t

/-! ### 3. Exponential Martingale Identity, Quartic-Error CGF Bounds, and Moderate Deviations -/

/-- **Exact exponential martingale identity for Gordin defects**: for every `ρ`-Hölder observable
`f`, `t : ℝ`, and `n : ℕ`, letting `M := gordinDefect T ψ lam h ν f`,
`∫ x, exp (t * S_n M x - ∑_{k < n} log (L̃ (exp (t * M)) (σ^{k+1} x))) ∂ν = 1`. -/
theorem integral_exp_gordinDefect_sub_log_normalizedTransferOp_eq_one
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) (t : ℝ) (n : ℕ) :
    ∫ x, Real.exp (t * birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n x -
        ∑ k ∈ Finset.range n,
          Real.log (normalizedTransferOp T ψ lam h
            (fun y ↦ Real.exp (t * gordinDefect T ψ lam h ν f y))
            ((oneSidedMarkovShift T)^[k + 1] x))) ∂ν = 1 := by
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T
  let M := gordinDefect T ψ lam h ν f
  let φ : OneSidedMarkovSpace T → ℝ := fun y ↦ Real.exp (t * M y)
  let Lφ : OneSidedMarkovSpace T → ℝ := normalizedTransferOp T ψ lam h φ
  have hM_hol := H.isOneSidedHolder_gordinDefect hf
  have hM_m := hM_hol.measurable H.rho_lt_one
  let B := oneSidedSupNorm M
  have hφ_m : Measurable φ := (measurable_const.mul hM_m).exp
  have hLφ_m : Measurable Lφ := measurable_normalizedTransferOp_clt H hφ_m
  have hφ_lo : ∀ y, Real.exp (-(|t| * B)) ≤ φ y := fun y ↦ by
    refine Real.exp_le_exp.mpr ?_
    have habs : |t * M y| ≤ |t| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_oneSidedSupNorm hM_hol y)
        (abs_nonneg t)
    exact (abs_le.mp habs).1
  have hφ_hi : ∀ y, φ y ≤ Real.exp (|t| * B) := fun y ↦ by
    refine Real.exp_le_exp.mpr ?_
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_oneSidedSupNorm hM_hol y)
        (abs_nonneg t))
  have hφ_bd : ∀ y, |φ y| ≤ Real.exp (|t| * B) := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact hφ_hi y
  have hLφ_lo : ∀ x, Real.exp (-(|t| * B)) ≤ Lφ x :=
    fun x ↦ normalizedTransferOp_ge_const_clt H hφ_lo x
  have hLφ_hi : ∀ x, Lφ x ≤ Real.exp (|t| * B) :=
    fun x ↦ normalizedTransferOp_le_const_clt H hφ_hi x
  have hLφ_pos : ∀ x, 0 < Lφ x := fun x ↦ (Real.exp_pos _).trans_le (hLφ_lo x)
  have hlog_bd : ∀ x, |Real.log (Lφ x)| ≤ |t| * B := fun x ↦ abs_le.mpr
    ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hLφ_lo x),
     by simpa only [Real.log_exp] using Real.log_le_log (hLφ_pos x) (hLφ_hi x)⟩
  let F : ℕ → OneSidedMarkovSpace T → ℝ := fun r x ↦
    Real.exp (t * birkhoffSum σ₁ M r x -
      ∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] x)))
  have hF_m (r : ℕ) : Measurable (F r) := by
    have hS_m : Measurable (birkhoffSum σ₁ M r) :=
      Finset.measurable_sum _ fun k _ ↦ hM_m.comp ((measurable_oneSidedMarkovShift T).iterate k)
    have hA_m : Measurable (fun x ↦ ∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] x))) :=
      Finset.measurable_sum _ fun k _ ↦
        hLφ_m.log.comp ((measurable_oneSidedMarkovShift T).iterate (k + 1))
    exact ((measurable_const.mul hS_m).sub hA_m).exp
  have hF_bd (r : ℕ) (x : OneSidedMarkovSpace T) :
      |F r x| ≤ Real.exp ((2 * (r : ℝ)) * (|t| * B)) := by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hS : |t * birkhoffSum σ₁ M r x| ≤ (r : ℝ) * (|t| * B) := by
      rw [abs_mul, birkhoffSum]
      calc |t| * |∑ k ∈ Finset.range r, M (σ₁^[k] x)|
          ≤ |t| * ∑ k ∈ Finset.range r, |M (σ₁^[k] x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t)
        _ ≤ |t| * ∑ _k ∈ Finset.range r, B :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ abs_apply_le_oneSidedSupNorm hM_hol _) (abs_nonneg t)
        _ = (r : ℝ) * (|t| * B) := by simp [Finset.sum_const]; ring
    have hA : |∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] x))| ≤ (r : ℝ) * (|t| * B) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ hlog_bd _).trans_eq (by simp)
    linarith [(abs_le.mp hS).2, (abs_le.mp hA).1]
  induction n with
  | zero => simp
  | succ r ih =>
    let g : OneSidedMarkovSpace T → ℝ := fun y ↦ (Lφ y)⁻¹ * F r y
    have hg_m : Measurable g := hLφ_m.inv.mul (hF_m r)
    have hg_bd : ∀ y, |g y| ≤ Real.exp (|t| * B) * Real.exp ((2 * (r : ℝ)) * (|t| * B)) :=
      fun y ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hLφ_pos y))]
        have hinv : (Lφ y)⁻¹ ≤ Real.exp (|t| * B) :=
          (inv_anti₀ (Real.exp_pos _) (hLφ_lo y)).trans_eq (by rw [← Real.exp_neg, neg_neg])
        exact mul_le_mul hinv (hF_bd r y) (abs_nonneg _) (Real.exp_pos _).le
    have hsplit : F (r + 1) = fun x ↦ φ x * g (σ₁ x) := funext fun x ↦ by
      dsimp only [F, φ, g]
      rw [birkhoffSum_succ_apply', mul_add, Finset.sum_range_succ', Function.iterate_one]
      have hiter : (∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1 + 1] x))) =
          ∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] (σ₁ x))) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Function.iterate_succ_apply]
      rw [hiter, show t * M x + t * birkhoffSum σ₁ M r (σ₁ x) -
            ((∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] (σ₁ x)))) + Real.log (Lφ (σ₁ x))) =
          t * M x + (-Real.log (Lφ (σ₁ x)) + (t * birkhoffSum σ₁ M r (σ₁ x) -
            ∑ k ∈ Finset.range r, Real.log (Lφ (σ₁^[k + 1] (σ₁ x))))) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (hLφ_pos (σ₁ x))]
    change ∫ x, F (r + 1) x ∂ν = 1
    rw [hsplit]
    have hadj := H.integral_normalizedTransferOp_iterate_mul hφ_m ⟨_, hφ_bd⟩ hg_m ⟨_, hg_bd⟩ 1
    simp only [Function.iterate_one] at hadj
    rw [← hadj]
    have hcancel : (fun x ↦ Lφ x * g x) = F r := funext fun x ↦ by
      dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ (hLφ_pos x).ne', one_mul]
    rw [hcancel]
    exact ih

private lemma cgf_gordinDefect_upper_of_A_bound {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) {B Bv BD ε : ℝ} (hB_pos : 0 < B) (hBv_nn : 0 ≤ Bv)
    (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : ℕ → ℝ → OneSidedMarkovSpace T → ℝ} (hA_m : ∀ n s, Measurable (A n s))
    (hA_abs_bd : ∀ n s x, |A n s x| ≤ (n : ℝ) * (|s| * B))
    (hbound_exp_A : ∀ (n : ℕ) (s c : ℝ), |s| * B ≤ 1 / 4 →
      ∫ x, Real.exp (c * A n s x) ∂ν ≤ Real.exp (c * ((n : ℝ) *
        asymptoticVariance (oneSidedMarkovShift T) f ν * s ^ 2 / 2) +
        |c| * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2))
    (hA_eq_log : ∀ n s x, A n s x = ∑ k ∈ Finset.range n, Real.log (normalizedTransferOp T ψ lam h
      (fun y ↦ Real.exp (s * gordinDefect T ψ lam h ν f y)) ((oneSidedMarkovShift T)^[k + 1] x)))
    {n : ℕ} {t : ℝ} (ht : |t| ≤ 1 / (8 * B))
    (hmgf_pos : 0 < mgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t) :
    cgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t ≤
      (1 + ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 +
        ((12 * B ^ 3) * (n : ℝ) * |t| ^ 3 + (BD ^ 2 / ε) * (n : ℝ) * t ^ 4 + (2 * Bv) * t ^ 2) := by
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let M := gordinDefect T ψ lam h ν f
  let σSq := asymptoticVariance σ₁ f ν
  have hS_m : Measurable (birkhoffSum σ₁ M n) := Finset.measurable_sum _ fun k _ ↦
    ((H.isOneSidedHolder_gordinDefect hf).measurable H.rho_lt_one).comp
      ((measurable_oneSidedMarkovShift T).iterate k)
  let p : ℝ := 1 + ε; let q : ℝ := (1 + ε) / ε
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [p]; linarith, by dsimp only [p, q]; field_simp [hε0.ne', hp_pos.ne']⟩
  let s : ℝ := p * t
  have hsB : |s| * B ≤ 1 / 4 := by
    dsimp only [s, p]; rw [abs_mul, abs_of_pos hp_pos]
    have h1 := mul_le_mul (by linarith : 1 + ε ≤ 2) ht (abs_nonneg t) (by norm_num)
    have h2 : 2 * (1 / (8 * B)) * B = 1 / 4 := by field_simp [hB_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right h1 hB_pos.le]
  let F₁ : OneSidedMarkovSpace T → ℝ :=
    fun x ↦ Real.exp ((1 / p) * (s * birkhoffSum σ₁ M n x - A n s x))
  let F₂ : OneSidedMarkovSpace T → ℝ := fun x ↦ Real.exp ((1 / p) * A n s x)
  have hF₁_mem : MemLp F₁ (ENNReal.ofReal p) ν :=
    memLp_of_abs_le_clt ((measurable_const.mul ((measurable_const.mul hS_m).sub (hA_m n s))).exp)
      (B := Real.exp ((1 / p) * (|s| * ((n : ℝ) * B) + (n : ℝ) * (|s| * B)))) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h1 : s * birkhoffSum σ₁ M n x ≤ |s| * ((n : ℝ) * B) := (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_birkhoffSum_gordinDefect_le hM_bd n x) (abs_nonneg s)
        linarith [(abs_le.mp (hA_abs_bd n s x)).1]
  have hF₂_mem : MemLp F₂ (ENNReal.ofReal q) ν :=
    memLp_of_abs_le_clt ((measurable_const.mul (hA_m n s)).exp)
      (B := Real.exp ((1 / p) * ((n : ℝ) * (|s| * B)))) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / p)]
          exact mul_le_mul_of_nonneg_left (hA_abs_bd n s x) (by positivity))
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    hF₁_mem hF₂_mem
  have hF₁_int : ∫ x, F₁ x ^ p ∂ν = 1 := by
    rw [show (fun x ↦ F₁ x ^ p) = fun x ↦ Real.exp (s * birkhoffSum σ₁ M n x - A n s x) from
      funext fun x ↦ by dsimp only [F₁]; rw [← Real.exp_mul]; congr 1; field_simp [hp_pos.ne']]
    simp_rw [hA_eq_log n s]
    exact H.integral_exp_gordinDefect_sub_log_normalizedTransferOp_eq_one hf s n
  rw [show (fun x ↦ F₁ x * F₂ x) = fun x ↦ Real.exp (t * birkhoffSum σ₁ M n x) from funext fun x ↦
      by dsimp only [F₁, F₂, s]; rw [← Real.exp_add]; congr 1; field_simp [hp_pos.ne']; ring,
    hF₁_int, Real.one_rpow, one_mul, show (fun x ↦ F₂ x ^ q) = fun x ↦ Real.exp ((q / p) * A n s x)
      from funext fun x ↦ by dsimp only [F₂]; rw [← Real.exp_mul]; congr 1; ring] at hhold
  have hA_up := hbound_exp_A n s (q / p) hsB; rw [abs_of_pos (div_pos hq_pos hp_pos)] at hA_up
  have hlog := (Real.log_le_log hmgf_pos (hhold.trans <| (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hA_up (by positivity)).trans_eq
    (Real.exp_mul _ _).symm)).trans_eq (Real.log_exp _)
  refine (show cgf (birkhoffSum σ₁ M n) ν t ≤ _ from hlog).trans ?_
  have hs_abs : |s| = p * |t| := by dsimp only [s]; rw [abs_mul, abs_of_pos hp_pos]
  rw [show ((q / p) * ((n : ℝ) * σSq * s ^ 2 / 2) +
        (q / p) * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * ((q / p) * s ^ 2 / 2) ^ 2 / 2) * (1 / q) =
      (1 + ε) * (n : ℝ) * σSq * t ^ 2 / 2 + ((3 * B ^ 3 * p ^ 2) * (n : ℝ) * |t| ^ 3 +
        (BD ^ 2 * p ^ 3 / (8 * ε)) * (n : ℝ) * t ^ 4 + (Bv * p) * t ^ 2) by
    rw [hs_abs]; dsimp only [s, q, p]; field_simp [hε0.ne', hp_pos.ne']; ring]
  exact add_le_add le_rfl
    (cgf_quartic_coeff_bound (BD := BD) hB_pos hBv_nn hε0 hp_pos (by dsimp only [p]; linarith) n t)

private lemma cgf_gordinDefect_lower_of_A_bound {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) {B Bv BD ε : ℝ} (hB_pos : 0 < B) (hBv_nn : 0 ≤ Bv)
    (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : ℕ → ℝ → OneSidedMarkovSpace T → ℝ} (hA_m : ∀ n s, Measurable (A n s))
    (hA_abs_bd : ∀ n s x, |A n s x| ≤ (n : ℝ) * (|s| * B))
    (hbound_exp_A : ∀ (n : ℕ) (s c : ℝ), |s| * B ≤ 1 / 4 →
      ∫ x, Real.exp (c * A n s x) ∂ν ≤ Real.exp (c * ((n : ℝ) *
        asymptoticVariance (oneSidedMarkovShift T) f ν * s ^ 2 / 2) +
        |c| * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2))
    (hA_eq_log : ∀ n s x, A n s x = ∑ k ∈ Finset.range n, Real.log (normalizedTransferOp T ψ lam h
      (fun y ↦ Real.exp (s * gordinDefect T ψ lam h ν f y)) ((oneSidedMarkovShift T)^[k + 1] x)))
    {n : ℕ} {t : ℝ} (ht : |t| ≤ 1 / (8 * B))
    (hmgf_pos : 0 < mgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t) :
    (1 - ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 -
        ((12 * B ^ 3) * (n : ℝ) * |t| ^ 3 + (BD ^ 2 / ε) * (n : ℝ) * t ^ 4 + (2 * Bv) * t ^ 2) ≤
      cgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t := by
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let M := gordinDefect T ψ lam h ν f
  let σSq := asymptoticVariance σ₁ f ν
  have hS_m : Measurable (birkhoffSum σ₁ M n) := Finset.measurable_sum _ fun k _ ↦
    ((H.isOneSidedHolder_gordinDefect hf).measurable H.rho_lt_one).comp
      ((measurable_oneSidedMarkovShift T).iterate k)
  let r : ℝ := 1 - ε; let p' : ℝ := r⁻¹; let q' : ℝ := ε⁻¹
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hq'_pos : 0 < q' := inv_pos.mpr hε0
  have hp'q' : p'.HolderConjugate q' := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [p', r]; exact (one_lt_inv₀ hr_pos).mpr (by linarith),
     by dsimp only [p', q', r]; simp⟩
  let s : ℝ := r * t
  have hsB : |s| * B ≤ 1 / 4 := by
    dsimp only [s, r]; rw [abs_mul, abs_of_pos hr_pos]
    have h1 := mul_le_mul (by linarith : 1 - ε ≤ 1) ht (abs_nonneg t) zero_le_one
    have h2 : 1 * (1 / (8 * B)) * B = 1 / 8 := by field_simp [hB_pos.ne']
    linarith [mul_le_mul_of_nonneg_right h1 hB_pos.le]
  let G₁ : OneSidedMarkovSpace T → ℝ := fun x ↦ Real.exp (s * birkhoffSum σ₁ M n x)
  let G₂ : OneSidedMarkovSpace T → ℝ := fun x ↦ Real.exp (-A n s x)
  have hG₁_mem : MemLp G₁ (ENNReal.ofReal p') ν :=
    memLp_of_abs_le_clt ((measurable_const.mul hS_m).exp)
      (B := Real.exp (|s| * ((n : ℝ) * B))) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_birkhoffSum_gordinDefect_le hM_bd n x) (abs_nonneg s))
  have hG₂_mem : MemLp G₂ (ENNReal.ofReal q') ν :=
    memLp_of_abs_le_clt ((hA_m n s).neg.exp)
      (B := Real.exp ((n : ℝ) * (|s| * B))) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by rw [abs_neg]; exact hA_abs_bd n s x)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hp'q'
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    hG₁_mem hG₂_mem
  have hG₁₂_int : ∫ x, G₁ x * G₂ x ∂ν = 1 := by
    rw [show (fun x ↦ G₁ x * G₂ x) = fun x ↦ Real.exp (s * birkhoffSum σ₁ M n x - A n s x) from
      funext fun x ↦ by dsimp only [G₁, G₂]; rw [← Real.exp_add, sub_eq_add_neg]]
    simp_rw [hA_eq_log n s]
    exact H.integral_exp_gordinDefect_sub_log_normalizedTransferOp_eq_one hf s n
  rw [hG₁₂_int, show (fun x ↦ G₁ x ^ p') = fun x ↦ Real.exp (t * birkhoffSum σ₁ M n x) from
      funext fun x ↦ by
        dsimp only [G₁, s, p']; rw [← Real.exp_mul]; congr 1; field_simp [hr_pos.ne'],
    show (fun x ↦ G₂ x ^ q') = fun x ↦ Real.exp ((-q') * A n s x) from funext fun x ↦ by
      dsimp only [G₂]; rw [← Real.exp_mul]; congr 1; ring] at hhold
  have hA_lo := hbound_exp_A n s (-q') hsB; rw [abs_neg, abs_of_pos hq'_pos] at hA_lo
  have h1_le : (1 : ℝ) ≤ mgf (birkhoffSum σ₁ M n) ν t ^ (1 / p') *
      Real.exp (((-q') * ((n : ℝ) * σSq * s ^ 2 / 2) +
        q' * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * ((-q') * s ^ 2 / 2) ^ 2 / 2) * (1 / q')) :=
    hhold.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hA_lo (by positivity)).trans_eq
      (Real.exp_mul _ _).symm) (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _))
  have hlog := Real.log_le_log zero_lt_one h1_le
  rw [Real.log_one, Real.log_mul (Real.rpow_pos_of_pos hmgf_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hmgf_pos, Real.log_exp,
    show (1 : ℝ) / p' = r by dsimp only [p']; rw [one_div, inv_inv],
    show ((-q') * ((n : ℝ) * σSq * s ^ 2 / 2) + q' * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * ((-q') * s ^ 2 / 2) ^ 2 / 2) * (1 / q') =
      -((n : ℝ) * σSq * s ^ 2 / 2) + 3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2 +
        (n : ℝ) * BD ^ 2 * q' * s ^ 4 / 8 by dsimp only [q']; field_simp [hε0.ne']; ring] at hlog
  have hdiv : ((n : ℝ) * σSq * s ^ 2 / 2 - (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2 +
        (n : ℝ) * BD ^ 2 * q' * s ^ 4 / 8)) / r ≤ cgf (birkhoffSum σ₁ M n) ν t :=
    (div_le_iff₀ hr_pos).mpr (by change 0 ≤ r * cgf (birkhoffSum σ₁ M n) ν t + _ at hlog; linarith)
  refine le_trans ?_ hdiv
  have hs_abs : |s| = r * |t| := by dsimp only [s]; rw [abs_mul, abs_of_pos hr_pos]
  rw [show ((n : ℝ) * σSq * s ^ 2 / 2 -
        (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2 + (n : ℝ) * BD ^ 2 * q' * s ^ 4 / 8)) / r =
      (1 - ε) * (n : ℝ) * σSq * t ^ 2 / 2 - ((3 * B ^ 3 * r ^ 2) * (n : ℝ) * |t| ^ 3 +
        (BD ^ 2 * r ^ 3 / (8 * ε)) * (n : ℝ) * t ^ 4 + (Bv * r) * t ^ 2) by
    rw [hs_abs]; dsimp only [s, q', r]; field_simp [hr_pos.ne', hε0.ne']; ring]
  exact sub_le_sub le_rfl
    (cgf_quartic_coeff_bound (BD := BD) hB_pos hBv_nn hε0 hr_pos (by dsimp only [r]; linarith) n t)

private lemma exp_A_cgf_bound {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    {B Bv BD : ℝ} (hB_pos : 0 < B) (hM_bd : ∀ x, |gordinDefect T ψ lam h ν f x| ≤ B)
    (hBv : Bv = oneSidedSupNorm (normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν
      (fun y ↦ normalizedTransferOp T ψ lam h (fun z ↦ gordinDefect T ψ lam h ν f z ^ 2) y -
        asymptoticVariance (oneSidedMarkovShift T) f ν))))
    (hBD : BD = oneSidedSupNorm (gordinDefect T ψ lam h ν
      (fun y ↦ normalizedTransferOp T ψ lam h (fun z ↦ gordinDefect T ψ lam h ν f z ^ 2) y -
        asymptoticVariance (oneSidedMarkovShift T) f ν)))
    (n : ℕ) (s c : ℝ) (hsB : |s| * B ≤ 1 / 4) :
    let A : ℕ → ℝ → OneSidedMarkovSpace T → ℝ := fun n s x ↦ ∑ k ∈ Finset.range n,
      Real.log (normalizedTransferOp T ψ lam h
        (fun y ↦ Real.exp (s * gordinDefect T ψ lam h ν f y)) ((oneSidedMarkovShift T)^[k + 1] x))
    ∫ x, Real.exp (c * A n s x) ∂ν ≤ Real.exp
      (c * ((n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * s ^ 2 / 2) +
        |c| * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) +
        (n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2) := by
  intro A
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let M := gordinDefect T ψ lam h ν f
  let σSq := asymptoticVariance σ₁ f ν
  have hM_hol := H.isOneSidedHolder_gordinDefect hf; have hM_m := hM_hol.measurable H.rho_lt_one
  have hM2_hol : IsOneSidedHolder ρ (fun y ↦ M y ^ 2) :=
    (show (fun y ↦ M y ^ 2) = M * M from funext fun _ ↦ sq _) ▸ hM_hol.mul hM_hol
  let g : OneSidedMarkovSpace T → ℝ :=
    fun y ↦ normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y - σSq
  have hg_hol : IsOneSidedHolder ρ g :=
    (isOneSidedHolder_normalizedTransferOp_clt H hM2_hol).sub (isOneSidedHolder_const H.rho_pos _)
  have hg_zero : ∫ y, g y ∂ν = 0 := by
    dsimp only [g]
    rw [integral_sub
        ((isOneSidedHolder_normalizedTransferOp_clt H hM2_hol).integrable H.rho_lt_one ν)
        (integrable_const _), H.integral_normalizedTransferOp_eq (hM2_hol.measurable H.rho_lt_one)
        ⟨oneSidedSupNorm _, abs_apply_le_oneSidedSupNorm hM2_hol⟩,
      ← H.asymptoticVariance_eq_gordin_l2_sq hf, integral_const, probReal_univ, one_smul, sub_self]
  let vg := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν g)
  let Dg := gordinDefect T ψ lam h ν g
  obtain ⟨hvg_hol, hg_birk⟩ := gordin_birkhoffSum_decomp_clt H hg_hol
  have hDg_hol : IsOneSidedHolder ρ Dg := H.isOneSidedHolder_gordinDefect hg_hol
  have hDg_m : Measurable Dg := hDg_hol.measurable H.rho_lt_one
  have hBD_nn : 0 ≤ BD := hBD ▸ oneSidedSupNorm_nonneg Dg
  let W : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, Dg (σ₁^[k + 1] x)
  have hW_m : Measurable (W n) := Finset.measurable_sum _
    fun k _ ↦ hDg_m.comp ((measurable_oneSidedMarkovShift T).iterate (k + 1))
  have hW_bd (x : OneSidedMarkovSpace T) : |W n x| ≤ (n : ℝ) * BD :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦
      (abs_apply_le_oneSidedSupNorm hDg_hol _).trans_eq hBD.symm).trans_eq (by simp)
  have hA_m : Measurable (A n s) := Finset.measurable_sum _ fun _ _ ↦
    (measurable_normalizedTransferOp_clt H ((measurable_const.mul hM_m).exp)).log.comp
      ((measurable_oneSidedMarkovShift T).iterate _)
  have hint_W := integrable_exp_mul_of_abs_le_clt (μ := ν) hW_m (c := c * s ^ 2 / 2) hW_bd
  have hW_exp_le : ∫ x, Real.exp ((c * s ^ 2 / 2) * W n x) ∂ν ≤
      Real.exp ((n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2) := by
    have hcgf_W := ProbabilityTheory.cgf_sum_range_le_of_antitone_bounded (μ := ν)
      (𝒢 := fun k ↦ MeasurableSpace.comap (σ₁^[k + 1]) inferInstance)
      (fun _ _ hij ↦ MeasurableSpace.comap_iterate_antitone (measurable_oneSidedMarkovShift T)
        (Nat.succ_le_succ hij))
      (fun k ↦ MeasurableSpace.comap_iterate_le (measurable_oneSidedMarkovShift T) (k + 1))
      (Y := fun k x ↦ Dg (σ₁^[k + 1] x)) (b := fun _ ↦ ⟨BD, hBD_nn⟩) n
      (fun k _ ↦ stronglyMeasurable_comp_iterate_comap hDg_m.stronglyMeasurable (k + 1))
      (fun k _ ↦ .of_forall fun x ↦ (abs_apply_le_oneSidedSupNorm hDg_hol _).trans_eq hBD.symm)
      (fun k _ ↦ H.condExp_gordinDefect_comp_iterate_eq_zero hg_hol (k + 1)) (c * s ^ 2 / 2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcgf_W
    change mgf (W n) ν (c * s ^ 2 / 2) ≤ _
    rw [← exp_cgf hint_W]; exact Real.exp_le_exp.mpr hcgf_W
  have hA_pt_err (x : OneSidedMarkovSpace T) :
      |A n s x - ((n : ℝ) * σSq * s ^ 2 / 2 + (s ^ 2 / 2) * W n x)| ≤
        3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2 := by
    have hg_sum : ∑ k ∈ Finset.range n, g (σ₁^[k + 1] x) =
        W n x + (vg (σ₁^[n + 1] x) - vg (σ₁ x)) := by
      have h1 := hg_birk n (σ₁ x); rw [hg_zero, mul_zero, sub_zero] at h1
      simp only [birkhoffSum] at h1
      simp_rw [show ∀ k, (oneSidedMarkovShift T)^[k] (σ₁ x) = σ₁^[k + 1] x from
        fun k ↦ (Function.iterate_succ_apply σ₁ k x).symm] at h1; exact h1
    have hsplit_A : A n s x - ((n : ℝ) * σSq * s ^ 2 / 2 + (s ^ 2 / 2) * W n x) =
        (∑ k ∈ Finset.range n,
          (Real.log (normalizedTransferOp T ψ lam h (fun z ↦ Real.exp (s * M z))
            (σ₁^[k + 1] x)) -
            (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) (σ₁^[k + 1] x))) +
        (s ^ 2 / 2) * (vg (σ₁^[n + 1] x) - vg (σ₁ x)) := by
      have hsum_g : ∑ k ∈ Finset.range n, ((s ^ 2 / 2) * normalizedTransferOp T ψ lam h
            (fun z ↦ M z ^ 2) (σ₁^[k + 1] x)) =
          (n : ℝ) * σSq * s ^ 2 / 2 + (s ^ 2 / 2) * ∑ k ∈ Finset.range n, g (σ₁^[k + 1] x) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ ↦ show (s ^ 2 / 2) * g (σ₁^[k + 1] x) =
          (s ^ 2 / 2) * normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) (σ₁^[k + 1] x) -
            (s ^ 2 / 2) * σSq by dsimp only [g]; ring), Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [Finset.sum_sub_distrib, hsum_g, hg_sum]; dsimp only [A]; ring
    rw [hsplit_A]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦
        abs_log_normalizedTransferOp_exp_gordinDefect_le H hB_pos hM_bd hsB _).trans_eq
        (by simp; ring)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
      have hvg_bd : |vg (σ₁^[n + 1] x) - vg (σ₁ x)| ≤ 2 * Bv :=
        ((abs_sub _ _).trans (add_le_add ((abs_apply_le_oneSidedSupNorm hvg_hol _).trans_eq
            hBv.symm)
          ((abs_apply_le_oneSidedSupNorm hvg_hol _).trans_eq hBv.symm))).trans_eq (two_mul _).symm
      exact (mul_le_mul_of_nonneg_left hvg_bd (by positivity)).trans_eq (by ring)
  let c₀ := c * ((n : ℝ) * σSq * s ^ 2 / 2) + |c| * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2)
  calc ∫ x, Real.exp (c * A n s x) ∂ν
      ≤ ∫ x, Real.exp c₀ * Real.exp ((c * s ^ 2 / 2) * W n x) ∂ν :=
        integral_mono (integrable_exp_mul_of_abs_le_clt (μ := ν) hA_m (c := c)
            (A_abs_bd_of_M_bd H hM_bd n s)) (hint_W.const_mul _) fun x ↦ by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 : c * (A n s x - ((n : ℝ) * σSq * s ^ 2 / 2 + (s ^ 2 / 2) * W n x)) ≤
              |c| * (3 * B ^ 3 * (n : ℝ) * |s| ^ 3 + Bv * s ^ 2) := (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA_pt_err x) (abs_nonneg c)
          dsimp only [c₀]; linarith
    _ = Real.exp c₀ * ∫ x, Real.exp ((c * s ^ 2 / 2) * W n x) ∂ν := integral_const_mul _ _
    _ ≤ Real.exp c₀ * Real.exp ((n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hW_exp_le (Real.exp_pos _).le
    _ = Real.exp (c₀ + (n : ℝ) * BD ^ 2 * (c * s ^ 2 / 2) ^ 2 / 2) := (Real.exp_add _ _).symm

/-- **$\forall \varepsilon$ two-sided quartic-error CGF bounds for Gordin martingale sums**:
for every `ρ`-Hölder observable `f` and every `ε ∈ (0, 1)`, there exist `δ > 0` and nonnegative
constants `C₃, C₄, C₁, C₀, Cc` satisfying the two-sided quartic-error CGF estimate around
`(1 ± ε) * n * asymptoticVariance σ_T^+ f ν * t^2 / 2` for `birkhoffSum σ_T^+ (gordinDefect f) n`.
-/
theorem forall_eps_cgf_bounds_birkhoffSum_gordinDefect
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧
      ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun x ↦ Real.exp (t * birkhoffSum (oneSidedMarkovShift T)
            (gordinDefect T ψ lam h ν f) n x)) ν ∧
        (1 - ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 -
            (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t ∧
        cgf (birkhoffSum (oneSidedMarkovShift T) (gordinDefect T ψ lam h ν f) n) ν t ≤
          (1 + ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 +
            (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) := by
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T; let M := gordinDefect T ψ lam h ν f
  have hM_hol := H.isOneSidedHolder_gordinDefect hf; have hM_m := hM_hol.measurable H.rho_lt_one
  let B : ℝ := max (oneSidedSupNorm M) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hM_bd : ∀ x, |M x| ≤ B := fun x ↦
    (abs_apply_le_oneSidedSupNorm hM_hol x).trans (le_max_left _ 1)
  let g : OneSidedMarkovSpace T → ℝ :=
    fun y ↦ normalizedTransferOp T ψ lam h (fun z ↦ M z ^ 2) y - asymptoticVariance σ₁ f ν
  let Bv : ℝ := oneSidedSupNorm (normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν g))
  let BD : ℝ := oneSidedSupNorm (gordinDefect T ψ lam h ν g)
  have hBv_nn : 0 ≤ Bv := oneSidedSupNorm_nonneg _
  let A : ℕ → ℝ → OneSidedMarkovSpace T → ℝ := fun n s x ↦ ∑ k ∈ Finset.range n,
    Real.log (normalizedTransferOp T ψ lam h (fun y ↦ Real.exp (s * M y)) (σ₁^[k + 1] x))
  have hA_m (n : ℕ) (s : ℝ) : Measurable (A n s) := Finset.measurable_sum _ fun _ _ ↦
    (measurable_normalizedTransferOp_clt H ((measurable_const.mul hM_m).exp)).log.comp
      ((measurable_oneSidedMarkovShift T).iterate _)
  intro ε ⟨hε0, hε1⟩
  refine ⟨1 / (8 * B), by positivity, 12 * B ^ 3, BD ^ 2 / ε, 2 * Bv, 0, 0, by positivity,
    by positivity, by positivity, le_rfl, le_rfl, fun n t ht ↦ ?_⟩
  have hS_m : Measurable (birkhoffSum σ₁ M n) :=
    Finset.measurable_sum _ fun k _ ↦ hM_m.comp ((measurable_oneSidedMarkovShift T).iterate k)
  have hint_S : Integrable (fun x ↦ Real.exp (t * birkhoffSum σ₁ M n x)) ν :=
    integrable_exp_mul_of_abs_le_clt (μ := ν) hS_m (M := (n : ℝ) * B)
      (abs_birkhoffSum_gordinDefect_le hM_bd n)
  have hmgf_pos : 0 < mgf (birkhoffSum σ₁ M n) ν t := mgf_pos hint_S
  have hexp := fun (n : ℕ) (s c : ℝ) (hsB : |s| * B ≤ 1 / 4) ↦
    H.exp_A_cgf_bound hf hB_pos hM_bd rfl rfl n s c hsB
  simpa only [zero_mul, add_zero] using ⟨hint_S,
    cgf_gordinDefect_lower_of_A_bound H hf hB_pos hBv_nn hM_bd hε0 hε1 hA_m
      (A_abs_bd_of_M_bd H hM_bd) hexp (fun _ _ _ ↦ rfl) ht hmgf_pos,
    cgf_gordinDefect_upper_of_A_bound H hf hB_pos hBv_nn hM_bd hε0 hε1 hA_m
      (A_abs_bd_of_M_bd H hM_bd) hexp (fun _ _ _ ↦ rfl) ht hmgf_pos⟩

/-- **$\forall \varepsilon$ two-sided quartic-error CGF bounds for centered Birkhoff sums**:
transfers `forall_eps_cgf_bounds_birkhoffSum_gordinDefect` to
`fun x ↦ birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν` using
`ProbabilityTheory.abs_cgf_add_sub_cgf_le_of_abs_le`. -/
theorem forall_eps_cgf_bounds_birkhoffSum_centered
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C₃ C₄ C₁ C₀ Cc : ℝ,
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₁ ∧ 0 ≤ C₀ ∧ 0 ≤ Cc ∧
      ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
        Integrable (fun x ↦ Real.exp (t * (birkhoffSum (oneSidedMarkovShift T) f n x -
            (n : ℝ) * ∫ y, f y ∂ν))) ν ∧
        (1 - ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 -
            (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) ≤
          cgf (fun x ↦ birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) ν t ∧
        cgf (fun x ↦ birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) ν t ≤
          (1 + ε) * (n : ℝ) * asymptoticVariance (oneSidedMarkovShift T) f ν * t ^ 2 / 2 +
            (C₃ * (n : ℝ) * |t| ^ 3 + C₄ * (n : ℝ) * t ^ 4 + C₁ * t ^ 2 + C₀ * |t| + Cc) := by
  let σ₁ := oneSidedMarkovShift T
  let v := normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
  obtain ⟨hv_hol, hbirk_eq⟩ := gordin_birkhoffSum_decomp_clt H hf
  let Bv : ℝ := 2 * oneSidedSupNorm v
  have hBv_nn : 0 ≤ Bv := mul_nonneg zero_le_two (oneSidedSupNorm_nonneg v)
  let R : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ v (σ₁^[n] x) - v x
  have hR_m (n : ℕ) : AEMeasurable (R n) ν :=
    (((hv_hol.measurable H.rho_lt_one).comp ((measurable_oneSidedMarkovShift T).iterate n)).sub
      (hv_hol.measurable H.rho_lt_one)).aemeasurable
  have hR_bd (n : ℕ) : ∀ᵐ x ∂ν, |R n x| ≤ Bv := .of_forall fun x ↦
    ((abs_sub _ _).trans (add_le_add (abs_apply_le_oneSidedSupNorm hv_hol _)
      (abs_apply_le_oneSidedSupNorm hv_hol _))).trans_eq (two_mul _).symm
  intro ε hε
  obtain ⟨δ, hδ, C₃, C₄, C₁, C₀, Cc, hC₃, hC₄, hC₁, hC₀, hCc, hbound⟩ :=
    H.forall_eps_cgf_bounds_birkhoffSum_gordinDefect hf ε hε
  refine ⟨δ, hδ, C₃, C₄, C₁, C₀ + Bv, Cc, hC₃, hC₄, hC₁, add_nonneg hC₀ hBv_nn, hCc,
    fun n t ht ↦ ?_⟩
  obtain ⟨hS_int, hlo, hhi⟩ := hbound n t ht
  have heq : (fun x ↦ birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) =
      fun x ↦ birkhoffSum σ₁ (gordinDefect T ψ lam h ν f) n x + R n x := funext (hbirk_eq n)
  have hstab := abs_sub_le_iff.mp
    (abs_cgf_add_sub_cgf_le_of_abs_le hS_int (hR_m n) hBv_nn (hR_bd n))
  refine ⟨(integrable_exp_mul_add_of_ae_abs_le hS_int (hR_m n) (hR_bd n)).congr
      (.of_forall fun x ↦ by dsimp only; rw [← hbirk_eq n x]), ?_, ?_⟩
  · rw [heq]; linarith [show (C₀ + Bv) * |t| = C₀ * |t| + Bv * |t| by ring, mul_comm |t| Bv]
  · rw [heq]; linarith [show (C₀ + Bv) * |t| = C₀ * |t| + Bv * |t| by ring, mul_comm |t| Bv]

/-- **Upper-tail logarithmic moderate deviations for centered Birkhoff sums of Hölder observables**:
for every `ρ`-Hölder observable `f` with `0 < asymptoticVariance (oneSidedMarkovShift T) f ν` and
every moderate-deviation scale `a n → ∞` with `a n / √n → 0`,
`(1 / (a n)^2) * log (ν.real {x | a n * √(σ^2 * n) ≤ S_n f x - n * ∫ f dν}) → -1 / 2`. -/
theorem tendsto_inv_sq_mul_log_prob_birkhoffSum_ge
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) f ν)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < ν.real {x | a n * Real.sqrt (asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ)) ≤
        birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (ν.real
        {x | a n * Real.sqrt (asymptoticVariance (oneSidedMarkovShift T) f ν * (n : ℝ)) ≤
          birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have := H.isProbabilityMeasure_nu
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x ↦
      birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) ν := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦
      (hf.measurable H.rho_lt_one).comp ((measurable_oneSidedMarkovShift T).iterate k)).sub
      measurable_const).aemeasurable
  exact tendsto_inv_sq_mul_log_prob_ge_of_forall_eps_cgf_bounds hmeas hvar
    (H.forall_eps_cgf_bounds_birkhoffSum_centered hf) ha_top ha_sqrt

/-- **Upper-tail logarithmic moderate deviations for Gibbs cylinder information**: under primitivity
of the transition matrix and `0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν`, for every
moderate-deviation scale `a n → ∞` with `a n / √n → 0`,
`(1 / (a n)^2) * log (ν.real {x | a n * √(ρ_ν * n) ≤ log (ν.real [x_0..x_{n-1}]) + h_ν * n}) →
-1 / 2`. -/
theorem tendsto_inv_sq_mul_log_prob_log_cylinder_ge [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < ν.real {x | a n * Real.sqrt (asymptoticVariance (oneSidedMarkovShift T) ψ ν * (n : ℝ)) ≤
        Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (ν.real
        {x | a n * Real.sqrt (asymptoticVariance (oneSidedMarkovShift T) ψ ν * (n : ℝ)) ≤
          Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
            (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have := H.isProbabilityMeasure_nu
  obtain ⟨B, hB0, hR_m, hR_bd, hdecomp⟩ := exists_cylinder_log_decomp_clt H hprim
  let S : ℕ → OneSidedMarkovSpace T → ℝ :=
    fun n x ↦ birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν
  have hS_meas : ∀ n : ℕ, AEMeasurable (S n) ν := fun n ↦
    ((Finset.measurable_sum _ fun k _ ↦ (H.isOneSidedHolder_potential.measurable H.rho_lt_one).comp
      ((measurable_oneSidedMarkovShift T).iterate k)).sub measurable_const).aemeasurable
  have hmd := tendsto_inv_sq_mul_log_prob_add_ge_of_forall_eps_cgf_bounds hS_meas
    (fun n ↦ (hR_m n).aemeasurable) hvar hB0 (fun n ↦ .of_forall (hR_bd n))
    (H.forall_eps_cgf_bounds_birkhoffSum_centered H.isOneSidedHolder_potential) ha_top ha_sqrt
  simpa only [show ∀ n x, S n x +
        ((Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
          (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ)) -
        (birkhoffSum (oneSidedMarkovShift T) ψ n x - (n : ℝ) * ∫ y, ψ y ∂ν)) =
      Real.log (ν.real (oneSidedCylinder T (oneSidedPrefixWord n x))) +
        (sftTopologicalPressure T ψ - ∫ y, ψ y ∂ν) * (n : ℝ) from
    fun n x ↦ by dsimp only [S]; ring] using hmd
end IsRuelleGibbsEquilibrium
/-! ### 4. Concrete `[Nontrivial]` Positive and Degenerate-Coboundary Witnesses -/

private lemma nontrivial_oneSidedFullFinTwo_clt :
    Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  ⟨⟨constOneSidedFull 0, constOneSidedFull 1, fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0⟩⟩

private lemma isOneSidedHolder_atomZero_clt :
    IsOneSidedHolder (1 / 2)
      ((oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ (1 : ℝ))) := by
  rw [show oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2) =
      oneSidedCylinder (FullRel (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) from by
    ext x; simp [mem_oneSidedCylinder_iff]]
  exact isOneSidedHolder_indicator_cylinder (by norm_num) _

/-- Positive `[Nontrivial]` witness for both the Gaussian CDF central limit theorem and logarithmic
moderate deviations on `OneSidedMarkovSpace (FullRel (Fin 2))` equipped with the fair `(1/2, 1/2)`
Bernoulli equilibrium `bernoulliOneSidedFinTwo` and the cylinder indicator `f = 1_{[0]}`
(`∫ f dν = 1 / 2`, `asymptoticVariance = 1 / 4 > 0`). -/
theorem bernoulli_fin_two_cylinder_clt_and_modDev_witness :
    Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) ∧
      let f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
        (oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ 1)
      let σ₁ := oneSidedMarkovShift (FullRel (Fin 2))
      let ν := bernoulliOneSidedFinTwo
      let a : ℕ → ℝ := fun n ↦ Real.sqrt (Real.sqrt (n : ℝ))
      (0 < asymptoticVariance σ₁ f ν) ∧
      (∀ t : ℝ, Tendsto (fun n : ℕ ↦ ν.real
          {x | (birkhoffSum σ₁ f n x - (n : ℝ) * (1 / 2 : ℝ)) / Real.sqrt (n : ℝ) ≤ t})
        atTop (𝓝 ((Real.sqrt (2 * Real.pi * (1 / 4 : ℝ)))⁻¹ *
          ∫ x in Set.Iic t, Real.exp (-(x ^ 2) / (2 * (1 / 4 : ℝ)))))) ∧
      (∀ᶠ n : ℕ in atTop, 0 < ν.real
        {x | a n * Real.sqrt ((1 / 4 : ℝ) * (n : ℝ)) ≤
          birkhoffSum σ₁ f n x - (n : ℝ) * (1 / 2 : ℝ)}) ∧
      Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (ν.real
          {x | a n * Real.sqrt ((1 / 4 : ℝ) * (n : ℝ)) ≤
            birkhoffSum σ₁ f n x - (n : ℝ) * (1 / 2 : ℝ)}))
        atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine ⟨nontrivial_oneSidedFullFinTwo_clt, ?_⟩
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have := H.isProbabilityMeasure_nu
  let A := oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)
  let f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := A.indicator (fun _ ↦ 1)
  have hf_hol : IsOneSidedHolder (1 / 2) f := isOneSidedHolder_atomZero_clt
  have hint_f : ∫ y, f y ∂bernoulliOneSidedFinTwo = 1 / 2 := by
    have hL_f : ∀ x, sftTransferOp (FullRel (Fin 2)) 0 f x = 1 := fun x ↦ by
      rw [sftTransferOp_def, Fin.sum_univ_two]
      have h0 : FullRel (Fin 2) 0 (x.1 0) := trivial; have h1 : FullRel (Fin 2) 1 (x.1 0) := trivial
      rw [dite_eq_left h0, dite_eq_left h1]
      have hm0 : oneSidedMarkovCons 0 x h0 ∈ A := by simp [A]
      have hm1 : oneSidedMarkovCons 1 x h1 ∉ A := by simp [A]
      simp [f, hm0, hm1]
    have h1 := H.integral_sftTransferOp_m f
      (measurable_const.indicator (measurableSet_oneSidedAtomSet _ 0))
      ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]⟩
    simp_rw [hL_f] at h1; rw [integral_const, probReal_univ, one_smul] at h1; linarith
  have hvar_eq : asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) f
      bernoulliOneSidedFinTwo = 1 / 4 := asymptoticVariance_bernoulli_fin_two_cylinder_eq
  have hvar_pos : 0 < asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) f
      bernoulliOneSidedFinTwo := asymptoticVariance_bernoulli_fin_two_cylinder_pos
  have hclt := H.tendsto_measureReal_birkhoffSum_div_sqrt_le hf_hol hvar_pos
  simp only [hint_f, hvar_eq] at hclt
  let a : ℕ → ℝ := fun n ↦ Real.sqrt (Real.sqrt (n : ℝ))
  have ha_top : Tendsto a atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ha_top).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hpos : 0 < a n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      have hsq : Real.sqrt (n : ℝ) = a n * a n :=
        (Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))).symm
      dsimp only [Function.comp_apply]; rw [hsq, div_mul_eq_div_div, div_self hpos.ne', one_div])
  have hmd := H.tendsto_inv_sq_mul_log_prob_birkhoffSum_ge hf_hol hvar_pos ha_top ha_sqrt
  simp only [hint_f, hvar_eq] at hmd
  exact ⟨hvar_pos, hclt, hmd.1, hmd.2⟩

/-- Sharpness `[Nontrivial]` witness for degenerate variance on
`OneSidedMarkovSpace (FullRel (Fin 2))`: the nonzero Hölder coboundary
`g = 1_{[0]} ∘ σ - 1_{[0]}` has `asymptoticVariance = 0` and its normalized Birkhoff sums converge
in distribution to the degenerate Gaussian law `gaussianReal 0 0`. -/
theorem bernoulli_fin_two_coboundary_degenerate_clt_witness :
    Nontrivial (OneSidedMarkovSpace (FullRel (Fin 2))) ∧
      let u : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
        (oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ 1)
      let g : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
        fun x ↦ u (oneSidedMarkovShift (FullRel (Fin 2)) x) - u x
      g ≠ 0 ∧
      asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) g
        bernoulliOneSidedFinTwo = 0 ∧
      TendstoInDistribution
        (fun n x ↦ (birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) g n x -
          (n : ℝ) * ∫ y, g y ∂bernoulliOneSidedFinTwo) / Real.sqrt (n : ℝ))
        atTop (id : ℝ → ℝ) (fun _ ↦ bernoulliOneSidedFinTwo) (gaussianReal 0 0) := by
  refine ⟨nontrivial_oneSidedFullFinTwo_clt, ?_⟩
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  let u : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
    (oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ 1)
  let g : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
    fun x ↦ u (oneSidedMarkovShift (FullRel (Fin 2)) x) - u x
  have hg_hol : IsOneSidedHolder (1 / 2) g :=
    isOneSidedHolder_atomZero_clt.comp_oneSidedMarkovShift.sub isOneSidedHolder_atomZero_clt
  obtain ⟨hg_ne, hvar0⟩ := asymptoticVariance_bernoulli_fin_two_coboundary_eq_zero
  have hv0 : (⟨asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) g
      bernoulliOneSidedFinTwo, H.asymptoticVariance_nonneg hg_hol⟩ : ℝ≥0) = 0 := Subtype.ext hvar0
  exact ⟨hg_ne, hvar0,
    H.tendstoInDistribution_birkhoffSum_div_sqrt hg_hol (by rw [hv0]; exact HasLaw.id)⟩
end Dynamics
