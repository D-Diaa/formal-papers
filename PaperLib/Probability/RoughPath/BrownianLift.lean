module

public import PaperLib.Probability.RoughPath.DyadicLift

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.SampleMean

/-!
# Brownian Step-Two $L^2$ Orthogonality, Lévy Area Moments, and Wong–Zakai Convergence

This module establishes the $L^2(\mathbb{P})$ theory of discrete dyadic Itô, Stratonovich, and
planar Lévy area step-two approximants of $d$-dimensional independent pre-Brownian motion: midpoint
refinement decomposition,
off-diagonal centering, pairwise $L^2(\mathbb{P})$-orthogonality of refinement increments, exact
off-diagonal moments and Cauchy differences, limiting `Lp ℝ 2 P` step-two and Lévy area elements,
full entrywise Wong–Zakai $L^2(\mathbb{P})$ convergence, the Stratonovich–Itô drift identity in
`Lp ℝ 2 P`, and an explicit Wiener-chaos two-dimensional independent pre-Brownian witness.

## Main declarations

* `RoughPath.dyadicItoStepTwo_succ_sub`: midpoint refinement step decomposition.
* `RoughPath.itoOffDiagStepTwoLp`, `RoughPath.levyAreaOffDiagLp`, `RoughPath.itoStepTwoLp`,
  `RoughPath.stratStepTwoLp`: off-diagonal and full entrywise `Lp ℝ 2 P` rough-path limits.
* `RoughPath.integral_dyadicItoStepTwo_mul_sub_eq_zero`,
  `RoughPath.tendsto_toLp_dyadicItoStepTwo_all`, `RoughPath.tendsto_toLp_dyadicStratStepTwo_all`,
  `RoughPath.stratStepTwoLp_eq_itoStepTwoLp_add_drift`,
  `RoughPath.exists_two_dim_independent_preBrownian_witness`: refinement $L^2$-orthogonality,
  Wong–Zakai $L^2$-convergence, Stratonovich–Itô drift identity, and 2D Wiener-chaos witness.
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Nat Topology RealInnerProductSpace
namespace RoughPath
private lemma sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → M) : ∑ r : Fin (2 ^ (n + 1)), f r = ∑ k : Fin (2 ^ n),
      (f ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩ +
        f ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) := by
  rw [← (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]; congr 1
  · congr 1; ext; simp [finProdFinEquiv]
  · congr 1; ext; simp [finProdFinEquiv]; omega

private lemma sum_fin_two_pow_cast (n : ℕ) :
    ∑ k : Fin (2 ^ n), ((k : ℕ) : ℝ) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two (2 ^ n))
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ k) (2 ^ n)] at h
  push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := n))] at h; linarith

/-- **Exact midpoint refinement step formula for `RoughPath.dyadicItoStepTwo`**. -/
theorem dyadicItoStepTwo_succ_sub {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) :
    dyadicItoStepTwo (n + 1) X s t ω i j - dyadicItoStepTwo n X s t ω i j = ∑ k : Fin (2 ^ n),
      (X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) ω i -
        X (nnrealDyadicNode n s t k.castSucc) ω i) * (X (nnrealDyadicNode n s t k.succ) ω j -
        X (nnrealDyadicNode (n + 1) s t
          ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) ω j) := by
  rw [dyadicItoStepTwo_apply, dyadicItoStepTwo_apply, sum_fin_two_pow_succ,
    ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1, _⟩) ω i - X s ω i) *
      (X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1 + 1, _⟩) ω j -
        X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1, _⟩) ω j) +
    (X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1 + 1, _⟩) ω i - X s ω i) *
      (X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1 + 2, _⟩) ω j -
        X (nnrealDyadicNode (n + 1) s t ⟨2 * k.1 + 1, _⟩) ω j) - _ = _
  rw [nnrealDyadicNode_succ_even, nnrealDyadicNode_succ_even_add_two]; ring
section BrownianL2
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ι → ℝ}
private lemma integral_mul_sub_eq_zero_of_le {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∫ ω, (B b ω - B a ω) * (B d ω - B c ω) ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ B d ω - B c ω) (fun ω ↦ B b ω - B a ω) P := by
    simpa only [Function.comp_def, Pi.sub_apply, add_tsub_cancel_of_le hcd] using
      (hB.indepFun_shift c).comp (measurable_pi_apply (d - c))
        ((measurable_pi_apply (⟨b, hbc⟩ : Set.Iic c)).sub
          (measurable_pi_apply (⟨a, hab.trans hbc⟩ : Set.Iic c)))
  rw [hind.symm.integral_fun_mul_eq_mul_integral ((hmeas b).sub (hmeas a)).aestronglyMeasurable
    ((hmeas d).sub (hmeas c)).aestronglyMeasurable,
    integral_sub (hB.integrable_eval d) (hB.integrable_eval c),
    hB.integral_eval d, hB.integral_eval c, sub_zero, mul_zero]

private lemma integral_sq_add_two_mul {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (hc : ℝ) : ∫ ω, ((u ω) ^ 2 + (v ω) ^ 2 + hc * (u ω * v ω)) ∂P =
      (∫ ω, (u ω) ^ 2 ∂P) + (∫ ω, (v ω) ^ 2 ∂P) + hc * ∫ ω, u ω * v ω ∂P := by
  have hu2 : Integrable (fun ω ↦ (u ω) ^ 2) P := hu.integrable_sq
  have hv2 : Integrable (fun ω ↦ (v ω) ^ 2) P := hv.integrable_sq
  have huv : Integrable (fun ω ↦ u ω * v ω) P := hu.integrable_mul hv
  have hu2v2 : Integrable (fun ω ↦ (u ω) ^ 2 + (v ω) ^ 2) P := hu2.add hv2
  rw [integral_add hu2v2 (huv.const_mul hc), integral_add hu2 hv2, integral_const_mul]

private lemma integral_mul_sub_of_memLp {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∫ ω, u ω * (v ω - u ω) ∂P =
      (1 / 2 : ℝ) * ((∫ ω, (v ω) ^ 2 ∂P) - (∫ ω, (u ω) ^ 2 ∂P) - ∫ ω, (v ω - u ω) ^ 2 ∂P) := by
  have hu2 := hu.integrable_sq; have hv2 := hv.integrable_sq
  have hvu2 : Integrable (fun ω ↦ (v ω - u ω) ^ 2) P := (hv.sub hu).integrable_sq
  have hdiff : Integrable (fun ω ↦ (v ω) ^ 2 - (u ω) ^ 2) P := hv2.sub hu2
  rw [integral_congr_ae (.of_forall fun ω ↦ show u ω * (v ω - u ω) =
      (1 / 2 : ℝ) * (((v ω) ^ 2 - (u ω) ^ 2) - (v ω - u ω) ^ 2) by ring),
    integral_const_mul, integral_sub hdiff hvu2, integral_sub hv2 hu2]

private lemma integral_finsetSum_sq_of_orthogonal {α : Type*} (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ a ∈ s, MemLp (f a) 2 P) (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∫ ω, f a ω * f b ω ∂P = 0) :
    ∫ ω, (∑ a ∈ s, f a ω) ^ 2 ∂P = ∑ a ∈ s, ∫ ω, (f a ω) ^ 2 ∂P := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero (μ := P) (X := f) (s := s)
      (fun a ha b hb ↦ ((hf a ha).integrable_mul (hf b hb) :
        Integrable (fun ω ↦ f a ω * f b ω) P).congr (.of_forall fun _ ↦ mul_comm _ _))
      fun a ha b hb hab ↦ by
        simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
          using horth b hb a ha hab.symm

private lemma integral_finsetSum_mul_finsetSum_eq_zero {α β : Type*} (s : Finset α) (t : Finset β)
    {f : α → Ω → ℝ} {g : β → Ω → ℝ} (hf : ∀ a ∈ s, MemLp (f a) 2 P)
    (hg : ∀ b ∈ t, MemLp (g b) 2 P) (horth : ∀ a ∈ s, ∀ b ∈ t, ∫ ω, f a ω * g b ω ∂P = 0) :
    ∫ ω, (∑ a ∈ s, f a ω) * (∑ b ∈ t, g b ω) ∂P = 0 := by
  have hg_sum : MemLp (fun ω ↦ ∑ b ∈ t, g b ω) 2 P := memLp_finsetSum t hg
  refine (integral_congr_ae (.of_forall fun ω ↦ Finset.sum_mul s (f · ω) _)).trans
    ((integral_finsetSum s fun a ha ↦ (hf a ha).integrable_mul hg_sum).trans
      (Finset.sum_eq_zero fun a ha ↦ ?_))
  exact (integral_congr_ae (.of_forall fun ω ↦ Finset.mul_sum t (g · ω) (f a ω))).trans
    ((integral_finsetSum t fun b hb ↦ (hf a ha).integrable_mul (hg b hb)).trans
      (Finset.sum_eq_zero fun b hb ↦ horth a ha b hb))

private lemma tendsto_inv_two_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)

private noncomputable def itoMidpointTerm (p : ℕ) (X : ℝ≥0 → Ω → ι → ℝ) (s t : ℝ≥0)
    (i j : ι) (k : Fin (2 ^ p)) (ω : Ω) : ℝ :=
  (X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) ω i -
    X (nnrealDyadicNode p s t k.castSucc) ω i) * (X (nnrealDyadicNode p s t k.succ) ω j -
    X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩) ω j)

private lemma exists_lp_limit_of_cauchy {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P) {C : ℝ}
    (hC : 0 ≤ C) (hmom : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P = (1 - ((2 : ℝ) ^ n)⁻¹) * C)
    (hdiff : ∀ n m, n ≤ m → ∫ ω, (f m ω - f n ω) ^ 2 ∂P = (((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹) * C) :
    ∃ L : Lp ℝ 2 P, Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 L) ∧ ‖L‖ ^ 2 = C := by
  let u (k : ℕ) : Lp ℝ 2 P := (hf k).toLp (f k)
  have hnorm_sq (a b : ℕ) (hab : a ≤ b) : ‖u b - u a‖ ^ 2 =
      (((2 : ℝ) ^ a)⁻¹ - ((2 : ℝ) ^ b)⁻¹) * C := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← hdiff a b hab]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u b) (u a), (hf b).coeFn_toLp, (hf a).coeFn_toLp]
      with _ hsub hb ha; rw [hsub, Pi.sub_apply, hb, ha, Real.norm_eq_abs, sq_abs]
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp
      (by simpa using tendsto_inv_two_pow.mul_const C)).2 (ε ^ 2) (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; have hd : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      rcases le_total n m with hnm | hmn
      · rw [dist_eq_norm, hnorm_sq n m hnm]
        linarith [hN n hn, mul_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two m)) hC]
      · rw [dist_comm, dist_eq_norm, hnorm_sq m n hmn]
        linarith [hN m hm, mul_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two n)) hC]
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hseq (n : ℕ) : ‖u n‖ ^ 2 = (1 - ((2 : ℝ) ^ n)⁻¹) * C := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← hmom n]; refine integral_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp] with _ hω; rw [hω, Real.norm_eq_abs, sq_abs]
  have hrhs : Tendsto (fun n : ℕ ↦ (1 - ((2 : ℝ) ^ n)⁻¹) * C) atTop (𝓝 C) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_two_pow).mul_const C
  exact ⟨L, hL, tendsto_nhds_unique ((hL.norm).pow 2) (by simpa only [hseq] using hrhs)⟩

private lemma memLp_two_mul_of_four {u v : Ω → ℝ} (hu : MemLp u 4 P) (hv : MemLp v 4 P) :
    MemLp (fun ω ↦ u ω * v ω) 2 P := by
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖u ω‖ ^ 4 + ‖v ω‖ ^ 4)) P :=
    ((hu.integrable_norm_pow (by norm_num)).add
      (hv.integrable_norm_pow (by norm_num))).const_mul (1 / 2 : ℝ)
  have hm : AEStronglyMeasurable (fun ω ↦ u ω * v ω) P :=
    hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  refine (memLp_two_iff_integrable_sq hm).mpr (hdom.mono' (hm.pow 2) (.of_forall fun ω ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, habs4, habs4]
  nlinarith [sq_nonneg (u ω ^ 2 - v ω ^ 2)]
section PreBrownian
variable (hW : ∀ i, IsPreBrownianReal (fun t ω ↦ X t ω i) P)
include hW
private lemma integral_cross_rect_eq_zero (hmeas : ∀ t i, Measurable (fun ω ↦ X t ω i))
    (hindep : iIndepFun (fun i ω t ↦ X t ω i) P) {i j : ι} (hij : i ≠ j)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ≥0}
    (h : (a₁ ≤ b₁ ∧ b₁ ≤ a₂ ∧ a₂ ≤ b₂) ∨ (a₂ ≤ b₂ ∧ b₂ ≤ a₁ ∧ a₁ ≤ b₁) ∨
         (c₁ ≤ d₁ ∧ d₁ ≤ c₂ ∧ c₂ ≤ d₂) ∨ (c₂ ≤ d₂ ∧ d₂ ≤ c₁ ∧ c₁ ≤ d₁)) :
    ∫ ω, ((X b₁ ω i - X a₁ ω i) * (X d₁ ω j - X c₁ ω j)) *
         ((X b₂ ω i - X a₂ ω i) * (X d₂ ω j - X c₂ ω j)) ∂P = 0 := by
  let fi : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun p ↦ (p.1.2 - p.1.1) * (p.2.2 - p.2.1)
  have hfi : Measurable fi := by fun_prop
  have hind : IndepFun (fun ω ↦ fi ((X a₁ ω i, X b₁ ω i), (X a₂ ω i, X b₂ ω i)))
      (fun ω ↦ fi ((X c₁ ω j, X d₁ ω j), (X c₂ ω j, X d₂ ω j))) P := (hindep.indepFun hij).comp
      (hfi.comp (((measurable_pi_apply a₁).prodMk (measurable_pi_apply b₁)).prodMk
        ((measurable_pi_apply a₂).prodMk (measurable_pi_apply b₂))))
      (hfi.comp (((measurable_pi_apply c₁).prodMk (measurable_pi_apply d₁)).prodMk
        ((measurable_pi_apply c₂).prodMk (measurable_pi_apply d₂))))
  rw [integral_congr_ae (.of_forall fun _ ↦ show _ = ((X b₁ _ i - X a₁ _ i) *
      (X b₂ _ i - X a₂ _ i)) * ((X d₁ _ j - X c₁ _ j) * (X d₂ _ j - X c₂ _ j)) by ring),
    hind.integral_fun_mul_eq_mul_integral
      (((hmeas b₁ i).sub (hmeas a₁ i)).mul ((hmeas b₂ i).sub (hmeas a₂ i))).aestronglyMeasurable
      (((hmeas d₁ j).sub (hmeas c₁ j)).mul ((hmeas d₂ j).sub (hmeas c₂ j))).aestronglyMeasurable]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [integral_mul_sub_eq_zero_of_le (hW i) (fun t ↦ hmeas t i) h1 h2 h3, zero_mul]
  · rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _),
      integral_mul_sub_eq_zero_of_le (hW i) (fun t ↦ hmeas t i) h1 h2 h3, zero_mul]
  · rw [integral_mul_sub_eq_zero_of_le (hW j) (fun t ↦ hmeas t j) h1 h2 h3, mul_zero]
  · rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm (X d₁ _ j - X c₁ _ j) _),
      integral_mul_sub_eq_zero_of_le (hW j) (fun t ↦ hmeas t j) h1 h2 h3, mul_zero]

private lemma integral_cross_swap_eq_zero (hmeas : ∀ t i, Measurable (fun ω ↦ X t ω i))
    (hindep : iIndepFun (fun i ω t ↦ X t ω i) P) {i j : ι} (hij : i ≠ j)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ≥0}
    (h : (a₁ ≤ b₁ ∧ b₁ ≤ c₂ ∧ c₂ ≤ d₂) ∨ (c₂ ≤ d₂ ∧ d₂ ≤ a₁ ∧ a₁ ≤ b₁) ∨
         (c₁ ≤ d₁ ∧ d₁ ≤ a₂ ∧ a₂ ≤ b₂) ∨ (a₂ ≤ b₂ ∧ b₂ ≤ c₁ ∧ c₁ ≤ d₁)) :
    ∫ ω, ((X b₁ ω i - X a₁ ω i) * (X d₁ ω j - X c₁ ω j)) *
         ((X b₂ ω j - X a₂ ω j) * (X d₂ ω i - X c₂ ω i)) ∂P = 0 := by
  simpa only [mul_comm (X b₂ _ j - X a₂ _ j)] using
    integral_cross_rect_eq_zero hW hmeas hindep hij h

private lemma memLp_two_mul_sub_of_ne (hindep : iIndepFun (fun i ω t ↦ X t ω i) P)
    {i j : ι} (hij : i ≠ j) {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) :
    MemLp (fun ω ↦ (X b ω i - X a ω i) * (X d ω j - X c ω j)) 2 P ∧
      ∫ ω, ((X b ω i - X a ω i) * (X d ω j - X c ω j)) ^ 2 ∂P =
        ((b : ℝ) - (a : ℝ)) * ((d : ℝ) - (c : ℝ)) := by
  have : IsProbabilityMeasure P := ((hW i).hasLaw_eval 0).isProbabilityMeasure
  let sqSub : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2; have hsq : Measurable sqSub := by fun_prop
  have hind : IndepFun (fun ω ↦ sqSub (X a ω i, X b ω i)) (fun ω ↦ sqSub (X c ω j, X d ω j)) P :=
    (hindep.indepFun hij).comp (hsq.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
      (hsq.comp ((measurable_pi_apply c).prodMk (measurable_pi_apply d)))
  have hfi : MemLp (fun ω ↦ X b ω i - X a ω i) 2 P :=
    ((hW i).hasLaw_sub b a).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hfj : MemLp (fun ω ↦ X d ω j - X c ω j) 2 P :=
    ((hW j).hasLaw_sub d c).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  refine ⟨(memLp_two_iff_integrable_sq (hfi.aestronglyMeasurable.mul hfj.aestronglyMeasurable)).mpr
    ((hind.integrable_mul hfi.integrable_sq hfj.integrable_sq).congr
      (.of_forall fun _ ↦ (mul_pow _ _ 2).symm)), ?_⟩
  rw [integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2),
    hind.integral_fun_mul_eq_mul_integral hfi.integrable_sq.aestronglyMeasurable
      hfj.integrable_sq.aestronglyMeasurable,
    (hW i).integral_sq_sub_of_le hab, (hW j).integral_sq_sub_of_le hcd]

private lemma memLp_four_sub (a b : ℝ≥0) (i : ι) : MemLp (fun ω ↦ X b ω i - X a ω i) 4 P :=
  ((hW i).hasLaw_sub b a).memLp (memLp_id_gaussianReal' 4 (by norm_num))

/-- **$L^2(\mathbb{P})$-integrability of off-diagonal `RoughPath.dyadicItoStepTwo`**. -/
theorem memLp_dyadicItoStepTwo (hindep : iIndepFun (fun i ω t ↦ X t ω i) P) (n : ℕ) (s t : ℝ≥0)
    {i j : ι} (hij : i ≠ j) : MemLp (fun ω ↦ dyadicItoStepTwo n X s t ω i j) 2 P :=
  memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_two_mul_sub_of_ne hW hindep hij (le_nnrealDyadicNode n s t k.castSucc)
      (monotone_nnrealDyadicNode n s t (Fin.castSucc_le_succ k))).1

/-- **$L^2(\mathbb{P})$-integrability of off-diagonal `RoughPath.dyadicLevyArea`**. -/
theorem memLp_dyadicLevyArea (hindep : iIndepFun (fun i ω t ↦ X t ω i) P) (n : ℕ) (s t : ℝ≥0)
    {i j : ι} (hij : i ≠ j) : MemLp (fun ω ↦ dyadicLevyArea n X s t ω i j) 2 P := by
  rw [funext fun ω ↦ dyadicLevyArea_eq_sub_dyadicItoStepTwo n X s t ω i j]
  exact ((memLp_dyadicItoStepTwo hW hindep n s t hij).sub
    (memLp_dyadicItoStepTwo hW hindep n s t hij.symm)).const_mul (1 / 2 : ℝ)

/-- **Entrywise $L^2(\mathbb{P})$-integrability of `RoughPath.dyadicItoStepTwo`** for all $i, j$. -/
theorem memLp_dyadicItoStepTwo_all (n : ℕ) (s t : ℝ≥0) (i j : ι) :
    MemLp (fun ω ↦ dyadicItoStepTwo n X s t ω i j) 2 P := memLp_finsetSum Finset.univ fun k _ ↦
    memLp_two_mul_of_four (memLp_four_sub hW s (nnrealDyadicNode n s t k.castSucc) i)
      (memLp_four_sub hW (nnrealDyadicNode n s t k.castSucc) (nnrealDyadicNode n s t k.succ) j)

/-- **Entrywise $L^2(\mathbb{P})$-integrability of `RoughPath.dyadicStratStepTwo`** for all
coordinates $i, j$. -/
theorem memLp_dyadicStratStepTwo_all (n : ℕ) (s t : ℝ≥0) (i j : ι) :
    MemLp (fun ω ↦ dyadicStratStepTwo n X s t ω i j) 2 P := memLp_finsetSum Finset.univ fun k _ ↦
    memLp_two_mul_of_four
      ((memLp_four_sub hW s (nnrealDyadicNode n s t k.castSucc) i).add
        ((memLp_four_sub hW (nnrealDyadicNode n s t k.castSucc)
          (nnrealDyadicNode n s t k.succ) i).const_mul (1 / 2 : ℝ)))
      (memLp_four_sub hW (nnrealDyadicNode n s t k.castSucc) (nnrealDyadicNode n s t k.succ) j)

private lemma memLp_stratDiag (s t : ℝ≥0) (i : ι) :
    MemLp (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2) 2 P := by
  simpa only [sq] using
    (memLp_two_mul_of_four (memLp_four_sub hW s t i) (memLp_four_sub hW s t i)).const_mul
      (1 / 2 : ℝ)

private lemma memLp_itoDiag (s t : ℝ≥0) (i : ι) :
    MemLp (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 -
      (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ))) 2 P := by
  have : IsProbabilityMeasure P := ((hW i).hasLaw_eval 0).isProbabilityMeasure
  exact (memLp_stratDiag hW s t i).sub (memLp_const _)

/-- **Wong–Zakai diagonal mean-square covariation error** for $s \le t$. -/
theorem integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_diag (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (i : ι) : ∫ ω, (dyadicStratStepTwo n X s t ω i i - dyadicItoStepTwo n X s t ω i i -
      (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ))) ^ 2 ∂P =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have hquad := (hW i).integral_sq_quadraticSum_sub (monotone_nnrealDyadicNode n s t)
  rw [nnrealDyadicNode_last n hst, nnrealDyadicNode_zero] at hquad
  rw [integral_congr_ae (.of_forall fun ω ↦ show _ = (1 / 4 : ℝ) *
      (TauCeti.Probability.quadraticSum (fun u ω' ↦ X u ω' i) (nnrealDyadicNode n s t) ω -
        ((t : ℝ) - (s : ℝ))) ^ 2 by
    rw [dyadicStratStepTwo_sub_dyadicItoStepTwo_diag_eq_quadraticSum]; ring), integral_const_mul,
    hquad, Finset.sum_congr rfl fun k _ ↦ by rw [coe_nnrealDyadicNode_succ_sub n hst k]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero; field_simp [h2]; ring

/-- **Wong–Zakai diagonal Itô $L^2(\mathbb{P})$ convergence** for $s \le t$. -/
theorem tendsto_integral_sq_dyadicItoStepTwo_diag {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (dyadicItoStepTwo n X s t ω i i -
      ((1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have heq (n : ℕ) : (∫ ω, (dyadicItoStepTwo n X s t ω i i -
        ((1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))) ^ 2 ∂P) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2 := by
    rw [← integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_diag hW n hst i]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [dyadicStratStepTwo_diag n X hst ω i]; ring)
  simp_rw [heq]
  simpa using (tendsto_inv_two_pow.const_mul (1 / 2 : ℝ)).mul_const (((t : ℝ) - (s : ℝ)) ^ 2)

private lemma memLp_and_sq_itoMidpointTerm (hindep : iIndepFun (fun i ω t ↦ X t ω i) P) (p : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) (k : Fin (2 ^ p)) :
    MemLp (itoMidpointTerm p X s t i j k) 2 P ∧ ∫ ω, (itoMidpointTerm p X s t i j k ω) ^ 2 ∂P =
      (((t : ℝ) - (s : ℝ)) / (2 : ℝ) ^ (p + 1)) ^ 2 := by
  let k0 : Fin (2 ^ (p + 1)) := ⟨2 * k.1, by have := k.2; rw [pow_succ]; omega⟩
  let k1 : Fin (2 ^ (p + 1)) := ⟨2 * k.1 + 1, by have := k.2; rw [pow_succ]; omega⟩
  have heq : itoMidpointTerm p X s t i j k = fun ω ↦
      (X (nnrealDyadicNode (p + 1) s t k0.succ) ω i -
        X (nnrealDyadicNode (p + 1) s t k0.castSucc) ω i) *
      (X (nnrealDyadicNode (p + 1) s t k1.succ) ω j -
        X (nnrealDyadicNode (p + 1) s t k1.castSucc) ω j) := by
    ext ω; change _ = (X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1 + 1, _⟩) ω i -
        X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1, _⟩) ω i) *
      (X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1 + 2, _⟩) ω j -
        X (nnrealDyadicNode (p + 1) s t ⟨2 * k.1 + 1, _⟩) ω j)
    rw [nnrealDyadicNode_succ_even, nnrealDyadicNode_succ_even_add_two]; rfl
  rw [heq]; have hm := memLp_two_mul_sub_of_ne hW hindep hij
    (monotone_nnrealDyadicNode (p + 1) s t (Fin.castSucc_le_succ k0))
    (monotone_nnrealDyadicNode (p + 1) s t (Fin.castSucc_le_succ k1))
  rwa [coe_nnrealDyadicNode_succ_sub (p + 1) hst k0,
    coe_nnrealDyadicNode_succ_sub (p + 1) hst k1, ← sq] at hm
section MeasIndep
variable (hmeas : ∀ t i, Measurable (fun ω ↦ X t ω i))
  (hindep : iIndepFun (fun i ω t ↦ X t ω i) P)
include hmeas hindep
/-- **Centering of off-diagonal `RoughPath.dyadicItoStepTwo`**. -/
theorem integral_dyadicItoStepTwo_eq_zero (n : ℕ) (s t : ℝ≥0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, dyadicItoStepTwo n X s t ω i j ∂P = 0 := by
  have : IsProbabilityMeasure P := ((hW i).hasLaw_eval 0).isProbabilityMeasure
  simp only [dyadicItoStepTwo_apply]; rw [integral_finsetSum Finset.univ fun k _ ↦
    (memLp_two_mul_sub_of_ne hW hindep hij (le_nnrealDyadicNode n s t k.castSucc)
      (monotone_nnrealDyadicNode n s t (Fin.castSucc_le_succ k))).1.integrable one_le_two]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let d1 : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1; have hd1 : Measurable d1 := by fun_prop
  have hind : IndepFun (fun ω ↦ d1 (X s ω i, X (nnrealDyadicNode n s t k.castSucc) ω i))
      (fun ω ↦ d1 (X (nnrealDyadicNode n s t k.castSucc) ω j,
        X (nnrealDyadicNode n s t k.succ) ω j)) P := (hindep.indepFun hij).comp
      (hd1.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
      (hd1.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  rw [hind.integral_fun_mul_eq_mul_integral (((hmeas _ i).sub (hmeas s i)).aestronglyMeasurable)
    (((hmeas _ j).sub (hmeas _ j)).aestronglyMeasurable),
    integral_sub ((hW j).integrable_eval _) ((hW j).integrable_eval _),
    (hW j).integral_eval, (hW j).integral_eval, sub_zero, mul_zero]

/-- **Centering of off-diagonal `RoughPath.dyadicLevyArea`**. -/
theorem integral_dyadicLevyArea_eq_zero (n : ℕ) (s t : ℝ≥0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, dyadicLevyArea n X s t ω i j ∂P = 0 := by
  have : IsProbabilityMeasure P := ((hW i).hasLaw_eval 0).isProbabilityMeasure
  rw [integral_congr_ae (.of_forall fun ω ↦ dyadicLevyArea_eq_sub_dyadicItoStepTwo n X s t ω i j),
    integral_const_mul,
    integral_sub ((memLp_dyadicItoStepTwo hW hindep n s t hij).integrable one_le_two)
      ((memLp_dyadicItoStepTwo hW hindep n s t hij.symm).integrable one_le_two),
    integral_dyadicItoStepTwo_eq_zero hW hmeas hindep n s t hij,
    integral_dyadicItoStepTwo_eq_zero hW hmeas hindep n s t hij.symm, sub_self, mul_zero]

/-- **Exact second moment of off-diagonal `RoughPath.dyadicItoStepTwo`** ($s \le t$, $i \ne j$). -/
theorem integral_sq_dyadicItoStepTwo (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicItoStepTwo n X s t ω i j) ^ 2 ∂P =
      ((1 - ((2 : ℝ) ^ n)⁻¹) / 2) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  simp only [dyadicItoStepTwo_apply]; have hmono := monotone_nnrealDyadicNode n s t
  have hterm (k : Fin (2 ^ n)) := memLp_two_mul_sub_of_ne hW hindep hij
    (le_nnrealDyadicNode n s t k.castSucc) (hmono (Fin.castSucc_le_succ k))
  rw [integral_finsetSum_sq_of_orthogonal Finset.univ (fun k _ ↦ (hterm k).1) fun k _ l _ hkl ↦ ?_]
  · rw [show ∑ k : Fin (2 ^ n), _ =
        ∑ k : Fin (2 ^ n), (((k : ℕ) : ℝ) * (((t : ℝ) - (s : ℝ)) / (2 : ℝ) ^ n) ^ 2) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [(hterm k).2, coe_nnrealDyadicNode_castSucc_sub n hst k,
          coe_nnrealDyadicNode_succ_sub n hst k]; ring, ← Finset.sum_mul, sum_fin_two_pow_cast]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero; field_simp [h2]
  · exact (lt_or_gt_of_ne hkl).elim
      (fun hlt ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inr <| Or.inr <| Or.inl
        ⟨hmono (Fin.castSucc_le_succ k), hmono (Fin.succ_le_castSucc_iff.mpr hlt),
         hmono (Fin.castSucc_le_succ l)⟩))
      (fun hgt ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inr <| Or.inr <| Or.inr
        ⟨hmono (Fin.castSucc_le_succ l), hmono (Fin.succ_le_castSucc_iff.mpr hgt),
         hmono (Fin.castSucc_le_succ k)⟩))

/-- **Exact $L^2(\mathbb{P})$ Cauchy difference for off-diagonal `RoughPath.dyadicItoStepTwo`**. -/
theorem integral_sq_dyadicItoStepTwo_sub {n m : ℕ} (hnm : n ≤ m) {s t : ℝ≥0} (hst : s ≤ t)
    {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicItoStepTwo m X s t ω i j - dyadicItoStepTwo n X s t ω i j) ^ 2 ∂P =
      ((((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹) / 2) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  let D (p : ℕ) (ω : Ω) := dyadicItoStepTwo (p + 1) X s t ω i j - dyadicItoStepTwo p X s t ω i j
  have htel (ω : Ω) : dyadicItoStepTwo m X s t ω i j - dyadicItoStepTwo n X s t ω i j =
      ∑ p ∈ Finset.Ico n m, D p ω := by
    simpa [D] using (Finset.sum_Ico_sub (fun p ↦ dyadicItoStepTwo p X s t ω i j) hnm).symm
  have hlt_zero {a b : ℕ} (hab : a < b) : ∫ ω, D a ω * D b ω ∂P = 0 := by
    rw [integral_congr_ae (.of_forall fun ω ↦ congrArg₂ (· * ·)
      (dyadicItoStepTwo_succ_sub a X s t ω i j) (dyadicItoStepTwo_succ_sub b X s t ω i j))]
    refine integral_finsetSum_mul_finsetSum_eq_zero Finset.univ Finset.univ
      (fun k _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep a hst hij k).1)
      (fun r _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep b hst hij r).1) fun k _ r _ ↦ ?_
    have ha := monotone_nnrealDyadicNode (a + 1) s t
    have hb := monotone_nnrealDyadicNode (b + 1) s t
    simp only [(nnrealDyadicNode_succ_even a s t k).symm,
      (nnrealDyadicNode_succ_even_add_two a s t k).symm,
      (nnrealDyadicNode_succ_even b s t r).symm, (nnrealDyadicNode_succ_even_add_two b s t r).symm]
    exact (nnrealDyadicNode_midpoint_separation hab s t k r).elim
      (fun hle ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inr <| Or.inr <| Or.inr
        ⟨hb (Fin.mk_le_mk.mpr (by omega)), hle, ha (Fin.mk_le_mk.mpr (by omega))⟩))
      (fun hge ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inl
        ⟨ha (Fin.mk_le_mk.mpr (by omega)), hge, hb (Fin.mk_le_mk.mpr (by omega))⟩))
  have hstep (p : ℕ) : ∫ ω, (D p ω) ^ 2 ∂P =
      ((-(((2 : ℝ) ^ (p + 1))⁻¹) - -(((2 : ℝ) ^ p)⁻¹)) * (((t : ℝ) - (s : ℝ)) ^ 2 / 2)) := by
    have hD_eq (ω : Ω) : (D p ω) ^ 2 = (∑ k : Fin (2 ^ p), itoMidpointTerm p X s t i j k ω) ^ 2 :=
      congrArg (· ^ 2) (dyadicItoStepTwo_succ_sub p X s t ω i j)
    rw [integral_congr_ae (.of_forall hD_eq), integral_finsetSum_sq_of_orthogonal Finset.univ
      (fun k _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep p hst hij k).1) fun k _ l _ hkl ↦ by
        have hm := monotone_nnrealDyadicNode (p + 1) s t
        simp only [itoMidpointTerm, (nnrealDyadicNode_succ_even p s t k).symm,
          (nnrealDyadicNode_succ_even_add_two p s t k).symm,
          (nnrealDyadicNode_succ_even p s t l).symm,
          (nnrealDyadicNode_succ_even_add_two p s t l).symm]
        exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hkl)).elim
          (fun _ ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inl
            ⟨hm (Fin.mk_le_mk.mpr (by omega)), hm (Fin.mk_le_mk.mpr (by omega)),
             hm (Fin.mk_le_mk.mpr (by omega))⟩))
          (fun _ ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inr <| Or.inl
            ⟨hm (Fin.mk_le_mk.mpr (by omega)), hm (Fin.mk_le_mk.mpr (by omega)),
             hm (Fin.mk_le_mk.mpr (by omega))⟩)),
      Finset.sum_congr rfl fun k _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep p hst hij k).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero; rw [pow_succ]; field_simp [h2]; ring
  have hD_mem (p : ℕ) (_ : p ∈ Finset.Ico n m) : MemLp (D p) 2 P :=
    (memLp_dyadicItoStepTwo hW hindep (p + 1) s t hij).sub
      (memLp_dyadicItoStepTwo hW hindep p s t hij)
  rw [integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ 2) (htel ω)),
    integral_finsetSum_sq_of_orthogonal (Finset.Ico n m) hD_mem
      (fun p _ q _ hpq ↦ (lt_or_gt_of_ne hpq).elim hlt_zero fun hgt ↦ by
        rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)]; exact hlt_zero hgt),
    Finset.sum_congr rfl fun p _ ↦ hstep p, ← Finset.sum_mul,
    Finset.sum_Ico_sub (fun p ↦ -(((2 : ℝ) ^ p)⁻¹)) hnm]; ring

/-- **Refinement $L^2(\mathbb{P})$-orthogonality for off-diagonal `RoughPath.dyadicItoStepTwo`**. -/
theorem integral_dyadicItoStepTwo_mul_sub_eq_zero {n m : ℕ} (hnm : n ≤ m) {s t : ℝ≥0} (hst : s ≤ t)
    {i j : ι} (hij : i ≠ j) : ∫ ω, dyadicItoStepTwo n X s t ω i j *
      (dyadicItoStepTwo m X s t ω i j - dyadicItoStepTwo n X s t ω i j) ∂P = 0 := by
  rw [integral_mul_sub_of_memLp (memLp_dyadicItoStepTwo hW hindep n s t hij)
      (memLp_dyadicItoStepTwo hW hindep m s t hij),
    integral_sq_dyadicItoStepTwo hW hmeas hindep m hst hij,
    integral_sq_dyadicItoStepTwo hW hmeas hindep n hst hij,
    integral_sq_dyadicItoStepTwo_sub hW hmeas hindep hnm hst hij]; ring

/-- **Transpose orthogonality of off-diagonal `RoughPath.dyadicItoStepTwo`** for $i \ne j$. -/
theorem integral_dyadicItoStepTwo_mul_swap_eq_zero (n : ℕ) (s t : ℝ≥0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, dyadicItoStepTwo n X s t ω i j * dyadicItoStepTwo n X s t ω j i ∂P = 0 := by
  simp only [dyadicItoStepTwo_apply]; have hmono := monotone_nnrealDyadicNode n s t
  refine integral_finsetSum_mul_finsetSum_eq_zero Finset.univ Finset.univ
    (fun k _ ↦ (memLp_two_mul_sub_of_ne hW hindep hij
      (le_nnrealDyadicNode n s t k.castSucc) (hmono (Fin.castSucc_le_succ k))).1)
    (fun l _ ↦ (memLp_two_mul_sub_of_ne hW hindep hij.symm
      (le_nnrealDyadicNode n s t l.castSucc) (hmono (Fin.castSucc_le_succ l))).1)
    fun k _ l _ ↦ (le_or_gt k l).elim
      (fun hkl ↦ integral_cross_swap_eq_zero hW hmeas hindep hij (Or.inl
        ⟨le_nnrealDyadicNode n s t k.castSucc, hmono (Fin.castSucc_le_castSucc_iff.mpr hkl),
         hmono (Fin.castSucc_le_succ l)⟩))
      (fun hlk ↦ integral_cross_swap_eq_zero hW hmeas hindep hij (Or.inr <| Or.inr <| Or.inr
        ⟨le_nnrealDyadicNode n s t l.castSucc,
         hmono (Fin.castSucc_le_castSucc_iff.mpr hlk.le), hmono (Fin.castSucc_le_succ k)⟩))

private lemma integral_diff_dyadicItoStepTwo_mul_swap_eq_zero {n m : ℕ} (hnm : n ≤ m)
    {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicItoStepTwo m X s t ω i j - dyadicItoStepTwo n X s t ω i j) *
      (dyadicItoStepTwo m X s t ω j i - dyadicItoStepTwo n X s t ω j i) ∂P = 0 := by
  let D (a b : ι) (p : ℕ) (ω : Ω) :=
    dyadicItoStepTwo (p + 1) X s t ω a b - dyadicItoStepTwo p X s t ω a b
  have htel (a b : ι) (ω : Ω) : dyadicItoStepTwo m X s t ω a b - dyadicItoStepTwo n X s t ω a b =
      ∑ p ∈ Finset.Ico n m, D a b p ω := by
    simpa [D] using (Finset.sum_Ico_sub (fun p ↦ dyadicItoStepTwo p X s t ω a b) hnm).symm
  have hlt {a b : ι} (hab : a ≠ b) {p q : ℕ} (hpq : p < q) (k : Fin (2 ^ p)) (r : Fin (2 ^ q)) :
      ∫ ω, itoMidpointTerm p X s t a b k ω * itoMidpointTerm q X s t b a r ω ∂P = 0 := by
    have hp := monotone_nnrealDyadicNode (p + 1) s t
    have hq := monotone_nnrealDyadicNode (q + 1) s t
    simp only [itoMidpointTerm, (nnrealDyadicNode_succ_even p s t k).symm,
      (nnrealDyadicNode_succ_even_add_two p s t k).symm,
      (nnrealDyadicNode_succ_even q s t r).symm, (nnrealDyadicNode_succ_even_add_two q s t r).symm]
    exact (nnrealDyadicNode_midpoint_separation hpq s t k r).elim
      (fun hle ↦ integral_cross_swap_eq_zero hW hmeas hindep hab (Or.inr <| Or.inr <| Or.inr
        ⟨hq (Fin.mk_le_mk.mpr (by omega)), (hq (Fin.mk_le_mk.mpr (by omega))).trans hle,
         hp (Fin.mk_le_mk.mpr (by omega))⟩))
      (fun hge ↦ integral_cross_swap_eq_zero hW hmeas hindep hab (Or.inl
        ⟨hp (Fin.mk_le_mk.mpr (by omega)), hge.trans (hq (Fin.mk_le_mk.mpr (by omega))),
         hq (Fin.mk_le_mk.mpr (by omega))⟩))
  rw [integral_congr_ae (.of_forall fun ω ↦ congrArg₂ (· * ·) (htel i j ω) (htel j i ω))]
  refine integral_finsetSum_mul_finsetSum_eq_zero (Finset.Ico n m) (Finset.Ico n m)
    (fun p _ ↦ (memLp_dyadicItoStepTwo hW hindep (p + 1) s t hij).sub
      (memLp_dyadicItoStepTwo hW hindep p s t hij))
    (fun q _ ↦ (memLp_dyadicItoStepTwo hW hindep (q + 1) s t hij.symm).sub
      (memLp_dyadicItoStepTwo hW hindep q s t hij.symm)) fun p _ q _ ↦ ?_
  rw [integral_congr_ae (.of_forall fun ω ↦ congrArg₂ (· * ·)
    (dyadicItoStepTwo_succ_sub p X s t ω i j) (dyadicItoStepTwo_succ_sub q X s t ω j i))]
  refine integral_finsetSum_mul_finsetSum_eq_zero Finset.univ Finset.univ
    (fun k _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep p hst hij k).1)
    (fun r _ ↦ (memLp_and_sq_itoMidpointTerm hW hindep q hst hij.symm r).1) fun k _ r _ ↦ ?_
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact hlt hij hpq k r
  · have hp := monotone_nnrealDyadicNode (p + 1) s t
    simp only [(nnrealDyadicNode_succ_even p s t k).symm,
      (nnrealDyadicNode_succ_even_add_two p s t k).symm,
      (nnrealDyadicNode_succ_even p s t r).symm, (nnrealDyadicNode_succ_even_add_two p s t r).symm]
    exact (le_or_gt k.1 r.1).elim
      (fun _ ↦ integral_cross_swap_eq_zero hW hmeas hindep hij (Or.inl
        ⟨hp (Fin.mk_le_mk.mpr (by omega)), hp (Fin.mk_le_mk.mpr (by omega)),
         hp (Fin.mk_le_mk.mpr (by omega))⟩))
      (fun _ ↦ integral_cross_swap_eq_zero hW hmeas hindep hij (Or.inr <| Or.inl
        ⟨hp (Fin.mk_le_mk.mpr (by omega)), hp (Fin.mk_le_mk.mpr (by omega)),
         hp (Fin.mk_le_mk.mpr (by omega))⟩))
  · rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)]; exact hlt hij.symm hqp r k

/-- **Exact second moment of off-diagonal `RoughPath.dyadicLevyArea`** ($s \le t$, $i \ne j$). -/
theorem integral_sq_dyadicLevyArea (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicLevyArea n X s t ω i j) ^ 2 ∂P =
      ((1 - ((2 : ℝ) ^ n)⁻¹) / 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  rw [integral_congr_ae (.of_forall fun ω ↦ show (dyadicLevyArea n X s t ω i j) ^ 2 =
      (1 / 4 : ℝ) * ((dyadicItoStepTwo n X s t ω i j) ^ 2 + (dyadicItoStepTwo n X s t ω j i) ^ 2 +
        (-2) * (dyadicItoStepTwo n X s t ω i j * dyadicItoStepTwo n X s t ω j i)) by
    rw [dyadicLevyArea_eq_sub_dyadicItoStepTwo]; ring), integral_const_mul,
    integral_sq_add_two_mul (memLp_dyadicItoStepTwo hW hindep n s t hij)
      (memLp_dyadicItoStepTwo hW hindep n s t hij.symm) (-2),
    integral_sq_dyadicItoStepTwo hW hmeas hindep n hst hij,
    integral_sq_dyadicItoStepTwo hW hmeas hindep n hst hij.symm,
    integral_dyadicItoStepTwo_mul_swap_eq_zero hW hmeas hindep n s t hij]; ring

/-- **Exact $L^2(\mathbb{P})$ Cauchy difference for off-diagonal `RoughPath.dyadicLevyArea`**. -/
theorem integral_sq_dyadicLevyArea_sub {n m : ℕ} (hnm : n ≤ m) {s t : ℝ≥0} (hst : s ≤ t)
    {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicLevyArea m X s t ω i j - dyadicLevyArea n X s t ω i j) ^ 2 ∂P =
      ((((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹) / 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  let U := fun ω ↦ dyadicItoStepTwo m X s t ω i j - dyadicItoStepTwo n X s t ω i j
  let V := fun ω ↦ dyadicItoStepTwo m X s t ω j i - dyadicItoStepTwo n X s t ω j i
  have hU : MemLp U 2 P :=
    (memLp_dyadicItoStepTwo hW hindep m s t hij).sub (memLp_dyadicItoStepTwo hW hindep n s t hij)
  have hV : MemLp V 2 P := (memLp_dyadicItoStepTwo hW hindep m s t hij.symm).sub
    (memLp_dyadicItoStepTwo hW hindep n s t hij.symm)
  rw [integral_congr_ae (.of_forall fun ω ↦ show _ =
      (1 / 4 : ℝ) * ((U ω) ^ 2 + (V ω) ^ 2 + (-2) * (U ω * V ω)) by
    dsimp only [U, V]; rw [dyadicLevyArea_eq_sub_dyadicItoStepTwo,
      dyadicLevyArea_eq_sub_dyadicItoStepTwo]; ring), integral_const_mul,
    integral_sq_add_two_mul hU hV (-2),
    integral_sq_dyadicItoStepTwo_sub hW hmeas hindep hnm hst hij,
    integral_sq_dyadicItoStepTwo_sub hW hmeas hindep hnm hst hij.symm,
    integral_diff_dyadicItoStepTwo_mul_swap_eq_zero hW hmeas hindep hnm hst hij]; ring

/-- **Refinement $L^2(\mathbb{P})$-orthogonality for off-diagonal `RoughPath.dyadicLevyArea`**. -/
theorem integral_dyadicLevyArea_mul_sub_eq_zero {n m : ℕ} (hnm : n ≤ m) {s t : ℝ≥0} (hst : s ≤ t)
    {i j : ι} (hij : i ≠ j) : ∫ ω, dyadicLevyArea n X s t ω i j *
      (dyadicLevyArea m X s t ω i j - dyadicLevyArea n X s t ω i j) ∂P = 0 := by
  rw [integral_mul_sub_of_memLp (memLp_dyadicLevyArea hW hindep n s t hij)
      (memLp_dyadicLevyArea hW hindep m s t hij),
    integral_sq_dyadicLevyArea hW hmeas hindep m hst hij,
    integral_sq_dyadicLevyArea hW hmeas hindep n hst hij,
    integral_sq_dyadicLevyArea_sub hW hmeas hindep hnm hst hij]; ring

private lemma exists_itoOffDiagStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∃ L : Lp ℝ 2 P, Tendsto (fun n ↦ (memLp_dyadicItoStepTwo hW hindep n s t hij).toLp
      (fun ω ↦ dyadicItoStepTwo n X s t ω i j)) atTop (𝓝 L) ∧
      ‖L‖ ^ 2 = (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 :=
  exists_lp_limit_of_cauchy (fun n ↦ memLp_dyadicItoStepTwo hW hindep n s t hij) (by positivity)
    (fun n ↦ by rw [integral_sq_dyadicItoStepTwo hW hmeas hindep n hst hij]; ring)
    (fun n m hnm ↦ by rw [integral_sq_dyadicItoStepTwo_sub hW hmeas hindep hnm hst hij]; ring)

/-- **Limiting off-diagonal Itô step-two element in `Lp ℝ 2 P`**. -/
noncomputable def itoOffDiagStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    Lp ℝ 2 P := (exists_itoOffDiagStepTwoLp hW hmeas hindep hst hij).choose

/-- **$L^2(\mathbb{P})$ convergence of off-diagonal `RoughPath.dyadicItoStepTwo`**. -/
theorem tendsto_toLp_dyadicItoStepTwo {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n ↦ (memLp_dyadicItoStepTwo hW hindep n s t hij).toLp
      (fun ω ↦ dyadicItoStepTwo n X s t ω i j)) atTop
      (𝓝 (itoOffDiagStepTwoLp hW hmeas hindep hst hij)) :=
  (exists_itoOffDiagStepTwoLp hW hmeas hindep hst hij).choose_spec.1

/-- **Exact squared $L^2(\mathbb{P})$ norm of `RoughPath.itoOffDiagStepTwoLp`**. -/
theorem norm_sq_itoOffDiagStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ‖itoOffDiagStepTwoLp hW hmeas hindep hst hij‖ ^ 2 = (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 :=
  (exists_itoOffDiagStepTwoLp hW hmeas hindep hst hij).choose_spec.2

/-- **Exact $L^2(\mathbb{P})$ norm of `RoughPath.itoOffDiagStepTwoLp`**. -/
@[simp] theorem norm_itoOffDiagStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ‖itoOffDiagStepTwoLp hW hmeas hindep hst hij‖ = ((t : ℝ) - (s : ℝ)) / √2 := by
  have hsq := norm_sq_itoOffDiagStepTwoLp hW hmeas hindep hst hij
  rw [show (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 = (((t : ℝ) - (s : ℝ)) / √2) ^ 2 by
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring] at hsq
  rwa [sq_eq_sq₀ (norm_nonneg _)
    (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) (Real.sqrt_nonneg 2))] at hsq

private lemma exists_levyAreaOffDiagLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∃ L : Lp ℝ 2 P, Tendsto (fun n ↦ (memLp_dyadicLevyArea hW hindep n s t hij).toLp
      (fun ω ↦ dyadicLevyArea n X s t ω i j)) atTop (𝓝 L) ∧
      ‖L‖ ^ 2 = (1 / 4 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 :=
  exists_lp_limit_of_cauchy (fun n ↦ memLp_dyadicLevyArea hW hindep n s t hij) (by positivity)
    (fun n ↦ by rw [integral_sq_dyadicLevyArea hW hmeas hindep n hst hij]; ring)
    (fun n m hnm ↦ by rw [integral_sq_dyadicLevyArea_sub hW hmeas hindep hnm hst hij]; ring)

/-- **Limiting off-diagonal Brownian Lévy area in `Lp ℝ 2 P`**. -/
noncomputable def levyAreaOffDiagLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    Lp ℝ 2 P := (exists_levyAreaOffDiagLp hW hmeas hindep hst hij).choose

/-- **$L^2(\mathbb{P})$ convergence of off-diagonal `RoughPath.dyadicLevyArea`**. -/
theorem tendsto_toLp_dyadicLevyArea {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n ↦ (memLp_dyadicLevyArea hW hindep n s t hij).toLp
      (fun ω ↦ dyadicLevyArea n X s t ω i j)) atTop
      (𝓝 (levyAreaOffDiagLp hW hmeas hindep hst hij)) :=
  (exists_levyAreaOffDiagLp hW hmeas hindep hst hij).choose_spec.1

/-- **Exact squared $L^2(\mathbb{P})$ norm of `RoughPath.levyAreaOffDiagLp`**. -/
theorem norm_sq_levyAreaOffDiagLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ‖levyAreaOffDiagLp hW hmeas hindep hst hij‖ ^ 2 = (1 / 4 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 :=
  (exists_levyAreaOffDiagLp hW hmeas hindep hst hij).choose_spec.2

/-- **Exact $L^2(\mathbb{P})$ norm of `RoughPath.levyAreaOffDiagLp`**. -/
@[simp] theorem norm_levyAreaOffDiagLp {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ‖levyAreaOffDiagLp hW hmeas hindep hst hij‖ = ((t : ℝ) - (s : ℝ)) / 2 := by
  have hsq := norm_sq_levyAreaOffDiagLp hW hmeas hindep hst hij
  rw [show (1 / 4 : ℝ) * ((t : ℝ) - (s : ℝ)) ^ 2 = (((t : ℝ) - (s : ℝ)) / 2) ^ 2 by ring] at hsq
  rwa [sq_eq_sq₀ (norm_nonneg _)
    (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) zero_le_two)] at hsq

/-- **Wong–Zakai off-diagonal mean-square covariation error** for $s \le t$ and $i \ne j$. -/
theorem integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_offDiag (n : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    ∫ ω, (dyadicStratStepTwo n X s t ω i j - dyadicItoStepTwo n X s t ω i j) ^ 2 ∂P =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have hmono := monotone_nnrealDyadicNode n s t
  let Z (k : Fin (2 ^ n)) (ω : Ω) :=
    (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i) *
      (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j)
  have hZ (k : Fin (2 ^ n)) := memLp_two_mul_sub_of_ne hW hindep hij
    (hmono (Fin.castSucc_le_succ k)) (hmono (Fin.castSucc_le_succ k))
  rw [integral_congr_ae (.of_forall fun ω ↦ show _ = (1 / 4 : ℝ) * (∑ k : Fin (2 ^ n), Z k ω) ^ 2 by
      dsimp only [Z]; rw [dyadicStratStepTwo_sub_dyadicItoStepTwo]; ring), integral_const_mul,
    integral_finsetSum_sq_of_orthogonal Finset.univ (fun k _ ↦ (hZ k).1) fun k _ l _ hkl ↦
      (lt_or_gt_of_ne hkl).elim
        (fun hlt ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inl
          ⟨hmono (Fin.castSucc_le_succ k), hmono (Fin.succ_le_castSucc_iff.mpr hlt),
           hmono (Fin.castSucc_le_succ l)⟩))
        (fun hgt ↦ integral_cross_rect_eq_zero hW hmeas hindep hij (Or.inr <| Or.inl
          ⟨hmono (Fin.castSucc_le_succ l), hmono (Fin.succ_le_castSucc_iff.mpr hgt),
           hmono (Fin.castSucc_le_succ k)⟩)),
    Finset.sum_congr rfl fun k _ ↦ by rw [(hZ k).2, coe_nnrealDyadicNode_succ_sub n hst k, ← sq]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero; field_simp [h2]

/-- **Unified Wong–Zakai mean-square covariation error** across all $(i, j)$ for $s \le t$. -/
theorem integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (i j : ι) : ∫ ω, (dyadicStratStepTwo n X s t ω i j - dyadicItoStepTwo n X s t ω i j -
        (by classical exact if i = j then (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) else 0)) ^ 2 ∂P =
      (by classical exact if i = j then (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2
        else (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2) := by classical
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_diag hW n hst i
  · simp only [hij, ↓reduceIte, sub_zero]
    exact integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_offDiag hW hmeas hindep n hst hij

/-- **Wong–Zakai off-diagonal Stratonovich $L^2(\mathbb{P})$ convergence** ($s \le t$). -/
theorem tendsto_toLp_dyadicStratStepTwo_offDiag {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n ↦ (memLp_dyadicStratStepTwo_all hW n s t i j).toLp
      (fun ω ↦ dyadicStratStepTwo n X s t ω i j)) atTop
      (𝓝 (itoOffDiagStepTwoLp hW hmeas hindep hst hij)) := by
  let u := fun n ↦ (memLp_dyadicItoStepTwo hW hindep n s t hij).toLp
    (fun ω ↦ dyadicItoStepTwo n X s t ω i j)
  let v := fun n ↦ (memLp_dyadicStratStepTwo_all hW n s t i j).toLp
    (fun ω ↦ dyadicStratStepTwo n X s t ω i j)
  have hdiff : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have heq (n : ℕ) : ‖v n - u n‖ ^ 2 =
        (1 / 4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ((t : ℝ) - (s : ℝ)) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_sq_dyadicStratStepTwo_sub_dyadicItoStepTwo_offDiag hW hmeas hindep n hst hij]
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_sub (v n) (u n),
        (memLp_dyadicStratStepTwo_all hW n s t i j).coeFn_toLp,
        (memLp_dyadicItoStepTwo hW hindep n s t hij).coeFn_toLp] with _ hsub hv hu
      rw [hsub, Pi.sub_apply, hv, hu, Real.norm_eq_abs, sq_abs]
    have hsq : Tendsto (fun n ↦ ‖v n - u n‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [heq]
      simpa using (tendsto_inv_two_pow.const_mul (1 / 4 : ℝ)).mul_const (((t : ℝ) - (s : ℝ)) ^ 2)
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [u, v, add_sub_cancel, add_zero] using
    (tendsto_toLp_dyadicItoStepTwo hW hmeas hindep hst hij).add hdiff

/-- **Limiting entrywise Itô step-two element in `Lp ℝ 2 P`** across all $(i, j)$ for $s \le t$. -/
noncomputable def itoStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) (i j : ι) : Lp ℝ 2 P := by classical
  exact if hij : i = j then (memLp_itoDiag hW s t i).toLp
      (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))
    else itoOffDiagStepTwoLp hW hmeas hindep hst hij

/-- **Limiting entrywise Stratonovich step-two element in `Lp ℝ 2 P`** across all $(i, j)$. -/
noncomputable def stratStepTwoLp {s t : ℝ≥0} (hst : s ≤ t) (i j : ι) : Lp ℝ 2 P := by classical
  exact if hij : i = j then
      (memLp_stratDiag hW s t i).toLp (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2)
    else itoOffDiagStepTwoLp hW hmeas hindep hst hij

/-- Off-diagonal agreement of `RoughPath.itoStepTwoLp` with `RoughPath.itoOffDiagStepTwoLp`. -/
theorem itoStepTwoLp_of_ne {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    itoStepTwoLp hW hmeas hindep hst i j = itoOffDiagStepTwoLp hW hmeas hindep hst hij := by
  classical
  dsimp only [itoStepTwoLp]; simp only [hij, ↓reduceDIte]

/-- Off-diagonal agreement of `RoughPath.stratStepTwoLp` with `RoughPath.itoOffDiagStepTwoLp`. -/
theorem stratStepTwoLp_of_ne {s t : ℝ≥0} (hst : s ≤ t) {i j : ι} (hij : i ≠ j) :
    stratStepTwoLp hW hmeas hindep hst i j = itoOffDiagStepTwoLp hW hmeas hindep hst hij := by
  classical
  dsimp only [stratStepTwoLp]; simp only [hij, ↓reduceDIte]

/-- Diagonal almost-everywhere characterization of `RoughPath.itoStepTwoLp`. -/
theorem coeFn_itoStepTwoLp_diag {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    (itoStepTwoLp hW hmeas hindep hst i i : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  classical
  have heq : itoStepTwoLp hW hmeas hindep hst i i = (memLp_itoDiag hW s t i).toLp
      (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    dsimp only [itoStepTwoLp]; simp only [↓reduceDIte]
  rw [heq]; exact (memLp_itoDiag hW s t i).coeFn_toLp

/-- Diagonal almost-everywhere characterization of `RoughPath.stratStepTwoLp`. -/
theorem coeFn_stratStepTwoLp_diag {s t : ℝ≥0} (hst : s ≤ t) (i : ι) :
    (stratStepTwoLp hW hmeas hindep hst i i : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 := by classical
  have heq : stratStepTwoLp hW hmeas hindep hst i i =
      (memLp_stratDiag hW s t i).toLp (fun ω ↦ (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2) := by
    dsimp only [stratStepTwoLp]; simp only [↓reduceDIte]
  rw [heq]; exact (memLp_stratDiag hW s t i).coeFn_toLp

/-- **Entrywise Itô $L^2(\mathbb{P})$ convergence** across all $(i, j)$ for $s \le t$. -/
theorem tendsto_toLp_dyadicItoStepTwo_all {s t : ℝ≥0} (hst : s ≤ t) (i j : ι) :
    Tendsto (fun n ↦ (memLp_dyadicItoStepTwo_all hW n s t i j).toLp
      (fun ω ↦ dyadicItoStepTwo n X s t ω i j)) atTop
      (𝓝 (itoStepTwoLp hW hmeas hindep hst i j)) := by classical
  by_cases hij : i = j
  · subst hij; rw [tendsto_iff_norm_sub_tendsto_zero]
    let lim := itoStepTwoLp hW hmeas hindep hst i i
    have heq (n : ℕ) : ‖(memLp_dyadicItoStepTwo_all hW n s t i i).toLp
          (fun ω ↦ dyadicItoStepTwo n X s t ω i i) - lim‖ ^ 2 =
        ∫ ω, (dyadicItoStepTwo n X s t ω i i -
          ((1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 - (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))) ^ 2 ∂P := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_dyadicItoStepTwo_all hW n s t i i).toLp
          (fun ω ↦ dyadicItoStepTwo n X s t ω i i)) lim,
        (memLp_dyadicItoStepTwo_all hW n s t i i).coeFn_toLp,
        coeFn_itoStepTwoLp_diag hW hmeas hindep hst i] with _ hsub hu hl
      rw [hsub, Pi.sub_apply, hu, hl, Real.norm_eq_abs, sq_abs]
    have hsq : Tendsto (fun n ↦ ‖(memLp_dyadicItoStepTwo_all hW n s t i i).toLp
          (fun ω ↦ dyadicItoStepTwo n X s t ω i i) - lim‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_integral_sq_dyadicItoStepTwo_diag hW hst i).congr fun n ↦ (heq n).symm
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  · exact itoStepTwoLp_of_ne hW hmeas hindep hst hij ▸
      tendsto_toLp_dyadicItoStepTwo hW hmeas hindep hst hij

/-- **Entrywise Wong–Zakai Stratonovich $L^2(\mathbb{P})$ convergence** across all $(i, j)$. -/
theorem tendsto_toLp_dyadicStratStepTwo_all {s t : ℝ≥0} (hst : s ≤ t) (i j : ι) :
    Tendsto (fun n ↦ (memLp_dyadicStratStepTwo_all hW n s t i j).toLp
      (fun ω ↦ dyadicStratStepTwo n X s t ω i j)) atTop
      (𝓝 (stratStepTwoLp hW hmeas hindep hst i j)) := by classical
  by_cases hij : i = j
  · subst hij; have hconst (n : ℕ) : (memLp_dyadicStratStepTwo_all hW n s t i i).toLp
        (fun ω ↦ dyadicStratStepTwo n X s t ω i i) = stratStepTwoLp hW hmeas hindep hst i i := by
      apply Lp.ext; filter_upwards [(memLp_dyadicStratStepTwo_all hW n s t i i).coeFn_toLp,
        coeFn_stratStepTwoLp_diag hW hmeas hindep hst i] with ω hn hl
      rw [hn, hl, dyadicStratStepTwo_diag n X hst ω i]
    simp_rw [hconst]; exact tendsto_const_nhds
  · rw [stratStepTwoLp_of_ne hW hmeas hindep hst hij]
    exact tendsto_toLp_dyadicStratStepTwo_offDiag hW hmeas hindep hst hij

/-- **Wong–Zakai Stratonovich–Itô drift identity in `Lp ℝ 2 P`** across all $(i, j)$ for $s \le t$:
$\mathbb{W}^{\mathrm{Strat}}_{i j}(s, t) = \mathbb{W}^{\mathrm{It\hat{o}}}_{i j}(s, t) +
\frac{1}{2}(t - s)\,\delta_{i j}$. -/
theorem stratStepTwoLp_eq_itoStepTwoLp_add_drift [IsProbabilityMeasure P] {s t : ℝ≥0} (hst : s ≤ t)
    (i j : ι) : stratStepTwoLp hW hmeas hindep hst i j = itoStepTwoLp hW hmeas hindep hst i j +
      MeasureTheory.Lp.const 2 P
        (by classical exact if i = j then (1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)) else 0) := by classical
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; apply Lp.ext
    filter_upwards [coeFn_stratStepTwoLp_diag hW hmeas hindep hst i,
      Lp.coeFn_add (itoStepTwoLp hW hmeas hindep hst i i)
        (MeasureTheory.Lp.const 2 P ((1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))),
      coeFn_itoStepTwoLp_diag hW hmeas hindep hst i,
      MeasureTheory.Lp.coeFn_const 2 P ((1 / 2 : ℝ) * ((t : ℝ) - (s : ℝ)))] with _ hs hadd hi hc
    rw [hs, hadd, Pi.add_apply, hi, hc, Function.const_apply, sub_add_cancel]
  · simp only [hij, ↓reduceIte, map_zero, add_zero]
    rw [stratStepTwoLp_of_ne hW hmeas hindep hst hij, itoStepTwoLp_of_ne hW hmeas hindep hst hij]
end MeasIndep
end PreBrownian
end BrownianL2
section ActiveWitness
private lemma hasLaw_gaussianReal_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Lp ℝ 2 P} {G : Lp ℝ 2 P}
    {v : ℕ → ℝ≥0} {v₀ : ℝ≥0} (hF : ∀ n, HasLaw (F n : Ω → ℝ) (gaussianReal 0 (v n)) P)
    (hv : Tendsto v atTop (𝓝 v₀)) (hlim : Tendsto F atTop (𝓝 G)) :
    HasLaw (G : Ω → ℝ) (gaussianReal 0 v₀) P := by
  have hd := (tendstoInMeasure_of_tendsto_Lp hlim).tendstoInDistribution fun n ↦ (hF n).aemeasurable
  have h1 : Tendsto (fun n ↦ (gaussianReal 0 (v n)).toProbabilityMeasure) atTop _ :=
    hd.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp [(hF n).map_eq])
  have h2 : Tendsto (fun n ↦ (gaussianReal 0 (v n)).toProbabilityMeasure) atTop
      (𝓝 ((gaussianReal 0 v₀).toProbabilityMeasure)) :=
    ((continuous_const.gaussianReal continuous_id).tendsto v₀).comp hv
  exact ⟨(Lp.stronglyMeasurable G).aemeasurable, by
    simpa using congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 h2)⟩

private noncomputable abbrev stdGaussSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private lemma hasLaw_eval_stdGaussSeqMeasure (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) stdGaussSeqMeasure :=
  ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩

private noncomputable def stdGaussCoordL2 (n : ℕ) : Lp ℝ 2 stdGaussSeqMeasure :=
  (hasLaw_eval_stdGaussSeqMeasure n).hasGaussianLaw.memLp_two.toLp fun ω ↦ ω n

private lemma coeFn_stdGaussCoordL2 (n : ℕ) :
    (stdGaussCoordL2 n : (ℕ → ℝ) → ℝ) =ᵐ[stdGaussSeqMeasure] fun ω ↦ ω n :=
  (hasLaw_eval_stdGaussSeqMeasure n).hasGaussianLaw.memLp_two.coeFn_toLp

private lemma orthonormal_stdGaussCoordL2 : Orthonormal ℝ stdGaussCoordL2 := by
  rw [orthonormal_iff_ite]; intro i j; rw [L2.inner_def]
  have hc : ∫ ω, inner ℝ (stdGaussCoordL2 i ω) (stdGaussCoordL2 j ω) ∂stdGaussSeqMeasure =
      ∫ ω, ω i * ω j ∂stdGaussSeqMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_stdGaussCoordL2 i, coeFn_stdGaussCoordL2 j] with _ hi hj
    simp [hi, hj, mul_comm]
  rw [hc]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsq : (fun ω : ℕ → ℝ ↦ ω i * ω i) = (fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ ω i := by ext; simp [sq]
    rw [hsq, (hasLaw_eval_stdGaussSeqMeasure i).integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ((TauCeti.Probability.iIndepFun_eval_infinitePi
        _).indepFun hij).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      (hasLaw_eval_stdGaussSeqMeasure i).integral_eq, integral_id_gaussianReal, zero_mul]

private noncomputable def wienerChaosMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 stdGaussSeqMeasure :=
  orthonormal_stdGaussCoordL2.orthogonalFamily.linearIsometry.comp
    (hermiteHilbertBasis ℝ).repr.toLinearIsometry

private lemma hasLaw_wienerChaosMap (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (wienerChaosMap f : (ℕ → ℝ) → ℝ) (gaussianReal 0 (‖f‖ ^ 2).toNNReal)
      stdGaussSeqMeasure := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := (hermiteHilbertBasis ℝ).repr f
  have hv_sum : HasSum (fun n : ℕ ↦ (c n) ^ 2) (‖f‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) two_pos c; rw [(hermiteHilbertBasis ℝ).repr.norm_map f] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let v (N : ℕ) : ℝ≥0 := (∑ n ∈ Finset.range N, (c n) ^ 2).toNNReal
  refine hasLaw_gaussianReal_of_tendsto_L2 (v := v) (fun N ↦ ?_)
    ((continuous_real_toNNReal.tendsto _).comp hv_sum.tendsto_sum_nat)
    (orthonormal_stdGaussCoordL2.orthogonalFamily.hasSum_linearIsometry c).tendsto_sum_nat
  let raw (ω : ℕ → ℝ) : ℝ := ∑ i : Fin N, c i * ω i
  have hae : ((∑ n ∈ Finset.range N, c n • stdGaussCoordL2 n : Lp ℝ 2 stdGaussSeqMeasure) :
      (ℕ → ℝ) → ℝ) =ᵐ[stdGaussSeqMeasure] raw := by
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ c n • stdGaussCoordL2 n) N]
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ((c i • stdGaussCoordL2 i : Lp ℝ 2 stdGaussSeqMeasure) : (ℕ → ℝ) → ℝ) =ᵐ[stdGaussSeqMeasure]
          fun ω : ℕ → ℝ ↦ c i * ω i := fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (stdGaussCoordL2 i), coeFn_stdGaussCoordL2 i] with _ hs hc
      simp [hs, hc]
    exact (Lp.coeFn_finsetSum Finset.univ (fun i : Fin N ↦ c i • stdGaussCoordL2 i)).trans
      ((eventuallyEq_sum ht).trans (.of_forall fun _ ↦ by simp [raw]))
  have hind : iIndepFun (fun i : Fin N ↦ fun ω : ℕ → ℝ ↦ c i * ω i) stdGaussSeqMeasure :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).precomp
      (Fin.val_injective (n := N))).comp (fun i : Fin N ↦ fun x : ℝ ↦ c i * x) (fun _ ↦ by fun_prop)
  have hg (i : Fin N) : HasGaussianLaw (fun ω : ℕ → ℝ ↦ c i * ω i) stdGaussSeqMeasure :=
    (hasLaw_eval_stdGaussSeqMeasure i).hasGaussianLaw.fun_smul (c i)
  have hraw : HasGaussianLaw raw stdGaussSeqMeasure := (hind.hasGaussianLaw hg).fun_sum
  have hmean : stdGaussSeqMeasure[raw] = 0 :=
    (integral_finsetSum _ fun i _ ↦ (hg i).integrable).trans <| Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, (hasLaw_eval_stdGaussSeqMeasure i).integral_eq,
        integral_id_gaussianReal, mul_zero]
  have hvar : Var[raw; stdGaussSeqMeasure].toNNReal = v N := congrArg Real.toNNReal <| by
    rw [show raw = ∑ i : Fin N, fun ω : ℕ → ℝ ↦ c i * ω i by ext; simp [raw],
      IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ (hg i).memLp_two)
        (fun _ _ _ _ hij ↦ hind.indepFun hij), ← Fin.sum_univ_eq_sum_range (fun n ↦ (c n) ^ 2) N]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [variance_const_mul, (hasLaw_eval_stdGaussSeqMeasure i).variance_eq,
        variance_id_gaussianReal, NNReal.coe_one, mul_one]
  exact (HasLaw.mk (by rw [hraw.map_eq_gaussianReal, hmean, hvar])
    (aemeasurable := hraw.aemeasurable)).congr hae

private lemma volume_Ioc_ne_top (t : ℝ≥0) : (volume : Measure ℝ) (Ioc (0 : ℝ) t) ≠ ∞ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private noncomputable def indIocLp (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ioc (volume_Ioc_ne_top t) (1 : ℝ)

private lemma isPreBrownianReal_wienerChaos :
    IsPreBrownianReal (fun t ω ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) ω)
      stdGaussSeqMeasure := by
  have hgp : IsGaussianProcess (fun t ω ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) ω)
      stdGaussSeqMeasure := ⟨fun J ↦ by
    have hm : Measurable (fun ω : ℕ → ℝ ↦
        J.restrict fun t ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) ω) :=
      Measurable.of_eval fun t ↦ (Lp.stronglyMeasurable (wienerChaosMap (indIocLp t))).measurable
    refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L ↦ ?_⟩; classical
    let g : Lp ℝ 2 (volume : Measure ℝ) := ∑ t : J, L (Pi.single t 1) • indIocLp t
    have hae : (L ∘ fun ω : ℕ → ℝ ↦
          J.restrict fun t ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) ω)
        =ᵐ[stdGaussSeqMeasure] (wienerChaosMap g : (ℕ → ℝ) → ℝ) := by
      rw [show wienerChaosMap g = ∑ t : J, L (Pi.single t 1) • wienerChaosMap (indIocLp t) by
        simp [g, map_sum, map_smul]]
      refine ((Lp.coeFn_finsetSum Finset.univ
        (fun t : J ↦ L (Pi.single t 1) • wienerChaosMap (indIocLp t))).trans ?_).symm
      refine (eventuallyEq_sum fun t _ ↦ Lp.coeFn_smul (L (Pi.single t 1))
        (wienerChaosMap (indIocLp t))).trans (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let x : J → ℝ := J.restrict fun t ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) ω
      change ∑ t : J, L (Pi.single t 1) * x t = L x
      conv_rhs => rw [show x = ∑ t : J, x t • Pi.single t (1 : ℝ) by
        ext; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [Measure.map_map (by fun_prop) hm, Measure.map_congr hae, (hasLaw_wienerChaosMap g).map_eq]
    infer_instance⟩
  refine hgp.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · rw [(hasLaw_wienerChaosMap (indIocLp t)).integral_eq, integral_id_gaussianReal]
  · rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
      (hasLaw_wienerChaosMap (indIocLp s)).integral_eq,
      (hasLaw_wienerChaosMap (indIocLp t)).integral_eq, integral_id_gaussianReal, zero_mul,
      sub_zero]
    have hi : ∫ ω, ((wienerChaosMap (indIocLp s) : (ℕ → ℝ) → ℝ) *
        (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ)) ω ∂stdGaussSeqMeasure =
        inner ℝ (wienerChaosMap (indIocLp s)) (wienerChaosMap (indIocLp t)) := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
    rw [hi, wienerChaosMap.inner_map_map, indIocLp, indIocLp,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
        (volume_Ioc_ne_top s) (volume_Ioc_ne_top t),
      Set.Ioc_inter_Ioc, max_self, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (le_min s.coe_nonneg t.coe_nonneg),
      min_eq_left (NNReal.coe_le_coe.mpr hst)]

/-- **Active non-vacuity witness**: a measurable two-dimensional independent pre-Brownian process
whose level-$1$ planar Lévy area on $[0, 1]$ has second moment $\frac{1}{8}$. -/
theorem exists_two_dim_independent_preBrownian_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (X : ℝ≥0 → Ω → Fin 2 → ℝ),
      (∀ i : Fin 2, @IsPreBrownianReal Ω mΩ (fun t ω ↦ X t ω i) P) ∧
      (∀ t (i : Fin 2), @Measurable Ω ℝ mΩ _ (fun ω ↦ X t ω i)) ∧
      @iIndepFun Ω (Fin 2) mΩ _ _ (fun i ω t ↦ X t ω i) P ∧
      ∫ ω, (dyadicLevyArea 1 X 0 1 ω 0 1) ^ 2 ∂P = 1 / 8 := by
  let P₂ : Measure (Fin 2 → ℕ → ℝ) := Measure.infinitePi fun _ : Fin 2 ↦ stdGaussSeqMeasure
  let X₂ : ℝ≥0 → (Fin 2 → ℕ → ℝ) → Fin 2 → ℝ :=
    fun t ω i ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) (ω i)
  have hm (t : ℝ≥0) : Measurable (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) :=
    (Lp.stronglyMeasurable (wienerChaosMap (indIocLp t))).measurable
  have hW₂ (i : Fin 2) : IsPreBrownianReal (fun t ω ↦ X₂ t ω i) P₂ :=
    ⟨fun I ↦ (isPreBrownianReal_wienerChaos.hasLaw I).comp
      (measurePreserving_eval_infinitePi (fun _ : Fin 2 ↦ stdGaussSeqMeasure) i).hasLaw⟩
  have hmeas₂ (t : ℝ≥0) (i : Fin 2) : Measurable (fun ω ↦ X₂ t ω i) :=
    (hm t).comp (measurable_pi_apply i)
  have hindep₂ : iIndepFun (fun (i : Fin 2) ω t ↦ X₂ t ω i) P₂ :=
    iIndepFun_infinitePi (P := fun _ : Fin 2 ↦ stdGaussSeqMeasure)
      (X := fun _ (x : ℕ → ℝ) (t : ℝ≥0) ↦ (wienerChaosMap (indIocLp t) : (ℕ → ℝ) → ℝ) x)
      (fun _ ↦ Measurable.of_eval hm)
  refine ⟨Fin 2 → ℕ → ℝ, inferInstance, P₂, inferInstance, X₂, hW₂, hmeas₂, hindep₂, ?_⟩
  rw [integral_sq_dyadicLevyArea hW₂ hmeas₂ hindep₂ 1 zero_le (by decide)]; norm_num
end ActiveWitness
end RoughPath
end
