module

public import PaperLib.Analysis.Convolution.BellShaped.Basic
public import PaperLib.Probability.Distributions.GeneralizedGammaConv

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Kwaśnicki's Bell-Shape Theorem for Generalized Gamma Convolutions

Pure-proof under standard Lean axioms that every smooth vanishing density of a generalized gamma
convolution (`IsGGC`) is bell-shaped (`PaperLib.Real.IsBellShaped`), following Kwaśnicki's
quantile-factorization and variation diminution method:

1. **Quantile factorization**: for a finite gamma convolution `ν` with total shape `M > 0`, set
   `N = ⌈M⌉₊ - 1` and quantile rates `μ₀ ≤ … ≤ μ_{N-1}`. The ratio
   `(∏ (1 + s / λⱼ)^(-αⱼ)) · (∏ (1 + s / μₖ))` is Stieltjes with zero constant and drift terms and
   no atom at `0`, factoring `ν` into `N` exponential laws and a completely monotone density.
2. **Gaussian mollification & limits**: truncating `σ` to `[1/(k+1), k+1]`, applying
   `PaperLib.Real.signChanges_iteratedDeriv_gaussHalfConv_le` and `N`-fold
   `PaperLib.Real.signChanges_iteratedDeriv_expConv_le`, and passing to weak and `ε ↓ 0` mollifier
   limits proves `PaperLib.Real.IsBellShaped f`.

## Main results

* `PaperLib.ProbabilityTheory.IsFiniteGammaConv.signChanges_iteratedDeriv_gaussConv_le`:
  sign-change bound for Gaussian mollifications of finite gamma convolutions.
* `PaperLib.ProbabilityTheory.IsGGC.isBellShaped_of_withDensity`,
  `PaperLib.ProbabilityTheory.IsGGC.isBellShaped_of_const_mul_withDensity`: Kwaśnicki's bell-shape
  theorem for smooth vanishing densities of generalized gamma convolutions.
* `PaperLib.ProbabilityTheory.signChanges_iteratedDeriv_gaussConv_expMeasure_one_le`: concrete
  witness.

## References

* L. Bondesson, *Generalized Gamma Convolutions and Related Classes of Distributions and
  Densities*, Lecture Notes in Statistics **75**, Springer (1992), DOI `10.1007/978-1-4612-2948-3`.
* I. J. Schoenberg, *On Pólya frequency functions*, J. Analyse Math. **1** (1951), 331–374,
  DOI `10.1007/bf02790092`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology PaperLib
open _root_.ProbabilityTheory
open scoped ContDiff ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Gaussian kernel calculus, uniform bounds, and mollifier convergence -/

private lemma continuous_iteratedDeriv_gaussKernel (ε : ℝ) (m : ℕ) :
    Continuous (iteratedDeriv m (Real.gaussKernel ε)) :=
  (Real.contDiff_gaussKernel ε).continuous_iteratedDeriv m (by norm_cast; exact le_top)

private lemma iteratedDeriv_gaussKernel_scale {ε : ℝ} (hε : 0 < ε) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (Real.gaussKernel ε) x =
      (Real.sqrt ε)⁻¹ ^ (m + 1) * iteratedDeriv m (Real.gaussKernel 1) (x / Real.sqrt ε) := by
  induction m generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, Real.gaussKernel_apply, mul_one]
    rw [show 2 * Real.pi * ε = (2 * Real.pi) * ε by ring, Real.sqrt_mul (by positivity),
      mul_inv, div_pow, Real.sq_sqrt hε.le,
      show x ^ 2 / ε / 2 = x ^ 2 / (2 * ε) by field_simp [hε.ne']]; ring
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (Real.gaussKernel ε) =
      fun t ↦ (Real.sqrt ε)⁻¹ ^ (k + 1) *
        iteratedDeriv k (Real.gaussKernel 1) (t / Real.sqrt ε) from funext ih]
    have hdk := (Real.contDiff_gaussKernel 1).differentiable_iteratedDeriv k
      (by norm_cast; exact ENat.natCast_lt_top k) (x / Real.sqrt ε)
    have hd : HasDerivAt (fun t ↦ (Real.sqrt ε)⁻¹ ^ (k + 1) *
        iteratedDeriv k (Real.gaussKernel 1) (t / Real.sqrt ε))
        ((Real.sqrt ε)⁻¹ ^ (k + 1) *
          (deriv (iteratedDeriv k (Real.gaussKernel 1)) (x / Real.sqrt ε) *
            (Real.sqrt ε)⁻¹)) x := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        (hdk.hasDerivAt.comp x ((hasDerivAt_id x).div_const (Real.sqrt ε))).const_mul
          ((Real.sqrt ε)⁻¹ ^ (k + 1))
    rw [hd.deriv, iteratedDeriv_succ]; ring

private lemma exists_abs_le_of_continuous_tendsto_cocompact {f : ℝ → ℝ}
    (hcont : Continuous f) (htend : Tendsto f (cocompact ℝ) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp <|
    (htend.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)).mono fun x hx ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max M 1) 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact (by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans
      ((le_max_left M 1).trans (le_max_left _ _))
  · exact (hK_sub hx).trans ((le_max_right M 1).trans (le_max_left _ _))

private lemma exists_abs_iteratedDeriv_gaussKernel_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv m (Real.gaussKernel ε) x| ≤ C :=
  exists_abs_le_of_continuous_tendsto_cocompact (continuous_iteratedDeriv_gaussKernel ε m)
    (Real.tendsto_iteratedDeriv_gaussKernel_cocompact hε m)

private lemma integral_gaussKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, Real.gaussKernel ε x = 1 := by
  simp_rw [Real.gaussKernel_apply, integral_const_mul,
    show ∀ x : ℝ, -(x ^ 2 / (2 * ε)) = -(2 * ε)⁻¹ * x ^ 2 from fun x ↦ by ring]
  rw [integral_gaussian (b := (2 * ε)⁻¹), div_inv_eq_mul,
    show Real.pi * (2 * ε) = 2 * Real.pi * ε by ring,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma contDiff_of_hasDerivAt_family {F : ℕ → ℝ → ℝ}
    (hstep : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) :
    ContDiff ℝ ∞ (F 0) ∧ ∀ k x, iteratedDeriv k (F 0) x = F k x := by
  have hform : ∀ k x, iteratedDeriv k (F 0) x = F k x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ r ih => intro x; rw [iteratedDeriv_succ, funext ih]; exact (hstep r x).deriv
  refine ⟨contDiff_iff_iteratedDeriv.mpr ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩, hform⟩
  · exact (funext (hform k)) ▸ Differentiable.continuous fun x ↦ (hstep k x).differentiableAt
  · exact (funext (hform k)) ▸ fun x ↦ (hstep k x).differentiableAt

private lemma contDiff_and_iteratedDeriv_gaussConv_measure {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂μ) ∧
      ∀ n : ℕ, ∀ x : ℝ,
        iteratedDeriv n (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂μ) x =
          ∫ y, iteratedDeriv n (Real.gaussKernel ε) (x - y) ∂μ := by
  simpa only [iteratedDeriv_zero] using contDiff_of_hasDerivAt_family
    (F := fun n x ↦ ∫ y, iteratedDeriv n (Real.gaussKernel ε) (x - y) ∂μ) fun n x₀ ↦ by
      obtain ⟨C, _, hC⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε n
      obtain ⟨C', _, hC'⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε (n + 1)
      have hcn := continuous_iteratedDeriv_gaussKernel ε n
      have hcn1 := continuous_iteratedDeriv_gaussKernel ε (n + 1)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x y ↦ iteratedDeriv n (Real.gaussKernel ε) (x - y))
        (F' := fun x y ↦ iteratedDeriv (n + 1) (Real.gaussKernel ε) (x - y)) univ_mem
        (Eventually.of_forall fun x ↦
          (hcn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        ((integrable_const C).mono'
          (hcn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (x₀ - y)))
        (hcn1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y x _ ↦ by simpa [Real.norm_eq_abs] using hC' (x - y))
        (integrable_const C')
        (ae_of_all _ fun y x _ ↦ by
          rw [iteratedDeriv_succ]
          simpa [Function.comp_def] using
            ((Real.contDiff_gaussKernel ε).differentiable_iteratedDeriv n
              (by norm_cast; exact ENat.natCast_lt_top n) (x - y)).hasDerivAt.comp x
              ((hasDerivAt_id x).sub_const y))).2

/-! ### Part 1: Quantile factorization of finite gamma convolutions -/

private lemma one_add_div_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane)
    {r : ℝ} (hr : 0 < r) : 1 + z / (r : ℂ) ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left; simp only [add_re, one_re, div_ofReal_re]; linarith [div_pos hre hr]
  · right; simp only [add_im, one_im, zero_add, div_ofReal_im]; exact div_ne_zero him hr.ne'

private lemma arg_one_add_div_ofReal_pos_and_lt_pi {z : ℂ} (hz : 0 < z.im)
    {r : ℝ} (hr : 0 < r) : 0 < (1 + z / (r : ℂ)).arg ∧ (1 + z / (r : ℂ)).arg < Real.pi := by
  have him : 0 < (1 + z / (r : ℂ)).im := by
    simp only [add_im, one_im, zero_add, div_ofReal_im]; exact div_pos hz hr
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
      fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2,
    Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma arg_one_add_div_ofReal_antitone {z : ℂ} (hz : 0 < z.im) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    (1 + z / (r₂ : ℂ)).arg ≤ (1 + z / (r₁ : ℂ)).arg := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  have him : ∀ r : ℝ, 0 < r → 0 < (1 + z / (r : ℂ)).im := fun r hr ↦ by
    simp only [add_im, one_im, zero_add, div_ofReal_im]; exact div_pos hz hr
  rw [Complex.arg_of_im_pos (him r₁ hr₁), Complex.arg_of_im_pos (him r₂ hr₂)]
  refine Real.arccos_le_arccos ?_
  have hw : ∀ r : ℝ, 0 < r → (1 + z / (r : ℂ)).re / ‖1 + z / (r : ℂ)‖ =
      (r + z.re) / Real.sqrt ((r + z.re) ^ 2 + z.im ^ 2) := fun r hr ↦ by
    have hre : (1 + z / (r : ℂ)).re = (r + z.re) / r := by
      simp only [add_re, one_re, div_ofReal_re]; field_simp [hr.ne']
    have hnorm : ‖1 + z / (r : ℂ)‖ = Real.sqrt ((r + z.re) ^ 2 + z.im ^ 2) / r := by
      rw [Complex.norm_def, Complex.normSq_apply, hre,
        show (1 + z / (r : ℂ)).im = z.im / r by simp [add_im, div_ofReal_im],
        show ((r + z.re) / r) * ((r + z.re) / r) + (z.im / r) * (z.im / r) =
          ((r + z.re) ^ 2 + z.im ^ 2) / r ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
    rw [hre, hnorm, div_div_div_cancel_right₀ hr.ne']
  rw [hw r₁ hr₁, hw r₂ hr₂]
  set x₁ := r₁ + z.re; set x₂ := r₂ + z.re
  have hsq₁ : 0 < Real.sqrt (x₁ ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq₂ : 0 < Real.sqrt (x₂ ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hsq₁ hsq₂]
  by_cases h1 : x₁ ≤ 0
  · by_cases h2 : 0 ≤ x₂
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 hsq₂.le).trans (mul_nonneg h2 hsq₁.le)
    · have hsq : (-x₂) * Real.sqrt (x₁ ^ 2 + z.im ^ 2) ≤
          (-x₁) * Real.sqrt (x₂ ^ 2 + z.im ^ 2) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hsq₂.le)
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [mul_nonneg (show 0 ≤ (-x₁) ^ 2 - (-x₂) ^ 2 by nlinarith) (sq_nonneg z.im)]
      linarith
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hsq₁.le)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ x₂ ^ 2 - x₁ ^ 2 by nlinarith) (sq_nonneg z.im)]

private lemma list_fst_sum_pos {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) : 0 < (l.map Prod.fst).sum := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p tl =>
    have hnn : 0 ≤ (tl.map Prod.fst).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact (hpos q (by simp [hq])).1.le
    simp only [List.map_cons, List.sum_cons]; linarith [(hpos p (by simp)).1]

/-- Left-continuous step quantile function associated to a list of positive `(weight, value)` pairs:
for `u > 0` it returns the first `p.2` whose cumulative weight reaches `u`. -/
private def stepQuantile : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 1
  | [p], _ => p.2
  | p :: q :: tl, u => if u ≤ p.1 then p.2 else stepQuantile (q :: tl) (u - p.1)

private lemma stepQuantile_mem {l : List (ℝ × ℝ)} (hne : l ≠ []) (u : ℝ) :
    ∃ p ∈ l, stepQuantile l u = p.2 := by
  induction l generalizing u with
  | nil => exact absurd rfl hne
  | cons p tl ih => cases tl with
    | nil => exact ⟨p, by simp, rfl⟩
    | cons q tl' =>
      simp only [stepQuantile]; split_ifs
      · exact ⟨p, by simp, rfl⟩
      · obtain ⟨r, hr, heq⟩ := ih (List.cons_ne_nil q tl') (u - p.1)
        exact ⟨r, List.mem_cons_of_mem p hr, heq⟩

private lemma stepQuantile_pos {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) (u : ℝ) : 0 < stepQuantile l u := by
  obtain ⟨p, hp, heq⟩ := stepQuantile_mem hne u; exact heq ▸ (hpos p hp).2

private lemma stepQuantile_monotone {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hsort : l.Pairwise (fun a b ↦ a.2 ≤ b.2)) : Monotone (stepQuantile l) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons p tl ih => cases tl with
    | nil => intro _ _ _; exact le_rfl
    | cons q tl' =>
      obtain ⟨hp_le, htl_sort⟩ := List.pairwise_cons.mp hsort
      intro u₁ u₂ hu; simp only [stepQuantile]; split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨r, hr, heq⟩ := stepQuantile_mem (List.cons_ne_nil q tl') (u₂ - p.1)
        exact heq ▸ hp_le r hr
      · linarith
      · exact ih (List.cons_ne_nil q tl') htl_sort (by linarith)

/-- Weighted sum of `g (p.2)` over a sorted list satisfies discrete telescoping bounds against
integer quantile evaluations: for antitone `g : ℝ → ℝ` with `0 < g < π` on `(0, ∞)`, with
`M = ∑ p.1 > 0` and `N = ⌈M⌉₊ - 1`, we have
`∑ k : Fin N, g (q (k + 1)) ≤ ∑ p.1 * g (p.2) < π + ∑ k : Fin N, g (q (k + 1))`. -/
private lemma stepQuantile_sum_bounds {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) (hsort : l.Pairwise (fun a b ↦ a.2 ≤ b.2))
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Ioi 0)) (hg_pos : ∀ r > 0, 0 < g r)
    (hg_lt : ∀ r > 0, g r < Real.pi) :
    let M : ℝ := (l.map Prod.fst).sum
    let N : ℕ := Nat.ceil M - 1
    (∑ k : Fin N, g (stepQuantile l ((k : ℝ) + 1))) ≤ (l.map fun p ↦ p.1 * g p.2).sum ∧
      (l.map fun p ↦ p.1 * g p.2).sum <
        Real.pi + ∑ k : Fin N, g (stepQuantile l ((k : ℝ) + 1)) := by
  intro M N
  have hM_pos : 0 < M := list_fst_sum_pos hne hpos
  have hceil_pos : 1 ≤ Nat.ceil M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hM_pos).ne'
  have hN_lt_M : (N : ℝ) < M := by
    by_contra hle; push Not at hle; exact (Nat.ceil_le.mpr hle).not_gt (by omega)
  have hM_le_N1 : M ≤ (N : ℝ) + 1 := by
    have h1 : (Nat.ceil M : ℝ) = (N : ℝ) + 1 := by
      dsimp only [N]; rw [Nat.cast_sub hceil_pos]; push_cast; ring
    rw [← h1]; exact Nat.le_ceil M
  have hGq_anti : Antitone (fun u ↦ g (stepQuantile l u)) := fun u₁ u₂ hu ↦
    hg_anti (stepQuantile_pos hne hpos u₁) (stepQuantile_pos hne hpos u₂)
      (stepQuantile_monotone hne hsort hu)
  have hstep_int : ∀ (xs : List (ℝ × ℝ)), xs ≠ [] →
      (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2) → xs.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      ∫ u in Ioc 0 (xs.map Prod.fst).sum, g (stepQuantile xs u) =
        (xs.map fun p ↦ p.1 * g p.2).sum := by
    intro xs; induction xs with
    | nil => intro h; exact absurd rfl h
    | cons p tl ih =>
      intro _ hxs_pos hxs_sort; have hp := hxs_pos p (by simp)
      cases tl with
      | nil => simp [stepQuantile, hp.1.le]
      | cons q tl' =>
        have htl_pos : ∀ r ∈ q :: tl', 0 < r.1 ∧ 0 < r.2 := fun r hr ↦ hxs_pos r (by simp [hr])
        have htl_sort := (List.pairwise_cons.mp hxs_sort).2
        set S : ℝ := ((q :: tl').map Prod.fst).sum
        have hS_pos : 0 < S := list_fst_sum_pos (List.cons_ne_nil _ _) htl_pos
        have hanti_full : Antitone (fun u ↦ g (stepQuantile (p :: q :: tl') u)) :=
          fun u₁ u₂ hu ↦ hg_anti (stepQuantile_pos (List.cons_ne_nil _ _) hxs_pos u₁)
            (stepQuantile_pos (List.cons_ne_nil _ _) hxs_pos u₂)
            (stepQuantile_monotone (List.cons_ne_nil _ _) hxs_sort hu)
        have hint : ∀ a b, IntegrableOn (fun u ↦ g (stepQuantile (p :: q :: tl') u)) (Ioc a b) :=
          fun a b ↦ ((hanti_full.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        simp only [List.map_cons, List.sum_cons]
        change ∫ u in Ioc 0 (p.1 + S), g (stepQuantile (p :: q :: tl') u) =
          p.1 * g p.2 + ((q :: tl').map fun r ↦ r.1 * g r.2).sum
        rw [← Ioc_union_Ioc_eq_Ioc hp.1.le (by linarith),
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint _ _) (hint _ _)]
        have hpart1 : ∫ u in Ioc 0 p.1, g (stepQuantile (p :: q :: tl') u) = p.1 * g p.2 := by
          rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ g p.2) fun u hu ↦ by
            simp [stepQuantile, hu.2]]; simp [hp.1.le]
        have hpart2 : ∫ u in Ioc p.1 (p.1 + S), g (stepQuantile (p :: q :: tl') u) =
            ∫ u in Ioc 0 S, g (stepQuantile (q :: tl') u) := by
          rw [setIntegral_congr_fun measurableSet_Ioc
            (g := fun u ↦ g (stepQuantile (q :: tl') (u - p.1))) fun u hu ↦ by
              simp [stepQuantile, not_le.mpr hu.1]]
          have himg : Ioc p.1 (p.1 + S) = (fun w : ℝ ↦ p.1 + w) '' Ioc 0 S := by
            ext u; simp only [mem_image, mem_Ioc]
            exact ⟨fun hu ↦ ⟨u - p.1, ⟨by linarith, by linarith⟩, by ring⟩,
              by rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩⟩
          rw [himg, (measurePreserving_add_left volume p.1).setIntegral_image_emb
            (Homeomorph.addLeft p.1).measurableEmbedding]; simp
        rw [hpart1, hpart2, ih (List.cons_ne_nil q tl') htl_pos htl_sort]
  rw [← hstep_int l hne hpos hsort]
  let G : ℝ → ℝ := fun u ↦ g (stepQuantile l u)
  have hG_int : ∀ a b : ℝ, IntegrableOn G (Ioc a b) := fun a b ↦
    ((hGq_anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hunit_bounds : ∀ k : ℕ,
      G ((k : ℝ) + 1) ≤ ∫ u in Ioc (k : ℝ) ((k : ℝ) + 1), G u ∧
      ∫ u in Ioc (k : ℝ) ((k : ℝ) + 1), G u ≤ G (k : ℝ) := fun k ↦ by
    have h1 := setIntegral_mono_on (integrableOn_const (C := G ((k : ℝ) + 1)) (by simp))
      (hG_int k ((k : ℝ) + 1)) measurableSet_Ioc fun u hu ↦ hGq_anti hu.2
    have h2 := setIntegral_mono_on (hG_int k ((k : ℝ) + 1))
      (integrableOn_const (C := G (k : ℝ)) (by simp))
      measurableSet_Ioc fun u hu ↦ hGq_anti hu.1.le
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal zero_le_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  have hsum_int : ∀ m : ℕ, ∫ u in Ioc 0 (m : ℝ), G u =
      ∑ k ∈ Finset.range m, ∫ u in Ioc (k : ℝ) ((k : ℝ) + 1), G u := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hG_int 0 r) (hG_int r (r + 1)),
        Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg r) (by linarith)]
  have hsplit_M : ∫ u in Ioc 0 M, G u =
      (∫ u in Ioc 0 (N : ℝ), G u) + ∫ u in Ioc (N : ℝ) M, G u := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hG_int 0 N) (hG_int N M), Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg N) hN_lt_M.le]
  have htail_pos : 0 ≤ ∫ u in Ioc (N : ℝ) M, G u :=
    setIntegral_nonneg measurableSet_Ioc fun u _ ↦ (hg_pos _ (stepQuantile_pos hne hpos u)).le
  have hG0_lt : G 0 < Real.pi := hg_lt _ (stepQuantile_pos hne hpos 0)
  have hG0_nn : 0 ≤ G 0 := (hg_pos _ (stepQuantile_pos hne hpos 0)).le
  constructor
  · rw [hsplit_M, hsum_int N, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ G ((k : ℝ) + 1)) N]
    linarith [Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ (hunit_bounds k).1]
  · cases hN : N with
    | zero =>
      rw [hN, Nat.cast_zero] at hM_le_N1
      have hint_le : ∫ u in Ioc 0 M, G u ≤ M * G 0 := by
        simpa [hM_pos.le] using setIntegral_mono_on (hG_int 0 M)
          (integrableOn_const (C := G 0) (by simp)) measurableSet_Ioc fun u hu ↦ hGq_anti hu.1.le
      have hMC : M * G 0 ≤ 1 * G 0 := mul_le_mul_of_nonneg_right (by linarith) hG0_nn
      change ∫ u in Ioc 0 M, G u < Real.pi + ∑ k : Fin 0, G ((k : ℝ) + 1); simp; linarith
    | succ r =>
      have hfirst_lt : ∫ u in Ioc (0 : ℝ) 1, G u < Real.pi :=
        (by simpa using (hunit_bounds 0).2 : ∫ u in Ioc (0 : ℝ) 1, G u ≤ G 0).trans_lt hG0_lt
      have hmid_le : (∑ k ∈ Finset.range r,
            ∫ u in Ioc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1), G u) ≤
          ∑ k ∈ Finset.range r, G ((k : ℝ) + 1) :=
        Finset.sum_le_sum fun k _ ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using (hunit_bounds (k + 1)).2
      have htail_le : ∫ u in Ioc ((r + 1 : ℕ) : ℝ) M, G u ≤ G ((r : ℝ) + 1) := by
        have hle := setIntegral_mono_on (hG_int (r + 1 : ℕ) M)
          (integrableOn_const (C := G ((r : ℝ) + 1)) (by simp)) measurableSet_Ioc fun u hu ↦ by
            simpa [Nat.cast_add, Nat.cast_one] using hGq_anti hu.1.le
        have hsub_nn : 0 ≤ M - ((r + 1 : ℕ) : ℝ) := by rw [← hN]; linarith [hN_lt_M]
        have hsub_le1 : M - ((r + 1 : ℕ) : ℝ) ≤ 1 := by rw [← hN]; linarith [hM_le_N1]
        simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal hsub_nn] at hle
        exact hle.trans ((mul_le_mul_of_nonneg_right hsub_le1
          (hg_pos _ (stepQuantile_pos hne hpos _)).le).trans_eq (one_mul _))
      have hsum_eq : ∑ k : Fin (r + 1), G ((k : ℝ) + 1) =
          (∑ k ∈ Finset.range r, G ((k : ℝ) + 1)) + G ((r : ℝ) + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ G ((k : ℝ) + 1)) (r + 1),
          Finset.sum_range_succ]
      change ∫ u in Ioc 0 M, G u < Real.pi + ∑ k : Fin (r + 1), G ((k : ℝ) + 1)
      rw [hsplit_M, hN, hsum_int (r + 1), Finset.sum_range_succ', hsum_eq]
      simp only [Nat.cast_zero, zero_add]; linarith

private lemma isStieltjesFunction_quantile_ratio {l : List (ℝ × ℝ)} (hl_ne : l ≠ [])
    (hl_pos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) (hl_sort : l.Pairwise (fun a b ↦ a.2 ≤ b.2)) :
    let N : ℕ := Nat.ceil (l.map Prod.fst).sum - 1
    let φ : ℝ → ℝ := fun s ↦ (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod *
      ∏ k : Fin N, (1 + s / stepQuantile l ((k : ℝ) + 1))
    (∀ s : ℝ, 0 ≤ s → 0 < φ s) ∧ ContinuousOn φ (Ici 0) ∧ TauCeti.IsStieltjesFunction φ := by
  intro N φ
  let μ : Fin N → ℝ := fun k ↦ stepQuantile l ((k : ℝ) + 1)
  have hμ_pos : ∀ k : Fin N, 0 < μ k := fun _ ↦ stepQuantile_pos hl_ne hl_pos _
  let L : ℂ → ℂ := fun z ↦ (l.map fun p ↦ (p.1 : ℂ) * Complex.log (1 + z / (p.2 : ℂ))).sum -
    ∑ k : Fin N, Complex.log (1 + z / (μ k : ℂ))
  let Ψ : ℂ → ℂ := fun z ↦ Complex.exp (L z)
  have hL_an : AnalyticOnNhd ℂ L slitPlane := by
    have hlog_an : ∀ r : ℝ, 0 < r →
        AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (1 + z / (r : ℂ))) slitPlane := fun r hr ↦
      (analyticOnNhd_const.add (analyticOnNhd_id.div analyticOnNhd_const
        fun _ _ ↦ ofReal_ne_zero.mpr hr.ne')).clog fun _ hz ↦ one_add_div_ofReal_mem_slitPlane hz hr
    have h1 : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2) → AnalyticOnNhd ℂ
        (fun z ↦ (xs.map fun p ↦ (p.1 : ℂ) * Complex.log (1 + z / (p.2 : ℂ))).sum) slitPlane := by
      intro xs; induction xs with
      | nil => intro _; simpa using analyticOnNhd_const
      | cons p tl ih =>
        intro hxs; simpa [List.map_cons, List.sum_cons] using (analyticOnNhd_const.mul
          (hlog_an p.2 (hxs p (by simp)).2)).fun_add (ih fun q hq ↦ hxs q (by simp [hq]))
    exact (h1 l hl_pos).sub (Finset.analyticOnNhd_fun_sum _ fun k _ ↦ hlog_an (μ k) (hμ_pos k))
  have hφ_pos : ∀ s : ℝ, 0 ≤ s → 0 < φ s := fun s hs ↦
    mul_pos (List.prod_pos fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Real.rpow_pos_of_pos (by linarith [div_nonneg hs (hl_pos p hp).2.le]) _)
      (Finset.prod_pos fun k _ ↦ by linarith [div_nonneg hs (hμ_pos k).le])
  have hΨ_real : ∀ t : ℝ, 0 < t → Ψ (t : ℂ) = (((φ t)⁻¹ : ℝ) : ℂ) := fun t ht ↦ by
    have hlog_real : ∀ r : ℝ, 0 < r →
        Complex.log (1 + (t : ℂ) / (r : ℂ)) = (Real.log (1 + t / r) : ℂ) := fun r hr ↦ by
      rw [← ofReal_div, ← ofReal_one, ← ofReal_add,
        Complex.ofReal_log (by linarith [div_pos ht hr])]
    have hL_real : L (t : ℂ) = (((l.map fun p ↦ p.1 * Real.log (1 + t / p.2)).sum -
        ∑ k : Fin N, Real.log (1 + t / μ k) : ℝ) : ℂ) := by
      dsimp only [L]; push_cast; congr 1
      · exact (show ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2) →
            (xs.map fun p ↦ (p.1 : ℂ) * Complex.log (1 + (t : ℂ) / (p.2 : ℂ))).sum =
              (((xs.map fun p ↦ p.1 * Real.log (1 + t / p.2)).sum : ℝ) : ℂ) from fun xs ↦ by
          induction xs with
          | nil => intro _; simp
          | cons p tl ih =>
            intro hxs; simp only [List.map_cons, List.sum_cons, ofReal_add, ofReal_mul,
              hlog_real p.2 (hxs p (by simp)).2, ih fun q hq ↦ hxs q (by simp [hq])]) l hl_pos
      · exact Finset.sum_congr rfl fun k _ ↦ hlog_real (μ k) (hμ_pos k)
    rw [show Ψ (t : ℂ) = Complex.exp (L t) from rfl, hL_real, ← Complex.ofReal_exp]
    congr 1; rw [Real.exp_sub]
    have hexp1 : Real.exp ((l.map fun p ↦ p.1 * Real.log (1 + t / p.2)).sum) =
        ((l.map fun p ↦ (1 + t / p.2) ^ (-p.1)).prod)⁻¹ :=
      (show ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2) →
          Real.exp ((xs.map fun p ↦ p.1 * Real.log (1 + t / p.2)).sum) =
            ((xs.map fun p ↦ (1 + t / p.2) ^ (-p.1)).prod)⁻¹ from fun xs ↦ by
        induction xs with
        | nil => intro _; simp
        | cons p tl ih =>
          intro hxs; have hp := hxs p (by simp)
          simp only [List.map_cons, List.sum_cons, List.prod_cons, Real.exp_add, mul_inv]
          rw [ih (fun q hq ↦ hxs q (by simp [hq])),
            Real.rpow_def_of_pos (by linarith [div_pos ht hp.2]), ← Real.exp_neg]; ring_nf) l hl_pos
    rw [hexp1, Real.exp_sum, Finset.prod_congr rfl fun k _ ↦
      Real.exp_log (by linarith [div_pos ht (hμ_pos k)])]
    simp only [φ, μ, mul_inv, div_eq_mul_inv]
  have hΨ_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (Ψ z).im := fun z hz ↦ by
    have hL_im : (L z).im = (l.map fun p ↦ p.1 * (1 + z / (p.2 : ℂ)).arg).sum -
        ∑ k : Fin N, (1 + z / (μ k : ℂ)).arg := by
      dsimp only [L]; rw [sub_im, Complex.im_sum]; congr 1
      · exact (show ∀ xs : List (ℝ × ℝ),
            ((xs.map fun p ↦ (p.1 : ℂ) * Complex.log (1 + z / (p.2 : ℂ))).sum).im =
              (xs.map fun p ↦ p.1 * (1 + z / (p.2 : ℂ)).arg).sum from fun xs ↦ by
          induction xs with
          | nil => simp
          | cons _ _ ih => simp [add_im, mul_im, Complex.log_im, ih]) l
      · exact Finset.sum_congr rfl fun k _ ↦ Complex.log_im _
    have hbounds := stepQuantile_sum_bounds hl_ne hl_pos hl_sort
      (g := fun r ↦ (1 + z / (r : ℂ)).arg)
      (fun _ hr₁ _ _ hle ↦ arg_one_add_div_ofReal_antitone hz hr₁ hle)
      (fun _ hr ↦ (arg_one_add_div_ofReal_pos_and_lt_pi hz hr).1)
      (fun _ hr ↦ (arg_one_add_div_ofReal_pos_and_lt_pi hz hr).2)
    rw [show Ψ z = Complex.exp (L z) from rfl, Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by rw [hL_im]; linarith [hbounds.1]) (by rw [hL_im]; linarith [hbounds.2]))
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    have hc1 : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2) →
        ContinuousOn (fun s ↦ (xs.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod) (Ici 0) := by
      intro xs; induction xs with
      | nil => intro _; simpa using continuousOn_const
      | cons p tl ih =>
        intro hxs; have hp := hxs p (by simp)
        have hterm : ContinuousOn (fun s : ℝ ↦ (1 + s / p.2) ^ (-p.1)) (Ici 0) :=
          (continuousOn_const.add (continuousOn_id.div_const p.2)).rpow_const fun s hs ↦
            Or.inl (show (1 : ℝ) + s / p.2 ≠ 0 by linarith [div_nonneg (mem_Ici.mp hs) hp.2.le])
        simpa [List.map_cons, List.prod_cons] using
          hterm.fun_mul (ih fun q hq ↦ hxs q (by simp [hq]))
    exact (hc1 l hl_pos).mul (continuousOn_finsetProd _ fun k _ ↦
      continuousOn_const.add (continuousOn_id.div_const (μ k)))
  have hψ_cbf : TauCeti.IsCompleteBernsteinFunction (fun s ↦ (φ s)⁻¹) :=
    (TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd _).mpr
      ⟨(hφ_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).inv₀ (hφ_pos 0 le_rfl).ne',
        fun t ht ↦ inv_nonneg.mpr (hφ_pos t ht.le).le, Ψ, hL_an.cexp, hΨ_real, hΨ_im⟩
  exact ⟨hφ_pos, hφ_cont, by simpa only [inv_inv] using hψ_cbf.isStieltjesFunction_inv⟩

private lemma tendsto_quantile_ratio_atTop {l : List (ℝ × ℝ)} (hl_ne : l ≠ [])
    (hl_pos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) :
    let N : ℕ := Nat.ceil (l.map Prod.fst).sum - 1
    Tendsto (fun s : ℝ ↦ (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod *
      ∏ k : Fin N, (1 + s / stepQuantile l ((k : ℝ) + 1))) atTop (𝓝 0) := by
  intro N
  let M : ℝ := (l.map Prod.fst).sum
  let μ : Fin N → ℝ := fun k ↦ stepQuantile l ((k : ℝ) + 1)
  have hμ_pos : ∀ k : Fin N, 0 < μ k := fun _ ↦ stepQuantile_pos hl_ne hl_pos _
  have hφ_pos : ∀ s : ℝ, 0 ≤ s → 0 < (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod *
      ∏ k : Fin N, (1 + s / μ k) := fun s hs ↦
    mul_pos (List.prod_pos fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Real.rpow_pos_of_pos (by linarith [div_nonneg hs (hl_pos p hp).2.le]) _)
      (Finset.prod_pos fun k _ ↦ by linarith [div_nonneg hs (hμ_pos k).le])
  have hN_lt_M : (N : ℝ) < M := by
    by_contra! hle
    exact (Nat.ceil_le.mpr hle).not_gt
      (Nat.sub_lt (Nat.ceil_pos.mpr (list_fst_sum_pos hl_ne hl_pos)) one_pos)
  let rmax : ℝ := (l.map Prod.snd).foldr max 1
  obtain ⟨hrmax_pos, hle_rmax⟩ : 0 < rmax ∧ ∀ p ∈ l, p.2 ≤ rmax :=
    (show ∀ xs : List (ℝ × ℝ), 0 < (xs.map Prod.snd).foldr max 1 ∧
        ∀ p ∈ xs, p.2 ≤ (xs.map Prod.snd).foldr max 1 from fun xs ↦ by
      induction xs with
      | nil => exact ⟨zero_lt_one, by simp⟩
      | cons _ _ ih =>
        exact ⟨lt_max_of_lt_right ih.1, fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ h ▸ le_max_left _ _) fun hp' ↦ (ih.2 p hp').trans (le_max_right _ _)⟩) l
  let C2 : ℝ := ∏ k : Fin N, (1 + (μ k)⁻¹)
  refine squeeze_zero'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using (hφ_pos s hs).le) ?_
    (by simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hN_lt_M)).const_mul (rmax ^ M * C2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  have hsr : 0 < s / rmax := div_pos hs_pos hrmax_pos
  have h1 : (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod ≤ (s / rmax) ^ (-M) :=
    (show ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ rmax) →
        (xs.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod ≤
          (s / rmax) ^ (-(xs.map Prod.fst).sum) from fun xs ↦ by
      induction xs with
      | nil => intro _; simp
      | cons p tl ih =>
        intro hxs; have hp := hxs p (by simp)
        have hle : (1 + s / p.2) ^ (-p.1) ≤ (s / rmax) ^ (-p.1) := by
          rw [Real.rpow_neg (by linarith [div_pos hs_pos hp.2.1]), Real.rpow_neg hsr.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hsr p.1) (Real.rpow_le_rpow hsr.le
            (by linarith [div_le_div_of_nonneg_left hs_pos.le hp.2.1 hp.2.2]) hp.1.le)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, neg_add, Real.rpow_add hsr]
        exact mul_le_mul hle (ih fun q hq ↦ hxs q (by simp [hq]))
          (List.prod_nonneg fun x hx ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            exact Real.rpow_nonneg (by linarith [div_pos hs_pos (hxs q (by simp [hq])).2.1]) _)
          (Real.rpow_nonneg hsr.le _))
      l fun p hp ↦ ⟨(hl_pos p hp).1, (hl_pos p hp).2, hle_rmax p hp⟩
  have h2 : ∏ k : Fin N, (1 + s / μ k) ≤ C2 * s ^ (N : ℝ) := by
    rw [show s ^ (N : ℝ) = ∏ _ : Fin N, s by simp [Real.rpow_natCast], ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun k _ ↦ by linarith [div_nonneg hs_pos.le (hμ_pos k).le])
      fun k _ ↦ by rw [add_mul, one_mul, inv_mul_eq_div]; linarith
  refine (mul_le_mul h1 h2
    (Finset.prod_nonneg fun k _ ↦ by linarith [div_nonneg hs_pos.le (hμ_pos k).le])
    (Real.rpow_nonneg hsr.le _)).trans_eq ?_
  rw [Real.div_rpow hs_pos.le hrmax_pos.le, div_eq_mul_inv,
    ← Real.rpow_neg hrmax_pos.le, neg_neg]
  have : s ^ (-M) * s ^ (N : ℝ) = s ^ ((N : ℝ) - M) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
  linear_combination (rmax ^ M * C2) * this

/-- Quantile-Stieltjes factorization of a finite gamma convolution `ν` into `N` exponential factors
with positive rates `μ : Fin N → ℝ` and a completely monotone density `laplaceTransform σ`. -/
private lemma isFiniteGammaConv_quantile_stieltjes {ν : Measure ℝ} (hν : IsFiniteGammaConv ν) :
    ∃ (N : ℕ) (μ : Fin N → ℝ) (hμ_pos : ∀ k, 0 < μ k) (σ : Measure ℝ≥0),
      σ {0} = 0 ∧ Integrable TauCeti.stieltjesWeight σ ∧
      IntegrableOn (fun x : ℝ ↦ TauCeti.laplaceTransform σ x) (Ioi 0) ∧
      (∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-(s * x)) ∂ν =
        (∏ k : Fin N, (1 + s / μ k)⁻¹) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * TauCeti.laplaceTransform σ x) := by
  obtain ⟨l₀, hl₀_ne, hl₀_pos, _, hl₀_lap⟩ := hν.exists_list_params
  let l : List (ℝ × ℝ) := l₀.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  have hperm : l.Perm l₀ := List.mergeSort_perm l₀ _
  have hl_ne : l ≠ [] := fun h ↦ hl₀_ne (List.Perm.nil_eq (h ▸ hperm)).symm
  have hl_pos : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2 := fun p hp ↦ hl₀_pos p (hperm.subset hp)
  have hl_sort : l.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
    simpa [l] using List.pairwise_mergeSort' (r := fun a b : ℝ × ℝ ↦ a.2 ≤ b.2) l₀
  have hl_lap : ∀ s : ℝ, 0 ≤ s →
      ∫ x, Real.exp (-(s * x)) ∂ν = (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod := fun s hs ↦
    (hl₀_lap s hs).trans (hperm.map (fun p : ℝ × ℝ ↦ (1 + s / p.2) ^ (-p.1))).prod_eq.symm
  let N : ℕ := Nat.ceil (l.map Prod.fst).sum - 1
  let μ : Fin N → ℝ := fun k ↦ stepQuantile l ((k : ℝ) + 1)
  have hμ_pos : ∀ k : Fin N, 0 < μ k := fun _ ↦ stepQuantile_pos hl_ne hl_pos _
  let φ : ℝ → ℝ := fun s ↦ (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod * ∏ k : Fin N, (1 + s / μ k)
  obtain ⟨_, hφ_cont, hφ_st⟩ : (∀ s : ℝ, 0 ≤ s → 0 < φ s) ∧
      ContinuousOn φ (Ici 0) ∧ TauCeti.IsStieltjesFunction φ :=
    isStieltjesFunction_quantile_ratio hl_ne hl_pos hl_sort
  obtain ⟨a, b, σ, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp hφ_st
  have hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
    ((hφ_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  have ha_zero : a = 0 := by
    by_contra ha_ne
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, (a : ℝ) / t ≤ φ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht; rw [hrep.eq_div_add_add_integral_inv_add ht]
      linarith [b.coe_nonneg, integral_nonneg (μ := σ) fun x : ℝ≥0 ↦
        inv_nonneg.mpr (add_nonneg ht.le x.coe_nonneg)]
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ hbound
      (Filter.Tendsto.const_mul_atTop (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha_ne))
        tendsto_inv_nhdsGT_zero)) (φ 0) hcont0
  have hb_zero : b = 0 := by
    have hrep_top : Tendsto φ atTop (𝓝 (b : ℝ)) := by
      have h1 := ((tendsto_const_nhds (x := (a : ℝ)).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := (b : ℝ)))).add
        (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hrep.integrable_weight)
      rw [zero_add, add_zero] at h1
      exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using
        (hrep.eq_div_add_add_integral_inv_add ht).symm)
    exact NNReal.coe_eq_zero.mp
      (tendsto_nhds_unique hrep_top (tendsto_quantile_ratio_atTop hl_ne hl_pos))
  subst ha_zero; subst hb_zero
  have hLrep : TauCeti.RepresentsLaplaceOnIoi σ (TauCeti.laplaceTransform σ) :=
    TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun _ ht ↦
      TauCeti.integrable_exp_neg_mul_of_integrable_stieltjesWeight hrep.integrable_weight ht,
      fun _ _ ↦ rfl⟩
  have hφ_eq_Ioi : ∀ s : ℝ, 0 < s →
      φ s = ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * TauCeti.laplaceTransform σ x := fun s hs ↦ by
    rw [hrep.eq_div_add_add_integral_inv_add hs]; simp only [NNReal.coe_zero, zero_div, zero_add]
    exact (hLrep.integral_exp_neg_mul_mul hs
      (TauCeti.integrable_inv_add hrep.integrable_weight hs)).symm
  have hlt_int : IntegrableOn (fun x : ℝ ↦ TauCeti.laplaceTransform σ x) (Ioi 0) := by
    refine ⟨hLrep.isCompletelyMonotoneOnIoi.contDiffOn.continuousOn.aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ TauCeti.laplaceTransform_nonneg σ _)]
    have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))
    have hfatou : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.laplaceTransform σ x) ≤
        liminf (fun k : ℕ ↦ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (-(((k : ℝ) + 1)⁻¹ * x)) * TauCeti.laplaceTransform σ x)) atTop := by
      calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.laplaceTransform σ x)
          = ∫⁻ x in Ioi (0 : ℝ), liminf (fun k : ℕ ↦ ENNReal.ofReal
              (Real.exp (-(((k : ℝ) + 1)⁻¹ * x)) * TauCeti.laplaceTransform σ x)) atTop :=
            lintegral_congr fun x ↦ (ENNReal.tendsto_ofReal (by
              simpa using (Real.continuous_exp.continuousAt.tendsto.comp
                ((hseq.mono_right nhdsWithin_le_nhds).mul_const x).neg).mul_const
                (TauCeti.laplaceTransform σ x))).liminf_eq.symm
        _ ≤ _ := lintegral_liminf_le' fun k ↦
            ((hLrep.integrableOn_exp_neg_mul_mul (by positivity : 0 < ((k : ℝ) + 1)⁻¹)
              (TauCeti.integrable_inv_add hrep.integrable_weight (by positivity)))
              |>.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    have hterm_le : ∀ k : ℕ, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-(((k : ℝ) + 1)⁻¹ * x)) * TauCeti.laplaceTransform σ x) ≤
        ENNReal.ofReal (φ (((k : ℝ) + 1)⁻¹)) := fun k ↦ by
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      rw [hφ_eq_Ioi _ hk, ofReal_integral_eq_lintegral_ofReal
        (hLrep.integrableOn_exp_neg_mul_mul hk
          (TauCeti.integrable_inv_add hrep.integrable_weight hk))
        (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (TauCeti.laplaceTransform_nonneg σ x))]
    have hφ_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (φ (((k : ℝ) + 1)⁻¹))) atTop (𝓝 1) := by
      simpa [show φ 0 = 1 by simp [φ]] using ENNReal.tendsto_ofReal (hcont0.comp hseq)
    exact (hfatou.trans ((liminf_le_liminf (Eventually.of_forall hterm_le)).trans_eq
      hφ_lim.liminf_eq)).trans_lt ENNReal.one_lt_top
  refine ⟨N, μ, hμ_pos, σ, hrep.measure_singleton_zero, hrep.integrable_weight, hlt_int,
    fun s hs ↦ ?_⟩
  have hprod_ne : ∏ k : Fin N, (1 + s / μ k) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ by linarith [div_nonneg hs (hμ_pos k).le]).ne'
  rw [hl_lap s hs, show (l.map fun p ↦ (1 + s / p.2) ^ (-p.1)).prod =
      (∏ k : Fin N, (1 + s / μ k)⁻¹) * φ s by
    rw [Finset.prod_inv_distrib]; dsimp only [φ]; field_simp [hprod_ne]]
  congr 1; rcases hs.eq_or_lt with rfl | hs_pos
  · refine tendsto_nhds_unique (hcont0.congr'
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hφ_eq_Ioi t ht))
      (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hlt_int ?_)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hLrep.integrableOn_exp_neg_mul_mul ht
        (TauCeti.integrable_inv_add hrep.integrable_weight ht)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (TauCeti.laplaceTransform_nonneg σ x))]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx.le)))
        (TauCeti.laplaceTransform_nonneg σ x)).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact (((Real.continuous_exp.comp
        (continuous_id.mul continuous_const).neg).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).mul_const _
  · exact hφ_eq_Ioi s hs_pos

/-! ### Part 2: Gaussian mollification of finite gamma convolutions -/

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert hμ using 2; ext x; simp

private lemma measure_Iio_zero_conv_aux {μ ν : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iio 0) = 0 := by
  have hprod : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 ≤ p.1 + p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero hμ),
      Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero hν)] with p h1 h2
      using add_nonneg h1 h2
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  rw [ae_iff] at hprod; convert hprod using 2; ext p; simp

private lemma integral_exp_neg_mul_conv_aux {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(μ ∗ ν) =
      (∫ x, Real.exp (-(s * x)) ∂μ) * (∫ x, Real.exp (-(s * x)) ∂ν) := by
  have hint : ∀ (η : Measure ℝ) [IsFiniteMeasure η], η (Iio 0) = 0 →
      Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) η := fun η _ h ↦
    Integrable.of_bound (by fun_prop) 1 <| by
      filter_upwards [ae_nonneg_of_Iio_zero h] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop),
    show (fun p : ℝ × ℝ ↦ Real.exp (-(s * (p.1 + p.2)))) =
      fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1)) * Real.exp (-(s * p.2)) from
        funext fun p ↦ by rw [← Real.exp_add]; congr 1; ring,
    integral_prod _ ((hint μ hμ).mul_prod (hint ν hν))]
  simp_rw [integral_const_mul]; rw [integral_mul_const]

private lemma eq_of_forall_integral_exp_neg_mul_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (heq : ∀ s : ℝ, 0 ≤ s →
      ∫ x, Real.exp (-(s * x)) ∂μ = ∫ x, Real.exp (-(s * x)) ∂ν) : μ = ν := by
  have hmap : ∀ (η : Measure ℝ), η (Iio 0) = 0 →
      (η.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = η := fun η h ↦ by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    conv_rhs => rw [← Measure.map_id (μ := η)]
    exact Measure.map_congr <| by
      filter_upwards [ae_nonneg_of_Iio_zero h] with x hx using Real.coe_toNNReal x hx
  have hlap : ∀ (η : Measure ℝ), η (Iio 0) = 0 → ∀ s : ℝ,
      TauCeti.laplaceTransform (η.map Real.toNNReal) s = ∫ x, Real.exp (-(s * x)) ∂η :=
    fun η h s ↦ by
      rw [TauCeti.laplaceTransform_apply,
        integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
      exact integral_congr_ae <| by
        filter_upwards [ae_nonneg_of_Iio_zero h] with x hx using by simp [Real.coe_toNNReal x hx]
  have h1 : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ by
      rw [hlap μ hμ, hlap ν hν, heq n (Nat.cast_nonneg n)]
  rw [← hmap μ hμ, ← hmap ν hν, h1]

private lemma withDensity_pos_props {h : ℝ → ℝ} (hh_int : IntegrableOn h (Ioi 0))
    (hh_nn : ∀ y, 0 < y → 0 ≤ h y) :
    let η : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then h y else 0))
    IsFiniteMeasure η ∧ η (Iio 0) = 0 ∧
      ∀ F : ℝ → ℝ, ∫ y, F y ∂η = ∫ y in Ioi (0 : ℝ), F y * h y := by
  intro η
  have h0_int : Integrable (fun y ↦ if 0 < y then h y else 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hh_int).congr
      (ae_of_all _ fun y ↦ by simp [Set.indicator])
  have h0_nn : ∀ y, 0 ≤ (if 0 < y then h y else 0) := fun y ↦ by
    split_ifs with hy; exacts [hh_nn y hy, le_rfl]
  refine ⟨⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal h0_int (ae_of_all _ h0_nn)]
      exact ENNReal.ofReal_lt_top⟩,
    by rw [withDensity_apply _ measurableSet_Iio]
       exact setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ by
         simp [not_lt.mpr (le_of_lt (mem_Iio.mp hx))],
    fun F ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul₀ h0_int.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : 0 < y
      · simp [hy, ENNReal.toReal_ofReal (hh_nn y hy), smul_eq_mul, mul_comm]
      · simp [hy]⟩

private lemma gaussConv_expMeasure_conv {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (η : Measure ℝ) [IsFiniteMeasure η] (x : ℝ) :
    ∫ y, Real.gaussKernel ε (x - y) ∂(expMeasure r ∗ η) =
      Real.expConv r (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂η) x := by
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨C, _, hC⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε 0
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.gaussKernel ε (x - (p.1 + p.2)))
      ((expMeasure r).prod η) :=
    Integrable.of_bound ((Real.contDiff_gaussKernel ε).continuous.comp
      (continuous_const.sub continuous_add)).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs, iteratedDeriv_zero] using hC _)
  have hcm : AEStronglyMeasurable (fun y : ℝ ↦ Real.gaussKernel ε (x - y))
      (Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2) ((expMeasure r).prod η)) :=
    ((Real.contDiff_gaussKernel ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [Measure.conv, integral_map (by fun_prop) hcm, integral_prod _ hint, Real.expConv_apply,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (exponentialPDF r) from
      (measurable_exponentialPDFReal r).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ by simp [exponentialPDF])]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [exponentialPDF_of_nonneg hu.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_add_eq_sub_sub])

private lemma signChanges_iteratedDeriv_gaussConv_stieltjes {ε : ℝ} (hε : 0 < ε)
    {σ : Measure ℝ≥0} (hσ0 : σ {0} = 0) (hσ_wt : Integrable TauCeti.stieltjesWeight σ)
    (hlt_int : IntegrableOn (fun x : ℝ ↦ TauCeti.laplaceTransform σ x) (Ioi 0)) (n : ℕ) :
    let ρ : Measure ℝ := volume.withDensity
      (fun x ↦ ENNReal.ofReal (if 0 < x then TauCeti.laplaceTransform σ x else 0))
    Real.signChanges
      (iteratedDeriv n (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂ρ)) ≤ n := by
  intro ρ
  let a : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) + 1)⁻¹
  let b : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) + 1
  let σk : ℕ → Measure ℝ := fun k ↦ (σ.restrict (Icc (a k) (b k))).map ((↑) : ℝ≥0 → ℝ)
  have hσk_fin : ∀ k : ℕ, IsFiniteMeasure (σk k) := fun k ↦ by
    have hfin_r : IsFiniteMeasure (σ.restrict (Icc (a k) (b k))) := by
      constructor; rw [Measure.restrict_apply_univ]
      have hle : ENNReal.ofReal ((1 : ℝ) + (b k : ℝ))⁻¹ * σ (Icc (a k) (b k)) ≤
          ∫⁻ t, ENNReal.ofReal (TauCeti.stieltjesWeight t) ∂σ := by
        calc _ = ∫⁻ _ in Icc (a k) (b k),
              ENNReal.ofReal ((1 : ℝ) + (b k : ℝ))⁻¹ ∂σ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in Icc (a k) (b k), ENNReal.ofReal (TauCeti.stieltjesWeight t) ∂σ :=
              setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal <| by
                rw [TauCeti.stieltjesWeight_apply]
                exact inv_anti₀ (by positivity) (add_le_add_right (NNReal.coe_le_coe.mpr ht.2) 1)
          _ ≤ _ := setLIntegral_le_lintegral _ _
      have hmul_lt := hle.trans_lt <| by
        rw [← ofReal_integral_eq_lintegral_ofReal hσ_wt
          (ae_of_all _ fun t ↦ by rw [TauCeti.stieltjesWeight_apply]; positivity)]
        exact ENNReal.ofReal_lt_top
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hmul_lt
      exact lt_irrefl _ hmul_lt
    exact Measure.isFiniteMeasure_map (σ.restrict (Icc (a k) (b k))) ((↑) : ℝ≥0 → ℝ)
  have hσk_supp : ∀ k : ℕ, σk k (Icc (a k : ℝ) (b k : ℝ))ᶜ = 0 := fun k ↦ by
    rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Icc.compl,
      Measure.restrict_apply (measurableSet_Icc.compl.preimage NNReal.continuous_coe.measurable)]
    convert measure_empty (μ := σ); ext t; simp [NNReal.coe_le_coe]
  let gk : ℕ → ℝ → ℝ := fun k y ↦ ∫ t, Real.exp (-(t * y)) ∂(σk k)
  have hgk_eq : ∀ k y, gk k y = ∫ t in Icc (a k) (b k), Real.exp (-(y * (t : ℝ))) ∂σ := fun k y ↦ by
    dsimp only [gk, σk]
    rw [integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring_nf
  have hgk_nn : ∀ k y, 0 ≤ gk k y := fun k y ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hgk_le : ∀ k y, 0 < y → gk k y ≤ TauCeti.laplaceTransform σ y := fun k y hy ↦ by
    rw [hgk_eq k y, TauCeti.laplaceTransform_apply]
    exact setIntegral_le_integral
      (TauCeti.integrable_exp_neg_mul_of_integrable_stieltjesWeight hσ_wt hy)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hgk_tend : ∀ y, 0 < y →
      Tendsto (fun k : ℕ ↦ gk k y) atTop (𝓝 (TauCeti.laplaceTransform σ y)) := fun y hy ↦ by
    have hint_y := TauCeti.integrable_exp_neg_mul_of_integrable_stieltjesWeight hσ_wt hy
    have hstep : Tendsto (fun k : ℕ ↦ ∫ t, (Icc (a k) (b k)).indicator
        (fun s : ℝ≥0 ↦ Real.exp (-(y * (s : ℝ)))) t ∂σ) atTop
        (𝓝 (∫ t, Real.exp (-(y * (t : ℝ))) ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ≥0 ↦ Real.exp (-(y * (t : ℝ))))
        (fun k ↦ hint_y.aestronglyMeasurable.indicator measurableSet_Icc) hint_y
        (fun k ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t)]
          exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) t) ?_
      filter_upwards [show ∀ᵐ t : ℝ≥0 ∂σ, 0 < t by
        rw [ae_iff]; convert hσ0 using 2; ext t; simp [pos_iff_ne_zero]] with t ht
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr ht)
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (t : ℝ)
      filter_upwards [eventually_ge_atTop (max k₁ k₂)] with k hk
      have hmem : t ∈ Icc (a k) (b k) := ⟨by
        rw [← NNReal.coe_le_coe]
        have hk1 : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_of_max_le_left hk) 1
        exact (show (a k : ℝ) ≤ (1 : ℝ) / ((k₁ : ℝ) + 1) by
          simpa [a, one_div] using inv_anti₀ (by positivity) hk1).trans hk₁.le, by
        rw [← NNReal.coe_le_coe]
        have h2 : (k₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hk)
        simp only [b, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]; linarith⟩
      exact (Set.indicator_of_mem hmem (fun s : ℝ≥0 ↦ Real.exp (-(y * (s : ℝ))))).symm
    rw [TauCeti.laplaceTransform_apply]
    exact hstep.congr fun k ↦ by rw [hgk_eq k y, integral_indicator measurableSet_Icc]
  have hgk_cont_Ioi : ∀ k : ℕ, ContinuousOn (gk k) (Ioi 0) := fun k ↦ by
    have := hσk_fin k
    refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun y _ ↦ (by fun_prop : Continuous fun t ↦ Real.exp (-(t * y))).aestronglyMeasurable)
      (fun y hy ↦ ?_) (integrable_const 1) (ae_of_all _ fun t ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn)
    filter_upwards [ae_iff.mpr (hσk_supp k)] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (lt_of_lt_of_le (by positivity : (0 : ℝ) < (a k : ℝ)) ht.1).le hy.le))
  have hgk_int : ∀ k : ℕ, IntegrableOn (gk k) (Ioi 0) := fun k ↦
    hlt_int.mono' ((hgk_cont_Ioi k).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          rw [Real.norm_of_nonneg (hgk_nn k y)]; exact hgk_le k y hy)
  have hlim : ∀ x : ℝ,
      Tendsto (fun k : ℕ ↦ iteratedDeriv n (Real.gaussHalfConv ε (gk k)) x)
        atTop (𝓝 (iteratedDeriv n (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂ρ) x)) := by
    intro x
    obtain ⟨hρ_fin, _, hρ_int⟩ := withDensity_pos_props hlt_int
      (fun y _ ↦ TauCeti.laplaceTransform_nonneg σ y)
    have := hρ_fin
    rw [(contDiff_and_iteratedDeriv_gaussConv_measure hε ρ).2 n x, hρ_int]
    obtain ⟨C, hC_nn, hC⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε n
    have hcn := continuous_iteratedDeriv_gaussKernel ε n
    have htend : Tendsto (fun k : ℕ ↦
        ∫ y in Ioi (0 : ℝ), iteratedDeriv n (Real.gaussKernel ε) (x - y) * gk k y) atTop
        (𝓝 (∫ y in Ioi (0 : ℝ),
          iteratedDeriv n (Real.gaussKernel ε) (x - y) * TauCeti.laplaceTransform σ y)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y : ℝ ↦ C * TauCeti.laplaceTransform σ y)
        (fun k ↦ (hcn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          ((hgk_cont_Ioi k).aestronglyMeasurable measurableSet_Ioi)) (hlt_int.const_mul C) ?_ ?_
      · intro k; filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgk_nn k y)]
        exact mul_le_mul (hC (x - y)) (hgk_le k y hy) (hgk_nn k y) hC_nn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact (hgk_tend y hy).const_mul _
    refine htend.congr fun k ↦ ?_
    obtain ⟨hk_fin, _, hk_int⟩ := withDensity_pos_props (hgk_int k) (fun y _ ↦ hgk_nn k y)
    have := hk_fin
    rw [show Real.gaussHalfConv ε (gk k) = fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂
        volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then gk k y else 0)) from
          funext fun t ↦ by rw [hk_int, Real.gaussHalfConv_apply],
      (contDiff_and_iteratedDeriv_gaussConv_measure hε _).2 n x, hk_int]
  exact Real.signChanges_le_of_tendsto hlim (Eventually.of_forall fun k ↦ by
    have := hσk_fin k
    exact Real.signChanges_iteratedDeriv_gaussHalfConv_le hε
      (by positivity : (0 : ℝ) < (a k : ℝ)) (hσk_supp k) n)

/-- **Kwaśnicki's Gaussian-mollified sign-change bound for finite gamma convolutions**: for any
finite gamma convolution `ν`, variance parameter `ε > 0`, and derivative order `n : ℕ`, the
`n`-th derivative of the Gaussian convolution `x ↦ ∫ y, G_ε(x - y) dν(y)` has at most `n` sign
changes. -/
theorem IsFiniteGammaConv.signChanges_iteratedDeriv_gaussConv_le {ν : Measure ℝ}
    (hν : IsFiniteGammaConv ν) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Real.signChanges
      (iteratedDeriv n (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂ν)) ≤ n := by
  have := hν.isProbabilityMeasure
  obtain ⟨N, μ, hμ_pos, σ, hσ0, hσ_wt, hlt_int, hν_lap⟩ :=
    isFiniteGammaConv_quantile_stieltjes hν
  let ρ : Measure ℝ := volume.withDensity
    (fun x ↦ ENNReal.ofReal (if 0 < x then TauCeti.laplaceTransform σ x else 0))
  obtain ⟨hρ_fin, hρ_supp, hρ_int⟩ := withDensity_pos_props hlt_int
    (fun x _ ↦ TauCeti.laplaceTransform_nonneg σ x)
  have hbuild : ∀ (m : ℕ) (r : Fin m → ℝ), (∀ k, 0 < r k) →
      ∃ η : Measure ℝ, IsFiniteMeasure η ∧ η (Iio 0) = 0 ∧
        (∀ s : ℝ, 0 ≤ s →
          ∫ x, Real.exp (-(s * x)) ∂η =
            (∏ k : Fin m, (1 + s / r k)⁻¹) *
              ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * TauCeti.laplaceTransform σ x) ∧
        Real.signChanges
          (iteratedDeriv n (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂η)) ≤ n := by
    intro m; induction m with
    | zero =>
      intro _ _
      exact ⟨ρ, hρ_fin, hρ_supp, fun s _ ↦ by
          rw [Fin.prod_univ_zero, one_mul]; exact hρ_int _,
        signChanges_iteratedDeriv_gaussConv_stieltjes hε hσ0 hσ_wt hlt_int n⟩
    | succ m ih =>
      intro r hr
      obtain ⟨η, hη_fin, hη_supp, hη_lap, hη_sc⟩ :=
        ih (fun k : Fin m ↦ r k.castSucc) (fun k ↦ hr k.castSucc)
      have := hη_fin; have := isProbabilityMeasure_expMeasure (hr (Fin.last m))
      have hexp_supp : expMeasure (r (Fin.last m)) (Iio 0) = 0 :=
        measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
          (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (r (Fin.last m))))
      refine ⟨expMeasure (r (Fin.last m)) ∗ η, inferInstance,
        measure_Iio_zero_conv_aux hexp_supp hη_supp, ?_, ?_⟩
      · intro s hs
        rw [integral_exp_neg_mul_conv_aux hexp_supp hη_supp hs, hη_lap s hs]
        have hexp_lap : ∫ x, Real.exp (-(s * x)) ∂expMeasure (r (Fin.last m)) =
            (1 + s / r (Fin.last m))⁻¹ := by
          have h := TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one (hr (Fin.last m))
            (by linarith [hr (Fin.last m)] : -s < r (Fin.last m))
          simp only [mgf, id_eq, neg_mul, neg_div, sub_neg_eq_add, Real.rpow_neg_one] at h
          simpa only [expMeasure, neg_mul] using h
        rw [hexp_lap, Fin.prod_univ_castSucc]; ring
      · have hconv :
            (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂(expMeasure (r (Fin.last m)) ∗ η)) =
            Real.expConv (r (Fin.last m)) (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂η) :=
          funext fun x ↦ gaussConv_expMeasure_conv hε (hr (Fin.last m)) η x
        rw [hconv]
        have hcd := contDiff_and_iteratedDeriv_gaussConv_measure hε η
        have hbdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ,
            |iteratedDeriv k (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂η) x| ≤ C := by
          intro k; obtain ⟨C, _, hC⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε k
          refine ⟨C * η.real univ, fun x ↦ ?_⟩
          rw [hcd.2 k x, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hle := integral_mono_ae
            (Integrable.of_bound ((continuous_iteratedDeriv_gaussKernel ε k).comp
              (continuous_const.sub continuous_id) |>.aestronglyMeasurable.norm) C
              (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (x - y)))
            (integrable_const (μ := η) C)
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC (x - y))
          exact hle.trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
        exact (Real.signChanges_iteratedDeriv_expConv_le
          (hr (Fin.last m)) hcd.1 hbdd n).trans hη_sc
  obtain ⟨η, hη_fin, hη_supp, hη_lap, hη_sc⟩ := hbuild N μ hμ_pos
  have := hη_fin
  have hν_eq : ν = η := eq_of_forall_integral_exp_neg_mul_eq hν.measure_Iio_zero hη_supp
    fun s hs ↦ (hν_lap s hs).trans (hη_lap s hs).symm
  rwa [hν_eq]

/-! ### Part 3: Weak and mollifier limits — Kwaśnicki's Bell-Shape Theorem for `IsGGC` -/

private lemma tendsto_div_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c / Real.sqrt ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using Real.sqrt_pos.mpr hε)
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop hc

private lemma abs_pow_le_even_pow_add_one (u : ℝ) (k : ℕ) : |u| ^ k ≤ u ^ (2 * k) + 1 := by
  by_cases hu : |u| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg u) hu).trans
      (by linarith [pow_nonneg (sq_nonneg u) k, pow_mul u 2 k])
  · push Not at hu
    have h1 : |u| ^ k ≤ |u| ^ (2 * k) := pow_le_pow_right₀ hu.le (by omega)
    have h2 : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
    linarith

private lemma integral_indicator_scale {s : Set ℝ} {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, a⁻¹ * s.indicator g (y / a) = ∫ u : ℝ, s.indicator g u := by
  have hch := Measure.integral_comp_mul_left (fun u : ℝ ↦ s.indicator g u) a⁻¹
  rw [inv_inv, abs_of_pos ha, smul_eq_mul] at hch
  rw [integral_const_mul, show (fun y : ℝ ↦ s.indicator g (y / a)) =
    fun y ↦ s.indicator g (a⁻¹ * y) from funext fun y ↦ by rw [div_eq_inv_mul],
    hch, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma gaussConv_tail_tendsto {f : ℝ → ℝ} (hf_cont : Continuous f) {Mf : ℝ}
    (hMf_nn : 0 ≤ Mf) (hMf : ∀ x, |f x| ≤ Mf) (n : ℕ) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ∫ y in (Ioc (-δ) δ)ᶜ,
      iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hiff_Ioc : ∀ {a : ℝ}, 0 < a → ∀ y : ℝ, y ∈ Ioc (-δ) δ ↔ y / a ∈ Ioc (-(δ / a)) (δ / a) :=
    fun {a} ha y ↦ by
      simp only [mem_Ioc, div_le_iff₀ ha, lt_div_iff₀ ha, neg_mul, div_mul_cancel₀ _ ha.ne']
  have hint_prod : ∀ ε : ℝ, 0 < ε →
      Integrable (fun y : ℝ ↦ iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) := fun ε hε ↦
    ((Real.integrable_iteratedDeriv_gaussKernel hε n).norm.const_mul Mf).mono'
      ((continuous_iteratedDeriv_gaussKernel ε n).mul
        (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hMf (x - y)) (abs_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨p, _, hp⟩ := Real.iteratedDeriv_gaussKernel_eq_poly_mul zero_lt_one n
  let dom : ℝ → ℝ := fun u ↦ (|u| / δ) ^ n * |iteratedDeriv n (Real.gaussKernel 1) u|
  have hdom_nn : ∀ u, 0 ≤ dom u := fun _ ↦
    mul_nonneg (pow_nonneg (div_nonneg (abs_nonneg _) hδ.le) _) (abs_nonneg _)
  have hdom_int : Integrable dom volume := by
    let q : Polynomial ℝ := Polynomial.C (δ⁻¹ ^ n) * (Polynomial.X ^ (2 * n) + 1) *
      (∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C |p.coeff i| * (Polynomial.X ^ (2 * i) + 1))
    refine (Real.integrable_poly_mul_exp_neg_sq (b := 1 / 2) (by norm_num) q).mono'
      (((continuous_abs.div_const δ).pow n).mul
        (continuous_iteratedDeriv_gaussKernel 1 n).abs).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hdom_nn u)]; dsimp only [dom]
    rw [hp u, abs_mul, abs_of_pos (Real.exp_pos _), div_pow]
    have hp_le : |p.eval u| ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
        |p.coeff i| * (u ^ (2 * i) + 1) := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_even_pow_add_one u i) (abs_nonneg _)
    have hsum_eval : (∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C |p.coeff i| * (Polynomial.X ^ (2 * i) + 1)).eval u =
        ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (u ^ (2 * i) + 1) := by
      change (Polynomial.evalRingHom u) _ = _; simp [map_sum]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hsum_eval]
    rw [show Real.exp (-(u ^ 2 / (2 * 1))) = Real.exp (-(1 / 2 : ℝ) * u ^ 2) by congr 1; ring,
      div_eq_mul_inv, inv_pow, mul_comm (|u| ^ n)]
    have hfac1 : δ⁻¹ ^ n * |u| ^ n ≤ δ⁻¹ ^ n * (u ^ (2 * n) + 1) :=
      mul_le_mul_of_nonneg_left (abs_pow_le_even_pow_add_one u n)
        (pow_nonneg (inv_nonneg.mpr hδ.le) _)
    have hnn1 : 0 ≤ δ⁻¹ ^ n * (u ^ (2 * n) + 1) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _)
        (by rw [pow_mul]; linarith [pow_nonneg (sq_nonneg u) n])
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul hfac1 hp_le (abs_nonneg _) hnn1) (Real.exp_pos _).le
  have hdom_tend : Tendsto (fun ε : ℝ ↦
      Mf * ∫ u, (Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε))ᶜ.indicator dom u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h0 : Tendsto (fun ε : ℝ ↦
        ∫ u, (Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε))ᶜ.indicator dom u)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℝ))) by simpa using h0.const_mul Mf
    refine tendsto_integral_filter_of_dominated_convergence dom
      (by filter_upwards [self_mem_nhdsWithin] with _ _
          exact hdom_int.aestronglyMeasurable.indicator measurableSet_Ioc.compl)
      (by filter_upwards [self_mem_nhdsWithin] with _ _
          exact ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hdom_nn _) u)]
            exact Set.indicator_le_self' (fun _ _ ↦ hdom_nn _) u) hdom_int
      (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [(tendsto_div_sqrt_atTop hδ).eventually_gt_atTop (|u|)] with ε hε
        exact (Set.indicator_of_notMem (by
          rw [mem_compl_iff, not_not, mem_Ioc]; rw [abs_lt] at hε; exact ⟨hε.1, hε.2.le⟩) dom).symm)
  refine squeeze_zero_norm' ?_ hdom_tend
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hnorm1 : ‖∫ y in (Ioc (-δ) δ)ᶜ, iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)‖ ≤
      Mf * ∫ y in (Ioc (-δ) δ)ᶜ, |iteratedDeriv n (Real.gaussKernel ε) y| := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (hint_prod ε hε).integrableOn.norm
      ((Real.integrable_iteratedDeriv_gaussKernel hε n).abs.const_mul Mf).integrableOn
      measurableSet_Ioc.compl fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hMf (x - y)) (abs_nonneg _)).trans_eq (mul_comm _ _))
  refine hnorm1.trans (mul_le_mul_of_nonneg_left ?_ hMf_nn)
  let S := (Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε))ᶜ
  have hsub : ∫ y in (Ioc (-δ) δ)ᶜ, |iteratedDeriv n (Real.gaussKernel ε) y| =
      (Real.sqrt ε)⁻¹ ^ n *
        ∫ u, S.indicator (fun u ↦ |iteratedDeriv n (Real.gaussKernel 1) u|) u := by
    rw [← integral_indicator measurableSet_Ioc.compl,
      ← integral_indicator_scale (s := S)
        (g := fun u ↦ |iteratedDeriv n (Real.gaussKernel 1) u|) hs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    have hiff : y ∈ (Ioc (-δ) δ)ᶜ ↔ y / Real.sqrt ε ∈ S := not_congr (hiff_Ioc hs y)
    by_cases hy : y ∈ (Ioc (-δ) δ)ᶜ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy),
        iteratedDeriv_gaussKernel_scale hε n y, abs_mul,
        abs_of_pos (pow_pos (inv_pos.mpr hs) _), pow_succ, mul_assoc]
    · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
  rw [hsub, ← integral_const_mul]
  refine integral_mono
    (((Real.integrable_iteratedDeriv_gaussKernel zero_lt_one n).abs.indicator
      measurableSet_Ioc.compl).const_mul _)
    (hdom_int.indicator measurableSet_Ioc.compl) fun u ↦ ?_
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    have habs : δ / Real.sqrt ε ≤ |u| := by
      simp only [S, mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hu
      exact hu.elim (fun h1 ↦ (show δ / Real.sqrt ε ≤ -u by linarith).trans (neg_le_abs u))
        fun h2 ↦ h2.le.trans (le_abs_self u)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) ?_ n) (abs_nonneg _)
    rw [le_div_iff₀ hδ, mul_comm]; exact (div_eq_mul_inv δ (Real.sqrt ε) ▸ habs)
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (by exact hu : u ∉ _), mul_zero]

private lemma gaussConv_ibp_interval {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    (n : ℕ) (x δ ε : ℝ) :
    (∫ y in (-δ)..δ, iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) =
      (∑ k ∈ Finset.range n,
        (iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) δ * iteratedDeriv k f (x - δ) -
         iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) (-δ) * iteratedDeriv k f (x + δ))) +
      ∫ y in (-δ)..δ, Real.gaussKernel ε y * iteratedDeriv n f (x - y) := by
  have hf_cont : ∀ k : ℕ, Continuous (fun y ↦ iteratedDeriv k f (x - y)) := fun k ↦
    (hf_diff.continuous_iteratedDeriv k (by norm_cast; exact le_top)).comp
      (continuous_const.sub continuous_id)
  have hstep : ∀ (m k : ℕ),
      (∫ y in (-δ)..δ, iteratedDeriv (m + 1) (Real.gaussKernel ε) y * iteratedDeriv k f (x - y)) =
        (iteratedDeriv m (Real.gaussKernel ε) δ * iteratedDeriv k f (x - δ) -
         iteratedDeriv m (Real.gaussKernel ε) (-δ) * iteratedDeriv k f (x + δ)) +
        ∫ y in (-δ)..δ, iteratedDeriv m (Real.gaussKernel ε) y *
          iteratedDeriv (k + 1) f (x - y) := fun m k ↦ by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := -δ) (b := δ) (u := fun y ↦ iteratedDeriv k f (x - y))
      (u' := fun y ↦ -iteratedDeriv (k + 1) f (x - y))
      (v := fun y ↦ iteratedDeriv m (Real.gaussKernel ε) y)
      (v' := fun y ↦ iteratedDeriv (m + 1) (Real.gaussKernel ε) y)
      (hf_cont k).continuousOn (continuous_iteratedDeriv_gaussKernel ε m).continuousOn
      (fun y _ ↦ by
        rw [iteratedDeriv_succ]
        simpa [Function.comp_def] using
          (hf_diff.differentiable_iteratedDeriv k
            (by norm_cast; exact ENat.natCast_lt_top k) (x - y)).hasDerivAt.comp y
            ((hasDerivAt_const y x).sub (hasDerivAt_id y)))
      (fun y _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((Real.contDiff_gaussKernel ε).differentiable_iteratedDeriv m
          (by norm_cast; exact ENat.natCast_lt_top m) y).hasDerivAt)
      ((hf_cont (k + 1)).neg.intervalIntegrable _ _)
      ((continuous_iteratedDeriv_gaussKernel ε (m + 1)).intervalIntegrable _ _)
    simp only [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h1
    rw [intervalIntegral.integral_congr (g := fun y ↦ iteratedDeriv k f (x - y) *
          iteratedDeriv (m + 1) (Real.gaussKernel ε) y) (fun _ _ ↦ mul_comm _ _), h1,
      intervalIntegral.integral_congr (g := fun y ↦ iteratedDeriv m (Real.gaussKernel ε) y *
        iteratedDeriv (k + 1) f (x - y)) (fun _ _ ↦ mul_comm _ _)]; ring
  have hind : ∀ j ≤ n,
      (∫ y in (-δ)..δ, iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) =
        (∑ k ∈ Finset.range j,
          (iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) δ * iteratedDeriv k f (x - δ) -
           iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) (-δ) * iteratedDeriv k f (x + δ))) +
        ∫ y in (-δ)..δ, iteratedDeriv (n - j) (Real.gaussKernel ε) y *
          iteratedDeriv j f (x - y) := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ r ih =>
      rw [ih (Nat.le_of_succ_le hj), show n - r = (n - (r + 1)) + 1 by omega,
        hstep (n - (r + 1)) r, show n - (r + 1) = n - 1 - r by omega, Finset.sum_range_succ]; ring
  simpa only [Nat.sub_self, iteratedDeriv_zero] using hind n le_rfl

private lemma tendsto_iteratedDeriv_gaussKernel_nhdsGT_zero (m : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ ↦ iteratedDeriv m (Real.gaussKernel ε) c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨p, _, hp⟩ := Real.iteratedDeriv_gaussKernel_eq_poly_mul zero_lt_one m
  let q : Polynomial ℝ := Polynomial.C ((|c|⁻¹) ^ (m + 1)) * Polynomial.X ^ (m + 1) *
    (if 0 < c then p else p.comp (-Polynomial.X))
  refine ((Real.tendsto_poly_mul_exp_neg_sq_atTop (b := 1 / 2) (by norm_num) q).comp
    (tendsto_div_sqrt_atTop (abs_pos.mpr hc))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [iteratedDeriv_gaussKernel_scale hε m c, hp (c / Real.sqrt ε)]
  have hsq : -(1 / 2 : ℝ) * (|c| / Real.sqrt ε) ^ 2 = -((c / Real.sqrt ε) ^ 2 / (2 * 1)) := by
    rw [div_pow, sq_abs]; ring
  have hpow_id : (|c|⁻¹) ^ (m + 1) * (|c| / Real.sqrt ε) ^ (m + 1) =
      (Real.sqrt ε)⁻¹ ^ (m + 1) := by
    rw [← mul_pow, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul]
  simp only [Function.comp_apply, q, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hsq, hpow_id]
  split_ifs with hc_pos
  · rw [abs_of_pos hc_pos]; ring
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hc_pos) hc), Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X,
      show -(-c / Real.sqrt ε) = c / Real.sqrt ε by ring]; ring

private lemma tendsto_integral_Ioc_gaussKernel_nhdsGT_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioc (-δ) δ, Real.gaussKernel ε y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hch : ∀ ε : ℝ, 0 < ε → ∫ y in Ioc (-δ) δ, Real.gaussKernel ε y =
      ∫ u, (Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε)).indicator (Real.gaussKernel 1) u := by
    intro ε hε; have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    let I := Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε)
    have hiff_Ioc : ∀ y : ℝ, y ∈ Ioc (-δ) δ ↔ y / Real.sqrt ε ∈ I := fun y ↦ by
      simp only [I, mem_Ioc, div_le_iff₀ hs, lt_div_iff₀ hs, neg_mul, div_mul_cancel₀ _ hs.ne']
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator_scale (s := I) (g := Real.gaussKernel 1) hs]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    have hsc : Real.gaussKernel ε y = (Real.sqrt ε)⁻¹ * Real.gaussKernel 1 (y / Real.sqrt ε) := by
      simpa [iteratedDeriv_zero] using iteratedDeriv_gaussKernel_scale hε 0 y
    by_cases hy : y ∈ Ioc (-δ) δ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hiff_Ioc y).mp hy), hsc]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (mt (hiff_Ioc y).mpr hy : y / Real.sqrt ε ∉ I), mul_zero]
  have hgk1_nn : ∀ u, 0 ≤ Real.gaussKernel 1 u := fun _ ↦ by
    simp only [Real.gaussKernel_apply]; positivity
  have hlim1 : Tendsto (fun ε : ℝ ↦
      ∫ u, (Ioc (-(δ / Real.sqrt ε)) (δ / Real.sqrt ε)).indicator (Real.gaussKernel 1) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u : ℝ, Real.gaussKernel 1 u)) :=
    tendsto_integral_filter_of_dominated_convergence (Real.gaussKernel 1)
      (by filter_upwards [self_mem_nhdsWithin] with _ _
          exact (Real.contDiff_gaussKernel 1).continuous.aestronglyMeasurable.indicator
            measurableSet_Ioc)
      (by filter_upwards [self_mem_nhdsWithin] with _ _
          exact ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hgk1_nn _) u)]
            exact Set.indicator_le_self' (fun _ _ ↦ hgk1_nn _) u)
      (by simpa [iteratedDeriv_zero] using Real.integrable_iteratedDeriv_gaussKernel zero_lt_one 0)
      (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [(tendsto_div_sqrt_atTop hδ).eventually_gt_atTop (|u|)] with ε hε
        exact (Set.indicator_of_mem (by rw [abs_lt] at hε; exact ⟨hε.1, hε.2.le⟩) _).symm)
  rw [integral_gaussKernel zero_lt_one] at hlim1
  exact hlim1.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hch ε hε).symm)

private lemma gaussConv_mollifier_tendsto {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_tendsto : Tendsto f (cocompact ℝ) (𝓝 0))
    (hf_int : Integrable f volume) (n : ℕ) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ iteratedDeriv n
        (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂
          (volume.withDensity fun z ↦ ENNReal.ofReal (f z))) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv n f x)) := by
  let μ : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (f z))
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_abs_le_of_continuous_tendsto_cocompact
    hf_diff.continuous hf_tendsto
  have hrew : ∀ ε : ℝ, 0 < ε →
      iteratedDeriv n (fun t ↦ ∫ y, Real.gaussKernel ε (t - y) ∂μ) x =
        ∫ y : ℝ, iteratedDeriv n (Real.gaussKernel ε) y * f (x - y) := fun ε hε ↦ by
    rw [(contDiff_and_iteratedDeriv_gaussConv_measure hε μ).2 n x,
      integral_withDensity_eq_integral_toReal_smul₀ hf_int.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae (g := fun y ↦ iteratedDeriv n (Real.gaussKernel ε) (x - y) * f y)
        (ae_of_all _ fun y ↦ by simp [ENNReal.toReal_ofReal (hf_nonneg y), mul_comm]),
      ← integral_sub_left_eq_self
        (fun y : ℝ ↦ iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) volume x]
    congr 1; ext y; simp
  have hint_prod : ∀ ε : ℝ, 0 < ε →
      Integrable (fun y : ℝ ↦ iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)) := fun ε hε ↦
    ((Real.integrable_iteratedDeriv_gaussKernel hε n).norm.const_mul Mf).mono'
      ((continuous_iteratedDeriv_gaussKernel ε n).mul
        (hf_diff.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hMf (x - y)) (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hf_cont : Continuous (fun y ↦ iteratedDeriv n f (x - y)) :=
    (hf_diff.continuous_iteratedDeriv n (by norm_cast; exact le_top)).comp
      (continuous_const.sub continuous_id)
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ', hδ', hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((hf_diff.continuous_iteratedDeriv n (by norm_cast; exact le_top)).continuousAt (x := x))
    (η / 4) (by linarith)
  let δ : ℝ := δ' / 2; have hδ : 0 < δ := half_pos hδ'
  have hsum_tend : Tendsto (fun ε : ℝ ↦ ∑ k ∈ Finset.range n,
      (iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) δ * iteratedDeriv k f (x - δ) -
       iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) (-δ) * iteratedDeriv k f (x + δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range n, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun k _ ↦ by
      simpa using
        ((tendsto_iteratedDeriv_gaussKernel_nhdsGT_zero (n - 1 - k) hδ.ne').mul_const _).sub
        ((tendsto_iteratedDeriv_gaussKernel_nhdsGT_zero (n - 1 - k)
          (neg_ne_zero.mpr hδ.ne')).mul_const _)
  have hev_sum := (Metric.tendsto_nhds.mp hsum_tend) (η / 4) (by linarith)
  have hev_tail := (Metric.tendsto_nhds.mp
    (gaussConv_tail_tendsto hf_diff.continuous hMf_nn hMf n x hδ)) (η / 4) (by linarith)
  have hev_mass := (Metric.tendsto_nhds.mp
    (by simpa using (((tendsto_integral_Ioc_gaussKernel_nhdsGT_zero hδ).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const |iteratedDeriv n f x|) :
      Tendsto (fun ε : ℝ ↦ |(∫ y in Ioc (-δ) δ, Real.gaussKernel ε y) - 1| *
        |iteratedDeriv n f x|) (𝓝[>] (0 : ℝ)) (𝓝 0))) (η / 4) (by linarith)
  filter_upwards [self_mem_nhdsWithin, hev_sum, hev_tail, hev_mass] with ε hε h1 h2 h3
  rw [hrew ε hε, Real.dist_eq, (integral_add_compl measurableSet_Ioc (hint_prod ε hε)).symm,
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
    gaussConv_ibp_interval hf_diff n x δ ε, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have hmain_err : |((∫ y in Ioc (-δ) δ, Real.gaussKernel ε y * iteratedDeriv n f (x - y)) -
      iteratedDeriv n f x)| ≤ η / 4 +
      |(∫ y in Ioc (-δ) δ, Real.gaussKernel ε y) - 1| * |iteratedDeriv n f x| := by
    have hg_cont := (Real.contDiff_gaussKernel ε).continuous
    have hdiff_id : (∫ y in Ioc (-δ) δ, Real.gaussKernel ε y * iteratedDeriv n f (x - y)) -
        iteratedDeriv n f x =
        (∫ y in Ioc (-δ) δ,
          Real.gaussKernel ε y * (iteratedDeriv n f (x - y) - iteratedDeriv n f x)) +
        ((∫ y in Ioc (-δ) δ, Real.gaussKernel ε y) - 1) * iteratedDeriv n f x := by
      have hfn_int : IntegrableOn (fun y ↦ Real.gaussKernel ε y * iteratedDeriv n f (x - y))
          (Ioc (-δ) δ) := (hg_cont.mul hf_cont).integrableOn_Ioc
      simp_rw [mul_sub]
      rw [integral_sub hfn_int (hg_cont.integrableOn_Ioc.mul_const _), integral_mul_const]; ring
    rw [hdiff_id]; refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
    have hker_nn : ∀ y : ℝ, 0 ≤ Real.gaussKernel ε y := fun _ ↦ by
      simp only [Real.gaussKernel_apply]; positivity
    have hloc : |∫ y in Ioc (-δ) δ, Real.gaussKernel ε y *
        (iteratedDeriv n f (x - y) - iteratedDeriv n f x)| ≤
        (η / 4) * ∫ y in Ioc (-δ) δ, Real.gaussKernel ε y := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hg_cont.mul (hf_cont.sub continuous_const)).integrableOn_Ioc.norm
        (hg_cont.integrableOn_Ioc.const_mul (η / 4)) measurableSet_Ioc fun y hy ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_nn y)]
      have hdist : dist (x - y) x < δ' := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_lt]
        exact ⟨by linarith [hy.1, show δ = δ' / 2 from rfl],
          by linarith [hy.2, show δ = δ' / 2 from rfl]⟩
      exact (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ_ball hdist).le)
        (hker_nn y)).trans_eq (mul_comm _ _)
    have hmass_le1 : ∫ y in Ioc (-δ) δ, Real.gaussKernel ε y ≤ 1 :=
      (setIntegral_le_integral (by simpa [iteratedDeriv_zero] using
        Real.integrable_iteratedDeriv_gaussKernel hε 0) (ae_of_all _ hker_nn)).trans_eq
        (integral_gaussKernel hε)
    exact hloc.trans ((mul_le_mul_of_nonneg_left hmass_le1 (by linarith)).trans_eq (mul_one _))
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3
  have h3' : |(∫ y in Ioc (-δ) δ, Real.gaussKernel ε y) - 1| * |iteratedDeriv n f x| < η / 4 := by
    rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h3
  set A := ∑ k ∈ Finset.range n,
      (iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) δ * iteratedDeriv k f (x - δ) -
       iteratedDeriv (n - 1 - k) (Real.gaussKernel ε) (-δ) * iteratedDeriv k f (x + δ))
  set B := ∫ y in Ioc (-δ) δ, Real.gaussKernel ε y * iteratedDeriv n f (x - y)
  set C := ∫ y in (Ioc (-δ) δ)ᶜ, iteratedDeriv n (Real.gaussKernel ε) y * f (x - y)
  rw [show A + B + C - iteratedDeriv n f x = A + (B - iteratedDeriv n f x) + C by ring]
  have htri := (abs_add_le (A + (B - iteratedDeriv n f x)) C).trans
    (add_le_add_left (abs_add_le A (B - iteratedDeriv n f x)) |C|)
  linarith

/-- **Kwaśnicki's Bell-Shape Theorem for Generalized Gamma Convolutions**: every smooth
nonnegative density `f : ℝ → ℝ` vanishing at `±∞` of a generalized gamma convolution is
bell-shaped. -/
theorem IsGGC.isBellShaped_of_withDensity {μ : Measure ℝ} (hμ : IsGGC μ)
    {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ∞ f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_tendsto : Tendsto f (cocompact ℝ) (𝓝 0))
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Real.IsBellShaped f := by
  have hμ_prob := hμ.isProbabilityMeasure
  have hf_int : Integrable f volume := ⟨hf_diff.continuous.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg),
      show ∫⁻ x, ENNReal.ofReal (f x) = μ univ by
        rw [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ], measure_univ]
    exact ENNReal.one_lt_top⟩
  have hf_ne : ∃ t : ℝ, f t ≠ 0 := by
    by_contra h; push Not at h
    have h0 : μ univ = 0 := by
      rw [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; simp [h]
    rw [measure_univ] at h0; exact one_ne_zero h0
  refine Real.isBellShaped_of_signChanges_le hf_diff hf_nonneg hf_ne hf_tendsto fun n ↦ ?_
  have hsc_eps : ∀ ε : ℝ, 0 < ε →
      Real.signChanges
        (iteratedDeriv n (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂μ)) ≤ n := by
    intro ε hε
    obtain ⟨ν, hν_fin, hν_tend⟩ := hμ.exists_seq_isFiniteGammaConv
    refine Real.signChanges_le_of_tendsto (F := atTop) (fun x ↦ ?_)
      (Eventually.of_forall fun k ↦
        IsFiniteGammaConv.signChanges_iteratedDeriv_gaussConv_le (hν_fin k) hε n)
    obtain ⟨C, _, hC⟩ := exists_abs_iteratedDeriv_gaussKernel_le hε n
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend)
      (BoundedContinuousFunction.mkOfBound
        ⟨fun y ↦ iteratedDeriv n (Real.gaussKernel ε) (x - y),
          (continuous_iteratedDeriv_gaussKernel ε n).comp
            (continuous_const.sub continuous_id)⟩ (2 * C) fun y₁ y₂ ↦ by
          change |iteratedDeriv n (Real.gaussKernel ε) (x - y₁) -
            iteratedDeriv n (Real.gaussKernel ε) (x - y₂)| ≤ 2 * C
          exact (abs_sub _ _).trans (by linarith [hC (x - y₁), hC (x - y₂)]))
    rw [(contDiff_and_iteratedDeriv_gaussConv_measure hε μ).2 n x]
    refine hweak.congr fun k ↦ ?_
    have := (hν_fin k).isProbabilityMeasure
    rw [(contDiff_and_iteratedDeriv_gaussConv_measure hε (ν k)).2 n x]; rfl
  exact Real.signChanges_le_of_tendsto
    (fun x ↦ by simpa [← hμ_eq] using
      gaussConv_mollifier_tendsto hf_diff hf_nonneg hf_tendsto hf_int n x)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using hsc_eps ε hε)

/-- Positive-scalar-multiple convenience form of `IsGGC.isBellShaped_of_withDensity`. -/
theorem IsGGC.isBellShaped_of_const_mul_withDensity {μ : Measure ℝ} (hμ : IsGGC μ)
    {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_tendsto : Tendsto f (cocompact ℝ) (𝓝 0))
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (c * f x))) :
    Real.IsBellShaped f := by
  have hcf : Real.IsBellShaped (fun x ↦ c * f x) :=
    IsGGC.isBellShaped_of_withDensity hμ (contDiff_const.mul hf_diff)
      (fun x ↦ mul_nonneg hc.le (hf_nonneg x)) (by simpa using hf_tendsto.const_mul c) hμ_eq
  simpa [inv_mul_cancel_left₀ hc.ne'] using hcf.const_mul (inv_pos.mpr hc)

/-- Concrete positive witness: the Gaussian mollification of `expMeasure 1` has `n`-th derivative
with at most `n` sign changes for every `ε > 0` and `n : ℕ`. -/
theorem signChanges_iteratedDeriv_gaussConv_expMeasure_one_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Real.signChanges
      (iteratedDeriv n (fun x ↦ ∫ y, Real.gaussKernel ε (x - y) ∂expMeasure 1)) ≤ n :=
  IsFiniteGammaConv.signChanges_iteratedDeriv_gaussConv_le
    (IsFiniteGammaConv.gamma zero_lt_one zero_lt_one) hε n

end PaperLib.ProbabilityTheory
