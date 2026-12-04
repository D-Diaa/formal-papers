module

public import PaperLib.NumberTheory.LSeries.RiemannXi.MellinTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Taylor Moments $\gamma(n)$ of the Completed Riemann Zeta Function at $s = 1/2$

This module establishes the integral representations, strict positivity, entire/local power-series
identities, and exact theta-moment formulas for the central Taylor coefficients $\gamma(n)$ of the
Riemann $\xi$-function:

1. **Kernel-Moment Definition and Positivity (`riemannXiGamma`, `riemannXiGamma_pos`)**:
   $$\gamma(n) := \frac{16\,n!}{(2n)!} \int_1^\infty (\log x)^{2n}\, x^{-1/2}\, \Phi(x)\,dx > 0,$$
   where $\Phi(x) = \mathrm{riemannXiKernel}(x) = 4 x^4 \psi''(x^2) + 6 x^2 \psi'(x^2) > 0$.
2. **Entire Taylor Expansion (`hasSum_riemannXiGamma`)**:
   For every $z \in \mathbb{C}$,
   $$\sum_{n=0}^\infty \frac{\gamma(n)}{n!}\, z^{2n} = 8\,\xi\!\left(\frac{1}{2} + z\right),$$
   which equals $(-1 + 4 z^2)\,\Lambda(1/2 + z)$ whenever $z \ne \pm 1/2$.
3. **Jacobi Theta Moment $F(u)$ and Derivatives $\Lambda^{(k)}(1/2)$ (`riemannThetaMoment`,
   `iteratedDeriv_completedRiemannZeta_half_even`, `riemannXiGamma_eq_riemannThetaMoment`)**:
   With $F(u) := \int_1^\infty (\log t)^u t^{-3/4} \psi(t)\,dt > 0$ ($u \ge 0$), all odd
   derivatives $\Lambda^{(2m+1)}(1/2)$ vanish, even derivatives satisfy
   $$\Lambda^{(2m)}\!\left(\frac{1}{2}\right) = -2^{2m+2}(2m)! + \frac{F(2m)}{2^{2m-1}}
     \qquad (m \ge 0),$$
   and for every $n \ge 1$,
   $$\gamma(n) = \frac{n!}{(2n)!}\,\frac{32\binom{2n}{2} F(2n - 2) - F(2n)}{2^{2n - 1}}.$$

## Main declarations

* `riemannXiGamma`, `riemannXiGamma_pos`, `hasSum_riemannXiGamma`,
  `hasSum_riemannXiGamma_completedRiemannZeta`.
* `riemannThetaMoment`, `riemannThetaMoment_pos`, `riemannThetaMoment_one_lt_one`.
* `iteratedDeriv_completedRiemannZeta_half_odd`,
  `iteratedDeriv_completedRiemannZeta_half_even`,
  `iteratedDeriv_completedRiemannZeta_half_of_even_pos`.
* `riemannXiGamma_eq_completedRiemannZeta_iteratedDeriv`,
  `riemannXiGamma_eq_riemannThetaMoment`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

/-! ### 1. Elementary Exponential Dominated-Convergence and Power-Series Uniqueness Helpers -/

private lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    x ^ N ≤ (N.factorial : ℝ) * Real.exp x := by
  have hsum : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hterm : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
    have h1 := sum_le_hasSum ({N} : Finset ℕ) (fun k _ ↦ by positivity) hsum
    simpa using h1
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rwa [div_le_iff₀ hfac_pos, mul_comm] at hterm

private lemma hasSum_even_cosh_cexp (w : ℂ) :
    HasSum (fun n : ℕ ↦ (2 : ℂ) * w ^ (2 * n) / ((2 * n).factorial : ℂ))
      (Complex.exp w + Complex.exp (-w)) := by
  have h1 : HasSum (fun k : ℕ ↦ w ^ k / (k.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have h2 : HasSum (fun k : ℕ ↦ (-w) ^ k / (k.factorial : ℂ)) (Complex.exp (-w)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-w)
  have hadd := h1.add h2
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    have h' : 2 * a = 2 * b := hab
    omega
  have hcomp : HasSum
      ((fun k : ℕ ↦ w ^ k / (k.factorial : ℂ) + (-w) ^ k / (k.factorial : ℂ)) ∘
        fun n : ℕ ↦ 2 * n)
      (Complex.exp w + Complex.exp (-w)) := by
    refine (hinj.hasSum_iff ?_).mpr hadd
    intro k hk
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · exact False.elim (hk ⟨n, rfl⟩)
    · have hodd : (-w) ^ (2 * n + 1) = -w ^ (2 * n + 1) := by
        rw [pow_succ, pow_succ, neg_eq_neg_one_mul w, mul_pow, Even.neg_one_pow ⟨n, by ring⟩]
        ring
      rw [hodd]
      ring
  refine hcomp.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def]
  have hev : (-w) ^ (2 * n) = w ^ (2 * n) := by
    rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow ⟨n, by ring⟩, one_mul]
  rw [hev]
  ring

private lemma summable_even_cosh_bound (R u : ℝ) (hR : 0 ≤ R) (hu : 0 ≤ u) :
    Summable (fun n : ℕ ↦ 2 * (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
      (∑' n : ℕ, 2 * (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ)) ≤
        2 * Real.exp (R * u) := by
  have hexp : HasSum (fun k : ℕ ↦ (R * u) ^ k / (k.factorial : ℝ)) (Real.exp (R * u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (R * u)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    have h' : 2 * a = 2 * b := hab
    omega
  have hsub : Summable (fun n : ℕ ↦ (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    hexp.summable.comp_injective hinj
  have hsum2 : Summable (fun n : ℕ ↦ 2 * (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    simpa [mul_div_assoc] using hsub.mul_left 2
  refine ⟨hsum2, ?_⟩
  have hle : (∑' n : ℕ, (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ)) ≤ Real.exp (R * u) := by
    refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun F ↦ ?_
    calc
      (∑ n ∈ F, (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ))
        = ∑ k ∈ F.image (fun n : ℕ ↦ 2 * n), (R * u) ^ k / (k.factorial : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ ↦ (R * u) ^ k / (k.factorial : ℝ))
              fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ Real.exp (R * u) :=
            sum_le_hasSum (F.image fun n : ℕ ↦ 2 * n) (fun k _ ↦ by positivity) hexp
  calc
    (∑' n : ℕ, 2 * (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ))
      = 2 * ∑' n : ℕ, (R * u) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
          simp_rw [mul_div_assoc, tsum_mul_left]
    _ ≤ 2 * Real.exp (R * u) := mul_le_mul_of_nonneg_left hle zero_le_two

/-- If $\sum_{k=0}^\infty d_k z^k = 0$ for all $\|z\| < R$ ($R > 0$), then $d_k = 0$ for every
$k \in \mathbb{N}$. -/
private lemma eq_zero_of_hasSum_pow_eq_zero {d : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k : ℕ ↦ d k * z ^ k) 0) :
    ∀ k : ℕ, d k = 0 := by
  set r₀ : ℝ := 3 * R / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < R := by dsimp [r₀]; linarith
  have hlim0 : Tendsto (fun j : ℕ ↦ ‖d j * (r₀ : ℂ) ^ j‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp
      ((hsum (r₀ : ℂ)
        (by rw [Complex.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)).summable.tendsto_atTop_zero)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim0 1 one_pos
  let B : ℝ := 1 + ∑ j ∈ Finset.range N₀, ‖d j‖ * r₀ ^ j
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, ‖d j‖ * r₀ ^ j :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [B]; linarith
  have hdj_bound : ∀ j : ℕ, ‖d j‖ * r₀ ^ j ≤ B := by
    intro j
    by_cases hj : j < N₀
    · have hmem : j ∈ Finset.range N₀ := Finset.mem_range.mpr hj
      have hsingle : ‖d j‖ * r₀ ^ j ≤ ∑ i ∈ Finset.range N₀, ‖d i‖ * r₀ ^ i :=
        Finset.single_le_sum (f := fun i : ℕ ↦ ‖d i‖ * r₀ ^ i) (fun i _ ↦ by positivity) hmem
      dsimp [B]; linarith
    · have h1 := hN₀ j (not_lt.mp hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_of_nonneg hr₀_pos.le] at h1
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N₀, ‖d i‖ * r₀ ^ i :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp [B]; linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hdk
    have htail_bound : ∀ x : ℝ, 0 < x → x ≤ R / 2 →
        ‖d k‖ ≤ (3 * B / r₀ ^ (k + 1)) * x := by
      intro x hx_pos hx_le
      have hx_lt_R : ‖(x : ℂ)‖ < R := by
        rw [Complex.norm_of_nonneg hx_pos.le]; linarith
      have hx_sum := hsum (x : ℂ) hx_lt_R
      have hshift := (hasSum_nat_add_iff' (k + 1)).mpr hx_sum
      have hprefix : ∑ i ∈ Finset.range (k + 1), d i * (x : ℂ) ^ i = d k * (x : ℂ) ^ k := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      rw [hprefix, zero_sub] at hshift
      have hratio_le : x / r₀ ≤ 2 / 3 := by
        rw [div_le_iff₀ hr₀_pos]
        dsimp [r₀]
        linarith
      have hratio_nn : 0 ≤ x / r₀ := div_nonneg hx_pos.le hr₀_pos.le
      have hterm_norm : ∀ m : ℕ,
          ‖d (m + (k + 1)) * (x : ℂ) ^ (m + (k + 1))‖ ≤
            (B * x ^ (k + 1) / r₀ ^ (k + 1)) * (2 / 3 : ℝ) ^ m := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hx_pos.le]
        have hbd := hdj_bound (m + (k + 1))
        have hd_le : ‖d (m + (k + 1))‖ ≤ B / r₀ ^ (m + (k + 1)) :=
          (le_div_iff₀ (pow_pos hr₀_pos _)).mpr hbd
        calc
          ‖d (m + (k + 1))‖ * x ^ (m + (k + 1))
            ≤ (B / r₀ ^ (m + (k + 1))) * x ^ (m + (k + 1)) :=
              mul_le_mul_of_nonneg_right hd_le (by positivity)
          _ = (B * x ^ (k + 1) / r₀ ^ (k + 1)) * (x / r₀) ^ m := by
              rw [pow_add r₀ m (k + 1), pow_add x m (k + 1), div_pow x r₀ m]
              ring
          _ ≤ (B * x ^ (k + 1) / r₀ ^ (k + 1)) * (2 / 3 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio_le m) (by positivity)
      have hgeom : HasSum (fun m : ℕ ↦ (2 / 3 : ℝ) ^ m) 3 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        norm_num at h
        exact h
      have hmaj := hgeom.mul_left (B * x ^ (k + 1) / r₀ ^ (k + 1))
      have hnorm_sum : ‖-(d k * (x : ℂ) ^ k)‖ ≤ (B * x ^ (k + 1) / r₀ ^ (k + 1)) * 3 := by
        rw [← hshift.tsum_eq]
        exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          hterm_norm hmaj.summable)).trans
          ((Summable.tsum_le_tsum hterm_norm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hmaj.summable)
            hmaj.summable).trans (le_of_eq hmaj.tsum_eq))
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hx_pos.le, pow_succ x k] at hnorm_sum
      have hxk_pos : 0 < x ^ k := pow_pos hx_pos k
      have hcancel : ‖d k‖ * x ^ k ≤ ((3 * B / r₀ ^ (k + 1)) * x) * x ^ k := by
        calc
          ‖d k‖ * x ^ k ≤ (B * (x ^ k * x) / r₀ ^ (k + 1)) * 3 := hnorm_sum
          _ = ((3 * B / r₀ ^ (k + 1)) * x) * x ^ k := by ring
      exact le_of_mul_le_mul_right hcancel hxk_pos
    have hdk_pos : 0 < ‖d k‖ := norm_pos_iff.mpr hdk
    set K : ℝ := 3 * B / r₀ ^ (k + 1)
    have hK_pos : 0 < K := by positivity
    set x₀ : ℝ := min (R / 2) (‖d k‖ / (2 * K))
    have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
    have hx₀_le : x₀ ≤ R / 2 := min_le_left _ _
    have hx₀_lt : K * x₀ ≤ ‖d k‖ / 2 := by
      have h1 : x₀ ≤ ‖d k‖ / (2 * K) := min_le_right _ _
      calc
        K * x₀ ≤ K * (‖d k‖ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = ‖d k‖ / 2 := by field_simp [hK_pos.ne']
    linarith [htail_bound x₀ hx₀_pos hx₀_le]

/-- If $f$ is complex differentiable on $B(c, R)$ ($R > 0$) and
$f(c + z) = \sum_{k=0}^\infty a_k z^k$ for all $\|z\| < R$, then $f^{(k)}(c) = k!\, a_k$ for every
$k \in \mathbb{N}$. -/
private lemma iteratedDeriv_eq_of_hasSum_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} {a : ℕ → ℂ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (ha : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k : ℕ ↦ a k * z ^ k) (f (c + z))) :
    ∀ k : ℕ, iteratedDeriv k f c = (k.factorial : ℂ) * a k := by
  have hdiff_zero : ∀ z : ℂ, ‖z‖ < R →
      HasSum (fun k : ℕ ↦ (a k - (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c) * z ^ k) 0 := by
    intro z hz
    have hmem : c + z ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_self_add_left]
      exact hz
    have htaylor := Complex.hasSum_taylorSeries_on_ball hf hmem
    have htaylor' : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f c) * z ^ k) (f (c + z)) := by
      refine htaylor.congr_fun fun k ↦ ?_
      simp only [add_sub_cancel_left, smul_eq_mul]
      ring
    have hsub := (ha z hz).sub htaylor'
    rw [sub_self] at hsub
    exact hsub.congr_fun fun k ↦ by ring
  intro k
  have hk0 := eq_zero_of_hasSum_pow_eq_zero hR hdiff_zero k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have heq : a k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c := sub_eq_zero.mp hk0
  rw [heq, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]

private lemma continuousOn_log_Ioi_one : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
  Real.continuousOn_log.mono fun _ (hx : 1 < _) (hx0 : _ = 0) ↦ by linarith

private lemma Ioi_one_subset_Ioi_zero : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) :=
  fun _ (hx : 1 < _) ↦ zero_lt_one.trans hx

/-! ### 2. Kernel Moment $\gamma(n)$, Positivity, and Entire Taylor Series -/

/-- **Central Riemann $\xi$ Taylor Moment Sequence $\gamma(n)$**:
$$\gamma(n) := \frac{16\,n!}{(2n)!} \int_1^\infty (\log x)^{2n}\, x^{-1/2}\, \Phi(x)\,dx,$$
where $\Phi(x) = \mathrm{riemannXiKernel}(x) = 4 x^4 \psi''(x^2) + 6 x^2 \psi'(x^2) > 0$. -/
noncomputable def riemannXiGamma (n : ℕ) : ℝ :=
  (16 * (n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
    ∫ x in Ioi (1 : ℝ), (Real.log x) ^ (2 * n) * (Real.sqrt x)⁻¹ * riemannXiKernel x

/-- Definitional unfolding of `riemannXiGamma`. -/
theorem riemannXiGamma_def (n : ℕ) :
    riemannXiGamma n =
      (16 * (n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        ∫ x in Ioi (1 : ℝ), (Real.log x) ^ (2 * n) * (Real.sqrt x)⁻¹ * riemannXiKernel x :=
  rfl

/-- Integrability of $x \mapsto (\log x)^m e^{A \log x} x^{-1/2} \Phi(x)$ on $(1, \infty)$ for
every $m \in \mathbb{N}$ and $A \ge 0$. -/
theorem integrableOn_log_pow_exp_mul_riemannXiKernel (m : ℕ) (A : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦
        (Real.log x) ^ m * Real.exp (A * Real.log x) * (Real.sqrt x)⁻¹ * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_riemannXiKernel_le_exp_neg_mul_sq zero_lt_one
    (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)
  set N : ℕ := m + Nat.ceil A
  have hcont : ContinuousOn
      (fun x : ℝ ↦
        (Real.log x) ^ m * Real.exp (A * Real.log x) * (Real.sqrt x)⁻¹ * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
    refine (((continuousOn_log_Ioi_one.pow m).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_log_Ioi_one))).mul
      (Real.continuous_sqrt.continuousOn.inv₀ fun x (hx : 1 < x) ↦
        (Real.sqrt_pos.mpr (zero_lt_one.trans hx)).ne')).mul
      (continuousOn_riemannXiKernel.mono Ioi_one_subset_Ioi_zero)
  have hmaj : IntegrableOn (fun x : ℝ ↦ C * (N.factorial : ℝ) * Real.exp (-x)) (Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_Ioi (1 : ℝ)).const_mul (C * (N.factorial : ℝ))
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hsqrt_ge : 1 ≤ Real.sqrt x := (Real.le_sqrt zero_le_one hx0.le).mpr (by norm_num [hx.le])
  have hinv_le : (Real.sqrt x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  have hexpA : Real.exp (A * Real.log x) ≤ x ^ (Nat.ceil A) := by
    calc
      Real.exp (A * Real.log x)
        ≤ Real.exp ((Nat.ceil A : ℝ) * Real.log x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil A) hlog_nn)
      _ = x ^ (Nat.ceil A) := by rw [Real.exp_nat_mul, Real.exp_log hx0]
  have hpow_le : (Real.log x) ^ m * Real.exp (A * Real.log x) ≤ x ^ N := by
    calc
      (Real.log x) ^ m * Real.exp (A * Real.log x)
        ≤ x ^ m * x ^ (Nat.ceil A) :=
          mul_le_mul (pow_le_pow_left₀ hlog_nn hlog_le m) hexpA (by positivity) (by positivity)
      _ = x ^ N := (pow_add x m (Nat.ceil A)).symm
  have hker_le : riemannXiKernel x ≤ C * Real.exp (-2 * x) := by
    have h1 := hC_bd x hx.le
    have hsq : x ≤ x ^ 2 := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_pos.le)
  have hker_nn : 0 ≤ riemannXiKernel x := riemannXiKernel_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (Real.log x) ^ m * Real.exp (A * Real.log x) * (Real.sqrt x)⁻¹ * riemannXiKernel x
      ≤ x ^ N * 1 * (C * Real.exp (-2 * x)) := by
          have h1 : (Real.log x) ^ m * Real.exp (A * Real.log x) * (Real.sqrt x)⁻¹ ≤ x ^ N * 1 :=
            mul_le_mul hpow_le hinv_le (by positivity) (by positivity)
          exact mul_le_mul h1 hker_le hker_nn (by positivity)
    _ ≤ ((N.factorial : ℝ) * Real.exp x) * (C * Real.exp (-2 * x)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (pow_le_factorial_mul_exp hx0.le N) (by positivity)
    _ = C * (N.factorial : ℝ) * (Real.exp x * Real.exp (-2 * x)) := by ring
    _ = C * (N.factorial : ℝ) * Real.exp (-x) := by
          rw [← Real.exp_add]
          ring_nf

/-- Integrability of $x \mapsto (\log x)^m x^{-1/2} \Phi(x)$ on $(1, \infty)$ for every $m$. -/
theorem integrableOn_log_pow_mul_riemannXiKernel (m : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ (Real.log x) ^ m * (Real.sqrt x)⁻¹ * riemannXiKernel x)
      (Ioi (1 : ℝ)) := by
  simpa using integrableOn_log_pow_exp_mul_riemannXiKernel m 0

/-- Strict positivity $\gamma(n) > 0$ for every $n \in \mathbb{N}$. -/
theorem riemannXiGamma_pos (n : ℕ) : 0 < riemannXiGamma n := by
  rw [riemannXiGamma_def]
  have hfac1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac2 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine mul_pos (by positivity) ?_
  let f : ℝ → ℝ := fun x ↦ (Real.log x) ^ (2 * n) * (Real.sqrt x)⁻¹ * riemannXiKernel x
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := integrableOn_log_pow_mul_riemannXiKernel (2 * n)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hsqrt : 0 ≤ (Real.sqrt x)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg x)
    exact mul_nonneg (mul_nonneg (pow_nonneg hlog _) hsqrt) (riemannXiKernel_nonneg x)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  have hsub : Ioo (2 : ℝ) 3 ⊆ Function.support f ∩ Ioi (1 : ℝ) := by
    intro x hx
    have hx2 : 2 < x := hx.1
    have hx1 : 1 < x := by linarith
    have hx0 : 0 < x := by linarith
    refine ⟨Function.mem_support.mpr ?_, hx1⟩
    have h1 : (Real.log x) ^ (2 * n) ≠ 0 := pow_ne_zero _ (Real.log_pos hx1).ne'
    have h2 : (Real.sqrt x)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hx0).ne'
    have h3 : riemannXiKernel x ≠ 0 := (riemannXiKernel_pos hx0).ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hvol : (0 : ENNReal) < volume (Ioo (2 : ℝ) 3) := by
    rw [Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- Away from the simple poles $z = \pm 1/2$, $(-1 + 4 z^2)\,\Lambda(1/2 + z) = 8\,\xi(1/2 + z)$. -/
theorem eight_mul_riemannXi_half_add_eq {z : ℂ} (hz1 : z ≠ 1 / 2) (hz2 : z ≠ -(1 / 2)) :
    (-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z) = 8 * riemannXi (1 / 2 + z) := by
  have hs0 : (1 / 2 : ℂ) + z ≠ 0 := fun h ↦ hz2 (by linear_combination h)
  have hs1 : (1 / 2 : ℂ) + z ≠ 1 := fun h ↦ hz1 (by linear_combination h)
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
  ring

/-- **Entire Power-Series Identity for $8\,\xi(1/2 + z)$**:
$$\sum_{n=0}^\infty \frac{\gamma(n)}{n!}\, z^{2n} = 8\,\xi\!\left(\frac{1}{2} + z\right)
  \qquad (z \in \mathbb{C}).$$ -/
theorem hasSum_riemannXiGamma (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((riemannXiGamma n : ℂ) / (n.factorial : ℂ)) * z ^ (2 * n))
      (8 * riemannXi (1 / 2 + z)) := by
  rw [riemannXi_eq_integral_Ioi_one (1 / 2 + z), ← integral_const_mul]
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((16 : ℂ) * (z * (Real.log x : ℂ)) ^ (2 * n) / ((2 * n).factorial : ℂ)) *
      (((Real.sqrt x)⁻¹ * riemannXiKernel x : ℝ) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun n x ↦
    (16 * (‖z‖ * |Real.log x|) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
      |(Real.sqrt x)⁻¹ * riemannXiKernel x|
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_const.mul
      ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_log_Ioi_one)).pow (2 * n))
      ).div_const _)).mul (Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_sqrt.continuousOn.inv₀ fun x (hx : 1 < x) ↦
          (Real.sqrt_pos.mpr (zero_lt_one.trans hx)).ne').mul
          (continuousOn_riemannXiKernel.mono Ioi_one_subset_Ioi_zero)))
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), ‖F n x‖ ≤ bound n x := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [F, bound]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have h_summable : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), Summable (fun n ↦ bound n x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have h1 := (summable_even_cosh_bound ‖z‖ |Real.log x| (norm_nonneg z) (abs_nonneg _)).1
    have h2 := (h1.mul_left 8).mul_right |(Real.sqrt x)⁻¹ * riemannXiKernel x|
    refine h2.congr fun n ↦ ?_
    dsimp only [bound]
    ring
  have h_int : Integrable (fun x ↦ ∑' n : ℕ, bound n x) (volume.restrict (Ioi (1 : ℝ))) := by
    have h0 := integrableOn_log_pow_exp_mul_riemannXiKernel 0 ‖z‖
    have hmaj : Integrable
        (fun x : ℝ ↦
          16 * ((Real.log x) ^ 0 * Real.exp (‖z‖ * Real.log x) *
            (Real.sqrt x)⁻¹ * riemannXiKernel x))
        (volume.restrict (Ioi (1 : ℝ))) := h0.const_mul 16
    refine hmaj.mono' ?_ ?_
    · refine AEStronglyMeasurable.tsum fun n ↦ ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      dsimp only [bound]
      refine (((continuousOn_const.mul
        ((continuousOn_const.mul
          (continuous_abs.comp_continuousOn continuousOn_log_Ioi_one)).pow (2 * n))).div_const _)
        ).mul (continuous_abs.comp_continuousOn
          ((Real.continuous_sqrt.continuousOn.inv₀ fun x (hx : 1 < x) ↦
            (Real.sqrt_pos.mpr (zero_lt_one.trans hx)).ne').mul
            (continuousOn_riemannXiKernel.mono Ioi_one_subset_Ioi_zero)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
      have hprod_nn : 0 ≤ (Real.sqrt x)⁻¹ * riemannXiKernel x :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg x)) (riemannXiKernel_nonneg x)
      have htsum_nn : 0 ≤ ∑' n : ℕ, bound n x := tsum_nonneg fun n ↦ by
        dsimp only [bound]; positivity
      rw [Real.norm_of_nonneg htsum_nn]
      have hbd := (summable_even_cosh_bound ‖z‖ (Real.log x) (norm_nonneg z) hlog_nn).2
      have hrewrite : (∑' n : ℕ, bound n x) =
          8 * (∑' n : ℕ, 2 * (‖z‖ * Real.log x) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            ((Real.sqrt x)⁻¹ * riemannXiKernel x) := by
        have hcongr : (fun n : ℕ ↦ bound n x) = fun n : ℕ ↦
            8 * (2 * (‖z‖ * Real.log x) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              ((Real.sqrt x)⁻¹ * riemannXiKernel x) := by
          ext n
          dsimp only [bound]
          rw [abs_of_nonneg hlog_nn, abs_of_nonneg hprod_nn]
          ring
        rw [hcongr, tsum_mul_right, tsum_mul_left]
      rw [hrewrite, pow_zero, one_mul]
      calc
        8 * (∑' n : ℕ, 2 * (‖z‖ * Real.log x) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            ((Real.sqrt x)⁻¹ * riemannXiKernel x)
          ≤ 8 * (2 * Real.exp (‖z‖ * Real.log x)) * ((Real.sqrt x)⁻¹ * riemannXiKernel x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by norm_num)) hprod_nn
        _ = 16 * (Real.exp (‖z‖ * Real.log x) * (Real.sqrt x)⁻¹ * riemannXiKernel x) := by ring
  have h_lim : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)),
      HasSum (fun n : ℕ ↦ F n x)
        ((8 : ℂ) * (((x : ℂ) ^ ((1 / 2 : ℂ) + z - 1) + (x : ℂ) ^ (-((1 / 2 : ℂ) + z))) *
          (riemannXiKernel x : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hcosh := hasSum_even_cosh_cexp (z * (Real.log x : ℂ))
    have hmul := (hcosh.mul_left (8 : ℂ)).mul_right (((Real.sqrt x)⁻¹ * riemannXiKernel x : ℝ) : ℂ)
    have hsqrt_cpow : (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le, Complex.ofReal_cpow hx0.le]
      push_cast; rfl
    have hcpow1 : (x : ℂ) ^ ((1 / 2 : ℂ) + z - 1) =
        (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * Complex.exp (z * (Real.log x : ℂ)) := by
      rw [hsqrt_cpow, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hx0.le]
      congr 1; ring
    have hcpow2 : (x : ℂ) ^ (-((1 / 2 : ℂ) + z)) =
        (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * Complex.exp (-(z * (Real.log x : ℂ))) := by
      rw [hsqrt_cpow, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hx0.le]
      congr 1; ring
    have hrhs : (8 : ℂ) * ((Complex.exp (z * (Real.log x : ℂ)) +
          Complex.exp (-(z * (Real.log x : ℂ)))) *
          (((Real.sqrt x)⁻¹ * riemannXiKernel x : ℝ) : ℂ)) =
        (8 : ℂ) * (((x : ℂ) ^ ((1 / 2 : ℂ) + z - 1) + (x : ℂ) ^ (-((1 / 2 : ℂ) + z))) *
          (riemannXiKernel x : ℂ)) := by
      rw [hcpow1, hcpow2, Complex.ofReal_mul]
      ring
    rw [mul_assoc] at hmul
    rw [← hrhs]
    refine hmul.congr_fun fun n ↦ ?_
    dsimp only [F]
    ring
  have hdct := hasSum_integral_of_dominated_convergence bound hF_meas h_bound h_summable h_int h_lim
  refine hdct.congr_fun fun n ↦ ?_
  have hfn : (fun x : ℝ ↦ F n x) = fun x : ℝ ↦
      ((16 : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ)) *
        (((Real.log x) ^ (2 * n) * (Real.sqrt x)⁻¹ * riemannXiKernel x : ℝ) : ℂ) := by
    ext x
    dsimp only [F]
    rw [mul_pow]
    push_cast
    ring
  rw [hfn, integral_const_mul, integral_complex_ofReal, riemannXiGamma_def]
  have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2nf_ne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hnf_ne, h2nf_ne]

/-- **Completed Zeta Power-Series Identity off the Simple Poles**:
For every $z \in \mathbb{C} \setminus \{\pm 1/2\}$,
$$\sum_{n=0}^\infty \frac{\gamma(n)}{n!}\, z^{2n} =
  (-1 + 4 z^2)\,\Lambda\!\left(\frac{1}{2} + z\right).$$ -/
theorem hasSum_riemannXiGamma_completedRiemannZeta {z : ℂ}
    (hz1 : z ≠ 1 / 2) (hz2 : z ≠ -(1 / 2)) :
    HasSum (fun n : ℕ ↦ ((riemannXiGamma n : ℂ) / (n.factorial : ℂ)) * z ^ (2 * n))
      ((-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z)) := by
  rw [eight_mul_riemannXi_half_add_eq hz1 hz2]
  exact hasSum_riemannXiGamma z

/-! ### 3. Jacobi Theta Moment $F(u)$ and Exact Formulas for $\Lambda^{(k)}(1/2)$ and $\gamma(n)$ -/

/-- **Jacobi Theta Moment Function $F(u)$**:
$$F(u) := \int_1^\infty (\log t)^u\, t^{-3/4}\, \theta_0(t)\,dt,$$
where $\theta_0(t) = \mathrm{Real.riemannPsi}(t) = \sum_{k=1}^\infty e^{-\pi k^2 t}$. -/
noncomputable def riemannThetaMoment (u : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), (Real.log t) ^ u * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t

/-- Definitional unfolding of `riemannThetaMoment`. -/
theorem riemannThetaMoment_def (u : ℝ) :
    riemannThetaMoment u =
      ∫ t in Ioi (1 : ℝ), (Real.log t) ^ u * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t :=
  rfl

/-- Integrability of $t \mapsto (\log t)^u e^{A \log t} t^{-3/4} \theta_0(t)$ on $(1, \infty)$
for all $u \ge 0$ and $A \ge 0$. -/
theorem integrableOn_riemannThetaMoment_exp {u : ℝ} (hu : 0 ≤ u) (A : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦
        (Real.log t) ^ u * Real.exp (A * Real.log t) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t)
      (Ioi (1 : ℝ)) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := Real.exists_riemannPsi_le_mul_exp zero_lt_one
  set N : ℕ := Nat.ceil u + Nat.ceil A
  have hcont : ContinuousOn
      (fun t : ℝ ↦
        (Real.log t) ^ u * Real.exp (A * Real.log t) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t)
      (Ioi (1 : ℝ)) := by
    have hrpow_log : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ u) (Ioi (1 : ℝ)) :=
      continuousOn_log_Ioi_one.rpow_const fun _ (ht : 1 < _) ↦ Or.inl (Real.log_pos ht).ne'
    have hrpow_t : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) (Ioi (1 : ℝ)) :=
      continuousOn_id.rpow_const fun _ (ht : 1 < _) ↦ Or.inl (zero_lt_one.trans ht).ne'
    exact ((hrpow_log.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_log_Ioi_one))).mul hrpow_t).mul
      (Real.contDiffOn_riemannPsi.continuousOn.mono Ioi_one_subset_Ioi_zero)
  have hmaj : IntegrableOn (fun t : ℝ ↦ C * (N.factorial : ℝ) * Real.exp (-t)) (Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_Ioi (1 : ℝ)).const_mul (C * (N.factorial : ℝ))
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  have hlu : (Real.log t) ^ u ≤ t ^ (Nat.ceil u) := by
    calc
      (Real.log t) ^ u ≤ t ^ u := Real.rpow_le_rpow hlog_pos.le hlog_le hu
      _ ≤ t ^ ((Nat.ceil u : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (Nat.le_ceil u)
      _ = t ^ (Nat.ceil u) := Real.rpow_natCast t (Nat.ceil u)
  have hexpA : Real.exp (A * Real.log t) ≤ t ^ (Nat.ceil A) := by
    calc
      Real.exp (A * Real.log t)
        ≤ Real.exp ((Nat.ceil A : ℝ) * Real.log t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil A) hlog_pos.le)
      _ = t ^ (Nat.ceil A) := by rw [Real.exp_nat_mul, Real.exp_log ht0]
  have ht34 : t ^ (-(3 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
  have hpsi_le : Real.riemannPsi t ≤ C * Real.exp (-2 * t) := by
    have h1 := hC_bd t ht.le
    have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_pos.le)
  have hpsi_nn : 0 ≤ Real.riemannPsi t := Real.riemannPsi_nonneg t
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (Real.log t) ^ u * Real.exp (A * Real.log t) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t
      ≤ (t ^ (Nat.ceil u) * t ^ (Nat.ceil A)) * 1 * (C * Real.exp (-2 * t)) := by
          have h1 : (Real.log t) ^ u * Real.exp (A * Real.log t) ≤
              t ^ (Nat.ceil u) * t ^ (Nat.ceil A) :=
            mul_le_mul hlu hexpA (by positivity) (by positivity)
          have h2 : (Real.log t) ^ u * Real.exp (A * Real.log t) * t ^ (-(3 / 4 : ℝ)) ≤
              (t ^ (Nat.ceil u) * t ^ (Nat.ceil A)) * 1 :=
            mul_le_mul h1 ht34 (by positivity) (by positivity)
          exact mul_le_mul h2 hpsi_le hpsi_nn (by positivity)
    _ ≤ ((N.factorial : ℝ) * Real.exp t) * (C * Real.exp (-2 * t)) := by
          rw [mul_one, ← pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_factorial_mul_exp ht0.le N) (by positivity)
    _ = C * (N.factorial : ℝ) * (Real.exp t * Real.exp (-2 * t)) := by ring
    _ = C * (N.factorial : ℝ) * Real.exp (-t) := by
          rw [← Real.exp_add]
          ring_nf

/-- Integrability of the integrand of `riemannThetaMoment u` on $(1, \infty)$ for $u \ge 0$. -/
theorem integrableOn_riemannThetaMoment {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.log t) ^ u * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t)
      (Ioi (1 : ℝ)) := by
  simpa using integrableOn_riemannThetaMoment_exp hu 0

/-- Strict positivity $F(u) > 0$ for every real $u \ge 0$. -/
theorem riemannThetaMoment_pos {u : ℝ} (hu : 0 ≤ u) : 0 < riemannThetaMoment u := by
  rw [riemannThetaMoment_def]
  let f : ℝ → ℝ := fun t ↦ (Real.log t) ^ u * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := integrableOn_riemannThetaMoment hu
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hlog : 0 ≤ (Real.log t) ^ u := Real.rpow_nonneg (Real.log_pos ht).le u
    have ht34 : 0 ≤ t ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
    exact mul_nonneg (mul_nonneg hlog ht34) (Real.riemannPsi_nonneg t)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  have hsub : Ioo (2 : ℝ) 3 ⊆ Function.support f ∩ Ioi (1 : ℝ) := by
    intro t ht
    have ht2 : 2 < t := ht.1
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    refine ⟨Function.mem_support.mpr ?_, ht1⟩
    have h1 : (Real.log t) ^ u ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos ht1) u).ne'
    have h2 : t ^ (-(3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have h3 : Real.riemannPsi t ≠ 0 := (Real.riemannPsi_pos ht0).ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hvol : (0 : ENNReal) < volume (Ioo (2 : ℝ) 3) := by
    rw [Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- Quantitative upper bound $F(1) < 1$ on the first Jacobi theta logarithmic moment. -/
theorem riemannThetaMoment_one_lt_one : riemannThetaMoment 1 < 1 := by
  rw [riemannThetaMoment_def]
  have hpsi_explicit : ∀ t : ℝ, 1 < t → Real.riemannPsi t ≤ 2 * Real.exp (-3 * t) := by
    intro t ht
    rw [Real.riemannPsi_def]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    let g : ℕ → ℝ := fun n ↦ Real.exp (-3 * t) * (Real.exp (-3)) ^ n
    have hg_sum : HasSum g (Real.exp (-3 * t) / (1 - Real.exp (-3))) := by
      have hlt1 : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left (Real.exp (-3 * t))
    have hterm_le : ∀ n : ℕ,
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤ g n := by
      intro n
      dsimp only [g]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq1 : 1 + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      have h1 : (3 : ℝ) * (t + (n : ℝ)) ≤ 3 * (((n + 1 : ℕ) : ℝ) ^ 2 * t) := by
        have hstep1 : t + (n : ℝ) ≤ (1 + (n : ℝ)) * t := by nlinarith
        have hstep2 : (1 + (n : ℝ)) * t ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * t :=
          mul_le_mul_of_nonneg_right hsq1 (by linarith)
        linarith
      have h2 : 3 * (((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by
        have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * t := by positivity
        nlinarith
      linarith
    have htsum_le := Summable.tsum_le_tsum hterm_le
      (Real.summable_exp_neg_pi_mul_sq_nat (zero_lt_one.trans ht)) hg_sum.summable
    rw [hg_sum.tsum_eq] at htsum_le
    refine htsum_le.trans ?_
    have hexp3 : Real.exp (-3) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ)
        linarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      simpa using h2
    have hden : 1 / 2 ≤ 1 - Real.exp (-3) := by linarith
    calc
      Real.exp (-3 * t) / (1 - Real.exp (-3))
        ≤ Real.exp (-3 * t) / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden
      _ = 2 * Real.exp (-3 * t) := by ring
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) (Ioi (1 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (1 : ℝ)
    exact h.const_mul 2
  have hle_int : ∫ t in Ioi (1 : ℝ),
        (Real.log t) ^ (1 : ℝ) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t ≤
      ∫ t in Ioi (1 : ℝ), 2 * Real.exp (-2 * t) := by
    refine setIntegral_mono_on (integrableOn_riemannThetaMoment zero_le_one) hmaj_int
      measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.rpow_one]
    have hlog_le_exp : Real.log t ≤ Real.exp t :=
      ((Real.log_le_sub_one_of_pos ht0).trans (by linarith)).trans
        ((by linarith : t ≤ t + 1).trans (Real.add_one_le_exp t))
    have ht34 : t ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
    have h1 : Real.log t * t ^ (-(3 / 4 : ℝ)) ≤ Real.exp t := by
      calc
        Real.log t * t ^ (-(3 / 4 : ℝ)) ≤ Real.exp t * 1 :=
          mul_le_mul hlog_le_exp ht34 (by positivity) (Real.exp_pos t).le
        _ = Real.exp t := mul_one _
    calc
      Real.log t * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t
        ≤ Real.exp t * (2 * Real.exp (-3 * t)) :=
          mul_le_mul h1 (hpsi_explicit t ht) (Real.riemannPsi_nonneg t) (Real.exp_pos t).le
      _ = 2 * (Real.exp t * Real.exp (-3 * t)) := by ring
      _ = 2 * Real.exp (-2 * t) := by rw [← Real.exp_add]; ring_nf
  have hval : ∫ t in Ioi (1 : ℝ), 2 * Real.exp (-2 * t) = Real.exp (-2) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (1 : ℝ)]
    ring_nf
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Entire Power-Series Expansion of $\Lambda_0(1/2 + z)$**:
$$\Lambda_0\!\left(\frac{1}{2} + z\right) =
  \sum_{m=0}^\infty \frac{2\,F(2m)}{2^{2m}\,(2m)!}\, z^{2m} \qquad (z \in \mathbb{C}).$$ -/
theorem hasSum_completedRiemannZeta₀_half_add (z : ℂ) :
    HasSum
      (fun m : ℕ ↦
        ((2 * riemannThetaMoment (2 * m : ℕ) /
          ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ)) : ℝ) : ℂ) * z ^ (2 * m))
      (completedRiemannZeta₀ (1 / 2 + z)) := by
  rw [Real.completedRiemannZeta₀_eq_integral_Ioi_one (1 / 2 + z)]
  let G : ℕ → ℝ → ℂ := fun m t ↦
    ((2 : ℂ) * ((z / 2) * (Real.log t : ℂ)) ^ (2 * m) / ((2 * m).factorial : ℂ)) *
      ((t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t : ℝ) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun m t ↦
    (2 * ((‖z‖ / 2) * |Real.log t|) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
      |t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t|
  have hG_meas : ∀ m : ℕ, AEStronglyMeasurable (G m) (volume.restrict (Ioi (1 : ℝ))) := by
    intro m
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_const.mul
      ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn continuousOn_log_Ioi_one)).pow (2 * m))
      ).div_const _)).mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.rpow_const fun _ (ht : 1 < _) ↦ Or.inl (zero_lt_one.trans ht).ne').mul
          (Real.contDiffOn_riemannPsi.continuousOn.mono Ioi_one_subset_Ioi_zero)))
  have h_bound : ∀ m : ℕ, ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), ‖G m t‖ ≤ bound m t := by
    intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [G, bound]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, norm_div,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
  have h_summable : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), Summable (fun m ↦ bound m t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1 := (summable_even_cosh_bound (‖z‖ / 2) |Real.log t| (by positivity) (abs_nonneg _)).1
    exact h1.mul_right |t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t|
  have h_int : Integrable (fun t ↦ ∑' m : ℕ, bound m t) (volume.restrict (Ioi (1 : ℝ))) := by
    have h0 := integrableOn_riemannThetaMoment_exp le_rfl (‖z‖ / 2)
    have hmaj : Integrable
        (fun t : ℝ ↦
          2 * ((Real.log t) ^ (0 : ℝ) * Real.exp ((‖z‖ / 2) * Real.log t) *
            t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t))
        (volume.restrict (Ioi (1 : ℝ))) := h0.const_mul 2
    refine hmaj.mono' ?_ ?_
    · refine AEStronglyMeasurable.tsum fun m ↦ ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      dsimp only [bound]
      refine (((continuousOn_const.mul
        ((continuousOn_const.mul
          (continuous_abs.comp_continuousOn continuousOn_log_Ioi_one)).pow (2 * m))).div_const _)
        ).mul (continuous_abs.comp_continuousOn
          ((continuousOn_id.rpow_const fun _ (ht : 1 < _) ↦
            Or.inl (zero_lt_one.trans ht).ne').mul
            (Real.contDiffOn_riemannPsi.continuousOn.mono Ioi_one_subset_Ioi_zero)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hprod_nn : 0 ≤ t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t :=
        mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.riemannPsi_nonneg t)
      have htsum_nn : 0 ≤ ∑' m : ℕ, bound m t := tsum_nonneg fun m ↦ by
        dsimp only [bound]; positivity
      rw [Real.norm_of_nonneg htsum_nn]
      have hbd := (summable_even_cosh_bound (‖z‖ / 2) (Real.log t) (by positivity) hlog_nn).2
      have hrewrite : (∑' m : ℕ, bound m t) =
          (∑' m : ℕ, 2 * ((‖z‖ / 2) * Real.log t) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            (t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) := by
        have hcongr : (fun m : ℕ ↦ bound m t) = fun m : ℕ ↦
            (2 * ((‖z‖ / 2) * Real.log t) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
              (t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) := by
          ext m
          dsimp only [bound]
          rw [abs_of_nonneg hlog_nn, abs_of_nonneg hprod_nn]
        rw [hcongr, tsum_mul_right]
      rw [hrewrite, Real.rpow_zero, one_mul]
      calc
        (∑' m : ℕ, 2 * ((‖z‖ / 2) * Real.log t) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            (t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t)
          ≤ (2 * Real.exp ((‖z‖ / 2) * Real.log t)) *
              (t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) :=
              mul_le_mul_of_nonneg_right hbd hprod_nn
        _ = 2 * (Real.exp ((‖z‖ / 2) * Real.log t) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) := by
              ring
  have h_lim : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      HasSum (fun m : ℕ ↦ G m t)
        (((t : ℂ) ^ (((1 / 2 : ℂ) + z) / 2 - 1) +
          (t : ℂ) ^ ((1 - ((1 / 2 : ℂ) + z)) / 2 - 1)) * (Real.riemannPsi t : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hcosh := hasSum_even_cosh_cexp ((z / 2) * (Real.log t : ℂ))
    have hmul := hcosh.mul_right ((t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t : ℝ) : ℂ)
    have ht_cpow : ((t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) = (t : ℂ) ^ (-(3 / 4 : ℂ)) := by
      rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
    have hcpow1 : (t : ℂ) ^ (((1 / 2 : ℂ) + z) / 2 - 1) =
        ((t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp ((z / 2) * (Real.log t : ℂ)) := by
      rw [ht_cpow, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log ht0.le]
      congr 1; ring
    have hcpow2 : (t : ℂ) ^ ((1 - ((1 / 2 : ℂ) + z)) / 2 - 1) =
        ((t ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-((z / 2) * (Real.log t : ℂ))) := by
      rw [ht_cpow, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log ht0.le]
      congr 1; ring
    have hrhs : (Complex.exp ((z / 2) * (Real.log t : ℂ)) +
          Complex.exp (-((z / 2) * (Real.log t : ℂ)))) *
          ((t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t : ℝ) : ℂ) =
        ((t : ℂ) ^ (((1 / 2 : ℂ) + z) / 2 - 1) +
          (t : ℂ) ^ ((1 - ((1 / 2 : ℂ) + z)) / 2 - 1)) * (Real.riemannPsi t : ℂ) := by
      rw [hcpow1, hcpow2, Complex.ofReal_mul]
      ring
    rw [← hrhs]
    exact hmul
  have hdct := hasSum_integral_of_dominated_convergence bound hG_meas h_bound h_summable h_int h_lim
  refine hdct.congr_fun fun m ↦ ?_
  have hgm : (fun t : ℝ ↦ G m t) = fun t : ℝ ↦
      ((2 : ℂ) * z ^ (2 * m) / ((2 : ℂ) ^ (2 * m) * ((2 * m).factorial : ℂ))) *
        (((Real.log t) ^ ((2 * m : ℕ) : ℝ) * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t : ℝ) : ℂ) := by
    ext t
    dsimp only [G]
    rw [Real.rpow_natCast, mul_pow, div_pow]
    push_cast
    have h2pow_ne : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hfac_ne : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2pow_ne, hfac_ne]
  rw [hgm, integral_const_mul, integral_complex_ofReal, riemannThetaMoment_def]
  push_cast
  ring

/-- **Local Power-Series Expansion of $\Lambda(1/2 + z)$ on $\|z\| < 1/2$**:
$$\Lambda\!\left(\frac{1}{2} + z\right) =
  \sum_{m=0}^\infty \left(-2^{2m+2} + \frac{2\,F(2m)}{2^{2m}\,(2m)!}\right) z^{2m}
  \qquad (\|z\| < 1/2).$$ -/
theorem hasSum_completedRiemannZeta_half_add {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum
      (fun m : ℕ ↦
        ((-(2 : ℝ) ^ (2 * m + 2) +
          2 * riemannThetaMoment (2 * m : ℕ) /
            ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ)) : ℝ) : ℂ) * z ^ (2 * m))
      (completedRiemannZeta (1 / 2 + z)) := by
  have hz1 : z ≠ 1 / 2 := fun h ↦ by subst h; norm_num at hz
  have hz2 : z ≠ -(1 / 2) := fun h ↦ by subst h; norm_num at hz
  set u : ℂ := (1 / 2 : ℂ) + z
  set v : ℂ := 1 - ((1 / 2 : ℂ) + z)
  have hu : u ≠ 0 := fun h ↦ hz2 (by dsimp [u] at h; linear_combination h)
  have hv : v ≠ 0 := fun h ↦ hz1 (by dsimp [v] at h; linear_combination -h)
  have hnorm_4z2 : ‖(4 : ℂ) * z ^ 2‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
    nlinarith [norm_nonneg z]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_4z2).mul_left (-(4 : ℂ))
  have hpole_eq : -(4 : ℂ) * (1 - 4 * z ^ 2)⁻¹ = -(1 / u) - 1 / v := by
    have hfac : 1 - 4 * z ^ 2 = 4 * u * v := by dsimp [u, v]; ring
    have hprod_ne : 1 - 4 * z ^ 2 ≠ 0 := by
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hu) hv
    rw [← div_eq_mul_inv, div_eq_iff hprod_ne, hfac]
    field_simp [hu, hv]
    dsimp [u, v]
    ring
  rw [hpole_eq] at hgeom
  have hsum := (hasSum_completedRiemannZeta₀_half_add z).add hgeom
  have hzeta_eq : completedRiemannZeta (1 / 2 + z) =
      completedRiemannZeta₀ (1 / 2 + z) + (-(1 / u) - 1 / v) := by
    rw [completedRiemannZeta_eq]
    dsimp [u, v]
    ring
  rw [← hzeta_eq] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hpow4 : ((4 : ℂ) * z ^ 2) ^ m = (2 : ℂ) ^ (2 * m) * z ^ (2 * m) := by
    rw [mul_pow, ← pow_mul, show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m]
  symm
  rw [hpow4]
  push_cast
  rw [pow_add (2 : ℂ) (2 * m) 2]
  norm_num
  ring

private lemma differentiableOn_completedRiemannZeta_ball_half :
    DifferentiableOn ℂ completedRiemannZeta (Metric.ball (1 / 2 : ℂ) (1 / 2)) := by
  have heq : EqOn completedRiemannZeta
      (fun s : ℂ ↦ completedRiemannZeta₀ s - 1 / s - 1 / (1 - s))
      (Metric.ball (1 / 2 : ℂ) (1 / 2)) := fun s _ ↦ completedRiemannZeta_eq s
  refine DifferentiableOn.congr ?_ heq
  intro s hs
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hs0 : s ≠ 0 := fun h ↦ by subst h; norm_num at hs
  have hs1 : 1 - s ≠ 0 := fun h ↦ by
    have hs_eq : s = 1 := by linear_combination -h
    subst hs_eq; norm_num at hs
  refine (((differentiable_completedZeta₀ s).sub
    (differentiableAt_const (1 : ℂ) |>.div differentiableAt_id hs0)).sub
    (differentiableAt_const (1 : ℂ) |>.div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) hs1)).differentiableWithinAt

private lemma hasSum_full_completedRiemannZeta_half_add {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        (if Even k then
          ((-(2 : ℝ) ^ (k + 2) +
            2 * riemannThetaMoment (k : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) : ℝ) : ℂ)
        else 0) * z ^ k)
      (completedRiemannZeta (1 / 2 + z)) := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
    have h' : 2 * a = 2 * b := hab
    omega
  rw [← hinj.hasSum_iff]
  · refine (hasSum_completedRiemannZeta_half_add hz).congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    simp only [hev, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  · intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact False.elim (hk ⟨m, rfl⟩)
    · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
      simp [hnot]

/-- **Vanishing of Odd Derivatives $\Lambda^{(2m+1)}(1/2) = 0$**:
By functional symmetry $\Lambda(1 - s) = \Lambda(s)$, every odd derivative of
`completedRiemannZeta` at $s = 1/2$ vanishes. -/
theorem iteratedDeriv_completedRiemannZeta_half_odd (m : ℕ) :
    iteratedDeriv (2 * m + 1) completedRiemannZeta (1 / 2) = 0 := by
  have h := iteratedDeriv_eq_of_hasSum_on_ball (by norm_num : (0 : ℝ) < 1 / 2)
    differentiableOn_completedRiemannZeta_ball_half
    (fun z hz ↦ hasSum_full_completedRiemannZeta_half_add hz) (2 * m + 1)
  have hnot : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
  simpa [hnot] using h

/-- **Exact Formula for Even Central Derivatives $\Lambda^{(2m)}(1/2)$**:
$$\Lambda^{(2m)}\!\left(\frac{1}{2}\right) =
  -2^{2m+2}\,(2m)! + \frac{F(2m)}{2^{2m - 1}} \qquad (m \in \mathbb{N}).$$ -/
theorem iteratedDeriv_completedRiemannZeta_half_even (m : ℕ) :
    iteratedDeriv (2 * m) completedRiemannZeta (1 / 2) =
      ((-(2 : ℝ) ^ (2 * m + 2) * ((2 * m).factorial : ℝ) +
        riemannThetaMoment ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ ((2 * m : ℤ) - 1) : ℝ) : ℂ) := by
  have h := iteratedDeriv_eq_of_hasSum_on_ball (by norm_num : (0 : ℝ) < 1 / 2)
    differentiableOn_completedRiemannZeta_ball_half
    (fun z hz ↦ hasSum_full_completedRiemannZeta_half_add hz) (2 * m)
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [h]
  simp only [hev, ↓reduceIte]
  have hfac_ne : (((2 * m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_z : (2 : ℝ) ^ ((2 * m : ℤ) - 1) = (2 : ℝ) ^ (2 * m) / 2 := by
    rw [show (2 * m : ℤ) - 1 = ((2 * m : ℕ) : ℤ) + (-1) by push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg_one, div_eq_mul_inv]
  rw [hpow_z]
  have hreal : ((2 * m).factorial : ℝ) *
      (-(2 : ℝ) ^ (2 * m + 2) +
        2 * riemannThetaMoment ((2 * m : ℕ) : ℝ) /
          ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ))) =
      -(2 : ℝ) ^ (2 * m + 2) * ((2 * m).factorial : ℝ) +
        riemannThetaMoment ((2 * m : ℕ) : ℝ) / ((2 : ℝ) ^ (2 * m) / 2) := by
    have h2pow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hfac_ne, h2pow_ne]
  have hcast : (((2 * m).factorial : ℂ) *
      ((-(2 : ℝ) ^ (2 * m + 2) +
        2 * riemannThetaMoment ((2 * m : ℕ) : ℝ) /
          ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ)) : ℝ) : ℂ)) =
      (((((2 * m).factorial : ℝ) *
        (-(2 : ℝ) ^ (2 * m + 2) +
          2 * riemannThetaMoment ((2 * m : ℕ) : ℝ) /
            ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ)))) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hreal]

/-- Specialization of `iteratedDeriv_completedRiemannZeta_half_even` to positive even integers
$n > 0$, avoiding integer powers (`(2 : ℝ) ^ (n - 1)`). -/
theorem iteratedDeriv_completedRiemannZeta_half_of_even_pos {n : ℕ} (hn : 0 < n) (hev : Even n) :
    iteratedDeriv n completedRiemannZeta (1 / 2) =
      ((-(2 : ℝ) ^ (n + 2) * (n.factorial : ℝ) +
        riemannThetaMoment (n : ℝ) / (2 : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := hev
  have hm_pos : 1 ≤ m := by omega
  have h2m : m + m = 2 * m := (two_mul m).symm
  rw [h2m, iteratedDeriv_completedRiemannZeta_half_even m]
  have hzpow : (2 : ℝ) ^ ((2 * m : ℤ) - 1) = (2 : ℝ) ^ (2 * m - 1) := by
    rw [← zpow_natCast (2 : ℝ) (2 * m - 1)]
    congr 1
    omega
  rw [hzpow]

/-- **Central Derivative Difference Identity for $\gamma(n)$**:
For every positive integer $n \ge 1$,
$$\gamma(n) = \frac{n!}{(2n)!}\,\left(8\binom{2n}{2}\Lambda^{(2n-2)}\!\left(\frac{1}{2}\right) -
  \Lambda^{(2n)}\!\left(\frac{1}{2}\right)\right).$$ -/
theorem riemannXiGamma_eq_completedRiemannZeta_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    (riemannXiGamma n : ℂ) =
      ((n.factorial : ℂ) / ((2 * n).factorial : ℂ)) *
        (8 * ((2 * n).choose 2 : ℂ) *
            iteratedDeriv (2 * n - 2) completedRiemannZeta (1 / 2) -
          iteratedDeriv (2 * n) completedRiemannZeta (1 / 2)) := by
  -- Equate the power-series coefficients of `z ^ (2 * n)` on `‖z‖ < 1 / 2` via
  -- `eq_zero_of_hasSum_pow_eq_zero`.
  let c : ℕ → ℝ := fun m ↦
    -(2 : ℝ) ^ (2 * m + 2) +
      2 * riemannThetaMoment (2 * m : ℕ) / ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ))
  have hdiff_even : ∀ z : ℂ, ‖z‖ < 1 / 2 →
      HasSum
        (fun k : ℕ ↦
          (if Even k then
            (((riemannXiGamma (k / 2) / ((k / 2).factorial : ℝ)) -
              (if k = 0 then -c 0 else 4 * c (k / 2 - 1) - c (k / 2)) : ℝ) : ℂ)
          else 0) * z ^ k)
        0 := by
    intro z hz
    have hz1 : z ≠ 1 / 2 := fun h ↦ by subst h; norm_num at hz
    have hz2 : z ≠ -(1 / 2) := fun h ↦ by subst h; norm_num at hz
    have hxi := hasSum_riemannXiGamma_completedRiemannZeta hz1 hz2
    have hlam := hasSum_completedRiemannZeta_half_add hz
    have h1 : HasSum (fun m : ℕ ↦ (-(c m : ℂ)) * z ^ (2 * m))
        (-completedRiemannZeta (1 / 2 + z)) :=
      hlam.neg.congr_fun fun m ↦ by dsimp only [c]; ring
    have h2 : HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else 4 * (c (m - 1) : ℂ)) * z ^ (2 * m))
        (4 * z ^ 2 * completedRiemannZeta (1 / 2 + z)) := by
      have hmul4 := hlam.mul_left (4 * z ^ 2)
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simp only [↓reduceIte, zero_mul, sub_zero]
      refine hmul4.congr_fun fun m ↦ ?_
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel, c]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    have hprod := h2.add h1
    have hrhs_eq : 4 * z ^ 2 * completedRiemannZeta (1 / 2 + z) +
        (-completedRiemannZeta (1 / 2 + z)) =
        (-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z) := by ring
    rw [hrhs_eq] at hprod
    have hsub := hxi.sub hprod
    rw [sub_self] at hsub
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
      have h' : 2 * a = 2 * b := hab
      omega
    rw [← hinj.hasSum_iff]
    · refine hsub.congr_fun fun m ↦ ?_
      dsimp only [Function.comp_def]
      have hev : Even (2 * m) := ⟨m, by ring⟩
      have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m two_pos
      simp only [hev, ↓reduceIte, hdiv]
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [↓reduceIte]
        push_cast
        ring
      · have h2m0 : 2 * m ≠ 0 := by omega
        simp only [hm, h2m0, ↓reduceIte]
        push_cast
        ring
    · intro k hk
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact False.elim (hk ⟨m, rfl⟩)
      · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
        simp [hnot]
  have hk0 := eq_zero_of_hasSum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hdiff_even (2 * n)
  have hev : Even (2 * n) := ⟨n, by ring⟩
  have h2n0 : 2 * n ≠ 0 := by omega
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_cancel_left n two_pos
  simp only [hev, h2n0, ↓reduceIte, hdiv, Complex.ofReal_eq_zero] at hk0
  have hrel : riemannXiGamma n / (n.factorial : ℝ) = 4 * c (n - 1) - c n := sub_eq_zero.mp hk0
  have hc_eq : ∀ m : ℕ,
      (((2 * m).factorial : ℝ) * c m : ℂ) =
        iteratedDeriv (2 * m) completedRiemannZeta (1 / 2) := by
    intro m
    rw [iteratedDeriv_completedRiemannZeta_half_even m]
    dsimp only [c]
    have hfac_ne : (((2 * m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pow_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow_z : (2 : ℝ) ^ ((2 * m : ℤ) - 1) = (2 : ℝ) ^ (2 * m) / 2 := by
      rw [show (2 * m : ℤ) - 1 = ((2 * m : ℕ) : ℤ) + (-1) by push_cast; ring,
        zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg_one, div_eq_mul_inv]
    rw [hpow_z, ← Complex.ofReal_mul]
    congr 1
    field_simp [hfac_ne, h2pow_ne]
  have hsub2 : 2 * (n - 1) = 2 * n - 2 := by omega
  have hchoose2 : 8 * ((2 * n).choose 2 : ℝ) * ((2 * n - 2).factorial : ℝ) =
      4 * ((2 * n).factorial : ℝ) := by
    have h2le : 2 ≤ 2 * n := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial h2le
    have hchR : ((2 * n).choose 2 : ℝ) * (2 : ℝ) * ((2 * n - 2).factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
      simpa [Nat.factorial_two] using (by exact_mod_cast hch :
        ((2 * n).choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) * ((2 * n - 2).factorial : ℝ) =
          ((2 * n).factorial : ℝ))
    linear_combination 4 * hchR
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2nf_ne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgam : riemannXiGamma n = (n.factorial : ℝ) * (4 * c (n - 1) - c n) := by
    rw [← hrel, mul_div_cancel₀ _ hnf_ne]
  have hd1 := hc_eq (n - 1)
  rw [hsub2] at hd1
  have hd2 := hc_eq n
  rw [← hd1, ← hd2, hgam]
  push_cast
  field_simp [h2nf_ne]
  have hchoose2C : 8 * ((2 * n).choose 2 : ℂ) * (((2 * n - 2).factorial : ℝ) : ℂ) =
      4 * (((2 * n).factorial : ℝ) : ℂ) := by exact_mod_cast hchoose2
  push_cast at hchoose2C ⊢
  linear_combination (n.factorial : ℂ) * (c (n - 1) : ℂ) * hchoose2C.symm

/-- **Jacobi Theta Moment Difference Identity for $\gamma(n)$**:
For every positive integer $n \ge 1$,
$$\gamma(n) = \frac{n!}{(2n)!}\,\frac{32\binom{2n}{2} F(2n - 2) - F(2n)}{2^{2n - 1}}.$$ -/
theorem riemannXiGamma_eq_riemannThetaMoment {n : ℕ} (hn : 1 ≤ n) :
    riemannXiGamma n =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        ((32 * ((2 * n).choose 2 : ℝ) * riemannThetaMoment ((2 * n - 2 : ℕ) : ℝ) -
          riemannThetaMoment ((2 * n : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * n - 1)) := by
  have hC := riemannXiGamma_eq_completedRiemannZeta_iteratedDeriv hn
  have hsub2 : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [hsub2, iteratedDeriv_completedRiemannZeta_half_even (n - 1),
    iteratedDeriv_completedRiemannZeta_half_even n] at hC
  have hre : riemannXiGamma n =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) *
        (8 * ((2 * n).choose 2 : ℝ) *
          (-(2 : ℝ) ^ (2 * (n - 1) + 2) * ((2 * (n - 1)).factorial : ℝ) +
            riemannThetaMoment ((2 * (n - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (((2 * (n - 1) : ℕ) : ℤ) - 1)) -
          (-(2 : ℝ) ^ (2 * n + 2) * ((2 * n).factorial : ℝ) +
            riemannThetaMoment ((2 * n : ℕ) : ℝ) / (2 : ℝ) ^ ((2 * n : ℤ) - 1))) := by
    refine Complex.ofReal_injective ?_
    rw [hC]
    push_cast
    rfl
  rw [hre]
  congr 1
  have h2le : 2 ≤ 2 * n := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial h2le
  have hchR : ((2 * n).choose 2 : ℝ) * 2 * ((2 * (n - 1)).factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by
    rw [← hsub2]
    simpa [Nat.factorial_two] using (by exact_mod_cast hch :
      ((2 * n).choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) * ((2 * n - 2).factorial : ℝ) =
        ((2 * n).factorial : ℝ))
  have hexp_pole : 2 * (n - 1) + 2 = 2 * n := by omega
  have hzpow1 : (2 : ℝ) ^ ((2 * n : ℤ) - 1) = (2 : ℝ) ^ (2 * n - 1) := by
    rw [← zpow_natCast (2 : ℝ) (2 * n - 1)]
    congr 1; omega
  have hzpow2 : (2 : ℝ) ^ (((2 * (n - 1) : ℕ) : ℤ) - 1) = (2 : ℝ) ^ (2 * n - 1) / 4 := by
    rw [← hzpow1]
    have hexp_diff : ((2 * n : ℤ) - 1) = (((2 * (n - 1) : ℕ) : ℤ) - 1) + 2 := by omega
    rw [hexp_diff, zpow_add₀ two_ne_zero]
    norm_num
  rw [hexp_pole, hzpow1, hzpow2, ← hsub2]
  rw [ ← hsub2] at hchR
  have hpow_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpole_cancel : 8 * ((2 * n).choose 2 : ℝ) *
      (-(2 : ℝ) ^ (2 * n) * ((2 * n - 2).factorial : ℝ)) +
      (2 : ℝ) ^ (2 * n + 2) * ((2 * n).factorial : ℝ) = 0 := by
    rw [pow_add (2 : ℝ) (2 * n) 2]
    norm_num
    linear_combination -4 * (2 : ℝ) ^ (2 * n) * hchR
  field_simp [hpow_ne]
  linear_combination (2 : ℝ) ^ (2 * n - 1) * hpole_cancel
