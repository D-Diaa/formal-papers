module

public import PaperLib.Dynamics.Ergodic.WeightedBirkhoff.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Super-Polynomial Convergence Rates for Periodic and Diophantine Quasi-Periodic Orbits

This module establishes super-polynomial convergence $O(N^{-m})$ (for every $m \in \mathbb{N}$) of
smooth-bump-weighted Birkhoff averages for periodic orbits and Diophantine quasi-periodic torus
translations, together with the contrasting $\Omega(1/N)$ lower bound for unweighted Birkhoff
averages on the circle rotation by $\sqrt{2}$:

1. **Iterated discrete backward differences and character cancellation**: the step-$h$ backward
   difference operator `PaperLib.Dynamics.backwardDiff`, its $O(|h|^m)$ uniform derivative bound
   `PaperLib.Dynamics.norm_iterate_backwardDiff_le`, discrete summation by parts for zero-extended
   smooth bump weights, and super-polynomial cancellation
   `PaperLib.Dynamics.norm_sum_weight_mul_pow_le` of $\sum_{n=0}^{N-1} w(n/N) \zeta^n$ for
   unit-circle frequencies $\zeta \ne 1$.
2. **Periodic super-polynomial convergence**:
   `PaperLib.Dynamics.weightedBirkhoffAverage_periodic_superpolynomial` proves that for any
   periodic point $T^p x = x$ ($p > 0$), smooth bump weight $w$, and arbitrary seminormed real
   vector space observable $g : X \to E$, $\|A_{w, N}^T g(x) - A_p^T g(x)\| = O(N^{-m})$ for
   every $m \in \mathbb{N}$.
3. **Diophantine frequencies, rapid Fourier decay, and quasi-periodic convergence**:
   `PaperLib.Dynamics.IsDiophantineFreq` (with `TauCeti.BadlyApproximable` bridge
   `PaperLib.Dynamics.isDiophantineFreq_singleton_of_badlyApproximable` and
   `PaperLib.Dynamics.isDiophantineFreq_sqrt_two`), Jordan-type phase separation
   `PaperLib.Dynamics.four_mul_abs_sub_round_le_norm_exp_sub_one`,
   `PaperLib.Dynamics.HasRapidFourierDecay` (closed under finite trigonometric polynomials and
   implying coefficient summability, as well as holding for every $C^\infty$
   $\mathbb{Z}^d$-periodic function via coordinatewise integration by parts in
   `PaperLib.Dynamics.hasRapidFourierDecay_liftPeriodicToUnitAddTorus`), and super-polynomial
   convergence `PaperLib.Dynamics.weightedBirkhoffAverage_quasiperiodic_superpolynomial` on
   `UnitAddTorus d`.
4. **Concrete contrast witnesses**: on `UnitAddCircle` under rotation by $\sqrt{2}$ for the
   fundamental character $\mathrm{fourier}\,1$, the `expBumpWeight`-weighted averages decay faster
   than any power of $N^{-1}$ while unweighted averages fail to be $o(N^{-1})$
   (`PaperLib.Dynamics.not_tendsto_natCast_mul_norm_birkhoffAverage_sqrt_two_fourier_one`),
   alongside the `Fin 2` swap periodic super-polynomial rate witness.

## Main definitions

- `PaperLib.Dynamics.backwardDiff`: discrete backward difference operator.
- `PaperLib.Dynamics.IsDiophantineFreq`: Diophantine frequency vector condition on the torus.
- `PaperLib.Dynamics.HasRapidFourierDecay`: super-polynomial decay of Fourier coefficients on
  `UnitAddTorus d`.
- `PaperLib.Dynamics.liftPeriodicToUnitAddTorus`: quotient lift of $\mathbb{Z}^d$-periodic
  functions to `UnitAddTorus d`.

## Main results

- `PaperLib.Dynamics.norm_iterate_backwardDiff_le`,
  `PaperLib.Dynamics.sum_range_backwardDiff_smul_eq`,
  `PaperLib.Dynamics.norm_sum_weight_mul_pow_le`,
  `PaperLib.Dynamics.norm_sum_weight_mul_pow_div_weightSum_le`
- `PaperLib.Dynamics.weightedBirkhoffAverage_periodic_superpolynomial`
- `PaperLib.Dynamics.isDiophantineFreq_singleton_of_badlyApproximable`,
  `PaperLib.Dynamics.isDiophantineFreq_sqrt_two`,
  `PaperLib.Dynamics.four_mul_abs_sub_round_le_norm_exp_sub_one`
- `PaperLib.Dynamics.hasRapidFourierDecay_mFourier`,
  `PaperLib.Dynamics.hasRapidFourierDecay_finset_sum_mFourier`,
  `PaperLib.Dynamics.HasRapidFourierDecay.summable_mFourierCoeff`,
  `PaperLib.Dynamics.hasRapidFourierDecay_liftPeriodicToUnitAddTorus`
- `PaperLib.Dynamics.weightedBirkhoffAverage_quasiperiodic_superpolynomial`
- `PaperLib.Dynamics.tendsto_weightedBirkhoffAverage_sqrt_two_fourier_one_superpolynomial`,
  `PaperLib.Dynamics.not_tendsto_natCast_mul_norm_birkhoffAverage_sqrt_two_fourier_one`,
  `PaperLib.Dynamics.weightedBirkhoffAverage_swap_bochnerFinTwoObs_superpolynomial`

## References

- S. Das and J. A. Yorke, *Super convergence of ergodic averages for quasiperiodic orbits*,
  Nonlinearity 31 (2018), no. 2, 491–501. doi:10.1088/1361-6544/aa99a0.
- E. Sander and J. D. Meiss, *Birkhoff averages and rotational invariant circles for
  area-preserving maps*, Physica D 411 (2020), 132569. doi:10.1016/j.physd.2020.132569.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995. doi:10.1017/cbo9780511809187.
- M. Einsiedler and T. Ward, *Ergodic Theory: With a View Towards Number Theory*, Springer, 2010.
  doi:10.1007/978-0-85729-021-2.

## Tags

ergodic theory, weighted Birkhoff average, super-polynomial convergence, Diophantine frequency,
quasi-periodic orbit, Fourier decay
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### 1. Iterated Backward Differences and Unit-Circle Character Cancellation -/

section BackwardDiff

/-- The discrete backward difference operator $\Delta_h^- \varphi(x) = \varphi(x - h) - \varphi(x)$
with step $h \in \mathbb{R}$. -/
def backwardDiff {E : Type*} [AddCommGroup E] (h : ℝ) (φ : ℝ → E) (x : ℝ) : E :=
  φ (x - h) - φ x

/-- Definitional expansion of `PaperLib.Dynamics.backwardDiff`. -/
theorem backwardDiff_def {E : Type*} [AddCommGroup E] (h : ℝ) (φ : ℝ → E) (x : ℝ) :
    backwardDiff h φ x = φ (x - h) - φ x := by
  rfl

@[simp, grind =]
theorem backwardDiff_zero_step {E : Type*} [AddCommGroup E] (φ : ℝ → E) (x : ℝ) :
    backwardDiff 0 φ x = 0 := by
  simp [backwardDiff]

@[simp]
theorem backwardDiff_add {E : Type*} [AddCommGroup E] (h : ℝ) (φ ψ : ℝ → E) :
    backwardDiff h (φ + ψ) = backwardDiff h φ + backwardDiff h ψ := by
  ext x; simp [backwardDiff]; abel

@[simp]
theorem backwardDiff_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (h c : ℝ) (φ : ℝ → E) :
    backwardDiff h (c • φ) = c • backwardDiff h φ := by
  ext x; simp [backwardDiff, smul_sub]

@[simp]
theorem backwardDiff_const {E : Type*} [AddCommGroup E] (h : ℝ) (c : E) :
    backwardDiff h (fun _ ↦ c) = 0 := by
  ext x; simp [backwardDiff]

/-- **Iterated backward-difference derivative bound**: if $\varphi : \mathbb{R} \to E$ is $C^m$
on $\mathbb{R}$ and $\| \varphi^{(m)}(y) \| \le M$ everywhere, then
$\| (\Delta_h^-)^m \varphi(x) \| \le |h|^m M$ for every $h, x \in \mathbb{R}$. -/
theorem norm_iterate_backwardDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) :
    ∀ (m : ℕ) {φ : ℝ → E} {M : ℝ}, ContDiff ℝ m φ → (∀ y : ℝ, ‖iteratedDeriv m φ y‖ ≤ M) →
      ∀ x : ℝ, ‖(backwardDiff h)^[m] φ x‖ ≤ |h| ^ m * M := by
  intro m
  induction m with
  | zero => intro φ M _ hM x; simpa [iteratedDeriv_zero] using hM x
  | succ m ih =>
    intro φ M hφ hM x
    have hφ_m : ContDiff ℝ m φ := hφ.of_le (mod_cast Nat.le_succ m)
    have hshift : ContDiff ℝ m (fun z ↦ φ (z - h)) := hφ_m.comp (contDiff_id.sub contDiff_const)
    have hdiff_sub : ContDiff ℝ m (backwardDiff h φ) := by
      change ContDiff ℝ m ((fun z ↦ φ (z - h)) - φ)
      exact hshift.sub hφ_m
    have hm_diff : Differentiable ℝ (iteratedDeriv m φ) := by
      have hsucc : ContDiff ℝ (m + 1 : ℕ) φ := by simpa using hφ
      rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv] at hsucc
      exact hsucc.2.differentiable_one
    have hbound_sub : ∀ y : ℝ, ‖iteratedDeriv m (backwardDiff h φ) y‖ ≤ |h| * M := fun y ↦ by
      have hsub_eq : iteratedDeriv m (backwardDiff h φ) y =
          iteratedDeriv m φ (y - h) - iteratedDeriv m φ y := by
        change iteratedDeriv m ((fun z ↦ φ (z - h)) - φ) y = _
        rw [iteratedDeriv_sub hshift.contDiffAt hφ_m.contDiffAt,
          congrFun (iteratedDeriv_comp_sub_const m φ h) y]
      rw [hsub_eq]
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hm_diff z)
        (fun z _ ↦ by rw [← iteratedDeriv_succ]; exact hM z)
        (Set.mem_univ y) (Set.mem_univ (y - h))
      have hdist : ‖(y - h) - y‖ = |h| := by
        rw [show (y - h) - y = -h by ring, norm_neg, Real.norm_eq_abs]
      rwa [hdist, mul_comm M |h|] at hmvt
    rw [Function.iterate_succ_apply]
    calc ‖(backwardDiff h)^[m] (backwardDiff h φ) x‖
        ≤ |h| ^ m * (|h| * M) := ih hdiff_sub hbound_sub x
      _ = |h| ^ (m + 1) * M := by rw [pow_succ]; ring

/-- Discrete summation-by-parts identity for `Dynamics.backwardDiff`: if $\psi(-1/N) = 0$ and
$\psi(M/N) = 0$ ($N \ge 1$), then
$\sum_{n=0}^{M-1} \psi(n/N) \cdot (V(n+1) - V(n)) =
\sum_{n=0}^M (\Delta_{1/N}^- \psi)(n/N) \cdot V(n)$. -/
theorem sum_range_backwardDiff_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) {M : ℕ}
    (hψ_neg : ψ (-(N : ℝ)⁻¹) = 0) (hψ_end : ψ ((M : ℝ) / N) = 0) (V : ℕ → E) :
    ∑ n ∈ Finset.range M, ψ ((n : ℝ) / N) • (V (n + 1) - V n) =
      ∑ n ∈ Finset.range (M + 1), backwardDiff (N : ℝ)⁻¹ ψ ((n : ℝ) / N) • V n := by
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / N - (N : ℝ)⁻¹ = (n : ℝ) / N := fun n ↦ by
    push_cast; field_simp [hN_real]; ring
  simp_rw [smul_sub, Finset.sum_sub_distrib, backwardDiff_def, sub_smul, Finset.sum_sub_distrib]
  have h1 : ∑ n ∈ Finset.range (M + 1), ψ ((n : ℝ) / N - (N : ℝ)⁻¹) • V n =
      ∑ n ∈ Finset.range M, ψ ((n : ℝ) / N) • V (n + 1) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_div, zero_sub, hψ_neg, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hstep n]
  have h2 : ∑ n ∈ Finset.range (M + 1), ψ ((n : ℝ) / N) • V n =
      ∑ n ∈ Finset.range M, ψ ((n : ℝ) / N) • V n := by
    rw [Finset.sum_range_succ, hψ_end, zero_smul, add_zero]
  rw [h1, h2]

private lemma zeroExtendBump_eq_zero_of_le_zero {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    {x : ℝ} (hx : x ≤ 0) : zeroExtendBump w x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [zeroExtendBump_of_mem ⟨le_rfl, zero_le_one⟩, hw.zero_eq]
  · exact zeroExtendBump_of_notMem fun h ↦ not_le.mpr hx0 h.1

private lemma zeroExtendBump_eq_zero_of_one_le {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    {x : ℝ} (hx : 1 ≤ x) : zeroExtendBump w x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx1
  · rw [zeroExtendBump_of_mem ⟨zero_le_one, le_rfl⟩, hw.one_eq]
  · exact zeroExtendBump_of_notMem fun h ↦ not_le.mpr hx1 h.2

private lemma iterate_backwardDiff_zeroExtendBump_eq_zero_of_le_zero {w : ℝ → ℝ}
    (hw : IsSmoothBumpWeight w) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    (backwardDiff h)^[k] (zeroExtendBump w) x = 0 := by
  induction k generalizing x with
  | zero => exact zeroExtendBump_eq_zero_of_le_zero hw hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', backwardDiff_def, ih (by linarith), ih hx, sub_zero]

private lemma iterate_backwardDiff_zeroExtendBump_eq_zero_of_add_le {w : ℝ → ℝ}
    (hw : IsSmoothBumpWeight w) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {x : ℝ}
    (hx : 1 + (k : ℝ) * h ≤ x) :
    (backwardDiff h)^[k] (zeroExtendBump w) x = 0 := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    exact zeroExtendBump_eq_zero_of_one_le hw hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', backwardDiff_def]
    have hx1 : 1 + (k : ℝ) * h ≤ x - h := by push_cast at hx; linarith
    rw [ih hx1, ih (by linarith), sub_zero]

private lemma exists_bound_iteratedDeriv_zeroExtendBump {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (m : ℕ) : ∃ M ≥ (0 : ℝ), ∀ y : ℝ, ‖iteratedDeriv m (zeroExtendBump w) y‖ ≤ M := by
  have hcd_m : ContDiff ℝ m (zeroExtendBump w) :=
    (contDiff_zeroExtendBump hw).of_le (mod_cast le_top)
  have hcont : Continuous (iteratedDeriv m (zeroExtendBump w)) := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.continuous).comp
      hcd_m.continuous_iteratedFDeriv'
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hcont.continuousOn.abs
  refine ⟨|iteratedDeriv m (zeroExtendBump w) y₀|, abs_nonneg _, fun y ↦ ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact hy₀ hy
  · have hy_zero : iteratedDeriv m (zeroExtendBump w) y = 0 := by
      have h_ev : zeroExtendBump w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        rcases not_and_or.mp hy with hy_lt | hy_gt
        · filter_upwards [Iio_mem_nhds (not_le.mp hy_lt)] with z hz
          exact zeroExtendBump_eq_zero_of_le_zero hw hz.le
        · filter_upwards [Ioi_mem_nhds (not_le.mp hy_gt)] with z hz
          exact zeroExtendBump_eq_zero_of_one_le hw hz.le
      rw [(h_ev.iteratedDeriv m).eq_of_nhds, iteratedDeriv_const]
      cases m <;> simp
    rw [hy_zero, abs_zero]
    exact abs_nonneg _

private lemma eventually_half_natCast_le_weightSum {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ (1 / 2 : ℝ) * N ≤ weightSum w N := by
  have hlim := tendsto_inv_mul_weightSum_integral hw.continuousOn
  rw [hw.integral_eq_one] at hlim
  filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop 1] with N hN_half hN1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hmul := mul_le_mul_of_nonneg_right hN_half.le hN_pos.le
  rw [mul_comm (N : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
  exact ⟨hN1, hmul⟩

private lemma pow_sub_one_mul_sum_weight_mul_pow {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (m : ℕ) (ζ : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (ζ - 1) ^ m * ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * ζ ^ n =
      ∑ n ∈ Finset.range (N + m),
        (((backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) : ℝ) : ℂ) * ζ ^ n := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_zero, Function.iterate_zero, id_eq]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [zeroExtendBump_of_mem ⟨by positivity,
        (div_le_one hN_real).mpr (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)⟩]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]
    set ψ := (backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w)
    have hψ_neg : ψ (-(N : ℝ)⁻¹) = 0 :=
      iterate_backwardDiff_zeroExtendBump_eq_zero_of_le_zero hw (inv_nonneg.mpr hN_real.le) m
        (neg_nonpos.mpr (inv_nonneg.mpr hN_real.le))
    have hψ_end : ψ (((N + m : ℕ) : ℝ) / N) = 0 := by
      refine iterate_backwardDiff_zeroExtendBump_eq_zero_of_add_le hw (inv_nonneg.mpr hN_real.le)
        m ?_
      rw [Nat.cast_add, add_div, div_self hN_real.ne', div_eq_mul_inv]
    have h_sbp := sum_range_backwardDiff_smul_eq (E := ℂ) hN hψ_neg hψ_end (fun n ↦ ζ ^ n)
    have h_lhs : ∑ n ∈ Finset.range (N + m), ψ ((n : ℝ) / N) • (ζ ^ (n + 1) - ζ ^ n) =
        (ζ - 1) * ∑ n ∈ Finset.range (N + m), (ψ ((n : ℝ) / N) : ℂ) * ζ ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.real_smul, pow_succ']; ring
    rw [← h_lhs, h_sbp, ← Nat.add_assoc]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Function.iterate_succ_apply', Complex.real_smul]

/-- **Super-polynomial unit-circle character cancellation**: for any smooth bump weight $w$ and
exponent $m \in \mathbb{N}$, there exists $C \ge 0$ such that for every $\zeta \in \mathbb{C}$ with
$\|\zeta\| = 1$, $\zeta \ne 1$ and every $N \ge 1$,
$\bigl\| \sum_{n=0}^{N-1} w(n/N) \zeta^n \bigr\| \le C N \cdot N^{-m} / \|\zeta - 1\|^m$. -/
theorem norm_sum_weight_mul_pow_le {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ζ : ℂ), ‖ζ‖ = 1 → ζ ≠ 1 → ∀ N ≥ 1,
      ‖∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * ζ ^ n‖ ≤
        C * (N : ℝ) * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ m := by
  obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_bound_iteratedDeriv_zeroExtendBump hw m
  refine ⟨(m + 1 : ℝ) * M, by positivity, fun ζ hζ hζ1 N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1)
  have h_cd : ContDiff ℝ m (zeroExtendBump w) :=
    (contDiff_zeroExtendBump hw).of_le (mod_cast le_top)
  have h_term : ∀ n ∈ Finset.range (N + m),
      ‖(((backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) : ℝ) : ℂ) * ζ ^ n‖ ≤
        M * (N : ℝ)⁻¹ ^ m := fun n _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hζ, one_pow, mul_one]
    have hbd := norm_iterate_backwardDiff_le (N : ℝ)⁻¹ m h_cd hM_bound ((n : ℝ) / N)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)] at hbd
    simpa only [mul_comm] using hbd
  have h_sum_le :
      ‖ζ - 1‖ ^ m * ‖∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * ζ ^ n‖ ≤
        (m + 1 : ℝ) * M * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by
    rw [← norm_pow, ← norm_mul, pow_sub_one_mul_sum_weight_mul_pow hw m ζ hN]
    calc ‖∑ n ∈ Finset.range (N + m),
          (((backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) : ℝ) : ℂ) * ζ ^ n‖
        ≤ ∑ n ∈ Finset.range (N + m),
            ‖(((backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) : ℝ) : ℂ) *
              ζ ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (N + m), M * (N : ℝ)⁻¹ ^ m := Finset.sum_le_sum h_term
      _ = ((N + m : ℕ) : ℝ) * (M * (N : ℝ)⁻¹ ^ m) := by simp
      _ ≤ ((m + 1 : ℝ) * (N : ℝ)) * (M * (N : ℝ)⁻¹ ^ m) := by
          gcongr; push_cast
          nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN, show (0 : ℝ) ≤ m by positivity]
      _ = (m + 1 : ℝ) * M * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by ring
  rw [le_div_iff₀ (pow_pos hζ_sub_pos m), mul_comm _ (‖ζ - 1‖ ^ m)]
  exact h_sum_le

/-- Normalized variant of `Dynamics.norm_sum_weight_mul_pow_le` dividing by `weightSum w N`. -/
theorem norm_sum_weight_mul_pow_div_weightSum_le {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop, 0 < weightSum w N ∧
      ∀ (ζ : ℂ), ‖ζ‖ = 1 → ζ ≠ 1 →
        ‖∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * ζ ^ n‖ / weightSum w N ≤
          C * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ (m + 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_sum_weight_mul_pow_le hw m
  refine ⟨4 * C₀, by positivity,
    (eventually_half_natCast_le_weightSum hw).mono fun N ⟨hN1, hW_ge⟩ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  refine ⟨by linarith, fun ζ hζ hζ1 ↦ ?_⟩
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1)
  have hζ_sub_le : ‖ζ - 1‖ ≤ 2 := (norm_sub_le ζ 1).trans (by rw [hζ, norm_one]; norm_num)
  have h_sum := hbound ζ hζ hζ1 N hN1
  calc ‖∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * ζ ^ n‖ / weightSum w N
      ≤ (C₀ * (N : ℝ) * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ m) / ((1 / 2 : ℝ) * N) := by gcongr
    _ = (2 * C₀) * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ m := by field_simp [hN_pos.ne', hζ_sub_pos.ne']
    _ = (2 * C₀) * ‖ζ - 1‖ * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ (m + 1) := by
        rw [pow_succ']; field_simp [hζ_sub_pos.ne']
    _ ≤ (2 * C₀) * 2 * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ (m + 1) := by gcongr
    _ = (4 * C₀) * (N : ℝ)⁻¹ ^ m / ‖ζ - 1‖ ^ (m + 1) := by ring

end BackwardDiff

/-! ### 2. Super-Polynomial Convergence Along Periodic Orbits -/

section PeriodicRate

private noncomputable def periodicAntideriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (v : ℕ → E) (n : ℕ) : E :=
  (∑ k ∈ Finset.range (n % p), v k) -
    (p : ℝ)⁻¹ • ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range (j % p), v k

private lemma periodicAntideriv_add_period {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (v : ℕ → E) (n : ℕ) :
    periodicAntideriv p v (n + p) = periodicAntideriv p v n := by
  simp [periodicAntideriv, Nat.add_mod_right]

private lemma periodicAntideriv_succ_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) {v : ℕ → E}
    (hv_per : ∀ n : ℕ, v (n + p) = v n) (hv_sum : ∑ k ∈ Finset.range p, v k = 0) (n : ℕ) :
    periodicAntideriv p v (n + 1) - periodicAntideriv p v n = v n := by
  have hmod : ∀ m : ℕ, v (m % p) = v m := fun m ↦ by
    have hdiv : m = m % p + (m / p) * p := by
      rw [mul_comm, add_comm]; exact (Nat.div_add_mod m p).symm
    conv_rhs => rw [hdiv]
    clear hdiv
    induction m / p with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, hv_per, ih]
  rw [periodicAntideriv, periodicAntideriv, sub_sub_sub_cancel_right]
  by_cases hp1 : p = 1
  · subst hp1
    simp only [Nat.mod_one, Finset.range_zero, Finset.sum_empty, sub_self]
    rw [Finset.range_one, Finset.sum_singleton] at hv_sum
    rw [← hmod n, Nat.mod_one, hv_sum]
  · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hlt : n % p < p := Nat.mod_lt n hp
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h_wrap | h_lt
    · have h_next : (n + 1) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp_gt1, ← Nat.succ_eq_add_one, h_wrap, Nat.mod_self]
      rw [h_next, Finset.sum_range_zero, zero_sub]
      have h_split : ∑ k ∈ Finset.range p, v k =
          (∑ k ∈ Finset.range (n % p), v k) + v (n % p) := by
        conv_lhs => rw [← h_wrap, Finset.sum_range_succ]
      rw [hv_sum] at h_split
      have hneg := eq_neg_of_add_eq_zero_left h_split.symm
      rw [hneg, neg_neg, hmod n]
    · have h_next : (n + 1) % p = n % p + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp_gt1, Nat.mod_eq_of_lt h_lt]
      rw [h_next, Finset.sum_range_succ, add_sub_cancel_left, hmod n]

private lemma sum_periodicAntideriv_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) (v : ℕ → E) :
    ∑ j ∈ Finset.range p, periodicAntideriv p v j = 0 := by
  have hp_real : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [periodicAntideriv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ p, smul_smul, mul_inv_cancel₀ hp_real, one_smul, sub_self]

private noncomputable def iterPeriodicAntideriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) : ℕ → (ℕ → E) → (ℕ → E)
  | 0, v => v
  | k + 1, v => periodicAntideriv p (iterPeriodicAntideriv p k v)

private lemma iterPeriodicAntideriv_periodic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) {v : ℕ → E} (hv_per : ∀ n : ℕ, v (n + p) = v n) (k n : ℕ) :
    iterPeriodicAntideriv p k v (n + p) = iterPeriodicAntideriv p k v n := by
  cases k with
  | zero => exact hv_per n
  | succ k => exact periodicAntideriv_add_period p _ n

private lemma iterPeriodicAntideriv_sum_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) {v : ℕ → E} (hv_sum : ∑ j ∈ Finset.range p, v j = 0) (k : ℕ) :
    ∑ j ∈ Finset.range p, iterPeriodicAntideriv p k v j = 0 := by
  cases k with
  | zero => exact hv_sum
  | succ k => exact sum_periodicAntideriv_eq_zero hp _

private lemma iterPeriodicAntideriv_succ_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) {v : ℕ → E} (hv_per : ∀ n : ℕ, v (n + p) = v n)
    (hv_sum : ∑ j ∈ Finset.range p, v j = 0) (k n : ℕ) :
    iterPeriodicAntideriv p (k + 1) v (n + 1) - iterPeriodicAntideriv p (k + 1) v n =
      iterPeriodicAntideriv p k v n :=
  periodicAntideriv_succ_sub hp (iterPeriodicAntideriv_periodic p hv_per k)
    (iterPeriodicAntideriv_sum_eq_zero hp hv_sum k) n

private lemma sum_weight_periodic_sbp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 0 < p) {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) {v₀ : ℕ → E}
    (hv₀_per : ∀ n : ℕ, v₀ (n + p) = v₀ n) (hv₀_sum : ∑ j ∈ Finset.range p, v₀ j = 0)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∑ n ∈ Finset.range N, w ((n : ℝ) / N) • v₀ n =
      ∑ n ∈ Finset.range (N + m),
        (backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) •
          iterPeriodicAntideriv p m v₀ n := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction m with
  | zero =>
    simp only [Nat.add_zero, Function.iterate_zero, id_eq, iterPeriodicAntideriv]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [zeroExtendBump_of_mem ⟨by positivity,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)⟩]
  | succ k ih =>
    rw [ih]
    set ψ := (backwardDiff (N : ℝ)⁻¹)^[k] (zeroExtendBump w)
    have hψ_neg : ψ (-(N : ℝ)⁻¹) = 0 :=
      iterate_backwardDiff_zeroExtendBump_eq_zero_of_le_zero hw (inv_nonneg.mpr hN_pos.le) k
        (neg_nonpos.mpr (inv_nonneg.mpr hN_pos.le))
    have hψ_end : ψ (((N + k : ℕ) : ℝ) / N) = 0 := by
      refine iterate_backwardDiff_zeroExtendBump_eq_zero_of_add_le hw (inv_nonneg.mpr hN_pos.le)
        k ?_
      rw [Nat.cast_add, add_div, div_self hN_pos.ne', div_eq_mul_inv]
    have h_step_eq : ∀ n : ℕ, iterPeriodicAntideriv p k v₀ n =
        iterPeriodicAntideriv p (k + 1) v₀ (n + 1) - iterPeriodicAntideriv p (k + 1) v₀ n :=
      fun n ↦ (iterPeriodicAntideriv_succ_sub hp hv₀_per hv₀_sum k n).symm
    simp_rw [h_step_eq]
    rw [sum_range_backwardDiff_smul_eq hN hψ_neg hψ_end (iterPeriodicAntideriv p (k + 1) v₀),
      ← Nat.add_assoc]
    simp [ψ, Function.iterate_succ_apply']

/-- **Super-polynomial convergence for periodic orbits**: if $x \in X$ is a periodic point of
period $p > 0$ under $f : X \to X$, $w$ is a smooth bump weight on $[0, 1]$, $g : X \to E$ takes
values in any real seminormed space $E$, and $L = p^{-1} \sum_{k=0}^{p-1} g(f^k x)$, then for
every $m \in \mathbb{N}$ there exists $C \ge 0$ such that eventually
$\|A_{w, N}^f g(x) - L\| \le C \cdot N^{-m}$. -/
theorem weightedBirkhoffAverage_periodic_superpolynomial
    {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X} {x : X} {p : ℕ} (hp : 0 < p) (hx : Function.IsPeriodicPt f p x)
    {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (g : X → E) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ‖weightedBirkhoffAverage w f g N x -
          (p : ℝ)⁻¹ • ∑ k ∈ Finset.range p, g (f^[k] x)‖ ≤ C * (N : ℝ)⁻¹ ^ m := by
  let L : E := (p : ℝ)⁻¹ • ∑ k ∈ Finset.range p, g (f^[k] x)
  let v₀ : ℕ → E := fun n ↦ g (f^[n] x) - L
  have hv₀_per : ∀ n : ℕ, v₀ (n + p) = v₀ n := fun n ↦ by
    simp only [v₀]; rw [Function.iterate_add_apply, hx.eq]
  have hv₀_sum : ∑ k ∈ Finset.range p, v₀ k = 0 := by
    have hp_real : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [v₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ p, L, smul_smul, mul_inv_cancel₀ hp_real, one_smul, sub_self]
  let vm : ℕ → E := iterPeriodicAntideriv p m v₀
  let Bm : ℝ := (Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp⟩ fun j ↦ ‖vm j‖
  have hBm_nonneg : 0 ≤ Bm :=
    (norm_nonneg (vm 0)).trans (Finset.le_sup' (fun j ↦ ‖vm j‖) (Finset.mem_range.mpr hp))
  have hvm_bound : ∀ n : ℕ, ‖vm n‖ ≤ Bm := fun n ↦ by
    have hdiv : n = n % p + (n / p) * p := by
      rw [mul_comm, add_comm]; exact (Nat.div_add_mod n p).symm
    have hper : vm n = vm (n % p) := by
      conv_lhs => rw [hdiv]
      clear hdiv; dsimp only [vm]
      induction n / p with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, iterPeriodicAntideriv_periodic p hv₀_per, ih]
    rw [hper]
    exact Finset.le_sup' (fun j ↦ ‖vm j‖) (Finset.mem_range.mpr (Nat.mod_lt n hp))
  obtain ⟨Mm, hMm_nonneg, hMm_bound⟩ := exists_bound_iteratedDeriv_zeroExtendBump hw m
  have hcd_m : ContDiff ℝ m (zeroExtendBump w) :=
    (contDiff_zeroExtendBump hw).of_le (mod_cast le_top)
  refine ⟨2 * ((m + 1 : ℝ) * Mm * Bm), by positivity,
    (eventually_half_natCast_le_weightSum hw).mono fun N ⟨hN1, hW_ge⟩ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hW_pos : 0 < weightSum w N := by linarith
  have h_diff_sum : weightedBirkhoffSum w f g N x - weightSum w N • L =
      ∑ n ∈ Finset.range N, w ((n : ℝ) / N) • v₀ n := by
    rw [weightedBirkhoffSum_def, weightSum_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← smul_sub]
  have h_sum_norm : ‖weightedBirkhoffSum w f g N x - weightSum w N • L‖ ≤
      ((m + 1 : ℝ) * Mm * Bm) * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by
    rw [h_diff_sum, sum_weight_periodic_sbp hp hw hv₀_per hv₀_sum hN1 m]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (N + m),
          ‖(backwardDiff (N : ℝ)⁻¹)^[m] (zeroExtendBump w) ((n : ℝ) / N) • vm n‖
        ≤ ∑ _n ∈ Finset.range (N + m), (Mm * (N : ℝ)⁻¹ ^ m) * Bm := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hbd := norm_iterate_backwardDiff_le (N : ℝ)⁻¹ m hcd_m hMm_bound ((n : ℝ) / N)
          rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_comm] at hbd
          exact mul_le_mul hbd (hvm_bound n) (norm_nonneg _) (by positivity)
      _ = ((N + m : ℕ) : ℝ) * ((Mm * (N : ℝ)⁻¹ ^ m) * Bm) := by simp
      _ ≤ ((m + 1 : ℝ) * (N : ℝ)) * ((Mm * (N : ℝ)⁻¹ ^ m) * Bm) := by
          gcongr; push_cast
          nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1, show (0 : ℝ) ≤ m by positivity]
      _ = ((m + 1 : ℝ) * Mm * Bm) * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by ring
  have h_avg_diff : weightedBirkhoffAverage w f g N x - L =
      (weightSum w N)⁻¹ • (weightedBirkhoffSum w f g N x - weightSum w N • L) := by
    rw [smul_sub, ← weightedBirkhoffAverage_def, inv_smul_smul₀ hW_pos.ne']
  rw [h_avg_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), inv_mul_eq_div]
  calc ‖weightedBirkhoffSum w f g N x - weightSum w N • L‖ / weightSum w N
      ≤ (((m + 1 : ℝ) * Mm * Bm) * (N : ℝ) * (N : ℝ)⁻¹ ^ m) / ((1 / 2 : ℝ) * N) := by gcongr
    _ = 2 * ((m + 1 : ℝ) * Mm * Bm) * (N : ℝ)⁻¹ ^ m := by field_simp [hN_pos.ne']

end PeriodicRate

/-! ### 3. Diophantine Frequencies, Rapid Fourier Decay, and Quasi-Periodic Rate -/

section DiophantineAndFourier

/-- A frequency vector $\omega : d \to \mathbb{R}$ is *Diophantine of exponent $\tau$* if there
exists $c > 0$ such that for every nonzero integer wavevector $k : d \to \mathbb{Z}$,
$c / (\sum_i |k_i|)^\tau \le \bigl| \sum_i k_i \omega_i - \mathrm{round}(\sum_i k_i \omega_i)
\bigr|$. -/
def IsDiophantineFreq {d : Type*} [Fintype d] (ω : d → ℝ) (τ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
    c / (∑ i, (|(k i : ℝ)|)) ^ τ ≤ |∑ i, (k i : ℝ) * ω i - round (∑ i, (k i : ℝ) * ω i)|

/-- Definitional expansion of `PaperLib.Dynamics.IsDiophantineFreq`. -/
theorem isDiophantineFreq_def {d : Type*} [Fintype d] (ω : d → ℝ) (τ : ℝ) :
    IsDiophantineFreq ω τ =
      (∃ c > (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
        c / (∑ i, (|(k i : ℝ)|)) ^ τ ≤ |∑ i, (k i : ℝ) * ω i - round (∑ i, (k i : ℝ) * ω i)|) := by
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsDiophantineFreq`. -/
theorem isDiophantineFreq_iff {d : Type*} [Fintype d] (ω : d → ℝ) (τ : ℝ) :
    IsDiophantineFreq ω τ ↔
      ∃ c > (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
        c / (∑ i, (|(k i : ℝ)|)) ^ τ ≤ |∑ i, (k i : ℝ) * ω i - round (∑ i, (k i : ℝ) * ω i)| := by
  rfl

private lemma abs_neg_sub_round_neg (x : ℝ) : |-x - round (-x)| = |x - round x| := by
  refine le_antisymm ?_ ?_
  · calc |-x - round (-x)| ≤ |-x - (-(round x : ℤ) : ℤ)| := by simpa using round_le (-x) (-round x)
      _ = |x - round x| := by
          rw [Int.cast_neg, show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · calc |x - round x| ≤ |x - (-(round (-x) : ℤ) : ℤ)| := by simpa using round_le x (-round (-x))
      _ = |-x - round (-x)| := by
          rw [Int.cast_neg, show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

/-- Every badly approximable real number $\xi$ defines a $1$-dimensional Diophantine frequency of
exponent $\tau = 1$. -/
theorem isDiophantineFreq_singleton_of_badlyApproximable {ξ : ℝ}
    (hξ : TauCeti.BadlyApproximable ξ) :
    IsDiophantineFreq (fun _ : Fin 1 ↦ ξ) 1 := by
  obtain ⟨c, hc, hbad⟩ := TauCeti.badlyApproximable_iff.mp hξ
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  have hk0 : k 0 ≠ 0 := fun h ↦ hk (funext fun i ↦ by fin_cases i; exact h)
  let q : ℕ := (k 0).natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr hk0
  have hsum_k : ∑ i : Fin 1, |(k i : ℝ)| = q := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]; rfl
  have h_abs : |∑ i : Fin 1, (k i : ℝ) * ξ - round (∑ i : Fin 1, (k i : ℝ) * ξ)| =
      |(q : ℝ) * ξ - round ((q : ℝ) * ξ)| := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rcases Int.natAbs_eq (k 0) with hpos | hneg
    · rw [hpos, Int.cast_natCast]
    · rw [hneg, Int.cast_neg, Int.cast_natCast, neg_mul, abs_neg_sub_round_neg]
  rw [hsum_k, Real.rpow_one, h_abs, div_le_iff₀ (Nat.cast_pos.mpr hq), mul_comm _ (q : ℝ)]
  exact hbad q hq

/-- $\sqrt{2}$ defines a $1$-dimensional Diophantine frequency of exponent $\tau = 1$. -/
theorem isDiophantineFreq_sqrt_two : IsDiophantineFreq (fun _ : Fin 1 ↦ Real.sqrt 2) 1 :=
  isDiophantineFreq_singleton_of_badlyApproximable TauCeti.badlyApproximable_sqrt_two

/-- Jordan-type phase lower bound on the unit circle:
$4 |y - \mathrm{round}(y)| \le \|\exp(2\pi i y) - 1\|$ for every $y \in \mathbb{R}$. -/
theorem four_mul_abs_sub_round_le_norm_exp_sub_one (y : ℝ) :
    4 * |y - round y| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * y) - 1‖ := by
  let u : ℝ := y - round y
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round y
  have hexp_per : Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (2 * Real.pi * Complex.I * u) := by
    have hy : (y : ℂ) = (u : ℂ) + (round y : ℤ) := by
      simp only [u, Complex.ofReal_sub, Complex.ofReal_intCast]; ring
    rw [hy, mul_add, Complex.exp_add, show (2 * (Real.pi : ℂ) * Complex.I * ((round y : ℤ) : ℂ)) =
        ((round y : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h_factor : Complex.exp (2 * Real.pi * Complex.I * u) - 1 =
      Complex.exp ((Real.pi * u : ℝ) * Complex.I) * (2 * Complex.I * Real.sin (Real.pi * u)) := by
    have h1 : Complex.exp (2 * Real.pi * Complex.I * u) =
        Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
          Complex.exp ((Real.pi * u : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((Real.pi * u : ℝ) * Complex.I) -
        Complex.exp ((-(Real.pi * u) : ℝ) * Complex.I) =
        2 * Complex.I * Real.sin (Real.pi * u) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg]; push_cast; ring
    have h3 : Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
        Complex.exp ((-(Real.pi * u) : ℝ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    rw [h1, ← h3, ← mul_sub, h2]
  rw [hexp_per, h_factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpiu : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, hu_le]
  have hjordan := Real.mul_abs_le_abs_sin hpiu
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_pos.ne']
  rw [hsimp] at hjordan; dsimp only [u] at hjordan; linarith

/-- A continuous observable $g \in C(\mathbb{T}^d, \mathbb{C})$ has *rapid Fourier decay* if for
every $r \in \mathbb{N}$ there exists $C \ge 0$ such that for all nonzero $k : d \to \mathbb{Z}$,
$\|\widehat{g}(k)\| \le C / (\sum_{i \in d} |k_i|)^r$. -/
def HasRapidFourierDecay {d : Type*} [Fintype d] (g : C(UnitAddTorus d, ℂ)) : Prop :=
  ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
    ‖UnitAddTorus.mFourierCoeff g k‖ ≤ C / (∑ i, (|(k i : ℝ)|)) ^ r

/-- Definitional expansion of `PaperLib.Dynamics.HasRapidFourierDecay`. -/
theorem hasRapidFourierDecay_def {d : Type*} [Fintype d] (g : C(UnitAddTorus d, ℂ)) :
    HasRapidFourierDecay g =
      (∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
        ‖UnitAddTorus.mFourierCoeff g k‖ ≤ C / (∑ i, (|(k i : ℝ)|)) ^ r) := by
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasRapidFourierDecay`. -/
theorem hasRapidFourierDecay_iff {d : Type*} [Fintype d] (g : C(UnitAddTorus d, ℂ)) :
    HasRapidFourierDecay g ↔
      ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ k : d → ℤ, k ≠ 0 →
        ‖UnitAddTorus.mFourierCoeff g k‖ ≤ C / (∑ i, (|(k i : ℝ)|)) ^ r := by
  rfl

private lemma unitAddCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = (volume : Measure UnitAddCircle) := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

private lemma unitAddTorus_haar_eq_volume (d : Type*) [Fintype d] :
    (Measure.pi fun _ : d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus d)) :=
  congrArg Measure.pi (funext fun _ ↦ unitAddCircle_haar_eq_volume)

private lemma mFourierCoeff_volume_eq {d : Type*} [Fintype d] (g : UnitAddTorus d → ℂ)
    (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff g k = ∫ t : UnitAddTorus d, UnitAddTorus.mFourier (-k) t * g t := by
  rw [UnitAddTorus.mFourierCoeff]
  change ∫ t : UnitAddTorus d, UnitAddTorus.mFourier (-k) t * g t
      ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) =
    ∫ t : UnitAddTorus d, UnitAddTorus.mFourier (-k) t * g t ∂volume
  rw [unitAddTorus_haar_eq_volume]

private lemma mFourierCoeff_zero_eq_integral {d : Type*} [Fintype d] (g : UnitAddTorus d → ℂ) :
    UnitAddTorus.mFourierCoeff g 0 = ∫ t : UnitAddTorus d, g t := by
  rw [mFourierCoeff_volume_eq]; simp [UnitAddTorus.mFourier_zero]

private lemma norm_mFourier_apply {d : Type*} [Fintype d] (k : d → ℤ) (x : UnitAddTorus d) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private lemma mFourier_add_right {d : Type*} [Fintype d] (k : d → ℤ) (x y : UnitAddTorus d) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma integrable_mFourier_mul {d : Type*} [Fintype d] (g : C(UnitAddTorus d, ℂ))
    (k : d → ℤ) :
    Integrable (fun t : UnitAddTorus d ↦ UnitAddTorus.mFourier (-k) t * g t) :=
  ((UnitAddTorus.mFourier (-k)).continuous.mul g.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma mFourierCoeff_mFourier {d : Type*} [Fintype d] (n k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier n) k = if k = n then 1 else 0 := by
  by_cases h : k = n
  · subst h
    rw [mFourierCoeff_volume_eq]
    simp only [← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero,
      ContinuousMap.coe_one, Pi.one_apply, integral_const, ↓reduceIte]
    have hvol : (volume : Measure (UnitAddTorus d)) Set.univ = 1 := by
      rw [← unitAddTorus_haar_eq_volume, Measure.pi_univ]
      exact Finset.prod_eq_one fun _ _ ↦ measure_univ
    simp [measureReal_def, hvol]
  · simp only [h, ↓reduceIte]
    have h_ortho := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d)) k n
    simp only [h, ↓reduceIte, ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
      ← UnitAddTorus.mFourier_add] at h_ortho
    rw [UnitAddTorus.mFourierCoeff]
    refine Eq.trans ?_ h_ortho
    congr 1 with t
    simp only [smul_eq_mul, ← UnitAddTorus.mFourier_add, add_comm (-k) n]

private lemma one_le_l1_of_ne_zero {d : Type*} [Fintype d] {k : d → ℤ} (hk : k ≠ 0) :
    (1 : ℝ) ≤ ∑ i : d, |(k i : ℝ)| := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
  exact (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(k i₀ : ℝ)|).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j : ℝ)) (Finset.mem_univ i₀))

/-- Every Fourier monomial `UnitAddTorus.mFourier n` has rapid Fourier decay. -/
theorem hasRapidFourierDecay_mFourier {d : Type*} [Fintype d] (n : d → ℤ) :
    HasRapidFourierDecay (UnitAddTorus.mFourier n) := fun r ↦ by
  refine ⟨(∑ i, |(n i : ℝ)|) ^ r, by positivity, fun k hk ↦ ?_⟩
  rw [mFourierCoeff_mFourier]
  split_ifs with hkn
  · subst hkn
    rw [norm_one, le_div_iff₀ (pow_pos (by linarith [one_le_l1_of_ne_zero hk]) r), one_mul]
  · rw [norm_zero]; positivity

/-- The zero observable has rapid Fourier decay. -/
theorem hasRapidFourierDecay_zero {d : Type*} [Fintype d] :
    HasRapidFourierDecay (0 : C(UnitAddTorus d, ℂ)) := by
  intro r; refine ⟨0, le_rfl, fun k _ ↦ ?_⟩; rw [mFourierCoeff_volume_eq]; simp

/-- Sums of observables with rapid Fourier decay have rapid Fourier decay. -/
theorem hasRapidFourierDecay_add {d : Type*} [Fintype d] {g₁ g₂ : C(UnitAddTorus d, ℂ)}
    (hg₁ : HasRapidFourierDecay g₁) (hg₂ : HasRapidFourierDecay g₂) :
    HasRapidFourierDecay (g₁ + g₂) := by
  intro r
  obtain ⟨C₁, hC₁, h₁⟩ := hg₁ r
  obtain ⟨C₂, hC₂, h₂⟩ := hg₂ r
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k hk ↦ ?_⟩
  have hadd : UnitAddTorus.mFourierCoeff (g₁ + g₂) k =
      UnitAddTorus.mFourierCoeff g₁ k + UnitAddTorus.mFourierCoeff g₂ k := by
    simp only [mFourierCoeff_volume_eq, ContinuousMap.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_mFourier_mul g₁ k) (integrable_mFourier_mul g₂ k)
  rw [hadd]
  calc ‖UnitAddTorus.mFourierCoeff g₁ k + UnitAddTorus.mFourierCoeff g₂ k‖
      ≤ ‖UnitAddTorus.mFourierCoeff g₁ k‖ + ‖UnitAddTorus.mFourierCoeff g₂ k‖ := norm_add_le _ _
    _ ≤ C₁ / (∑ i, |(k i : ℝ)|) ^ r + C₂ / (∑ i, |(k i : ℝ)|) ^ r := add_le_add (h₁ k hk) (h₂ k hk)
    _ = (C₁ + C₂) / (∑ i, |(k i : ℝ)|) ^ r := by ring

/-- Scalar multiples of observables with rapid Fourier decay have rapid Fourier decay. -/
theorem hasRapidFourierDecay_smul {d : Type*} [Fintype d] (c : ℂ) {g : C(UnitAddTorus d, ℂ)}
    (hg : HasRapidFourierDecay g) : HasRapidFourierDecay (c • g) := by
  intro r
  obtain ⟨C, hC, h⟩ := hg r
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun k hk ↦ ?_⟩
  have hsmul : UnitAddTorus.mFourierCoeff (c • g) k = c * UnitAddTorus.mFourierCoeff g k := by
    simp only [mFourierCoeff_volume_eq, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm, integral_const_mul]
  rw [hsmul, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg c)

/-- Every finite linear combination of Fourier monomials on `UnitAddTorus d` has rapid Fourier
decay. -/
theorem hasRapidFourierDecay_finset_sum_mFourier {d ι : Type*} [Fintype d] (s : Finset ι)
    (c : ι → ℂ) (n : ι → d → ℤ) :
    HasRapidFourierDecay (∑ j ∈ s, c j • UnitAddTorus.mFourier (n j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRapidFourierDecay_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasRapidFourierDecay_add
      (hasRapidFourierDecay_smul (c a) (hasRapidFourierDecay_mFourier (n a))) ih

private lemma summable_int_inv_one_add_abs_sq :
    Summable (fun z : ℤ ↦ ((1 + |(z : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h2).congr fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa [Int.cast_natCast, abs_of_nonneg] using hnat,
    by simpa [Int.cast_neg, Int.cast_natCast, abs_neg] using hnat⟩

private lemma summable_pi_fin_prod {n : ℕ} {f : ℤ → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (hf : Summable f) :
    Summable (fun k : Fin n → ℤ ↦ ∏ i : Fin n, f (k i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℤ) 0).toEquiv
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) ↦ f p.1 * ∏ j : Fin n, f (p.2 j)) :=
      hf.mul_of_nonneg ih hf_nn (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _)
    have hprod' : Summable (fun p : ℤ × (Fin n → ℤ) ↦ ∏ i : Fin (n + 1), f (e.symm p i)) := by
      refine hprod.congr fun p ↦ ?_
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact e.symm.summable_iff.mp hprod'

private lemma summable_pi_fintype_prod {d : Type*} [Fintype d] {f : ℤ → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (hf : Summable f) :
    Summable (fun k : d → ℤ ↦ ∏ i : d, f (k i)) := by
  let e : (d → ℤ) ≃ (Fin (Fintype.card d) → ℤ) :=
    Equiv.piCongrLeft (fun _ ↦ ℤ) (Fintype.equivFin d)
  rw [← e.symm.summable_iff]
  refine (summable_pi_fin_prod (n := Fintype.card d) hf_nn hf).congr fun k ↦ ?_
  dsimp only [Function.comp_def, e]
  rw [← Equiv.prod_comp (Fintype.equivFin d).symm]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Equiv.piCongrLeft_symm_apply]

private lemma summable_inv_l1_pow_two_mul_card {d : Type*} [Fintype d] :
    Summable (fun k : d → ℤ ↦ if k = 0 then (0 : ℝ) else
      (∑ i, |(k i : ℝ)|)⁻¹ ^ (2 * Fintype.card d)) := by
  let f : ℤ → ℝ := fun z ↦ ((1 + |(z : ℝ)|) ^ 2)⁻¹
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by positivity
  have hprod : Summable (fun k : d → ℤ ↦ (2 : ℝ) ^ (2 * Fintype.card d) * ∏ i : d, f (k i)) :=
    (summable_pi_fintype_prod hf_nn summable_int_inv_one_add_abs_sq).mul_left _
  refine hprod.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  split_ifs with hk0
  · positivity
  · have h1 : (1 : ℝ) ≤ ∑ i, |(k i : ℝ)| := one_le_l1_of_ne_zero hk0
    have h_each : ∀ i : d, 1 + |(k i : ℝ)| ≤ 2 * ∑ j, |(k j : ℝ)| := fun i ↦ by
      have hi := Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j : ℝ)) (Finset.mem_univ i)
      linarith
    have h_prod_le : ∏ i : d, (1 + |(k i : ℝ)|) ^ 2 ≤
        (2 * ∑ j, |(k j : ℝ)|) ^ (2 * Fintype.card d) := by
      calc ∏ i : d, (1 + |(k i : ℝ)|) ^ 2
          ≤ ∏ _i : d, (2 * ∑ j, |(k j : ℝ)|) ^ 2 :=
            Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ by gcongr; exact h_each i
        _ = (2 * ∑ j, |(k j : ℝ)|) ^ (2 * Fintype.card d) := by
            simp [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have h_pos_prod : 0 < ∏ i : d, (1 + |(k i : ℝ)|) ^ 2 :=
      Finset.prod_pos fun i _ ↦ by positivity
    calc (∑ i, |(k i : ℝ)|)⁻¹ ^ (2 * Fintype.card d)
        = (2 : ℝ) ^ (2 * Fintype.card d) * (2 * ∑ j, |(k j : ℝ)|)⁻¹ ^ (2 * Fintype.card d) := by
          rw [mul_inv, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
            one_mul]
      _ ≤ (2 : ℝ) ^ (2 * Fintype.card d) * (∏ i : d, (1 + |(k i : ℝ)|) ^ 2)⁻¹ := by
          gcongr; rw [inv_pow]; exact inv_anti₀ h_pos_prod h_prod_le
      _ = (2 : ℝ) ^ (2 * Fintype.card d) * ∏ i : d, f (k i) := by rw [Finset.prod_inv_distrib]

/-- Any observable with rapid Fourier decay has absolutely summable weighted Fourier coefficients
`k ↦ ‖mFourierCoeff g k‖ * (∑ i, |k i|) ^ s` for every `s : ℕ`. -/
theorem HasRapidFourierDecay.summable_norm_mul_pow {d : Type*} [Fintype d]
    {g : C(UnitAddTorus d, ℂ)} (hg : HasRapidFourierDecay g) (s : ℕ) :
    Summable (fun k : d → ℤ ↦
      if k = 0 then (0 : ℝ) else ‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ s) := by
  let r : ℕ := s + 2 * Fintype.card d
  obtain ⟨C, hC, hbound⟩ := hg r
  have hdom : Summable (fun k : d → ℤ ↦
      C * (if k = 0 then (0 : ℝ) else (∑ i, |(k i : ℝ)|)⁻¹ ^ (2 * Fintype.card d))) :=
    summable_inv_l1_pow_two_mul_card.mul_left C
  refine hdom.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  split_ifs with hk0
  · simp
  · have hpos : 0 < ∑ i, |(k i : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_l1_of_ne_zero hk0)
    calc ‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ s
        ≤ (C / (∑ i, |(k i : ℝ)|) ^ r) * (∑ i, |(k i : ℝ)|) ^ s := by gcongr; exact hbound k hk0
      _ = C * (∑ i, |(k i : ℝ)|)⁻¹ ^ (2 * Fintype.card d) := by
          dsimp only [r]; rw [pow_add, inv_pow]; field_simp [hpos.ne']

/-- Any observable with rapid Fourier decay has absolutely summable Fourier coefficients. -/
theorem HasRapidFourierDecay.summable_norm_mFourierCoeff {d : Type*} [Fintype d]
    {g : C(UnitAddTorus d, ℂ)} (hg : HasRapidFourierDecay g) :
    Summable (fun k : d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff g k‖) := by
  have hsingle : Summable (fun k : d → ℤ ↦
      if k = 0 then ‖UnitAddTorus.mFourierCoeff g 0‖ else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [hk]
  refine (hsingle.add (hg.summable_norm_mul_pow 0)).congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk]

/-- Any observable with rapid Fourier decay has summable Fourier coefficients. -/
theorem HasRapidFourierDecay.summable_mFourierCoeff {d : Type*} [Fintype d]
    {g : C(UnitAddTorus d, ℂ)} (hg : HasRapidFourierDecay g) :
    Summable (UnitAddTorus.mFourierCoeff g) :=
  hg.summable_norm_mFourierCoeff.of_norm

private lemma equivIco_unitAddCircle_eq_add_int (x : ℝ) :
    ∃ k : ℤ, (AddCircle.equivIco 1 0 (x : UnitAddCircle) : ℝ) = x + k := by
  have hmk : ((AddCircle.equivIco 1 0 (x : UnitAddCircle) : ℝ) : UnitAddCircle) =
      (x : UnitAddCircle) := AddCircle.coe_equivIco
  rw [QuotientAddGroup.eq_iff_sub_mem] at hmk
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmk
  rw [zsmul_one] at hk
  exact ⟨k, by linarith⟩

/-- Lift of a continuous $\mathbb{Z}^d$-periodic function $G : (d \to \mathbb{R}) \to \mathbb{C}$
to a continuous function on `UnitAddTorus d`. -/
noncomputable def liftPeriodicToUnitAddTorus {d : Type*} (G : (d → ℝ) → ℂ)
    (hG_cont : Continuous G)
    (hG_per : ∀ (x : d → ℝ) (k : d → ℤ), G (fun i ↦ x i + k i) = G x) :
    C(UnitAddTorus d, ℂ) where
  toFun z := G (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ))
  continuous_toFun := by
    let q : (d → ℝ) → UnitAddTorus d := Pi.map (fun _ ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle))
    have hq : IsOpenQuotientMap q :=
      IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]
    have hcomp : (fun z : UnitAddTorus d ↦ G (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ))) ∘ q =
        G := by
      ext x
      choose k hk using fun i ↦ equivIco_unitAddCircle_eq_add_int (x i)
      change G (fun i ↦ (AddCircle.equivIco 1 0 ((x i : UnitAddCircle)) : ℝ)) = G x
      simp_rw [hk]; exact hG_per x k
    rwa [hcomp]

@[simp]
theorem liftPeriodicToUnitAddTorus_coe {d : Type*} (G : (d → ℝ) → ℂ)
    (hG_cont : Continuous G)
    (hG_per : ∀ (x : d → ℝ) (k : d → ℤ), G (fun i ↦ x i + k i) = G x) (x : d → ℝ) :
    liftPeriodicToUnitAddTorus G hG_cont hG_per (fun i ↦ (x i : UnitAddCircle)) = G x := by
  choose k hk using fun i ↦ equivIco_unitAddCircle_eq_add_int (x i)
  change G (fun i ↦ (AddCircle.equivIco 1 0 ((x i : UnitAddCircle)) : ℝ)) = G x
  simp_rw [hk]; exact hG_per x k

private noncomputable def coordPartialDeriv {d : Type*} [DecidableEq d] (i : d)
    (G : (d → ℝ) → ℂ) (x : d → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ G (Function.update x i t)) (x i)

private lemma contDiff_coordPartialDeriv {d : Type*} [Fintype d] [DecidableEq d] (i : d)
    {G : (d → ℝ) → ℂ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (coordPartialDeriv i G) := by
  have heq : coordPartialDeriv i G = fun x ↦
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))) (fderiv ℝ G x) := by
    ext x
    have h_upd : ∀ t : ℝ, x + (t - x i) • (Pi.single i (1 : ℝ) : d → ℝ) =
        Function.update x i t := fun t ↦ by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h_line : HasDerivAt (fun t : ℝ ↦ x + (t - x i) • (Pi.single i (1 : ℝ) : d → ℝ))
        (Pi.single i (1 : ℝ)) (x i) := by
      simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const
        (Pi.single i (1 : ℝ) : d → ℝ)).const_add x
    have h_pt : x + (x i - x i) • (Pi.single i (1 : ℝ) : d → ℝ) = x := by simp
    have hf := (h_pt ▸ ((hG.differentiable (by simp)) x).hasFDerivAt).comp_hasDerivAt (x i)
      h_line
    simp only [Function.comp_def, h_upd] at hf
    rw [coordPartialDeriv]
    simpa [Function.update_eq_self] using hf.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hG).2

private lemma periodic_coordPartialDeriv {d : Type*} [DecidableEq d] (i : d) {G : (d → ℝ) → ℂ}
    (hG_per : ∀ (x : d → ℝ) (k : d → ℤ), G (fun j ↦ x j + k j) = G x) :
    ∀ (x : d → ℝ) (k : d → ℤ),
      coordPartialDeriv i G (fun j ↦ x j + k j) = coordPartialDeriv i G x := by
  intro x k
  have h_slice : (fun t : ℝ ↦ G (Function.update (fun j ↦ x j + k j) i t)) =
      fun t : ℝ ↦ G (Function.update x i (t - k i)) := by
    ext t
    have hpt : Function.update (fun j ↦ x j + k j) i t =
        fun j ↦ Function.update x i (t - k i) j + k j := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hpt, hG_per]
  rw [coordPartialDeriv, h_slice,
    deriv_comp_sub_const (fun t : ℝ ↦ G (Function.update x i t)) (k i : ℝ)]
  simp [coordPartialDeriv]

private lemma hasDerivAt_update_coordPartialDeriv {d : Type*} [Fintype d] [DecidableEq d] (i : d)
    {G : (d → ℝ) → ℂ} (hG_cd : ContDiff ℝ (⊤ : ℕ∞) G) (x : d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ G (Function.update x i t))
      (coordPartialDeriv i G (Function.update x i s)) s := by
  have h_upd : ∀ t : ℝ, Function.update x i t =
      Function.update x i 0 + t • (Pi.single i (1 : ℝ) : d → ℝ) := fun t ↦ by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hG_upd : (fun t : ℝ ↦ G (Function.update x i t)) =
      fun t : ℝ ↦ G (Function.update x i 0 + t • (Pi.single i (1 : ℝ) : d → ℝ)) :=
    funext fun t ↦ congrArg G (h_upd t)
  have h_diff_slice : DifferentiableAt ℝ (fun t : ℝ ↦ G (Function.update x i t)) s := by
    rw [hG_upd]
    exact (hG_cd.differentiable (by simp) _).comp s
      (((differentiableAt_id).smul_const _).const_add _)
  have h_fn : (fun t : ℝ ↦ G (Function.update (Function.update x i s) i t)) =
      fun t : ℝ ↦ G (Function.update x i t) := by ext t; simp [Function.update_idem]
  rw [coordPartialDeriv, Function.update_self, h_fn]
  exact h_diff_slice.hasDerivAt

private lemma mFourierCoeff_coordPartialDeriv {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d)
    (G : (d → ℝ) → ℂ) (hG_cd : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_per : ∀ (x : d → ℝ) (k : d → ℤ), G (fun j ↦ x j + k j) = G x)
    (k : d → ℤ) (hk : k i₀ ≠ 0) :
    UnitAddTorus.mFourierCoeff (liftPeriodicToUnitAddTorus G hG_cd.continuous hG_per) k =
      (2 * Real.pi * Complex.I * k i₀)⁻¹ *
        UnitAddTorus.mFourierCoeff
          (liftPeriodicToUnitAddTorus (coordPartialDeriv i₀ G)
            (contDiff_coordPartialDeriv i₀ hG_cd).continuous
            (periodic_coordPartialDeriv i₀ hG_per)) k := by
  let n_rest : ℕ := Fintype.card d - 1
  have hcard : n_rest + 1 = Fintype.card d := Nat.sub_add_cancel
    (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  let σ : Fin (n_rest + 1) ≃ d := (finCongr hcard).trans (Fintype.equivFin d).symm
  let j₀ : Fin (n_rest + 1) := σ.symm i₀
  let e_dom : (Fin (n_rest + 1) → UnitAddCircle) ≃ᵐ UnitAddTorus d :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) σ
  let e_split : (Fin (n_rest + 1) → UnitAddCircle) ≃ᵐ
      UnitAddCircle × (Fin n_rest → UnitAddCircle) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ UnitAddCircle) j₀
  let e : UnitAddTorus d ≃ᵐ UnitAddCircle × (Fin n_rest → UnitAddCircle) :=
    e_dom.symm.trans e_split
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ UnitAddCircle) j₀).comp
      (volume_measurePreserving_piCongrLeft (fun _ ↦ UnitAddCircle) σ).symm
  let ins : UnitAddCircle → (Fin n_rest → UnitAddCircle) → UnitAddTorus d := fun t y ↦ e.symm (t, y)
  have hins_apply : ∀ t y l,
      ins t y (σ l) = j₀.insertNth (α := fun _ ↦ UnitAddCircle) t y l := fun t y l ↦ by
    change (e_dom (e_split.symm (t, y))) (σ l) = j₀.insertNth (α := fun _ ↦ UnitAddCircle) t y l
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rfl
  have hins_same : ∀ t y, ins t y i₀ = t := fun t y ↦ by
    rw [← σ.apply_symm_apply i₀, hins_apply t y j₀]; simp
  let idx_map : Fin n_rest → d := fun r ↦ σ (j₀.succAbove r)
  have hins_succ : ∀ t y r, ins t y (idx_map r) = y r := fun t y r ↦ by
    dsimp only [idx_map]; rw [hins_apply t y (j₀.succAbove r)]; simp
  have hins_inj_ne : ∀ j : d, j ≠ i₀ → ∃ r : Fin n_rest, idx_map r = j := fun j hj ↦ by
    have hj' : σ.symm j ≠ j₀ := fun h ↦ hj (σ.symm.injective h)
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨r, by simp [idx_map, hr]⟩
  have hins_cont : Continuous (fun p : UnitAddCircle × (Fin n_rest → UnitAddCircle) ↦
      ins p.1 p.2) := continuous_pi fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp_rw [hins_same]; exact continuous_fst
    · obtain ⟨r, rfl⟩ := hins_inj_ne j hj
      simp_rw [hins_succ]; exact (continuous_apply r).comp continuous_snd
  have hm_split : ∀ t y, UnitAddTorus.mFourier (-k) (ins t y) =
      (∏ r : Fin n_rest, fourier (-k (idx_map r)) (y r)) * fourier (-k i₀) t := fun t y ↦ by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    rw [← σ.prod_comp (fun j ↦ fourier (-k j) (ins t y j)), j₀.prod_univ_succAbove, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun r _ ↦ by
        change fourier (-k (idx_map r)) (ins t y (idx_map r)) = _; rw [hins_succ]
    · simp only [j₀, σ.apply_symm_apply, hins_same]
  have hrewrite : ∀ (h : C(UnitAddTorus d, ℂ)), UnitAddTorus.mFourierCoeff h k =
      ∫ y : Fin n_rest → UnitAddCircle,
        (∏ r : Fin n_rest, fourier (-k (idx_map r)) (y r)) *
          ∫ t : UnitAddCircle, fourier (-k i₀) t * h (ins t y) := fun h ↦ by
    rw [mFourierCoeff_volume_eq, ← he.symm.integral_comp']
    have hint_p : Integrable (fun p : UnitAddCircle × (Fin n_rest → UnitAddCircle) ↦
        UnitAddTorus.mFourier (-k) (ins p.1 p.2) * h (ins p.1 p.2)) volume :=
      (((UnitAddTorus.mFourier (-k)).continuous.comp hins_cont).mul
        (h.continuous.comp hins_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_p]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have h_fn : (fun t : UnitAddCircle ↦
        UnitAddTorus.mFourier (-k) (ins t y) * h (ins t y)) =
        fun t ↦ (∏ r : Fin n_rest, fourier (-k (idx_map r)) (y r)) *
          (fourier (-k i₀) t * h (ins t y)) := funext fun t ↦ by rw [hm_split, mul_assoc]
    simp_rw [h_fn, integral_const_mul]
  let g := liftPeriodicToUnitAddTorus G hG_cd.continuous hG_per
  let g' := liftPeriodicToUnitAddTorus (coordPartialDeriv i₀ G)
    (contDiff_coordPartialDeriv i₀ hG_cd).continuous (periodic_coordPartialDeriv i₀ hG_per)
  change UnitAddTorus.mFourierCoeff g k = _
  rw [hrewrite g, hrewrite g', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [mul_left_comm]; congr 1
  let y_real : d → ℝ := fun j ↦ (AddCircle.equivIco 1 0 (ins 0 y j) : ℝ)
  have hins_coe : ∀ s : ℝ, ins (s : UnitAddCircle) y =
      fun j ↦ ((Function.update y_real i₀ s j : ℝ) : UnitAddCircle) := fun s ↦ by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [hins_same]
    · obtain ⟨r, rfl⟩ := hins_inj_ne j hj
      simp only [Function.update_of_ne hj, y_real, AddCircle.coe_equivIco, hins_succ]
  have h1D_eq : ∀ (H : (d → ℝ) → ℂ) (hHc : Continuous H)
      (hHp : ∀ x (m : d → ℤ), H (fun j ↦ x j + m j) = H x),
      (∫ t : UnitAddCircle, fourier (-k i₀) t * liftPeriodicToUnitAddTorus H hHc hHp (ins t y)) =
        fourierCoeffOn zero_lt_one (fun s : ℝ ↦ H (Function.update y_real i₀ s)) (k i₀) := by
    intro H hHc hHp
    rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) 0
        (fun t : UnitAddCircle ↦ fourier (-k i₀) t *
          liftPeriodicToUnitAddTorus H hHc hHp (ins t y)), zero_add, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hins_coe s, liftPeriodicToUnitAddTorus_coe]
    congr 1; rw [fourier_coe_apply, fourier_coe_apply, sub_zero]
  rw [h1D_eq G hG_cd.continuous hG_per,
    h1D_eq (coordPartialDeriv i₀ G) (contDiff_coordPartialDeriv i₀ hG_cd).continuous
      (periodic_coordPartialDeriv i₀ hG_per)]
  have h_upd_cont : Continuous (fun s : ℝ ↦ Function.update y_real i₀ s) :=
    continuous_pi fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hj]; exact continuous_const
  have hint_deriv : IntervalIntegrable
      (fun s : ℝ ↦ coordPartialDeriv i₀ G (Function.update y_real i₀ s)) volume 0 1 :=
    ((contDiff_coordPartialDeriv i₀ hG_cd).continuous.comp h_upd_cont).intervalIntegrable 0 1
  rw [fourierCoeffOn_of_hasDerivAt zero_lt_one hk
    (fun s _ ↦ hasDerivAt_update_coordPartialDeriv i₀ hG_cd y_real s) hint_deriv]
  have hper_01 : G (Function.update y_real i₀ 1) = G (Function.update y_real i₀ 0) := by
    have heq : Function.update y_real i₀ 1 =
        fun j ↦ Function.update y_real i₀ 0 j + ((Pi.single i₀ (1 : ℤ) : d → ℤ) j : ℝ) := by
      ext j; by_cases hj : j = i₀ <;> simp [hj]
    rw [heq]; exact hG_per (Function.update y_real i₀ 0) (Pi.single i₀ 1)
  rw [hper_01, sub_self, mul_zero, zero_sub]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul]
  ring

/-- Every $C^\infty$ $\mathbb{Z}^d$-periodic function $G : (d \to \mathbb{R}) \to \mathbb{C}$
induces a continuous observable on `UnitAddTorus d` with rapid Fourier decay. -/
theorem hasRapidFourierDecay_liftPeriodicToUnitAddTorus {d : Type*} [Fintype d]
    (G : (d → ℝ) → ℂ) (hG_cd : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_per : ∀ (x : d → ℝ) (k : d → ℤ), G (fun j ↦ x j + k j) = G x) :
    HasRapidFourierDecay (liftPeriodicToUnitAddTorus G hG_cd.continuous hG_per) := by
  classical
  intro r
  by_cases hne : Nonempty d
  · let G_iter : d → ℕ → (d → ℝ) → ℂ := fun i m ↦ (coordPartialDeriv i)^[m] G
    have hG_iter_cd : ∀ i m, ContDiff ℝ (⊤ : ℕ∞) (G_iter i m) := fun i m ↦ by
      induction m with
      | zero => simpa [G_iter] using hG_cd
      | succ m ih =>
        simpa [G_iter, Function.iterate_succ_apply'] using contDiff_coordPartialDeriv i ih
    have hG_iter_per : ∀ i m (x : d → ℝ) (k : d → ℤ),
        G_iter i m (fun j ↦ x j + k j) = G_iter i m x := fun i m ↦ by
      induction m with
      | zero => simpa [G_iter] using hG_per
      | succ m ih =>
        simpa [G_iter, Function.iterate_succ_apply'] using periodic_coordPartialDeriv i ih
    let g_iter : d → ℕ → C(UnitAddTorus d, ℂ) := fun i m ↦
      liftPeriodicToUnitAddTorus (G_iter i m) (hG_iter_cd i m).continuous (hG_iter_per i m)
    have hnorm_coeff_le : ∀ (h : C(UnitAddTorus d, ℂ)) (k : d → ℤ),
        ‖UnitAddTorus.mFourierCoeff h k‖ ≤ ‖h‖ := fun h k ↦ by
      rw [mFourierCoeff_volume_eq]
      calc ‖∫ t : UnitAddTorus d, UnitAddTorus.mFourier (-k) t * h t‖
          ≤ ∫ t : UnitAddTorus d, ‖UnitAddTorus.mFourier (-k) t * h t‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _t : UnitAddTorus d, ‖h‖ := by
            refine integral_mono (integrable_mFourier_mul h k).norm (integrable_const _) fun t ↦ ?_
            rw [norm_mul, norm_mFourier_apply, one_mul]; exact h.norm_coe_le_norm t
        _ = ‖h‖ := by
            have hvol : (volume : Measure (UnitAddTorus d)) Set.univ = 1 := by
              rw [← unitAddTorus_haar_eq_volume, Measure.pi_univ]
              exact Finset.prod_eq_one fun _ _ ↦ measure_univ
            simp [measureReal_def, hvol]
    have h_iter_ibp : ∀ i m (k : d → ℤ), k i ≠ 0 →
        ‖UnitAddTorus.mFourierCoeff (g_iter i 0) k‖ =
          (2 * Real.pi * |(k i : ℝ)|)⁻¹ ^ m * ‖UnitAddTorus.mFourierCoeff (g_iter i m) k‖ := by
      intro i m k hk
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih, pow_succ']
        have hstep := mFourierCoeff_coordPartialDeriv i (G_iter i m) (hG_iter_cd i m)
          (hG_iter_per i m) k hk
        have hg'_eq : liftPeriodicToUnitAddTorus (coordPartialDeriv i (G_iter i m))
            (contDiff_coordPartialDeriv i (hG_iter_cd i m)).continuous
            (periodic_coordPartialDeriv i (hG_iter_per i m)) = g_iter i (m + 1) := by
          ext z; simp [g_iter, G_iter, Function.iterate_succ_apply']
        rw [hg'_eq] at hstep
        have hstep_norm : ‖UnitAddTorus.mFourierCoeff (g_iter i m) k‖ =
            (2 * Real.pi * |(k i : ℝ)|)⁻¹ * ‖UnitAddTorus.mFourierCoeff (g_iter i (m + 1)) k‖ := by
          rw [show g_iter i m = liftPeriodicToUnitAddTorus (G_iter i m)
            (hG_iter_cd i m).continuous (hG_iter_per i m) from rfl, hstep, norm_mul, norm_inv]
          congr 2
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
        rw [hstep_norm]; ring
    let Mr : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : d ↦ ‖g_iter i r‖
    have hMr_nn : 0 ≤ Mr := (norm_nonneg _).trans
      (Finset.le_sup' (fun i : d ↦ ‖g_iter i r‖) (Finset.mem_univ (Classical.arbitrary d)))
    refine ⟨Mr * ((Fintype.card d : ℝ) / (2 * Real.pi)) ^ r, by positivity, fun k hk ↦ ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : d ↦ |(k i : ℝ)|)
      Finset.univ_nonempty
    have hki₀ : k i₀ ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by
      have hi := hi₀ i (Finset.mem_univ i)
      rw [h0, Int.cast_zero, abs_zero, abs_nonpos_iff, Int.cast_eq_zero] at hi; exact hi)
    have hsum_le : ∑ i : d, |(k i : ℝ)| ≤ (Fintype.card d : ℝ) * |(k i₀ : ℝ)| := by
      calc ∑ i : d, |(k i : ℝ)| ≤ ∑ _i : d, |(k i₀ : ℝ)| :=
            Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (Fintype.card d : ℝ) * |(k i₀ : ℝ)| := by simp
    have hsum_pos : 0 < ∑ i : d, |(k i : ℝ)| := lt_of_lt_of_le
      (abs_pos.mpr (Int.cast_ne_zero.mpr hki₀))
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j : ℝ)) (Finset.mem_univ i₀))
    have hinv_le : (2 * Real.pi * |(k i₀ : ℝ)|)⁻¹ ≤
        ((Fintype.card d : ℝ) / (2 * Real.pi)) / ∑ i : d, |(k i : ℝ)| := by
      rw [div_div, le_div_iff₀ (mul_pos (by positivity) hsum_pos), inv_mul_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, hsum_le]
    have hg0_eq : liftPeriodicToUnitAddTorus G hG_cd.continuous hG_per = g_iter i₀ 0 := rfl
    rw [hg0_eq, h_iter_ibp i₀ r k hki₀]
    calc (2 * Real.pi * |(k i₀ : ℝ)|)⁻¹ ^ r * ‖UnitAddTorus.mFourierCoeff (g_iter i₀ r) k‖
        ≤ (((Fintype.card d : ℝ) / (2 * Real.pi)) / ∑ i : d, |(k i : ℝ)|) ^ r * Mr := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hinv_le r)
            ((hnorm_coeff_le (g_iter i₀ r) k).trans
              (Finset.le_sup' (fun i : d ↦ ‖g_iter i r‖) (Finset.mem_univ i₀)))
            (norm_nonneg _) (by positivity)
      _ = Mr * ((Fintype.card d : ℝ) / (2 * Real.pi)) ^ r / (∑ i : d, |(k i : ℝ)|) ^ r := by
          rw [div_pow, mul_comm, mul_div_assoc]
  · exact ⟨0, le_rfl, fun k hk ↦ (hk (funext fun i ↦ (hne ⟨i⟩).elim)).elim⟩

private lemma weightedBirkhoffSum_mFourier_tsum_sub {d : Type*} [Fintype d]
    (g : C(UnitAddTorus d, ℂ)) (hg : HasRapidFourierDecay g) (w : ℝ → ℝ)
    (a x : UnitAddTorus d) (N : ℕ) :
    weightedBirkhoffSum w (· + a) g N x - (weightSum w N : ℂ) * ∫ t : UnitAddTorus d, g t =
      ∑' k : d → ℤ, if k = 0 then (0 : ℂ) else
        UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
          ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n := by
  have h_iter : ∀ n : ℕ, (· + a)^[n] x = x + n • a := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  have hm_shift : ∀ (k : d → ℤ) (n : ℕ),
      UnitAddTorus.mFourier k (x + n • a) =
        UnitAddTorus.mFourier k x * (UnitAddTorus.mFourier k a) ^ n := fun k n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, mFourier_add_right, ih, pow_succ, mul_assoc]
  have h_term_summable : ∀ n : ℕ, Summable (fun k : d → ℤ ↦
      (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
        (UnitAddTorus.mFourier k a) ^ n)) := fun n ↦ by
    refine ((hg.summable_norm_mFourierCoeff.mul_left |w ((n : ℝ) / N)|).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_mFourier_apply, norm_mFourier_apply, one_pow, mul_one, mul_one]
  have h_each : ∀ n ∈ Finset.range N, w ((n : ℝ) / N) • g ((· + a)^[n] x) =
      ∑' k : d → ℤ, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourierCoeff g k *
        UnitAddTorus.mFourier k x * (UnitAddTorus.mFourier k a) ^ n) := fun n _ ↦ by
    rw [h_iter n, Complex.real_smul,
      ← (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hg.summable_mFourierCoeff
        (x + n • a)).tsum_eq, ← tsum_mul_left]
    congr 1 with k; rw [smul_eq_mul, hm_shift k n]; ring
  have h_wb_tsum : weightedBirkhoffSum w (· + a) g N x =
      ∑' k : d → ℤ, UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
        ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n := by
    rw [weightedBirkhoffSum_def, Finset.sum_congr rfl h_each,
      ← Summable.tsum_finsetSum (fun n _ ↦ h_term_summable n)]
    congr 1 with k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h_full_summable : Summable (fun k : d → ℤ ↦
      UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
        ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n) := by
    refine (summable_sum fun n (_ : n ∈ Finset.range N) ↦ h_term_summable n).congr fun k ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hk0_val : UnitAddTorus.mFourierCoeff g 0 * UnitAddTorus.mFourier 0 x *
      ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier 0 a) ^ n =
      (weightSum w N : ℂ) * ∫ t : UnitAddTorus d, g t := by
    rw [mFourierCoeff_zero_eq_integral, UnitAddTorus.mFourier_zero]
    simp only [ContinuousMap.one_apply, one_pow, mul_one, weightSum_def, Complex.ofReal_sum]; ring
  have hsplit := h_full_summable.tsum_eq_add_tsum_ite (0 : d → ℤ)
  rw [hk0_val] at hsplit
  rw [h_wb_tsum, hsplit, add_sub_cancel_left]

private lemma diophantine_norm_mFourier_sub_one_ge {d : Type*} [Fintype d] {ω : d → ℝ} {τ c : ℝ}
    (hc : 0 < c)
    (hdioph : ∀ k : d → ℤ, k ≠ 0 →
      c / (∑ i, (|(k i : ℝ)|)) ^ τ ≤ |∑ i, (k i : ℝ) * ω i - round (∑ i, (k i : ℝ) * ω i)|)
    {s : ℕ} (hτ_le_s : τ ≤ (s : ℝ)) {k : d → ℤ} (hk0 : k ≠ 0) :
    let a : UnitAddTorus d := fun i ↦ (ω i : UnitAddCircle)
    4 * c / (∑ i : d, |(k i : ℝ)|) ^ s ≤ ‖UnitAddTorus.mFourier k a - 1‖ ∧
      ‖UnitAddTorus.mFourier k a‖ = 1 := by
  let a : UnitAddTorus d := fun i ↦ (ω i : UnitAddCircle)
  have hζ_eq : UnitAddTorus.mFourier k a =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (k i : ℝ) * ω i) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, a, fourier_coe_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; simp only [Complex.ofReal_one, div_one]; ring
  have hζ_norm : ‖UnitAddTorus.mFourier k a‖ = 1 := by
    rw [hζ_eq, show (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : d, (k i : ℝ) * ω i : ℝ) : ℂ)) =
        ((2 * Real.pi * ∑ i : d, (k i : ℝ) * ω i : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h_l1_ge1 : (1 : ℝ) ≤ ∑ i : d, |(k i : ℝ)| := one_le_l1_of_ne_zero hk0
  have h_jor := four_mul_abs_sub_round_le_norm_exp_sub_one (∑ i : d, (k i : ℝ) * ω i)
  rw [← hζ_eq] at h_jor
  have h_rpow : (∑ i : d, |(k i : ℝ)|) ^ τ ≤ (∑ i : d, |(k i : ℝ)|) ^ s := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_l1_ge1 hτ_le_s
  refine ⟨?_, hζ_norm⟩
  calc 4 * c / (∑ i : d, |(k i : ℝ)|) ^ s
      ≤ 4 * c / (∑ i : d, |(k i : ℝ)|) ^ τ := by gcongr
    _ = 4 * (c / (∑ i : d, |(k i : ℝ)|) ^ τ) := by ring
    _ ≤ 4 * |∑ i : d, (k i : ℝ) * ω i - round (∑ i : d, (k i : ℝ) * ω i)| :=
        mul_le_mul_of_nonneg_left (hdioph k hk0) (by norm_num)
    _ ≤ ‖UnitAddTorus.mFourier k a - 1‖ := h_jor

/-- **Super-polynomial convergence for Diophantine quasi-periodic torus translations**:
for any Diophantine frequency vector $\omega : d \to \mathbb{R}$ of exponent $\tau$, any
observable $g \in C(\mathbb{T}^d, \mathbb{C})$ with rapid Fourier decay, and any smooth bump
weight $w$, the $w$-weighted Birkhoff averages along the translation $x \mapsto x + \alpha$
($\alpha_i = \omega_i \bmod 1$) satisfy
$\| A_{w, N}^{T_\alpha} g(x) - \int_{\mathbb{T}^d} g(t)\,\mathrm{d}t \| \le C_m \, N^{-m}$
eventually for every $m \in \mathbb{N}$ and every $x \in \mathbb{T}^d$. -/
theorem weightedBirkhoffAverage_quasiperiodic_superpolynomial
    {d : Type*} [Fintype d] {ω : d → ℝ} {τ : ℝ} (hω : IsDiophantineFreq ω τ)
    {g : C(UnitAddTorus d, ℂ)} (hg : HasRapidFourierDecay g)
    {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (x : UnitAddTorus d) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ‖weightedBirkhoffAverage w (· + fun i ↦ (ω i : UnitAddCircle)) g N x -
          ∫ t : UnitAddTorus d, g t‖ ≤ C * (N : ℝ)⁻¹ ^ m := by
  obtain ⟨c, hc, hdioph⟩ := hω
  let a : UnitAddTorus d := fun i ↦ (ω i : UnitAddCircle)
  let s : ℕ := Nat.ceil (max τ 0)
  have hτ_le_s : τ ≤ (s : ℝ) := (le_max_left τ 0).trans (Nat.le_ceil _)
  obtain ⟨Cw, hCw, hcancel⟩ := norm_sum_weight_mul_pow_le hw m
  have h_sum_weight := hg.summable_norm_mul_pow (m * s)
  let B : ℝ := ∑' k : d → ℤ,
    if k = 0 then (0 : ℝ) else ‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ (m * s)
  have hB_nn : 0 ≤ B := tsum_nonneg fun k ↦ by split_ifs <;> positivity
  refine ⟨2 * (Cw * (4 * c)⁻¹ ^ m * B), by positivity,
    (eventually_half_natCast_le_weightSum hw).mono fun N ⟨hN1, hW_ge⟩ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hW_pos : 0 < weightSum w N := by linarith
  have h_dom := h_sum_weight.mul_left (Cw * (4 * c)⁻¹ ^ m * (N : ℝ) * (N : ℝ)⁻¹ ^ m)
  have h_term_le : ∀ k : d → ℤ,
      ‖if k = 0 then (0 : ℂ) else UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
          ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n‖ ≤
        (Cw * (4 * c)⁻¹ ^ m * (N : ℝ) * (N : ℝ)⁻¹ ^ m) *
          (if k = 0 then (0 : ℝ) else
            ‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ (m * s)) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      obtain ⟨h_sep, hζ_norm⟩ := diophantine_norm_mFourier_sub_one_ge hc hdioph hτ_le_s hk0
      have h_l1_pos : 0 < ∑ i : d, |(k i : ℝ)| :=
        lt_of_lt_of_le zero_lt_one (one_le_l1_of_ne_zero hk0)
      have h_sep_pos : 0 < ‖UnitAddTorus.mFourier k a - 1‖ := lt_of_lt_of_le (by positivity) h_sep
      have hζ_ne1 : UnitAddTorus.mFourier k a ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp h_sep_pos)
      have h_inv_sep : (‖UnitAddTorus.mFourier k a - 1‖)⁻¹ ^ m ≤
          (4 * c)⁻¹ ^ m * (∑ i : d, |(k i : ℝ)|) ^ (m * s) := by
        have h1 : (‖UnitAddTorus.mFourier k a - 1‖)⁻¹ ≤ (4 * c)⁻¹ * (∑ i : d, |(k i : ℝ)|) ^ s := by
          have h2 := inv_anti₀ (by positivity : 0 < 4 * c / (∑ i : d, |(k i : ℝ)|) ^ s) h_sep
          rwa [inv_div, div_eq_mul_inv, mul_comm _ (4 * c)⁻¹] at h2
        calc (‖UnitAddTorus.mFourier k a - 1‖)⁻¹ ^ m
            ≤ ((4 * c)⁻¹ * (∑ i : d, |(k i : ℝ)|) ^ s) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = (4 * c)⁻¹ ^ m * (∑ i : d, |(k i : ℝ)|) ^ (m * s) := by
              rw [mul_pow, ← pow_mul, mul_comm s m]
      have h_cancel := hcancel (UnitAddTorus.mFourier k a) hζ_norm hζ_ne1 N hN1
      rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one]
      calc ‖UnitAddTorus.mFourierCoeff g k‖ *
            ‖∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n‖
          ≤ ‖UnitAddTorus.mFourierCoeff g k‖ *
              (Cw * (N : ℝ) * (N : ℝ)⁻¹ ^ m / ‖UnitAddTorus.mFourier k a - 1‖ ^ m) := by gcongr
        _ = Cw * (N : ℝ) * (N : ℝ)⁻¹ ^ m * ‖UnitAddTorus.mFourierCoeff g k‖ *
              (‖UnitAddTorus.mFourier k a - 1‖)⁻¹ ^ m := by rw [div_eq_mul_inv, inv_pow]; ring
        _ ≤ Cw * (N : ℝ) * (N : ℝ)⁻¹ ^ m * ‖UnitAddTorus.mFourierCoeff g k‖ *
              ((4 * c)⁻¹ ^ m * (∑ i : d, |(k i : ℝ)|) ^ (m * s)) := by gcongr
        _ = (Cw * (4 * c)⁻¹ ^ m * (N : ℝ) * (N : ℝ)⁻¹ ^ m) *
              (‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ (m * s)) := by ring
  have h_norm_summable := h_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le
  have h_sum_norm_bound :
      ‖weightedBirkhoffSum w (· + a) g N x - (weightSum w N : ℂ) * ∫ t : UnitAddTorus d, g t‖ ≤
        Cw * (4 * c)⁻¹ ^ m * B * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by
    rw [weightedBirkhoffSum_mFourier_tsum_sub g hg w a x N]
    calc ‖∑' k : d → ℤ, if k = 0 then (0 : ℂ) else
            UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
              ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n‖
        ≤ ∑' k : d → ℤ, ‖if k = 0 then (0 : ℂ) else
            UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x *
              ∑ n ∈ Finset.range N, (w ((n : ℝ) / N) : ℂ) * (UnitAddTorus.mFourier k a) ^ n‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
      _ ≤ ∑' k : d → ℤ, (Cw * (4 * c)⁻¹ ^ m * (N : ℝ) * (N : ℝ)⁻¹ ^ m) *
            (if k = 0 then (0 : ℝ) else
              ‖UnitAddTorus.mFourierCoeff g k‖ * (∑ i, |(k i : ℝ)|) ^ (m * s)) :=
          h_norm_summable.tsum_le_tsum h_term_le h_dom
      _ = Cw * (4 * c)⁻¹ ^ m * B * (N : ℝ) * (N : ℝ)⁻¹ ^ m := by rw [tsum_mul_left]; ring
  have h_avg_diff : weightedBirkhoffAverage w (· + a) g N x - ∫ t : UnitAddTorus d, g t =
      (weightSum w N)⁻¹ • (weightedBirkhoffSum w (· + a) g N x -
        (weightSum w N : ℂ) * ∫ t : UnitAddTorus d, g t) := by
    rw [smul_sub, ← weightedBirkhoffAverage_def, Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hW_pos.ne'), one_mul]
  rw [h_avg_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), inv_mul_eq_div]
  calc ‖weightedBirkhoffSum w (· + a) g N x - (weightSum w N : ℂ) * ∫ t : UnitAddTorus d, g t‖ /
          weightSum w N
      ≤ (Cw * (4 * c)⁻¹ ^ m * B * (N : ℝ) * (N : ℝ)⁻¹ ^ m) / ((1 / 2 : ℝ) * N) := by gcongr
    _ = 2 * (Cw * (4 * c)⁻¹ ^ m * B) * (N : ℝ)⁻¹ ^ m := by field_simp [hN_pos.ne']

end DiophantineAndFourier

/-! ### 4. Contrast Witnesses: Weighted $O(N^{-m})$ vs. Unweighted $\Omega(1/N)$ -/

section RateWitnesses

/-- On `UnitAddCircle` under rotation by $\sqrt{2}$, the `expBumpWeight`-weighted Birkhoff
averages of the fundamental character `fourier 1` decay as $O(N^{-m})$ for every $m \in \mathbb{N}$.
-/
theorem tendsto_weightedBirkhoffAverage_sqrt_two_fourier_one_superpolynomial
    (x : UnitAddCircle) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ‖weightedBirkhoffAverage expBumpWeight (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·)
          (fourier (T := (1 : ℝ)) 1) N x‖ ≤ C * (N : ℝ)⁻¹ ^ m := by
  let π : UnitAddCircle → UnitAddTorus (Fin 1) := fun y _ ↦ y
  let g₁ : C(UnitAddTorus (Fin 1), ℂ) := UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ))
  have hsem : Function.Semiconj π (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·)
      (· + fun _ : Fin 1 ↦ ((Real.sqrt 2 : ℝ) : UnitAddCircle)) :=
    fun y ↦ funext fun _ ↦ add_comm _ y
  have hcomp : (fourier (T := (1 : ℝ)) 1 : UnitAddCircle → ℂ) = g₁ ∘ π := by
    ext y; simp [g₁, π, UnitAddTorus.mFourier]
  have hint0 : ∫ t : UnitAddTorus (Fin 1), UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) t = 0 :=
    by rw [← mFourierCoeff_zero_eq_integral, mFourierCoeff_mFourier]; simp [funext_iff]
  obtain ⟨C, hC, hbound⟩ := weightedBirkhoffAverage_quasiperiodic_superpolynomial
    isDiophantineFreq_sqrt_two (hasRapidFourierDecay_mFourier (fun _ : Fin 1 ↦ (1 : ℤ)))
    isSmoothBumpWeight_expBumpWeight (π x) m
  refine ⟨C, hC, hbound.mono fun N hN ↦ ?_⟩
  rw [hcomp, weightedBirkhoffAverage_comp_apply_of_semiconj hsem]
  dsimp only [g₁]
  simpa only [hint0, sub_zero] using hN

/-- On `UnitAddCircle` under rotation by $\sqrt{2}$, the unweighted Birkhoff averages of
`fourier 1` fail to decay as $o(1/N)$:
`¬ Tendsto (fun N : ℕ ↦ (N : ℝ) * ‖birkhoffAverage ℝ (a + ·) (fourier 1) N x‖) atTop (𝓝 0)`. -/
theorem not_tendsto_natCast_mul_norm_birkhoffAverage_sqrt_two_fourier_one
    (x : UnitAddCircle) :
    ¬ Tendsto (fun N : ℕ ↦ (N : ℝ) * ‖birkhoffAverage ℝ
        (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·) (fourier (T := (1 : ℝ)) 1) N x‖)
      atTop (𝓝 0) := by
  intro hlim
  let a : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let ζ : ℂ := fourier (T := (1 : ℝ)) 1 a
  have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2) := by
    simp only [ζ, a, fourier_coe_apply, Int.cast_one, mul_one, Complex.ofReal_one, div_one]
  have hζ_ne1 : ζ ≠ 1 := by
    obtain ⟨c, hc, hdioph⟩ := isDiophantineFreq_sqrt_two
    have h1 := hdioph (fun _ : Fin 1 ↦ (1 : ℤ)) (fun h ↦ by simpa using congrFun h 0)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_one,
      abs_one, Real.rpow_one, div_one, one_mul] at h1
    have h_jor := four_mul_abs_sub_round_le_norm_exp_sub_one (Real.sqrt 2)
    rw [← hζ_eq] at h_jor
    have hpos : 0 < ‖ζ - 1‖ := lt_of_lt_of_le (by positivity) ((mul_le_mul_of_nonneg_left h1
      (by norm_num : (0 : ℝ) ≤ 4)).trans h_jor)
    exact sub_ne_zero.mp (norm_pos_iff.mp hpos)
  have h_shift : ∀ n : ℕ, fourier (T := (1 : ℝ)) 1 ((a + ·)^[n] x) =
      fourier (T := (1 : ℝ)) 1 x * ζ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', fourier_apply, one_zsmul, AddCircle.toCircle_add,
        Circle.coe_mul, ← fourier_one, ← fourier_one, ih, pow_succ]
      change fourier (T := (1 : ℝ)) 1 a * (fourier (T := (1 : ℝ)) 1 x * ζ ^ n) =
        fourier (T := (1 : ℝ)) 1 x * (ζ ^ n * ζ)
      dsimp only [ζ]; ring
  have h_sum_eq : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * ‖birkhoffAverage ℝ (a + ·) (fourier (T := (1 : ℝ)) 1) N x‖ =
        ‖ζ ^ N - 1‖ / ‖ζ - 1‖ := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h_bsum : birkhoffSum (a + ·) (fourier (T := (1 : ℝ)) 1) N x =
        fourier (T := (1 : ℝ)) 1 x * ((ζ ^ N - 1) / (ζ - 1)) := by
      rw [birkhoffSum, Finset.sum_congr rfl (fun n _ ↦ h_shift n), ← Finset.mul_sum,
        geom_sum_eq hζ_ne1]
    rw [birkhoffAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hN_pos.ne', one_mul, h_bsum, norm_mul, norm_div]
    have hfx : ‖fourier (T := (1 : ℝ)) 1 x‖ = 1 := by simp [fourier_apply, Circle.norm_coe]
    rw [hfx, one_mul]
  have h_pow_lim : Tendsto (fun N : ℕ ↦ ‖ζ ^ N - 1‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ‖ζ - 1‖ * ((N : ℝ) * ‖birkhoffAverage ℝ (a + ·)
        (fourier (T := (1 : ℝ)) 1) N x‖)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := ‖ζ - 1‖)).mul hlim
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [h_sum_eq N hN, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ_ne1))]
  have hζ_pow_one : Tendsto (fun N : ℕ ↦ ζ ^ N) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr h_pow_lim
  have hζ_succ : Tendsto (fun N : ℕ ↦ ζ ^ (N + 1)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr hζ_pow_one
  have hζ_mul : Tendsto (fun N : ℕ ↦ ζ ^ (N + 1)) atTop (𝓝 (ζ * 1)) := by
    simpa only [pow_succ'] using (tendsto_const_nhds (x := ζ)).mul hζ_pow_one
  exact hζ_ne1 (by simpa only [mul_one] using (tendsto_nhds_unique hζ_succ hζ_mul).symm)

/-- Under the period-$2$ swap $T(y) = 1 - y$ on `Fin 2`, the `expBumpWeight`-weighted Birkhoff
averages of `bochnerFinTwoObs` converge super-polynomially to $(1/2, 1/2)$ at rate $O(N^{-m})$
for every $m \in \mathbb{N}$. -/
theorem weightedBirkhoffAverage_swap_bochnerFinTwoObs_superpolynomial (x : Fin 2) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ‖weightedBirkhoffAverage expBumpWeight (fun y : Fin 2 ↦ 1 - y)
          bochnerFinTwoObs N x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ≤ C * (N : ℝ)⁻¹ ^ m := by
  have hper : Function.IsPeriodicPt (fun y : Fin 2 ↦ 1 - y) 2 x := by fin_cases x <;> rfl
  have havg : (2 : ℝ)⁻¹ • ∑ k ∈ Finset.range 2,
      bochnerFinTwoObs (((fun y : Fin 2 ↦ 1 - y)^[k]) x) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    fin_cases x <;> (ext j; fin_cases j <;> simp [Finset.sum_range_succ])
  rw [← havg]
  exact weightedBirkhoffAverage_periodic_superpolynomial (p := 2) two_pos
    hper isSmoothBumpWeight_expBumpWeight bochnerFinTwoObs m

end RateWitnesses

end PaperLib.Dynamics
