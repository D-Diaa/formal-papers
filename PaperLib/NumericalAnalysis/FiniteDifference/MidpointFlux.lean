module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint-Flux Stencils, Variable-Coefficient Cancellation, and Spectral Symbols

General finite-difference theory for shifted midpoint stencils, conservative flux differences,
variable-coefficient reflection cancellation in 1D and 2D, discrete periodic conservation on
`ZMod N`, and Fourier spectral stability analysis:

1. **General 1D stencils & shifted Taylor**: `stencilApply`, `stencilMoment`,
   `stencilApply_shifted_taylor_isBigO`, `IsMidpointDiffStencil`, `IsMidpointInterpStencil`,
   `IsOuterFluxWeights`, `midpointDiff_taylor_isBigO`, `midpointDiff_leading_taylor_isBigO`,
   `midpointInterp_taylor_isBigO`, `midpointInterp_leading_taylor_isBigO`.
2. **Conservative fluxes & 1D variable-coefficient cancellation**: `outerFluxApply`,
   `outerFluxApply_taylor_isBigO`, `varCoeffMidpointFluxOp`,
   `varCoeffMidpointFluxOp_taylor_isBigO`.
3. **2D Cartesian mixed variable-coefficient consistency**: `varCoeffMixedMidpointOp`,
   `varCoeffMixedMidpointOp_taylor_isBigO`, `varCoeffMixedMidpointOp_const_one_taylor_isBigO`.
4. **Discrete periodic conservation (`ZMod N`)**: `periodicMidpointFluxDiv`,
   `periodicMidpointFluxDiv_sum_eq_zero`.
5. **Fourier symbols, spectral viscosity, & Von Neumann stability**: `symmStencilApply`,
   `symmStencilSymbol`, `symmStencilApply_exp`, `spectralViscosity`,
   `mul_symmStencilSymbol_eq_spectralViscosity`, `equivalentReynolds`, `IsNyquistNonzero`,
   `eulerAmplificationFactor`, `abs_eulerAmplificationFactor_le_one`.
6. **Non-vacuity & sharpness witnesses**: Nyquist non-vanishing separation, sharp Euler CFL, and
   1D/2D staggered second-order midpoint schemes with a 6-point antisymmetric $x$-filter.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics ContDiff Topology

namespace NumericalAnalysis

/-! ### Private Asymptotic and Calculus Helpers -/

private lemma isBigO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

private lemma isBigO_pow_pow_nhds_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x ^ m) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact Asymptotics.isBigO_refl _ _
  · exact (Asymptotics.isLittleO_pow_pow hlt).isBigO

private lemma tendsto_const_mul_nhds_zero (c : ℝ) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝 0) := by
  have hc0 : Continuous fun h : ℝ ↦ c * h := continuous_const.mul continuous_id
  exact (by simpa using hc0.tendsto 0 : Tendsto (fun h : ℝ ↦ c * h) (𝓝 0) (𝓝 0)).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_const_mul_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_mul_nhds_zero c)
    (Eventually.mono self_mem_nhdsWithin fun _ hh ↦ mul_ne_zero hc hh)

private lemma isBigO_scale_pow (c : ℝ) (n : ℕ) :
    (fun h : ℝ ↦ (c * h) ^ n) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
  rw [show (fun h : ℝ ↦ (c * h) ^ n) = fun h ↦ c ^ n * h ^ n by ext h; rw [mul_pow]]
  exact (Asymptotics.isBigO_refl _ _).const_mul_left _

private lemma isBigO_div_cx_h_of_pow_succ {f : ℝ → ℝ} {l : Filter ℝ} {cx : ℝ}
    (hl : ∀ᶠ h in l, h ≠ 0) {n : ℕ} (hf : f =O[l] (fun h : ℝ ↦ h ^ (n + 1))) :
    (fun h : ℝ ↦ (cx * h)⁻¹ * f h) =O[l] (fun h : ℝ ↦ h ^ n) := by
  have h1 : (fun h : ℝ ↦ (cx * h)⁻¹ * f h) =O[l] (fun h : ℝ ↦ cx⁻¹ * h ^ n) := by
    refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ (cx * h)⁻¹) l).mul hf).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [hl] with h hh
    rw [pow_succ', mul_inv_rev, mul_comm h⁻¹, mul_assoc cx⁻¹, ← mul_assoc h⁻¹,
      inv_mul_cancel₀ hh, one_mul]
  exact h1.trans ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ n) l).const_mul_left cx⁻¹)

private lemma isBigO_diff_shift_nhds_zero {g : ℝ → ℝ} {x r : ℝ}
    (hg : DifferentiableAt ℝ g x) :
    (fun h : ℝ ↦ g (x + r * h) - g x) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have hc : Continuous fun h : ℝ ↦ x + r * h :=
    continuous_const.add (continuous_const.mul continuous_id)
  have ht : Tendsto (fun h : ℝ ↦ x + r * h) (𝓝 0) (𝓝 x) := by simpa using hc.tendsto 0
  have h2 : (fun h : ℝ ↦ (x + r * h) - x) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    simpa only [add_sub_cancel_left] using
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 (0 : ℝ))).const_mul_left r
  exact (hg.isBigO_sub.comp_tendsto ht).trans h2

private lemma isBigO_pow_shift_mul {g : ℝ → ℝ} {x r a : ℝ} {ord : ℕ}
    (hg : DifferentiableAt ℝ g x) :
    (fun h : ℝ ↦ a * (g (x + r * h) - g x) * h ^ ord) =O[𝓝 0] (fun h : ℝ ↦ h ^ (ord + 1)) :=
  (((isBigO_diff_shift_nhds_zero (r := r) hg).const_mul_left a).mul
    (Asymptotics.isBigO_refl (· ^ ord) (𝓝 0))).congr' (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun h ↦ by dsimp only; rw [pow_succ', mul_comm h])

private lemma mem_Icc_of_mul_le_one (x r h : ℝ) (hle : |r| * |h| ≤ 1) :
    x + r * h ∈ Icc (x - 1) (x + 1) := by
  have h1 : |r * h| ≤ 1 := by rwa [abs_mul]
  rcases abs_le.mp h1 with ⟨ha, hb⟩; constructor <;> linarith

private lemma abs_sum_mul_le_of_bound {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {b : ι → ℝ}
    (hb : ∀ i ∈ s, |f i| ≤ b i) : |∑ i ∈ s, w i * f i| ≤ ∑ i ∈ s, |w i| * b i :=
  (Finset.abs_sum_le_sum_abs (fun i ↦ w i * f i) s).trans <|
    Finset.sum_le_sum fun i hi ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)

private lemma taylor_rem_bound_Icc {u : ℝ → ℝ} {N : ℕ} {x₀ y a b B : ℝ}
    (hu : ContDiff ℝ (N + 1) u) (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hB : ∀ t ∈ Icc a b, |iteratedDeriv (N + 1) u t| ≤ B) :
    |u y - ∑ m ∈ Finset.range (N + 1),
      ((m.factorial : ℝ)⁻¹ * (y - x₀) ^ m) * iteratedDeriv m u x₀| ≤
      B * |y - x₀| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x₀ hx₀)
  rcases eq_or_ne x₀ y with rfl | hne
  · simp only [sub_self, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one, iteratedDeriv_zero]
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul],
      zero_add]; norm_num
  · obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hu.contDiffOn
    have huq : UniqueDiffOn ℝ (uIcc x₀ y) := uniqueDiffOn_uIcc hne
    have hsum_eq : taylorWithinEval u N (uIcc x₀ y) x₀ y = ∑ m ∈ Finset.range (N + 1),
        ((m.factorial : ℝ)⁻¹ * (y - x₀) ^ m) * iteratedDeriv m u x₀ := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : (m : WithTop ℕ) ≤ (N + 1 : ℕ) :=
        Nat.cast_le.mpr (by rw [Finset.mem_range] at hm; omega)
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv huq
        ((hu.contDiffAt).of_le (by exact_mod_cast hmle)) left_mem_uIcc]
    rw [← hsum_eq, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hbd : |iteratedDeriv (N + 1) u x'| * |y - x₀| ^ (N + 1) ≤
        B * |y - x₀| ^ (N + 1) :=
      mul_le_mul_of_nonneg_right
        (hB x' (Ioo_subset_Icc_self.trans (uIcc_subset_Icc hx₀ hy) hx'))
        (pow_nonneg (abs_nonneg (y - x₀)) _)
    exact div_le_div_of_nonneg_right hbd (Nat.cast_nonneg _)

/-! ### 1. General 1D Stencils and Shifted Taylor Expansion -/

section Stencils1D

/-- Apply a 1D weighted stencil `(nodes, weights)` at scale `h` to `u : ℝ → V` around `x`. -/
noncomputable def stencilApply {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (weights : ι → ℝ) (h : ℝ) (u : ℝ → V) (x : ℝ) : V :=
  ∑ p : ι, weights p • u (x + nodes p * h)

theorem stencilApply_def {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (weights : ι → ℝ) (h : ℝ) (u : ℝ → V) (x : ℝ) :
    stencilApply nodes weights h u x = ∑ p : ι, weights p • u (x + nodes p * h) := rfl

section StencilApplyOps
variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (nodes weights : ι → ℝ)

@[simp, grind =] theorem stencilApply_zero (h x : ℝ) :
    stencilApply nodes weights h (0 : ℝ → V) x = 0 := by simp [stencilApply_def]
@[simp, grind =] theorem stencilApply_zero_step (u : ℝ → V) (x : ℝ) :
    stencilApply nodes weights 0 u x = (∑ p : ι, weights p) • u x := by
  simp [stencilApply_def, Finset.sum_smul]
@[simp, grind =] theorem stencilApply_add (h : ℝ) (u v : ℝ → V) (x : ℝ) :
    stencilApply nodes weights h (u + v) x =
      stencilApply nodes weights h u x + stencilApply nodes weights h v x := by
  simp [stencilApply_def, smul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem stencilApply_neg (h : ℝ) (u : ℝ → V) (x : ℝ) :
    stencilApply nodes weights h (-u) x = -stencilApply nodes weights h u x := by
  simp [stencilApply_def, Finset.sum_neg_distrib]
@[simp, grind =] theorem stencilApply_sub (h : ℝ) (u v : ℝ → V) (x : ℝ) :
    stencilApply nodes weights h (u - v) x =
      stencilApply nodes weights h u x - stencilApply nodes weights h v x := by
  simp [stencilApply_def, smul_sub, Finset.sum_sub_distrib]
@[simp, grind =] theorem stencilApply_smul (h c : ℝ) (u : ℝ → V) (x : ℝ) :
    stencilApply nodes weights h (c • u) x = c • stencilApply nodes weights h u x := by
  simp [stencilApply_def, Finset.smul_sum, smul_comm _ c]
@[simp, grind =] theorem stencilApply_const (h : ℝ) (c : V) (x : ℝ) :
    stencilApply nodes weights h (Function.const ℝ c) x = (∑ p : ι, weights p) • c := by
  simp [stencilApply_def, Finset.sum_smul]

end StencilApplyOps

/-- The `m`-th shifted factorial moment `(m!)⁻¹ * ∑ p, weights p * (nodes p - r) ^ m`. -/
noncomputable def stencilMoment {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∑ p : ι, weights p * (nodes p - r) ^ m

theorem stencilMoment_def {ι : Type*} [Fintype ι] (nodes weights : ι → ℝ) (r : ℝ) (m : ℕ) :
    stencilMoment nodes weights r m =
      (m.factorial : ℝ)⁻¹ * ∑ p : ι, weights p * (nodes p - r) ^ m := rfl

@[simp, grind =] theorem stencilMoment_zero {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) : stencilMoment nodes weights r 0 = ∑ p : ι, weights p := by
  simp [stencilMoment_def]

/-- Reflection law `stencilMoment (-nodes) weights (-r) m = (-1) ^ m * stencilMoment ...`. -/
theorem stencilMoment_neg_nodes {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (m : ℕ) :
    stencilMoment (fun p ↦ -nodes p) weights (-r) m =
      (-1 : ℝ) ^ m * stencilMoment nodes weights r m := by
  simp only [stencilMoment_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [show -nodes p - -r = (-1 : ℝ) * (nodes p - r) by ring, mul_pow]; ring

private lemma stencilApply_sub_shifted_taylor_eq {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r x h : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    stencilApply nodes weights h u x - ∑ m ∈ Finset.range (N + 1),
        stencilMoment nodes weights r m * iteratedDeriv m u (x + r * h) * h ^ m =
      ∑ p : ι, weights p * (u (x + nodes p * h) - ∑ m ∈ Finset.range (N + 1),
        ((m.factorial : ℝ)⁻¹ * ((nodes p - r) * h) ^ m) * iteratedDeriv m u (x + r * h)) := by
  simp only [stencilApply_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]; congr 1
  simp only [stencilMoment_def, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow]; ring

private lemma shifted_eval_taylor_isBigO {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) (x r c : ℝ) :
    (fun h : ℝ ↦ u (x + c * h) - ∑ m ∈ Finset.range (N + 1),
      ((m.factorial : ℝ)⁻¹ * ((c - r) * h) ^ m) * iteratedDeriv m u (x + r * h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous_iteratedDeriv' (N + 1)).continuousOn (s := Icc (x - 1) (x + 1))
  simp only [Real.norm_eq_abs] at hB
  let R : ℝ := 1 + |r| + |c|
  have hR : 0 < R := by positivity
  refine Asymptotics.isBigO_iff.mpr
    ⟨max B 0 * |c - r| ^ (N + 1) / ((N + 1).factorial : ℝ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hR)] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hRh : R * |h| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hh.le hR.le; rwa [mul_inv_cancel₀ hR.ne'] at this
  have hr_mem := mem_Icc_of_mul_le_one x r h <|
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (abs_nonneg h)).trans hRh
  have hc_mem := mem_Icc_of_mul_le_one x c h <|
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg r]) (abs_nonneg h)).trans hRh
  have hbd := taylor_rem_bound_Icc (N := N) (B := max B 0) hu hr_mem hc_mem
    fun t ht ↦ (hB t ht).trans (le_max_left _ _)
  rw [show x + c * h - (x + r * h) = (c - r) * h by ring] at hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  refine hbd.trans_eq ?_; rw [abs_mul, mul_pow]; ring

/-- Shifted Taylor expansion of `stencilApply` about moving center `x + r * h`. -/
theorem stencilApply_shifted_taylor_isBigO {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r x : ℝ) {N : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ (N + 1) u) :
    (fun h : ℝ ↦ stencilApply nodes weights h u x -
      ∑ m ∈ Finset.range (N + 1),
        stencilMoment nodes weights r m * iteratedDeriv m u (x + r * h) * h ^ m)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  refine (isBigO_fun_sum (s := Finset.univ) fun p _ ↦
    (shifted_eval_taylor_isBigO hu x r (nodes p)).const_mul_left (weights p)).congr_left
    fun h ↦ (stencilApply_sub_shifted_taylor_eq nodes weights r x h N u).symm

/-- Order-`ord` midpoint differentiation stencil predicate at offset `r`. -/
def IsMidpointDiffStencil {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) : Prop :=
  ∀ m < ord + 1, stencilMoment nodes weights r m = if m = 1 then 1 else 0

theorem isMidpointDiffStencil_def {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) :
    IsMidpointDiffStencil nodes weights r ord ↔
      ∀ m < ord + 1, stencilMoment nodes weights r m = if m = 1 then 1 else 0 := Iff.rfl

@[simp, grind =] theorem isMidpointDiffStencil_iff {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) :
    IsMidpointDiffStencil nodes weights r ord ↔
      ∀ m < ord + 1, stencilMoment nodes weights r m = if m = 1 then 1 else 0 := Iff.rfl

/-- Order-`ord` midpoint interpolation stencil predicate at offset `r`. -/
def IsMidpointInterpStencil {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) : Prop :=
  ∀ m < ord, stencilMoment nodes weights r m = if m = 0 then 1 else 0

theorem isMidpointInterpStencil_def {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) :
    IsMidpointInterpStencil nodes weights r ord ↔
      ∀ m < ord, stencilMoment nodes weights r m = if m = 0 then 1 else 0 := Iff.rfl

@[simp, grind =] theorem isMidpointInterpStencil_iff {ι : Type*} [Fintype ι]
    (nodes weights : ι → ℝ) (r : ℝ) (ord : ℕ) :
    IsMidpointInterpStencil nodes weights r ord ↔
      ∀ m < ord, stencilMoment nodes weights r m = if m = 0 then 1 else 0 := Iff.rfl

/-- Outer conservative flux weights predicate of order `ord`. -/
def IsOuterFluxWeights {ι : Type*} [Fintype ι] (offsets weights : ι → ℝ) (ord : ℕ) : Prop :=
  ∀ m < ord + 1, (m.factorial : ℝ)⁻¹ * ∑ k : ι, weights k * (offsets k ^ m - (-offsets k) ^ m) =
    if m = 1 then 1 else 0

theorem isOuterFluxWeights_def {ι : Type*} [Fintype ι] (offsets weights : ι → ℝ) (ord : ℕ) :
    IsOuterFluxWeights offsets weights ord ↔
      ∀ m < ord + 1, (m.factorial : ℝ)⁻¹ *
        ∑ k : ι, weights k * (offsets k ^ m - (-offsets k) ^ m) =
        if m = 1 then 1 else 0 := Iff.rfl

@[simp, grind =] theorem isOuterFluxWeights_iff {ι : Type*} [Fintype ι]
    (offsets weights : ι → ℝ) (ord : ℕ) :
    IsOuterFluxWeights offsets weights ord ↔
      ∀ m < ord + 1, (m.factorial : ℝ)⁻¹ *
        ∑ k : ι, weights k * (offsets k ^ m - (-offsets k) ^ m) =
        if m = 1 then 1 else 0 := Iff.rfl

private lemma isMidpointInterpStencil_neg {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ}
    (h : IsMidpointInterpStencil nodes weights r ord) :
    IsMidpointInterpStencil (fun p ↦ -nodes p) weights (-r) ord := fun m hm ↦ by
  rw [stencilMoment_neg_nodes, h m hm]; split_ifs with hm0 <;> simp [hm0]

private lemma isMidpointDiffStencil_neg {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ}
    (h : IsMidpointDiffStencil nodes weights r ord) :
    IsMidpointDiffStencil (fun p ↦ -nodes p) (fun p ↦ -weights p) (-r) ord := fun m hm ↦ by
  have hsym := stencilMoment_neg_nodes nodes weights r m; rw [h m hm] at hsym
  have hneg : stencilMoment (fun p ↦ -nodes p) (fun p ↦ -weights p) (-r) m =
      -stencilMoment (fun p ↦ -nodes p) weights (-r) m := by
    simp [stencilMoment_def, neg_mul, Finset.sum_neg_distrib]
  rw [hneg, hsym]; split_ifs with hm1
  · subst hm1; norm_num
  · simp

private lemma stencilApply_single_moment_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {k M : ℕ} (hk : k < M + 1)
    (hm : ∀ m < M + 1, stencilMoment nodes weights r m = if m = k then 1 else 0)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (M + 1) u) (x : ℝ) :
    (fun h : ℝ ↦ stencilApply nodes weights h u x - iteratedDeriv k u (x + r * h) * h ^ k)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (M + 1)) := by
  refine (stencilApply_shifted_taylor_isBigO nodes weights r x (N := M) hu).congr_left fun h ↦ ?_
  rw [Finset.sum_eq_single k
    (fun m hmr hne ↦ by simp [hm m (Finset.mem_range.mp hmr), hne])
    (fun hkmem ↦ by exfalso; exact hkmem (Finset.mem_range.mpr hk))]
  simp [hm k hk]

private lemma stencilApply_leading_moment_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {k M : ℕ} (hk : k < M + 1)
    (hm : ∀ m < M + 1, stencilMoment nodes weights r m = if m = k then 1 else 0)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (M + 2) u) (x : ℝ) :
    (fun h : ℝ ↦ stencilApply nodes weights h u x - iteratedDeriv k u (x + r * h) * h ^ k -
      stencilMoment nodes weights r (M + 1) * iteratedDeriv (M + 1) u x * h ^ (M + 1))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (M + 2)) := by
  have h1 := stencilApply_shifted_taylor_isBigO nodes weights r x (N := M + 1) hu
  have hsum : ∀ h : ℝ, ∑ m ∈ Finset.range (M + 2),
      stencilMoment nodes weights r m * iteratedDeriv m u (x + r * h) * h ^ m =
      iteratedDeriv k u (x + r * h) * h ^ k +
        stencilMoment nodes weights r (M + 1) * iteratedDeriv (M + 1) u (x + r * h) *
          h ^ (M + 1) := fun h ↦ by
    rw [Finset.sum_range_succ, Finset.sum_eq_single k
      (fun m hmr hne ↦ by simp [hm m (Finset.mem_range.mp hmr), hne])
      (fun hkmem ↦ by exfalso; exact hkmem (Finset.mem_range.mpr hk))]
    simp [hm k hk]
  have hu' : ContDiff ℝ (((M + 1 : ℕ) + 1 : ℕ) : ℕ∞ω) u := by convert hu using 1; norm_cast
  have hshift := isBigO_pow_shift_mul (a := stencilMoment nodes weights r (M + 1)) (r := r)
    (ord := M + 1) ((hu'.differentiable_iteratedDeriv' (M + 1)) x)
  exact ((h1.congr_left fun h ↦ by rw [hsum h]).add hshift).congr_left fun h ↦ by ring

/-- Exact leading `m = ord + 1` remainder expansion for `IsMidpointDiffStencil`. -/
theorem midpointDiff_leading_taylor_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ} (hord : 1 ≤ ord)
    (hs : IsMidpointDiffStencil nodes weights r ord)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (ord + 2) u) (x : ℝ) :
    (fun h : ℝ ↦ h⁻¹ * stencilApply nodes weights h u x - deriv u (x + r * h) -
      stencilMoment nodes weights r (ord + 1) * iteratedDeriv (ord + 1) u x * h ^ ord)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
  have hlead := stencilApply_leading_moment_isBigO (k := 1) (M := ord) (by omega) hs hu x
  refine (isBigO_div_cx_h_of_pow_succ (cx := 1) self_mem_nhdsWithin
    (hlead.mono nhdsWithin_le_nhds)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [one_mul, iteratedDeriv_one, pow_one, pow_succ' h ord]; field_simp [hh]

/-- Order-`ord` consistency of a midpoint differentiation stencil for `ContDiff ℝ (ord + 1) u`. -/
theorem midpointDiff_taylor_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ} (hord : 1 ≤ ord)
    (hs : IsMidpointDiffStencil nodes weights r ord)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (ord + 1) u) (x : ℝ) :
    (fun h : ℝ ↦ h⁻¹ * stencilApply nodes weights h u x - deriv u (x + r * h))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  have h1 := stencilApply_single_moment_isBigO (k := 1) (M := ord) (by omega) hs hu x
  refine (isBigO_div_cx_h_of_pow_succ (cx := 1) self_mem_nhdsWithin
    (h1.mono nhdsWithin_le_nhds)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [one_mul, iteratedDeriv_one, pow_one]; field_simp [hh]

/-- Exact leading `m = ord` remainder expansion for `IsMidpointInterpStencil`. -/
theorem midpointInterp_leading_taylor_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ} (hord : 1 ≤ ord)
    (hs : IsMidpointInterpStencil nodes weights r ord)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (ord + 1) u) (x : ℝ) :
    (fun h : ℝ ↦ stencilApply nodes weights h u x - u (x + r * h) -
      stencilMoment nodes weights r ord * iteratedDeriv ord u x * h ^ ord)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ord ≠ 0)
  simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
    stencilApply_leading_moment_isBigO (k := 0) (M := k) (Nat.succ_pos k) hs hu x

/-- Order-`ord` consistency of a midpoint interpolation stencil for `ContDiff ℝ ord u`. -/
theorem midpointInterp_taylor_isBigO {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} {ord : ℕ}
    (hs : IsMidpointInterpStencil nodes weights r ord)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ord u) (x : ℝ) :
    (fun h : ℝ ↦ stencilApply nodes weights h u x - u (x + r * h))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ ord) := by
  rcases ord with _ | k
  · have hu_c : Continuous u := contDiff_zero.mp hu
    have hc : Continuous fun h : ℝ ↦ stencilApply nodes weights h u x - u (x + r * h) :=
      (continuous_finsetSum _ fun p _ ↦ continuous_const.mul
        (hu_c.comp (continuous_const.add (continuous_const.mul continuous_id)))).sub
        (hu_c.comp (continuous_const.add (continuous_const.mul continuous_id)))
    simpa only [pow_zero] using (hc.continuousAt (x := (0 : ℝ))).norm.isBoundedUnder_le.isBigO_one ℝ
  · simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
      stencilApply_single_moment_isBigO (k := 0) (M := k) (Nat.succ_pos k) hs hu x

end Stencils1D

/-! ### 2. Conservative Flux Difference and Variable-Coefficient Reflection Cancellation -/

section OuterFluxAndVarCoeff

/-- Symmetric outer conservative flux difference. -/
noncomputable def outerFluxApply {ι : Type*} [Fintype ι]
    (offsets weights : ι → ℝ) (h : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∑ k : ι, weights k * (F (x + offsets k * h) - F (x - offsets k * h))

theorem outerFluxApply_def {ι : Type*} [Fintype ι]
    (offsets weights : ι → ℝ) (h : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    outerFluxApply offsets weights h F x =
      h⁻¹ * ∑ k : ι, weights k * (F (x + offsets k * h) - F (x - offsets k * h)) := rfl

section OuterFluxOps
variable {ι : Type*} [Fintype ι] (offsets weights : ι → ℝ) (h : ℝ)

@[simp, grind =] theorem outerFluxApply_zero (x : ℝ) :
    outerFluxApply offsets weights h 0 x = 0 := by simp [outerFluxApply_def]
@[simp, grind =] theorem outerFluxApply_add (F G : ℝ → ℝ) (x : ℝ) :
    outerFluxApply offsets weights h (F + G) x =
      outerFluxApply offsets weights h F x + outerFluxApply offsets weights h G x := by
  simp only [outerFluxApply_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem outerFluxApply_neg (F : ℝ → ℝ) (x : ℝ) :
    outerFluxApply offsets weights h (-F) x = -outerFluxApply offsets weights h F x := by
  simp only [outerFluxApply_def, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem outerFluxApply_sub (F G : ℝ → ℝ) (x : ℝ) :
    outerFluxApply offsets weights h (F - G) x =
      outerFluxApply offsets weights h F x - outerFluxApply offsets weights h G x := by
  simp only [outerFluxApply_def, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem outerFluxApply_smul (c : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    outerFluxApply offsets weights h (c • F) x = c * outerFluxApply offsets weights h F x := by
  simp only [outerFluxApply_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
@[simp, grind =] theorem outerFluxApply_const (c x : ℝ) :
    outerFluxApply offsets weights h (Function.const ℝ c) x = 0 := by simp [outerFluxApply_def]

end OuterFluxOps

/-- Order-`ord` consistency of `outerFluxApply` for `1 ≤ ord` and `ContDiff ℝ (ord + 1) F`. -/
theorem outerFluxApply_taylor_isBigO {ι : Type*} [Fintype ι]
    {offsets weights : ι → ℝ} {ord : ℕ} (hord : 1 ≤ ord)
    (hw : IsOuterFluxWeights offsets weights ord)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (ord + 1) F) (x : ℝ) :
    (fun h : ℝ ↦ outerFluxApply offsets weights h F x - deriv F x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  have hp := stencilApply_shifted_taylor_isBigO offsets weights 0 x (N := ord) hF
  have hm := stencilApply_shifted_taylor_isBigO (fun k ↦ -offsets k) weights 0 x (N := ord) hF
  have hsum : ∀ h : ℝ,
      (∑ m ∈ Finset.range (ord + 1),
        stencilMoment offsets weights 0 m * iteratedDeriv m F (x + 0 * h) * h ^ m) -
      (∑ m ∈ Finset.range (ord + 1),
        stencilMoment (fun k ↦ -offsets k) weights 0 m * iteratedDeriv m F (x + 0 * h) * h ^ m) =
      deriv F x * h := fun h ↦ by
    simp only [zero_mul, add_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 1
      (fun m hm' hne ↦ by
        have hd := hw m (Finset.mem_range.mp hm'); split_ifs at hd with h1
        · exact (hne h1).elim
        · have hs : stencilMoment offsets weights 0 m -
              stencilMoment (fun k ↦ -offsets k) weights 0 m = 0 := by
            simpa only [stencilMoment_def, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib] using hd
          have hz : (stencilMoment offsets weights 0 m -
              stencilMoment (fun k ↦ -offsets k) weights 0 m) * iteratedDeriv m F x *
                h ^ m = 0 := by rw [hs, zero_mul, zero_mul]
          linarith)
      (fun h1mem ↦ by exfalso; exact h1mem (Finset.mem_range.mpr (by omega)))]
    have h1 := hw 1 (by omega); norm_num at h1
    have hd1 : stencilMoment offsets weights 0 1 -
        stencilMoment (fun k ↦ -offsets k) weights 0 1 = 1 := by
      simp only [stencilMoment_def, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib]
      norm_num; exact h1
    rw [pow_one, show stencilMoment offsets weights 0 1 * iteratedDeriv 1 F x * h -
      stencilMoment (fun k ↦ -offsets k) weights 0 1 * iteratedDeriv 1 F x * h =
      (stencilMoment offsets weights 0 1 - stencilMoment (fun k ↦ -offsets k) weights 0 1) *
        iteratedDeriv 1 F x * h by ring, hd1, one_mul, iteratedDeriv_one]
  have hdiff_O : (fun h : ℝ ↦ (∑ k : ι, weights k * (F (x + offsets k * h) -
      F (x - offsets k * h))) - deriv F x * h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
    refine (hp.sub hm).congr_left fun h ↦ ?_
    rw [← hsum h]
    simp only [stencilApply_def, smul_eq_mul, neg_mul, ← sub_eq_add_neg,
      mul_sub, Finset.sum_sub_distrib]
    ring
  refine (isBigO_div_cx_h_of_pow_succ (cx := 1) self_mem_nhdsWithin
    (hdiff_O.mono nhdsWithin_le_nhds)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [one_mul, outerFluxApply_def]; field_simp [hh]

section VarCoeffDef
variable {ιOuter ιM ιD : Type*} [Fintype ιOuter] [Fintype ιM] [Fintype ιD]
  (outWeights : ιOuter → ℝ) (mNodes : ιOuter → ιM → ℝ) (mWeights : ιOuter → ιM → ℝ)
  (dNodes : ιOuter → ιD → ℝ) (dWeights : ιOuter → ιD → ℝ) (h : ℝ)

/-- Conservative variable-coefficient midpoint-flux operator approximating `(μ * φ')'(x)`. -/
noncomputable def varCoeffMidpointFluxOp (μ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∑ k : ιOuter, outWeights k *
    (stencilApply (mNodes k) (mWeights k) h μ x *
        (h⁻¹ * stencilApply (dNodes k) (dWeights k) h φ x) -
      stencilApply (fun p ↦ -mNodes k p) (mWeights k) h μ x *
        (-h⁻¹ * stencilApply (fun p ↦ -dNodes k p) (dWeights k) h φ x))

theorem varCoeffMidpointFluxOp_def (μ φ : ℝ → ℝ) (x : ℝ) :
    varCoeffMidpointFluxOp outWeights mNodes mWeights dNodes dWeights h μ φ x =
      h⁻¹ * ∑ k : ιOuter, outWeights k *
        (stencilApply (mNodes k) (mWeights k) h μ x *
            (h⁻¹ * stencilApply (dNodes k) (dWeights k) h φ x) -
          stencilApply (fun p ↦ -mNodes k p) (mWeights k) h μ x *
            (-h⁻¹ * stencilApply (fun p ↦ -dNodes k p) (dWeights k) h φ x)) := rfl

@[simp, grind =] theorem varCoeffMidpointFluxOp_zero_coeff (φ : ℝ → ℝ) (x : ℝ) :
    varCoeffMidpointFluxOp outWeights mNodes mWeights dNodes dWeights h 0 φ x = 0 := by
  simp [varCoeffMidpointFluxOp_def]

@[simp, grind =] theorem varCoeffMidpointFluxOp_zero_fun (μ : ℝ → ℝ) (x : ℝ) :
    varCoeffMidpointFluxOp outWeights mNodes mWeights dNodes dWeights h μ 0 x = 0 := by
  simp [varCoeffMidpointFluxOp_def]

end VarCoeffDef

private lemma reflected_flux_prod_err {M D μ g : ℝ → ℝ} {x r c_M c_D : ℝ} {ord : ℕ}
    (hord : 2 ≤ ord) (hμ : DifferentiableAt ℝ μ x) (hg : DifferentiableAt ℝ g x)
    (hM : (fun h ↦ M h - μ (x + r * h) - c_M * h ^ ord) =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)))
    (hD : (fun h ↦ D h - g (x + r * h) - c_D * h ^ ord) =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1))) :
    (fun h ↦ M h * D h - μ (x + r * h) * g (x + r * h) - (c_M * g x + μ x * c_D) * h ^ ord)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)) := by
  let ΔM : ℝ → ℝ := fun h ↦ M h - μ (x + r * h) - c_M * h ^ ord
  let ΔD : ℝ → ℝ := fun h ↦ D h - g (x + r * h) - c_D * h ^ ord
  have hline_bd : ∀ {f : ℝ → ℝ}, ContinuousAt f x →
      (fun h : ℝ ↦ f (x + r * h)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := fun {f} hf ↦ by
    have hc : Continuous fun h : ℝ ↦ x + r * h :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hfx : ContinuousAt (fun h : ℝ ↦ f (x + r * h)) 0 :=
      ContinuousAt.comp (g := f) (f := fun h : ℝ ↦ x + r * h)
        (by simpa using hf) (hc.continuousAt (x := (0 : ℝ)))
    exact (hfx.norm.isBoundedUnder_le.isBigO_one ℝ).mono nhdsWithin_le_nhds
  have hpow1 : (fun h : ℝ ↦ h ^ ord) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_zero] using (isBigO_pow_pow_nhds_zero (Nat.zero_le ord)).mono nhdsWithin_le_nhds
  have ht1 : (fun h : ℝ ↦ c_M * (g (x + r * h) - g x) * h ^ ord) =O[𝓝[≠] 0] (· ^ (ord + 1)) :=
    (isBigO_pow_shift_mul (a := c_M) (r := r) (ord := ord) hg).mono nhdsWithin_le_nhds
  have ht2 : (fun h : ℝ ↦ (μ (x + r * h) - μ x) * c_D * h ^ ord) =O[𝓝[≠] 0] (· ^ (ord + 1)) :=
    ((isBigO_pow_shift_mul (a := c_D) (r := r) (ord := ord) hμ).mono nhdsWithin_le_nhds).congr_left
      fun _ ↦ by ring
  have ht3 : (fun h : ℝ ↦ c_M * c_D * h ^ (2 * ord)) =O[𝓝[≠] 0] (· ^ (ord + 1)) :=
    ((isBigO_pow_pow_nhds_zero (by omega : ord + 1 ≤ 2 * ord)).mono
      nhdsWithin_le_nhds).const_mul_left _
  have ht4 : (fun h : ℝ ↦ (μ (x + r * h) + c_M * h ^ ord) * ΔD h) =O[𝓝[≠] 0] (· ^ (ord + 1)) := by
    simpa only [one_mul] using ((hline_bd hμ.continuousAt).add (hpow1.const_mul_left c_M)).mul hD
  have ht5 : (fun h : ℝ ↦ ΔM h * (g (x + r * h) + c_D * h ^ ord + ΔD h))
      =O[𝓝[≠] 0] (· ^ (ord + 1)) := by
    have hΔD_bd : ΔD =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := hD.trans
      (((isBigO_pow_pow_nhds_zero (Nat.zero_le (ord + 1))).mono nhdsWithin_le_nhds).congr_right
        fun _ ↦ pow_zero _)
    simpa only [mul_one] using
      hM.mul (((hline_bd hg.continuousAt).add (hpow1.const_mul_left c_D)).add hΔD_bd)
  refine (((ht1.add ht2).add ht3).add (ht4.add ht5)).congr_left fun h ↦ ?_
  dsimp only [ΔM, ΔD]; ring

private lemma varCoeff_outer_cancel_isBigO {ιOuter : Type*} [Fintype ιOuter]
    {offsets outWeights : ιOuter → ℝ} {ord : ℕ} (hord : 2 ≤ ord)
    (hout : IsOuterFluxWeights offsets outWeights ord) {c : ℝ} (hc : c ≠ 0)
    (M_pos M_neg Q_pos Q_neg : ιOuter → ℝ → ℝ) (c_M c_Q : ιOuter → ℝ)
    {μ g : ℝ → ℝ} (hμ : ContDiff ℝ (ord + 1) μ) (hg : ContDiff ℝ (ord + 1) g) (x : ℝ)
    (hMp : ∀ k, (fun h ↦ M_pos k h - μ (x + offsets k * (c * h)) - c_M k * h ^ ord)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)))
    (hMn : ∀ k, (fun h ↦ M_neg k h - μ (x - offsets k * (c * h)) - c_M k * h ^ ord)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)))
    (hQp : ∀ k, (fun h ↦ Q_pos k h - g (x + offsets k * (c * h)) - c_Q k * h ^ ord)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)))
    (hQn : ∀ k, (fun h ↦ Q_neg k h - g (x - offsets k * (c * h)) - c_Q k * h ^ ord)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1))) :
    (fun h : ℝ ↦ (c * h)⁻¹ * ∑ k : ιOuter, outWeights k *
        (M_pos k h * Q_pos k h - M_neg k h * Q_neg k h) - deriv (fun u ↦ μ u * g u) x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  have hμ_diff : DifferentiableAt ℝ μ x := (hμ.differentiable (by norm_cast)) x
  have hg_diff : DifferentiableAt ℝ g x := (hg.differentiable (by norm_cast)) x
  have hsum_O : (fun h : ℝ ↦ ∑ k : ιOuter, outWeights k *
      ((M_pos k h * Q_pos k h - M_neg k h * Q_neg k h) -
        (μ (x + offsets k * (c * h)) * g (x + offsets k * (c * h)) -
          μ (x - offsets k * (c * h)) * g (x - offsets k * (c * h)))))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
    refine isBigO_fun_sum fun k _ ↦ Asymptotics.IsBigO.const_mul_left ?_ (outWeights k)
    have hMp' : (fun h ↦ M_pos k h - μ (x + (offsets k * c) * h) - c_M k * h ^ ord)
        =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)) := by simpa only [mul_assoc] using hMp k
    have hQp' : (fun h ↦ Q_pos k h - g (x + (offsets k * c) * h) - c_Q k * h ^ ord)
        =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)) := by simpa only [mul_assoc] using hQp k
    have hMn' : (fun h ↦ M_neg k h - μ (x + -(offsets k * c) * h) - c_M k * h ^ ord)
        =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)) := by
      simpa only [mul_assoc, neg_mul, ← sub_eq_add_neg] using hMn k
    have hQn' : (fun h ↦ Q_neg k h - g (x + -(offsets k * c) * h) - c_Q k * h ^ ord)
        =O[𝓝[≠] 0] (fun h ↦ h ^ (ord + 1)) := by
      simpa only [mul_assoc, neg_mul, ← sub_eq_add_neg] using hQn k
    have hp := reflected_flux_prod_err hord hμ_diff hg_diff hMp' hQp'
    have hn := reflected_flux_prod_err hord hμ_diff hg_diff hMn' hQn'
    refine (hp.sub hn).congr_left fun _ ↦ ?_
    simp only [mul_assoc, neg_mul, ← sub_eq_add_neg]; ring
  have hflux_O : (fun h : ℝ ↦ (c * h)⁻¹ * ∑ k : ιOuter, outWeights k *
        (M_pos k h * Q_pos k h - M_neg k h * Q_neg k h) -
      outerFluxApply offsets outWeights (c * h) (fun u ↦ μ u * g u) x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
    refine (isBigO_div_cx_h_of_pow_succ (cx := c) self_mem_nhdsWithin hsum_O).congr_left
      fun h ↦ ?_
    rw [outerFluxApply_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have houter_O := ((outerFluxApply_taylor_isBigO (by omega) hout (hμ.mul hg) x).comp_tendsto
    (tendsto_const_mul_nhdsWithin_zero hc)).trans (isBigO_scale_pow c ord)
  exact (hflux_O.add houter_O).congr_left fun h ↦ by dsimp only [Function.comp_apply]; ring

private lemma scaled_midpointInterp_leading {ι : Type*} [Fintype ι]
    {nodes weights : ι → ℝ} {r : ℝ} (c : ℝ) {ord : ℕ} (hord : 1 ≤ ord)
    (hs : IsMidpointInterpStencil nodes weights r ord)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (ord + 1) u) (x : ℝ) :
    (fun h : ℝ ↦ stencilApply nodes weights (c * h) u x - u (x + r * (c * h)) -
      stencilMoment nodes weights r ord * c ^ ord * iteratedDeriv ord u x * h ^ ord)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) :=
  (((midpointInterp_leading_taylor_isBigO hord hs hu x).comp_tendsto
    (tendsto_const_mul_nhds_zero c)).trans (isBigO_scale_pow c (ord + 1))).congr_left fun h ↦ by
      dsimp only [Function.comp_apply]; rw [mul_pow]; ring

/-- Variable-coefficient reflection cancellation theorem in 1D. -/
theorem varCoeffMidpointFluxOp_taylor_isBigO {ιOuter ιM ιD : Type*}
    [Fintype ιOuter] [Fintype ιM] [Fintype ιD]
    {offsets outWeights : ιOuter → ℝ}
    {mNodes : ιOuter → ιM → ℝ} {mWeights : ιOuter → ιM → ℝ}
    {dNodes : ιOuter → ιD → ℝ} {dWeights : ιOuter → ιD → ℝ}
    {ord : ℕ} (heven : Even ord) (hord : 2 ≤ ord)
    (hout : IsOuterFluxWeights offsets outWeights ord)
    (hm : ∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) ord)
    (hd : ∀ k, IsMidpointDiffStencil (dNodes k) (dWeights k) (offsets k) ord)
    {μ φ : ℝ → ℝ} (hμ : ContDiff ℝ (ord + 2) μ) (hφ : ContDiff ℝ (ord + 2) φ) (x : ℝ) :
    (fun h : ℝ ↦ varCoeffMidpointFluxOp outWeights mNodes mWeights dNodes dWeights h μ φ x -
        deriv (fun y ↦ μ y * deriv φ y) x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  have hord1 : 1 ≤ ord := by omega
  have hμ1 : ContDiff ℝ (ord + 1) μ := hμ.of_le (by norm_cast; omega)
  have hφ_deriv : ContDiff ℝ (ord + 1) (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (by convert hφ using 1; norm_cast)).2.2
  have hpow_even : (-1 : ℝ) ^ ord = 1 := heven.neg_one_pow
  have hpow_odd : (-1 : ℝ) ^ (ord + 1) = -1 := by rw [pow_succ, hpow_even, one_mul]
  refine (varCoeff_outer_cancel_isBigO hord hout one_ne_zero
    (fun k h ↦ stencilApply (mNodes k) (mWeights k) h μ x)
    (fun k h ↦ stencilApply (fun p ↦ -mNodes k p) (mWeights k) h μ x)
    (fun k h ↦ h⁻¹ * stencilApply (dNodes k) (dWeights k) h φ x)
    (fun k h ↦ -h⁻¹ * stencilApply (fun p ↦ -dNodes k p) (dWeights k) h φ x)
    (fun k ↦ stencilMoment (mNodes k) (mWeights k) (offsets k) ord * iteratedDeriv ord μ x)
    (fun k ↦ stencilMoment (dNodes k) (dWeights k) (offsets k) (ord + 1) *
      iteratedDeriv (ord + 1) φ x) hμ1 hφ_deriv x ?_ ?_ ?_ ?_).congr_left fun h ↦ ?_
  · intro k
    refine (scaled_midpointInterp_leading 1 hord1 (hm k) hμ1 x).congr_left fun h ↦ ?_
    rw [one_pow, mul_one, one_mul]
  · intro k
    refine (scaled_midpointInterp_leading (r := -offsets k) 1 hord1
      (isMidpointInterpStencil_neg (hm k)) hμ1 x).congr_left fun h ↦ ?_
    rw [stencilMoment_neg_nodes, hpow_even, one_mul, one_pow, mul_one, one_mul,
      show x + -offsets k * h = x - offsets k * h by ring]
  · intro k
    exact (midpointDiff_leading_taylor_isBigO hord1 (hd k) hφ x).congr_left fun h ↦ by
      rw [one_mul]
  · intro k
    refine (midpointDiff_leading_taylor_isBigO hord1 (isMidpointDiffStencil_neg (hd k)) hφ
      x).congr_left fun h ↦ ?_
    have hst : stencilApply (fun p ↦ -dNodes k p) (fun p ↦ -dWeights k p) h φ x =
        -stencilApply (fun p ↦ -dNodes k p) (dWeights k) h φ x := by
      simp [stencilApply_def, Finset.sum_neg_distrib]
    have hmom : stencilMoment (fun p ↦ -dNodes k p) (fun p ↦ -dWeights k p)
        (-offsets k) (ord + 1) = stencilMoment (dNodes k) (dWeights k) (offsets k) (ord + 1) := by
      have h1 := stencilMoment_neg_nodes (dNodes k) (dWeights k) (offsets k) (ord + 1)
      rw [hpow_odd, neg_one_mul] at h1
      simp only [stencilMoment_def, neg_mul, Finset.sum_neg_distrib] at h1 ⊢; linarith
    rw [hst, hmom, one_mul, show x + -offsets k * h = x - offsets k * h by ring]; ring
  · rw [varCoeffMidpointFluxOp_def, one_mul]

end OuterFluxAndVarCoeff

/-! ### 3. 2D Cartesian Stencils and Mixed Variable-Coefficient Consistency -/

section Mixed2D

section Mixed2DDefs
variable {ιOuter ιM ιD ιY ιF : Type*}
  [Fintype ιOuter] [Fintype ιM] [Fintype ιD] [Fintype ιY] [Fintype ιF]
  (outWeights : ιOuter → ℝ) (mNodes : ιOuter → ιM → ℝ) (mWeights : ιOuter → ιM → ℝ)
  (dNodes : ιOuter → ιD → ℝ) (dWeights : ιOuter → ιD → ℝ)
  (yNodes yWeights : ιY → ℝ) (fNodes fWeights : ιOuter → ιF → ℝ) (cx cy h : ℝ)

/-- Variable-coefficient 2D mixed midpoint-flux operator approximating `∂_x (μ ∂_y φ)(x, y)` with
per-face `x`-filters `(fNodes k, fWeights k)` acting on `(cx * h)⁻¹ * φ`. -/
noncomputable def varCoeffMixedMidpointOp (μ φ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  let dyPhi : ℝ → ℝ := fun u ↦
    (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y
  let filtPos : ιOuter → ℝ := fun k ↦
    (cx * h)⁻¹ * stencilApply (fNodes k) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x
  let filtNeg : ιOuter → ℝ := fun k ↦
    (cx * h)⁻¹ * stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x
  (cx * h)⁻¹ * ∑ k : ιOuter, outWeights k *
    (stencilApply (mNodes k) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
        (stencilApply (dNodes k) (dWeights k) (cx * h) dyPhi x + filtPos k) -
      stencilApply (fun p ↦ -mNodes k p) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
        (stencilApply (fun p ↦ -dNodes k p) (dWeights k) (cx * h) dyPhi x - filtNeg k))

theorem varCoeffMixedMidpointOp_def (μ φ : ℝ × ℝ → ℝ) (x y : ℝ) :
    varCoeffMixedMidpointOp outWeights mNodes mWeights dNodes dWeights
        yNodes yWeights fNodes fWeights cx cy h μ φ x y =
      let dyPhi : ℝ → ℝ := fun u ↦
        (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y
      let filtPos : ιOuter → ℝ := fun k ↦
        (cx * h)⁻¹ * stencilApply (fNodes k) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x
      let filtNeg : ιOuter → ℝ := fun k ↦
        (cx * h)⁻¹ *
          stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x
      (cx * h)⁻¹ * ∑ k : ιOuter, outWeights k *
        (stencilApply (mNodes k) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
            (stencilApply (dNodes k) (dWeights k) (cx * h) dyPhi x + filtPos k) -
          stencilApply (fun p ↦ -mNodes k p) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
            (stencilApply (fun p ↦ -dNodes k p) (dWeights k) (cx * h) dyPhi x - filtNeg k)) :=
  rfl

@[simp, grind =] theorem varCoeffMixedMidpointOp_zero_coeff (φ : ℝ × ℝ → ℝ) (x y : ℝ) :
    varCoeffMixedMidpointOp outWeights mNodes mWeights dNodes dWeights
        yNodes yWeights fNodes fWeights cx cy h 0 φ x y = 0 := by
  simp [varCoeffMixedMidpointOp_def, stencilApply_def]

@[simp, grind =] theorem varCoeffMixedMidpointOp_zero_fun (μ : ℝ × ℝ → ℝ) (x y : ℝ) :
    varCoeffMixedMidpointOp outWeights mNodes mWeights dNodes dWeights
        yNodes yWeights fNodes fWeights cx cy h μ 0 x y = 0 := by
  simp [varCoeffMixedMidpointOp_def, stencilApply_def]

end Mixed2DDefs

private lemma iteratedDeriv_prod_snd {φ : ℝ × ℝ → ℝ} {n m : ℕ}
    (hφ : ContDiff ℝ n φ) (hm : m ≤ n) (u y : ℝ) :
    iteratedDeriv m (fun v : ℝ ↦ φ (u, v)) y =
      iteratedFDeriv ℝ m φ (u, y) (fun _ : Fin m ↦ (0, 1)) := by
  induction m generalizing y with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun v : ℝ ↦ φ (u, v)) =
        fun v ↦ iteratedFDeriv ℝ m φ (u, v) (fun _ : Fin m ↦ (0, 1)) from
      funext fun v ↦ ih (Nat.le_of_succ_le hm) v]
    have hdiff := hφ.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : m < n)) (u, y)
    have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ
      (fun _ ↦ (0, 1))).hasFDerivAt.comp (u, y) hdiff.hasFDerivAt
    have hline : HasDerivAt (fun v : ℝ ↦ (u, v)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y u).prodMk (hasDerivAt_id y)
    have hd := (heval.comp_hasDerivAt y hline).deriv
    simp only [Function.comp_def, ContinuousMultilinearMap.apply_apply] at hd
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

private lemma contDiff_iteratedDeriv_prod_snd {φ : ℝ × ℝ → ℝ} {n m k : ℕ}
    (hφ : ContDiff ℝ n φ) (hmk : k + m ≤ n) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun v ↦ φ (p.1, v)) p.2) := by
  have hcon : (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun v ↦ φ (p.1, v)) p.2) =
      fun p ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ
        (fun _ ↦ (0, 1))) (iteratedFDeriv ℝ m φ p) :=
    funext fun p ↦ iteratedDeriv_prod_snd hφ (by omega) p.1 p.2
  rw [hcon]
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp
    (hφ.iteratedFDeriv_right (by exact_mod_cast hmk : (k : ℕ∞ω) + m ≤ n))

private lemma contDiff_slice_deriv_snd {φ : ℝ × ℝ → ℝ} {ord : ℕ}
    (hφ : ContDiff ℝ (ord + 2) φ) (y : ℝ) :
    ContDiff ℝ (ord + 1) (fun u ↦ deriv (fun v ↦ φ (u, v)) y) := by
  have hφ' : ContDiff ℝ ((ord + 2 : ℕ) : ℕ∞ω) φ := by convert hφ using 1; norm_cast
  have hfn : (fun u ↦ deriv (fun v ↦ φ (u, v)) y) =
      (fun p : ℝ × ℝ ↦ iteratedDeriv 1 (fun v ↦ φ (p.1, v)) p.2) ∘ fun u : ℝ ↦ (u, y) :=
    funext fun u ↦ by simp [iteratedDeriv_one]
  rw [hfn]
  exact (contDiff_iteratedDeriv_prod_snd hφ' (by omega : (ord + 1) + 1 ≤ ord + 2)).comp
    (contDiff_id.prodMk (contDiff_const (c := y)))

private lemma stencilApply_diff_const_isBigO {ιS : Type*} [Fintype ιS]
    (sNodes sWeights : ιS → ℝ) (cx x : ℝ) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g x) :
    (fun h : ℝ ↦ stencilApply sNodes sWeights (cx * h) g x - (∑ p : ιS, sWeights p) * g x)
      =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have hsum : (fun h : ℝ ↦ ∑ p : ιS, sWeights p * (g (x + sNodes p * (cx * h)) - g x))
      =O[𝓝 0] (fun h : ℝ ↦ h) := isBigO_fun_sum fun p _ ↦ by
    have h1 : (fun h : ℝ ↦ g (x + sNodes p * (cx * h)) - g x) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      (isBigO_diff_shift_nhds_zero (r := sNodes p * cx) hg).congr_left fun _ ↦ by rw [mul_assoc]
    exact h1.const_mul_left _
  refine hsum.congr_left fun h ↦ ?_
  simp only [stencilApply_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma uniform_dy_taylor_bound {ιY : Type*} [Fintype ιY]
    {yNodes yWeights : ιY → ℝ} {ord : ℕ} (hord : 1 ≤ ord)
    (hy : IsMidpointDiffStencil yNodes yWeights 0 ord)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (ord + 2) φ) {cy : ℝ} (hcy : 0 < cy) (x y : ℝ) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ u ∈ Icc (x - 1) (x + 1),
      |(cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y -
        deriv (fun v ↦ φ (u, v)) y - stencilMoment yNodes yWeights 0 (ord + 1) * cy ^ ord *
          iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y * h ^ ord| ≤ C * |h| ^ (ord + 1) := by
  have hφ' : ContDiff ℝ ((ord + 2 : ℕ) : ℕ∞ω) φ := by convert hφ using 1; norm_cast
  have hcont : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv (ord + 2) (fun v ↦ φ (p.1, v)) p.2) :=
    contDiff_zero.mp (contDiff_iteratedDeriv_prod_snd hφ' (by omega))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn (s := Icc (x - 1) (x + 1) ×ˢ Icc (y - 1) (y + 1))
  simp only [Real.norm_eq_abs] at hB
  let Y : ℝ := 1 + ∑ q : ιY, |yNodes q * cy|
  have hY : 0 < Y := by positivity
  let C₀ : ℝ := (∑ q : ιY, |yWeights q| * |yNodes q * cy| ^ (ord + 2)) * max B 0 /
    ((ord + 2).factorial : ℝ)
  refine ⟨C₀ / cy, div_nonneg (by positivity) hcy.le, Y⁻¹, inv_pos.mpr hY, fun h hh hlt u hu ↦ ?_⟩
  have hYh : Y * |h| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlt.le hY.le; rwa [mul_inv_cancel₀ hY.ne'] at this
  have hφu : ContDiff ℝ (ord + 2) (fun v : ℝ ↦ φ (u, v)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hmom : ∑ m ∈ Finset.range (ord + 2),
      stencilMoment yNodes yWeights 0 m * iteratedDeriv m (fun v ↦ φ (u, v)) y * (cy * h) ^ m =
      deriv (fun v ↦ φ (u, v)) y * (cy * h) + stencilMoment yNodes yWeights 0 (ord + 1) *
        iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y * (cy * h) ^ (ord + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_single 1
      (fun m hm hne ↦ by simp [hy m (Finset.mem_range.mp hm), hne])
      (fun h1mem ↦ by exfalso; exact h1mem (Finset.mem_range.mpr (by omega)))]
    simp [hy 1 (by omega), iteratedDeriv_one]
  have hpoly : ∀ q ∈ (Finset.univ : Finset ιY),
      |φ (u, y + yNodes q * (cy * h)) - ∑ m ∈ Finset.range (ord + 2),
        ((m.factorial : ℝ)⁻¹ * ((yNodes q - 0) * (cy * h)) ^ m) *
          iteratedDeriv m (fun v ↦ φ (u, v)) y| ≤
      max B 0 * |yNodes q * cy| ^ (ord + 2) * |h| ^ (ord + 2) / ((ord + 2).factorial : ℝ) := by
    intro q _
    have hqle : |yNodes q * cy| ≤ Y := by
      have := Finset.single_le_sum (f := fun r ↦ |yNodes r * cy|)
        (fun r _ ↦ abs_nonneg _) (Finset.mem_univ q); linarith
    have hq_mem : y + yNodes q * (cy * h) ∈ Icc (y - 1) (y + 1) := by
      rw [← mul_assoc]; exact mem_Icc_of_mul_le_one y (yNodes q * cy) h
        ((mul_le_mul_of_nonneg_right hqle (abs_nonneg h)).trans hYh)
    have hrem := taylor_rem_bound_Icc (N := ord + 1) (B := max B 0) hφu
      (⟨by linarith, by linarith⟩ : y ∈ Icc (y - 1) (y + 1)) hq_mem
      fun t ht ↦ (hB (u, t) ⟨hu, ht⟩).trans (le_max_left _ _)
    simp only [add_sub_cancel_left, sub_zero] at hrem ⊢
    refine hrem.trans_eq ?_; rw [← mul_assoc, abs_mul, mul_pow]; ring
  have hsum_bd : |stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y -
      deriv (fun v ↦ φ (u, v)) y * (cy * h) - stencilMoment yNodes yWeights 0 (ord + 1) *
        iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y * (cy * h) ^ (ord + 1)| ≤
      C₀ * |h| ^ (ord + 2) := by
    have hsub_eq := stencilApply_sub_shifted_taylor_eq yNodes yWeights 0 y (cy * h) (ord + 1)
      (fun v ↦ φ (u, v))
    simp only [zero_mul, add_zero] at hsub_eq
    rw [sub_sub, ← hmom, hsub_eq]
    refine (abs_sum_mul_le_of_bound Finset.univ yWeights _ hpoly).trans_eq ?_
    simp only [C₀, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hdiv : |(cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y -
      deriv (fun v ↦ φ (u, v)) y - stencilMoment yNodes yWeights 0 (ord + 1) * cy ^ ord *
        iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y * h ^ ord| =
      |cy * h|⁻¹ * |stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y -
        deriv (fun v ↦ φ (u, v)) y * (cy * h) - stencilMoment yNodes yWeights 0 (ord + 1) *
          iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y * (cy * h) ^ (ord + 1)| := by
    rw [← abs_inv, ← abs_mul]; congr 1
    rw [pow_succ' (cy * h) ord, mul_pow]; field_simp [mul_ne_zero hcy.ne' hh]
  rw [hdiv, abs_mul, abs_of_pos hcy]
  calc (cy * |h|)⁻¹ * |_ - _ - _| ≤ (cy * |h|)⁻¹ * (C₀ * |h| ^ (ord + 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (mul_pos hcy (abs_pos.mpr hh)).le)
    _ = (C₀ / cy) * |h| ^ (ord + 1) := by
        rw [pow_succ' |h| (ord + 1)]; field_simp [hcy.ne', (abs_pos.mpr hh).ne']

private lemma stencilApply_uniform_rem_isBigO {ιS : Type*} [Fintype ιS]
    (sNodes sWeights : ιS → ℝ) (cx x : ℝ) {ord : ℕ} {R : ℝ → ℝ → ℝ}
    (hbd : ∃ C ≥ 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ u ∈ Icc (x - 1) (x + 1),
      |R h u| ≤ C * |h| ^ (ord + 1)) :
    (fun h : ℝ ↦ stencilApply sNodes sWeights (cx * h) (R h) x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
  obtain ⟨C, -, δ, hδ, hR⟩ := hbd
  let X : ℝ := 1 + ∑ p : ιS, |sNodes p * cx|
  have hX : 0 < X := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨(∑ p : ιS, |sWeights p|) * C, ?_⟩
  have hb : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < min δ X⁻¹ :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (inv_pos.mpr hX)))).mono fun h hh ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
  filter_upwards [self_mem_nhdsWithin, hb] with h (hh0 : h ≠ 0) hhlt
  have hXh : X * |h| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hhlt.trans_le (min_le_right _ _)).le hX.le
    rwa [mul_inv_cancel₀ hX.ne'] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, stencilApply_def]
  simp only [smul_eq_mul]
  refine (abs_sum_mul_le_of_bound Finset.univ sWeights _ fun p _ ↦ hR h hh0
    (hhlt.trans_le (min_le_left _ _)) _ ?_).trans_eq (by rw [← Finset.sum_mul, mul_assoc])
  have hple : |sNodes p * cx| ≤ X := by
    have := Finset.single_le_sum (f := fun q ↦ |sNodes q * cx|)
      (fun q _ ↦ abs_nonneg _) (Finset.mem_univ p)
    linarith
  rw [← mul_assoc]
  exact mem_Icc_of_mul_le_one x (sNodes p * cx) h
    ((mul_le_mul_of_nonneg_right hple (abs_nonneg h)).trans hXh)

private lemma stencilApply_dyPhi_decomp {ιS ιY : Type*} [Fintype ιS] [Fintype ιY]
    (sNodes sWeights : ιS → ℝ) (yNodes yWeights : ιY → ℝ) {ord : ℕ} (hord : 1 ≤ ord)
    (hy : IsMidpointDiffStencil yNodes yWeights 0 ord)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (ord + 2) φ) (cx : ℝ) {cy : ℝ} (hcy : 0 < cy) (x y : ℝ) :
    (fun h : ℝ ↦ stencilApply sNodes sWeights (cx * h)
        (fun u ↦ (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y) x -
      stencilApply sNodes sWeights (cx * h) (fun u ↦ deriv (fun v ↦ φ (u, v)) y) x -
      (∑ p : ιS, sWeights p) * stencilMoment yNodes yWeights 0 (ord + 1) * cy ^ ord *
        iteratedDeriv (ord + 1) (fun v ↦ φ (x, v)) y * h ^ ord)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
  let γy := stencilMoment yNodes yWeights 0 (ord + 1)
  let dyPhi : ℝ → ℝ → ℝ := fun h u ↦
    (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y
  let gy : ℝ → ℝ := fun u ↦ iteratedDeriv (ord + 1) (fun v ↦ φ (u, v)) y
  let Ry : ℝ → ℝ → ℝ := fun h u ↦
    dyPhi h u - deriv (fun v ↦ φ (u, v)) y - γy * cy ^ ord * gy u * h ^ ord
  have hRy_O := stencilApply_uniform_rem_isBigO sNodes sWeights cx x
    (uniform_dy_taylor_bound hord hy hφ hcy x y)
  have hφ' : ContDiff ℝ ((ord + 2 : ℕ) : ℕ∞ω) φ := by convert hφ using 1; norm_cast
  have hgy_cd : ContDiff ℝ 1 gy :=
    (contDiff_iteratedDeriv_prod_snd hφ' (by omega : 1 + (ord + 1) ≤ ord + 2)).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))
  have hgy_O : (fun h : ℝ ↦ γy * cy ^ ord *
      (stencilApply sNodes sWeights (cx * h) gy x - (∑ p : ιS, sWeights p) * gy x) * h ^ ord)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) :=
    (((stencilApply_diff_const_isBigO sNodes sWeights cx x
      ((hgy_cd.differentiable one_ne_zero) x)).const_mul_left (γy * cy ^ ord)).mul
      (Asymptotics.isBigO_refl (· ^ ord) (𝓝 0))).mono
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))) |>.congr'
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun h ↦ by dsimp only; rw [pow_succ'])
  refine (hRy_O.add hgy_O).congr_left fun h ↦ ?_
  have hsum_eq : stencilApply sNodes sWeights (cx * h) (dyPhi h) x -
      stencilApply sNodes sWeights (cx * h) (fun u ↦ deriv (fun v ↦ φ (u, v)) y) x =
      stencilApply sNodes sWeights (cx * h) (Ry h) x +
        γy * cy ^ ord * stencilApply sNodes sWeights (cx * h) gy x * h ^ ord := by
    simp only [Ry, dyPhi, stencilApply_def, smul_eq_mul, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum_eq]; ring

private lemma scaled_interp_dyPhi_isBigO {ιS ιY : Type*} [Fintype ιS] [Fintype ιY]
    (sNodes sWeights : ιS → ℝ) (yNodes yWeights : ιY → ℝ) (r cx : ℝ) {cy : ℝ} (hcy : 0 < cy)
    {ord : ℕ} (hord : 1 ≤ ord) (hs : IsMidpointInterpStencil sNodes sWeights r ord)
    (hy : IsMidpointDiffStencil yNodes yWeights 0 ord)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (ord + 2) φ) (x y : ℝ) :
    (fun h : ℝ ↦ stencilApply sNodes sWeights (cx * h)
        (fun u ↦ (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y) x -
      deriv (fun v ↦ φ (x + r * (cx * h), v)) y -
      (stencilMoment sNodes sWeights r ord * cx ^ ord *
          iteratedDeriv ord (fun u ↦ deriv (fun v ↦ φ (u, v)) y) x +
        stencilMoment yNodes yWeights 0 (ord + 1) * cy ^ ord *
          iteratedDeriv (ord + 1) (fun v ↦ φ (x, v)) y) * h ^ ord)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 1)) := by
  have hsum_s : ∑ p : ιS, sWeights p = 1 := by simpa [stencilMoment_zero] using hs 0 hord
  have hDx := scaled_midpointInterp_leading cx hord hs (contDiff_slice_deriv_snd hφ y) x
  have hDy := stencilApply_dyPhi_decomp sNodes sWeights yNodes yWeights hord hy hφ cx hcy x y
  refine (hDy.add hDx).congr_left fun h ↦ ?_; rw [hsum_s, one_mul]; ring

private lemma mixed_face_filter_isBigO {ιOuter ιM ιF : Type*}
    [Fintype ιOuter] [Fintype ιM] [Fintype ιF]
    {outWeights : ιOuter → ℝ} {mNodes : ιOuter → ιM → ℝ} {mWeights : ιOuter → ιM → ℝ}
    {fNodes : ιOuter → ιF → ℝ} {fWeights : ιOuter → ιF → ℝ}
    {ord : ℕ} (hf : ∀ k, ∀ m < ord + 2, stencilMoment (fNodes k) (fWeights k) 0 m = 0)
    (cx : ℝ) {μ φ : ℝ × ℝ → ℝ}
    (hμ : ContDiff ℝ (ord + 2) μ) (hφ : ContDiff ℝ (ord + 2) φ) (x y : ℝ) :
    (fun h : ℝ ↦ (cx * h)⁻¹ * ∑ k : ιOuter, outWeights k *
      (stencilApply (mNodes k) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
          ((cx * h)⁻¹ * stencilApply (fNodes k) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x) +
        stencilApply (fun p ↦ -mNodes k p) (mWeights k) (cx * h) (fun u ↦ μ (u, y)) x *
          ((cx * h)⁻¹ *
            stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) (fun u ↦ φ (u, y)) x)))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  let μx : ℝ → ℝ := fun u ↦ μ (u, y)
  let φx : ℝ → ℝ := fun u ↦ φ (u, y)
  have hμx_c : Continuous μx :=
    (contDiff_zero.mp (hμ.of_le (by exact_mod_cast Nat.zero_le _))).comp
      (continuous_id.prodMk continuous_const)
  have hφx_cd : ContDiff ℝ ((ord + 1 : ℕ) + 1) φx := by
    have h1 : ContDiff ℝ (ord + 2) φx := hφ.comp (contDiff_id.prodMk (contDiff_const (c := y)))
    exact h1.of_le (by norm_cast)
  have hμ_bd : ∀ k (n : ιM → ℝ),
      (fun h : ℝ ↦ stencilApply n (mWeights k) (cx * h) μx x) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    fun k n ↦ by
      have hc : Continuous fun h : ℝ ↦ stencilApply n (mWeights k) (cx * h) μx x :=
        continuous_finsetSum _ fun p _ ↦ continuous_const.mul
          (hμx_c.comp (continuous_const.add (continuous_const.mul (continuous_const.mul
            continuous_id))))
      exact (hc.continuousAt (x := (0 : ℝ))).norm.isBoundedUnder_le.isBigO_one ℝ
        |>.mono nhdsWithin_le_nhds
  have hst_zero : ∀ {nodes : ιF → ℝ} {weights : ιF → ℝ},
      (∀ m < ord + 2, stencilMoment nodes weights 0 m = 0) →
      (fun h : ℝ ↦ stencilApply nodes weights (cx * h) φx x) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ (ord + 2)) := fun {nodes weights} hmom ↦ by
    have hst := stencilApply_shifted_taylor_isBigO nodes weights 0 x (N := ord + 1) hφx_cd
    have hz : ∀ h : ℝ, ∑ m ∈ Finset.range (ord + 2),
        stencilMoment nodes weights 0 m * iteratedDeriv m φx (x + 0 * h) * h ^ m = 0 :=
      fun h ↦ Finset.sum_eq_zero fun m hm' ↦ by
        rw [hmom m (Finset.mem_range.mp hm'), zero_mul, zero_mul]
    exact ((hst.congr_left fun h ↦ by rw [hz h, sub_zero]).comp_tendsto
      (tendsto_const_mul_nhds_zero cx)).trans (isBigO_scale_pow cx (ord + 2))
  have hsum : (fun h : ℝ ↦ ∑ k : ιOuter, outWeights k *
      (stencilApply (mNodes k) (mWeights k) (cx * h) μx x *
          ((cx * h)⁻¹ * ((cx * h)⁻¹ * stencilApply (fNodes k) (fWeights k) (cx * h) φx x)) +
        stencilApply (fun p ↦ -mNodes k p) (mWeights k) (cx * h) μx x *
          ((cx * h)⁻¹ * ((cx * h)⁻¹ *
            stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) φx x))))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
    refine isBigO_fun_sum fun k _ ↦ Asymptotics.IsBigO.const_mul_left ?_ (outWeights k)
    have hp : (fun h : ℝ ↦ stencilApply (fNodes k) (fWeights k) (cx * h) φx x)
        =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 2)) := hst_zero (hf k)
    have hn : (fun h : ℝ ↦ stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) φx x)
        =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (ord + 2)) := hst_zero fun m hm' ↦ by
      rw [← neg_zero, stencilMoment_neg_nodes, neg_zero, hf k m hm', mul_zero]
    have hp2 : (fun h : ℝ ↦ (cx * h)⁻¹ * ((cx * h)⁻¹ *
        stencilApply (fNodes k) (fWeights k) (cx * h) φx x)) =O[𝓝[≠] 0] (fun h ↦ h ^ ord) :=
      isBigO_div_cx_h_of_pow_succ self_mem_nhdsWithin
        (isBigO_div_cx_h_of_pow_succ self_mem_nhdsWithin hp)
    have hn2 : (fun h : ℝ ↦ (cx * h)⁻¹ * ((cx * h)⁻¹ *
        stencilApply (fun p ↦ -fNodes k p) (fWeights k) (cx * h) φx x))
        =O[𝓝[≠] 0] (fun h ↦ h ^ ord) :=
      isBigO_div_cx_h_of_pow_succ self_mem_nhdsWithin
        (isBigO_div_cx_h_of_pow_succ self_mem_nhdsWithin hn)
    simpa only [one_mul] using ((hμ_bd k (mNodes k)).mul hp2).add
      ((hμ_bd k (fun p ↦ -mNodes k p)).mul hn2)
  refine hsum.congr_left fun h ↦ ?_
  dsimp only [μx, φx]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- 2D variable-coefficient mixed midpoint-flux consistency theorem:
for `cx, cy > 0`, even `ord ≥ 2`, and `μ, φ ∈ C^(ord+2)(ℝ × ℝ)`,
`varCoeffMixedMidpointOp ... h μ φ x y - ∂_x (μ ∂_y φ)(x, y) = O(h ^ ord)`. -/
theorem varCoeffMixedMidpointOp_taylor_isBigO {ιOuter ιM ιD ιY ιF : Type*}
    [Fintype ιOuter] [Fintype ιM] [Fintype ιD] [Fintype ιY] [Fintype ιF]
    {offsets outWeights : ιOuter → ℝ}
    {mNodes : ιOuter → ιM → ℝ} {mWeights : ιOuter → ιM → ℝ}
    {dNodes : ιOuter → ιD → ℝ} {dWeights : ιOuter → ιD → ℝ}
    {yNodes yWeights : ιY → ℝ} {fNodes fWeights : ιOuter → ιF → ℝ}
    {ord : ℕ} (heven : Even ord) (hord : 2 ≤ ord)
    (hout : IsOuterFluxWeights offsets outWeights ord)
    (hm : ∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) ord)
    (hd : ∀ k, IsMidpointInterpStencil (dNodes k) (dWeights k) (offsets k) ord)
    (hy : IsMidpointDiffStencil yNodes yWeights 0 ord)
    (hf : ∀ k, ∀ m < ord + 2, stencilMoment (fNodes k) (fWeights k) 0 m = 0)
    {cx cy : ℝ} (hcx : 0 < cx) (hcy : 0 < cy)
    {μ φ : ℝ × ℝ → ℝ} (hμ : ContDiff ℝ (ord + 2) μ) (hφ : ContDiff ℝ (ord + 2) φ) (x y : ℝ) :
    (fun h : ℝ ↦ varCoeffMixedMidpointOp outWeights mNodes mWeights dNodes dWeights
        yNodes yWeights fNodes fWeights cx cy h μ φ x y -
        deriv (fun u ↦ μ (u, y) * deriv (fun v ↦ φ (u, v)) y) x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  have hord1 : 1 ≤ ord := by omega
  let μx : ℝ → ℝ := fun u ↦ μ (u, y)
  let φyx : ℝ → ℝ := fun u ↦ deriv (fun v ↦ φ (u, v)) y
  have hμx_cd1 : ContDiff ℝ (ord + 1) μx :=
    (hμ.comp (contDiff_id.prodMk (contDiff_const (c := y)))).of_le (by norm_cast; omega)
  have hpow_even : (-1 : ℝ) ^ ord = 1 := heven.neg_one_pow
  let dyPhi : ℝ → ℝ → ℝ := fun h u ↦
    (cy * h)⁻¹ * stencilApply yNodes yWeights (cy * h) (fun v ↦ φ (u, v)) y
  have hflux_O := varCoeff_outer_cancel_isBigO hord hout hcx.ne'
    (fun k h ↦ stencilApply (mNodes k) (mWeights k) (cx * h) μx x)
    (fun k h ↦ stencilApply (fun p ↦ -mNodes k p) (mWeights k) (cx * h) μx x)
    (fun k h ↦ stencilApply (dNodes k) (dWeights k) (cx * h) (dyPhi h) x)
    (fun k h ↦ stencilApply (fun p ↦ -dNodes k p) (dWeights k) (cx * h) (dyPhi h) x)
    (fun k ↦ stencilMoment (mNodes k) (mWeights k) (offsets k) ord * cx ^ ord *
      iteratedDeriv ord μx x)
    (fun k ↦ stencilMoment (dNodes k) (dWeights k) (offsets k) ord * cx ^ ord *
      iteratedDeriv ord φyx x +
      stencilMoment yNodes yWeights 0 (ord + 1) * cy ^ ord *
        iteratedDeriv (ord + 1) (fun v ↦ φ (x, v)) y)
    hμx_cd1 (contDiff_slice_deriv_snd hφ y) x ?_ ?_ ?_ ?_
  · have hfilt_O := mixed_face_filter_isBigO (outWeights := outWeights) (mNodes := mNodes)
      (mWeights := mWeights) hf cx hμ hφ x y
    refine (hflux_O.add hfilt_O).congr_left fun h ↦ ?_
    rw [varCoeffMixedMidpointOp_def]
    dsimp only [μx, φyx, dyPhi]
    rw [sub_add_eq_add_sub]
    congr 1
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((cx * h)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  · intro k; exact scaled_midpointInterp_leading cx hord1 (hm k) hμx_cd1 x
  · intro k
    refine (scaled_midpointInterp_leading (r := -offsets k) cx hord1
      (isMidpointInterpStencil_neg (hm k)) hμx_cd1 x).congr_left fun h ↦ ?_
    rw [stencilMoment_neg_nodes, hpow_even, one_mul,
      show x + -offsets k * (cx * h) = x - offsets k * (cx * h) by ring]
  · intro k
    exact scaled_interp_dyPhi_isBigO (dNodes k) (dWeights k) yNodes yWeights (offsets k) cx hcy
      hord1 (hd k) hy hφ x y
  · intro k
    refine (scaled_interp_dyPhi_isBigO (fun p ↦ -dNodes k p) (dWeights k) yNodes yWeights
      (-offsets k) cx hcy hord1 (isMidpointInterpStencil_neg (hd k)) hy hφ x y).congr_left
      fun h ↦ ?_
    rw [stencilMoment_neg_nodes, hpow_even, one_mul,
      show x + -offsets k * (cx * h) = x - offsets k * (cx * h) by ring]

/-- Constant-coefficient specialization (`μ ≡ 1`) of `varCoeffMixedMidpointOp_taylor_isBigO`. -/
theorem varCoeffMixedMidpointOp_const_one_taylor_isBigO {ιOuter ιM ιD ιY ιF : Type*}
    [Fintype ιOuter] [Fintype ιM] [Fintype ιD] [Fintype ιY] [Fintype ιF]
    {offsets outWeights : ιOuter → ℝ}
    {mNodes : ιOuter → ιM → ℝ} {mWeights : ιOuter → ιM → ℝ}
    {dNodes : ιOuter → ιD → ℝ} {dWeights : ιOuter → ιD → ℝ}
    {yNodes yWeights : ιY → ℝ} {fNodes fWeights : ιOuter → ιF → ℝ}
    {ord : ℕ} (heven : Even ord) (hord : 2 ≤ ord)
    (hout : IsOuterFluxWeights offsets outWeights ord)
    (hm : ∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) ord)
    (hd : ∀ k, IsMidpointInterpStencil (dNodes k) (dWeights k) (offsets k) ord)
    (hy : IsMidpointDiffStencil yNodes yWeights 0 ord)
    (hf : ∀ k, ∀ m < ord + 2, stencilMoment (fNodes k) (fWeights k) 0 m = 0)
    {cx cy : ℝ} (hcx : 0 < cx) (hcy : 0 < cy)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (ord + 2) φ) (x y : ℝ) :
    (fun h : ℝ ↦ varCoeffMixedMidpointOp outWeights mNodes mWeights dNodes dWeights
        yNodes yWeights fNodes fWeights cx cy h (fun _ ↦ 1) φ x y -
        deriv (fun u ↦ deriv (fun v ↦ φ (u, v)) y) x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ ord) := by
  simpa only [one_mul] using varCoeffMixedMidpointOp_taylor_isBigO heven hord hout hm hd hy hf
    hcx hcy (contDiff_const : ContDiff ℝ (ord + 2) fun _ : ℝ × ℝ ↦ (1 : ℝ)) hφ x y

end Mixed2D

/-! ### 4. Discrete Periodic Conservation (`ZMod N`) -/

section PeriodicConservation

/-- Discrete periodic flux-difference divergence on `ZMod N`. -/
noncomputable def periodicMidpointFluxDiv {ι : Type*} [Fintype ι] {N : ℕ}
    (shifts : ι → ℤ) (outWeights : ι → ℝ) (F : ι → ZMod N → ℝ) (dx : ℝ) (j : ZMod N) : ℝ :=
  dx⁻¹ * ∑ k : ι, outWeights k * (F k (j + shifts k) - F k (j - shifts k))

theorem periodicMidpointFluxDiv_def {ι : Type*} [Fintype ι] {N : ℕ}
    (shifts : ι → ℤ) (outWeights : ι → ℝ) (F : ι → ZMod N → ℝ) (dx : ℝ) (j : ZMod N) :
    periodicMidpointFluxDiv shifts outWeights F dx j =
      dx⁻¹ * ∑ k : ι, outWeights k * (F k (j + shifts k) - F k (j - shifts k)) := rfl

section PeriodicOps
variable {ι : Type*} [Fintype ι] {N : ℕ}
  (shifts : ι → ℤ) (outWeights : ι → ℝ) (dx : ℝ) (j : ZMod N)

@[simp, grind =] theorem periodicMidpointFluxDiv_zero :
    periodicMidpointFluxDiv shifts outWeights 0 dx j = 0 := by simp [periodicMidpointFluxDiv_def]
@[simp, grind =] theorem periodicMidpointFluxDiv_add (F G : ι → ZMod N → ℝ) :
    periodicMidpointFluxDiv shifts outWeights (F + G) dx j =
      periodicMidpointFluxDiv shifts outWeights F dx j +
        periodicMidpointFluxDiv shifts outWeights G dx j := by
  simp only [periodicMidpointFluxDiv_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem periodicMidpointFluxDiv_neg (F : ι → ZMod N → ℝ) :
    periodicMidpointFluxDiv shifts outWeights (-F) dx j =
      -periodicMidpointFluxDiv shifts outWeights F dx j := by
  simp only [periodicMidpointFluxDiv_def, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem periodicMidpointFluxDiv_sub (F G : ι → ZMod N → ℝ) :
    periodicMidpointFluxDiv shifts outWeights (F - G) dx j =
      periodicMidpointFluxDiv shifts outWeights F dx j -
        periodicMidpointFluxDiv shifts outWeights G dx j := by
  simp only [periodicMidpointFluxDiv_def, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2; ext k; ring
@[simp, grind =] theorem periodicMidpointFluxDiv_smul (c : ℝ) (F : ι → ZMod N → ℝ) :
    periodicMidpointFluxDiv shifts outWeights (c • F) dx j =
      c * periodicMidpointFluxDiv shifts outWeights F dx j := by
  simp only [periodicMidpointFluxDiv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
@[simp] theorem periodicMidpointFluxDiv_const (c : ι → ℝ) :
    periodicMidpointFluxDiv shifts outWeights (fun k _ ↦ c k) dx j = 0 := by
  simp [periodicMidpointFluxDiv_def]

end PeriodicOps

/-- Discrete periodic conservation on `ZMod N`: summing `periodicMidpointFluxDiv` yields `0`. -/
theorem periodicMidpointFluxDiv_sum_eq_zero {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (shifts : ι → ℤ) (outWeights : ι → ℝ) (F : ι → ZMod N → ℝ) (dx : ℝ) :
    ∑ j : ZMod N, periodicMidpointFluxDiv shifts outWeights F dx j = 0 := by
  simp only [periodicMidpointFluxDiv_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  suffices h : ∑ k : ι, ∑ j : ZMod N, outWeights k * (F k (j + shifts k) - F k (j - shifts k)) =
      0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : ∑ j : ZMod N, F k (j + (shifts k : ZMod N)) = ∑ j : ZMod N, F k j :=
    Equiv.sum_comp (Equiv.addRight (shifts k : ZMod N)) (F k)
  have h2 : ∑ j : ZMod N, F k (j - (shifts k : ZMod N)) = ∑ j : ZMod N, F k j :=
    Equiv.sum_comp (Equiv.subRight (shifts k : ZMod N)) (F k)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, sub_self, mul_zero]

end PeriodicConservation

/-! ### 5. Fourier Symbols, Spectral Viscosity, and Von Neumann Stability -/

section FourierStability

/-- Apply a symmetric `(2m + 1)`-point stencil with weights `w : Fin (m + 1) → ℝ` and spacing `dx`.
-/
noncomputable def symmStencilApply {m : ℕ} (w : Fin (m + 1) → ℝ) (dx : ℝ)
    (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (w 0 : ℂ) * u x + ∑ j : Fin m, (w j.succ : ℂ) *
    (u (x + ((j.val + 1 : ℕ) : ℝ) * dx) + u (x - ((j.val + 1 : ℕ) : ℝ) * dx))

theorem symmStencilApply_def {m : ℕ} (w : Fin (m + 1) → ℝ) (dx : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    symmStencilApply w dx u x = (w 0 : ℂ) * u x + ∑ j : Fin m, (w j.succ : ℂ) *
      (u (x + ((j.val + 1 : ℕ) : ℝ) * dx) + u (x - ((j.val + 1 : ℕ) : ℝ) * dx)) := rfl

section SymmStencilOps
variable {m : ℕ} (w : Fin (m + 1) → ℝ) (dx : ℝ)

@[simp, grind =] theorem symmStencilApply_zero (x : ℝ) :
    symmStencilApply w dx 0 x = 0 := by simp [symmStencilApply_def]
@[simp, grind =] theorem symmStencilApply_add (u v : ℝ → ℂ) (x : ℝ) :
    symmStencilApply w dx (u + v) x = symmStencilApply w dx u x + symmStencilApply w dx v x := by
  simp only [symmStencilApply_def, Pi.add_apply]
  have h : ∀ j : Fin m, (w j.succ : ℂ) * ((u (x + ((j.val + 1 : ℕ) : ℝ) * dx) +
      v (x + ((j.val + 1 : ℕ) : ℝ) * dx)) + (u (x - ((j.val + 1 : ℕ) : ℝ) * dx) +
      v (x - ((j.val + 1 : ℕ) : ℝ) * dx))) =
      (w j.succ : ℂ) * (u (x + ((j.val + 1 : ℕ) : ℝ) * dx) +
        u (x - ((j.val + 1 : ℕ) : ℝ) * dx)) +
      (w j.succ : ℂ) * (v (x + ((j.val + 1 : ℕ) : ℝ) * dx) +
        v (x - ((j.val + 1 : ℕ) : ℝ) * dx)) := fun j ↦ by ring
  simp_rw [h, Finset.sum_add_distrib]; ring
@[simp, grind =] theorem symmStencilApply_neg (u : ℝ → ℂ) (x : ℝ) :
    symmStencilApply w dx (-u) x = -symmStencilApply w dx u x := by
  simp only [symmStencilApply_def, Pi.neg_apply]
  have h : ∀ j : Fin m, (w j.succ : ℂ) * (-u (x + ((j.val + 1 : ℕ) : ℝ) * dx) +
      -u (x - ((j.val + 1 : ℕ) : ℝ) * dx)) =
      -((w j.succ : ℂ) * (u (x + ((j.val + 1 : ℕ) : ℝ) * dx) +
        u (x - ((j.val + 1 : ℕ) : ℝ) * dx))) := fun j ↦ by ring
  simp_rw [h, Finset.sum_neg_distrib]; ring
@[simp, grind =] theorem symmStencilApply_sub (u v : ℝ → ℂ) (x : ℝ) :
    symmStencilApply w dx (u - v) x = symmStencilApply w dx u x - symmStencilApply w dx v x := by
  simp only [sub_eq_add_neg, symmStencilApply_add, symmStencilApply_neg]
@[simp, grind =] theorem symmStencilApply_smul (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    symmStencilApply w dx (c • u) x = c * symmStencilApply w dx u x := by
  simp only [symmStencilApply_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
@[simp, grind =] theorem symmStencilApply_const (c : ℂ) (x : ℝ) :
    symmStencilApply w dx (Function.const ℝ c) x =
      ((w 0 + ∑ j : Fin m, 2 * w j.succ : ℝ) : ℂ) * c := by
  simp only [symmStencilApply_def, Function.const_apply, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

end SymmStencilOps

/-- Modified Fourier symbol `k*(k)` of a symmetric `(2m + 1)`-point stencil `w`. -/
noncomputable def symmStencilSymbol {m : ℕ} (w : Fin (m + 1) → ℝ) (k : ℝ) : ℝ :=
  w 0 + ∑ j : Fin m, 2 * w j.succ * Real.cos (((j.val + 1 : ℕ) : ℝ) * k)

theorem symmStencilSymbol_def {m : ℕ} (w : Fin (m + 1) → ℝ) (k : ℝ) :
    symmStencilSymbol w k =
      w 0 + ∑ j : Fin m, 2 * w j.succ * Real.cos (((j.val + 1 : ℕ) : ℝ) * k) := rfl

@[simp, grind =] theorem symmStencilSymbol_zero_k {m : ℕ} (w : Fin (m + 1) → ℝ) :
    symmStencilSymbol w 0 = w 0 + ∑ j : Fin m, 2 * w j.succ := by simp [symmStencilSymbol_def]
@[simp, grind =] theorem symmStencilSymbol_neg_k {m : ℕ} (w : Fin (m + 1) → ℝ) (k : ℝ) :
    symmStencilSymbol w (-k) = symmStencilSymbol w k := by simp [symmStencilSymbol_def]

/-- Exact Fourier eigenmode identity at spacing `dx`. -/
theorem symmStencilApply_exp_dx {m : ℕ} (w : Fin (m + 1) → ℝ) (dx k x : ℝ) :
    symmStencilApply w dx (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      (symmStencilSymbol w (k * dx) : ℂ) * Complex.exp (Complex.I * k * x) := by
  rw [symmStencilApply_def, symmStencilSymbol_def]
  have hterm : ∀ j : Fin m, (w j.succ : ℂ) *
      (Complex.exp (Complex.I * k * ↑(x + ((j.val + 1 : ℕ) : ℝ) * dx)) +
        Complex.exp (Complex.I * k * ↑(x - ((j.val + 1 : ℕ) : ℝ) * dx))) =
      2 * (w j.succ : ℂ) * (Real.cos (((j.val + 1 : ℕ) : ℝ) * (k * dx)) : ℂ) *
        Complex.exp (Complex.I * k * x) := fun j ↦ by
    let θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * (k * dx)
    have hp : Complex.I * (k : ℂ) * ↑(x + ((j.val + 1 : ℕ) : ℝ) * dx) =
        Complex.I * (k : ℂ) * (x : ℂ) + (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hm : Complex.I * (k : ℂ) * ↑(x - ((j.val + 1 : ℕ) : ℝ) * dx) =
        Complex.I * (k : ℂ) * (x : ℂ) + -(θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hp, hm, Complex.exp_add, Complex.exp_add, ← mul_add]
    have hcos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by
      have hc : (Real.cos θ : ℂ) =
          (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
        rw [Complex.ofReal_cos θ, Complex.cos]
      linear_combination -2 * hc
    rw [hcos]; ring
  simp_rw [hterm, ← Finset.sum_mul]; push_cast; ring

/-- Unit-step Fourier eigenmode identity. -/
theorem symmStencilApply_exp {m : ℕ} (w : Fin (m + 1) → ℝ) (k x : ℝ) :
    symmStencilApply w 1 (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      (symmStencilSymbol w k : ℂ) * Complex.exp (Complex.I * k * x) := by
  simpa only [mul_one] using symmStencilApply_exp_dx w 1 k x

/-- Numerical spectral viscosity `ν_spec = -ν * (k* + k^2) / k^2`. -/
noncomputable def spectralViscosity (ν kstar k : ℝ) : ℝ := -ν * (kstar + k ^ 2) / k ^ 2
theorem spectralViscosity_def (ν kstar k : ℝ) :
    spectralViscosity ν kstar k = -ν * (kstar + k ^ 2) / k ^ 2 := rfl
@[simp, grind =] theorem spectralViscosity_zero_nu (kstar k : ℝ) :
    spectralViscosity 0 kstar k = 0 := by simp [spectralViscosity_def]

/-- Effective-viscosity identity: for `k ≠ 0`, `ν * k*(k) = -(ν + ν_spec) * k^2`. -/
theorem mul_symmStencilSymbol_eq_spectralViscosity {m : ℕ} (ν : ℝ) {k : ℝ} (hk : k ≠ 0)
    (w : Fin (m + 1) → ℝ) :
    ν * symmStencilSymbol w k =
      -(ν + spectralViscosity ν (symmStencilSymbol w k) k) * k ^ 2 := by
  rw [spectralViscosity_def]; field_simp [pow_ne_zero 2 hk]; ring

/-- Equivalent discrete Reynolds number `Re_eq = -L * u * k^2 / (ν * k*)`. -/
noncomputable def equivalentReynolds (L u ν kstar k : ℝ) : ℝ := -L * u * k ^ 2 / (ν * kstar)
theorem equivalentReynolds_def (L u ν kstar k : ℝ) :
    equivalentReynolds L u ν kstar k = -L * u * k ^ 2 / (ν * kstar) := rfl
@[simp, grind =] theorem equivalentReynolds_zero_u (L ν kstar k : ℝ) :
    equivalentReynolds L 0 ν kstar k = 0 := by simp [equivalentReynolds_def]

/-- `equivalentReynolds` equals `L * u / (ν + spectralViscosity ν kstar k)` for `k, ν, kstar ≠ 0`.
-/
theorem equivalentReynolds_eq_div_add_spectralViscosity (L u ν kstar : ℝ) {k : ℝ}
    (hk : k ≠ 0) (hν : ν ≠ 0) (hks : kstar ≠ 0) :
    equivalentReynolds L u ν kstar k = L * u / (ν + spectralViscosity ν kstar k) := by
  rw [equivalentReynolds_def, spectralViscosity_def]
  have hden : ν + -ν * (kstar + k ^ 2) / k ^ 2 = -(ν * kstar) / k ^ 2 := by
    field_simp [pow_ne_zero 2 hk]; ring
  rw [hden]; field_simp [hν, hks, pow_ne_zero 2 hk]

/-- Nyquist non-vanishing (odd-even decoupling avoidance) predicate: `sym Real.pi ≠ 0`. -/
def IsNyquistNonzero (sym : ℝ → ℝ) : Prop := sym Real.pi ≠ 0
theorem isNyquistNonzero_def (sym : ℝ → ℝ) : IsNyquistNonzero sym ↔ sym Real.pi ≠ 0 := Iff.rfl
@[simp, grind =] theorem isNyquistNonzero_iff (sym : ℝ → ℝ) :
    IsNyquistNonzero sym ↔ sym Real.pi ≠ 0 := Iff.rfl

/-- Explicit forward-Euler Von Neumann amplification factor `1 + (μ * dt / dx^2) * k*`. -/
noncomputable def eulerAmplificationFactor (μ dt dx kstar : ℝ) : ℝ := 1 + (μ * dt / dx ^ 2) * kstar
theorem eulerAmplificationFactor_def (μ dt dx kstar : ℝ) :
    eulerAmplificationFactor μ dt dx kstar = 1 + (μ * dt / dx ^ 2) * kstar := rfl
@[simp, grind =] theorem eulerAmplificationFactor_zero_dt (μ dx kstar : ℝ) :
    eulerAmplificationFactor μ 0 dx kstar = 1 := by simp [eulerAmplificationFactor_def]
@[simp, grind =] theorem eulerAmplificationFactor_zero_kstar (μ dt dx : ℝ) :
    eulerAmplificationFactor μ dt dx 0 = 1 := by simp [eulerAmplificationFactor_def]

/-- Von Neumann stability bound: `|eulerAmplificationFactor μ dt dx kstar| ≤ 1`. -/
theorem abs_eulerAmplificationFactor_le_one {μ dt dx kstar : ℝ}
    (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) (hk : kstar ≤ 0)
    (hcfl : (μ * dt / dx ^ 2) * (-kstar) ≤ 2) :
    |eulerAmplificationFactor μ dt dx kstar| ≤ 1 := by
  rw [eulerAmplificationFactor_def, abs_le]
  have hr : 0 ≤ μ * dt / dx ^ 2 := div_nonneg (mul_nonneg hμ hdt) (sq_nonneg dx)
  constructor <;> nlinarith

/-- Forward-Euler CFL stability for `![-2, 1]` under `μ * dt / dx^2 ≤ 1 / 2`. -/
theorem abs_eulerAmplificationFactor_central3_le_one {μ dt dx : ℝ}
    (hμ : 0 ≤ μ) (hdt : 0 ≤ dt) (hcfl : μ * dt / dx ^ 2 ≤ 1 / 2) (k : ℝ) :
    |eulerAmplificationFactor μ dt dx (symmStencilSymbol ![-2, 1] k)| ≤ 1 := by
  have hsym : symmStencilSymbol ![-2, 1] k = -2 + 2 * Real.cos k := by
    simp [symmStencilSymbol_def]
  have hk_le : symmStencilSymbol ![-2, 1] k ≤ 0 := by rw [hsym]; linarith [Real.cos_le_one k]
  have hk_ge : -symmStencilSymbol ![-2, 1] k ≤ 4 := by
    rw [hsym]; linarith [Real.neg_one_le_cos k]
  refine abs_eulerAmplificationFactor_le_one hμ hdt hk_le ?_
  calc (μ * dt / dx ^ 2) * -symmStencilSymbol ![-2, 1] k
      ≤ (1 / 2) * 4 := mul_le_mul hcfl hk_ge (neg_nonneg.mpr hk_le) (by norm_num)
    _ = 2 := by norm_num

end FourierStability

/-! ### 6. Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Positive Nyquist non-vanishing witness: `![-2, 1]` evaluates to `-4 ≠ 0` at `π`. -/
theorem isNyquistNonzero_central3 :
    symmStencilSymbol ![-2, 1] Real.pi = -4 ∧
      IsNyquistNonzero (symmStencilSymbol ![-2, 1]) := by
  have hval : symmStencilSymbol ![-2, 1] Real.pi = -4 := by
    simp [symmStencilSymbol_def, Real.cos_pi]; ring
  exact ⟨hval, by rw [isNyquistNonzero_iff, hval]; norm_num⟩

/-- Negative Nyquist non-vanishing witness: decoupled `![-1/2, 0, 1/4]` vanishes at `π`. -/
theorem not_isNyquistNonzero_decoupled5 :
    symmStencilSymbol ![-1 / 2, 0, 1 / 4] Real.pi = 0 ∧
      ¬ IsNyquistNonzero (symmStencilSymbol ![-1 / 2, 0, 1 / 4]) := by
  have hval : symmStencilSymbol ![-1 / 2, 0, 1 / 4] Real.pi = 0 := by
    simp only [symmStencilSymbol_def, Fin.sum_univ_two, Fin.val_zero, zero_add, Nat.cast_one,
      one_mul, Real.cos_pi, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [show (2 : ℝ) * Real.pi = 2 * Real.pi from rfl, Real.cos_two_pi]; norm_num
  exact ⟨hval, by rw [isNyquistNonzero_iff, hval]; norm_num⟩

/-- Sharp Euler CFL witness for `![-2, 1]`: `dt = 1/2` is stable while `dt = 1` exceeds `1` at `π`.
-/
theorem eulerAmplificationFactor_central3_cfl_witness :
    (∀ k : ℝ, |eulerAmplificationFactor 1 (1 / 2) 1 (symmStencilSymbol ![-2, 1] k)| ≤ 1) ∧
      1 < |eulerAmplificationFactor 1 1 1 (symmStencilSymbol ![-2, 1] Real.pi)| := by
  refine ⟨abs_eulerAmplificationFactor_central3_le_one (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  rw [isNyquistNonzero_central3.1, eulerAmplificationFactor_def]; norm_num

/-- Non-vacuity witness for `varCoeffMidpointFluxOp_taylor_isBigO` on the 2nd-order staggered
scheme. -/
theorem varCoeffMidpointFluxOp_ord2_witness {μ φ : ℝ → ℝ}
    (hμ : ContDiff ℝ 4 μ) (hφ : ContDiff ℝ 4 φ) (x : ℝ) :
    let offsets : Fin 1 → ℝ := ![1 / 2]
    let outWeights : Fin 1 → ℝ := ![1]
    let mNodes : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let mWeights : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    let dNodes : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let dWeights : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
    IsOuterFluxWeights offsets outWeights 2 ∧
      (∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) 2) ∧
      (∀ k, IsMidpointDiffStencil (dNodes k) (dWeights k) (offsets k) 2) ∧
      (fun h : ℝ ↦ varCoeffMidpointFluxOp outWeights mNodes mWeights dNodes dWeights h μ φ x -
          deriv (fun y ↦ μ y * deriv φ y) x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  intro offsets outWeights mNodes mWeights dNodes dWeights
  have hout : IsOuterFluxWeights offsets outWeights 2 := fun m hm ↦ by
    interval_cases m <;> norm_num [offsets, outWeights, Nat.factorial]
  have hm : ∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) 2 := fun k m hm_lt ↦ by
    fin_cases k; interval_cases m <;>
      simp [stencilMoment_def, Fin.sum_univ_two, mNodes, mWeights, offsets] <;> norm_num
  have hd : ∀ k, IsMidpointDiffStencil (dNodes k) (dWeights k) (offsets k) 2 := fun k m hm_lt ↦ by
    fin_cases k; interval_cases m <;>
      simp [stencilMoment_def, Fin.sum_univ_two, dNodes, dWeights, offsets, Nat.factorial]
    norm_num
  exact ⟨hout, hm, hd, varCoeffMidpointFluxOp_taylor_isBigO (by decide) le_rfl hout hm hd hμ hφ x⟩

/-- Non-vacuity witness for `varCoeffMixedMidpointOp_taylor_isBigO` with a nontrivial 6-point
antisymmetric $x$-filter `(-3, -2, -1, 1, 2, 3)`. -/
theorem varCoeffMixedMidpointOp_ord2_witness {μ φ : ℝ × ℝ → ℝ}
    (hμ : ContDiff ℝ 4 μ) (hφ : ContDiff ℝ 4 φ) (x y : ℝ) :
    let offsets : Fin 1 → ℝ := ![1 / 2]
    let outWeights : Fin 1 → ℝ := ![1]
    let mNodes : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let mWeights : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    let yNodes : Fin 2 → ℝ := ![-1, 1]
    let yWeights : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let fNodes : Fin 1 → Fin 6 → ℝ := fun _ ↦ ![-3, -2, -1, 1, 2, 3]
    let fWeights : Fin 1 → Fin 6 → ℝ := fun _ ↦ ![-1, 4, -5, 5, -4, 1]
    fWeights ≠ 0 ∧ IsOuterFluxWeights offsets outWeights 2 ∧
      IsMidpointDiffStencil yNodes yWeights 0 2 ∧
      (∀ k, ∀ m < 4, stencilMoment (fNodes k) (fWeights k) 0 m = 0) ∧
      (fun h : ℝ ↦ varCoeffMixedMidpointOp outWeights mNodes mWeights mNodes mWeights
          yNodes yWeights fNodes fWeights 1 1 h μ φ x y -
          deriv (fun u ↦ μ (u, y) * deriv (fun v ↦ φ (u, v)) y) x)
        =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  intro offsets outWeights mNodes mWeights yNodes yWeights fNodes fWeights
  have hf_ne : fWeights ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [fWeights] at this
  have hout : IsOuterFluxWeights offsets outWeights 2 := fun m hm ↦ by
    interval_cases m <;> norm_num [offsets, outWeights, Nat.factorial]
  have hm : ∀ k, IsMidpointInterpStencil (mNodes k) (mWeights k) (offsets k) 2 := fun k m hm_lt ↦ by
    fin_cases k; interval_cases m <;>
      simp [stencilMoment_def, Fin.sum_univ_two, mNodes, mWeights, offsets] <;> norm_num
  have hy : IsMidpointDiffStencil yNodes yWeights 0 2 := fun m hm_lt ↦ by
    interval_cases m <;>
      simp [stencilMoment_def, Fin.sum_univ_two, yNodes, yWeights, Nat.factorial] <;> norm_num
  have hf : ∀ k, ∀ m < 4, stencilMoment (fNodes k) (fWeights k) 0 m = 0 := fun k m hm_lt ↦ by
    fin_cases k; interval_cases m <;>
      simp [stencilMoment_def, Fin.sum_univ_six, fNodes, fWeights, Nat.factorial] <;> norm_num
  exact ⟨hf_ne, hout, hy, hf, varCoeffMixedMidpointOp_taylor_isBigO (by decide) le_rfl hout hm hm
    hy hf zero_lt_one zero_lt_one hμ hφ x y⟩

end Witnesses

end NumericalAnalysis

