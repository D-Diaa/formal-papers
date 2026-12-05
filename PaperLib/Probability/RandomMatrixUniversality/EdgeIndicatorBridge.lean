module

public import PaperLib.Probability.RandomMatrixUniversality.ResolventCumulantEngine
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothed-to-Sharp Edge Indicator Bridge for Random Matrices

Under standard Lean axioms, deterministic and probabilistic bridge connecting smooth `k`-variate
resolvent observables
`edgeProductTest k (fun r ↦ smoothedEdgeCount A (E₁ r) E₂ η)` to sharp `k`-point upper-edge
eigenvalue gap probabilities `edgeEigGapProb P H hH s n`, together with exact derivatives and
Faà di Bruno estimates for edge Green-function comparison.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology
open scoped Matrix Nat NNReal

namespace ProbabilityTheory

/-! ### Part 1: Smooth cutoff `edgeCutoff` and `k`-variate product `edgeProductTest` -/

/-- Smooth nonincreasing cutoff equal to `1` on `(-∞, 1/4]` and `0` on `[1/2, ∞)`. -/
def edgeCutoff (t : ℝ) : ℝ := 1 - Real.smoothTransition (4 * t - 1)

/-- At `0`, `edgeCutoff` equals `1`. -/
@[simp] theorem edgeCutoff_zero : edgeCutoff 0 = 1 := by
  rw [edgeCutoff, Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

/-- At `1`, `edgeCutoff` equals `0`. -/
@[simp] theorem edgeCutoff_one : edgeCutoff 1 = 0 := by
  rw [edgeCutoff, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]

/-- `edgeCutoff` is always nonnegative. -/
theorem edgeCutoff_nonneg (t : ℝ) : 0 ≤ edgeCutoff t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- `edgeCutoff` is always bounded above by `1`. -/
theorem edgeCutoff_le_one (t : ℝ) : edgeCutoff t ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

/-- `edgeCutoff t = 1` for all `t ≤ 1 / 4`. -/
theorem edgeCutoff_eq_one_of_le {t : ℝ} (ht : t ≤ 1 / 4) : edgeCutoff t = 1 := by
  rw [edgeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- `edgeCutoff t = 0` for all `t ≥ 1 / 2`. -/
theorem edgeCutoff_eq_zero_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : edgeCutoff t = 0 := by
  rw [edgeCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- `edgeCutoff` is antitone on `ℝ`. -/
theorem antitone_edgeCutoff : Antitone edgeCutoff := fun _ _ h ↦
  sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1

/-- `edgeCutoff` is `C^∞` on `ℝ`. -/
theorem contDiff_edgeCutoff : ContDiff ℝ (⊤ : ℕ∞) edgeCutoff :=
  contDiff_const.sub <| (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp <|
    (contDiff_const.mul contDiff_id).sub contDiff_const

private lemma contDiff_deriv_edgeCutoff : ContDiff ℝ (⊤ : ℕ∞) (deriv edgeCutoff) :=
  contDiff_edgeCutoff.deriv'

private lemma iteratedDeriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {t : ℝ} :
    ∀ n : ℕ, f =ᶠ[𝓝 t] g → iteratedDeriv n f t = iteratedDeriv n g t
  | 0, h => by simpa [iteratedDeriv_zero] using h.self_of_nhds
  | n + 1, h => by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact iteratedDeriv_eq_of_eventuallyEq n h.deriv

private lemma iteratedDeriv_const_zero {n : ℕ} (hn : n ≠ 0) (c t : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c) t = 0 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ k => rw [iteratedDeriv_succ', deriv_const']; exact aux k
where
  aux : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) t = 0
    | 0 => rfl
    | m + 1 => by rw [iteratedDeriv_succ', deriv_const']; exact aux m

/-- Every derivative of `edgeCutoff` is uniformly bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_edgeCutoff (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv m edgeCutoff t| ≤ C := by
  cases m with
  | zero => exact ⟨1, zero_le_one, fun t ↦ by
      rw [iteratedDeriv_zero, abs_of_nonneg (edgeCutoff_nonneg t)]; exact edgeCutoff_le_one t⟩
  | succ k =>
      have hcont := contDiff_edgeCutoff.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (1 / 4 : ℝ) (1 / 2)) hcont.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
      by_cases h1 : t < 1 / 4
      · rw [iteratedDeriv_eq_of_eventuallyEq (k + 1) (Filter.eventually_of_mem (Iio_mem_nhds h1)
            fun _ hx ↦ edgeCutoff_eq_one_of_le hx.le),
          iteratedDeriv_const_zero (Nat.succ_ne_zero k), abs_zero]; exact le_max_right _ _
      · by_cases h2 : 1 / 2 < t
        · rw [iteratedDeriv_eq_of_eventuallyEq (k + 1) (Filter.eventually_of_mem (Ioi_mem_nhds h2)
              fun _ hx ↦ edgeCutoff_eq_zero_of_ge hx.le),
            iteratedDeriv_const_zero (Nat.succ_ne_zero k), abs_zero]; exact le_max_right _ _
        · exact (by simpa only [Real.norm_eq_abs] using hC t ⟨not_lt.mp h1, not_lt.mp h2⟩ :
            |iteratedDeriv (k + 1) edgeCutoff t| ≤ C).trans (le_max_left _ _)

/-- `k`-variate smooth edge indicator test function `∏_{r < k} edgeCutoff (x_r - r)`. -/
def edgeProductTest (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ r : Fin k, edgeCutoff (x r - (r.val : ℝ))

/-- The `r`-th partial derivative of `edgeProductTest k` at `x`. -/
def edgeProductTestPartial (k : ℕ) (r : Fin k) (x : Fin k → ℝ) : ℝ :=
  deriv edgeCutoff (x r - (r.val : ℝ)) *
    ∏ q ∈ Finset.univ.erase r, edgeCutoff (x q - (q.val : ℝ))

/-- For `k = 0`, `edgeProductTest 0` is identically `1`. -/
@[simp] theorem edgeProductTest_zero (x : Fin 0 → ℝ) : edgeProductTest 0 x = 1 := by
  simp [edgeProductTest]

/-- `edgeProductTest k x` is always nonnegative. -/
theorem edgeProductTest_nonneg (k : ℕ) (x : Fin k → ℝ) : 0 ≤ edgeProductTest k x :=
  Finset.prod_nonneg fun _ _ ↦ edgeCutoff_nonneg _

/-- `edgeProductTest k x` is always bounded above by `1`. -/
theorem edgeProductTest_le_one (k : ℕ) (x : Fin k → ℝ) : edgeProductTest k x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ edgeCutoff_nonneg _) (fun _ _ ↦ edgeCutoff_le_one _)

/-- `edgeProductTest k x = 1` whenever every coordinate satisfies `x r ≤ r + 1 / 4`. -/
theorem edgeProductTest_eq_one_of_le {k : ℕ} {x : Fin k → ℝ}
    (hx : ∀ r : Fin k, x r ≤ (r.val : ℝ) + 1 / 4) : edgeProductTest k x = 1 :=
  Finset.prod_eq_one fun r _ ↦ edgeCutoff_eq_one_of_le (by linarith [hx r])

/-- `edgeProductTest k x = 0` whenever some coordinate satisfies `r + 1 / 2 ≤ x r`. -/
theorem edgeProductTest_eq_zero_of_ge {k : ℕ} {x : Fin k → ℝ}
    (hx : ∃ r : Fin k, (r.val : ℝ) + 1 / 2 ≤ x r) : edgeProductTest k x = 0 := by
  obtain ⟨r, hr⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ r) (edgeCutoff_eq_zero_of_ge (by linarith))

/-- `edgeProductTest k` is `C^∞` on `Fin k → ℝ`. -/
theorem contDiff_edgeProductTest (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (edgeProductTest k) := by
  unfold edgeProductTest
  exact contDiff_prod fun r _ ↦ contDiff_edgeCutoff.comp <|
    (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) r).sub contDiff_const

/-- Uniform bound on `edgeProductTestPartial k r x` across all `r` and `x`. -/
theorem exists_bound_edgeProductTestPartial (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin k) (x : Fin k → ℝ), |edgeProductTestPartial k r x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_iteratedDeriv_edgeCutoff 1
  refine ⟨C, hC, fun r x ↦ ?_⟩
  rw [edgeProductTestPartial, abs_mul]
  have h1 : |deriv edgeCutoff (x r - (r.val : ℝ))| ≤ C := by
    simpa [iteratedDeriv_one] using hbd (x r - (r.val : ℝ))
  have h2 : |∏ q ∈ Finset.univ.erase r, edgeCutoff (x q - (q.val : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ edgeCutoff_nonneg _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ edgeCutoff_nonneg _) (fun _ _ ↦ edgeCutoff_le_one _)
  exact (mul_le_mul h1 h2 (abs_nonneg _) hC).trans_eq (mul_one C)

/-- First derivative of a 1D composition `t ↦ edgeProductTest k (f t)`. -/
theorem deriv_edgeProductTest_comp {k : ℕ} {f : ℝ → Fin k → ℝ} {t : ℝ}
    (hf : ∀ r : Fin k, DifferentiableAt ℝ (fun u ↦ f u r) t) :
    deriv (fun u ↦ edgeProductTest k (f u)) t =
      ∑ r : Fin k, edgeProductTestPartial k r (f t) * deriv (fun u ↦ f u r) t := by
  have hfactor : ∀ r : Fin k, HasDerivAt (fun u ↦ edgeCutoff (f u r - (r.val : ℝ)))
      (deriv edgeCutoff (f t r - (r.val : ℝ)) * deriv (fun u ↦ f u r) t) t := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ f u r - (r.val : ℝ)) (deriv (fun u ↦ f u r) t) t := by
      simpa only [sub_zero] using (hf r).hasDerivAt.sub_const (r.val : ℝ)
    simpa only [Function.comp_def] using
      (contDiff_edgeCutoff.differentiable (by simp) _).hasDerivAt.comp t h1
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) fun r _ ↦ hfactor r
  change deriv (fun u ↦ ∏ r : Fin k, edgeCutoff (f u r - (r.val : ℝ))) t = _
  rw [hprod.deriv]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [edgeProductTestPartial, smul_eq_mul]; ring

private lemma contDiff_edgeProductTestPartial_comp {k m : ℕ} {f : ℝ → Fin k → ℝ}
    (hf : ∀ q : Fin k, ContDiff ℝ m (fun u ↦ f u q)) (r : Fin k) :
    ContDiff ℝ m (fun u ↦ edgeProductTestPartial k r (f u)) := by
  unfold edgeProductTestPartial
  exact ((contDiff_deriv_edgeCutoff.of_le (by exact_mod_cast le_top)).comp
    ((hf r).sub contDiff_const)).mul (contDiff_prod fun q _ ↦
      (contDiff_edgeCutoff.of_le (by exact_mod_cast le_top)).comp ((hf q).sub contDiff_const))

/-- Exact second derivative of a 1D composition `t ↦ edgeProductTest k (f t)`. -/
theorem iteratedDeriv_two_edgeProductTest_comp {k : ℕ} {f : ℝ → Fin k → ℝ}
    (hf : ∀ r : Fin k, ContDiff ℝ 2 (fun u ↦ f u r)) (t : ℝ) :
    iteratedDeriv 2 (fun u ↦ edgeProductTest k (f u)) t =
      ∑ r : Fin k,
        (edgeProductTestPartial k r (f t) * iteratedDeriv 2 (fun u ↦ f u r) t +
          deriv (fun u ↦ edgeProductTestPartial k r (f u)) t * deriv (fun u ↦ f u r) t) := by
  have h1 : deriv (fun u ↦ edgeProductTest k (f u)) =
      fun u ↦ ∑ r : Fin k, edgeProductTestPartial k r (f u) * deriv (fun s ↦ f s r) u :=
    funext fun u ↦ deriv_edgeProductTest_comp fun r ↦ (hf r).differentiable (by norm_num) u
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hsum : HasDerivAt
      (fun u ↦ ∑ r : Fin k, edgeProductTestPartial k r (f u) * deriv (fun s ↦ f s r) u)
      (∑ r : Fin k, (deriv (fun u ↦ edgeProductTestPartial k r (f u)) t * deriv (fun s ↦ f s r) t +
        edgeProductTestPartial k r (f t) * iteratedDeriv 2 (fun s ↦ f s r) t)) t := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have hA := (contDiff_edgeProductTestPartial_comp hf r).differentiable (by norm_num) t
    have hmul := hA.hasDerivAt.fun_mul ((hf r).differentiable_deriv_two t).hasDerivAt
    rwa [show deriv (deriv fun s ↦ f s r) t = iteratedDeriv 2 (fun s ↦ f s r) t by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at hmul
  rw [hsum.deriv]; exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- Exact third derivative of a 1D composition `t ↦ edgeProductTest k (f t)`, isolating the linear
third-derivative term `∑ r, ∂_r F(f t) * f_r'''(t)`. -/
theorem iteratedDeriv_three_edgeProductTest_comp {k : ℕ} {f : ℝ → Fin k → ℝ}
    (hf : ∀ r : Fin k, ContDiff ℝ 3 (fun u ↦ f u r)) (t : ℝ) :
    iteratedDeriv 3 (fun u ↦ edgeProductTest k (f u)) t =
      ∑ r : Fin k,
        (edgeProductTestPartial k r (f t) * iteratedDeriv 3 (fun u ↦ f u r) t +
          2 * deriv (fun u ↦ edgeProductTestPartial k r (f u)) t *
            iteratedDeriv 2 (fun u ↦ f u r) t +
          iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t *
            deriv (fun u ↦ f u r) t) := by
  have hf2 : ∀ r : Fin k, ContDiff ℝ 2 (fun u ↦ f u r) := fun r ↦ (hf r).of_le (by norm_num)
  rw [iteratedDeriv_succ, funext (iteratedDeriv_two_edgeProductTest_comp hf2)]
  refine (HasDerivAt.fun_sum fun r _ ↦ ?_).deriv
  have hA3 := contDiff_edgeProductTestPartial_comp hf r
  have hB'' : HasDerivAt (iteratedDeriv 2 fun s ↦ f s r)
      (deriv (iteratedDeriv 2 fun s ↦ f s r) t) t := by
    have h2' : ContDiff ℝ 1 (deriv (deriv fun s ↦ f s r)) :=
      ((hf r).deriv' (n := (2 : ℕ∞))).deriv' (n := (1 : ℕ∞))
    rw [show deriv (deriv fun s ↦ f s r) = iteratedDeriv 2 fun s ↦ f s r by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h2'
    exact (h2'.differentiable (by norm_num) t).hasDerivAt
  refine (((hA3.differentiable (by norm_num) t).hasDerivAt.fun_mul hB'').fun_add
    (((hA3.of_le (by norm_num)).differentiable_deriv_two t).hasDerivAt.fun_mul
      ((hf2 r).differentiable_deriv_two t).hasDerivAt)).congr_deriv ?_
  rw [show deriv (iteratedDeriv 2 fun s ↦ f s r) t = iteratedDeriv 3 (fun u ↦ f u r) t by
      rw [← iteratedDeriv_succ],
    show deriv (deriv fun s ↦ f s r) t = iteratedDeriv 2 (fun u ↦ f u r) t by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv fun s ↦ edgeProductTestPartial k r (f s)) t =
      iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private lemma abs_iteratedDeriv_two_mul_le {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    |iteratedDeriv 2 (fun s ↦ u s * v s) t| ≤
      |u t| * |iteratedDeriv 2 v t| + 2 * |deriv u t| * |deriv v t| +
        |iteratedDeriv 2 u t| * |v t| := by
  have hleib := iteratedDeriv_fun_mul (n := 2) (hu.contDiffAt (x := t)) (hv.contDiffAt (x := t))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hleib
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
    iteratedDeriv_zero, iteratedDeriv_one] at hleib
  rw [hleib]
  calc |u t * iteratedDeriv 2 v t + 2 * deriv u t * deriv v t + iteratedDeriv 2 u t * v t|
      ≤ |u t * iteratedDeriv 2 v t + 2 * deriv u t * deriv v t| +
          |iteratedDeriv 2 u t * v t| := abs_add_le _ _
    _ ≤ |u t * iteratedDeriv 2 v t| + |2 * deriv u t * deriv v t| +
          |iteratedDeriv 2 u t * v t| := by gcongr; exact abs_add_le _ _
    _ = _ := by simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma deriv_and_iteratedDeriv_two_sub_const {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (c t : ℝ) :
    deriv (fun v ↦ g v - c) t = deriv g t ∧
      iteratedDeriv 2 (fun v ↦ g v - c) t = iteratedDeriv 2 g t := by
  have h1 : ∀ v, deriv (fun u ↦ g u - c) v = deriv g v := fun v ↦ by
    simpa only [sub_zero] using ((hg.differentiable (by norm_num) v).hasDerivAt.sub_const c).deriv
  refine ⟨h1 t, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, funext h1]

private lemma abs_deriv_and_two_comp_sub {h g : ℝ → ℝ} {D₁ D₂ c t : ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hg : ContDiff ℝ 2 g)
    (h1 : |deriv h (g t - c)| ≤ D₁) (h2 : |iteratedDeriv 2 h (g t - c)| ≤ D₂) :
    |deriv (fun u ↦ h (g u - c)) t| ≤ D₁ * |deriv g t| ∧
    |iteratedDeriv 2 (fun u ↦ h (g u - c)) t| ≤
      D₂ * |deriv g t| ^ 2 + D₁ * |iteratedDeriv 2 g t| := by
  have h2top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨hs1, hs2⟩ := deriv_and_iteratedDeriv_two_sub_const hg c t
  constructor
  · have hsub : HasDerivAt (fun u ↦ g u - c) (deriv g t) t := by
      simpa only [sub_zero] using (hg.differentiable (by norm_num) t).hasDerivAt.sub_const c
    change |deriv (h ∘ fun u ↦ g u - c) t| ≤ _
    rw [((hh.differentiable (by simp) _).hasDerivAt.comp t hsub).deriv, abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · change |iteratedDeriv 2 (h ∘ fun u ↦ g u - c) t| ≤ _
    rw [iteratedDeriv_comp_two (g := h) (f := fun u ↦ g u - c) (x := t)
      (hh.of_le h2top).contDiffAt (hg.sub contDiff_const).contDiffAt, hs1, hs2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

private lemma cutoff_prod_deriv_bounds {k : ℕ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb1 : ∀ x, |deriv edgeCutoff x| ≤ B₁) (hb2 : ∀ x, |iteratedDeriv 2 edgeCutoff x| ≤ B₂)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q : Fin k, ContDiff ℝ 2 (fun u ↦ f u q)) (t : ℝ) :
    ∀ s : Finset (Fin k),
      let P : ℝ → ℝ := fun u ↦ ∏ q ∈ s, edgeCutoff (f u q - (q.val : ℝ))
      let M₁ : ℝ := ∑ q ∈ s, |deriv (fun u ↦ f u q) t|
      let M₂ : ℝ := ∑ q ∈ s, |iteratedDeriv 2 (fun u ↦ f u q) t|
      |P t| ≤ 1 ∧ |deriv P t| ≤ B₁ * M₁ ∧
        |iteratedDeriv 2 P t| ≤ (B₂ + B₁ ^ 2) * M₁ ^ 2 + B₁ * M₂ := by
  intro s
  have h2top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨by simp, by simp, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [iteratedDeriv_const_zero (n := 2) (by decide)]; simp
  | @insert a s ha ih =>
      dsimp only at ih ⊢
      let u : ℝ → ℝ := fun v ↦ edgeCutoff (f v a - (a.val : ℝ))
      let P : ℝ → ℝ := fun v ↦ ∏ q ∈ s, edgeCutoff (f v q - (q.val : ℝ))
      have hcd_u : ContDiff ℝ 2 u :=
        (contDiff_edgeCutoff.of_le h2top).comp ((hf a).sub contDiff_const)
      have hcd_P : ContDiff ℝ 2 P := contDiff_prod fun q _ ↦
        (contDiff_edgeCutoff.of_le h2top).comp ((hf q).sub contDiff_const)
      have hu0 : |u t| ≤ 1 := by
        rw [abs_of_nonneg (edgeCutoff_nonneg _)]; exact edgeCutoff_le_one _
      obtain ⟨hu1, hu2⟩ := abs_deriv_and_two_comp_sub contDiff_edgeCutoff (hf a) (hb1 _) (hb2 _)
      obtain ⟨hP0, hP1, hP2⟩ := ih
      have hprod_eq : (fun v ↦ ∏ q ∈ insert a s, edgeCutoff (f v q - (q.val : ℝ))) =
          fun v ↦ u v * P v := funext fun v ↦ Finset.prod_insert ha
      rw [hprod_eq, Finset.sum_insert ha, Finset.sum_insert ha]
      set x : ℝ := |deriv (fun v ↦ f v a) t|
      set y : ℝ := ∑ q ∈ s, |deriv (fun v ↦ f v q) t|
      set z : ℝ := |iteratedDeriv 2 (fun v ↦ f v a) t|
      set w : ℝ := ∑ q ∈ s, |iteratedDeriv 2 (fun v ↦ f v q) t|
      have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.prod_insert ha, abs_mul]
        exact (mul_le_mul hu0 hP0 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      · rw [((hcd_u.differentiable (by norm_num) t).hasDerivAt.fun_mul
          (hcd_P.differentiable (by norm_num) t).hasDerivAt).deriv]
        have hm1 : |deriv u t * P t| ≤ B₁ * x := by
          rw [abs_mul]
          exact (mul_le_mul hu1 hP0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hm2 : |u t * deriv P t| ≤ B₁ * y := by
          rw [abs_mul]
          exact (mul_le_mul hu0 hP1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (abs_add_le _ _).trans (by linarith)
      · have htri := abs_iteratedDeriv_two_mul_le hcd_u hcd_P (t := t)
        have hm1 : |u t| * |iteratedDeriv 2 P t| ≤ (B₂ + B₁ ^ 2) * y ^ 2 + B₁ * w :=
          (mul_le_mul hu0 hP2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hm2 : 2 * |deriv u t| * |deriv P t| ≤ 2 * B₁ ^ 2 * x * y := by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul hu1 hP1 (abs_nonneg _) (by positivity))
            (by norm_num)).trans_eq (by ring)
        have hm3 : |iteratedDeriv 2 u t| * |P t| ≤ B₂ * x ^ 2 + B₁ * z :=
          (mul_le_mul hu2 hP0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (abs_nonneg (deriv (fun v ↦ f v a) t)) hy]

private lemma partial_comp_deriv_bounds {k : ℕ} {B₁ B₂ B₃ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb1 : ∀ x, |deriv edgeCutoff x| ≤ B₁) (hb2 : ∀ x, |iteratedDeriv 2 edgeCutoff x| ≤ B₂)
    (hb3 : ∀ x, |iteratedDeriv 3 edgeCutoff x| ≤ B₃)
    {f : ℝ → Fin k → ℝ} (hf : ∀ q : Fin k, ContDiff ℝ 2 (fun u ↦ f u q)) (t : ℝ) (r : Fin k) :
    let M₁ : ℝ := ∑ q : Fin k, |deriv (fun u ↦ f u q) t|
    let M₂ : ℝ := ∑ q : Fin k, |iteratedDeriv 2 (fun u ↦ f u q) t|
    |deriv (fun u ↦ edgeProductTestPartial k r (f u)) t| ≤ (B₂ + B₁ ^ 2) * M₁ ∧
    |iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t| ≤
      (B₃ + 3 * B₁ * B₂ + B₁ ^ 3 + B₂ + B₁ ^ 2) * (M₁ ^ 2 + M₂) := by
  dsimp only
  have h2top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set M₁ : ℝ := ∑ q : Fin k, |deriv (fun u ↦ f u q) t|
  set M₂ : ℝ := ∑ q : Fin k, |iteratedDeriv 2 (fun u ↦ f u q) t|
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₁_ge : |deriv (fun u ↦ f u r) t| ≤ M₁ :=
    Finset.single_le_sum (f := fun q ↦ |deriv (fun u ↦ f u q) t|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  have hM₂_ge : |iteratedDeriv 2 (fun u ↦ f u r) t| ≤ M₂ :=
    Finset.single_le_sum (f := fun q ↦ |iteratedDeriv 2 (fun u ↦ f u q) t|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
  let u₁ : ℝ → ℝ := fun u ↦ deriv edgeCutoff (f u r - (r.val : ℝ))
  let u₂ : ℝ → ℝ := fun u ↦ ∏ q ∈ Finset.univ.erase r, edgeCutoff (f u q - (q.val : ℝ))
  have hcd₁ : ContDiff ℝ 2 u₁ :=
    (contDiff_deriv_edgeCutoff.of_le h2top).comp ((hf r).sub contDiff_const)
  have hcd₂ : ContDiff ℝ 2 u₂ := contDiff_prod fun q _ ↦
    (contDiff_edgeCutoff.of_le h2top).comp ((hf q).sub contDiff_const)
  obtain ⟨hu₂_0, hu₂_1', hu₂_2'⟩ :=
    cutoff_prod_deriv_bounds hB₁ hB₂ hb1 hb2 hf t (Finset.univ.erase r)
  have hsubM₁ : ∑ q ∈ Finset.univ.erase r, |deriv (fun u ↦ f u q) t| ≤ M₁ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have hsubM₂ : ∑ q ∈ Finset.univ.erase r, |iteratedDeriv 2 (fun u ↦ f u q) t| ≤ M₂ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have hu₂_1 : |deriv u₂ t| ≤ B₁ * M₁ := hu₂_1'.trans (mul_le_mul_of_nonneg_left hsubM₁ hB₁)
  have hu₂_2 : |iteratedDeriv 2 u₂ t| ≤ (B₂ + B₁ ^ 2) * M₁ ^ 2 + B₁ * M₂ :=
    hu₂_2'.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsubM₁ 2) (by positivity))
      (mul_le_mul_of_nonneg_left hsubM₂ hB₁))
  have hu₁_0 : |u₁ t| ≤ B₁ := hb1 _
  obtain ⟨hu₁_1', hu₁_2'⟩ := abs_deriv_and_two_comp_sub contDiff_deriv_edgeCutoff (hf r)
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hb2 (f t r - (r.val : ℝ)))
    (by simpa only [← iteratedDeriv_succ'] using hb3 (f t r - (r.val : ℝ)))
  have hu₁_1 : |deriv u₁ t| ≤ B₂ * M₁ := hu₁_1'.trans (mul_le_mul_of_nonneg_left hM₁_ge hB₂)
  have hu₁_2 : |iteratedDeriv 2 u₁ t| ≤ B₃ * M₁ ^ 2 + B₂ * M₂ :=
    hu₁_2'.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hM₁_ge 2) hB₃) (mul_le_mul_of_nonneg_left hM₂_ge hB₂))
  change |deriv (fun u ↦ u₁ u * u₂ u) t| ≤ _ ∧ |iteratedDeriv 2 (fun u ↦ u₁ u * u₂ u) t| ≤ _
  constructor
  · rw [((hcd₁.differentiable (by norm_num) t).hasDerivAt.fun_mul
      (hcd₂.differentiable (by norm_num) t).hasDerivAt).deriv]
    have hm1 : |deriv u₁ t * u₂ t| ≤ B₂ * M₁ := by
      rw [abs_mul]
      exact (mul_le_mul hu₁_1 hu₂_0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hm2 : |u₁ t * deriv u₂ t| ≤ B₁ ^ 2 * M₁ := by
      rw [abs_mul]; exact (mul_le_mul hu₁_0 hu₂_1 (abs_nonneg _) hB₁).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  · have htri := abs_iteratedDeriv_two_mul_le hcd₁ hcd₂ (t := t)
    have hm1 : |u₁ t| * |iteratedDeriv 2 u₂ t| ≤ B₁ * ((B₂ + B₁ ^ 2) * M₁ ^ 2 + B₁ * M₂) :=
      mul_le_mul hu₁_0 hu₂_2 (abs_nonneg _) hB₁
    have hm2 : 2 * |deriv u₁ t| * |deriv u₂ t| ≤ 2 * (B₂ * M₁) * (B₁ * M₁) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hu₁_1 hu₂_1 (abs_nonneg _) (mul_nonneg hB₂ hM₁_nn)) (by norm_num)
    have hm3 : |iteratedDeriv 2 u₁ t| * |u₂ t| ≤ (B₃ * M₁ ^ 2 + B₂ * M₂) * 1 :=
      mul_le_mul hu₁_2 hu₂_0 (abs_nonneg _) (by positivity)
    calc |iteratedDeriv 2 (fun s ↦ u₁ s * u₂ s) t|
        ≤ B₁ * ((B₂ + B₁ ^ 2) * M₁ ^ 2 + B₁ * M₂) +
            2 * (B₂ * M₁) * (B₁ * M₁) + (B₃ * M₁ ^ 2 + B₂ * M₂) * 1 := by linarith
      _ = (B₃ + 3 * B₁ * B₂ + B₁ ^ 3) * M₁ ^ 2 + (B₂ + B₁ ^ 2) * M₂ := by ring
      _ ≤ (B₃ + 3 * B₁ * B₂ + B₁ ^ 3 + B₂ + B₁ ^ 2) * (M₁ ^ 2 + M₂) := by
          have ha : 0 ≤ B₃ + 3 * B₁ * B₂ + B₁ ^ 3 := by positivity
          have hb : 0 ≤ B₂ + B₁ ^ 2 := by positivity
          nlinarith [sq_nonneg M₁, hM₂_nn]

/-- Sharp quadratic remainder bound for the second derivative of `edgeProductTest k (f t)`. -/
theorem exists_bound_iteratedDeriv_two_edgeProductTest_comp_sub (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → Fin k → ℝ), (∀ r : Fin k, ContDiff ℝ 2 (fun u ↦ f u r)) →
      ∀ t : ℝ,
        |iteratedDeriv 2 (fun u ↦ edgeProductTest k (f u)) t -
          ∑ r : Fin k, edgeProductTestPartial k r (f t) * iteratedDeriv 2 (fun u ↦ f u r) t| ≤
          C * (∑ r : Fin k, |deriv (fun u ↦ f u r) t|) ^ 2 := by
  obtain ⟨B₁, hB₁, hb1⟩ := exists_bound_iteratedDeriv_edgeCutoff 1
  obtain ⟨B₂, hB₂, hb2⟩ := exists_bound_iteratedDeriv_edgeCutoff 2
  obtain ⟨B₃, hB₃, hb3⟩ := exists_bound_iteratedDeriv_edgeCutoff 3
  refine ⟨B₂ + B₁ ^ 2, by positivity, fun f hf t ↦ ?_⟩
  rw [iteratedDeriv_two_edgeProductTest_comp hf t, Finset.sum_add_distrib, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∑ r : Fin k,
      |deriv (fun u ↦ edgeProductTestPartial k r (f u)) t * deriv (fun u ↦ f u r) t| ≤
      ∑ r : Fin k,
        ((B₂ + B₁ ^ 2) * ∑ q : Fin k, |deriv (fun u ↦ f u q) t|) * |deriv (fun u ↦ f u r) t| :=
    Finset.sum_le_sum fun r _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (partial_comp_deriv_bounds hB₁ hB₂ hB₃
        (fun x ↦ by simpa [iteratedDeriv_one] using hb1 x) hb2 hb3 hf t r).1 (abs_nonneg _)
  exact hstep.trans_eq (by rw [← Finset.mul_sum]; ring)

/-- Sharp remainder bound for the third derivative of `edgeProductTest k (f t)` minus its linear
third-derivative term `∑ r, ∂_r F(f t) * f_r'''(t)`. -/
theorem exists_bound_iteratedDeriv_three_edgeProductTest_comp_sub (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → Fin k → ℝ), (∀ r : Fin k, ContDiff ℝ 3 (fun u ↦ f u r)) →
      ∀ t : ℝ,
        |iteratedDeriv 3 (fun u ↦ edgeProductTest k (f u)) t -
          ∑ r : Fin k, edgeProductTestPartial k r (f t) * iteratedDeriv 3 (fun u ↦ f u r) t| ≤
          C * ((∑ r : Fin k, |deriv (fun u ↦ f u r) t|) ^ 3 +
            (∑ r : Fin k, |deriv (fun u ↦ f u r) t|) *
              (∑ r : Fin k, |iteratedDeriv 2 (fun u ↦ f u r) t|)) := by
  obtain ⟨B₁, hB₁, hb1⟩ := exists_bound_iteratedDeriv_edgeCutoff 1
  obtain ⟨B₂, hB₂, hb2⟩ := exists_bound_iteratedDeriv_edgeCutoff 2
  obtain ⟨B₃, hB₃, hb3⟩ := exists_bound_iteratedDeriv_edgeCutoff 3
  set C₁ : ℝ := B₂ + B₁ ^ 2
  set C₂ : ℝ := B₃ + 3 * B₁ * B₂ + B₁ ^ 3 + B₂ + B₁ ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨2 * C₁ + C₂, by positivity, fun f hf t ↦ ?_⟩
  have hf2 : ∀ q : Fin k, ContDiff ℝ 2 (fun u ↦ f u q) := fun q ↦ (hf q).of_le (by norm_num)
  set M₁ : ℝ := ∑ r : Fin k, |deriv (fun u ↦ f u r) t|
  set M₂ : ℝ := ∑ r : Fin k, |iteratedDeriv 2 (fun u ↦ f u r) t|
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [iteratedDeriv_three_edgeProductTest_comp hf t]
  have hrew : (∑ r : Fin k,
      (edgeProductTestPartial k r (f t) * iteratedDeriv 3 (fun u ↦ f u r) t +
        2 * deriv (fun u ↦ edgeProductTestPartial k r (f u)) t *
          iteratedDeriv 2 (fun u ↦ f u r) t +
        iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t *
          deriv (fun u ↦ f u r) t)) -
      ∑ r : Fin k, edgeProductTestPartial k r (f t) * iteratedDeriv 3 (fun u ↦ f u r) t =
      (∑ r : Fin k, 2 * deriv (fun u ↦ edgeProductTestPartial k r (f u)) t *
        iteratedDeriv 2 (fun u ↦ f u r) t) +
      ∑ r : Fin k, iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t *
        deriv (fun u ↦ f u r) t := by simp only [Finset.sum_add_distrib]; ring
  rw [hrew]; refine (abs_add_le _ _).trans ?_
  have hs1 : |∑ r : Fin k, 2 * deriv (fun u ↦ edgeProductTestPartial k r (f u)) t *
      iteratedDeriv 2 (fun u ↦ f u r) t| ≤ 2 * C₁ * (M₁ * M₂) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ r : Fin k, |2 * deriv (fun u ↦ edgeProductTestPartial k r (f u)) t *
        iteratedDeriv 2 (fun u ↦ f u r) t| ≤
        ∑ r : Fin k, (2 * (C₁ * M₁)) * |iteratedDeriv 2 (fun u ↦ f u r) t| :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (partial_comp_deriv_bounds hB₁ hB₂ hB₃
            (fun x ↦ by simpa [iteratedDeriv_one] using hb1 x) hb2 hb3 hf2 t r).1
          (by norm_num)) (abs_nonneg _)
    exact hle.trans_eq (by rw [← Finset.mul_sum]; ring)
  have hs2 : |∑ r : Fin k, iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t *
      deriv (fun u ↦ f u r) t| ≤ C₂ * (M₁ ^ 3 + M₁ * M₂) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ r : Fin k, |iteratedDeriv 2 (fun u ↦ edgeProductTestPartial k r (f u)) t *
        deriv (fun u ↦ f u r) t| ≤
        ∑ r : Fin k, (C₂ * (M₁ ^ 2 + M₂)) * |deriv (fun u ↦ f u r) t| :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (partial_comp_deriv_bounds hB₁ hB₂ hB₃
          (fun x ↦ by simpa [iteratedDeriv_one] using hb1 x) hb2 hb3 hf2 t r).2 (abs_nonneg _)
    exact hle.trans_eq (by rw [← Finset.mul_sum]; ring)
  nlinarith [hC₁, hC₂, pow_nonneg hM₁_nn 3, mul_nonneg hM₁_nn hM₂_nn]

private lemma pow_le_add_pow {M : ℝ} (hM : 0 ≤ M) {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    M ^ a ≤ M + M ^ n := by
  rcases le_total M 1 with h1 | h1
  · exact (pow_le_pow_of_le_one hM h1 ha).trans <| by
      rw [pow_one]; exact le_add_of_nonneg_right (pow_nonneg hM n)
  · exact (pow_le_pow_right₀ h1 han).trans (le_add_of_nonneg_left hM)

private lemma exists_faaDiBruno_bound_single_edgeCutoff (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ℝ → ℝ), ContDiff ℝ m g → ∀ (t M : ℝ), 0 ≤ M →
      (∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j g t| ≤ M) →
      ∀ n ∈ Finset.Icc 1 m, |iteratedDeriv n (fun u ↦ edgeCutoff (g u)) t| ≤ K * (M + M ^ n) := by
  have hex : ∀ j ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv j edgeCutoff x| ≤ C :=
    fun j _ ↦ exists_bound_iteratedDeriv_edgeCutoff j
  choose B hB_nn hB using hex
  let Bmax : ℝ := ∑ j ∈ Finset.range (m + 1), if hj : j ≤ m then B j hj else 0
  let Pmax : ℝ := ∑ n ∈ Finset.range (m + 1), (Fintype.card (OrderedFinpartition n) : ℝ)
  have hBterm_nn : ∀ j ∈ Finset.range (m + 1), 0 ≤ if hj : j ≤ m then B j hj else 0 := fun j _ ↦ by
    by_cases hj : j ≤ m
    · simpa [hj] using hB_nn j hj
    · simp [hj]
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg hBterm_nn
  have hPmax_nn : 0 ≤ Pmax := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨Bmax * Pmax, mul_nonneg hBmax_nn hPmax_nn, fun g hg t M hM hbd n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
  have hcomp := iteratedDeriv_comp_eq_sum_orderedFinpartition
    ((contDiff_edgeCutoff.of_le (by exact_mod_cast le_top)).contDiffAt (x := g t))
    (hg.contDiffAt (x := t)) (i := n) (by exact_mod_cast hnm)
  change |iteratedDeriv n (edgeCutoff ∘ g) t| ≤ _
  rw [hcomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ c : OrderedFinpartition n,
      |iteratedDeriv c.length edgeCutoff (g t) * ∏ j, iteratedDeriv (c.partSize j) g t| ≤
        Bmax * (M + M ^ n) := fun c ↦ by
    rw [abs_mul, Finset.abs_prod]
    have hcl_le : c.length ≤ m := c.length_le.trans hnm
    have hB_le : |iteratedDeriv c.length edgeCutoff (g t)| ≤ Bmax := by
      refine (hB c.length hcl_le (g t)).trans ?_
      have hsingle := Finset.single_le_sum (f := fun j ↦ if hj : j ≤ m then B j hj else 0)
        hBterm_nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hcl_le))
      simpa only [hcl_le, ↓reduceDIte] using hsingle
    have hprod_le : (∏ j : Fin c.length, |iteratedDeriv (c.partSize j) g t|) ≤ M ^ c.length := by
      calc _ ≤ ∏ _j : Fin c.length, M := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
            hbd (c.partSize j) (Finset.mem_Icc.mpr ⟨c.partSize_pos j, (c.partSize_le j).trans hnm⟩)
        _ = M ^ c.length := by simp
    have hpow := pow_le_add_pow hM (c.length_pos (by omega)) c.length_le
    exact mul_le_mul hB_le (hprod_le.trans hpow)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hBmax_nn
  have hcard_le : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ Pmax :=
    Finset.single_le_sum (f := fun r ↦ (Fintype.card (OrderedFinpartition r) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))
  calc ∑ c : OrderedFinpartition n,
        |iteratedDeriv c.length edgeCutoff (g t) * ∏ j, iteratedDeriv (c.partSize j) g t|
      ≤ ∑ _c : OrderedFinpartition n, Bmax * (M + M ^ n) := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (Fintype.card (OrderedFinpartition n) : ℝ) * (Bmax * (M + M ^ n)) := by simp
    _ ≤ Pmax * (Bmax * (M + M ^ n)) := by gcongr
    _ = Bmax * Pmax * (M + M ^ n) := by ring

private lemma faaDiBruno_prod_step {m : ℕ} {u v : ℝ → ℝ} {t M A B : ℝ}
    (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu0 : |u t| ≤ 1) (hv0 : |v t| ≤ 1)
    (hu_bd : ∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j u t| ≤ A * (M + M ^ j))
    (hv_bd : ∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j v t| ≤ B * (M + M ^ j)) :
    |(u t) * (v t)| ≤ 1 ∧
      ∀ n ∈ Finset.Icc 1 m, |iteratedDeriv n (fun s ↦ u s * v s) t| ≤
        (A + B + 4 * (2 : ℝ) ^ m * (A * B)) * (M + M ^ n) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [abs_mul]; exact (mul_le_mul hu0 hv0 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
    rw [iteratedDeriv_fun_mul ((hu.of_le (by exact_mod_cast hnm)).contDiffAt (x := t))
      ((hv.of_le (by exact_mod_cast hnm)).contDiffAt (x := t))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, iteratedDeriv_zero, abs_mul]
    have h0 : |u t| * |iteratedDeriv n v t| ≤ B * (M + M ^ n) :=
      (mul_le_mul hu0 (hv_bd n hn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hn_bd : |iteratedDeriv n u t| * |v t| ≤ A * (M + M ^ n) :=
      (mul_le_mul (hu_bd n hn) hv0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hmid : ∑ i ∈ Finset.Ico 1 n,
        |(n.choose i : ℝ)| * |iteratedDeriv i u t| * |iteratedDeriv (n - i) v t| ≤
        4 * (2 : ℝ) ^ m * (A * B) * (M + M ^ n) := by
      have hterm : ∀ i ∈ Finset.Ico 1 n,
          |(n.choose i : ℝ)| * |iteratedDeriv i u t| * |iteratedDeriv (n - i) v t| ≤
            (n.choose i : ℝ) * (4 * (A * B) * (M + M ^ n)) := fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hin : i < n := (Finset.mem_Ico.mp hi).2
        rw [Nat.abs_cast, mul_assoc]
        have hprod_M : (M + M ^ i) * (M + M ^ (n - i)) ≤ 4 * (M + M ^ n) := by
          have h1 := pow_le_add_pow hM (a := 2) (by norm_num) (by omega : 2 ≤ n)
          have h2 := pow_le_add_pow hM (a := n - i + 1) (by omega) (by omega : n - i + 1 ≤ n)
          have h3 := pow_le_add_pow hM (a := i + 1) (by omega) (by omega : i + 1 ≤ n)
          have h4 : M ^ i * M ^ (n - i) ≤ M + M ^ n := by
            rw [← pow_add, show i + (n - i) = n by omega]; exact le_add_of_nonneg_left hM
          rw [pow_two] at h1; rw [pow_succ'] at h2; rw [pow_succ] at h3; nlinarith
        have hmul : |iteratedDeriv i u t| * |iteratedDeriv (n - i) v t| ≤
            4 * (A * B) * (M + M ^ n) :=
          (mul_le_mul (hu_bd i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩))
            (hv_bd (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (abs_nonneg _) (by positivity)).trans <| by
            have := mul_le_mul_of_nonneg_left hprod_M (mul_nonneg hA hB); linarith
        exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hch : ∑ i ∈ Finset.Ico 1 n, (n.choose i : ℝ) ≤ (2 : ℝ) ^ m := by
        calc ∑ i ∈ Finset.Ico 1 n, (n.choose i : ℝ)
            ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega))
                fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hnm
      exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by ring)
    linarith

/-- **General Faà di Bruno bound for `edgeProductTest k (f t)`**: for any `k : ℕ` and any
`m ≥ 1`, there is a constant `C ≥ 0` depending only on `k` and `m` such that whenever all
derivatives of order `1 ≤ j ≤ m` of `f` are bounded by `M ≥ 0` at `t`, the `m`-th derivative of
`edgeProductTest k (f ·)` at `t` is bounded by `C * (M + M ^ m)`. -/
theorem exists_faaDiBruno_bound_edgeProductTest (k m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → Fin k → ℝ), (∀ r : Fin k, ContDiff ℝ m (fun u ↦ f u r)) →
      ∀ (t M : ℝ), 0 ≤ M →
        (∀ r : Fin k, ∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j (fun u ↦ f u r) t| ≤ M) →
        |iteratedDeriv m (fun u ↦ edgeProductTest k (f u)) t| ≤ C * (M + M ^ m) := by
  obtain ⟨K, hK, hsingle⟩ := exists_faaDiBruno_bound_single_edgeCutoff m
  have hfinset : ∀ s : Finset (Fin k), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : ℝ → Fin k → ℝ), (∀ r : Fin k, ContDiff ℝ m (fun u ↦ f u r)) →
        ∀ (t M : ℝ), 0 ≤ M →
          (∀ r : Fin k, ∀ j ∈ Finset.Icc 1 m, |iteratedDeriv j (fun u ↦ f u r) t| ≤ M) →
          |∏ r ∈ s, edgeCutoff (f t r - (r.val : ℝ))| ≤ 1 ∧
          ∀ n ∈ Finset.Icc 1 m,
            |iteratedDeriv n (fun u ↦ ∏ r ∈ s, edgeCutoff (f u r - (r.val : ℝ))) t| ≤
              C * (M + M ^ n) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ ⟨by simp, fun n hn ↦ ?_⟩⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        simp [iteratedDeriv_const_zero (by omega : n ≠ 0)]
    | @insert a s ha ih =>
        obtain ⟨Cs, hCs, hih⟩ := ih
        refine ⟨K + Cs + 4 * (2 : ℝ) ^ m * (K * Cs), by positivity, fun f hf t M hM hbd ↦ ?_⟩
        have hcd_a : ContDiff ℝ m (fun u ↦ edgeCutoff (f u a - (a.val : ℝ))) :=
          (contDiff_edgeCutoff.of_le (by exact_mod_cast le_top)).comp ((hf a).sub contDiff_const)
        have hcd_s : ContDiff ℝ m (fun u ↦ ∏ r ∈ s, edgeCutoff (f u r - (r.val : ℝ))) :=
          contDiff_prod fun r _ ↦
            (contDiff_edgeCutoff.of_le (by exact_mod_cast le_top)).comp ((hf r).sub contDiff_const)
        have ha0 : |edgeCutoff (f t a - (a.val : ℝ))| ≤ 1 := by
          rw [abs_of_nonneg (edgeCutoff_nonneg _)]; exact edgeCutoff_le_one _
        have hbd_shift : ∀ j ∈ Finset.Icc 1 m,
            |iteratedDeriv j (fun u ↦ f u a - (a.val : ℝ)) t| ≤ M := fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [show (fun u ↦ f u a - (a.val : ℝ)) = fun u ↦ (-(a.val : ℝ)) + f u a from
            funext fun u ↦ by ring, iteratedDeriv_const_add (by omega)]
          exact hbd a j hj
        have ha_bd := hsingle (fun u ↦ f u a - (a.val : ℝ)) ((hf a).sub contDiff_const) t M hM
          hbd_shift
        obtain ⟨hs0, hs_bd⟩ := hih f hf t M hM hbd
        simpa only [Finset.prod_insert ha] using
          faaDiBruno_prod_step hcd_a hcd_s hM hK hCs ha0 hs0 ha_bd hs_bd
  obtain ⟨C, hC, h⟩ := hfinset Finset.univ
  exact ⟨C, hC, fun f hf t M hM hbd ↦ (h f hf t M hM hbd).2 m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)⟩

/-! ### Part 2: Poisson-smoothed spectral count and deterministic indicator sandwich -/

/-- Poisson-smoothed eigenvalue count on `[E₁, E₂]` at resolution `η`:
`π⁻¹ ∫_{E₁}^{E₂} Im Tr (A - (E + i η) I)⁻¹ dE`. -/
def smoothedEdgeCount {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  (Real.pi)⁻¹ * ∫ E in E₁..E₂,
    ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im

/-- `smoothedEdgeCount` vanishes on a degenerate interval `[E, E]`. -/
@[simp] theorem smoothedEdgeCount_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E η : ℝ) :
    smoothedEdgeCount A E E η = 0 := by simp [smoothedEdgeCount]

private lemma im_inv_real_sub_complex (lam E η : ℝ) :
    (((lam : ℂ) - ((E : ℂ) + Complex.I * (η : ℂ)))⁻¹).im = η / ((lam - E) ^ 2 + η ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  have h1 : ((lam : ℂ) - ((E : ℂ) + Complex.I * (η : ℂ))).re = lam - E := by simp
  have h2 : ((lam : ℂ) - ((E : ℂ) + Complex.I * (η : ℂ))).im = -η := by simp
  rw [h1, h2]; ring

/-- Spectral formula for the imaginary part of the trace of the Hermitian resolvent at `E + i η`. -/
theorem im_trace_inv_sub_smul_one_eq_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ((A - ((E : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im =
      ∑ j : Fin N, η / ((hA.eigenvalues₀ ⟨j.val, by simp⟩ - E) ^ 2 + η ^ 2) := by
  have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im ≠ 0 := by simpa using hη
  rw [hA.trace_inv_sub_smul_one (hA.notMem_spectrum_of_im_ne_zero hz), Complex.im_sum]
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  let e' : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    { toFun := fun k ↦ ⟨k.val, by simpa using k.isLt⟩
      invFun := fun j ↦ ⟨j.val, by simp⟩
      left_inv := fun k ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have h1 : ∑ j : Fin N, (((hA.eigenvalues j : ℂ) - ((E : ℂ) + Complex.I * (η : ℂ)))⁻¹).im =
      ∑ k : Fin (Fintype.card (Fin N)),
        (((hA.eigenvalues₀ k : ℂ) - ((E : ℂ) + Complex.I * (η : ℂ)))⁻¹).im :=
    Fintype.sum_equiv e _ _ fun j ↦ by simp only [Matrix.IsHermitian.eigenvalues, e]
  exact h1.trans <| Fintype.sum_equiv e' _ _ fun k ↦ by
    simpa [e'] using im_inv_real_sub_complex (hA.eigenvalues₀ k) E η

private lemma integral_poisson_kernel_eq_arctan (lam E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2) =
      Real.arctan ((E₂ - lam) / η) - Real.arctan ((E₁ - lam) / η) := by
  have hderiv : ∀ E ∈ Set.uIcc E₁ E₂,
      HasDerivAt (fun x ↦ Real.arctan ((x - lam) / η)) (η / ((lam - E) ^ 2 + η ^ 2)) E := by
    intro E _
    have h1 : HasDerivAt (fun x ↦ (x - lam) / η) (1 / η) E := by
      simpa only [sub_zero] using ((hasDerivAt_id' E).sub_const lam).div_const η
    have hc : HasDerivAt (fun x ↦ Real.arctan ((x - lam) / η))
        (1 / (1 + ((E - lam) / η) ^ 2) * (1 / η)) E := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan ((E - lam) / η)).comp E h1
    refine hc.congr_deriv ?_
    have hden : (lam - E) ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hη.ne', hden]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable E₁ E₂)

/-- Exact arctangent spectral representation of `smoothedEdgeCount` for Hermitian matrices. -/
theorem smoothedEdgeCount_eq_sum_arctan {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    smoothedEdgeCount A E₁ E₂ η =
      ∑ j : Fin N, (Real.pi)⁻¹ *
        (Real.arctan ((E₂ - hA.eigenvalues₀ ⟨j.val, by simp⟩) / η) -
          Real.arctan ((E₁ - hA.eigenvalues₀ ⟨j.val, by simp⟩) / η)) := by
  rw [smoothedEdgeCount]
  simp_rw [im_trace_inv_sub_smul_one_eq_sum hA _ hη.ne']
  have hint := intervalIntegral.integral_finsetSum (μ := volume) (a := E₁) (b := E₂)
    (s := Finset.univ)
    (f := fun (j : Fin N) (E : ℝ) ↦ η / ((hA.eigenvalues₀ ⟨j.val, by simp⟩ - E) ^ 2 + η ^ 2))
    fun j _ ↦ (continuous_const.div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable E₁ E₂
  rw [hint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_poisson_kernel_eq_arctan _ E₁ E₂ hη]

private lemma poisson_tail_le_of_dist_ge {lam E₁ E₂ E₀ η l : ℝ} (hE : E₁ < E₂) (hη : 0 < η)
    (hl : 0 < l) (hdist : l ≤ |lam - E₀|) (hmono : ∀ E ∈ Set.Icc E₁ E₂, |lam - E₀| ≤ |lam - E|) :
    (Real.pi)⁻¹ * ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2) ≤
      (2 * η * (E₂ - E₁) / (Real.pi * l)) * (l / ((lam - E₀) ^ 2 + l ^ 2)) := by
  have hsq_pos : 0 < (lam - E₀) ^ 2 := by
    rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le hl hdist)
  have hint_le : ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2) ≤ (E₂ - E₁) * (η / (lam - E₀) ^ 2) :=
    (intervalIntegral.integral_mono_on hE.le ((continuous_const.div (by fun_prop)
      fun _ ↦ by positivity).intervalIntegrable E₁ E₂) intervalIntegrable_const fun E hE' ↦
        div_le_div_of_nonneg_left hη.le hsq_pos <| by
          have : (lam - E₀) ^ 2 ≤ (lam - E) ^ 2 := by
            rw [← sq_abs (lam - E₀), ← sq_abs (lam - E)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hmono E hE') 2
          linarith [sq_nonneg η]).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hdom : 1 / (lam - E₀) ^ 2 ≤ 2 / ((lam - E₀) ^ 2 + l ^ 2) := by
    rw [div_le_div_iff₀ hsq_pos (by positivity)]
    have : l ^ 2 ≤ (lam - E₀) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hl.le hdist 2
    linarith
  calc (Real.pi)⁻¹ * ∫ E in E₁..E₂, η / ((lam - E) ^ 2 + η ^ 2)
      ≤ (Real.pi)⁻¹ * ((E₂ - E₁) * (η / (lam - E₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Real.pi)⁻¹ * (E₂ - E₁) * η * (1 / (lam - E₀) ^ 2) := by ring
    _ ≤ (Real.pi)⁻¹ * (E₂ - E₁) * η * (2 / ((lam - E₀) ^ 2 + l ^ 2)) := by gcongr
    _ = (2 * η * (E₂ - E₁) / (Real.pi * l)) * (l / ((lam - E₀) ^ 2 + l ^ 2)) := by
        field_simp [Real.pi_pos.ne', hl.ne']

/-- Deterministic upper bound on `smoothedEdgeCount`: the count of eigenvalues in `(E₁ - l, E₂ + l]`
plus an explicit Poisson tail controlled by `Im Tr G(E₁ + i l) + Im Tr G(E₂ + i l)`. -/
theorem smoothedEdgeCount_le_card_add_tail {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E₁ E₂ η l : ℝ} (hE : E₁ < E₂) (hη : 0 < η) (hl : 0 < l) :
    smoothedEdgeCount A E₁ E₂ η ≤
      ((Finset.univ.filter fun j : Fin N ↦
        E₁ - l < hA.eigenvalues₀ ⟨j.val, by simp⟩ ∧
          hA.eigenvalues₀ ⟨j.val, by simp⟩ ≤ E₂ + l).card : ℝ) +
      (2 * η * (E₂ - E₁) / (Real.pi * l)) *
        (((A - ((E₁ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
          ((A - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im) := by
  let lam : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ ⟨j.val, by simp⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ E₁ - l < lam j ∧ lam j ≤ E₂ + l
  let w : Fin N → ℝ := fun j ↦
    (Real.pi)⁻¹ * (Real.arctan ((E₂ - lam j) / η) - Real.arctan ((E₁ - lam j) / η))
  rw [smoothedEdgeCount_eq_sum_arctan hA E₁ E₂ hη,
    im_trace_inv_sub_smul_one_eq_sum hA E₁ hl.ne',
    im_trace_inv_sub_smul_one_eq_sum hA E₂ hl.ne']
  change ∑ j : Fin N, w j ≤ (S.card : ℝ) +
    (2 * η * (E₂ - E₁) / (Real.pi * l)) *
      ((∑ j : Fin N, l / ((lam j - E₁) ^ 2 + l ^ 2)) +
        ∑ j : Fin N, l / ((lam j - E₂) ^ 2 + l ^ 2))
  rw [← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin N ↦ E₁ - l < lam j ∧ lam j ≤ E₂ + l)]
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ S, w j ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hdiff : Real.arctan ((E₂ - lam j) / η) - Real.arctan ((E₁ - lam j) / η) ≤
                Real.pi := by linarith [Real.arctan_lt_pi_div_two ((E₂ - lam j) / η),
              Real.neg_pi_div_two_lt_arctan ((E₁ - lam j) / η)]
            exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
              (inv_mul_cancel₀ Real.pi_pos.ne')
      _ = (S.card : ℝ) := by simp
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
    have hcases : lam j ≤ E₁ - l ∨ E₂ + l < lam j := by
      by_contra hcon; push Not at hcon; exact (Finset.mem_filter.mp hj).2 hcon
    rw [show w j = (Real.pi)⁻¹ * ∫ E in E₁..E₂, η / ((lam j - E) ^ 2 + η ^ 2) by
      rw [integral_poisson_kernel_eq_arctan (lam j) E₁ E₂ hη]]
    rcases hcases with hleft | hright
    · exact (poisson_tail_le_of_dist_ge hE hη hl (E₀ := E₁)
        (by rw [abs_of_nonpos (by linarith)]; linarith) fun E hE' ↦ by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hE'.1])]; linarith [hE'.1]
        ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    · exact (poisson_tail_le_of_dist_ge hE hη hl (E₀ := E₂)
        (by rw [abs_of_pos (by linarith)]; linarith) fun E hE' ↦ by
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hE'.2])]; linarith [hE'.2]
        ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - Real.arctan t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun t _ ↦ by
        rw [((hasDerivAt_id' t).fun_sub (Real.hasDerivAt_arctan t)).deriv, sub_nonneg]
        exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg t])
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.arctan_zero, sub_zero] at h0; linarith

/-- Deterministic lower bound on `smoothedEdgeCount` in terms of eigenvalues inside
`(E₁ + l, E₂ - l]`. -/
theorem card_mul_le_smoothedEdgeCount {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E₁ E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l) (hwidth : 2 * l < E₂ - E₁) :
    (1 - η / l) *
      ((Finset.univ.filter fun j : Fin N ↦
        E₁ + l < hA.eigenvalues₀ ⟨j.val, by simp⟩ ∧
          hA.eigenvalues₀ ⟨j.val, by simp⟩ ≤ E₂ - l).card : ℝ) ≤
      smoothedEdgeCount A E₁ E₂ η := by
  let lam : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ ⟨j.val, by simp⟩
  let T : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ E₁ + l < lam j ∧ lam j ≤ E₂ - l
  rw [smoothedEdgeCount_eq_sum_arctan hA E₁ E₂ hη]
  have hnonneg : ∀ j : Fin N, 0 ≤ (Real.pi)⁻¹ *
      (Real.arctan ((E₂ - lam j) / η) - Real.arctan ((E₁ - lam j) / η)) := fun j ↦
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (sub_nonneg.mpr <|
      Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (by linarith) hη.le))
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := T) hnonneg)
  rw [show (1 - η / l) * (T.card : ℝ) = ∑ _j ∈ T, (1 - η / l) by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hj).2
  have h1 : Real.arctan (l / η) ≤ Real.arctan ((E₂ - lam j) / η) :=
    Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (by linarith) hη.le)
  have h2 : Real.arctan (l / η) ≤ -Real.arctan ((E₁ - lam j) / η) := by
    rw [← Real.arctan_neg, show -((E₁ - lam j) / η) = (lam j - E₁) / η by ring]
    exact Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (by linarith) hη.le)
  have hinv : Real.arctan (l / η) = Real.pi / 2 - Real.arctan (η / l) := by
    rw [show l / η = (η / l)⁻¹ by rw [inv_div]]; exact Real.arctan_inv_of_pos (div_pos hη hl)
  have hdiff : Real.pi - 2 * (η / l) ≤
      Real.arctan ((E₂ - lam j) / η) - Real.arctan ((E₁ - lam j) / η) := by
    linarith [arctan_le_self_of_nonneg (div_pos hη hl).le]
  have hpi2 := mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
    (div_pos hη hl).le
  calc 1 - η / l ≤ 1 - (2 / Real.pi) * (η / l) := by linarith
    _ = (Real.pi)⁻¹ * (Real.pi - 2 * (η / l)) := by field_simp [Real.pi_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)

/-- Good event for the deterministic smoothed-to-sharp edge indicator sandwich at parameters
`(E₁, E₂, η, l)`: the largest eigenvalue lies below `E₂ - l` and all `k` Poisson tail terms are
at most `1 / 4`. -/
def EdgeSandwichGoodEvent {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (hN : 1 ≤ N) (E₁ : Fin k → ℝ) (E₂ η l : ℝ) : Prop :=
  hA.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ E₂ - l ∧
    ∀ r : Fin k,
      (2 * η * (E₂ - E₁ r) / (Real.pi * l)) *
        (((A - ((E₁ r : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
          ((A - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im) ≤ 1 / 4

private lemma card_filter_fin_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < m).card = m := by
  let emb : Fin m ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
      fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have himg : (Finset.univ.filter fun j : Fin N ↦ j.val < m) =
      (Finset.univ : Finset (Fin m)).map emb := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, by ext; rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
  rw [himg, Finset.card_map, Finset.card_fin]

/-- **Deterministic smoothed-to-sharp edge indicator sandwich**: whenever `EdgeSandwichGoodEvent`
holds, the smooth observable `edgeProductTest k (fun r ↦ smoothedEdgeCount A (E₁ r) E₂ η)` is
sandwiched between the sharp `k`-point edge gap indicators at `E₁ - l` and `E₁ + l`. -/
theorem edgeProductTest_smoothedEdgeCount_sandwich {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E₁ : Fin k → ℝ} {E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l)
    (hwidth : ∀ r : Fin k, 2 * l < E₂ - E₁ r)
    (hratio : (k : ℝ) * (η / l) ≤ 1 / 4)
    (hmax : hA.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ E₂ - l)
    (htail : ∀ r : Fin k,
      (2 * η * (E₂ - E₁ r) / (Real.pi * l)) *
        (((A - ((E₁ r : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
          ((A - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im) ≤ 1 / 4) :
    (if ∀ r : Fin k, hA.eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r - l then (1 : ℝ) else 0) ≤
      edgeProductTest k (fun r ↦ smoothedEdgeCount A (E₁ r) E₂ η) ∧
    edgeProductTest k (fun r ↦ smoothedEdgeCount A (E₁ r) E₂ η) ≤
      (if ∀ r : Fin k, hA.eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r + l then (1 : ℝ) else 0) := by
  let lam : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ ⟨j.val, by simp⟩
  have hanti : ∀ i j : Fin N, i.val ≤ j.val → lam j ≤ lam i := fun i j hij ↦
    hA.eigenvalues₀_antitone (show (⟨i.val, by simp⟩ : Fin (Fintype.card (Fin N))) ≤
      ⟨j.val, by simp⟩ from hij)
  constructor
  · split_ifs with hlo
    · refine le_of_eq (edgeProductTest_eq_one_of_le fun r ↦ ?_).symm
      have hup := smoothedEdgeCount_le_card_add_tail hA (by linarith [hwidth r] : E₁ r < E₂) hη hl
      have hcard_le : ((Finset.univ.filter fun j : Fin N ↦
          E₁ r - l < lam j ∧ lam j ≤ E₂ + l).card : ℝ) ≤ (r.val : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun j hj ↦ by
          rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; linarith [hanti ⟨r.val, by omega⟩ j (not_lt.mp hge), hj.2.1, hlo r]
          ).trans_eq (card_filter_fin_lt (by omega))
      linarith [hup, htail r]
    · exact edgeProductTest_nonneg k _
  · split_ifs with hhi
    · exact edgeProductTest_le_one k _
    · push Not at hhi; obtain ⟨r, hr⟩ := hhi
      refine le_of_eq (edgeProductTest_eq_zero_of_ge ⟨r, ?_⟩)
      have hlow := card_mul_le_smoothedEdgeCount hA hη hl (hwidth r)
      have hcard_ge : (r.val + 1 : ℝ) ≤ ((Finset.univ.filter fun j : Fin N ↦
          E₁ r + l < lam j ∧ lam j ≤ E₂ - l).card : ℝ) := by
        exact_mod_cast (card_filter_fin_lt (by omega)).symm.trans_le
          (Finset.card_le_card fun j hj ↦ by
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _,
              hr.trans_le (hanti j ⟨r.val, by omega⟩ (Nat.lt_succ_iff.mp hj.2)),
              (hanti ⟨0, by omega⟩ j (Nat.zero_le _)).trans hmax⟩)
      have h1sub_nn : 0 ≤ 1 - η / l := by
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (1 : ℝ) ≤ k) (div_pos hη hl).le
        linarith
      have hr_err : (r.val + 1 : ℝ) * (η / l) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt r.isLt : (r.val + 1 : ℝ) ≤ k) (div_pos hη hl).le).trans
        hratio
      linarith [mul_le_mul_of_nonneg_left hcard_ge h1sub_nn]

/-! ### Part 3: Differentiation under the integral and measurability of `smoothedEdgeCount` -/

section PerturbedDerivs

open scoped Matrix.Norms.L2Operator

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexBridge (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma coe_smul_matrix_eq_real_smul {N : ℕ} (t : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) :
    (t : ℂ) • B = t • B := by ext i j; simp [Complex.real_smul]

private lemma isHermitian_add_real_smul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (A + t • B).IsHermitian :=
  hA.add <| by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.eq]

private lemma contDiff_infty_of_differentiable_iteratedDeriv {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f)) : ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty]
  have haux : ∀ n : ℕ, ∀ g : ℝ → ℝ, (∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g)) →
      ContDiff ℝ (n : ℕ) g := by
    intro n; induction n with
    | zero => intro g hg
              exact contDiff_zero.mpr (by simpa [iteratedDeriv_zero] using (hg 0).continuous)
    | succ n ih =>
        intro g hg; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨by simpa [iteratedDeriv_zero] using hg 0, by simp,
          ih (deriv g) fun k ↦ by simpa [iteratedDeriv_succ'] using hg (k + 1)⟩
  exact fun n ↦ haux n f hf

private lemma continuous_resolvent_E {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η : ℝ} (hη : 0 < η) :
    Continuous (fun E : ℝ ↦
      (A - ((E : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) := by
  rw [continuous_iff_continuousAt]; intro E
  have hz : RCLike.im ((E : ℂ) + Complex.I * (η : ℂ)) ≠ 0 := by simpa using hη.ne'
  obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  let lin : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun x ↦ A - ((x : ℂ) + Complex.I * (η : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hlin : Continuous lin :=
    continuous_const.sub <| (Complex.continuous_ofReal.add continuous_const).smul continuous_const
  have hinv : ContinuousAt Ring.inverse (lin E) := by
    simpa only [lin, ← hu] using (contDiffAt_ringInverse ℝ u (n := (0 : ℕ))).continuousAt
  have heq : (Ring.inverse ∘ lin) = fun x : ℝ ↦ (lin x)⁻¹ :=
    funext fun x ↦ (Matrix.nonsing_inv_eq_ringInverse _).symm
  exact heq ▸ hinv.comp hlin.continuousAt

private lemma hasDerivAt_integral_iteratedDeriv_trace_im {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (m : ℕ) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ E in E₁..E₂, (iteratedDeriv m (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) t).im)
      (∫ E in E₁..E₂, (iteratedDeriv (m + 1) (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) t₀).im) t₀ := by
  let R : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun t E ↦ (A + t • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹
  let F : ℕ → ℝ → ℝ → ℝ := fun k t E ↦ (iteratedDeriv k (fun s : ℝ ↦ (R s E).trace) t).im
  have hF_eq : ∀ k t E, F k t E =
      (((-1 : ℂ) ^ k * (k.factorial : ℂ)) * (R t E * (B * R t E) ^ k).trace).im := fun k t E ↦ by
    have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im ≠ 0 := by simpa using hη.ne'
    simp only [F, R]; rw [iteratedDeriv_resolvent_trace hA hB hz k t, Matrix.perturbedResolvent_def]
  have hF_cont : ∀ k t, Continuous (F k t) := fun k t ↦ by
    have hR : Continuous (R t) := continuous_resolvent_E (isHermitian_add_real_smul hA hB t) hη
    have htr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.trace) :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.continuous
    rw [funext (hF_eq k t)]
    exact Complex.continuous_im.comp <| continuous_const.mul <| htr.comp <|
      hR.mul ((continuous_const.mul hR).pow k)
  have hF_bd : ∀ k t E, ‖F k t E‖ ≤ (N : ℝ) * ((k.factorial : ℝ) * ‖B‖ ^ k * η⁻¹ ^ (k + 1)) := by
    intro k t E
    have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im ≠ 0 := by simpa using hη.ne'
    have htr_le : ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M.trace‖ ≤ (N : ℝ) * ‖M‖ := fun M ↦ by
      simp only [Matrix.trace, Matrix.diag]
      exact (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm M i i).trans_eq (by simp)
    have hpert := Matrix.norm_iteratedDeriv_perturbedResolvent_le hA hB hz k t
    rw [Matrix.iteratedDeriv_perturbedResolvent hA hB hz k t, Matrix.perturbedResolvent_def,
      show |((E : ℂ) + Complex.I * (η : ℂ)).im| = η by simp [abs_of_pos hη]] at hpert
    rw [hF_eq k t E, Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    calc ‖((-1 : ℂ) ^ k * (k.factorial : ℂ)) * (R t E * (B * R t E) ^ k).trace‖
        = ‖(((-1 : ℂ) ^ k * (k.factorial : ℂ)) • (R t E * (B * R t E) ^ k)).trace‖ := by
          rw [Matrix.trace_smul, smul_eq_mul]
      _ ≤ (N : ℝ) * ‖((-1 : ℂ) ^ k * (k.factorial : ℂ)) • (R t E * (B * R t E) ^ k)‖ := htr_le _
      _ ≤ (N : ℝ) * ((k.factorial : ℝ) * ‖B‖ ^ k * η⁻¹ ^ (k + 1)) := by gcongr
  have hF_deriv : ∀ E t, HasDerivAt (fun s ↦ F m s E) (F (m + 1) t E) t := fun E t ↦ by
    have hz : ((E : ℂ) + Complex.I * (η : ℂ)).im ≠ 0 := by simpa using hη.ne'
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (R s E).trace) := by
      have hcomp : (trCLM ∘ Matrix.perturbedResolvent A B ((E : ℂ) + Complex.I * (η : ℂ))) =
          fun s : ℝ ↦ (R s E).trace := funext fun s ↦ by
        simp [trCLM, Matrix.perturbedResolvent_def, R]
      exact hcomp ▸ trCLM.contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB hz)
    have hcd_m : ContDiff ℝ (1 : ℕ) (iteratedDeriv m fun s : ℝ ↦ (R s E).trace) := by
      rw [iteratedDeriv_eq_iterate]
      have hle : (((1 + m : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      exact (hcd.of_le hle).iterate_deriv' (1 : ℕ) m
    have hstep := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hcd_m.differentiable (by norm_num) t).hasDerivAt
    simpa only [F, Function.comp_def, Complex.imCLM_apply, iteratedDeriv_succ] using hstep
  simpa only [F, R, coe_smul_matrix_eq_real_smul] using
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F m)
      (F' := F (m + 1)) (s := Set.univ) (bound := fun _ ↦
        (N : ℝ) * (((m + 1).factorial : ℝ) * ‖B‖ ^ (m + 1) * η⁻¹ ^ (m + 2)))
      Filter.univ_mem (Filter.Eventually.of_forall fun x ↦ (hF_cont m x).aestronglyMeasurable)
      ((hF_cont m t₀).intervalIntegrable E₁ E₂) (hF_cont (m + 1) t₀).aestronglyMeasurable
      (ae_of_all _ fun E _ t _ ↦ hF_bd (m + 1) t E) intervalIntegrable_const
      (ae_of_all _ fun E _ t _ ↦ hF_deriv E t)).2

/-- Exact `m`-th derivative of `t ↦ smoothedEdgeCount (A + t • B) E₁ E₂ η` at any `t : ℝ`,
obtained by differentiating under the interval integral. -/
theorem iteratedDeriv_smoothedEdgeCount_add_smul {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ smoothedEdgeCount (A + (s : ℂ) • B) E₁ E₂ η) t =
      (Real.pi)⁻¹ * ∫ E in E₁..E₂, (iteratedDeriv m (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) t).im := by
  have hI : ∀ k t, iteratedDeriv k (fun s : ℝ ↦ ∫ E in E₁..E₂,
      ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
        (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im) t =
      ∫ E in E₁..E₂, (iteratedDeriv k (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) t).im := by
    intro k; induction k with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ k ih => intro x; rw [iteratedDeriv_succ, funext ih]
                   exact (hasDerivAt_integral_iteratedDeriv_trace_im hA hB E₁ E₂ hη k x).deriv
  unfold smoothedEdgeCount; rw [iteratedDeriv_const_mul_field, hI m t]

/-- Exact `m`-th derivative of `t ↦ smoothedEdgeCount (A + t • B) E₁ E₂ η` at `t = 0`. -/
theorem iteratedDeriv_smoothedEdgeCount_add_smul_zero {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ ↦ smoothedEdgeCount (A + (s : ℂ) • B) E₁ E₂ η) 0 =
      (Real.pi)⁻¹ * ∫ E in E₁..E₂, (iteratedDeriv m (fun s : ℝ ↦
        ((A + (s : ℂ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace)) 0).im :=
  iteratedDeriv_smoothedEdgeCount_add_smul hA hB E₁ E₂ hη m 0

/-- Smoothness (`C^∞`) of `t ↦ smoothedEdgeCount (A + t • B) E₁ E₂ η` for Hermitian `A, B` and
`η > 0`. -/
theorem contDiff_smoothedEdgeCount_add_smul {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ smoothedEdgeCount (A + (t : ℂ) • B) E₁ E₂ η) := by
  refine contDiff_infty_of_differentiable_iteratedDeriv fun m t ↦ ?_
  rw [funext (iteratedDeriv_smoothedEdgeCount_add_smul hA hB E₁ E₂ hη m)]
  exact ((hasDerivAt_integral_iteratedDeriv_trace_im hA hB E₁ E₂ hη m t).const_mul
    (Real.pi)⁻¹).differentiableAt

end PerturbedDerivs

private lemma measurable_hermitian_subtype {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) :
    Measurable (fun ω ↦ (⟨H ω, hH ω⟩ : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian})) :=
  (Matrix.measurable_iff.mpr hmeas).subtype_mk

private lemma measurable_eigenvalues₀_apply_bridge {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (k : Fin (Fintype.card (Fin N))) :
    Measurable fun ω ↦ (hH ω).eigenvalues₀ k := by
  have h1 : Measurable ((fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      A.2.eigenvalues₀ k) ∘ fun ω ↦ ⟨H ω, hH ω⟩) :=
    ((measurable_pi_apply k).comp Matrix.measurable_eigenvalues₀).comp
      (measurable_hermitian_subtype hH hmeas)
  simpa only [Function.comp_def] using h1

/-- `A ↦ smoothedEdgeCount A.1 E₁ E₂ η` is continuous on the subtype of Hermitian `N × N`
matrices for `η > 0`. -/
theorem continuous_smoothedEdgeCount_hermitian {N : ℕ} (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      smoothedEdgeCount A.1 E₁ E₂ η) := by
  have heq : (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      smoothedEdgeCount A.1 E₁ E₂ η) = fun A ↦ ∑ j : Fin N, (Real.pi)⁻¹ *
        (Real.arctan ((E₂ - A.2.eigenvalues₀ ⟨j.val, by simp⟩) / η) -
          Real.arctan ((E₁ - A.2.eigenvalues₀ ⟨j.val, by simp⟩) / η)) :=
    funext fun A ↦ smoothedEdgeCount_eq_sum_arctan A.2 E₁ E₂ hη
  rw [heq]; refine continuous_finsetSum _ fun j _ ↦ ?_
  have hlam : Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      A.2.eigenvalues₀ ⟨j.val, by simp⟩) := by
    simpa only [Function.comp_def] using
      (continuous_apply ⟨j.val, by simp⟩).comp Matrix.continuous_eigenvalues₀
  exact continuous_const.mul <|
    (Real.continuous_arctan.comp ((continuous_const.sub hlam).div_const η)).sub
      (Real.continuous_arctan.comp ((continuous_const.sub hlam).div_const η))

/-- Measurability of `ω ↦ smoothedEdgeCount (H ω) E₁ E₂ η` for a measurable Hermitian random
matrix `H`. -/
theorem measurable_smoothedEdgeCount {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω ↦ smoothedEdgeCount (H ω) E₁ E₂ η := by
  simpa only [Function.comp_def] using
    (continuous_smoothedEdgeCount_hermitian E₁ E₂ hη).measurable.comp
      (measurable_hermitian_subtype hH hmeas)

/-- Measurability of the `k`-variate smoothed edge observable
`ω ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)`. -/
theorem measurable_edgeProductTest_smoothedEdgeCount {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E₁ : Fin k → ℝ) (E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η) :=
  (contDiff_edgeProductTest k).continuous.measurable.comp <|
    measurable_pi_iff.mpr fun r ↦ measurable_smoothedEdgeCount hH hmeas (E₁ r) E₂ hη

/-- Integrability of `ω ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)` on any
finite measure space (since it is measurable and bounded in `[0, 1]`). -/
theorem integrable_edgeProductTest_smoothedEdgeCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N k : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E₁ : Fin k → ℝ) (E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun ω ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)) μ :=
  Integrable.of_bound
    (measurable_edgeProductTest_smoothedEdgeCount hH hmeas E₁ E₂ hη).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (edgeProductTest_nonneg k _)]
      exact edgeProductTest_le_one k _)

/-! ### Part 4: Probabilistic sandwich and transfer to `jointEdgeGapProb` -/

private lemma measurable_im_trace_inv {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (E : ℝ) {l : ℝ} (hl : l ≠ 0) :
    Measurable fun ω ↦
      ((H ω - ((E : ℂ) + Complex.I * (l : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im := by
  rw [show (fun ω ↦
      ((H ω - ((E : ℂ) + Complex.I * (l : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im) =
      fun ω ↦ ∑ j : Fin N, l / (((hH ω).eigenvalues₀ ⟨j.val, by simp⟩ - E) ^ 2 + l ^ 2) from
    funext fun ω ↦ im_trace_inv_sub_smul_one_eq_sum (hH ω) E hl]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hlam := measurable_eigenvalues₀_apply_bridge hH hmeas ⟨j.val, by simp⟩
  exact measurable_const.div (((hlam.sub measurable_const).pow_const 2).add measurable_const)

private lemma measurableSet_edgeSandwichGoodEvent {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E₁ : Fin k → ℝ) (E₂ η : ℝ) {l : ℝ} (hl : l ≠ 0) :
    MeasurableSet {ω | EdgeSandwichGoodEvent (H ω) (hH ω) hN E₁ E₂ η l} := by
  let tail : Ω → Fin k → ℝ := fun ω r ↦ (2 * η * (E₂ - E₁ r) / (Real.pi * l)) *
    (((H ω - ((E₁ r : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
      ((H ω - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im)
  have hm0 : MeasurableSet {ω | (hH ω).eigenvalues₀ ⟨0, by simp; omega⟩ ≤ E₂ - l} :=
    measurableSet_le (measurable_eigenvalues₀_apply_bridge hH hmeas ⟨0, by simp; omega⟩)
      measurable_const
  have hmt : MeasurableSet {ω | ∀ r : Fin k, tail ω r ≤ 1 / 4} := by
    rw [show {ω | ∀ r : Fin k, tail ω r ≤ 1 / 4} = ⋂ r : Fin k, {ω | tail ω r ≤ 1 / 4} by
      ext ω; simp]
    exact MeasurableSet.iInter fun r ↦ measurableSet_le (measurable_const.mul
      ((measurable_im_trace_inv hH hmeas (E₁ r) hl).add
        (measurable_im_trace_inv hH hmeas E₂ hl))) measurable_const
  exact hm0.inter hmt

/-- **Finite-`N` probabilistic sandwich**: on any probability space, the expectation of
`edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)` is sandwiched between the sharp
`k`-point probabilities at `E₁ - l` and `E₁ + l` up to the complement probability of
`EdgeSandwichGoodEvent`. -/
theorem probabilistic_edgeProductTest_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E₁ : Fin k → ℝ} {E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l)
    (hwidth : ∀ r : Fin k, 2 * l < E₂ - E₁ r) (hratio : (k : ℝ) * (η / l) ≤ 1 / 4) :
    μ.real {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r - l} ≤
      (∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η) ∂μ) +
        μ.real {ω | EdgeSandwichGoodEvent (H ω) (hH ω) (by omega) E₁ E₂ η l}ᶜ ∧
    (∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η) ∂μ) ≤
      μ.real {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r + l} +
        μ.real {ω | EdgeSandwichGoodEvent (H ω) (hH ω) (by omega) E₁ E₂ η l}ᶜ := by
  let A_lo : Set Ω := {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r - l}
  let A_hi : Set Ω := {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r + l}
  let G : Set Ω := {ω | EdgeSandwichGoodEvent (H ω) (hH ω) (by omega) E₁ E₂ η l}
  let F : Ω → ℝ := fun ω ↦ edgeProductTest k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)
  have hm_ev : ∀ c : Fin k → ℝ,
      MeasurableSet {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ c r} :=
    fun c ↦ by
      rw [show {ω | ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ c r} =
          ⋂ r : Fin k, {ω | (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ c r} by ext ω; simp]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_le (measurable_eigenvalues₀_apply_bridge hH hmeas ⟨r.val, by simp; omega⟩)
          measurable_const
  have hm_lo : MeasurableSet A_lo := hm_ev fun r ↦ E₁ r - l
  have hm_hi : MeasurableSet A_hi := hm_ev fun r ↦ E₁ r + l
  have hm_Gc : MeasurableSet Gᶜ :=
    (measurableSet_edgeSandwichGoodEvent (by omega) hH hmeas E₁ E₂ η hl.ne').compl
  have hint_F : Integrable F μ := integrable_edgeProductTest_smoothedEdgeCount hH hmeas E₁ E₂ hη
  have hint_ind : ∀ {S : Set Ω}, MeasurableSet S → Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    fun hS ↦ (integrable_const (1 : ℝ)).indicator hS
  have hpt : ∀ ω : Ω, A_lo.indicator (1 : Ω → ℝ) ω ≤ F ω + Gᶜ.indicator (1 : Ω → ℝ) ω ∧
      F ω ≤ A_hi.indicator (1 : Ω → ℝ) ω + Gᶜ.indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    by_cases hG : ω ∈ G
    · obtain ⟨h1, h2⟩ := edgeProductTest_smoothedEdgeCount_sandwich hk hkN (hH ω) hη hl hwidth
        hratio hG.1 hG.2
      rw [Set.indicator_of_notMem (by simp [hG] : ω ∉ Gᶜ), add_zero, add_zero]
      constructor
      · by_cases hlo : ω ∈ A_lo
        · have hlo' : ∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r - l := hlo
          rw [Set.indicator_of_mem hlo, Pi.one_apply]; simpa [F, hlo'] using h1
        · rw [Set.indicator_of_notMem hlo]; exact edgeProductTest_nonneg k _
      · by_cases hhi : ω ∈ A_hi
        · rw [Set.indicator_of_mem hhi, Pi.one_apply]; exact edgeProductTest_le_one k _
        · have hhi' : ¬∀ r : Fin k, (hH ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤ E₁ r + l := hhi
          rw [Set.indicator_of_notMem hhi]; simpa [F, hhi'] using h2
    · rw [Set.indicator_of_mem (s := Gᶜ) hG, Pi.one_apply]
      have hlo_le : A_lo.indicator (1 : Ω → ℝ) ω ≤ 1 := by by_cases h : ω ∈ A_lo <;> simp [h]
      have hhi_nn : 0 ≤ A_hi.indicator (1 : Ω → ℝ) ω :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      exact ⟨by linarith [edgeProductTest_nonneg k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)],
        by linarith [edgeProductTest_le_one k (fun r ↦ smoothedEdgeCount (H ω) (E₁ r) E₂ η)]⟩
  have h1 : ∫ ω, A_lo.indicator (1 : Ω → ℝ) ω ∂μ ≤ ∫ ω, F ω + Gᶜ.indicator (1 : Ω → ℝ) ω ∂μ :=
    integral_mono (hint_ind hm_lo) (hint_F.add (hint_ind hm_Gc)) fun ω ↦ (hpt ω).1
  have h2 : ∫ ω, F ω ∂μ ≤ ∫ ω, A_hi.indicator (1 : Ω → ℝ) ω + Gᶜ.indicator (1 : Ω → ℝ) ω ∂μ :=
    integral_mono hint_F ((hint_ind hm_hi).add (hint_ind hm_Gc)) fun ω ↦ (hpt ω).2
  rw [integral_add hint_F (hint_ind hm_Gc), integral_indicator_one hm_lo,
    integral_indicator_one hm_Gc] at h1
  rw [integral_add (hint_ind hm_hi) (hint_ind hm_Gc), integral_indicator_one hm_hi,
    integral_indicator_one hm_Gc] at h2
  exact ⟨h1, h2⟩

/-- Raw `k`-point upper-edge eigenvalue gap probability in terms of `eigenvalues₀`.
For all `n ≥ k`, this agrees identically with `jointEdgeGapProb P H hH s n`. -/
def edgeEigGapProb {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {k : ℕ} (s : Fin k → ℝ) (n : ℕ) : ℝ :=
  (P (n + 1)).real {ω | ∀ r : Fin k, ∀ hr : r.val < Fintype.card (Fin (n + 1)),
    ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
      ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, hr⟩ - 2) ≤ s r}

/-- Definitional expansion of `edgeEigGapProb`. -/
theorem edgeEigGapProb_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    edgeEigGapProb P H hH s n =
      (P (n + 1)).real {ω | ∀ r : Fin k, ∀ hr : r.val < Fintype.card (Fin (n + 1)),
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, hr⟩ - 2) ≤ s r} := by rfl

private lemma edgeEigGapProb_eq_eigenvalues₀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {k : ℕ} (s : Fin k → ℝ) {n : ℕ}
    (hn : k ≤ n + 1) :
    edgeEigGapProb P H hH s n = (P (n + 1)).real {ω | ∀ r : Fin k,
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, by simp; omega⟩ ≤
        2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r} := by
  rw [edgeEigGapProb_def]; refine congrArg (P (n + 1)).real (Set.ext fun ω ↦ ?_)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hinv : ((n + 1 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  simp only [Set.mem_ofPred_eq]; refine forall_congr' fun r ↦ ?_
  have hr : r.val < Fintype.card (Fin (n + 1)) := by simp; omega
  refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (h hr) (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hinv] at h1; linarith
  · have h2 := mul_le_mul_of_nonneg_left (by linarith :
      (hH (n + 1) (Nat.succ_pos n) ω).eigenvalues₀ ⟨r.val, hr⟩ - 2 ≤
        (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * s r) hpos.le
    rwa [← mul_assoc, ← hinv, mul_inv_cancel₀ hpos.ne', one_mul] at h2

private lemma edgeEigGapProb_mono {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian)
    {k : ℕ} {s₁ s₂ : Fin k → ℝ} (hs : ∀ r, s₁ r ≤ s₂ r) (n : ℕ) :
    edgeEigGapProb P H hH s₁ n ≤ edgeEigGapProb P H hH s₂ n := by
  rw [edgeEigGapProb_def, edgeEigGapProb_def]
  exact measureReal_mono fun _ hω r hr ↦ (hω r hr).trans (hs r)

/-- Smoothed edge comparison hypothesis between two random Hermitian ensembles at level `s`:
for every `δ > 0`, there exist scales `(E₂, η)` with vanishing bad-event probabilities and
matching expectations of `edgeProductTest k (smoothedEdgeCount ·)` at `s ± δ`. -/
abbrev SmoothedEdgeComparisonHyp
    {ΩP ΩQ : ℕ → Type*} [∀ N, MeasurableSpace (ΩP N)] [∀ N, MeasurableSpace (ΩQ N)]
    (P : ∀ N, Measure (ΩP N)) (H : ∀ N, ΩP N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian)
    (Q : ∀ N, Measure (ΩQ N)) (W : ∀ N, ΩQ N → Matrix (Fin N) (Fin N) ℂ)
    (hW : ∀ N, 1 ≤ N → ∀ ω, (W N ω).IsHermitian)
    {k : ℕ} (s : Fin k → ℝ) : Prop :=
  ∀ δ > 0, ∃ E₂ η : ℕ → ℝ,
    (∀ᶠ n : ℕ in atTop, 0 < η n) ∧
    (∀ᶠ n : ℕ in atTop,
      let l : ℝ := (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ
      (k : ℝ) * (η n / l) ≤ 1 / 4 ∧
      (∀ r : Fin k, 2 * l < E₂ n - (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * (s r + δ))) ∧
      (∀ r : Fin k, 2 * l < E₂ n - (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * (s r - δ)))) ∧
    (∀ t : Fin k → ℝ, (t = (fun r ↦ s r + δ) ∨ t = (fun r ↦ s r - δ)) →
      Tendsto (fun n ↦ (P (n + 1)).real
        {ω | EdgeSandwichGoodEvent (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
          (Nat.succ_pos n) (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (E₂ n) (η n) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (Q (n + 1)).real
        {ω | EdgeSandwichGoodEvent (W (n + 1) ω) (hW (n + 1) (Nat.succ_pos n) ω)
          (Nat.succ_pos n) (fun r ↦ 2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (E₂ n) (η n) ((n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * δ)}ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (H (n + 1) ω)
          (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r) (E₂ n) (η n)) ∂P (n + 1)) -
        (∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount (W (n + 1) ω)
          (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r) (E₂ n) (η n)) ∂Q (n + 1)))
        atTop (𝓝 0))

/-- **Probabilistic comparison transfer (difference form)**: if two Hermitian random matrix
ensembles satisfy `SmoothedEdgeComparisonHyp` at `s` and the reference ensemble's
`edgeEigGapProb` is uniformly continuous at `s`, then their sharp `edgeEigGapProb`
differences converge to `0`. -/
theorem tendsto_edgeEigGapProb_sub_of_smoothed_comparison
    {ΩP ΩQ : ℕ → Type*} [∀ N, MeasurableSpace (ΩP N)] [∀ N, MeasurableSpace (ΩQ N)]
    (P : ∀ N, Measure (ΩP N)) [∀ N, IsProbabilityMeasure (P N)]
    (H : ∀ N, ΩP N → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N i j, Measurable (fun ω ↦ H N ω i j))
    (Q : ∀ N, Measure (ΩQ N)) [∀ N, IsProbabilityMeasure (Q N)]
    (W : ∀ N, ΩQ N → Matrix (Fin N) (Fin N) ℂ) (hW : ∀ N, 1 ≤ N → ∀ ω, (W N ω).IsHermitian)
    (hW_meas : ∀ N i j, Measurable (fun ω ↦ W N ω i j))
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ)
    (hQ_anti : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      edgeEigGapProb Q W hW (fun r ↦ s r + 2 * δ) n -
        edgeEigGapProb Q W hW (fun r ↦ s r - 2 * δ) n ≤ ε)
    (hsmooth : SmoothedEdgeComparisonHyp P H hH Q W hW s) :
    Tendsto (fun n ↦ edgeEigGapProb P H hH s n - edgeEigGapProb Q W hW s n)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hanti⟩ := hQ_anti (ε / 2) (by linarith)
  obtain ⟨E₂, η, hη_pos, hparams, hcomp⟩ := hsmooth δ hδ
  obtain ⟨hGP_p, hGQ_p, hdiff_p⟩ := hcomp (fun r ↦ s r + δ) (Or.inl rfl)
  obtain ⟨hGP_m, hGQ_m, hdiff_m⟩ := hcomp (fun r ↦ s r - δ) (Or.inr rfl)
  have hsmall : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ n in atTop, |f n| < ε / 6 := fun hf ↦
    Filter.eventually_atTop.mpr (((Metric.tendsto_atTop.mp hf) (ε / 6) (by linarith)).imp
      fun N hN n hn ↦ by simpa [Real.dist_eq] using hN n hn)
  have hev := (((((((hanti.and hη_pos).and hparams).and (Filter.eventually_atTop.mpr
    ⟨k, fun n hn ↦ (show k ≤ n + 1 by omega)⟩)).and
    ((hsmall hGP_p).and (hsmall hGQ_p))).and (hsmall hdiff_p)).and
    ((hsmall hGP_m).and (hsmall hGQ_m))).and (hsmall hdiff_m))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨hQ_gap, hη⟩, hrat, hwp, hwm⟩, hkn⟩, hgp, hgq⟩, hdp⟩, hgm, hgqm⟩, hdm⟩ := hN₀ n hn
  set sc : ℝ := (n + 1 : ℝ) ^ (-(2 : ℝ) / 3)
  set l : ℝ := sc * δ
  have hl : 0 < l := mul_pos (by positivity) hδ
  have hP_p := (probabilistic_edgeProductTest_sandwich (μ := P (n + 1)) hk hkn
    (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1)) hη hl hwp hrat).1
  have hQ_p := (probabilistic_edgeProductTest_sandwich (μ := Q (n + 1)) hk hkn
    (hW (n + 1) (Nat.succ_pos n)) (hW_meas (n + 1)) hη hl hwp hrat).2
  have hQ_m := (probabilistic_edgeProductTest_sandwich (μ := Q (n + 1)) hk hkn
    (hW (n + 1) (Nat.succ_pos n)) (hW_meas (n + 1)) hη hl hwm hrat).1
  have hP_m := (probabilistic_edgeProductTest_sandwich (μ := P (n + 1)) hk hkn
    (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1)) hη hl hwm hrat).2
  simp_rw [show ∀ r : Fin k, 2 + sc * (s r + δ) - l = 2 + sc * s r from fun r ↦ by
    simp only [l]; ring] at hP_p
  simp_rw [show ∀ r : Fin k, 2 + sc * (s r + δ) + l = 2 + sc * (s r + 2 * δ) from fun r ↦ by
    simp only [l]; ring] at hQ_p
  simp_rw [show ∀ r : Fin k, 2 + sc * (s r - δ) - l = 2 + sc * (s r - 2 * δ) from fun r ↦ by
    simp only [l]; ring] at hQ_m
  simp_rw [show ∀ r : Fin k, 2 + sc * (s r - δ) + l = 2 + sc * s r from fun r ↦ by
    simp only [l]; ring] at hP_m
  rw [← edgeEigGapProb_eq_eigenvalues₀ P H hH s hkn] at hP_p hP_m
  rw [← edgeEigGapProb_eq_eigenvalues₀ Q W hW (fun r ↦ s r + 2 * δ) hkn] at hQ_p
  rw [← edgeEigGapProb_eq_eigenvalues₀ Q W hW (fun r ↦ s r - 2 * δ) hkn] at hQ_m
  have hQ_m1 := edgeEigGapProb_mono Q W hW (fun _ ↦ by linarith : ∀ r, s r - 2 * δ ≤ s r) n
  have hQ_m2 := edgeEigGapProb_mono Q W hW (fun _ ↦ by linarith : ∀ r, s r ≤ s r + 2 * δ) n
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hgm).2, (abs_lt.mp hgqm).2, (abs_lt.mp hdm).1],
    by linarith [(abs_lt.mp hgp).2, (abs_lt.mp hgq).2, (abs_lt.mp hdp).2]⟩

/-- **Probabilistic transfer of edge universality**: under the smoothed comparison hypotheses of
`tendsto_edgeEigGapProb_sub_of_smoothed_comparison`, if the reference ensemble's
`edgeEigGapProb` converges to `L`, then so does `edgeEigGapProb P H hH s`. -/
theorem tendsto_edgeEigGapProb_of_smoothed_comparison
    {ΩP ΩQ : ℕ → Type*} [∀ N, MeasurableSpace (ΩP N)] [∀ N, MeasurableSpace (ΩQ N)]
    (P : ∀ N, Measure (ΩP N)) [∀ N, IsProbabilityMeasure (P N)]
    (H : ∀ N, ΩP N → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N i j, Measurable (fun ω ↦ H N ω i j))
    (Q : ∀ N, Measure (ΩQ N)) [∀ N, IsProbabilityMeasure (Q N)]
    (W : ∀ N, ΩQ N → Matrix (Fin N) (Fin N) ℂ) (hW : ∀ N, 1 ≤ N → ∀ ω, (W N ω).IsHermitian)
    (hW_meas : ∀ N i j, Measurable (fun ω ↦ W N ω i j))
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) (L : ℝ)
    (hQ_lim : Tendsto (edgeEigGapProb Q W hW s) atTop (𝓝 L))
    (hQ_anti : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      edgeEigGapProb Q W hW (fun r ↦ s r + 2 * δ) n -
        edgeEigGapProb Q W hW (fun r ↦ s r - 2 * δ) n ≤ ε)
    (hsmooth : SmoothedEdgeComparisonHyp P H hH Q W hW s) :
    Tendsto (edgeEigGapProb P H hH s) atTop (𝓝 L) := by
  have hsub := tendsto_edgeEigGapProb_sub_of_smoothed_comparison P H hH hH_meas Q W hW hW_meas
    hk s hQ_anti hsmooth
  simpa using hsub.add hQ_lim

end ProbabilityTheory
