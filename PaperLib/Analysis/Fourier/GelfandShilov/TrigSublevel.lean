module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# Complex Trigonometric Polynomials: Zero Sets and Uniform Sublevel Measure Bounds

Finite complex trigonometric polynomials $R(t) = \sum_{i=1}^m c_i e^{2\pi i \omega_i t}$ with
arbitrary real frequencies $\omega_i \in \mathbb{R}$, their entire holomorphic extension to
$\mathbb{C}$, countability and Lebesgue nullity of their real zero sets under distinct frequencies
and non-trivial coefficients, and their translation-uniform unit-interval sublevel measure estimate
$|([a, a + 1] \cap \{t : |R(t)| \le \varepsilon\})| \le C \varepsilon^\alpha$.

## Main declarations

- Complex trigonometric polynomials (`PaperLib.Gabor`): `trigPoly`, `trigPoly_def`,
  `trigPoly_apply`, `trigPoly_zero_dim`, `trigPoly_zero_coeff`, `trigPoly_add_const`,
  `continuous_trigPoly`, `contDiff_trigPoly`, `deriv_trigPoly`, `iteratedDeriv_trigPoly`,
  `norm_trigPoly_le_sum_norm`, `norm_iteratedDeriv_trigPoly_le`.
- Entire holomorphic extension (`PaperLib.Gabor`): `trigPolyComplex`, `trigPolyComplex_def`,
  `trigPolyComplex_apply`, `trigPolyComplex_ofReal`, `differentiable_trigPolyComplex`,
  `analyticOnNhd_trigPolyComplex`, `analyticOnNhd_trigPoly`.
- Non-triviality and Lebesgue null zero set (`PaperLib.Gabor`): `exists_trigPoly_ne_zero`,
  `countable_trigPoly_eq_zero`, `measure_trigPoly_eq_zero`.
- Uniform unit-interval sublevel measure bounds (`PaperLib.Gabor`):
  `exists_sublevel_measure_bound_trigPoly`, `exists_sublevel_volume_bound_trigPoly`,
  `exists_sublevel_measure_bound_trigPoly_Ico`, `exists_sublevel_volume_bound_trigPoly_Ico`.
- Benchmark and sharpness witnesses (`PaperLib.Gabor`): `trigPoly_one_sub_exp_apply`,
  `measure_trigPoly_one_sub_exp_eq_zero`, `exists_sublevel_measure_bound_trigPoly_one_sub_exp`,
  `measureReal_sublevel_trigPoly_zero_coeff`,
  `not_exists_sublevel_measure_bound_trigPoly_zero_coeff`,
  `trigPoly_cancel_dup_freq`, `measureReal_sublevel_trigPoly_dup_freq`,
  `not_exists_sublevel_measure_bound_trigPoly_dup_freq`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PaperLib.Gabor

/-! ### Complex trigonometric polynomials and entire extension -/

private lemma norm_exp_two_pi_I_mul (ξ t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ξ * t)‖ = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * ξ * t = ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_two_pi_I_mul (ξ : ℝ) :
    ‖(2 : ℂ) * Real.pi * Complex.I * ξ‖ = 2 * Real.pi * |ξ| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma norm_list_prod_complex (ls : List ℂ) : ‖ls.prod‖ = (ls.map norm).prod := by
  induction ls with
  | nil => simp
  | cons z zs ih => simp [ih]

private lemma hasDerivAt_exp_mode (d : ℂ) (ξ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ d * Complex.exp (2 * Real.pi * Complex.I * ξ * s))
      (d * (2 * Real.pi * Complex.I * ξ) * Complex.exp (2 * Real.pi * Complex.I * ξ * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ))
      ((2 * Real.pi * Complex.I * (ξ : ℂ)) * 1) t :=
    (hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * Complex.I * (ξ : ℂ))
  convert hlin.cexp.const_mul d using 1; ring

private lemma contDiff_exp_mode (d : ℂ) (ξ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ d * Complex.exp (2 * Real.pi * Complex.I * ξ * s)) :=
  contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

/-- Finite complex trigonometric polynomial $R(t) = \sum_{i=1}^m c_i e^{2\pi i \omega_i t}$ on
$\mathbb{R}$ with coefficients `c : Fin m → ℂ` and real frequencies `ω : Fin m → ℝ`. -/
def trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * t)

theorem trigPoly_def {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) : trigPoly c ω =
    fun t : ℝ ↦ ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * t) := by rfl

@[simp, grind =] theorem trigPoly_apply {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t : ℝ) :
    trigPoly c ω t = ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * t) := by rfl

@[simp] theorem trigPoly_zero_dim (c : Fin 0 → ℂ) (ω : Fin 0 → ℝ) : trigPoly c ω = 0 := by
  ext t; simp

@[simp] theorem trigPoly_zero_coeff {m : ℕ} (ω : Fin m → ℝ) : trigPoly (0 : Fin m → ℂ) ω = 0 := by
  ext t; simp

/-- Time-translation identity $R(t + a) = \sum_i (c_i e^{2\pi i \omega_i a}) e^{2\pi i \omega_i t}$
absorbing the shift $a \in \mathbb{R}$ into unimodular phase factors on the coefficients. -/
theorem trigPoly_add_const {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t a : ℝ) :
    trigPoly c ω (t + a) =
      trigPoly (fun i ↦ c i * Complex.exp (2 * Real.pi * Complex.I * ω i * a)) ω t := by
  simp only [trigPoly_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`) of `trigPoly c ω` on `ℝ`. -/
theorem contDiff_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (trigPoly c ω) := by
  rw [trigPoly_def]; exact ContDiff.sum fun i _ ↦ contDiff_exp_mode (c i) (ω i)

/-- Continuity of `trigPoly c ω` on `ℝ`. -/
theorem continuous_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) : Continuous (trigPoly c ω) :=
  (contDiff_trigPoly c ω (n := 0)).continuous

/-- First derivative of `trigPoly c ω` on `ℝ`. -/
theorem deriv_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t : ℝ) :
    deriv (trigPoly c ω) t = trigPoly (fun i ↦ c i * (2 * Real.pi * Complex.I * ω i)) ω t := by
  have hd : HasDerivAt (trigPoly c ω) (∑ i : Fin m, c i * (2 * Real.pi * Complex.I * ω i) *
      Complex.exp (2 * Real.pi * Complex.I * ω i * t)) t := by
    rw [trigPoly_def]
    exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_exp_mode (c i) (ω i) t
  exact hd.deriv

/-- Exact formula for the `r`-th iterated derivative of `trigPoly c ω` on `ℝ`. -/
theorem iteratedDeriv_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (trigPoly c ω) t =
      trigPoly (fun i ↦ c i * (2 * Real.pi * Complex.I * ω i) ^ r) ω t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (trigPoly c ω) =
        trigPoly (fun i ↦ c i * (2 * Real.pi * Complex.I * ω i) ^ r) ω from funext ih,
      deriv_trigPoly]
    simp only [trigPoly_apply, pow_succ, mul_assoc]

/-- Uniform supremum bound `‖trigPoly c ω t‖ ≤ ∑ i, ‖c i‖` on `ℝ`. -/
theorem norm_trigPoly_le_sum_norm {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t : ℝ) :
    ‖trigPoly c ω t‖ ≤ ∑ i : Fin m, ‖c i‖ := by
  rw [trigPoly_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_exp_two_pi_I_mul, mul_one]

/-- Uniform bound on the `r`-th iterated derivative of `trigPoly c ω` across all `t : ℝ`. -/
theorem norm_iteratedDeriv_trigPoly_le {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (r : ℕ) (t : ℝ) :
    ‖iteratedDeriv r (trigPoly c ω) t‖ ≤ ∑ i : Fin m, ‖c i‖ * (2 * Real.pi * |ω i|) ^ r := by
  rw [iteratedDeriv_trigPoly]
  refine (norm_trigPoly_le_sum_norm _ ω t).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow, norm_two_pi_I_mul]

/-- Entire holomorphic extension $R_{\mathbb{C}}(z) = \sum_{i=1}^m c_i e^{2\pi i \omega_i z}$ of
`trigPoly c ω` to $\mathbb{C}$. -/
def trigPolyComplex {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * z)

theorem trigPolyComplex_def {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) : trigPolyComplex c ω =
    fun z : ℂ ↦ ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * z) := by rfl

@[grind =] theorem trigPolyComplex_apply {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (z : ℂ) :
    trigPolyComplex c ω z =
      ∑ i : Fin m, c i * Complex.exp (2 * Real.pi * Complex.I * ω i * z) := by rfl

@[simp, grind =] theorem trigPolyComplex_ofReal {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) (t : ℝ) :
    trigPolyComplex c ω t = trigPoly c ω t := by rfl

/-- Entire complex differentiability of `trigPolyComplex c ω` on `ℂ`. -/
theorem differentiable_trigPolyComplex {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) :
    Differentiable ℂ (trigPolyComplex c ω) := by rw [trigPolyComplex_def]; fun_prop

/-- Global complex analyticity of `trigPolyComplex c ω` on `Set.univ : Set ℂ`. -/
theorem analyticOnNhd_trigPolyComplex {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) :
    AnalyticOnNhd ℂ (trigPolyComplex c ω) Set.univ := by
  rw [trigPolyComplex_def]; intro z _
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_const.mul ?_
  exact (analyticOnNhd_cexp _ (Set.mem_univ _)).comp (analyticAt_const.mul analyticAt_id)

/-- Global real analyticity of `trigPoly c ω` on `Set.univ : Set ℝ`. -/
theorem analyticOnNhd_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ) :
    AnalyticOnNhd ℝ (trigPoly c ω) Set.univ := by
  intro t _
  rw [show trigPoly c ω = (trigPolyComplex c ω) ∘ Complex.ofRealCLM by ext s; simp]
  exact ((analyticOnNhd_trigPolyComplex c ω _ trivial).restrictScalars).comp
    (Complex.ofRealCLM.analyticAt t)

/-! ### Annihilating differential operator -/

private def annihilateStep (lam : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv f t - (2 * Real.pi * Complex.I * (lam : ℂ)) * f t

private def annihilateOp : List ℝ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], f => f
  | lam :: ls, f => annihilateOp ls (annihilateStep lam f)

private lemma contDiff_annihilateStep (lam : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (annihilateStep lam f) :=
  ((hf.of_le le_top).deriv').sub (contDiff_const.mul hf)

private lemma annihilateOp_zero (ls : List ℝ) : annihilateOp ls 0 = 0 := by
  induction ls with
  | nil => rfl
  | cons lam ls ih =>
    rw [annihilateOp, show annihilateStep lam 0 = 0 by ext t; simp [annihilateStep], ih]

private lemma annihilateStep_sum {ι : Type*} (lam : ℝ) (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, ContDiff ℝ ⊤ (g i)) :
    annihilateStep lam (fun t ↦ ∑ i ∈ s, g i t) = fun t ↦ ∑ i ∈ s, annihilateStep lam (g i) t := by
  ext t
  have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (g i) t :=
    fun i hi ↦ ((hg i hi).differentiable (by simp)).differentiableAt
  simp only [annihilateStep, deriv_fun_sum hdiff, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma annihilateOp_sum {ι : Type*} (ls : List ℝ) (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, ContDiff ℝ ⊤ (g i)) :
    annihilateOp ls (fun t ↦ ∑ i ∈ s, g i t) = fun t ↦ ∑ i ∈ s, annihilateOp ls (g i) t := by
  induction ls generalizing g with
  | nil => rfl
  | cons lam ls ih =>
    simp only [annihilateOp, annihilateStep_sum lam s g hg]
    exact ih _ fun i hi ↦ contDiff_annihilateStep lam (hg i hi)

private lemma annihilateStep_exp_mode (lam : ℝ) (d : ℂ) (μ : ℝ) :
    annihilateStep lam (fun t : ℝ ↦ d * Complex.exp (2 * Real.pi * Complex.I * μ * t)) =
      fun t : ℝ ↦ (d * (2 * Real.pi * Complex.I * ((μ : ℂ) - lam))) *
        Complex.exp (2 * Real.pi * Complex.I * μ * t) := by
  ext t; simp only [annihilateStep, (hasDerivAt_exp_mode d μ t).deriv]; ring

private lemma annihilateOp_exp_mode (ls : List ℝ) (d : ℂ) (μ : ℝ) (t : ℝ) :
    annihilateOp ls (fun s : ℝ ↦ d * Complex.exp (2 * Real.pi * Complex.I * μ * s)) t =
      d * (ls.map (fun lam : ℝ ↦ 2 * Real.pi * Complex.I * ((μ : ℂ) - lam))).prod *
        Complex.exp (2 * Real.pi * Complex.I * μ * t) := by
  induction ls generalizing d with
  | nil => simp [annihilateOp]
  | cons lam ls ih =>
    simp only [annihilateOp, annihilateStep_exp_mode, List.map_cons, List.prod_cons]
    rw [ih]; ring

private lemma norm_annihilateOp_trigPoly_erase {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (i₀ : Fin m) (t : ℝ) :
    let freqs := (Finset.univ.erase i₀).toList.map ω
    ‖annihilateOp freqs (trigPoly c ω) t‖ =
      ‖c i₀‖ * (freqs.map (fun lam ↦ 2 * Real.pi * |ω i₀ - lam|)).prod := by
  intro freqs
  have hsum : annihilateOp freqs (trigPoly c ω) t = ∑ i : Fin m, annihilateOp freqs
      (fun s : ℝ ↦ c i * Complex.exp (2 * Real.pi * Complex.I * ω i * s)) t := by
    have h := congrFun (annihilateOp_sum freqs Finset.univ
      (fun i s ↦ c i * Complex.exp (2 * Real.pi * Complex.I * ω i * s))
      (fun i _ ↦ contDiff_exp_mode (c i) (ω i))) t
    rwa [← trigPoly_def] at h
  rw [hsum, Finset.sum_eq_single i₀]
  · rw [annihilateOp_exp_mode, norm_mul, norm_mul, norm_exp_two_pi_I_mul, mul_one,
      norm_list_prod_complex, List.map_map]
    have hmap : (norm ∘ fun lam : ℝ ↦ (2 : ℂ) * Real.pi * Complex.I * ((ω i₀ : ℂ) - lam)) =
        fun lam : ℝ ↦ 2 * Real.pi * |ω i₀ - lam| := by
      funext lam; rw [Function.comp_apply, ← Complex.ofReal_sub, norm_two_pi_I_mul]
    rw [hmap]
  · intro j _ hj; rw [annihilateOp_exp_mode]
    have hmem : ω j ∈ freqs :=
      List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    have hzero : (0 : ℂ) ∈
        freqs.map (fun lam : ℝ ↦ 2 * Real.pi * Complex.I * ((ω j : ℂ) - lam)) :=
      List.mem_map.mpr ⟨ω j, hmem, by simp⟩
    rw [List.prod_eq_zero hzero, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma freq_prod_pos {m : ℕ} {c : Fin m → ℂ} {ω : Fin m → ℝ}
    (hω : Function.Injective ω) {i₀ : Fin m} (hi₀ : c i₀ ≠ 0) :
    0 < ‖c i₀‖ * (((Finset.univ.erase i₀).toList.map ω).map
      (fun lam ↦ 2 * Real.pi * |ω i₀ - lam|)).prod := by
  refine mul_pos (norm_pos_iff.mpr hi₀) (List.prod_pos fun x hx ↦ ?_)
  obtain ⟨lam, hlam, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlam
  exact mul_pos Real.two_pi_pos
    (abs_sub_pos.mpr (hω.ne (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1.symm))

private lemma iteratedDeriv_annihilateStep (lam : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f)
    (r : ℕ) (t : ℝ) :
    iteratedDeriv r (annihilateStep lam f) t =
      iteratedDeriv (r + 1) f t - (2 * Real.pi * Complex.I * (lam : ℂ)) * iteratedDeriv r f t := by
  have hd : ContDiff ℝ ⊤ (deriv f) := (hf.of_le le_top).deriv'
  have hsub : annihilateStep lam f =
      (deriv f) - fun s ↦ (2 * Real.pi * Complex.I * (lam : ℂ)) * f s := rfl
  rw [hsub, iteratedDeriv_sub (hd.contDiffAt.of_le le_top)
      ((contDiff_const.mul hf).contDiffAt.of_le le_top),
    ← iteratedDeriv_succ', iteratedDeriv_const_mul_field]

private lemma exists_annihilateOp_norm_bound (ls : List ℝ) :
    ∃ A > 0, ∀ (f : ℝ → ℂ), ContDiff ℝ ⊤ f → ∀ t : ℝ,
      ‖annihilateOp ls f t‖ ≤ A * ∑ r ∈ Finset.range (ls.length + 1), ‖iteratedDeriv r f t‖ := by
  induction ls with
  | nil => exact ⟨1, zero_lt_one, fun f _ t ↦ by simp [annihilateOp]⟩
  | cons lam ls ih =>
    obtain ⟨A, hA, hbound⟩ := ih
    let α : ℂ := 2 * Real.pi * Complex.I * (lam : ℂ)
    refine ⟨A * (1 + ‖α‖), mul_pos hA (by positivity), fun f hf t ↦ ?_⟩
    have hstep := hbound (annihilateStep lam f) (contDiff_annihilateStep lam hf) t
    simp only [annihilateOp, List.length_cons] at hstep ⊢
    refine hstep.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hA.le
    let S := ∑ r ∈ Finset.range (ls.length + 2), ‖iteratedDeriv r f t‖
    have h1 : ∑ r ∈ Finset.range (ls.length + 1), ‖iteratedDeriv (r + 1) f t‖ ≤ S := by
      linarith [Finset.sum_range_succ' (fun r ↦ ‖iteratedDeriv r f t‖) (ls.length + 1),
        norm_nonneg (iteratedDeriv 0 f t)]
    have h2 : ∑ r ∈ Finset.range (ls.length + 1), ‖iteratedDeriv r f t‖ ≤ S := by
      linarith [Finset.sum_range_succ (fun r ↦ ‖iteratedDeriv r f t‖) (ls.length + 1),
        norm_nonneg (iteratedDeriv (ls.length + 1) f t)]
    have hterm : ∑ r ∈ Finset.range (ls.length + 1),
          ‖iteratedDeriv r (annihilateStep lam f) t‖ ≤
        (∑ r ∈ Finset.range (ls.length + 1), ‖iteratedDeriv (r + 1) f t‖) +
          ‖α‖ * ∑ r ∈ Finset.range (ls.length + 1), ‖iteratedDeriv r f t‖ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [iteratedDeriv_annihilateStep lam hf r t]
      exact (norm_sub_le _ _).trans (by rw [norm_mul])
    exact hterm.trans ((add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg α))).trans
      (le_of_eq (by dsimp only [S]; ring)))

/-! ### Non-triviality and Lebesgue nullity of the real zero set -/

/-- A complex trigonometric polynomial with injective frequencies `ω` and at least one non-zero
coefficient `c i ≠ 0` is not identically zero on `ℝ`. -/
theorem exists_trigPoly_ne_zero {m : ℕ} {c : Fin m → ℂ} {ω : Fin m → ℝ}
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    ∃ t : ℝ, trigPoly c ω t ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hc; by_contra! hall
  have hfun : trigPoly c ω = 0 := funext hall
  have hpos := freq_prod_pos hω hi₀
  have heq := norm_annihilateOp_trigPoly_erase c ω i₀ 0
  dsimp only at heq; rw [hfun, annihilateOp_zero] at heq
  simp only [Pi.zero_apply, norm_zero] at heq; linarith

/-- If `ω` is injective and `∃ i, c i ≠ 0`, the real zero set `{t : ℝ | trigPoly c ω t = 0}` is
countable. -/
theorem countable_trigPoly_eq_zero {m : ℕ} {c : Fin m → ℂ} {ω : Fin m → ℝ}
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    {t : ℝ | trigPoly c ω t = 0}.Countable := by
  obtain ⟨t₀, ht₀⟩ := exists_trigPoly_ne_zero hω hc
  let Z : Set ℝ := {t : ℝ | trigPoly c ω t = 0}
  have hdisc : DiscreteTopology Z := discreteTopology_subtype_iff.mpr fun t _ ↦ by
    by_contra hne
    have hfreq : ∃ᶠ s in 𝓝[≠] t, trigPoly c ω s = 0 :=
      frequently_mem_iff_neBot.mpr (neBot_iff.mpr hne)
    exact ht₀ ((analyticOnNhd_trigPoly c ω).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ t) hfreq (mem_univ t₀))
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

/-- If `ω` is injective and `∃ i, c i ≠ 0`, the real zero set `{t : ℝ | trigPoly c ω t = 0}` has
Lebesgue measure zero. -/
theorem measure_trigPoly_eq_zero {m : ℕ} {c : Fin m → ℂ} {ω : Fin m → ℝ}
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    MeasureTheory.volume {t : ℝ | trigPoly c ω t = 0} = 0 :=
  (countable_trigPoly_eq_zero hω hc).measure_zero MeasureTheory.volume

/-! ### Lagrange interpolation, iterated Rolle zeros, and greedy node selection -/

private def nodalProd {ι : Type*} (pts : ι → ℝ) (s : Finset ι) (t : ℝ) : ℝ :=
  ∏ j ∈ s, (t - pts j)

private lemma contDiff_nodalProd {ι : Type*} (pts : ι → ℝ) (s : Finset ι) :
    ContDiff ℝ ⊤ (nodalProd pts s) := by unfold nodalProd; fun_prop

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hag
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (ha0.trans hag)

private lemma deriv_nodalProd {ι : Type*} [DecidableEq ι] (pts : ι → ℝ) (s : Finset ι) :
    deriv (nodalProd pts s) = fun t ↦ ∑ j ∈ s, nodalProd pts (s.erase j) t := by
  ext t
  suffices HasDerivAt (nodalProd pts s) (∑ j ∈ s, nodalProd pts (s.erase j) t) t from this.deriv
  induction s using Finset.induction with
  | empty =>
    rw [show nodalProd pts ∅ = fun _ ↦ (1 : ℝ) by ext; simp [nodalProd], Finset.sum_empty]
    exact hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    rw [show nodalProd pts (insert a s) = ((fun u ↦ u - pts a) * nodalProd pts s) by
        ext u; simp [nodalProd, Finset.prod_insert ha],
      Finset.sum_insert ha, Finset.erase_insert ha]
    have hmul := ((hasDerivAt_id' t).sub_const (pts a)).mul ih
    have hval : 1 * nodalProd pts s t + (t - pts a) * ∑ j ∈ s, nodalProd pts (s.erase j) t =
        nodalProd pts s t + ∑ x ∈ s, nodalProd pts ((insert a s).erase x) t := by
      rw [one_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.erase_insert_of_ne (fun (h : a = j) ↦ ha (h ▸ hj))]
      simp [nodalProd, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    rwa [hval] at hmul

private lemma iteratedDeriv_fun_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ ⊤ (g i)) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun u ↦ ∑ i ∈ s, g i u) t = ∑ i ∈ s, iteratedDeriv r (g i) t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha' := hg a (Finset.mem_cons_self a s)
    have hs' : ∀ i ∈ s, ContDiff ℝ ⊤ (g i) := fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hsum_cd : ContDiff ℝ ⊤ (fun u ↦ ∑ i ∈ s, g i u) := ContDiff.sum hs'
    simp only [Finset.sum_cons]
    rw [iteratedDeriv_fun_add (ha'.contDiffAt.of_le le_top) (hsum_cd.contDiffAt.of_le le_top),
      ih hs']

private lemma iteratedDeriv_nodalProd_eq_zero_of_card_lt {ι : Type*}
    (pts : ι → ℝ) (s : Finset ι) {r : ℕ} (hr : s.card < r) (t : ℝ) :
    iteratedDeriv r (nodalProd pts s) t = 0 := by
  classical
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    rw [iteratedDeriv_succ', deriv_nodalProd,
      iteratedDeriv_fun_finset_sum s _ (fun j _ ↦ contDiff_nodalProd pts (s.erase j))]
    refine Finset.sum_eq_zero fun j hj ↦ ih (s.erase j) ?_
    have := Finset.card_erase_of_mem hj; have := Finset.card_pos.mpr ⟨j, hj⟩; omega

private lemma abs_iteratedDeriv_nodalProd_le {ι : Type*}
    (pts : ι → ℝ) (s : Finset ι) (r : ℕ) {t : ℝ} (ht : ∀ j ∈ s, |t - pts j| ≤ 1) :
    |iteratedDeriv r (nodalProd pts s) t| ≤ (s.card : ℝ) ^ r := by
  classical
  induction r generalizing s with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, nodalProd, Finset.abs_prod]
    exact (finset_prod_le_prod_real s (fun j _ ↦ abs_nonneg _) ht).trans (by simp)
  | succ r ih =>
    rw [iteratedDeriv_succ', deriv_nodalProd,
      iteratedDeriv_fun_finset_sum s _ (fun j _ ↦ contDiff_nodalProd pts (s.erase j))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ (ih (s.erase j)
      (fun l hl ↦ ht l (Finset.mem_of_mem_erase hl))).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr Finset.card_erase_le) r)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ']

private lemma exists_rolle_step {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {b ℓ : ℝ} {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, x i ∈ Set.Icc b (b + ℓ)) (hx_zero : ∀ i, f (x i) = 0) :
    ∃ y : Fin (n + 1) → ℝ, StrictMono y ∧
      (∀ j, y j ∈ Set.Icc b (b + ℓ)) ∧ (∀ j, deriv f (y j) = 0) := by
  choose y hy_mem hy_zero using fun j : Fin (n + 1) ↦
    exists_deriv_eq_zero (hx_mono j.castSucc_lt_succ) hf.continuousOn (by rw [hx_zero, hx_zero])
  refine ⟨y, fun i j hij ↦ (hy_mem i).2.trans
      ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1),
    fun j ↦ ⟨(hx_mem j.castSucc).1.trans (hy_mem j).1.le,
      (hy_mem j).2.le.trans (hx_mem j.succ).2⟩, hy_zero⟩

private lemma exists_iteratedDeriv_zero_of_nodes {k : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h)
    {b ℓ : ℝ} {pts : Fin (k + 1) → ℝ} (hmono : StrictMono pts)
    (hmem : ∀ i, pts i ∈ Set.Icc b (b + ℓ)) (hzero : ∀ i, h (pts i) = 0) :
    ∀ r ≤ k, ∃ z : Fin (k + 1 - r) → ℝ, StrictMono z ∧
      (∀ i, z i ∈ Set.Icc b (b + ℓ)) ∧ (∀ i, iteratedDeriv r h (z i) = 0) := by
  intro r hr; induction r with
  | zero => exact ⟨pts, hmono, hmem, fun i ↦ by simpa using hzero i⟩
  | succ r ih =>
    obtain ⟨z, hz_mono, hz_mem, hz_zero⟩ := ih (Nat.le_of_succ_le hr)
    let e : Fin ((k - (r + 1)) + 2) ≃o Fin (k + 1 - r) := Fin.castOrderIso (by omega)
    obtain ⟨y, hy_mono, hy_mem, hy_zero⟩ := exists_rolle_step
      (hh.continuous_iteratedDeriv r le_top) (hz_mono.comp e.strictMono)
      (fun i ↦ hz_mem (e i)) (fun i ↦ hz_zero (e i))
    let e' : Fin (k + 1 - (r + 1)) ≃o Fin ((k - (r + 1)) + 1) := Fin.castOrderIso (by omega)
    exact ⟨y ∘ e', hy_mono.comp e'.strictMono, fun i ↦ hy_mem (e' i),
      fun i ↦ by rw [iteratedDeriv_succ]; exact hy_zero (e' i)⟩

private lemma abs_le_of_deriv_le_of_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {b ℓ B : ℝ} (hB : 0 ≤ B) (hderiv : ∀ t ∈ Set.Icc b (b + ℓ), |deriv f t| ≤ B)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc b (b + ℓ)) (hzero : f ξ = 0) {t : ℝ} (ht : t ∈ Set.Icc b (b + ℓ)) :
    |f t| ≤ B * ℓ := by
  have hmv := (convex_Icc b (b + ℓ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ hf.differentiableAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hderiv s hs) hξ ht
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.mpr ⟨by linarith [ht.2, hξ.1], by linarith [hξ.2, ht.1]⟩) hB)

private lemma abs_iteratedDeriv_le_of_nodes {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    {M b ℓ ε δ : ℝ} (hM : 0 ≤ M) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hg_deriv : ∀ t, |iteratedDeriv (k + 1) g t| ≤ M)
    {pts : Fin (k + 1) → ℝ} (hmono : StrictMono pts) (hmem : ∀ i, pts i ∈ Set.Icc b (b + ℓ))
    (hsep : ∀ i j, i ≠ j → δ ≤ |pts i - pts j|) (hval : ∀ i, |g (pts i)| ≤ ε)
    {r : ℕ} (hr : r ≤ k) :
    |iteratedDeriv r g b| ≤ M * ℓ + ((k + 1 : ℝ) * (k : ℝ) ^ k) * ε / δ ^ k := by
  let coeff : Fin (k + 1) → ℝ := fun i ↦
    g (pts i) * (∏ j ∈ Finset.univ.erase i, (pts i - pts j))⁻¹
  let P : ℝ → ℝ := fun t ↦ ∑ i : Fin (k + 1), coeff i * nodalProd pts (Finset.univ.erase i) t
  have hP_cd : ContDiff ℝ ⊤ P :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_nodalProd pts _)
  have hP_interp : ∀ i₀ : Fin (k + 1), P (pts i₀) = g (pts i₀) := fun i₀ ↦ by
    simp only [P]; rw [Finset.sum_eq_single i₀]
    · have hne : (∏ j ∈ Finset.univ.erase i₀, (pts i₀ - pts j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (hmono.injective.ne (Finset.ne_of_mem_erase hj).symm)
      simp only [coeff, nodalProd, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · intro i _ hi
      have hzero : nodalProd pts (Finset.univ.erase i) (pts i₀) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₀⟩) (sub_self _)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hP_top : ∀ t : ℝ, iteratedDeriv (k + 1) P t = 0 := fun t ↦ by
    rw [iteratedDeriv_fun_finset_sum Finset.univ _
      (fun i _ ↦ contDiff_const.mul (contDiff_nodalProd pts _)) (k + 1) t]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcard : (Finset.univ.erase i).card < k + 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_nodalProd_eq_zero_of_card_lt pts _ hcard,
      mul_zero]
  let h : ℝ → ℝ := fun t ↦ g t - P t
  have hh_cd : ContDiff ℝ ⊤ h := hg.sub hP_cd
  have hh_zeros := exists_iteratedDeriv_zero_of_nodes hh_cd hmono hmem
    (fun i ↦ sub_eq_zero.mpr (hP_interp i).symm)
  have hh_top : ∀ t : ℝ, |iteratedDeriv (k + 1) h t| ≤ M := fun t ↦ by
    rw [iteratedDeriv_fun_sub (hg.contDiffAt.of_le le_top) (hP_cd.contDiffAt.of_le le_top),
      hP_top t, sub_zero]
    exact hg_deriv t
  have hh_bound : ∀ d ≤ k, ∀ t ∈ Set.Icc b (b + ℓ), |iteratedDeriv (k - d) h t| ≤ M * ℓ := by
    intro d hd; induction d with
    | zero =>
      intro t ht; obtain ⟨z, _, hz_mem, hz_zero⟩ := hh_zeros k le_rfl
      exact abs_le_of_deriv_le_of_zero (hh_cd.differentiable_iteratedDeriv k (by simp)) hM
        (fun s _ ↦ by rw [← iteratedDeriv_succ]; exact hh_top s)
        (hz_mem ⟨0, by omega⟩) (hz_zero ⟨0, by omega⟩) ht
    | succ d ih =>
      intro t ht; obtain ⟨z, _, hz_mem, hz_zero⟩ := hh_zeros (k - (d + 1)) (by omega)
      refine (abs_le_of_deriv_le_of_zero
        (hh_cd.differentiable_iteratedDeriv _ (by simp)) (mul_nonneg hM hℓ0)
        (fun s hs ↦ by
          rw [← iteratedDeriv_succ, show (k - (d + 1)) + 1 = k - d by omega]
          exact ih (Nat.le_of_succ_le hd) s hs)
        (hz_mem ⟨0, by omega⟩) (hz_zero ⟨0, by omega⟩) ht).trans
        (mul_le_of_le_one_right (mul_nonneg hM hℓ0) hℓ1)
  have h_at_b : |iteratedDeriv r h b| ≤ M * ℓ := by
    simpa [show k - (k - r) = r by omega] using
      hh_bound (k - r) (by omega) b ⟨le_rfl, le_add_of_nonneg_right hℓ0⟩
  have hP_at_b : |iteratedDeriv r P b| ≤ ((k + 1 : ℝ) * (k : ℝ) ^ k) * ε / δ ^ k := by
    rw [iteratedDeriv_fun_finset_sum Finset.univ _
      (fun i _ ↦ contDiff_const.mul (contDiff_nodalProd pts _)) r b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ i : Fin (k + 1),
        |iteratedDeriv r (fun u ↦ coeff i * nodalProd pts (Finset.univ.erase i) u) b| ≤
          ε * (δ ^ k)⁻¹ * (k : ℝ) ^ k := fun i ↦ by
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_mul, abs_inv, Finset.abs_prod]
      have hcard : (Finset.univ.erase i).card = k := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hden : δ ^ k ≤ ∏ j ∈ Finset.univ.erase i, |pts i - pts j| :=
        (congrArg (δ ^ ·) hcard.symm).le.trans ((Finset.prod_const δ).symm.le.trans
          (finset_prod_le_prod_real _ (fun _ _ ↦ hδ.le)
            (fun j hj ↦ hsep i j (Finset.ne_of_mem_erase hj).symm)))
      have hnodal : |iteratedDeriv r (nodalProd pts (Finset.univ.erase i)) b| ≤ (k : ℝ) ^ k := by
        have h1 := abs_iteratedDeriv_nodalProd_le pts (Finset.univ.erase i) r (t := b) fun j _ ↦
          abs_sub_le_iff.mpr ⟨by linarith [(hmem j).1], by linarith [(hmem j).2]⟩
        rw [hcard] at h1
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · obtain rfl : r = 0 := by omega
          simpa using h1
        · exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast hk_pos) hr)
      exact mul_le_mul (mul_le_mul (hval i) (inv_anti₀ (pow_pos hδ k) hden)
        (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hε) hnodal (abs_nonneg _)
        (mul_nonneg hε (inv_nonneg.mpr (pow_nonneg hδ.le k)))
    refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring
  rw [show g = fun t ↦ h t + P t by ext t; simp [h],
    iteratedDeriv_fun_add (hh_cd.contDiffAt.of_le le_top) (hP_cd.contDiffAt.of_le le_top)]
  exact (abs_add_le _ _).trans (add_le_add h_at_b hP_at_b)

private def badIntervals (δ : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | x :: xs => Set.Ioo (x - δ) (x + δ) ∪ badIntervals δ xs

private lemma mem_badIntervals_iff {δ y : ℝ} {L : List ℝ} :
    y ∈ badIntervals δ L ↔ ∃ x ∈ L, |y - x| < δ := by
  induction L with
  | nil => simp [badIntervals]
  | cons x xs ih =>
    simp only [badIntervals, Set.mem_union, Set.mem_Ioo, ih, List.mem_cons, exists_eq_or_imp]
    exact or_congr (by rw [abs_sub_lt_iff]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩) Iff.rfl

private lemma volume_badIntervals_le {δ : ℝ} (hδ : 0 < δ) (L : List ℝ) :
    MeasureTheory.volume (badIntervals δ L) ≤ ENNReal.ofReal (2 * δ * (L.length : ℝ)) := by
  induction L with
  | nil => simp [badIntervals]
  | cons x xs ih =>
    simp only [badIntervals, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioo, show x + δ - (x - δ) = 2 * δ by ring]
    exact (add_le_add le_rfl ih).trans
      ((ENNReal.ofReal_add (by positivity) (by positivity)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith)))

private lemma exists_separated_nodes_of_measureReal_pos {E : Set ℝ}
    (hpos : 0 < MeasureTheory.volume.real E) (k : ℕ) :
    let δ := MeasureTheory.volume.real E / (2 * (k + 1 : ℝ))
    ∃ pts : Fin (k + 1) → ℝ, StrictMono pts ∧ (∀ i, pts i ∈ E) ∧
      (∀ i j, i ≠ j → δ ≤ |pts i - pts j|) := by
  intro δ; have hδ : 0 < δ := by positivity
  have hlist : ∀ m ≤ k + 1, ∃ L : List ℝ, L.length = m ∧ (∀ x ∈ L, x ∈ E) ∧
      L.Pairwise (fun x y ↦ δ ≤ |x - y|) := by
    intro m hm; induction m with
    | zero => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ m ih =>
      obtain ⟨L, hlen, hsub, hpair⟩ := ih (Nat.le_of_succ_le hm)
      have hnonempty : (E \ badIntervals δ L).Nonempty := by
        by_contra! hempty
        have hle := (measure_mono (Set.sdiff_eq_empty.mp hempty)).trans
          (volume_badIntervals_le hδ L)
        have hreal : MeasureTheory.volume.real E ≤ 2 * δ * (m : ℝ) := by
          rw [measureReal_def, ← hlen]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
            (ENNReal.toReal_ofReal (by positivity)).le
        have hlt : 2 * δ * (m : ℝ) < MeasureTheory.volume.real E := by
          rw [show 2 * δ * (m : ℝ) = MeasureTheory.volume.real E * ((m : ℝ) / (k + 1 : ℝ)) by
            dsimp only [δ]; field_simp]
          exact mul_lt_of_lt_one_right hpos
            ((div_lt_one (by positivity)).mpr (by exact_mod_cast hm))
        linarith
      obtain ⟨y, hyE, hybad⟩ := hnonempty
      refine ⟨y :: L, by simp [hlen], fun x hx ↦ ?_,
        List.pairwise_cons.mpr ⟨fun x hxL ↦ ?_, hpair⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hxL; exacts [hyE, hsub x hxL]
      · by_contra! hlt; exact hybad (mem_badIntervals_iff.mpr ⟨x, hxL, hlt⟩)
  obtain ⟨L, hlen, hsub, hpair⟩ := hlist (k + 1) le_rfl
  classical
  have hnodup : L.Nodup := hpair.imp fun hxy heq ↦ by rw [heq, sub_self, abs_zero] at hxy; linarith
  have hcard : L.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  let emb := L.toFinset.orderEmbOfFin hcard
  have hsep_all : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → δ ≤ |x - y| :=
    have : Std.Symm (fun x y : ℝ ↦ δ ≤ |x - y|) := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
    hpair.forall
  exact ⟨fun i ↦ emb i, emb.strictMono,
    fun i ↦ hsub _ (List.mem_toFinset.mp (Finset.orderEmbOfFin_mem L.toFinset hcard i)),
    fun i j hij ↦ hsep_all _ (List.mem_toFinset.mp (Finset.orderEmbOfFin_mem L.toFinset hcard i))
      _ (List.mem_toFinset.mp (Finset.orderEmbOfFin_mem L.toFinset hcard j))
      (emb.injective.ne hij)⟩

private lemma exists_subinterval_measureReal_ge {S : Set ℝ} {a : ℝ}
    (hS : S ⊆ Set.Icc a (a + 1)) {N₀ : ℕ} (hN₀ : 0 < N₀) :
    let ℓ : ℝ := 1 / (N₀ : ℝ)
    ∃ q : Fin N₀, MeasureTheory.volume.real S * ℓ ≤
      MeasureTheory.volume.real (S ∩ Set.Icc (a + (q : ℝ) * ℓ) (a + (q : ℝ) * ℓ + ℓ)) := by
  intro ℓ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hℓ_pos : 0 < ℓ := by positivity
  have hNℓ : (N₀ : ℝ) * ℓ = 1 := mul_one_div_cancel hN₀_pos.ne'
  let J : Fin N₀ → Set ℝ := fun q ↦ Set.Icc (a + (q : ℝ) * ℓ) (a + (q : ℝ) * ℓ + ℓ)
  have hcov : S ⊆ ⋃ q : Fin N₀, S ∩ J q := fun t htS ↦ by
    have ht := hS htS; refine Set.mem_iUnion.mpr ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · refine ⟨⟨N₀ - 1, Nat.sub_lt hN₀ zero_lt_one⟩, htS, ?_⟩
      have hcast : ((N₀ - 1 : ℕ) : ℝ) + 1 = (N₀ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN₀
      have hmul : ((N₀ - 1 : ℕ) : ℝ) * ℓ + ℓ = 1 := by
        rw [show ((N₀ - 1 : ℕ) : ℝ) * ℓ + ℓ = (((N₀ - 1 : ℕ) : ℝ) + 1) * ℓ by ring, hcast, hNℓ]
      simp only [J, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    · have hy0 : 0 ≤ (t - a) * (N₀ : ℝ) := mul_nonneg (sub_nonneg.mpr ht.1) hN₀_pos.le
      have hy_lt : (t - a) * (N₀ : ℝ) < (N₀ : ℝ) := mul_lt_of_lt_one_left hN₀_pos (by linarith)
      let n := ⌊(t - a) * (N₀ : ℝ)⌋₊
      refine ⟨⟨n, (Nat.floor_lt hy0).mpr hy_lt⟩, htS, ?_⟩
      have h1 : (n : ℝ) * ℓ ≤ t - a := by
        calc (n : ℝ) * ℓ ≤ (t - a) * (N₀ : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hℓ_pos.le
          _ = t - a := by rw [mul_assoc, hNℓ, mul_one]
      have h2 : t - a ≤ (n : ℝ) * ℓ + ℓ := by
        calc t - a = (t - a) * (N₀ : ℝ) * ℓ := by rw [mul_assoc, hNℓ, mul_one]
          _ ≤ ((n : ℝ) + 1) * ℓ :=
              mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hℓ_pos.le
          _ = (n : ℝ) * ℓ + ℓ := by ring
      simp only [J, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  have hIcc_fin : MeasureTheory.volume (Set.Icc a (a + 1)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hSJ_fin : ∀ q : Fin N₀, MeasureTheory.volume (S ∩ J q) ≠ ⊤ := fun q ↦
    ne_top_of_le_ne_top (ne_top_of_le_ne_top hIcc_fin (measure_mono hS))
      (measure_mono Set.inter_subset_left)
  have hsum_le : MeasureTheory.volume.real S ≤
      ∑ q : Fin N₀, MeasureTheory.volume.real (S ∩ J q) := by
    simpa only [measureReal_def, ENNReal.toReal_sum fun q _ ↦ hSJ_fin q] using
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun q _ ↦ hSJ_fin q)
        ((measure_mono hcov).trans (measure_iUnion_fintype_le _ _))
  by_contra! hall
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN₀⟩⟩)
    fun q (_ : q ∈ Finset.univ) ↦ hall q
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hcancel : (N₀ : ℝ) * (MeasureTheory.volume.real S * ℓ) = MeasureTheory.volume.real S := by
    rw [show (N₀ : ℝ) * (MeasureTheory.volume.real S * ℓ) =
      MeasureTheory.volume.real S * ((N₀ : ℝ) * ℓ) by ring, hNℓ, mul_one]
  linarith

private lemma iteratedDeriv_clm_comp (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f)
    (r : ℕ) (t : ℝ) : iteratedDeriv r (L ∘ f) t = L (iteratedDeriv r f t) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    simp only [iteratedDeriv_succ]
    rw [show iteratedDeriv r (L ∘ f) = L ∘ iteratedDeriv r f from funext ih]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (hf.differentiable_iteratedDeriv r (by simp)).differentiableAt.hasDerivAt).deriv

/-! ### Uniform unit-interval sublevel measure estimate -/

private lemma exists_sublevel_bound_of_freqs_pos {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (hω : Function.Injective ω) {i₀ : Fin m} (hi₀ : c i₀ ≠ 0)
    (hk_pos : 0 < ((Finset.univ.erase i₀).toList.map ω).length) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤ C * ε ^ α := by
  let freqs : List ℝ := (Finset.univ.erase i₀).toList.map ω
  let k : ℕ := freqs.length; let R := trigPoly c ω
  have hR_cd : ContDiff ℝ ⊤ R := contDiff_trigPoly c ω
  let cstar : ℝ := ‖c i₀‖ * (freqs.map (fun lam ↦ 2 * Real.pi * |ω i₀ - lam|)).prod
  have hcstar_pos : 0 < cstar := freq_prod_pos hω hi₀
  obtain ⟨A, hA_pos, hA_bound⟩ := exists_annihilateOp_norm_bound freqs
  let Mm : ℝ := 1 + ∑ i : Fin m, ‖c i‖ * (2 * Real.pi * |ω i|) ^ (k + 1)
  have hMm_pos : 0 < Mm :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hR_top : ∀ t : ℝ, ‖iteratedDeriv (k + 1) R t‖ ≤ Mm := fun t ↦ by
    linarith [norm_iteratedDeriv_trigPoly_le c ω (k + 1) t]
  let N₀ : ℕ := max 1 ⌈4 * A * (k + 1 : ℝ) * Mm / cstar⌉₊
  have hN₀_pos : 0 < N₀ := Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ℓ : ℝ := 1 / (N₀ : ℝ); have hℓ_pos : 0 < ℓ := by positivity
  have hℓ_le_one : ℓ ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast le_max_left 1 _) (Nat.cast_nonneg N₀)
  have hℓ_small : A * (k + 1 : ℝ) * (2 * Mm * ℓ) ≤ cstar / 2 := by
    have hceil : 4 * A * (k + 1 : ℝ) * Mm / cstar ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hceil hcstar_pos.le) hℓ_pos.le
    rw [div_mul_cancel₀ _ hcstar_pos.ne',
      show (N₀ : ℝ) * cstar * ℓ = cstar * ((N₀ : ℝ) * (1 / (N₀ : ℝ))) by ring,
      mul_one_div_cancel (Nat.cast_pos.mpr hN₀_pos).ne', mul_one] at hmul
    linarith
  let CLag : ℝ := (k + 1 : ℝ) * (k : ℝ) ^ k; have hCLag_pos : 0 < CLag := by positivity
  let C₁ : ℝ := A * (k + 1 : ℝ) * (2 * CLag)
  have hC₁_pos : 0 < C₁ := mul_pos (by positivity) (mul_pos two_pos hCLag_pos)
  let α : ℝ := 1 / (k : ℝ); have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hα_pos : 0 < α := by positivity
  let C : ℝ := (2 * (k + 1 : ℝ) / ℓ) * (2 * C₁ / cstar) ^ α
  refine ⟨C, mul_pos (by positivity)
      (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC₁_pos) hcstar_pos) α),
    α, hα_pos, fun a ε hε ↦ ?_⟩
  let S : Set ℝ := {t ∈ Set.Icc a (a + 1) | ‖R t‖ ≤ ε}
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := MeasureTheory.volume) (s := S)) with h0 | hμ
  · rw [← h0]; positivity
  · obtain ⟨q, hq⟩ := exists_subinterval_measureReal_ge (S := S) (fun _ hx ↦ hx.1) hN₀_pos
    let b : ℝ := a + (q : ℝ) * ℓ; let E : Set ℝ := S ∩ Set.Icc b (b + ℓ)
    have hμE_pos : 0 < MeasureTheory.volume.real E := lt_of_lt_of_le (mul_pos hμ hℓ_pos) hq
    obtain ⟨pts, hmono, hptsE, hsep⟩ := exists_separated_nodes_of_measureReal_pos hμE_pos k
    let δ : ℝ := MeasureTheory.volume.real E / (2 * (k + 1 : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hderiv_b : ∀ r ∈ Finset.range (k + 1),
        ‖iteratedDeriv r R b‖ ≤ 2 * Mm * ℓ + 2 * CLag * ε / δ ^ k := fun r hr ↦ by
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hu_b := abs_iteratedDeriv_le_of_nodes (Complex.reCLM.contDiff.comp hR_cd)
        hMm_pos.le hℓ_pos.le hℓ_le_one hε.le hδ_pos
        (fun t ↦ by rw [iteratedDeriv_clm_comp Complex.reCLM hR_cd]
                    exact (Complex.abs_re_le_norm _).trans (hR_top t))
        hmono (fun i ↦ (hptsE i).2) hsep
        (fun i ↦ (Complex.abs_re_le_norm _).trans (hptsE i).1.2) hr_le
      have hv_b := abs_iteratedDeriv_le_of_nodes (Complex.imCLM.contDiff.comp hR_cd)
        hMm_pos.le hℓ_pos.le hℓ_le_one hε.le hδ_pos
        (fun t ↦ by rw [iteratedDeriv_clm_comp Complex.imCLM hR_cd]
                    exact (Complex.abs_im_le_norm _).trans (hR_top t))
        hmono (fun i ↦ (hptsE i).2) hsep
        (fun i ↦ (Complex.abs_im_le_norm _).trans (hptsE i).1.2) hr_le
      rw [iteratedDeriv_clm_comp Complex.reCLM hR_cd] at hu_b
      rw [iteratedDeriv_clm_comp Complex.imCLM hR_cd] at hv_b
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add hu_b hv_b).trans (le_of_eq (by dsimp only [CLag]; ring)))
    have hcstar_le : cstar ≤ cstar / 2 + C₁ * ε / δ ^ k := by
      calc cstar = ‖annihilateOp freqs R b‖ := (norm_annihilateOp_trigPoly_erase c ω i₀ b).symm
        _ ≤ A * ∑ r ∈ Finset.range (k + 1), ‖iteratedDeriv r R b‖ := hA_bound R hR_cd b
        _ ≤ A * ∑ _r ∈ Finset.range (k + 1), (2 * Mm * ℓ + 2 * CLag * ε / δ ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hderiv_b) hA_pos.le
        _ = A * (k + 1 : ℝ) * (2 * Mm * ℓ) + C₁ * ε / δ ^ k := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one, C₁]; ring
        _ ≤ cstar / 2 + C₁ * ε / δ ^ k := add_le_add hℓ_small le_rfl
    have hδ_pow : δ ^ k ≤ (2 * C₁ / cstar) * ε := by
      have hmul1 : cstar / 2 * δ ^ k ≤ C₁ * ε :=
        (le_div_iff₀ (pow_pos hδ_pos k)).mp (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ hcstar_pos]; linarith
    have hδ_le : δ ≤ (2 * C₁ / cstar) ^ α * ε ^ α := by
      have hrpow := Real.rpow_le_rpow (pow_nonneg hδ_pos.le k) hδ_pow hα_pos.le
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le,
        show (k : ℝ) * α = 1 from mul_one_div_cancel hk_real_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) hε.le] at hrpow
    have hμ_le_δ : MeasureTheory.volume.real S ≤ (2 * (k + 1 : ℝ) / ℓ) * δ := by
      have h1 : MeasureTheory.volume.real S * ℓ ≤ (2 * (k + 1 : ℝ) / ℓ * δ) * ℓ := by
        have : 2 * (k + 1 : ℝ) * δ = MeasureTheory.volume.real E := by dsimp only [δ]; field_simp
        have : (2 * (k + 1 : ℝ) / ℓ * δ) * ℓ = 2 * (k + 1 : ℝ) * δ := by field_simp
        linarith
      exact le_of_mul_le_mul_right h1 hℓ_pos
    exact hμ_le_δ.trans ((mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans
      (by dsimp only [C]; ring_nf; rfl))

/-- **Uniform unit-interval sublevel measure theorem for complex trigonometric polynomials**:
for any complex trigonometric polynomial `trigPoly c ω` with injective real frequencies `ω` and at
least one non-zero coefficient `c i ≠ 0`, there exist constants `C > 0` and `α > 0` depending only
on `c` and `ω` (independent of `a` and `ε`) such that for every unit interval `[a, a + 1]` and
every `ε > 0`, the Lebesgue measure of `{t ∈ [a, a + 1] | ‖trigPoly c ω t‖ ≤ ε}` is at most
`C * ε ^ α`. -/
theorem exists_sublevel_measure_bound_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤ C * ε ^ α := by
  obtain ⟨i₀, hi₀⟩ := hc
  let freqs : List ℝ := (Finset.univ.erase i₀).toList.map ω
  rcases Nat.eq_zero_or_pos freqs.length with hk0 | hk_pos
  · have hsingle : ∀ t : ℝ, ‖trigPoly c ω t‖ = ‖c i₀‖ := fun t ↦ by
      rw [trigPoly_apply, Finset.sum_eq_single i₀]
      · rw [norm_mul, norm_exp_two_pi_I_mul, mul_one]
      · intro j _ hj
        have hmem : ω j ∈ freqs := List.mem_map_of_mem
          (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        simp [List.length_eq_zero_iff.mp hk0] at hmem
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hc0_pos : 0 < ‖c i₀‖ := norm_pos_iff.mpr hi₀
    refine ⟨max 1 ‖c i₀‖⁻¹, by positivity, 1, zero_lt_one, fun a ε hε ↦ ?_⟩
    rw [Real.rpow_one]
    by_cases hlt : ε < ‖c i₀‖
    · have hempty : {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} = ∅ := by
        ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; rw [hsingle t]; linarith
      rw [hempty, measureReal_empty]; positivity
    · push Not at hlt
      have hIcc_fin : MeasureTheory.volume (Set.Icc a (a + 1)) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hsub : {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ⊆ Set.Icc a (a + 1) :=
        fun _ hx ↦ hx.1
      have hle1 : MeasureTheory.volume.real
          {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤ 1 := by
        refine (measureReal_mono hsub hIcc_fin).trans ?_
        rw [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left]
      have h1 : (1 : ℝ) ≤ ‖c i₀‖⁻¹ * ε := by
        rwa [← inv_mul_cancel₀ hc0_pos.ne', mul_le_mul_iff_right₀ (inv_pos.mpr hc0_pos)]
      exact hle1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))
  · exact exists_sublevel_bound_of_freqs_pos c ω hω hi₀ hk_pos

/-- `ENNReal` outer-measure form of `exists_sublevel_measure_bound_trigPoly` on `[a, a + 1]`. -/
theorem exists_sublevel_volume_bound_trigPoly {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_sublevel_measure_bound_trigPoly c ω hω hc
  refine ⟨C, hC, α, hα, fun a ε hε ↦ ?_⟩
  have hfin : MeasureTheory.volume {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun _ hx ↦ hx.1)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]; exact ENNReal.ofReal_le_ofReal (hbound a hε)

/-- Half-open unit-interval `Set.Ico a (a + 1)` corollary of
`exists_sublevel_measure_bound_trigPoly`. -/
theorem exists_sublevel_measure_bound_trigPoly_Ico {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real {t ∈ Set.Ico a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤ C * ε ^ α := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_sublevel_measure_bound_trigPoly c ω hω hc
  refine ⟨C, hC, α, hα, fun a ε hε ↦ ?_⟩
  have hsub : {t ∈ Set.Ico a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ⊆
      {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} :=
    fun _ ⟨ht1, ht2⟩ ↦ ⟨Set.Ico_subset_Icc_self ht1, ht2⟩
  have hfin : MeasureTheory.volume {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun _ hx ↦ hx.1)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact (measureReal_mono hsub hfin).trans (hbound a hε)

/-- Half-open unit-interval `ENNReal` corollary of `exists_sublevel_volume_bound_trigPoly`. -/
theorem exists_sublevel_volume_bound_trigPoly_Ico {m : ℕ} (c : Fin m → ℂ) (ω : Fin m → ℝ)
    (hω : Function.Injective ω) (hc : ∃ i, c i ≠ 0) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume {t ∈ Set.Ico a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_sublevel_volume_bound_trigPoly c ω hω hc
  refine ⟨C, hC, α, hα, fun a ε hε ↦ ?_⟩
  have hsub : {t ∈ Set.Ico a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} ⊆
      {t ∈ Set.Icc a (a + 1) | ‖trigPoly c ω t‖ ≤ ε} :=
    fun _ ⟨ht1, ht2⟩ ↦ ⟨Set.Ico_subset_Icc_self ht1, ht2⟩
  exact (measure_mono hsub).trans (hbound a hε)

/-! ### Benchmark witnesses and sharpness of hypotheses -/

private lemma injective_zero_one_fin2 : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma not_exists_sublevel_bound_of_unit_measure {f : ℝ → ℂ}
    (hunit : ∀ {ε : ℝ}, 0 ≤ ε →
      MeasureTheory.volume.real {t ∈ Set.Icc (0 : ℝ) 1 | ‖f t‖ ≤ ε} = 1) :
    ¬ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real {t ∈ Set.Icc a (a + 1) | ‖f t‖ ≤ ε} ≤ C * ε ^ α := by
  rintro ⟨C, hC, α, hα, hbound⟩
  let ε : ℝ := (2 * C)⁻¹ ^ (1 / α)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hle := hbound 0 hε; rw [zero_add, hunit hε.le] at hle
  have hrhs : C * ε ^ α = 1 / 2 := by
    dsimp only [ε]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    field_simp
  linarith

/-- Evaluation of the two-mode benchmark trigonometric polynomial
`trigPoly ![1, -1] ![0, 1] t = 1 - exp (2π i t)`. -/
theorem trigPoly_one_sub_exp_apply (t : ℝ) :
    trigPoly (![1, -1] : Fin 2 → ℂ) ![0, 1] t = 1 - Complex.exp (2 * Real.pi * Complex.I * t) := by
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- Positive benchmark witness: `1 - exp (2π i t)` (`trigPoly ![1, -1] ![0, 1]`) has a Lebesgue
measure-zero real zero set (`ℤ`). -/
theorem measure_trigPoly_one_sub_exp_eq_zero :
    MeasureTheory.volume {t : ℝ | trigPoly (![1, -1] : Fin 2 → ℂ) ![0, 1] t = 0} = 0 :=
  measure_trigPoly_eq_zero injective_zero_one_fin2 ⟨0, by simp⟩

/-- Positive benchmark witness: `1 - exp (2π i t)` (`trigPoly ![1, -1] ![0, 1]`) satisfies the
uniform unit-interval sublevel measure estimate. -/
theorem exists_sublevel_measure_bound_trigPoly_one_sub_exp :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real
        {t ∈ Set.Icc a (a + 1) | ‖trigPoly (![1, -1] : Fin 2 → ℂ) ![0, 1] t‖ ≤ ε} ≤ C * ε ^ α :=
  exists_sublevel_measure_bound_trigPoly (![1, -1] : Fin 2 → ℂ) ![0, 1]
    injective_zero_one_fin2 ⟨0, by simp⟩

/-- Sharpness of `hc : ∃ i, c i ≠ 0`: when `c = 0`, every sublevel set on `[0, 1]` for `ε ≥ 0`
has full Lebesgue measure `1`. -/
theorem measureReal_sublevel_trigPoly_zero_coeff {m : ℕ} (ω : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real {t ∈ Set.Icc (0 : ℝ) 1 | ‖trigPoly (0 : Fin m → ℂ) ω t‖ ≤ ε} = 1 := by
  rw [show {t ∈ Set.Icc (0 : ℝ) 1 | ‖trigPoly (0 : Fin m → ℂ) ω t‖ ≤ ε} = Set.Icc 0 1 by
    ext t; simp [hε], Real.volume_real_Icc_of_le zero_le_one, sub_zero]

/-- Sharpness of `hc : ∃ i, c i ≠ 0`: even for injective frequencies `![0] : Fin 1 → ℝ`, zero
coefficients refute any power-type sublevel bound `C * ε ^ α` as `ε → 0⁺`. -/
theorem not_exists_sublevel_measure_bound_trigPoly_zero_coeff :
    ¬ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real
        {t ∈ Set.Icc a (a + 1) | ‖trigPoly (0 : Fin 1 → ℂ) ![0] t‖ ≤ ε} ≤ C * ε ^ α :=
  not_exists_sublevel_bound_of_unit_measure (measureReal_sublevel_trigPoly_zero_coeff ![0])

/-- Cancellation of duplicate frequencies: `trigPoly ![1, -1] ![1, 1]` vanishes identically. -/
@[simp] theorem trigPoly_cancel_dup_freq : trigPoly (![1, -1] : Fin 2 → ℂ) ![1, 1] = 0 := by
  ext t; simp [Fin.sum_univ_two]

/-- Sharpness of `hω : Function.Injective ω`: for non-injective frequencies `ω = ![1, 1]` and
non-zero coefficients `c = ![1, -1]`, every sublevel set on `[0, 1]` (`ε ≥ 0`) has measure `1`. -/
theorem measureReal_sublevel_trigPoly_dup_freq {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real
      {t ∈ Set.Icc (0 : ℝ) 1 | ‖trigPoly (![1, -1] : Fin 2 → ℂ) ![1, 1] t‖ ≤ ε} = 1 := by
  rw [show {t ∈ Set.Icc (0 : ℝ) 1 | ‖trigPoly (![1, -1] : Fin 2 → ℂ) ![1, 1] t‖ ≤ ε} =
      Set.Icc 0 1 by ext t; simp [hε], Real.volume_real_Icc_of_le zero_le_one, sub_zero]

/-- Sharpness of `hω : Function.Injective ω`: non-injective frequencies `ω = ![1, 1]` with non-zero
coefficients `c = ![1, -1]` refute any power-type sublevel bound `C * ε ^ α` as `ε → 0⁺`. -/
theorem not_exists_sublevel_measure_bound_trigPoly_dup_freq :
    ¬ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (a : ℝ) {ε : ℝ}, 0 < ε →
      MeasureTheory.volume.real
        {t ∈ Set.Icc a (a + 1) | ‖trigPoly (![1, -1] : Fin 2 → ℂ) ![1, 1] t‖ ≤ ε} ≤ C * ε ^ α :=
  not_exists_sublevel_bound_of_unit_measure measureReal_sublevel_trigPoly_dup_freq

end PaperLib.Gabor
