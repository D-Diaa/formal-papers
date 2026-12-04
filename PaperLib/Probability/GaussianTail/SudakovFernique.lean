module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Probability.GaussianTail.GaussianGuerra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sudakov–Fernique Gaussian Comparison Inequality

This module formalizes the shifted Sudakov–Fernique comparison inequality from standard Lean
axioms, first for finite-dimensional centered Gaussian vectors and then for almost-surely
continuous centered Gaussian processes on compact second-countable spaces, together with exact
equality under matching increment variances and a strict-inequality witness on `Bool`.

## Main declarations

- `ProbabilityTheory.integral_iSup_add_le_of_hasGaussianLaw`: finite-dimensional shifted
  Sudakov–Fernique comparison inequality.
- `ProbabilityTheory.integral_iSup_add_le`, `ProbabilityTheory.integral_iSup_le`: shifted and
  unshifted Sudakov–Fernique comparison inequalities for almost-surely continuous centered
  Gaussian processes on compact second-countable nonempty spaces.
- `ProbabilityTheory.integral_iSup_eq_of_sub_sq_eq`,
  `ProbabilityTheory.exists_sudakov_fernique_strict_witness`: exact equality under matching
  increment variances and strict-inequality witness on `Bool`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Shifted Sudakov–Fernique comparison inequality (finite index sets) -/

section SudakovFerniqueFinite

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u := by
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i)) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  exact hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · simp only [Finset.sup'_insert hse]
      exact (hf a (mem_insert_self a s)).max (ih hse fun i hi ↦ hf i (mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using hf a (mem_singleton_self a)

private lemma sum_diag_sub_outer_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (D : ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, w i * ((if i = j then 1 else 0) - w j) * D i j =
      ∑ i : ι, w i * D i i - ∑ i : ι, ∑ j : ι, w i * w j * D i j := by
  have hterm (i : ι) : (∑ j : ι, w i * ((if i = j then 1 else 0) - w j) * D i j) =
      w i * D i i - ∑ j : ι, w i * w j * D i j := by
    rw [show (∑ j : ι, w i * ((if i = j then 1 else 0) - w j) * D i j) =
        ∑ j : ι, (w i * (if i = j then 1 else 0) * D i j - w i * w j * D i j) from
      Finset.sum_congr rfl fun j _ ↦ by ring, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp
  simp_rw [hterm, Finset.sum_sub_distrib]

private lemma sum_mul_sub_sq_eq {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : ∑ i : ι, p i = 1) (hq : ∑ j : ι, q j = 1) (D : ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, p i * q j * (D i i + D j j - 2 * D i j) =
      (∑ i : ι, p i * D i i) + (∑ j : ι, q j * D j j) -
        2 * (∑ i : ι, ∑ j : ι, p i * q j * D i j) := by
  have hin (i : ι) : (∑ j : ι, p i * q j * (D i i + D j j - 2 * D i j)) =
      (∑ j : ι, p i * q j * D i i) + (∑ j : ι, p i * q j * D j j) -
        (∑ j : ι, 2 * (p i * q j * D i j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ha : ∑ i : ι, ∑ j : ι, p i * q j * D i i = ∑ i : ι, p i * D i i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (∑ j : ι, p i * q j * D i i) = (p i * D i i) * ∑ j : ι, q j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hq, mul_one]
  have hb : ∑ i : ι, ∑ j : ι, p i * q j * D j j = ∑ j : ι, q j * D j j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (∑ i : ι, p i * q j * D j j) = (q j * D j j) * ∑ i : ι, p i by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hp, mul_one]
  rw [ha, hb]

private lemma sudakov_hessian_sum_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 ≤ β) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    {D : ι → ι → ℝ} (hD_neg : ∀ i j, D i i + D j j - 2 * D i j ≤ 0) :
    ∑ i : ι, ∑ j : ι, (β * w i * ((if i = j then 1 else 0) - w j)) * D i j ≤ 0 := by
  have h1 : (∑ i : ι, ∑ j : ι, (β * w i * ((if i = j then 1 else 0) - w j)) * D i j) =
      β * ∑ i : ι, ∑ j : ι, w i * ((if i = j then 1 else 0) - w j) * D i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 := sum_mul_sub_sq_eq hw_sum hw_sum D
  rw [h1, sum_diag_sub_outer_eq,
    show β * (∑ i : ι, w i * D i i - ∑ i : ι, ∑ j : ι, w i * w j * D i j) =
      (β / 2) * ∑ i : ι, ∑ j : ι, w i * w j * (D i i + D j j - 2 * D i j) by rw [h2]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw_nn i) (hw_nn j)) (hD_neg i j))

private lemma abs_softmax_hessian_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 ≤ β) (u : ι → ℝ) (i j : ι) :
    |β * Finset.univ.softmax u i * ((if i = j then 1 else 0) - Finset.univ.softmax u j)| ≤
      2 * β := by
  have hsi0 : 0 ≤ Finset.univ.softmax u i := Finset.univ.softmax_nonneg u i
  have hsi1 : Finset.univ.softmax u i ≤ 1 := Finset.univ.softmax_le_one u (Finset.mem_univ i)
  have hsj0 : 0 ≤ Finset.univ.softmax u j := Finset.univ.softmax_nonneg u j
  have hsj1 : Finset.univ.softmax u j ≤ 1 := Finset.univ.softmax_le_one u (Finset.mem_univ j)
  rw [mul_assoc, abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_nonneg hsi0]
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hsi1).trans
    ((abs_sub _ _).trans ?_)) hβ).trans_eq (mul_comm β 2)
  have hite : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  rw [abs_of_nonneg hsj0]; linarith

private lemma logSumExp_linear_sandwich {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) (u : ι → ℝ) :
    (⨆ i : ι, u i) ≤ β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * u i) ∧
      β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * u i) ≤
        (⨆ i : ι, u i) + β⁻¹ * Real.log (Fintype.card ι : ℝ) := by
  have hsup_β : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β * u i) =
      β * Finset.univ.sup' Finset.univ_nonempty u := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ i)) hβ.le) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    rw [hi₀]; exact Finset.le_sup' (fun k ↦ β * u k) (Finset.mem_univ i₀)
  have h1 := Finset.sup'_le_logSumExp Finset.univ_nonempty (fun i ↦ β * u i)
  have h2 := Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun i ↦ β * u i)
  rw [hsup_β] at h1 h2; rw [ciSup_eq_sup'_univ]
  refine ⟨?_, (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβ.le)).trans_eq
    (by rw [mul_add, inv_mul_cancel_left₀ hβ.ne', Finset.card_univ])⟩
  rw [← inv_mul_cancel_left₀ hβ.ne' (Finset.univ.sup' Finset.univ_nonempty u)]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)

private lemma integrable_iSup_linear_of_hasGaussianLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Finite ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : ι → ℝ) (c : ℝ) {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ⨆ i : ι, (b i + c * X ω i)) P := by
  classical
  have := Fintype.ofFinite ι
  have hcont : Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, (b i + c * v i)) := by
    rw [show (fun v : ι → ℝ ↦ ⨆ i : ι, (b i + c * v i)) =
        fun v ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ b i + c * v i) from
      funext fun v ↦ ciSup_eq_sup'_univ _]
    exact continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_const |b i|).add
      (((hX.eval i).memLp_two.integrable one_le_two).norm.const_mul |c|)).mono'
    (hcont.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ciSup_eq_sup'_univ]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + c * X ω i)
  rw [hi₀]; exact ((abs_add_le _ _).trans (by rw [abs_mul])).trans
    (Finset.single_le_sum (f := fun i ↦ |b i| + |c| * |X ω i|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))

private lemma hasFDerivAt_logSumExp_linear {ι : Type*} [Fintype ι] [Nonempty ι]
    (β c : ℝ) (hβ : β ≠ 0) (b : ι → ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ ↦ β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + c * v i)))
      (∑ i : ι, (c * Finset.univ.softmax (fun k ↦ β * (b k + c * x k)) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have hf (i : ι) : HasFDerivAt (fun v : ι → ℝ ↦ β * (b i + c * v i))
      ((β * c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x)
    simpa [mul_assoc, smul_smul] using ((hp.const_mul c).const_add (b i)).const_mul β
  have hsum : HasFDerivAt (fun v : ι → ℝ ↦ ∑ i : ι, Real.exp (β * (b i + c * v i)))
      (∑ i : ι, Real.exp (β * (b i + c * x i)) •
        ((β * c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).exp
  have hZ : ∑ i : ι, Real.exp (β * (b i + c * x i)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [show (fun v : ι → ℝ ↦ β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + c * v i))) =
      fun v ↦ β⁻¹ * Real.log (∑ i : ι, Real.exp (β * (b i + c * v i))) from
    funext fun v ↦ by simp [Finset.logSumExp_def]]
  refine ((hsum.log hZ).const_mul β⁻¹).congr_fderiv ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, Finset.softmax_apply]
  congr 1; field_simp [hβ, hZ]

private lemma hasFDerivAt_softmax_linear {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (β c : ℝ) (b : ι → ℝ) (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun v : ι → ℝ ↦ Finset.univ.softmax (fun k ↦ β * (b k + c * v k)) i)
      (∑ j : ι, (c * β * Finset.univ.softmax (fun k ↦ β * (b k + c * x k)) i *
        ((if i = j then 1 else 0) -
          Finset.univ.softmax (fun k ↦ β * (b k + c * x k)) j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
  have hf (k : ι) : HasFDerivAt (fun v : ι → ℝ ↦ β * (b k + c * v k))
      ((β * c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) x := by
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).hasFDerivAt (x := x)
    simpa [mul_assoc, smul_smul] using ((hp.const_mul c).const_add (b k)).const_mul β
  let e : ι → ℝ := fun k ↦ Real.exp (β * (b k + c * x k))
  let Z : ℝ := ∑ k : ι, e k
  have hZ : Z ≠ 0 := (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hsum : HasFDerivAt (fun v : ι → ℝ ↦ ∑ k : ι, Real.exp (β * (b k + c * v k)))
      (∑ k : ι, e k • ((β * c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hf k).exp
  rw [show (fun v : ι → ℝ ↦ Finset.univ.softmax (fun k ↦ β * (b k + c * v k)) i) =
      fun v ↦ Real.exp (β * (b i + c * v i)) *
        (∑ k : ι, Real.exp (β * (b k + c * v k)))⁻¹ from
    funext fun v ↦ by rw [Finset.softmax_apply, div_eq_mul_inv]]
  refine ((hf i).exp.mul ((hasFDerivAt_inv hZ).comp x hsum)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.softmax_apply]
  have hterm1 : (∑ j : ι, (c * β * (e i / Z) * ((if i = j then 1 else 0) - e j / Z)) * v j) =
      (c * β * (e i / Z)) * (v i - (∑ j : ι, e j * v j) / Z) := by
    have h1 (j : ι) : (c * β * (e i / Z) * ((if i = j then 1 else 0) - e j / Z)) * v j =
        (c * β * (e i / Z)) * ((if i = j then 1 else 0) * v j - (e j * v j) / Z) := by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_div]
    congr 2
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp
  have hterm2 : (∑ j : ι, e j * (β * c * v j)) = (β * c) * ∑ j : ι, e j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm1]
  change e i * ((∑ j : ι, e j * (β * c * v j)) * -(Z ^ 2)⁻¹) + Z⁻¹ * (e i * (β * c * v i)) =
    c * β * (e i / Z) * (v i - (∑ j : ι, e j * v j) / Z)
  rw [hterm2]; field_simp [hZ]; ring

/-- **Shifted Sudakov–Fernique comparison inequality (finite index sets)**: if centered Gaussian
vectors `X` and `Y` indexed by a nonempty finite type `ι` satisfy
$\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all $i, j \in \iota$, then for
every deterministic drift $b : \iota \to \mathbb{R}$,
$\mathbb{E}[\sup_{i \in \iota} (b_i + X_i)] \le \mathbb{E}[\sup_{i \in \iota} (b_i + Y_i)]$. -/
theorem integral_iSup_add_le_of_hasGaussianLaw {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι] [Nonempty ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (b : ι → ℝ)
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j : ι, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂) :
    ∫ ω, (⨆ i : ι, (b i + X ω i)) ∂P₁ ≤ ∫ ω, (⨆ i : ι, (b i + Y ω i)) ∂P₂ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨AX, hAX_sa, hAX_sq, hmapX⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  obtain ⟨AY, hAY_sa, hAY_sq, hmapY⟩ := exists_cov_sqrt_pi_gaussianReal hY hEY
  refine integral_le_of_sand_approx (C := Real.log (Fintype.card ι : ℝ))
    (by simpa using integrable_iSup_linear_of_hasGaussianLaw b 1 hX)
    (by simpa using integrable_iSup_linear_of_hasGaussianLaw b 1 hY)
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) fun β hβ_pos ↦ ?_
  let F (x : ι → ℝ) : ℝ := β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (b i + x i))
  let gF (x : ι → ℝ) (i : ι) : ℝ := Finset.univ.softmax (fun k ↦ β * (b k + x k)) i
  let hF (x : ι → ℝ) (i j : ι) : ℝ := β * gF x i * ((if i = j then 1 else 0) - gF x j)
  have hF_sand (x : ι → ℝ) : (⨆ i : ι, (b i + x i)) ≤ F x ∧
      F x ≤ (⨆ i : ι, (b i + x i)) + β⁻¹ * Real.log (Fintype.card ι : ℝ) :=
    logSumExp_linear_sandwich hβ_pos (fun i ↦ b i + x i)
  have hF_fderiv (x : ι → ℝ) : HasFDerivAt F
      (∑ i : ι, gF x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    simpa [F, gF] using hasFDerivAt_logSumExp_linear β 1 hβ_pos.ne' b x
  have hgF_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ gF z i)
      (∑ j : ι, hF x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    simpa [gF, hF] using hasFDerivAt_softmax_linear β 1 b x i
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_fderiv x).continuousAt
  have hgF_cont (i : ι) : Continuous (fun x ↦ gF x i) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgF_fderiv x i).continuousAt
  have hhF_cont (i j : ι) : Continuous (fun x ↦ hF x i j) := by
    have := hgF_cont i; have := hgF_cont j; dsimp only [hF]; fun_prop
  have hF_bnd (x : ι → ℝ) :
      |F x| ≤ ((∑ i : ι, |b i|) + β⁻¹ * Real.log (Fintype.card ι : ℝ)) +
        1 * ∑ i : ι, |x i| := by
    have hsup_abs : |⨆ i : ι, (b i + x i)| ≤ ∑ i : ι, (|b i| + |x i|) := by
      rw [ciSup_eq_sup'_univ]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ b i + x i)
      rw [hi₀]; exact (abs_add_le _ _).trans (Finset.single_le_sum
        (f := fun i ↦ |b i| + |x i|) (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))
    rw [abs_le]
    have : 0 ≤ β⁻¹ * Real.log (Fintype.card ι : ℝ) := by positivity
    have : ∑ i : ι, (|b i| + |x i|) = (∑ i : ι, |b i|) + ∑ i : ι, |x i| :=
      Finset.sum_add_distrib
    exact ⟨by linarith [(hF_sand x).1, (abs_le.mp hsup_abs).1],
      by linarith [(hF_sand x).2, (abs_le.mp hsup_abs).2]⟩
  have hgF_bnd (x : ι → ℝ) (i : ι) : |gF x i| ≤ max 1 (2 * β) := by
    rw [abs_of_nonneg (Finset.univ.softmax_nonneg _ i)]
    exact (Finset.univ.softmax_le_one _ (Finset.mem_univ i)).trans (le_max_left _ _)
  have hhF_bnd (x : ι → ℝ) (i j : ι) : |hF x i j| ≤ max 1 (2 * β) :=
    (abs_softmax_hessian_entry_le hβ_pos.le (fun k ↦ β * (b k + x k)) i j).trans
      (le_max_right _ _)
  have hguerra := integral_guerra_comp_le_of_hessian hAX_sa hAX_sq hAY_sa hAY_sq
    F gF hF hF_cont hgF_cont hhF_cont hF_fderiv hgF_fderiv zero_le_one hF_bnd hgF_bnd hhF_bnd
    fun x ↦ sudakov_hessian_sum_nonpos hβ_pos.le
      (fun i ↦ Finset.univ.softmax_nonneg _ i) (Finset.univ.sum_softmax Finset.univ_nonempty _)
      (cov_sub_matrix_neg_type hX hEX hY hEY hinc)
  rw [← integral_comp_cov_sqrt_pi hX hmapX hF_cont,
    ← integral_comp_cov_sqrt_pi hY hmapY hF_cont] at hguerra
  exact ⟨fun ω ↦ F (X ω), fun ω ↦ F (Y ω), integrable_comp_linear_bound hX hF_cont hF_bnd,
    integrable_comp_linear_bound hY hF_cont hF_bnd,
    fun ω ↦ (hF_sand (X ω)).1, fun ω ↦ (hF_sand (Y ω)).2, hguerra⟩

end SudakovFerniqueFinite

/-! ### Extension to almost-surely continuous Gaussian processes on compact spaces -/

section SudakovFerniqueProcess

/-- **Shifted Sudakov–Fernique comparison inequality (compact continuous Gaussian processes)**:
if centered Gaussian processes `X` and `Y` on a compact second-countable nonempty space `T`
have almost-surely continuous sample paths, satisfy
$\mathbb{E}[(X_s - X_t)^2] \le \mathbb{E}[(Y_s - Y_t)^2]$ for all $s, t \in T$, and have
integrable suprema of $|X|$ and $|Y|$, then for every continuous drift $m : T \to \mathbb{R}$,
$\mathbb{E}[\sup_{t \in T} (X_t + m(t))] \le \mathbb{E}[\sup_{t \in T} (Y_t + m(t))]$. -/
theorem integral_iSup_add_le {T Ω₁ Ω₂ : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous fun t ↦ X t ω)
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous fun t ↦ Y t ω)
    (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (m : T → ℝ) (hm : Continuous m)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂) :
    ∫ ω, (⨆ t : T, (X t ω + m t)) ∂P₁ ≤ ∫ ω, (⨆ t : T, (Y t ω + m t)) ∂P₂ := by
  obtain ⟨S, hS_ne, _, hS_tend⟩ := exists_dense_finset_exhaustion T
  obtain ⟨t_m, _, ht_m⟩ := continuous_exists_eq_ciSup hm.norm
  let M_m : ℝ := ‖m t_m‖
  have hm_bnd (t : T) : |m t| ≤ M_m := by simpa [Real.norm_eq_abs, M_m] using ht_m t
  have hfin (n : ℕ) :
      ∫ ω, (⨆ i : S n, (X i ω + m i)) ∂P₁ ≤ ∫ ω, (⨆ i : S n, (Y i ω + m i)) ∂P₂ := by
    have : Nonempty (S n) := (hS_ne n).to_subtype
    convert integral_iSup_add_le_of_hasGaussianLaw (fun i : S n ↦ m i)
      (hX.hasGaussianLaw (S n)) (fun i ↦ hEX i) (hY.hasGaussianLaw (S n)) (fun i ↦ hEY i)
      (fun i j ↦ hinc i j) using 2 <;>
      ext ω <;> congr 1 <;> ext i <;> exact add_comm _ _
  exact le_of_tendsto_of_tendsto
    (tendsto_integral_ciSup_exhaustion hS_ne hS_tend hm hm_bnd hX hX_cont hX_int)
    (tendsto_integral_ciSup_exhaustion hS_ne hS_tend hm hm_bnd hY hY_cont hY_int)
    (.of_forall hfin)

/-- **Sudakov–Fernique comparison inequality (compact continuous Gaussian processes)**:
if centered Gaussian processes `X` and `Y` on a compact second-countable nonempty space `T`
have almost-surely continuous sample paths, satisfy
$\mathbb{E}[(X_s - X_t)^2] \le \mathbb{E}[(Y_s - Y_t)^2]$ for all $s, t \in T$, and have
integrable suprema of $|X|$ and $|Y|$, then
$\mathbb{E}[\sup_{t \in T} X_t] \le \mathbb{E}[\sup_{t \in T} Y_t]$. -/
theorem integral_iSup_le {T Ω₁ Ω₂ : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous fun t ↦ X t ω)
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous fun t ↦ Y t ω)
    (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂) :
    ∫ ω, (⨆ t : T, X t ω) ∂P₁ ≤ ∫ ω, (⨆ t : T, Y t ω) ∂P₂ := by
  simpa only [add_zero] using integral_iSup_add_le
    hX hEX hX_cont hX_int hY hEY hY_cont hY_int (fun _ : T ↦ (0 : ℝ)) continuous_const hinc

end SudakovFerniqueProcess

/-! ### Sharpness under matching increment variances and strict-inequality witness -/

section Witnesses

/-- **Sharpness of Sudakov–Fernique under identical increment variances**: if two almost-surely
continuous centered Gaussian processes `X` and `Y` on a compact second-countable nonempty space
`T` have identical increment second moments $\mathbb{E}[(X_s - X_t)^2] = \mathbb{E}[(Y_s -
Y_t)^2]$ for all $s, t \in T$ and integrable suprema of $|X|$ and $|Y|$, then
$\mathbb{E}[\sup_{t \in T} X_t] = \mathbb{E}[\sup_{t \in T} Y_t]$. -/
theorem integral_iSup_eq_of_sub_sq_eq {T Ω₁ Ω₂ : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous fun t ↦ X t ω)
    (hX_int : Integrable (fun ω ↦ ⨆ t : T, |X t ω|) P₁)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous fun t ↦ Y t ω)
    (hY_int : Integrable (fun ω ↦ ⨆ t : T, |Y t ω|) P₂)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ = ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂) :
    ∫ ω, (⨆ t : T, X t ω) ∂P₁ = ∫ ω, (⨆ t : T, Y t ω) ∂P₂ := le_antisymm
    (integral_iSup_le hX hEX hX_cont hX_int hY hEY hY_cont hY_int fun s t ↦ (hinc s t).le)
    (integral_iSup_le hY hEY hY_cont hY_int hX hEX hX_cont hX_int fun s t ↦ (hinc s t).ge)

/-- **Non-vacuity and strict-inequality witness on `Bool`**: there exist centered Gaussian
vectors `X` and `Y` indexed by `Bool` with
$\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all $i, j \in \mathrm{Bool}$ and
strict inequality
$\mathbb{E}[\sup_{i \in \mathrm{Bool}} X_i] < \mathbb{E}[\sup_{i \in \mathrm{Bool}} Y_i]$. -/
theorem exists_sudakov_fernique_strict_witness :
    ∃ (X : Unit → Bool → ℝ) (Y : ℝ → Bool → ℝ),
      HasGaussianLaw X (Measure.dirac ()) ∧ (∀ i, ∫ ω, X ω i ∂Measure.dirac () = 0) ∧
      HasGaussianLaw Y (gaussianReal 0 1) ∧ (∀ i, ∫ z, Y z i ∂gaussianReal 0 1 = 0) ∧
      (∀ i j : Bool,
        ∫ ω, (X ω i - X ω j) ^ 2 ∂Measure.dirac () ≤
          ∫ z, (Y z i - Y z j) ^ 2 ∂gaussianReal 0 1) ∧
      ∫ ω, (⨆ i : Bool, X ω i) ∂Measure.dirac () <
        ∫ z, (⨆ i : Bool, Y z i) ∂gaussianReal 0 1 := by
  let X : Unit → Bool → ℝ := fun _ ↦ 0
  let Y : ℝ → Bool → ℝ := fun z b ↦ if b then z else 0
  have hX : HasGaussianLaw X (Measure.dirac ()) :=
    ⟨measurable_const.aemeasurable, by rw [Measure.map_dirac' measurable_const]; infer_instance⟩
  have hY : HasGaussianLaw Y (gaussianReal 0 1) := by
    let L : ℝ →L[ℝ] (Bool → ℝ) :=
      { toFun z b := if b then z else 0
        map_add' _ _ := by ext b; cases b <;> simp
        map_smul' _ _ := by ext b; cases b <;> simp
        cont := continuous_pi fun b ↦ by
          cases b <;> [exact continuous_const; exact continuous_id] }
    exact (⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩ :
      HasGaussianLaw id (gaussianReal 0 1)).map_fun L
  refine ⟨X, Y, hX, fun i ↦ by simp [X], hY,
    fun i ↦ by cases i <;> simp [Y, integral_id_gaussianReal], fun i j ↦ by
      simp only [X, Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_const, probReal_univ, one_smul]
      exact integral_nonneg fun z ↦ sq_nonneg _, ?_⟩
  have hsupY (z : ℝ) : (⨆ i : Bool, Y z i) = max 0 z := by
    have hb : BddAbove (Set.range (Y z)) := ⟨max 0 z, by rintro _ ⟨b, rfl⟩; cases b <;> simp [Y]⟩
    exact le_antisymm (ciSup_le fun b ↦ by cases b <;> simp [Y])
      (max_le (by simpa [Y] using le_ciSup hb false) (by simpa [Y] using le_ciSup hb true))
  simp_rw [hsupY, integral_dirac]; rw [show (⨆ i : Bool, X () i) = 0 by simp [X]]
  by_contra hle; push Not at hle
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ le_max_left _ _)
    ((integrable_const 0).sup
      ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two))).mp
    (le_antisymm hle (integral_nonneg fun _ ↦ le_max_left _ _))
  have hnull : gaussianReal 0 1 {z : ℝ | max 0 z ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae; exact hae
  exact absurd (measure_mono_null (fun z (hz : z ∈ Set.Ioo (0 : ℝ) 1) ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, max_eq_left_iff, not_le]; exact hz.1)
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero hnull))
    (by simp : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1)).ne'

end Witnesses

end ProbabilityTheory
