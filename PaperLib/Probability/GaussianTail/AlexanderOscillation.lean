module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Probability.GaussianTail.GaussianGuerra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Alexander's Convex Oscillation Comparison Inequality

This module formalizes Alexander's (1985) convex oscillation comparison inequality, first for
finite-dimensional centered Gaussian vectors and then for almost-surely continuous centered
Gaussian processes on compact second-countable nonempty spaces.

## Main declarations

- `ProbabilityTheory.integral_convex_iSup_sub_le_of_hasGaussianLaw`: finite-dimensional Alexander
  convex oscillation comparison inequality.
- `ProbabilityTheory.integral_convex_iSup_sub_le`: Alexander's convex oscillation comparison
  inequality for almost-surely continuous centered Gaussian processes on compact second-countable
  nonempty spaces.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Private oscillation, softmax, and piecewise-linear approximation helpers -/

section AlexanderHelpers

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
      subst hse; simpa using hf a (mem_singleton_self a)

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

private lemma iSup_sub_eq_iSup_add_iSup_neg {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → ℝ) :
    (⨆ i : ι, ⨆ j : ι, (x i - x j)) = (⨆ i : ι, x i) + (⨆ j : ι, (-x j)) := by
  have := Fintype.ofFinite ι
  have hinner (i : ι) : (⨆ j : ι, (x i - x j)) = x i + (⨆ j : ι, (-x j)) := by
    simp only [sub_eq_add_neg]
    refine le_antisymm (ciSup_le fun j ↦ by
      gcongr; exact le_ciSup (Finite.bddAbove_range fun k : ι ↦ -x k) j) ?_
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ -x j)
    rw [(ciSup_eq_sup'_univ _).trans hj₀]
    exact le_ciSup (Finite.bddAbove_range fun k : ι ↦ x i + -x k) j₀
  simp_rw [hinner]
  refine le_antisymm (ciSup_le fun i ↦ by gcongr; exact le_ciSup (Finite.bddAbove_range x) i) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  rw [(ciSup_eq_sup'_univ _).trans hi₀]
  exact le_ciSup (Finite.bddAbove_range fun k : ι ↦ x k + ⨆ j : ι, (-x j)) i₀

private lemma iSup_sub_nonneg {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → ℝ) :
    0 ≤ ⨆ i : ι, ⨆ j : ι, (v i - v j) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  calc (0 : ℝ) = v i₀ - v i₀ := (sub_self _).symm
    _ ≤ ⨆ j : ι, (v i₀ - v j) := le_ciSup (Finite.bddAbove_range fun j : ι ↦ v i₀ - v j) i₀
    _ ≤ _ := le_ciSup (Finite.bddAbove_range fun i : ι ↦ ⨆ j : ι, (v i - v j)) i₀

private lemma integrable_max_iSup_sub_of_hasGaussianLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (u : ℝ) :
    Integrable (fun ω ↦ max ((⨆ i : ι, ⨆ j : ι, (X ω i - X ω j)) - u) 0) P := by
  classical
  have := Fintype.ofFinite ι
  let F (x : ι → ℝ) : ℝ := max ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0
  have hF_eq : F = fun x ↦ max (Finset.univ.sup' Finset.univ_nonempty x +
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -x j) - u) 0 := by
    ext x; dsimp only [F]
    rw [iSup_sub_eq_iSup_add_iSup_neg, ciSup_eq_sup'_univ, ciSup_eq_sup'_univ]
  have hF_cont : Continuous F := by
    rw [hF_eq]
    exact ((continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ continuous_apply i).add
      (continuous_finset_sup' Finset.univ_nonempty fun j _ ↦
        (continuous_apply j).neg)).sub continuous_const |>.max continuous_const
  refine integrable_comp_linear_bound hX hF_cont (C₀ := |u|) (C₁ := 2) fun x ↦ ?_
  have hF_nn : 0 ≤ F x := le_max_right _ _
  have hosc_le : (⨆ i : ι, ⨆ j : ι, (x i - x j)) ≤ 2 * ∑ i : ι, |x i| :=
    ciSup_le fun i ↦ ciSup_le fun j ↦ by
      have hi := Finset.single_le_sum (f := fun k : ι ↦ |x k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hj := Finset.single_le_sum (f := fun k : ι ↦ |x k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (x i), neg_le_abs (x j)]
  rw [abs_of_nonneg hF_nn]
  exact max_le (by linarith [neg_le_abs u]) (by positivity)

private lemma integral_sub_const_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (c : ℝ) :
    ∫ ω, (f ω - c) ∂P = (∫ ω, f ω ∂P) - c := by
  rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul]

end AlexanderHelpers

/-! ### Alexander's convex oscillation comparison inequality -/

section AlexanderOscillation

private lemma alexander_hessian_sum_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β ψ' ψ'' : ℝ} (hψ''_nn : 0 ≤ ψ'') (hψ''_le : ψ'' ≤ β * ψ')
    {p q : ι → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1)
    (hq_nn : ∀ j, 0 ≤ q j) (hq_sum : ∑ j : ι, q j = 1)
    {D : ι → ι → ℝ} (hD_sym : ∀ i j, D i j = D j i)
    (hD_neg : ∀ i j, D i i + D j j - 2 * D i j ≤ 0) :
    ∑ i : ι, ∑ j : ι, (ψ'' * (p i - q i) * (p j - q j) +
        ψ' * (β * p i * ((if i = j then 1 else 0) - p j) +
          β * q i * ((if i = j then 1 else 0) - q j))) * D i j ≤ 0 := by
  let Δ : ι → ι → ℝ := fun i j ↦ D i i + D j j - 2 * D i j
  have hpp := sum_mul_sub_sq_eq hp_sum hp_sum D
  have hqq := sum_mul_sub_sq_eq hq_sum hq_sum D
  have hpq := sum_mul_sub_sq_eq hp_sum hq_sum D
  have hsym : ∑ i : ι, ∑ j : ι, q i * p j * D i j = ∑ i : ι, ∑ j : ι, p i * q j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hD_sym j i]; ring
  have hfirst : ∑ i : ι, ∑ j : ι, (p i - q i) * (p j - q j) * D i j =
      (∑ i : ι, ∑ j : ι, p i * q j * Δ i j) -
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (p i * p j + q i * q j) * Δ i j := by
    rw [show (∑ i : ι, ∑ j : ι, (p i - q i) * (p j - q j) * D i j) =
        (∑ i : ι, ∑ j : ι, p i * p j * D i j) + (∑ i : ι, ∑ j : ι, q i * q j * D i j) -
          ((∑ i : ι, ∑ j : ι, p i * q j * D i j) + (∑ i : ι, ∑ j : ι, q i * p j * D i j)) by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring, hsym]
    simp_rw [add_mul, Finset.sum_add_distrib]; dsimp only [Δ] at *; linarith
  have hsp : ∑ i : ι, ∑ j : ι, p i * ((if i = j then 1 else 0) - p j) * D i j =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, p i * p j * Δ i j := by
    rw [sum_diag_sub_outer_eq]; dsimp only [Δ]; linarith
  have hsq : ∑ i : ι, ∑ j : ι, q i * ((if i = j then 1 else 0) - q j) * D i j =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, q i * q j * Δ i j := by
    rw [sum_diag_sub_outer_eq]; dsimp only [Δ]; linarith
  rw [show (∑ i : ι, ∑ j : ι, (ψ'' * (p i - q i) * (p j - q j) +
        ψ' * (β * p i * ((if i = j then 1 else 0) - p j) +
          β * q i * ((if i = j then 1 else 0) - q j))) * D i j) =
      ψ'' * (∑ i : ι, ∑ j : ι, (p i - q i) * (p j - q j) * D i j) +
        (β * ψ') * (∑ i : ι, ∑ j : ι, p i * ((if i = j then 1 else 0) - p j) * D i j) +
        (β * ψ') * (∑ i : ι, ∑ j : ι, q i * ((if i = j then 1 else 0) - q j) * D i j) by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    hfirst, hsp, hsq, show ψ'' * ((∑ i : ι, ∑ j : ι, p i * q j * Δ i j) -
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (p i * p j + q i * q j) * Δ i j) +
        (β * ψ') * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, p i * p j * Δ i j) +
        (β * ψ') * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, q i * q j * Δ i j) =
      ψ'' * ∑ i : ι, ∑ j : ι, p i * q j * Δ i j +
        ((β * ψ' - ψ'') / 2) * ∑ i : ι, ∑ j : ι, (p i * p j + q i * q j) * Δ i j by
    simp_rw [add_mul, Finset.sum_add_distrib]; ring]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hψ''_nn (Finset.sum_nonpos fun i _ ↦
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hp_nn i) (hq_nn j)) (hD_neg i j)))
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (Finset.sum_nonpos fun i _ ↦
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg (mul_nonneg (hp_nn i) (hp_nn j)) (mul_nonneg (hq_nn i) (hq_nn j)))
        (hD_neg i j)))

private lemma integral_max_iSup_sub_le {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι] [Nonempty ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j : ι, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂) (u : ℝ) :
    ∫ ω, max ((⨆ i : ι, ⨆ j : ι, (X ω i - X ω j)) - u) 0 ∂P₁ ≤
      ∫ ω, max ((⨆ i : ι, ⨆ j : ι, (Y ω i - Y ω j)) - u) 0 ∂P₂ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨AX, hAX_sa, hAX_sq, hmapX⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  obtain ⟨AY, hAY_sa, hAY_sq, hmapY⟩ := exists_cov_sqrt_pi_gaussianReal hY hEY
  let C_err : ℝ := 2 * Real.log (Fintype.card ι : ℝ) + Real.log 2
  refine integral_le_of_sand_approx (C := C_err) (integrable_max_iSup_sub_of_hasGaussianLaw hX u)
    (integrable_max_iSup_sub_of_hasGaussianLaw hY u) (add_nonneg (mul_nonneg zero_le_two
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) (Real.log_nonneg (by norm_num)))
    fun β hβ_pos ↦ ?_
  let ψ (z : ℝ) : ℝ := β⁻¹ * Real.log (1 + Real.exp (β * (z - u)))
  let σ (z : ℝ) : ℝ := Real.exp (β * (z - u)) / (1 + Real.exp (β * (z - u)))
  let d2ψ (z : ℝ) : ℝ := β * σ z * (1 - σ z)
  have hψ_deriv (z : ℝ) : HasDerivAt ψ (σ z) z := by
    have hd : HasDerivAt (fun w : ℝ ↦ β * (w - u)) β z := by
      simpa using ((hasDerivAt_id z).sub_const u).const_mul β
    have hp : 0 < 1 + Real.exp (β * (z - u)) := by positivity
    refine (((by simpa using hd.exp.const_add (1 : ℝ) :
      HasDerivAt (fun w ↦ 1 + Real.exp (β * (w - u))) _ z).log hp.ne').const_mul β⁻¹).congr_deriv
      ?_
    dsimp only [σ]; field_simp [hβ_pos.ne', hp.ne']
  have hσ_deriv (z : ℝ) : HasDerivAt σ (d2ψ z) z := by
    have hd : HasDerivAt (fun w : ℝ ↦ β * (w - u)) β z := by
      simpa using ((hasDerivAt_id z).sub_const u).const_mul β
    have hp : 0 < 1 + Real.exp (β * (z - u)) := by positivity
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (β * (w - u)))
        (Real.exp (β * (z - u)) * β) z := by simpa using hd.exp
    refine (h1.div (h1.const_add (1 : ℝ)) hp.ne').congr_deriv ?_
    dsimp only [d2ψ, σ]; field_simp [hp.ne']
  have hσ_mem (z : ℝ) : σ z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,
      (div_le_one (by positivity : 0 < 1 + Real.exp (β * (z - u)))).mpr (by linarith)⟩
  have hψ_sand (z : ℝ) : max (z - u) 0 ≤ ψ z ∧ ψ z ≤ max (z - u) 0 + β⁻¹ * Real.log 2 := by
    refine ⟨?_, ?_⟩
    · rcases le_total (z - u) 0 with hzu | hzu
      · rw [max_eq_right hzu]; exact mul_nonneg (inv_nonneg.mpr hβ_pos.le)
          (Real.log_nonneg (by linarith [Real.exp_pos (β * (z - u))]))
      · rw [max_eq_left hzu]
        have hlog := Real.log_le_log (Real.exp_pos _)
          (by linarith : Real.exp (β * (z - u)) ≤ 1 + Real.exp (β * (z - u)))
        rw [Real.log_exp] at hlog; exact (inv_mul_cancel_left₀ hβ_pos.ne' (z - u)).symm.le.trans
          (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ_pos.le))
    · have h1 : (1 : ℝ) ≤ Real.exp (β * max (z - u) 0) :=
        Real.one_le_exp (mul_nonneg hβ_pos.le (le_max_right _ _))
      have h2 : Real.exp (β * (z - u)) ≤ Real.exp (β * max (z - u) 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ_pos.le)
      have hlog := Real.log_le_log (by positivity : 0 < 1 + Real.exp (β * (z - u)))
        (by linarith : 1 + Real.exp (β * (z - u)) ≤ 2 * Real.exp (β * max (z - u) 0))
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
      exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ_pos.le)).trans_eq
        (by rw [mul_add, inv_mul_cancel_left₀ hβ_pos.ne', add_comm])
  let L (x : ι → ℝ) : ℝ := β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * (0 + 1 * x i)) +
      β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * (0 + (-1) * x j))
  let p (x : ι → ℝ) (i : ι) : ℝ := Finset.univ.softmax (fun k ↦ β * (0 + 1 * x k)) i
  let q (x : ι → ℝ) (j : ι) : ℝ := Finset.univ.softmax (fun k ↦ β * (0 + (-1) * x k)) j
  let F (x : ι → ℝ) : ℝ := ψ (L x); let gF (x : ι → ℝ) (i : ι) : ℝ := σ (L x) * (p x i - q x i)
  let hF (x : ι → ℝ) (i j : ι) : ℝ := d2ψ (L x) * (p x i - q x i) * (p x j - q x j) +
      σ (L x) * (β * p x i * ((if i = j then 1 else 0) - p x j) +
        β * q x i * ((if i = j then 1 else 0) - q x j))
  have hL_fderiv (x : ι → ℝ) : HasFDerivAt L (∑ i : ι, (p x i - q x i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    refine ((hasFDerivAt_logSumExp_linear β 1 hβ_pos.ne' (fun _ ↦ 0) x).add
      (hasFDerivAt_logSumExp_linear β (-1) hβ_pos.ne' (fun _ ↦ 0) x)).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p, q]; rw [← add_smul]; congr 1; simp only [zero_add, one_mul, neg_one_mul]; ring
  have hp_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ p z i)
      (∑ j : ι, (β * p x i * ((if i = j then 1 else 0) - p x j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    simpa [p] using hasFDerivAt_softmax_linear β 1 (fun _ ↦ 0) x i
  have hq_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ q z i)
      (∑ j : ι, (-β * q x i * ((if i = j then 1 else 0) - q x j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    simpa [q] using hasFDerivAt_softmax_linear β (-1) (fun _ ↦ 0) x i
  have hF_fderiv (x : ι → ℝ) : HasFDerivAt F
      (∑ i : ι, gF x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    refine ((hψ_deriv (L x)).comp_hasFDerivAt x (hL_fderiv x)).congr_fderiv ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [gF]; rw [smul_smul]
  have hgF_fderiv (x : ι → ℝ) (i : ι) : HasFDerivAt (fun z ↦ gF z i)
      (∑ j : ι, hF x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) x := by
    refine (((hσ_deriv (L x)).comp_hasFDerivAt x (hL_fderiv x)).mul
      ((hp_fderiv x i).sub (hq_fderiv x i))).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, sum_apply, sub_apply, Function.comp_apply,
      Pi.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hF, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_fderiv x).continuousAt
  have hgF_cont (i : ι) : Continuous (fun x ↦ gF x i) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgF_fderiv x i).continuousAt
  have hhF_cont (i j : ι) : Continuous (fun x ↦ hF x i j) := by
    have : Continuous L := continuous_iff_continuousAt.mpr fun x ↦ (hL_fderiv x).continuousAt
    have : Continuous σ := continuous_iff_continuousAt.mpr fun z ↦ (hσ_deriv z).continuousAt
    have : ∀ k, Continuous (fun x ↦ p x k) :=
      fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ (hp_fderiv x k).continuousAt
    have : ∀ k, Continuous (fun x ↦ q x k) :=
      fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ (hq_fderiv x k).continuousAt
    dsimp only [hF, d2ψ]; fun_prop
  have hF_sand (x : ι → ℝ) : max ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0 ≤ F x ∧
      F x ≤ max ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0 + β⁻¹ * C_err := by
    have hL_sand : (⨆ i : ι, ⨆ j : ι, (x i - x j)) ≤ L x ∧
        L x ≤ (⨆ i : ι, ⨆ j : ι, (x i - x j)) + 2 * β⁻¹ * Real.log (Fintype.card ι : ℝ) := by
      rw [iSup_sub_eq_iSup_add_iSup_neg]; have hpos_x := logSumExp_linear_sandwich hβ_pos x
      have hneg_x := logSumExp_linear_sandwich hβ_pos (fun j ↦ -x j)
      rw [show L x = β⁻¹ * Finset.univ.logSumExp (fun i ↦ β * x i) +
          β⁻¹ * Finset.univ.logSumExp (fun j ↦ β * (-x j)) by
        dsimp only [L]; simp only [zero_add, one_mul, neg_one_mul]]
      exact ⟨by linarith [hpos_x.1, hneg_x.1], by linarith [hpos_x.2, hneg_x.2]⟩
    refine ⟨(max_le_max_right 0 (sub_le_sub_right hL_sand.1 u)).trans (hψ_sand (L x)).1, ?_⟩
    have hm_le : max (L x - u) 0 ≤
        max ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0 + 2 * β⁻¹ * Real.log (Fintype.card ι : ℝ) :=
      max_le (by linarith [hL_sand.2, le_max_left ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0])
        (by linarith [le_max_right ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0,
          show 0 ≤ 2 * β⁻¹ * Real.log (Fintype.card ι : ℝ) by positivity])
    linarith [(hψ_sand (L x)).2]
  have hpq_abs (x : ι → ℝ) (i : ι) : |p x i - q x i| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [Finset.univ.softmax_nonneg (fun k ↦ β * (0 + 1 * x k)) i,
        Finset.univ.softmax_le_one (fun k ↦ β * (0 + (-1) * x k)) (Finset.mem_univ i)],
      by linarith [Finset.univ.softmax_le_one (fun k ↦ β * (0 + 1 * x k)) (Finset.mem_univ i),
        Finset.univ.softmax_nonneg (fun k ↦ β * (0 + (-1) * x k)) i]⟩
  have hF_bnd (x : ι → ℝ) : |F x| ≤ (|u| + β⁻¹ * C_err) + 2 * ∑ i : ι, |x i| := by
    rw [abs_of_nonneg ((le_max_right _ _).trans (hF_sand x).1)]
    have hosc_le : (⨆ i : ι, ⨆ j : ι, (x i - x j)) ≤ 2 * ∑ i : ι, |x i| :=
      ciSup_le fun i ↦ ciSup_le fun j ↦ by
        have hi := Finset.single_le_sum (f := fun k : ι ↦ |x k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hj := Finset.single_le_sum (f := fun k : ι ↦ |x k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        linarith [le_abs_self (x i), neg_le_abs (x j)]
    have : max ((⨆ i : ι, ⨆ j : ι, (x i - x j)) - u) 0 ≤ |u| + 2 * ∑ i : ι, |x i| :=
      max_le (by linarith [neg_le_abs u]) (by positivity)
    linarith [(hF_sand x).2]
  have hgF_bnd (x : ι → ℝ) (i : ι) : |gF x i| ≤ max 1 (6 * β) := by
    rw [abs_mul, abs_of_nonneg (hσ_mem _).1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hσ_mem _).2).trans (hpq_abs x i)).trans
      (le_max_left _ _)
  have hhF_bnd (x : ι → ℝ) (i j : ι) : |hF x i j| ≤ max 1 (6 * β) := by
    have hd2_le : |d2ψ (L x)| ≤ β := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hβ_pos.le (hσ_mem _).1)
        (by linarith [(hσ_mem (L x)).2]))]
      exact ((mul_le_mul_of_nonneg_left (show 1 - σ (L x) ≤ 1 by linarith [(hσ_mem (L x)).1])
        (mul_nonneg hβ_pos.le (hσ_mem _).1)).trans_eq (mul_one _)).trans
        ((mul_le_mul_of_nonneg_left (hσ_mem _).2 hβ_pos.le).trans_eq (mul_one _))
    have hb1 : |d2ψ (L x) * (p x i - q x i) * (p x j - q x j)| ≤ β := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hd2_le (hpq_abs x i) (abs_nonneg _) hβ_pos.le)
        (hpq_abs x j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb2 : |σ (L x) * (β * p x i * ((if i = j then 1 else 0) - p x j) +
        β * q x i * ((if i = j then 1 else 0) - q x j))| ≤ 4 * β := by
      rw [abs_mul, abs_of_nonneg (hσ_mem _).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hσ_mem _).2).trans ((abs_add_le _ _).trans ?_)
      linarith [abs_softmax_hessian_entry_le hβ_pos.le (fun k ↦ β * (0 + 1 * x k)) i j,
        abs_softmax_hessian_entry_le hβ_pos.le (fun k ↦ β * (0 + (-1) * x k)) i j]
    exact ((abs_add_le _ _).trans (by linarith)).trans (le_max_right _ _)
  have hguerra := integral_guerra_comp_le_of_hessian hAX_sa hAX_sq hAY_sa hAY_sq
    F gF hF hF_cont hgF_cont hhF_cont hF_fderiv hgF_fderiv zero_le_two hF_bnd hgF_bnd hhF_bnd
    fun x ↦ alexander_hessian_sum_nonpos
      (mul_nonneg (mul_nonneg hβ_pos.le (hσ_mem _).1) (by linarith [(hσ_mem (L x)).2]))
      ((mul_le_mul_of_nonneg_left (by linarith [(hσ_mem (L x)).1])
        (mul_nonneg hβ_pos.le (hσ_mem _).1)).trans_eq (mul_one _))
      (fun i ↦ Finset.univ.softmax_nonneg _ i) (Finset.univ.sum_softmax Finset.univ_nonempty _)
      (fun j ↦ Finset.univ.softmax_nonneg _ j) (Finset.univ.sum_softmax Finset.univ_nonempty _)
      (fun i j ↦ by simp only [Matrix.of_apply, covariance_comm])
      (cov_sub_matrix_neg_type hX hEX hY hEY hinc)
  rw [← integral_comp_cov_sqrt_pi hX hmapX hF_cont,
    ← integral_comp_cov_sqrt_pi hY hmapY hF_cont] at hguerra
  exact ⟨fun ω ↦ F (X ω), fun ω ↦ F (Y ω), integrable_comp_linear_bound hX hF_cont hF_bnd,
    integrable_comp_linear_bound hY hF_cont hF_bnd,
    fun ω ↦ (hF_sand (X ω)).1, fun ω ↦ (hF_sand (Y ω)).2, hguerra⟩

private lemma exists_piecewise_linear_convex_approx {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0)) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ) (u : ℕ → ℝ), (∀ k < N, 0 ≤ c k) ∧ (∀ k < N, 0 ≤ u k) ∧
      (∀ z : ℝ, 0 ≤ z → g (min z R) - ε ≤ g 0 + ∑ k ∈ Finset.range N, c k * max (z - u k) 0) ∧
      (∀ z : ℝ, 0 ≤ z → g 0 + ∑ k ∈ Finset.range N, c k * max (z - u k) 0 ≤ g z) := by
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    simpa only [interior_Ici] using hg_conv.continuousOn_interior
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ((hcont R hR).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (f := fun n : ℕ ↦ R - R / ((n : ℝ) + 1)) (by
        simpa using (tendsto_const_nhds (x := R)).sub ((tendsto_const_nhds (x := R)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          rw [Set.mem_Ioi, sub_pos]
          exact div_lt_self hR (by exact_mod_cast Nat.succ_lt_succ hn))))
    (ε / 2) (half_pos hε)
  let N : ℕ := N₀ + 1; have hN_pos : 0 < N := Nat.succ_pos N₀
  have hNR_eps : g R - g (R - R / (N : ℝ)) ≤ ε / 2 := by
    have hdist := hN₀ (N - 1) (by simp only [N]; omega)
    dsimp only [Function.comp_apply] at hdist; rw [Real.dist_eq, abs_lt] at hdist
    have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN_pos
    rw [this] at hdist; linarith
  let h : ℝ := R / (N : ℝ); have hh_pos : 0 < h := div_pos hR (Nat.cast_pos.mpr hN_pos)
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hu_nn (k : ℕ) : 0 ≤ u k := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have hu_lt {j k : ℕ} (hjk : j < k) : u j < u k :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) hh_pos
  have hu_step (k : ℕ) : u (k + 1) - u k = h := by dsimp only [u]; rw [Nat.cast_succ]; ring
  have hu_R : u N = R := by dsimp only [u, h]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
  have hu_prev : u (N - 1) = R - R / (N : ℝ) := by
    dsimp only [u, h]; rw [Nat.cast_sub (Nat.succ_le_of_lt hN_pos), Nat.cast_one]
    field_simp [(Nat.cast_pos.mpr hN_pos).ne']
  let s : ℕ → ℝ := fun k ↦ (g (u (k + 1)) - g (u k)) / h
  have hs_nn (k : ℕ) : 0 ≤ s k := div_nonneg (sub_nonneg.mpr
    (hg_mono (hu_nn k) (hu_nn (k + 1)) (hu_lt (Nat.lt_succ_self k)).le)) hh_pos.le
  have hs_mono {j k : ℕ} (hjk : j ≤ k) : s j ≤ s k := by
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      have hsl := hg_conv.slope_mono_adjacent (hu_nn m) (hu_nn (m + 2))
        (hu_lt (Nat.lt_succ_self m)) (hu_lt (Nat.lt_succ_self (m + 1)))
      dsimp only [s]; rwa [hu_step m, hu_step (m + 1)] at hsl
  let c : ℕ → ℝ := fun k ↦ if k = 0 then s 0 else s k - s (k - 1)
  have hc_nn (k : ℕ) : 0 ≤ c k := by
    by_cases hk : k = 0 <;> simp [c, hk, hs_nn 0, sub_nonneg, hs_mono (Nat.sub_le k 1)]
  have hc_sum (m : ℕ) : ∑ k ∈ Finset.range (m + 1), c k = s m := by
    induction m with | zero => simp [c] | succ m ih => rw [Finset.sum_range_succ, ih]; simp [c]
  let A (z : ℝ) : ℝ := g 0 + ∑ k ∈ Finset.range N, c k * max (z - u k) 0
  have hA_sub {m : ℕ} (hmN : m < N) {z : ℝ} (hzm1 : u m ≤ z) (hzm2 : z ≤ u (m + 1)) :
      A z - A (u m) = (z - u m) * s m := by
    dsimp only [A]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm (k : ℕ) (_ : k ∈ Finset.range N) :
        c k * max (z - u k) 0 - c k * max (u m - u k) 0 =
          if k ≤ m then c k * (z - u m) else 0 := by
      by_cases hkm : k ≤ m
      · have huk : u k ≤ u m :=
          (eq_or_lt_of_le hkm).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hu_lt h).le
        simp only [hkm, ↓reduceIte]
        rw [max_eq_left (sub_nonneg.mpr (huk.trans hzm1)), max_eq_left (sub_nonneg.mpr huk)]; ring
      · have huk : u (m + 1) ≤ u k :=
          (eq_or_lt_of_le (by omega : m + 1 ≤ k)).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hu_lt h).le
        simp only [hkm, ↓reduceIte]
        rw [max_eq_right (sub_nonpos.mpr (hzm2.trans huk)),
          max_eq_right (sub_nonpos.mpr (hu_lt (by omega)).le)]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (Finset.range N).filter (fun k ↦ k ≤ m) = Finset.range (m + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← Finset.sum_mul, hc_sum m, mul_comm]
  have hA_grid (m : ℕ) (hm : m ≤ N) : A (u m) = g (u m) := by
    induction m with
    | zero =>
      dsimp only [A]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [show u 0 = 0 by simp only [u, Nat.cast_zero, zero_mul],
          max_eq_right (sub_nonpos.mpr (hu_nn k)), mul_zero], add_zero]
      simp only [u, Nat.cast_zero, zero_mul]
    | succ m ih =>
      have hdiff := hA_sub (Nat.lt_of_succ_le hm) (hu_lt (Nat.lt_succ_self m)).le le_rfl
      have hs_eq : h * s m = g (u (m + 1)) - g (u m) := by dsimp only [s]; field_simp [hh_pos.ne']
      rw [hu_step m] at hdiff; linarith [ih (Nat.le_of_succ_le hm)]
  have hA_mono : Monotone A := fun x y hxy ↦ add_le_add_right (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hxy (u k))) (hc_nn k)) (g 0)
  have hg_le_A {m : ℕ} (hmN : m < N) {z : ℝ} (hzm1 : u m ≤ z) (hzm2 : z ≤ u (m + 1)) :
      g z ≤ A z := by
    let t : ℝ := (z - u m) / h
    have hcomb : (1 - t) * u m + t * u (m + 1) = z := by
      dsimp only [t]; have := hu_step m; field_simp [hh_pos.ne']
      rw [show u (m + 1) = u m + h by linarith]; ring
    have hc_ineq := hg_conv.2 (hu_nn m) (hu_nn (m + 1))
      (sub_nonneg.mpr ((div_le_one hh_pos).mpr (by linarith [hu_step m])))
      (div_nonneg (sub_nonneg.mpr hzm1) hh_pos.le) (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hc_ineq; rw [hcomb] at hc_ineq
    have hdiff := hA_sub hmN hzm1 hzm2; rw [hA_grid m hmN.le] at hdiff
    have hs_eq : h * s m = g (u (m + 1)) - g (u m) := by dsimp only [s]; field_simp [hh_pos.ne']
    have hlin : (1 - t) * g (u m) + t * g (u (m + 1)) = g (u m) + (z - u m) * s m := by
      dsimp only [t]; field_simp [hh_pos.ne'] at hs_eq ⊢
      rw [show g (u (m + 1)) = g (u m) + h * s m by linarith]; ring
    linarith
  have hgrid_int {z : ℝ} (hz : 0 ≤ z) (hzR : z < R) : ∃ m < N, u m ≤ z ∧ z ≤ u (m + 1) := by
    let m : ℕ := Nat.floor (z / h)
    have hm_le : (m : ℝ) ≤ z / h := Nat.floor_le (div_nonneg hz hh_pos.le)
    refine ⟨m, Nat.cast_lt.mp <| hm_le.trans_lt ((div_lt_div_of_pos_right hzR hh_pos).trans_eq
        (by dsimp only [h]; field_simp [hh_pos.ne', (Nat.cast_pos.mpr hN_pos).ne'])),
      (le_div_iff₀ hh_pos).mp hm_le, ?_⟩
    dsimp only [u]; rw [Nat.cast_succ]
    exact ((div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)).le
  have hstep_le {m : ℕ} (hmN : m < N) : g (u (m + 1)) - g (u m) ≤ ε / 2 := by
    have h1 : g (u (m + 1)) - g (u m) = h * s m := by dsimp only [s]; field_simp [hh_pos.ne']
    have h2 : g R - g (R - R / (N : ℝ)) = h * s (N - 1) := by
      dsimp only [s]; rw [Nat.sub_add_cancel hN_pos, hu_R, hu_prev]; field_simp [hh_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (hs_mono (Nat.le_sub_one_of_lt hmN)) hh_pos.le]
  have hA_neg {y : ℝ} (hy : y < 0) : A y = g 0 := by
    dsimp only [A]; rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [max_eq_right (sub_nonpos.mpr (hy.le.trans (hu_nn k))), mul_zero], add_zero]
  have hA_tail {y : ℝ} (hyR : R ≤ y) : A y ≤ g y := by
    have htail : A y = g R + s (N - 1) * (y - R) := by
      have hdiff : A y - A R = (y - R) * s (N - 1) := by
        dsimp only [A]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
            c k * max (y - u k) 0 - c k * max (R - u k) 0 = c k * (y - R) := by
          have huR : u k ≤ R := hu_R ▸ (hu_lt (Finset.mem_range.mp hk)).le
          rw [max_eq_left (sub_nonneg.mpr (huR.trans hyR)),
            max_eq_left (sub_nonneg.mpr huR)]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, show ∑ k ∈ Finset.range N, c k =
          s (N - 1) by conv_lhs => rw [(Nat.sub_add_cancel hN_pos).symm]; exact hc_sum (N - 1),
          mul_comm]
      linarith [hu_R ▸ hA_grid N le_rfl]
    rcases eq_or_lt_of_le hyR with rfl | hRy
    · linarith
    · have hsl := hg_conv.slope_mono_adjacent (hu_nn (N - 1)) (hyR.trans' hR.le)
        (hu_R ▸ hu_lt (Nat.sub_lt hN_pos zero_lt_one)) hRy
      rw [show (g R - g (u (N - 1))) / (R - u (N - 1)) = s (N - 1) by
        dsimp only [s]; rw [Nat.sub_add_cancel hN_pos, hu_R, hu_prev]
        dsimp only [h]; ring_nf] at hsl
      linarith [(le_div_iff₀ (sub_pos.mpr hRy)).mp hsl]
  let u' : ℕ → ℝ := fun k ↦ u (k + 1)
  have hshift (z : ℝ) : g 0 + ∑ k ∈ Finset.range N, c k * max (z - u' k) 0 = A (z - h) := by
    dsimp only [A, u']; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show z - u (k + 1) = (z - h) - u k by linarith [hu_step k]]
  refine ⟨N, c, u', fun k _ ↦ hc_nn k, fun k _ ↦ hu_nn (k + 1), ?_, ?_⟩
  · intro z hz; rw [hshift]
    rcases lt_or_ge z h with hzh | hzh
    · rw [hA_neg (sub_neg.mpr hzh), min_eq_left (hzh.le.trans (div_le_self hR.le
          (Nat.one_le_cast.mpr hN_pos)))]
      have hgu1 : g z ≤ g (u 1) := hg_mono hz (hu_nn 1) (by dsimp only [u]; simpa using hzh.le)
      have hu0 : g (u 0) = g 0 := by simp [u]
      linarith [hstep_le hN_pos]
    · rcases lt_or_ge z R with hzR | hzR
      · rw [min_eq_left hzR.le]
        obtain ⟨m, hmN, hwm1, hwm2⟩ := hgrid_int (sub_nonneg.mpr hzh) (by linarith)
        have hgw := hg_le_A hmN hwm1 hwm2
        have hgz := hg_mono hz (hu_nn (m + 2)) (by linarith [hu_step (m + 1)])
        have hgw_eq := hg_mono (hu_nn m) (sub_nonneg.mpr hzh) hwm1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmN) with hmp | hmp
        · have := hstep_le hmN
          have hg_le_R : g z ≤ g R := hg_mono hz hR.le hzR.le
          rw [← hu_R, ← hmp] at hg_le_R; linarith
        · linarith [hstep_le hmN, hstep_le hmp]
      · rw [min_eq_right hzR]
        have hprev_le : u (N - 1) ≤ z - h := by
          have : u N - u (N - 1) = h := by
            rw [← Nat.sub_add_cancel hN_pos]; exact hu_step (N - 1)
          linarith [hu_R]
        have hA_prev : g (u (N - 1)) ≤ A (z - h) :=
          (hA_grid (N - 1) (Nat.sub_le N 1)) ▸ hA_mono hprev_le
        rw [hu_prev] at hA_prev; linarith
  · intro z hz; rw [hshift]
    rcases lt_or_ge z h with hzh | hzh
    · rw [hA_neg (sub_neg.mpr hzh)]; exact hg_mono le_rfl hz hz
    · rcases lt_or_ge (z - h) R with hwR | hwR
      · obtain ⟨m, hmN, _, hwm2⟩ := hgrid_int (sub_nonneg.mpr hzh) hwR
        exact ((hA_mono hwm2).trans_eq (hA_grid (m + 1) (Nat.succ_le_of_lt hmN))).trans
          (hg_mono (hu_nn (m + 1)) hz (by linarith [hu_step m]))
      · exact (hA_tail hwR).trans (hg_mono (hR.le.trans hwR) hz (by linarith))

private lemma aemeasurable_comp_of_convexOn_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    {f : Ω → ℝ} (hf_meas : AEMeasurable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    AEMeasurable (fun ω ↦ g (f ω)) P := by
  classical
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    simpa only [interior_Ici] using hg_conv.continuousOn_interior
  let φ : ℝ → ℝ := fun z ↦ if z ≤ 0 then g 0 else g (max z 0)
  have hφ_meas : Measurable φ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have heq : φ ⁻¹' U = (if g 0 ∈ U then Set.Iic 0 else ∅) ∪
        ((fun z ↦ max z 0) ⁻¹' (Set.Ioi 0 ∩ g ⁻¹' U)) := by
      ext z; by_cases hz : z ≤ 0
      · simp [φ, hz]
      · have hlt : 0 < max z 0 := lt_max_of_lt_left (lt_of_not_ge hz); simp [φ, hz, hlt]
    have hopen : IsOpen (Set.Ioi 0 ∩ g ⁻¹' U) := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        ((hcont x hx.1).preimage_mem_nhdsWithin (hU.mem_nhds hx.2))
      exact Filter.mem_of_superset (Filter.inter_mem hV (isOpen_Ioi.mem_nhds hx.1))
        fun y hy ↦ ⟨hy.2, hsub ⟨hy.1, hy.2⟩⟩
    rw [heq]; refine MeasurableSet.union ?_
      (hopen.measurableSet.preimage (measurable_id.max measurable_const))
    by_cases hg0 : g 0 ∈ U <;> simp [hg0, measurableSet_Iic]
  rw [show (fun ω ↦ g (f ω)) = φ ∘ f by
    ext ω; by_cases h : f ω ≤ 0
    · rw [Function.comp_apply, le_antisymm h (hf_nn ω)]; simp [φ]
    · simp [φ, h, max_eq_left (hf_nn ω)]]
  exact hφ_meas.comp_aemeasurable hf_meas

private lemma integrable_and_integral_le_of_monotone_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ici 0))
    {Y_seq : ℕ → Ω → ℝ} {Y_lim : Ω → ℝ} {C : ℝ} (hY_nn : ∀ n ω, 0 ≤ Y_seq n ω)
    (hY_mono : ∀ᵐ ω ∂P, Monotone (fun n ↦ Y_seq n ω))
    (hY_le : ∀ᵐ ω ∂P, ∀ n, Y_seq n ω ≤ Y_lim ω)
    (hg_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g (Y_seq n ω)) atTop (𝓝 (g (Y_lim ω))))
    (hg_int : ∀ n, Integrable (fun ω ↦ g (Y_seq n ω)) P)
    (hg_le : ∀ n, ∫ ω, g (Y_seq n ω) ∂P ≤ C) :
    Integrable (fun ω ↦ g (Y_lim ω)) P ∧ ∫ ω, g (Y_lim ω) ∂P ≤ C := by
  have hg_lim_meas : AEStronglyMeasurable (fun ω ↦ g (Y_lim ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_int n).aestronglyMeasurable) hg_tend
  let f_seq : ℕ → Ω → ℝ := fun n ω ↦ g (Y_seq n ω) - g 0
  have hf_nn (n : ℕ) (ω : Ω) : 0 ≤ f_seq n ω :=
    sub_nonneg.mpr (hg_mono le_rfl (hY_nn n ω) (hY_nn n ω))
  have hf_int (n : ℕ) : Integrable (f_seq n) P := (hg_int n).sub (integrable_const (g 0))
  have hlim_int : Integrable (fun ω ↦ g (Y_lim ω) - g 0) P := by
    refine ⟨hg_lim_meas.sub aestronglyMeasurable_const, ?_⟩
    have hae_enorm :
        (fun ω ↦ ‖g (Y_lim ω) - g 0‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (g (Y_lim ω) - g 0) := by
      filter_upwards [hY_le] with ω hle
      have hnn : 0 ≤ Y_lim ω := (hY_nn 0 ω).trans (hle 0)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (hg_mono le_rfl hnn hnn))]
    rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm]
    have hlint := lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal)
      (hY_mono.mono fun ω hm n m hnm ↦ ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (hg_mono (hY_nn n ω) (hY_nn m ω) (hm hnm)) _))
      (hg_tend.mono fun ω h ↦ ENNReal.tendsto_ofReal (h.sub tendsto_const_nhds))
    have hbdd : ∫⁻ ω, ENNReal.ofReal (g (Y_lim ω) - g 0) ∂P ≤ ENNReal.ofReal (C - g 0) :=
      le_of_tendsto' hlint fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (.of_forall (hf_nn n))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub_const_eq (hg_int n)]; linarith [hg_le n]
    exact hbdd.trans_lt ENNReal.ofReal_lt_top
  have hg_lim_int : Integrable (fun ω ↦ g (Y_lim ω)) P :=
    (hlim_int.add (integrable_const (g 0))).congr (.of_forall fun ω ↦ by simp)
  refine ⟨hg_lim_int, ?_⟩
  have htend_int := tendsto_integral_of_dominated_convergence (fun ω ↦ g (Y_lim ω) - g 0)
    (fun n ↦ (hf_int n).aestronglyMeasurable) hlim_int (fun n ↦ hY_le.mono fun ω hle ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn n ω)]
      exact sub_le_sub_right (hg_mono (hY_nn n ω) ((hY_nn n ω).trans (hle n)) (hle n)) _)
    (hg_tend.mono fun ω h ↦ h.sub tendsto_const_nhds)
  have : (∫ ω, g (Y_lim ω) ∂P) - g 0 ≤ C - g 0 := by
    rw [← integral_sub_const_eq hg_lim_int]; refine le_of_tendsto' htend_int fun n ↦ ?_
    rw [integral_sub_const_eq (hg_int n)]; linarith [hg_le n]
  linarith

/-- **Alexander's convex oscillation comparison inequality (finite index sets)**: if centered
Gaussian vectors `X` and `Y` indexed by a nonempty finite type `ι` satisfy
$\mathbb{E}[(X_i - X_j)^2] \le \mathbb{E}[(Y_i - Y_j)^2]$ for all $i, j \in \iota$, and
$g : \mathbb{R} \to \mathbb{R}$ is monotone nondecreasing and convex on $[0, \infty)$ with
$g(\sup_{i, j} (Y_i - Y_j))$ integrable, then $g(\sup_{i, j} (X_i - X_j))$ is integrable and
$\mathbb{E}[g(\sup_{i, j \in \iota} (X_i - X_j))] \le
\mathbb{E}[g(\sup_{i, j \in \iota} (Y_i - Y_j))]$. -/
theorem integral_convex_iSup_sub_le_of_hasGaussianLaw {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι] [Nonempty ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hEX : ∀ i, ∫ ω, X ω i ∂P₁ = 0)
    {Y : Ω₂ → ι → ℝ} (hY : HasGaussianLaw Y P₂) (hEY : ∀ i, ∫ ω, Y ω i ∂P₂ = 0)
    (hinc : ∀ i j : ι, ∫ ω, (X ω i - X ω j) ^ 2 ∂P₁ ≤ ∫ ω, (Y ω i - Y ω j) ^ 2 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ici 0)) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hgY : Integrable (fun ω ↦ g (⨆ i : ι, ⨆ j : ι, (Y ω i - Y ω j))) P₂) :
    Integrable (fun ω ↦ g (⨆ i : ι, ⨆ j : ι, (X ω i - X ω j))) P₁ ∧
      ∫ ω, g (⨆ i : ι, ⨆ j : ι, (X ω i - X ω j)) ∂P₁ ≤
        ∫ ω, g (⨆ i : ι, ⨆ j : ι, (Y ω i - Y ω j)) ∂P₂ := by
  let oscX (ω : Ω₁) : ℝ := ⨆ i : ι, ⨆ j : ι, (X ω i - X ω j)
  let oscY (ω : Ω₂) : ℝ := ⨆ i : ι, ⨆ j : ι, (Y ω i - Y ω j)
  have hoscX_nn (ω : Ω₁) : 0 ≤ oscX ω := iSup_sub_nonneg (X ω)
  have hoscY_nn (ω : Ω₂) : 0 ≤ oscY ω := iSup_sub_nonneg (Y ω)
  have hoscX_meas : AEMeasurable oscX P₁ :=
    (integrable_max_iSup_sub_of_hasGaussianLaw hX 0).aemeasurable.congr
      (.of_forall fun ω ↦ by simp [oscX, max_eq_left (hoscX_nn ω)])
  have htrunc_int (n : ℕ) : Integrable (fun ω ↦ g (min (oscX ω) ((n : ℝ) + 1))) P₁ := by
    let R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
    refine (integrable_const (|g 0| + |g R|)).mono'
      (aemeasurable_comp_of_convexOn_Ici hg_conv (hoscX_meas.min aemeasurable_const)
        fun ω ↦ le_min (hoscX_nn ω) hR.le).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have := hg_mono le_rfl (le_min (hoscX_nn ω) hR.le) (le_min (hoscX_nn ω) hR.le)
    have := hg_mono (le_min (hoscX_nn ω) hR.le) hR.le (min_le_right _ _)
    exact ⟨by linarith [neg_le_abs (g 0), abs_nonneg (g R)],
      by linarith [le_abs_self (g R), abs_nonneg (g 0)]⟩
  have htrunc (n : ℕ) : ∫ ω, g (min (oscX ω) ((n : ℝ) + 1)) ∂P₁ ≤ ∫ ω, g (oscY ω) ∂P₂ := by
    let R : ℝ := (n : ℝ) + 1; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, c, u, hc_nn, _, hlow, hhigh⟩ :=
      exists_piecewise_linear_convex_approx hg_mono hg_conv (by positivity : 0 < R) (half_pos hε)
    let c₀ : ℝ := g 0 - ε / 2
    let AX (ω : Ω₁) : ℝ := c₀ + ∑ k ∈ Finset.range N, c k * max (oscX ω - u k) 0
    let AY (ω : Ω₂) : ℝ := c₀ + ∑ k ∈ Finset.range N, c k * max (oscY ω - u k) 0
    have hAX_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range N, c k * max (oscX ω - u k) 0) P₁ :=
      integrable_finsetSum _ fun k _ ↦
        (integrable_max_iSup_sub_of_hasGaussianLaw hX (u k)).const_mul (c k)
    have hAY_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range N, c k * max (oscY ω - u k) 0) P₂ :=
      integrable_finsetSum _ fun k _ ↦
        (integrable_max_iSup_sub_of_hasGaussianLaw hY (u k)).const_mul (c k)
    have hA_le : ∫ ω, AX ω ∂P₁ ≤ ∫ ω, AY ω ∂P₂ := by
      dsimp only [AX, AY]; rw [integral_add (integrable_const _) hAX_sum,
        integral_add (integrable_const _) hAY_sum, integral_finsetSum _ fun k _ ↦
          (integrable_max_iSup_sub_of_hasGaussianLaw hX (u k)).const_mul (c k),
        integral_finsetSum _ fun k _ ↦
          (integrable_max_iSup_sub_of_hasGaussianLaw hY (u k)).const_mul (c k)]
      simp only [integral_const, probReal_univ, one_smul]
      refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) c₀
      rw [integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_max_iSup_sub_le hX hEX hY hEY hinc (u k))
        (hc_nn k (Finset.mem_range.mp hk))
    have hlow_int : (∫ ω, g (min (oscX ω) R) ∂P₁) - ε ≤ ∫ ω, AX ω ∂P₁ := by
      rw [← integral_sub_const_eq (htrunc_int n)]
      exact integral_mono ((htrunc_int n).sub (integrable_const ε))
        ((integrable_const c₀).add hAX_sum) fun ω ↦ by
        have := hlow (oscX ω) (hoscX_nn ω); dsimp only [AX, c₀]; linarith
    have hhigh_int : ∫ ω, AY ω ∂P₂ ≤ ∫ ω, g (oscY ω) ∂P₂ :=
      integral_mono ((integrable_const c₀).add hAY_sum) hgY fun ω ↦ by
        have := hhigh (oscY ω) (hoscY_nn ω); dsimp only [AY, c₀]; linarith
    linarith
  exact integrable_and_integral_le_of_monotone_approx hg_mono
    (Y_seq := fun n ω ↦ min (oscX ω) ((n : ℝ) + 1)) (Y_lim := oscX)
    (fun n ω ↦ le_min (hoscX_nn ω) (by positivity)) (.of_forall fun ω m n hmn ↦
      min_le_min_left (oscX ω) (add_le_add_left (Nat.cast_le.mpr hmn) 1))
    (.of_forall fun ω n ↦ min_le_left (oscX ω) ((n : ℝ) + 1))
    (.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (oscX ω)) fun n hn ↦
      congrArg g (min_eq_left
        ((Nat.le_ceil (oscX ω)).trans ((Nat.cast_le.mpr hn).trans (by linarith)))))
    htrunc_int htrunc

/-- **Alexander's convex oscillation comparison inequality (compact continuous Gaussian
processes)**: if centered Gaussian processes `X` and `Y` on a compact second-countable nonempty
space `T` have almost-surely continuous sample paths, satisfy
$\mathbb{E}[(X_s - X_t)^2] \le \mathbb{E}[(Y_s - Y_t)^2]$ for all $s, t \in T$, and
$g : \mathbb{R} \to \mathbb{R}$ is monotone nondecreasing and convex on $[0, \infty)$ with
$g(\sup_{s, t \in T} (Y_s - Y_t))$ integrable, then $g(\sup_{s, t \in T} (X_s - X_t))$ is
integrable and
$\mathbb{E}[g(\sup_{s, t \in T} (X_s - X_t))] \le
\mathbb{E}[g(\sup_{s, t \in T} (Y_s - Y_t))]$. -/
theorem integral_convex_iSup_sub_le {T Ω₁ Ω₂ : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : T → Ω₁ → ℝ} (hX : IsGaussianProcess X P₁) (hEX : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cont : ∀ᵐ ω ∂P₁, Continuous fun t ↦ X t ω)
    {Y : T → Ω₂ → ℝ} (hY : IsGaussianProcess Y P₂) (hEY : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cont : ∀ᵐ ω ∂P₂, Continuous fun t ↦ Y t ω)
    (hinc : ∀ s t : T, ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ici 0)) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hgY : Integrable (fun ω ↦ g (⨆ s : T, ⨆ t : T, (Y s ω - Y t ω))) P₂) :
    Integrable (fun ω ↦ g (⨆ s : T, ⨆ t : T, (X s ω - X t ω))) P₁ ∧
      ∫ ω, g (⨆ s : T, ⨆ t : T, (X s ω - X t ω)) ∂P₁ ≤
        ∫ ω, g (⨆ s : T, ⨆ t : T, (Y s ω - Y t ω)) ∂P₂ := by
  obtain ⟨S, hS_ne, hS_mono, hS_tend⟩ := exists_dense_finset_exhaustion T
  let oscX (ω : Ω₁) : ℝ := ⨆ s : T, ⨆ t : T, (X s ω - X t ω)
  let oscY (ω : Ω₂) : ℝ := ⨆ s : T, ⨆ t : T, (Y s ω - Y t ω)
  let oscXn (n : ℕ) (ω : Ω₁) : ℝ := ⨆ i : S n, ⨆ j : S n, (X i ω - X j ω)
  let oscYn (n : ℕ) (ω : Ω₂) : ℝ := ⨆ i : S n, ⨆ j : S n, (Y i ω - Y j ω)
  have hoscXn_nn (n : ℕ) (ω : Ω₁) : 0 ≤ oscXn n ω :=
    have : Nonempty (S n) := (hS_ne n).to_subtype; iSup_sub_nonneg fun i : S n ↦ X i ω
  have hoscYn_nn (n : ℕ) (ω : Ω₂) : 0 ≤ oscYn n ω :=
    have : Nonempty (S n) := (hS_ne n).to_subtype; iSup_sub_nonneg fun i : S n ↦ Y i ω
  have hosc_le_of_cont {f : T → ℝ} (hf : Continuous f) (n : ℕ) :
      (⨆ i : S n, ⨆ j : S n, (f i - f j)) ≤ ⨆ s : T, ⨆ t : T, (f s - f t) := by
    have : Nonempty (S n) := (hS_ne n).to_subtype
    have hb : BddAbove (Set.range fun t : T ↦ |f t|) :=
      (Set.image_univ (f := fun t : T ↦ |f t|)) ▸
        isCompact_univ.bddAbove_image hf.abs.continuousOn
    have hbdd_out : BddAbove (Set.range fun s : T ↦ ⨆ t : T, (f s - f t)) := by
      refine ⟨2 * (⨆ t : T, |f t|), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact ciSup_le fun t ↦ by
        linarith [le_abs_self (f s), neg_le_abs (f t), le_ciSup hb s, le_ciSup hb t]
    refine ciSup_le fun i ↦ ciSup_le fun j ↦ ?_
    have hbdd_in : BddAbove (Set.range fun t : T ↦ (f i.1 - f t)) := ⟨|f i.1| + (⨆ t : T, |f t|),
      by rintro _ ⟨t, rfl⟩; linarith [le_abs_self (f i.1), neg_le_abs (f t), le_ciSup hb t]⟩
    exact (le_ciSup hbdd_in j.1).trans (le_ciSup hbdd_out i.1)
  have hoscXn_le_ae : ∀ᵐ ω ∂P₁, ∀ n : ℕ, oscXn n ω ≤ oscX ω :=
    hX_cont.mono fun ω hω n ↦ hosc_le_of_cont hω n
  have hoscYn_le_ae : ∀ᵐ ω ∂P₂, ∀ n : ℕ, oscYn n ω ≤ oscY ω :=
    hY_cont.mono fun ω hω n ↦ hosc_le_of_cont hω n
  have hfin (n : ℕ) :
      Integrable (fun ω ↦ g (oscXn n ω)) P₁ ∧ ∫ ω, g (oscXn n ω) ∂P₁ ≤ ∫ ω, g (oscY ω) ∂P₂ := by
    have : Nonempty (S n) := (hS_ne n).to_subtype
    have hoscYn_meas : AEMeasurable (oscYn n) P₂ :=
      (integrable_max_iSup_sub_of_hasGaussianLaw (hY.hasGaussianLaw (S n)) 0).aemeasurable.congr
        (.of_forall fun ω ↦ by simp [oscYn, max_eq_left (hoscYn_nn n ω)])
    have hgYn_int : Integrable (fun ω ↦ g (oscYn n ω)) P₂ := by
      refine ((integrable_const |g 0|).add hgY.norm).mono'
        (aemeasurable_comp_of_convexOn_Ici hg_conv hoscYn_meas
          (hoscYn_nn n)).aestronglyMeasurable ?_
      filter_upwards [hoscYn_le_ae] with ω hle
      simp only [Pi.add_apply, Real.norm_eq_abs]; rw [abs_le]
      have := hg_mono le_rfl (hoscYn_nn n ω) (hoscYn_nn n ω)
      have := hg_mono (hoscYn_nn n ω) ((hoscYn_nn n ω).trans (hle n)) (hle n)
      exact ⟨by linarith [neg_le_abs (g 0), abs_nonneg (g (oscY ω))],
        by linarith [le_abs_self (g (oscY ω)), abs_nonneg (g 0)]⟩
    obtain ⟨h1, h2⟩ := integral_convex_iSup_sub_le_of_hasGaussianLaw
      (hX.hasGaussianLaw (S n)) (fun i ↦ hEX i) (hY.hasGaussianLaw (S n)) (fun i ↦ hEY i)
      (fun i j ↦ hinc i j) hg_mono hg_conv hgYn_int
    exact ⟨h1, h2.trans (integral_mono_ae hgYn_int hgY (hoscYn_le_ae.mono fun ω hle ↦
      hg_mono (hoscYn_nn n ω) ((hoscYn_nn n ω).trans (hle n)) (hle n)))⟩
  have hoscXn_tend : ∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ oscXn n ω) atTop (𝓝 (oscX ω)) := by
    filter_upwards [hX_cont] with ω hω
    have heq_n (n : ℕ) : oscXn n ω = (⨆ i : S n, X i ω) + (⨆ j : S n, (-X j ω)) :=
      have : Nonempty (S n) := (hS_ne n).to_subtype
      iSup_sub_eq_iSup_add_iSup_neg fun i : S n ↦ X i ω
    obtain ⟨s₀, hs, hs_le⟩ := continuous_exists_eq_ciSup hω
    obtain ⟨t₀, ht, ht_le⟩ := continuous_exists_eq_ciSup (continuous_neg.comp hω)
    simp only [Function.comp_apply] at ht ht_le
    have heq_all : oscX ω = (⨆ s : T, X s ω) + (⨆ t : T, (-X t ω)) := by
      have hosc_eq : oscX ω = X s₀ ω - X t₀ ω := by
        refine le_antisymm (ciSup_le fun s ↦ ciSup_le fun t ↦ by linarith [hs_le s, ht_le t]) ?_
        have hb : BddAbove (Set.range fun t : T ↦ X s₀ ω - X t ω) :=
          ⟨X s₀ ω + (-X t₀ ω), by rintro _ ⟨t, rfl⟩; linarith [ht_le t]⟩
        have hb2 : BddAbove (Set.range fun s : T ↦ ⨆ t : T, (X s ω - X t ω)) :=
          ⟨X s₀ ω + (-X t₀ ω),
            by rintro _ ⟨s, rfl⟩; exact ciSup_le fun t ↦ by linarith [hs_le s, ht_le t]⟩
        exact (le_ciSup hb t₀).trans (le_ciSup hb2 s₀)
      rw [hosc_eq, hs, ht, sub_eq_add_neg]
    simp_rw [heq_n, heq_all]
    exact (hS_tend (fun s ↦ X s ω) hω).add (hS_tend (fun t ↦ -X t ω) hω.neg)
  have hgXn_tend : ∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ g (oscXn n ω)) atTop (𝓝 (g (oscX ω))) := by
    filter_upwards [hoscXn_tend, hoscXn_le_ae] with ω htend hle
    rcases eq_or_lt_of_le ((hoscXn_nn 0 ω).trans (hle 0)) with h0 | hpos
    · have hconst (n : ℕ) : g (oscXn n ω) = g (oscX ω) := by
        rw [le_antisymm (h0 ▸ hle n) (hoscXn_nn n ω), ← h0]
      simp_rw [hconst]; exact tendsto_const_nhds
    · have hcont : ContinuousOn g (Set.Ioi 0) := by
        simpa only [interior_Ici] using hg_conv.continuousOn_interior
      exact ((hcont (oscX ω) hpos).continuousAt (isOpen_Ioi.mem_nhds hpos)).tendsto.comp htend
  have hoscXn_mono : ∀ᵐ ω ∂P₁, Monotone (fun n : ℕ ↦ oscXn n ω) :=
    .of_forall fun ω m n hmn ↦ by
      have : Nonempty (S m) := (hS_ne m).to_subtype
      have : Nonempty (S n) := (hS_ne n).to_subtype
      exact ciSup_le fun i ↦ ciSup_le fun j ↦
        (le_ciSup (Finite.bddAbove_range fun b : S n ↦ X i.1 ω - X b ω)
          ⟨j.1, hS_mono m n hmn j.2⟩).trans
        (le_ciSup (Finite.bddAbove_range fun a : S n ↦ ⨆ b : S n, (X a ω - X b ω))
          ⟨i.1, hS_mono m n hmn i.2⟩)
  exact integrable_and_integral_le_of_monotone_approx hg_mono hoscXn_nn
    hoscXn_mono hoscXn_le_ae hgXn_tend (fun n ↦ (hfin n).1) (fun n ↦ (hfin n).2)

end AlexanderOscillation

end ProbabilityTheory
