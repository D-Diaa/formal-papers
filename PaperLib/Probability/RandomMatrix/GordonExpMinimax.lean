module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.RandomMatrix.GordonMinimax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exponential-Moment Kahane–Gordon Gaussian Minimax Comparison

Finite-index Kahane–Gordon Gaussian minimax comparison for negative exponential moments
`𝔼[exp(-λ min_i max_j X_{ij})] ≤ 𝔼[exp(-λ min_i max_j Y_{ij})]` (`λ > 0`), proved via smooth
truncated exponential test functions and softmin–softmax approximation, together with non-vacuity
and sharpness witnesses for the Kahane–Gordon covariance hypotheses.

## Main declarations

* `ProbabilityTheory.gordon_minimax_exp_integral_le`: exponential-moment Kahane–Gordon Gaussian
  minimax comparison for finite index sets `I, J`.
* `ProbabilityTheory.exists_fin_two_gordon_minimax_witness`: non-vacuity witness on `Fin 2 × Fin 2`
  satisfying all Kahane–Gordon variance and covariance inequalities with strict inequalities.
* `ProbabilityTheory.exists_gordon_same_row_sharpness_witness`: sharpness witness showing that the
  same-row covariance inequality cannot be dropped without reversing the minimax inequality.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

section ExpMinimax

private lemma sup'_le_gordonSoftmax' {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (w : J → ℝ) : Finset.univ.sup' Finset.univ_nonempty w ≤ gordonSoftmax β w := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have hpos : 0 < ∑ j : J, Real.exp (β * w j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog : β * w j₀ ≤ Real.log (∑ j : J, Real.exp (β * w j)) := by
    rw [← Real.log_exp (β * w j₀)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun k ↦ Real.exp (β * w k))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  rw [hj₀, gordonSoftmax_def, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma gordonSoftmax_le_sup'_add' {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (w : J → ℝ) :
    gordonSoftmax β w ≤
      Finset.univ.sup' Finset.univ_nonempty w + β⁻¹ * Real.log (Fintype.card J) := by
  set M := Finset.univ.sup' Finset.univ_nonempty w
  have hpos : 0 < ∑ j : J, Real.exp (β * w j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ j : J, Real.exp (β * w j) ≤ (Fintype.card J : ℝ) * Real.exp (β * M) := by
    calc ∑ j : J, Real.exp (β * w j) ≤ ∑ _ : J, Real.exp (β * M) := Finset.sum_le_sum fun j _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' w (Finset.mem_univ j)) hβ.le)
      _ = (Fintype.card J : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ j : J, Real.exp (β * w j)) ≤ Real.log (Fintype.card J) + β * M :=
    (Real.log_le_log hpos hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [gordonSoftmax_def]
  calc β⁻¹ * Real.log (∑ j : J, Real.exp (β * w j)) ≤ β⁻¹ * (Real.log (Fintype.card J) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card J) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma sup'_neg_eq_neg_inf'' {I : Type*} [Fintype I] [Nonempty I] (u : I → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ -u i) =
      -(Finset.univ.inf' Finset.univ_nonempty u) := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      neg_le_neg (Finset.inf'_le u (Finset.mem_univ i))
  · rw [neg_le]; exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      neg_le.mp (Finset.le_sup' (fun k : I ↦ -u k) (Finset.mem_univ i))

private lemma inf'_sup'_sub_le_softmin_softmax' {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) -
      α⁻¹ * Real.log (Fintype.card I) ≤
    gordonSoftmin α (fun i ↦ gordonSoftmax β (z i)) := by
  have h1 := gordonSoftmax_le_sup'_add' hα (fun i ↦ -gordonSoftmax β (z i))
  rw [sup'_neg_eq_neg_inf''] at h1
  rw [gordonSoftmin_def]
  have h2 :
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ gordonSoftmax β (z i)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (Finset.inf'_le (fun k : I ↦ Finset.univ.sup' Finset.univ_nonempty (z k))
        (Finset.mem_univ i)).trans (sup'_le_gordonSoftmax' hβ (z i))
  linarith

private lemma softmin_softmax_le_inf'_sup'_add' {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    gordonSoftmin α (fun i ↦ gordonSoftmax β (z i)) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) +
      β⁻¹ * Real.log (Fintype.card J) := by
  have h1 := sup'_le_gordonSoftmax' hα (fun i ↦ -gordonSoftmax β (z i))
  rw [sup'_neg_eq_neg_inf''] at h1
  rw [gordonSoftmin_def]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (z i))
  have h2 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ gordonSoftmax β (z i)) ≤
      Finset.univ.sup' Finset.univ_nonempty (z i₀) + β⁻¹ * Real.log (Fintype.card J) :=
    (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (gordonSoftmax_le_sup'_add' hβ (z i₀))
  linarith

private lemma continuous_sum_univ' {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private lemma continuous_gordonSoftmax' {α K : Type*} [TopologicalSpace α]
    [Fintype K] [Nonempty K] (γ : ℝ) {w : α → K → ℝ}
    (hw : ∀ k, Continuous fun x ↦ w x k) :
    Continuous fun x ↦ gordonSoftmax γ (w x) := by
  simp only [gordonSoftmax_def]
  refine continuous_const.mul (Continuous.log (continuous_sum_univ' fun k ↦
    Real.continuous_exp.comp (continuous_const.mul (hw k))) fun _ ↦ ?_)
  exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma continuous_softmin_softmax' {α I J : Type*} [TopologicalSpace α]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {z : α → I → J → ℝ} (hz : ∀ i j, Continuous fun x ↦ z x i j) (α' β : ℝ) :
    Continuous fun x ↦ gordonSoftmin α' (fun i ↦ gordonSoftmax β (z x i)) := by
  simp only [gordonSoftmin_def]
  exact (continuous_gordonSoftmax' α' fun i ↦ (continuous_gordonSoftmax' β (hz i)).neg).neg

private lemma integrable_exp_sum_abs_pi_gaussianReal {ι : Type*} [Fintype ι] (C : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (∑ a : ι, C a * |x a|))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  have hcont : Continuous (fun x : ι → ℝ ↦ Real.exp (∑ a : ι, C a * |x a|)) := by fun_prop
  have hprod : Integrable (fun x : ι → ℝ ↦ ∏ a : ι, (Real.exp (C a * x a) + Real.exp (-C a * x a)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod fun a ↦
      (integrable_exp_mul_gaussianReal (C a)).add (integrable_exp_mul_gaussianReal (-C a))
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_sum]
  have hle (a : ι) : Real.exp (C a * |x a|) ≤ Real.exp (C a * x a) + Real.exp (-C a * x a) := by
    rcases le_total 0 (x a) with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-C a * x a)]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (C a * x a)]
  exact Finset.induction (by simp) (fun a s ha ih ↦ by
    simp only [Finset.prod_insert ha]
    exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) Finset.univ

private lemma integrable_exp_neg_inf'_sup'_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (c : I → J → ℝ) (lam : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦
      Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j))) :=
    Real.continuous_exp.comp (continuous_const.mul (Continuous.finset_inf'_apply
      Finset.univ_nonempty fun i _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop))
  let M_C : ι → ℝ := fun a ↦ |lam| * ∑ i : I, ∑ j : J, |C i j a|
  let M_c : ℝ := |lam| * ∑ i : I, ∑ j : J, |c i j|
  refine ((integrable_exp_sum_abs_pi_gaussianReal M_C).const_mul (Real.exp M_c)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C i₀ j a * x a + c i₀ j)
  rw [hi₀, hj₀]
  have hsum_le : |∑ a : ι, C i₀ j₀ a * x a + c i₀ j₀| ≤
      (∑ a : ι, |C i₀ j₀ a| * |x a|) + |c i₀ j₀| :=
    (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ (abs_mul _ _).le))
      le_rfl)
  have hval : |-lam * (∑ a : ι, C i₀ j₀ a * x a + c i₀ j₀)| ≤ M_c + ∑ a : ι, M_C a * |x a| := by
    rw [abs_mul, abs_neg]
    calc |lam| * |∑ a : ι, C i₀ j₀ a * x a + c i₀ j₀|
        ≤ |lam| * ((∑ a : ι, |C i₀ j₀ a| * |x a|) + |c i₀ j₀|) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = |lam| * |c i₀ j₀| + ∑ a : ι, (|lam| * |C i₀ j₀ a|) * |x a| := by
          rw [mul_add, Finset.mul_sum, add_comm]
          exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by ring)
      _ ≤ M_c + ∑ a : ι, M_C a * |x a| := by
          refine add_le_add ?_ (Finset.sum_le_sum fun a _ ↦ ?_)
          · dsimp only [M_c]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (Finset.single_le_sum (f := fun j ↦ |c i₀ j|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j₀)).trans (Finset.single_le_sum
              (f := fun i ↦ ∑ j : J, |c i j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
          · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            dsimp only [M_C]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (Finset.single_le_sum (f := fun j ↦ |C i₀ j a|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j₀)).trans (Finset.single_le_sum
              (f := fun i ↦ ∑ j : J, |C i j a|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
  exact (le_abs_self _).trans hval

private noncomputable def truncExp (lam R t : ℝ) : ℝ :=
  let u := t + R
  let E := Real.exp (lam * R)
  if 0 ≤ u then Real.exp (-lam * t)
  else E - lam * E * u - lam ^ 2 * E * (u + 1 - Real.exp u)

private noncomputable def truncExpDeriv (lam R t : ℝ) : ℝ :=
  let u := t + R
  let E := Real.exp (lam * R)
  if 0 ≤ u then -lam * Real.exp (-lam * t)
  else -lam * E - lam ^ 2 * E * (1 - Real.exp u)

private noncomputable def truncExpDeriv2 (lam R t : ℝ) : ℝ :=
  let u := t + R
  let E := Real.exp (lam * R)
  if 0 ≤ u then lam ^ 2 * Real.exp (-lam * t)
  else lam ^ 2 * E * Real.exp u

private lemma continuous_truncExpDeriv2 (lam R : ℝ) : Continuous (truncExpDeriv2 lam R) := by
  unfold truncExpDeriv2
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
  have hu : t + R = 0 := by linarith
  have ht' : -lam * t = lam * R := by linear_combination -lam * hu
  simp [hu, ht']

private lemma hasDerivAt_exp_neg_mul (lam s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * s)) s := by
  have hd0 : HasDerivAt (fun x ↦ -lam * x) (-lam) s := by
    simpa using (hasDerivAt_id s).const_mul (-lam)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-lam * s)).comp s hd0

private lemma hasDerivAt_exp_add_const (R s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (x + R)) (Real.exp (s + R)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_exp (s + R)).comp s ((hasDerivAt_id s).add_const R)

private lemma hasDerivAt_truncExpDeriv (lam R t : ℝ) :
    HasDerivAt (truncExpDeriv lam R) (truncExpDeriv2 lam R t) t := by
  set E := Real.exp (lam * R)
  let f1 : ℝ → ℝ := fun s ↦ -lam * Real.exp (-lam * s)
  let f2 : ℝ → ℝ := fun s ↦ -lam * E - lam ^ 2 * E * (1 - Real.exp (s + R))
  have hd1 (s : ℝ) : HasDerivAt f1 (lam ^ 2 * Real.exp (-lam * s)) s := by
    convert (hasDerivAt_exp_neg_mul lam s).const_mul (-lam) using 1
    ring
  have hd2 (s : ℝ) : HasDerivAt f2 (lam ^ 2 * E * Real.exp (s + R)) s := by
    have hexp : HasDerivAt (fun x ↦ 1 - Real.exp (x + R)) (-Real.exp (s + R)) s := by
      simpa using (hasDerivAt_exp_add_const R s).const_sub 1
    convert (hexp.const_mul (lam ^ 2 * E)).const_sub (-lam * E) using 1
    ring
  have heq : truncExpDeriv lam R = fun s ↦ if -R ≤ s then f1 s else f2 s := by
    funext s; dsimp only [truncExpDeriv, f1, f2]; split_ifs with h1 h2 <;> first | rfl | linarith
  rw [heq]
  rcases lt_trichotomy t (-R) with hlt | rfl | hgt
  · dsimp only [truncExpDeriv2]; rw [ite_eq_right (by linarith)]
    refine (hd2 t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    exact ite_eq_right (by linarith)
  · dsimp only [truncExpDeriv2]
    rw [ite_eq_left (by linarith), show -lam * -R = lam * R by ring]
    rw [hasDerivAt_iff_tendsto_slope]
    have hf12 : f1 (-R) = f2 (-R) := by
      dsimp only [f1, f2, E]
      rw [show -lam * -R = lam * R by ring, show -R + R = 0 by ring, Real.exp_zero]
      ring
    have hslope : slope (fun s ↦ if -R ≤ s then f1 s else f2 s) (-R) =
        fun x ↦ if -R ≤ x then slope f1 (-R) x else slope f2 (-R) x := by
      funext x
      simp only [slope, vsub_eq_sub, ite_eq_left (le_refl (-R))]
      split_ifs with hx
      · rfl
      · rw [hf12]
    rw [hslope]
    have hlim1 : Filter.Tendsto (slope f1 (-R))
        (nhdsWithin (-R) {(-R)}ᶜ) (nhds (lam ^ 2 * Real.exp (lam * R))) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hd1 (-R))
      rwa [show -lam * -R = lam * R by ring] at h
    have hlim2 : Filter.Tendsto (slope f2 (-R))
        (nhdsWithin (-R) {(-R)}ᶜ) (nhds (lam ^ 2 * Real.exp (lam * R))) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hd2 (-R))
      rw [show -R + R = 0 by ring, Real.exp_zero, mul_one] at h; exact h
    exact Filter.Tendsto.if' hlim1 hlim2
  · dsimp only [truncExpDeriv2]; rw [ite_eq_left (by linarith)]
    refine (hd1 t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    exact ite_eq_left hx.le

private lemma hasDerivAt_truncExp (lam R t : ℝ) :
    HasDerivAt (truncExp lam R) (truncExpDeriv lam R t) t := by
  set E := Real.exp (lam * R)
  let g1 : ℝ → ℝ := fun s ↦ Real.exp (-lam * s)
  let g2 : ℝ → ℝ := fun s ↦ E - lam * E * (s + R) - lam ^ 2 * E * (s + R + 1 - Real.exp (s + R))
  have hd1 (s : ℝ) : HasDerivAt g1 (-lam * Real.exp (-lam * s)) s :=
    hasDerivAt_exp_neg_mul lam s
  have hd2 (s : ℝ) : HasDerivAt g2 (-lam * E - lam ^ 2 * E * (1 - Real.exp (s + R))) s := by
    have h1 : HasDerivAt (fun x ↦ E - lam * E * (x + R)) (-lam * E) s := by
      simpa using (((hasDerivAt_id s).add_const R).const_mul (lam * E)).const_sub E
    have h2_lin : HasDerivAt (fun x ↦ x + R + 1) 1 s := by
      simpa using ((hasDerivAt_id s).add_const R).add_const 1
    exact h1.sub ((h2_lin.sub (hasDerivAt_exp_add_const R s)).const_mul (lam ^ 2 * E))
  have heq : truncExp lam R = fun s ↦ if -R ≤ s then g1 s else g2 s := by
    funext s; dsimp only [truncExp, g1, g2]; split_ifs with h1 h2 <;> first | rfl | linarith
  rw [heq]
  rcases lt_trichotomy t (-R) with hlt | rfl | hgt
  · dsimp only [truncExpDeriv]; rw [ite_eq_right (by linarith)]
    refine (hd2 t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    exact ite_eq_right (by linarith)
  · dsimp only [truncExpDeriv]; rw [ite_eq_left (by linarith)]
    rw [hasDerivAt_iff_tendsto_slope]
    have hg12 : g1 (-R) = g2 (-R) := by dsimp only [g1, g2, E]; ring_nf; simp
    have hslope : slope (fun s ↦ if -R ≤ s then g1 s else g2 s) (-R) =
        fun x ↦ if -R ≤ x then slope g1 (-R) x else slope g2 (-R) x := by
      funext x
      simp only [slope, vsub_eq_sub, ite_eq_left (le_refl (-R))]
      split_ifs with hx
      · rfl
      · rw [hg12]
    rw [hslope]
    have hlim1 := hasDerivAt_iff_tendsto_slope.mp (hd1 (-R))
    have hlim2 : Filter.Tendsto (slope g2 (-R))
        (nhdsWithin (-R) {(-R)}ᶜ) (nhds (-lam * Real.exp (-lam * -R))) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hd2 (-R))
      rw [show -R + R = 0 by ring, Real.exp_zero, sub_self, mul_zero, sub_zero] at h
      convert h using 2; dsimp only [E]; ring_nf
    exact Filter.Tendsto.if' hlim1 hlim2
  · dsimp only [truncExpDeriv]; rw [ite_eq_left (by linarith)]
    refine (hd1 t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    exact ite_eq_left hx.le

private lemma truncExp_props {lam R α : ℝ} (hlam : 0 < lam) (hα : lam ≤ α) :
    (∀ t, truncExpDeriv lam R t ≤ 0) ∧
    (∀ t, 0 ≤ truncExpDeriv2 lam R t) ∧
    (∀ t, truncExpDeriv2 lam R t + α * truncExpDeriv lam R t ≤ 0) ∧
    (∀ t, |truncExpDeriv lam R t| ≤ lam * Real.exp (lam * R) + lam ^ 2 * Real.exp (lam * R)) ∧
    (∀ t, |truncExpDeriv2 lam R t| ≤ lam ^ 2 * Real.exp (lam * R)) ∧
    (∀ t, 0 ≤ truncExp lam R t) ∧
    (∀ t, truncExp lam R t ≤ Real.exp (-lam * t)) ∧
    (∀ t, -R ≤ t → truncExp lam R t = Real.exp (-lam * t)) := by
  set E := Real.exp (lam * R)
  have hE : 0 < E := Real.exp_pos _
  have hlam2E : 0 < lam ^ 2 * E := mul_pos (sq_pos_of_pos hlam) hE
  have hd1 : ∀ t, truncExpDeriv lam R t ≤ 0 := by
    intro t; dsimp only [truncExpDeriv]; split_ifs with h1
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    · have hexp1 : Real.exp (t + R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1' : -lam * E ≤ 0 := by nlinarith
      have h2' : 0 ≤ lam ^ 2 * E * (1 - Real.exp (t + R)) :=
        mul_nonneg hlam2E.le (sub_nonneg.mpr hexp1)
      linarith
  have hd2 : ∀ t, 0 ≤ truncExpDeriv2 lam R t := by
    intro t; dsimp only [truncExpDeriv2]; split_ifs <;> positivity
  have hadd : ∀ t, truncExpDeriv2 lam R t + α * truncExpDeriv lam R t ≤ 0 := by
    intro t; dsimp only [truncExpDeriv, truncExpDeriv2]; split_ifs with h1
    · have : lam ^ 2 * Real.exp (-lam * t) + α * (-lam * Real.exp (-lam * t)) =
          lam * (lam - α) * Real.exp (-lam * t) := by ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
    · have hexp1 : Real.exp (t + R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hd2_le : lam ^ 2 * E * Real.exp (t + R) ≤ lam ^ 2 * E := by nlinarith
      have hα0 : 0 ≤ α := by linarith
      have hterm : 0 ≤ α * (lam ^ 2 * E * (1 - Real.exp (t + R))) :=
        mul_nonneg hα0 (mul_nonneg hlam2E.le (sub_nonneg.mpr hexp1))
      dsimp only [E] at *
      nlinarith
  have hbdd1 : ∀ t, |truncExpDeriv lam R t| ≤ lam * E + lam ^ 2 * E := by
    intro t; rw [abs_of_nonpos (hd1 t)]
    dsimp only [truncExpDeriv]; split_ifs with h1
    · have hexp : Real.exp (-lam * t) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · have hexp0 : 0 ≤ Real.exp (t + R) := (Real.exp_pos _).le
      dsimp only [E] at *
      nlinarith
  have hbdd2 : ∀ t, |truncExpDeriv2 lam R t| ≤ lam ^ 2 * E := by
    intro t; rw [abs_of_nonneg (hd2 t)]
    dsimp only [truncExpDeriv2]; split_ifs with h1
    · have hexp : Real.exp (-lam * t) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · have hexp1 : Real.exp (t + R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp only [E] at *
      nlinarith
  have hnonneg : ∀ t, 0 ≤ truncExp lam R t := by
    intro t
    by_cases ht : -R ≤ t
    · dsimp only [truncExp]; rw [ite_eq_left (by linarith)]; exact (Real.exp_pos _).le
    · push Not at ht
      have hanti : Antitone (truncExp lam R) :=
        antitone_of_deriv_nonpos (fun s ↦ (hasDerivAt_truncExp lam R s).differentiableAt)
          (fun s ↦ by rw [(hasDerivAt_truncExp lam R s).deriv]; exact hd1 s)
      have hge : truncExp lam R (-R) ≤ truncExp lam R t := hanti ht.le
      have hR : truncExp lam R (-R) = Real.exp (lam * R) := by
        dsimp only [truncExp]; rw [ite_eq_left (by linarith), show -lam * -R = lam * R by ring]
      linarith
  have hle_exp : ∀ t, truncExp lam R t ≤ Real.exp (-lam * t) := by
    intro t
    by_cases ht : -R ≤ t
    · dsimp only [truncExp]; rw [ite_eq_left (by linarith)]
    · push Not at ht
      let g : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) - truncExp lam R s
      let g' : ℝ → ℝ := fun s ↦ -lam * Real.exp (-lam * s) - truncExpDeriv lam R s
      have hg' (s : ℝ) : HasDerivAt g (g' s) s :=
        (hasDerivAt_exp_neg_mul lam s).sub (hasDerivAt_truncExp lam R s)
      have hg'_nonpos (s : ℝ) (hs : s ≤ -R) : g' s ≤ 0 := by
        dsimp only [g', truncExpDeriv]
        have hexp : E ≤ Real.exp (-lam * s) := Real.exp_le_exp.mpr (by nlinarith)
        split_ifs with h1
        · have : s = -R := by linarith
          subst this; ring_nf; simp
        · have hexp_a : s + R + 1 ≤ Real.exp (s + R) := Real.add_one_le_exp (s + R)
          have hexp_b : -lam * (s + R) + 1 ≤ Real.exp (-lam * (s + R)) :=
            Real.add_one_le_exp (-lam * (s + R))
          have hexp_split : Real.exp (-lam * s) = E * Real.exp (-lam * (s + R)) := by
            dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
          have h1_bound : E * (-lam * (s + R) + 1) ≤ Real.exp (-lam * s) := by
            rw [hexp_split]; exact mul_le_mul_of_nonneg_left hexp_b hE.le
          have h1_scaled : lam * (E * (-lam * (s + R) + 1)) ≤ lam * Real.exp (-lam * s) :=
            mul_le_mul_of_nonneg_left h1_bound hlam.le
          have h2_scaled : (lam ^ 2 * E) * (s + R + 1) ≤ (lam ^ 2 * E) * Real.exp (s + R) :=
            mul_le_mul_of_nonneg_left hexp_a hlam2E.le
          have halg :
              lam * (E * (-lam * (s + R) + 1)) + (lam ^ 2 * E) * (s + R + 1) =
                lam * E + lam ^ 2 * E := by ring
          linarith
      have hanti_g : AntitoneOn g (Set.Iic (-R)) :=
        antitoneOn_of_deriv_nonpos (convex_Iic (-R))
          (fun s _ ↦ (hg' s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg' s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by rw [(hg' s).deriv]; exact hg'_nonpos s (interior_subset hs))
      have hge := hanti_g ht.le le_rfl ht.le
      have hgR : g (-R) = 0 := by
        dsimp only [g, truncExp]; rw [ite_eq_left (by linarith)]; ring
      rw [hgR] at hge; dsimp only [g] at hge; linarith
  have heq_ge : ∀ t, -R ≤ t → truncExp lam R t = Real.exp (-lam * t) := by
    intro t ht; dsimp only [truncExp]; rw [ite_eq_left (by linarith)]
  exact ⟨hd1, hd2, hadd, hbdd1, hbdd2, hnonneg, hle_exp, heq_ge⟩

/-- **Kahane–Gordon Gaussian minimax comparison (exponential moments).** For any `lam > 0`, under
the Kahane–Gordon variance and covariance hypotheses,
`𝔼[exp(-lam * min_i max_j X_{ij})] ≤ 𝔼[exp(-lam * min_i max_j Y_{ij})]`. -/
theorem gordon_minimax_exp_integral_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ g, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j))
      ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
    ∫ h, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j))
      ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hsoft_exp_le {α β : ℝ} (hα : lam ≤ α) (hβ : 0 < β) :
      ∫ g, Real.exp (-lam * gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁ ≤
      ∫ h, Real.exp (-lam * gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂ := by
    have hα0 : 0 < α := lt_of_lt_of_le hlam hα
    let domX : (ι₁ → ℝ) → ℝ := fun g ↦
      Real.exp (lam * (α⁻¹ * Real.log (Fintype.card I))) *
        Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j))
    let domY : (ι₂ → ℝ) → ℝ := fun h ↦
      Real.exp (lam * (α⁻¹ * Real.log (Fintype.card I))) *
        Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j))
    have hdomX_int : Integrable domX μ₁ :=
      (integrable_exp_neg_inf'_sup'_pi_gaussianReal A c lam).const_mul _
    have hdomY_int : Integrable domY μ₂ :=
      (integrable_exp_neg_inf'_sup'_pi_gaussianReal B c lam).const_mul _
    have hsoft_contX : Continuous (fun g : ι₁ → ℝ ↦
        gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)) :=
      continuous_softmin_softmax' (fun i j ↦ by fun_prop) α β
    have hsoft_contY : Continuous (fun h : ι₂ → ℝ ↦
        gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)) :=
      continuous_softmin_softmax' (fun i j ↦ by fun_prop) α β
    have htrunc_cont (n : ℕ) : Continuous (truncExp lam n) :=
      Differentiable.continuous fun t ↦ (hasDerivAt_truncExp lam n t).differentiableAt
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ ∫ g, truncExp lam n
          (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁)
        Filter.atTop (nhds (∫ g, Real.exp (-lam * gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁)) := by
      refine tendsto_integral_of_dominated_convergence domX
        (fun n ↦ ((htrunc_cont n).comp hsoft_contX).aestronglyMeasurable)
        hdomX_int (fun n ↦ ae_of_all _ fun g ↦ ?_) (ae_of_all _ fun g ↦ ?_)
      · obtain ⟨_, _, _, _, _, hnn, hle, _⟩ := truncExp_props (R := (n : ℝ)) hlam hα
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
        refine (hle _).trans ?_
        dsimp only [domX]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hs := inf'_sup'_sub_le_softmin_softmax' hα0 hβ
          (fun i j ↦ ∑ a : ι₁, A i j a * g a + c i j)
        nlinarith
      · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil
          (|gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)|) + 1)
          fun n hn ↦ ?_
        obtain ⟨_, _, _, _, _, _, _, heq⟩ := truncExp_props (R := (n : ℝ)) hlam hα
        refine heq _ ?_
        have hceil : |gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
            ∑ a : ι₁, A i j a * g a + c i j)| ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
        linarith [neg_abs_le (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ a : ι₁, A i j a * g a + c i j))]
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ ∫ h, truncExp lam n
          (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂)
        Filter.atTop (nhds (∫ h, Real.exp (-lam * gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂)) := by
      refine tendsto_integral_of_dominated_convergence domY
        (fun n ↦ ((htrunc_cont n).comp hsoft_contY).aestronglyMeasurable)
        hdomY_int (fun n ↦ ae_of_all _ fun h ↦ ?_) (ae_of_all _ fun h ↦ ?_)
      · obtain ⟨_, _, _, _, _, hnn, hle, _⟩ := truncExp_props (R := (n : ℝ)) hlam hα
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
        refine (hle _).trans ?_
        dsimp only [domY]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hs := inf'_sup'_sub_le_softmin_softmax' hα0 hβ
          (fun i j ↦ ∑ b : ι₂, B i j b * h b + c i j)
        nlinarith
      · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil
          (|gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)|) + 1)
          fun n hn ↦ ?_
        obtain ⟨_, _, _, _, _, _, _, heq⟩ := truncExp_props (R := (n : ℝ)) hlam hα
        refine heq _ ?_
        have hceil : |gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
            ∑ b : ι₂, B i j b * h b + c i j)| ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
        linarith [neg_abs_le (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦
          ∑ b : ι₂, B i j b * h b + c i j))]
    refine le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hd1, hd2, hadd, hbdd1, hbdd2, _, _, _⟩ := truncExp_props (R := (n : ℝ)) hlam hα
    exact kahane_gordon_smooth_integral_le A B c hvar hrow hcross hα0 hβ
      (hasDerivAt_truncExp lam n) (hasDerivAt_truncExpDeriv lam n) (continuous_truncExpDeriv2 lam n)
      hd1 hd2 hadd hbdd1 hbdd2
  have hX_exp_int := integrable_exp_neg_inf'_sup'_pi_gaussianReal A c lam
  have hY_exp_int := integrable_exp_neg_inf'_sup'_pi_gaussianReal B c lam
  set cI : ℝ := Real.log (Fintype.card I)
  set cJ : ℝ := Real.log (Fintype.card J)
  have hcI : 0 ≤ cI := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hcJ : 0 ≤ cJ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  let αn : ℕ → ℝ := fun n ↦ lam + (n : ℝ) + 1
  let βn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hαn (n : ℕ) : lam ≤ αn n := by dsimp only [αn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hαn0 (n : ℕ) : 0 < αn n := lt_of_lt_of_le hlam (hαn n)
  have hβn0 (n : ℕ) : 0 < βn n := by dsimp only [βn]; positivity
  have h1 (n : ℕ) :
      Real.exp (-lam * ((βn n)⁻¹ * cJ)) *
        ∫ g, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁ ≤
      ∫ g, Real.exp (-lam * gordonSoftmin (αn n) (fun i ↦ gordonSoftmax (βn n) fun j ↦
        ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁ := by
    rw [← integral_const_mul]
    have hsoft_int : Integrable (fun g ↦ Real.exp (-lam * gordonSoftmin (αn n) (fun i ↦
        gordonSoftmax (βn n) fun j ↦ ∑ a : ι₁, A i j a * g a + c i j))) μ₁ := by
      refine (hX_exp_int.const_mul (Real.exp (lam * ((αn n)⁻¹ * cI)))).mono'
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_softmin_softmax' (fun i j ↦ by fun_prop) (αn n) (βn n)))).aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs := inf'_sup'_sub_le_softmin_softmax' (hαn0 n) (hβn0 n)
        (fun i j ↦ ∑ a : ι₁, A i j a * g a + c i j)
      nlinarith
    refine integral_mono (hX_exp_int.const_mul _) hsoft_int fun g ↦ ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hs := softmin_softmax_le_inf'_sup'_add' (hαn0 n) (hβn0 n)
      (fun i j ↦ ∑ a : ι₁, A i j a * g a + c i j)
    nlinarith
  have h2 (n : ℕ) :
      ∫ h, Real.exp (-lam * gordonSoftmin (αn n) (fun i ↦ gordonSoftmax (βn n) fun j ↦
        ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂ ≤
      Real.exp (lam * ((αn n)⁻¹ * cI)) *
        ∫ h, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂ := by
    rw [← integral_const_mul]
    have hsoft_int : Integrable (fun h ↦ Real.exp (-lam * gordonSoftmin (αn n) (fun i ↦
        gordonSoftmax (βn n) fun j ↦ ∑ b : ι₂, B i j b * h b + c i j))) μ₂ := by
      refine (hY_exp_int.const_mul (Real.exp (lam * ((αn n)⁻¹ * cI)))).mono'
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_softmin_softmax' (fun i j ↦ by fun_prop) (αn n) (βn n)))).aestronglyMeasurable
        (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs := inf'_sup'_sub_le_softmin_softmax' (hαn0 n) (hβn0 n)
        (fun i j ↦ ∑ b : ι₂, B i j b * h b + c i j)
      nlinarith
    refine integral_mono hsoft_int (hY_exp_int.const_mul _) fun h ↦ ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hs := inf'_sup'_sub_le_softmin_softmax' (hαn0 n) (hβn0 n)
      (fun i j ↦ ∑ b : ι₂, B i j b * h b + c i j)
    nlinarith
  have ht_α : Filter.Tendsto (fun n : ℕ ↦ αn n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by dsimp only [αn]; linarith : (n : ℝ) ≤ αn n))
      tendsto_natCast_atTop_atTop
  have ht_β : Filter.Tendsto (fun n : ℕ ↦ βn n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by dsimp only [βn]; linarith : (n : ℝ) ≤ βn n))
      tendsto_natCast_atTop_atTop
  have ht_lhs : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-lam * ((βn n)⁻¹ * cJ)) *
        ∫ g, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁)
      Filter.atTop (nhds (∫ g, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)) ∂μ₁)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ -lam * ((βn n)⁻¹ * cJ)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp ht_β).mul_const cJ).const_mul (-lam)
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul tendsto_const_nhds
  have ht_rhs : Filter.Tendsto (fun n : ℕ ↦ Real.exp (lam * ((αn n)⁻¹ * cI)) *
        ∫ h, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂)
      Filter.atTop (nhds (∫ h, Real.exp (-lam * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)) ∂μ₂)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ lam * ((αn n)⁻¹ * cI)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp ht_α).mul_const cI).const_mul lam
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.Eventually.of_forall fun n ↦
    (h1 n).trans ((hsoft_exp_le (hαn n) (hβn0 n)).trans (h2 n)))

end ExpMinimax

section Witnesses

/-- **Non-vacuity witness for the Kahane–Gordon hypotheses.** On `I = J = Fin 2`, there exist
coefficient tensors `A : Fin 2 → Fin 2 → Fin 2 → ℝ` and `B : Fin 2 → Fin 2 → Fin 4 → ℝ` satisfying
exact variance equality, strict same-row covariance inequality, and strict cross-row covariance
inequality. -/
theorem exists_fin_two_gordon_minimax_witness :
    ∃ (A : Fin 2 → Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Fin 2 → Fin 4 → ℝ),
      (∀ i j, ∑ a : Fin 2, A i j a ^ 2 = ∑ b : Fin 4, B i j b ^ 2) ∧
      (∀ i j₁ j₂, ∑ a : Fin 2, A i j₁ a * A i j₂ a ≤ ∑ b : Fin 4, B i j₁ b * B i j₂ b) ∧
      (∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
        ∑ b : Fin 4, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : Fin 2, A i₁ j₁ a * A i₂ j₂ a) ∧
      (∑ a : Fin 2, A 0 0 a * A 0 1 a < ∑ b : Fin 4, B 0 0 b * B 0 1 b) ∧
      (∑ b : Fin 4, B 0 0 b * B 1 0 b < ∑ a : Fin 2, A 0 0 a * A 1 0 a) := by
  let A : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ j a ↦
    if j = 0 then (if a = 0 then 1 else 0) else (if a = 0 then 0 else 1)
  let B : Fin 2 → Fin 2 → Fin 4 → ℝ := fun i j b ↦
    if i = 0 then
      if j = 0 then (if b = 0 then 1 else 0)
      else (if b = 0 then (1 / 2 : ℝ) else if b = 1 then Real.sqrt 3 / 2 else 0)
    else
      if j = 0 then (if b = 0 then (-1 / 2 : ℝ) else if b = 2 then Real.sqrt 3 / 2 else 0)
      else (if b = 3 then 1 else 0)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Fin.sum_univ_two, Fin.sum_univ_four] <;> nlinarith
  · intro i j₁ j₂; fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [A, B, Fin.sum_univ_two, Fin.sum_univ_four] <;> nlinarith
  · intro i₁ j₁ i₂ j₂ hne
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · fin_cases j₁ <;> fin_cases j₂ <;>
        simp [A, B, Fin.sum_univ_two, Fin.sum_univ_four] <;> nlinarith
    · fin_cases j₁ <;> fin_cases j₂ <;>
        simp [A, B, Fin.sum_univ_two, Fin.sum_univ_four] <;> nlinarith
    · exact absurd rfl hne
  · simp [A, B, Fin.sum_univ_two, Fin.sum_univ_four]
  · simp [A, B, Fin.sum_univ_four]; norm_num

/-- **Sharpness witness for the same-row covariance inequality.** On `I = Fin 1`, `J = Fin 2`,
dropping the same-row covariance inequality `cov_A ≤ cov_B` while preserving variance equality
strictly reverses the Kahane–Gordon minimax expectation inequality (`𝔼[max_j X_{0j}] = 0 <
𝔼[max_j Y_{0j}]`). -/
theorem exists_gordon_same_row_sharpness_witness :
    ∃ (A B : Fin 1 → Fin 2 → Fin 1 → ℝ) (c : Fin 1 → Fin 2 → ℝ),
      (∀ i j, ∑ a : Fin 1, A i j a ^ 2 = ∑ b : Fin 1, B i j b ^ 2) ∧
      (∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
        ∑ b : Fin 1, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : Fin 1, A i₁ j₁ a * A i₂ j₂ a) ∧
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : Fin 1, A i j a * g a + c i j)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) <
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : Fin 1, B i j b * h b + c i j)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
  let A : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let B : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else -1
  let c : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
  set μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
  refine ⟨A, B, c, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j <;> simp [A, B]
  · intro i₁ _ i₂ _ hne; fin_cases i₁; fin_cases i₂; exact absurd rfl hne
  · have hsup2 (f : Fin 2 → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp
      · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))
    have hA_eq (g : Fin 1 → ℝ) :
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
            ∑ a : Fin 1, A i j a * g a + c i j) = g 0 := by
      simp [A, c, Finset.univ_unique, hsup2]
    have hB_eq (h : Fin 1 → ℝ) :
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
            ∑ b : Fin 1, B i j b * h b + c i j) = |h 0| := by
      simp [B, c, Finset.univ_unique, hsup2, abs_eq_max_neg]
    simp_rw [hA_eq, hB_eq]
    have hmap : μ.map (fun x : Fin 1 → ℝ ↦ x 0) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
    have hint_id : ∫ g : Fin 1 → ℝ, g 0 ∂μ = 0 := by
      have hid : ∫ x : ℝ, x ∂(μ.map (fun g : Fin 1 → ℝ ↦ g 0)) = ∫ g : Fin 1 → ℝ, g 0 ∂μ :=
        integral_map (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
      rw [← hid, hmap]
      exact integral_id_gaussianReal
    have hint_abs : 0 < ∫ h : Fin 1 → ℝ, |h 0| ∂μ := by
      have habs : ∫ x : ℝ, |x| ∂(μ.map (fun h : Fin 1 → ℝ ↦ h 0)) = ∫ h : Fin 1 → ℝ, |h 0| ∂μ :=
        integral_map (measurable_pi_apply 0).aemeasurable continuous_abs.aestronglyMeasurable
      rw [← habs, hmap]
      have hpos : 0 < ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
        refine lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) fun h0 ↦ ?_
        have hae : (fun x : ℝ ↦ |x|) =ᵐ[gaussianReal 0 1] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).mp h0.symm
        have hcompl : (gaussianReal 0 1) {0}ᶜ = 0 := by
          convert ae_iff.mp hae using 2
          ext x
          simp
        have hsing : (gaussianReal 0 1) {0} = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            MeasureTheory.withDensity_apply _ (measurableSet_singleton 0),
            MeasureTheory.Measure.restrict_singleton, Real.volume_singleton]
          simp
        have huniv : (gaussianReal 0 1) Set.univ = 0 := by
          rw [← Set.union_compl_self ({0} : Set ℝ)]
          exact le_antisymm ((measure_union_le _ _).trans (by simp [hsing, hcompl])) zero_le
        simp at huniv
      exact hpos
    rw [hint_id]
    exact hint_abs

end Witnesses

end ProbabilityTheory
