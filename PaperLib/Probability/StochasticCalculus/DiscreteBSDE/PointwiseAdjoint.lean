module

public import PaperLib.Probability.StochasticCalculus.DiscreteBSDE.BackwardSystem

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Pointwise Transition Adjoint Representation for Linear Backward Stochastic Difference Equations

Defines the pointwise random step operator `mfPointwiseStepOp` and two-parameter pointwise random
transition operator `mfPointwiseTransitionOp` when the mean-field coefficients vanish
($A_{1,k} = 0$, $B_{1,k}^j = 0$), establishes their semigroup composition and integrability of
adjoint pullbacks, identifies the $L^2$-adjoint transition action with the conditional pointwise
adjoint pullback, and derives both the conditional expectation formula and the invertible backward
transition formula.

## Main declarations

* `PaperLib.ProbabilityTheory.mfPointwiseStepOp`,
  `PaperLib.ProbabilityTheory.mfPointwiseStepOp_def`,
  `PaperLib.ProbabilityTheory.mfPointwiseStepOp_apply`: one-step pointwise random forward operator.
* `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp`,
  `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp_def`,
  `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp_lt`,
  `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp_self`,
  `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp_succ_right`,
  `PaperLib.ProbabilityTheory.mfPointwiseTransitionOp_comp`: two-parameter pointwise random
  transition operator and semigroup composition.
* `PaperLib.ProbabilityTheory.integrable_adjoint_mfPointwiseTransitionOp`,
  `PaperLib.ProbabilityTheory.mfTransitionOp_adjoint_ae_eq_condExp_pointwise`,
  `PaperLib.ProbabilityTheory.mfLinearBackward_ae_eq_condExp_pointwiseTransitionOp`: pointwise
  adjoint transition representation when $A_{1,k} = 0$ and $B_{1,k}^j = 0$.
* `PaperLib.ProbabilityTheory.mfLinearBackward_ae_eq_inv_pointwiseTransitionOp`: invertible
  transition formula with an $\mathcal{F}_k$-measurable a.e. left inverse.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma nonneg_of_bound_p {Ω F : Type*} [NormedAddCommGroup F] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → F} {M : ℝ} (hT : ∀ ω, ‖T ω‖ ≤ M) :
    0 ≤ M := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero P; exact (norm_nonneg (T ω₀)).trans (hT ω₀)

private lemma condExpL2_coe_ae_eq_p {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) [IsProbabilityMeasure P] (u : Lp E 2 P) :
    P[(u : Ω → E) | m] =ᵐ[P] (condExpL2 E ℝ hm u : Ω → E) := by
  have hce := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at hce; exact hce.symm

private lemma memLp_condExp_of_Lp_p {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) [IsProbabilityMeasure P] (u : Lp E 2 P) : MemLp (P[(u : Ω → E) | m]) 2 P :=
  (Lp.memLp (condExpL2 E ℝ hm u : Lp E 2 P)).ae_eq (condExpL2_coe_ae_eq_p hm u).symm

end Helpers

/-! ### Pointwise transition operator and matrix-transpose specialization -/

section PointwiseTransition
section PointwiseDef
variable {Ω E : Type*} {d : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-step pointwise random forward operator
$\Lambda_r(\omega) = \mathrm{id}_E + A_r(\omega) + \sum_{j=1}^d \Delta w_r^j(\omega) B_r^j(\omega)$.
-/
def mfPointwiseStepOp (A : ℕ → Ω → (E →L[ℝ] E)) (B : ℕ → Fin d → Ω → (E →L[ℝ] E))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + A r ω + ∑ j : Fin d, discreteIncrement w r ω j • B r j ω

/-- Definitional equation for `mfPointwiseStepOp`. -/
theorem mfPointwiseStepOp_def (A : ℕ → Ω → (E →L[ℝ] E)) (B : ℕ → Fin d → Ω → (E →L[ℝ] E))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    mfPointwiseStepOp A B w r ω =
      ContinuousLinearMap.id ℝ E + A r ω +
        ∑ j : Fin d, discreteIncrement w r ω j • B r j ω := by rfl

/-- Pointwise evaluation of `mfPointwiseStepOp`. -/
@[simp, grind =]
theorem mfPointwiseStepOp_apply (A : ℕ → Ω → (E →L[ℝ] E)) (B : ℕ → Fin d → Ω → (E →L[ℝ] E))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (x : E) :
    mfPointwiseStepOp A B w r ω x =
      x + A r ω x + ∑ j : Fin d, discreteIncrement w r ω j • B r j ω x := by
  simp [mfPointwiseStepOp]

/-- Two-parameter pointwise random transition operator $\Psi_{l, k}(\omega) \in \mathcal{B}(E)$:
$0$ for $l < k$, $\mathrm{id}_E$ for $l = k$, and
$\Lambda_{l-1}(\omega) \circ \cdots \circ \Lambda_k(\omega)$ for $l > k$. -/
def mfPointwiseTransitionOp (A : ℕ → Ω → (E →L[ℝ] E)) (B : ℕ → Fin d → Ω → (E →L[ℝ] E))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → Ω → (E →L[ℝ] E)
  | 0, k, _ => if k = 0 then ContinuousLinearMap.id ℝ E else 0
  | l + 1, k, ω =>
      if l + 1 < k then 0
      else if l + 1 = k then ContinuousLinearMap.id ℝ E
      else mfPointwiseStepOp A B w l ω ∘L mfPointwiseTransitionOp A B w l k ω

/-- Definitional equation for `mfPointwiseTransitionOp`. -/
theorem mfPointwiseTransitionOp_def (A : ℕ → Ω → (E →L[ℝ] E))
    (B : ℕ → Fin d → Ω → (E →L[ℝ] E)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (l k : ℕ) (ω : Ω) :
    mfPointwiseTransitionOp A B w l k ω =
      if l < k then 0
      else if l = k then ContinuousLinearMap.id ℝ E
      else mfPointwiseStepOp A B w (l - 1) ω ∘L mfPointwiseTransitionOp A B w (l - 1) k ω := by
  cases l with
  | zero =>
      rcases eq_or_ne k 0 with rfl | hk <;> simp [mfPointwiseTransitionOp, Nat.pos_of_ne_zero, *]
  | succ l => simp [mfPointwiseTransitionOp]

/-- For $l < k$, $\Psi_{l, k}(\omega) = 0$. -/
@[simp]
theorem mfPointwiseTransitionOp_lt (A : ℕ → Ω → (E →L[ℝ] E))
    (B : ℕ → Fin d → Ω → (E →L[ℝ] E)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {l k : ℕ} (hlk : l < k) (ω : Ω) : mfPointwiseTransitionOp A B w l k ω = 0 := by
  cases l <;> simp [mfPointwiseTransitionOp, hlk, Nat.ne_of_gt hlk]

/-- Diagonal identity $\Psi_{k, k}(\omega) = \mathrm{id}_E$. -/
@[simp]
theorem mfPointwiseTransitionOp_self (A : ℕ → Ω → (E →L[ℝ] E))
    (B : ℕ → Fin d → Ω → (E →L[ℝ] E)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    mfPointwiseTransitionOp A B w k k ω = ContinuousLinearMap.id ℝ E := by
  cases k <;> simp [mfPointwiseTransitionOp]

/-- One-step recursion $\Psi_{l+1, k}(\omega) = \Lambda_l(\omega) \circ \Psi_{l, k}(\omega)$
for $k \le l$. -/
theorem mfPointwiseTransitionOp_succ_right (A : ℕ → Ω → (E →L[ℝ] E))
    (B : ℕ → Fin d → Ω → (E →L[ℝ] E)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {l k : ℕ} (hkl : k ≤ l) (ω : Ω) :
    mfPointwiseTransitionOp A B w (l + 1) k ω =
      mfPointwiseStepOp A B w l ω ∘L mfPointwiseTransitionOp A B w l k ω := by
  have h1 : ¬ l + 1 < k := by omega
  have h2 : l + 1 ≠ k := by omega
  simp [mfPointwiseTransitionOp, h1, h2]

/-- Semigroup composition property $\Psi_{l, m}(\omega) = \Psi_{l, k}(\omega) \circ
\Psi_{k, m}(\omega)$ for $m \le k \le l$. -/
theorem mfPointwiseTransitionOp_comp (A : ℕ → Ω → (E →L[ℝ] E))
    (B : ℕ → Fin d → Ω → (E →L[ℝ] E)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {l k m : ℕ} (hmk : m ≤ k) (hkl : k ≤ l) (ω : Ω) :
    mfPointwiseTransitionOp A B w l m ω =
      mfPointwiseTransitionOp A B w l k ω ∘L mfPointwiseTransitionOp A B w k m ω := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction r with
  | zero => simp [mfPointwiseTransitionOp_self]
  | succ r ih =>
      have hkl_le : k ≤ k + r := Nat.le_add_right k r
      rw [← add_assoc, mfPointwiseTransitionOp_succ_right A B w (hmk.trans hkl_le),
        mfPointwiseTransitionOp_succ_right A B w hkl_le, ih hkl_le,
        ContinuousLinearMap.comp_assoc]

end PointwiseDef

section PointwiseAnalysis
variable {Ω E : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} {N : ℕ} {P : Measure Ω}

private noncomputable def ptStepDom (M_A : ℕ → ℝ) (M_B : ℕ → Fin d → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) : ℝ :=
  1 + M_A r + ∑ j : Fin d, M_B r j * |discreteIncrement w r ω j|

private noncomputable def ptStepConst (M_A : ℕ → ℝ) (M_B : ℕ → Fin d → ℝ) (h : ℝ) (r : ℕ) : ℝ :=
  2 * (1 + M_A r) ^ 2 + 2 * (d : ℝ) * h * ∑ j : Fin d, (M_B r j) ^ 2

omit [CompleteSpace E] in
private lemma ptStepDom_props (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} {M_A : ℕ → ℝ} (hAb : ∀ r ≤ N, ∀ ω, ‖A r ω‖ ≤ M_A r)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ r ≤ N, ∀ j ω, ‖B r j ω‖ ≤ M_B r j) {r : ℕ} (hr : r ≤ N) :
    StronglyMeasurable[ℱ (r + 1)] (ptStepDom M_A M_B w r) ∧
      MemLp (ptStepDom M_A M_B w r) 2 P ∧ (∀ ω, 0 ≤ ptStepDom M_A M_B w r ω) ∧
      (∀ ω, ‖mfPointwiseStepOp A B w r ω‖ ≤ ptStepDom M_A M_B w r ω) ∧
      0 ≤ ptStepConst M_A M_B h r ∧
      P[fun ω ↦ (ptStepDom M_A M_B w r ω) ^ 2 | ℱ r] ≤ᵐ[P] fun _ ↦ ptStepConst M_A M_B h r := by
  have hp := hw.isProbabilityMeasure
  have hMA := nonneg_of_bound_p P (hAb r hr)
  have hMB : ∀ j, 0 ≤ M_B r j := fun j ↦ nonneg_of_bound_p P (hBb r hr j)
  have hsm : StronglyMeasurable[ℱ (r + 1)] (ptStepDom M_A M_B w r) :=
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_const.mul (continuous_abs.comp_stronglyMeasurable
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
          (stronglyMeasurable_discreteIncrement hw hr))))
  have hL2 : MemLp (ptStepDom M_A M_B w r) 2 P :=
    (memLp_const _).add (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_two_discreteIncrement_comp hw hr j).norm.const_mul (M_B r j))
  have hnn : ∀ ω, 0 ≤ ptStepDom M_A M_B w r ω := fun ω ↦
    add_nonneg (add_nonneg zero_le_one hMA)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hMB j) (abs_nonneg _))
  have hnorm : ∀ ω, ‖mfPointwiseStepOp A B w r ω‖ ≤ ptStepDom M_A M_B w r ω := fun ω ↦ by
    rw [mfPointwiseStepOp_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ContinuousLinearMap.norm_id_le (hAb r hr ω)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBb r hr j ω) (abs_nonneg _)
  have hc_nn : 0 ≤ ptStepConst M_A M_B h r :=
    add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hw.h_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdw_sq_int : ∀ j, Integrable (fun ω ↦ (discreteIncrement w r ω j) ^ 2) P :=
    fun j ↦ (memLp_two_discreteIncrement_comp hw hr j).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ 2 * (1 + M_A r) ^ 2 +
      2 * (d : ℝ) * ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ ↦
      (hdw_sq_int j).const_mul _).const_mul _)
  have hce_le : P[fun ω ↦ (ptStepDom M_A M_B w r ω) ^ 2 | ℱ r] ≤ᵐ[P]
      P[fun ω ↦ 2 * (1 + M_A r) ^ 2 +
        2 * (d : ℝ) * ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] :=
    condExp_mono hL2.integrable_sq hrhs_int (ae_of_all _ fun ω ↦ by
      have h1 : (1 + M_A r + ∑ j : Fin d, M_B r j * |discreteIncrement w r ω j|) ^ 2 ≤
          2 * ((1 + M_A r) ^ 2 + (∑ j : Fin d, M_B r j * |discreteIncrement w r ω j|) ^ 2) :=
        add_sq_le
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun j ↦ M_B r j * |discreteIncrement w r ω j|)
      simp only [Finset.card_univ, Fintype.card_fin, mul_pow, sq_abs] at h2
      change (1 + M_A r + ∑ j : Fin d, M_B r j * |discreteIncrement w r ω j|) ^ 2 ≤ _
      linarith [h1, h2])
  have hterm : ∀ j, P[fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] =ᵐ[P]
      fun _ ↦ (M_B r j) ^ 2 * h := fun j ↦ by
    filter_upwards [condExp_smul (μ := P) ((M_B r j) ^ 2)
      (fun ω ↦ (discreteIncrement w r ω j) ^ 2) (ℱ r), hw.condExp_sq r hr j] with ω h1 h2
    have h1' : P[fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω =
        (M_B r j) ^ 2 * P[fun ω ↦ (discreteIncrement w r ω j) ^ 2 | ℱ r] ω := h1
    rw [h1', h2]
  have hce_rhs : P[fun ω ↦ 2 * (1 + M_A r) ^ 2 +
      2 * (d : ℝ) * ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] =ᵐ[P]
      fun _ ↦ ptStepConst M_A M_B h r := by
    have h_s_int : Integrable
        (fun ω ↦ ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hdw_sq_int j).const_mul _
    have ha_eq := condExp_add (integrable_const (2 * (1 + M_A r) ^ 2))
      (h_s_int.const_mul (2 * (d : ℝ))) (ℱ r)
    have hs_sm := condExp_smul (μ := P) (2 * (d : ℝ))
      (fun ω ↦ ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2) (ℱ r)
    have hsu_eq := condExp_finsetSum (μ := P) (s := Finset.univ)
      (f := fun j ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2)
      (fun j _ ↦ (hdw_sq_int j).const_mul _) (ℱ r)
    filter_upwards [ha_eq, hs_sm, hsu_eq, ae_all_iff.mpr hterm] with ω ha hs_eq hsu ht
    have ha' : P[fun ω ↦ 2 * (1 + M_A r) ^ 2 + 2 * (d : ℝ) *
          ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω =
        P[fun _ : Ω ↦ 2 * (1 + M_A r) ^ 2 | ℱ r] ω + P[fun ω ↦ 2 * (d : ℝ) *
          ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω := ha
    have hs' : P[fun ω ↦ 2 * (d : ℝ) *
          ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω =
        2 * (d : ℝ) *
          P[fun ω ↦ ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω :=
      hs_eq
    have hsu' : P[fun ω ↦ ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω =
        ∑ j : Fin d, P[fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω := by
      have hsu1 : P[∑ j : Fin d, fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω =
          ∑ j : Fin d, P[fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 | ℱ r] ω := by
        simpa only [Finset.sum_apply] using hsu
      have hfn : (fun ω ↦ ∑ j : Fin d, (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2) =
          ∑ j : Fin d, fun ω ↦ (M_B r j) ^ 2 * (discreteIncrement w r ω j) ^ 2 := by
        ext ω; simp
      rw [hfn]; exact hsu1
    rw [ha', condExp_const (ℱ.le r), hs', hsu']
    simp_rw [ht, ← Finset.sum_mul, ptStepConst]; ring
  exact ⟨hsm, hL2, hnn, hnorm, hc_nn, hce_le.trans hce_rhs.le⟩

private noncomputable def ptTransDom (M_A : ℕ → ℝ) (M_B : ℕ → Fin d → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k s : ℕ) (ω : Ω) : ℝ :=
  ∏ r ∈ Finset.Ico k s, ptStepDom M_A M_B w r ω

private noncomputable def ptTransConst (M_A : ℕ → ℝ) (M_B : ℕ → Fin d → ℝ)
    (h : ℝ) (k s : ℕ) : ℝ :=
  ∏ r ∈ Finset.Ico k s, ptStepConst M_A M_B h r

omit [CompleteSpace E] in
private lemma ptTransDom_props (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} {M_A : ℕ → ℝ} (hAb : ∀ r ≤ N, ∀ ω, ‖A r ω‖ ≤ M_A r)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} {M_B : ℕ → Fin d → ℝ}
    (hBb : ∀ r ≤ N, ∀ j ω, ‖B r j ω‖ ≤ M_B r j) {k s : ℕ} (hks : k ≤ s) (hs : s ≤ N + 1) :
    StronglyMeasurable[ℱ s] (ptTransDom M_A M_B w k s) ∧
      MemLp (ptTransDom M_A M_B w k s) 2 P ∧ (∀ ω, 0 ≤ ptTransDom M_A M_B w k s ω) ∧
      (∀ ω, ‖mfPointwiseTransitionOp A B w s k ω‖ ≤ ptTransDom M_A M_B w k s ω) ∧
      0 ≤ ptTransConst M_A M_B h k s ∧
      P[fun ω ↦ (ptTransDom M_A M_B w k s ω) ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ ptTransConst M_A M_B h k s := by
  have hp := hw.isProbabilityMeasure
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hks
  induction m generalizing s with
  | zero =>
      have hsk : s = k := by omega
      subst hsk
      rw [show ptTransDom M_A M_B w s s = fun _ ↦ 1 by ext ω; simp [ptTransDom],
        show ptTransConst M_A M_B h s s = 1 by simp [ptTransConst]]
      exact ⟨stronglyMeasurable_const, memLp_const _, fun _ ↦ zero_le_one,
        fun ω ↦ by simpa only [mfPointwiseTransitionOp_self] using ContinuousLinearMap.norm_id_le,
        zero_le_one, by simpa only [one_pow, condExp_const (ℱ.le s) (1 : ℝ)] using EventuallyLE.rfl⟩
  | succ m ih =>
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨k + m, by omega⟩
      have hks' : k ≤ s' := by omega
      have hs'N : s' ≤ N := by omega
      obtain ⟨ih_m, ih_L2, ih_nn, ih_norm, ih_cnn, ih_ce⟩ :=
        ih (s := s') hks' (hs'N.trans (Nat.le_succ N)) (by omega)
      obtain ⟨r_m, r_L2, r_nn, r_norm, r_cnn, r_ce⟩ := ptStepDom_props hw hAb hBb hs'N
      have hdom : ptTransDom M_A M_B w k (s' + 1) =
          fun ω ↦ ptStepDom M_A M_B w s' ω * ptTransDom M_A M_B w k s' ω := by
        ext ω; simp [ptTransDom, Finset.prod_Ico_succ_top hks', mul_comm]
      have hcon : ptTransConst M_A M_B h k (s' + 1) =
          ptTransConst M_A M_B h k s' * ptStepConst M_A M_B h s' := by
        simp [ptTransConst, Finset.prod_Ico_succ_top hks']
      have hL21 : MemLp (ptTransDom M_A M_B w k (s' + 1)) 2 P :=
        hdom ▸ memLp_smul_of_stronglyMeasurable_condSq (ℱ.le s') ih_m ih_L2 r_L2 r_cnn r_ce
      have hsq : (fun ω ↦ (ptTransDom M_A M_B w k (s' + 1) ω) ^ 2) =
          (fun ω ↦ (ptTransDom M_A M_B w k s' ω) ^ 2) *
            (fun ω ↦ (ptStepDom M_A M_B w s' ω) ^ 2) := by
        ext ω; rw [hdom]; simp [mul_pow, mul_comm]
      have hle_s : P[fun ω ↦ (ptTransDom M_A M_B w k (s' + 1) ω) ^ 2 | ℱ s'] ≤ᵐ[P]
          fun ω ↦ ptStepConst M_A M_B h s' * (ptTransDom M_A M_B w k s' ω) ^ 2 := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ s')
          (f := fun ω ↦ (ptTransDom M_A M_B w k s' ω) ^ 2)
          (ih_m.pow 2) (hsq ▸ hL21.integrable_sq) r_L2.integrable_sq
        rw [hsq]
        filter_upwards [hpull, r_ce] with ω h1 h2
        dsimp only [Pi.mul_apply] at h1 h2 ⊢; rw [h1, mul_comm]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have hce1 : P[fun ω ↦ (ptTransDom M_A M_B w k (s' + 1) ω) ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ ptTransConst M_A M_B h k (s' + 1) := by
        have hsmul := condExp_smul (μ := P) (ptStepConst M_A M_B h s')
          (fun ω ↦ (ptTransDom M_A M_B w k s' ω) ^ 2) (ℱ k)
        filter_upwards [condExp_condExp_of_le (ℱ.mono hks') (ℱ.le s')
            (f := fun ω ↦ (ptTransDom M_A M_B w k (s' + 1) ω) ^ 2),
          condExp_mono (m := ℱ k) integrable_condExp (ih_L2.integrable_sq.const_mul _) hle_s,
          hsmul, ih_ce] with ω ht hm_le hs_eq hi
        have hsm_eq :
            P[fun x ↦ ptStepConst M_A M_B h s' * ptTransDom M_A M_B w k s' x ^ 2 | ℱ k] ω =
              ptStepConst M_A M_B h s' * P[fun ω ↦ ptTransDom M_A M_B w k s' ω ^ 2 | ℱ k] ω :=
          hs_eq
        rw [← ht]; refine hm_le.trans ?_
        rw [hsm_eq, hcon, mul_comm (ptTransConst M_A M_B h k s')]
        exact mul_le_mul_of_nonneg_left hi r_cnn
      exact ⟨hdom ▸ r_m.mul (ih_m.mono (ℱ.mono (Nat.le_succ s'))), hL21,
        fun ω ↦ hdom ▸ mul_nonneg (r_nn ω) (ih_nn ω), fun ω ↦ by
          rw [mfPointwiseTransitionOp_succ_right A B w hks', hdom]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (r_norm ω) (ih_norm ω) (norm_nonneg _) (r_nn ω)),
        hcon ▸ mul_nonneg ih_cnn r_cnn, hce1⟩

omit [CompleteSpace E] in
private lemma stronglyMeasurable_mfPointwiseTransitionOp
    (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} (hA : ∀ r ≤ N, StronglyMeasurable[ℱ r] (A r))
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} (hB : ∀ r ≤ N, ∀ j, StronglyMeasurable[ℱ r] (B r j))
    {k s : ℕ} (hks : k ≤ s) (hs : s ≤ N + 1) :
    StronglyMeasurable[ℱ s] (mfPointwiseTransitionOp A B w s k) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hks
  induction m generalizing s with
  | zero =>
      have hsk : s = k := by omega
      subst hsk; rw [show mfPointwiseTransitionOp A B w s s =
        fun _ ↦ ContinuousLinearMap.id ℝ E by ext1 ω; exact mfPointwiseTransitionOp_self A B w s ω]
      exact stronglyMeasurable_const
  | succ m ih =>
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨k + m, by omega⟩
      have hks' : k ≤ s' := by omega
      have hs'N : s' ≤ N := by omega
      have hmono := ℱ.mono (Nat.le_succ s')
      have hstep_m : StronglyMeasurable[ℱ (s' + 1)] (mfPointwiseStepOp A B w s') :=
        ((stronglyMeasurable_const.add (hA s' hs'N)).mono hmono).add
          (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
              (stronglyMeasurable_discreteIncrement hw hs'N)).smul
              ((hB s' hs'N j).mono hmono))
      rw [show mfPointwiseTransitionOp A B w (s' + 1) k = fun ω ↦
          mfPointwiseStepOp A B w s' ω ∘L mfPointwiseTransitionOp A B w s' k ω by
        ext1 ω; exact mfPointwiseTransitionOp_succ_right A B w hks' ω]
      exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
        (hstep_m.prodMk ((ih hks' (hs'N.trans (Nat.le_succ N)) (by omega)).mono hmono))

/-- Integrability of the pointwise adjoint transition pullback $\Psi_{s, k}^* Y$ for
$k \le s \le N + 1$ and $Y \in L^2(P; E)$. -/
theorem integrable_adjoint_mfPointwiseTransitionOp (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} (hA : ∀ r ≤ N, StronglyMeasurable[ℱ r] (A r))
    {M_A : ℕ → ℝ} (hAb : ∀ r ≤ N, ∀ ω, ‖A r ω‖ ≤ M_A r)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} (hB : ∀ r ≤ N, ∀ j, StronglyMeasurable[ℱ r] (B r j))
    {M_B : ℕ → Fin d → ℝ} (hBb : ∀ r ≤ N, ∀ j ω, ‖B r j ω‖ ≤ M_B r j)
    {k s : ℕ} (hks : k ≤ s) (hs : s ≤ N + 1) {Y : Ω → E} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ (mfPointwiseTransitionOp A B w s k ω).adjoint (Y ω)) P := by
  have := hw.isProbabilityMeasure
  obtain ⟨_, hK_L2, _, hK_norm, _, _⟩ := ptTransDom_props hw hAb hBb hks hs
  refine (integrable_smul_of_memLp_two hK_L2 hY.norm).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
        ((stronglyMeasurable_mfPointwiseTransitionOp hw hA hB hks hs).mono
          (ℱ.le s)).aestronglyMeasurable).prodMk hY.aestronglyMeasurable))
    (ae_of_all _ fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hK_norm ω) (norm_nonneg _)))

/-- Identification of the $L^2$-adjoint action with the conditional pointwise adjoint pullback when
$A_1 = 0$ and $B_1 = 0$: for $k < s \le N + 1$ and $Y \in L^2(P; E)$ (and also for $s = k$ when $Y$
is strongly $\mathcal{F}_k$-measurable),
$\Phi_{s, k}^* Y = \mathbb{E}_P[\Psi_{s, k}^* Y \mid \mathcal{F}_k]$ a.e. -/
theorem mfTransitionOp_adjoint_ae_eq_condExp_pointwise (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} (hA : ∀ r ≤ N, StronglyMeasurable[ℱ r] (A r))
    {M_A : ℕ → ℝ} (hAb : ∀ r ≤ N, ∀ ω, ‖A r ω‖ ≤ M_A r)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} (hB : ∀ r ≤ N, ∀ j, StronglyMeasurable[ℱ r] (B r j))
    {M_B : ℕ → Fin d → ℝ} (hBb : ∀ r ≤ N, ∀ j ω, ‖B r j ω‖ ≤ M_B r j)
    {k s : ℕ} (hks : k ≤ s) (hs : s ≤ N + 1)
    {Y : Ω → E} (hY : MemLp Y 2 P) (hYk : k = s → StronglyMeasurable[ℱ k] Y) :
    ((mfTransitionOp hw hA hAb (fun _ _ ↦ stronglyMeasurable_const)
        (fun _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
        hB hBb (fun _ _ _ ↦ stronglyMeasurable_const)
        (fun _ _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp) s k).adjoint
      (hY.toLp Y) : Ω → E) =ᵐ[P]
      P[fun ω ↦ (mfPointwiseTransitionOp A B w s k ω).adjoint (Y ω) | ℱ k] := by
  have hp := hw.isProbabilityMeasure
  let Φ := mfTransitionOp hw hA hAb (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
    hB hBb (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
  rcases eq_or_lt_of_le hks with rfl | hlt
  · simp only [mfPointwiseTransitionOp_self, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, mfTransitionOp_self]
    rw [condExp_of_stronglyMeasurable (ℱ.le k) (hYk rfl) (hY.integrable one_le_two)]
    exact hY.coeFn_toLp
  · obtain ⟨_, hK_L2, hK_nn, hK_norm, hC_nn, hK_ce⟩ := ptTransDom_props hw hAb hBb hks hs
    let f : Ω → E := fun ω ↦ (mfPointwiseTransitionOp A B w s k ω).adjoint (Y ω)
    have hf_int := integrable_adjoint_mfPointwiseTransitionOp hw hA hAb hB hBb hks hs hY
    have hq_L2 : MemLp P[f | ℱ k] 2 P :=
      (memLp_condExp_smul_of_condSq (ℱ.le k) hY.norm hK_L2 hC_nn hK_ce).mono'
        ((stronglyMeasurable_condExp (m := ℱ k) (μ := P) (f := f)).mono
          (ℱ.le k)).aestronglyMeasurable
        (by
          have h_mono_ae : P[fun ω ↦ ‖f ω‖ | ℱ k] ≤ᵐ[P]
              P[fun ω ↦ ptTransDom M_A M_B w k s ω * ‖Y ω‖ | ℱ k] :=
            condExp_mono hf_int.norm (integrable_smul_of_memLp_two hK_L2 hY.norm)
              (ae_of_all _ fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
                rw [LinearIsometryEquiv.norm_map]
                exact mul_le_mul_of_nonneg_right (hK_norm ω) (norm_nonneg _)))
          filter_upwards [norm_condExp_le (μ := P) (m := ℱ k) f, h_mono_ae] with ω h1 h2
          exact h1.trans h2)
    have hΦ_pt : ∀ (r : ℕ), k ≤ r → r ≤ N + 1 → ∀ (v : Lp E 2 P),
        AEStronglyMeasurable[ℱ k] (v : Ω → E) P →
        (Φ r k v : Ω → E) =ᵐ[P] fun ω ↦ mfPointwiseTransitionOp A B w r k ω (v ω) := by
      intro r hr_k hr_N v hv_m
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr_k
      induction m generalizing r with
      | zero =>
          have hrk : r = k := by omega
          subst hrk; simp [Φ, mfTransitionOp_self]
      | succ m ih =>
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨k + m, by omega⟩
          have hr'k : k ≤ r' := by omega
          have hr'N : r' ≤ N := by omega
          have hΦ_r'm : AEStronglyMeasurable[ℱ r'] (Φ r' k v : Ω → E) P := by
            rcases eq_or_lt_of_le hr'k with rfl | hr'lt
            · simpa [Φ, mfTransitionOp_self] using hv_m
            · exact mfTransitionOp_range_measurable hw hA hAb _ _ hB hBb _ _ hr'lt
                (hr'N.trans (Nat.le_succ N)) v
          have hstep_eq : Φ (r' + 1) k v =
              mfTransitionStepOp hr'N hw (hA r' hr'N) (hAb r' hr'N) stronglyMeasurable_const
                (fun _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp) (hB r' hr'N) (hBb r' hr'N)
                (fun _ ↦ stronglyMeasurable_const)
                (fun _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp) (Φ r' k v) := by
            dsimp only [Φ]; rw [mfTransitionOp_succ_right hw hA hAb _ _ hB hBb _ _ hr'k hr'N]; rfl
          rw [hstep_eq]
          filter_upwards [mfTransitionStepOp_ae_eq hr'N hw (hA r' hr'N) (hAb r' hr'N)
              stronglyMeasurable_const (fun _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
              (hB r' hr'N) (hBb r' hr'N) (fun _ ↦ stronglyMeasurable_const)
              (fun _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp) (Φ r' k v),
            condExp_of_aestronglyMeasurable' (ℱ.le r') hΦ_r'm ((Lp.memLp _).integrable one_le_two),
            ih r' hr'k (hr'N.trans (Nat.le_succ N)) (by omega)] with ω hΘ hceω hω
          rw [hΘ, hceω, hω, mfPointwiseTransitionOp_succ_right A B w hr'k]
          simp [mfPointwiseStepOp_apply]
    have heq : (Φ s k).adjoint (hY.toLp Y) = hq_L2.toLp P[f | ℱ k] := by
      refine ext_inner_right ℝ fun u ↦ ?_
      let g : Ω → E := P[(u : Ω → E) | ℱ k]
      have hg_L2 := memLp_condExp_of_Lp_p (ℱ.le k) u
      let ξ : Lp E 2 P := hg_L2.toLp g
      have hξ_eq : ξ = (condExpL2 E ℝ (ℱ.le k) u : Lp E 2 P) := by
        ext1; exact hg_L2.coeFn_toLp.trans (condExpL2_coe_ae_eq_p (ℱ.le k) u)
      have hξ_m : AEStronglyMeasurable[ℱ k] (ξ : Ω → E) P :=
        (stronglyMeasurable_condExp (m := ℱ k) (μ := P)
          (f := (u : Ω → E))).aestronglyMeasurable.congr
          (by rw [hξ_eq]; exact condExpL2_coe_ae_eq_p (ℱ.le k) u)
      have hξ_ae : (ξ : Ω → E) =ᵐ[P] g := hg_L2.coeFn_toLp
      have hinner_fg_int : Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) P :=
        (integrable_smul_of_memLp_two hY.norm
          (memLp_smul_of_stronglyMeasurable_condSq (ℱ.le k) stronglyMeasurable_condExp hg_L2 hK_L2
            hC_nn hK_ce).norm).mono'
          (AEStronglyMeasurable.inner hf_int.aestronglyMeasurable
            ((stronglyMeasurable_condExp (m := ℱ k) (μ := P) (f := (u : Ω → E))).mono
              (ℱ.le k)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            refine (abs_real_inner_le_norm _ _).trans ?_
            have hfnorm : ‖f ω‖ ≤ ptTransDom M_A M_B w k s ω * ‖Y ω‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (by
                rw [LinearIsometryEquiv.norm_map]
                exact mul_le_mul_of_nonneg_right (hK_norm ω) (norm_nonneg _))
            have h1 := mul_le_mul_of_nonneg_right hfnorm (norm_nonneg (g ω))
            have h2 : ptTransDom M_A M_B w k s ω * ‖Y ω‖ * ‖g ω‖ =
                ‖Y ω‖ • ‖ptTransDom M_A M_B w k s ω • g ω‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK_nn ω), smul_eq_mul]; ring
            exact h1.trans_eq h2)
      have hq_meas : AEStronglyMeasurable[ℱ k] (hq_L2.toLp P[f | ℱ k] : Ω → E) P :=
        (stronglyMeasurable_condExp (m := ℱ k) (μ := P) (f := f)).aestronglyMeasurable.congr
          hq_L2.coeFn_toLp.symm
      have h_lhs : inner ℝ ((Φ s k).adjoint (hY.toLp Y)) u =
          ∫ ω, inner ℝ ((hY.toLp Y : Ω → E) ω) ((Φ s k ξ : Ω → E) ω) ∂P := by
        rw [ContinuousLinearMap.adjoint_inner_left, ← mfTransitionOp_comp_condExp hw hA hAb _ _
          hB hBb _ _ hlt hs u, ← hξ_eq, L2.inner_def]
      have h_rhs : inner ℝ (hq_L2.toLp P[f | ℱ k]) u =
          ∫ ω, inner ℝ ((hq_L2.toLp P[f | ℱ k] : Ω → E) ω) (g ω) ∂P := by
        have hc : inner ℝ u (hq_L2.toLp P[f | ℱ k]) = inner ℝ (hq_L2.toLp P[f | ℱ k]) u :=
          real_inner_comm ..
        rw [← hc, ← inner_condExpL2_eq_inner_fun (ℱ.le k) u (hq_L2.toLp P[f | ℱ k]) hq_meas,
          ← hξ_eq, real_inner_comm, L2.inner_def]
        exact integral_congr_ae (hξ_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hΦξ : (Φ s k ξ : Ω → E) =ᵐ[P] fun ω ↦ mfPointwiseTransitionOp A B w s k ω (g ω) := by
        filter_upwards [hΦ_pt s hks hs ξ hξ_m, hξ_ae] with ω h1 h2; rw [h1, h2]
      rw [h_lhs, h_rhs]
      calc
        ∫ ω, inner ℝ ((hY.toLp Y : Ω → E) ω) ((Φ s k ξ : Ω → E) ω) ∂P
            = ∫ ω, inner ℝ (f ω) (g ω) ∂P := integral_congr_ae (by
              filter_upwards [hY.coeFn_toLp, hΦξ] with ω h1 h2
              rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_left])
        _ = ∫ ω, P[fun ω' ↦ inner ℝ (f ω') (g ω') | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
        _ = ∫ ω, inner ℝ (P[f | ℱ k] ω) (g ω) ∂P := integral_congr_ae
              (condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) stronglyMeasurable_condExp
                hinner_fg_int hf_int)
        _ = ∫ ω, inner ℝ ((hq_L2.toLp P[f | ℱ k] : Ω → E) ω) (g ω) ∂P :=
              integral_congr_ae (hq_L2.coeFn_toLp.mono fun ω h1 ↦ by dsimp only; rw [h1])
    rw [heq]; exact hq_L2.coeFn_toLp

/-- Pointwise transition adjoint representation when $A_1 = 0$ and $B_1 = 0$: for $k \le N$,
$p_k = -\mathbb{E}_P[\Psi_{N+1, k}^* h_{\mathrm{term}} + \sum_{s=k}^N \Psi_{s, k}^* l_s \mid
\mathcal{F}_k]$ a.e. -/
theorem mfLinearBackward_ae_eq_condExp_pointwiseTransitionOp
    (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    {M_A : ℕ → ℝ} (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j))
    {M_B : ℕ → Fin d → ℝ} (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hl : ∀ k ≤ N, StronglyMeasurable[ℱ k] (l k)) (hlL : ∀ k ≤ N, MemLp (l k) 2 P)
    (hh : StronglyMeasurable[ℱ (N + 1)] h_term) (hhL : MemLp h_term 2 P)
    {k : ℕ} (hk : k ≤ N) :
    mfLinearBackward A 0 B 0 l h_term ℱ w P N k =ᵐ[P] fun ω ↦
      - P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') +
          ∑ s ∈ Finset.Icc k N,
            (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω := by
  have hp := hw.isProbabilityMeasure
  let Φ := mfTransitionOp hw hA hAb (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
    hB hBb (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
  have hAdj := mfLinearBackward_ae_eq_condExp_adjoint hw hA hAb
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp)
    hB hBb (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ _ ↦ show ‖(0 : E →L[ℝ] E)‖ ≤ (0 : ℝ) by simp) hl hlL hh hhL hk
  have h1 : P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' | ℱ k] =ᵐ[P]
      P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') | ℱ k] :=
    (condExp_congr_ae (mfTransitionOp_adjoint_ae_eq_condExp_pointwise hw hA hAb hB hBb
      (hk.trans (Nat.le_succ N)) le_rfl hhL (fun h_eq ↦ absurd h_eq (by omega)))).trans
      (condExp_condExp_of_le le_rfl (ℱ.le k))
  have h2 : ∀ s ∈ Finset.Icc k N, P[fun ω' ↦ ((Φ s k).adjoint (if hs : s ≤ N then
      (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] =ᵐ[P]
      P[fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] := by
    intro s hs_mem; obtain ⟨hks, hsN⟩ := Finset.mem_Icc.mp hs_mem
    have hdif : (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) = (hlL s hsN).toLp (l s) := by
      simp [hsN]
    rw [hdif]
    exact (condExp_congr_ae (mfTransitionOp_adjoint_ae_eq_condExp_pointwise hw hA hAb hB hBb hks
      (hsN.trans (Nat.le_succ N)) (hlL s hsN) (fun h_eq ↦ by
        rw [← h_eq]; exact hl k (hk)))).trans
      (condExp_condExp_of_le le_rfl (ℱ.le k))
  have hint_Φh : Integrable (fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω') P :=
    (Lp.memLp _).integrable one_le_two
  have hint_Φl : ∀ s ∈ Finset.Icc k N, Integrable (fun ω' ↦ ((Φ s k).adjoint
      (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω') P :=
    fun _ _ ↦ (Lp.memLp _).integrable one_le_two
  have hint_Ψh := integrable_adjoint_mfPointwiseTransitionOp hw hA hAb hB hBb
    (hk.trans (Nat.le_succ N)) le_rfl hhL
  have hint_Ψl : ∀ s ∈ Finset.Icc k N,
      Integrable (fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω')) P :=
    fun s hs_mem ↦ integrable_adjoint_mfPointwiseTransitionOp hw hA hAb hB hBb
      (Finset.mem_Icc.mp hs_mem).1 ((Finset.mem_Icc.mp hs_mem).2.trans (Nat.le_succ N))
      (hlL s (Finset.mem_Icc.mp hs_mem).2)
  have hLHS : P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' +
        ∑ s ∈ Finset.Icc k N, ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] =ᵐ[P]
      P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' | ℱ k] +
        ∑ s ∈ Finset.Icc k N, P[fun ω' ↦ ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] := by
    have hsu := condExp_finsetSum (μ := P) hint_Φl (ℱ k)
    have hsum_fn : (fun ω' ↦ ∑ s ∈ Finset.Icc k N, ((Φ s k).adjoint
        (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω') =
        ∑ s ∈ Finset.Icc k N, fun ω' ↦ ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' := by ext ω'; simp
    refine (condExp_add hint_Φh (integrable_finsetSum _ hint_Φl) (ℱ k)).trans ?_
    filter_upwards [hsu] with ω hω
    have hω' : P[∑ s ∈ Finset.Icc k N, fun ω' ↦ ((Φ s k).adjoint
        (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω =
        (∑ s ∈ Finset.Icc k N, P[fun ω' ↦ ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k]) ω := hω
    dsimp only [Pi.add_apply]; rw [hsum_fn, hω']
  have hRHS : P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') +
        ∑ s ∈ Finset.Icc k N,
          (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] =ᵐ[P]
      P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') | ℱ k] +
        ∑ s ∈ Finset.Icc k N,
          P[fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] := by
    have hsu := condExp_finsetSum (μ := P) hint_Ψl (ℱ k)
    have hsum_fn : (fun ω' ↦ ∑ s ∈ Finset.Icc k N,
        (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω')) =
        ∑ s ∈ Finset.Icc k N, fun ω' ↦
          (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') := by ext ω'; simp
    refine (condExp_add hint_Ψh (integrable_finsetSum _ hint_Ψl) (ℱ k)).trans ?_
    filter_upwards [hsu] with ω hω
    have hω' : P[∑ s ∈ Finset.Icc k N, fun ω' ↦
        (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω =
        (∑ s ∈ Finset.Icc k N,
          P[fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k]) ω := hω
    dsimp only [Pi.add_apply]; rw [hsum_fn, hω']
  have h2_ae : ∀ᵐ ω ∂P, ∀ s ∈ Finset.Icc k N, P[fun ω' ↦ ((Φ s k).adjoint
      (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω =
      P[fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω :=
    (ae_ball_iff (Finset.Icc k N).countable_toSet).mpr h2
  refine hAdj.trans ?_
  filter_upwards [hLHS, hRHS, h1, h2_ae] with ω hL hR h1ω h2ω
  have hL' : P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' +
        ∑ s ∈ Finset.Icc k N, ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω =
      P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' | ℱ k] ω +
        ∑ s ∈ Finset.Icc k N, P[fun ω' ↦ ((Φ s k).adjoint
          (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω := by
    simpa only [Pi.add_apply, Finset.sum_apply] using hL
  have hR' : P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') +
        ∑ s ∈ Finset.Icc k N,
          (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω =
      P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') | ℱ k] ω +
        ∑ s ∈ Finset.Icc k N,
          P[fun ω' ↦ (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω := by
    simpa only [Pi.add_apply, Finset.sum_apply] using hR
  change -P[fun ω' ↦ ((Φ (N + 1) k).adjoint (hhL.toLp h_term) : Ω → E) ω' +
      ∑ s ∈ Finset.Icc k N, ((Φ s k).adjoint
        (if hs : s ≤ N then (hlL s hs).toLp (l s) else 0) : Ω → E) ω' | ℱ k] ω =
    -P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω').adjoint (h_term ω') +
      ∑ s ∈ Finset.Icc k N,
        (mfPointwiseTransitionOp A B w s k ω').adjoint (l s ω') | ℱ k] ω
  rw [hL', hR', h1ω, Finset.sum_congr rfl fun s hs ↦ h2ω s hs]

/-- Invertible transition formula when $A_1 = 0$, $B_1 = 0$, and $\Psi_{\mathrm{inv}}$ is a
strongly $\mathcal{F}_k$-measurable a.e. left inverse to $\Psi_{k, 0}^*$:
$p_k = -\Psi_{\mathrm{inv}} \, \mathbb{E}_P[\Psi_{N+1, 0}^* h_{\mathrm{term}} +
\sum_{s=k}^N \Psi_{s, 0}^* l_s \mid \mathcal{F}_k]$ a.e. -/
theorem mfLinearBackward_ae_eq_inv_pointwiseTransitionOp
    (hw : IsDiscreteNoiseProcess ℱ w h N P)
    {A : ℕ → Ω → (E →L[ℝ] E)} (hA : ∀ k ≤ N, StronglyMeasurable[ℱ k] (A k))
    {M_A : ℕ → ℝ} (hAb : ∀ k ≤ N, ∀ ω, ‖A k ω‖ ≤ M_A k)
    {B : ℕ → Fin d → Ω → (E →L[ℝ] E)} (hB : ∀ k ≤ N, ∀ j, StronglyMeasurable[ℱ k] (B k j))
    {M_B : ℕ → Fin d → ℝ} (hBb : ∀ k ≤ N, ∀ j ω, ‖B k j ω‖ ≤ M_B k j)
    {l : ℕ → Ω → E} {h_term : Ω → E}
    (hl : ∀ k ≤ N, StronglyMeasurable[ℱ k] (l k)) (hlL : ∀ k ≤ N, MemLp (l k) 2 P)
    (hh : StronglyMeasurable[ℱ (N + 1)] h_term) (hhL : MemLp h_term 2 P)
    {k : ℕ} (hk : k ≤ N) {Ψ_inv : Ω → (E →L[ℝ] E)}
    (hΨ_inv_meas : StronglyMeasurable[ℱ k] Ψ_inv)
    (hΨ_inv_comp : ∀ᵐ ω ∂P,
      Ψ_inv ω ∘L (mfPointwiseTransitionOp A B w k 0 ω).adjoint = ContinuousLinearMap.id ℝ E) :
    mfLinearBackward A 0 B 0 l h_term ℱ w P N k =ᵐ[P] fun ω ↦
      - Ψ_inv ω (P[fun ω' ↦ (mfPointwiseTransitionOp A B w (N + 1) 0 ω').adjoint (h_term ω') +
          ∑ s ∈ Finset.Icc k N,
            (mfPointwiseTransitionOp A B w s 0 ω').adjoint (l s ω') | ℱ k] ω) := by
  have := hw.isProbabilityMeasure
  let f : Ω → E := fun ω ↦ (mfPointwiseTransitionOp A B w (N + 1) k ω).adjoint (h_term ω) +
    ∑ s ∈ Finset.Icc k N, (mfPointwiseTransitionOp A B w s k ω).adjoint (l s ω)
  let g : Ω → E := fun ω ↦ (mfPointwiseTransitionOp A B w (N + 1) 0 ω).adjoint (h_term ω) +
    ∑ s ∈ Finset.Icc k N, (mfPointwiseTransitionOp A B w s 0 ω).adjoint (l s ω)
  have hf_int : Integrable f P :=
    (integrable_adjoint_mfPointwiseTransitionOp hw hA hAb hB hBb
      (hk.trans (Nat.le_succ N)) le_rfl hhL).add
      (integrable_finsetSum _ fun s hs ↦ integrable_adjoint_mfPointwiseTransitionOp hw
        hA hAb hB hBb (Finset.mem_Icc.mp hs).1 ((Finset.mem_Icc.mp hs).2.trans (Nat.le_succ N))
        (hlL s (Finset.mem_Icc.mp hs).2))
  have hg_int : Integrable g P :=
    (integrable_adjoint_mfPointwiseTransitionOp hw hA hAb hB hBb
      (Nat.zero_le (N + 1)) le_rfl hhL).add
      (integrable_finsetSum _ fun s hs ↦ integrable_adjoint_mfPointwiseTransitionOp hw
        hA hAb hB hBb (Nat.zero_le s) ((Finset.mem_Icc.mp hs).2.trans (Nat.le_succ N))
        (hlL s (Finset.mem_Icc.mp hs).2))
  have hfg_ae : (fun ω ↦ Ψ_inv ω (g ω)) =ᵐ[P] f := by
    filter_upwards [hΨ_inv_comp] with ω hω
    have hterm : ∀ {s : ℕ}, k ≤ s → ∀ (Y : E),
        Ψ_inv ω ((mfPointwiseTransitionOp A B w s 0 ω).adjoint Y) =
          (mfPointwiseTransitionOp A B w s k ω).adjoint Y := fun {s} hks Y ↦ by
      have hadj := congrArg ContinuousLinearMap.adjoint
        (mfPointwiseTransitionOp_comp A B w (Nat.zero_le k) hks ω)
      rw [ContinuousLinearMap.adjoint_comp] at hadj
      calc
        Ψ_inv ω ((mfPointwiseTransitionOp A B w s 0 ω).adjoint Y)
            = (Ψ_inv ω ∘L ((mfPointwiseTransitionOp A B w k 0 ω).adjoint ∘L
                (mfPointwiseTransitionOp A B w s k ω).adjoint)) Y := by rw [hadj]; rfl
        _ = ((Ψ_inv ω ∘L (mfPointwiseTransitionOp A B w k 0 ω).adjoint) ∘L
              (mfPointwiseTransitionOp A B w s k ω).adjoint) Y := rfl
        _ = (mfPointwiseTransitionOp A B w s k ω).adjoint Y := by rw [hω]; rfl
    dsimp only [f, g]
    rw [map_add, map_sum, hterm (hk.trans (Nat.le_succ N)) (h_term ω)]
    congr 1; exact Finset.sum_congr rfl fun s hs ↦ hterm (Finset.mem_Icc.mp hs).1 (l s ω)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    hΨ_inv_meas (hf_int.congr hfg_ae.symm) hg_int
  filter_upwards [mfLinearBackward_ae_eq_condExp_pointwiseTransitionOp hw hA hAb hB hBb hl hlL hh
      hhL hk, condExp_congr_ae hfg_ae, hpull] with ω h1 h2 h3
  dsimp only [ContinuousLinearMap.id_apply] at h2 h3; rw [h1, ← h2, h3]

end PointwiseAnalysis
end PointwiseTransition

end PaperLib.ProbabilityTheory
