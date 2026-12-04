module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Semigroups.Group.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Dichotomies and Green Kernels for Strongly Continuous Groups

This module formalizes exponential dichotomies (both subspace-norm and Green-kernel forms) for
strongly continuous one-parameter operator groups (`TauCeti.Semigroups.StronglyContinuousGroup`) on
real normed and Banach spaces, the associated Green kernel $G_U(t)$, commutation on all of
$\mathbb{R}$, triviality of bounded homogeneous orbits (`eq_zero_of_bounded_orbit`), and the
improper Bochner Green convolution operator `greenConvolutionBCF` solving $z' = A z + g(t)$
uniquely in $C_b(\mathbb{R}, X)$.

## Main declarations

* `Dynamics.HasGroupSubspaceDichotomy`: subspace-norm exponential dichotomy $(P, k, \alpha)$
  on $P X$ ($t \ge 0$) and $(I_X - P) X$ ($t \le 0$).
* `Dynamics.HasGroupExpDichotomy`: Green-kernel exponential dichotomy $(P, k, \alpha)$ with
  $\|U(t) P x\| \le k e^{-\alpha t} \|x\|$ ($t \ge 0$) and
  $\|U(t)(I_X - P) x\| \le k e^{\alpha t} \|x\|$ ($t \le 0$).
* `Dynamics.groupGreenKernel`: Green kernel $G_U(t)$ ($U(t) P$ for $t \ge 0$,
  $-U(t)(I_X - P)$ for $t < 0$), with `_def`, `_apply_nonneg`, `_apply_neg`, and operator norm
  bound `norm_groupGreenKernel_le`.
* `Dynamics.HasGroupSubspaceDichotomy.comm_real` / `Dynamics.HasGroupExpDichotomy.comm_real`,
  `Dynamics.HasGroupExpDichotomy.to_subspaceDichotomy`,
  `Dynamics.HasGroupSubspaceDichotomy.to_expDichotomy`: commutation on $\mathbb{R}$ and equivalence
  of the two dichotomy forms.
* `Dynamics.eq_zero_of_bounded_orbit_of_subspaceDichotomy`: any vector with bounded group orbit on
  $\mathbb{R}$ vanishes under a subspace dichotomy.
* `Dynamics.greenConvolutionFun`, `Dynamics.greenConvolutionBCF`: improper Bochner convolution
  $(\mathcal{G}_U g)(t) = \int_{-\infty}^\infty G_U(t - s) g(s)\,\mathrm{d}s$ with uniform norm
  bounds `norm_greenConvolutionBCF_le` ($2 k \alpha^{-1} \|g\|_\infty$, and $k \alpha^{-1}
  \|g\|_\infty$ when $P = I_X$), mild-solution identity `greenConvolutionBCF_mild`, and uniqueness
  `eq_greenConvolutionBCF_of_mild`.
* `Dynamics.hasGroupExpDichotomy_expScalarGroup_pos`,
  `Dynamics.hasGroupExpDichotomy_splitHyperbolicGroup`,
  `Dynamics.exists_nontrivial_hasGroupExpDichotomy`,
  `Dynamics.not_hasGroupSubspaceDichotomy_expScalarGroup_zero`: nontrivial positive and negative
  diagonal/scalar group witnesses.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology

namespace Dynamics

section DichotomyDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Subspace-norm exponential dichotomy for a strongly continuous group `U` on `X` with projection
`P`, constant `k ≥ 1`, and rate `α > 0`: `P² = P`, `P` commutes with `U(t)` for `t ≥ 0`,
`‖U(t) (P x)‖ ≤ k e^{-α t} ‖P x‖` for `t ≥ 0`, and
`‖U(t) ((I - P) x)‖ ≤ k e^{α t} ‖(I - P) x‖` for `t ≤ 0`. -/
def HasGroupSubspaceDichotomy (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (k α : ℝ) : Prop :=
  P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
    (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
    (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖P x‖) ∧
    (∀ (x : X) (t : ℝ), t ≤ 0 →
      ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤
        k * Real.exp (α * t) * ‖(ContinuousLinearMap.id ℝ X - P) x‖)

/-- Definitional unfolding of `Dynamics.HasGroupSubspaceDichotomy`. -/
lemma hasGroupSubspaceDichotomy_def (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (k α : ℝ) :
    HasGroupSubspaceDichotomy U P k α =
      (P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
        (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
        (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖P x‖) ∧
        (∀ (x : X) (t : ℝ), t ≤ 0 →
          ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤
            k * Real.exp (α * t) * ‖(ContinuousLinearMap.id ℝ X - P) x‖)) := by rfl

/-- Characterization of `Dynamics.HasGroupSubspaceDichotomy`. -/
@[simp, grind =]
lemma hasGroupSubspaceDichotomy_iff {U : StronglyContinuousGroup X} {P : X →L[ℝ] X} {k α : ℝ} :
    HasGroupSubspaceDichotomy U P k α ↔
      P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
        (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
        (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖P x‖) ∧
        (∀ (x : X) (t : ℝ), t ≤ 0 →
          ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤
            k * Real.exp (α * t) * ‖(ContinuousLinearMap.id ℝ X - P) x‖) := by rfl

/-- Green-kernel exponential dichotomy for a strongly continuous group `U` on `X` with projection
`P`, constant `k ≥ 1`, and rate `α > 0`: `P² = P`, `P` commutes with `U(t)` for `t ≥ 0`,
`‖U(t) (P x)‖ ≤ k e^{-α t} ‖x‖` for `t ≥ 0`, and
`‖U(t) ((I - P) x)‖ ≤ k e^{α t} ‖x‖` for `t ≤ 0`. -/
def HasGroupExpDichotomy (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (k α : ℝ) : Prop :=
  P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
    (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
    (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖x‖) ∧
    (∀ (x : X) (t : ℝ), t ≤ 0 →
      ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤ k * Real.exp (α * t) * ‖x‖)

/-- Definitional unfolding of `Dynamics.HasGroupExpDichotomy`. -/
lemma hasGroupExpDichotomy_def (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (k α : ℝ) :
    HasGroupExpDichotomy U P k α =
      (P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
        (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
        (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖x‖) ∧
        (∀ (x : X) (t : ℝ), t ≤ 0 →
          ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤ k * Real.exp (α * t) * ‖x‖)) := by rfl

/-- Characterization of `Dynamics.HasGroupExpDichotomy`. -/
@[simp, grind =]
lemma hasGroupExpDichotomy_iff {U : StronglyContinuousGroup X} {P : X →L[ℝ] X} {k α : ℝ} :
    HasGroupExpDichotomy U P k α ↔
      P.comp P = P ∧ 1 ≤ k ∧ 0 < α ∧
        (∀ t ≥ 0, P.comp (U t) = (U t).comp P) ∧
        (∀ (x : X) (t : ℝ), 0 ≤ t → ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖x‖) ∧
        (∀ (x : X) (t : ℝ), t ≤ 0 →
          ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖ ≤ k * Real.exp (α * t) * ‖x‖) := by rfl

/-- Green kernel `G_U(t)` of a strongly continuous group `U` and projection `P`:
`U(t) ∘ P` for `t ≥ 0` and `-U(t) ∘ (I - P)` for `t < 0`. -/
noncomputable def groupGreenKernel (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (t : ℝ) :
    X →L[ℝ] X :=
  if 0 ≤ t then (U t).comp P else -((U t).comp (ContinuousLinearMap.id ℝ X - P))

/-- Definitional unfolding of `Dynamics.groupGreenKernel`. -/
lemma groupGreenKernel_def (U : StronglyContinuousGroup X) (P : X →L[ℝ] X) (t : ℝ) :
    groupGreenKernel U P t =
      if 0 ≤ t then (U t).comp P else -((U t).comp (ContinuousLinearMap.id ℝ X - P)) := by rfl

/-- Evaluation of `groupGreenKernel` for `t ≥ 0`. -/
@[simp, grind =]
lemma groupGreenKernel_apply_nonneg (U : StronglyContinuousGroup X) (P : X →L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    groupGreenKernel U P t x = U t (P x) := by
  simp [groupGreenKernel_def, ht]

/-- Evaluation of `groupGreenKernel` for `t < 0`. -/
@[simp, grind =]
lemma groupGreenKernel_apply_neg (U : StronglyContinuousGroup X) (P : X →L[ℝ] X)
    {t : ℝ} (ht : t < 0) (x : X) :
    groupGreenKernel U P t x = -(U t ((ContinuousLinearMap.id ℝ X - P) x)) := by
  simp [groupGreenKernel_def, not_le.mpr ht]

end DichotomyDefs

section BridgeAndHomogeneous

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma comm_real_of_comm_nonneg (U : StronglyContinuousGroup X) (P : X →L[ℝ] X)
    (hcomm : ∀ t ≥ 0, P.comp (U t) = (U t).comp P) (t : ℝ) :
    P.comp (U t) = (U t).comp P := by
  rcases le_or_gt 0 t with ht | ht
  · exact hcomm t ht
  · ext x
    have h1 := DFunLike.congr_fun (hcomm (-t) (by linarith)) (U t x)
    simp only [ContinuousLinearMap.comp_apply, U.map_neg_apply_map_apply] at h1
    have h2 := congrArg (U t) h1
    rw [U.map_apply_map_neg_apply] at h2
    exact h2.symm

/-- Commutation `P ∘ U(t) = U(t) ∘ P` extends from `t ≥ 0` to all `t ∈ ℝ`. -/
theorem HasGroupSubspaceDichotomy.comm_real {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupSubspaceDichotomy U P k α) (t : ℝ) :
    P.comp (U t) = (U t).comp P :=
  comm_real_of_comm_nonneg U P hd.2.2.2.1 t

/-- Commutation `(I - P) ∘ U(t) = U(t) ∘ (I - P)` holds for all `t ∈ ℝ`. -/
theorem HasGroupSubspaceDichotomy.comm_compl_real {U : StronglyContinuousGroup X}
    {P : X →L[ℝ] X} {k α : ℝ} (hd : HasGroupSubspaceDichotomy U P k α) (t : ℝ) :
    (ContinuousLinearMap.id ℝ X - P).comp (U t) =
      (U t).comp (ContinuousLinearMap.id ℝ X - P) := by
  ext x
  have hc := DFunLike.congr_fun (hd.comm_real t) x
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub] at hc ⊢
  rw [hc]

/-- Commutation `P ∘ U(t) = U(t) ∘ P` extends from `t ≥ 0` to all `t ∈ ℝ`. -/
theorem HasGroupExpDichotomy.comm_real {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (t : ℝ) :
    P.comp (U t) = (U t).comp P :=
  comm_real_of_comm_nonneg U P hd.2.2.2.1 t

/-- Commutation `(I - P) ∘ U(t) = U(t) ∘ (I - P)` holds for all `t ∈ ℝ`. -/
theorem HasGroupExpDichotomy.comm_compl_real {U : StronglyContinuousGroup X}
    {P : X →L[ℝ] X} {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (t : ℝ) :
    (ContinuousLinearMap.id ℝ X - P).comp (U t) =
      (U t).comp (ContinuousLinearMap.id ℝ X - P) := by
  ext x
  have hc := DFunLike.congr_fun (hd.comm_real t) x
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub] at hc ⊢
  rw [hc]

/-- Idempotence `P (P x) = P x`. -/
lemma HasGroupExpDichotomy.proj_proj {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (x : X) :
    P (P x) = P x :=
  DFunLike.congr_fun hd.1 x

/-- Complementary idempotence `(I - P) ((I - P) x) = (I - P) x`. -/
lemma HasGroupExpDichotomy.compl_compl {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (x : X) :
    (ContinuousLinearMap.id ℝ X - P) ((ContinuousLinearMap.id ℝ X - P) x) =
      (ContinuousLinearMap.id ℝ X - P) x := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hd.proj_proj]
  abel

/-- Every Green-kernel exponential dichotomy `(P, k, α)` implies the subspace-norm dichotomy bound
with the same constants `(P, k, α)`. -/
theorem HasGroupExpDichotomy.to_subspaceDichotomy {U : StronglyContinuousGroup X}
    {P : X →L[ℝ] X} {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) :
    HasGroupSubspaceDichotomy U P k α := by
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · simpa only [hd.proj_proj x] using hd.2.2.2.2.1 (P x) t ht
  · simpa only [hd.compl_compl x] using hd.2.2.2.2.2 ((ContinuousLinearMap.id ℝ X - P) x) t ht

/-- Every subspace-norm dichotomy bound `(P, k, α)` implies a Green-kernel exponential dichotomy
with constant `k * max 1 (max ‖P‖ ‖I - P‖)` and the same rate `α`. -/
theorem HasGroupSubspaceDichotomy.to_expDichotomy {U : StronglyContinuousGroup X}
    {P : X →L[ℝ] X} {k α : ℝ} (hd : HasGroupSubspaceDichotomy U P k α) :
    HasGroupExpDichotomy U P (k * max 1 (max ‖P‖ ‖ContinuousLinearMap.id ℝ X - P‖)) α := by
  set M := max 1 (max ‖P‖ ‖ContinuousLinearMap.id ℝ X - P‖)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hP_le : ‖P‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hQ_le : ‖ContinuousLinearMap.id ℝ X - P‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hd.1, one_le_mul_of_one_le_of_one_le hd.2.1 hM1, hd.2.2.1, hd.2.2.2.1, ?_, ?_⟩
  · intro x t ht
    calc ‖U t (P x)‖ ≤ k * Real.exp (-α * t) * ‖P x‖ := hd.2.2.2.2.1 x t ht
      _ ≤ k * Real.exp (-α * t) * (‖P‖ * ‖x‖) := by
          gcongr; exact P.le_opNorm x
      _ ≤ k * Real.exp (-α * t) * (M * ‖x‖) := by gcongr
      _ = (k * M) * Real.exp (-α * t) * ‖x‖ := by ring
  · intro x t ht
    calc ‖U t ((ContinuousLinearMap.id ℝ X - P) x)‖
        ≤ k * Real.exp (α * t) * ‖(ContinuousLinearMap.id ℝ X - P) x‖ := hd.2.2.2.2.2 x t ht
      _ ≤ k * Real.exp (α * t) * (‖ContinuousLinearMap.id ℝ X - P‖ * ‖x‖) := by
          gcongr; exact (ContinuousLinearMap.id ℝ X - P).le_opNorm x
      _ ≤ k * Real.exp (α * t) * (M * ‖x‖) := by gcongr
      _ = (k * M) * Real.exp (α * t) * ‖x‖ := by ring

/-- Pointwise norm bound on the Green kernel `‖groupGreenKernel U P t x‖ ≤ k e^{-α |t|} ‖x‖`. -/
theorem norm_groupGreenKernel_apply_le {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (t : ℝ) (x : X) :
    ‖groupGreenKernel U P t x‖ ≤ k * Real.exp (-α * |t|) * ‖x‖ := by
  rcases le_or_gt 0 t with ht | ht
  · rw [groupGreenKernel_apply_nonneg U P ht, abs_of_nonneg ht]
    exact hd.2.2.2.2.1 x t ht
  · rw [groupGreenKernel_apply_neg U P ht, norm_neg, abs_of_neg ht, mul_neg, neg_mul, neg_neg]
    exact hd.2.2.2.2.2 x t ht.le

/-- Operator norm bound `‖groupGreenKernel U P t‖ ≤ k e^{-α |t|}` for all `t ∈ ℝ`. -/
theorem norm_groupGreenKernel_le {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (t : ℝ) :
    ‖groupGreenKernel U P t‖ ≤ k * Real.exp (-α * |t|) := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun x ↦ norm_groupGreenKernel_apply_le hd t x

/-- **Uniqueness of Zero Among Bounded Homogeneous Orbits.**
If `U` satisfies a subspace dichotomy bound `(P, k, α)` and `x ∈ X` has a bounded orbit
`‖U t x‖ ≤ M` for all `t ∈ ℝ`, then `x = 0`. -/
theorem eq_zero_of_bounded_orbit_of_subspaceDichotomy {U : StronglyContinuousGroup X}
    {P : X →L[ℝ] X} {k α M : ℝ} (hd : HasGroupSubspaceDichotomy U P k α)
    {x : X} (hx : ∀ t : ℝ, ‖U t x‖ ≤ M) : x = 0 := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hα : 0 < α := hd.2.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg (U 0 x)).trans (hx 0)
  have hP_zero : P x = 0 := by
    have hle : ∀ t ≥ 0, ‖P x‖ ≤ (k * ‖P‖ * M) * Real.exp (-α * t) := fun t ht ↦ by
      have hid : P x = U t (P (U (-t) x)) := by
        have hc := DFunLike.congr_fun (hd.comm_real (-t)) x
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc, U.map_apply_map_neg_apply]
      rw [hid]
      calc ‖U t (P (U (-t) x))‖ ≤ k * Real.exp (-α * t) * ‖P (U (-t) x)‖ :=
            hd.2.2.2.2.1 (U (-t) x) t ht
        _ ≤ k * Real.exp (-α * t) * (‖P‖ * ‖U (-t) x‖) := by
            gcongr; exact P.le_opNorm _
        _ ≤ k * Real.exp (-α * t) * (‖P‖ * M) := by gcongr; exact hx (-t)
        _ = (k * ‖P‖ * M) * Real.exp (-α * t) := by ring
    have htend : Tendsto (fun t : ℝ ↦ (k * ‖P‖ * M) * Real.exp (-α * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      simpa only [mul_zero, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp harg).const_mul (k * ‖P‖ * M)
    exact norm_le_zero_iff.mp <| ge_of_tendsto htend (eventually_ge_atTop 0 |>.mono hle)
  have hQ_zero : (ContinuousLinearMap.id ℝ X - P) x = 0 := by
    set Q := ContinuousLinearMap.id ℝ X - P
    have hle : ∀ t ≥ 0, ‖Q x‖ ≤ (k * ‖Q‖ * M) * Real.exp (-α * t) := fun t ht ↦ by
      have hid : Q x = U (-t) (Q (U t x)) := by
        have hc := DFunLike.congr_fun (hd.comm_compl_real t) x
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc, U.map_neg_apply_map_apply]
      rw [hid]
      calc ‖U (-t) (Q (U t x))‖ ≤ k * Real.exp (α * (-t)) * ‖Q (U t x)‖ :=
            hd.2.2.2.2.2 (U t x) (-t) (neg_nonpos.mpr ht)
        _ = k * Real.exp (-α * t) * ‖Q (U t x)‖ := by ring_nf
        _ ≤ k * Real.exp (-α * t) * (‖Q‖ * ‖U t x‖) := by
            gcongr; exact Q.le_opNorm _
        _ ≤ k * Real.exp (-α * t) * (‖Q‖ * M) := by gcongr; exact hx t
        _ = (k * ‖Q‖ * M) * Real.exp (-α * t) := by ring
    have htend : Tendsto (fun t : ℝ ↦ (k * ‖Q‖ * M) * Real.exp (-α * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      simpa only [mul_zero, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp harg).const_mul (k * ‖Q‖ * M)
    exact norm_le_zero_iff.mp <| ge_of_tendsto htend (eventually_ge_atTop 0 |>.mono hle)
  have hdecomp : x = P x + (ContinuousLinearMap.id ℝ X - P) x := by simp
  rw [hdecomp, hP_zero, hQ_zero, add_zero]

/-- If `U` admits an exponential dichotomy `(P, k, α)` and `x ∈ X` has a bounded orbit on `ℝ`,
then `x = 0`. -/
theorem eq_zero_of_bounded_orbit {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U P k α) {x : X} (hx : ∀ t : ℝ, ‖U t x‖ ≤ M) :
    x = 0 :=
  eq_zero_of_bounded_orbit_of_subspaceDichotomy hd.to_subspaceDichotomy hx

end BridgeAndHomogeneous

section GreenConvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Pointwise Green convolution `(G_U * g)(t) = ∫ s in ℝ, groupGreenKernel U P (t - s) (g s)`. -/
noncomputable def greenConvolutionFun (U : StronglyContinuousGroup X) (P : X →L[ℝ] X)
    (g : ℝ → X) (t : ℝ) : X :=
  ∫ s : ℝ, groupGreenKernel U P (t - s) (g s)

omit [CompleteSpace X] in
/-- Definitional unfolding of `Dynamics.greenConvolutionFun`. -/
lemma greenConvolutionFun_def (U : StronglyContinuousGroup X) (P : X →L[ℝ] X)
    (g : ℝ → X) (t : ℝ) :
    greenConvolutionFun U P g t = ∫ s : ℝ, groupGreenKernel U P (t - s) (g s) := by rfl

private lemma integrableOn_Ioi_exp_neg_sub {α t : ℝ} (hα : 0 < α) (C : ℝ) :
    IntegrableOn (fun s : ℝ ↦ C * Real.exp (-α * (s - t))) (Ioi t) volume ∧
      ∫ s in Ioi t, C * Real.exp (-α * (s - t)) = C / α := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ -α * (u - t)) (-α) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x t)).const_mul (-α)
  have htend_arg : Tendsto (fun u : ℝ ↦ -α * (u - t)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
      (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * (s - t))) (Ioi t) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ ((Real.hasDerivAt_exp _).comp x (hd x) |>.neg.div_const α).congr_deriv
        (by field_simp [hα.ne']))
      (fun _ _ ↦ (Real.exp_pos _).le)
      ((Real.tendsto_exp_atBot.comp htend_arg).neg.div_const α)
  refine ⟨h1.const_mul C, ?_⟩
  have hlim : Tendsto (fun u : ℝ ↦ -(C / α) * Real.exp (-α * (u - t))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp htend_arg).const_mul
      (-(C / α))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun s ↦ -(C / α) * Real.exp (-α * (s - t)))
    (fun s _ ↦ ((Real.hasDerivAt_exp _).comp s (hd s) |>.const_mul (-(C / α))).congr_deriv
      (by field_simp [hα.ne']))
    (h1.const_mul C) hlim
  simpa only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] using hval

private lemma integrableOn_Iic_exp_neg_sub {α t : ℝ} (hα : 0 < α) (C : ℝ) :
    IntegrableOn (fun s : ℝ ↦ C * Real.exp (-α * (t - s))) (Iic t) volume ∧
      ∫ s in Iic t, C * Real.exp (-α * (t - s)) = C / α := by
  have hioi := integrableOn_Ioi_exp_neg_sub hα (t := 0) C
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioi 0 = Iio t := by ext s; simp
  have hmp := Measure.measurePreserving_sub_left volume t
  have hint_iio : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-α * (t - s))) (Iio t) volume := by
    have hm := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft t).measurableEmbedding).mpr
      (by simpa only [sub_zero] using hioi.1)
    rwa [hpre] at hm
  refine ⟨hint_iio.congr_set_ae Iio_ae_eq_Iic.symm, ?_⟩
  rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← hpre]
  have heq_int := hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding
    (fun u ↦ C * Real.exp (-α * (u - 0))) (Ioi 0)
  simpa only [sub_zero] using heq_int.trans hioi.2

private lemma integrable_exp_neg_abs_sub {α t : ℝ} (hα : 0 < α) (C : ℝ) :
    Integrable (fun s : ℝ ↦ C * Real.exp (-α * |t - s|)) volume ∧
      ∫ s : ℝ, C * Real.exp (-α * |t - s|) = 2 * C / α := by
  have hi_l := integrableOn_Iic_exp_neg_sub hα (t := t) C
  have hi_r := integrableOn_Ioi_exp_neg_sub hα (t := t) C
  have heq_l : EqOn (fun s : ℝ ↦ C * Real.exp (-α * |t - s|))
      (fun s : ℝ ↦ C * Real.exp (-α * (t - s))) (Iic t) := fun s hs ↦ by
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  have heq_r : EqOn (fun s : ℝ ↦ C * Real.exp (-α * |t - s|))
      (fun s : ℝ ↦ C * Real.exp (-α * (s - t))) (Ioi t) := fun s hs ↦ by
    dsimp only
    rw [abs_of_neg (sub_neg.mpr hs), neg_sub]
  have hint_l : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-α * |t - s|)) (Iic t) volume :=
    hi_l.1.congr_fun heq_l.symm measurableSet_Iic
  have hint_r : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-α * |t - s|)) (Ioi t) volume :=
    hi_r.1.congr_fun heq_r.symm measurableSet_Ioi
  have hint : Integrable (fun s : ℝ ↦ C * Real.exp (-α * |t - s|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := t)]
    exact hint_l.union hint_r
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := t),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_l hint_r,
    setIntegral_congr_fun measurableSet_Iic heq_l,
    setIntegral_congr_fun measurableSet_Ioi heq_r, hi_l.2, hi_r.2]
  ring

private lemma continuous_group_comp_continuous {U : StronglyContinuousGroup X} {g : ℝ → X}
    (hg : Continuous g) (t : ℝ) :
    Continuous (fun s : ℝ ↦ U (t - s) (g s)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  exact U.tendsto_apply ((continuous_const.sub continuous_id).continuousAt) (hg.continuousAt)

private lemma stronglyMeasurable_greenKernel_apply (U : StronglyContinuousGroup X)
    (P : X →L[ℝ] X) {g : ℝ → X} (hg : Continuous g) (t : ℝ) :
    StronglyMeasurable (fun s : ℝ ↦ groupGreenKernel U P (t - s) (g s)) := by
  have hc1 : Continuous (fun s : ℝ ↦ U (t - s) (P (g s))) :=
    continuous_group_comp_continuous (P.continuous.comp hg) t
  have hc2 : Continuous (fun s : ℝ ↦ -(U (t - s) ((ContinuousLinearMap.id ℝ X - P) (g s)))) :=
    (continuous_group_comp_continuous ((ContinuousLinearMap.id ℝ X - P).continuous.comp hg) t).neg
  have heq : (fun s : ℝ ↦ groupGreenKernel U P (t - s) (g s)) =
      fun s : ℝ ↦ if s ≤ t then U (t - s) (P (g s))
        else -(U (t - s) ((ContinuousLinearMap.id ℝ X - P) (g s))) := by
    ext s
    rcases le_or_gt s t with hst | hst
    · rw [groupGreenKernel_apply_nonneg U P (sub_nonneg.mpr hst)]
      simp [hst]
    · rw [groupGreenKernel_apply_neg U P (sub_neg.mpr hst)]
      simp [not_le.mpr hst]
  rw [heq]
  exact hc1.stronglyMeasurable.ite measurableSet_Iic hc2.stronglyMeasurable

/-- Integrability of `s ↦ groupGreenKernel U P (t - s) (g s)` on `ℝ` for continuous bounded `g`. -/
lemma integrable_groupGreenKernel_apply {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) {g : ℝ → X} (hg : Continuous g) {M : ℝ}
    (hM : ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ groupGreenKernel U P (t - s) (g s)) volume := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  refine (integrable_exp_neg_abs_sub hd.2.2.1 (t := t) (k * M)).1.mono'
    (stronglyMeasurable_greenKernel_apply U P hg t).aestronglyMeasurable ?_
  refine Eventually.of_forall fun s ↦ ?_
  calc ‖groupGreenKernel U P (t - s) (g s)‖
      ≤ k * Real.exp (-α * |t - s|) * ‖g s‖ := norm_groupGreenKernel_apply_le hd (t - s) (g s)
    _ ≤ k * Real.exp (-α * |t - s|) * M := by gcongr; exact hM s
    _ = (k * M) * Real.exp (-α * |t - s|) := by ring

/-- Integrability of `s ↦ groupGreenKernel U P (t - s) (g s)` for `g : ℝ →ᵇ X`. -/
lemma integrable_groupGreenKernel_bcf {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t : ℝ) :
    Integrable (fun s : ℝ ↦ groupGreenKernel U P (t - s) (g s)) volume :=
  integrable_groupGreenKernel_apply hd g.continuous (fun s ↦ g.norm_coe_le_norm s) t

/-- Splitting of `greenConvolutionFun` into stable `(Iic t)` and unstable `(Ioi t)` Bochner
integrals. -/
theorem greenConvolutionFun_eq_sub {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t : ℝ) :
    greenConvolutionFun U P g t =
      (∫ s in Iic t, U (t - s) (P (g s))) -
        ∫ s in Ioi t, U (t - s) ((ContinuousLinearMap.id ℝ X - P) (g s)) := by
  have hint := integrable_groupGreenKernel_bcf hd g t
  have hi_l : IntegrableOn (fun s ↦ groupGreenKernel U P (t - s) (g s)) (Iic t) volume :=
    hint.integrableOn
  have hi_r : IntegrableOn (fun s ↦ groupGreenKernel U P (t - s) (g s)) (Ioi t) volume :=
    hint.integrableOn
  rw [greenConvolutionFun_def, ← setIntegral_univ, ← Iic_union_Ioi (a := t),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi_l hi_r]
  have h1 : ∫ s in Iic t, groupGreenKernel U P (t - s) (g s) =
      ∫ s in Iic t, U (t - s) (P (g s)) :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦
      groupGreenKernel_apply_nonneg U P (sub_nonneg.mpr hs) (g s)
  have h2 : ∫ s in Ioi t, groupGreenKernel U P (t - s) (g s) =
      -∫ s in Ioi t, U (t - s) ((ContinuousLinearMap.id ℝ X - P) (g s)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      groupGreenKernel_apply_neg U P (sub_neg.mpr hs) (g s)
  rw [h1, h2, ← sub_eq_add_neg]

omit [CompleteSpace X] in
/-- Uniform bound on `greenConvolutionFun` when `‖g s‖ ≤ M` for all `s`:
`‖(G_U * g)(t)‖ ≤ 2 * k / α * M`. -/
theorem norm_greenConvolutionFun_le_of_bound {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U P k α) {g : ℝ → X}
    (hM : ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    ‖greenConvolutionFun U P g t‖ ≤ 2 * k / α * M := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  obtain ⟨hint_exp, hval_exp⟩ := integrable_exp_neg_abs_sub hd.2.2.1 (t := t) (k * M)
  rw [greenConvolutionFun_def]
  calc ‖∫ s : ℝ, groupGreenKernel U P (t - s) (g s)‖
      ≤ ∫ s : ℝ, (k * M) * Real.exp (-α * |t - s|) := by
        refine norm_integral_le_of_norm_le hint_exp (Eventually.of_forall fun s ↦ ?_)
        calc ‖groupGreenKernel U P (t - s) (g s)‖
            ≤ k * Real.exp (-α * |t - s|) * ‖g s‖ :=
              norm_groupGreenKernel_apply_le hd (t - s) (g s)
          _ ≤ k * Real.exp (-α * |t - s|) * M := by gcongr; exact hM s
          _ = (k * M) * Real.exp (-α * |t - s|) := by ring
    _ = 2 * (k * M) / α := hval_exp
    _ = 2 * k / α * M := by ring

omit [CompleteSpace X] in
/-- Pointwise bound on `greenConvolutionFun` for `g : ℝ →ᵇ X`. -/
theorem norm_greenConvolutionFun_le {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t : ℝ) :
    ‖greenConvolutionFun U P g t‖ ≤ 2 * k / α * ‖g‖ :=
  norm_greenConvolutionFun_le_of_bound hd (fun s ↦ g.norm_coe_le_norm s) t

/-- Improved pointwise bound `‖(G_U * g)(t)‖ ≤ (k / α) * M` when `P = I_X`. -/
theorem norm_greenConvolutionFun_le_of_proj_eq_id {U : StronglyContinuousGroup X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U (ContinuousLinearMap.id ℝ X) k α)
    {g : ℝ → X} (hg : Continuous g) (hM : ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    ‖greenConvolutionFun U (ContinuousLinearMap.id ℝ X) g t‖ ≤ k / α * M := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hint := integrable_groupGreenKernel_apply hd hg hM t
  obtain ⟨hi_l, hval_l⟩ := integrableOn_Iic_exp_neg_sub hd.2.2.1 (t := t) (k * M)
  rw [greenConvolutionFun_def, ← setIntegral_univ, ← Iic_union_Ioi (a := t),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hzero : ∫ s in Ioi t,
      groupGreenKernel U (ContinuousLinearMap.id ℝ X) (t - s) (g s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    rw [groupGreenKernel_apply_neg U (ContinuousLinearMap.id ℝ X) (sub_neg.mpr hs),
      sub_self, zero_apply, map_zero, neg_zero]
  rw [hzero, add_zero]
  calc ‖∫ s in Iic t, groupGreenKernel U (ContinuousLinearMap.id ℝ X) (t - s) (g s)‖
      ≤ ∫ s in Iic t, (k * M) * Real.exp (-α * (t - s)) := by
        refine norm_integral_le_of_norm_le hi_l ?_
        rw [ae_restrict_iff' measurableSet_Iic]
        refine Eventually.of_forall fun s (hs : s ≤ t) ↦ ?_
        rw [groupGreenKernel_apply_nonneg U _ (sub_nonneg.mpr hs), ContinuousLinearMap.id_apply]
        calc ‖U (t - s) (g s)‖
            = ‖U (t - s) (ContinuousLinearMap.id ℝ X (g s))‖ := rfl
          _ ≤ k * Real.exp (-α * (t - s)) * ‖g s‖ := hd.2.2.2.2.1 (g s) (t - s) (sub_nonneg.mpr hs)
          _ ≤ k * Real.exp (-α * (t - s)) * M := by gcongr; exact hM s
          _ = (k * M) * Real.exp (-α * (t - s)) := by ring
    _ = k * M / α := hval_l
    _ = k / α * M := by ring

/-- Mild variation-of-constants identity for `greenConvolutionFun` when `g` is continuous and
bounded: `(G_U * g)(t) = U (t - s) ((G_U * g)(s)) + ∫ τ in s..t, U (t - τ) (g τ)`. -/
theorem greenConvolutionFun_mild_of_bound {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U P k α) {g : ℝ → X} (hg : Continuous g)
    (hM : ∀ s : ℝ, ‖g s‖ ≤ M) (t s : ℝ) :
    greenConvolutionFun U P g t =
      U (t - s) (greenConvolutionFun U P g s) + ∫ τ in s..t, U (t - τ) (g τ) := by
  have hle_case : ∀ {a b : ℝ}, a ≤ b →
      greenConvolutionFun U P g b =
        U (b - a) (greenConvolutionFun U P g a) + ∫ τ in a..b, U (b - τ) (g τ) := by
    intro a b hab
    have hint_a := integrable_groupGreenKernel_apply hd hg hM a
    have hint_b := integrable_groupGreenKernel_apply hd hg hM b
    have hsplit : ∀ {r : ℝ}, Integrable (fun τ ↦ groupGreenKernel U P (r - τ) (g τ)) volume →
        greenConvolutionFun U P g r =
          (∫ τ in Iic r, U (r - τ) (P (g τ))) -
            ∫ τ in Ioi r, U (r - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) := fun {r} hr ↦ by
      rw [greenConvolutionFun_def, ← setIntegral_univ, ← Iic_union_Ioi (a := r),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hr.integrableOn hr.integrableOn]
      have h1 : ∫ τ in Iic r, groupGreenKernel U P (r - τ) (g τ) =
          ∫ τ in Iic r, U (r - τ) (P (g τ)) :=
        setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦
          groupGreenKernel_apply_nonneg U P (sub_nonneg.mpr hτ) (g τ)
      have h2 : ∫ τ in Ioi r, groupGreenKernel U P (r - τ) (g τ) =
          -∫ τ in Ioi r, U (r - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) := by
        rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦
          groupGreenKernel_apply_neg U P (sub_neg.mpr hτ) (g τ)
      rw [h1, h2, ← sub_eq_add_neg]
    have hi_a_st : IntegrableOn (fun τ ↦ U (a - τ) (P (g τ))) (Iic a) volume := by
      refine hint_a.integrableOn.congr_fun ?_ measurableSet_Iic
      intro τ hτ
      exact groupGreenKernel_apply_nonneg U P (sub_nonneg.mpr hτ) (g τ)
    have hi_a_un : IntegrableOn
        (fun τ ↦ U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) (Ioi a) volume := by
      refine hint_a.integrableOn.neg.congr_fun ?_ measurableSet_Ioi
      intro τ hτ
      simp only [Pi.neg_apply, groupGreenKernel_apply_neg U P (sub_neg.mpr hτ) (g τ), neg_neg]
    have hi_b_st : IntegrableOn (fun τ ↦ U (b - τ) (P (g τ))) (Iic b) volume := by
      refine hint_b.integrableOn.congr_fun ?_ measurableSet_Iic
      intro τ hτ
      exact groupGreenKernel_apply_nonneg U P (sub_nonneg.mpr hτ) (g τ)
    have hi_b_un : IntegrableOn
        (fun τ ↦ U (b - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) (Ioi b) volume := by
      refine hint_b.integrableOn.neg.congr_fun ?_ measurableSet_Ioi
      intro τ hτ
      simp only [Pi.neg_apply, groupGreenKernel_apply_neg U P (sub_neg.mpr hτ) (g τ), neg_neg]
    have hU_st : U (b - a) (∫ τ in Iic a, U (a - τ) (P (g τ))) =
        ∫ τ in Iic a, U (b - τ) (P (g τ)) := by
      rw [← ContinuousLinearMap.integral_comp_comm (U (b - a)) hi_a_st]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
      rw [← U.map_add_apply, show (b - a) + (a - τ) = b - τ by ring]
    have hsplit_st : ∫ τ in Iic b, U (b - τ) (P (g τ)) =
        (∫ τ in Iic a, U (b - τ) (P (g τ))) + ∫ τ in Ioc a b, U (b - τ) (P (g τ)) := by
      rw [← Iic_union_Ioc_eq_Iic hab,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (hi_b_st.mono_set (Iic_subset_Iic.mpr hab)) (hi_b_st.mono_set Ioc_subset_Iic_self)]
    have hsplit_un : ∫ τ in Ioi a, U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) =
        (∫ τ in Ioc a b, U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) +
          ∫ τ in Ioi b, U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hab,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi_a_un.mono_set Ioc_subset_Ioi_self) (hi_a_un.mono_set (Ioi_subset_Ioi hab))]
    have hU_un_mid : U (b - a) (∫ τ in Ioc a b,
          U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) =
        ∫ τ in Ioc a b, U (b - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) := by
      rw [← ContinuousLinearMap.integral_comp_comm (U (b - a))
        (hi_a_un.mono_set Ioc_subset_Ioi_self)]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [← U.map_add_apply, show (b - a) + (a - τ) = b - τ by ring]
    have hU_un_tail : U (b - a) (∫ τ in Ioi b,
          U (a - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) =
        ∫ τ in Ioi b, U (b - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ)) := by
      rw [← ContinuousLinearMap.integral_comp_comm (U (b - a))
        (hi_a_un.mono_set (Ioi_subset_Ioi hab))]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [← U.map_add_apply, show (b - a) + (a - τ) = b - τ by ring]
    have hsum_ioc : (∫ τ in Ioc a b, U (b - τ) (P (g τ))) +
        (∫ τ in Ioc a b, U (b - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) =
        ∫ τ in a..b, U (b - τ) (g τ) := by
      have hi1 : IntegrableOn (fun τ ↦ U (b - τ) (P (g τ))) (Ioc a b) volume :=
        hi_b_st.mono_set Ioc_subset_Iic_self
      have hi2 : IntegrableOn
          (fun τ ↦ U (b - τ) ((ContinuousLinearMap.id ℝ X - P) (g τ))) (Ioc a b) volume :=
        ((continuous_group_comp_continuous
          ((ContinuousLinearMap.id ℝ X - P).continuous.comp hg)
          b).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [← integral_add hi1 hi2, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [← map_add]; congr 1; simp [add_sub_cancel]
    rw [hsplit hint_b, hsplit hint_a, map_sub, hU_st, hsplit_un, map_add, hU_un_mid, hU_un_tail,
      hsplit_st, ← hsum_ioc]
    abel
  rcases le_total s t with hst | hts
  · exact hle_case hst
  · have hback := hle_case hts
    have happly := congrArg (U (t - s)) hback
    rw [map_add, ← U.map_add_apply, show (t - s) + (s - t) = 0 by ring, U.map_zero_apply] at happly
    have hint_b := (continuous_group_comp_continuous (U := U) hg s).intervalIntegrable
      (μ := volume) t s
    have hcomm_int : U (t - s) (∫ τ in t..s, U (s - τ) (g τ)) =
        ∫ τ in t..s, U (t - τ) (g τ) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (U (t - s)) hint_b]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← U.map_add_apply, show (t - s) + (s - τ) = t - τ by ring]
    rw [hcomm_int, intervalIntegral.integral_symm s t] at happly
    rw [happly, add_assoc, neg_add_cancel, add_zero]

/-- Continuity of `t ↦ greenConvolutionFun U P g t` on `ℝ` for continuous bounded `g`. -/
theorem continuous_greenConvolutionFun_of_bound {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U P k α) {g : ℝ → X} (hg : Continuous g)
    (hM : ∀ s : ℝ, ‖g s‖ ≤ M) :
    Continuous (greenConvolutionFun U P g) := by
  have heq : greenConvolutionFun U P g = fun t : ℝ ↦
      U t (greenConvolutionFun U P g 0) + ∫ τ in (0 : ℝ)..t, U (t - τ) (g τ) := by
    ext t
    simpa only [sub_zero] using greenConvolutionFun_mild_of_bound hd hg hM t 0
  rw [heq]
  refine (U.continuous_orbit _).add ?_
  rw [continuous_iff_continuousAt]
  intro t₀
  have h1 : Tendsto (fun t : ℝ ↦ U (t - t₀) (∫ τ in (0 : ℝ)..t₀, U (t₀ - τ) (g τ)))
      (𝓝 t₀) (𝓝 (∫ τ in (0 : ℝ)..t₀, U (t₀ - τ) (g τ))) := by
    have h0 := (U.continuous_orbit (∫ τ in (0 : ℝ)..t₀, U (t₀ - τ) (g τ))).tendsto 0
    have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right t₀).tendsto t₀
    simpa only [U.map_zero_apply, Function.comp_def] using h0.comp hsub
  obtain ⟨ω, M_U, hbU⟩ := U.existsGrowthBound
  have hM_U : 0 ≤ M_U := zero_le_one.trans hbU.one_le
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have htail_ev : Tendsto (fun t : ℝ ↦ ∫ τ in t₀..t, U (t - τ) (g τ)) (𝓝 t₀) (𝓝 0) := by
    have hbound : ∀ᶠ t in 𝓝 t₀,
        ‖∫ τ in t₀..t, U (t - τ) (g τ)‖ ≤ M_U * Real.exp (max ω 0 * 1) * M * |t - t₀| := by
      filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t (ht : dist t t₀ < 1)
      have hsub1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M_U * Real.exp (max ω 0 * 1) * M) fun τ hτ ↦ ?_).trans (by rw [mul_comm])
      have hτ_le : |t - τ| ≤ 1 := by
        rcases le_total t₀ t with hle | hle
        · rw [uIoc_of_le hle] at hτ
          rw [abs_of_nonneg (by linarith [hτ.2])]
          linarith [abs_of_nonneg (sub_nonneg.mpr hle), hτ.1]
        · rw [uIoc_of_ge hle] at hτ
          rw [abs_of_nonpos (by linarith [hτ.1])]
          linarith [abs_of_nonpos (sub_nonpos.mpr hle), hτ.2]
      calc ‖U (t - τ) (g τ)‖ ≤ ‖U (t - τ)‖ * ‖g τ‖ := (U (t - τ)).le_opNorm (g τ)
        _ ≤ (M_U * Real.exp (ω * |t - τ|)) * M := by
            gcongr
            · exact hbU.bound (t - τ)
            · exact hM τ
        _ ≤ (M_U * Real.exp (max ω 0 * 1)) * M :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr
                  ((mul_le_mul_of_nonneg_right (le_max_left ω 0) (abs_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left hτ_le (le_max_right ω 0))))
                hM_U)
              hM_nn
    have hzero_lim : Tendsto (fun t : ℝ ↦ M_U * Real.exp (max ω 0 * 1) * M * |t - t₀|)
        (𝓝 t₀) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ M_U * Real.exp (max ω 0 * 1) * M * |t - t₀|) := by
        fun_prop
      simpa using hcont.tendsto t₀
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero_lim)
  have hdecomp : ∀ t : ℝ, ∫ τ in (0 : ℝ)..t, U (t - τ) (g τ) =
      U (t - t₀) (∫ τ in (0 : ℝ)..t₀, U (t₀ - τ) (g τ)) + ∫ τ in t₀..t, U (t - τ) (g τ) := by
    intro t
    have hi0t₀ := (continuous_group_comp_continuous (U := U) hg t).intervalIntegrable
      (μ := volume) 0 t₀
    have hit₀t := (continuous_group_comp_continuous (U := U) hg t).intervalIntegrable
      (μ := volume) t₀ t
    have hi0t₀' := (continuous_group_comp_continuous (U := U) hg t₀).intervalIntegrable
      (μ := volume) 0 t₀
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0t₀ hit₀t]
    congr 1
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (U (t - t₀)) hi0t₀']
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← U.map_add_apply, show (t - t₀) + (t₀ - τ) = t - τ by ring]
  have hlim := h1.add htail_ev
  rw [add_zero] at hlim
  exact hlim.congr (fun t ↦ (hdecomp t).symm)

/-- Improper Bochner Green convolution operator `G_U * g ∈ C_b(ℝ, X)` for `g ∈ C_b(ℝ, X)`. -/
noncomputable def greenConvolutionBCF {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) : ℝ →ᵇ X :=
  mkOfBound
    ⟨greenConvolutionFun U P g,
      continuous_greenConvolutionFun_of_bound hd g.continuous (fun s ↦ g.norm_coe_le_norm s)⟩
    (2 * (2 * k / α * ‖g‖))
    (dist_le_two_norm' (norm_greenConvolutionFun_le hd g))

/-- Definitional unfolding of `Dynamics.greenConvolutionBCF`. -/
lemma greenConvolutionBCF_def {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t : ℝ) :
    greenConvolutionBCF hd g t = greenConvolutionFun U P g t := by rfl

/-- Evaluation of `greenConvolutionBCF`. -/
@[simp, grind =]
lemma greenConvolutionBCF_apply {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t : ℝ) :
    greenConvolutionBCF hd g t = greenConvolutionFun U P g t := by rfl

/-- Norm bound `‖greenConvolutionBCF hd g‖ ≤ (2 * k / α) * ‖g‖`. -/
theorem norm_greenConvolutionBCF_le {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) :
    ‖greenConvolutionBCF hd g‖ ≤ 2 * k / α * ‖g‖ := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hα : 0 < α := hd.2.2.1
  exact (norm_le (by positivity)).mpr (norm_greenConvolutionFun_le hd g)

/-- Improved norm bound `‖greenConvolutionBCF hd g‖ ≤ (k / α) * ‖g‖` when `P = I_X`. -/
theorem norm_greenConvolutionBCF_le_of_proj_eq_id {U : StronglyContinuousGroup X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U (ContinuousLinearMap.id ℝ X) k α)
    (g : ℝ →ᵇ X) :
    ‖greenConvolutionBCF hd g‖ ≤ k / α * ‖g‖ := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hα : 0 < α := hd.2.2.1
  exact (norm_le (by positivity)).mpr fun t ↦
    norm_greenConvolutionFun_le_of_proj_eq_id hd g.continuous (fun s ↦ g.norm_coe_le_norm s) t

/-- Difference bound `‖greenConvolutionBCF hd g₁ - greenConvolutionBCF hd g₂‖ ≤ (2 * k / α) *
‖g₁ - g₂‖`. -/
theorem norm_greenConvolutionBCF_sub_le {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g₁ g₂ : ℝ →ᵇ X) :
    ‖greenConvolutionBCF hd g₁ - greenConvolutionBCF hd g₂‖ ≤ 2 * k / α * ‖g₁ - g₂‖ := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hα : 0 < α := hd.2.2.1
  refine (norm_le (by positivity)).mpr fun t ↦ ?_
  have hsub : greenConvolutionBCF hd g₁ t - greenConvolutionBCF hd g₂ t =
      greenConvolutionFun U P (g₁ - g₂) t := by
    simp only [greenConvolutionBCF_apply, greenConvolutionFun_def]
    rw [← integral_sub (integrable_groupGreenKernel_bcf hd g₁ t)
      (integrable_groupGreenKernel_bcf hd g₂ t)]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    change groupGreenKernel U P (t - s) (g₁ s) - groupGreenKernel U P (t - s) (g₂ s) =
      groupGreenKernel U P (t - s) (g₁ s - g₂ s)
    rw [map_sub]
  change ‖greenConvolutionBCF hd g₁ t - greenConvolutionBCF hd g₂ t‖ ≤ _
  rw [hsub]
  exact norm_greenConvolutionFun_le hd (g₁ - g₂) t

/-- Improved difference bound `‖greenConvolutionBCF hd g₁ - greenConvolutionBCF hd g₂‖ ≤
(k / α) * ‖g₁ - g₂‖` when `P = I_X`. -/
theorem norm_greenConvolutionBCF_sub_le_of_proj_eq_id {U : StronglyContinuousGroup X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U (ContinuousLinearMap.id ℝ X) k α)
    (g₁ g₂ : ℝ →ᵇ X) :
    ‖greenConvolutionBCF hd g₁ - greenConvolutionBCF hd g₂‖ ≤ k / α * ‖g₁ - g₂‖ := by
  have hk_nn : 0 ≤ k := zero_le_one.trans hd.2.1
  have hα : 0 < α := hd.2.2.1
  refine (norm_le (by positivity)).mpr fun t ↦ ?_
  have hsub : greenConvolutionBCF hd g₁ t - greenConvolutionBCF hd g₂ t =
      greenConvolutionFun U (ContinuousLinearMap.id ℝ X) (g₁ - g₂) t := by
    simp only [greenConvolutionBCF_apply, greenConvolutionFun_def]
    rw [← integral_sub (integrable_groupGreenKernel_bcf hd g₁ t)
      (integrable_groupGreenKernel_bcf hd g₂ t)]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    change groupGreenKernel U (ContinuousLinearMap.id ℝ X) (t - s) (g₁ s) -
        groupGreenKernel U (ContinuousLinearMap.id ℝ X) (t - s) (g₂ s) =
      groupGreenKernel U (ContinuousLinearMap.id ℝ X) (t - s) (g₁ s - g₂ s)
    rw [map_sub]
  change ‖greenConvolutionBCF hd g₁ t - greenConvolutionBCF hd g₂ t‖ ≤ _
  rw [hsub]
  exact norm_greenConvolutionFun_le_of_proj_eq_id hd (g₁ - g₂).continuous
    (fun s ↦ (g₁ - g₂).norm_coe_le_norm s) t

/-- `greenConvolutionBCF hd g` is a mild solution on `ℝ` of `z' = A z + g(t)`. -/
theorem greenConvolutionBCF_mild {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) (t s : ℝ) :
    greenConvolutionBCF hd g t =
      U (t - s) (greenConvolutionBCF hd g s) + ∫ τ in s..t, U (t - τ) (g τ) :=
  greenConvolutionFun_mild_of_bound hd g.continuous (fun r ↦ g.norm_coe_le_norm r) t s

/-- **Uniqueness of Bounded Inhomogeneous Mild Solutions.**
Any bounded mild solution `z : ℝ → X` of `z' = A z + g(t)` coincides with
`greenConvolutionBCF hd g`. -/
theorem eq_greenConvolutionBCF_of_mild {U : StronglyContinuousGroup X} {P : X →L[ℝ] X}
    {k α M : ℝ} (hd : HasGroupExpDichotomy U P k α) (g : ℝ →ᵇ X) {z : ℝ → X}
    (hz_bdd : ∀ t : ℝ, ‖z t‖ ≤ M)
    (hz_mild : ∀ t s : ℝ, z t = U (t - s) (z s) + ∫ τ in s..t, U (t - τ) (g τ)) (t : ℝ) :
    z t = greenConvolutionBCF hd g t := by
  set d0 := z 0 - greenConvolutionBCF hd g 0
  have hd_orbit : ∀ τ : ℝ, z τ - greenConvolutionBCF hd g τ = U τ d0 := fun τ ↦ by
    have h1 := hz_mild τ 0
    have h2 := greenConvolutionBCF_mild hd g τ 0
    rw [sub_zero] at h1 h2
    rw [h1, h2, map_sub]
    abel
  have hd_bdd : ∀ τ : ℝ, ‖U τ d0‖ ≤ M + ‖greenConvolutionBCF hd g‖ := fun τ ↦ by
    rw [← hd_orbit τ]
    exact (norm_sub_le _ _).trans
      (add_le_add (hz_bdd τ) ((greenConvolutionBCF hd g).norm_coe_le_norm τ))
  have hd0 : d0 = 0 := eq_zero_of_bounded_orbit hd hd_bdd
  have hzt := hd_orbit t
  rw [hd0, map_zero] at hzt
  exact sub_eq_zero.mp hzt

end GreenConvolution

section Witnesses

/-- Scalar exponential group `t ↦ exp (-a * t) • id` on any real normed space `E`, with
inverse `t ↦ exp (a * t) • id` and two-sided growth bound. -/
noncomputable def expScalarGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) : StronglyContinuousGroup E where
  toFun t := Real.exp (-a * t) • ContinuousLinearMap.id ℝ E
  map_zero' := by simp
  map_add' s t := by
    ext x
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, smul_smul, ← Real.exp_add]
    congr 2; ring
  continuousAt_zero' x := by
    refine Continuous.continuousAt ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const

/-- Evaluation of `Dynamics.expScalarGroup`. -/
@[simp, grind =]
lemma expScalarGroup_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a t : ℝ) (x : E) :
    expScalarGroup E a t x = Real.exp (-a * t) • x := by rfl

/-- On any normed space `E`, `expScalarGroup E a` with `a > 0` admits an exponential dichotomy
with `P = id`, `k = 1`, and rate `a`. -/
theorem hasGroupExpDichotomy_expScalarGroup_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) :
    HasGroupExpDichotomy (expScalarGroup E a) (ContinuousLinearMap.id ℝ E) 1 a := by
  refine ⟨rfl, le_rfl, ha, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro x t _
    simp only [expScalarGroup_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, le_refl]
  · intro x t _
    simp only [sub_self, zero_apply, map_zero, norm_zero]
    positivity

/-- Split hyperbolic diagonal group on `E × F`: contraction `exp (-α t)` on `E` and expansion
`exp (α t)` on `F`. -/
noncomputable def splitHyperbolicGroup (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ) : StronglyContinuousGroup (E × F) where
  toFun t :=
    { toFun := fun p ↦ (Real.exp (-α * t) • p.1, Real.exp (α * t) • p.2)
      map_add' := fun p q ↦ by ext <;> simp [smul_add]
      map_smul' := fun r p ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)
      cont := ((continuous_const.smul continuous_fst).prodMk
        (continuous_const.smul continuous_snd)) }
  map_zero' := ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp) (by simp)
  map_add' s t := ContinuousLinearMap.ext fun p ↦ Prod.ext
    (by
      dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply]
      rw [smul_smul, ← Real.exp_add]
      congr 2; ring)
    (by
      dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply]
      rw [smul_smul, ← Real.exp_add]
      congr 2; ring)
  continuousAt_zero' p := by
    change ContinuousAt (fun t : ℝ ↦ (Real.exp (-α * t) • p.1, Real.exp (α * t) • p.2)) 0
    refine Continuous.continuousAt ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const).prodMk
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const)

/-- Evaluation of `Dynamics.splitHyperbolicGroup`. -/
@[simp, grind =]
lemma splitHyperbolicGroup_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α t : ℝ) (p : E × F) :
    splitHyperbolicGroup E F α t p = (Real.exp (-α * t) • p.1, Real.exp (α * t) • p.2) := by rfl

/-- The stable projection `P(x, y) = (x, 0)` on `E × F` gives an exponential dichotomy for
`splitHyperbolicGroup E F α` whenever `0 < α`, with `k = 1` and rate `α`. -/
theorem hasGroupExpDichotomy_splitHyperbolicGroup {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 < α) :
    HasGroupExpDichotomy (splitHyperbolicGroup E F α)
      ((ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F)) 1 α := by
  set P : E × F →L[ℝ] E × F :=
    (ContinuousLinearMap.inl ℝ E F).comp (ContinuousLinearMap.fst ℝ E F)
  refine ⟨by ext p <;> simp [P], le_rfl, hα, ?_, ?_, ?_⟩
  · intro t _
    ext p <;> simp [P]
  · intro p t _
    have hP : P p = (p.1, (0 : F)) := rfl
    rw [hP, splitHyperbolicGroup_apply, smul_zero, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (Real.exp_pos _).le
  · intro p t _
    have hQ : (ContinuousLinearMap.id ℝ (E × F) - P) p = ((0 : E), p.2) := by
      ext <;> simp [P]
    rw [hQ, splitHyperbolicGroup_apply, smul_zero, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_left (norm_snd_le p) (Real.exp_pos _).le

/-- Positive nontrivial witness: `splitHyperbolicGroup ℝ ℝ 1` admits an exponential dichotomy on
the nontrivial Banach space `ℝ × ℝ`. -/
theorem exists_nontrivial_hasGroupExpDichotomy :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (U : StronglyContinuousGroup E) (P : E →L[ℝ] E) (k α : ℝ),
      HasGroupExpDichotomy U P k α :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    splitHyperbolicGroup ℝ ℝ 1,
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ), 1, 1,
    hasGroupExpDichotomy_splitHyperbolicGroup zero_lt_one⟩

/-- Negative nontrivial witness: on any nontrivial real normed space `E`, the trivial identity
group `expScalarGroup E 0` admits no subspace dichotomy `(P, k, α)` because nonzero vectors have
constant bounded orbits. -/
theorem not_hasGroupSubspaceDichotomy_expScalarGroup_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (P : E →L[ℝ] E) (k α : ℝ) :
    ¬ HasGroupSubspaceDichotomy (expScalarGroup E 0) P k α := by
  intro hd
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hbdd : ∀ t : ℝ, ‖expScalarGroup E 0 t x‖ ≤ ‖x‖ := fun t ↦ by
    simp [expScalarGroup_apply]
  exact hx (eq_zero_of_bounded_orbit_of_subspaceDichotomy hd hbdd)

end Witnesses

end Dynamics

end
