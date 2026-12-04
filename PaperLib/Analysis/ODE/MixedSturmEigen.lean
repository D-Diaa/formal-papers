module

public import PaperLib.Analysis.ODE.MixedSturmGreen

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Mixed Neumann–Dirichlet Sturm–Liouville Green's Operator and Principal Eigenpair

This module develops the linear Green's integral operator and principal Sturm–Liouville
eigenpair for the one-dimensional mixed Neumann–Dirichlet boundary value problem on `[0, 1]`:
$$-u''(t) + \beta(t) u(t) = g(t) \quad (t \in (0, 1)), \qquad u'(0) = 0, \qquad u(1) = 0,$$
together with the weighted principal eigenvalue problem
$$-u''(t) = \lambda b(t) u(t) \quad (t \in (0, 1)), \qquad u'(0) = 0, \qquad u(1) = 0.$$

## Main declarations

* `ODE.mixedBvpGreenOp`: the integral Green's operator $(S_\beta g)(t) = \int_0^1 G_\beta(t, s)
  g(s)\,ds$, with $C^2([0, 1])$ regularity `ODE.contDiffOn_mixedBvpGreenOp`, boundary value
  problem `ODE.mixedBvpGreenOp_ode`, `ODE.mixedBvpGreenOp_ode_Ioo`,
  `ODE.derivWithin_mixedBvpGreenOp_zero`, `ODE.deriv_mixedBvpGreenOp_zero`,
  `ODE.mixedBvpGreenOp_one`, uniqueness `ODE.mixedBvpGreenOp_unique`, cone inequalities
  `ODE.mixedBvpGreenOp_nonneg`, `ODE.mixedBvpDelta_mul_diag_mul_mixedBvpGreenOp_le`, and
  `ODE.mixedBvpDelta_mul_diag_mul_iSup_abs_mixedBvpGreenOp_le`, and integration-by-parts symmetry
  `ODE.integral_mixedBvpOp_mul_eq`.
* `ODE.mixedBvpFirstEig`, `ODE.mixedBvpFirstEigFun`: the principal eigenvalue $\lambda_1(b) > 0$
  and normalized positive eigenfunction $\phi_1(b)$ for nonnegative nontrivial continuous
  weights $b$ on $[0, 1]$, with spectral specification `ODE.mixedBvpFirstEigFun_spec`, strict
  positivity on $[0, 1)$ `ODE.mixedBvpFirstEigFun_pos_on_Ico`, monotonicity
  `ODE.deriv_mixedBvpFirstEigFun_nonpos`, upper bound `ODE.mixedBvpFirstEigFun_le_one`, and
  uniqueness `ODE.mixedBvpFirstEig_unique`.
* `ODE.mixedBvpFirstEig_const`, `ODE.mixedBvpFirstEigFun_const`: explicit closed-form spectral
  witnesses for constant positive weights $b \equiv c > 0$ ($\pi^2 / (4 c)$, $\cos(\pi t / 2)$).
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

/-! ### Linear Mixed BVP Green's Operator $S_\beta$ -/

section GreenOperator

/-- Linear Green's operator $(S_\beta g)(t) := \int_0^1 G_\beta(t, s) g(s)\,ds$ solving the mixed
Neumann–Dirichlet problem $-u'' + \beta u = g$ on $(0, 1)$, $u'(0) = 0$, $u(1) = 0$. -/
noncomputable def mixedBvpGreenOp (β : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, mixedBvpGreen β t s * g s

/-- Function-level unfolding of `ODE.mixedBvpGreenOp`. -/
theorem mixedBvpGreenOp_def (β : ℝ → ℝ) (g : ℝ → ℝ) :
    mixedBvpGreenOp β g = fun t ↦ ∫ s in (0 : ℝ)..1, mixedBvpGreen β t s * g s := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpGreenOp`. -/
@[grind =]
theorem mixedBvpGreenOp_apply (β : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    mixedBvpGreenOp β g t = ∫ s in (0 : ℝ)..1, mixedBvpGreen β t s * g s := by rfl

private noncomputable def mixedBvpGreenAux (β : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (mixedBvpEta β 1)⁻¹ *
    (mixedBvpZeta β t *
        (∫ s in (0 : ℝ)..t, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s) +
      mixedBvpEta β t *
        (∫ s in t..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s))

private noncomputable def mixedBvpGreenAuxDeriv (β : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (mixedBvpEta β 1)⁻¹ *
    (deriv (mixedBvpZeta β) t *
        (∫ s in (0 : ℝ)..t, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s) +
      deriv (mixedBvpEta β) t *
        (∫ s in t..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s))

private theorem mixedBvpGreenOp_eqOn_aux {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    EqOn (mixedBvpGreenOp β g) (mixedBvpGreenAux β g) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hG_cont : Continuous (fun s ↦ mixedBvpGreen β t s) :=
    (continuous_mixedBvpGreen hβ).comp (continuous_const.prodMk continuous_id)
  have hint : IntervalIntegrable (fun s ↦ mixedBvpGreen β t s * g s) volume 0 1 :=
    (hG_cont.continuousOn.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hsub1 : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hsub2 : uIcc t 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1
  rw [mixedBvpGreenOp_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1) (hint.mono_set hsub2)]
  dsimp only [mixedBvpGreenAux]
  have hleft :
      ∫ s in (0 : ℝ)..t, mixedBvpGreen β t s * g s =
        (mixedBvpEta β 1)⁻¹ * (mixedBvpZeta β t *
          ∫ s in (0 : ℝ)..t, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s) := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul
      (r := (mixedBvpEta β 1)⁻¹ * mixedBvpZeta β t) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [TauCeti.extendIcc_of_mem zero_le_one g ⟨hs.1, hs.2.trans ht.2⟩, mixedBvpGreen_apply]
    split_ifs with hts
    · rw [le_antisymm hs.2 hts]; ring
    · ring
  have hright :
      ∫ s in t..1, mixedBvpGreen β t s * g s =
        (mixedBvpEta β 1)⁻¹ * (mixedBvpEta β t *
          ∫ s in t..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s) := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul
      (r := (mixedBvpEta β 1)⁻¹ * mixedBvpEta β t) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs
    rw [TauCeti.extendIcc_of_mem zero_le_one g ⟨ht.1.trans hs.1, hs.2⟩, mixedBvpGreen_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hs.1).elim]; ring
  rw [hleft, hright]; ring

private theorem hasDerivAt_left_green_int {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (t : ℝ) :
    HasDerivAt
      (fun r ↦ ∫ s in (0 : ℝ)..r, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s)
      (mixedBvpEta β t * TauCeti.extendIcc 0 1 zero_le_one g t) t :=
  (((continuous_mixedBvpEta hβ).mul
    (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hg)).integral_hasStrictDerivAt 0
    t).hasDerivAt

private theorem hasDerivAt_right_green_int {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (t : ℝ) :
    HasDerivAt
      (fun r ↦ ∫ s in r..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s)
      (-(mixedBvpZeta β t * TauCeti.extendIcc 0 1 zero_le_one g t)) t := by
  rw [show (fun r ↦ ∫ s in r..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s) =
      fun r ↦ -(∫ s in (1 : ℝ)..r, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s) from
    funext fun r ↦ intervalIntegral.integral_symm 1 r]
  exact (((continuous_mixedBvpZeta hβ).mul
    (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hg)).integral_hasStrictDerivAt 1
    t).hasDerivAt.neg

private theorem hasDerivAt_mixedBvpGreenAux {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (t : ℝ) :
    HasDerivAt (mixedBvpGreenAux β g) (mixedBvpGreenAuxDeriv β g t) t := by
  have hzeta_d := (hasDerivAt_mixedBvpZeta hβ t).differentiableAt.hasDerivAt
  have heta_d := (hasDerivAt_mixedBvpEta hβ t).differentiableAt.hasDerivAt
  convert (((hzeta_d.fun_mul (hasDerivAt_left_green_int hβ hg t)).fun_add
    (heta_d.fun_mul (hasDerivAt_right_green_int hβ hg t))).const_mul
    (mixedBvpEta β 1)⁻¹).congr_deriv ?_ using 1
  · rfl
  · dsimp only [mixedBvpGreenAuxDeriv]; ring

private theorem hasDerivAt_deriv_mixedBvpGreenAux {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1)) (t : ℝ) :
    HasDerivAt (deriv (mixedBvpGreenAux β g))
      (TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpGreenAux β g t -
        TauCeti.extendIcc 0 1 zero_le_one g t) t := by
  rw [show deriv (mixedBvpGreenAux β g) = mixedBvpGreenAuxDeriv β g from
    funext fun s ↦ (hasDerivAt_mixedBvpGreenAux hβ hg s).deriv]
  convert ((((hasDerivAt_deriv_mixedBvpZeta_extend hβ t).fun_mul
    (hasDerivAt_left_green_int hβ hg t)).fun_add
    ((hasDerivAt_deriv_mixedBvpEta_extend hβ t).fun_mul
      (hasDerivAt_right_green_int hβ hg t))).const_mul (mixedBvpEta β 1)⁻¹).congr_deriv ?_
    using 1
  · rfl
  · have hW := mixedBvpEta_wronskian_mixedBvpZeta_univ hβ t
    have heta1_ne : mixedBvpEta β 1 ≠ 0 :=
      (mixedBvpEta_pos hβ hβ_nonneg (right_mem_Icc.2 zero_le_one)).ne'
    dsimp only [mixedBvpGreenAux]
    calc (mixedBvpEta β 1)⁻¹ *
          ((TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpZeta β t) *
              (∫ s in (0 : ℝ)..t, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s) +
            deriv (mixedBvpZeta β) t * (mixedBvpEta β t * TauCeti.extendIcc 0 1 zero_le_one g t) +
            ((TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpEta β t) *
              (∫ s in t..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s) +
            deriv (mixedBvpEta β) t *
              (-(mixedBvpZeta β t * TauCeti.extendIcc 0 1 zero_le_one g t))))
        = TauCeti.extendIcc 0 1 zero_le_one β t *
            ((mixedBvpEta β 1)⁻¹ *
              (mixedBvpZeta β t *
                  (∫ s in (0 : ℝ)..t, mixedBvpEta β s * TauCeti.extendIcc 0 1 zero_le_one g s) +
                mixedBvpEta β t *
                  (∫ s in t..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s))) -
          ((mixedBvpEta β 1)⁻¹ *
            (deriv (mixedBvpEta β) t * mixedBvpZeta β t -
              mixedBvpEta β t * deriv (mixedBvpZeta β) t)) *
            TauCeti.extendIcc 0 1 zero_le_one g t := by ring
      _ = _ := by rw [hW, inv_mul_cancel₀ heta1_ne, one_mul]

private theorem contDiff_mixedBvpGreenAux {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1)) :
    ContDiff ℝ 2 (mixedBvpGreenAux β g) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mixedBvpGreenAux hβ hg t).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_mixedBvpGreenAux hβ hβ_nonneg hg t).differentiableAt, ?_⟩
  rw [show deriv (deriv (mixedBvpGreenAux β g)) = fun t ↦
      TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpGreenAux β g t -
        TauCeti.extendIcc 0 1 zero_le_one g t from
    funext fun t ↦ (hasDerivAt_deriv_mixedBvpGreenAux hβ hβ_nonneg hg t).deriv]
  exact ((TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hβ).mul
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_mixedBvpGreenAux hβ hg t).continuousAt)).sub
    (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hg)

/-- $C^2$ regularity of $S_\beta g$ on $[0, 1]$ whenever $\beta \ge 0$ and $g$ are continuous on
$[0, 1]$. -/
theorem contDiffOn_mixedBvpGreenOp {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1)) :
    ContDiffOn ℝ 2 (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1) :=
  (contDiff_mixedBvpGreenAux hβ hβ_nonneg hg).contDiffOn.congr (mixedBvpGreenOp_eqOn_aux hβ hg)

/-- Within-$[0, 1]$ differential equation
$-(S_\beta g)''_{[0,1]}(t) + \beta(t) (S_\beta g)(t) = g(t)$ for all $t \in [0, 1]$. -/
theorem mixedBvpGreenOp_ode {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    -derivWithin (derivWithin (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t +
        β t * mixedBvpGreenOp β g t = g t := by
  have heq : EqOn (derivWithin (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1))
      (deriv (mixedBvpGreenAux β g)) (Icc (0 : ℝ) 1) := fun s hs ↦ by
    rw [(((hasDerivAt_mixedBvpGreenAux hβ hg s).hasDerivWithinAt (s := Icc 0 1)).congr
      (mixedBvpGreenOp_eqOn_aux hβ hg) (mixedBvpGreenOp_eqOn_aux hβ hg hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs), (hasDerivAt_mixedBvpGreenAux hβ hg s).deriv]
  have hd2 : HasDerivWithinAt (derivWithin (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1))
      (TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpGreenAux β g t -
        TauCeti.extendIcc 0 1 zero_le_one g t) (Icc (0 : ℝ) 1) t :=
    ((hasDerivAt_deriv_mixedBvpGreenAux hβ hβ_nonneg hg t).hasDerivWithinAt
      (s := Icc 0 1)).congr heq (heq ht)
  rw [hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
    TauCeti.extendIcc_of_mem zero_le_one β ht,
    TauCeti.extendIcc_of_mem zero_le_one g ht,
    ← mixedBvpGreenOp_eqOn_aux hβ hg ht]; ring

/-- Interior differential equation $-(S_\beta g)''(t) + \beta(t) (S_\beta g)(t) = g(t)$ on
$(0, 1)$. -/
theorem mixedBvpGreenOp_ode_Ioo {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    -deriv (deriv (mixedBvpGreenOp β g)) t + β t * mixedBvpGreenOp β g t = g t := by
  have hev : mixedBvpGreenOp β g =ᶠ[𝓝 t] mixedBvpGreenAux β g :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) (mixedBvpGreenOp_eqOn_aux hβ hg)
  rw [hev.deriv.deriv_eq, (hasDerivAt_deriv_mixedBvpGreenAux hβ hβ_nonneg hg t).deriv,
    TauCeti.extendIcc_of_mem zero_le_one β (Ioo_subset_Icc_self ht),
    TauCeti.extendIcc_of_mem zero_le_one g (Ioo_subset_Icc_self ht),
    ← mixedBvpGreenOp_eqOn_aux hβ hg (Ioo_subset_Icc_self ht)]; ring

/-- Homogeneous Neumann condition $(S_\beta g)'_{[0, 1]}(0) = 0$. -/
@[simp]
theorem derivWithin_mixedBvpGreenOp_zero {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    derivWithin (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1) 0 = 0 := by
  have hd : HasDerivWithinAt (mixedBvpGreenOp β g)
      (mixedBvpGreenAuxDeriv β g 0) (Icc (0 : ℝ) 1) 0 :=
    ((hasDerivAt_mixedBvpGreenAux hβ hg 0).hasDerivWithinAt (s := Icc 0 1)).congr
      (mixedBvpGreenOp_eqOn_aux hβ hg)
      (mixedBvpGreenOp_eqOn_aux hβ hg (left_mem_Icc.2 zero_le_one))
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
  dsimp only [mixedBvpGreenAuxDeriv]
  simp [deriv_mixedBvpEta_zero hβ]

/-- Full two-sided Neumann condition $(S_\beta g)'(0) = 0$. -/
@[simp]
theorem deriv_mixedBvpGreenOp_zero {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    deriv (mixedBvpGreenOp β g) 0 = 0 := by
  let c : ℝ := (mixedBvpEta β 1)⁻¹ *
    ∫ s in (0 : ℝ)..1, mixedBvpZeta β s * TauCeti.extendIcc 0 1 zero_le_one g s
  have hle : ∀ t ≤ (0 : ℝ), mixedBvpGreenOp β g t = c * mixedBvpEta β t := by
    intro t ht
    rw [mixedBvpGreenOp_apply]
    dsimp only [c]
    rw [← mul_rotate,
      ← intervalIntegral.integral_const_mul
        (r := mixedBvpEta β t * (mixedBvpEta β 1)⁻¹) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [TauCeti.extendIcc_of_mem zero_le_one g hs, mixedBvpGreen_apply,
      ite_eq_left_iff.mpr fun h ↦ (h (ht.trans hs.1)).elim]; ring
  have hd_left : HasDerivWithinAt (mixedBvpGreenOp β g) 0 (Iic (0 : ℝ)) 0 := by
    have hmul : HasDerivWithinAt (fun t ↦ c * mixedBvpEta β t) 0 (Iic (0 : ℝ)) 0 := by
      simpa [deriv_mixedBvpEta_zero hβ] using
        ((hasDerivAt_mixedBvpEta hβ 0).differentiableAt.hasDerivAt.const_mul c).hasDerivWithinAt
          (s := Iic (0 : ℝ))
    exact hmul.congr hle (hle 0 le_rfl)
  have hd_right : HasDerivWithinAt (mixedBvpGreenOp β g) 0 (Ici (0 : ℝ)) 0 := by
    have hd_icc : HasDerivWithinAt (mixedBvpGreenOp β g) 0 (Icc (0 : ℝ) 1) 0 := by
      have hd0 := ((hasDerivAt_mixedBvpGreenAux hβ hg 0).hasDerivWithinAt (s := Icc 0 1)).congr
        (mixedBvpGreenOp_eqOn_aux hβ hg)
        (mixedBvpGreenOp_eqOn_aux hβ hg (left_mem_Icc.2 zero_le_one))
      have hzero : mixedBvpGreenAuxDeriv β g 0 = 0 := by
        dsimp only [mixedBvpGreenAuxDeriv]
        simp [deriv_mixedBvpEta_zero hβ]
      rwa [hzero] at hd0
    exact hd_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  have hunion := hd_left.union hd_right
  rw [Iic_union_Ici] at hunion
  exact (hasDerivWithinAt_univ.1 hunion).deriv

/-- Homogeneous Dirichlet condition $(S_\beta g)(1) = 0$. -/
@[simp]
theorem mixedBvpGreenOp_one {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    mixedBvpGreenOp β g 1 = 0 := by
  rw [mixedBvpGreenOp_eqOn_aux hβ hg (right_mem_Icc.2 zero_le_one)]
  dsimp only [mixedBvpGreenAux]
  rw [mixedBvpZeta_one, intervalIntegral.integral_same]
  ring

private theorem derivWithin_Icc_eq_deriv_on_Ioo {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc (0 : ℝ) 1) t = deriv f t :=
  (((hf.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))

private theorem secondDerivWithin_Icc_eq_deriv_on_Ioo {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t = deriv (deriv f) t := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hd1 : derivWithin f (Icc (0 : ℝ) 1) =ᶠ[𝓝 t] deriv f :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
      derivWithin_Icc_eq_deriv_on_Ioo hf hs
  have hf' : ContDiffOn ℝ 1 (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hf
    exact hf.2.2
  have hd1' : derivWithin (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t =
      deriv (derivWithin f (Icc (0 : ℝ) 1)) t :=
    ((hf'.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt.derivWithin
      (hud t (Ioo_subset_Icc_self ht))
  rw [hd1', hd1.deriv_eq]

private theorem secondDeriv_sub_on_Ioo {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1)) (hv : ContDiffOn ℝ 2 v (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (fun s ↦ u s - v s)) t = deriv (deriv u) t - deriv (deriv v) t := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hdiff_u' : DifferentiableAt ℝ (deriv u) t := by
    have hev : deriv u =ᶠ[𝓝 t] derivWithin u (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
        (derivWithin_Icc_eq_deriv_on_Ioo hu hs).symm
    rw [hev.differentiableAt_iff]
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hu
    exact (hu.2.2.differentiableOn one_ne_zero).differentiableAt hnhds
  have hdiff_v' : DifferentiableAt ℝ (deriv v) t := by
    have hev : deriv v =ᶠ[𝓝 t] derivWithin v (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
        (derivWithin_Icc_eq_deriv_on_Ioo hv hs).symm
    rw [hev.differentiableAt_iff]
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hv
    exact (hv.2.2.differentiableOn one_ne_zero).differentiableAt hnhds
  have hderiv_sub : deriv (fun s ↦ u s - v s) =ᶠ[𝓝 t] fun s ↦ deriv u s - deriv v s := by
    filter_upwards [((hu.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
      hnhds,
      ((hv.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
        hnhds] with s hsu hsv
    exact deriv_sub hsu hsv
  rw [hderiv_sub.deriv_eq]; exact deriv_sub hdiff_u' hdiff_v'

private theorem eqOn_Ioo_zero_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1)) (hf_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hint0 : ∫ t in (0 : ℝ)..1, f t = 0) :
    EqOn f (fun _ ↦ 0) (Ioo (0 : ℝ) 1) := by
  have hae_nonneg : (0 : ℝ → ℝ) ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) 1 ∪ Ioc 1 0))] f := by
    rw [Ioc_eq_empty (not_lt.2 zero_le_one), union_empty]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      hf_nonneg t (Ioc_subset_Icc_self ht)
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg
    (hf_cont.intervalIntegrable_of_Icc zero_le_one)).1 hint0
  rw [Ioc_eq_empty (not_lt.2 zero_le_one), union_empty] at hae
  intro t ht
  by_contra! hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf_nonneg t (Ioo_subset_Icc_self ht)) hne.symm
  have hev_pos : ∀ᶠ s in 𝓝[Ioc (0 : ℝ) 1] t, 0 < f s :=
    ((hf_cont t (Ioo_subset_Icc_self ht)).mono Ioc_subset_Icc_self).eventually (lt_mem_nhds hpos)
  rw [Filter.Eventually, mem_nhdsWithin] at hev_pos
  obtain ⟨U, hU_open, htU, hU_sub⟩ := hev_pos
  have hvol_pos : 0 < volume (U ∩ Ioo (0 : ℝ) 1) :=
    (hU_open.inter isOpen_Ioo).measure_pos volume ⟨t, htU, ht⟩
  have hmeas : MeasurableSet (U ∩ Ioo (0 : ℝ) 1) := (hU_open.inter isOpen_Ioo).measurableSet
  have hsub_ioc : U ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ Ioo_subset_Ioc_self hs.2
  have hle_res : volume.restrict (Ioc (0 : ℝ) 1) (U ∩ Ioo (0 : ℝ) 1) ≤ 0 :=
    (ae_iff.1 hae) ▸ measure_mono fun s hs ↦ ne_of_gt (hU_sub ⟨hs.1, Ioo_subset_Ioc_self hs.2⟩)
  rw [Measure.restrict_apply hmeas, inter_eq_left.2 hsub_ioc] at hle_res
  exact not_lt.mpr hle_res hvol_pos

/-- Integration-by-parts symmetry on $[0, 1]$ for $C^2([0, 1])$ functions satisfying the mixed
Neumann–Dirichlet boundary conditions $u'_{[0,1]}(0) = 0 = u(1)$ and $v'_{[0,1]}(0) = 0 = v(1)$. -/
theorem integral_mixedBvpOp_mul_eq {β u v : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1)) (hv : ContDiffOn ℝ 2 v (Icc (0 : ℝ) 1))
    (hu0 : derivWithin u (Icc (0 : ℝ) 1) 0 = 0) (hu1 : u 1 = 0)
    (hv0 : derivWithin v (Icc (0 : ℝ) 1) 0 = 0) (hv1 : v 1 = 0) :
    ∫ t in (0 : ℝ)..1,
        (-derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * u t) * v t =
      ∫ t in (0 : ℝ)..1,
        (-derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * v t) * u t := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hu' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (derivWithin u (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    ((hu.of_le one_le_two).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v (derivWithin v (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    ((hv.of_le one_le_two).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hu hv
  have hu'_c1 := hu.2.2
  have hv'_c1 := hv.2.2
  have hu'' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin u (Icc (0 : ℝ) 1))
        (derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ (hu'_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hv'' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin v (Icc (0 : ℝ) 1))
        (derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ (hv'_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl,
    contDiffOn_one_iff_derivWithin hud] at hu'_c1 hv'_c1
  let F : ℝ → ℝ := fun t ↦
    u t * derivWithin v (Icc (0 : ℝ) 1) t - derivWithin u (Icc (0 : ℝ) 1) t * v t
  let F' : ℝ → ℝ := fun t ↦
    (-derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * u t) * v t -
    (-derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * v t) * u t
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (hu.1.continuousOn.mul hv'_c1.1.continuousOn).sub (hu'_c1.1.continuousOn.mul hv.1.continuousOn)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    exact ((((hu' t (Ioo_subset_Icc_self ht)).fun_mul
      (hv'' t (Ioo_subset_Icc_self ht))).fun_sub
      ((hu'' t (Ioo_subset_Icc_self ht)).fun_mul
        (hv' t (Ioo_subset_Icc_self ht)))).congr_deriv
      (by dsimp only [F']; ring)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint1 : IntervalIntegrable
      (fun t ↦ (-derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * u t) * v t)
      volume 0 1 :=
    ((hu'_c1.2.neg.add (hβ.mul hu.1.continuousOn)).mul
      hv.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable
      (fun t ↦ (-derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + β t * v t) * u t)
      volume 0 1 :=
    ((hv'_c1.2.neg.add (hβ.mul hv.1.continuousOn)).mul
      hu.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
    (hint1.sub hint2)
  have hF1 : F 1 = 0 := by simp [F, hu1, hv1]
  have hF0 : F 0 = 0 := by simp [F, hu0, hv0]
  rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
  exact sub_eq_zero.1 hftc

/-- Uniqueness for the linear mixed Neumann–Dirichlet BVP: any $C^2([0, 1])$ solution $u$ of
$-u'' + \beta u = g$ on $(0, 1)$ with $u'_{[0,1]}(0) = 0$ and $u(1) = 0$ equals $S_\beta g$ on
$[0, 1]$. -/
theorem mixedBvpGreenOp_unique {β g u : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1))
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1))
    (hu_ode : ∀ t ∈ Ioo (0 : ℝ) 1, -deriv (deriv u) t + β t * u t = g t)
    (hu0 : derivWithin u (Icc (0 : ℝ) 1) 0 = 0) (hu1 : u 1 = 0) :
    EqOn u (mixedBvpGreenOp β g) (Icc (0 : ℝ) 1) := by
  let w : ℝ → ℝ := fun t ↦ u t - mixedBvpGreenOp β g t
  have hs_c2 := contDiffOn_mixedBvpGreenOp hβ hβ_nonneg hg
  have hw_c2 : ContDiffOn ℝ 2 w (Icc (0 : ℝ) 1) := hu.sub hs_c2
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hw_c1 : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1) := hw_c2.of_le one_le_two
  let w₁ : ℝ → ℝ := derivWithin w (Icc (0 : ℝ) 1)
  let w₂ : ℝ → ℝ := derivWithin w₁ (Icc (0 : ℝ) 1)
  have hw₁_c1 : ContDiffOn ℝ 1 w₁ (Icc (0 : ℝ) 1) := by
    have h := hw_c2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at h
    exact h.2.2
  have hw₂_cont : ContinuousOn w₂ (Icc (0 : ℝ) 1) :=
    ((contDiffOn_one_iff_derivWithin hud).1 hw₁_c1).2
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w₁ t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    (hw_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hw₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w₁ (w₂ t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    (hw₁_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hw1 : w 1 = 0 := by dsimp [w]; rw [hu1, mixedBvpGreenOp_one hβ hg, sub_self]
  have hw₁0 : w₁ 0 = 0 := by
    have hd : HasDerivWithinAt w (0 - 0) (Icc (0 : ℝ) 1) 0 :=
      (((hu.of_le one_le_two).differentiableOn one_ne_zero 0
        (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt.congr_deriv hu0).sub
        (((hs_c2.of_le one_le_two).differentiableOn one_ne_zero 0
          (left_mem_Icc.2 zero_le_one)).hasDerivWithinAt.congr_deriv
          (derivWithin_mixedBvpGreenOp_zero hβ hg))
    simpa [w₁] using hd.derivWithin (hud 0 (left_mem_Icc.2 zero_le_one))
  have hw₂_ioo : EqOn w₂ (fun t ↦ β t * w t) (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only [w₂]
    rw [secondDerivWithin_Icc_eq_deriv_on_Ioo hw_c2 ht, secondDeriv_sub_on_Ioo hu hs_c2 ht]
    have h1 := hu_ode t ht
    have h3 := mixedBvpGreenOp_ode_Ioo hβ hβ_nonneg hg ht
    dsimp only [w]; linarith
  have hw₂_icc : EqOn w₂ (fun t ↦ β t * w t) (Icc (0 : ℝ) 1) :=
    hw₂_ioo.of_subset_closure hw₂_cont (hβ.mul hw_c2.continuousOn) Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).ge
  have hprod_cont : ContinuousOn (fun s ↦ w s * w₁ s) (Icc (0 : ℝ) 1) :=
    hw_c2.continuousOn.mul hw₁_c1.continuousOn
  have hprod_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ w s * w₁ s) (w₁ t ^ 2 + β t * w t ^ 2) t := fun t ht ↦
    (((hw_deriv t (Ioo_subset_Icc_self ht)).fun_mul
      (hw₁_deriv t (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).congr_deriv (by rw [hw₂_icc (Ioo_subset_Icc_self ht)]; ring)
  have hint_cont : ContinuousOn (fun t ↦ w₁ t ^ 2 + β t * w t ^ 2) (Icc (0 : ℝ) 1) :=
    (hw₁_c1.continuousOn.pow 2).add (hβ.mul (hw_c2.continuousOn.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hprod_cont
    hprod_deriv (hint_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [hw1, hw₁0, zero_mul, mul_zero, sub_zero] at hftc
  have hzero_ioo := eqOn_Ioo_zero_of_integral_eq_zero hint_cont
    (fun t ht ↦ add_nonneg (sq_nonneg _) (mul_nonneg (hβ_nonneg t ht) (sq_nonneg _))) hftc
  have hw₁_icc : EqOn w₁ (fun _ ↦ 0) (Icc (0 : ℝ) 1) :=
    EqOn.of_subset_closure
      (fun t ht ↦ by
        have hsum0 := hzero_ioo ht
        have ht1 : 0 ≤ w₁ t ^ 2 := sq_nonneg _
        have ht2 : 0 ≤ β t * w t ^ 2 :=
          mul_nonneg (hβ_nonneg t (Ioo_subset_Icc_self ht)) (sq_nonneg _)
        exact sq_eq_zero_iff.1 (by linarith))
      hw₁_c1.continuousOn continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
  intro t ht
  have h := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hw_deriv s hs).congr_deriv (hw₁_icc hs)) (C := 0)
    (fun _ _ ↦ norm_zero.le) (right_mem_Icc.2 zero_le_one) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hw1] at h
  exact sub_eq_zero.1 h

/-- Nonnegativity $(S_\beta g)(t) \ge 0$ on $[0, 1]$ when $g \ge 0$ on $[0, 1]$. -/
theorem mixedBvpGreenOp_nonneg {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t)
    (hg_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixedBvpGreenOp β g t := by
  rw [mixedBvpGreenOp_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    mul_nonneg (mixedBvpGreen_nonneg hβ hβ_nonneg ht hs) (hg_nonneg s hs)

private theorem mixedBvpGreenOp_le_integral_diag {β g : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) (hg : ContinuousOn g (Icc 0 1))
    (hg_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mixedBvpGreenOp β g t ≤ ∫ s in (0 : ℝ)..1, mixedBvpGreen β s s * g s := by
  have hint_t : IntervalIntegrable (fun s ↦ mixedBvpGreen β t s * g s) volume 0 1 :=
    (((continuous_mixedBvpGreen hβ).comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      hg).intervalIntegrable_of_Icc zero_le_one
  have hint_d : IntervalIntegrable (fun s ↦ mixedBvpGreen β s s * g s) volume 0 1 :=
    (((continuous_mixedBvpGreen hβ).comp (continuous_id.prodMk continuous_id)).continuousOn.mul
      hg).intervalIntegrable_of_Icc zero_le_one
  rw [mixedBvpGreenOp_apply]
  exact intervalIntegral.integral_mono_on zero_le_one hint_t hint_d fun s hs ↦
    mul_le_mul_of_nonneg_right (mixedBvpGreen_le_diag hβ hβ_nonneg ht hs) (hg_nonneg s hs)

/-- Two-point cone inequality $\delta_\beta G_\beta(t, t) (S_\beta g)(r) \le (S_\beta g)(t)$ for
all $t, r \in [0, 1]$ when $g \ge 0$ is continuous on $[0, 1]$. -/
theorem mixedBvpDelta_mul_diag_mul_mixedBvpGreenOp_le {β g : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc 0 1)) (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t)
    (hg : ContinuousOn g (Icc 0 1)) (hg_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) {t r : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreenOp β g r ≤ mixedBvpGreenOp β g t := by
  have hconst_nonneg : 0 ≤ mixedBvpDelta β * mixedBvpGreen β t t :=
    mul_nonneg (mixedBvpDelta_pos hβ hβ_nonneg).le (mixedBvpGreen_nonneg hβ hβ_nonneg ht ht)
  have hint_d : IntervalIntegrable (fun s ↦ mixedBvpGreen β s s * g s) volume 0 1 :=
    (((continuous_mixedBvpGreen hβ).comp (continuous_id.prodMk continuous_id)).continuousOn.mul
      hg).intervalIntegrable_of_Icc zero_le_one
  have hint_t : IntervalIntegrable (fun s ↦ mixedBvpGreen β t s * g s) volume 0 1 :=
    (((continuous_mixedBvpGreen hβ).comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      hg).intervalIntegrable_of_Icc zero_le_one
  calc mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreenOp β g r
      ≤ mixedBvpDelta β * mixedBvpGreen β t t *
          ∫ s in (0 : ℝ)..1, mixedBvpGreen β s s * g s :=
        mul_le_mul_of_nonneg_left (mixedBvpGreenOp_le_integral_diag hβ hβ_nonneg hg hg_nonneg hr)
          hconst_nonneg
    _ = ∫ s in (0 : ℝ)..1,
          (mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreen β s s) * g s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
    _ ≤ ∫ s in (0 : ℝ)..1, mixedBvpGreen β t s * g s :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hint_d.const_mul (mixedBvpDelta β * mixedBvpGreen β t t)).congr
            fun s _ ↦ by ring)
          hint_t fun s hs ↦ mul_le_mul_of_nonneg_right
            (mixedBvpDelta_mul_diag_le_mixedBvpGreen hβ hβ_nonneg ht hs) (hg_nonneg s hs)
    _ = mixedBvpGreenOp β g t := rfl

/-- Supremum cone inequality
$\delta_\beta G_\beta(t, t) \sup_{r \in [0, 1]} |(S_\beta g)(r)| \le (S_\beta g)(t)$ for all
$t \in [0, 1]$ when $g \ge 0$ is continuous on $[0, 1]$. -/
theorem mixedBvpDelta_mul_diag_mul_iSup_abs_mixedBvpGreenOp_le {β g : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc 0 1)) (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t)
    (hg : ContinuousOn g (Icc 0 1)) (hg_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mixedBvpDelta β * mixedBvpGreen β t t *
        (⨆ r ∈ Icc (0 : ℝ) 1, |mixedBvpGreenOp β g r|) ≤
      mixedBvpGreenOp β g t := by
  have hconst_nonneg : 0 ≤ mixedBvpDelta β * mixedBvpGreen β t t :=
    mul_nonneg (mixedBvpDelta_pos hβ hβ_nonneg).le (mixedBvpGreen_nonneg hβ hβ_nonneg ht ht)
  set D : ℝ := ∫ s in (0 : ℝ)..1, mixedBvpGreen β s s * g s
  have hD_nonneg : 0 ≤ D :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mixedBvpGreen_nonneg hβ hβ_nonneg hs hs) (hg_nonneg s hs)
  have hbdd : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ Icc (0 : ℝ) 1), mixedBvpGreenOp β g r) := by
    refine ⟨D, ?_⟩
    rintro y ⟨r, rfl⟩
    dsimp only
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · rw [ciSup_pos hr]; exact mixedBvpGreenOp_le_integral_diag hβ hβ_nonneg hg hg_nonneg hr
    · rw [ciSup_neg hr, Real.sSup_empty]; exact hD_nonneg
  have hsup_le : (⨆ r ∈ Icc (0 : ℝ) 1, |mixedBvpGreenOp β g r|) ≤
      ⨆ r ∈ Icc (0 : ℝ) 1, mixedBvpGreenOp β g r := by
    refine ciSup_mono hbdd fun r ↦ ?_
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · rw [ciSup_pos hr, ciSup_pos hr,
        abs_of_nonneg (mixedBvpGreenOp_nonneg hβ hβ_nonneg hg_nonneg hr)]
    · rw [ciSup_neg hr, ciSup_neg hr]
  calc mixedBvpDelta β * mixedBvpGreen β t t * (⨆ r ∈ Icc (0 : ℝ) 1, |mixedBvpGreenOp β g r|)
      ≤ mixedBvpDelta β * mixedBvpGreen β t t * (⨆ r ∈ Icc (0 : ℝ) 1, mixedBvpGreenOp β g r) :=
        mul_le_mul_of_nonneg_left hsup_le hconst_nonneg
    _ ≤ mixedBvpGreenOp β g t := by
        rcases eq_or_lt_of_le hconst_nonneg with hc0 | hc_pos
        · rw [← hc0, zero_mul]; exact mixedBvpGreenOp_nonneg hβ hβ_nonneg hg_nonneg ht
        · rw [← le_div_iff₀' hc_pos]
          refine ciSup_le fun r ↦ ?_
          by_cases hr : r ∈ Icc (0 : ℝ) 1
          · rw [ciSup_pos hr, le_div_iff₀' hc_pos]
            exact mixedBvpDelta_mul_diag_mul_mixedBvpGreenOp_le hβ hβ_nonneg hg hg_nonneg ht hr
          · rw [ciSup_neg hr, Real.sSup_empty]
            exact div_nonneg (mixedBvpGreenOp_nonneg hβ hβ_nonneg hg_nonneg ht) hc_pos.le

end GreenOperator

/-! ### Principal Mixed Sturm–Liouville Eigenpair $(\lambda_1(b), \phi_1(b))$ -/

section PrincipalEigenpair

/-- Principal eigenvalue $\lambda_1(b)$ of the weighted mixed Neumann–Dirichlet Sturm–Liouville
problem $-u'' = \lambda b(t) u$ on $(0, 1)$, $u'(0) = 0$, $u(1) = 0$, defined as the infimum of
positive spectral parameters $\lambda > 0$ at which the shooting solution $\eta_{-\lambda b}(1)$
turns nonpositive. -/
noncomputable def mixedBvpFirstEig (b : ℝ → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0}

/-- Definitional unfolding of `ODE.mixedBvpFirstEig`. -/
theorem mixedBvpFirstEig_def (b : ℝ → ℝ) :
    mixedBvpFirstEig b =
      sInf {lam : ℝ | 0 < lam ∧ mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0} := by rfl

/-- Principal eigenfunction $\phi_1(b) := \eta_{-\lambda_1(b) b}$ of the weighted mixed
Neumann–Dirichlet Sturm–Liouville problem on $[0, 1]$, normalized by $\phi_1(b)(0) = 1$. -/
noncomputable def mixedBvpFirstEigFun (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  mixedBvpEta (fun s ↦ -mixedBvpFirstEig b * b s) t

/-- Function-level unfolding of `ODE.mixedBvpFirstEigFun`. -/
theorem mixedBvpFirstEigFun_def (b : ℝ → ℝ) :
    mixedBvpFirstEigFun b =
      fun t ↦ mixedBvpEta (fun s ↦ -mixedBvpFirstEig b * b s) t := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpFirstEigFun`. -/
@[grind =]
theorem mixedBvpFirstEigFun_apply (b : ℝ → ℝ) (t : ℝ) :
    mixedBvpFirstEigFun b t = mixedBvpEta (fun s ↦ -mixedBvpFirstEig b * b s) t := by rfl

private theorem continuous_shooting_prod {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1)) :
    Continuous (fun x : ℝ × ℝ ↦ mixedBvpEta (fun s ↦ -x.1 * b s) x.2) := by
  have hpot : ContinuousOn (fun x : ℝ × ℝ ↦ -x.1 * b x.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_fst.neg.mul (hb.comp continuousOn_snd fun _ h ↦ h.2)
  have hext : ContinuousOn
      (fun x : ℝ × ℝ ↦ TauCeti.extendIcc 0 1 zero_le_one (fun s ↦ -x.1 * b s) x.2)
      (univ ×ˢ univ) :=
    TauCeti.continuousOn_extendIcc_prod (M := fun p s ↦ -p * b s) zero_le_one hpot
  let M : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun lam s ↦ mixedBvpGenMat (TauCeti.extendIcc 0 1 zero_le_one (fun r ↦ -lam * b r)) s
  have hmat : ContinuousOn (fun x : ℝ × ℝ ↦ M x.1 x.2) (univ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Set.domRestrict_apply, M, mixedBvpGenMat_apply]
    · exact continuous_const
    · exact continuous_const
    · exact continuousOn_iff_continuous_domRestrict.1 hext
    · exact continuous_const
  have hfund := TauCeti.continuousOn_parametric_dysonSeriesLeft (M := M) hmat
  rw [univ_prod_univ, continuousOn_univ] at hfund
  have heq : (fun x : ℝ × ℝ ↦ mixedBvpEta (fun s ↦ -x.1 * b s) x.2) =
      fun x : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (M x.1) x.2 0 0 := by
    ext x
    rw [mixedBvpEta_apply, mixedBvpFund_apply]
  rw [heq]
  exact (continuous_apply 0).comp ((continuous_apply 0).comp hfund)

private theorem continuous_shooting_one {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1)) :
    Continuous (fun lam : ℝ ↦ mixedBvpEta (fun s ↦ -lam * b s) 1) :=
  (continuous_shooting_prod hb).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)))

private theorem shooting_isSturmLiouvilleSolOn {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (lam : ℝ) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ lam * b s)
      (mixedBvpEta (fun s ↦ -lam * b s)) (deriv (mixedBvpEta (fun s ↦ -lam * b s)))
      (Icc (0 : ℝ) 1) := by
  have hβ_cont : ContinuousOn (fun s ↦ -lam * b s) (Icc (0 : ℝ) 1) := continuousOn_const.mul hb
  refine isSturmLiouvilleSolOn_iff.2 fun s hs ↦ ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one, deriv_mixedBvpEta_eq hβ_cont s]
    exact (hasDerivAt_mixedBvpEta hβ_cont s).hasDerivWithinAt (s := Icc 0 1)
  · refine ((hasDerivAt_deriv_mixedBvpEta hβ_cont hs).hasDerivWithinAt
      (s := Icc 0 1)).congr_deriv ?_
    ring

private theorem shooting_ne_zero_of_nonneg {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    {lam : ℝ} (hall : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ mixedBvpEta (fun r ↦ -lam * b r) s)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mixedBvpEta (fun r ↦ -lam * b r) t ≠ 0 := by
  intro hzero
  have hβ_cont : ContinuousOn (fun r ↦ -lam * b r) (Icc (0 : ℝ) 1) := continuousOn_const.mul hb
  have hmin : IsLocalMin (mixedBvpEta (fun r ↦ -lam * b r)) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hzero]; exact hall s hs
  have hd0 : deriv (mixedBvpEta (fun r ↦ -lam * b r)) t = 0 :=
    hmin.hasDerivAt_eq_zero ((hasDerivAt_mixedBvpEta hβ_cont t).differentiableAt.hasDerivAt)
  have hz0 := (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (continuousOn_const.mul hb) (shooting_isSturmLiouvilleSolOn hb lam)
    (Ioo_subset_Icc_self ht) hzero hd0 0 (left_mem_Icc.2 zero_le_one)).1
  rw [mixedBvpEta_zero] at hz0; exact one_ne_zero hz0

private theorem exists_shooting_zero_in_Ioo {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ t ∈ Ioo (0 : ℝ) 1, mixedBvpEta (fun s ↦ -lam * b s) t = 0 := by
  obtain ⟨t₀, ht₀, hb_ne⟩ := hb_nontriv
  have hb_pos : 0 < b t₀ := lt_of_le_of_ne (hb_nonneg t₀ ht₀) hb_ne.symm
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.continuousWithinAt_iff.1 (hb t₀ ht₀) (b t₀ / 2) (half_pos hb_pos)
  set c : ℝ := max 0 (t₀ - δ / 2)
  set d : ℝ := min 1 (t₀ + δ / 2)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hd1 : d ≤ 1 := min_le_left _ _
  have hcd : c < d :=
    max_lt (lt_min zero_lt_one (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hb_min_le : ∀ t ∈ Icc c d, b t₀ / 2 ≤ b t := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans ht.1, ht.2.trans hd1⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right (0 : ℝ) (t₀ - δ / 2)).trans ht.1,
        ht.2.trans (min_le_right (1 : ℝ) (t₀ + δ / 2))]
    have hbdist := hδ_sub ht01 hdist
    rw [Real.dist_eq, abs_lt] at hbdist; linarith
  set omega : ℝ := Real.pi / (d - c)
  have homega_pos : 0 < omega := div_pos Real.pi_pos (sub_pos.2 hcd)
  let u : ℝ → ℝ := fun t ↦ Real.sin (omega * (t - c))
  let u₁ : ℝ → ℝ := fun t ↦ omega * Real.cos (omega * (t - c))
  have hu_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ omega ^ 2) u u₁ (Icc c d) := by
    refine isSturmLiouvilleSolOn_iff.2 fun t _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ omega * (s - c)) omega t := by
      simpa using ((hasDerivAt_id' t).sub_const c).const_mul omega
    refine ⟨zero_lt_one, ?_, ?_⟩
    · refine (((Real.hasDerivAt_sin (omega * (t - c))).scomp t hlin).hasDerivWithinAt
        (s := Icc c d)).congr_deriv ?_
      dsimp only [u₁]; simp [div_one, mul_comm]
    · refine (((Real.hasDerivAt_cos (omega * (t - c))).scomp t hlin).const_mul
        omega).hasDerivWithinAt (s := Icc c d) |>.congr_deriv ?_
      dsimp only [u]; ring
  have huc : u c = 0 := by simp [u]
  have hud : u d = 0 := by
    simp only [u, omega]; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hcd.ne')]; exact Real.sin_pi
  have hmid_mem : (c + d) / 2 ∈ Icc c d := ⟨by linarith, by linarith⟩
  have humid : u ((c + d) / 2) ≠ 0 := by
    have harg : omega * ((c + d) / 2 - c) = Real.pi / 2 := by
      calc omega * ((c + d) / 2 - c) = (Real.pi / (d - c)) * ((d - c) / 2) := by
            dsimp only [omega]; ring
        _ = Real.pi / 2 := by
            rw [div_mul_div_comm, mul_comm Real.pi, mul_div_mul_left _ _ (sub_ne_zero.2 hcd.ne')]
    simp only [u, harg, Real.sin_pi_div_two]; exact one_ne_zero
  set lam : ℝ := (omega ^ 2 + 1) / (b t₀ / 2)
  have hlam_pos : 0 < lam := div_pos (by positivity) (half_pos hb_pos)
  have hq_lt : ∀ t ∈ Icc c d, omega ^ 2 < lam * b t := by
    intro t ht
    calc omega ^ 2 < omega ^ 2 + 1 := lt_add_one _
      _ = lam * (b t₀ / 2) := by dsimp only [lam]; field_simp [(half_pos hb_pos).ne']
      _ ≤ lam * b t := mul_le_mul_of_nonneg_left (hb_min_le t ht) hlam_pos.le
  have hsub_icc : Icc c d ⊆ Icc (0 : ℝ) 1 := fun _ h ↦ ⟨hc0.trans h.1, h.2.trans hd1⟩
  obtain ⟨t₁, ht₁, hφt₁⟩ := exists_mem_Ioo_eq_zero_of_lt_q hcd continuousOn_const continuousOn_const
    continuousOn_const ((hb.mono hsub_icc).const_mul lam) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hq_lt t ht).le) hu_sol ((shooting_isSturmLiouvilleSolOn hb lam).mono hsub_icc)
    huc hud ⟨(c + d) / 2, hmid_mem, hq_lt _ hmid_mem, humid⟩
  exact ⟨lam, hlam_pos, t₁, ⟨hc0.trans_lt ht₁.1, ht₁.2.trans_le hd1⟩, hφt₁⟩

private theorem exists_shooting_one_nonpos_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hφt₁ : mixedBvpEta (fun s ↦ -lam₀ * b s) t₁ ≤ 0) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧ lam₁ ≤ lam₀ ∧ mixedBvpEta (fun s ↦ -lam₁ * b s) 1 ≤ 0 := by
  let A : Set ℝ :=
    {lam ∈ Icc (0 : ℝ) lam₀ | ∃ t ∈ Icc (0 : ℝ) 1, mixedBvpEta (fun s ↦ -lam * b s) t ≤ 0}
  have hlam₀_mem : lam₀ ∈ A := ⟨right_mem_Icc.2 hlam₀_pos.le, t₁, ht₁, hφt₁⟩
  have hA_ne : A.Nonempty := ⟨lam₀, hlam₀_mem⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1.1⟩
  set lam₁ : ℝ := sInf A
  have hlam₁_le_lam₀ : lam₁ ≤ lam₀ := csInf_le hA_bdd hlam₀_mem
  have hseq : ∀ n : ℕ, ∃ lam ∈ A, lam₁ ≤ lam ∧ lam < lam₁ + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨lam, hlamA, hlt⟩ := Real.lt_sInf_add_pos hA_ne (one_div_pos.2 (Nat.cast_add_one_pos n))
    exact ⟨lam, hlamA, csInf_le hA_bdd hlamA, hlt⟩
  choose u huA hu_ge hu_lt using hseq
  choose tseq htseq_mem htseq_le using fun n ↦ (huA n).2
  have hlim_rhs : Tendsto (fun n : ℕ ↦ lam₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 lam₁) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_tendsto : Tendsto u atTop (𝓝 lam₁) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hu_ge
      (fun n ↦ (hu_lt n).le)
  obtain ⟨t_star, ht_star_mem, ψ, hψ_mono, ht_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq htseq_mem
  have hlim_le : mixedBvpEta (fun s ↦ -lam₁ * b s) t_star ≤ 0 :=
    le_of_tendsto ((continuous_shooting_prod hb).continuousAt.tendsto.comp
      ((hu_tendsto.comp hψ_mono.tendsto_atTop).prodMk_nhds ht_tendsto))
      (Eventually.of_forall fun n ↦ htseq_le (ψ n))
  have hnonneg_all : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ mixedBvpEta (fun s ↦ -lam₁ * b s) t := by
    intro t ht
    by_contra! hneg
    have hzero_ge : 1 ≤ mixedBvpEta (fun s ↦ -(0 : ℝ) * b s) t :=
      one_le_mixedBvpEta (continuousOn_const.mul hb) (fun _ _ ↦ by simp) ht
    have hlam₁_ge0 : 0 ≤ lam₁ := le_csInf hA_ne fun _ h ↦ h.1.1
    let f : ℝ → ℝ := fun lam ↦ mixedBvpEta (fun s ↦ -lam * b s) t
    have hf_cont : Continuous f := (continuous_shooting_prod hb).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlam₁_ge0 hf_cont.continuousOn
      (⟨hneg.le, hzero_ge.trans' zero_le_one⟩ : (0 : ℝ) ∈ Icc _ _)
    dsimp only [f] at hlam_eq
    have hlam_ne : lam ≠ lam₁ := fun heq ↦ by rw [heq] at hlam_eq; linarith
    have hlam_lt : lam < lam₁ := lt_of_le_of_ne hlam_mem.2 hlam_ne
    have hlamA : lam ∈ A := ⟨⟨hlam_mem.1, hlam_mem.2.trans hlam₁_le_lam₀⟩, t, ht, hlam_eq.le⟩
    exact hlam_lt.not_ge (csInf_le hA_bdd hlamA)
  have hzero_star : mixedBvpEta (fun s ↦ -lam₁ * b s) t_star = 0 :=
    le_antisymm hlim_le (hnonneg_all t_star ht_star_mem)
  have hlam₁_pos : 0 < lam₁ := by
    by_contra! hlam₁_nonpos
    have hge1 : 1 ≤ mixedBvpEta (fun s ↦ -lam₁ * b s) t_star :=
      one_le_mixedBvpEta (continuousOn_const.mul hb)
        (fun s hs ↦ mul_nonneg (neg_nonneg.2 hlam₁_nonpos) (hb_nonneg s hs)) ht_star_mem
    linarith
  have ht_star_ne0 : t_star ≠ 0 := fun h0 ↦ by
    rw [h0, mixedBvpEta_zero] at hzero_star; exact one_ne_zero hzero_star
  have ht_star_eq1 : t_star = 1 := by
    rcases eq_or_lt_of_le ht_star_mem.2 with h1 | hlt1
    · exact h1
    · exact (shooting_ne_zero_of_nonneg hb hnonneg_all
        ⟨lt_of_le_of_ne ht_star_mem.1 ht_star_ne0.symm, hlt1⟩ hzero_star).elim
  rw [ht_star_eq1] at hzero_star
  exact ⟨lam₁, hlam₁_pos, hlam₁_le_lam₀, hzero_star.le⟩

private theorem shooting_set_closed {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) :
    IsClosed {lam : ℝ | 0 < lam ∧ mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0} := by
  have hclosed0 : IsClosed {lam : ℝ | mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0} :=
    isClosed_le (continuous_shooting_one hb) continuous_const
  have hsub : {lam : ℝ | 0 < lam ∧ mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0} =
      {lam : ℝ | mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0} := by
    ext lam
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    change mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0 at h
    by_contra! hle
    have hge1 : 1 ≤ mixedBvpEta (fun t ↦ -lam * b t) 1 :=
      one_le_mixedBvpEta (continuousOn_const.mul hb)
        (fun t ht ↦ mul_nonneg (neg_nonneg.2 hle) (hb_nonneg t ht)) (right_mem_Icc.2 zero_le_one)
    linarith
  rw [hsub]; exact hclosed0

/-- Strict positivity $\lambda_1(b) > 0$ of the principal mixed Sturm–Liouville eigenvalue. -/
theorem mixedBvpFirstEig_pos {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0) :
    0 < mixedBvpFirstEig b := by
  obtain ⟨lam₀, hlam₀_pos, t₁, ht₁, hφt₁⟩ := exists_shooting_zero_in_Ioo hb hb_nonneg hb_nontriv
  obtain ⟨lam₁, hlam₁_pos, _, hlam₁_le⟩ :=
    exists_shooting_one_nonpos_le hb hb_nonneg hlam₀_pos (Ioo_subset_Icc_self ht₁) hφt₁.le
  exact ((shooting_set_closed hb hb_nonneg).csInf_mem
    ⟨lam₁, hlam₁_pos, hlam₁_le⟩ ⟨0, fun _ h ↦ h.1.le⟩).1

/-- Spectral specification of the principal eigenpair $(\lambda_1(b), \phi_1(b))$:
$\phi_1(b) \in C^2([0, 1])$, $-\phi_1(b)''(t) = \lambda_1(b) b(t) \phi_1(b)(t)$ for all
$t \in [0, 1]$, $\phi_1(b)(0) = 1$, $\phi_1(b)'(0) = 0$, and $\phi_1(b)(1) = 0$. -/
theorem mixedBvpFirstEigFun_spec {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0) :
    ContDiffOn ℝ 2 (mixedBvpFirstEigFun b) (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        -deriv (deriv (mixedBvpFirstEigFun b)) t =
          mixedBvpFirstEig b * b t * mixedBvpFirstEigFun b t) ∧
      mixedBvpFirstEigFun b 0 = 1 ∧
      deriv (mixedBvpFirstEigFun b) 0 = 0 ∧
      mixedBvpFirstEigFun b 1 = 0 := by
  have hβ_cont : ContinuousOn (fun s ↦ -mixedBvpFirstEig b * b s) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hb
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ mixedBvpEta (fun t ↦ -lam * b t) 1 ≤ 0}
  obtain ⟨lam₀, hlam₀_pos, t₁, ht₁, hφt₁⟩ := exists_shooting_zero_in_Ioo hb hb_nonneg hb_nontriv
  obtain ⟨lam₁, hlam₁_pos, _, hlam₁_le⟩ :=
    exists_shooting_one_nonpos_le hb hb_nonneg hlam₀_pos (Ioo_subset_Icc_self ht₁) hφt₁.le
  have hS_ne : S.Nonempty := ⟨lam₁, hlam₁_pos, hlam₁_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hmem : mixedBvpFirstEig b ∈ S := (shooting_set_closed hb hb_nonneg).csInf_mem hS_ne hS_bdd
  have hval1 : mixedBvpFirstEigFun b 1 = 0 := by
    by_contra! hne
    have hlt : mixedBvpFirstEigFun b 1 < 0 := lt_of_le_of_ne hmem.2 hne
    have hzero_ge : 1 ≤ mixedBvpEta (fun s ↦ -(0 : ℝ) * b s) 1 :=
      one_le_mixedBvpEta (continuousOn_const.mul hb) (fun _ _ ↦ by simp)
        (right_mem_Icc.2 zero_le_one)
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hmem.1.le
      (continuous_shooting_one hb).continuousOn
      (⟨hlt.le, hzero_ge.trans' zero_le_one⟩ : (0 : ℝ) ∈ Icc _ _)
    dsimp only at hlam_eq
    have hlam_pos : 0 < lam := by
      by_contra! hle
      have hge1 : 1 ≤ mixedBvpEta (fun s ↦ -lam * b s) 1 :=
        one_le_mixedBvpEta (continuousOn_const.mul hb)
          (fun s hs ↦ mul_nonneg (neg_nonneg.2 hle) (hb_nonneg s hs)) (right_mem_Icc.2 zero_le_one)
      linarith
    have hlam_ne : lam ≠ mixedBvpFirstEig b := fun heq ↦ by
      rw [heq, ← mixedBvpFirstEigFun_apply] at hlam_eq; linarith
    have hlam_lt : lam < mixedBvpFirstEig b := lt_of_le_of_ne hlam_mem.2 hlam_ne
    exact hlam_lt.not_ge (csInf_le hS_bdd ⟨hlam_pos, hlam_eq.le⟩)
  refine ⟨(contDiff_mixedBvpEta hβ_cont).contDiffOn, ?_, mixedBvpEta_zero _,
    deriv_mixedBvpEta_zero hβ_cont, hval1⟩
  intro t ht
  rw [mixedBvpFirstEigFun_def, (hasDerivAt_deriv_mixedBvpEta hβ_cont ht).deriv]; ring

/-- Strict positivity $\phi_1(b)(t) > 0$ on $[0, 1)$ for the principal eigenfunction. -/
theorem mixedBvpFirstEigFun_pos_on_Ico {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < mixedBvpFirstEigFun b t := by
  have hspec := mixedBvpFirstEigFun_spec hb hb_nonneg hb_nontriv
  have hlam₁_pos := mixedBvpFirstEig_pos hb hb_nonneg hb_nontriv
  have hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ mixedBvpFirstEigFun b s := by
    intro s hs
    by_contra! hneg
    have hzero_ge : 1 ≤ mixedBvpEta (fun r ↦ -(0 : ℝ) * b r) s :=
      one_le_mixedBvpEta (continuousOn_const.mul hb) (fun _ _ ↦ by simp) hs
    let f : ℝ → ℝ := fun lam ↦ mixedBvpEta (fun r ↦ -lam * b r) s
    have hf_cont : Continuous f := (continuous_shooting_prod hb).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ s))
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlam₁_pos.le hf_cont.continuousOn
      (⟨hneg.le, hzero_ge.trans' zero_le_one⟩ : (0 : ℝ) ∈ Icc _ _)
    dsimp only [f] at hlam_eq
    have hlam_ne : lam ≠ mixedBvpFirstEig b := fun heq ↦ by
      rw [heq, ← mixedBvpFirstEigFun_apply] at hlam_eq; linarith
    have hlam_lt : lam < mixedBvpFirstEig b := lt_of_le_of_ne hlam_mem.2 hlam_ne
    have hlam_pos : 0 < lam := by
      by_contra! hle
      have hge1 : 1 ≤ mixedBvpEta (fun r ↦ -lam * b r) s :=
        one_le_mixedBvpEta (continuousOn_const.mul hb)
          (fun r hr ↦ mul_nonneg (neg_nonneg.2 hle) (hb_nonneg r hr)) hs
      linarith
    obtain ⟨mu₁, hmu₁_pos, hmu₁_le, hmu₁_one⟩ :=
      exists_shooting_one_nonpos_le hb hb_nonneg hlam_pos hs hlam_eq.le
    have hfirst_le : mixedBvpFirstEig b ≤ mu₁ :=
      csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hmu₁_pos, hmu₁_one⟩
    linarith
  by_contra! hle
  have hzero : mixedBvpFirstEigFun b t = 0 := le_antisymm hle (hnonneg t (Ico_subset_Icc_self ht))
  have ht_ne0 : t ≠ 0 := fun h0 ↦ by rw [h0, hspec.2.2.1] at hzero; exact one_ne_zero hzero
  exact (shooting_ne_zero_of_nonneg hb hnonneg ⟨lt_of_le_of_ne ht.1 ht_ne0.symm, ht.2⟩ hzero).elim

/-- Nonpositivity $\phi_1(b)'(t) \le 0$ on $[0, 1]$ for the principal eigenfunction. -/
theorem deriv_mixedBvpFirstEigFun_nonpos {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (mixedBvpFirstEigFun b) t ≤ 0 := by
  have hβ_cont : ContinuousOn (fun s ↦ -mixedBvpFirstEig b * b s) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hb
  have hspec := mixedBvpFirstEigFun_spec hb hb_nonneg hb_nontriv
  have hlam₁_pos := mixedBvpFirstEig_pos hb hb_nonneg hb_nontriv
  have hnonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ mixedBvpFirstEigFun b s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [hspec.2.2.2.2]
    · exact (mixedBvpFirstEigFun_pos_on_Ico hb hb_nonneg hb_nontriv ⟨hs.1, hlt⟩).le
  have hderiv_anti : AntitoneOn (deriv (mixedBvpFirstEigFun b)) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ_cont s).continuousAt.continuousWithinAt)
      (fun s _ ↦
        (hasDerivAt_deriv_mixedBvpEta_extend hβ_cont s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
        have hode := hspec.2.1 s hs'
        have hprod : 0 ≤ mixedBvpFirstEig b * b s * mixedBvpFirstEigFun b s :=
          mul_nonneg (mul_nonneg hlam₁_pos.le (hb_nonneg s hs')) (hnonneg s hs')
        linarith
  linarith [hspec.2.2.2.1, hderiv_anti (left_mem_Icc.2 zero_le_one) ht ht.1]

/-- Upper bound $\phi_1(b)(t) \le 1$ on $[0, 1]$ for the principal eigenfunction. -/
theorem mixedBvpFirstEigFun_le_one {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mixedBvpFirstEigFun b t ≤ 1 := by
  have hβ_cont : ContinuousOn (fun s ↦ -mixedBvpFirstEig b * b s) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hb
  have hspec := mixedBvpFirstEigFun_spec hb hb_nonneg hb_nontriv
  have hanti : AntitoneOn (mixedBvpFirstEigFun b) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (continuous_mixedBvpEta hβ_cont).continuousOn
      (fun s _ ↦ (hasDerivAt_mixedBvpEta hβ_cont s).differentiableAt.differentiableWithinAt)
      fun _ hs ↦ deriv_mixedBvpFirstEigFun_nonpos hb hb_nonneg hb_nontriv (interior_subset hs)
  linarith [hspec.2.2.1, hanti (left_mem_Icc.2 zero_le_one) ht ht.1]

/-- Uniqueness of the principal eigenvalue: any eigenvalue $\mu \in \mathbb{R}$ possessing a
strictly positive eigenfunction $\psi \in C^2([0, 1])$ on $(0, 1)$ solving $-\psi'' = \mu b \psi$ on
$(0, 1)$ with $\psi'_{[0,1]}(0) = 0$ and $\psi(1) = 0$ satisfies $\mu = \lambda_1(b)$. -/
theorem mixedBvpFirstEig_unique {b ψ : ℝ → ℝ} {μ : ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hb_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t) (hb_nontriv : ∃ t₀ ∈ Icc (0 : ℝ) 1, b t₀ ≠ 0)
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Icc (0 : ℝ) 1))
    (hψ_ode : ∀ t ∈ Ioo (0 : ℝ) 1, -deriv (deriv ψ) t = μ * b t * ψ t)
    (hψ_bc0 : derivWithin ψ (Icc (0 : ℝ) 1) 0 = 0) (hψ_bc1 : ψ 1 = 0)
    (hψ_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t) :
    μ = mixedBvpFirstEig b := by
  have hspec := mixedBvpFirstEigFun_spec hb hb_nonneg hb_nontriv
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hβ_cont : ContinuousOn (fun s ↦ -mixedBvpFirstEig b * b s) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul hb
  have hφ_bc0 : derivWithin (mixedBvpFirstEigFun b) (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [mixedBvpFirstEigFun_def,
      ((hasDerivAt_mixedBvpEta hβ_cont 0).hasDerivWithinAt (s := Icc 0 1)).derivWithin
        (hud 0 (left_mem_Icc.2 zero_le_one)),
      ← deriv_mixedBvpEta_eq hβ_cont 0]
    exact deriv_mixedBvpEta_zero hβ_cont
  have hibp := integral_mixedBvpOp_mul_eq (β := fun _ ↦ 0) continuousOn_const hspec.1 hψ_c2
    hφ_bc0 hspec.2.2.2.2 hψ_bc0 hψ_bc1
  have hae_ioo : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
    exact hne1.mono fun t ht1 htoc ↦ ⟨htoc.1, lt_of_le_of_ne htoc.2 ht1⟩
  have hlhs_congr :
      ∫ t in (0 : ℝ)..1,
          (-derivWithin (derivWithin (mixedBvpFirstEigFun b) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t +
            0 * mixedBvpFirstEigFun b t) * ψ t =
        mixedBvpFirstEig b * ∫ t in (0 : ℝ)..1, b t * mixedBvpFirstEigFun b t * ψ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    exact hae_ioo.mono fun t htoc hmem ↦ by
      have ht := htoc hmem
      rw [secondDerivWithin_Icc_eq_deriv_on_Ioo hspec.1 ht, hspec.2.1 t (Ioo_subset_Icc_self ht)]
      ring
  have hrhs_congr :
      ∫ t in (0 : ℝ)..1,
          (-derivWithin (derivWithin ψ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t + 0 * ψ t) *
            mixedBvpFirstEigFun b t =
        μ * ∫ t in (0 : ℝ)..1, b t * mixedBvpFirstEigFun b t * ψ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    exact hae_ioo.mono fun t htoc hmem ↦ by
      have ht := htoc hmem
      rw [secondDerivWithin_Icc_eq_deriv_on_Ioo hψ_c2 ht, hψ_ode t ht]; ring
  rw [hlhs_congr, hrhs_congr] at hibp
  have hψ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t := fun t ht ↦ by
    have hcl : EqOn (fun s ↦ max (-ψ s) 0) (fun _ ↦ 0) (Icc (0 : ℝ) 1) :=
      EqOn.of_subset_closure (fun s hs ↦ max_eq_right (neg_nonpos.2 (hψ_pos s hs).le))
        (continuous_max.comp_continuousOn (hψ_c2.continuousOn.neg.prodMk continuousOn_const))
        continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
    exact neg_nonpos.1 (le_trans (le_max_left _ _) (hcl ht).le)
  have hφ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ mixedBvpFirstEigFun b t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hspec.2.2.2.2]
    · exact (mixedBvpFirstEigFun_pos_on_Ico hb hb_nonneg hb_nontriv ⟨ht.1, hlt⟩).le
  have hint_cont : ContinuousOn (fun t ↦ b t * mixedBvpFirstEigFun b t * ψ t) (Icc (0 : ℝ) 1) :=
    (hb.mul hspec.1.continuousOn).mul hψ_c2.continuousOn
  have hint_ne : ∫ t in (0 : ℝ)..1, b t * mixedBvpFirstEigFun b t * ψ t ≠ 0 := by
    intro hint0
    have hzero_ioo := eqOn_Ioo_zero_of_integral_eq_zero hint_cont
      (fun t ht ↦ mul_nonneg (mul_nonneg (hb_nonneg t ht) (hφ_nonneg t ht)) (hψ_nonneg t ht)) hint0
    have ⟨t₀, ht₀, hb_ne⟩ := hb_nontriv
    have hb_pos : 0 < b t₀ := lt_of_le_of_ne (hb_nonneg t₀ ht₀) hb_ne.symm
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.continuousWithinAt_iff.1 (hb t₀ ht₀) (b t₀ / 2) (half_pos hb_pos)
    set eps : ℝ := min (1 / 4) (δ / 2)
    have heps_pos : 0 < eps := lt_min (by norm_num) (half_pos hδ_pos)
    have heps_le : eps ≤ 1 / 4 := min_le_left _ _
    have heps_lt_δ : eps < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    set t₁ : ℝ := if t₀ < 1 / 2 then t₀ + eps else t₀ - eps
    have ht₁_ioo : t₁ ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [t₁]; split_ifs with hlt <;> constructor <;> linarith [ht₀.1, ht₀.2]
    have ht₁_dist : dist t₁ t₀ < δ := by
      dsimp only [t₁]; split_ifs <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
    have hbt₁ : 0 < b t₁ := by
      have hd := hδ_sub (Ioo_subset_Icc_self ht₁_ioo) ht₁_dist
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hft₁_pos : 0 < b t₁ * mixedBvpFirstEigFun b t₁ * ψ t₁ :=
      mul_pos (mul_pos hbt₁ (mixedBvpFirstEigFun_pos_on_Ico hb hb_nonneg hb_nontriv
        ⟨ht₁_ioo.1.le, ht₁_ioo.2⟩)) (hψ_pos t₁ ht₁_ioo)
    exact hft₁_pos.ne' (hzero_ioo ht₁_ioo)
  exact mul_right_cancel₀ hint_ne hibp.symm

end PrincipalEigenpair

/-! ### Explicit Closed-Form Spectral Witnesses -/

section ClosedFormWitnesses

private theorem hasDerivAt_cos_pi_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s / 2))
      (-(Real.pi / 2) * Real.sin (Real.pi * t / 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const 2
  refine ((Real.hasDerivAt_cos (Real.pi * t / 2)).scomp t hlin).congr_deriv ?_; ring

private theorem hasDerivAt_deriv_cos_pi_div_two (t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ Real.cos (Real.pi * s / 2))
      (-(Real.pi ^ 2 / 4) * Real.cos (Real.pi * t / 2)) t := by
  rw [show deriv (fun s : ℝ ↦ Real.cos (Real.pi * s / 2)) =
      fun s ↦ -(Real.pi / 2) * Real.sin (Real.pi * s / 2) from
    funext fun s ↦ (hasDerivAt_cos_pi_div_two s).deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const 2
  refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).scomp t hlin).const_mul
    (-(Real.pi / 2))).congr_deriv ?_; ring

/-- Closed-form principal eigenvalue $\lambda_1(c) = \pi^2 / (4 c)$ for constant positive weight
$b \equiv c > 0$. -/
theorem mixedBvpFirstEig_const {c : ℝ} (hc : 0 < c) :
    mixedBvpFirstEig (fun _ ↦ c) = Real.pi ^ 2 / (4 * c) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.cos (Real.pi * t / 2)
  have hψ_c2 : ContDiffOn ℝ 2 ψ (Icc (0 : ℝ) 1) :=
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)).contDiffOn
  have hψ_ode : ∀ t ∈ Ioo (0 : ℝ) 1, -deriv (deriv ψ) t = Real.pi ^ 2 / (4 * c) * c * ψ t := by
    intro t _
    rw [(hasDerivAt_deriv_cos_pi_div_two t).deriv]
    dsimp only [ψ]; field_simp [hc.ne']
  have hψ_bc0 : derivWithin ψ (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [((hasDerivAt_cos_pi_div_two 0).hasDerivWithinAt (s := Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]; simp
  have hψ_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t := by
    intro t ht
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi * t / 2 := div_pos (mul_pos Real.pi_pos ht.1) zero_lt_two
      linarith [Real.pi_pos]
    · have : Real.pi * t / 2 < Real.pi * 1 / 2 := by gcongr; exact ht.2
      simpa using this
  exact (mixedBvpFirstEig_unique continuousOn_const (fun _ _ ↦ hc.le)
    ⟨0, left_mem_Icc.2 zero_le_one, hc.ne'⟩ hψ_c2 hψ_ode hψ_bc0 (by simp [ψ]) hψ_pos).symm

/-- Closed-form principal eigenfunction $\phi_1(c)(t) = \cos(\pi t / 2)$ for constant positive
weight $b \equiv c > 0$. -/
theorem mixedBvpFirstEigFun_const {c : ℝ} (hc : 0 < c) (t : ℝ) :
    mixedBvpFirstEigFun (fun _ ↦ c) t = Real.cos (Real.pi * t / 2) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.cos (Real.pi * s / 2)
  set a : ℝ := min 0 t
  set b' : ℝ := max 0 t
  have ha0 : 0 ∈ Icc a b' := ⟨min_le_left 0 t, le_max_left 0 t⟩
  have htb' : t ∈ Icc a b' := ⟨min_le_right 0 t, le_max_right 0 t⟩
  have hβ_eq : (fun _ : ℝ ↦ -mixedBvpFirstEig (fun _ ↦ c) * c) = fun _ ↦ -(Real.pi ^ 2 / 4) := by
    ext _; rw [mixedBvpFirstEig_const hc]; field_simp [hc.ne']
  have hφ_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ Real.pi ^ 2 / 4)
      (mixedBvpFirstEigFun (fun _ ↦ c)) (deriv (mixedBvpFirstEigFun (fun _ ↦ c)))
      (Icc a b') := by
    refine isSturmLiouvilleSolOn_iff.2 fun s _ ↦ ⟨zero_lt_one, ?_, ?_⟩
    · rw [mixedBvpFirstEigFun_def, hβ_eq, div_one, deriv_mixedBvpEta_eq continuousOn_const s]
      exact (hasDerivAt_mixedBvpEta continuousOn_const s).hasDerivWithinAt (s := Icc a b')
    · rw [mixedBvpFirstEigFun_def, hβ_eq]
      have hd := (hasDerivAt_deriv_mixedBvpEta_extend
        (β := fun _ : ℝ ↦ -(Real.pi ^ 2 / 4)) continuousOn_const s).hasDerivWithinAt
        (s := Icc a b')
      rw [TauCeti.extendIcc_apply] at hd
      refine hd.congr_deriv ?_; ring
  have hψ_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ Real.pi ^ 2 / 4)
      ψ (deriv ψ) (Icc a b') := by
    refine isSturmLiouvilleSolOn_iff.2 fun s _ ↦ ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_one, (hasDerivAt_cos_pi_div_two s).deriv]
      exact (hasDerivAt_cos_pi_div_two s).hasDerivWithinAt (s := Icc a b')
    · refine ((hasDerivAt_deriv_cos_pi_div_two s).hasDerivWithinAt (s := Icc a b')).congr_deriv ?_
      ring
  have hφ0 : mixedBvpFirstEigFun (fun _ ↦ c) 0 = ψ 0 := by
    rw [mixedBvpFirstEigFun_apply, mixedBvpEta_zero]; simp [ψ]
  have hφ'0 : deriv (mixedBvpFirstEigFun (fun _ ↦ c)) 0 = deriv ψ 0 := by
    rw [mixedBvpFirstEigFun_def, deriv_mixedBvpEta_zero continuousOn_const,
      (hasDerivAt_cos_pi_div_two 0).deriv]; simp
  exact (eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const continuousOn_const
    hφ_sol hψ_sol ha0 hφ0 hφ'0 t htb').1

end ClosedFormWitnesses

end ODE

end
