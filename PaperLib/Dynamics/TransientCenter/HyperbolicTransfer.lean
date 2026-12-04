module

public import PaperLib.Dynamics.Hyperbolic.Splitting
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.ODE.Linear

import PaperLib.Dynamics.Hyperbolic.HartmanGrobman
import PaperLib.Dynamics.TransientCenter.Structure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import TauCeti.Dynamics.Flow.Variational

/-!
# Hyperbolic Equilibrium Transfer of Transient Centers

This module establishes the hyperbolic equilibrium transfer theorem for continuous-time transient
centers (Theorem 5.8 of Liu et al.): if `0` is a hyperbolic equilibrium of a `C¹` vector field `f`
with linearization `A = Df(0)` and `v` is a `C¹` (in particular `C²`) observable satisfying
`A† (∇v(0)) ∉ (Eᵘ)⊥` on the unstable subspace `Eᵘ` of `A`, then `0` and every
`x* ∈ candidateSet φ f v` whose forward orbit converges to `0` are `v`-transient centers.

The proof (under standard Lean axioms) combines the continuous exponential dichotomy of a
hyperbolic real operator,
the local `C¹` unstable manifold graph, a smooth bump cutoff with the variational equation
`D(φ₁)(0) = exp A`, and global Hartman--Grobman linearization of a radial-retraction cutoff of
`φ₁`.

## Main declarations

- `Dynamics.mem_ker_dichotomy_iff_mem_unstableSubspace`,
  `Dynamics.mem_range_dichotomy_iff_mem_stableSubspace`: identification of the dichotomy splitting
  with `A.unstableSubspace` and `A.stableSubspace`.
- `Dynamics.hasDiscreteDichotomyWith_expEquiv`: discretization of a continuous exponential
  dichotomy at any step `τ > 0`.
- `Dynamics.isTransientCenter_zero_of_hyperbolic`,
  `Dynamics.isTransientCenter_of_tendsto_hyperbolic_zero`,
  `Dynamics.isTransientCenter_zero_and_of_tendsto_hyperbolic_zero`: Theorem 5.8 of Liu et al.
- `Dynamics.exists_nontrivial_hyperbolic_transfer`,
  `Dynamics.not_isTransientCenter_hyperbolic_of_ortho_unstable`: `[Nontrivial]` active and
  hypothesis-sharpness negative witnesses.
-/

@[expose] public section

open Filter Metric NormedSpace Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal

namespace Dynamics

section DichotomyCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under a continuous exponential dichotomy for `A` with commuting idempotent `P`, a vector lies
in `LinearMap.ker P` if and only if it belongs to `A.unstableSubspace`. -/
theorem mem_ker_dichotomy_iff_mem_unstableSubspace {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {w : E} :
    w ∈ LinearMap.ker (P : E →ₗ[ℝ] E) ↔ w ∈ A.unstableSubspace := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.mem_unstableSubspace]
  have hαR : (0 : ℝ) < α := hα
  constructor
  · intro hPw
    refine squeeze_zero_norm' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      simpa only [hPw, sub_zero] using hu t ht w) ?_
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((α : ℝ) * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hαR tendsto_id)
    simpa only [mul_zero, zero_mul] using (hexp.const_mul (K : ℝ)).mul_const ‖w‖
  · intro htend
    have hcomm : ∀ t : ℝ, exp (t • A) (P w) = P (exp (t • A) w) := fun t ↦ by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun ((hAP.smul_left t).exp_left).eq w
    have hPtend : Tendsto (fun t : ℝ ↦ exp (t • A) (P w)) atBot (𝓝 0) := by
      have hcomp := (P.continuous.tendsto 0).comp htend
      simp only [Function.comp_def, map_zero] at hcomp
      exact hcomp.congr fun t ↦ (hcomm t).symm
    have hbound : ∀ t : ℝ, 0 ≤ t →
        ‖P w‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖exp ((-t) • A) (P w)‖ := by
      intro t ht
      have hPP : P (exp ((-t) • A) (P w)) = exp ((-t) • A) (P w) := by
        rw [hcomm, ← mul_apply_eq_comp, hP.eq, ← hcomm]
      have hid : exp (t • A) (P (exp ((-t) • A) (P w))) = P w := by
        rw [hPP, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, exp_zero,
          one_apply_eq_self]
      simpa only [hid] using hs t ht (exp ((-t) • A) (P w))
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(α : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hαR) tendsto_id)
    have h2 : Tendsto (fun t : ℝ ↦ ‖exp ((-t) • A) (P w)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hPtend.comp tendsto_neg_atTop_atBot).norm
    exact norm_le_zero_iff.mp <| ge_of_tendsto
      (by simpa only [mul_zero] using (h1.const_mul (K : ℝ)).mul h2)
      (Filter.eventually_atTop.mpr ⟨0, hbound⟩)

/-- Under a continuous exponential dichotomy for `A` with commuting idempotent `P`, a vector lies
in `LinearMap.range P` if and only if it belongs to `A.stableSubspace`. -/
theorem mem_range_dichotomy_iff_mem_stableSubspace {A P : E →L[ℝ] E} {K α : ℝ≥0}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {w : E} :
    w ∈ LinearMap.range (P : E →ₗ[ℝ] E) ↔ w ∈ A.stableSubspace := by
  have hs' : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • (-A)) ((1 - P) v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := fun t ht v ↦ by
    simpa only [smul_neg, neg_smul, sub_apply, one_apply_eq_self, mul_neg, neg_mul] using
      hu (-t) (neg_nonpos.mpr ht) v
  have hu' : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • (-A)) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖ := by
    intro t ht v
    simpa only [smul_neg, neg_smul, sub_apply, one_apply_eq_self, sub_sub_cancel, mul_neg,
      neg_mul, neg_neg] using hs (-t) (neg_nonneg.mpr ht) v
  have hiff := mem_ker_dichotomy_iff_mem_unstableSubspace hP.one_sub
    (((Commute.one_right A).sub_right hAP).neg_left) hα hs' hu' (w := w)
  rw [ContinuousLinearMap.unstableSubspace_neg] at hiff
  refine Iff.trans ?_ hiff
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨w, h.symm⟩⟩
  rw [← hu]; change P u = P (P u); rw [← mul_apply_eq_comp, hP.eq]

/-- Discretizing a continuous exponential dichotomy of `A` at any step `τ > 0` produces a discrete
exponential dichotomy for `ContinuousLinearMap.expEquiv (τ • A)`. -/
theorem hasDiscreteDichotomyWith_expEquiv {A P : E →L[ℝ] E} {K α : ℝ≥0} {τ : ℝ}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hα : 0 < α) (hτ : 0 < τ)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    HasDiscreteDichotomyWith (ContinuousLinearMap.expEquiv (τ • A)) P
      (max 1 (K : ℝ)) (Real.exp (-(α : ℝ) * τ)) := by
  have hαR : (0 : ℝ) < α := hα
  have hpow : ∀ n : ℕ, ∀ v : E,
      ((ContinuousLinearMap.expEquiv (τ • A) ^ n) v) = exp (((n : ℝ) * τ) • A) v := by
    intro n v; induction n with
    | zero =>
      rw [pow_zero]; change v = exp ((((0 : ℕ) : ℝ) * τ) • A) v
      simp only [Nat.cast_zero, zero_mul, zero_smul, exp_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ']; change (τ • A).expEquiv (((τ • A).expEquiv ^ k) v) = _
      rw [ih, ContinuousLinearMap.expEquiv_apply, ← ContinuousLinearMap.exp_add_smul_apply,
        show τ + (k : ℝ) * τ = ((k + 1 : ℕ) : ℝ) * τ by push_cast; ring]
  have hsymm_pow : ∀ n : ℕ, ∀ v : E,
      (((ContinuousLinearMap.expEquiv (τ • A)).symm ^ n) v) =
        exp ((-((n : ℝ) * τ)) • A) v := by
    intro n v; induction n with
    | zero =>
      rw [pow_zero]; change v = exp ((-(((0 : ℕ) : ℝ) * τ)) • A) v
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_smul, exp_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ']; change (τ • A).expEquiv.symm (((τ • A).expEquiv.symm ^ k) v) = _
      rw [ih, ContinuousLinearMap.expEquiv_symm_apply, ← neg_smul,
        ← ContinuousLinearMap.exp_add_smul_apply,
        show -τ + -((k : ℝ) * τ) = -(((k + 1 : ℕ) : ℝ) * τ) by push_cast; ring]
  refine ⟨hP, ?_, le_max_left 1 _, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by nlinarith), fun n v ↦ ?_, fun n v ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_expEquiv]; exact (hAP.smul_left τ).exp_left
  · rw [hpow n (P v)]
    have h1 := hs ((n : ℝ) * τ) (mul_nonneg (Nat.cast_nonneg n) hτ.le) v
    rw [show Real.exp (-(α : ℝ) * ((n : ℝ) * τ)) = (Real.exp (-(α : ℝ) * τ)) ^ n by
      rw [← Real.exp_nat_mul]; congr 1; ring] at h1
    exact h1.trans (by gcongr; exact le_max_right 1 (K : ℝ))
  · rw [hsymm_pow n (v - P v)]
    have h1 := hu (-((n : ℝ) * τ)) (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hτ.le)) v
    rw [show Real.exp ((α : ℝ) * -((n : ℝ) * τ)) = (Real.exp (-(α : ℝ) * τ)) ^ n by
      rw [← Real.exp_nat_mul]; congr 1; ring] at h1
    exact h1.trans (by gcongr; exact le_max_right 1 (K : ℝ))

end DichotomyCharacterization

/-! ### Local ODE uniqueness, variational derivative, and Hartman--Grobman helpers -/

section InternalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniqueness of backward integral curves on `Iic 0` for a globally `C¹` vector field `f` with
flow `φ` on a finite-dimensional real inner product space. -/
theorem eq_flow_of_isIntegralCurveOn_Iic {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {y : ℝ → E}
    (hy : IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0)) {t : ℝ} (ht : t ≤ 0) :
    y t = φ t (y 0) := by
  have hy_cont : ContinuousOn y (Icc t 0) := (hy.mono Icc_subset_Iic_self).continuousOn
  have hφ_cont : ContinuousOn (fun s ↦ φ s (y 0)) (Icc t 0) :=
    (φ.continuous continuous_id continuous_const).continuousOn
  obtain ⟨R₁, hR₁⟩ :=
    (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).isBounded.subset_closedBall (0 : E)
  let R : ℝ := max (max R₁ R₂) 1
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    (nonempty_closedBall.mpr (le_trans zero_le_one (le_max_right _ _)))
    ((hf.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hlip : LipschitzOnWith ‖fderiv ℝ f z₀‖₊ f (closedBall (0 : E) R) :=
    (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z hz ↦ hz₀ hz)
  exact ODE_solution_unique_of_mem_Icc_left (a := t) (b := 0) (v := fun _ z ↦ f z)
    (s := fun _ ↦ closedBall (0 : E) R) (K := ‖fderiv ℝ f z₀‖₊) (fun _ _ ↦ hlip)
    hy_cont (fun s hs ↦ (hy s hs.2).mono (Iic_subset_Iic.mpr hs.2))
    (fun s hs ↦ closedBall_subset_closedBall ((le_max_left R₁ R₂).trans (le_max_left _ 1))
      (hR₁ ⟨s, Ioc_subset_Icc_self hs, rfl⟩))
    hφ_cont (fun s _ ↦ (hφ (y 0) s).hasDerivWithinAt)
    (fun s hs ↦ closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ 1))
      (hR₂ ⟨s, Ioc_subset_Icc_self hs, rfl⟩))
    (by simp only [Flow.map_zero_apply]) ⟨le_rfl, ht⟩

/-- An equilibrium `f 0 = 0` of a globally `C¹` vector field on a finite-dimensional real inner
product space is fixed for all time by its flow. -/
theorem flow_zero_eq_zero {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (t : ℝ) :
    φ t 0 = 0 := by
  rcases le_total t 0 with ht | ht
  · have hy : IsIntegralCurveOn (fun _ : ℝ ↦ (0 : E)) (fun _ z ↦ f z) (Iic 0) :=
      fun s _ ↦ by simpa only [hf0] using (hasDerivAt_const s (0 : E)).hasDerivWithinAt
    exact (eq_flow_of_isIntegralCurveOn_Iic hφ hf hy ht).symm
  · have hy : IsIntegralCurveOn (fun _ : ℝ ↦ (0 : E)) (fun _ z ↦ -f z) (Iic 0) :=
      fun s _ ↦ by simpa only [hf0, neg_zero] using (hasDerivAt_const s (0 : E)).hasDerivWithinAt
    simpa only [Flow.reverse_apply, neg_neg] using
      (eq_flow_of_isIntegralCurveOn_Iic hφ.reverse hf.neg hy (neg_nonpos.mpr ht)).symm


/-- The time-`1` map `x ↦ φ 1 x` is `C¹` at `0` with derivative `exp (1 • fderiv ℝ f 0)`. -/
private lemma time_one_contDiffAt_hasFDerivAt {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) :
    ContDiffAt ℝ 1 (fun x ↦ φ 1 x) 0 ∧
      HasFDerivAt (fun x ↦ φ 1 x) (exp ((1 : ℝ) • fderiv ℝ f 0)) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let fCut : E → E := fun x ↦ b x • f x
  have hfCut_cd : ContDiff ℝ 1 fCut := (b.contDiff (n := 1)).smul hf
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num))
    ((hfCut_cd.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hfCut_lip : LipschitzWith ‖fderiv ℝ fCut z₀‖₊ fCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hfCut_cd.differentiable one_ne_zero) fun x ↦ by
      by_cases hx : ‖x‖ ≤ 2
      · exact hz₀ (mem_closedBall_zero_iff.mpr hx)
      · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)
        have hev : fCut =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
          filter_upwards [hopen] with y hy
          simp only [fCut, b.zero_of_le_dist (by simpa only [dist_zero_right] using le_of_lt hy),
            zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, nnNorm_zero]; exact bot_le
  have hfCut_eq : EqOn fCut f (closedBall (0 : E) 1) := fun x hx ↦ by
    simp only [fCut, b.one_of_mem_closedBall hx, one_smul]
  let ψ : Flow ℝ E := TauCeti.flowOfLipschitz fCut hfCut_lip
  have hfCut_deriv0 : fderiv ℝ fCut 0 = fderiv ℝ f 0 :=
    (eventuallyEq_of_mem (closedBall_mem_nhds (0 : E) zero_lt_one) hfCut_eq).fderiv_eq
  have hψ0 : ∀ t : ℝ, ψ t 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hfCut_lip 0).mpr
      (by rw [hfCut_eq (mem_closedBall_self zero_le_one), hf0])
  have hvar1 : fderiv ℝ (ψ 1) 0 = exp ((1 : ℝ) • fderiv ℝ f 0) := by
    ext w
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ fderiv ℝ (ψ r) 0 w)
        (fderiv ℝ f 0 (fderiv ℝ (ψ u) 0 w)) (Ici u) u := fun u _ ↦ by
      have h := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hfCut_lip hfCut_cd 0 w u
      simp only [ψ, hψ0 u, hfCut_deriv0] at h ⊢; exact h.hasDerivWithinAt
    have h := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      ((TauCeti.continuous_fderiv_flowOfLipschitz hfCut_lip hfCut_cd 0).clm_apply
        continuous_const).continuousOn hderiv zero_le_one
    have h0 : fderiv ℝ (ψ 0) 0 w = w := by
      rw [show ψ 0 = id from funext fun x ↦ ψ.map_zero_apply x, fderiv_id,
        ContinuousLinearMap.id_apply]
    exact h.trans (by rw [h0])
  have hopen : IsOpen {p : ℝ × E | ‖φ p.1 p.2‖ < 1} :=
    isOpen_lt (φ.continuous continuous_fst continuous_snd).norm continuous_const
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set E) ⊆ {p : ℝ × E | ‖φ p.1 p.2‖ < 1} := by
    rintro ⟨s, y⟩ ⟨_, rfl⟩
    simp only [mem_ofPred_eq, flow_zero_eq_zero hφ hf hf0 s, norm_zero, zero_lt_one]
  obtain ⟨W, V, -, hVopen, hIccW, h0V, hWV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  have hev : (fun x ↦ φ 1 x) =ᶠ[𝓝 (0 : E)] (fun x ↦ ψ 1 x) :=
    Filter.eventuallyEq_of_mem (hVopen.mem_nhds (h0V rfl)) fun x hx ↦ by
      have hcurve : IsIntegralCurveOn (fun s ↦ φ s x) (fun _ z ↦ fCut z) (uIcc 0 1) := by
        intro s hs; rw [uIcc_of_le zero_le_one] at hs; dsimp only
        rw [hfCut_eq (mem_closedBall_zero_iff.mpr (le_of_lt (hWV (mk_mem_prod (hIccW hs) hx))))]
        exact (hφ x s).hasDerivWithinAt
      simpa only [Flow.map_zero_apply] using
        TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hfCut_lip hcurve le_rfl
  have hψ1_cd : ContDiff ℝ 1 (ψ 1) := by
    simpa using TauCeti.contDiff_flowOfLipschitz_apply 0 fCut hfCut_lip (by simpa using hfCut_cd) 1
  have hfd : HasFDerivAt (ψ 1) (exp ((1 : ℝ) • fderiv ℝ f 0)) 0 := by
    rw [← hvar1]; exact (hψ1_cd.differentiable one_ne_zero 0).hasFDerivAt
  exact ⟨hψ1_cd.contDiffAt.congr_of_eventuallyEq hev, hfd.congr_of_eventuallyEq hev⟩

/-- Existence of a point `z₀` on the local unstable manifold whose backward orbit under `φ` stays
in `closedBall 0 r₀` for all `t ≤ 0`, tends to `0` as `t → -∞`, and satisfies
`orbitalDeriv f v z₀ ≠ 0`. -/
theorem exists_unstable_point_orbitalDeriv_ne_zero_mem_closedBall {φ : Flow ℝ E} {f : E → E}
    {v : E → ℝ} {P : E →L[ℝ] E} {K α : ℝ≥0} {r₀ : ℝ}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hP : IsIdempotentElem P) (hAP : Commute (fderiv ℝ f 0) P) (hα : 0 < α) (hr₀ : 0 < r₀)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
    {w : E} (hw_ker : P w = 0)
    (hw_nontriv : ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0) :
    ∃ z₀ : E,
      orbitalDeriv f v z₀ ≠ 0 ∧
      (∀ t ≤ 0, φ t z₀ ∈ closedBall (0 : E) r₀) ∧
      Tendsto (fun t : ℝ ↦ φ t z₀) atBot (𝓝 0) := by
  set A : E →L[ℝ] E := fderiv ℝ f 0
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hA : HasFDerivAt f A 0 := (hf.differentiable one_ne_zero 0).hasFDerivAt
  let N : E → E := fun z ↦ f z - A z
  have hN0 : N 0 = 0 := by simp only [N, hf0, map_zero, sub_self]
  have hN_cd : ContDiff ℝ 1 N := hf.sub A.contDiff
  have hN' : HasFDerivAt N (0 : E →L[ℝ] E) 0 := by
    simpa only [N, sub_self] using hA.fun_sub A.hasFDerivAt
  let ε : ℝ≥0 := α / (8 * (K + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    have hαR : (0 : ℝ) < α := hα
    apply NNReal.coe_lt_coe.1
    dsimp only [ε]
    push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg α.coe_nonneg K.coe_nonneg]
  obtain ⟨sN, hsN, hNs⟩ :=
    (hN_cd.contDiffAt.hasStrictFDerivAt hN' one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
      ε (by simpa only [nnNorm_zero] using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hsN
  let r : ℝ := min (r₁ / 2) r₀
  have hr : 0 < r := lt_min (half_pos hr₁) hr₀
  have hr_le : r ≤ r₀ := min_le_right _ _
  have hNr : LipschitzOnWith ε N (closedBall 0 r) :=
    hNs.mono ((closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))).trans
      hr₁s)
  obtain ⟨ρ, hρ, hgraph⟩ :=
    ContinuousLinearMap.exists_setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image
      hs hu hNr hsmall hN0 hP hAP hr
  let g : E → E := ContinuousLinearMap.localUnstableGraphMap A P N r hs hu hr.le hNr hsmall
  have hg0 : g 0 = 0 :=
    ContinuousLinearMap.localUnstableGraphMap_zero hs hu hr.le hNr hsmall hN0
  have hg' : HasFDerivAt g (0 : E →L[ℝ] E) 0 :=
    ContinuousLinearMap.hasFDerivAt_localUnstableGraphMap_zero hs hu hr.le hNr hsmall hN0 hN'
  have hinner : ⟪gradient v 0, A w⟫_ℝ ≠ 0 := by
    rwa [← ContinuousLinearMap.adjoint_inner_left]
  let c : ℝ → E := fun s ↦ s • w + g (s • w)
  have hc0 : c 0 = 0 := by simp only [c, zero_smul, hg0, add_zero]
  have hc_deriv : HasDerivAt c w 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
    have hg0' : HasFDerivAt g (0 : E →L[ℝ] E) ((0 : ℝ) • w) := by
      simpa only [zero_smul] using hg'
    have h2 : HasDerivAt (fun s : ℝ ↦ g (s • w)) 0 0 := by
      simpa only [Function.comp_def, zero_apply] using hg0'.comp_hasDerivAt 0 h1
    simpa only [add_zero] using h1.fun_add h2
  have hfc_deriv : HasDerivAt (fun s : ℝ ↦ f (c s)) (A w) 0 :=
    (by simpa only [hc0] using hA : HasFDerivAt f A (c 0)).comp_hasDerivAt (0 : ℝ) hc_deriv
  have hDv_deriv :
      HasDerivAt (fun s : ℝ ↦ orbitalDeriv f v (c s)) ⟪gradient v 0, A w⟫_ℝ 0 := by
    have hgrad_lim : Tendsto (fun s : ℝ ↦ gradient v (c s)) (𝓝 0) (𝓝 (gradient v 0)) :=
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hv.continuous_fderiv one_ne_zero)).tendsto 0).comp
        (by simpa only [ContinuousAt, hc0] using hc_deriv.continuousAt)
    have hslope :
        Tendsto (fun s : ℝ ↦ s⁻¹ • (f (c s) - f (c 0))) (𝓝[≠] 0) (𝓝 (A w)) := by
      simpa only [slope_def_module, zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hfc_deriv
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine ((hgrad_lim.mono_left nhdsWithin_le_nhds).inner hslope).congr'
      (Eventually.of_forall fun s ↦ ?_)
    simp only [orbitalDeriv_eq_inner_gradient, hc0, hf0, sub_zero, zero_add,
      inner_zero_right, inner_smul_right, smul_eq_mul]
  have hDv_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), orbitalDeriv f v (c s) ≠ 0 := by
    have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        s⁻¹ * (orbitalDeriv f v (c s) - orbitalDeriv f v (c 0)) ≠ 0 :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp hDv_deriv).eventually_ne hinner).mono fun s hs ↦ by
        simpa only [zero_add, smul_eq_mul] using hs
    refine hne.mono fun s hs hzero ↦ hs ?_
    simp only [hzero, hc0, orbitalDeriv_eq_inner_gradient, hf0, inner_zero_right, sub_self,
      mul_zero]
  have hball_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s • w ∈ closedBall (0 : E) ρ := by
    have hcont : Continuous (fun s : ℝ ↦ s • w) := continuous_id.smul continuous_const
    have hsmul : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
    exact (hsmul.mono_left nhdsWithin_le_nhds).eventually (closedBall_mem_nhds 0 hρ)
  obtain ⟨s₀, hDv_ne, hs₀_ball⟩ := (hDv_ev.and hball_ev).exists
  have hs₀_range : s₀ • w ∈ Set.range (ContinuousLinearMap.id ℝ E - P) :=
    ⟨s₀ • w, by
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_smul, hw_ker, sub_zero]⟩
  have hmem : c s₀ ∈ (fun z ↦ z + g z) ''
      (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) :=
    ⟨s₀ • w, ⟨hs₀_range, hs₀_ball⟩, rfl⟩
  rw [← hgraph] at hmem
  obtain ⟨⟨y, hy_curve, hy0, hy_maps⟩, -⟩ := hmem
  have hy_curve' : IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0) := by
    simpa only [N, add_sub_cancel] using hy_curve
  have hy_eq : ∀ t ≤ 0, φ t (c s₀) = y t := fun t ht ↦ by
    rw [← hy0, ← eq_flow_of_isIntegralCurveOn_Iic hφ hf hy_curve' ht]
  refine ⟨c s₀, hDv_ne, fun t ht ↦ ?_,
    (ContinuousLinearMap.tendsto_atBot_of_isIntegralCurveOn_mapsTo_closedBall hs hu hNr hsmall
      hN0 hP hAP hy_curve hy_maps).congr' ?_⟩
  · rw [hy_eq t ht]; exact closedBall_subset_closedBall hr_le (hy_maps ht)
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (hy_eq t ht).symm

/-- Existence of a point `z₀` whose backward orbit tends to `0` and at which
`orbitalDeriv f v z₀ ≠ 0`. -/
private lemma exists_unstable_point_orbitalDeriv_ne_zero {φ : Flow ℝ E} {f : E → E}
    {v : E → ℝ} {P : E →L[ℝ] E} {K α : ℝ≥0}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hP : IsIdempotentElem P) (hAP : Commute (fderiv ℝ f 0) P) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
    {w : E} (hw_ker : P w = 0)
    (hw_nontriv : ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0) :
    ∃ z₀ : E,
      orbitalDeriv f v z₀ ≠ 0 ∧ Tendsto (fun t : ℝ ↦ φ t z₀) atBot (𝓝 0) := by
  obtain ⟨z₀, hne, -, htend⟩ := exists_unstable_point_orbitalDeriv_ne_zero_mem_closedBall
    hφ hf hv hf0 hP hAP hα zero_lt_one hs hu hw_ker hw_nontriv
  exact ⟨z₀, hne, htend⟩

/-- Local Hartman--Grobman linearization of the time-`1` map `φ 1` of a `C¹` flow near a
hyperbolic equilibrium `0` on a finite-dimensional real inner product space. -/
theorem exists_local_hartmanGrobman_timeOne {φ : Flow ℝ E} {f : E → E}
    {P : E →L[ℝ] E} {K α : ℝ≥0} (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (hP : IsIdempotentElem P) (hAP : Commute (fderiv ℝ f 0) P)
    (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
      ‖exp (t • fderiv ℝ f 0) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖) :
    ∃ (ρ : ℝ) (H : E ≃ₜ E), 0 < ρ ∧ H 0 = 0 ∧
      (∀ x : E, H x ∈ closedBall (0 : E) ρ →
        H (ContinuousLinearMap.expEquiv ((1 : ℝ) • fderiv ℝ f 0) x) = φ 1 (H x)) ∧
      (∀ x : E, ‖x‖ ≤ ρ / 2 → H x ∈ closedBall (0 : E) ρ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set T : E ≃L[ℝ] E := ContinuousLinearMap.expEquiv ((1 : ℝ) • fderiv ℝ f 0)
  have hT := hasDiscreteDichotomyWith_expEquiv hP hAP hα zero_lt_one hs hu
  set C : ℝ := max 1 (K : ℝ)
  set lam : ℝ := Real.exp (-(α : ℝ) * 1)
  set M_dich : ℝ := C * (1 + lam) / (1 - lam)
  have hM_dich_pos : 0 < M_dich := by
    have := hT.one_le_const; have := hT.rate_pos; have := hT.rate_lt_one; positivity
  obtain ⟨hφ1_cd, hφ1_fd⟩ := time_one_contDiffAt_hasFDerivAt hφ hf hf0
  let R : E → E := fun x ↦ φ 1 x - T x
  have hR0 : R 0 = 0 := by simp only [R, flow_zero_eq_zero hφ hf hf0 1, map_zero, sub_self]
  have hR_fd : HasFDerivAt R (0 : E →L[ℝ] E) 0 := by
    have hT_fd : HasFDerivAt (fun x ↦ T x) (exp ((1 : ℝ) • fderiv ℝ f 0)) 0 := by
      have h : HasFDerivAt (fun x ↦ T x) (T : E →L[ℝ] E) 0 := (T : E →L[ℝ] E).hasFDerivAt
      rwa [ContinuousLinearMap.coe_expEquiv] at h
    simpa only [sub_self] using hφ1_fd.fun_sub hT_fd
  let denom : ℝ := 4 * (M_dich + ‖(T.symm : E →L[ℝ] E)‖ + 1)
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ≥0 := ⟨1 / (2 * denom), by positivity⟩
  have hε_pos : (0 : ℝ≥0) < ε := by change (0 : ℝ) < 1 / (2 * denom); positivity
  obtain ⟨s, hs_nhds, hR_lip⟩ :=
    ((hφ1_cd.sub (T : E →L[ℝ] E).contDiff.contDiffAt).hasStrictFDerivAt hR_fd
      one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt ε
      (by simpa only [nnNorm_zero] using hε_pos)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs_nhds
  have hR_lip_ball : LipschitzOnWith ε R (closedBall (0 : E) ρ) := hR_lip.mono hρ_sub
  let ψfun : E → E := R ∘ TauCeti.radialRetraction ρ
  have hψ_bd : ∀ x : E, ‖ψfun x‖ ≤ (ε : ℝ) * ρ := fun x ↦ by
    have hmem := TauCeti.radialRetraction_mem_closedBall hρ_pos.le x
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hR_lip_ball _ hmem _
      (mem_closedBall_self hρ_pos.le)
    rw [dist_eq_norm, dist_eq_norm, hR0, sub_zero, sub_zero] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hmem) ε.coe_nonneg)
  let ψ : E →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup ψfun
    (hR_lip_ball.comp_radialRetraction hρ_pos.le).continuous ((ε : ℝ) * ρ) hψ_bd
  have hψ_lip : LipschitzWith (ε * 2) ⇑ψ := hR_lip_ball.comp_radialRetraction hρ_pos.le
  have hψ_norm : ‖ψ‖ ≤ (ε : ℝ) * ρ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr hψ_bd
  let L : ℝ≥0 := ε * 2
  have hL_val : (L : ℝ) = 1 / denom := by change (1 / (2 * denom)) * 2 = 1 / denom; field_simp
  have hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1 := by
    rw [hL_val, div_mul_eq_mul_div, one_mul, div_lt_one hdenom_pos]
    dsimp only [denom]; linarith [norm_nonneg (T.symm : E →L[ℝ] E)]
  have hκ : M_dich * (L : ℝ) < 1 / 2 := by
    rw [hL_val, mul_one_div, div_lt_div_iff₀ hdenom_pos zero_lt_two]
    dsimp only [denom]; linarith [norm_nonneg (T.symm : E →L[ℝ] E)]
  have hκ1 : M_dich * (L : ℝ) < 1 := lt_trans hκ (by norm_num)
  let H : E ≃ₜ E := hartmanGrobmanHomeomorph hT hψ_lip hLT hκ1
  have hsemiconj : ∀ x : E, H (T x) = T (H x) + ψ (H x) :=
    semiconj_hartmanGrobmanHomeomorph hT hψ_lip hLT hκ1
  have hψ0 : ψ 0 = 0 := by
    change R (TauCeti.radialRetraction ρ 0) = 0
    rw [TauCeti.radialRetraction_of_norm_le (by rw [norm_zero]; exact hρ_pos.le), hR0]
  have hH0 : H 0 = 0 := by
    have hHsymm0 : H.symm 0 = 0 := by
      have h1 : T (H.symm 0) = H.symm 0 := H.injective <| by
        rw [hsemiconj, H.apply_symm_apply, map_zero, hψ0, add_zero]
      have h1' : T.symm (H.symm 0) = H.symm 0 := T.injective (by rw [T.apply_symm_apply, h1])
      have hpow_fix : ∀ (S : E ≃L[ℝ] E), S (H.symm 0) = H.symm 0 →
          ∀ m : ℕ, (S ^ m) (H.symm 0) = H.symm 0 := fun S hS m ↦ by
        induction m with
        | zero => rfl
        | succ k ih => rw [pow_succ']; change S ((S ^ k) (H.symm 0)) = _; rw [ih, hS]
      have hstep : ∀ n : ℤ, (T ^ n) (H.symm 0) = H.symm 0 := fun n ↦ by
        cases n with
        | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow_fix T h1 m
        | negSucc m =>
          change (T ^ (-((m + 1 : ℕ) : ℤ))) (H.symm 0) = H.symm 0
          rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hpow_fix T.symm h1' (m + 1)
      exact hT.eq_zero_of_isBounded_twoSidedOrbit
        (Metric.isBounded_range_iff.mpr ⟨0, fun m n ↦ by rw [hstep m, hstep n, dist_self]⟩)
    exact (congrArg H hHsymm0.symm).trans (H.apply_symm_apply 0)
  have hdisp_le : ‖hartmanGrobmanDisp hT hψ_lip hLT hκ1‖ ≤ ρ / 2 := by
    have hcoeff : C * (1 + lam) / ((1 - lam) * (1 - M_dich * (L : ℝ))) ≤ 2 * M_dich := by
      rw [show C * (1 + lam) / ((1 - lam) * (1 - M_dich * (L : ℝ))) =
          M_dich / (1 - M_dich * (L : ℝ)) by dsimp only [M_dich]; rw [div_div],
        div_le_iff₀ (by linarith)]
      nlinarith
    have hεM : 2 * M_dich * (ε : ℝ) ≤ 1 / 2 := by
      rw [show (ε : ℝ) = 1 / (2 * denom) from rfl, mul_one_div,
        div_le_div_iff₀ (by positivity) zero_lt_two]
      dsimp only [denom]; linarith [norm_nonneg (T.symm : E →L[ℝ] E)]
    calc ‖hartmanGrobmanDisp hT hψ_lip hLT hκ1‖
        ≤ C * (1 + lam) / ((1 - lam) * (1 - M_dich * (L : ℝ))) * ‖ψ‖ :=
          norm_hartmanGrobmanDisp_le hT hψ_lip hLT hκ1
      _ ≤ (2 * M_dich) * ((ε : ℝ) * ρ) :=
          mul_le_mul hcoeff hψ_norm (norm_nonneg _) (by positivity)
      _ = (2 * M_dich * (ε : ℝ)) * ρ := by ring
      _ ≤ (1 / 2) * ρ := mul_le_mul_of_nonneg_right hεM hρ_pos.le
      _ = ρ / 2 := by ring
  refine ⟨ρ, H, hρ_pos, hH0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hsemiconj x]; change T (H x) + R (TauCeti.radialRetraction ρ (H x)) = φ 1 (H x)
    rw [TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp hx)]
    simp only [R, add_sub_cancel]
  · rw [mem_closedBall_zero_iff, hartmanGrobmanHomeomorph_apply]
    exact (norm_add_le _ _).trans <|
      (add_le_add hx ((hartmanGrobmanDisp hT hψ_lip hLT hκ1).norm_coe_le_norm x)).trans
        ((add_le_add le_rfl hdisp_le).trans_eq (add_halves ρ))

end InternalHelpers

/-! ### Main hyperbolic equilibrium transfer theorems (`thm:Liu58`) -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hyperbolic equilibrium transient center theorem**: if `0` is a hyperbolic equilibrium of a
`C¹` vector field `f` with flow `φ` and linearization `A = Df(0)`, `v` is a `C¹` observable, and
there exists `w ∈ A.unstableSubspace` such that `⟪A† (∇v(0)), w⟫ ≠ 0`, then `0` is a
`v`-transient center. -/
theorem isTransientCenter_zero_of_hyperbolic {φ : Flow ℝ E} {f : E → E} {v : E → ℝ}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0) :
    IsTransientCenter φ f v 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    (fderiv ℝ f 0).exists_projection_exponential_bounds_of_charpoly hhyp
  obtain ⟨w, hw_u, hw_nontriv⟩ := hnt
  have hw_ker : P w = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      (mem_ker_dichotomy_iff_mem_unstableSubspace hP hAP hα hs hu).mpr hw_u
  obtain ⟨z₀, hDv_ne, hz₀_tend⟩ :=
    exists_unstable_point_orbitalDeriv_ne_zero hφ hf hv hf0 hP hAP hα hs hu hw_ker hw_nontriv
  have h0_cand : (0 : E) ∈ candidateSet φ f v := fun t ↦ by
    rw [flow_zero_eq_zero hφ hf hf0 t, orbitalDeriv_eq_inner_gradient, hf0, inner_zero_right]
  refine (isTransientCenter_iff_exists_forall_slowExitTime_lt_top h0_cand
    (hf.continuous.orbitalDeriv hv)).mpr ⟨|orbitalDeriv f v z₀| / 2,
      half_pos (abs_pos.mpr hDv_ne), fun U hU ↦ ?_⟩
  obtain ⟨t, ht_U, ht_neg⟩ :=
    ((hz₀_tend.eventually hU).and (eventually_le_atBot (0 : ℝ))).exists
  refine ⟨φ t z₀, ht_U, (slowExitTime_lt_top_iff _ _ _ _).mpr ⟨-t, neg_nonneg.mpr ht_neg, ?_⟩⟩
  rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]; linarith [abs_pos.mpr hDv_ne]

omit [FiniteDimensional ℝ E] in
private lemma linearEquiv_pow_symm_pow {T : E ≃L[ℝ] E} (m : ℕ) (u : E) :
    (T ^ m) ((T.symm ^ m) u) = u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ]; change T ((T ^ m) ((T.symm ^ m) (T.symm u))) = u
    rw [ih, T.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
/-- If a backward integer orbit `(j : ℕ) ↦ φ (-j) z` stays in `closedBall 0 ρ` and tends to `0`
under a local conjugacy `H` with `H 0 = 0` between a discrete dichotomy `(T, P)` and `φ 1`, then
`H.symm z` lies in `ker P`. -/
theorem mem_ker_of_tendsto_zero_atBot_conj {φ : Flow ℝ E} {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C r ρ : ℝ} {H : Homeomorph E E} (hT : HasDiscreteDichotomyWith T P C r) (hH0 : H 0 = 0)
    (hconj : ∀ y : E, H y ∈ closedBall (0 : E) ρ → H (T y) = φ 1 (H y))
    {z : E} (hz_bwd : ∀ j : ℕ, φ (-(j : ℝ)) z ∈ closedBall (0 : E) ρ)
    (hz_tend : Tendsto (fun j : ℕ ↦ φ (-(j : ℝ)) z) atTop (𝓝 0)) :
    P (H.symm z) = 0 := by
  have hHsymm0 : H.symm 0 = 0 := (congrArg H.symm hH0.symm).trans (H.symm_apply_apply 0)
  have hT_bwd : ∀ j : ℕ, H ((T.symm ^ j) (H.symm z)) = φ (-(j : ℝ)) z := fun j ↦ by
    induction j with
    | zero =>
      rw [pow_zero, Nat.cast_zero, neg_zero, Flow.map_zero_apply]; exact H.apply_symm_apply _
    | succ k ih =>
      have hpre : H (T (H.symm (φ (-((k + 1 : ℕ) : ℝ)) z))) = φ (-(k : ℝ)) z := by
        have hc := hconj (H.symm (φ (-((k + 1 : ℕ) : ℝ)) z))
          (by rw [H.apply_symm_apply]; exact hz_bwd (k + 1))
        rw [H.apply_symm_apply] at hc; rw [hc, ← φ.map_add]; congr 1; push_cast; ring
      have hinv : (T.symm ^ (k + 1)) (H.symm z) = H.symm (φ (-((k + 1 : ℕ) : ℝ)) z) := by
        apply T.injective; rw [pow_succ']
        change T (T.symm ((T.symm ^ k) (H.symm z))) = _; rw [T.apply_symm_apply]
        exact H.injective (ih.trans hpre.symm)
      rw [hinv, H.apply_symm_apply]
  have hcomp : Tendsto (fun j : ℕ ↦ H.symm (φ (-(j : ℝ)) z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hHsymm0] using (H.symm.continuous.tendsto 0).comp hz_tend
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    (hT.mem_ker_proj_iff_isBounded_backwardOrbit (H.symm z)).mpr
      (Metric.isBounded_range_of_tendsto _
        (hcomp.congr fun j ↦ by rw [← hT_bwd j, H.symm_apply_apply]))

omit [FiniteDimensional ℝ E] in
/-- If a forward integer orbit `(j : ℕ) ↦ φ j z` stays in `closedBall 0 ρ` and tends to `0` under a
local conjugacy `H` with `H 0 = 0` between a discrete dichotomy `(T, P)` and `φ 1`, then `H.symm z`
lies in `range P`. -/
theorem mem_range_of_tendsto_zero_atTop_conj {φ : Flow ℝ E} {T : E ≃L[ℝ] E} {P : E →L[ℝ] E}
    {C r ρ : ℝ} {H : Homeomorph E E} (hT : HasDiscreteDichotomyWith T P C r) (hH0 : H 0 = 0)
    (hconj : ∀ y : E, H y ∈ closedBall (0 : E) ρ → H (T y) = φ 1 (H y))
    {z : E} (hz_fwd : ∀ j : ℕ, φ (j : ℝ) z ∈ closedBall (0 : E) ρ)
    (hz_tend : Tendsto (fun j : ℕ ↦ φ (j : ℝ) z) atTop (𝓝 0)) :
    H.symm z ∈ LinearMap.range (P : E →ₗ[ℝ] E) := by
  have hHsymm0 : H.symm 0 = 0 := (congrArg H.symm hH0.symm).trans (H.symm_apply_apply 0)
  have hT_fwd : ∀ j : ℕ, H ((T ^ j) (H.symm z)) = φ (j : ℝ) z := fun j ↦ by
    induction j with
    | zero => rw [pow_zero, Nat.cast_zero, Flow.map_zero_apply]; exact H.apply_symm_apply z
    | succ k ih =>
      rw [pow_succ']; change H (T ((T ^ k) (H.symm z))) = φ ((k + 1 : ℕ) : ℝ) z
      rw [hconj ((T ^ k) (H.symm z)) (by rw [ih]; exact hz_fwd k), ih, ← φ.map_add]
      congr 1; push_cast; ring
  have hcomp : Tendsto (fun j : ℕ ↦ H.symm (φ (j : ℝ) z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hHsymm0] using (H.symm.continuous.tendsto 0).comp hz_tend
  exact (hT.mem_range_proj_iff_isBounded_forwardOrbit (H.symm z)).mpr
    (Metric.isBounded_range_of_tendsto _
      (hcomp.congr fun j ↦ by rw [← hT_fwd j, H.symm_apply_apply]))

omit [FiniteDimensional ℝ E] in
/-- Uniform norm bound along a discrete linear shadow orbit `(T ^ j) (yp + (T.symm ^ k) yq)` for
`0 ≤ j ≤ k` when `P yp = yp`, `P yq = 0`, and `‖yp‖, ‖yq‖ < ρ / (4 * C)`. -/
theorem discrete_shadow_orbit_norm_le {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C r ρ : ℝ}
    (hT : HasDiscreteDichotomyWith T P C r) {yp yq : E}
    (hPyp : P yp = yp) (hyq_ker : P yq = 0)
    (hyp_norm : ‖yp‖ < ρ / (4 * C)) (hyq_norm : ‖yq‖ < ρ / (4 * C))
    (k j : ℕ) (hjk : j ≤ k) :
    ‖(T ^ j) (yp + (T.symm ^ k) yq)‖ ≤ ρ / 2 := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hT.one_le_const
  have hsplit : (T ^ j) (yp + (T.symm ^ k) yq) =
      (T ^ j) (P yp) + (T.symm ^ (k - j)) (yq - P yq) := by
    rw [hPyp, hyq_ker, sub_zero, map_add]; congr 1
    conv_lhs => rw [(Nat.add_sub_of_le hjk).symm, pow_add]
    change (T ^ j) ((T.symm ^ j) ((T.symm ^ (k - j)) yq)) = (T.symm ^ (k - j)) yq
    exact linearEquiv_pow_symm_pow j _
  rw [hsplit]
  have h1 : ‖(T ^ j) (P yp)‖ ≤ C * ‖yp‖ :=
    (hT.norm_pow_proj_le j yp).trans <| mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC_pos.le (pow_le_one₀ hT.rate_pos.le hT.rate_lt_one.le))
      (norm_nonneg yp)
  have h2 : ‖(T.symm ^ (k - j)) (yq - P yq)‖ ≤ C * ‖yq‖ :=
    (hT.norm_symm_pow_sub_proj_le (k - j) yq).trans <| mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC_pos.le (pow_le_one₀ hT.rate_pos.le hT.rate_lt_one.le))
      (norm_nonneg yq)
  have hmul : ∀ u : E, ‖u‖ < ρ / (4 * C) → C * ‖u‖ < ρ / 4 := fun u hu ↦ by
    have h := mul_lt_mul_of_pos_left hu hC_pos
    have : C * (ρ / (4 * C)) = ρ / 4 := by field_simp
    linarith
  exact (norm_add_le _ _).trans
    ((add_le_add h1 h2).trans (by linarith [hmul yp hyp_norm, hmul yq hyq_norm]))

/-- **Hyperbolic equilibrium transfer theorem**: if `0` is a hyperbolic equilibrium of a `C¹`
vector field `f` with flow `φ` and linearization `A = Df(0)`, `v` is a `C¹` observable satisfying
`A† (∇v(0)) ∉ (Eᵘ)⊥` on the unstable subspace `Eᵘ` of `A`, and `x* ∈ candidateSet φ f v` satisfies
`φ t x* → 0` as `t → +∞`, then `x*` is a `v`-transient center. -/
theorem isTransientCenter_of_tendsto_hyperbolic_zero {φ : Flow ℝ E} {f : E → E} {v : E → ℝ}
    {xStar : E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hxStar : xStar ∈ candidateSet φ f v)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ φ t xStar) atTop (𝓝 0)) :
    IsTransientCenter φ f v xStar := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set A : E →L[ℝ] E := fderiv ℝ f 0
  obtain ⟨P, hP, hAP, K, α, _, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hhyp
  obtain ⟨w, hw_u, hw_nontriv⟩ := hnt
  have hw_ker : P w = 0 := by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
      (mem_ker_dichotomy_iff_mem_unstableSubspace hP hAP hα hs hu).mpr hw_u
  obtain ⟨z₀, hDv_ne, hz₀_tend⟩ :=
    exists_unstable_point_orbitalDeriv_ne_zero hφ hf hv hf0 hP hAP hα hs hu hw_ker hw_nontriv
  obtain ⟨ρ, H, hρ_pos, hH0, hconj, hball_in⟩ :=
    exists_local_hartmanGrobman_timeOne hφ hf hf0 hP hAP hα hs hu
  have hHsymm0 : H.symm 0 = 0 := (congrArg H.symm hH0.symm).trans (H.symm_apply_apply 0)
  set T : E ≃L[ℝ] E := ContinuousLinearMap.expEquiv ((1 : ℝ) • A)
  have hT := hasDiscreteDichotomyWith_expEquiv hP hAP hα zero_lt_one hs hu
  set C : ℝ := max 1 (K : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hT.one_le_const
  have hrad_pos : 0 < ρ / (4 * C) := by positivity
  have hsmall_of : ∀ {l : Filter ℝ} {u : E}, Tendsto (fun t : ℝ ↦ φ t u) l (𝓝 0) →
      ∀ᶠ t in l, φ t u ∈ closedBall (0 : E) ρ ∧ ‖H.symm (φ t u)‖ < ρ / (4 * C) := by
    intro l u hu_tend
    have hHsymm_tend : Tendsto (fun t : ℝ ↦ H.symm (φ t u)) l (𝓝 0) := by
      simpa only [Function.comp_def, hHsymm0] using (H.symm.continuous.tendsto 0).comp hu_tend
    exact (hu_tend.eventually (closedBall_mem_nhds 0 hρ_pos)).and <|
      (hHsymm_tend.eventually (Metric.ball_mem_nhds 0 hrad_pos)).mono fun t ht ↦ by
        simpa only [Metric.mem_ball, dist_zero_right] using ht
  obtain ⟨t_bwd, ht_bwd⟩ := eventually_atBot.mp (hsmall_of hz₀_tend)
  obtain ⟨N, hN⟩ := exists_nat_gt (-t_bwd)
  set zN : E := φ (-(N : ℝ)) z₀; set yq : E := H.symm zN
  have hyq_norm : ‖yq‖ < ρ / (4 * C) := (ht_bwd (-(N : ℝ)) (by linarith)).2
  have hyq_ker : P yq = 0 :=
    mem_ker_of_tendsto_zero_atBot_conj hT hH0 hconj
      (fun j ↦ by rw [← φ.map_add]; exact (ht_bwd _ (by linarith [Nat.cast_nonneg (α := ℝ) j])).1)
      (by
        rw [show (fun j : ℕ ↦ φ (-(j : ℝ)) zN) = fun j : ℕ ↦ φ (-(j : ℝ) - N) z₀ from
          funext fun j ↦ by simp only [zN, ← φ.map_add, sub_eq_add_neg]]
        exact hz₀_tend.comp (tendsto_atBot_add_const_right atTop (-(N : ℝ))
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  have hDv_cont : Continuous (orbitalDeriv f v) := hf.continuous.orbitalDeriv hv
  refine (isTransientCenter_iff_exists_forall_slowExitTime_lt_top hxStar hDv_cont).mpr
    ⟨|orbitalDeriv f v z₀| / 2, half_pos (abs_pos.mpr hDv_ne), fun U hU ↦ ?_⟩
  obtain ⟨t_fwd, ht_fwd⟩ := eventually_atTop.mp (hsmall_of htend)
  let Tx : ℝ := max t_fwd 0; have hTx_nonneg : 0 ≤ Tx := le_max_right _ _
  set xp : E := φ Tx xStar; set yp : E := H.symm xp
  have hyp_norm : ‖yp‖ < ρ / (4 * C) := (ht_fwd Tx (le_max_left _ _)).2
  have hyp_range : yp ∈ LinearMap.range (P : E →ₗ[ℝ] E) :=
    mem_range_of_tendsto_zero_atTop_conj hT hH0 hconj
      (fun j ↦ by
        rw [← φ.map_add]
        exact (ht_fwd _ (by linarith [Nat.cast_nonneg (α := ℝ) j, le_max_left t_fwd 0])).1)
      (by
        rw [show (fun j : ℕ ↦ φ (j : ℝ) xp) = fun j : ℕ ↦ φ ((j : ℝ) + Tx) xStar from
          funext fun j ↦ by simp only [xp, ← φ.map_add]]
        exact htend.comp (tendsto_atTop_add_const_right atTop Tx tendsto_natCast_atTop_atTop))
  have hPyp : P yp = yp := by
    obtain ⟨u, hu_eq⟩ := hyp_range; have hu' : P u = yp := hu_eq
    rw [← hu', ← mul_apply_eq_comp, hP.eq]
  let yInit : ℕ → E := fun k ↦ yp + (T.symm ^ k) yq
  let ξSeq : ℕ → E := fun k ↦ φ (-Tx) (H (yInit k))
  have hξ_tend : Tendsto ξSeq atTop (𝓝 xStar) := by
    have h1 : Tendsto yInit atTop (𝓝 yp) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (hT.tendsto_symm_pow_zero_of_mem_ker_proj
          (by simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hyq_ker))
    have h2 : Tendsto (fun k ↦ H (yInit k)) atTop (𝓝 xp) := by
      simpa only [Function.comp_def, yp, H.apply_symm_apply] using (H.continuous.tendsto yp).comp h1
    simpa only [Function.comp_def, xp, Flow.map_neg_apply_map] using
      ((φ.continuous_toFun (-Tx)).tendsto xp).comp h2
  have hflow_conj :
      ∀ (k j : ℕ), j ≤ k → φ (j : ℝ) (H (yInit k)) = H ((T ^ j) (yInit k)) := by
    intro k j hjk; induction j with
    | zero => rw [Nat.cast_zero, Flow.map_zero_apply, pow_zero]; rfl
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hjk
      rw [pow_succ']; change φ ((m + 1 : ℕ) : ℝ) (H (yInit k)) = H (T ((T ^ m) (yInit k)))
      rw [hconj ((T ^ m) (yInit k)) (hball_in _
        (discrete_shadow_orbit_norm_le hT hPyp hyq_ker hyp_norm hyq_norm k m hm_le)),
        ← ih hm_le, ← φ.map_add]; congr 1; push_cast; ring
  have hfinal_eq : ∀ k : ℕ, φ (Tx + (k : ℝ) + (N : ℝ)) (ξSeq k) =
      φ (N : ℝ) (H ((T ^ k) yp + yq)) := fun k ↦ by
    have h1 :
        φ (Tx + (k : ℝ) + (N : ℝ)) (ξSeq k) = φ (N : ℝ) (φ (k : ℝ) (H (yInit k))) := by
      dsimp only [ξSeq]; rw [← φ.map_add, ← φ.map_add]; congr 1; ring
    rw [h1, hflow_conj k k le_rfl]; congr 2; dsimp only [yInit]
    rw [map_add, linearEquiv_pow_symm_pow k yq]
  have hfinal_tend :
      Tendsto (fun k : ℕ ↦ φ (Tx + (k : ℝ) + (N : ℝ)) (ξSeq k)) atTop (𝓝 z₀) := by
    have h1 : Tendsto (fun k : ℕ ↦ (T ^ k) yp + yq) atTop (𝓝 yq) := by
      simpa only [zero_add] using
        (hT.tendsto_pow_zero_of_mem_range_proj hyp_range).add tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ H ((T ^ k) yp + yq)) atTop (𝓝 zN) := by
      simpa only [Function.comp_def, yq, H.apply_symm_apply] using (H.continuous.tendsto yq).comp h1
    have hzN_eq : φ (N : ℝ) zN = z₀ := by
      simp only [zN, ← φ.map_add, add_neg_cancel, Flow.map_zero_apply]
    have h3 : Tendsto (fun k ↦ φ (N : ℝ) (H ((T ^ k) yp + yq))) atTop (𝓝 z₀) := by
      simpa only [Function.comp_def, hzN_eq] using
        ((φ.continuous_toFun (N : ℝ)).tendsto zN).comp h2
    exact h3.congr fun k ↦ (hfinal_eq k).symm
  have hDv_gt : ∀ᶠ k : ℕ in atTop, |orbitalDeriv f v z₀| / 2 <
      |orbitalDeriv f v (φ (Tx + (k : ℝ) + (N : ℝ)) (ξSeq k))| :=
    ((hDv_cont.abs.tendsto z₀).comp hfinal_tend).eventually
      (Ioi_mem_nhds (by linarith [abs_pos.mpr hDv_ne]))
  obtain ⟨k, hk_U, hk_gt⟩ := ((hξ_tend.eventually hU).and hDv_gt).exists
  exact ⟨ξSeq k, hk_U, (slowExitTime_lt_top_iff _ _ _ _).mpr
    ⟨Tx + (k : ℝ) + (N : ℝ), by positivity, hk_gt⟩⟩

/-- Combined hyperbolic equilibrium transfer theorem: if `0` is a hyperbolic equilibrium of a `C¹`
vector field `f` with flow `φ` and linearization `A = Df(0)`, `v` is a `C¹` observable satisfying
`A† (∇v(0)) ∉ (Eᵘ)⊥` on the unstable subspace `Eᵘ` of `A`, and `x* ∈ candidateSet φ f v` satisfies
`φ t x* → 0` as `t → +∞`, then both `0` and `x*` are `v`-transient centers. -/
theorem isTransientCenter_zero_and_of_tendsto_hyperbolic_zero {φ : Flow ℝ E} {f : E → E}
    {v : E → ℝ} {xStar : E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (hf0 : f 0 = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ f 0 : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0)
    (hxStar : xStar ∈ candidateSet φ f v)
    (hnt : ∃ w ∈ (fderiv ℝ f 0).unstableSubspace,
      ⟪(fderiv ℝ f 0).adjoint (gradient v 0), w⟫_ℝ ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ φ t xStar) atTop (𝓝 0)) :
    IsTransientCenter φ f v 0 ∧ IsTransientCenter φ f v xStar :=
  ⟨isTransientCenter_zero_of_hyperbolic hφ hf hv hf0 hhyp hnt,
    isTransientCenter_of_tendsto_hyperbolic_zero hφ hf hv hf0 hhyp hxStar hnt htend⟩

end MainTheorems

/-! ### `[Nontrivial]` active and hypothesis-sharpness negative witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: for the planar hyperbolic saddle
`x' = x, y' = -y` with observable `v(x, y) = x`, the nonzero point `x* = (0, 1)` on the stable axis
lies in `candidateSet`, converges to `0`, and both `0` and `x*` are `v`-transient centers. -/
theorem exists_nontrivial_hyperbolic_transfer :
    ∃ (φ : Flow ℝ (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2) → ℝ)
        (xStar : EuclideanSpace ℝ (Fin 2)),
      xStar ≠ 0 ∧ IsFlowOf φ f ∧ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 v ∧ f 0 = 0 ∧
      xStar ∈ candidateSet φ f v ∧ Tendsto (fun t : ℝ ↦ φ t xStar) atTop (𝓝 0) ∧
      IsTransientCenter φ f v 0 ∧ IsTransientCenter φ f v xStar := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (-1 : ℝ)]
  let A : E₂ →L[ℝ] E₂ := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hA0 : ∀ p : E₂, A p 0 = p 0 := fun p ↦ by
    change Matrix.mulVec M p.ofLp 0 = p.ofLp 0
    simp [M, Matrix.mulVec_diagonal]
  have hA1 : ∀ p : E₂, A p 1 = -p 1 := fun p ↦ by
    change Matrix.mulVec M p.ofLp 1 = -p.ofLp 1
    simp [M, Matrix.mulVec_diagonal]
  let φ : Flow ℝ E₂ :=
    { toFun := fun t p ↦ WithLp.toLp 2 ![Real.exp t * p 0, Real.exp (-t) * p 1]
      cont' := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact (Real.continuous_exp.comp continuous_fst).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd)
        · exact (Real.continuous_exp.comp continuous_fst.neg).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd)
      map_add' := fun t₁ t₂ p ↦ by
        ext i; fin_cases i
        · simp [Real.exp_add, mul_assoc]
        · change Real.exp (-(t₁ + t₂)) * p 1 = Real.exp (-t₁) * (Real.exp (-t₂) * p 1)
          rw [neg_add, Real.exp_add, mul_assoc]
      map_zero' := fun p ↦ by ext i; fin_cases i <;> simp }
  let hv_clm : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  let xStar : E₂ := WithLp.toLp 2 ![0, 1]
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : E₂ ↦ p 1) h; norm_num [xStar] at h1
  have hφ : IsFlowOf φ A := fun p t ↦ by
    have hcoord :
        ∀ i : Fin 2, HasDerivAt (fun s : ℝ ↦ φ s p i) (A (φ t p) i) t := fun i ↦ by
      fin_cases i
      · change HasDerivAt (fun s : ℝ ↦ Real.exp s * p 0) (A (φ t p) 0) t
        rw [hA0]; exact (Real.hasDerivAt_exp t).mul_const (p 0)
      · change HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * p 1) (A (φ t p) 1) t
        rw [hA1]; change HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * p 1) (-(Real.exp (-t) * p 1)) t
        have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa only [Function.comp_def, mul_neg_one, neg_mul] using
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa only [neg_mul] using hneg.mul_const (p 1)
    exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).hasFDerivAt
      |>.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)
  have hxStar_cand : xStar ∈ candidateSet φ A hv_clm := fun t ↦ by
    rw [orbitalDeriv_def, hv_clm.hasFDerivAt.fderiv]; change A (φ t xStar) 0 = 0
    rw [hA0]; change Real.exp t * 0 = 0; ring
  have htend : Tendsto (fun t : ℝ ↦ φ t xStar) atTop (𝓝 0) := by
    have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin 2 ↦ φ t xStar i)
        atTop (𝓝 (fun _ : Fin 2 ↦ 0)) := tendsto_pi_nhds.mpr fun i ↦ by
      fin_cases i
      · simp [φ, xStar]
      · change Tendsto (fun t : ℝ ↦ Real.exp (-t) * 1) atTop (𝓝 0)
        simpa only [Function.comp_def, mul_one] using
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hcomp := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto _).comp hpi
    exact hcomp.congr fun _ ↦ rfl
  have hfderiv0 : fderiv ℝ (fun p ↦ A p) 0 = A := A.hasFDerivAt.fderiv
  have hhyp : ∀ z : ℂ,
      Polynomial.aeval z ((fderiv ℝ (fun p ↦ A p) 0 : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly = 0 →
      z.re ≠ 0 := by
    intro z hz; rw [hfderiv0] at hz
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hcp : ((A : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      rw [← LinearMap.charpoly_toMatrix _ b]
      change (LinearMap.toMatrix b b (Matrix.toLin b b M)).charpoly = _
      rw [LinearMap.toMatrix_toLin, Matrix.charpoly_diagonal]
      simp [Fin.prod_univ_two, sub_neg_eq_add]
    rw [hcp, map_mul, map_sub, map_add, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · simp [sub_eq_zero.mp h1]
    · simp [eq_neg_of_add_eq_zero_left h2]
  have hnt : ∃ w ∈ (fderiv ℝ (fun p ↦ A p) 0).unstableSubspace,
      ⟪(fderiv ℝ (fun p ↦ A p) 0).adjoint (gradient (fun p ↦ hv_clm p) 0), w⟫_ℝ ≠ 0 := by
    let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
    have hAe₀ : A e₀ = (1 : ℝ) • e₀ := by
      ext i; fin_cases i
      · change A e₀ 0 = _; rw [hA0]; simp [e₀]
      · change A e₀ 1 = _; rw [hA1]; simp [e₀]
    refine ⟨e₀, ?_, ?_⟩
    · rw [hfderiv0, ContinuousLinearMap.mem_unstableSubspace]
      have hexp : ∀ t : ℝ, exp (t • A) e₀ = Real.exp t • e₀ := fun t ↦ by
        simpa only [Real.exp_eq_exp_ℝ] using ContinuousLinearMap.exp_apply_of_apply_eq_smul
          (t • A) (by rw [smul_apply, hAe₀, one_smul])
      simp only [hexp]; simpa only [zero_smul] using Real.tendsto_exp_atBot.smul_const e₀
    · rw [ContinuousLinearMap.adjoint_inner_left, hfderiv0, hAe₀, one_smul,
        ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      change fderiv ℝ (fun p ↦ hv_clm p) 0 e₀ ≠ 0
      rw [hv_clm.hasFDerivAt.fderiv]; change (1 : ℝ) ≠ 0; norm_num
  obtain ⟨h0, hx⟩ := isTransientCenter_zero_and_of_tendsto_hyperbolic_zero hφ A.contDiff
    hv_clm.contDiff (map_zero A) hhyp hxStar_cand hnt htend
  exact ⟨φ, A, hv_clm, xStar, hxStar_ne, hφ, A.contDiff, hv_clm.contDiff, map_zero A,
    hxStar_cand, htend, h0, hx⟩

/-- Hypothesis-sharpness negative witness: on `ℝ` with the hyperbolic expanding flow `x' = x`,
taking the constant observable `v(x) = 0` satisfies `A† (∇v(0)) = 0 ⊥ Eᵘ`, and `0` is NOT a
`v`-transient center even though `0` is a hyperbolic equilibrium. -/
theorem not_isTransientCenter_hyperbolic_of_ortho_unstable :
    IsFlowOf expFlow (fun x : ℝ ↦ x) ∧ ContDiff ℝ 1 (fun x : ℝ ↦ x) ∧
      ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) ∧ (fun x : ℝ ↦ x) 0 = 0 ∧
      (∀ z : ℂ, Polynomial.aeval z
        ((fderiv ℝ (fun x : ℝ ↦ x) 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 → z.re ≠ 0) ∧
      ¬ IsTransientCenter expFlow (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  refine ⟨isFlowOf_expFlow, contDiff_id, contDiff_const, rfl, ?_, ?_⟩
  · intro z hz
    rw [show fderiv ℝ (fun x : ℝ ↦ x) 0 = ContinuousLinearMap.id ℝ ℝ from fderiv_id] at hz
    let b : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    have hmat : LinearMap.toMatrix b b
        ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [b, LinearMap.toMatrix_apply]
    have hcp :
        ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly =
          Polynomial.X - Polynomial.C 1 := by
      rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_one, Fintype.card_fin, pow_one]
      rfl
    rw [hcp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hz; simp [hz]
  · rintro ⟨S, hS, htc⟩
    obtain ⟨ξ, -, -, hfin⟩ := htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one
      Set.univ Filter.univ_mem
    obtain ⟨t, -, hgt⟩ := (slowExitTime_lt_top_iff _ _ _ _).mp hfin
    rw [orbitalDeriv_const, abs_zero] at hgt; linarith

end Witnesses

end Dynamics
