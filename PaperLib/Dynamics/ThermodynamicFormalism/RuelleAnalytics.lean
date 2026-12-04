module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderAlgebra
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Real-Analyticity of One-Sided Ruelle Pressure and Banach-Algebra Observables

Develops the Banach-algebra analyticity and thermodynamic pressure calculus for one-sided
$\rho$-Hölder potentials on finite-alphabet shifts of finite type (`OneSidedMarkovSpace T`),
connecting `HolderAlgebra`, `RuelleGibbs`, and `LocalPressureDuality`:

- Extensions to the commutative real Banach algebra `Dynamics.OneSidedHolder ρ T`: component norm
  bounds (`oneSidedSupNorm_le_norm`, `oneSidedHolderSeminorm_le_norm`), `NormOneClass`
  (`norm_one_eq_one`, `instNormOneClass`), continuous point evaluation (`evalCLM`, `evalCLM_apply`),
  exponential scaling (`exp_smul_apply`), the bounded linear transfer operator `sftTransferCLM`,
  and the bounded probability-integral functional `measureIntegralCLM` with operator norm bound
  `norm_measureIntegralCLM_le_one`.
- Multiparameter simple-eigenvalue perturbation (`exists_analyticAt_simpleEigenvalue_param`) via the
  implicit function theorem for Banach spaces.
- Joint and directional real-analyticity, equilibrium first-derivative formulas, and convexity of
  `sftTopologicalPressure T`: `analyticAt_sftTopologicalPressure_prod`,
  `analyticAt_and_hasDerivAt_sftTopologicalPressure_add_smul_zero`,
  `analyticAt_sftTopologicalPressure_add_smul`, `hasDerivAt_sftTopologicalPressure_add_smul_zero`,
  `deriv_sftTopologicalPressure_add_smul_zero`, `hasDerivAt_sftTopologicalPressure_add_smul`,
  `sftTopologicalPressure_convex_combo`, `convexOn_sftTopologicalPressure`, and
  `convexOn_sftTopologicalPressure_add_smul`.

(For the multifractal slope function $\beta(q)$ and Legendre transform $\beta^*(\alpha)$, see
`PaperLib.Dynamics.ThermodynamicFormalism.MultifractalSlope`.)

## Main declarations

- `Dynamics.OneSidedHolder.oneSidedSupNorm_le_norm`,
  `Dynamics.OneSidedHolder.oneSidedHolderSeminorm_le_norm`,
  `Dynamics.OneSidedHolder.norm_one_eq_one`, `Dynamics.OneSidedHolder.instNormOneClass`,
  `Dynamics.OneSidedHolder.evalCLM`, `Dynamics.OneSidedHolder.evalCLM_apply`,
  `Dynamics.OneSidedHolder.exp_smul_apply`, `Dynamics.sftTransferCLM`,
  `Dynamics.sftTransferCLM_apply`, `Dynamics.sftTransferCLM_pow_apply`,
  `Dynamics.measureIntegralCLM`, `Dynamics.measureIntegralCLM_apply`,
  `Dynamics.norm_measureIntegralCLM_le_one`.
- `Dynamics.analyticAt_sftTopologicalPressure_prod`,
  `Dynamics.analyticAt_and_hasDerivAt_sftTopologicalPressure_add_smul_zero`,
  `Dynamics.analyticAt_sftTopologicalPressure_add_smul`,
  `Dynamics.hasDerivAt_sftTopologicalPressure_add_smul_zero`,
  `Dynamics.deriv_sftTopologicalPressure_add_smul_zero`,
  `Dynamics.hasDerivAt_sftTopologicalPressure_add_smul`,
  `Dynamics.sftTopologicalPressure_convex_combo`,
  `Dynamics.convexOn_sftTopologicalPressure`,
  `Dynamics.convexOn_sftTopologicalPressure_add_smul`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal Topology ContDiff

namespace Dynamics

/-! ### 1. Banach Algebra Extensions, Transfer Operator, and Integral Functional -/

section OneSidedHolderBanachAlgebra

namespace OneSidedHolder

section NormedExtensions

variable {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ} [Fact (0 < ρ)]

/-- The uniform supremum norm `oneSidedSupNorm ⇑f` is bounded by the Hölder norm `‖f‖`. -/
lemma oneSidedSupNorm_le_norm (f : OneSidedHolder ρ T) :
    oneSidedSupNorm ⇑f ≤ ‖f‖ := by
  rw [norm_def, oneSidedHolderNorm_def]
  exact le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg Fact.out _)

/-- The one-sided Hölder seminorm `oneSidedHolderSeminorm ρ ⇑f` is bounded by `‖f‖`. -/
lemma oneSidedHolderSeminorm_le_norm (f : OneSidedHolder ρ T) :
    oneSidedHolderSeminorm ρ ⇑f ≤ ‖f‖ := by
  rw [norm_def, oneSidedHolderNorm_def]
  exact le_add_of_nonneg_left (oneSidedSupNorm_nonneg _)

/-- On any nonempty one-sided Markov space, `‖(1 : OneSidedHolder ρ T)‖ = 1`. -/
theorem norm_one_eq_one [Nonempty (OneSidedMarkovSpace T)] :
    ‖(1 : OneSidedHolder ρ T)‖ = 1 := by
  have hsup : oneSidedSupNorm (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) = 1 := by
    have hr : (Set.range fun _ : OneSidedMarkovSpace T ↦ |(1 : ℝ)|) = {1} := by
      ext r
      simp only [Set.mem_range, abs_one, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Classical.arbitrary _, h.symm⟩⟩
    rw [oneSidedSupNorm_def, hr, csSup_singleton]
  rw [norm_def, coe_one, oneSidedHolderNorm_def, hsup, oneSidedHolderSeminorm_const, add_zero]

/-- `NormOneClass` instance on `OneSidedHolder ρ T` when `OneSidedMarkovSpace T` is nonempty. -/
instance instNormOneClass [Nonempty (OneSidedMarkovSpace T)] :
    NormOneClass (OneSidedHolder ρ T) :=
  ⟨norm_one_eq_one⟩

/-- Point evaluation `f ↦ f x` as a continuous `ℝ`-linear functional on `OneSidedHolder ρ T`. -/
noncomputable def evalCLM (x : OneSidedMarkovSpace T) :
    OneSidedHolder ρ T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using abs_apply_le_norm f x)

/-- Pointwise evaluation of `Dynamics.OneSidedHolder.evalCLM`. -/
@[simp, grind =]
lemma evalCLM_apply (x : OneSidedMarkovSpace T) (f : OneSidedHolder ρ T) :
    evalCLM x f = f x := rfl

/-- Pointwise evaluation of `NormedSpace.exp (t • f)` on `OneSidedHolder ρ T`. -/
theorem exp_smul_apply (t : ℝ) (f : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    NormedSpace.exp (t • f) x = Real.exp (t * f x) := by
  rw [exp_apply, smul_apply]

end NormedExtensions

end OneSidedHolder

section BoundedOperatorsAndFunctionals

/-- Bounded linear Ruelle transfer operator `g ↦ sftTransferOp T ⇑η ⇑g` on `OneSidedHolder ρ T`
for a finite alphabet `ι` and `0 < ρ < 1`. -/
noncomputable def sftTransferCLM {ι : Type*} [Fintype ι] {T : ι → ι → Prop} {ρ : ℝ}
    [Fact (0 < ρ)] (hρ1 : ρ < 1) (η : OneSidedHolder ρ T) :
    OneSidedHolder ρ T →L[ℝ] OneSidedHolder ρ T :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨sftTransferOp T ⇑η ⇑g, fun hρ ↦ by
        rw [show sftTransferOp T ⇑η ⇑g =
          sftBranchTransferOp T (fun y ↦ Real.exp (η y)) ⇑g from
            funext fun x ↦ sftTransferOp_apply T ⇑η ⇑g x]
        exact (isOneSidedHolder_sftBranchTransferOp hρ hρ1
          (η.isOneSidedHolder hρ) (g.isOneSidedHolder hρ)).1⟩
      map_add' := fun g₁ g₂ ↦ by
        ext x; exact sftTransferOp_add T ⇑η ⇑g₁ ⇑g₂ x
      map_smul' := fun c g ↦ by
        ext x; exact sftTransferOp_smul T ⇑η c ⇑g x }
    ((Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ⇑η) *
      (3 + oneSidedHolderSeminorm ρ ⇑η) + 1)
    (fun g ↦ by
      rw [OneSidedHolder.norm_def, OneSidedHolder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, OneSidedHolder.coe_mk]
      rw [show sftTransferOp T ⇑η ⇑g =
        sftBranchTransferOp T (fun y ↦ Real.exp (η y)) ⇑g from
          funext fun x ↦ sftTransferOp_apply T ⇑η ⇑g x]
      exact (isOneSidedHolder_sftBranchTransferOp Fact.out hρ1
        (η.isOneSidedHolder Fact.out) (g.isOneSidedHolder Fact.out)).2)

/-- Pointwise evaluation of `Dynamics.sftTransferCLM`. -/
@[simp, grind =]
theorem sftTransferCLM_apply {ι : Type*} [Fintype ι] {T : ι → ι → Prop} {ρ : ℝ}
    [Fact (0 < ρ)] (hρ1 : ρ < 1) (η g : OneSidedHolder ρ T)
    (x : OneSidedMarkovSpace T) :
    sftTransferCLM hρ1 η g x = sftTransferOp T ⇑η ⇑g x := rfl

/-- Pointwise evaluation of iterates of `Dynamics.sftTransferCLM`. -/
theorem sftTransferCLM_pow_apply {ι : Type*} [Fintype ι] {T : ι → ι → Prop} {ρ : ℝ}
    [Fact (0 < ρ)] (hρ1 : ρ < 1) (η : OneSidedHolder ρ T) (n : ℕ)
    (g : OneSidedHolder ρ T) (x : OneSidedMarkovSpace T) :
    (sftTransferCLM hρ1 η ^ n) g x = (sftTransferOp T ⇑η)^[n] ⇑g x := by
  induction n generalizing g x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change sftTransferCLM hρ1 η ((sftTransferCLM hρ1 η ^ n) g) x = _
    rw [sftTransferCLM_apply]
    congr 1
    ext y
    exact ih g y

/-- Bounded linear integral functional `g ↦ ∫ x, g x ∂m` on `OneSidedHolder ρ T` for
any probability measure `m` on `OneSidedMarkovSpace T`. -/
noncomputable def measureIntegralCLM {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {ρ : ℝ} [Fact (0 < ρ)] (hρ1 : ρ < 1)
    (m : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure m] :
    OneSidedHolder ρ T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂m
      map_add' := fun g₁ g₂ ↦
        integral_add ((g₁.isOneSidedHolder Fact.out).integrable hρ1 m)
          ((g₂.isOneSidedHolder Fact.out).integrable hρ1 m)
      map_smul' := fun c g ↦ by
        simpa [smul_eq_mul] using integral_const_mul c ⇑g }
    1
    (fun g ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hle : |∫ x, g x ∂m| ≤ ∫ x, |g x| ∂m := abs_integral_le_integral_abs
      have hbdd : ∫ x, |g x| ∂m ≤ ∫ _x : OneSidedMarkovSpace T, ‖g‖ ∂m :=
        integral_mono ((g.isOneSidedHolder Fact.out).integrable hρ1 m).abs (integrable_const _)
          fun x ↦ OneSidedHolder.abs_apply_le_norm g x
      simpa [probReal_univ] using hle.trans hbdd)

/-- Evaluation of `Dynamics.measureIntegralCLM` as a Lebesgue integral. -/
@[simp, grind =]
theorem measureIntegralCLM_apply {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {ρ : ℝ} [Fact (0 < ρ)] (hρ1 : ρ < 1)
    (m : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure m]
    (g : OneSidedHolder ρ T) :
    measureIntegralCLM hρ1 m g = ∫ x, g x ∂m := rfl

/-- The operator norm of `Dynamics.measureIntegralCLM` is at most `1`. -/
theorem norm_measureIntegralCLM_le_one {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {ρ : ℝ} [Fact (0 < ρ)] (hρ1 : ρ < 1)
    (m : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure m] :
    ‖measureIntegralCLM (T := T) (ρ := ρ) hρ1 m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end BoundedOperatorsAndFunctionals

end OneSidedHolderBanachAlgebra

/-! ### 2. Real-Analyticity, Derivatives, and Convexity of Symbolic Topological Pressure -/

section SFTPressureAnalyticity

section MultiParamPerturbation

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

omit [CompleteSpace B] in
private lemma reduced_op_props {L₀ : B →L[ℝ] B} {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ}
    {Q : B →L[ℝ] B} (hlam₀ : lam₀ ≠ 0) (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1)
    (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (_hQl : Q * (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    (∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x) ∧
    (∀ x : B, ν₀ (Q x) = ν₀ x) ∧
    (∀ x : B, L₀ x - lam₀ • x =
      -lam₀ • ((1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) (x - ν₀ x • h₀))) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  have hνL' : ∀ x : B, ν₀ (L₀ x) = lam₀ * ν₀ x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL x
  have hUh₀ : U h₀ = 0 := by
    simp [U, hL₀, hνh, smul_smul, inv_mul_cancel₀ hlam₀]
  have hνU : ∀ x : B, ν₀ (U x) = 0 := fun x ↦ by
    simp [U, hνL', hνh, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam₀]
  have hνQ : ∀ x : B, ν₀ (Q x) = ν₀ x := fun x ↦ by
    have h1 : (1 - U) (Q x) = x := by
      have := DFunLike.congr_fun hQr x
      simpa using this
    have h2 : ν₀ ((1 - U) (Q x)) = ν₀ (Q x) := by simp [hνU]
    rw [← h2, h1]
  refine ⟨hνL', hνQ, fun x ↦ ?_⟩
  have hsub : (1 - U) (x - ν₀ x • h₀) = x - lam₀⁻¹ • L₀ x := by
    have h1 : (1 - U) h₀ = h₀ := by simp [hUh₀]
    rw [map_sub, map_smul, h1]
    simp only [U, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  rw [hsub, smul_sub, neg_smul, neg_smul, neg_sub_neg, smul_smul, mul_inv_cancel₀ hlam₀, one_smul]

private noncomputable def multiParamEigenPerturbCLE
    (L₀ Q : B →L[ℝ] B) (b : P →L[ℝ] B) {lam₀ : ℝ} (h₀ : B) (ν₀ : B →L[ℝ] ℝ)
    (hlam₀ : lam₀ ≠ 0) (hL₀ : L₀ h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = lam₀ • ν₀)
    (hQr : (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    (P × (B × ℝ)) ≃L[ℝ] (P × (B × ℝ)) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  have ⟨hνL', hνQ, hL_sub⟩ := reduced_op_props hlam₀ hL₀ hνh hνL hQr hQl
  let A : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((L₀ - lam₀ • (1 : B →L[ℝ] B)).comp (ContinuousLinearMap.fst ℝ B ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ B ℝ)).prod
      (ν₀.comp (ContinuousLinearMap.fst ℝ B ℝ))
  let P0 : B →L[ℝ] B := (1 : B →L[ℝ] B) - ContinuousLinearMap.smulRight ν₀ h₀
  let Ainv : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ B ℝ) -
      (lam₀⁻¹ • (Q.comp P0)).comp (ContinuousLinearMap.fst ℝ B ℝ)).prod
      ((-ν₀).comp (ContinuousLinearMap.fst ℝ B ℝ))
  have hAAinv : ∀ w : B × ℝ, A (Ainv w) = w := by
    rintro ⟨y, z⟩
    have hP0 : P0 y = y - ν₀ y • h₀ := rfl
    have hνP0 : ν₀ (P0 y) = 0 := by simp [hP0, hνh]
    have hνQP0 : ν₀ (Q (P0 y)) = 0 := by rw [hνQ, hνP0]
    have h1UQ : (1 - U) (Q (P0 y)) = P0 y := by
      have := DFunLike.congr_fun hQr (P0 y)
      simpa using this
    apply Prod.ext
    · change L₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) - lam₀ • (z • h₀ - lam₀⁻¹ • Q (P0 y)) -
        (-ν₀ y) • h₀ = y
      have hterm : L₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) - lam₀ • (z • h₀ - lam₀⁻¹ • Q (P0 y)) =
          -lam₀⁻¹ • (L₀ (Q (P0 y)) - lam₀ • Q (P0 y)) := by
        rw [map_sub, map_smul, map_smul, hL₀, smul_sub, smul_smul, smul_smul, mul_comm z lam₀,
          sub_sub_sub_cancel_left, neg_smul, smul_sub, smul_smul, smul_smul,
          mul_comm lam₀⁻¹ lam₀]
        abel
      rw [hterm, hL_sub (Q (P0 y)), hνQP0, zero_smul, sub_zero, h1UQ, smul_smul,
        neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hlam₀, one_smul, hP0, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    · change ν₀ (z • h₀ - lam₀⁻¹ • Q (P0 y)) = z
      rw [map_sub, map_smul, map_smul, hνh, hνQP0, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
        sub_zero]
  have hAinvA : ∀ v : B × ℝ, Ainv (A v) = v := by
    rintro ⟨dh, dlam⟩
    have hνy : ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) = -dlam := by
      rw [map_sub, map_sub, hνL', map_smul, map_smul, hνh, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    have hP0y : P0 (L₀ dh - lam₀ • dh - dlam • h₀) = L₀ dh - lam₀ • dh := by
      change (L₀ dh - lam₀ • dh - dlam • h₀) - ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) • h₀ =
        L₀ dh - lam₀ • dh
      rw [hνy, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hQ1U : Q ((1 - U) (dh - ν₀ dh • h₀)) = dh - ν₀ dh • h₀ := by
      have := DFunLike.congr_fun hQl (dh - ν₀ dh • h₀)
      simpa using this
    apply Prod.ext
    · change ν₀ dh • h₀ - lam₀⁻¹ • Q (P0 (L₀ dh - lam₀ • dh - dlam • h₀)) = dh
      rw [hP0y, hL_sub dh, map_smul, hQ1U, smul_smul, mul_neg, inv_mul_cancel₀ hlam₀, neg_one_smul,
        sub_neg_eq_add, add_sub_cancel]
    · change -ν₀ (L₀ dh - lam₀ • dh - dlam • h₀) = dlam
      rw [hνy, neg_neg]
  let B0 : P →L[ℝ] (B × ℝ) := b.prod (0 : P →L[ℝ] ℝ)
  let D : (P × (B × ℝ)) →L[ℝ] (P × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ P (B × ℝ)).prod
      (B0.comp (ContinuousLinearMap.fst ℝ P (B × ℝ)) +
        A.comp (ContinuousLinearMap.snd ℝ P (B × ℝ)))
  let Dinv : (P × (B × ℝ)) →L[ℝ] (P × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ P (B × ℝ)).prod
      (Ainv.comp (ContinuousLinearMap.snd ℝ P (B × ℝ) -
        B0.comp (ContinuousLinearMap.fst ℝ P (B × ℝ))))
  exact ContinuousLinearEquiv.equivOfInverse D Dinv
    (fun ⟨dp, v⟩ ↦ by
      apply Prod.ext
      · rfl
      · change Ainv (B0 dp + A v - B0 dp) = v
        rw [add_sub_cancel_left, hAinvA])
    (fun ⟨dp, w⟩ ↦ by
      apply Prod.ext
      · rfl
      · change B0 dp + A (Ainv (w - B0 dp)) = w
        rw [hAAinv, add_sub_cancel])

private lemma exists_analyticAt_simpleEigenvalue_param
    {L : P → (B →L[ℝ] B)} {lam₀ : ℝ} {h₀ : B} {ν₀ : B →L[ℝ] ℝ}
    (hL : AnalyticAt ℝ L 0) (hlam₀ : 0 < lam₀)
    (hL₀ : L 0 h₀ = lam₀ • h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp (L 0) = lam₀ • ν₀)
    (hU : Summable (fun n : ℕ ↦ ‖(lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀) ^ n‖)) :
    ∃ (h : P → B) (lam : P → ℝ),
      AnalyticAt ℝ h 0 ∧
      AnalyticAt ℝ lam 0 ∧
      h 0 = h₀ ∧
      lam 0 = lam₀ ∧
      (∀ᶠ p in 𝓝 0, L p (h p) = lam p • h p ∧ ν₀ (h p) = 1 ∧ 0 < lam p) := by
  set U : B →L[ℝ] B := lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀
  set Q : B →L[ℝ] B := ∑' n : ℕ, U ^ n
  have hQr : (1 - U) * Q = 1 := one_sub_mul_tsum_pow_eq_one hU
  have hQl : Q * (1 - U) = 1 := tsum_pow_mul_one_sub_eq_one hU
  have hL_cd : ContDiffAt ℝ ω L 0 := hL.contDiffAt
  have hL_diff0 : DifferentiableAt ℝ L 0 := hL.differentiableAt
  have hlam₀_ne : lam₀ ≠ 0 := ne_of_gt hlam₀
  let Φ : P × (B × ℝ) → P × (B × ℝ) :=
    fun z ↦ (z.1, (L z.1 z.2.1 - z.2.2 • z.2.1, ν₀ z.2.1 - 1))
  let z₀ : P × (B × ℝ) := (0, (h₀, lam₀))
  have hΦz₀ : Φ z₀ = (0, (0, 0)) := by simp [Φ, z₀, hL₀, hνh]
  have hΦ_cd : ContDiffAt ℝ ω Φ z₀ := by
    have h1 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ L z.1) z₀ := hL_cd.comp z₀ contDiffAt_fst
    have h3 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ z.2.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_snd
    have h4 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ z.2.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_snd
    have h5 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ L z.1 z.2.1 - z.2.2 • z.2.1) z₀ :=
      (h2.clm_apply h3).sub (h4.smul h3)
    have h6 : ContDiffAt ℝ ω (fun z : P × (B × ℝ) ↦ ν₀ z.2.1 - 1) z₀ :=
      (ν₀.contDiff.contDiffAt.comp z₀ h3).sub contDiffAt_const
    exact h1.prodMk (h5.prodMk h6)
  let b : P →L[ℝ] B := (ContinuousLinearMap.apply ℝ B h₀).comp (fderiv ℝ L 0)
  let DΦ := multiParamEigenPerturbCLE (L 0) Q b h₀ ν₀ hlam₀_ne hL₀ hνh hνL hQr hQl
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (P × (B × ℝ)) →L[ℝ] (P × (B × ℝ))) z₀ := by
    have hf1 : HasFDerivAt (fun z : P × (B × ℝ) ↦ z.1)
        (ContinuousLinearMap.fst ℝ P (B × ℝ)) z₀ := hasFDerivAt_fst
    have hfL : HasFDerivAt (fun z : P × (B × ℝ) ↦ L z.1)
        ((fderiv ℝ L 0).comp (ContinuousLinearMap.fst ℝ P (B × ℝ))) z₀ :=
      hL_diff0.hasFDerivAt.comp z₀ hasFDerivAt_fst
    have hfh : HasFDerivAt (fun z : P × (B × ℝ) ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ P (B × ℝ))) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have hflam : HasFDerivAt (fun z : P × (B × ℝ) ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ P (B × ℝ))) z₀ :=
      hasFDerivAt_snd.comp z₀ hasFDerivAt_snd
    have hfLh := hfL.clm_apply hfh
    have hflamh := hflam.smul hfh
    have hfν := (ν₀.hasFDerivAt.comp z₀ hfh).sub_const 1
    have hprod : HasFDerivAt Φ _ z₀ := hf1.prodMk ((hfLh.sub hflamh).prodMk hfν)
    convert hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dh, dlam⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp [DΦ, multiParamEigenPerturbCLE, b, z₀]
        abel
      · simp [DΦ, multiParamEigenPerturbCLE]
  let Ψ : P × (B × ℝ) → P × (B × ℝ) := hΦ_cd.localInverse hΦ_fderiv (by simp)
  have hΨ_cd : ContDiffAt ℝ ω Ψ (0, (0, 0)) := by
    rw [← hΦz₀]
    exact hΦ_cd.to_localInverse hΦ_fderiv (by simp)
  have hΨ_zero : Ψ (0, (0, 0)) = z₀ := by
    rw [← hΦz₀]
    exact hΦ_cd.localInverse_apply_image hΦ_fderiv (by simp)
  have hΨ_rinv : ∀ᶠ w in 𝓝 (0, (0, 0)), Φ (Ψ w) = w := by
    rw [← hΦz₀]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv (by simp)).eventually_right_inverse
  let ιP : P → P × (B × ℝ) := fun p ↦ (p, (0, 0))
  have hι_cd : ContDiff ℝ ω ιP := contDiff_id.prodMk contDiff_const
  let h : P → B := fun p ↦ (Ψ (ιP p)).2.1
  let lam : P → ℝ := fun p ↦ (Ψ (ιP p)).2.2
  have hΨι_cd : ContDiffAt ℝ ω (fun p ↦ Ψ (ιP p)) 0 :=
    ContDiffAt.comp (0 : P) hΨ_cd (hι_cd.contDiffAt (x := (0 : P)))
  have hh_cd : ContDiffAt ℝ ω h 0 := (contDiffAt_fst.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hlam_cd : ContDiffAt ℝ ω lam 0 := (contDiffAt_snd.comp _ contDiffAt_snd).comp 0 hΨι_cd
  have hh0 : h 0 = h₀ := by simp [h, ιP, hΨ_zero, z₀]
  have hlam0 : lam 0 = lam₀ := by simp [lam, ιP, hΨ_zero, z₀]
  have hι_tendsto : Tendsto ιP (𝓝 0) (𝓝 (0, (0, 0))) :=
    hι_cd.continuous.continuousAt.tendsto
  have h_ev_eq : ∀ᶠ p in 𝓝 0, L p (h p) = lam p • h p ∧ ν₀ (h p) = 1 := by
    filter_upwards [hι_tendsto.eventually hΨ_rinv] with p hp
    have h1 : (Ψ (ιP p)).1 = p := congr_arg Prod.fst hp
    have h2 : L (Ψ (ιP p)).1 (h p) - lam p • h p = 0 := congr_arg (fun w ↦ w.2.1) hp
    have h3 : ν₀ (h p) - 1 = 0 := congr_arg (fun w ↦ w.2.2) hp
    rw [h1] at h2
    exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
  have h_ev_pos : ∀ᶠ p in 𝓝 0, 0 < lam p :=
    hlam_cd.analyticAt.continuousAt.eventually (Ioi_mem_nhds (by rwa [hlam0]))
  refine ⟨h, lam, hh_cd.analyticAt, hlam_cd.analyticAt, hh0, hlam0, ?_⟩
  filter_upwards [h_ev_eq, h_ev_pos] with p ⟨h1, h2⟩ h3
  exact ⟨h1, h2, h3⟩

end MultiParamPerturbation

section SymbolicPressureCalculus

section Primitives

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop}

omit [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] in
private lemma sftTopologicalPressure_eq_log_of_pos_eigenfunc
    {ρ : ℝ} (hρ1 : ρ < 1) (hne : Nonempty (OneSidedMarkovSpace T))
    {η : OneSidedMarkovSpace T → ℝ}
    {lam : ℝ} {h : OneSidedMarkovSpace T → ℝ}
    (hlam : 0 < lam) (hh_hol : IsOneSidedHolder ρ h) (hh_pos : ∀ x, 0 < h x)
    (heig : ∀ x, sftTransferOp T η h x = lam * h x) :
    sftTopologicalPressure T η = Real.log lam := by
  classical
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder hh_hol hρ1 hh_pos
  let M := oneSidedSupNorm h
  have hhi (x) : h x ≤ M :=
    (le_abs_self (h x)).trans (abs_apply_le_oneSidedSupNorm hh_hol x)
  have hM : 0 < M := hc₀.trans_le ((hlo hne.some).trans (hhi hne.some))
  have heig_it (n : ℕ) (x) : (sftTransferOp T η)^[n] h x = lam ^ n * h x := by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',
        show (sftTransferOp T η)^[k] h = (lam ^ k) • h from funext ih,
        sftTransferOp_smul, heig x, pow_succ]
      ring
  have hmono_it : ∀ {φ₁ φ₂ : OneSidedMarkovSpace T → ℝ}, (∀ y, φ₁ y ≤ φ₂ y) →
      ∀ (n : ℕ) (x), (sftTransferOp T η)^[n] φ₁ x ≤ (sftTransferOp T η)^[n] φ₂ x := by
    intro φ₁ φ₂ hle n
    induction n with
    | zero => intro x; exact hle x
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sftTransferOp_mono ih x
  have hsmul_it : ∀ (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x),
      (sftTransferOp T η)^[n] (c • φ) x = c * (sftTransferOp T η)^[n] φ x := by
    intro c φ n
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (sftTransferOp T η)^[k] (c • φ) = c • (sftTransferOp T η)^[k] φ from funext ih,
        sftTransferOp_smul]
  have hZ (n : ℕ) : (c₀ / M) * lam ^ n ≤ sftPartitionSum T η n ∧
      sftPartitionSum T η n ≤ (M / c₀) * lam ^ n := by
    have hup (x) : (sftTransferOp T η)^[n] (fun _ ↦ 1) x ≤ (M / c₀) * lam ^ n := by
      have h2 := hmono_it (φ₁ := fun _ ↦ 1) (φ₂ := c₀⁻¹ • h)
        (fun y ↦ by simp [inv_mul_eq_div, one_le_div hc₀, hlo y]) n x
      rw [hsmul_it, heig_it] at h2
      have : 0 ≤ c₀⁻¹ * lam ^ n := by positivity [hlam]
      nlinarith [hhi x, show c₀⁻¹ * (lam ^ n * h x) = (c₀⁻¹ * lam ^ n) * h x by ring,
        show (M / c₀) * lam ^ n = (c₀⁻¹ * lam ^ n) * M by ring]
    have hdn (x) : (c₀ / M) * lam ^ n ≤ (sftTransferOp T η)^[n] (fun _ ↦ 1) x := by
      have h2 := hmono_it (φ₁ := M⁻¹ • h) (φ₂ := fun _ ↦ 1)
        (fun y ↦ by simp [inv_mul_eq_div, div_le_one hM, hhi y]) n x
      rw [hsmul_it, heig_it] at h2
      have : 0 ≤ M⁻¹ * lam ^ n := by positivity [hlam]
      nlinarith [hlo x, show M⁻¹ * (lam ^ n * h x) = (M⁻¹ * lam ^ n) * h x by ring,
        show (c₀ / M) * lam ^ n = (M⁻¹ * lam ^ n) * c₀ by ring]
    exact ⟨(hdn hne.some).trans (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hup x⟩ ⟨hne.some, rfl⟩),
      csSup_le ⟨_, ⟨hne.some, rfl⟩⟩ fun _ ⟨x, hr⟩ ↦ hr ▸ hup x⟩
  have hlog (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
      Real.log (c * lam ^ n) / (n : ℝ) = Real.log c / (n : ℝ) + Real.log lam := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_mul hc.ne' (pow_pos hlam n).ne', Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hn0]
  have ht (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := by
    simpa [zero_add] using (tendsto_const_nhds (x := c).div_atTop tendsto_natCast_atTop_atTop).add
      tendsto_const_nhds
  refine sftTopologicalPressure_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (Real.log (c₀ / M))) (ht (Real.log (M / c₀)))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hc₀ hM) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (div_pos hc₀ hM)
        (pow_pos hlam n)) (hZ n).1) (Nat.cast_nonneg n)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hM hc₀) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le
        (mul_pos (div_pos hc₀ hM) (pow_pos hlam n)) (hZ n).1) (hZ n).2)
        (Nat.cast_nonneg n)⟩))

end Primitives

section RuelleTransferCLMData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop}

private lemma ruelle_transferCLM_data
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} [Fact (0 < ρ)] (hρ1 : ρ < 1)
    {η : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) :
    ∃ (lam₀ : ℝ) (h₀ : OneSidedHolder ρ T) (ν_m₀ : OneSidedHolder ρ T →L[ℝ] ℝ)
      (ν₀ : Measure (OneSidedMarkovSpace T)),
      0 < lam₀ ∧ (∀ x, 0 < h₀ x) ∧
      IsProbabilityMeasure ν₀ ∧
      MeasurePreserving (oneSidedMarkovShift T) ν₀ ν₀ ∧
      measureFreeEnergy (oneSidedMarkovShift T) η ν₀ = sftTopologicalPressure T η ∧
      (∀ f : OneSidedHolder ρ T, ν_m₀ (f * h₀) = ∫ x, f x ∂ν₀) ∧
      sftTransferCLM hρ1 (OneSidedHolder.ofIsHolder hη) h₀ = lam₀ • h₀ ∧
      ν_m₀ h₀ = 1 ∧
      ν_m₀.comp (sftTransferCLM hρ1 (OneSidedHolder.ofIsHolder hη)) = lam₀ • ν_m₀ ∧
      Summable (fun n : ℕ ↦ ‖(lam₀⁻¹ • sftTransferCLM hρ1 (OneSidedHolder.ofIsHolder hη) -
        ContinuousLinearMap.smulRight ν_m₀ h₀) ^ n‖) := by
  obtain ⟨lam₀, h₀_fn, m₀, ν₀, νHat₀, hRG⟩ :=
    ruelle_perronFrobenius_gibbs_of_isPrimitive hprim Fact.out hρ1 hη
  let L₀ := sftTransferCLM hρ1 (OneSidedHolder.ofIsHolder hη)
  let h₀ : OneSidedHolder ρ T := OneSidedHolder.ofIsHolder hRG.isOneSidedHolder_eigenfunc
  let ν_m₀ : OneSidedHolder ρ T →L[ℝ] ℝ :=
    @measureIntegralCLM ι _ _ _ T ρ _ hρ1 m₀ hRG.isProbabilityMeasure_m
  have hL₀ : L₀ h₀ = lam₀ • h₀ := by
    ext x
    simpa [L₀, h₀] using hRG.sftTransferOp_eigenfunc x
  have hνh : ν_m₀ h₀ = 1 := by
    simpa [ν_m₀, h₀] using hRG.integral_eigenfunc_m
  have hνL : ν_m₀.comp L₀ = lam₀ • ν_m₀ := by
    ext g
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ν_m₀,
      measureIntegralCLM_apply, L₀, sftTransferCLM_apply, OneSidedHolder.coe_ofIsHolder]
    exact hRG.integral_sftTransferOp_m ⇑g ((g.isOneSidedHolder Fact.out).measurable hρ1)
      ⟨oneSidedSupNorm ⇑g, fun x ↦ abs_apply_le_oneSidedSupNorm (g.isOneSidedHolder Fact.out) x⟩
  let Pproj : OneSidedHolder ρ T →L[ℝ] OneSidedHolder ρ T :=
    ContinuousLinearMap.smulRight ν_m₀ h₀
  let A : OneSidedHolder ρ T →L[ℝ] OneSidedHolder ρ T := lam₀⁻¹ • L₀
  let U : OneSidedHolder ρ T →L[ℝ] OneSidedHolder ρ T := A - Pproj
  have hAP : A * Pproj = Pproj := by
    ext g x
    change (lam₀⁻¹ • L₀) (ν_m₀ g • h₀) x = (ν_m₀ g • h₀) x
    rw [smul_apply, map_smul, hL₀, smul_smul, smul_smul,
      mul_comm lam₀⁻¹ (ν_m₀ g), mul_assoc, inv_mul_cancel₀ hRG.eigval_pos.ne', mul_one]
  have hPA : Pproj * A = Pproj := by
    ext g x
    have hνL_g : ν_m₀ (L₀ g) = lam₀ * ν_m₀ g := by
      simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL g
    change (ν_m₀ ((lam₀⁻¹ • L₀) g) • h₀) x = (ν_m₀ g • h₀) x
    rw [OneSidedHolder.smul_apply, FunLike.coe_smul, Pi.smul_apply, map_smul,
      hνL_g, OneSidedHolder.smul_apply, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hRG.eigval_pos.ne', one_mul]
  have hPP : Pproj * Pproj = Pproj := by
    ext g x
    change (ν_m₀ (ν_m₀ g • h₀) • h₀) x = (ν_m₀ g • h₀) x
    rw [map_smul, hνh, smul_eq_mul, mul_one]
  have hUpow : ∀ k : ℕ, U ^ (k + 1) = A ^ (k + 1) - Pproj := by
    intro k
    have hAkP : ∀ m : ℕ, A ^ (m + 1) * Pproj = Pproj := fun m ↦ by
      induction m with
      | zero => simpa using hAP
      | succ m ih => rw [pow_succ', mul_assoc, ih, hAP]
    induction k with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ k ih =>
      calc U ^ (k + 2) = U ^ (k + 1) * U := pow_succ U (k + 1)
        _ = (A ^ (k + 1) - Pproj) * (A - Pproj) := by rw [ih]
        _ = A ^ (k + 1) * A - A ^ (k + 1) * Pproj - Pproj * A + Pproj * Pproj := by
          rw [sub_mul, mul_sub, mul_sub]; abel
        _ = A ^ (k + 2) - Pproj := by
          rw [← pow_succ, hAkP k, hPA, hPP]; abel
  have hApow_val : ∀ k : ℕ, ∀ g x, (A ^ k) g x =
      lam₀⁻¹ ^ k * (sftTransferOp T η)^[k] ⇑g x := by
    intro k g
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Function.iterate_succ_apply']
      change (lam₀⁻¹ • L₀) ((A ^ k) g) x = _
      rw [smul_apply, OneSidedHolder.smul_apply,
        sftTransferCLM_apply, OneSidedHolder.coe_ofIsHolder]
      have hrewrite : ⇑((A ^ k) g) =
          (lam₀⁻¹ ^ k) • (sftTransferOp T η)^[k] ⇑g := funext fun y ↦ ih y
      rw [hrewrite, sftTransferOp_smul, pow_succ', mul_assoc]
  obtain ⟨C, hC0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := hRG.spectral_gap
  have hnorm_le : ∀ k : ℕ, ‖U ^ (k + 1)‖ ≤ C * θ ^ (k + 1) := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (pow_nonneg hθ0.le _)) fun g ↦ ?_
    rw [hUpow k, sub_apply]
    have hval : ⇑((A ^ (k + 1)) g - Pproj g) =
        fun x ↦ lam₀⁻¹ ^ (k + 1) * (sftTransferOp T η)^[k + 1] ⇑g x -
          (∫ y, g y ∂m₀) * h₀_fn x := by
      ext x
      simp [OneSidedHolder.sub_apply, hApow_val (k + 1) g x, Pproj, ν_m₀, h₀]
    change ‖(A ^ (k + 1)) g - Pproj g‖ ≤ _
    rw [OneSidedHolder.norm_def, hval]
    exact hgap ⇑g (g.isOneSidedHolder Fact.out) (k + 1)
  have hsum_geom : Summable (fun n : ℕ ↦ C * θ ^ n) :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_left C
  have hsum_shift : Summable (fun k : ℕ ↦ ‖U ^ (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
      ((summable_nat_add_iff 1).mpr hsum_geom)
  have hU_sum : Summable (fun n : ℕ ↦ ‖U ^ n‖) :=
    (summable_nat_add_iff 1).mp hsum_shift
  have _ := hRG.isProbabilityMeasure_nu
  refine ⟨lam₀, h₀, ν_m₀, ν₀, hRG.eigval_pos, hRG.eigenfunc_pos,
    hRG.isProbabilityMeasure_nu, hRG.measurePreserving_oneSidedMarkovShift_nu,
    hRG.measureFreeEnergy_eq_sftTopologicalPressure, fun f ↦ ?_, hL₀, hνh, hνL, hU_sum⟩
  have hnu := hRG.integral_nu_eq ⇑f
  rw [hnu]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [h₀, mul_comm]

end RuelleTransferCLMData

/-- **Joint Real-Analyticity of One-Sided SFT Topological Pressure**: for any primitive transition
matrix `T` on a finite alphabet and any one-sided `ρ`-Hölder potentials `φ, ψ` (`0 < ρ < 1`), the
two-parameter pressure function `(t, q) ↦ sftTopologicalPressure T (t • φ + q • ψ)` is real-analytic
on all of `ℝ × ℝ`. -/
theorem analyticAt_sftTopologicalPressure_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (t₀ q₀ : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ sftTopologicalPressure T (p.1 • φ + p.2 • ψ)) (t₀, q₀) := by
  have : Fact (0 < ρ) := ⟨hρ0⟩
  let η : OneSidedMarkovSpace T → ℝ := t₀ • φ + q₀ • ψ
  have hη : IsOneSidedHolder ρ η := (hφ.smul t₀).add (hψ.smul q₀)
  obtain ⟨lam₀, h₀, ν_m₀, _, hlam₀, hh₀_pos, _, _, _, _, hL₀, hνh, hνL, hU_sum⟩ :=
    ruelle_transferCLM_data hprim hρ1 hη
  let φObs : OneSidedHolder ρ T := OneSidedHolder.ofIsHolder hφ
  let ψObs : OneSidedHolder ρ T := OneSidedHolder.ofIsHolder hψ
  let L₀ := sftTransferCLM hρ1 (OneSidedHolder.ofIsHolder hη)
  let A : (ℝ × ℝ) →L[ℝ] OneSidedHolder ρ T :=
    (ContinuousLinearMap.toSpanSingleton ℝ φObs).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ ψObs).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) → (OneSidedHolder ρ T →L[ℝ] OneSidedHolder ρ T) :=
    fun p ↦ L₀.comp (ContinuousLinearMap.mul ℝ (OneSidedHolder ρ T) (NormedSpace.exp (A p)))
  have hA_an : AnalyticAt ℝ A 0 := A.analyticAt 0
  have hexp_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ NormedSpace.exp (A p)) 0 :=
    (NormedSpace.exp_analytic (A 0)).comp hA_an
  let M_op := (ContinuousLinearMap.compL ℝ (OneSidedHolder ρ T)
    (OneSidedHolder ρ T) (OneSidedHolder ρ T) L₀).comp
      (ContinuousLinearMap.mul ℝ (OneSidedHolder ρ T))
  have hL_an : AnalyticAt ℝ L 0 := by
    have hL_eq : L = M_op ∘ (fun p ↦ NormedSpace.exp (A p)) := rfl
    rw [hL_eq]
    exact AnalyticAt.comp (g := ⇑M_op) (f := fun p : ℝ × ℝ ↦ NormedSpace.exp (A p)) (x := 0)
      (M_op.analyticAt (NormedSpace.exp (A 0))) hexp_an
  have hL_zero : L 0 = L₀ := by
    ext g x
    simp [L, A]
  have hL₀' : (L 0) h₀ = lam₀ • h₀ := by simpa [hL_zero] using hL₀
  have hνL' : ν_m₀.comp (L 0) = lam₀ • ν_m₀ := by simpa [hL_zero] using hνL
  have hU_sum' : Summable (fun n : ℕ ↦ ‖(lam₀⁻¹ • L 0 -
      ContinuousLinearMap.smulRight ν_m₀ h₀) ^ n‖) := by
    simpa [hL_zero] using hU_sum
  obtain ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev⟩ :=
    exists_analyticAt_simpleEigenvalue_param (P := ℝ × ℝ) hL_an hlam₀ hL₀' hνh hνL' hU_sum'
  obtain ⟨c₀, hc₀, hh₀_ge⟩ :=
    exists_pos_le_of_isOneSidedHolder (h₀.isOneSidedHolder hρ0) hρ1 hh₀_pos
  have h_pos_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x, 0 < h p x := by
    have htend : Tendsto h (𝓝 0) (𝓝 h₀) := hh0 ▸ hh_an.continuousAt.tendsto
    have hball : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ‖h p - h₀‖ < c₀ / 2 := by
      simpa [dist_eq_norm] using htend.eventually (Metric.ball_mem_nhds h₀ (by positivity))
    filter_upwards [hball] with p hp x
    have hdiff : |h p x - h₀ x| ≤ ‖h p - h₀‖ := by
      simpa [OneSidedHolder.sub_apply] using OneSidedHolder.abs_apply_le_norm (h p - h₀) x
    linarith [abs_le.mp (hdiff.trans hp.le), hh₀_ge x]
  have hne : Nonempty (OneSidedMarkovSpace T) :=
    nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have hlog_eq : (fun p : ℝ × ℝ ↦ sftTopologicalPressure T ((t₀ + p.1) • φ + (q₀ + p.2) • ψ))
      =ᶠ[𝓝 0] (fun p : ℝ × ℝ ↦ Real.log (lam p)) := by
    filter_upwards [h_ev, h_pos_ev] with p ⟨heig, _, hlam_pos⟩ hpos
    have hpot : (t₀ + p.1) • φ + (q₀ + p.2) • ψ = η + (p.1 • φ + p.2 • ψ) := by
      ext x; simp [η]; ring
    have heig' : ∀ x, sftTransferOp T ((t₀ + p.1) • φ + (q₀ + p.2) • ψ) ⇑(h p) x =
        lam p * h p x := fun x ↦ by
      have hx := congrArg (fun u : OneSidedHolder ρ T ↦ u x) heig
      rw [ContinuousLinearMap.comp_apply, sftTransferCLM_apply, OneSidedHolder.coe_ofIsHolder,
        OneSidedHolder.smul_apply] at hx
      rw [← hx, hpot, sftTransferOp_apply, sftTransferOp_apply,
        sftBranchTransferOp_def, sftBranchTransferOp_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hdom : x ∈ oneSidedBranchDomain T a
      · rw [branchWeight_of_mem hdom, branchWeight_of_mem hdom]
        set y := oneSidedInverseBranch T a x
        have hexp_val :
            ContinuousLinearMap.mul ℝ (OneSidedHolder ρ T) (NormedSpace.exp (A p))
              (h p) y = Real.exp (p.1 * φ y + p.2 * ψ y) * h p y := by
          change (NormedSpace.exp (A p) * h p) y = _
          rw [OneSidedHolder.mul_apply, OneSidedHolder.exp_apply]
          simp [A, φObs, ψObs]
        rw [hexp_val, ← mul_assoc, ← Real.exp_add]
        congr 2
      · rw [branchWeight_of_notMem hdom, branchWeight_of_notMem hdom, zero_mul, zero_mul]
    exact sftTopologicalPressure_eq_log_of_pos_eigenfunc hρ1 hne hlam_pos
      ((h p).isOneSidedHolder hρ0) hpos heig'
  have hlog_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.log (lam p)) 0 := by
    have hlog_an_lam : AnalyticAt ℝ Real.log (lam 0) :=
      (Real.contDiffAt_log.mpr (by rw [hlam0]; exact hlam₀.ne')).analyticAt
    exact hlog_an_lam.comp hlam_an
  have hshift_an : AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ sftTopologicalPressure T ((t₀ + p.1) • φ + (q₀ + p.2) • ψ)) 0 :=
    hlog_an.congr hlog_eq.symm
  have hcomp : (fun p : ℝ × ℝ ↦ sftTopologicalPressure T (p.1 • φ + p.2 • ψ)) =
      fun p : ℝ × ℝ ↦
        sftTopologicalPressure T ((t₀ + (p.1 - t₀)) • φ + (q₀ + (p.2 - q₀)) • ψ) := by
    ext p; ring_nf
  rw [hcomp]
  have hsub_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (p.1 - t₀, p.2 - q₀)) (t₀, q₀) :=
    (analyticAt_fst.sub analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)
  have hshift_comp : AnalyticAt ℝ
      ((fun p : ℝ × ℝ ↦ sftTopologicalPressure T ((t₀ + p.1) • φ + (q₀ + p.2) • ψ)) ∘
        fun p : ℝ × ℝ ↦ (p.1 - t₀, p.2 - q₀)) (t₀, q₀) := by
    refine AnalyticAt.comp ?_ hsub_an
    change AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ sftTopologicalPressure T ((t₀ + p.1) • φ + (q₀ + p.2) • ψ))
      (t₀ - t₀, q₀ - q₀)
    rw [sub_self, sub_self]
    exact hshift_an
  simpa [Function.comp_def] using hshift_comp

/-- **Directional Real-Analyticity of One-Sided SFT Topological Pressure at `0`**:
`t ↦ sftTopologicalPressure T (η + t • ξ)` is real-analytic at `0`, with exact first derivative
`∫ x, ξ x ∂ν` where `ν` is the unique equilibrium Gibbs measure of `η`. -/
theorem analyticAt_and_hasDerivAt_sftTopologicalPressure_add_smul_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ)
    {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T) η ν = sftTopologicalPressure T η) :
    AnalyticAt ℝ (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) 0 ∧
      HasDerivAt (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) (∫ x, ξ x ∂ν) 0 := by
  have : Fact (0 < ρ) := ⟨hρ0⟩
  obtain ⟨lam₀, h₀, ν_m₀, ν₀, hlam₀, hh₀_pos, hν₀_prob, hν₀_mp, hν₀_fe, hν₀_eq, hL₀, hνh, hνL,
    hU_sum⟩ := ruelle_transferCLM_data hprim hρ1 hη
  have hν_unique : ν = ν₀ := by
    obtain ⟨ν₁, _, huniq⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hη
    exact (huniq ν ⟨inferInstance, hν, hν_fe⟩).trans
      (huniq ν₀ ⟨hν₀_prob, hν₀_mp, hν₀_fe⟩).symm
  subst hν_unique
  let ξObs : OneSidedHolder ρ T := OneSidedHolder.ofIsHolder hξ
  obtain ⟨h, lam, hh_an, hlam_an, hh0, hlam0, h_ev, hlog_an, hlog_d1, _, _⟩ :=
    exists_contDiffAt_simpleEigenvalue_mul_exp_greenKubo (ψ := ξObs) hlam₀ hL₀ hνh hνL hU_sum
  obtain ⟨c₀, hc₀, hh₀_ge⟩ :=
    exists_pos_le_of_isOneSidedHolder (h₀.isOneSidedHolder hρ0) hρ1 hh₀_pos
  have h_pos_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < h t x := by
    have htend : Tendsto h (𝓝 0) (𝓝 h₀) := hh0 ▸ hh_an.continuousAt.tendsto
    have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖h t - h₀‖ < c₀ / 2 := by
      simpa [dist_eq_norm] using htend.eventually (Metric.ball_mem_nhds h₀ (by positivity))
    filter_upwards [hball] with t ht x
    have hdiff : |h t x - h₀ x| ≤ ‖h t - h₀‖ := by
      simpa [OneSidedHolder.sub_apply] using OneSidedHolder.abs_apply_le_norm (h t - h₀) x
    linarith [abs_le.mp (hdiff.trans ht.le), hh₀_ge x]
  have hne : Nonempty (OneSidedMarkovSpace T) :=
    nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have hlog_eq : (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (lam t)) := by
    filter_upwards [h_ev, h_pos_ev] with t ⟨heig, _, hlam_pos⟩ hpos
    have heig' : ∀ x, sftTransferOp T (η + t • ξ) ⇑(h t) x = lam t * h t x := fun x ↦ by
      have hx := congrArg (fun u : OneSidedHolder ρ T ↦ u x) heig
      rw [sftTransferCLM_apply, OneSidedHolder.coe_ofIsHolder, OneSidedHolder.smul_apply] at hx
      rw [← hx, sftTransferOp_apply, sftTransferOp_apply,
        sftBranchTransferOp_def, sftBranchTransferOp_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hdom : x ∈ oneSidedBranchDomain T a
      · rw [branchWeight_of_mem hdom, branchWeight_of_mem hdom]
        set y := oneSidedInverseBranch T a x
        have hexp_val : (NormedSpace.exp (t • ξObs) * h t) y =
            Real.exp (t * ξ y) * h t y := by
          rw [OneSidedHolder.mul_apply, OneSidedHolder.exp_smul_apply]
          rfl
        rw [hexp_val, ← mul_assoc, ← Real.exp_add]
        rfl
      · rw [branchWeight_of_notMem hdom, branchWeight_of_notMem hdom, zero_mul, zero_mul]
    exact sftTopologicalPressure_eq_log_of_pos_eigenfunc hρ1 hne hlam_pos
      ((h t).isOneSidedHolder hρ0) hpos heig'
  have han : AnalyticAt ℝ (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) 0 :=
    hlog_an.congr hlog_eq.symm
  have hd : HasDerivAt (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ))
      (∫ x, ξ x ∂ν) 0 := by
    have hderiv : deriv (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) 0 =
        ∫ x, ξ x ∂ν := by
      rw [hlog_eq.deriv_eq, hlog_d1, hν₀_eq ξObs]
      simp only [ξObs, OneSidedHolder.ofIsHolder_apply]
    rw [← hderiv]
    exact han.differentiableAt.hasDerivAt
  exact ⟨han, hd⟩

/-- Directional real-analyticity of `t ↦ sftTopologicalPressure T (η + t • ξ)` at any `t₀ : ℝ`. -/
theorem analyticAt_sftTopologicalPressure_add_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ)
    (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) t₀ := by
  have hcomp : (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) =
      fun t ↦ sftTopologicalPressure T ((η + t₀ • ξ) + (t - t₀) • ξ) := by
    ext t; simp [sub_smul, add_assoc, add_sub_cancel]
  have hη' : IsOneSidedHolder ρ (η + t₀ • ξ) := hη.add (hξ.smul t₀)
  obtain ⟨ν, ⟨_, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hη'
  have han0 :=
    (analyticAt_and_hasDerivAt_sftTopologicalPressure_add_smul_zero
      hprim hρ0 hρ1 hη' hξ hν_mp hν_fe).1
  rw [hcomp]
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ t - t₀) t₀ := analyticAt_id.sub analyticAt_const
  have han0_comp : AnalyticAt ℝ
      ((fun s : ℝ ↦ sftTopologicalPressure T ((η + t₀ • ξ) + s • ξ)) ∘ fun t : ℝ ↦ t - t₀)
      t₀ := by
    refine AnalyticAt.comp ?_ hsub
    simpa using han0
  simpa [Function.comp_def] using han0_comp

/-- Exact first-derivative formula `HasDerivAt` at `0` for
`t ↦ sftTopologicalPressure T (η + t • ξ)`. -/
theorem hasDerivAt_sftTopologicalPressure_add_smul_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ)
    {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T) η ν = sftTopologicalPressure T η) :
    HasDerivAt (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) (∫ x, ξ x ∂ν) 0 :=
  (analyticAt_and_hasDerivAt_sftTopologicalPressure_add_smul_zero
    hprim hρ0 hρ1 hη hξ hν hν_fe).2

/-- Exact `deriv` at `0` of `t ↦ sftTopologicalPressure T (η + t • ξ)` equals the equilibrium
expectation `∫ x, ξ x ∂ν`. -/
theorem deriv_sftTopologicalPressure_add_smul_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ)
    {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T) η ν = sftTopologicalPressure T η) :
    deriv (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) 0 = ∫ x, ξ x ∂ν :=
  (hasDerivAt_sftTopologicalPressure_add_smul_zero hprim hρ0 hρ1 hη hξ hν hν_fe).deriv

/-- Exact `HasDerivAt` at any `t₀ : ℝ` for `t ↦ sftTopologicalPressure T (η + t • ξ)` in terms
of the unique equilibrium measure `ν` of `η + t₀ • ξ`. -/
theorem hasDerivAt_sftTopologicalPressure_add_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ)
    {t₀ : ℝ} {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T) (η + t₀ • ξ) ν =
      sftTopologicalPressure T (η + t₀ • ξ)) :
    HasDerivAt (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) (∫ x, ξ x ∂ν) t₀ := by
  have hη' : IsOneSidedHolder ρ (η + t₀ • ξ) := hη.add (hξ.smul t₀)
  have hd0 := hasDerivAt_sftTopologicalPressure_add_smul_zero hprim hρ0 hρ1 hη' hξ hν hν_fe
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hcomp := hd0.comp_of_eq t₀ hsub (sub_self t₀).symm
  simpa [Function.comp_def, mul_one, sub_smul, add_assoc, add_sub_cancel] using hcomp

/-- Convex combination inequality for `sftTopologicalPressure` on one-sided `ρ`-Hölder potentials
over primitive SFTs. -/
theorem sftTopologicalPressure_convex_combo
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ₁ ψ₂ : OneSidedMarkovSpace T → ℝ} (hψ₁ : IsOneSidedHolder ρ ψ₁) (hψ₂ : IsOneSidedHolder ρ ψ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sftTopologicalPressure T (a • ψ₁ + b • ψ₂) ≤
      a * sftTopologicalPressure T ψ₁ + b * sftTopologicalPressure T ψ₂ := by
  have hψ : IsOneSidedHolder ρ (a • ψ₁ + b • ψ₂) := (hψ₁.smul a).add (hψ₂.smul b)
  obtain ⟨ν, ⟨_, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ
  rw [← hν_fe, measureFreeEnergy_def]
  have hint1 : Integrable ψ₁ ν := hψ₁.integrable hρ1 ν
  have hint2 : Integrable ψ₂ ν := hψ₂.integrable hρ1 ν
  have hlin : ∫ x, (a • ψ₁ + b • ψ₂) x ∂ν = a * ∫ x, ψ₁ x ∂ν + b * ∫ x, ψ₂ x ∂ν := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul,
      integral_const_mul]
  have hfe1 := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim hρ0 hρ1 hψ₁ hν_mp
  have hfe2 := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim hρ0 hρ1 hψ₂ hν_mp
  rw [measureFreeEnergy_def] at hfe1 hfe2
  rw [hlin]
  set H := (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal
  have hH : H = a * H + b * H := by
    calc H = 1 * H := (one_mul H).symm
      _ = (a + b) * H := by rw [hab]
      _ = a * H + b * H := add_mul a b H
  calc H + (a * ∫ x, ψ₁ x ∂ν + b * ∫ x, ψ₂ x ∂ν)
      = a * (H + ∫ x, ψ₁ x ∂ν) + b * (H + ∫ x, ψ₂ x ∂ν) := by
          conv_lhs => rw [hH]
          ring
    _ ≤ a * sftTopologicalPressure T ψ₁ + b * sftTopologicalPressure T ψ₂ := by
          gcongr

/-- Joint convexity of `(t, q) ↦ sftTopologicalPressure T (t • φ + q • ψ)` on `ℝ × ℝ`. -/
theorem convexOn_sftTopologicalPressure
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ sftTopologicalPressure T (p.1 • φ + p.2 • ψ)) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨t₁, q₁⟩ _ ⟨t₂, q₂⟩ _ a b ha hb hab
  have hlin : (a • (t₁, q₁) + b • (t₂, q₂)).1 • φ + (a • (t₁, q₁) + b • (t₂, q₂)).2 • ψ =
      a • (t₁ • φ + q₁ • ψ) + b • (t₂ • φ + q₂ • ψ) := by
    ext x
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only
  rw [hlin]
  exact sftTopologicalPressure_convex_combo hprim hρ0 hρ1 ((hφ.smul t₁).add (hψ.smul q₁))
    ((hφ.smul t₂).add (hψ.smul q₂)) ha hb hab

/-- Directional convexity of `t ↦ sftTopologicalPressure T (η + t • ξ)` on `ℝ`. -/
theorem convexOn_sftTopologicalPressure_add_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η ξ : OneSidedMarkovSpace T → ℝ} (hη : IsOneSidedHolder ρ η) (hξ : IsOneSidedHolder ρ ξ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ξ)) := by
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ a b ha hb hab
  have hlin : η + (a * t₁ + b * t₂) • ξ = a • (η + t₁ • ξ) + b • (η + t₂ • ξ) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc η x + (a * t₁ + b * t₂) * ξ x
        = (a + b) * η x + (a * t₁ + b * t₂) * ξ x := by rw [hab, one_mul]
      _ = a * (η x + t₁ * ξ x) + b * (η x + t₂ * ξ x) := by ring
  simpa only [smul_eq_mul, hlin] using
    sftTopologicalPressure_convex_combo hprim hρ0 hρ1 (hη.add (hξ.smul t₁))
      (hη.add (hξ.smul t₂)) ha hb hab

end SymbolicPressureCalculus

end SFTPressureAnalyticity

end Dynamics
