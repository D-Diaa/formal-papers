module

public import PaperLib.Dynamics.SingularPerturbation.ScaleBanachContraction
public import PaperLib.Dynamics.SingularPerturbation.SlowlyVaryingDichotomy

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Second Resolvent Identity, Green Operator Smoothness, and Affine Scale Bootstrap

Smooth parameter dependence of nonautonomous hyperbolic Green's operators across two-sided
exponentially weighted Banach curve spaces `Dynamics.ExpWeightedMap`, together with affine
variational scale fixed-point regularity for Fenichel geometric singular perturbation theory:

1. **Weighted operator multiplication and second resolvent identity
   (`Dynamics.expWeightedApplyCLM`, `Dynamics.greenSecondResolvent_sub_eq`)**: continuous bilinear
   pointwise application across `η₁ + η₂ ≤ η'` and the nonautonomous second resolvent identity
   `G₂ ∘ castLE - castLE ∘ G₁ = G₂ ∘ mult(A₂ - A₁) ∘ G₁`.
2. **Lipschitz, Fréchet, and higher-order $C^k$ regularity of slowly-varying Green's operators
   (`Dynamics.norm_greenCast_sub_le`, `Dynamics.hasFDerivAt_greenCastCLM`,
   `Dynamics.contDiff_greenCastCLM`)**: operator-valued smoothness of
   `p ↦ (castLE h₁₂).comp (G_op p η₁ h₁)` up to order `k ≤ m` whenever
   `η₁ + 4 ^ (k + 1) * η_u ≤ η₂` along a $C^k$ slow curve family `u : P → ExpWeightedMap η_u Es`.
3. **Affine Banach-ladder smooth fixed-point bootstrap
   (`Dynamics.continuous_affineTwoStepFixedPoint`, `Dynamics.contDiff_affineRungFixedPoint`)**:
   continuity (`k = 0`) and $C^k$ (`1 ≤ k`) smoothness of fixed points of parameterized affine
   contractions `W ↦ B p + (A p).comp W` on operator ladders `P →L[ℝ] Y i`.
4. **Domain-authentic `[Nontrivial]` witnesses
   (`Dynamics.exists_nontrivial_contDiff_greenCastCLM_witness`,
   `Dynamics.not_continuousAt_sameWeight_greenCLM_of_nontrivial`)**: positive $C^m$ resolvent
   derivative witness and sharpness of weight shift (`η₁ < η₂`) when `η_u > 0`.

## Main declarations

* `Dynamics.expWeightedApplyCLM`, `Dynamics.expWeightedApplyCLM_apply`,
  `Dynamics.norm_expWeightedApplyCLM_le`, `Dynamics.greenSecondResolvent_sub_eq`.
* `Dynamics.norm_greenCast_sub_le`, `Dynamics.hasFDerivAt_greenCastCLM`,
  `Dynamics.contDiff_greenCastCLM`.
* `Dynamics.continuous_affineTwoStepFixedPoint`, `Dynamics.contDiff_affineRungFixedPoint`.
* `Dynamics.exists_nontrivial_contDiff_greenCastCLM_witness`,
  `Dynamics.not_continuousAt_sameWeight_greenCLM_of_nontrivial`.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-! ### Part 1: Pointwise weighted operator application and second resolvent identity -/

section SecondResolventIdentity

/-- Continuous bilinear operator sending `A : ExpWeightedMap η₁ (U →L[ℝ] W)` and
`u : ExpWeightedMap η₂ U` to the curve `t ↦ A t (u t)` in `ExpWeightedMap η' W` whenever
`η₁ + η₂ ≤ η'`. -/
noncomputable def expWeightedApplyCLM
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η') :
    ExpWeightedMap η₁ (U →L[ℝ] W) →L[ℝ] (ExpWeightedMap η₂ U →L[ℝ] ExpWeightedMap η' W) :=
  let hpt : ∀ (A : ExpWeightedMap η₁ (U →L[ℝ] W)) (u : ExpWeightedMap η₂ U) (t : ℝ),
      Real.exp (-η' * |t|) * ‖A t (u t)‖ ≤ ‖A‖ * ‖u‖ := fun A u t ↦ by
    have hexp_le : Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|)) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    calc Real.exp (-η' * |t|) * ‖A t (u t)‖
        ≤ Real.exp (-η' * |t|) * (‖A t‖ * ‖u t‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-η' * |t|) * ((Real.exp (η₁ * |t|) * ‖A‖) * (Real.exp (η₂ * |t|) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (A.norm_apply_le_exp_mul_norm t)
            (u.norm_apply_le_exp_mul_norm t) (norm_nonneg _) (by positivity)) (Real.exp_nonneg _)
      _ = (Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|))) * (‖A‖ * ‖u‖) := by
          ring
      _ ≤ 1 * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = ‖A‖ * ‖u‖ := one_mul _
  LinearMap.mkContinuous
    { toFun := fun A ↦ LinearMap.mkContinuous
        { toFun := fun u ↦ ExpWeightedMap.mkOfBound (fun t ↦ A t (u t))
            ((map_continuous A).clm_apply (map_continuous u)) (‖A‖ * ‖u‖) (hpt A u)
          map_add' := fun _ _ ↦ by
            ext t
            simp
          map_smul' := fun _ _ ↦ by
            ext t
            simp }
        ‖A‖ (fun u ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt A u))
      map_add' := fun _ _ ↦ by
        ext u t
        simp
      map_smul' := fun _ _ ↦ by
        ext u t
        simp }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦
        ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt A u))

/-- Pointwise evaluation of `Dynamics.expWeightedApplyCLM`. -/
@[simp]
theorem expWeightedApplyCLM_apply
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η')
    (A : ExpWeightedMap η₁ (U →L[ℝ] W)) (u : ExpWeightedMap η₂ U) (t : ℝ) :
    expWeightedApplyCLM hle A u t = A t (u t) := rfl

private lemma norm_expWeightedApplyCLM_apply_le
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η') (A : ExpWeightedMap η₁ (U →L[ℝ] W)) :
    ‖expWeightedApplyCLM hle A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦ ?_
  refine ExpWeightedMap.norm_le.2 fun t ↦ ?_
  rw [expWeightedApplyCLM_apply]
  have hexp_le : Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  calc Real.exp (-η' * |t|) * ‖A t (u t)‖
      ≤ Real.exp (-η' * |t|) * (‖A t‖ * ‖u t‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-η' * |t|) * ((Real.exp (η₁ * |t|) * ‖A‖) * (Real.exp (η₂ * |t|) * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (A.norm_apply_le_exp_mul_norm t)
          (u.norm_apply_le_exp_mul_norm t) (norm_nonneg _) (by positivity)) (Real.exp_nonneg _)
    _ = (Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|))) * (‖A‖ * ‖u‖) := by
        ring
    _ ≤ 1 * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = ‖A‖ * ‖u‖ := one_mul _

/-- Operator norm bound `‖expWeightedApplyCLM hle‖ ≤ 1`. -/
theorem norm_expWeightedApplyCLM_le
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η') :
    ‖expWeightedApplyCLM (U := U) (W := W) hle‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦
    (norm_expWeightedApplyCLM_apply_le hle A).trans_eq (one_mul ‖A‖).symm

/-- **Nonautonomous second resolvent identity on `ExpWeightedMap`**: if `G₁` solves
`z' = A₁ z + ξ` on `C_{η₁}` and `G₂` uniquely solves `z' = A₂ z + ξ` on `C_{η₂}` with
`ΔA τ = A₂ τ - A₁ τ` in `C_{η_d}` (`η_d + η₁ ≤ η₂`), then
`G₂ ∘ castLE - castLE ∘ G₁ = G₂ ∘ mult(ΔA) ∘ G₁`. -/
theorem greenSecondResolvent_sub_eq
    {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    {A₁ A₂ : ℝ → (Ef →L[ℝ] Ef)}
    {η_d η₁ η₂ : ℝ} (h₁₂ : η₁ ≤ η₂) (hle : η_d + η₁ ≤ η₂)
    (ΔA : ExpWeightedMap η_d (Ef →L[ℝ] Ef)) (hΔA : ∀ τ : ℝ, ΔA τ = A₂ τ - A₁ τ)
    {G₁ : ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₁ Ef}
    {G₂ : ExpWeightedMap η₂ Ef →L[ℝ] ExpWeightedMap η₂ Ef}
    (hG₁ : ∀ ξ : ExpWeightedMap η₁ Ef, ∀ τ : ℝ, HasDerivAt (G₁ ξ) (A₁ τ (G₁ ξ τ) + ξ τ) τ)
    (hG₂_uniq : ∀ z ξ : ExpWeightedMap η₂ Ef,
      (∀ τ : ℝ, HasDerivAt z (A₂ τ (z τ) + ξ τ) τ) ↔ z = G₂ ξ) :
    G₂.comp (ExpWeightedMap.castLE h₁₂) - (ExpWeightedMap.castLE h₁₂).comp G₁ =
      G₂.comp ((expWeightedApplyCLM hle ΔA).comp G₁) := by
  have hG₂_deriv : ∀ ζ : ExpWeightedMap η₂ Ef, ∀ τ : ℝ,
      HasDerivAt (G₂ ζ) (A₂ τ (G₂ ζ τ) + ζ τ) τ :=
    fun ζ ↦ (hG₂_uniq (G₂ ζ) ζ).mpr rfl
  ext ξ τ
  let z₁ : ExpWeightedMap η₁ Ef := G₁ ξ
  let z₂ : ExpWeightedMap η₂ Ef := G₂ (ExpWeightedMap.castLE h₁₂ ξ)
  let w : ExpWeightedMap η₂ Ef := z₂ - ExpWeightedMap.castLE h₁₂ z₁
  let rhs : ExpWeightedMap η₂ Ef := expWeightedApplyCLM hle ΔA z₁
  have hw_eq : w = G₂ rhs := (hG₂_uniq w rhs).mp fun s ↦ by
    refine ((hG₂_deriv (ExpWeightedMap.castLE h₁₂ ξ) s).sub (hG₁ ξ s)).congr_deriv ?_
    simp only [w, rhs, z₁, z₂, ExpWeightedMap.sub_apply, ExpWeightedMap.castLE_apply,
      expWeightedApplyCLM_apply, hΔA s, FunLike.coe_sub, Pi.sub_apply, map_sub]
    abel
  have hpt := congrArg (fun γ : ExpWeightedMap η₂ Ef ↦ γ τ) hw_eq
  simpa only [w, rhs, z₁, z₂, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply] using hpt

end SecondResolventIdentity

/-! ### Part 2: Lipschitz, Fréchet, and $C^k$ regularity of parameter-dependent Green's operators -/

section GreenSmoothness

private lemma hasFDerivAt_clm_apply_of_eq_zero
    {P E₁ E₂ F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {Φ₁ : P → E₁} {Φ₂ : P → E₂} {p₀ : P}
    (hΦ₁ : ContinuousAt Φ₁ p₀) (hΦ₂0 : Φ₂ p₀ = 0)
    {D₂ : P →L[ℝ] E₂} (hΦ₂ : HasFDerivAt Φ₂ D₂ p₀) :
    HasFDerivAt (fun p ↦ B (Φ₁ p) (Φ₂ p)) ((B (Φ₁ p₀)).comp D₂) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 : B (Φ₁ p₀) (Φ₂ p₀) = 0 := by simp [hΦ₂0]
  have hshift_cont : ContinuousAt (fun dp : P ↦ p₀ + dp) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hΦ₁_shift : ContinuousAt (fun dp : P ↦ Φ₁ (p₀ + dp)) 0 := by
    have hcomp : ContinuousAt (Φ₁ ∘ fun dp : P ↦ p₀ + dp) 0 :=
      ContinuousAt.comp (by simpa using hΦ₁) hshift_cont
    exact hcomp
  let rem₂ : P → E₂ := fun dp ↦ Φ₂ (p₀ + dp) - Φ₂ p₀ - D₂ dp
  have hrem₂_o : rem₂ =o[𝓝 0] (fun dp : P ↦ dp) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.1 hΦ₂
  have hB₁_O : (fun dp : P ↦ B (Φ₁ (p₀ + dp))) =O[𝓝 0] (fun _ : P ↦ (1 : ℝ)) := by
    have hcontB : ContinuousAt (fun dp : P ↦ B (Φ₁ (p₀ + dp))) 0 :=
      B.continuous.continuousAt.comp hΦ₁_shift
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcontB 1 zero_lt_one
    refine Asymptotics.isBigO_iff.2 ⟨‖B (Φ₁ p₀)‖ + 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with dp hdp
    have hd := hball hdp
    rw [add_zero, dist_eq_norm] at hd
    have htr := norm_add_le (B (Φ₁ p₀)) (B (Φ₁ (p₀ + dp)) - B (Φ₁ p₀))
    rw [add_sub_cancel] at htr
    rw [norm_one, mul_one]
    linarith
  have hterm₁ : (fun dp : P ↦ B (Φ₁ (p₀ + dp)) (rem₂ dp)) =o[𝓝 0] (fun dp : P ↦ dp) := by
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    obtain ⟨C, hC_pos, hC_with⟩ := hB₁_O.exists_pos
    have hrem_ev := Asymptotics.isLittleO_iff.1 hrem₂_o (div_pos hε hC_pos)
    filter_upwards [hC_with.bound, hrem_ev] with dp hCdp hrdp
    rw [norm_one, mul_one] at hCdp
    calc ‖B (Φ₁ (p₀ + dp)) (rem₂ dp)‖
        ≤ ‖B (Φ₁ (p₀ + dp))‖ * ‖rem₂ dp‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ((ε / C) * ‖dp‖) :=
          mul_le_mul hCdp hrdp (norm_nonneg _) hC_pos.le
      _ = ε * ‖dp‖ := by field_simp [hC_pos.ne']
  have hdiff₁_o : (fun dp : P ↦ B (Φ₁ (p₀ + dp) - Φ₁ p₀)) =o[𝓝 0] (fun _ : P ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have hcont_sub : ContinuousAt (fun dp : P ↦ B (Φ₁ (p₀ + dp) - Φ₁ p₀)) 0 :=
      B.continuous.continuousAt.comp (hΦ₁_shift.sub continuousAt_const)
    simpa using hcont_sub.tendsto
  have hterm₂ : (fun dp : P ↦ B (Φ₁ (p₀ + dp) - Φ₁ p₀) (D₂ dp)) =o[𝓝 0] (fun dp : P ↦ dp) := by
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    have hD_pos : 0 < ‖D₂‖ + 1 := by positivity
    have hdiff_ev := Asymptotics.isLittleO_iff.1 hdiff₁_o (div_pos hε hD_pos)
    filter_upwards [hdiff_ev] with dp hdp
    rw [norm_one, mul_one] at hdp
    have hD_le : ‖D₂ dp‖ ≤ (‖D₂‖ + 1) * ‖dp‖ :=
      (D₂.le_opNorm dp).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg dp))
    calc ‖B (Φ₁ (p₀ + dp) - Φ₁ p₀) (D₂ dp)‖
        ≤ ‖B (Φ₁ (p₀ + dp) - Φ₁ p₀)‖ * ‖D₂ dp‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε / (‖D₂‖ + 1)) * ((‖D₂‖ + 1) * ‖dp‖) :=
          mul_le_mul hdp hD_le (norm_nonneg _) (by positivity)
      _ = ε * ‖dp‖ := by field_simp [hD_pos.ne']
  refine (hterm₁.add hterm₂).congr' (Filter.Eventually.of_forall fun dp ↦ ?_) EventuallyEq.rfl
  dsimp only [rem₂]
  simp only [hΦ₂0, sub_zero, map_sub, map_zero, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- **Lipschitz continuity of weight-shifted Green's operators in the slow trajectory**: if
`L` is $C^1$ with `‖fderiv ℝ L y‖ ≤ C_L` and `η_u + η₁ ≤ η₂`, then
`‖castLE ∘ G_op p' η₁ - castLE ∘ G_op p η₁‖ ≤ M_K^2 * C_L * ‖u p' - u p‖`. -/
theorem norm_greenCast_sub_le
    {P Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {L : Es → (Ef →L[ℝ] Ef)} (hL_c1 : ContDiff ℝ 1 L)
    {C_L : ℝ} (hCL : 0 ≤ C_L) (hL_lip : ∀ y : Es, ‖fderiv ℝ L y‖ ≤ C_L)
    {α₀ M_K η_u : ℝ} (hMK : 0 ≤ M_K) (_hη_u : 0 ≤ η_u)
    {u : P → ExpWeightedMap η_u Es}
    {G_op : P → ∀ (η : ℝ), η ∈ Icc 0 α₀ → (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef)}
    (hG_norm : ∀ p η hη, ‖G_op p η hη‖ ≤ M_K)
    (hG_deriv : ∀ p η hη (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      HasDerivAt (G_op p η hη ξ) (L (u p τ) (G_op p η hη ξ τ) + ξ τ) τ)
    (hG_uniq : ∀ p η hη (z ξ : ExpWeightedMap η Ef),
      (∀ τ : ℝ, HasDerivAt z (L (u p τ) (z τ) + ξ τ) τ) ↔ z = G_op p η hη ξ)
    {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁₂ : η₁ ≤ η₂)
    (hle : η_u + η₁ ≤ η₂) (p p' : P) :
    ‖(ExpWeightedMap.castLE h₁₂).comp (G_op p' η₁ h₁) -
        (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)‖ ≤
      (M_K * M_K * C_L) * ‖u p' - u p‖ := by
  have hΔ_bd : ∀ τ : ℝ, Real.exp (-η_u * |τ|) * ‖L (u p' τ) - L (u p τ)‖ ≤
      C_L * ‖u p' - u p‖ := fun τ ↦ by
    have hd : ‖L (u p' τ) - L (u p τ)‖ ≤ C_L * ‖(u p' - u p) τ‖ := by
      simpa only [ExpWeightedMap.sub_apply] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ hL_c1.differentiable one_ne_zero y)
          (fun y _ ↦ hL_lip y) (mem_univ (u p τ)) (mem_univ (u p' τ))
    calc Real.exp (-η_u * |τ|) * ‖L (u p' τ) - L (u p τ)‖
        ≤ Real.exp (-η_u * |τ|) * (C_L * ‖(u p' - u p) τ‖) :=
          mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
      _ = C_L * (Real.exp (-η_u * |τ|) * ‖(u p' - u p) τ‖) := by ring
      _ ≤ C_L * ‖u p' - u p‖ :=
          mul_le_mul_of_nonneg_left ((u p' - u p).exp_neg_mul_norm_apply_le τ) hCL
  let ΔA : ExpWeightedMap η_u (Ef →L[ℝ] Ef) :=
    ExpWeightedMap.mkOfBound (fun τ ↦ L (u p' τ) - L (u p τ))
      ((hL_c1.continuous.comp (map_continuous (u p'))).sub
        (hL_c1.continuous.comp (map_continuous (u p))))
      (C_L * ‖u p' - u p‖) hΔ_bd
  have hΔA_norm : ‖ΔA‖ ≤ C_L * ‖u p' - u p‖ := ExpWeightedMap.norm_mkOfBound_le _ _ _ hΔ_bd
  have hcast_p' : (ExpWeightedMap.castLE h₁₂).comp (G_op p' η₁ h₁) =
      (G_op p' η₂ h₂).comp (ExpWeightedMap.castLE h₁₂) := by
    ext ξ τ
    exact congrArg (fun γ : ExpWeightedMap η₂ Ef ↦ γ τ)
      (castLE_eq_of_hasDerivAt_expWeighted h₁₂ (hG_deriv p' η₁ h₁) (hG_uniq p' η₂ h₂) ξ)
  have hres := greenSecondResolvent_sub_eq h₁₂ hle ΔA (fun _ ↦ rfl)
    (hG_deriv p η₁ h₁) (hG_uniq p' η₂ h₂)
  rw [hcast_p', hres]
  have hmid_norm : ‖(expWeightedApplyCLM hle ΔA).comp (G_op p η₁ h₁)‖ ≤
      (C_L * ‖u p' - u p‖) * M_K := by
    have happly_norm : ‖expWeightedApplyCLM hle ΔA‖ ≤ C_L * ‖u p' - u p‖ :=
      (norm_expWeightedApplyCLM_apply_le hle ΔA).trans hΔA_norm
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul happly_norm (hG_norm p η₁ h₁) (norm_nonneg _) (by positivity))
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hG_norm p' η₂ h₂) hmid_norm (norm_nonneg _) hMK)).trans_eq (by ring)

/-- **Fréchet differentiability of weight-shifted Green's operators**: when `0 < η_u`,
`η₁ + 4 * η_u ≤ η₂`, `L` is $C^1$ with bounded uniformly continuous derivative, and
`HasFDerivAt u Du₀ p₀`, the map `p ↦ (castLE h₁₂).comp (G_op p η₁ h₁)` is Fréchet differentiable
at `p₀` with derivative `dp ↦ ξ ↦ G_op p₀ η₂ h₂ (τ ↦ dL(u p₀ τ)[Du₀ dp τ](G_op p₀ η₁ h₁ ξ τ))`.
-/
theorem hasFDerivAt_greenCastCLM
    {P Ef Es : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {L : Es → (Ef →L[ℝ] Ef)} (hL_c1 : ContDiff ℝ 1 L)
    (hDL_bdd_uc : (∃ M ≥ 0, ∀ y : Es, ‖iteratedFDeriv ℝ 1 L y‖ ≤ M) ∧
      UniformContinuous (iteratedFDeriv ℝ 1 L))
    {α₀ M_K η_u : ℝ} (hMK : 0 ≤ M_K) (hη_u : 0 < η_u)
    {u : P → ExpWeightedMap η_u Es} {p₀ : P} {Du₀ : P →L[ℝ] ExpWeightedMap η_u Es}
    (hu_fderiv : HasFDerivAt u Du₀ p₀)
    {G_op : P → ∀ (η : ℝ), η ∈ Icc 0 α₀ → (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef)}
    (hG_norm : ∀ p η hη, ‖G_op p η hη‖ ≤ M_K)
    (hG_deriv : ∀ p η hη (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      HasDerivAt (G_op p η hη ξ) (L (u p τ) (G_op p η hη ξ τ) + ξ τ) τ)
    (hG_uniq : ∀ p η hη (z ξ : ExpWeightedMap η Ef),
      (∀ τ : ℝ, HasDerivAt z (L (u p τ) (z τ) + ξ τ) τ) ↔ z = G_op p η hη ξ)
    {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁₂ : η₁ ≤ η₂)
    (hgap : η₁ + 4 * η_u ≤ η₂) :
    ∃ D_G : P →L[ℝ] (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₂ Ef),
      HasFDerivAt
        (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)) D_G p₀ ∧
      ∀ (dp : P) (ξ : ExpWeightedMap η₁ Ef) (w : ExpWeightedMap η₂ Ef),
        (∀ τ : ℝ, w τ = fderiv ℝ L (u p₀ τ) (Du₀ dp τ) (G_op p₀ η₁ h₁ ξ τ)) →
        D_G dp ξ = G_op p₀ η₂ h₂ w := by
  obtain ⟨⟨C_L, hCL, hCL_iter⟩, huc_L⟩ := hDL_bdd_uc
  have hL_lip : ∀ y : Es, ‖fderiv ℝ L y‖ ≤ C_L := fun y ↦ by
    simpa [norm_iteratedFDeriv_one] using hCL_iter y
  let sndCLM : (Unit × Es) →L[ℝ] Es := ContinuousLinearMap.snd ℝ Unit Es
  have hsnd_norm : ‖sndCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
      rw [one_mul]
      exact norm_snd_le q
  let F_L : Unit × Es → (Ef →L[ℝ] Ef) := L ∘ sndCLM
  have hFL_c1 : ContDiff ℝ 1 F_L := hL_c1.comp sndCLM.contDiff
  have hFL_iter_eq : ∀ q : Unit × Es, iteratedFDeriv ℝ 1 F_L q =
      (iteratedFDeriv ℝ 1 L q.2).compContinuousLinearMap fun _ ↦ sndCLM := fun q ↦ by
    dsimp only [F_L]
    exact sndCLM.iteratedFDeriv_comp_right hL_c1 q (i := 1) le_rfl
  have hFL_bdd_uc : (∃ M ≥ 0, ∀ q : Unit × Es, ‖iteratedFDeriv ℝ 1 F_L q‖ ≤ M) ∧
      UniformContinuous (iteratedFDeriv ℝ 1 F_L) := by
    refine ⟨⟨C_L, hCL, fun q ↦ ?_⟩, ?_⟩
    · rw [hFL_iter_eq q]
      calc ‖(iteratedFDeriv ℝ 1 L q.2).compContinuousLinearMap fun _ ↦ sndCLM‖
          ≤ ‖iteratedFDeriv ℝ 1 L q.2‖ * ∏ _ : Fin 1, ‖sndCLM‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ C_L * 1 := by
            rw [Finset.univ_unique, Finset.prod_singleton]
            exact mul_le_mul (hCL_iter q.2) hsnd_norm (norm_nonneg _) hCL
        _ = C_L := mul_one C_L
    · rw [Metric.uniformContinuous_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.uniformContinuous_iff.1 huc_L ε hε
      refine ⟨δ, hδ, fun {q₁ q₂} hq ↦ ?_⟩
      have hq2 : dist q₁.2 q₂.2 < δ := by
        calc dist q₁.2 q₂.2 = ‖(q₁ - q₂).2‖ := dist_eq_norm q₁.2 q₂.2
          _ ≤ ‖q₁ - q₂‖ := norm_snd_le (q₁ - q₂)
          _ < δ := by simpa [dist_eq_norm] using hq
      rw [dist_eq_norm, hFL_iter_eq q₁, hFL_iter_eq q₂]
      have hsub_cm : ((iteratedFDeriv ℝ 1 L q₁.2).compContinuousLinearMap fun _ ↦ sndCLM) -
          ((iteratedFDeriv ℝ 1 L q₂.2).compContinuousLinearMap fun _ ↦ sndCLM) =
          (iteratedFDeriv ℝ 1 L q₁.2 - iteratedFDeriv ℝ 1 L q₂.2).compContinuousLinearMap
            fun _ ↦ sndCLM := by
        ext m
        rfl
      rw [hsub_cm]
      calc ‖(iteratedFDeriv ℝ 1 L q₁.2 - iteratedFDeriv ℝ 1 L q₂.2).compContinuousLinearMap
              fun _ ↦ sndCLM‖
          ≤ ‖iteratedFDeriv ℝ 1 L q₁.2 - iteratedFDeriv ℝ 1 L q₂.2‖ * ∏ _ : Fin 1, ‖sndCLM‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ 1 L q₁.2 - iteratedFDeriv ℝ 1 L q₂.2‖ * 1 := by
            rw [Finset.univ_unique, Finset.prod_singleton]
            exact mul_le_mul_of_nonneg_left hsnd_norm (norm_nonneg _)
        _ < ε := by
            rw [mul_one, ← dist_eq_norm]
            exact hball hq2
  have hFL_growth := exists_linearGrowth_of_contDiff_one_bdd hFL_c1 hFL_bdd_uc.1
  have hFL_x : ∀ (u_unit : Unit) (y : Es), ‖fderiv ℝ (fun y' ↦ F_L (u_unit, y')) y‖ ≤ C_L :=
    fun _ y ↦ hL_lip y
  let η_d : ℝ := 2 * η_u
  let η_mid : ℝ := η₁ + 2 * η_u
  have hη_d_lt : η_u < η_d := by linarith
  have h_mid_mem : η_mid ∈ Icc 0 α₀ := ⟨by linarith [h₁.1], by linarith [h₂.2]⟩
  have h_mid_2 : η_mid ≤ η₂ := by linarith
  have h_mid_gap : η_u + η_mid ≤ η₂ := by linarith
  have h_d_1_mid : η_d + η₁ ≤ η_mid := by linarith
  obtain ⟨D_nem, hD_nem, hD_nem_pt, _⟩ := hasFDerivAt_expWeightedSuperposition
    hFL_c1 hFL_bdd_uc hFL_growth hCL hFL_x hη_u.le hη_d_lt ((), u p₀)
  let nem_u : P → ExpWeightedMap η_d (Ef →L[ℝ] Ef) := fun p ↦
    nemytskiiExpWeighted F_L hFL_c1.continuous hFL_growth hη_u.le hη_d_lt.le ((), u p)
  let Φ₂ : P → ExpWeightedMap η_d (Ef →L[ℝ] Ef) := fun p ↦ nem_u p - nem_u p₀
  let D₂ : P →L[ℝ] ExpWeightedMap η_d (Ef →L[ℝ] Ef) :=
    D_nem.comp ((ContinuousLinearMap.inr ℝ Unit (ExpWeightedMap η_u Es)).comp Du₀)
  have hΦ₂_fderiv : HasFDerivAt Φ₂ D₂ p₀ := by
    have hpair : HasFDerivAt (fun p : P ↦ ((), u p))
        ((ContinuousLinearMap.inr ℝ Unit (ExpWeightedMap η_u Es)).comp Du₀) p₀ :=
      (hasFDerivAt_const () p₀).prodMk hu_fderiv
    exact (hD_nem.comp p₀ hpair).sub_const (nem_u p₀)
  have hD₂_pt : ∀ (dp : P) (τ : ℝ), D₂ dp τ = fderiv ℝ L (u p₀ τ) (Du₀ dp τ) := fun dp τ ↦ by
    dsimp only [D₂]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, hD_nem_pt (0, Du₀ dp) τ]
    have hcomp : HasFDerivAt F_L ((fderiv ℝ L (u p₀ τ)).comp sndCLM) ((), u p₀ τ) :=
      (hL_c1.differentiable one_ne_zero (u p₀ τ)).hasFDerivAt.comp ((), u p₀ τ) sndCLM.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  let Φ₁ : P → (ExpWeightedMap η_mid Ef →L[ℝ] ExpWeightedMap η₂ Ef) := fun p ↦
    (ExpWeightedMap.castLE h_mid_2).comp (G_op p η_mid h_mid_mem)
  have hΦ₁_contAt : ContinuousAt Φ₁ p₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K_lip : ℝ := M_K * M_K * C_L + 1
    have hK_pos : 0 < K_lip := by positivity
    obtain ⟨δ, hδ, hu_ball⟩ := Metric.continuousAt_iff.1 hu_fderiv.continuousAt
      (ε / K_lip) (div_pos hε hK_pos)
    refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
    have hle := norm_greenCast_sub_le hL_c1 hCL hL_lip hMK hη_u.le
      hG_norm hG_deriv hG_uniq h_mid_mem h₂ h_mid_2 h_mid_gap p₀ p
    have hu_lt : ‖u p - u p₀‖ < ε / K_lip := by simpa [dist_eq_norm] using hu_ball hp
    rw [dist_eq_norm]
    calc ‖Φ₁ p - Φ₁ p₀‖ ≤ (M_K * M_K * C_L) * ‖u p - u p₀‖ := hle
      _ ≤ K_lip * ‖u p - u p₀‖ :=
          mul_le_mul_of_nonneg_right (by
            dsimp [K_lip]
            linarith) (norm_nonneg _)
      _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hu_lt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  let rightG₀ : ExpWeightedMap η_d (Ef →L[ℝ] Ef) →L[ℝ]
      (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_mid Ef) :=
    ((ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ Ef) (ExpWeightedMap η₁ Ef)
      (ExpWeightedMap η_mid Ef)).flip (G_op p₀ η₁ h₁)).comp (expWeightedApplyCLM h_d_1_mid)
  let B_bilin : (ExpWeightedMap η_mid Ef →L[ℝ] ExpWeightedMap η₂ Ef) →L[ℝ]
      (ExpWeightedMap η_d (Ef →L[ℝ] Ef) →L[ℝ]
        (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₂ Ef)) :=
    LinearMap.mkContinuous
      { toFun := fun H ↦ (ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ Ef)
          (ExpWeightedMap η_mid Ef) (ExpWeightedMap η₂ Ef) H).comp rightG₀
        map_add' := fun _ _ ↦
          ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦
          ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      ‖rightG₀‖ (fun H ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δ ↦ ?_
        calc ‖H.comp (rightG₀ Δ)‖ ≤ ‖H‖ * ‖rightG₀ Δ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖H‖ * (‖rightG₀‖ * ‖Δ‖) :=
              mul_le_mul_of_nonneg_left (rightG₀.le_opNorm Δ) (norm_nonneg H)
          _ = ‖rightG₀‖ * ‖H‖ * ‖Δ‖ := by ring)
  have hprod_fderiv := hasFDerivAt_clm_apply_of_eq_zero B_bilin hΦ₁_contAt
    (sub_self (nem_u p₀)) hΦ₂_fderiv
  have hfun_eq : (fun p : P ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)) =
      fun p : P ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p₀ η₁ h₁) +
        B_bilin (Φ₁ p) (Φ₂ p) := by
    funext p
    have h₁_mid : η₁ ≤ η_mid := by linarith
    have hcast_mid : (ExpWeightedMap.castLE h₁_mid).comp (G_op p η₁ h₁) =
        (G_op p η_mid h_mid_mem).comp (ExpWeightedMap.castLE h₁_mid) := by
      ext ξ τ
      exact congrArg (fun γ : ExpWeightedMap η_mid Ef ↦ γ τ)
        (castLE_eq_of_hasDerivAt_expWeighted h₁_mid (hG_deriv p η₁ h₁)
          (hG_uniq p η_mid h_mid_mem) ξ)
    have hres_mid := greenSecondResolvent_sub_eq h₁_mid h_d_1_mid (Φ₂ p) (fun _ ↦ rfl)
      (hG_deriv p₀ η₁ h₁) (hG_uniq p η_mid h_mid_mem)
    ext ξ τ
    have hpt := congrArg (fun T : ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_mid Ef ↦
      ExpWeightedMap.castLE h_mid_2 (T ξ) τ) (hcast_mid.trans (eq_add_of_sub_eq hres_mid))
    simpa only [B_bilin, Φ₁, rightG₀, map_add, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ExpWeightedMap.castLE_apply, ExpWeightedMap.add_apply, add_comm] using hpt
  refine ⟨(B_bilin (Φ₁ p₀)).comp D₂, ?_, fun dp ξ w hw ↦ ?_⟩
  · rw [hfun_eq]
    simpa using hprod_fderiv.const_add ((ExpWeightedMap.castLE h₁₂).comp (G_op p₀ η₁ h₁))
  · let w_mid : ExpWeightedMap η_mid Ef := rightG₀ (D₂ dp) ξ
    have hcast_p₀ := castLE_eq_of_hasDerivAt_expWeighted h_mid_2
      (hG_deriv p₀ η_mid h_mid_mem) (hG_uniq p₀ η₂ h₂) w_mid
    have hw_eq : ExpWeightedMap.castLE h_mid_2 w_mid = w := by
      ext τ
      simpa only [w_mid, rightG₀, ExpWeightedMap.castLE_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        expWeightedApplyCLM_apply, hD₂_pt dp τ] using (hw τ).symm
    change Φ₁ p₀ w_mid = G_op p₀ η₂ h₂ w
    dsimp only [Φ₁]
    rw [ContinuousLinearMap.comp_apply, hcast_p₀, hw_eq]

private lemma add_three_le_two_mul_four_pow : ∀ j : ℕ, j + 3 ≤ 2 * 4 ^ (j + 1)
  | 0 => by omega
  | j + 1 => by
      have ih := add_three_le_two_mul_four_pow j
      have hpow : 4 ^ (j + 2) = 4 * 4 ^ (j + 1) := by ring
      omega

private lemma contDiff_greenCastCLM_aux
    {P Ef Es : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {L : Es → (Ef →L[ℝ] Ef)} {m : ℕ} (hm : 1 ≤ m)
    (hL : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) L)
    (hL_supp : ∃ R > 0, ∀ y : Es, R ≤ ‖y‖ → L y = 0)
    {α₀ M_K η_u : ℝ} (hMK : 0 ≤ M_K) (hη_u : 0 < η_u)
    {u : P → ExpWeightedMap η_u Es}
    {G_op : P → ∀ (η : ℝ), η ∈ Icc 0 α₀ → (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef)}
    (hG_norm : ∀ p η hη, ‖G_op p η hη‖ ≤ M_K)
    (hG_deriv : ∀ p η hη (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      HasDerivAt (G_op p η hη ξ) (L (u p τ) (G_op p η hη ξ τ) + ξ τ) τ)
    (hG_uniq : ∀ p η hη (z ξ : ExpWeightedMap η Ef),
      (∀ τ : ℝ, HasDerivAt z (L (u p τ) (z τ) + ξ τ) τ) ↔ z = G_op p η hη ξ) :
    ∀ (k : ℕ), k ≤ m → ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) u →
      ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (_h₂ : η₂ ∈ Icc 0 α₀) (h₁₂ : η₁ ≤ η₂),
        η₁ + (4 : ℝ) ^ (k + 1) * η_u ≤ η₂ →
        ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
          (fun p : P ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁))
  | 0, _, hu_cd, η₁, η₂, h₁, h₂, h₁₂, hgap => by
      have hL_c1 : ContDiff ℝ 1 L := hL.of_le (by exact_mod_cast hm)
      obtain ⟨⟨C_L, hCL, hL_lip⟩, _⟩ :=
        fderiv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hm hL hL_supp
      have hu_cont : Continuous u := hu_cd.continuous
      have hle : η_u + η₁ ≤ η₂ := by
        simp only [zero_add, pow_one] at hgap
        linarith
      refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun p₀ ↦ ?_)
      rw [Metric.continuousAt_iff]
      intro ε hε
      let K_lip : ℝ := M_K * M_K * C_L + 1
      have hK_pos : 0 < K_lip := by positivity
      obtain ⟨δ, hδ, hu_ball⟩ := Metric.continuousAt_iff.1 hu_cont.continuousAt
        (ε / K_lip) (div_pos hε hK_pos)
      refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
      have hsub := norm_greenCast_sub_le hL_c1 hCL hL_lip hMK hη_u.le
        hG_norm hG_deriv hG_uniq h₁ h₂ h₁₂ hle p₀ p
      have hu_lt : ‖u p - u p₀‖ < ε / K_lip := by simpa [dist_eq_norm] using hu_ball hp
      rw [dist_eq_norm]
      calc ‖(ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁) -
              (ExpWeightedMap.castLE h₁₂).comp (G_op p₀ η₁ h₁)‖
          ≤ (M_K * M_K * C_L) * ‖u p - u p₀‖ := hsub
        _ ≤ K_lip * ‖u p - u p₀‖ :=
            mul_le_mul_of_nonneg_right (by
              dsimp [K_lip]
              linarith) (norm_nonneg _)
        _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hu_lt hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  | j + 1, hjm, hu_cd, η₁, η₂, h₁, h₂, h₁₂, hgap => by
      have hL_c1 : ContDiff ℝ 1 L := hL.of_le (by exact_mod_cast hm)
      have hDL_bdd_uc :=
        iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hL hL_supp hm
      have hu_c1 : ContDiff ℝ 1 u :=
        hu_cd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
      have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
      have hDu_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (fderiv ℝ u) :=
        hu_cd.fderiv_right (m := (j : ℕ)) (by exact_mod_cast le_rfl)
      have hgap4 : η₁ + 4 * η_u ≤ η₂ := by
        have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1 + 1) := by
          have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (j + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using h1
        nlinarith
      let η_a : ℝ := η₁ + (4 : ℝ) ^ (j + 1) * η_u
      let η_b : ℝ := η₂ - (4 : ℝ) ^ (j + 1) * η_u
      let η_L : ℝ := ((j : ℝ) + 3 / 2) * η_u
      have hpow_eq : (4 : ℝ) ^ (j + 1 + 1) = 4 * (4 : ℝ) ^ (j + 1) := by ring
      have hba_diff : 2 * (4 : ℝ) ^ (j + 1) * η_u ≤ η_b - η_a := by
        dsimp only [η_a, η_b]
        nlinarith [hgap, hpow_eq]
      have hj3_le : ((j : ℝ) + 3) ≤ 2 * (4 : ℝ) ^ (j + 1) := by
        exact_mod_cast add_three_le_two_mul_four_pow j
      have h_ab_gap : (η_L + η_u) + η_a ≤ η_b := by
        have h1 : ((j : ℝ) + 3) * η_u ≤ 2 * (4 : ℝ) ^ (j + 1) * η_u :=
          mul_le_mul_of_nonneg_right hj3_le hη_u.le
        dsimp only [η_L]
        linarith
      have h_a_mem : η_a ∈ Icc 0 α₀ := by
        refine ⟨add_nonneg h₁.1 (by positivity), ?_⟩
        have hp_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by positivity
        nlinarith [h₂.2, hgap, hpow_eq]
      have h_b_mem : η_b ∈ Icc 0 α₀ := by
        refine ⟨?_, ?_⟩
        · have hp_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by positivity
          nlinarith [h₁.1, hgap, hpow_eq]
        · have hp_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * η_u := by positivity
          dsimp only [η_b]
          linarith [h₂.2]
      have h₁_a : η₁ ≤ η_a := le_add_of_nonneg_right (by positivity)
      have h_b_2 : η_b ≤ η₂ := by
        dsimp only [η_b]
        linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * η_u by positivity]
      have hG_right_cd := contDiff_greenCastCLM_aux hm hL hL_supp hMK hη_u
        hG_norm hG_deriv hG_uniq j (Nat.le_of_succ_le hjm)
        (hu_cd.of_le (by exact_mod_cast Nat.le_succ j)) h₁ h_a_mem h₁_a
        (by
          dsimp [η_a]
          linarith)
      have hG_left_cd := contDiff_greenCastCLM_aux hm hL hL_supp hMK hη_u
        hG_norm hG_deriv hG_uniq j (Nat.le_of_succ_le hjm)
        (hu_cd.of_le (by exact_mod_cast Nat.le_succ j)) h_b_mem h₂ h_b_2
        (by
          dsimp [η_b]
          linarith)
      let F_dL : Unit × Es → (Es →L[ℝ] (Ef →L[ℝ] Ef)) := fun q ↦ fderiv ℝ L q.2
      have hdL_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (fderiv ℝ L) := by
        have hL_j1 : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) L :=
          hL.of_le (by exact_mod_cast hjm)
        exact hL_j1.fderiv_right (m := (j : ℕ)) (by exact_mod_cast le_rfl)
      have hFdL_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) F_dL := hdL_cd.comp contDiff_snd
      have hFdL_supp : ∃ R₁ > 0, ∀ q : Unit × Es, R₁ ≤ ‖q‖ → F_dL q = 0 := by
        obtain ⟨R, hR_pos, hR0⟩ := hL_supp
        refine ⟨R + 1, by positivity, fun q hq ↦ ?_⟩
        have hq2 : R < ‖q.2‖ := by
          have hnorm : ‖q‖ = ‖q.2‖ := by
            rw [Prod.norm_def]
            simp
          linarith
        have hopen : IsOpen {y : Es | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        have hev : L =ᶠ[𝓝 q.2] (0 : Es → (Ef →L[ℝ] Ef)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hq2) fun y hy ↦ hR0 y hy.le
        simpa [F_dL] using hev.fderiv.self_of_nhds
      have hFdL_bdd_uc : ∀ l : ℕ, l ≤ j →
          (∃ M ≥ 0, ∀ q : Unit × Es, ‖iteratedFDeriv ℝ l F_dL q‖ ≤ M) ∧
            UniformContinuous (iteratedFDeriv ℝ l F_dL) :=
        fun l hl ↦ iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball
          hFdL_cd hFdL_supp hl
      have hηL_le : η_u ≤ η_L := by
        dsimp only [η_L]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hηL_max : max 0 ((j : ℝ) * η_u) < η_L := by
        refine max_lt ?_ ?_
        · dsimp only [η_L]
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        · dsimp only [η_L]
          linarith
      have hnem_cd := contDiff_expWeightedSuperposition hFdL_cd hFdL_bdd_uc hη_u.le hηL_le hηL_max
      let hM₀ := hFdL_bdd_uc 0 (Nat.zero_le j)
      let hgrowth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : Unit × Es, ‖F_dL q‖ ≤ C₀ + C₁ * ‖q‖ :=
        ⟨hM₀.1.choose, 0, hM₀.1.choose_spec.1, le_rfl, fun q ↦ by
          simpa [norm_iteratedFDeriv_zero] using hM₀.1.choose_spec.2 q⟩
      let N_dL : P → ExpWeightedMap η_L (Es →L[ℝ] (Ef →L[ℝ] Ef)) := fun p ↦
        nemytskiiExpWeighted F_dL hFdL_cd.continuous hgrowth hη_u.le hηL_le ((), u p)
      have hNdL_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) N_dL :=
        hnem_cd.comp (contDiff_const.prodMk (hu_cd.of_le (by exact_mod_cast Nat.le_succ j)))
      let mult_u : ExpWeightedMap η_L (Es →L[ℝ] (Ef →L[ℝ] Ef)) →L[ℝ]
          (ExpWeightedMap η_u Es →L[ℝ] ExpWeightedMap (η_L + η_u) (Ef →L[ℝ] Ef)) :=
        expWeightedApplyCLM le_rfl
      let M₁_map : P → (P →L[ℝ] ExpWeightedMap (η_L + η_u) (Ef →L[ℝ] Ef)) := fun p ↦
        (mult_u (N_dL p)).comp (fderiv ℝ u p)
      have hM₁_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) M₁_map :=
        (mult_u.contDiff.comp hNdL_cd).clm_comp hDu_cd
      let mult_a : ExpWeightedMap (η_L + η_u) (Ef →L[ℝ] Ef) →L[ℝ]
          (ExpWeightedMap η_a Ef →L[ℝ] ExpWeightedMap η_b Ef) :=
        expWeightedApplyCLM h_ab_gap
      let M₂_map : P → (P →L[ℝ] (ExpWeightedMap η_a Ef →L[ℝ] ExpWeightedMap η_b Ef)) :=
        (ContinuousLinearMap.compL ℝ P (ExpWeightedMap (η_L + η_u) (Ef →L[ℝ] Ef))
          (ExpWeightedMap η_a Ef →L[ℝ] ExpWeightedMap η_b Ef) mult_a) ∘ M₁_map
      have hM₂_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) M₂_map :=
        (ContinuousLinearMap.compL ℝ P _ _ mult_a).contDiff.comp hM₁_cd
      let G_right : P → (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_a Ef) :=
        fun p ↦ (ExpWeightedMap.castLE h₁_a).comp (G_op p η₁ h₁)
      let G_left : P → (ExpWeightedMap η_b Ef →L[ℝ] ExpWeightedMap η₂ Ef) :=
        fun p ↦ (ExpWeightedMap.castLE h_b_2).comp (G_op p η_b h_b_mem)
      let preRightCLM : (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_a Ef) →L[ℝ]
          ((P →L[ℝ] (ExpWeightedMap η_a Ef →L[ℝ] ExpWeightedMap η_b Ef)) →L[ℝ]
            (P →L[ℝ] (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_b Ef))) :=
        (ContinuousLinearMap.compL ℝ P (ExpWeightedMap η_a Ef →L[ℝ] ExpWeightedMap η_b Ef)
          (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_b Ef)).comp
          ((ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ Ef) (ExpWeightedMap η_a Ef)
            (ExpWeightedMap η_b Ef)).flip)
      let postLeftCLM : (ExpWeightedMap η_b Ef →L[ℝ] ExpWeightedMap η₂ Ef) →L[ℝ]
          ((P →L[ℝ] (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_b Ef)) →L[ℝ]
            (P →L[ℝ] (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₂ Ef))) :=
        (ContinuousLinearMap.compL ℝ P (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η_b Ef)
          (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₂ Ef)).comp
          (ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ Ef) (ExpWeightedMap η_b Ef)
            (ExpWeightedMap η₂ Ef))
      let D_smooth : P → (P →L[ℝ] (ExpWeightedMap η₁ Ef →L[ℝ] ExpWeightedMap η₂ Ef)) :=
        fun p ↦ postLeftCLM (G_left p) (preRightCLM (G_right p) (M₂_map p))
      have hD_smooth_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) D_smooth :=
        (postLeftCLM.contDiff.comp hG_left_cd).clm_apply
          ((preRightCLM.contDiff.comp hG_right_cd).clm_apply hM₂_cd)
      have hhas_pt : ∀ p₀ : P, HasFDerivAt
          (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)) (D_smooth p₀) p₀ := by
        intro p₀
        obtain ⟨D_G, hDG_has, hDG_char⟩ := hasFDerivAt_greenCastCLM hL_c1 hDL_bdd_uc
          hMK hη_u (hu_diff p₀).hasFDerivAt hG_norm hG_deriv hG_uniq h₁ h₂ h₁₂ hgap4
        have hD_eq : D_G = D_smooth p₀ := by
          ext dp ξ τ
          let w_b : ExpWeightedMap η_b Ef := M₂_map p₀ dp (G_right p₀ ξ)
          let w_2 : ExpWeightedMap η₂ Ef := ExpWeightedMap.castLE h_b_2 w_b
          have hw_char : D_G dp ξ = G_op p₀ η₂ h₂ w_2 :=
            hDG_char dp ξ w_2 fun s ↦ rfl
          have hcast_b := castLE_eq_of_hasDerivAt_expWeighted h_b_2
            (hG_deriv p₀ η_b h_b_mem) (hG_uniq p₀ η₂ h₂) w_b
          have hDs_pt : D_smooth p₀ dp ξ = ExpWeightedMap.castLE h_b_2 (G_op p₀ η_b h_b_mem w_b) :=
            rfl
          rw [hw_char, hDs_pt, hcast_b]
        rwa [← hD_eq]
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun p₀ ↦ (hhas_pt p₀).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
      rwa [show fderiv ℝ (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)) = D_smooth
        from funext fun p₀ ↦ (hhas_pt p₀).fderiv]

/-- **Higher-order $C^k$ smoothness (`k ≤ m`) of slowly-varying Green's operators**: on a
finite-dimensional slow space `Es`, if `L : Es → (Ef →L[ℝ] Ef)` is $C^m$ (`1 ≤ m`) and vanishes
outside a ball, then for every `k ≤ m`, every $C^k$ curve family `u : P → ExpWeightedMap η_u Es`
(`0 < η_u`), and all weights `η₁, η₂ ∈ Icc 0 α₀` with `η₁ + (4 : ℝ) ^ (k + 1) * η_u ≤ η₂`, the
weight-shifted Green's operator `p ↦ (castLE h₁₂).comp (G_op p η₁ h₁)` is `ContDiff ℝ k`. -/
theorem contDiff_greenCastCLM
    {P Ef Es : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {L : Es → (Ef →L[ℝ] Ef)} {m : ℕ} (hm : 1 ≤ m)
    (hL : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) L)
    (hL_supp : ∃ R > 0, ∀ y : Es, R ≤ ‖y‖ → L y = 0)
    {α₀ M_K η_u : ℝ} (hMK : 0 ≤ M_K) (hη_u : 0 < η_u)
    {u : P → ExpWeightedMap η_u Es}
    {G_op : P → ∀ (η : ℝ), η ∈ Icc 0 α₀ → (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef)}
    (hG_norm : ∀ p η hη, ‖G_op p η hη‖ ≤ M_K)
    (hG_deriv : ∀ p η hη (ξ : ExpWeightedMap η Ef) (τ : ℝ),
      HasDerivAt (G_op p η hη ξ) (L (u p τ) (G_op p η hη ξ τ) + ξ τ) τ)
    (hG_uniq : ∀ p η hη (z ξ : ExpWeightedMap η Ef),
      (∀ τ : ℝ, HasDerivAt z (L (u p τ) (z τ) + ξ τ) τ) ↔ z = G_op p η hη ξ)
    {k : ℕ} (hk : k ≤ m) (hu_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) u)
    {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁₂ : η₁ ≤ η₂)
    (hgap : η₁ + (4 : ℝ) ^ (k + 1) * η_u ≤ η₂) :
    ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
      (fun p : P ↦ (ExpWeightedMap.castLE h₁₂).comp (G_op p η₁ h₁)) :=
  contDiff_greenCastCLM_aux hm hL hL_supp hMK hη_u hG_norm hG_deriv hG_uniq
    k hk hu_cd h₁ h₂ h₁₂ hgap

end GreenSmoothness

/-! ### Part 3: Affine Banach-ladder smooth fixed-point bootstrap -/

section AffineLadderBootstrap

private lemma contractingWith_affine
    {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : P →L[ℝ] Y) (A : Y →L[ℝ] Y) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hA : ‖A‖ ≤ κ) :
    ContractingWith (Real.toNNReal κ) (fun W : P →L[ℝ] Y ↦ B + A.comp W) := by
  refine ⟨by exact_mod_cast (Real.coe_toNNReal κ hκ0).symm ▸ hκ1,
    LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
  rw [Real.coe_toNNReal κ hκ0, dist_eq_norm, dist_eq_norm]
  have hsub : (B + A.comp W₁) - (B + A.comp W₂) = A.comp (W₁ - W₂) := by
    ext dp
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hsub]
  exact (ContinuousLinearMap.opNorm_comp_le A (W₁ - W₂)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- **Two-step continuity (`k = 0`) of affine operator fixed points**: if `W₂ p` solves
`B₂ p + (A₂ p).comp (W₂ p) = W₂ p` with `‖A₁ p‖, ‖A₂ p‖ ≤ κ < 1`, intertwined by `J₁₂`, and both
`B₂` and `p ↦ J₁₂.comp (A₁ p)` are continuous, then `W₂` is continuous on `P`. -/
theorem continuous_affineTwoStepFixedPoint
    {P Y₁ Y₂ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    {J₁₂ : Y₁ →L[ℝ] Y₂}
    {B₁ : P → (P →L[ℝ] Y₁)} {B₂ : P → (P →L[ℝ] Y₂)}
    {A₁ : P → (Y₁ →L[ℝ] Y₁)} {A₂ : P → (Y₂ →L[ℝ] Y₂)}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hA₁_norm : ∀ p, ‖A₁ p‖ ≤ κ) (hA₂_norm : ∀ p, ‖A₂ p‖ ≤ κ)
    (hB_comm : ∀ p, J₁₂.comp (B₁ p) = B₂ p)
    (hA_comm : ∀ p, J₁₂.comp (A₁ p) = (A₂ p).comp J₁₂)
    (hB₂_cont : Continuous B₂)
    (hJA₁_cont : Continuous (fun p ↦ J₁₂.comp (A₁ p)))
    {W₂ : P → (P →L[ℝ] Y₂)}
    (hW₂_fix : ∀ p, B₂ p + (A₂ p).comp (W₂ p) = W₂ p) :
    Continuous W₂ := by
  let W₁ : P → (P →L[ℝ] Y₁) := fun p ↦
    (contractingWith_affine (B₁ p) (A₁ p) hκ0 hκ1 (hA₁_norm p)).fixedPoint
      (fun W ↦ B₁ p + (A₁ p).comp W)
  have hW₁_fix : ∀ p, B₁ p + (A₁ p).comp (W₁ p) = W₁ p := fun p ↦
    (contractingWith_affine (B₁ p) (A₁ p) hκ0 hκ1 (hA₁_norm p)).fixedPoint_isFixedPt
  have hW_cast : ∀ p, J₁₂.comp (W₁ p) = W₂ p := fun p ↦ by
    have hc₂ := contractingWith_affine (B₂ p) (A₂ p) hκ0 hκ1 (hA₂_norm p)
    have hfix_cast : B₂ p + (A₂ p).comp (J₁₂.comp (W₁ p)) = J₁₂.comp (W₁ p) := by
      ext dp
      have h1 := congrArg (fun T : P →L[ℝ] Y₁ ↦ J₁₂ (T dp)) (hW₁_fix p)
      have hb := DFunLike.congr_fun (hB_comm p) dp
      have ha := DFunLike.congr_fun (hA_comm p) (W₁ p dp)
      simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
        map_add] at h1 hb ha ⊢
      rw [← hb, ← ha]
      exact h1
    exact (hc₂.fixedPoint_unique hfix_cast).trans (hc₂.fixedPoint_unique (hW₂_fix p)).symm
  rw [continuous_iff_continuousAt]
  intro p₀
  let R_map : P → (P →L[ℝ] Y₂) := fun p ↦
    (B₂ p - B₂ p₀) + (J₁₂.comp (A₁ p) - J₁₂.comp (A₁ p₀)).comp (W₁ p₀)
  have hR_cont : Continuous R_map := by
    let postW : (Y₁ →L[ℝ] Y₂) →L[ℝ] (P →L[ℝ] Y₂) :=
      (ContinuousLinearMap.compL ℝ P Y₁ Y₂).flip (W₁ p₀)
    exact (hB₂_cont.sub continuous_const).add
      (postW.continuous.comp (hJA₁_cont.sub continuous_const))
  have hR0 : R_map p₀ = 0 := by simp [R_map]
  have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ1
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hR_ball⟩ := Metric.continuousAt_iff.1 hR_cont.continuousAt
    ((1 - κ) * ε) (mul_pos h1κ_pos hε)
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  have hR_lt : ‖R_map p‖ < (1 - κ) * ε := by simpa [hR0, dist_zero_right] using hR_ball hp
  have hop_le : ‖W₂ p - W₂ p₀‖ ≤ (1 - κ)⁻¹ * ‖R_map p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dp ↦ ?_
    have hid_dp : (W₂ p dp - W₂ p₀ dp) - A₂ p (W₂ p dp - W₂ p₀ dp) = R_map p dp := by
      have hp_eq := DFunLike.congr_fun (hW₂_fix p) dp
      have h0_eq := DFunLike.congr_fun (hW₂_fix p₀) dp
      have ha_p := DFunLike.congr_fun (hA_comm p) (W₁ p₀ dp)
      have ha_0 := DFunLike.congr_fun (hA_comm p₀) (W₁ p₀ dp)
      have hc_0 := DFunLike.congr_fun (hW_cast p₀) dp
      simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply]
        at hp_eq h0_eq ha_p ha_0 hc_0
      rw [hc_0] at ha_p ha_0
      dsimp only [R_map]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [ha_p, ha_0, ← sub_eq_of_eq_add' hp_eq.symm, ← sub_eq_of_eq_add' h0_eq.symm]
      abel
    have htr : ‖W₂ p dp - W₂ p₀ dp‖ ≤ ‖R_map p dp‖ + ‖A₂ p (W₂ p dp - W₂ p₀ dp)‖ := by
      have h1 := norm_add_le ((W₂ p dp - W₂ p₀ dp) - A₂ p (W₂ p dp - W₂ p₀ dp))
        (A₂ p (W₂ p dp - W₂ p₀ dp))
      rw [sub_add_cancel, hid_dp] at h1
      exact h1
    have hA_le : ‖A₂ p (W₂ p dp - W₂ p₀ dp)‖ ≤ κ * ‖W₂ p dp - W₂ p₀ dp‖ :=
      ((A₂ p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA₂_norm p) (norm_nonneg _))
    have hR_dp : ‖R_map p dp‖ ≤ ‖R_map p‖ * ‖dp‖ := (R_map p).le_opNorm dp
    have hsub_le : (1 - κ) * ‖(W₂ p - W₂ p₀) dp‖ ≤ ‖R_map p‖ * ‖dp‖ := by
      change (1 - κ) * ‖W₂ p dp - W₂ p₀ dp‖ ≤ _
      linarith
    exact ((le_inv_mul_iff₀ h1κ_pos).2 hsub_le).trans_eq (by ring)
  rw [dist_eq_norm]
  calc ‖W₂ p - W₂ p₀‖ ≤ (1 - κ)⁻¹ * ‖R_map p‖ := hop_le
    _ < (1 - κ)⁻¹ * ((1 - κ) * ε) := mul_lt_mul_of_pos_left hR_lt (inv_pos.2 h1κ_pos)
    _ = ε := inv_mul_cancel_left₀ h1κ_pos.ne' ε

/-- **$C^k$ (`1 ≤ k`) smoothness of affine operator fixed points on a finite Banach ladder**:
specializes `Dynamics.contDiff_rungFixedPoint` to affine contractions `W ↦ B i p + (A i p).comp W`
on `P →L[ℝ] Y i` where `B j` and `p ↦ (J hij.le).comp (A i p)` (`i < j`) are `ContDiff ℝ k`. -/
theorem contDiff_affineRungFixedPoint
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} (hk : 1 ≤ k)
    {Y : Fin (4 * 2 ^ (k - 1)) → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {J : ∀ {i j : Fin (4 * 2 ^ (k - 1))}, i ≤ j → Y i →L[ℝ] Y j}
    (hJ_refl : ∀ i : Fin (4 * 2 ^ (k - 1)), J (le_refl i) = ContinuousLinearMap.id ℝ (Y i))
    (hJ_comp : ∀ {i j l : Fin (4 * 2 ^ (k - 1))} (hij : i ≤ j) (hjl : j ≤ l),
      (J hjl).comp (J hij) = J (hij.trans hjl))
    {B : ∀ i : Fin (4 * 2 ^ (k - 1)), P → (P →L[ℝ] Y i)}
    {A : ∀ i : Fin (4 * 2 ^ (k - 1)), P → (Y i →L[ℝ] Y i)}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hA_norm : ∀ i p, ‖A i p‖ ≤ κ)
    (hB_comm : ∀ {i j : Fin (4 * 2 ^ (k - 1))} (hij : i ≤ j) (p : P),
      (J hij).comp (B i p) = B j p)
    (hA_comm : ∀ {i j : Fin (4 * 2 ^ (k - 1))} (hij : i ≤ j) (p : P),
      (J hij).comp (A i p) = (A j p).comp (J hij))
    (hB_smooth : ∀ j : Fin (4 * 2 ^ (k - 1)),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (B j))
    (hJA_smooth : ∀ {i j : Fin (4 * 2 ^ (k - 1))} (hij : i < j),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ (J hij.le).comp (A i p)))
    {W_top : P → (P →L[ℝ] Y ⟨4 * 2 ^ (k - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩)}
    (hW_top : ∀ p : P,
      B ⟨4 * 2 ^ (k - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩ p +
        (A ⟨4 * 2 ^ (k - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩ p).comp (W_top p) =
        W_top p) :
    ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) W_top := by
  let Z : Fin (4 * 2 ^ (k - 1)) → Type _ := fun i ↦ P →L[ℝ] Y i
  let JZ : ∀ {i j : Fin (4 * 2 ^ (k - 1))}, i ≤ j → Z i →L[ℝ] Z j :=
    fun {i j} hij ↦ ContinuousLinearMap.compL ℝ P (Y i) (Y j) (J hij)
  let Ψ : ∀ i : Fin (4 * 2 ^ (k - 1)), P → Z i → Z i := fun i p W ↦ B i p + (A i p).comp W
  let LZ : ∀ {a j : Fin (4 * 2 ^ (k - 1))}, a ≤ j → P → Z a → (Z j →L[ℝ] Z j) :=
    fun {a j} _ p _ ↦ ContinuousLinearMap.compL ℝ P (Y j) (Y j) (A j p)
  have hJZ_refl : ∀ i, JZ (le_refl i) = ContinuousLinearMap.id ℝ (Z i) := fun i ↦ by
    ext W dp
    change J (le_refl i) (W dp) = W dp
    rw [hJ_refl i, ContinuousLinearMap.id_apply]
  have hJZ_comp : ∀ {i j l : Fin (4 * 2 ^ (k - 1))} (hij : i ≤ j) (hjl : j ≤ l),
      (JZ hjl).comp (JZ hij) = JZ (hij.trans hjl) := fun hij hjl ↦
    ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun dp ↦
      DFunLike.congr_fun (hJ_comp hij hjl) (W dp)
  have hΨ_lip : ∀ i p (W₁ W₂ : Z i), ‖Ψ i p W₁ - Ψ i p W₂‖ ≤ κ * ‖W₁ - W₂‖ :=
    fun i p W₁ W₂ ↦ by
      have hsub : Ψ i p W₁ - Ψ i p W₂ = (A i p).comp (W₁ - W₂) := by
        ext dp
        simp only [Ψ, FunLike.coe_add, Pi.add_apply, FunLike.coe_sub,
          Pi.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [hsub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hA_norm i p) (norm_nonneg _))
  have hΨ_comm : ∀ {i j} (hij : i ≤ j) p (W : Z i), JZ hij (Ψ i p W) = Ψ j p (JZ hij W) :=
    fun {i j} hij p W ↦ by
      ext dp
      have hb := DFunLike.congr_fun (hB_comm hij p) dp
      have ha := DFunLike.congr_fun (hA_comm hij p) (W dp)
      simp only [ContinuousLinearMap.comp_apply] at hb ha
      change J hij (B i p dp + A i p (W dp)) = B j p dp + A j p (J hij (W dp))
      rw [map_add, hb, ha]
  have hΨ_smooth : ∀ {i j} (hij : i < j),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun q : P × Z i ↦ JZ hij.le (Ψ i q.1 q.2)) :=
    fun {i j} hij ↦ by
      have heq : (fun q : P × Z i ↦ JZ hij.le (Ψ i q.1 q.2)) =
          fun q : P × Z i ↦ B j q.1 + ((J hij.le).comp (A i q.1)).comp q.2 := by
        funext q
        ext dp
        have hb := DFunLike.congr_fun (hB_comm hij.le q.1) dp
        simp only [ContinuousLinearMap.comp_apply] at hb
        change J hij.le (B i q.1 dp + A i q.1 (q.2 dp)) =
          B j q.1 dp + J hij.le (A i q.1 (q.2 dp))
        rw [map_add, hb]
      rw [heq]
      exact ((hB_smooth j).comp contDiff_fst).add
        (((hJA_smooth hij).comp contDiff_fst).clm_comp contDiff_snd)
  have hLZ_norm : ∀ {a j} (haj : a ≤ j) p (Wa : Z a), ‖LZ haj p Wa‖ ≤ κ :=
    fun {a j} _ p _ ↦ ContinuousLinearMap.opNorm_le_bound _ hκ0 fun W ↦
      (ContinuousLinearMap.opNorm_comp_le (A j p) W).trans
        (mul_le_mul_of_nonneg_right (hA_norm j p) (norm_nonneg W))
  have hLZ_comm : ∀ {a i j} (hai : a ≤ i) (hij : i ≤ j) p (Wa : Z a),
      (JZ hij).comp (LZ hai p Wa) = (LZ (hai.trans hij) p Wa).comp (JZ hij) :=
    fun {a i j} _ hij p _ ↦
      ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun dp ↦
        DFunLike.congr_fun (hA_comm hij p) (W dp)
  have hΨ_fderiv_y : ∀ {a i j} (hai : a ≤ i) (hij : i < j) p (Wa : Z a),
      (fderiv ℝ (fun q : P × Z i ↦ JZ hij.le (Ψ i q.1 q.2)) (p, JZ hai Wa)).comp
        (ContinuousLinearMap.inr ℝ P (Z i)) = (JZ hij.le).comp (LZ hai p Wa) :=
    fun {a i j} hai hij p Wa ↦ by
      let T_lin : Z i →L[ℝ] Z j := (JZ hij.le).comp (LZ hai p Wa)
      have hslice_eq : (fun W : Z i ↦ JZ hij.le (Ψ i p W)) = fun W : Z i ↦ B j p + T_lin W := by
        funext W
        ext dp
        have hb := DFunLike.congr_fun (hB_comm hij.le p) dp
        simp only [ContinuousLinearMap.comp_apply] at hb
        change J hij.le (B i p dp + A i p (W dp)) = B j p dp + J hij.le (A i p (W dp))
        rw [map_add, hb]
      have hdiff_q := (hΨ_smooth hij).differentiable (by positivity) (p, JZ hai Wa)
      have h1 : HasFDerivAt (fun W : Z i ↦ JZ hij.le (Ψ i p W))
          ((fderiv ℝ (fun q : P × Z i ↦ JZ hij.le (Ψ i q.1 q.2)) (p, JZ hai Wa)).comp
            (ContinuousLinearMap.inr ℝ P (Z i))) (JZ hai Wa) :=
        hdiff_q.hasFDerivAt.comp (JZ hai Wa) (hasFDerivAt_prodMk_right p (JZ hai Wa))
      have h2 : HasFDerivAt (fun W : Z i ↦ B j p + T_lin W) T_lin (JZ hai Wa) := by
        simpa using (T_lin.hasFDerivAt (x := JZ hai Wa)).const_add (B j p)
      rw [hslice_eq] at h1
      exact h1.unique h2
  have hLZ_smooth : ∀ {a i j} (hai : a ≤ i) (hij : i < j),
      ContDiff ℝ ((k - 1 : ℕ) : WithTop ℕ∞)
        (fun q : P × Z a ↦ (JZ hij.le).comp (LZ hai q.1 q.2)) :=
    fun {a i j} _ hij ↦ by
      let postComp : (Y i →L[ℝ] Y j) →L[ℝ] (Z i →L[ℝ] Z j) :=
        ContinuousLinearMap.compL ℝ P (Y i) (Y j)
      have heq : (fun q : P × Z a ↦ (JZ hij.le).comp (LZ (by assumption) q.1 q.2)) =
          fun q : P × Z a ↦ postComp ((J hij.le).comp (A i q.1)) :=
        funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      rw [heq]
      exact (postComp.contDiff.comp ((hJA_smooth hij).comp contDiff_fst)).of_le
        (by exact_mod_cast Nat.sub_le k 1)
  exact contDiff_rungFixedPoint hk (Y := Z) hJZ_refl hJZ_comp hκ0 hκ1
    hΨ_lip hΨ_comm hΨ_smooth hLZ_norm hLZ_comm hΨ_fderiv_y hLZ_smooth hW_top

end AffineLadderBootstrap

/-! ### Part 4: Positive and sharpness `[Nontrivial]` Green resolvent witnesses -/

section GreenWitnesses

/-- **Positive `[Nontrivial]` $C^m$ Green resolvent witness**: on any nontrivial finite-dimensional
real normed space `Ef`, for every `1 ≤ m`, there exist `α₀ > 0` and a $C^m$ family of slowly-varying
weight-shifted Green's operators `H : ℝ → (ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap α₀ Ef)` whose
Fréchet derivative at `0` is nonzero. -/
theorem exists_nontrivial_contDiff_greenCastCLM_witness
    (Ef : Type*) [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [FiniteDimensional ℝ Ef] [Nontrivial Ef] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (α₀ : ℝ) (H : ℝ → (ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap α₀ Ef)),
      0 < α₀ ∧
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) H ∧
      fderiv ℝ H 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let L : ℝ → (Ef →L[ℝ] Ef) := fun y ↦ (-(b y * (2 + y))) • ContinuousLinearMap.id ℝ Ef
  have hL_top : ContDiff ℝ (⊤ : ℕ∞) L :=
    (b.contDiff.mul (contDiff_const.add contDiff_id)).neg.smul contDiff_const
  have hL_supp : ∃ R > 0, ∀ y : ℝ, R ≤ ‖y‖ → L y = 0 := by
    refine ⟨3, by norm_num, fun y hy ↦ ?_⟩
    have hb0 : b y = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hy)
    simp [L, hb0]
  have hL_on_K : ∀ y ∈ Icc (-1 : ℝ) 1, L y = (-(2 + y)) • ContinuousLinearMap.id ℝ Ef := by
    intro y hy
    have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall.2 (by
      rw [Real.dist_eq, sub_zero]
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    simp only [L, hb1, one_mul]
  have hspec : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0 := by
    intro y hy z hz
    rw [hL_on_K y hy] at hz
    have hlin : ((-(2 + y)) • ContinuousLinearMap.id ℝ Ef).toLinearMap =
        (-(2 + y)) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := rfl
    rw [hlin] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    linarith [hy.1]
  obtain ⟨α₀, M_K, c_slow, hα₀, hMK, hc_slow, hgreen⟩ :=
    exists_slowlyVarying_expWeightedGreenCLM isCompact_Icc hL_top.continuous.continuousOn hspec
  let η_u : ℝ := α₀ / (2 * (4 : ℝ) ^ (m + 1))
  have hη_u_pos : 0 < η_u := by positivity
  let constR : ℝ →L[ℝ] ExpWeightedMap η_u ℝ :=
    let hpt : ∀ (c t : ℝ), Real.exp (-η_u * |t|) * ‖c‖ ≤ ‖c‖ := fun c t ↦ by
      have hexp1 : Real.exp (-η_u * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η_u * |t|) * ‖c‖ ≤ 1 * ‖c‖ :=
            mul_le_mul_of_nonneg_right hexp1 (norm_nonneg c)
        _ = ‖c‖ := one_mul _
    LinearMap.mkContinuous
      { toFun := fun c ↦ ExpWeightedMap.mkOfBound (fun _ ↦ c) continuous_const ‖c‖ (hpt c)
        map_add' := fun _ _ ↦ by
          ext t
          rfl
        map_smul' := fun _ _ ↦ by
          ext t
          rfl }
      1 (fun c ↦ by
        rw [one_mul]
        exact ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt c))
  let u : ℝ → ExpWeightedMap η_u ℝ := fun p ↦ constR ((1 / 2 : ℝ) * Real.sin p)
  have hu_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) u :=
    (constR.contDiff.comp (contDiff_const.mul Real.contDiff_sin)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hu_adm : ∀ p : ℝ, Differentiable ℝ (u p) ∧ (∀ τ : ℝ, u p τ ∈ Icc (-1 : ℝ) 1) ∧
      (∀ τ : ℝ, ‖deriv (u p) τ‖ ≤ c_slow) := fun p ↦ by
    have hconst_fn : ⇑(u p) = fun _ : ℝ ↦ (1 / 2 : ℝ) * Real.sin p := rfl
    refine ⟨?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
    · rw [hconst_fn]
      exact differentiable_const _
    · change (1 / 2 : ℝ) * Real.sin p ∈ Icc (-1 : ℝ) 1
      exact ⟨by linarith [Real.neg_one_le_sin p], by linarith [Real.sin_le_one p]⟩
    · rw [hconst_fn, deriv_const, norm_zero]
      exact hc_slow.le
  choose G_op hG_norm hG_deriv hG_uniq using
    fun (p : ℝ) (η : ℝ) (hη : η ∈ Icc 0 α₀) ↦
      hgreen (hu_adm p).1 (hu_adm p).2.1 (hu_adm p).2.2 η hη
  have h0_mem : (0 : ℝ) ∈ Icc 0 α₀ := ⟨le_rfl, hα₀.le⟩
  have hα_mem : α₀ ∈ Icc 0 α₀ := ⟨hα₀.le, le_rfl⟩
  have hgap : (0 : ℝ) + (4 : ℝ) ^ (m + 1) * η_u ≤ α₀ := by
    dsimp only [η_u]
    have hpow_ne : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hhalf : (4 : ℝ) ^ (m + 1) * (α₀ / (2 * (4 : ℝ) ^ (m + 1))) = α₀ / 2 := by
      field_simp [hpow_ne]
    linarith
  let H : ℝ → (ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap α₀ Ef) :=
    fun p ↦ (ExpWeightedMap.castLE hα₀.le).comp (G_op p 0 h0_mem)
  have hH_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) H :=
    contDiff_greenCastCLM hm (hL_top.of_le (WithTop.coe_le_coe.2 le_top)) hL_supp
      (by linarith) hη_u_pos hG_norm hG_deriv hG_uniq le_rfl hu_cd h0_mem hα_mem hα₀.le hgap
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : Ef)
  let ξ₀ : ExpWeightedMap 0 Ef :=
    ExpWeightedMap.mkOfBound (fun _ ↦ v₀) continuous_const ‖v₀‖ fun _ ↦ by simp
  let ev : (ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap α₀ Ef) →L[ℝ] Ef :=
    (ExpWeightedMap.evalZeroCLM α₀ Ef).comp
      (ContinuousLinearMap.apply ℝ (ExpWeightedMap α₀ Ef) ξ₀)
  have hev_H : ∀ p : ℝ, ev (H p) = (2 + (1 / 2 : ℝ) * Real.sin p)⁻¹ • v₀ := fun p ↦ by
    let c_p : ℝ := (2 + (1 / 2 : ℝ) * Real.sin p)⁻¹
    have hden_pos : 0 < 2 + (1 / 2 : ℝ) * Real.sin p := by linarith [Real.neg_one_le_sin p]
    let z_p : ExpWeightedMap 0 Ef :=
      ExpWeightedMap.mkOfBound (fun _ ↦ c_p • v₀) continuous_const ‖c_p • v₀‖ fun _ ↦ by simp
    have hzp_eq : z_p = G_op p 0 h0_mem ξ₀ :=
      (hG_uniq p 0 h0_mem z_p ξ₀).mp fun τ ↦ by
        refine (hasDerivAt_const τ (c_p • v₀)).congr_deriv ?_
        have hLu : L (u p τ) = (-(2 + (1 / 2 : ℝ) * Real.sin p)) • ContinuousLinearMap.id ℝ Ef :=
          hL_on_K (u p τ) ((hu_adm p).2.1 τ)
        change 0 = L (u p τ) (c_p • v₀) + v₀
        rw [hLu, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          smul_smul]
        have hmul : -(2 + (1 / 2 : ℝ) * Real.sin p) * c_p = -1 := by
          dsimp only [c_p]
          rw [neg_mul, mul_inv_cancel₀ hden_pos.ne']
        rw [hmul, neg_one_smul, neg_add_cancel]
    change H p ξ₀ 0 = c_p • v₀
    dsimp only [H]
    rw [ContinuousLinearMap.comp_apply, ExpWeightedMap.castLE_apply, ← hzp_eq]
    rfl
  refine ⟨α₀, H, hα₀, hH_cd, ?_⟩
  intro hfd0
  have hH_diff : DifferentiableAt ℝ H 0 :=
    (hH_cd.of_le (by exact_mod_cast hm)).differentiable one_ne_zero 0
  have hd_zero : HasDerivAt (ev ∘ H) 0 0 := by
    have h1 := (ev.hasFDerivAt.comp (0 : ℝ) hH_diff.hasFDerivAt).hasDerivAt
    rw [hfd0, ContinuousLinearMap.comp_zero, zero_apply] at h1
    exact h1
  have hd_exact : HasDerivAt (fun p : ℝ ↦ (2 + (1 / 2 : ℝ) * Real.sin p)⁻¹ • v₀)
      ((-1 / 8 : ℝ) • v₀) 0 := by
    have hinner : HasDerivAt (fun p : ℝ ↦ 2 + (1 / 2 : ℝ) * Real.sin p) (1 / 2 : ℝ) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ)).const_add 2
    have hinv := (hinner.inv (by norm_num)).smul_const v₀
    refine hinv.congr_deriv ?_
    rw [Real.sin_zero]
    norm_num
  have hcomp_eq : (ev ∘ H) = fun p : ℝ ↦ (2 + (1 / 2 : ℝ) * Real.sin p)⁻¹ • v₀ := funext hev_H
  rw [hcomp_eq] at hd_zero
  have hv_zero : (-1 / 8 : ℝ) • v₀ = 0 := hd_exact.unique hd_zero
  exact hv₀_ne (smul_eq_zero.1 hv_zero |>.resolve_left (by norm_num))

/-- **Hypothesis-sharpness `[Nontrivial]` witness (necessity of strict weight shift when
`η_u > 0`)**: on any nontrivial finite-dimensional real normed space `Ef`, for every `0 < η_u`,
there exists a family of slowly-varying curves `u : ℝ → ExpWeightedMap η_u ℝ` continuous at `0`
whose same-weight Green's operators `G_p : ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap 0 Ef` fail to
be continuous at `p = 0`. -/
theorem not_continuousAt_sameWeight_greenCLM_of_nontrivial
    (Ef : Type*) [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [FiniteDimensional ℝ Ef] [Nontrivial Ef] {η_u : ℝ} (hη_u : 0 < η_u) :
    ∃ (u : ℝ → ExpWeightedMap η_u ℝ)
      (G_p : ℝ → (ExpWeightedMap 0 Ef →L[ℝ] ExpWeightedMap 0 Ef)),
      ContinuousAt u 0 ∧
      (∀ (p : ℝ) (ξ : ExpWeightedMap 0 Ef) (τ : ℝ),
        HasDerivAt (G_p p ξ) ((-(2 + u p τ)) • G_p p ξ τ + ξ τ) τ) ∧
      ¬ ContinuousAt G_p 0 := by
  let L : ℝ → (Ef →L[ℝ] Ef) := fun y ↦ (-(2 + y)) • ContinuousLinearMap.id ℝ Ef
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    ((continuous_const.add continuous_id).neg.smul continuous_const).continuousOn
  have hspec : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexifiedSpectrum (L y).toLinearMap, z.re ≠ 0 := by
    intro y hy z hz
    have hlin : (L y).toLinearMap = (-(2 + y)) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := rfl
    rw [hlin] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    linarith [hy.1]
  obtain ⟨α₀, M_K, c_slow, hα₀, hMK, hc_slow, hgreen⟩ :=
    exists_slowlyVarying_expWeightedGreenCLM isCompact_Icc hL_cont hspec
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_supp : ∃ R > 0, ∀ s : ℝ, R ≤ ‖s‖ → (b : ℝ → ℝ) s = 0 :=
    ⟨2, zero_lt_two, fun s hs ↦ b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hs)⟩
  obtain ⟨⟨C_b0, hCb0, hb_fderiv⟩, _⟩ :=
    fderiv_bdd_and_uniformContinuous_of_eq_zero_outside_ball le_rfl
      (b.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) hb_supp
  let C_b : ℝ := C_b0 + 1
  have hCb_pos : 0 < C_b := by positivity
  have hb_deriv_le : ∀ s : ℝ, |deriv b s| ≤ C_b := fun s ↦ by
    have h1 : ‖deriv (b : ℝ → ℝ) s‖ ≤ C_b0 := by
      have hfd : fderiv ℝ (b : ℝ → ℝ) s 1 = deriv (b : ℝ → ℝ) s := by
        rw [((b.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt.hasFDerivAt.fderiv]
        simp
      rw [← hfd]
      exact (ContinuousLinearMap.le_opNorm _ (1 : ℝ)).trans (by simpa using hb_fderiv s)
    rw [Real.norm_eq_abs] at h1
    dsimp only [C_b]
    linarith
  let a : ℝ := min 1 (c_slow / (2 * C_b))
  have ha_pos : 0 < a := lt_min zero_lt_one (by positivity)
  let q_fn : ℝ → ℝ := fun p ↦ a * Real.sin p
  let u_fn : ℝ → ℝ → ℝ := fun p τ ↦ 1 - b (q_fn p * τ)
  have hu_bd : ∀ (p τ : ℝ), Real.exp (-η_u * |τ|) * ‖u_fn p τ‖ ≤ 1 := fun p τ ↦ by
    have hexp1 : Real.exp (-η_u * |τ|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg τ])
    have hu1 : ‖u_fn p τ‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 b.le_one)]
      exact sub_le_self 1 b.nonneg
    exact (mul_le_mul hexp1 hu1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let u : ℝ → ExpWeightedMap η_u ℝ := fun p ↦
    ExpWeightedMap.mkOfBound (u_fn p)
      (continuous_const.sub (b.continuous.comp (continuous_const.mul continuous_id)))
      1 (hu_bd p)
  have hu_adm : ∀ p : ℝ, Differentiable ℝ (u p) ∧ (∀ τ : ℝ, u p τ ∈ Icc (0 : ℝ) 1) ∧
      (∀ τ : ℝ, ‖deriv (u p) τ‖ ≤ c_slow) := fun p ↦ by
    have hd_all : ∀ τ : ℝ, HasDerivAt (u p) (-(deriv b (q_fn p * τ) * q_fn p)) τ := fun τ ↦ by
      have hbd : HasDerivAt b (deriv b (q_fn p * τ)) (q_fn p * τ) :=
        ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hmul : HasDerivAt (fun s : ℝ ↦ q_fn p * s) (q_fn p) τ := by
        simpa using (hasDerivAt_id τ).const_mul (q_fn p)
      exact (hbd.comp τ hmul).const_sub 1 |>.congr_deriv (by ring)
    refine ⟨fun τ ↦ (hd_all τ).differentiableAt,
      fun τ ↦ ⟨sub_nonneg.2 b.le_one, sub_le_self 1 b.nonneg⟩, fun τ ↦ ?_⟩
    rw [(hd_all τ).deriv, Real.norm_eq_abs, abs_neg, abs_mul]
    have hq_le : |q_fn p| ≤ c_slow / (2 * C_b) := by
      dsimp only [q_fn]
      rw [abs_mul, abs_of_pos ha_pos]
      calc a * |Real.sin p| ≤ a * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p) ha_pos.le
        _ = a := mul_one a
        _ ≤ c_slow / (2 * C_b) := min_le_right _ _
    calc |deriv b (q_fn p * τ)| * |q_fn p|
        ≤ C_b * (c_slow / (2 * C_b)) :=
          mul_le_mul (hb_deriv_le _) hq_le (abs_nonneg _) hCb_pos.le
      _ = c_slow / 2 := by field_simp [hCb_pos.ne']
      _ ≤ c_slow := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 α₀ := ⟨le_rfl, hα₀.le⟩
  choose G_p hGp_norm hGp_deriv hGp_uniq using
    fun p : ℝ ↦ hgreen (hu_adm p).1 (hu_adm p).2.1 (hu_adm p).2.2 0 h0_mem
  have hu0_eq : u 0 = 0 := by
    ext τ
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [u, u_fn, q_fn, hb0]
  have hu_contAt : ContinuousAt u 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun R : ℝ ↦ Real.exp (-(η_u * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη_u)
    obtain ⟨R, hR_pos, hR_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hlim.eventually (Iio_mem_nhds (half_pos hε)))).exists
    let δ : ℝ := 1 / (a * R + 1)
    refine ⟨δ, by positivity, fun {p} hp ↦ ?_⟩
    rw [hu0_eq, dist_zero_right]
    have hp_lt : |p| < δ := by simpa [Real.dist_eq] using hp
    refine (ExpWeightedMap.norm_le.2 fun τ ↦ ?_).trans_lt (half_lt_self hε)
    by_cases hτ : |τ| ≤ R
    · have hprod_le : |q_fn p * τ| ≤ 1 := by
        dsimp only [q_fn]
        rw [abs_mul, abs_mul, abs_of_pos ha_pos]
        have hsin_p : |Real.sin p| ≤ |p| := Real.abs_sin_le_abs
        calc a * |Real.sin p| * |τ| ≤ a * δ * R := by
              have h1 : a * |Real.sin p| ≤ a * δ :=
                mul_le_mul_of_nonneg_left (hsin_p.trans hp_lt.le) ha_pos.le
              exact mul_le_mul h1 hτ (abs_nonneg _) (by positivity)
          _ = (a * R) / (a * R + 1) := by
              dsimp only [δ]
              ring
          _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hb1 : b (q_fn p * τ) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall.2 (by
        simpa [Real.dist_eq] using hprod_le))
      change Real.exp (-η_u * |τ|) * ‖1 - b (q_fn p * τ)‖ ≤ ε / 2
      rw [hb1, sub_self, norm_zero, mul_zero]
      exact (half_pos hε).le
    · push Not at hτ
      have hexp_le : Real.exp (-η_u * |τ|) ≤ Real.exp (-(η_u * R)) :=
        Real.exp_le_exp.2 (by nlinarith [hτ.le])
      have hu1 : ‖u p τ‖ ≤ 1 := by
        change ‖1 - b (q_fn p * τ)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 b.le_one)]
        exact sub_le_self 1 b.nonneg
      calc Real.exp (-η_u * |τ|) * ‖u p τ‖
          ≤ Real.exp (-(η_u * R)) * 1 := mul_le_mul hexp_le hu1 (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-(η_u * R)) := mul_one _
        _ ≤ ε / 2 := le_of_lt hR_lt
  refine ⟨u, G_p, hu_contAt, fun p ξ τ ↦ ?_, ?_⟩
  · simpa only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
      using hGp_deriv p ξ τ
  · intro hG_contAt
    obtain ⟨u_nz, hu_nz⟩ := exists_ne (0 : Ef)
    have hunz_pos : 0 < ‖u_nz‖ := norm_pos_iff.2 hu_nz
    let v₀ : Ef := (‖u_nz‖⁻¹ : ℝ) • u_nz
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hunz_pos.le), inv_mul_cancel₀ hunz_pos.ne']
    let ξ₀ : ExpWeightedMap 0 Ef :=
      ExpWeightedMap.mkOfBound (fun _ ↦ v₀) continuous_const 1 fun _ ↦ by simp [hv₀_norm]
    have hξ₀_norm : ‖ξ₀‖ ≤ 1 := ExpWeightedMap.norm_mkOfBound_le _ _ _ _
    let z₀ : ExpWeightedMap 0 Ef :=
      ExpWeightedMap.mkOfBound (fun _ ↦ (1 / 2 : ℝ) • v₀) continuous_const 1 fun _ ↦ by
        rw [neg_zero, zero_mul, Real.exp_zero, one_mul, norm_smul, hv₀_norm, Real.norm_eq_abs]
        norm_num
    have hz₀_eq : z₀ = G_p 0 ξ₀ := (hGp_uniq 0 z₀ ξ₀).mp fun τ ↦ by
      refine (hasDerivAt_const τ ((1 / 2 : ℝ) • v₀)).congr_deriv ?_
      have hu0_τ : u 0 τ = 0 := by
        rw [hu0_eq]
        rfl
      change 0 = L (u 0 τ) ((1 / 2 : ℝ) • v₀) + v₀
      rw [hu0_τ]
      simp only [L, add_zero, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul]
      norm_num
    obtain ⟨δ₀, hδ₀_pos, hG_ball⟩ := Metric.continuousAt_iff.1 hG_contAt (1 / 12) (by norm_num)
    let p₁ : ℝ := min (δ₀ / 2) (Real.pi / 2)
    have hp₁_pos : 0 < p₁ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
    have hp₁_ball : dist p₁ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp₁_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hG_diff_lt : ‖G_p p₁ ξ₀ - z₀‖ < 1 / 12 := by
      have hsub_app : (G_p p₁ - G_p 0) ξ₀ = G_p p₁ ξ₀ - z₀ := by
        rw [FunLike.coe_sub, Pi.sub_apply, hz₀_eq]
      rw [← hsub_app]
      have hop_lt : ‖G_p p₁ - G_p 0‖ < 1 / 12 := by simpa [dist_eq_norm] using hG_ball hp₁_ball
      calc ‖(G_p p₁ - G_p 0) ξ₀‖ ≤ ‖G_p p₁ - G_p 0‖ * ‖ξ₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖G_p p₁ - G_p 0‖ * 1 :=
            mul_le_mul_of_nonneg_left hξ₀_norm (norm_nonneg _)
        _ < 1 / 12 := by linarith
    have hsin_p₁_pos : 0 < Real.sin p₁ :=
      Real.sin_pos_of_pos_of_lt_pi hp₁_pos
        ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))
    have hq₁_pos : 0 < q_fn p₁ := mul_pos ha_pos hsin_p₁_pos
    let τ₀ : ℝ := 2 / q_fn p₁
    let T : ℝ := 4 * (M_K + 1)
    have hT_pos : 0 < T := by positivity
    let z₁ : ExpWeightedMap 0 Ef := G_p p₁ ξ₀
    let ψ : ℝ → Ef := fun s ↦ Real.exp (3 * s) • (z₁ (τ₀ + s) - (1 / 3 : ℝ) • v₀)
    have hψ_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt ψ 0 (Icc 0 T) s := by
      intro s hs
      have hq_ge : 2 ≤ |q_fn p₁ * (τ₀ + s)| := by
        have hpos_val : 0 ≤ q_fn p₁ * (τ₀ + s) :=
          mul_nonneg hq₁_pos.le (add_nonneg (div_nonneg zero_le_two hq₁_pos.le) hs.1)
        rw [abs_of_nonneg hpos_val]
        have hmul_τ₀ : q_fn p₁ * τ₀ = 2 := by
          dsimp only [τ₀]
          field_simp [hq₁_pos.ne']
        nlinarith [hs.1]
      have hb0 : b (q_fn p₁ * (τ₀ + s)) = 0 :=
        b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hq_ge)
      have hu1_s : u p₁ (τ₀ + s) = 1 := by
        change 1 - b (q_fn p₁ * (τ₀ + s)) = 1
        rw [hb0, sub_zero]
      have hz₁_d : HasDerivAt (fun r : ℝ ↦ z₁ (τ₀ + r) - (1 / 3 : ℝ) • v₀)
          ((-3 : ℝ) • (z₁ (τ₀ + s) - (1 / 3 : ℝ) • v₀)) s := by
        have hshift : HasDerivAt (fun r : ℝ ↦ τ₀ + r) 1 s :=
          (hasDerivAt_id s).const_add τ₀
        have hd_base := (hGp_deriv p₁ ξ₀ (τ₀ + s)).scomp s hshift
        refine (hd_base.sub_const ((1 / 3 : ℝ) • v₀)).congr_deriv ?_
        rw [one_smul, hu1_s]
        dsimp only [z₁]
        simp only [L, ξ₀, ExpWeightedMap.mkOfBound_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul]
        norm_num
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (3 * r)) (3 * Real.exp (3 * s)) s := by
        have hmul : HasDerivAt (fun r : ℝ ↦ 3 * r) 3 s := by
          simpa using (hasDerivAt_id s).const_mul 3
        exact ((Real.hasDerivAt_exp (3 * s)).comp s hmul).congr_deriv (by ring)
      refine ((hexp_d.smul hz₁_d).congr_deriv ?_).hasDerivWithinAt
      rw [smul_smul, ← add_smul]
      have h0_c : Real.exp (3 * s) * (-3) + 3 * Real.exp (3 * s) = 0 := by ring
      rw [h0_c, zero_smul]
    have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv (C := 0) (fun _ _ ↦ by simp) ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    have hnorm_T : ‖z₁ (τ₀ + T) - (1 / 3 : ℝ) • v₀‖ ≤ 1 / 12 := by
      have hψ0_eq : Real.exp (3 * T) * ‖z₁ (τ₀ + T) - (1 / 3 : ℝ) • v₀‖ =
          ‖z₁ τ₀ - (1 / 3 : ℝ) • v₀‖ := by
        have h1 := congrArg norm hmvt
        simpa [ψ, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] using h1
      have hz₁_τ₀ : ‖z₁ τ₀ - (1 / 3 : ℝ) • v₀‖ ≤ M_K + 1 := by
        have hz₁_le : ‖z₁ τ₀‖ ≤ M_K := by
          have hpt := z₁.exp_neg_mul_norm_apply_le τ₀
          simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hpt
          exact hpt.trans (((G_p p₁).le_opNorm ξ₀).trans
            ((mul_le_mul (hGp_norm p₁) hξ₀_norm (norm_nonneg _) (by linarith)).trans_eq
              (mul_one M_K)))
        have hv_third : ‖(1 / 3 : ℝ) • v₀‖ ≤ 1 := by
          rw [norm_smul, hv₀_norm, Real.norm_eq_abs]
          norm_num
        exact (norm_sub_le _ _).trans (add_le_add hz₁_le hv_third)
      have hexp_ge : 12 * (M_K + 1) ≤ Real.exp (3 * T) := by
        have h1 := Real.add_one_le_exp (3 * T)
        dsimp only [T] at h1 ⊢
        linarith
      have hprod_le : 12 * (M_K + 1) * ‖z₁ (τ₀ + T) - (1 / 3 : ℝ) • v₀‖ ≤ M_K + 1 :=
        (mul_le_mul_of_nonneg_right hexp_ge (norm_nonneg _)).trans (hψ0_eq.le.trans hz₁_τ₀)
      have hMK1_pos : 0 < M_K + 1 := by linarith
      nlinarith
    have hnorm_half : ‖z₁ (τ₀ + T) - (1 / 2 : ℝ) • v₀‖ < 1 / 12 := by
      have hpt := (z₁ - z₀).exp_neg_mul_norm_apply_le (τ₀ + T)
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, ExpWeightedMap.sub_apply] at hpt
      exact hpt.trans_lt hG_diff_lt
    have hgap_sixth : ‖(1 / 2 : ℝ) • v₀ - (1 / 3 : ℝ) • v₀‖ = 1 / 6 := by
      rw [← sub_smul, norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs]
      norm_num
    have htri : ‖(1 / 2 : ℝ) • v₀ - (1 / 3 : ℝ) • v₀‖ ≤
        ‖z₁ (τ₀ + T) - (1 / 2 : ℝ) • v₀‖ + ‖z₁ (τ₀ + T) - (1 / 3 : ℝ) • v₀‖ := by
      rw [norm_sub_rev (z₁ (τ₀ + T)) ((1 / 2 : ℝ) • v₀)]
      exact (congrArg norm (by abel :
        (1 / 2 : ℝ) • v₀ - (1 / 3 : ℝ) • v₀ =
          ((1 / 2 : ℝ) • v₀ - z₁ (τ₀ + T)) + (z₁ (τ₀ + T) - (1 / 3 : ℝ) • v₀))).le.trans
        (norm_add_le _ _)
    linarith

end GreenWitnesses

end Dynamics
