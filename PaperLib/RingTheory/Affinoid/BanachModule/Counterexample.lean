module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.RingTheory.Huber.BanachModule.CompletedTensor
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

import PaperLib.RingTheory.Affinoid.BanachModule.Basic
import PaperLib.RingTheory.Affinoid.BanachModule.CompletedTensor
import TauCeti.RingTheory.Huber.Padic.Field
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Sharpness Counterexample and `ℚ_[p]` Non-Vacuity Witnesses for Completed Module Tensor Products

We prove sharpness of the module-finiteness hypothesis in the no-completion comparison theorem on
the non-finitely-generated Banach module `C₀(ℕ, K)` under the diagonal `K⟨X₁⟩`-action
`X₁ ↦ (ϖ^{n+1})_{n ∈ ℕ}` (`0 < ‖ϖ‖ < 1`): the algebraic tensor product
`(K⟨X₁⟩ ⧸ (X₁)) ⊗[K⟨X₁⟩] C₀(ℕ, K)` is nontrivial (witnessed by `(1 mod X₁) ⊗ₜ w*` with
`w*(n) = ϖ^{⌊n/2⌋}`), while
`TauCeti.Huber.BanachModule.CompletedTensor K⟨X₁⟩ (K⟨X₁⟩ ⧸ (X₁)) C₀(ℕ, K)` is a subsingleton, so
`toCompletion` is not injective. We also provide domain-authentic `[Nontrivial]` positive and
negative witnesses over `ℚ_[p]`. All results are proved under standard Lean axioms.

## Main declarations

* `Huber.BanachModule.CompletedTensor.restrictedX0`,
  `Huber.BanachModule.CompletedTensor.coe_restrictedX0`,
  `Huber.BanachModule.CompletedTensor.norm_pow_succ_le_one`,
  `Huber.BanachModule.CompletedTensor.halfPowZeroAtInfty`,
  `Huber.BanachModule.CompletedTensor.halfPowZeroAtInfty_apply`,
  `Huber.BanachModule.CompletedTensor.tateZeroAtInftyModule`,
  `Huber.BanachModule.CompletedTensor.tateZeroAtInftyModule_smul_apply`,
  `Huber.BanachModule.CompletedTensor.tateZeroAtInftyModule_X_smul_apply`,
  `Huber.BanachModule.CompletedTensor.continuousSMul_tateZeroAtInftyModule`,
  `Huber.BanachModule.CompletedTensor.halfPowZeroAtInfty_not_mem_X_smul`,
  `Huber.BanachModule.CompletedTensor.mk_one_tmul_halfPowZeroAtInfty_ne_zero`,
  `Huber.BanachModule.CompletedTensor.nontrivial_quotientX_tensor_zeroAtInfty`,
  `Huber.BanachModule.CompletedTensor.subsingleton_completedTensor_quotientX_zeroAtInfty`,
  `Huber.BanachModule.CompletedTensor.not_injective_toCompletion_quotientX_zeroAtInfty`,
  `Huber.BanachModule.CompletedTensor.exists_padic_nontrivial_bijective_toCompletion`,
  `Huber.BanachModule.CompletedTensor.exists_padic_nontrivial_not_injective_toCompletion`.
-/

public section

open Filter TensorProduct Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Huber.BanachModule.CompletedTensor

open TauCeti (IsAffinoidAlgebra isAffinoidAlgebra_tate)
open TauCeti.Huber (IsNaturallyComplete IsTateRing)
open TauCeti.Huber.BanachModule.CompletedTensor

section Counterexample

open MvPowerSeries

local notation "Tate₁ " K:max => IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))

/-- The coordinate variable `X₁` inside the one-variable Tate algebra `K⟨X₁⟩`. -/
noncomputable def restrictedX0 (K : Type*) [NormedCommRing K] [IsUltrametricDist K] : Tate₁ K :=
  ⟨X 0, isRestricted_X (fun _ : Fin 1 ↦ (1 : ℝ)) 0⟩

/-- Coercion of `restrictedX0 K` to `MvPowerSeries (Fin 1) K` equals `X 0`. -/
@[simp, grind =]
theorem coe_restrictedX0 (K : Type*) [NormedCommRing K] [IsUltrametricDist K] :
    ((restrictedX0 K : Tate₁ K) : MvPowerSeries (Fin 1) K) = X 0 := (rfl)

section FieldEstimates

variable {K : Type*} [NontriviallyNormedField K]

/-- Bound `‖ϖ ^ (n + 1)‖ ≤ 1` when `‖ϖ‖ ≤ 1` for unit-radius restricted power series evaluation. -/
theorem norm_pow_succ_le_one {ϖ : K} (hϖ1 : ‖ϖ‖ ≤ 1) (n : ℕ) :
    ∀ _ : Fin 1, ‖ϖ ^ (n + 1)‖ ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := fun _ ↦ by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg ϖ) hϖ1

private theorem tendsto_halfPow_cofinite {ϖ : K} (hϖ1 : ‖ϖ‖ < 1) :
    Tendsto (fun n : ℕ ↦ ϖ ^ (n / 2)) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)

/-- **The half-exponent sequence** `w*(n) := ϖ^{⌊n/2⌋}` in `C₀(ℕ, K)` for `‖ϖ‖ < 1`. -/
noncomputable def halfPowZeroAtInfty (ϖ : K) (hϖ1 : ‖ϖ‖ < 1) : C₀(ℕ, K) :=
  mkOfDiscrete (fun n ↦ ϖ ^ (n / 2)) (tendsto_halfPow_cofinite hϖ1)

/-- Evaluating `halfPowZeroAtInfty ϖ hϖ1` at `n` yields `ϖ ^ (n / 2)`. -/
@[simp, grind =]
theorem halfPowZeroAtInfty_apply (ϖ : K) (hϖ1 : ‖ϖ‖ < 1) (n : ℕ) :
    halfPowZeroAtInfty ϖ hϖ1 n = ϖ ^ (n / 2) := by simp [halfPowZeroAtInfty]

end FieldEstimates

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private noncomputable def evalAtPowSucc (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) (n : ℕ) : Tate₁ K →+* K :=
  restrictedEval₂ (RingHom.id K) (fun _ : Fin 1 ↦ ϖ ^ (n + 1)) (fun _ ↦ le_rfl)
    (norm_pow_succ_le_one hϖ1 n)

private theorem tendsto_evalAtPowSucc_mul (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) (f : Tate₁ K) (w : C₀(ℕ, K)) :
    Tendsto (fun n ↦ evalAtPowSucc ϖ hϖ1 n f * w n) cofinite (𝓝 0) := by
  have _ : ∀ _ : Fin 1, Fact (0 < (1 : ℝ)) := fun _ ↦ ⟨zero_lt_one⟩
  have hlim : Tendsto (fun n ↦ ‖f‖ * ‖w n‖) cofinite (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖f‖)).mul w.tendsto_cofinite.norm
  exact squeeze_zero_norm (fun n ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_restrictedEval₂_le _ _ _ _ f) (norm_nonneg _)) hlim

private noncomputable def tateSMulFun (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) (f : Tate₁ K) (w : C₀(ℕ, K)) :
    C₀(ℕ, K) :=
  mkOfDiscrete (fun n ↦ evalAtPowSucc ϖ hϖ1 n f * w n) (tendsto_evalAtPowSucc_mul ϖ hϖ1 f w)

/-- **Coordinatewise `K⟨X₁⟩`-module structure on `C₀(ℕ, K)`** where `f ∈ K⟨X₁⟩` acts on the `n`-th
coordinate by `f(ϖ^{n+1}) * w n`. -/
@[instance_reducible]
noncomputable def tateZeroAtInftyModule (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) : Module (Tate₁ K) C₀(ℕ, K) where
  smul := tateSMulFun ϖ hϖ1
  one_smul w := by ext n; change tateSMulFun ϖ hϖ1 1 w n = w n; simp [tateSMulFun, evalAtPowSucc]
  mul_smul f g w := by
    ext n; change tateSMulFun ϖ hϖ1 (f * g) w n = tateSMulFun ϖ hϖ1 f (tateSMulFun ϖ hϖ1 g w) n
    simp [tateSMulFun, evalAtPowSucc, mul_assoc]
  smul_zero f := by ext n; change tateSMulFun ϖ hϖ1 f 0 n = 0; simp [tateSMulFun]
  smul_add f v w := by
    ext n; change tateSMulFun ϖ hϖ1 f (v + w) n = tateSMulFun ϖ hϖ1 f v n + tateSMulFun ϖ hϖ1 f w n
    simp [tateSMulFun, mul_add]
  add_smul f g w := by
    ext n; change tateSMulFun ϖ hϖ1 (f + g) w n = tateSMulFun ϖ hϖ1 f w n + tateSMulFun ϖ hϖ1 g w n
    simp [tateSMulFun, evalAtPowSucc, add_mul]
  zero_smul w := by ext n; change tateSMulFun ϖ hϖ1 0 w n = 0; simp [tateSMulFun, evalAtPowSucc]

/-- Pointwise evaluation formula for `tateZeroAtInftyModule`. -/
theorem tateZeroAtInftyModule_smul_apply (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1)
    (f : Tate₁ K) (w : C₀(ℕ, K)) (n : ℕ) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (tateZeroAtInftyModule ϖ hϖ1).toSMul) f w n =
      restrictedEval₂ (RingHom.id K) (fun _ : Fin 1 ↦ ϖ ^ (n + 1)) (fun _ ↦ le_rfl)
        (norm_pow_succ_le_one hϖ1 n) f * w n := by
  let _ := tateZeroAtInftyModule ϖ hϖ1
  simp [HSMul.hSMul, SMul.smul, tateSMulFun, evalAtPowSucc]

/-- Under `tateZeroAtInftyModule`, `X₁` acts by `(X₁ • w) n = ϖ^{n+1} w n`. -/
theorem tateZeroAtInftyModule_X_smul_apply (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) (w : C₀(ℕ, K)) (n : ℕ) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (tateZeroAtInftyModule ϖ hϖ1).toSMul)
        (restrictedX0 K) w n = ϖ ^ (n + 1) * w n := by
  have hX : restrictedX0 K =
      ⟨X 0, MvPowerSeries.isRestricted_monomial (fun _ : Fin 1 ↦ (1 : ℝ))
        (Finsupp.single 0 1) (1 : K)⟩ := Subtype.ext rfl
  rw [tateZeroAtInftyModule_smul_apply, hX, restrictedEval₂_X]

/-- The diagonal `K⟨X₁⟩`-action `tateZeroAtInftyModule` on `C₀(ℕ, K)` is contractive (`‖f • w‖ ≤
‖f‖ * ‖w‖`), hence jointly continuous. -/
theorem continuousSMul_tateZeroAtInftyModule (ϖ : K) (hϖ1 : ‖ϖ‖ ≤ 1) :
    @ContinuousSMul (Tate₁ K) C₀(ℕ, K) (tateZeroAtInftyModule ϖ hϖ1).toSMul _ _ := by
  let _ := tateZeroAtInftyModule ϖ hϖ1
  have _ : ∀ _ : Fin 1, Fact (0 < (1 : ℝ)) := fun _ ↦ ⟨zero_lt_one⟩
  have : IsBoundedSMul (Tate₁ K) C₀(ℕ, K) :=
    IsBoundedSMul.of_norm_smul_le fun f w ↦ (norm_le (by positivity)).mpr fun n ↦ by
      rw [tateZeroAtInftyModule_smul_apply, norm_mul]
      exact mul_le_mul (norm_restrictedEval₂_le _ _ _ _ f) (norm_coe_le_norm w n)
        (norm_nonneg _) (norm_nonneg _)
  infer_instance

/-- When `0 < ‖ϖ‖` and `‖ϖ‖ < 1`, `halfPowZeroAtInfty ϖ hϖ1` does not lie in `X₁ • C₀(ℕ, K)`. -/
theorem halfPowZeroAtInfty_not_mem_X_smul {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (u : C₀(ℕ, K)) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (tateZeroAtInftyModule ϖ hϖ1.le).toSMul)
      (restrictedX0 K) u ≠ halfPowZeroAtInfty ϖ hϖ1 := by
  let _ := tateZeroAtInftyModule ϖ hϖ1.le
  intro hu
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have heven : Tendsto (fun m : ℕ ↦ u (2 * m)) atTop (𝓝 0) := by
    have hcof := u.tendsto_cofinite; rw [Nat.cofinite_eq_atTop] at hcof
    exact hcof.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  obtain ⟨m, hm⟩ := (heven.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists
  have hm_norm : ‖u (2 * m)‖ < 1 := mem_ball_zero_iff.mp hm
  have hcoord : ϖ ^ (2 * m + 1) * u (2 * m) = ϖ ^ m := by
    have h := congrFun (congrArg DFunLike.coe hu) (2 * m)
    rwa [tateZeroAtInftyModule_X_smul_apply, halfPowZeroAtInfty_apply,
      Nat.mul_div_right m two_pos] at h
  have hone : ϖ ^ (m + 1) * u (2 * m) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero m hϖ_ne)
    calc ϖ ^ m * (ϖ ^ (m + 1) * u (2 * m))
        = ϖ ^ (2 * m + 1) * u (2 * m) := by rw [← mul_assoc, ← pow_add]; ring_nf
      _ = ϖ ^ m * 1 := by rw [hcoord, mul_one]
  have hnorm1 : (1 : ℝ) = ‖ϖ‖ ^ (m + 1) * ‖u (2 * m)‖ := by
    simpa [norm_mul, norm_pow] using congrArg norm hone.symm
  have hlt : ‖ϖ‖ ^ (m + 1) * ‖u (2 * m)‖ < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg ϖ) hϖ1.le) (norm_nonneg _)).trans_lt
      (by rwa [one_mul])
  linarith

/-- In `(K⟨X₁⟩ ⧸ (X₁)) ⊗[K⟨X₁⟩] C₀(ℕ, K)`, the pure tensor `(1 mod X₁) ⊗ₜ w*` is nonzero. -/
theorem mk_one_tmul_halfPowZeroAtInfty_ne_zero {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    @TensorProduct.tmul (Tate₁ K) _ (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) C₀(ℕ, K) _ _ _
      (tateZeroAtInftyModule ϖ hϖ1.le) (Ideal.Quotient.mk (Ideal.span {restrictedX0 K}) 1)
      (halfPowZeroAtInfty ϖ hϖ1) ≠ 0 := by
  let _ := tateZeroAtInftyModule ϖ hϖ1.le
  set I : Ideal (Tate₁ K) := Ideal.span {restrictedX0 K}
  let S : Submodule (Tate₁ K) C₀(ℕ, K) :=
    LinearMap.range (LinearMap.lsmul (Tate₁ K) C₀(ℕ, K) (restrictedX0 K))
  let β : (Tate₁ K ⧸ I) →ₗ[Tate₁ K] C₀(ℕ, K) →ₗ[Tate₁ K] C₀(ℕ, K) ⧸ S :=
    Submodule.liftQ I ((LinearMap.lsmul (Tate₁ K) C₀(ℕ, K)).compr₂ S.mkQ) fun f hf ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      ext w
      change S.mkQ ((c * restrictedX0 K) • w) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨c • w, by simp [mul_smul]⟩
  intro hzero
  have hquot : S.mkQ (halfPowZeroAtInfty ϖ hϖ1) = 0 := by
    have h := congrArg (TensorProduct.lift β) hzero
    rw [map_zero, TensorProduct.lift.tmul] at h
    have hβ : β (Ideal.Quotient.mk I 1) (halfPowZeroAtInfty ϖ hϖ1) =
        S.mkQ (halfPowZeroAtInfty ϖ hϖ1) := by
      have hβ1 : β (Submodule.Quotient.mk 1) =
          (LinearMap.lsmul (Tate₁ K) C₀(ℕ, K)).compr₂ S.mkQ 1 := Submodule.liftQ_apply _ _ 1
      have h1 : Ideal.Quotient.mk I 1 = (Submodule.Quotient.mk 1 : Tate₁ K ⧸ I) := rfl
      rw [h1, hβ1, LinearMap.compr₂_apply, LinearMap.lsmul_apply, one_smul]
    exact hβ.symm.trans h
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero S).mp hquot
  exact halfPowZeroAtInfty_not_mem_X_smul hϖ0 hϖ1 u hu

/-- **Nontriviality of the algebraic tensor product `(K⟨X₁⟩ ⧸ (X₁)) ⊗[K⟨X₁⟩] C₀(ℕ, K)`.** -/
theorem nontrivial_quotientX_tensor_zeroAtInfty {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    Nontrivial (@TensorProduct (Tate₁ K) _ (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) C₀(ℕ, K) _ _ _
      (tateZeroAtInftyModule ϖ hϖ1.le)) :=
  let _ := tateZeroAtInftyModule ϖ hϖ1.le
  ⟨⟨_, 0, mk_one_tmul_halfPowZeroAtInfty_ne_zero hϖ0 hϖ1⟩⟩

/-- **Vanishing of the completed tensor product `(K⟨X₁⟩ ⧸ (X₁)) ⊗̂_{K⟨X₁⟩} C₀(ℕ, K)`.** -/
theorem subsingleton_completedTensor_quotientX_zeroAtInfty {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    Subsingleton (@TauCeti.Huber.BanachModule.CompletedTensor (Tate₁ K) _ _
      (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) _ _
      (moduleTopology (Tate₁ K) (Tate₁ K ⧸ Ideal.span {restrictedX0 K}))
      C₀(ℕ, K) _ (tateZeroAtInftyModule ϖ hϖ1.le) _) := by
  set I : Ideal (Tate₁ K) := Ideal.span {restrictedX0 K}
  let _ : TopologicalSpace (Tate₁ K ⧸ I) := moduleTopology (Tate₁ K) (Tate₁ K ⧸ I)
  let _ := tateZeroAtInftyModule ϖ hϖ1.le
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have hT_mk_one : restrictedX0 K • (Ideal.Quotient.mk I 1 : Tate₁ K ⧸ I) = 0 := by
    change Ideal.Quotient.mk I (restrictedX0 K * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hsingle (n : ℕ) (b : K) :
      tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) (Ideal.Quotient.mk I 1) (single n b) = 0 := by
    have hpre : restrictedX0 K • single n ((ϖ ^ (n + 1))⁻¹ * b) = single n b := by
      ext k; rw [tateZeroAtInftyModule_X_smul_apply]
      by_cases hk : k = n
      · subst hk; simp [mul_inv_cancel_left₀ (pow_ne_zero (k + 1) hϖ_ne)]
      · simp [hk]
    rw [← hpre, map_smul, ← LinearMap.map_smul₂, hT_mk_one, map_zero, LinearMap.zero_apply]
  have hmk_one (w : C₀(ℕ, K)) :
      tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) (Ideal.Quotient.mk I 1) w = 0 := by
    have hφ_cont : Continuous (fun u ↦
        tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) (Ideal.Quotient.mk I 1) u) :=
      (continuous_tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K)).comp
        (continuous_const.prodMk continuous_id)
    have hsum := (ZeroAtInftyContinuousMap.hasSum_single w).map
      (tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) (Ideal.Quotient.mk I 1)).toAddMonoidHom hφ_cont
    have hsum0 : HasSum
        (fun _ : ℕ ↦
          (0 : TauCeti.Huber.BanachModule.CompletedTensor (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K)))
        (tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) (Ideal.Quotient.mk I 1) w) := by
      simpa only [Function.comp_def, LinearMap.toAddMonoidHom_coe, hsingle] using hsum
    exact (hasSum_zero.unique hsum0).symm
  have htmul (m : Tate₁ K ⧸ I) (w : C₀(ℕ, K)) :
      tmul (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K) m w = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    have ha : (Ideal.Quotient.mk I a : Tate₁ K ⧸ I) = a • Ideal.Quotient.mk I 1 := by
      change Ideal.Quotient.mk I a = Ideal.Quotient.mk I (a * 1); rw [mul_one]
    rw [ha, LinearMap.map_smul₂, hmk_one w, smul_zero]
  have hid : ContinuousLinearMap.id (Tate₁ K)
      (TauCeti.Huber.BanachModule.CompletedTensor (Tate₁ K) (Tate₁ K ⧸ I) C₀(ℕ, K)) = 0 := by
    ext m w; simp [htmul]
  exact Subsingleton.intro fun x y ↦ by
    have hx : x = 0 := by simpa using DFunLike.congr_fun hid x
    have hy : y = 0 := by simpa using DFunLike.congr_fun hid y
    rw [hx, hy]

/-- **Sharpness of module finiteness in the no-completion theorem.** -/
theorem not_injective_toCompletion_quotientX_zeroAtInfty {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    ¬ Function.Injective (@toCompletion (Tate₁ K) _ _
      (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) _ _
      (moduleTopology (Tate₁ K) (Tate₁ K ⧸ Ideal.span {restrictedX0 K}))
      C₀(ℕ, K) _ (tateZeroAtInftyModule ϖ hϖ1.le) _) := by
  let _ : TopologicalSpace (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) :=
    moduleTopology (Tate₁ K) (Tate₁ K ⧸ Ideal.span {restrictedX0 K})
  let _ := tateZeroAtInftyModule ϖ hϖ1.le
  have : Subsingleton
      (TauCeti.Huber.BanachModule.CompletedTensor
        (Tate₁ K) (Tate₁ K ⧸ Ideal.span {restrictedX0 K}) C₀(ℕ, K)) :=
    subsingleton_completedTensor_quotientX_zeroAtInfty hϖ0 hϖ1
  exact fun hinj ↦ mk_one_tmul_halfPowZeroAtInfty_ne_zero hϖ0 hϖ1 (hinj (Subsingleton.elim _ _))

/-- **Domain-authentic `[Nontrivial]` positive witness over `ℚ_[p]`**: on `A = ℚ_[p]⟨X₁⟩` and
`M = A ⧸ (X₁)`, both `A` and `M` are nontrivial, `M` is naturally complete, and `toCompletion A M M`
is a bijection between nontrivial modules. -/
theorem exists_padic_nontrivial_bijective_toCompletion (p : ℕ) [Fact p.Prime] :
    Nontrivial (Tate₁ ℚ_[p]) ∧
      Nontrivial (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}) ∧
      IsNaturallyComplete (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}) ∧
      Nontrivial (TauCeti.Huber.BanachModule.CompletedTensor (Tate₁ ℚ_[p])
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]})
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]})) ∧
      Function.Bijective (toCompletion (Tate₁ ℚ_[p])
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]})
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]})) := by
  set I : Ideal (Tate₁ ℚ_[p]) := Ideal.span {restrictedX0 ℚ_[p]}
  have hA : IsAffinoidAlgebra ℚ_[p] (Tate₁ ℚ_[p]) := isAffinoidAlgebra_tate
  let ev0 : Tate₁ ℚ_[p] →+* ℚ_[p] :=
    restrictedEval₂ (RingHom.id ℚ_[p]) (fun _ : Fin 1 ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  have hevT : ev0 (restrictedX0 ℚ_[p]) = 0 := by
    have hT : restrictedX0 ℚ_[p] =
        ⟨X 0, MvPowerSeries.isRestricted_monomial (fun _ : Fin 1 ↦ (1 : ℝ))
          (Finsupp.single 0 1) (1 : ℚ_[p])⟩ := Subtype.ext rfl
    rw [hT]; exact restrictedEval₂_X (RingHom.id ℚ_[p]) (fun _ : Fin 1 ↦ 0) _ _ 0
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : Tate₁ ℚ_[p]) ∈ I)
    have := congrArg ev0 hc; simp [hevT] at this
  have : Nontrivial (Tate₁ ℚ_[p] ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have hbij : Function.Bijective
      (toCompletion (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ I) (Tate₁ ℚ_[p] ⧸ I)) := by
    have := hA.isNoetherianRing
    have := IsTateRing.of_normedAlgebra ℚ_[p] (Tate₁ ℚ_[p])
    exact toCompletion_bijective_of_finite (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ I) (Tate₁ ℚ_[p] ⧸ I)
  have hnon0 : (1 : Tate₁ ℚ_[p] ⧸ I) ⊗ₜ[Tate₁ ℚ_[p]] (1 : Tate₁ ℚ_[p] ⧸ I) ≠ 0 := by
    intro h0
    have h := congrArg (TensorProduct.lift
      (LinearMap.mul (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ I))) h0
    simp only [map_zero, TensorProduct.lift.tmul, LinearMap.mul_apply', mul_one] at h
    exact one_ne_zero h
  have : Nontrivial ((Tate₁ ℚ_[p] ⧸ I) ⊗[Tate₁ ℚ_[p]] (Tate₁ ℚ_[p] ⧸ I)) := ⟨⟨_, 0, hnon0⟩⟩
  exact ⟨inferInstance, inferInstance, IsAffinoidAlgebra.isNaturallyComplete_of_finite hA,
    (Equiv.ofBijective _ hbij).symm.nontrivial, hbij⟩

/-- **Domain-authentic `[Nontrivial]` negative witness over `ℚ_[p]`**: on `A = ℚ_[p]⟨X₁⟩`,
`M = A ⧸ (X₁)`, and `W = C₀(ℕ, ℚ_[p])` with `ϖ = p`, `W` and `M ⊗[A] W` are nontrivial with
`ContinuousSMul A W`, yet `TauCeti.Huber.BanachModule.CompletedTensor A M W` is a subsingleton and
`toCompletion A M W` is not injective. -/
theorem exists_padic_nontrivial_not_injective_toCompletion (p : ℕ) [Fact p.Prime] :
    Nontrivial C₀(ℕ, ℚ_[p]) ∧
      @ContinuousSMul (Tate₁ ℚ_[p]) C₀(ℕ, ℚ_[p])
        (tateZeroAtInftyModule (p : ℚ_[p]) Padic.norm_p_lt_one.le).toSMul _ _ ∧
      Nontrivial (@TensorProduct (Tate₁ ℚ_[p]) _
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}) C₀(ℕ, ℚ_[p]) _ _ _
        (tateZeroAtInftyModule (p : ℚ_[p]) Padic.norm_p_lt_one.le)) ∧
      Subsingleton (@TauCeti.Huber.BanachModule.CompletedTensor (Tate₁ ℚ_[p]) _ _
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}) _ _
        (moduleTopology (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}))
        C₀(ℕ, ℚ_[p]) _ (tateZeroAtInftyModule (p : ℚ_[p]) Padic.norm_p_lt_one.le) _) ∧
      ¬ Function.Injective (@toCompletion (Tate₁ ℚ_[p]) _ _
        (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}) _ _
        (moduleTopology (Tate₁ ℚ_[p]) (Tate₁ ℚ_[p] ⧸ Ideal.span {restrictedX0 ℚ_[p]}))
        C₀(ℕ, ℚ_[p]) _ (tateZeroAtInftyModule (p : ℚ_[p]) Padic.norm_p_lt_one.le) _) := by
  have hp0 : 0 < ‖(p : ℚ_[p])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hW : Nontrivial C₀(ℕ, ℚ_[p]) := ⟨⟨single 0 1, 0, by simp⟩⟩
  exact ⟨hW, continuousSMul_tateZeroAtInftyModule (p : ℚ_[p]) hp1.le,
    nontrivial_quotientX_tensor_zeroAtInfty hp0 hp1,
    subsingleton_completedTensor_quotientX_zeroAtInfty hp0 hp1,
    not_injective_toCompletion_quotientX_zeroAtInfty hp0 hp1⟩

end Counterexample

end Huber.BanachModule.CompletedTensor

end
