module

public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import PaperLib.Analysis.PDE.EulerAlignment.KernelMollification
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.Dynamics.Flow.TimeDependent

/-!
# Local Smooth Existence for the Periodic 1D Euler-Alignment System with Smooth Kernels

Local-in-time existence of `C^∞` spatially `1`-periodic solutions to the one-dimensional periodic
Euler-alignment system for smooth nonnegative `1`-periodic communication kernels `ψ_per`, with
kernel-regularity-independent existence time `T₁` and uniform bounds on the density `ρ`, effective
flux `G = u_x + ψ * ρ`, and velocity `u` depending only on the kernel mass `Mψ`, initial density
bound `R`, initial velocity derivative bound `U`, and `sup |u₀|`, proved under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.exists_smooth_sol_smooth_kernel`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section BanachCalculusHelpers

private abbrev UnitInterval : Type := Set.Icc (-1 / 2 : ℝ) (1 / 2)

private abbrev PhaseSpace : Type := C(UnitInterval, ℝ) × C(UnitInterval, ℝ)

private noncomputable abbrev projUnit : ℝ → UnitInterval :=
  Set.projIcc (-1 / 2 : ℝ) (1 / 2) (by norm_num)

private lemma coe_projUnit_of_mem {β : ℝ} (hβ : β ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (projUnit β : ℝ) = β := by
  simp [projUnit, Set.projIcc_of_mem (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hβ]

private lemma abs_sub_apply_le {f g : C(UnitInterval, ℝ)} (α : UnitInterval) :
    |f α - g α| ≤ ‖f - g‖ := by
  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - g) α

private lemma abs_integral_le_of_bound {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f)
    (hC : ∀ β ∈ Icc (-1 / 2 : ℝ) (1 / 2), |f β| ≤ C) :
    |∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β| ≤ C :=
  (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
    (intervalIntegral.integral_mono_on (by norm_num) (hf.abs.intervalIntegrable _ _)
      intervalIntegrable_const hC).trans_eq (by simp; ring)

private lemma abs_integral_sub_le_of_bound {f g : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hC : ∀ β ∈ Icc (-1 / 2 : ℝ) (1 / 2), |f β - g β| ≤ C) :
    |(∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β) - ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g β| ≤ C := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact abs_integral_le_of_bound (hf.sub hg) hC

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Da Db A₂ B₁ : ℝ}
    (ha : |a₁ - a₂| ≤ Da) (hb : |b₁ - b₂| ≤ Db) (ha₂ : |a₂| ≤ A₂) (hb₁ : |b₁| ≤ B₁)
    (hA₂ : 0 ≤ A₂) : |a₁ * b₁ - a₂ * b₂| ≤ Da * B₁ + A₂ * Db := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  refine le_trans (by simpa [abs_mul] using abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂)))
    (add_le_add (mul_le_mul ha hb₁ (abs_nonneg _) (le_trans (abs_nonneg _) ha))
      (mul_le_mul ha₂ hb (abs_nonneg _) hA₂))

private noncomputable def evalUnitCLM (α : UnitInterval) : C(UnitInterval, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa [one_mul] using ContinuousMap.norm_coe_le_norm f α)

private noncomputable def constUnitCLM : ℝ →L[ℝ] C(UnitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ContinuousMap.const UnitInterval c
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    1 (fun c ↦ by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun _ ↦ by simp)

private noncomputable def intUnitCLM : C(UnitInterval, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (projUnit β)
      map_add' := fun g₁ g₂ ↦ intervalIntegral.integral_add
        ((g₁.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g₂.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c g ↦ by simp [smul_eq_mul] }
    1 (fun g ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_integral_le_of_bound (g.continuous.comp continuous_projIcc) fun β _ ↦ by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g (projUnit β))

private noncomputable def intUnitProdCLM :
    C(UnitInterval × UnitInterval, ℝ) →L[ℝ] C(UnitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun α ↦ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (α, projUnit β), by
          rw [Metric.continuous_iff]; intro α ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
            (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (by positivity)
          refine ⟨δ, hδ_pos, fun α' hα' ↦ lt_of_le_of_lt ?_ (by linarith : ε / 2 < ε)⟩
          rw [Real.dist_eq]
          refine abs_integral_sub_le_of_bound
            (g.continuous.comp (continuous_const.prodMk continuous_projIcc))
            (g.continuous.comp (continuous_const.prodMk continuous_projIcc)) fun β _ ↦
            le_of_lt (by simpa [Real.dist_eq] using hδ (show dist (α', projUnit β) (α, projUnit β) <
              δ by simpa [Prod.dist_eq, dist_self, max_eq_left hδ_pos.le] using hα'))⟩
      map_add' := fun g₁ g₂ ↦ by
        ext α; exact intervalIntegral.integral_add
          ((g₁.continuous.comp (continuous_const.prodMk continuous_projIcc)).intervalIntegrable _ _)
          ((g₂.continuous.comp (continuous_const.prodMk continuous_projIcc)).intervalIntegrable _ _)
      map_smul' := fun c g ↦ by ext α; simp [smul_eq_mul] }
    1 (fun g ↦ by
      refine ((ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun α ↦ ?_).trans_eq (one_mul _).symm
      rw [Real.norm_eq_abs]
      exact abs_integral_le_of_bound
        (g.continuous.comp (continuous_const.prodMk continuous_projIcc)) fun β _ ↦ by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g (α, projUnit β))

private noncomputable def pairToQuadCLM :
    PhaseSpace →L[ℝ] C(UnitInterval × UnitInterval, ℝ × ℝ × ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        ⟨fun q ↦ (p.1 q.1 - p.1 q.2, p.2 q.2, p.2 q.1, 0),
          ((p.1.continuous.comp continuous_fst).sub (p.1.continuous.comp continuous_snd)).prodMk
            ((p.2.continuous.comp continuous_snd).prodMk
              ((p.2.continuous.comp continuous_fst).prodMk continuous_const))⟩
      map_add' := fun _ _ ↦ by ext q <;> simp [sub_add_sub_comm]
      map_smul' := fun _ _ ↦ by ext q <;> simp [mul_sub] }
    2 (fun p ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q ↦ ?_
      change ‖(p.1 q.1 - p.1 q.2, p.2 q.2, p.2 q.1, (0 : ℝ))‖ ≤ 2 * ‖p‖
      simp only [Prod.norm_def, norm_zero]
      have hp1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
      have hp2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
      exact max_le (by linarith [norm_sub_le (p.1 q.1) (p.1 q.2),
          ContinuousMap.norm_coe_le_norm p.1 q.1, ContinuousMap.norm_coe_le_norm p.1 q.2])
        (max_le (by linarith [ContinuousMap.norm_coe_le_norm p.2 q.2, norm_nonneg p.2])
          (max_le (by linarith [ContinuousMap.norm_coe_le_norm p.2 q.1, norm_nonneg p.2])
            (by positivity))))

private noncomputable def pairToTripleCLM : PhaseSpace →L[ℝ] C(UnitInterval, ℝ × ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        ⟨fun β ↦ (p.1 β, p.2 β, 0), p.1.continuous.prodMk (p.2.continuous.prodMk continuous_const)⟩
      map_add' := fun _ _ ↦ by ext β <;> simp
      map_smul' := fun _ _ ↦ by ext β <;> simp }
    1 (fun p ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun β ↦ ?_
      change ‖(p.1 β, p.2 β, (0 : ℝ))‖ ≤ ‖p‖
      simp only [Prod.norm_def, norm_zero]
      exact max_le ((ContinuousMap.norm_coe_le_norm p.1 β).trans (le_max_left _ _))
        (max_le ((ContinuousMap.norm_coe_le_norm p.2 β).trans (le_max_right _ _)) (norm_nonneg p)))

private lemma lipschitz_of_abs_deriv_le {f : ℝ → ℝ} {L : ℝ}
    (hf : ContDiff ℝ 1 f) (hd : ∀ x : ℝ, |deriv f x| ≤ L) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deriv f) (s := univ) (C := L)
    (fun z _ ↦ ((hf.differentiable one_ne_zero) z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hd z) convex_univ (mem_univ y) (mem_univ x)

private lemma deriv_eq_one_of_eq_id_on {θ : ℝ → ℝ} {M v : ℝ}
    (hθ : ∀ w : ℝ, |w| ≤ M → θ w = w) (hv : |v| < M) : deriv θ v = 1 := by
  have hev : θ =ᶠ[𝓝 v] id := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hv] with w hw
    exact hθ w (le_of_lt hw)
  rw [hev.deriv_eq, deriv_id]

private lemma hasDerivAt_comp_pair {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {t g' : ℝ}
    (hF : DifferentiableAt ℝ F (t, g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ F (τ, g τ))
      (deriv (fun τ ↦ F (τ, g t)) t + deriv (fun y ↦ F (t, y)) (g t) * g') t := by
  have hdt : deriv (fun τ ↦ F (τ, g t)) t = fderiv ℝ F (t, g t) (1, 0) := by
    simpa [Function.comp_def] using
      (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (g t)))).deriv
  have hdx : deriv (fun y ↦ F (t, y)) (g t) = fderiv ℝ F (t, g t) (0, 1) := by
    simpa [Function.comp_def] using
      (hF.hasFDerivAt.comp_hasDerivAt (g t)
        ((hasDerivAt_const (g t) t).prodMk (hasDerivAt_id (g t)))).deriv
  have hlin : fderiv ℝ F (t, g t) (1, g') =
      deriv (fun τ ↦ F (τ, g t)) t + deriv (fun y ↦ F (t, y)) (g t) * g' := by
    have hsplit : (1, g') = ((1 : ℝ), (0 : ℝ)) + g' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hdt, hdx, mul_comm]
  rw [← hlin]
  simpa [Function.comp_def] using hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hg)

private lemma symmetric_mixed_partial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t α : ℝ) :
    HasDerivAt (fun τ ↦ deriv (fun β ↦ f (τ, β)) α)
      (deriv (fun β ↦ deriv (fun τ ↦ f (τ, β)) t) α) t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdt : ∀ τ β : ℝ, deriv (fun σ ↦ f (σ, β)) τ = fderiv ℝ f (τ, β) (1, 0) := fun τ β ↦ by
    simpa [Function.comp_def] using
      (((hf1.differentiable one_ne_zero (τ, β)).hasFDerivAt).comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ β))).deriv
  have hdα : ∀ τ β : ℝ, deriv (fun γ ↦ f (τ, γ)) β = fderiv ℝ f (τ, β) (0, 1) := fun τ β ↦ by
    simpa [Function.comp_def] using
      (((hf1.differentiable one_ne_zero (τ, β)).hasFDerivAt).comp_hasDerivAt β
        ((hasDerivAt_const β τ).prodMk (hasDerivAt_id β))).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (t, α) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (t, α)
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ f (τ, α) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (t, α) (1, 0) (0, 1)) t := by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ (0,
      1)).hasFDerivAt.comp_hasDerivAt
      t ((hfd_diff.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t α)))
  have h2 : HasDerivAt (fun β ↦ fderiv ℝ f (t, β) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (t, α) (0, 1) (1, 0)) α := by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ (1,
      0)).hasFDerivAt.comp_hasDerivAt
      α ((hfd_diff.hasFDerivAt).comp_hasDerivAt α ((hasDerivAt_const α t).prodMk (hasDerivAt_id α)))
  have heq1 : (fun τ ↦ deriv (fun β ↦ f (τ, β)) α) = fun τ ↦ fderiv ℝ f (τ, α) (0, 1) :=
    funext fun τ ↦ hdα τ α
  have heq2 : (fun β ↦ deriv (fun τ ↦ f (τ, β)) t) = fun β ↦ fderiv ℝ f (t, β) (1, 0) :=
    funext fun β ↦ hdt t β
  rw [heq1, heq2, h2.deriv, ← (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  exact h1

private lemma periodic_shift_mem_unit {f : ℝ → ℝ} (hf : Periodic f 1) (x : ℝ) :
    ∃ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), f x = f z := by
  let z := toIcoMod zero_lt_one (-1 / 2 : ℝ) x
  have hz : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have h := toIcoMod_mem_Ico zero_lt_one (-1 / 2 : ℝ) x
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h; exact Ico_subset_Icc_self h
  refine ⟨z, hz, ?_⟩
  rw [show z = x - toIcoDiv zero_lt_one (-1 / 2 : ℝ) x • (1 : ℝ) from
    (self_sub_toIcoDiv_zsmul zero_lt_one (-1 / 2 : ℝ) x).symm]
  exact (hf.sub_zsmul_eq (toIcoDiv zero_lt_one (-1 / 2 : ℝ) x)).symm

private lemma torusConv_eq_integral_sub {ψ_per f : ℝ → ℝ}
    (hψ_per : Periodic ψ_per 1) (hf_per : Periodic f 1) (x : ℝ) :
    torusConv hψ_per.lift f x = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - y) * f y := by
  rw [torusConv_apply]; simp_rw [hψ_per.lift_coe]
  have hs := intervalIntegral.integral_comp_sub_left
    (f := fun y ↦ ψ_per y * f (x - y)) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) x
  have hsimp : (fun y ↦ ψ_per (x - y) * f (x - (x - y))) = fun y ↦ ψ_per (x - y) * f y := by
    ext y; simp [sub_sub_cancel]
  rw [hsimp, show x - (-1 / 2 : ℝ) = (x - 1 / 2) + 1 by ring] at hs
  have hper : Periodic (fun y ↦ ψ_per y * f (x - y)) 1 := fun y ↦ by
    dsimp only; rw [hψ_per y]
    conv_rhs => rw [show x - y = x - (y + 1) + 1 by ring, hf_per]
  have hsh := hper.intervalIntegral_add_eq (x - 1 / 2) (-1 / 2)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hsh
  exact (hs.trans hsh).symm

private lemma abs_torusConv_le {ψ_per ρ₀ : ℝ → ℝ}
    (hψ_cont : Continuous ψ_per) (hψ_per : Periodic ψ_per 1) (hψ_nn : ∀ x, 0 ≤ ψ_per x)
    (hρ₀_cont : Continuous ρ₀) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) {R : ℝ} (hρ₀_le : ∀ x, ρ₀ x ≤ R)
    (α : ℝ) :
    |torusConv hψ_per.lift ρ₀ α| ≤ (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per y) * R := by
  rw [torusConv_apply]
  calc
    |∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), hψ_per.lift (y : UnitAddCircle) * ρ₀ (α - y)|
        ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ_per y * ρ₀ (α - y)| := by
      simp_rw [hψ_per.lift_coe]
      exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per y * R :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hψ_cont.mul (hρ₀_cont.comp (continuous_const.sub continuous_id))).abs.intervalIntegrable
          _ _)
        ((hψ_cont.mul continuous_const).intervalIntegrable _ _) fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hψ_nn y), abs_of_nonneg (hρ₀_nn _)]
          exact mul_le_mul_of_nonneg_left (hρ₀_le _) (hψ_nn y)
    _ = (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per y) * R := intervalIntegral.integral_mul_const _ _

end BanachCalculusHelpers

section SmoothLagrangianFlow

private structure LagrangianFlowData (ψ_per ρ₀ u₀ θ : ℝ → ℝ) where
  V_map : ℝ → C(UnitInterval, ℝ)
  X : ℝ × ℝ → ℝ
  V_pt : ℝ × ℝ → ℝ
  Φ : ℝ × ℝ → ℝ
  Ψ : ℝ × ℝ → ℝ
  X_smooth : ContDiff ℝ ∞ X
  V_smooth : ContDiff ℝ ∞ V_pt
  Φ_smooth : ContDiff ℝ ∞ Φ
  Ψ_smooth : ContDiff ℝ ∞ Ψ
  V_map_eq : ∀ t : ℝ, ∀ α : UnitInterval, V_map t α = V_pt (t, α)
  hasDerivAt_V_map : ∀ t : ℝ, ∃ V' : C(UnitInterval, ℝ),
    HasDerivAt V_map V' t ∧ ∀ α : UnitInterval,
      V' α = ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ψ_per (X (t, α) - X (t, β)) * (θ (V_pt (t, β)) - θ (V_pt (t, α))) * ρ₀ β
  X_zero : ∀ α : ℝ, X (0, α) = α
  V_zero : ∀ α : ℝ, V_pt (0, α) = u₀ α
  X_periodic : ∀ t α : ℝ, X (t, α + 1) = X (t, α) + 1
  V_periodic : ∀ t α : ℝ, V_pt (t, α + 1) = V_pt (t, α)
  Φ_eq : ∀ t x : ℝ, Φ (t, x) =
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - X (t, β)) * θ (V_pt (t, β)) * ρ₀ β
  Ψ_eq : ∀ t x : ℝ, Ψ (t, x) =
    ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - X (t, β)) * ρ₀ β
  hasDerivAt_X : ∀ t α : ℝ, HasDerivAt (fun τ ↦ X (τ, α)) (θ (V_pt (t, α))) t
  hasDerivAt_V : ∀ t α : ℝ,
    HasDerivAt (fun τ ↦ V_pt (τ, α)) (Φ (t, X (t, α)) - θ (V_pt (t, α)) * Ψ (t, X (t, α))) t

private lemma exists_lagrangianFlowData
    {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hψ_per : Periodic ψ_per 1)
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀) (hu₀_per : Periodic u₀ 1)
    (hθ_smooth : ContDiff ℝ ∞ θ)
    {R Bψ Lψ Bθ Lθ : ℝ} (hR : 0 ≤ R) (hBψ : 0 ≤ Bψ) (hLψ : 0 ≤ Lψ) (hBθ : 0 ≤ Bθ)
    (hLθ : 0 ≤ Lθ)
    (hρ₀_abs : ∀ x : ℝ, |ρ₀ x| ≤ R) (hψ_abs : ∀ x : ℝ, |ψ_per x| ≤ Bψ)
    (hdψ_abs : ∀ x : ℝ, |deriv ψ_per x| ≤ Lψ) (hθ_abs : ∀ v : ℝ, |θ v| ≤ Bθ)
    (hdθ_abs : ∀ v : ℝ, |deriv θ v| ≤ Lθ) :
    Nonempty (LagrangianFlowData ψ_per ρ₀ u₀ θ) := by
  have hψ_lip := lipschitz_of_abs_deriv_le (hψ_smooth.of_le (by simp)) hdψ_abs
  have hθ_lip := lipschitz_of_abs_deriv_le (hθ_smooth.of_le (by simp)) hdθ_abs
  let θ_cm : C(ℝ, ℝ) := ⟨θ, hθ_smooth.continuous⟩
  let baseQuad : C(UnitInterval × UnitInterval, ℝ × ℝ × ℝ × ℝ) :=
    ⟨fun q ↦ ((q.1 : ℝ) - (q.2 : ℝ), 0, 0, ρ₀ (q.2 : ℝ)), by fun_prop⟩
  let G_F_fun : ℝ × ℝ × ℝ × ℝ → ℝ := fun w ↦ ψ_per w.1 * (θ w.2.1 - θ w.2.2.1) * w.2.2.2
  have hG_F_smooth : ContDiff ℝ ∞ G_F_fun :=
    ((hψ_smooth.comp contDiff_fst).mul
      ((hθ_smooth.comp (contDiff_fst.comp contDiff_snd)).sub
        (hθ_smooth.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))).mul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  let F₁ : C(UnitInterval, ℝ) → C(UnitInterval, ℝ) := fun V ↦ θ_cm.comp V
  let F₂ : PhaseSpace → C(UnitInterval, ℝ) :=
    fun p ↦ intUnitProdCLM ((⟨G_F_fun, hG_F_smooth.continuous⟩ : C(_, _)).comp
      (pairToQuadCLM p + baseQuad))
  let F : PhaseSpace → PhaseSpace := fun p ↦ (F₁ p.2, F₂ p)
  have hF₂_apply : ∀ (p : PhaseSpace) (α : UnitInterval),
      F₂ p α = ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ψ_per ((α : ℝ) - β + p.1 α - p.1 (projUnit β)) *
          (θ (p.2 (projUnit β)) - θ (p.2 α)) * ρ₀ β := fun p α ↦ by
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hβ
    have hcoe := coe_projUnit_of_mem hβ
    change ψ_per ((p.1 α - p.1 (projUnit β)) + ((α : ℝ) - (projUnit β : ℝ))) *
      (θ (p.2 (projUnit β) + 0) - θ (p.2 α + 0)) * (0 + ρ₀ (projUnit β : ℝ)) = _
    rw [hcoe, add_zero, add_zero, zero_add]; congr 2; ring_nf
  have hF_smooth : ContDiff ℝ ∞ F :=
    ((ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) θ_cm hθ_smooth).comp contDiff_snd).prodMk
      (intUnitProdCLM.contDiff.comp
        ((ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) ⟨G_F_fun, hG_F_smooth.continuous⟩
          hG_F_smooth).comp (pairToQuadCLM.contDiff.add contDiff_const)))
  let K_F_val : ℝ := max Lθ ((4 * Lψ * Bθ + 2 * Bψ * Lθ) * R)
  have hK_F_nn : 0 ≤ K_F_val := le_trans hLθ (le_max_left _ _)
  let K_F : ℝ≥0 := ⟨K_F_val, hK_F_nn⟩
  have hF_lip : LipschitzWith K_F F := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro p q
    change max ‖F₁ p.2 - F₁ q.2‖ ‖F₂ p - F₂ q‖ ≤ K_F_val * ‖p - q‖
    have hcF₂ : ∀ (r : PhaseSpace) (α : UnitInterval), Continuous (fun β : ℝ ↦
        ψ_per ((α : ℝ) - β + r.1 α - r.1 (projUnit β)) *
          (θ (r.2 (projUnit β)) - θ (r.2 α)) * ρ₀ β) := fun r α ↦
      ((hψ_smooth.continuous.comp (((continuous_const.sub continuous_id).add continuous_const).sub
        (r.1.continuous.comp continuous_projIcc))).mul ((hθ_smooth.continuous.comp
        (r.2.continuous.comp continuous_projIcc)).sub continuous_const)).mul hρ₀_smooth.continuous
    have hpq1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hpq2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    refine max_le ?_ ?_
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun α ↦ ?_
      change |θ (p.2 α) - θ (q.2 α)| ≤ K_F_val * ‖p - q‖
      exact (hθ_lip _ _).trans ((mul_le_mul_of_nonneg_left
        ((abs_sub_apply_le α).trans hpq2) hLθ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun α ↦ ?_
      change |F₂ p α - F₂ q α| ≤ K_F_val * ‖p - q‖
      rw [hF₂_apply p α, hF₂_apply q α]
      refine abs_integral_sub_le_of_bound (hcF₂ p α) (hcF₂ q α) fun β _ ↦ ?_
      have hXα := (abs_sub_apply_le (f := p.1) (g := q.1) α).trans hpq1
      have hXβ := (abs_sub_apply_le (f := p.1) (g := q.1) (projUnit β)).trans hpq1
      have hVα := (abs_sub_apply_le (f := p.2) (g := q.2) α).trans hpq2
      have hVβ := (abs_sub_apply_le (f := p.2) (g := q.2) (projUnit β)).trans hpq2
      have ha : |ψ_per ((α : ℝ) - β + p.1 α - p.1 (projUnit β)) -
          ψ_per ((α : ℝ) - β + q.1 α - q.1 (projUnit β))| ≤ 2 * Lψ * ‖p - q‖ := by
        have harg : |((α : ℝ) - β + p.1 α - p.1 (projUnit β)) -
            ((α : ℝ) - β + q.1 α - q.1 (projUnit β))| ≤ 2 * ‖p - q‖ := by
          rw [show ((α : ℝ) - β + p.1 α - p.1 (projUnit β)) -
              ((α : ℝ) - β + q.1 α - q.1 (projUnit β)) =
            (p.1 α - q.1 α) - (p.1 (projUnit β) - q.1 (projUnit β)) by ring]
          linarith [abs_sub (p.1 α - q.1 α) (p.1 (projUnit β) - q.1 (projUnit β))]
        exact ((hψ_lip _ _).trans (mul_le_mul_of_nonneg_left harg hLψ)).trans_eq (by ring)
      have hb : |(θ (p.2 (projUnit β)) - θ (p.2 α)) - (θ (q.2 (projUnit β)) - θ (q.2 α))| ≤
          2 * Lθ * ‖p - q‖ := by
        rw [show (θ (p.2 (projUnit β)) - θ (p.2 α)) - (θ (q.2 (projUnit β)) - θ (q.2 α)) =
          (θ (p.2 (projUnit β)) - θ (q.2 (projUnit β))) - (θ (p.2 α) - θ (q.2 α)) by ring]
        have h1 := (hθ_lip (p.2 (projUnit β)) (q.2 (projUnit β))).trans
          (mul_le_mul_of_nonneg_left hVβ hLθ)
        have h2 := (hθ_lip (p.2 α) (q.2 α)).trans (mul_le_mul_of_nonneg_left hVα hLθ)
        linarith [abs_sub (θ (p.2 (projUnit β)) - θ (q.2 (projUnit β))) (θ (p.2 α) - θ (q.2 α))]
      have hb1 : |θ (p.2 (projUnit β)) - θ (p.2 α)| ≤ 2 * Bθ := by
        linarith [abs_sub (θ (p.2 (projUnit β))) (θ (p.2 α)),
          hθ_abs (p.2 (projUnit β)), hθ_abs (p.2 α)]
      rw [← sub_mul, abs_mul]
      calc
        |_ * _ - _ * _| * |ρ₀ β|
            ≤ ((2 * Lψ * ‖p - q‖) * (2 * Bθ) + Bψ * (2 * Lθ * ‖p - q‖)) * R :=
          mul_le_mul (abs_mul_sub_mul_le ha hb (hψ_abs _) hb1 hBψ) (hρ₀_abs β) (abs_nonneg _)
            (by positivity)
        _ = ((4 * Lψ * Bθ + 2 * Bψ * Lθ) * R) * ‖p - q‖ := by ring
        _ ≤ K_F_val * ‖p - q‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let u₀_I : C(UnitInterval, ℝ) := ⟨fun α ↦ u₀ (α : ℝ), by fun_prop⟩
  let sol : ℝ → PhaseSpace := fun t ↦ ODE.globalSolution F hF_lip (0, u₀_I) t
  have hsol_smooth : ContDiff ℝ ∞ sol := by
    have hF_s' : ContDiff ℝ ((((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω)) F := by simpa using hF_smooth
    have hglob : ContDiff ℝ ∞ (fun p : PhaseSpace × ℝ ↦ ODE.globalSolution F hF_lip p.1 p.2) := by
      simpa using ODE.contDiff_globalSolution (n := ⊤) F hF_lip hF_s'
    exact hglob.comp (contDiff_const.prodMk contDiff_id)
  have hsol_zero : sol 0 = (0, u₀_I) := ODE.globalSolution_zero F hF_lip (0, u₀_I)
  have hsol_deriv : ∀ t : ℝ, HasDerivAt sol (F (sol t)) t :=
    fun t ↦ ODE.hasDerivAt_globalSolution F hF_lip (0, u₀_I) t
  let Xtil : ℝ → C(UnitInterval, ℝ) := fun t ↦ (sol t).1
  let V : ℝ → C(UnitInterval, ℝ) := fun t ↦ (sol t).2
  have hXtil_deriv : ∀ t : ℝ, HasDerivAt Xtil (F₁ (V t)) t := fun t ↦
    (ContinuousLinearMap.fst ℝ C(UnitInterval, ℝ) C(UnitInterval, ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hsol_deriv t)
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (F₂ (Xtil t, V t)) t := fun t ↦
    (ContinuousLinearMap.snd ℝ C(UnitInterval, ℝ) C(UnitInterval, ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hsol_deriv t)
  have hXtil_lip : ∀ t₁ t₂ : ℝ, ‖Xtil t₁ - Xtil t₂‖ ≤ Bθ * |t₁ - t₂| := fun t₁ t₂ ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Xtil) (f' := fun t ↦ F₁ (V t)) (s := univ) (C := Bθ)
      (fun t _ ↦ (hXtil_deriv t).hasDerivWithinAt)
      (fun t _ ↦ (ContinuousMap.norm_le _ hBθ).mpr fun α ↦ by
        simpa [Real.norm_eq_abs, F₁, θ_cm] using hθ_abs (V t α))
      convex_univ (mem_univ t₂) (mem_univ t₁)
  have hcΨ : ∀ t x : ℝ, Continuous (fun β : ℝ ↦ ψ_per (x - β - Xtil t (projUnit β)) * ρ₀ β) :=
    fun t x ↦ (hψ_smooth.continuous.comp ((continuous_const.sub continuous_id).sub
      ((Xtil t).continuous.comp continuous_projIcc))).mul hρ₀_smooth.continuous
  have hcΦ : ∀ t x : ℝ,
      Continuous (fun β : ℝ ↦ ψ_per (x - β - Xtil t (projUnit β)) * θ (V t (projUnit β)) * ρ₀ β) :=
    fun t x ↦ ((hψ_smooth.continuous.comp ((continuous_const.sub continuous_id).sub
      ((Xtil t).continuous.comp continuous_projIcc))).mul (hθ_smooth.continuous.comp
      ((V t).continuous.comp continuous_projIcc))).mul hρ₀_smooth.continuous
  have hV_lip : ∀ t₁ t₂ : ℝ, ‖V t₁ - V t₂‖ ≤ (2 * Bψ * Bθ * R) * |t₁ - t₂| := fun t₁ t₂ ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := V) (f' := fun t ↦ F₂ (Xtil t, V t)) (s := univ) (C := 2 * Bψ * Bθ * R)
      (fun t _ ↦ (hV_deriv t).hasDerivWithinAt)
      (fun t _ ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun α ↦ by
        rw [Real.norm_eq_abs, hF₂_apply (Xtil t, V t) α]
        have hc : Continuous (fun β : ℝ ↦
            ψ_per ((α : ℝ) - β + Xtil t α - Xtil t (projUnit β)) *
              (θ (V t (projUnit β)) - θ (V t α)) * ρ₀ β) :=
          ((hψ_smooth.continuous.comp (((continuous_const.sub continuous_id).add
            continuous_const).sub ((Xtil t).continuous.comp continuous_projIcc))).mul
            ((hθ_smooth.continuous.comp ((V t).continuous.comp continuous_projIcc)).sub
              continuous_const)).mul hρ₀_smooth.continuous
        refine abs_integral_le_of_bound hc fun β _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hsub : |θ (V t (projUnit β)) - θ (V t α)| ≤ 2 * Bθ := by
          linarith [abs_sub (θ (V t (projUnit β))) (θ (V t α)),
            hθ_abs (V t (projUnit β)), hθ_abs (V t α)]
        exact (mul_le_mul (mul_le_mul (hψ_abs _) hsub (abs_nonneg _) hBψ) (hρ₀_abs β)
          (abs_nonneg _) (by positivity)).trans_eq (by ring))
      convex_univ (mem_univ t₂) (mem_univ t₁)
  let baseTriple : C(UnitInterval, ℝ × ℝ × ℝ) := ⟨fun β ↦ (-(β : ℝ), 0, ρ₀ (β : ℝ)), by fun_prop⟩
  let aff : ℝ × ℝ → C(UnitInterval, ℝ × ℝ × ℝ) :=
    fun p ↦ pairToTripleCLM (constUnitCLM p.2 - Xtil p.1, V p.1) + baseTriple
  have haff_smooth : ContDiff ℝ ∞ aff :=
    (pairToTripleCLM.contDiff.comp (((constUnitCLM.contDiff.comp contDiff_snd).sub
      ((contDiff_fst.comp hsol_smooth).comp contDiff_fst)).prodMk
      ((contDiff_snd.comp hsol_smooth).comp contDiff_fst))).add contDiff_const
  let G_Φ_fun : ℝ × ℝ × ℝ → ℝ := fun w ↦ ψ_per w.1 * θ w.2.1 * w.2.2
  let G_Ψ_fun : ℝ × ℝ × ℝ → ℝ := fun w ↦ ψ_per w.1 * w.2.2
  have hG_Φ_smooth : ContDiff ℝ ∞ G_Φ_fun :=
    ((hψ_smooth.comp contDiff_fst).mul (hθ_smooth.comp (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_snd.comp contDiff_snd)
  have hG_Ψ_smooth : ContDiff ℝ ∞ G_Ψ_fun :=
    (hψ_smooth.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)
  let Φ : ℝ × ℝ → ℝ :=
    fun p ↦ intUnitCLM ((⟨G_Φ_fun, hG_Φ_smooth.continuous⟩ : C(_, _)).comp (aff p))
  let Ψ : ℝ × ℝ → ℝ :=
    fun p ↦ intUnitCLM ((⟨G_Ψ_fun, hG_Ψ_smooth.continuous⟩ : C(_, _)).comp (aff p))
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    intUnitCLM.contDiff.comp ((ContinuousMap.contDiff_postcomp (⊤ : ℕ∞)
      ⟨G_Φ_fun, hG_Φ_smooth.continuous⟩ hG_Φ_smooth).comp haff_smooth)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    intUnitCLM.contDiff.comp ((ContinuousMap.contDiff_postcomp (⊤ : ℕ∞)
      ⟨G_Ψ_fun, hG_Ψ_smooth.continuous⟩ hG_Ψ_smooth).comp haff_smooth)
  have hΦ_def : ∀ t x : ℝ, Φ (t, x) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ψ_per (x - β - Xtil t (projUnit β)) * θ (V t (projUnit β)) * ρ₀ β := fun t x ↦ by
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hβ
    have hcoe := coe_projUnit_of_mem hβ
    change ψ_per ((x - Xtil t (projUnit β)) + -(projUnit β : ℝ)) *
      θ (V t (projUnit β) + 0) * (0 + ρ₀ (projUnit β : ℝ)) = _
    rw [hcoe, add_zero, zero_add]; congr 2; ring_nf
  have hΨ_def : ∀ t x : ℝ, Ψ (t, x) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - β - Xtil t (projUnit β)) * ρ₀ β := fun t x ↦ by
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hβ
    have hcoe := coe_projUnit_of_mem hβ
    change ψ_per ((x - Xtil t (projUnit β)) + -(projUnit β : ℝ)) * (0 + ρ₀ (projUnit β : ℝ)) = _
    rw [hcoe, zero_add]; congr 2; ring
  have harg_le : ∀ t₁ t₂ x₁ x₂ β : ℝ,
      |(x₁ - β - Xtil t₁ (projUnit β)) - (x₂ - β - Xtil t₂ (projUnit β))| ≤
        |x₁ - x₂| + Bθ * |t₁ - t₂| := fun t₁ t₂ x₁ x₂ β ↦ by
    have hX := (abs_sub_apply_le (f := Xtil t₁) (g := Xtil t₂) (projUnit β)).trans (hXtil_lip t₁ t₂)
    rw [show (x₁ - β - Xtil t₁ (projUnit β)) - (x₂ - β - Xtil t₂ (projUnit β)) =
      (x₁ - x₂) - (Xtil t₁ (projUnit β) - Xtil t₂ (projUnit β)) by ring]
    linarith [abs_sub (x₁ - x₂) (Xtil t₁ (projUnit β) - Xtil t₂ (projUnit β))]
  have hΨ_abs : ∀ t x : ℝ, |Ψ (t, x)| ≤ Bψ * R := fun t x ↦ by
    rw [hΨ_def t x]; refine abs_integral_le_of_bound (hcΨ t x) fun β _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hψ_abs _) (hρ₀_abs β) (abs_nonneg _) hBψ
  have hΨ_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |Ψ (t₁, x₁) - Ψ (t₂, x₂)| ≤ Lψ * R * (|x₁ - x₂| + Bθ * |t₁ - t₂|) := fun t₁ t₂ x₁ x₂ ↦ by
    rw [hΨ_def t₁ x₁, hΨ_def t₂ x₂]
    refine abs_integral_sub_le_of_bound (hcΨ t₁ x₁) (hcΨ t₂ x₂) fun β _ ↦ ?_
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul ((hψ_lip _ _).trans (mul_le_mul_of_nonneg_left (harg_le t₁ t₂ x₁ x₂ β) hLψ))
      (hρ₀_abs β) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hΦ_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |Φ (t₁, x₁) - Φ (t₂, x₂)| ≤
        Lψ * Bθ * R * (|x₁ - x₂| + Bθ * |t₁ - t₂|) +
          Bψ * Lθ * (2 * Bψ * Bθ * R) * R * |t₁ - t₂| := fun t₁ t₂ x₁ x₂ ↦ by
    rw [hΦ_def t₁ x₁, hΦ_def t₂ x₂]
    refine abs_integral_sub_le_of_bound (hcΦ t₁ x₁) (hcΦ t₂ x₂) fun β _ ↦ ?_
    have ha := (hψ_lip _ _).trans (mul_le_mul_of_nonneg_left (harg_le t₁ t₂ x₁ x₂ β) hLψ)
    have hb := (hθ_lip _ _).trans (mul_le_mul_of_nonneg_left
      ((abs_sub_apply_le (projUnit β)).trans (hV_lip t₁ t₂)) hLθ)
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (abs_mul_sub_mul_le ha hb (hψ_abs _) (hθ_abs _) hBψ)
      (hρ₀_abs β) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let f₂ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦ (θ p.2, Φ (t, p.1) - θ p.2 * Ψ (t, p.1))
  let K₂_val : ℝ :=
    max Lθ (2 * Lψ * Bθ * R * (1 + Bθ) + Bψ * Lθ * (2 * Bψ * Bθ * R) * R + Lθ * Bψ * R)
  have hK₂_nn : 0 ≤ K₂_val := le_trans hLθ (le_max_left _ _)
  let K₂ : ℝ≥0 := ⟨K₂_val, hK₂_nn⟩
  have hf₂_lip : LipschitzWith K₂ (TauCeti.timeDependentSuspension f₂) := by
    rw [lipschitzWith_iff_norm_sub_le]; rintro ⟨t₁, x₁, v₁⟩ ⟨t₂, x₂, v₂⟩
    simp only [TauCeti.timeDependentSuspension_apply, Prod.mk_sub_mk, sub_self, Prod.norm_def,
      norm_zero, Real.norm_eq_abs, f₂, K₂]
    set D : ℝ := max |t₁ - t₂| (max |x₁ - x₂| |v₁ - v₂|)
    have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (le_max_left _ _)
    have htD : |t₁ - t₂| ≤ D := le_max_left _ _
    have hxD : |x₁ - x₂| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have hvD : |v₁ - v₂| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    refine max_le (mul_nonneg hK₂_nn hD_nn) (max_le
      ((hθ_lip v₁ v₂).trans (mul_le_mul (le_max_left _ _) hvD (abs_nonneg _) hK₂_nn)) ?_)
    have h1 : |Φ (t₁, x₁) - Φ (t₂, x₂)| ≤
        (Lψ * Bθ * R * (1 + Bθ) + Bψ * Lθ * (2 * Bψ * Bθ * R) * R) * D :=
      (hΦ_lip t₁ t₂ x₁ x₂).trans ((add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add hxD (mul_le_mul_of_nonneg_left htD hBθ)) (by positivity))
        (mul_le_mul_of_nonneg_left htD (by positivity))).trans_eq (by ring))
    have h2 : |θ v₁ * Ψ (t₁, x₁) - θ v₂ * Ψ (t₂, x₂)| ≤
        (Lθ * Bψ * R + Lψ * Bθ * R * (1 + Bθ)) * D := by
      have ha := (hθ_lip v₁ v₂).trans (mul_le_mul_of_nonneg_left hvD hLθ)
      have hb := (hΨ_lip t₁ t₂ x₁ x₂).trans (mul_le_mul_of_nonneg_left
        (add_le_add hxD (mul_le_mul_of_nonneg_left htD hBθ)) (by positivity))
      exact (abs_mul_sub_mul_le ha hb (hθ_abs v₂) (hΨ_abs t₁ x₁) hBθ).trans_eq (by ring)
    rw [show (Φ (t₁, x₁) - θ v₁ * Ψ (t₁, x₁)) - (Φ (t₂, x₂) - θ v₂ * Ψ (t₂, x₂)) =
      (Φ (t₁, x₁) - Φ (t₂, x₂)) - (θ v₁ * Ψ (t₁, x₁) - θ v₂ * Ψ (t₂, x₂)) by ring]
    exact (abs_sub _ _).trans ((by linarith : _ ≤ (2 * Lψ * Bθ * R * (1 + Bθ) +
      Bψ * Lθ * (2 * Bψ * Bθ * R) * R + Lθ * Bψ * R) * D).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hD_nn))
  have hsusp_smooth : ContDiff ℝ ∞ (TauCeti.timeDependentSuspension f₂) := by
    rw [show TauCeti.timeDependentSuspension f₂ =
      fun z : ℝ × ℝ × ℝ ↦ ((1 : ℝ), θ z.2.2, Φ (z.1, z.2.1) - θ z.2.2 * Ψ (z.1, z.2.1)) by
        ext ⟨t, x, v⟩ <;> simp [TauCeti.timeDependentSuspension_apply, f₂]]
    exact contDiff_const.prodMk ((hθ_smooth.comp (contDiff_snd.comp contDiff_snd)).prodMk
      ((hΦ_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
        ((hθ_smooth.comp (contDiff_snd.comp contDiff_snd)).mul
          (hΨ_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))))
  let flow2 : ℝ × ℝ → ℝ × ℝ := fun p ↦ TauCeti.timeDependentFlow f₂ hf₂_lip 0 p.1 (p.2, u₀ p.2)
  have hflow2_smooth : ContDiff ℝ ∞ flow2 := by
    have hglob : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        ODE.globalSolution (TauCeti.timeDependentSuspension f₂) hf₂_lip z.1 z.2) := by
      simpa using ODE.contDiff_globalSolution (n := ⊤) (TauCeti.timeDependentSuspension f₂)
        hf₂_lip (by simpa using hsusp_smooth)
    rw [show flow2 = fun p : ℝ × ℝ ↦ (ODE.globalSolution (TauCeti.timeDependentSuspension f₂)
      hf₂_lip (0, (p.2, u₀ p.2)) p.1).2 from funext fun p ↦ by
        have h := TauCeti.globalSolution_timeDependentSuspension f₂ hf₂_lip 0 p.1 (p.2, u₀ p.2)
        rw [sub_zero] at h; simp [flow2, h]]
    exact contDiff_snd.comp (hglob.comp ((contDiff_const.prodMk
      (contDiff_snd.prodMk (hu₀_smooth.comp contDiff_snd))).prodMk contDiff_fst))
  let X : ℝ × ℝ → ℝ := fun p ↦ (flow2 p).1; let V_pt : ℝ × ℝ → ℝ := fun p ↦ (flow2 p).2
  have hX_zero : ∀ α : ℝ, X (0, α) = α := fun α ↦ by simp [X, flow2, TauCeti.timeDependentFlow_self]
  have hV_zero : ∀ α : ℝ, V_pt (0, α) = u₀ α := fun α ↦ by
    simp [V_pt, flow2, TauCeti.timeDependentFlow_self]
  have hflow2_deriv : ∀ t α : ℝ, HasDerivAt (fun τ ↦ flow2 (τ, α)) (f₂ t (flow2 (t, α))) t :=
    fun t α ↦ TauCeti.hasDerivAt_timeDependentFlow f₂ hf₂_lip 0 t (α, u₀ α)
  have hX_deriv : ∀ t α : ℝ, HasDerivAt (fun τ ↦ X (τ, α)) (θ (V_pt (t, α))) t := fun t α ↦ by
    simpa [Function.comp_def, X, V_pt, f₂] using
      (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hflow2_deriv t α)
  have hV_pt_deriv : ∀ t α : ℝ,
      HasDerivAt (fun τ ↦ V_pt (τ, α)) (Φ (t, X (t, α)) - θ (V_pt (t, α)) * Ψ (t, X (t, α))) t :=
    fun t α ↦ by
      simpa [Function.comp_def, X, V_pt, f₂] using
        (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hflow2_deriv t α)
  have hΦ_per : ∀ t x : ℝ, Φ (t, x + 1) = Φ (t, x) := fun t x ↦ by
    rw [hΦ_def, hΦ_def]; refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [show x + 1 - β - Xtil t (projUnit β) = (x - β - Xtil t (projUnit β)) + 1 by ring, hψ_per]
  have hΨ_per : ∀ t x : ℝ, Ψ (t, x + 1) = Ψ (t, x) := fun t x ↦ by
    rw [hΨ_def, hΨ_def]; refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [show x + 1 - β - Xtil t (projUnit β) = (x - β - Xtil t (projUnit β)) + 1 by ring, hψ_per]
  have hper_pair : ∀ t α : ℝ, flow2 (t, α + 1) = (X (t, α) + 1, V_pt (t, α)) := fun t α ↦ by
    let γ : ℝ → ℝ × ℝ := fun τ ↦ (X (τ, α) + 1, V_pt (τ, α))
    have hγ : ∀ τ : ℝ, HasDerivAt γ (f₂ τ (γ τ)) τ := fun τ ↦ by
      refine ((hX_deriv τ α).add_const 1).prodMk ?_; rw [hΦ_per, hΨ_per]; exact hV_pt_deriv τ α
    have heq := TauCeti.eq_timeDependentFlow f₂ hf₂_lip hγ 0 t
    rw [show γ 0 = (α + 1, u₀ (α + 1)) by simp [γ, hX_zero α, hV_zero α, hu₀_per α]] at heq
    exact heq.symm
  have hagree : ∀ (t : ℝ) (α : UnitInterval), flow2 (t, (α : ℝ)) = ((α : ℝ) + Xtil t α, V t α) := by
    intro t α
    let γ : ℝ → ℝ × ℝ := fun τ ↦ ((α : ℝ) + Xtil τ α, V τ α)
    have hγ : ∀ τ : ℝ, HasDerivAt γ (f₂ τ (γ τ)) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun σ ↦ (α : ℝ) + Xtil σ α) (θ (V τ α)) τ := by
        simpa [Function.comp_def, evalUnitCLM, F₁, θ_cm] using
          ((evalUnitCLM α).hasFDerivAt.comp_hasDerivAt τ (hXtil_deriv τ)).const_add (α : ℝ)
      have h2 : HasDerivAt (fun σ ↦ V σ α)
          (Φ (τ, (α : ℝ) + Xtil τ α) - θ (V τ α) * Ψ (τ, (α : ℝ) + Xtil τ α)) τ := by
        have h := (evalUnitCLM α).hasFDerivAt.comp_hasDerivAt τ (hV_deriv τ)
        have hval : evalUnitCLM α (F₂ (Xtil τ, V τ)) =
            Φ (τ, (α : ℝ) + Xtil τ α) - θ (V τ α) * Ψ (τ, (α : ℝ) + Xtil τ α) := by
          change F₂ (Xtil τ, V τ) α = _
          rw [hF₂_apply (Xtil τ, V τ) α, hΦ_def, hΨ_def, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub
              ((hcΦ τ ((α : ℝ) + Xtil τ α)).intervalIntegrable _ _)
              (((hcΨ τ ((α : ℝ) + Xtil τ α)).intervalIntegrable _ _).const_mul (θ (V τ α)))]
          refine intervalIntegral.integral_congr fun β _ ↦ ?_
          rw [show (α : ℝ) - β + Xtil τ α - Xtil τ (projUnit β) =
            (α : ℝ) + Xtil τ α - β - Xtil τ (projUnit β) by ring]; ring
        rw [hval] at h; simpa [Function.comp_def, evalUnitCLM] using h
      exact h1.prodMk h2
    have heq := TauCeti.eq_timeDependentFlow f₂ hf₂_lip hγ 0 t
    have hx0 : Xtil 0 = 0 := congrArg Prod.fst hsol_zero
    have hv0 : V 0 = u₀_I := congrArg Prod.snd hsol_zero
    have h0 : γ 0 = ((α : ℝ), u₀ (α : ℝ)) := by simp [γ, hx0, hv0, u₀_I]
    rw [h0] at heq; exact heq.symm
  have hX_agree : ∀ (t : ℝ) (α : UnitInterval), X (t, (α : ℝ)) = (α : ℝ) + Xtil t α :=
    fun t α ↦ congrArg Prod.fst (hagree t α)
  have hV_agree : ∀ (t : ℝ) (α : UnitInterval), V t α = V_pt (t, (α : ℝ)) :=
    fun t α ↦ (congrArg Prod.snd (hagree t α)).symm
  have hβ_agree : ∀ t β, β ∈ uIcc (-1 / 2 : ℝ) (1 / 2) →
      X (t, β) = β + Xtil t (projUnit β) ∧ V t (projUnit β) = V_pt (t, β) := fun t β hβ ↦ by
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hβ
    have hcoe := coe_projUnit_of_mem hβ
    exact ⟨by simpa [hcoe] using hX_agree t (projUnit β),
      by simpa [hcoe] using hV_agree t (projUnit β)⟩
  refine ⟨⟨V, X, V_pt, Φ, Ψ, contDiff_fst.comp hflow2_smooth, contDiff_snd.comp hflow2_smooth,
    hΦ_smooth, hΨ_smooth, hV_agree, ?_, hX_zero, hV_zero,
    fun t α ↦ by simpa [X] using congrArg Prod.fst (hper_pair t α),
    fun t α ↦ by simpa [V_pt] using congrArg Prod.snd (hper_pair t α),
    ?_, ?_, hX_deriv, hV_pt_deriv⟩⟩
  · intro t
    refine ⟨F₂ (Xtil t, V t), hV_deriv t, fun α ↦ ?_⟩
    rw [hF₂_apply (Xtil t, V t) α]
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    obtain ⟨hXβ, hVβ⟩ := hβ_agree t β hβ
    rw [hV_agree t α, hVβ, hX_agree t α, hXβ]; congr 2; ring_nf
  · intro t x
    rw [hΦ_def t x]; refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    obtain ⟨hXβ, hVβ⟩ := hβ_agree t β hβ; rw [hXβ, hVβ]; congr 2; ring_nf
  · intro t x
    rw [hΨ_def t x]; refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [(hβ_agree t β hβ).1]; congr 2; ring

end SmoothLagrangianFlow

section FluxConservationAndBootstrap

private lemma periodic_deriv_X {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) (t : ℝ) :
    Periodic (fun α ↦ deriv (fun β ↦ d.X (t, β)) α) 1 := by
  intro α; dsimp only
  rw [← deriv_comp_add_const (fun β ↦ d.X (t, β)) 1 α]
  have heq : (fun β ↦ d.X (t, β + 1)) = fun β ↦ d.X (t, β) + 1 := funext fun β ↦ d.X_periodic t β
  rw [heq, deriv_add_const]

private lemma integral_comp_X_mul_J {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) (t : ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Periodic g 1) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (d.X (t, β)) * deriv (fun γ ↦ d.X (t, γ)) β) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g y := by
  have hXt : ContDiff ℝ 1 (fun β ↦ d.X (t, β)) :=
    (d.X_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := fun β ↦ d.X (t, β)) (f' := deriv (fun β ↦ d.X (t, β))) (g := g)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun β _ ↦ ((hXt.differentiable one_ne_zero) β).hasDerivAt)
    hXt.continuous_deriv_one.continuousOn hg_cont
  have hend : d.X (t, 1 / 2) = d.X (t, -1 / 2) + 1 := by
    rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, d.X_periodic]
  have hshift := hg_per.intervalIntegral_add_eq (d.X (t, -1 / 2)) (-1 / 2)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
  rw [hend] at hsub; simpa [Function.comp_def] using hsub.trans hshift

private lemma hasDerivAt_Phi_x {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ)
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hρ₀_smooth : ContDiff ℝ ∞ ρ₀)
    (hθ_smooth : ContDiff ℝ ∞ θ)
    {R Lψ Bθ : ℝ} (hρ₀_abs : ∀ x, |ρ₀ x| ≤ R) (hdψ_abs : ∀ x, |deriv ψ_per x| ≤ Lψ)
    (hθ_abs : ∀ v, |θ v| ≤ Bθ) (t x : ℝ) :
    HasDerivAt (fun y ↦ d.Φ (t, y))
      (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        deriv ψ_per (x - d.X (t, β)) * θ (d.V_pt (t, β)) * ρ₀ β) x := by
  have hX_c := d.X_smooth.continuous; have hV_c := d.V_smooth.continuous
  have hdψ_c : Continuous (deriv ψ_per) := (hψ_smooth.of_le (by simp)).continuous_deriv_one
  have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y β ↦ ψ_per (y - d.X (t, β)) * θ (d.V_pt (t, β)) * ρ₀ β)
    (F' := fun y β ↦ deriv ψ_per (y - d.X (t, β)) * θ (d.V_pt (t, β)) * ρ₀ β)
    (bound := fun _ ↦ Lψ * Bθ * R) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (x₀ := x) univ_mem
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun β _ y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hdψ_abs _) (hθ_abs _) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hdψ_abs 0))) (hρ₀_abs β) (abs_nonneg _)
        (mul_nonneg (le_trans (abs_nonneg _) (hdψ_abs 0)) (le_trans (abs_nonneg _) (hθ_abs 0))))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun β _ y _ ↦ by
      have hd := (((hψ_smooth.differentiable (by simp)) (y - d.X (t, β))).hasDerivAt).comp y
        ((hasDerivAt_id y).sub_const (d.X (t, β)))
      simpa [Function.comp_def, mul_one] using (hd.mul_const (θ (d.V_pt (t, β)))).mul_const (ρ₀ β))
  rw [show (fun y ↦ d.Φ (t, y)) = _ from funext fun y ↦ d.Φ_eq t y]; exact h1.2

private lemma hasDerivAt_Psi_t {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ)
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hρ₀_smooth : ContDiff ℝ ∞ ρ₀)
    (hθ_smooth : ContDiff ℝ ∞ θ)
    {R Lψ Bθ : ℝ} (hρ₀_abs : ∀ x, |ρ₀ x| ≤ R) (hdψ_abs : ∀ x, |deriv ψ_per x| ≤ Lψ)
    (hθ_abs : ∀ v, |θ v| ≤ Bθ) (t x : ℝ) :
    HasDerivAt (fun τ ↦ d.Ψ (τ, x)) (-deriv (fun y ↦ d.Φ (t, y)) x) t := by
  have hX_c := d.X_smooth.continuous; have hV_c := d.V_smooth.continuous
  have hdψ_c : Continuous (deriv ψ_per) := (hψ_smooth.of_le (by simp)).continuous_deriv_one
  have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ β ↦ ψ_per (x - d.X (τ, β)) * ρ₀ β)
    (F' := fun τ β ↦ -(deriv ψ_per (x - d.X (τ, β)) * θ (d.V_pt (τ, β)) * ρ₀ β))
    (bound := fun _ ↦ Lψ * Bθ * R) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (x₀ := t) univ_mem
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun β _ τ _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hdψ_abs _) (hθ_abs _) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hdψ_abs 0))) (hρ₀_abs β) (abs_nonneg _)
        (mul_nonneg (le_trans (abs_nonneg _) (hdψ_abs 0)) (le_trans (abs_nonneg _) (hθ_abs 0))))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun β _ τ _ ↦ by
      have hd := (((hψ_smooth.differentiable (by simp)) (x - d.X (τ, β))).hasDerivAt).comp τ
        ((d.hasDerivAt_X τ β).const_sub x)
      simpa [Function.comp_def, neg_mul, mul_neg] using hd.mul_const (ρ₀ β))
  rw [show (fun τ ↦ d.Ψ (τ, x)) = _ from funext fun τ ↦ d.Ψ_eq τ x,
    (hasDerivAt_Phi_x d hψ_smooth hρ₀_smooth hθ_smooth hρ₀_abs hdψ_abs hθ_abs t x).deriv]
  simpa [intervalIntegral.integral_neg] using h1.2

private lemma hasDerivAt_W_zero {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ)
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hρ₀_smooth : ContDiff ℝ ∞ ρ₀)
    (hθ_smooth : ContDiff ℝ ∞ θ)
    {R Lψ Bθ : ℝ} (hρ₀_abs : ∀ x, |ρ₀ x| ≤ R) (hdψ_abs : ∀ x, |deriv ψ_per x| ≤ Lψ)
    (hθ_abs : ∀ v, |θ v| ≤ Bθ) {t α : ℝ} (hdθ : deriv θ (d.V_pt (t, α)) = 1) :
    HasDerivAt (fun τ ↦ deriv (fun β ↦ d.X (τ, β)) α) (deriv (fun β ↦ d.V_pt (t, β)) α) t ∧
    HasDerivAt (fun τ ↦ deriv (fun β ↦ d.V_pt (τ, β)) α +
      deriv (fun β ↦ d.X (τ, β)) α * d.Ψ (τ, d.X (τ, α))) 0 t := by
  set J_val := deriv (fun β ↦ d.X (t, β)) α; set DV_val := deriv (fun β ↦ d.V_pt (t, β)) α
  set Φx := deriv (fun y ↦ d.Φ (t, y)) (d.X (t, α)); set Ψx :=
    deriv (fun y ↦ d.Ψ (t, y)) (d.X (t, α))
  set B_val := d.Ψ (t, d.X (t, α))
  have hX_α : HasDerivAt (fun β ↦ d.X (t, β)) J_val α :=
    ((d.X_smooth.differentiable (by simp) (t, α)).comp α
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hV_α : HasDerivAt (fun β ↦ d.V_pt (t, β)) DV_val α :=
    ((d.V_smooth.differentiable (by simp) (t, α)).comp α
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hθV_α : HasDerivAt (fun β ↦ θ (d.V_pt (t, β))) DV_val α := by
    simpa [Function.comp_def, hdθ, one_mul] using
      (((hθ_smooth.differentiable (by simp)) (d.V_pt (t, α))).hasDerivAt).comp α hV_α
  have hJ_t : HasDerivAt (fun τ ↦ deriv (fun β ↦ d.X (τ, β)) α) DV_val t := by
    have hsym := symmetric_mixed_partial (d.X_smooth.of_le (by simp)) t α
    rw [show (fun β ↦ deriv (fun τ ↦ d.X (τ, β)) t) = fun β ↦ θ (d.V_pt (t, β)) from
      funext fun β ↦ (d.hasDerivAt_X t β).deriv, hθV_α.deriv] at hsym; exact hsym
  have hΦ_x : HasDerivAt (fun y ↦ d.Φ (t, y)) Φx (d.X (t, α)) :=
    ((d.Φ_smooth.differentiable (by simp) (t, d.X (t, α))).comp (d.X (t, α))
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hΨ_x : HasDerivAt (fun y ↦ d.Ψ (t, y)) Ψx (d.X (t, α)) :=
    ((d.Ψ_smooth.differentiable (by simp) (t, d.X (t, α))).comp (d.X (t, α))
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hDV_t : HasDerivAt (fun τ ↦ deriv (fun β ↦ d.V_pt (τ, β)) α)
      (Φx * J_val - (DV_val * B_val + θ (d.V_pt (t, α)) * (Ψx * J_val))) t := by
    have hsym := symmetric_mixed_partial (d.V_smooth.of_le (by simp)) t α
    have hcomp1 : HasDerivAt (fun β ↦ d.Φ (t, d.X (t, β))) (Φx * J_val) α := by
      simpa [Function.comp_def] using hΦ_x.comp α hX_α
    have hcomp2 : HasDerivAt (fun β ↦ d.Ψ (t, d.X (t, β))) (Ψx * J_val) α := by
      simpa [Function.comp_def] using hΨ_x.comp α hX_α
    have hderiv : deriv (fun β ↦ d.Φ (t, d.X (t, β)) - θ (d.V_pt (t, β)) * d.Ψ (t, d.X (t, β))) α =
        Φx * J_val - (DV_val * B_val + θ (d.V_pt (t, α)) * (Ψx * J_val)) :=
      (hcomp1.sub (hθV_α.mul hcomp2)).deriv
    rw [show (fun β ↦ deriv (fun τ ↦ d.V_pt (τ, β)) t) = _ from
      funext fun β ↦ (d.hasDerivAt_V t β).deriv, hderiv] at hsym; exact hsym
  have hB_t : HasDerivAt (fun τ ↦ d.Ψ (τ, d.X (τ, α))) (-Φx + Ψx * θ (d.V_pt (t, α))) t := by
    have h := hasDerivAt_comp_pair
      (d.Ψ_smooth.differentiable (by simp) (t, d.X (t, α))) (d.hasDerivAt_X t α)
    rwa [(hasDerivAt_Psi_t d hψ_smooth hρ₀_smooth hθ_smooth hρ₀_abs hdψ_abs hθ_abs t
      (d.X (t, α))).deriv] at h
  refine ⟨hJ_t, ?_⟩; convert hDV_t.add (hJ_t.mul hB_t) using 1; ring

private lemma B_bounds_of_J_ge_half {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ)
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hψ_per : Periodic ψ_per 1) (hψ_nn : ∀ x, 0 ≤ ψ_per x)
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) {R : ℝ} (hρ₀_le : ∀ x, ρ₀ x ≤ R)
    {t : ℝ} (hJ : ∀ β : ℝ, 1 / 2 ≤ deriv (fun γ ↦ d.X (t, γ)) β) (x : ℝ) :
    0 ≤ d.Ψ (t, x) ∧ d.Ψ (t, x) ≤ 2 * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per y) * R := by
  rw [d.Ψ_eq t x]
  have hX_c := d.X_smooth.continuous
  have hJ_c : Continuous (fun β ↦ deriv (fun γ ↦ d.X (t, γ)) β) :=
    ((d.X_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)).continuous_deriv_one
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun β _ ↦
    mul_nonneg (hψ_nn _) (hρ₀_nn β), ?_⟩
  have hle : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - d.X (t, β)) * ρ₀ β) ≤
      (2 * R) * ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ψ_per (x - d.X (t, β)) * deriv (fun γ ↦ d.X (t, γ)) β := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun β _ ↦ ?_
    have h2J : 1 ≤ 2 * deriv (fun γ ↦ d.X (t, γ)) β := by linarith [hJ β]
    calc
      ψ_per (x - d.X (t, β)) * ρ₀ β ≤ (ψ_per (x - d.X (t, β)) * R) * 1 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (hρ₀_le β) (hψ_nn _)
      _ ≤ (ψ_per (x - d.X (t, β)) * R) * (2 * deriv (fun γ ↦ d.X (t, γ)) β) :=
        mul_le_mul_of_nonneg_left h2J (mul_nonneg (hψ_nn _) ((hρ₀_nn β).trans (hρ₀_le β)))
      _ = (2 * R) * (ψ_per (x - d.X (t, β)) * deriv (fun γ ↦ d.X (t, γ)) β) := by ring
  have hg_per : Periodic (fun y ↦ ψ_per (x - y)) 1 := fun y ↦ by
    dsimp only; conv_rhs => rw [show x - y = x - (y + 1) + 1 by ring]
    exact (hψ_per (x - (y + 1))).symm
  have hsub := integral_comp_X_mul_J d t (g := fun y ↦ ψ_per (x - y)) (by fun_prop) hg_per
  have hflip : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - y)) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per y := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := ψ_per) (a := (-1 / 2 : ℝ))
      (b := (1 / 2 : ℝ)) x
    have h2 := hψ_per.intervalIntegral_add_eq (x - 1 / 2) (-1 / 2)
    rw [show x - (-1 / 2 : ℝ) = (x - 1 / 2) + 1 by ring] at h1
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h2; exact h1.trans h2
  exact hle.trans_eq (by rw [hsub, hflip]; ring)

private lemma bootstrap_bounds {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ)
    (hψ_smooth : ContDiff ℝ ∞ ψ_per) (hψ_per : Periodic ψ_per 1) (hψ_nn : ∀ x, 0 ≤ ψ_per x)
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hρ₀_per : Periodic ρ₀ 1) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x)
    (hu₀_smooth : ContDiff ℝ ∞ u₀) (hu₀_per : Periodic u₀ 1)
    (hθ_smooth : ContDiff ℝ ∞ θ) (hθ_le_abs : ∀ v, |θ v| ≤ |v|)
    {R U Lψ Bθ : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hρ₀_le : ∀ x, ρ₀ x ≤ R) (hu₀_deriv_le : ∀ x, |deriv u₀ x| ≤ U)
    (hdψ_abs : ∀ x, |deriv ψ_per x| ≤ Lψ) (hθ_abs : ∀ v, |θ v| ≤ Bθ)
    {T₂ M_V : ℝ}
    (hT₂_eq : T₂ = 1 / (2 * (U + 5 * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per x) * R + 1)))
    (hM_V_eq : M_V = (⨆ y : ℝ, |u₀ y|) *
      Real.exp (4 * (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per x) * R * T₂) + 2)
    (hθ_id : ∀ v, |v| ≤ M_V → θ v = v) :
    let Mψ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per x
    ∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ,
      1 / 2 ≤ deriv (fun β ↦ d.X (t, β)) α ∧ deriv (fun β ↦ d.X (t, β)) α ≤ 2 ∧
      |d.V_pt (t, α)| ≤ (⨆ y : ℝ, |u₀ y|) * Real.exp (4 * Mψ * R * |t|) ∧
      deriv (fun β ↦ d.V_pt (t, β)) α +
        deriv (fun β ↦ d.X (t, β)) α * d.Ψ (t, d.X (t, α)) =
        deriv u₀ α + torusConv hψ_per.lift ρ₀ α := by
  intro Mψ
  have hMψ_nn : 0 ≤ Mψ := intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hψ_nn x
  have hT₂_val : T₂ = 1 / (2 * (U + 5 * Mψ * R + 1)) := hT₂_eq
  have hT₂_pos : 0 < T₂ := by rw [hT₂_val]; positivity
  have hρ₀_abs : ∀ x, |ρ₀ x| ≤ R := fun x ↦ by rw [abs_of_nonneg (hρ₀_nn x)]; exact hρ₀_le x
  let M_u₀ : ℝ := ⨆ y : ℝ, |u₀ y|
  have hu₀_bdd := bddAbove_range_of_continuous_periodic hu₀_smooth.continuous.abs (hu₀_per.comp abs)
  have hM_u₀_nn : 0 ≤ M_u₀ := le_ciSup_of_le hu₀_bdd (0 : ℝ) (abs_nonneg (u₀ 0))
  have hM_V_val : M_V = M_u₀ * Real.exp (4 * Mψ * R * T₂) + 2 := hM_V_eq
  have hV_map_0 : ‖d.V_map 0‖ ≤ M_u₀ := (ContinuousMap.norm_le _ hM_u₀_nn).mpr fun α ↦ by
    rw [Real.norm_eq_abs, d.V_map_eq 0 α, d.V_zero]; exact le_ciSup hu₀_bdd (α : ℝ)
  have hV_pt_le_norm : ∀ t α : ℝ, |d.V_pt (t, α)| ≤ ‖d.V_map t‖ := fun t α ↦ by
    obtain ⟨z, hz, heq⟩ := periodic_shift_mem_unit (f := fun β ↦ d.V_pt (t, β)) (d.V_periodic t) α
    rw [heq, ← d.V_map_eq t ⟨z, hz⟩, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (d.V_map t) ⟨z, hz⟩
  let J : ℝ × ℝ → ℝ := fun p ↦ deriv (fun β ↦ d.X (p.1, β)) p.2
  have hJ_cont : Continuous J := by
    rw [show J = fun p : ℝ × ℝ ↦ fderiv ℝ d.X p (0, 1) from funext fun ⟨t, α⟩ ↦ by
      simpa [Function.comp_def, J] using (((d.X_smooth.differentiable (by simp) (t,
        α)).hasFDerivAt).comp_hasDerivAt
        α ((hasDerivAt_const α t).prodMk (hasDerivAt_id α))).deriv]
    exact ((d.X_smooth.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hJ_zero : ∀ α : ℝ, J (0, α) = 1 := fun α ↦ by
    rw [show J (0, α) = deriv id α from by simp [J, funext d.X_zero], deriv_id]
  have hW_zero : ∀ α : ℝ, deriv (fun β ↦ d.V_pt (0, β)) α + J (0, α) * d.Ψ (0, d.X (0, α)) =
      deriv u₀ α + torusConv hψ_per.lift ρ₀ α := fun α ↦ by
    rw [show (fun β ↦ d.V_pt (0, β)) = u₀ from funext d.V_zero, hJ_zero α, one_mul, d.X_zero α,
      d.Ψ_eq 0 α, torusConv_eq_integral_sub hψ_per hρ₀_per α]; simp_rw [d.X_zero]
  have hW_zero_abs : ∀ α : ℝ, |deriv u₀ α + torusConv hψ_per.lift ρ₀ α| ≤ U + Mψ * R := fun α ↦ by
    have hconv : |torusConv hψ_per.lift ρ₀ α| ≤ Mψ * R :=
      abs_torusConv_le hψ_smooth.continuous hψ_per hψ_nn hρ₀_smooth.continuous hρ₀_nn hρ₀_le α
    linarith [abs_add_le (deriv u₀ α) (torusConv hψ_per.lift ρ₀ α), hu₀_deriv_le α]
  let S : Set ℝ := {s ∈ Icc 0 T₂ | ∀ τ ∈ Icc (-s) s, ∀ α : ℝ,
    1 / 2 ≤ J (τ, α) ∧ J (τ, α) ≤ 2 ∧ |d.V_pt (τ, α)| ≤ M_V - 1}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, le_of_lt hT₂_pos⟩, fun τ hτ α ↦ ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 (by linarith [hτ.1])
    subst hτ0; rw [hJ_zero α, d.V_zero α]
    have hle := (le_ciSup hu₀_bdd α).trans
      (le_mul_of_one_le_right hM_u₀_nn (Real.one_le_exp (by positivity : 0 ≤ 4 * Mψ * R * T₂)))
    exact ⟨by norm_num, by norm_num, by linarith [hM_V_val]⟩
  have hS_bdd : BddAbove S := ⟨T₂, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S; have hs₀_nonneg : 0 ≤ s₀ := le_csSup hS_bdd h0_mem
  have hs₀_le : s₀ ≤ T₂ := csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2
  have hs₀_mem : s₀ ∈ S := by
    refine ⟨⟨hs₀_nonneg, hs₀_le⟩, fun τ hτ α ↦ ?_⟩
    rcases eq_or_lt_of_le hs₀_nonneg with hs0 | hs0_pos
    · have hτ0 : τ = 0 := by linarith [hτ.1, hτ.2]
      subst hτ0; exact h0_mem.2 0 ⟨by norm_num, by norm_num⟩ α
    · choose seq hseq_mem hseq_gt using fun n : ℕ ↦
        exists_lt_of_lt_csSup (b := s₀ - 1 / ((n : ℝ) + 1)) ⟨0, h0_mem⟩ (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact sub_lt_self s₀ hpos)
      have hseq_tend : Tendsto seq atTop (𝓝 s₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [one_div, sub_zero] using
          (tendsto_const_nhds (x := s₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun n ↦ le_of_lt (hseq_gt n)) (fun n ↦ le_csSup hS_bdd (hseq_mem n))
      let τseq : ℕ → ℝ := fun n ↦ (seq n / s₀) * τ
      have hτseq_tend : Tendsto τseq atTop (𝓝 τ) := by
        simpa [τseq, div_self hs0_pos.ne', one_mul] using (hseq_tend.div_const s₀).mul_const τ
      have hτseq_mem : ∀ n, τseq n ∈ Icc (-seq n) (seq n) := fun n ↦ by
        have hr : 0 ≤ seq n / s₀ := div_nonneg (hseq_mem n).1.1 (le_of_lt hs0_pos)
        exact ⟨(mul_le_mul_of_nonneg_left hτ.1 hr).trans_eq' (by field_simp [hs0_pos.ne']),
               (mul_le_mul_of_nonneg_left hτ.2 hr).trans_eq (by field_simp [hs0_pos.ne'])⟩
      have hJ_t : Tendsto (fun n ↦ J (τseq n, α)) atTop (𝓝 (J (τ, α))) :=
        (hJ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hτseq_tend
      have hV_c : Continuous fun t ↦ |d.V_pt (t, α)| :=
        (d.V_smooth.continuous.comp (continuous_id.prodMk continuous_const)).abs
      have hV_t : Tendsto (fun n ↦ |d.V_pt (τseq n, α)|) atTop (𝓝 |d.V_pt (τ, α)|) :=
        hV_c.continuousAt.tendsto.comp hτseq_tend
      exact ⟨ge_of_tendsto hJ_t (Eventually.of_forall fun n ↦ ((hseq_mem n).2 _ (hτseq_mem n) α).1),
        le_of_tendsto hJ_t (Eventually.of_forall fun n ↦ ((hseq_mem n).2 _ (hτseq_mem n) α).2.1),
        le_of_tendsto hV_t (Eventually.of_forall fun n ↦ ((hseq_mem n).2 _ (hτseq_mem n) α).2.2)⟩
  have himprove : ∀ s ∈ S, ∀ τ ∈ Icc (-s) s, ∀ α : ℝ,
        |d.V_pt (τ, α)| ≤ M_u₀ * Real.exp (4 * Mψ * R * |τ|) ∧
        deriv (fun β ↦ d.V_pt (τ, β)) α + J (τ, α) * d.Ψ (τ, d.X (τ, α)) =
          deriv u₀ α + torusConv hψ_per.lift ρ₀ α ∧
        |J (τ, α) - 1| ≤ (U + 5 * Mψ * R) * T₂ := by
    intro s hs; have hs_nn : 0 ≤ s := hs.1.1
    have hgron : ∀ τ ∈ Icc (-s) s, ‖d.V_map τ‖ ≤ M_u₀ * Real.exp (4 * Mψ * R * |τ|) := by
      choose V' hV'_d hV'_eq using d.hasDerivAt_V_map
      have hbd := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
        (f := d.V_map) (f' := V') (a := -s) (b := s) (t₀ := 0) (δ := M_u₀) (K := 4 * Mψ * R)
        (ε := 0) ⟨by linarith,
          hs_nn⟩ (fun τ _ ↦ (hV'_d τ).hasDerivWithinAt) hV_map_0 (fun τ hτ ↦ ?_)
      · intro τ hτ; simpa [gronwallBound_ε0, sub_zero] using hbd τ hτ
      · rw [add_zero]; refine (ContinuousMap.norm_le _ (by positivity)).mpr fun α ↦ ?_
        rw [Real.norm_eq_abs, hV'_eq τ α]
        have hB := B_bounds_of_J_ge_half d hψ_smooth hψ_per hψ_nn hρ₀_smooth hρ₀_nn hρ₀_le
          (fun β ↦ (hs.2 τ hτ β).1) (d.X (τ, α))
        have hX_c := d.X_smooth.continuous; have hV_c := d.V_smooth.continuous
        calc
          |∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (d.X (τ, α) - d.X (τ, β)) *
              (θ (d.V_pt (τ, β)) - θ (d.V_pt (τ, α))) * ρ₀ β|
              ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ_per (d.X (τ, α) - d.X (τ, β)) *
                  (θ (d.V_pt (τ, β)) - θ (d.V_pt (τ, α))) * ρ₀ β| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (2 * ‖d.V_map τ‖) * (ψ_per (d.X (τ, α) - d.X (τ, β)) * ρ₀ β) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun β _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hψ_nn _), abs_of_nonneg (hρ₀_nn β)]
            have hdθv : |θ (d.V_pt (τ, β)) - θ (d.V_pt (τ, α))| ≤ 2 * ‖d.V_map τ‖ := by
              linarith [abs_sub (θ (d.V_pt (τ, β))) (θ (d.V_pt (τ, α))),
                hθ_le_abs (d.V_pt (τ, β)), hθ_le_abs (d.V_pt (τ, α)),
                hV_pt_le_norm τ β, hV_pt_le_norm τ α]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdθv (hψ_nn _))
              (hρ₀_nn β)).trans_eq (by ring)
          _ = (2 * ‖d.V_map τ‖) * d.Ψ (τ, d.X (τ, α)) := by
            rw [intervalIntegral.integral_const_mul, d.Ψ_eq τ (d.X (τ, α))]
          _ ≤ (2 * ‖d.V_map τ‖) * (2 * Mψ * R) := mul_le_mul_of_nonneg_left hB.2 (by positivity)
          _ = 4 * Mψ * R * ‖d.V_map τ‖ := by ring
    have hW_const : ∀ τ ∈ Icc (-s) s, ∀ α : ℝ,
        deriv (fun β ↦ d.V_pt (τ, β)) α + J (τ, α) * d.Ψ (τ, d.X (τ, α)) =
          deriv u₀ α + torusConv hψ_per.lift ρ₀ α := by
      intro τ hτ α
      rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
      · have hτ0 : τ = 0 := by linarith [hτ.1, hτ.2]
        subst hτ0; exact hW_zero α
      · let Wf : ℝ → ℝ := fun σ ↦ deriv (fun β ↦ d.V_pt (σ, β)) α + J (σ, α) * d.Ψ (σ, d.X (σ, α))
        have hWf_0 : ∀ σ ∈ Icc (-s) s, HasDerivWithinAt Wf 0 (Icc (-s) s) σ := fun σ hσ ↦
          (hasDerivAt_W_zero d hψ_smooth hρ₀_smooth hθ_smooth hρ₀_abs hdψ_abs hθ_abs
            (deriv_eq_one_of_eq_id_on hθ_id (by linarith [(hs.2 σ hσ α).2.2]))).2.hasDerivWithinAt
        exact ((convex_Icc (-s) s).is_const_of_fderivWithin_eq_zero
          (fun σ hσ ↦ (hWf_0 σ hσ).differentiableWithinAt)
          (fun σ hσ ↦ by
            rw [(hWf_0 σ hσ).hasFDerivWithinAt.fderivWithin
              (uniqueDiffOn_Icc (by linarith : -s < s) σ hσ)]; ext; simp)
          hτ ⟨by linarith, hs_nn⟩).trans (hW_zero α)
    intro τ hτ α
    refine ⟨(hV_pt_le_norm τ α).trans (hgron τ hτ), hW_const τ hτ α, ?_⟩
    have hJ_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ ↦ J (σ, α)) (f' := fun σ ↦ deriv (fun β ↦ d.V_pt (σ, β)) α)
      (s := Icc (-s) s) (C := U + 5 * Mψ * R)
      (fun σ hσ ↦ (hasDerivAt_W_zero d hψ_smooth hρ₀_smooth hθ_smooth hρ₀_abs hdψ_abs hθ_abs
        (deriv_eq_one_of_eq_id_on hθ_id (by linarith [(hs.2 σ hσ α).2.2]))).1.hasDerivWithinAt)
      (fun σ hσ ↦ by
        rw [Real.norm_eq_abs]
        have hB := B_bounds_of_J_ge_half d hψ_smooth hψ_per hψ_nn hρ₀_smooth hρ₀_nn hρ₀_le
          (fun β ↦ (hs.2 σ hσ β).1) (d.X (σ, α))
        have hJ_s := hs.2 σ hσ α
        rw [show deriv (fun β ↦ d.V_pt (σ, β)) α =
          (deriv u₀ α + torusConv hψ_per.lift ρ₀ α) - J (σ, α) * d.Ψ (σ, d.X (σ, α)) by
          linarith [hW_const σ hσ α]]
        have hJB : |J (σ, α) * d.Ψ (σ, d.X (σ, α))| ≤ 4 * Mψ * R := by
          rw [abs_mul, abs_of_nonneg (by linarith [hJ_s.1]), abs_of_nonneg hB.1]
          exact (mul_le_mul hJ_s.2.1 hB.2 hB.1 (by norm_num)).trans_eq (by ring)
        linarith [abs_sub (deriv u₀ α + torusConv hψ_per.lift ρ₀ α)
          (J (σ, α) * d.Ψ (σ, d.X (σ, α))), hW_zero_abs α])
      (convex_Icc (-s) s) ⟨by linarith, hs_nn⟩ hτ
    rw [hJ_zero α, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hJ_mvt
    exact hJ_mvt.trans (mul_le_mul_of_nonneg_left ((abs_le.mpr hτ).trans hs.1.2) (by positivity))
  have hs₀_eq : s₀ = T₂ := by
    by_contra hne; have hs₀_lt : s₀ < T₂ := lt_of_le_of_ne hs₀_le hne
    let η : ℝ := (U + 5 * Mψ * R) * T₂
    have hη_lt : η < 1 / 2 := by
      dsimp only [η]; rw [hT₂_val, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    let ε : ℝ := min ((1 / 2 - η) / 2) (1 / 2); have hε_pos : 0 < ε :=
      lt_min (by linarith) (by norm_num)
    let K : Set (ℝ × ℝ) := Icc (-T₂) T₂ ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hJ_cont.continuousOn) ε hε_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous d.V_smooth.continuous.continuousOn) ε hε_pos
    let δ : ℝ := min δ₁ δ₂; have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    let s₁ : ℝ := min T₂ (s₀ + δ / 2); have hs₁_gt : s₀ < s₁ := lt_min hs₀_lt (by linarith)
    have hs₁_mem : s₁ ∈ S := by
      refine ⟨⟨by linarith, min_le_left _ _⟩, fun τ hτ α ↦ ?_⟩
      by_cases hτ_in : τ ∈ Icc (-s₀) s₀
      · exact hs₀_mem.2 τ hτ_in α
      · obtain ⟨z, hz, hJ_eq⟩ := periodic_shift_mem_unit (periodic_deriv_X d τ) α
        obtain ⟨z', hz', hV_eq⟩ :=
          periodic_shift_mem_unit (f := fun β ↦ d.V_pt (τ, β)) (d.V_periodic τ) α
        have hτ_K : τ ∈ Icc (-T₂) T₂ :=
          ⟨by linarith [hτ.1, min_le_left T₂ (s₀ + δ / 2)],
           by linarith [hτ.2, min_le_left T₂ (s₀ + δ / 2)]⟩
        have hclose : ∃ σ ∈ Icc (-s₀) s₀, |τ - σ| < δ := by
          rcases le_total 0 τ with hτ0 | hτ0
          · refine ⟨s₀, ⟨by linarith, le_rfl⟩, ?_⟩
            have hgt : s₀ < τ := by by_contra h; push Not at h; exact hτ_in ⟨by linarith, h⟩
            rw [abs_of_pos (by linarith)]; linarith [hτ.2, min_le_right T₂ (s₀ + δ / 2)]
          · refine ⟨-s₀, ⟨le_rfl, by linarith⟩, ?_⟩
            have hlt : τ < -s₀ := by by_contra h; push Not at h; exact hτ_in ⟨h, by linarith⟩
            rw [abs_of_neg (by linarith)]; linarith [hτ.1, min_le_right T₂ (s₀ + δ / 2)]
        obtain ⟨σ, hσ, hτσ⟩ := hclose
        have hσ_K : σ ∈ Icc (-T₂) T₂ := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hJ_d := abs_lt.mp (by
          simpa [Real.dist_eq] using hδ₁ (τ, z) ⟨hτ_K, hz⟩ (σ, z) ⟨hσ_K, hz⟩ (by
            simpa [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (le_of_lt hδ₁_pos)] using
              lt_of_lt_of_le hτσ (min_le_left _ _)))
        have hV_diff : |d.V_pt (τ, z') - d.V_pt (σ, z')| < ε := by
          simpa [Real.dist_eq] using hδ₂ (τ, z') ⟨hτ_K, hz'⟩ (σ, z') ⟨hσ_K, hz'⟩ (by
            simpa [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (le_of_lt hδ₂_pos)] using
              lt_of_lt_of_le hτσ (min_le_right _ _))
        have hV_σ : |d.V_pt (σ, z')| ≤ M_V - 2 := by
          have h4 : 0 ≤ 4 * Mψ * R := by positivity
          have hle := mul_le_mul_of_nonneg_left ((abs_le.mpr hσ).trans hs₀_le) h4
          linarith [(himprove s₀ hs₀_mem σ hσ z').1.trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hM_u₀_nn), hM_V_val]
        have hJ_σ := abs_le.mp (himprove s₀ hs₀_mem σ hσ z).2.2
        have hε1 : ε ≤ (1 / 2 - η) / 2 := min_le_left _ _
        have hε2 : ε ≤ 1 / 2 := min_le_right _ _
        change 1 / 2 ≤ J (τ, α) ∧ J (τ, α) ≤ 2 ∧ |d.V_pt (τ, α)| ≤ M_V - 1
        rw [show J (τ, α) = J (τ, z) from hJ_eq, hV_eq]
        exact ⟨by linarith, by linarith,
          by linarith [abs_sub_abs_le_abs_sub (d.V_pt (τ, z')) (d.V_pt (σ, z'))]⟩
    exact not_lt_of_ge (le_csSup hS_bdd hs₁_mem) hs₁_gt
  have hT₂_mem : T₂ ∈ S := hs₀_eq ▸ hs₀_mem
  intro t ht α
  exact ⟨(hT₂_mem.2 t ht α).1, (hT₂_mem.2 t ht α).2.1,
    (himprove T₂ hT₂_mem t ht α).1, (himprove T₂ hT₂_mem t ht α).2.1⟩

end FluxConservationAndBootstrap

section InverseAndEulerianSolution

private noncomputable def invX {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) : ℝ × ℝ → ℝ :=
  fun p ↦ Function.invFun (fun α ↦ d.X (p.1, α)) p.2

private lemma X_add_int {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) (t α : ℝ) (k : ℤ) :
    d.X (t, α + (k : ℝ)) = d.X (t, α) + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show α + ((n : ℝ) + 1) = (α + (n : ℝ)) + 1 by ring, d.X_periodic, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := d.X_periodic t (α - (n : ℝ) - 1)
    rw [show α - (n : ℝ) - 1 + 1 = α - (n : ℝ) by ring] at h
    rw [show α + (-(n : ℝ) - 1) = α - (n : ℝ) - 1 by ring]
    have ih' : d.X (t, α - (n : ℝ)) = d.X (t, α) - (n : ℝ) := by simpa [sub_eq_add_neg] using ih
    linarith

private lemma bijective_X_of_J_pos {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) {t : ℝ}
    (hJ : ∀ α : ℝ, 0 < deriv (fun β ↦ d.X (t, β)) α) :
    Bijective (fun α ↦ d.X (t, α)) := by
  have hcont : Continuous (fun α ↦ d.X (t, α)) :=
    d.X_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨(strictMono_of_deriv_pos hJ).injective, fun x ↦ ?_⟩
  let k₁ : ℤ := ⌊x - d.X (t, 0)⌋; let k₂ : ℤ := ⌈x - d.X (t, 0)⌉
  have hk₁ : d.X (t, (k₁ : ℝ)) ≤ x := by
    have h := X_add_int d t 0 k₁; rw [zero_add] at h; linarith [Int.floor_le (x - d.X (t, 0))]
  have hk₂ : x ≤ d.X (t, (k₂ : ℝ)) := by
    have h := X_add_int d t 0 k₂; rw [zero_add] at h; linarith [Int.le_ceil (x - d.X (t, 0))]
  have hk_le : (k₁ : ℝ) ≤ (k₂ : ℝ) := by
    exact_mod_cast (Int.floor_le (x - d.X (t, 0))).trans (Int.le_ceil (x - d.X (t, 0)))
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc hk_le hcont.continuousOn ⟨hk₁, hk₂⟩
  exact ⟨α, hα⟩

private lemma contDiffOn_invX {ψ_per ρ₀ u₀ θ : ℝ → ℝ}
    (d : LagrangianFlowData ψ_per ρ₀ u₀ θ) {T₂ : ℝ}
    (hJ : ∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ, 1 / 2 ≤ deriv (fun β ↦ d.X (t, β)) α) :
    ContDiffOn ℝ ∞ (invX d) (Ioo (-T₂) T₂ ×ˢ univ) ∧
    (∀ t ∈ Icc (-T₂) T₂, ∀ x : ℝ, d.X (t, invX d (t, x)) = x) ∧
    (∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ, invX d (t, d.X (t, α)) = α) ∧
    (∀ t ∈ Icc (-T₂) T₂, ∀ x : ℝ, invX d (t, x + 1) = invX d (t, x) + 1) := by
  have hbij : ∀ t ∈ Icc (-T₂) T₂, Bijective (fun α ↦ d.X (t, α)) :=
    fun t ht ↦ bijective_X_of_J_pos d fun α ↦ by linarith [hJ t ht α]
  have hXY : ∀ t ∈ Icc (-T₂) T₂, ∀ x : ℝ, d.X (t, invX d (t, x)) = x :=
    fun t ht x ↦ Function.rightInverse_invFun (hbij t ht).2 x
  have hYX : ∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ, invX d (t, d.X (t, α)) = α :=
    fun t ht α ↦ Function.leftInverse_invFun (hbij t ht).1 α
  have hY_per : ∀ t ∈ Icc (-T₂) T₂, ∀ x : ℝ, invX d (t, x + 1) = invX d (t, x) + 1 :=
    fun t ht x ↦ by
      have h : d.X (t, invX d (t, x) + 1) = x + 1 := by rw [d.X_periodic, hXY t ht x]
      rw [← h, hYX t ht]
  refine ⟨?_, hXY, hYX, hY_per⟩
  let H : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, d.X p)
  have hH_smooth : ContDiff ℝ ∞ H := contDiff_fst.prodMk d.X_smooth
  have hU_open : IsOpen (Ioo (-T₂) T₂ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  let α₀ : ℝ := invX d (t₀, x₀); have ht₀_c : t₀ ∈ Icc (-T₂) T₂ := Ioo_subset_Icc_self ht₀
  have hH_val : H (t₀, α₀) = (t₀, x₀) := by simp [H, α₀, hXY t₀ ht₀_c x₀]
  let a : ℝ := deriv (fun τ ↦ d.X (τ, α₀)) t₀; let b : ℝ := deriv (fun β ↦ d.X (t₀, β)) α₀
  have hb_pos : 0 < b := by linarith [hJ t₀ ht₀_c α₀]
  let L₁ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1, a * v.1 + b * v.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  let L₂ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w ↦ (w.1, (w.2 - a * w.1) / b)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L₁.toContinuousLinearMap L₂.toContinuousLinearMap
      (fun ⟨v₁, v₂⟩ ↦ Prod.ext rfl (by
        change (a * v₁ + b * v₂ - a * v₁) / b = v₂; field_simp [hb_pos.ne']; ring))
      (fun ⟨w₁, w₂⟩ ↦ Prod.ext rfl (by
        change a * w₁ + b * ((w₂ - a * w₁) / b) = w₂; field_simp [hb_pos.ne']; ring))
  have hH_fderiv : HasFDerivAt H (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₀, α₀) := by
    have hX_fd := (d.X_smooth.differentiable (by simp) (t₀, α₀)).hasFDerivAt
    have hdt : fderiv ℝ d.X (t₀, α₀) (1, 0) = a := by
      simpa [Function.comp_def, a] using
        (hX_fd.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ α₀))).deriv.symm
    have hdα : fderiv ℝ d.X (t₀, α₀) (0, 1) = b := by
      simpa [Function.comp_def, b] using
        (hX_fd.comp_hasDerivAt α₀ ((hasDerivAt_const α₀ t₀).prodMk (hasDerivAt_id α₀))).deriv.symm
    have hfd_eq : fderiv ℝ H (t₀, α₀) = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      have heq_fderiv : fderiv ℝ H (t₀, α₀) =
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ d.X (t₀, α₀)) :=
        ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk hX_fd).fderiv
      ext <;> simp [heq_fderiv, L, L₁, hdt, hdα]
    rw [← hfd_eq]; exact (hH_smooth.differentiable (by simp) (t₀, α₀)).hasFDerivAt
  have hH_cd : ContDiffAt ℝ ∞ H (t₀, α₀) := hH_smooth.contDiffAt
  have hg_cd : ContDiffAt ℝ ∞ (hH_cd.localInverse hH_fderiv (by simp)) (t₀, x₀) := by
    rw [← hH_val]; exact hH_cd.to_localInverse hH_fderiv (by simp)
  have hright := (hH_cd.hasStrictFDerivAt hH_fderiv (by simp)).eventually_right_inverse
  rw [hH_val] at hright
  have hev : invX d =ᶠ[𝓝 (t₀, x₀)] fun q ↦ (hH_cd.localInverse hH_fderiv (by simp) q).2 := by
    filter_upwards [hright, hU_open.mem_nhds ⟨ht₀, trivial⟩] with q hq hqU
    have hq' : H (hH_cd.localInverse hH_fderiv (by simp) q) = q := hq
    have hq1 : (hH_cd.localInverse hH_fderiv (by simp) q).1 = q.1 := by
      simpa [H] using congrArg Prod.fst hq'
    have hq2 : d.X (q.1, (hH_cd.localInverse hH_fderiv (by simp) q).2) = q.2 := by
      have h2 : d.X (hH_cd.localInverse hH_fderiv (by simp) q) = q.2 := congrArg Prod.snd hq'
      rwa [← hq1]
    rw [show invX d q = invX d (q.1, q.2) from rfl, ← hq2, hYX q.1 (Ioo_subset_Icc_self hqU.1)]
  exact ((contDiffAt_snd.comp (t₀, x₀) hg_cd).congr_of_eventuallyEq hev).contDiffWithinAt

end InverseAndEulerianSolution

section MainTheorem

/-- Local-in-time `C^∞` spatially `1`-periodic existence theorem for the one-dimensional periodic
Euler-alignment system with a smooth nonnegative `1`-periodic communication kernel `ψ_per`,
achieving a kernel-regularity-independent existence time `T₁` and uniform bounds on the density,
effective flux, and velocity. -/
theorem exists_smooth_sol_smooth_kernel
    {ψ_per : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ_per)
    (hψ_per : Periodic ψ_per 1)
    (hψ_nn : ∀ x : ℝ, 0 ≤ ψ_per x)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R)
    (hu₀_deriv_le : ∀ x : ℝ, |deriv u₀ x| ≤ U) :
    let Mψ : ℝ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per x
    let T₁ : ℝ := 1 / (4 * (U + 5 * Mψ * R + 1))
    ∃ ρ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
      (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
      (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
        deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
          torusAlignForce hψ_per.lift (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ 2 * R) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |torusEffectiveFlux hψ_per.lift (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x| ≤
          2 * (U + Mψ * R)) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |u (t, x)| ≤ (⨆ y : ℝ, |u₀ y|) * Real.exp (4 * Mψ * R * T₁)) := by
  intro Mψ T₁
  have hMψ_nn : 0 ≤ Mψ := intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hψ_nn x
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; positivity
  let T₂ : ℝ := 2 * T₁
  have hT₂_eq : T₂ = 1 / (2 * (U + 5 * Mψ * R + 1)) := by
    dsimp only [T₂, T₁]; have hne : U + 5 * Mψ * R + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hT₁_lt_T₂ : T₁ < T₂ := by dsimp only [T₂]; linarith
  let M_u₀ : ℝ := ⨆ y : ℝ, |u₀ y|
  have hu₀_bdd : BddAbove (range fun y : ℝ ↦ |u₀ y|) :=
    bddAbove_range_of_continuous_periodic hu₀_smooth.continuous.abs (hu₀_per.comp abs)
  have hM_u₀_nn : 0 ≤ M_u₀ := le_ciSup_of_le hu₀_bdd (0 : ℝ) (abs_nonneg (u₀ 0))
  let M_V : ℝ := M_u₀ * Real.exp (4 * Mψ * R * T₂) + 2
  obtain ⟨θ, hθ_smooth, hθ_id, hθ_le_abs, ⟨Bθ, hBθ, hθ_abs⟩, ⟨Lθ, hLθ, hdθ_abs⟩⟩ :=
    exists_smooth_id_cutoff (show 0 ≤ M_V by positivity)
  obtain ⟨Bψ₀, hBψ₀⟩ := bddAbove_range_of_continuous_periodic hψ_smooth.continuous.abs
    (hψ_per.comp abs)
  obtain ⟨Lψ₀, hLψ₀⟩ := bddAbove_range_of_continuous_periodic
    ((hψ_smooth.of_le (by simp)).continuous_deriv_one).abs
    ((periodic_deriv_of_periodic hψ_per).comp abs)
  have hψ_abs : ∀ x : ℝ, |ψ_per x| ≤ max Bψ₀ 0 := fun x ↦ (hBψ₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hdψ_abs : ∀ x : ℝ, |deriv ψ_per x| ≤ max Lψ₀ 0 :=
    fun x ↦ (hLψ₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hρ₀_abs : ∀ x : ℝ, |ρ₀ x| ≤ R := fun x ↦ by rw [abs_of_nonneg (hρ₀_nn x)]; exact hρ₀_le x
  obtain ⟨d⟩ := exists_lagrangianFlowData hψ_smooth hψ_per hρ₀_smooth hu₀_smooth hu₀_per hθ_smooth
    hR (le_max_right _ _) (le_max_right _ _) hBθ hLθ hρ₀_abs hψ_abs hdψ_abs hθ_abs hdθ_abs
  have hboot := bootstrap_bounds d hψ_smooth hψ_per hψ_nn hρ₀_smooth hρ₀_per hρ₀_nn hu₀_smooth
    hu₀_per hθ_smooth hθ_le_abs hR hU hρ₀_le hu₀_deriv_le hdψ_abs hθ_abs hT₂_eq rfl hθ_id
  let J : ℝ × ℝ → ℝ := fun p ↦ deriv (fun β ↦ d.X (p.1, β)) p.2
  have hJ_smooth : ContDiff ℝ ∞ J := by
    have heq : J = fun p : ℝ × ℝ ↦ fderiv ℝ d.X p (0, 1) := by
      funext ⟨t, α⟩
      simpa [Function.comp_def, J] using
        (((d.X_smooth.differentiable (by simp) (t, α)).hasFDerivAt).comp_hasDerivAt α
          ((hasDerivAt_const α t).prodMk (hasDerivAt_id α))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      ((show ContDiff ℝ ((∞ : ℕ∞ω) + 1) d.X by simpa using d.X_smooth).fderiv_right (m := ∞)
        (by simp))
  obtain ⟨hY_smooth, hXY, hYX, hY_per⟩ := contDiffOn_invX d (fun t ht α ↦ (hboot t ht α).1)
  let U_open : Set (ℝ × ℝ) := Ioo (-T₂) T₂ ×ˢ univ
  have hU_open : IsOpen U_open := isOpen_Ioo.prod isOpen_univ
  let u_loc : ℝ × ℝ → ℝ := fun p ↦ d.V_pt (p.1, invX d p)
  let ρ_loc : ℝ × ℝ → ℝ := fun p ↦ ρ₀ (invX d p) / J (p.1, invX d p)
  have hY_pair_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, invX d p)) U_open :=
    contDiffOn_fst.prodMk hY_smooth
  have hu_loc_smooth : ContDiffOn ℝ ∞ u_loc U_open :=
    d.V_smooth.contDiffOn.comp hY_pair_smooth (mapsTo_univ _ _)
  have hρ_loc_smooth : ContDiffOn ℝ ∞ ρ_loc U_open :=
    (hρ₀_smooth.contDiffOn.comp hY_smooth (mapsTo_univ _ _)).div
      (hJ_smooth.contDiffOn.comp hY_pair_smooth (mapsTo_univ _ _))
      fun p hp ↦ by linarith [(hboot p.1 (Ioo_subset_Icc_self hp.1) (invX d p)).1]
  have hu_loc_per : ∀ t ∈ Ioo (-T₂) T₂, Periodic (fun x ↦ u_loc (t, x)) 1 := fun t ht x ↦ by
    dsimp only [u_loc]; rw [hY_per t (Ioo_subset_Icc_self ht) x, d.V_periodic]
  have hρ_loc_per : ∀ t ∈ Ioo (-T₂) T₂, Periodic (fun x ↦ ρ_loc (t, x)) 1 := fun t ht x ↦ by
    dsimp only [ρ_loc, J]
    rw [hY_per t (Ioo_subset_Icc_self ht) x, hρ₀_per]
    exact congrArg (ρ₀ (invX d (t, x)) / ·) (periodic_deriv_X d t (invX d (t, x)))
  have hV_lt_MV : ∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ, |d.V_pt (t, α)| < M_V := fun t ht α ↦ by
    have h2 := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity : 0 ≤ 4 * Mψ * R))
    linarith [(hboot t ht α).2.2.1.trans (mul_le_mul_of_nonneg_left h2 hM_u₀_nn),
      show M_V = M_u₀ * Real.exp (4 * Mψ * R * T₂) + 2 from rfl]
  have hθ_eq : ∀ t ∈ Icc (-T₂) T₂, ∀ α : ℝ, θ (d.V_pt (t, α)) = d.V_pt (t, α) :=
    fun t ht α ↦ hθ_id _ (le_of_lt (hV_lt_MV t ht α))
  have hconv_id : ∀ t ∈ Ioo (-T₂) T₂, ∀ x : ℝ,
      torusConv hψ_per.lift (fun y ↦ ρ_loc (t, y)) x = d.Ψ (t, x) ∧
      torusConv hψ_per.lift (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x = d.Φ (t, x) := by
    intro t ht x
    have ht_c : t ∈ Icc (-T₂) T₂ := Ioo_subset_Icc_self ht
    have hconv_sub : ∀ {f : ℝ → ℝ}, Continuous f → Periodic f 1 →
        torusConv hψ_per.lift f x =
          ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ_per (x - d.X (t, β)) * f (d.X (t, β)) * J (t, β) := by
      intro f hf_c hf_per
      have hper : Periodic (fun y ↦ ψ_per (x - y) * f y) 1 := fun y ↦ by
        dsimp only; rw [hf_per y]
        conv_rhs => rw [show x - y = x - (y + 1) + 1 by ring, hψ_per]
      rw [torusConv_eq_integral_sub hψ_per hf_per x,
        ← integral_comp_X_mul_J d t (g := fun y ↦ ψ_per (x - y) * f y) (by fun_prop) hper]
    have hρ_c : Continuous (fun y ↦ ρ_loc (t, y)) := continuous_iff_continuousAt.mpr fun y ↦
      (hρ_loc_smooth.contDiffAt (hU_open.mem_nhds ⟨ht, trivial⟩)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have hu_c : Continuous (fun y ↦ u_loc (t, y)) := continuous_iff_continuousAt.mpr fun y ↦
      (hu_loc_smooth.contDiffAt (hU_open.mem_nhds ⟨ht, trivial⟩)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    constructor
    · rw [hconv_sub hρ_c (hρ_loc_per t ht), d.Ψ_eq t x]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      have hJpos : J (t, β) ≠ 0 := by linarith [(hboot t ht_c β).1]
      dsimp only [ρ_loc]; rw [hYX t ht_c β]; field_simp [hJpos]
    · rw [hconv_sub (f := fun y ↦ ρ_loc (t, y) * u_loc (t, y)) (hρ_c.mul hu_c)
        ((hρ_loc_per t ht).mul (hu_loc_per t ht)), d.Φ_eq t x]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      have hJpos : J (t, β) ≠ 0 := by linarith [(hboot t ht_c β).1]
      dsimp only [ρ_loc, u_loc]; rw [hYX t ht_c β, hθ_eq t ht_c β]; field_simp [hJpos]
  have hpde_loc : ∀ t ∈ Ioo (-T₂) T₂, ∀ x : ℝ,
      deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x = 0 ∧
      deriv (fun τ ↦ u_loc (τ, x)) t + u_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x =
        torusAlignForce hψ_per.lift (fun y ↦ ρ_loc (t, y)) (fun y ↦ u_loc (t, y)) x ∧
      deriv (fun y ↦ u_loc (t, y)) x =
        deriv (fun β ↦ d.V_pt (t, β)) (invX d (t, x)) / J (t, invX d (t, x)) := by
    intro t ht x
    have ht_c : t ∈ Icc (-T₂) T₂ := Ioo_subset_Icc_self ht
    set α := invX d (t, x)
    have hXα : d.X (t, α) = x := hXY t ht_c x
    have hJpos : 0 < J (t, α) := by linarith [(hboot t ht_c α).1]
    have hY_diff : DifferentiableAt ℝ (invX d) (t, x) :=
      (hY_smooth.contDiffAt (hU_open.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
    have hYt_d : HasDerivAt (fun τ ↦ invX d (τ, x)) (deriv (fun τ ↦ invX d (τ, x)) t) t := by
      simpa [Function.comp_def] using
        (hY_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
    have hYx_d : HasDerivAt (fun y ↦ invX d (t, y)) (deriv (fun y ↦ invX d (t, y)) x) x := by
      simpa [Function.comp_def] using
        (hY_diff.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
    have hYx_val : deriv (fun y ↦ invX d (t, y)) x = 1 / J (t, α) := by
      have hX_y : HasDerivAt (fun β ↦ d.X (t, β)) (J (t, α)) α :=
        ((d.X_smooth.differentiable (by simp) (t, α)).comp α
          ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
      have heq : J (t, α) * deriv (fun y ↦ invX d (t, y)) x = 1 := by
        have h := (hX_y.comp x hYx_d).deriv; rw [Function.comp_def] at h
        rw [show (fun y ↦ d.X (t, invX d (t, y))) = id from funext fun y ↦ hXY t ht_c y,
          deriv_id] at h; exact h.symm
      rw [eq_div_iff hJpos.ne']; linarith
    have hYt_val : deriv (fun τ ↦ invX d (τ, x)) t = -u_loc (t, x) / J (t, α) := by
      have hcomp := hasDerivAt_comp_pair (d.X_smooth.differentiable (by simp) (t, α)) hYt_d
      have hev : (fun τ ↦ d.X (τ, invX d (τ, x))) =ᶠ[𝓝 t] fun _ ↦ x := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ; exact hXY τ (Ioo_subset_Icc_self hτ) x
      have h0 : deriv (fun τ ↦ d.X (τ, invX d (τ, x))) t = 0 := by rw [hev.deriv_eq, deriv_const]
      rw [hcomp.deriv, (d.hasDerivAt_X t α).deriv, hθ_eq t ht_c α] at h0
      rw [eq_div_iff hJpos.ne']
      change deriv (fun τ ↦ invX d (τ, x)) t * J (t, α) = -d.V_pt (t, α); linarith
    have hu_x_val : deriv (fun y ↦ u_loc (t, y)) x =
        deriv (fun β ↦ d.V_pt (t, β)) α / J (t, α) := by
      have hV_α : HasDerivAt (fun β ↦ d.V_pt (t, β)) (deriv (fun β ↦ d.V_pt (t, β)) α) α :=
        ((d.V_smooth.differentiable (by simp) (t, α)).comp α
          ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
      have hcomp := hV_α.comp x hYx_d; rw [hYx_val] at hcomp
      simpa [u_loc, Function.comp_def, div_eq_mul_inv] using hcomp.deriv
    have hmom : deriv (fun τ ↦ u_loc (τ, x)) t + u_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x =
        torusAlignForce hψ_per.lift (fun y ↦ ρ_loc (t, y)) (fun y ↦ u_loc (t, y)) x := by
      have hut : deriv (fun τ ↦ u_loc (τ, x)) t =
          (d.Φ (t, x) - u_loc (t, x) * d.Ψ (t, x)) +
            deriv (fun β ↦ d.V_pt (t, β)) α * (-u_loc (t, x) / J (t, α)) := by
        have h := (hasDerivAt_comp_pair (d.V_smooth.differentiable (by simp) (t, α)) hYt_d).deriv
        rwa [(d.hasDerivAt_V t α).deriv, hXα, hθ_eq t ht_c α, hYt_val] at h
      rw [torusAlignForce_apply, (hconv_id t ht x).1, (hconv_id t ht x).2, hut, hu_x_val]
      field_simp [hJpos.ne']; ring
    have hmass : deriv (fun τ ↦ ρ_loc (τ, x)) t +
        deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x = 0 := by
      have hρ_diff : DifferentiableAt ℝ ρ_loc (t, x) :=
        (hρ_loc_smooth.contDiffAt (hU_open.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
      have hu_diff : DifferentiableAt ℝ u_loc (t, x) :=
        (hu_loc_smooth.contDiffAt (hU_open.mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
      have hcomp_ρ : HasDerivAt (fun τ ↦ ρ_loc (τ, d.X (τ, α)))
          (deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y)) x * u_loc (t, x)) t := by
        simpa [hXα, hθ_eq t ht_c α, u_loc, α] using
          hasDerivAt_comp_pair (hXα.symm ▸ hρ_diff) (d.hasDerivAt_X t α)
      have hJ_d : HasDerivAt (fun τ ↦ J (τ, α)) (deriv (fun β ↦ d.V_pt (t, β)) α) t :=
        (hasDerivAt_W_zero d hψ_smooth hρ₀_smooth hθ_smooth hρ₀_abs hdψ_abs hθ_abs
          (deriv_eq_one_of_eq_id_on hθ_id (hV_lt_MV t ht_c α))).1
      have hev_c : ((fun τ ↦ ρ_loc (τ, d.X (τ, α))) * fun τ ↦ J (τ, α)) =ᶠ[𝓝 t] fun _ ↦ ρ₀ α := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        have hτ_c := Ioo_subset_Icc_self hτ
        have hJτ : J (τ, α) ≠ 0 := by linarith [(hboot τ hτ_c α).1]
        change (ρ₀ (invX d (τ, d.X (τ, α))) / J (τ, invX d (τ, d.X (τ, α)))) * J (τ, α) = ρ₀ α
        rw [hYX τ hτ_c α]; field_simp [hJτ]
      have h0 : (deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y)) x * u_loc (t, x)) *
          J (t, α) + ρ_loc (t, x) * deriv (fun β ↦ d.V_pt (t, β)) α = 0 := by
        have h := (hcomp_ρ.mul hJ_d).deriv; rw [hev_c.deriv_eq, deriv_const, hXα] at h; exact h.symm
      have hflux_d : deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x =
          deriv (fun y ↦ ρ_loc (t, y)) x * u_loc (t, x) +
            ρ_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x :=
        ((hρ_diff.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt.mul
          (hu_diff.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt).deriv
      rw [hflux_d, hu_x_val]
      refine (mul_eq_zero.mp (?_ : _ * J (t, α) = 0)).resolve_right hJpos.ne'
      calc _ = (deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y)) x * u_loc (t, x)) *
                J (t, α) + ρ_loc (t, x) * deriv (fun β ↦ d.V_pt (t, β)) α := by
              field_simp [hJpos.ne']; ring
           _ = 0 := h0
    exact ⟨hmass, hmom, hu_x_val⟩
  obtain ⟨ρ, hρ_smooth, hρ_per, hρ_agree⟩ :=
    exists_smooth_periodic_time_extension hT₁_pos hT₁_lt_T₂ hρ_loc_smooth hρ_loc_per
  obtain ⟨u, hu_smooth, hu_per, hu_agree⟩ :=
    exists_smooth_periodic_time_extension hT₁_pos hT₁_lt_T₂ hu_loc_smooth hu_loc_per
  have hstrip : ∀ t ∈ Icc (-T₁) T₁, t ∈ Ioo (-((T₁ + T₂) / 2)) ((T₁ + T₂) / 2) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ρ, u, hρ_smooth, hu_smooth, fun t ↦ ⟨hρ_per t, hu_per t⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0_m : (0 : ℝ) ∈ Ioo (-((T₁ + T₂) / 2)) ((T₁ + T₂) / 2) := ⟨by linarith, by linarith⟩
    have hY0 : invX d (0, x) = x := by
      have h := hYX 0 ⟨by linarith, by linarith⟩ x; rwa [d.X_zero] at h
    have hJ0 : J (0, x) = 1 := by
      rw [show J (0, x) = deriv id x from by simp [J, funext d.X_zero], deriv_id]
    rw [hρ_agree 0 h0_m x, hu_agree 0 h0_m x]; simp [ρ_loc, u_loc, hY0, hJ0, d.V_zero]
  · intro t ht x
    have ht_s := hstrip t ht; have ht_o : t ∈ Ioo (-T₂) T₂ :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hρ_ev : (fun τ ↦ ρ (τ, x)) =ᶠ[𝓝 t] fun τ ↦ ρ_loc (τ, x) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_s) fun τ hτ ↦ hρ_agree τ hτ x
    have hu_ev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝 t] fun τ ↦ u_loc (τ, x) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_s) fun τ hτ ↦ hu_agree τ hτ x
    rw [hρ_ev.deriv_eq, hu_ev.deriv_eq, hu_agree t ht_s x,
      show (fun y ↦ ρ (t, y) * u (t, y)) = fun y ↦ ρ_loc (t, y) * u_loc (t, y) from
        funext fun y ↦ by rw [hρ_agree t ht_s y, hu_agree t ht_s y],
      show (fun y ↦ ρ (t, y)) = fun y ↦ ρ_loc (t, y) from funext fun y ↦ hρ_agree t ht_s y,
      show (fun y ↦ u (t, y)) = fun y ↦ u_loc (t, y) from funext fun y ↦ hu_agree t ht_s y]
    exact ⟨(hpde_loc t ht_o x).1, (hpde_loc t ht_o x).2.1⟩
  · intro t ht x
    have ht_c : t ∈ Icc (-T₂) T₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hρ_agree t (hstrip t ht) x]; dsimp only [ρ_loc]
    have hJ_ge := (hboot t ht_c (invX d (t, x))).1; have hJ_pos : 0 < J (t, invX d (t, x)) := by
      linarith
    exact ⟨div_nonneg (hρ₀_nn _) hJ_pos.le,
      (div_le_iff₀ hJ_pos).mpr ((hρ₀_le _).trans (by nlinarith))⟩
  · intro t ht x
    have ht_s := hstrip t ht; have ht_o : t ∈ Ioo (-T₂) T₂ :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_c := Ioo_subset_Icc_self ht_o
    rw [torusEffectiveFlux_apply,
      show (fun y ↦ ρ (t, y)) = fun y ↦ ρ_loc (t, y) from funext fun y ↦ hρ_agree t ht_s y,
      show (fun y ↦ u (t, y)) = fun y ↦ u_loc (t, y) from funext fun y ↦ hu_agree t ht_s y,
      (hpde_loc t ht_o x).2.2, (hconv_id t ht_o x).1]
    set α := invX d (t, x); have hJ_ge : 1 / 2 ≤ J (t, α) := (hboot t ht_c α).1
    have hJ_pos : 0 < J (t, α) := by linarith
    have hW_eq := (hboot t ht_c α).2.2.2; rw [hXY t ht_c x] at hW_eq
    have hG_eq : deriv (fun β ↦ d.V_pt (t, β)) α / J (t, α) + d.Ψ (t, x) =
        (deriv u₀ α + torusConv hψ_per.lift ρ₀ α) / J (t, α) := by
      rw [← hW_eq]; field_simp [hJ_pos.ne']; ring
    rw [hG_eq, abs_div, abs_of_pos hJ_pos, div_le_iff₀ hJ_pos]
    have hconv : |torusConv hψ_per.lift ρ₀ α| ≤ Mψ * R :=
      abs_torusConv_le hψ_smooth.continuous hψ_per hψ_nn hρ₀_smooth.continuous hρ₀_nn hρ₀_le α
    have hnum : |deriv u₀ α + torusConv hψ_per.lift ρ₀ α| ≤ U + Mψ * R := by
      linarith [abs_add_le (deriv u₀ α) (torusConv hψ_per.lift ρ₀ α), hu₀_deriv_le α]
    have hnn : 0 ≤ U + Mψ * R := by positivity
    exact hnum.trans (by nlinarith)
  · intro t ht x
    have ht_c : t ∈ Icc (-T₂) T₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hu_agree t (hstrip t ht) x]
    have h2 := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity : 0 ≤ 4 * Mψ * R))
    exact (hboot t ht_c (invX d (t, x))).2.2.1.trans (mul_le_mul_of_nonneg_left h2 hM_u₀_nn)

end MainTheorem

end PDE.EulerAlignment
