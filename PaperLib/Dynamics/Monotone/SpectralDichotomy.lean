module

public import PaperLib.Dynamics.Monotone.Linearization

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Dynamics.Monotone.HyperplaneContraction
import PaperLib.Dynamics.Monotone.LimitSetDichotomy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Krein–Rutman Dual Eigenvectors and the Improved Limit Set Dichotomy

Proves the **Hirsch and Smith–Thieme Improved Limit Set Dichotomy**
(`Dynamics.omegaLimit_improved_dichotomy`) on compact convex finite-dimensional domains `D₀` with
solid pointed cone `C`:

1. if a connected $\omega$-limit set `L_set = omegaLimit atTop S₀ {x} = omegaLimit atTop S₀ {y}`
   of stationary points contains more than one point under `HirschSmithEquilibriumRegularity`, then
   every `e ∈ L_set` is non-isolated in `L_set`, lies in `interior D₀`, and satisfies
   `1 < gelfandRadius (exp (fderiv ℝ f e))`;
2. normalizing Krein–Rutman dual eigenvectors on `L_set` at an interior cone point `v_*` produces a
   continuous dual-functional family `φ_map : W → StrongDual ℝ W` on compact `L_set` with uniform
   spectral expansion `1 + 2 η₀ ≤ r(e)` and uniform cone bounds `α₀ ‖w‖ ≤ φ_map e w ≤ β₀ ‖w‖`;
3. combining uniform linearized time-`1` approximation of `(S₀ (n + 1) y - S₀ (n + 1) x)` along the
   nearest-equilibrium projection `eseq n ∈ L_set` with backward uniqueness contradicts
   `‖S₀ n y - S₀ n x‖ → 0`, forcing `L_set` to be a singleton `{e}`.

## Main declarations

- `Dynamics.omegaLimit_improved_dichotomy`: Hirsch and Smith–Thieme Improved Limit Set Dichotomy.
-/

public section

open Filter Set Topology Metric
open scoped Pointwise ENNReal NNReal
open Dynamics.Semigroup

namespace Dynamics

section ImprovedLimitSetDichotomy

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private noncomputable def subseqFreq {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) : ℕ → ℕ
  | 0 => (Filter.frequently_atTop.mp hf 0).choose
  | k + 1 => (Filter.frequently_atTop.mp hf (subseqFreq hf k + 1)).choose

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (hf : ∃ᶠ n in atTop, P n) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ k, P (ν k) :=
  ⟨subseqFreq hf,
    strictMono_nat_of_lt_succ fun k ↦
      (Filter.frequently_atTop.mp hf (subseqFreq hf k + 1)).choose_spec.1,
    fun k ↦ by
      cases k with
      | zero => exact (Filter.frequently_atTop.mp hf 0).choose_spec.2
      | succ k => exact (Filter.frequently_atTop.mp hf (subseqFreq hf k + 1)).choose_spec.2⟩

private lemma exp_apply_eq_self_of_ker {L : W →L[ℝ] W} {v : W} (hv : L v = 0) :
    NormedSpace.exp L v = v := by
  let zOp : ℝ →L[ℝ] ℝ := 0
  let j : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h : v = NormedSpace.exp L v := by
    simpa [j, zOp, NormedSpace.exp_zero] using
      apply_exp_eq_of_comm j zOp L (fun r ↦ by simp [j, zOp, hv]) 1
  exact h.symm

private lemma not_isolated_in_connected_of_exists_ne {X : Type*} [MetricSpace X]
    {L : Set X} (hconn : IsConnected L) {e e' : X} (he : e ∈ L) (he' : e' ∈ L) (hne : e' ≠ e)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ L, z ≠ e ∧ dist z e < δ := by
  by_contra! hall
  let U : Set X := Metric.ball e δ
  let V : Set X := {e}ᶜ
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hsub : L ⊆ U ∪ V := fun z _ ↦ by
    by_cases hze : z = e
    · exact Or.inl (hze ▸ Metric.mem_ball_self hδ)
    · exact Or.inr hze
  have hdisj : L ∩ (U ∩ V) = ∅ := by
    ext z
    simp only [mem_inter_iff, U, V, Metric.mem_ball, mem_compl_iff, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    intro hzL hdist hze
    exact hdist.not_ge (hall z hzL hze)
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.2 U V hU hV hsub hdisj with hLU | hLV
  · exact (hLU he').not_ge (hall e' he' hne)
  · exact hLV he rfl

private lemma one_lt_gelfandRadius_of_nonisolated_omega_stationary [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {D₀ : Set W} {f : W → W}
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (htime : ∀ z ∈ D₀, ContinuousOn (fun t ↦ S₀ t z) (Ici 0))
    (hstrong : IsStronglyConeMonotoneOn C ⊤ S₀ D₀)
    {x e : W} (hxD₀ : x ∈ D₀)
    (hOm_sub : omegaLimit atTop S₀ {x} ⊆ D₀)
    (hf_zero : ∀ z ∈ omegaLimit atTop S₀ {x}, f z = 0)
    (he_om : e ∈ omegaLimit atTop S₀ {x})
    (hnoniso : ∀ δ > 0, ∃ z ∈ omegaLimit atTop S₀ {x}, z ≠ e ∧ dist z e < δ)
    (hpos : HasStronglyPositiveLinearizationAt C ⊤ f e) :
    1 < gelfandRadius (NormedSpace.exp (fderiv ℝ f e)) := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  have hseq : ∀ k : ℕ, ∃ z ∈ omegaLimit atTop S₀ {x},
      z ≠ e ∧ dist z e < 1 / ((k : ℝ) + 1) := fun k ↦
    hnoniso (1 / ((k : ℝ) + 1)) (by positivity)
  choose z hz_om hz_ne hz_dist using hseq
  have hz_tend : Tendsto z atTop (nhds e) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hz_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let w : ℕ → W := fun k ↦ ‖z k - e‖⁻¹ • (z k - e)
  have hw_sp : ∀ k : ℕ, w k ∈ Metric.sphere (0 : W) 1 := fun k ↦ by
    have hpos_k : 0 < ‖z k - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne k))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_k),
      inv_mul_cancel₀ hpos_k.ne']
  obtain ⟨v₀, hv₀_sp, ψ, hψ, hv₀_tend⟩ := (isCompact_sphere (0 : W) 1).tendsto_subseq hw_sp
  have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_sp
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  set L_e : W →L[ℝ] W := fderiv ℝ f e
  set T_e : W →L[ℝ] W := NormedSpace.exp L_e
  have hd_fe : HasFDerivAt f L_e e := (hasStronglyPositiveLinearizationAt_iff.mp hpos).1.hasFDerivAt
  have hLw_zero : Tendsto (fun j : ℕ ↦ L_e (w (ψ j))) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ho := (hz_tend.comp hψ.tendsto_atTop).eventually
      (Asymptotics.isLittleO_iff.mp hd_fe.isLittleO (half_pos hε))
    refine ho.mono fun j hj ↦ ?_
    have hzk_ne : 0 < ‖z (ψ j) - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne (ψ j)))
    have hf_z : f (z (ψ j)) = 0 := hf_zero (z (ψ j)) (hz_om (ψ j))
    have hf_e : f e = 0 := hf_zero e he_om
    change ‖f (z (ψ j)) - f e - L_e (z (ψ j) - e)‖ ≤ (ε / 2) * ‖z (ψ j) - e‖ at hj
    rw [hf_z, hf_e, sub_self, zero_sub, norm_neg] at hj
    rw [dist_zero_right]
    have hrew : ‖L_e (w (ψ j))‖ = ‖z (ψ j) - e‖⁻¹ * ‖L_e (z (ψ j) - e)‖ := by
      dsimp [w]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzk_ne)]
    rw [hrew]
    have hle : ‖z (ψ j) - e‖⁻¹ * ‖L_e (z (ψ j) - e)‖ ≤ ε / 2 := by
      rw [inv_mul_le_iff₀ hzk_ne]
      linarith only [hj]
    linarith only [hle, hε]
  have hLv₀ : L_e v₀ = 0 :=
    tendsto_nhds_unique ((L_e.continuous.tendsto v₀).comp hv₀_tend) hLw_zero
  have hTv₀ : T_e v₀ = (1 : ℝ) • v₀ := by
    simpa [T_e] using exp_apply_eq_self_of_ker hLv₀
  have h1_le : 1 ≤ gelfandRadius T_e := by
    have heigC : T_e.complexify (TauCeti.Complexification.ofReal v₀) =
        (1 : ℂ) • TauCeti.Complexification.ofReal v₀ := by
      rw [ContinuousLinearMap.complexify_ofReal, hTv₀]
      ext <;> simp
    have hneC : TauCeti.Complexification.ofReal v₀ ≠ 0 := fun h0 ↦
      hv₀_ne (by simpa using congrArg TauCeti.Complexification.re h0)
    simpa using ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
  refine lt_of_le_of_ne h1_le fun hr1 ↦ ?_
  have hsp : IsStronglyPositiveOp (C : Set W) T_e := by
    simpa [T_e, L_e] using isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top hpos
      zero_lt_one
  obtain ⟨-, ⟨u_e, hu_e_int, -, hspan, -⟩, -, -, -, -⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hC_solid
      (isCompactOperator_of_locallyCompactSpace_dom T_e) hsp
  obtain ⟨c, hc⟩ := hspan v₀ (hr1 ▸ hTv₀)
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hnv₀_int : -v₀ ∈ interior (C : Set W) := by
      have hrew : -v₀ = (-c) • u_e := by rw [hc, neg_smul]
      rw [hrew]
      exact hC_solid.smul_mem_interior (neg_pos.mpr hc_neg) hu_e_int
    have hnw_tend : Tendsto (fun j ↦ -w (ψ j)) atTop (nhds (-v₀)) := hv₀_tend.neg
    obtain ⟨j, hj_int⟩ := (hnw_tend.eventually (isOpen_interior.mem_nhds hnv₀_int)).exists
    have hpos_j : 0 < ‖z (ψ j) - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne (ψ j)))
    have hez_C : e - z (ψ j) ∈ C := by
      have h := C.smul_mem hpos_j.le (interior_subset hj_int)
      have hrew : ‖z (ψ j) - e‖ • (-w (ψ j)) = e - z (ψ j) := by
        dsimp [w]
        rw [smul_neg, smul_inv_smul₀ hpos_j.ne', neg_sub]
      rwa [hrew] at h
    exact hz_ne (ψ j) (eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper
      (fun _ _ _ _ ↦ trivial) hsem hinv htime hstrong hxD₀ (hOm_sub (hz_om (ψ j)))
      (hOm_sub he_om) (hz_om (ψ j)) he_om hez_C)
  · exact hv₀_ne (by simpa using hc)
  · have hv₀_int : v₀ ∈ interior (C : Set W) := by
      rw [hc]
      exact hC_solid.smul_mem_interior hc_pos hu_e_int
    obtain ⟨j, hj_int⟩ := (hv₀_tend.eventually (isOpen_interior.mem_nhds hv₀_int)).exists
    have hpos_j : 0 < ‖z (ψ j) - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_ne (ψ j)))
    have hze_C : z (ψ j) - e ∈ C := by
      have h := C.smul_mem hpos_j.le (interior_subset hj_int)
      simpa [w, smul_inv_smul₀ hpos_j.ne'] using h
    exact hz_ne (ψ j) (eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper
      (fun _ _ _ _ ↦ trivial) hsem hinv htime hstrong hxD₀ (hOm_sub he_om)
      (hOm_sub (hz_om (ψ j))) he_om (hz_om (ψ j)) hze_C).symm

private lemma exists_continuous_dualEigenvector_family [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {L_set Ω₀ : Set W} (hL_comp : IsCompact L_set) (hL_ne : L_set.Nonempty)
    (hΩ₀_open : IsOpen Ω₀) (hLΩ₀ : L_set ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    (hpos_set : ∀ e ∈ L_set, HasStronglyPositiveLinearizationAt C ⊤ f e)
    (hr_gt1 : ∀ e ∈ L_set, 1 < gelfandRadius (NormedSpace.exp (fderiv ℝ f e))) :
    ∃ (φ_map : W → StrongDual ℝ W) (η₀ α₀ β₀ : ℝ),
      0 < η₀ ∧ 0 < α₀ ∧ 0 < β₀ ∧
      ContinuousOn φ_map L_set ∧
      (∀ e ∈ L_set, φ_map e ∈ dualCone (C : Set W)) ∧
      (∀ e ∈ L_set, ∀ w : W,
        (φ_map e) (NormedSpace.exp (fderiv ℝ f e) w) =
          gelfandRadius (NormedSpace.exp (fderiv ℝ f e)) * (φ_map e) w) ∧
      (∀ e ∈ L_set, 1 + 2 * η₀ ≤ gelfandRadius (NormedSpace.exp (fderiv ℝ f e))) ∧
      (∀ e ∈ L_set, ∀ w ∈ (C : Set W), α₀ * ‖w‖ ≤ (φ_map e) w) ∧
      (∀ e ∈ L_set, ‖φ_map e‖ ≤ β₀) := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  obtain ⟨vStar, hvStar_int⟩ := hC_int
  have hvStar_C : vStar ∈ (C : Set W) := interior_subset hvStar_int
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ hC_solid.1.zero_notMem_interior (h0 ▸ hvStar_int)
  obtain ⟨ρ₀, hρ₀_pos, hball_vStar⟩ := Metric.isOpen_iff.mp isOpen_interior vStar hvStar_int
  let ρStar : ℝ := ρ₀ / 2
  have hρStar_pos : 0 < ρStar := half_pos hρ₀_pos
  have hcb_vStar : Metric.closedBall vStar ρStar ⊆ (C : Set W) :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀_pos)).trans
      (hball_vStar.trans interior_subset)
  let β₀ : ℝ := ρStar⁻¹
  have hβ₀_pos : 0 < β₀ := inv_pos.mpr hρStar_pos
  have hnorm_dual_le : ∀ ξ ∈ dualCone (C : Set W), ξ vStar = 1 → ‖ξ‖ ≤ β₀ := by
    intro ξ hξ hξ1
    refine ContinuousLinearMap.opNorm_le_bound ξ hβ₀_pos.le fun w ↦ ?_
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u_w : W := ‖w‖⁻¹ • w
      have hu_norm : ‖u_w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
      have h1_mem : vStar + ρStar • u_w ∈ (C : Set W) := hcb_vStar <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hρStar_pos, hu_norm, mul_one]
      have h2_mem : vStar - ρStar • u_w ∈ (C : Set W) := hcb_vStar <| by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos hρStar_pos, hu_norm, mul_one]
      have hp1 : 0 ≤ ξ (vStar + ρStar • u_w) := hξ _ h1_mem
      have hp2 : 0 ≤ ξ (vStar - ρStar • u_w) := hξ _ h2_mem
      rw [map_add, map_smul, smul_eq_mul, hξ1] at hp1
      rw [map_sub, map_smul, smul_eq_mul, hξ1] at hp2
      have hle' : |ξ u_w| ≤ β₀ := by
        have habs : ρStar * |ξ u_w| ≤ 1 := by
          rw [← abs_of_pos hρStar_pos, ← abs_mul]
          exact abs_le.mpr ⟨by linarith only [hp1], by linarith only [hp2]⟩
        dsimp [β₀]
        rw [← one_div, le_div_iff₀ hρStar_pos]
        linarith only [habs]
      have hrew : ‖ξ w‖ = ‖w‖ * |ξ u_w| := by
        have hw_eq : w = ‖w‖ • u_w := by simp [u_w, smul_inv_smul₀ hwn.ne']
        conv_lhs => rw [hw_eq]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hwn, Real.norm_eq_abs]
      rw [hrew, mul_comm β₀]
      exact mul_le_mul_of_nonneg_left hle' hwn.le
  let T_map : W → (W →L[ℝ] W) := fun e ↦ NormedSpace.exp (fderiv ℝ f e)
  let r_map : W → ℝ := fun e ↦ gelfandRadius (T_map e)
  have hex_φ : ∀ e : ↥L_set, ∃ ξ : StrongDual ℝ W,
      ξ ∈ dualCone (C : Set W) ∧ ξ vStar = 1 ∧ (∀ w ∈ (C : Set W), w ≠ 0 → 0 < ξ w) ∧
      (∀ w : W, ξ (T_map e.1 w) = r_map e.1 * ξ w) ∧
      (∀ (μ : ℝ) (ζ : StrongDual ℝ W), ζ ∈ dualCone (C : Set W) → ζ vStar = 1 →
        (∀ w : W, ζ (T_map e.1 w) = μ * ζ w) → μ = r_map e.1 ∧ ζ = ξ) := by
    intro e
    have hsp : IsStronglyPositiveOp (C : Set W) (T_map e.1) := by
      simpa [T_map] using
        isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top (hpos_set e.1 e.2)
          zero_lt_one
    obtain ⟨-, ⟨u_e, hu_e_int, hTu_e, -, -⟩, ⟨ψ₀, hψ₀_cone, hψ₀_pos, hTψ₀⟩, hfin_eig, -, -⟩ :=
      ContinuousLinearMap.kreinRutman_stronglyPositive hC_solid
        (isCompactOperator_of_locallyCompactSpace_dom (T_map e.1)) hsp
    have hψ₀_v : 0 < ψ₀ vStar := hψ₀_pos vStar hvStar_C hvStar_ne
    let ξ : StrongDual ℝ W := (ψ₀ vStar)⁻¹ • ψ₀
    have hξ_cone : ξ ∈ dualCone (C : Set W) :=
      smul_mem_dualCone (inv_nonneg.mpr hψ₀_v.le) hψ₀_cone
    have hξ_v : ξ vStar = 1 := by simp [ξ, inv_mul_cancel₀ hψ₀_v.ne']
    have hξ_pos : ∀ w ∈ (C : Set W), w ≠ 0 → 0 < ξ w := fun w hwC hw0 ↦ by
      change 0 < (ψ₀ vStar)⁻¹ * ψ₀ w
      exact mul_pos (inv_pos.mpr hψ₀_v) (hψ₀_pos w hwC hw0)
    have hξ_eig : ∀ w : W, ξ (T_map e.1 w) = r_map e.1 * ξ w := fun w ↦ by
      have h0 : ψ₀ (T_map e.1 w) = r_map e.1 * ψ₀ w := by
        simpa [ContinuousLinearMap.precomp_apply, r_map] using
          congrArg (fun g : StrongDual ℝ W ↦ g w) hTψ₀
      change (ψ₀ vStar)⁻¹ * ψ₀ (T_map e.1 w) = r_map e.1 * ((ψ₀ vStar)⁻¹ * ψ₀ w)
      rw [h0]
      ring
    refine ⟨ξ, hξ_cone, hξ_v, hξ_pos, hξ_eig, fun μ ζ hζ_cone hζ_v hζ_eig ↦ ?_⟩
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ_v
    have hζ_ue : 0 < ζ u_e := dualCone_apply_pos_of_mem_interior hu_e_int hζ_cone hζ_ne
    have hμ_eq : μ = r_map e.1 := by
      have h1 : μ * ζ u_e = r_map e.1 * ζ u_e := by
        calc μ * ζ u_e = ζ (T_map e.1 u_e) := (hζ_eig u_e).symm
          _ = ζ (r_map e.1 • u_e) := by rw [hTu_e]
          _ = r_map e.1 * ζ u_e := by rw [map_smul, smul_eq_mul]
      exact mul_right_cancel₀ hζ_ue.ne' h1
    refine ⟨hμ_eq, ?_⟩
    let A_e : W →ₗ[ℝ] W := (T_map e.1 - r_map e.1 • (1 : W →L[ℝ] W)).toLinearMap
    have hA_sub_ξ : LinearMap.range A_e ≤ LinearMap.ker ξ.toLinearMap := by
      rintro _ ⟨w, rfl⟩
      simp [A_e, hξ_eig w]
    have hA_sub_ζ : LinearMap.range A_e ≤ LinearMap.ker ζ.toLinearMap := by
      rintro _ ⟨w, rfl⟩
      simp [A_e, hζ_eig w, hμ_eq]
    have hkerA : LinearMap.ker A_e = Module.End.eigenspace (T_map e.1).toLinearMap (r_map e.1) := by
      ext w
      rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
      simp [A_e, sub_eq_zero]
    have hfin_kerA : Module.finrank ℝ (LinearMap.ker A_e) = 1 := by
      rw [hkerA]
      exact hfin_eig
    have hrange_ξ : LinearMap.range ξ.toLinearMap = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact fun s ↦ ⟨s • vStar, by simp [hξ_v]⟩
    have hfin_eq : Module.finrank ℝ (LinearMap.range A_e) =
        Module.finrank ℝ (LinearMap.ker ξ.toLinearMap) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A_e
      have h2 := LinearMap.finrank_range_add_finrank_ker ξ.toLinearMap
      rw [hfin_kerA] at h1
      rw [hrange_ξ, finrank_top, Module.finrank_self] at h2
      change Module.finrank ℝ (LinearMap.range A_e) + 1 = Module.finrank ℝ W at h1
      change 1 + Module.finrank ℝ (LinearMap.ker ξ.toLinearMap) = Module.finrank ℝ W at h2
      omega
    have hA_eq_ξ : LinearMap.range A_e = LinearMap.ker ξ.toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq hA_sub_ξ hfin_eq
    have hker_le : LinearMap.ker ξ.toLinearMap ≤ LinearMap.ker ζ.toLinearMap :=
      hA_eq_ξ ▸ hA_sub_ζ
    ext w
    have hw_ker : w - ξ w • vStar ∈ LinearMap.ker ξ.toLinearMap := by simp [hξ_v]
    have hζ_ker : ζ (w - ξ w • vStar) = 0 := hker_le hw_ker
    rw [map_sub, map_smul, smul_eq_mul, hζ_v, mul_one, sub_eq_zero] at hζ_ker
    exact hζ_ker
  choose φ_sub hφ_cone hφ_v hφ_pos hφ_eig hφ_uniq using hex_φ
  classical
  let φ_map : W → StrongDual ℝ W := fun e ↦
    if he : e ∈ L_set then φ_sub ⟨e, he⟩ else 0
  have hφ_eq : ∀ e : ↥L_set, φ_map e.1 = φ_sub e := fun e ↦ by simp [φ_map, e.2]
  have hbilin : Continuous fun p : StrongDual ℝ W × W ↦ p.1 p.2 :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := ℝ)).continuous
  have hsplit := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ₀_open).mp (by simpa using hf_c1)
  have hT_cont : ContinuousOn T_map L_set :=
    continuous_exp_real.comp_continuousOn ((contDiffOn_zero.mp hsplit.2.2).mono hLΩ₀)
  obtain ⟨e_max, -, he_max⟩ :=
    hL_comp.exists_isMaxOn hL_ne (continuous_norm.comp_continuousOn hT_cont)
  set M_T : ℝ := ‖T_map e_max‖
  have hr_le_MT : ∀ e ∈ L_set, r_map e ≤ M_T := fun e he ↦
    (gelfandRadius_le_norm (T_map e)).trans (he_max he)
  have hpair_cont : Continuous fun e : ↥L_set ↦ (r_map e.1, φ_sub e) := by
    rw [continuous_iff_seqContinuous]
    intro eseq e_lim he_tend
    let K_box : Set (ℝ × StrongDual ℝ W) :=
      Icc 0 M_T ×ˢ Metric.closedBall (0 : StrongDual ℝ W) β₀
    have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hmem_K : ∀ k : ℕ, (r_map (eseq k).1, φ_sub (eseq k)) ∈ K_box := fun k ↦
      ⟨⟨gelfandRadius_nonneg _, hr_le_MT (eseq k).1 (eseq k).2⟩,
        mem_closedBall_zero_iff.mpr (hnorm_dual_le _ (hφ_cone (eseq k)) (hφ_v (eseq k)))⟩
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    rcases hnot with ⟨ε_c, hε_c_pos, hfreq⟩
    obtain ⟨ν, hν_mono, hν_ge⟩ := exists_strictMono_of_frequently hfreq
    obtain ⟨⟨μ, ζ⟩, -, ψ₀, hψ₀_mono, hsub_tend⟩ :=
      hK_comp.tendsto_subseq fun k ↦ hmem_K (ν k)
    let ψ : ℕ → ℕ := ν ∘ ψ₀
    have hψ : StrictMono ψ := hν_mono.comp hψ₀_mono
    have hr_sub : Tendsto (fun j ↦ r_map (eseq (ψ j)).1) atTop (nhds μ) :=
      (continuous_fst.tendsto _).comp hsub_tend
    have hφ_sub_tend : Tendsto (fun j ↦ φ_sub (eseq (ψ j))) atTop (nhds ζ) :=
      (continuous_snd.tendsto _).comp hsub_tend
    have hζ_cone : ζ ∈ dualCone (C : Set W) :=
      (isClosed_dualCone (C : Set W)).mem_of_tendsto hφ_sub_tend
        (Eventually.of_forall fun j ↦ hφ_cone (eseq (ψ j)))
    have hζ_v : ζ vStar = 1 := tendsto_nhds_unique
      (((ContinuousLinearMap.apply ℝ ℝ vStar).continuous.tendsto ζ).comp hφ_sub_tend)
      (tendsto_const_nhds.congr fun j ↦ (hφ_v (eseq (ψ j))).symm)
    have he_val_tend : Tendsto (fun j ↦ (eseq (ψ j)).1) atTop (nhdsWithin e_lim.1 L_set) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_subtype_val.tendsto e_lim).comp (he_tend.comp hψ.tendsto_atTop),
          Eventually.of_forall fun j ↦ (eseq (ψ j)).2⟩
    have hT_sub_tend : Tendsto (fun j ↦ T_map (eseq (ψ j)).1) atTop (nhds (T_map e_lim.1)) :=
      (hT_cont e_lim.1 e_lim.2).tendsto.comp he_val_tend
    have hζ_eig : ∀ w : W, ζ (T_map e_lim.1 w) = μ * ζ w := fun w ↦ by
      have hTw_tend : Tendsto (fun j ↦ T_map (eseq (ψ j)).1 w) atTop (nhds (T_map e_lim.1 w)) :=
        ((ContinuousLinearMap.apply ℝ W w).continuous.tendsto _).comp hT_sub_tend
      have hlhs : Tendsto (fun j ↦ (φ_sub (eseq (ψ j))) (T_map (eseq (ψ j)).1 w)) atTop
          (nhds (ζ (T_map e_lim.1 w))) :=
        (hbilin.tendsto (ζ, T_map e_lim.1 w)).comp (hφ_sub_tend.prodMk_nhds hTw_tend)
      have hrhs : Tendsto (fun j ↦ r_map (eseq (ψ j)).1 * (φ_sub (eseq (ψ j))) w) atTop
          (nhds (μ * ζ w)) :=
        hr_sub.mul (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto ζ).comp hφ_sub_tend)
      exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦ (hφ_eig (eseq (ψ j)) w).symm)
    obtain ⟨hμ, hζ⟩ := hφ_uniq e_lim μ ζ hζ_cone hζ_v hζ_eig
    have hlim_eq : (μ, ζ) = (r_map e_lim.1, φ_sub e_lim) := Prod.ext hμ hζ
    rw [hlim_eq] at hsub_tend
    have hdist_zero : Tendsto (fun j ↦ dist (r_map (eseq (ψ j)).1, φ_sub (eseq (ψ j)))
        (r_map e_lim.1, φ_sub e_lim)) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hsub_tend
    have hle0 : ε_c ≤ 0 := ge_of_tendsto hdist_zero (Eventually.of_forall fun j ↦ hν_ge (ψ₀ j))
    linarith only [hε_c_pos, hle0]
  have hr_cont : ContinuousOn r_map L_set :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_fst.comp hpair_cont)
  have hφ_cont : ContinuousOn φ_map L_set := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_snd.comp hpair_cont).congr fun e ↦ (hφ_eq e).symm
  obtain ⟨e_min, he_min_mem, he_min⟩ := hL_comp.exists_isMinOn hL_ne hr_cont
  have hr_min_gt : 1 < r_map e_min := hr_gt1 e_min he_min_mem
  set η₀ : ℝ := (r_map e_min - 1) / 2 with hη₀_def
  have hη₀_pos : 0 < η₀ := by linarith only [hη₀_def, hr_min_gt]
  let S₁ : Set W := (C : Set W) ∩ Metric.sphere (0 : W) 1
  have hS₁_comp : IsCompact S₁ := (isCompact_sphere (0 : W) 1).inter_left hC_closed
  have hvStar_pos : 0 < ‖vStar‖ := norm_pos_iff.mpr hvStar_ne
  have hS₁_ne : S₁.Nonempty := ⟨‖vStar‖⁻¹ • vStar,
    C.smul_mem (inv_nonneg.mpr hvStar_pos.le) hvStar_C, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvStar_pos), inv_mul_cancel₀ hvStar_pos.ne']⟩
  have heval_cont : ContinuousOn (fun p : W × W ↦ (φ_map p.1) p.2) (L_set ×ˢ S₁) := by
    have h1 : ContinuousOn (fun p : W × W ↦ (φ_map p.1, p.2)) (L_set ×ˢ S₁) :=
      (hφ_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).prodMk continuousOn_snd
    exact hbilin.comp_continuousOn h1
  obtain ⟨⟨e_α, w_α⟩, ⟨he_α, hw_α⟩, hmin_α⟩ :=
    (hL_comp.prod hS₁_comp).exists_isMinOn (hL_ne.prod hS₁_ne) heval_cont
  let α₀ : ℝ := (φ_map e_α) w_α
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]
    rw [hφ_eq ⟨e_α, he_α⟩]
    have hw_ne : w_α ≠ 0 := fun h0 ↦ by
      have hn : ‖w_α‖ = 1 := mem_sphere_zero_iff_norm.mp hw_α.2
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    exact hφ_pos ⟨e_α, he_α⟩ w_α hw_α.1 hw_ne
  refine ⟨φ_map, η₀, α₀, β₀, hη₀_pos, hα₀_pos, hβ₀_pos, hφ_cont,
    fun e he ↦ hφ_eq ⟨e, he⟩ ▸ hφ_cone ⟨e, he⟩,
    fun e he w ↦ hφ_eq ⟨e, he⟩ ▸ hφ_eig ⟨e, he⟩ w,
    fun e he ↦ by
      have hle : r_map e_min ≤ r_map e := he_min he
      dsimp [η₀]
      linarith only [hle, hr_min_gt],
    fun e he w hwC ↦ ?_,
    fun e he ↦ hφ_eq ⟨e, he⟩ ▸ hnorm_dual_le _ (hφ_cone ⟨e, he⟩) (hφ_v ⟨e, he⟩)⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let w₁ : W := ‖w‖⁻¹ • w
    have hw₁_S₁ : w₁ ∈ S₁ := ⟨C.smul_mem (inv_nonneg.mpr hwn.le) hwC, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
        inv_mul_cancel₀ hwn.ne']⟩
    have hmin_all : ∀ p ∈ L_set ×ˢ S₁, α₀ ≤ (φ_map p.1) p.2 := hmin_α
    have hge : α₀ ≤ (φ_map e) w₁ := hmin_all (e, w₁) ⟨he, hw₁_S₁⟩
    have hw_eq : w = ‖w‖ • w₁ := by simp [w₁, smul_inv_smul₀ hwn.ne']
    conv_rhs => rw [hw_eq]
    rw [map_smul, smul_eq_mul, mul_comm α₀]
    exact mul_le_mul_of_nonneg_left hge hwn.le

omit [FiniteDimensional ℝ W] in
private lemma gronwall_semiflow_Icc {D₀ Ω₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t) :
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ (u v : W), u ∈ D₀ → v ∈ D₀ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖S₀ t v - S₀ t u‖ ≤ ‖v - u‖ * Real.exp K_lip := by
  obtain ⟨K_D, hLip_D⟩ :=
    exists_lipschitzOnWith_c1_compact_convex hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1
  refine ⟨K_D, K_D.coe_nonneg, fun u v hu hv t ht ↦ ?_⟩
  have hcu : ContinuousOn (fun s ↦ S₀ s u) (Icc 0 1) :=
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs.1, hu⟩
  have hcv : ContinuousOn (fun s ↦ S₀ s v) (Icc 0 1) :=
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs.1, hv⟩
  have hdu : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun τ ↦ S₀ τ u) (f (S₀ s u)) (Ici s) s :=
    fun s hs ↦ (hode u hu s hs.1).mono fun τ (hτ : s ≤ τ) ↦ hs.1.trans hτ
  have hdv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun τ ↦ S₀ τ v) (f (S₀ s v)) (Ici s) s :=
    fun s hs ↦ (hode v hv s hs.1).mono fun τ (hτ : s ≤ τ) ↦ hs.1.trans hτ
  have h0_le : dist (S₀ 0 v) (S₀ 0 u) ≤ ‖v - u‖ := by
    rw [hsem.1 v hv, hsem.1 u hu, dist_eq_norm]
  have hd := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ D₀) (v := fun _ ↦ f)
    (fun _ _ ↦ hLip_D) hcv hdv (fun s hs ↦ hinv hs.1 hv)
    hcu hdu (fun s hs ↦ hinv hs.1 hu) h0_le t ht
  rw [dist_eq_norm, sub_zero] at hd
  have hexp_le : Real.exp ((K_D : ℝ) * t) ≤ Real.exp (K_D : ℝ) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right K_D.coe_nonneg ht.2)
  exact hd.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))

omit [FiniteDimensional ℝ W] in
private lemma exists_norm_exp_Icc_bound [CompleteSpace W] {D₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_ne : D₀.Nonempty)
    {G : W → (W →L[ℝ] W)} (hG_cont : ContinuousOn G D₀) :
    ∃ M_exp : ℝ, 0 < M_exp ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D₀, ‖NormedSpace.exp ((1 - t) • G z)‖ ≤ M_exp := by
  have hexp_cont : ContinuousOn (fun p : ℝ × W ↦ ‖NormedSpace.exp ((1 - p.1) • G p.2)‖)
      (Icc (0 : ℝ) 1 ×ˢ D₀) :=
    continuous_norm.comp_continuousOn <| continuous_exp_real.comp_continuousOn <|
      ((continuousOn_const.sub continuousOn_fst).smul
        (hG_cont.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2))
  obtain ⟨p_max, -, hp_max⟩ := (isCompact_Icc.prod hD₀_comp).exists_isMaxOn
    ((nonempty_Icc.mpr zero_le_one).prod hD₀_ne) hexp_cont
  refine ⟨‖NormedSpace.exp ((1 - p_max.1) • G p_max.2)‖ + 1,
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,
    fun t ht z hz ↦ ?_⟩
  have hmax_all : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ D₀,
      ‖NormedSpace.exp ((1 - p.1) • G p.2)‖ ≤
        ‖NormedSpace.exp ((1 - p_max.1) • G p_max.2)‖ := hp_max
  have hle : ‖NormedSpace.exp ((1 - t) • G z)‖ ≤
      ‖NormedSpace.exp ((1 - p_max.1) • G p_max.2)‖ := hmax_all (t, z) ⟨ht, hz⟩
  linarith only [hle]

omit [FiniteDimensional ℝ W] in
private lemma norm_sub_exp_apply_le_of_deriv_Icc [CompleteSpace W]
    (L : W →L[ℝ] W) {u g : ℝ → W} {M C_g : ℝ} (hM_nonneg : 0 ≤ M)
    (hu_der : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (L (u t) + g t) (Icc 0 1) t)
    (hexp : ∀ t ∈ Icc (0 : ℝ) 1, ‖NormedSpace.exp ((1 - t) • L)‖ ≤ M)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ C_g) :
    ‖u 1 - NormedSpace.exp L (u 0)‖ ≤ M * C_g := by
  let ψ : ℝ → W := fun t ↦ NormedSpace.exp ((1 - t) • L) (u t)
  have hψ_der : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ
      (NormedSpace.exp ((1 - t) • L) (g t)) (Icc 0 1) t := by
    intro t ht
    have hsub_der : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 := (hasDerivAt_exp_smul_const L (1 - t)).scomp_of_eq t hsub_der rfl
    have hc : HasDerivWithinAt (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • L))
        (-(NormedSpace.exp ((1 - t) • L) * L)) (Icc 0 1) t := by
      change HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • L)) _ t at h1
      rw [neg_one_smul] at h1
      exact h1.hasDerivWithinAt
    refine (hc.clm_apply (hu_der t ht)).congr_deriv ?_
    rw [neg_apply, mul_apply_eq_comp, map_add, neg_add_cancel_left]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (C := M * C_g) hψ_der
    (fun t ht ↦ by
      have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hexp t ht_cc) (hg t ht_cc) (norm_nonneg _) hM_nonneg))
    1 ⟨zero_le_one, le_rfl⟩
  have hψ1 : ψ 1 = u 1 := by
    dsimp [ψ]
    rw [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hψ0 : ψ 0 = NormedSpace.exp L (u 0) := by
    dsimp [ψ]
    rw [sub_zero, one_smul]
  rw [hψ1, hψ0, sub_zero, mul_one] at hmvt
  exact hmvt

omit [FiniteDimensional ℝ W] in
private lemma eventually_step_linearization_approx [CompleteSpace W] {D₀ Ω₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    {xseq yseq eseq : ℕ → W}
    (hxD₀ : ∀ n, xseq n ∈ D₀) (hyD₀ : ∀ n, yseq n ∈ D₀) (heD₀ : ∀ n, eseq n ∈ D₀)
    (he_stat : ∀ n, IsStationaryPoint S₀ (eseq n))
    (hxe_tend : Tendsto (fun n ↦ ‖xseq n - eseq n‖) atTop (nhds 0))
    (hyx_tend : Tendsto (fun n ↦ ‖yseq n - xseq n‖) atTop (nhds 0)) :
    (∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ (u v : W), u ∈ D₀ → v ∈ D₀ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖S₀ t v - S₀ t u‖ ≤ ‖v - u‖ * Real.exp K_lip) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖(S₀ 1 (yseq n) - S₀ 1 (xseq n)) -
        NormedSpace.exp (fderiv ℝ f (eseq n)) (yseq n - xseq n)‖ ≤
          ε * ‖yseq n - xseq n‖) := by
  obtain ⟨K_lip, hK_nonneg, hgron⟩ :=
    gronwall_semiflow_Icc hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode
  refine ⟨⟨K_lip, hK_nonneg, hgron⟩, fun ε hε ↦ ?_⟩
  have hsplit := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ₀_open).mp (by simpa using hf_c1)
  have hdiffOn : DifferentiableOn ℝ f Ω₀ := hsplit.1
  have hfd_cont : ContinuousOn (fderiv ℝ f) D₀ := (contDiffOn_zero.mp hsplit.2.2).mono hD₀Ω₀
  obtain ⟨M_exp, hM_pos, hM_bound⟩ :=
    exists_norm_exp_Icc_bound hD₀_comp ⟨xseq 0, hxD₀ 0⟩ hfd_cont
  obtain ⟨θ, hθ_pos, hθ_eq⟩ :
      ∃ θ : ℝ, 0 < θ ∧ M_exp * (θ * Real.exp K_lip) = ε :=
    ⟨ε / (M_exp * Real.exp K_lip), div_pos hε (by positivity), by
      have hden : M_exp * Real.exp K_lip ≠ 0 := by positivity
      field_simp⟩
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hD₀_comp.uniformContinuousOn_of_continuous hfd_cont) θ hθ_pos
  have hye_tend : Tendsto (fun n ↦ ‖yseq n - eseq n‖) atTop (nhds 0) :=
    squeeze_zero (g := fun n ↦ ‖yseq n - xseq n‖ + ‖xseq n - eseq n‖)
      (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        have hrew : yseq n - eseq n = (yseq n - xseq n) + (xseq n - eseq n) := by abel
        rw [hrew]; exact norm_add_le _ _)
      (by simpa using hyx_tend.add hxe_tend)
  have hev_x : ∀ᶠ n in atTop, ‖xseq n - eseq n‖ * Real.exp K_lip < δ :=
    ((hxe_tend.mul_const (Real.exp K_lip)).eventually
      (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa using hδ_pos)))
  have hev_y : ∀ᶠ n in atTop, ‖yseq n - eseq n‖ * Real.exp K_lip < δ :=
    ((hye_tend.mul_const (Real.exp K_lip)).eventually
      (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa using hδ_pos)))
  refine (hev_x.and hev_y).mono fun n ⟨hnx, hny⟩ ↦ ?_
  let L_n : W →L[ℝ] W := fderiv ℝ f (eseq n)
  let B_n : Set W := D₀ ∩ Metric.ball (eseq n) δ
  let R_n : W → W := fun z ↦ f z - L_n z
  have hRn_lip : ∀ x ∈ B_n, ∀ y ∈ B_n, ‖R_n y - R_n x‖ ≤ θ * ‖y - x‖ := fun x hx y hy ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (s := B_n) (φ := L_n)
      (fun z hz ↦ hdiffOn.differentiableAt (hΩ₀_open.mem_nhds (hD₀Ω₀ hz.1)))
      (fun z hz ↦ (dist_eq_norm (fderiv ℝ f z) L_n ▸ hδ_uc z hz.1 (eseq n) (heD₀ n) hz.2).le)
      (hD₀_conv.inter (convex_ball (eseq n) δ)) hx hy
    have hrew : R_n y - R_n x = f y - f x - L_n (y - x) := by
      dsimp [R_n]
      rw [map_sub L_n y x]
      abel
    rwa [hrew]
  let u_n : ℝ → W := fun t ↦ S₀ t (yseq n) - S₀ t (xseq n)
  let g_n : ℝ → W := fun t ↦ R_n (S₀ t (yseq n)) - R_n (S₀ t (xseq n))
  have hu_der : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u_n (L_n (u_n t) + g_n t) (Icc 0 1) t := fun t ht ↦ by
    have hdy : HasDerivWithinAt (fun τ ↦ S₀ τ (yseq n)) (f (S₀ t (yseq n))) (Icc 0 1) t :=
      (hode (yseq n) (hyD₀ n) t ht.1).mono fun τ hτ ↦ hτ.1
    have hdx : HasDerivWithinAt (fun τ ↦ S₀ τ (xseq n)) (f (S₀ t (xseq n))) (Icc 0 1) t :=
      (hode (xseq n) (hxD₀ n) t ht.1).mono fun τ hτ ↦ hτ.1
    refine (hdy.sub hdx).congr_deriv ?_
    dsimp [u_n, g_n, R_n]
    rw [map_sub]
    abel
  have hduhamel := norm_sub_exp_apply_le_of_deriv_Icc L_n (u := u_n) (g := g_n)
    (C_g := θ * (‖yseq n - xseq n‖ * Real.exp K_lip)) hM_pos.le hu_der
    (fun t ht ↦ hM_bound t ht (eseq n) (heD₀ n))
    (fun t ht ↦ by
      have hxBn : S₀ t (xseq n) ∈ B_n := ⟨hinv ht.1 (hxD₀ n), by
        rw [Metric.mem_ball, dist_eq_norm, ← he_stat n ht.1]
        exact (hgron (eseq n) (xseq n) (heD₀ n) (hxD₀ n) t ht).trans_lt hnx⟩
      have hyBn : S₀ t (yseq n) ∈ B_n := ⟨hinv ht.1 (hyD₀ n), by
        rw [Metric.mem_ball, dist_eq_norm, ← he_stat n ht.1]
        exact (hgron (eseq n) (yseq n) (heD₀ n) (hyD₀ n) t ht).trans_lt hny⟩
      exact (hRn_lip _ hxBn _ hyBn).trans
        (mul_le_mul_of_nonneg_left (hgron (xseq n) (yseq n) (hxD₀ n) (hyD₀ n) t ht) hθ_pos.le))
  have hu0 : u_n 0 = yseq n - xseq n := by
    dsimp [u_n]
    rw [hsem.1 (yseq n) (hyD₀ n), hsem.1 (xseq n) (hxD₀ n)]
  have hrhs : M_exp * (θ * (‖yseq n - xseq n‖ * Real.exp K_lip)) = ε * ‖yseq n - xseq n‖ := by
    calc M_exp * (θ * (‖yseq n - xseq n‖ * Real.exp K_lip))
        = (M_exp * (θ * Real.exp K_lip)) * ‖yseq n - xseq n‖ := by ring
      _ = ε * ‖yseq n - xseq n‖ := by rw [hθ_eq]
  rw [hu0, hrhs] at hduhamel
  exact hduhamel

/-- **Hirsch and Smith–Thieme Improved Limit Set Dichotomy** (Smith & Thieme 1991, Theorem 2.5;
Smith 1995, Chapter 2, Theorem 2.5): on a compact convex domain `D₀ ⊆ Ω₀` in a nontrivial
finite-dimensional real normed space `W` with solid pointed cone `C`, let `S₀` be a strongly
`C`-monotone $C^1$ ODE semiflow satisfying `HirschSmithEquilibriumRegularity C ⊤ S₀ f D₀`. For any
distinct ordered initial conditions `x, y ∈ D₀` (`y - x ∈ C`, `x ≠ y`), either
1. `q - p ∈ interior (C : Set W)` for all `p ∈ omegaLimit atTop S₀ {x}` and all
   `q ∈ omegaLimit atTop S₀ {y}`, or
2. both `S₀ t x` and `S₀ t y` converge as `t → +∞` to the same stationary point `e ∈ D₀`. -/
theorem omegaLimit_improved_dichotomy [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {D₀ Ω₀ : Set W} (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀)
    (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn C ⊤ S₀ D₀)
    (hreg : HirschSmithEquilibriumRegularity C ⊤ S₀ f D₀)
    {x y : W} (hxD₀ : x ∈ D₀) (hyD₀ : y ∈ D₀) (hxy : y - x ∈ C) (hne : x ≠ y) :
    (∀ p ∈ omegaLimit atTop S₀ {x}, ∀ q ∈ omegaLimit atTop S₀ {y},
        q - p ∈ interior (C : Set W)) ∨
      (∃ e ∈ D₀, IsStationaryPoint S₀ e ∧
        Tendsto (fun t ↦ S₀ t x) atTop (nhds e) ∧
        Tendsto (fun t ↦ S₀ t y) atTop (nhds e)) := by
  rcases omegaLimit_dichotomy hC_closed hC_proper hD₀_comp (fun _ _ _ _ ↦ trivial) hsem hinv
      hjoint hstrong hxD₀ hyD₀ hxy hne with hsep | ⟨hOm_eq, hOm_stat⟩
  · exact Or.inl fun p hp q hq ↦ relConeInterior_top C ▸ hsep p hp q hq
  · set L_set : Set W := omegaLimit atTop S₀ {x}
    have hL_sub : L_set ⊆ D₀ := omegaLimit_singleton_subset hD₀_comp.isClosed hinv hxD₀
    have hL_comp : IsCompact L_set := isCompact_omegaLimit_singleton hD₀_comp hinv hxD₀
    have htime : ∀ z ∈ D₀, ContinuousOn (fun t ↦ S₀ t z) (Ici 0) := fun z hzD ↦
      hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hzD⟩
    have hL_conn : IsConnected L_set :=
      isConnected_omegaLimit_singleton hD₀_comp hinv hxD₀ (htime x hxD₀)
    obtain ⟨e₀, he₀⟩ := hL_conn.1
    by_cases hsingle : ∀ e ∈ L_set, e = e₀
    · refine Or.inr ⟨e₀, hL_sub he₀, hOm_stat e₀ he₀,
        tendsto_of_omegaLimit_subsingleton hD₀_comp hinv hxD₀ hsingle,
        tendsto_of_omegaLimit_subsingleton hD₀_comp hinv hyD₀ fun q hq ↦
          hsingle q (hOm_eq.symm ▸ hq)⟩
    · exfalso
      push Not at hsingle
      rcases hsingle with ⟨e₁, he₁, he₁_ne⟩
      have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
      have hnoniso : ∀ e ∈ L_set, ∀ δ > 0, ∃ z ∈ L_set, z ≠ e ∧ dist z e < δ := by
        intro e he δ hδ
        by_cases hee₀ : e = e₀
        · exact not_isolated_in_connected_of_exists_ne hL_conn he he₁ (hee₀ ▸ he₁_ne) hδ
        · exact not_isolated_in_connected_of_exists_ne hL_conn he he₀ (Ne.symm hee₀) hδ
      have hpos_all : ∀ e ∈ L_set, HasStronglyPositiveLinearizationAt C ⊤ f e := by
        intro e he
        rcases hirschSmithEquilibriumRegularity_iff.mp hreg e (hL_sub he) (hOm_stat e he) with
          hiso | hext | ⟨-, hpos_e⟩
        · exfalso
          rcases isIsolatedStationaryPointOn_iff.mp hiso with ⟨U, hU, heU, hU_iso⟩
          obtain ⟨δ, hδ_pos, hballU⟩ := Metric.isOpen_iff.mp hU e heU
          obtain ⟨z, hzL, hz_ne, hz_dist⟩ := hnoniso e he δ hδ_pos
          exact hz_ne (hU_iso z ⟨hballU hz_dist, hL_sub hzL⟩ (hOm_stat z hzL))
        · exfalso
          obtain ⟨z, hzL, hz_ne, -⟩ := hnoniso e he 1 zero_lt_one
          rcases isConeExtremalOn_iff.mp hext with hmin | hmax
          · exact hz_ne (eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper
              (fun _ _ _ _ ↦ trivial) hsem hinv htime hstrong hxD₀ (hL_sub he) (hL_sub hzL)
              he hzL (hmin z (hL_sub hzL))).symm
          · exact hz_ne (eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper
              (fun _ _ _ _ ↦ trivial) hsem hinv htime hstrong hxD₀ (hL_sub hzL) (hL_sub he)
              hzL he (hmax z (hL_sub hzL)))
        · exact hpos_e
      have hf_zero : ∀ e ∈ L_set, f e = 0 := fun e he ↦
        stationary_f_eq_zero hsem hode (hL_sub he) (hOm_stat e he)
      have hr_gt1 : ∀ e ∈ L_set, 1 < gelfandRadius (NormedSpace.exp (fderiv ℝ f e)) :=
        fun e he ↦ one_lt_gelfandRadius_of_nonisolated_omega_stationary hC_closed hC_proper
          hC_int hsem hinv htime hstrong hxD₀ hL_sub hf_zero he (hnoniso e he) (hpos_all e he)
      obtain ⟨φ_map, η₀, α₀, β₀, hη₀_pos, hα₀_pos, hβ₀_pos, hφ_cont, -, hφ_eig, hr_ge,
        hφ_lo, hφ_hi⟩ := exists_continuous_dualEigenvector_family hC_closed hC_proper hC_int
          hL_comp ⟨e₀, he₀⟩ hΩ₀_open (hL_sub.trans hD₀Ω₀) hf_c1 hpos_all hr_gt1
      let xseq : ℕ → W := fun n ↦ S₀ (n : ℝ) x
      let yseq : ℕ → W := fun n ↦ S₀ (n : ℝ) y
      have hxseq_D₀ : ∀ n, xseq n ∈ D₀ := fun n ↦ hinv (Nat.cast_nonneg n) hxD₀
      have hyseq_D₀ : ∀ n, yseq n ∈ D₀ := fun n ↦ hinv (Nat.cast_nonneg n) hyD₀
      have hxy_ne : ∀ n, xseq n ≠ yseq n := fun n h_eq ↦
        hne (injOn_semiflow_of_c1 hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode
          (Nat.cast_nonneg n) hxD₀ hyD₀ h_eq)
      have hyx_tend : Tendsto (fun n ↦ ‖yseq n - xseq n‖) atTop (nhds 0) := by
        by_contra hnot
        rw [Metric.tendsto_nhds] at hnot
        push Not at hnot
        rcases hnot with ⟨ε₀, hε₀_pos, hfreq⟩
        obtain ⟨nseq, hn_mono, hn_dist⟩ := exists_strictMono_of_frequently hfreq
        have hn_ge : ∀ k, ε₀ ≤ ‖yseq (nseq k) - xseq (nseq k)‖ := fun k ↦ by
          have hd := hn_dist k
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        obtain ⟨a, -, ψ₁, hψ₁, ha_tend⟩ := hD₀_comp.tendsto_subseq fun k ↦ hxseq_D₀ (nseq k)
        obtain ⟨b, -, ψ₂, hψ₂, hb_tend⟩ := hD₀_comp.tendsto_subseq fun k ↦ hyseq_D₀ (nseq (ψ₁ k))
        have ha_sub : Tendsto (fun k ↦ xseq (nseq (ψ₁ (ψ₂ k)))) atTop (nhds a) :=
          ha_tend.comp hψ₂.tendsto_atTop
        have ht_top : Tendsto (fun k ↦ (nseq (ψ₁ (ψ₂ k)) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp ((hn_mono.comp (hψ₁.comp hψ₂)).tendsto_atTop)
        have hab_norm : ε₀ ≤ ‖b - a‖ := ge_of_tendsto (hb_tend.sub ha_sub).norm
          (Eventually.of_forall fun k ↦ hn_ge (ψ₁ (ψ₂ k)))
        have hab_ne : a ≠ b := fun h_eq ↦ by
          simp [h_eq] at hab_norm
          linarith only [hε₀_pos, hab_norm]
        have hsep' := omegaLimit_separation_of_tendsto_lt hC_closed hC_proper hD₀_comp
          (fun _ _ _ _ ↦ trivial) hsem hinv hjoint hstrong hxD₀ hyD₀ hxy hne ht_top ha_sub
          hb_tend hab_ne e₀ he₀ e₀ (hOm_eq ▸ he₀)
        rw [relConeInterior_top, sub_self] at hsep'
        exact hC_solid.1.zero_notMem_interior hsep'
      have hex_en : ∀ n : ℕ, ∃ e ∈ L_set, ∀ z ∈ L_set, ‖xseq n - e‖ ≤ ‖xseq n - z‖ := fun n ↦ by
        obtain ⟨e, heL, hmin⟩ := hL_comp.exists_isMinOn ⟨e₀, he₀⟩
          (continuous_const.sub continuous_id).norm.continuousOn
        exact ⟨e, heL, fun z hz ↦ hmin hz⟩
      choose eseq heseq_L heseq_min using hex_en
      have hxe_tend : Tendsto (fun n ↦ ‖xseq n - eseq n‖) atTop (nhds 0) := by
        by_contra hnot
        rw [Metric.tendsto_nhds] at hnot
        push Not at hnot
        rcases hnot with ⟨ε₁, hε₁_pos, hfreq⟩
        obtain ⟨nseq, hn_mono, hn_dist⟩ := exists_strictMono_of_frequently hfreq
        have hn_ge : ∀ k, ε₁ ≤ ‖xseq (nseq k) - eseq (nseq k)‖ := fun k ↦ by
          have hd := hn_dist k
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        obtain ⟨p, -, ψ, hψ, hp_tend⟩ := hD₀_comp.tendsto_subseq fun k ↦ hxseq_D₀ (nseq k)
        have hp_om : p ∈ L_set := mem_omegaLimit_of_tendsto
          (tendsto_natCast_atTop_atTop.comp ((hn_mono.comp hψ).tendsto_atTop))
          (Eventually.of_forall fun _ ↦ mem_singleton x) hp_tend
        have hlim0 : Tendsto (fun k ↦ ‖xseq (nseq (ψ k)) - p‖) atTop (nhds 0) := by
          simpa using (hp_tend.sub_const p).norm
        have hge_ε₁ : ∀ k, ε₁ ≤ ‖xseq (nseq (ψ k)) - p‖ := fun k ↦
          (hn_ge (ψ k)).trans (heseq_min (nseq (ψ k)) p hp_om)
        have hle0 : ε₁ ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall hge_ε₁)
        linarith only [hε₁_pos, hle0]
      obtain ⟨⟨K_lip, hK_nonneg, hgron⟩, hlin_approx⟩ := eventually_step_linearization_approx
        hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode hxseq_D₀ hyseq_D₀
        (fun n ↦ hL_sub (heseq_L n)) (fun n ↦ hOm_stat (eseq n) (heseq_L n)) hxe_tend hyx_tend
      have hx_succ : ∀ n, S₀ 1 (xseq n) = xseq (n + 1) := fun n ↦ by
        dsimp [xseq]
        rw [Nat.cast_succ, add_comm, hsem.2.1 zero_le_one (Nat.cast_nonneg n) x hxD₀]
      have hy_succ : ∀ n, S₀ 1 (yseq n) = yseq (n + 1) := fun n ↦ by
        dsimp [yseq]
        rw [Nat.cast_succ, add_comm, hsem.2.1 zero_le_one (Nat.cast_nonneg n) y hyD₀]
      have hee_tend : Tendsto (fun n ↦ ‖eseq (n + 1) - eseq n‖) atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa using (hxe_tend.mul_const (Real.exp K_lip)).const_mul 2)
        have h1 : ‖xseq (n + 1) - eseq n‖ ≤ ‖xseq n - eseq n‖ * Real.exp K_lip := by
          conv_lhs => rw [← hx_succ n, ← hOm_stat (eseq n) (heseq_L n) zero_le_one]
          exact hgron (eseq n) (xseq n) (hL_sub (heseq_L n)) (hxseq_D₀ n) 1 ⟨zero_le_one, le_rfl⟩
        have h2 : ‖xseq (n + 1) - eseq (n + 1)‖ ≤ ‖xseq (n + 1) - eseq n‖ :=
          heseq_min (n + 1) (eseq n) (heseq_L n)
        have hrew : eseq (n + 1) - eseq n =
            (xseq (n + 1) - eseq n) - (xseq (n + 1) - eseq (n + 1)) := by abel
        rw [hrew]
        exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
      have hφ_diff_tend : Tendsto (fun n ↦ ‖φ_map (eseq (n + 1)) - φ_map (eseq n)‖)
          atTop (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
          (hL_comp.uniformContinuousOn_of_continuous hφ_cont) ε hε
        have hev := hee_tend.eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa using hδ_pos))
        refine hev.mono fun n hn ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
        exact hδ_uc (eseq (n + 1)) (heseq_L (n + 1)) (eseq n) (heseq_L n)
          (by simpa [dist_eq_norm] using hn)
      obtain ⟨ε_rem, hε_rem_pos, hε_rem_eq⟩ :
          ∃ ε_rem : ℝ, 0 < ε_rem ∧ β₀ * ε_rem = (1 / 2) * (η₀ * α₀) :=
        ⟨(η₀ * α₀) / (2 * β₀), by positivity, by
          have hb : β₀ ≠ 0 := hβ₀_pos.ne'
          field_simp⟩
      obtain ⟨ε_φ, hε_φ_pos, hε_φ_eq⟩ :
          ∃ ε_φ : ℝ, 0 < ε_φ ∧ ε_φ * Real.exp K_lip = (1 / 2) * (η₀ * α₀) :=
        ⟨(η₀ * α₀) / (2 * Real.exp K_lip), by positivity, by
          have he : Real.exp K_lip ≠ 0 := by positivity
          field_simp⟩
      have hev1 := hlin_approx ε_rem hε_rem_pos
      have hev2 := hφ_diff_tend.eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa using hε_φ_pos))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
      have hstep_grow : ∀ n ≥ N₀,
          (φ_map (eseq n)) (yseq n - xseq n) ≤
            (φ_map (eseq (n + 1))) (yseq (n + 1) - xseq (n + 1)) := by
        intro n hn
        obtain ⟨hn_lin, hn_φ⟩ := hN₀ n hn
        rw [hx_succ n, hy_succ n] at hn_lin
        set wn : W := yseq n - xseq n
        set wn1 : W := yseq (n + 1) - xseq (n + 1)
        set Tn : W →L[ℝ] W := NormedSpace.exp (fderiv ℝ f (eseq n))
        have hwnC : wn ∈ (C : Set W) := hstrong.1 (Nat.cast_nonneg n) hxD₀ hyD₀ hxy
        have hφ_wn_lo : α₀ * ‖wn‖ ≤ (φ_map (eseq n)) wn := hφ_lo (eseq n) (heseq_L n) wn hwnC
        have hφ_wn_nonneg : 0 ≤ (φ_map (eseq n)) wn :=
          le_trans (by positivity) hφ_wn_lo
        have ht1 : (φ_map (eseq n)) wn + 2 * (η₀ * (φ_map (eseq n)) wn) ≤
            (φ_map (eseq n)) (Tn wn) := by
          calc (φ_map (eseq n)) wn + 2 * (η₀ * (φ_map (eseq n)) wn)
              = (1 + 2 * η₀) * (φ_map (eseq n)) wn := by ring
            _ ≤ (φ_map (eseq n)) (Tn wn) := by
                rw [hφ_eig (eseq n) (heseq_L n) wn]
                exact mul_le_mul_of_nonneg_right (hr_ge (eseq n) (heseq_L n)) hφ_wn_nonneg
        have ht2 : |(φ_map (eseq n)) (wn1 - Tn wn)| ≤
            (1 / 2) * (η₀ * (φ_map (eseq n)) wn) := by
          calc |(φ_map (eseq n)) (wn1 - Tn wn)|
              ≤ ‖φ_map (eseq n)‖ * ‖wn1 - Tn wn‖ :=
                Real.norm_eq_abs _ ▸ (φ_map (eseq n)).le_opNorm (wn1 - Tn wn)
            _ ≤ β₀ * (ε_rem * ‖wn‖) :=
                mul_le_mul (hφ_hi (eseq n) (heseq_L n)) hn_lin (norm_nonneg _) hβ₀_pos.le
            _ = (β₀ * ε_rem) * ‖wn‖ := by ring
            _ = (1 / 2) * (η₀ * (α₀ * ‖wn‖)) := by rw [hε_rem_eq]; ring
            _ ≤ (1 / 2) * (η₀ * (φ_map (eseq n)) wn) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hφ_wn_lo hη₀_pos.le) (by positivity)
        have hwn1_le : ‖wn1‖ ≤ ‖wn‖ * Real.exp K_lip := by
          dsimp [wn1, wn]
          rw [← hx_succ n, ← hy_succ n]
          exact hgron (xseq n) (yseq n) (hxseq_D₀ n) (hyseq_D₀ n) 1 ⟨zero_le_one, le_rfl⟩
        have ht3 : |((φ_map (eseq (n + 1)) - φ_map (eseq n))) wn1| ≤
            (1 / 2) * (η₀ * (φ_map (eseq n)) wn) := by
          change ‖φ_map (eseq (n + 1)) - φ_map (eseq n)‖ < ε_φ at hn_φ
          calc |((φ_map (eseq (n + 1)) - φ_map (eseq n))) wn1|
              ≤ ‖φ_map (eseq (n + 1)) - φ_map (eseq n)‖ * ‖wn1‖ :=
                Real.norm_eq_abs _ ▸
                  (φ_map (eseq (n + 1)) - φ_map (eseq n)).le_opNorm wn1
            _ ≤ ε_φ * (‖wn‖ * Real.exp K_lip) :=
                mul_le_mul hn_φ.le hwn1_le (norm_nonneg _) hε_φ_pos.le
            _ = (ε_φ * Real.exp K_lip) * ‖wn‖ := by ring
            _ = (1 / 2) * (η₀ * (α₀ * ‖wn‖)) := by rw [hε_φ_eq]; ring
            _ ≤ (1 / 2) * (η₀ * (φ_map (eseq n)) wn) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hφ_wn_lo hη₀_pos.le) (by positivity)
        have hdecomp : (φ_map (eseq (n + 1))) wn1 =
            (φ_map (eseq n)) (Tn wn) + (φ_map (eseq n)) (wn1 - Tn wn) +
              (φ_map (eseq (n + 1)) - φ_map (eseq n)) wn1 := by
          simp [map_sub]
        have h2_lo := (abs_le.mp ht2).1
        have h3_lo := (abs_le.mp ht3).1
        have hprod_nn : 0 ≤ η₀ * (φ_map (eseq n)) wn := mul_nonneg hη₀_pos.le hφ_wn_nonneg
        linarith only [hdecomp, ht1, h2_lo, h3_lo, hprod_nn]
      have hiter : ∀ m : ℕ, (φ_map (eseq N₀)) (yseq N₀ - xseq N₀) ≤
          (φ_map (eseq (m + N₀))) (yseq (m + N₀) - xseq (m + N₀)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep_m := hstep_grow (m + N₀) (Nat.le_add_left N₀ m)
          simpa [Nat.succ_add] using ih.trans hstep_m
      have hpos_N₀ : 0 < (φ_map (eseq N₀)) (yseq N₀ - xseq N₀) := by
        have hwn0_pos : 0 < ‖yseq N₀ - xseq N₀‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hxy_ne N₀).symm)
        have hlo := hφ_lo (eseq N₀) (heseq_L N₀) (yseq N₀ - xseq N₀)
          (hstrong.1 (Nat.cast_nonneg N₀) hxD₀ hyD₀ hxy)
        exact lt_of_lt_of_le (mul_pos hα₀_pos hwn0_pos) hlo
      have hupper_tend : Tendsto (fun m : ℕ ↦ β₀ * ‖yseq (m + N₀) - xseq (m + N₀)‖)
          atTop (nhds 0) := by
        simpa using (hyx_tend.comp (tendsto_add_atTop_nat N₀)).const_mul β₀
      have hle_zero : (φ_map (eseq N₀)) (yseq N₀ - xseq N₀) ≤ 0 :=
        ge_of_tendsto hupper_tend <| Eventually.of_forall fun m ↦
          (hiter m).trans <| ((le_abs_self _).trans
            (Real.norm_eq_abs _ ▸ (φ_map (eseq (m + N₀))).le_opNorm _)).trans <|
              mul_le_mul_of_nonneg_right (hφ_hi _ (heseq_L _)) (norm_nonneg _)
      linarith only [hpos_N₀, hle_zero]

end ImprovedLimitSetDichotomy

end Dynamics
