module

public import PaperLib.Analysis.Normed.KreinRutman.Basic
public import PaperLib.Dynamics.Monotone.Linearization

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Dynamics.Monotone.LimitSetDichotomy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Krein–Rutman Hyperplane Exponential Decay and Local Convergence Near Neutral Equilibria

Develops the Krein–Rutman peripheral spectral gap, codimension-one hyperplane contraction, backward
uniqueness, and local invariant-set convergence for strongly cone-monotone $C^1$ ODE semiflows on
compact convex finite-dimensional domains:

- operator-exponential intertwining (`Dynamics.apply_exp_eq_of_comm`), connecting `NormedSpace.exp`
  across continuous linear intertwiners, subspace restrictions, and `tangentLinearization`, plus
  solid-cone and Lipschitz smoothness helpers (`Dynamics.isSolidCone_of_pointedCone`,
  `Dynamics.isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top`,
  `Dynamics.stationary_f_eq_zero`, `Dynamics.exists_lipschitzOnWith_c1_compact_convex`,
  `Dynamics.tendsto_of_omegaLimit_subsingleton`);
- the **Krein–Rutman Peripheral Spectral Gap and Hyperplane Exponential Decay** theorem
  (`Dynamics.exists_exponentialDecay_hyperplane_of_ker_mem_cone`), proving that when `exp L` is
  strongly `C`-positive and `L` annihilates a nonzero vector of `C`, `L` preserves the
  codimension-one dual-eigenvector hyperplane `H = ker φ` and `exp (t • L|_H)` decays exponentially;
- backward injectivity of $C^1$ ODE semiflows on compact convex domains
  (`Dynamics.injOn_semiflow_of_c1`);
- **Local Convergence on Compact Invariant Subsets Near Neutral Interior Equilibria**
  (`Dynamics.convergentSetOn_of_invariant_subset_near_equilibrium`), proved directly by Duhamel's
  backward-orbit contraction on `H = ker φ` combined with Smith's Non-Ordering Principle.

## Main declarations

- `Dynamics.apply_exp_eq_of_comm`: intertwining of `NormedSpace.exp` by continuous linear maps.
- `Dynamics.exists_exponentialDecay_hyperplane_of_ker_mem_cone`: peripheral spectral gap and
  exponential decay on the Krein–Rutman dual hyperplane `ker φ`.
- `Dynamics.injOn_semiflow_of_c1`: backward uniqueness (injectivity) of $C^1$ ODE semiflows.
- `Dynamics.convergentSetOn_of_invariant_subset_near_equilibrium`: local convergence of trajectories
  inside small compact forward-invariant neighborhoods of neutral interior equilibria.
-/

public section

open Filter Set Topology Metric
open scoped Pointwise ENNReal NNReal
open Dynamics.Semigroup

namespace Dynamics

/-! ### 1. Operator Exponential Intertwining and Solid-Cone Helpers -/

section ExpIntertwining

/-- Every continuous real Banach algebra has a continuous operator exponential `NormedSpace.exp`. -/
theorem continuous_exp_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    Continuous (NormedSpace.exp : 𝔸 → 𝔸) :=
  continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt

/-- Commuting elements in a real Banach algebra satisfy `exp (x + y) = exp x * exp y`. -/
theorem exp_add_of_commute_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {x y : 𝔸} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)

/-- If a continuous linear map `j : E₁ →L[ℝ] E₂` between real Banach spaces intertwines bounded
operators `A₁ : E₁ →L[ℝ] E₁` and `A₂ : E₂ →L[ℝ] E₂` (`∀ x, j (A₁ x) = A₂ (j x)`), then `j`
intertwines their operator exponentials
(`∀ x, j (NormedSpace.exp A₁ x) = NormedSpace.exp A₂ (j x)`). -/
theorem apply_exp_eq_of_comm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (j : E₁ →L[ℝ] E₂) (A₁ : E₁ →L[ℝ] E₁) (A₂ : E₂ →L[ℝ] E₂)
    (hcomm : ∀ x : E₁, j (A₁ x) = A₂ (j x)) (x : E₁) :
    j (NormedSpace.exp A₁ x) = NormedSpace.exp A₂ (j x) := by
  have hpow : ∀ n : ℕ, j ((A₁ ^ n) x) = (A₂ ^ n) (j x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      simp [hcomm, ih]
  let ev₁ : (E₁ →L[ℝ] E₁) →L[ℝ] E₂ := j.comp (ContinuousLinearMap.apply ℝ E₁ x)
  let ev₂ : (E₂ →L[ℝ] E₂) →L[ℝ] E₂ := ContinuousLinearMap.apply ℝ E₂ (j x)
  let term : ℕ → E₂ := fun n ↦ ((n.factorial : ℝ)⁻¹) • (A₂ ^ n) (j x)
  have hs₁ : HasSum term (j (NormedSpace.exp A₁ x)) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := E₁ →L[ℝ] E₁) A₁).map
      ev₁ ev₁.continuous).congr_fun fun n ↦ ?_
    simp [ev₁, term, hpow n]
  have hs₂ : HasSum term (NormedSpace.exp A₂ (j x)) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := E₂ →L[ℝ] E₂) A₂).map
      ev₂ ev₂.continuous).congr_fun fun n ↦ ?_
    simp [ev₂, term]
  exact hs₁.unique hs₂

private lemma exp_apply_eq_self_of_apply_eq_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : W →L[ℝ] W) {v : W} (hv : L v = 0) :
    NormedSpace.exp L v = v := by
  let zOp : ℝ →L[ℝ] ℝ := 0
  let j : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hcomm : ∀ r : ℝ, j (zOp r) = L (j r) := fun r ↦ by
    simp [j, zOp, hv]
  have h : v = NormedSpace.exp L v := by
    simpa [j, zOp, NormedSpace.exp_zero] using apply_exp_eq_of_comm j zOp L hcomm 1
  exact h.symm

private lemma exp_natCast_smul_eq_pow {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : W →L[ℝ] W) (n : ℕ) :
    NormedSpace.exp ((n : ℝ) • L) = (NormedSpace.exp L) ^ n := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    have hcomm : Commute ((n : ℝ) • L) L :=
      (Commute.refl L).smul_left (n : ℝ)
    rw [Nat.cast_succ, add_smul, one_smul, exp_add_of_commute_real hcomm, ih, pow_succ]

/-- A closed proper pointed cone `C : PointedCone ℝ W` (`C ⊓ -C = ⊥`) with nonempty interior
satisfies `IsSolidCone (C : Set W)`. -/
theorem isSolidCone_of_pointedCone {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty) :
    IsSolidCone (C : Set W) := by
  refine ⟨⟨hC_closed, ?_, C.zero_mem, fun c hc x hx ↦ C.smul_mem hc hx, ?_⟩, hC_int⟩
  · intro x hx y hy a b ha hb _
    exact C.add_mem (C.smul_mem ha hx) (C.smul_mem hb hy)
  · intro x hx hnx
    exact (eq_of_sub_mem_of_inf_neg_eq_bot hC_proper (by simpa using hx) (by simpa using hnx)).symm

/-- For `V = ⊤` in a complete space, `HasStronglyPositiveLinearizationAt C ⊤ f x` implies
`IsStronglyPositiveOp` of `NormedSpace.exp (t • fderiv ℝ f x)` on `(C : Set W)` for every `t > 0`.
-/
theorem isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {C : PointedCone ℝ W} {f : W → W} {x : W}
    (hpos : HasStronglyPositiveLinearizationAt C ⊤ f x) {t : ℝ} (ht : 0 < t) :
    IsStronglyPositiveOp (C : Set W) (NormedSpace.exp (t • fderiv ℝ f x)) := by
  have : CompleteSpace ↥(⊤ : Submodule ℝ W) :=
    (isClosed_univ : IsClosed ((⊤ : Submodule ℝ W) : Set W)).completeSpace_coe
  rcases hasStronglyPositiveLinearizationAt_iff.mp hpos with ⟨-, hFV, hsp⟩
  intro w hwC hw_ne
  let wTop : ↥(⊤ : Submodule ℝ W) := ⟨w, trivial⟩
  have hwTop_ne : wTop ≠ 0 := fun h0 ↦ hw_ne (congrArg Subtype.val h0)
  have hrel := hsp ht wTop hwC hwTop_ne
  rw [relConeInterior_top] at hrel
  have hcomm : ∀ v : ↥(⊤ : Submodule ℝ W),
      ((t • tangentLinearization ⊤ f x hFV) v : W) = (t • fderiv ℝ f x) (v : W) := fun v ↦ by
    simp
  have hexp := apply_exp_eq_of_comm (⊤ : Submodule ℝ W).subtypeL
    (t • tangentLinearization ⊤ f x hFV) (t • fderiv ℝ f x) hcomm wTop
  simpa [wTop] using hexp ▸ hrel

end ExpIntertwining

/-! ### 2. Peripheral Spectral Gap and Hyperplane Exponential Decay -/

section HyperplaneDecay

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma isStronglyPositiveOp_sub_small_smul_one [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty) {T : W →L[ℝ] W}
    (hsp : IsStronglyPositiveOp (C : Set W) T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      IsStronglyPositiveOp (C : Set W) (T - ε • (1 : W →L[ℝ] W)) := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  let S₁ : Set W := (C : Set W) ∩ Metric.sphere (0 : W) 1
  have hS₁_comp : IsCompact S₁ := (isCompact_sphere (0 : W) 1).inter_left hC_closed
  obtain ⟨u₀, hu₀_int⟩ := hC_int
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hC_solid.1.zero_notMem_interior (h0 ▸ hu₀_int)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨‖u₀‖⁻¹ • u₀, C.smul_mem (inv_nonneg.mpr hu₀_pos.le) (interior_subset hu₀_int), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₀_pos),
      inv_mul_cancel₀ hu₀_pos.ne']
  have hloc : ∀ x : ↥S₁, ∃ r : ℝ, 0 < r ∧ Metric.ball (T x.1) r ⊆ (C : Set W) := fun x ↦ by
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ by
      have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2.2
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (T x.1) (hsp x.1 x.2.1 hx_ne)
    exact ⟨r, hr, hball.trans interior_subset⟩
  choose rad hrad_pos hrad_sub using hloc
  let δ : ↥S₁ → ℝ := fun x ↦ rad x / (2 * (‖T‖ + 1))
  have hδ_pos : ∀ x : ↥S₁, 0 < δ x := fun x ↦ div_pos (hrad_pos x) (by positivity)
  obtain ⟨s, hs_cov⟩ := hS₁_comp.elim_finite_subcover (fun x : ↥S₁ ↦ Metric.ball x.1 (δ x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  obtain ⟨w_wit, hw_wit⟩ := hS₁_ne
  have hs_ne : s.Nonempty := by
    rcases mem_iUnion₂.mp (hs_cov hw_wit) with ⟨x, hxs, -⟩
    exact ⟨x, hxs⟩
  let ε : ℝ := min (1 / 2) (s.inf' hs_ne fun x ↦ rad x / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num)
    ((Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ by linarith [hrad_pos x])
  refine ⟨ε, hε_pos, min_le_left _ _, fun w hwC hw_ne ↦ ?_⟩
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let w₁ : W := ‖w‖⁻¹ • w
  have hw₁_S₁ : w₁ ∈ S₁ := by
    refine ⟨C.smul_mem (inv_nonneg.mpr hwn_pos.le) hwC, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn_pos),
      inv_mul_cancel₀ hwn_pos.ne']
  rcases mem_iUnion₂.mp (hs_cov hw₁_S₁) with ⟨x, hxs, hw₁_ball⟩
  have hε_le : ε ≤ rad x / 4 := (min_le_right _ _).trans (Finset.inf'_le _ hxs)
  have hTw₁_dist : ‖T w₁ - T x.1‖ < rad x / 2 := by
    rw [← map_sub]
    have h1 : ‖T (w₁ - x.1)‖ ≤ ‖T‖ * ‖w₁ - x.1‖ := T.le_opNorm _
    have h2 : ‖w₁ - x.1‖ < δ x := by simpa [Metric.mem_ball, dist_eq_norm] using hw₁_ball
    have h3 : ‖T‖ * ‖w₁ - x.1‖ < (‖T‖ + 1) * δ x := by
      nlinarith [norm_nonneg T, norm_nonneg (w₁ - x.1)]
    have h4 : (‖T‖ + 1) * δ x = rad x / 2 := by
      dsimp [δ]
      have hden : ‖T‖ + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hw₁_int : (T - ε • (1 : W →L[ℝ] W)) w₁ ∈ interior (C : Set W) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε, hε_pos, fun z hz ↦ hrad_sub x ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hnorm_w₁ : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp hw₁_S₁.2
    have hεw₁ : ‖ε • w₁‖ = ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hnorm_w₁, mul_one]
    have htri : ‖z - T x.1‖ ≤ ‖z - (T w₁ - ε • w₁)‖ + ‖ε • w₁‖ + ‖T w₁ - T x.1‖ := by
      have hrew : z - T x.1 = (z - (T w₁ - ε • w₁)) + (-(ε • w₁)) + (T w₁ - T x.1) := by abel
      rw [hrew]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)
    change ‖z - ((T - ε • (1 : W →L[ℝ] W)) w₁)‖ < ε at hz
    simp only [sub_apply, smul_apply, one_apply_eq_self] at hz
    linarith
  have hw_eq : (T - ε • (1 : W →L[ℝ] W)) w = ‖w‖ • ((T - ε • (1 : W →L[ℝ] W)) w₁) := by
    dsimp [w₁]
    rw [← map_smul, smul_inv_smul₀ hwn_pos.ne']
  rw [hw_eq]
  exact hC_solid.smul_mem_interior hwn_pos hw₁_int

/-- **Krein–Rutman Peripheral Spectral Gap and Hyperplane Exponential Decay**: if `L : W →L[ℝ] W`
on a nontrivial finite-dimensional real normed space has `exp L` strongly positive on a solid
pointed cone `C` and annihilates a nonzero vector `v₀ ∈ C`, then there exist `u ∈ interior C` and
`φ ∈ dualCone C` with `φ u = 1`, `L u = 0`, `∀ w, φ (L w) = 0`, `L` preserving `H = ker φ`, and
constants `M > 0`, `α₀ > 0` such that `‖exp (t • L|_H)‖ ≤ M * Real.exp (- α₀ * t)` for all `t ≥ 0`.
-/
theorem exists_exponentialDecay_hyperplane_of_ker_mem_cone [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty) {L : W →L[ℝ] W}
    (hsp : IsStronglyPositiveOp (C : Set W) (NormedSpace.exp L))
    {v₀ : W} (hv₀C : v₀ ∈ (C : Set W)) (hv₀_ne : v₀ ≠ 0) (hLv₀ : L v₀ = 0) :
    ∃ (u : W) (φ : StrongDual ℝ W),
      u ∈ interior (C : Set W) ∧ φ ∈ dualCone (C : Set W) ∧ φ u = 1 ∧ L u = 0 ∧
      (∀ w : W, φ (L w) = 0) ∧
      ∃ (hLH : ∀ w ∈ LinearMap.ker φ.toLinearMap, L w ∈ LinearMap.ker φ.toLinearMap)
        (M α₀ : ℝ), 0 < M ∧ 0 < α₀ ∧
        ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • L.restrict hLH)‖ ≤ M * Real.exp (-α₀ * t) := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  set T : W →L[ℝ] W := NormedSpace.exp L
  have hT_cpt : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  obtain ⟨hr_pos, ⟨u, hu_int, hTu, hspan, huniq⟩, ⟨φ₀, hφ₀_cone, hφ₀_pos, hTφ₀⟩,
    hfin_eig, -, -⟩ := ContinuousLinearMap.kreinRutman_stronglyPositive hC_solid hT_cpt hsp
  have hTv₀ : T v₀ = (1 : ℝ) • v₀ := by
    simpa [T] using exp_apply_eq_self_of_apply_eq_zero L hLv₀
  obtain ⟨hr1, c₀, hc₀_pos, hv₀_eq⟩ := huniq 1 v₀ hv₀C hv₀_ne hTv₀
  have hr_eq : gelfandRadius T = 1 := hr1.symm
  have hLu : L u = 0 := by
    have h1 : c₀ • L u = 0 := by rw [← map_smul, ← hv₀_eq, hLv₀]
    exact (smul_eq_zero.mp h1).resolve_left hc₀_pos.ne'
  have huC : u ∈ (C : Set W) := interior_subset hu_int
  have hu_ne : u ≠ 0 := fun h0 ↦ hC_solid.1.zero_notMem_interior (h0 ▸ hu_int)
  have hφ₀u_pos : 0 < φ₀ u := hφ₀_pos u huC hu_ne
  obtain ⟨φ, hφ_cone, hφu, hTφ⟩ :
      ∃ φ : StrongDual ℝ W,
        φ ∈ dualCone (C : Set W) ∧ φ u = 1 ∧ ∀ w : W, φ (T w) = φ w := by
    refine ⟨(φ₀ u)⁻¹ • φ₀, smul_mem_dualCone (inv_nonneg.mpr hφ₀u_pos.le) hφ₀_cone,
      by simp [inv_mul_cancel₀ hφ₀u_pos.ne'], fun w ↦ ?_⟩
    have h0 : φ₀ (T w) = gelfandRadius T * φ₀ w := by
      simpa [ContinuousLinearMap.precomp_apply] using congrArg (fun f : StrongDual ℝ W ↦ f w) hTφ₀
    rw [hr_eq, one_mul] at h0
    change (φ₀ u)⁻¹ * φ₀ (T w) = (φ₀ u)⁻¹ * φ₀ w
    rw [h0]
  set H : Submodule ℝ W := LinearMap.ker φ.toLinearMap
  let A : W →ₗ[ℝ] W := (T - (1 : W →L[ℝ] W)).toLinearMap
  have hA_sub_H : LinearMap.range A ≤ H := by
    rintro _ ⟨w, rfl⟩
    simp [H, A, hTφ w]
  have hkerA_eq : LinearMap.ker A = Module.End.eigenspace T.toLinearMap 1 := by
    ext w
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
    simp [A, sub_eq_zero]
  have hfin_kerA : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    rw [hkerA_eq, ← hr_eq]
    exact hfin_eig
  have hrange_φ : LinearMap.range φ.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    exact ⟨r • u, by simp [hφu]⟩
  have hfin_H : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ H := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
    rw [hfin_kerA] at h1
    rw [hrange_φ, finrank_top, Module.finrank_self] at h2
    change Module.finrank ℝ (LinearMap.range A) + 1 = Module.finrank ℝ W at h1
    change 1 + Module.finrank ℝ H = Module.finrank ℝ W at h2
    omega
  have hA_eq_H : LinearMap.range A = H := Submodule.eq_of_le_of_finrank_eq hA_sub_H hfin_H
  have hLT_comm : ∀ x : W, L (T x) = T (L x) :=
    apply_exp_eq_of_comm L L L (fun _ ↦ rfl)
  have hLH : ∀ w ∈ H, L w ∈ H := by
    rw [← hA_eq_H]
    rintro _ ⟨x, rfl⟩
    refine ⟨L x, ?_⟩
    change (T - 1) (L x) = L ((T - 1) x)
    simp [hLT_comm x]
  have hφL : ∀ w : W, φ (L w) = 0 := fun w ↦ by
    have hwH : w - φ w • u ∈ H := by simp [H, hφu]
    have hLwH : L (w - φ w • u) ∈ H := hLH _ hwH
    have h0 : φ (L (w - φ w • u)) = 0 := hLwH
    simpa [map_sub, map_smul, hLu] using h0
  let L_H : ↥H →L[ℝ] ↥H := L.restrict hLH
  let T_H : ↥H →L[ℝ] ↥H := NormedSpace.exp L_H
  have hTH_apply : ∀ w : ↥H, (T_H w : W) = T (w : W) :=
    apply_exp_eq_of_comm H.subtypeL L_H L (fun _ ↦ rfl)
  have hgr_lt : gelfandRadius T_H < 1 := by
    by_cases hH_nt : Nontrivial ↥H
    · by_contra! hge1
      have hEndC_nt : Nontrivial
          (TauCeti.Complexification ↥H →L[ℂ] TauCeti.Complexification ↥H) := by
        obtain ⟨x, hx⟩ := exists_ne (0 : ↥H)
        refine ⟨1, 0, fun h10 ↦ hx ?_⟩
        have h0 := congrArg (fun M : TauCeti.Complexification ↥H →L[ℂ] _ ↦
          (M (TauCeti.Complexification.ofReal x)).re) h10
        simpa using h0
      obtain ⟨μ, hμ_spec, hμ_nn⟩ := spectrum.exists_nnNorm_eq_spectralRadius T_H.complexify
      rw [ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius] at hμ_nn
      have hgr_pos : 0 < gelfandRadius T_H := zero_lt_one.trans_le hge1
      have hμ_norm : ‖μ‖ = gelfandRadius T_H := by
        have h := congrArg ENNReal.toReal hμ_nn
        simpa [ENNReal.toReal_ofReal hgr_pos.le] using h
      have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (hμ_norm.symm ▸ hgr_pos)
      have heigH := ContinuousLinearMap.hasEigenvalue_complexify_of_mem_spectrum_ne_zero
        (isCompactOperator_of_locallyCompactSpace_dom T_H) hμ_ne hμ_spec
      obtain ⟨z, hz_eig⟩ := heigH.exists_hasEigenvector
      have hz_eq : T_H.complexify z = μ • z := hz_eig.apply_eq_smul
      have hz_ne : z ≠ 0 := hz_eig.2
      let zW : TauCeti.Complexification W := ⟨(z.re : W), (z.im : W)⟩
      have hzW_ne : zW ≠ 0 := fun h0 ↦ hz_ne <| TauCeti.Complexification.ext
        (Subtype.ext (congrArg TauCeti.Complexification.re h0))
        (Subtype.ext (congrArg TauCeti.Complexification.im h0))
      have hTzW : T.complexify zW = μ • zW := by
        have hre := congrArg TauCeti.Complexification.re hz_eq
        have him := congrArg TauCeti.Complexification.im hz_eq
        simp only [ContinuousLinearMap.complexify_apply_re,
          TauCeti.Complexification.smul_re] at hre
        simp only [ContinuousLinearMap.complexify_apply_im,
          TauCeti.Complexification.smul_im] at him
        ext
        · simp only [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re,
            zW, ← hTH_apply]
          exact congrArg Subtype.val hre
        · simp only [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im,
            zW, ← hTH_apply]
          exact congrArg Subtype.val him
      have hμ_le1 : ‖μ‖ ≤ 1 := by
        have h := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hzW_ne hTzW
        rwa [hr_eq] at h
      have hμ_eq1 : ‖μ‖ = 1 := le_antisymm hμ_le1 (hge1.trans_eq hμ_norm.symm)
      obtain ⟨ε, hε_pos, hε_half, hT'_sp⟩ :=
        isStronglyPositiveOp_sub_small_smul_one hC_closed hC_proper hC_int hsp
      set T' : W →L[ℝ] W := T - ε • (1 : W →L[ℝ] W)
      obtain ⟨-, ⟨_, _, _, _, huniq'⟩, -, -, -, -⟩ :=
        ContinuousLinearMap.kreinRutman_stronglyPositive hC_solid
          (isCompactOperator_of_locallyCompactSpace_dom T') hT'_sp
      have hT'u : T' u = (1 - ε) • u := by
        change T u - ε • u = (1 - ε) • u
        rw [hTu, hr_eq, one_smul, sub_smul, one_smul]
      have hgr_T' : gelfandRadius T' = 1 - ε := (huniq' (1 - ε) u huC hu_ne hT'u).1.symm
      have hT'zW : T'.complexify zW = (μ - (ε : ℂ)) • zW := by
        change (T - ε • ContinuousLinearMap.id ℝ W).complexify zW = (μ - (ε : ℂ)) • zW
        rw [ContinuousLinearMap.complexify_sub, ContinuousLinearMap.complexify_smul,
          ContinuousLinearMap.complexify_id, sub_apply, hTzW, sub_smul]
        simp
      have hμ_sub_le : ‖μ - (ε : ℂ)‖ ≤ 1 - ε := by
        have h := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hzW_ne hT'zW
        rwa [hgr_T'] at h
      have hsq1 : μ.re * μ.re + μ.im * μ.im = 1 := by
        have h := Complex.normSq_eq_norm_sq μ
        rw [hμ_eq1, one_pow] at h
        simpa [Complex.normSq_apply] using h
      have hsq2 : (μ.re - ε) * (μ.re - ε) + μ.im * μ.im ≤ (1 - ε) * (1 - ε) := by
        have h1 : ‖μ - (ε : ℂ)‖ ^ 2 ≤ (1 - ε) ^ 2 :=
          sq_le_sq' (by have := norm_nonneg (μ - (ε : ℂ)); linarith only [this, hε_half]) hμ_sub_le
        rw [← Complex.normSq_eq_norm_sq] at h1
        simpa [Complex.normSq_apply, sq] using h1
      have hμ1 : μ = 1 := by
        have hre_ge1 : 1 ≤ μ.re := by nlinarith only [hsq1, hsq2, hε_pos]
        have him0 : μ.im = 0 := by nlinarith only [hsq1, hre_ge1, mul_self_nonneg μ.im]
        have hre1 : μ.re = 1 := by nlinarith only [hsq1, hre_ge1, him0]
        exact Complex.ext (by simp [hre1]) (by simp [him0])
      rw [hμ1, one_smul] at hTzW
      have hreT : T (z.re : W) = (1 : ℝ) • (z.re : W) := by
        simpa [zW] using congrArg TauCeti.Complexification.re hTzW
      have himT : T (z.im : W) = (1 : ℝ) • (z.im : W) := by
        simpa [zW] using congrArg TauCeti.Complexification.im hTzW
      obtain ⟨c₁, hc₁⟩ := hspan (z.re : W) (hr_eq.symm ▸ hreT)
      obtain ⟨c₂, hc₂⟩ := hspan (z.im : W) (hr_eq.symm ▸ himT)
      have hc₁0 : c₁ = 0 := by
        have h0 : φ (z.re : W) = 0 := z.re.2
        rw [hc₁, map_smul, smul_eq_mul, hφu, mul_one] at h0
        exact h0
      have hc₂0 : c₂ = 0 := by
        have h0 : φ (z.im : W) = 0 := z.im.2
        rw [hc₂, map_smul, smul_eq_mul, hφu, mul_one] at h0
        exact h0
      apply hz_ne
      apply TauCeti.Complexification.ext
      · exact Subtype.ext (by simp [hc₁, hc₁0])
      · exact Subtype.ext (by simp [hc₂, hc₂0])
    · rw [not_nontrivial_iff_subsingleton] at hH_nt
      have hTH0 : T_H = 0 := Subsingleton.elim T_H 0
      rw [hTH0, gelfandRadius_zero]
      exact zero_lt_one
  obtain ⟨r₀, hr₀_pos, hr₀_lt1, hgr_lt_r₀⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ gelfandRadius T_H < r₀ :=
    ⟨(gelfandRadius T_H + 1) / 2,
      by have hnn := gelfandRadius_nonneg T_H; linarith only [hnn],
      by linarith only [hgr_lt], by linarith only [hgr_lt]⟩
  obtain ⟨C₀, hC₀_pos, hpow_le⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T_H hgr_lt_r₀
  obtain ⟨K_seg, hK_seg_pos, hseg_all⟩ :
      ∃ K_seg : ℝ, 0 < K_seg ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖NormedSpace.exp (s • L_H)‖ ≤ K_seg := by
    have hcont_seg : ContinuousOn (fun s : ℝ ↦ ‖NormedSpace.exp (s • L_H)‖) (Icc 0 1) :=
      (continuous_norm.comp (continuous_exp_real.comp
        (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨s_max, -, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr zero_le_one) hcont_seg
    refine ⟨‖NormedSpace.exp (s_max • L_H)‖ + 1, by positivity, fun s hs ↦ ?_⟩
    have hle : ‖NormedSpace.exp (s • L_H)‖ ≤ ‖NormedSpace.exp (s_max • L_H)‖ := hs_max hs
    linarith only [hle]
  obtain ⟨α₀, hα₀_pos, hα₀_eq⟩ : ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ = -Real.log r₀ :=
    ⟨-Real.log r₀, neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt1), rfl⟩
  obtain ⟨M, hM_pos, hM_eq⟩ : ∃ M : ℝ, 0 < M ∧ M = C₀ * Real.exp α₀ * K_seg :=
    ⟨C₀ * Real.exp α₀ * K_seg, by positivity, rfl⟩
  refine ⟨u, φ, hu_int, hφ_cone, hφu, hLu, hφL, hLH, M, α₀, hM_pos, hα₀_pos, fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  set s : ℝ := t - (n : ℝ) with hs_def
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht)
  have hs1 : s ≤ 1 := by
    have hlt := Nat.lt_floor_add_one t
    linarith only [hs_def, hlt]
  have hsplit : t • L_H = (n : ℝ) • L_H + s • L_H := by
    rw [hs_def, ← add_smul, add_sub_cancel]
  have hcomm : Commute ((n : ℝ) • L_H) (s • L_H) :=
    ((Commute.refl L_H).smul_left (n : ℝ)).smul_right s
  have hexp_split : NormedSpace.exp (t • L_H) = (T_H ^ n) * NormedSpace.exp (s • L_H) := by
    rw [hsplit, exp_add_of_commute_real hcomm, exp_natCast_smul_eq_pow]
  have hseg_le : ‖NormedSpace.exp (s • L_H)‖ ≤ K_seg := hseg_all s ⟨hs0, hs1⟩
  have hr₀_pow : r₀ ^ n ≤ Real.exp α₀ * Real.exp (-α₀ * t) := by
    have h1 : r₀ ^ n = Real.exp (-α₀ * (n : ℝ)) := by
      rw [← Real.rpow_natCast r₀ n, Real.rpow_def_of_pos hr₀_pos, hα₀_eq]
      congr 1
      ring
    rw [h1, ← Real.exp_add, Real.exp_le_exp]
    have htn : t - 1 ≤ (n : ℝ) := by linarith only [hs_def, hs1]
    have hmul : α₀ * (t - 1) ≤ α₀ * (n : ℝ) := mul_le_mul_of_nonneg_left htn hα₀_pos.le
    linarith only [hmul]
  calc ‖NormedSpace.exp (t • L_H)‖
      ≤ ‖T_H ^ n‖ * ‖NormedSpace.exp (s • L_H)‖ := by
        rw [hexp_split]
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C₀ * r₀ ^ n) * K_seg :=
        mul_le_mul (hpow_le n) hseg_le (norm_nonneg _) (by positivity)
    _ ≤ C₀ * (Real.exp α₀ * Real.exp (-α₀ * t)) * K_seg :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₀_pow hC₀_pos.le) hK_seg_pos.le
    _ = M * Real.exp (-α₀ * t) := by
        rw [hM_eq]
        ring

end HyperplaneDecay

/-! ### 3. Backward Uniqueness and Local Convergence Near Neutral Equilibria -/

section LocalInvariantConvergence

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- Every stationary point `e ∈ D₀` of a semiflow `S₀` solving the ODE `u' = f(u)` on `D₀` is an
equilibrium of `f` (`f e = 0`). -/
theorem stationary_f_eq_zero {D₀ : Set W} {f : W → W} {S₀ : ℝ → W → W}
    (hsem : IsSemiflowOn S₀ D₀)
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    {e : W} (heD₀ : e ∈ D₀) (he_stat : IsStationaryPoint S₀ e) :
    f e = 0 := by
  have h1 : HasDerivWithinAt (fun s ↦ S₀ s e) (f e) (Ici 0) 0 := by
    simpa [hsem.1 e heD₀] using hode e heD₀ 0 le_rfl
  have h2 : HasDerivWithinAt (fun _ : ℝ ↦ e) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) e).hasDerivWithinAt
  have h1' : HasDerivWithinAt (fun _ : ℝ ↦ e) (f e) (Ici 0) 0 :=
    h1.congr (fun s hs ↦ (he_stat hs).symm) (hsem.1 e heD₀).symm
  exact UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) h1' h2

omit [FiniteDimensional ℝ W] in
/-- A $C^1$ vector field `f` on an open neighborhood `Ω₀` of a compact convex set `D₀` is globally
Lipschitz on `D₀`. -/
theorem exists_lipschitzOnWith_c1_compact_convex {D₀ Ω₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀) :
    ∃ K : ℝ≥0, LipschitzOnWith K f D₀ := by
  rcases D₀.eq_empty_or_nonempty with rfl | hD₀_ne
  · exact ⟨0, fun x hx ↦ False.elim hx⟩
  · have hsplit :=
      (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ₀_open).mp (by simpa using hf_c1)
    have hdiff : DifferentiableOn ℝ f Ω₀ := hsplit.1
    have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖₊) D₀ :=
      continuous_nnNorm.comp_continuousOn ((contDiffOn_zero.mp hsplit.2.2).mono hD₀Ω₀)
    obtain ⟨z₀, -, hz₀_max⟩ := hD₀_comp.exists_isMaxOn hD₀_ne hcont
    exact ⟨‖fderiv ℝ f z₀‖₊, hD₀_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ hdiff.differentiableAt (hΩ₀_open.mem_nhds (hD₀Ω₀ hx)))
      (fun x hx ↦ hz₀_max hx)⟩

omit [FiniteDimensional ℝ W] in
/-- **Backward uniqueness (injectivity) of $C^1$ ODE semiflows**: on a compact convex domain
`D₀ ⊆ Ω₀` for a $C^1$ vector field `f`, every time-`t` map `S₀ t` (`t ≥ 0`) is injective on `D₀`.
-/
theorem injOn_semiflow_of_c1 {D₀ Ω₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    InjOn (S₀ t) D₀ := by
  intro x hxD₀ y hyD₀ hxy_eq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [← hsem.1 x hxD₀, ← hsem.1 y hyD₀, hxy_eq]
  · obtain ⟨K, hLip⟩ :=
      exists_lipschitzOnWith_c1_compact_convex hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1
    have hcont_x : ContinuousOn (fun s ↦ S₀ s x) (Icc 0 t) :=
      hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs.1, hxD₀⟩
    have hcont_y : ContinuousOn (fun s ↦ S₀ s y) (Icc 0 t) :=
      hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs.1, hyD₀⟩
    have hder_x : ∀ s ∈ Ioc 0 t, HasDerivWithinAt (fun τ ↦ S₀ τ x) (f (S₀ s x)) (Iic s) s :=
      fun s hs ↦ ((hode x hxD₀ s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
    have hder_y : ∀ s ∈ Ioc 0 t, HasDerivWithinAt (fun τ ↦ S₀ τ y) (f (S₀ s y)) (Iic s) s :=
      fun s hs ↦ ((hode y hyD₀ s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
    have heqOn := ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ D₀) (v := fun _ ↦ f)
      (fun _ _ ↦ hLip) hcont_x hder_x (fun s hs ↦ hinv hs.1.le hxD₀)
      hcont_y hder_y (fun s hs ↦ hinv hs.1.le hyD₀) hxy_eq
    have h0 := heqOn ⟨le_rfl, ht_pos.le⟩
    simpa [hsem.1 x hxD₀, hsem.1 y hyD₀] using h0

/-- On a compact forward-invariant subset `I` of a metric space, if `omegaLimit atTop S {z₀}` is
contained in `{e₀}`, then `S t z₀ → e₀` as `t → +∞`. -/
theorem tendsto_of_omegaLimit_subsingleton {X : Type*} [MetricSpace X]
    {S : ℝ → X → X} {I : Set X} (hI_comp : IsCompact I) (hI_inv : IsForwardInvariant S I)
    {z₀ e₀ : X} (hz₀I : z₀ ∈ I) (he₀ : ∀ p ∈ omegaLimit atTop S {z₀}, p = e₀) :
    Tendsto (fun t ↦ S t z₀) atTop (nhds e₀) := by
  have hevI : ∀ᶠ t in atTop, S t z₀ ∈ I := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    hI_inv ht hz₀I
  refine hI_comp.tendsto_nhds_of_unique_mapClusterPt hevI fun q _ hq ↦ he₀ q ?_
  rw [omegaLimit_atTop_eq_biInter_tailOrbit]
  refine mem_iInter₂.mpr fun T _ ↦ mem_closure_iff.mpr fun U hU hqU ↦ ?_
  have hne : ((nhds q) ⊓ map (fun t ↦ S t z₀) atTop).NeBot := hq
  have hmem : U ∩ (fun t ↦ S t z₀) '' Ici (max T 0) ∈ (nhds q) ⊓ map (fun t ↦ S t z₀) atTop :=
    Filter.inter_mem_inf (hU.mem_nhds hqU) (Filter.image_mem_map (eventually_ge_atTop (max T 0)))
  rcases Filter.nonempty_of_mem hmem with ⟨_, hwU, t, htT, rfl⟩
  exact ⟨S t z₀, hwU, mem_tailOrbit_iff.mpr ⟨t, (le_max_left T 0).trans htT, z₀, rfl, rfl⟩⟩

omit [FiniteDimensional ℝ W] in
private lemma exists_twoSided_orbit_omegaLimit {D₀ Ω₀ : Set W}
    (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    {z₀ p : W} (hz₀D₀ : z₀ ∈ D₀) (hp_om : p ∈ omegaLimit atTop S₀ {z₀}) :
    ∃ γ : ℝ → W, γ 0 = p ∧ (∀ s : ℝ, γ s ∈ omegaLimit atTop S₀ {z₀}) ∧
      (∀ (s t : ℝ), 0 ≤ t → S₀ t (γ s) = γ (s + t)) ∧
      (∀ s : ℝ, HasDerivAt γ (f (γ s)) s) := by
  have hinj : ∀ t : ℝ, 0 ≤ t → InjOn (S₀ t) D₀ := fun t ht ↦
    injOn_semiflow_of_c1 hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode ht
  have hex : ∀ n : ℕ, ∃ q ∈ omegaLimit atTop S₀ {z₀}, q ∈ D₀ ∧ S₀ (n : ℝ) q = p := fun n ↦
    exists_preimage_omegaLimit_singleton hD₀_comp hsem hinv hz₀D₀ hp_om (Nat.cast_nonneg n)
  choose qseq hq_om hq_D₀ hq_eq using hex
  have hstep : ∀ (m n : ℕ), m ≤ n → S₀ ((n - m : ℕ) : ℝ) (qseq n) = qseq m := by
    intro m n hmn
    apply hinj (m : ℝ) (Nat.cast_nonneg m)
      (hinv (Nat.cast_nonneg _) (hq_D₀ n)) (hq_D₀ m)
    rw [← hsem.2.1 (Nat.cast_nonneg m) (Nat.cast_nonneg (n - m)) (qseq n) (hq_D₀ n)]
    have hcast : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hmn
    rw [hcast, hq_eq n, hq_eq m]
  let idx : ℝ → ℕ := fun s ↦ ⌈-s⌉₊ + 1
  let γ : ℝ → W := fun s ↦ S₀ (s + (idx s : ℝ)) (qseq (idx s))
  have hidx_pos : ∀ s : ℝ, 0 < s + (idx s : ℝ) := fun s ↦ by
    have hle : -s ≤ (⌈-s⌉₊ : ℝ) := Nat.le_ceil (-s)
    dsimp [idx]
    push_cast
    linarith
  have hγ_indep : ∀ (s : ℝ) (m : ℕ), 0 ≤ s + (m : ℝ) → γ s = S₀ (s + (m : ℝ)) (qseq m) := by
    intro s m hsm
    rcases le_total m (idx s) with hle | hle
    · have h1 := hstep m (idx s) hle
      have hcast : s + (idx s : ℝ) = (s + (m : ℝ)) + ((idx s - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        ring
      dsimp [γ]
      rw [hcast, hsem.2.1 hsm (Nat.cast_nonneg _) (qseq (idx s)) (hq_D₀ (idx s)), h1]
    · have h1 := hstep (idx s) m hle
      have hcast : s + (m : ℝ) = (s + (idx s : ℝ)) + ((m - idx s : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        ring
      rw [hcast, hsem.2.1 (hidx_pos s).le (Nat.cast_nonneg _) (qseq m) (hq_D₀ m), h1]
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [hγ_indep 0 0 (by simp), zero_add]
    exact hq_eq 0
  · intro s
    exact (mem_omegaLimit_singleton_apply hsem hinv hz₀D₀ (hq_D₀ (idx s)) (hq_om (idx s))
      (hidx_pos s).le).1
  · intro s t ht
    let m : ℕ := idx s
    have hsm : 0 ≤ s + (m : ℝ) := (hidx_pos s).le
    have hstm : 0 ≤ (s + t) + (m : ℝ) := by linarith
    rw [hγ_indep s m hsm, hγ_indep (s + t) m hstm, ← hsem.2.1 ht hsm (qseq m) (hq_D₀ m)]
    congr 1
    ring
  · intro s
    set m : ℕ := idx s with hm_def
    have hsm_pos : 0 < s + (m : ℝ) := hm_def ▸ hidx_pos s
    have h1 : HasDerivAt (fun τ : ℝ ↦ S₀ τ (qseq m)) (f (S₀ (s + (m : ℝ)) (qseq m)))
        (s + (m : ℝ)) :=
      (hode (qseq m) (hq_D₀ m) (s + (m : ℝ)) hsm_pos.le).hasDerivAt (Ici_mem_nhds hsm_pos)
    have h2 : HasDerivAt (fun u : ℝ ↦ S₀ (u + (m : ℝ)) (qseq m)) (f (γ s)) s := by
      have hc := h1.scomp_of_eq s ((hasDerivAt_id s).add_const (m : ℝ)) rfl
      simpa [Function.comp_def, hγ_indep s m hsm_pos.le] using hc
    refine h2.congr_of_eventuallyEq ?_
    have hs_gt : -(m : ℝ) < s := by linarith
    have hev : ∀ᶠ u : ℝ in nhds s, -(m : ℝ) < u :=
      (isOpen_lt (continuous_const (y := -(m : ℝ))) continuous_id).mem_nhds hs_gt
    exact hev.mono fun u hu ↦ hγ_indep u m (by linarith)

/-- **Local Convergence on Compact Forward-Invariant Subsets Near Neutral Interior Points**:
if `eStar ∈ interior D₀` for a strongly `C`-monotone $C^1$ ODE semiflow `S₀` with strongly
`C`-positive linearization `L = fderiv ℝ f eStar` and `L` annihilates a nonzero vector `v₀ ∈ C`,
then there exists `r > 0` (`closedBall eStar r ⊆ interior D₀`) such that on every closed
forward-invariant subset `I ⊆ closedBall eStar r ∩ D₀`, every forward trajectory starting in `I`
converges to a limit in `D₀`. -/
theorem convergentSetOn_of_invariant_subset_near_equilibrium [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {D₀ Ω₀ : Set W} (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀)
    (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn C ⊤ S₀ D₀)
    {eStar : W} (he_int : eStar ∈ interior D₀)
    (hpos : HasStronglyPositiveLinearizationAt C ⊤ f eStar)
    {v₀ : W} (hv₀C : v₀ ∈ (C : Set W)) (hv₀_ne : v₀ ≠ 0)
    (hLv₀ : fderiv ℝ f eStar v₀ = 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall eStar r ⊆ interior D₀ ∧
      ∀ ⦃I : Set W⦄, IsClosed I → I ⊆ Metric.closedBall eStar r ∩ D₀ →
        IsForwardInvariant S₀ I → ∀ z₀ ∈ I, z₀ ∈ convergentSetOn S₀ D₀ := by
  set L : W →L[ℝ] W := fderiv ℝ f eStar
  have hsp : IsStronglyPositiveOp (C : Set W) (NormedSpace.exp L) := by
    simpa [L] using isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top hpos
      zero_lt_one
  obtain ⟨u, φ, hu_int, -, hφu, hLu, hφL, hLH, M, α₀, hM_pos, hα₀_pos, hdecay⟩ :=
    exists_exponentialDecay_hyperplane_of_ker_mem_cone hC_closed hC_proper hC_int hsp
      hv₀C hv₀_ne hLv₀
  set H : Submodule ℝ W := LinearMap.ker φ.toLinearMap
  set L_H : ↥H →L[ℝ] ↥H := L.restrict hLH
  let P_W : W →L[ℝ] W := ContinuousLinearMap.id ℝ W - φ.smulRight u
  have hPW_mem : ∀ w : W, P_W w ∈ H := fun w ↦ by simp [H, P_W, hφu]
  let P_H : W →L[ℝ] ↥H := P_W.codRestrict H hPW_mem
  have hPH_coe : ∀ w : W, (P_H w : W) = w - φ w • u := fun _ ↦ rfl
  have hPH_L : ∀ w : W, P_H (L w) = L_H (P_H w) := fun w ↦ by
    apply Subtype.ext
    change L w - φ (L w) • u = L (w - φ w • u)
    rw [hφL w, zero_smul, sub_zero, map_sub, map_smul, hLu, smul_zero, sub_zero]
  obtain ⟨η, hη_pos, hball_u⟩ := Metric.isOpen_iff.mp isOpen_interior u hu_int
  have hball_u_C : Metric.ball u η ⊆ (C : Set W) := hball_u.trans interior_subset
  let C₁ : ℝ := η⁻¹ * ‖u‖ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hcone_norm : ∀ w : W, (w ∉ (C : Set W) ∧ -w ∉ (C : Set W)) → ‖w‖ ≤ C₁ * ‖P_H w‖ := by
    intro w ⟨hw_not, hnw_not⟩
    have hφ_le : |φ w| * η ≤ ‖P_H w‖ := by
      by_contra! hlt
      have hφ_abs_pos : 0 < |φ w| := by
        by_contra! hle0
        have h0 : |φ w| = 0 := le_antisymm hle0 (abs_nonneg _)
        rw [h0, zero_mul] at hlt
        exact (norm_nonneg (P_H w)).not_gt hlt
      rcases lt_trichotomy (φ w) 0 with hφ_neg | hφ0 | hφ_pos
      · have hpos' : 0 < -φ w := neg_pos.mpr hφ_neg
        have hlt' : ‖P_H (-w)‖ < (-φ w) * η := by
          simpa [map_neg, abs_of_neg hφ_neg] using hlt
        let y : W := (-φ w)⁻¹ • (-w)
        have hy_ball : y ∈ Metric.ball u η := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hrew : y - u = (-φ w)⁻¹ • (P_H (-w) : W) := by
            dsimp [y]
            rw [hPH_coe (-w), map_neg, smul_sub, inv_smul_smul₀ hpos'.ne']
          rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos')]
          exact (inv_mul_lt_iff₀ hpos').mpr hlt'
        have hyC : y ∈ (C : Set W) := hball_u_C hy_ball
        have hnwC : -w ∈ (C : Set W) := by
          have h := C.smul_mem hpos'.le hyC
          dsimp [y] at h
          rwa [smul_inv_smul₀ hpos'.ne'] at h
        exact hnw_not hnwC
      · rw [hφ0, abs_zero] at hφ_abs_pos
        exact lt_irrefl 0 hφ_abs_pos
      · have hlt' : ‖P_H w‖ < φ w * η := by simpa [abs_of_pos hφ_pos] using hlt
        let y : W := (φ w)⁻¹ • w
        have hy_ball : y ∈ Metric.ball u η := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hrew : y - u = (φ w)⁻¹ • (P_H w : W) := by
            dsimp [y]
            rw [hPH_coe w, smul_sub, inv_smul_smul₀ hφ_pos.ne']
          rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hφ_pos)]
          exact (inv_mul_lt_iff₀ hφ_pos).mpr hlt'
        have hyC : y ∈ (C : Set W) := hball_u_C hy_ball
        have hwC : w ∈ (C : Set W) := by
          have h := C.smul_mem hφ_pos.le hyC
          dsimp [y] at h
          rwa [smul_inv_smul₀ hφ_pos.ne'] at h
        exact hw_not hwC
    have hφ_bound : |φ w| ≤ η⁻¹ * ‖P_H w‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hη_pos]
      exact hφ_le
    have hw_decomp : w = φ w • u + (P_H w : W) := by
      rw [hPH_coe w, add_sub_cancel]
    calc ‖w‖ = ‖φ w • u + (P_H w : W)‖ := by rw [← hw_decomp]
      _ ≤ ‖φ w • u‖ + ‖(P_H w : W)‖ := norm_add_le _ _
      _ = |φ w| * ‖u‖ + ‖P_H w‖ := by rw [norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ (η⁻¹ * ‖P_H w‖) * ‖u‖ + ‖P_H w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hφ_bound (norm_nonneg u)) le_rfl
      _ = C₁ * ‖P_H w‖ := by dsimp [C₁]; ring
  let T_step : ℝ := max 1 (Real.log (4 * M) / α₀)
  have hT_pos : 0 < T_step := zero_lt_one.trans_le (le_max_left _ _)
  have hT_decay : M * Real.exp (-α₀ * T_step) ≤ 1 / 4 := by
    have h1 : Real.log (4 * M) / α₀ ≤ T_step := le_max_right _ _
    have h2 : Real.log (4 * M) ≤ T_step * α₀ := (div_le_iff₀ hα₀_pos).mp h1
    have h3 : -α₀ * T_step ≤ -Real.log (4 * M) := by linarith
    have h4M_pos : 0 < 4 * M := by positivity
    rw [← Real.log_inv] at h3
    have h4 : Real.exp (-α₀ * T_step) ≤ (4 * M)⁻¹ :=
      (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (inv_pos.mpr h4M_pos))
    calc M * Real.exp (-α₀ * T_step) ≤ M * (4 * M)⁻¹ :=
          mul_le_mul_of_nonneg_left h4 hM_pos.le
      _ = 1 / 4 := by field_simp
  let C₂ : ℝ := T_step * M * (‖P_H‖ + 1) * C₁
  have hC₂_pos : 0 < C₂ := by positivity
  let ε : ℝ := (4 * C₂)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_small : T_step * M * ‖P_H‖ * ε * C₁ ≤ 1 / 4 := by
    have hle : T_step * M * ‖P_H‖ * C₁ ≤ C₂ := by
      dsimp [C₂]
      nlinarith [norm_nonneg P_H]
    calc T_step * M * ‖P_H‖ * ε * C₁ = (T_step * M * ‖P_H‖ * C₁) * (4 * C₂)⁻¹ := by
          dsimp [ε]; ring
      _ ≤ C₂ * (4 * C₂)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / 4 := by field_simp
  have hsplit := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ₀_open).mp (by simpa using hf_c1)
  have hdiffOn : DifferentiableOn ℝ f Ω₀ := hsplit.1
  have hcont_fd : ContinuousOn (fderiv ℝ f) Ω₀ := contDiffOn_zero.mp hsplit.2.2
  have he_Ω₀ : eStar ∈ Ω₀ := hD₀Ω₀ (interior_subset he_int)
  obtain ⟨r₁, hr₁_pos, hr₁_int⟩ := Metric.isOpen_iff.mp isOpen_interior eStar he_int
  have hfd_at : ContinuousAt (fderiv ℝ f) eStar :=
    (hcont_fd eStar he_Ω₀).continuousAt (hΩ₀_open.mem_nhds he_Ω₀)
  obtain ⟨r₂, hr₂_pos, hr₂_fd⟩ := Metric.eventually_nhds_iff.mp
    (hfd_at.eventually (Metric.ball_mem_nhds L hε_pos))
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  set B : Set W := Metric.closedBall eStar r
  have hB_int : B ⊆ interior D₀ := by
    refine (Metric.closedBall_subset_ball ?_).trans hr₁_int
    exact (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  let R : W → W := fun z ↦ f z - L (z - eStar)
  have hR_lip : ∀ x ∈ B, ∀ y ∈ B, ‖R y - R x‖ ≤ ε * ‖y - x‖ := fun x hx y hy ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := L)
      (fun z hz ↦ hdiffOn.differentiableAt
        (hΩ₀_open.mem_nhds (hD₀Ω₀ (interior_subset (hB_int hz)))))
      (fun z hz ↦ dist_eq_norm (fderiv ℝ f z) L ▸
        (Metric.mem_ball.mp (hr₂_fd ((Metric.mem_closedBall.mp hz).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))))).le)
      (convex_closedBall eStar r) hx hy
    have hrew : R y - R x = f y - f x - L (y - x) := by
      dsimp [R]
      rw [map_sub L y eStar, map_sub L x eStar, map_sub L y x]
      abel
    rwa [hrew]
  refine ⟨r, hr_pos, hB_int, fun I hI_cl hI_sub hI_inv z₀ hz₀I ↦ ?_⟩
  have hI_comp : IsCompact I :=
    hD₀_comp.of_isClosed_subset hI_cl (hI_sub.trans inter_subset_right)
  have hz₀D₀ : z₀ ∈ D₀ := (hI_sub hz₀I).2
  obtain ⟨e₀, he₀_om⟩ := omegaLimit_singleton_nonempty hI_comp hI_inv hz₀I
  have hOm_sub_I : omegaLimit atTop S₀ {z₀} ⊆ I :=
    omegaLimit_singleton_subset hI_cl hI_inv hz₀I
  have he₀D₀ : e₀ ∈ D₀ := (hI_sub (hOm_sub_I he₀_om)).2
  refine ⟨hz₀D₀, e₀, he₀D₀, tendsto_of_omegaLimit_subsingleton hI_comp hI_inv hz₀I fun p hp_om ↦ ?_⟩
  by_contra hp_ne
  obtain ⟨γ_p, hγp0, hγp_om, hγp_flow, hγp_der⟩ :=
    exists_twoSided_orbit_omegaLimit hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode
      hz₀D₀ hp_om
  obtain ⟨γ_e, hγe0, hγe_om, hγe_flow, hγe_der⟩ :=
    exists_twoSided_orbit_omegaLimit hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode
      hz₀D₀ he₀_om
  have htime : ∀ z ∈ D₀, ContinuousOn (fun t ↦ S₀ t z) (Ici 0) := fun z hzD ↦
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hzD⟩
  have hdiff_ne : ∀ s : ℝ, s ≤ 0 → γ_p s ≠ γ_e s := by
    intro s hs heq
    have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hp_eq : p = e₀ := by
      calc p = γ_p (s + (-s)) := by simp [hγp0]
        _ = S₀ (-s) (γ_p s) := (hγp_flow s (-s) hns).symm
        _ = S₀ (-s) (γ_e s) := by rw [heq]
        _ = γ_e (s + (-s)) := hγe_flow s (-s) hns
        _ = e₀ := by simp [hγe0]
    exact hp_ne hp_eq
  let h : ℝ → ↥H := fun s ↦ P_H (γ_p s - γ_e s)
  let g : ℝ → ↥H := fun s ↦ P_H (R (γ_p s) - R (γ_e s))
  have hh_der : ∀ s : ℝ, HasDerivAt h (L_H (h s) + g s) s := fun s ↦ by
    have hd_sub : HasDerivAt (fun τ ↦ γ_p τ - γ_e τ) (f (γ_p s) - f (γ_e s)) s :=
      (hγp_der s).sub (hγe_der s)
    have hPH_der : HasDerivAt h (P_H (f (γ_p s) - f (γ_e s))) s :=
      P_H.hasFDerivAt.comp_hasDerivAt s hd_sub
    have hrew : f (γ_p s) - f (γ_e s) = L (γ_p s - γ_e s) + (R (γ_p s) - R (γ_e s)) := by
      dsimp [R]
      rw [map_sub L (γ_p s) eStar, map_sub L (γ_e s) eStar, map_sub L (γ_p s) (γ_e s)]
      abel
    simpa [hrew, map_add, hPH_L, h, g] using hPH_der
  have hγ_mem_B : ∀ s : ℝ, γ_p s ∈ B ∧ γ_e s ∈ B := fun s ↦
    ⟨(hI_sub (hOm_sub_I (hγp_om s))).1, (hI_sub (hOm_sub_I (hγe_om s))).1⟩
  have hnorm_le_C₁ : ∀ s : ℝ, s ≤ 0 → ‖γ_p s - γ_e s‖ ≤ C₁ * ‖h s‖ := by
    intro s hs
    refine hcone_norm (γ_p s - γ_e s) ⟨fun hC1 ↦ hdiff_ne s hs ?_, fun hC2 ↦ hdiff_ne s hs ?_⟩
    · exact (eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper (fun _ _ _ _ ↦ trivial)
        hsem hinv htime hstrong hz₀D₀ (hI_sub (hOm_sub_I (hγe_om s))).2
        (hI_sub (hOm_sub_I (hγp_om s))).2 (hγe_om s) (hγp_om s) hC1).symm
    · rw [neg_sub] at hC2
      exact eq_of_mem_omegaLimit_of_sub_mem_cone hC_closed hC_proper (fun _ _ _ _ ↦ trivial)
        hsem hinv htime hstrong hz₀D₀ (hI_sub (hOm_sub_I (hγp_om s))).2
        (hI_sub (hOm_sub_I (hγe_om s))).2 (hγp_om s) (hγe_om s) hC2
  let Sset : Set ℝ := (fun s : ℝ ↦ ‖h s‖) '' Iic 0
  have hS_ne : Sset.Nonempty := ⟨‖h 0‖, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove Sset := by
    refine ⟨‖P_H‖ * (2 * r), ?_⟩
    rintro _ ⟨s, -, rfl⟩
    obtain ⟨hpB, heB⟩ := hγ_mem_B s
    have h2r : ‖γ_p s - γ_e s‖ ≤ 2 * r := by
      have h1 : ‖γ_p s - eStar‖ ≤ r := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hpB
      have h2 : ‖γ_e s - eStar‖ ≤ r := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using heB
      have hrew : γ_p s - γ_e s = (γ_p s - eStar) - (γ_e s - eStar) := by abel
      rw [hrew]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (P_H.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2r (norm_nonneg P_H))
  set S_sup : ℝ := sSup Sset
  have hS_nonneg : 0 ≤ S_sup := le_trans (norm_nonneg (h 0)) (le_csSup hS_bdd ⟨0, le_rfl, rfl⟩)
  have hg_le : ∀ s : ℝ, s ≤ 0 → ‖g s‖ ≤ ‖P_H‖ * ε * C₁ * S_sup := by
    intro s hs
    obtain ⟨hpB, heB⟩ := hγ_mem_B s
    have hR_le : ‖R (γ_p s) - R (γ_e s)‖ ≤ ε * ‖γ_p s - γ_e s‖ :=
      hR_lip (γ_e s) heB (γ_p s) hpB
    have hh_le : ‖h s‖ ≤ S_sup := le_csSup hS_bdd ⟨s, hs, rfl⟩
    calc ‖g s‖ ≤ ‖P_H‖ * ‖R (γ_p s) - R (γ_e s)‖ := P_H.le_opNorm _
      _ ≤ ‖P_H‖ * (ε * ‖γ_p s - γ_e s‖) :=
          mul_le_mul_of_nonneg_left hR_le (norm_nonneg P_H)
      _ ≤ ‖P_H‖ * (ε * (C₁ * ‖h s‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hnorm_le_C₁ s hs) hε_pos.le) (norm_nonneg P_H)
      _ ≤ ‖P_H‖ * (ε * (C₁ * S_sup)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hh_le hC₁_pos.le) hε_pos.le) (norm_nonneg P_H)
      _ = ‖P_H‖ * ε * C₁ * S_sup := by ring
  have hstep_half : ∀ s₀ : ℝ, s₀ ≤ 0 → ‖h s₀‖ ≤ (1 / 2) * S_sup := by
    intro s₀ hs₀
    let ψ : ℝ → ↥H := fun t ↦ NormedSpace.exp ((T_step - t) • L_H) (h (s₀ - T_step + t))
    have hψ_der : ∀ t : ℝ, HasDerivAt ψ
        (NormedSpace.exp ((T_step - t) • L_H) (g (s₀ - T_step + t))) t := fun t ↦ by
      have hc : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((T_step - τ) • L_H))
          (-(NormedSpace.exp ((T_step - t) • L_H) * L_H)) t := by
        have h1 := (hasDerivAt_exp_smul_const L_H (T_step - t)).scomp_of_eq t
          ((hasDerivAt_const t T_step).sub (hasDerivAt_id t)) rfl
        simpa [Function.comp_def] using h1
      have hu_der : HasDerivAt (fun τ : ℝ ↦ h (s₀ - T_step + τ))
          (L_H (h (s₀ - T_step + t)) + g (s₀ - T_step + t)) t := by
        have h1 := (hh_der (s₀ - T_step + t)).scomp_of_eq t
          ((hasDerivAt_const t (s₀ - T_step)).add (hasDerivAt_id t)) rfl
        simpa [Function.comp_def] using h1
      have hap := hc.clm_apply hu_der
      refine hap.congr_deriv ?_
      simp [mul_apply_eq_comp, map_add]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T_step)
      (C := M * (‖P_H‖ * ε * C₁ * S_sup))
      (fun t _ ↦ (hψ_der t).hasDerivWithinAt)
      (fun t ht ↦ by
        have hTt0 : 0 ≤ T_step - t := sub_nonneg.mpr ht.2.le
        have hexp_le : ‖NormedSpace.exp ((T_step - t) • L_H)‖ ≤ M := by
          have h1 := hdecay (T_step - t) hTt0
          have h2 : Real.exp (-α₀ * (T_step - t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          exact h1.trans (by nlinarith)
        have hs_le0 : s₀ - T_step + t ≤ 0 := by linarith [ht.2, hs₀]
        calc ‖NormedSpace.exp ((T_step - t) • L_H) (g (s₀ - T_step + t))‖
            ≤ ‖NormedSpace.exp ((T_step - t) • L_H)‖ * ‖g (s₀ - T_step + t)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (‖P_H‖ * ε * C₁ * S_sup) :=
              mul_le_mul hexp_le (hg_le _ hs_le0) (norm_nonneg _) hM_pos.le)
      T_step ⟨hT_pos.le, le_rfl⟩
    have hψT : ψ T_step = h s₀ := by
      simp [ψ, NormedSpace.exp_zero]
    have hψ0_le : ‖ψ 0‖ ≤ (1 / 4) * S_sup := by
      have hh0_le : ‖h (s₀ - T_step)‖ ≤ S_sup :=
        le_csSup hS_bdd ⟨s₀ - T_step, mem_Iic.mpr (by linarith [hs₀, hT_pos]), rfl⟩
      calc ‖ψ 0‖ = ‖NormedSpace.exp (T_step • L_H) (h (s₀ - T_step))‖ := by simp [ψ]
        _ ≤ ‖NormedSpace.exp (T_step • L_H)‖ * ‖h (s₀ - T_step)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * Real.exp (-α₀ * T_step)) * S_sup :=
            mul_le_mul (hdecay T_step hT_pos.le) hh0_le (norm_nonneg _) (by positivity)
        _ ≤ (1 / 4) * S_sup := mul_le_mul_of_nonneg_right hT_decay hS_nonneg
    have hdiff_le : ‖h s₀ - ψ 0‖ ≤ (1 / 4) * S_sup := by
      rw [← hψT]
      have hrew : M * (‖P_H‖ * ε * C₁ * S_sup) * (T_step - 0) =
          (T_step * M * ‖P_H‖ * ε * C₁) * S_sup := by ring
      exact hmvt.trans (hrew ▸ mul_le_mul_of_nonneg_right hε_small hS_nonneg)
    calc ‖h s₀‖ = ‖(h s₀ - ψ 0) + ψ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖h s₀ - ψ 0‖ + ‖ψ 0‖ := norm_add_le _ _
      _ ≤ (1 / 4) * S_sup + (1 / 4) * S_sup := add_le_add hdiff_le hψ0_le
      _ = (1 / 2) * S_sup := by ring
  have hS_le_half : S_sup ≤ (1 / 2) * S_sup := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨s₀, hs₀, rfl⟩
    exact hstep_half s₀ hs₀
  have hh0_le_sup : ‖h 0‖ ≤ S_sup := le_csSup hS_bdd ⟨0, le_rfl, rfl⟩
  have hh0_zero : ‖h 0‖ ≤ 0 := by linarith
  have hp_eq_e : ‖p - e₀‖ ≤ 0 := by
    have hbound0 := hnorm_le_C₁ 0 le_rfl
    rw [hγp0, hγe0] at hbound0
    exact hbound0.trans (by nlinarith [norm_nonneg (h 0)])
  exact hp_ne (sub_eq_zero.mp (norm_le_zero_iff.mp hp_eq_e))

end LocalInvariantConvergence

end Dynamics
