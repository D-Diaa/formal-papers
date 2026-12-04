module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature
public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Touching-Ball Normal Lipschitz Continuity, Boundary Area Lower Bounds, and Hop Chains

Geometric consequences of the uniform interior and exterior touching-ball condition
`HasTouchingBallCondition Ω ρ` under standard Lean axioms, used in the quantitative concentric-ball
and radial-graph deduction of Ciraolo–Vezzoni (2018, §4.2).

## Main declarations

* `HypersurfaceRigidity.touchingBall_centers_of_isOutwardUnitNormal`:
  canonical identification `c_in = x - ρ • ν x` and `c_out = x + ρ • ν x` of the interior and
  exterior touching balls at every boundary point `x ∈ frontier Ω`.
* `HypersurfaceRigidity.abs_inner_sub_normal_le_of_touchingBall`,
  `HypersurfaceRigidity.norm_normal_sub_le_of_touchingBall`:
  global quadratic normal-height bound `|⟪y - x, ν x⟫| ≤ ‖y - x‖^2 / (2 ρ)` and global `(2 / ρ)`
  Lipschitz continuity of the outward unit normal along `frontier Ω`.
* `HypersurfaceRigidity.frontier_ball_measure_ge_of_touchingBall`:
  uniform local lower bound on `μHE[n] (frontier Ω ∩ ball x ρ')` under `HasTouchingBallCondition`.
* `HypersurfaceRigidity.dist_and_sub_le_of_isPreconnected_sep`:
  quantitative hop-chain diameter and step-oscillation bounds on preconnected metric sets whose
  separated finite subsets have bounded cardinality.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Touching-Ball Normal Identification, Quadratic Height, and Normal Lipschitz Bound -/

private lemma mem_orth_sub_inner_smul_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) (y : E) :
    y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

private lemma finrank_orth_unit_vec {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
  omega

private lemma subset_of_isPreconnected_disjoint_frontier' {E : Type*} [TopologicalSpace E]
    {Ω S : Set E} (hΩ : IsOpen Ω) (hS : IsPreconnected S) (hdisj : Disjoint S (frontier Ω))
    (hne : (S ∩ Ω).Nonempty) : S ⊆ Ω := by
  classical
  intro x hx; by_contra hxΩ
  have hcl : ∀ y ∈ S, y ∉ Ω → y ∈ (closure Ω)ᶜ := fun y hy hyΩ h ↦
    Set.disjoint_left.mp hdisj hy ⟨h, hΩ.interior_eq.symm ▸ hyΩ⟩
  rcases hS Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
    (fun y hy ↦ if hyΩ : y ∈ Ω then Or.inl hyΩ else Or.inr (hcl y hy hyΩ))
    hne ⟨x, hx, hcl x hx hxΩ⟩ with ⟨_, _, hyΩ, hycl⟩
  exact hycl (subset_closure hyΩ)

private lemma two_mul_le_dist_of_disjoint_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c₁ c₂ : E} {ρ : ℝ}
    (hdisj : Disjoint (ball c₁ ρ) (ball c₂ ρ)) : 2 * ρ ≤ dist c₁ c₂ := by
  by_contra hlt; push Not at hlt
  let m : E := (2 : ℝ)⁻¹ • (c₁ + c₂)
  have hm₁ : m ∈ ball c₁ ρ := by
    rw [mem_ball, dist_eq_norm, show m - c₁ = (2 : ℝ)⁻¹ • (c₂ - c₁) by dsimp [m]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm,
      dist_comm]
    linarith [dist_nonneg (x := c₁) (y := c₂)]
  have hm₂ : m ∈ ball c₂ ρ := by
    rw [mem_ball, dist_eq_norm, show m - c₂ = (2 : ℝ)⁻¹ • (c₁ - c₂) by dsimp [m]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm]
    linarith [dist_nonneg (x := c₁) (y := c₂)]
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

/-- At every boundary point `x ∈ frontier Ω` of an open set satisfying `IsOutwardUnitNormal Ω ν`
and `HasTouchingBallCondition Ω ρ`, the open ball `ball (x - ρ • ν x) ρ` lies inside `Ω` and the
open ball `ball (x + ρ • ν x) ρ` is disjoint from `closure Ω`. -/
theorem touchingBall_centers_of_isOutwardUnitNormal {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {ρ : ℝ}
    (hν : IsOutwardUnitNormal Ω ν) (hρ : HasTouchingBallCondition Ω ρ)
    {x : Euc[n + 1]} (hx : x ∈ frontier Ω) :
    ball (x - ρ • ν x) ρ ⊆ Ω ∧ Disjoint (ball (x + ρ • ν x) ρ) (closure Ω) := by
  rcases hasTouchingBallCondition_iff.mp hρ with ⟨hρ_pos, hballs⟩
  rcases hballs x hx with ⟨⟨c_in, hin, hxin⟩, ⟨c_out, hout, hxout⟩⟩
  have hout_cl : Disjoint (ball c_out ρ) (closure Ω) :=
    Set.disjoint_left.mpr fun y hy hcl ↦ by
      rcases Metric.mem_closure_iff.mp hcl (ρ - dist y c_out)
        (sub_pos.mpr (mem_ball.mp hy)) with ⟨z, hzΩ, hyz⟩
      exact Set.disjoint_left.mp hout
        (mem_ball.mpr (by linarith [dist_triangle z y c_out, dist_comm y z])) hzΩ
  let d_in : Euc[n + 1] := x - c_in
  let d_out : Euc[n + 1] := c_out - x
  have hnorm_in : ‖d_in‖ = ρ := mem_sphere_iff_norm.mp hxin
  have hnorm_out : ‖d_out‖ = ρ := by
    dsimp [d_out]; rw [norm_sub_rev]; exact mem_sphere_iff_norm.mp hxout
  have h2ρ : 2 * ρ ≤ ‖c_out - c_in‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using
      two_mul_le_dist_of_disjoint_ball (hout.symm.mono_left hin)
  have hpar : ‖d_in + d_out‖ ^ 2 + ‖d_in - d_out‖ ^ 2 = 2 * (‖d_in‖ ^ 2 + ‖d_out‖ ^ 2) := by
    rw [norm_add_sq_real d_in d_out, norm_sub_sq_real d_in d_out]; ring
  have hsum_eq : d_in + d_out = c_out - c_in := by dsimp [d_in, d_out]; abel
  rw [hsum_eq, hnorm_in, hnorm_out] at hpar
  have hge_sq : (2 * ρ) ^ 2 ≤ ‖c_out - c_in‖ ^ 2 := by nlinarith
  have hsub_zero : d_in - d_out = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have hvec_eq : c_out - x = x - c_in := (sub_eq_zero.mp hsub_zero).symm
  rcases (isOutwardUnitNormal_iff Ω ν).mp hν x hx with
    ⟨-, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq⟩
  let g := gradient φ x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  let u₀ : Euc[n + 1] := ρ⁻¹ • (x - c_in)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos),
      show ‖x - c_in‖ = ρ from hnorm_in, inv_mul_cancel₀ hρ_pos.ne']
  have hxc_in : x - c_in = ρ • u₀ := by simp [u₀, smul_smul, hρ_pos.ne']
  have horth : ∀ w : Euc[n + 1], inner ℝ u₀ w = 0 → inner ℝ g w = 0 := fun w hwu ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let w₁ : Euc[n + 1] := (ρ * ‖w‖⁻¹) • w
      have hw₁_norm : ‖w₁‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρ_pos (inv_pos.mpr hw_pos)),
          mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
      have hw₁_orth : inner ℝ (x - c_in) w₁ = 0 := by
        rw [hxc_in, real_inner_smul_left, real_inner_smul_right, hwu, mul_zero, mul_zero]
      let σ : ℝ → Euc[n + 1] := fun t ↦ x + t • w₁ - t ^ 2 • (x - c_in)
      have hσ0 : σ 0 = x := by simp [σ]
      have hσd : HasDerivAt σ w₁ 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x + t • w₁) w₁ 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const w₁).const_add x).congr_deriv (by simp)
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • (x - c_in)) 0 0 :=
          ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (x - c_in)).congr_deriv (by simp)
        exact (h1.fun_sub h2).congr_deriv (sub_zero w₁)
      have hσ_in : ∀ t : ℝ, 0 < |t| → |t| < 1 → σ t ∈ ball c_in ρ := fun t ht0 ht1 ↦ by
        have hsub : σ t - c_in = (1 - t ^ 2) • (x - c_in) + t • w₁ := by dsimp [σ]; module
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp ht0)
        have ht2_lt : t ^ 2 < 1 := by
          simpa [sq_abs] using pow_lt_pow_left₀ ht1 (abs_nonneg t) two_ne_zero
        have hsq : ‖σ t - c_in‖ ^ 2 = (1 - t ^ 2 * (1 - t ^ 2)) * ρ ^ 2 := by
          rw [hsub, norm_add_sq_real ((1 - t ^ 2) • (x - c_in)) (t • w₁), norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
            show ‖x - c_in‖ = ρ from hnorm_in, hw₁_norm, real_inner_smul_left,
            real_inner_smul_right, hw₁_orth, mul_zero, mul_zero, mul_zero, add_zero]
          ring
        have hlt_sq : ‖σ t - c_in‖ ^ 2 < ρ ^ 2 := by
          rw [hsq]
          nlinarith [mul_pos ht2_pos (sub_pos.mpr ht2_lt), sq_pos_of_pos hρ_pos]
        rw [mem_ball, dist_eq_norm]
        nlinarith [norm_nonneg (σ t - c_in)]
      have hmax : IsLocalMax (φ ∘ σ) 0 := by
        filter_upwards [ball_mem_nhds (0 : ℝ) one_pos,
          hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU.mem_nhds hxU)] with t ht1 htU
        simp only [Function.comp_apply, hσ0, (hφfr x hxU).mp hx]
        by_cases ht0 : t = 0
        · simp [ht0, hσ0, (hφfr x hxU).mp hx]
        · rw [mem_ball, Real.dist_eq, sub_zero] at ht1
          exact ((hφΩ (σ t) htU).mp (hin (hσ_in t (abs_pos.mpr ht0) ht1))).le
      have h0 : inner ℝ g w₁ = 0 :=
        hmax.hasDerivAt_eq_zero
          (((hσ0.symm ▸ hfd).comp_hasDerivAt 0 hσd).congr_deriv
            InnerProductSpace.toDual_apply_apply)
      rw [real_inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hρ_pos.ne' (inv_ne_zero hw_pos.ne'))
  let α : ℝ := inner ℝ g u₀
  have hg_eq : g = α • u₀ := by
    let w := g - α • u₀
    have hwu : inner ℝ u₀ w = 0 := by
      simp [w, α, inner_sub_right, real_inner_smul_right, hu₀, real_inner_comm]
    have hgw := horth w hwu
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (by rw [inner_sub_left, hgw, real_inner_smul_left, hwu]; simp))
  have hα_nonneg : 0 ≤ α := by
    let τ : ℝ → Euc[n + 1] := fun t ↦ x - t • u₀
    have hτ0 : τ 0 = x := by simp [τ]
    have hτd : HasDerivAt τ (-u₀) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u₀).const_sub x).congr_deriv (by simp)
    have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (((hτ0.symm ▸ hfd).comp_hasDerivAt 0 hτd).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right])).hasDerivWithinAt
    have hev : ∀ᶠ t in 𝓝[>] 0, slope (φ ∘ τ) 0 t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hρ_pos,
        nhdsWithin_le_nhds (hτd.continuousAt.preimage_mem_nhds (hτ0.symm ▸ hU.mem_nhds hxU))]
        with t ht htU
      have hτ_in : τ t ∈ ball c_in ρ := by
        rw [mem_ball, dist_eq_norm, show τ t - c_in = (ρ - t) • u₀ by
          dsimp [τ]; rw [sub_right_comm, hxc_in, ← sub_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2), hu₀, mul_one]
        linarith [ht.1]
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hτ0, (hφfr x hxU).mp hx,
        sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg ((hφΩ (τ t) htU).mp (hin hτ_in)).le ht.1.le
    linarith [le_of_tendsto htend hev]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg fun h0 ↦
    hg_ne (by rw [show gradient φ x = g from rfl, hg_eq, ← h0, zero_smul])
  have hν_u₀ : ν x = u₀ := by
    rw [hνeq, show gradient φ x = g from rfl, hg_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos, hu₀, mul_one, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
  have hc_in_eq : c_in = x - ρ • ν x := by
    rw [hν_u₀, ← hxc_in]; abel
  have hc_out_eq : c_out = x + ρ • ν x := by
    have h1 : c_out = x + (x - c_in) := eq_add_of_sub_eq' hvec_eq
    rw [h1, hxc_in, hν_u₀]
  exact ⟨hc_in_eq ▸ hin, hc_out_eq ▸ hout_cl⟩

/-- Global quadratic normal-height bound under the uniform touching-ball condition: for every pair
of boundary points `x, y ∈ frontier Ω`, `|⟪y - x, ν x⟫| ≤ ‖y - x‖^2 / (2 * ρ)`. -/
theorem abs_inner_sub_normal_le_of_touchingBall {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hν : IsOutwardUnitNormal Ω ν) (hρ : HasTouchingBallCondition Ω ρ)
    {x y : Euc[n + 1]} (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    |inner ℝ (y - x) (ν x)| ≤ ‖y - x‖ ^ 2 / (2 * ρ) := by
  have hρ_pos : 0 < ρ := hρ.pos
  have hν1 : ‖ν x‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν x hx).1
  obtain ⟨hin, hout_cl⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ hx
  have hy_not_Ω : y ∉ Ω := fun hyΩ ↦ hy.2 (hΩ.interior_eq.symm ▸ hyΩ)
  have hy_not_in : y ∉ ball (x - ρ • ν x) ρ := fun h ↦ hy_not_Ω (hin h)
  have hy_not_out : y ∉ ball (x + ρ • ν x) ρ :=
    fun h ↦ Set.disjoint_left.mp hout_cl h (frontier_subset_closure hy)
  have hge_in : ρ ^ 2 ≤ ‖(y - x) + ρ • ν x‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm, not_lt, show y - (x - ρ • ν x) = (y - x) + ρ • ν x by abel]
      at hy_not_in
    exact pow_le_pow_left₀ hρ_pos.le hy_not_in 2
  have hge_out : ρ ^ 2 ≤ ‖(y - x) - ρ • ν x‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm, not_lt, show y - (x + ρ • ν x) = (y - x) - ρ • ν x by abel]
      at hy_not_out
    exact pow_le_pow_left₀ hρ_pos.le hy_not_out 2
  rw [norm_add_sq_real (y - x) (ρ • ν x), norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hν1,
    mul_one, real_inner_smul_right] at hge_in
  rw [norm_sub_sq_real (y - x) (ρ • ν x), norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hν1,
    mul_one, real_inner_smul_right] at hge_out
  rw [le_div_iff₀ (by positivity : 0 < 2 * ρ)]
  rcases le_or_gt 0 (inner ℝ (y - x) (ν x)) with hnn | hneg
  · rw [abs_of_nonneg hnn]; linarith
  · rw [abs_of_neg hneg]; linarith

/-- Global `(2 / ρ)`-Lipschitz continuity of the outward unit normal along `frontier Ω` under the
uniform touching-ball condition of radius `ρ`. -/
theorem norm_normal_sub_le_of_touchingBall {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hν : IsOutwardUnitNormal Ω ν) (hρ : HasTouchingBallCondition Ω ρ)
    {x y : Euc[n + 1]} (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    ‖ν x - ν y‖ ≤ (2 / ρ) * ‖x - y‖ := by
  have hρ_pos : 0 < ρ := hρ.pos
  have hνx : ‖ν x‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν x hx).1
  have hνy : ‖ν y‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν y hy).1
  obtain ⟨hin_x, -⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ hx
  obtain ⟨-, hout_y⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ hy
  have hdisj : Disjoint (ball (x - ρ • ν x) ρ) (ball (y + ρ • ν y) ρ) :=
    Set.disjoint_left.mpr fun z hzx hzy ↦
      Set.disjoint_left.mp hout_y hzy (subset_closure (hin_x hzx))
  have h2ρ : 2 * ρ ≤ ‖(y - x) + ρ • (ν x + ν y)‖ := by
    have hd := two_mul_le_dist_of_disjoint_ball hdisj
    rwa [dist_comm, dist_eq_norm,
      show (y + ρ • ν y) - (x - ρ • ν x) = (y - x) + ρ • (ν x + ν y) by module] at hd
  have hsq_ge : 4 * ρ ^ 2 ≤ ‖(y - x) + ρ • (ν x + ν y)‖ ^ 2 := by nlinarith
  have hpar : ‖ν x + ν y‖ ^ 2 + ‖ν x - ν y‖ ^ 2 = 4 := by
    rw [norm_add_sq_real (ν x) (ν y), norm_sub_sq_real (ν x) (ν y), hνx, hνy]; ring
  rw [norm_add_sq_real (y - x) (ρ • (ν x + ν y)), norm_smul, Real.norm_eq_abs,
    abs_of_pos hρ_pos, mul_pow, real_inner_smul_right, inner_add_right] at hsq_ge
  have hb₁ := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp
    ((le_abs_self _).trans (abs_inner_sub_normal_le_of_touchingBall hΩ hν hρ hx hy))
  have hb₂ := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp
    ((neg_le_abs _).trans (abs_inner_sub_normal_le_of_touchingBall hΩ hν hρ hy hx))
  have hb₂' : inner ℝ (y - x) (ν y) * (2 * ρ) ≤ ‖y - x‖ ^ 2 := by
    rw [show y - x = -(x - y) by abel, inner_neg_left, norm_neg]; linarith
  have hnorm_sq : ρ ^ 2 * ‖ν x - ν y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [norm_sub_rev x y]; nlinarith
  have hprod : ρ * ‖ν x - ν y‖ ≤ 2 * ‖x - y‖ := by
    nlinarith [mul_nonneg hρ_pos.le (norm_nonneg (ν x - ν y)), norm_nonneg (x - y)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
  linarith

/-! ### 2. Local Boundary Area Lower Bound and Preconnected Hop Chains -/

private lemma lipschitzOnWith_hausdorffMeasure_image_le {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : NNReal} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ENNReal) ^ d * μHE[d] s := by
  simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right
    (by simpa [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le (Nat.cast_nonneg d)) _

/-- Uniform local lower bound on the `n`-dimensional Hausdorff measure of `frontier Ω ∩ ball x ρ'`
whenever `Ω` is a `C^2` bounded open set satisfying `HasTouchingBallCondition Ω ρ'`. -/
theorem frontier_ball_measure_ge_of_touchingBall {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {ρ' : ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hν : IsOutwardUnitNormal Ω ν)
    (hρ' : HasTouchingBallCondition Ω ρ') {x : Euc[n + 1]} (hx : x ∈ frontier Ω) :
    (volume (ball (0 : Euc[n]) (ρ' / 2))).toReal ≤
      (μHE[n] (frontier Ω ∩ ball x ρ')).toReal := by
  have hρ'_pos : 0 < ρ' := hρ'.pos
  have hopen : IsOpen Ω := ((isC2BoundedOpen_iff n Ω).mp hΩ).1
  let u : Euc[n + 1] := ν x
  have hu : ‖u‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν x hx).1
  obtain ⟨hin, hout_cl⟩ := touchingBall_centers_of_isOutwardUnitNormal hν hρ' hx
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
  let b : OrthonormalBasis (Fin n) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr (finrank_orth_unit_vec hu))
  let P : Euc[n + 1] → K := fun y ↦ ⟨y - inner ℝ u y • u, mem_orth_sub_inner_smul_unit hu y⟩
  let π : Euc[n + 1] → Euc[n] := fun y ↦ b.repr (P y)
  have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun y z ↦ by
    have hsub : (P y - P z : K).1 = (y - z) - inner ℝ u (y - z) • u := by
      simp [P, inner_sub_right, sub_smul]; abel
    have horth : inner ℝ ((P y - P z : K).1) (inner ℝ u (y - z) • u) = 0 := by
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (P y - P z).2, mul_zero]
    have hpyth : ‖y - z‖ ^ 2 = ‖P y - P z‖ ^ 2 + (inner ℝ u (y - z)) ^ 2 := by
      calc ‖y - z‖ ^ 2 = ‖(P y - P z : K).1 + inner ℝ u (y - z) • u‖ ^ 2 := by rw [hsub]; simp
        _ = ‖P y - P z‖ ^ 2 + (inner ℝ u (y - z)) ^ 2 := by
            rw [norm_add_sq_real ((P y - P z : K).1) (inner ℝ u (y - z) • u), Submodule.norm_coe,
              horth, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
            ring
    have hnorm_π : ‖π y - π z‖ = ‖P y - P z‖ := by
      rw [show π y - π z = b.repr (P y - P z) from (map_sub b.repr (P y) (P z)).symm,
        b.repr.norm_map]
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hnorm_π]
    nlinarith [norm_nonneg (y - z), norm_nonneg (P y - P z), sq_nonneg (inner ℝ u (y - z))]
  have hcov : ball (π x) (ρ' / 2) ⊆ π '' (frontier Ω ∩ ball x ρ') := by
    intro w₀ hw₀
    rw [mem_ball, dist_eq_norm] at hw₀
    let wK : K := b.repr.symm (w₀ - π x)
    have hwK_norm : ‖(wK : Euc[n + 1])‖ < ρ' / 2 := by
      rw [Submodule.norm_coe, show wK = b.repr.symm (w₀ - π x) from rfl, b.repr.symm.norm_map]
      exact hw₀
    have hwK_orth : inner ℝ u (wK : Euc[n + 1]) = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp wK.2
    have hwK_orth' : inner ℝ (wK : Euc[n + 1]) u = 0 := by rw [real_inner_comm, hwK_orth]
    let L : ℝ → Euc[n + 1] := fun t ↦ x + (wK : Euc[n + 1]) + t • u
    have hL_cont : Continuous L :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hL_neg : L (-(ρ' / 2)) ∈ Ω := hin <| by
      rw [mem_ball, dist_eq_norm,
        show L (-(ρ' / 2)) - (x - ρ' • u) = (wK : Euc[n + 1]) + (ρ' / 2) • u by
          dsimp [L]; module]
      have hsq : ‖(wK : Euc[n + 1]) + (ρ' / 2) • u‖ ^ 2 < ρ' ^ 2 := by
        rw [norm_add_sq_real (wK : Euc[n + 1]) ((ρ' / 2) • u), norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hρ'_pos), hu, mul_one, real_inner_smul_right, hwK_orth', mul_zero,
          mul_zero, add_zero]
        nlinarith [norm_nonneg (wK : Euc[n + 1])]
      nlinarith [norm_nonneg ((wK : Euc[n + 1]) + (ρ' / 2) • u)]
    have hL_pos : L (ρ' / 2) ∉ Ω := fun hmem ↦ by
      have hball : L (ρ' / 2) ∈ ball (x + ρ' • u) ρ' := by
        rw [mem_ball, dist_eq_norm,
          show L (ρ' / 2) - (x + ρ' • u) = (wK : Euc[n + 1]) - (ρ' / 2) • u by
            dsimp [L]; module]
        have hsq : ‖(wK : Euc[n + 1]) - (ρ' / 2) • u‖ ^ 2 < ρ' ^ 2 := by
          rw [norm_sub_sq_real (wK : Euc[n + 1]) ((ρ' / 2) • u), norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hρ'_pos), hu, mul_one, real_inner_smul_right, hwK_orth', mul_zero,
            mul_zero, sub_zero]
          nlinarith [norm_nonneg (wK : Euc[n + 1])]
        nlinarith [norm_nonneg ((wK : Euc[n + 1]) - (ρ' / 2) • u)]
      exact Set.disjoint_left.mp hout_cl hball (subset_closure hmem)
    have hnot_disj : ¬ Disjoint (L '' Icc (-(ρ' / 2)) (ρ' / 2)) (frontier Ω) := fun hdisj ↦
      hL_pos (subset_of_isPreconnected_disjoint_frontier' hopen
        ((convex_Icc _ _).isPreconnected.image L hL_cont.continuousOn) hdisj
        ⟨L (-(ρ' / 2)), ⟨-(ρ' / 2), ⟨le_rfl, by linarith⟩, rfl⟩, hL_neg⟩
        ⟨ρ' / 2, ⟨by linarith, le_rfl⟩, rfl⟩)
    rcases Set.not_disjoint_iff.mp hnot_disj with ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_fr⟩
    have ht₀_abs : |t₀| ≤ ρ' / 2 := abs_le.mpr ht₀
    have ht₀_ball : L t₀ ∈ ball x ρ' := by
      rw [mem_ball, dist_eq_norm, show L t₀ - x = (wK : Euc[n + 1]) + t₀ • u by dsimp [L]; abel]
      have hsq : ‖(wK : Euc[n + 1]) + t₀ • u‖ ^ 2 < ρ' ^ 2 := by
        rw [norm_add_sq_real (wK : Euc[n + 1]) (t₀ • u), norm_smul, Real.norm_eq_abs, hu, mul_one,
          sq_abs, real_inner_smul_right, hwK_orth', mul_zero, mul_zero, add_zero]
        have ht₀_sq : t₀ ^ 2 ≤ (ρ' / 2) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t₀) ht₀_abs 2
        nlinarith [norm_nonneg (wK : Euc[n + 1])]
      nlinarith [norm_nonneg ((wK : Euc[n + 1]) + t₀ • u)]
    have hP_eq : P (L t₀) = P x + wK := by
      ext1
      simp only [P, L, Submodule.coe_add, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hwK_orth, add_zero, add_smul]
      abel
    refine ⟨L t₀, ⟨ht₀_fr, ht₀_ball⟩, ?_⟩
    simp [π, hP_eq, wK]
  have hvadd : ball (π x) (ρ' / 2) = π x +ᵥ ball (0 : Euc[n]) (ρ' / 2) := by
    ext z; simp [mem_ball, dist_eq_norm]
  have hmeas_le : volume (ball (0 : Euc[n]) (ρ' / 2)) ≤ μHE[n] (frontier Ω ∩ ball x ρ') := by
    calc volume (ball (0 : Euc[n]) (ρ' / 2))
        = volume (ball (π x) (ρ' / 2)) := by rw [hvadd, measure_vadd]
      _ = μHE[n] (ball (π x) (ρ' / 2)) :=
          (congrArg (fun μ : Measure Euc[n] ↦ μ _)
            (EuclideanSpace.euclideanHausdorffMeasure_eq_volume n)).symm
      _ ≤ μHE[n] (π '' (frontier Ω ∩ ball x ρ')) := measure_mono hcov
      _ ≤ μHE[n] (frontier Ω ∩ ball x ρ') := by
          simpa using lipschitzOnWith_hausdorffMeasure_image_le hπ_lip.lipschitzOnWith n
  exact ENNReal.toReal_mono
    ((measure_mono inter_subset_left).trans_lt hΩ.measure_frontier_lt_top).ne hmeas_le

private def hopReach {E : Type*} [PseudoMetricSpace E] (S : Set E) (η : ℝ) (x₀ : E) :
    ℕ → Set E
  | 0 => {x₀}
  | k + 1 => {y ∈ S | ∃ x ∈ hopReach S η x₀ k, dist x y < η}

private lemma hopReach_subset {E : Type*} [PseudoMetricSpace E] {S : Set E} {η : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ S) : ∀ k : ℕ, hopReach S η x₀ k ⊆ S
  | 0 => by simpa [hopReach] using hx₀
  | _ + 1 => fun _ hy ↦ hy.1

private lemma hopReach_step_self {E : Type*} [PseudoMetricSpace E] {S : Set E} {η : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hη : 0 < η) (k : ℕ) : hopReach S η x₀ k ⊆ hopReach S η x₀ (k + 1) :=
  fun x hx ↦ ⟨hopReach_subset hx₀ k hx, x, hx, by simpa using hη⟩

private lemma exists_net_of_sep_card_le {E : Type*} [PseudoMetricSpace E] {S : Set E} {r₀ : ℝ}
    {M : ℕ} (hr₀ : 0 < r₀)
    (hsep_card : ∀ F : Finset E, (↑F : Set E) ⊆ S →
      (F : Set E).Pairwise (fun a b ↦ r₀ ≤ dist a b) → F.card ≤ M) :
    ∃ F : Finset E, (↑F : Set E) ⊆ S ∧ F.card ≤ M ∧ S ⊆ ⋃ z ∈ F, ball z r₀ := by
  classical
  have step : ∀ k : ℕ,
      (∃ F : Finset E, (↑F : Set E) ⊆ S ∧
        (F : Set E).Pairwise (fun a b ↦ r₀ ≤ dist a b) ∧ S ⊆ ⋃ z ∈ F, ball z r₀) ∨
      (∃ F : Finset E, (↑F : Set E) ⊆ S ∧
        (F : Set E).Pairwise (fun a b ↦ r₀ ≤ dist a b) ∧ F.card = k) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨∅, by simp, by simp, rfl⟩
    | succ k ih =>
      rcases ih with hcov | ⟨F, hFS, hpair, hcard⟩
      · exact Or.inl hcov
      · by_cases hcov : S ⊆ ⋃ z ∈ F, ball z r₀
        · exact Or.inl ⟨F, hFS, hpair, hcov⟩
        · obtain ⟨y, hyS, hynot⟩ := Set.not_subset.mp hcov
          have hy_dist : ∀ z ∈ F, r₀ ≤ dist y z := fun z hz ↦ by
            have hnb : y ∉ ball z r₀ := fun hb ↦ hynot (mem_iUnion₂.mpr ⟨z, hz, hb⟩)
            exact le_of_not_gt (by simpa [mem_ball] using hnb)
          have hy_not_F : y ∉ F := fun hyF ↦ by
            have h0 := hy_dist y hyF; rw [dist_self] at h0; linarith
          refine Or.inr ⟨insert y F, ?_, ?_, by rw [Finset.card_insert_of_notMem hy_not_F, hcard]⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzF
            · exact hyS
            · exact hFS hzF
          · rw [Finset.coe_insert]
            exact hpair.insert fun z hzF _ ↦ ⟨hy_dist z hzF, dist_comm y z ▸ hy_dist z hzF⟩
  rcases step (M + 1) with ⟨F, hFS, hpair, hcov⟩ | ⟨F, hFS, hpair, hcard⟩
  · exact ⟨F, hFS, hsep_card F hFS hpair, hcov⟩
  · linarith [hsep_card F hFS hpair]

private lemma mem_hopReach_of_isPreconnected {E : Type*} [PseudoMetricSpace E] {S : Set E}
    {r₀ : ℝ} {M : ℕ} {x₀ : E} (hS_conn : IsPreconnected S) (hx₀ : x₀ ∈ S) (hr₀ : 0 < r₀)
    (hsep_card : ∀ F : Finset E, (↑F : Set E) ⊆ S →
      (F : Set E).Pairwise (fun a b ↦ r₀ ≤ dist a b) → F.card ≤ M) :
    ∀ x ∈ S, x ∈ hopReach S (2 * r₀) x₀ (M + 2) := by
  classical
  obtain ⟨F, hFS, hFcard, hcov⟩ := exists_net_of_sep_card_le hr₀ hsep_card
  let V : ℕ → Finset E := fun k ↦ F.filter fun z ↦ z ∈ hopReach S (2 * r₀) x₀ (k + 1)
  have hV_sub_F : ∀ k, V k ⊆ F := fun _ ↦ Finset.filter_subset _ F
  have hV_mono_step : ∀ k, V k ⊆ V (k + 1) := fun k z hz ↦ by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hopReach_step_self hx₀ (by positivity) (k + 1) hz.2⟩
  have hV_mono : ∀ {j k : ℕ}, j ≤ k → V j ⊆ V k := by
    intro j k hjk
    induction k with
    | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk; exact Finset.Subset.refl _
    | succ k ih =>
      rcases Nat.of_le_succ hjk with hle | rfl
      · exact (ih hle).trans (hV_mono_step k)
      · exact Finset.Subset.refl _
  rcases mem_iUnion₂.mp (hcov hx₀) with ⟨z₀, hz₀F, hx₀_z₀⟩
  have hz₀_V0 : z₀ ∈ V 0 := by
    rw [Finset.mem_filter]
    refine ⟨hz₀F, hFS hz₀F, x₀, rfl, ?_⟩
    have h1 : dist x₀ z₀ < r₀ := mem_ball.mp hx₀_z₀
    linarith
  have hV0_pos : 1 ≤ (V 0).card := Finset.card_pos.mpr ⟨z₀, hz₀_V0⟩
  have hgrow : ∀ k, ¬ (S ⊆ ⋃ z ∈ V k, ball z r₀) → (V k).card < (V (k + 1)).card := by
    intro k hnot
    obtain ⟨y, hyS, hynot⟩ := Set.not_subset.mp hnot
    let U₁ : Set E := ⋃ z ∈ V k, ball z r₀
    let U₂ : Set E := ⋃ w ∈ F \ V k, ball w r₀
    have hSU : S ⊆ U₁ ∪ U₂ := fun p hp ↦ by
      rcases mem_iUnion₂.mp (hcov hp) with ⟨z, hzF, hpz⟩
      by_cases hzV : z ∈ V k
      · exact Or.inl (mem_iUnion₂.mpr ⟨z, hzV, hpz⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzF, hzV⟩, hpz⟩)
    have hx₀_U₁ : x₀ ∈ S ∩ U₁ :=
      ⟨hx₀, mem_iUnion₂.mpr ⟨z₀, hV_mono (Nat.zero_le k) hz₀_V0, hx₀_z₀⟩⟩
    have hy_U₂ : y ∈ S ∩ U₂ := ⟨hyS, (hSU hyS).resolve_left hynot⟩
    rcases hS_conn U₁ U₂ (isOpen_biUnion fun _ _ ↦ isOpen_ball)
      (isOpen_biUnion fun _ _ ↦ isOpen_ball) hSU ⟨x₀, hx₀_U₁⟩ ⟨y, hy_U₂⟩ with ⟨p, -, hp₁, hp₂⟩
    rcases mem_iUnion₂.mp hp₁ with ⟨z, hzVk, hpz⟩
    rcases mem_iUnion₂.mp hp₂ with ⟨w, hw_sdiff, hpw⟩
    rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hwF, hwnVk⟩
    have hw_Vk1 : w ∈ V (k + 1) := by
      rw [Finset.mem_filter]
      refine ⟨hwF, hFS hwF, z, (Finset.mem_filter.mp hzVk).2, ?_⟩
      have h1 : dist p z < r₀ := mem_ball.mp hpz
      have h2 : dist p w < r₀ := mem_ball.mp hpw
      linarith [dist_comm z p ▸ dist_triangle z p w]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (hV_mono_step k) |>.mpr ⟨w, hw_Vk1, hwnVk⟩)
  have hcov_VM : S ⊆ ⋃ z ∈ V M, ball z r₀ := by
    by_contra hnotM
    have hcard_ge : ∀ k ≤ M, k + 1 ≤ (V k).card := by
      intro k hkM
      induction k with
      | zero => exact hV0_pos
      | succ k ih =>
        have hnotk : ¬ (S ⊆ ⋃ z ∈ V k, ball z r₀) := fun hsub ↦
          hnotM (hsub.trans (iUnion₂_mono' fun z hz ↦ ⟨z, hV_mono (by omega) hz, Subset.rfl⟩))
        have hlt := hgrow k hnotk
        have hk' := ih (by omega)
        omega
    have h1 := hcard_ge M le_rfl
    have h2 : (V M).card ≤ M := (Finset.card_le_card (hV_sub_F M)).trans hFcard
    omega
  intro x hxS
  rcases mem_iUnion₂.mp (hcov_VM hxS) with ⟨z, hzVM, hxz⟩
  refine ⟨hxS, z, (Finset.mem_filter.mp hzVM).2, ?_⟩
  have h1 : dist x z < r₀ := mem_ball.mp hxz
  rw [dist_comm]; linarith

private lemma dist_le_of_mem_hopReach {E : Type*} [PseudoMetricSpace E] {S : Set E} {η : ℝ}
    {x₀ : E} (hη : 0 ≤ η) : ∀ {k : ℕ} {x : E}, x ∈ hopReach S η x₀ k → dist x₀ x ≤ (k : ℝ) * η
  | 0, _, hx => by rw [show _ = x₀ from hx]; simp
  | k + 1, x, ⟨_, y, hy, hxy⟩ => by
    have ih := dist_le_of_mem_hopReach hη hy
    push_cast
    linarith [dist_triangle x₀ y x]

private lemma abs_sub_le_of_mem_hopReach {E : Type*} [PseudoMetricSpace E] {S : Set E} {η B : ℝ}
    {x₀ : E} {g : E → ℝ} (hx₀ : x₀ ∈ S)
    (hstep : ∀ a ∈ S, ∀ b ∈ S, dist a b < η → |g b - g a| ≤ B) :
    ∀ {k : ℕ} {x : E}, x ∈ hopReach S η x₀ k → |g x - g x₀| ≤ (k : ℝ) * B
  | 0, _, hx => by rw [show _ = x₀ from hx]; simp
  | k + 1, x, ⟨hxS, y, hy, hxy⟩ => by
    have ih := abs_sub_le_of_mem_hopReach hx₀ hstep hy
    have hst := hstep y (hopReach_subset hx₀ k hy) x hxS hxy
    push_cast
    calc |g x - g x₀| = |(g x - g y) + (g y - g x₀)| := by ring_nf
      _ ≤ |g x - g y| + |g y - g x₀| := abs_add_le _ _
      _ ≤ (k + 1 : ℝ) * B := by linarith

/-- Quantitative hop-chain diameter and telescoping bound on a preconnected metric set `S`: if every
`r₀`-separated finite subset of `S` has cardinality at most `M`, then from any `x₀ ∈ S` every
`x ∈ S` has distance at most `(M + 2) * (2 * r₀)` to `x₀`, and any function `g : E → ℝ` varying by
at most `B` across steps of length `< 2 * r₀` in `S` varies by at most `(M + 2) * B` from `x₀`. -/
theorem dist_and_sub_le_of_isPreconnected_sep {E : Type*} [PseudoMetricSpace E] {S : Set E}
    {r₀ : ℝ} {M : ℕ} {x₀ : E} (hS_conn : IsPreconnected S) (hx₀ : x₀ ∈ S) (hr₀ : 0 < r₀)
    (hsep_card : ∀ F : Finset E, (↑F : Set E) ⊆ S →
      (F : Set E).Pairwise (fun a b ↦ r₀ ≤ dist a b) → F.card ≤ M) :
    (∀ x ∈ S, dist x₀ x ≤ ((M + 2 : ℕ) : ℝ) * (2 * r₀)) ∧
      ∀ (g : E → ℝ) (B : ℝ),
        (∀ a ∈ S, ∀ b ∈ S, dist a b < 2 * r₀ → |g b - g a| ≤ B) →
        ∀ x ∈ S, |g x - g x₀| ≤ ((M + 2 : ℕ) : ℝ) * B := by
  have hhop := mem_hopReach_of_isPreconnected hS_conn hx₀ hr₀ hsep_card
  exact ⟨fun x hx ↦ dist_le_of_mem_hopReach (by positivity) (hhop x hx),
    fun _ _ hstep x hx ↦ abs_sub_le_of_mem_hopReach hx₀ hstep (hhop x hx)⟩

end HypersurfaceRigidity
