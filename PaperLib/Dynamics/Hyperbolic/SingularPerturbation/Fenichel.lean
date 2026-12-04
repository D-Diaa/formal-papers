module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.HyperbolicGreen
public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import PaperLib.Dynamics.SingularPerturbation.SlowManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.Basic

/-!
# Banach-Space Hyperbolic Fast Fibers, Smooth Fenichel Slow Manifolds, and Stable Tracking

This module develops vector-valued normally hyperbolic slow manifolds on Banach spaces via the
two-sided hyperbolic Green's contraction (`Dynamics.hyperbolicGreenIntegral`), smooth ($C^k$)
invariant submanifold geometry, and exponential tracking along stable fast fibers:

1. **Banach-space hyperbolic fast fibers (`Dynamics.HasHyperbolicFastSplitting`,
   `Dynamics.existsUnique_vectorSlowManifoldGraph_integral`,
   `Dynamics.vectorSlowManifoldGraph`, `Dynamics.existsUnique_vectorSlowManifoldGraph`)**: for a
   bounded linear operator `A : V →L[ℝ] V` and spectral projection `P : V →L[ℝ] V` carrying
   forward/backward exponential dichotomy bounds with rate `α > 0` and constant `K ≥ 1` on a real
   Banach space `V`, and a coupled slow-fast system `x' = A x + ε • G_fast(y, x)`,
   `y' = ε • F_slow(y, x)` on `V × U`, whenever `2 * K * ε * (L_F + 2 * L_G) < α`, there exists a
   unique `1`-Lipschitz bounded continuous invariant slow manifold graph `h : U →ᵇ V` satisfying
   `‖h y‖ ≤ 2 * K * ε * M_G / α`, `(4 * K * ε * L_G / α)`-Lipschitz regularity, exact flow
   invariance `d/ds h(y(s)) = A(h(y(s))) + ε • G_fast(y(s), h(y(s)))`, and
   `Dynamics.IsLocallyInvariantFor` invariance of `graphManifold h`.
2. **Smooth ($C^k$) Fenichel invariant submanifolds
   (`Dynamics.fderiv_vectorSlowManifoldGraph_apply_slow`,
   `Dynamics.isCkInvariantSubmanifold_vectorSlowManifoldGraph_of_contDiff`,
   `Dynamics.isCkInvariantSubmanifold_slowManifoldGraph_of_contDiff`)**: when `h` is $C^k$
   ($1 \le k$) over a finite-dimensional slow space $U$, global trajectory invariance of `h`
   yields the exact Fréchet invariance PDE
   $D h(y)(\varepsilon F_{\mathrm{slow}}(y, h(y))) = A(h(y)) +
   \varepsilon G_{\mathrm{fast}}(y, h(y))$
   and upgrades $\mathrm{graphSet}(h) \subseteq U \times V$ to a $\dim_{\mathbb{R}} U$-dimensional
   `Dynamics.IsCkInvariantSubmanifold`.
3. **Exponential tracking along stable fast fibers
   (`Dynamics.norm_sub_vectorSlowManifoldGraph_le_of_stable`)**: in the purely stable case
   (`P = ContinuousLinearMap.id ℝ V`, i.e., forward contraction
   `‖exp (t • A) v‖ ≤ K * exp (-α * t) * ‖v‖` for `t ≥ 0`) with slow-independent reduced velocity
   `F_slow (y, x) = F₀ y`, every trajectory `(x, y)` of the coupled fast-time system approaches the
   invariant slow manifold `h(y(t))` exponentially fast:
   `‖x t - h (y t)‖ ≤ K * ‖x 0 - h (y 0)‖ * exp (-(α - K * ε * L_G) * t)`.
4. **Planar saddle-fiber example (`Dynamics.saddleFiber_vectorSlowManifold_witness`)**:
   explicit saddle fast fiber `A(x₁, x₂) = (-x₁, x₂)` on `V = ℝ × ℝ` coupled to a scalar slow
   variable `U = ℝ`, exhibiting simultaneous forward stable and backward unstable Green's
   contraction.

## Main declarations

* `Dynamics.HasHyperbolicFastSplitting`, `Dynamics.hasHyperbolicFastSplitting_id`,
  `Dynamics.hasHyperbolicFastSplitting_zero`.
* `Dynamics.existsUnique_vectorSlowManifoldGraph_integral`, `Dynamics.vectorSlowManifoldGraph`,
  `Dynamics.norm_vectorSlowManifoldGraph_le`, `Dynamics.lipschitzWith_vectorSlowManifoldGraph`,
  `Dynamics.hasDerivAt_vectorSlowManifoldGraph_comp`,
  `Dynamics.existsUnique_vectorSlowManifoldGraph`,
  `Dynamics.isLocallyInvariantFor_graphManifold_vectorSlowManifoldGraph`.
* `Dynamics.fderiv_vectorSlowManifoldGraph_apply_slow`,
  `Dynamics.isCkInvariantSubmanifold_vectorSlowManifoldGraph_of_contDiff`,
  `Dynamics.isCkInvariantSubmanifold_slowManifoldGraph_of_contDiff`.
* `Dynamics.norm_sub_vectorSlowManifoldGraph_le_of_stable`,
  `Dynamics.saddleFiber_vectorSlowManifold_witness`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, 1995, pp. 44–118.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

/-! ### Exponential dichotomy splitting for a Banach-space fast fiber -/

section HyperbolicFastFiber

/-- Exponential dichotomy splitting data `(K, α)` for `(A, P)` on a real normed space `V`:
`1 ≤ K`, `0 < α`, `P` is idempotent (`IsIdempotentElem P`) and commutes with `A` (`Commute A P`),
`‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖` for `t ≥ 0`, and
`‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖` for `t ≤ 0`. -/
structure HasHyperbolicFastSplitting {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A P : V →L[ℝ] V) (K α : ℝ) : Prop where
  /-- Dichotomy constant normalized by `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- Positivity of the exponential dichotomy rate `0 < α`. -/
  α_pos : 0 < α
  /-- Idempotence `P * P = P`. -/
  proj_idem : IsIdempotentElem P
  /-- Commutation `Commute A P`. -/
  comm : Commute A P
  /-- Forward exponential decay on the stable component `P v` for `t ≥ 0`. -/
  stable_bound : ∀ t : ℝ, 0 ≤ t → ∀ v : V,
    ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖
  /-- Backward exponential decay on the unstable component `v - P v` for `t ≤ 0`. -/
  unstable_bound : ∀ t : ℝ, t ≤ 0 → ∀ v : V,
    ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖

/-- Nonnegativity `0 ≤ K` from `Dynamics.HasHyperbolicFastSplitting`. -/
theorem HasHyperbolicFastSplitting.K_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A P : V →L[ℝ] V} {K α : ℝ} (h : HasHyperbolicFastSplitting A P K α) : 0 ≤ K :=
  zero_le_one.trans h.one_le_K

/-- Purely stable linear operator `A` (`P = ContinuousLinearMap.id ℝ V`) satisfies
`Dynamics.HasHyperbolicFastSplitting` whenever `‖exp (t • A) v‖ ≤ K * exp (-α * t) * ‖v‖` for all
`t ≥ 0`, `1 ≤ K`, and `0 < α`. -/
theorem hasHyperbolicFastSplitting_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] V} {K α : ℝ} (hK : 1 ≤ K) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : V,
      ‖NormedSpace.exp (t • A) v‖ ≤ K * Real.exp (-α * t) * ‖v‖) :
    HasHyperbolicFastSplitting A (ContinuousLinearMap.id ℝ V) K α where
  one_le_K := hK
  α_pos := hα
  proj_idem := IsIdempotentElem.one
  comm := Commute.one_right A
  stable_bound t ht v := by simpa using hs t ht v
  unstable_bound t _ v := by
    simp only [ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    positivity

/-- Purely unstable linear operator `A` (`P = 0`) satisfies `Dynamics.HasHyperbolicFastSplitting`
whenever `‖exp (t • A) v‖ ≤ K * exp (α * t) * ‖v‖` for all `t ≤ 0`, `1 ≤ K`, and `0 < α`. -/
theorem hasHyperbolicFastSplitting_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] V} {K α : ℝ} (hK : 1 ≤ K) (hα : 0 < α)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : V,
      ‖NormedSpace.exp (t • A) v‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    HasHyperbolicFastSplitting A 0 K α where
  one_le_K := hK
  α_pos := hα
  proj_idem := IsIdempotentElem.zero
  comm := Commute.zero_right A
  stable_bound t _ v := by
    simp only [zero_apply, map_zero, norm_zero]
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    positivity
  unstable_bound t ht v := by simpa using hu t ht v

end HyperbolicFastFiber

/-! ### Two-sided Lyapunov–Perron contraction for Banach-space fast fibers -/

section VectorSlowManifold

/-- If `F_slow : U × V → U` is `L_F`-Lipschitz, `0 ≤ ε`, and `h : U → V` is `1`-Lipschitz, then
`u ↦ ε • F_slow (u, h u)` is `(ε.toNNReal * L_F)`-Lipschitz. -/
theorem lipschitzWith_vectorSlowGraphField {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    {F_slow : U × V → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) {h : U → V} (hh : LipschitzWith (1 : ℝ≥0) h) :
    LipschitzWith (ε.toNNReal * L_F) (fun u : U ↦ ε • F_slow (u, h u)) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε, NNReal.coe_mul,
    Real.coe_toNNReal ε hε, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hp : dist (u₁, h u₁) (u₂, h u₂) ≤ dist u₁ u₂ := by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨le_rfl, by simpa using hh.dist_le_mul u₁ u₂⟩
  rw [← dist_eq_norm]
  exact (hLF.dist_le_mul (u₁, h u₁) (u₂, h u₂)).trans
    (mul_le_mul_of_nonneg_left hp L_F.coe_nonneg)

private lemma isClosed_lipschitzWith_one_vec {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] :
    IsClosed {h : U →ᵇ V | LipschitzWith (1 : ℝ≥0) h} := by
  have heq : {h : U →ᵇ V | LipschitzWith (1 : ℝ≥0) h} =
      ⋂ (u₁ : U) (u₂ : U), {h : U →ᵇ V | dist (h u₁) (h u₂) ≤ dist u₁ u₂} := by
    ext h
    simp only [Set.mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul, NNReal.coe_one,
      one_mul]
  rw [heq]
  refine isClosed_iInter fun u₁ ↦ isClosed_iInter fun u₂ ↦ ?_
  exact isClosed_le ((BoundedContinuousFunction.lipschitz_eval_const u₁).continuous.dist
    (BoundedContinuousFunction.lipschitz_eval_const u₂).continuous) continuous_const

private lemma gronwallBound_zero_mul_eq_vec (K d t : ℝ) :
    gronwallBound 0 K (K * d) t = d * (Real.exp (K * t) - 1) := by
  by_cases hK : K = 0
  · subst hK
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK]
    have h : K * d / K = d := mul_div_cancel_left₀ d hK
    simp [h]

private lemma hyperbolicGreenIntegral_shift {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A P : V →L[ℝ] V) (g : ℝ → V) (t₀ : ℝ) :
    hyperbolicGreenIntegral A P g t₀ =
      hyperbolicGreenIntegral A P (fun τ ↦ g (t₀ + τ)) 0 := by
  rw [hyperbolicGreenIntegral_def, hyperbolicGreenIntegral_def]
  let e : MeasurableEmbedding (fun τ : ℝ ↦ t₀ + τ) :=
    (Homeomorph.addLeft t₀).measurableEmbedding
  have h1 : (∫ s in Iic t₀, NormedSpace.exp ((t₀ - s) • A) (P (g s))) =
      ∫ τ in Iic (0 : ℝ), NormedSpace.exp ((0 - τ) • A) (P (g (t₀ + τ))) := by
    have hmap := e.setIntegral_map (μ := volume)
      (fun s ↦ NormedSpace.exp ((t₀ - s) • A) (P (g s))) (Iic t₀)
    rw [MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ))
      t₀] at hmap
    have hpre : (fun τ : ℝ ↦ t₀ + τ) ⁻¹' Iic t₀ = Iic (0 : ℝ) := by ext τ; simp
    rw [hpre] at hmap
    refine hmap.trans (setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_)
    have hsub : t₀ - (t₀ + τ) = 0 - τ := by ring
    rw [hsub]
  have h2 : (∫ s in Ioi t₀, NormedSpace.exp ((t₀ - s) • A) (g s - P (g s))) =
      ∫ τ in Ioi (0 : ℝ),
        NormedSpace.exp ((0 - τ) • A) (g (t₀ + τ) - P (g (t₀ + τ))) := by
    have hmap := e.setIntegral_map (μ := volume)
      (fun s ↦ NormedSpace.exp ((t₀ - s) • A) (g s - P (g s))) (Ioi t₀)
    rw [MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ))
      t₀] at hmap
    have hpre : (fun τ : ℝ ↦ t₀ + τ) ⁻¹' Ioi t₀ = Ioi (0 : ℝ) := by ext τ; simp
    rw [hpre] at hmap
    refine hmap.trans (setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_)
    have hsub : t₀ - (t₀ + τ) = 0 - τ := by ring
    rw [hsub]
  rw [h1, h2]

private lemma dist_vecSlowGraphFlow_init_le {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V]
    {F_slow : U × V → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) (u₁ u₂ : U) (s : ℝ) :
    dist (ODE.globalSolution (fun u ↦ ε • F_slow (u, h.1 u))
          (lipschitzWith_vectorSlowGraphField hε hLF h.2) u₁ s)
        (ODE.globalSolution (fun u ↦ ε • F_slow (u, h.1 u))
          (lipschitzWith_vectorSlowGraphField hε hLF h.2) u₂ s) ≤
      dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * |s|) := by
  have h0 := ODE.dist_globalSolution_le (fun u ↦ ε • F_slow (u, h.1 u))
    (lipschitzWith_vectorSlowGraphField hε hLF h.2) u₁ u₂ s
  rwa [NNReal.coe_mul, Real.coe_toNNReal ε hε] at h0

section Construction

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def vecSlowGraphFlow (F_slow : U × V → U) (ε : ℝ) {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) (s : ℝ) : U :=
  ODE.globalSolution (fun u ↦ ε • F_slow (u, h.1 u))
    (lipschitzWith_vectorSlowGraphField hε hLF h.2) u₀ s

omit [NormedSpace ℝ V] in
private lemma dist_vecSlowGraphFlow_graph_le {F_slow : U × V → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h₁ h₂ : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) (s : ℝ) :
    ‖vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ s - vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ s‖ ≤
      dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * |s|) - 1) := by
  rcases le_total 0 s with hs | hs
  · let γ₁ : ℝ → U := fun τ ↦ vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ τ
    let γ₂ : ℝ → U := fun τ ↦ vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ τ
    have hcont : ContinuousOn (fun τ ↦ γ₁ τ - γ₂ τ) (Icc 0 s) :=
      (ODE.continuous_globalSolution_apply _ _ u₀).continuousOn.sub
        (ODE.continuous_globalSolution_apply _ _ u₀).continuousOn
    have hderiv : ∀ τ ∈ Ico 0 s, HasDerivWithinAt (fun τ ↦ γ₁ τ - γ₂ τ)
        (ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ)) - ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ))) (Ici τ) τ := by
      intro τ _
      have hd1 := ODE.hasDerivAt_globalSolution _
        (lipschitzWith_vectorSlowGraphField hε hLF h₁.2) u₀ τ
      have hd2 := ODE.hasDerivAt_globalSolution _
        (lipschitzWith_vectorSlowGraphField hε hLF h₂.2) u₀ τ
      exact (hd1.sub hd2).hasDerivWithinAt
    have hinit : ‖γ₁ 0 - γ₂ 0‖ ≤ 0 := by simp [γ₁, γ₂, vecSlowGraphFlow]
    have hbound : ∀ τ ∈ Ico 0 s,
        ‖ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ)) - ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ))‖ ≤
          (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + (ε * (L_F : ℝ)) * dist h₁.1 h₂.1 := by
      intro τ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε]
      have hlip := hLF.dist_le_mul (γ₁ τ, h₁.1 (γ₁ τ)) (γ₂ τ, h₂.1 (γ₂ τ))
      rw [dist_eq_norm, Prod.dist_eq] at hlip
      have h1 : dist (γ₁ τ) (γ₂ τ) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
        rw [dist_eq_norm]; exact le_add_of_nonneg_right dist_nonneg
      have h2 : dist (h₁.1 (γ₁ τ)) (h₂.1 (γ₂ τ)) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
        calc dist (h₁.1 (γ₁ τ)) (h₂.1 (γ₂ τ))
          _ ≤ dist (h₁.1 (γ₁ τ)) (h₁.1 (γ₂ τ)) + dist (h₁.1 (γ₂ τ)) (h₂.1 (γ₂ τ)) :=
              dist_triangle _ _ _
          _ ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
              gcongr
              · simpa [dist_eq_norm] using h₁.2.dist_le_mul (γ₁ τ) (γ₂ τ)
              · exact BoundedContinuousFunction.dist_coe_le_dist (γ₂ τ)
      calc ε * ‖F_slow (γ₁ τ, h₁.1 (γ₁ τ)) - F_slow (γ₂ τ, h₂.1 (γ₂ τ))‖
        _ ≤ ε * ((L_F : ℝ) * (‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1)) :=
            mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul_of_nonneg_left (max_le h1 h2) L_F.coe_nonneg)) hε
        _ = (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + (ε * (L_F : ℝ)) * dist h₁.1 h₂.1 := by ring
    have hgr :=
      norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s ⟨hs, le_rfl⟩
    dsimp only [γ₁, γ₂] at hgr
    rw [sub_zero, gronwallBound_zero_mul_eq_vec] at hgr
    exact hgr.trans_eq (by rw [abs_of_nonneg hs])
  · let t := -s
    have ht : 0 ≤ t := neg_nonneg.mpr hs
    let γ₁ : ℝ → U := fun τ ↦ vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ (-τ)
    let γ₂ : ℝ → U := fun τ ↦ vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ (-τ)
    have hcont : ContinuousOn (fun τ ↦ γ₁ τ - γ₂ τ) (Icc 0 t) :=
      (((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg).sub
        ((ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_neg)).continuousOn
    have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt (fun τ ↦ γ₁ τ - γ₂ τ)
        (-(ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ))) + ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ))) (Ici τ) τ := by
      intro τ _
      have hmul : HasDerivAt (fun r : ℝ ↦ -r) (-1) τ := (hasDerivAt_id τ).neg
      have hd1 := (ODE.hasDerivAt_globalSolution _
        (lipschitzWith_vectorSlowGraphField hε hLF h₁.2) u₀ (-τ)).scomp τ hmul
      have hd2 := (ODE.hasDerivAt_globalSolution _
        (lipschitzWith_vectorSlowGraphField hε hLF h₂.2) u₀ (-τ)).scomp τ hmul
      simp only [Function.comp_def, neg_one_smul] at hd1 hd2
      refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
      dsimp only [γ₁, γ₂, vecSlowGraphFlow]
      abel
    have hinit : ‖γ₁ 0 - γ₂ 0‖ ≤ 0 := by simp [γ₁, γ₂, vecSlowGraphFlow]
    have hbound : ∀ τ ∈ Ico 0 t,
        ‖-(ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ))) + ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ))‖ ≤
          (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + (ε * (L_F : ℝ)) * dist h₁.1 h₂.1 := by
      intro τ _
      have heq : -(ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ))) + ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ)) =
          ε • (F_slow (γ₂ τ, h₂.1 (γ₂ τ)) - F_slow (γ₁ τ, h₁.1 (γ₁ τ))) := by
        rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hε]
      have hlip := hLF.dist_le_mul (γ₂ τ, h₂.1 (γ₂ τ)) (γ₁ τ, h₁.1 (γ₁ τ))
      rw [dist_eq_norm, Prod.dist_eq] at hlip
      have h1 : dist (γ₂ τ) (γ₁ τ) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
        rw [dist_comm, dist_eq_norm]; exact le_add_of_nonneg_right dist_nonneg
      have h2 : dist (h₂.1 (γ₂ τ)) (h₁.1 (γ₁ τ)) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
        have htri := dist_triangle (h₂.1 (γ₂ τ)) (h₁.1 (γ₂ τ)) (h₁.1 (γ₁ τ))
        have hb1 : dist (h₂.1 (γ₂ τ)) (h₁.1 (γ₂ τ)) ≤ dist h₁.1 h₂.1 := by
          rw [dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist (γ₂ τ)
        have hb2 : dist (h₁.1 (γ₂ τ)) (h₁.1 (γ₁ τ)) ≤ ‖γ₁ τ - γ₂ τ‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using h₁.2.dist_le_mul (γ₂ τ) (γ₁ τ)
        linarith
      calc ε * ‖F_slow (γ₂ τ, h₂.1 (γ₂ τ)) - F_slow (γ₁ τ, h₁.1 (γ₁ τ))‖
        _ ≤ ε * ((L_F : ℝ) * (‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1)) :=
            mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul_of_nonneg_left (max_le h1 h2) L_F.coe_nonneg)) hε
        _ = (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + (ε * (L_F : ℝ)) * dist h₁.1 h₂.1 := by ring
    have hgr :=
      norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound t ⟨ht, le_rfl⟩
    dsimp only [γ₁, γ₂, t] at hgr
    rwa [neg_neg, sub_zero, gronwallBound_zero_mul_eq_vec,
      show -s = |s| from (abs_of_nonpos hs).symm] at hgr

private noncomputable def vectorSlowManifoldOpFun (A P : V →L[ℝ] V)
    (F_slow : U × V → U) (G_fast : U × V → V) (ε : ℝ) {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) : V :=
  hyperbolicGreenIntegral A P
    (fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
      h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))) 0

private lemma norm_vectorSlowManifoldOpFun_le {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    {F_slow : U × V → U} {G_fast : U × V → V} {ε M_G : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) :
    ‖vectorSlowManifoldOpFun A P F_slow G_fast ε hε hLF h u₀‖ ≤ 2 * K * ε * M_G / α := by
  have hgM : ∀ s : ℝ,
      ‖ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
        h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))‖ ≤
        (ε * M_G) * Real.exp (0 * |s|) := fun s ↦ by
    rw [zero_mul, Real.exp_zero, mul_one, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hMG _) hε
  have h0 := norm_hyperbolicGreenIntegral_le hsplit.K_nonneg hsplit.stable_bound
    hsplit.unstable_bound le_rfl hsplit.α_pos hgM 0
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero] at h0
  exact h0.trans_eq (by ring)

section BanachCodomain

variable [CompleteSpace V]

private lemma lipschitzWith_vectorSlowManifoldOpFun {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    {F_slow : U × V → U} {G_fast : U × V → V} {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) :
    LipschitzWith ((4 * K * ε * (L_G : ℝ) / α).toNNReal)
      (vectorSlowManifoldOpFun A P F_slow G_fast ε hε hLF h) := by
  have hK := hsplit.K_nonneg
  have hK1 := hsplit.one_le_K
  have hα := hsplit.α_pos
  have hη : 0 ≤ ε * (L_F : ℝ) := mul_nonneg hε L_F.coe_nonneg
  have hη_half : ε * (L_F : ℝ) ≤ α / 2 := by
    have h1 : 2 * (ε * (L_F : ℝ)) ≤ 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) := by
      nlinarith [mul_nonneg hε L_F.coe_nonneg, mul_nonneg hε L_G.coe_nonneg]
    linarith
  have hηα : ε * (L_F : ℝ) < α := hη_half.trans_lt (half_lt_self hα)
  have hMG0 : 0 ≤ M_G := (norm_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  have hcoeff : 2 * K * ε * (L_G : ℝ) / (α - ε * (L_F : ℝ)) ≤ 4 * K * ε * (L_G : ℝ) / α := by
    have hhalf : α / 2 ≤ α - ε * (L_F : ℝ) := by linarith
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf).trans_eq ?_
    ring
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  let g₁ : ℝ → V := fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₁ s,
    h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₁ s))
  let g₂ : ℝ → V := fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₂ s,
    h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₂ s))
  have hg_cont (u₀ : U) : Continuous (fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
      h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))) :=
    continuous_const.smul (hLG.continuous.comp ((ODE.continuous_globalSolution_apply _ _ u₀).prodMk
      (h.1.continuous.comp (ODE.continuous_globalSolution_apply _ _ u₀))))
  have hg_bd (u₀ : U) : ∀ s : ℝ,
      ‖ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
        h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))‖ ≤
        (ε * M_G) * Real.exp ((ε * (L_F : ℝ)) * |s|) := fun s ↦ by
    rw [norm_smul, Real.norm_of_nonneg hε]
    calc ε * ‖G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
            h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))‖
        ≤ ε * M_G := mul_le_mul_of_nonneg_left (hMG _) hε
      _ = (ε * M_G) * 1 := (mul_one _).symm
      _ ≤ (ε * M_G) * Real.exp ((ε * (L_F : ℝ)) * |s|) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
  have hsub := hyperbolicGreenIntegral_sub hK hsplit.stable_bound hsplit.unstable_bound hη hηα
    (hg_cont u₁) (hg_bd u₁) (hg_cont u₂) (hg_bd u₂) 0
  change ‖hyperbolicGreenIntegral A P g₁ 0 - hyperbolicGreenIntegral A P g₂ 0‖ ≤ _
  rw [← hsub]
  have hg_diff : ∀ s : ℝ, ‖(g₁ - g₂) s‖ ≤
      (ε * (L_G : ℝ) * dist u₁ u₂) * Real.exp ((ε * (L_F : ℝ)) * |s|) := fun s ↦ by
    dsimp only [Pi.sub_apply, g₁, g₂]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε]
    let p₁ := vecSlowGraphFlow F_slow ε hε hLF h u₁ s
    let p₂ := vecSlowGraphFlow F_slow ε hε hLF h u₂ s
    have hp1 : dist p₁ p₂ ≤ dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * |s|) :=
      dist_vecSlowGraphFlow_init_le hε hLF h u₁ u₂ s
    have hp2' : dist (h.1 p₁) (h.1 p₂) ≤ dist p₁ p₂ := by simpa using h.2.dist_le_mul p₁ p₂
    have hp_max : dist (p₁, h.1 p₁) (p₂, h.1 p₂) ≤
        dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * |s|) :=
      max_le hp1 (hp2'.trans hp1)
    have hG : ‖G_fast (p₁, h.1 p₁) - G_fast (p₂, h.1 p₂)‖ ≤
        (L_G : ℝ) * (dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * |s|)) := by
      rw [← dist_eq_norm]
      exact (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_max L_G.coe_nonneg)
    exact (mul_le_mul_of_nonneg_left hG hε).trans_eq (by ring)
  have hnorm := norm_hyperbolicGreenIntegral_le hK hsplit.stable_bound hsplit.unstable_bound
    hη hηα hg_diff 0
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at hnorm
  calc ‖hyperbolicGreenIntegral A P (g₁ - g₂) 0‖
    _ ≤ 2 * K * (ε * (L_G : ℝ) * dist u₁ u₂) / (α - ε * (L_F : ℝ)) := hnorm
    _ = (2 * K * ε * (L_G : ℝ) / (α - ε * (L_F : ℝ))) * dist u₁ u₂ := by ring
    _ ≤ (4 * K * ε * (L_G : ℝ) / α) * dist u₁ u₂ :=
        mul_le_mul_of_nonneg_right hcoeff dist_nonneg

private noncomputable def vectorSlowManifoldOp {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) :
    {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h} :=
  have hK := hsplit.K_nonneg
  have hα := hsplit.α_pos
  have hlip := lipschitzWith_vectorSlowManifoldOpFun hsplit hε hLF hMG hLG hsmall h
  have hle1 : (4 * K * ε * (L_G : ℝ) / α).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one, div_le_one hα]
    have h1 : 4 * K * ε * (L_G : ℝ) ≤ 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) := by
      have hLF_nonneg : 0 ≤ K * ε * (L_F : ℝ) := mul_nonneg (mul_nonneg hK hε) L_F.coe_nonneg
      linarith
    linarith
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (vectorSlowManifoldOpFun A P F_slow G_fast ε hε hLF h) hlip.continuous
      (2 * K * ε * M_G / α) (norm_vectorSlowManifoldOpFun_le hsplit hε hLF hMG h),
    hlip.weaken hle1⟩

private lemma contractingWith_vectorSlowManifoldOp {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    {F_slow : U × V → U} {G_fast : U × V → V} {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    ContractingWith ((4 * K * ε * (L_G : ℝ) / α).toNNReal)
      (vectorSlowManifoldOp hsplit F_slow G_fast hε hLF hMG hLG hsmall) := by
  have hK := hsplit.K_nonneg
  have hK1 := hsplit.one_le_K
  have hα := hsplit.α_pos
  have hlt1 : (4 * K * ε * (L_G : ℝ) / α).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one, div_lt_one hα]
    have h1 : 4 * K * ε * (L_G : ℝ) ≤ 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) := by
      have hLF_nonneg : 0 ≤ K * ε * (L_F : ℝ) := mul_nonneg (mul_nonneg hK hε) L_F.coe_nonneg
      linarith
    linarith
  refine ⟨hlt1, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq,
    BoundedContinuousFunction.dist_le (by positivity)]
  intro u₀
  have hη : 0 ≤ ε * (L_F : ℝ) := mul_nonneg hε L_F.coe_nonneg
  have hη_half : ε * (L_F : ℝ) ≤ α / 2 := by
    have h1 : 2 * (ε * (L_F : ℝ)) ≤ 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) := by
      nlinarith [mul_nonneg hε L_F.coe_nonneg, mul_nonneg hε L_G.coe_nonneg]
    linarith
  have hηα : ε * (L_F : ℝ) < α := hη_half.trans_lt (half_lt_self hα)
  have hMG0 : 0 ≤ M_G := (norm_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  let g₁ : ℝ → V := fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ s,
    h₁.1 (vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ s))
  let g₂ : ℝ → V := fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ s,
    h₂.1 (vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ s))
  have hg_cont (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) :
      Continuous (fun s ↦ ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
        h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))) :=
    continuous_const.smul (hLG.continuous.comp ((ODE.continuous_globalSolution_apply _ _ u₀).prodMk
      (h.1.continuous.comp (ODE.continuous_globalSolution_apply _ _ u₀))))
  have hg_bd (h : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h}) : ∀ s : ℝ,
      ‖ε • G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
        h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))‖ ≤
        (ε * M_G) * Real.exp ((ε * (L_F : ℝ)) * |s|) := fun s ↦ by
    rw [norm_smul, Real.norm_of_nonneg hε]
    calc ε * ‖G_fast (vecSlowGraphFlow F_slow ε hε hLF h u₀ s,
            h.1 (vecSlowGraphFlow F_slow ε hε hLF h u₀ s))‖
        ≤ ε * M_G := mul_le_mul_of_nonneg_left (hMG _) hε
      _ = (ε * M_G) * 1 := (mul_one _).symm
      _ ≤ (ε * M_G) * Real.exp ((ε * (L_F : ℝ)) * |s|) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
  have hsub := hyperbolicGreenIntegral_sub hK hsplit.stable_bound hsplit.unstable_bound hη hηα
    (hg_cont h₁) (hg_bd h₁) (hg_cont h₂) (hg_bd h₂) 0
  rw [dist_eq_norm]
  change ‖hyperbolicGreenIntegral A P g₁ 0 - hyperbolicGreenIntegral A P g₂ 0‖ ≤ _
  rw [← hsub]
  have hg_diff : ∀ s : ℝ, ‖(g₁ - g₂) s‖ ≤
      (ε * (L_G : ℝ) * dist h₁.1 h₂.1) * Real.exp ((ε * (L_F : ℝ)) * |s|) := fun s ↦ by
    dsimp only [Pi.sub_apply, g₁, g₂]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε]
    let p₁ := vecSlowGraphFlow F_slow ε hε hLF h₁ u₀ s
    let p₂ := vecSlowGraphFlow F_slow ε hε hLF h₂ u₀ s
    have hp1_sub : ‖p₁ - p₂‖ ≤ dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * |s|) - 1) :=
      dist_vecSlowGraphFlow_graph_le hε hLF h₁ h₂ u₀ s
    have hp1 : dist p₁ p₂ ≤ dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * |s|) := by
      rw [dist_eq_norm]
      linarith [dist_nonneg (x := h₁.1) (y := h₂.1)]
    have hp2 : dist (h₁.1 p₁) (h₂.1 p₂) ≤
        dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * |s|) := by
      calc dist (h₁.1 p₁) (h₂.1 p₂)
        _ ≤ dist (h₁.1 p₁) (h₁.1 p₂) + dist (h₁.1 p₂) (h₂.1 p₂) := dist_triangle _ _ _
        _ ≤ ‖p₁ - p₂‖ + dist h₁.1 h₂.1 :=
            add_le_add (by simpa [dist_eq_norm] using h₁.2.dist_le_mul p₁ p₂)
              (BoundedContinuousFunction.dist_coe_le_dist p₂)
        _ ≤ dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * |s|) - 1) + dist h₁.1 h₂.1 :=
            add_le_add hp1_sub le_rfl
        _ = dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * |s|) := by ring
    have hp_max : dist (p₁, h₁.1 p₁) (p₂, h₂.1 p₂) ≤
        dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * |s|) :=
      max_le hp1 hp2
    have hG : ‖G_fast (p₁, h₁.1 p₁) - G_fast (p₂, h₂.1 p₂)‖ ≤
        (L_G : ℝ) * (dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * |s|)) := by
      rw [← dist_eq_norm]
      exact (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_max L_G.coe_nonneg)
    exact (mul_le_mul_of_nonneg_left hG hε).trans_eq (by ring)
  have hnorm := norm_hyperbolicGreenIntegral_le hK hsplit.stable_bound hsplit.unstable_bound
    hη hηα hg_diff 0
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at hnorm
  have hhalf : α / 2 ≤ α - ε * (L_F : ℝ) := by linarith
  have hcoeff : 2 * K * ε * (L_G : ℝ) / (α - ε * (L_F : ℝ)) ≤ 4 * K * ε * (L_G : ℝ) / α :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf).trans_eq (by ring)
  calc ‖hyperbolicGreenIntegral A P (g₁ - g₂) 0‖
    _ ≤ 2 * K * (ε * (L_G : ℝ) * dist h₁.1 h₂.1) / (α - ε * (L_F : ℝ)) := hnorm
    _ = (2 * K * ε * (L_G : ℝ) / (α - ε * (L_F : ℝ))) * dist h₁ h₂ := by
        rw [Subtype.dist_eq]; ring
    _ ≤ (4 * K * ε * (L_G : ℝ) / α) * dist h₁ h₂ :=
        mul_le_mul_of_nonneg_right hcoeff dist_nonneg

/-- Existence and uniqueness of the globally `1`-Lipschitz bounded continuous solution to the
two-sided hyperbolic Green's integral fixed-point equation under
`2 * K * ε * (L_F + 2 * L_G) < α`. -/
theorem existsUnique_vectorSlowManifoldGraph_integral {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    ∃! h : U →ᵇ V, ∃ hh : LipschitzWith (1 : ℝ≥0) h,
      ∀ u₀ : U, h u₀ = hyperbolicGreenIntegral A P
        (fun s ↦ ε • G_fast
          (ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
              (lipschitzWith_vectorSlowGraphField hε hLF hh) u₀ s,
            h (ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
              (lipschitzWith_vectorSlowGraphField hε hLF hh) u₀ s))) 0 := by
  have : CompleteSpace {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h} :=
    isClosed_lipschitzWith_one_vec.completeSpace_coe
  have : Nonempty {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h} :=
    ⟨⟨0, (LipschitzWith.const 0).weaken zero_le_one⟩⟩
  let hcontr := contractingWith_vectorSlowManifoldOp hsplit hε hLF hMG hLG hsmall
  let fp := hcontr.fixedPoint _
  refine ⟨fp.1, ⟨fp.2, fun u₀ ↦ ?_⟩, ?_⟩
  · have hfix := congrArg (fun x : {h : U →ᵇ V // LipschitzWith (1 : ℝ≥0) h} ↦ x.1 u₀)
      hcontr.fixedPoint_isFixedPt
    exact hfix.symm
  · rintro h' ⟨hh', heq'⟩
    have hfix' : vectorSlowManifoldOp hsplit F_slow G_fast hε hLF hMG hLG hsmall ⟨h', hh'⟩ =
        ⟨h', hh'⟩ := by
      ext u₀
      exact (heq' u₀).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hfix')

/-- The canonical invariant slow-manifold graph `h : U →ᵇ V` for a Banach-space hyperbolic fast
fiber `(A, P)` under `2 * K * ε * (L_F + 2 * L_G) < α`. -/
noncomputable def vectorSlowManifoldGraph {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) : U →ᵇ V :=
  (existsUnique_vectorSlowManifoldGraph_integral hsplit F_slow G_fast hε hLF hMG hLG hsmall).choose

/-- `Dynamics.vectorSlowManifoldGraph` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_vectorSlowManifoldGraph {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    LipschitzWith (1 : ℝ≥0)
      (vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall) :=
  (existsUnique_vectorSlowManifoldGraph_integral
    hsplit F_slow G_fast hε hLF hMG hLG hsmall).choose_spec.1.1

/-- `Dynamics.vectorSlowManifoldGraph` satisfies the two-sided hyperbolic Green's integral
fixed-point equation at every slow point `u₀ : U`. -/
theorem vectorSlowManifoldGraph_eq_integral {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) (u₀ : U) :
    let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
    let hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
    let Φ := ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
      (lipschitzWith_vectorSlowGraphField hε hLF hh)
    h u₀ = hyperbolicGreenIntegral A P (fun s ↦ ε • G_fast (Φ u₀ s, h (Φ u₀ s))) 0 :=
  (existsUnique_vectorSlowManifoldGraph_integral
    hsplit F_slow G_fast hε hLF hMG hLG hsmall).choose_spec.1.2 u₀

/-- `O(ε)` sup-norm bound on `Dynamics.vectorSlowManifoldGraph`:
`‖h‖ ≤ 2 * K * ε * M_G / α`. -/
theorem norm_vectorSlowManifoldGraph_le {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    ‖vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall‖ ≤
      2 * K * ε * M_G / α := by
  have hK := hsplit.K_nonneg
  have hα := hsplit.α_pos
  have hMG0 : 0 ≤ M_G := (norm_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun u₀ ↦ ?_
  let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  rw [vectorSlowManifoldGraph_eq_integral hsplit F_slow G_fast hε hLF hMG hLG hsmall u₀]
  exact norm_vectorSlowManifoldOpFun_le hsplit hε hLF hMG ⟨h, hh⟩ u₀

/-- Pointwise `O(ε)` norm bound on `Dynamics.vectorSlowManifoldGraph`:
`‖h u‖ ≤ 2 * K * ε * M_G / α`. -/
theorem norm_vectorSlowManifoldGraph_apply_le {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) (u : U) :
    ‖vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall u‖ ≤
      2 * K * ε * M_G / α :=
  ((vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall).norm_coe_le_norm u).trans
    (norm_vectorSlowManifoldGraph_le hsplit F_slow G_fast hε hLF hMG hLG hsmall)

/-- `O(ε)` Lipschitz regularity of `Dynamics.vectorSlowManifoldGraph`:
`h` is `(4 * K * ε * L_G / α)`-Lipschitz. -/
theorem lipschitzWith_vectorSlowManifoldGraph {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    LipschitzWith ((4 * K * ε * (L_G : ℝ) / α).toNNReal)
      (vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall) := by
  let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  have hfun : (h : U → V) = vectorSlowManifoldOpFun A P F_slow G_fast ε hε hLF ⟨h, hh⟩ := by
    ext u₀
    exact vectorSlowManifoldGraph_eq_integral hsplit F_slow G_fast hε hLF hMG hLG hsmall u₀
  rw [hfun]
  exact lipschitzWith_vectorSlowManifoldOpFun hsplit hε hLF hMG hLG hsmall ⟨h, hh⟩

/-- **Exact flow invariance of `Dynamics.vectorSlowManifoldGraph`**: for every global solution
`u : ℝ → U` of the reduced slow equation `u'(s) = ε • F_slow (u s, h (u s))`, the lifted fast
trajectory `s ↦ h (u s)` solves `d/ds h(u(s)) = A (h (u s)) + ε • G_fast (u s, h (u s))` on `ℝ`. -/
theorem hasDerivAt_vectorSlowManifoldGraph_comp {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    {u : ℝ → U}
    (hu : ∀ s : ℝ, HasDerivAt u
      (ε • F_slow (u s, vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall (u s)))
      s)
    (s : ℝ) :
    let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
    HasDerivAt (fun τ ↦ h (u τ)) (A (h (u s)) + ε • G_fast (u s, h (u s))) s := by
  intro h
  have hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  let v_h : U → U := fun x ↦ ε • F_slow (x, h x)
  have hv_h := lipschitzWith_vectorSlowGraphField hε hLF hh
  have hflow : ∀ s₀ τ : ℝ, ODE.globalSolution v_h hv_h (u s₀) τ = u (s₀ + τ) := by
    intro s₀ τ
    have hγ : ∀ r : ℝ, HasDerivAt (fun r' ↦ u (s₀ + r')) (v_h (u (s₀ + r))) r := fun r ↦ by
      simpa [Function.comp_def] using (hu (s₀ + r)).scomp r ((hasDerivAt_id r).const_add s₀)
    have heq := ODE.eq_globalSolution v_h hv_h hγ
    simpa only [add_zero] using (congrFun heq τ).symm
  let g : ℝ → V := fun σ ↦ ε • G_fast (u σ, h (u σ))
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hg_cont : Continuous g :=
    continuous_const.smul (hLG.continuous.comp (hu_cont.prodMk (h.continuous.comp hu_cont)))
  have hg_bd : ∀ σ : ℝ, ‖g σ‖ ≤ (ε * M_G) * Real.exp (0 * |σ|) := fun σ ↦ by
    rw [zero_mul, Real.exp_zero, mul_one, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hMG _) hε
  have hrep : ∀ s₀ : ℝ, h (u s₀) = hyperbolicGreenIntegral A P g s₀ := by
    intro s₀
    have hint_eq := vectorSlowManifoldGraph_eq_integral hsplit F_slow G_fast hε hLF hMG hLG hsmall
      (u s₀)
    dsimp only at hint_eq
    rw [hint_eq, hyperbolicGreenIntegral_shift A P g s₀]
    congr 1
    ext τ
    dsimp only [g]
    rw [hflow s₀ τ]
  have hderiv := hasDerivAt_hyperbolicGreenIntegral hsplit.K_nonneg hsplit.stable_bound
    hsplit.unstable_bound le_rfl hsplit.α_pos hg_cont hg_bd s
  rw [← hrep s] at hderiv
  exact hderiv.congr_of_eventuallyEq (.of_forall hrep)

/-- **Dynamical uniqueness**: any `1`-Lipschitz bounded continuous graph `h_tilde : U →ᵇ V` whose
graph is invariant along global solutions of `u'(s) = ε • F_slow (u s, h_tilde (u s))` coincides
with `Dynamics.vectorSlowManifoldGraph`. -/
theorem vectorSlowManifoldGraph_eq_of_hasDerivAt {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    {h_tilde : U →ᵇ V} (hh_lip : LipschitzWith (1 : ℝ≥0) h_tilde)
    (hinv : ∀ u : ℝ → U, (∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h_tilde (u s))) s) →
      ∀ s : ℝ, HasDerivAt (fun τ ↦ h_tilde (u τ))
        (A (h_tilde (u s)) + ε • G_fast (u s, h_tilde (u s))) s) :
    h_tilde = vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall := by
  refine (existsUnique_vectorSlowManifoldGraph_integral
    hsplit F_slow G_fast hε hLF hMG hLG hsmall).choose_spec.2 h_tilde ⟨hh_lip, fun u₀ ↦ ?_⟩
  let Φ : ℝ → U := ODE.globalSolution (fun u ↦ ε • F_slow (u, h_tilde u))
    (lipschitzWith_vectorSlowGraphField hε hLF hh_lip) u₀
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (ε • F_slow (Φ s, h_tilde (Φ s))) s :=
    fun s ↦ ODE.hasDerivAt_globalSolution _ _ u₀ s
  have hΦ_cont : Continuous Φ := ODE.continuous_globalSolution_apply _ _ u₀
  let v_curve : ExpWeightedMap 0 V := ExpWeightedMap.mkOfBound (fun s ↦ h_tilde (Φ s))
    (h_tilde.continuous.comp hΦ_cont) ‖h_tilde‖
    (fun s ↦ by rw [neg_zero, zero_mul, Real.exp_zero, one_mul]; exact h_tilde.norm_coe_le_norm _)
  let g_curve : ExpWeightedMap 0 V := ExpWeightedMap.mkOfBound
    (fun s ↦ ε • G_fast (Φ s, h_tilde (Φ s)))
    (continuous_const.smul (hLG.continuous.comp (hΦ_cont.prodMk (h_tilde.continuous.comp hΦ_cont))))
    (ε * M_G)
    (fun s ↦ by
      rw [neg_zero, zero_mul, Real.exp_zero, one_mul, norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (hMG _) hε)
  have hv_ode : ∀ s : ℝ, HasDerivAt v_curve (A (v_curve s) + g_curve s) s :=
    fun s ↦ hinv Φ hΦ_deriv s
  have heq := (eq_hyperbolicGreenCLM_iff A P hsplit.K_nonneg hsplit.stable_bound
    hsplit.unstable_bound hsplit.comm le_rfl hsplit.α_pos g_curve v_curve).mp hv_ode
  have heval := congrArg (fun f : ExpWeightedMap 0 V ↦ f 0) heq
  change h_tilde (Φ 0) = hyperbolicGreenIntegral A P (fun s ↦ g_curve s) 0 at heval
  simpa [Φ, ODE.globalSolution_zero, g_curve] using heval

/-- **Existence and uniqueness** of the globally `1`-Lipschitz bounded invariant slow manifold
graph for a Banach-space hyperbolic fast fiber under `2 * K * ε * (L_F + 2 * L_G) < α`. -/
theorem existsUnique_vectorSlowManifoldGraph {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    ∃! h : U →ᵇ V, LipschitzWith (1 : ℝ≥0) h ∧
      ∀ (u : ℝ → U), (∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h (u s))) s) →
        ∀ s : ℝ, HasDerivAt (fun τ ↦ h (u τ)) (A (h (u s)) + ε • G_fast (u s, h (u s))) s :=
  ⟨vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall,
    ⟨lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall,
      fun _ hu s ↦
        hasDerivAt_vectorSlowManifoldGraph_comp hsplit F_slow G_fast hε hLF hMG hLG hsmall hu s⟩,
    fun _ ⟨hlip, hinv⟩ ↦
      vectorSlowManifoldGraph_eq_of_hasDerivAt hsplit F_slow G_fast hε hLF hMG hLG hsmall
        hlip hinv⟩

/-- Bridge to `Dynamics.IsLocallyInvariantFor`: the graph `graphManifold h` of
`Dynamics.vectorSlowManifoldGraph` is globally and locally invariant for the coupled fast-time
vector field `(x, y) ↦ (A x + ε • G_fast (y, x), ε • F_slow (y, x))` on `V × U`. -/
theorem isLocallyInvariantFor_graphManifold_vectorSlowManifoldGraph
    {A P : V →L[ℝ] V} {K α : ℝ} (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α) :
    IsLocallyInvariantFor
      (fun p : V × U ↦ (A p.1 + ε • G_fast (p.2, p.1), ε • F_slow (p.2, p.1)))
      (graphManifold (vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall)) := by
  let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  let F_tot : V × U → V × U := fun p ↦ (A p.1 + ε • G_fast (p.2, p.1), ε • F_slow (p.2, p.1))
  have hF_lip : LipschitzWith (‖A‖₊ + ε.toNNReal * L_G + ε.toNNReal * L_F) F_tot := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    have hswap : dist (p₁.2, p₁.1) (p₂.2, p₂.1) = dist p₁ p₂ := by
      simp [Prod.dist_eq, max_comm]
    have h1 : dist (A p₁.1 + ε • G_fast (p₁.2, p₁.1))
        (A p₂.1 + ε • G_fast (p₂.2, p₂.1)) ≤ (‖A‖ + ε * (L_G : ℝ)) * dist p₁ p₂ := by
      rw [dist_eq_norm, add_sub_add_comm, ← map_sub, ← smul_sub]
      have hG0 : dist (G_fast (p₁.2, p₁.1)) (G_fast (p₂.2, p₂.1)) ≤ (L_G : ℝ) * dist p₁ p₂ := by
        simpa [hswap] using hLG.dist_le_mul (p₁.2, p₁.1) (p₂.2, p₂.1)
      rw [dist_eq_norm] at hG0
      have hA0 : ‖A (p₁.1 - p₂.1)‖ ≤ ‖A‖ * dist p₁ p₂ :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact le_max_left _ _) (norm_nonneg A))
      calc ‖A (p₁.1 - p₂.1) + ε • (G_fast (p₁.2, p₁.1) - G_fast (p₂.2, p₂.1))‖
        _ ≤ ‖A (p₁.1 - p₂.1)‖ + ‖ε • (G_fast (p₁.2, p₁.1) - G_fast (p₂.2, p₂.1))‖ :=
            norm_add_le _ _
        _ ≤ ‖A‖ * dist p₁ p₂ + ε * ((L_G : ℝ) * dist p₁ p₂) := by
            rw [norm_smul, Real.norm_of_nonneg hε]
            exact add_le_add hA0 (mul_le_mul_of_nonneg_left hG0 hε)
        _ = (‖A‖ + ε * (L_G : ℝ)) * dist p₁ p₂ := by ring
    have h2 : dist (ε • F_slow (p₁.2, p₁.1)) (ε • F_slow (p₂.2, p₂.1)) ≤
        (ε * (L_F : ℝ)) * dist p₁ p₂ := by
      have hF0 : dist (F_slow (p₁.2, p₁.1)) (F_slow (p₂.2, p₂.1)) ≤ (L_F : ℝ) * dist p₁ p₂ := by
        simpa [hswap] using hLF.dist_le_mul (p₁.2, p₁.1) (p₂.2, p₂.1)
      rw [dist_eq_norm] at hF0
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left hF0 hε).trans_eq (by ring)
    push_cast
    rw [Real.coe_toNNReal ε hε]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hε, L_F.coe_nonneg]) dist_nonneg),
      h2.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [norm_nonneg A, hε, L_G.coe_nonneg]) dist_nonneg)⟩
  refine isLocallyInvariantFor_of_global fun γ hγ h0 t ↦ ?_
  rw [mem_graphManifold_iff] at h0 ⊢
  have hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  let u_red : ℝ → U := ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
    (lipschitzWith_vectorSlowGraphField hε hLF hh) (γ 0).2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u_red (ε • F_slow (u_red s, h (u_red s))) s :=
    fun s ↦ ODE.hasDerivAt_globalSolution _ _ (γ 0).2 s
  have hx_deriv := hasDerivAt_vectorSlowManifoldGraph_comp hsplit F_slow G_fast hε hLF hMG hLG
    hsmall hu_deriv
  let γ_lift : ℝ → V × U := fun s ↦ (h (u_red s), u_red s)
  have hγ_lift : ∀ s : ℝ, HasDerivAt γ_lift (F_tot (γ_lift s)) s :=
    fun s ↦ (hx_deriv s).prodMk (hu_deriv s)
  have heq : γ = γ_lift := by
    have h1 := ODE.eq_globalSolution F_tot hF_lip hγ
    have h2 := ODE.eq_globalSolution F_tot hF_lip hγ_lift
    have h0_eq : γ 0 = γ_lift 0 := by
      apply Prod.ext
      · dsimp [γ_lift, u_red]; rw [ODE.globalSolution_zero]; exact h0
      · dsimp [γ_lift, u_red]; rw [ODE.globalSolution_zero]
    rw [h1, h2, h0_eq]
  rw [heq]

end BanachCodomain

end Construction

end VectorSlowManifold

/-! ### Smooth ($C^k$) Fenichel invariant submanifolds and Fréchet invariance PDE -/

section SmoothInvariantSubmanifold

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Fréchet invariance PDE**: when `h = vectorSlowManifoldGraph ...` is differentiable at `y : U`,
its Fréchet derivative satisfies the exact invariance PDE
`fderiv ℝ h y (ε • F_slow (y, h y)) = A (h y) + ε • G_fast (y, h y)`. -/
theorem fderiv_vectorSlowManifoldGraph_apply_slow {A P : V →L[ℝ] V} {K α : ℝ}
    (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    {y : U}
    (hdiff : DifferentiableAt ℝ
      (vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall) y) :
    let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
    fderiv ℝ h y (ε • F_slow (y, h y)) = A (h y) + ε • G_fast (y, h y) := by
  intro h
  have hh := lipschitzWith_one_vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
  let u : ℝ → U := ODE.globalSolution (fun z ↦ ε • F_slow (z, h z))
    (lipschitzWith_vectorSlowGraphField hε hLF hh) y
  have hu0 : u 0 = y := ODE.globalSolution_zero _ _ y
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h (u s))) s :=
    fun s ↦ ODE.hasDerivAt_globalSolution _ _ y s
  have hd_flow := hasDerivAt_vectorSlowManifoldGraph_comp hsplit F_slow G_fast hε hLF hMG hLG
    hsmall hu_deriv 0
  rw [hu0] at hd_flow
  have hu0_deriv : HasDerivAt u (ε • F_slow (y, h y)) 0 := by simpa [hu0] using hu_deriv 0
  have hd_chain : HasDerivAt (fun τ ↦ h (u τ)) (fderiv ℝ h y (ε • F_slow (y, h y))) 0 := by
    have hf : HasFDerivAt (h : U → V) (fderiv ℝ (h : U → V) y) (u 0) := by
      rw [hu0]; exact hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hu0_deriv
  exact hd_chain.unique hd_flow

/-- **Smooth ($C^k$) Fenichel invariant submanifold** (vector fast fiber): over a
finite-dimensional slow space `U`, if `h = vectorSlowManifoldGraph ...` is $C^k$ ($1 \le k$), then
`graphSet h ⊆ U × V` is a `(finrank ℝ U)`-dimensional `IsCkInvariantSubmanifold` for the coupled
fast-time vector field `(y, x) ↦ (ε • F_slow (y, x), A x + ε • G_fast (y, x))`. -/
theorem isCkInvariantSubmanifold_vectorSlowManifoldGraph_of_contDiff
    [FiniteDimensional ℝ U] {k : ℕ∞} (hk : 1 ≤ k)
    {A P : V →L[ℝ] V} {K α : ℝ} (hsplit : HasHyperbolicFastSplitting A P K α)
    (F_slow : U × V → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    (hsmooth : ContDiff ℝ k
      (vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall : U → V)) :
    let h := vectorSlowManifoldGraph hsplit F_slow G_fast hε hLF hMG hLG hsmall
    IsCkInvariantSubmanifold k Set.univ (graphSet (h : U → V)) (Module.finrank ℝ U)
      (fun p : U × V ↦ (ε • F_slow p, A p.2 + ε • G_fast p)) := by
  intro h
  rw [isCkInvariantSubmanifold_graphSet_iff hk hsmooth]
  intro y
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast (show k ≠ 0 from (lt_of_lt_of_le (by norm_num) hk).ne')
  exact (fderiv_vectorSlowManifoldGraph_apply_slow hsplit F_slow G_fast hε hLF hMG hLG hsmall
    (hsmooth.contDiffAt.differentiableAt hk0)).symm

/-- **Smooth ($C^k$) Fenichel invariant submanifold** (scalar fast variable): over a
finite-dimensional slow space `U`, if `h = slowManifoldGraph ...` is $C^k$ ($1 \le k$), then
`graphSet h ⊆ U × ℝ` is a `(finrank ℝ U)`-dimensional `IsCkInvariantSubmanifold` for the coupled
fast-time vector field `(u, q) ↦ (ε • F_slow (u, q), -lam * q + ε * G_fast (u, q))`. -/
theorem isCkInvariantSubmanifold_slowManifoldGraph_of_contDiff
    [FiniteDimensional ℝ U] {k : ℕ∞} (hk : 1 ≤ k)
    (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ) {lam ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (hMG : ∀ p, |G_fast p| ≤ M_G) (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    (hsmooth : ContDiff ℝ k
      (slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall : U → ℝ)) :
    let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    IsCkInvariantSubmanifold k Set.univ (graphSet (h : U → ℝ)) (Module.finrank ℝ U)
      (fun p : U × ℝ ↦ (ε • F_slow p, -lam * p.2 + ε * G_fast p)) := by
  intro h
  rw [isCkInvariantSubmanifold_graphSet_iff hk hsmooth]
  intro y
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  let u : ℝ → U := ODE.globalSolution (fun z ↦ ε • F_slow (z, h z))
    (lipschitzWith_slowGraphField hε hLF hh) y
  have hu0 : u 0 = y := ODE.globalSolution_zero _ _ y
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h (u s))) s :=
    fun s ↦ ODE.hasDerivAt_globalSolution _ _ y s
  have hd_flow := hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε hLF hMG hLG hsmall
    hu_deriv 0
  rw [hu0] at hd_flow
  have hu0_deriv : HasDerivAt u (ε • F_slow (y, h y)) 0 := by simpa [hu0] using hu_deriv 0
  have hd_chain : HasDerivAt (fun τ ↦ h (u τ))
      (fderiv ℝ (h : U → ℝ) y (ε • F_slow (y, h y))) 0 := by
    have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 from (lt_of_lt_of_le (by norm_num) hk).ne')
    have hf : HasFDerivAt (h : U → ℝ) (fderiv ℝ (h : U → ℝ) y) (u 0) := by
      rw [hu0]; exact (hsmooth.contDiffAt.differentiableAt hk0).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hu0_deriv
  exact (hd_chain.unique hd_flow).symm

end SmoothInvariantSubmanifold

/-! ### Exponential tracking along stable fast fibers -/

section StableTracking

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private lemma eq_duhamel_of_hasDerivAt {A : V →L[ℝ] V} {z g : ℝ → V}
    (hg_cont : Continuous g)
    (hz : ∀ t : ℝ, HasDerivAt z (A (z t) + g t) t) (t : ℝ) :
    z t = NormedSpace.exp (t • A) (z 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g s) := by
  let ψ : ℝ → V := fun s ↦ NormedSpace.exp ((-s) • A) (g s)
  have hψ_cont : Continuous ψ :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hg_cont
  let w : ℝ → V := fun u ↦ NormedSpace.exp ((-u) • A) (z u) - ∫ s in (0 : ℝ)..u, ψ s
  have hw_deriv : ∀ u : ℝ, HasDerivAt w 0 u := fun u ↦ by
    have h1 := ((hasDerivAt_exp_smul_const (-A) u).clm_apply (hz u))
    have h1' : HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • A) (z r))
        (NormedSpace.exp ((-u) • A) (g u)) u := by
      have heq_fn : (fun r : ℝ ↦ NormedSpace.exp (r • -A) (z r)) =
          fun r ↦ NormedSpace.exp ((-r) • A) (z r) := by
        ext r; rw [smul_neg, neg_smul]
      rw [heq_fn] at h1
      refine h1.congr_deriv ?_
      simp [smul_neg, neg_smul]
    have h2 := intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 u)
      (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
    refine (h1'.sub h2).congr_deriv ?_
    simp [ψ]
  have hw_const : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hw_deriv u).differentiableAt)
      (fun u ↦ (hw_deriv u).deriv) t 0
  have hw0 : w 0 = z 0 := by simp [w]
  have hwt : NormedSpace.exp ((-t) • A) (z t) = z 0 + ∫ s in (0 : ℝ)..t, ψ s := by
    have hsub : NormedSpace.exp ((-t) • A) (z t) - ∫ s in (0 : ℝ)..t, ψ s = z 0 :=
      hw_const.trans hw0
    rw [sub_eq_iff_eq_add] at hsub
    exact hsub
  have happ := congrArg (fun v : V ↦ NormedSpace.exp (t • A) v) hwt
  rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, map_add,
    ← (NormedSpace.exp (t • A)).intervalIntegral_comp_comm (hψ_cont.intervalIntegrable 0 t)] at happ
  refine happ.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ψ, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]

/-- **Exponential tracking along stable fast fibers**: for a purely stable fast operator `A`
(`‖exp (t • A) v‖ ≤ K * exp (-α * t) * ‖v‖` for `t ≥ 0`, `1 ≤ K`, `0 < α`) and slow-independent
reduced drift `F_slow(u, x) = F₀ u`, every solution `(x, u)` of
`x'(t) = A (x t) + ε • G_fast (u t, x t)`, `u'(t) = ε • F₀ (u t)` converges exponentially to the
invariant slow manifold `h = vectorSlowManifoldGraph ...`:
for `t ≥ 0`, `‖x t - h (u t)‖ ≤ K * ‖x 0 - h (u 0)‖ * exp (-(α - K * ε * L_G) * t)`. -/
theorem norm_sub_vectorSlowManifoldGraph_le_of_stable
    {A : V →L[ℝ] V} {K α : ℝ} (hK : 1 ≤ K) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : V,
      ‖NormedSpace.exp (t • A) v‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (F₀ : U → U) (G_fast : U × V → V) {ε M_G : ℝ} {L_F L_G : ℝ≥0}
    (hε : 0 ≤ ε) (hLF₀ : LipschitzWith L_F F₀) (hMG : ∀ p, ‖G_fast p‖ ≤ M_G)
    (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * K * ε * ((L_F : ℝ) + 2 * (L_G : ℝ)) < α)
    {x : ℝ → V} {u : ℝ → U}
    (hu : ∀ t : ℝ, HasDerivAt u (ε • F₀ (u t)) t)
    (hx : ∀ t : ℝ, HasDerivAt x (A (x t) + ε • G_fast (u t, x t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let hsplit := hasHyperbolicFastSplitting_id hK hα hs
    let hLF : LipschitzWith L_F (fun p : U × V ↦ F₀ p.1) :=
      (hLF₀.comp LipschitzWith.prod_fst).weaken (by simp)
    let h := vectorSlowManifoldGraph hsplit (fun p : U × V ↦ F₀ p.1) G_fast hε hLF hMG hLG hsmall
    ‖x t - h (u t)‖ ≤
      K * ‖x 0 - h (u 0)‖ * Real.exp (-(α - K * ε * (L_G : ℝ)) * t) := by
  intro hsplit hLF h
  let z : ℝ → V := fun τ ↦ x τ - h (u τ)
  let g : ℝ → V := fun τ ↦ ε • (G_fast (u τ, x τ) - G_fast (u τ, h (u τ)))
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun τ ↦ (hu τ).continuousAt
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt
  have hz_cont : Continuous z := hx_cont.sub (h.continuous.comp hu_cont)
  have hg_cont : Continuous g :=
    continuous_const.smul ((hLG.continuous.comp (hu_cont.prodMk hx_cont)).sub
      (hLG.continuous.comp (hu_cont.prodMk (h.continuous.comp hu_cont))))
  have hz_deriv : ∀ τ : ℝ, HasDerivAt z (A (z τ) + g τ) τ := fun τ ↦ by
    have hh_deriv := hasDerivAt_vectorSlowManifoldGraph_comp hsplit (fun p : U × V ↦ F₀ p.1)
      G_fast hε hLF hMG hLG hsmall hu τ
    refine ((hx τ).sub hh_deriv).congr_deriv ?_
    simp only [z, g, map_sub, smul_sub]
    abel
  have hduhamel : ∀ τ : ℝ, 0 ≤ τ →
      ‖z τ‖ ≤ K * Real.exp (-α * τ) * ‖z 0‖ +
        ∫ s in Icc 0 τ, (K * ε * (L_G : ℝ)) * Real.exp (-α * (τ - s)) * ‖z s‖ := by
    intro τ hτ
    rw [eq_duhamel_of_hasDerivAt hg_cont hz_deriv τ]
    refine (norm_add_le _ _).trans (add_le_add (by simpa using hs τ hτ (z 0)) ?_)
    rw [intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc]
    have hbd_int : IntegrableOn
        (fun s ↦ (K * ε * (L_G : ℝ)) * Real.exp (-α * (τ - s)) * ‖z s‖) (Icc 0 τ) :=
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).const_mul
        _).mul hz_cont.norm).continuousOn.integrableOn_Icc
    refine norm_integral_le_of_norm_le hbd_int ((ae_restrict_mem measurableSet_Icc).mono
      fun s hs_mem ↦ ?_)
    have hsub_nn : 0 ≤ τ - s := sub_nonneg.mpr hs_mem.2
    have hG_lip : ‖g s‖ ≤ ε * (L_G : ℝ) * ‖z s‖ := by
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg hε]
      have hp : dist (u s, x s) (u s, h (u s)) ≤ ‖z s‖ := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm]
        exact max_le (norm_nonneg _) le_rfl
      have h0 : ‖G_fast (u s, x s) - G_fast (u s, h (u s))‖ ≤ (L_G : ℝ) * ‖z s‖ := by
        rw [← dist_eq_norm]
        exact (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp L_G.coe_nonneg)
      exact (mul_le_mul_of_nonneg_left h0 hε).trans_eq (by ring)
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    calc ‖NormedSpace.exp ((τ - s) • A) (g s)‖
      _ ≤ K * Real.exp (-α * (τ - s)) * ‖g s‖ := by simpa using hs (τ - s) hsub_nn (g s)
      _ ≤ K * Real.exp (-α * (τ - s)) * (ε * (L_G : ℝ) * ‖z s‖) :=
          mul_le_mul_of_nonneg_left hG_lip (by positivity)
      _ = (K * ε * (L_G : ℝ)) * Real.exp (-α * (τ - s)) * ‖z s‖ := by ring
  -- Multiply by exp (α * τ) and apply integral Grönwall / differentiation of the integral!
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (α * τ) * ‖z τ‖
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hz_cont.norm
  let C₀ : ℝ := K * ‖z 0‖
  let μ : ℝ := K * ε * (L_G : ℝ)
  have hμ_nn : 0 ≤ μ := by have := zero_le_one.trans hK; positivity
  have hφ_le : ∀ τ : ℝ, 0 ≤ τ → φ τ ≤ C₀ + μ * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ
    have hm := mul_le_mul_of_nonneg_left (hduhamel τ hτ) (Real.exp_pos (α * τ)).le
    have hexp0 : Real.exp (α * τ) * (K * Real.exp (-α * τ) * ‖z 0‖) = C₀ := by
      have h1 : Real.exp (α * τ) * Real.exp (-α * τ) = 1 := by
        rw [← Real.exp_add]; simp
      dsimp only [C₀]
      linear_combination (K * ‖z 0‖) * h1
    have hint_pull : Real.exp (α * τ) *
        (∫ s in Icc 0 τ, μ * Real.exp (-α * (τ - s)) * ‖z s‖) =
        μ * ∫ s in (0 : ℝ)..τ, φ s := by
      rw [← integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hτ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [φ]
      have hexp_s : Real.exp (α * τ) * Real.exp (-α * (τ - s)) = Real.exp (α * s) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (μ * ‖z s‖) * hexp_s
    rw [mul_add, hexp0] at hm
    exact hm.trans_eq (by rw [hint_pull])
  let B : ℝ → ℝ := fun τ ↦ C₀ + μ * ∫ s in (0 : ℝ)..τ, φ s
  have hB_deriv : ∀ τ : ℝ, HasDerivAt B (μ * φ τ) τ := fun τ ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 τ)
      (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
    simpa [B] using (hi.const_mul μ).const_add C₀
  let E : ℝ → ℝ := fun τ ↦ Real.exp (-μ * τ) * B τ
  have hE_anti : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun τ hτ ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_iff_continuousAt.mpr fun r ↦ (hB_deriv r).continuousAt)).continuousOn
    · intro τ _
      have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-μ * r)) (-μ * Real.exp (-μ * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-μ)).exp
      exact (hd_exp.mul (hB_deriv τ)).differentiableAt.differentiableWithinAt
    · have hd : HasDerivAt E (Real.exp (-μ * τ) * (μ * (φ τ - B τ))) τ := by
        have h1 : HasDerivAt (fun r ↦ Real.exp (-μ * r)) (-μ * Real.exp (-μ * τ)) τ := by
          simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-μ)).exp
        refine (h1.mul (hB_deriv τ)).congr_deriv ?_
        ring
      rw [hd.deriv]
      have hτ0 : 0 ≤ τ := by
        rw [interior_Ici] at hτ
        exact le_of_lt hτ
      have hle : φ τ - B τ ≤ 0 := sub_nonpos.mpr (hφ_le τ hτ0)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hμ_nn hle)
  have hEt : E t ≤ E 0 := hE_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hE0 : E 0 = C₀ := by simp [E, B]
  rw [hE0] at hEt
  have hBt : B t ≤ C₀ * Real.exp (μ * t) := by
    have hm := mul_le_mul_of_nonneg_left hEt (Real.exp_pos (μ * t)).le
    have h1 : Real.exp (μ * t) * (Real.exp (-μ * t) * B t) = B t := by
      have hexp : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by rw [← Real.exp_add]; simp
      linear_combination B t * hexp
    rw [h1] at hm
    exact hm.trans_eq (mul_comm _ _)
  have hφt : φ t ≤ C₀ * Real.exp (μ * t) := (hφ_le t ht).trans hBt
  have hzt := mul_le_mul_of_nonneg_left hφt (Real.exp_pos (-α * t)).le
  have h1 : Real.exp (-α * t) * φ t = ‖z t‖ := by
    dsimp only [φ]
    have hexp : Real.exp (-α * t) * Real.exp (α * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination ‖z t‖ * hexp
  rw [h1] at hzt
  refine hzt.trans_eq ?_
  dsimp only [C₀, μ, z]
  have hexp : Real.exp (-α * t) * Real.exp (K * ε * (L_G : ℝ) * t) =
      Real.exp (-(α - K * ε * (L_G : ℝ)) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (K * ‖x 0 - h (u 0)‖) * hexp

end StableTracking

/-! ### Concrete `[Nontrivial]` saddle fast-fiber witness on `(ℝ × ℝ) × ℝ` -/

section SaddleWitness

/-- Diagonal hyperbolic saddle operator `A (x₁, x₂) = (-x₁, x₂)` on `ℝ × ℝ`. -/
def saddleFastCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod (-ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Pointwise evaluation of `Dynamics.saddleFastCLM`. -/
@[simp, grind =]
theorem saddleFastCLM_apply (v : ℝ × ℝ) : saddleFastCLM v = (-v.1, v.2) := rfl

/-- Stable projection `P (x₁, x₂) = (x₁, 0)` onto the contracting first coordinate of `ℝ × ℝ`. -/
def saddleFastStableProj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Pointwise evaluation of `Dynamics.saddleFastStableProj`. -/
@[simp, grind =]
theorem saddleFastStableProj_apply (v : ℝ × ℝ) : saddleFastStableProj v = (v.1, 0) := rfl

private lemma exp_saddleFastCLM_apply (t : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (t • saddleFastCLM) v = (Real.exp (-t) * v.1, Real.exp t * v.2) := by
  let z : ℝ → ℝ × ℝ := fun s ↦ NormedSpace.exp (s • saddleFastCLM) v
  let w : ℝ → ℝ × ℝ := fun s ↦ (Real.exp (-s) * v.1, Real.exp s * v.2)
  have hz : ∀ s : ℝ, HasDerivAt z (saddleFastCLM (z s)) s := fun s ↦ by
    simpa using (hasDerivAt_exp_smul_const' saddleFastCLM s).clm_apply (hasDerivAt_const s v)
  have hw : ∀ s : ℝ, HasDerivAt w (saddleFastCLM (w s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ Real.exp (-r) * v.1) (-(Real.exp (-s) * v.1)) s := by
      simpa [neg_mul] using ((hasDerivAt_id s).neg.exp).mul_const v.1
    have h2 : HasDerivAt (fun r ↦ Real.exp r * v.2) (Real.exp s * v.2) s := by
      simpa using (Real.hasDerivAt_exp s).mul_const v.2
    exact h1.prodMk h2
  let d : ℝ → ℝ × ℝ := fun s ↦ NormedSpace.exp ((-s) • saddleFastCLM) (z s - w s)
  have hd : ∀ s : ℝ, HasDerivAt d 0 s := fun s ↦ by
    have hexp := hasDerivAt_exp_smul_const (-saddleFastCLM) s
    have hfn : (fun r : ℝ ↦ NormedSpace.exp (r • -saddleFastCLM)) =
        fun r ↦ NormedSpace.exp ((-r) • saddleFastCLM) := by
      funext r
      rw [smul_neg, neg_smul]
    rw [hfn] at hexp
    refine (hexp.clm_apply ((hz s).sub (hw s))).congr_deriv ?_
    simp only [smul_neg, neg_smul, mul_apply_eq_comp, neg_apply, Pi.sub_apply, map_neg, map_sub]
    abel
  have hd_const := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have hd0 : d 0 = 0 := by simp [d, z, w]
  have hdt : NormedSpace.exp (t • saddleFastCLM) (d t) = 0 := by
    rw [hd_const.trans hd0, map_zero]
  have heq_t : NormedSpace.exp (t • saddleFastCLM) (d t) = z t - w t := by
    dsimp only [d]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self]
  rw [heq_t] at hdt
  exact sub_eq_zero.mp hdt

/-- `Dynamics.saddleFastCLM` and `Dynamics.saddleFastStableProj` satisfy
`Dynamics.HasHyperbolicFastSplitting` on `ℝ × ℝ` with `K = 1` and `α = 1`. -/
theorem hasHyperbolicFastSplitting_saddleFastCLM :
    HasHyperbolicFastSplitting saddleFastCLM saddleFastStableProj 1 1 where
  one_le_K := le_rfl
  α_pos := zero_lt_one
  proj_idem := ContinuousLinearMap.ext fun x ↦ by
    ext <;> simp [saddleFastStableProj]
  comm := by
    rw [Commute, SemiconjBy]
    exact ContinuousLinearMap.ext fun x ↦ by
      ext <;> simp [saddleFastCLM, saddleFastStableProj]
  stable_bound t ht v := by
    rw [exp_saddleFastCLM_apply]
    simp only [saddleFastStableProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.inl_apply, mul_zero, Prod.norm_mk, Real.norm_eq_abs, abs_zero,
      abs_mul, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
    rw [max_eq_left (by positivity)]
    calc Real.exp (-t) * |v.1|
      _ ≤ Real.exp (-t) * ‖v‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  unstable_bound t ht v := by
    rw [exp_saddleFastCLM_apply]
    have hv : v - saddleFastStableProj v = (0, v.2) := by
      ext <;> simp [saddleFastStableProj]
    rw [hv]
    simp only [mul_zero, Prod.norm_mk, Real.norm_eq_abs, abs_zero,
      abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    rw [max_eq_right (by positivity)]
    calc Real.exp t * |v.2|
      _ ≤ Real.exp t * ‖v‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

/-- Concrete `[Nontrivial]` saddle fast-fiber witness on `(ℝ × ℝ) × ℝ`: for `A(x₁, x₂) = (-x₁, x₂)`,
`G_fast(u, x) = ((1 + u ^ 2)⁻¹, (1 + u ^ 2)⁻¹)`, `F_slow(u, x) = 1`, and `ε = 1 / 20`, there
exists a unique `1`-Lipschitz bounded invariant slow manifold graph `h : ℝ →ᵇ (ℝ × ℝ)` with
`‖h u‖ ≤ 1 / 10` and local invariance of `graphManifold h`. -/
theorem saddleFiber_vectorSlowManifold_witness :
    ∃ h : ℝ →ᵇ (ℝ × ℝ),
      (∀ u : ℝ, ‖h u‖ ≤ 1 / 10) ∧
      IsLocallyInvariantFor
        (fun p : (ℝ × ℝ) × ℝ ↦
          (saddleFastCLM p.1 + (1 / 20 : ℝ) • ((1 + p.2 ^ 2)⁻¹, (1 + p.2 ^ 2)⁻¹),
            (1 / 20 : ℝ)))
        (graphManifold h) := by
  let G_s : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (curvedWitnessFast (p.1, 0), curvedWitnessFast (p.1, 0))
  let F_s : ℝ × (ℝ × ℝ) → ℝ := fun _ ↦ 1
  have hLF : LipschitzWith (0 : ℝ≥0) F_s := LipschitzWith.const 1
  have hinv_lip : LipschitzWith (1 : ℝ≥0) (fun u : ℝ ↦ curvedWitnessFast (u, 0)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, curvedWitnessFast_apply,
      curvedWitnessFast_apply]
    have hx : 0 < 1 + x ^ 2 := by positivity
    have hy : 0 < 1 + y ^ 2 := by positivity
    have hdiff : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ =
        (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      field_simp [hx.ne', hy.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hx hy), div_le_iff₀ (mul_pos hx hy)]
    have h2x : 2 * |x| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
      (by nlinarith [sq_abs x, sq_nonneg (|x| - 1)] : 2 * |x| ≤ 1 + x ^ 2).trans
        (le_mul_of_one_le_right hx.le (by linarith [sq_nonneg y]))
    have h2y : 2 * |y| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
      (by nlinarith [sq_abs y, sq_nonneg (|y| - 1)] : 2 * |y| ≤ 1 + y ^ 2).trans
        (le_mul_of_one_le_left hy.le (by linarith [sq_nonneg x]))
    have hxy : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := (abs_add_le x y).trans (by linarith)
    simpa [abs_sub_comm] using mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  have hLG : LipschitzWith (1 : ℝ≥0) G_s := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [Prod.dist_eq, max_self]
    exact (hinv_lip.dist_le_mul p₁.1 p₂.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_one)
  have hMG : ∀ p : ℝ × (ℝ × ℝ), ‖G_s p‖ ≤ (1 : ℝ) := fun p ↦ by
    dsimp only [G_s, curvedWitnessFast_apply]
    rw [Prod.norm_mk, max_self, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg p.1])
  let h := vectorSlowManifoldGraph hasHyperbolicFastSplitting_saddleFastCLM F_s G_s
    (ε := 1 / 20) (M_G := 1) (by norm_num) hLF hMG hLG (by norm_num)
  refine ⟨h, fun u ↦ ?_, ?_⟩
  · have hbd := norm_vectorSlowManifoldGraph_apply_le hasHyperbolicFastSplitting_saddleFastCLM
      F_s G_s (ε := 1 / 20) (M_G := 1) (by norm_num) hLF hMG hLG (by norm_num) u
    exact hbd.trans_eq (by norm_num)
  · simpa [h, F_s, G_s, curvedWitnessFast_apply, smul_eq_mul] using
      isLocallyInvariantFor_graphManifold_vectorSlowManifoldGraph
        hasHyperbolicFastSplitting_saddleFastCLM F_s G_s (ε := 1 / 20) (M_G := 1)
        (by norm_num) hLF hMG hLG (by norm_num)

end SaddleWitness

end Dynamics
