module

public import PaperLib.Dynamics.SingularPerturbation.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Normally Hyperbolic Slow Manifolds via the Lyapunov–Perron Contraction

This module constructs and analyzes the globally Lipschitz invariant slow manifold
`Dynamics.slowManifoldGraph` for finite-dimensional and Banach-space slow-fast ODE systems with a
scalar normally hyperbolic fast variable:

$$u'(s) = \varepsilon F_{\mathrm{slow}}(u(s), q(s)), \qquad
  q'(s) = -\lambda q(s) + \varepsilon G_{\mathrm{fast}}(u(s), q(s)),$$

where $U$ is a real Banach space, $\lambda > 0$, $\varepsilon \ge 0$, and $F_{\mathrm{slow}}$,
$G_{\mathrm{fast}}$ are globally bounded and globally Lipschitz.

1. **Lyapunov–Perron graph contraction (`Dynamics.slowManifoldGraph`,
   `Dynamics.slowManifoldGraph_eq_integral`, `Dynamics.existsUnique_slowManifoldGraph`,
   `Dynamics.exists_slowManifoldGraph`)**: under `2 * ε * (L_F + L_G) < lam`, the Lyapunov–Perron
   graph operator on `{h : U →ᵇ ℝ // LipschitzWith 1 h}` admits a unique fixed point, yielding a
   unique `1`-Lipschitz bounded continuous invariant graph.
2. **Sup-norm and `O(ε)` Lipschitz bounds (`Dynamics.norm_slowManifoldGraph_le`,
   `Dynamics.abs_slowManifoldGraph_le`, `Dynamics.lipschitzWith_slowManifoldGraph`,
   `Dynamics.abs_slowManifoldGraph_sub_le`)**: `|h u| ≤ ε * M_G / lam` and
   `|h u₁ - h u₂| ≤ (2 * L_G / lam) * ε * ‖u₁ - u₂‖`.
3. **Exact flow invariance and slow-time corollaries (`Dynamics.hasDerivAt_slowManifoldGraph_comp`,
   `Dynamics.hasDerivAt_slowManifoldGraph_comp_slowTime_neg`,
   `Dynamics.hasDerivAt_slowManifoldGraph_comp_slowTime_pos`,
   `Dynamics.isLocallyInvariantFor_graphManifold_slowManifoldGraph`)**: any trajectory `u` solving
   the reduced slow ODE satisfies `d/ds h(u(s)) = -lam * h(u(s)) + ε * G_fast(u(s), h(u(s)))`,
   with exact slow-time repelling and forward rescalings for `ε > 0`, and global/local invariance
   of `graphManifold h` under the fast-time vector field.
4. **Equilibrium and `O(ε²)` asymptotics (`Dynamics.slowManifoldGraph_eq_zero_of_eq_zero`,
   `Dynamics.slowManifoldRemainder`, `Dynamics.abs_slowManifoldRemainder_le`,
   `Dynamics.abs_slowManifoldRemainder_le_mul_norm`)**: equilibrium preservation `h u* = 0`, plus
   uniform and equilibrium-weighted `O(ε²)` bounds on `r u = h u - (ε / lam) * G_fast (u, 0)`.
5. **Parameter-Lipschitz sensitivity (`Dynamics.abs_slowManifoldGraph_sub_slowManifoldGraph_le`,
   `Dynamics.abs_slowManifoldRemainder_sub_slowManifoldRemainder_le`)**: uniform `O(ε)` manifold
   sensitivity and `O(ε²)` remainder sensitivity with respect to `(λ, F_slow, G_fast)`.
6. **Curved `[Nontrivial]` witness on `ℝ × ℝ`**: non-affine curved slow manifold for an
   `ε`-independent bounded Lipschitz slow-fast system on `ℝ × ℝ`.

## Main declarations

* `Dynamics.existsUnique_slowManifoldGraph_integral`, `Dynamics.slowManifoldGraph`,
  `Dynamics.lipschitzWith_slowGraphField`, `Dynamics.slowManifoldGraph_eq_integral`,
  `Dynamics.existsUnique_slowManifoldGraph`, `Dynamics.exists_slowManifoldGraph`.
* `Dynamics.norm_slowManifoldGraph_le`, `Dynamics.abs_slowManifoldGraph_le`,
  `Dynamics.lipschitzWith_slowManifoldGraph`, `Dynamics.abs_slowManifoldGraph_sub_le`.
* `Dynamics.hasDerivAt_slowManifoldGraph_comp`,
  `Dynamics.hasDerivAt_slowManifoldGraph_comp_slowTime_neg`,
  `Dynamics.hasDerivAt_slowManifoldGraph_comp_slowTime_pos`,
  `Dynamics.isLocallyInvariantFor_graphManifold_slowManifoldGraph`.
* `Dynamics.slowManifoldGraph_eq_zero_of_eq_zero`, `Dynamics.slowManifoldRemainder`,
  `Dynamics.abs_slowManifoldRemainder_le`, `Dynamics.abs_slowManifoldRemainder_le_mul_norm`.
* `Dynamics.abs_slowManifoldGraph_sub_slowManifoldGraph_le`,
  `Dynamics.abs_slowManifoldRemainder_sub_slowManifoldRemainder_le`.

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

/-! ### Exponential improper integral and Grönwall helpers -/

section IntegralsAndGronwall

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero, neg_div_neg_eq,
    one_div]

private lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  refine ((integrableOn_exp_neg_mul_Ioi ha2).const_mul (2 / a)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-a * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hexp : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
    linarith [Real.add_one_le_exp ((a / 2) * t)]
  have hbound : t * Real.exp (-a * t) ≤ (2 / a) * Real.exp (-(a / 2) * t) := by
    have h1 : t ≤ (2 / a) * Real.exp ((a / 2) * t) := by
      have hm := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 / a)
      rwa [← mul_assoc, show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], one_mul] at hm
    calc t * Real.exp (-a * t)
      _ ≤ (2 / a) * Real.exp ((a / 2) * t) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-(a / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  rw [Real.norm_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  exact hbound

private lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) = a⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(1 + a * t) / a ^ 2 * Real.exp (-a * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 + a * x) / a ^ 2) (-a / a ^ 2) t := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).const_add 1
      simpa using hd.neg.div_const (a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have h_tend : Tendsto F atTop (𝓝 0) := by
    have hF : F = fun t ↦ (-1 / a ^ 2) * Real.exp (-a * t) +
        (-1 / a ^ 2) * ((a * t) ^ 1 * Real.exp (-(a * t))) := by
      ext t
      dsimp only [F]
      rw [neg_mul]
      field_simp [ha.ne']
      ring
    rw [hF]
    have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have h_pow : Tendsto (fun t : ℝ ↦ (a * t) ^ 1 * Real.exp (-(a * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
    simpa using (h_exp.const_mul (-1 / a ^ 2)).add (h_pow.const_mul (-1 / a ^ 2))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul_Ioi ha)
    h_tend
  have hF0 : F 0 = -(a ^ 2)⁻¹ := by
    simp [F, neg_div]
  rw [hF0, zero_sub, neg_neg, ← inv_pow] at hint
  exact hint

private lemma gronwallBound_zero_mul_eq (K d t : ℝ) :
    gronwallBound 0 K (K * d) t = d * (Real.exp (K * t) - 1) := by
  by_cases hK : K = 0
  · subst hK
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK]
    have h : K * d / K = d := mul_div_cancel_left₀ d hK
    simp [h]

end IntegralsAndGronwall

/-! ### Lyapunov–Perron graph operator and contraction on `1`-Lipschitz bounded functions -/

section LipschitzSetup

/-- If `F_slow` is `L_F`-Lipschitz, `0 ≤ ε`, and `h` is `1`-Lipschitz, then
`u ↦ ε • F_slow (u, h u)` is `(ε.toNNReal * L_F)`-Lipschitz. -/
theorem lipschitzWith_slowGraphField {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F_slow : U × ℝ → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) {h : U → ℝ} (hh : LipschitzWith (1 : ℝ≥0) h) :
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

private lemma isClosed_lipschitzWith_one {U : Type*} [NormedAddCommGroup U] :
    IsClosed {h : U →ᵇ ℝ | LipschitzWith (1 : ℝ≥0) h} := by
  have heq : {h : U →ᵇ ℝ | LipschitzWith (1 : ℝ≥0) h} =
      ⋂ (u₁ : U) (u₂ : U), {h : U →ᵇ ℝ | dist (h u₁) (h u₂) ≤ dist u₁ u₂} := by
    ext h
    simp only [Set.mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul, NNReal.coe_one,
      one_mul]
  rw [heq]
  refine isClosed_iInter fun u₁ ↦ isClosed_iInter fun u₂ ↦ ?_
  exact isClosed_le ((BoundedContinuousFunction.lipschitz_eval_const u₁).continuous.dist
    (BoundedContinuousFunction.lipschitz_eval_const u₂).continuous) continuous_const

end LipschitzSetup

section LyapunovPerronConstruction

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

private noncomputable def slowGraphFlow (F_slow : U × ℝ → U) (ε : ℝ) {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h})
    (u₀ : U) (s : ℝ) : U :=
  ODE.globalSolution (fun u ↦ ε • F_slow (u, h.1 u))
    (lipschitzWith_slowGraphField hε hLF h.2) u₀ s

private lemma continuous_slowGraphFlow {F_slow : U × ℝ → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h})
    (u₀ : U) : Continuous (slowGraphFlow F_slow ε hε hLF h u₀) :=
  ODE.continuous_globalSolution_apply _ _ u₀

private lemma dist_slowGraphFlow_init_le {F_slow : U × ℝ → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow) (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h})
    (u₁ u₂ : U) (s : ℝ) :
    dist (slowGraphFlow F_slow ε hε hLF h u₁ s) (slowGraphFlow F_slow ε hε hLF h u₂ s) ≤
      dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * |s|) := by
  have h0 := ODE.dist_globalSolution_le (fun u ↦ ε • F_slow (u, h.1 u))
    (lipschitzWith_slowGraphField hε hLF h.2) u₁ u₂ s
  rwa [NNReal.coe_mul, Real.coe_toNNReal ε hε] at h0

private lemma dist_slowGraphFlow_graph_le {F_slow : U × ℝ → U} {ε : ℝ} {L_F : ℝ≥0}
    (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h₁ h₂ : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) {t : ℝ} (ht : 0 ≤ t) :
    ‖slowGraphFlow F_slow ε hε hLF h₁ u₀ (-t) - slowGraphFlow F_slow ε hε hLF h₂ u₀ (-t)‖ ≤
      dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * t) - 1) := by
  let γ₁ : ℝ → U := fun τ ↦ slowGraphFlow F_slow ε hε hLF h₁ u₀ (-τ)
  let γ₂ : ℝ → U := fun τ ↦ slowGraphFlow F_slow ε hε hLF h₂ u₀ (-τ)
  have hcont : ContinuousOn (fun τ ↦ γ₁ τ - γ₂ τ) (Icc 0 t) :=
    ((continuous_slowGraphFlow hε hLF h₁ u₀).comp continuous_neg).continuousOn.sub
      ((continuous_slowGraphFlow hε hLF h₂ u₀).comp continuous_neg).continuousOn
  have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt (fun τ ↦ γ₁ τ - γ₂ τ)
      (-(ε • F_slow (γ₁ τ, h₁.1 (γ₁ τ))) + ε • F_slow (γ₂ τ, h₂.1 (γ₂ τ))) (Ici τ) τ := by
    intro τ _
    have hmul : HasDerivAt (fun r : ℝ ↦ -r) (-1) τ := (hasDerivAt_id τ).neg
    have hd1 := (ODE.hasDerivAt_globalSolution _ (lipschitzWith_slowGraphField hε hLF h₁.2)
      u₀ (-τ)).scomp τ hmul
    have hd2 := (ODE.hasDerivAt_globalSolution _ (lipschitzWith_slowGraphField hε hLF h₂.2)
      u₀ (-τ)).scomp τ hmul
    simp only [Function.comp_def, neg_one_smul] at hd1 hd2
    refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
    dsimp only [γ₁, γ₂, slowGraphFlow]
    abel
  have hinit : ‖γ₁ 0 - γ₂ 0‖ ≤ 0 := by
    simp [γ₁, γ₂, slowGraphFlow]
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
    have h2 : dist (h₂.1 (γ₂ τ)) (h₁.1 (γ₁ τ)) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
      calc dist (h₂.1 (γ₂ τ)) (h₁.1 (γ₁ τ))
        _ ≤ dist (h₂.1 (γ₂ τ)) (h₁.1 (γ₂ τ)) + dist (h₁.1 (γ₂ τ)) (h₁.1 (γ₁ τ)) :=
            dist_triangle _ _ _
        _ ≤ dist h₁.1 h₂.1 + ‖γ₁ τ - γ₂ τ‖ := by
            rw [dist_comm (h₂.1 (γ₂ τ))]
            gcongr
            · exact BoundedContinuousFunction.dist_coe_le_dist (γ₂ τ)
            · simpa [dist_eq_norm, norm_sub_rev] using h₁.2.dist_le_mul (γ₂ τ) (γ₁ τ)
        _ = ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := add_comm _ _
    have h1 : dist (γ₂ τ) (γ₁ τ) ≤ ‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1 := by
      rw [dist_comm, dist_eq_norm]
      exact le_add_of_nonneg_right dist_nonneg
    have hmax := max_le h1 h2
    calc ε * ‖F_slow (γ₂ τ, h₂.1 (γ₂ τ)) - F_slow (γ₁ τ, h₁.1 (γ₁ τ))‖
      _ ≤ ε * ((L_F : ℝ) * (‖γ₁ τ - γ₂ τ‖ + dist h₁.1 h₂.1)) :=
          mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hmax L_F.coe_nonneg)) hε
      _ = (ε * (L_F : ℝ)) * ‖γ₁ τ - γ₂ τ‖ + (ε * (L_F : ℝ)) * dist h₁.1 h₂.1 := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound t ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_zero_mul_eq] at hgr
  exact hgr

private lemma integrableOn_slowManifoldOp {F_slow : U × ℝ → U} {G_fast : U × ℝ → ℝ}
    {lam ε M_G : ℝ} {L_F : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (hMG : ∀ p, |G_fast p| ≤ M_G) (hLG : Continuous G_fast)
    (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) *
      (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₀ (-t),
        h.1 (slowGraphFlow F_slow ε hε hLF h u₀ (-t))))) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-lam * t) *
      (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₀ (-t),
        h.1 (slowGraphFlow F_slow ε hε hLF h u₀ (-t))))) := by
    have hflow := (continuous_slowGraphFlow hε hLF h u₀).comp continuous_neg
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hLG.comp (hflow.prodMk (h.1.continuous.comp hflow))))
  refine ((integrableOn_exp_neg_mul_Ioi hlam).const_mul (ε * M_G)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
  calc Real.exp (-lam * t) * (ε * |G_fast _| )
    _ ≤ Real.exp (-lam * t) * (ε * M_G) := by gcongr; exact hMG _
    _ = ε * M_G * Real.exp (-lam * t) := by ring

private noncomputable def slowManifoldOpFun (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    (lam ε : ℝ) {L_F : ℝ≥0} (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
    (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₀ (-t),
      h.1 (slowGraphFlow F_slow ε hε hLF h u₀ (-t))))

private lemma abs_slowManifoldOpFun_le {F_slow : U × ℝ → U} {G_fast : U × ℝ → ℝ}
    {lam ε M_G : ℝ} {L_F : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε) (hLF : LipschitzWith L_F F_slow)
    (hMG : ∀ p, |G_fast p| ≤ M_G) (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) (u₀ : U) :
    |slowManifoldOpFun F_slow G_fast lam ε hε hLF h u₀| ≤ ε * M_G / lam := by
  have hbound : IntegrableOn (fun t : ℝ ↦ (ε * M_G) * Real.exp (-lam * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hlam).const_mul _
  calc |slowManifoldOpFun F_slow G_fast lam ε hε hLF h u₀|
    _ = ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
          (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₀ (-t),
            h.1 (slowGraphFlow F_slow ε hε hLF h u₀ (-t))))‖ := by
        rw [slowManifoldOpFun, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi (0 : ℝ), (ε * M_G) * Real.exp (-lam * t) := by
        refine norm_integral_le_of_norm_le hbound ((ae_restrict_mem measurableSet_Ioi).mono
          fun t _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
        calc Real.exp (-lam * t) *
              (ε * |G_fast (slowGraphFlow F_slow ε hε hLF h u₀ (-t),
                h.1 (slowGraphFlow F_slow ε hε hLF h u₀ (-t)))|)
          _ ≤ Real.exp (-lam * t) * (ε * M_G) := by gcongr; exact hMG _
          _ = ε * M_G * Real.exp (-lam * t) := by ring
    _ = ε * M_G / lam := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam, div_eq_mul_inv]

private lemma lipschitzWith_slowManifoldOpFun {F_slow : U × ℝ → U} {G_fast : U × ℝ → ℝ}
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) :
    LipschitzWith ((2 * ε * (L_G : ℝ) / lam).toNNReal)
      (slowManifoldOpFun F_slow G_fast lam ε hε hLF h) := by
  have hK : 0 < lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hhalf : lam / 2 ≤ lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hcoeff : ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ)) ≤ 2 * ε * (L_G : ℝ) / lam := by
    refine (div_le_div_of_nonneg_left (mul_nonneg hε L_G.coe_nonneg) (by positivity) hhalf).trans_eq
      ?_
    ring
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have hbound : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ) * dist u₁ u₂) *
      Real.exp (-(lam - ε * (L_F : ℝ)) * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hK).const_mul _
  calc |slowManifoldOpFun F_slow G_fast lam ε hε hLF h u₁ -
        slowManifoldOpFun F_slow G_fast lam ε hε hLF h u₂|
    _ = ‖∫ t in Ioi (0 : ℝ),
          (Real.exp (-lam * t) * (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₁ (-t),
            h.1 (slowGraphFlow F_slow ε hε hLF h u₁ (-t)))) -
          Real.exp (-lam * t) * (ε * G_fast (slowGraphFlow F_slow ε hε hLF h u₂ (-t),
            h.1 (slowGraphFlow F_slow ε hε hLF h u₂ (-t)))))‖ := by
        rw [slowManifoldOpFun, slowManifoldOpFun, ← integral_sub
          (integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous h u₁)
          (integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous h u₂), Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi (0 : ℝ),
          (ε * (L_G : ℝ) * dist u₁ u₂) * Real.exp (-(lam - ε * (L_F : ℝ)) * t) := by
        refine norm_integral_le_of_norm_le hbound ((ae_restrict_mem measurableSet_Ioi).mono
          fun t ht ↦ ?_)
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_sub, abs_mul,
          abs_of_nonneg hε]
        let p₁ := slowGraphFlow F_slow ε hε hLF h u₁ (-t)
        let p₂ := slowGraphFlow F_slow ε hε hLF h u₂ (-t)
        have hp_dist : dist (p₁, h.1 p₁) (p₂, h.1 p₂) ≤
            dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * t) := by
          have hp1 : dist p₁ p₂ ≤ dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * t) := by
            simpa [abs_neg, abs_of_nonneg ht0] using dist_slowGraphFlow_init_le hε hLF h u₁ u₂ (-t)
          have hp2' : dist (h.1 p₁) (h.1 p₂) ≤ dist p₁ p₂ := by
            simpa using h.2.dist_le_mul p₁ p₂
          have hp2 : dist (h.1 p₁) (h.1 p₂) ≤ dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * t) :=
            hp2'.trans hp1
          rw [Prod.dist_eq, max_le_iff]
          exact ⟨hp1, hp2⟩
        have hG_diff : |G_fast (p₁, h.1 p₁) - G_fast (p₂, h.1 p₂)| ≤
            (L_G : ℝ) * (dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * t)) :=
          (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_dist L_G.coe_nonneg)
        calc Real.exp (-lam * t) * (ε * |G_fast (p₁, h.1 p₁) - G_fast (p₂, h.1 p₂)|)
          _ ≤ Real.exp (-lam * t) *
                (ε * ((L_G : ℝ) * (dist u₁ u₂ * Real.exp (ε * (L_F : ℝ) * t)))) := by
              gcongr
          _ = ε * (L_G : ℝ) * dist u₁ u₂ *
                (Real.exp (-lam * t) * Real.exp (ε * (L_F : ℝ) * t)) := by ring
          _ = ε * (L_G : ℝ) * dist u₁ u₂ * Real.exp (-(lam - ε * (L_F : ℝ)) * t) := by
              rw [← Real.exp_add]
              congr 2
              ring
    _ = (ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ))) * dist u₁ u₂ := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hK]
        ring
    _ ≤ 2 * ε * (L_G : ℝ) / lam * dist u₁ u₂ :=
        mul_le_mul_of_nonneg_right hcoeff dist_nonneg

private noncomputable def slowManifoldOp (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    (h : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) :
    {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} :=
  have hMG0 : 0 ≤ M_G := (abs_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  have hlip := lipschitzWith_slowManifoldOpFun hlam hε hLF hMG hLG hsmall h
  have hle1 : (2 * ε * (L_G : ℝ) / lam).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one,
      div_le_one hlam]
    nlinarith [hε, L_F.coe_nonneg]
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (slowManifoldOpFun F_slow G_fast lam ε hε hLF h) hlip.continuous (ε * M_G / lam)
      (fun u ↦ by
        rw [Real.norm_eq_abs]
        exact abs_slowManifoldOpFun_le hlam hε hLF hMG h u),
    hlip.weaken hle1⟩

private lemma dist_slowManifoldOp_le {F_slow : U × ℝ → U} {G_fast : U × ℝ → ℝ}
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    (h₁ h₂ : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h}) :
    dist (slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall h₁)
        (slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall h₂) ≤
      (ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ))) * dist h₁ h₂ := by
  have hK : 0 < lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le (by positivity)]
  intro u₀
  change |slowManifoldOpFun F_slow G_fast lam ε hε hLF h₁ u₀ -
      slowManifoldOpFun F_slow G_fast lam ε hε hLF h₂ u₀| ≤
    (ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ))) * dist h₁.1 h₂.1
  have hbound : IntegrableOn (fun t : ℝ ↦ (ε * (L_G : ℝ) * dist h₁.1 h₂.1) *
      Real.exp (-(lam - ε * (L_F : ℝ)) * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hK).const_mul _
  calc |slowManifoldOpFun F_slow G_fast lam ε hε hLF h₁ u₀ -
        slowManifoldOpFun F_slow G_fast lam ε hε hLF h₂ u₀|
    _ = ‖∫ t in Ioi (0 : ℝ),
          (Real.exp (-lam * t) * (ε * G_fast (slowGraphFlow F_slow ε hε hLF h₁ u₀ (-t),
            h₁.1 (slowGraphFlow F_slow ε hε hLF h₁ u₀ (-t)))) -
          Real.exp (-lam * t) * (ε * G_fast (slowGraphFlow F_slow ε hε hLF h₂ u₀ (-t),
            h₂.1 (slowGraphFlow F_slow ε hε hLF h₂ u₀ (-t)))))‖ := by
        rw [slowManifoldOpFun, slowManifoldOpFun, ← integral_sub
          (integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous h₁ u₀)
          (integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous h₂ u₀), Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi (0 : ℝ),
          (ε * (L_G : ℝ) * dist h₁.1 h₂.1) * Real.exp (-(lam - ε * (L_F : ℝ)) * t) := by
        refine norm_integral_le_of_norm_le hbound ((ae_restrict_mem measurableSet_Ioi).mono
          fun t ht ↦ ?_)
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_sub, abs_mul,
          abs_of_nonneg hε]
        let p₁ := slowGraphFlow F_slow ε hε hLF h₁ u₀ (-t)
        let p₂ := slowGraphFlow F_slow ε hε hLF h₂ u₀ (-t)
        have hp1 : ‖p₁ - p₂‖ ≤ dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * t) - 1) :=
          dist_slowGraphFlow_graph_le hε hLF h₁ h₂ u₀ ht0
        have hp1' : dist p₁ p₂ ≤ dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * t) := by
          rw [dist_eq_norm]
          linarith [dist_nonneg (x := h₁.1) (y := h₂.1)]
        have hp2 : dist (h₁.1 p₁) (h₂.1 p₂) ≤ dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * t) := by
          calc dist (h₁.1 p₁) (h₂.1 p₂)
            _ ≤ dist (h₁.1 p₁) (h₁.1 p₂) + dist (h₁.1 p₂) (h₂.1 p₂) := dist_triangle _ _ _
            _ ≤ ‖p₁ - p₂‖ + dist h₁.1 h₂.1 := by
                gcongr
                · simpa [dist_eq_norm] using h₁.2.dist_le_mul p₁ p₂
                · exact BoundedContinuousFunction.dist_coe_le_dist p₂
            _ ≤ dist h₁.1 h₂.1 * (Real.exp (ε * (L_F : ℝ) * t) - 1) + dist h₁.1 h₂.1 := by gcongr
            _ = dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * t) := by ring
        have hp_dist : dist (p₁, h₁.1 p₁) (p₂, h₂.1 p₂) ≤
            dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * t) := by
          rw [Prod.dist_eq, max_le_iff]
          exact ⟨hp1', hp2⟩
        have hG_diff : |G_fast (p₁, h₁.1 p₁) - G_fast (p₂, h₂.1 p₂)| ≤
            (L_G : ℝ) * (dist h₁.1 h₂.1 * Real.exp (ε * (L_F : ℝ) * t)) :=
          (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp_dist L_G.coe_nonneg)
        calc Real.exp (-lam * t) * (ε * |G_fast (p₁, h₁.1 p₁) - G_fast (p₂, h₂.1 p₂)|)
          _ ≤ Real.exp (-lam * t) * (ε * ((L_G : ℝ) * (dist h₁.1 h₂.1 *
                Real.exp (ε * (L_F : ℝ) * t)))) := by gcongr
          _ = ε * (L_G : ℝ) * dist h₁.1 h₂.1 *
                (Real.exp (-lam * t) * Real.exp (ε * (L_F : ℝ) * t)) := by ring
          _ = ε * (L_G : ℝ) * dist h₁.1 h₂.1 * Real.exp (-(lam - ε * (L_F : ℝ)) * t) := by
              rw [← Real.exp_add]
              congr 2
              ring
    _ = (ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ))) * dist h₁.1 h₂.1 := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hK]
        ring

private lemma contractingWith_slowManifoldOp {F_slow : U × ℝ → U} {G_fast : U × ℝ → ℝ}
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    ContractingWith ((2 * ε * (L_G : ℝ) / lam).toNNReal)
      (slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall) := by
  have hlt1 : (2 * ε * (L_G : ℝ) / lam).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one, div_lt_one hlam]
    nlinarith [hε, L_F.coe_nonneg]
  refine ⟨hlt1, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hhalf : lam / 2 ≤ lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hcoeff : ε * (L_G : ℝ) / (lam - ε * (L_F : ℝ)) ≤ 2 * ε * (L_G : ℝ) / lam :=
    (div_le_div_of_nonneg_left (mul_nonneg hε L_G.coe_nonneg) (by positivity) hhalf).trans_eq
      (by ring)
  exact (dist_slowManifoldOp_le hlam hε hLF hMG hLG hsmall h₁ h₂).trans
    (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)

end LyapunovPerronConstruction

/-! ### Scalar-fast normally hyperbolic slow manifold theorem -/

section SlowManifoldMain

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Existence and uniqueness of the globally `1`-Lipschitz bounded continuous solution to the
Lyapunov–Perron improper integral fixed-point equation under `2 * ε * (L_F + L_G) < lam`. -/
theorem existsUnique_slowManifoldGraph_integral (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    ∃! h : U →ᵇ ℝ, ∃ hh : LipschitzWith (1 : ℝ≥0) h,
      ∀ u₀ : U, h u₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        (ε * G_fast (ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
            (lipschitzWith_slowGraphField hε hLF hh) u₀ (-t),
          h (ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
            (lipschitzWith_slowGraphField hε hLF hh) u₀ (-t)))) := by
  have : CompleteSpace {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} :=
    isClosed_lipschitzWith_one.completeSpace_coe
  have : Nonempty {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} :=
    ⟨⟨0, (LipschitzWith.const 0).weaken zero_le_one⟩⟩
  let hcontr := contractingWith_slowManifoldOp hlam hε hLF hMG hLG hsmall
  let fp := hcontr.fixedPoint _
  refine ⟨fp.1, ⟨fp.2, fun u₀ ↦ ?_⟩, ?_⟩
  · have hfix := congrArg (fun x : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} ↦ x.1 u₀)
      hcontr.fixedPoint_isFixedPt
    exact hfix.symm
  · rintro h' ⟨hh', heq'⟩
    have hfix' : slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall ⟨h', hh'⟩ =
        ⟨h', hh'⟩ := by
      ext u₀
      exact (heq' u₀).symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hfix')

/-- The canonical invariant slow-manifold graph `h : U →ᵇ ℝ` obtained as the unique fixed point
of the Lyapunov–Perron contraction on `{h : U →ᵇ ℝ | LipschitzWith 1 h}` under
`2 * ε * (L_F + L_G) < lam`. -/
noncomputable def slowManifoldGraph (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) : U →ᵇ ℝ :=
  (existsUnique_slowManifoldGraph_integral F_slow G_fast hlam hε hLF hMG hLG hsmall).choose

/-- `Dynamics.slowManifoldGraph` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_slowManifoldGraph (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    LipschitzWith (1 : ℝ≥0) (slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall) :=
  (existsUnique_slowManifoldGraph_integral
    F_slow G_fast hlam hε hLF hMG hLG hsmall).choose_spec.1.1

/-- `Dynamics.slowManifoldGraph` satisfies the Lyapunov–Perron improper integral fixed-point
equation at every base point `u₀ : U`. -/
theorem slowManifoldGraph_eq_integral (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u₀ : U) :
    let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    let hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    let Φ := ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
      (lipschitzWith_slowGraphField hε hLF hh)
    h u₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (ε * G_fast (Φ u₀ (-t), h (Φ u₀ (-t)))) :=
  (existsUnique_slowManifoldGraph_integral
    F_slow G_fast hlam hε hLF hMG hLG hsmall).choose_spec.1.2 u₀

/-- `O(ε)` sup-norm bound on `Dynamics.slowManifoldGraph`: `‖h‖ ≤ ε * M_G / lam`. -/
theorem norm_slowManifoldGraph_le (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    ‖slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall‖ ≤ ε * M_G / lam := by
  have hMG0 : 0 ≤ M_G := (abs_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun u₀ ↦ ?_
  let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hfix := slowManifoldGraph_eq_integral F_slow G_fast hlam hε hLF hMG hLG hsmall u₀
  rw [Real.norm_eq_abs, hfix]
  exact abs_slowManifoldOpFun_le hlam hε hLF hMG ⟨h, hh⟩ u₀

/-- Pointwise `O(ε)` bound on `Dynamics.slowManifoldGraph`: `|h u| ≤ ε * M_G / lam`. -/
theorem abs_slowManifoldGraph_le (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u : U) :
    |slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u| ≤ ε * M_G / lam :=
  ((slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall).norm_coe_le_norm u).trans
    (norm_slowManifoldGraph_le F_slow G_fast hlam hε hLF hMG hLG hsmall)

/-- `O(ε)` Lipschitz regularity of `Dynamics.slowManifoldGraph`:
`h` is `(2 * ε * L_G / lam)`-Lipschitz. -/
theorem lipschitzWith_slowManifoldGraph (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    LipschitzWith ((2 * ε * (L_G : ℝ) / lam).toNNReal)
      (slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall) := by
  let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hfun : (h : U → ℝ) = slowManifoldOpFun F_slow G_fast lam ε hε hLF ⟨h, hh⟩ := by
    ext u₀
    exact slowManifoldGraph_eq_integral F_slow G_fast hlam hε hLF hMG hLG hsmall u₀
  rw [hfun]
  exact lipschitzWith_slowManifoldOpFun hlam hε hLF hMG hLG hsmall ⟨h, hh⟩

/-- Pointwise `O(ε)` Lipschitz increment bound on `Dynamics.slowManifoldGraph`:
`|h u₁ - h u₂| ≤ (2 * L_G / lam) * ε * ‖u₁ - u₂‖`. -/
theorem abs_slowManifoldGraph_sub_le (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    (u₁ u₂ : U) :
    |slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u₁ -
        slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u₂| ≤
      (2 * (L_G : ℝ) / lam) * ε * ‖u₁ - u₂‖ := by
  have hlip :=
    (lipschitzWith_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall).dist_le_mul u₁ u₂
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm] at hlip
  exact hlip.trans_eq (by ring)

/-- **Exact flow invariance of `Dynamics.slowManifoldGraph`**: for every global solution `u : ℝ → U`
of the reduced slow equation `u'(s) = ε • F_slow (u s, h (u s))`, the lifted fast coordinate
`s ↦ h (u s)` solves `d/ds h(u(s)) = -lam * h (u s) + ε * G_fast (u s, h (u s))` everywhere on `ℝ`.
-/
theorem hasDerivAt_slowManifoldGraph_comp (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {u : ℝ → U}
    (hu : ∀ s : ℝ, HasDerivAt u
      (ε • F_slow (u s, slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall (u s))) s)
    (s : ℝ) :
    let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    HasDerivAt (fun τ ↦ h (u τ)) (-lam * h (u s) + ε * G_fast (u s, h (u s))) s := by
  intro h
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  let v_h : U → U := fun x ↦ ε • F_slow (x, h x)
  have hv_h := lipschitzWith_slowGraphField hε hLF hh
  have hflow : ∀ s₀ τ : ℝ, ODE.globalSolution v_h hv_h (u s₀) τ = u (s₀ + τ) := by
    intro s₀ τ
    have hγ : ∀ r : ℝ, HasDerivAt (fun r' ↦ u (s₀ + r')) (v_h (u (s₀ + r))) r := fun r ↦ by
      simpa [Function.comp_def] using
        (hu (s₀ + r)).scomp r ((hasDerivAt_id r).const_add s₀)
    have heq := ODE.eq_globalSolution v_h hv_h hγ
    simpa only [add_zero] using (congrFun heq τ).symm
  let ψ : ℝ → ℝ := fun σ ↦ Real.exp (lam * σ) * (ε * G_fast (u σ, h (u σ)))
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hψ_cont : Continuous ψ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hLG.continuous.comp (hu_cont.prodMk (h.continuous.comp hu_cont))))
  have hψ_int : ∀ a : ℝ, IntegrableOn ψ (Iic a) := by
    intro a
    have hMG0 : 0 ≤ M_G := (abs_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
    refine ((integrableOn_exp_mul_Iic hlam a).const_mul (ε * M_G)).mono'
      hψ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with σ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
    calc Real.exp (lam * σ) * (ε * |G_fast (u σ, h (u σ))|)
      _ ≤ Real.exp (lam * σ) * (ε * M_G) := by gcongr; exact hMG _
      _ = ε * M_G * Real.exp (lam * σ) := by ring
  let I : ℝ → ℝ := fun a ↦ ∫ σ in Iic a, ψ σ
  have hrep : ∀ s₀ : ℝ, h (u s₀) = Real.exp (-lam * s₀) * I s₀ := by
    intro s₀
    have hint_eq := slowManifoldGraph_eq_integral F_slow G_fast hlam hε hLF hMG hLG hsmall (u s₀)
    dsimp only at hint_eq
    have hrewrite : (fun t : ℝ ↦ Real.exp (-lam * t) * (ε * G_fast
        (ODE.globalSolution v_h hv_h (u s₀) (-t),
          h (ODE.globalSolution v_h hv_h (u s₀) (-t))))) =
        fun t : ℝ ↦ Real.exp (-lam * s₀) * ψ (s₀ - t) := by
      ext t
      rw [hflow s₀ (-t), ← sub_eq_add_neg]
      dsimp only [ψ]
      have hexp : Real.exp (-lam * t) = Real.exp (-lam * s₀) * Real.exp (lam * (s₀ - t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp, mul_assoc]
    rw [hint_eq, hrewrite, integral_const_mul]
    congr 1
    have hneg : ∫ t in Ioi (0 : ℝ), ψ (s₀ - t) = ∫ x in Iic (0 : ℝ), ψ (s₀ + x) := by
      simpa only [sub_eq_add_neg, neg_zero] using
        integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ ψ (s₀ + x))
    rw [hneg]
    let e : MeasurableEmbedding (fun x : ℝ ↦ s₀ + x) :=
      (Homeomorph.addLeft s₀).measurableEmbedding
    have hmap := e.setIntegral_map (μ := volume) ψ (Iic s₀)
    rw [MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ))
      s₀] at hmap
    have hpre : (fun x : ℝ ↦ s₀ + x) ⁻¹' Iic s₀ = Iic (0 : ℝ) := by
      ext x
      simp
    rw [hpre] at hmap
    exact hmap.symm
  have hI_deriv : HasDerivAt I (ψ s) s := by
    have hI_eq : I = fun a ↦ I 0 + ∫ σ in (0 : ℝ)..a, ψ σ := by
      ext a
      rw [← intervalIntegral.integral_Iic_sub_Iic (hψ_int 0) (hψ_int a)]
      ring
    have hprim : HasDerivAt (fun a ↦ ∫ σ in (0 : ℝ)..a, ψ σ) (ψ s) s :=
      intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable _ _)
        (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
    exact (hprim.const_add (I 0)).congr_of_eventuallyEq (.of_forall fun a ↦ congrFun hI_eq a)
  have hexp_deriv : HasDerivAt (fun a ↦ Real.exp (-lam * a)) (-lam * Real.exp (-lam * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
  have hmul_deriv : HasDerivAt (fun a ↦ Real.exp (-lam * a) * I a)
      (-lam * Real.exp (-lam * s) * I s + Real.exp (-lam * s) * ψ s) s :=
    hexp_deriv.mul hI_deriv
  have hprod := hmul_deriv.congr_of_eventuallyEq (.of_forall fun a ↦ hrep a)
  have hexp1 : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
    rw [← Real.exp_add]
    simp
  have hd_eq : -lam * Real.exp (-lam * s) * I s + Real.exp (-lam * s) * ψ s =
      -lam * h (u s) + ε * G_fast (u s, h (u s)) := by
    calc -lam * Real.exp (-lam * s) * I s + Real.exp (-lam * s) * ψ s
      _ = -lam * (Real.exp (-lam * s) * I s) +
            (Real.exp (-lam * s) * Real.exp (lam * s)) * (ε * G_fast (u s, h (u s))) := by
          dsimp only [ψ]
          ring
      _ = -lam * h (u s) + ε * G_fast (u s, h (u s)) := by
          rw [← hrep s, hexp1, one_mul]
  rwa [hd_eq] at hprod

/-- **Slow-time repelling flow invariance corollary**: for `ε > 0`, if `u : ℝ → U` solves the
reversed slow-time reduced ODE `u'(ζ) = -F_slow (u ζ, h (u ζ))`, then `q(ζ) = h (u ζ)` solves
`q'(ζ) = ε⁻¹ * (lam * q ζ) - G_fast (u ζ, q ζ)` (i.e. `ε * q'(ζ) = lam * q ζ - ε * G_fast`). -/
theorem hasDerivAt_slowManifoldGraph_comp_slowTime_neg (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 < ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {u : ℝ → U}
    (hu : ∀ ζ : ℝ, HasDerivAt u
      (-F_slow (u ζ, slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall (u ζ))) ζ)
    (ζ : ℝ) :
    let h := slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall
    HasDerivAt (fun τ ↦ h (u τ))
      (ε⁻¹ * (lam * h (u ζ)) - G_fast (u ζ, h (u ζ))) ζ := by
  intro h
  let u_fast : ℝ → U := fun s ↦ u (-ε * s)
  have hu_fast : ∀ s : ℝ, HasDerivAt u_fast
      (ε • F_slow (u_fast s, h (u_fast s))) s := fun s ↦ by
    have hmul : HasDerivAt (fun r : ℝ ↦ -ε * r) (-ε) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε)
    have hcomp := (hu (-ε * s)).scomp s hmul
    simpa [u_fast, Function.comp_def, neg_smul, smul_neg, neg_neg] using hcomp
  have hcomp := hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε.le hLF hMG hLG hsmall
    hu_fast (-(ε⁻¹ * ζ))
  have hmul : HasDerivAt (fun r : ℝ ↦ -(ε⁻¹ * r)) (-ε⁻¹) ζ := by
    simpa [neg_mul] using (hasDerivAt_id ζ).const_mul (-ε⁻¹)
  have hres := hcomp.scomp ζ hmul
  have hu_eq : (fun r : ℝ ↦ h (u_fast (-(ε⁻¹ * r)))) = fun r ↦ h (u r) := by
    ext r
    have hmul_id : -ε * -(ε⁻¹ * r) = r := by field_simp [hε.ne']
    dsimp only [u_fast]
    rw [hmul_id]
  dsimp only [Function.comp_def] at hres
  rw [hu_eq] at hres
  convert hres using 1
  simp only [u_fast, smul_eq_mul]
  have harg : -ε * -(ε⁻¹ * ζ) = ζ := by field_simp [hε.ne']
  rw [harg]
  calc ε⁻¹ * (lam * h (u ζ)) - G_fast (u ζ, h (u ζ))
    _ = ε⁻¹ * (lam * h (u ζ)) - (ε⁻¹ * ε) * G_fast (u ζ, h (u ζ)) := by
        rw [inv_mul_cancel₀ hε.ne', one_mul]
    _ = _ := by ring

/-- Scaled form of `Dynamics.hasDerivAt_slowManifoldGraph_comp_slowTime_neg`: for `ε > 0`,
`ε * (h ∘ u)'(ζ) = lam * h (u ζ) - ε * G_fast (u ζ, h (u ζ))`. -/
theorem hasDerivAt_mul_slowManifoldGraph_comp_slowTime_neg (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 < ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {u : ℝ → U}
    (hu : ∀ ζ : ℝ, HasDerivAt u
      (-F_slow (u ζ, slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall (u ζ))) ζ)
    (ζ : ℝ) :
    let h := slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall
    HasDerivAt (fun τ ↦ ε * h (u τ))
      (lam * h (u ζ) - ε * G_fast (u ζ, h (u ζ))) ζ := by
  intro h
  have hd := (hasDerivAt_slowManifoldGraph_comp_slowTime_neg F_slow G_fast hlam hε hLF hMG hLG
    hsmall hu ζ).const_mul ε
  convert hd using 1
  dsimp only [h]
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- **Slow-time forward flow invariance corollary**: for `ε > 0`, if `u : ℝ → U` solves
`u'(ζ) = F_slow (u ζ, h (u ζ))`, then `q(ζ) = h (u ζ)` solves
`q'(ζ) = -(ε⁻¹ * (lam * q ζ)) + G_fast (u ζ, q ζ)`. -/
theorem hasDerivAt_slowManifoldGraph_comp_slowTime_pos (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 < ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {u : ℝ → U}
    (hu : ∀ ζ : ℝ, HasDerivAt u
      (F_slow (u ζ, slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall (u ζ))) ζ)
    (ζ : ℝ) :
    let h := slowManifoldGraph F_slow G_fast hlam hε.le hLF hMG hLG hsmall
    HasDerivAt (fun τ ↦ h (u τ))
      (-(ε⁻¹ * (lam * h (u ζ))) + G_fast (u ζ, h (u ζ))) ζ := by
  intro h
  let u_fast : ℝ → U := fun s ↦ u (ε * s)
  have hu_fast : ∀ s : ℝ, HasDerivAt u_fast
      (ε • F_slow (u_fast s, h (u_fast s))) s := fun s ↦ by
    have hmul : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    simpa [u_fast, Function.comp_def] using (hu (ε * s)).scomp s hmul
  have hcomp := hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε.le hLF hMG hLG hsmall
    hu_fast (ε⁻¹ * ζ)
  have hmul : HasDerivAt (fun r : ℝ ↦ ε⁻¹ * r) ε⁻¹ ζ := by
    simpa using (hasDerivAt_id ζ).const_mul ε⁻¹
  have hres := hcomp.scomp ζ hmul
  have hu_eq : (fun r : ℝ ↦ h (u_fast (ε⁻¹ * r))) = fun r ↦ h (u r) := by
    ext r
    have hmul_id : ε * (ε⁻¹ * r) = r := by field_simp [hε.ne']
    dsimp only [u_fast]
    rw [hmul_id]
  dsimp only [Function.comp_def] at hres
  rw [hu_eq] at hres
  convert hres using 1
  simp only [u_fast, smul_eq_mul]
  have harg : ε * (ε⁻¹ * ζ) = ζ := by field_simp [hε.ne']
  rw [harg]
  calc -(ε⁻¹ * (lam * h (u ζ))) + G_fast (u ζ, h (u ζ))
    _ = -(ε⁻¹ * (lam * h (u ζ))) + (ε⁻¹ * ε) * G_fast (u ζ, h (u ζ)) := by
        rw [inv_mul_cancel₀ hε.ne', one_mul]
    _ = _ := by ring

/-- **Dynamical uniqueness**: any `1`-Lipschitz bounded continuous function `h̃ : U →ᵇ ℝ` whose
graph is invariant along global solutions of `u'(s) = ε • F_slow (u s, h̃ (u s))` coincides with
`Dynamics.slowManifoldGraph`. -/
theorem slowManifoldGraph_eq_of_hasDerivAt (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {h_tilde : U →ᵇ ℝ} (hh_lip : LipschitzWith (1 : ℝ≥0) h_tilde)
    (hinv : ∀ u : ℝ → U, (∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h_tilde (u s))) s) →
      ∀ s : ℝ, HasDerivAt (fun τ ↦ h_tilde (u τ))
        (-lam * h_tilde (u s) + ε * G_fast (u s, h_tilde (u s))) s) :
    h_tilde = slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall := by
  have hfix_tilde : slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall ⟨h_tilde, hh_lip⟩ =
      ⟨h_tilde, hh_lip⟩ := by
    ext u₀
    change slowManifoldOpFun F_slow G_fast lam ε hε hLF ⟨h_tilde, hh_lip⟩ u₀ = h_tilde u₀
    let Φ : ℝ → U := fun s ↦ slowGraphFlow F_slow ε hε hLF ⟨h_tilde, hh_lip⟩ u₀ s
    have hΦ_deriv : ∀ s, HasDerivAt Φ (ε • F_slow (Φ s, h_tilde (Φ s))) s :=
      fun s ↦ ODE.hasDerivAt_globalSolution _ _ u₀ s
    have hcomp := hinv Φ hΦ_deriv
    let F : ℝ → ℝ := fun t ↦ -Real.exp (-lam * t) * h_tilde (Φ (-t))
    have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
        (Real.exp (-lam * t) * (ε * G_fast (Φ (-t), h_tilde (Φ (-t))))) t := by
      intro t _
      have hexp : HasDerivAt (fun x ↦ -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := by
        simpa [neg_mul, mul_comm] using (((hasDerivAt_id t).const_mul (-lam)).exp).const_mul (-1)
      have hhm : HasDerivAt (fun x ↦ h_tilde (Φ (-x)))
          (-(-lam * h_tilde (Φ (-t)) + ε * G_fast (Φ (-t), h_tilde (Φ (-t))))) t := by
        have hmul : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
        simpa [Function.comp_def, neg_one_smul, smul_eq_mul] using (hcomp (-t)).scomp t hmul
      convert hexp.mul hhm using 1
      ring
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * ‖h_tilde‖) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).mul_const ‖h_tilde‖
      refine squeeze_zero_norm (fun t ↦ ?_) h0
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (h_tilde.norm_coe_le_norm _) (Real.exp_pos _).le
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      (integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous ⟨h_tilde, hh_lip⟩ u₀) hF_tend
    have hF0 : F 0 = -h_tilde u₀ := by
      simp [F, Φ, slowGraphFlow]
    rw [hF0, zero_sub, neg_neg] at hint
    exact hint
  have huniq := (existsUnique_slowManifoldGraph_integral
      F_slow G_fast hlam hε hLF hMG hLG hsmall).choose_spec.2 h_tilde ⟨hh_lip, fun u₀ ↦ ?_⟩
  · exact huniq
  · exact (congrArg (fun x : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} ↦ x.1 u₀)
      hfix_tilde).symm

/-- **Existence and uniqueness** of the globally `1`-Lipschitz bounded invariant slow manifold
graph under `2 * ε * (L_F + L_G) < lam`. -/
theorem existsUnique_slowManifoldGraph (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    ∃! h : U →ᵇ ℝ, LipschitzWith (1 : ℝ≥0) h ∧
      ∀ (u : ℝ → U), (∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h (u s))) s) →
        ∀ s : ℝ, HasDerivAt (fun τ ↦ h (u τ)) (-lam * h (u s) + ε * G_fast (u s, h (u s))) s :=
  ⟨slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall,
    ⟨lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall,
      fun _ hu s ↦ hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε hLF hMG hLG hsmall hu s⟩,
    fun _ ⟨hlip, hinv⟩ ↦
      slowManifoldGraph_eq_of_hasDerivAt F_slow G_fast hlam hε hLF hMG hLG hsmall hlip hinv⟩

/-- Existential small-`ε` wrapper for `Dynamics.existsUnique_slowManifoldGraph`: there exists
`ε₀ > 0` such that for all `ε ∈ Set.Ico 0 ε₀`, the slow manifold graph exists uniquely with
`‖h‖ ≤ ε * M_G / lam`, `O(ε)` Lipschitz regularity, and exact flow invariance. -/
theorem exists_slowManifoldGraph (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ico 0 ε₀,
      ∃! h : U →ᵇ ℝ, LipschitzWith (1 : ℝ≥0) h ∧
        (∀ u : U, |h u| ≤ ε * M_G / lam) ∧
        LipschitzWith ((2 * ε * (L_G : ℝ) / lam).toNNReal) h ∧
        ∀ (u : ℝ → U), (∀ s : ℝ, HasDerivAt u (ε • F_slow (u s, h (u s))) s) →
          ∀ s : ℝ, HasDerivAt (fun τ ↦ h (u τ)) (-lam * h (u s) + ε * G_fast (u s, h (u s))) s := by
  refine ⟨lam / (2 * ((L_F : ℝ) + (L_G : ℝ) + 1)), by positivity, fun ε hε ↦ ?_⟩
  have hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * ((L_F : ℝ) + (L_G : ℝ) + 1))).mp hε.2
    nlinarith [hε.1]
  refine ⟨slowManifoldGraph F_slow G_fast hlam hε.1 hLF hMG hLG hsmall,
    ⟨lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε.1 hLF hMG hLG hsmall,
      abs_slowManifoldGraph_le F_slow G_fast hlam hε.1 hLF hMG hLG hsmall,
      lipschitzWith_slowManifoldGraph F_slow G_fast hlam hε.1 hLF hMG hLG hsmall,
      fun _ hu s ↦ hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε.1 hLF hMG hLG
        hsmall hu s⟩,
    fun _ ⟨hlip, _, _, hinv⟩ ↦
      slowManifoldGraph_eq_of_hasDerivAt F_slow G_fast hlam hε.1 hLF hMG hLG hsmall hlip hinv⟩

/-- Bridge to `Dynamics.IsLocallyInvariantFor`: the graph `graphManifold h` of
`Dynamics.slowManifoldGraph` is globally invariant along every trajectory, and hence locally
invariant for `(q, u) ↦ (-lam * q + ε * G_fast (u, q), ε • F_slow (u, q))` on `ℝ × U`. -/
theorem isLocallyInvariantFor_graphManifold_slowManifoldGraph
    (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    IsLocallyInvariantFor
      (fun p : ℝ × U ↦ (-lam * p.1 + ε * G_fast (p.2, p.1), ε • F_slow (p.2, p.1)))
      (graphManifold (slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall)) := by
  let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  let F_tot : ℝ × U → ℝ × U :=
    fun p ↦ (-lam * p.1 + ε * G_fast (p.2, p.1), ε • F_slow (p.2, p.1))
  have hF_lip : LipschitzWith (lam.toNNReal + ε.toNNReal * L_G + ε.toNNReal * L_F) F_tot := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    have hswap : dist (p₁.2, p₁.1) (p₂.2, p₂.1) = dist p₁ p₂ := by
      simp [Prod.dist_eq, max_comm]
    have h1 : dist (-lam * p₁.1 + ε * G_fast (p₁.2, p₁.1))
        (-lam * p₂.1 + ε * G_fast (p₂.2, p₂.1)) ≤
        (lam + ε * (L_G : ℝ)) * dist p₁ p₂ := by
      rw [Real.dist_eq]
      have hsub : (-lam * p₁.1 + ε * G_fast (p₁.2, p₁.1)) -
          (-lam * p₂.1 + ε * G_fast (p₂.2, p₂.1)) =
          -lam * (p₁.1 - p₂.1) + ε * (G_fast (p₁.2, p₁.1) - G_fast (p₂.2, p₂.1)) := by ring
      rw [hsub]
      calc |-lam * (p₁.1 - p₂.1) + ε * (G_fast (p₁.2, p₁.1) - G_fast (p₂.2, p₂.1))|
        _ ≤ |-lam * (p₁.1 - p₂.1)| + |ε * (G_fast (p₁.2, p₁.1) - G_fast (p₂.2, p₂.1))| :=
            abs_add_le _ _
        _ = lam * dist p₁.1 p₂.1 + ε * dist (G_fast (p₁.2, p₁.1)) (G_fast (p₂.2, p₂.1)) := by
            rw [abs_mul, abs_neg, abs_of_pos hlam, abs_mul, abs_of_nonneg hε, Real.dist_eq,
              Real.dist_eq]
        _ ≤ lam * dist p₁ p₂ + ε * ((L_G : ℝ) * dist p₁ p₂) := by
            gcongr
            · exact le_max_left _ _
            · simpa [hswap] using hLG.dist_le_mul (p₁.2, p₁.1) (p₂.2, p₂.1)
        _ = (lam + ε * (L_G : ℝ)) * dist p₁ p₂ := by ring
    have h2 : dist (ε • F_slow (p₁.2, p₁.1)) (ε • F_slow (p₂.2, p₂.1)) ≤
        (ε * (L_F : ℝ)) * dist p₁ p₂ := by
      have h0 : dist (F_slow (p₁.2, p₁.1)) (F_slow (p₂.2, p₂.1)) ≤ (L_F : ℝ) * dist p₁ p₂ := by
        simpa [hswap] using hLF.dist_le_mul (p₁.2, p₁.1) (p₂.2, p₂.1)
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε]
      rw [dist_eq_norm] at h0
      exact (mul_le_mul_of_nonneg_left h0 hε).trans_eq (by ring)
    push_cast
    rw [Real.coe_toNNReal lam hlam.le, Real.coe_toNNReal ε hε]
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [hε, L_F.coe_nonneg]) dist_nonneg),
      h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [hε, hlam.le, L_G.coe_nonneg])
        dist_nonneg)⟩
  refine isLocallyInvariantFor_of_global fun γ hγ h0 t ↦ ?_
  rw [mem_graphManifold_iff] at h0 ⊢
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  let u_red : ℝ → U := ODE.globalSolution (fun u ↦ ε • F_slow (u, h u))
    (lipschitzWith_slowGraphField hε hLF hh) (γ 0).2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u_red (ε • F_slow (u_red s, h (u_red s))) s :=
    fun s ↦ ODE.hasDerivAt_globalSolution _ _ (γ 0).2 s
  have hq_deriv := hasDerivAt_slowManifoldGraph_comp F_slow G_fast hlam hε hLF hMG hLG hsmall
    hu_deriv
  let γ_lift : ℝ → ℝ × U := fun s ↦ (h (u_red s), u_red s)
  have hγ_lift : ∀ s : ℝ, HasDerivAt γ_lift (F_tot (γ_lift s)) s :=
    fun s ↦ (hq_deriv s).prodMk (hu_deriv s)
  have heq : γ = γ_lift := by
    have h1 := ODE.eq_globalSolution F_tot hF_lip hγ
    have h2 := ODE.eq_globalSolution F_tot hF_lip hγ_lift
    have h0_eq : γ 0 = γ_lift 0 := by
      apply Prod.ext
      · dsimp [γ_lift, u_red]
        rw [ODE.globalSolution_zero]
        exact h0
      · dsimp [γ_lift, u_red]
        rw [ODE.globalSolution_zero]
    rw [h1, h2, h0_eq]
  rw [heq]

/-- **Equilibrium preservation**: if `uStar : U` satisfies `F_slow (uStar, 0) = 0` and
`G_fast (uStar, 0) = 0`, then `slowManifoldGraph ... uStar = 0`. -/
theorem slowManifoldGraph_eq_zero_of_eq_zero (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {uStar : U} (hF0 : F_slow (uStar, 0) = 0) (hG0 : G_fast (uStar, 0) = 0) :
    slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall uStar = 0 := by
  have : CompleteSpace {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} :=
    isClosed_lipschitzWith_one.completeSpace_coe
  let z₀ : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} :=
    ⟨0, (LipschitzWith.const 0).weaken zero_le_one⟩
  have : Nonempty {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} := ⟨z₀⟩
  let T := slowManifoldOp F_slow G_fast hlam hε hLF hMG hLG hsmall
  let hcontr := contractingWith_slowManifoldOp hlam hε hLF hMG hLG hsmall
  let S : Set {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} := {h | h.1 uStar = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq ((BoundedContinuousFunction.lipschitz_eval_const uStar).continuous.comp
      continuous_subtype_val) continuous_const
  have hS_maps : MapsTo T S S := by
    intro h hh
    have hhu : h.1 uStar = 0 := hh
    have h_const : ∀ s : ℝ,
        HasDerivAt (fun _ : ℝ ↦ uStar) (ε • F_slow (uStar, h.1 uStar)) s := fun s ↦ by
      rw [hhu, hF0, smul_zero]
      exact hasDerivAt_const s uStar
    have hflow : ∀ s : ℝ, slowGraphFlow F_slow ε hε hLF h uStar s = uStar := fun s ↦ by
      have heq := ODE.eq_globalSolution (fun u ↦ ε • F_slow (u, h.1 u))
        (lipschitzWith_slowGraphField hε hLF h.2) h_const
      exact (congrFun heq s).symm
    change slowManifoldOpFun F_slow G_fast lam ε hε hLF h uStar = 0
    simp only [slowManifoldOpFun, hflow, hhu, hG0, mul_zero, integral_zero]
  have h0S : z₀ ∈ S := rfl
  have htend := hcontr.tendsto_iterate_fixedPoint z₀
  have hmem_iter : ∀ n : ℕ, T^[n] z₀ ∈ S := by
    intro n
    induction n with
    | zero => exact h0S
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hS_maps ih
  have hmem_fp := hS_closed.mem_of_tendsto htend (Eventually.of_forall hmem_iter)
  let fp := hcontr.fixedPoint T
  have heq : fp.1 = slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall :=
    (existsUnique_slowManifoldGraph_integral
      F_slow G_fast hlam hε hLF hMG hLG hsmall).choose_spec.2 fp.1 ⟨fp.2, fun u₀ ↦ by
        have hfix := congrArg (fun x : {h : U →ᵇ ℝ // LipschitzWith (1 : ℝ≥0) h} ↦ x.1 u₀)
          hcontr.fixedPoint_isFixedPt
        exact hfix.symm⟩
  rw [← heq]
  exact hmem_fp

end SlowManifoldMain

/-! ### First-order `O(ε²)` asymptotic expansion -/

section AsymptoticExpansion

/-- First-order asymptotic remainder `r(u) = h(u) - (ε / lam) * G_fast (u, 0)` of the slow manifold
graph relative to its leading `O(ε)` approximation. -/
noncomputable def slowManifoldRemainder {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u : U) : ℝ :=
  slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u - (ε / lam) * G_fast (u, 0)

/-- Definitional equality for `Dynamics.slowManifoldRemainder`. -/
lemma slowManifoldRemainder_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) :
    slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall =
      fun u ↦ slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u -
        (ε / lam) * G_fast (u, 0) :=
  rfl

/-- Pointwise evaluation of `Dynamics.slowManifoldRemainder`. -/
@[simp, grind =]
lemma slowManifoldRemainder_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u : U) :
    slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u =
      slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall u - (ε / lam) * G_fast (u, 0) :=
  rfl

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Integral representation of `Dynamics.slowManifoldRemainder`:
`r(u) = ∫ t in Ioi 0, exp (-lam * t) * (ε * (G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)))`. -/
theorem slowManifoldRemainder_eq_integral (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u : U) :
    let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    let hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
    let Φ := ODE.globalSolution (fun x ↦ ε • F_slow (x, h x))
      (lipschitzWith_slowGraphField hε hLF hh)
    slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        (ε * (G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0))) := by
  intro h hh Φ
  have h1 := slowManifoldGraph_eq_integral F_slow G_fast hlam hε hLF hMG hLG hsmall u
  dsimp only at h1
  have h2 : (ε / lam) * G_fast (u, 0) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (ε * G_fast (u, 0)) := by
    rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam]
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) *
      (ε * G_fast (Φ u (-t), h (Φ u (-t))))) (Ioi 0) :=
    integrableOn_slowManifoldOp hlam hε hLF hMG hLG.continuous ⟨h, hh⟩ u
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (ε * G_fast (u, 0))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hlam).mul_const _
  rw [slowManifoldRemainder_apply, h1, h2, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- **Uniform `O(ε²)` asymptotic expansion**:
`|h u - (ε / lam) * G_fast (u, 0)| ≤ (L_G * (M_F + M_G) / lam ^ 2) * ε ^ 2`. -/
theorem abs_slowManifoldRemainder_le (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_F M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hMF : ∀ p, ‖F_slow p‖ ≤ M_F) (hLF : LipschitzWith L_F F_slow)
    (hMG : ∀ p, |G_fast p| ≤ M_G) (hLG : LipschitzWith L_G G_fast)
    (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam) (u : U) :
    |slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u| ≤
      ((L_G : ℝ) * (M_F + M_G) / lam ^ 2) * ε ^ 2 := by
  let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  let v_h : U → U := fun x ↦ ε • F_slow (x, h x)
  have hv_h := lipschitzWith_slowGraphField hε hLF hh
  let Φ := ODE.globalSolution v_h hv_h
  have hMF0 : 0 ≤ M_F := (norm_nonneg (F_slow (0, 0))).trans (hMF (0, 0))
  have hMG0 : 0 ≤ M_G := (abs_nonneg (G_fast (0, 0))).trans (hMG (0, 0))
  have hΦ_drift : ∀ t ≥ (0 : ℝ), ‖Φ u (-t) - u‖ ≤ ε * M_F * t := by
    intro t ht
    have hint := ODE.globalSolution_eq_integral v_h hv_h u (-t)
    change Φ u (-t) = u + ∫ s in (0 : ℝ)..(-t), v_h (Φ u s) at hint
    rw [hint, add_sub_cancel_left]
    have hle : ‖∫ s in (0 : ℝ)..(-t), v_h (Φ u s)‖ ≤
        ∫ s in (-t)..(0 : ℝ), ε * M_F := by
      rw [intervalIntegral.integral_symm (-t) 0, norm_neg]
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun s _ ↦ ?_)
        intervalIntegrable_const
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left (hMF _) hε
    have hconst : ∫ s in (-t)..(0 : ℝ), ε * M_F = ε * M_F * t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hle.trans_eq hconst
  have hbound : IntegrableOn (fun t : ℝ ↦ (ε ^ 2 * (L_G : ℝ) * M_F) * (t * Real.exp (-lam * t)) +
      (ε ^ 2 * (L_G : ℝ) * M_G / lam) * Real.exp (-lam * t)) (Ioi 0) :=
    ((integrableOn_mul_exp_neg_mul_Ioi hlam).const_mul _).add
      ((integrableOn_exp_neg_mul_Ioi hlam).const_mul _)
  calc |slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u|
    _ = ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
          (ε * (G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)))‖ := by
        rw [slowManifoldRemainder_eq_integral, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi (0 : ℝ),
          ((ε ^ 2 * (L_G : ℝ) * M_F) * (t * Real.exp (-lam * t)) +
            (ε ^ 2 * (L_G : ℝ) * M_G / lam) * Real.exp (-lam * t)) := by
        refine norm_integral_le_of_norm_le hbound ((ae_restrict_mem measurableSet_Ioi).mono
          fun t ht ↦ ?_)
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
        have hp1 : dist (Φ u (-t)) u ≤ ε * M_F * t := by
          rw [dist_eq_norm]; exact hΦ_drift t ht0
        have hp2 : dist (h (Φ u (-t))) 0 ≤ ε * M_G / lam := by
          rw [dist_zero_right, Real.norm_eq_abs]
          exact abs_slowManifoldGraph_le F_slow G_fast hlam hε hLF hMG hLG hsmall _
        have hmax : dist (Φ u (-t), h (Φ u (-t))) (u, (0 : ℝ)) ≤
            ε * M_F * t + ε * M_G / lam := by
          rw [Prod.dist_eq, max_le_iff]
          exact ⟨le_add_of_le_of_nonneg hp1 (by positivity),
            le_add_of_nonneg_of_le (by positivity) hp2⟩
        have hG_diff : |G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)| ≤
            (L_G : ℝ) * (ε * M_F * t + ε * M_G / lam) :=
          (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hmax L_G.coe_nonneg)
        calc Real.exp (-lam * t) * (ε * |G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)|)
          _ ≤ Real.exp (-lam * t) * (ε * ((L_G : ℝ) * (ε * M_F * t + ε * M_G / lam))) := by gcongr
          _ = ε ^ 2 * (L_G : ℝ) * M_F * (t * Real.exp (-lam * t)) +
              ε ^ 2 * (L_G : ℝ) * M_G / lam * Real.exp (-lam * t) := by ring
    _ = ((L_G : ℝ) * (M_F + M_G) / lam ^ 2) * ε ^ 2 := by
        have h_add := integral_add ((integrableOn_mul_exp_neg_mul_Ioi hlam).const_mul
            (ε ^ 2 * (L_G : ℝ) * M_F))
          ((integrableOn_exp_neg_mul_Ioi hlam).const_mul (ε ^ 2 * (L_G : ℝ) * M_G / lam))
        rw [h_add, integral_const_mul, integral_const_mul, integral_mul_exp_neg_mul_Ioi hlam,
          integral_exp_neg_mul_Ioi hlam]
        field_simp [hlam.ne']

/-- **Equilibrium-weighted `O(ε²)` asymptotic expansion**: if `F_slow (uStar, 0) = 0` and
`G_fast (uStar, 0) = 0`, then
`|h u - (ε / lam) * G_fast (u, 0)| ≤ (2 * L_G * (L_F + 2 * L_G) / lam ^ 2) * ε ^ 2 * ‖u - uStar‖`.
-/
theorem abs_slowManifoldRemainder_le_mul_norm (F_slow : U × ℝ → U) (G_fast : U × ℝ → ℝ)
    {lam ε M_G : ℝ} {L_F L_G : ℝ≥0} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hLF : LipschitzWith L_F F_slow) (hMG : ∀ p, |G_fast p| ≤ M_G)
    (hLG : LipschitzWith L_G G_fast) (hsmall : 2 * ε * ((L_F : ℝ) + (L_G : ℝ)) < lam)
    {uStar : U} (hF0 : F_slow (uStar, 0) = 0) (hG0 : G_fast (uStar, 0) = 0) (u : U) :
    |slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u| ≤
      (2 * (L_G : ℝ) * ((L_F : ℝ) + 2 * (L_G : ℝ)) / lam ^ 2) * ε ^ 2 * ‖u - uStar‖ := by
  let h := slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have hh := lipschitzWith_one_slowManifoldGraph F_slow G_fast hlam hε hLF hMG hLG hsmall
  have huStar : h uStar = 0 :=
    slowManifoldGraph_eq_zero_of_eq_zero F_slow G_fast hlam hε hLF hMG hLG hsmall hF0 hG0
  let v_h : U → U := fun x ↦ ε • F_slow (x, h x)
  have hv_h := lipschitzWith_slowGraphField hε hLF hh
  let Φ := ODE.globalSolution v_h hv_h
  have hv0 : v_h uStar = 0 := by simp [v_h, huStar, hF0]
  have hΦ_star : ∀ s : ℝ, Φ uStar s = uStar := fun s ↦ by
    have h_const : ∀ τ : ℝ, HasDerivAt (fun _ : ℝ ↦ uStar) (v_h ((fun _ : ℝ ↦ uStar) τ)) τ :=
      fun τ ↦ by rw [hv0]; exact hasDerivAt_const τ uStar
    exact (congrFun (ODE.eq_globalSolution v_h hv_h h_const) s).symm
  have hΦ_dist : ∀ s : ℝ, ‖Φ u s - uStar‖ ≤ ‖u - uStar‖ * Real.exp (ε * (L_F : ℝ) * |s|) :=
    fun s ↦ by
      have h0 := ODE.dist_globalSolution_le v_h hv_h u uStar s
      change dist (Φ u s) (Φ uStar s) ≤ dist u uStar * Real.exp (↑(ε.toNNReal * L_F) * |s|) at h0
      rwa [hΦ_star s, dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal ε hε] at h0
  have hΦ_drift : ∀ t ≥ (0 : ℝ), ‖Φ u (-t) - u‖ ≤
      ‖u - uStar‖ * (Real.exp (ε * (L_F : ℝ) * t) - 1) := by
    intro t ht
    let γ : ℝ → U := fun τ ↦ Φ u (-τ) - u
    have hcont : ContinuousOn γ (Icc 0 t) :=
      (((ODE.continuous_globalSolution_apply v_h hv_h u).comp continuous_neg).sub
        continuous_const).continuousOn
    have hderiv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt γ (-v_h (Φ u (-τ))) (Ici τ) τ := fun τ _ ↦ by
      have hd := (ODE.hasDerivAt_globalSolution v_h hv_h u (-τ)).scomp τ (hasDerivAt_id τ).neg
      simpa [γ, Function.comp_def, neg_one_smul] using (hd.sub_const u).hasDerivWithinAt
    have hbound : ∀ τ ∈ Ico 0 t, ‖-v_h (Φ u (-τ))‖ ≤
        (ε * (L_F : ℝ)) * ‖γ τ‖ + (ε * (L_F : ℝ)) * ‖u - uStar‖ := by
      intro τ _
      rw [norm_neg, show v_h (Φ u (-τ)) = v_h (Φ u (-τ)) - v_h uStar by rw [hv0, sub_zero]]
      have hlip := hv_h.dist_le_mul (Φ u (-τ)) uStar
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal ε hε] at hlip
      have htri : ‖Φ u (-τ) - uStar‖ ≤ ‖γ τ‖ + ‖u - uStar‖ := by
        rw [show Φ u (-τ) - uStar = γ τ + (u - uStar) by dsimp [γ]; abel]
        exact norm_add_le _ _
      exact hlip.trans (by nlinarith [mul_nonneg hε L_F.coe_nonneg])
    have hγ0 : ‖γ 0‖ ≤ 0 := by simp [γ, Φ]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hγ0 hbound t ⟨ht, le_rfl⟩
    rwa [sub_zero, gronwallBound_zero_mul_eq] at hgr
  have hK : 0 < lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hhalf : lam / 2 ≤ lam - ε * (L_F : ℝ) := by
    nlinarith [hε, L_F.coe_nonneg, L_G.coe_nonneg]
  have hbound : IntegrableOn (fun t : ℝ ↦
      (ε * (L_G : ℝ) * ‖u - uStar‖ * (1 + 2 * ε * (L_G : ℝ) / lam)) *
        Real.exp (-(lam - ε * (L_F : ℝ)) * t) -
      (ε * (L_G : ℝ) * ‖u - uStar‖) * Real.exp (-lam * t)) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi hK).const_mul _).sub
      ((integrableOn_exp_neg_mul_Ioi hlam).const_mul _)
  calc |slowManifoldRemainder F_slow G_fast hlam hε hLF hMG hLG hsmall u|
    _ = ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
          (ε * (G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)))‖ := by
        rw [slowManifoldRemainder_eq_integral, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioi (0 : ℝ),
          ((ε * (L_G : ℝ) * ‖u - uStar‖ * (1 + 2 * ε * (L_G : ℝ) / lam)) *
            Real.exp (-(lam - ε * (L_F : ℝ)) * t) -
          (ε * (L_G : ℝ) * ‖u - uStar‖) * Real.exp (-lam * t)) := by
        refine norm_integral_le_of_norm_le hbound ((ae_restrict_mem measurableSet_Ioi).mono
          fun t ht ↦ ?_)
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε]
        have hp1 : dist (Φ u (-t)) u ≤ ‖u - uStar‖ * (Real.exp (ε * (L_F : ℝ) * t) - 1) := by
          rw [dist_eq_norm]; exact hΦ_drift t ht0
        have hp2 : dist (h (Φ u (-t))) 0 ≤
            (2 * (L_G : ℝ) / lam) * ε * (‖u - uStar‖ * Real.exp (ε * (L_F : ℝ) * t)) := by
          rw [dist_zero_right, Real.norm_eq_abs,
            show h (Φ u (-t)) = h (Φ u (-t)) - h uStar by rw [huStar, sub_zero]]
          refine (abs_slowManifoldGraph_sub_le F_slow G_fast hlam hε hLF hMG hLG hsmall
            (Φ u (-t)) uStar).trans ?_
          gcongr
          simpa [abs_neg, abs_of_nonneg ht0] using hΦ_dist (-t)
        have hmax : dist (Φ u (-t), h (Φ u (-t))) (u, (0 : ℝ)) ≤
            ‖u - uStar‖ * ((1 + 2 * ε * (L_G : ℝ) / lam) * Real.exp (ε * (L_F : ℝ) * t) - 1) := by
          rw [Prod.dist_eq, max_le_iff]
          refine ⟨hp1.trans ?_, hp2.trans ?_⟩
          · have hexp_ge : 0 ≤ (2 * ε * (L_G : ℝ) / lam) * Real.exp (ε * (L_F : ℝ) * t) := by
              positivity
            nlinarith [norm_nonneg (u - uStar)]
          · have hle : 0 ≤ ‖u - uStar‖ * (Real.exp (ε * (L_F : ℝ) * t) - 1) :=
              mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
            linarith [show 2 * (L_G : ℝ) / lam * ε * (‖u - uStar‖ * Real.exp (ε * (L_F : ℝ) * t)) =
              ‖u - uStar‖ * ((2 * ε * (L_G : ℝ) / lam) * Real.exp (ε * (L_F : ℝ) * t)) by ring]
        have hG_diff : |G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)| ≤
            (L_G : ℝ) * (‖u - uStar‖ *
              ((1 + 2 * ε * (L_G : ℝ) / lam) * Real.exp (ε * (L_F : ℝ) * t) - 1)) :=
          (hLG.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hmax L_G.coe_nonneg)
        have hexp_split : Real.exp (-lam * t) * Real.exp (ε * (L_F : ℝ) * t) =
            Real.exp (-(lam - ε * (L_F : ℝ)) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-lam * t) * (ε * |G_fast (Φ u (-t), h (Φ u (-t))) - G_fast (u, 0)|)
          _ ≤ Real.exp (-lam * t) * (ε * ((L_G : ℝ) * (‖u - uStar‖ *
                ((1 + 2 * ε * (L_G : ℝ) / lam) * Real.exp (ε * (L_F : ℝ) * t) - 1)))) := by
              gcongr
          _ = (ε * (L_G : ℝ) * ‖u - uStar‖ * (1 + 2 * ε * (L_G : ℝ) / lam)) *
                (Real.exp (-lam * t) * Real.exp (ε * (L_F : ℝ) * t)) -
              (ε * (L_G : ℝ) * ‖u - uStar‖) * Real.exp (-lam * t) := by ring
          _ = _ := by rw [hexp_split]
    _ = ε * (L_G : ℝ) * ‖u - uStar‖ *
          (ε * (L_F : ℝ) / (lam * (lam - ε * (L_F : ℝ))) +
            2 * ε * (L_G : ℝ) / (lam * (lam - ε * (L_F : ℝ)))) := by
        let C₁ : ℝ := ε * (L_G : ℝ) * ‖u - uStar‖ * (1 + 2 * ε * (L_G : ℝ) / lam)
        let C₂ : ℝ := ε * (L_G : ℝ) * ‖u - uStar‖
        have h_sub := integral_sub
          ((integrableOn_exp_neg_mul_Ioi hK).const_mul C₁)
          ((integrableOn_exp_neg_mul_Ioi hlam).const_mul C₂)
        change (∫ t in Ioi (0 : ℝ), C₁ * Real.exp (-(lam - ε * (L_F : ℝ)) * t) -
            C₂ * Real.exp (-lam * t)) = _
        rw [h_sub, integral_const_mul, integral_const_mul, integral_exp_neg_mul_Ioi hK,
          integral_exp_neg_mul_Ioi hlam]
        dsimp only [C₁, C₂]
        field_simp [hlam.ne', hK.ne']
        ring
    _ ≤ (2 * (L_G : ℝ) * ((L_F : ℝ) + 2 * (L_G : ℝ)) / lam ^ 2) * ε ^ 2 * ‖u - uStar‖ := by
        have hbd1 : ε * (L_F : ℝ) / (lam * (lam - ε * (L_F : ℝ))) ≤
            2 * ε * (L_F : ℝ) / lam ^ 2 := by
          refine (div_le_div_of_nonneg_left (mul_nonneg hε L_F.coe_nonneg) (by positivity)
            (mul_le_mul_of_nonneg_left hhalf hlam.le)).trans_eq ?_
          ring
        have hbd2 : 2 * ε * (L_G : ℝ) / (lam * (lam - ε * (L_F : ℝ))) ≤
            4 * ε * (L_G : ℝ) / lam ^ 2 := by
          refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hhalf hlam.le)).trans_eq ?_
          ring
        calc ε * (L_G : ℝ) * ‖u - uStar‖ *
              (ε * (L_F : ℝ) / (lam * (lam - ε * (L_F : ℝ))) +
                2 * ε * (L_G : ℝ) / (lam * (lam - ε * (L_F : ℝ))))
          _ ≤ ε * (L_G : ℝ) * ‖u - uStar‖ *
                (2 * ε * (L_F : ℝ) / lam ^ 2 + 4 * ε * (L_G : ℝ) / lam ^ 2) := by gcongr
          _ = (2 * (L_G : ℝ) * ((L_F : ℝ) + 2 * (L_G : ℝ)) / lam ^ 2) * ε ^ 2 * ‖u - uStar‖ := by
              ring

end AsymptoticExpansion

/-! ### Concrete `[Nontrivial]` curved slow-manifold witness on `ℝ × ℝ` -/

section Witnesses

private lemma abs_inv_one_add_sq_le (x : ℝ) : |(1 + x ^ 2)⁻¹| ≤ 1 := by
  have hpos : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ hpos

private lemma lipschitzWith_inv_one_add_sq :
    LipschitzWith (1 : ℝ≥0) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hdiff : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ =
      (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    field_simp [hx.ne', hy.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hx hy)]
  have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h2y : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have h1x : 2 * |x| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
    h2x.trans (le_mul_of_one_le_right hx.le (by linarith [sq_nonneg y]))
  have h1y : 2 * |y| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
    h2y.trans (le_mul_of_one_le_left hy.le (by linarith [sq_nonneg x]))
  have hxy : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) :=
    (abs_add_le x y).trans (by linarith)
  have hquot : |y - x| * |x + y| / ((1 + x ^ 2) * (1 + y ^ 2)) ≤ |y - x| := by
    rw [div_le_iff₀ (mul_pos hx hy)]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  simpa [abs_sub_comm] using hquot

/-- Slow component `(u, q) ↦ (1 + q ^ 2)⁻¹` of the curved planar witness system on `ℝ × ℝ`. -/
noncomputable def curvedWitnessSlow (p : ℝ × ℝ) : ℝ :=
  (1 + p.2 ^ 2)⁻¹

/-- Definitional equality for `Dynamics.curvedWitnessSlow`. -/
lemma curvedWitnessSlow_def : curvedWitnessSlow = fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2)⁻¹ :=
  rfl

/-- Pointwise evaluation of `Dynamics.curvedWitnessSlow`. -/
@[simp, grind =]
lemma curvedWitnessSlow_apply (u q : ℝ) : curvedWitnessSlow (u, q) = (1 + q ^ 2)⁻¹ :=
  rfl

/-- Fast forcing component `(u, q) ↦ (1 + u ^ 2)⁻¹` of the curved planar witness system on
`ℝ × ℝ`. -/
noncomputable def curvedWitnessFast (p : ℝ × ℝ) : ℝ :=
  (1 + p.1 ^ 2)⁻¹

/-- Definitional equality for `Dynamics.curvedWitnessFast`. -/
lemma curvedWitnessFast_def : curvedWitnessFast = fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ :=
  rfl

/-- Pointwise evaluation of `Dynamics.curvedWitnessFast`. -/
@[simp, grind =]
lemma curvedWitnessFast_apply (u q : ℝ) : curvedWitnessFast (u, q) = (1 + u ^ 2)⁻¹ :=
  rfl

/-- Concrete `[Nontrivial]` curved slow-manifold witness on `ℝ × ℝ`: for `lam = 1`, `ε = 1 / 50`,
`F_slow(u, q) = (1 + q ^ 2)⁻¹`, `G_fast(u, q) = (1 + u ^ 2)⁻¹`, there exists a bounded
`1`-Lipschitz invariant slow manifold graph `h : ℝ →ᵇ ℝ` satisfying `|h u| ≤ 1 / 50`, `O(ε)`
Lipschitz regularity, genuine curvature (`h 0 - 2 * h 1 + h 2 ≠ 0` and `h 1 < h 0`), exact flow
invariance, and local invariance of `graphManifold h`. -/
theorem curvedWitness_slowManifold_witness :
    ∃ h : ℝ →ᵇ ℝ,
      (∀ u : ℝ, |h u| ≤ 1 / 50) ∧
      (∀ u₁ u₂ : ℝ, |h u₁ - h u₂| ≤ (1 / 25 : ℝ) * |u₁ - u₂|) ∧
      h 0 - 2 * h 1 + h 2 ≠ 0 ∧
      h 1 < h 0 ∧
      (∀ u : ℝ → ℝ,
        (∀ s : ℝ, HasDerivAt u ((1 / 50 : ℝ) * curvedWitnessSlow (u s, h (u s))) s) →
        ∀ s : ℝ, HasDerivAt (fun τ ↦ h (u τ))
          (-h (u s) + (1 / 50 : ℝ) * curvedWitnessFast (u s, h (u s))) s) ∧
      IsLocallyInvariantFor
        (fun p : ℝ × ℝ ↦ (-p.1 + (1 / 50) * curvedWitnessFast (p.2, p.1),
          (1 / 50) * curvedWitnessSlow (p.2, p.1)))
        (graphManifold h) := by
  have hLF : LipschitzWith (1 : ℝ≥0) curvedWitnessSlow :=
    (lipschitzWith_inv_one_add_sq.comp LipschitzWith.prod_snd).weaken (by simp)
  have hLG : LipschitzWith (1 : ℝ≥0) curvedWitnessFast :=
    (lipschitzWith_inv_one_add_sq.comp LipschitzWith.prod_fst).weaken (by simp)
  have hMF : ∀ p : ℝ × ℝ, ‖curvedWitnessSlow p‖ ≤ (1 : ℝ) := fun p ↦ abs_inv_one_add_sq_le p.2
  have hMG : ∀ p : ℝ × ℝ, |curvedWitnessFast p| ≤ (1 : ℝ) := fun p ↦ abs_inv_one_add_sq_le p.1
  let h := slowManifoldGraph curvedWitnessSlow curvedWitnessFast (lam := 1) (ε := 1 / 50)
    (M_G := 1) zero_lt_one (by norm_num) hLF hMG hLG (by norm_num)
  have hrem := abs_slowManifoldRemainder_le curvedWitnessSlow curvedWitnessFast
    (lam := 1) (ε := 1 / 50) (M_F := 1) (M_G := 1) zero_lt_one (by norm_num) hMF hLF hMG hLG
    (by norm_num)
  have hr0 := hrem 0
  have hr1 := hrem 1
  have hr2 := hrem 2
  simp only [slowManifoldRemainder_apply, curvedWitnessFast_apply] at hr0 hr1 hr2
  have hbd0 : |h 0 - 1 / 50| ≤ 1 / 1250 := by
    refine (le_of_eq ?_).trans (hr0.trans (by norm_num))
    dsimp only [h]
    norm_num
  have hbd1 : |h 1 - 1 / 100| ≤ 1 / 1250 := by
    refine (le_of_eq ?_).trans (hr1.trans (by norm_num))
    dsimp only [h]
    norm_num
  have hbd2 : |h 2 - 1 / 250| ≤ 1 / 1250 := by
    refine (le_of_eq ?_).trans (hr2.trans (by norm_num))
    dsimp only [h]
    norm_num
  rcases abs_le.mp hbd0 with ⟨h0_lo, h0_hi⟩
  rcases abs_le.mp hbd1 with ⟨h1_lo, h1_hi⟩
  rcases abs_le.mp hbd2 with ⟨h2_lo, h2_hi⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simpa [h] using abs_slowManifoldGraph_le curvedWitnessSlow curvedWitnessFast
      (lam := 1) (ε := 1 / 50) (M_G := 1) zero_lt_one (by norm_num) hLF hMG hLG (by norm_num) u
  · intro u₁ u₂
    have hsub := abs_slowManifoldGraph_sub_le curvedWitnessSlow curvedWitnessFast
      (lam := 1) (ε := 1 / 50) (M_G := 1) zero_lt_one (by norm_num) hLF hMG hLG (by norm_num)
      u₁ u₂
    rw [Real.norm_eq_abs] at hsub
    exact hsub.trans_eq (by norm_num)
  · linarith
  · linarith
  · intro u hu s
    simpa [h, smul_eq_mul] using hasDerivAt_slowManifoldGraph_comp curvedWitnessSlow
      curvedWitnessFast (lam := 1) (ε := 1 / 50) (M_G := 1) zero_lt_one (by norm_num) hLF hMG
      hLG (by norm_num) hu s
  · simpa [h, smul_eq_mul] using isLocallyInvariantFor_graphManifold_slowManifoldGraph
      curvedWitnessSlow curvedWitnessFast (lam := 1) (ε := 1 / 50) (M_G := 1)
      zero_lt_one (by norm_num) hLF hMG hLG (by norm_num)

end Witnesses

end Dynamics
