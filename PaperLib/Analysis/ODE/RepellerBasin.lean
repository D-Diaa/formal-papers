module

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Autonomous Local Repellers, Planar Saddles, and Basins of Attraction

Qualitative local-to-global theory for autonomous ordinary differential equations $x'(t) = f(x(t))$
on real normed spaces and the Euclidean plane:

1. **Autonomous local repellers (`ODE.IsLocalRepeller`)**: time-reversed local asymptotic stability
   `IsLocallyAsymptoticallyStable (-f) x₀`, continuous linear conjugacy invariance, backward-time
   convergence on `(-∞, 0]`, forward Lyapunov instability on nontrivial proper normed spaces under
   local Lipschitz or `C¹` regularity, and planar anti-Hurwitz linearization criteria (positive
   trace/determinant and positive-real-part characteristic roots).
2. **Planar hyperbolic saddles (`ODE.IsPlanarHyperbolicSaddle`)**: `C¹` planar equilibria with
   strictly negative Jacobian determinant, `2 × 2` matrix linearization constructor, instability in
   both forward and backward time (`¬ IsLyapunovStable`, `¬ IsLocallyAsymptoticallyStable`,
   `¬ IsLocalRepeller`), and local `C^n` stable and unstable manifolds with genuine non-equilibrium
   forward and backward converging integral curves.
3. **Autonomous basins of attraction (`ODE.basinOfAttraction`) and openness**: domain-constrained
   attraction sets, positively invariant domain restriction, forward invariance, finite-time
   gluing absorption, pairwise disjointness, finite-time Grönwall continuous dependence on initial
   conditions on `[ProperSpace E]`, and neighborhood containment and openness of basins of locally
   asymptotically stable equilibria.
4. **Orbital time-reparametrization equivalence**: integral arc-time change
   `tMap τ = ∫ σ in 0..τ, α (u σ)` and order-homeomorphism inversion transporting global forward
   trajectories and asymptotic limits across `g (L p) = (α p)⁻¹ • L (f p)`, yielding exact
   covariance `basinOfAttraction g (L '' Ω) (L p₀) = L '' basinOfAttraction f Ω p₀` under
   two-sided along-orbit bounds on `α`.
5. **Domain-authentic planar witnesses**: the planar spiral repeller `(x, y) ↦ (x - y, x + y)` at
   `(0, 0)` and the bistable saddle-separated system `(x, y) ↦ (x - x ^ 3, -y)` with hyperbolic
   saddle `(0, 0)` separating the disjoint open basins of attraction of `(1, 0)` and `(-1, 0)`.

## Main declarations

* **Local repellers**: `ODE.IsLocalRepeller`, `ODE.isLocalRepeller_def`, `ODE.isLocalRepeller_iff`,
  `ODE.IsLocalRepeller.isLocallyAsymptoticallyStable_neg`,
  `ODE.IsLocalRepeller.isLyapunovStable_neg`, `ODE.IsLocalRepeller.apply_eq_zero`,
  `ODE.isLocalRepeller_neg_iff`, `ODE.isLocalRepeller_conj_iff`,
  `ODE.IsLocalRepeller.exists_backward_tendsto`, `ODE.IsLocalRepeller.not_isLyapunovStable`,
  `ODE.IsLocalRepeller.not_isLyapunovStable_of_contDiffAt`,
  `ODE.isLocalRepeller_of_hasFDerivAt_antiHurwitz`,
  `ODE.isLocalRepeller_of_hasFDerivAt_charpoly_re_pos`.
* **Planar hyperbolic saddles**: `ODE.IsPlanarHyperbolicSaddle`,
  `ODE.isPlanarHyperbolicSaddle_def`, `ODE.isPlanarHyperbolicSaddle_iff`,
  `ODE.IsPlanarHyperbolicSaddle.contDiffAt`, `ODE.IsPlanarHyperbolicSaddle.apply_eq_zero`,
  `ODE.IsPlanarHyperbolicSaddle.det_neg`,
  `ODE.isPlanarHyperbolicSaddle_of_hasFDerivAt_prodMatrixCLM`, `ODE.IsPlanarHyperbolicSaddle.neg`,
  `ODE.IsPlanarHyperbolicSaddle.not_isLyapunovStable`,
  `ODE.IsPlanarHyperbolicSaddle.not_isLocallyAsymptoticallyStable`,
  `ODE.IsPlanarHyperbolicSaddle.not_isLocalRepeller`,
  `ODE.IsPlanarHyperbolicSaddle.exists_localManifolds`.
* **Basins of attraction & openness**: `ODE.basinOfAttraction`, `ODE.basinOfAttraction_def`,
  `ODE.mem_basinOfAttraction_iff`, `ODE.basinOfAttraction_subset`,
  `ODE.basinOfAttraction_mono_domain`, `ODE.mem_basinOfAttraction_self`,
  `ODE.basinOfAttraction_eq_inter_of_forall_exists_sol`,
  `ODE.mem_basinOfAttraction_of_isGlobalForwardODESol`,
  `ODE.mem_basinOfAttraction_of_local_reach`, `ODE.disjoint_basinOfAttraction`,
  `ODE.exists_localForwardODESol_close_of_locallyLipschitzOn`,
  `ODE.mem_nhds_basinOfAttraction_of_isLocallyAsymptoticallyStable`,
  `ODE.isOpen_basinOfAttraction_of_isLocallyAsymptoticallyStable`.
* **Orbital time-reparametrization**: `ODE.exists_globalForwardODESol_of_timeReparam`,
  `ODE.image_basinOfAttraction_of_orbitalEquiv`.
* **Witnesses**: `ODE.isLocalRepeller_planar_spiral_witness`,
  `ODE.planar_bistable_saddle_basin_witness`.
-/

@[expose] public section

open Filter Function Matrix Metric Polynomial Set TauCeti
open scoped NNReal Topology

namespace ODE

/-! ### 1. Autonomous Local Repellers and Planar Anti-Hurwitz Criteria -/

private lemma locallyLipschitzOn_neg {F : Type*} [NormedAddCommGroup F] {s : Set F} {f : F → F}
    (hf : LocallyLipschitzOn s f) : LocallyLipschitzOn s (-f) := fun {_} hx ↦ by
  obtain ⟨K, t, ht, hK⟩ := hf hx
  exact ⟨K, t, ht, fun _ hu _ hv ↦ by simpa only [Pi.neg_apply, edist_neg_neg] using hK hu hv⟩

section LocalRepeller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x₀ : E` is a **local repeller** of an autonomous vector field `f : E → E` if `x₀` is
locally asymptotically stable for the time-reversed vector field `-f`. -/
def IsLocalRepeller (f : E → E) (x₀ : E) : Prop :=
  IsLocallyAsymptoticallyStable (-f) x₀

/-- Defining equality for `ODE.IsLocalRepeller`. -/
theorem isLocalRepeller_def (f : E → E) (x₀ : E) :
    IsLocalRepeller f x₀ = IsLocallyAsymptoticallyStable (-f) x₀ := rfl

@[simp, grind =] theorem isLocalRepeller_iff {f : E → E} {x₀ : E} :
    IsLocalRepeller f x₀ ↔ IsLocallyAsymptoticallyStable (-f) x₀ := Iff.rfl

/-- Unpacking a local repeller as local asymptotic stability of `-f`. -/
theorem IsLocalRepeller.isLocallyAsymptoticallyStable_neg {f : E → E} {x₀ : E}
    (h : IsLocalRepeller f x₀) : IsLocallyAsymptoticallyStable (-f) x₀ := h

/-- A local repeller of `f` is Lyapunov stable for the time-reversed vector field `-f`. -/
theorem IsLocalRepeller.isLyapunovStable_neg {f : E → E} {x₀ : E} (h : IsLocalRepeller f x₀) :
    IsLyapunovStable (-f) x₀ := h.isLocallyAsymptoticallyStable_neg.isLyapunovStable

/-- Every local repeller of `f` is an equilibrium of `f` (`f x₀ = 0`). -/
theorem IsLocalRepeller.apply_eq_zero {f : E → E} {x₀ : E} (h : IsLocalRepeller f x₀) :
    f x₀ = 0 := neg_eq_zero.mp h.isLocallyAsymptoticallyStable_neg.apply_eq_zero

/-- `x₀` is a local repeller of `-f` if and only if `x₀` is locally asymptotically stable for
`f`. -/
@[grind =] theorem isLocalRepeller_neg_iff {f : E → E} {x₀ : E} :
    IsLocalRepeller (-f) x₀ ↔ IsLocallyAsymptoticallyStable f x₀ := by
  rw [isLocalRepeller_iff, neg_neg]

/-- **Backward-time convergence to a local repeller**: if `x₀` is a local repeller of `f`, there
exists `δ > 0` such that every curve `y : ℝ → E` with `‖y 0 - x₀‖ < δ` solving `y'(t) = f(y t)`
within `(-∞, 0]` for all `t ≤ 0` converges to `x₀` as `t → -∞`. -/
theorem IsLocalRepeller.exists_backward_tendsto {f : E → E} {x₀ : E} (h : IsLocalRepeller f x₀) :
    ∃ δ > 0, ∀ y : ℝ → E, ‖y 0 - x₀‖ < δ →
      (∀ t ≤ 0, HasDerivWithinAt y (f (y t)) (Iic 0) t) → Tendsto y atBot (𝓝 x₀) := by
  obtain ⟨_, δ, hδ, hattr⟩ := isLocallyAsymptoticallyStable_iff.mp h
  refine ⟨δ, hδ, fun y hy0 hy_deriv ↦ ?_⟩
  let z : ℝ → E := fun s ↦ y (-s)
  have hmaps : MapsTo (fun u : ℝ ↦ -u) (Ici 0) (Iic 0) := fun _ hu ↦ neg_nonpos.mpr hu
  have hz_sol : IsGlobalForwardODESol (-f) univ (z 0) z :=
    isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      have hd := (hy_deriv (-s) (neg_nonpos.mpr hs)).scomp s
        (hasDerivAt_id s).neg.hasDerivWithinAt hmaps
      simpa only [z, Function.comp_def, Pi.neg_apply, neg_one_smul] using hd⟩
  have hz_lim : Tendsto z atTop (𝓝 x₀) := hattr z hz_sol (by simpa [z] using hy0)
  simpa only [z, Function.comp_def, neg_neg] using hz_lim.comp tendsto_neg_atBot_atTop

/-- **Forward Lyapunov instability of local repellers**: on a nontrivial proper real normed space,
if `x₀` is a local repeller of `f` and `f` is locally Lipschitz on an open ball around `x₀`, then
`x₀` is not Lyapunov stable for `f`. -/
theorem IsLocalRepeller.not_isLyapunovStable [ProperSpace E] [Nontrivial E] {f : E → E} {x₀ : E}
    (h : IsLocalRepeller f x₀) (hlip : ∃ r > 0, LocallyLipschitzOn (ball x₀ r) f) :
    ¬ IsLyapunovStable f x₀ := by
  intro hf_stab
  obtain ⟨r, hr, hlip_r⟩ := hlip
  obtain ⟨hneg_stab, δ₂, hδ₂, hattr⟩ := isLocallyAsymptoticallyStable_iff.mp h
  obtain ⟨δ₁, hδ₁, hstab_neg⟩ := (isLyapunovStable_iff.mp hneg_stab).2 (r / 2) (half_pos hr)
  let δ₀ : ℝ := min δ₁ (min δ₂ (r / 2))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min hδ₂ (half_pos hr))
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : E := x₀ + (δ₀ / (2 * ‖v‖)) • v
  have hz_norm : ‖z - x₀‖ = δ₀ / 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hv_pos.ne']
  have hz_pos : 0 < ‖z - x₀‖ := hz_norm ▸ half_pos hδ₀
  have hz_δ₁ : ‖z - x₀‖ < δ₁ :=
    hz_norm.trans_lt ((half_lt_self hδ₀).trans_le (min_le_left _ _))
  have hz_δ₂ : ‖z - x₀‖ < δ₂ :=
    hz_norm.trans_lt ((half_lt_self hδ₀).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_K : z ∈ closedBall x₀ (r / 2) := by
    rw [mem_closedBall, dist_eq_norm, hz_norm]
    exact (half_le_self hδ₀.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨y, hy_sol, _⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (locallyLipschitzOn_neg hlip_r) (isCompact_closedBall x₀ (r / 2))
    (closedBall_subset_ball (half_lt_self hr)) hz_K
    (fun T hT y hy t ht ↦ by
      have hlt := hstab_neg T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rwa [hy.apply_zero]) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  have hy_univ : IsGlobalForwardODESol (-f) univ (y 0) y := by
    rw [hy_sol.apply_zero]; exact hy_sol.mono_domain (subset_univ _)
  have hy_lim : Tendsto y atTop (𝓝 x₀) := hattr y hy_univ (by rwa [hy_sol.apply_zero])
  obtain ⟨δ_fwd, hδ_fwd, hstab_fwd⟩ :=
    (isLyapunovStable_iff.mp hf_stab).2 (‖z - x₀‖ / 2) (half_pos hz_pos)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hy_lim) δ_fwd hδ_fwd
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hyT : ‖y T - x₀‖ < δ_fwd := by simpa only [dist_eq_norm] using hT₀ T (le_max_left _ _)
  let w : ℝ → E := fun t ↦ y (T - t)
  have hmaps : MapsTo (fun u : ℝ ↦ T - u) (Icc 0 T) (Ici 0) := fun _ hu ↦ sub_nonneg.mpr hu.2
  have hw_sol : IsLocalForwardODESol f univ (w 0) T w :=
    isLocalForwardODESol_iff.mpr ⟨hT_nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (-1 : ℝ) t :=
        ((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd := (hy_sol.hasDerivWithinAt (hmaps ht)).scomp t hsub.hasDerivWithinAt hmaps
      simpa only [w, Function.comp_def, Pi.neg_apply, neg_one_smul, neg_neg] using hd⟩
  have hwT := hstab_fwd T hT_nonneg w hw_sol (by simpa [w] using hyT) T ⟨hT_nonneg, le_rfl⟩
  have hwT_eq : w T = z := by simp [w, hy_sol.apply_zero]
  rw [hwT_eq] at hwT; linarith

/-- **Forward Lyapunov instability of `C¹` local repellers**: on a nontrivial proper real normed
space, any `C¹` local repeller fails Lyapunov stability in forward time. -/
theorem IsLocalRepeller.not_isLyapunovStable_of_contDiffAt [ProperSpace E] [Nontrivial E]
    {f : E → E} {x₀ : E} (h : IsLocalRepeller f x₀) (hf : ContDiffAt ℝ 1 f x₀) :
    ¬ IsLyapunovStable f x₀ := by
  obtain ⟨K, U, hU, hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact h.not_isLyapunovStable
    ⟨r, hr, fun {_} _ ↦ ⟨K, ball x₀ r, self_mem_nhdsWithin, hK.mono hball⟩⟩

end LocalRepeller

section LocalRepellerEquivAndPlanar

/-- Local repeller status is invariant under conjugation by a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem isLocalRepeller_conj_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsLocalRepeller (fun y ↦ e (f (e.symm y))) (e x₀) ↔ IsLocalRepeller f x₀ := by
  rw [isLocalRepeller_iff, isLocalRepeller_iff]
  have hneg : -(fun y ↦ e (f (e.symm y))) = fun y ↦ e ((-f) (e.symm y)) := by
    ext y; simp
  rw [hneg]
  exact isLocallyAsymptoticallyStable_conj_iff e (-f) x₀

private lemma prodMatrixCLM_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (-M) = -prodMatrixCLM M :=
  ContinuousLinearMap.ext fun p ↦ by simp; constructor <;> ring

/-- **Planar Indirect Lyapunov Repeller Criterion (anti-Hurwitz form)**: if `f : ℝ × ℝ → ℝ × ℝ` has
equilibrium `f x₀ = 0` and Fréchet derivative `ODE.prodMatrixCLM M` at `x₀` with `0 < M.trace` and
`0 < M.det`, then `x₀` is a local repeller of `f`. -/
theorem isLocalRepeller_of_hasFDerivAt_antiHurwitz {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : IsLocalRepeller f x₀ := by
  rw [isLocalRepeller_iff]
  have hnf0 : (-f) x₀ = 0 := by simp [hf0]
  have hnf' : HasFDerivAt (-f) (prodMatrixCLM (-M)) x₀ := by
    rw [prodMatrixCLM_neg]; exact hf'.neg
  have hntr : (-M).trace < 0 := by rw [Matrix.trace_neg]; linarith
  have hndet : 0 < (-M).det := by
    rw [Matrix.det_fin_two] at hdet ⊢
    simpa only [Matrix.neg_apply, neg_mul_neg] using hdet
  exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hnf0 hnf' hntr hndet

/-- **Planar Indirect Lyapunov Repeller Criterion (eigenvalue form)**: if `f x₀ = 0`,
`HasFDerivAt f (prodMatrixCLM M) x₀`, and every complex root `z` of `M.charpoly` has strictly
positive real part, then `x₀` is a local repeller of `f`. -/
theorem isLocalRepeller_of_hasFDerivAt_charpoly_re_pos {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (heig : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re) :
    IsLocalRepeller f x₀ := by
  have heig' : ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re := fun μ hμ ↦ by
    refine heig μ ?_
    rw [Matrix.charpoly_fin_two] at hμ ⊢
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
    simpa only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using hμ
  obtain ⟨htr, hdet⟩ := (forall_re_pos_of_charpoly_finTwo_iff M).mp heig'
  exact isLocalRepeller_of_hasFDerivAt_antiHurwitz hf0 hf' htr hdet

end LocalRepellerEquivAndPlanar

/-! ### 2. Planar Hyperbolic Saddles, Bi-Directional Instability, and Invariant Manifolds -/

section PlanarHyperbolicSaddle

/-- A point `x₀ : ℝ × ℝ` is a **planar hyperbolic saddle** of `f : ℝ × ℝ → ℝ × ℝ` if `f` is `C¹`
at `x₀`, `f x₀ = 0`, and the `2 × 2` Jacobian determinant of `fderiv ℝ f x₀` is strictly
negative. -/
def IsPlanarHyperbolicSaddle (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ 1 f x₀ ∧ f x₀ = 0 ∧
    (fderiv ℝ f x₀ (1, 0)).1 * (fderiv ℝ f x₀ (0, 1)).2 -
      (fderiv ℝ f x₀ (0, 1)).1 * (fderiv ℝ f x₀ (1, 0)).2 < 0

/-- Defining equality for `ODE.IsPlanarHyperbolicSaddle`. -/
theorem isPlanarHyperbolicSaddle_def (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ) :
    IsPlanarHyperbolicSaddle f x₀ = (ContDiffAt ℝ 1 f x₀ ∧ f x₀ = 0 ∧
      (fderiv ℝ f x₀ (1, 0)).1 * (fderiv ℝ f x₀ (0, 1)).2 -
        (fderiv ℝ f x₀ (0, 1)).1 * (fderiv ℝ f x₀ (1, 0)).2 < 0) := rfl

@[simp, grind =]
theorem isPlanarHyperbolicSaddle_iff {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} :
    IsPlanarHyperbolicSaddle f x₀ ↔ ContDiffAt ℝ 1 f x₀ ∧ f x₀ = 0 ∧
      (fderiv ℝ f x₀ (1, 0)).1 * (fderiv ℝ f x₀ (0, 1)).2 -
        (fderiv ℝ f x₀ (0, 1)).1 * (fderiv ℝ f x₀ (1, 0)).2 < 0 := Iff.rfl

/-- `C¹` regularity at a planar hyperbolic saddle. -/
theorem IsPlanarHyperbolicSaddle.contDiffAt {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) : ContDiffAt ℝ 1 f x₀ := h.1

/-- Equilibrium vanishing `f x₀ = 0` at a planar hyperbolic saddle. -/
theorem IsPlanarHyperbolicSaddle.apply_eq_zero {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) : f x₀ = 0 := h.2.1

/-- Strict negativity of the `2 × 2` Jacobian determinant at a planar hyperbolic saddle. -/
theorem IsPlanarHyperbolicSaddle.det_neg {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) :
    (fderiv ℝ f x₀ (1, 0)).1 * (fderiv ℝ f x₀ (0, 1)).2 -
      (fderiv ℝ f x₀ (0, 1)).1 * (fderiv ℝ f x₀ (1, 0)).2 < 0 := h.2.2

/-- **Matrix constructor for planar hyperbolic saddles**: if `f` is `C¹` at `x₀` with `f x₀ = 0`
and `HasFDerivAt f (prodMatrixCLM M) x₀` for a `2 × 2` matrix `M` satisfying `M.det < 0`, then
`x₀` is a planar hyperbolic saddle of `f`. -/
theorem isPlanarHyperbolicSaddle_of_hasFDerivAt_prodMatrixCLM {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (hdet : M.det < 0) :
    IsPlanarHyperbolicSaddle f x₀ := by
  refine ⟨hf, hf0, ?_⟩
  rw [hf'.fderiv]
  simpa only [prodMatrixCLM_apply, mul_one, mul_zero, add_zero, zero_add,
    Matrix.det_fin_two] using hdet

/-- Time reversal preserves planar hyperbolic saddles since negating a `2 × 2` linear map preserves
its determinant. -/
theorem IsPlanarHyperbolicSaddle.neg {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) : IsPlanarHyperbolicSaddle (-f) x₀ := by
  refine ⟨h.contDiffAt.neg, by simp [h.apply_eq_zero], ?_⟩
  have hfd : fderiv ℝ (-f) x₀ = -fderiv ℝ f x₀ := fderiv_neg
  rw [hfd]
  simpa only [neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg] using h.det_neg

private lemma hasFDerivAt_prodMatrixCLM_of_saddle {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, HasFDerivAt f (prodMatrixCLM M) x₀ ∧ M.det < 0 := by
  let A := fderiv ℝ f x₀
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (A (1, 0)).1 else (A (0, 1)).1)
    else (if j = 0 then (A (1, 0)).2 else (A (0, 1)).2)
  have hAM : A = prodMatrixCLM M := ContinuousLinearMap.ext fun p ↦ by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]; ext <;> simp [M, A, mul_comm]
  refine ⟨M, hAM ▸ (h.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt, ?_⟩
  simpa only [M, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero] using
    h.det_neg

/-- A planar hyperbolic saddle is not Lyapunov stable in forward time. -/
theorem IsPlanarHyperbolicSaddle.not_isLyapunovStable {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) : ¬ IsLyapunovStable f x₀ := by
  obtain ⟨M, hf', hdet⟩ := hasFDerivAt_prodMatrixCLM_of_saddle h
  exact not_isLyapunovStable_of_contDiffAt_det_neg h.apply_eq_zero h.contDiffAt hf' hdet

/-- A planar hyperbolic saddle is not locally asymptotically stable. -/
theorem IsPlanarHyperbolicSaddle.not_isLocallyAsymptoticallyStable {f : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} (h : IsPlanarHyperbolicSaddle f x₀) : ¬ IsLocallyAsymptoticallyStable f x₀ :=
  fun hlas ↦ h.not_isLyapunovStable hlas.isLyapunovStable

/-- A planar hyperbolic saddle is not a local repeller (i.e., it is also unstable in backward
time). -/
theorem IsPlanarHyperbolicSaddle.not_isLocalRepeller {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) : ¬ IsLocalRepeller f x₀ :=
  fun hrep ↦ h.neg.not_isLocallyAsymptoticallyStable hrep.isLocallyAsymptoticallyStable_neg

/-- **Local `C^n` stable and unstable manifolds of a planar hyperbolic saddle**: if `x₀` is a
planar hyperbolic saddle of `f` and `ContDiffAt ℝ n f x₀` (`1 ≤ n`), then `fderiv ℝ f x₀` admits a
nontrivial exponential dichotomy projection `P`, local `C^n` stable and unstable manifold graphs,
and genuine non-equilibrium forward and backward integral curves converging to `x₀`. -/
theorem IsPlanarHyperbolicSaddle.exists_localManifolds {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f x₀) {n : ℕ} (hn : 1 ≤ n) (hfn : ContDiffAt ℝ n f x₀) :
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ f x₀
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧
      P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ f (x₀ + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (range P ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ f w) (Ici 0) ∧
        y 0 ≠ x₀ ∧ Tendsto y atTop (𝓝 x₀)) ∧
      (∃ r > 0, ∃ ρ > 0, ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0) ∧
        (∀ z, g ((ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ f (x₀ + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
          (fun z ↦ z + g z) ''
            (range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ)) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ f w) (Iic 0) ∧
        y 0 ≠ x₀ ∧ Tendsto y atBot (𝓝 x₀)) :=
  exists_planar_saddle_localManifolds_of_det_neg hn hfn h.apply_eq_zero
    (h.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt h.det_neg

end PlanarHyperbolicSaddle

/-! ### 3. Autonomous Basins of Attraction, Continuous Dependence, and Openness -/

section BasinOfAttraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **basin of attraction** `basinOfAttraction f Ω x₀` of `x₀` inside `Ω` for an autonomous
vector field `f : E → E` is the set of initial states `z ∈ Ω` admitting a global forward ODE
solution in `Ω` converging to `x₀` as `t → +∞`. -/
def basinOfAttraction (f : E → E) (Ω : Set E) (x₀ : E) : Set E :=
  {z ∈ Ω | ∃ x : ℝ → E, IsGlobalForwardODESol f Ω z x ∧ Tendsto x atTop (𝓝 x₀)}

/-- Defining equality for `ODE.basinOfAttraction`. -/
theorem basinOfAttraction_def (f : E → E) (Ω : Set E) (x₀ : E) :
    basinOfAttraction f Ω x₀ =
      {z ∈ Ω | ∃ x : ℝ → E, IsGlobalForwardODESol f Ω z x ∧ Tendsto x atTop (𝓝 x₀)} := rfl

@[simp, grind =]
theorem mem_basinOfAttraction_iff {f : E → E} {Ω : Set E} {x₀ z : E} :
    z ∈ basinOfAttraction f Ω x₀ ↔
      z ∈ Ω ∧ ∃ x : ℝ → E, IsGlobalForwardODESol f Ω z x ∧ Tendsto x atTop (𝓝 x₀) := Iff.rfl

/-- Every point of `ODE.basinOfAttraction f Ω x₀` belongs to `Ω`. -/
theorem basinOfAttraction_subset (f : E → E) (Ω : Set E) (x₀ : E) :
    basinOfAttraction f Ω x₀ ⊆ Ω := fun _ hz ↦ hz.1

/-- Monotonicity of `ODE.basinOfAttraction` in the domain `Ω`. -/
theorem basinOfAttraction_mono_domain {f : E → E} {Ω₁ Ω₂ : Set E} {x₀ : E} (hsub : Ω₁ ⊆ Ω₂) :
    basinOfAttraction f Ω₁ x₀ ⊆ basinOfAttraction f Ω₂ x₀ :=
  fun _ ⟨hz, x, hx, hlim⟩ ↦ ⟨hsub hz, x, hx.mono_domain hsub, hlim⟩

/-- An equilibrium `x₀ ∈ Ω` (`f x₀ = 0`) belongs to its own basin of attraction in `Ω`. -/
theorem mem_basinOfAttraction_self {f : E → E} {Ω : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) : x₀ ∈ basinOfAttraction f Ω x₀ :=
  ⟨hx₀, fun _ ↦ x₀, isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ hx₀, fun t _ ↦ by
    rw [hf0]; exact hasDerivWithinAt_const t (Ici 0) x₀⟩, tendsto_const_nhds⟩

/-- **Domain restriction to a positively invariant subset**: if `Ω ⊆ U`, `f` is locally Lipschitz
on `U`, and every initial state in `Ω` admits a global forward solution staying in `Ω`, then
`basinOfAttraction f Ω x₀ = basinOfAttraction f U x₀ ∩ Ω`. -/
theorem basinOfAttraction_eq_inter_of_forall_exists_sol {f : E → E} {Ω U : Set E} {x₀ : E}
    (hΩU : Ω ⊆ U) (hfU : LocallyLipschitzOn U f)
    (hex : ∀ z ∈ Ω, ∃ x : ℝ → E, IsGlobalForwardODESol f Ω z x) :
    basinOfAttraction f Ω x₀ = basinOfAttraction f U x₀ ∩ Ω := by
  refine Subset.antisymm
    (subset_inter (basinOfAttraction_mono_domain hΩU) (basinOfAttraction_subset f Ω x₀)) ?_
  rintro z ⟨⟨_, y, hyU, hy_lim⟩, hzΩ⟩; obtain ⟨x, hxΩ⟩ := hex z hzΩ
  have heq : EqOn x y (Ici 0) := eqOn_Ici_of_locallyLipschitzOn hfU (hxΩ.mono_domain hΩU) hyU
  refine ⟨hzΩ, x, hxΩ, hy_lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm

/-- **Forward invariance and trajectory convergence on `basinOfAttraction`**: if `f` is locally
Lipschitz on `Ω`, `z ∈ basinOfAttraction f Ω x₀`, and `x` is any global forward solution in `Ω`
starting at `z`, then `x t ∈ basinOfAttraction f Ω x₀` for every `t ≥ 0` and `x` converges to `x₀`
as `s → +∞`. -/
theorem mem_basinOfAttraction_of_isGlobalForwardODESol {f : E → E} {Ω : Set E} {x₀ z : E}
    {x : ℝ → E} {t : ℝ} (hf : LocallyLipschitzOn Ω f) (hz : z ∈ basinOfAttraction f Ω x₀)
    (hx : IsGlobalForwardODESol f Ω z x) (ht : 0 ≤ t) :
    x t ∈ basinOfAttraction f Ω x₀ ∧ Tendsto x atTop (𝓝 x₀) := by
  obtain ⟨_, y, hy, hy_lim⟩ := hz
  have heq : EqOn x y (Ici 0) := eqOn_Ici_of_locallyLipschitzOn hf hx hy
  have hx_lim : Tendsto x atTop (𝓝 x₀) := hy_lim.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact (heq hs).symm
  exact ⟨⟨hx.mem_domain ht, fun s ↦ x (s + t), hx.shift ht,
    hx_lim.comp (tendsto_atTop_add_const_right atTop t tendsto_id)⟩, hx_lim⟩

/-- **Finite-time absorption into `basinOfAttraction`**: if `x` is a local forward solution on
`[0, T]` in `Ω` starting at `z` whose terminal state `x T` belongs to `basinOfAttraction f Ω x₀`,
then `z ∈ basinOfAttraction f Ω x₀`. -/
theorem mem_basinOfAttraction_of_local_reach {f : E → E} {Ω : Set E} {x₀ z : E} {T : ℝ}
    {x : ℝ → E} (hx : IsLocalForwardODESol f Ω z T x) (hxT : x T ∈ basinOfAttraction f Ω x₀) :
    z ∈ basinOfAttraction f Ω x₀ := by
  obtain ⟨_, y, hy, hy_lim⟩ := hxT
  have hzΩ : z ∈ Ω := hx.apply_zero ▸ hx.mem_domain ⟨le_rfl, hx.nonneg⟩
  have hg_sol : IsGlobalForwardODESol f Ω z (glueForward T x y) :=
    isGlobalForwardODESol_iff.mpr ⟨by rw [glueForward_of_le x y hx.nonneg, hx.apply_zero],
      fun t ht ↦ by
        by_cases hle : t ≤ T
        · rw [glueForward_of_le x y hle]; exact hx.mem_domain ⟨ht, hle⟩
        · have hgt : T < t := not_le.mp hle
          rw [glueForward_of_gt x y hgt]; exact hy.mem_domain (by linarith),
      fun t ht ↦ by
        let S : ℝ := max T t + 1
        have hTS : 0 ≤ S - T := by dsimp [S]; linarith [le_max_left T t]
        have htS : t < T + (S - T) := by dsimp [S]; linarith [le_max_right T t]
        have hglued := hx.glue (hy.restrict_Icc hTS)
        exact (hglued.hasDerivWithinAt ⟨ht, htS.le⟩).mono_of_mem_nhdsWithin <|
          mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds htS))
            fun _ hs ↦ ⟨hs.1, hs.2.le⟩⟩
  refine ⟨hzΩ, glueForward T x y, hg_sol, ?_⟩
  have hshift : Tendsto (fun t : ℝ ↦ y (t - T)) atTop (𝓝 x₀) := by
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
      hy_lim.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  refine hshift.congr' ?_
  filter_upwards [eventually_gt_atTop T] with t ht; exact (glueForward_of_gt x y ht).symm

/-- **Disjointness of basins of attraction**: for a locally Lipschitz vector field on `Ω`, distinct
limit points `x₁ ≠ x₂` have disjoint basins of attraction in `Ω`. -/
theorem disjoint_basinOfAttraction {f : E → E} {Ω : Set E} {x₁ x₂ : E}
    (hf : LocallyLipschitzOn Ω f) (hne : x₁ ≠ x₂) :
    Disjoint (basinOfAttraction f Ω x₁) (basinOfAttraction f Ω x₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, y₁, hy₁, hlim₁⟩ ⟨_, y₂, hy₂, hlim₂⟩ ↦ hne <| by
    have heq : EqOn y₁ y₂ (Ici 0) := eqOn_Ici_of_locallyLipschitzOn hf hy₁ hy₂
    refine tendsto_nhds_unique hlim₁ (hlim₂.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm

/-- **Finite-time continuous dependence on initial conditions**: on a proper real normed space, if
`U` is open, `f` is locally Lipschitz on `U`, `x` is a local forward ODE solution on `[0, T]` in
`U` starting at `z₀`, and `0 < ε`, then there exists `δ > 0` with `Metric.ball z₀ δ ⊆ U` such that
every `w ∈ Metric.ball z₀ δ` admits a local forward solution `y` on `[0, T]` in `U` satisfying
`‖y t - x t‖ < ε` on `[0, T]`. -/
theorem exists_localForwardODESol_close_of_locallyLipschitzOn [ProperSpace E]
    {f : E → E} {U : Set E} {z₀ : E} {T : ℝ} {x : ℝ → E} {ε : ℝ}
    (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hx : IsLocalForwardODESol f U z₀ T x) (hε : 0 < ε) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∀ w ∈ ball z₀ δ,
      ∃ y : ℝ → E, IsLocalForwardODESol f U w T y ∧ ∀ t ∈ Icc 0 T, ‖y t - x t‖ < ε := by
  let Γ : Set E := x '' Icc 0 T
  have hΓ_comp : IsCompact Γ := isCompact_Icc.image_of_continuousOn hx.continuousOn
  have hΓ_sub : Γ ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hx.mem_domain ht
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := hΓ_comp.exists_cthickening_subset_open hU hΓ_sub
  let r : ℝ := min ε r₀
  have hr : 0 < r := lt_min hε hr₀
  let W : Set E := thickening r Γ
  let K_tube : Set E := cthickening (r / 2) Γ
  let K_big : Set E := cthickening r Γ
  have hK_big_U : K_big ⊆ U := (cthickening_mono (min_le_right _ _) Γ).trans hr₀_sub
  have hW_big : W ⊆ K_big := thickening_subset_cthickening r Γ
  have hW_U : W ⊆ U := hW_big.trans hK_big_U
  have hK_big_comp : IsCompact K_big :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hΓ_comp.isBounded.cthickening
  have hK_tube_comp : IsCompact K_tube :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hΓ_comp.isBounded.cthickening
  have hK_tube_W : K_tube ⊆ W := cthickening_subset_thickening' hr (half_lt_self hr) Γ
  obtain ⟨L, hL⟩ := (hf.mono hK_big_U).exists_lipschitzOnWith_of_compact hK_big_comp
  let δ : ℝ := (r / 2) * Real.exp (-(L : ℝ) * T)
  have hδ : 0 < δ := by positivity
  have hδ_le : δ ≤ r / 2 := by
    have hexp : Real.exp (-(L : ℝ) * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (NNReal.coe_nonneg L) hx.nonneg])
    dsimp [δ]; nlinarith [half_pos hr]
  have hball_W : ball z₀ δ ⊆ W := fun w hw ↦
    mem_thickening_iff.mpr ⟨z₀, ⟨0, ⟨le_rfl, hx.nonneg⟩, hx.apply_zero⟩,
      hw.trans_le (hδ_le.trans (half_le_self hr.le))⟩
  refine ⟨δ, hδ, hball_W.trans hW_U, fun w hw ↦ ?_⟩
  have hw_lt : ‖w - z₀‖ < δ := by rwa [mem_ball, dist_eq_norm] at hw
  have hgron : ∀ {S : ℝ}, 0 ≤ S → S ≤ T → ∀ {y : ℝ → E},
      IsLocalForwardODESol f W w S y → ∀ t ∈ Icc 0 S, ‖y t - x t‖ < r / 2 := by
    intro S hS0 hST y hy t ht
    have hxS : IsLocalForwardODESol f W z₀ S x :=
      ⟨hS0, hx.apply_zero, fun s hs ↦ mem_thickening_iff.mpr
        ⟨x s, ⟨s, ⟨hs.1, hs.2.trans hST⟩, rfl⟩, by rw [dist_self]; exact hr⟩,
        fun s hs ↦ (hx.restrict_Icc hS0 hST).hasDerivWithinAt hs⟩
    have hbd := norm_le_gronwallBound_of_norm_derivWithin_le (t₀ := 0) (δ := ‖w - z₀‖)
      (K := (L : ℝ)) (ε := 0) ⟨le_rfl, hS0⟩
      (fun s hs ↦ (hy.hasDerivWithinAt hs).fun_sub (hxS.hasDerivWithinAt hs))
      (le_of_eq (by rw [hy.apply_zero, hxS.apply_zero]))
      (fun s hs ↦ by
        have hlip_s := hL.dist_le_mul (y s) (hW_big (hy.mem_domain hs))
          (x s) (hW_big (hxS.mem_domain hs))
        simpa only [dist_eq_norm, add_zero] using hlip_s) t ht
    rw [sub_zero, abs_of_nonneg ht.1, gronwallBound_ε0] at hbd
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) (L : ℝ≥0).2)
    have hlt_mul : ‖w - z₀‖ * Real.exp ((L : ℝ) * T) < r / 2 := by
      calc ‖w - z₀‖ * Real.exp ((L : ℝ) * T)
          < δ * Real.exp ((L : ℝ) * T) := mul_lt_mul_of_pos_right hw_lt (Real.exp_pos _)
        _ = (r / 2) * (Real.exp (-(L : ℝ) * T) * Real.exp ((L : ℝ) * T)) := by dsimp [δ]; ring
        _ = r / 2 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    exact hbd.trans_lt ((mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)).trans_lt hlt_mul)
  rcases exists_globalForwardODESol_or_compact_exit isOpen_thickening (hf.mono hW_U) (hball_W hw)
    with ⟨y, hy, _⟩ | ⟨T_max, _, y, _, hy, _, hexit⟩
  · have hyT := hy.restrict_Icc hx.nonneg
    exact ⟨y, hyT.mono_domain hW_U, fun t ht ↦
      (hgron hx.nonneg le_rfl hyT t ht).trans ((half_lt_self hr).trans_le (min_le_left _ _))⟩
  · rcases lt_or_ge T T_max with hT_lt | hT_ge
    · have hyT := hy.restrict_Icc hx.nonneg hT_lt
      exact ⟨y, hyT.mono_domain hW_U, fun t ht ↦
        (hgron hx.nonneg le_rfl hyT t ht).trans ((half_lt_self hr).trans_le (min_le_left _ _))⟩
    · obtain ⟨t₀, ht₀, hout⟩ := hexit K_tube hK_tube_comp hK_tube_W
      have hy_t₀ := hy.restrict_Icc ht₀.1 ht₀.2
      have hclose := hgron ht₀.1 (ht₀.2.le.trans hT_ge) hy_t₀ t₀ ⟨ht₀.1, le_rfl⟩
      have hmem : y t₀ ∈ K_tube := thickening_subset_cthickening (r / 2) Γ <|
        mem_thickening_iff.mpr ⟨x t₀, ⟨t₀, ⟨ht₀.1, ht₀.2.le.trans hT_ge⟩, rfl⟩,
          by rwa [dist_eq_norm]⟩
      exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem)

/-- **Neighborhood containment of `basinOfAttraction`**: on a proper real normed space, if `U` is
open, `x₀ ∈ U`, `f` is locally Lipschitz on `U`, and `x₀` is locally asymptotically stable for `f`,
then `basinOfAttraction f U x₀ ∈ 𝓝 x₀`. -/
theorem mem_nhds_basinOfAttraction_of_isLocallyAsymptoticallyStable [ProperSpace E]
    {f : E → E} {U : Set E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf : LocallyLipschitzOn U f) (hstab : IsLocallyAsymptoticallyStable f x₀) :
    basinOfAttraction f U x₀ ∈ 𝓝 x₀ := by
  obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  obtain ⟨hlyap, δ₂, hδ₂, hattr⟩ := isLocallyAsymptoticallyStable_iff.mp hstab
  obtain ⟨δ₁, hδ₁, hδ₁_stab⟩ := (isLyapunovStable_iff.mp hlyap).2 (r / 2) (half_pos hr)
  let δ : ℝ := min δ₁ (min δ₂ (r / 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (half_pos hr))
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  have hz_K : z ∈ closedBall x₀ (r / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact hz.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK_U : closedBall x₀ (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball_U
  obtain ⟨x, hx_sol, _⟩ := exists_globalForwardODESol_of_compact_trap hU hf
    (isCompact_closedBall x₀ (r / 2)) hK_U hz_K (fun T hT x hx t ht ↦ by
      have hlt := hδ₁_stab T hT x (by rw [hx.apply_zero]; exact hx.mono_domain (subset_univ _))
        (by rw [hx.apply_zero]; exact hz.trans_le (min_le_left _ _)) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  have hx_univ : IsGlobalForwardODESol f univ (x 0) x := by
    rw [hx_sol.apply_zero]; exact hx_sol.mono_domain (subset_univ _)
  exact ⟨hK_U hz_K, x, hx_sol, hattr x hx_univ <| by
    rw [hx_sol.apply_zero]; exact hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩

/-- **Openness of `basinOfAttraction`**: on a proper real normed space, if `U` is open, `x₀ ∈ U`,
`f` is locally Lipschitz on `U`, and `x₀` is locally asymptotically stable for `f`, then
`basinOfAttraction f U x₀` is open. -/
theorem isOpen_basinOfAttraction_of_isLocallyAsymptoticallyStable [ProperSpace E]
    {f : E → E} {U : Set E} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hf : LocallyLipschitzOn U f) (hstab : IsLocallyAsymptoticallyStable f x₀) :
    IsOpen (basinOfAttraction f U x₀) := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨ε, hε, hball_basin⟩ := Metric.mem_nhds_iff.mp
    (mem_nhds_basinOfAttraction_of_isLocallyAsymptoticallyStable hU hx₀ hf hstab)
  obtain ⟨_, x, hx_sol, hx_lim⟩ := hz₀
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hx_lim) (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hxT : ‖x T - x₀‖ < ε / 2 := by simpa only [dist_eq_norm] using hT₀ T (le_max_left _ _)
  obtain ⟨δ, hδ, _, hclose⟩ := exists_localForwardODESol_close_of_locallyLipschitzOn
    hU hf (hx_sol.restrict_Icc hT_nonneg) (half_pos hε)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun w hw ↦ ?_⟩
  obtain ⟨y, hy_sol, hy_dist⟩ := hclose w hw
  have hyT_lt : ‖y T - x₀‖ < ε := by
    calc ‖y T - x₀‖ ≤ ‖y T - x T‖ + ‖x T - x₀‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y T - x T) (x T - x₀)
      _ < ε / 2 + ε / 2 := add_lt_add (hy_dist T ⟨hT_nonneg, le_rfl⟩) hxT
      _ = ε := add_halves ε
  exact mem_basinOfAttraction_of_local_reach hy_sol
    (hball_basin (by rwa [mem_ball, dist_eq_norm]))

end BasinOfAttraction

/-! ### 4. Orbital Time-Reparametrization Equivalence -/

section OrbitalTimeReparam

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Global forward trajectory transfer under orbital time reparametrization**: given a continuous
linear equivalence `L : E ≃L[ℝ] F`, `ContinuousOn α Ω`, and `g (L p) = (α p)⁻¹ • L (f p)` on `Ω`,
any global forward solution `u` of `f` in `Ω` along which `α (u τ) ≥ c₀ > 0` reparametrizes via
the inverse `τInv` of `tMap τ := ∫ σ in 0..τ, α (u σ)` to a global forward solution
`y t := L (u (τInv t))` of `g` in `L '' Ω` with equivalent `atTop` limits. -/
theorem exists_globalForwardODESol_of_timeReparam (L : E ≃L[ℝ] F) {Ω : Set E}
    {f : E → E} {g : F → F} {α : E → ℝ} {u₀ : E} {u : ℝ → E}
    (hα : ContinuousOn α Ω) (hrel : ∀ p ∈ Ω, g (L p) = (α p)⁻¹ • L (f p))
    (hu : IsGlobalForwardODESol f Ω u₀ u) (hlow : ∃ c₀ > 0, ∀ τ ≥ 0, c₀ ≤ α (u τ)) :
    let tMap : ℝ → ℝ := fun τ ↦ ∫ σ in (0 : ℝ)..τ, α (u σ)
    ∃ τInv : ℝ → ℝ,
      τInv 0 = 0 ∧
      MapsTo τInv (Ici 0) (Ici 0) ∧
      StrictMonoOn τInv (Ici 0) ∧
      ContinuousOn τInv (Ici 0) ∧
      Tendsto τInv atTop atTop ∧
      (∀ τ ≥ 0, τInv (tMap τ) = τ) ∧
      (∀ t ≥ 0, tMap (τInv t) = t) ∧
      IsGlobalForwardODESol g (L '' Ω) (L u₀) (fun t ↦ L (u (τInv t))) ∧
      ∀ p₀ : E, Tendsto u atTop (𝓝 p₀) ↔ Tendsto (fun t ↦ L (u (τInv t))) atTop (𝓝 (L p₀)) := by
  intro tMap
  obtain ⟨c₀, hc₀, hα_ge⟩ := hlow
  let β_ext : ℝ → ℝ := fun σ ↦ α (u (max σ 0))
  have hmax_maps : MapsTo (fun σ : ℝ ↦ max σ 0) univ (Ici 0) := fun _ _ ↦ le_max_right _ _
  have hβ_cont : Continuous β_ext := continuousOn_univ.mp <|
    hα.comp (hu.continuousOn.comp (continuous_id.max continuous_const).continuousOn hmax_maps)
      fun σ _ ↦ hu.mem_domain (le_max_right σ 0)
  have hβ_ge : ∀ σ : ℝ, c₀ ≤ β_ext σ := fun σ ↦ hα_ge (max σ 0) (le_max_right σ 0)
  let T_ext : ℝ → ℝ := fun τ ↦ ∫ σ in (0 : ℝ)..τ, β_ext σ
  have hT_zero : T_ext 0 = 0 := intervalIntegral.integral_same
  have hT_eq : ∀ τ ≥ 0, T_ext τ = tMap τ := fun τ hτ ↦
    intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [Set.uIcc_of_le hτ] at hσ
      dsimp [β_ext]; rw [max_eq_left hσ.1]
  have hT_deriv : ∀ τ : ℝ, HasStrictDerivAt T_ext (β_ext τ) τ :=
    fun τ ↦ hβ_cont.integral_hasStrictDerivAt 0 τ
  have hT_diff : ∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ → c₀ * (τ₂ - τ₁) ≤ T_ext τ₂ - T_ext τ₁ := by
    intro τ₁ τ₂ hle
    rw [intervalIntegral.integral_interval_sub_left
      (hβ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hβ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hβ_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (f := fun _ ↦ c₀) fun σ _ ↦ hβ_ge σ
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hT_mono : StrictMono T_ext := fun τ₁ τ₂ hlt ↦ by
    linarith [hT_diff τ₁ τ₂ hlt.le, mul_pos hc₀ (sub_pos.mpr hlt)]
  have hT_cont : Continuous T_ext :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hT_deriv τ).hasDerivAt.continuousAt
  have hT_atTop : Tendsto T_ext atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc₀)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have h0 := hT_diff 0 τ hτ; rw [hT_zero, sub_zero, sub_zero] at h0; exact h0
  have hT_surj : Surjective T_ext := fun t ↦ mem_range_of_exists_le_of_exists_ge hT_cont
    ⟨min 0 (t / c₀), by
      have h0 := hT_diff (min 0 (t / c₀)) 0 (min_le_left _ _)
      have hm : c₀ * min 0 (t / c₀) ≤ t :=
        (mul_le_mul_of_nonneg_left (min_le_right 0 (t / c₀)) hc₀.le).trans_eq
          (mul_div_cancel₀ t hc₀.ne')
      rw [hT_zero] at h0; linarith⟩
    ⟨max 0 (t / c₀), by
      have h0 := hT_diff 0 (max 0 (t / c₀)) (le_max_left _ _)
      have hm : t ≤ c₀ * max 0 (t / c₀) :=
        (mul_div_cancel₀ t hc₀.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (le_max_right 0 (t / c₀)) hc₀.le)
      rw [hT_zero] at h0; linarith⟩
  let e : ℝ ≃o ℝ := hT_mono.orderIsoOfSurjective T_ext hT_surj
  let τInv : ℝ → ℝ := e.symm
  have hτ_cont : Continuous τInv := e.toHomeomorph.symm.continuous
  have hτ_zero : τInv 0 = 0 := by
    change e.symm 0 = 0; nth_rw 1 [← hT_zero]; exact e.symm_apply_apply 0
  have hτ_maps : MapsTo τInv (Ici 0) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    change 0 ≤ τInv t; rw [← hτ_zero]; exact e.symm.monotone ht
  have hτ_deriv : ∀ t ≥ 0, HasDerivAt τInv (α (u (τInv t)))⁻¹ t := fun t ht ↦ by
    have hpos : 0 < β_ext (τInv t) := hc₀.trans_le (hβ_ge (τInv t))
    have hd := ((hT_deriv (τInv t)).hasDerivAt).of_local_left_inverse
      hτ_cont.continuousAt hpos.ne' (Eventually.of_forall e.apply_symm_apply)
    have hβ_eq : β_ext (τInv t) = α (u (τInv t)) := by
      dsimp [β_ext]; rw [max_eq_left (hτ_maps ht)]
    rwa [hβ_eq] at hd
  refine ⟨τInv, hτ_zero, hτ_maps, e.symm.strictMono.strictMonoOn (Ici 0), hτ_cont.continuousOn,
    e.symm.tendsto_atTop,
    fun τ hτ ↦ by rw [← hT_eq τ hτ]; exact e.symm_apply_apply τ,
    fun t ht ↦ by rw [← hT_eq (τInv t) (hτ_maps ht)]; exact e.apply_symm_apply t,
    isGlobalForwardODESol_iff.mpr ⟨by rw [hτ_zero, hu.apply_zero],
      fun t ht ↦ ⟨u (τInv t), hu.mem_domain (hτ_maps ht), rfl⟩, fun t ht ↦ ?_⟩,
    fun p₀ ↦ ⟨fun hu_lim ↦ (L.continuous.tendsto p₀).comp (hu_lim.comp e.symm.tendsto_atTop),
      fun hy_lim ↦ ?_⟩⟩
  · have hu_comp : HasDerivWithinAt (fun s ↦ u (τInv s))
        ((α (u (τInv t)))⁻¹ • f (u (τInv t))) (Ici 0) t :=
      (hu.hasDerivWithinAt (hτ_maps ht)).scomp t (hτ_deriv t ht).hasDerivWithinAt hτ_maps
    refine (L.hasFDerivAt.comp_hasDerivWithinAt t hu_comp).congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, map_smul,
      hrel (u (τInv t)) (hu.mem_domain (hτ_maps ht))]
  · have huτ_lim : Tendsto (fun t ↦ u (τInv t)) atTop (𝓝 p₀) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
        (L.symm.continuous.tendsto (L p₀)).comp hy_lim
    have htMap_atTop : Tendsto tMap atTop atTop := hT_atTop.congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ; exact hT_eq τ hτ
    refine (huτ_lim.comp htMap_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    dsimp only [Function.comp_apply]
    rw [← hT_eq τ hτ, show τInv (T_ext τ) = τ from e.symm_apply_apply τ]

/-- **Basin-of-attraction covariance under orbital equivalence**: if `L : E ≃L[ℝ] F`, `α` is
continuous and strictly positive on `Ω`, `g (L p) = (α p)⁻¹ • L (f p)` on `Ω`, `α` is bounded
away from `0` along every global forward trajectory of `f` in `Ω`, and `α ∘ L.symm` is bounded
above along every global forward trajectory of `g` in `L '' Ω`, then
`basinOfAttraction g (L '' Ω) (L p₀) = L '' basinOfAttraction f Ω p₀` for every `p₀ : E`. -/
theorem image_basinOfAttraction_of_orbitalEquiv (L : E ≃L[ℝ] F) {Ω : Set E}
    {f : E → E} {g : F → F} {α : E → ℝ}
    (hα : ContinuousOn α Ω) (hα_pos : ∀ p ∈ Ω, 0 < α p)
    (hrel : ∀ p ∈ Ω, g (L p) = (α p)⁻¹ • L (f p))
    (hlow : ∀ u₀ ∈ Ω, ∀ u : ℝ → E, IsGlobalForwardODESol f Ω u₀ u →
      ∃ c₀ > 0, ∀ τ ≥ 0, c₀ ≤ α (u τ))
    (hhigh : ∀ y₀ ∈ L '' Ω, ∀ y : ℝ → F, IsGlobalForwardODESol g (L '' Ω) y₀ y →
      ∃ C₁ > 0, ∀ t ≥ 0, α (L.symm (y t)) ≤ C₁)
    (p₀ : E) :
    basinOfAttraction g (L '' Ω) (L p₀) = L '' basinOfAttraction f Ω p₀ := by
  refine Subset.antisymm ?_ ?_
  · rintro y₀ ⟨hy₀_mem, y, hy_sol, hy_lim⟩
    obtain ⟨u₀, hu₀Ω, rfl⟩ := hy₀_mem
    let α' : F → ℝ := fun q ↦ (α (L.symm q))⁻¹
    have hmaps_symm : MapsTo L.symm (L '' Ω) Ω := by
      rintro _ ⟨p, hp, rfl⟩; simpa only [ContinuousLinearEquiv.symm_apply_apply] using hp
    have hα'_cont : ContinuousOn α' (L '' Ω) :=
      (hα.comp L.symm.continuous.continuousOn hmaps_symm).inv₀
        fun q hq ↦ (hα_pos _ (hmaps_symm hq)).ne'
    have hrel' : ∀ q ∈ L '' Ω, f (L.symm q) = (α' q)⁻¹ • L.symm (g q) := by
      rintro _ ⟨p, hp, rfl⟩
      have hp_ne : α p ≠ 0 := (hα_pos p hp).ne'
      simp only [α', ContinuousLinearEquiv.symm_apply_apply, inv_inv, hrel p hp, map_smul,
        smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
    obtain ⟨C₁, hC₁, hC₁_le⟩ := hhigh (L u₀) ⟨u₀, hu₀Ω, rfl⟩ y hy_sol
    have hlow' : ∃ c₁ > 0, ∀ t ≥ 0, c₁ ≤ α' (y t) :=
      ⟨C₁⁻¹, inv_pos.mpr hC₁, fun t ht ↦ inv_anti₀
        (hα_pos _ (hmaps_symm (hy_sol.mem_domain ht))) (hC₁_le t ht)⟩
    obtain ⟨τInv, _, _, _, _, _, _, _, hu_sol, hiff⟩ :=
      exists_globalForwardODESol_of_timeReparam L.symm hα'_cont hrel' hy_sol hlow'
    have himg : L.symm '' (L '' Ω) = Ω := by
      ext p; simp only [mem_image, exists_exists_and_eq_and, ContinuousLinearEquiv.symm_apply_apply,
        exists_eq_right]
    rw [himg, ContinuousLinearEquiv.symm_apply_apply] at hu_sol
    refine ⟨u₀, ⟨hu₀Ω, fun s ↦ L.symm (y (τInv s)), hu_sol, ?_⟩, rfl⟩
    have hlim' := (hiff (L p₀)).mp hy_lim
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hlim'
  · rintro _ ⟨u₀, ⟨hu₀Ω, u, hu_sol, hu_lim⟩, rfl⟩
    obtain ⟨τInv, _, _, _, _, _, _, _, hy_sol, hiff⟩ :=
      exists_globalForwardODESol_of_timeReparam L hα hrel hu_sol (hlow u₀ hu₀Ω u hu_sol)
    exact ⟨⟨u₀, hu₀Ω, rfl⟩, fun t ↦ L (u (τInv t)), hy_sol, (hiff p₀).mp hu_lim⟩

end OrbitalTimeReparam

/-! ### 5. Concrete Domain-Authentic Planar Witnesses -/

section Witnesses

/-- **Planar spiral repeller witness**: for `f (x, y) = (x - y, x + y)`, the origin `(0, 0)` is a
local repeller and fails forward Lyapunov stability. -/
theorem isLocalRepeller_planar_spiral_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - p.2, p.1 + p.2)
    IsLocalRepeller f (0, 0) ∧ ¬ IsLyapunovStable f (0, 0) := by
  intro f
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else 1
  have hf_eq : f = prodMatrixCLM M := by
    funext p; simp [f, M, prodMatrixCLM_apply]; ring
  have hrep : IsLocalRepeller f (0, 0) :=
    isLocalRepeller_of_hasFDerivAt_antiHurwitz (by simp [f])
      (hf_eq ▸ (prodMatrixCLM M).hasFDerivAt)
      (by norm_num [M, Matrix.trace_fin_two]) (by norm_num [M, Matrix.det_fin_two])
  exact ⟨hrep, hrep.not_isLyapunovStable_of_contDiffAt
    (hf_eq ▸ (prodMatrixCLM M).contDiff.contDiffAt)⟩

/-- **Planar bistable saddle-separated basin witness**: for `f (x, y) = (x - x ^ 3, -y)` on
`ℝ × ℝ`:
1. `(0, 0)` is a planar hyperbolic saddle (hence neither Lyapunov stable nor a local repeller);
2. `(1, 0)` and `(-1, 0)` are locally asymptotically stable equilibria;
3. `basinOfAttraction f univ (1, 0)` and `basinOfAttraction f univ (-1, 0)` are open, contain
   `(1, 0)` and `(-1, 0)` respectively, are pairwise disjoint, and both exclude `(0, 0)`. -/
theorem planar_bistable_saddle_basin_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - p.1 ^ 3, -p.2)
    IsPlanarHyperbolicSaddle f (0, 0) ∧ ¬ IsLyapunovStable f (0, 0) ∧
    ¬ IsLocalRepeller f (0, 0) ∧ IsLocallyAsymptoticallyStable f (1, 0) ∧
    IsLocallyAsymptoticallyStable f (-1, 0) ∧
    (1, 0) ∈ basinOfAttraction f univ (1, 0) ∧ (-1, 0) ∈ basinOfAttraction f univ (-1, 0) ∧
    IsOpen (basinOfAttraction f univ (1, 0)) ∧ IsOpen (basinOfAttraction f univ (-1, 0)) ∧
    Disjoint (basinOfAttraction f univ (1, 0)) (basinOfAttraction f univ (-1, 0)) ∧
    (0, 0) ∉ basinOfAttraction f univ (1, 0) ∧ (0, 0) ∉ basinOfAttraction f univ (-1, 0) := by
  intro f
  have hf_c1 : ContDiff ℝ 1 f := (contDiff_fst.sub (contDiff_fst.pow 3)).prodMk contDiff_snd.neg
  have hf_lip : LocallyLipschitzOn univ f := fun {_} _ ↦
    let ⟨K, U, hU, hK⟩ := hf_c1.contDiffAt.exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  have hf_fderiv : ∀ x₀ : ℝ × ℝ, HasFDerivAt f
      (prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then 1 - 3 * x₀.1 ^ 2 else -1) else 0)) x₀ := fun x₀ ↦ by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 - p.1 ^ 3)
        ((1 - 3 * x₀.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x₀)
      convert hfst.fun_sub (hfst.fun_mul (hfst.fun_mul hfst)) using 1
      · ext p; simp; ring
      · exact ContinuousLinearMap.ext fun p ↦ by simp; ring
    rw [show prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then 1 - 3 * x₀.1 ^ 2 else -1) else 0) =
        ((1 - 3 * x₀.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) from ContinuousLinearMap.ext fun p ↦ by simp]
    exact h1.prodMk (by simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_neg)
  have hsaddle : IsPlanarHyperbolicSaddle f (0, 0) :=
    isPlanarHyperbolicSaddle_of_hasFDerivAt_prodMatrixCLM hf_c1.contDiffAt (by simp [f])
      (hf_fderiv (0, 0)) (by norm_num [Matrix.det_fin_two])
  have hlas₁ : IsLocallyAsymptoticallyStable f (1, 0) :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp [f]) (hf_fderiv (1, 0))
      (by norm_num [Matrix.trace_fin_two]) (by norm_num [Matrix.det_fin_two])
  have hlas₂ : IsLocallyAsymptoticallyStable f (-1, 0) :=
    isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp [f]; norm_num) (hf_fderiv (-1, 0))
      (by norm_num [Matrix.trace_fin_two]) (by norm_num [Matrix.det_fin_two])
  have hmem₀ : (0, 0) ∈ basinOfAttraction f univ (0, 0) :=
    mem_basinOfAttraction_self (mem_univ _) (by simp [f])
  have hne : ∀ {a b : ℝ}, a ≠ b → ((a, (0 : ℝ)) : ℝ × ℝ) ≠ (b, 0) :=
    fun h heq ↦ h (congrArg Prod.fst heq)
  refine ⟨hsaddle, hsaddle.not_isLyapunovStable, hsaddle.not_isLocalRepeller, hlas₁, hlas₂,
    mem_basinOfAttraction_self (mem_univ _) (by simp [f]),
    mem_basinOfAttraction_self (mem_univ _) (by simp [f]; norm_num),
    isOpen_basinOfAttraction_of_isLocallyAsymptoticallyStable isOpen_univ (mem_univ _) hf_lip hlas₁,
    isOpen_basinOfAttraction_of_isLocallyAsymptoticallyStable isOpen_univ (mem_univ _) hf_lip hlas₂,
    disjoint_basinOfAttraction hf_lip (hne (by norm_num)),
    Set.disjoint_left.mp (disjoint_basinOfAttraction hf_lip (hne (by norm_num))) hmem₀,
    Set.disjoint_left.mp (disjoint_basinOfAttraction hf_lip (hne (by norm_num))) hmem₀⟩

end Witnesses

end ODE

end
