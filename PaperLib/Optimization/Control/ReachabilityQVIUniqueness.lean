/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HybridQVI.Viscosity
public import PaperLib.Optimization.Control.ReachabilityQVI
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.PDE.HybridQVI.EvolutionaryComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Viscosity Uniqueness for the Obstacle HJB–QVI via Hybrid QVI Reduction

Global viscosity uniqueness on $[0, T] \times E$ and $[0, \infty) \times E$ for the first-order
obstacle Hamilton–Jacobi–Bellman quasi-variational inequality (HJB–QVI)
$$\min\bigl\{w(t, x) - g(x),\; \partial_t w(t, x) + H(x, \nabla_x w(t, x))\bigr\} = 0,$$
obtained without growth conditions at spatial infinity by reducing to a two-mode forward
evolutionary hybrid HJB–QVI via Kružkov's bounded monotone transformation
$v(t, x) = -\arctan(w(t, x))$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.OptimalControl.isObstacleHJBQVISolOn_Ioc_of_Ioo`: terminal-time viscosity extension
  from $(0, T)$ to $(0, T]$ using the Crandall–Ishii–Lions terminal barrier
  $\pm\varepsilon / (T - t)$.
* `PaperLib.OptimalControl.isFwdHybridQVISolOn_neg_arctan_of_isObstacleHJBQVISolOn`: reduction of
  an obstacle HJB–QVI viscosity solution on $(0, T]$ under a positively $1$-homogeneous Hamiltonian
  to a two-mode forward hybrid HJB–QVI via $v(t, x) = -\arctan(w(t, x))$.
* `PaperLib.OptimalControl.obstacleHJBQVI_uniqueness`: global comparison and uniqueness on
  $[0, T] \times E$ for continuous viscosity solutions of the obstacle HJB–QVI matching at $t = 0$.
* `PaperLib.OptimalControl.eq_reachValue_of_isObstacleHJBQVISolOn`: global uniqueness on
  $[0, \infty) \times E$ identifying any continuous viscosity solution starting from
  $\max\{\nu, g\}$ with `reachValue`.

## References

* A. Bensoussan and J.-L. Lions, *Impulse Control and Quasi-Variational Inequalities*,
  Gauthier-Villars, 1984.
* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, DOI: `10.1007/978-0-8176-4755-1`.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), 1–67,
  DOI: `10.1090/s0273-0979-1992-00266-5`.
* H. Ishii, *On uniqueness and existence of viscosity solutions of fully nonlinear second-order
  elliptic PDE's*, Comm. Pure Appl. Math. **42** (1989), 15–45, DOI: `10.1002/cpa.3160420103`.
* L. C. Evans and P. E. Souganidis, *Differential Games and Representation Formulas for Solutions
  of Hamilton-Jacobi-Isaacs Equations*, Indiana Univ. Math. J. **33** (1984), 773–797,
  DOI: `10.21236/ada127758`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Pointwise

namespace PaperLib.OptimalControl

/-! ### Section 1: Terminal-Time Viscosity Extension from `(0, T)` to `(0, T]` -/

section TerminalExtension

private lemma contDiff_spaceTime_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₀ : ℝ) (x₀ : E) :
    ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))

private lemma contDiffAt_add_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ φ t x + (t - t₀) ^ 2 + ‖x - x₀‖ ^ 2) (t₀, x₀) := by
  have heq : (Function.uncurry fun t x ↦ φ t x + (t - t₀) ^ 2 + ‖x - x₀‖ ^ 2) =
      fun q : ℝ × E ↦ Function.uncurry φ q + ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) := by
    ext ⟨t, x⟩; simp [add_assoc]
  rw [heq]
  exact hφ.add ((contDiff_spaceTime_quad t₀ x₀).contDiffAt.of_le le_top)

private lemma deriv_time_eq_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    deriv (fun s ↦ ψ s x) t = fderiv ℝ (Function.uncurry ψ) (t, x) (1, (0 : E)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hψ.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma gradient_space_eq_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (t, x)) :
    gradient (ψ t) x = (toDual ℝ E).symm
      ((fderiv ℝ (Function.uncurry ψ) (t, x)).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) := by
  have hx : HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hf : fderiv ℝ (ψ t) x = (fderiv ℝ (Function.uncurry ψ) (t, x)).comp
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) :=
    (hψ.hasFDerivAt.comp x hx).fderiv
  simp only [gradient, hf]

private lemma deriv_add_quad_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) :
    deriv (fun s ↦ φ s x₀ + (s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) t₀ =
      deriv (fun s ↦ φ s x₀) t₀ := by
  have hφt : DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ := by
    have hpair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) t₀ :=
      differentiableAt_id.prodMk (differentiableAt_const x₀)
    exact hφ.comp t₀ hpair
  have hq : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) 0 t₀ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    simpa using h2.add_const (‖x₀ - x₀‖ ^ 2)
  have heq : (fun s ↦ φ s x₀ + (s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) =
      fun s ↦ φ s x₀ + ((s - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2) := by
    ext s; ring
  rw [heq]
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma gradient_add_quad_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : ℝ → E → ℝ) (t₀ : ℝ) (x₀ : E)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) :
    gradient (fun y ↦ φ t₀ y + (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) x₀ =
      gradient (φ t₀) x₀ := by
  have hφx : DifferentiableAt ℝ (φ t₀) x₀ :=
    hφ.comp x₀ ((differentiableAt_const t₀).prodMk differentiableAt_id)
  have hnorm : DifferentiableAt ℝ (fun y : E ↦ (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) x₀ :=
    (differentiableAt_const _).add (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).differentiableAt
  have hgrad0 : (toDual ℝ E).symm (fderiv ℝ (fun y : E ↦ (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) x₀) = 0 := by
    have hf : fderiv ℝ (fun y : E ↦ (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) x₀ =
        fderiv ℝ (fun y : E ↦ ‖y - x₀‖ ^ 2) x₀ := by
      rw [fderiv_const_add]
    rw [hf]
    simpa [gradient] using (TauCeti.hasGradientAt_norm_sq_sub x₀ x₀).gradient
  have heq : (fun y ↦ φ t₀ y + (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) =
      fun y ↦ φ t₀ y + ((t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) := by
    ext y; ring
  have hf : fderiv ℝ (fun y ↦ φ t₀ y + ((t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (φ t₀) x₀ + fderiv ℝ (fun y : E ↦ (t₀ - t₀) ^ 2 + ‖y - x₀‖ ^ 2) x₀ :=
    fderiv_add hφx hnorm
  rw [heq, gradient, hf, map_add, hgrad0, add_zero]
  rfl

private lemma deriv_div_sub_left {T ε t : ℝ} (ht : t < T) :
    deriv (fun s ↦ ε / (T - s)) t = ε / (T - t) ^ 2 := by
  have hne : T - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun s : ℝ ↦ (T - s)⁻¹) (-(-1) / (T - t) ^ 2) t := h1.inv hne
  have h3 : HasDerivAt (fun s : ℝ ↦ ε / (T - s)) (ε * (-(-1) / (T - t) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using h2.const_mul ε
  rw [h3.deriv]; ring

private lemma exists_terminal_barrier_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 < T) {u φ : ℝ → E → ℝ} {x₀ : E}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (T, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Ioc 0 T) Set.univ u φ T x₀) :
    ∃ r > 0, r < T ∧
      (∀ q ∈ Icc (T - r) T ×ˢ closedBall x₀ r,
        ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2) q) ∧
      ∃ (t_ε : ℝ → ℝ) (x_ε : ℝ → E),
        Tendsto t_ε (𝓝[>] 0) (𝓝 T) ∧ Tendsto x_ε (𝓝[>] 0) (𝓝 x₀) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          t_ε ε ∈ Ioo (T - r) T ∧ x_ε ε ∈ ball x₀ r ∧
          TauCeti.PDE.TouchesEvoFromAboveOn (Ioo 0 T) Set.univ u
            (fun t x ↦ φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2 + ε / (T - t) +
              (u (t_ε ε) (x_ε ε) -
                (φ (t_ε ε) (x_ε ε) + (t_ε ε - T) ^ 2 + ‖x_ε ε - x₀‖ ^ 2 + ε / (T - t_ε ε))))
            (t_ε ε) (x_ε ε) := by
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2
  have hψ_cd0 : ContDiffAt ℝ 1 (Function.uncurry ψ) (T, x₀) := contDiffAt_add_quad hφ
  have hψ_cd_ev : ∀ᶠ q in 𝓝 (T, x₀), ContDiffAt ℝ 1 (Function.uncurry ψ) q :=
    hψ_cd0.eventually (by simp)
  rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨_, _, hueq, hle_ev⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hle_ev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hle_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hψ_cd_ev
  set r : ℝ := min (T / 2) (min (r₁ / 2) (r₂ / 2))
  have hr_pos : 0 < r := lt_min (half_pos hT) (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
  have hr_lt_T : r < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hr_lt_r₁ : r < r₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁_pos)
  have hr_lt_r₂ : r < r₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂_pos)
  let K : Set (ℝ × E) := Icc (T - r) T ×ˢ closedBall x₀ r
  have hK_sub_Icc : K ⊆ Icc 0 T ×ˢ Set.univ := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], hq.1.2⟩, mem_univ _⟩
  have hK_dist_lt : ∀ q ∈ K, dist q (T, x₀) < r₂ := fun q hq ↦ by
    rw [Prod.dist_eq, Real.dist_eq]
    have h1 : |q.1 - T| ≤ r := abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    exact (max_le h1 (mem_closedBall.mp hq.2)).trans_lt hr_lt_r₂
  have hK_cd : ∀ q ∈ K, ContDiffAt ℝ 1 (Function.uncurry ψ) q := fun q hq ↦
    hr₂ (hK_dist_lt q hq)
  have hu_le_φ_K : ∀ q ∈ K, q.1 < T → u q.1 q.2 ≤ φ q.1 q.2 := fun q hq hqT ↦ by
    have hd : dist q (T, x₀) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq]
      have h1 : |q.1 - T| ≤ r := abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      exact (max_le h1 (mem_closedBall.mp hq.2)).trans_lt hr_lt_r₁
    exact hr₁ hd ⟨⟨by linarith [hq.1.1], hq.1.2⟩, mem_univ _⟩
  have hψ_cont_K : ContinuousOn (Function.uncurry ψ) K := fun q hq ↦
    ((hK_cd q hq).differentiableAt one_ne_zero).continuousAt.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun q : ℝ × E ↦ u q.1 q.2 - ψ q.1 q.2) K :=
    (hu_cont.mono hK_sub_Icc).sub hψ_cont_K
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hK_ne : K.Nonempty := ⟨(T, x₀), ⟨⟨by linarith, le_rfl⟩, mem_closedBall_self hr_pos.le⟩⟩
  obtain ⟨q_max, _, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hdiff_cont
  set M : ℝ := u q_max.1 q_max.2 - ψ q_max.1 q_max.2
  set c₀ : ℝ := u (T - r / 2) x₀ - ψ (T - r / 2) x₀
  have hc₀_le_M : c₀ ≤ M :=
    hq_max (a := (T - r / 2, x₀)) ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩
  let δ : ℝ → ℝ := fun ε ↦ min (r / 4) (ε / (M - c₀ + 2 * ε / r + 1))
  have hδ_pos : ∀ {ε : ℝ}, 0 < ε → 0 < δ ε := fun {ε} hε ↦ by
    have h2 : 0 < 2 * ε / r := by positivity
    exact lt_min (by positivity) (div_pos hε (by linarith))
  have hδ_lt : ∀ {ε : ℝ}, 0 < ε → δ ε < r / 2 := fun {ε} _ ↦
    (min_le_left _ _).trans_lt (by linarith)
  have hex_max : ∀ ε : ℝ, 0 < ε →
      ∃ q ∈ Icc (T - r) (T - δ ε) ×ˢ closedBall x₀ r,
        ∀ q' ∈ Ico (T - r) T ×ˢ closedBall x₀ r,
          u q'.1 q'.2 - ψ q'.1 q'.2 - ε / (T - q'.1) ≤
            u q.1 q.2 - ψ q.1 q.2 - ε / (T - q.1) := by
    intro ε hε
    let Kε : Set (ℝ × E) := Icc (T - r) (T - δ ε) ×ˢ closedBall x₀ r
    have hKε_sub : Kε ⊆ K := prod_mono (Icc_subset_Icc_right (by linarith [hδ_pos hε])) Subset.rfl
    have hΦ_cont : ContinuousOn (fun q : ℝ × E ↦ u q.1 q.2 - ψ q.1 q.2 - ε / (T - q.1)) Kε := by
      refine (hdiff_cont.mono hKε_sub).sub (continuousOn_const.div ?_ ?_)
      · exact (continuous_const.sub continuous_fst).continuousOn
      · intro q hq; linarith [hq.1.2, hδ_pos hε]
    have hKε_ne : Kε.Nonempty :=
      ⟨(T - r / 2, x₀), ⟨⟨by linarith, by linarith [hδ_lt hε]⟩, mem_closedBall_self hr_pos.le⟩⟩
    obtain ⟨qε, hqε_mem, hqε_max⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall x₀ r)).exists_isMaxOn hKε_ne hΦ_cont
    refine ⟨qε, hqε_mem, fun q' hq' ↦ ?_⟩
    by_cases hle_δ : q'.1 ≤ T - δ ε
    · exact hqε_max ⟨⟨hq'.1.1, hle_δ⟩, hq'.2⟩
    · push Not at hle_δ
      have hq'_K : q' ∈ K := ⟨⟨hq'.1.1, hq'.1.2.le⟩, hq'.2⟩
      have hT_sub : 0 < T - q'.1 := sub_pos.mpr hq'.1.2
      have hdiv_ge : M - c₀ + 2 * ε / r + 1 ≤ ε / (T - q'.1) := by
        have h1 : T - q'.1 < ε / (M - c₀ + 2 * ε / r + 1) := by
          have hδ_le : δ ε ≤ ε / (M - c₀ + 2 * ε / r + 1) := min_le_right _ _
          linarith
        have hden : 0 < M - c₀ + 2 * ε / r + 1 := by
          have : 0 < 2 * ε / r := by positivity
          linarith
        rw [le_div_iff₀ hT_sub]
        have h2 := (lt_div_iff₀ hden).mp h1
        linarith
      have hmid_mem : (T - r / 2, x₀) ∈ Kε :=
        ⟨⟨by linarith, by linarith [hδ_lt hε]⟩, mem_closedBall_self hr_pos.le⟩
      have hmid_val : u (T - r / 2) x₀ - ψ (T - r / 2) x₀ - ε / (T - (T - r / 2)) =
          c₀ - 2 * ε / r := by
        dsimp only [c₀]; rw [sub_sub_cancel]; field_simp
      have hq'_le : u q'.1 q'.2 - ψ q'.1 q'.2 - ε / (T - q'.1) ≤ c₀ - 2 * ε / r := by
        have := hq_max hq'_K
        change u q'.1 q'.2 - ψ q'.1 q'.2 ≤ M at this
        linarith
      exact hq'_le.trans (hmid_val.symm.trans_le (hqε_max hmid_mem))
  choose q_pos hq_pos_spec using fun ε : {x : ℝ // 0 < x} ↦ hex_max ε.1 ε.2
  let q_ε : ℝ → ℝ × E := fun ε ↦ if h : 0 < ε then q_pos ⟨ε, h⟩ else (T, x₀)
  have hq_ε_spec : ∀ {ε : ℝ}, 0 < ε →
      q_ε ε ∈ Icc (T - r) (T - δ ε) ×ˢ closedBall x₀ r ∧
      ∀ q' ∈ Ico (T - r) T ×ˢ closedBall x₀ r,
        u q'.1 q'.2 - ψ q'.1 q'.2 - ε / (T - q'.1) ≤
          u (q_ε ε).1 (q_ε ε).2 - ψ (q_ε ε).1 (q_ε ε).2 - ε / (T - (q_ε ε).1) := by
    intro ε hε
    simp only [q_ε, hε, ↓reduceDIte]
    exact hq_pos_spec ⟨ε, hε⟩
  let t_ε : ℝ → ℝ := fun ε ↦ (q_ε ε).1
  let x_ε : ℝ → E := fun ε ↦ (q_ε ε).2
  have hquad_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (t_ε ε - T) ^ 2 + ‖x_ε ε - x₀‖ ^ 2 ≤
        ψ (T - Real.sqrt ε) x₀ - u (T - Real.sqrt ε) x₀ + Real.sqrt ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (r / 2) ^ 2 by positivity)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hsqrt_lt : Real.sqrt ε < r / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
      exact Real.sqrt_lt_sqrt hε_pos.le hε.2
    obtain ⟨hqmem, hqmax⟩ := hq_ε_spec hε_pos
    have hqK : q_ε ε ∈ K := ⟨⟨hqmem.1.1, by linarith [hqmem.1.2, hδ_pos hε_pos]⟩, hqmem.2⟩
    have hqT : (q_ε ε).1 < T := by linarith [hqmem.1.2, hδ_pos hε_pos]
    have hu_le : u (t_ε ε) (x_ε ε) ≤ φ (t_ε ε) (x_ε ε) := hu_le_φ_K (q_ε ε) hqK hqT
    have htest_mem : (T - Real.sqrt ε, x₀) ∈ Ico (T - r) T ×ˢ closedBall x₀ r :=
      ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩
    have hcomp := hqmax (T - Real.sqrt ε, x₀) htest_mem
    have hdiv_sqrt : ε / (T - (T - Real.sqrt ε)) = Real.sqrt ε := by
      rw [sub_sub_cancel, Real.div_sqrt]
    have hdiv_pos : 0 < ε / (T - t_ε ε) := div_pos hε_pos (sub_pos.mpr hqT)
    dsimp only [t_ε, x_ε]
    have _hψ_expand : ψ (q_ε ε).1 (q_ε ε).2 =
        φ (q_ε ε).1 (q_ε ε).2 + ((q_ε ε).1 - T) ^ 2 + ‖(q_ε ε).2 - x₀‖ ^ 2 := rfl
    linarith
  have hrhs_tendsto : Tendsto
      (fun ε : ℝ ↦ ψ (T - Real.sqrt ε) x₀ - u (T - Real.sqrt ε) x₀ + Real.sqrt ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hsqrt_t : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
        (congrArg 𝓝 Real.sqrt_zero)
    have hpair : Tendsto (fun ε : ℝ ↦ (T -
      Real.sqrt ε, x₀)) (𝓝[>] 0) (𝓝[Icc 0 T ×ˢ Set.univ] (T, x₀)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      have ht_sub : Tendsto (fun ε : ℝ ↦ T - Real.sqrt ε) (𝓝[>] 0) (𝓝 T) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := T)).sub hsqrt_t
      refine ⟨ht_sub.prodMk tendsto_const_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (r / 2) ^ 2 by positivity)] with ε hε
      have hsqrt_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
      have hsqrt_lt : Real.sqrt ε < r / 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
        exact Real.sqrt_lt_sqrt hε.1.le hε.2
      exact ⟨⟨by linarith, by linarith⟩, mem_univ x₀⟩
    have hψ_cont0 : ContinuousAt (Function.uncurry ψ) (T, x₀) :=
      (hψ_cd0.differentiableAt one_ne_zero).continuousAt
    have hu_cont0 : ContinuousWithinAt (Function.uncurry u) (Icc 0 T ×ˢ Set.univ) (T, x₀) :=
      hu_cont (T, x₀) ⟨⟨hT.le, le_rfl⟩, mem_univ x₀⟩
    have hlim := ((hψ_cont0.tendsto.comp (hpair.mono_right nhdsWithin_le_nhds)).sub
      (hu_cont0.tendsto.comp hpair)).add hsqrt_t
    have hzero : Function.uncurry ψ (T, x₀) - Function.uncurry u (T, x₀) + 0 = 0 := by
      dsimp only [ψ, Function.uncurry_def]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
        add_zero]
      linarith [hueq]
    exact hlim.trans_eq (congrArg 𝓝 hzero)
  have hsq_t : Tendsto (fun ε ↦ (t_ε ε - T) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (.of_forall fun _ ↦ sq_nonneg _)
      (hquad_bound.mono fun ε h ↦ by linarith [norm_nonneg (x_ε ε - x₀), sq_nonneg ‖x_ε ε - x₀‖])
  have hsq_x : Tendsto (fun ε ↦ ‖x_ε ε - x₀‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (.of_forall fun _ ↦ sq_nonneg _)
      (hquad_bound.mono fun ε h ↦ by linarith [sq_nonneg (t_ε ε - T)])
  have ht_tendsto : Tendsto t_ε (𝓝[>] 0) (𝓝 T) := by
    have habs : Tendsto (fun ε ↦ |t_ε ε - T|) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq_t
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  have hx_tendsto : Tendsto x_ε (𝓝[>] 0) (𝓝 x₀) := by
    have hnorm : Tendsto (fun ε ↦ ‖x_ε ε - x₀‖) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq_x
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
    rwa [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨r, hr_pos, hr_lt_T, hK_cd, t_ε, x_ε, ht_tendsto, hx_tendsto, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht_tendsto (Ioi_mem_nhds (by linarith : T - r < T)),
    hx_tendsto (Metric.ball_mem_nhds x₀ hr_pos)] with ε hε hgt_r hball_x
  have hε_pos : 0 < ε := hε
  have hgt_r' : T - r < t_ε ε := hgt_r
  obtain ⟨hqmem, hqmax⟩ := hq_ε_spec hε_pos
  have hlt_T : t_ε ε < T := by linarith [hqmem.1.2, hδ_pos hε_pos]
  refine ⟨⟨hgt_r', hlt_T⟩, hball_x, ?_⟩
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
  refine ⟨⟨by linarith, hlt_T⟩, mem_univ _, by ring, ?_⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith, hlt_T⟩, mem_univ _⟩)]
  have hopen : Ioo (T - r) T ×ˢ ball x₀ r ∈ 𝓝 (t_ε ε, x_ε ε) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨hgt_r', hlt_T⟩, hball_x⟩
  filter_upwards [hopen] with q hq
  have h1 := hqmax q ⟨⟨hq.1.1.le, hq.1.2⟩, ball_subset_closedBall hq.2⟩
  dsimp only [t_ε, x_ε, ψ] at h1 ⊢
  linarith

private lemma isObstacleHJBQVISubsolOn_Ioc_of_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {w : ℝ → E → ℝ}
    (hT : 0 < T) (hH_cont : Continuous (Function.uncurry H)) (hg_cont : Continuous g)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ))
    (hw_sub : IsObstacleHJBQVISubsolOn H g (Ioo 0 T) w) :
    IsObstacleHJBQVISubsolOn H g (Ioc 0 T) w := by
  rw [isObstacleHJBQVISubsolOn_iff] at hw_sub ⊢
  intro t₀ x₀ φ hφ ht
  have ht₀ : t₀ ∈ Ioc 0 T := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht).1
  by_cases hlt : t₀ < T
  · exact hw_sub t₀ x₀ φ hφ (ht.mono Ioo_subset_Ioc_self Subset.rfl ⟨ht₀.1, hlt⟩ (mem_univ x₀))
  · have heqT : t₀ = T := le_antisymm ht₀.2 (le_of_not_gt hlt)
    subst t₀
    rw [or_iff_not_imp_left]; intro hg_not
    have hg_lt0 : g x₀ < w T x₀ := lt_of_not_ge hg_not
    obtain ⟨r, _, hr_lt_T, hK_cd, t_ε, x_ε, ht_tendsto, hx_tendsto, hev⟩ :=
      exists_terminal_barrier_max hT hw_cont hφ ht
    let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2
    have hψ_cd0 : ContDiffAt ℝ 1 (Function.uncurry ψ) (T, x₀) := contDiffAt_add_quad hφ
    have hψ_diff0 : DifferentiableAt ℝ (Function.uncurry ψ) (T, x₀) :=
      hψ_cd0.differentiableAt one_ne_zero
    have hg_lt_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (x_ε ε) < w (t_ε ε) (x_ε ε) := by
      have hpair : Tendsto (fun ε ↦ (t_ε ε, x_ε ε)) (𝓝[>] 0) (𝓝[Icc 0 T ×ˢ Set.univ] (T, x₀)) := by
        rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
        refine ⟨ht_tendsto.prodMk hx_tendsto, ?_⟩
        filter_upwards [hev] with ε h
        exact ⟨⟨by linarith [h.1.1], h.1.2.le⟩, mem_univ _⟩
      have hw0 : ContinuousWithinAt (Function.uncurry w) (Icc 0 T ×ˢ Set.univ) (T, x₀) :=
        hw_cont (T, x₀) ⟨⟨hT.le, le_rfl⟩, mem_univ x₀⟩
      have hg0 : ContinuousAt g x₀ := hg_cont.continuousAt
      exact (hg0.tendsto.comp hx_tendsto).eventually_lt (hw0.tendsto.comp hpair) hg_lt0
    have hpde_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε) + H (x_ε ε) (gradient (ψ (t_ε ε)) (x_ε ε)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hev, hg_lt_ev] with ε hε ⟨ht_mem, hx_mem, htouch⟩ hglt
      have hε_pos : 0 < ε := hε
      have hψ_cd_ε : ContDiffAt ℝ 1 (Function.uncurry ψ) (t_ε ε, x_ε ε) :=
        hK_cd (t_ε ε, x_ε ε) ⟨⟨ht_mem.1.le, ht_mem.2.le⟩, ball_subset_closedBall hx_mem⟩
      have hbar_cd : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε / (T - q.1) +
          (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) (t_ε ε, x_ε ε) := by
        have hinv : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ε / (T - q.1)) (t_ε ε, x_ε ε) := by
          have hsub : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ T - q.1) (t_ε ε, x_ε ε) :=
            contDiffAt_const.sub contDiff_fst.contDiffAt
          exact contDiffAt_const.div hsub (sub_ne_zero.mpr (ne_of_gt ht_mem.2))
        exact hinv.add contDiffAt_const
      have htest_cd : ContDiffAt ℝ 1
          (Function.uncurry fun t x ↦ ψ t x + ε / (T - t) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) (t_ε ε, x_ε ε) := by
        have heq : (Function.uncurry fun t x ↦ ψ t x + ε / (T - t) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) =
            fun q : ℝ × E ↦ Function.uncurry ψ q + (ε / (T - q.1) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) := by
          ext ⟨t, x⟩; simp [add_assoc]
        rw [heq]; exact hψ_cd_ε.add hbar_cd
      have hpde := (hw_sub (t_ε ε) (x_ε ε) _ htest_cd htouch).resolve_left (not_le_of_gt hglt)
      have hψt_diff : DifferentiableAt ℝ (fun t ↦ ψ t (x_ε ε)) (t_ε ε) := by
        have hpair : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x_ε ε)) (t_ε ε) :=
          differentiableAt_id.prodMk (differentiableAt_const _)
        exact (hψ_cd_ε.differentiableAt one_ne_zero).comp (t_ε ε) hpair
      have hbar_diff : DifferentiableAt ℝ (fun t : ℝ ↦ ε / (T - t) +
          (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) (t_ε ε) := by
        have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ T - t) (t_ε ε) :=
          (differentiableAt_const T).fun_sub differentiableAt_id
        exact ((differentiableAt_const ε).fun_div h1
          (sub_ne_zero.mpr (ne_of_gt ht_mem.2))).fun_add (differentiableAt_const _)
      have hdt_eq : deriv (fun t ↦ ψ t (x_ε ε) + ε / (T - t) +
          (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) (t_ε ε) =
          deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε) + ε / (T - t_ε ε) ^ 2 := by
        have heq : (fun t ↦ ψ t (x_ε ε) + ε / (T - t) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) =
            fun t ↦ ψ t (x_ε ε) + (ε / (T - t) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) := by
          ext t; ring
        rw [heq, deriv_fun_add hψt_diff hbar_diff]
        congr 1; rw [deriv_add_const, deriv_div_sub_left ht_mem.2]
      have hgrad_eq : gradient (fun x ↦ ψ (t_ε ε) x + ε / (T - t_ε ε) +
          (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) (x_ε ε) =
          gradient (ψ (t_ε ε)) (x_ε ε) := by
        have heq : (fun x ↦ ψ (t_ε ε) x + ε / (T - t_ε ε) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) =
            fun x ↦ ψ (t_ε ε) x + (ε / (T - t_ε ε) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) + ε / (T - t_ε ε)))) := by
          ext x; ring
        rw [heq, gradient, fderiv_add_const]; rfl
      rw [hdt_eq, hgrad_eq] at hpde
      have hpos : 0 < ε / (T - t_ε ε) ^ 2 := div_pos hε_pos (sq_pos_of_pos (sub_pos.mpr ht_mem.2))
      linarith
    have hfderiv_cont : ContinuousAt (fderiv ℝ (Function.uncurry ψ)) (T, x₀) :=
      hψ_cd0.continuousAt_fderiv one_ne_zero
    have hpair_lim : Tendsto (fun ε ↦ (t_ε ε, x_ε ε)) (𝓝[>] 0) (𝓝 (T, x₀)) :=
      (ht_tendsto.prodMk hx_tendsto).trans_eq nhds_prod_eq.symm
    have hdt_lim : Tendsto (fun ε ↦ deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε))
        (𝓝[>] 0) (𝓝 (deriv (fun t ↦ ψ t x₀) T)) := by
      have hev_eq : (fun ε ↦ deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε)) =ᶠ[𝓝[>] 0]
          fun ε ↦ fderiv ℝ (Function.uncurry ψ) (t_ε ε, x_ε ε) (1, (0 : E)) := by
        filter_upwards [hev] with ε ⟨ht_mem, hx_mem, _⟩
        have hcd := hK_cd (t_ε ε, x_ε ε) ⟨⟨ht_mem.1.le, ht_mem.2.le⟩, ball_subset_closedBall hx_mem⟩
        exact deriv_time_eq_fderiv_apply (hcd.differentiableAt one_ne_zero)
      rw [deriv_time_eq_fderiv_apply hψ_diff0]
      refine Tendsto.congr' hev_eq.symm ?_
      exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : E))).continuous.tendsto _).comp
        (hfderiv_cont.tendsto.comp hpair_lim)
    have hgrad_lim : Tendsto (fun ε ↦ gradient (ψ (t_ε ε)) (x_ε ε))
        (𝓝[>] 0) (𝓝 (gradient (ψ T) x₀)) := by
      have hev_eq : (fun ε ↦ gradient (ψ (t_ε ε)) (x_ε ε)) =ᶠ[𝓝[>] 0]
          fun ε ↦ (toDual ℝ E).symm ((fderiv ℝ (Function.uncurry ψ) (t_ε ε, x_ε ε)).comp
            ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) := by
        filter_upwards [hev] with ε ⟨ht_mem, hx_mem, _⟩
        have hcd := hK_cd (t_ε ε, x_ε ε) ⟨⟨ht_mem.1.le, ht_mem.2.le⟩, ball_subset_closedBall hx_mem⟩
        exact gradient_space_eq_fderiv_apply (hcd.differentiableAt one_ne_zero)
      rw [gradient_space_eq_fderiv_apply hψ_diff0]
      refine Tendsto.congr' hev_eq.symm ?_
      have hcomp_cont : Continuous (fun D : ℝ × E →L[ℝ] ℝ ↦
          (toDual ℝ E).symm (D.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))) :=
        (toDual ℝ E).symm.continuous.comp
          (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ |>.flip
            ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).continuous
      exact (hcomp_cont.tendsto _).comp (hfderiv_cont.tendsto.comp hpair_lim)
    have hH_lim : Tendsto (fun ε ↦ H (x_ε ε) (gradient (ψ (t_ε ε)) (x_ε ε)))
        (𝓝[>] 0) (𝓝 (H x₀ (gradient (ψ T) x₀))) :=
      (hH_cont.continuousAt.tendsto).comp
        ((hx_tendsto.prodMk hgrad_lim).trans_eq nhds_prod_eq.symm)
    have hlim := le_of_tendsto (hdt_lim.add hH_lim) hpde_ev
    have hdt0 : deriv (fun t ↦ ψ t x₀) T = deriv (fun t ↦ φ t x₀) T :=
      deriv_add_quad_at φ T x₀ (hφ.differentiableAt one_ne_zero)
    have hgrad0 : gradient (ψ T) x₀ = gradient (φ T) x₀ :=
      gradient_add_quad_at φ T x₀ (hφ.differentiableAt one_ne_zero)
    rw [hdt0, hgrad0] at hlim
    exact hlim

private lemma obstacle_le_of_isObstacleHJBQVISupersolOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {w : ℝ → E → ℝ}
    (hg_cont : Continuous g)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ))
    (hw_sup : IsObstacleHJBQVISupersolOn H g (Ioo 0 T) w)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : E) :
    g x ≤ w t x := by
  rw [isObstacleHJBQVISupersolOn_iff] at hw_sup
  set r : ℝ := min (t / 2) ((T - t) / 2)
  have hr_pos : 0 < r := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hr_lt_t : r < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
  have hr_lt_Tt : r < T - t := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ht.2))
  let K : Set (ℝ × E) := Icc (t - r) (t + r) ×ˢ closedBall x r
  have hK_sub_Ioo : K ⊆ Ioo 0 T ×ˢ Set.univ := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  have hK_sub_Icc : K ⊆ Icc 0 T ×ˢ Set.univ := fun q hq ↦
    ⟨⟨(hK_sub_Ioo hq).1.1.le, (hK_sub_Ioo hq).1.2.le⟩, mem_univ _⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x r)
  have hK_ne : K.Nonempty := ⟨(t, x), ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩⟩
  obtain ⟨q_min, _, hq_min⟩ := hK_comp.exists_isMinOn hK_ne (hw_cont.mono hK_sub_Icc)
  set m : ℝ := w q_min.1 q_min.2
  have hex_n : ∀ n : ℕ, ∃ q ∈ K, ∀ q' ∈ K,
      w q.1 q.2 + (n : ℝ) * ((q.1 - t) ^ 2 + ‖q.2 - x‖ ^ 2) ≤
        w q'.1 q'.2 + (n : ℝ) * ((q'.1 - t) ^ 2 + ‖q'.2 - x‖ ^ 2) := by
    intro n
    have hcont_n : ContinuousOn (fun q : ℝ × E ↦
        w q.1 q.2 + (n : ℝ) * ((q.1 - t) ^ 2 + ‖q.2 - x‖ ^ 2)) K :=
      (hw_cont.mono hK_sub_Icc).add
        (continuousOn_const.mul (contDiff_spaceTime_quad t x).continuous.continuousOn)
    exact hK_comp.exists_isMinOn hK_ne hcont_n
  choose q_n hq_n_mem hq_n_min using hex_n
  let s_n : ℕ → ℝ := fun n ↦ (q_n n).1
  let y_n : ℕ → E := fun n ↦ (q_n n).2
  have hquad_le : ∀ n : ℕ, 1 ≤ n →
      (s_n n - t) ^ 2 + ‖y_n n - x‖ ^ 2 ≤ (w t x - m) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := hq_n_min n (t, x) ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr_pos.le⟩
    have hm : m ≤ w (s_n n) (y_n n) := hq_min (hq_n_mem n)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      add_zero, mul_zero] at h1
    rw [le_div_iff₀ hn_pos]
    dsimp only [s_n, y_n]
    linarith
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ (w t x - m) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsq_s : Tendsto (fun n ↦ (s_n n - t) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tendsto
      (.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        linarith [hquad_le n hn, sq_nonneg ‖y_n n - x‖]⟩)
  have hsq_y : Tendsto (fun n ↦ ‖y_n n - x‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tendsto
      (.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        linarith [hquad_le n hn, sq_nonneg (s_n n - t)]⟩)
  have hs_tendsto : Tendsto s_n atTop (𝓝 t) := by
    have habs : Tendsto (fun n ↦ |s_n n - t|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq_s
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  have hy_tendsto : Tendsto y_n atTop (𝓝 x) := by
    have hnorm : Tendsto (fun n ↦ ‖y_n n - x‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq_y
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
    rwa [tendsto_iff_norm_sub_tendsto_zero]
  have hge_ev : ∀ᶠ n in atTop, g (y_n n) ≤ w (s_n n) (y_n n) := by
    filter_upwards [hs_tendsto (Ioo_mem_nhds (by linarith : t - r < t) (by linarith : t < t + r)),
      hy_tendsto (Metric.ball_mem_nhds x hr_pos)] with n hs hy
    let φ_n : ℝ → E → ℝ := fun s y ↦
      w (s_n n) (y_n n) - (n : ℝ) * (((s - t) ^ 2 + ‖y - x‖ ^ 2) -
        ((s_n n - t) ^ 2 + ‖y_n n - x‖ ^ 2))
    have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ_n) (s_n n, y_n n) := by
      have hquad := ((contDiff_spaceTime_quad t x).contDiffAt (x := (s_n n, y_n n))).of_le
        (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
      exact contDiffAt_const.sub (contDiffAt_const.mul (hquad.sub contDiffAt_const))
    have htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo 0 T) Set.univ w φ_n (s_n n) (y_n n) := by
      rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
      refine ⟨(hK_sub_Ioo (hq_n_mem n)).1, mem_univ _, by simp [φ_n], ?_⟩
      rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨(hK_sub_Ioo (hq_n_mem n)).1, mem_univ _⟩)]
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hs, hy⟩] with q hq
      have h1 := hq_n_min n q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ball_subset_closedBall hq.2⟩
      dsimp only [φ_n, s_n, y_n] at h1 ⊢
      linarith
    exact (hw_sup (s_n n) (y_n n) φ_n hφ_cd htouch).1
  have hpair : Tendsto (fun n ↦ (s_n n, y_n n)) atTop (𝓝[Icc 0 T ×ˢ Set.univ] (t, x)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    exact ⟨hs_tendsto.prodMk hy_tendsto, .of_forall fun n ↦ hK_sub_Icc (hq_n_mem n)⟩
  exact le_of_tendsto_of_tendsto (hg_cont.continuousAt.tendsto.comp hy_tendsto)
    ((hw_cont (t, x) ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩).tendsto.comp hpair) hge_ev

private lemma isObstacleHJBQVISupersolOn_Ioc_of_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {w : ℝ → E → ℝ}
    (hT : 0 < T) (hH_cont : Continuous (Function.uncurry H)) (hg_cont : Continuous g)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ))
    (hw_sup : IsObstacleHJBQVISupersolOn H g (Ioo 0 T) w) :
    IsObstacleHJBQVISupersolOn H g (Ioc 0 T) w := by
  rw [isObstacleHJBQVISupersolOn_iff]
  intro t₀ x₀ φ hφ ht
  have ht₀ : t₀ ∈ Ioc 0 T := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht).1
  by_cases hlt : t₀ < T
  · exact (isObstacleHJBQVISupersolOn_iff.mp hw_sup) t₀ x₀ φ hφ
      (ht.mono Ioo_subset_Ioc_self Subset.rfl ⟨ht₀.1, hlt⟩ (mem_univ x₀))
  · have heqT : t₀ = T := le_antisymm ht₀.2 (le_of_not_gt hlt)
    subst t₀
    refine ⟨?_, ?_⟩
    · let s_k : ℕ → ℝ := fun k ↦ T - min (T / 2) (1 / (k + 1 : ℝ))
      have hs_mem : ∀ k : ℕ, s_k k ∈ Ioo 0 T := fun k ↦ by
        have hmin_pos : 0 < min (T / 2) (1 / (k + 1 : ℝ)) := lt_min (half_pos hT) (by positivity)
        have hmin_lt : min (T / 2) (1 / (k + 1 : ℝ)) < T :=
          (min_le_left _ _).trans_lt (half_lt_self hT)
        exact ⟨by linarith, by linarith⟩
      have hs_lim : Tendsto s_k atTop (𝓝 T) := by
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hmin0 : Tendsto (fun k : ℕ ↦ min (T / 2) (1 / (k + 1 : ℝ))) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
            (.of_forall fun k ↦ le_min (half_pos hT).le (by positivity))
            (.of_forall fun _ ↦ min_le_right _ _)
        simpa [s_k] using tendsto_const_nhds.sub hmin0
      have hpair : Tendsto (fun k ↦ (s_k k, x₀)) atTop (𝓝[Icc 0 T ×ˢ Set.univ] (T, x₀)) := by
        rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
        exact ⟨hs_lim.prodMk tendsto_const_nhds,
          .of_forall fun k ↦ ⟨⟨(hs_mem k).1.le, (hs_mem k).2.le⟩, mem_univ x₀⟩⟩
      exact ge_of_tendsto' ((hw_cont (T, x₀) ⟨⟨hT.le, le_rfl⟩, mem_univ x₀⟩).tendsto.comp hpair)
        fun k ↦ obstacle_le_of_isObstacleHJBQVISupersolOn_Ioo hg_cont hw_cont hw_sup (hs_mem k) x₀
    · have hneg_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioc 0 T) Set.univ
          (fun t x ↦ -w t x) (fun t x ↦ -φ t x) T x₀ :=
        TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp ht
      have hneg_φ : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (T, x₀) := by
        change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (T, x₀); exact hφ.neg
      obtain ⟨r, _, _, hK_cd, t_ε, x_ε, ht_tendsto, hx_tendsto, hev⟩ :=
        exists_terminal_barrier_max hT hw_cont.neg hneg_φ hneg_touch
      let ψ : ℝ → E → ℝ := fun t x ↦ φ t x - (t - T) ^ 2 - ‖x - x₀‖ ^ 2
      have hψ_cd0 : ContDiffAt ℝ 1 (Function.uncurry ψ) (T, x₀) := by
        have heq : (Function.uncurry ψ) =
            fun q : ℝ × E ↦ Function.uncurry φ q - ((q.1 - T) ^ 2 + ‖q.2 - x₀‖ ^ 2) := by
          ext ⟨t, x⟩; simp [ψ, sub_sub]
        rw [heq]; exact hφ.sub ((contDiff_spaceTime_quad T x₀).contDiffAt.of_le le_top)
      have hpde_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 ≤ deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε) + H (x_ε ε) (gradient (ψ (t_ε ε)) (x_ε ε)) := by
        filter_upwards [self_mem_nhdsWithin, hev] with ε hε ⟨ht_mem, hx_mem, htouch⟩
        have hε_pos : 0 < ε := hε
        have hneg_ψ_cd : ContDiffAt ℝ 1
            (Function.uncurry fun t x ↦ -φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2) (t_ε ε, x_ε ε) :=
          hK_cd (t_ε ε, x_ε ε) ⟨⟨ht_mem.1.le, ht_mem.2.le⟩, ball_subset_closedBall hx_mem⟩
        have hψ_cd_ε : ContDiffAt ℝ 1 (Function.uncurry ψ) (t_ε ε, x_ε ε) := by
          have heq : Function.uncurry ψ = fun q : ℝ × E ↦
              -(Function.uncurry (fun t x ↦ -φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2) q) := by
            ext ⟨t, x⟩; simp [ψ]; ring
          rw [heq]; exact hneg_ψ_cd.neg
        have hbar_cd : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ -ε / (T - q.1) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (t_ε ε, x_ε ε) := by
          have hsub : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ T - q.1) (t_ε ε, x_ε ε) :=
            contDiffAt_const.sub contDiff_fst.contDiffAt
          have hinv : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ -ε / (T - q.1)) (t_ε ε, x_ε ε) := by
            have hmul : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ (-ε) * (T - q.1)⁻¹) (t_ε ε, x_ε ε) :=
              contDiffAt_const.mul (hsub.inv (sub_ne_zero.mpr (ne_of_gt ht_mem.2)))
            simpa only [div_eq_mul_inv] using hmul
          exact hinv.add contDiffAt_const
        have htest_cd : ContDiffAt ℝ 1
            (Function.uncurry fun t x ↦ ψ t x - ε / (T - t) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (t_ε ε, x_ε ε) := by
          have heq : (Function.uncurry fun t x ↦ ψ t x - ε / (T - t) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) =
              fun q : ℝ × E ↦ Function.uncurry ψ q + (-ε / (T - q.1) +
                (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) := by
            ext ⟨t, x⟩; simp; ring
          rw [heq]; exact hψ_cd_ε.add hbar_cd
        have htouch_below : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo 0 T) Set.univ w
            (fun t x ↦ ψ t x - ε / (T - t) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (t_ε ε) (x_ε ε) := by
          rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg]
          convert htouch using 3 with t x
          simp only [ψ]; ring
        have hpde := ((isObstacleHJBQVISupersolOn_iff.mp hw_sup) (t_ε ε) (x_ε ε) _
          htest_cd htouch_below).2
        have hψt_diff : DifferentiableAt ℝ (fun t ↦ ψ t (x_ε ε)) (t_ε ε) := by
          have hpair : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x_ε ε)) (t_ε ε) :=
            differentiableAt_id.prodMk (differentiableAt_const _)
          exact (hψ_cd_ε.differentiableAt one_ne_zero).comp (t_ε ε) hpair
        have hbar_diff : DifferentiableAt ℝ (fun t : ℝ ↦ -ε / (T - t) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (t_ε ε) := by
          have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ T - t) (t_ε ε) :=
            (differentiableAt_const T).fun_sub differentiableAt_id
          exact ((differentiableAt_const (-ε)).fun_div h1
            (sub_ne_zero.mpr (ne_of_gt ht_mem.2))).fun_add (differentiableAt_const _)
        have hdt_eq : deriv (fun t ↦ ψ t (x_ε ε) - ε / (T - t) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (t_ε ε) =
            deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε) + (-ε) / (T - t_ε ε) ^ 2 := by
          have heq : (fun t ↦ ψ t (x_ε ε) - ε / (T - t) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) =
              fun t ↦ ψ t (x_ε ε) + (-ε / (T - t) +
                (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) := by
            ext t; ring
          rw [heq, deriv_fun_add hψt_diff hbar_diff]
          congr 1; rw [deriv_add_const, deriv_div_sub_left ht_mem.2]
        have hgrad_eq : gradient (fun x ↦ ψ (t_ε ε) x - ε / (T - t_ε ε) +
            (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) (x_ε ε) =
            gradient (ψ (t_ε ε)) (x_ε ε) := by
          have heq : (fun x ↦ ψ (t_ε ε) x - ε / (T - t_ε ε) +
              (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) =
              fun x ↦ ψ (t_ε ε) x + (-ε / (T - t_ε ε) +
                (w (t_ε ε) (x_ε ε) - (ψ (t_ε ε) (x_ε ε) - ε / (T - t_ε ε)))) := by
            ext x; ring
          rw [heq, gradient, fderiv_add_const]; rfl
        rw [hdt_eq, hgrad_eq] at hpde
        have hneg_lt : (-ε) / (T - t_ε ε) ^ 2 < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (sq_pos_of_pos (sub_pos.mpr ht_mem.2))
        linarith
      have hfderiv_cont : ContinuousAt (fderiv ℝ (Function.uncurry ψ)) (T, x₀) :=
        hψ_cd0.continuousAt_fderiv one_ne_zero
      have hψ_cd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 1 (Function.uncurry ψ) (t_ε ε, x_ε ε) := by
        filter_upwards [hev] with ε ⟨ht_mem, hx_mem, _⟩
        have hneg_ψ_cd := hK_cd (t_ε ε, x_ε ε)
          ⟨⟨ht_mem.1.le, ht_mem.2.le⟩, ball_subset_closedBall hx_mem⟩
        have heq : Function.uncurry ψ = fun q : ℝ × E ↦
            -(Function.uncurry (fun t x ↦ -φ t x + (t - T) ^ 2 + ‖x - x₀‖ ^ 2) q) := by
          ext ⟨t, x⟩; simp [ψ]; ring
        rw [heq]; exact hneg_ψ_cd.neg
      have hpair_lim : Tendsto (fun ε ↦ (t_ε ε, x_ε ε)) (𝓝[>] 0) (𝓝 (T, x₀)) :=
        (ht_tendsto.prodMk hx_tendsto).trans_eq nhds_prod_eq.symm
      have hdt_lim : Tendsto (fun ε ↦ deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε))
          (𝓝[>] 0) (𝓝 (deriv (fun t ↦ ψ t x₀) T)) := by
        have hev_eq : (fun ε ↦ deriv (fun t ↦ ψ t (x_ε ε)) (t_ε ε)) =ᶠ[𝓝[>] 0]
            fun ε ↦ fderiv ℝ (Function.uncurry ψ) (t_ε ε, x_ε ε) (1, (0 : E)) := by
          filter_upwards [hψ_cd_ev] with ε hcd
          exact deriv_time_eq_fderiv_apply (hcd.differentiableAt one_ne_zero)
        rw [deriv_time_eq_fderiv_apply (hψ_cd0.differentiableAt one_ne_zero)]
        refine Tendsto.congr' hev_eq.symm ?_
        exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : E))).continuous.tendsto _).comp
          (hfderiv_cont.tendsto.comp hpair_lim)
      have hgrad_lim : Tendsto (fun ε ↦ gradient (ψ (t_ε ε)) (x_ε ε))
          (𝓝[>] 0) (𝓝 (gradient (ψ T) x₀)) := by
        have hev_eq : (fun ε ↦ gradient (ψ (t_ε ε)) (x_ε ε)) =ᶠ[𝓝[>] 0]
            fun ε ↦ (toDual ℝ E).symm ((fderiv ℝ (Function.uncurry ψ) (t_ε ε, x_ε ε)).comp
              ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) := by
          filter_upwards [hψ_cd_ev] with ε hcd
          exact gradient_space_eq_fderiv_apply (hcd.differentiableAt one_ne_zero)
        rw [gradient_space_eq_fderiv_apply (hψ_cd0.differentiableAt one_ne_zero)]
        refine Tendsto.congr' hev_eq.symm ?_
        have hcomp_cont : Continuous (fun D : ℝ × E →L[ℝ] ℝ ↦
            (toDual ℝ E).symm (D.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))) :=
          (toDual ℝ E).symm.continuous.comp
            (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ |>.flip
              ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))).continuous
        exact (hcomp_cont.tendsto _).comp (hfderiv_cont.tendsto.comp hpair_lim)
      have hH_lim : Tendsto (fun ε ↦ H (x_ε ε) (gradient (ψ (t_ε ε)) (x_ε ε)))
          (𝓝[>] 0) (𝓝 (H x₀ (gradient (ψ T) x₀))) :=
        (hH_cont.continuousAt.tendsto).comp
          ((hx_tendsto.prodMk hgrad_lim).trans_eq nhds_prod_eq.symm)
      have hlim := ge_of_tendsto (hdt_lim.add hH_lim) hpde_ev
      have hdt0 : deriv (fun t ↦ ψ t x₀) T = deriv (fun t ↦ φ t x₀) T := by
        have h1 := deriv_add_quad_at (fun t x ↦ -φ t x) T x₀
          ((hφ.differentiableAt one_ne_zero).neg)
        have h2 : (fun s ↦ -φ s x₀ + (s - T) ^ 2 + ‖x₀ - x₀‖ ^ 2) = fun s ↦ -ψ s x₀ := by
          ext s; simp [ψ]; ring
        rw [h2, deriv.fun_neg, deriv.fun_neg] at h1
        linarith
      have hgrad0 : gradient (ψ T) x₀ = gradient (φ T) x₀ := by
        have h1 := gradient_add_quad_at (fun t x ↦ -φ t x) T x₀
          ((hφ.differentiableAt one_ne_zero).neg)
        have h2 : (fun y ↦ -φ T y + (T - T) ^ 2 + ‖y - x₀‖ ^ 2) = -(ψ T) := by
          ext y; simp [ψ]; ring
        have h3 : (fun x ↦ -φ T x) = -(φ T) := rfl
        rw [h2, h3, TauCeti.gradient_neg, TauCeti.gradient_neg] at h1
        exact neg_injective h1
      rw [hdt0, hgrad0] at hlim
      exact hlim

/-- **Terminal-time viscosity extension** from $(0, T)$ to $(0, T]$ for continuous viscosity
solutions of the first-order obstacle HJB–QVI. -/
theorem isObstacleHJBQVISolOn_Ioc_of_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {w : ℝ → E → ℝ}
    (hT : 0 < T) (hH_cont : Continuous (Function.uncurry H)) (hg_cont : Continuous g)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ))
    (hw_sol : IsObstacleHJBQVISolOn H g (Ioo 0 T) w) :
    IsObstacleHJBQVISolOn H g (Ioc 0 T) w := by
  rw [isObstacleHJBQVISolOn_iff] at hw_sol ⊢
  exact ⟨isObstacleHJBQVISubsolOn_Ioc_of_Ioo hT hH_cont hg_cont hw_cont hw_sol.1,
    isObstacleHJBQVISupersolOn_Ioc_of_Ioo hT hH_cont hg_cont hw_cont hw_sol.2⟩

end TerminalExtension

/-! ### Section 2: Kružkov Reduction to a Two-Mode Forward Hybrid HJB–QVI -/

section HybridQVIReduction

private lemma contDiffAt_neg_tan_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (hcos : Real.cos (φ t₀ x₀) ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -Real.tan (φ t x)) (t₀, x₀) := by
  have htan : ContDiffAt ℝ 1 Real.tan (φ t₀ x₀) :=
    (Real.contDiffAt_tan.mpr hcos).of_le le_top
  change ContDiffAt ℝ 1 (fun q : ℝ × E ↦ -Real.tan (Function.uncurry φ q)) (t₀, x₀)
  exact (htan.comp (t₀, x₀) hφ).neg

private lemma deriv_neg_tan_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (hcos : Real.cos (φ t₀ x₀) ≠ 0) :
    deriv (fun t ↦ -Real.tan (φ t x₀)) t₀ =
      -(Real.cos (φ t₀ x₀) ^ 2)⁻¹ * deriv (fun t ↦ φ t x₀) t₀ := by
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    have hcomp := (hφ.differentiableAt one_ne_zero).comp t₀ hline
    simpa [Function.comp_def] using hcomp
  have htan : HasDerivAt Real.tan (Real.cos (φ t₀ x₀) ^ 2)⁻¹ (φ t₀ x₀) := by
    rw [← one_div]; exact Real.hasDerivAt_tan hcos
  have hcomp : HasDerivAt (fun t ↦ -Real.tan (φ t x₀))
      (-((Real.cos (φ t₀ x₀) ^ 2)⁻¹ * deriv (fun t ↦ φ t x₀) t₀)) t₀ := by
    have h1 := (hasDerivAt_neg (Real.tan (φ t₀ x₀))).comp t₀ (htan.comp t₀ hφt.hasDerivAt)
    simpa [Function.comp_def] using h1
  rw [hcomp.deriv]; ring

private lemma gradient_neg_tan_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (hcos : Real.cos (φ t₀ x₀) ≠ 0) :
    gradient (fun x ↦ -Real.tan (φ t₀ x)) x₀ =
      (Real.cos (φ t₀ x₀) ^ 2)⁻¹ • (-gradient (φ t₀) x₀) := by
  have hφx : DifferentiableAt ℝ (φ t₀) x₀ :=
    (hφ.differentiableAt one_ne_zero).comp x₀
      ((differentiableAt_const t₀).prodMk differentiableAt_id)
  have htan : HasDerivAt Real.tan (Real.cos (φ t₀ x₀) ^ 2)⁻¹ (φ t₀ x₀) := by
    rw [← one_div]; exact Real.hasDerivAt_tan hcos
  have hcomp : HasFDerivAt (fun x ↦ -Real.tan (φ t₀ x))
      (-((Real.cos (φ t₀ x₀) ^ 2)⁻¹ • fderiv ℝ (φ t₀) x₀)) x₀ :=
    (htan.comp_hasFDerivAt x₀ hφx.hasFDerivAt).neg
  simp only [gradient, hcomp.fderiv, map_neg, map_smul, smul_neg]

private lemma deriv_nonpos_of_touchesFromAbove_const_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t₀ : ℝ} {x₀ : E} {u : E → ℝ} {φ : ℝ → E → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Ioc 0 T) Set.univ (fun _ x ↦ u x) φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ ≤ 0 := by
  rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨ht₀, _, hceq, hle⟩
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hφt : HasDerivAt (fun t ↦ φ t x₀) (deriv (fun t ↦ φ t x₀) t₀) t₀ := by
    have hcomp := (hφ.differentiableAt one_ne_zero).comp t₀ hline
    have hdiff : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
      simpa [Function.comp_def] using hcomp
    exact hdiff.hasDerivAt
  have hlim : Tendsto (slope (fun t ↦ φ t x₀) t₀) (𝓝[<] t₀)
      (𝓝 (deriv (fun t ↦ φ t x₀) t₀)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφt.hasDerivWithinAt).mono_left
      (nhdsWithin_mono t₀ (fun t (ht : t ∈ Iio t₀) ↦ ⟨mem_univ t, ne_of_lt ht⟩))
  have htend_pair : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝[<] t₀)
      (𝓝[Ioc 0 T ×ˢ Set.univ] (t₀, x₀)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk tendsto_const_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀.1] with t ht_mem
    exact ⟨⟨ht_mem.1, ht_mem.2.le.trans ht₀.2⟩, mem_univ x₀⟩
  have hev : ∀ᶠ t in 𝓝[<] t₀, slope (fun t ↦ φ t x₀) t₀ t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, htend_pair hle] with t ht_lt ht_le
    change u x₀ ≤ φ t x₀ at ht_le
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (sub_neg.mpr ht_lt).le
  exact le_of_tendsto hlim hev

private lemma deriv_nonneg_of_touchesFromBelow_const_time {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t₀ : ℝ} {x₀ : E} {u : E → ℝ} {φ : ℝ → E → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromBelowOn (Ioc 0 T) Set.univ (fun _ x ↦ u x) φ t₀ x₀) :
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ := by
  have hneg : TauCeti.PDE.TouchesEvoFromAboveOn (Ioc 0 T) Set.univ
      (fun _ x ↦ -u x) (fun t x ↦ -φ t x) t₀ x₀ :=
    TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp ht
  have hneg_cd : ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ -φ t x) (t₀, x₀) := by
    change ContDiffAt ℝ 1 (fun q ↦ -Function.uncurry φ q) (t₀, x₀); exact hφ.neg
  have hle := deriv_nonpos_of_touchesFromAbove_const_time hneg_cd hneg
  rw [deriv.fun_neg] at hle
  linarith

/-- **Kružkov hybrid QVI reduction**: applying $v(t, x) = -\arctan(w(t, x))$ transforms any
viscosity solution of the obstacle HJB–QVI on $(0, T] \times E$ with a positively $1$-homogeneous
Hamiltonian into a bounded viscosity solution of a two-mode forward evolutionary hybrid HJB–QVI
on $Q = \{0, 1\}$. -/
theorem isFwdHybridQVISolOn_neg_arctan_of_isObstacleHJBQVISolOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {w : ℝ → E → ℝ}
    (hH_pos : ∀ x p, ∀ c > 0, H x (c • p) = c * H x p)
    (hw : IsObstacleHJBQVISolOn H g (Ioc 0 T) w) :
    PaperLib.PDE.IsFwdHybridQVISolOn
      (fun x (q : Fin 2) p ↦ if q = 0 then -H x (-p) else 0)
      (fun q : Fin 2 ↦ if q = 0 then {1} else ∅)
      (fun _ _ _ ↦ (0 : ℝ)) 0 (Ioc 0 T) (fun _ ↦ Set.univ)
      (fun t x (q : Fin 2) ↦ if q = 0 then -Real.arctan (w t x) else -Real.arctan (g x)) := by
  rw [isObstacleHJBQVISolOn_iff, isObstacleHJBQVISubsolOn_iff,
    isObstacleHJBQVISupersolOn_iff] at hw
  rw [PaperLib.PDE.isFwdHybridQVISolOn_iff, PaperLib.PDE.isFwdHybridQVISubsolOn_iff,
    PaperLib.PDE.isFwdHybridQVISupersolOn_iff]
  constructor
  · intro q t₀ x₀ φ hφ ht
    fin_cases q
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.isValue, mem_singleton_iff,
        forall_eq, add_zero, zero_mul] at ht ⊢
      rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨ht₀, _, hφeq, hle⟩
      have hmem0 : φ t₀ x₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [← hφeq]
        exact ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
          neg_lt.mp (by simpa using Real.neg_pi_div_two_lt_arctan (w t₀ x₀))⟩
      have hcos_pos : 0 < Real.cos (φ t₀ x₀) := Real.cos_pos_of_mem_Ioo hmem0
      have hcos_ne : Real.cos (φ t₀ x₀) ≠ 0 := ne_of_gt hcos_pos
      let ψ : ℝ → E → ℝ := fun t x ↦ -Real.tan (φ t x)
      have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) :=
        contDiffAt_neg_tan_comp hφ hcos_ne
      have hψ_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioc 0 T) Set.univ w ψ t₀ x₀ := by
        rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
        refine ⟨ht₀, mem_univ x₀, ?_, ?_⟩
        · dsimp only [ψ]; rw [← hφeq, Real.tan_neg, neg_neg, Real.tan_arctan]
        · have hφ_cont : ContinuousAt (Function.uncurry φ) (t₀, x₀) :=
            (hφ.differentiableAt one_ne_zero).continuousAt
          have hIoo_ev : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀),
              φ q.1 q.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            hφ_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem0)
          filter_upwards [hle, hIoo_ev.filter_mono nhdsWithin_le_nhds] with q hq_le hq_mem
          have harc_mem : -Real.arctan (w q.1 q.2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
              neg_lt.mp (by simpa using Real.neg_pi_div_two_lt_arctan (w q.1 q.2))⟩
          have htan_le := Real.strictMonoOn_tan.monotoneOn harc_mem hq_mem hq_le
          rw [Real.tan_neg, Real.tan_arctan] at htan_le
          dsimp only [ψ]; linarith
      obtain ⟨hg_le, hpde⟩ := hw.2 t₀ x₀ ψ hψ_cd hψ_touch
      refine ⟨neg_le_neg (Real.arctan_mono hg_le), ?_⟩
      rw [deriv_neg_tan_comp hφ hcos_ne, gradient_neg_tan_comp hφ hcos_ne,
        hH_pos x₀ (-gradient (φ t₀) x₀) (Real.cos (φ t₀ x₀) ^ 2)⁻¹
          (inv_pos.mpr (sq_pos_of_pos hcos_pos))] at hpde
      set c : ℝ := (Real.cos (φ t₀ x₀) ^ 2)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos hcos_pos)
      have hmul : 0 ≤ c * (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (-gradient (φ t₀) x₀)) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul hc_pos]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.isValue, mem_empty_iff_false,
        IsEmpty.forall_iff, implies_true, zero_mul, add_zero, true_and] at ht ⊢
      exact deriv_nonpos_of_touchesFromAbove_const_time
        (T := T) (u := fun x ↦ -Real.arctan (g x)) hφ ht
  · intro q t₀ x₀ φ hφ ht
    fin_cases q
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.isValue, mem_singleton_iff,
        exists_eq_left, add_zero, zero_mul] at ht ⊢
      rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht with ⟨ht₀, _, hφeq, hge⟩
      have hmem0 : φ t₀ x₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [← hφeq]
        exact ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
          neg_lt.mp (by simpa using Real.neg_pi_div_two_lt_arctan (w t₀ x₀))⟩
      have hcos_pos : 0 < Real.cos (φ t₀ x₀) := Real.cos_pos_of_mem_Ioo hmem0
      have hcos_ne : Real.cos (φ t₀ x₀) ≠ 0 := ne_of_gt hcos_pos
      let ψ : ℝ → E → ℝ := fun t x ↦ -Real.tan (φ t x)
      have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) :=
        contDiffAt_neg_tan_comp hφ hcos_ne
      have hψ_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioc 0 T) Set.univ w ψ t₀ x₀ := by
        rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
        refine ⟨ht₀, mem_univ x₀, ?_, ?_⟩
        · dsimp only [ψ]; rw [← hφeq, Real.tan_neg, neg_neg, Real.tan_arctan]
        · have hφ_cont : ContinuousAt (Function.uncurry φ) (t₀, x₀) :=
            (hφ.differentiableAt one_ne_zero).continuousAt
          have hIoo_ev : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀),
              φ q.1 q.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            hφ_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem0)
          filter_upwards [hge, hIoo_ev.filter_mono nhdsWithin_le_nhds] with q hq_ge hq_mem
          have harc_mem : -Real.arctan (w q.1 q.2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _),
              neg_lt.mp (by simpa using Real.neg_pi_div_two_lt_arctan (w q.1 q.2))⟩
          have htan_le := Real.strictMonoOn_tan.monotoneOn hq_mem harc_mem hq_ge
          rw [Real.tan_neg, Real.tan_arctan] at htan_le
          dsimp only [ψ]; linarith
      rcases hw.1 t₀ x₀ ψ hψ_cd hψ_touch with hw_le | hpde
      · exact Or.inl (neg_le_neg (Real.arctan_mono hw_le))
      · refine Or.inr ?_
        rw [deriv_neg_tan_comp hφ hcos_ne, gradient_neg_tan_comp hφ hcos_ne,
          hH_pos x₀ (-gradient (φ t₀) x₀) (Real.cos (φ t₀ x₀) ^ 2)⁻¹
            (inv_pos.mpr (sq_pos_of_pos hcos_pos))] at hpde
        set c : ℝ := (Real.cos (φ t₀ x₀) ^ 2)⁻¹
        have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos hcos_pos)
        have hmul : 0 ≤ c * (deriv (fun t ↦ φ t x₀) t₀ - H x₀ (-gradient (φ t₀) x₀)) := by
          linarith
        linarith [nonneg_of_mul_nonneg_right hmul hc_pos]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.isValue, mem_empty_iff_false,
        false_and, exists_false, zero_mul, add_zero, false_or] at ht ⊢
      exact deriv_nonneg_of_touchesFromBelow_const_time
        (T := T) (u := fun x ↦ -Real.arctan (g x)) hφ ht

end HybridQVIReduction

/-! ### Section 3: Global Uniqueness and Reachability Value Identification -/

section Uniqueness

private lemma continuous_hamiltonian_of_lip {E : Type*} [NormedAddCommGroup E]
    {H : E → E → ℝ} {L_f M_f : ℝ}
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L_f * ‖x - y‖ * ‖p‖)
    (hH_p : ∀ x p₁ p₂, |H x p₁ - H x p₂| ≤ M_f * ‖p₁ - p₂‖) :
    Continuous (Function.uncurry H) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, p₀⟩ ε hε
  set C : ℝ := max 0 L_f * (‖p₀‖ + 1) + max 0 M_f + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), ?_⟩
  rintro ⟨x, p⟩ hdist
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
  have hx_lt : ‖x - x₀‖ < min 1 (ε / C) := (le_max_left _ _).trans_lt hdist
  have hp_lt : ‖p - p₀‖ < min 1 (ε / C) := (le_max_right _ _).trans_lt hdist
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have := norm_sub_norm_le p p₀
    linarith [hx_lt.trans_le (min_le_left _ _), hp_lt.trans_le (min_le_left _ _)]
  have h1 : |H x p - H x₀ p| ≤ max 0 L_f * (‖p₀‖ + 1) * ‖x - x₀‖ := by
    refine (hH_x x x₀ p).trans ?_
    have hL : L_f ≤ max 0 L_f := le_max_right 0 L_f
    calc L_f * ‖x - x₀‖ * ‖p‖
      _ ≤ max 0 L_f * ‖x - x₀‖ * (‖p₀‖ + 1) := by gcongr
      _ = max 0 L_f * (‖p₀‖ + 1) * ‖x - x₀‖ := by ring
  have h2 : |H x₀ p - H x₀ p₀| ≤ max 0 M_f * ‖p - p₀‖ :=
    (hH_p x₀ p p₀).trans (mul_le_mul_of_nonneg_right (le_max_right 0 M_f) (norm_nonneg _))
  rw [Real.dist_eq]; dsimp only [Function.uncurry_def]
  calc |H x p - H x₀ p₀|
    _ ≤ |H x p - H x₀ p| + |H x₀ p - H x₀ p₀| := abs_sub_le _ _ _
    _ ≤ max 0 L_f * (‖p₀‖ + 1) * ‖x - x₀‖ + max 0 M_f * ‖p - p₀‖ := add_le_add h1 h2
    _ ≤ max 0 L_f * (‖p₀‖ + 1) * (ε / C) + max 0 M_f * (ε / C) := by
        gcongr
        · exact hx_lt.le.trans (min_le_right _ _)
        · exact hp_lt.le.trans (min_le_right _ _)
    _ < C * (ε / C) := by
        have hlt : max 0 L_f * (‖p₀‖ + 1) + max 0 M_f < C := by dsimp only [C]; linarith
        simpa [add_mul] using mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)

/-- **Global uniqueness on `[0, T] × E` for the obstacle HJB–QVI**: any two continuous viscosity
solutions $w_1, w_2$ on $(0, T) \times E$ with the same initial trace $w_1(0, \cdot) = w_2(0,
\cdot)$
coincide everywhere on $[0, T] \times E$ without growth conditions at infinity. -/
theorem obstacleHJBQVI_uniqueness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : E → E → ℝ} {g : E → ℝ} {T L_f M_f : ℝ} {w₁ w₂ : ℝ → E → ℝ}
    (hT : 0 < T) (hH_pos : ∀ x p, ∀ c > 0, H x (c • p) = c * H x p)
    (hH_x : ∀ x y p, |H x p - H y p| ≤ L_f * ‖x - y‖ * ‖p‖)
    (hH_p : ∀ x p₁ p₂, |H x p₁ - H x p₂| ≤ M_f * ‖p₁ - p₂‖)
    (hg_cont : Continuous g)
    (hw₁_cont : ContinuousOn (Function.uncurry w₁) (Icc 0 T ×ˢ Set.univ))
    (hw₂_cont : ContinuousOn (Function.uncurry w₂) (Icc 0 T ×ˢ Set.univ))
    (hw₁_sol : IsObstacleHJBQVISolOn H g (Ioo 0 T) w₁)
    (hw₂_sol : IsObstacleHJBQVISolOn H g (Ioo 0 T) w₂)
    (hinit : ∀ x, w₁ 0 x = w₂ 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, w₁ t x = w₂ t x := by
  have hH_cont := continuous_hamiltonian_of_lip hH_x hH_p
  have hw₁_ioc := isObstacleHJBQVISolOn_Ioc_of_Ioo hT hH_cont hg_cont hw₁_cont hw₁_sol
  have hw₂_ioc := isObstacleHJBQVISolOn_Ioc_of_Ioo hT hH_cont hg_cont hw₂_cont hw₂_sol
  let u₁ : ℝ → E → Fin 2 → ℝ :=
    fun t x q ↦ if q = 0 then -Real.arctan (w₁ t x) else -Real.arctan (g x)
  let u₂ : ℝ → E → Fin 2 → ℝ :=
    fun t x q ↦ if q = 0 then -Real.arctan (w₂ t x) else -Real.arctan (g x)
  let H_hyb : E → Fin 2 → E → ℝ := fun x q p ↦ if q = 0 then -H x (-p) else 0
  let P : Fin 2 → Set (Fin 2) := fun q ↦ if q = 0 then {1} else ∅
  let rk : Fin 2 → ℕ := fun q ↦ if q = 0 then 1 else 0
  have hu_eq := PaperLib.PDE.fwdHybridQVI_uniqueness_of_rank (H := H_hyb) (P := P)
    (C := fun _ _ _ ↦ (0 : ℝ)) (lam := 0) (T := T) (Ω := fun _ ↦ Set.univ)
    (u := u₁) (v := u₂) (L_f := L_f) (ω_H := fun _ ↦ 0)
    (ω_p := fun r ↦ max 0 M_f * r) (M := Real.pi / 2)
    hT le_rfl (fun _ ↦ isOpen_univ)
    (fun x y q p ↦ by
      dsimp only [H_hyb]
      split_ifs with hq
      · rw [neg_sub_neg, ← norm_neg p, norm_sub_rev, add_zero]
        exact hH_x y x (-p)
      · simpa only [sub_self, abs_zero, add_zero] using
          (abs_nonneg (H x p - H y p)).trans (hH_x x y p))
    tendsto_const_nhds
    (fun x q p₁ p₂ ↦ by
      dsimp only [H_hyb]
      split_ifs with hq
      · have h1 := (hH_p x (-p₂) (-p₁)).trans
          (mul_le_mul_of_nonneg_right (le_max_right 0 M_f) (norm_nonneg (-p₂ - -p₁)))
        rw [neg_sub_neg] at h1 ⊢
        exact h1
      · rw [sub_self, abs_zero]; positivity)
    (by
      have h0 : Tendsto (fun r : ℝ ↦ max 0 M_f * r) (𝓝 0) (𝓝 (max 0 M_f * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      simpa only [mul_zero] using h0.mono_left nhdsWithin_le_nhds)
    (fun _ _ ↦ continuous_const) rk
    (fun q q' hq' ↦ by
      fin_cases q <;> fin_cases q' <;> simp [P, rk] at hq' ⊢)
    (isFwdHybridQVISolOn_neg_arctan_of_isObstacleHJBQVISolOn hH_pos hw₁_ioc)
    (isFwdHybridQVISolOn_neg_arctan_of_isObstacleHJBQVISolOn hH_pos hw₂_ioc)
    (fun q ↦ by
      fin_cases q
      · exact continuous_neg.comp_continuousOn (Real.continuous_arctan.comp_continuousOn hw₁_cont)
      · exact (continuous_neg.comp
          (Real.continuous_arctan.comp (hg_cont.comp continuous_snd))).continuousOn)
    (fun q ↦ by
      fin_cases q
      · exact continuous_neg.comp_continuousOn (Real.continuous_arctan.comp_continuousOn hw₂_cont)
      · exact (continuous_neg.comp
          (Real.continuous_arctan.comp (hg_cont.comp continuous_snd))).continuousOn)
    (fun q t _ x ↦ by
      have harc : ∀ y : ℝ, |-Real.arctan y| ≤ Real.pi / 2 := fun y ↦ by
        rw [abs_neg, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩
      fin_cases q <;> exact ⟨harc _, harc _⟩)
    (fun _ _ _ x hx ↦ (hx (mem_univ x)).elim)
    (fun q x ↦ by fin_cases q <;> simp [u₁, u₂, hinit x])
  intro t ht x
  have h0 := hu_eq 0 t ht x
  simp only [u₁, u₂, ↓reduceIte, neg_inj] at h0
  exact Real.arctan_injective h0

/-- **Global uniqueness for the reachability value function on `[0, ∞) × E`**: under standard
Carathéodory and Lipschitz hypotheses on `(f, A, g, ν)`, any continuous viscosity solution $w$ of
the obstacle HJB–QVI on $(0, \infty) \times E$ satisfying $w(0, x) = \max\{\nu(x), g(x)\}$
coincides with `reachValue f A g ν x t` for all $t \ge 0$ and $x \in E$. -/
theorem eq_reachValue_of_isObstacleHJBQVISolOn {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace U]
    {f : E → U → E} {A : Set U} {g ν : E → ℝ} {M_f L_f L_g L_ν : ℝ}
    (hA : A.Nonempty) (hMf : 0 ≤ M_f) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hLν : 0 ≤ L_ν)
    (hf_meas : ∀ (u : ℝ → U) (x : E), Measurable u → (∀ t, u t ∈ A) →
      AEStronglyMeasurable (fun t ↦ f x (u t)) volume)
    (hf_bdd : ∀ x, ∀ u ∈ A, ‖f x u‖ ≤ M_f)
    (hf_lip : ∀ x y, ∀ u ∈ A, ‖f x u - f y u‖ ≤ L_f * ‖x - y‖)
    (hg_lip : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖)
    (hν_lip : ∀ x y, |ν x - ν y| ≤ L_ν * ‖x - y‖)
    {w : ℝ → E → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ Set.univ))
    (hw_sol : IsObstacleHJBQVISolOn (reachHamiltonian f A) g (Ioi 0) w)
    (hinit : ∀ x, w 0 x = max (ν x) (g x)) :
    ∀ t ≥ 0, ∀ x, w t x = reachValue f A g ν x t := by
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_g) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLg]; exact hg_lip x y).continuous
  have hw_star_cont := continuousOn_reachValue hA hMf hLf hLg hLν
    hf_meas hf_bdd hf_lip hg_lip hν_lip
  have hw_star_sol := isObstacleHJBQVISolOn_reachValue hA hMf hLf hLg hLν
    hf_meas hf_bdd hf_lip hg_lip hν_lip
  have hw_star_init : ∀ x, reachValue f A g ν x 0 = max (ν x) (g x) := fun x ↦
    reachValue_zero hA hLf hf_meas hf_bdd hf_lip x
  intro t ht x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hinit x, hw_star_init x]
  · exact obstacleHJBQVI_uniqueness (T := t) ht_pos
      (reachHamiltonian_pos_homog f A)
      (abs_reachHamiltonian_sub_x_le hA hf_bdd hf_lip)
      (abs_reachHamiltonian_sub_p_le hA hf_bdd)
      hg_cont
      (hw_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
      (hw_star_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
      (hw_sol.mono_I isOpen_Ioo Ioo_subset_Ioi_self)
      (hw_star_sol.mono_I isOpen_Ioo Ioo_subset_Ioi_self)
      (fun y ↦ by rw [hinit y, hw_star_init y])
      t ⟨ht_pos.le, le_rfl⟩ x

end Uniqueness

/-! ### Section 4: Non-Vacuity and Initial-Datum Sharpness Witnesses in Dimension One -/

section Witnesses

private lemma norm_toLp_fin1 (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

private lemma coord_sub_abs_le_norm_fin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    |x 0 - y 0| ≤ ‖x - y‖ := by
  have hsq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma isObstacleHJBQVISolOn_const_time_fin1 (c : ℝ) (hc : 0 ≤ c) :
    IsObstacleHJBQVISolOn
      (reachHamiltonian (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ 0) ({0} : Set ℝ))
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (Ioi 0)
      (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦ x 0 + c) := by
  have hham : ∀ x p : EuclideanSpace ℝ (Fin 1),
      reachHamiltonian (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ 0) ({0} : Set ℝ) x p = 0 := by
    intro x p
    rw [reachHamiltonian_apply,
      show (fun _ : ℝ ↦ ⟪p, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ) '' ({0} : Set ℝ) = {(0 : ℝ)} from by
        ext r; simp, csInf_singleton, neg_zero]
  rw [isObstacleHJBQVISolOn_iff, isObstacleHJBQVISubsolOn_iff, isObstacleHJBQVISupersolOn_iff]
  constructor
  · intro t₀ x₀ φ _ ht
    rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht with ⟨ht₀, _, hφeq, hle⟩
    rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩)] at hle
    have hmin : IsLocalMin (fun t ↦ φ t x₀) t₀ := by
      have ht_nhds : ∀ᶠ t in 𝓝 t₀, φ t₀ x₀ ≤ φ t x₀ := by
        have hcomp : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝 t₀) (𝓝 (t₀, x₀)) :=
          (tendsto_id.prodMk tendsto_const_nhds).trans_eq nhds_prod_eq.symm
        filter_upwards [hcomp hle] with t ht_le
        change x₀ 0 + c ≤ φ t x₀ at ht_le
        linarith
      exact ht_nhds
    exact Or.inr (by rw [hmin.deriv_eq_zero, hham, add_zero])
  · intro t₀ x₀ φ _ ht
    rcases TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht with ⟨ht₀, _, hφeq, hge⟩
    rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩)] at hge
    have hmax : IsLocalMax (fun t ↦ φ t x₀) t₀ := by
      have ht_nhds : ∀ᶠ t in 𝓝 t₀, φ t x₀ ≤ φ t₀ x₀ := by
        have hcomp : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝 t₀) (𝓝 (t₀, x₀)) :=
          (tendsto_id.prodMk tendsto_const_nhds).trans_eq nhds_prod_eq.symm
        filter_upwards [hcomp hge] with t ht_ge
        change φ t x₀ ≤ x₀ 0 + c at ht_ge
        linarith
      exact ht_nhds
    exact ⟨by simp [hc], by rw [hmax.deriv_eq_zero, hham, add_zero]⟩

private lemma reachValue_leftward_fin1 {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 1)) :
    reachValue (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)])
      ({0} : Set ℝ) (fun y ↦ y 0) (fun y ↦ y 0 - 1) x t = x 0 := by
  let e_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e_neg
  let A : Set ℝ := {0}
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 - 1
  have hg_cont : Continuous g := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hlower : x 0 ≤ reachValue f A g ν x t :=
    le_reachValue_self (M_f := 1) ht ⟨0, mem_singleton 0⟩ le_rfl
      (fun _ _ _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ _ ↦ by rw [norm_toLp_fin1]; norm_num) (fun _ _ _ _ ↦ by simp [f]) hg_cont x
  let r : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ x + (s + t) • e_neg
  have hr : (r, fun _ : ℝ ↦ (0 : ℝ)) ∈ reachTrajectorySet f A x t := by
    rw [mem_reachTrajectorySet_iff]
    refine ⟨measurable_const, fun _ ↦ mem_singleton 0,
      (continuous_const.add
        ((continuous_id.add continuous_const).smul continuous_const)).continuousOn,
      fun s _ ↦ ?_⟩
    simp only [f, intervalIntegral.integral_const, r]
    congr 1; ext i; fin_cases i; simp [e_neg]
  have hpay_le : reachPayoff g ν r t ≤ x 0 := by
    rw [reachPayoff_apply]
    refine max_le ?_ (csSup_le ⟨g (r (-t)), mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩ ?_)
    · simp only [ν, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_neg, Matrix.cons_val_zero]
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Function.comp_apply, g, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_neg,
        Matrix.cons_val_zero]
      linarith [hs.1]
  have hbdd : BddBelow ((fun p : (ℝ → EuclideanSpace ℝ (Fin 1)) × (ℝ → ℝ) ↦
      reachPayoff g ν p.1 t) '' reachTrajectorySet f A x t) := by
    refine ⟨x 0, ?_⟩
    rintro _ ⟨⟨r', u'⟩, hr', rfl⟩
    rw [mem_reachTrajectorySet_iff] at hr'
    dsimp only
    rw [reachPayoff_apply]
    have hr0 : r' (-t) = x := by
      have h := hr'.2.2.2 (-t) ⟨le_rfl, by linarith⟩
      simpa using h
    have hbdd_g : BddAbove ((g ∘ r') '' Icc (-t) 0) :=
      (isCompact_Icc.image_of_continuousOn
        (hg_cont.comp_continuousOn hr'.2.2.1)).bddAbove
    exact (le_csSup hbdd_g ⟨-t, ⟨le_rfl, by linarith⟩, by simp [g, hr0]⟩).trans (le_max_right _ _)
  refine le_antisymm ?_ hlower
  rw [reachValue_apply]
  exact (csInf_le hbdd ⟨(r, fun _ ↦ 0), hr, rfl⟩).trans hpay_le

/-- **Non-vacuity uniqueness witness in one dimension**: on `EuclideanSpace ℝ (Fin 1)` with
unit leftward drift $f(x, u) = -e_0$, $A = \{0\}$, $g(x) = x_0$, and $\nu(x) = x_0 - 1$, any
continuous viscosity solution $w$ of the obstacle HJB–QVI on $(0, \infty) \times \mathbb{R}^1$
with $w(0, x) = \max\{\nu(x), g(x)\}$ coincides with both `reachValue` and the affine profile
$w(t, x) = x_0$ for all $t \ge 0$. -/
private theorem witness_eq_reachValue_fin1 {w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ Set.univ))
    (hw_sol : IsObstacleHJBQVISolOn
      (reachHamiltonian
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)]) ({0} : Set ℝ))
      (fun y ↦ y 0) (Ioi 0) w)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin 1), w 0 x = max (x 0 - 1) (x 0))
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 1)) :
    w t x = x 0 ∧
      w t x = reachValue
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ WithLp.toLp 2 ![(-1 : ℝ)])
        ({0} : Set ℝ) (fun y ↦ y 0) (fun y ↦ y 0 - 1) x t := by
  have heq_rv := eq_reachValue_of_isObstacleHJBQVISolOn (M_f := 1) (L_f := 0) (L_g := 1) (L_ν := 1)
    ⟨0, mem_singleton 0⟩ zero_le_one le_rfl zero_le_one zero_le_one
    (fun _ _ _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ by rw [norm_toLp_fin1]; norm_num) (fun _ _ _ _ ↦ by simp)
    (fun x y ↦ by simpa using coord_sub_abs_le_norm_fin1 x y)
    (fun x y ↦ by
      have h := coord_sub_abs_le_norm_fin1 x y
      rw [show (x 0 - 1) - (y 0 - 1) = x 0 - y 0 by ring, one_mul]; exact h)
    hw_cont hw_sol hinit t ht x
  exact ⟨heq_rv.trans (reachValue_leftward_fin1 ht x), heq_rv⟩

/-- **Sharpness witness for the initial condition**: without prescribing the initial datum at
$t = 0$, the obstacle HJB–QVI on $(0, \infty) \times \mathbb{R}^1$ with $f \equiv 0$, $A = \{0\}$,
and $g(x) = x_0$ admits two distinct continuous viscosity solutions $w_1(t, x) = x_0$ and
$w_2(t, x) = x_0 + 1$. -/
private theorem witness_obstacleHJBQVI_distinct_init_fin1 :
    let H := reachHamiltonian (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ 0) ({0} : Set ℝ)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
    let w₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 + 1
    Continuous (Function.uncurry w₁) ∧ Continuous (Function.uncurry w₂) ∧
      IsObstacleHJBQVISolOn H g (Ioi 0) w₁ ∧ IsObstacleHJBQVISolOn H g (Ioi 0) w₂ ∧
      w₁ 1 0 ≠ w₂ 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).add continuous_const
  · simpa using isObstacleHJBQVISolOn_const_time_fin1 0 le_rfl
  · exact isObstacleHJBQVISolOn_const_time_fin1 1 zero_le_one

end Witnesses

end PaperLib.OptimalControl
