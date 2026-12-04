module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Acute-Angle Brouwer Degree One and Zero-Existence Criterion

Let $E$ be a finite-dimensional real inner product space and let $\Omega \subseteq E$ be an open
bounded subset containing $0$. If $f : E \to E$ is continuous on $\overline{\Omega}$ and satisfies
the strict outward acute-angle boundary condition
$$
  0 < \langle x, f(x) \rangle_{\mathbb{R}} \qquad \text{for all } x \in \partial\Omega,
$$
then the affine homotopy $H(t, x) = (1 - t) x + t f(x)$ has strictly positive inner product with
$x$ on $[0, 1] \times \partial\Omega$, hence avoids $0$ on $\partial\Omega$. By Poincaré--Bohl
segment homotopy invariance and normalization of the Brouwer degree (`TauCeti.brouwerDegree`),
$\mathrm{deg}(f, \Omega, 0) = \mathrm{deg}(\mathrm{id}, \Omega, 0) = 1$, and Kronecker existence
yields at least one zero $x \in \Omega$ with $f(x) = 0$ without requiring convexity of $\Omega$.

We also provide a domain-authentic positive witness on the non-Euclidean open $\ell^1$ diamond
$\{x \in \mathbb{R}^2 : |x_0| + |x_1| < 1\}$ together with sharpness counterexamples on
$\mathbb{R}^2$ demonstrating that neither the strictness of $0 < \langle x, f(x) \rangle$ on
$\partial\Omega$ nor the hypothesis $0 \in \Omega$ can be omitted.

## Main declarations

- `InnerProductSpace.brouwerDegree_eq_one_of_inner_pos_on_frontier`: if $\Omega \subseteq E$ is
  open and bounded with $0 \in \Omega$, $f$ is continuous on $\overline{\Omega}$, and
  $0 < \langle x, f(x) \rangle_{\mathbb{R}}$ on $\partial\Omega$, then
  `TauCeti.brouwerDegree f Ω 0 = 1`.
- `InnerProductSpace.exists_zero_of_inner_pos_on_frontier_continuousOn`: under the same
  hypotheses, there exists $x \in \Omega$ such that $f(x) = 0$.
- `InnerProductSpace.exists_zero_of_inner_pos_on_frontier`: convenience specialization for
  globally continuous $f : E \to E$.
- `InnerProductSpace.brouwerDegree_and_exists_zero_open_diamond_fin_two`: positive witness on the
  open $\ell^1$ diamond $\{x \in \mathbb{R}^2 : |x_0| + |x_1| < 1\}$.
- `InnerProductSpace.not_exists_zero_ball_of_inner_nonneg_fin_two`,
  `InnerProductSpace.not_exists_zero_shifted_ball_id_fin_two`: sharpness counterexamples showing
  that weak boundary nonnegativity $0 \le \langle x, f(x) \rangle_{\mathbb{R}}$ and omitting
  $0 \in \Omega$ both fail to guarantee a zero in $\Omega$.
-/

public section

open Metric Set

namespace InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Acute-Angle Brouwer Degree Formula**: if $\Omega \subseteq E$ is open and bounded with
$0 \in \Omega$, $f : E \to E$ is continuous on $\overline{\Omega}$, and
$0 < \langle x, f(x) \rangle_{\mathbb{R}}$ for every $x \in \partial\Omega$, then
$\mathrm{deg}(f, \Omega, 0) = 1$. -/
theorem brouwerDegree_eq_one_of_inner_pos_on_frontier {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hf : ContinuousOn f (closure Ω)) (hpos : ∀ x ∈ frontier Ω, 0 < ⟪x, f x⟫_ℝ) :
    TauCeti.brouwerDegree f Ω 0 = 1 := by
  have hseg : TauCeti.brouwerDegree (id : E → E) Ω 0 = TauCeti.brouwerDegree f Ω 0 := by
    refine TauCeti.brouwerDegree_eq_of_segment_ne hΩ hbdd continuousOn_id hf
      fun t ht x hx heq ↦ ?_
    have hx_not_mem : x ∉ Ω := by
      have hfr := hx.2
      rwa [hΩ.interior_eq] at hfr
    have hx_ne : x ≠ 0 := fun h ↦ hx_not_mem (h ▸ h0)
    have hxx : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx_ne
    have hxf : 0 < ⟪x, f x⟫_ℝ := hpos x hx
    have hinner_pos : 0 < ⟪x, (1 - t) • id x + t • f x⟫_ℝ := by
      rw [id_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · linarith [mul_nonneg (sub_nonneg.mpr ht.2) hxx.le, mul_pos ht0 hxf]
    rw [heq, inner_zero_right] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  rw [← hseg]
  exact TauCeti.brouwerDegree_id_of_mem hΩ h0

/-- **Acute-Angle Zero Theorem (`ContinuousOn` form)**: if $\Omega \subseteq E$ is open and
bounded with $0 \in \Omega$, $f : E \to E$ is continuous on $\overline{\Omega}$, and
$0 < \langle x, f(x) \rangle_{\mathbb{R}}$ for every $x \in \partial\Omega$, then there exists
$x \in \Omega$ such that $f(x) = 0$. -/
theorem exists_zero_of_inner_pos_on_frontier_continuousOn {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hf : ContinuousOn f (closure Ω)) (hpos : ∀ x ∈ frontier Ω, 0 < ⟪x, f x⟫_ℝ) :
    ∃ x ∈ Ω, f x = 0 := by
  refine TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero ?_
  rw [brouwerDegree_eq_one_of_inner_pos_on_frontier hΩ hbdd h0 hf hpos]
  exact one_ne_zero

/-- **Acute-Angle Zero Theorem**: if $\Omega \subseteq E$ is open and bounded with $0 \in \Omega$,
$f : E \to E$ is continuous, and $0 < \langle x, f(x) \rangle_{\mathbb{R}}$ for every
$x \in \partial\Omega$, then there exists $x \in \Omega$ such that $f(x) = 0$. -/
theorem exists_zero_of_inner_pos_on_frontier {f : E → E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hf : Continuous f) (hpos : ∀ x ∈ frontier Ω, 0 < ⟪x, f x⟫_ℝ) :
    ∃ x ∈ Ω, f x = 0 :=
  exists_zero_of_inner_pos_on_frontier_continuousOn hΩ hbdd h0 hf.continuousOn hpos

end General

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def diamondMapFinTwo
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - x 1 / 4 - 1 / 5, x 1 + x 0 / 4]

/-- Domain-authentic positive witness on the non-ball open $\ell^1$ diamond
$\Omega = \{x \in \mathbb{R}^2 : |x_0| + |x_1| < 1\}$: a shifted skew-coupled map $f$ satisfies
$0 < \langle x, f(x) \rangle_{\mathbb{R}}$ on $\partial\Omega$, hence has Brouwer degree $1$ at
$0$ and admits a nonzero root inside $\Omega$. -/
theorem brouwerDegree_and_exists_zero_open_diamond_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous f ∧
      (∀ x ∈ frontier {y : EuclideanSpace ℝ (Fin 2) | |y 0| + |y 1| < 1}, 0 < ⟪x, f x⟫_ℝ) ∧
      TauCeti.brouwerDegree f {y : EuclideanSpace ℝ (Fin 2) | |y 0| + |y 1| < 1} 0 = 1 ∧
      ∃ x ∈ ({y : EuclideanSpace ℝ (Fin 2) | |y 0| + |y 1| < 1} :
        Set (EuclideanSpace ℝ (Fin 2))), x ≠ 0 ∧ f x = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| + |y 1| < 1}
  have hcont_abs : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0| + |y 1|) :=
    ((PiLp.continuous_apply 2 _ 0).abs).add ((PiLp.continuous_apply 2 _ 1).abs)
  have hΩ_open : IsOpen Ω := isOpen_lt hcont_abs continuous_const
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, fun y hy ↦ ?_⟩
    have hy_lt : |y 0| + |y 1| < 1 := hy
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
    change |(0 : EuclideanSpace ℝ (Fin 2)) 0| + |(0 : EuclideanSpace ℝ (Fin 2)) 1| < 1
    simp
  have hf_cont : Continuous diamondMapFinTwo := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp [diamondMapFinTwo] <;> fun_prop
  have hpos : ∀ x ∈ frontier Ω, 0 < ⟪x, diamondMapFinTwo x⟫_ℝ := by
    intro x hx
    have hsub_cl : Ω ⊆ {y : EuclideanSpace ℝ (Fin 2) | |y 0| + |y 1| ≤ 1} :=
      fun y (hy : |y 0| + |y 1| < 1) ↦ hy.le
    have hcl : |x 0| + |x 1| ≤ 1 :=
      closure_minimal hsub_cl (isClosed_le hcont_abs continuous_const) hx.1
    have hge : 1 ≤ |x 0| + |x 1| := by
      by_contra hlt
      push Not at hlt
      exact hx.2 (by rwa [hΩ_open.interior_eq])
    have heq1 : |x 0| + |x 1| = 1 := le_antisymm hcl hge
    have hsq_lb : 1 / 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
    have hx0_le : x 0 ≤ 1 := (le_abs_self (x 0)).trans (by linarith [abs_nonneg (x 1)])
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [diamondMapFinTwo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    nlinarith
  have hdeg := brouwerDegree_eq_one_of_inner_pos_on_frontier hΩ_open hΩ_bdd h0
    hf_cont.continuousOn hpos
  obtain ⟨x, hxΩ, hfx⟩ := exists_zero_of_inner_pos_on_frontier hΩ_open hΩ_bdd h0 hf_cont hpos
  refine ⟨diamondMapFinTwo, hf_cont, hpos, hdeg, x, hxΩ, fun hx0 ↦ ?_, hfx⟩
  rw [hx0] at hfx
  have h0_coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfx
  simp [diamondMapFinTwo] at h0_coord

/-- Sharpness of strict inequality $0 < \langle x, f(x) \rangle_{\mathbb{R}}$ on
$\partial\Omega$: on the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$, the continuous map
$f(x) = (1 - \|x\|) e_0$ satisfies $0 \le \langle x, f(x) \rangle_{\mathbb{R}}$ on
$\partial B(0, 1)$, yet has no zero in $B(0, 1)$. -/
theorem not_exists_zero_ball_of_inner_nonneg_fin_two :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 - ‖x‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
    (∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      0 ≤ ⟪x, (1 - ‖x‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) ∧
    ¬ ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 - ‖x‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by
  refine ⟨(continuous_const.sub continuous_norm).smul continuous_const, fun x hx ↦ ?_, ?_⟩
  · have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
    simp [hx_norm]
  · rintro ⟨x, hx, hfx⟩
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hsub_ne : (1 : ℝ) - ‖x‖ ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have he_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at hc
    exact (smul_eq_zero.mp hfx).elim hsub_ne he_ne

/-- Sharpness of $(0 : E) \in \Omega$: on the shifted open disk $B(2 e_0, 1) \subseteq
\mathbb{R}^2$ not containing $0$, the identity map $f = \mathrm{id}$ satisfies
$0 < \langle x, f(x) \rangle_{\mathbb{R}}$ throughout $\partial B(2 e_0, 1)$, yet has Brouwer
degree $0$ at $0$ and no zero in $B(2 e_0, 1)$. -/
theorem not_exists_zero_shifted_ball_id_fin_two :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      ball (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 ∧
    (∀ x ∈ frontier (ball (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1),
      0 < ⟪x, (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) ∧
    TauCeti.brouwerDegree (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ball (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1) 0 = 0 ∧
    ¬ ∃ x ∈ ball (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1,
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hc_norm : ‖c‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [c]
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ball c 1 := by
    rw [mem_ball, dist_zero_left, hc_norm]
    norm_num
  refine ⟨h0_not_mem, fun x hx ↦ ?_, TauCeti.brouwerDegree_id_of_notMem h0_not_mem, ?_⟩
  · have hx_sp : x ∈ sphere c 1 := frontier_ball_subset_sphere hx
    have hdist : ‖x - c‖ = 1 := mem_sphere_iff_norm.mp hx_sp
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_sub, norm_neg, hc_norm] at hdist
      norm_num at hdist
    exact real_inner_self_pos.mpr hx_ne
  · rintro ⟨x, hx, rfl⟩
    exact h0_not_mem hx

end Witnesses

end InnerProductSpace
