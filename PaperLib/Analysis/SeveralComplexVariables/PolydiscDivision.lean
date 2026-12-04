module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polydisc Polynomial Division Inequalities

This module establishes the one-variable circle-avoidance polynomial division bound and
Malgrange's multivariate polynomial division inequality on polydiscs in $\mathbb{C}^d$,
together with local and global cancellation theorems for multiplication by nonzero polynomials
on holomorphic functions and sharpness counterexamples.

## Main declarations

* `Complex.exists_fin_sphere_norm_sub_ge_of_card_le`,
  `Complex.exists_radius_sphere_norm_sub_ge_of_card_le`: pigeonhole concentric-circle root
  avoidance in $\mathbb{C}$, selecting a circle of radius $\rho = r(k + 1)/(m + 2) \in (0, r)$
  at distance at least $r / (2(m + 2))$ from every point of a multiset of cardinality $\le m$.
* `Complex.exists_fin_sphere_norm_eval_ge`, `Complex.exists_radius_sphere_norm_eval_ge`:
  lower bound $|a_m| \cdot (r / (2(m + 2)))^m \le |p(w)|$ (for $m = \deg p$ and leading
  coefficient $a_m$) on a concentric circle inside $\overline{B}(z_0, r)$.
* `Complex.norm_leadingCoeff_smul_le_of_forall_mem_closedBall_norm_eval_smul_le`,
  `Complex.norm_leadingCoeff_mul_le_of_forall_mem_closedBall_norm_eval_mul_le`,
  `Complex.norm_le_of_forall_mem_closedBall_norm_eval_smul_le`,
  `Complex.norm_le_of_forall_mem_closedBall_norm_eval_mul_le`: one-variable polynomial division
  bounds via the maximum modulus principle.
* `Complex.exists_norm_le_mul_of_forall_mem_pi_closedBall_norm_mvPolynomial_eval_smul_le`,
  `Complex.exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_smul_le`,
  `Complex.exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_smul_le`,
  `Complex.exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_mul_le`,
  `Complex.exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_mul_le`:
  Malgrange's multivariate polynomial division inequality on polydiscs for Banach-valued
  locally holomorphic maps and scalar entire functions (both coordinatewise and $\ell^\infty$
  closed-ball formulations).
* `Complex.eqOn_zero_of_forall_mvPolynomial_eval_smul_eq_zero`,
  `Complex.eq_zero_of_forall_mvPolynomial_eval_smul_eq_zero`,
  `Complex.eq_zero_of_forall_mvPolynomial_eval_mul_eq_zero`,
  `Complex.eqOn_of_forall_mvPolynomial_eval_smul_eq`,
  `Complex.eq_of_forall_mvPolynomial_eval_mul_eq`: local and global injectivity and cancellation
  of multiplication by nonzero multivariate polynomials on holomorphic functions.
* `Complex.exists_norm_le_mul_X_zero_mul_X_one`,
  `Complex.not_exists_norm_le_mul_zero_polynomial`,
  `Complex.not_exists_norm_le_mul_without_differentiable`,
  `Complex.exists_mvPolynomial_eval_mul_eq_zero_and_ne_zero`: non-vacuity witness for
  $Q(w_0, w_1) = w_0 w_1$ at the origin and sharpness counterexamples showing that both
  $Q \ne 0$ and holomorphy are indispensable.
-/

public section

open Metric Set
open scoped Polynomial

namespace Complex

/-! ### Concentric-circle root avoidance and univariate polynomial lower bounds -/

section CircleAvoidance

private lemma radius_mem_Ioo {m : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin (m + 1)) :
    r * ((k : ℝ) + 1) / ((m : ℝ) + 2) ∈ Ioo 0 r := by
  have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]
  have hk : ((k : ℝ) + 1) < (m : ℝ) + 2 := by
    have hlt : (k : ℕ) + 1 < m + 2 := Nat.add_lt_add_right k.isLt 1
    exact_mod_cast hlt
  nlinarith

private lemma pow_card_le_norm_multiset_prod_sub {s : Multiset ℂ} {w : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ α ∈ s, δ ≤ ‖w - α‖) :
    δ ^ s.card ≤ ‖(s.map fun α ↦ w - α).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h a (Multiset.mem_cons_self a t))
      (ih fun α hα ↦ h α (Multiset.mem_cons_of_mem hα)) (pow_nonneg hδ _) (norm_nonneg _)

/-- **Concentric-circle root avoidance** (explicit `Fin (m + 1)` radius index): given a multiset
`roots` of at most `m` complex numbers, a center `z₀`, and a radius `r > 0`, one of the `m + 1`
concentric circles of radii `r * (k + 1) / (m + 2)` stays at distance at least `r / (2 * (m + 2))`
from every point of `roots`. -/
theorem exists_fin_sphere_norm_sub_ge_of_card_le {m : ℕ} {roots : Multiset ℂ}
    (hcard : roots.card ≤ m) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ k : Fin (m + 1),
      ∀ w ∈ sphere z₀ (r * ((k : ℝ) + 1) / ((m : ℝ) + 2)),
        ∀ α ∈ roots, r / (2 * ((m : ℝ) + 2)) ≤ ‖w - α‖ := by
  classical
  let ρ : Fin (m + 1) → ℝ := fun k ↦ r * ((k : ℝ) + 1) / ((m : ℝ) + 2)
  let δ : ℝ := r / (2 * ((m : ℝ) + 2))
  suffices h : ∃ k : Fin (m + 1), ∀ α ∈ roots, δ ≤ |‖α - z₀‖ - ρ k| by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, fun w hw α hα ↦ ?_⟩
    have hw_norm : ‖w - z₀‖ = ρ k := by simpa [mem_sphere_iff_norm] using hw
    have htri : |‖α - z₀‖ - ‖w - z₀‖| ≤ ‖w - α‖ := by
      calc |‖α - z₀‖ - ‖w - z₀‖|
          ≤ ‖(α - z₀) - (w - z₀)‖ := abs_norm_sub_norm_le (α - z₀) (w - z₀)
        _ = ‖α - w‖ := by ring_nf
        _ = ‖w - α‖ := norm_sub_rev α w
    exact (hk α hα).trans (hw_norm ▸ htri)
  by_contra hno
  push Not at hno
  choose f hf_mem hf_lt using hno
  have hlt : roots.toFinset.card < (Finset.univ : Finset (Fin (m + 1))).card := by
    calc roots.toFinset.card ≤ roots.card := Multiset.toFinset_card_le roots
      _ ≤ m := hcard
      _ < m + 1 := Nat.lt_succ_self m
      _ = (Finset.univ : Finset (Fin (m + 1))).card := by simp
  obtain ⟨j, -, k, -, hjk, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun i _ ↦ Multiset.mem_toFinset.mpr (hf_mem i))
  have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hdiff_ge : 2 * δ ≤ |ρ k - ρ j| := by
    have hnat : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h ↦ hjk (Fin.ext h) : (j : ℕ) ≠ (k : ℕ)) with hlt' | hgt'
      · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt'
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
        rw [abs_of_nonpos (by linarith)]; linarith
    have hρ_sub : |ρ k - ρ j| = r / ((m : ℝ) + 2) * |(k : ℝ) - (j : ℝ)| := by
      have hsub : ρ k - ρ j = r / ((m : ℝ) + 2) * ((k : ℝ) - (j : ℝ)) := by dsimp [ρ]; ring
      rw [hsub, abs_mul, abs_of_pos (div_pos hr hden)]
    have h2δ : 2 * δ = r / ((m : ℝ) + 2) := by dsimp [δ]; field_simp
    rw [h2δ, hρ_sub]
    exact le_mul_of_one_le_right (div_pos hr hden).le hnat
  have hj := hf_lt j
  have hk := hf_lt k
  rw [heq] at hj
  have htri : |ρ k - ρ j| ≤ |‖f k - z₀‖ - ρ j| + |‖f k - z₀‖ - ρ k| := by
    have hsplit : ρ k - ρ j = (‖f k - z₀‖ - ρ j) - (‖f k - z₀‖ - ρ k) := by ring
    rw [hsplit]; exact abs_sub _ _
  linarith

/-- **Concentric-circle root avoidance**: for any multiset `roots` of cardinality at most `m`,
center `z₀`, and radius `r > 0`, there exists `ρ ∈ (0, r)` such that every point `w` on the circle
`sphere z₀ ρ` stays at distance at least `r / (2 * (m + 2))` from every `α ∈ roots`. -/
theorem exists_radius_sphere_norm_sub_ge_of_card_le {m : ℕ} {roots : Multiset ℂ}
    (hcard : roots.card ≤ m) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Ioo 0 r, ∀ w ∈ sphere z₀ ρ, ∀ α ∈ roots, r / (2 * ((m : ℝ) + 2)) ≤ ‖w - α‖ := by
  obtain ⟨k, hk⟩ := exists_fin_sphere_norm_sub_ge_of_card_le hcard z₀ hr
  exact ⟨r * ((k : ℝ) + 1) / ((m : ℝ) + 2), radius_mem_Ioo hr k, hk⟩

/-- **Univariate polynomial circle lower bound** (explicit `Fin (p.natDegree + 1)` radius index):
for every complex polynomial `p`, center `z₀`, and radius `r > 0`, one of the `p.natDegree + 1`
concentric circles of radii `r * (k + 1) / (p.natDegree + 2)` satisfies
`‖p.leadingCoeff‖ * (r / (2 * (p.natDegree + 2))) ^ p.natDegree ≤ ‖p.eval w‖`. -/
theorem exists_fin_sphere_norm_eval_ge (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ k : Fin (p.natDegree + 1),
      ∀ w ∈ sphere z₀ (r * ((k : ℝ) + 1) / ((p.natDegree : ℝ) + 2)),
        ‖p.leadingCoeff‖ * (r / (2 * ((p.natDegree : ℝ) + 2))) ^ p.natDegree ≤ ‖p.eval w‖ := by
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨k, hk⟩ := exists_fin_sphere_norm_sub_ge_of_card_le hcard.le z₀ hr
  refine ⟨k, fun w hw ↦ ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  · have hsplits : p.Splits := IsAlgClosed.splits p
    have heval : p.eval w = p.leadingCoeff * (p.roots.map fun α ↦ w - α).prod := by
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using
        hsplits.eval_eq_prod_roots w
    rw [heval, norm_mul]
    have hδ : 0 ≤ r / (2 * ((p.natDegree : ℝ) + 2)) := by positivity
    have hprod : (r / (2 * ((p.natDegree : ℝ) + 2))) ^ p.natDegree ≤
        ‖(p.roots.map fun α ↦ w - α).prod‖ := by
      simpa only [hcard] using pow_card_le_norm_multiset_prod_sub hδ (hk w hw)
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- **Univariate polynomial circle lower bound**: for every complex polynomial `p`, center `z₀`,
and radius `r > 0`, there exists `ρ ∈ (0, r)` such that
`‖p.leadingCoeff‖ * (r / (2 * (p.natDegree + 2))) ^ p.natDegree ≤ ‖p.eval w‖` for every
`w ∈ sphere z₀ ρ`. -/
theorem exists_radius_sphere_norm_eval_ge (p : ℂ[X]) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ ∈ Ioo 0 r, ∀ w ∈ sphere z₀ ρ,
      ‖p.leadingCoeff‖ * (r / (2 * ((p.natDegree : ℝ) + 2))) ^ p.natDegree ≤ ‖p.eval w‖ := by
  obtain ⟨k, hk⟩ := exists_fin_sphere_norm_eval_ge p z₀ hr
  exact ⟨r * ((k : ℝ) + 1) / ((p.natDegree : ℝ) + 2), radius_mem_Ioo hr k, hk⟩

end CircleAvoidance

/-! ### One-variable polynomial division inequality -/

section OneVariableDivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma diffContOnCl_ball_of_differentiableOn_closedBall
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → E} (hf : DifferentiableOn ℂ f (closedBall z₀ r)) :
    DiffContOnCl ℂ f (ball z₀ r) :=
  ⟨hf.mono ball_subset_closedBall, by rw [closure_ball z₀ hr.ne']; exact hf.continuousOn⟩

/-- **One-variable polynomial division inequality** (Banach-valued, leading-coefficient form):
if `p : ℂ[X]`, `r > 0`, `f : ℂ → E` is continuous on `closedBall z₀ r` and complex differentiable
on `ball z₀ r`, and `‖p.eval w • f w‖ ≤ M` on `closedBall z₀ r`, then
`‖p.leadingCoeff • f z₀‖ ≤ ((2 * (p.natDegree + 2) / r) ^ p.natDegree) * M`. -/
theorem norm_leadingCoeff_smul_le_of_forall_mem_closedBall_norm_eval_smul_le
    {p : ℂ[X]} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (ball z₀ r))
    (hM : ∀ w ∈ closedBall z₀ r, ‖p.eval w • f w‖ ≤ M) :
    ‖p.leadingCoeff • f z₀‖ ≤ ((2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M := by
  obtain ⟨ρ, hρ, hlow⟩ := exists_radius_sphere_norm_eval_ge p z₀ hr
  set m : ℕ := p.natDegree
  set δ : ℝ := r / (2 * ((m : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_inv : δ⁻¹ = 2 * ((m : ℝ) + 2) / r := by dsimp [δ]; rw [inv_div]
  have hsphere : ∀ w ∈ sphere z₀ ρ,
      ‖p.leadingCoeff • f w‖ ≤ ((2 * ((m : ℝ) + 2) / r) ^ m) * M := by
    intro w hw
    have hw_cl : w ∈ closedBall z₀ r :=
      closedBall_subset_closedBall hρ.2.le (sphere_subset_closedBall hw)
    have hmul : ‖p.leadingCoeff • f w‖ * δ ^ m ≤ M := by
      calc ‖p.leadingCoeff • f w‖ * δ ^ m
          = (‖p.leadingCoeff‖ * δ ^ m) * ‖f w‖ := by rw [norm_smul]; ring
        _ ≤ ‖p.eval w‖ * ‖f w‖ := mul_le_mul_of_nonneg_right (hlow w hw) (norm_nonneg _)
        _ = ‖p.eval w • f w‖ := (norm_smul _ _).symm
        _ ≤ M := hM w hw_cl
    have hpow_pos : 0 < δ ^ m := pow_pos hδ_pos m
    calc ‖p.leadingCoeff • f w‖
        = (‖p.leadingCoeff • f w‖ * δ ^ m) * (δ ^ m)⁻¹ := by
          rw [mul_inv_cancel_right₀ hpow_pos.ne']
      _ ≤ M * (δ ^ m)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpow_pos.le)
      _ = ((2 * ((m : ℝ) + 2) / r) ^ m) * M := by rw [← inv_pow, hδ_inv, mul_comm]
  have hg : DiffContOnCl ℂ (fun w ↦ p.leadingCoeff • f w) (ball z₀ ρ) := by
    refine ⟨(hf.differentiableOn.mono (ball_subset_ball hρ.2.le)).const_smul p.leadingCoeff, ?_⟩
    rw [closure_ball z₀ hρ.1.ne']
    have hcl : closedBall z₀ ρ ⊆ closure (ball z₀ r) := by
      rw [closure_ball z₀ hr.ne']; exact closedBall_subset_closedBall hρ.2.le
    exact (hf.continuousOn.mono hcl).const_smul p.leadingCoeff
  have hz₀_cl : z₀ ∈ closure (ball z₀ ρ) := by
    rw [closure_ball z₀ hρ.1.ne']; exact mem_closedBall_self hρ.1.le
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
    (fun w hw ↦ hsphere w (by rwa [frontier_ball z₀ hρ.1.ne'] at hw)) hz₀_cl

/-- **One-variable polynomial division inequality** (scalar `ℂ`-valued, leading-coefficient form):
if `p : ℂ[X]`, `r > 0`, `f : ℂ → ℂ` is complex differentiable on `closedBall z₀ r`, and
`‖p.eval w * f w‖ ≤ M` on `closedBall z₀ r`, then
`‖p.leadingCoeff * f z₀‖ ≤ ((2 * (p.natDegree + 2) / r) ^ p.natDegree) * M`. -/
theorem norm_leadingCoeff_mul_le_of_forall_mem_closedBall_norm_eval_mul_le
    {p : ℂ[X]} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall z₀ r))
    (hM : ∀ w ∈ closedBall z₀ r, ‖p.eval w * f w‖ ≤ M) :
    ‖p.leadingCoeff * f z₀‖ ≤ ((2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M := by
  simpa only [smul_eq_mul] using
    norm_leadingCoeff_smul_le_of_forall_mem_closedBall_norm_eval_smul_le hr
      (diffContOnCl_ball_of_differentiableOn_closedBall hr hf) hM

/-- **One-variable polynomial division inequality** (Banach-valued, nonzero polynomial):
dividing by `‖p.leadingCoeff‖ > 0` yields an explicit bound on `‖f z₀‖`. -/
theorem norm_le_of_forall_mem_closedBall_norm_eval_smul_le
    {p : ℂ[X]} (hp : p ≠ 0) {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (ball z₀ r))
    (hM : ∀ w ∈ closedBall z₀ r, ‖p.eval w • f w‖ ≤ M) :
    ‖f z₀‖ ≤
      (‖p.leadingCoeff‖⁻¹ * (2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M := by
  have hlead_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hbound := norm_leadingCoeff_smul_le_of_forall_mem_closedBall_norm_eval_smul_le hr hf hM
  rw [norm_smul] at hbound
  calc ‖f z₀‖ = ‖p.leadingCoeff‖⁻¹ * (‖p.leadingCoeff‖ * ‖f z₀‖) := by
        rw [inv_mul_cancel_left₀ hlead_pos.ne']
    _ ≤ ‖p.leadingCoeff‖⁻¹ * (((2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hlead_pos.le)
    _ = (‖p.leadingCoeff‖⁻¹ * (2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M := by ring

/-- **One-variable polynomial division inequality** (scalar `ℂ`-valued, nonzero polynomial). -/
theorem norm_le_of_forall_mem_closedBall_norm_eval_mul_le
    {p : ℂ[X]} (hp : p ≠ 0) {z₀ : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall z₀ r))
    (hM : ∀ w ∈ closedBall z₀ r, ‖p.eval w * f w‖ ≤ M) :
    ‖f z₀‖ ≤
      (‖p.leadingCoeff‖⁻¹ * (2 * ((p.natDegree : ℝ) + 2) / r) ^ p.natDegree) * M := by
  simpa only [smul_eq_mul] using
    norm_le_of_forall_mem_closedBall_norm_eval_smul_le hp hr
      (diffContOnCl_ball_of_differentiableOn_closedBall hr hf) hM

end OneVariableDivision

/-! ### Multivariate Malgrange polynomial division inequality on polydiscs -/

section MultivariateDivision

private lemma differentiable_finCons_left {d : ℕ} (y : Fin d → ℂ) :
    Differentiable ℂ (fun x : ℂ ↦ (Fin.cons x y : Fin (d + 1) → ℂ)) :=
  differentiable_pi.mpr fun j ↦
    Fin.cases differentiable_id (fun k ↦ differentiable_const (y k)) j

private lemma differentiable_finCons_right {d : ℕ} (x : ℂ) :
    Differentiable ℂ (fun y : Fin d → ℂ ↦ (Fin.cons x y : Fin (d + 1) → ℂ)) :=
  differentiable_pi.mpr fun j ↦
    Fin.cases (differentiable_const x) (fun k ↦ differentiable_apply k) j

private lemma finCons_mem_pi_closedBall {d : ℕ} {z₀ : Fin (d + 1) → ℂ} {R : Fin (d + 1) → ℝ}
    {x : ℂ} {y : Fin d → ℂ} (hx : x ∈ closedBall (z₀ 0) (R 0))
    (hy : y ∈ univ.pi fun j ↦ closedBall (Fin.tail z₀ j) (Fin.tail R j)) :
    (Fin.cons x y : Fin (d + 1) → ℂ) ∈ univ.pi fun j ↦ closedBall (z₀ j) (R j) := by
  rw [mem_univ_pi, Fin.forall_fin_succ]
  exact ⟨hx, fun j ↦ mem_univ_pi.mp hy j⟩

/-- **Malgrange's multivariate polynomial division inequality on polydiscs** (local Banach-valued,
variable-polyradius form): for every nonzero multivariate polynomial `Q : MvPolynomial (Fin d) ℂ`
and positive polyradius `R : Fin d → ℝ`, there exists `C > 0` (independent of `f`, `z₀`, and `M`)
such that any map `f : (Fin d → ℂ) → E` complex differentiable on the closed polydisc
`∏ j, closedBall (z₀ j) (R j)` satisfies `‖f z₀‖ ≤ C * M` whenever
`‖MvPolynomial.eval w Q • f w‖ ≤ M` on that polydisc. -/
theorem exists_norm_le_mul_of_forall_mem_pi_closedBall_norm_mvPolynomial_eval_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {R : Fin d → ℝ} (hR : ∀ j, 0 < R j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin d → ℂ) → E) (z₀ : Fin d → ℂ) (M : ℝ),
        DifferentiableOn ℂ f (univ.pi fun j ↦ closedBall (z₀ j) (R j)) →
        (∀ w ∈ univ.pi (fun j ↦ closedBall (z₀ j) (R j)),
          ‖MvPolynomial.eval w Q • f w‖ ≤ M) →
        ‖f z₀‖ ≤ C * M := by
  induction d with
  | zero =>
    let c : ℂ := MvPolynomial.eval Fin.elim0 Q
    have hc : c ≠ 0 := by
      intro h0
      apply hQ
      rw [Q.eq_C_of_isEmpty]
      have : Q.coeff 0 = 0 := by
        simpa [c, MvPolynomial.eval_C] using (congrArg (MvPolynomial.eval Fin.elim0)
          Q.eq_C_of_isEmpty).symm.trans h0
      simp [this]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine ⟨‖c‖⁻¹, inv_pos.mpr hc_pos, fun f z₀ M _ hM ↦ ?_⟩
    have hz₀_mem : z₀ ∈ univ.pi fun j : Fin 0 ↦ closedBall (z₀ j) (R j) :=
      mem_univ_pi.mpr fun j ↦ Fin.elim0 j
    have hz₀_eq : z₀ = Fin.elim0 := Subsingleton.elim z₀ Fin.elim0
    have hbound : ‖c‖ * ‖f z₀‖ ≤ M := by
      simpa only [c, ← hz₀_eq, norm_smul] using hM z₀ hz₀_mem
    calc ‖f z₀‖ = ‖c‖⁻¹ * (‖c‖ * ‖f z₀‖) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ ‖c‖⁻¹ * M := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc_pos.le)
  | succ d ih =>
    let P : (MvPolynomial (Fin d) ℂ)[X] := MvPolynomial.finSuccEquiv ℂ d Q
    have hP : P ≠ 0 := by
      intro h0
      exact hQ ((MvPolynomial.finSuccEquiv ℂ d).map_eq_zero_iff.mp h0)
    let m : ℕ := P.natDegree
    let Q₀ : MvPolynomial (Fin d) ℂ := P.leadingCoeff
    have hQ₀ : Q₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨C', hC', hbound'⟩ := ih hQ₀ (fun j ↦ hR j.succ)
    let C₁ : ℝ := (2 * ((m : ℝ) + 2) / R 0) ^ m
    have hR0 : 0 < R 0 := hR 0
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨C' * C₁, mul_pos hC' hC₁, fun f z₀ M hf hM ↦ ?_⟩
    have hM_nonneg : 0 ≤ M := by
      have hz₀_mem : z₀ ∈ univ.pi fun j ↦ closedBall (z₀ j) (R j) :=
        mem_univ_pi.mpr fun j ↦ mem_closedBall_self (hR j).le
      exact (norm_nonneg _).trans (hM z₀ hz₀_mem)
    let g : (Fin d → ℂ) → E := fun y ↦ f (Fin.cons (z₀ 0) y)
    have hg_diff : DifferentiableOn ℂ g
        (univ.pi fun j ↦ closedBall (Fin.tail z₀ j) (Fin.tail R j)) :=
      hf.comp (differentiable_finCons_right (z₀ 0)).differentiableOn fun y hy ↦
        finCons_mem_pi_closedBall (mem_closedBall_self hR0.le) hy
    have hg_bound : ∀ y ∈ univ.pi (fun j ↦ closedBall (Fin.tail z₀ j) (Fin.tail R j)),
        ‖MvPolynomial.eval y Q₀ • g y‖ ≤ C₁ * M := by
      intro y hy
      by_cases hyQ : MvPolynomial.eval y Q₀ = 0
      · rw [hyQ, zero_smul, norm_zero]
        exact mul_nonneg hC₁.le hM_nonneg
      · let p : ℂ[X] := P.map (MvPolynomial.eval y)
        have hdeg : p.natDegree = m :=
          Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval y) hyQ
        have hlead : p.leadingCoeff = MvPolynomial.eval y Q₀ :=
          Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval y) hyQ
        let h : ℂ → E := fun x ↦ f (Fin.cons x y)
        have hh_diff : DifferentiableOn ℂ h (closedBall (z₀ 0) (R 0)) :=
          hf.comp (differentiable_finCons_left y).differentiableOn fun x hx ↦
            finCons_mem_pi_closedBall hx hy
        have hh_dc : DiffContOnCl ℂ h (ball (z₀ 0) (R 0)) :=
          diffContOnCl_ball_of_differentiableOn_closedBall hR0 hh_diff
        have hh_bound : ∀ x ∈ closedBall (z₀ 0) (R 0), ‖p.eval x • h x‖ ≤ M := fun x hx ↦ by
          rw [(MvPolynomial.eval_eq_eval_mv_eval' y x Q).symm]
          exact hM (Fin.cons x y) (finCons_mem_pi_closedBall hx hy)
        have h1d := norm_leadingCoeff_smul_le_of_forall_mem_closedBall_norm_eval_smul_le
          hR0 hh_dc hh_bound
        simpa only [hlead, hdeg, h, g, C₁] using h1d
    have hfin := hbound' g (Fin.tail z₀) (C₁ * M) hg_diff hg_bound
    simpa only [g, Fin.cons_self_tail, mul_assoc] using hfin

/-- **Malgrange's multivariate polynomial division inequality on polydiscs** (local Banach-valued,
uniform $\ell^\infty$ closed-ball form): for every nonzero `Q : MvPolynomial (Fin d) ℂ` and radius
`r > 0`, there exists `C > 0` such that any `f : (Fin d → ℂ) → E` complex differentiable on
`closedBall z₀ r` satisfies `‖f z₀‖ ≤ C * M` whenever `‖MvPolynomial.eval w Q • f w‖ ≤ M` on
`closedBall z₀ r`. -/
theorem exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin d → ℂ) → E) (z₀ : Fin d → ℂ) (M : ℝ),
        DifferentiableOn ℂ f (closedBall z₀ r) →
        (∀ w ∈ closedBall z₀ r, ‖MvPolynomial.eval w Q • f w‖ ≤ M) →
        ‖f z₀‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_le_mul_of_forall_mem_pi_closedBall_norm_mvPolynomial_eval_smul_le
      (E := E) hQ (R := fun _ ↦ r) (fun _ ↦ hr)
  refine ⟨C, hC, fun f z₀ M hf hM ↦ ?_⟩
  have hpi : (univ.pi fun j ↦ closedBall (z₀ j) r) = closedBall z₀ r := by
    ext w
    simp [mem_closedBall, dist_pi_le_iff hr.le]
  exact hbound f z₀ M (hpi.symm ▸ hf) (fun w hw ↦ hM w (hpi ▸ hw))

/-- **Malgrange's entire polynomial division inequality** (Banach-valued, coordinatewise polydisc
form): for every nonzero `Q : MvPolynomial (Fin d) ℂ` and `r > 0`, there exists `C > 0` such that
for every entire map `f : (Fin d → ℂ) → E`, every center `z₀`, and every `M : ℝ`, if
`‖MvPolynomial.eval w Q • f w‖ ≤ M` whenever `∀ j, ‖w j - z₀ j‖ ≤ r`, then `‖f z₀‖ ≤ C * M`. -/
theorem exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_smul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin d → ℂ) → E), Differentiable ℂ f →
        ∀ (z₀ : Fin d → ℂ) (M : ℝ),
          (∀ w : Fin d → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) → ‖MvPolynomial.eval w Q • f w‖ ≤ M) →
          ‖f z₀‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_smul_le (E := E) hQ hr
  refine ⟨C, hC, fun f hf z₀ M hM ↦ hbound f z₀ M hf.differentiableOn fun w hw ↦ ?_⟩
  have hw' : ∀ j, ‖w j - z₀ j‖ ≤ r := by
    intro j
    simpa only [dist_eq_norm] using (dist_pi_le_iff hr.le).mp (mem_closedBall.mp hw) j
  exact hM w hw'

/-- **Malgrange's entire polynomial division inequality** (scalar `ℂ`-valued, coordinatewise
polydisc form): for every nonzero `Q : MvPolynomial (Fin d) ℂ` and `r > 0`, there exists `C > 0`
such that for every entire function `f : (Fin d → ℂ) → ℂ`, every center `z₀`, and every `M : ℝ`,
if `‖MvPolynomial.eval w Q * f w‖ ≤ M` whenever `∀ j, ‖w j - z₀ j‖ ≤ r`, then
`‖f z₀‖ ≤ C * M`. -/
theorem exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_mul_le
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin d → ℂ) → ℂ), Differentiable ℂ f →
        ∀ (z₀ : Fin d → ℂ) (M : ℝ),
          (∀ w : Fin d → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) → ‖MvPolynomial.eval w Q * f w‖ ≤ M) →
          ‖f z₀‖ ≤ C * M := by
  simpa only [smul_eq_mul] using
    exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_smul_le (E := ℂ) hQ hr

/-- **Malgrange's entire polynomial division inequality** (scalar `ℂ`-valued, $\ell^\infty$
`Metric.closedBall` form): for every nonzero `Q : MvPolynomial (Fin d) ℂ` and `r > 0`, there exists
`C > 0` such that for every entire function `f : (Fin d → ℂ) → ℂ`, every center `z₀`, and every
`M : ℝ`, if `‖MvPolynomial.eval w Q * f w‖ ≤ M` for all `w ∈ closedBall z₀ r`, then
`‖f z₀‖ ≤ C * M`. -/
theorem exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_mul_le
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : (Fin d → ℂ) → ℂ), Differentiable ℂ f →
        ∀ (z₀ : Fin d → ℂ) (M : ℝ),
          (∀ w ∈ closedBall z₀ r, ‖MvPolynomial.eval w Q * f w‖ ≤ M) →
          ‖f z₀‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_smul_le (E := ℂ) hQ hr
  exact ⟨C, hC, fun f hf z₀ M hM ↦ hbound f z₀ M hf.differentiableOn
    (by simpa only [smul_eq_mul] using hM)⟩

end MultivariateDivision

/-! ### Local and global injectivity of multiplication by nonzero polynomials -/

section PolynomialMultiplicationInjectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Local polynomial cancellation on open sets**: if `U ⊆ (Fin d → ℂ)` is open,
`f : (Fin d → ℂ) → E` is complex differentiable on `U`, `Q ≠ 0`, and
`MvPolynomial.eval w Q • f w = 0` for all `w ∈ U`, then `f` vanishes identically on `U`. -/
theorem eqOn_zero_of_forall_mvPolynomial_eval_smul_eq_zero
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0)
    {f : (Fin d → ℂ) → E} (hf : DifferentiableOn ℂ f U)
    (hzero : ∀ w ∈ U, MvPolynomial.eval w Q • f w = 0) : EqOn f 0 U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcl : closedBall z₀ (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨C, -, hbound⟩ :=
    exists_norm_le_mul_of_forall_mem_closedBall_norm_mvPolynomial_eval_smul_le
      (E := E) hQ (half_pos hr)
  have hle : ‖f z₀‖ ≤ 0 := by
    simpa only [mul_zero] using hbound f z₀ 0 (hf.mono hcl) fun w hw ↦ by simp [hzero w (hcl hw)]
  exact norm_le_zero_iff.mp hle

/-- **Global injectivity of polynomial multiplication on Banach-valued entire maps**: if
`Q : MvPolynomial (Fin d) ℂ` is nonzero and `f : (Fin d → ℂ) → E` is entire with
`MvPolynomial.eval w Q • f w = 0` everywhere, then `f = 0`. -/
theorem eq_zero_of_forall_mvPolynomial_eval_smul_eq_zero
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {f : (Fin d → ℂ) → E}
    (hf : Differentiable ℂ f) (hzero : ∀ w, MvPolynomial.eval w Q • f w = 0) : f = 0 := by
  ext z₀
  exact eqOn_zero_of_forall_mvPolynomial_eval_smul_eq_zero isOpen_univ hQ hf.differentiableOn
    (fun w _ ↦ hzero w) (mem_univ z₀)

/-- **Global injectivity of polynomial multiplication on scalar entire functions**: if
`Q : MvPolynomial (Fin d) ℂ` is nonzero and `f : (Fin d → ℂ) → ℂ` is entire with
`MvPolynomial.eval w Q * f w = 0` everywhere, then `f = 0`. -/
theorem eq_zero_of_forall_mvPolynomial_eval_mul_eq_zero
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hzero : ∀ w, MvPolynomial.eval w Q * f w = 0) : f = 0 :=
  eq_zero_of_forall_mvPolynomial_eval_smul_eq_zero hQ hf (by simpa only [smul_eq_mul] using hzero)

/-- **Local cancellation of polynomial multiplication on open sets**: if `Q ≠ 0` and
`f₁, f₂ : (Fin d → ℂ) → E` are complex differentiable on an open set `U` with
`MvPolynomial.eval w Q • f₁ w = MvPolynomial.eval w Q • f₂ w` on `U`, then `EqOn f₁ f₂ U`. -/
theorem eqOn_of_forall_mvPolynomial_eval_smul_eq
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0)
    {f₁ f₂ : (Fin d → ℂ) → E} (hf₁ : DifferentiableOn ℂ f₁ U) (hf₂ : DifferentiableOn ℂ f₂ U)
    (heq : ∀ w ∈ U, MvPolynomial.eval w Q • f₁ w = MvPolynomial.eval w Q • f₂ w) :
    EqOn f₁ f₂ U := fun w hw ↦
  sub_eq_zero.mp <| eqOn_zero_of_forall_mvPolynomial_eval_smul_eq_zero hU hQ (hf₁.sub hf₂)
    (fun z hz ↦ by rw [Pi.sub_apply, smul_sub, heq z hz, sub_self]) hw

/-- **Global cancellation of polynomial multiplication on scalar entire functions**: if `Q ≠ 0` and
`f₁, f₂ : (Fin d → ℂ) → ℂ` are entire with
`MvPolynomial.eval w Q * f₁ w = MvPolynomial.eval w Q * f₂ w` everywhere, then `f₁ = f₂`. -/
theorem eq_of_forall_mvPolynomial_eval_mul_eq
    {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} (hQ : Q ≠ 0) {f₁ f₂ : (Fin d → ℂ) → ℂ}
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (heq : ∀ w, MvPolynomial.eval w Q * f₁ w = MvPolynomial.eval w Q * f₂ w) : f₁ = f₂ := by
  ext w
  exact eqOn_of_forall_mvPolynomial_eval_smul_eq isOpen_univ hQ hf₁.differentiableOn
    hf₂.differentiableOn (fun z _ ↦ by simpa only [smul_eq_mul] using heq z) (mem_univ w)

end PolynomialMultiplicationInjectivity

/-! ### Non-vacuity and sharpness counterexamples -/

section NonVacuityAndSharpness

/-- **Non-vacuity witness** for `Q = X 0 * X 1` in dimension `d = 2`: for any radius `r > 0`,
Malgrange's division inequality produces a positive constant `C > 0` controlling `‖f z₀‖` from
bounds on `‖w 0 * w 1 * f w‖` over the polydisc of radius `r`, and testing `f ≡ 1` at the
double-vanishing center `z₀ = 0` witnesses the nontrivial lower bound `1 ≤ C * r ^ 2`. -/
theorem exists_norm_le_mul_X_zero_mul_X_one {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (f : (Fin 2 → ℂ) → ℂ), Differentiable ℂ f →
        ∀ (z₀ : Fin 2 → ℂ) (M : ℝ),
          (∀ w : Fin 2 → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) → ‖w 0 * w 1 * f w‖ ≤ M) →
          ‖f z₀‖ ≤ C * M) ∧
      1 ≤ C * r ^ 2 := by
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hQ : Q ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℂ))) h0
    simp [Q] at hev
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_mul_of_forall_norm_mvPolynomial_eval_mul_le hQ hr
  have hbound' : ∀ (f : (Fin 2 → ℂ) → ℂ), Differentiable ℂ f →
      ∀ (z₀ : Fin 2 → ℂ) (M : ℝ),
        (∀ w : Fin 2 → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) → ‖w 0 * w 1 * f w‖ ≤ M) →
        ‖f z₀‖ ≤ C * M := by
    intro f hf z₀ M hM
    exact hbound f hf z₀ M fun w hw ↦ by
      simpa only [Q, map_mul, MvPolynomial.eval_X] using hM w hw
  have hlower : 1 ≤ C * r ^ 2 := by
    have htest := hbound' (fun _ ↦ (1 : ℂ)) (differentiable_const 1) 0 (r ^ 2) fun w hw ↦ by
      have h0 : ‖w 0‖ ≤ r := by simpa using hw 0
      have h1 : ‖w 1‖ ≤ r := by simpa using hw 1
      calc ‖w 0 * w 1 * 1‖ = ‖w 0‖ * ‖w 1‖ := by simp
        _ ≤ r * r := mul_le_mul h0 h1 (norm_nonneg _) hr.le
        _ = r ^ 2 := (sq r).symm
    simpa using htest
  exact ⟨C, hC, hbound', hlower⟩

/-- **Sharpness counterexample (`Q = 0`)**: dropping the nonvanishing hypothesis `Q ≠ 0` falsifies
Malgrange's division inequality for every dimension `d : ℕ` and every `r : ℝ`, as witnessed by
`f ≡ 1`, `z₀ = 0`, and `M = 0`. -/
theorem not_exists_norm_le_mul_zero_polynomial (d : ℕ) (r : ℝ) :
    ¬ ∃ C : ℝ,
      ∀ (f : (Fin d → ℂ) → ℂ), Differentiable ℂ f →
        ∀ (z₀ : Fin d → ℂ) (M : ℝ),
          (∀ w : Fin d → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) →
            ‖MvPolynomial.eval w (0 : MvPolynomial (Fin d) ℂ) * f w‖ ≤ M) →
          ‖f z₀‖ ≤ C * M := by
  rintro ⟨C, hC⟩
  have h1 := hC (fun _ ↦ (1 : ℂ)) (differentiable_const 1) 0 0 fun w _ ↦ by simp
  norm_num at h1

/-- **Sharpness counterexample (non-holomorphic `f`)**: dropping holomorphy of `f` falsifies
Malgrange's division inequality for `Q = MvPolynomial.X 0` in every positive dimension `d + 1` and
every `r : ℝ`, as witnessed by the indicator function of `{0}`. -/
theorem not_exists_norm_le_mul_without_differentiable (d : ℕ) (r : ℝ) :
    ¬ ∃ C : ℝ,
      ∀ (f : (Fin (d + 1) → ℂ) → ℂ) (z₀ : Fin (d + 1) → ℂ) (M : ℝ),
        (∀ w : Fin (d + 1) → ℂ, (∀ j, ‖w j - z₀ j‖ ≤ r) →
          ‖MvPolynomial.eval w (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) ℂ) * f w‖ ≤ M) →
        ‖f z₀‖ ≤ C * M := by
  classical
  rintro ⟨C, hC⟩
  let f : (Fin (d + 1) → ℂ) → ℂ := fun w ↦ if w = 0 then 1 else 0
  have h1 := hC f 0 0 fun w _ ↦ by by_cases hw : w = 0 <;> simp [f, hw]
  simp [f] at h1
  norm_num at h1

/-- **Sharpness counterexample to polynomial-multiplication injectivity without holomorphy**:
in every positive dimension `d + 1`, the nonzero polynomial `Q = X 0` annihilates the nonzero
indicator function `1_{w = 0}` everywhere on `Fin (d + 1) → ℂ`. -/
theorem exists_mvPolynomial_eval_mul_eq_zero_and_ne_zero (d : ℕ) :
    ∃ (Q : MvPolynomial (Fin (d + 1)) ℂ) (f : (Fin (d + 1) → ℂ) → ℂ),
      Q ≠ 0 ∧ (∀ w, MvPolynomial.eval w Q * f w = 0) ∧ f ≠ 0 := by
  classical
  refine ⟨MvPolynomial.X 0, fun w ↦ if w = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin (d + 1) ↦ (1 : ℂ))) h0
    simp at hev
  · intro w; by_cases hw : w = 0 <;> simp [hw]
  · intro hf; have h0 := congrFun hf 0; simp at h0

end NonVacuityAndSharpness

end Complex
