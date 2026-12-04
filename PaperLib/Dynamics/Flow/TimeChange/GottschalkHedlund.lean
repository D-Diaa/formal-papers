module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Difference Recurrences and the Hilbert-Space Gottschalk–Hedlund Theorem

This module develops two functional-analytic tools for quantitative ergodic theory and flow
cohomology:
1. **Discrete linear difference recurrences**: exact variation-of-constants formula for
   $x_{l + 1} = A(x_l) + R_l$ on any module, scalar upper and lower norm-recurrence bounds for
   $\|x_{l + 1} - \lambda x_l\| \le r_l$, and geometric-series decay estimates for exponentially
   damped remainders.
2. **Hilbert-space unitary Gottschalk–Hedlund theorem**: for a strongly continuous one-parameter
   isometric linear group $U : \mathbb{R} \to H \to_{\ell i} H$ on a real Hilbert space $H$, a
   continuous orbit $t \mapsto U_t g$ has equibounded cocycle integrals
   $C_g(T) = \int_0^T U_t g\,\mathrm{d}t$ for $T \ge 0$ if and only if $g$ is a Hilbert
   coboundary ($C_g(T) = U_T f - f$ for some $f \in H$), equivalently
   $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t = 0} U_t f = g$, proved via Cesàro averages,
   weak-$*$ Banach–Alaoglu compactness, and Fréchet–Riesz duality; together with the
   unboundedness contrapositive when a $U$-invariant functional does not vanish on $g$.

## Main declarations

- `PaperLib.Dynamics.linearRecurrenceSol`, `PaperLib.Dynamics.linearRecurrenceSol_def`,
  `PaperLib.Dynamics.linearRecurrenceSol_zero`, `PaperLib.Dynamics.linearRecurrenceSol_succ`,
  `PaperLib.Dynamics.eq_linearRecurrenceSol_of_forall_succ`: exact solution
  $x_l = A^l(x_0) + \sum_{j = 0}^{l - 1} A^{l - 1 - j}(R_j)$ of $x_{l + 1} = A(x_l) + R_l$.
- `PaperLib.Dynamics.scalarRecurrenceSol`, `PaperLib.Dynamics.scalarRecurrenceSol_def`,
  `PaperLib.Dynamics.scalarRecurrenceSol_zero`, `PaperLib.Dynamics.scalarRecurrenceSol_succ`,
  `PaperLib.Dynamics.norm_le_scalarRecurrenceSol_of_forall_norm_sub_le`,
  `PaperLib.Dynamics.norm_ge_sub_scalarRecurrenceSol_of_forall_norm_sub_le`: scalar recurrence upper
  and lower bounds for approximate linear recurrences $\|x_{l + 1} - \lambda x_l\| \le r_l$.
- `PaperLib.Dynamics.IsHilbertFlowGroup`, `PaperLib.Dynamics.isHilbertFlowGroup_def`,
  `PaperLib.Dynamics.isHilbertFlowGroup_iff`, `PaperLib.Dynamics.IsHilbertCoboundary`,
  `PaperLib.Dynamics.isHilbertCoboundary_def`, `PaperLib.Dynamics.isHilbertCoboundary_iff`,
  `PaperLib.Dynamics.exists_nontrivial_isHilbertFlowGroup`,
  `PaperLib.Dynamics.exists_nontrivial_not_isHilbertFlowGroup`,
  `PaperLib.Dynamics.exists_nontrivial_isHilbertCoboundary`,
  `PaperLib.Dynamics.exists_nontrivial_not_isHilbertCoboundary`: strongly continuous isometric flow
  groups, Hilbert coboundaries, and nontrivial witnesses.
- `PaperLib.Dynamics.hilbertCocycle`, `PaperLib.Dynamics.hilbertCocycle_def`,
  `PaperLib.Dynamics.hilbertCocycle_zero`, `PaperLib.Dynamics.hilbertCocycle_add`,
  `PaperLib.Dynamics.hilbertCocycleCesaro`, `PaperLib.Dynamics.hilbertCocycleCesaro_def`:
  continuous-time cocycle integrals and Cesàro averages.
- `PaperLib.Dynamics.isHilbertCoboundary_iff_exists_norm_le`,
  `PaperLib.Dynamics.exists_hasDerivAt_zero_iff_exists_norm_hilbertCocycle_le`,
  `PaperLib.Dynamics.forall_exists_gt_norm_hilbertCocycle_of_not_isHilbertCoboundary`,
  `PaperLib.Dynamics.forall_exists_gt_norm_hilbertCocycle_of_invariant_ne_zero`: the Hilbert-space
  Gottschalk–Hedlund theorem and its unboundedness contrapositives.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace PaperLib.Dynamics

section LinearDifferenceRecurrence

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Exact variation-of-constants formula
$A^l(x_0) + \sum_{j = 0}^{l - 1} A^{l - 1 - j}(R_j)$ for the discrete linear difference equation
$x_{l + 1} = A(x_l) + R_l$. -/
def linearRecurrenceSol (A : V →ₗ[R] V) (x₀ : V) (rem : ℕ → V) (l : ℕ) : V :=
  (A ^ l) x₀ + ∑ j ∈ Finset.range l, (A ^ (l - 1 - j)) (rem j)

/-- Definitional equality for `PaperLib.Dynamics.linearRecurrenceSol`. -/
lemma linearRecurrenceSol_def (A : V →ₗ[R] V) (x₀ : V) (rem : ℕ → V) (l : ℕ) :
    linearRecurrenceSol A x₀ rem l =
      (A ^ l) x₀ + ∑ j ∈ Finset.range l, (A ^ (l - 1 - j)) (rem j) := by
  rfl

@[simp, grind =]
lemma linearRecurrenceSol_zero (A : V →ₗ[R] V) (x₀ : V) (rem : ℕ → V) :
    linearRecurrenceSol A x₀ rem 0 = x₀ := by
  simp [linearRecurrenceSol_def]

@[simp]
lemma linearRecurrenceSol_succ (A : V →ₗ[R] V) (x₀ : V) (rem : ℕ → V) (l : ℕ) :
    linearRecurrenceSol A x₀ rem (l + 1) = A (linearRecurrenceSol A x₀ rem l) + rem l := by
  rw [linearRecurrenceSol_def, linearRecurrenceSol_def, Finset.sum_range_succ, map_add,
    map_sum, add_assoc]
  congr 1
  · rw [pow_succ', mul_apply_eq_comp]
  · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < l := Finset.mem_range.1 hj
    have hsub : l - j = (l - 1 - j) + 1 := by omega
    rw [hsub, pow_succ', mul_apply_eq_comp]

/-- Solution of a linear difference equation: if $x_{l + 1} = A(x_l) + R_l$ for all
$l \in \mathbb{N}$, then $x_l = A^l(x_0) + \sum_{j = 0}^{l - 1} A^{l - 1 - j}(R_j)$. -/
theorem eq_linearRecurrenceSol_of_forall_succ (A : V →ₗ[R] V) {x rem : ℕ → V}
    (hrec : ∀ l : ℕ, x (l + 1) = A (x l) + rem l) (l : ℕ) :
    x l = linearRecurrenceSol A (x 0) rem l := by
  induction l with
  | zero => simp
  | succ l ih => rw [hrec l, ih, linearRecurrenceSol_succ]

end LinearDifferenceRecurrence

section ScalarRecurrenceBounds

/-- Scalar recurrence solution $\lambda^l a_0 + \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j$
for $a_{l + 1} = \lambda a_l + r_l$. -/
def scalarRecurrenceSol (lam a₀ : ℝ) (r : ℕ → ℝ) (l : ℕ) : ℝ :=
  lam ^ l * a₀ + ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * r j

/-- Definitional equality for `PaperLib.Dynamics.scalarRecurrenceSol`. -/
lemma scalarRecurrenceSol_def (lam a₀ : ℝ) (r : ℕ → ℝ) (l : ℕ) :
    scalarRecurrenceSol lam a₀ r l =
      lam ^ l * a₀ + ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * r j := by
  rfl

@[simp, grind =]
lemma scalarRecurrenceSol_zero (lam a₀ : ℝ) (r : ℕ → ℝ) :
    scalarRecurrenceSol lam a₀ r 0 = a₀ := by
  simp [scalarRecurrenceSol_def]

@[simp]
lemma scalarRecurrenceSol_succ (lam a₀ : ℝ) (r : ℕ → ℝ) (l : ℕ) :
    scalarRecurrenceSol lam a₀ r (l + 1) = lam * scalarRecurrenceSol lam a₀ r l + r l := by
  rw [scalarRecurrenceSol_def, scalarRecurrenceSol_def, Finset.sum_range_succ, mul_add,
    Finset.mul_sum, add_assoc]
  congr 1
  · rw [pow_succ']; ring
  · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < l := Finset.mem_range.1 hj
    have hsub : l - j = (l - 1 - j) + 1 := by omega
    rw [hsub, pow_succ']; ring

/-- Exact scalar recurrence identity: if $a_{l + 1} = \lambda a_l + r_l$ for all $l$, then
$a_l = \lambda^l a_0 + \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j$. -/
theorem eq_scalarRecurrenceSol_of_forall_succ {lam : ℝ} {a r : ℕ → ℝ}
    (hrec : ∀ l : ℕ, a (l + 1) = lam * a l + r l) (l : ℕ) :
    a l = scalarRecurrenceSol lam (a 0) r l := by
  induction l with
  | zero => simp
  | succ l ih => rw [hrec l, ih, scalarRecurrenceSol_succ]

/-- Upper recurrence inequality: if $\lambda \ge 0$ and $a_{l + 1} \le \lambda a_l + r_l$ for all
$l$, then $a_l \le \lambda^l a_0 + \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j$. -/
theorem le_scalarRecurrenceSol_of_forall_succ_le {lam : ℝ} (hlam : 0 ≤ lam) {a r : ℕ → ℝ}
    (hrec : ∀ l : ℕ, a (l + 1) ≤ lam * a l + r l) (l : ℕ) :
    a l ≤ scalarRecurrenceSol lam (a 0) r l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [scalarRecurrenceSol_succ]
    exact (hrec l).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hlam) _)

/-- Lower recurrence inequality: if $\lambda \ge 0$ and $\lambda a_l - r_l \le a_{l + 1}$ for all
$l$, then $\lambda^l a_0 - \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j \le a_l$. -/
theorem ge_sub_scalarRecurrenceSol_of_forall_succ_ge {lam : ℝ} (hlam : 0 ≤ lam) {a r : ℕ → ℝ}
    (hrec : ∀ l : ℕ, lam * a l - r l ≤ a (l + 1)) (l : ℕ) :
    lam ^ l * a 0 - ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * r j ≤ a l := by
  have hle := le_scalarRecurrenceSol_of_forall_succ_le hlam (a := fun k ↦ -a k) (r := r)
    (fun k ↦ by linarith [hrec k]) l
  rw [scalarRecurrenceSol_def] at hle
  linarith

/-- Normed-space upper recurrence bound: if $\lambda \ge 0$ and
$\|x_{l + 1} - \lambda x_l\| \le r_l$ for all $l$, then
$\|x_l\| \le \lambda^l \|x_0\| + \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j$. -/
theorem norm_le_scalarRecurrenceSol_of_forall_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ → E} {r : ℕ → ℝ}
    (hrec : ∀ l : ℕ, ‖x (l + 1) - lam • x l‖ ≤ r l) (l : ℕ) :
    ‖x l‖ ≤ scalarRecurrenceSol lam ‖x 0‖ r l := by
  refine le_scalarRecurrenceSol_of_forall_succ_le hlam (a := fun k ↦ ‖x k‖) (r := r) (fun k ↦ ?_) l
  calc ‖x (k + 1)‖ = ‖lam • x k + (x (k + 1) - lam • x k)‖ := by rw [add_sub_cancel]
    _ ≤ ‖lam • x k‖ + ‖x (k + 1) - lam • x k‖ := norm_add_le _ _
    _ = lam * ‖x k‖ + ‖x (k + 1) - lam • x k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
    _ ≤ lam * ‖x k‖ + r k := add_le_add_right (hrec k) _

/-- Normed-space lower recurrence bound: if $\lambda \ge 0$ and
$\|x_{l + 1} - \lambda x_l\| \le r_l$ for all $l$, then
$\lambda^l \|x_0\| - \sum_{j = 0}^{l - 1} \lambda^{l - 1 - j} r_j \le \|x_l\|$. -/
theorem norm_ge_sub_scalarRecurrenceSol_of_forall_norm_sub_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ → E}
    {r : ℕ → ℝ} (hrec : ∀ l : ℕ, ‖x (l + 1) - lam • x l‖ ≤ r l) (l : ℕ) :
    lam ^ l * ‖x 0‖ - ∑ j ∈ Finset.range l, lam ^ (l - 1 - j) * r j ≤ ‖x l‖ := by
  refine ge_sub_scalarRecurrenceSol_of_forall_succ_ge hlam (a := fun k ↦ ‖x k‖) (r := r)
    (fun k ↦ ?_) l
  have htri : lam * ‖x k‖ ≤ ‖x (k + 1)‖ + r k := by
    calc lam * ‖x k‖ = ‖lam • x k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
      _ = ‖x (k + 1) - (x (k + 1) - lam • x k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x (k + 1)‖ + ‖x (k + 1) - lam • x k‖ := norm_sub_le _ _
      _ ≤ ‖x (k + 1)‖ + r k := add_le_add_right (hrec k) _
  linarith

/-- Geometric sum bound for exponentially decaying remainders: if $0 \le q < 1$, then
$\sum_{j = 0}^{l - 1} q^j \le (1 - q)^{-1}$. -/
theorem sum_range_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (l : ℕ) :
    ∑ j ∈ Finset.range l, q ^ j ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq (ne_of_lt hq1)]
  rw [show (q ^ l - 1) / (q - 1) = (1 - q ^ l) / (1 - q) by
    field_simp [sub_ne_zero.mpr (ne_of_lt hq1), sub_ne_zero.mpr (ne_of_gt hq1)]; ring]
  rw [div_eq_mul_inv]
  calc (1 - q ^ l) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq0 l]) (inv_nonneg.mpr h1q.le)
    _ = (1 - q)⁻¹ := one_mul _

end ScalarRecurrenceBounds

section HilbertGottschalkHedlund

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A strongly continuous one-parameter isometric linear group $U : \mathbb{R} \to H \to_{\ell i} H$
on a real inner product space $H$: $U_0 = \mathrm{id}$, $U_{s + t} = U_s \circ U_t$, and
$t \mapsto U_t f$ is continuous for every $f \in H$. -/
def IsHilbertFlowGroup (U : ℝ → H →ₗᵢ[ℝ] H) : Prop :=
  (∀ f : H, U 0 f = f) ∧
  (∀ (s t : ℝ) (f : H), U (s + t) f = U s (U t f)) ∧
  (∀ f : H, Continuous fun t : ℝ ↦ U t f)

/-- Definitional equality for `PaperLib.Dynamics.IsHilbertFlowGroup`. -/
lemma isHilbertFlowGroup_def (U : ℝ → H →ₗᵢ[ℝ] H) :
    IsHilbertFlowGroup U =
      ((∀ f : H, U 0 f = f) ∧
        (∀ (s t : ℝ) (f : H), U (s + t) f = U s (U t f)) ∧
        (∀ f : H, Continuous fun t : ℝ ↦ U t f)) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsHilbertFlowGroup`. -/
lemma isHilbertFlowGroup_iff {U : ℝ → H →ₗᵢ[ℝ] H} :
    IsHilbertFlowGroup U ↔
      (∀ f : H, U 0 f = f) ∧
      (∀ (s t : ℝ) (f : H), U (s + t) f = U s (U t f)) ∧
      (∀ f : H, Continuous fun t : ℝ ↦ U t f) := by
  rfl

lemma IsHilbertFlowGroup.map_zero {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U) (f : H) :
    U 0 f = f :=
  hU.1 f

lemma IsHilbertFlowGroup.map_add {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (s t : ℝ) (f : H) : U (s + t) f = U s (U t f) :=
  hU.2.1 s t f

lemma IsHilbertFlowGroup.continuous_orbit {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (f : H) : Continuous fun t : ℝ ↦ U t f :=
  hU.2.2 f

lemma IsHilbertFlowGroup.map_neg_cancel_left {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (t : ℝ) (f : H) : U (-t) (U t f) = f := by
  rw [← hU.map_add, neg_add_cancel, hU.map_zero]

lemma IsHilbertFlowGroup.map_neg_cancel_right {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (t : ℝ) (f : H) : U t (U (-t) f) = f := by
  rw [← hU.map_add, add_neg_cancel, hU.map_zero]

/-- Adjoint identity for an isometric group:
$\langle U_t f, h \rangle = \langle f, U_{-t} h \rangle$. -/
theorem IsHilbertFlowGroup.inner_map_left {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (t : ℝ) (f h : H) : ⟪U t f, h⟫ = ⟪f, U (-t) h⟫ := by
  have h1 := (U (-t)).inner_map_map (U t f) h
  rw [hU.map_neg_cancel_left] at h1
  exact h1.symm

/-- Continuous-time Hilbert cocycle $C_g(T) = \int_0^T U_t g\,\mathrm{d}t$. -/
noncomputable def hilbertCocycle (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) (T : ℝ) : H :=
  ∫ t in (0 : ℝ)..T, U t g

/-- Definitional equality for `PaperLib.Dynamics.hilbertCocycle`. -/
lemma hilbertCocycle_def (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) (T : ℝ) :
    hilbertCocycle U g T = ∫ t in (0 : ℝ)..T, U t g := by
  rfl

@[simp, grind =]
lemma hilbertCocycle_zero (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) :
    hilbertCocycle U g 0 = 0 := by
  simp [hilbertCocycle_def]

/-- Additive cocycle identity in a complete Hilbert space:
$C_g(s + t) = C_g(s) + U_s(C_g(t))$. -/
theorem hilbertCocycle_add [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U)
    (g : H) (s t : ℝ) :
    hilbertCocycle U g (s + t) = hilbertCocycle U g s + U s (hilbertCocycle U g t) := by
  rw [hilbertCocycle_def, hilbertCocycle_def, hilbertCocycle_def]
  have hc := hU.continuous_orbit g
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s (s + t))]
  congr 1
  have hshift : ∫ u in s..(s + t), U u g = ∫ u in (0 : ℝ)..t, U (u + s) g := by
    have h := intervalIntegral.integral_comp_add_right (fun u ↦ U u g) s (a := (0 : ℝ)) (b := t)
    simpa [zero_add, add_comm] using h.symm
  rw [hshift]
  have heq : ∫ u in (0 : ℝ)..t, U (u + s) g =
      ∫ u in (0 : ℝ)..t, (U s).toContinuousLinearMap (U u g) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, add_comm u s, hU.map_add]
  rw [heq]
  exact (U s).toContinuousLinearMap.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 t)

/-- Predicate that $g \in H$ is a Hilbert coboundary for $U$: there exists $f \in H$ such that
$\int_0^T U_t g\,\mathrm{d}t = U_T f - f$ for all $T \in \mathbb{R}$. -/
def IsHilbertCoboundary (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) : Prop :=
  ∃ f : H, ∀ T : ℝ, hilbertCocycle U g T = U T f - f

/-- Definitional equality for `PaperLib.Dynamics.IsHilbertCoboundary`. -/
lemma isHilbertCoboundary_def (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) :
    IsHilbertCoboundary U g = ∃ f : H, ∀ T : ℝ, hilbertCocycle U g T = U T f - f := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsHilbertCoboundary`. -/
lemma isHilbertCoboundary_iff {U : ℝ → H →ₗᵢ[ℝ] H} {g : H} :
    IsHilbertCoboundary U g ↔ ∃ f : H, ∀ T : ℝ, hilbertCocycle U g T = U T f - f := by
  rfl

/-- Forward direction of Gottschalk–Hedlund: if $C_g(T) = U_T f - f$, then
$\|C_g(T)\| \le 2 \|f\|$ for every $T \in \mathbb{R}$. -/
theorem norm_hilbertCocycle_le_two_mul_of_coboundary {U : ℝ → H →ₗᵢ[ℝ] H} {g f : H}
    (hf : ∀ T : ℝ, hilbertCocycle U g T = U T f - f) (T : ℝ) :
    ‖hilbertCocycle U g T‖ ≤ 2 * ‖f‖ := by
  rw [hf T]
  calc ‖U T f - f‖ ≤ ‖U T f‖ + ‖f‖ := norm_sub_le _ _
    _ = ‖f‖ + ‖f‖ := by rw [(U T).norm_map]
    _ = 2 * ‖f‖ := by ring

/-- Cesàro average of the Hilbert cocycle:
$f_T = -\frac{1}{T} \int_0^T C_g(t)\,\mathrm{d}t$. -/
noncomputable def hilbertCocycleCesaro (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) (T : ℝ) : H :=
  -(T⁻¹) • ∫ t in (0 : ℝ)..T, hilbertCocycle U g t

/-- Definitional equality for `PaperLib.Dynamics.hilbertCocycleCesaro`. -/
lemma hilbertCocycleCesaro_def (U : ℝ → H →ₗᵢ[ℝ] H) (g : H) (T : ℝ) :
    hilbertCocycleCesaro U g T = -(T⁻¹) • ∫ t in (0 : ℝ)..T, hilbertCocycle U g t := by
  rfl

/-- Continuity of $t \mapsto C_g(t)$. -/
theorem continuous_hilbertCocycle [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H}
    (hU : IsHilbertFlowGroup U) (g : H) : Continuous (hilbertCocycle U g) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hc := hU.continuous_orbit g
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).continuousAt

/-- Equiboundedness of the Cesàro averages: if $\|C_g(t)\| \le M$ for all $t \ge 0$, then
$\|f_T\| \le M$ for all $T > 0$. -/
theorem norm_hilbertCocycleCesaro_le {U : ℝ → H →ₗᵢ[ℝ] H}
    {g : H} {M : ℝ} (hbd : ∀ t : ℝ, 0 ≤ t → ‖hilbertCocycle U g t‖ ≤ M) {T : ℝ} (hT : 0 < T) :
    ‖hilbertCocycleCesaro U g T‖ ≤ M := by
  rw [hilbertCocycleCesaro_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hT)]
  have hint_le : ‖∫ t in (0 : ℝ)..T, hilbertCocycle U g t‖ ≤ M * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht
      exact hbd t ht.1.le
  rw [sub_zero, abs_of_pos hT] at hint_le
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, hilbertCocycle U g t‖
      ≤ T⁻¹ * (M * T) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)
    _ = M := by field_simp [hT.ne']

/-- Approximate coboundary identity for Cesàro averages: if $\|C_g(t)\| \le M$ for all $t \ge 0$,
then for every $s \ge 0$ and $T > 0$,
$\|(U_s f_T - f_T) - C_g(s)\| \le \frac{2 M s}{T}$. -/
theorem norm_sub_hilbertCocycleCesaro_le [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H}
    (hU : IsHilbertFlowGroup U) {g : H} {M : ℝ}
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖hilbertCocycle U g t‖ ≤ M) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    ‖(U s (hilbertCocycleCesaro U g T) - hilbertCocycleCesaro U g T) - hilbertCocycle U g s‖ ≤
      2 * M * s / T := by
  have hc := continuous_hilbertCocycle hU g
  -- Compute `U s f_T - f_T - C_g(s) = T⁻¹ • (∫_0^s C_g(t) dt - ∫_T^{s + T} C_g(t) dt)`.
  have hUs : U s (hilbertCocycleCesaro U g T) =
      -(T⁻¹) • ∫ t in (0 : ℝ)..T, U s (hilbertCocycle U g t) := by
    rw [hilbertCocycleCesaro_def, map_smul]
    congr 1
    exact ((U s).toContinuousLinearMap.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) 0 T)).symm
  have hcoc_eq : ∫ t in (0 : ℝ)..T, U s (hilbertCocycle U g t) =
      (∫ t in (0 : ℝ)..T, hilbertCocycle U g (s + t)) - T • hilbertCocycle U g s := by
    have hfun : (fun t ↦ U s (hilbertCocycle U g t)) =
        fun t ↦ hilbertCocycle U g (s + t) - hilbertCocycle U g s := by
      ext t
      rw [hilbertCocycle_add hU g s t]
      abel
    have hc_shift : Continuous fun t : ℝ ↦ hilbertCocycle U g (s + t) :=
      hc.comp (continuous_const.add continuous_id)
    rw [hfun, intervalIntegral.integral_sub (hc_shift.intervalIntegrable 0 T)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
  have hshift : ∫ t in (0 : ℝ)..T, hilbertCocycle U g (s + t) =
      ∫ u in s..(s + T), hilbertCocycle U g u := by
    rw [intervalIntegral.integral_comp_add_left (hilbertCocycle U g) s (a := (0 : ℝ)) (b := T),
      add_zero]
  have hdiff : (∫ t in (0 : ℝ)..T, hilbertCocycle U g t) -
      ∫ u in s..(s + T), hilbertCocycle U g u =
      (∫ u in (0 : ℝ)..s, hilbertCocycle U g u) - ∫ u in T..(s + T), hilbertCocycle U g u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (s + T))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 T) (hc.intervalIntegrable (μ := volume) T (s + T))
    -- Both equal `∫_0^{s+T} C_g(u) du`!
    have h3 : (∫ u in (0 : ℝ)..s, hilbertCocycle U g u) + ∫ u in s..(s + T), hilbertCocycle U g u =
        (∫ u in (0 : ℝ)..T, hilbertCocycle U g u) + ∫ u in T..(s + T), hilbertCocycle U g u :=
      h1.trans h2.symm
    exact eq_sub_of_add_eq (by
      calc (∫ t in (0 : ℝ)..T, hilbertCocycle U g t) - (∫ u in s..(s + T), hilbertCocycle U g u) +
            ∫ u in T..(s + T), hilbertCocycle U g u
          = ((∫ t in (0 : ℝ)..T, hilbertCocycle U g t) + ∫ u in T..(s + T), hilbertCocycle U g u) -
              ∫ u in s..(s + T), hilbertCocycle U g u := by abel
        _ = ((∫ u in (0 : ℝ)..s, hilbertCocycle U g u) + ∫ u in s..(s + T), hilbertCocycle U g u) -
              ∫ u in s..(s + T), hilbertCocycle U g u := by rw [← h3]
        _ = ∫ u in (0 : ℝ)..s, hilbertCocycle U g u := add_sub_cancel_right _ _)
  have hid : (U s (hilbertCocycleCesaro U g T) - hilbertCocycleCesaro U g T) -
      hilbertCocycle U g s =
      T⁻¹ • ((∫ u in (0 : ℝ)..s, hilbertCocycle U g u) -
        ∫ u in T..(s + T), hilbertCocycle U g u) := by
    rw [hUs, hcoc_eq, hshift, hilbertCocycleCesaro_def, smul_sub, smul_smul,
      neg_mul, inv_mul_cancel₀ hT.ne', neg_one_smul, sub_neg_eq_add]
    rw [← hdiff]
    simp only [neg_smul, smul_sub]
    abel
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hb1 : ‖∫ u in (0 : ℝ)..s, hilbertCocycle U g u‖ ≤ M * s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := hilbertCocycle U g) (C := M) fun u hu ↦ by
        rw [Set.uIoc_of_le hs] at hu
        exact hbd u hu.1.le
    rwa [sub_zero, abs_of_nonneg hs] at h
  have hb2 : ‖∫ u in T..(s + T), hilbertCocycle U g u‖ ≤ M * s := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := s + T)
      (f := hilbertCocycle U g) (C := M) fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith : T ≤ s + T)] at hu
        exact hbd u (le_trans hT.le hu.1.le)
    rwa [add_sub_cancel_right, abs_of_nonneg hs] at h
  calc T⁻¹ * ‖(∫ u in (0 : ℝ)..s, hilbertCocycle U g u) -
        ∫ u in T..(s + T), hilbertCocycle U g u‖
      ≤ T⁻¹ * (‖∫ u in (0 : ℝ)..s, hilbertCocycle U g u‖ +
        ‖∫ u in T..(s + T), hilbertCocycle U g u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hT.le)
    _ ≤ T⁻¹ * (M * s + M * s) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (inv_nonneg.mpr hT.le)
    _ = 2 * M * s / T := by ring

/-- **Hilbert-space Gottschalk–Hedlund theorem** (sufficiency): if $U$ is a strongly continuous
one-parameter isometric group on a real Hilbert space $H$ and the cocycle integrals
$C_g(t) = \int_0^t U_u g\,\mathrm{d}u$ are equibounded for $t \ge 0$, then $g$ is a Hilbert
coboundary: there exists $f \in H$ with $C_g(T) = U_T f - f$ for all $T \in \mathbb{R}$. -/
theorem isHilbertCoboundary_of_forall_norm_le [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H}
    (hU : IsHilbertFlowGroup U) {g : H} {M : ℝ}
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖hilbertCocycle U g t‖ ≤ M) :
    IsHilbertCoboundary U g := by
  -- Map the Cesàro sequence `n ↦ f_{n + 1}` into the closed ball of radius `M` in `WeakDual ℝ H`
  -- via Fréchet–Riesz duality `toDual ℝ H`, extract a weak-* cluster point by Banach–Alaoglu.
  let φn : ℕ → WeakDual ℝ H := fun n ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (hilbertCocycleCesaro U g (n + 1)))
  have hmem : ∀ n : ℕ,
      φn n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, φn]
    have hnorm : ‖(InnerProductSpace.toDual ℝ H) (hilbertCocycleCesaro U g (n + 1))‖ =
        ‖hilbertCocycleCesaro U g (n + 1)‖ := (InnerProductSpace.toDual ℝ H).norm_map _
    exact hnorm.le.trans (norm_hilbertCocycleCesaro_le hbd (by positivity))
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) M
  obtain ⟨L, -, hL_cl⟩ := hcomp.exists_clusterPt (f := Filter.map φn atTop)
    (Filter.le_principal_iff.2 (Filter.eventually_map.2 (Filter.Eventually.of_forall hmem)))
  let f : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual L)
  have hinner_f : ∀ h : H, ⟪f, h⟫ = L h := fun h ↦
    InnerProductSpace.toDual_symm_apply
  -- First prove `C_g(s) = U_s f - f` for all `s ≥ 0` by pairing with arbitrary `h : H`.
  have hnonneg : ∀ s : ℝ, 0 ≤ s → hilbertCocycle U g s = U s f - f := by
    intro s hs
    apply ext_inner_right ℝ
    intro h
    -- Show `⟪U s f - f - C_g(s), h⟫ = 0` via the cluster point `L` of `φn`.
    have hlim : Tendsto (fun n : ℕ ↦ ⟪(U s (hilbertCocycleCesaro U g (n + 1)) -
        hilbertCocycleCesaro U g (n + 1)) - hilbertCocycle U g s, h⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ (2 * M * s / ((n + 1 : ℕ) : ℝ)) * ‖h‖)
        (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        calc |⟪(U s (hilbertCocycleCesaro U g (n + 1)) - hilbertCocycleCesaro U g (n + 1)) -
              hilbertCocycle U g s, h⟫|
            ≤ ‖(U s (hilbertCocycleCesaro U g (n + 1)) - hilbertCocycleCesaro U g (n + 1)) -
              hilbertCocycle U g s‖ * ‖h‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * M * s / ((n + 1 : ℕ) : ℝ)) * ‖h‖ := by
              have hb := norm_sub_hilbertCocycleCesaro_le hU hbd hs
                (by positivity : (0 : ℝ) < (n + 1 : ℕ))
              exact mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, Nat.cast_one] using hb)
                (norm_nonneg h)
      · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hmul : Tendsto (fun n : ℕ ↦ (2 * M * s * (1 / ((n + 1 : ℕ) : ℝ))) * ‖h‖)
            atTop (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using (hinv.const_mul (2 * M * s)).mul_const ‖h‖
        refine hmul.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
        ring
    -- Express the inner product as a continuous function of `φn n` in `WeakDual ℝ H`:
    -- `⟪U_s f_n - f_n - C_g(s), h⟫ = (φn n)(U_{-s} h) - (φn n)(h) - ⟪C_g(s), h⟫`.
    let Ψ : WeakDual ℝ H → ℝ := fun w ↦ w (U (-s) h) - w h - ⟪hilbertCocycle U g s, h⟫
    have hΨ_cont : Continuous Ψ :=
      ((WeakDual.eval_continuous (U (-s) h)).sub (WeakDual.eval_continuous h)).sub continuous_const
    have hΨ_eq : ∀ n : ℕ, Ψ (φn n) =
        ⟪(U s (hilbertCocycleCesaro U g (n + 1)) - hilbertCocycleCesaro U g (n + 1)) -
          hilbertCocycle U g s, h⟫ := by
      intro n
      simp only [Ψ, φn, StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply,
        inner_sub_left, hU.inner_map_left]
    have hcl_val : ClusterPt (Ψ L) (Filter.map (fun n ↦ Ψ (φn n)) atTop) := by
      have hmap : Filter.map (fun n ↦ Ψ (φn n)) atTop = Filter.map Ψ (Filter.map φn atTop) :=
        (Filter.map_map (m := φn) (m' := Ψ)).symm
      rw [hmap]
      exact hL_cl.map hΨ_cont.continuousAt tendsto_map
    have hΨ_tend : Tendsto (fun n ↦ Ψ (φn n)) atTop (𝓝 0) := by
      simpa only [hΨ_eq] using hlim
    have hΨL_zero : Ψ L = 0 := by
      have hne : (𝓝 (Ψ L) ⊓ 𝓝 (0 : ℝ)).NeBot := hcl_val.mono hΨ_tend
      exact eq_of_nhds_neBot hne
    have hinner_eq : ⟪U s f - f, h⟫ = L (U (-s) h) - L h := by
      rw [inner_sub_left, hU.inner_map_left, hinner_f, hinner_f]
    dsimp only [Ψ] at hΨL_zero
    linarith
  -- Extend from `s ≥ 0` to all `T ∈ ℝ` using the cocycle identity `C_g(T) + U_T C_g(-T) = 0`.
  refine ⟨f, fun T ↦ ?_⟩
  rcases le_total 0 T with hT | hT
  · exact hnonneg T hT
  · have hadd := hilbertCocycle_add hU g T (-T)
    rw [add_neg_cancel, hilbertCocycle_zero, hnonneg (-T) (neg_nonneg.mpr hT),
      map_sub, hU.map_neg_cancel_right] at hadd
    exact eq_of_sub_eq_zero (by
      have h1 : hilbertCocycle U g T - (U T f - f) = hilbertCocycle U g T + (f - U T f) := by abel
      rw [h1, ← hadd])

/-- **Hilbert-space Gottschalk–Hedlund equivalence**: for a strongly continuous isometric group
$U$ on a real Hilbert space $H$, $g$ is a Hilbert coboundary if and only if
$\{\|C_g(t)\| : t \ge 0\}$ is bounded. -/
theorem isHilbertCoboundary_iff_exists_norm_le [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H}
    (hU : IsHilbertFlowGroup U) (g : H) :
    IsHilbertCoboundary U g ↔ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖hilbertCocycle U g t‖ ≤ M := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨2 * ‖f‖, fun t _ ↦ norm_hilbertCocycle_le_two_mul_of_coboundary hf t⟩
  · rintro ⟨M, hbd⟩
    exact isHilbertCoboundary_of_forall_norm_le hU hbd

/-- Generator equivalence: for a strongly continuous isometric group $U$ on a real Hilbert space
$H$, $f$ satisfies $C_g(T) = U_T f - f$ for all $T$ if and only if
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t = 0} U_t f = g$. -/
theorem forall_hilbertCocycle_eq_sub_iff_hasDerivAt_zero [CompleteSpace H] {U : ℝ → H →ₗᵢ[ℝ] H}
    (hU : IsHilbertFlowGroup U) {f g : H} :
    (∀ T : ℝ, hilbertCocycle U g T = U T f - f) ↔ HasDerivAt (fun t : ℝ ↦ U t f) g 0 := by
  constructor
  · intro hcoc
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      ((hU.continuous_orbit g).intervalIntegrable 0 0)
      ((hU.continuous_orbit g).stronglyMeasurableAtFilter volume (𝓝 0))
      (hU.continuous_orbit g).continuousAt
    rw [hU.map_zero] at hderiv
    have heq : (fun t : ℝ ↦ U t f) = fun t : ℝ ↦ hilbertCocycle U g t + f := by
      ext t
      rw [hcoc t, sub_add_cancel]
    rw [heq]
    simpa [hilbertCocycle_def] using hderiv.add_const f
  · intro hderiv T
    have hshift : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ U t f) (U s g) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ ↦ U s (U t f)) (U s g) 0 :=
        (U s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hderiv
      have hsub : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have h2 : HasDerivAt (fun t : ℝ ↦ U s (U (t - s) f)) (U s g) s := by
        have hcomp := HasDerivAt.scomp (h := fun t : ℝ ↦ t - s) s
          (by simpa [sub_self] using h1) hsub
        simpa [Function.comp_def, one_smul] using hcomp
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [← hU.map_add, add_sub_cancel]
    rw [hilbertCocycle_def]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ U t f) (f' := fun t : ℝ ↦ U t g)
      (fun s _ ↦ hshift s) ((hU.continuous_orbit g).intervalIntegrable 0 T)
    simpa [hU.map_zero] using hftc

/-- Generator form of the Hilbert-space Gottschalk–Hedlund theorem: the cohomological generator
equation $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t = 0} U_t f = g$ has a solution
$f \in H$ if and only if $\sup_{t \ge 0} \left\|\int_0^t U_u g\,\mathrm{d}u\right\| < \infty$. -/
theorem exists_hasDerivAt_zero_iff_exists_norm_hilbertCocycle_le [CompleteSpace H]
    {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U) (g : H) :
    (∃ f : H, HasDerivAt (fun t : ℝ ↦ U t f) g 0) ↔
      ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖hilbertCocycle U g t‖ ≤ M := by
  rw [← isHilbertCoboundary_iff_exists_norm_le hU g, isHilbertCoboundary_iff]
  exact exists_congr fun f ↦ (forall_hilbertCocycle_eq_sub_iff_hasDerivAt_zero hU).symm

/-- Unboundedness contrapositive of Gottschalk–Hedlund: if $g \in H$ is not a Hilbert coboundary
for $U$, then for every $M \in \mathbb{R}$ there exists $T > 0$ with
$M < \left\|\int_0^T U_t g\,\mathrm{d}t\right\|$. -/
theorem forall_exists_gt_norm_hilbertCocycle_of_not_isHilbertCoboundary [CompleteSpace H]
    {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U) {g : H}
    (hnot : ¬ IsHilbertCoboundary U g) (M : ℝ) :
    ∃ T > (0 : ℝ), M < ‖hilbertCocycle U g T‖ := by
  rw [isHilbertCoboundary_iff_exists_norm_le hU g] at hnot
  push Not at hnot
  obtain ⟨T, hT_nonneg, hT_gt⟩ := hnot (max M 0)
  have hT_pos : 0 < T := by
    rcases lt_or_eq_of_le hT_nonneg with hlt | rfl
    · exact hlt
    · simp only [hilbertCocycle_zero, norm_zero] at hT_gt
      linarith [le_max_right M 0]
  exact ⟨T, hT_pos, lt_of_le_of_lt (le_max_left M 0) hT_gt⟩

/-- Obstruction via an invariant continuous linear functional: if
$D : H \to_L[\mathbb{R}] \mathbb{R}$ is $U$-invariant ($D(U_t f) = D(f)$ for all $t, f$) and
$D(g) \neq 0$, then $g$ is not a Hilbert coboundary and
$\sup_{T > 0} \left\|\int_0^T U_t g\,\mathrm{d}t\right\| = \infty$. -/
theorem forall_exists_gt_norm_hilbertCocycle_of_invariant_ne_zero [CompleteSpace H]
    {U : ℝ → H →ₗᵢ[ℝ] H} (hU : IsHilbertFlowGroup U) {D : H →L[ℝ] ℝ}
    (hinv : ∀ (t : ℝ) (f : H), D (U t f) = D f) {g : H} (hg : D g ≠ 0) (M : ℝ) :
    ∃ T > (0 : ℝ), M < ‖hilbertCocycle U g T‖ := by
  refine forall_exists_gt_norm_hilbertCocycle_of_not_isHilbertCoboundary hU (fun hcob ↦ ?_) M
  rcases hcob with ⟨f, hf⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ U t f) g 0 :=
    (forall_hilbertCocycle_eq_sub_iff_hasDerivAt_zero hU).1 hf
  have h1 : HasDerivAt (fun t : ℝ ↦ D (U t f)) (D g) 0 :=
    D.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have hconst : (fun t : ℝ ↦ D (U t f)) = fun _ : ℝ ↦ D f := by
    ext t; exact hinv t f
  rw [hconst] at h1
  exact hg (h1.unique (hasDerivAt_const 0 (D f)))

end HilbertGottschalkHedlund

section Witnesses

/-- Nontrivial positive witness for `IsHilbertFlowGroup`: the trivial isometric group on
$\mathbb{R}$. -/
theorem exists_nontrivial_isHilbertFlowGroup :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : Nontrivial H)
      (U : ℝ → H →ₗᵢ[ℝ] H), IsHilbertFlowGroup U :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ ↦ LinearIsometry.id,
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ continuous_const⟩⟩

/-- Nontrivial negative witness for `IsHilbertFlowGroup`: the constant map $t \mapsto -\mathrm{id}$
on $\mathbb{R}$ fails $U_0 = \mathrm{id}$. -/
theorem exists_nontrivial_not_isHilbertFlowGroup :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : Nontrivial H)
      (U : ℝ → H →ₗᵢ[ℝ] H), ¬ IsHilbertFlowGroup U := by
  let negIso : ℝ →ₗᵢ[ℝ] ℝ :=
    { toLinearMap := -LinearMap.id
      norm_map' := fun x ↦ by simp }
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ ↦ negIso, fun h ↦ ?_⟩
  have h1 := h.map_zero (1 : ℝ)
  simp only [negIso, LinearIsometry.coe_mk, LinearMap.neg_apply,
    LinearMap.id_coe, id_eq] at h1
  norm_num at h1

/-- Nontrivial positive witness for `IsHilbertCoboundary`: $0$ is a Hilbert coboundary for the
trivial group on $\mathbb{R}$. -/
theorem exists_nontrivial_isHilbertCoboundary :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : Nontrivial H)
      (U : ℝ → H →ₗᵢ[ℝ] H) (g : H), IsHilbertFlowGroup U ∧ IsHilbertCoboundary U g :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ ↦ LinearIsometry.id, 0,
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ continuous_const⟩,
    ⟨0, fun T ↦ by simp [hilbertCocycle_def]⟩⟩

/-- Nontrivial negative witness for `IsHilbertCoboundary`: $1 \in \mathbb{R}$ is not a Hilbert
coboundary for the trivial group on $\mathbb{R}$. -/
theorem exists_nontrivial_not_isHilbertCoboundary :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : Nontrivial H)
      (U : ℝ → H →ₗᵢ[ℝ] H) (g : H), IsHilbertFlowGroup U ∧ ¬ IsHilbertCoboundary U g := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ ↦ LinearIsometry.id, (1 : ℝ),
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ continuous_const⟩, fun h ↦ ?_⟩
  rcases h with ⟨f, hf⟩
  have h1 := hf 1
  simp [hilbertCocycle_def] at h1

end Witnesses

end PaperLib.Dynamics
