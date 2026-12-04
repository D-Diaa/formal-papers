module

public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric
public import PaperLib.Topology.MetricSpace.MultiplicativeMetric

import Mathlib.Tactic

/-!
# Multiplicative $G_{\mathcal{M}}$-Metric Spaces

This module develops the theory of multiplicative $G_{\mathcal{M}}$-metric spaces introduced by
Nagpal, Kumar, and Garg (2016), under standard Lean axioms.

## Main declarations

- `GMetric.IsMultiplicativeGMetric`: axioms of a multiplicative $G_{\mathcal{M}}$-metric, full
  $S_3$ symmetry, lower bound $1 \le G$, equality-to-$1$ criterion, chain product inequalities
  (`.le_prod_chain`, `.le_prod_chain_add`), and `Real.log`/`Real.exp` bridges to
  `PaperLib.GMetric.IsMustafaSimsGMetric`.
- `GMetric.asymMulGMetric`, `GMetric.not_isMultiplicativeGMetric_const_one`: witnesses.
- `GMetric.closedMulGBall`: closed multiplicative $G_{\mathcal{M}}$-balls and basic properties.
- `GMetric.mulGMetricOfMulMetric`, `GMetric.mulGMetricOfMetric`, `GMetric.maxMulGMetric`,
  `GMetric.inducedMulMetric`: bridges with metrics and multiplicative metrics.
- `GMetric.IsMultiplicativeGMetric.le_mul_three_same`, `.le_mul_pair`, `.pair_le_sq_swap`:
  structural inequalities.
- `GMetric.MulGConvergesTo`, `GMetric.IsMulGCauchySeq`, `GMetric.IsMulGComplete`: sequential
  convergence, Cauchy sequences, uniqueness of limits, closedness of `GMetric.closedMulGBall`,
  and completeness transfers.
-/

public section

namespace GMetric

open Filter Set Metric
open scoped Topology

private lemma tendsto_one_iff_lt_one_add {u : ℕ → ℝ} (hu : ∀ k, 1 ≤ u k) :
    Tendsto u atTop (𝓝 1) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k, N ≤ k → u k < 1 + ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;> rcases h ε hε with ⟨N, hN⟩ <;>
    refine ⟨N, fun k hk ↦ ?_⟩
  · have hdist := hN k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu k))] at hdist; linarith
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu k))]; linarith [hN k hk]

private lemma exists_pos_one_add_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (1 + δ) * (1 + δ) ≤ 1 + ε := by
  let δ : ℝ := min 1 (ε / 3)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h3 : δ ≤ ε / 3 := min_le_right _ _
  exact ⟨δ, hδ, by nlinarith⟩

variable {X : Type*}

/-! ### Multiplicative $G_{\mathcal{M}}$-Metric Axioms and Basic Properties -/

/-- A function $G : X \to X \to X \to \mathbb{R}$ is a *multiplicative $G_{\mathcal{M}}$-metric* on
$X$ if $G(x, y, z) = 1$ whenever $x = y = z$, $1 < G(x, x, y)$ for $x \ne y$,
$G(x, x, y) \le G(x, y, z)$ for $y \ne z$, $G$ is symmetric under all permutations of its three
arguments, and $G(x, y, z) \le G(x, a, a) \cdot G(a, y, z)$ for all $x, y, z, a \in X$. -/
def IsMultiplicativeGMetric (G : X → X → X → ℝ) : Prop :=
  (∀ x y z, x = y → y = z → G x y z = 1) ∧
    (∀ x y, x ≠ y → 1 < G x x y) ∧
    (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
    (∀ x y z, G x y z = G x z y ∧ G x y z = G y z x) ∧
    (∀ x y z a, G x y z ≤ G x a a * G a y z)

/-- Definitional unfolding of `IsMultiplicativeGMetric`. -/
lemma isMultiplicativeGMetric_def (G : X → X → X → ℝ) :
    IsMultiplicativeGMetric G =
      ((∀ x y z, x = y → y = z → G x y z = 1) ∧
      (∀ x y, x ≠ y → 1 < G x x y) ∧
      (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y z x) ∧
      (∀ x y z a, G x y z ≤ G x a a * G a y z)) := by rfl

/-- Unfolding characterization of `IsMultiplicativeGMetric`. -/
@[grind =]
lemma isMultiplicativeGMetric_iff {G : X → X → X → ℝ} :
    IsMultiplicativeGMetric G ↔
      (∀ x y z, x = y → y = z → G x y z = 1) ∧
      (∀ x y, x ≠ y → 1 < G x x y) ∧
      (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y z x) ∧
      (∀ x y z a, G x y z ≤ G x a a * G a y z) := Iff.rfl

/-- Diagonal identity $G(x, y, z) = 1$ when $x = y$ and $y = z$. -/
lemma IsMultiplicativeGMetric.eq_one_of_eq {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x y z : X} (hxy : x = y) (hyz : y = z) : G x y z = 1 := hG.1 x y z hxy hyz

/-- Diagonal identity $G(x, x, x) = 1$ for a multiplicative $G_{\mathcal{M}}$-metric. -/
lemma IsMultiplicativeGMetric.self {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G) (x : X) :
    G x x x = 1 := hG.eq_one_of_eq rfl rfl

/-- Strict bound $1 < G(x, x, y)$ for $x \ne y$ in a multiplicative $G_{\mathcal{M}}$-metric. -/
lemma IsMultiplicativeGMetric.gt_one_of_ne {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x y : X} (hxy : x ≠ y) : 1 < G x x y := hG.2.1 x y hxy

/-- Monotonicity $G(x, x, y) \le G(x, y, z)$ for $y \ne z$. -/
lemma IsMultiplicativeGMetric.le_of_ne {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x y z : X} (hyz : y ≠ z) : G x x y ≤ G x y z := hG.2.2.1 x y z hyz

/-- Symmetry of $G$ under swapping the last two arguments $(x, y, z) \mapsto (x, z, y)$. -/
lemma IsMultiplicativeGMetric.symm_xzy {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z = G x z y := (hG.2.2.2.1 x y z).1

/-- Symmetry of $G$ under cyclic permutation $(x, y, z) \mapsto (y, z, x)$. -/
lemma IsMultiplicativeGMetric.symm_yzx {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z = G y z x := (hG.2.2.2.1 x y z).2

/-- Symmetry of $G$ under cyclic permutation $(x, y, z) \mapsto (z, x, y)$. -/
lemma IsMultiplicativeGMetric.symm_zxy {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z = G z x y := (hG.symm_yzx x y z).trans (hG.symm_yzx y z x)

/-- Symmetry of $G$ under swapping the first two arguments $(x, y, z) \mapsto (y, x, z)$. -/
lemma IsMultiplicativeGMetric.symm_yxz {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z = G y x z := (hG.symm_yzx x y z).trans (hG.symm_xzy y z x)

/-- Symmetry of $G$ under reversing $(x, y, z) \mapsto (z, y, x)$. -/
lemma IsMultiplicativeGMetric.symm_zyx {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z = G z y x := (hG.symm_zxy x y z).trans (hG.symm_xzy z x y)

/-- Rectangular inequality $G(x, y, z) \le G(x, a, a) \cdot G(a, y, z)$. -/
lemma IsMultiplicativeGMetric.rect_ineq {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z a : X) : G x y z ≤ G x a a * G a y z := hG.2.2.2.2 x y z a

private lemma IsMultiplicativeGMetric.gt_one_of_not_all_eq {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {x y z : X} (h : ¬ (x = y ∧ y = z)) : 1 < G x y z := by
  by_cases hxy : x = y
  · subst hxy
    exact hG.gt_one_of_ne fun hxz ↦ h ⟨rfl, hxz⟩
  · by_cases hyz : y = z
    · subst hyz
      rw [hG.symm_zyx x y y]
      exact hG.gt_one_of_ne (Ne.symm hxy)
    · exact (hG.gt_one_of_ne hxy).trans_le (hG.le_of_ne hyz)

/-- Every multiplicative $G_{\mathcal{M}}$-metric satisfies $1 \le G(x, y, z)$ unconditionally. -/
theorem IsMultiplicativeGMetric.one_le {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : 1 ≤ G x y z := by
  by_cases h : x = y ∧ y = z
  · rw [hG.eq_one_of_eq h.1 h.2]
  · exact (hG.gt_one_of_not_all_eq h).le

/-- Every multiplicative $G_{\mathcal{M}}$-metric takes strictly positive values. -/
lemma IsMultiplicativeGMetric.pos {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : 0 < G x y z := lt_of_lt_of_le zero_lt_one (hG.one_le x y z)

/-- Every multiplicative $G_{\mathcal{M}}$-metric takes nonnegative values. -/
lemma IsMultiplicativeGMetric.nonneg {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : 0 ≤ G x y z := (hG.pos x y z).le

/-- A multiplicative $G_{\mathcal{M}}$-metric equals $1$ at $(x, y, z)$ if and only if
$x = y$ and $y = z$. -/
theorem IsMultiplicativeGMetric.eq_one_iff {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x y z : X} : G x y z = 1 ↔ x = y ∧ y = z := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hxy, hyz⟩ ↦ hG.eq_one_of_eq hxy hyz⟩
  by_contra h
  exact (hG.gt_one_of_not_all_eq h).ne' h1

/-- Iterated chain product inequality:
$G(u_0, u_n, u_n) \le \prod_{j=0}^{n-1} G(u_j, u_{j+1}, u_{j+1})$. -/
theorem IsMultiplicativeGMetric.le_prod_chain {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (u : ℕ → X) (n : ℕ) :
    G (u 0) (u n) (u n) ≤ ∏ j ∈ Finset.range n, G (u j) (u (j + 1)) (u (j + 1)) := by
  induction n with
  | zero => rw [hG.self, Finset.prod_range_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hG.rect_ineq (u 0) (u (n + 1)) (u (n + 1)) (u n)).trans
      (mul_le_mul_of_nonneg_right ih (hG.nonneg _ _ _))

/-- Shifted iterated chain product inequality starting at index $k$:
$G(u_k, u_{k+n}, u_{k+n}) \le \prod_{j=0}^{n-1} G(u_{k+j}, u_{k+j+1}, u_{k+j+1})$. -/
theorem IsMultiplicativeGMetric.le_prod_chain_add {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) (u : ℕ → X) (k n : ℕ) :
    G (u k) (u (k + n)) (u (k + n)) ≤
      ∏ j ∈ Finset.range n, G (u (k + j)) (u (k + j + 1)) (u (k + j + 1)) := by
  simpa [Nat.add_zero, Nat.add_assoc] using hG.le_prod_chain (fun j ↦ u (k + j)) n

/-! ### Bridge with Mustafa–Sims $G$-Metrics and Witnesses -/

/-- Taking the natural logarithm of a multiplicative $G_{\mathcal{M}}$-metric produces a
Mustafa–Sims $G$-metric. -/
theorem IsMultiplicativeGMetric.isMustafaSimsGMetric_log {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) :
    PaperLib.GMetric.IsMustafaSimsGMetric (fun x y z ↦ Real.log (G x y z)) := by
  refine ⟨fun x y z ↦ Real.log_nonneg (hG.one_le x y z),
    fun x ↦ by dsimp only; rw [hG.self x, Real.log_one],
    fun x y hxy ↦ Real.log_pos (hG.gt_one_of_ne hxy),
    fun x y z hzy ↦ Real.log_le_log (hG.pos x x y) (hG.le_of_ne hzy.symm),
    fun x y z ↦ ⟨congrArg Real.log (hG.symm_xzy x y z), congrArg Real.log (hG.symm_yxz x y z)⟩,
    fun x y z a ↦ ?_⟩
  dsimp only
  rw [← Real.log_mul (hG.pos x a a).ne' (hG.pos a y z).ne']
  exact Real.log_le_log (hG.pos x y z) (hG.rect_ineq x y z a)

/-- Exponentiating any Mustafa–Sims $G$-metric produces a multiplicative
$G_{\mathcal{M}}$-metric. -/
theorem isMultiplicativeGMetric_exp_of_isMustafaSims {g : X → X → X → ℝ}
    (hg : PaperLib.GMetric.IsMustafaSimsGMetric g) :
    IsMultiplicativeGMetric (fun x y z ↦ Real.exp (g x y z)) := by
  refine ⟨fun x y z hxy hyz ↦ by subst hxy hyz; dsimp only; rw [hg.self x, Real.exp_zero],
    fun x y hxy ↦ Real.one_lt_exp_iff.mpr (hg.pos_of_ne hxy),
    fun x y z hyz ↦ Real.exp_le_exp.mpr (hg.le_of_ne hyz.symm),
    fun x y z ↦ ⟨congrArg Real.exp (hg.symm_xzy x y z), congrArg Real.exp (hg.symm_yzx x y z)⟩,
    fun x y z a ↦ ?_⟩
  dsimp only
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (hg.rect_ineq x y z a)

/-- Asymmetric multiplicative $G_{\mathcal{M}}$-metric witness on `Bool`, obtained by exponentiating
`PaperLib.GMetric.asymMustafaSims`. -/
noncomputable def asymMulGMetric (x y z : Bool) : ℝ :=
  Real.exp (PaperLib.GMetric.asymMustafaSims x y z)

/-- Definitional unfolding of `asymMulGMetric`. -/
lemma asymMulGMetric_def (x y z : Bool) :
    asymMulGMetric x y z = Real.exp (PaperLib.GMetric.asymMustafaSims x y z) := by rfl

/-- Pointwise evaluation of `asymMulGMetric`. -/
@[simp, grind =]
lemma asymMulGMetric_apply (x y z : Bool) :
    asymMulGMetric x y z = Real.exp (PaperLib.GMetric.asymMustafaSims x y z) := by rfl

/-- `asymMulGMetric` is a genuine multiplicative $G_{\mathcal{M}}$-metric on `Bool`. -/
theorem isMultiplicativeGMetric_asymMulGMetric : IsMultiplicativeGMetric asymMulGMetric :=
  isMultiplicativeGMetric_exp_of_isMustafaSims
    PaperLib.GMetric.isMustafaSimsGMetric_asymMustafaSims

/-- `asymMulGMetric` violates two-point symmetry $G(x, x, y) = G(y, y, x)$ on `Bool`. -/
theorem exists_pair_asymMulGMetric_ne :
    ∃ x y : Bool, asymMulGMetric x x y ≠ asymMulGMetric y y x := by
  refine ⟨false, true, ?_⟩
  simp only [asymMulGMetric_apply, PaperLib.GMetric.asymMustafaSims_false_false_true,
    PaperLib.GMetric.asymMustafaSims_true_true_false, ne_eq, Real.exp_eq_exp]
  norm_num

/-- Negative witness: the constant-$1$ function on $\mathbb{R}$ is not a multiplicative
$G_{\mathcal{M}}$-metric. -/
theorem not_isMultiplicativeGMetric_const_one :
    ¬ IsMultiplicativeGMetric (fun _ _ _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have hlt := h.gt_one_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  norm_num at hlt

/-! ### Closed Multiplicative $G_{\mathcal{M}}$-Balls -/

/-- The closed multiplicative $G_{\mathcal{M}}$-ball $\{x \in X \mid G(x_0, x, x) \le \gamma\}$. -/
def closedMulGBall (G : X → X → X → ℝ) (x₀ : X) (γ : ℝ) : Set X := {x | G x₀ x x ≤ γ}

/-- Definitional unfolding of `closedMulGBall`. -/
lemma closedMulGBall_def (G : X → X → X → ℝ) (x₀ : X) (γ : ℝ) :
    closedMulGBall G x₀ γ = {x | G x₀ x x ≤ γ} := by rfl

/-- Membership characterization for `closedMulGBall`. -/
@[simp, grind =]
lemma mem_closedMulGBall_iff {G : X → X → X → ℝ} {x₀ x : X} {γ : ℝ} :
    x ∈ closedMulGBall G x₀ γ ↔ G x₀ x x ≤ γ := Iff.rfl

/-- The center $x_0$ belongs to `closedMulGBall G x₀ γ` whenever $1 \le \gamma$. -/
lemma center_mem_closedMulGBall {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G) {x₀ : X}
    {γ : ℝ} (hγ : 1 ≤ γ) : x₀ ∈ closedMulGBall G x₀ γ := by
  rw [mem_closedMulGBall_iff, hG.self]; exact hγ

/-- For $\gamma < 1$, the closed multiplicative $G_{\mathcal{M}}$-ball is empty. -/
lemma closedMulGBall_eq_empty_of_lt_one {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x₀ : X} {γ : ℝ} (hγ : γ < 1) : closedMulGBall G x₀ γ = ∅ := by
  ext x
  simp only [mem_closedMulGBall_iff, mem_empty_iff_false, iff_false, not_le]
  exact hγ.trans_le (hG.one_le x₀ x x)

/-- Monotonicity of `closedMulGBall` in the radius parameter. -/
lemma closedMulGBall_mono {G : X → X → X → ℝ} {x₀ : X} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    closedMulGBall G x₀ γ₁ ⊆ closedMulGBall G x₀ γ₂ := fun _ hx ↦ le_trans hx hγ

/-! ### Bridges Between Metrics, Multiplicative Metrics, and $G_{\mathcal{M}}$-Metrics -/

/-- Product multiplicative $G_{\mathcal{M}}$-metric
$G(x, y, z) = d(x, y) \cdot d(y, z) \cdot d(z, x)$ induced by a multiplicative metric $d$. -/
def mulGMetricOfMulMetric (d : X → X → ℝ) (x y z : X) : ℝ := d x y * d y z * d z x

/-- Definitional unfolding of `mulGMetricOfMulMetric`. -/
lemma mulGMetricOfMulMetric_def (d : X → X → ℝ) (x y z : X) :
    mulGMetricOfMulMetric d x y z = d x y * d y z * d z x := by rfl

/-- Pointwise evaluation of `mulGMetricOfMulMetric`. -/
@[simp, grind =]
lemma mulGMetricOfMulMetric_apply (d : X → X → ℝ) (x y z : X) :
    mulGMetricOfMulMetric d x y z = d x y * d y z * d z x := by rfl

/-- Every multiplicative metric $d$ induces a multiplicative $G_{\mathcal{M}}$-metric via
$G(x, y, z) = d(x, y) \cdot d(y, z) \cdot d(z, x)$. -/
theorem isMultiplicativeGMetric_mulGMetricOfMulMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) : IsMultiplicativeGMetric (mulGMetricOfMulMetric d) := by
  refine ⟨fun x y z hxy hyz ↦ by subst hxy hyz; simp [hd.self],
    fun x y hxy ↦ ?_,
    fun x y z _ ↦ ?_,
    fun x y z ↦ ⟨?_, by simp only [mulGMetricOfMulMetric_apply]; ring⟩,
    fun x y z a ↦ ?_⟩
  · simp only [mulGMetricOfMulMetric_apply, hd.self, one_mul, hd.symm y x]
    have hgt := hd.gt_one_of_ne hxy
    nlinarith
  · simp only [mulGMetricOfMulMetric_apply, hd.self, one_mul, hd.symm y x]
    have htri : d x y ≤ d y z * d z x := by rw [hd.symm x y]; exact hd.mul_triangle y z x
    calc
      d x y * d x y ≤ d x y * (d y z * d z x) :=
        mul_le_mul_of_nonneg_left htri (hd.nonneg x y)
      _ = d x y * d y z * d z x := (mul_assoc _ _ _).symm
  · simp only [mulGMetricOfMulMetric_apply, hd.symm x z, hd.symm z y, hd.symm y x]
    ring
  · simp only [mulGMetricOfMulMetric_apply, hd.self, mul_one]
    have h12 : d x y * d y z ≤ d x a * d a y * d y z :=
      mul_le_mul_of_nonneg_right (hd.mul_triangle x a y) (hd.nonneg y z)
    have hnonneg : 0 ≤ d x a * d a y * d y z :=
      mul_nonneg (mul_nonneg (hd.nonneg x a) (hd.nonneg a y)) (hd.nonneg y z)
    calc
      d x y * d y z * d z x ≤ (d x a * d a y * d y z) * (d z a * d a x) :=
        mul_le_mul h12 (hd.mul_triangle z a x) (hd.nonneg z x) hnonneg
      _ = d x a * d a x * (d a y * d y z * d z a) := by ring

/-- Perimeter exponential multiplicative $G_{\mathcal{M}}$-metric
$G(x, y, z) = \exp(\mathrm{dist}(x, y) + \mathrm{dist}(y, z) + \mathrm{dist}(z, x))$ on a metric
space. -/
noncomputable def mulGMetricOfMetric [MetricSpace X] (x y z : X) : ℝ :=
  Real.exp (dist x y + dist y z + dist z x)

/-- Definitional unfolding of `mulGMetricOfMetric`. -/
lemma mulGMetricOfMetric_def [MetricSpace X] (x y z : X) :
    mulGMetricOfMetric x y z = Real.exp (dist x y + dist y z + dist z x) := by rfl

/-- Pointwise evaluation of `mulGMetricOfMetric`. -/
@[simp, grind =]
lemma mulGMetricOfMetric_apply [MetricSpace X] (x y z : X) :
    mulGMetricOfMetric x y z = Real.exp (dist x y + dist y z + dist z x) := by rfl

/-- `mulGMetricOfMetric` coincides with `mulGMetricOfMulMetric` applied to `mulMetricOfMetric`. -/
theorem mulGMetricOfMetric_eq_mulGMetricOfMulMetric [MetricSpace X] :
    mulGMetricOfMetric (X := X) = mulGMetricOfMulMetric (mulMetricOfMetric (X := X)) := by
  ext x y z; simp [Real.exp_add]

/-- Evaluation of `mulGMetricOfMetric` at a repeated right pair $(x, y, y)$. -/
lemma mulGMetricOfMetric_pair_right [MetricSpace X] (x y : X) :
    mulGMetricOfMetric x y y = Real.exp (2 * dist x y) := by
  rw [mulGMetricOfMetric_apply, dist_self, add_zero, dist_comm y x, ← two_mul]

/-- Every metric space induces a multiplicative $G_{\mathcal{M}}$-metric via `mulGMetricOfMetric`.
-/
theorem isMultiplicativeGMetric_mulGMetricOfMetric [MetricSpace X] :
    IsMultiplicativeGMetric (mulGMetricOfMetric (X := X)) := by
  rw [mulGMetricOfMetric_eq_mulGMetricOfMulMetric]
  exact isMultiplicativeGMetric_mulGMetricOfMulMetric isMultiplicativeMetric_mulMetricOfMetric

/-- Maximum multiplicative $G_{\mathcal{M}}$-metric
$G(x, y, z) = \max(\max(d(x, y), d(y, z)), d(z, x))$ induced by a multiplicative metric $d$. -/
def maxMulGMetric (d : X → X → ℝ) (x y z : X) : ℝ := max (max (d x y) (d y z)) (d z x)

/-- Definitional unfolding of `maxMulGMetric`. -/
lemma maxMulGMetric_def (d : X → X → ℝ) (x y z : X) :
    maxMulGMetric d x y z = max (max (d x y) (d y z)) (d z x) := by rfl

/-- Pointwise evaluation of `maxMulGMetric`. -/
@[grind =]
lemma maxMulGMetric_apply (d : X → X → ℝ) (x y z : X) :
    maxMulGMetric d x y z = max (max (d x y) (d y z)) (d z x) := by rfl

/-- On a repeated right pair $(x, y, y)$, `maxMulGMetric d` recovers $d(x, y)$. -/
@[simp, grind =]
lemma maxMulGMetric_pair_right {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    maxMulGMetric d x y y = d x y := by
  rw [maxMulGMetric_apply, hd.self y, hd.symm y x, max_eq_left (hd.one_le x y), max_self]

/-- On a repeated left pair $(x, x, y)$, `maxMulGMetric d` recovers $d(x, y)$. -/
@[simp, grind =]
lemma maxMulGMetric_pair_left {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    maxMulGMetric d x x y = d x y := by
  rw [maxMulGMetric_apply, hd.self x, hd.symm y x, max_eq_right (hd.one_le x y), max_self]

/-- Closed balls of `maxMulGMetric d` coincide identically with `closedMulBall d`. -/
@[simp, grind =]
lemma closedMulGBall_maxMulGMetric {d : X → X → ℝ} (hd : IsMultiplicativeMetric d)
    (x₀ : X) (γ : ℝ) : closedMulGBall (maxMulGMetric d) x₀ γ = closedMulBall d x₀ γ := by
  ext x; simp [maxMulGMetric_pair_right hd]

/-- Every multiplicative metric $d$ induces a multiplicative $G_{\mathcal{M}}$-metric via
`maxMulGMetric d`. -/
theorem isMultiplicativeGMetric_maxMulGMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) : IsMultiplicativeGMetric (maxMulGMetric d) := by
  refine ⟨fun x y z hxy hyz ↦ by subst hxy hyz; simp [maxMulGMetric_apply, hd.self],
    fun x y hxy ↦ by rw [maxMulGMetric_pair_left hd]; exact hd.gt_one_of_ne hxy,
    fun x y z _ ↦ by
      rw [maxMulGMetric_pair_left hd, maxMulGMetric_apply]
      exact (le_max_left _ _).trans (le_max_left _ _),
    fun x y z ↦ ⟨by simp only [maxMulGMetric_apply, hd.symm x z, hd.symm z y, hd.symm y x]; ac_rfl,
      by simp only [maxMulGMetric_apply]; ac_rfl⟩,
    fun x y z a ↦ ?_⟩
  rw [maxMulGMetric_pair_right hd]
  simp only [maxMulGMetric_apply, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hd.mul_triangle x a y).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) (hd.nonneg x a))
  · calc
      d y z = 1 * d y z := (one_mul _).symm
      _ ≤ d x a * d y z := mul_le_mul_of_nonneg_right (hd.one_le x a) (hd.nonneg y z)
      _ ≤ d x a * max (max (d a y) (d y z)) (d z a) :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) (hd.nonneg x a)
  · calc
      d z x ≤ d z a * d a x := hd.mul_triangle z a x
      _ = d x a * d z a := by rw [hd.symm a x, mul_comm]
      _ ≤ d x a * max (max (d a y) (d y z)) (d z a) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hd.nonneg x a)

/-- Multiplicative metric $d_G(x, y) = G(x, y, y) \cdot G(y, x, x)$ generated by a multiplicative
$G_{\mathcal{M}}$-metric $G$. -/
def inducedMulMetric (G : X → X → X → ℝ) (x y : X) : ℝ := G x y y * G y x x

/-- Definitional unfolding of `inducedMulMetric`. -/
lemma inducedMulMetric_def (G : X → X → X → ℝ) (x y : X) :
    inducedMulMetric G x y = G x y y * G y x x := by rfl

/-- Pointwise evaluation of `inducedMulMetric`. -/
@[simp, grind =]
lemma inducedMulMetric_apply (G : X → X → X → ℝ) (x y : X) :
    inducedMulMetric G x y = G x y y * G y x x := by rfl

/-- Every multiplicative $G_{\mathcal{M}}$-metric generates a multiplicative metric via
`inducedMulMetric`. -/
theorem IsMultiplicativeGMetric.isMultiplicativeMetric_inducedMulMetric {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) : IsMultiplicativeMetric (inducedMulMetric G) := by
  rw [isMultiplicativeMetric_iff]
  refine ⟨fun x y ↦ one_le_mul_of_one_le_of_one_le (hG.one_le x y y) (hG.one_le y x x),
    fun x y ↦ ⟨?_, fun hxy ↦ by subst hxy; simp [hG.self]⟩,
    fun x y ↦ mul_comm _ _,
    fun x y z ↦ ?_⟩
  · intro h1
    rw [inducedMulMetric_apply] at h1
    by_contra hxy
    have hgt : 1 < G y x x := by rw [← hG.symm_zxy x x y]; exact hG.gt_one_of_ne hxy
    have hge : 1 ≤ G x y y := hG.one_le x y y
    nlinarith
  · simp only [inducedMulMetric_apply]
    calc
      G x z z * G z x x ≤ (G x y y * G y z z) * (G z y y * G y x x) :=
        mul_le_mul (hG.rect_ineq x z z y) (hG.rect_ineq z x x y) (hG.nonneg z x x)
          (mul_nonneg (hG.nonneg x y y) (hG.nonneg y z z))
      _ = G x y y * G y x x * (G y z z * G z y y) := by ring

/-! ### Structural Inequalities for Multiplicative $G_{\mathcal{M}}$-Metrics -/

/-- Diagonal evaluation $G(x, y, z) = 1$ when $x = y$ and $y = z$. -/
theorem IsMultiplicativeGMetric.eq_one_of_all_eq {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {x y z : X} (hxy : x = y) (hyz : y = z) : G x y z = 1 :=
  hG.eq_one_of_eq hxy hyz

/-- Three-point pivot bound:
$G(x, y, z) \le G(x, \tau, \tau) \cdot G(y, \tau, \tau) \cdot G(z, \tau, \tau)$. -/
theorem IsMultiplicativeGMetric.le_mul_three_same {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) (x y z τ : X) :
    G x y z ≤ G x τ τ * G y τ τ * G z τ τ := by
  calc
    G x y z ≤ G x τ τ * G τ y z := hG.rect_ineq x y z τ
    _ = G x τ τ * G y z τ := by rw [hG.symm_yzx τ y z]
    _ ≤ G x τ τ * (G y τ τ * G τ z τ) :=
      mul_le_mul_of_nonneg_left (hG.rect_ineq y z τ τ) (hG.nonneg x τ τ)
    _ = G x τ τ * G y τ τ * G z τ τ := by rw [hG.symm_yxz τ z τ, mul_assoc]

/-- Pair decomposition bound: $G(x, y, z) \le G(x, x, y) \cdot G(x, x, z)$. -/
theorem IsMultiplicativeGMetric.le_mul_pair {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) (x y z : X) : G x y z ≤ G x x y * G x x z := by
  calc
    G x y z = G y z x := hG.symm_yzx x y z
    _ ≤ G y x x * G x z x := hG.rect_ineq y z x x
    _ = G x x y * G x x z := by rw [hG.symm_yzx y x x, hG.symm_xzy x z x]

/-- Asymmetric pair comparison bound: $G(x, y, y) \le G(y, x, x)^2$. -/
theorem IsMultiplicativeGMetric.pair_le_sq_swap {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) (x y : X) : G x y y ≤ G y x x ^ 2 := by
  calc
    G x y y ≤ G x x y * G x x y := hG.le_mul_pair x y y
    _ = G y x x ^ 2 := by rw [hG.symm_zxy x x y, sq]

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

/-- A sequence `xseq : ℕ → X` is *multiplicative $G_{\mathcal{M}}$-convergent* to `p : X` if
$G(p, x_k, x_m) \to 1$ as $k, m \to \infty$. -/
def MulGConvergesTo (G : X → X → X → ℝ) (xseq : ℕ → X) (p : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → G p (xseq k) (xseq m) < 1 + ε

/-- Definitional unfolding of `MulGConvergesTo`. -/
lemma mulGConvergesTo_def (G : X → X → X → ℝ) (xseq : ℕ → X) (p : X) :
    MulGConvergesTo G xseq p =
      (∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → G p (xseq k) (xseq m) < 1 + ε) := by rfl

/-- Unfolding characterization of `MulGConvergesTo`. -/
@[grind =]
lemma mulGConvergesTo_iff {G : X → X → X → ℝ} {xseq : ℕ → X} {p : X} :
    MulGConvergesTo G xseq p ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → G p (xseq k) (xseq m) < 1 + ε := Iff.rfl

/-- A sequence `xseq : ℕ → X` is *multiplicative $G_{\mathcal{M}}$-Cauchy* if
$G(x_k, x_m, x_l) \to 1$ as $k, m, l \to \infty$. -/
def IsMulGCauchySeq (G : X → X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ k m l, N ≤ k → N ≤ m → N ≤ l → G (xseq k) (xseq m) (xseq l) < 1 + ε

/-- Definitional unfolding of `IsMulGCauchySeq`. -/
lemma isMulGCauchySeq_def (G : X → X → X → ℝ) (xseq : ℕ → X) :
    IsMulGCauchySeq G xseq =
      (∀ ε > 0, ∃ N : ℕ, ∀ k m l, N ≤ k → N ≤ m → N ≤ l →
        G (xseq k) (xseq m) (xseq l) < 1 + ε) := by rfl

/-- Unfolding characterization of `IsMulGCauchySeq`. -/
@[grind =]
lemma isMulGCauchySeq_iff {G : X → X → X → ℝ} {xseq : ℕ → X} :
    IsMulGCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k m l, N ≤ k → N ≤ m → N ≤ l →
        G (xseq k) (xseq m) (xseq l) < 1 + ε := Iff.rfl

/-- Sequential completeness of a multiplicative $G_{\mathcal{M}}$-metric space $(X, G)$. -/
def IsMulGComplete (G : X → X → X → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsMulGCauchySeq G xseq → ∃ p : X, MulGConvergesTo G xseq p

/-- Definitional unfolding of `IsMulGComplete`. -/
lemma isMulGComplete_def (G : X → X → X → ℝ) :
    IsMulGComplete G =
      (∀ xseq : ℕ → X, IsMulGCauchySeq G xseq → ∃ p : X, MulGConvergesTo G xseq p) := by rfl

/-- Unfolding characterization of `IsMulGComplete`. -/
@[grind =]
lemma isMulGComplete_iff {G : X → X → X → ℝ} :
    IsMulGComplete G ↔
      ∀ xseq : ℕ → X, IsMulGCauchySeq G xseq → ∃ p : X, MulGConvergesTo G xseq p := Iff.rfl

private lemma IsMultiplicativeGMetric.tendsto_left_of_mulGConvergesTo {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p : X} (hp : MulGConvergesTo G xseq p) :
    Tendsto (fun k ↦ G p (xseq k) (xseq k)) atTop (𝓝 1) := by
  rw [tendsto_one_iff_lt_one_add fun k ↦ hG.one_le p (xseq k) (xseq k)]
  intro ε hε
  rcases hp ε hε with ⟨N, hN⟩
  exact ⟨N, fun k hk ↦ hN k k hk hk⟩

private lemma IsMultiplicativeGMetric.tendsto_swap_of_tendsto {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {u v : ℕ → X}
    (h : Tendsto (fun k ↦ G (u k) (v k) (v k)) atTop (𝓝 1)) :
    Tendsto (fun k ↦ G (v k) (u k) (u k)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun k ↦ G (u k) (v k) (v k) ^ 2) atTop (𝓝 1) := by simpa using h.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    (fun k ↦ hG.one_le (v k) (u k) (u k)) (fun k ↦ hG.pair_le_sq_swap (v k) (u k))

private lemma IsMultiplicativeGMetric.mulGConvergesTo_of_tendsto_left {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p : X}
    (hp : Tendsto (fun k ↦ G (xseq k) p p) atTop (𝓝 1)) : MulGConvergesTo G xseq p := by
  intro ε hε
  rcases exists_pos_one_add_sq_le hε with ⟨δ, hδ, hsq⟩
  rcases (tendsto_one_iff_lt_one_add (fun k ↦ hG.one_le (xseq k) p p)).mp hp δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k m hk hm ↦ ?_⟩
  have hbound : G p (xseq k) (xseq m) ≤ G (xseq k) p p * G (xseq m) p p := by
    calc
      G p (xseq k) (xseq m) ≤ G p p (xseq k) * G p p (xseq m) := hG.le_mul_pair p (xseq k) (xseq m)
      _ = G (xseq k) p p * G (xseq m) p p := by
        rw [hG.symm_zxy p p (xseq k), hG.symm_zxy p p (xseq m)]
  have hmul : G (xseq k) p p * G (xseq m) p p < (1 + δ) * (1 + δ) :=
    mul_lt_mul'' (hN k hk) (hN m hm) (hG.nonneg (xseq k) p p) (hG.nonneg (xseq m) p p)
  exact (hbound.trans_lt hmul).trans_le hsq

/-- Characterization of multiplicative $G_{\mathcal{M}}$-convergence via $G(x_k, p, p) \to 1$. -/
theorem IsMultiplicativeGMetric.mulGConvergesTo_iff_tendsto {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p : X} :
    MulGConvergesTo G xseq p ↔ Filter.Tendsto (fun k ↦ G (xseq k) p p) Filter.atTop (nhds 1) :=
  ⟨fun hp ↦ hG.tendsto_swap_of_tendsto (hG.tendsto_left_of_mulGConvergesTo hp),
    hG.mulGConvergesTo_of_tendsto_left⟩

/-- Characterization of multiplicative $G_{\mathcal{M}}$-convergence via $G(p, x_k, x_k) \to 1$. -/
theorem IsMultiplicativeGMetric.mulGConvergesTo_iff_tendsto_right {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p : X} :
    MulGConvergesTo G xseq p ↔
      Filter.Tendsto (fun k ↦ G p (xseq k) (xseq k)) Filter.atTop (nhds 1) :=
  ⟨hG.tendsto_left_of_mulGConvergesTo,
    fun hp ↦ hG.mulGConvergesTo_of_tendsto_left (hG.tendsto_swap_of_tendsto hp)⟩

/-- Every multiplicative $G_{\mathcal{M}}$-convergent sequence is multiplicative
$G_{\mathcal{M}}$-Cauchy. -/
theorem IsMultiplicativeGMetric.isMulGCauchySeq_of_mulGConvergesTo {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p : X}
    (hp : MulGConvergesTo G xseq p) : IsMulGCauchySeq G xseq := by
  intro ε hε
  let δ : ℝ := min 1 (ε / 7)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ7 : δ ≤ ε / 7 := min_le_right _ _
  have hcube : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + ε := by
    have : δ * δ ≤ δ := by nlinarith
    nlinarith
  have htend := hG.mulGConvergesTo_iff_tendsto.mp hp
  rcases (tendsto_one_iff_lt_one_add (fun k ↦ hG.one_le (xseq k) p p)).mp htend δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k m l hk hm hl ↦ ?_⟩
  have h12 : G (xseq k) p p * G (xseq m) p p < (1 + δ) * (1 + δ) :=
    mul_lt_mul'' (hN k hk) (hN m hm) (hG.nonneg _ _ _) (hG.nonneg _ _ _)
  have h123 : G (xseq k) p p * G (xseq m) p p * G (xseq l) p p < (1 + δ) * (1 + δ) * (1 + δ) :=
    mul_lt_mul'' h12 (hN l hl) (mul_nonneg (hG.nonneg _ _ _) (hG.nonneg _ _ _)) (hG.nonneg _ _ _)
  exact ((hG.le_mul_three_same (xseq k) (xseq m) (xseq l) p).trans_lt h123).trans_le hcube

/-- Two-index characterization of `IsMulGCauchySeq` via $G(x_k, x_m, x_m) \to 1$. -/
theorem IsMultiplicativeGMetric.isMulGCauchySeq_iff_pair {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} :
    IsMulGCauchySeq G xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → G (xseq k) (xseq m) (xseq m) < 1 + ε := by
  rw [isMulGCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩; exact ⟨N, fun k m hk hm ↦ hN k m m hk hm hm⟩
  · rcases exists_pos_one_add_sq_le hε with ⟨δ, hδ, hsq⟩
    rcases h δ hδ with ⟨N, hN⟩
    refine ⟨N, fun k m l hk hm hl ↦ ?_⟩
    have hbound : G (xseq k) (xseq m) (xseq l) ≤
        G (xseq m) (xseq k) (xseq k) * G (xseq l) (xseq k) (xseq k) := by
      have := hG.le_mul_pair (xseq k) (xseq m) (xseq l)
      rwa [hG.symm_zxy (xseq k) (xseq k) (xseq m), hG.symm_zxy (xseq k) (xseq k) (xseq l)] at this
    have hmul : G (xseq m) (xseq k) (xseq k) * G (xseq l) (xseq k) (xseq k) < (1 + δ) * (1 + δ) :=
      mul_lt_mul'' (hN m k hm hk) (hN l k hl hk) (hG.nonneg _ _ _) (hG.nonneg _ _ _)
    exact (hbound.trans_lt hmul).trans_le hsq

/-- Forward-shift Cauchy criterion: if $G(x_j, x_{j+k}, x_{j+k}) < 1 + \varepsilon$ eventually in
$j$ uniformly for all $k \in \mathbb{N}$, then `xseq` is multiplicative $G_{\mathcal{M}}$-Cauchy. -/
theorem IsMultiplicativeGMetric.isMulGCauchySeq_of_tendsto_pair_shift {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ j k, N ≤ j → G (xseq j) (xseq (j + k)) (xseq (j + k)) < 1 + ε) :
    IsMulGCauchySeq G xseq := by
  rw [hG.isMulGCauchySeq_iff_pair]
  intro ε hε
  rcases exists_pos_one_add_sq_le hε with ⟨δ, hδ, hsq⟩
  rcases h δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k m hk hm ↦ ?_⟩
  by_cases hkm : k ≤ m
  · have hlt : G (xseq k) (xseq m) (xseq m) < 1 + δ := by
      simpa [Nat.add_sub_of_le hkm] using hN k (m - k) hk
    nlinarith
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    have hlt : G (xseq m) (xseq k) (xseq k) < 1 + δ := by
      simpa [Nat.add_sub_of_le hmk] using hN m (k - m) hm
    have hpow : G (xseq m) (xseq k) (xseq k) ^ 2 < (1 + δ) * (1 + δ) := by
      simpa [sq] using mul_lt_mul'' hlt hlt (hG.nonneg _ _ _) (hG.nonneg _ _ _)
    exact ((hG.pair_le_sq_swap (xseq k) (xseq m)).trans_lt hpow).trans_le hsq

/-- Uniqueness of sequential limits in a multiplicative $G_{\mathcal{M}}$-metric space. -/
theorem IsMultiplicativeGMetric.mulGConvergesTo_unique {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {p q : X}
    (hp : MulGConvergesTo G xseq p) (hq : MulGConvergesTo G xseq q) : p = q := by
  have hlim : Tendsto (fun k ↦ G p (xseq k) (xseq k) * G (xseq k) q q) atTop (𝓝 1) := by
    simpa using (hG.mulGConvergesTo_iff_tendsto_right.mp hp).mul
      (hG.mulGConvergesTo_iff_tendsto.mp hq)
  have hle : G p q q ≤ 1 := ge_of_tendsto' hlim fun k ↦ hG.rect_ineq p q q (xseq k)
  exact (hG.eq_one_iff.mp (le_antisymm hle (hG.one_le p q q))).1

/-- Closedness of `closedMulGBall` under multiplicative $G_{\mathcal{M}}$-sequential limits. -/
theorem IsMultiplicativeGMetric.mem_closedMulGBall_of_mulGConvergesTo {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) {xseq : ℕ → X} {x₀ p : X} {γ : ℝ}
    (hmem : ∀ k, xseq k ∈ closedMulGBall G x₀ γ) (hp : MulGConvergesTo G xseq p) :
    p ∈ closedMulGBall G x₀ γ := by
  rw [mem_closedMulGBall_iff]
  have hlim : Tendsto (fun k ↦ γ * G (xseq k) p p) atTop (𝓝 γ) := by
    simpa using (hG.mulGConvergesTo_iff_tendsto.mp hp).const_mul γ
  refine ge_of_tendsto' hlim fun k ↦ (hG.rect_ineq x₀ p p (xseq k)).trans
    (mul_le_mul_of_nonneg_right (hmem k) (hG.nonneg (xseq k) p p))

/-! ### Convergence and Completeness Transfers -/

/-- Multiplicative $G_{\mathcal{M}}$-convergence for `maxMulGMetric d` matches `MulConvergesTo d`.
-/
theorem mulGConvergesTo_maxMulGMetric_iff {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {p : X} :
    MulGConvergesTo (maxMulGMetric d) xseq p ↔ MulConvergesTo d xseq p := by
  rw [(isMultiplicativeGMetric_maxMulGMetric hd).mulGConvergesTo_iff_tendsto_right,
    mulConvergesTo_iff]
  simp_rw [maxMulGMetric_pair_right hd, hd.symm p]

/-- Multiplicative $G_{\mathcal{M}}$-Cauchy sequences for `maxMulGMetric d` match
`IsMulCauchySeq d`. -/
theorem isMulGCauchySeq_maxMulGMetric_iff {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} :
    IsMulGCauchySeq (maxMulGMetric d) xseq ↔ IsMulCauchySeq d xseq := by
  rw [(isMultiplicativeGMetric_maxMulGMetric hd).isMulGCauchySeq_iff_pair, isMulCauchySeq_iff]
  simp_rw [maxMulGMetric_pair_right hd]

/-- Completeness of `maxMulGMetric d` is equivalent to completeness of $d$. -/
theorem isMulGComplete_maxMulGMetric_iff {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) :
    IsMulGComplete (maxMulGMetric d) ↔ IsMulComplete d := by
  simp only [isMulGComplete_iff, isMulComplete_iff, isMulGCauchySeq_maxMulGMetric_iff hd,
    mulGConvergesTo_maxMulGMetric_iff hd]

/-- Completeness of `maxMulGMetric d` from completeness of $d$. -/
theorem isMulGComplete_maxMulGMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d) :
    IsMulGComplete (maxMulGMetric d) := (isMulGComplete_maxMulGMetric_iff hd).mpr hc

/-- Multiplicative $G_{\mathcal{M}}$-convergence for `mulGMetricOfMulMetric d` matches
`MulConvergesTo d`. -/
theorem mulGConvergesTo_mulGMetricOfMulMetric_iff {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {p : X} :
    MulGConvergesTo (mulGMetricOfMulMetric d) xseq p ↔ MulConvergesTo d xseq p := by
  rw [(isMultiplicativeGMetric_mulGMetricOfMulMetric hd).mulGConvergesTo_iff_tendsto,
    mulConvergesTo_iff]
  have hpair : ∀ k, mulGMetricOfMulMetric d (xseq k) p p = d (xseq k) p ^ 2 := fun k ↦ by
    rw [mulGMetricOfMulMetric_apply, hd.self p, mul_one, hd.symm p (xseq k), sq]
  simp_rw [hpair]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k ↦ hd.one_le _ _) (fun k ↦ by have := hd.one_le (xseq k) p; nlinarith),
    fun h ↦ by simpa using h.pow 2⟩

/-- Multiplicative $G_{\mathcal{M}}$-Cauchy sequences for `mulGMetricOfMulMetric d` match
`IsMulCauchySeq d`. -/
theorem isMulGCauchySeq_mulGMetricOfMulMetric_iff {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} :
    IsMulGCauchySeq (mulGMetricOfMulMetric d) xseq ↔ IsMulCauchySeq d xseq := by
  rw [(isMultiplicativeGMetric_mulGMetricOfMulMetric hd).isMulGCauchySeq_iff_pair,
    isMulCauchySeq_iff]
  have hpair : ∀ k m, mulGMetricOfMulMetric d (xseq k) (xseq m) (xseq m) =
      d (xseq k) (xseq m) ^ 2 := fun k m ↦ by
    rw [mulGMetricOfMulMetric_apply, hd.self (xseq m), mul_one, hd.symm (xseq m) (xseq k), sq]
  simp_rw [hpair]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun k m hk hm ↦ ?_⟩
    have := hd.one_le (xseq k) (xseq m)
    have := hN k m hk hm
    nlinarith
  · rcases exists_pos_one_add_sq_le hε with ⟨δ, hδ, hsq⟩
    rcases h δ hδ with ⟨N, hN⟩
    refine ⟨N, fun k m hk hm ↦ ?_⟩
    have hpow : d (xseq k) (xseq m) ^ 2 < (1 + δ) * (1 + δ) := by
      simpa [sq] using mul_lt_mul'' (hN k m hk hm) (hN k m hk hm) (hd.nonneg _ _) (hd.nonneg _ _)
    exact hpow.trans_le hsq

/-- Completeness of `mulGMetricOfMulMetric d` from completeness of $d$. -/
theorem isMulGComplete_mulGMetricOfMulMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d) :
    IsMulGComplete (mulGMetricOfMulMetric d) := by
  intro xseq hC
  rcases isMulComplete_iff.mp hc xseq
    ((isMulGCauchySeq_mulGMetricOfMulMetric_iff hd).mp hC) with ⟨p, hp⟩
  exact ⟨p, (mulGConvergesTo_mulGMetricOfMulMetric_iff hd).mpr hp⟩

/-- Multiplicative $G_{\mathcal{M}}$-convergence under `mulGMetricOfMetric` coincides with standard
metric convergence. -/
theorem mulGMetricOfMetric_mulGConvergesTo_iff_tendsto [MetricSpace X] {xseq : ℕ → X} {p : X} :
    MulGConvergesTo mulGMetricOfMetric xseq p ↔ Filter.Tendsto xseq Filter.atTop (nhds p) := by
  rw [mulGMetricOfMetric_eq_mulGMetricOfMulMetric,
    mulGConvergesTo_mulGMetricOfMulMetric_iff isMultiplicativeMetric_mulMetricOfMetric,
    mulConvergesTo_mulMetricOfMetric_iff_tendsto]

/-- Multiplicative $G_{\mathcal{M}}$-Cauchy sequences under `mulGMetricOfMetric` coincide with
`CauchySeq`. -/
theorem mulGMetricOfMetric_isMulGCauchySeq_iff_cauchySeq [MetricSpace X] {xseq : ℕ → X} :
    IsMulGCauchySeq mulGMetricOfMetric xseq ↔ CauchySeq xseq := by
  rw [mulGMetricOfMetric_eq_mulGMetricOfMulMetric,
    isMulGCauchySeq_mulGMetricOfMulMetric_iff isMultiplicativeMetric_mulMetricOfMetric,
    isMulCauchySeq_mulMetricOfMetric_iff_cauchySeq]

/-- Completeness of `mulGMetricOfMetric` from completeness of the metric space $X$. -/
theorem isMulGComplete_mulGMetricOfMetric [MetricSpace X] [CompleteSpace X] :
    IsMulGComplete (mulGMetricOfMetric (X := X)) := by
  rw [mulGMetricOfMetric_eq_mulGMetricOfMulMetric]
  exact isMulGComplete_mulGMetricOfMulMetric isMultiplicativeMetric_mulMetricOfMetric
    isMulComplete_mulMetricOfMetric

end GMetric
