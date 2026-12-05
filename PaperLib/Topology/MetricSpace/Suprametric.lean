module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Suprametric Spaces, Berzig Transformations, Induced Metrics, and Completeness

This module develops the foundational theory of Berzig suprametric spaces $(X, d)$ with relaxed
multiplicative triangle constant $\rho \ge 0$, where distances satisfy
$d(x, y) \le d(x, z) + d(z, y) + \rho \, d(x, z) \, d(z, y)$:

1. **Suprametric axioms and metric comparison**: `Suprametric.IsSuprametric`, monotonicity in
   $\rho$, equivalence at $\rho = 0$ with ordinary metric distance axioms, and Berzig's polynomial
   and exponential transformations `Suprametric.mulAddDist` and `Suprametric.expSubOneDist`.
2. **Sequential convergence, Cauchy sequences, and completeness**: `Suprametric.ConvergesTo`,
   `Suprametric.IsCauchySeq`, `Suprametric.IsComplete`, uniqueness of limits, Cauchyness of
   convergent sequences, and completeness preservation under Berzig's transformations.
3. **Canonical induced metric and contraction principle**: `Suprametric.inducedMetricDist`,
   `Suprametric.InducedMetric` carrying a canonical `MetricSpace` (and `CompleteSpace`) instance,
   uniform sequential equivalence with $d$, and Berzig's Banach contraction principle
   `Suprametric.IsSuprametric.existsUnique_fixedPoint_of_contraction`.

## Main declarations

- `Suprametric.IsSuprametric`, `Suprametric.isSuprametric_def`, `Suprametric.isSuprametric_iff`,
  `Suprametric.isSuprametric_dist`, `Suprametric.isSuprametric_zero_iff`.
- `Suprametric.mulAddDist`, `Suprametric.isSuprametric_mulAddDist`,
  `Suprametric.isSuprametric_mulAddDist_of_one_le`, `Suprametric.expSubOneDist`,
  `Suprametric.isSuprametric_expSubOneDist`.
- `Suprametric.ConvergesTo`, `Suprametric.IsCauchySeq`, `Suprametric.IsComplete`,
  `Suprametric.IsSuprametric.convergesTo_unique`,
  `Suprametric.IsSuprametric.isCauchySeq_of_convergesTo`.
- `Suprametric.inducedMetricDist`, `Suprametric.InducedMetric`, `Suprametric.toInducedMetric`,
  `Suprametric.ofInducedMetric`, `Suprametric.IsSuprametric.isComplete_inducedMetricDist_iff`,
  `Suprametric.IsSuprametric.existsUnique_fixedPoint_of_contraction`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Suprametric

/-! ### Suprametric Axioms and Metric Comparison -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *suprametric* on $X$ with constant $\rho \ge 0$
if $d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d(x, y) = d(y, x)$, and
$d(x, y) \le d(x, z) + d(z, y) + \rho \, d(x, z) \, d(z, y)$ for all $x, y, z \in X$. -/
def IsSuprametric (ρ : ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y + ρ * d x z * d z y

/-- Definitional unfolding of `Suprametric.IsSuprametric`. -/
lemma isSuprametric_def (ρ : ℝ) (d : X → X → ℝ) :
    IsSuprametric ρ d =
      (0 ≤ ρ ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y + ρ * d x z * d z y) := rfl

/-- Unfolding characterization of `Suprametric.IsSuprametric`. -/
@[simp, grind =]
lemma isSuprametric_iff {ρ : ℝ} {d : X → X → ℝ} :
    IsSuprametric ρ d ↔
      0 ≤ ρ ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y + ρ * d x z * d z y := Iff.rfl

/-- The constant $\rho$ of a suprametric is nonnegative. -/
lemma IsSuprametric.rho_nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) : 0 ≤ ρ := hd.1

/-- Every suprametric takes nonnegative values. -/
lemma IsSuprametric.nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (x y : X) :
    0 ≤ d x y := hd.2.1 x y

/-- A suprametric vanishes if and only if its arguments are equal. -/
lemma IsSuprametric.eq_zero_iff {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any suprametric space. -/
lemma IsSuprametric.self {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- Distinct points in a suprametric space have strictly positive distance. -/
lemma IsSuprametric.pos_of_ne {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- Symmetry of a suprametric. -/
lemma IsSuprametric.symm {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (x y : X) :
    d x y = d y x := hd.2.2.2.1 x y

/-- Relaxed suprametric triangle inequality with constant $\rho$. -/
lemma IsSuprametric.triangle {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (x y z : X) :
    d x y ≤ d x z + d z y + ρ * d x z * d z y := hd.2.2.2.2 x y z

/-- Monotonicity in the suprametric constant: if $d$ is a suprametric with constant $\rho$ and
$\rho \le \rho'$, then $d$ is also a suprametric with constant $\rho'$. -/
theorem IsSuprametric.mono_const {ρ ρ' : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (hρ : ρ ≤ ρ') : IsSuprametric ρ' d := by
  refine ⟨hd.rho_nonneg.trans hρ, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm, fun x y z ↦ ?_⟩
  have hprod : 0 ≤ d x z * d z y := mul_nonneg (hd.nonneg x z) (hd.nonneg z y)
  have hmul : ρ * (d x z * d z y) ≤ ρ' * (d x z * d z y) := mul_le_mul_of_nonneg_right hρ hprod
  linarith [hd.triangle x y z]

/-- Every metric space $(X, \mathrm{dist})$ is a suprametric space with constant $\rho = 0$. -/
theorem isSuprametric_dist [MetricSpace X] : IsSuprametric 0 (dist : X → X → ℝ) := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ ?_⟩
  simpa using dist_triangle x z y

/-- A function $d : X \times X \to \mathbb{R}$ is a suprametric with constant $\rho = 0$ if and
only if it satisfies the ordinary metric axioms. -/
theorem isSuprametric_zero_iff {d : X → X → ℝ} :
    IsSuprametric 0 d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ d x z + d z y := by
  simp [IsSuprametric]

end Definition

/-! ### Berzig Polynomial and Exponential Suprametric Constructions -/

section Constructions

variable {X : Type*}

/-- Berzig's quadratic-linear distance deformation
$\delta^\lambda(x, y) = d(x, y)(d(x, y) + \lambda)$ for $\lambda > 0$. -/
def mulAddDist (lam : ℝ) (d : X → X → ℝ) (x y : X) : ℝ := d x y * (d x y + lam)

/-- Definitional unfolding of `Suprametric.mulAddDist`. -/
lemma mulAddDist_def (lam : ℝ) (d : X → X → ℝ) :
    mulAddDist lam d = fun x y ↦ d x y * (d x y + lam) := rfl

/-- Pointwise evaluation of `Suprametric.mulAddDist`. -/
@[simp, grind =]
lemma mulAddDist_apply (lam : ℝ) (d : X → X → ℝ) (x y : X) :
    mulAddDist lam d x y = d x y * (d x y + lam) := rfl

/-- For any metric distance $d$ and $\lambda > 0$, `mulAddDist lam d` is a suprametric with
constant $\rho = 2 / \lambda^2$. -/
theorem isSuprametric_mulAddDist {lam : ℝ} (hlam : 0 < lam) {d : X → X → ℝ}
    (hd : IsSuprametric 0 d) : IsSuprametric (2 / lam ^ 2) (mulAddDist lam d) := by
  rw [isSuprametric_zero_iff] at hd
  rcases hd with ⟨hnonneg, heq, hsymm, htri⟩
  refine ⟨by positivity, fun x y ↦ mul_nonneg (hnonneg x y) (by linarith [hnonneg x y]),
    fun x y ↦ ?_, fun x y ↦ by simp [hsymm x y], fun x y z ↦ ?_⟩
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h0 | h1
      · exact (heq x y).mp h0
      · linarith [hnonneg x y]
    · intro h
      subst h
      simp [(heq x x).mpr rfl]
  · set a := d x z
    set b := d z y
    set c := d x y
    have ha : 0 ≤ a := hnonneg x z
    have hb : 0 ≤ b := hnonneg z y
    have hc : 0 ≤ c := hnonneg x y
    have hcab : c ≤ a + b := htri x y z
    have hmono : c * (c + lam) ≤ (a + b) * (a + b + lam) :=
      mul_le_mul hcab (by linarith) (by linarith) (by linarith)
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hprod : 2 * (a * b) ≤ (2 / lam ^ 2) * (a * (a + lam)) * (b * (b + lam)) := by
      have h1 : lam ^ 2 ≤ (a + lam) * (b + lam) := by nlinarith
      have h2 : 2 * (a * b) * lam ^ 2 ≤ 2 * (a * b) * ((a + lam) * (b + lam)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam2]
      linarith
    simp only [mulAddDist_apply]
    linarith [show (a + b) * (a + b + lam) = a * (a + lam) + b * (b + lam) + 2 * (a * b) by ring]

/-- When $\lambda \ge 1$ and $d$ is a metric distance, `mulAddDist lam d` is a suprametric with
Berzig's constant $\rho = 2 / \lambda$. -/
theorem isSuprametric_mulAddDist_of_one_le {lam : ℝ} (hlam : 1 ≤ lam) {d : X → X → ℝ}
    (hd : IsSuprametric 0 d) : IsSuprametric (2 / lam) (mulAddDist lam d) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  refine (isSuprametric_mulAddDist hlam_pos hd).mono_const ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) hlam_pos]
  nlinarith

/-- On any metric space $(X, \mathrm{dist})$ and $\lambda > 0$, `mulAddDist lam dist` is a
suprametric with constant $\rho = 2 / \lambda^2$. -/
theorem isSuprametric_mulAddDist_dist [MetricSpace X] {lam : ℝ} (hlam : 0 < lam) :
    IsSuprametric (2 / lam ^ 2) (mulAddDist lam (dist : X → X → ℝ)) :=
  isSuprametric_mulAddDist hlam isSuprametric_dist

/-- Berzig's exponential distance deformation $\delta_\alpha(x, y) = \alpha (e^{d(x, y)} - 1)$
for $\alpha > 0$. -/
noncomputable def expSubOneDist (α : ℝ) (d : X → X → ℝ) (x y : X) : ℝ :=
  α * (Real.exp (d x y) - 1)

/-- Definitional unfolding of `Suprametric.expSubOneDist`. -/
lemma expSubOneDist_def (α : ℝ) (d : X → X → ℝ) :
    expSubOneDist α d = fun x y ↦ α * (Real.exp (d x y) - 1) := rfl

/-- Pointwise evaluation of `Suprametric.expSubOneDist`. -/
@[simp, grind =]
lemma expSubOneDist_apply (α : ℝ) (d : X → X → ℝ) (x y : X) :
    expSubOneDist α d x y = α * (Real.exp (d x y) - 1) := rfl

/-- For any metric distance $d$ and $\alpha > 0$, `expSubOneDist α d` is a suprametric with
constant $\rho = 1 / \alpha$. -/
theorem isSuprametric_expSubOneDist {α : ℝ} (hα : 0 < α) {d : X → X → ℝ}
    (hd : IsSuprametric 0 d) : IsSuprametric (1 / α) (expSubOneDist α d) := by
  rw [isSuprametric_zero_iff] at hd
  rcases hd with ⟨hnonneg, heq, hsymm, htri⟩
  refine ⟨by positivity, fun x y ↦ mul_nonneg hα.le (by linarith [Real.one_le_exp (hnonneg x y)]),
    fun x y ↦ ?_, fun x y ↦ by simp [hsymm x y], fun x y z ↦ ?_⟩
  · simp only [expSubOneDist_apply, mul_eq_zero, hα.ne', false_or, sub_eq_zero, Real.exp_eq_one_iff]
    exact heq x y
  · have hcab : d x y ≤ d x z + d z y := htri x y z
    have hexp : Real.exp (d x y) ≤ Real.exp (d x z) * Real.exp (d z y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hcab
    have hcancel : (1 / α) * (α * (Real.exp (d x z) - 1)) * (α * (Real.exp (d z y) - 1)) =
        α * ((Real.exp (d x z) - 1) * (Real.exp (d z y) - 1)) := by
      field_simp [hα.ne']
    simp only [expSubOneDist_apply]
    rw [hcancel]
    have hring :
        α * (Real.exp (d x z) - 1) + α * (Real.exp (d z y) - 1) +
          α * ((Real.exp (d x z) - 1) * (Real.exp (d z y) - 1)) =
        α * (Real.exp (d x z) * Real.exp (d z y) - 1) := by ring
    rw [hring]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le

/-- On any metric space $(X, \mathrm{dist})$ and $\alpha > 0$, `expSubOneDist α dist` is a
suprametric with constant $\rho = 1 / \alpha$. -/
theorem isSuprametric_expSubOneDist_dist [MetricSpace X] {α : ℝ} (hα : 0 < α) :
    IsSuprametric (1 / α) (expSubOneDist α (dist : X → X → ℝ)) :=
  isSuprametric_expSubOneDist hα isSuprametric_dist

end Constructions

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Sequences

variable {X : Type*}

/-- Sequential convergence $u_n \to x$ with respect to a distance function $d$:
$\lim_{n \to \infty} d(u_n, x) = 0$. -/
def ConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0)

/-- Definitional unfolding of `Suprametric.ConvergesTo`. -/
lemma convergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    ConvergesTo d u x = Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) := rfl

/-- Unfolding characterization of `Suprametric.ConvergesTo`. -/
@[simp, grind =]
lemma convergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) := Iff.rfl

/-- Epsilon-index characterization of `Suprametric.ConvergesTo` for nonnegative $d$. -/
theorem IsSuprametric.convergesTo_iff_eps {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hd.nonneg (u n) x)] using hN n hn
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hd.nonneg (u n) x)] using hN n hn

/-- A constant sequence converges to its constant value in any suprametric space. -/
theorem IsSuprametric.convergesTo_const {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (x : X) :
    ConvergesTo d (fun _ ↦ x) x := by
  simp [ConvergesTo, hd.self x]

/-- Limits of sequences in a suprametric space are unique (Hausdorff property). -/
theorem IsSuprametric.convergesTo_unique {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {u : ℕ → X} {x y : X} (hx : ConvergesTo d u x) (hy : ConvergesTo d u y) : x = y := by
  by_contra hxy
  have hpos : 0 < d x y := hd.pos_of_ne hxy
  have h1 : Tendsto (fun n ↦ d x (u n)) atTop (𝓝 0) := by
    simpa [hd.symm x] using hx
  have hsum :
      Tendsto (fun n ↦ d x (u n) + d (u n) y + ρ * d x (u n) * d (u n) y) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ ρ * d x (u n) * d (u n) y) atTop (𝓝 (ρ * 0 * 0)) :=
      (tendsto_const_nhds.mul h1).mul hy
    simpa using (h1.add hy).add hmul
  have hle : d x y ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsum
      (Eventually.of_forall fun n ↦ hd.triangle x y (u n))
  linarith

/-- Shifting a convergent sequence preserves convergence to the same limit. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : ConvergesTo d u x) (k : ℕ) : ConvergesTo d (fun n ↦ u (n + k)) x :=
  hu.comp (tendsto_add_atTop_nat k)

/-- A sequence is $d$-Cauchy if $\forall \varepsilon > 0, \exists N, \forall m, n \ge N,
d(u_m, u_n) < \varepsilon$. -/
def IsCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε

/-- Definitional unfolding of `Suprametric.IsCauchySeq`. -/
lemma isCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsCauchySeq d u = ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := rfl

/-- Unfolding characterization of `Suprametric.IsCauchySeq`. -/
@[simp, grind =]
lemma isCauchySeq_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := Iff.rfl

/-- Every convergent sequence in a suprametric space is $d$-Cauchy. -/
theorem IsSuprametric.isCauchySeq_of_convergesTo {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {u : ℕ → X} {x : X} (hu : ConvergesTo d u x) : IsCauchySeq d u := by
  intro ε hε
  have hρ1 : 0 < ρ + 1 := by linarith [hd.rho_nonneg]
  set δ := min (ε / 3) (1 / (ρ + 1))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one hρ1)
  rcases (hd.convergesTo_iff_eps).mp hu δ hδ with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' : d (u m) x < δ := hN m hm
  have hn' : d x (u n) < δ := by rw [hd.symm]; exact hN n hn
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : ρ * δ ≤ 1 := by
    have hle : δ ≤ 1 / (ρ + 1) := min_le_right _ _
    rw [le_div_iff₀ hρ1] at hle
    nlinarith [hd.rho_nonneg]
  calc
    d (u m) (u n) ≤ d (u m) x + d x (u n) + ρ * d (u m) x * d x (u n) := hd.triangle _ _ _
    _ < δ + δ + (ρ * δ) * δ := by
      have hmul : ρ * d (u m) x * d x (u n) ≤ (ρ * δ) * δ := by
        have h1 : ρ * d (u m) x ≤ ρ * δ := mul_le_mul_of_nonneg_left hm'.le hd.rho_nonneg
        exact mul_le_mul h1 hn'.le (hd.nonneg x (u n)) (mul_nonneg hd.rho_nonneg hδ.le)
      linarith
    _ ≤ δ + δ + 1 * δ := by nlinarith [hδ.le]
    _ = 3 * δ := by ring
    _ ≤ ε := by linarith

/-- A suprametric space $(X, d)$ is *complete* if every $d$-Cauchy sequence in $X$ converges to some
point of $X$. -/
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x

/-- Definitional unfolding of `Suprametric.IsComplete`. -/
lemma isComplete_def (d : X → X → ℝ) :
    IsComplete d = ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x := rfl

/-- Unfolding characterization of `Suprametric.IsComplete`. -/
@[simp, grind =]
lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x := Iff.rfl

end Sequences

/-! ### Canonical Induced Metric $D(x, y) = d(x, y) / (1 + \rho \, d(x, y))$ -/

section InducedMetric

universe u
variable {X : Type u}

/-- Canonical bounded metric distance $D(x, y) = \frac{d(x, y)}{1 + \rho \, d(x, y)}$ associated
to a suprametric $d$ with constant $\rho \ge 0$. -/
noncomputable def inducedMetricDist (ρ : ℝ) (d : X → X → ℝ) (x y : X) : ℝ :=
  d x y / (1 + ρ * d x y)

/-- Definitional unfolding of `Suprametric.inducedMetricDist`. -/
lemma inducedMetricDist_def (ρ : ℝ) (d : X → X → ℝ) :
    inducedMetricDist ρ d = fun x y ↦ d x y / (1 + ρ * d x y) := rfl

/-- Pointwise evaluation of `Suprametric.inducedMetricDist`. -/
@[simp, grind =]
lemma inducedMetricDist_apply (ρ : ℝ) (d : X → X → ℝ) (x y : X) :
    inducedMetricDist ρ d x y = d x y / (1 + ρ * d x y) := rfl

private lemma inducedMetricDist_denom_pos {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (x y : X) : 0 < 1 + ρ * d x y := by
  linarith [mul_nonneg hd.rho_nonneg (hd.nonneg x y)]

/-- Nonnegativity of `inducedMetricDist`. -/
theorem IsSuprametric.inducedMetricDist_nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (x y : X) : 0 ≤ inducedMetricDist ρ d x y :=
  div_nonneg (hd.nonneg x y) (inducedMetricDist_denom_pos hd x y).le

/-- Upper bound `inducedMetricDist ρ d x y ≤ d x y`. -/
theorem IsSuprametric.inducedMetricDist_le {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (x y : X) : inducedMetricDist ρ d x y ≤ d x y := by
  rw [inducedMetricDist_apply, div_le_iff₀ (inducedMetricDist_denom_pos hd x y)]
  have h1 : 1 ≤ 1 + ρ * d x y := by linarith [mul_nonneg hd.rho_nonneg (hd.nonneg x y)]
  calc
    d x y = d x y * 1 := (mul_one _).symm
    _ ≤ d x y * (1 + ρ * d x y) := mul_le_mul_of_nonneg_left h1 (hd.nonneg x y)

/-- Vanishing characterization of `inducedMetricDist`. -/
theorem IsSuprametric.inducedMetricDist_eq_zero_iff {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {x y : X} : inducedMetricDist ρ d x y = 0 ↔ x = y := by
  rw [inducedMetricDist_apply, div_eq_zero_iff, hd.eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (inducedMetricDist_denom_pos hd x y).ne', fun h ↦ Or.inl h⟩

/-- Symmetry of `inducedMetricDist`. -/
theorem IsSuprametric.inducedMetricDist_symm {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (x y : X) : inducedMetricDist ρ d x y = inducedMetricDist ρ d y x := by
  simp [inducedMetricDist_apply, hd.symm x y]

private lemma div_one_add_mul_mono {ρ s t : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (1 + ρ * s) ≤ t / (1 + ρ * t) := by
  have h1 : 0 < 1 + ρ * s := by nlinarith
  have h2 : 0 < 1 + ρ * t := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Ordinary triangle inequality for `inducedMetricDist ρ d` on any suprametric space $(X, d)$. -/
theorem IsSuprametric.inducedMetricDist_triangle {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (x y z : X) :
    inducedMetricDist ρ d x y ≤ inducedMetricDist ρ d x z + inducedMetricDist ρ d z y := by
  set a := d x z
  set b := d z y
  set c := d x y
  have ha : 0 ≤ a := hd.nonneg x z
  have hb : 0 ≤ b := hd.nonneg z y
  have hc : 0 ≤ c := hd.nonneg x y
  have hρ : 0 ≤ ρ := hd.rho_nonneg
  have htri : c ≤ a + b + ρ * a * b := hd.triangle x y z
  have hmono : c / (1 + ρ * c) ≤ (a + b + ρ * a * b) / (1 + ρ * (a + b + ρ * a * b)) :=
    div_one_add_mul_mono hρ hc htri
  have ha1 : 0 < 1 + ρ * a := by nlinarith
  have hb1 : 0 < 1 + ρ * b := by nlinarith
  have hfac : 1 + ρ * (a + b + ρ * a * b) = (1 + ρ * a) * (1 + ρ * b) := by ring
  simp only [inducedMetricDist_apply]
  calc
    c / (1 + ρ * c) ≤ (a + b + ρ * a * b) / ((1 + ρ * a) * (1 + ρ * b)) := by
      rwa [hfac] at hmono
    _ ≤ (a * (1 + ρ * b) + b * (1 + ρ * a)) / ((1 + ρ * a) * (1 + ρ * b)) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos ha1 hb1).le
      nlinarith [mul_nonneg hρ (mul_nonneg ha hb)]
    _ = a / (1 + ρ * a) + b / (1 + ρ * b) := by
      rw [div_add_div _ _ ha1.ne' hb1.ne']
      ring

/-- `inducedMetricDist ρ d` satisfies all ordinary metric axioms (`IsSuprametric 0`). -/
theorem IsSuprametric.isSuprametric_zero_inducedMetricDist {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) : IsSuprametric 0 (inducedMetricDist ρ d) :=
  isSuprametric_zero_iff.mpr
    ⟨hd.inducedMetricDist_nonneg, fun _ _ ↦ hd.inducedMetricDist_eq_zero_iff,
      hd.inducedMetricDist_symm, hd.inducedMetricDist_triangle⟩

/-- Sequential convergence in $d$ is equivalent to sequential convergence in
`inducedMetricDist ρ d`. -/
theorem IsSuprametric.convergesTo_inducedMetricDist_iff {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ ConvergesTo (inducedMetricDist ρ d) u x := by
  rw [hd.convergesTo_iff_eps, hd.isSuprametric_zero_inducedMetricDist.convergesTo_iff_eps]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ (hd.inducedMetricDist_le (u n) x).trans_lt (hN n hn)⟩
  · have hρ2 : 0 < 2 * (ρ + 1) := by linarith [hd.rho_nonneg]
    set δ := min (ε / 2) (1 / (2 * (ρ + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one hρ2)
    rcases h δ hδ with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : d (u n) x / (1 + ρ * d (u n) x) < δ := hN n hn
    have hden : 0 < 1 + ρ * d (u n) x := inducedMetricDist_denom_pos hd (u n) x
    rw [div_lt_iff₀ hden] at hlt
    have hρδ : ρ * δ ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * (ρ + 1)) := min_le_right _ _
      rw [le_div_iff₀ hρ2] at h1
      nlinarith [hd.rho_nonneg]
    have h2 : d (u n) x * (1 - ρ * δ) < δ := by nlinarith
    have h3 : d (u n) x * (1 / 2) ≤ d (u n) x * (1 - ρ * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (hd.nonneg (u n) x)
    linarith [show δ ≤ ε / 2 from min_le_left _ _]

/-- Cauchy sequences for $d$ coincide with Cauchy sequences for `inducedMetricDist ρ d`. -/
theorem IsSuprametric.isCauchySeq_inducedMetricDist_iff {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) {u : ℕ → X} :
    IsCauchySeq d u ↔ IsCauchySeq (inducedMetricDist ρ d) u := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ (hd.inducedMetricDist_le (u m) (u n)).trans_lt (hN m hm n hn)⟩
  · have hρ2 : 0 < 2 * (ρ + 1) := by linarith [hd.rho_nonneg]
    set δ := min (ε / 2) (1 / (2 * (ρ + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one hρ2)
    rcases h δ hδ with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : d (u m) (u n) / (1 + ρ * d (u m) (u n)) < δ := hN m hm n hn
    have hden : 0 < 1 + ρ * d (u m) (u n) := inducedMetricDist_denom_pos hd (u m) (u n)
    rw [div_lt_iff₀ hden] at hlt
    have hρδ : ρ * δ ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * (ρ + 1)) := min_le_right _ _
      rw [le_div_iff₀ hρ2] at h1
      nlinarith [hd.rho_nonneg]
    have h2 : d (u m) (u n) * (1 - ρ * δ) < δ := by nlinarith
    have h3 : d (u m) (u n) * (1 / 2) ≤ d (u m) (u n) * (1 - ρ * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (hd.nonneg (u m) (u n))
    linarith [show δ ≤ ε / 2 from min_le_left _ _]

/-- Completeness of $(X, d)$ is equivalent to completeness of
$(X, \mathrm{inducedMetricDist}\ \rho\ d)$. -/
theorem IsSuprametric.isComplete_inducedMetricDist_iff {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) : IsComplete d ↔ IsComplete (inducedMetricDist ρ d) := by
  simp only [IsComplete, ← hd.isCauchySeq_inducedMetricDist_iff,
    ← hd.convergesTo_inducedMetricDist_iff]

/-- Completeness of a metric space transfers to Berzig's quadratic-linear suprametric
`mulAddDist lam dist`. -/
theorem isComplete_mulAddDist [MetricSpace X] [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam) :
    IsComplete (mulAddDist lam (dist : X → X → ℝ)) := by
  intro u hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu (ε * lam) (mul_pos hε hlam) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : dist (u m) (u n) * (dist (u m) (u n) + lam) < ε * lam := hN m hm n hn
    have hle : dist (u m) (u n) * lam ≤ dist (u m) (u n) * (dist (u m) (u n) + lam) :=
      mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := u m) (y := u n)]) dist_nonneg
    exact lt_of_mul_lt_mul_right (hle.trans_lt hlt) hlam.le
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [convergesTo_iff]
  have hd0 : Tendsto (fun n ↦ dist (u n) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have h0 : Tendsto (fun n ↦ dist (u n) x * (dist (u n) x + lam)) atTop (𝓝 (0 * (0 + lam))) :=
    hd0.mul (hd0.add tendsto_const_nhds)
  simpa using h0

/-- Completeness of a metric space transfers to Berzig's exponential suprametric
`expSubOneDist α dist`. -/
theorem isComplete_expSubOneDist [MetricSpace X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) :
    IsComplete (expSubOneDist α (dist : X → X → ℝ)) := by
  intro u hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu (α * ε) (mul_pos hα hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : α * (Real.exp (dist (u m) (u n)) - 1) < α * ε := hN m hm n hn
    have hexp : Real.exp (dist (u m) (u n)) - 1 < ε := lt_of_mul_lt_mul_left hlt hα.le
    linarith [Real.add_one_le_exp (dist (u m) (u n))]
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [convergesTo_iff]
  have hd0 : Tendsto (fun n ↦ dist (u n) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  have h0 : Tendsto (fun n ↦ α * (Real.exp (dist (u n) x) - 1)) atTop
      (𝓝 (α * (Real.exp 0 - 1))) :=
    tendsto_const_nhds.mul
      (((Real.continuous_exp.tendsto 0).comp hd0).sub tendsto_const_nhds)
  simpa using h0

/-- Canonical type synonym for $X$ equipped with the `MetricSpace` induced by
`Suprametric.inducedMetricDist ρ d`. -/
def InducedMetric {X : Type u} (_ρ : ℝ) (_d : X → X → ℝ) : Type u := X

/-- Canonical equivalence from $X$ to `Suprametric.InducedMetric ρ d`. -/
def toInducedMetric (ρ : ℝ) (d : X → X → ℝ) : X ≃ InducedMetric ρ d := Equiv.refl X

/-- Canonical equivalence from `Suprametric.InducedMetric ρ d` back to $X$. -/
def ofInducedMetric (ρ : ℝ) (d : X → X → ℝ) : InducedMetric ρ d ≃ X := Equiv.refl X

@[simp, grind =] lemma toInducedMetric_symm (ρ : ℝ) (d : X → X → ℝ) :
    (toInducedMetric ρ d).symm = ofInducedMetric ρ d := rfl

@[simp, grind =] lemma ofInducedMetric_symm (ρ : ℝ) (d : X → X → ℝ) :
    (ofInducedMetric ρ d).symm = toInducedMetric ρ d := rfl

@[simp, grind =] lemma toInducedMetric_ofInducedMetric (ρ : ℝ) (d : X → X → ℝ)
    (x : InducedMetric ρ d) : toInducedMetric ρ d (ofInducedMetric ρ d x) = x := rfl

@[simp, grind =] lemma ofInducedMetric_toInducedMetric (ρ : ℝ) (d : X → X → ℝ) (x : X) :
    ofInducedMetric ρ d (toInducedMetric ρ d x) = x := rfl

instance instNonemptyInducedMetric (ρ : ℝ) (d : X → X → ℝ) [Nonempty X] :
    Nonempty (InducedMetric ρ d) :=
  (ofInducedMetric ρ d).nonempty

instance instNontrivialInducedMetric (ρ : ℝ) (d : X → X → ℝ) [Nontrivial X] :
    Nontrivial (InducedMetric ρ d) :=
  (toInducedMetric ρ d).injective.nontrivial

instance instCountableInducedMetric (ρ : ℝ) (d : X → X → ℝ) [Countable X] :
    Countable (InducedMetric ρ d) :=
  (ofInducedMetric ρ d).injective.countable

/-- Canonical `MetricSpace` structure on `Suprametric.InducedMetric ρ d`. -/
@[instance_reducible]
noncomputable def metricSpaceInducedMetric {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) :
    MetricSpace (InducedMetric ρ d) where
  dist x y := inducedMetricDist ρ d (ofInducedMetric ρ d x) (ofInducedMetric ρ d y)
  dist_self x := by simp [hd.self]
  dist_comm x y := hd.inducedMetricDist_symm _ _
  dist_triangle x y z := hd.inducedMetricDist_triangle _ _ _
  eq_of_dist_eq_zero h :=
    (ofInducedMetric ρ d).injective (hd.inducedMetricDist_eq_zero_iff.mp h)

/-- Completeness of `Suprametric.InducedMetric ρ d` under `metricSpaceInducedMetric` whenever
$(X, d)$ is complete. -/
theorem completeSpace_inducedMetric {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (hcomp : IsComplete d) :
    @CompleteSpace (InducedMetric ρ d) (metricSpaceInducedMetric hd).toUniformSpace := by
  let _ : MetricSpace (InducedMetric ρ d) := metricSpaceInducedMetric hd
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : IsCauchySeq (inducedMetricDist ρ d) (fun n ↦ ofInducedMetric ρ d (u n)) := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  rcases (hd.isComplete_inducedMetricDist_iff.mp hcomp) _ hu' with ⟨x, hx⟩
  refine ⟨toInducedMetric ρ d x, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact hx

/-! ### Berzig's Banach Contraction Principle in Suprametric Spaces -/

/-- Berzig's contraction mapping theorem: every strict contraction $T : X \to X$ on a nonempty
complete suprametric space $(X, d)$ has a unique fixed point $x^* \in X$, and the Picard iterates
$T^n x_0$ converge to $x^*$ for every $x_0 \in X$. -/
theorem IsSuprametric.existsUnique_fixedPoint_of_contraction [Nonempty X] {ρ : ℝ}
    {d : X → X → ℝ} (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {T : X → X} (hT : ∀ x y, d (T x) (T y) ≤ α * d x y) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ T^[n] x₀) xstar := by
  have hstep : ∀ x₀ : X, ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ α ^ n * d x₀ (T x₀) := by
    intro x₀ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        d (T (T^[n] x₀)) (T (T^[n + 1] x₀)) ≤ α * d (T^[n] x₀) (T^[n + 1] x₀) := hT _ _
        _ ≤ α * (α ^ n * d x₀ (T x₀)) := mul_le_mul_of_nonneg_left ih hα0
        _ = α ^ (n + 1) * d x₀ (T x₀) := by ring
  have hprod : ∀ x₀ : X, ∀ n p : ℕ,
      1 + ρ * d (T^[n] x₀) (T^[n + p] x₀) ≤
        ∏ k ∈ Finset.Ico n (n + p), (1 + ρ * d (T^[k] x₀) (T^[k + 1] x₀)) := by
    intro x₀ n p
    induction p with
    | zero =>
      simp [hd.self]
    | succ p ih =>
      rw [Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right n p)]
      have htri := hd.triangle (T^[n] x₀) (T^[n + p + 1] x₀) (T^[n + p] x₀)
      have hnn : 0 ≤ 1 + ρ * d (T^[n + p] x₀) (T^[n + p + 1] x₀) :=
        (inducedMetricDist_denom_pos hd _ _).le
      calc
        1 + ρ * d (T^[n] x₀) (T^[n + p + 1] x₀)
            ≤ 1 + ρ * (d (T^[n] x₀) (T^[n + p] x₀) + d (T^[n + p] x₀) (T^[n + p + 1] x₀) +
                ρ * d (T^[n] x₀) (T^[n + p] x₀) * d (T^[n + p] x₀) (T^[n + p + 1] x₀)) := by
              nlinarith [hd.rho_nonneg]
        _ = (1 + ρ * d (T^[n] x₀) (T^[n + p] x₀)) *
              (1 + ρ * d (T^[n + p] x₀) (T^[n + p + 1] x₀)) := by ring
        _ ≤ (∏ k ∈ Finset.Ico n (n + p), (1 + ρ * d (T^[k] x₀) (T^[k + 1] x₀))) *
              (1 + ρ * d (T^[n + p] x₀) (T^[n + p + 1] x₀)) :=
            mul_le_mul_of_nonneg_right ih hnn
  have hexists : ∀ x₀ : X, ∃ xstar : X,
      T xstar = xstar ∧ ConvergesTo d (fun n ↦ T^[n] x₀) xstar := by
    intro x₀
    have hcauchy : IsCauchySeq d (fun n ↦ T^[n] x₀) := by
      intro ε hε
      by_cases hρ0 : ρ = 0
      · have hmetric : IsSuprametric 0 d := hρ0 ▸ hd
        rcases isSuprametric_zero_iff.mp hmetric with ⟨_, _, hsymm, htri⟩
        have hgeom : Tendsto (fun n : ℕ ↦ α ^ n * (d x₀ (T x₀) / (1 - α))) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul tendsto_const_nhds
        rcases (Metric.tendsto_atTop.mp hgeom) ε hε with ⟨N, hN⟩
        have hbound : ∀ n p : ℕ, d (T^[n] x₀) (T^[n + p] x₀) ≤
            ((α ^ n - α ^ (n + p)) / (1 - α)) * d x₀ (T x₀) := by
          intro n p
          induction p with
          | zero => simp [hmetric.self]
          | succ p ih =>
            have h1 : (1 - α) ≠ 0 := by linarith
            calc
              d (T^[n] x₀) (T^[n + p + 1] x₀)
                  ≤ d (T^[n] x₀) (T^[n + p] x₀) + d (T^[n + p] x₀) (T^[n + p + 1] x₀) :=
                    htri _ _ _
              _ ≤ ((α ^ n - α ^ (n + p)) / (1 - α)) * d x₀ (T x₀) +
                    α ^ (n + p) * d x₀ (T x₀) := add_le_add ih (hstep x₀ (n + p))
              _ = ((α ^ n - α ^ (n + (p + 1))) / (1 - α)) * d x₀ (T x₀) := by
                rw [Nat.add_succ, pow_succ]
                field_simp [h1]
                ring
        have hbound' : ∀ n p : ℕ,
            d (T^[n] x₀) (T^[n + p] x₀) ≤ α ^ n * (d x₀ (T x₀) / (1 - α)) := by
          intro n p
          have h1 : 0 < 1 - α := by linarith
          calc
            d (T^[n] x₀) (T^[n + p] x₀) ≤ ((α ^ n - α ^ (n + p)) / (1 - α)) * d x₀ (T x₀) :=
              hbound n p
            _ ≤ (α ^ n / (1 - α)) * d x₀ (T x₀) := by
              refine mul_le_mul_of_nonneg_right ?_ (hmetric.nonneg x₀ (T x₀))
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0 (n + p)]) h1.le
            _ = α ^ n * (d x₀ (T x₀) / (1 - α)) := by ring
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        wlog hmn : m ≤ n generalizing m n
        · rw [hsymm]; exact this n hn m hm (le_of_not_ge hmn)
        rcases Nat.exists_eq_add_of_le hmn with ⟨p, rfl⟩
        have hnonneg_rhs : 0 ≤ α ^ m * (d x₀ (T x₀) / (1 - α)) :=
          mul_nonneg (pow_nonneg hα0 m) (div_nonneg (hmetric.nonneg x₀ (T x₀)) (by linarith))
        have hlt := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_rhs] at hlt
        exact (hbound' m p).trans_lt hlt
      · have hρpos : 0 < ρ := lt_of_le_of_ne hd.rho_nonneg (Ne.symm hρ0)
        set C := ρ * d x₀ (T x₀) / (1 - α)
        have hC : 0 ≤ C := div_nonneg (mul_nonneg hd.rho_nonneg (hd.nonneg x₀ (T x₀))) (by linarith)
        have hlim : Tendsto (fun n : ℕ ↦ (Real.exp (α ^ n * C) - 1) / ρ) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ α ^ n * C) atTop (𝓝 (0 * C)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul tendsto_const_nhds
          simp only [zero_mul] at h1
          have h2 : Tendsto (fun n : ℕ ↦ (Real.exp (α ^ n * C) - 1) / ρ) atTop
              (𝓝 ((Real.exp 0 - 1) / ρ)) :=
            (((Real.continuous_exp.tendsto 0).comp h1).sub tendsto_const_nhds).div_const ρ
          simpa using h2
        rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        wlog hmn : m ≤ n generalizing m n
        · rw [hd.symm]; exact this n hn m hm (le_of_not_ge hmn)
        rcases Nat.exists_eq_add_of_le hmn with ⟨p, rfl⟩
        have hsum_exact :
            ∑ k ∈ Finset.Ico m (m + p), ρ * d (T^[k] x₀) (T^[k + 1] x₀) ≤
              (α ^ m - α ^ (m + p)) * C := by
          clear hm hn hmn
          induction p with
          | zero => simp
          | succ p ih =>
            rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right m p)]
            have hk := mul_le_mul_of_nonneg_left (hstep x₀ (m + p)) hd.rho_nonneg
            have h1 : (1 - α) ≠ 0 := by linarith
            have hid : (α ^ m - α ^ (m + p)) * C + ρ * (α ^ (m + p) * d x₀ (T x₀)) =
                (α ^ m - α ^ (m + p + 1)) * C := by
              dsimp [C]
              rw [pow_succ]
              field_simp [h1]
              ring
            rw [Nat.add_succ] at hid
            linarith
        have hsum_bound :
            ∑ k ∈ Finset.Ico m (m + p), ρ * d (T^[k] x₀) (T^[k + 1] x₀) ≤ α ^ m * C := by
          calc
            ∑ k ∈ Finset.Ico m (m + p), ρ * d (T^[k] x₀) (T^[k + 1] x₀)
                ≤ (α ^ m - α ^ (m + p)) * C := hsum_exact
            _ ≤ α ^ m * C := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hα0 (m + p)]) hC
        have hexp_bound : 1 + ρ * d (T^[m] x₀) (T^[m + p] x₀) ≤ Real.exp (α ^ m * C) := by
          calc
            1 + ρ * d (T^[m] x₀) (T^[m + p] x₀)
                ≤ ∏ k ∈ Finset.Ico m (m + p), (1 + ρ * d (T^[k] x₀) (T^[k + 1] x₀)) :=
                  hprod x₀ m p
            _ ≤ ∏ k ∈ Finset.Ico m (m + p), Real.exp (ρ * d (T^[k] x₀) (T^[k + 1] x₀)) := by
              refine Finset.induction_on (Finset.Ico m (m + p)) (by simp) fun a s ha ihs ↦ ?_
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (by linarith [Real.add_one_le_exp (ρ * d (T^[a] x₀) (T^[a + 1] x₀))])
                ihs (Finset.prod_nonneg fun k _ ↦ (inducedMetricDist_denom_pos hd _ _).le)
                (Real.exp_nonneg _)
            _ = Real.exp (∑ k ∈ Finset.Ico m (m + p), ρ * d (T^[k] x₀) (T^[k + 1] x₀)) := by
              rw [Real.exp_sum]
            _ ≤ Real.exp (α ^ m * C) := Real.exp_le_exp.mpr hsum_bound
        have hd_bound : d (T^[m] x₀) (T^[m + p] x₀) ≤ (Real.exp (α ^ m * C) - 1) / ρ := by
          rw [le_div_iff₀ hρpos]
          linarith
        have hrhs_nn : 0 ≤ (Real.exp (α ^ m * C) - 1) / ρ :=
          div_nonneg (by linarith [Real.one_le_exp (mul_nonneg (pow_nonneg hα0 m) hC)]) hρpos.le
        have hlt := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hrhs_nn] at hlt
        exact hd_bound.trans_lt hlt
    rcases hcomp _ hcauchy with ⟨xstar, hxstar⟩
    refine ⟨xstar, ?_, hxstar⟩
    have hshift : ConvergesTo d (fun n ↦ T^[n + 1] x₀) xstar := hxstar.shift 1
    have hTlim : ConvergesTo d (fun n ↦ T^[n + 1] x₀) (T xstar) := by
      rw [hd.convergesTo_iff_eps] at hxstar ⊢
      intro ε hε
      by_cases hα0' : α = 0
      · rcases hxstar ε hε with ⟨N, _⟩
        refine ⟨N, fun n _ ↦ ?_⟩
        rw [Function.iterate_succ_apply']
        have hle := hT (T^[n] x₀) xstar
        rw [hα0', zero_mul] at hle
        exact hle.trans_lt hε
      · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
        rcases hxstar (ε / α) (div_pos hε hαpos) with ⟨N, hN⟩
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Function.iterate_succ_apply']
        calc
          d (T (T^[n] x₀)) (T xstar) ≤ α * d (T^[n] x₀) xstar := hT _ _
          _ < α * (ε / α) := mul_lt_mul_of_pos_left (hN n hn) hαpos
          _ = ε := mul_div_cancel₀ ε hαpos.ne'
    exact hd.convergesTo_unique hTlim hshift
  have hunique : ∀ x y : X, T x = x → T y = y → x = y := by
    intro x y hx hy
    by_contra hxy
    have hpos : 0 < d x y := hd.pos_of_ne hxy
    have hle : d x y ≤ α * d x y := by
      calc
        d x y = d (T x) (T y) := by rw [hx, hy]
        _ ≤ α * d x y := hT x y
    nlinarith
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases hexists x₀ with ⟨xstar, hfix, _⟩
  refine ⟨xstar, ⟨hfix, fun y₀ ↦ ?_⟩, fun y ⟨hyfix, _⟩ ↦ hunique y xstar hyfix hfix⟩
  rcases hexists y₀ with ⟨ystar, hyfix, hyconv⟩
  rwa [hunique ystar xstar hyfix hfix] at hyconv

end InducedMetric

end Suprametric
