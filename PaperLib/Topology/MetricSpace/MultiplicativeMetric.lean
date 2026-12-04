module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Multiplicative Metric Spaces

This module develops the basic theory of multiplicative metric spaces introduced by
Bashirov, Kurpinar, and Özyapıcı (2008), under standard Lean axioms.

## Main declarations

- `Metric.IsMultiplicativeMetric`: the axioms of a multiplicative metric
  $d : X \to X \to \mathbb{R}$, together with basic positivity, symmetry, and multiplicative
  triangle inequality projections.
- `Metric.closedMulBall`: closed multiplicative balls $\{x \in X \mid d(x_0, x) \le \gamma\}$,
  along with center membership, emptiness for $\gamma < 1$, and radius monotonicity.
- `Metric.MulConvergesTo`, `Metric.IsMulCauchySeq`, `Metric.IsMulComplete`: sequential convergence,
  Cauchy sequences, and completeness in multiplicative metric spaces, including uniqueness of
  limits, Cauchyness of convergent sequences, and closedness of `Metric.closedMulBall`.
- `Metric.mulMetricOfMetric`: the canonical exponential multiplicative metric
  $d(x, y) = \exp(\mathrm{dist}(x, y))$ on any `MetricSpace`, with equivalences for convergence,
  Cauchy sequences, and completeness, plus the negative witness
  `Metric.not_isMultiplicativeMetric_const_one`.
-/

public section

namespace Metric

open Filter Set
open scoped Topology

private lemma tendsto_one_iff_lt_one_add {u : ℕ → ℝ} (hu : ∀ k, 1 ≤ u k) :
    Tendsto u atTop (𝓝 1) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k, N ≤ k → u k < 1 + ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist := hN k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu k))] at hdist
    linarith
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu k))]
    linarith [hN k hk]

private lemma exists_pos_one_add_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (1 + δ) * (1 + δ) ≤ 1 + ε := by
  let δ : ℝ := min 1 (ε / 3)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h3 : δ ≤ ε / 3 := min_le_right _ _
  have hsq : δ * δ ≤ δ := by nlinarith
  exact ⟨δ, hδ, by nlinarith⟩

variable {X : Type*}

/-! ### Multiplicative Metric Axioms and Basic Projections -/

/-- A function $d : X \to X \to \mathbb{R}$ is a *multiplicative metric* on $X$ if $1 \le d(x, y)$
for all $x, y$, $d(x, y) = 1 \leftrightarrow x = y$, $d$ is symmetric, and $d$ satisfies the
multiplicative triangle inequality $d(x, z) \le d(x, y) \cdot d(y, z)$. -/
def IsMultiplicativeMetric (d : X → X → ℝ) : Prop :=
  (∀ x y, 1 ≤ d x y) ∧ (∀ x y, d x y = 1 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y * d y z)

/-- Definitional unfolding of `IsMultiplicativeMetric`. -/
lemma isMultiplicativeMetric_def (d : X → X → ℝ) :
    IsMultiplicativeMetric d = ((∀ x y, 1 ≤ d x y) ∧ (∀ x y, d x y = 1 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y * d y z)) := by rfl

/-- Unfolding characterization of `IsMultiplicativeMetric`. -/
@[grind =]
lemma isMultiplicativeMetric_iff {d : X → X → ℝ} :
    IsMultiplicativeMetric d ↔ (∀ x y, 1 ≤ d x y) ∧ (∀ x y, d x y = 1 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y * d y z) := Iff.rfl

/-- Every multiplicative metric is bounded below by $1$. -/
lemma IsMultiplicativeMetric.one_le {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    1 ≤ d x y := hd.1 x y

/-- Every multiplicative metric takes strictly positive values. -/
lemma IsMultiplicativeMetric.pos {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    0 < d x y := lt_of_lt_of_le zero_lt_one (hd.one_le x y)

/-- Every multiplicative metric takes nonnegative values. -/
lemma IsMultiplicativeMetric.nonneg {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    0 ≤ d x y := (hd.pos x y).le

/-- A multiplicative metric equals $1$ at $(x, y)$ if and only if $x = y$. -/
lemma IsMultiplicativeMetric.eq_one_iff {d : X → X → ℝ} (hd : IsMultiplicativeMetric d)
    {x y : X} : d x y = 1 ↔ x = y := hd.2.1 x y

/-- Diagonal identity $d(x, x) = 1$ for a multiplicative metric. -/
lemma IsMultiplicativeMetric.self {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x : X) :
    d x x = 1 := hd.eq_one_iff.mpr rfl

/-- Distinct points have multiplicative distance strictly greater than $1$. -/
lemma IsMultiplicativeMetric.gt_one_of_ne {d : X → X → ℝ} (hd : IsMultiplicativeMetric d)
    {x y : X} (hxy : x ≠ y) : 1 < d x y :=
  lt_of_le_of_ne (hd.one_le x y) fun h ↦ hxy (hd.eq_one_iff.mp h.symm)

/-- Symmetry $d(x, y) = d(y, x)$ of a multiplicative metric. -/
lemma IsMultiplicativeMetric.symm {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Multiplicative triangle inequality $d(x, z) \le d(x, y) \cdot d(y, z)$. -/
lemma IsMultiplicativeMetric.mul_triangle {d : X → X → ℝ} (hd : IsMultiplicativeMetric d)
    (x y z : X) : d x z ≤ d x y * d y z := hd.2.2.2 x y z

/-! ### Closed Multiplicative Balls -/

/-- The closed multiplicative metric ball $\{x \in X \mid d(x_0, x) \le \gamma\}$. -/
def closedMulBall (d : X → X → ℝ) (x₀ : X) (γ : ℝ) : Set X := {x | d x₀ x ≤ γ}

/-- Definitional unfolding of `closedMulBall`. -/
lemma closedMulBall_def (d : X → X → ℝ) (x₀ : X) (γ : ℝ) :
    closedMulBall d x₀ γ = {x | d x₀ x ≤ γ} := by rfl

/-- Membership characterization for `closedMulBall`. -/
@[simp, grind =]
lemma mem_closedMulBall_iff {d : X → X → ℝ} {x₀ x : X} {γ : ℝ} :
    x ∈ closedMulBall d x₀ γ ↔ d x₀ x ≤ γ := Iff.rfl

/-- The center $x_0$ belongs to `closedMulBall d x₀ γ` whenever $1 \le \gamma$. -/
lemma center_mem_closedMulBall {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) {x₀ : X} {γ : ℝ}
    (hγ : 1 ≤ γ) : x₀ ∈ closedMulBall d x₀ γ := by
  rw [mem_closedMulBall_iff, hd.self]; exact hγ

/-- For $\gamma < 1$, the closed multiplicative metric ball is empty. -/
lemma closedMulBall_eq_empty_of_lt_one {d : X → X → ℝ} (hd : IsMultiplicativeMetric d) {x₀ : X}
    {γ : ℝ} (hγ : γ < 1) : closedMulBall d x₀ γ = ∅ := by
  ext x
  simp only [mem_closedMulBall_iff, mem_empty_iff_false, iff_false, not_le]
  exact hγ.trans_le (hd.one_le x₀ x)

/-- Monotonicity of `closedMulBall` in the radius parameter. -/
lemma closedMulBall_mono {d : X → X → ℝ} {x₀ : X} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    closedMulBall d x₀ γ₁ ⊆ closedMulBall d x₀ γ₂ := fun _ hx ↦ le_trans hx hγ

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

/-- Sequential convergence in $(X, d)$: `d (xseq k) p → 1` as $k \to \infty$. -/
def MulConvergesTo (d : X → X → ℝ) (xseq : ℕ → X) (p : X) : Prop :=
  Filter.Tendsto (fun k ↦ d (xseq k) p) Filter.atTop (nhds 1)

/-- Definitional unfolding of `MulConvergesTo`. -/
lemma mulConvergesTo_def (d : X → X → ℝ) (xseq : ℕ → X) (p : X) :
    MulConvergesTo d xseq p = Filter.Tendsto (fun k ↦ d (xseq k) p) Filter.atTop (nhds 1) := by
  rfl

/-- Unfolding characterization of `MulConvergesTo`. -/
@[grind =]
lemma mulConvergesTo_iff {d : X → X → ℝ} {xseq : ℕ → X} {p : X} :
    MulConvergesTo d xseq p ↔ Filter.Tendsto (fun k ↦ d (xseq k) p) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- Epsilon-threshold characterization of `MulConvergesTo` for a multiplicative metric. -/
theorem IsMultiplicativeMetric.mulConvergesTo_iff_eps {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {p : X} :
    MulConvergesTo d xseq p ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k, N ≤ k → d (xseq k) p < 1 + ε :=
  tendsto_one_iff_lt_one_add fun k ↦ hd.one_le (xseq k) p

/-- Multiplicative Cauchy sequence criterion: $d(x_k, x_m) \to 1$ as $k, m \to \infty$. -/
def IsMulCauchySeq (d : X → X → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → d (xseq k) (xseq m) < 1 + ε

/-- Definitional unfolding of `IsMulCauchySeq`. -/
lemma isMulCauchySeq_def (d : X → X → ℝ) (xseq : ℕ → X) :
    IsMulCauchySeq d xseq =
      (∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → d (xseq k) (xseq m) < 1 + ε) := by rfl

/-- Unfolding characterization of `IsMulCauchySeq`. -/
@[grind =]
lemma isMulCauchySeq_iff {d : X → X → ℝ} {xseq : ℕ → X} :
    IsMulCauchySeq d xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → d (xseq k) (xseq m) < 1 + ε := Iff.rfl

/-- Sequential completeness of a multiplicative metric space $(X, d)$. -/
def IsMulComplete (d : X → X → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsMulCauchySeq d xseq → ∃ p : X, MulConvergesTo d xseq p

/-- Definitional unfolding of `IsMulComplete`. -/
lemma isMulComplete_def (d : X → X → ℝ) :
    IsMulComplete d = (∀ xseq : ℕ → X, IsMulCauchySeq d xseq → ∃ p : X, MulConvergesTo d xseq p) :=
  by rfl

/-- Unfolding characterization of `IsMulComplete`. -/
@[grind =]
lemma isMulComplete_iff {d : X → X → ℝ} :
    IsMulComplete d ↔ ∀ xseq : ℕ → X, IsMulCauchySeq d xseq → ∃ p : X, MulConvergesTo d xseq p :=
  Iff.rfl

/-- Uniqueness of sequential limits in a multiplicative metric space. -/
theorem IsMultiplicativeMetric.mulConvergesTo_unique {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {p q : X}
    (hp : MulConvergesTo d xseq p) (hq : MulConvergesTo d xseq q) : p = q := by
  have hlim : Tendsto (fun k ↦ d (xseq k) p * d (xseq k) q) atTop (𝓝 1) := by
    simpa using hp.mul hq
  have hle : d p q ≤ 1 := ge_of_tendsto' hlim fun k ↦ by
    rw [hd.symm (xseq k) p]
    exact hd.mul_triangle p (xseq k) q
  exact hd.eq_one_iff.mp (le_antisymm hle (hd.one_le p q))

/-- Every convergent sequence in a multiplicative metric space is multiplicative Cauchy. -/
theorem IsMultiplicativeMetric.isMulCauchySeq_of_mulConvergesTo {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {p : X}
    (hp : MulConvergesTo d xseq p) : IsMulCauchySeq d xseq := by
  intro ε hε
  rcases exists_pos_one_add_sq_le hε with ⟨δ, hδ, hsq⟩
  rcases (hd.mulConvergesTo_iff_eps.mp hp) δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k m hk hm ↦ ?_⟩
  have htri : d (xseq k) (xseq m) ≤ d (xseq k) p * d (xseq m) p := by
    rw [← hd.symm p (xseq m)]
    exact hd.mul_triangle (xseq k) p (xseq m)
  have hmul : d (xseq k) p * d (xseq m) p < (1 + δ) * (1 + δ) :=
    mul_lt_mul'' (hN k hk) (hN m hm) (hd.nonneg (xseq k) p) (hd.nonneg (xseq m) p)
  exact (htri.trans_lt hmul).trans_le hsq

/-- Closedness of `closedMulBall` under multiplicative sequential limits. -/
theorem IsMultiplicativeMetric.mem_closedMulBall_of_mulConvergesTo {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) {xseq : ℕ → X} {x₀ p : X} {γ : ℝ}
    (hmem : ∀ k, xseq k ∈ closedMulBall d x₀ γ) (hp : MulConvergesTo d xseq p) :
    p ∈ closedMulBall d x₀ γ := by
  rw [mem_closedMulBall_iff]
  have hlim : Tendsto (fun k ↦ γ * d (xseq k) p) atTop (𝓝 γ) := by
    simpa using hp.const_mul γ
  refine ge_of_tendsto' hlim fun k ↦ ?_
  exact (hd.mul_triangle x₀ (xseq k) p).trans
    (mul_le_mul_of_nonneg_right (hmem k) (hd.nonneg (xseq k) p))

/-! ### Canonical Exponential Bridge from Metric Spaces -/

/-- The canonical exponential multiplicative metric $d(x, y) = \exp(\mathrm{dist}(x, y))$ induced by
an ordinary metric space. -/
noncomputable def mulMetricOfMetric [MetricSpace X] (x y : X) : ℝ := Real.exp (dist x y)

/-- Definitional unfolding of `mulMetricOfMetric`. -/
lemma mulMetricOfMetric_def [MetricSpace X] (x y : X) :
    mulMetricOfMetric x y = Real.exp (dist x y) := by rfl

/-- Pointwise evaluation of `mulMetricOfMetric`. -/
@[simp, grind =]
lemma mulMetricOfMetric_apply [MetricSpace X] (x y : X) :
    mulMetricOfMetric x y = Real.exp (dist x y) := by rfl

/-- For every metric space $X$, `mulMetricOfMetric` is a multiplicative metric on $X$. -/
theorem isMultiplicativeMetric_mulMetricOfMetric [MetricSpace X] :
    IsMultiplicativeMetric (mulMetricOfMetric (X := X)) := by
  refine ⟨fun x y ↦ Real.one_le_exp dist_nonneg,
    fun x y ↦ by rw [mulMetricOfMetric_apply, Real.exp_eq_one_iff, dist_eq_zero],
    fun x y ↦ congrArg Real.exp (dist_comm x y),
    fun x y z ↦ ?_⟩
  simp only [mulMetricOfMetric_apply, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (dist_triangle x y z)

/-- Multiplicative convergence under `mulMetricOfMetric` coincides with standard metric convergence.
-/
theorem mulConvergesTo_mulMetricOfMetric_iff_tendsto [MetricSpace X] {xseq : ℕ → X} {p : X} :
    MulConvergesTo mulMetricOfMetric xseq p ↔ Filter.Tendsto xseq Filter.atTop (nhds p) := by
  rw [mulConvergesTo_iff]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simpa [Function.comp_def, mulMetricOfMetric_apply, Real.log_exp] using hlog
  · intro h
    have hexp := (Real.continuous_exp.tendsto 0).comp h
    simpa [Function.comp_def, mulMetricOfMetric_apply] using hexp

/-- Multiplicative Cauchy sequences under `mulMetricOfMetric` coincide with `CauchySeq`. -/
theorem isMulCauchySeq_mulMetricOfMetric_iff_cauchySeq [MetricSpace X] {xseq : ℕ → X} :
    IsMulCauchySeq mulMetricOfMetric xseq ↔ CauchySeq xseq := by
  rw [isMulCauchySeq_iff, Metric.cauchySeq_iff]
  constructor
  · intro h δ hδ
    have hε : 0 < Real.exp δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)
    rcases h (Real.exp δ - 1) hε with ⟨N, hN⟩
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hlt := hN k m hk hm
    rw [mulMetricOfMetric_apply, add_sub_cancel] at hlt
    exact Real.exp_lt_exp.mp hlt
  · intro h ε hε
    have h1ε : 1 < 1 + ε := by linarith
    rcases h (Real.log (1 + ε)) (Real.log_pos h1ε) with ⟨N, hN⟩
    refine ⟨N, fun k m hk hm ↦ ?_⟩
    rw [mulMetricOfMetric_apply, ← Real.exp_log (by linarith : 0 < 1 + ε)]
    exact Real.exp_lt_exp.mpr (hN k hk m hm)

/-- Every complete metric space induces a complete multiplicative metric space via
`mulMetricOfMetric`. -/
theorem isMulComplete_mulMetricOfMetric [MetricSpace X] [CompleteSpace X] :
    IsMulComplete (mulMetricOfMetric (X := X)) := by
  intro xseq hc
  rcases cauchySeq_tendsto_of_complete
    (isMulCauchySeq_mulMetricOfMetric_iff_cauchySeq.mp hc) with ⟨p, hp⟩
  exact ⟨p, mulConvergesTo_mulMetricOfMetric_iff_tendsto.mpr hp⟩

/-- Negative witness: the constant-$1$ function on $\mathbb{R}$ is not a multiplicative metric,
since distinct points fail separation. -/
theorem not_isMultiplicativeMetric_const_one :
    ¬ IsMultiplicativeMetric (fun _ _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have h01 : (0 : ℝ) = 1 := h.eq_one_iff.mp rfl
  norm_num at h01

end Metric
