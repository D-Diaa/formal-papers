/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# Quasi-Banach `ℓᵖ` Metric, Completeness, `p`-Series, and Series Synthesis

This module equips Mathlib's canonical sequence space `lp E p` with its complete
translation-invariant metric $d_p(x, y) := \|x - y\|_p^{s(p)}$ for the entire range
$0 < p \le \infty$, where $\widetilde{p} := \min(1, p)$ (`PaperLib.lp.tildeExp`) and
$s(p) := \widetilde{p} \in (0, 1]$ (`PaperLib.lp.quasiExp`).

To avoid any typeclass diamond with Mathlib's `lp.normedAddCommGroup` (which applies for
`[Fact (1 ≤ p)]`), the quasi-Banach metric and its derived uniform, topological-vector-space,
and completeness instances are exposed both as explicit `@[instance_reducible]` definitions and
as scoped instances in `PaperLib.lp.QuasiBanachLp`. When $1 \le p \le \infty$, the metric $d_p$,
its uniform structure, and its topology coincide identically with those of Mathlib's
`lp.normedAddCommGroup`.

## Main definitions

* `PaperLib.lp.tildeExp`, `PaperLib.lp.quasiExp`: truncated and real quasi-norm exponents
  $\widetilde{p} := \min(1, p)$ and $s(p) := (\min(1, p))_{\mathbb{R}} \in [0, 1]$.
* `PaperLib.lp.quasiMetricSpace`, `PaperLib.lp.quasiTopologicalSpace`: complete
  translation-invariant metric $d_p(x, y) := \|x - y\|_p^{s(p)}$ and induced topology on
  `lp E p` for $0 < p \le \infty$.
* `PaperLib.lp.evalQuasiCLM`: coordinate evaluation as a continuous linear map under
  `PaperLib.lp.quasiTopologicalSpace`.
* `PaperLib.lp.pSeriesSeq`: the $p$-series test sequence $a_r(n) := (n + 1)^{-r}$.
* `PaperLib.lp.seriesSynthesisCLM`: continuous linear synthesis operator
  $\ell_{\widetilde{p}}(\iota; \mathbb{K}) \to \ell_p(I; E)$ for a uniformly bounded family.

## Main results

* `PaperLib.lp.tildeExp_of_one_le`, `PaperLib.lp.tildeExp_of_le_one`,
  `PaperLib.lp.quasiExp_of_one_le`, `PaperLib.lp.quasiExp_of_le_one`, `PaperLib.lp.quasiExp_pos`,
  `PaperLib.lp.quasiExp_tildeExp`: normalization and order API for the quasi-norm exponents.
* `PaperLib.lp.norm_add_rpow_quasiExp_le`, `PaperLib.lp.norm_sub_rpow_quasiExp_le`,
  `PaperLib.lp.norm_sum_rpow_quasiExp_le`, `PaperLib.lp.norm_const_smul_rpow_quasiExp_le`,
  `PaperLib.lp.norm_const_smul_rpow_quasiExp`: subadditivity and scaling of the $s(p)$-power.
* `PaperLib.lp.quasiDist_eq`, `PaperLib.lp.quasiDist_eq_dist_of_one_le`,
  `PaperLib.lp.quasiMetricSpace_toUniformSpace_eq`,
  `PaperLib.lp.quasiMetricSpace_toTopologicalSpace_eq`,
  `PaperLib.lp.quasiTopologicalSpace_eq_normedAddCommGroup`, `PaperLib.lp.tendsto_quasi_iff`,
  `PaperLib.lp.continuous_norm_quasi`, `PaperLib.lp.quasiIsUniformAddGroup`,
  `PaperLib.lp.quasiContinuousSMul`, `PaperLib.lp.uniformContinuous_eval_quasi`,
  `PaperLib.lp.continuous_eval_quasi`, `PaperLib.lp.quasiCompleteSpace`: completeness,
  topological-vector-space properties, and compatibility with Mathlib's `lp.normedAddCommGroup`.
* `PaperLib.lp.memℓp_pSeriesSeq_iff`, `PaperLib.lp.memℓp_pSeriesSeq_inv`,
  `PaperLib.lp.not_memℓp_pSeriesSeq_inv`: $p$-series membership criterion.
* `PaperLib.lp.summable_of_summable_norm_rpow_quasiExp`,
  `PaperLib.lp.norm_tsum_rpow_quasiExp_le`, `PaperLib.lp.tsum_apply_quasi`,
  `PaperLib.lp.summable_smul_of_norm_le`, `PaperLib.lp.seriesSynthesisCLM_apply`,
  `PaperLib.lp.seriesSynthesisCLM_single`, `PaperLib.lp.norm_seriesSynthesisCLM_le`,
  `PaperLib.lp.seriesSynthesisCLM_apply_coord`: absolute $s(p)$-summability and series synthesis.
* `PaperLib.lp.tildeExp_half`, `PaperLib.lp.quasiExp_half`,
  `PaperLib.lp.exists_nonzero_memℓp_half`, `PaperLib.lp.not_memℓp_pSeriesSeq_two_half`,
  `PaperLib.lp.norm_add_gt_add_norm_half`: non-vacuity and sharpness witnesses at $p = 1 / 2$.

## References

* R. Aron, V. I. Gurariy, and J. B. Seoane, *Lineability and spaceability of sets of functions on
  R*, Proceedings of the American Mathematical Society 133 (2004), no. 3, 795–803,
  DOI: 10.1090/s0002-9939-04-07533-1.
* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge University Press,
  1984, DOI: 10.1017/cbo9780511662447.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.lp

/-! ### Section 1: Quasi-norm exponents -/

section Exponents

/-- The truncated exponent $\widetilde{p} := \min(1, p) \in [0, 1]$, which equals $p$ for
$0 \le p \le 1$ and $1$ for $1 \le p \le \infty$. -/
def tildeExp (p : ℝ≥0∞) : ℝ≥0∞ := min 1 p

/-- Definitional expansion of `PaperLib.lp.tildeExp`. -/
theorem tildeExp_def (p : ℝ≥0∞) : tildeExp p = min 1 p := (rfl)

/-- For $1 \le p \le \infty$, $\widetilde{p} = 1$. -/
@[simp]
theorem tildeExp_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) : tildeExp p = 1 :=
  min_eq_left hp

/-- For $p \le 1$, $\widetilde{p} = p$. -/
@[simp]
theorem tildeExp_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) : tildeExp p = p :=
  min_eq_right hp

/-- Always $\widetilde{p} \le 1$. -/
@[simp]
theorem tildeExp_le_one (p : ℝ≥0∞) : tildeExp p ≤ 1 :=
  min_le_left 1 p

/-- Always $\widetilde{p} \le p$. -/
@[simp]
theorem tildeExp_le_self (p : ℝ≥0∞) : tildeExp p ≤ p :=
  min_le_right 1 p

/-- Always $\widetilde{p} \neq \infty$. -/
@[simp]
theorem tildeExp_ne_top (p : ℝ≥0∞) : tildeExp p ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tildeExp_le_one p)

/-- Positivity characterization $\widetilde{p} > 0 \iff p > 0$. -/
@[simp]
theorem tildeExp_pos_iff {p : ℝ≥0∞} : 0 < tildeExp p ↔ 0 < p := by
  simp [tildeExp]

/-- If $0 < p$, then $0 < \widetilde{p}$. -/
theorem tildeExp_pos {p : ℝ≥0∞} (hp : 0 < p) : 0 < tildeExp p :=
  tildeExp_pos_iff.mpr hp

/-- If $0 < p$, then $\widetilde{p} \neq 0$. -/
theorem tildeExp_ne_zero {p : ℝ≥0∞} (hp : 0 < p) : tildeExp p ≠ 0 :=
  (tildeExp_pos hp).ne'

/-- Idempotence $\widetilde{\widetilde{p}} = \widetilde{p}$. -/
theorem tildeExp_tildeExp (p : ℝ≥0∞) : tildeExp (tildeExp p) = tildeExp p :=
  tildeExp_of_le_one (tildeExp_le_one p)

/-- Typeclass propagation of positivity from `p` to `PaperLib.lp.tildeExp p`. -/
theorem fact_zero_lt_tildeExp {p : ℝ≥0∞} [hp : Fact (0 < p)] : Fact (0 < tildeExp p) :=
  ⟨tildeExp_pos hp.out⟩

/-- The real quasi-norm metric exponent $s(p) := (\min(1, p))_{\mathbb{R}} \in [0, 1]$, which
equals $p_{\mathbb{R}}$ for $0 \le p \le 1$ and $1$ for $1 \le p \le \infty$. -/
noncomputable def quasiExp (p : ℝ≥0∞) : ℝ := (tildeExp p).toReal

/-- Definitional expansion of `PaperLib.lp.quasiExp`. -/
theorem quasiExp_def (p : ℝ≥0∞) : quasiExp p = (tildeExp p).toReal := (rfl)

/-- For $1 \le p \le \infty$, $s(p) = 1$. -/
@[simp]
theorem quasiExp_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) : quasiExp p = 1 := by
  simp [quasiExp, hp]

/-- For $p \le 1$, $s(p) = p_{\mathbb{R}}$. -/
@[simp]
theorem quasiExp_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) : quasiExp p = p.toReal := by
  simp [quasiExp, hp]

/-- Always $0 \le s(p)$. -/
@[simp]
theorem quasiExp_nonneg (p : ℝ≥0∞) : 0 ≤ quasiExp p :=
  ENNReal.toReal_nonneg

/-- Always $s(p) \le 1$. -/
@[simp]
theorem quasiExp_le_one (p : ℝ≥0∞) : quasiExp p ≤ 1 := by
  rw [quasiExp_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (tildeExp_le_one p)

/-- Positivity characterization $s(p) > 0 \iff p > 0$. -/
@[simp]
theorem quasiExp_pos_iff {p : ℝ≥0∞} : 0 < quasiExp p ↔ 0 < p := by
  rw [quasiExp_def, ENNReal.toReal_pos_iff]
  simp [lt_top_iff_ne_top]

/-- If $0 < p$, then $0 < s(p)$. -/
theorem quasiExp_pos {p : ℝ≥0∞} (hp : 0 < p) : 0 < quasiExp p :=
  quasiExp_pos_iff.mpr hp

/-- If $0 < p$, then $s(p) \neq 0$. -/
theorem quasiExp_ne_zero {p : ℝ≥0∞} (hp : 0 < p) : quasiExp p ≠ 0 :=
  (quasiExp_pos hp).ne'

/-- Applying `PaperLib.lp.quasiExp` to `PaperLib.lp.tildeExp p` leaves $s(p)$ unchanged. -/
theorem quasiExp_tildeExp (p : ℝ≥0∞) : quasiExp (tildeExp p) = quasiExp p := by
  rw [quasiExp_def, tildeExp_tildeExp, ← quasiExp_def]

end Exponents

/-! ### Section 2: Quasi-norm subadditivity and scaling -/

section Subadditivity

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- Subadditivity of the $s(p)$-power of the $\ell_p$ functional: for all $0 < p \le \infty$ and
$x, y \in \ell_p(I; E)$, $\|x + y\|_p^{s(p)} \le \|x\|_p^{s(p)} + \|y\|_p^{s(p)}$. -/
theorem norm_add_rpow_quasiExp_le (hp : 0 < p) (x y : lp E p) :
    ‖x + y‖ ^ quasiExp p ≤ ‖x‖ ^ quasiExp p + ‖y‖ ^ quasiExp p := by
  rcases le_or_gt 1 p with hp1 | hp1
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    simpa only [quasiExp_of_one_le hp1, Real.rpow_one] using norm_add_le x y
  · have hple : p ≤ 1 := hp1.le
    have hptop : p ≠ ∞ := ne_top_of_lt (hp1.trans_le le_top)
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
    have hpr1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hple
    rw [quasiExp_of_le_one hple, _root_.lp.norm_rpow_eq_tsum hpr,
      _root_.lp.norm_rpow_eq_tsum hpr, _root_.lp.norm_rpow_eq_tsum hpr]
    have hx := (_root_.lp.memℓp x).summable hpr
    have hy := (_root_.lp.memℓp y).summable hpr
    have hxy := (_root_.lp.memℓp (x + y)).summable hpr
    rw [← hx.tsum_add hy]
    refine hxy.tsum_le_tsum (fun i ↦ ?_) (hx.add hy)
    calc ‖(x + y) i‖ ^ p.toReal
        ≤ (‖x i‖ + ‖y i‖) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (x i) (y i)) hpr.le
      _ ≤ ‖x i‖ ^ p.toReal + ‖y i‖ ^ p.toReal :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hpr.le hpr1

/-- Subadditivity of the $s(p)$-power of the $\ell_p$ functional for differences. -/
theorem norm_sub_rpow_quasiExp_le (hp : 0 < p) (x y : lp E p) :
    ‖x - y‖ ^ quasiExp p ≤ ‖x‖ ^ quasiExp p + ‖y‖ ^ quasiExp p := by
  rw [sub_eq_add_neg]
  simpa only [_root_.lp.norm_neg] using norm_add_rpow_quasiExp_le hp x (-y)

/-- Finite-sum subadditivity of the $s(p)$-power of the $\ell_p$ functional: for all
$0 < p \le \infty$ and finite families $(u_i)_{i \in s}$ in $\ell_p(I; E)$,
$\|\sum_{i \in s} u_i\|_p^{s(p)} \le \sum_{i \in s} \|u_i\|_p^{s(p)}$. -/
theorem norm_sum_rpow_quasiExp_le {κ : Type*} (hp : 0 < p) (s : Finset κ) (u : κ → lp E p) :
    ‖∑ i ∈ s, u i‖ ^ quasiExp p ≤ ∑ i ∈ s, ‖u i‖ ^ quasiExp p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (quasiExp_ne_zero hp)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add_rpow_quasiExp_le hp (u a) (∑ i ∈ s, u i)).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of the $s(p)$-power of the $\ell_p$ functional under scalar multiplication
over a normed ring. -/
theorem norm_const_smul_rpow_quasiExp_le {𝕜 : Type*} [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)]
    [∀ i, IsBoundedSMul 𝕜 (E i)] (hp : 0 < p) (c : 𝕜) (x : lp E p) :
    ‖c • x‖ ^ quasiExp p ≤ ‖c‖ ^ quasiExp p * ‖x‖ ^ quasiExp p := by
  rw [← Real.mul_rpow (norm_nonneg c) (_root_.lp.norm_nonneg' x)]
  exact Real.rpow_le_rpow (_root_.lp.norm_nonneg' _)
    (_root_.lp.norm_const_smul_le hp.ne' c x) (quasiExp_nonneg p)

/-- Multiplicativity of the $s(p)$-power of the $\ell_p$ functional under scalar multiplication
over a normed division ring. -/
theorem norm_const_smul_rpow_quasiExp {𝕜 : Type*} [NormedDivisionRing 𝕜] [∀ i, Module 𝕜 (E i)]
    [∀ i, IsBoundedSMul 𝕜 (E i)] (hp : 0 < p) (c : 𝕜) (x : lp E p) :
    ‖c • x‖ ^ quasiExp p = ‖c‖ ^ quasiExp p * ‖x‖ ^ quasiExp p := by
  rw [_root_.lp.norm_const_smul hp.ne', Real.mul_rpow (norm_nonneg c) (_root_.lp.norm_nonneg' x)]

end Subadditivity

/-! ### Section 3: Complete translation-invariant metric and Banach compatibility -/

section MetricDef

variable {α : Type*} (E : α → Type*) [∀ i, NormedAddCommGroup (E i)] (p : ℝ≥0∞)

/-- The complete translation-invariant quasi-Banach metric $d_p(x, y) := \|x - y\|_p^{s(p)}$ on
`lp E p` for all $0 < p \le \infty$. Registered as a scoped instance in
`PaperLib.lp.QuasiBanachLp` to avoid typeclass diamonds with Mathlib's `lp.normedAddCommGroup`
for $1 \le p \le \infty$. -/
@[expose, instance_reducible]
noncomputable def quasiMetricSpace [hp : Fact (0 < p)] : MetricSpace (lp E p) where
  dist x y := ‖x - y‖ ^ quasiExp p
  dist_self x := by simp [Real.zero_rpow (quasiExp_ne_zero hp.out)]
  dist_comm x y := by rw [← neg_sub, _root_.lp.norm_neg]
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
    rw [h]
    exact norm_add_rpow_quasiExp_le hp.out (x - y) (y - z)
  eq_of_dist_eq_zero {x y} h := by
    have h0 : ‖x - y‖ = 0 :=
      (Real.rpow_eq_zero (_root_.lp.norm_nonneg' _) (quasiExp_ne_zero hp.out)).mp h
    exact sub_eq_zero.mp (_root_.lp.norm_eq_zero_iff.mp h0)

/-- The quasi-Banach topology on `lp E p` induced by `PaperLib.lp.quasiMetricSpace` for
$0 < p \le \infty$. -/
@[expose, instance_reducible]
noncomputable def quasiTopologicalSpace [Fact (0 < p)] : TopologicalSpace (lp E p) :=
  (quasiMetricSpace E p).toUniformSpace.toTopologicalSpace

variable {E p}

/-- Explicit formula for the quasi-Banach metric distance $d_p(x, y) = \|x - y\|_p^{s(p)}$. -/
@[simp]
theorem quasiDist_eq [Fact (0 < p)] (x y : lp E p) :
    @dist (lp E p) (quasiMetricSpace E p).toDist x y = ‖x - y‖ ^ quasiExp p :=
  (rfl)

/-- For $1 \le p \le \infty$, the quasi-Banach distance $d_p(x, y)$ coincides identically with
Mathlib's normed distance $\|x - y\|_p$. -/
theorem quasiDist_eq_dist_of_one_le [hp1 : Fact (1 ≤ p)] [Fact (0 < p)] (x y : lp E p) :
    @dist (lp E p) (quasiMetricSpace E p).toDist x y = dist x y := by
  rw [quasiDist_eq, quasiExp_of_one_le hp1.out, Real.rpow_one, dist_eq_norm]

variable (E p)

/-- For $1 \le p \le \infty$, the uniform structure induced by `PaperLib.lp.quasiMetricSpace`
coincides identically with that of Mathlib's `lp.normedAddCommGroup`. -/
theorem quasiMetricSpace_toUniformSpace_eq [hp1 : Fact (1 ≤ p)] [Fact (0 < p)] :
    (quasiMetricSpace E p).toUniformSpace =
      (_root_.lp.normedAddCommGroup (E := E) (p := p)).toUniformSpace := by
  refine UniformSpace.ext ?_
  have h1 := @Metric.uniformity_basis_dist (lp E p) (quasiMetricSpace E p).toPseudoMetricSpace
  have h2 := Metric.uniformity_basis_dist (α := lp E p)
  refine h1.eq_of_same_basis ?_
  convert h2 using 2 with ε
  ext ⟨x, y⟩
  simp [quasiExp_of_one_le hp1.out, dist_eq_norm]

/-- For $1 \le p \le \infty$, the topology induced by `PaperLib.lp.quasiMetricSpace` coincides
identically with that of Mathlib's `lp.normedAddCommGroup`. -/
theorem quasiMetricSpace_toTopologicalSpace_eq [Fact (1 ≤ p)] [Fact (0 < p)] :
    (quasiMetricSpace E p).toUniformSpace.toTopologicalSpace =
      (_root_.lp.normedAddCommGroup (E := E) (p := p)).toUniformSpace.toTopologicalSpace := by
  rw [quasiMetricSpace_toUniformSpace_eq E p]

/-- For $1 \le p \le \infty$, `PaperLib.lp.quasiTopologicalSpace E p` coincides identically with
the topology of Mathlib's `lp.normedAddCommGroup`. -/
theorem quasiTopologicalSpace_eq_normedAddCommGroup [Fact (1 ≤ p)] [Fact (0 < p)] :
    quasiTopologicalSpace E p =
      (_root_.lp.normedAddCommGroup (E := E) (p := p)).toUniformSpace.toTopologicalSpace :=
  quasiMetricSpace_toTopologicalSpace_eq E p

end MetricDef

namespace QuasiBanachLp
attribute [scoped instance] PaperLib.lp.fact_zero_lt_tildeExp
attribute [scoped instance] PaperLib.lp.quasiMetricSpace
end QuasiBanachLp

section QuasiTopology

open scoped QuasiBanachLp

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [hp : Fact (0 < p)]

/-- Distance in the `PaperLib.lp.QuasiBanachLp` metric equals $\|x - y\|_p^{s(p)}$. -/
theorem dist_eq_norm_sub_rpow_quasiExp (x y : lp E p) :
    dist x y = ‖x - y‖ ^ quasiExp p :=
  (rfl)

/-- Distance from the origin in the `PaperLib.lp.QuasiBanachLp` metric equals $\|x\|_p^{s(p)}$. -/
theorem dist_zero_right_quasi (x : lp E p) :
    dist x 0 = ‖x‖ ^ quasiExp p := by
  rw [dist_eq_norm_sub_rpow_quasiExp, sub_zero]

/-- Convergence in $(\ell_p(I; E), d_p)$ is equivalent to convergence $\|u_n - x\|_p \to 0$ of
the $\ell_p$ quasi-norm. -/
theorem tendsto_quasi_iff {ι : Type*} {u : ι → lp E p} {l : Filter ι} {x : lp E p} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun n ↦ ‖u n - x‖) l (𝓝 0) := by
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  simp only [dist_eq_norm_sub_rpow_quasiExp, Real.dist_eq, sub_zero,
    abs_of_nonneg (_root_.lp.norm_nonneg' _)]
  constructor
  · intro h ε hε
    refine (h (ε ^ quasiExp p) (Real.rpow_pos_of_pos hε _)).mono fun n hn ↦ ?_
    exact (Real.rpow_lt_rpow_iff (_root_.lp.norm_nonneg' _) hε.le hs).mp hn
  · intro h ε hε
    refine (h (ε ^ (quasiExp p)⁻¹) (Real.rpow_pos_of_pos hε _)).mono fun n hn ↦ ?_
    have hlt := (Real.rpow_lt_rpow_iff (_root_.lp.norm_nonneg' _)
      (Real.rpow_nonneg hε.le _) hs).mpr hn
    rwa [← Real.rpow_mul hε.le, inv_mul_cancel₀ hs.ne', Real.rpow_one] at hlt

/-- The $\ell_p$ functional $x \mapsto \|x\|_p$ is continuous with respect to the quasi-Banach
metric $d_p$ for all $0 < p \le \infty$. -/
theorem continuous_norm_quasi : Continuous (fun x : lp E p ↦ ‖x‖) := by
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  have hpow : Continuous (fun x : lp E p ↦ ‖x‖ ^ quasiExp p) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm_sub_rpow_quasiExp, abs_le]
    have h1 : ‖x‖ ^ quasiExp p ≤ ‖x - y‖ ^ quasiExp p + ‖y‖ ^ quasiExp p := by
      simpa only [sub_add_cancel] using norm_add_rpow_quasiExp_le hp.out (x - y) y
    have h2 : ‖y‖ ^ quasiExp p ≤ ‖x - y‖ ^ quasiExp p + ‖x‖ ^ quasiExp p := by
      have hxy : ‖y - x‖ = ‖x - y‖ := by rw [← neg_sub, _root_.lp.norm_neg]
      simpa only [sub_add_cancel, hxy] using norm_add_rpow_quasiExp_le hp.out (y - x) x
    constructor <;> linarith
  have heq : (fun x : lp E p ↦ ‖x‖) = fun x ↦ (‖x‖ ^ quasiExp p) ^ (quasiExp p)⁻¹ := by
    ext x
    rw [← Real.rpow_mul (_root_.lp.norm_nonneg' x), mul_inv_cancel₀ hs.ne', Real.rpow_one]
  rw [heq]
  exact hpow.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hs.le)

/-- Under the translation-invariant quasi-Banach metric $d_p$, `lp E p` is a uniform additive
group (and hence a topological additive group). -/
theorem quasiIsUniformAddGroup : IsUniformAddGroup (lp E p) := by
  refine ⟨(LipschitzWith.of_dist_le_mul (K := 2) fun a b ↦ ?_).uniformContinuous⟩
  simp only [NNReal.coe_ofNat, dist_eq_norm_sub_rpow_quasiExp]
  have hsub : (a.1 - a.2) - (b.1 - b.2) = (a.1 - b.1) - (a.2 - b.2) := by abel
  rw [hsub]
  calc ‖(a.1 - b.1) - (a.2 - b.2)‖ ^ quasiExp p
      ≤ ‖a.1 - b.1‖ ^ quasiExp p + ‖a.2 - b.2‖ ^ quasiExp p :=
        norm_sub_rpow_quasiExp_le hp.out _ _
    _ = dist a.1 b.1 + dist a.2 b.2 := rfl
    _ ≤ max (dist a.1 b.1) (dist a.2 b.2) + max (dist a.1 b.1) (dist a.2 b.2) :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * dist a b := by rw [Prod.dist_eq, two_mul]

namespace QuasiBanachLp
attribute [scoped instance] PaperLib.lp.quasiIsUniformAddGroup
end QuasiBanachLp

/-- Scalar multiplication on `lp E p` is jointly continuous with respect to the quasi-Banach
metric $d_p$ for every $0 < p \le \infty$ and every normed ring acting boundedly on each fiber. -/
theorem quasiContinuousSMul {𝕜 : Type*} [NormedRing 𝕜]
    [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)] : ContinuousSMul 𝕜 (lp E p) := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨c₀, x₀⟩ ↦ ?_⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  have hbound : ∀ q : 𝕜 × lp E p,
      dist (q.1 • q.2) (c₀ • x₀) ≤
        ‖q.1 - c₀‖ ^ quasiExp p * dist q.2 x₀ +
        ‖q.1 - c₀‖ ^ quasiExp p * ‖x₀‖ ^ quasiExp p +
        ‖c₀‖ ^ quasiExp p * dist q.2 x₀ := fun ⟨c, x⟩ ↦ by
    have hsplit : c • x - c₀ • x₀ =
        (c - c₀) • (x - x₀) + (c - c₀) • x₀ + c₀ • (x - x₀) := by
      simp only [sub_smul, smul_sub]
      abel
    rw [dist_eq_norm_sub_rpow_quasiExp, dist_eq_norm_sub_rpow_quasiExp, hsplit]
    calc ‖(c - c₀) • (x - x₀) + (c - c₀) • x₀ + c₀ • (x - x₀)‖ ^ quasiExp p
        ≤ ‖(c - c₀) • (x - x₀) + (c - c₀) • x₀‖ ^ quasiExp p +
            ‖c₀ • (x - x₀)‖ ^ quasiExp p :=
          norm_add_rpow_quasiExp_le hp.out _ _
      _ ≤ ‖(c - c₀) • (x - x₀)‖ ^ quasiExp p + ‖(c - c₀) • x₀‖ ^ quasiExp p +
            ‖c₀ • (x - x₀)‖ ^ quasiExp p :=
          add_le_add (norm_add_rpow_quasiExp_le hp.out _ _) le_rfl
      _ ≤ ‖c - c₀‖ ^ quasiExp p * ‖x - x₀‖ ^ quasiExp p +
            ‖c - c₀‖ ^ quasiExp p * ‖x₀‖ ^ quasiExp p +
            ‖c₀‖ ^ quasiExp p * ‖x - x₀‖ ^ quasiExp p :=
          add_le_add
            (add_le_add (norm_const_smul_rpow_quasiExp_le hp.out _ _)
              (norm_const_smul_rpow_quasiExp_le hp.out _ _))
            (norm_const_smul_rpow_quasiExp_le hp.out _ _)
  have h1 : Tendsto (fun q : 𝕜 × lp E p ↦ ‖q.1 - c₀‖ ^ quasiExp p) (𝓝 (c₀, x₀)) (𝓝 0) := by
    have hc : Tendsto (fun q : 𝕜 × lp E p ↦ ‖q.1 - c₀‖) (𝓝 (c₀, x₀)) (𝓝 0) := by
      have hcont : Continuous fun q : 𝕜 × lp E p ↦ ‖q.1 - c₀‖ :=
        (continuous_fst.sub continuous_const).norm
      simpa using hcont.continuousAt (x := (c₀, x₀)).tendsto
    simpa [Real.zero_rpow hs.ne'] using hc.rpow_const (Or.inr hs.le)
  have h2 : Tendsto (fun q : 𝕜 × lp E p ↦ dist q.2 x₀) (𝓝 (c₀, x₀)) (𝓝 0) := by
    have hcont : Continuous fun q : 𝕜 × lp E p ↦ dist q.2 x₀ :=
      continuous_snd.dist continuous_const
    simpa using hcont.continuousAt (x := (c₀, x₀)).tendsto
  have hrhs : Tendsto (fun q : 𝕜 × lp E p ↦
      ‖q.1 - c₀‖ ^ quasiExp p * dist q.2 x₀ +
      ‖q.1 - c₀‖ ^ quasiExp p * ‖x₀‖ ^ quasiExp p +
      ‖c₀‖ ^ quasiExp p * dist q.2 x₀) (𝓝 (c₀, x₀)) (𝓝 0) := by
    simpa using ((h1.mul h2).add (h1.mul tendsto_const_nhds)).add (tendsto_const_nhds.mul h2)
  intro ε hε
  filter_upwards [hrhs (Iio_mem_nhds hε)] with q hq
  exact (hbound q).trans_lt hq

namespace QuasiBanachLp
attribute [scoped instance] PaperLib.lp.quasiContinuousSMul
end QuasiBanachLp

/-- Coordinate evaluation $x \mapsto x_i$ on `lp E p` is uniformly continuous with respect to the
quasi-Banach metric $d_p$ for all $0 < p \le \infty$. -/
theorem uniformContinuous_eval_quasi (i : α) :
    UniformContinuous (fun x : lp E p ↦ x i) := by
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε ^ quasiExp p, Real.rpow_pos_of_pos hε _, fun {x y} hxy ↦ ?_⟩
  rw [dist_eq_norm_sub_rpow_quasiExp] at hxy
  have hlt : ‖x - y‖ < ε := (Real.rpow_lt_rpow_iff (_root_.lp.norm_nonneg' _) hε.le hs).mp hxy
  calc dist (x i) (y i) = ‖(x - y) i‖ := by rw [dist_eq_norm]; rfl
    _ ≤ ‖x - y‖ := _root_.lp.norm_apply_le_norm hp.out.ne' (x - y) i
    _ < ε := hlt

/-- Coordinate evaluation $x \mapsto x_i$ on `lp E p` is continuous with respect to the
quasi-Banach metric $d_p$ for all $0 < p \le \infty$. -/
theorem continuous_eval_quasi (i : α) :
    Continuous (fun x : lp E p ↦ x i) :=
  (uniformContinuous_eval_quasi i).continuous

/-- The coercion `lp E p → ∀ i, E i` is uniformly continuous with respect to the quasi-Banach
metric $d_p$ for all $0 < p \le \infty$. -/
theorem uniformContinuous_coe_quasi :
    UniformContinuous (fun x : lp E p ↦ (x : ∀ i, E i)) :=
  uniformContinuous_pi.mpr uniformContinuous_eval_quasi

private theorem sum_rpow_le_of_tendsto_of_pos {ι : Type*} {l : Filter ι} [NeBot l]
    (hptop : p ≠ ∞) {C : ℝ} {F : ι → lp E p} (hCF : ∀ᶠ k in l, ‖F k‖ ≤ C)
    {f : ∀ i, E i} (hf : Tendsto (fun k ↦ (F k : ∀ i, E i)) l (𝓝 f)) (s : Finset α) :
    ∑ i ∈ s, ‖f i‖ ^ p.toReal ≤ C ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.out.ne' hptop
  let G : (∀ i, E i) → ℝ := fun g ↦ ∑ i ∈ s, ‖g i‖ ^ p.toReal
  have hG : Continuous G :=
    continuous_finsetSum s fun i _ ↦
      (continuous_apply i).norm.rpow_const fun _ ↦ Or.inr hpr.le
  refine le_of_tendsto (hG.continuousAt.tendsto.comp hf) (hCF.mono fun k hk ↦ ?_)
  exact (_root_.lp.sum_rpow_le_norm_rpow hpr (F k) s).trans
    (Real.rpow_le_rpow (_root_.lp.norm_nonneg' _) hk hpr.le)

/-- Lower semicontinuity of the $\ell_p$ functional under pointwise convergence for all
$0 < p \le \infty$. -/
theorem norm_le_of_tendsto_of_pos {ι : Type*} {l : Filter ι} [NeBot l] {C : ℝ}
    {F : ι → lp E p} (hCF : ∀ᶠ k in l, ‖F k‖ ≤ C) {f : lp E p}
    (hf : Tendsto (fun k ↦ (F k : ∀ i, E i)) l (𝓝 (f : ∀ i, E i))) : ‖f‖ ≤ C := by
  obtain ⟨k, hk⟩ := hCF.exists
  have hC : 0 ≤ C := (_root_.lp.norm_nonneg' (F k)).trans hk
  rcases eq_top_or_lt_top p with rfl | hlt
  · exact _root_.lp.norm_le_of_forall_le hC (_root_.lp.norm_apply_le_of_tendsto hCF hf)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.out.ne' hlt.ne
    exact _root_.lp.norm_le_of_forall_sum_le hpr hC
      (sum_rpow_le_of_tendsto_of_pos hlt.ne hCF hf)

/-- Completeness of $(\ell_p(I; E), d_p)$ for all $0 < p \le \infty$ whenever every fiber $E_i$
is complete. -/
theorem quasiCompleteSpace [∀ i, CompleteSpace (E i)] : CompleteSpace (lp E p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (uniformContinuous_coe_quasi.comp_cauchySeq hF)
  obtain ⟨R, hR⟩ := hF.isBounded_range.subset_closedBall (0 : lp E p)
  have hCF : ∀ k, ‖F k‖ ≤ (max R 0) ^ (quasiExp p)⁻¹ := fun k ↦ by
    have hk : ‖F k‖ ^ quasiExp p ≤ max R 0 := by
      have hmem : F k ∈ Metric.closedBall (0 : lp E p) R := hR ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right_quasi] at hmem
      exact hmem.trans (le_max_left R 0)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (_root_.lp.norm_nonneg' _) _) hk
      (inv_nonneg.mpr hs.le)
    rwa [← Real.rpow_mul (_root_.lp.norm_nonneg' _), mul_inv_cancel₀ hs.ne', Real.rpow_one] at hpow
  have hf_mem : Memℓp f p := by
    rcases eq_top_or_lt_top p with rfl | hlt
    · refine memℓp_infty ⟨(max R 0) ^ (quasiExp ∞)⁻¹, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact _root_.lp.norm_apply_le_of_tendsto (Eventually.of_forall hCF) hf i
    · exact memℓp_gen' (sum_rpow_le_of_tendsto_of_pos hlt.ne (Eventually.of_forall hCF) hf)
  refine ⟨⟨f, hf_mem⟩, Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hF
  obtain ⟨N, hN⟩ := hF ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm_sub_rpow_quasiExp]
  have hle : ‖F n - ⟨f, hf_mem⟩‖ ≤ ε ^ (quasiExp p)⁻¹ := by
    refine norm_le_of_tendsto_of_pos (F := fun m ↦ F n - F m) (l := atTop) ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      have hdist : ‖F n - F m‖ ^ quasiExp p < ε := hN n hn m hm
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (_root_.lp.norm_nonneg' _) _) hdist.le
        (inv_nonneg.mpr hs.le)
      rwa [← Real.rpow_mul (_root_.lp.norm_nonneg' _), mul_inv_cancel₀ hs.ne',
        Real.rpow_one] at hpow
    · rw [tendsto_pi_nhds]
      intro i
      exact (hf.apply_nhds i).const_sub (F n i)
  calc ‖F n - ⟨f, hf_mem⟩‖ ^ quasiExp p
      ≤ (ε ^ (quasiExp p)⁻¹) ^ quasiExp p :=
        Real.rpow_le_rpow (_root_.lp.norm_nonneg' _) hle hs.le
    _ = ε := by rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]

namespace QuasiBanachLp
attribute [scoped instance] PaperLib.lp.quasiCompleteSpace
end QuasiBanachLp

end QuasiTopology

section EvalQuasi

open scoped QuasiBanachLp

variable {α : Type*} (𝕜 : Type*) [NormedRing 𝕜] (E : α → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
  (p : ℝ≥0∞) [Fact (0 < p)]

/-- Coordinate evaluation $x \mapsto x_i$ as a continuous linear map on `lp E p` under the
quasi-Banach topology for all $0 < p \le \infty$. -/
def evalQuasiCLM (i : α) : lp E p →L[𝕜] E i where
  __ := _root_.lp.evalₗ E p i
  cont := continuous_eval_quasi i

/-- Applying `PaperLib.lp.evalQuasiCLM` evaluates a sequence at coordinate `i`. -/
@[simp]
theorem evalQuasiCLM_apply (i : α) (x : lp E p) : evalQuasiCLM 𝕜 E p i x = x i :=
  (rfl)

end EvalQuasi

/-! ### Section 4: `p`-series membership criterion -/

section PSeries

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The $p$-series test sequence $a_r(n) := (n + 1)^{-r} \in \mathbb{K}$ for $r \in \mathbb{R}$
and $n \in \mathbb{N}$. -/
noncomputable def pSeriesSeq (r : ℝ) (n : ℕ) : 𝕜 :=
  (((n + 1 : ℝ) ^ (-r) : ℝ) : 𝕜)

/-- Definitional expansion of `PaperLib.lp.pSeriesSeq`. -/
theorem pSeriesSeq_def (r : ℝ) :
    pSeriesSeq 𝕜 r = fun n : ℕ ↦ (((n + 1 : ℝ) ^ (-r) : ℝ) : 𝕜) :=
  (rfl)

/-- Evaluation of `PaperLib.lp.pSeriesSeq` at index `n`. -/
@[simp]
theorem pSeriesSeq_apply (r : ℝ) (n : ℕ) :
    pSeriesSeq 𝕜 r n = (((n + 1 : ℝ) ^ (-r) : ℝ) : 𝕜) :=
  (rfl)

/-- Norm of the $n$-th entry of `PaperLib.lp.pSeriesSeq 𝕜 r`. -/
theorem norm_pSeriesSeq (r : ℝ) (n : ℕ) :
    ‖pSeriesSeq 𝕜 r n‖ = (n + 1 : ℝ) ^ (-r) := by
  rw [pSeriesSeq_apply, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]

variable {𝕜}

/-- For $0 < q < \infty$, the sequence $a_r(n) = (n + 1)^{-r}$ belongs to $\ell_q(\mathbb{N};
\mathbb{K})$ if and only if $r q > 1$. -/
theorem memℓp_pSeriesSeq_iff {r : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    Memℓp (pSeriesSeq 𝕜 r) q ↔ 1 < r * q.toReal := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [memℓp_gen_iff hq]
  have hfun : (fun n : ℕ ↦ ‖pSeriesSeq 𝕜 r n‖ ^ q.toReal) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(r * q.toReal)) := by
    ext n
    rw [norm_pSeriesSeq, ← Real.rpow_mul (by positivity), neg_mul, Nat.cast_add, Nat.cast_one]
  rw [hfun, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(r * q.toReal))) 1,
    Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- For $0 < q_0 < p < \infty$, the sequence $a_{1 / q_0}$ belongs to
$\ell_p(\mathbb{N}; \mathbb{K})$. -/
theorem memℓp_pSeriesSeq_inv {q₀ p : ℝ≥0∞} (hq₀ : 0 < q₀) (hqp : q₀ < p) (hptop : p ≠ ∞) :
    Memℓp (pSeriesSeq 𝕜 (q₀.toReal)⁻¹) p := by
  have hp0 : p ≠ 0 := (hq₀.trans hqp).ne'
  have hq₀top : q₀ ≠ ∞ := ne_top_of_lt (hqp.trans_le le_top)
  have hq₀r : 0 < q₀.toReal := ENNReal.toReal_pos hq₀.ne' hq₀top
  have hlt : q₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hq₀top hptop).mpr hqp
  rw [memℓp_pSeriesSeq_iff hp0 hptop, inv_mul_eq_div, one_lt_div hq₀r]
  exact hlt

/-- For $0 < q_0 < \infty$ and any $0 \le q \le q_0$, the sequence $a_{1 / q_0}$ does not belong
to $\ell_q(\mathbb{N}; \mathbb{K})$. -/
theorem not_memℓp_pSeriesSeq_inv {q₀ q : ℝ≥0∞} (hq₀ : 0 < q₀) (hq₀top : q₀ ≠ ∞) (hqq₀ : q ≤ q₀) :
    ¬ Memℓp (pSeriesSeq 𝕜 (q₀.toReal)⁻¹) q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [memℓp_zero_iff]
    have hsupp : {n : ℕ | pSeriesSeq 𝕜 (q₀.toReal)⁻¹ n ≠ 0} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pSeriesSeq_apply, ne_eq,
        RCLike.ofReal_eq_zero]
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [hsupp]
    exact Set.infinite_univ
  · have hqtop : q ≠ ∞ := ne_top_of_le_ne_top hq₀top hqq₀
    have hq₀r : 0 < q₀.toReal := ENNReal.toReal_pos hq₀.ne' hq₀top
    have hle : q.toReal ≤ q₀.toReal := ENNReal.toReal_mono hq₀top hqq₀
    rw [memℓp_pSeriesSeq_iff hq0 hqtop, not_lt, inv_mul_eq_div, div_le_one hq₀r]
    exact hle

end PSeries

/-! ### Section 5: Absolute `s(p)`-summability and continuous series synthesis -/

section SeriesSynthesis

open scoped QuasiBanachLp

variable {ι α : Type*} {E : α → Type*} [∀ j, NormedAddCommGroup (E j)]
  {p : ℝ≥0∞} [hp : Fact (0 < p)]

/-- Absolute $s(p)$-summability implies unconditional summability in $(\ell_p(I; E), d_p)$ when
every fiber $E_j$ is complete. -/
theorem summable_of_summable_norm_rpow_quasiExp [∀ j, CompleteSpace (E j)] {u : ι → lp E p}
    (hu : Summable fun i ↦ ‖u i‖ ^ quasiExp p) : Summable u := by
  classical
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖u i‖ ^ quasiExp p) atTop
      (𝓝 (∑' i, ‖u i‖ ^ quasiExp p)) := hu.hasSum
  rw [Metric.tendsto_nhds] at hsum
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hsum (ε / 2) (half_pos hε))
  refine ⟨s₀, fun s hs t ht ↦ ?_⟩
  have hsub : ∑ i ∈ s, u i - ∑ i ∈ t, u i = ∑ i ∈ s \ s₀, u i - ∑ i ∈ t \ s₀, u i := by
    have h1 : ∑ i ∈ s, u i = ∑ i ∈ s \ s₀, u i + ∑ i ∈ s₀, u i :=
      (Finset.sum_sdiff hs).symm
    have h2 : ∑ i ∈ t, u i = ∑ i ∈ t \ s₀, u i + ∑ i ∈ s₀, u i :=
      (Finset.sum_sdiff ht).symm
    rw [h1, h2, add_sub_add_right_eq_sub]
  have htail : ∀ r : Finset ι, s₀ ⊆ r → ∑ i ∈ r \ s₀, ‖u i‖ ^ quasiExp p < ε / 2 := fun r hr ↦ by
    have hle_tsum : ∑ i ∈ r, ‖u i‖ ^ quasiExp p ≤ ∑' i, ‖u i‖ ^ quasiExp p :=
      hu.sum_le_tsum r fun _ _ ↦ Real.rpow_nonneg (_root_.lp.norm_nonneg' _) _
    have hle_s0 : ∑ i ∈ s₀, ‖u i‖ ^ quasiExp p ≤ ∑' i, ‖u i‖ ^ quasiExp p :=
      hu.sum_le_tsum s₀ fun _ _ ↦ Real.rpow_nonneg (_root_.lp.norm_nonneg' _) _
    have hs0_dist := hs₀ s₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_s0), neg_sub] at hs0_dist
    have hdiff : ∑ i ∈ r \ s₀, ‖u i‖ ^ quasiExp p =
        ∑ i ∈ r, ‖u i‖ ^ quasiExp p - ∑ i ∈ s₀, ‖u i‖ ^ quasiExp p :=
      eq_sub_of_add_eq (Finset.sum_sdiff hr)
    linarith
  calc dist (∑ i ∈ s, u i) (∑ i ∈ t, u i)
      = ‖∑ i ∈ s \ s₀, u i - ∑ i ∈ t \ s₀, u i‖ ^ quasiExp p := by
        rw [dist_eq_norm_sub_rpow_quasiExp, hsub]
    _ ≤ ‖∑ i ∈ s \ s₀, u i‖ ^ quasiExp p + ‖∑ i ∈ t \ s₀, u i‖ ^ quasiExp p :=
        norm_sub_rpow_quasiExp_le hp.out _ _
    _ ≤ ∑ i ∈ s \ s₀, ‖u i‖ ^ quasiExp p + ∑ i ∈ t \ s₀, ‖u i‖ ^ quasiExp p :=
        add_le_add (norm_sum_rpow_quasiExp_le hp.out _ _) (norm_sum_rpow_quasiExp_le hp.out _ _)
    _ < ε / 2 + ε / 2 := add_lt_add (htail s hs) (htail t ht)
    _ = ε := add_halves ε

/-- Countable subadditivity of the $s(p)$-power of the $\ell_p$ functional for absolutely
$s(p)$-summable families in $(\ell_p(I; E), d_p)$. -/
theorem norm_tsum_rpow_quasiExp_le [∀ j, CompleteSpace (E j)] {u : ι → lp E p}
    (hu : Summable fun i ↦ ‖u i‖ ^ quasiExp p) :
    ‖∑' i, u i‖ ^ quasiExp p ≤ ∑' i, ‖u i‖ ^ quasiExp p := by
  have hsum : HasSum u (∑' i, u i) := (summable_of_summable_norm_rpow_quasiExp hu).hasSum
  have hcont : Continuous (fun x : lp E p ↦ ‖x‖ ^ quasiExp p) :=
    continuous_norm_quasi.rpow_const fun _ ↦ Or.inr (quasiExp_nonneg p)
  exact le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hsum) hu.hasSum fun s ↦
    norm_sum_rpow_quasiExp_le hp.out s u

/-- Unconditional series in $(\ell_p(I; E), d_p)$ evaluate coordinatewise. -/
theorem tsum_apply_quasi {u : ι → lp E p} (hu : Summable u) (j : α) :
    (∑' i, u i) j = ∑' i, u i j := by
  let f : lp E p →+ E j :=
    { toFun := fun x ↦ x j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact (hu.hasSum.map f (continuous_eval_quasi j)).tsum_eq.symm

section Synthesis

variable {𝕜 : Type*} [NormedRing 𝕜] [∀ j, Module 𝕜 (E j)] [∀ j, IsBoundedSMul 𝕜 (E j)]

private theorem norm_smul_rpow_le_mul {C : ℝ} {c : 𝕜} {x : lp E p} (hx : ‖x‖ ≤ C) :
    ‖c • x‖ ^ quasiExp p ≤ C ^ quasiExp p * ‖c‖ ^ quasiExp p := by
  calc ‖c • x‖ ^ quasiExp p
      ≤ ‖c‖ ^ quasiExp p * ‖x‖ ^ quasiExp p := norm_const_smul_rpow_quasiExp_le hp.out c x
    _ ≤ ‖c‖ ^ quasiExp p * C ^ quasiExp p :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (_root_.lp.norm_nonneg' _) hx (quasiExp_nonneg p))
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = C ^ quasiExp p * ‖c‖ ^ quasiExp p := mul_comm _ _

private theorem summable_norm_smul_rpow_quasiExp {ε : ι → lp E p} {C : ℝ}
    (hε : ∀ i, ‖ε i‖ ≤ C) (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) :
    Summable fun i ↦ ‖a i • ε i‖ ^ quasiExp p := by
  have ha : Summable fun i ↦ ‖a i‖ ^ quasiExp p :=
    (_root_.lp.memℓp a).summable (quasiExp_pos hp.out)
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (_root_.lp.norm_nonneg' _) _)
    (fun i ↦ norm_smul_rpow_le_mul (hε i)) (ha.mul_left (C ^ quasiExp p))

variable [∀ j, CompleteSpace (E j)]

/-- For a uniformly bounded family $(\varepsilon_i)_{i \in \iota}$ in $\ell_p(I; E)$ and any
coefficient sequence $a \in \ell_{\widetilde{p}}(\iota; \mathbb{K})$, the synthesized series
$\sum_i a_i \varepsilon_i$ is unconditionally summable in $(\ell_p(I; E), d_p)$. -/
theorem summable_smul_of_norm_le {ε : ι → lp E p} {C : ℝ} (hε : ∀ i, ‖ε i‖ ≤ C)
    (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) :
    Summable fun i ↦ a i • ε i :=
  summable_of_summable_norm_rpow_quasiExp (summable_norm_smul_rpow_quasiExp hε a)

private theorem norm_tsum_smul_rpow_le {ε : ι → lp E p} {C : ℝ}
    (hε : ∀ i, ‖ε i‖ ≤ C) (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) :
    ‖∑' i, a i • ε i‖ ^ quasiExp p ≤ C ^ quasiExp p * ‖a‖ ^ quasiExp p := by
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  have ha : Summable fun i ↦ ‖a i‖ ^ quasiExp p := (_root_.lp.memℓp a).summable hs
  have hnorm_sum := summable_norm_smul_rpow_quasiExp hε a
  calc ‖∑' i, a i • ε i‖ ^ quasiExp p
      ≤ ∑' i, ‖a i • ε i‖ ^ quasiExp p := norm_tsum_rpow_quasiExp_le hnorm_sum
    _ ≤ ∑' i, C ^ quasiExp p * ‖a i‖ ^ quasiExp p :=
        hnorm_sum.tsum_le_tsum (fun i ↦ norm_smul_rpow_le_mul (hε i)) (ha.mul_left _)
    _ = C ^ quasiExp p * ∑' i, ‖a i‖ ^ quasiExp p := tsum_mul_left
    _ = C ^ quasiExp p * ‖a‖ ^ quasiExp p := by
        rw [quasiExp_def, ← _root_.lp.norm_rpow_eq_tsum hs a]

variable (𝕜) in
/-- Given a uniformly bounded family $(\varepsilon_i)_{i \in \iota}$ in $\ell_p(I; E)$ with
$\|\varepsilon_i\|_p \le C$, the continuous linear synthesis operator
$S \colon \ell_{\widetilde{p}}(\iota; \mathbb{K}) \to \ell_p(I; E)$,
$S(a) := \sum_i a_i \varepsilon_i$. -/
noncomputable def seriesSynthesisCLM (ε : ι → lp E p) {C : ℝ} (hC : 0 ≤ C)
    (hε : ∀ i, ‖ε i‖ ≤ C) :
    lp (fun _ : ι ↦ 𝕜) (tildeExp p) →L[𝕜] lp E p where
  toFun a := ∑' i, a i • ε i
  map_add' a b := by
    have ha := summable_smul_of_norm_le hε a
    have hb := summable_smul_of_norm_le hε b
    rw [← ha.tsum_add hb]
    congr 1
    funext i
    exact add_smul (a i) (b i) (ε i)
  map_smul' c a := by
    have ha := summable_smul_of_norm_le hε a
    simp only [RingHom.id_apply]
    let f : lp E p →+ lp E p :=
      { toFun := (c • ·)
        map_zero' := smul_zero c
        map_add' := smul_add c }
    have hmap := ha.hasSum.map f (continuous_const_smul c)
    change ∑' i, (c • a) i • ε i = f (∑' i, a i • ε i)
    rw [← hmap.tsum_eq]
    congr 1
    funext i
    exact mul_smul c (a i) (ε i)
  cont := by
    let K : ℝ≥0 := ⟨C ^ quasiExp p, Real.rpow_nonneg hC _⟩
    refine (LipschitzWith.of_dist_le_mul (K := K) fun a b ↦ ?_).continuous
    have hab : (∑' i, a i • ε i) - (∑' i, b i • ε i) = ∑' i, (a - b) i • ε i := by
      have ha := summable_smul_of_norm_le hε a
      have hb := summable_smul_of_norm_le hε b
      rw [← ha.tsum_sub hb]
      congr 1
      funext i
      exact (sub_smul (a i) (b i) (ε i)).symm
    rw [dist_eq_norm_sub_rpow_quasiExp, hab, dist_eq_norm_sub_rpow_quasiExp, quasiExp_tildeExp]
    exact norm_tsum_smul_rpow_le hε (a - b)

/-- Evaluation formula for `PaperLib.lp.seriesSynthesisCLM`. -/
@[simp]
theorem seriesSynthesisCLM_apply (ε : ι → lp E p) {C : ℝ} (hC : 0 ≤ C) (hε : ∀ i, ‖ε i‖ ≤ C)
    (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) :
    seriesSynthesisCLM 𝕜 ε hC hε a = ∑' i, a i • ε i :=
  (rfl)

/-- Applying `PaperLib.lp.seriesSynthesisCLM` to the $k$-th standard unit vector
`lp.single _ k 1` recovers $\varepsilon_k$. -/
theorem seriesSynthesisCLM_single [DecidableEq ι] (ε : ι → lp E p) {C : ℝ} (hC : 0 ≤ C)
    (hε : ∀ i, ‖ε i‖ ≤ C) (k : ι) :
    seriesSynthesisCLM 𝕜 ε hC hε (_root_.lp.single (tildeExp p) k (1 : 𝕜)) = ε k := by
  rw [seriesSynthesisCLM_apply, tsum_eq_single k]
  · simp
  · intro i hik
    rw [_root_.lp.single_apply_ne _ _ _ hik, zero_smul]

/-- Operator quasi-norm bound $\|S(a)\|_p \le C \|a\|_{\widetilde{p}}$ for
`PaperLib.lp.seriesSynthesisCLM`. -/
theorem norm_seriesSynthesisCLM_le (ε : ι → lp E p) {C : ℝ} (hC : 0 ≤ C) (hε : ∀ i, ‖ε i‖ ≤ C)
    (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) :
    ‖seriesSynthesisCLM 𝕜 ε hC hε a‖ ≤ C * ‖a‖ := by
  have hs : 0 < quasiExp p := quasiExp_pos hp.out
  rw [← Real.rpow_le_rpow_iff (_root_.lp.norm_nonneg' _)
    (mul_nonneg hC (_root_.lp.norm_nonneg' a)) hs,
    Real.mul_rpow hC (_root_.lp.norm_nonneg' a)]
  exact norm_tsum_smul_rpow_le hε a

/-- Coordinatewise evaluation $S(a)_j = \sum_i a_i \varepsilon_i(j)$ for
`PaperLib.lp.seriesSynthesisCLM`. -/
theorem seriesSynthesisCLM_apply_coord (ε : ι → lp E p) {C : ℝ} (hC : 0 ≤ C) (hε : ∀ i, ‖ε i‖ ≤ C)
    (a : lp (fun _ : ι ↦ 𝕜) (tildeExp p)) (j : α) :
    (seriesSynthesisCLM 𝕜 ε hC hε a) j = ∑' i, a i • ε i j := by
  rw [seriesSynthesisCLM_apply, tsum_apply_quasi (summable_smul_of_norm_le hε a) j]
  rfl

end Synthesis

end SeriesSynthesis

/-! ### Section 6: Non-vacuity and sharpness witnesses at `p = 1 / 2` -/

section NonVacuity

/-- At $p = 1 / 2$, $\widetilde{1 / 2} = 1 / 2$. -/
theorem tildeExp_half : tildeExp (1 / 2 : ℝ≥0∞) = 1 / 2 :=
  tildeExp_of_le_one (by norm_num)

/-- At $p = 1 / 2$, the real quasi-norm exponent is $s(1 / 2) = 1 / 2$. -/
theorem quasiExp_half : quasiExp (1 / 2 : ℝ≥0∞) = 1 / 2 := by
  rw [quasiExp_of_le_one (by norm_num)]
  norm_num

/-- Non-vacuity witness in the $0 < p < 1$ quasi-Banach regime: there exists a nonzero vector in
$\ell_{1/2}(\mathbb{N}; \mathbb{R})$ with strictly positive $\ell_{1/2}$ functional. -/
theorem exists_nonzero_memℓp_half :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞), x ≠ 0 ∧ 0 < ‖x‖ := by
  have hmem : Memℓp (pSeriesSeq ℝ 3) (1 / 2 : ℝ≥0∞) := by
    rw [memℓp_pSeriesSeq_iff (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⟨pSeriesSeq ℝ 3, hmem⟩, ?_, ?_⟩
  · intro hx
    have h0 : pSeriesSeq ℝ 3 0 = 0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞) ↦ f 0) hx
    norm_num [pSeriesSeq_apply] at h0
  · have h0 : (1 : ℝ) ≤ ‖(⟨pSeriesSeq ℝ 3, hmem⟩ : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞))‖ := by
      simpa [pSeriesSeq_apply] using
        _root_.lp.norm_apply_le_norm (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) ⟨pSeriesSeq ℝ 3, hmem⟩ 0
    linarith

/-- Sharpness witness for `PaperLib.lp.memℓp_pSeriesSeq_iff`: at the boundary
$r q = 2 \cdot (1 / 2) = 1$, the sequence $a_2(n) = (n + 1)^{-2}$ does not belong to
$\ell_{1/2}(\mathbb{N}; \mathbb{R})$. -/
theorem not_memℓp_pSeriesSeq_two_half :
    ¬ Memℓp (pSeriesSeq ℝ 2) (1 / 2 : ℝ≥0∞) := by
  rw [memℓp_pSeriesSeq_iff (by norm_num) (by norm_num)]
  norm_num

/-- Non-tautology witness in the $0 < p < 1$ regime: the usual triangle inequality fails strictly
in $\ell_{1/2}(\mathbb{N}; \mathbb{R})$ (while `PaperLib.lp.norm_add_rpow_quasiExp_le` holds). -/
theorem norm_add_gt_add_norm_half :
    ∃ x y : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞), ‖x‖ + ‖y‖ < ‖x + y‖ := by
  let x : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞) := _root_.lp.single (1 / 2 : ℝ≥0∞) 0 (1 : ℝ)
  let y : lp (fun _ : ℕ ↦ ℝ) (1 / 2 : ℝ≥0∞) := _root_.lp.single (1 / 2 : ℝ≥0∞) 1 (1 : ℝ)
  refine ⟨x, y, ?_⟩
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hhalf_r : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hx : ‖x‖ = 1 := by simp [x, _root_.lp.norm_single hhalf_pos]
  have hy : ‖y‖ = 1 := by simp [y, _root_.lp.norm_single hhalf_pos]
  have hsum : ‖x + y‖ ^ ((1 / 2 : ℝ≥0∞).toReal) = 2 := by
    have hxy : x + y = ∑ i ∈ ({0, 1} : Finset ℕ), _root_.lp.single (1 / 2 : ℝ≥0∞) i (1 : ℝ) := by
      simp [x, y]
    rw [hxy, _root_.lp.norm_sum_single (by norm_num)]
    simp
  have hnorm_xy : ‖x + y‖ = 4 := by
    have h := congrArg (· ^ (2 : ℝ)) hsum
    rw [hhalf_r, ← Real.rpow_mul (_root_.lp.norm_nonneg' _)] at h
    norm_num at h
    exact h
  linarith

end NonVacuity

end PaperLib.lp
