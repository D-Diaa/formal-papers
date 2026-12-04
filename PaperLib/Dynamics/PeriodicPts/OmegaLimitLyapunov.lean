/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Discrete-Time Lyapunov Vanishing on $\omega$-Limit Sets

This module develops discrete-time Lyapunov vanishing on $\omega$-limit sets and total discrete
limit sets (`Dynamics.discreteLimitSet`) in arbitrary topological spaces, together with metric and
normed periodic-point and $k$-iterate fixed-point exclusion laws and a period-$2$ obstruction for
negation on nontrivial real normed spaces.

## Main definitions

- `Dynamics.discreteLimitSet`: total discrete limit set $\bigcup_{x \in X} \omega_f(x)$ of a
  self-map $f : X \to X$ on a topological space.

## Main results

- `Dynamics.discreteLimitSet_def`, `Dynamics.mem_discreteLimitSet_iff`,
  `Dynamics.discreteOmegaLimit_subset_discreteLimitSet`,
  `Dynamics.mem_discreteOmegaLimit_self_of_isPeriodicPt`,
  `Dynamics.mem_discreteLimitSet_of_isPeriodicPt`,
  `Dynamics.periodicPts_subset_discreteLimitSet`,
  `Dynamics.fixedPoints_subset_discreteLimitSet`: basic membership and containment properties
  $\mathrm{Fix}(f) \subseteq \mathrm{Per}(f) \subseteq L(f)$.
- `Dynamics.monotone_comp_iterate_of_nonneg_le`, `Dynamics.le_sub_iterate_of_lt`: monotonicity and
  telescoping along forward iterates under $0 \le g(z) \le V(f(z)) - V(z)$.
- `Dynamics.eq_zero_of_mem_discreteOmegaLimit_of_continuousAt`,
  `Dynamics.eq_zero_of_mem_discreteLimitSet_of_continuous`: Lyapunov vanishing on $\omega_f(x)$ and
  on `Dynamics.discreteLimitSet` in arbitrary topological spaces without continuity of $f$,
  Hausdorff separation, or first-countability.
- `Dynamics.mem_fixedPoints_iterate_of_mem_discreteOmegaLimit`,
  `Dynamics.discreteLimitSet_subset_fixedPoints_iterate_of_continuous`,
  `Dynamics.periodicPts_subset_fixedPoints_iterate_of_continuous`,
  `Dynamics.minimalPeriod_dvd_of_mem_periodicPts_of_continuous`,
  `Dynamics.minimalPeriod_dvd_of_mem_discreteLimitSet_of_continuous`,
  `Dynamics.periodicPts_eq_fixedPoints_of_continuous`,
  `Dynamics.discreteLimitSet_eq_fixedPoints_of_continuous` (and their `[NormedAddCommGroup]`
  `*_norm` specializations): $k$-iterate fixed-point containment, minimal-period divisibility, and
  $k = 1$ collapse onto `Function.fixedPoints`.
- `Dynamics.not_exists_lyapunov_neg`: period-$2$ Lyapunov obstruction for the reflection
  $x \mapsto -x$ on any nontrivial real normed space.

## References

* [A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical
  Systems*][katok_hasselblatt_1995], Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187.
* [M. Brin and G. Stuck, *Introduction to Dynamical Systems*][brin_stuck_2002], Cambridge
  University Press, 2002, doi:10.1017/cbo9780511755316.
* [L. Perko, *Differential Equations and Dynamical Systems*][perko_2001], Texts in Applied
  Mathematics 7, Springer, 2001, doi:10.1007/978-1-4613-0003-8.
* [J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*][guckenheimer_holmes_1983], Applied Mathematical Sciences 42, Springer, 1983,
  doi:10.1007/978-1-4612-1140-2.

## Tags

omega-limit set, discrete limit set, Lyapunov function, periodic points
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

section DiscreteLimitSet

variable {X : Type*} [TopologicalSpace X]

/-- The total discrete limit set $L(f) := \bigcup_{x \in X} \omega_f(x)$ of a self-map
$f : X \to X$, collecting all $\omega$-limit points across all initial states $x \in X$. -/
@[expose] def discreteLimitSet (f : X → X) : Set X :=
  ⋃ x : X, discreteOmegaLimit f x

/-- Definitional unfolding of `Dynamics.discreteLimitSet`. -/
lemma discreteLimitSet_def (f : X → X) :
    discreteLimitSet f = ⋃ x : X, discreteOmegaLimit f x := rfl

/-- Membership characterization for `Dynamics.discreteLimitSet`. -/
lemma mem_discreteLimitSet_iff {f : X → X} {y : X} :
    y ∈ discreteLimitSet f ↔ ∃ x : X, y ∈ discreteOmegaLimit f x := by
  rw [discreteLimitSet_def, mem_iUnion]

/-- Every individual $\omega$-limit set $\omega_f(x)$ is contained in `Dynamics.discreteLimitSet`.
-/
lemma discreteOmegaLimit_subset_discreteLimitSet (f : X → X) (x : X) :
    discreteOmegaLimit f x ⊆ discreteLimitSet f :=
  fun _ hy ↦ mem_discreteLimitSet_iff.mpr ⟨x, hy⟩

/-- Every periodic point $y$ of positive period $p > 0$ under $f : X \to X$ belongs to its own
discrete $\omega$-limit set $\omega_f(y)$, on any topological space $X$ without continuity or
separation hypotheses. -/
theorem mem_discreteOmegaLimit_self_of_isPeriodicPt {f : X → X} {p : ℕ} {y : X}
    (hp : 0 < p) (hy : IsPeriodicPt f p y) :
    y ∈ discreteOmegaLimit f y := by
  rw [mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro W hW
  rw [frequently_atTop]
  intro N
  refine ⟨(N + 1) * p, ?_, ?_⟩
  · exact le_trans (Nat.le_add_right N 1) (Nat.le_mul_of_pos_right (N + 1) hp)
  · rw [(hy.const_mul (N + 1)).eq]
    exact mem_of_mem_nhds hW

/-- Every periodic point of positive period $p > 0$ belongs to `Dynamics.discreteLimitSet`. -/
theorem mem_discreteLimitSet_of_isPeriodicPt {f : X → X} {p : ℕ} {y : X}
    (hp : 0 < p) (hy : IsPeriodicPt f p y) :
    y ∈ discreteLimitSet f :=
  discreteOmegaLimit_subset_discreteLimitSet f y
    (mem_discreteOmegaLimit_self_of_isPeriodicPt hp hy)

/-- All periodic points of $f$ belong to `Dynamics.discreteLimitSet`:
$\mathrm{Per}(f) \subseteq L(f)$. -/
theorem periodicPts_subset_discreteLimitSet (f : X → X) :
    periodicPts f ⊆ discreteLimitSet f := by
  rintro y ⟨p, hp, hy⟩
  exact mem_discreteLimitSet_of_isPeriodicPt hp hy

/-- All fixed points of $f$ belong to `Dynamics.discreteLimitSet`:
$\mathrm{Fix}(f) \subseteq L(f)$. -/
theorem fixedPoints_subset_discreteLimitSet (f : X → X) :
    fixedPoints f ⊆ discreteLimitSet f :=
  fun _ hy ↦ mem_discreteLimitSet_of_isPeriodicPt Nat.zero_lt_one (hy.isPeriodicPt 1)

end DiscreteLimitSet

section LyapunovIterateMonotonicity

variable {X : Type*}

/-- If $0 \le g(z) \le V(f(z)) - V(z)$ for all $z \in X$, then the composite sequence
$n \mapsto V(f^{[n]}(x))$ is monotone on $\mathbb{N}$ for every initial point $x \in X$. -/
theorem monotone_comp_iterate_of_nonneg_le {f : X → X} {V g : X → ℝ}
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ V (f z) - V z) (x : X) :
    Monotone (fun n : ℕ ↦ V (f^[n] x)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hstep : 0 ≤ V (f (f^[n] x)) - V (f^[n] x) :=
    le_trans (hg_nonneg (f^[n] x)) (hg_le (f^[n] x))
  rw [iterate_succ_apply']
  linarith

/-- Under $0 \le g(z) \le V(f(z)) - V(z)$ for all $z \in X$, telescoping along forward iterates
yields $g(f^{[n]}(x)) \le V(f^{[m]}(x)) - V(f^{[n]}(x))$ whenever $n < m$. -/
theorem le_sub_iterate_of_lt {f : X → X} {V g : X → ℝ}
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ V (f z) - V z)
    (x : X) {n m : ℕ} (hnm : n < m) :
    g (f^[n] x) ≤ V (f^[m] x) - V (f^[n] x) := by
  have hmono : V (f^[n + 1] x) ≤ V (f^[m] x) :=
    monotone_comp_iterate_of_nonneg_le hg_nonneg hg_le x (Nat.succ_le_of_lt hnm)
  have hstep : g (f^[n] x) ≤ V (f (f^[n] x)) - V (f^[n] x) := hg_le (f^[n] x)
  rw [iterate_succ_apply'] at hmono
  linarith

end LyapunovIterateMonotonicity

section OmegaLimitLyapunovVanishing

variable {X : Type*} [TopologicalSpace X]

/-- **Discrete-time Lyapunov vanishing on $\omega$-limit sets**: on an arbitrary topological space
$X$ (without first-countability, Hausdorff separation, or continuity of $f$), if
$0 \le g(z) \le V(f(z)) - V(z)$ for all $z \in X$ and both $V$ and $g$ are continuous at
$y \in \omega_f(x)$, then $g(y) = 0$. -/
theorem eq_zero_of_mem_discreteOmegaLimit_of_continuousAt {f : X → X} {V g : X → ℝ} {x y : X}
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ V (f z) - V z)
    (hV : ContinuousAt V y) (hg : ContinuousAt g y) (hy : y ∈ discreteOmegaLimit f x) :
    g y = 0 := by
  by_contra hne
  have hpos : 0 < g y := lt_of_le_of_ne (hg_nonneg y) (Ne.symm hne)
  let ε : ℝ := g y / 2
  have hε : 0 < ε := half_pos hpos
  let W : Set X := V ⁻¹' Ioo (V y - ε / 2) (V y + ε / 2) ∩ g ⁻¹' Ioi ε
  have hW_V : V ⁻¹' Ioo (V y - ε / 2) (V y + ε / 2) ∈ 𝓝 y :=
    hV.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ⟨sub_lt_self (V y) (half_pos hε),
        lt_add_of_pos_right (V y) (half_pos hε)⟩)
  have hW_g : g ⁻¹' Ioi ε ∈ 𝓝 y :=
    hg.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hpos))
  have hW : W ∈ 𝓝 y := inter_mem hW_V hW_g
  have hfreq : ∃ᶠ n : ℕ in atTop, f^[n] x ∈ W :=
    (mem_discreteOmegaLimit_iff_mapClusterPt.mp hy).frequently hW
  rw [frequently_atTop] at hfreq
  obtain ⟨n₀, -, hn₀W⟩ := hfreq 0
  obtain ⟨m, hm_ge, hmW⟩ := hfreq (n₀ + 1)
  have htel : g (f^[n₀] x) ≤ V (f^[m] x) - V (f^[n₀] x) :=
    le_sub_iterate_of_lt hg_nonneg hg_le x (Nat.lt_of_succ_le hm_ge)
  rcases hn₀W with ⟨⟨hn₀V_lo, _⟩, hn₀g⟩
  rcases hmW with ⟨⟨_, hmV_hi⟩, _⟩
  simp only [mem_preimage, mem_Ioi] at hn₀g hn₀V_lo hmV_hi
  linarith

/-- **Global discrete-time Lyapunov vanishing on the discrete limit set**: if $0 \le g(z) \le
V(f(z)) - V(z)$ for all $z \in X$ and both $V$ and $g$ are continuous on $X$, then $g(y) = 0$
for every $y \in L(f)$. -/
theorem eq_zero_of_mem_discreteLimitSet_of_continuous {f : X → X} {V g : X → ℝ}
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_le : ∀ z, g z ≤ V (f z) - V z)
    (hV : Continuous V) (hg : Continuous g) {y : X} (hy : y ∈ discreteLimitSet f) :
    g y = 0 := by
  rcases mem_discreteLimitSet_iff.mp hy with ⟨x, hx⟩
  exact eq_zero_of_mem_discreteOmegaLimit_of_continuousAt hg_nonneg hg_le
    hV.continuousAt hg.continuousAt hx

end OmegaLimitLyapunovVanishing

section MetricPeriodicExclusion

variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, if $\mathrm{dist}(f^{[k]}(z), z)^2 \le V(f(z)) - V(z)$ everywhere and
$V, f^{[k]}$ are continuous at $y \in \omega_f(x)$, then $y \in \mathrm{Fix}(f^{[k]})$. -/
theorem mem_fixedPoints_iterate_of_mem_discreteOmegaLimit {f : X → X} {V : X → ℝ} {k : ℕ} {x y : X}
    (hV : ContinuousAt V y) (hf : ContinuousAt (f^[k]) y)
    (hlyap : ∀ z, (dist (f^[k] z) z) ^ 2 ≤ V (f z) - V z)
    (hy : y ∈ discreteOmegaLimit f x) :
    y ∈ fixedPoints (f^[k]) := by
  have hzero := eq_zero_of_mem_discreteOmegaLimit_of_continuousAt
    (g := fun z ↦ (dist (f^[k] z) z) ^ 2)
    (fun z ↦ sq_nonneg _) hlyap hV ((hf.dist continuousAt_id).pow 2) hy
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Under global continuity of $V$ and $f^{[k]}$ and the discrete Lyapunov bound
$\mathrm{dist}(f^{[k]}(z), z)^2 \le V(f(z)) - V(z)$, every point of `Dynamics.discreteLimitSet`
is fixed by $f^{[k]}$. -/
theorem discreteLimitSet_subset_fixedPoints_iterate_of_continuous
    {f : X → X} {V : X → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, (dist (f^[k] z) z) ^ 2 ≤ V (f z) - V z) :
    discreteLimitSet f ⊆ fixedPoints (f^[k]) := by
  intro y hy
  rcases mem_discreteLimitSet_iff.mp hy with ⟨x, hx⟩
  exact mem_fixedPoints_iterate_of_mem_discreteOmegaLimit hV.continuousAt hf.continuousAt hlyap hx

/-- Under global continuity of $V$ and $f^{[k]}$ and the discrete Lyapunov bound
$\mathrm{dist}(f^{[k]}(z), z)^2 \le V(f(z)) - V(z)$, every periodic point of $f$ is fixed by
$f^{[k]}$. -/
theorem periodicPts_subset_fixedPoints_iterate_of_continuous
    {f : X → X} {V : X → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, (dist (f^[k] z) z) ^ 2 ≤ V (f z) - V z) :
    periodicPts f ⊆ fixedPoints (f^[k]) :=
  (periodicPts_subset_discreteLimitSet f).trans
    (discreteLimitSet_subset_fixedPoints_iterate_of_continuous hV hf hlyap)

/-- Under the hypotheses of `Dynamics.periodicPts_subset_fixedPoints_iterate_of_continuous`, the
minimal period of every periodic point $y \in \mathrm{Per}(f)$ divides $k$. -/
theorem minimalPeriod_dvd_of_mem_periodicPts_of_continuous
    {f : X → X} {V : X → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, (dist (f^[k] z) z) ^ 2 ≤ V (f z) - V z)
    {y : X} (hy : y ∈ periodicPts f) :
    minimalPeriod f y ∣ k :=
  isPeriodicPt_iff_minimalPeriod_dvd.mp
    (periodicPts_subset_fixedPoints_iterate_of_continuous hV hf hlyap hy)

/-- Under global continuity of $V$ and $f^{[k]}$ with $k > 0$ and the discrete Lyapunov bound
$\mathrm{dist}(f^{[k]}(z), z)^2 \le V(f(z)) - V(z)$, every point $y \in L(f)$ is periodic with
$0 < \mathrm{per}_f(y) \mid k$. -/
theorem minimalPeriod_dvd_of_mem_discreteLimitSet_of_continuous
    {f : X → X} {V : X → ℝ} {k : ℕ} (hk : 0 < k) (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, (dist (f^[k] z) z) ^ 2 ≤ V (f z) - V z)
    {y : X} (hy : y ∈ discreteLimitSet f) :
    y ∈ periodicPts f ∧ 0 < minimalPeriod f y ∧ minimalPeriod f y ∣ k := by
  have hper : IsPeriodicPt f k y :=
    discreteLimitSet_subset_fixedPoints_iterate_of_continuous hV hf hlyap hy
  exact ⟨mk_mem_periodicPts hk hper, hper.minimalPeriod_pos hk, hper.minimalPeriod_dvd⟩

/-- When $k = 1$, a continuous Lyapunov certificate $\mathrm{dist}(f(z), z)^2 \le V(f(z)) - V(z)$
forces $\mathrm{Per}(f) = \mathrm{Fix}(f)$. -/
theorem periodicPts_eq_fixedPoints_of_continuous
    {f : X → X} {V : X → ℝ} (hV : Continuous V) (hf : Continuous f)
    (hlyap : ∀ z, (dist (f z) z) ^ 2 ≤ V (f z) - V z) :
    periodicPts f = fixedPoints f := by
  refine Subset.antisymm ?_ fun _ hy ↦ mk_mem_periodicPts Nat.zero_lt_one (hy.isPeriodicPt 1)
  simpa only [iterate_one] using
    periodicPts_subset_fixedPoints_iterate_of_continuous (k := 1) hV
      (by simpa only [iterate_one] using hf) (by simpa only [iterate_one] using hlyap)

/-- When $k = 1$, a continuous Lyapunov certificate $\mathrm{dist}(f(z), z)^2 \le V(f(z)) - V(z)$
for continuous $f$ collapses the total discrete limit set onto $\mathrm{Fix}(f)$:
$L(f) = \mathrm{Fix}(f)$. -/
theorem discreteLimitSet_eq_fixedPoints_of_continuous
    {f : X → X} {V : X → ℝ} (hV : Continuous V) (hf : Continuous f)
    (hlyap : ∀ z, (dist (f z) z) ^ 2 ≤ V (f z) - V z) :
    discreteLimitSet f = fixedPoints f := by
  refine Subset.antisymm ?_ (fixedPoints_subset_discreteLimitSet f)
  simpa only [iterate_one] using
    discreteLimitSet_subset_fixedPoints_iterate_of_continuous (k := 1) hV
      (by simpa only [iterate_one] using hf) (by simpa only [iterate_one] using hlyap)

end MetricPeriodicExclusion

section NormedPeriodicExclusion

variable {E : Type*} [NormedAddCommGroup E]

/-- Normed specialization of `Dynamics.mem_fixedPoints_iterate_of_mem_discreteOmegaLimit`. -/
theorem mem_fixedPoints_iterate_of_mem_discreteOmegaLimit_norm
    {f : E → E} {V : E → ℝ} {k : ℕ} {x y : E}
    (hV : ContinuousAt V y) (hf : ContinuousAt (f^[k]) y)
    (hlyap : ∀ z, ‖f^[k] z - z‖ ^ 2 ≤ V (f z) - V z)
    (hy : y ∈ discreteOmegaLimit f x) :
    y ∈ fixedPoints (f^[k]) :=
  mem_fixedPoints_iterate_of_mem_discreteOmegaLimit hV hf
    (fun z ↦ by rw [dist_eq_norm]; exact hlyap z) hy

/-- Normed specialization of `Dynamics.discreteLimitSet_subset_fixedPoints_iterate_of_continuous`.
-/
theorem discreteLimitSet_subset_fixedPoints_iterate_of_continuous_norm
    {f : E → E} {V : E → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, ‖f^[k] z - z‖ ^ 2 ≤ V (f z) - V z) :
    discreteLimitSet f ⊆ fixedPoints (f^[k]) :=
  discreteLimitSet_subset_fixedPoints_iterate_of_continuous hV hf
    fun z ↦ by rw [dist_eq_norm]; exact hlyap z

/-- Normed specialization of `Dynamics.periodicPts_subset_fixedPoints_iterate_of_continuous`. -/
theorem periodicPts_subset_fixedPoints_iterate_of_continuous_norm
    {f : E → E} {V : E → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, ‖f^[k] z - z‖ ^ 2 ≤ V (f z) - V z) :
    periodicPts f ⊆ fixedPoints (f^[k]) :=
  periodicPts_subset_fixedPoints_iterate_of_continuous hV hf
    fun z ↦ by rw [dist_eq_norm]; exact hlyap z

/-- Normed specialization of `Dynamics.minimalPeriod_dvd_of_mem_periodicPts_of_continuous`. -/
theorem minimalPeriod_dvd_of_mem_periodicPts_of_continuous_norm
    {f : E → E} {V : E → ℝ} {k : ℕ} (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, ‖f^[k] z - z‖ ^ 2 ≤ V (f z) - V z)
    {y : E} (hy : y ∈ periodicPts f) :
    minimalPeriod f y ∣ k :=
  minimalPeriod_dvd_of_mem_periodicPts_of_continuous hV hf
    (fun z ↦ by rw [dist_eq_norm]; exact hlyap z) hy

/-- Normed specialization of `Dynamics.minimalPeriod_dvd_of_mem_discreteLimitSet_of_continuous`. -/
theorem minimalPeriod_dvd_of_mem_discreteLimitSet_of_continuous_norm
    {f : E → E} {V : E → ℝ} {k : ℕ} (hk : 0 < k) (hV : Continuous V) (hf : Continuous (f^[k]))
    (hlyap : ∀ z, ‖f^[k] z - z‖ ^ 2 ≤ V (f z) - V z)
    {y : E} (hy : y ∈ discreteLimitSet f) :
    y ∈ periodicPts f ∧ 0 < minimalPeriod f y ∧ minimalPeriod f y ∣ k :=
  minimalPeriod_dvd_of_mem_discreteLimitSet_of_continuous hk hV hf
    (fun z ↦ by rw [dist_eq_norm]; exact hlyap z) hy

/-- Normed specialization of `Dynamics.periodicPts_eq_fixedPoints_of_continuous`. -/
theorem periodicPts_eq_fixedPoints_of_continuous_norm
    {f : E → E} {V : E → ℝ} (hV : Continuous V) (hf : Continuous f)
    (hlyap : ∀ z, ‖f z - z‖ ^ 2 ≤ V (f z) - V z) :
    periodicPts f = fixedPoints f :=
  periodicPts_eq_fixedPoints_of_continuous hV hf
    fun z ↦ by rw [dist_eq_norm]; exact hlyap z

/-- Normed specialization of `Dynamics.discreteLimitSet_eq_fixedPoints_of_continuous`. -/
theorem discreteLimitSet_eq_fixedPoints_of_continuous_norm
    {f : E → E} {V : E → ℝ} (hV : Continuous V) (hf : Continuous f)
    (hlyap : ∀ z, ‖f z - z‖ ^ 2 ≤ V (f z) - V z) :
    discreteLimitSet f = fixedPoints f :=
  discreteLimitSet_eq_fixedPoints_of_continuous hV hf
    fun z ↦ by rw [dist_eq_norm]; exact hlyap z

end NormedPeriodicExclusion

section LyapunovObstructions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Sharpness obstruction for the negation reflection $f(x) = -x$ on any nontrivial real normed
space $E$: no Lyapunov function $V : E \to \mathbb{R}$ (continuous or otherwise) can satisfy
$\|(-z) - z\|^2 \le V(-z) - V(z)$ for all $z \in E$. -/
theorem not_exists_lyapunov_neg :
    ¬ ∃ V : E → ℝ, ∀ z : E, ‖-z - z‖ ^ 2 ≤ V (-z) - V z := by
  rintro ⟨V, hV⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := hV v
  have h2 := hV (-v)
  rw [neg_neg] at h2
  have hdiff : -v - v = (-2 : ℝ) • v := by
    rw [show (-2 : ℝ) = -1 - 1 by norm_num, sub_smul, neg_one_smul, one_smul]
  have hnorm_pos : 0 < ‖-v - v‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonpos (by norm_num)]
    exact pow_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hv)) 2
  have h2_nn : 0 ≤ ‖v - -v‖ ^ 2 := sq_nonneg _
  linarith

end LyapunovObstructions

end Dynamics
