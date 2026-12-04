/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak Lower Semicontinuity, Uniform-Convexity Kadec--Klee Convergence, and the Direct Method

Under standard Lean axioms, this module develops abstract functional-analytic tools for the direct
method and $(S_+)$-compactness arguments in nonlinear variational analysis:

1. **Banach--Steinhaus boundedness and compact linear operators under weak convergence**: every
   weakly convergent sequence in a real seminormed space is norm-bounded, and every compact
   continuous linear operator $T : X \to Y$ maps weakly convergent sequences to norm-convergent
   sequences.
2. **Mazur--Hahn--Banach weak closedness and sequential weak lower semicontinuity**: weak closedness
   of norm-closed convex sets, sequential weak lower semicontinuity of continuous convex functionals
   (in eventual-bound, limit, eventual-strict-lower-bound, and `liminf` forms), and quasiconvex
   sequential weak lower semicontinuity of monotone compositions $\Psi \circ \Phi$.
3. **Coercivity and the Direct Method of the Calculus of Variations**: equivalence between
   cobounded-filter coercivity and norm coercivity, and global minimum attainment for coercive
   sequentially weakly lower semicontinuous functionals on reflexive real normed spaces.
4. **Gâteaux-to-Fréchet calculus, convex subgradients, Kadec--Klee, and $(S_+)$ convergence**: a
   mean-value Gâteaux-to-Fréchet differentiability criterion, the first-order convex subgradient
   inequality, midpoint and Kadec--Klee norm convergence in uniformly convex spaces, $(S_+)$ strong
   convergence for Fréchet-differentiable norm-power functionals, and a concrete coercive quadratic
   realization on $\mathbb{R}$.

## Main declarations

* `DoublePhase.isBounded_range_of_tendsto_toWeakSpace`,
  `DoublePhase.tendsto_compactOperator_of_tendsto_toWeakSpace`,
  `DoublePhase.tendsto_compactOperator_of_tendsto_toWeakSpace'`
* `DoublePhase.isClosed_weak_of_convex_isClosed`,
  `DoublePhase.mem_of_convex_isClosed_tendsto_toWeakSpace`,
  `DoublePhase.le_of_convex_continuous_eventually_le`,
  `DoublePhase.le_of_convex_continuous_tendsto_toWeakSpace`,
  `DoublePhase.eventually_gt_sub_of_convex_continuous_tendsto_toWeakSpace`,
  `DoublePhase.le_liminf_of_convex_continuous_tendsto_toWeakSpace`,
  `DoublePhase.le_of_eventually_le_monotone_comp_convex`,
  `DoublePhase.le_of_tendsto_monotone_comp_convex`,
  `DoublePhase.le_sub_of_monotone_comp_convex_and_tendsto`
* `DoublePhase.tendsto_cobounded_atTop_iff`,
  `DoublePhase.exists_isMinOn_univ_of_coercive_weakSeqLSC`
* `DoublePhase.hasFDerivAt_of_line_deriv_of_continuous`,
  `DoublePhase.sub_ge_fderiv_of_convexOn`,
  `DoublePhase.fderiv_sub_apply_self_nonneg_of_convexOn`,
  `DoublePhase.tendsto_of_tendsto_norm_of_tendsto_norm_add`,
  `DoublePhase.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`,
  `DoublePhase.tendsto_of_tendsto_toWeakSpace_of_fderiv_sub_nonpos`
* `DoublePhase.modelQuadratic`, `DoublePhase.isMinOn_modelQuadratic_one`
-/

public section

noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace DoublePhase

/-! ### Part 1: Banach--Steinhaus weak boundedness and compact linear operators -/

section WeakBoundedCompact

/-- Banach--Steinhaus boundedness of weakly convergent sequences: in any real seminormed space $X$,
if $u_n \rightharpoonup u_0$ weakly, then $\{u_n : n \in \mathbb{N}\}$ is norm-bounded. -/
theorem isBounded_range_of_tendsto_toWeakSpace
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    IsBounded (range u) := by
  let g : ℕ → StrongDual ℝ X →L[ℝ] ℝ := fun n ↦ NormedSpace.inclusionInDoubleDual ℝ X (u n)
  have hpt : ∀ φ : StrongDual ℝ X, ∃ C : ℝ, ∀ n : ℕ, ‖g n φ‖ ≤ C := fun φ ↦ by
    have hlim : Tendsto (fun n ↦ g n φ) atTop (𝓝 (φ u₀)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ).tendsto _).comp hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨(∑ k ∈ Finset.range N, ‖g k φ‖) + (‖φ u₀‖ + 1), fun n ↦ ?_⟩
    rcases lt_or_ge n N with hn | hn
    · have hle : ‖g n φ‖ ≤ ∑ k ∈ Finset.range N, ‖g k φ‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖g k φ‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith [norm_nonneg (φ u₀)]
    · have hdist : ‖g n φ - φ u₀‖ < 1 := dist_eq_norm (g n φ) (φ u₀) ▸ hN n hn
      have htri : ‖g n φ‖ ≤ ‖φ u₀‖ + ‖g n φ - φ u₀‖ := norm_le_insert' (g n φ) (φ u₀)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖g k φ‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C', ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [← (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map (u n)]
  exact hC' n

/-- A compact continuous linear operator $T : X \to Y$ from a real normed space into a real
seminormed space maps bounded weakly convergent sequences to norm-convergent sequences. -/
theorem tendsto_compactOperator_of_tendsto_toWeakSpace
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hbdd : IsBounded (range u))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : X)
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (show IsCompactOperator (T : X →ₗ[ℝ] Y) from hT).image_closedBall_subset_compact
      (𝕜₁ := ℝ) (σ₁₂ := RingHom.id ℝ) R
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hTu_K : ∀ k : ℕ, T (u (ns k)) ∈ K :=
    fun k ↦ hK_sub (mem_image_of_mem _ (hR ⟨ns k, rfl⟩))
  obtain ⟨y, _, φ, hφ, hy_lim⟩ := hK_comp.isSeqCompact hTu_K
  have hy_dist : dist y (T u₀) = 0 := by
    rw [dist_eq_norm]
    by_contra hne
    have hpos : 0 < ‖y - T u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hnot : y - T u₀ ∉ closedBall (0 : Y) 0 := by simp [hpos]
    obtain ⟨η, c, hη_lt, hη_gt⟩ :=
      geometric_hahn_banach_point_closed (convex_closedBall (0 : Y) 0) isClosed_closedBall hnot
    have hc_neg : c < 0 := by simpa using hη_gt 0 (mem_closedBall_self le_rfl)
    have hη_ne : η (y - T u₀) ≠ 0 := (hη_lt.trans hc_neg).ne
    have hlim₁ : Tendsto (fun k ↦ η (T (u (ns (φ k))))) atTop (𝓝 (η y)) :=
      (η.continuous.tendsto y).comp hy_lim
    have hlim₂ : Tendsto (fun k ↦ η (T (u (ns (φ k))))) atTop (𝓝 (η (T u₀))) := by
      have heval :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (η.comp T)).tendsto _).comp hw
      exact heval.comp (hns.comp hφ.tendsto_atTop)
    exact hη_ne (by rw [map_sub, sub_eq_zero]; exact tendsto_nhds_unique hlim₁ hlim₂)
  refine ⟨φ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hy_lim ε hε] with k hk
  exact (dist_triangle (T (u (ns (φ k)))) y (T u₀)).trans_lt (by rwa [hy_dist, add_zero])

/-- Unconditional compact-operator weak-to-norm continuity: any compact continuous linear operator
$T : X \to Y$ maps every weakly convergent sequence in $X$ to a norm-convergent sequence in $Y$,
using Banach--Steinhaus boundedness of weakly convergent sequences. -/
theorem tendsto_compactOperator_of_tendsto_toWeakSpace'
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) :=
  tendsto_compactOperator_of_tendsto_toWeakSpace hT (isBounded_range_of_tendsto_toWeakSpace hw) hw

end WeakBoundedCompact

/-! ### Part 2: Mazur--Hahn--Banach weak closedness and convex/quasiconvex weak LSC -/

section WeakLSC

/-- Mazur--Hahn--Banach weak closedness: the image in `WeakSpace ℝ X` of any norm-closed convex
subset of a real seminormed space is closed. -/
theorem isClosed_weak_of_convex_isClosed
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (hconv : Convex ℝ s) (hs : IsClosed s) :
    IsClosed (toWeakSpace ℝ X '' s) := by
  rw [← hs.closure_eq, hconv.toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- If $s \subseteq X$ is convex and norm-closed, $u_n \rightharpoonup u_0$ weakly, and $u_n \in s$
eventually, then $u_0 \in s$. -/
theorem mem_of_convex_isClosed_tendsto_toWeakSpace
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} (hconv : Convex ℝ s) (hs : IsClosed s) {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hmem : ∀ᶠ n in atTop, u n ∈ s) : u₀ ∈ s := by
  have hev : ∀ᶠ n in atTop, toWeakSpace ℝ X (u n) ∈ toWeakSpace ℝ X '' s :=
    hmem.mono fun _ hn ↦ mem_image_of_mem _ hn
  obtain ⟨_, hw_s, hw_eq⟩ := (isClosed_weak_of_convex_isClosed hconv hs).mem_of_tendsto hw hev
  exact (toWeakSpace ℝ X).injective hw_eq ▸ hw_s

/-- Eventual upper-bound form of sequential weak lower semicontinuity for a continuous convex
functional $\Phi : X \to \mathbb{R}$. -/
theorem le_of_convex_continuous_eventually_le
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hconv : ConvexOn ℝ univ Φ) (hcont : Continuous Φ)
    {u : ℕ → X} {u₀ : X} {c : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hle : ∀ᶠ n in atTop, Φ (u n) ≤ c) : Φ u₀ ≤ c := by
  have hsub_conv : Convex ℝ {x : X | Φ x ≤ c} := fun x hx y hy a b ha hb hab ↦
    (hconv.2 trivial trivial ha hb hab).trans
      (by calc a * Φ x + b * Φ y ≤ a * c + b * c :=
                add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
            _ = c := by rw [← add_mul, hab, one_mul])
  exact mem_of_convex_isClosed_tendsto_toWeakSpace hsub_conv
    (isClosed_le hcont continuous_const) hw hle

/-- Convergent-sequence form of sequential weak lower semicontinuity: if $\Phi : X \to \mathbb{R}$
is convex and continuous, $u_n \rightharpoonup u_0$ weakly, and $\Phi(u_n) \to c$, then
$\Phi(u_0) \le c$. -/
theorem le_of_convex_continuous_tendsto_toWeakSpace
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hconv : ConvexOn ℝ univ Φ) (hcont : Continuous Φ)
    {u : ℕ → X} {u₀ : X} {c : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hc : Tendsto (Φ ∘ u) atTop (𝓝 c)) : Φ u₀ ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦
    le_of_convex_continuous_eventually_le hconv hcont hw ?_
  exact ((tendsto_order.mp hc).2 (c + ε) (by linarith)).mono fun _ hn ↦ hn.le

/-- Eventual strict lower-bound form of sequential weak lower semicontinuity: if
$\Phi : X \to \mathbb{R}$ is convex and continuous and $u_n \rightharpoonup u_0$ weakly, then for
every $\varepsilon > 0$ one has $\Phi(u_0) - \varepsilon < \Phi(u_n)$ eventually. -/
theorem eventually_gt_sub_of_convex_continuous_tendsto_toWeakSpace
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hconv : ConvexOn ℝ univ Φ) (hcont : Continuous Φ)
    {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Φ u₀ - ε < Φ (u n) := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, Φ (u n) ≤ Φ u₀ - ε := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun _ hn ↦ not_lt.mp hn
  obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop hfreq
  have hle := le_of_convex_continuous_eventually_le hconv hcont
    (hw.comp hφ_mono.tendsto_atTop) (Eventually.of_forall hφ_le)
  linarith

/-- Limit-inferior form of sequential weak lower semicontinuity for a continuous convex functional
$\Phi : X \to \mathbb{R}$ along any weakly convergent sequence $u_n \rightharpoonup u_0$ whose
values $\Phi(u_n)$ do not diverge to $+\infty$. -/
theorem le_liminf_of_convex_continuous_tendsto_toWeakSpace
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hconv : ConvexOn ℝ univ Φ) (hcont : Continuous Φ)
    {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (Φ ∘ u)) :
    Φ u₀ ≤ Filter.liminf (Φ ∘ u) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, Φ u₀ - ε ≤ (Φ ∘ u) n :=
    (eventually_gt_sub_of_convex_continuous_tendsto_toWeakSpace hconv hcont hw hε).mono
      fun _ hn ↦ hn.le
  linarith [le_liminf_of_le hcobdd hev]

/-- Quasiconvex weak lower semicontinuity (eventual upper-bound form): if $\Phi : X \to \mathbb{R}$
is convex, continuous, and nonnegative and $\Psi : \mathbb{R} \to \mathbb{R}$ is continuous and
monotone nondecreasing on $[0, \infty)$, then every sublevel $\{x : \Psi(\Phi(x)) \le L\}$ is
weakly closed. -/
theorem le_of_eventually_le_monotone_comp_convex
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Ici 0))
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) {u : ℕ → X} {u₀ : X} {L : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hle : ∀ᶠ n in atTop, Ψ (Φ (u n)) ≤ L) : Ψ (Φ u₀) ≤ L := by
  have hs_closed : IsClosed {x : X | Ψ (Φ x) ≤ L} :=
    isClosed_le (hΨ_cont.comp_continuous hΦ_cont hΦ_nn) continuous_const
  have hs_conv : Convex ℝ {x : X | Ψ (Φ x) ≤ L} := fun x hx y hy a b ha hb hab ↦ by
    have hcomb : Φ (a • x + b • y) ≤ max (Φ x) (Φ y) :=
      (hΦ_conv.2 trivial trivial ha hb hab).trans
        (by calc a * Φ x + b * Φ y ≤ a * max (Φ x) (Φ y) + b * max (Φ x) (Φ y) := by
                  gcongr; exacts [le_max_left _ _, le_max_right _ _]
              _ = max (Φ x) (Φ y) := by rw [← add_mul, hab, one_mul])
    have hstep : Ψ (Φ (a • x + b • y)) ≤ Ψ (max (Φ x) (Φ y)) :=
      hΨ_mono (hΦ_nn _) ((hΦ_nn x).trans (le_max_left _ _)) hcomb
    rcases max_cases (Φ x) (Φ y) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hstep; exact hstep.trans hx
    · rw [hm] at hstep; exact hstep.trans hy
  exact mem_of_convex_isClosed_tendsto_toWeakSpace hs_conv hs_closed hw hle

/-- Sequential weak lower semicontinuity of a monotone continuous composition $\Psi \circ \Phi$: if
$\Phi \ge 0$ is convex and continuous, $\Psi$ is continuous and monotone nondecreasing on
$[0, \infty)$, $u_n \rightharpoonup u_0$ weakly, and $\Psi(\Phi(u_n)) \to L$, then
$\Psi(\Phi(u_0)) \le L$. -/
theorem le_of_tendsto_monotone_comp_convex
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Ici 0))
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) {u : ℕ → X} {u₀ : X} {L : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hL : Tendsto (fun n ↦ Ψ (Φ (u n))) atTop (𝓝 L)) : Ψ (Φ u₀) ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦
    le_of_eventually_le_monotone_comp_convex hΦ_conv hΦ_cont hΦ_nn hΨ_cont hΨ_mono hw ?_
  exact ((tendsto_order.mp hL).2 (L + ε) (by linarith)).mono fun _ hn ↦ hn.le

/-- Sequential weak lower semicontinuity of a difference $\Psi(\Phi(u)) - G(u)$ when
$\Psi \circ \Phi$ is a monotone composition of a nonnegative continuous convex functional and
$G(u_n) \to G(u_0)$ along $u_n \rightharpoonup u_0$. -/
theorem le_sub_of_monotone_comp_convex_and_tendsto
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Ici 0))
    (hΨ_mono : MonotoneOn Ψ (Ici 0)) {G : X → ℝ} {u : ℕ → X} {u₀ : X} {M : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hG : Tendsto (fun n ↦ G (u n)) atTop (𝓝 (G u₀)))
    (hM : ∀ n, Ψ (Φ (u n)) - G (u n) ≤ M) :
    Ψ (Φ u₀) - G u₀ ≤ M := by
  suffices h : Ψ (Φ u₀) ≤ M + G u₀ by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦
    le_of_eventually_le_monotone_comp_convex hΦ_conv hΦ_cont hΦ_nn hΨ_cont hΨ_mono hw ?_
  filter_upwards [(tendsto_order.mp hG).2 (G u₀ + ε) (by linarith)] with n hn
  linarith [hM n]

end WeakLSC

/-! ### Part 3: Coercivity and the Direct Method of the Calculus of Variations -/

section DirectMethod

/-- Equivalence between filter coercivity `Tendsto J (cobounded X) atTop` and norm coercivity
`∀ M, ∃ R, ∀ u, R ≤ ‖u‖ → M ≤ J u` on any seminormed group. -/
theorem tendsto_cobounded_atTop_iff {X : Type*} [SeminormedAddCommGroup X] {J : X → ℝ} :
    Tendsto J (cobounded X) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ u : X, R ≤ ‖u‖ → M ≤ J u := by
  rw [Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · have hcob : IsCobounded {u : X | M ≤ J u} := h M
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_compl_iff.mpr hcob)
    refine ⟨C + 1, fun u hu ↦ by_contra fun hnot ↦ ?_⟩
    have hle : ‖u‖ ≤ C := hC u hnot
    linarith
  · obtain ⟨R, hR⟩ := h M
    change IsCobounded {u : X | M ≤ J u}
    rw [← isBounded_compl_iff, isBounded_iff_forall_norm_le]
    refine ⟨R, fun u hu ↦ ?_⟩
    by_contra hgt
    exact hu (hR u (not_le.mp hgt).le)

/-- **Direct Method of the Calculus of Variations**: on a reflexive real normed space $X$, any
coercive functional $J : X \to \mathbb{R}$ whose sublevel bounds pass to weak sequential limits on
bounded sequences is bounded below and attains its global minimum on $X$. -/
theorem exists_isMinOn_univ_of_coercive_weakSeqLSC
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) {J : X → ℝ}
    (hcoerc : Tendsto J (cobounded X) atTop)
    (hlsc : ∀ (u : ℕ → X) (u₀ : X) (M : ℝ), IsBounded (range u) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) →
      (∀ n, J (u n) ≤ M) → J u₀ ≤ M) :
    BddBelow (range J) ∧ ∃ u_min : X, IsMinOn J univ u_min := by
  have hsub_bdd : ∀ A : ℝ, ∃ R ≥ 0, ∀ u : X, J u ≤ A → u ∈ closedBall (0 : X) R := fun A ↦ by
    obtain ⟨R, hR⟩ := tendsto_cobounded_atTop_iff.mp hcoerc (A + 1)
    refine ⟨max R 0, le_max_right _ _, fun u hu ↦ mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hgt
    have hR_le : R ≤ ‖u‖ := (le_max_left R 0).trans (not_le.mp hgt).le
    linarith [hR u hR_le]
  have hbdd : BddBelow (range J) := by
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ u : X, J u < min (J 0) (-(n : ℝ)) := fun n ↦ by
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_bddBelow_iff.mp hnot (min (J 0) (-(n : ℝ)))
      exact ⟨u, hu⟩
    choose u hu using hex
    obtain ⟨R, _, hR⟩ := hsub_bdd (J 0)
    have hu_cb : ∀ n : ℕ, toWeakSpace ℝ X (u n) ∈ toWeakSpace ℝ X '' closedBall (0 : X) R :=
      fun n ↦ mem_image_of_mem _ (hR (u n) ((hu n).le.trans (min_le_left _ _)))
    obtain ⟨_, ⟨w, _, rfl⟩, φ, hφ, hw_lim⟩ :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : X) R) hu_cb
    obtain ⟨m, hm⟩ := exists_nat_gt (-J w)
    let v : ℕ → X := fun k ↦ u (φ (k + m))
    have hv_bdd : IsBounded (range v) :=
      isBounded_closedBall.subset (by
        rintro _ ⟨k, rfl⟩
        exact hR _ ((hu _).le.trans (min_le_left _ _)))
    have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X w)) :=
      hw_lim.comp (tendsto_add_atTop_nat m)
    have hv_le : ∀ k : ℕ, J (v k) ≤ -(m : ℝ) := fun k ↦ by
      have hm_le : (m : ℝ) ≤ (φ (k + m) : ℝ) := by
        exact_mod_cast (Nat.le_add_left m k).trans (hφ.id_le (k + m))
      exact ((hu _).le.trans (min_le_right _ _)).trans (neg_le_neg hm_le)
    linarith [hlsc v w (-(m : ℝ)) hv_bdd hv_weak hv_le]
  refine ⟨hbdd, ?_⟩
  set c : ℝ := sInf (range J)
  have hne : (range J).Nonempty := ⟨J 0, 0, rfl⟩
  have hn_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hex_min : ∀ n : ℕ, ∃ u : X, J u < c + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right c (one_div_pos.mpr (hn_pos n)))
    exact ⟨u, hu⟩
  choose u hu using hex_min
  obtain ⟨R, _, hR⟩ := hsub_bdd (c + 1)
  have hu_le1 : ∀ n : ℕ, J (u n) ≤ c + 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hn_pos n).le
    linarith [hu n]
  have hu_cb : ∀ n : ℕ, toWeakSpace ℝ X (u n) ∈ toWeakSpace ℝ X '' closedBall (0 : X) R :=
    fun n ↦ mem_image_of_mem _ (hR (u n) (hu_le1 n))
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hw_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : X) R) hu_cb
  have hu₀_le : J u₀ ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let v : ℕ → X := fun k ↦ u (φ (k + N))
    have hv_bdd : IsBounded (range v) :=
      isBounded_closedBall.subset (by rintro _ ⟨k, rfl⟩; exact hR _ (hu_le1 _))
    have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X u₀)) :=
      hw_lim.comp (tendsto_add_atTop_nat N)
    have hv_le : ∀ k : ℕ, J (v k) ≤ c + ε := fun k ↦ by
      have hN_le : (N : ℝ) + 1 ≤ (φ (k + N) : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ ((Nat.le_add_left N k).trans (hφ.id_le (k + N)))
      have hdiv : 1 / ((φ (k + N) : ℝ) + 1) ≤ ε := by
        calc 1 / ((φ (k + N) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (hn_pos N) hN_le
          _ ≤ ε := by
              rw [div_le_iff₀ (hn_pos N)]
              have := (div_lt_iff₀ hε).mp hN
              linarith
      linarith [hu (φ (k + N))]
    exact hlsc v u₀ (c + ε) hv_bdd hv_weak hv_le
  exact ⟨u₀, fun x _ ↦ hu₀_le.trans (csInf_le hbdd ⟨x, rfl⟩)⟩

end DirectMethod

/-! ### Part 4: Convex Fréchet subgradients, Kadec--Klee, and $(S_+)$ norm convergence -/

section SubgradientAndUniformConvex

/-- Abstract Gâteaux-to-Fréchet criterion: if $D : X \to X^*$ is continuous on a real normed space
$X$ and every line segment $t \mapsto \Phi(u + t h)$ ($t \in [0, 1]$) has derivative
$D(u + t h)(h)$, then $\Phi$ has Fréchet derivative $D(u)$ at every $u \in X$. -/
theorem hasFDerivAt_of_line_deriv_of_continuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → ℝ} {D : X → StrongDual ℝ X} (hD : Continuous D)
    (hline : ∀ (u h : X), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (u + s • h)) (D (u + t • h) h) t)
    (u : X) : HasFDerivAt Φ (D u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hD.continuousAt ε hε
  filter_upwards [ball_mem_nhds (0 : X) hδ_pos] with h hh
  rw [mem_ball, dist_zero_right] at hh
  let G : ℝ → ℝ := fun t ↦ Φ (u + t • h) - t * D u h
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt G (D (u + t • h) h - D u h) (Icc 0 1) t := fun t ht ↦ by
    have hd1 := hline u h t ht
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * D u h) (D u h) t := by
      simpa using (hasDerivAt_id t).mul_const (D u h)
    exact (hd1.sub hd2).hasDerivWithinAt
  have hG_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖D (u + t • h) h - D u h‖ ≤ ε * ‖h‖ := fun t ht ↦ by
    have hdist : dist (u + t • h) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
    have hop : ‖D (u + t • h) - D u‖ ≤ ε := (dist_eq_norm (D (u + t • h)) (D u) ▸ hδ hdist).le
    calc ‖D (u + t • h) h - D u h‖
        = ‖(D (u + t • h) - D u) h‖ := by rw [sub_apply]
      _ ≤ ‖D (u + t • h) - D u‖ * ‖h‖ := (D (u + t • h) - D u).le_opNorm h
      _ ≤ ε * ‖h‖ := by gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG_deriv hG_bound
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hG_sub : G 1 - G 0 = Φ (u + h) - Φ u - D u h := by
    simp [G]; ring
  simpa [hG_sub] using hmvt

/-- First-order convex Fréchet subgradient inequality: if $\Phi : Y \to \mathbb{R}$ is convex on a
real normed space $Y$ and has Fréchet derivative $D$ at $x \in Y$, then
$D(y - x) \le \Phi(y) - \Phi(x)$ for every $y \in Y$. -/
theorem sub_ge_fderiv_of_convexOn
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : Y → ℝ} (hconv : ConvexOn ℝ univ Φ) {D : StrongDual ℝ Y} {x : Y}
    (hD : HasFDerivAt Φ D x) (y : Y) :
    D (y - x) ≤ Φ y - Φ x := by
  have hd_line : HasDerivAt (fun t : ℝ ↦ Φ (x + t • (y - x))) (D (y - x)) 0 := by
    have hd_in : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    exact hD.comp_hasDerivAt_of_eq (0 : ℝ) hd_in (by simp)
  let τ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hτ_pos : ∀ n : ℕ, 0 < τ n := fun n ↦
    one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hτ_le1 : ∀ n : ℕ, τ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hτ_nhds : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ (hτ_pos n).ne'⟩
  have hslope_lim : Tendsto (fun n ↦ (τ n)⁻¹ * (Φ (x + τ n • (y - x)) - Φ x))
      atTop (𝓝 (D (y - x))) := by
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd_line).comp hτ_nhds
    exact hsl.congr fun n ↦ by simp
  refine le_of_tendsto hslope_lim (Eventually.of_forall fun n ↦ ?_)
  have hcomb_eq : (1 - τ n) • x + τ n • y = x + τ n • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hconv_step : Φ (x + τ n • (y - x)) ≤ (1 - τ n) * Φ x + τ n * Φ y := by
    rw [← hcomb_eq]
    exact hconv.2 trivial trivial (sub_nonneg.mpr (hτ_le1 n)) (hτ_pos n).le (sub_add_cancel 1 _)
  have hdiff : Φ (x + τ n • (y - x)) - Φ x ≤ τ n * (Φ y - Φ x) := by linarith
  calc (τ n)⁻¹ * (Φ (x + τ n • (y - x)) - Φ x)
      ≤ (τ n)⁻¹ * (τ n * (Φ y - Φ x)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (hτ_pos n).le)
    _ = Φ y - Φ x := inv_mul_cancel_left₀ (hτ_pos n).ne' _

/-- Monotonicity of the Fréchet derivative of any convex functional $\Phi : Y \to \mathbb{R}$:
$0 \le (D_y - D_x)(y - x)$ whenever $\Phi$ has Fréchet derivatives $D_x$ at $x$ and $D_y$ at $y$. -/
theorem fderiv_sub_apply_self_nonneg_of_convexOn
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : Y → ℝ} (hconv : ConvexOn ℝ univ Φ) {Dx Dy : StrongDual ℝ Y} {x y : Y}
    (hDx : HasFDerivAt Φ Dx x) (hDy : HasFDerivAt Φ Dy y) :
    0 ≤ (Dy - Dx) (y - x) := by
  have h1 := sub_ge_fderiv_of_convexOn hconv hDx y
  have h2 := sub_ge_fderiv_of_convexOn hconv hDy x
  have hneg : Dy (x - y) = -Dy (y - x) := by rw [← map_neg, neg_sub]
  rw [sub_apply]
  linarith

/-- **Uniform-Convexity Midpoint Convergence Lemma**: in any uniformly convex real seminormed space
$Y$, if $\|y_n\| \to \|y_0\|$ and $\|y_n + y_0\| \to 2 \|y_0\|$, then $y_n \to y_0$ in norm. -/
theorem tendsto_of_tendsto_norm_of_tendsto_norm_add
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [UniformConvexSpace Y]
    {y : ℕ → Y} {y₀ : Y}
    (hnorm : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 ‖y₀‖))
    (hadd : Tendsto (fun n ↦ ‖y n + y₀‖) atTop (𝓝 (2 * ‖y₀‖))) :
    Tendsto y atTop (𝓝 y₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le (norm_nonneg y₀) with h0 | hy₀_pos
  · have hnorm0 : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by rwa [← h0] at hnorm
    filter_upwards [Metric.tendsto_nhds.mp hnorm0 ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
    exact (norm_sub_le (y n) y₀).trans_lt (by rw [← h0, add_zero]; exact hn)
  · obtain ⟨δ, hδ_pos, huc⟩ :=
      UniformConvexSpace.uniform_convex (E := Y) (div_pos (half_pos hε) hy₀_pos)
    let u : ℕ → Y := fun n ↦ ‖y n‖⁻¹ • y n
    let u₀ : Y := ‖y₀‖⁻¹ • y₀
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hy₀_pos.le), inv_mul_cancel₀ hy₀_pos.ne']
    have hy₀_smul : ‖y₀‖ • u₀ = y₀ := by
      dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hy₀_pos.ne', one_smul]
    have hev_pos : ∀ᶠ n in atTop, 0 < ‖y n‖ :=
      (tendsto_order.mp hnorm).1 (‖y₀‖ / 2) (half_lt_self hy₀_pos) |>.mono fun _ hn ↦
        (half_pos hy₀_pos).trans hn
    have hev_diff : ∀ᶠ n in atTop, |‖y n‖ - ‖y₀‖| < min (ε / 2) (δ * ‖y₀‖ / 2) :=
      Metric.tendsto_nhds.mp hnorm _ (lt_min (half_pos hε) (by positivity))
    have hev_sum : ∀ᶠ n in atTop, (2 - δ / 2) * ‖y₀‖ < ‖y n + y₀‖ :=
      (tendsto_order.mp hadd).1 ((2 - δ / 2) * ‖y₀‖) (by nlinarith)
    filter_upwards [hev_pos, hev_diff, hev_sum] with n hyn_pos hdiff hsum
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hun_norm : ‖u n‖ = 1 := by
      dsimp [u]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hyn_pos.le), inv_mul_cancel₀ hyn_pos.ne']
    have hyn_smul : ‖y n‖ • u n = y n := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hyn_pos.ne', one_smul]
    have hscale_sub : y n - ‖y₀‖ • u n = (‖y n‖ - ‖y₀‖) • u n := by
      rw [sub_smul, hyn_smul]
    have hscale_err : ‖y n - ‖y₀‖ • u n‖ = |‖y n‖ - ‖y₀‖| := by
      rw [hscale_sub, norm_smul, hun_norm, mul_one, Real.norm_eq_abs]
    have hsum_gt : 2 - δ < ‖u n + u₀‖ := by
      have hid : y n + y₀ = ‖y₀‖ • (u n + u₀) + (y n - ‖y₀‖ • u n) := by
        rw [smul_add, hy₀_smul]; abel
      have htri : ‖y n + y₀‖ ≤ ‖y₀‖ * ‖u n + u₀‖ + |‖y n‖ - ‖y₀‖| := by
        rw [hid]
        exact (norm_add_le _ _).trans_eq
          (by rw [norm_smul_of_nonneg hy₀_pos.le, hscale_err])
      have herr_δ : |‖y n‖ - ‖y₀‖| < δ * ‖y₀‖ / 2 := hdiff.trans_le (min_le_right _ _)
      have hmul : (2 - δ) * ‖y₀‖ < ‖y₀‖ * ‖u n + u₀‖ := by linarith
      exact lt_of_mul_lt_mul_left (by linarith) hy₀_pos.le
    have hu_close : ‖u n - u₀‖ < ε / 2 / ‖y₀‖ := by
      by_contra hge
      exact (huc hun_norm hu₀_norm (not_lt.mp hge)).not_gt hsum_gt
    have hscaled_close : ‖‖y₀‖ • u n - y₀‖ < ε / 2 := by
      have hid : ‖y₀‖ • u n - y₀ = ‖y₀‖ • (u n - u₀) := by
        rw [smul_sub, hy₀_smul]
      rw [hid, norm_smul_of_nonneg hy₀_pos.le]
      exact ((mul_lt_mul_of_pos_left hu_close hy₀_pos).trans_eq
        (mul_div_cancel₀ (ε / 2) hy₀_pos.ne'))
    have herr_ε : |‖y n‖ - ‖y₀‖| < ε / 2 := hdiff.trans_le (min_le_left _ _)
    calc ‖y n - y₀‖
        = ‖(y n - ‖y₀‖ • u n) + (‖y₀‖ • u n - y₀)‖ := by abel_nf
      _ ≤ ‖y n - ‖y₀‖ • u n‖ + ‖‖y₀‖ • u n - y₀‖ := norm_add_le _ _
      _ < ε := by rw [hscale_err]; linarith

/-- **Kadec--Klee Theorem**: in any uniformly convex real seminormed space $Y$, weak convergence
$y_n \rightharpoonup y_0$ combined with norm convergence $\|y_n\| \to \|y_0\|$ implies strong
convergence $y_n \to y_0$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [UniformConvexSpace Y]
    {y : ℕ → Y} {y₀ : Y}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)))
    (hnorm : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 ‖y₀‖)) :
    Tendsto y atTop (𝓝 y₀) := by
  refine tendsto_of_tendsto_norm_of_tendsto_norm_add hnorm (tendsto_order.mpr ⟨fun a ha ↦ ?_,
    fun b hb ↦ ?_⟩)
  · set ε : ℝ := (2 * ‖y₀‖ - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hw_mid : Tendsto (fun n ↦ toWeakSpace ℝ Y ((1 / 2 : ℝ) • (y n + y₀)))
        atTop (𝓝 (toWeakSpace ℝ Y y₀)) := by
      have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) • (toWeakSpace ℝ Y (y n) + toWeakSpace ℝ Y y₀))
          atTop (𝓝 ((1 / 2 : ℝ) • (toWeakSpace ℝ Y y₀ + toWeakSpace ℝ Y y₀))) :=
        (hw.add tendsto_const_nhds).const_smul (1 / 2 : ℝ)
      have hmid_eq : (1 / 2 : ℝ) • (toWeakSpace ℝ Y y₀ + toWeakSpace ℝ Y y₀) =
          toWeakSpace ℝ Y y₀ := by
        rw [← two_smul ℝ (toWeakSpace ℝ Y y₀), smul_smul]; norm_num
      rw [hmid_eq] at h1
      exact h1.congr fun n ↦ by simp [map_add, map_smul]
    filter_upwards [eventually_gt_sub_of_convex_continuous_tendsto_toWeakSpace
      convexOn_univ_norm continuous_norm hw_mid hε] with n hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hn
    dsimp [ε] at hn
    linarith
  · have hsum_lim : Tendsto (fun n ↦ ‖y n‖ + ‖y₀‖) atTop (𝓝 (2 * ‖y₀‖)) := by
      simpa [two_mul] using hnorm.add tendsto_const_nhds
    filter_upwards [(tendsto_order.mp hsum_lim).2 b hb] with n hn
    exact (norm_add_le (y n) y₀).trans_lt hn

/-- **$(S_+)$ Convergence for Smooth Norm-Power Functionals**: in any uniformly convex real normed
space $Y$, if $\Phi : Y \to \mathbb{R}$ satisfies $\Phi(y) = \frac{1}{r} \|y\|^r$ ($1 < r$) and has
Fréchet derivative $D(y)$ at every $y \in Y$, then any weakly convergent sequence
$y_n \rightharpoonup y_0$ with $\limsup_{n \to \infty} (D(y_n) - D(y_0))(y_n - y_0) \le 0$
converges strongly to $y_0$ in $Y$. -/
theorem tendsto_of_tendsto_toWeakSpace_of_fderiv_sub_nonpos
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [UniformConvexSpace Y]
    {Φ : Y → ℝ} {D : Y → StrongDual ℝ Y} {r : ℝ} (hr : 1 < r)
    (hΦ_eq : ∀ y, Φ y = (1 / r) * ‖y‖ ^ r)
    (hD : ∀ y, HasFDerivAt Φ (D y) y)
    {y : ℕ → Y} {y₀ : Y}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)))
    (hlimsup : ∀ ε > 0, ∀ᶠ n in atTop, (D (y n) - D y₀) (y n - y₀) < ε) :
    Tendsto y atTop (𝓝 y₀) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hΦ_fun : Φ = fun z : Y ↦ (1 / r) * ‖z‖ ^ r := funext hΦ_eq
  have hΦ_cont : Continuous Φ := by
    rw [hΦ_fun]
    exact continuous_const.mul (continuous_norm.rpow_const fun _ ↦ .inr hr0.le)
  have hΦ_conv : ConvexOn ℝ univ Φ := by
    have hsmul : Φ = fun z : Y ↦ (1 / r) • ‖z‖ ^ r := by ext z; simp [hΦ_eq z]
    rw [hsmul]
    have hmono : MonotoneOn (fun t : ℝ ↦ t ^ r) (Ici 0) :=
      fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hr0.le
    have hpow : ConvexOn ℝ univ (fun z : Y ↦ ‖z‖ ^ r) :=
      ⟨convex_univ, fun x _ z _ a b ha hb hab ↦
        (hmono (norm_nonneg _)
          (add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _)))
          (convexOn_univ_norm.2 trivial trivial ha hb hab)).trans
          ((convexOn_rpow hr.le).2 (norm_nonneg x) (norm_nonneg z) ha hb hab)⟩
    exact hpow.smul (by positivity)
  have hpair_zero : Tendsto (fun n ↦ (D (y n) - D y₀) (y n - y₀)) atTop (𝓝 0) :=
    tendsto_order.mpr
      ⟨fun a ha ↦ Eventually.of_forall fun n ↦
        ha.trans_le (fderiv_sub_apply_self_nonneg_of_convexOn hΦ_conv (hD y₀) (hD (y n))),
       fun b hb ↦ hlimsup b hb⟩
  have hDy₀_zero : Tendsto (fun n ↦ D y₀ (y n - y₀)) atTop (𝓝 0) := by
    have heval : Tendsto (fun n ↦ D y₀ (y n)) atTop (𝓝 (D y₀ y₀)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ Y).flip (D y₀)).tendsto _).comp hw
    simpa [map_sub, sub_self] using heval.sub_const (D y₀ y₀)
  have hDyn_zero : Tendsto (fun n ↦ D (y n) (y n - y₀)) atTop (𝓝 0) := by
    have hadd := hpair_zero.add hDy₀_zero
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by simp [sub_apply]
  have hΦ_lim : Tendsto (fun n ↦ Φ (y n)) atTop (𝓝 (Φ y₀)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_gt_sub_of_convex_continuous_tendsto_toWeakSpace hΦ_conv hΦ_cont hw
        (sub_pos.mpr ha)).mono fun _ hn ↦ by linarith
    · filter_upwards [(tendsto_order.mp hDyn_zero).2 (b - Φ y₀) (sub_pos.mpr hb)] with n hn
      have hsub := sub_ge_fderiv_of_convexOn hΦ_conv (hD (y n)) y₀
      have hneg : D (y n) (y₀ - y n) = -D (y n) (y n - y₀) := by rw [← map_neg, neg_sub]
      linarith
  have hrΦ_lim : Tendsto (fun n ↦ r * Φ (y n)) atTop (𝓝 (r * Φ y₀)) :=
    hΦ_lim.const_mul r
  have hnorm_lim : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 ‖y₀‖) := by
    have hpow := (Real.continuousAt_rpow_const (r * Φ y₀) (1 / r)
      (.inr (by positivity : (0 : ℝ) ≤ 1 / r))).tendsto.comp hrΦ_lim
    have hident : ∀ z : Y, (r * Φ z) ^ (1 / r) = ‖z‖ := fun z ↦ by
      rw [hΦ_eq z, ← mul_assoc, mul_one_div_cancel hr0.ne', one_mul,
        ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hr0.ne', Real.rpow_one]
    rw [hident y₀] at hpow
    exact hpow.congr fun n ↦ hident (y n)
  exact tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hw hnorm_lim

end SubgradientAndUniformConvex

/-! ### Part 5: Concrete direct-method realization on $\mathbb{R}$ -/

section RealQuadraticWitness

/-- Concrete coercive convex quadratic functional $J(x) = x^2 - 2 x$ on $\mathbb{R}$. -/
def modelQuadratic (x : ℝ) : ℝ := x ^ 2 - 2 * x

theorem modelQuadratic_def : modelQuadratic = fun x : ℝ ↦ x ^ 2 - 2 * x := by rfl

@[simp, grind =]
theorem modelQuadratic_apply (x : ℝ) : modelQuadratic x = x ^ 2 - 2 * x := by rfl

/-- Coercivity `Tendsto modelQuadratic (cobounded ℝ) atTop` of $J(x) = x^2 - 2 x$. -/
theorem tendsto_cobounded_modelQuadratic : Tendsto modelQuadratic (cobounded ℝ) atTop := by
  rw [tendsto_cobounded_atTop_iff]
  intro M
  refine ⟨max 3 (|M| + 3), fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx
  have hx3 : 3 ≤ |x| := (le_max_left _ _).trans hx
  have hxM : |M| + 3 ≤ |x| := (le_max_right _ _).trans hx
  have hM_le : M ≤ |M| := le_abs_self M
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hlin : -2 * |x| ≤ -2 * x := by nlinarith [abs_le.mp (le_rfl : |x| ≤ |x|), neg_abs_le x]
  rw [modelQuadratic_apply]
  nlinarith

/-- Convexity of $J(x) = x^2 - 2 x$ on $\mathbb{R}$. -/
theorem convexOn_modelQuadratic : ConvexOn ℝ univ modelQuadratic := by
  have heq : modelQuadratic = fun x : ℝ ↦ (x - 1) ^ 2 - 1 := by
    ext x; rw [modelQuadratic_apply]; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

/-- Non-degenerate direct-method witness: `modelQuadratic` satisfies all hypotheses of
`exists_isMinOn_univ_of_coercive_weakSeqLSC` on $\mathbb{R}$ and attains its unique global minimum
value $-1$ at $x = 1$. -/
theorem isMinOn_modelQuadratic_one :
    BddBelow (range modelQuadratic) ∧
      IsMinOn modelQuadratic univ 1 ∧
      modelQuadratic 1 = -1 ∧
      ∀ x : ℝ, modelQuadratic x = -1 ↔ x = 1 := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcont : Continuous modelQuadratic := by
    rw [modelQuadratic_def]; fun_prop
  obtain ⟨hbdd, _⟩ := exists_isMinOn_univ_of_coercive_weakSeqLSC hrefl
    tendsto_cobounded_modelQuadratic
    (fun u u₀ M _ hw hle ↦ le_of_convex_continuous_eventually_le convexOn_modelQuadratic hcont hw
      (Eventually.of_forall hle))
  refine ⟨hbdd, fun x _ ↦ ?_, by norm_num [modelQuadratic], fun x ↦ ?_⟩
  · change modelQuadratic 1 ≤ modelQuadratic x
    rw [modelQuadratic_apply, modelQuadratic_apply]
    nlinarith [sq_nonneg (x - 1)]
  · rw [modelQuadratic_apply]
    constructor
    · intro h
      have hsq : (x - 1) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; norm_num

end RealQuadraticWitness

end DoublePhase
