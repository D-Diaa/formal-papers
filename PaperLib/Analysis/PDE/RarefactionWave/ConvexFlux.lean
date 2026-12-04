module

public import PaperLib.Analysis.PDE.RarefactionWave.BurgersAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Centered and Smooth Rarefaction Waves for Strictly Convex Conservation Laws

This module develops the general strictly convex scalar conservation law theory
$\partial_t u + \partial_x(f(u)) = 0$ on top of the inviscid Burgers rarefaction infrastructure.
Given a $C^5$ convective flux $f$ with $f'' > 0$ on $[u_-, u_+]$, we construct the clamped inverse
characteristic speed $\Psi = (f'|_{[u_-, u_+]})^{-1}$ with explicit $C^4$ derivative formulas on
$(f'(u_-), f'(u_+))$, the Riemann step datum $u_0^{\mathrm{R}}$, the centered rarefaction wave
$u^r(x/t; u_-, u_+)$ and its piecewise first and second spatial derivatives, and the smooth
rarefaction approximation $U^r(t, x) = \Psi(w(t, x; f'(u_-), f'(u_+), \varepsilon, 1))$,
establishing $C^4$ space-time regularity, classical conservation-law PDE satisfaction, strict
monotonicity, far-field limits, exact $L^1$ integral of $\partial_x U^r$, uniqueness of $C^1$
classical solutions on $[0, T] \times \mathbb{R}$, and $L^2(\mathbb{R})$ membership of
$U^r(t, \cdot) - u_0^{\mathrm{R}}(\cdot)$.

## Main declarations

* `PaperLib.PDE.IsStrictlyConvexFlux`, `PaperLib.PDE.IsStrictlyConvexFluxOn`:
  global $C^2$ strict convexity and interval $C^5$ strict convexity predicates for scalar fluxes,
  with positive (`fun u ↦ u ^ 2 / 2`) and negative (`0`) witnesses.
* `PaperLib.PDE.convexFluxSpeedInv`:
  clamped inverse characteristic speed $\Psi = (f'|_{[u_-, u_+]})^{-1}$ with exact $C^4$ derivative
  formulas `convexFluxSpeedInvDeriv1`–`convexFluxSpeedInvDeriv4` on $(f'(u_-), f'(u_+))$.
* `PaperLib.PDE.riemannStep`:
  Riemann step initial datum $u_0^{\mathrm{R}}(x; u_-, u_+)$.
* `PaperLib.PDE.centeredConvexRarefaction`, `PaperLib.PDE.centeredConvexRarefactionDerivX`,
  `PaperLib.PDE.centeredConvexRarefactionDerivX2`:
  centered convex-flux rarefaction wave $u^r(x/t)$ and its piecewise first and second spatial
  derivatives, matching `deriv` and `iteratedDeriv 2` on all three open sectors.
* `PaperLib.PDE.smoothConvexInit`, `PaperLib.PDE.smoothConvexRarefaction`:
  smooth initial profile $U^r(0, x) = \Psi(w_0(x))$ and smooth rarefaction wave
  $U^r(t, x) = \Psi(w(t, x))$.
* `PaperLib.PDE.contDiff_smoothConvexRarefaction`,
  `PaperLib.PDE.contDiffOn_smoothConvexRarefaction_joint`,
  `PaperLib.PDE.smoothConvexRarefaction_pde`,
  `PaperLib.PDE.smoothConvexRarefaction_pde_Ici`,
  `PaperLib.PDE.smoothConvexRarefaction_unique_classical`,
  `PaperLib.PDE.memLp_two_smoothConvexRarefaction_sub_riemannStep`:
  $C^4$ space and space-time regularity, classical conservation law, strict bounds and
  monotonicity, far-field limits, uniqueness of $C^1$ classical solutions, and $L^2(\mathbb{R})$
  step difference for all $t \ge 0$.
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Strictly convex flux predicates and witnesses -/

/-- Global strict convexity predicate for a scalar convective flux $f : \mathbb{R} \to \mathbb{R}$:
$f \in C^2(\mathbb{R})$ and $f''(u) > 0$ for all $u \in \mathbb{R}$. -/
@[expose] def IsStrictlyConvexFlux (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ u : ℝ, 0 < iteratedDeriv 2 f u

/-- Interval strict convexity and $C^5$ regularity predicate for a scalar convective flux
$f : \mathbb{R} \to \mathbb{R}$ on $[u_-, u_+]$: $f \in C^5(\mathbb{R})$ and $f''(u) > 0$ for all
$u \in [u_-, u_+]$. -/
@[expose] def IsStrictlyConvexFluxOn (f : ℝ → ℝ) (uMinus uPlus : ℝ) : Prop :=
  ContDiff ℝ 5 f ∧ ∀ u ∈ Icc uMinus uPlus, 0 < iteratedDeriv 2 f u

lemma isStrictlyConvexFlux_def (f : ℝ → ℝ) :
    IsStrictlyConvexFlux f = (ContDiff ℝ 2 f ∧ ∀ u : ℝ, 0 < iteratedDeriv 2 f u) := rfl

lemma isStrictlyConvexFluxOn_def (f : ℝ → ℝ) (uMinus uPlus : ℝ) :
    IsStrictlyConvexFluxOn f uMinus uPlus =
      (ContDiff ℝ 5 f ∧ ∀ u ∈ Icc uMinus uPlus, 0 < iteratedDeriv 2 f u) := rfl

lemma isStrictlyConvexFlux_iff (f : ℝ → ℝ) :
    IsStrictlyConvexFlux f ↔ ContDiff ℝ 2 f ∧ ∀ u : ℝ, 0 < iteratedDeriv 2 f u := Iff.rfl

lemma isStrictlyConvexFluxOn_iff (f : ℝ → ℝ) (uMinus uPlus : ℝ) :
    IsStrictlyConvexFluxOn f uMinus uPlus ↔
      ContDiff ℝ 5 f ∧ ∀ u ∈ Icc uMinus uPlus, 0 < iteratedDeriv 2 f u := Iff.rfl

lemma IsStrictlyConvexFluxOn.contDiff {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) : ContDiff ℝ 5 f := hf.1

lemma IsStrictlyConvexFluxOn.contDiff_of_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) {n : ℕ} (hn : n ≤ 5) : ContDiff ℝ n f :=
  hf.1.of_le (by norm_cast)

lemma IsStrictlyConvexFluxOn.iteratedDeriv_two_pos {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) {u : ℝ} (hu : u ∈ Icc uMinus uPlus) :
    0 < iteratedDeriv 2 f u := hf.2 u hu

lemma IsStrictlyConvexFluxOn.mono {f : ℝ → ℝ} {uMinus uPlus vMinus vPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (h1 : uMinus ≤ vMinus) (h2 : vPlus ≤ uPlus) :
    IsStrictlyConvexFluxOn f vMinus vPlus :=
  ⟨hf.1, fun _ hu ↦ hf.2 _ (Icc_subset_Icc h1 h2 hu)⟩

lemma IsStrictlyConvexFlux.isStrictlyConvexFluxOn {f : ℝ → ℝ} (hf : IsStrictlyConvexFlux f)
    (hf5 : ContDiff ℝ 5 f) (uMinus uPlus : ℝ) : IsStrictlyConvexFluxOn f uMinus uPlus :=
  ⟨hf5, fun u _ ↦ hf.2 u⟩

private lemma deriv_sq_div_two (u : ℝ) : deriv (fun z : ℝ ↦ z ^ 2 / 2) u = u :=
  (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_sq_div_two (u : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ z ^ 2 / 2) u = 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z : ℝ ↦ z ^ 2 / 2) = id from funext deriv_sq_div_two, deriv_id]

/-- Positive witness: `u ↦ u ^ 2 / 2` satisfies `IsStrictlyConvexFlux`. -/
theorem isStrictlyConvexFlux_sq_div_two : IsStrictlyConvexFlux (fun u : ℝ ↦ u ^ 2 / 2) :=
  ⟨(contDiff_id.pow 2).div_const 2, fun u ↦ by rw [iteratedDeriv_two_sq_div_two]; exact zero_lt_one⟩

/-- Positive witness: `u ↦ u ^ 2 / 2` satisfies `IsStrictlyConvexFluxOn` on every interval. -/
theorem isStrictlyConvexFluxOn_sq_div_two (uMinus uPlus : ℝ) :
    IsStrictlyConvexFluxOn (fun u : ℝ ↦ u ^ 2 / 2) uMinus uPlus :=
  isStrictlyConvexFlux_sq_div_two.isStrictlyConvexFluxOn ((contDiff_id.pow 2).div_const 2) _ _

/-- Negative witness: the zero flux does not satisfy `IsStrictlyConvexFlux`. -/
theorem not_isStrictlyConvexFlux_zero : ¬ IsStrictlyConvexFlux 0 := fun h ↦ by
  have h0 : 0 < iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 := h.2 0; simp at h0

/-- Negative witness: for `uMinus ≤ uPlus`, the zero flux does not satisfy
`IsStrictlyConvexFluxOn`. -/
theorem not_isStrictlyConvexFluxOn_zero {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus) :
    ¬ IsStrictlyConvexFluxOn 0 uMinus uPlus := fun h ↦ by
  have h0 : 0 < iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) uMinus := h.2 uMinus (left_mem_Icc.mpr hu)
  simp at h0

/-! ### 2. Flux speed monotonicity, bounds, and $C^4$ inverse speed $\Psi$ -/

lemma IsStrictlyConvexFluxOn.hasDerivAt_iteratedDeriv {k : ℕ} {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hk : k ≤ 4) (u : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f u) u := by
  rw [iteratedDeriv_succ]
  exact ((hf.contDiff_of_le (by omega : k + 1 ≤ 5)).differentiable_iteratedDeriv k
    (by norm_cast; omega) u).hasDerivAt

lemma IsStrictlyConvexFluxOn.hasDerivAt_deriv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (u : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
  simpa only [iteratedDeriv_one] using hf.hasDerivAt_iteratedDeriv (by omega : 1 ≤ 4) u

/-- Under `IsStrictlyConvexFluxOn f uMinus uPlus`, `deriv f` is strictly increasing on
`[uMinus, uPlus]`. -/
theorem IsStrictlyConvexFluxOn.strictMonoOn_deriv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) : StrictMonoOn (deriv f) (Icc uMinus uPlus) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc uMinus uPlus)
    ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv (by norm_num)).continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hf.hasDerivAt_deriv u).deriv]
  exact hf.2 u ⟨hu.1.le, hu.2.le⟩

lemma IsStrictlyConvexFluxOn.deriv_lt_deriv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) :
    deriv f uMinus < deriv f uPlus :=
  hf.strictMonoOn_deriv (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu

lemma IsStrictlyConvexFluxOn.deriv_le_deriv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    deriv f uMinus ≤ deriv f uPlus :=
  hf.strictMonoOn_deriv.monotoneOn (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

lemma IsStrictlyConvexFluxOn.image_deriv_Icc {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    deriv f '' Icc uMinus uPlus = Icc (deriv f uMinus) (deriv f uPlus) :=
  ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv
    (by norm_num)).continuousOn.image_Icc_of_monotoneOn hu hf.strictMonoOn_deriv.monotoneOn

/-- Positive lower bound $\inf_{u \in [u_-, u_+]} f''(u)$ on a strictly convex flux interval. -/
theorem IsStrictlyConvexFluxOn.exists_pos_le_iteratedDeriv_two {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    ∃ c₀ > 0, ∀ u ∈ Icc uMinus uPlus, c₀ ≤ iteratedDeriv 2 f u := by
  have hcomp : IsCompact (iteratedDeriv 2 f '' Icc uMinus uPlus) :=
    isCompact_Icc.image (hf.1.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.sInf_mem ((nonempty_Icc.mpr hu).image _)
  exact ⟨sInf (iteratedDeriv 2 f '' Icc uMinus uPlus), hmin ▸ hf.2 u₀ hu₀,
    fun u hu' ↦ csInf_le hcomp.bddBelow ⟨u, hu', rfl⟩⟩

/-- Extension of strict convexity $f'' > 0$ to an open neighborhood `(uMinus - δ, uPlus + δ)` of
`[uMinus, uPlus]`. -/
theorem IsStrictlyConvexFluxOn.exists_nbhd_iteratedDeriv_two_pos {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    ∃ δ > 0, ∀ u ∈ Ioo (uMinus - δ) (uPlus + δ), 0 < iteratedDeriv 2 f u := by
  have hopen : IsOpen {u : ℝ | 0 < iteratedDeriv 2 f u} :=
    isOpen_lt continuous_const (hf.1.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hopen (fun u h ↦ hf.2 u h)
  refine ⟨δ, hδ, fun u hu' ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  rcases le_total u uMinus with h1 | h1
  · exact ⟨uMinus, left_mem_Icc.mpr hu,
      by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hu'.1]⟩
  · rcases le_total u uPlus with h2 | h2
    · exact ⟨u, ⟨h1, h2⟩, by simpa using hδ⟩
    · exact ⟨uPlus, right_mem_Icc.mpr hu,
        by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hu'.2]⟩

private lemma exists_abs_bound_on_Icc {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) : ∃ M > 0, ∀ u ∈ Icc a b, |φ u| ≤ M := by
  have hcomp : IsCompact ((fun u ↦ |φ u|) '' Icc a b) := isCompact_Icc.image_of_continuousOn hφ.abs
  let S := sSup ((fun u ↦ |φ u|) '' Icc a b)
  have hS : 0 ≤ S := (abs_nonneg _).trans
    (le_csSup hcomp.bddAbove ⟨a, left_mem_Icc.mpr hab, rfl⟩)
  exact ⟨S + 1, by linarith,
    fun u hu' ↦ (le_csSup hcomp.bddAbove ⟨u, hu', rfl⟩).trans (by linarith)⟩

/-- Uniform upper bound for $|f^{(k)}(u)|$ on `[uMinus, uPlus]` for `k ≤ 5`. -/
theorem IsStrictlyConvexFluxOn.exists_abs_iteratedDeriv_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {k : ℕ} (hk : k ≤ 5) :
    ∃ M > 0, ∀ u ∈ Icc uMinus uPlus, |iteratedDeriv k f u| ≤ M :=
  exists_abs_bound_on_Icc hu (hf.1.continuous_iteratedDeriv k (by norm_cast)).continuousOn

/-- Clamped inverse characteristic speed $\Psi = (f'|_{[u_-, u_+]})^{-1}$ on $\mathbb{R}$,
clamped to `uMinus` for `w ≤ f'(uMinus)` and to `uPlus` for `w ≥ f'(uPlus)`. -/
@[expose] noncomputable def convexFluxSpeedInv (f : ℝ → ℝ) (uMinus uPlus w : ℝ) : ℝ := by
  classical
  exact if w ≤ deriv f uMinus then uMinus
    else if deriv f uPlus ≤ w then uPlus
    else if h : ∃ u ∈ Icc uMinus uPlus, deriv f u = w then Classical.choose h
    else uMinus

lemma convexFluxSpeedInv_def (f : ℝ → ℝ) (uMinus uPlus w : ℝ) :
    convexFluxSpeedInv f uMinus uPlus w =
      have := Classical.dec
      if w ≤ deriv f uMinus then uMinus
      else if deriv f uPlus ≤ w then uPlus
      else if h : ∃ u ∈ Icc uMinus uPlus, deriv f u = w then Classical.choose h
      else uMinus := by
  classical rfl

@[simp] lemma convexFluxSpeedInv_self (f : ℝ → ℝ) (u w : ℝ) :
    convexFluxSpeedInv f u u w = u := by
  classical
  simp only [convexFluxSpeedInv]; split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exact le_antisymm (Classical.choose_spec h3).1.2 (Classical.choose_spec h3).1.1
  · rfl

lemma convexFluxSpeedInv_of_le (f : ℝ → ℝ) (uMinus uPlus : ℝ) {w : ℝ} (hw : w ≤ deriv f uMinus) :
    convexFluxSpeedInv f uMinus uPlus w = uMinus := by
  classical simp [convexFluxSpeedInv, hw]

@[simp] lemma convexFluxSpeedInv_deriv_left (f : ℝ → ℝ) (uMinus uPlus : ℝ) :
    convexFluxSpeedInv f uMinus uPlus (deriv f uMinus) = uMinus :=
  convexFluxSpeedInv_of_le f uMinus uPlus le_rfl

lemma convexFluxSpeedInv_of_ge {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : deriv f uPlus ≤ w) : convexFluxSpeedInv f uMinus uPlus w = uPlus := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact convexFluxSpeedInv_self f uMinus w
  · classical simp [convexFluxSpeedInv, not_le.mpr ((hf.deriv_lt_deriv hlt).trans_le hw), hw]

lemma convexFluxSpeedInv_deriv_right {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    convexFluxSpeedInv f uMinus uPlus (deriv f uPlus) = uPlus :=
  convexFluxSpeedInv_of_ge hf hu le_rfl

theorem convexFluxSpeedInv_mem_Icc (f : ℝ → ℝ) {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus) (w : ℝ) :
    convexFluxSpeedInv f uMinus uPlus w ∈ Icc uMinus uPlus := by
  classical
  simp only [convexFluxSpeedInv]; split_ifs with h1 h2 h3
  · exact left_mem_Icc.mpr hu
  · exact right_mem_Icc.mpr hu
  · exact (Classical.choose_spec h3).1
  · exact left_mem_Icc.mpr hu

/-- Right-inverse identity `f'(Ψ(w)) = w` for `w ∈ [f'(uMinus), f'(uPlus)]`. -/
theorem deriv_convexFluxSpeedInv_right_inv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Icc (deriv f uMinus) (deriv f uPlus)) :
    deriv f (convexFluxSpeedInv f uMinus uPlus w) = w := by
  classical
  simp only [convexFluxSpeedInv]; split_ifs with h1 h2 h3
  · exact le_antisymm hw.1 h1
  · exact le_antisymm h2 hw.2
  · exact (Classical.choose_spec h3).2
  · exfalso; exact h3 (by rw [← mem_image, hf.image_deriv_Icc hu]; exact hw)

/-- Left-inverse identity `Ψ(f'(u)) = u` for `u ∈ [uMinus, uPlus]`. -/
theorem convexFluxSpeedInv_deriv_left_inv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) {u : ℝ} (hu : u ∈ Icc uMinus uPlus) :
    convexFluxSpeedInv f uMinus uPlus (deriv f u) = u := by
  have hle : uMinus ≤ uPlus := hu.1.trans hu.2
  have hw : deriv f u ∈ Icc (deriv f uMinus) (deriv f uPlus) := by
    rw [← hf.image_deriv_Icc hle]; exact ⟨u, hu, rfl⟩
  exact hf.strictMonoOn_deriv.injOn (convexFluxSpeedInv_mem_Icc f hle _) hu
    (deriv_convexFluxSpeedInv_right_inv hf hle hw)

/-- Strict interior mapping: `Ψ(w) ∈ (uMinus, uPlus)` for `w ∈ (f'(uMinus), f'(uPlus))`. -/
theorem convexFluxSpeedInv_mem_Ioo {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    convexFluxSpeedInv f uMinus uPlus w ∈ Ioo uMinus uPlus := by
  have hmem := convexFluxSpeedInv_mem_Icc f hu w
  have heq := deriv_convexFluxSpeedInv_right_inv hf hu ⟨hw.1.le, hw.2.le⟩
  exact ⟨lt_of_le_of_ne hmem.1 fun h ↦ hw.1.ne (h ▸ heq),
    lt_of_le_of_ne hmem.2 fun h ↦ hw.2.ne' (h ▸ heq)⟩

/-- Global Lipschitz bound `|Ψ(w₁) - Ψ(w₂)| ≤ c₀⁻¹ * |w₁ - w₂|` whenever `0 < c₀ ≤ f''` on
`[uMinus, uPlus]`. -/
theorem abs_convexFluxSpeedInv_sub_le {f : ℝ → ℝ} {uMinus uPlus c₀ : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (hc₀ : 0 < c₀)
    (hlow : ∀ u ∈ Icc uMinus uPlus, c₀ ≤ iteratedDeriv 2 f u) (w₁ w₂ : ℝ) :
    |convexFluxSpeedInv f uMinus uPlus w₁ - convexFluxSpeedInv f uMinus uPlus w₂| ≤
      c₀⁻¹ * |w₁ - w₂| := by
  have hclamp : ∀ w : ℝ, deriv f (convexFluxSpeedInv f uMinus uPlus w) =
      max (deriv f uMinus) (min (deriv f uPlus) w) := fun w ↦ by
    have hle := hf.deriv_le_deriv hu
    rcases le_total w (deriv f uMinus) with h1 | h1
    · rw [convexFluxSpeedInv_of_le f uMinus uPlus h1, min_eq_right (h1.trans hle), max_eq_left h1]
    · rcases le_total (deriv f uPlus) w with h2 | h2
      · rw [convexFluxSpeedInv_of_ge hf hu h2, min_eq_left h2, max_eq_right hle]
      · rw [deriv_convexFluxSpeedInv_right_inv hf hu ⟨h1, h2⟩, min_eq_right h2, max_eq_right h1]
  have hmono : ∀ a b : ℝ, a ∈ Icc uMinus uPlus → b ∈ Icc uMinus uPlus → a ≤ b →
      c₀ * (b - a) ≤ deriv f b - deriv f a := fun a b ha hb hab ↦ by
    let g := fun u : ℝ ↦ deriv f u - c₀ * u
    have hg : MonotoneOn g (Icc uMinus uPlus) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc uMinus uPlus)
        (((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv (by norm_num)).sub
          (continuous_const.mul continuous_id)).continuousOn
        (fun u _ ↦ (((hf.hasDerivAt_deriv u).sub
          ((hasDerivAt_id u).const_mul c₀)).differentiableAt).differentiableWithinAt)
        fun u hu' ↦ ?_
      rw [interior_Icc] at hu'
      have hg' : HasDerivAt g (iteratedDeriv 2 f u - c₀) u :=
        ((hf.hasDerivAt_deriv u).sub ((hasDerivAt_id u).const_mul c₀)).congr_deriv (by ring)
      rw [hg'.deriv]; linarith [hlow u ⟨hu'.1.le, hu'.2.le⟩]
    have h := hg ha hb hab; dsimp [g] at h; linarith
  have hlip : c₀ * |convexFluxSpeedInv f uMinus uPlus w₁ - convexFluxSpeedInv f uMinus uPlus w₂| ≤
      |deriv f (convexFluxSpeedInv f uMinus uPlus w₁) -
        deriv f (convexFluxSpeedInv f uMinus uPlus w₂)| := by
    set u₁ := convexFluxSpeedInv f uMinus uPlus w₁; set u₂ := convexFluxSpeedInv f uMinus uPlus w₂
    have hu₁ := convexFluxSpeedInv_mem_Icc f hu w₁; have hu₂ := convexFluxSpeedInv_mem_Icc f hu w₂
    rcases le_total u₁ u₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr (hf.strictMonoOn_deriv.monotoneOn hu₁ hu₂ hle))]
      linarith [hmono u₁ u₂ hu₁ hu₂ hle]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr (hf.strictMonoOn_deriv.monotoneOn hu₂ hu₁ hle))]
      exact hmono u₂ u₁ hu₂ hu₁ hle
  have hclamp_lip : |max (deriv f uMinus) (min (deriv f uPlus) w₁) -
      max (deriv f uMinus) (min (deriv f uPlus) w₂)| ≤ |w₁ - w₂| := by
    have h1 := abs_max_sub_max_le_max (deriv f uMinus) (min (deriv f uPlus) w₁)
      (deriv f uMinus) (min (deriv f uPlus) w₂)
    have h2 := abs_min_sub_min_le_max (deriv f uPlus) w₁ (deriv f uPlus) w₂
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (deriv f uPlus) w₁ -
      min (deriv f uPlus) w₂))] at h1
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (w₁ - w₂))] at h2
    exact h1.trans h2
  rw [hclamp w₁, hclamp w₂] at hlip
  have hle := hlip.trans hclamp_lip
  rwa [← le_div_iff₀' hc₀, div_eq_inv_mul] at hle

/-- Global continuity of `convexFluxSpeedInv f uMinus uPlus` on `ℝ`. -/
theorem continuous_convexFluxSpeedInv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    Continuous (convexFluxSpeedInv f uMinus uPlus) := by
  obtain ⟨c₀, hc₀, hlow⟩ := hf.exists_pos_le_iteratedDeriv_two hu
  let K : NNReal := ⟨c₀⁻¹, inv_nonneg.mpr hc₀.le⟩
  exact (LipschitzWith.of_dist_le_mul (K := K) fun w₁ w₂ ↦ by
    change |convexFluxSpeedInv f uMinus uPlus w₁ - convexFluxSpeedInv f uMinus uPlus w₂| ≤
      c₀⁻¹ * |w₁ - w₂|
    exact abs_convexFluxSpeedInv_sub_le hf hu hc₀ hlow w₁ w₂).continuous

/-- Explicit continuous formula for $\Psi'(w) = 1 / f''(\Psi(w))$. -/
@[expose] noncomputable def convexFluxSpeedInvDeriv1 (f : ℝ → ℝ) (uMinus uPlus w : ℝ) : ℝ :=
  (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w))⁻¹

/-- Explicit continuous formula for $\Psi''(w) = -f^{(3)}(\Psi(w)) / (f''(\Psi(w)))^3$. -/
@[expose] noncomputable def convexFluxSpeedInvDeriv2 (f : ℝ → ℝ) (uMinus uPlus w : ℝ) : ℝ :=
  -iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w) /
    (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 3

/-- Explicit continuous formula for $\Psi^{(3)}(w)$. -/
@[expose] noncomputable def convexFluxSpeedInvDeriv3 (f : ℝ → ℝ) (uMinus uPlus w : ℝ) : ℝ :=
  (3 * (iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 2 -
      iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w) *
        iteratedDeriv 4 f (convexFluxSpeedInv f uMinus uPlus w)) /
    (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 5

/-- Explicit continuous formula for $\Psi^{(4)}(w)$. -/
@[expose] noncomputable def convexFluxSpeedInvDeriv4 (f : ℝ → ℝ) (uMinus uPlus w : ℝ) : ℝ :=
  (10 * iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w) *
        iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w) *
        iteratedDeriv 4 f (convexFluxSpeedInv f uMinus uPlus w) -
      (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 2 *
        iteratedDeriv 5 f (convexFluxSpeedInv f uMinus uPlus w) -
      15 * (iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 3) /
    (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 7

lemma convexFluxSpeedInvDeriv1_def (f : ℝ → ℝ) (uMinus uPlus w : ℝ) :
    convexFluxSpeedInvDeriv1 f uMinus uPlus w =
      (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w))⁻¹ := rfl

lemma convexFluxSpeedInvDeriv2_def (f : ℝ → ℝ) (uMinus uPlus w : ℝ) :
    convexFluxSpeedInvDeriv2 f uMinus uPlus w =
      -iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w) /
        (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 3 := rfl

lemma convexFluxSpeedInvDeriv3_def (f : ℝ → ℝ) (uMinus uPlus w : ℝ) :
    convexFluxSpeedInvDeriv3 f uMinus uPlus w =
      (3 * (iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 2 -
          iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w) *
            iteratedDeriv 4 f (convexFluxSpeedInv f uMinus uPlus w)) /
        (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 5 := rfl

lemma convexFluxSpeedInvDeriv4_def (f : ℝ → ℝ) (uMinus uPlus w : ℝ) :
    convexFluxSpeedInvDeriv4 f uMinus uPlus w =
      (10 * iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w) *
            iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w) *
            iteratedDeriv 4 f (convexFluxSpeedInv f uMinus uPlus w) -
          (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 2 *
            iteratedDeriv 5 f (convexFluxSpeedInv f uMinus uPlus w) -
          15 * (iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 3) /
        (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w)) ^ 7 := rfl

lemma convexFluxSpeedInvDeriv1_pos {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (w : ℝ) :
    0 < convexFluxSpeedInvDeriv1 f uMinus uPlus w :=
  inv_pos.mpr (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w))

/-- Global continuity of `convexFluxSpeedInvDeriv1`–`convexFluxSpeedInvDeriv4` on `ℝ`. -/
theorem continuous_convexFluxSpeedInvDeriv1 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    Continuous (convexFluxSpeedInvDeriv1 f uMinus uPlus) :=
  ((hf.1.continuous_iteratedDeriv 2 (by norm_num)).comp
    (continuous_convexFluxSpeedInv hf hu)).inv₀ fun w ↦
      (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'

theorem continuous_convexFluxSpeedInvDeriv2 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    Continuous (convexFluxSpeedInvDeriv2 f uMinus uPlus) :=
  (((hf.1.continuous_iteratedDeriv 3 (by norm_num)).comp
    (continuous_convexFluxSpeedInv hf hu)).neg).div
    (((hf.1.continuous_iteratedDeriv 2 (by norm_num)).comp
      (continuous_convexFluxSpeedInv hf hu)).pow 3)
    fun w ↦ pow_ne_zero 3 (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'

theorem continuous_convexFluxSpeedInvDeriv3 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    Continuous (convexFluxSpeedInvDeriv3 f uMinus uPlus) := by
  have hc := fun k (hk : k ≤ 5) ↦
    (hf.1.continuous_iteratedDeriv k (by norm_cast)).comp (continuous_convexFluxSpeedInv hf hu)
  exact ((continuous_const.mul ((hc 3 (by omega)).pow 2)).sub
    ((hc 2 (by omega)).mul (hc 4 (by omega)))).div ((hc 2 (by omega)).pow 5)
    fun w ↦ pow_ne_zero 5 (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'

theorem continuous_convexFluxSpeedInvDeriv4 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    Continuous (convexFluxSpeedInvDeriv4 f uMinus uPlus) := by
  have hc := fun k (hk : k ≤ 5) ↦
    (hf.1.continuous_iteratedDeriv k (by norm_cast)).comp (continuous_convexFluxSpeedInv hf hu)
  have h1 : Continuous (fun w ↦ 10 * iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus w) *
      iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus w) *
      iteratedDeriv 4 f (convexFluxSpeedInv f uMinus uPlus w)) :=
    ((continuous_const.mul (hc 2 (by omega))).mul (hc 3 (by omega))).mul (hc 4 (by omega))
  exact ((h1.sub (((hc 2 (by omega)).pow 2).mul (hc 5 (by omega)))).sub
    (continuous_const.mul ((hc 3 (by omega)).pow 3))).div ((hc 2 (by omega)).pow 7)
    fun w ↦ pow_ne_zero 7 (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'

/-- First derivative of `convexFluxSpeedInv` on `(f'(uMinus), f'(uPlus))`. -/
theorem hasDerivAt_convexFluxSpeedInv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    HasDerivAt (convexFluxSpeedInv f uMinus uPlus)
      (convexFluxSpeedInvDeriv1 f uMinus uPlus w) w := by
  refine HasDerivAt.of_local_left_inverse (continuous_convexFluxSpeedInv hf hu).continuousAt
    (hf.hasDerivAt_deriv _) (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne' ?_
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
  exact deriv_convexFluxSpeedInv_right_inv hf hu ⟨hy.1.le, hy.2.le⟩

private lemma hasDerivAt_iteratedDeriv_comp_inv {k : ℕ} {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (hk : k ≤ 4) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    HasDerivAt (fun z ↦ iteratedDeriv k f (convexFluxSpeedInv f uMinus uPlus z))
      (iteratedDeriv (k + 1) f (convexFluxSpeedInv f uMinus uPlus w) *
        convexFluxSpeedInvDeriv1 f uMinus uPlus w) w :=
  (hf.hasDerivAt_iteratedDeriv hk _).comp w (hasDerivAt_convexFluxSpeedInv hf hu hw)

/-- Exact derivatives of `convexFluxSpeedInvDeriv1`–`convexFluxSpeedInvDeriv3` on
`(f'(uMinus), f'(uPlus))`. -/
theorem hasDerivAt_convexFluxSpeedInvDeriv1 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    HasDerivAt (convexFluxSpeedInvDeriv1 f uMinus uPlus)
      (convexFluxSpeedInvDeriv2 f uMinus uPlus w) w := by
  have h2 := hasDerivAt_iteratedDeriv_comp_inv (k := 2) hf hu (by omega) hw
  have hne := (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'
  refine (h2.inv hne).congr_deriv ?_
  rw [convexFluxSpeedInvDeriv1_def, convexFluxSpeedInvDeriv2_def]; field_simp [hne]

theorem hasDerivAt_convexFluxSpeedInvDeriv2 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    HasDerivAt (convexFluxSpeedInvDeriv2 f uMinus uPlus)
      (convexFluxSpeedInvDeriv3 f uMinus uPlus w) w := by
  have h2 := hasDerivAt_iteratedDeriv_comp_inv (k := 2) hf hu (by omega) hw
  have h3 := hasDerivAt_iteratedDeriv_comp_inv (k := 3) hf hu (by omega) hw
  have hne := (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'
  refine (h3.neg.div (h2.pow 3) (pow_ne_zero 3 hne)).congr_deriv ?_
  rw [convexFluxSpeedInvDeriv1_def, convexFluxSpeedInvDeriv3_def]
  simp only [Pi.pow_apply, Pi.neg_apply]; field_simp [hne]; ring

theorem hasDerivAt_convexFluxSpeedInvDeriv3 {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) {w : ℝ}
    (hw : w ∈ Ioo (deriv f uMinus) (deriv f uPlus)) :
    HasDerivAt (convexFluxSpeedInvDeriv3 f uMinus uPlus)
      (convexFluxSpeedInvDeriv4 f uMinus uPlus w) w := by
  have h2 := hasDerivAt_iteratedDeriv_comp_inv (k := 2) hf hu (by omega) hw
  have h3 := hasDerivAt_iteratedDeriv_comp_inv (k := 3) hf hu (by omega) hw
  have h4 := hasDerivAt_iteratedDeriv_comp_inv (k := 4) hf hu (by omega) hw
  have hne := (hf.2 _ (convexFluxSpeedInv_mem_Icc f hu w)).ne'
  refine ((((h3.pow 2).const_mul 3).sub (h2.mul h4)).div (h2.pow 5)
    (pow_ne_zero 5 hne)).congr_deriv ?_
  rw [convexFluxSpeedInvDeriv1_def, convexFluxSpeedInvDeriv4_def]
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [hne]; ring

/-- $C^4$ regularity of `convexFluxSpeedInv` on `(f'(uMinus), f'(uPlus))`. -/
theorem contDiffOn_four_convexFluxSpeedInv {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    ContDiffOn ℝ 4 (convexFluxSpeedInv f uMinus uPlus) (Ioo (deriv f uMinus) (deriv f uPlus)) := by
  let s := Ioo (deriv f uMinus) (deriv f uPlus)
  have hstep : ∀ {n : ℕ} {g g' : ℝ → ℝ},
      (∀ w ∈ s, HasDerivAt g (g' w) w) → ContDiffOn ℝ n g' s →
      ContDiffOn ℝ (n + 1 : ℕ) g s := fun {n g g'} hd hc ↦ by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt, by simp,
      hc.congr fun w hw ↦ (hd w hw).deriv⟩
  have hc0 : ContDiffOn ℝ (0 : ℕ) (convexFluxSpeedInvDeriv4 f uMinus uPlus) s :=
    contDiffOn_zero.mpr (continuous_convexFluxSpeedInvDeriv4 hf hu).continuousOn
  have hc1 := hstep (fun _ hw ↦ hasDerivAt_convexFluxSpeedInvDeriv3 hf hu hw) hc0
  have hc2 := hstep (fun _ hw ↦ hasDerivAt_convexFluxSpeedInvDeriv2 hf hu hw) hc1
  have hc3 := hstep (fun _ hw ↦ hasDerivAt_convexFluxSpeedInvDeriv1 hf hu hw) hc2
  simpa using hstep (fun _ hw ↦ hasDerivAt_convexFluxSpeedInv hf hu hw) hc3

/-- Uniform bounds on `convexFluxSpeedInvDeriv1`–`convexFluxSpeedInvDeriv4` over all `w ∈ ℝ`. -/
theorem exists_abs_convexFluxSpeedInvDeriv_le {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) :
    ∃ M > 0, ∀ w : ℝ,
      |convexFluxSpeedInvDeriv1 f uMinus uPlus w| ≤ M ∧
      |convexFluxSpeedInvDeriv2 f uMinus uPlus w| ≤ M ∧
      |convexFluxSpeedInvDeriv3 f uMinus uPlus w| ≤ M ∧
      |convexFluxSpeedInvDeriv4 f uMinus uPlus w| ≤ M := by
  have hle := hf.deriv_le_deriv hu
  have hclamp : ∀ w : ℝ, convexFluxSpeedInv f uMinus uPlus w =
      convexFluxSpeedInv f uMinus uPlus (max (deriv f uMinus) (min (deriv f uPlus) w)) := fun w ↦ by
    rcases le_total w (deriv f uMinus) with h1 | h1
    · rw [convexFluxSpeedInv_of_le f uMinus uPlus h1, min_eq_right (h1.trans hle), max_eq_left h1,
        convexFluxSpeedInv_deriv_left]
    · rcases le_total (deriv f uPlus) w with h2 | h2
      · rw [convexFluxSpeedInv_of_ge hf hu h2, min_eq_left h2, max_eq_right hle,
          convexFluxSpeedInv_deriv_right hf hu]
      · rw [min_eq_right h2, max_eq_right h1]
  have hmem : ∀ w : ℝ, max (deriv f uMinus) (min (deriv f uPlus) w) ∈
      Icc (deriv f uMinus) (deriv f uPlus) := fun w ↦
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  obtain ⟨M1, hM1, h1⟩ := exists_abs_bound_on_Icc hle
    (continuous_convexFluxSpeedInvDeriv1 hf hu).continuousOn
  obtain ⟨M2, hM2, h2⟩ := exists_abs_bound_on_Icc hle
    (continuous_convexFluxSpeedInvDeriv2 hf hu).continuousOn
  obtain ⟨M3, hM3, h3⟩ := exists_abs_bound_on_Icc hle
    (continuous_convexFluxSpeedInvDeriv3 hf hu).continuousOn
  obtain ⟨M4, hM4, h4⟩ := exists_abs_bound_on_Icc hle
    (continuous_convexFluxSpeedInvDeriv4 hf hu).continuousOn
  refine ⟨max (max M1 M2) (max M3 M4),
    lt_of_lt_of_le hM1 ((le_max_left _ _).trans (le_max_left _ _)), fun w ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [convexFluxSpeedInvDeriv1_def, hclamp w] using
      (h1 _ (hmem w)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · simpa only [convexFluxSpeedInvDeriv2_def, hclamp w] using
      (h2 _ (hmem w)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · simpa only [convexFluxSpeedInvDeriv3_def, hclamp w] using
      (h3 _ (hmem w)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · simpa only [convexFluxSpeedInvDeriv4_def, hclamp w] using
      (h4 _ (hmem w)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### 3. Riemann step datum and centered convex-flux rarefaction wave -/

/-- Riemann step initial datum $u_0^{\mathrm{R}}(x; u_-, u_+)$ taking `uMinus` for `x < 0`,
`(uMinus + uPlus) / 2` at `x = 0`, and `uPlus` for `x > 0`. -/
@[expose] noncomputable def riemannStep (uMinus uPlus x : ℝ) : ℝ :=
  if x < 0 then uMinus else if x = 0 then (uMinus + uPlus) / 2 else uPlus

lemma riemannStep_def (uMinus uPlus x : ℝ) :
    riemannStep uMinus uPlus x =
      if x < 0 then uMinus else if x = 0 then (uMinus + uPlus) / 2 else uPlus := rfl

@[simp] lemma riemannStep_of_neg {uMinus uPlus x : ℝ} (hx : x < 0) :
    riemannStep uMinus uPlus x = uMinus := by simp [riemannStep_def, hx]

@[simp] lemma riemannStep_zero (uMinus uPlus : ℝ) :
    riemannStep uMinus uPlus 0 = (uMinus + uPlus) / 2 := by simp [riemannStep_def]

@[simp] lemma riemannStep_of_pos {uMinus uPlus x : ℝ} (hx : 0 < x) :
    riemannStep uMinus uPlus x = uPlus := by simp [riemannStep_def, not_lt.mpr hx.le, hx.ne']

@[simp] lemma riemannStep_self (u x : ℝ) : riemannStep u u x = u := by
  rw [riemannStep_def]; split_ifs <;> ring

/-- Centered rarefaction wave $u^r(x/t; u_-, u_+) = \Psi(w^r(t, x; f'(u_-), f'(u_+)))$. -/
@[expose] noncomputable def centeredConvexRarefaction (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) : ℝ :=
  convexFluxSpeedInv f uMinus uPlus
    (centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x)

/-- Piecewise first spatial derivative of `centeredConvexRarefaction`:
`1 / (t * f''(Ψ(x / t)))` on `f'(uMinus) * t < x < f'(uPlus) * t`, and `0` outside. -/
@[expose] noncomputable def centeredConvexRarefactionDerivX (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    ℝ :=
  if deriv f uMinus * t < x ∧ x < deriv f uPlus * t then
    1 / (t * iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus (x / t)))
  else 0

/-- Piecewise second spatial derivative of `centeredConvexRarefaction`:
`-f'''(Ψ(x / t)) / (t^2 * (f''(Ψ(x / t)))^3)` on `f'(uMinus) * t < x < f'(uPlus) * t`, and `0`
outside. -/
@[expose] noncomputable def centeredConvexRarefactionDerivX2 (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    ℝ :=
  if deriv f uMinus * t < x ∧ x < deriv f uPlus * t then
    -iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus (x / t)) /
      (t ^ 2 * (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus (x / t))) ^ 3)
  else 0

lemma centeredConvexRarefaction_def (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    centeredConvexRarefaction f uMinus uPlus t x =
      convexFluxSpeedInv f uMinus uPlus
        (centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x) := rfl

lemma centeredConvexRarefactionDerivX_def (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    centeredConvexRarefactionDerivX f uMinus uPlus t x =
      if deriv f uMinus * t < x ∧ x < deriv f uPlus * t then
        1 / (t * iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus (x / t)))
      else 0 := rfl

lemma centeredConvexRarefactionDerivX2_def (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    centeredConvexRarefactionDerivX2 f uMinus uPlus t x =
      if deriv f uMinus * t < x ∧ x < deriv f uPlus * t then
        -iteratedDeriv 3 f (convexFluxSpeedInv f uMinus uPlus (x / t)) /
          (t ^ 2 * (iteratedDeriv 2 f (convexFluxSpeedInv f uMinus uPlus (x / t))) ^ 3)
      else 0 := rfl

@[simp] lemma centeredConvexRarefaction_of_le (f : ℝ → ℝ) {uMinus uPlus t x : ℝ}
    (hx : x ≤ deriv f uMinus * t) : centeredConvexRarefaction f uMinus uPlus t x = uMinus := by
  rw [centeredConvexRarefaction_def, centeredBurgersRarefaction_of_le hx,
    convexFluxSpeedInv_deriv_left]

lemma centeredConvexRarefaction_of_mem (f : ℝ → ℝ) {uMinus uPlus t x : ℝ}
    (h1 : deriv f uMinus * t < x) (h2 : x ≤ deriv f uPlus * t) :
    centeredConvexRarefaction f uMinus uPlus t x = convexFluxSpeedInv f uMinus uPlus (x / t) := by
  rw [centeredConvexRarefaction_def, centeredBurgersRarefaction_of_mem h1 h2]

lemma centeredConvexRarefaction_of_ge {f : ℝ → ℝ} {uMinus uPlus t x : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (ht : 0 ≤ t)
    (hx : deriv f uPlus * t < x) : centeredConvexRarefaction f uMinus uPlus t x = uPlus := by
  rw [centeredConvexRarefaction_def, centeredBurgersRarefaction_of_ge (hf.deriv_le_deriv hu) ht hx,
    convexFluxSpeedInv_deriv_right hf hu]

/-- Factorization `∂_x u^r = Ψ'(w^r) * ∂_x w^r` holding everywhere on `ℝ`. -/
theorem centeredConvexRarefactionDerivX_eq_mul (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    centeredConvexRarefactionDerivX f uMinus uPlus t x =
      convexFluxSpeedInvDeriv1 f uMinus uPlus
        (centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x) *
        centeredBurgersRarefactionDerivX (deriv f uMinus) (deriv f uPlus) t x := by
  rw [centeredConvexRarefactionDerivX_def, centeredBurgersRarefactionDerivX_def,
    convexFluxSpeedInvDeriv1_def]
  split_ifs with h
  · rw [centeredBurgersRarefaction_of_mem h.1 h.2.le]; ring
  · ring

/-- Factorization `∂_x^2 u^r = Ψ''(w^r) * (∂_x w^r)^2` holding everywhere on `ℝ`. -/
theorem centeredConvexRarefactionDerivX2_eq_mul (f : ℝ → ℝ) (uMinus uPlus t x : ℝ) :
    centeredConvexRarefactionDerivX2 f uMinus uPlus t x =
      convexFluxSpeedInvDeriv2 f uMinus uPlus
        (centeredBurgersRarefaction (deriv f uMinus) (deriv f uPlus) t x) *
        (centeredBurgersRarefactionDerivX (deriv f uMinus) (deriv f uPlus) t x) ^ 2 := by
  rw [centeredConvexRarefactionDerivX2_def, centeredBurgersRarefactionDerivX_def,
    convexFluxSpeedInvDeriv2_def]
  split_ifs with h
  · rw [centeredBurgersRarefaction_of_mem h.1 h.2.le]; ring
  · ring

/-- On the left sector `x < f'(uMinus) * t`, `deriv` and `iteratedDeriv 2` of
`centeredConvexRarefaction` equal `centeredConvexRarefactionDerivX` and
`centeredConvexRarefactionDerivX2` (both `0`). -/
theorem deriv_centeredConvexRarefaction_of_lt_left (f : ℝ → ℝ) {uMinus uPlus t x : ℝ}
    (hx : x < deriv f uMinus * t) :
    deriv (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX f uMinus uPlus t x := by
  rw [centeredConvexRarefactionDerivX_eq_mul, centeredBurgersRarefactionDerivX_of_le hx.le,
    mul_zero]
  have hev : centeredConvexRarefaction f uMinus uPlus t =ᶠ[𝓝 x] fun _ ↦ uMinus :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun _ hy ↦ centeredConvexRarefaction_of_le f hy.le
  rw [hev.deriv_eq, deriv_const]

theorem iteratedDeriv_two_centeredConvexRarefaction_of_lt_left (f : ℝ → ℝ) {uMinus uPlus t x : ℝ}
    (hx : x < deriv f uMinus * t) :
    iteratedDeriv 2 (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX2 f uMinus uPlus t x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, centeredConvexRarefactionDerivX2_eq_mul,
    centeredBurgersRarefactionDerivX_of_le hx.le, zero_pow two_ne_zero, mul_zero]
  have hev : deriv (centeredConvexRarefaction f uMinus uPlus t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
      rw [deriv_centeredConvexRarefaction_of_lt_left f hy, centeredConvexRarefactionDerivX_eq_mul,
        centeredBurgersRarefactionDerivX_of_le hy.le, mul_zero]
  rw [hev.deriv_eq, deriv_const]

/-- On the open rarefaction fan `f'(uMinus) * t < x < f'(uPlus) * t`, `deriv` and `iteratedDeriv 2`
of `centeredConvexRarefaction` match `centeredConvexRarefactionDerivX` and
`centeredConvexRarefactionDerivX2`. -/
theorem deriv_centeredConvexRarefaction_of_mem_Ioo {f : ℝ → ℝ} {uMinus uPlus t x : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (ht : 0 < t)
    (h1 : deriv f uMinus * t < x) (h2 : x < deriv f uPlus * t) :
    deriv (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX f uMinus uPlus t x := by
  have hw : x / t ∈ Ioo (deriv f uMinus) (deriv f uPlus) :=
    ⟨(lt_div_iff₀ ht).mpr h1, (div_lt_iff₀ ht).mpr h2⟩
  have hd : HasDerivAt (convexFluxSpeedInv f uMinus uPlus ∘ fun y : ℝ ↦ y / t)
      (convexFluxSpeedInvDeriv1 f uMinus uPlus (x / t) * (1 / t)) x :=
    (hasDerivAt_convexFluxSpeedInv hf hu hw).comp x (by simpa using (hasDerivAt_id x).div_const t)
  have hev : centeredConvexRarefaction f uMinus uPlus t =ᶠ[𝓝 x]
      (convexFluxSpeedInv f uMinus uPlus ∘ fun y : ℝ ↦ y / t) :=
    Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun _ hy ↦
      centeredConvexRarefaction_of_mem f hy.1 hy.2.le
  rw [hev.deriv_eq, hd.deriv, centeredConvexRarefactionDerivX_eq_mul,
    centeredBurgersRarefaction_of_mem h1 h2.le, centeredBurgersRarefactionDerivX_of_mem h1 h2]

theorem iteratedDeriv_two_centeredConvexRarefaction_of_mem_Ioo {f : ℝ → ℝ} {uMinus uPlus t x : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (ht : 0 < t)
    (h1 : deriv f uMinus * t < x) (h2 : x < deriv f uPlus * t) :
    iteratedDeriv 2 (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX2 f uMinus uPlus t x := by
  have hw : x / t ∈ Ioo (deriv f uMinus) (deriv f uPlus) :=
    ⟨(lt_div_iff₀ ht).mpr h1, (div_lt_iff₀ ht).mpr h2⟩
  have hcomp := (hasDerivAt_convexFluxSpeedInvDeriv1 hf hu hw).comp x
    (by simpa using (hasDerivAt_id x).div_const t)
  have hd : HasDerivAt (fun y ↦ (convexFluxSpeedInvDeriv1 f uMinus uPlus ∘ fun z : ℝ ↦ z / t) y *
      (1 / t)) (convexFluxSpeedInvDeriv2 f uMinus uPlus (x / t) * (1 / t) ^ 2) x :=
    (hcomp.mul_const (1 / t)).congr_deriv (by ring)
  have hev : deriv (centeredConvexRarefaction f uMinus uPlus t) =ᶠ[𝓝 x]
      fun y ↦ (convexFluxSpeedInvDeriv1 f uMinus uPlus ∘ fun z : ℝ ↦ z / t) y * (1 / t) :=
    Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun y hy ↦ by
      rw [deriv_centeredConvexRarefaction_of_mem_Ioo hf hu ht hy.1 hy.2,
        centeredConvexRarefactionDerivX_eq_mul, centeredBurgersRarefaction_of_mem hy.1 hy.2.le,
        centeredBurgersRarefactionDerivX_of_mem hy.1 hy.2]; rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv,
    centeredConvexRarefactionDerivX2_eq_mul, centeredBurgersRarefaction_of_mem h1 h2.le,
    centeredBurgersRarefactionDerivX_of_mem h1 h2]

/-- On the right sector `x > f'(uPlus) * t`, `deriv` and `iteratedDeriv 2` of
`centeredConvexRarefaction` equal `centeredConvexRarefactionDerivX` and
`centeredConvexRarefactionDerivX2` (both `0`). -/
theorem deriv_centeredConvexRarefaction_of_gt_right {f : ℝ → ℝ} {uMinus uPlus t x : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (ht : 0 ≤ t)
    (hx : deriv f uPlus * t < x) :
    deriv (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX f uMinus uPlus t x := by
  rw [centeredConvexRarefactionDerivX_eq_mul, centeredBurgersRarefactionDerivX_of_ge hx.le,
    mul_zero]
  have hev : centeredConvexRarefaction f uMinus uPlus t =ᶠ[𝓝 x] fun _ ↦ uPlus :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦
      centeredConvexRarefaction_of_ge hf hu ht hy
  rw [hev.deriv_eq, deriv_const]

theorem iteratedDeriv_two_centeredConvexRarefaction_of_gt_right {f : ℝ → ℝ} {uMinus uPlus t x : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus ≤ uPlus) (ht : 0 ≤ t)
    (hx : deriv f uPlus * t < x) :
    iteratedDeriv 2 (centeredConvexRarefaction f uMinus uPlus t) x =
      centeredConvexRarefactionDerivX2 f uMinus uPlus t x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, centeredConvexRarefactionDerivX2_eq_mul,
    centeredBurgersRarefactionDerivX_of_ge hx.le, zero_pow two_ne_zero, mul_zero]
  have hev : deriv (centeredConvexRarefaction f uMinus uPlus t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      rw [deriv_centeredConvexRarefaction_of_gt_right hf hu ht hy,
        centeredConvexRarefactionDerivX_eq_mul, centeredBurgersRarefactionDerivX_of_ge hy.le,
        mul_zero]
  rw [hev.deriv_eq, deriv_const]

/-! ### 4. Smooth convex-flux rarefaction wave: regularity, PDE, monotonicity, uniqueness, $L^2$ -/

/-- Smooth initial profile $U^r(0, x; u_-, u_+, \varepsilon) = \Psi(w_0(x; f'(u_-), f'(u_+)))$
at $q = 1$. -/
@[expose] noncomputable def smoothConvexInit (f : ℝ → ℝ) (uMinus uPlus ε x : ℝ) : ℝ :=
  convexFluxSpeedInv f uMinus uPlus (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus) x)

/-- Smooth convex-flux rarefaction wave
$U^r(t, x; u_-, u_+, \varepsilon) = \Psi(w(t, x; f'(u_-), f'(u_+), \varepsilon, 1))$. -/
@[expose] noncomputable def smoothConvexRarefaction (f : ℝ → ℝ) (uMinus uPlus ε t x : ℝ) : ℝ :=
  convexFluxSpeedInv f uMinus uPlus
    (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x)

lemma smoothConvexInit_def (f : ℝ → ℝ) (uMinus uPlus ε x : ℝ) :
    smoothConvexInit f uMinus uPlus ε x =
      convexFluxSpeedInv f uMinus uPlus
        (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus) x) := rfl

lemma smoothConvexRarefaction_def (f : ℝ → ℝ) (uMinus uPlus ε t x : ℝ) :
    smoothConvexRarefaction f uMinus uPlus ε t x =
      convexFluxSpeedInv f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) := rfl

@[simp] lemma smoothConvexInit_self (f : ℝ → ℝ) (u ε x : ℝ) :
    smoothConvexInit f u u ε x = u := by
  rw [smoothConvexInit_def, convexFluxSpeedInv_self]

@[simp] lemma smoothConvexRarefaction_self (f : ℝ → ℝ) (u ε t x : ℝ) :
    smoothConvexRarefaction f u u ε t x = u := by
  rw [smoothConvexRarefaction_def, convexFluxSpeedInv_self]

lemma smoothConvexRarefaction_zero {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (x : ℝ) :
    smoothConvexRarefaction f uMinus uPlus ε 0 x = smoothConvexInit f uMinus uPlus ε x := by
  rw [smoothConvexRarefaction_def, smoothConvexInit_def,
    smoothBurgersRarefaction_zero (by norm_num) hε (hf.deriv_lt_deriv hu) x]

/-- Characteristic speed identity `f'(U^r(t, x)) = w(t, x)`. -/
theorem deriv_f_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (x : ℝ) :
    deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) =
      smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x := by
  have hmem := smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t)
    (by norm_num) hε (hf.deriv_lt_deriv hu) x
  exact deriv_convexFluxSpeedInv_right_inv hf hu.le ⟨hmem.1.le, hmem.2.le⟩

/-- Strict range bounds `uMinus < U^r(t, x) < uPlus` for all `t, x`. -/
theorem smoothConvexRarefaction_mem_Ioo {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (x : ℝ) :
    smoothConvexRarefaction f uMinus uPlus ε t x ∈ Ioo uMinus uPlus :=
  convexFluxSpeedInv_mem_Ioo hf hu.le
    (smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε (hf.deriv_lt_deriv hu) x)

/-- Joint $C^4$ space-time regularity of `smoothConvexRarefaction` on `[0, ∞) × ℝ`. -/
theorem contDiffOn_smoothConvexRarefaction_joint {f : ℝ → ℝ} {uMinus uPlus ε : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) :
    ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ smoothConvexRarefaction f uMinus uPlus ε p.1 p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  have hw := hf.deriv_lt_deriv hu
  have hbw : ContDiffOn ℝ 4
      (fun p : ℝ × ℝ ↦ smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) p.1 p.2)
      (Ici (0 : ℝ) ×ˢ univ) :=
    (contDiffOn_smoothBurgersRarefaction_joint (q := 1) (by norm_num) hε hw).of_le (by simp)
  exact (contDiffOn_four_convexFluxSpeedInv hf hu.le).comp hbw fun p _ ↦
    smoothBurgersRarefaction_mem_Ioo (q := 1) (by norm_num) hε hw p.2

/-- Spatial $C^4$ regularity of `smoothConvexRarefaction` for every `t ≥ 0`. -/
theorem contDiff_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    ContDiff ℝ 4 (smoothConvexRarefaction f uMinus uPlus ε t) :=
  (contDiffOn_four_convexFluxSpeedInv hf hu.le).comp_contDiff
    ((contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε (hf.deriv_lt_deriv hu) ht).of_le
      (by simp))
    fun x ↦ smoothBurgersRarefaction_mem_Ioo (q := 1) (by norm_num) hε (hf.deriv_lt_deriv hu) x

/-- Far-field limit $\lim_{x \to +\infty} U^r(t, x) = u_+$ for `t ≥ 0`. -/
theorem tendsto_smoothConvexRarefaction_atTop {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    Tendsto (smoothConvexRarefaction f uMinus uPlus ε t) atTop (𝓝 uPlus) := by
  have hc := (continuous_convexFluxSpeedInv hf hu.le).tendsto (deriv f uPlus)
  rw [convexFluxSpeedInv_deriv_right hf hu.le] at hc
  exact hc.comp (tendsto_smoothBurgersRarefaction_atTop (q := 1) (by norm_num) hε
    (hf.deriv_lt_deriv hu) ht)

/-- Far-field limit $\lim_{x \to -\infty} U^r(t, x) = u_-$ for `t ≥ 0`. -/
theorem tendsto_smoothConvexRarefaction_atBot {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    Tendsto (smoothConvexRarefaction f uMinus uPlus ε t) atBot (𝓝 uMinus) := by
  have hc := (continuous_convexFluxSpeedInv hf hu.le).tendsto (deriv f uMinus)
  rw [convexFluxSpeedInv_deriv_left] at hc
  exact hc.comp (tendsto_smoothBurgersRarefaction_atBot (q := 1) (by norm_num) hε
    (hf.deriv_lt_deriv hu) ht)

/-- Exact first spatial derivative `∂_x U^r(t, x) = Ψ'(w(t, x)) * ∂_x w(t, x)` for `t ≥ 0`. -/
theorem hasDerivAt_smoothConvexRarefaction_x {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    HasDerivAt (smoothConvexRarefaction f uMinus uPlus ε t)
      (convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x) x := by
  have hw := hf.deriv_lt_deriv hu
  have hmem := smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw x
  have hdw := ((contDiff_smoothBurgersRarefaction (q := 1) (by norm_num) hε hw ht).differentiable
    (by simp) x).hasDerivAt
  exact (hasDerivAt_convexFluxSpeedInv hf hu.le hmem).comp x hdw

lemma deriv_smoothConvexRarefaction_x {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    deriv (smoothConvexRarefaction f uMinus uPlus ε t) x =
      convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t x) *
        deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t) x :=
  (hasDerivAt_smoothConvexRarefaction_x hf hu hε ht x).deriv

/-- Strict spatial monotonicity `∂_x U^r(t, x) > 0` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem deriv_smoothConvexRarefaction_pos {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) : 0 < deriv (smoothConvexRarefaction f uMinus uPlus ε t) x := by
  rw [deriv_smoothConvexRarefaction_x hf hu hε ht x]
  exact mul_pos (convexFluxSpeedInvDeriv1_pos hf hu.le _)
    (deriv_smoothBurgersRarefaction_x_pos (q := 1) (by norm_num) hε (hf.deriv_lt_deriv hu) ht x)

/-- Exact $L^1$ integral `∫ x, ∂_x U^r(t, x) = uPlus - uMinus` for every `t ≥ 0`. -/
theorem integral_deriv_smoothConvexRarefaction {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    ∫ x : ℝ, deriv (smoothConvexRarefaction f uMinus uPlus ε t) x = uPlus - uMinus := by
  have hw := hf.deriv_lt_deriv hu
  obtain ⟨M, _, hM⟩ := exists_abs_convexFluxSpeedInvDeriv_le hf hu.le
  have hint_w :
      Integrable (deriv (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) t)) :=
    memLp_one_iff_integrable.mp (by
      simpa using memLp_deriv_smoothBurgersRarefaction_x (q := 1) (r := 1)
        (by norm_num) hε hw ht le_rfl)
  have hint_u : Integrable (deriv (smoothConvexRarefaction f uMinus uPlus ε t)) := by
    refine (hint_w.const_mul M).mono'
      ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous_deriv
        (by norm_num)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, deriv_smoothConvexRarefaction_x hf hu hε ht x, abs_mul,
      abs_of_pos (deriv_smoothBurgersRarefaction_x_pos (q := 1) (by norm_num) hε hw ht x)]
    exact mul_le_mul_of_nonneg_right (hM _).1
      (deriv_smoothBurgersRarefaction_x_pos (q := 1) (by norm_num) hε hw ht x).le
  exact integral_of_hasDerivAt_of_tendsto
    (fun x ↦ ((contDiff_smoothConvexRarefaction hf hu hε ht).differentiable
      (by norm_num) x).hasDerivAt)
    hint_u (tendsto_smoothConvexRarefaction_atBot hf hu hε ht)
    (tendsto_smoothConvexRarefaction_atTop hf hu hε ht)

/-- Exact time derivative `∂_t U^r(t, x) = -f'(U^r(t, x)) * ∂_x U^r(t, x)` for `t > 0`. -/
theorem hasDerivAt_smoothConvexRarefaction_t {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x)
      (-deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) t := by
  have hw := hf.deriv_lt_deriv hu
  have hmem := smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw x
  have hdt := hasDerivAt_smoothBurgersRarefaction_t (q := 1) (by norm_num) hε hw ht x
  refine ((hasDerivAt_convexFluxSpeedInv hf hu.le hmem).comp t hdt).congr_deriv ?_
  rw [deriv_f_smoothConvexRarefaction hf hu hε x, deriv_smoothConvexRarefaction_x hf hu hε ht.le x]
  ring

/-- Right-hand time derivative `HasDerivWithinAt` at `t ≥ 0` (including `t = 0`), giving
`∂_t^+ U^r(t, x) = -f'(U^r(t, x)) * ∂_x U^r(t, x)`. -/
theorem hasDerivWithinAt_smoothConvexRarefaction_t {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    HasDerivWithinAt (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x)
      (-deriv f (smoothConvexRarefaction f uMinus uPlus ε t x) *
        deriv (smoothConvexRarefaction f uMinus uPlus ε t) x) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hw := hf.deriv_lt_deriv hu
    let U : ℝ × ℝ → ℝ := fun p ↦ smoothConvexRarefaction f uMinus uPlus ε p.1 p.2
    have hcdU : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) U (Ici (0 : ℝ) ×ˢ univ) :=
      (contDiffOn_smoothConvexRarefaction_joint hf hu hε).of_le (by norm_num)
    have hU_cont : ContinuousOn (fun s ↦ U (s, x)) (Ici 0) :=
      hcdU.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩
    have hcd : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun s ↦ U (s, x)) (Ici 0) :=
      hcdU.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, trivial⟩
    have hcont_d : ContinuousOn (derivWithin (fun s ↦ U (s, x)) (Ici 0)) (Ici 0) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hcd).2.2.continuousOn
    have hchar_cont : ContinuousOn (fun s ↦
        smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s x) (Ici 0) :=
      ((contDiffOn_smoothBurgersCharMap_joint (q := 1) (by norm_num) hε hw).continuousOn).comp
        (f := fun s : ℝ ↦ (s, x)) (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, trivial⟩
    have hbw_cont : ContinuousOn (fun s ↦
        smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) s x) (Ici 0) :=
      ((contDiff_smoothBurgersInit 1 ε _ _).continuous.comp_continuousOn hchar_cont).congr
        fun _ _ ↦ rfl
    have hc0 : Continuous (deriv (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus))) :=
      (contDiff_smoothBurgersInit 1 ε _ _).continuous_deriv (by simp)
    let rhs : ℝ → ℝ := fun s ↦ -deriv f (U (s, x)) *
      (convexFluxSpeedInvDeriv1 f uMinus uPlus
        (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) s x) *
        (deriv (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus))
          (smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s x) /
          (1 + s * deriv (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus))
            (smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s x))))
    have hcont_rhs : ContinuousOn rhs (Ici 0) := by
      have h1 : ContinuousOn (fun s ↦ -deriv f (U (s, x))) (Ici 0) :=
        ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv
          (by norm_num)).neg.comp_continuousOn hU_cont
      have h2 : ContinuousOn (fun s ↦ convexFluxSpeedInvDeriv1 f uMinus uPlus
          (smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) s x)) (Ici 0) :=
        (continuous_convexFluxSpeedInvDeriv1 hf hu.le).comp_continuousOn hbw_cont
      have h3 : ContinuousOn (fun s ↦ deriv (smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus))
          (smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s x)) (Ici 0) :=
        hc0.comp_continuousOn hchar_cont
      have h4 : ContinuousOn (fun s ↦ 1 + s * deriv (smoothBurgersInit 1 ε (deriv f uMinus)
          (deriv f uPlus)) (smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s x))
          (Ici 0) := continuousOn_const.add (continuousOn_id.mul h3)
      exact h1.mul (h2.mul (h3.div h4 fun s hs ↦
        (lt_of_lt_of_le zero_lt_one (one_le_one_add_mul_deriv_smoothBurgersInit
          (q := 1) (by norm_num) hε hw hs _)).ne'))
    have hEq_pos : ∀ s ∈ Ioi (0 : ℝ), derivWithin (fun r ↦ U (r, x)) (Ici 0) s = rhs s :=
      fun s hs ↦ by
        rw [(hasDerivAt_smoothConvexRarefaction_t hf hu hε hs x).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 s hs.le), deriv_smoothConvexRarefaction_x hf hu hε hs.le x,
          deriv_smoothBurgersRarefaction_x (q := 1) (by norm_num) hε hw hs.le x]
    have h1 := (hcont_d 0 (le_refl (0 : ℝ))).mono_left
      (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    have h2 := (hcont_rhs 0 (le_refl (0 : ℝ))).mono_left
      (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    have h0 := tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hEq_pos)) h2
    have hrhs0 :
        rhs 0 = -deriv f (U (0, x)) * deriv (smoothConvexRarefaction f uMinus uPlus ε 0) x := by
      rw [deriv_smoothConvexRarefaction_x hf hu hε le_rfl x,
        deriv_smoothBurgersRarefaction_x (q := 1) (by norm_num) hε hw le_rfl x]
    rw [hrhs0] at h0
    exact h0 ▸ (hcd.differentiableOn (by simp) 0 (le_refl (0 : ℝ))).hasDerivWithinAt
  · exact (hasDerivAt_smoothConvexRarefaction_t hf hu hε htpos x).hasDerivWithinAt

/-- Classical conservation-law PDE `∂_t U^r + ∂_x (f(U^r)) = 0` for `t > 0` and `x ∈ ℝ`. -/
theorem smoothConvexRarefaction_pde {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) t +
      deriv (fun y ↦ f (smoothConvexRarefaction f uMinus uPlus ε t y)) x = 0 := by
  have hdf := ((hf.contDiff_of_le (by omega : 1 ≤ 5)).differentiable one_ne_zero
    (smoothConvexRarefaction f uMinus uPlus ε t x)).hasDerivAt
  have hdu := ((contDiff_smoothConvexRarefaction hf hu hε ht.le).differentiable
    (by norm_num) x).hasDerivAt
  rw [(hasDerivAt_smoothConvexRarefaction_t hf hu hε ht x).deriv,
    show (fun y ↦ f (smoothConvexRarefaction f uMinus uPlus ε t y)) =
      f ∘ smoothConvexRarefaction f uMinus uPlus ε t from rfl, (hdf.comp x hdu).deriv]; ring

/-- Conservation-law PDE on all of `[0, ∞) × ℝ` (using `derivWithin` on `Ici 0` in time so `t = 0`
is included). -/
theorem smoothConvexRarefaction_pde_Ici {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (x : ℝ) :
    derivWithin (fun s ↦ smoothConvexRarefaction f uMinus uPlus ε s x) (Ici 0) t +
      deriv (fun y ↦ f (smoothConvexRarefaction f uMinus uPlus ε t y)) x = 0 := by
  have hdf := ((hf.contDiff_of_le (by omega : 1 ≤ 5)).differentiable one_ne_zero
    (smoothConvexRarefaction f uMinus uPlus ε t x)).hasDerivAt
  have hdu := ((contDiff_smoothConvexRarefaction hf hu hε ht).differentiable
    (by norm_num) x).hasDerivAt
  rw [(hasDerivWithinAt_smoothConvexRarefaction_t hf hu hε ht x).derivWithin
      (uniqueDiffOn_Ici 0 t ht),
    show (fun y ↦ f (smoothConvexRarefaction f uMinus uPlus ε t y)) =
      f ∘ smoothConvexRarefaction f uMinus uPlus ε t from rfl, (hdf.comp x hdu).deriv]; ring

private lemma burgers_unique_on_Icc {ε wMinus wPlus T M : ℝ} (hε : 0 < ε) (hw : wMinus < wPlus)
    (hT : 0 < T) {u : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) T ×ˢ univ))
    (hu_diff : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ u p)
    (hu_bdd : ∀ t x : ℝ, t ∈ Icc 0 T → |u (t, x)| ≤ M)
    (hu_pde : ∀ t x : ℝ, t ∈ Ioo 0 T →
      deriv (fun s ↦ u (s, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x = 0)
    (hu_init : ∀ x : ℝ, u (0, x) = smoothBurgersInit 1 ε wMinus wPlus x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    u (t, x) = smoothBurgersRarefaction 1 ε wMinus wPlus t x := by
  have hq : (1 : ℝ) / 2 < 1 := by norm_num
  have hlt_case : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      u (s, y) = smoothBurgersRarefaction 1 ε wMinus wPlus s y := by
    intro s hs y
    rcases eq_or_lt_of_le hs.1 with rfl | htpos
    · rw [hu_init, smoothBurgersRarefaction_zero hq hε hw y]
    let w : ℝ × ℝ → ℝ := fun p ↦ smoothBurgersRarefaction 1 ε wMinus wPlus p.1 p.2
    have hw_cont : ContinuousOn w (Ici (0 : ℝ) ×ˢ univ) :=
      (contDiffOn_smoothBurgersRarefaction_joint hq hε hw).continuousOn
    have hw_diff : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ w p := fun p hp ↦
      ((contDiffOn_smoothBurgersRarefaction_joint hq hε hw).contDiffAt
        (Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)
          fun _ hr ↦ ⟨le_of_lt hr.1, trivial⟩)).differentiableAt (by simp)
    let c : ℝ := max M 0 + 1
    have hc_pos : 0 < c := by positivity
    suffices hle : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → sgn * (u (s, y) - w (s, y)) ≤ 0 by
      have h1 := hle 1 (Or.inl rfl); have h2 := hle (-1) (Or.inr rfl); dsimp [w] at h1 h2; linarith
    intro sgn _; by_contra hpos; push Not at hpos
    let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ s ∧ |p.2 - y| ≤ c * (s - p.1)}
    have hK_cpt : IsCompact K := by
      have hsub : K ⊆ Icc (0 : ℝ) s ×ˢ Icc (y - c * s) (y + c * s) := fun p ⟨h1, h2, h3⟩ ↦ by
        have := abs_le.mp h3; exact ⟨⟨h1, h2⟩, by nlinarith, by nlinarith⟩
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
      rw [show K = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ s} ∩
        {p : ℝ × ℝ | |p.2 - y| ≤ c * (s - p.1)}) by ext; simp [K]]
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le (continuous_snd.sub continuous_const).abs
            (continuous_const.mul (continuous_const.sub continuous_fst))))
    let Φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1) * (sgn * (u p - w p))
    have hK_subT : K ⊆ Icc (0 : ℝ) T ×ˢ univ := fun _ hp ↦ ⟨⟨hp.1, hp.2.1.trans hs.2.le⟩, trivial⟩
    have hK_sub0 : K ⊆ Ici (0 : ℝ) ×ˢ univ := fun _ hp ↦ ⟨hp.1, trivial⟩
    have hΦ_cont : ContinuousOn Φ K :=
      (Real.continuous_exp.comp (continuous_neg.comp continuous_fst)).continuousOn.mul
        (continuousOn_const.mul ((hu_cont.mono hK_subT).sub (hw_cont.mono hK_sub0)))
    have hsy_mem : (s, y) ∈ K := ⟨htpos.le, le_rfl, by simp⟩
    obtain ⟨p, hpK, hpmax⟩ := hK_cpt.exists_isMaxOn ⟨(s, y), hsy_mem⟩ hΦ_cont
    have hval_pos : 0 < sgn * (u p - w p) := pos_of_mul_pos_right
      (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (hpmax hsy_mem)) (Real.exp_pos _).le
    have hp1_pos : 0 < p.1 := lt_of_le_of_ne hpK.1 fun h0 ↦ by
      rcases p with ⟨p1, p2⟩; dsimp at h0; subst h0; dsimp [w] at hval_pos
      rw [hu_init p2, smoothBurgersRarefaction_zero hq hε hw p2, sub_self, mul_zero] at hval_pos
      exact lt_irrefl 0 hval_pos
    have hp1_mem : p.1 ∈ Ioo 0 T := ⟨hp1_pos, hpK.2.1.trans_lt hs.2⟩
    let v : ℝ × ℝ → ℝ := fun r ↦ sgn * (u r - w r)
    have hΦ_diff : DifferentiableAt ℝ Φ p :=
      (Real.differentiableAt_exp.comp p differentiableAt_fst.neg).mul
        (((hu_diff p hp1_mem).sub (hw_diff p hp1_pos)).const_mul sgn)
    have hp1 : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hp2 : HasDerivAt (fun z : ℝ ↦ (p.1, z)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hv_t : HasDerivAt (fun r ↦ v (r, p.2))
        (sgn * (deriv (fun r ↦ u (r, p.2)) p.1 - deriv (fun r ↦ w (r, p.2)) p.1)) p.1 :=
      ((((hu_diff p hp1_mem).hasFDerivAt.comp_hasDerivAt p.1 hp1).differentiableAt.hasDerivAt).sub
        (hasDerivAt_smoothBurgersRarefaction_t hq hε hw hp1_pos p.2).differentiableAt.hasDerivAt
        ).const_mul sgn
    have hv_x : HasDerivAt (fun z ↦ v (p.1, z))
        (sgn * (deriv (fun z ↦ u (p.1, z)) p.2 - deriv (fun z ↦ w (p.1, z)) p.2)) p.2 :=
      ((((hu_diff p hp1_mem).hasFDerivAt.comp_hasDerivAt p.2 hp2).differentiableAt.hasDerivAt).sub
        (hasDerivAt_smoothBurgersRarefaction_x hq hε hw hp1_pos.le p.2).differentiableAt.hasDerivAt
        ).const_mul sgn
    let vt := deriv (fun r ↦ v (r, p.2)) p.1; let vx := deriv (fun z ↦ v (p.1, z)) p.2
    have hv_pde : vt + u p * vx +
        deriv (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2 * v p = 0 := by
      have h1 := hu_pde p.1 p.2 hp1_mem
      have h2 := smoothBurgersRarefaction_pde hq hε hw hp1_pos p.2
      have hvt := hv_t.deriv; have hvx := hv_x.deriv; dsimp [vt, vx, v, w] at hvt hvx ⊢
      rw [hvt, hvx, show deriv (fun r ↦ smoothBurgersRarefaction 1 ε wMinus wPlus r p.2) p.1 =
        -(smoothBurgersRarefaction 1 ε wMinus wPlus p.1 p.2 *
          deriv (smoothBurgersRarefaction 1 ε wMinus wPlus p.1) p.2) by linarith,
        show deriv (fun r ↦ u (r, p.2)) p.1 = -(u p * deriv (fun z ↦ u (p.1, z)) p.2) by linarith]
      ring
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-p.1)) p.1 :=
      ((Real.hasDerivAt_exp (-p.1)).comp p.1 (hasDerivAt_id p.1).neg).congr_deriv (by ring)
    have hΦ1 : HasDerivAt (fun r ↦ Φ (r, p.2)) (Real.exp (-p.1) * (vt - v p)) p.1 :=
      (hexp.mul (hv_t.congr_deriv hv_t.deriv.symm)).congr_deriv (by ring)
    have hdt' : fderiv ℝ Φ p (1, 0) = Real.exp (-p.1) * (vt - v p) := by
      have hc := hΦ_diff.hasFDerivAt.comp_hasDerivAt p.1 hp1; exact hc.unique hΦ1
    have hdx' : fderiv ℝ Φ p (0, 1) = Real.exp (-p.1) * vx := by
      have hc := hΦ_diff.hasFDerivAt.comp_hasDerivAt p.2 hp2
      exact hc.unique ((hv_x.congr_deriv hv_x.deriv.symm).const_mul (Real.exp (-p.1)))
    let m := u p
    have hcomp : HasDerivAt (fun r : ℝ ↦ Φ (p.1 - r, p.2 - m * r))
        (fderiv ℝ Φ p (-1, -m)) (0 : ℝ) := by
      have h0 : (p.1 - (0 : ℝ), p.2 - m * 0) = p := by ext <;> simp
      have hray : HasDerivAt (fun r : ℝ ↦ (p.1 - r, p.2 - m * r)) (-1, -m) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).neg.const_add p.1).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp; ring)).prodMk
        ((((hasDerivAt_id (0 : ℝ)).const_mul (-m)).const_add p.2).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp; ring) |>.congr_deriv (by ring))
      exact (show HasFDerivAt Φ (fderiv ℝ Φ p) (p.1 - (0 : ℝ), p.2 - m * 0) by
        rw [h0]; exact hΦ_diff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hray
    have hle0 : fderiv ℝ Φ p (-1, -m) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have htend : Tendsto (fun r : ℝ ↦ r⁻¹ * (Φ (p.1 - r, p.2 - m * r) - Φ p)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ Φ p (-1, -m))) := by
        simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
      have hmax : ∀ᶠ r in 𝓝[>] (0 : ℝ), Φ (p.1 - r, p.2 - m * r) ≤ Φ p := by
        filter_upwards [Ioo_mem_nhdsGT hp1_pos] with r ⟨hr0, hr1⟩
        have hub : |m| ≤ c := ((hu_bdd p.1 p.2 ⟨hpK.1, hpK.2.1.trans hs.2.le⟩).trans
          (le_max_left M 0)).trans (by dsimp [c]; linarith)
        exact hpmax ⟨by linarith, by linarith [hpK.2.1], by
          calc |p.2 - m * r - y| = |(p.2 - y) - m * r| := by ring_nf
            _ ≤ |p.2 - y| + |m| * r := by
                simpa [abs_mul, abs_of_nonneg hr0.le] using abs_sub (p.2 - y) (m * r)
            _ ≤ c * (s - (p.1 - r)) := by nlinarith [hpK.2.2]⟩
      obtain ⟨r, hr_pos, hr_le, hr_gt⟩ :=
        ((htend.eventually (Ioi_mem_nhds hgt)).and (hmax.and self_mem_nhdsWithin)).exists
      have hneg := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr_gt.le) (sub_nonpos.mpr hr_le)
      linarith
    have hexp_eq : fderiv ℝ Φ p (-1, -m) = -(Real.exp (-p.1) * (vt - v p + m * vx)) := by
      rw [show ((-1 : ℝ), -m) = (-1 : ℝ) • (1, 0) + (-m) • (0, 1) by ext <;> simp,
        map_add, map_smul, map_smul, hdt', hdx', smul_eq_mul, smul_eq_mul]; ring
    rw [hexp_eq, neg_nonpos] at hle0
    have hinner := nonneg_of_mul_nonneg_right hle0 (Real.exp_pos (-p.1))
    have hprod_pos := mul_pos (deriv_smoothBurgersRarefaction_x_pos hq hε hw hpK.1 p.2) hval_pos
    linarith
  have hc1 : Continuous (fun s : Icc (0 : ℝ) T ↦ u (s.1, x)) :=
    hu_cont.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s ↦ ⟨s.2, trivial⟩
  have hchar_c : Continuous (fun s : Icc (0 : ℝ) T ↦
      smoothBurgersCharMap 1 ε wMinus wPlus s.1 x) :=
    (contDiffOn_smoothBurgersCharMap_joint hq hε hw).continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun s ↦ ⟨s.2.1, trivial⟩
  have hc2 : Continuous (fun s : Icc (0 : ℝ) T ↦
      smoothBurgersRarefaction 1 ε wMinus wPlus s.1 x) :=
    ((contDiff_smoothBurgersInit 1 ε wMinus wPlus).continuous.comp hchar_c).congr fun _ ↦ rfl
  let F : Set (Icc (0 : ℝ) T) := {s | u (s.1, x) = smoothBurgersRarefaction 1 ε wMinus wPlus s.1 x}
  have hF_closed : IsClosed F := isClosed_eq hc1 hc2
  have hdense : closure {s : Icc (0 : ℝ) T | s.1 < T} = univ := by
    ext s; simp only [mem_univ, iff_true]
    rcases lt_or_eq_of_le s.2.2 with hlt | hEq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]; intro r hr
      let τ : ℝ := max 0 (T - r / 2)
      have hτ : τ ∈ Icc (0 : ℝ) T := ⟨le_max_left _ _, max_le hT.le (by linarith)⟩
      refine ⟨⟨τ, hτ⟩, max_lt hT (by linarith), ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, hEq, Subtype.coe_mk]
      rcases le_total 0 (T - r / 2) with h0 | h0
      · dsimp only [τ]; rw [max_eq_right h0, abs_of_pos (by linarith)]; linarith
      · dsimp only [τ]; rw [max_eq_left h0, abs_of_pos (by linarith)]; linarith
  have hsub : {s : Icc (0 : ℝ) T | s.1 < T} ⊆ F := fun s hs ↦ hlt_case s.1 ⟨s.2.1, hs⟩ x
  have hmem : (⟨t, ht⟩ : Icc (0 : ℝ) T) ∈ F := by
    have := closure_minimal hsub hF_closed; rw [hdense] at this; exact this trivial
  exact hmem

/-- Classical uniqueness on `[0, T] × ℝ` for bounded $C^1$ solutions of
$\partial_t \tilde{U} + \partial_x(f(\tilde{U})) = 0$ matching `smoothConvexInit` at $t = 0$. -/
theorem smoothConvexRarefaction_unique_classical {f : ℝ → ℝ} {uMinus uPlus ε T M : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (hT : 0 < T)
    {U : ℝ × ℝ → ℝ}
    (hU_cont : ContinuousOn U (Icc (0 : ℝ) T ×ˢ univ))
    (hU_diff : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ U p)
    (hU_bdd : ∀ t x : ℝ, t ∈ Icc 0 T → |deriv f (U (t, x))| ≤ M)
    (hU_pde : ∀ t x : ℝ, t ∈ Ioo 0 T →
      deriv (fun s ↦ U (s, x)) t + deriv (fun y ↦ f (U (t, y))) x = 0)
    (hU_init : ∀ x : ℝ, U (0, x) = smoothConvexInit f uMinus uPlus ε x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    U (t, x) = smoothConvexRarefaction f uMinus uPlus ε t x := by
  have hw := hf.deriv_lt_deriv hu
  let wtilde : ℝ × ℝ → ℝ := fun p ↦ deriv f (U p)
  have hwt_cont : ContinuousOn wtilde (Icc (0 : ℝ) T ×ˢ univ) :=
    ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv
      (by norm_num)).comp_continuousOn hU_cont
  have hwt_diff : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ wtilde p := fun p hp ↦
    (hf.hasDerivAt_deriv (U p)).differentiableAt.comp p (hU_diff p hp)
  have hwt_pde : ∀ s y : ℝ, s ∈ Ioo 0 T →
      deriv (fun r ↦ wtilde (r, y)) s + wtilde (s, y) * deriv (fun z ↦ wtilde (s, z)) y = 0 := by
    intro s y hs
    have hdU := hU_diff (s, y) hs
    have hUt : HasDerivAt (fun r ↦ U (r, y)) (deriv (fun r ↦ U (r, y)) s) s :=
      (hdU.comp s (differentiableAt_id.prodMk (differentiableAt_const y))).hasDerivAt
    have hUx : HasDerivAt (fun z ↦ U (s, z)) (deriv (fun z ↦ U (s, z)) y) y :=
      (hdU.comp y ((differentiableAt_const s).prodMk differentiableAt_id)).hasDerivAt
    have hdt : deriv (fun r ↦ wtilde (r, y)) s =
        iteratedDeriv 2 f (U (s, y)) * deriv (fun r ↦ U (r, y)) s := by
      change deriv (deriv f ∘ fun r ↦ U (r, y)) s = _
      exact ((hf.hasDerivAt_deriv (U (s, y))).comp s hUt).deriv
    have hdx : deriv (fun z ↦ wtilde (s, z)) y =
        iteratedDeriv 2 f (U (s, y)) * deriv (fun z ↦ U (s, z)) y := by
      change deriv (deriv f ∘ fun z ↦ U (s, z)) y = _
      exact ((hf.hasDerivAt_deriv (U (s, y))).comp y hUx).deriv
    have hdfU : deriv (fun z ↦ f (U (s, z))) y =
        deriv f (U (s, y)) * deriv (fun z ↦ U (s, z)) y := by
      change deriv (f ∘ fun z ↦ U (s, z)) y = _
      exact ((((hf.contDiff_of_le (by omega : 1 ≤ 5)).differentiable one_ne_zero
        (U (s, y))).hasDerivAt).comp y hUx).deriv
    have hpde := hU_pde s y hs; rw [hdfU] at hpde; rw [hdt, hdx]; dsimp [wtilde]
    linear_combination iteratedDeriv 2 f (U (s, y)) * hpde
  have hwt_init : ∀ y : ℝ,
      wtilde (0, y) = smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus) y := fun y ↦ by
    dsimp [wtilde]; rw [hU_init y, smoothConvexInit_def]
    have hmem := smoothBurgersInit_mem_Ioo (q := 1) (by norm_num) hε hw y
    exact deriv_convexFluxSpeedInv_right_inv hf hu.le ⟨hmem.1.le, hmem.2.le⟩
  have hspeed_eq : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      deriv f (U (s, y)) = smoothBurgersRarefaction 1 ε (deriv f uMinus) (deriv f uPlus) s y :=
    fun s hs y ↦ burgers_unique_on_Icc hε hw hT hwt_cont hwt_diff hU_bdd hwt_pde hwt_init hs y
  obtain ⟨δ, hδ, hpos⟩ := hf.exists_nbhd_iteratedDeriv_two_pos hu.le
  have hmono_nbhd : StrictMonoOn (deriv f) (Ioo (uMinus - δ) (uPlus + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      ((hf.contDiff_of_le (by omega : 2 ≤ 5)).continuous_deriv (by norm_num)).continuousOn
      fun u hu' ↦ by
        rw [interior_Ioo] at hu'; rw [(hf.hasDerivAt_deriv u).deriv]; exact hpos u hu'
  let E : Set (Icc (0 : ℝ) T) := {s | U (s.1, x) = smoothConvexRarefaction f uMinus uPlus ε s.1 x}
  have hU_cont_x : Continuous (fun s : Icc (0 : ℝ) T ↦ U (s.1, x)) :=
    hU_cont.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s ↦ ⟨s.2, trivial⟩
  have hchar_x : Continuous (fun s : Icc (0 : ℝ) T ↦
      smoothBurgersCharMap 1 ε (deriv f uMinus) (deriv f uPlus) s.1 x) :=
    ((contDiffOn_smoothBurgersCharMap_joint (q := 1) (by norm_num) hε hw).continuousOn
      ).comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s ↦ ⟨s.2.1, trivial⟩
  have hUr_cont_x : Continuous (fun s : Icc (0 : ℝ) T ↦
      smoothConvexRarefaction f uMinus uPlus ε s.1 x) :=
    (continuous_convexFluxSpeedInv hf hu.le).comp
      ((contDiff_smoothBurgersInit 1 ε (deriv f uMinus) (deriv f uPlus)).continuous.comp hchar_x)
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]; intro s hs
    have hmem : U (s.1, x) ∈ Ioo (uMinus - δ) (uPlus + δ) := by
      rw [show U (s.1, x) = smoothConvexRarefaction f uMinus uPlus ε s.1 x from hs]
      have h := smoothConvexRarefaction_mem_Ioo hf hu hε (t := s.1) x
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    filter_upwards [hU_cont_x.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)] with r hr
    have hUr_mem :
        smoothConvexRarefaction f uMinus uPlus ε r.1 x ∈ Ioo (uMinus - δ) (uPlus + δ) := by
      have h := smoothConvexRarefaction_mem_Ioo hf hu hε (t := r.1) x
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hmono_nbhd.injOn hr hUr_mem
      ((hspeed_eq r.1 r.2 x).trans (deriv_f_smoothConvexRarefaction hf hu hε x).symm)
  have h0_mem : (⟨0, left_mem_Icc.mpr hT.le⟩ : Icc (0 : ℝ) T) ∈ E := by
    change U (0, x) = smoothConvexRarefaction f uMinus uPlus ε 0 x
    rw [hU_init x, smoothConvexRarefaction_zero hf hu hε x]
  have hclopen : IsClopen E := ⟨isClosed_eq hU_cont_x hUr_cont_x, hE_open⟩
  have hprec : PreconnectedSpace (Icc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Icc
  have hE_univ : E = univ := (@isClopen_iff _ _ hprec E).mp hclopen |>.resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨_, h0_mem⟩)
  exact show (⟨t, ht⟩ : Icc (0 : ℝ) T) ∈ E by rw [hE_univ]; trivial

/-- For every `t ≥ 0`, `U^r(t, ·) - riemannStep uMinus uPlus` belongs to `L^2(ℝ)`. -/
theorem memLp_two_smoothConvexRarefaction_sub_riemannStep {f : ℝ → ℝ} {uMinus uPlus ε t : ℝ}
    (hf : IsStrictlyConvexFluxOn f uMinus uPlus) (hu : uMinus < uPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    MemLp (fun x : ℝ ↦ smoothConvexRarefaction f uMinus uPlus ε t x - riemannStep uMinus uPlus x)
      2 volume := by
  have hw := hf.deriv_lt_deriv hu
  obtain ⟨c₀, hc₀, hlow⟩ := hf.exists_pos_le_iteratedDeriv_two hu.le
  let wL := deriv f uMinus
  let wR := deriv f uPlus
  let M_w : ℝ := max |wL| |wR|
  let R : ℝ := M_w * t
  have hR : 0 ≤ R := mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) ht
  have hinit_mem : MemLp (fun x : ℝ ↦ smoothBurgersInit 1 ε wL wR x -
      if x < 0 then wL else wR) 2 volume :=
    memLp_two_smoothBurgersInit_sub_step (by norm_num) hε hw
  have hshift_pos : MemLp (fun x : ℝ ↦
      smoothBurgersInit 1 ε wL wR (x + R) - if x + R < 0 then wL else wR) 2 volume :=
    hinit_mem.comp_measurePreserving (measurePreserving_add_right volume R)
  have hshift_neg : MemLp (fun x : ℝ ↦
      smoothBurgersInit 1 ε wL wR (x - R) - if x - R < 0 then wL else wR) 2 volume := by
    have h := hinit_mem.comp_measurePreserving (measurePreserving_add_right volume (-R))
    simpa only [Function.comp_def, ← sub_eq_add_neg] using h
  have hbox : MemLp ((Icc (-R) R).indicator (fun _ : ℝ ↦ wR - wL)) 2 volume :=
    memLp_indicator_const 2 (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet (wR - wL)
      (Or.inr measure_Icc_lt_top.ne)
  have hdom : MemLp (fun x : ℝ ↦
      |smoothBurgersInit 1 ε wL wR (x + R) - if x + R < 0 then wL else wR| +
      |smoothBurgersInit 1 ε wL wR (x - R) - if x - R < 0 then wL else wR| +
      |(Icc (-R) R).indicator (fun _ : ℝ ↦ wR - wL) x|) 2 volume :=
    (hshift_pos.abs.add hshift_neg.abs).add hbox.abs
  have hmeas_Ur : Measurable (fun x : ℝ ↦
      smoothConvexRarefaction f uMinus uPlus ε t x - riemannStep uMinus uPlus x) :=
    ((contDiff_smoothConvexRarefaction hf hu hε ht).continuous.measurable).sub
      (measurable_const.ite measurableSet_Iio
        (measurable_const.ite (measurableSet_singleton 0) measurable_const))
  refine MemLp.mono' (hdom.const_mul c₀⁻¹) hmeas_Ur.aestronglyMeasurable ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx0
  have hstep_eq : riemannStep uMinus uPlus x =
      convexFluxSpeedInv f uMinus uPlus (if x < 0 then wL else wR) := by
    by_cases hneg : x < 0
    · simp only [riemannStep_of_neg hneg, hneg, ↓reduceIte, wL, convexFluxSpeedInv_deriv_left]
    · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hneg) hx0.symm
      simp only [riemannStep_of_pos hpos, hneg, ↓reduceIte, wR,
        convexFluxSpeedInv_deriv_right hf hu.le]
  rw [Real.norm_eq_abs, smoothConvexRarefaction_def, hstep_eq]
  refine (abs_convexFluxSpeedInv_sub_le hf hu.le hc₀ hlow _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₀.le)
  have hmono := strictMono_smoothBurgersInit (q := 1) (by norm_num) hε hw
  let x₀ := smoothBurgersCharMap 1 ε wL wR t x
  have hspec : x₀ + smoothBurgersRarefaction 1 ε wL wR t x * t = x :=
    smoothBurgersCharMap_spec (by norm_num) hε hw ht x
  have hm := smoothBurgersRarefaction_mem_Ioo (q := 1) (t := t) (by norm_num) hε hw x
  have hw_abs : |smoothBurgersRarefaction 1 ε wL wR t x| ≤ M_w := by
    have hL : -M_w ≤ wL := by linarith [neg_abs_le wL, le_max_left |wL| |wR|]
    have hU : wR ≤ M_w := by linarith [le_abs_self wR, le_max_right |wL| |wR|]
    exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hx₀_le : x₀ ≤ x + R := by
    have := (abs_le.mp hw_abs).1
    nlinarith
  have hx₀_ge : x - R ≤ x₀ := by
    have := (abs_le.mp hw_abs).2
    nlinarith
  have hw_eq : smoothBurgersRarefaction 1 ε wL wR t x = smoothBurgersInit 1 ε wL wR x₀ := rfl
  by_cases hmid : x ∈ Icc (-R) R
  · have hbound : |smoothBurgersRarefaction 1 ε wL wR t x - if x < 0 then wL else wR| ≤
        wR - wL := by
      split_ifs
      · rw [abs_of_pos (by linarith [hm.1])]; linarith [hm.2]
      · rw [abs_of_neg (by linarith [hm.2])]; linarith [hm.1]
    have hind : |(Icc (-R) R).indicator (fun _ : ℝ ↦ wR - wL) x| = wR - wL := by
      rw [indicator_of_mem hmid, abs_of_pos (by linarith [hw])]
    linarith [abs_nonneg (smoothBurgersInit 1 ε wL wR (x + R) - if x + R < 0 then wL else wR),
      abs_nonneg (smoothBurgersInit 1 ε wL wR (x - R) - if x - R < 0 then wL else wR)]
  · rcases lt_or_ge x (-R) with hlt | hge
    · have hxneg : x < 0 := by linarith
      have hxRneg : x + R < 0 := by linarith
      simp only [hxneg, hxRneg, ↓reduceIte]
      have hL1 : |smoothBurgersInit 1 ε wL wR x₀ - wL| = smoothBurgersInit 1 ε wL wR x₀ - wL :=
        abs_of_pos (by linarith [hm.1])
      have hL2 : |smoothBurgersInit 1 ε wL wR (x + R) - wL| =
          smoothBurgersInit 1 ε wL wR (x + R) - wL :=
        abs_of_pos (by
          linarith [(smoothBurgersInit_mem_Ioo (q := 1) (by norm_num) hε hw (x + R)).1])
      have h1 : smoothBurgersInit 1 ε wL wR x₀ ≤ smoothBurgersInit 1 ε wL wR (x + R) :=
        hmono.monotone hx₀_le
      rw [hw_eq, hL1, hL2]
      linarith [abs_nonneg (smoothBurgersInit 1 ε wL wR (x - R) - if x - R < 0 then wL else wR),
        abs_nonneg ((Icc (-R) R).indicator (fun _ : ℝ ↦ wR - wL) x)]
    · have hgt : R < x := by
        by_contra hle; exact hmid ⟨hge, not_lt.mp hle⟩
      have hxpos : ¬ x < 0 := by linarith
      have hxRpos : ¬ x - R < 0 := by linarith
      simp only [hxpos, hxRpos, ↓reduceIte]
      have hR1 : |smoothBurgersInit 1 ε wL wR x₀ - wR| = -(smoothBurgersInit 1 ε wL wR x₀ - wR) :=
        abs_of_neg (by linarith [hm.2])
      have hR2 : |smoothBurgersInit 1 ε wL wR (x - R) - wR| =
          -(smoothBurgersInit 1 ε wL wR (x - R) - wR) :=
        abs_of_neg (by
          linarith [(smoothBurgersInit_mem_Ioo (q := 1) (by norm_num) hε hw (x - R)).2])
      have h1 : smoothBurgersInit 1 ε wL wR (x - R) ≤ smoothBurgersInit 1 ε wL wR x₀ :=
        hmono.monotone hx₀_ge
      rw [hw_eq, hR1, hR2]
      linarith [abs_nonneg (smoothBurgersInit 1 ε wL wR (x + R) - if x + R < 0 then wL else wR),
        abs_nonneg ((Icc (-R) R).indicator (fun _ : ℝ ↦ wR - wL) x)]

end

end PaperLib.PDE

