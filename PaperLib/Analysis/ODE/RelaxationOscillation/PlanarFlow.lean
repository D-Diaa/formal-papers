/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Planar Smooth ODE Flows, Liouville's Formula, and Poincaré Map Derivatives

Reusable differential-calculus and dynamical-systems infrastructure for planar smooth autonomous
ordinary differential equations under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Smooth compact cutoffs and global Lipschitz extensions**: construction of a compactly
   supported $C^\infty$ cutoff equal to $1$ on an open neighborhood of any compact subset $K$ of an
   open set $W$ in a finite-dimensional real normed space
   (`PaperLib.ODE.exists_contDiff_cutoff_of_isCompact`), and its application to extend a smooth
   planar
   vector field on $W$ to a globally Lipschitz $C^\infty$ vector field on $\mathbb{R}^2$
   (`PaperLib.ODE.exists_smooth_globalLipschitz_ext`).
2. **Planar determinant, divergence, variational equation, and Liouville's formula**: the
   $2 \times 2$ determinant `PaperLib.ODE.det2`, planar divergence `PaperLib.ODE.planarDiv`,
   divergence of a slow-fast
   vector field (`PaperLib.ODE.planarDiv_slowFastField`), the first variational equation along a
   $C^2$
   globally Lipschitz flow (`PaperLib.ODE.hasDerivAt_fderiv_globalSolution`), tangency invariance of
   the flow
   differential (`PaperLib.ODE.fderiv_globalSolution_apply_field`), and Liouville's
   Wronskian/Jacobian
   determinant formula (`PaperLib.ODE.liouville_det2_globalSolution`).
3. **Horizontal-section Poincaré map derivative**: exact derivative of a transverse return map to a
   horizontal section $\{y = y_0\}$ in terms of the vertical speeds at entry and exit and the
   exponential of the integrated divergence (`PaperLib.ODE.hasDerivAt_horizontalPoincare`).
4. **Smooth $C^1$ positive interval extension**: extending a bounded positive $C^1$ function on an
   open enlargement $(a - \delta, b + \delta)$ of $[a, b]$ to a global $C^1$ function on
   $\mathbb{R}$ preserving strict positivity and the upper bound
   (`PaperLib.ODE.exists_contDiff_one_extension_Icc`).
5. **Minimal-period shift and period equality**: two minimal-period planar periodic orbits of a
   locally Lipschitz vector field with the same image have equal periods and differ by a constant
   time shift (`PaperLib.ODE.eq_shift_and_period_eq_of_isPlanarPeriodicOrbit_range_eq`).

## Main declarations

- `PaperLib.ODE.exists_contDiff_cutoff_of_isCompact`,
  `PaperLib.ODE.exists_smooth_globalLipschitz_ext`.
- `PaperLib.ODE.det2`, `PaperLib.ODE.det2_def`, `PaperLib.ODE.det2_apply`, `PaperLib.ODE.planarDiv`,
  `PaperLib.ODE.planarDiv_def`,
  `PaperLib.ODE.planarDiv_slowFastField`.
- `PaperLib.ODE.hasDerivAt_fderiv_globalSolution`, `PaperLib.ODE.fderiv_globalSolution_apply_field`,
  `PaperLib.ODE.liouville_det2_globalSolution`.
- `PaperLib.ODE.hasDerivAt_horizontalPoincare`.
- `PaperLib.ODE.exists_contDiff_one_extension_Icc`.
- `PaperLib.ODE.eq_shift_and_period_eq_of_isPlanarPeriodicOrbit_range_eq`.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Smooth Compact Cutoffs and Global Lipschitz Extensions -/

section SmoothCutoff

/-- For any compact subset `K` of an open set `W` in a finite-dimensional real normed space `E`,
there exist a smooth compactly supported cutoff `χ : E → ℝ` with values in `[0, 1]` and
`tsupport χ ⊆ W`, and an open neighborhood `U` of `K` with `closure U ⊆ W` on which `χ = 1`. -/
theorem exists_contDiff_cutoff_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (χ : E → ℝ) (U : Set E), IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ W ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ U, χ x = 1 := by
  classical
  have hball : ∀ z : K, ∃ r : ℝ, 0 < r ∧ ball z.1 r ⊆ W :=
    fun z ↦ Metric.isOpen_iff.mp hW z.1 (hKW z.2)
  choose r hr_pos hr_sub using hball
  let bump : ∀ z : K, ContDiffBump z.1 :=
    fun z ↦ ⟨r z / 4, r z / 2, div_pos (hr_pos z) (by norm_num), by linarith [hr_pos z]⟩
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.1 (r z / 4))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (div_pos (hr_pos ⟨x, hx⟩) (by norm_num))⟩)
  let s : E → ℝ := fun x ↦ ∑ z ∈ F, bump z x
  have hs_smooth : ContDiff ℝ ∞ s :=
    ContDiff.sum fun z _ ↦ (bump z).contDiff
  have hs_ge_one : ∀ x ∈ K, 1 ≤ s x := fun x hx ↦ by
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov hx)
    have h1 : bump z x = 1 := (bump z).one_of_mem_closedBall (ball_subset_closedBall hxz)
    calc (1 : ℝ) = bump z x := h1.symm
      _ ≤ ∑ w ∈ F, bump w x := Finset.single_le_sum (fun w _ ↦ (bump w).nonneg) hzF
  let B : Set E := ⋃ z ∈ F, closedBall z.1 (r z / 2)
  have hB_compact : IsCompact B :=
    F.isCompact_biUnion fun z _ ↦ isCompact_closedBall z.1 (r z / 2)
  have hB_closed : IsClosed B := hB_compact.isClosed
  have hB_sub : B ⊆ W := iUnion₂_subset fun z _ ↦
    (closedBall_subset_ball (by linarith [hr_pos z])).trans (hr_sub z)
  have hs_supp : support s ⊆ B := by
    intro x hx
    by_contra hxB
    have hzero : ∀ z ∈ F, bump z x = 0 := fun z hz ↦ by
      have hxnot : x ∉ closedBall z.1 (r z / 2) := fun hmem ↦
        hxB (mem_iUnion₂.mpr ⟨z, hz, hmem⟩)
      exact (bump z).zero_of_le_dist (le_of_not_ge (by simpa [mem_closedBall] using hxnot))
    exact hx (Finset.sum_eq_zero hzero)
  have hs_tsupp : tsupport s ⊆ B := closure_minimal hs_supp hB_closed
  let ψ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  let χ : E → ℝ := fun x ↦ 1 - ψ (s x)
  let U : Set E := {x : E | (3 / 4 : ℝ) < s x}
  have hχ_supp : support χ ⊆ support s := fun x hx hsz ↦ by
    have hψ0 : ψ (s x) = 1 := by
      rw [hsz]
      exact ψ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    exact hx (by simp [χ, hψ0])
  have hχ_tsupp_s : tsupport χ ⊆ tsupport s := closure_mono hχ_supp
  have hχ_tsupp_B : tsupport χ ⊆ B := hχ_tsupp_s.trans hs_tsupp
  have hU_sub_tsupp : U ⊆ tsupport s := fun x hx ↦
    subset_closure (show s x ≠ 0 by linarith [show (3 / 4 : ℝ) < s x from hx])
  refine ⟨χ, U, isOpen_lt continuous_const hs_smooth.continuous,
    fun x hx ↦ by dsimp [U]; linarith [hs_ge_one x hx],
    (closure_minimal hU_sub_tsupp (isClosed_tsupport s)).trans (hs_tsupp.trans hB_sub),
    contDiff_const.sub (ψ.contDiff.comp hs_smooth),
    hB_compact.of_isClosed_subset (isClosed_tsupport χ) hχ_tsupp_B,
    hχ_tsupp_B.trans hB_sub,
    fun x ↦ ⟨by linarith [ψ.le_one (x := s x)], by linarith [ψ.nonneg (x := s x)]⟩,
    fun x hx ↦ ?_⟩
  have hdist : ψ.rOut ≤ dist (s x) 0 := by
    have hsx : (3 / 4 : ℝ) < s x := hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    exact hsx.le
  simp [χ, ψ.zero_of_le_dist hdist]

/-- Any smooth planar vector field `V` on an open set `W ⊆ ℝ × ℝ` agrees on an open neighborhood
`U ⊆ W` of any compact subset `K ⊆ W` with a globally Lipschitz smooth vector field
`Vtilde : ℝ × ℝ → ℝ × ℝ`. -/
theorem exists_smooth_globalLipschitz_ext {W K : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hV : ContDiffOn ℝ ∞ V W) :
    ∃ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ ContDiff ℝ ∞ Vtilde ∧ LipschitzWith L Vtilde ∧
      ∀ p ∈ U, Vtilde p = V p := by
  obtain ⟨χ, U, hU_open, hKU, hU_clW, hχ_smooth, hχ_cs, hχ_tsuppW, _, hχ_one⟩ :=
    exists_contDiff_cutoff_of_isCompact hW hK hKW
  let Vtilde : ℝ × ℝ → ℝ × ℝ := fun p ↦ χ p • V p
  have hVt_zero_compl : ∀ p ∉ tsupport χ, Vtilde p = 0 := fun p hp ↦ by
    have hχ0 : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [Vtilde, hχ0]
  have hVt_smooth : ContDiff ℝ ∞ Vtilde := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ W
    · exact hχ_smooth.contDiffAt.smul (hV.contDiffAt (hW.mem_nhds hp))
    · have hp' : p ∈ (tsupport χ)ᶜ := fun hmem ↦ hp (hχ_tsuppW hmem)
      have hev : Vtilde =ᶠ[𝓝 p] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp')
          fun q hq ↦ hVt_zero_compl q hq
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hfderiv_cont : Continuous (fderiv ℝ Vtilde) :=
    hVt_smooth.continuous_fderiv (by simp)
  have hfderiv_zero : ∀ p ∉ tsupport χ, fderiv ℝ Vtilde p = 0 := fun p hp ↦ by
    have hev : Vtilde =ᶠ[𝓝 p] fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp)
        fun q hq ↦ hVt_zero_compl q hq
    rw [hev.fderiv_eq, fderiv_const_apply]
  obtain ⟨M, hM⟩ := hχ_cs.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hlip : LipschitzWith L Vtilde := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hVt_smooth.differentiable (by simp)) fun p ↦ ?_
    change ‖fderiv ℝ Vtilde p‖ ≤ max M 0
    by_cases hp : p ∈ tsupport χ
    · exact (hM p hp).trans (le_max_left M 0)
    · rw [hfderiv_zero p hp, norm_zero]
      exact le_max_right M 0
  exact ⟨Vtilde, L, U, hU_open, hKU, subset_closure.trans hU_clW, hVt_smooth, hlip,
    fun p hp ↦ by simp [Vtilde, hχ_one p hp]⟩

end SmoothCutoff

/-! ## 2. Planar Determinant, Divergence, Variational Equation, and Liouville's Formula -/

section PlanarCalculus

/-- The $2 \times 2$ determinant $\det(u, v) = u_1 v_2 - u_2 v_1$ on `ℝ × ℝ`. -/
@[expose] def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Defining equality for `PaperLib.ODE.det2`. -/
theorem det2_def : det2 = fun u v ↦ u.1 * v.2 - u.2 * v.1 := rfl

@[simp, grind =]
theorem det2_apply (u v : ℝ × ℝ) : det2 u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- The planar divergence $\mathrm{div}\, V(p) = \partial_x V_1(p) + \partial_y V_2(p)$ of a
vector field `V : ℝ × ℝ → ℝ × ℝ`, expressed via `fderiv ℝ V p`. -/
@[expose] noncomputable def planarDiv (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2

/-- Defining equality for `PaperLib.ODE.planarDiv`. -/
theorem planarDiv_def (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarDiv V p = (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 := rfl

/-- Divergence of the slow-fast vector field `slowFastField ε f g` at an interior point `(x, y)`
of a product rectangle `I ×ˢ J` on which `f` and `g` are smooth. -/
theorem planarDiv_slowFastField {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {ε : ℝ} {x y : ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f p.1 p.2) (I ×ˢ J))
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ g p.1 p.2) (I ×ˢ J))
    (hx : x ∈ I) (hy : y ∈ J) :
    planarDiv (slowFastField ε f g) (x, y) = partialX f x y / ε + partialY g x y := by
  have hIJ : I ×ˢ J ∈ 𝓝 (x, y) := (hI.prod hJ).mem_nhds ⟨hx, hy⟩
  have hf_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) :=
    (hf.contDiffAt hIJ).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y) :=
    (hg.contDiffAt hIJ).differentiableAt (by simp)
  have hV_diff : DifferentiableAt ℝ (slowFastField ε f g) (x, y) := by
    have hf_div : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε) (x, y) := by
      simpa only [div_eq_mul_inv] using hf_diff.mul_const ε⁻¹
    exact hf_div.prodMk hg_diff
  have h1 : (fderiv ℝ (slowFastField ε f g) (x, y) (1, 0)).1 = partialX f x y / ε := by
    have hcurve : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have hV1 : HasDerivAt (fun u : ℝ ↦ f u y / ε)
        (fderiv ℝ (slowFastField ε f g) (x, y) (1, 0)).1 x := by
      have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (x, y)
        hV_diff.hasFDerivAt).comp_hasDerivAt x hcurve
      exact hc
    have hf1 : HasDerivAt (fun u : ℝ ↦ f u y) (partialX f x y) x := by
      have hd : HasDerivAt (fun u : ℝ ↦ f u y)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) (1, 0)) x := by
        have hc := hf_diff.hasFDerivAt.comp_hasDerivAt x hcurve
        exact hc
      rw [partialX_def, hd.deriv]
      exact hd
    exact hV1.unique (hf1.div_const ε)
  have h2 : (fderiv ℝ (slowFastField ε f g) (x, y) (0, 1)).2 = partialY g x y := by
    have hcurve : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have hV2 : HasDerivAt (fun v : ℝ ↦ g x v)
        (fderiv ℝ (slowFastField ε f g) (x, y) (0, 1)).2 y := by
      have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (x, y)
        hV_diff.hasFDerivAt).comp_hasDerivAt y hcurve
      exact hc
    have hg1 : HasDerivAt (fun v : ℝ ↦ g x v) (partialY g x y) y := by
      have hd : HasDerivAt (fun v : ℝ ↦ g x v)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y) (0, 1)) y := by
        have hc := hg_diff.hasFDerivAt.comp_hasDerivAt y hcurve
        exact hc
      rw [partialY_def, hd.deriv]
      exact hd
    exact hV2.unique hg1
  rw [planarDiv_def, h1, h2]

private lemma det2_linear_trace_mul (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (A u) v + det2 u (A v) = ((A (1, 0)).1 + (A (0, 1)).2) * det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hAu : A u = u.1 • A (1, 0) + u.2 • A (0, 1) := by
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  have hAv : A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [hAu, hAv]
  simp only [det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **First variational equation**: for a globally Lipschitz $C^2$ planar vector field `V`, the
spatial directional derivative `s ↦ fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p v` solves the
linearized ODE $\dot{w}(t) = DV(\Phi_t(p))\, w(t)$. -/
theorem hasDerivAt_fderiv_globalSolution {V : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) (hV_c2 : ContDiff ℝ 2 V) (p v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p v)
      (fderiv ℝ V (globalSolution V hV_lip p t)
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p v)) t := by
  have hΦ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) :=
    contDiff_globalSolution (n := (1 : ℕ∞)) V hV_lip hV_c2
  let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ globalSolution V hV_lip (p + z.1 • v) z.2
  have hF : ContDiff ℝ 2 F :=
    hΦ.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  have hF_diff : ∀ z, HasFDerivAt F (fderiv ℝ F z) z :=
    fun z ↦ (hF.differentiable (by simp) z).hasFDerivAt
  have hF'_diff : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (0, t)) (0, t) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_succ_iff_fderiv.mp hF).2.2
    exact (h1.differentiable (by simp) (0, t)).hasFDerivAt
  have hsym : fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1) :=
    second_derivative_symmetric hF_diff hF'_diff (0, 1) (1, 0)
  have hFa : ∀ s : ℝ, fderiv ℝ F (0, s) (1, 0) =
      fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p v := fun s ↦ by
    have h1 : HasDerivAt (fun a : ℝ ↦ F (a, s)) (fderiv ℝ F (0, s) (1, 0)) 0 := by
      have hc := (hF_diff (0, s)).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
      exact hc
    have hq_diff : DifferentiableAt ℝ (fun q ↦ globalSolution V hV_lip q s) p :=
      (contDiff_globalSolution_apply (n := (1 : ℕ∞)) V hV_lip hV_c2 s).differentiable (by simp) p
    have hlin : HasDerivAt (fun a : ℝ ↦ p + a • v) v 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
      rwa [zero_add, one_smul] at h0
    have hq_at : HasFDerivAt (fun q ↦ globalSolution V hV_lip q s)
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p) (p + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hq_diff.hasFDerivAt
    have h2 : HasDerivAt (fun a : ℝ ↦ F (a, s))
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p v) 0 := by
      have hc := hq_at.comp_hasDerivAt (0 : ℝ) hlin
      exact hc
    exact h1.unique h2
  have hFs : ∀ a : ℝ, fderiv ℝ F (a, t) (0, 1) = V (F (a, t)) := fun a ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ F (a, s)) (fderiv ℝ F (a, t) (0, 1)) t :=
      (hF_diff (a, t)).comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))
    have h2 : HasDerivAt (fun s : ℝ ↦ F (a, s)) (V (F (a, t))) t :=
      hasDerivAt_globalSolution V hV_lip (p + a • v) t
    exact h1.unique h2
  have hdt : HasDerivAt (fun s ↦ fderiv ℝ F (0, s) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0)) t :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (0, t) hF'_diff).comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t))
  have hda1 : HasDerivAt (fun a : ℝ ↦ fderiv ℝ F (a, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1)) 0 := by
    have hc := ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (0, t) hF'_diff).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    exact hc
  have hda2 : HasDerivAt (fun a : ℝ ↦ V (F (a, t)))
      (fderiv ℝ V (globalSolution V hV_lip p t)
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p v)) 0 := by
    have hFt : HasDerivAt (fun a : ℝ ↦ F (a, t))
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p v) 0 := by
      rw [← hFa t]
      have hc := (hF_diff (0, t)).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
      exact hc
    have hF0t : F (0, t) = globalSolution V hV_lip p t := by
      change globalSolution V hV_lip (p + (0 : ℝ) • v) t = globalSolution V hV_lip p t
      rw [zero_smul, add_zero]
    have hV_diff : HasFDerivAt V (fderiv ℝ V (globalSolution V hV_lip p t)) (F (0, t)) := by
      rw [hF0t]
      exact (hV_c2.differentiable (by simp) (globalSolution V hV_lip p t)).hasFDerivAt
    exact hV_diff.comp_hasDerivAt (0 : ℝ) hFt
  have hrhs : fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1) =
      fderiv ℝ V (globalSolution V hV_lip p t)
        (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p v) :=
    (hda1.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ (hFs a).symm)).unique hda2
  rw [← hrhs, ← hsym]
  exact hdt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hFa s).symm)

/-- The spatial differential of the flow maps the vector field at `p` to the vector field at
`globalSolution V hV_lip p t`. -/
theorem fderiv_globalSolution_apply_field {V : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) (hV_c2 : ContDiff ℝ 2 V) (p : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p (V p) =
      V (globalSolution V hV_lip p t) := by
  have hq_diff : DifferentiableAt ℝ (fun q ↦ globalSolution V hV_lip q t) p :=
    (contDiff_globalSolution_apply (n := (1 : ℕ∞)) V hV_lip hV_c2 t).differentiable (by simp) p
  have hsol0 : HasDerivAt (globalSolution V hV_lip p) (V p) 0 := by
    have h0 := hasDerivAt_globalSolution V hV_lip p 0
    rwa [globalSolution_zero] at h0
  have hq_at : HasFDerivAt (fun q ↦ globalSolution V hV_lip q t)
      (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p) (globalSolution V hV_lip p 0) := by
    rw [globalSolution_zero]
    exact hq_diff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ globalSolution V hV_lip (globalSolution V hV_lip p s) t)
      (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p (V p)) 0 :=
    hq_at.comp_hasDerivAt (0 : ℝ) hsol0
  have h2 : HasDerivAt (fun s ↦ globalSolution V hV_lip p (s + t))
      (V (globalSolution V hV_lip p t)) 0 := by
    have hs := (hasDerivAt_globalSolution V hV_lip p ((0 : ℝ) + t)).scomp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).add_const t)
    rwa [one_smul, zero_add] at hs
  have h2' : HasDerivAt (fun s ↦ globalSolution V hV_lip (globalSolution V hV_lip p s) t)
      (V (globalSolution V hV_lip p t)) 0 :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (globalSolution_add V hV_lip p s t).symm)
  exact h1.unique h2'

/-- **Liouville's formula** for a planar globally Lipschitz $C^2$ flow: the Jacobian determinant of
the time-`t` flow map at `p` equals the exponential of the integrated divergence along the
trajectory from `0` to `t`. -/
theorem liouville_det2_globalSolution {V : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) (hV_c2 : ContDiff ℝ 2 V) (p : ℝ × ℝ) (t : ℝ) :
    det2 (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p (1, 0))
      (fderiv ℝ (fun q ↦ globalSolution V hV_lip q t) p (0, 1)) =
      Real.exp (∫ s in (0 : ℝ)..t, planarDiv V (globalSolution V hV_lip p s)) := by
  let u : ℝ → ℝ × ℝ := fun s ↦ fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p (1, 0)
  let v : ℝ → ℝ × ℝ := fun s ↦ fderiv ℝ (fun q ↦ globalSolution V hV_lip q s) p (0, 1)
  let w : ℝ → ℝ := fun s ↦ det2 (u s) (v s)
  let d : ℝ → ℝ := fun s ↦ planarDiv V (globalSolution V hV_lip p s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (d s * w s) s := fun s ↦ by
    have hu := hasDerivAt_fderiv_globalSolution hV_lip hV_c2 p (1, 0) s
    have hv := hasDerivAt_fderiv_globalSolution hV_lip hV_c2 p (0, 1) s
    have hu1 : HasDerivAt (fun r ↦ (u r).1)
        (fderiv ℝ V (globalSolution V hV_lip p s) (u s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hu
    have hu2 : HasDerivAt (fun r ↦ (u r).2)
        (fderiv ℝ V (globalSolution V hV_lip p s) (u s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hu
    have hv1 : HasDerivAt (fun r ↦ (v r).1)
        (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    have hv2 : HasDerivAt (fun r ↦ (v r).2)
        (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    have hsub : HasDerivAt (fun r ↦ (u r).1 * (v r).2 - (u r).2 * (v r).1)
        (((fderiv ℝ V (globalSolution V hV_lip p s) (u s)).1 * (v s).2 +
          (u s).1 * (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).2) -
        ((fderiv ℝ V (globalSolution V hV_lip p s) (u s)).2 * (v s).1 +
          (u s).2 * (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).1)) s :=
      (hu1.mul hv2).sub (hu2.mul hv1)
    have halg := det2_linear_trace_mul (fderiv ℝ V (globalSolution V hV_lip p s)) (u s) (v s)
    have hval : ((fderiv ℝ V (globalSolution V hV_lip p s) (u s)).1 * (v s).2 +
        (u s).1 * (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).2) -
        ((fderiv ℝ V (globalSolution V hV_lip p s) (u s)).2 * (v s).1 +
        (u s).2 * (fderiv ℝ V (globalSolution V hV_lip p s) (v s)).1) = d s * w s := by
      have : det2 (fderiv ℝ V (globalSolution V hV_lip p s) (u s)) (v s) +
          det2 (u s) (fderiv ℝ V (globalSolution V hV_lip p s) (v s)) = d s * w s := by
        simpa only [d, w, planarDiv_def] using halg
      simp only [det2_apply] at this
      linarith
    rw [hval] at hsub
    exact hsub
  have hd_cont : Continuous d := by
    have hVf : Continuous (fderiv ℝ V) := hV_c2.continuous_fderiv (by simp)
    have hΦ : Continuous (globalSolution V hV_lip p) := continuous_globalSolution_apply V hV_lip p
    have hcomp : Continuous (fun s ↦ fderiv ℝ V (globalSolution V hV_lip p s)) := hVf.comp hΦ
    exact ((hcomp.clm_apply continuous_const).fst).add ((hcomp.clm_apply continuous_const).snd)
  let I : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, d r
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (d s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 s)
      hd_cont.stronglyMeasurable.stronglyMeasurableAtFilter hd_cont.continuousAt
  let h : ℝ → ℝ := fun s ↦ w s * Real.exp (-I s)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-I r)) (Real.exp (-I s) * (-d s)) s :=
      (hI_deriv s).neg.exp
    have hmul := (hw_deriv s).mul hexp
    have hzero : d s * w s * Real.exp (-I s) + w s * (Real.exp (-I s) * -d s) = 0 := by ring
    rwa [hzero] at hmul
  have hh_const : h t = h 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
      (fun s ↦ (hh_deriv s).deriv) t 0
  have hfderiv0 : fderiv ℝ (fun q ↦ globalSolution V hV_lip q 0) p =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have heq : (fun q ↦ globalSolution V hV_lip q 0) = id :=
      funext fun q ↦ globalSolution_zero V hV_lip q
    rw [heq, fderiv_id]
  have hw0 : w 0 = 1 := by
    simp only [w, u, v, hfderiv0, ContinuousLinearMap.id_apply, det2_apply]
    norm_num
  have hh0 : h 0 = 1 := by
    simp [h, I, hw0]
  have hprod : w t * Real.exp (-I t) = 1 := hh_const.trans hh0
  calc w t = w t * Real.exp (-I t) * Real.exp (I t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 1 * Real.exp (I t) := by rw [hprod]
    _ = Real.exp (I t) := one_mul _

end PlanarCalculus

/-! ## 3. Horizontal-Section Poincaré Map Derivative -/

section HorizontalPoincare

private lemma isInvertible_real_clm_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let g : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · ext
    change L ((L 1)⁻¹ * 1) = 1
    have h1 : L ((L 1)⁻¹ * 1) = (L 1)⁻¹ • L 1 := by
      simpa [mul_one] using L.map_smul (L 1)⁻¹ (1 : ℝ)
    rw [h1, smul_eq_mul, inv_mul_cancel₀ hL]
  · ext
    change (L 1)⁻¹ * L 1 = 1
    exact inv_mul_cancel₀ hL

/-- **Horizontal-section Poincaré map derivative**: if the flow of a globally Lipschitz $C^2$
planar vector field `V` crosses the horizontal line `{y = y₀}` transversely at
`p₁ = globalSolution V hV_lip (x₀, y₀) τ₀`, and `τ` is a continuous hitting-time function near
`x₀` with `τ x₀ = τ₀` and `(globalSolution V hV_lip (x, y₀) (τ x)).2 = y₀` near `x₀`, then the
horizontal Poincaré map `x ↦ (globalSolution V hV_lip (x, y₀) (τ x)).1` has derivative
`((V (x₀, y₀)).2 / (V p₁).2) * exp (∫ s in 0..τ₀, planarDiv V (Φ_s(x₀, y₀)))` at `x₀`. -/
theorem hasDerivAt_horizontalPoincare {V : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) (hV_c2 : ContDiff ℝ 2 V) {y₀ x₀ τ₀ : ℝ} {τ : ℝ → ℝ}
    (hτ_val : τ x₀ = τ₀) (hτ_cont : ContinuousAt τ x₀)
    (hτ_hit : ∀ᶠ x in 𝓝 x₀, (globalSolution V hV_lip (x, y₀) (τ x)).2 = y₀)
    (hV1 : (V (globalSolution V hV_lip (x₀, y₀) τ₀)).2 ≠ 0) :
    HasDerivAt (fun x ↦ (globalSolution V hV_lip (x, y₀) (τ x)).1)
      (((V (x₀, y₀)).2 / (V (globalSolution V hV_lip (x₀, y₀) τ₀)).2) *
        Real.exp (∫ s in (0 : ℝ)..τ₀, planarDiv V (globalSolution V hV_lip (x₀, y₀) s))) x₀ := by
  let p₀ : ℝ × ℝ := (x₀, y₀)
  let p₁ : ℝ × ℝ := globalSolution V hV_lip p₀ τ₀
  have hΦ : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) :=
    contDiff_globalSolution (n := (1 : ℕ∞)) V hV_lip hV_c2
  let G : ℝ × ℝ → ℝ := fun z ↦ (globalSolution V hV_lip (z.1, y₀) z.2).2 - y₀
  have hG : ContDiff ℝ 2 G :=
    (contDiff_snd.comp (hΦ.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))).sub
      contDiff_const
  have hG_at : ContDiffAt ℝ 2 G (x₀, τ₀) := hG.contDiffAt
  have hG_diff : DifferentiableAt ℝ G (x₀, τ₀) := hG_at.differentiableAt (by simp)
  have hG_dt : (fderiv ℝ G (x₀, τ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = (V p₁).2 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ G (x₀, t))
        ((fderiv ℝ G (x₀, τ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) τ₀ :=
      hG_diff.hasFDerivAt.comp_hasDerivAt τ₀ ((hasDerivAt_const τ₀ x₀).prodMk (hasDerivAt_id' τ₀))
    have h2 : HasDerivAt (fun t : ℝ ↦ G (x₀, t)) (V p₁).2 τ₀ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀
        (hasDerivAt_globalSolution V hV_lip p₀ τ₀)).sub_const y₀
    exact h1.unique h2
  have hinv : (fderiv ℝ G (x₀, τ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_real_clm_of_apply_one_ne_zero (by rw [hG_dt]; exact hV1)
  let τ_loc : ℝ → ℝ := hG_at.implicitFunction (by norm_num) hinv
  have hτ_loc_diff : DifferentiableAt ℝ τ_loc x₀ :=
    (hG_at.hasStrictFDerivAt_implicitFunction (by norm_num) hinv).differentiableAt
  have hG0 : G (x₀, τ₀) = 0 := by
    have hhit0 : (globalSolution V hV_lip (x₀, y₀) (τ x₀)).2 = y₀ := hτ_hit.self_of_nhds
    rw [hτ_val] at hhit0
    simp [G, hhit0]
  have hτ_eq : τ =ᶠ[𝓝 x₀] τ_loc := by
    have huniq := hG_at.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
    have hpair_cont : ContinuousAt (fun x : ℝ ↦ (x, τ x)) x₀ :=
      continuousAt_id.prodMk hτ_cont
    have hpull : ∀ᶠ x in 𝓝 x₀, G (x, τ x) = G (x₀, τ₀) ↔ τ_loc x = τ x := by
      have : Tendsto (fun x : ℝ ↦ (x, τ x)) (𝓝 x₀) (𝓝 (x₀, τ₀)) := by
        simpa [hτ_val] using hpair_cont.tendsto
      exact this.eventually huniq
    filter_upwards [hpull, hτ_hit] with x hx_iff hx_hit
    have hGx : G (x, τ x) = G (x₀, τ₀) := by simp [G, hG0, hx_hit]
    exact (hx_iff.mp hGx).symm
  let dτ : ℝ := deriv τ_loc x₀
  have hτ_deriv : HasDerivAt τ dτ x₀ :=
    hτ_loc_diff.hasDerivAt.congr_of_eventuallyEq hτ_eq
  let H : ℝ → ℝ × ℝ := fun x ↦ globalSolution V hV_lip (x, y₀) (τ x)
  have hΦ_diff : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2)
      (p₀, τ₀) :=
    hΦ.differentiable (by simp) (p₀, τ₀)
  have hH_deriv_raw : HasDerivAt H
      (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
        ((1, 0), dτ)) x₀ := by
    have hcurve : HasDerivAt (fun x : ℝ ↦ ((x, y₀), τ x)) ((1, 0), dτ) x₀ :=
      ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ y₀)).prodMk hτ_deriv
    have hΦ_at : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2)
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀))
        ((x₀, y₀), τ x₀) := by
      rw [hτ_val]
      exact hΦ_diff.hasFDerivAt
    exact hΦ_at.comp_hasDerivAt x₀ hcurve
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (fun q ↦ globalSolution V hV_lip q τ₀) p₀
  have hΦ_x : fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
      ((1, 0), 0) = D (1, 0) := by
    have hlin0 : HasDerivAt (fun a : ℝ ↦ p₀ + a • ((1 : ℝ), (0 : ℝ))) (1, 0) 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) p₀).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ)))
      rwa [zero_add, one_smul] at h0
    have hΦ_at : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2)
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀))
        (p₀ + (0 : ℝ) • ((1 : ℝ), (0 : ℝ)), τ₀) := by
      rw [zero_smul, add_zero]
      exact hΦ_diff.hasFDerivAt
    have h1 : HasDerivAt (fun a : ℝ ↦ globalSolution V hV_lip (p₀ + a • (1, 0)) τ₀)
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
          ((1, 0), 0)) 0 := by
      have hc := hΦ_at.comp_hasDerivAt (0 : ℝ) (hlin0.prodMk (hasDerivAt_const (0 : ℝ) τ₀))
      exact hc
    have hq_diff : DifferentiableAt ℝ (fun q ↦ globalSolution V hV_lip q τ₀) p₀ :=
      (contDiff_globalSolution_apply (n := (1 : ℕ∞)) V hV_lip hV_c2 τ₀).differentiable (by simp) p₀
    have hq_at : HasFDerivAt (fun q ↦ globalSolution V hV_lip q τ₀) D
        (p₀ + (0 : ℝ) • ((1 : ℝ), (0 : ℝ))) := by
      rw [zero_smul, add_zero]
      exact hq_diff.hasFDerivAt
    have h2 : HasDerivAt (fun a : ℝ ↦ globalSolution V hV_lip (p₀ + a • (1, 0)) τ₀)
        (D (1, 0)) 0 := by
      have hc := hq_at.comp_hasDerivAt (0 : ℝ) hlin0
      exact hc
    exact h1.unique h2
  have hΦ_t : fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
      ((0, 0), 1) = V p₁ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ globalSolution V hV_lip p₀ s)
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
          ((0, 0), 1)) τ₀ :=
      hΦ_diff.hasFDerivAt.comp_hasDerivAt τ₀
        ((hasDerivAt_const τ₀ p₀).prodMk (hasDerivAt_id' τ₀))
    exact h1.unique (hasDerivAt_globalSolution V hV_lip p₀ τ₀)
  have hsplit : (((1 : ℝ), (0 : ℝ)), dτ) =
      (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) + dτ • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
    ext <;> simp
  let w : ℝ × ℝ := D (1, 0) + dτ • V p₁
  have hH_deriv : HasDerivAt H w x₀ := by
    have heq : fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) (p₀, τ₀)
        ((1, 0), dτ) = w := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hΦ_x, hΦ_t]
    rwa [heq] at hH_deriv_raw
  have hw2 : w.2 = 0 := by
    have h1 : HasDerivAt (fun x ↦ (H x).2) w.2 x₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x₀ hH_deriv
    have h2 : HasDerivAt (fun x ↦ (H x).2) 0 x₀ :=
      (hasDerivAt_const x₀ y₀).congr_of_eventuallyEq hτ_hit
    exact h1.unique h2
  have hH1 : HasDerivAt (fun x ↦ (H x).1) w.1 x₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x₀ hH_deriv
  have hfield : D (V p₀) = V p₁ :=
    fderiv_globalSolution_apply_field hV_lip hV_c2 p₀ τ₀
  have hVp0 : V p₀ = (V p₀).1 • ((1 : ℝ), (0 : ℝ)) + (V p₀).2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hVp1_eq : V p₁ = (V p₀).1 • D (1, 0) + (V p₀).2 • D (0, 1) := by
    rw [← hfield]
    conv_lhs => rw [hVp0]
    rw [map_add, map_smul, map_smul]
  have hdet_eq : w.1 * (V p₁).2 = (V p₀).2 * det2 (D (1, 0)) (D (0, 1)) := by
    have hL : det2 w (V p₁) = w.1 * (V p₁).2 := by
      simp [det2_apply, hw2]
    have hM : det2 w (V p₁) = det2 (D (1, 0)) (V p₁) := by
      simp only [w, det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    have hR : det2 (D (1, 0)) (V p₁) = (V p₀).2 * det2 (D (1, 0)) (D (0, 1)) := by
      rw [hVp1_eq]
      simp only [det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    linarith
  have hliouv : det2 (D (1, 0)) (D (0, 1)) =
      Real.exp (∫ s in (0 : ℝ)..τ₀, planarDiv V (globalSolution V hV_lip p₀ s)) :=
    liouville_det2_globalSolution hV_lip hV_c2 p₀ τ₀
  have hw1 : w.1 = ((V p₀).2 / (V p₁).2) *
      Real.exp (∫ s in (0 : ℝ)..τ₀, planarDiv V (globalSolution V hV_lip p₀ s)) := by
    rw [← hliouv]
    have hne : (V p₁).2 ≠ 0 := hV1
    field_simp [hne]
    linarith
  rwa [hw1] at hH1

end HorizontalPoincare

/-! ## 4. Smooth `C¹` Positive Extension on a Compact Interval -/

section IntervalExtension

/-- Any `C¹` function `u` on an open enlargement `(a - δ, b + δ)` of `[a, b]` satisfying
`0 < u x ≤ M` extends to a global `C¹` function `u_ext : ℝ → ℝ` with `0 < u_ext x ≤ M`
everywhere and `u_ext = u` on `[a, b]`. -/
theorem exists_contDiff_one_extension_Icc {a b δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    {u : ℝ → ℝ} (hu_c1 : ContDiffOn ℝ 1 u (Ioo (a - δ) (b + δ)))
    (hu_pos : ∀ x ∈ Ioo (a - δ) (b + δ), 0 < u x)
    (hu_le : ∀ x ∈ Ioo (a - δ) (b + δ), u x ≤ M) :
    ∃ u_ext : ℝ → ℝ, ContDiff ℝ 1 u_ext ∧ (∀ x : ℝ, 0 < u_ext x ∧ u_ext x ≤ M) ∧
      ∀ x ∈ Icc a b, u_ext x = u x := by
  let W : Set ℝ := Ioo (a - δ) (b + δ)
  have hKW : Icc a b ⊆ W := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨χ, U, _, hKU, _, hχ_smooth, _, hχ_tsuppW, hχ_Icc, hχ_one⟩ :=
    exists_contDiff_cutoff_of_isCompact isOpen_Ioo isCompact_Icc hKW
  let u_ext : ℝ → ℝ := fun x ↦ χ x * u x + (1 - χ x) * M
  have hu_ext_c1 : ContDiff ℝ 1 u_ext := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · have hχ1 : ContDiffAt ℝ 1 χ x := (hχ_smooth.of_le (by simp)).contDiffAt
      have hu1 : ContDiffAt ℝ 1 u x := hu_c1.contDiffAt (isOpen_Ioo.mem_nhds hx)
      exact (hχ1.mul hu1).add ((contDiffAt_const.sub hχ1).mul contDiffAt_const)
    · have hx' : x ∈ (tsupport χ)ᶜ := fun hmem ↦ hx (hχ_tsuppW hmem)
      have hev : u_ext =ᶠ[𝓝 x] fun _ ↦ M :=
        Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx') fun y hy ↦ by
          simp [u_ext, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu_ext_bds : ∀ x : ℝ, 0 < u_ext x ∧ u_ext x ≤ M := fun x ↦ by
    by_cases hx : x ∈ W
    · have hχ0 : 0 ≤ χ x := (hχ_Icc x).1
      have hχ1 : χ x ≤ 1 := (hχ_Icc x).2
      have hpos : 0 < u x := hu_pos x hx
      have hle : u x ≤ M := hu_le x hx
      refine ⟨?_, by dsimp [u_ext]; nlinarith⟩
      rcases hχ0.eq_or_lt with h0 | hgt
      · simp [u_ext, ← h0, hM]
      · dsimp [u_ext]; nlinarith
    · have hx' : x ∉ tsupport χ := fun hmem ↦ hx (hχ_tsuppW hmem)
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx'
      simp [u_ext, hχ0, hM]
  exact ⟨u_ext, hu_ext_c1, hu_ext_bds, fun x hx ↦ by simp [u_ext, hχ_one x (hKU hx)]⟩

end IntervalExtension

/-! ## 5. Minimal-Period Periodic Orbit Shift and Period Equality -/

section PeriodicShift

/-- Two minimal-period planar periodic orbits of a locally Lipschitz vector field on a set `W`
that share the same image have equal periods and differ by a constant time shift. -/
theorem eq_shift_and_period_eq_of_isPlanarPeriodicOrbit_range_eq
    {V : ℝ × ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)} {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hV : LocallyLipschitzOn W V)
    (h₁ : IsPlanarPeriodicOrbit V T₁ γ₁) (h₁_min : ∀ τ ∈ Ioo 0 T₁, γ₁ τ ≠ γ₁ 0)
    (h₁_W : range γ₁ ⊆ W)
    (h₂ : IsPlanarPeriodicOrbit V T₂ γ₂) (h₂_min : ∀ τ ∈ Ioo 0 T₂, γ₂ τ ≠ γ₂ 0)
    (h₂_W : range γ₂ ⊆ W)
    (hrng : range γ₁ = range γ₂) :
    T₁ = T₂ ∧ ∃ t₀ : ℝ, ∀ t : ℝ, γ₁ (t + t₀) = γ₂ t := by
  have hmem : γ₂ 0 ∈ range γ₁ := by rw [hrng]; exact mem_range_self 0
  obtain ⟨t₀, ht₀⟩ := hmem
  have hsol1 : IsGlobalForwardODESol V W (γ₂ 0) (fun t ↦ γ₁ (t + t₀)) := by
    refine ⟨by simpa using ht₀, fun t _ ↦ h₁_W (mem_range_self _), fun t _ ↦ ?_⟩
    have hd := (h₁.2.2.1 (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀)
    rw [one_smul] at hd
    exact hd.hasDerivWithinAt
  have hsol2 : IsGlobalForwardODESol V W (γ₂ 0) γ₂ :=
    ⟨rfl, fun t _ ↦ h₂_W (mem_range_self _), fun t _ ↦ (h₂.2.2.1 t).hasDerivWithinAt⟩
  have heq_Ici : ∀ t : ℝ, 0 ≤ t → γ₁ (t + t₀) = γ₂ t :=
    fun t ht ↦ eqOn_Ici_of_locallyLipschitzOn hV hsol1 hsol2 ht
  have hT_eq : T₁ = T₂ := by
    rcases lt_trichotomy T₁ T₂ with hlt | heq | hgt
    · exfalso
      have hγ2 : γ₂ T₁ = γ₂ 0 := by
        rw [← heq_Ici T₁ h₁.1.le, add_comm, h₁.2.1 t₀, ht₀]
      exact h₂_min T₁ ⟨h₁.1, hlt⟩ hγ2
    · exact heq
    · exfalso
      obtain ⟨n, hn⟩ := exists_nat_gt (t₀ / T₁)
      have hnT : t₀ < (n : ℝ) * T₁ := (div_lt_iff₀ h₁.1).mp hn
      let s : ℝ := (n : ℝ) * T₁ - t₀
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hsT2 : 0 ≤ s + T₂ := by linarith [h₂.1]
      have hγ1 : γ₁ T₂ = γ₁ 0 := by
        calc γ₁ T₂ = γ₁ (T₂ + (n : ℝ) * T₁) := ((h₁.2.1.nat_mul n) T₂).symm
          _ = γ₁ ((s + T₂) + t₀) := by congr 1; dsimp [s]; ring
          _ = γ₂ (s + T₂) := heq_Ici (s + T₂) hsT2
          _ = γ₂ s := h₂.2.1 s
          _ = γ₁ (s + t₀) := (heq_Ici s hs0).symm
          _ = γ₁ ((n : ℝ) * T₁) := by congr 1; dsimp [s]; ring
          _ = γ₁ 0 := h₁.2.1.nat_mul_eq n
      exact h₁_min T₂ ⟨h₂.1, hgt⟩ hγ1
  refine ⟨hT_eq, t₀, fun t ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / T₂)
  have hnt : 0 ≤ t + (n : ℝ) * T₂ := by
    have : -t < (n : ℝ) * T₂ := (div_lt_iff₀ h₂.1).mp hn
    linarith
  calc γ₁ (t + t₀) = γ₁ ((t + t₀) + (n : ℝ) * T₁) := ((h₁.2.1.nat_mul n) (t + t₀)).symm
    _ = γ₁ ((t + (n : ℝ) * T₂) + t₀) := by rw [hT_eq]; congr 1; ring
    _ = γ₂ (t + (n : ℝ) * T₂) := heq_Ici (t + (n : ℝ) * T₂) hnt
    _ = γ₂ t := (h₂.2.1.nat_mul n) t

end PeriodicShift

end PaperLib.ODE
