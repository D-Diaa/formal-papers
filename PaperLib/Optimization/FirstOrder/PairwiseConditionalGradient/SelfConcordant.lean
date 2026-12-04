/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Domain-Open Self-Concordant Functions and Logarithmically Homogeneous Barriers

Domain-restricted self-concordant functions, logarithmically homogeneous self-concordant barriers
(LHSCBs) on proper cones, and weighted logarithmic orthant barriers with exact parameter and
boundary sharpness under standard Lean axioms:

1. **Domain-open self-concordant functions**: `PaperLib.Optimization.IsSelfConcordantOn` and
   `PaperLib.Optimization.IsStandardSelfConcordantOn`, second-derivative bridges, parameter
   monotonicity, positive rescaling, binary and finite-sum closure, weighted sums with
   `w i = 0 ∨ 1 ≤ w i`, and affine pullbacks with linear perturbations.
2. **Logarithmically homogeneous self-concordant barriers**:
   `PaperLib.Optimization.IsParamLogHomogeneousBarrier` and
   `PaperLib.Optimization.IsLogHomogeneousBarrier` on `ProperCone ℝ E`, frontier characterization
   `frontier (K : Set E) = (K : Set E) \ interior K`, and positive rescaling.
3. **Weighted logarithmic orthant barrier & sharpness**: `PaperLib.Optimization.weightedLogBarrier`
   on `EuclideanSpace ℝ ι`, explicit first/second/third Fréchet derivatives and gradient on
   `interior (ProperCone.nonnegOrthant ι)`, parameterized and unit-normalized LHSCB theorems,
   bounded-domain Hessian coercivity, and sharpness counterexamples for `0 < w i₀ < 1` and
   `w i₀ = 0`.

## Main definitions

- `PaperLib.Optimization.IsSelfConcordantOn`,
  `PaperLib.Optimization.IsStandardSelfConcordantOn`,
  `PaperLib.Optimization.IsParamLogHomogeneousBarrier`,
  `PaperLib.Optimization.IsLogHomogeneousBarrier`,
  `PaperLib.Optimization.weightedLogBarrier`.

## Main results

- `PaperLib.Optimization.iteratedFDeriv_two_eq_fderiv_fderiv`,
  `PaperLib.Optimization.IsSelfConcordantOn.mono`,
  `PaperLib.Optimization.IsSelfConcordantOn.const_mul`,
  `PaperLib.Optimization.IsStandardSelfConcordantOn.add`,
  `PaperLib.Optimization.IsStandardSelfConcordantOn.sum`,
  `PaperLib.Optimization.IsStandardSelfConcordantOn.weighted_sum`,
  `PaperLib.Optimization.IsSelfConcordantOn.comp_affine`,
  `PaperLib.Optimization.IsSelfConcordantOn.comp_continuousLinearMap_add_inner`.
- `PaperLib.Optimization.frontier_properCone_eq_diff_interior`,
  `PaperLib.Optimization.mem_frontier_properCone_iff`,
  `PaperLib.Optimization.IsParamLogHomogeneousBarrier.const_mul`.
- `PaperLib.Optimization.hasFDerivAt_weightedLogBarrier`,
  `PaperLib.Optimization.gradient_weightedLogBarrier`,
  `PaperLib.Optimization.iteratedFDeriv_two_weightedLogBarrier`,
  `PaperLib.Optimization.iteratedFDeriv_three_weightedLogBarrier`,
  `PaperLib.Optimization.hessian_coercive_weightedLogBarrier`,
  `PaperLib.Optimization.isParamLogHomogeneousBarrier_weightedLogBarrier`,
  `PaperLib.Optimization.isLogHomogeneousBarrier_weightedLogBarrier`,
  `PaperLib.Optimization.not_isStandardSelfConcordantOn_weightedLogBarrier_of_lt_one`,
  `PaperLib.Optimization.not_tendsto_weightedLogBarrier_atTop_of_exists_zero`,
  `PaperLib.Optimization.weightedLogBarrier_fin_two_one_zero_sharpness`.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boyd_vandenberghe2004] (2004),
  Cambridge University Press, DOI `10.1017/cbo9780511804441`.
* [R. T. Rockafellar, *Convex Analysis*][rockafellar1970] (1970), Princeton University Press,
  DOI `10.1515/9781400873173`.
* [Y. Nesterov, *Lectures on Convex Optimization*][nesterov2018] (2018), Springer,
  DOI `10.1007/978-3-319-91578-4`.
* [Y. E. Nesterov and M. J. Todd, *On the Riemannian geometry defined by self-concordant barriers
  and interior-point methods*][nesterov_todd2002], Found. Comput. Math. **2** (2002), no. 4,
  333–361, DOI `10.1007/s102080010032`.
* [F. Bach, *Self-concordant analysis for logistic regression*][bach2010], Electron. J. Stat.
  **4** (2010), 384–414, DOI `10.1214/09-ejs521`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### 1. Domain-Open Self-Concordant Functions -/

section SelfConcordantOn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Domain-open self-concordance on `U : Set E` with parameter `M ≥ 0`: `U` is open and convex,
`g` is `C³` and convex on `U`, and `|D³g(z)[u, u, u]| ≤ 2 M (D²g(z)[u, u])^(3/2)` for all `z ∈ U`
and `u : E`. -/
def IsSelfConcordantOn (g : E → ℝ) (U : Set E) (M : ℝ) : Prop :=
  0 ≤ M ∧ IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 3 g U ∧ ConvexOn ℝ U g ∧
    ∀ z ∈ U, ∀ u : E,
      |iteratedFDeriv ℝ 3 g z ![u, u, u]| ≤
        2 * M * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `PaperLib.Optimization.IsSelfConcordantOn`. -/
theorem isSelfConcordantOn_def (g : E → ℝ) (U : Set E) (M : ℝ) :
    IsSelfConcordantOn g U M =
      (0 ≤ M ∧ IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 3 g U ∧ ConvexOn ℝ U g ∧
        ∀ z ∈ U, ∀ u : E,
          |iteratedFDeriv ℝ 3 g z ![u, u, u]| ≤
            2 * M * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsSelfConcordantOn`. -/
@[grind =]
theorem isSelfConcordantOn_iff {g : E → ℝ} {U : Set E} {M : ℝ} :
    IsSelfConcordantOn g U M ↔
      0 ≤ M ∧ IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 3 g U ∧ ConvexOn ℝ U g ∧
        ∀ z ∈ U, ∀ u : E,
          |iteratedFDeriv ℝ 3 g z ![u, u, u]| ≤
            2 * M * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2) := .rfl

/-- Standard (unit-parameter, `M = 1`) domain-open self-concordance on `U : Set E`:
`|D³g(z)[u, u, u]| ≤ 2 (D²g(z)[u, u])^(3/2)` for all `z ∈ U` and `u : E`. -/
def IsStandardSelfConcordantOn (g : E → ℝ) (U : Set E) : Prop :=
  IsSelfConcordantOn g U 1

/-- Definitional unfolding of `PaperLib.Optimization.IsStandardSelfConcordantOn`. -/
theorem isStandardSelfConcordantOn_def (g : E → ℝ) (U : Set E) :
    IsStandardSelfConcordantOn g U = IsSelfConcordantOn g U 1 := by rfl

/-- Characterization of `PaperLib.Optimization.IsStandardSelfConcordantOn`. -/
@[simp, grind =]
theorem isStandardSelfConcordantOn_iff {g : E → ℝ} {U : Set E} :
    IsStandardSelfConcordantOn g U ↔ IsSelfConcordantOn g U 1 := .rfl

/-- Nonnegativity of the parameter `M` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.nonneg {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) : 0 ≤ M := hg.1

/-- Openness of the domain `U` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.isOpen {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) : IsOpen U := hg.2.1

/-- Convexity of the domain `U` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.convex_domain {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) : Convex ℝ U := hg.2.2.1

/-- `C³` regularity of `g` on `U` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.contDiffOn {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) : ContDiffOn ℝ 3 g U := hg.2.2.2.1

/-- Convexity of `g` on `U` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.convexOn {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) : ConvexOn ℝ U g := hg.2.2.2.2.1

/-- Third-derivative self-concordance bound on `U` for `IsSelfConcordantOn`. -/
theorem IsSelfConcordantOn.bound {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) {z : E} (hz : z ∈ U) (u : E) :
    |iteratedFDeriv ℝ 3 g z ![u, u, u]| ≤
      2 * M * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2) :=
  hg.2.2.2.2.2 z hz u

/-- Restriction of `IsSelfConcordantOn` to an open convex subset `V ⊆ U`. -/
theorem IsSelfConcordantOn.subset_open_convex {g : E → ℝ} {U V : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) (hVU : V ⊆ U) (hV_open : IsOpen V) (hV_conv : Convex ℝ V) :
    IsSelfConcordantOn g V M :=
  ⟨hg.nonneg, hV_open, hV_conv, hg.contDiffOn.mono hVU, hg.convexOn.subset hVU hV_conv,
    fun _ hz u ↦ hg.bound (hVU hz) u⟩

/-- Bridge between `iteratedFDeriv ℝ 2 g z ![u, v]` and the nested Fréchet derivative
`fderiv ℝ (fderiv ℝ g) z u v`. -/
theorem iteratedFDeriv_two_eq_fderiv_fderiv (g : E → ℝ) (z u v : E) :
    iteratedFDeriv ℝ 2 g z ![u, v] = fderiv ℝ (fderiv ℝ g) z u v :=
  iteratedFDeriv_two_apply g z ![u, v]

/-- On an open set `U` where `g` is `C³`, `iteratedFDeriv ℝ 2 g z ![u, v]` equals the second
directional derivative `fderiv ℝ (fun y ↦ fderiv ℝ g y v) z u`. -/
theorem iteratedFDeriv_two_eq_directional_fderiv {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 3 g U) {z : E} (hz : z ∈ U) (u v : E) :
    iteratedFDeriv ℝ 2 g z ![u, v] = fderiv ℝ (fun y ↦ fderiv ℝ g y v) z u := by
  have hcd : ContDiffAt ℝ 3 g z := hg.contDiffAt (hU.mem_nhds hz)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hcd.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd1.hasFDerivAt
  rw [iteratedFDeriv_two_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  rfl

/-- Nonnegativity of `iteratedFDeriv ℝ 2 g z ![u, u]` on an open set `U` where `g` is `C²` and
convex. -/
theorem iteratedFDeriv_two_diag_nonneg {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg2 : ContDiffOn ℝ 2 g U) (hconv : ConvexOn ℝ U g) {z : E} (hz : z ∈ U) (u : E) :
    0 ≤ iteratedFDeriv ℝ 2 g z ![u, u] := by
  let γ : ℝ → E := fun t ↦ z + t • u
  let D : Set ℝ := γ ⁻¹' U
  have hD_open : IsOpen D := hU.preimage (by fun_prop)
  have h0D : (0 : ℝ) ∈ D := by simpa [D, γ] using hz
  have hD_conv : Convex ℝ D := by
    have hline : D = AffineMap.lineMap z (z + u) ⁻¹' U := by
      ext t
      simp only [D, γ, Set.mem_preimage, AffineMap.lineMap_apply_module]
      exact iff_of_eq (congrArg (· ∈ U) (by module))
    rw [hline]
    exact hconv.1.affine_preimage _
  have hφ_conv : ConvexOn ℝ D (g ∘ γ) := by
    refine ⟨hD_conv, fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hseg : γ (a * s + b * t) = a • γ s + b • γ t := by
      calc z + (a * s + b * t) • u
          = (a + b) • z + (a * s + b * t) • u := by rw [hab, one_smul]
        _ = a • (z + s • u) + b • (z + t • u) := by module
    simpa only [Function.comp_apply, smul_eq_mul, hseg] using hconv.2 hs ht ha hb hab
  have hd1 : ∀ t ∈ D, HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) u) t := fun t ht ↦ by
    have hg_diff : DifferentiableAt ℝ g (γ t) :=
      (hg2.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    have hγ_d : HasDerivAt γ u t := by simpa [γ] using ((hasDerivAt_id t).smul_const u).const_add z
    simpa only [Function.comp_def] using hg_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
  have hd2 : ∀ t ∈ D, HasDerivAt (fun s ↦ fderiv ℝ g (γ s) u)
      (fderiv ℝ (fderiv ℝ g) (γ t) u u) t := fun t ht ↦ by
    have hgf_diff : DifferentiableAt ℝ (fderiv ℝ g) (γ t) :=
      ((hg2.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    have hγ_d : HasDerivAt γ u t := by simpa [γ] using ((hasDerivAt_id t).smul_const u).const_add z
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t
      (hgf_diff.hasFDerivAt.comp_hasDerivAt t hγ_d)
    simpa [Function.comp_def] using hcomp
  have hmono : MonotoneOn (deriv (g ∘ γ)) D :=
    hφ_conv.monotoneOn_deriv fun t ht ↦ (hd1 t ht).differentiableAt
  have hev : deriv (g ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ g (γ s) u := by
    filter_upwards [hD_open.mem_nhds h0D] with s hs using (hd1 s hs).deriv
  have hd2_0 : HasDerivAt (deriv (g ∘ γ)) (fderiv ℝ (fderiv ℝ g) z u u) 0 := by
    have h := (hd2 0 h0D).congr_of_eventuallyEq hev
    simpa [γ] using h
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ t⁻¹ • (deriv (g ∘ γ) (0 + t) - deriv (g ∘ γ) 0) := by
    filter_upwards [nhdsWithin_le_nhds (hD_open.mem_nhds h0D), self_mem_nhdsWithin]
      with t ht (htpos : 0 < t)
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htpos.le) (sub_nonneg.mpr (hmono h0D ht htpos.le))
  rw [iteratedFDeriv_two_apply]
  exact ge_of_tendsto hd2_0.tendsto_slope_zero_right hslope

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.sqrt_eq_rpow]
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hpos]
    norm_num

private lemma rpow_three_div_two_add_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) ≤ (a + b) ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_div_two_eq_mul_sqrt ha, rpow_three_div_two_eq_mul_sqrt hb,
    rpow_three_div_two_eq_mul_sqrt (add_nonneg ha hb)]
  have h₁ : Real.sqrt a ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have h₂ : Real.sqrt b ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  calc a * Real.sqrt a + b * Real.sqrt b
      ≤ a * Real.sqrt (a + b) + b * Real.sqrt (a + b) := by gcongr
    _ = (a + b) * Real.sqrt (a + b) := by ring

/-- Monotonicity of `IsSelfConcordantOn` in the self-concordance parameter `M`. -/
theorem IsSelfConcordantOn.mono {g : E → ℝ} {U : Set E} {M₁ M₂ : ℝ}
    (hg : IsSelfConcordantOn g U M₁) (hM : M₁ ≤ M₂) : IsSelfConcordantOn g U M₂ := by
  refine ⟨hg.nonneg.trans hM, hg.isOpen, hg.convex_domain, hg.contDiffOn, hg.convexOn,
    fun z hz u ↦ (hg.bound hz u).trans ?_⟩
  have hq : 0 ≤ iteratedFDeriv ℝ 2 g z ![u, u] :=
    iteratedFDeriv_two_diag_nonneg hg.isOpen (hg.contDiffOn.of_le (by norm_num)) hg.convexOn hz u
  have _ : 0 ≤ (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hq _
  gcongr

/-- Constant functions are `M`-self-concordant on any open convex set for any `M ≥ 0`. -/
theorem isSelfConcordantOn_const {U : Set E} {M : ℝ} (c : ℝ) (hM : 0 ≤ M) (hU : IsOpen U)
    (hconv : Convex ℝ U) : IsSelfConcordantOn (fun _ ↦ c) U M := by
  refine ⟨hM, hU, hconv, contDiffOn_const, convexOn_const c hconv, fun z _ u ↦ ?_⟩
  rw [iteratedFDeriv_const_of_ne (by decide) c, iteratedFDeriv_const_of_ne (by decide) c]
  simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]

/-- Constant functions are standard self-concordant on any open convex set. -/
theorem isStandardSelfConcordantOn_const {U : Set E} (c : ℝ) (hU : IsOpen U)
    (hconv : Convex ℝ U) : IsStandardSelfConcordantOn (fun _ ↦ c) U :=
  isSelfConcordantOn_const c zero_le_one hU hconv

/-- Positive scalar rescaling law for `IsSelfConcordantOn`: scaling `g` by `c > 0` scales the
self-concordance parameter `M` to `M / Real.sqrt c`. -/
theorem IsSelfConcordantOn.const_mul {g : E → ℝ} {U : Set E} {M c : ℝ}
    (hg : IsSelfConcordantOn g U M) (hc : 0 < c) :
    IsSelfConcordantOn (fun z ↦ c * g z) U (M / Real.sqrt c) := by
  refine ⟨div_nonneg hg.nonneg (Real.sqrt_nonneg c), hg.isOpen, hg.convex_domain,
    contDiffOn_const.mul hg.contDiffOn, hg.convexOn.smul hc.le, fun z hz u ↦ ?_⟩
  have hcd3 : ContDiffAt ℝ 3 g z := hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hz)
  have hcd2 : ContDiffAt ℝ 2 g z := hcd3.of_le (by norm_num)
  have hd3 : iteratedFDeriv ℝ 3 (fun y ↦ c * g y) z ![u, u, u] =
      c * iteratedFDeriv ℝ 3 g z ![u, u, u] := by
    simpa only [smul_eq_mul, smul_apply] using
      congrArg (fun T ↦ T ![u, u, u]) (iteratedFDeriv_const_smul_apply' (a := c) hcd3)
  have hd2 : iteratedFDeriv ℝ 2 (fun y ↦ c * g y) z ![u, u] =
      c * iteratedFDeriv ℝ 2 g z ![u, u] := by
    simpa only [smul_eq_mul, smul_apply] using
      congrArg (fun T ↦ T ![u, u]) (iteratedFDeriv_const_smul_apply' (a := c) hcd2)
  have hq : 0 ≤ iteratedFDeriv ℝ 2 g z ![u, u] :=
    iteratedFDeriv_two_diag_nonneg hg.isOpen (hg.contDiffOn.of_le (by norm_num)) hg.convexOn hz u
  rw [hd3, hd2, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le hq,
    rpow_three_div_two_eq_mul_sqrt hc.le]
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  calc c * |iteratedFDeriv ℝ 3 g z ![u, u, u]|
      ≤ c * (2 * M * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hg.bound hz u) hc.le
    _ = 2 * (M / Real.sqrt c) *
          (c * Real.sqrt c * (iteratedFDeriv ℝ 2 g z ![u, u]) ^ ((3 : ℝ) / 2)) := by
        field_simp [hsqrt_ne]

/-- Scaling a standard self-concordant function by `c ≥ 1` preserves standard self-concordance. -/
theorem IsStandardSelfConcordantOn.const_mul_of_one_le {g : E → ℝ} {U : Set E} {c : ℝ}
    (hg : IsStandardSelfConcordantOn g U) (hc : 1 ≤ c) :
    IsStandardSelfConcordantOn (fun z ↦ c * g z) U := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hsqrt : 1 ≤ Real.sqrt c := by simpa using Real.sqrt_le_sqrt hc
  exact (hg.const_mul hc_pos).mono (div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg c))

/-- Sum of an `M₁`-self-concordant function and an `M₂`-self-concordant function on `U` is
`(max M₁ M₂)`-self-concordant on `U`. -/
theorem IsSelfConcordantOn.add {g₁ g₂ : E → ℝ} {U : Set E} {M₁ M₂ : ℝ}
    (hg₁ : IsSelfConcordantOn g₁ U M₁) (hg₂ : IsSelfConcordantOn g₂ U M₂) :
    IsSelfConcordantOn (fun z ↦ g₁ z + g₂ z) U (max M₁ M₂) := by
  have hM : 0 ≤ max M₁ M₂ := hg₁.nonneg.trans (le_max_left M₁ M₂)
  refine ⟨hM, hg₁.isOpen, hg₁.convex_domain, hg₁.contDiffOn.add hg₂.contDiffOn,
    hg₁.convexOn.add hg₂.convexOn, fun z hz u ↦ ?_⟩
  have hc₁ : ContDiffAt ℝ 3 g₁ z := hg₁.contDiffOn.contDiffAt (hg₁.isOpen.mem_nhds hz)
  have hc₂ : ContDiffAt ℝ 3 g₂ z := hg₂.contDiffOn.contDiffAt (hg₁.isOpen.mem_nhds hz)
  have hc₁₂ : ContDiffAt ℝ 2 g₁ z := hc₁.of_le (by norm_num)
  have hc₂₂ : ContDiffAt ℝ 2 g₂ z := hc₂.of_le (by norm_num)
  have hd3 : iteratedFDeriv ℝ 3 (fun y ↦ g₁ y + g₂ y) z ![u, u, u] =
      iteratedFDeriv ℝ 3 g₁ z ![u, u, u] + iteratedFDeriv ℝ 3 g₂ z ![u, u, u] := by
    change iteratedFDeriv ℝ 3 (g₁ + g₂) z ![u, u, u] = _
    rw [iteratedFDeriv_add_apply hc₁ hc₂, add_apply]
  have hd2 : iteratedFDeriv ℝ 2 (fun y ↦ g₁ y + g₂ y) z ![u, u] =
      iteratedFDeriv ℝ 2 g₁ z ![u, u] + iteratedFDeriv ℝ 2 g₂ z ![u, u] := by
    change iteratedFDeriv ℝ 2 (g₁ + g₂) z ![u, u] = _
    rw [iteratedFDeriv_add_apply hc₁₂ hc₂₂, add_apply]
  have hq₁ : 0 ≤ iteratedFDeriv ℝ 2 g₁ z ![u, u] :=
    iteratedFDeriv_two_diag_nonneg hg₁.isOpen (hg₁.contDiffOn.of_le (by norm_num))
      hg₁.convexOn hz u
  have hq₂ : 0 ≤ iteratedFDeriv ℝ 2 g₂ z ![u, u] :=
    iteratedFDeriv_two_diag_nonneg hg₂.isOpen (hg₂.contDiffOn.of_le (by norm_num))
      hg₂.convexOn hz u
  have hb₁ := (hg₁.mono (le_max_left M₁ M₂)).bound hz u
  have hb₂ := (hg₂.mono (le_max_right M₁ M₂)).bound hz u
  rw [hd3, hd2]
  calc |iteratedFDeriv ℝ 3 g₁ z ![u, u, u] + iteratedFDeriv ℝ 3 g₂ z ![u, u, u]|
      ≤ |iteratedFDeriv ℝ 3 g₁ z ![u, u, u]| + |iteratedFDeriv ℝ 3 g₂ z ![u, u, u]| :=
        abs_add_le _ _
    _ ≤ 2 * max M₁ M₂ * (iteratedFDeriv ℝ 2 g₁ z ![u, u]) ^ ((3 : ℝ) / 2) +
          2 * max M₁ M₂ * (iteratedFDeriv ℝ 2 g₂ z ![u, u]) ^ ((3 : ℝ) / 2) :=
        add_le_add hb₁ hb₂
    _ = 2 * max M₁ M₂ *
          ((iteratedFDeriv ℝ 2 g₁ z ![u, u]) ^ ((3 : ℝ) / 2) +
            (iteratedFDeriv ℝ 2 g₂ z ![u, u]) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ 2 * max M₁ M₂ *
          (iteratedFDeriv ℝ 2 g₁ z ![u, u] +
            iteratedFDeriv ℝ 2 g₂ z ![u, u]) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (rpow_three_div_two_add_ge hq₁ hq₂) (by positivity)

/-- Addition of two standard self-concordant functions on `U` preserves standard
self-concordance. -/
theorem IsStandardSelfConcordantOn.add {g₁ g₂ : E → ℝ} {U : Set E}
    (hg₁ : IsStandardSelfConcordantOn g₁ U) (hg₂ : IsStandardSelfConcordantOn g₂ U) :
    IsStandardSelfConcordantOn (fun z ↦ g₁ z + g₂ z) U := by
  simpa [IsStandardSelfConcordantOn] using IsSelfConcordantOn.add hg₁ hg₂

/-- Finite sum of standard self-concordant functions on an open convex set `U` is standard
self-concordant on `U`. -/
theorem IsStandardSelfConcordantOn.sum {ι : Type*} {G : ι → E → ℝ} {s : Finset ι} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hG : ∀ i ∈ s, IsStandardSelfConcordantOn (G i) U) :
    IsStandardSelfConcordantOn (fun z ↦ ∑ i ∈ s, G i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isStandardSelfConcordantOn_const 0 hU hconv
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hG a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))

/-- Weighted finite sum of standard self-concordant functions with weights satisfying
`w i = 0 ∨ 1 ≤ w i` is standard self-concordant on `U`. -/
theorem IsStandardSelfConcordantOn.weighted_sum {ι : Type*} {G : ι → E → ℝ} {w : ι → ℝ}
    {s : Finset ι} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hG : ∀ i ∈ s, IsStandardSelfConcordantOn (G i) U)
    (hw : ∀ i ∈ s, w i = 0 ∨ 1 ≤ w i) :
    IsStandardSelfConcordantOn (fun z ↦ ∑ i ∈ s, w i * G i z) U := by
  refine IsStandardSelfConcordantOn.sum hU hconv fun i hi ↦ ?_
  rcases hw i hi with h0 | h1
  · simpa [h0] using isStandardSelfConcordantOn_const 0 hU hconv
  · exact (hG i hi).const_mul_of_one_le h1

private lemma iteratedFDeriv_clm_eq_zero_of_two_le (L : F →L[ℝ] ℝ) (x : F) {n : ℕ}
    (hn : 2 ≤ n) : iteratedFDeriv ℝ n L x = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : m ≠ 0 := by omega
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    have hfd : (fun y : F ↦ fderiv ℝ L y) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hfd, iteratedFDeriv_const_of_ne hm L]
    simp

/-- Adding a continuous linear functional `L : E →L[ℝ] ℝ` preserves `IsSelfConcordantOn` with the
same parameter `M`. -/
theorem IsSelfConcordantOn.add_clm {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) (L : E →L[ℝ] ℝ) :
    IsSelfConcordantOn (fun z ↦ g z + L z) U M := by
  have hL_conv : ConvexOn ℝ U L := LinearMap.convexOn L.toLinearMap hg.convex_domain
  refine ⟨hg.nonneg, hg.isOpen, hg.convex_domain, hg.contDiffOn.add L.contDiff.contDiffOn,
    hg.convexOn.add hL_conv, fun z hz u ↦ ?_⟩
  have hc : ContDiffAt ℝ 3 g z := hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hz)
  have hd3 : iteratedFDeriv ℝ 3 (fun y ↦ g y + L y) z = iteratedFDeriv ℝ 3 g z := by
    rw [show (fun y ↦ g y + L y) = g + ⇑L from rfl,
      iteratedFDeriv_add_apply hc L.contDiff.contDiffAt,
      iteratedFDeriv_clm_eq_zero_of_two_le L z (by decide), add_zero]
  have hd2 : iteratedFDeriv ℝ 2 (fun y ↦ g y + L y) z = iteratedFDeriv ℝ 2 g z := by
    rw [show (fun y ↦ g y + L y) = g + ⇑L from rfl,
      iteratedFDeriv_add_apply (hc.of_le (by norm_num)) L.contDiff.contDiffAt,
      iteratedFDeriv_clm_eq_zero_of_two_le L z (by decide), add_zero]
  rw [hd3, hd2]
  exact hg.bound hz u

/-- Adding an inner-product linear term `z ↦ ⟪b, z⟫_ℝ` preserves `IsSelfConcordantOn` with the
same parameter `M`. -/
theorem IsSelfConcordantOn.add_inner {g : E → ℝ} {U : Set E} {M : ℝ}
    (hg : IsSelfConcordantOn g U M) (b : E) :
    IsSelfConcordantOn (fun z ↦ g z + ⟪b, z⟫_ℝ) U M :=
  hg.add_clm (innerSL ℝ b)

/-- Precomposing with a continuous linear map `A : F →L[ℝ] E` preserves `IsSelfConcordantOn` on
`A ⁻¹' U` with the same parameter `M`. -/
theorem IsSelfConcordantOn.comp_continuousLinearMap {h : E → ℝ} {U : Set E} {M : ℝ}
    (hh : IsSelfConcordantOn h U M) (A : F →L[ℝ] E) :
    IsSelfConcordantOn (fun x ↦ h (A x)) (A ⁻¹' U) M := by
  have hpre_open : IsOpen (A ⁻¹' U) := hh.isOpen.preimage A.continuous
  have hpre_conv : Convex ℝ (A ⁻¹' U) := hh.convex_domain.linear_preimage A.toLinearMap
  refine ⟨hh.nonneg, hpre_open, hpre_conv, hh.contDiffOn.comp_continuousLinearMap A,
    hh.convexOn.comp_linearMap A.toLinearMap, fun x hx u ↦ ?_⟩
  have hcomp_eq : ∀ (i : ℕ), i ≤ 3 →
      iteratedFDeriv ℝ i (h ∘ A) x =
        (iteratedFDeriv ℝ i h (A x)).compContinuousLinearMap (fun _ ↦ A) := fun i hi ↦ by
    rw [← iteratedFDerivWithin_of_isOpen i hpre_open hx,
      A.iteratedFDerivWithin_comp_right hh.contDiffOn hh.isOpen.uniqueDiffOn
        hpre_open.uniqueDiffOn hx (by exact_mod_cast hi),
      iteratedFDerivWithin_of_isOpen i hh.isOpen hx]
  have hd3 : iteratedFDeriv ℝ 3 (fun y ↦ h (A y)) x ![u, u, u] =
      iteratedFDeriv ℝ 3 h (A x) ![A u, A u, A u] := by
    change iteratedFDeriv ℝ 3 (h ∘ A) x ![u, u, u] = _
    rw [hcomp_eq 3 le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; ext j; fin_cases j <;> rfl
  have hd2 : iteratedFDeriv ℝ 2 (fun y ↦ h (A y)) x ![u, u] =
      iteratedFDeriv ℝ 2 h (A x) ![A u, A u] := by
    change iteratedFDeriv ℝ 2 (h ∘ A) x ![u, u] = _
    rw [hcomp_eq 2 (by decide), ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; ext j; fin_cases j <;> rfl
  rw [hd3, hd2]
  exact hh.bound hx (A u)

/-- Affine pullback `x ↦ h (A x + c)` preserves `IsSelfConcordantOn` on `(fun x ↦ A x + c) ⁻¹' U`
with the same parameter `M`. -/
theorem IsSelfConcordantOn.comp_affine {h : E → ℝ} {U : Set E} {M : ℝ}
    (hh : IsSelfConcordantOn h U M) (A : F →L[ℝ] E) (c : E) :
    IsSelfConcordantOn (fun x ↦ h (A x + c)) ((fun x ↦ A x + c) ⁻¹' U) M := by
  let V : Set E := (fun z ↦ z + c) ⁻¹' U
  have hV_open : IsOpen V := hh.isOpen.preimage (continuous_id.add continuous_const)
  have hV_conv : Convex ℝ V := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change (a • z₁ + b • z₂) + c ∈ U
    have hshift : (a • z₁ + b • z₂) + c = a • (z₁ + c) + b • (z₂ + c) := by
      calc (a • z₁ + b • z₂) + c
          = (a • z₁ + b • z₂) + (a + b) • c := by rw [hab, one_smul]
        _ = a • (z₁ + c) + b • (z₂ + c) := by module
    rw [hshift]
    exact hh.convex_domain hz₁ hz₂ ha hb hab
  have hshift_sc : IsSelfConcordantOn (fun z ↦ h (z + c)) V M := by
    refine ⟨hh.nonneg, hV_open, hV_conv,
      hh.contDiffOn.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz ↦ hz), ?_, fun z hz u ↦ ?_⟩
    · refine ⟨hV_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
      have hshift : (a • z₁ + b • z₂) + c = a • (z₁ + c) + b • (z₂ + c) := by
        calc (a • z₁ + b • z₂) + c
            = (a • z₁ + b • z₂) + (a + b) • c := by rw [hab, one_smul]
          _ = a • (z₁ + c) + b • (z₂ + c) := by module
      simpa only [hshift] using hh.convexOn.2 hz₁ hz₂ ha hb hab
    · rw [iteratedFDeriv_comp_add_right 3 c z, iteratedFDeriv_comp_add_right 2 c z]
      exact hh.bound hz u
  exact hshift_sc.comp_continuousLinearMap A

/-- Composite linear pullback plus inner-product objective `x ↦ h (A x) + ⟪b, x⟫_ℝ` is
`M`-self-concordant on `A ⁻¹' U` whenever `h` is `M`-self-concordant on `U`. -/
theorem IsSelfConcordantOn.comp_continuousLinearMap_add_inner {h : E → ℝ} {U : Set E} {M : ℝ}
    (hh : IsSelfConcordantOn h U M) (A : F →L[ℝ] E) (b : F) :
    IsSelfConcordantOn (fun x ↦ h (A x) + ⟪b, x⟫_ℝ) (A ⁻¹' U) M :=
  (hh.comp_continuousLinearMap A).add_inner b

/-- Affine pullback plus inner-product objective `x ↦ h (A x + c) + ⟪b, x⟫_ℝ` is
`M`-self-concordant on `(fun x ↦ A x + c) ⁻¹' U` whenever `h` is `M`-self-concordant on `U`. -/
theorem IsSelfConcordantOn.comp_affine_add_inner {h : E → ℝ} {U : Set E} {M : ℝ}
    (hh : IsSelfConcordantOn h U M) (A : F →L[ℝ] E) (c : E) (b : F) :
    IsSelfConcordantOn (fun x ↦ h (A x + c) + ⟪b, x⟫_ℝ) ((fun x ↦ A x + c) ⁻¹' U) M :=
  (hh.comp_affine A c).add_inner b

/-- Composite linear pullback plus inner-product objective `x ↦ h (A x) + ⟪b, x⟫_ℝ` preserves
standard self-concordance on `A ⁻¹' U`. -/
theorem IsStandardSelfConcordantOn.comp_continuousLinearMap_add_inner {h : E → ℝ} {U : Set E}
    (hh : IsStandardSelfConcordantOn h U) (A : F →L[ℝ] E) (b : F) :
    IsStandardSelfConcordantOn (fun x ↦ h (A x) + ⟪b, x⟫_ℝ) (A ⁻¹' U) :=
  IsSelfConcordantOn.comp_continuousLinearMap_add_inner hh A b

end SelfConcordantOn

/-! ### 2. Logarithmically Homogeneous Self-Concordant Barriers -/

section LogHomogeneousBarrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Because a proper cone `K` is closed, its topological frontier equals
`(K : Set E) \ interior (K : Set E)`. -/
theorem frontier_properCone_eq_diff_interior (K : ProperCone ℝ E) :
    frontier (K : Set E) = (K : Set E) \ interior (K : Set E) :=
  K.isClosed.frontier_eq

/-- Membership in `frontier (K : Set E)` is equivalent to `z ∈ K ∧ z ∉ interior (K : Set E)`. -/
theorem mem_frontier_properCone_iff {K : ProperCone ℝ E} {z : E} :
    z ∈ frontier (K : Set E) ↔ z ∈ K ∧ z ∉ interior (K : Set E) := by
  rw [frontier_properCone_eq_diff_interior, Set.mem_sdiff, SetLike.mem_coe]

/-- When `K` has nonempty interior (`K.IsSolid`), the frontier of `interior (K : Set E)` coincides
with `frontier (K : Set E) = (K : Set E) \ interior (K : Set E)`. -/
theorem frontier_interior_properCone_eq_diff_interior {K : ProperCone ℝ E}
    (hK : (interior (K : Set E)).Nonempty) :
    frontier (interior (K : Set E)) = (K : Set E) \ interior (K : Set E) := by
  have hconv : Convex ℝ (K : Set E) := K.convex
  rw [frontier, hconv.closure_interior_eq_closure_of_nonempty_interior hK,
    K.isClosed.closure_eq, interior_interior]

/-- Parameterized `(θ, M)`-logarithmically homogeneous self-concordant barrier on a proper cone
`K`: `0 ≤ θ`, `g` is `M`-self-concordant on `interior (K : Set E)`, `g` blows up to `+∞` along
every interior sequence converging to `frontier (K : Set E)`, and
`g (α • z) = g z - θ * Real.log α` for all `z ∈ interior (K : Set E)` and `0 < α`. -/
def IsParamLogHomogeneousBarrier (g : E → ℝ) (K : ProperCone ℝ E) (θ M : ℝ) : Prop :=
  0 ≤ θ ∧ IsSelfConcordantOn g (interior (K : Set E)) M ∧
    (∀ zBar ∈ frontier (K : Set E), ∀ seq : ℕ → E,
      (∀ k, seq k ∈ interior (K : Set E)) →
        Tendsto seq atTop (𝓝 zBar) → Tendsto (g ∘ seq) atTop atTop) ∧
    ∀ z ∈ interior (K : Set E), ∀ α : ℝ, 0 < α → g (α • z) = g z - θ * Real.log α

/-- Definitional unfolding of `PaperLib.Optimization.IsParamLogHomogeneousBarrier`. -/
theorem isParamLogHomogeneousBarrier_def (g : E → ℝ) (K : ProperCone ℝ E) (θ M : ℝ) :
    IsParamLogHomogeneousBarrier g K θ M =
      (0 ≤ θ ∧ IsSelfConcordantOn g (interior (K : Set E)) M ∧
        (∀ zBar ∈ frontier (K : Set E), ∀ seq : ℕ → E,
          (∀ k, seq k ∈ interior (K : Set E)) →
            Tendsto seq atTop (𝓝 zBar) → Tendsto (g ∘ seq) atTop atTop) ∧
        ∀ z ∈ interior (K : Set E), ∀ α : ℝ, 0 < α → g (α • z) = g z - θ * Real.log α) := by rfl

/-- Characterization of `PaperLib.Optimization.IsParamLogHomogeneousBarrier`. -/
@[grind =]
theorem isParamLogHomogeneousBarrier_iff {g : E → ℝ} {K : ProperCone ℝ E} {θ M : ℝ} :
    IsParamLogHomogeneousBarrier g K θ M ↔
      0 ≤ θ ∧ IsSelfConcordantOn g (interior (K : Set E)) M ∧
        (∀ zBar ∈ frontier (K : Set E), ∀ seq : ℕ → E,
          (∀ k, seq k ∈ interior (K : Set E)) →
            Tendsto seq atTop (𝓝 zBar) → Tendsto (g ∘ seq) atTop atTop) ∧
        ∀ z ∈ interior (K : Set E), ∀ α : ℝ, 0 < α → g (α • z) = g z - θ * Real.log α := .rfl

/-- Unit-normalized (`M = 1`) `θ`-logarithmically homogeneous self-concordant barrier (LHSCB) on
`K : ProperCone ℝ E`. -/
def IsLogHomogeneousBarrier (g : E → ℝ) (K : ProperCone ℝ E) (θ : ℝ) : Prop :=
  IsParamLogHomogeneousBarrier g K θ 1

/-- Definitional unfolding of `PaperLib.Optimization.IsLogHomogeneousBarrier`. -/
theorem isLogHomogeneousBarrier_def (g : E → ℝ) (K : ProperCone ℝ E) (θ : ℝ) :
    IsLogHomogeneousBarrier g K θ = IsParamLogHomogeneousBarrier g K θ 1 := by rfl

/-- Characterization of `PaperLib.Optimization.IsLogHomogeneousBarrier`. -/
@[simp, grind =]
theorem isLogHomogeneousBarrier_iff {g : E → ℝ} {K : ProperCone ℝ E} {θ : ℝ} :
    IsLogHomogeneousBarrier g K θ ↔ IsParamLogHomogeneousBarrier g K θ 1 := .rfl

/-- Equivalent characterization of `IsParamLogHomogeneousBarrier` writing boundary points via
`(K : Set E) \ interior (K : Set E)`. -/
theorem isParamLogHomogeneousBarrier_iff_diff_interior {g : E → ℝ} {K : ProperCone ℝ E}
    {θ M : ℝ} :
    IsParamLogHomogeneousBarrier g K θ M ↔
      0 ≤ θ ∧ IsSelfConcordantOn g (interior (K : Set E)) M ∧
        (∀ zBar ∈ (K : Set E) \ interior (K : Set E), ∀ seq : ℕ → E,
          (∀ k, seq k ∈ interior (K : Set E)) →
            Tendsto seq atTop (𝓝 zBar) → Tendsto (g ∘ seq) atTop atTop) ∧
        ∀ z ∈ interior (K : Set E), ∀ α : ℝ, 0 < α → g (α • z) = g z - θ * Real.log α := by
  rw [isParamLogHomogeneousBarrier_iff, frontier_properCone_eq_diff_interior]

/-- Nonnegativity of the barrier parameter `θ`. -/
theorem IsParamLogHomogeneousBarrier.nonneg_theta {g : E → ℝ} {K : ProperCone ℝ E} {θ M : ℝ}
    (hg : IsParamLogHomogeneousBarrier g K θ M) : 0 ≤ θ := hg.1

/-- Self-concordance of `g` on `interior (K : Set E)`. -/
theorem IsParamLogHomogeneousBarrier.isSelfConcordantOn {g : E → ℝ} {K : ProperCone ℝ E}
    {θ M : ℝ} (hg : IsParamLogHomogeneousBarrier g K θ M) :
    IsSelfConcordantOn g (interior (K : Set E)) M := hg.2.1

/-- Boundary blow-up of `g` along interior sequences converging to `frontier (K : Set E)`. -/
theorem IsParamLogHomogeneousBarrier.tendsto_atTop_of_mem_frontier {g : E → ℝ}
    {K : ProperCone ℝ E} {θ M : ℝ} (hg : IsParamLogHomogeneousBarrier g K θ M)
    {zBar : E} (hz : zBar ∈ frontier (K : Set E)) {seq : ℕ → E}
    (hseq : ∀ k, seq k ∈ interior (K : Set E)) (hlim : Tendsto seq atTop (𝓝 zBar)) :
    Tendsto (g ∘ seq) atTop atTop :=
  hg.2.2.1 zBar hz seq hseq hlim

/-- Logarithmic homogeneity `g (α • z) = g z - θ * Real.log α` on `interior (K : Set E)`. -/
theorem IsParamLogHomogeneousBarrier.log_homog {g : E → ℝ} {K : ProperCone ℝ E} {θ M : ℝ}
    (hg : IsParamLogHomogeneousBarrier g K θ M) {z : E} (hz : z ∈ interior (K : Set E))
    {α : ℝ} (hα : 0 < α) : g (α • z) = g z - θ * Real.log α :=
  hg.2.2.2 z hz α hα

/-- Nonnegativity of `θ` for a unit-normalized `IsLogHomogeneousBarrier`. -/
theorem IsLogHomogeneousBarrier.nonneg_theta {g : E → ℝ} {K : ProperCone ℝ E} {θ : ℝ}
    (hg : IsLogHomogeneousBarrier g K θ) : 0 ≤ θ :=
  IsParamLogHomogeneousBarrier.nonneg_theta hg

/-- Standard self-concordance of `g` on `interior (K : Set E)` for `IsLogHomogeneousBarrier`. -/
theorem IsLogHomogeneousBarrier.isStandardSelfConcordantOn {g : E → ℝ} {K : ProperCone ℝ E}
    {θ : ℝ} (hg : IsLogHomogeneousBarrier g K θ) :
    IsStandardSelfConcordantOn g (interior (K : Set E)) :=
  IsParamLogHomogeneousBarrier.isSelfConcordantOn hg

/-- Boundary blow-up for a unit-normalized `IsLogHomogeneousBarrier`. -/
theorem IsLogHomogeneousBarrier.tendsto_atTop_of_mem_frontier {g : E → ℝ}
    {K : ProperCone ℝ E} {θ : ℝ} (hg : IsLogHomogeneousBarrier g K θ)
    {zBar : E} (hz : zBar ∈ frontier (K : Set E)) {seq : ℕ → E}
    (hseq : ∀ k, seq k ∈ interior (K : Set E)) (hlim : Tendsto seq atTop (𝓝 zBar)) :
    Tendsto (g ∘ seq) atTop atTop :=
  IsParamLogHomogeneousBarrier.tendsto_atTop_of_mem_frontier hg hz hseq hlim

/-- Logarithmic homogeneity for a unit-normalized `IsLogHomogeneousBarrier`. -/
theorem IsLogHomogeneousBarrier.log_homog {g : E → ℝ} {K : ProperCone ℝ E} {θ : ℝ}
    (hg : IsLogHomogeneousBarrier g K θ) {z : E} (hz : z ∈ interior (K : Set E))
    {α : ℝ} (hα : 0 < α) : g (α • z) = g z - θ * Real.log α :=
  IsParamLogHomogeneousBarrier.log_homog hg hz hα

/-- Monotonicity of `IsParamLogHomogeneousBarrier` in `M`. -/
theorem IsParamLogHomogeneousBarrier.mono_param {g : E → ℝ} {K : ProperCone ℝ E} {θ M₁ M₂ : ℝ}
    (hg : IsParamLogHomogeneousBarrier g K θ M₁) (hM : M₁ ≤ M₂) :
    IsParamLogHomogeneousBarrier g K θ M₂ :=
  ⟨hg.nonneg_theta, hg.isSelfConcordantOn.mono hM, hg.2.2.1, hg.2.2.2⟩

/-- Rescaling a `(θ, M)`-logarithmically homogeneous barrier by `c > 0` yields a
`(c * θ, M / √c)`-logarithmically homogeneous barrier. -/
theorem IsParamLogHomogeneousBarrier.const_mul {g : E → ℝ} {K : ProperCone ℝ E} {θ M c : ℝ}
    (hg : IsParamLogHomogeneousBarrier g K θ M) (hc : 0 < c) :
    IsParamLogHomogeneousBarrier (fun z ↦ c * g z) K (c * θ) (M / Real.sqrt c) := by
  refine ⟨mul_nonneg hc.le hg.nonneg_theta, hg.isSelfConcordantOn.const_mul hc,
    fun zBar hz seq hseq hlim ↦ ?_, fun z hz α hα ↦ ?_⟩
  · exact Tendsto.const_mul_atTop hc (hg.tendsto_atTop_of_mem_frontier hz hseq hlim)
  · dsimp only
    rw [hg.log_homog hz hα]
    ring

/-- Rescaling a unit-normalized `θ`-LHSCB by `c ≥ 1` yields a `(c * θ)`-LHSCB. -/
theorem IsLogHomogeneousBarrier.const_mul_of_one_le {g : E → ℝ} {K : ProperCone ℝ E} {θ c : ℝ}
    (hg : IsLogHomogeneousBarrier g K θ) (hc : 1 ≤ c) :
    IsLogHomogeneousBarrier (fun z ↦ c * g z) K (c * θ) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hsqrt : 1 ≤ Real.sqrt c := by simpa using Real.sqrt_le_sqrt hc
  exact (IsParamLogHomogeneousBarrier.const_mul hg hc_pos).mono_param
    (div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg c))

end LogHomogeneousBarrier

/-! ### 3. Weighted Logarithmic Orthant Barrier and Sharpness -/

section WeightedLogBarrier

/-- The interior of `ProperCone.nonnegOrthant ι` equals
`{z : EuclideanSpace ℝ ι | ∀ i, 0 < z.ofLp i}`. -/
theorem interior_nonnegOrthant_eq {ι : Type*} [Finite ι] :
    interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) =
      {z : EuclideanSpace ℝ ι | ∀ i, 0 < z.ofLp i} := by
  ext z
  exact ProperCone.mem_interior_nonnegOrthant_iff

variable {ι : Type*} [Fintype ι]

/-- Weighted logarithmic barrier `- ∑ i : ι, w i * Real.log (z.ofLp i)` on `EuclideanSpace ℝ ι`
for the nonnegative orthant `ProperCone.nonnegOrthant ι`. -/
def weightedLogBarrier (w : ι → ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  -∑ i : ι, w i * Real.log (z.ofLp i)

/-- Definitional unfolding of `PaperLib.Optimization.weightedLogBarrier`. -/
theorem weightedLogBarrier_def (w : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    weightedLogBarrier w z = -∑ i : ι, w i * Real.log (z.ofLp i) := by rfl

/-- Evaluation formula for `PaperLib.Optimization.weightedLogBarrier`. -/
@[simp, grind =]
theorem weightedLogBarrier_apply (w : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    weightedLogBarrier w z = -∑ i : ι, w i * Real.log (z.ofLp i) := by rfl

/-- On `EuclideanSpace ℝ ι`, `weightedLogBarrier w` equals the sum of weighted coordinate
logarithmic barriers `∑ i : ι, w i * (-Real.log (z.ofLp i))`. -/
theorem weightedLogBarrier_eq_sum_neg_log (w : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    weightedLogBarrier w z = ∑ i : ι, w i * (-Real.log (z.ofLp i)) := by
  rw [weightedLogBarrier_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Smoothness (`C³`) of `weightedLogBarrier w` on `interior (ProperCone.nonnegOrthant ι)`. -/
theorem contDiffOn_weightedLogBarrier (w : ι → ℝ) :
    ContDiffOn ℝ 3 (weightedLogBarrier w)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) := by
  rw [show weightedLogBarrier w = fun z : EuclideanSpace ℝ ι ↦
      -∑ i : ι, w i * Real.log ((EuclideanSpace.proj (𝕜 := ℝ) i) z) from rfl]
  refine (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul ?_).neg
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.log fun z hz ↦
    (ProperCone.mem_interior_nonnegOrthant_iff.mp hz i).ne'

/-- Explicit first Fréchet derivative of `weightedLogBarrier w` at
`z ∈ interior (ProperCone.nonnegOrthant ι)`. -/
theorem hasFDerivAt_weightedLogBarrier (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) :
    HasFDerivAt (weightedLogBarrier w)
      (-∑ i : ι, (w i / z.ofLp i) • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ))
      z := by
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * Real.log (y.ofLp i))
      (∑ i : ι, (w i / z.ofLp i) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hlog := (hi.log (hz_pos i).ne').const_mul (w i)
    convert hlog using 1
    ext u
    simp only [smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  exact hsum.neg

/-- Directional first Fréchet derivative formula for `weightedLogBarrier w`:
`fderiv ℝ (weightedLogBarrier w) z u = - ∑ i, w i * (u.ofLp i / z.ofLp i)`. -/
theorem fderiv_weightedLogBarrier_apply (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (u : EuclideanSpace ℝ ι) :
    fderiv ℝ (weightedLogBarrier w) z u = -∑ i : ι, w i * (u.ofLp i / z.ofLp i) := by
  rw [(hasFDerivAt_weightedLogBarrier w hz).fderiv]
  simp only [neg_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit Euclidean gradient of `weightedLogBarrier w` on `interior (nonnegOrthant ι)`:
`gradient (weightedLogBarrier w) z = - ∑ i, (w i / z.ofLp i) • EuclideanSpace.single i 1`. -/
theorem gradient_weightedLogBarrier [DecidableEq ι] (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) :
    gradient (weightedLogBarrier w) z =
      -∑ i : ι, (w i / z.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  have hgrad : HasGradientAt (weightedLogBarrier w)
      (-∑ i : ι, (w i / z.ofLp i) • EuclideanSpace.single i (1 : ℝ)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_weightedLogBarrier w hz).congr_fderiv ?_
    ext u
    simp only [neg_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      toDual_apply_apply, inner_neg_left, sum_inner, real_inner_smul_left,
      EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real]
  exact hgrad.gradient

/-- Explicit second Fréchet derivative of `weightedLogBarrier w` at
`z ∈ interior (ProperCone.nonnegOrthant ι)`:
`iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, v] =
  ∑ i, w i * (u.ofLp i * v.ofLp i / (z.ofLp i) ^ 2)`. -/
theorem iteratedFDeriv_two_weightedLogBarrier (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (u v : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, v] =
      ∑ i : ι, w i * (u.ofLp i * v.ofLp i / (z.ofLp i) ^ 2) := by
  rw [iteratedFDeriv_two_eq_directional_fderiv isOpen_interior (contDiffOn_weightedLogBarrier w)
    hz u v]
  have hev : (fun y ↦ fderiv ℝ (weightedLogBarrier w) y v) =ᶠ[𝓝 z]
      fun y : EuclideanSpace ℝ ι ↦ -∑ i : ι, w i * (v.ofLp i / y.ofLp i) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    exact fderiv_weightedLogBarrier_apply w hy v
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  let pr (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ -∑ i : ι, w i * (v.ofLp i / y.ofLp i))
      (∑ i : ι, (w i * v.ofLp i / (z.ofLp i) ^ 2) • pr i) z := by
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (v.ofLp i / y.ofLp i))
        (∑ i : ι, (-(w i * v.ofLp i / (z.ofLp i) ^ 2)) • pr i) z := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) (pr i) z := (pr i).hasFDerivAt
      have hinv := ((hasDerivAt_inv (hz_pos i).ne').comp_hasFDerivAt z hi).const_mul
        (w i * v.ofLp i)
      convert hinv using 1
      · ext y; simp only [Function.comp_apply, div_eq_mul_inv]; ring
      · ext d
        simp only [smul_apply, smul_eq_mul]
        field_simp [(hz_pos i).ne']
    convert hsum.neg using 1
    ext d
    simp
  rw [(hd.congr_of_eventuallyEq hev).fderiv]
  simp only [sum_apply, smul_apply, pr, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit third Fréchet derivative of `weightedLogBarrier w` at
`z ∈ interior (ProperCone.nonnegOrthant ι)`:
`iteratedFDeriv ℝ 3 (weightedLogBarrier w) z ![u, v, d] =
  - ∑ i, 2 * w i * (u.ofLp i * v.ofLp i * d.ofLp i / (z.ofLp i) ^ 3)`. -/
theorem iteratedFDeriv_three_weightedLogBarrier (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (u v d : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 3 (weightedLogBarrier w) z ![u, v, d] =
      -∑ i : ι, 2 * w i * (u.ofLp i * v.ofLp i * d.ofLp i / (z.ofLp i) ^ 3) := by
  have hcd3 : ContDiffAt ℝ 3 (weightedLogBarrier w) z :=
    (contDiffOn_weightedLogBarrier w).contDiffAt (isOpen_interior.mem_nhds hz)
  have hd2_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (weightedLogBarrier w)) z :=
    hcd3.differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
  have h3_eval : iteratedFDeriv ℝ 3 (weightedLogBarrier w) z ![u, v, d] =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 (weightedLogBarrier w) y ![v, d]) z u := by
    have h := hd2_diff.iteratedFDeriv_succ_apply_left' (m := ![u, v, d])
    have htail : Fin.tail ![u, v, d] = ![v, d] := by ext k; fin_cases k <;> rfl
    simpa [htail] using h
  rw [h3_eval]
  have hev : (fun y ↦ iteratedFDeriv ℝ 2 (weightedLogBarrier w) y ![v, d]) =ᶠ[𝓝 z]
      fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (v.ofLp i * d.ofLp i / (y.ofLp i) ^ 2) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    exact iteratedFDeriv_two_weightedLogBarrier w hy v d
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  let pr (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (v.ofLp i * d.ofLp i / (y.ofLp i) ^ 2))
      (-∑ i : ι, (2 * w i * (v.ofLp i * d.ofLp i) / (z.ofLp i) ^ 3) • pr i) z := by
    have hsum : HasFDerivAt
        (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (v.ofLp i * d.ofLp i / (y.ofLp i) ^ 2))
        (∑ i : ι, (-(2 * w i * (v.ofLp i * d.ofLp i) / (z.ofLp i) ^ 3)) • pr i) z := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) (pr i) z := (pr i).hasFDerivAt
      have h1d : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 / (z.ofLp i) ^ 3)) (z.ofLp i) := by
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z.ofLp i) (z.ofLp i) := by
          simpa using hasDerivAt_pow 2 (z.ofLp i)
        have hinv1 := hpow.inv (pow_ne_zero 2 (hz_pos i).ne')
        convert hinv1 using 1
        field_simp [(hz_pos i).ne']
      have hinv := (h1d.comp_hasFDerivAt z hi).const_mul (w i * (v.ofLp i * d.ofLp i))
      convert hinv using 1
      · ext y; simp only [Function.comp_apply, div_eq_mul_inv]; ring
      · ext q
        simp only [smul_apply, smul_eq_mul]
        field_simp [(hz_pos i).ne']
    convert hsum using 1
    ext q
    simp
  rw [(hd.congr_of_eventuallyEq hev).fderiv]
  simp only [neg_apply, sum_apply, smul_apply, pr, PiLp.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convexity of `weightedLogBarrier w` on `interior (ProperCone.nonnegOrthant ι)` when `w ≥ 0`. -/
theorem convexOn_weightedLogBarrier {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ConvexOn ℝ (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
      (weightedLogBarrier w) := by
  let U : Set (EuclideanSpace ℝ ι) := interior (ProperCone.nonnegOrthant ι : Set _)
  have hconvU : Convex ℝ U := (ProperCone.nonnegOrthant ι).convex.interior
  have hterm : ∀ i : ι, ConvexOn ℝ U (fun z : EuclideanSpace ℝ ι ↦ w i * (-Real.log (z.ofLp i))) :=
    fun i ↦ by
      have hlog_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
      have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) := hlog_conc.neg
      have hcomp : ConvexOn ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioi (0 : ℝ))
          (fun z : EuclideanSpace ℝ ι ↦ -Real.log (z.ofLp i)) :=
        hneg_log.comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
      have hsub : U ⊆ (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioi (0 : ℝ) := fun z hz ↦
        ProperCone.mem_interior_nonnegOrthant_iff.mp hz i
      exact (hcomp.subset hsub hconvU).smul (hw i)
  refine ⟨hconvU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [weightedLogBarrier_eq_sum_neg_log, weightedLogBarrier_eq_sum_neg_log,
    weightedLogBarrier_eq_sum_neg_log, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simpa only [smul_eq_mul] using (hterm i).2 hx hy ha hb hab

/-- Standard self-concordance of the single-coordinate logarithmic barrier
`z ↦ -Real.log (z.ofLp i)` on `interior (ProperCone.nonnegOrthant ι)`. -/
theorem isStandardSelfConcordantOn_coord_neg_log (i : ι) :
    IsStandardSelfConcordantOn (fun z : EuclideanSpace ℝ ι ↦ -Real.log (z.ofLp i))
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) := by
  classical
  let w : ι → ℝ := Pi.single i 1
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
    by_cases hj : j = i <;> simp [w, hj]
  have heq : (fun z : EuclideanSpace ℝ ι ↦ -Real.log (z.ofLp i)) = weightedLogBarrier w := by
    ext z
    simp [w, Pi.single_apply]
  rw [heq, isStandardSelfConcordantOn_iff, isSelfConcordantOn_iff]
  refine ⟨zero_le_one, isOpen_interior, (ProperCone.nonnegOrthant ι).convex.interior,
    contDiffOn_weightedLogBarrier w, convexOn_weightedLogBarrier hw_nn, fun z hz u ↦ ?_⟩
  have hz_pos : 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz i
  rw [iteratedFDeriv_three_weightedLogBarrier w hz u u u,
    iteratedFDeriv_two_weightedLogBarrier w hz u u]
  have hd3 : -∑ j : ι, 2 * w j * (u.ofLp j * u.ofLp j * u.ofLp j / (z.ofLp j) ^ 3) =
      -(2 * (u.ofLp i * u.ofLp i * u.ofLp i / (z.ofLp i) ^ 3)) := by
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro j _ hj; simp [w, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hd2 : ∑ j : ι, w j * (u.ofLp j * u.ofLp j / (z.ofLp j) ^ 2) =
      u.ofLp i * u.ofLp i / (z.ofLp i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro j _ hj; simp [w, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hd3, hd2]
  have hlhs : |-(2 * (u.ofLp i * u.ofLp i * u.ofLp i / (z.ofLp i) ^ 3))| =
      2 * (|u.ofLp i| / z.ofLp i) ^ 3 := by
    rw [abs_neg, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_mul, abs_mul,
      abs_of_pos (pow_pos hz_pos 3)]
    ring
  have hrhs : 2 * 1 * (u.ofLp i * u.ofLp i / (z.ofLp i) ^ 2) ^ ((3 : ℝ) / 2) =
      2 * (|u.ofLp i| / z.ofLp i) ^ 3 := by
    have hq : u.ofLp i * u.ofLp i / (z.ofLp i) ^ 2 = (|u.ofLp i| / z.ofLp i) ^ 2 := by
      rw [div_pow, sq_abs]; ring
    rw [hq, mul_one, ← Real.rpow_natCast (|u.ofLp i| / z.ofLp i) 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hlhs, hrhs]

/-- For weights satisfying `w i = 0 ∨ 1 ≤ w i`, `weightedLogBarrier w` is standard self-concordant
(`M = 1`) on `interior (ProperCone.nonnegOrthant ι)`. -/
theorem isStandardSelfConcordantOn_weightedLogBarrier_nonneg_one {w : ι → ℝ}
    (hw : ∀ i, w i = 0 ∨ 1 ≤ w i) :
    IsStandardSelfConcordantOn (weightedLogBarrier w)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) := by
  have heq : weightedLogBarrier w =
      fun z : EuclideanSpace ℝ ι ↦ ∑ i ∈ Finset.univ, w i * (-Real.log (z.ofLp i)) :=
    funext (weightedLogBarrier_eq_sum_neg_log w)
  rw [heq]
  exact IsStandardSelfConcordantOn.weighted_sum isOpen_interior
    (ProperCone.nonnegOrthant ι).convex.interior
    (fun i _ ↦ isStandardSelfConcordantOn_coord_neg_log i) (fun i _ ↦ hw i)

/-- Strict positive definiteness of the Hessian of `weightedLogBarrier w` on
`interior (ProperCone.nonnegOrthant ι)` whenever `∀ i, 0 < w i`. -/
theorem iteratedFDeriv_two_weightedLogBarrier_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) :
    0 < iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, u] := by
  rw [iteratedFDeriv_two_weightedLogBarrier w hz u u]
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  have hex : ∃ i₀ : ι, u.ofLp i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu ((WithLp.ofLp_eq_zero 2).mp (funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hw i).le (div_nonneg (mul_self_nonneg _) (sq_nonneg _)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀)
      (div_pos (mul_self_pos.mpr hi₀) (sq_pos_of_pos (hz_pos i₀)))⟩

/-- Bounded-subset Hessian coercivity (strong convexity) of `weightedLogBarrier w`: for
`∀ i, 0 < w i` (`[Nonempty ι]`) and any point `z ∈ interior (nonnegOrthant ι)` with
`∀ i, z.ofLp i ≤ R`, the Hessian quadratic form satisfies
`(wMin / R ^ 2) * ‖u‖ ^ 2 ≤ D²(weightedLogBarrier w)(z)[u, u]`. -/
theorem hessian_coercive_weightedLogBarrier [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (hR : ∀ i, z.ofLp i ≤ R) (u : EuclideanSpace ℝ ι) :
    (Finset.univ.inf' Finset.univ_nonempty w / R ^ 2) * ‖u‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, u] := by
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  rw [iteratedFDeriv_two_weightedLogBarrier w hz u u, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_le : wMin ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
  have hz_sq_le : (z.ofLp i) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (hz_pos i).le (hR i) 2
  have hdiv : 1 / R ^ 2 ≤ 1 / (z.ofLp i) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos (hz_pos i)) hz_sq_le
  have hnorm : ‖u.ofLp i‖ ^ 2 = u.ofLp i * u.ofLp i := by
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm]
  calc (wMin / R ^ 2) * (u.ofLp i * u.ofLp i)
      = wMin * (1 / R ^ 2) * (u.ofLp i * u.ofLp i) := by ring
    _ ≤ w i * (1 / (z.ofLp i) ^ 2) * (u.ofLp i * u.ofLp i) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
        exact mul_le_mul hw_le hdiv (by positivity) (hw i).le
    _ = w i * (u.ofLp i * u.ofLp i / (z.ofLp i) ^ 2) := by ring

/-- Logarithmic homogeneity of `weightedLogBarrier w` on `interior (ProperCone.nonnegOrthant ι)`
for arbitrary weights `w : ι → ℝ`. -/
theorem log_homog_weightedLogBarrier (w : ι → ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    {α : ℝ} (hα : 0 < α) :
    weightedLogBarrier w (α • z) = weightedLogBarrier w z - (∑ i : ι, w i) * Real.log α := by
  have hz_pos : ∀ i, 0 < z.ofLp i := ProperCone.mem_interior_nonnegOrthant_iff.mp hz
  simp only [weightedLogBarrier_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : ι, w i * Real.log (α * z.ofLp i) =
      (∑ i : ι, w i) * Real.log α + ∑ i : ι, w i * Real.log (z.ofLp i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_mul hα.ne' (hz_pos i).ne']
    ring
  rw [hsum]
  ring

/-- Boundary blow-up of `weightedLogBarrier w` along interior sequences converging to
`frontier (ProperCone.nonnegOrthant ι)` whenever `∀ i, 0 < w i`. -/
theorem tendsto_weightedLogBarrier_atTop_of_mem_frontier {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {zBar : EuclideanSpace ℝ ι}
    (hzBar : zBar ∈ frontier (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    {seq : ℕ → EuclideanSpace ℝ ι}
    (hseq : ∀ k, seq k ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
    (hlim : Tendsto seq atTop (𝓝 zBar)) :
    Tendsto (weightedLogBarrier w ∘ seq) atTop atTop := by
  classical
  rw [mem_frontier_properCone_iff, ProperCone.mem_nonnegOrthant_iff,
    ProperCone.mem_interior_nonnegOrthant_iff] at hzBar
  obtain ⟨hz_nonneg, hz_not_pos⟩ := hzBar
  push Not at hz_not_pos
  obtain ⟨i₀, hi₀_le⟩ := hz_not_pos
  have hi₀_eq : zBar.ofLp i₀ = 0 := le_antisymm hi₀_le (hz_nonneg i₀)
  have hcoord : ∀ i : ι, Tendsto (fun k ↦ (seq k).ofLp i) atTop (𝓝 (zBar.ofLp i)) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto zBar).comp hlim
  have hpos : ∀ k (i : ι), 0 < (seq k).ofLp i := fun k i ↦
    ProperCone.mem_interior_nonnegOrthant_iff.mp (hseq k) i
  have hi₀_gt : Tendsto (fun k ↦ (seq k).ofLp i₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [hi₀_eq] using hcoord i₀,
      Eventually.of_forall fun k ↦ hpos k i₀⟩
  have hlog_bot : Tendsto (fun k ↦ Real.log ((seq k).ofLp i₀)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hi₀_gt
  have hterm_i₀ : Tendsto (fun k ↦ -w i₀ * Real.log ((seq k).ofLp i₀)) atTop atTop := by
    have hneg : Tendsto (fun k ↦ -Real.log ((seq k).ofLp i₀)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hlog_bot
    simpa [neg_mul] using Tendsto.const_mul_atTop (hw i₀) hneg
  have hother_bdd : ∀ j : ι, ∃ B : ℝ,
      j ≠ i₀ → ∀ᶠ k in atTop, B ≤ -w j * Real.log ((seq k).ofLp j) := fun j ↦ by
    have hj_lim := hcoord j
    have hlt : zBar.ofLp j < zBar.ofLp j + 1 := by linarith
    refine ⟨-w j * Real.log (zBar.ofLp j + 1), fun _ ↦ ?_⟩
    filter_upwards [(tendsto_order.mp hj_lim).2 (zBar.ofLp j + 1) hlt] with k hk
    have hlog_le : Real.log ((seq k).ofLp j) ≤ Real.log (zBar.ofLp j + 1) :=
      Real.log_le_log (hpos k j) hk.le
    nlinarith [hw j]
  choose B hB using hother_bdd
  let C : ℝ := ∑ j ∈ Finset.univ.erase i₀, B j
  have hall : ∀ᶠ k in atTop,
      C ≤ ∑ j ∈ Finset.univ.erase i₀, (-w j * Real.log ((seq k).ofLp j)) := by
    have hfin : ∀ j ∈ Finset.univ.erase i₀,
        ∀ᶠ k in atTop, B j ≤ -w j * Real.log ((seq k).ofLp j) :=
      fun j hj ↦ hB j (Finset.ne_of_mem_erase hj)
    filter_upwards [(Filter.eventually_all_finset (Finset.univ.erase i₀)).mpr hfin] with k hk
    exact Finset.sum_le_sum hk
  have hlow_top : Tendsto (fun k ↦ -w i₀ * Real.log ((seq k).ofLp i₀) + C) atTop atTop :=
    hterm_i₀.atTop_add (tendsto_const_nhds (x := C))
  refine tendsto_atTop_mono' atTop ?_ hlow_top
  filter_upwards [hall] with k hk
  simp only [Function.comp_apply, weightedLogBarrier_eq_sum_neg_log]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have heq : ∑ x ∈ Finset.univ.erase i₀, w x * -Real.log ((seq k).ofLp x) =
      ∑ x ∈ Finset.univ.erase i₀, -w x * Real.log ((seq k).ofLp x) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  linarith

/-- For strictly positive weights `∀ i, 0 < w i` (`[Nonempty ι]`), `weightedLogBarrier w` is
`(1 / Real.sqrt (Finset.univ.inf' Finset.univ_nonempty w))`-self-concordant on
`interior (ProperCone.nonnegOrthant ι)`. -/
theorem isSelfConcordantOn_weightedLogBarrier [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    IsSelfConcordantOn (weightedLogBarrier w)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)))
      (1 / Real.sqrt (Finset.univ.inf' Finset.univ_nonempty w)) := by
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  let wScaled : ι → ℝ := fun i ↦ w i / wMin
  have hwScaled : ∀ i, wScaled i = 0 ∨ 1 ≤ wScaled i := fun i ↦
    Or.inr ((one_le_div hwMin_pos).mpr (Finset.inf'_le w (Finset.mem_univ i)))
  have hstd : IsStandardSelfConcordantOn (weightedLogBarrier wScaled)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) :=
    isStandardSelfConcordantOn_weightedLogBarrier_nonneg_one hwScaled
  have hmul := (isStandardSelfConcordantOn_iff.mp hstd).const_mul hwMin_pos
  have heq : (fun z : EuclideanSpace ℝ ι ↦ wMin * weightedLogBarrier wScaled z) =
      weightedLogBarrier w := by
    ext z
    simp only [weightedLogBarrier_def, wScaled, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hwMin_pos.ne']
  rwa [heq] at hmul

/-- For strictly positive weights `∀ i, 0 < w i` (`[Nonempty ι]`), `weightedLogBarrier w` is a
`(∑ i, w i)`-logarithmically homogeneous self-concordant barrier on `ProperCone.nonnegOrthant ι`
with parameter `M = 1 / Real.sqrt (Finset.univ.inf' Finset.univ_nonempty w)`. -/
theorem isParamLogHomogeneousBarrier_weightedLogBarrier [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    IsParamLogHomogeneousBarrier (weightedLogBarrier w) (ProperCone.nonnegOrthant ι)
      (∑ i : ι, w i) (1 / Real.sqrt (Finset.univ.inf' Finset.univ_nonempty w)) :=
  ⟨Finset.sum_nonneg fun i _ ↦ (hw i).le,
    isSelfConcordantOn_weightedLogBarrier hw,
    fun _ hzBar _ hseq hlim ↦ tendsto_weightedLogBarrier_atTop_of_mem_frontier hw hzBar hseq hlim,
    fun _ hz _ hα ↦ log_homog_weightedLogBarrier w hz hα⟩

/-- When `∀ i, 1 ≤ w i`, `weightedLogBarrier w` is a unit-normalized (`M = 1`)
`(∑ i, w i)`-logarithmically homogeneous self-concordant barrier on `ProperCone.nonnegOrthant ι`. -/
theorem isLogHomogeneousBarrier_weightedLogBarrier {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    IsLogHomogeneousBarrier (weightedLogBarrier w) (ProperCone.nonnegOrthant ι)
      (∑ i : ι, w i) := by
  have hw_pos : ∀ i, 0 < w i := fun i ↦ lt_of_lt_of_le zero_lt_one (hw i)
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hw_pos i).le,
    isStandardSelfConcordantOn_weightedLogBarrier_nonneg_one fun i ↦ Or.inr (hw i),
    fun _ hzBar _ hseq hlim ↦
      tendsto_weightedLogBarrier_atTop_of_mem_frontier hw_pos hzBar hseq hlim,
    fun _ hz _ hα ↦ log_homog_weightedLogBarrier w hz hα⟩

/-- **Sharpness of `1 ≤ w i` for unit self-concordance**: if `∃ i₀, 0 < w i₀ ∧ w i₀ < 1`, then
`weightedLogBarrier w` fails to be standard (`M = 1`) self-concordant on
`interior (ProperCone.nonnegOrthant ι)`. -/
theorem not_isStandardSelfConcordantOn_weightedLogBarrier_of_lt_one {w : ι → ℝ}
    (hw : ∃ i₀ : ι, 0 < w i₀ ∧ w i₀ < 1) :
    ¬ IsStandardSelfConcordantOn (weightedLogBarrier w)
        (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) := by
  classical
  obtain ⟨i₀, hpos, hlt1⟩ := hw
  intro hstd
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  have hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have hbound := (isStandardSelfConcordantOn_iff.mp hstd).bound hz u
  rw [iteratedFDeriv_three_weightedLogBarrier w hz u u u,
    iteratedFDeriv_two_weightedLogBarrier w hz u u] at hbound
  have hd3 : -∑ i : ι, 2 * w i * (u.ofLp i * u.ofLp i * u.ofLp i / (z.ofLp i) ^ 3) =
      -(2 * w i₀) := by
    have hsum : ∑ i : ι, 2 * w i * (u.ofLp i * u.ofLp i * u.ofLp i / (z.ofLp i) ^ 3) =
        2 * w i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [u, z]
      · intro j _ hj; simp [u, z, hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    rw [hsum]
  have hd2 : ∑ i : ι, w i * (u.ofLp i * u.ofLp i / (z.ofLp i) ^ 2) = w i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [u, z]
    · intro j _ hj; simp [u, z, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [hd3, hd2, abs_neg, abs_of_pos (mul_pos zero_lt_two hpos),
    rpow_three_div_two_eq_mul_sqrt hpos.le, mul_one] at hbound
  have hsqrt_lt : Real.sqrt (w i₀) < 1 := by
    calc Real.sqrt (w i₀) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpos.le hlt1
      _ = 1 := Real.sqrt_one
  nlinarith

/-- Full characterization of unit self-concordance (`M = 1`) for `weightedLogBarrier w` on
`interior (ProperCone.nonnegOrthant ι)` for arbitrary real weights `w : ι → ℝ`:
`weightedLogBarrier w` is standard self-concordant on `interior (ProperCone.nonnegOrthant ι)` if
and only if `∀ i, w i = 0 ∨ 1 ≤ w i`. -/
theorem isStandardSelfConcordantOn_weightedLogBarrier_iff {w : ι → ℝ} :
    IsStandardSelfConcordantOn (weightedLogBarrier w)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) ↔
      ∀ i, w i = 0 ∨ 1 ≤ w i := by
  classical
  refine ⟨fun hstd i ↦ ?_, isStandardSelfConcordantOn_weightedLogBarrier_nonneg_one⟩
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  have hz : z ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  have hsc := isStandardSelfConcordantOn_iff.mp hstd
  have hnn : 0 ≤ iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, u] :=
    iteratedFDeriv_two_diag_nonneg hsc.isOpen (hsc.contDiffOn.of_le (by norm_num))
      hsc.convexOn hz u
  have hd2 : iteratedFDeriv ℝ 2 (weightedLogBarrier w) z ![u, u] = w i := by
    rw [iteratedFDeriv_two_weightedLogBarrier w hz u u, Finset.sum_eq_single i]
    · simp [u, z]
    · intro j _ hj; simp [u, z, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hd2] at hnn
  rcases hnn.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · refine Or.inr ?_
    by_contra hlt
    push Not at hlt
    exact not_isStandardSelfConcordantOn_weightedLogBarrier_of_lt_one ⟨i, hpos, hlt⟩ hstd

/-- Characterization of unit self-concordance for positive weights: when `∀ i, 0 < w i`,
`weightedLogBarrier w` is standard self-concordant on `interior (ProperCone.nonnegOrthant ι)` if
and only if `∀ i, 1 ≤ w i`. -/
theorem isStandardSelfConcordantOn_weightedLogBarrier_iff_forall_one_le {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    IsStandardSelfConcordantOn (weightedLogBarrier w)
      (interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) ↔
      ∀ i, 1 ≤ w i := by
  rw [isStandardSelfConcordantOn_weightedLogBarrier_iff]
  exact ⟨fun h i ↦ (h i).resolve_left (hw i).ne', fun h i ↦ Or.inr (h i)⟩

/-- **Sharpness of strict weight positivity `0 < w i` for barrier boundary blow-up**: if
`∃ i₀, w i₀ = 0`, then `weightedLogBarrier w` fails the barrier boundary blow-up property at a
frontier point of `ProperCone.nonnegOrthant ι`. -/
theorem not_tendsto_weightedLogBarrier_atTop_of_exists_zero {w : ι → ℝ}
    (hw0 : ∃ i₀ : ι, w i₀ = 0) :
    ∃ zBar ∈ frontier (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)),
      ∃ seq : ℕ → EuclideanSpace ℝ ι,
        (∀ k, seq k ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))) ∧
          Tendsto seq atTop (𝓝 zBar) ∧
            ¬ Tendsto (weightedLogBarrier w ∘ seq) atTop atTop := by
  classical
  obtain ⟨i₀, hi₀⟩ := hw0
  let zBar : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = i₀ then (0 : ℝ) else 1
  have hzBar_frontier :
      zBar ∈ frontier (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
    rw [mem_frontier_properCone_iff, ProperCone.mem_nonnegOrthant_iff,
      ProperCone.mem_interior_nonnegOrthant_iff]
    refine ⟨fun i ↦ by simp only [zBar]; split_ifs <;> norm_num, ?_⟩
    intro hall
    have h0 := hall i₀
    simp [zBar] at h0
  let seq : ℕ → EuclideanSpace ℝ ι := fun k ↦
    WithLp.toLp 2 fun i ↦ if i = i₀ then 1 / ((k : ℝ) + 1) else 1
  have hseq_int : ∀ k,
      seq k ∈ interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := fun k ↦ by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i
    simp only [seq]
    split_ifs
    · positivity
    · exact zero_lt_one
  have hlim : Tendsto seq atTop (𝓝 zBar) := by
    have hp : Tendsto (fun k : ℕ ↦ fun i : ι ↦ if i = i₀ then 1 / ((k : ℝ) + 1) else 1)
        atTop (𝓝 fun i : ι ↦ if i = i₀ then (0 : ℝ) else 1) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [hi, ↓reduceIte]
        exact tendsto_const_nhds
    exact ((EuclideanSpace.equiv ι ℝ).symm.continuous.tendsto _).comp hp
  have hconst : weightedLogBarrier w ∘ seq = fun _ ↦ (0 : ℝ) := by
    ext k
    simp only [Function.comp_apply, weightedLogBarrier_def, seq]
    suffices hsum : ∑ i : ι, w i * Real.log (if i = i₀ then 1 / ((k : ℝ) + 1) else 1) = 0 by
      rw [hsum, neg_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i₀
    · simp [hi, hi₀]
    · simp [hi]
  refine ⟨zBar, hzBar_frontier, seq, hseq_int, hlim, ?_⟩
  rw [hconst]
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds

/-- Full characterization of unit-normalized LHSCBs among weighted orthant logarithmic barriers:
`(∃ θ, IsLogHomogeneousBarrier (weightedLogBarrier w) (ProperCone.nonnegOrthant ι) θ) ↔
  ∀ i, 1 ≤ w i`, and in that case `θ = ∑ i, w i`. -/
theorem exists_isLogHomogeneousBarrier_weightedLogBarrier_iff {w : ι → ℝ} :
    (∃ θ : ℝ, IsLogHomogeneousBarrier (weightedLogBarrier w) (ProperCone.nonnegOrthant ι) θ) ↔
      ∀ i, 1 ≤ w i := by
  refine ⟨fun ⟨θ, hbar⟩ i ↦ ?_, fun hw ↦ ⟨∑ i, w i, isLogHomogeneousBarrier_weightedLogBarrier hw⟩⟩
  have h01 := isStandardSelfConcordantOn_weightedLogBarrier_iff.mp hbar.isStandardSelfConcordantOn i
  rcases h01 with hi0 | hi1
  · obtain ⟨zBar, hzBar, seq, hseq, hlim, hnot⟩ :=
      not_tendsto_weightedLogBarrier_atTop_of_exists_zero ⟨i, hi0⟩
    exact False.elim (hnot (hbar.tendsto_atTop_of_mem_frontier hzBar hseq hlim))
  · exact hi1

/-- Concrete `Fin 2` witness with weight `w = ![1, 0]`: `weightedLogBarrier ![1, 0]` is standard
self-concordant and `1`-logarithmically homogeneous on
`interior (ProperCone.nonnegOrthant (Fin 2))`, yet fails `IsLogHomogeneousBarrier` because
boundary blow-up fails at `![1, 0]`. -/
theorem weightedLogBarrier_fin_two_one_zero_sharpness :
    IsStandardSelfConcordantOn (weightedLogBarrier ![1, 0])
      (interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ z ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ α : ℝ, 0 < α →
        weightedLogBarrier ![1, 0] (α • z) = weightedLogBarrier ![1, 0] z - 1 * Real.log α) ∧
    ¬ IsLogHomogeneousBarrier (weightedLogBarrier ![1, 0])
        (ProperCone.nonnegOrthant (Fin 2)) 1 := by
  refine ⟨isStandardSelfConcordantOn_weightedLogBarrier_nonneg_one fun i ↦ ?_,
    fun z hz α hα ↦ ?_, fun hbar ↦ ?_⟩
  · fin_cases i <;> simp
  · have hsum : (∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i) = 1 := by simp [Fin.sum_univ_two]
    simpa [hsum] using log_homog_weightedLogBarrier ![1, 0] hz hα
  · obtain ⟨zBar, hzBar, seq, hseq, hlim, hnot⟩ :=
      not_tendsto_weightedLogBarrier_atTop_of_exists_zero (w := (![1, 0] : Fin 2 → ℝ)) ⟨1, rfl⟩
    exact hnot (hbar.tendsto_atTop_of_mem_frontier hzBar hseq hlim)

end WeightedLogBarrier

end PaperLib.Optimization
