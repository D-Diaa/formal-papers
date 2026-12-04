/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiGluing
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Stokes Solutions, Pressure Normalization, and Quantitative $W^{2,2}$ / $H^1$ Assembly

This module defines weak solutions of the inhomogeneous-divergence Stokes system
\[
  -\Delta u + \nabla p = f, \qquad \mathrm{div}\, u = h
\]
with $L^2$ divergence datum $h$, establishes their variational testing, restriction, and
Nečas pressure-normalization properties, and provides quantitative $W^{2,2}$ and $H^1$ assembly
results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn`: weak solution predicate `(u, p)` on an
  open set `U ⊆ ℝ^d` with `f : Fin d → L²(U)` and `h : L²(U)`.

## Main results

* `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.test_w1p0`,
  `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.test_top`,
  `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.test_sobolevH10Vec`: density extension of
  weak Stokes testing from `𝓓(U, ℝ)` to `H¹₀(U)`, `H¹(ℝ^d)` on `⊤`, and `H¹₀(U; ℝ^d)`.
* `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.sub_const_pressure`,
  `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.restrict`,
  `PaperLib.Analysis.StokesOseenExterior.IsWeakStokesOn.exists_sub_avg_pressure_bound`: constant
  pressure shift, subdomain restriction, and Nečas pressure normalization via a Bogovskii
  right inverse in `ℝ³`.
* `PaperLib.Analysis.StokesOseenExterior.inner_lp_eq_setIntegral_real`: real `L²` inner product as
  a set integral on arbitrary measure spaces.
* `PaperLib.Analysis.StokesOseenExterior.exists_wkp2_norm_le_of_forall_hasWeakLineDerivOn`,
  `PaperLib.Analysis.StokesOseenExterior.norm_gradient_le_sum_partialDeriv`,
  `PaperLib.Analysis.StokesOseenExterior.exists_w1p_pressure_of_wkp2`: general-dimension (`Fin d`)
  quantitative `W^{2,2}` assembly and `H¹` pressure-gradient extraction once `u ∈ W^{2,2}`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer Tracts in Natural Philosophy, 1994 (DOI: 10.1007/978-1-4757-3866-7).
* H. Sohr, *The Navier-Stokes Equations*, Birkhäuser, 2001 (DOI: 10.1007/978-3-0348-8255-2).
* G. P. Galdi and C. G. Simader, *Existence, uniqueness and L^q-estimates for the Stokes problem
  in an exterior domain*, Arch. Ration. Mech. Anal. 112 (1990), 291–318.
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Weak Stokes System and Pressure Normalization -/

section WeakStokes

/-- A weak solution `(u, p)` of the inhomogeneous-divergence Stokes system
`-Δu + ∇p = f`, `div u = h` on an open set `U ⊆ ℝ^d` with `h ∈ L²(U)`. -/
@[expose] public def IsWeakStokesOn {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (u : Fin d → W1p volume U 2)
    (p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  (∑ j : Fin d, w1pPartialDerivL (Ω := U) j (u j) = h) ∧
  ∀ (j : Fin d) (φ : 𝓓(U, ℝ)),
    ⟪W1p.gradient (u j), W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ -
      ⟪p, w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ =
    ⟪f j, W1p.value (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ

/-- Characterization of `IsWeakStokesOn` by its divergence and momentum identities. -/
public theorem isWeakStokesOn_iff {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))} :
    IsWeakStokesOn U f h u p ↔
      (∑ j : Fin d, w1pPartialDerivL (Ω := U) j (u j) = h) ∧
      ∀ (j : Fin d) (φ : 𝓓(U, ℝ)),
        ⟪W1p.gradient (u j), W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ -
          ⟪p, w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ =
        ⟪f j, W1p.value (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ :=
  Iff.rfl

/-- Testing a weak Stokes solution against any element of `H¹₀(U)` by density of test functions. -/
public theorem IsWeakStokesOn.test_w1p0 {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn U f h u p) (j : Fin d) {v : W1p volume U 2}
    (hv : v ∈ w1p0Submodule volume U 2) :
    ⟪W1p.gradient (u j), W1p.gradient v⟫_ℝ - ⟪p, w1pPartialDerivL (Ω := U) j v⟫_ℝ =
      ⟪f j, W1p.value v⟫_ℝ := by
  have hgrad_cont : Continuous (W1p.gradient (mu := volume) (Omega := U) (p := 2)) := by
    have hEq : (W1p.gradient (mu := volume) (Omega := U) (p := 2)) =
        (W1p.gradientL (mu := volume) (Omega := U) (p := 2)) := by
      funext w; exact (W1p.gradientL_apply w).symm
    rw [hEq]
    exact (W1p.gradientL (mu := volume) (Omega := U) (p := 2)).continuous
  have hval_cont : Continuous (W1p.value (mu := volume) (Omega := U) (p := 2)) := by
    have hEq : (W1p.value (mu := volume) (Omega := U) (p := 2)) =
        (W1p.valueL (mu := volume) (Omega := U) (p := 2)) := by
      funext w; exact (W1p.valueL_apply w).symm
    rw [hEq]
    exact (W1p.valueL (mu := volume) (Omega := U) (p := 2)).continuous
  have hcl : IsClosed {w : W1p volume U 2 |
      ⟪W1p.gradient (u j), W1p.gradient w⟫_ℝ - ⟪p, w1pPartialDerivL (Ω := U) j w⟫_ℝ =
        ⟪f j, W1p.value w⟫_ℝ} := by
    refine isClosed_eq ?_ ?_
    · exact ((continuous_const.inner hgrad_cont).sub
        (continuous_const.inner (w1pPartialDerivL (Ω := U) j).continuous))
    · exact continuous_const.inner hval_cont
  exact w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ hs.2 j φ) hv

/-- On `⊤ = ℝ^d`, a weak Stokes solution can be tested against every `v ∈ H¹(ℝ^d)`. -/
public theorem IsWeakStokesOn.test_top {d : ℕ}
    {f : Fin d → Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume ⊤ 2}
    {p : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn ⊤ f h u p) (j : Fin d) (v : W1p volume ⊤ 2) :
    ⟪W1p.gradient (u j), W1p.gradient v⟫_ℝ - ⟪p, w1pPartialDerivL (Ω := ⊤) j v⟫_ℝ =
      ⟪f j, W1p.value v⟫_ℝ :=
  hs.test_w1p0 j (W1p.mem_w1p0Submodule_top (p := 2) (by norm_num) v)

private lemma sobolevDivH10L_eq_sum_w1p {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec U) :
    sobolevDivH10L (Ω := U) v =
      ∑ j : Fin d, w1pPartialDerivL (Ω := U) j (v j : W1p volume U 2) :=
  (sobolevDivH10L_apply v).trans ((sobolevDivL_apply (sobolevH10VecInclL v)).trans
    (Finset.sum_congr rfl fun j _ ↦ congrArg (w1pPartialDerivL (Ω := U) j)
      (sobolevH10VecInclL_apply v j)))

/-- Testing a weak Stokes solution against a vector field `v ∈ H¹₀(U; ℝ^d)`. -/
public theorem IsWeakStokesOn.test_sobolevH10Vec {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn U f h u p) (v : SobolevH10Vec U) :
    (∑ j : Fin d, ⟪W1p.gradient (u j), W1p.gradient (v j : W1p volume U 2)⟫_ℝ) -
      ⟪p, sobolevDivH10L (Ω := U) v⟫_ℝ =
    ∑ j : Fin d, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ := by
  have hdiv : ⟪p, sobolevDivH10L (Ω := U) v⟫_ℝ =
      ∑ j : Fin d, ⟪p, w1pPartialDerivL (Ω := U) j (v j : W1p volume U 2)⟫_ℝ :=
    (congrArg (inner ℝ p) (sobolevDivH10L_eq_sum_w1p v)).trans (inner_sum _ _ _)
  rw [hdiv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hs.test_w1p0 j (v j).2

/-- Expresses the real `L²` inner product on a restricted measure space as a set integral. -/
public theorem inner_lp_eq_setIntegral_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (a b : Lp ℝ 2 (μ.restrict S)) :
    ⟪a, b⟫_ℝ = ∫ x in S, (a : α → ℝ) x * (b : α → ℝ) x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])

private lemma inner_const_w1pPartialDerivL_ofTestFunction_eq_zero {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) (cLp : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (hcLp : (cLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)] fun _ ↦ c)
    (j : Fin d) (φ : 𝓓(U, ℝ)) :
    ⟪cLp, w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ = 0 := by
  rw [inner_lp_eq_setIntegral_real]
  have h1 : (fun x ↦ (cLp : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume.restrict (U : Set _)]
      fun x ↦ c * ⟪W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) x,
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    filter_upwards [hcLp,
      w1pPartialDerivL_apply_ae (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 φ)] with x h1 h2
    rw [h1, h2]
  rw [integral_congr_ae h1, integral_const_mul]
  have h0 := W1p0.setIntegral_inner_gradient_eq_zero hU_bdd
    (⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
      W1p0 volume U 2)
    (EuclideanSpace.single j (1 : ℝ))
  simp only [h0, mul_zero]

/-- Subtracting a constant from the pressure preserves `IsWeakStokesOn` on bounded open sets. -/
public theorem IsWeakStokesOn.sub_const_pressure {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn U f h u p) (c : ℝ) :
    ∃ p₀ : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))),
      (p₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
        (fun x ↦ (p : EuclideanSpace ℝ (Fin d) → ℝ) x - c) ∧
      IsWeakStokesOn U f h u p₀ := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hU_bdd.measure_lt_top⟩
  let cLp : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_const c).toLp (fun _ ↦ c)
  have hcLp : (cLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)] fun _ ↦ c :=
    (memLp_const c).coeFn_toLp
  refine ⟨p - cLp, ?_, hs.1, fun j φ ↦ ?_⟩
  · filter_upwards [Lp.coeFn_sub p cLp, hcLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  · rw [inner_sub_left,
      inner_const_w1pPartialDerivL_ofTestFunction_eq_zero hU_bdd c cLp hcLp j φ, sub_zero]
    exact hs.2 j φ

private lemma w1pPartialDerivL_restrictL {d : ℕ}
    {V U : Opens (EuclideanSpace ℝ (Fin d))} (hVU : V ≤ U)
    (j : Fin d) (w : W1p volume U 2) :
    w1pPartialDerivL (Ω := V) j (W1p.restrictL hVU w) =
      Wkp.restrictL hVU 0 (w1pPartialDerivL (Ω := U) j w) := by
  apply Lp.ext
  have hU_ae := (w1pPartialDerivL_apply_ae (Ω := U) j w).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU)))
  filter_upwards [w1pPartialDerivL_apply_ae (Ω := V) j (W1p.restrictL hVU w),
    W1p.gradient_restrictL_ae hVU w, Wkp.value_restrictL_ae hVU 0 (w1pPartialDerivL (Ω := U) j w),
    hU_ae] with x h1 h2 h3 h4
  rw [Wkp.value_zero, Wkp.value_zero] at h3
  rw [h1, h2, h3, h4]

private def testFunctionExtend {d : ℕ} {V U : Opens (EuclideanSpace ℝ (Fin d))} (hVU : V ≤ U)
    (φ : 𝓓(V, ℝ)) : 𝓓(U, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hVU)⟩

private lemma setIntegral_eq_setIntegral_of_subset_compl_eq_zero {d : ℕ}
    {V U : Set (EuclideanSpace ℝ (Fin d))} (hVU : V ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : ∀ x, x ∉ V → F x = 0) :
    ∫ x in V, F x = ∫ x in U, F x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h0).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ h0 x fun hxV ↦ hxU (hVU hxV)).symm

private lemma restrict_inner_gradient_ofTestFunction {d : ℕ}
    {V U : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : V ≤ U) (w : W1p volume U 2) (φ : 𝓓(V, ℝ)) :
    ⟪W1p.gradient (W1p.restrictL hVU w),
        W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ⟪W1p.gradient w,
        W1p.gradient (W1p.ofTestFunctionₗ volume U 2 (testFunctionExtend hVU φ))⟫_ℝ := by
  let Φ : 𝓓(U, ℝ) := testFunctionExtend hVU φ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := SetLike.coe_subset_coe.mpr hVU
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
      ⟪W1p.gradient (W1p.restrictL hVU w) x,
        W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x⟫_ℝ =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient w x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hVU w,
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [h1, W1p.gradient_ofTestFunctionₗ, h2]
  have hR : ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      ⟪W1p.gradient w x, W1p.gradient (W1p.ofTestFunctionₗ volume U 2 Φ) x⟫_ℝ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient w x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 Φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]; rfl
  rw [hL, hR]
  refine setIntegral_eq_setIntegral_of_subset_compl_eq_zero hV_sub fun x hxV ↦ ?_
  have hnx : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun hx ↦ hxV (φ.tsupport_subset hx)
  rw [gradient_of_notMem_tsupport hnx, inner_zero_right]

private lemma restrict_inner_partialDeriv_ofTestFunction {d : ℕ}
    {V U : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : V ≤ U) (p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin d) (φ : 𝓓(V, ℝ)) :
    ⟪Wkp.restrictL hVU 0 p,
        w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ⟪p, w1pPartialDerivL (Ω := U) j
        (W1p.ofTestFunctionₗ volume U 2 (testFunctionExtend hVU φ))⟫_ℝ := by
  let Φ : 𝓓(U, ℝ) := testFunctionExtend hVU φ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := SetLike.coe_subset_coe.mpr hVU
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
  have hL : ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
      ((Wkp.restrictL hVU 0 p : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) x *
      (w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
        (p : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [Wkp.value_restrictL_ae hVU 0 p,
      w1pPartialDerivL_apply_ae (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2 h3
    rw [Wkp.value_zero, Wkp.value_zero] at h1
    rw [h1, h2, W1p.gradient_ofTestFunctionₗ, h3]
  have hR : ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      (p : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (w1pPartialDerivL (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 Φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        (p : EuclideanSpace ℝ (Fin d) → ℝ) x *
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := U) j (W1p.ofTestFunctionₗ volume U 2 Φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 Φ] with x h1 h2
    rw [h1, W1p.gradient_ofTestFunctionₗ, h2]; rfl
  rw [hL, hR]
  refine setIntegral_eq_setIntegral_of_subset_compl_eq_zero hV_sub fun x hxV ↦ ?_
  have hnx : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun hx ↦ hxV (φ.tsupport_subset hx)
  rw [gradient_of_notMem_tsupport hnx, inner_zero_left, mul_zero]

private lemma restrict_inner_value_ofTestFunction {d : ℕ}
    {V U : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : V ≤ U) (g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : 𝓓(V, ℝ)) :
    ⟪Wkp.restrictL hVU 0 g, W1p.value (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
      ⟪g, W1p.value (W1p.ofTestFunctionₗ volume U 2 (testFunctionExtend hVU φ))⟫_ℝ := by
  let Φ : 𝓓(U, ℝ) := testFunctionExtend hVU φ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := SetLike.coe_subset_coe.mpr hVU
  rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
  have hL : ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
      ((Wkp.restrictL hVU 0 g : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) x *
      (W1p.value (W1p.ofTestFunctionₗ volume V 2 φ) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [Wkp.value_restrictL_ae hVU 0 g,
      testFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [Wkp.value_zero, Wkp.value_zero] at h1
    rw [h1, W1p.value_ofTestFunctionₗ, h2]
  have hR : ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      (g : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (W1p.value (W1p.ofTestFunctionₗ volume U 2 Φ) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        (g : EuclideanSpace ℝ (Fin d) → ℝ) x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 Φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]; rfl
  rw [hL, hR]
  refine setIntegral_eq_setIntegral_of_subset_compl_eq_zero hV_sub fun x hxV ↦ ?_
  have hnx : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun hx ↦ hxV (φ.tsupport_subset hx)
  rw [image_eq_zero_of_notMem_tsupport hnx, mul_zero]

/-- Restricting a weak Stokes solution to an open subdomain preserves `IsWeakStokesOn`. -/
public theorem IsWeakStokesOn.restrict {d : ℕ} {V U : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : V ≤ U)
    {f : Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn U f h u p) :
    IsWeakStokesOn V (fun j ↦ Wkp.restrictL hVU 0 (f j)) (Wkp.restrictL hVU 0 h)
      (fun j ↦ W1p.restrictL hVU (u j)) (Wkp.restrictL hVU 0 p) := by
  refine ⟨?_, fun j φ ↦ ?_⟩
  · have hsum : ∑ j : Fin d, w1pPartialDerivL (Ω := V) j (W1p.restrictL hVU (u j)) =
        Wkp.restrictL hVU 0 (∑ j : Fin d, w1pPartialDerivL (Ω := U) j (u j)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ w1pPartialDerivL_restrictL hVU j (u j)
    rw [hsum, hs.1]
  · rw [restrict_inner_gradient_ofTestFunction hVU (u j) φ,
      restrict_inner_partialDeriv_ofTestFunction hVU p j φ,
      restrict_inner_value_ofTestFunction hVU (f j) φ]
    exact hs.2 j (testFunctionExtend hVU φ)

/-- Subtracting the average of `p` on a bounded domain in `ℝ³` admitting a Bogovskii operator
yields an equivalent weak Stokes pressure bounded purely by `‖B‖ * (∑ ‖∇u_j‖ + ∑ ‖f_j‖)`. -/
public theorem IsWeakStokesOn.exists_sub_avg_pressure_bound
    {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 3))))
    {B : l2ZeroMeanSubmodule U →L[ℝ] SobolevH10Vec U}
    (hB : ∀ q : l2ZeroMeanSubmodule U, sobolevDivH10L (Ω := U) (B q) =
      (q : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {h : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3))))}
    (hs : IsWeakStokesOn U f h u p) :
    ∃ p₀ : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))),
      (p₀ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (U : Set _)]
        (fun x ↦ (p : EuclideanSpace ℝ (Fin 3) → ℝ) x -
          ⨍ y in (U : Set (EuclideanSpace ℝ (Fin 3))), (p : EuclideanSpace ℝ (Fin 3) → ℝ) y) ∧
      IsWeakStokesOn U f h u p₀ ∧
      ‖p₀‖ ≤ ‖B‖ * (∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖) := by
  let c : ℝ := ⨍ y in (U : Set (EuclideanSpace ℝ (Fin 3))),
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) y
  obtain ⟨p₀, hp₀_ae, hs₀⟩ := hs.sub_const_pressure hU_bdd c
  refine ⟨p₀, hp₀_ae, hs₀, ?_⟩
  have hM : 0 ≤ ∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖ := by positivity
  have hnecas := necas_inequality_of_bogovskii hU_bdd hB p hM fun v ↦ by
    have htest := hs.test_sobolevH10Vec v
    have heq : ∫ x in (U : Set (EuclideanSpace ℝ (Fin 3))),
        (p : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (sobolevDivH10L (Ω := U) v : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (∑ j : Fin 3, ⟪W1p.gradient (u j), W1p.gradient (v j : W1p volume U 2)⟫_ℝ) -
        ∑ j : Fin 3, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ := by
      rw [← inner_lp_eq_setIntegral_real]; linarith
    rw [heq]
    have h1 : |∑ j : Fin 3, ⟪W1p.gradient (u j), W1p.gradient (v j : W1p volume U 2)⟫_ℝ| ≤
        (∑ j : Fin 3, ‖W1p.gradient (u j)‖) * ‖v‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hvj : ‖W1p.gradient (v j : W1p volume U 2)‖ ≤ ‖v‖ :=
        (W1p.norm_gradient_le (v j : W1p volume U 2)).trans (PiLp.norm_apply_le v j)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hvj (norm_nonneg _))
    have h2 : |∑ j : Fin 3, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ| ≤
        (∑ j : Fin 3, ‖f j‖) * ‖v‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hvj : ‖W1p.value (v j : W1p volume U 2)‖ ≤ ‖v‖ :=
        (W1p.norm_value_le (v j : W1p volume U 2)).trans (PiLp.norm_apply_le v j)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hvj (norm_nonneg _))
    calc |(∑ j : Fin 3, ⟪W1p.gradient (u j), W1p.gradient (v j : W1p volume U 2)⟫_ℝ) -
            ∑ j : Fin 3, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ|
        ≤ |∑ j : Fin 3, ⟪W1p.gradient (u j), W1p.gradient (v j : W1p volume U 2)⟫_ℝ| +
            |∑ j : Fin 3, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ| := abs_sub _ _
      _ ≤ (∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖) * ‖v‖ := by
          rw [add_mul]; linarith
  have hnorm_eq : ‖p₀‖ = lpNorm (fun x ↦ (p : EuclideanSpace ℝ (Fin 3) → ℝ) x - c) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [lpNorm, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae hp₀_ae
  rw [hnorm_eq]
  exact hnecas

end WeakStokes

/-! ### Section 2: Quantitative $W^{2,2}$ and $W^{1,2}$ Assembly -/

section QuantitativeAssembly

private lemma norm_clm_le_sum_abs_inner {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖A‖ ≤ ∑ i : Fin d, ∑ j : Fin d,
      |⟪A (EuclideanSpace.basisFun (Fin d) ℝ i), EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ| := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun v ↦ ?_
  have hv : v = ∑ i : Fin d, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hAv : A v = ∑ i : Fin d, ⟪b i, v⟫_ℝ • A (b i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul A _ _
  have hcol : ∀ i : Fin d, ‖A (b i)‖ ≤ ∑ j : Fin d, |⟪A (b i), b j⟫_ℝ| := fun i ↦ by
    have h1 : A (b i) = ∑ j : Fin d, ⟪b j, A (b i)⟫_ℝ • b j := (b.sum_repr' (A (b i))).symm
    conv_lhs => rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one, real_inner_comm]
  rw [hAv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hvi : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
    simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) v
  calc |⟪b i, v⟫_ℝ| * ‖A (b i)‖
      ≤ ‖v‖ * (∑ j : Fin d, |⟪A (b i), b j⟫_ℝ|) :=
        mul_le_mul hvi (hcol i) (norm_nonneg _) (norm_nonneg v)
    _ = (∑ j : Fin d, |⟪A (b i), b j⟫_ℝ|) * ‖v‖ := mul_comm _ _

/-- Quantitative `W^{2,2}` assembly from componentwise weak derivatives of the gradient on `ℝ^d`. -/
public theorem exists_wkp2_norm_le_of_forall_hasWeakLineDerivOn {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume U 2)
    {C : Fin d → Fin d → ℝ}
    (h : ∀ i j : Fin d, ∃ g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))),
      ‖g‖ ≤ C i j ∧
      HasWeakLineDerivOn volume U
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin d) ℝ j⟫_ℝ)
        g (EuclideanSpace.basisFun (Fin d) ℝ i)) :
    ∃ W : Wkp volume U 2 2,
      Wkp.lowerOrder 1 W = u ∧ ‖Wkp.iteratedGradient 1 W‖ ≤ ∑ i : Fin d, ∑ j : Fin d, C i j := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  choose g hg_norm hg_weak using h
  obtain ⟨W, hW⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j ↦
    ⟨g i j, hg_weak i j⟩
  refine ⟨W, hW, ?_⟩
  have hcomp_ae : ∀ i j : Fin d,
      (fun x ↦ ⟪Wkp.iteratedGradient 1 W x (b i), b j⟫_ℝ) =ᵐ[volume.restrict (U : Set _)]
        (g i j : EuclideanSpace ℝ (Fin d) → ℝ) := fun i j ↦ by
    have hD : HasWeakLineDerivOn volume U (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ)
        (fun x ↦ ⟪Wkp.iteratedGradient 1 W x (b i), b j⟫_ℝ) (b i) := by
      have h0 := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
        (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
      rw [Wkp.iteratedGradient_zero, hW] at h0
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (b j)]
        using h0
    exact hD.ae_eq (hg_weak i j)
  let Gabs : Fin d → Fin d → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i j ↦ (Lp.memLp (g i j)).norm.toLp (fun x ↦ ‖(g i j : EuclideanSpace ℝ (Fin d) → ℝ) x‖)
  have hGabs_norm : ∀ i j, ‖Gabs i j‖ = ‖g i j‖ := fun i j ↦ by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
    exact Lp.aestronglyMeasurable (g i j)
  let S : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ∑ i : Fin d, ∑ j : Fin d, Gabs i j
  have hle_S : ‖Wkp.iteratedGradient 1 W‖ ≤ ‖S‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hsum_ae : (S : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, |(g i j : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
      have h1 : ∀ i : Fin d, ((∑ j : Fin d, Gabs i j : Lp ℝ 2 (volume.restrict (U : Set _))) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
          fun x ↦ ∑ j : Fin d, |(g i j : EuclideanSpace ℝ (Fin d) → ℝ) x| := fun i ↦ by
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ Gabs i j),
          ae_all_iff.mpr fun j ↦ (Lp.memLp (g i j)).norm.coeFn_toLp] with x hs hG
        rw [hs]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hG j, Real.norm_eq_abs]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ ∑ j : Fin d, Gabs i j),
        ae_all_iff.mpr h1] with x hs hi
      rw [hs]
      exact Finset.sum_congr rfl fun i _ ↦ hi i
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcomp_ae i j, hsum_ae]
      with x hcomp hS
    have hnn : 0 ≤ (S : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hS]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hS]
    refine (norm_clm_le_sum_abs_inner (Wkp.iteratedGradient 1 W x)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcomp i j]
  refine hle_S.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [hGabs_norm i j]
  exact hg_norm i j

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      have hx_nn : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs_nn : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs_nn
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have ih' := ih hs_nn
      nlinarith

/-- Bounds `‖W1p.gradient P‖` by the sum of `L²` norms of the coordinate partial derivatives. -/
public theorem norm_gradient_le_sum_partialDeriv {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin d))} (P : W1p volume V 2) :
    ‖W1p.gradient P‖ ≤ ∑ j : Fin d, ‖w1pPartialDerivL (Ω := V) j P‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [← sum_norm_sq_w1pPartialDerivL_eq P]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ norm_nonneg _

/-- Quantitative `H¹` pressure extraction: if a weak Stokes solution `(u, p)` on `V ⊆ ℝ^d` has
`u_j ∈ W^{2,2}(V)`, then `p ∈ W^{1,2}(V)` with `‖∇p‖ ≤ ∑_j (‖f_j‖ + d * ‖D²u_j‖)`. -/
public theorem exists_w1p_pressure_of_wkp2 {d : ℕ} {V : Opens (EuclideanSpace ℝ (Fin d))}
    {f : Fin d → Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))}
    {h : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))}
    {u : Fin d → W1p volume V 2}
    {p : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : IsWeakStokesOn V f h u p)
    (W : Fin d → Wkp volume V 2 2) (hW : ∀ j : Fin d, Wkp.lowerOrder 1 (W j) = u j) :
    ∃ P : W1p volume V 2,
      W1p.value P = p ∧
      ‖W1p.gradient P‖ ≤ ∑ j : Fin d, (‖f j‖ + (d : ℝ) * ‖Wkp.iteratedGradient 1 (W j)‖) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let diagL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    fun k ↦ (innerSL ℝ (b k)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (b k))
  let g : Fin d → Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun j ↦ f j + ∑ k : Fin d, (diagL k).compLp (Wkp.iteratedGradient 1 (W j))
  have hg_norm : ∀ j : Fin d, ‖g j‖ ≤ ‖f j‖ + (d : ℝ) * ‖Wkp.iteratedGradient 1 (W j)‖ :=
    fun j ↦ by
      have hdiag_le : ∀ k : Fin d, ‖(diagL k).compLp (Wkp.iteratedGradient 1 (W j))‖ ≤
          ‖Wkp.iteratedGradient 1 (W j)‖ := fun k ↦ by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(diagL k).coeFn_compLp (Wkp.iteratedGradient 1 (W j))] with x hx
        rw [hx, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.apply_apply, Real.norm_eq_abs]
        have h1 := abs_real_inner_le_norm (b k) (Wkp.iteratedGradient 1 (W j) x (b k))
        have h2 := (Wkp.iteratedGradient 1 (W j) x).le_opNorm (b k)
        have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
        rw [hbk, one_mul] at h1
        rw [hbk, mul_one] at h2
        exact h1.trans h2
      calc ‖g j‖ ≤ ‖f j‖ + ∑ k : Fin d, ‖(diagL k).compLp (Wkp.iteratedGradient 1 (W j))‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ ‖f j‖ + ∑ _k : Fin d, ‖Wkp.iteratedGradient 1 (W j)‖ :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hdiag_le k)
        _ = ‖f j‖ + (d : ℝ) * ‖Wkp.iteratedGradient 1 (W j)‖ := by simp
  have hg_weak : ∀ j : Fin d, HasWeakLineDerivOn volume V p (g j) (b j) := fun j ↦ by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, Lp.locallyIntegrableOn p one_le_two,
      Lp.locallyIntegrableOn (g j) one_le_two, fun φ ↦ ?_⟩
    have hφd : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      φ.contDiff.differentiable (by simp)
    have hst := hs.2 j φ
    have hV_sub : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ V := φ.tsupport_subset
    have hp_int : ⟪p, w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (b j) •
          (p : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [inner_lp_eq_setIntegral_real]
      have h1 : ∫ x in (V : Set _), (p : _ → ℝ) x *
          (w1pPartialDerivL (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ) : _ → ℝ) x =
          ∫ x in (V : Set _), lineDeriv ℝ (φ : _ → ℝ) x (b j) • (p : _ → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [w1pPartialDerivL_apply_ae (Ω := V) j (W1p.ofTestFunctionₗ volume V 2 φ),
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
        rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2, smul_eq_mul, mul_comm,
          (hφd x).lineDeriv_eq_fderiv, inner_gradient_left]
        exact congrArg (fun v ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (p : _ → ℝ) x)
          (EuclideanSpace.basisFun_apply (Fin d) ℝ j).symm
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul]
    have hf_int : ⟪f j, W1p.value (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • (f j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [inner_lp_eq_setIntegral_real]
      have h1 : ∫ x in (V : Set _), (f j : _ → ℝ) x *
          (W1p.value (W1p.ofTestFunctionₗ volume V 2 φ) : _ → ℝ) x =
          ∫ x in (V : Set _), (φ : _ → ℝ) x • (f j : _ → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.value_ofTestFunctionₗ, hx, smul_eq_mul, mul_comm]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul]
    have hD_weak : ∀ k : Fin d, HasWeakLineDerivOn volume V
        (fun x ↦ ⟪W1p.gradient (u j) x, b k⟫_ℝ)
        ((diagL k).compLp (Wkp.iteratedGradient 1 (W j))) (b k) := fun k ↦ by
      have h0 := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 (W j)).clm_comp
        (innerSL ℝ (b k))).hasWeakLineDerivOn (b k)
      rw [Wkp.iteratedGradient_zero, hW j] at h0
      refine (h0.congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [innerSL_apply_apply, real_inner_comm (b k)])).congr_ae_deriv ?_
      filter_upwards [(diagL k).coeFn_compLp (Wkp.iteratedGradient 1 (W j))] with x hx
      rw [hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    have hgrad_int : ⟪W1p.gradient (u j), W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
        -∑ k : Fin d, ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          ((diagL k).compLp (Wkp.iteratedGradient 1 (W j)) : _ → ℝ) x := by
      have h1 : ⟪W1p.gradient (u j), W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
          ∫ x in (V : Set _), ∑ k : Fin d, lineDeriv ℝ (φ : _ → ℝ) x (b k) •
            ⟪W1p.gradient (u j) x, b k⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, ← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(hφd x).lineDeriv_eq_fderiv, ← inner_gradient_left, smul_eq_mul,
          real_inner_comm (b k) (∇ (φ : _ → ℝ) x), real_inner_comm (b k), mul_comm]
      have hint_k : ∀ k : Fin d, Integrable
          (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (b k) • ⟪W1p.gradient (u j) x, b k⟫_ℝ) volume :=
        fun k ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn
          (hD_weak k).locallyIntegrableOn φ (b k)
      rw [h1, integral_finsetSum Finset.univ (fun k _ ↦ (hint_k k).integrableOn),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul]]
      exact (hD_weak k).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hg_int : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • (g j : _ → ℝ) x =
        (∫ x, (φ : _ → ℝ) x • (f j : _ → ℝ) x) +
        ∑ k : Fin d, ∫ x, (φ : _ → ℝ) x •
          ((diagL k).compLp (Wkp.iteratedGradient 1 (W j)) : _ → ℝ) x := by
      have hg_ae : (g j : _ → ℝ) =ᵐ[volume.restrict (V : Set _)]
          fun x ↦ (f j : _ → ℝ) x + ∑ k : Fin d,
            ((diagL k).compLp (Wkp.iteratedGradient 1 (W j)) : _ → ℝ) x := by
        filter_upwards [Lp.coeFn_add (f j)
            (∑ k : Fin d, (diagL k).compLp (Wkp.iteratedGradient 1 (W j))),
          Lp.coeFn_fun_finsetSum Finset.univ
            (fun k ↦ (diagL k).compLp (Wkp.iteratedGradient 1 (W j)))] with x h1 h2
        rw [h1, Pi.add_apply, h2]
      have hIntF : Integrable (fun x ↦ (φ : _ → ℝ) x • (f j : _ → ℝ) x) volume :=
        φ.integrable_smul (Lp.locallyIntegrableOn (f j) one_le_two)
      have hIntD : ∀ k : Fin d, Integrable (fun x ↦ (φ : _ → ℝ) x •
          ((diagL k).compLp (Wkp.iteratedGradient 1 (W j)) : _ → ℝ) x) volume :=
        fun k ↦ φ.integrable_smul (Lp.locallyIntegrableOn _ one_le_two)
      have hcongr : ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • (g j : EuclideanSpace ℝ (Fin d) → ℝ) x =
          ∫ x in (V : Set (EuclideanSpace ℝ (Fin d))),
            ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x • (f j : EuclideanSpace ℝ (Fin d) → ℝ) x +
              ∑ k : Fin d, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
                ((diagL k).compLp (Wkp.iteratedGradient 1 (W j)) : _ → ℝ) x) :=
        integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx, smul_add, Finset.smul_sum])
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set _)) fun x hxV ↦ by
            rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul],
        hcongr, integral_add hIntF.integrableOn
          (integrable_finsetSum _ fun k _ ↦ (hIntD k).integrableOn),
        integral_finsetSum _ fun k _ ↦ (hIntD k).integrableOn,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul]]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxV (hV_sub hx)), zero_smul]
    linarith
  obtain ⟨P, hP⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b p 0 fun j ↦
    ⟨g j, by simpa only [Wkp.value_zero] using hg_weak j⟩
  have hPval : W1p.value P = p := (Wkp.value_one P).symm.trans hP
  refine ⟨P, hPval, (norm_gradient_le_sum_partialDeriv P).trans (Finset.sum_le_sum fun j _ ↦ ?_)⟩
  have hPj : w1pPartialDerivL (Ω := V) j P = g j := by
    apply Lp.ext
    have h1 : HasWeakLineDerivOn volume V p (w1pPartialDerivL (Ω := V) j P) (b j) := by
      have h0 := (W1p.hasWeakFDerivOn P).hasWeakLineDerivOn (b j)
      rw [hPval] at h0
      refine h0.congr_ae_deriv ?_
      filter_upwards [w1pPartialDerivL_apply_ae (Ω := V) j P] with x hx
      rw [hx, innerSL_apply_apply]
      exact congrArg (inner ℝ (W1p.gradient P x)) (EuclideanSpace.basisFun_apply (Fin d) ℝ j)
    exact h1.ae_eq (hg_weak j)
  rw [hPj]
  exact hg_norm j

end QuantitativeAssembly

end PaperLib.Analysis.StokesOseenExterior
