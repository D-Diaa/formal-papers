/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# $C^1 \cap H^2$ Coordinate Regularity on Whole-Space Sobolev Spaces

Defines the $C^1 \cap H^2$ coordinate representability predicate `PaperLib.Sobolev.HasC1H2CoordRep`
on whole-space Sobolev functions $u \in H_0^1(\mathbb{R}^N) = W_0^{1,2}(\mathbb{R}^N)$, establishes
compatibility with the canonical second-order Sobolev space `TauCeti.Wkp volume ⊤ 2 2`
($H^2(\mathbb{R}^N)$), and provides unconditional positive ($u = 0$) and negative ($N \ge 1$)
witnesses showing $H^1(\mathbb{R}^N) \not\subseteq C^1 \cap H^2$.

## Main declarations

* `PaperLib.Sobolev.HasC1H2CoordRep`: existence of a $C^1(\mathbb{R}^N)$ representative whose
  coordinate partial derivatives admit weak partial derivatives in $L^2(\mathbb{R}^N)$.
* `PaperLib.Sobolev.hasC1H2CoordRep_of_wkp`: any function in $W^{2,2}(\mathbb{R}^N)$ admitting a
  $C^1(\mathbb{R}^N)$ representative satisfies `HasC1H2CoordRep`.
* `PaperLib.Sobolev.hasC1H2CoordRep_zero`, `PaperLib.Sobolev.exists_not_hasC1H2CoordRep`:
  positive ($u = 0$) and negative ($N \ge 1$) witnesses.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, Chapter 9 (DOI: `10.1007/978-0-387-70914-7`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Chapter 5
  (DOI: `10.1090/gsm/019`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-- Existence of a $C^1(\mathbb{R}^N)$ representative $u_{\mathrm{rep}}$ of
$u \in H_0^1(\mathbb{R}^N)$ whose coordinate partial derivatives admit weak partial derivatives
$g_{ij} \in L^2(\mathbb{R}^N)$ for all $i, j \in \mathrm{Fin}\,N$, expressed via
`TauCeti.HasWeakLineDerivOn`. -/
@[expose] def HasC1H2CoordRep {N : ℕ} (u : H₀¹(⊤Ω[N])) : Prop :=
  ∃ u_rep : ℝ^[N] → ℝ,
    ContDiff ℝ 1 u_rep ∧
    ((W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep) ∧
    ∀ i j : Fin N, ∃ g : ℝ^[N] → ℝ,
      MemLp g 2 volume ∧
      HasWeakLineDerivOn volume ⊤Ω[N]
        (fun x ↦ fderiv ℝ u_rep x (PiLp.single 2 i 1)) g (PiLp.single 2 j 1)

/-- Positive witness for `HasC1H2CoordRep`: $0 \in H_0^1(\mathbb{R}^N)$ admits the zero $C^1$
representative with zero weak Hessian. -/
@[simp]
theorem hasC1H2CoordRep_zero (N : ℕ) : HasC1H2CoordRep (0 : H₀¹(⊤Ω[N])) := by
  refine ⟨0, contDiff_const, ?_, fun i j ↦ ⟨0, MemLp.zero, ?_⟩⟩
  · rw [Submodule.coe_zero, W1p.value_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  · have hzero : (fun x : ℝ^[N] ↦ fderiv ℝ (0 : ℝ^[N] → ℝ) x (PiLp.single 2 i 1)) = 0 := by
      ext x
      change fderiv ℝ (fun _ : ℝ^[N] ↦ (0 : ℝ)) x (PiLp.single 2 i 1) = 0
      simp
    rw [hzero]
    exact hasWeakLineDerivOn_zero

/-- Unconditional negative witness for `HasC1H2CoordRep` in dimension $N \ge 1$: the positive part
of a smooth compactly supported ramp $(x_0 b(x))_+$ lies in $H_0^1(\mathbb{R}^N)$ but has a corner
at the origin and hence admits no $C^1(\mathbb{R}^N)$ representative. -/
theorem exists_not_hasC1H2CoordRep {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : H₀¹(⊤Ω[N]), ¬ HasC1H2CoordRep u := by
  let b : ContDiffBump (0 : ℝ^[N]) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : ℝ^[N] → ℝ := fun x ↦ x ⟨0, hN⟩ * b x
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).contDiff.mul b.contDiff
  have hg_supp : HasCompactSupport g := b.hasCompactSupport.mul_left
  let φ : 𝓓(⊤Ω[N], ℝ) := ⟨g, hg_cd, hg_supp, by simp⟩
  let v : H¹(⊤Ω[N]) := W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ
  have hv0 : v ∈ w1p0Submodule volume ⊤Ω[N] 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let u : H₀¹(⊤Ω[N]) := ⟨W1p.posPart h2 v, W1p.posPart_mem_w1p0Submodule h2 hv0⟩
  refine ⟨u, ?_⟩
  rintro ⟨u_rep, hcd, hae, _⟩
  have hpos_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ max (g x) 0 := by
    have h1 := Lp.coeFn_posPart (W1p.value v)
    have h2' := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2) φ
    simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2'
    filter_upwards [h1, h2'] with x hx1 hx2
    change W1p.value (W1p.posPart h2 v) x = max (g x) 0
    rw [W1p.value_posPart, hx1, hx2]
    rfl
  have heq : u_rep = fun x ↦ max (g x) 0 :=
    Measure.eq_of_ae_eq (hae.symm.trans hpos_ae) hcd.continuous
      (hg_cd.continuous.max continuous_const)
  let e₀ : ℝ^[N] := PiLp.single 2 ⟨0, hN⟩ 1
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ u_rep (t • e₀)) 0 :=
    ((hcd.differentiable one_ne_zero).differentiableAt).comp 0
      (differentiableAt_id.smul_const e₀)
  have hval_small : ∀ t : ℝ, |t| ≤ 1 → u_rep (t • e₀) = max t 0 := by
    intro t ht
    rw [heq]
    have hmem : t • e₀ ∈ closedBall (0 : ℝ^[N]) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have he : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      rw [he, mul_one]; exact ht
    have hb1 : b (t • e₀) = 1 := b.one_of_mem_closedBall hmem
    have hcoord : (t • e₀) ⟨0, hN⟩ = t := by simp [e₀]
    simp [g, hb1, hcoord]
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ u_rep (t • e₀)) 0 (Iic 0) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic 0) 0 := hasDerivWithinAt_const 0 _ 0
    refine h0.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
    filter_upwards [Icc_mem_nhdsLE (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [hval_small t (abs_le.mpr ⟨ht.1, ht.2.trans zero_le_one⟩), max_eq_right ht.2]
  have hright : HasDerivWithinAt (fun t : ℝ ↦ u_rep (t • e₀)) 1 (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Ici 0) 0 := hasDerivWithinAt_id 0 _
    refine h1.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
    filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht
    rw [hval_small t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩), max_eq_left ht.1]
  have hd0 : deriv (fun t : ℝ ↦ u_rep (t • e₀)) 0 = 0 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hd1 : deriv (fun t : ℝ ↦ u_rep (t • e₀)) 0 = 1 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  linarith

/-- Any $H_0^1(\mathbb{R}^N)$ function agreeing a.e. with a `TauCeti.Wkp volume ⊤Ω[N] 2 2`
element and admitting a $C^1(\mathbb{R}^N)$ representative satisfies `HasC1H2CoordRep`. -/
theorem hasC1H2CoordRep_of_wkp {N : ℕ} {u : H₀¹(⊤Ω[N])}
    (U : Wkp (volume : Measure ℝ^[N]) ⊤Ω[N] 2 2)
    (hU : (Wkp.value 2 U : ℝ^[N] → ℝ) =ᵐ[volume] W1p.value (u : H¹(⊤Ω[N])))
    {u_rep : ℝ^[N] → ℝ} (hcd : ContDiff ℝ 1 u_rep)
    (hae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] u_rep) :
    HasC1H2CoordRep u := by
  refine ⟨u_rep, hcd, hae, fun i j ↦ ?_⟩
  let ei : ℝ^[N] := PiLp.single 2 i 1
  let ej : ℝ^[N] := PiLp.single 2 j 1
  obtain ⟨d, hd_wd, _⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U ei
  have hrep_wd : HasWeakLineDerivOn volume ⊤Ω[N] u_rep
      (fun x ↦ fderiv ℝ u_rep x ei) ei := by
    have hfd := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[N]) hcd.contDiffOn
    exact (hfd.hasWeakLineDerivOn ei).congr_ae_deriv (Eventually.of_forall fun _ ↦ by
      simp only [innerSL_apply_apply, inner_gradient_left])
  have hae_U : (Wkp.value 2 U : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]] u_rep := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hU.trans hae
  have hd_eq : (W1p.value d : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]]
      fun x ↦ fderiv ℝ u_rep x ei :=
    (hd_wd.congr_ae hae_U).ae_eq hrep_wd
  have hg_wd : HasWeakLineDerivOn volume ⊤Ω[N] (W1p.value d)
      (fun x ↦ ⟪W1p.gradient d x, ej⟫_ℝ) ej := by
    simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn d).hasWeakLineDerivOn ej
  have hg_mem : MemLp (fun x : ℝ^[N] ↦ ⟪W1p.gradient d x, ej⟫_ℝ) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient d)).inner_const ej
  exact ⟨fun x ↦ ⟪W1p.gradient d x, ej⟫_ℝ, hg_mem, hg_wd.congr_ae hd_eq⟩

end PaperLib.Sobolev
