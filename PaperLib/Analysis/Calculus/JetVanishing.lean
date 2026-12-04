/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# First- and Second-Order Jet Vanishing Lemmas on Normed Spaces

Provides closure properties for functions whose value and first (and second) Fréchet derivatives
vanish at a point `z₀` in a normed vector space over a nontrivially normed field `𝕜`:
- `PaperLib.vanish1_smul`, `PaperLib.vanish2_smul`: scalar multiplication by a vanishing scalar
  function preserves 1-jet and 2-jet vanishing.
- `PaperLib.vanish1_comp`, `PaperLib.vanish2_comp`: composition with a `C^1` or `C^2` map
  preserves 1-jet and 2-jet vanishing.
- `PaperLib.vanish1_sum`, `PaperLib.vanish2_sum`: finite sums preserve 1-jet and 2-jet vanishing.
-/

noncomputable section

open Filter Topology

namespace PaperLib

section JetVanishing

variable {𝕜 V₁ V₂ V₃ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁]
  [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
  [NormedAddCommGroup V₃] [NormedSpace 𝕜 V₃]

/-- If `f : V₁ → 𝕜` vanishes to order 1 at `z₀` and `g : V₁ → V₂` is differentiable at `z₀`, then
`fun z ↦ f z • g z` vanishes to order 1 at `z₀`. -/
public theorem vanish1_smul {f : V₁ → 𝕜} {g : V₁ → V₂} {z₀ : V₁}
    (hf_d : DifferentiableAt 𝕜 f z₀) (hg_d : DifferentiableAt 𝕜 g z₀)
    (hf0 : f z₀ = 0) (hf1 : fderiv 𝕜 f z₀ = 0) :
    f z₀ • g z₀ = 0 ∧ fderiv 𝕜 (fun z ↦ f z • g z) z₀ = 0 := by
  refine ⟨by rw [hf0, zero_smul], ?_⟩
  have h := (hf_d.hasFDerivAt.smul hg_d.hasFDerivAt).fderiv
  change fderiv 𝕜 (fun z ↦ f z • g z) z₀ = _ at h
  rw [h, hf0, hf1]
  simp

/-- If `f : V₁ → 𝕜` and `g : V₁ → V₂` are `C^2` at `z₀` and `f` vanishes to order 2 at `z₀`, then
`fun z ↦ f z • g z` vanishes to order 2 at `z₀`. -/
public theorem vanish2_smul {f : V₁ → 𝕜} {g : V₁ → V₂} {z₀ : V₁}
    (hf_cd : ContDiffAt 𝕜 2 f z₀) (hg_cd : ContDiffAt 𝕜 2 g z₀)
    (hf0 : f z₀ = 0) (hf1 : fderiv 𝕜 f z₀ = 0) (hf2 : fderiv 𝕜 (fderiv 𝕜 f) z₀ = 0) :
    f z₀ • g z₀ = 0 ∧ fderiv 𝕜 (fun z ↦ f z • g z) z₀ = 0 ∧
      fderiv 𝕜 (fderiv 𝕜 (fun z ↦ f z • g z)) z₀ = 0 := by
  have h1 := vanish1_smul (hf_cd.differentiableAt (by norm_num))
    (hg_cd.differentiableAt (by norm_num)) hf0 hf1
  refine ⟨h1.1, h1.2, ?_⟩
  obtain ⟨U, hU_nhds, hfU⟩ := hf_cd.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV_nhds, hgV⟩ := hg_cd.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp (Filter.inter_mem hU_nhds hV_nhds)
  have hfev : fderiv 𝕜 (fun z ↦ f z • g z) =ᶠ[𝓝 z₀]
      fun z ↦ f z • fderiv 𝕜 g z + (fderiv 𝕜 f z).smulRight (g z) := by
    filter_upwards [hW_open.mem_nhds hzW] with z hz
    have hfd := ((hfU.mono (hW_sub.trans Set.inter_subset_left)).contDiffAt
      (hW_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hgd := ((hgV.mono (hW_sub.trans Set.inter_subset_right)).contDiffAt
      (hW_open.mem_nhds hz)).differentiableAt (by norm_num)
    exact (hfd.hasFDerivAt.smul hgd.hasFDerivAt).fderiv
  rw [hfev.fderiv_eq]
  have hd_f' : DifferentiableAt 𝕜 (fderiv 𝕜 f) z₀ :=
    (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_g : DifferentiableAt 𝕜 g z₀ := hg_cd.differentiableAt (by norm_num)
  have hd_f : DifferentiableAt 𝕜 f z₀ := hf_cd.differentiableAt (by norm_num)
  have hd_g' : DifferentiableAt 𝕜 (fderiv 𝕜 g) z₀ :=
    (hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let B : (V₁ →L[𝕜] 𝕜) →L[𝕜] V₂ →L[𝕜] (V₁ →L[𝕜] V₂) := ContinuousLinearMap.smulRightL 𝕜 V₁ V₂
  have hterm1 : HasFDerivAt (fun z ↦ f z • fderiv 𝕜 g z)
      (0 : V₁ →L[𝕜] (V₁ →L[𝕜] V₂)) z₀ := by
    have h := hd_f.hasFDerivAt.smul hd_g'.hasFDerivAt
    have h0' : f z₀ • fderiv 𝕜 (fderiv 𝕜 g) z₀ + (fderiv 𝕜 f z₀).smulRight (fderiv 𝕜 g z₀) =
        (0 : V₁ →L[𝕜] (V₁ →L[𝕜] V₂)) := by
      ext v w; simp [hf0, hf1]
    rw [h0'] at h
    exact h
  have hterm2 : HasFDerivAt (fun z ↦ B (fderiv 𝕜 f z) (g z))
      (0 : V₁ →L[𝕜] (V₁ →L[𝕜] V₂)) z₀ := by
    have h := (B.hasFDerivAt.comp z₀ hd_f'.hasFDerivAt).clm_apply hd_g.hasFDerivAt
    change HasFDerivAt (fun z ↦ B (fderiv 𝕜 f z) (g z))
      ((B (fderiv 𝕜 f z₀)).comp (fderiv 𝕜 g z₀) +
        ((B.comp (fderiv 𝕜 (fderiv 𝕜 f) z₀)).flip (g z₀))) z₀ at h
    have h0' : (B (fderiv 𝕜 f z₀)).comp (fderiv 𝕜 g z₀) +
        ((B.comp (fderiv 𝕜 (fderiv 𝕜 f) z₀)).flip (g z₀)) = (0 : V₁ →L[𝕜] (V₁ →L[𝕜] V₂)) := by
      ext v w; simp [hf1, hf2, B]
    rw [h0'] at h
    exact h
  have hadd := (hterm1.add hterm2).fderiv
  change fderiv 𝕜 (fun z ↦ f z • fderiv 𝕜 g z + (fderiv 𝕜 f z).smulRight (g z)) z₀ = 0 + 0 at hadd
  exact hadd.trans (add_zero 0)

/-- If `f : V₂ → V₃` vanishes to order 1 at `ψ z₀` and `ψ : V₁ → V₂` is differentiable at `z₀`,
then `f ∘ ψ` vanishes to order 1 at `z₀`. -/
public theorem vanish1_comp {f : V₂ → V₃} {ψ : V₁ → V₂} {z₀ : V₁}
    (hf_d : DifferentiableAt 𝕜 f (ψ z₀)) (hψ_d : DifferentiableAt 𝕜 ψ z₀)
    (hf0 : f (ψ z₀) = 0) (hf1 : fderiv 𝕜 f (ψ z₀) = 0) :
    f (ψ z₀) = 0 ∧ fderiv 𝕜 (f ∘ ψ) z₀ = 0 := by
  refine ⟨hf0, ?_⟩
  rw [(hf_d.hasFDerivAt.comp z₀ hψ_d.hasFDerivAt).fderiv, hf1, ContinuousLinearMap.zero_comp]

/-- If `f : V₂ → V₃` is `C^2` at `ψ z₀` and vanishes to order 2 there, and `ψ : V₁ → V₂` is
`C^2` at `z₀`, then `f ∘ ψ` vanishes to order 2 at `z₀`. -/
public theorem vanish2_comp {f : V₂ → V₃} {ψ : V₁ → V₂} {z₀ : V₁}
    (hf_cd : ContDiffAt 𝕜 2 f (ψ z₀)) (hψ_cd : ContDiffAt 𝕜 2 ψ z₀)
    (hf0 : f (ψ z₀) = 0) (hf1 : fderiv 𝕜 f (ψ z₀) = 0)
    (hf2 : fderiv 𝕜 (fderiv 𝕜 f) (ψ z₀) = 0) :
    f (ψ z₀) = 0 ∧ fderiv 𝕜 (f ∘ ψ) z₀ = 0 ∧ fderiv 𝕜 (fderiv 𝕜 (f ∘ ψ)) z₀ = 0 := by
  have h1 := vanish1_comp (hf_cd.differentiableAt (by norm_num))
    (hψ_cd.differentiableAt (by norm_num)) hf0 hf1
  refine ⟨h1.1, h1.2, ?_⟩
  obtain ⟨U, hU_nhds, hfU⟩ := hf_cd.contDiffOn le_rfl (by simp)
  obtain ⟨U', hU'_sub, hU'_open, hψU'⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨V, hV_nhds, hψV⟩ := hψ_cd.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hψ_cd.continuousAt.preimage_mem_nhds (hU'_open.mem_nhds hψU')) hV_nhds)
  have hfev : fderiv 𝕜 (f ∘ ψ) =ᶠ[𝓝 z₀]
      fun z ↦ ContinuousLinearMap.compL 𝕜 V₁ V₂ V₃ (fderiv 𝕜 f (ψ z)) (fderiv 𝕜 ψ z) := by
    filter_upwards [hW_open.mem_nhds hzW] with z hz
    have hfd : DifferentiableAt 𝕜 f (ψ z) :=
      ((hfU.mono hU'_sub).contDiffAt (hU'_open.mem_nhds (hW_sub hz).1)).differentiableAt
        (by norm_num)
    have hψd : DifferentiableAt 𝕜 ψ z :=
      ((hψV.mono (hW_sub.trans Set.inter_subset_right)).contDiffAt
        (hW_open.mem_nhds hz)).differentiableAt (by norm_num)
    exact (hfd.hasFDerivAt.comp z hψd.hasFDerivAt).fderiv
  rw [hfev.fderiv_eq]
  have hd_f' : DifferentiableAt 𝕜 (fderiv 𝕜 f) (ψ z₀) :=
    (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_ψ : DifferentiableAt 𝕜 ψ z₀ := hψ_cd.differentiableAt (by norm_num)
  have hd_ψ' : DifferentiableAt 𝕜 (fderiv 𝕜 ψ) z₀ :=
    (hψ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let B := ContinuousLinearMap.compL 𝕜 V₁ V₂ V₃
  have hderiv := ((B.hasFDerivAt.comp z₀ (hd_f'.hasFDerivAt.comp z₀ hd_ψ.hasFDerivAt)).clm_apply
    hd_ψ'.hasFDerivAt).fderiv
  change fderiv 𝕜 (fun z ↦ B (fderiv 𝕜 f (ψ z)) (fderiv 𝕜 ψ z)) z₀ = _ at hderiv
  rw [hderiv]
  ext v w
  simp [hf1, hf2, B]

/-- A finite sum of functions vanishing to order 1 at `z₀` vanishes to order 1 at `z₀`. -/
public theorem vanish1_sum {ι : Type*} {s : Finset ι} {F : ι → V₁ → V₂} {z₀ : V₁}
    (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (F i) z₀)
    (h0 : ∀ i ∈ s, F i z₀ = 0) (h1 : ∀ i ∈ s, fderiv 𝕜 (F i) z₀ = 0) :
    (∑ i ∈ s, F i z₀ = 0) ∧ fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z) z₀ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest := ih (fun i hi ↦ hd i (by simp [hi])) (fun i hi ↦ h0 i (by simp [hi]))
      (fun i hi ↦ h1 i (by simp [hi]))
    have hd_a := hd a (by simp)
    have hd_s : DifferentiableAt 𝕜 (fun z ↦ ∑ i ∈ s, F i z) z₀ :=
      DifferentiableAt.fun_sum fun i hi ↦ hd i (by simp [hi])
    have hEq : (fun z ↦ ∑ i ∈ insert a s, F i z) = fun z ↦ F a z + ∑ i ∈ s, F i z :=
      funext fun z ↦ Finset.sum_insert ha
    refine ⟨by rw [Finset.sum_insert ha, h0 a (by simp), hrest.1, add_zero], ?_⟩
    have hadd := (hd_a.hasFDerivAt.add hd_s.hasFDerivAt).fderiv
    change fderiv 𝕜 (fun z ↦ F a z + ∑ i ∈ s, F i z) z₀ = _ at hadd
    rw [hEq, hadd, h1 a (by simp), hrest.2, add_zero]

/-- A finite sum of `C^2` functions vanishing to order 2 at `z₀` vanishes to order 2 at `z₀`. -/
public theorem vanish2_sum {ι : Type*} {s : Finset ι} {F : ι → V₁ → V₂} {z₀ : V₁}
    (hcd : ∀ i ∈ s, ContDiffAt 𝕜 2 (F i) z₀)
    (h0 : ∀ i ∈ s, F i z₀ = 0) (h1 : ∀ i ∈ s, fderiv 𝕜 (F i) z₀ = 0)
    (h2 : ∀ i ∈ s, fderiv 𝕜 (fderiv 𝕜 (F i)) z₀ = 0) :
    (∑ i ∈ s, F i z₀ = 0) ∧ fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z) z₀ = 0 ∧
      fderiv 𝕜 (fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z)) z₀ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest := ih (fun i hi ↦ hcd i (by simp [hi])) (fun i hi ↦ h0 i (by simp [hi]))
      (fun i hi ↦ h1 i (by simp [hi])) (fun i hi ↦ h2 i (by simp [hi]))
    have hcd_a : ContDiffAt 𝕜 2 (F a) z₀ := hcd a (by simp)
    have hcd_s : ContDiffAt 𝕜 2 (fun z ↦ ∑ i ∈ s, F i z) z₀ :=
      ContDiffAt.sum fun i hi ↦ hcd i (by simp [hi])
    have hEq : (fun z ↦ ∑ i ∈ insert a s, F i z) = fun z ↦ F a z + ∑ i ∈ s, F i z :=
      funext fun z ↦ Finset.sum_insert ha
    have hadd1 := ((hcd_a.differentiableAt (by norm_num)).hasFDerivAt.add
      (hcd_s.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv 𝕜 (fun z ↦ F a z + ∑ i ∈ s, F i z) z₀ = _ at hadd1
    refine ⟨by rw [Finset.sum_insert ha, h0 a (by simp), hrest.1, add_zero],
      by rw [hEq, hadd1, h1 a (by simp), hrest.2.1, add_zero], ?_⟩
    rw [hEq]
    obtain ⟨U, hU_nhds, hU_cd⟩ := hcd_a.contDiffOn le_rfl (by simp)
    obtain ⟨V, hV_nhds, hV_cd⟩ := hcd_s.contDiffOn le_rfl (by simp)
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp (Filter.inter_mem hU_nhds hV_nhds)
    have hfev : fderiv 𝕜 (fun z ↦ F a z + ∑ i ∈ s, F i z) =ᶠ[𝓝 z₀]
        fun z ↦ fderiv 𝕜 (F a) z + fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z) z := by
      filter_upwards [hW_open.mem_nhds hzW] with z hz
      have hd1 := ((hU_cd.mono (hW_sub.trans Set.inter_subset_left)).contDiffAt
        (hW_open.mem_nhds hz)).differentiableAt (by norm_num)
      have hd2 := ((hV_cd.mono (hW_sub.trans Set.inter_subset_right)).contDiffAt
        (hW_open.mem_nhds hz)).differentiableAt (by norm_num)
      exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    rw [hfev.fderiv_eq]
    have hd1' : DifferentiableAt 𝕜 (fderiv 𝕜 (F a)) z₀ :=
      (hcd_a.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd2' : DifferentiableAt 𝕜 (fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z)) z₀ :=
      (hcd_s.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hadd2 := (hd1'.hasFDerivAt.add hd2'.hasFDerivAt).fderiv
    change fderiv 𝕜 (fun z ↦ fderiv 𝕜 (F a) z + fderiv 𝕜 (fun z ↦ ∑ i ∈ s, F i z) z) z₀ = _
      at hadd2
    rw [hadd2, h2 a (by simp), hrest.2.2, add_zero]

end JetVanishing

end PaperLib

end
