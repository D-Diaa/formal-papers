/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hadamard Global Inverse Theorems via Path Lifting and Growth Bounds

This module establishes global $C^n$ inverse function theorems ($1 \le n \le \omega$) between
real Banach spaces $E$ and $F$ via path lifting and the monodromy theorem, together with
a priori lift-derivative criteria, the Hadamard--Plastock Osgood radial growth criterion, and
triangular product-space and exponential specializations. All results are proved under
standard Lean axioms.

## Main results

- `PaperLib.Analysis.Calculus.exists_global_contDiff_inverse_of_path_lifting`: global $C^n$
  inverse from continuous path lifting along every $C^1$ path on $[0, 1]$, via ray lifting and
  the monodromy theorem for separated local homeomorphisms.
- `PaperLib.Analysis.Calculus.exists_global_contDiff_inverse_of_lift_deriv_bound`: global $C^n$
  inverse from an a priori uniform bound along partial continuous lifts on $[0, T]$, via
  uniqueness, Cauchy completeness, and local inverse chart extension.
- `PaperLib.Analysis.Calculus.exists_global_contDiff_inverse_of_osgood_bound`: Hadamard--Plastock
  Osgood radial growth criterion $\|(DS(z))^{-1}\| \le \omega(\|z\|)$ with
  $\int_0^\infty \omega(r)^{-1}\,dr = \infty$.
- `PaperLib.Analysis.Calculus.exists_global_contDiff_inverse_of_prod_bound`: triangular product
  growth criterion on $E_1 \times E_2 \to F$ with bounded second component and $\psi(\|z_2\|)$
  bound on the first component.
- `PaperLib.Analysis.Calculus.exists_global_c1_inverse_of_exp_bound`: specialization to $C^1$
  local diffeomorphisms on $\mathbb{R} \times \mathbb{R}$ with exponential bound $C e^{z_2}$ on
  the first component.

## References

- W. B. Gordon, *On the Diffeomorphisms of Euclidean Space*, The American Mathematical Monthly
  79(7) (1972), 755--759, doi:10.1080/00029890.1972.11993118.
- Roy Plastock, *Homeomorphisms Between Banach Spaces*, Transactions of the American Mathematical
  Society 200 (1974), doi:10.1090/s0002-9947-1974-0356122-6.
- Eberhard Zeidler, *Nonlinear Functional Analysis and its Applications*, Springer New York (1985),
  doi:10.1007/978-1-4612-5020-3.
- Guy Katriel, *Mountain pass theorems and global homeomorphism theorems*, Annales de l'Institut
  Henri Poincaré C, Analyse non linéaire 11(2) (1994), 189--209,
  doi:10.1016/s0294-1449(16)30191-3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Topology unitInterval

namespace PaperLib.Analysis.Calculus

section PathLifting

private lemma isLocalHomeomorph_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z) :
    IsLocalHomeomorph S := fun z ↦
  let hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  ⟨hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv z) hn0,
    hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv z) hn0, rfl⟩

private lemma hasDerivWithinAt_of_lift {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z)
    {β : ℝ → F} (hβ : ContDiff ℝ 1 β) {T : ℝ} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ_lift : ∀ r ∈ Icc 0 T, S (γ r) = β r)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt γ ((L (γ r)).symm (deriv β r)) (Icc 0 T) r := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (γ r)) hn0
  have hmem_src : γ r ∈ e.source :=
    hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv (γ r)) hn0
  have hmem_tgt : β r ∈ e.target := by
    rw [← hγ_lift r hr]
    exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (γ r)) hn0
  have hsym_fd : HasFDerivAt e.symm ((L (γ r)).symm : F →L[ℝ] E) (β r) := by
    have hinv : e.symm (β r) = γ r := by rw [← hγ_lift r hr]; exact e.left_inv hmem_src
    have h1 := e.hasFDerivAt_symm hmem_tgt (by rw [hinv]; exact hS_deriv (γ r))
    simpa [hinv] using h1
  have hβ_d : HasDerivAt β (deriv β r) r := (hβ.differentiable one_ne_zero r).hasDerivAt
  have hcomp : HasDerivWithinAt (e.symm ∘ β) ((L (γ r)).symm (deriv β r)) (Icc 0 T) r :=
    (hsym_fd.comp_hasDerivAt r hβ_d).hasDerivWithinAt
  have hev : γ =ᶠ[𝓝[Icc 0 T] r] e.symm ∘ β := by
    filter_upwards [(hγ_cont r hr).preimage_mem_nhdsWithin (e.open_source.mem_nhds hmem_src),
      self_mem_nhdsWithin] with s hs_src hs_icc
    change γ s = e.symm (β s)
    rw [← hγ_lift s hs_icc]
    exact (e.left_inv hs_src).symm
  exact hcomp.congr_of_eventuallyEq hev (by
    change γ r = e.symm (β r)
    rw [← hγ_lift r hr]
    exact (e.left_inv hmem_src).symm)

private lemma continuousOn_symm_deriv_of_lift {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z)
    {β : ℝ → F} (hβ : ContDiff ℝ 1 β) {T : ℝ} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ_lift : ∀ r ∈ Icc 0 T, S (γ r) = β r) :
    ContinuousOn (fun r ↦ (L (γ r)).symm (deriv β r)) (Icc 0 T) := by
  intro r hr
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (γ r)) hn0
  have hmem_src : γ r ∈ e.source :=
    hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv (γ r)) hn0
  have hmem_tgt : β r ∈ e.target := by
    rw [← hγ_lift r hr]
    exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (γ r)) hn0
  have hinv_r : e.symm (β r) = γ r := by rw [← hγ_lift r hr]; exact e.left_inv hmem_src
  have he_c1 : ContDiffAt ℝ n e.symm (β r) :=
    e.contDiffAt_symm hmem_tgt (by rw [hinv_r]; exact hS_deriv (γ r)) (by
      rw [hinv_r]; exact hS.contDiffAt)
  have hfd_cont : ContinuousAt (fderiv ℝ e.symm) (β r) := he_c1.continuousAt_fderiv hn0
  have hβ_deriv_cont : ContinuousAt (deriv β) r :=
    (hβ.continuous_deriv le_rfl).continuousAt
  have hcont_at : ContinuousAt (fun s ↦ fderiv ℝ e.symm (β s) (deriv β s)) r :=
    (hfd_cont.comp hβ.continuous.continuousAt).clm_apply hβ_deriv_cont
  have hev : (fun s ↦ (L (γ s)).symm (deriv β s)) =ᶠ[𝓝[Icc 0 T] r]
      fun s ↦ fderiv ℝ e.symm (β s) (deriv β s) := by
    have hβ_tgt : β ⁻¹' e.target ∈ 𝓝 r :=
      hβ.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem_tgt)
    filter_upwards [(hγ_cont r hr).preimage_mem_nhdsWithin (e.open_source.mem_nhds hmem_src),
      nhdsWithin_le_nhds hβ_tgt, self_mem_nhdsWithin] with s hs_src hs_tgt hs_icc
    have hinv_s : e.symm (β s) = γ s := by
      rw [← hγ_lift s hs_icc]; exact e.left_inv hs_src
    have hfd_s : HasFDerivAt e.symm ((L (γ s)).symm : F →L[ℝ] E) (β s) := by
      have h1 := e.hasFDerivAt_symm hs_tgt (by rw [hinv_s]; exact hS_deriv (γ s))
      simpa [hinv_s] using h1
    rw [hfd_s.fderiv]; rfl
  exact hcont_at.continuousWithinAt.congr_of_eventuallyEq hev (by
    have hfd_r : HasFDerivAt e.symm ((L (γ r)).symm : F →L[ℝ] E) (β r) := by
      have h1 := e.hasFDerivAt_symm hmem_tgt (by rw [hinv_r]; exact hS_deriv (γ r))
      simpa [hinv_r] using h1
    rw [hfd_r.fderiv]; rfl)

/-- **Hadamard Path-Lifting Global Inverse Theorem**:
If $E$ is a real Banach space, $F$ is a real normed space, $1 \le n$, and $S : E \to F$ is a
$C^n$ map whose Fréchet derivative at every $z \in E$ is a continuous linear isomorphism
$L(z) : E \simeq_{\mathbb{R}} F$, such that every $C^1$ path $\beta : \mathbb{R} \to F$ and
initial point $z_0 \in E$ with $S(z_0) = \beta(0)$ admit a continuous lift $\gamma$ on $[0, 1]$
starting at $z_0$, then $S$ admits a global $C^n$ inverse $\Phi : F \to E$ with Fréchet
derivative $L(\Phi(w))^{-1}$ everywhere. -/
theorem exists_global_contDiff_inverse_of_path_lifting
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z)
    (hlift : ∀ (β : ℝ → F) (z₀ : E), ContDiff ℝ 1 β → S z₀ = β 0 →
      ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = z₀ ∧
        ∀ r ∈ Icc (0 : ℝ) 1, S (γ r) = β r) :
    ∃ Φ : F → E,
      ContDiff ℝ n Φ ∧
      (∀ z, Φ (S z) = z) ∧
      (∀ w, S (Φ w) = w) ∧
      (∀ w, HasFDerivAt Φ ((L (Φ w)).symm : F →L[ℝ] E) w) := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hloc : IsLocalHomeomorph S := isLocalHomeomorph_of_contDiff hn hS hS_deriv
  have hsep : IsSeparatedMap S := T2Space.isSeparatedMap S
  -- Step 1: Surjectivity of S via ray lifting.
  have hS_surj : Surjective S := fun w ↦ by
    let β : ℝ → F := fun r ↦ S 0 + r • (w - S 0)
    have hβ : ContDiff ℝ 1 β :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    obtain ⟨γ, _, _, hγ_lift⟩ := hlift β 0 hβ (by simp [β])
    exact ⟨γ 1, by simpa [β] using hγ_lift 1 ⟨zero_le_one, le_rfl⟩⟩
  -- Step 2: Injectivity of S via straight-line homotopy and monodromy theorem.
  have hS_inj : Injective S := fun z₁ z₂ heq ↦ by
    let w : F := S z₁
    let β₀ : ℝ → F := fun r ↦ S ((1 - r) • z₁ + r • z₂)
    have hβ₀ : ContDiff ℝ 1 β₀ :=
      (hS.of_le hn).comp (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const))
    let γ₀ : C(I, F) := ContinuousMap.const I w
    let γ₁ : C(I, F) := ⟨fun s ↦ β₀ (s : ℝ), hβ₀.continuous.comp continuous_subtype_val⟩
    let H : γ₀.HomotopyRel γ₁ {0, 1} :=
      { toFun := fun p ↦ (1 - (p.1 : ℝ)) • w + (p.1 : ℝ) • β₀ (p.2 : ℝ)
        continuous_toFun := by
          have h1 : Continuous (fun p : I × I ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have h2 : Continuous (fun p : I × I ↦ β₀ (p.2 : ℝ)) :=
            hβ₀.continuous.comp (continuous_subtype_val.comp continuous_snd)
          exact ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)
        map_zero_left := fun s ↦ by simp [γ₀]
        map_one_left := fun s ↦ by simp [γ₁]
        prop' := fun t s hs ↦ by
          rcases hs with rfl | rfl
          · change (1 - (t : ℝ)) • w + (t : ℝ) • β₀ (0 : ℝ) = w
            have h0 : β₀ 0 = w := by simp [β₀, w]
            rw [h0]; module
          · change (1 - (t : ℝ)) • w + (t : ℝ) • β₀ (1 : ℝ) = w
            have h1 : β₀ 1 = w := by simp [β₀, w, heq]
            rw [h1]; module }
    have hlift_t : ∀ t : I, ∃ Γt : C(I, E), Γt 0 = z₁ ∧
        ∀ s : I, S (Γt s) = H (t, s) := fun t ↦ by
      let βt : ℝ → F := fun r ↦ (1 - (t : ℝ)) • w + (t : ℝ) • β₀ r
      have hβt : ContDiff ℝ 1 βt := contDiff_const.add (hβ₀.const_smul (t : ℝ))
      obtain ⟨γ, hγ_cont, hγ0, hγ_lift⟩ := hlift βt z₁ hβt (by
        simp only [βt, β₀, w, sub_zero, one_smul, zero_smul, add_zero]
        module)
      refine ⟨⟨fun s ↦ γ (s : ℝ), hγ_cont.comp_continuous continuous_subtype_val fun s ↦ s.2⟩,
        hγ0, fun s ↦ hγ_lift (s : ℝ) s.2⟩
    choose Γ hΓ0 hΓ_lifts using hlift_t
    have hmono := hloc.monodromy_theorem hsep H Γ hΓ_lifts
      (fun t ↦ (hΓ0 t).trans (hΓ0 0).symm) 1
    have hΓ0_1 : Γ 0 1 = z₁ := by
      have h1 := hsep.eq_of_comp_eq hloc.isLocallyInjective (Γ 0).continuous continuous_const
        (funext fun s ↦ by
          change S (Γ 0 s) = S z₁
          rw [hΓ_lifts 0 s, H.apply_zero s]; rfl)
        0 (hΓ0 0)
      exact congrFun h1 1
    have hΓ1_1 : Γ 1 1 = z₂ := by
      let seg : I → E := fun s ↦ (1 - (s : ℝ)) • z₁ + (s : ℝ) • z₂
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have h1 := hsep.eq_of_comp_eq hloc.isLocallyInjective (Γ 1).continuous hseg_cont
        (funext fun s ↦ by
          change S (Γ 1 s) = S (seg s)
          rw [hΓ_lifts 1 s]; simp [H, γ₁, β₀, seg])
        0 (by simp [seg, hΓ0 1])
      simpa [seg] using congrFun h1 1
    exact (hΓ1_1.symm.trans (hmono.trans hΓ0_1)).symm
  -- Step 3: Construct the global C^n inverse Φ and verify its Fréchet derivative.
  let eqv := Equiv.ofBijective S ⟨hS_inj, hS_surj⟩
  let Φ : F → E := eqv.symm
  have hΦS : ∀ z, Φ (S z) = z := fun z ↦ eqv.symm_apply_apply z
  have hSΦ : ∀ w, S (Φ w) = w := fun w ↦ eqv.apply_symm_apply w
  have hΦ_ev : ∀ w : F,
      let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (Φ w)) hn0
      Φ =ᶠ[𝓝 w] e.symm := fun w ↦ by
    intro e
    have htgt : w ∈ e.target := by
      rw [← hSΦ w]
      exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (Φ w)) hn0
    filter_upwards [e.open_target.mem_nhds htgt] with w' hw'
    exact hS_inj ((hSΦ w').trans (e.right_inv hw').symm)
  have hΦ_deriv : ∀ w, HasFDerivAt Φ ((L (Φ w)).symm : F →L[ℝ] E) w := fun w ↦ by
    let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (Φ w)) hn0
    have hsrc : Φ w ∈ e.source :=
      hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv (Φ w)) hn0
    have htgt : w ∈ e.target := by
      rw [← hSΦ w]
      exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (Φ w)) hn0
    have hinv : e.symm w = Φ w := by
      calc e.symm w = e.symm (e (Φ w)) := by congr 1; exact (hSΦ w).symm
        _ = Φ w := e.left_inv hsrc
    have h1 := e.hasFDerivAt_symm htgt (by rw [hinv]; exact hS_deriv (Φ w))
    exact h1.congr_of_eventuallyEq (hΦ_ev w)
  have hΦ_cn : ContDiff ℝ n Φ := contDiff_iff_contDiffAt.mpr fun w ↦ by
    let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (Φ w)) hn0
    have hsrc : Φ w ∈ e.source :=
      hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv (Φ w)) hn0
    have htgt : w ∈ e.target := by
      rw [← hSΦ w]
      exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (Φ w)) hn0
    have hinv : e.symm w = Φ w := by
      calc e.symm w = e.symm (e (Φ w)) := by congr 1; exact (hSΦ w).symm
        _ = Φ w := e.left_inv hsrc
    have hc := e.contDiffAt_symm htgt (by rw [hinv]; exact hS_deriv (Φ w))
      (by rw [hinv]; exact hS.contDiffAt)
    exact hc.congr_of_eventuallyEq (hΦ_ev w)
  exact ⟨Φ, hΦ_cn, hΦS, hSΦ, hΦ_deriv⟩

end PathLifting

section LiftDerivBound

/-- **Global Inverse Theorem via A Priori Lift-Derivative Bounds**:
If every $C^1$ path $\beta : \mathbb{R} \to F$ and initial point $z_0 \in E$ with
$S(z_0) = \beta(0)$ admit a uniform constant $B \in \mathbb{R}$ bounding
$\|L(\gamma(r))^{-1}(\beta'(r))\|$ along all partial continuous lifts $\gamma$ on $[0, T]$
($T \in [0, 1]$), then $S$ admits a global $C^n$ inverse $\Phi : F \to E$. -/
theorem exists_global_contDiff_inverse_of_lift_deriv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z)
    (hbound : ∀ (β : ℝ → F) (z₀ : E), ContDiff ℝ 1 β → S z₀ = β 0 →
      ∃ B : ℝ, ∀ T ∈ Icc (0 : ℝ) 1, ∀ γ : ℝ → E,
        ContinuousOn γ (Icc 0 T) → γ 0 = z₀ →
        (∀ r ∈ Icc 0 T, S (γ r) = β r) →
        ∀ r ∈ Icc 0 T, ‖(L (γ r)).symm (deriv β r)‖ ≤ B) :
    ∃ Φ : F → E,
      ContDiff ℝ n Φ ∧
      (∀ z, Φ (S z) = z) ∧
      (∀ w, S (Φ w) = w) ∧
      (∀ w, HasFDerivAt Φ ((L (Φ w)).symm : F →L[ℝ] E) w) := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hloc : IsLocalHomeomorph S := isLocalHomeomorph_of_contDiff hn hS hS_deriv
  have hsep : IsSeparatedMap S := T2Space.isSeparatedMap S
  refine exists_global_contDiff_inverse_of_path_lifting hn hS hS_deriv fun β z₀ hβ hz0 ↦ ?_
  obtain ⟨B, hB⟩ := hbound β z₀ hβ hz0
  let B₀ : ℝ := max B 1
  have hB_pos : 0 < B₀ := lt_max_of_lt_right one_pos
  have lift_lip : ∀ {T : ℝ} {γ : ℝ → E}, T ∈ Icc (0 : ℝ) 1 →
      ContinuousOn γ (Icc 0 T) → γ 0 = z₀ → (∀ r ∈ Icc 0 T, S (γ r) = β r) →
      ∀ r₁ ∈ Icc 0 T, ∀ r₂ ∈ Icc 0 T, ‖γ r₁ - γ r₂‖ ≤ B₀ * |r₁ - r₂| :=
    fun {T γ} hT hγ_cont hγ0 hγ_lift ↦ by
      have hγ_deriv : ∀ r ∈ Icc 0 T,
          HasDerivWithinAt γ ((L (γ r)).symm (deriv β r)) (Icc 0 T) r := fun r hr ↦
        hasDerivWithinAt_of_lift hn hS hS_deriv hβ hγ_cont hγ_lift hr
      have hnorm_all : ∀ s ∈ Icc 0 T, ‖(L (γ s)).symm (deriv β s)‖ ≤ B₀ := fun s hs ↦
        (hB T hT γ hγ_cont hγ0 hγ_lift s hs).trans (le_max_left B 1)
      intro r₁ hr₁ r₂ hr₂
      simpa [Real.norm_eq_abs] using
        (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hγ_deriv hnorm_all hr₂ hr₁
  let K_set : Set ℝ := { T ∈ Icc (0 : ℝ) 1 | ∃ γ : ℝ → E,
    ContinuousOn γ (Icc 0 T) ∧ γ 0 = z₀ ∧ ∀ r ∈ Icc 0 T, S (γ r) = β r }
  have h0_K : (0 : ℝ) ∈ K_set :=
    ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ z₀, continuousOn_const, rfl, fun r hr ↦ by
      rw [show r = 0 by linarith [hr.1, hr.2]]; exact hz0⟩
  have hK_bdd : BddAbove K_set := ⟨1, fun _ hT ↦ hT.1.2⟩
  let T₀ : ℝ := sSup K_set
  have hT₀_mem : T₀ ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hK_bdd h0_K, csSup_le ⟨0, h0_K⟩ fun _ h ↦ h.1.2⟩
  have hT₀_in_K : T₀ ∈ K_set := by
    rcases eq_or_lt_of_le hT₀_mem.1 with h0 | hpos
    · rwa [← h0]
    have hex_sub : ∀ r ∈ Ico 0 T₀, ∃ T ∈ K_set, r < T := fun r hr ↦ by
      obtain ⟨T, hTK, hrT⟩ := exists_lt_of_lt_csSup ⟨0, h0_K⟩ hr.2
      exact ⟨T, hTK, hrT⟩
    choose T_of hT_of hr_lt using hex_sub
    have huniq : ∀ {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → E}, 0 ≤ T₁ → 0 ≤ T₂ →
        ContinuousOn γ₁ (Icc 0 T₁) → ContinuousOn γ₂ (Icc 0 T₂) →
        γ₁ 0 = z₀ → γ₂ 0 = z₀ →
        (∀ r ∈ Icc 0 T₁, S (γ₁ r) = β r) → (∀ r ∈ Icc 0 T₂, S (γ₂ r) = β r) →
        ∀ r ∈ Icc 0 (min T₁ T₂), γ₁ r = γ₂ r :=
      fun {T₁ T₂ γ₁ γ₂} h1 h2 hc1 hc2 h01 h02 hl1 hl2 r hr ↦
        hsep.eqOn_of_comp_eqOn hloc.isLocallyInjective isPreconnected_Icc
          (hc1.mono (Icc_subset_Icc_right (min_le_left _ _)))
          (hc2.mono (Icc_subset_Icc_right (min_le_right _ _)))
          (fun s hs ↦ by
            change S (γ₁ s) = S (γ₂ s)
            rw [hl1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
              hl2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩])
          ⟨le_rfl, le_min h1 h2⟩ (h01.trans h02.symm) hr
    have hγ_of : ∀ r (hr : r ∈ Ico 0 T₀),
        ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 (T_of r hr)) ∧ γ 0 = z₀ ∧
          ∀ s ∈ Icc 0 (T_of r hr), S (γ s) = β s := fun r hr ↦ (hT_of r hr).2
    choose γ_of hγ_of_cont hγ_of_0 hγ_of_lift using hγ_of
    let γ₀ : ℝ → E := fun r ↦ if hr : r ∈ Ico 0 T₀ then γ_of r hr r else z₀
    have hγ₀_eq : ∀ {T : ℝ} {γ : ℝ → E} (_ : T ∈ K_set),
        ContinuousOn γ (Icc 0 T) → γ 0 = z₀ → (∀ s ∈ Icc 0 T, S (γ s) = β s) →
        ∀ r ∈ Ico 0 T₀, r ≤ T → γ₀ r = γ r := fun {T γ} hTK hc h0 hl r hr hrT ↦ by
      simp only [γ₀, hr, ↓reduceDIte]
      exact huniq (hT_of r hr).1.1 hTK.1.1 (hγ_of_cont r hr) hc (hγ_of_0 r hr) h0
        (hγ_of_lift r hr) hl r ⟨hr.1, le_min (hr_lt r hr).le hrT⟩
    have hγ₀_lip : ∀ r₁ ∈ Ico 0 T₀, ∀ r₂ ∈ Ico 0 T₀,
        ‖γ₀ r₁ - γ₀ r₂‖ ≤ B₀ * |r₁ - r₂| := fun r₁ hr₁ r₂ hr₂ ↦ by
      let rm : ℝ := max r₁ r₂
      have hrm : rm ∈ Ico 0 T₀ := ⟨le_trans hr₁.1 (le_max_left _ _), max_lt hr₁.2 hr₂.2⟩
      have hT_mem := hT_of rm hrm
      have h1 : γ₀ r₁ = γ_of rm hrm r₁ :=
        hγ₀_eq hT_mem (hγ_of_cont rm hrm) (hγ_of_0 rm hrm) (hγ_of_lift rm hrm) r₁ hr₁
          ((le_max_left _ _).trans (hr_lt rm hrm).le)
      have h2 : γ₀ r₂ = γ_of rm hrm r₂ :=
        hγ₀_eq hT_mem (hγ_of_cont rm hrm) (hγ_of_0 rm hrm) (hγ_of_lift rm hrm) r₂ hr₂
          ((le_max_right _ _).trans (hr_lt rm hrm).le)
      rw [h1, h2]
      exact lift_lip hT_mem.1 (hγ_of_cont rm hrm) (hγ_of_0 rm hrm) (hγ_of_lift rm hrm)
        r₁ ⟨hr₁.1, (le_max_left _ _).trans (hr_lt rm hrm).le⟩
        r₂ ⟨hr₂.1, (le_max_right _ _).trans (hr_lt rm hrm).le⟩
    let seq : ℕ → ℝ := fun k ↦ T₀ - T₀ / (k + 2 : ℝ)
    have hseq_mem : ∀ k, seq k ∈ Ico 0 T₀ := fun k ↦ by
      have hden : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      have hdiv_pos : 0 < T₀ / (k + 2 : ℝ) := div_pos hpos (by linarith)
      have hdiv_le : T₀ / (k + 2 : ℝ) ≤ T₀ := div_le_self hpos.le (by linarith)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_tendsto : Tendsto seq atTop (𝓝 T₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ T₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub h0
    have hcauchy : CauchySeq (fun k ↦ γ₀ (seq k)) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      have hseq_c := hseq_tendsto.cauchySeq
      rw [Metric.cauchySeq_iff] at hseq_c
      obtain ⟨N, hN⟩ := hseq_c (η / B₀) (div_pos hη hB_pos)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖γ₀ (seq m) - γ₀ (seq k)‖ ≤ B₀ * |seq m - seq k| :=
            hγ₀_lip _ (hseq_mem m) _ (hseq_mem k)
        _ < B₀ * (η / B₀) := by
            have h1 := hN m hm k hk; rw [Real.dist_eq] at h1
            exact mul_lt_mul_of_pos_left h1 hB_pos
        _ = η := mul_div_cancel₀ η hB_pos.ne'
    obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    let γ_ext : ℝ → E := fun r ↦ if r < T₀ then γ₀ r else z_lim
    have hγ_ext_lip : ∀ r₁ ∈ Icc 0 T₀, ∀ r₂ ∈ Icc 0 T₀,
        ‖γ_ext r₁ - γ_ext r₂‖ ≤ B₀ * |r₁ - r₂| := by
      have hto_lim : ∀ r ∈ Ico 0 T₀, ‖γ₀ r - z_lim‖ ≤ B₀ * (T₀ - r) := fun r hr ↦ by
        have h1 : Tendsto (fun k ↦ ‖γ₀ r - γ₀ (seq k)‖) atTop (𝓝 ‖γ₀ r - z_lim‖) :=
          (tendsto_const_nhds.sub hz_lim).norm
        have h2 : Tendsto (fun k ↦ B₀ * |r - seq k|) atTop (𝓝 (B₀ * (T₀ - r))) := by
          have h3 : Tendsto (fun k ↦ B₀ * |r - seq k|) atTop (𝓝 (B₀ * |r - T₀|)) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub hseq_tendsto).abs
          rwa [abs_of_neg (sub_neg.mpr hr.2), neg_sub] at h3
        exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k ↦
          hγ₀_lip r hr (seq k) (hseq_mem k))
      intro r₁ hr₁ r₂ hr₂
      by_cases h1 : r₁ < T₀ <;> by_cases h2 : r₂ < T₀
      · simp only [γ_ext, h1, h2, ↓reduceIte]
        exact hγ₀_lip r₁ ⟨hr₁.1, h1⟩ r₂ ⟨hr₂.1, h2⟩
      · have hr₂_eq : r₂ = T₀ := le_antisymm hr₂.2 (not_lt.mp h2)
        simp only [γ_ext, h1, h2, ↓reduceIte]
        rw [hr₂_eq, abs_of_neg (sub_neg.mpr h1), neg_sub]
        exact hto_lim r₁ ⟨hr₁.1, h1⟩
      · have hr₁_eq : r₁ = T₀ := le_antisymm hr₁.2 (not_lt.mp h1)
        simp only [γ_ext, h1, h2, ↓reduceIte]
        rw [hr₁_eq, norm_sub_rev, abs_of_pos (sub_pos.mpr h2)]
        exact hto_lim r₂ ⟨hr₂.1, h2⟩
      · simp only [γ_ext, h1, h2, ↓reduceIte, sub_self, norm_zero]
        positivity
    have hγ_ext_cont : ContinuousOn γ_ext (Icc 0 T₀) := fun r hr ↦ by
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      refine ⟨η / B₀, div_pos hη hB_pos, fun s hs hsr ↦ ?_⟩
      rw [dist_eq_norm]; rw [Real.dist_eq] at hsr
      calc ‖γ_ext s - γ_ext r‖ ≤ B₀ * |s - r| := hγ_ext_lip s hs r hr
        _ < B₀ * (η / B₀) := mul_lt_mul_of_pos_left hsr hB_pos
        _ = η := mul_div_cancel₀ η hB_pos.ne'
    have hγ_ext_0 : γ_ext 0 = z₀ := by
      have h0m : (0 : ℝ) ∈ Ico 0 T₀ := ⟨le_rfl, hpos⟩
      simp only [γ_ext, hpos, ↓reduceIte, γ₀, h0m, ↓reduceDIte]
      exact hγ_of_0 0 h0m
    have hγ_ext_lift : ∀ r ∈ Icc 0 T₀, S (γ_ext r) = β r := fun r hr ↦ by
      by_cases hlt : r < T₀
      · have hrm : r ∈ Ico 0 T₀ := ⟨hr.1, hlt⟩
        simp only [γ_ext, hlt, ↓reduceIte, γ₀, hrm, ↓reduceDIte]
        exact hγ_of_lift r hrm r ⟨hr.1, (hr_lt r hrm).le⟩
      · have hr_eq : r = T₀ := le_antisymm hr.2 (not_lt.mp hlt)
        simp only [γ_ext, hlt, ↓reduceIte]
        rw [hr_eq]
        have h1 : Tendsto (fun k ↦ S (γ₀ (seq k))) atTop (𝓝 (S z_lim)) :=
          (hS.continuous.tendsto z_lim).comp hz_lim
        have h2 : Tendsto (fun k ↦ β (seq k)) atTop (𝓝 (β T₀)) :=
          (hβ.continuous.tendsto T₀).comp hseq_tendsto
        have heq : (fun k ↦ S (γ₀ (seq k))) = (fun k ↦ β (seq k)) := funext fun k ↦ by
          have hm := hseq_mem k
          simp only [γ₀, hm, ↓reduceDIte]
          exact hγ_of_lift _ hm _ ⟨hm.1, (hr_lt _ hm).le⟩
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
    exact ⟨hT₀_mem, γ_ext, hγ_ext_cont, hγ_ext_0, hγ_ext_lift⟩
  have hT₀_eq_one : T₀ = 1 := by
    by_contra hne
    have hlt : T₀ < 1 := lt_of_le_of_ne hT₀_mem.2 hne
    obtain ⟨γ_ext, hγ_cont, hγ0, hγ_lift⟩ := hT₀_in_K.2
    let e := hS.contDiffAt.toOpenPartialHomeomorph S (hS_deriv (γ_ext T₀)) hn0
    have hsrc : γ_ext T₀ ∈ e.source :=
      hS.contDiffAt.mem_toOpenPartialHomeomorph_source (hS_deriv (γ_ext T₀)) hn0
    have htgt : β T₀ ∈ e.target := by
      rw [← hγ_lift T₀ ⟨hT₀_mem.1, le_rfl⟩]
      exact hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hS_deriv (γ_ext T₀)) hn0
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp
      (e.open_target.preimage hβ.continuous) T₀ htgt
    let η : ℝ := min (δ₁ / 2) (1 - T₀)
    have hη_pos : 0 < η := lt_min (half_pos hδ₁) (sub_pos.mpr hlt)
    have hη_tgt : ∀ r ∈ Icc T₀ (T₀ + η), β r ∈ e.target := fun r hr ↦ hδ₁_sub (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
      have h1 : η ≤ δ₁ / 2 := min_le_left _ _
      linarith [hr.2])
    let γ_new : ℝ → E := fun r ↦ if r ≤ T₀ then γ_ext r else e.symm (β r)
    have hglue : e.symm (β T₀) = γ_ext T₀ := by
      rw [← hγ_lift T₀ ⟨hT₀_mem.1, le_rfl⟩]; exact e.left_inv hsrc
    have hγ_new_cont : ContinuousOn γ_new (Icc 0 (T₀ + η)) := by
      have hsub : Icc 0 (T₀ + η) = Icc 0 T₀ ∪ Icc T₀ (T₀ + η) :=
        (Icc_union_Icc_eq_Icc hT₀_mem.1 (by linarith)).symm
      rw [hsub]
      have hc1 : ContinuousOn γ_new (Icc 0 T₀) :=
        hγ_cont.congr fun r hr ↦ by simp [γ_new, hr.2]
      have hc2 : ContinuousOn γ_new (Icc T₀ (T₀ + η)) :=
        (e.continuousOn_symm.comp hβ.continuous.continuousOn hη_tgt).congr fun r hr ↦ by
          dsimp only [γ_new, Function.comp_apply]
          split_ifs with hle
          · rw [show r = T₀ by linarith [hr.1, hle], hglue]
          · rfl
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hγ_new_in_K : T₀ + η ∈ K_set := by
      refine ⟨⟨by linarith [hT₀_mem.1], by linarith [min_le_right (δ₁ / 2) (1 - T₀)]⟩,
        γ_new, hγ_new_cont, by simp [γ_new, hT₀_mem.1, hγ0], fun r hr ↦ ?_⟩
      dsimp only [γ_new]
      split_ifs with hle
      · exact hγ_lift r ⟨hr.1, hle⟩
      · exact e.right_inv (hη_tgt r ⟨(not_le.mp hle).le, hr.2⟩)
    linarith [le_csSup hK_bdd hγ_new_in_K]
  rw [hT₀_eq_one] at hT₀_in_K
  exact hT₀_in_K.2

end LiftDerivBound

section OsgoodAndProductBounds

/-- **Hadamard--Plastock Osgood Radial Growth Criterion**:
If $\omega : \mathbb{R} \to \mathbb{R}$ is continuous, monotone nondecreasing, and strictly positive
on $[0, \infty)$ with $\|(L(z))^{-1}\| \le \omega(\|z\|)$ for all $z \in E$ and
$\int_0^R \omega(r)^{-1}\,dr$ arbitrarily large as $R \to \infty$, then $S$ admits a global $C^n$
inverse $\Phi : F \to E$. -/
theorem exists_global_contDiff_inverse_of_osgood_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : E → F} {L : E → (E ≃L[ℝ] F)}
    {ω : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Ici 0)) (hω_mono : MonotoneOn ω (Ici 0))
    (hω_pos : ∀ r ≥ 0, 0 < ω r)
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : E →L[ℝ] F) z)
    (hbd : ∀ z, ‖((L z).symm : F →L[ℝ] E)‖ ≤ ω ‖z‖)
    (hosgood : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M < ∫ r in (0 : ℝ)..R, (ω r)⁻¹) :
    ∃ Φ : F → E,
      ContDiff ℝ n Φ ∧
      (∀ z, Φ (S z) = z) ∧
      (∀ w, S (Φ w) = w) ∧
      (∀ w, HasFDerivAt Φ ((L (Φ w)).symm : F →L[ℝ] E) w) := by
  refine exists_global_contDiff_inverse_of_lift_deriv_bound hn hS hS_deriv fun β z₀ hβ _ ↦ ?_
  obtain ⟨tM, -, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (hβ.continuous_deriv le_rfl).norm.continuousOn
  let M₀ : ℝ := ‖deriv β tM‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hβ_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖deriv β r‖ ≤ M₀ := fun r hr ↦
    (htM hr).trans (le_add_of_nonneg_right zero_le_one)
  let ω_ext : ℝ → ℝ := fun u ↦ ω (max u 0)
  have hω_ext_cont : Continuous ω_ext :=
    hω_cont.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hω_ext_pos : ∀ u : ℝ, 0 < ω_ext u := fun u ↦ hω_pos _ (le_max_right u 0)
  have hinv_cont : Continuous (fun u : ℝ ↦ (ω_ext u)⁻¹) :=
    hω_ext_cont.inv₀ fun u ↦ (hω_ext_pos u).ne'
  have hint_eq : ∀ a : ℝ, 0 ≤ a →
      ∫ u in (0 : ℝ)..a, (ω u)⁻¹ = ∫ u in (0 : ℝ)..a, (ω_ext u)⁻¹ := fun a ha ↦ by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ha] at hu
    simp [ω_ext, max_eq_left hu.1]
  obtain ⟨R, hR_pos, hR_gt⟩ := hosgood (M₀ + ∫ r in (0 : ℝ)..‖z₀‖, (ω r)⁻¹)
  refine ⟨ω R * M₀, fun T hT γ hγ_cont hγ0 hγ_lift r hr ↦ ?_⟩
  have hcont_lift : ContinuousOn (fun s ↦ (L (γ s)).symm (deriv β s)) (Icc 0 T) :=
    continuousOn_symm_deriv_of_lift hn hS hS_deriv hβ hγ_cont hγ_lift
  let p : ℝ → ℝ := fun s ↦ (projIcc 0 T hT.1 s : ℝ)
  let g' : ℝ → E := fun s ↦ (L (γ (p s))).symm (deriv β (p s))
  let v : ℝ → ℝ := fun s ↦ ‖g' s‖
  have hp_mem : ∀ s : ℝ, p s ∈ Icc 0 T := fun s ↦ (projIcc 0 T hT.1 s).2
  have hg'_cont : Continuous g' :=
    hcont_lift.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hp_mem
  have hv_cont : Continuous v := hg'_cont.norm
  have hg'_eq : ∀ s ∈ Icc 0 T, g' s = (L (γ s)).symm (deriv β s) := fun s hs ↦ by
    simp [g', p, projIcc_of_mem hT.1 hs]
  have hv_eq : ∀ s ∈ Icc 0 T, v s = ‖(L (γ s)).symm (deriv β s)‖ := fun s hs ↦ by
    simp [v, hg'_eq s hs]
  let y : ℝ → ℝ := fun s ↦ ‖z₀‖ + ∫ t in (0 : ℝ)..s, v t
  let W : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..y s, (ω_ext u)⁻¹
  have hγ_norm_le : ∀ s ∈ Icc 0 T, ‖γ s‖ ≤ y s := fun s hs ↦ by
    have hint_γ : γ s - z₀ = ∫ t in (0 : ℝ)..s, g' t := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hγ0]
      · have hd_oo : ∀ t ∈ Ioo 0 s, HasDerivAt γ (g' t) t := fun t ht ↦ by
          have ht_T : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hs.2⟩
          have hd_w := hasDerivWithinAt_of_lift hn hS hS_deriv hβ hγ_cont hγ_lift ht_T
          rw [hg'_eq t ht_T]
          have hmem_nhds : Icc 0 T ∈ 𝓝 t :=
            mem_nhds_iff.mpr ⟨Ioo 0 s, fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs.2⟩,
              isOpen_Ioo, ht⟩
          exact hd_w.hasDerivAt hmem_nhds
        have hc_icc : ContinuousOn γ (Icc 0 s) := hγ_cont.mono (Icc_subset_Icc_right hs.2)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc_icc hd_oo
          (hg'_cont.intervalIntegrable 0 s)
        simpa [hγ0] using hftc.symm
    have hnorm_sub : ‖γ s - z₀‖ ≤ ∫ t in (0 : ℝ)..s, v t := by
      rw [hint_γ]
      exact intervalIntegral.norm_integral_le_integral_norm hs.1
    calc ‖γ s‖ = ‖(γ s - z₀) + z₀‖ := by congr 1; abel
      _ ≤ ‖γ s - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ (∫ t in (0 : ℝ)..s, v t) + ‖z₀‖ := by gcongr
      _ = y s := add_comm _ _
  have hy_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ y s := fun s hs ↦
    (norm_nonneg (γ s)).trans (hγ_norm_le s hs)
  have hW_deriv : ∀ s : ℝ, HasDerivAt W ((ω_ext (y s))⁻¹ * v s) s := fun s ↦ by
    have hy_d : HasDerivAt y (v s) s := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hv_cont.intervalIntegrable 0 s) (hv_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hv_cont.continuousAt
      simpa [y] using hi.const_add ‖z₀‖
    have hI_d : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, (ω_ext t)⁻¹) (ω_ext (y s))⁻¹ (y s) :=
      intervalIntegral.integral_hasDerivAt_right
        (hinv_cont.intervalIntegrable 0 (y s))
        (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 (y s)))
        hinv_cont.continuousAt
    exact hI_d.comp s hy_d
  have hW_deriv_le : ∀ s ∈ Icc 0 T, (ω_ext (y s))⁻¹ * v s ≤ M₀ := fun s hs ↦ by
    have hv_le : v s ≤ ω_ext (y s) * M₀ := by
      rw [hv_eq s hs]
      have h1 : ‖(L (γ s)).symm (deriv β s)‖ ≤ ω ‖γ s‖ * M₀ :=
        ((L (γ s)).symm : F →L[ℝ] E).le_opNorm (deriv β s) |>.trans
          (mul_le_mul (hbd (γ s)) (hβ_bd s ⟨hs.1, hs.2.trans hT.2⟩) (norm_nonneg _)
            (hω_pos _ (norm_nonneg _)).le)
      have h2 : ω ‖γ s‖ ≤ ω (y s) :=
        hω_mono (norm_nonneg _) (hy_nonneg s hs) (hγ_norm_le s hs)
      have h3 : ω (y s) = ω_ext (y s) := by simp [ω_ext, max_eq_left (hy_nonneg s hs)]
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans_eq h3) hM₀_pos.le)
    have hpos_w := hω_ext_pos (y s)
    calc (ω_ext (y s))⁻¹ * v s ≤ (ω_ext (y s))⁻¹ * (ω_ext (y s) * M₀) :=
          mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hpos_w.le)
      _ = M₀ := by field_simp [hpos_w.ne']
  have hW_r_le : W r ≤ W 0 + M₀ := by
    have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hW_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hω_ext_pos _).le)
          (norm_nonneg _))]
        exact hW_deriv_le s hs)
      ⟨le_rfl, hT.1⟩ hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hmvt
    have hM_mul : M₀ * r ≤ M₀ := mul_le_of_le_one_right hM₀_pos.le (hr.2.trans hT.2)
    linarith [(abs_le.mp hmvt).2]
  have hW_lt_R : ∫ u in (0 : ℝ)..y r, (ω u)⁻¹ < ∫ u in (0 : ℝ)..R, (ω u)⁻¹ := by
    have h0_eq : W 0 = ∫ u in (0 : ℝ)..‖z₀‖, (ω u)⁻¹ := by
      dsimp [W, y]
      rw [intervalIntegral.integral_same, add_zero, hint_eq _ (norm_nonneg _)]
    have hr_eq : W r = ∫ u in (0 : ℝ)..y r, (ω u)⁻¹ := by
      dsimp [W]
      exact (hint_eq _ (hy_nonneg r hr)).symm
    linarith [hR_gt]
  have hy_lt_R : y r < R := by
    by_contra hnot
    have hR_le : R ≤ y r := not_lt.mp hnot
    have hadd : (∫ u in (0 : ℝ)..R, (ω u)⁻¹) + (∫ u in R..y r, (ω u)⁻¹) =
        ∫ u in (0 : ℝ)..y r, (ω u)⁻¹ := by
      rw [hint_eq R hR_pos.le, hint_eq (y r) (hy_nonneg r hr)]
      have hcongr : ∫ u in R..y r, (ω u)⁻¹ = ∫ u in R..y r, (ω_ext u)⁻¹ := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hR_le] at hu
        simp [ω_ext, max_eq_left (hR_pos.le.trans hu.1)]
      rw [hcongr]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hinv_cont.intervalIntegrable 0 R) (hinv_cont.intervalIntegrable R (y r))
    have htail_nn : 0 ≤ ∫ u in R..y r, (ω u)⁻¹ :=
      intervalIntegral.integral_nonneg hR_le fun u hu ↦
        inv_nonneg.mpr (hω_pos u (hR_pos.le.trans hu.1)).le
    linarith
  have hγ_le_R : ‖γ r‖ ≤ R := (hγ_norm_le r hr).trans hy_lt_R.le
  calc ‖(L (γ r)).symm (deriv β r)‖
      ≤ ‖((L (γ r)).symm : F →L[ℝ] E)‖ * ‖deriv β r‖ := ((L (γ r)).symm : F →L[ℝ] E).le_opNorm _
    _ ≤ ω ‖γ r‖ * M₀ :=
        mul_le_mul (hbd (γ r)) (hβ_bd r ⟨hr.1, hr.2.trans hT.2⟩) (norm_nonneg _)
          (hω_pos _ (norm_nonneg _)).le
    _ ≤ ω R * M₀ :=
        mul_le_mul_of_nonneg_right (hω_mono (norm_nonneg _) hR_pos.le hγ_le_R) hM₀_pos.le

/-- **Triangular Product Growth Global Inverse Theorem**:
If $S : E_1 \times E_2 \to F$ is a $C^n$ map ($1 \le n$) from a product of real Banach spaces
into a real normed space with invertible differential $L(z) : E_1 \times E_2 \simeq_{\mathbb{R}} F$
satisfying $\|(L(z)^{-1} v)_2\| \le C \|v\|$ ($C > 0$) and
$\|(L(z)^{-1} v)_1\| \le \psi(\|z_2\|) \|v\|$ for a continuous $\psi : \mathbb{R} \to \mathbb{R}$,
then $S$ admits a global $C^n$ inverse $\Phi : F \to E_1 \times E_2$. -/
theorem exists_global_contDiff_inverse_of_prod_bound
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {S : E₁ × E₂ → F} {L : E₁ × E₂ → ((E₁ × E₂) ≃L[ℝ] F)} {C : ℝ} {ψ : ℝ → ℝ}
    (hC : 0 < C) (hψ : Continuous ψ)
    (hS : ContDiff ℝ n S) (hS_deriv : ∀ z, HasFDerivAt S (L z : (E₁ × E₂) →L[ℝ] F) z)
    (hbd2 : ∀ z v, ‖((L z).symm v).2‖ ≤ C * ‖v‖)
    (hbd1 : ∀ z v, ‖((L z).symm v).1‖ ≤ ψ ‖z.2‖ * ‖v‖) :
    ∃ Φ : F → E₁ × E₂,
      ContDiff ℝ n Φ ∧
      (∀ z, Φ (S z) = z) ∧
      (∀ w, S (Φ w) = w) ∧
      (∀ w, HasFDerivAt Φ ((L (Φ w)).symm : F →L[ℝ] (E₁ × E₂)) w) := by
  refine exists_global_contDiff_inverse_of_lift_deriv_bound hn hS hS_deriv fun β z₀ hβ _ ↦ ?_
  obtain ⟨tM, -, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (hβ.continuous_deriv le_rfl).norm.continuousOn
  let M₀ : ℝ := ‖deriv β tM‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hβ_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖deriv β r‖ ≤ M₀ := fun r hr ↦
    (htM hr).trans (le_add_of_nonneg_right zero_le_one)
  have hR₂_nn : 0 ≤ ‖z₀.2‖ + C * M₀ := by positivity
  obtain ⟨tK, -, htK⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR₂_nn⟩ hψ.continuousOn
  let K : ℝ := max (ψ tK) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hψ_bd : ∀ t ∈ Icc (0 : ℝ) (‖z₀.2‖ + C * M₀), ψ t ≤ K := fun t ht ↦
    (htK ht).trans (le_max_left _ _)
  refine ⟨max (K * M₀) (C * M₀), fun T hT γ hγ_cont hγ0 hγ_lift r hr ↦ ?_⟩
  have hγ_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt γ ((L (γ s)).symm (deriv β s)) (Icc 0 T) s := fun s hs ↦
    hasDerivWithinAt_of_lift hn hS hS_deriv hβ hγ_cont hγ_lift hs
  have hγ2_bd : ‖(γ r).2 - z₀.2‖ ≤ C * M₀ := by
    have hd2 : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun t ↦ (γ t).2) (((L (γ s)).symm (deriv β s)).2) (Icc 0 T) s :=
      fun s hs ↦ (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivWithinAt s (hγ_deriv s hs)
    have hnorm2 : ∀ s ∈ Icc 0 T, ‖((L (γ s)).symm (deriv β s)).2‖ ≤ C * M₀ := fun s hs ↦
      (hbd2 (γ s) (deriv β s)).trans
        (mul_le_mul_of_nonneg_left (hβ_bd s ⟨hs.1, hs.2.trans hT.2⟩) hC.le)
    have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd2 hnorm2 ⟨le_rfl, hT.1⟩ hr
    rw [hγ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hC.le hM₀_pos.le) (hr.2.trans hT.2))
  have hγ2_norm_le : ‖(γ r).2‖ ≤ ‖z₀.2‖ + C * M₀ :=
    calc ‖(γ r).2‖ = ‖((γ r).2 - z₀.2) + z₀.2‖ := by congr 1; abel
      _ ≤ ‖(γ r).2 - z₀.2‖ + ‖z₀.2‖ := norm_add_le _ _
      _ ≤ C * M₀ + ‖z₀.2‖ := by gcongr
      _ = ‖z₀.2‖ + C * M₀ := add_comm _ _
  have h2 : ‖((L (γ r)).symm (deriv β r)).2‖ ≤ C * M₀ :=
    (hbd2 (γ r) (deriv β r)).trans
      (mul_le_mul_of_nonneg_left (hβ_bd r ⟨hr.1, hr.2.trans hT.2⟩) hC.le)
  have h1 : ‖((L (γ r)).symm (deriv β r)).1‖ ≤ K * M₀ :=
    (hbd1 (γ r) (deriv β r)).trans
      (mul_le_mul (hψ_bd ‖(γ r).2‖ ⟨norm_nonneg _, hγ2_norm_le⟩)
        (hβ_bd r ⟨hr.1, hr.2.trans hT.2⟩) (norm_nonneg _) hK_nn)
  rw [Prod.norm_def]
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- **Hadamard Global $C^1$ Inverse Theorem on $\mathbb{R}^2$ (Exponential Growth Variant)**:
If $S : \mathbb{R}^2 \to \mathbb{R}^2$ is $C^1$ with invertible differential $L(z)$ everywhere
satisfying $|(L(z)^{-1} v)_2| \le C \|v\|$ and $|(L(z)^{-1} v)_1| \le C e^{z_2} \|v\|$, then $S$
admits a global $C^1$ inverse $\Phi : \mathbb{R}^2 \to \mathbb{R}^2$ with Fréchet derivative
$L(\Phi(w))^{-1}$ everywhere. -/
theorem exists_global_c1_inverse_of_exp_bound
    {S : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ → ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))} {C : ℝ}
    (hC : 0 < C) (hS : ContDiff ℝ 1 S)
    (hS_deriv : ∀ z, HasFDerivAt S (L z : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z)
    (hbd2 : ∀ z v, |((L z).symm v).2| ≤ C * ‖v‖)
    (hbd1 : ∀ z v, |((L z).symm v).1| ≤ C * Real.exp z.2 * ‖v‖) :
    ∃ Φ : ℝ × ℝ → ℝ × ℝ,
      ContDiff ℝ 1 Φ ∧
      (∀ z, Φ (S z) = z) ∧
      (∀ w, S (Φ w) = w) ∧
      (∀ w, HasFDerivAt Φ ((L (Φ w)).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) w) := by
  let ψ : ℝ → ℝ := fun r ↦ C * Real.exp r
  have hψ : Continuous ψ := continuous_const.mul Real.continuous_exp
  refine exists_global_contDiff_inverse_of_prod_bound (E₁ := ℝ) (E₂ := ℝ) (F := ℝ × ℝ)
    le_rfl hC hψ hS hS_deriv (fun z v ↦ by simpa [Real.norm_eq_abs] using hbd2 z v)
    fun z v ↦ ?_
  rw [Real.norm_eq_abs]
  calc |((L z).symm v).1| ≤ C * Real.exp z.2 * ‖v‖ := hbd1 z v
    _ ≤ C * Real.exp |z.2| * ‖v‖ := by
        gcongr
        exact le_abs_self z.2
    _ = ψ ‖z.2‖ * ‖v‖ := by simp [ψ, Real.norm_eq_abs]

end OsgoodAndProductBounds

/-! ### Non-vacuity Witness -/

private def hyperbolicExpTestMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.exp (-z.2), (z.1 ^ 2 * Real.exp (-z.2) + Real.exp z.2 - Real.exp (-z.2)) / 2)

private def hyperbolicExpTestLin (z : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let u := z.1 * Real.exp (-z.2)
  let w := Real.exp (-z.2)
  let e := Real.exp z.2
  let Δ := u ^ 2 + w ^ 2 + 1
  let fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w, u) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-u, (-u ^ 2 * e + e + w) / 2)
  let inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((-u ^ 2 * e + e + w) / Δ, -2 * u / Δ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (2 * u / Δ, 2 * w / Δ)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun v ↦ by
      have hwe : w * e = 1 := by simp [w, e, ← Real.exp_add]
      have hΔ : u ^ 2 + w ^ 2 + 1 ≠ 0 := by positivity
      ext
      · change (v.1 * w + v.2 * -u) * ((-u ^ 2 * e + e + w) / (u ^ 2 + w ^ 2 + 1)) +
            (v.1 * u + v.2 * ((-u ^ 2 * e + e + w) / 2)) * (2 * u / (u ^ 2 + w ^ 2 + 1)) = v.1
        field_simp [hΔ]
        linear_combination (1 - u ^ 2) * v.1 * hwe
      · change (v.1 * w + v.2 * -u) * (-2 * u / (u ^ 2 + w ^ 2 + 1)) +
            (v.1 * u + v.2 * ((-u ^ 2 * e + e + w) / 2)) * (2 * w / (u ^ 2 + w ^ 2 + 1)) = v.2
        field_simp [hΔ]
        linear_combination (1 - u ^ 2) * v.2 * hwe)
    (fun v ↦ by
      have hwe : w * e = 1 := by simp [w, e, ← Real.exp_add]
      have hΔ : u ^ 2 + w ^ 2 + 1 ≠ 0 := by positivity
      ext
      · change (v.1 * ((-u ^ 2 * e + e + w) / (u ^ 2 + w ^ 2 + 1)) +
            v.2 * (2 * u / (u ^ 2 + w ^ 2 + 1))) * w +
            (v.1 * (-2 * u / (u ^ 2 + w ^ 2 + 1)) + v.2 * (2 * w / (u ^ 2 + w ^ 2 + 1))) * -u = v.1
        field_simp [hΔ]
        linear_combination (1 - u ^ 2) * v.1 * hwe
      · change (v.1 * ((-u ^ 2 * e + e + w) / (u ^ 2 + w ^ 2 + 1)) +
            v.2 * (2 * u / (u ^ 2 + w ^ 2 + 1))) * u +
            (v.1 * (-2 * u / (u ^ 2 + w ^ 2 + 1)) + v.2 * (2 * w / (u ^ 2 + w ^ 2 + 1))) *
              ((-u ^ 2 * e + e + w) / 2) = v.2
        field_simp [hΔ]
        linear_combination (1 - u ^ 2) * v.2 * hwe)

example : ∃ Φ : ℝ × ℝ → ℝ × ℝ,
    ContDiff ℝ 1 Φ ∧
    (∀ z, Φ (hyperbolicExpTestMap z) = z) ∧
    (∀ w, hyperbolicExpTestMap (Φ w) = w) := by
  have hS : ContDiff ℝ 1 hyperbolicExpTestMap := by
    unfold hyperbolicExpTestMap
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * Real.exp (-z.2)) :=
      contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg)
    have h2 : ContDiff ℝ 1
        (fun z : ℝ × ℝ ↦ (z.1 ^ 2 * Real.exp (-z.2) + Real.exp z.2 - Real.exp (-z.2)) / 2) :=
      (((contDiff_fst.pow 2).mul (Real.contDiff_exp.comp contDiff_snd.neg)).add
        (Real.contDiff_exp.comp contDiff_snd) |>.sub
        (Real.contDiff_exp.comp contDiff_snd.neg)).div_const 2
    exact h1.prodMk h2
  have hderiv : ∀ z,
      HasFDerivAt hyperbolicExpTestMap (hyperbolicExpTestLin z : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z :=
    fun z ↦ by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
        hasFDerivAt_snd
      have hexp_neg := (Real.hasDerivAt_exp (-z.2)).comp_hasFDerivAt z h2.neg
      have hexp_pos := (Real.hasDerivAt_exp z.2).comp_hasFDerivAt z h2
      have hf1 := h1.mul hexp_neg
      have hf2 := ((((h1.mul h1).mul hexp_neg).add hexp_pos).sub hexp_neg).const_mul (2 : ℝ)⁻¹
      have hprod := hf1.prodMk hf2
      have hwe : Real.exp (-z.2) * Real.exp z.2 = 1 := by simp [← Real.exp_add]
      refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
      · ext
        · rfl
        · change (p.1 ^ 2 * Real.exp (-p.2) + Real.exp p.2 - Real.exp (-p.2)) / 2 =
            (2 : ℝ)⁻¹ * (p.1 * p.1 * Real.exp (-p.2) + Real.exp p.2 - Real.exp (-p.2))
          ring
      · apply ContinuousLinearMap.ext
        rintro ⟨v₁, v₂⟩
        ext
        · change z.1 * (Real.exp (-z.2) * -v₂) + Real.exp (-z.2) * v₁ =
            v₁ * Real.exp (-z.2) + v₂ * -(z.1 * Real.exp (-z.2))
          ring
        · change (2 : ℝ)⁻¹ * (z.1 * z.1 * (Real.exp (-z.2) * -v₂) +
              Real.exp (-z.2) * (z.1 * v₁ + z.1 * v₁) +
              Real.exp z.2 * v₂ - Real.exp (-z.2) * -v₂) =
            v₁ * (z.1 * Real.exp (-z.2)) +
              v₂ * ((-(z.1 * Real.exp (-z.2)) ^ 2 * Real.exp z.2 + Real.exp z.2 +
                Real.exp (-z.2)) / 2)
          linear_combination (z.1 ^ 2 * Real.exp (-z.2) * v₂ / 2) * hwe
  have hsq : ∀ z v,
      (Real.exp (-z.2) * ((hyperbolicExpTestLin z).symm v).1) ^ 2 +
          ((hyperbolicExpTestLin z).symm v).2 ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := fun z v ↦ by
    set h := (hyperbolicExpTestLin z).symm v
    have hfv : hyperbolicExpTestLin z h = v := (hyperbolicExpTestLin z).apply_symm_apply v
    set u := z.1 * Real.exp (-z.2)
    set w := Real.exp (-z.2)
    set e := Real.exp z.2
    have hwe : w * e = 1 := by simp [w, e, ← Real.exp_add]
    have hv1 : v.1 = w * h.1 - u * h.2 := by
      have hfst := congrArg Prod.fst hfv.symm
      simp only [hyperbolicExpTestLin, ContinuousLinearEquiv.equivOfInverse_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hfst
      dsimp [u, w]
      linarith
    have hv2 : v.2 = u * h.1 + (-u ^ 2 * e + e + w) / 2 * h.2 := by
      have hsnd := congrArg Prod.snd hfv.symm
      simp only [hyperbolicExpTestLin, ContinuousLinearEquiv.equivOfInverse_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hsnd
      dsimp [u, w, e]
      linarith
    set dZ := u * h.1 + (-u ^ 2 * e + e - w) / 2 * h.2
    have hid : v.1 ^ 2 + v.2 ^ 2 - dZ ^ 2 = (w * h.1) ^ 2 + h.2 ^ 2 := by
      rw [hv1, hv2]
      dsimp [dZ]
      linear_combination (1 - u ^ 2) * h.2 ^ 2 * hwe
    nlinarith [sq_nonneg dZ]
  have hv_sq : ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := fun v ↦ by
    have hv1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : |v.1| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs, Prod.norm_def]; exact le_max_left _ _
      nlinarith [abs_nonneg v.1, sq_abs v.1]
    have hv2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      have h2 : |v.2| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs, Prod.norm_def]; exact le_max_right _ _
      nlinarith [abs_nonneg v.2, sq_abs v.2]
    linarith
  have hbd2 : ∀ z v, |((hyperbolicExpTestLin z).symm v).2| ≤ 2 * ‖v‖ := fun z v ↦ by
    have h1 : ((hyperbolicExpTestLin z).symm v).2 ^ 2 ≤ 2 * ‖v‖ ^ 2 :=
      le_trans (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hsq z v)) (hv_sq v)
    nlinarith [sq_abs ((hyperbolicExpTestLin z).symm v).2, norm_nonneg v]
  have hbd1 : ∀ z v, |((hyperbolicExpTestLin z).symm v).1| ≤ 2 * Real.exp z.2 * ‖v‖ := fun z v ↦ by
    have h1 : (Real.exp (-z.2) * ((hyperbolicExpTestLin z).symm v).1) ^ 2 ≤ 2 * ‖v‖ ^ 2 :=
      le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hsq z v)) (hv_sq v)
    have hprod : Real.exp (-z.2) * |((hyperbolicExpTestLin z).symm v).1| ≤ 2 * ‖v‖ := by
      have hw : 0 < Real.exp (-z.2) := Real.exp_pos _
      have habs : |Real.exp (-z.2) * ((hyperbolicExpTestLin z).symm v).1| =
          Real.exp (-z.2) * |((hyperbolicExpTestLin z).symm v).1| := by
        rw [abs_mul, abs_of_pos hw]
      nlinarith [sq_abs (Real.exp (-z.2) * ((hyperbolicExpTestLin z).symm v).1), norm_nonneg v]
    have he : 0 < Real.exp z.2 := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hprod he.le
    have hew : Real.exp z.2 * Real.exp (-z.2) = 1 := by simp [← Real.exp_add]
    calc |((hyperbolicExpTestLin z).symm v).1|
        = Real.exp z.2 * (Real.exp (-z.2) * |((hyperbolicExpTestLin z).symm v).1|) := by
            rw [← mul_assoc, hew, one_mul]
      _ ≤ Real.exp z.2 * (2 * ‖v‖) := hmul
      _ = 2 * Real.exp z.2 * ‖v‖ := by ring
  obtain ⟨Φ, hΦ_c1, hΦS, hSΦ, _⟩ :=
    exists_global_c1_inverse_of_exp_bound (by norm_num : (0 : ℝ) < 2) hS hderiv hbd2 hbd1
  exact ⟨Φ, hΦ_c1, hΦS, hSΦ⟩

example : ∃ Φ : ℝ → ℝ,
    ContDiff ℝ (⊤ : WithTop ℕ∞) Φ ∧
    (∀ x, Φ ((Real.exp x - Real.exp (-x)) / 2) = x) ∧
    (∀ y, (Real.exp (Φ y) - Real.exp (-(Φ y))) / 2 = y) := by
  let S : ℝ → ℝ := fun x ↦ (Real.exp x - Real.exp (-x)) / 2
  let c : ℝ → ℝ := fun x ↦ (Real.exp x + Real.exp (-x)) / 2
  have hc_ge : ∀ x : ℝ, 1 ≤ c x := fun x ↦ by
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hmul : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
    have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
    have hsum : Real.exp x * 2 ≤ Real.exp x * (Real.exp x + Real.exp (-x)) := by
      nlinarith
    have h2 : 2 ≤ Real.exp x + Real.exp (-x) := le_of_mul_le_mul_left hsum hexp
    dsimp [c]; linarith
  let L : ℝ → (ℝ ≃L[ℝ] ℝ) := fun x ↦
    ContinuousLinearEquiv.equivOfInverse
      (c x • ContinuousLinearMap.id ℝ ℝ) ((c x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun v ↦ by
        have hpos : c x ≠ 0 := by linarith [hc_ge x]
        simp [smul_eq_mul, inv_mul_cancel_left₀ hpos])
      (fun v ↦ by
        have hpos : c x ≠ 0 := by linarith [hc_ge x]
        simp [smul_eq_mul, mul_inv_cancel_left₀ hpos])
  have hS : ContDiff ℝ (⊤ : WithTop ℕ∞) S :=
    (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hderiv : ∀ x, HasFDerivAt S (L x : ℝ →L[ℝ] ℝ) x := fun x ↦ by
    have hd : HasDerivAt S (c x) x := by
      have h1 := (Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
      have h2 := h1.div_const 2
      have hderiv_eq : (Real.exp x - Real.exp (-x) * -1) / 2 = c x := by dsimp [c]; ring
      exact hderiv_eq ▸ h2
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [L]
  have hbd : ∀ x, ‖((L x).symm : ℝ →L[ℝ] ℝ)‖ ≤ 1 := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hpos : 0 < c x := lt_of_lt_of_le one_pos (hc_ge x)
    have hinv : (c x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hc_ge x)
    change |(c x)⁻¹ * v| ≤ 1 * |v|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg v)
  obtain ⟨Φ, hΦ_smooth, hΦS, hSΦ, _⟩ :=
    exists_global_contDiff_inverse_of_osgood_bound (E := ℝ) (F := ℝ) (S := S) (L := L)
      (ω := fun _ ↦ 1) (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
      continuousOn_const (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ one_pos)
      hS hderiv hbd fun M ↦
        ⟨max M 0 + 1, by positivity, by
          simp [intervalIntegral.integral_const, smul_eq_mul]
          linarith [le_max_left M 0]⟩
  exact ⟨Φ, hΦ_smooth, hΦS, hSΦ⟩

end PaperLib.Analysis.Calculus

end
