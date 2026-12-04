/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Euclidean `C¹` Regularity and Inductive Divergence-Form Schauder Bootstrap

This module establishes Euclidean weak-to-classical $C^1$ regularity and the inductive
$C^{k,\alpha}_{\mathrm{loc}} \to C^{k+1,\alpha}_{\mathrm{loc}}$ ($k \ge 1$, $0 < \alpha < 1$)
Schauder bootstrap for second-order divergence-form uniformly elliptic equations with smooth
coefficients on open Euclidean domains, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ConformalGeometry.contDiffOn_one_of_hasWeakFDerivOn`: $C^1$ regularity on an open
  Euclidean domain from a $W^{1,2}$ function admitting continuous value and weak-gradient
  representatives.
* `PaperLib.ConformalGeometry.exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ`: any
  $C^{k+1}$ map on an open domain has locally $\alpha$-Hölder $k$-th iterated Fréchet derivative
  for every $0 \le \alpha \le 1$.
* `PaperLib.ConformalGeometry.energyFormH1_eq_integral_w1p0_of_testFunction`: density extension of
  the weak divergence-form identity from test functions $\mathcal{D}(B, \mathbb{R})$ to
  $W_0^{1,2}(B)$.
* `PaperLib.ConformalGeometry.energyFormH1_restrictL_ofTestFunctionₗ`: compatibility of
  `energyFormH1` with `W1p.restrictL` and `TestFunction.monoCLM`.
* `PaperLib.ConformalGeometry.exists_contDiffOn_succ_of_energyFormH1`: inductive
  $C^{k,\alpha}_{\mathrm{loc}} \to C^{k+1,\alpha}_{\mathrm{loc}}$ ($k \ge 1$) Schauder bootstrap
  for divergence-form uniformly elliptic equations with smooth coefficients.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, Berlin, 2001. doi:10.1007/978-3-642-61798-0
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987),
  no. 1, 37–91. doi:10.1090/s0273-0979-1987-15514-5
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
  RealInnerProductSpace Topology

namespace PaperLib.ConformalGeometry

/-! ### 1. Euclidean `C¹` regularity from `W^{1,2}` with continuous weak gradient -/

/-- If `u ∈ W^{1,2}(Ω)` on an open set `Ω ⊆ E` has a continuous representative `u_rep` on `Ω` and
a continuous representative `g_rep` of its weak gradient on `Ω`, then `u_rep` is `C¹` on `Ω` with
Fréchet derivative `innerSL ℝ (g_rep x)` at every `x ∈ Ω`. -/
theorem contDiffOn_one_of_hasWeakFDerivOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (u : W1p (volume : Measure E) Ω 2)
    {u_rep : E → ℝ} {g_rep : E → E}
    (hu_ae : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u_rep)
    (hg_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict (Ω : Set E)] g_rep)
    (hu_cont : ContinuousOn u_rep Ω) (hg_cont : ContinuousOn g_rep Ω) :
    ContDiffOn ℝ 1 u_rep Ω ∧
      ∀ x ∈ (Ω : Set E), HasFDerivAt u_rep (innerSL ℝ (g_rep x)) x := by
  have hw : HasWeakFDerivOn volume Ω u_rep (fun x ↦ innerSL ℝ (g_rep x)) :=
    ((W1p.hasWeakFDerivOn u).congr_ae hu_ae).congr_ae_deriv
      (hg_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  obtain ⟨w, hw_c1, hw_ae, hw_fd⟩ := hw.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn hg_cont)
  have heq : EqOn u_rep w Ω := Measure.eqOn_open_of_ae_eq hw_ae Ω.isOpen hu_cont hw_c1.continuousOn
  exact ⟨hw_c1.congr heq, fun x hx ↦
    (hw_fd x hx).congr_of_eventuallyEq (Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) heq)⟩

/-! ### 2. Local `C^{k, α}` calculus -/

section LocalHolder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private def LocalHolderContDiffOn (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ (k : ℕ) f s ∧
    ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) U

private lemma inner_gradient_apply {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [CompleteSpace E'] (f : E' → ℝ) (x v : E') : inner ℝ (∇ f x) v = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

omit [NormedSpace ℝ E] in
private lemma holderOnWith_comp_linearIsometryEquiv (e : F ≃ₗᵢ[ℝ] G) {K α : ℝ≥0}
    {f : E → F} {s : Set E} (hf : HolderOnWith K α f s) :
    HolderOnWith K α (fun x ↦ e (f x)) s := fun x hx y hy ↦ by
  simpa [e.isometry.edist_eq] using hf x hx y hy

omit [NormedSpace ℝ E] in
private lemma holderOnWith_comp_clm (L : F →L[ℝ] G) {K α : ℝ≥0} {f : E → F} {s : Set E}
    (hf : HolderOnWith K α f s) : HolderOnWith (‖L‖₊ * K) α (fun x ↦ L (f x)) s :=
  fun x hx y hy ↦ by
    calc edist (L (f x)) (L (f y)) ≤ ↑‖L‖₊ * edist (f x) (f y) := L.lipschitzWith (f x) (f y)
      _ ≤ ↑‖L‖₊ * (↑K * edist x y ^ (α : ℝ)) := by gcongr; exact hf x hx y hy
      _ = ↑(‖L‖₊ * K) * edist x y ^ (α : ℝ) := by push_cast; ring

private lemma localHolderContDiffOn_zero_iff {α : ℝ≥0} {f : E → F} {s : Set E} :
    LocalHolderContDiffOn 0 α f s ↔
      ContinuousOn f s ∧ ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f U := by
  refine ⟨fun ⟨hcd, hH⟩ ↦ ⟨hcd.continuousOn, fun x hx ↦
      let ⟨U, hU, K, hK⟩ := hH x hx
      ⟨U, hU, K, by simpa [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
        using holderOnWith_comp_linearIsometryEquiv (continuousMultilinearCurryFin0 ℝ E F) hK⟩⟩,
    fun ⟨hcont, hH⟩ ↦ ⟨contDiffOn_zero.2 hcont, fun x hx ↦
      let ⟨U, hU, K, hK⟩ := hH x hx
      ⟨U, hU, K, (holderOnWith_comp_linearIsometryEquiv
        (continuousMultilinearCurryFin0 ℝ E F).symm hK).congr fun y _ ↦ by
          ext v; simp [continuousMultilinearCurryFin0_symm_apply]⟩⟩⟩

private lemma localHolderContDiffOn_succ_iff {k : ℕ} {α : ℝ≥0} {f : E → F} {s : Set E}
    (hs : IsOpen s) :
    LocalHolderContDiffOn (k + 1) α f s ↔
      DifferentiableOn ℝ f s ∧ LocalHolderContDiffOn k α (fderiv ℝ f) s := by
  have heq : ∀ x, iteratedFDeriv ℝ (k + 1) f x =
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (iteratedFDeriv ℝ k (fderiv ℝ f) x) :=
    fun _ ↦ iteratedFDeriv_succ_eq_comp_right
  refine ⟨fun ⟨hcd, hH⟩ ↦ ⟨hcd.differentiableOn (by norm_num),
      hcd.fderiv_of_isOpen hs (by exact_mod_cast Nat.le_refl (k + 1)), fun x hx ↦ ?_⟩,
    fun ⟨hdiff, hcd', hH'⟩ ↦ ⟨by
      have h' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f s :=
        (contDiffOn_succ_iff_fderiv_of_isOpen hs).2 ⟨hdiff, fun hω ↦ absurd hω (by simp), hcd'⟩
      exact_mod_cast h', fun x hx ↦ let ⟨U, hU, K, hK⟩ := hH' x hx
      ⟨U, hU, K, (holderOnWith_comp_linearIsometryEquiv
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm hK).congr fun y _ ↦ (heq y).symm⟩⟩⟩
  obtain ⟨U, hU, K, hK⟩ := hH x hx
  refine ⟨U, hU, K, (holderOnWith_comp_linearIsometryEquiv
    (continuousMultilinearCurryRightEquiv' ℝ k E F) hK).congr fun y _ ↦ ?_⟩
  change (continuousMultilinearCurryRightEquiv' ℝ k E F) (iteratedFDeriv ℝ (k + 1) f y) = _
  rw [heq y, LinearIsometryEquiv.apply_symm_apply]

private lemma localHolderContDiffOn_mono {k : ℕ} {α : ℝ≥0} {f : E → F} {s t : Set E}
    (hf : LocalHolderContDiffOn k α f s) (hts : t ⊆ s) : LocalHolderContDiffOn k α f t :=
  ⟨hf.1.mono hts, fun x hx ↦ hf.2 x (hts hx)⟩

private lemma localHolderContDiffOn_congr {k : ℕ} {α : ℝ≥0} {f g : E → F} {s : Set E}
    (hs : IsOpen s) (hf : LocalHolderContDiffOn k α f s) (heq : EqOn f g s) :
    LocalHolderContDiffOn k α g s := by
  refine ⟨hf.1.congr heq.symm, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, K, hK⟩ := hf.2 x hx
  refine ⟨U ∩ s, Filter.inter_mem hU (hs.mem_nhds hx), K,
    (hK.mono inter_subset_left).congr fun y hy ↦ ?_⟩
  have hev : g =ᶠ[𝓝 y] f := Filter.eventually_of_mem (hs.mem_nhds hy.2) heq.symm
  exact (hev.iteratedFDeriv ℝ k).self_of_nhds.symm

private lemma localHolderContDiffOn_const (k : ℕ) (α : ℝ≥0) (c : F) (s : Set E) :
    LocalHolderContDiffOn k α (fun _ : E ↦ c) s := by
  refine ⟨contDiffOn_const, fun _ _ ↦ ⟨Set.univ, Filter.univ_mem, 0, fun y _ z _ ↦ ?_⟩⟩
  cases k with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (fun _ : E ↦ c) y = iteratedFDeriv ℝ 0 (fun _ : E ↦ c) z := by
      ext v; simp [iteratedFDeriv_zero_apply]
    simp [h0]
  | succ k => simp [iteratedFDeriv_succ_const]

/-- Any `C^{k + 1}` map on an open subset of a finite-dimensional real normed space has locally
`α`-Hölder `k`-th iterated Fréchet derivative for every `0 ≤ α ≤ 1`. -/
theorem exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ [FiniteDimensional ℝ E]
    {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) :
    ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) U := by
  intro x hx
  obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hx)
  have hg_c1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ k f) s := fun y hy ↦
    ((hf.contDiffAt (hs.mem_nhds hy)).iteratedFDeriv_right (m := 1)
      (by exact_mod_cast (by omega : 1 + k ≤ k + 1))).contDiffWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((hg_c1.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hcl)
  have hlip : LipschitzOnWith (Real.toNNReal (max M 0)) (iteratedFDeriv ℝ k f) (closedBall x r) :=
    (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hg_c1.contDiffAt (hs.mem_nhds (hcl hy))).differentiableAt one_ne_zero)
      fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hM y hy).trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hg_c1.continuousOn.mono hcl)
  exact ⟨closedBall x r, closedBall_mem_nhds x hr, _,
    hlip.holderOnWith_of_norm_le (M := Real.toNNReal (max B 0))
      (fun y hy ↦ by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hB y hy).trans (le_max_left _ _)) hα1⟩

private lemma localHolderContDiffOn_of_contDiffOn_succ [FiniteDimensional ℝ E]
    {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) : LocalHolderContDiffOn k α f s :=
  ⟨hf.of_le (by exact_mod_cast Nat.le_succ k),
    exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ hα1 hs hf⟩

private lemma localHolderContDiffOn_add {k : ℕ} {α : ℝ≥0} {f g : E → F} {s : Set E}
    (hs : IsOpen s) (hf : LocalHolderContDiffOn k α f s) (hg : LocalHolderContDiffOn k α g s) :
    LocalHolderContDiffOn k α (fun x ↦ f x + g x) s := by
  refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
  obtain ⟨U₁, hU₁, K₁, hK₁⟩ := hf.2 x hx; obtain ⟨U₂, hU₂, K₂, hK₂⟩ := hg.2 x hx
  let W : Set E := U₁ ∩ U₂ ∩ s
  exact ⟨W, Filter.inter_mem (Filter.inter_mem hU₁ hU₂) (hs.mem_nhds hx), K₁ + K₂,
    ((hK₁.mono (t := W) (inter_subset_left.trans inter_subset_left)).add
      (hK₂.mono (t := W) (inter_subset_left.trans inter_subset_right))).congr fun y hy ↦
      (iteratedFDeriv_add_apply (hf.1.contDiffAt (hs.mem_nhds hy.2))
        (hg.1.contDiffAt (hs.mem_nhds hy.2))).symm⟩

private lemma localHolderContDiffOn_sub {k : ℕ} {α : ℝ≥0} {f g : E → F} {s : Set E}
    (hs : IsOpen s) (hf : LocalHolderContDiffOn k α f s) (hg : LocalHolderContDiffOn k α g s) :
    LocalHolderContDiffOn k α (fun x ↦ f x - g x) s := by
  have hneg : LocalHolderContDiffOn k α (fun x ↦ -g x) s :=
    ⟨hg.1.neg, fun x hx ↦ let ⟨U, hU, K, hK⟩ := hg.2 x hx
      ⟨U, hU, K, fun y hy z hz ↦ by
        have h1 : ∀ w, iteratedFDeriv ℝ k (fun x ↦ -g x) w = -iteratedFDeriv ℝ k g w := fun w ↦ by
          rw [← iteratedFDeriv_neg_apply]; rfl
        simpa only [h1, edist_neg_neg] using hK y hy z hz⟩⟩
  simpa only [sub_eq_add_neg] using localHolderContDiffOn_add hs hf hneg

private lemma localHolderContDiffOn_sum {ι : Type*} {k : ℕ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s)
    (t : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ t, LocalHolderContDiffOn k α (f i) s) :
    LocalHolderContDiffOn k α (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using localHolderContDiffOn_const k α (0 : F) s
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact localHolderContDiffOn_add hs (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma localHolderContDiffOn_of_locally {k : ℕ} {α : ℝ≥0} {f : E → F} {s : Set E}
    (hloc : ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ LocalHolderContDiffOn k α f U) :
    LocalHolderContDiffOn k α f s :=
  ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦
      let ⟨U, hUo, hxU, hU⟩ := hloc x hx; ⟨U, hUo, hxU, hU.1.mono inter_subset_right⟩,
    fun x hx ↦ let ⟨_, _, hxU, hU⟩ := hloc x hx; hU.2 x hxU⟩

end LocalHolder

private lemma localHolderContDiffOn_clm_comp.{u} {E F G : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s)
    (L : F →L[ℝ] G) {f : E → F} (hf : LocalHolderContDiffOn k α f s) :
    LocalHolderContDiffOn k α (fun x ↦ L (f x)) s := by
  induction k generalizing F G with
  | zero =>
    rw [localHolderContDiffOn_zero_iff] at hf ⊢
    exact ⟨L.continuous.comp_continuousOn hf.1, fun x hx ↦
      let ⟨U, hU, K, hK⟩ := hf.2 x hx; ⟨U, hU, ‖L‖₊ * K, holderOnWith_comp_clm L hK⟩⟩
  | succ k ih =>
    rw [localHolderContDiffOn_succ_iff hs] at hf ⊢
    exact ⟨L.differentiable.comp_differentiableOn hf.1,
      localHolderContDiffOn_congr hs (ih (ContinuousLinearMap.compL ℝ E F G L) hf.2) fun x hx ↦
        (L.hasFDerivAt.comp x (hf.1.differentiableAt (hs.mem_nhds hx)).hasFDerivAt).fderiv.symm⟩

private lemma localHolderContDiffOn_bilin.{u} {E F₁ F₂ F₃ : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {s : Set E} (hs : IsOpen s)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : LocalHolderContDiffOn k α f₁ s) (hf₂ : LocalHolderContDiffOn k α f₂ s) :
    LocalHolderContDiffOn k α (fun x ↦ B (f₁ x) (f₂ x)) s := by
  induction k generalizing F₁ F₂ F₃ with
  | zero =>
    rw [localHolderContDiffOn_zero_iff] at hf₁ hf₂ ⊢
    refine ⟨(B.continuous.comp_continuousOn hf₁.1).clm_apply hf₂.1, fun x hx ↦ ?_⟩
    obtain ⟨U₁, hU₁, K₁, hK₁⟩ := hf₁.2 x hx; obtain ⟨U₂, hU₂, K₂, hK₂⟩ := hf₂.2 x hx
    obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) (hs.mem_nhds hx))
    have hcl₁ := hcl.trans (inter_subset_left.trans inter_subset_left)
    have hcl₂ := hcl.trans (inter_subset_left.trans inter_subset_right)
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf₁.1.mono (hcl.trans inter_subset_right))
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf₂.1.mono (hcl.trans inter_subset_right))
    set M₁' : ℝ≥0 := Real.toNNReal (max M₁ 0); set M₂' : ℝ≥0 := Real.toNNReal (max M₂ 0)
    set C₀ : ℝ≥0 := ‖B‖₊ * (M₁' * K₂ + K₁ * M₂')
    refine ⟨closedBall x r, closedBall_mem_nhds x hr, C₀, fun y hy z hz ↦ ?_⟩
    have hdist_le : dist (B (f₁ y) (f₂ y)) (B (f₁ z) (f₂ z)) ≤ (C₀ : ℝ) * dist y z ^ (α : ℝ) := by
      have hsplit : B (f₁ y) (f₂ y) - B (f₁ z) (f₂ z) =
          B (f₁ y) (f₂ y - f₂ z) + B (f₁ y - f₁ z) (f₂ z) := by simp [map_sub]
      rw [dist_eq_norm, hsplit]
      have hK₁' : ‖f₁ y - f₁ z‖ ≤ (K₁ : ℝ) * dist y z ^ (α : ℝ) := by
        rw [← dist_eq_norm]; exact hK₁.dist_le (hcl₁ hy) (hcl₁ hz)
      have hK₂' : ‖f₂ y - f₂ z‖ ≤ (K₂ : ℝ) * dist y z ^ (α : ℝ) := by
        rw [← dist_eq_norm]; exact hK₂.dist_le (hcl₂ hy) (hcl₂ hz)
      have hM₁y : ‖f₁ y‖ ≤ M₁' := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hM₁ y hy).trans (le_max_left _ _)
      have hM₂z : ‖f₂ z‖ ≤ M₂' := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hM₂ z hz).trans (le_max_left _ _)
      calc ‖B (f₁ y) (f₂ y - f₂ z) + B (f₁ y - f₁ z) (f₂ z)‖
          ≤ ‖B‖ * ‖f₁ y‖ * ‖f₂ y - f₂ z‖ + ‖B‖ * ‖f₁ y - f₁ z‖ * ‖f₂ z‖ :=
            (norm_add_le _ _).trans (add_le_add
              (by simpa [mul_assoc] using B.le_opNorm₂ (f₁ y) (f₂ y - f₂ z))
              (by simpa [mul_assoc] using B.le_opNorm₂ (f₁ y - f₁ z) (f₂ z)))
        _ ≤ ‖B‖ * M₁' * ((K₂ : ℝ) * dist y z ^ (α : ℝ)) +
            ‖B‖ * ((K₁ : ℝ) * dist y z ^ (α : ℝ)) * M₂' := by gcongr
        _ = (C₀ : ℝ) * dist y z ^ (α : ℝ) := by
            simp only [C₀, NNReal.coe_mul, NNReal.coe_add, coe_nnNorm]; ring
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (B (f₁ y) (f₂ y)) (B (f₁ z) (f₂ z)))
        ≤ ENNReal.ofReal ((C₀ : ℝ) * dist y z ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hdist_le
      _ = ↑C₀ * ENNReal.ofReal (dist y z) ^ (α : ℝ) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C₀), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α)]
  | succ k ih =>
    have hf₁_k := localHolderContDiffOn_of_contDiffOn_succ hα1 hs hf₁.1
    have hf₂_k := localHolderContDiffOn_of_contDiffOn_succ hα1 hs hf₂.1
    rw [localHolderContDiffOn_succ_iff hs] at hf₁ hf₂ ⊢
    let B₁ : F₂ →L[ℝ] (E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] F₃) :=
      (ContinuousLinearMap.compL ℝ E F₁ F₃).comp B.flip
    let B₂ : F₁ →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₃) :=
      (ContinuousLinearMap.compL ℝ E F₂ F₃).comp B
    have hfd_at : ∀ x ∈ s, HasFDerivAt (fun y ↦ B (f₁ y) (f₂ y))
        (B₁ (f₂ x) (fderiv ℝ f₁ x) + B₂ (f₁ x) (fderiv ℝ f₂ x)) x := fun x hx ↦ by
      have hB := (B.isBoundedBilinearMap.hasFDerivAt (f₁ x, f₂ x)).comp x
        ((hf₁.1.differentiableAt (hs.mem_nhds hx)).hasFDerivAt.prodMk
          (hf₂.1.differentiableAt (hs.mem_nhds hx)).hasFDerivAt)
      refine hB.congr_fderiv ?_; ext v
      change B (f₁ x) (fderiv ℝ f₂ x v) + B (fderiv ℝ f₁ x v) (f₂ x) =
        B (fderiv ℝ f₁ x v) (f₂ x) + B (f₁ x) (fderiv ℝ f₂ x v)
      exact add_comm _ _
    exact ⟨fun x hx ↦ (hfd_at x hx).differentiableAt.differentiableWithinAt,
      localHolderContDiffOn_congr hs
        (localHolderContDiffOn_add hs (ih B₁ hf₂_k hf₁.2) (ih B₂ hf₁_k hf₂.2))
        fun x hx ↦ (hfd_at x hx).fderiv.symm⟩

private lemma localHolderContDiffOn_fderiv_apply.{u} {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : LocalHolderContDiffOn (k + 1) α f s) (v : E) :
    LocalHolderContDiffOn k α (fun x ↦ fderiv ℝ f x v) s :=
  localHolderContDiffOn_clm_comp hs (ContinuousLinearMap.apply ℝ F v)
    ((localHolderContDiffOn_succ_iff hs).1 hf).2

/-! ### 3. Divergence-form energy identities and inductive Schauder bootstrap -/

private lemma continuous_of_continuousOn_tsupport_subset {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F}
    (hcont : ContinuousOn f Ω) (hsupp : tsupport f ⊆ Ω) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ Ω
  · exact hcont.continuousAt (hΩ.mem_nhds hx)
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsupp h)).symm

private lemma integrable_mul_testFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {g : E → ℝ} (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ g x * φ x) (volume.restrict (Ω : Set E)) :=
  (Continuous.integrable_of_hasCompactSupport
    (continuous_of_continuousOn_tsupport_subset Ω.isOpen (hg.mul φ.continuous.continuousOn)
      (tsupport_mul_subset_right.trans φ.tsupport_subset))
    φ.hasCompactSupport.mul_left).integrableOn

private lemma setIntegral_mul_lineDeriv_eq_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x in (Ω : Set E), f x * lineDeriv ℝ (φ : E → ℝ) x v =
      -∫ x in (Ω : Set E), fderiv ℝ f x v * φ x := by
  have hcont_df : ContinuousOn (fun y ↦ fderiv ℝ f y v) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen Ω.isOpen (m := 0) (by norm_num))).continuousOn
  have hw := hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := Ω) (v := v)
    (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hcont_df.locallyIntegrableOn Ω.isOpen.measurableSet)
    fun x hx ↦ ((hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hibp := (hasWeakLineDerivOn_iff (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hcont_df.locallyIntegrableOn Ω.isOpen.measurableSet)).1 hw
    φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (φ.tsupport_subset h)
        simp [hev.lineDeriv_eq],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]]
  simpa only [smul_eq_mul, mul_comm] using hibp

private lemma inner_gradient_testFunction_eq_sum {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (v : EuclideanSpace ℝ (Fin (n + 1))) (ψ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ v (∇ (ψ : _ → ℝ) x) =
      ∑ j : Fin (n + 1), v j * ((LineDeriv.lineDerivOp
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) ψ : 𝓓(Ω, ℝ)) : _ → ℝ) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm, ← EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ (∇ (ψ : _ → ℝ) x) j,
      real_inner_comm, inner_gradient_apply]; rfl

private lemma setIntegral_inner_gradient_eq_neg_div {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : ContDiffOn ℝ 1 G Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set _), inner ℝ (G x) (∇ (φ : _ → ℝ) x) =
      -∫ x in (Ω : Set _), (∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ G y j) x
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) * φ x := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hcomp : ∀ j : Fin (n + 1), ContDiffOn ℝ 1 (fun y ↦ G y j) Ω := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearMap).contDiff.comp_contDiffOn hG
  simp_rw [inner_gradient_testFunction_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mul_testFunction (hcomp j).continuousOn _]
  have hterm : ∀ j : Fin (n + 1),
      ∫ x in (Ω : Set _), G x j * ((LineDeriv.lineDerivOp (b j) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x =
        -∫ x in (Ω : Set _), fderiv ℝ (fun y ↦ G y j) x (b j) * φ x := fun j ↦ by
    have hl : ∀ x, ((LineDeriv.lineDerivOp (b j) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x =
        lineDeriv ℝ (φ : _ → ℝ) x (b j) := fun x ↦
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (b j)).lineDeriv.symm
    simp_rw [hl]; exact setIntegral_mul_lineDeriv_eq_neg (hcomp j) φ (b j)
  have hint_rhs : ∀ j : Fin (n + 1),
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ G y j) x (b j) * φ x) (volume.restrict (Ω : Set _)) :=
    fun j ↦ integrable_mul_testFunction
      (((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp_contDiffOn
        ((hcomp j).fderiv_of_isOpen Ω.isOpen (m := 0) (by norm_num))).continuousOn) φ
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ ↦ hint_rhs j]
  congr 1; exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ (Finset.sum_mul _ _ _).symm

private lemma setIntegral_inner_gradient_lineDerivOp_eq_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : ContDiffOn ℝ 1 G Ω) (φ : 𝓓(Ω, ℝ)) (i : Fin (n + 1)) :
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∫ x in (Ω : Set _), inner ℝ (G x) (∇ ((LineDeriv.lineDerivOp (b i) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x) =
      -∫ x in (Ω : Set _), inner ℝ (fderiv ℝ G x (b i)) (∇ (φ : _ → ℝ) x) := by
  intro b
  let pCLM : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearMap
  have hcomp : ∀ j, ContDiffOn ℝ 1 (fun y ↦ G y j) Ω := fun j ↦ (pCLM j).contDiff.comp_contDiffOn hG
  have h_comm : ∀ (j : Fin (n + 1)) x,
      ((LineDeriv.lineDerivOp (b j) (LineDeriv.lineDerivOp (b i) φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) :
          _ → ℝ) x =
        lineDeriv ℝ ((LineDeriv.lineDerivOp (b j) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x (b i) := fun j x ↦ by
    have hφ2 : ContDiffAt ℝ 2 (φ : _ → ℝ) x := φ.contDiff.contDiffAt.of_le (by simp)
    have hfd : ∀ v, HasFDerivAt (fun y ↦ fderiv ℝ (φ : _ → ℝ) y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (φ : _ → ℝ)) x)) x := fun v ↦
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : ((LineDeriv.lineDerivOp (b j)
        (LineDeriv.lineDerivOp (b i) φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) : _ → ℝ) x =
        fderiv ℝ (fderiv ℝ (φ : _ → ℝ)) x (b j) (b i) :=
      congrFun (congrArg DFunLike.coe (hfd (b i)).fderiv) (b j)
    have h2 : lineDeriv ℝ ((LineDeriv.lineDerivOp (b j) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x (b i) =
        fderiv ℝ (fderiv ℝ (φ : _ → ℝ)) x (b i) (b j) :=
      ((hfd (b j)).hasLineDerivAt (b i)).lineDeriv
    rw [h1, h2]
    exact hφ2.isSymmSndFDerivAt (by norm_num) (b j) (b i)
  have hcont_dG : ∀ j, ContinuousOn (fun x ↦ (fderiv ℝ G x (b i)) j) Ω := fun j ↦
    (pCLM j).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) (b i)).continuous
        |>.comp_continuousOn (hG.fderiv_of_isOpen Ω.isOpen (m := 0) (by norm_num)).continuousOn)
  have hterm : ∀ j, ∫ x in (Ω : Set _), G x j *
        ((LineDeriv.lineDerivOp (b j) (LineDeriv.lineDerivOp (b i) φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) :
          _ → ℝ) x = -∫ x in (Ω : Set _), (fderiv ℝ G x (b i)) j *
        ((LineDeriv.lineDerivOp (b j) φ : 𝓓(Ω, ℝ)) : _ → ℝ) x := fun j ↦ by
    simp_rw [h_comm j]
    rw [setIntegral_mul_lineDeriv_eq_neg (hcomp j) (LineDeriv.lineDerivOp (b j) φ) (b i)]
    congr 1
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hfd_j : fderiv ℝ (fun z ↦ G z j) x (b i) = (fderiv ℝ G x (b i)) j :=
      congrFun (congrArg DFunLike.coe ((pCLM j).hasFDerivAt.comp x
        ((hG.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
        (b i)
    rw [hfd_j]
  simp_rw [inner_gradient_testFunction_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mul_testFunction (hcomp j).continuousOn _,
    integral_finsetSum _ fun j _ ↦ integrable_mul_testFunction (hcont_dG j) _,
    Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib]

/-- Density extension of a weak divergence-form identity from test functions `𝓓(B, ℝ)` to
`W1p0 volume B 2`. -/
theorem energyFormH1_eq_integral_w1p0_of_testFunction {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (u : W1p volume B 2)
    (ha : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hf : MemLp f 2 (volume.restrict (B : Set _)))
    (hφ : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in (B : Set _), f ξ * φ ξ)
    (v : W1p0 volume B 2) :
    energyFormH1 a 0 0 u (v : W1p volume B 2) =
      ∫ ξ in (B : Set _), f ξ * W1p.value (v : W1p volume B 2) ξ := by
  let f_lp := hf.toLp f
  have hmem := w1p0Submodule_subset_of_isClosed
    (isClosed_eq (energyFormH1L ha u).continuous ((innerSL ℝ f_lp).comp W1p.valueL).continuous)
    fun φ ↦ by
      rw [Set.mem_ofPred_eq, energyFormH1L_apply]
      change energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) =
        ⟪f_lp, W1p.valueL (W1p.ofTestFunctionₗ volume B 2 φ)⟫_ℝ
      rw [hφ φ, W1p.valueL_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with ξ h1 h2
      have h1' : f_lp ξ = f ξ := h1; rw [RCLike.inner_apply, conj_trivial, h1', h2, mul_comm]
  have hv : energyFormH1L ha u (v : W1p volume B 2) =
      ⟪f_lp, W1p.valueL (v : W1p volume B 2)⟫_ℝ := @hmem (v : W1p volume B 2) v.2
  rw [show energyFormH1 a 0 0 u (v : W1p volume B 2) = energyFormH1L ha u (v : W1p volume B 2) from
    (energyFormH1L_apply ha u _).symm, hv, W1p.valueL_apply, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun ξ (h1 : f_lp ξ = f ξ) ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, mul_comm])

/-- Compatibility of `energyFormH1` with `W1p.restrictL` on test functions extended by zero via
`TestFunction.monoCLM`. -/
theorem energyFormH1_restrictL_ofTestFunctionₗ {d : ℕ}
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} (hV : V ≤ Ω)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : W1p volume Ω 2) (φ : 𝓓(V, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hV u) (W1p.ofTestFunctionₗ volume V 2 φ) =
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ φ)) := by
  let φΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hφΩ_eq : (φΩ : _ → ℝ) = (φ : _ → ℝ) := funext fun x ↦ by
    simp [φΩ, TestFunction.monoCLM_apply, hV]
  have hgrad_V : (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) : _ → _) =ᵐ[
      volume.restrict (V : Set _)] ∇ (φ : _ → ℝ) :=
    W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := V) (p := 2) φ ▸
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 φ
  have hgrad_Ω : (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φΩ) : _ → _) =ᵐ[
      volume.restrict (Ω : Set _)] ∇ (φ : _ → ℝ) :=
    (W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) φΩ ▸
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φΩ).mono fun _ h ↦ by
        rw [h, hφΩ_eq]
  rw [energyFormH1_def, energyFormH1_def]
  have h_out : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) \ (V : Set _) →
      energyIntegrand (a x) 0 0 (jetField u x)
        (jetField (W1p.ofTestFunctionₗ volume Ω 2 φΩ) x) = 0 := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hgrad_Ω] with x hgx hx
    have hev : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦ hx.2 (φ.tsupport_subset hmem)
    have hgx' : (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φΩ) : _ → _) x = 0 := by
      rw [hgx hx.1]; simp [gradient, hev.fderiv_eq]
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgx', WithLp.ofLp_zero,
      zero_dotProduct]
  change ∫ x in (V : Set _), energyIntegrand (a x) 0 0 (jetField (W1p.restrictL hV u) x)
      (jetField (W1p.ofTestFunctionₗ volume V 2 φ) x) =
    ∫ x in (Ω : Set _), energyIntegrand (a x) 0 0 (jetField u x)
      (jetField (W1p.ofTestFunctionₗ volume Ω 2 φΩ) x)
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    Ω.isOpen.measurableSet.nullMeasurableSet hV h_out]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hV u, hgrad_V,
    ae_restrict_of_ae_restrict_of_subset hV hgrad_Ω] with x hgu hgv hgΩ
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgu, hgv, hgΩ]

private lemma weak_eq_restrict {n : ℕ} {Ω W : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hW : W ≤ Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : W1p volume Ω 2}
    (hweak : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in (Ω : Set _), inner ℝ (G x) (∇ (φ : _ → ℝ) x)) + ∫ x in (Ω : Set _), h x * φ x)
    (ψ : 𝓓(W, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hW u) (W1p.ofTestFunctionₗ volume W 2 ψ) =
      (∫ x in (W : Set _), inner ℝ (G x) (∇ (ψ : _ → ℝ) x)) + ∫ x in (W : Set _), h x * ψ x := by
  let ψΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ ψ
  have hψΩ_eq : (ψΩ : _ → ℝ) = (ψ : _ → ℝ) := funext fun x ↦ by
    simp [ψΩ, TestFunction.monoCLM_apply, hW]
  rw [energyFormH1_restrictL_ofTestFunctionₗ hW a u ψ, hweak ψΩ]
  congr 1
  · rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet hW
      (Filter.Eventually.of_forall fun x hx ↦ by
        have hev : (ψΩ : _ → ℝ) =ᶠ[𝓝 x] 0 := by
          rw [hψΩ_eq]; exact notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx.2 (ψ.tsupport_subset h)
        simp [gradient, hev.fderiv_eq]), hψΩ_eq]
  · rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet hW
      (Filter.Eventually.of_forall fun x hx ↦ by
        have h0 : ψΩ x = 0 := by
          rw [hψΩ_eq]; exact image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (ψ.tsupport_subset h)
        simp [h0]), hψΩ_eq]

private def diffForcing {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (h u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  fderiv ℝ G x (b i) -
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm
      ((Matrix.of fun p q ↦ fderiv ℝ (fun y ↦ a y p q) x (b i)) *ᵥ (∇ u_rep x).ofLp) -
    h x • b i

private lemma energyFormH1_w1p0_of_div_forcing {n : ℕ}
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV_cpt : IsCompact (closure V.carrier)) (hV_cl : closure V.carrier ⊆ Ω.carrier)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hG : ContDiffOn ℝ 1 G Ω)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : ContinuousOn h Ω) {u : W1p volume Ω 2}
    (hweak : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in (Ω : Set _), inner ℝ (G x) (∇ (φ : _ → ℝ) x)) + ∫ x in (Ω : Set _), h x * φ x) :
    let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun x ↦ h x - ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ G y j) x (b j)
    ∃ hf : MemLp f 2 (volume.restrict (V : Set _)), ∀ v : W1p0 volume V 2,
        energyFormH1 a 0 0 (W1p.restrictL (subset_closure.trans hV_cl) u) (v : W1p volume V 2) =
          ∫ x in (V : Set _), hf.toLp f x * W1p.value (v : W1p volume V 2) x := by
  intro b f; have hV_Ω : V ≤ Ω := subset_closure.trans hV_cl
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (V : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hV_cpt
      ((continuousOn_pi.2 fun p ↦ continuousOn_pi.2 fun q ↦ (ha_cd p q).continuousOn).mono hV_cl)
      continuousOn_const continuousOn_const
  have hdivG_cont : ContinuousOn (fun x ↦ ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ G y j) x (b j)) Ω :=
    continuousOn_finsetSum _ fun j _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp_contDiffOn
        ((((ContinuousLinearMap.proj (R := ℝ) j).comp
          (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearMap).contDiff.comp_contDiffOn
          hG).fderiv_of_isOpen Ω.isOpen (m := 0) (by norm_num))).continuousOn
  have hf_memLp : MemLp f 2 (volume.restrict (V : Set _)) :=
    ((hh.sub hdivG_cont).mono hV_cl).memLp_restrict_of_subset_isCompact
      hV_cpt V.isOpen.measurableSet subset_closure 2
  refine ⟨hf_memLp, fun v ↦ ?_⟩
  rw [energyFormH1_eq_integral_w1p0_of_testFunction (W1p.restrictL hV_Ω u) ha_memLp hf_memLp
    (fun φ ↦ by
      rw [weak_eq_restrict hV_Ω hweak φ, setIntegral_inner_gradient_eq_neg_div (hG.mono hV_Ω) φ,
        add_comm, ← sub_eq_add_neg,
        ← integral_sub (integrable_mul_testFunction (hh.mono hV_Ω) φ)
          (integrable_mul_testFunction (hdivG_cont.mono hV_Ω) φ)]
      exact setIntegral_congr_fun V.isOpen.measurableSet fun x _ ↦ by dsimp only [f]; ring) v]
  exact integral_congr_ae (hf_memLp.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma exists_w1p_lineDeriv_of_energyFormH1 {n : ℕ}
    {Ω V W : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV_cpt : IsCompact (closure V.carrier)) (hV_cl : closure V.carrier ⊆ Ω.carrier)
    (hW_cpt : IsCompact (closure W.carrier)) (hW_cl : closure W.carrier ⊆ V.carrier)
    (hW_Ω : W ≤ Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn Ω.carrier a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hG : ContDiffOn ℝ 1 G Ω)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : ContinuousOn h Ω) {u : W1p volume Ω 2}
    (hweak : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in (Ω : Set _), inner ℝ (G x) (∇ (φ : _ → ℝ) x)) + ∫ x in (Ω : Set _), h x * φ x)
    (i : Fin (n + 1)) :
    ∃ d_i : W1p volume W 2, HasWeakLineDerivOn volume W (W1p.value (W1p.restrictL hW_Ω u))
        (W1p.value d_i) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  have hV_Ω : V ≤ Ω := subset_closure.trans hV_cl; have hW_V : W ≤ V := subset_closure.trans hW_cl
  obtain ⟨_, huV_w1p0⟩ := energyFormH1_w1p0_of_div_forcing hV_cpt hV_cl ha_cd hG hh hweak
  obtain ⟨U, hU⟩ := (ha_ell.mono_set hV_Ω).exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    (locallyLipschitzOn_matrixBilinearForm_of_contDiffOn V.isOpen fun p q ↦
      ((ha_cd p q).mono hV_Ω).of_le (by simp))
    (memLp_top_const _) (memLp_top_const _) huV_w1p0 hW_cpt hW_cl
  obtain ⟨d_i, hd_weak_U, -⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
  exact ⟨d_i, hd_weak_U.congr_ae (by rw [← Wkp.value_lowerOrder_one U, hU,
    W1p.restrictL_restrictL hV_Ω hW_V u])⟩

private lemma differentiated_energyFormH1_eq {n : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_cd : ∀ p q, ContDiffOn ℝ ∞ (fun x ↦ a x p q) W)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hG : ContDiffOn ℝ 1 G W)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : ContinuousOn h W)
    {u_W d_i : W1p volume W 2} {u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u_rep W)
    (hu_ae : (W1p.value u_W : _ → ℝ) =ᵐ[volume.restrict (W : Set _)] u_rep) (i : Fin (n + 1))
    (hd_weak : HasWeakLineDerivOn volume W (W1p.value u_W) (W1p.value d_i)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))
    (huW_weak : ∀ ψ : 𝓓(W, ℝ), energyFormH1 a 0 0 u_W (W1p.ofTestFunctionₗ volume W 2 ψ) =
        (∫ x in (W : Set _), inner ℝ (G x) (∇ (ψ : _ → ℝ) x)) + ∫ x in (W : Set _), h x * ψ x)
    (φ : 𝓓(W, ℝ)) :
    energyFormH1 a 0 0 d_i (W1p.ofTestFunctionₗ volume W 2 φ) =
      ∫ x in (W : Set _), inner ℝ (diffForcing a G h u_rep i x) (∇ (φ : _ → ℝ) x) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have huW_grad_ae : (W1p.gradient u_W : _ → _) =ᵐ[volume.restrict (W : Set _)] ∇ u_rep := by
    have hall : ∀ᵐ x ∂volume.restrict (W : Set _),
        ∀ j : Fin (n + 1), inner ℝ (W1p.gradient u_W x) (b j) = inner ℝ (∇ u_rep x) (b j) :=
      ae_all_iff.2 fun j ↦ by
        have hcd_dj : ContinuousOn (fun x ↦ fderiv ℝ u_rep x (b j)) W :=
          ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp_contDiffOn
            (hu_c1.fderiv_of_isOpen W.isOpen (m := 0) (by norm_num))).continuousOn
        have hw_rep := hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := W)
          (hu_c1.continuousOn.locallyIntegrableOn W.isOpen.measurableSet)
          (hcd_dj.locallyIntegrableOn W.isOpen.measurableSet)
          fun x hx ↦ ((hu_c1.contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt
            one_ne_zero).hasFDerivAt.hasLineDerivAt (b j)
        exact ((((W1p.hasWeakFDerivOn u_W).congr_ae hu_ae).hasWeakLineDerivOn (b j)).ae_eq
          hw_rep).mono fun _ hx ↦ by rw [inner_gradient_apply]; exact hx
    exact hall.mono fun x hx ↦ ext_inner_right ℝ fun v ↦ by
      rw [← b.sum_repr v, inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, inner_smul_right, hx j]
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn ha_cd hd_weak φ,
    huW_weak (LineDeriv.lineDerivOp (b i) φ), setIntegral_inner_gradient_lineDerivOp_eq_neg hG φ i]
  let B : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x ↦
    Matrix.of fun p q ↦ fderiv ℝ (fun y ↦ a y p q) x (b i)
  let V₁ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ fderiv ℝ G x (b i)
  let V₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm (B x *ᵥ (∇ u_rep x).ofLp)
  let V₃ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ h x • b i
  have hB_term : energyFormH1 B 0 0 u_W (W1p.ofTestFunctionₗ volume W 2 φ) =
      ∫ x in (W : Set _), inner ℝ (V₂ x) (∇ (φ : _ → ℝ) x) := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [huW_grad_ae,
      W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := W) (p := 2) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := W) 2 φ] with x hgu hgφ
    simp only [Pi.zero_apply, energyIntegrand_apply, jetField_apply, driftForm_apply,
      massForm_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgu, hgφ]
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [V₂, star_trivial]
  have hh_term : ∫ x in (W : Set _),
      h x * ((LineDeriv.lineDerivOp (b i) φ : 𝓓(W, ℝ)) : _ → ℝ) x =
      ∫ x in (W : Set _), inner ℝ (V₃ x) (∇ (φ : _ → ℝ) x) :=
    setIntegral_congr_fun W.isOpen.measurableSet fun x _ ↦ by
      rw [real_inner_smul_left, real_inner_comm, inner_gradient_apply]; rfl
  let cCLM : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearMap
  have hint_fn : ∀ v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContinuousOn v W → Integrable (fun x ↦ inner ℝ (v x) (∇ (φ : _ → ℝ) x))
        (volume.restrict (W : Set _)) := fun v hv ↦ by
    simp_rw [inner_gradient_testFunction_eq_sum]
    exact integrable_finsetSum _ fun j _ ↦
      integrable_mul_testFunction ((cCLM j).continuous.comp_continuousOn hv) _
  have hv1 : ContinuousOn V₁ W :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) (b i)).continuous
      |>.comp_continuousOn (hG.fderiv_of_isOpen W.isOpen (m := 0) (by norm_num)).continuousOn
  have hv2 : ContinuousOn V₂ W := by
    have hgu_c : ContinuousOn (∇ u_rep) W := (InnerProductSpace.toDual ℝ _).symm.continuous
      |>.comp_continuousOn (hu_c1.fderiv_of_isOpen W.isOpen (m := 0) (by norm_num)).continuousOn
    refine (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearMap.continuous
      |>.comp_continuousOn (continuousOn_pi.2 fun p ↦ ?_)
    change ContinuousOn (fun x ↦ ∑ q : Fin (n + 1), B x p q * (∇ u_rep x).ofLp q) W
    exact continuousOn_finsetSum _ fun q _ ↦
      (((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn
        ((ha_cd p q).fderiv_of_isOpen W.isOpen (m := 0) (by simp))).continuousOn).mul
        ((cCLM q).continuous.comp_continuousOn hgu_c)
  have h12 : Integrable (fun x ↦ inner ℝ (V₁ x) (∇ (φ : _ → ℝ) x) -
      inner ℝ (V₂ x) (∇ (φ : _ → ℝ) x)) (volume.restrict (W : Set _)) :=
    (hint_fn V₁ hv1).sub (hint_fn V₂ hv2)
  rw [hB_term, hh_term, show -(-(∫ x in (W : Set _), inner ℝ (V₁ x) (∇ (φ : _ → ℝ) x)) +
      ∫ x in (W : Set _), inner ℝ (V₃ x) (∇ (φ : _ → ℝ) x)) -
      ∫ x in (W : Set _), inner ℝ (V₂ x) (∇ (φ : _ → ℝ) x) =
      (∫ x in (W : Set _), inner ℝ (V₁ x) (∇ (φ : _ → ℝ) x) - inner ℝ (V₂ x) (∇ (φ : _ → ℝ) x)) -
      ∫ x in (W : Set _), inner ℝ (V₃ x) (∇ (φ : _ → ℝ) x) by
        rw [integral_sub (hint_fn V₁ hv1) (hint_fn V₂ hv2)]; ring,
    ← integral_sub h12 (hint_fn V₃ (hh.smul continuousOn_const))]
  exact setIntegral_congr_fun W.isOpen.measurableSet fun _ _ ↦ by
    dsimp only [diffForcing, V₁, V₂, V₃, B]; rw [inner_sub_left, inner_sub_left]

private lemma localHolderContDiffOn_diff_forcing {n m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {W : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_cd : ∀ p q, ContDiffOn ℝ ∞ (fun x ↦ a x p q) W)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : LocalHolderContDiffOn (m + 1) α G W)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : LocalHolderContDiffOn m α h W)
    {u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : LocalHolderContDiffOn (m + 1) α u_rep W)
    (i : Fin (n + 1)) : LocalHolderContDiffOn m α (diffForcing a G h u_rep i) W := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have h2 : LocalHolderContDiffOn m α (fun x ↦ (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm
      ((Matrix.of fun p q ↦ fderiv ℝ (fun y ↦ a y p q) x (b i)) *ᵥ (∇ u_rep x).ofLp)) W := by
    have hsum_eq : EqOn
        (fun x ↦ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          (fderiv ℝ (fun y ↦ a y p q) x (b i) * fderiv ℝ u_rep x (b q)) • b p)
        (fun x ↦ (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm
          ((Matrix.of fun p q ↦ fderiv ℝ (fun y ↦ a y p q) x (b i)) *ᵥ (∇ u_rep x).ofLp))
        W := fun x _ ↦ by
      ext p
      have hc : ∀ p' : Fin (n + 1), (b p').ofLp p = if p = p' then 1 else 0 := fun p' ↦ by
        rw [EuclideanSpace.basisFun_apply]; exact PiLp.single_apply 2 ℝ p' (1 : ℝ) p
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hc, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte]
        change ∑ q, fderiv ℝ (fun y ↦ a y p q) x (b i) * fderiv ℝ u_rep x (b q) =
          ∑ q, fderiv ℝ (fun y ↦ a y p q) x (b i) * (∇ u_rep x).ofLp q
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [← EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ (∇ u_rep x) q, real_inner_comm,
            inner_gradient_apply]
      · intro p' _ hp'; simp [Ne.symm hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    refine localHolderContDiffOn_congr W.isOpen
      (localHolderContDiffOn_sum W.isOpen _ fun p _ ↦
        localHolderContDiffOn_sum W.isOpen _ fun q _ ↦
          localHolderContDiffOn_clm_comp W.isOpen ((ContinuousLinearMap.id ℝ ℝ).smulRight (b p))
            (localHolderContDiffOn_bilin hα1 W.isOpen (ContinuousLinearMap.mul ℝ ℝ)
              (localHolderContDiffOn_of_contDiffOn_succ hα1 W.isOpen
                ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn
                  ((ha_cd p q).fderiv_of_isOpen W.isOpen
                    (m := ((m + 1 : ℕ) : WithTop ℕ∞)) (by simp))))
              (localHolderContDiffOn_fderiv_apply W.isOpen hu (b q)))) hsum_eq
  exact localHolderContDiffOn_sub W.isOpen
    (localHolderContDiffOn_sub W.isOpen (localHolderContDiffOn_fderiv_apply W.isOpen hG (b i)) h2)
    (localHolderContDiffOn_clm_comp W.isOpen ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)) hh)

private lemma localHolderContDiffOn_fderiv_of_coords {n k : ℕ} {α : ℝ≥0}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsOpen s)
    {u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hdir : ∀ i : Fin (n + 1), LocalHolderContDiffOn k α
        (fun x ↦ fderiv ℝ u_rep x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) s) :
    LocalHolderContDiffOn k α (fderiv ℝ u_rep) s := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hsum_eq : EqOn
      (fun x ↦ ∑ i : Fin (n + 1), (fderiv ℝ u_rep x (b i)) • innerSL ℝ (b i))
      (fderiv ℝ u_rep) s := fun x _ ↦ by
    ext v; rw [FunLike.coe_sum, Finset.sum_apply]; conv_rhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, map_smul, innerSL_apply_apply, b.repr_apply_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]
  exact localHolderContDiffOn_congr hs
    (localHolderContDiffOn_sum hs _ fun i _ ↦ localHolderContDiffOn_clm_comp hs
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (b i))) (hdir i))
    hsum_eq

private lemma locallyIntegrableOn_of_memLp_two {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {W : Opens E} {f : E → F}
    (hf : MemLp f 2 (volume.restrict W.carrier)) : LocallyIntegrableOn f W.carrier volume :=
  fun y hy ↦ by
    obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hy)
    have : IsFiniteMeasure (volume.restrict (closedBall y r)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall y r).measure_lt_top.ne
    exact ⟨closedBall y r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hr),
      (hf.mono_measure (Measure.restrict_mono hcl le_rfl)).integrable one_le_two⟩

private lemma localHolderContDiffOn_one_on_subopen_of_div_rhs {n : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {W B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hR : 0 < R) (hthick : thickening R B.carrier ⊆ W.carrier)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn B.carrier a lam Lam) {Ka KG : ℝ≥0}
    (hKa : HolderOnWith Ka α (fun x ↦ matrixBilinearForm (a x)) (thickening R B.carrier))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hKG : HolderOnWith KG α G (thickening R B.carrier))
    {d : W1p volume W 2} {d_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hd_cont : ContinuousOn d_rep B)
    (hd_ae : (W1p.value d : _ → ℝ) =ᵐ[volume.restrict W.carrier] d_rep)
    (hd_weak : ∀ φ : 𝓓(W, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume W 2 φ) =
        ∫ x in W.carrier, inner ℝ (G x) (∇ (φ : _ → ℝ) x)) :
    LocalHolderContDiffOn 1 α d_rep B := by
  have hB_W : B ≤ W := (self_subset_thickening hR _).trans hthick
  obtain ⟨_, -, hSchauder⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα hα1 (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * R ^ (α : ℝ))
  have hgrad_hold := hSchauder ha_ell hKa hKG le_rfl hd_weak hR hthick
  obtain ⟨hc1, hfderiv⟩ := contDiffOn_one_of_hasWeakFDerivOn (W1p.restrictL hB_W d)
    (Filter.EventuallyEq.trans (W1p.value_restrictL_ae hB_W d)
      (ae_restrict_of_ae_restrict_of_subset hB_W hd_ae))
    (Filter.EventuallyEq.trans (W1p.gradient_restrictL_ae hB_W d)
      (ae_restrict_of_ae_restrict_of_subset hB_W (ae_eq_restrict_preciseRepresentative W.isOpen
        (locallyIntegrableOn_of_memLp_two (Lp.memLp (W1p.gradient d))))))
    hd_cont (hgrad_hold.continuousOn hα)
  have hfd_eq : EqOn (fderiv ℝ d_rep)
      (fun y ↦ innerSL ℝ (preciseRepresentative volume (W1p.gradient d : _ → _) y)) B :=
    fun y hy ↦ (hfderiv y hy).fderiv
  exact (localHolderContDiffOn_succ_iff B.isOpen).2 ⟨hc1.differentiableOn one_ne_zero,
    localHolderContDiffOn_zero_iff.2
      ⟨((innerSL ℝ).continuous.comp_continuousOn (hgrad_hold.continuousOn hα)).congr hfd_eq,
        fun y hy ↦ ⟨B, B.isOpen.mem_nhds hy, _,
          (holderOnWith_comp_clm (innerSL ℝ) hgrad_hold).congr hfd_eq.symm⟩⟩⟩

private lemma localHolderContDiffOn_one_of_div_rhs {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {W : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn W.carrier a lam Lam)
    (ha_cd : ∀ p q, ContDiffOn ℝ ∞ (fun x ↦ a x p q) W)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : LocalHolderContDiffOn 0 α G W) {d : W1p volume W 2}
    {d_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hd_cont : ContinuousOn d_rep W)
    (hd_ae : (W1p.value d : _ → ℝ) =ᵐ[volume.restrict W.carrier] d_rep)
    (hd_weak : ∀ φ : 𝓓(W, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume W 2 φ) =
        ∫ x in W.carrier, inner ℝ (G x) (∇ (φ : _ → ℝ) x)) :
    LocalHolderContDiffOn 1 α d_rep W := by
  have hlip := locallyLipschitzOn_matrixBilinearForm_of_contDiffOn W.isOpen fun p q ↦
    (ha_cd p q).of_le (by simp)
  refine localHolderContDiffOn_of_locally fun x hxW ↦ ?_
  obtain ⟨K₁, U₁, hU₁, hKU₁⟩ := hlip hxW
  rw [nhdsWithin_eq_nhds.2 (W.isOpen.mem_nhds hxW)] at hU₁
  obtain ⟨U₂, hU₂, KG, hKG⟩ := (localHolderContDiffOn_zero_iff.1 hG).2 x hxW
  obtain ⟨ρ, hρ, hρ_sub⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) (W.isOpen.mem_nhds hxW))
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
    (hlip.continuousOn.mono (hρ_sub.trans inter_subset_right))
  have hKa := (hKU₁.mono (hρ_sub.trans (inter_subset_left.trans inter_subset_left)))
    |>.holderOnWith_of_norm_le (M := Real.toNNReal (max B₀ 0)) (fun y hy ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hB₀ y hy).trans (le_max_left _ _)) hα1.le
  let Bρ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x (ρ / 2), isOpen_ball⟩
  have hthick_sub : thickening (ρ / 4) Bρ.carrier ⊆ closedBall x ρ := by
    change thickening (ρ / 4) (ball x (ρ / 2)) ⊆ closedBall x ρ
    rw [thickening_ball (by linarith) (half_pos hρ)]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hthick_W := hthick_sub.trans (hρ_sub.trans inter_subset_right)
  have hBρ_W : Bρ ≤ W := (self_subset_thickening (by linarith) _).trans hthick_W
  exact ⟨Bρ, Bρ.isOpen, mem_ball_self (half_pos hρ),
    localHolderContDiffOn_one_on_subopen_of_div_rhs hα hα1 (by linarith) hthick_W
      (ha_ell.mono_set hBρ_W) (hKa.mono hthick_sub)
      (hKG.mono (hthick_sub.trans (hρ_sub.trans (inter_subset_left.trans inter_subset_right))))
      (hd_cont.mono hBρ_W) hd_ae hd_weak⟩

private lemma localHolderContDiffOn_succ_of_energyFormH1 {n : ℕ} (m : ℕ)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn Ω.carrier a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : LocalHolderContDiffOn (m + 1) α G Ω)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh : LocalHolderContDiffOn m α h Ω)
    {u : W1p volume Ω 2} {u_rep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : LocalHolderContDiffOn (m + 1) α u_rep Ω)
    (hu_ae : (W1p.value u : _ → ℝ) =ᵐ[volume.restrict Ω.carrier] u_rep)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω.carrier, inner ℝ (G x) (∇ (φ : _ → ℝ) x)) + ∫ x in Ω.carrier, h x * φ x) :
    LocalHolderContDiffOn (m + 2) α u_rep Ω := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  induction m generalizing Ω a lam Lam G h u u_rep with
  | zero | succ m ih =>
    refine localHolderContDiffOn_of_locally fun x₀ hx₀ ↦ ?_
    obtain ⟨r, hr, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
    let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
    let W : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (r / 2), isOpen_ball⟩
    have hV_cl : closure V.carrier ⊆ Ω.carrier := by
      change closure (ball x₀ (3 * r / 4)) ⊆ Ω.carrier
      exact (closure_ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))).trans hcl
    have hW_cl : closure W.carrier ⊆ V.carrier := by
      change closure (ball x₀ (r / 2)) ⊆ ball x₀ (3 * r / 4)
      exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
    have hV_cpt : IsCompact (closure V.carrier) := (isCompact_closedBall x₀ r).of_isClosed_subset
      isClosed_closure (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith)))
    have hW_cpt : IsCompact (closure W.carrier) := (isCompact_closedBall x₀ r).of_isClosed_subset
      isClosed_closure (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith)))
    have hW_Ω : W ≤ Ω := (subset_closure.trans hW_cl).trans (subset_closure.trans hV_cl)
    have hG1 : ContDiffOn ℝ 1 G Ω := hG.1.of_le (by exact_mod_cast Nat.le_add_left 1 _)
    have hu1 : ContDiffOn ℝ 1 u_rep Ω := hu.1.of_le (by exact_mod_cast Nat.le_add_left 1 _)
    have hdir : ∀ i : Fin (n + 1), LocalHolderContDiffOn _ α (fun x ↦ fderiv ℝ u_rep x (b i)) W :=
      fun i ↦ by
        obtain ⟨d_i, hd_weak⟩ := exists_w1p_lineDeriv_of_energyFormH1 hV_cpt hV_cl hW_cpt hW_cl hW_Ω
          ha_ell ha_cd hG1 hh.1.continuousOn hweak i
        have huW_ae : (W1p.value (W1p.restrictL hW_Ω u) : _ → ℝ) =ᵐ[volume.restrict W.carrier]
            u_rep := Filter.EventuallyEq.trans (W1p.value_restrictL_ae hW_Ω u)
              (ae_restrict_of_ae_restrict_of_subset hW_Ω hu_ae)
        have hcd_di : ContinuousOn (fun x ↦ fderiv ℝ u_rep x (b i)) W :=
          ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn
            (hu1.fderiv_of_isOpen Ω.isOpen (m := 0) (by norm_num))).continuousOn.mono hW_Ω
        have hw_rep := hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := W)
          ((hu1.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet).mono_set hW_Ω)
          (hcd_di.locallyIntegrableOn W.isOpen.measurableSet)
          fun x hx ↦ ((hu1.contDiffAt (Ω.isOpen.mem_nhds (hW_Ω hx))).differentiableAt
            one_ne_zero).hasFDerivAt.hasLineDerivAt (b i)
        have hG_i := localHolderContDiffOn_diff_forcing hα1.le (fun p q ↦ (ha_cd p q).mono hW_Ω)
          (localHolderContDiffOn_mono hG hW_Ω) (localHolderContDiffOn_mono hh hW_Ω)
          (localHolderContDiffOn_mono hu hW_Ω) i
        have hd_eq := fun φ ↦ differentiated_energyFormH1_eq (fun p q ↦ (ha_cd p q).mono hW_Ω)
          (hG1.mono hW_Ω) (hh.1.continuousOn.mono hW_Ω) (hu1.mono hW_Ω) huW_ae i hd_weak
          (weak_eq_restrict hW_Ω hweak) φ
        first
        | exact localHolderContDiffOn_one_of_div_rhs hα hα1 (ha_ell.mono_set hW_Ω)
            (fun p q ↦ (ha_cd p q).mono hW_Ω) hG_i hcd_di ((hd_weak.congr_ae huW_ae).ae_eq hw_rep)
            hd_eq
        | exact ih (ha_ell.mono_set hW_Ω) (fun p q ↦ (ha_cd p q).mono hW_Ω) hG_i
            (localHolderContDiffOn_const m α (0 : ℝ) W.carrier)
            (localHolderContDiffOn_fderiv_apply W.isOpen (localHolderContDiffOn_mono hu hW_Ω) (b i))
            ((hd_weak.congr_ae huW_ae).ae_eq hw_rep) fun φ ↦ by rw [hd_eq φ]; simp
    exact ⟨W, W.isOpen, mem_ball_self (half_pos hr),
      (localHolderContDiffOn_succ_iff W.isOpen).2
        ⟨(hu1.differentiableOn one_ne_zero).mono hW_Ω,
          localHolderContDiffOn_fderiv_of_coords W.isOpen hdir⟩⟩

/-- **Inductive `C^{k, α}_{loc} → C^{k + 1, α}_{loc}` divergence-form Schauder bootstrap.**
Let `Ω ⊆ ℝ^{n + 1}` be open, let `a` be smooth and uniformly elliptic on `Ω`, and let `0 < α < 1`.
If `u ∈ W^{1, 2}(Ω)` admits a `C^{k, α}_{loc}(Ω)` representative (`k ≥ 1`) and satisfies the weak
divergence-form equation `energyFormH1 a 0 0 u φ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω h φ` with
`G ∈ C^{k, α}_{loc}(Ω)` and `h ∈ C^{k - 1, α}_{loc}(Ω)`, then `u` admits a
`C^{k + 1, α}_{loc}(Ω)` representative. -/
theorem exists_contDiffOn_succ_of_energyFormH1 {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha_ell : UniformlyEllipticOn (Ω : Set _) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG_cd : ContDiffOn ℝ (k : ℕ) G Ω)
    (hG_hold : ∀ x ∈ (Ω : Set _), ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ k G) U)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh_cd : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) h Ω)
    (hh_hold : ∀ x ∈ (Ω : Set _), ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ (k - 1) h) U)
    {u : W1p volume Ω 2}
    (hu_rep : ∃ u₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ((W1p.value u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] u₀) ∧
      ContDiffOn ℝ (k : ℕ) u₀ Ω ∧
      ∀ x ∈ (Ω : Set _), ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k u₀) U)
    (hweak : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in (Ω : Set _), inner ℝ (G x) (∇ (φ : _ → ℝ) x)) +
          ∫ x in (Ω : Set _), h x * φ x) :
    ∃ u₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ((W1p.value u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] u₁) ∧
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u₁ Ω ∧
      ∀ x ∈ (Ω : Set _), ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K α (iteratedFDeriv ℝ (k + 1) u₁) U := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨u₀, hu_ae, hu_cd, hu_hold⟩ := hu_rep
  have hres := localHolderContDiffOn_succ_of_energyFormH1 m hα hα1 ha_ell ha_cd
    ⟨hG_cd, hG_hold⟩ ⟨hh_cd, hh_hold⟩ ⟨hu_cd, hu_hold⟩ hu_ae hweak
  exact ⟨u₀, hu_ae, hres.1, hres.2⟩

/-- Unconditional non-degenerate Euclidean witness for `exists_contDiffOn_succ_of_energyFormH1` on
the unit ball in `ℝ²` (`k = 1`, `α = 1 / 2`, `a = I₂`, nonzero smooth bump `u = φ`, `G = ∇φ`,
`h = 0`). -/
private example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport,
      χ.tsupport_eq.symm ▸ closedBall_subset_ball (by norm_num)⟩
    let u : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
    ∃ u₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ((W1p.value u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] u₁) ∧
      ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u₁ Ω ∧
      ∀ x ∈ (Ω : Set _), ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ (1 + 1) u₁) U := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport,
    χ.tsupport_eq.symm ▸ closedBall_subset_ball (by norm_num)⟩
  let u : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
  let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have ha_ell : UniformlyEllipticOn (Ω : Set _) a 1 1 :=
    uniformlyEllipticOn_iff.2 ⟨zero_lt_one, le_rfl, fun x _ ↦ ⟨fun v ↦ by
      rw [one_mul, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial],
      fun v w ↦ by
        rw [one_mul, show v.ofLp ⬝ᵥ (a x *ᵥ w.ofLp) = inner ℝ w v by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [a, star_trivial]]
        exact (abs_real_inner_le_norm w v).trans (by rw [mul_comm])⟩⟩
  have hG_cd : ContDiffOn ℝ ∞ (∇ (φ : _ → ℝ)) Ω :=
    ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
      (φ.contDiff.fderiv_right (by simp))).contDiffOn
  have hweak : ∀ ψ : 𝓓(Ω, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in (Ω : Set _), inner ℝ (∇ (φ : _ → ℝ) x) (∇ (ψ : _ → ℝ) x)) +
          ∫ x in (Ω : Set _), (0 : ℝ) * ψ x := fun ψ ↦ by
    rw [energyFormH1_def]
    simp only [zero_mul, integral_zero, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
      W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) ψ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hgφ hgψ
    have hgφ' : (W1p.gradient u : _ → _) x = ∇ (φ : _ → ℝ) x := hgφ
    simp only [a, Pi.zero_apply, energyIntegrand_apply, jetField_apply, driftForm_apply,
      massForm_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgφ', hgψ,
      Matrix.one_mulVec]
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact exists_contDiffOn_succ_of_energyFormH1 1 le_rfl (α := 1 / 2) (by norm_num) (by norm_num)
    ha_ell (fun _ _ ↦ contDiffOn_const) (hG_cd.of_le (by simp))
    (exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (by norm_num) Ω.isOpen
      (hG_cd.of_le (by simp)))
    contDiffOn_const
    (exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (by norm_num) Ω.isOpen contDiffOn_const)
    ⟨φ, W1p.value_ofTestFunctionₗ_ae (p := 2) φ, (φ.contDiff.of_le (by simp)).contDiffOn,
      exists_holderOnWith_iteratedFDeriv_of_contDiffOn_succ (by norm_num) Ω.isOpen
        (φ.contDiff.of_le (by simp)).contDiffOn⟩
    hweak

end PaperLib.ConformalGeometry
