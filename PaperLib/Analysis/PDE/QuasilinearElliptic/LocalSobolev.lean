/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Local First-Order Sobolev Spaces `W^{1,p}_{\mathrm{loc}}(Ω)` and Essential Infima

This module develops local first-order Sobolev spaces `W^{1,p}_{\mathrm{loc}}(Ω)` on open
domains `Ω ⊆ ℝⁿ`, together with the scale-invariant critical Sobolev ball inequality
(`1 < p < n`, `κ = n / (n - p)`) and a guarded real-valued essential infimum API on sets
`S ⊆ ℝⁿ`.

## Main declarations

* `PDE.HasWeakW1pLoc`: local `Lᵖ` and weak Fréchet derivative membership on `Ω`.
* `PDE.HasWeakW1pLoc.memLp_of_isCompact`: compact-set `Lᵖ` membership.
* `PDE.HasWeakW1pLoc.exists_w1p_of_isBounded`: global `W1p` representation on bounded
  compactly contained open subdomains.
* `PDE.HasWeakW1pLoc.mono`, `.congr_ae`, `.neg`, `.add_const`, `.const_sub`, `.posPart`,
  `.minConst`, and `PDE.hasWeakW1pLoc_of_contDiffOn`: structural closure properties.
* `PDE.HasWeakW1pLoc.ball_sobolev_mul_comp`: scale-invariant critical Sobolev ball inequality
  for `η * (G ∘ u)` (`1 < p < n`, `κ = n / (n - p)`).
* `PDE.essInfENNOn`, `PDE.essInfOn`, `PDE.essInfENNOn_lt_top`, `PDE.ofReal_essInfOn`,
  `PDE.essInfOn_ae_le`, `PDE.le_essInfOn_iff`, `PDE.essInfOn_anti`,
  `PDE.essInfOn_congr_ae`, `PDE.essInfOn_univ_eq_zero_iff`,
  `PDE.volume_inter_lt_ne_zero_of_essInfOn_minConst_lt`, and `PDE.essInfOn_eq_minConst_of_pos`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

/-! ### Local first-order Sobolev spaces `W^{1,p}_{\mathrm{loc}}(Ω)` -/

section WeakW1pLoc

/-- Local first-order Sobolev regularity `(u, gradU) ∈ W^{1,p}_{\mathrm{loc}}(Ω)`: strong
measurability on `Ω`, `Lᵖ` integrability on every closed ball contained in `Ω`, and weak
Fréchet differentiability `∇u = gradU` on `Ω`. -/
structure HasWeakW1pLoc {n : ℕ} (p : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Strong `volume`-measurability of `u` on `Ω`. -/
  aestronglyMeasurable_val :
    AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  /-- Strong `volume`-measurability of `gradU` on `Ω`. -/
  aestronglyMeasurable_grad :
    AEStronglyMeasurable gradU (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  /-- Local `Lᵖ` membership of `u` on compactly contained balls. -/
  memLp_val_ball : ∀ x₀ r, 0 < r →
    Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r))
  /-- Local `Lᵖ` membership of `gradU` on compactly contained balls. -/
  memLp_grad_ball : ∀ x₀ r, 0 < r →
    Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    MemLp gradU (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r))
  /-- Weak Fréchet differentiability of `u` on `Ω` with gradient `gradU`. -/
  hasWeakFDeriv : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gradU x))

variable {n : ℕ} {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma memLp_of_ball_cover {F : Type*} [NormedAddCommGroup F]
    {q : ENNReal} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf_ball : ∀ x₀ r, 0 < r →
      Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      MemLp f q (volume.restrict (Metric.ball x₀ r)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    MemLp f q (volume.restrict K) := by
  classical
  have hcov : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 Ω.isOpen x (hKΩ hx)
    exact ⟨R / 2, half_pos hR, (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRO⟩
  choose r hr_pos hr_sub using hcov
  obtain ⟨t, _, ht_cov⟩ := hK.elim_nhds_subcover
    (fun x ↦ if hx : x ∈ K then Metric.ball x (r x hx) else ∅) fun x hx ↦ by
      rw [dite_eq_left hx]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos x hx))
  have hmem_union : ∀ s : Finset (EuclideanSpace ℝ (Fin n)),
      MemLp f q (volume.restrict (⋃ x ∈ s, if hx : x ∈ K then Metric.ball x (r x hx) else ∅)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine (MemLp.add_measure ?_ ih).mono_measure (Measure.restrict_union_le _ _)
        by_cases ha : a ∈ K
        · rw [dite_eq_left ha]
          exact hf_ball a (r a ha) (hr_pos a ha) (hr_sub a ha)
        · rw [dite_eq_right ha]
          simp
  exact (hmem_union t).mono_measure (Measure.restrict_mono ht_cov le_rfl)

/-- A `W^{1,p}_{\mathrm{loc}}(Ω)` pair belongs to `Lᵖ(K)` on every compact subset `K ⊆ Ω`. -/
theorem HasWeakW1pLoc.memLp_of_isCompact (hu : HasWeakW1pLoc p Ω u gradU)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    MemLp u (ENNReal.ofReal p) (volume.restrict K) ∧
      MemLp gradU (ENNReal.ofReal p) (volume.restrict K) :=
  ⟨memLp_of_ball_cover hu.memLp_val_ball hK hKΩ,
    memLp_of_ball_cover hu.memLp_grad_ball hK hKΩ⟩

/-- On any bounded open subdomain `W` with `closure W ⊆ Ω`, a `W^{1,p}_{\mathrm{loc}}(Ω)` pair is
represented by an element of `W1p volume W (ENNReal.ofReal p)`. -/
theorem HasWeakW1pLoc.exists_w1p_of_isBounded (hp : 1 ≤ p) (hu : HasWeakW1pLoc p Ω u gradU)
    {W : Opens (EuclideanSpace ℝ (Fin n))}
    (hW_bdd : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_sub : closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ w : W1p volume W (ENNReal.ofReal p),
      W1p.value w =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] u ∧
        W1p.gradient w =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] gradU := by
  intro _
  obtain ⟨hu_cl, hg_cl⟩ := hu.memLp_of_isCompact hW_bdd.isCompact_closure hW_sub
  have hres : volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (closure (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    Measure.restrict_mono subset_closure le_rfl
  have huW := hu_cl.mono_measure hres
  have hgW := hg_cl.mono_measure hres
  have hDW : MemLp (fun x ↦ innerSL ℝ (gradU x)) (ENNReal.ofReal p)
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    hgW.of_le ((innerSL ℝ).continuous.comp_aestronglyMeasurable hgW.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨w, hw_val, hw_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    huW hDW (hu.hasWeakFDeriv.mono (subset_closure.trans hW_sub))
  exact ⟨w, hw_val, hw_grad.trans (ae_of_all _ fun x ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (gradU x))⟩

/-- Restricting a `W^{1,p}_{\mathrm{loc}}(Ω)` function to an open subdomain `Ω' ≤ Ω`. -/
theorem HasWeakW1pLoc.mono (hu : HasWeakW1pLoc p Ω u gradU)
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ≤ Ω) :
    HasWeakW1pLoc p Ω' u gradU where
  aestronglyMeasurable_val :=
    hu.aestronglyMeasurable_val.mono_measure (Measure.restrict_mono hΩ le_rfl)
  aestronglyMeasurable_grad :=
    hu.aestronglyMeasurable_grad.mono_measure (Measure.restrict_mono hΩ le_rfl)
  memLp_val_ball := fun x₀ r hr hsub ↦ hu.memLp_val_ball x₀ r hr (hsub.trans hΩ)
  memLp_grad_ball := fun x₀ r hr hsub ↦ hu.memLp_grad_ball x₀ r hr (hsub.trans hΩ)
  hasWeakFDeriv := hu.hasWeakFDeriv.mono hΩ

/-- On the empty open set `⊥`, every pair `(u, gradU)` satisfies `HasWeakW1pLoc`. -/
@[simp]
theorem hasWeakW1pLoc_bot {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasWeakW1pLoc p ⊥ u gradU where
  aestronglyMeasurable_val := by simp
  aestronglyMeasurable_grad := by simp
  memLp_val_ball := fun x₀ r hr hsub ↦
    absurd (hsub (Metric.mem_closedBall_self hr.le)) (by simp)
  memLp_grad_ball := fun x₀ r hr hsub ↦
    absurd (hsub (Metric.mem_closedBall_self hr.le)) (by simp)
  hasWeakFDeriv := by
    rw [hasWeakFDerivOn_iff]
    intro v
    rw [hasWeakLineDerivOn_iff
      ((continuousOn_empty _).locallyIntegrableOn MeasurableSet.empty)
      ((continuousOn_empty _).locallyIntegrableOn MeasurableSet.empty)]
    intro φ _ _ hφ_sub
    have hφ : φ = 0 := funext fun x ↦
      image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using hφ_sub hx
    simp [hφ]

/-- Almost-everywhere congruence preserves `HasWeakW1pLoc`. -/
theorem HasWeakW1pLoc.congr_ae (hu : HasWeakW1pLoc p Ω u gradU)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v)
    (hg : gradU =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradV) :
    HasWeakW1pLoc p Ω v gradV where
  aestronglyMeasurable_val := hu.aestronglyMeasurable_val.congr hv
  aestronglyMeasurable_grad := hu.aestronglyMeasurable_grad.congr hg
  memLp_val_ball := fun x₀ r hr hsub ↦ (hu.memLp_val_ball x₀ r hr hsub).ae_eq
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hsub) hv)
  memLp_grad_ball := fun x₀ r hr hsub ↦ (hu.memLp_grad_ball x₀ r hr hsub).ae_eq
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hsub) hg)
  hasWeakFDeriv :=
    (hu.hasWeakFDeriv.congr_ae hv).congr_ae_deriv (hg.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Negation preserves `HasWeakW1pLoc`. -/
theorem HasWeakW1pLoc.neg (hu : HasWeakW1pLoc p Ω u gradU) :
    HasWeakW1pLoc p Ω (-u) (-gradU) where
  aestronglyMeasurable_val := hu.aestronglyMeasurable_val.neg
  aestronglyMeasurable_grad := hu.aestronglyMeasurable_grad.neg
  memLp_val_ball := fun x₀ r hr hsub ↦ (hu.memLp_val_ball x₀ r hr hsub).neg
  memLp_grad_ball := fun x₀ r hr hsub ↦ (hu.memLp_grad_ball x₀ r hr hsub).neg
  hasWeakFDeriv := hu.hasWeakFDeriv.neg.congr_ae_deriv (ae_of_all _ fun _ ↦ by ext; simp)

/-- Adding a real constant preserves `HasWeakW1pLoc` without changing the weak gradient. -/
theorem HasWeakW1pLoc.add_const (hu : HasWeakW1pLoc p Ω u gradU) (c : ℝ) :
    HasWeakW1pLoc p Ω (fun x ↦ u x + c) gradU where
  aestronglyMeasurable_val := hu.aestronglyMeasurable_val.add aestronglyMeasurable_const
  aestronglyMeasurable_grad := hu.aestronglyMeasurable_grad
  memLp_val_ball := fun x₀ r hr hsub ↦ by
    have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hu.memLp_val_ball x₀ r hr hsub).add (memLp_const c)
  memLp_grad_ball := hu.memLp_grad_ball
  hasWeakFDeriv := by
    have hconst : HasWeakFDerivOn volume Ω (fun _ ↦ c) 0 :=
      hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const c
    exact (hu.hasWeakFDeriv.add hconst).congr_ae_deriv (ae_of_all _ fun _ ↦ by simp)

/-- Subtracting a `W^{1,p}_{\mathrm{loc}}(Ω)` function from a constant preserves
`HasWeakW1pLoc`. -/
theorem HasWeakW1pLoc.const_sub (hu : HasWeakW1pLoc p Ω u gradU) (c : ℝ) :
    HasWeakW1pLoc p Ω (fun x ↦ c - u x) (-gradU) := by
  convert hu.neg.add_const c using 1
  ext x
  simp [sub_eq_neg_add]

/-- Taking the positive part `u⁺ = max u 0` preserves `HasWeakW1pLoc` for `1 ≤ p`, with weak
gradient `1_{u > 0} gradU`. -/
theorem HasWeakW1pLoc.posPart (hp : 1 ≤ p) (hu : HasWeakW1pLoc p Ω u gradU) :
    HasWeakW1pLoc p Ω (fun x ↦ max (u x) 0)
      (fun x ↦ if 0 < u x then gradU x else 0) := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hmeas_val : AEStronglyMeasurable (fun x ↦ max (u x) 0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable_val
  have hmeas_grad : AEStronglyMeasurable (fun x ↦ if 0 < u x then gradU x else 0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    let u₀ := hu.aestronglyMeasurable_val.mk u
    let g₀ := hu.aestronglyMeasurable_grad.mk gradU
    have hsm : StronglyMeasurable ({x | 0 < u₀ x}.indicator g₀) :=
      hu.aestronglyMeasurable_grad.stronglyMeasurable_mk.indicator
        (measurableSet_lt measurable_const
          hu.aestronglyMeasurable_val.stronglyMeasurable_mk.measurable)
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hu.aestronglyMeasurable_val.ae_eq_mk,
      hu.aestronglyMeasurable_grad.ae_eq_mk] with x hxu hxg
    have h1 : ({x | 0 < u₀ x}.indicator g₀) x = if 0 < u₀ x then g₀ x else 0 := rfl
    have hxu' : u₀ x = u x := hxu.symm
    have hxg' : g₀ x = gradU x := hxg.symm
    rw [h1, hxu', hxg']
  refine ⟨hmeas_val, hmeas_grad, fun x₀ r hr hsub ↦ ?_, fun x₀ r hr hsub ↦ ?_, ?_⟩
  · refine (hu.memLp_val_ball x₀ r hr hsub).of_le
      (hmeas_val.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 (u x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
  · refine (hu.memLp_grad_ball x₀ r hr hsub).of_le
      (hmeas_grad.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl))
      (ae_of_all _ fun x ↦ ?_)
    split_ifs <;> simp
  · rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro W hWc hWΩ
    obtain ⟨w, hw_val, hw_grad⟩ :=
      hu.exists_w1p_of_isBounded hp (hWc.isBounded.subset subset_closure) hWΩ
    let wPlus := W1p.posPart (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ∞) w
    have hvalPlus : W1p.value wPlus =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ max (u x) 0 := by
      filter_upwards [W1p.value_posPart _ w ▸ Lp.coeFn_posPart (W1p.value w), hw_val]
        with x hx hux
      rw [hx, hux]
    have hgradPlus :
        W1p.gradient wPlus =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ if 0 < u x then gradU x else 0 := by
      filter_upwards [W1p.gradient_posPart_ae _ w, hw_val, hw_grad] with x hx hux hgx
      rw [hx]
      by_cases hpos : 0 < W1p.value w x
      · rw [indicator_of_mem hpos, hgx, ite_eq_left_iff.mpr (fun hnot ↦ absurd (hux ▸ hpos) hnot)]
      · rw [indicator_of_notMem hpos,
          ite_eq_right_iff.mpr (fun hlt ↦ absurd (hux ▸ hlt) hpos)]
    exact ((W1p.hasWeakFDerivOn wPlus).congr_ae hvalPlus).congr_ae_deriv
      (hgradPlus.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Upper-level truncation `x ↦ min (u x) c` preserves `HasWeakW1pLoc` for `1 ≤ p`, with weak
gradient `1_{u < c} gradU`. -/
theorem HasWeakW1pLoc.minConst (hp : 1 ≤ p) (hu : HasWeakW1pLoc p Ω u gradU) (c : ℝ) :
    HasWeakW1pLoc p Ω (fun x ↦ min (u x) c) (fun x ↦ if u x < c then gradU x else 0) := by
  have h := ((hu.const_sub c).posPart hp).const_sub c
  have hval : (fun x ↦ c - max (c - u x) 0) = fun x ↦ min (u x) c := by
    ext x
    rcases le_total (u x) c with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.2 hle), sub_sub_cancel]
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.2 hle), sub_zero]
  have hgrad : (-fun x ↦ if 0 < c - u x then (-gradU) x else 0) =
      fun x ↦ if u x < c then gradU x else 0 := by
    ext x
    simp only [Pi.neg_apply]
    simp_rw [sub_pos]
    split_ifs <;> simp
  rwa [hval, hgrad] at h

/-- Every `C¹` function on `Ω` belongs to `W^{1,p}_{\mathrm{loc}}(Ω)` with gradient `∇ u`. -/
theorem hasWeakW1pLoc_of_contDiffOn {n : ℕ} {p : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    HasWeakW1pLoc p Ω u (∇ u) := by
  have hgrad_cont : ContinuousOn (∇ u) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  refine ⟨hu.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,
    hgrad_cont.aestronglyMeasurable Ω.isOpen.measurableSet,
    fun x₀ r _ hsub ↦ (hu.continuousOn.mono hsub).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall x₀ r) measurableSet_ball Metric.ball_subset_closedBall _,
    fun x₀ r _ hsub ↦ (hgrad_cont.mono hsub).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall x₀ r) measurableSet_ball Metric.ball_subset_closedBall _,
    hasWeakFDerivOn_gradient_of_contDiffOn hu⟩

/-- **Scale-invariant critical ball Sobolev inequality** for `1 < p < n`: for `u ∈ W^{1,p}_{loc}(Ω)`
and any smooth cutoff `η ∈ C_c^∞(B(x₀, r))` with `closedBall x₀ r ⊆ Ω`, the `L^{p⋆}` average of
`η * (G ∘ u)` (`p⋆ = n p / (n - p) = κ p`, `κ = n / (n - p)`) is bounded by `C * r` times the
`Lᵖ` average of `(η * deriv G (u x)) • gradU x + G (u x) • ∇ η x`. -/
theorem HasWeakW1pLoc.ball_sobolev_mul_comp {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        HasWeakW1pLoc p Ω u gradU →
        ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}, 0 < r →
          Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          ∀ {η : EuclideanSpace ℝ (Fin n) → ℝ},
            ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Metric.ball x₀ r →
            ∀ {G : ℝ → ℝ}, ContDiff ℝ 1 G →
              ∀ {M : ℝ}, 0 ≤ M → (∀ t, |deriv G t| ≤ M) →
              let κ := (n : ℝ) / ((n : ℝ) - p)
              (⨍⁻ x in Metric.ball x₀ r, ‖η x * G (u x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p)) ≤
                ENNReal.ofReal (C * r) *
                  (⨍⁻ x in Metric.ball x₀ r,
                    ‖(η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x‖ₑ ^ p ∂volume) ^
                    (1 / p) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn_pos : 0 < n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans hpn
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  set vol1 : ℝ := volume.real (Metric.ball (0 : E) 1)
  set C₀ : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ)
  set C : ℝ := max 1 (C₀ * vol1 ^ ((n : ℝ)⁻¹))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω u gradU hu x₀ r hr hBΩ η hη hηc hηB G hG M hM hG'
  dsimp only
  set κ : ℝ := (n : ℝ) / ((n : ℝ) - p)
  set pstar_r : ℝ := κ * p
  have hκ_pos : 0 < κ := div_pos (by exact_mod_cast hn_pos) hnp_pos
  have hpstar_pos : 0 < pstar_r := mul_pos hκ_pos hp0
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpstar0 : ENNReal.ofReal pstar_r ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hpstar_top : ENNReal.ofReal pstar_r ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp_real : pstar_r⁻¹ + (n : ℝ)⁻¹ = p⁻¹ := by
    dsimp only [pstar_r, κ]
    field_simp [hp0.ne', hnp_pos.ne', (by positivity : (n : ℝ) ≠ 0)]
    ring
  have hexp_enn :
      (ENNReal.ofReal pstar_r)⁻¹ + (finrank ℝ E : ENNReal)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hpstar_pos,
      ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn_pos : (0 : ℝ) < n),
      ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le) (by positivity), hexp_real]
  let B : Opens E := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  obtain ⟨u_B, hu_val, hu_grad⟩ :=
    hu.exists_w1p_of_isBounded (W := B) hp1.le Metric.isBounded_ball
      (Metric.closure_ball_subset_closedBall.trans hBΩ)
  let N : ℝ≥0 := ⟨M, hM⟩
  have hN : ∀ t, ‖deriv G t‖₊ ≤ N := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hG' t
  let φ_B : 𝓓(B, ℝ) := ⟨η, hη, hηc, hηB⟩
  let w_B : W1p volume B (ENNReal.ofReal p) :=
    W1p.testFunctionSMulComp hpE_top φ_B hG hN u_B
  have hw_B0 : w_B ∈ w1p0Submodule volume B (ENNReal.ofReal p) :=
    W1p.testFunctionSMulComp_mem_w1p0Submodule hpE_top φ_B hG hN u_B
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient
    (mu := volume) (Omega := B) (p := ENNReal.ofReal p) (pstar := ENNReal.ofReal pstar_r)
    hpstar_top hexp_enn hw_B0
  rw [ENNReal.toReal_ofReal hp0.le] at hsob
  let f_val : E → ℝ := fun x ↦ η x * G (u x)
  let f_grad : E → E := fun x ↦ (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x
  have hw_val : W1p.value w_B =ᵐ[volume.restrict (Metric.ball x₀ r)] f_val := by
    filter_upwards [W1p.value_testFunctionSMulComp_ae hpE_top φ_B hG hN u_B, hu_val] with x hx hux
    simp only [w_B, φ_B, TestFunction.coe_mk, f_val] at hx ⊢
    rw [hx, hux]
  have hw_grad : W1p.gradient w_B =ᵐ[volume.restrict (Metric.ball x₀ r)] f_grad := by
    filter_upwards [W1p.gradient_testFunctionSMulComp_ae hpE_top φ_B hG hN u_B,
      hu_val, hu_grad] with x hx hux hgx
    simp only [w_B, φ_B, TestFunction.coe_mk, f_grad] at hx ⊢
    rw [hx, hux, hgx]
  have hL_eq : eLpNorm (W1p.value w_B : E → ℝ) (ENNReal.ofReal pstar_r)
      (volume.restrict (B : Set E)) =
      (∫⁻ x in Metric.ball x₀ r, ‖f_val x‖ₑ ^ pstar_r ∂volume) ^ (1 / pstar_r) := by
    have hsm : AEStronglyMeasurable (W1p.value w_B : E → ℝ) (volume.restrict (B : Set E)) :=
      Lp.aestronglyMeasurable _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar0 hpstar_top hsm,
      ENNReal.toReal_ofReal hpstar_pos.le]
    congr 1
    exact lintegral_congr_ae (hw_val.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hR_eq : ‖W1p.gradient w_B‖ₑ =
      (∫⁻ x in Metric.ball x₀ r, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    have hsm : AEStronglyMeasurable (W1p.gradient w_B : E → E)
        (volume.restrict (B : Set E)) := Lp.aestronglyMeasurable _
    rw [MeasureTheory.Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hsm,
      ENNReal.toReal_ofReal hp0.le]
    congr 1
    exact lintegral_congr_ae (hw_grad.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hL_eq, hR_eq] at hsob
  set Bm := Metric.ball x₀ r
  have hB0 : volume Bm ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume Bm ≠ ∞ := measure_ball_lt_top.ne
  have havgL : (⨍⁻ x in Bm, ‖f_val x‖ₑ ^ pstar_r ∂volume) ^ (1 / pstar_r) =
      volume Bm ^ (-pstar_r⁻¹) * (∫⁻ x in Bm, ‖f_val x‖ₑ ^ pstar_r ∂volume) ^ (1 / pstar_r) := by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, one_div]
  have havgR : (⨍⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p) =
      volume Bm ^ (-p⁻¹) * (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, one_div]
  have hvol_pow : volume Bm ^ ((n : ℝ)⁻¹) = ENNReal.ofReal (r * vol1 ^ ((n : ℝ)⁻¹)) := by
    have hball : volume Bm = ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : E) 1) := by
      rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr.le]
    rw [hball, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
    change ENNReal.ofReal (r ^ n * vol1) ^ (n : ℝ)⁻¹ = _
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr n) hvol1_pos),
      Real.mul_rpow (pow_nonneg hr.le n) hvol1_pos.le,
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le,
      mul_inv_cancel₀ (by exact_mod_cast hn_pos.ne'), Real.rpow_one]
  have hC₀_le : (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ENNReal) *
      ENNReal.ofReal (r * vol1 ^ ((n : ℝ)⁻¹)) ≤ ENNReal.ofReal (C * r) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₀ * (r * vol1 ^ ((n : ℝ)⁻¹)) = (C₀ * vol1 ^ ((n : ℝ)⁻¹)) * r := by ring
      _ ≤ C * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  rw [havgL, havgR]
  calc volume Bm ^ (-pstar_r⁻¹) * (∫⁻ x in Bm, ‖f_val x‖ₑ ^ pstar_r ∂volume) ^ (1 / pstar_r)
      ≤ volume Bm ^ (-pstar_r⁻¹) *
          ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ENNReal) *
            (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p)) :=
        mul_le_mul' le_rfl hsob
    _ = (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ENNReal) *
          volume Bm ^ (-pstar_r⁻¹) * (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p) := by ring
    _ = (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ENNReal) *
          (volume Bm ^ ((n : ℝ)⁻¹) * volume Bm ^ (-p⁻¹)) *
          (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        congr 2
        rw [← ENNReal.rpow_add _ _ hB0 hBtop]
        congr 1
        linarith
    _ = ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ENNReal) *
          ENNReal.ofReal (r * vol1 ^ ((n : ℝ)⁻¹))) *
          (volume Bm ^ (-p⁻¹) * (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p)) := by
        rw [hvol_pow]; ring
    _ ≤ ENNReal.ofReal (C * r) *
          (volume Bm ^ (-p⁻¹) * (∫⁻ x in Bm, ‖f_grad x‖ₑ ^ p ∂volume) ^ (1 / p)) :=
        mul_le_mul' hC₀_le le_rfl

end WeakW1pLoc

/-! ### Guarded essential infimum API on `ℝⁿ` -/

section EssInf

/-- The extended-real essential infimum of `x ↦ ENNReal.ofReal (u x)` on `S ⊆ ℝⁿ`. -/
def essInfENNOn {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ENNReal :=
  essInf (fun x ↦ ENNReal.ofReal (u x)) (volume.restrict S)

/-- Definitional unfolding of `essInfENNOn`. -/
theorem essInfENNOn_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    essInfENNOn S u = essInf (fun x ↦ ENNReal.ofReal (u x)) (volume.restrict S) := (rfl)

/-- The real-valued essential infimum `(essInfENNOn S u).toReal` on `S ⊆ ℝⁿ`. -/
def essInfOn {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (essInfENNOn S u).toReal

/-- Definitional unfolding of `essInfOn`. -/
theorem essInfOn_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    essInfOn S u = (essInfENNOn S u).toReal := (rfl)

/-- On the empty set, `essInfENNOn ∅ u = ⊤`. -/
@[simp]
theorem essInfENNOn_empty {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    essInfENNOn (∅ : Set (EuclideanSpace ℝ (Fin n))) u = ⊤ := by
  rw [essInfENNOn_def, Measure.restrict_empty, essInf_measure_zero]

/-- On the empty set, the guarded real essential infimum vanishes. -/
@[simp]
theorem essInfOn_empty {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    essInfOn (∅ : Set (EuclideanSpace ℝ (Fin n))) u = 0 := by
  rw [essInfOn_def, essInfENNOn_empty, ENNReal.toReal_top]

/-- The guarded essential infimum of the zero function vanishes on every set. -/
@[simp]
theorem essInfOn_zero {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    essInfOn S 0 = 0 := by
  by_cases hS : volume S = 0
  · rw [essInfOn_def, essInfENNOn_def, Measure.restrict_eq_zero.2 hS, essInf_measure_zero,
      ENNReal.toReal_top]
  · rw [essInfOn_def, essInfENNOn_def]
    simpa [Pi.zero_def] using congrArg ENNReal.toReal
      (essInf_const (0 : ENNReal) (mt Measure.restrict_eq_zero.mp hS))

/-- On a set `S` of nonzero measure, `essInfOn S` of a nonnegative constant `c` equals `c`. -/
@[simp]
theorem essInfOn_const {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) : essInfOn S (fun _ ↦ c) = c := by
  rw [essInfOn_def, essInfENNOn_def,
    essInf_const (ENNReal.ofReal c) (mt Measure.restrict_eq_zero.mp hS),
    ENNReal.toReal_ofReal hc]

/-- The essential infimum `essInfOn S u` is always nonnegative. -/
theorem essInfOn_nonneg {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ essInfOn S u := by
  rw [essInfOn_def]
  exact ENNReal.toReal_nonneg

/-- On any set `S` of nonzero Lebesgue measure, `essInfENNOn S u < ⊤`. -/
theorem essInfENNOn_lt_top {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : volume S ≠ 0) (u : EuclideanSpace ℝ (Fin n) → ℝ) : essInfENNOn S u < ⊤ := by
  rw [essInfENNOn_def]
  have : (ae (volume.restrict S)).NeBot := ae_neBot.2 (mt Measure.restrict_eq_zero.mp hS)
  obtain ⟨_, hx⟩ :=
    (ae_essInf_le (μ := volume.restrict S) (f := fun x ↦ ENNReal.ofReal (u x))).exists
  exact hx.trans_lt ENNReal.ofReal_lt_top

/-- On any set `S` of nonzero measure, `ENNReal.ofReal (essInfOn S u) = essInfENNOn S u`. -/
theorem ofReal_essInfOn {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : volume S ≠ 0) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ENNReal.ofReal (essInfOn S u) = essInfENNOn S u := by
  rw [essInfOn_def, ENNReal.ofReal_toReal (essInfENNOn_lt_top hS u).ne]

/-- For a nonnegative function `u` on a set `S` of nonzero measure, `essInfOn S u ≤ u x`
almost everywhere on `S`. -/
theorem essInfOn_ae_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : volume S ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : 0 ≤ᵐ[volume.restrict S] u) :
    ∀ᵐ x ∂volume.restrict S, essInfOn S u ≤ u x := by
  filter_upwards [ae_essInf_le (μ := volume.restrict S) (f := fun x ↦ ENNReal.ofReal (u x)), hu]
    with x hx hux
  rw [← essInfENNOn_def, ← ofReal_essInfOn hS u] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hux).1 hx

/-- Characterization of lower bounds `c ≤ essInfOn S u` for nonnegative `u` on a set `S` of
nonzero measure. -/
theorem le_essInfOn_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : volume S ≠ 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : 0 ≤ᵐ[volume.restrict S] u) {c : ℝ} :
    c ≤ essInfOn S u ↔ ∀ᵐ x ∂volume.restrict S, c ≤ u x := by
  constructor
  · intro hc; exact (essInfOn_ae_le hS hu).mono fun _ hx ↦ hc.trans hx
  · intro hcu
    rcases le_or_gt c 0 with hc | hc
    · exact hc.trans (essInfOn_nonneg S u)
    · have hle : ENNReal.ofReal c ≤ essInfENNOn S u := by
        rw [essInfENNOn_def]
        exact le_essInf_of_ae_le _ (hcu.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
      rw [← ofReal_essInfOn hS u] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (essInfOn_nonneg S u)).1 hle

/-- Antitonicity of `essInfOn` with respect to set inclusion `S₁ ⊆ S₂` when `volume S₁ ≠ 0`. -/
theorem essInfOn_anti {n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : S₁ ⊆ S₂) (hS₁ : volume S₁ ≠ 0) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    essInfOn S₂ u ≤ essInfOn S₁ u := by
  have hle : essInfENNOn S₂ u ≤ essInfENNOn S₁ u := by
    rw [essInfENNOn_def, essInfENNOn_def]
    exact le_essInf_of_ae_le _ (ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_essInf_le (μ := volume.restrict S₂) (f := fun x ↦ ENNReal.ofReal (u x))))
  rw [essInfOn_def, essInfOn_def]
  exact ENNReal.toReal_mono (essInfENNOn_lt_top hS₁ u).ne hle

/-- For an almost everywhere nonnegative function `u` on `ℝⁿ`, `essInfOn Set.univ u = 0` if and
only if every sublevel set `{x | u x < δ}` (`δ > 0`) has positive Lebesgue measure. -/
theorem essInfOn_univ_eq_zero_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : 0 ≤ᵐ[volume] u) :
    essInfOn Set.univ u = 0 ↔ ∀ δ > 0, 0 < volume {x | u x < δ} := by
  have hU : volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  have hu' : 0 ≤ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))] u := by
    simpa only [Measure.restrict_univ] using hu
  constructor
  · intro h0 δ hδ
    by_contra hnot
    have hvol0 : volume {x | u x < δ} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hnot)
    have hae : ∀ᵐ x ∂volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))), δ ≤ u x := by
      rw [Measure.restrict_univ, ae_iff]
      simpa only [not_le] using hvol0
    linarith [(le_essInfOn_iff hU hu').2 hae]
  · intro hpos
    by_contra hne
    have hδ_pos : 0 < essInfOn Set.univ u :=
      lt_of_le_of_ne (essInfOn_nonneg Set.univ u) (Ne.symm hne)
    have hae := (le_essInfOn_iff hU hu').1 le_rfl
    rw [Measure.restrict_univ, ae_iff] at hae
    exact (hpos _ hδ_pos).ne' (by simpa only [not_le] using hae)

/-- Almost-everywhere congruence on `S` preserves `essInfOn S`. -/
theorem essInfOn_congr_ae {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : u =ᵐ[volume.restrict S] v) :
    essInfOn S u = essInfOn S v := by
  have he : essInfENNOn S u = essInfENNOn S v := by
    simp only [essInfENNOn_def]
    exact essInf_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])
  simp only [essInfOn_def, he]

/-- If `essInfOn S (fun x ↦ min (u x) ε) < ε` on a null-measurable set `S` of nonzero measure for
`0 ≤ᵐ u` and `0 < ε`, then the sublevel set `S ∩ {x | u x < ε}` has nonzero measure. -/
theorem volume_inter_lt_ne_zero_of_essInfOn_minConst_lt {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ 0)
    (hS_meas : NullMeasurableSet S volume)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : 0 ≤ᵐ[volume.restrict S] u)
    {ε : ℝ} (hε : 0 < ε) (hlt : essInfOn S (fun x ↦ min (u x) ε) < ε) :
    volume (S ∩ {x | u x < ε}) ≠ 0 := by
  intro h0
  have hmin_nn : 0 ≤ᵐ[volume.restrict S] fun x ↦ min (u x) ε :=
    hu.mono fun _ hx ↦ le_min hx hε.le
  have hae_u : ∀ᵐ x ∂volume.restrict S, ε ≤ u x := by
    rw [ae_iff, Measure.restrict_apply₀' hS_meas]
    have heq : {x | ¬ ε ≤ u x} ∩ S = S ∩ {x | u x < ε} := by
      ext x
      simp [and_comm]
    rwa [heq]
  have hae : ∀ᵐ x ∂volume.restrict S, ε ≤ min (u x) ε :=
    hae_u.mono fun _ hx ↦ le_min hx le_rfl
  linarith [(le_essInfOn_iff hS hmin_nn).2 hae]

/-- For an almost everywhere nonnegative strongly measurable function `u` on a null-measurable set
`S` of nonzero measure with `essInfOn S (fun x ↦ min (u x) ε) < ε` (`0 < ε`), the essential
infimum of `u` on `S ∩ {x | u x < ε}` equals `essInfOn S (fun x ↦ min (u x) ε)`. -/
theorem essInfOn_eq_minConst_of_pos {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ 0)
    (hS_meas : NullMeasurableSet S volume)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : 0 ≤ᵐ[volume.restrict S] u)
    (hu_meas : AEStronglyMeasurable u (volume.restrict S))
    {ε : ℝ} (hε : 0 < ε) (hlt : essInfOn S (fun x ↦ min (u x) ε) < ε) :
    essInfOn (S ∩ {x | u x < ε}) u = essInfOn S (fun x ↦ min (u x) ε) := by
  set T : Set (EuclideanSpace ℝ (Fin n)) := S ∩ {x | u x < ε}
  have hT0 : volume T ≠ 0 :=
    volume_inter_lt_ne_zero_of_essInfOn_minConst_lt hS hS_meas hu hε hlt
  have hT_meas : NullMeasurableSet T volume := by
    let u₀ := hu_meas.mk u
    have hu_eq : volume (S ∩ {x | u x ≠ u₀ x}) = 0 := by
      have hae : volume.restrict S {x | ¬ u x = u₀ x} = 0 := ae_iff.1 hu_meas.ae_eq_mk
      rw [Measure.restrict_apply₀' hS_meas] at hae
      have heq : {x | ¬ u x = u₀ x} ∩ S = S ∩ {x | u x ≠ u₀ x} := by
        ext x
        simp [ne_eq, and_comm]
      rwa [heq] at hae
    have hm₀ : NullMeasurableSet (S ∩ {x | u₀ x < ε}) volume :=
      hS_meas.inter (measurableSet_lt hu_meas.stronglyMeasurable_mk.measurable
        measurable_const).nullMeasurableSet
    refine hm₀.congr ?_
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hu_eq
    simp only [T, Set.mem_ofPred_eq, Set.mem_inter_iff] at hx ⊢
    by_cases hxS : x ∈ S
    · refine ⟨hxS, fun heq ↦ hx ?_⟩
      constructor <;> rintro ⟨_, h1⟩ <;> exact ⟨hxS, by simpa [heq] using h1⟩
    · exact absurd (by simp [hxS]) hx
  have huT : 0 ≤ᵐ[volume.restrict T] u :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hu
  have hmin_nn : 0 ≤ᵐ[volume.restrict S] fun x ↦ min (u x) ε :=
    hu.mono fun _ hx ↦ le_min hx hε.le
  refine le_antisymm ?_ ?_
  · rw [le_essInfOn_iff hS hmin_nn]
    have hc_le : essInfOn T u ≤ ε := by
      have hae_mem : ∀ᵐ x ∂volume.restrict T, x ∈ T := ae_restrict_mem₀ hT_meas
      have hae_le := essInfOn_ae_le hT0 huT
      have : (ae (volume.restrict T)).NeBot := ae_neBot.2 (mt Measure.restrict_eq_zero.mp hT0)
      obtain ⟨x, hx1, hx2⟩ := (hae_mem.and hae_le).exists
      exact hx2.trans hx1.2.le
    have hae_sub : ∀ᵐ x ∂volume.restrict S, u x < ε → essInfOn T u ≤ u x := by
      have hae_T := essInfOn_ae_le hT0 huT
      rw [ae_iff, Measure.restrict_apply₀' hT_meas] at hae_T
      rw [ae_iff, Measure.restrict_apply₀' hS_meas]
      convert hae_T using 2
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_imp, T]
      tauto
    filter_upwards [hae_sub] with x hx
    rcases lt_or_ge (u x) ε with hlt_x | hge_x
    · rw [min_eq_left hlt_x.le]
      exact hx hlt_x
    · rw [min_eq_right hge_x]
      exact hc_le
  · refine (essInfOn_anti inter_subset_left hT0 (fun x ↦ min (u x) ε)).trans_eq ?_
    refine essInfOn_congr_ae ?_
    filter_upwards [ae_restrict_mem₀ hT_meas] with x hx
    exact min_eq_left hx.2.le

end EssInf

end PDE
