/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Noncompactness.Axiomatic

import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Meir–Keeler Condensing Operators and the Aghajani–Mursaleen–Haghighi Fixed-Point Theorem

This module formalizes Meir–Keeler condensing operators (`PaperLib.Metric.IsMeirKeelerCondensingOn`
and `PaperLib.Metric.IsMeirKeelerCondensing`), their relationship to Darbo `k`-set contractions
(`0 ≤ k < 1`) and Lipschitz contractions, the Aghajani–Mursaleen–Haghighi / Meir–Keeler
fixed-point theorem (`PaperLib.Metric.meirKeeler_fixedPoint_closedConvex` and
`PaperLib.Metric.meirKeeler_fixedPoint_closedConvex_subtype`) for arbitrary Banaś–Goebel axiomatic
measures of noncompactness `Metric.IsMeasureOfNoncompactness`, Darbo's fixed-point corollaries
(`PaperLib.Metric.darbo_fixedPoint_closedConvex` and
`PaperLib.Metric.darbo_fixedPoint_closedConvex_subtype`), and infinite-dimensional non-compact
witnesses and hypothesis-sharpness counterexamples. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Metric.IsMeirKeelerCondensingOn`: Meir–Keeler condensing predicate for an ambient map
  `H : E → E` on a subset `D : Set E` with respect to `ψ : Set E → ℝ`.
* `PaperLib.Metric.IsMeirKeelerCondensing`: Meir–Keeler condensing predicate for a subtype self-map
  `H : D → D` with respect to `ψ : Set E → ℝ`.

## Main results

* `PaperLib.Metric.IsMeirKeelerCondensingOn.lt_of_pos`,
  `PaperLib.Metric.IsMeirKeelerCondensingOn.mono`,
  `PaperLib.Metric.IsMeirKeelerCondensingOn.congr`,
  `PaperLib.Metric.IsMeirKeelerCondensingOn.of_setContraction`,
  `PaperLib.Metric.isMeirKeelerCondensingOn_hausdorff_of_lipschitz`,
  `PaperLib.Metric.isMeirKeelerCondensingOn_kuratowski_of_lipschitz`: strict measure decrease,
  domain antitonicity, congruence, Darbo `k`-set contraction inclusion, and Lipschitz contraction
  criteria for `Metric.hausdorffNoncompactness` and `Metric.kuratowskiNoncompactness`.
* `PaperLib.Metric.isMeirKeelerCondensing_iff_subtype`,
  `PaperLib.Metric.isMeirKeelerCondensing_restrict_iff`,
  `PaperLib.Metric.IsMeirKeelerCondensing.lt_of_pos`,
  `PaperLib.Metric.IsMeirKeelerCondensing.of_setContraction`: subtype characterizations, ambient
  restriction equivalence, strict decrease, and `k`-set contraction criterion.
* `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex`,
  `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex_subtype`,
  `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex_hausdorff`,
  `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex_kuratowski`: Aghajani–Mursaleen–Haghighi /
  Meir–Keeler fixed-point theorems on nonempty bounded closed convex subsets of real normed spaces,
  reduced to `TauCeti.schauderFixedPoint_closedConvex_continuousOn`, together with Banach-space
  specializations to the Hausdorff and Kuratowski measures of noncompactness.
* `PaperLib.Metric.darbo_fixedPoint_closedConvex`,
  `PaperLib.Metric.darbo_fixedPoint_closedConvex_subtype`: Darbo's `k`-set contraction fixed-point
  corollaries (`0 ≤ k < 1`).
* `PaperLib.Metric.exists_meirKeeler_witness_c0_nat_real`: positive infinite-dimensional
  non-compact Darbo contraction witness on the closed unit ball of `C₀(ℕ, ℝ)` with
  `χ(H(R)) = (1 / 2) * χ(R)` and a unique fixed point.
* `PaperLib.Metric.exists_counterexample_meirKeeler_not_isClosed`,
  `PaperLib.Metric.exists_counterexample_meirKeeler_not_continuousOn`,
  `PaperLib.Metric.exists_counterexample_meirKeeler_not_isBounded`: sharpness counterexamples
  showing that closedness, continuity, and boundedness of `D` are each essential.

## References

* A. Meir and E. Keeler, *A theorem on contraction mappings*, J. Math. Anal. Appl. **28** (1969),
  326–329, `doi:10.1016/0022-247x(69)90031-6`.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990, `doi:10.1017/cbo9780511526152`.
* R. P. Agarwal, M. Meehan, and D. O'Regan, *Fixed Point Theory and Applications*, Cambridge
  University Press, 2001, ISBN `9780521802505`, `doi:10.1017/cbo9780511543005`.
* G. Darbo, *Punti uniti in trasformazioni a codominio non compatto*, Rend. Sem. Mat. Univ.
  Padova **24** (1955), 84–92.
* J. Banaś and K. Goebel, *Measures of Noncompactness in Banach Spaces*, Marcel Dekker, New York,
  1980.
* A. Aghajani, M. Mursaleen, and A. Shole Haghighi, *Fixed point theorems for Meir–Keeler
  condensing operators via measure of noncompactness*, Acta Math. Sci. **35** (2015), 552–566.

## Tags

Meir–Keeler condensing operator, Darbo fixed-point theorem, measure of noncompactness,
Hausdorff measure of noncompactness, Kuratowski measure of noncompactness
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped NNReal ZeroAtInfty

namespace PaperLib.Metric

section MeirKeelerCondensing

section Ambient

variable {E : Type*} [Bornology E]

/-- A map `H : E → E` is **Meir–Keeler condensing** on `D : Set E` with respect to
`ψ : Set E → ℝ` if for every `ε > 0` there exists `δ > 0` such that every nonempty bounded subset
`R ⊆ D` with `ε ≤ ψ R < ε + δ` satisfies `ψ (H '' R) < ε`. -/
@[expose]
def IsMeirKeelerCondensingOn (ψ : Set E → ℝ) (D : Set E) (H : E → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ R ⊆ D, R.Nonempty → IsBounded R →
    ε ≤ ψ R → ψ R < ε + δ → ψ (H '' R) < ε

/-- Definitional equality for `PaperLib.Metric.IsMeirKeelerCondensingOn`. -/
lemma isMeirKeelerCondensingOn_def (ψ : Set E → ℝ) (D : Set E) (H : E → E) :
    IsMeirKeelerCondensingOn ψ D H =
      (∀ ε > 0, ∃ δ > 0, ∀ R ⊆ D, R.Nonempty → IsBounded R →
        ε ≤ ψ R → ψ R < ε + δ → ψ (H '' R) < ε) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Metric.IsMeirKeelerCondensingOn`. -/
lemma isMeirKeelerCondensingOn_iff {ψ : Set E → ℝ} {D : Set E} {H : E → E} :
    IsMeirKeelerCondensingOn ψ D H ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ R ⊆ D, R.Nonempty → IsBounded R →
        ε ≤ ψ R → ψ R < ε + δ → ψ (H '' R) < ε :=
  Iff.rfl

/-- Strict decrease of `ψ` on nonempty bounded subsets with `ψ R > 0` under a Meir–Keeler
condensing map. -/
theorem IsMeirKeelerCondensingOn.lt_of_pos {ψ : Set E → ℝ} {D : Set E} {H : E → E}
    (hH : IsMeirKeelerCondensingOn ψ D H) {R : Set E} (hRD : R ⊆ D) (hR_ne : R.Nonempty)
    (hR_bdd : IsBounded R) (hψR : 0 < ψ R) : ψ (H '' R) < ψ R := by
  obtain ⟨δ, hδ, hspec⟩ := hH (ψ R) hψR
  exact hspec R hRD hR_ne hR_bdd le_rfl (lt_add_of_pos_right (ψ R) hδ)

/-- Antitonicity in the domain `D`: a Meir–Keeler condensing map on `D₂` is also Meir–Keeler
condensing on any subset `D₁ ⊆ D₂`. -/
theorem IsMeirKeelerCondensingOn.mono {ψ : Set E → ℝ} {D₁ D₂ : Set E} {H : E → E}
    (hH : IsMeirKeelerCondensingOn ψ D₂ H) (hD : D₁ ⊆ D₂) :
    IsMeirKeelerCondensingOn ψ D₁ H := fun ε hε ↦ by
  obtain ⟨δ, hδ, hspec⟩ := hH ε hε
  exact ⟨δ, hδ, fun R hR₁ ↦ hspec R (hR₁.trans hD)⟩

/-- Congruence on `D` for `PaperLib.Metric.IsMeirKeelerCondensingOn`. -/
theorem IsMeirKeelerCondensingOn.congr {ψ : Set E → ℝ} {D : Set E} {H₁ H₂ : E → E}
    (hH : IsMeirKeelerCondensingOn ψ D H₁) (heq : Set.EqOn H₁ H₂ D) :
    IsMeirKeelerCondensingOn ψ D H₂ := fun ε hε ↦ by
  obtain ⟨δ, hδ, hspec⟩ := hH ε hε
  refine ⟨δ, hδ, fun R hRD hR_ne hR_bdd hlo hhi ↦ ?_⟩
  rw [← (heq.mono hRD).image_eq]
  exact hspec R hRD hR_ne hR_bdd hlo hhi

private lemma mkc_of_setContraction_aux {ψ : Set E → ℝ} {D : Set E}
    {img : Set E → Set E} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ R ⊆ D, R.Nonempty → IsBounded R → ψ (img R) ≤ k * ψ R) :
    ∀ ε > 0, ∃ δ > 0, ∀ R ⊆ D, R.Nonempty → IsBounded R →
      ε ≤ ψ R → ψ R < ε + δ → ψ (img R) < ε := by
  intro ε hε
  rcases hk0.eq_or_lt with rfl | hk_pos
  · refine ⟨1, zero_lt_one, fun R hRD hR_ne hR_bdd _ _ ↦ ?_⟩
    exact (hcontr R hRD hR_ne hR_bdd).trans_lt (by simpa only [zero_mul] using hε)
  · refine ⟨ε * (1 - k) / k, div_pos (mul_pos hε (sub_pos.mpr hk1)) hk_pos,
      fun R hRD hR_ne hR_bdd _ hlt ↦ ?_⟩
    have hmul : k * ψ R < k * (ε + ε * (1 - k) / k) := mul_lt_mul_of_pos_left hlt hk_pos
    have hcalc : k * (ε + ε * (1 - k) / k) = ε := by field_simp [hk_pos.ne']; ring
    exact (hcontr R hRD hR_ne hR_bdd).trans_lt (hmul.trans_eq hcalc)

/-- Every Darbo `k`-set contraction (`0 ≤ k < 1`) with respect to `ψ` is Meir–Keeler condensing on
`D`. -/
theorem IsMeirKeelerCondensingOn.of_setContraction {ψ : Set E → ℝ} {D : Set E} {H : E → E}
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ R ⊆ D, R.Nonempty → IsBounded R → ψ (H '' R) ≤ k * ψ R) :
    IsMeirKeelerCondensingOn ψ D H :=
  mkc_of_setContraction_aux hk0 hk1 hcontr

end Ambient

section Subtype

variable {E : Type*} [Bornology E]

/-- A subtype self-map `H : D → D` is **Meir–Keeler condensing** with respect to `ψ : Set E → ℝ`
if for every `ε > 0` there exists `δ > 0` such that every nonempty bounded subset `R ⊆ D` with
`ε ≤ ψ R < ε + δ` satisfies `ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) < ε`. -/
@[expose]
def IsMeirKeelerCondensing (ψ : Set E → ℝ) {D : Set E} (H : D → D) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ R ⊆ D, R.Nonempty → IsBounded R →
    ε ≤ ψ R → ψ R < ε + δ → ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) < ε

/-- Definitional equality for `PaperLib.Metric.IsMeirKeelerCondensing`. -/
lemma isMeirKeelerCondensing_def (ψ : Set E → ℝ) {D : Set E} (H : D → D) :
    IsMeirKeelerCondensing ψ H =
      (∀ ε > 0, ∃ δ > 0, ∀ R ⊆ D, R.Nonempty → IsBounded R →
        ε ≤ ψ R → ψ R < ε + δ → ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) < ε) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Metric.IsMeirKeelerCondensing`. -/
lemma isMeirKeelerCondensing_iff {ψ : Set E → ℝ} {D : Set E} {H : D → D} :
    IsMeirKeelerCondensing ψ H ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ R ⊆ D, R.Nonempty → IsBounded R →
        ε ≤ ψ R → ψ R < ε + δ → ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) < ε :=
  Iff.rfl

/-- Characterization of `PaperLib.Metric.IsMeirKeelerCondensing` directly in terms of subsets
`R : Set D`. -/
theorem isMeirKeelerCondensing_iff_subtype {ψ : Set E → ℝ} {D : Set E} {H : D → D} :
    IsMeirKeelerCondensing ψ H ↔
      ∀ ε > 0, ∃ δ > 0, ∀ R : Set D, R.Nonempty → IsBounded ((Subtype.val : D → E) '' R) →
        ε ≤ ψ ((Subtype.val : D → E) '' R) → ψ ((Subtype.val : D → E) '' R) < ε + δ →
        ψ ((fun x : D ↦ (H x : E)) '' R) < ε := by
  constructor
  · intro hmkc ε hε
    obtain ⟨δ, hδ, hspec⟩ := hmkc ε hε
    refine ⟨δ, hδ, fun R hR_ne hR_bdd hlo hhi ↦ ?_⟩
    have hpre : (Subtype.val : D → E) ⁻¹' ((Subtype.val : D → E) '' R) = R :=
      Set.preimage_image_eq R Subtype.val_injective
    have hsub : (Subtype.val : D → E) '' R ⊆ D := Subtype.coe_image_subset D R
    simpa only [hpre] using hspec ((Subtype.val : D → E) '' R) hsub (hR_ne.image _) hR_bdd hlo hhi
  · intro hmkc ε hε
    obtain ⟨δ, hδ, hspec⟩ := hmkc ε hε
    refine ⟨δ, hδ, fun R hRD hR_ne hR_bdd hlo hhi ↦ ?_⟩
    have himg : (Subtype.val : D → E) '' ((Subtype.val : D → E) ⁻¹' R) = R := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hRD hx, hx⟩⟩
    obtain ⟨x, hxR⟩ := hR_ne
    have hne' : ((Subtype.val : D → E) ⁻¹' R).Nonempty := ⟨⟨x, hRD hxR⟩, hxR⟩
    exact hspec ((Subtype.val : D → E) ⁻¹' R) hne'
      (by rwa [himg]) (by rwa [himg]) (by rwa [himg])

/-- Restriction of an ambient self-map `H : E → E` with `MapsTo H D D` is Meir–Keeler condensing
in the subtype sense if and only if `H` is Meir–Keeler condensing on `D`. -/
theorem isMeirKeelerCondensing_restrict_iff {ψ : Set E → ℝ} {D : Set E} {H : E → E}
    (hH : MapsTo H D D) :
    IsMeirKeelerCondensing ψ (hH.restrict H D D) ↔ IsMeirKeelerCondensingOn ψ D H := by
  have himg : ∀ R ⊆ D,
      (fun x : D ↦ ((hH.restrict H D D x : D) : E)) '' (Subtype.val ⁻¹' R) = H '' R := by
    intro R hRD
    ext y
    simp only [mem_image, mem_preimage, MapsTo.val_restrict_apply, Subtype.exists]
    exact ⟨fun ⟨x, _, hxR, hHx⟩ ↦ ⟨x, hxR, hHx⟩, fun ⟨x, hxR, hHx⟩ ↦ ⟨x, hRD hxR, hxR, hHx⟩⟩
  constructor <;> intro h ε hε <;> obtain ⟨δ, hδ, hspec⟩ := h ε hε <;>
    refine ⟨δ, hδ, fun R hRD hR_ne hR_bdd hlo hhi ↦ ?_⟩
  · rw [← himg R hRD]
    exact hspec R hRD hR_ne hR_bdd hlo hhi
  · rw [himg R hRD]
    exact hspec R hRD hR_ne hR_bdd hlo hhi

/-- Strict decrease of `ψ` on nonempty bounded subsets with `ψ R > 0` under a subtype
Meir–Keeler condensing map. -/
theorem IsMeirKeelerCondensing.lt_of_pos {ψ : Set E → ℝ} {D : Set E} {H : D → D}
    (hH : IsMeirKeelerCondensing ψ H) {R : Set E} (hRD : R ⊆ D) (hR_ne : R.Nonempty)
    (hR_bdd : IsBounded R) (hψR : 0 < ψ R) :
    ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) < ψ R := by
  obtain ⟨δ, hδ, hspec⟩ := hH (ψ R) hψR
  exact hspec R hRD hR_ne hR_bdd le_rfl (lt_add_of_pos_right (ψ R) hδ)

/-- Every Darbo `k`-set contraction (`0 ≤ k < 1`) as a subtype map `D → D` is Meir–Keeler
condensing. -/
theorem IsMeirKeelerCondensing.of_setContraction {ψ : Set E → ℝ} {D : Set E} {H : D → D}
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ R ⊆ D, R.Nonempty → IsBounded R →
      ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) ≤ k * ψ R) :
    IsMeirKeelerCondensing ψ H :=
  mkc_of_setContraction_aux hk0 hk1 hcontr

end Subtype

section LipschitzMKC

variable {E : Type*} [PseudoMetricSpace E]

/-- Any Lipschitz map on `D` with constant `k < 1` is Meir–Keeler condensing with respect to
`Metric.hausdorffNoncompactness`. -/
theorem isMeirKeelerCondensingOn_hausdorff_of_lipschitz {D : Set E} {H : E → E} {k : ℝ≥0}
    (hk : (k : ℝ) < 1) (hH : LipschitzWith k H) :
    IsMeirKeelerCondensingOn hausdorffNoncompactness D H :=
  IsMeirKeelerCondensingOn.of_setContraction k.coe_nonneg hk fun _ _ _ hR_bdd ↦
    hausdorffNoncompactness_image_le_of_lipschitz hH hR_bdd

/-- Any Lipschitz map on `D` with constant `k < 1` is Meir–Keeler condensing with respect to
`Metric.kuratowskiNoncompactness`. -/
theorem isMeirKeelerCondensingOn_kuratowski_of_lipschitz {D : Set E} {H : E → E} {k : ℝ≥0}
    (hk : (k : ℝ) < 1) (hH : LipschitzWith k H) :
    IsMeirKeelerCondensingOn kuratowskiNoncompactness D H :=
  IsMeirKeelerCondensingOn.of_setContraction k.coe_nonneg hk fun _ _ _ hR_bdd ↦
    kuratowskiNoncompactness_image_le_of_lipschitz hH hR_bdd

end LipschitzMKC

end MeirKeelerCondensing

section MeirKeelerFixedPoint

/-- **Aghajani–Mursaleen–Haghighi / Meir–Keeler fixed-point theorem**: if `D` is a nonempty
bounded closed convex subset of a real normed space equipped with an axiomatic measure of
noncompactness `ψ`, and `H : E → E` is continuous on `D`, maps `D` into `D`, and is Meir–Keeler
condensing on `D` with respect to `ψ`, then `H` has a fixed point in `D`. -/
theorem meirKeeler_fixedPoint_closedConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {ψ : Set E → ℝ} (hψ : IsMeasureOfNoncompactness ψ) {H : E → E}
    (hH_cont : ContinuousOn H D) (hH_maps : MapsTo H D D)
    (hH_mkc : IsMeirKeelerCondensingOn ψ D H) :
    ∃ x ∈ D, Function.IsFixedPt H x := by
  -- Step 1: Construct the nested closed convex hull sequence `Dseq` inside `D`.
  let Dseq : ℕ → Set E := Nat.rec D (fun _ S ↦ closure (convexHull ℝ (H '' S)))
  have hDseq_inv : ∀ n,
      Dseq n ⊆ D ∧ IsClosed (Dseq n) ∧ Convex ℝ (Dseq n) ∧ (Dseq n).Nonempty ∧
        H '' Dseq n ⊆ Dseq n ∧ Dseq (n + 1) ⊆ Dseq n := by
    intro n
    induction n with
    | zero =>
      have himg : H '' D ⊆ D := hH_maps.image_subset
      have hsub1 : closure (convexHull ℝ (H '' D)) ⊆ D :=
        hD_closed.closure_subset_iff.mpr (convexHull_min himg hD_conv)
      exact ⟨Subset.rfl, hD_closed, hD_conv, hD_ne, himg, hsub1⟩
    | succ k ih =>
      obtain ⟨hk_sub, _, _, hk_ne, _, hk_succ⟩ := ih
      have hcl : IsClosed (Dseq (k + 1)) := isClosed_closure
      have hconv : Convex ℝ (Dseq (k + 1)) := (convex_convexHull ℝ _).closure
      have hne : (Dseq (k + 1)).Nonempty := (hk_ne.image H).convexHull.closure
      have himg : H '' Dseq (k + 1) ⊆ Dseq (k + 1) :=
        (image_mono hk_succ).trans ((subset_convexHull ℝ _).trans subset_closure)
      have hsucc : Dseq (k + 2) ⊆ Dseq (k + 1) :=
        hcl.closure_subset_iff.mpr (convexHull_min himg hconv)
      exact ⟨hk_succ.trans hk_sub, hcl, hconv, hne, himg, hsucc⟩
  have hDseq_sub : ∀ n, Dseq n ⊆ D := fun n ↦ (hDseq_inv n).1
  have hDseq_closed : ∀ n, IsClosed (Dseq n) := fun n ↦ (hDseq_inv n).2.1
  have hDseq_conv : ∀ n, Convex ℝ (Dseq n) := fun n ↦ (hDseq_inv n).2.2.1
  have hDseq_ne : ∀ n, (Dseq n).Nonempty := fun n ↦ (hDseq_inv n).2.2.2.1
  have hDseq_img : ∀ n, H '' Dseq n ⊆ Dseq n := fun n ↦ (hDseq_inv n).2.2.2.2.1
  have hDseq_anti : Antitone Dseq := antitone_nat_of_succ_le fun n ↦ (hDseq_inv n).2.2.2.2.2
  have hDseq_bdd : ∀ n, IsBounded (Dseq n) := fun n ↦ hD_bdd.subset (hDseq_sub n)
  -- Step 2: If `ψ (Dseq n) = 0` at some finite stage, `Dseq n` is compact and Schauder applies.
  by_cases hzero : ∃ n, ψ (Dseq n) = 0
  · obtain ⟨n, hn0⟩ := hzero
    have hcomp_n : IsCompact (Dseq n) := by
      simpa only [(hDseq_closed n).closure_eq] using
        hψ.isCompact_closure_of_eq_zero (hDseq_ne n) (hDseq_bdd n) hn0
    have hcomp_img : IsCompact (closure (H '' Dseq n)) :=
      hcomp_n.of_isClosed_subset isClosed_closure
        ((hDseq_closed n).closure_subset_iff.mpr (hDseq_img n))
    obtain ⟨x, hx, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      (hDseq_closed n) (hDseq_conv n) (hDseq_ne n) (hH_cont.mono (hDseq_sub n))
      (image_subset_iff.mp (hDseq_img n)) hcomp_img
    exact ⟨x, hDseq_sub n hx, hfix⟩
  · -- Step 3: Otherwise `ψ (Dseq n) → 0` by the Meir–Keeler condition; pass to `K = ⋂ n, Dseq n`.
    push Not at hzero
    have hψ_pos : ∀ n, 0 < ψ (Dseq n) := fun n ↦ (hψ.nonneg _).lt_of_ne' (hzero n)
    have hψ_step : ∀ n, ψ (Dseq (n + 1)) = ψ (H '' Dseq n) := fun n ↦ by
      have himg_bdd : IsBounded (H '' Dseq n) := (hDseq_bdd n).subset (hDseq_img n)
      exact hψ.closure_convexHull_eq ((hDseq_ne n).image H) himg_bdd
    have hψ_anti : Antitone (fun n ↦ ψ (Dseq n)) := antitone_nat_of_succ_le fun n ↦ by
      rw [hψ_step n]
      exact (hH_mkc.lt_of_pos (hDseq_sub n) (hDseq_ne n) (hDseq_bdd n) (hψ_pos n)).le
    have ha_bdd : BddBelow (range fun n ↦ ψ (Dseq n)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hψ.nonneg _⟩
    set L : ℝ := ⨅ n, ψ (Dseq n)
    have hL_zero : L = 0 := by
      refine le_antisymm ?_ (le_ciInf fun n ↦ hψ.nonneg _)
      by_contra hL_pos
      push Not at hL_pos
      obtain ⟨δ, hδ, hspec⟩ := hH_mkc L hL_pos
      obtain ⟨_, ⟨n, rfl⟩, hn_lt⟩ := (csInf_lt_iff ha_bdd (range_nonempty _)).mp
        (lt_add_of_pos_right L hδ)
      have hL_le_n : L ≤ ψ (Dseq n) := ciInf_le ha_bdd n
      have hlt_L : ψ (Dseq (n + 1)) < L := by
        rw [hψ_step n]
        exact hspec (Dseq n) (hDseq_sub n) (hDseq_ne n) (hDseq_bdd n) hL_le_n hn_lt
      exact hlt_L.not_ge (ciInf_le ha_bdd (n + 1))
    have htend : Tendsto (fun n ↦ ψ (Dseq n)) atTop (𝓝 0) :=
      hL_zero ▸ tendsto_atTop_ciInf hψ_anti ha_bdd
    let K : Set E := ⋂ n, Dseq n
    have hK_ne : K.Nonempty :=
      hψ.cantor_inter hDseq_ne hDseq_bdd hDseq_closed hDseq_anti htend
    have hK_closed : IsClosed K := isClosed_iInter hDseq_closed
    have hK_conv : Convex ℝ K := convex_iInter hDseq_conv
    have hK_comp : IsCompact K := hψ.isCompact_iInter_of_tendsto_zero hDseq_bdd hDseq_closed htend
    have hK_sub : K ⊆ D := iInter_subset Dseq 0
    have hK_maps : MapsTo H K K := fun x hx ↦ mem_iInter.mpr fun n ↦
      hDseq_img n ⟨x, mem_iInter.mp hx n, rfl⟩
    have hK_img_comp : IsCompact (closure (H '' K)) :=
      hK_comp.of_isClosed_subset isClosed_closure
        (hK_closed.closure_subset_iff.mpr hK_maps.image_subset)
    obtain ⟨x, hx, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      hK_closed hK_conv hK_ne (hH_cont.mono hK_sub) hK_maps hK_img_comp
    exact ⟨x, hK_sub hx, hfix⟩

/-- Subtype `C(D, D)` formulation of the Aghajani–Mursaleen–Haghighi / Meir–Keeler fixed-point
theorem on a nonempty bounded closed convex subset `D` of a real normed space. -/
theorem meirKeeler_fixedPoint_closedConvex_subtype {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {ψ : Set E → ℝ}
    (hψ : IsMeasureOfNoncompactness ψ) (H : C(D, D)) (hH_mkc : IsMeirKeelerCondensing ψ H) :
    ∃ x : D, Function.IsFixedPt H x := by
  classical
  let g : E → E := fun x ↦ if hx : x ∈ D then H ⟨x, hx⟩ else x
  have hg : ∀ x : D, g x = H x := fun x ↦ by simp only [g, x.2, ↓reduceDIte]
  have hgD : MapsTo g D D := fun x hx ↦ (hg ⟨x, hx⟩).symm ▸ (H ⟨x, hx⟩).2
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp H.continuous).congr fun x ↦ (hg x).symm
  have hg_mkc : IsMeirKeelerCondensingOn ψ D g := by
    intro ε hε
    obtain ⟨δ, hδ, hspec⟩ := hH_mkc ε hε
    refine ⟨δ, hδ, fun R hRD hR_ne hR_bdd hlo hhi ↦ ?_⟩
    have himg : g '' R = (fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R) := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨x, hxR, hgx⟩ ↦ ⟨x, hRD hxR, hxR, (hg ⟨x, hRD hxR⟩).symm.trans hgx⟩,
        fun ⟨x, hxD, hxR, hHx⟩ ↦ ⟨x, hxR, (hg ⟨x, hxD⟩).trans hHx⟩⟩
    rw [himg]
    exact hspec R hRD hR_ne hR_bdd hlo hhi
  obtain ⟨x, hx, hgx⟩ :=
    meirKeeler_fixedPoint_closedConvex hD_ne hD_bdd hD_closed hD_conv hψ hgc hgD hg_mkc
  exact ⟨⟨x, hx⟩, Subtype.ext ((hg ⟨x, hx⟩).symm.trans hgx)⟩

/-- Specialization of `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex` to the Hausdorff measure
of noncompactness in a real Banach space. -/
theorem meirKeeler_fixedPoint_closedConvex_hausdorff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {H : E → E} (hH_cont : ContinuousOn H D)
    (hH_maps : MapsTo H D D) (hH_mkc : IsMeirKeelerCondensingOn hausdorffNoncompactness D H) :
    ∃ x ∈ D, Function.IsFixedPt H x :=
  meirKeeler_fixedPoint_closedConvex hD_ne hD_bdd hD_closed hD_conv
    isMeasureOfNoncompactness_hausdorff hH_cont hH_maps hH_mkc

/-- Specialization of `PaperLib.Metric.meirKeeler_fixedPoint_closedConvex` to the Kuratowski
measure of noncompactness in a real Banach space. -/
theorem meirKeeler_fixedPoint_closedConvex_kuratowski {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {H : E → E} (hH_cont : ContinuousOn H D)
    (hH_maps : MapsTo H D D) (hH_mkc : IsMeirKeelerCondensingOn kuratowskiNoncompactness D H) :
    ∃ x ∈ D, Function.IsFixedPt H x :=
  meirKeeler_fixedPoint_closedConvex hD_ne hD_bdd hD_closed hD_conv
    isMeasureOfNoncompactness_kuratowski hH_cont hH_maps hH_mkc

/-- **Darbo's fixed-point theorem**: every continuous `k`-set contraction (`0 ≤ k < 1`) mapping a
nonempty bounded closed convex subset `D` of a real normed space into itself (with respect to an
axiomatic measure of noncompactness `ψ`) has a fixed point in `D`. -/
theorem darbo_fixedPoint_closedConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {ψ : Set E → ℝ} (hψ : IsMeasureOfNoncompactness ψ) {H : E → E}
    (hH_cont : ContinuousOn H D) (hH_maps : MapsTo H D D) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ R ⊆ D, R.Nonempty → IsBounded R → ψ (H '' R) ≤ k * ψ R) :
    ∃ x ∈ D, Function.IsFixedPt H x :=
  meirKeeler_fixedPoint_closedConvex hD_ne hD_bdd hD_closed hD_conv hψ hH_cont hH_maps
    (IsMeirKeelerCondensingOn.of_setContraction hk0 hk1 hcontr)

/-- Subtype `C(D, D)` formulation of Darbo's fixed-point theorem for `k`-set contractions
(`0 ≤ k < 1`). -/
theorem darbo_fixedPoint_closedConvex_subtype {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {ψ : Set E → ℝ}
    (hψ : IsMeasureOfNoncompactness ψ) (H : C(D, D)) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ R ⊆ D, R.Nonempty → IsBounded R →
      ψ ((fun x : D ↦ (H x : E)) '' (Subtype.val ⁻¹' R)) ≤ k * ψ R) :
    ∃ x : D, Function.IsFixedPt H x :=
  meirKeeler_fixedPoint_closedConvex_subtype hD_ne hD_bdd hD_closed hD_conv hψ H
    (IsMeirKeelerCondensing.of_setContraction hk0 hk1 hcontr)

end MeirKeelerFixedPoint

section WitnessesAndCounterexamples

private noncomputable def c0ShiftLeft (f : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ f (n + 1)) <| by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_add_atTop_iff_nat 1).2
      (by simpa [Nat.cofinite_eq_atTop] using f.tendsto_cofinite)

private lemma c0ShiftLeft_apply (f : C₀(ℕ, ℝ)) (n : ℕ) : c0ShiftLeft f n = f (n + 1) := by
  simp only [c0ShiftLeft, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

private lemma lipschitzWith_c0ShiftLeft : LipschitzWith 1 c0ShiftLeft := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (f - g))).mpr fun n ↦ ?_
  simpa [c0ShiftLeft_apply] using ZeroAtInftyContinuousMap.norm_coe_le_norm (f - g) (n + 1)

private noncomputable def c0HalfRightShift (f : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.cons (1 / 2 : ℝ) ((1 / 2 : ℝ) • f)

private lemma c0HalfRightShift_zero (f : C₀(ℕ, ℝ)) : c0HalfRightShift f 0 = 1 / 2 := by
  simp only [c0HalfRightShift, ZeroAtInftyContinuousMap.cons_apply_zero]

private lemma c0HalfRightShift_succ (f : C₀(ℕ, ℝ)) (n : ℕ) :
    c0HalfRightShift f (n + 1) = (1 / 2) * f n := by
  rw [c0HalfRightShift, ZeroAtInftyContinuousMap.cons_apply_succ,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma dist_c0HalfRightShift (f g : C₀(ℕ, ℝ)) :
    dist (c0HalfRightShift f) (c0HalfRightShift g) = (1 / 2) * dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : c0HalfRightShift f - c0HalfRightShift g =
      ZeroAtInftyContinuousMap.cons 0 ((1 / 2 : ℝ) • (f - g)) := by
    ext n
    induction n with
    | zero => simp [c0HalfRightShift_zero]
    | succ k _ =>
      rw [FunLike.coe_sub, Pi.sub_apply, c0HalfRightShift_succ,
        c0HalfRightShift_succ, ZeroAtInftyContinuousMap.cons_apply_succ,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply]
      ring
  rw [hdiff, ZeroAtInftyContinuousMap.norm_cons, norm_zero, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (mul_nonneg (by norm_num) (norm_nonneg _))]

private lemma hausdorffNoncompactness_eq_zero_of_isBounded_real {R : Set ℝ} (hR : IsBounded R) :
    hausdorffNoncompactness R = 0 := by
  obtain ⟨r, hr⟩ := hR.subset_closedBall (0 : ℝ)
  refine le_antisymm ?_ (hausdorffNoncompactness_nonneg R)
  exact (hausdorffNoncompactness_mono hr isBounded_closedBall).trans_eq
    (hausdorffNoncompactness_closedBall_eq_zero_of_properSpace (0 : ℝ) r)

private lemma isMeirKeelerCondensingOn_hausdorff_real (D : Set ℝ) (H : ℝ → ℝ) :
    IsMeirKeelerCondensingOn hausdorffNoncompactness D H := fun ε _ ↦
  ⟨1, zero_lt_one, fun R _ _ hR_bdd hle _ ↦ by
    rw [hausdorffNoncompactness_eq_zero_of_isBounded_real hR_bdd] at hle
    linarith⟩

/-- Positive infinite-dimensional non-compact witness in `C₀(ℕ, ℝ)`: on the non-compact closed
unit ball `closedBall 0 1`, the scaled affine right shift
`H x = (1 / 2) • rightShift x + (1 / 2) e₀` (`(H x) 0 = 1 / 2`, `(H x) (n + 1) = (1 / 2) * x n`)
is continuous, maps `closedBall 0 1` into itself, scales the Hausdorff measure of noncompactness
by exactly `1 / 2` on every bounded subset, satisfies `IsMeirKeelerCondensingOn`, fails the
compact-image hypothesis of Schauder's theorem, and possesses a unique fixed point in
`closedBall 0 1`. -/
theorem exists_meirKeeler_witness_c0_nat_real :
    ∃ (H : C₀(ℕ, ℝ) → C₀(ℕ, ℝ)),
      (∀ x : C₀(ℕ, ℝ), H x 0 = 1 / 2 ∧ ∀ n : ℕ, H x (n + 1) = (1 / 2) * x n) ∧
      ContinuousOn H (closedBall (0 : C₀(ℕ, ℝ)) 1) ∧
      MapsTo H (closedBall (0 : C₀(ℕ, ℝ)) 1) (closedBall (0 : C₀(ℕ, ℝ)) 1) ∧
      (∀ R ⊆ closedBall (0 : C₀(ℕ, ℝ)) 1, IsBounded R →
        hausdorffNoncompactness (H '' R) = (1 / 2 : ℝ) * hausdorffNoncompactness R) ∧
      IsMeirKeelerCondensingOn hausdorffNoncompactness (closedBall (0 : C₀(ℕ, ℝ)) 1) H ∧
      ¬ IsCompact (closedBall (0 : C₀(ℕ, ℝ)) 1) ∧
      ¬ IsCompact (closure (H '' closedBall (0 : C₀(ℕ, ℝ)) 1)) ∧
      ∃! x : C₀(ℕ, ℝ), x ∈ closedBall (0 : C₀(ℕ, ℝ)) 1 ∧ Function.IsFixedPt H x := by
  -- Step 1: Establish `(1 / 2)`-Lipschitz continuity and self-mapping of `closedBall 0 1`.
  let D : Set C₀(ℕ, ℝ) := closedBall (0 : C₀(ℕ, ℝ)) 1
  let k : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hk_coe : (k : ℝ) = 1 / 2 := rfl
  have hlip : LipschitzWith k c0HalfRightShift :=
    LipschitzWith.of_dist_le_mul fun f g ↦ (dist_c0HalfRightShift f g).le
  have hcont : ContinuousOn c0HalfRightShift D := hlip.continuous.continuousOn
  have hmaps : MapsTo c0HalfRightShift D D := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [c0HalfRightShift, ZeroAtInftyContinuousMap.norm_cons, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact max_le (by norm_num) (by linarith)
  -- Step 2: Prove exact `(1 / 2)`-scaling of `hausdorffNoncompactness` using the left shift `G`.
  have hscale : ∀ R ⊆ D, IsBounded R →
      hausdorffNoncompactness (c0HalfRightShift '' R) =
        (1 / 2 : ℝ) * hausdorffNoncompactness R := by
    intro R _ hR_bdd
    refine le_antisymm ?_ ?_
    · simpa only [hk_coe] using hausdorffNoncompactness_image_le_of_lipschitz hlip hR_bdd
    · let G : C₀(ℕ, ℝ) → C₀(ℕ, ℝ) := fun y ↦ (2 : ℝ) • c0ShiftLeft y
      have hGlip : LipschitzWith 2 G := by
        refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
        have hsub : G y - G z = (2 : ℝ) • (c0ShiftLeft y - c0ShiftLeft z) := by
          ext n; simp [G, mul_sub]
        rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, hsub, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using lipschitzWith_c0ShiftLeft.dist_le_mul y z) (by norm_num)
      have hinv : G '' (c0HalfRightShift '' R) = R := by
        rw [← Set.image_comp]
        have hid : G ∘ c0HalfRightShift = id := funext fun x ↦ by
          ext n
          simp [G, c0ShiftLeft_apply, c0HalfRightShift_succ]
        rw [hid, image_id]
      have hchi_G :=
        hausdorffNoncompactness_image_le_of_lipschitz hGlip (hlip.isBounded_image hR_bdd)
      rw [hinv, NNReal.coe_ofNat] at hchi_G
      linarith
  -- Step 3: Verify non-compactness of `D` and `closure (H '' D)`, and deduce unique fixed point.
  have hmkc : IsMeirKeelerCondensingOn hausdorffNoncompactness D c0HalfRightShift :=
    isMeirKeelerCondensingOn_hausdorff_of_lipschitz (by rw [hk_coe]; norm_num) hlip
  have hdom_noncomp : ¬ IsCompact D := by
    intro hc
    have hzero := (hausdorffNoncompactness_eq_zero_iff_isCompact_closure
      isBounded_closedBall).mpr (by simpa only [isClosed_closedBall.closure_eq] using hc)
    rw [hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real] at hzero
    exact one_ne_zero hzero
  have hnoncomp : ¬ IsCompact (closure (c0HalfRightShift '' D)) := by
    intro hc
    have hzero := (hausdorffNoncompactness_eq_zero_iff_isCompact_closure
      (hlip.isBounded_image isBounded_closedBall)).mpr hc
    rw [hscale D Subset.rfl isBounded_closedBall,
      hausdorffNoncompactness_closedBall_zeroAtInfty_nat_real] at hzero
    norm_num at hzero
  obtain ⟨x₀, hx₀_mem, hx₀_fix⟩ := meirKeeler_fixedPoint_closedConvex_hausdorff
    (nonempty_closedBall.mpr zero_le_one) isBounded_closedBall isClosed_closedBall
    (convex_closedBall 0 1) hcont hmaps hmkc
  refine ⟨c0HalfRightShift, fun x ↦ ⟨c0HalfRightShift_zero x, c0HalfRightShift_succ x⟩,
    hcont, hmaps, hscale, hmkc, hdom_noncomp, hnoncomp, x₀, ⟨hx₀_mem, hx₀_fix⟩, ?_⟩
  intro y ⟨_, hy_fix⟩
  have hd : dist y x₀ = (1 / 2) * dist y x₀ := by
    calc dist y x₀ = dist (c0HalfRightShift y) (c0HalfRightShift x₀) := by
          rw [hy_fix.eq, hx₀_fix.eq]
      _ = (1 / 2) * dist y x₀ := dist_c0HalfRightShift y x₀
  exact dist_eq_zero.mp (by linarith)

/-- Sharpness counterexample 1 (`IsClosed` essential): on `D = Set.Ioo (0 : ℝ) 1` (nonempty,
bounded, convex, not closed), `H x = x / 2` is continuous on `D`, maps `D` to `D`, and is
Meir–Keeler condensing with respect to `Metric.hausdorffNoncompactness`, yet has no fixed point in
`D`. -/
theorem exists_counterexample_meirKeeler_not_isClosed :
    ∃ (D : Set ℝ) (H : ℝ → ℝ),
      D = Set.Ioo (0 : ℝ) 1 ∧ H = (fun x ↦ x / 2) ∧
      D.Nonempty ∧ IsBounded D ∧ Convex ℝ D ∧ ¬ IsClosed D ∧
      ContinuousOn H D ∧ MapsTo H D D ∧
      IsMeirKeelerCondensingOn hausdorffNoncompactness D H ∧
      ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
  let D : Set ℝ := Set.Ioo (0 : ℝ) 1
  let H : ℝ → ℝ := fun x ↦ x / 2
  have hD_ne : D.Nonempty := ⟨1 / 2, by norm_num [D]⟩
  have hD_bdd : IsBounded D := (isBounded_Icc (0 : ℝ) 1).subset Ioo_subset_Icc_self
  have hD_conv : Convex ℝ D := convex_Ioo 0 1
  have hD_not_closed : ¬ IsClosed D := by
    intro hcl
    have h0 : (0 : ℝ) ∈ closure D := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have h0D : (0 : ℝ) ∈ D := hcl.closure_eq ▸ h0
    exact (lt_irrefl (0 : ℝ)) h0D.1
  have hH_cont : ContinuousOn H D := (continuous_id.div_const 2).continuousOn
  have hH_maps : MapsTo H D D := fun x hx ↦ by
    dsimp only [D, H] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let k : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hk_coe : (k : ℝ) = 1 / 2 := rfl
  have hlip : LipschitzWith k H :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, hk_coe]
      have hsub : H x - H y = (1 / 2 : ℝ) * (x - y) := by simp [H]; ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hH_mkc : IsMeirKeelerCondensingOn hausdorffNoncompactness D H :=
    isMeirKeelerCondensingOn_hausdorff_of_lipschitz (by rw [hk_coe]; norm_num) hlip
  have hno_fix : ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
    rintro ⟨x, hxD, hx_fix⟩
    have hx : x / 2 = x := hx_fix.eq
    dsimp only [D] at hxD
    linarith [hxD.1]
  exact ⟨D, H, rfl, rfl, hD_ne, hD_bdd, hD_conv, hD_not_closed, hH_cont, hH_maps, hH_mkc, hno_fix⟩

/-- Sharpness counterexample 2 (`ContinuousOn` essential): on `D = Set.Icc (0 : ℝ) 1` (compact,
convex, nonempty), the discontinuous map `H x = if x = 0 then 1 else 0` maps `D` to `D` and is
Meir–Keeler condensing with respect to `Metric.hausdorffNoncompactness`, yet has no fixed point in
`D`. -/
theorem exists_counterexample_meirKeeler_not_continuousOn :
    ∃ (D : Set ℝ) (H : ℝ → ℝ),
      D = Set.Icc (0 : ℝ) 1 ∧ H = (fun x ↦ if x = 0 then 1 else 0) ∧
      D.Nonempty ∧ IsBounded D ∧ IsClosed D ∧ Convex ℝ D ∧ IsCompact D ∧
      MapsTo H D D ∧ ¬ ContinuousOn H D ∧
      IsMeirKeelerCondensingOn hausdorffNoncompactness D H ∧
      ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
  let D : Set ℝ := Set.Icc (0 : ℝ) 1
  let H : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hD_ne : D.Nonempty := ⟨0, by norm_num [D]⟩
  have hD_bdd : IsBounded D := isBounded_Icc 0 1
  have hD_closed : IsClosed D := isClosed_Icc
  have hD_conv : Convex ℝ D := convex_Icc 0 1
  have hD_comp : IsCompact D := isCompact_Icc
  have hH_maps : MapsTo H D D := fun x _ ↦ by
    dsimp only [H, D]
    split_ifs <;> norm_num
  have hH_not_cont : ¬ ContinuousOn H D := by
    intro hcont
    have h0D : (0 : ℝ) ∈ D := by norm_num [D]
    have hx_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ D := fun n ↦
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hH_seq : ∀ n : ℕ, H (1 / ((n : ℝ) + 1)) = 0 := fun n ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)
    have hlim0 : Tendsto (fun n : ℕ ↦ H (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [hH_seq] using tendsto_const_nhds
    have hlim1 : Tendsto (fun n : ℕ ↦ H (1 / ((n : ℝ) + 1))) atTop (𝓝 (H 0)) :=
      (hcont 0 h0D).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall hx_mem⟩)
    have h01 : (0 : ℝ) = H 0 := tendsto_nhds_unique hlim0 hlim1
    norm_num [H] at h01
  have hH_mkc : IsMeirKeelerCondensingOn hausdorffNoncompactness D H :=
    isMeirKeelerCondensingOn_hausdorff_real D H
  have hno_fix : ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
    rintro ⟨x, _, hx_fix⟩
    have hx : H x = x := hx_fix.eq
    dsimp only [H] at hx
    split_ifs at hx with h0 <;> simp_all
  exact ⟨D, H, rfl, rfl, hD_ne, hD_bdd, hD_closed, hD_conv, hD_comp,
    hH_maps, hH_not_cont, hH_mkc, hno_fix⟩

/-- Sharpness counterexample 3 (`Bornology.IsBounded` essential): on `D = Set.univ : Set ℝ`
(nonempty, closed, convex, unbounded), `H x = x + 1` is continuous, maps `D` to `D`, and is
Meir–Keeler condensing with respect to `Metric.hausdorffNoncompactness`, yet has no fixed point in
`D`. -/
theorem exists_counterexample_meirKeeler_not_isBounded :
    ∃ (D : Set ℝ) (H : ℝ → ℝ),
      D = Set.univ ∧ H = (fun x ↦ x + 1) ∧
      D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧ ¬ IsBounded D ∧
      ContinuousOn H D ∧ MapsTo H D D ∧
      IsMeirKeelerCondensingOn hausdorffNoncompactness D H ∧
      ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
  let D : Set ℝ := Set.univ
  let H : ℝ → ℝ := fun x ↦ x + 1
  have hD_not_bdd : ¬ IsBounded D := by
    intro hbdd
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℝ)
    have hmem : |r| + 1 ∈ closedBall (0 : ℝ) r := hr (mem_univ _)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self r]
  have hH_cont : ContinuousOn H D := (continuous_id.add continuous_const).continuousOn
  have hH_mkc : IsMeirKeelerCondensingOn hausdorffNoncompactness D H :=
    isMeirKeelerCondensingOn_hausdorff_real D H
  have hno_fix : ¬ ∃ x ∈ D, Function.IsFixedPt H x := by
    rintro ⟨x, _, hx_fix⟩
    have hx : x + 1 = x := hx_fix.eq
    linarith
  exact ⟨D, H, rfl, rfl, ⟨0, trivial⟩, isClosed_univ, convex_univ, hD_not_bdd,
    hH_cont, mapsTo_univ H D, hH_mkc, hno_fix⟩

end WitnessesAndCounterexamples

end PaperLib.Metric
