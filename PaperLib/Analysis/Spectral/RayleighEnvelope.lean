/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Variational Envelopes of Parameter-Dependent Rayleigh Quotients

Abstract variational theory for Rayleigh-quotient infimum envelopes of parameter-dependent
quadratic forms, supporting inverse optimal problems (IOP) and parametric spectral optimization.

Given a test space `W`, a denominator functional `M : W → ℝ` (for instance `w ↦ ‖J w‖ ^ 2`), a
test domain `S : Set W`, and a family of functionals `Q : Θ → W → ℝ` (for instance affine pencils
`Q θ w = Q₀ w + Q₁ θ w`), the Rayleigh infimum envelope is
`rayleighInf (Q θ) M S := sInf ((fun w ↦ Q θ w / M w) '' {w ∈ S | 0 < M w})`.

## Main declarations

* **Rayleigh quotient, domain, and dense-core invariance**:
  `RayleighEnvelope.rayleighQuotient`, `RayleighEnvelope.rayleighDomain`,
  `RayleighEnvelope.rayleighSet`, `RayleighEnvelope.rayleighInf`,
  `RayleighEnvelope.le_rayleighInf_iff`, `RayleighEnvelope.rayleighInf_lt_iff`,
  `RayleighEnvelope.bddBelow_rayleighSet_iff_of_subset_closure`,
  `RayleighEnvelope.rayleighInf_eq_of_subset_closure`,
  `RayleighEnvelope.rayleighInf_eq_univ_of_dense`.
* **Upper semicontinuity, concavity, and superlevel sets**:
  `RayleighEnvelope.superlevelSet`, `RayleighEnvelope.upperSemicontinuousOn_rayleighInf`,
  `RayleighEnvelope.upperSemicontinuous_rayleighInf`,
  `RayleighEnvelope.isOpen_sublevel_rayleighInf`, `RayleighEnvelope.isClosed_superlevelSet`,
  `RayleighEnvelope.concaveOn_rayleighInf`, `RayleighEnvelope.concaveOn_rayleighInf_of_affine`,
  `RayleighEnvelope.convex_inter_superlevelSet`, `RayleighEnvelope.convex_superlevelSet`.
* **Hilbert-space metric projection & boundary attainment (IOP)**:
  `RayleighEnvelope.isBestApprox_superlevelSet_iff_inner_le_zero`,
  `RayleighEnvelope.norm_sq_add_le_norm_sq_of_isBestApprox_superlevelSet`,
  `RayleighEnvelope.existsUnique_bestApprox_superlevelSet`,
  `RayleighEnvelope.rayleighInf_eq_of_bestApprox_superlevelSet`,
  `RayleighEnvelope.existsUnique_bestApprox_superlevelSet_eq`.
* **Danskin / envelope Gâteaux differentiability under simplicity**:
  `RayleighEnvelope.IsRayleighMinimizer`, `RayleighEnvelope.IsSimpleRayleighMinimizer`,
  `RayleighEnvelope.IsHomogTwoOn`, `RayleighEnvelope.isSimpleRayleighMinimizer_iff_unit`,
  `RayleighEnvelope.rayleighInf_pencil_sub_div_le_of_pos`,
  `RayleighEnvelope.le_rayleighInf_pencil_sub_div_of_neg`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_pencil`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_pencil_of_unique_ray`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_pencil_of_compact_sphere`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_affine`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_affine_of_unique_ray`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_affine_of_compact_sphere`.
* **Non-vacuity, multiplicity-`2` non-differentiability, and boundary-ray witnesses**:
  `RayleighEnvelope.diagSplitForm`, `RayleighEnvelope.euclidNormSq`,
  `RayleighEnvelope.rayleighInf_diagSplitForm`,
  `RayleighEnvelope.not_differentiableAt_rayleighInf_diagSplitForm_zero`,
  `RayleighEnvelope.hasDerivAt_rayleighInf_diagSplitForm_one`,
  `RayleighEnvelope.diagCoordForm`, `RayleighEnvelope.rayleighInf_diagCoordForm`,
  `RayleighEnvelope.boundaryRay`, `RayleighEnvelope.boundaryRay_mem_frontier_superlevelSet`,
  `RayleighEnvelope.not_strictConvex_superlevelSet_diagCoordForm`,
  `RayleighEnvelope.not_strictConcaveOn_rayleighInf_diagCoordForm`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace RayleighEnvelope

/-! ### 1. Rayleigh Quotient, Admissible Domain, Infimum Envelope, and Dense-Core Equivalence -/

section Core

variable {W : Type*}

/-- The Rayleigh quotient `Q w / M w` of a numerator functional `Q` and denominator functional `M`.
Intended for use under the positivity guard `0 < M w`; see `rayleighQuotient_le_iff` and
`le_rayleighQuotient_iff`. -/
noncomputable def rayleighQuotient (Q M : W → ℝ) (w : W) : ℝ := Q w / M w

/-- Unfolded formula `rayleighQuotient Q M w = Q w / M w`. -/
lemma rayleighQuotient_def (Q M : W → ℝ) (w : W) : rayleighQuotient Q M w = Q w / M w := rfl

/-- When `0 < M w`, `rayleighQuotient Q M w ≤ c` is equivalent to `Q w ≤ c * M w`. -/
lemma rayleighQuotient_le_iff {Q M : W → ℝ} {w : W} {c : ℝ} (hM : 0 < M w) :
    rayleighQuotient Q M w ≤ c ↔ Q w ≤ c * M w := div_le_iff₀ hM

/-- When `0 < M w`, `c ≤ rayleighQuotient Q M w` is equivalent to `c * M w ≤ Q w`. -/
lemma le_rayleighQuotient_iff {Q M : W → ℝ} {w : W} {c : ℝ} (hM : 0 < M w) :
    c ≤ rayleighQuotient Q M w ↔ c * M w ≤ Q w := le_div_iff₀ hM

/-- Additivity of the Rayleigh quotient in the numerator functional. -/
lemma rayleighQuotient_add (Q₁ Q₂ M : W → ℝ) (w : W) :
    rayleighQuotient (fun v ↦ Q₁ v + Q₂ v) M w =
      rayleighQuotient Q₁ M w + rayleighQuotient Q₂ M w := add_div (Q₁ w) (Q₂ w) (M w)

/-- The admissible domain `{w ∈ S | 0 < M w}` on which the denominator `M` is strictly positive. -/
def rayleighDomain (M : W → ℝ) (S : Set W) : Set W := {w ∈ S | 0 < M w}

/-- Unfolded formula `rayleighDomain M S = {w ∈ S | 0 < M w}`. -/
lemma rayleighDomain_def (M : W → ℝ) (S : Set W) : rayleighDomain M S = {w ∈ S | 0 < M w} := rfl

/-- Membership characterization for `rayleighDomain M S`. -/
@[simp, grind =]
lemma mem_rayleighDomain_iff (M : W → ℝ) (S : Set W) (w : W) :
    w ∈ rayleighDomain M S ↔ w ∈ S ∧ 0 < M w := Iff.rfl

/-- `rayleighDomain M` is monotone with respect to set inclusion. -/
lemma rayleighDomain_mono {M : W → ℝ} {S₁ S₂ : Set W} (h : S₁ ⊆ S₂) :
    rayleighDomain M S₁ ⊆ rayleighDomain M S₂ := fun _ hw ↦ ⟨h hw.1, hw.2⟩

/-- The image of the Rayleigh quotient `w ↦ Q w / M w` over `rayleighDomain M S`. -/
noncomputable def rayleighSet (Q M : W → ℝ) (S : Set W) : Set ℝ :=
  rayleighQuotient Q M '' rayleighDomain M S

/-- Unfolded formula for `rayleighSet Q M S`. -/
lemma rayleighSet_def (Q M : W → ℝ) (S : Set W) :
    rayleighSet Q M S = (fun w ↦ Q w / M w) '' {w ∈ S | 0 < M w} := rfl

/-- Membership characterization for `rayleighSet Q M S`. -/
@[simp, grind =]
lemma mem_rayleighSet_iff (Q M : W → ℝ) (S : Set W) (r : ℝ) :
    r ∈ rayleighSet Q M S ↔ ∃ w ∈ S, 0 < M w ∧ Q w / M w = r := by
  simp [rayleighSet, rayleighQuotient, rayleighDomain, and_assoc]

/-- `rayleighSet Q M S` is nonempty if and only if `rayleighDomain M S` is nonempty. -/
lemma rayleighSet_nonempty_iff (Q M : W → ℝ) (S : Set W) :
    (rayleighSet Q M S).Nonempty ↔ (rayleighDomain M S).Nonempty := Set.image_nonempty

/-- `rayleighSet Q M` is monotone with respect to set inclusion. -/
lemma rayleighSet_mono {Q M : W → ℝ} {S₁ S₂ : Set W} (h : S₁ ⊆ S₂) :
    rayleighSet Q M S₁ ⊆ rayleighSet Q M S₂ := Set.image_mono (rayleighDomain_mono h)

/-- Division-free characterization of lower bounds of `rayleighSet Q M S`. -/
lemma mem_lowerBounds_rayleighSet_iff (Q M : W → ℝ) (S : Set W) (c : ℝ) :
    c ∈ lowerBounds (rayleighSet Q M S) ↔ ∀ w ∈ S, 0 < M w → c * M w ≤ Q w :=
  ⟨fun hc w hw hM ↦ (le_div_iff₀ hM).mp (hc ⟨w, ⟨hw, hM⟩, rfl⟩),
    fun hc _ ⟨w, ⟨hw, hM⟩, hr⟩ ↦ hr ▸ (le_div_iff₀ hM).mpr (hc w hw hM)⟩

/-- `rayleighSet Q M S` is bounded below if and only if there exists `c : ℝ` such that
`c * M w ≤ Q w` for all `w ∈ S` with `0 < M w`. -/
lemma bddBelow_rayleighSet_iff (Q M : W → ℝ) (S : Set W) :
    BddBelow (rayleighSet Q M S) ↔ ∃ c : ℝ, ∀ w ∈ S, 0 < M w → c * M w ≤ Q w := by
  simp only [BddBelow, Set.Nonempty, mem_lowerBounds_rayleighSet_iff]

/-- The Rayleigh-quotient infimum `sInf ((fun w ↦ Q w / M w) '' {w ∈ S | 0 < M w})`.
Use together with `(rayleighDomain M S).Nonempty` and `BddBelow (rayleighSet Q M S)` to guard
against the totalized `sInf ∅ = 0` and unbounded-below `sInf = 0` defaults in `ℝ`. -/
noncomputable def rayleighInf (Q M : W → ℝ) (S : Set W) : ℝ := sInf (rayleighSet Q M S)

/-- Unfolded formula for `rayleighInf Q M S`. -/
lemma rayleighInf_def (Q M : W → ℝ) (S : Set W) :
    rayleighInf Q M S = sInf ((fun w ↦ Q w / M w) '' {w ∈ S | 0 < M w}) := rfl

/-- Expression of `rayleighInf Q M S` as an indexed infimum over `rayleighDomain M S`. -/
lemma rayleighInf_eq_iInf_subtype (Q M : W → ℝ) (S : Set W) :
    rayleighInf Q M S = ⨅ w : rayleighDomain M S, Q w.1 / M w.1 := by
  rw [rayleighInf, rayleighSet, iInf, Set.image_eq_range]; rfl

/-- Upper bound `rayleighInf Q M S ≤ Q w / M w` for any admissible `w ∈ S` with `0 < M w`,
assuming `rayleighSet Q M S` is bounded below. -/
lemma rayleighInf_le {Q M : W → ℝ} {S : Set W} (hbdd : BddBelow (rayleighSet Q M S))
    {w : W} (hw : w ∈ S) (hM : 0 < M w) : rayleighInf Q M S ≤ Q w / M w :=
  csInf_le hbdd ⟨w, ⟨hw, hM⟩, rfl⟩

/-- Variational inequality `rayleighInf Q M S * M w ≤ Q w` for any `w ∈ S` with `0 < M w`,
assuming `rayleighSet Q M S` is bounded below. -/
lemma rayleighInf_mul_le {Q M : W → ℝ} {S : Set W} (hbdd : BddBelow (rayleighSet Q M S))
    {w : W} (hw : w ∈ S) (hM : 0 < M w) : rayleighInf Q M S * M w ≤ Q w :=
  (le_div_iff₀ hM).mp (rayleighInf_le hbdd hw hM)

/-- Lower bound `c ≤ rayleighInf Q M S` from a uniform pointwise lower bound on
`rayleighDomain M S`, assuming `rayleighDomain M S` is nonempty. -/
lemma le_rayleighInf_of_forall {Q M : W → ℝ} {S : Set W} (hne : (rayleighDomain M S).Nonempty)
    {c : ℝ} (h : ∀ w ∈ S, 0 < M w → c ≤ Q w / M w) : c ≤ rayleighInf Q M S :=
  le_csInf ((rayleighSet_nonempty_iff Q M S).mpr hne) fun _ ⟨w, ⟨hw, hM⟩, hr⟩ ↦ hr ▸ h w hw hM

/-- Guarded characterization of lower bounds on `rayleighInf` without division. -/
theorem le_rayleighInf_iff {Q M : W → ℝ} {S : Set W} (hne : (rayleighDomain M S).Nonempty)
    (hbdd : BddBelow (rayleighSet Q M S)) (c : ℝ) :
    c ≤ rayleighInf Q M S ↔ ∀ w ∈ S, 0 < M w → c * M w ≤ Q w :=
  ⟨fun hc _ hw hM ↦ (mul_le_mul_of_nonneg_right hc hM.le).trans (rayleighInf_mul_le hbdd hw hM),
    fun hc ↦ le_rayleighInf_of_forall hne fun w hw hM ↦ (le_div_iff₀ hM).mpr (hc w hw hM)⟩

/-- Strict upper-bound characterization of `rayleighInf`. -/
theorem rayleighInf_lt_iff {Q M : W → ℝ} {S : Set W} (hne : (rayleighDomain M S).Nonempty)
    (hbdd : BddBelow (rayleighSet Q M S)) {τ : ℝ} :
    rayleighInf Q M S < τ ↔ ∃ w ∈ S, 0 < M w ∧ Q w / M w < τ := by
  rw [rayleighInf, csInf_lt_iff hbdd ((rayleighSet_nonempty_iff Q M S).mpr hne)]
  exact ⟨fun ⟨_, ⟨w, ⟨hw, hM⟩, rfl⟩, hlt⟩ ↦ ⟨w, hw, hM, hlt⟩,
    fun ⟨w, hw, hM, hlt⟩ ↦ ⟨Q w / M w, ⟨w, ⟨hw, hM⟩, rfl⟩, hlt⟩⟩

/-- Antitonicity of `rayleighInf` with respect to domain inclusion. -/
lemma rayleighInf_anti {Q M : W → ℝ} {S₁ S₂ : Set W} (h : S₁ ⊆ S₂)
    (hne : (rayleighDomain M S₁).Nonempty) (hbdd : BddBelow (rayleighSet Q M S₂)) :
    rayleighInf Q M S₂ ≤ rayleighInf Q M S₁ :=
  csInf_le_csInf hbdd ((rayleighSet_nonempty_iff Q M S₁).mpr hne) (rayleighSet_mono h)

/-- Monotonicity of `rayleighInf` with respect to pointwise comparison of the numerator form. -/
lemma rayleighInf_mono_form {Q₁ Q₂ M : W → ℝ} {S : Set W} (hne : (rayleighDomain M S).Nonempty)
    (hbdd₁ : BddBelow (rayleighSet Q₁ M S)) (hQ : ∀ w ∈ S, 0 < M w → Q₁ w ≤ Q₂ w) :
    rayleighInf Q₁ M S ≤ rayleighInf Q₂ M S :=
  le_rayleighInf_of_forall hne fun w hw hM ↦
    (rayleighInf_le hbdd₁ hw hM).trans (div_le_div_of_nonneg_right (hQ w hw hM) hM.le)

/-- If `w ∈ S` with `0 < M w` minimizes `v ↦ Q v / M v` over `rayleighDomain M S`, then
`rayleighInf Q M S = Q w / M w`. -/
lemma rayleighInf_eq_of_isMin {Q M : W → ℝ} {S : Set W} {w : W} (hw : w ∈ S) (hM : 0 < M w)
    (hmin : ∀ v ∈ S, 0 < M v → Q w / M w ≤ Q v / M v) : rayleighInf Q M S = Q w / M w :=
  le_antisymm
    (rayleighInf_le ((bddBelow_rayleighSet_iff Q M S).mpr
      ⟨Q w / M w, fun v hv hMv ↦ (le_div_iff₀ hMv).mp (hmin v hv hMv)⟩) hw hM)
    (le_rayleighInf_of_forall ⟨w, hw, hM⟩ hmin)

end Core

section DenseCore

variable {W : Type*} [TopologicalSpace W]

/-- If `D ⊆ S` is dense in `S` and `M` is continuous on `S`, then `rayleighDomain M D` is dense
in `rayleighDomain M S`. -/
lemma subset_closure_rayleighDomain_of_subset_closure {M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hM : ContinuousOn M S) :
    rayleighDomain M S ⊆ closure (rayleighDomain M D) := by
  intro w ⟨hwS, hMw⟩
  rw [mem_closure_iff]
  intro U hU hwU
  have hnhds : {v : W | 0 < M v} ∈ 𝓝[S] w := hM w hwS (Ioi_mem_nhds hMw)
  rcases mem_nhdsWithin.mp hnhds with ⟨V, hV, hwV, hSV⟩
  rcases mem_closure_iff.mp (hdense hwS) (U ∩ V) (hU.inter hV) ⟨hwU, hwV⟩ with
    ⟨d, ⟨hdU, hdV⟩, hdD⟩
  exact ⟨d, hdU, hdD, hSV ⟨hdV, hDS hdD⟩⟩

/-- For a dense subset `D ⊆ S` with `M` continuous on `S`, `rayleighDomain M D` is nonempty if
and only if `rayleighDomain M S` is nonempty. -/
lemma rayleighDomain_nonempty_iff_of_subset_closure {M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hM : ContinuousOn M S) :
    (rayleighDomain M D).Nonempty ↔ (rayleighDomain M S).Nonempty :=
  ⟨fun hne ↦ hne.mono (rayleighDomain_mono hDS), fun ⟨w, hw⟩ ↦
    closure_nonempty_iff.mp ⟨w, subset_closure_rayleighDomain_of_subset_closure hDS hdense hM hw⟩⟩

/-- For a dense subset `D ⊆ S` with `Q` and `M` continuous on `S`, the lower bounds of
`rayleighSet Q M D` coincide with the lower bounds of `rayleighSet Q M S`. -/
lemma lowerBounds_rayleighSet_eq_of_subset_closure {Q M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hQ : ContinuousOn Q S) (hM : ContinuousOn M S) :
    lowerBounds (rayleighSet Q M D) = lowerBounds (rayleighSet Q M S) := by
  ext c; simp only [mem_lowerBounds_rayleighSet_iff]
  refine ⟨fun hc w hwS hMw ↦ ?_, fun hc d hdD hMd ↦ hc d (hDS hdD) hMd⟩
  by_contra hlt; push Not at hlt
  have hcont : ContinuousWithinAt (fun v ↦ Q v - c * M v) S w :=
    (hQ w hwS).sub (continuousWithinAt_const.mul (hM w hwS))
  have hnhds₁ : {v : W | Q v - c * M v < 0} ∈ 𝓝[S] w := hcont (Iio_mem_nhds (sub_lt_zero.mpr hlt))
  have hnhds₂ : {v : W | 0 < M v} ∈ 𝓝[S] w := hM w hwS (Ioi_mem_nhds hMw)
  rcases mem_nhdsWithin.mp (Filter.inter_mem hnhds₁ hnhds₂) with ⟨U, hU, hwU, hSU⟩
  rcases mem_closure_iff.mp (hdense hwS) U hU hwU with ⟨d, hdU, hdD⟩
  obtain ⟨hdlt, hdM⟩ := hSU ⟨hdU, hDS hdD⟩
  exact not_lt_of_ge (hc d hdD hdM) (sub_lt_zero.mp hdlt)

/-- Equivalence of `BddBelow` between a dense core `D ⊆ S` and `S` when `Q` and `M` are
continuous on `S`. -/
theorem bddBelow_rayleighSet_iff_of_subset_closure {Q M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hQ : ContinuousOn Q S) (hM : ContinuousOn M S) :
    BddBelow (rayleighSet Q M D) ↔ BddBelow (rayleighSet Q M S) := by
  simp only [BddBelow, lowerBounds_rayleighSet_eq_of_subset_closure hDS hdense hQ hM]

/-- **Dense-core invariance of the Rayleigh infimum**: if `D ⊆ S ⊆ closure D` and `Q`, `M` are
continuous on `S`, then `rayleighInf Q M D = rayleighInf Q M S`. -/
theorem rayleighInf_eq_of_subset_closure {Q M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hQ : ContinuousOn Q S) (hM : ContinuousOn M S) :
    rayleighInf Q M D = rayleighInf Q M S := by
  by_cases hne : (rayleighDomain M S).Nonempty
  · have hneD : (rayleighDomain M D).Nonempty :=
      (rayleighDomain_nonempty_iff_of_subset_closure hDS hdense hM).mpr hne
    by_cases hbdd : BddBelow (rayleighSet Q M S)
    · have hbddD : BddBelow (rayleighSet Q M D) :=
        (bddBelow_rayleighSet_iff_of_subset_closure hDS hdense hQ hM).mpr hbdd
      refine le_antisymm ?_ (rayleighInf_anti hDS hneD hbdd)
      have hmem : rayleighInf Q M D ∈ lowerBounds (rayleighSet Q M S) := by
        rw [← lowerBounds_rayleighSet_eq_of_subset_closure hDS hdense hQ hM]
        exact fun r hr ↦ csInf_le hbddD hr
      exact le_csInf ((rayleighSet_nonempty_iff Q M S).mpr hne) hmem
    · have hnbddD : ¬ BddBelow (rayleighSet Q M D) := fun h ↦
        hbdd ((bddBelow_rayleighSet_iff_of_subset_closure hDS hdense hQ hM).mp h)
      rw [rayleighInf, rayleighInf,
        Real.sInf_of_not_bddBelow hnbddD, Real.sInf_of_not_bddBelow hbdd]
  · have hneD : ¬ (rayleighDomain M D).Nonempty := fun h ↦
      hne ((rayleighDomain_nonempty_iff_of_subset_closure hDS hdense hM).mp h)
    have hD : rayleighSet Q M D = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (mt (rayleighSet_nonempty_iff Q M D).mp hneD)
    have hS : rayleighSet Q M S = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (mt (rayleighSet_nonempty_iff Q M S).mp hne)
    rw [rayleighInf, rayleighInf, hD, hS]

/-- Specialization of dense-core invariance to a dense subset `D` of the whole space `W`. -/
theorem rayleighInf_eq_univ_of_dense {Q M : W → ℝ} {D : Set W}
    (hdense : Dense D) (hQ : Continuous Q) (hM : Continuous M) :
    rayleighInf Q M D = rayleighInf Q M Set.univ :=
  rayleighInf_eq_of_subset_closure (subset_univ D) (by rw [hdense.closure_eq])
    hQ.continuousOn hM.continuousOn

end DenseCore

/-! ### 2. Upper Semicontinuity, Concavity, and Superlevel Sets -/

section Superlevel

variable {Θ W : Type*}

/-- The `lam`-superlevel set `{θ : Θ | lam ≤ rayleighInf (Q θ) M S}` of the Rayleigh envelope. -/
def superlevelSet (Q : Θ → W → ℝ) (M : W → ℝ) (S : Set W) (lam : ℝ) : Set Θ :=
  {θ : Θ | lam ≤ rayleighInf (Q θ) M S}

/-- Unfolded formula for `superlevelSet Q M S lam`. -/
lemma superlevelSet_def (Q : Θ → W → ℝ) (M : W → ℝ) (S : Set W) (lam : ℝ) :
    superlevelSet Q M S lam = {θ : Θ | lam ≤ rayleighInf (Q θ) M S} := rfl

/-- Membership characterization for `superlevelSet Q M S lam`. -/
@[simp, grind =]
lemma mem_superlevelSet_iff (Q : Θ → W → ℝ) (M : W → ℝ) (S : Set W) (lam : ℝ) (θ : Θ) :
    θ ∈ superlevelSet Q M S lam ↔ lam ≤ rayleighInf (Q θ) M S := Iff.rfl

/-- Division-free characterization of membership in `superlevelSet Q M S lam` under nonemptiness
and lower-boundedness guards. -/
lemma mem_superlevelSet_iff_forall {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {lam : ℝ} {θ : Θ}
    (hne : (rayleighDomain M S).Nonempty) (hbdd : BddBelow (rayleighSet (Q θ) M S)) :
    θ ∈ superlevelSet Q M S lam ↔ ∀ w ∈ S, 0 < M w → lam * M w ≤ Q θ w :=
  le_rayleighInf_iff hne hbdd lam

/-- Antitonicity of `superlevelSet Q M S` with respect to the threshold `lam`. -/
lemma superlevelSet_anti (Q : Θ → W → ℝ) (M : W → ℝ) (S : Set W) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) : superlevelSet Q M S lam₂ ⊆ superlevelSet Q M S lam₁ :=
  fun _ hθ ↦ h.trans hθ

end Superlevel

section UpperSemicontinuity

variable {Θ W : Type*} [TopologicalSpace Θ]

private lemma upperSemicontinuousOn_div_pos {f : Θ → ℝ} {C : Set Θ} {m : ℝ}
    (hf : UpperSemicontinuousOn f C) (hm : 0 < m) :
    UpperSemicontinuousOn (fun θ ↦ f θ / m) C := fun θ hθ y hy ↦ by
  filter_upwards [hf θ hθ (y * m) ((div_lt_iff₀ hm).mp hy)] with θ' hθ'
  exact (div_lt_iff₀ hm).mpr hθ'

/-- **Upper semicontinuity on a subset**: if `θ ↦ Q θ w` is upper semicontinuous on `C` for every
`w ∈ rayleighDomain M S` and the Rayleigh set is bounded below at every `θ ∈ C`, then
`θ ↦ rayleighInf (Q θ) M S` is upper semicontinuous on `C`. -/
theorem upperSemicontinuousOn_rayleighInf {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {C : Set Θ}
    (hbdd : ∀ θ ∈ C, BddBelow (rayleighSet (Q θ) M S))
    (husc : ∀ w ∈ S, 0 < M w → UpperSemicontinuousOn (fun θ ↦ Q θ w) C) :
    UpperSemicontinuousOn (fun θ ↦ rayleighInf (Q θ) M S) C := by
  have heq : (fun θ ↦ rayleighInf (Q θ) M S) =
      fun θ ↦ ⨅ w : rayleighDomain M S, Q θ w.1 / M w.1 :=
    funext fun θ ↦ rayleighInf_eq_iInf_subtype (Q θ) M S
  rw [heq]
  refine upperSemicontinuousOn_ciInf (fun θ hθ ↦ ?_) fun w ↦
    upperSemicontinuousOn_div_pos (husc w.1 w.2.1 w.2.2) w.2.2
  simpa only [rayleighSet, rayleighQuotient, Set.image_eq_range] using hbdd θ hθ

/-- **Global upper semicontinuity**: if `θ ↦ Q θ w` is continuous for each `w ∈ rayleighDomain M S`
and the Rayleigh set is bounded below at every `θ`, then `θ ↦ rayleighInf (Q θ) M S` is upper
semicontinuous on `Θ`. -/
theorem upperSemicontinuous_rayleighInf {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hcont : ∀ w ∈ S, 0 < M w → Continuous (fun θ ↦ Q θ w)) :
    UpperSemicontinuous (fun θ ↦ rayleighInf (Q θ) M S) := by
  rw [← upperSemicontinuousOn_univ_iff]
  exact upperSemicontinuousOn_rayleighInf (fun θ _ ↦ hbdd θ)
    fun w hw hM ↦ (hcont w hw hM).continuousOn.upperSemicontinuousOn

/-- Strict sublevel sets `{θ | rayleighInf (Q θ) M S < τ}` are open. -/
theorem isOpen_sublevel_rayleighInf {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hcont : ∀ w ∈ S, 0 < M w → Continuous (fun θ ↦ Q θ w)) (τ : ℝ) :
    IsOpen {θ : Θ | rayleighInf (Q θ) M S < τ} :=
  upperSemicontinuous_iff_isOpen_preimage.mp (upperSemicontinuous_rayleighInf hbdd hcont) τ

/-- Superlevel sets `{θ | lam ≤ rayleighInf (Q θ) M S}` are closed. -/
theorem isClosed_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hcont : ∀ w ∈ S, 0 < M w → Continuous (fun θ ↦ Q θ w)) (lam : ℝ) :
    IsClosed (superlevelSet Q M S lam) :=
  upperSemicontinuous_iff_isClosed_preimage.mp (upperSemicontinuous_rayleighInf hbdd hcont) lam

/-- Relative closedness of `C ∩ superlevelSet Q M S lam` when `C` is closed and `Q · w` is
upper semicontinuous on `C`. -/
theorem isClosed_inter_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {C : Set Θ}
    (hC : IsClosed C) (hbdd : ∀ θ ∈ C, BddBelow (rayleighSet (Q θ) M S))
    (husc : ∀ w ∈ S, 0 < M w → UpperSemicontinuousOn (fun θ ↦ Q θ w) C) (lam : ℝ) :
    IsClosed (C ∩ superlevelSet Q M S lam) := by
  rcases upperSemicontinuousOn_iff_preimage_Ici.mp
    (upperSemicontinuousOn_rayleighInf hbdd husc) lam with ⟨F, hF, hFeq⟩
  change IsClosed (C ∩ (fun θ ↦ rayleighInf (Q θ) M S) ⁻¹' Set.Ici lam)
  rw [hFeq]
  exact hC.inter hF

end UpperSemicontinuity

section Concavity

variable {Θ W : Type*} [AddCommMonoid Θ] [Module ℝ Θ]

/-- **Concavity of the Rayleigh envelope**: if `θ ↦ Q θ w` is concave on a convex set `C` for
every `w ∈ rayleighDomain M S`, then `θ ↦ rayleighInf (Q θ) M S` is concave on `C`. -/
theorem concaveOn_rayleighInf {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {C : Set Θ}
    (hC : Convex ℝ C) (hne : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ ∈ C, BddBelow (rayleighSet (Q θ) M S))
    (hconc : ∀ w ∈ S, 0 < M w → ConcaveOn ℝ C (fun θ ↦ Q θ w)) :
    ConcaveOn ℝ C (fun θ ↦ rayleighInf (Q θ) M S) := by
  refine ⟨hC, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ le_rayleighInf_of_forall hne fun w hw hM ↦ ?_⟩
  have h1 := rayleighInf_le (hbdd θ₁ h₁) hw hM
  have h2 := rayleighInf_le (hbdd θ₂ h₂) hw hM
  have hc := (hconc w hw hM).2 h₁ h₂ ha hb hab
  calc
    a • rayleighInf (Q θ₁) M S + b • rayleighInf (Q θ₂) M S
        = a * rayleighInf (Q θ₁) M S + b * rayleighInf (Q θ₂) M S := rfl
    _ ≤ a * (Q θ₁ w / M w) + b * (Q θ₂ w / M w) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a * Q θ₁ w + b * Q θ₂ w) / M w := by ring
    _ ≤ Q (a • θ₁ + b • θ₂) w / M w := div_le_div_of_nonneg_right hc hM.le

/-- **Affine-family concavity**: if `Q θ w = Q₀ w + Q₁ θ w` with `Q₁` linear in `θ`, then the
Rayleigh infimum envelope is concave on all of `Θ`. -/
theorem concaveOn_rayleighInf_of_affine {Q₀ : W → ℝ} (Q₁ : Θ →ₗ[ℝ] W → ℝ) {M : W → ℝ} {S : Set W}
    (hne : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ, BddBelow (rayleighSet (fun w ↦ Q₀ w + Q₁ θ w) M S)) :
    ConcaveOn ℝ Set.univ (fun θ ↦ rayleighInf (fun w ↦ Q₀ w + Q₁ θ w) M S) := by
  refine concaveOn_rayleighInf convex_univ hne (fun θ _ ↦ hbdd θ) fun w _ _ ↦
    ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ hab ↦ ?_⟩
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq : a * Q₀ w + b * Q₀ w = Q₀ w := by rw [← add_mul, hab, one_mul]
  linarith

/-- Convexity of the restricted superlevel set `C ∩ superlevelSet Q M S lam`. -/
theorem convex_inter_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {C : Set Θ}
    (hC : Convex ℝ C) (hne : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ ∈ C, BddBelow (rayleighSet (Q θ) M S))
    (hconc : ∀ w ∈ S, 0 < M w → ConcaveOn ℝ C (fun θ ↦ Q θ w)) (lam : ℝ) :
    Convex ℝ (C ∩ superlevelSet Q M S lam) :=
  (concaveOn_rayleighInf hC hne hbdd hconc).convex_ge lam

/-- Convexity of the global superlevel set `superlevelSet Q M S lam`. -/
theorem convex_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    (hne : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hconc : ∀ w ∈ S, 0 < M w → ConcaveOn ℝ Set.univ (fun θ ↦ Q θ w)) (lam : ℝ) :
    Convex ℝ (superlevelSet Q M S lam) := by
  simpa only [Set.univ_inter] using
    convex_inter_superlevelSet convex_univ hne (fun θ _ ↦ hbdd θ) hconc lam

end Concavity

/-! ### 3. Hilbert-Space Metric Projection onto Superlevel Sets (IOP) -/

section HilbertProjection

variable {W : Type*}

section BoundaryAttainment

variable {Θ : Type*} [NormedAddCommGroup Θ]

private lemma norm_eq_iInf_iff_forall_norm_le {K : Set Θ} {u v : Θ} (hv : v ∈ K) :
    (‖u - v‖ = ⨅ w : K, ‖u - w‖) ↔ ∀ w ∈ K, ‖v - u‖ ≤ ‖w - u‖ := by
  have : Nonempty K := ⟨⟨v, hv⟩⟩
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖u - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  refine ⟨fun heq w hw ↦ ?_, fun hle ↦ le_antisymm (le_ciInf fun w ↦ ?_) (ciInf_le hbdd ⟨v, hv⟩)⟩
  · rw [norm_sub_rev v u, norm_sub_rev w u, heq]; exact ciInf_le hbdd ⟨w, hw⟩
  · rw [norm_sub_rev u v, norm_sub_rev u w.1]; exact hle w.1 w.2

variable [NormedSpace ℝ Θ]

/-- **Boundary attainment for closest points in a concave superlevel set**: in any real normed
space, if `θ ↦ rayleighInf (Q θ) M S` is concave on a convex set `C`, `θ₀ ∈ C` violates the
threshold (`rayleighInf (Q θ₀) M S < lam`), and `θStar ∈ C ∩ superlevelSet Q M S lam` minimizes
`‖· - θ₀‖` over `C ∩ superlevelSet Q M S lam`, then the spectral constraint is active at `θStar`:
`rayleighInf (Q θStar) M S = lam`. -/
theorem rayleighInf_eq_of_bestApprox_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    {C : Set Θ} {lam : ℝ} {θ₀ θStar : Θ}
    (hconc : ConcaveOn ℝ C (fun θ ↦ rayleighInf (Q θ) M S))
    (hθ₀C : θ₀ ∈ C) (hθ₀ : rayleighInf (Q θ₀) M S < lam)
    (hθStarC : θStar ∈ C) (hθStar : θStar ∈ superlevelSet Q M S lam)
    (hmin : ∀ θ ∈ C ∩ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖) :
    rayleighInf (Q θStar) M S = lam := by
  refine le_antisymm ?_ hθStar
  by_contra hgt; push Not at hgt
  set f : Θ → ℝ := fun θ ↦ rayleighInf (Q θ) M S
  have hden : 0 < f θStar - f θ₀ := by linarith
  set t : ℝ := (lam - f θ₀) / (f θStar - f θ₀)
  have ht_pos : 0 < t := div_pos (by linarith) hden
  have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
  set θ' : Θ := (1 - t) • θ₀ + t • θStar
  have hθ'C : θ' ∈ C := hconc.1 hθ₀C hθStarC (by linarith) ht_pos.le (by ring)
  have hθ'sup : θ' ∈ superlevelSet Q M S lam := by
    have hc := hconc.2 hθ₀C hθStarC (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    have hval : (1 - t) * f θ₀ + t * f θStar = lam := by
      have hne : f θStar - f θ₀ ≠ 0 := ne_of_gt hden
      simp only [t]; field_simp; ring
    exact hval ▸ hc
  have hdiff : θ' - θ₀ = t • (θStar - θ₀) := by simp only [θ', sub_smul, one_smul, smul_sub]; abel
  have hnorm_pos : 0 < ‖θStar - θ₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by subst h; linarith)
  have hlt_norm : ‖θ' - θ₀‖ < ‖θStar - θ₀‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_lt_of_lt_one_left hnorm_pos ht_lt
  exact not_lt_of_ge (hmin θ' ⟨hθ'C, hθ'sup⟩) hlt_norm

end BoundaryAttainment

section InnerProductProjection

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Variational inequality characterization** of best approximations onto a convex Rayleigh
superlevel set in a real inner product space. -/
theorem isBestApprox_superlevelSet_iff_inner_le_zero {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W}
    {lam : ℝ} (hconv : Convex ℝ (superlevelSet Q M S lam)) {θ₀ θStar : Θ}
    (hθStar : θStar ∈ superlevelSet Q M S lam) :
    (∀ θ ∈ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖) ↔
      ∀ θ ∈ superlevelSet Q M S lam, ⟪θ₀ - θStar, θ - θStar⟫_ℝ ≤ 0 := by
  rw [← norm_eq_iInf_iff_forall_norm_le hθStar, norm_eq_iInf_iff_real_inner_le_zero hconv hθStar]

/-- **Pythagorean quadratic-growth inequality** for a best approximation onto a convex Rayleigh
superlevel set: `‖θ₀ - θStar‖ ^ 2 + ‖θ - θStar‖ ^ 2 ≤ ‖θ₀ - θ‖ ^ 2` for every feasible `θ`. -/
theorem norm_sq_add_le_norm_sq_of_isBestApprox_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ}
    {S : Set W} {lam : ℝ} (hconv : Convex ℝ (superlevelSet Q M S lam)) {θ₀ θStar : Θ}
    (hθStar : θStar ∈ superlevelSet Q M S lam)
    (hmin : ∀ θ ∈ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖)
    {θ : Θ} (hθ : θ ∈ superlevelSet Q M S lam) :
    ‖θ₀ - θStar‖ ^ 2 + ‖θ - θStar‖ ^ 2 ≤ ‖θ₀ - θ‖ ^ 2 := by
  have hvi := (isBestApprox_superlevelSet_iff_inner_le_zero hconv hθStar).mp hmin θ hθ
  have hsub : θ₀ - θ = (θ₀ - θStar) - (θ - θStar) := by abel
  have hexp := norm_sub_sq_real (θ₀ - θStar) (θ - θStar)
  rw [← hsub] at hexp; linarith

variable [CompleteSpace Θ]

/-- **IOP existence and uniqueness (Hilbert projection onto superlevel sets)**: on a real Hilbert
space `Θ`, if `Q θ w` is continuous and concave in `θ` and `superlevelSet Q M S lam` is nonempty,
then every `θ₀ : Θ` admits a unique best approximation `θStar ∈ superlevelSet Q M S lam` minimizing
`‖θ - θ₀‖`. -/
theorem existsUnique_bestApprox_superlevelSet {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {lam : ℝ}
    (hne_dom : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hcont : ∀ w ∈ S, 0 < M w → Continuous (fun θ ↦ Q θ w))
    (hconc : ∀ w ∈ S, 0 < M w → ConcaveOn ℝ Set.univ (fun θ ↦ Q θ w))
    (hne_sup : (superlevelSet Q M S lam).Nonempty) (θ₀ : Θ) :
    ∃! θStar : Θ, θStar ∈ superlevelSet Q M S lam ∧
      ∀ θ ∈ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖ := by
  have hclosed : IsClosed (superlevelSet Q M S lam) := isClosed_superlevelSet hbdd hcont lam
  have hconv : Convex ℝ (superlevelSet Q M S lam) := convex_superlevelSet hne_dom hbdd hconc lam
  obtain ⟨θStar, hθStar, hnorm⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne_sup hclosed.isComplete hconv θ₀
  have hmin : ∀ θ ∈ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖ :=
    (norm_eq_iInf_iff_forall_norm_le hθStar).mp hnorm
  refine ⟨θStar, ⟨hθStar, hmin⟩, fun θ' ⟨hθ', hmin'⟩ ↦ ?_⟩
  have hpyth := norm_sq_add_le_norm_sq_of_isBestApprox_superlevelSet hconv hθStar hmin hθ'
  have hle : ‖θ₀ - θ'‖ ≤ ‖θ₀ - θStar‖ := by
    rw [norm_sub_rev θ₀ θ', norm_sub_rev θ₀ θStar]; exact hmin' θStar hθStar
  have hsq : ‖θ₀ - θ'‖ ^ 2 ≤ ‖θ₀ - θStar‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (θ₀ - θ'), norm_nonneg (θ₀ - θStar)]) hle
  have hn0 : ‖θ' - θStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (θ' - θStar)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-- **IOP projection with active-constraint characterization**: when `θ₀ ∉ superlevelSet Q M S lam`,
the unique Hilbert-space projection `θStar ∈ superlevelSet Q M S lam` satisfies the variational
inequality and attains the exact boundary value `rayleighInf (Q θStar) M S = lam`. -/
theorem existsUnique_bestApprox_superlevelSet_eq {Q : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {lam : ℝ}
    (hne_dom : (rayleighDomain M S).Nonempty)
    (hbdd : ∀ θ, BddBelow (rayleighSet (Q θ) M S))
    (hcont : ∀ w ∈ S, 0 < M w → Continuous (fun θ ↦ Q θ w))
    (hconc : ∀ w ∈ S, 0 < M w → ConcaveOn ℝ Set.univ (fun θ ↦ Q θ w))
    (hne_sup : (superlevelSet Q M S lam).Nonempty) {θ₀ : Θ}
    (hnot : θ₀ ∉ superlevelSet Q M S lam) :
    ∃! θStar : Θ, θStar ∈ superlevelSet Q M S lam ∧
      (∀ θ ∈ superlevelSet Q M S lam, ‖θStar - θ₀‖ ≤ ‖θ - θ₀‖) ∧
      (∀ θ ∈ superlevelSet Q M S lam, ⟪θ₀ - θStar, θ - θStar⟫_ℝ ≤ 0) ∧
      rayleighInf (Q θStar) M S = lam := by
  have hconv : Convex ℝ (superlevelSet Q M S lam) := convex_superlevelSet hne_dom hbdd hconc lam
  have hconc_inf : ConcaveOn ℝ Set.univ (fun θ ↦ rayleighInf (Q θ) M S) :=
    concaveOn_rayleighInf convex_univ hne_dom (fun θ _ ↦ hbdd θ) hconc
  obtain ⟨θStar, ⟨hθStar, hmin⟩, huniq⟩ :=
    existsUnique_bestApprox_superlevelSet hne_dom hbdd hcont hconc hne_sup θ₀
  have hvi : ∀ θ ∈ superlevelSet Q M S lam, ⟪θ₀ - θStar, θ - θStar⟫_ℝ ≤ 0 :=
    (isBestApprox_superlevelSet_iff_inner_le_zero hconv hθStar).mp hmin
  have heq : rayleighInf (Q θStar) M S = lam :=
    rayleighInf_eq_of_bestApprox_superlevelSet hconc_inf (mem_univ θ₀)
      (lt_of_not_ge hnot) (mem_univ θStar) hθStar (fun θ hθ ↦ hmin θ hθ.2)
  exact ⟨θStar, ⟨hθStar, hmin, hvi, heq⟩, fun θ' ⟨hθ', hmin', _, _⟩ ↦ huniq θ' ⟨hθ', hmin'⟩⟩

end InnerProductProjection

end HilbertProjection

/-! ### 4. Danskin / Envelope Gâteaux Differentiability under Simplicity -/

section Danskin

section MinimizerPredicates

variable {W : Type*}

/-- `u₀` is a Rayleigh minimizer for `(Q, M)` on `S` if `u₀ ∈ S`, `0 < M u₀`, and
`Q u₀ / M u₀ = rayleighInf Q M S`. -/
def IsRayleighMinimizer (Q M : W → ℝ) (S : Set W) (u₀ : W) : Prop :=
  u₀ ∈ S ∧ 0 < M u₀ ∧ Q u₀ / M u₀ = rayleighInf Q M S

/-- Unfolded characterization of `IsRayleighMinimizer Q M S u₀`. -/
@[simp, grind =]
lemma isRayleighMinimizer_iff (Q M : W → ℝ) (S : Set W) (u₀ : W) :
    IsRayleighMinimizer Q M S u₀ ↔ u₀ ∈ S ∧ 0 < M u₀ ∧ Q u₀ / M u₀ = rayleighInf Q M S := Iff.rfl

variable [SMul ℝ W]

/-- `u₀` is a projectively unique (simple) Rayleigh minimizer for `(Q, M)` on `S` if it is a
Rayleigh minimizer and every other Rayleigh minimizer in `rayleighDomain M S` is a nonzero scalar
multiple of `u₀`. -/
def IsSimpleRayleighMinimizer (Q M : W → ℝ) (S : Set W) (u₀ : W) : Prop :=
  IsRayleighMinimizer Q M S u₀ ∧
    ∀ v ∈ S, 0 < M v → Q v / M v = rayleighInf Q M S → ∃ c : ℝ, c ≠ 0 ∧ v = c • u₀

/-- Unfolded characterization of `IsSimpleRayleighMinimizer Q M S u₀`. -/
@[simp, grind =]
lemma isSimpleRayleighMinimizer_iff (Q M : W → ℝ) (S : Set W) (u₀ : W) :
    IsSimpleRayleighMinimizer Q M S u₀ ↔
      IsRayleighMinimizer Q M S u₀ ∧
        ∀ v ∈ S, 0 < M v → Q v / M v = rayleighInf Q M S → ∃ c : ℝ, c ≠ 0 ∧ v = c • u₀ := Iff.rfl

/-- A functional `f : W → ℝ` is positively homogeneous of degree `2` on `S` under nonzero real
scalars if `f (c • w) = c ^ 2 * f w` for all `c ≠ 0` and `w ∈ S`. -/
def IsHomogTwoOn (f : W → ℝ) (S : Set W) : Prop :=
  ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, f (c • w) = c ^ 2 * f w

/-- Unfolded characterization of `IsHomogTwoOn f S`. -/
@[simp, grind =]
lemma isHomogTwoOn_iff (f : W → ℝ) (S : Set W) :
    IsHomogTwoOn f S ↔ ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, f (c • w) = c ^ 2 * f w := Iff.rfl

/-- Scale invariance of the Rayleigh quotient `Q (c • w) / M (c • w) = Q w / M w` for nonzero
`c : ℝ` when both `Q` and `M` are homogeneous of degree `2` on `S`. -/
lemma rayleighQuotient_smul_of_isHomogTwoOn {Q M : W → ℝ} {S : Set W}
    (hQ : IsHomogTwoOn Q S) (hM : IsHomogTwoOn M S) {c : ℝ} (hc : c ≠ 0) {w : W} (hw : w ∈ S) :
    Q (c • w) / M (c • w) = Q w / M w := by
  rw [hQ c hc w hw, hM c hc w hw, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private lemma normalize_unitSphere {M : W → ℝ} {S : Set W}
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S) (hM : IsHomogTwoOn M S)
    {w : W} (hw : w ∈ S) (hMw : 0 < M w) :
    (Real.sqrt (M w))⁻¹ • w ∈ S ∧ M ((Real.sqrt (M w))⁻¹ • w) = 1 := by
  have hr : (Real.sqrt (M w))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hMw))
  refine ⟨hS _ hr w hw, ?_⟩
  rw [hM _ hr w hw, inv_pow, Real.sq_sqrt hMw.le, inv_mul_cancel₀ (ne_of_gt hMw)]

end MinimizerPredicates

section UnitCharacterization

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- For 2-homogeneous `(Q, M)` on a scalar-invariant cone `S`, projective simplicity of a
normalized minimizer (`M u₀ = 1`) is equivalent to uniqueness up to sign `± u₀` on the
`M`-unit sphere `{v ∈ S | M v = 1}`. -/
theorem isSimpleRayleighMinimizer_iff_unit {Q M : W → ℝ} {S : Set W} {u₀ : W}
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S)
    (hQ : IsHomogTwoOn Q S) (hM : IsHomogTwoOn M S)
    (hu₀ : IsRayleighMinimizer Q M S u₀) (hMu₀ : M u₀ = 1) :
    IsSimpleRayleighMinimizer Q M S u₀ ↔
      ∀ v ∈ S, M v = 1 → Q v = rayleighInf Q M S → v = u₀ ∨ v = -u₀ := by
  constructor
  · intro hsimple v hvS hMv hQv
    obtain ⟨c, hc, rfl⟩ := hsimple.2 v hvS (by linarith) (by rw [hMv, div_one]; exact hQv)
    have hcsq : c ^ 2 = 1 := by have h1 := hM c hc u₀ hu₀.1; rw [hMu₀, mul_one] at h1; linarith
    rcases sq_eq_one_iff.mp hcsq with rfl | rfl
    · left; exact one_smul ℝ u₀
    · right; exact neg_one_smul ℝ u₀
  · refine fun hunit ↦ ⟨hu₀, fun v hvS hMv hQv ↦ ?_⟩
    set r : ℝ := Real.sqrt (M v)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMv)
    obtain ⟨hwS, hMw⟩ := normalize_unitSphere hS hM hvS hMv
    have hQw : Q (r⁻¹ • v) = rayleighInf Q M S := by
      have h1 := rayleighQuotient_smul_of_isHomogTwoOn hQ hM (inv_ne_zero hr_ne) hvS
      rw [hMw, div_one] at h1; exact h1.trans hQv
    rcases hunit (r⁻¹ • v) hwS hMw hQw with hw_eq | hw_eq
    · exact ⟨r, hr_ne, by rw [← hw_eq, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]⟩
    · exact ⟨-r, neg_ne_zero.mpr hr_ne, by
        rw [neg_smul, ← smul_neg, ← hw_eq, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]⟩

end UnitCharacterization

section OneParameterPencil

variable {W : Type*}

/-- Upper bound on the forward difference quotient of an affine Rayleigh pencil at any minimizer
`u₀`: for `t > 0`, `(Φ t - Φ 0) / t ≤ P u₀ / M u₀`. -/
theorem rayleighInf_pencil_sub_div_le_of_pos {Q₀ P M : W → ℝ} {S : Set W} {u₀ : W}
    (hu₀ : IsRayleighMinimizer Q₀ M S u₀) {t : ℝ} (ht : 0 < t)
    (hbdd : BddBelow (rayleighSet (fun w ↦ Q₀ w + t * P w) M S)) :
    (rayleighInf (fun w ↦ Q₀ w + t * P w) M S - rayleighInf Q₀ M S) / t ≤ P u₀ / M u₀ := by
  have hle := rayleighInf_le hbdd hu₀.1 hu₀.2.1
  rw [add_div, mul_div_assoc, hu₀.2.2] at hle
  exact (div_le_iff₀ ht).mpr (by linarith)

/-- Lower bound on the backward difference quotient of an affine Rayleigh pencil at any minimizer
`u₀`: for `t < 0`, `P u₀ / M u₀ ≤ (Φ t - Φ 0) / t`. -/
theorem le_rayleighInf_pencil_sub_div_of_neg {Q₀ P M : W → ℝ} {S : Set W} {u₀ : W}
    (hu₀ : IsRayleighMinimizer Q₀ M S u₀) {t : ℝ} (ht : t < 0)
    (hbdd : BddBelow (rayleighSet (fun w ↦ Q₀ w + t * P w) M S)) :
    P u₀ / M u₀ ≤ (rayleighInf (fun w ↦ Q₀ w + t * P w) M S - rayleighInf Q₀ M S) / t := by
  have hle := rayleighInf_le hbdd hu₀.1 hu₀.2.1
  rw [add_div, mul_div_assoc, hu₀.2.2] at hle
  exact (le_div_iff_of_neg ht).mpr (by linarith)

private lemma bddBelow_pencil_of_form_bound {Q₀ P M : W → ℝ} {S : Set W} {a b : ℝ}
    (hbdd₀ : BddBelow (rayleighSet Q₀ M S))
    (hbound : ∀ w ∈ S, 0 < M w → |P w| ≤ a * Q₀ w + b * M w) {t : ℝ} (hta : |t| * a ≤ 1) :
    BddBelow (rayleighSet (fun w ↦ Q₀ w + t * P w) M S) := by
  rw [bddBelow_rayleighSet_iff]
  refine ⟨(1 - |t| * a) * rayleighInf Q₀ M S - |t| * b, fun w hw hM ↦ ?_⟩
  have hQ₀ := rayleighInf_mul_le hbdd₀ hw hM
  have htp : -(|t| * |P w|) ≤ t * P w := by
    have h1 : -(t * P w) ≤ |t * P w| := neg_le_abs _; rw [abs_mul] at h1; linarith
  have hP := mul_le_mul_of_nonneg_left (hbound w hw hM) (abs_nonneg t)
  have h1 := mul_le_mul_of_nonneg_left hQ₀ (by linarith : 0 ≤ 1 - |t| * a)
  nlinarith

/-- **Danskin / envelope Gâteaux differentiability (abstract minimizing-sequence form)**:
suppose `u₀` minimizes `Q₀ / M` on `S`, `P` is relatively form-bounded with respect to `(Q₀, M)`
(`|P w| ≤ a * Q₀ w + b * M w`), and every minimizing sequence `u n ∈ rayleighDomain M S` for
`(Q₀, M, S)` admits a subsequence along which `P (u (φ n)) / M (u (φ n)) → P u₀ / M u₀`. Then
`t ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S` is differentiable at `0` with derivative
`P u₀ / M u₀`. -/
theorem hasDerivAt_rayleighInf_pencil {Q₀ P M : W → ℝ} {S : Set W} {u₀ : W}
    (hu₀ : IsRayleighMinimizer Q₀ M S u₀) (hbdd₀ : BddBelow (rayleighSet Q₀ M S))
    (hbound : ∃ a b : ℝ, 0 ≤ a ∧ ∀ w ∈ S, 0 < M w → |P w| ≤ a * Q₀ w + b * M w)
    (hseq : ∀ u : ℕ → W, (∀ n, u n ∈ S ∧ 0 < M (u n)) →
      Tendsto (fun n ↦ Q₀ (u n) / M (u n)) atTop (𝓝 (rayleighInf Q₀ M S)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ P (u (φ n)) / M (u (φ n))) atTop (𝓝 (P u₀ / M u₀))) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S) (P u₀ / M u₀) 0 := by
  classical
  set Φ : ℝ → ℝ := fun t ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S
  set d₀ : ℝ := P u₀ / M u₀
  have hΦ0 : Φ 0 = rayleighInf Q₀ M S := by simp only [Φ, zero_mul, add_zero]
  rw [hasDerivAt_iff_tendsto_slope_zero,
    show (fun t : ℝ ↦ t⁻¹ • (Φ (0 + t) - Φ 0)) = fun t ↦ (Φ t - Φ 0) / t by
      ext t; simp only [zero_add, smul_eq_mul, div_eq_inv_mul]]
  obtain ⟨a, b, ha, hbound_ab⟩ := hbound
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ n : ℕ, ∃ t : ℝ, t ≠ 0 ∧ |t| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |(Φ t - Φ 0) / t - d₀| :=
    fun n ↦ by
      obtain ⟨t, htne, htdist, htge⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨t, htne, by simpa [Real.dist_eq] using htdist, by simpa [Real.dist_eq] using htge⟩
  choose t ht_ne ht_lt ht_bad using hex
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using (ht_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n in atTop, |t n| * a ≤ 1 / 2 := by
    have hmul : Tendsto (fun n ↦ |t n| * a) atTop (𝓝 0) := by
      simpa using (ht_zero.abs).mul_const a
    exact hmul.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbdd_t : ∀ᶠ n in atTop, BddBelow (rayleighSet (fun w ↦ Q₀ w + t n * P w) M S) :=
    hsmall.mono fun _ hn ↦ bddBelow_pencil_of_form_bound hbdd₀ hbound_ab (hn.trans (by norm_num))
  have hex_u : ∀ n : ℕ, ∃ w ∈ S, 0 < M w ∧
      (BddBelow (rayleighSet (fun v ↦ Q₀ v + t n * P v) M S) →
        (Q₀ w + t n * P w) / M w < Φ (t n) + (t n) ^ 2) := fun n ↦ by
    by_cases hb : BddBelow (rayleighSet (fun v ↦ Q₀ v + t n * P v) M S)
    · obtain ⟨w, hwS, hMw, hwlt⟩ := (rayleighInf_lt_iff ⟨u₀, hu₀.1, hu₀.2.1⟩ hb).mp
        (lt_add_of_pos_right (Φ (t n)) (sq_pos_of_ne_zero (ht_ne n)))
      exact ⟨w, hwS, hMw, fun _ ↦ hwlt⟩
    · exact ⟨u₀, hu₀.1, hu₀.2.1, fun h ↦ (hb h).elim⟩
  choose u huS huM hu_approx using hex_u
  have hmin_seq : Tendsto (fun n ↦ Q₀ (u n) / M (u n)) atTop (𝓝 (rayleighInf Q₀ M S)) := by
    have hnum : Tendsto (fun n ↦ rayleighInf Q₀ M S + |t n| * (|d₀| + b) + (t n) ^ 2)
        atTop (𝓝 (rayleighInf Q₀ M S + |0| * (|d₀| + b) + (0 : ℝ) ^ 2)) :=
      (tendsto_const_nhds.add ((ht_zero.abs).mul_const (|d₀| + b))).add (ht_zero.pow 2)
    have hden : Tendsto (fun n ↦ 1 - |t n| * a) atTop (𝓝 (1 - |0| * a)) :=
      tendsto_const_nhds.sub ((ht_zero.abs).mul_const a)
    have hupper_tend : Tendsto (fun n ↦
        (rayleighInf Q₀ M S + |t n| * (|d₀| + b) + (t n) ^ 2) / (1 - |t n| * a))
        atTop (𝓝 (rayleighInf Q₀ M S)) := by
      simpa only [Pi.div_def, abs_zero, zero_mul, add_zero, zero_pow two_ne_zero, sub_zero,
        div_one] using hnum.div hden (by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (Eventually.of_forall fun n ↦ rayleighInf_le hbdd₀ (huS n) (huM n)) ?_
    filter_upwards [hsmall, hbdd_t] with n hsm hb
    have h1 := hu_approx n hb; rw [add_div, mul_div_assoc] at h1
    have h2 : Φ (t n) ≤ rayleighInf Q₀ M S + t n * d₀ := by
      have hle := rayleighInf_le hb hu₀.1 hu₀.2.1; rwa [add_div, mul_div_assoc, hu₀.2.2] at hle
    have h3 : t n * d₀ ≤ |t n| * |d₀| := by simpa only [abs_mul] using le_abs_self (t n * d₀)
    have hP_div : |P (u n) / M (u n)| ≤ a * (Q₀ (u n) / M (u n)) + b := by
      rw [abs_div, abs_of_pos (huM n), div_le_iff₀ (huM n)]
      have hbd := hbound_ab (u n) (huS n) (huM n)
      have hrw : (a * (Q₀ (u n) / M (u n)) + b) * M (u n) = a * Q₀ (u n) + b * M (u n) := by
        field_simp [ne_of_gt (huM n)]
      linarith
    have htp : -(|t n| * (a * (Q₀ (u n) / M (u n)) + b)) ≤ t n * (P (u n) / M (u n)) := by
      have h4 : -(t n * (P (u n) / M (u n))) ≤ |t n| * |P (u n) / M (u n)| := by
        simpa only [abs_mul] using neg_le_abs (t n * (P (u n) / M (u n)))
      have h5 := mul_le_mul_of_nonneg_left hP_div (abs_nonneg (t n)); linarith
    refine (le_div_iff₀ (by linarith : 0 < 1 - |t n| * a)).mpr ?_; nlinarith
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hseq u (fun n ↦ ⟨huS n, huM n⟩) hmin_seq
  have hdiff_zero : Tendsto (fun k ↦ |P (u (φ k)) / M (u (φ k)) - d₀| + |t (φ k)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |P (u (φ k)) / M (u (φ k)) - d₀|) atTop (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hφ_tend
    simpa only [add_zero, abs_zero, Function.comp_apply] using
      h1.add (ht_zero.comp hφ_mono.tendsto_atTop).abs
  obtain ⟨k, hk_lt, hk_bdd⟩ := ((hdiff_zero.eventually (Iio_mem_nhds hε)).and
    (hφ_mono.tendsto_atTop.eventually hbdd_t)).exists
  have hQ₀_le : Φ 0 ≤ Q₀ (u (φ k)) / M (u (φ k)) :=
    hΦ0 ▸ rayleighInf_le hbdd₀ (huS (φ k)) (huM (φ k))
  have happrox := hu_approx (φ k) hk_bdd; rw [add_div, mul_div_assoc] at happrox
  have hbound_k : |(Φ (t (φ k)) - Φ 0) / t (φ k) - d₀| ≤
      |P (u (φ k)) / M (u (φ k)) - d₀| + |t (φ k)| := by
    rcases lt_or_gt_of_ne (ht_ne (φ k)) with hneg | hpos
    · have hlower : d₀ ≤ (Φ (t (φ k)) - Φ 0) / t (φ k) :=
        hΦ0 ▸ le_rayleighInf_pencil_sub_div_of_neg hu₀ hneg hk_bdd
      have hupper : (Φ (t (φ k)) - Φ 0) / t (φ k) < P (u (φ k)) / M (u (φ k)) - t (φ k) :=
        (div_lt_iff_of_neg hneg).mpr (by nlinarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hlower), abs_of_neg hneg]
      linarith [le_abs_self (P (u (φ k)) / M (u (φ k)) - d₀)]
    · have hupper : (Φ (t (φ k)) - Φ 0) / t (φ k) ≤ d₀ :=
        hΦ0 ▸ rayleighInf_pencil_sub_div_le_of_pos hu₀ hpos hk_bdd
      have hlower : P (u (φ k)) / M (u (φ k)) - t (φ k) < (Φ (t (φ k)) - Φ 0) / t (φ k) :=
        (lt_div_iff₀ hpos).mpr (by nlinarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hupper), abs_of_pos hpos]
      linarith [neg_le_abs (P (u (φ k)) / M (u (φ k)) - d₀)]
  linarith [ht_bad (φ k)]

end OneParameterPencil

section UniqueRayAndCompactSphere

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **Danskin differentiability from projective simplicity and minimizing-sequence compactness**:
if `Q₀, P, M` are 2-homogeneous on a scalar-invariant cone `S`, `u₀` is a simple Rayleigh
minimizer of `(Q₀, M)` on `S`, `P` is relatively form-bounded, and every `M`-normalized minimizing
sequence has a subsequence converging in form value to a minimizer `vLim`, then
`t ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S` is differentiable at `0` with derivative
`P u₀ / M u₀`. -/
theorem hasDerivAt_rayleighInf_pencil_of_unique_ray {Q₀ P M : W → ℝ} {S : Set W} {u₀ : W}
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S)
    (hQ₀ : IsHomogTwoOn Q₀ S) (hP : IsHomogTwoOn P S) (hM : IsHomogTwoOn M S)
    (hsimple : IsSimpleRayleighMinimizer Q₀ M S u₀) (hbdd₀ : BddBelow (rayleighSet Q₀ M S))
    (hbound : ∃ a b : ℝ, 0 ≤ a ∧ ∀ w ∈ S, 0 < M w → |P w| ≤ a * Q₀ w + b * M w)
    (hcomp : ∀ v : ℕ → W, (∀ n, v n ∈ S ∧ M (v n) = 1) →
      Tendsto (fun n ↦ Q₀ (v n)) atTop (𝓝 (rayleighInf Q₀ M S)) →
      ∃ (φ : ℕ → ℕ) (vLim : W), StrictMono φ ∧ vLim ∈ S ∧ 0 < M vLim ∧
        Q₀ vLim / M vLim ≤ rayleighInf Q₀ M S ∧
        Tendsto (fun n ↦ P (v (φ n))) atTop (𝓝 (P vLim / M vLim))) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S) (P u₀ / M u₀) 0 := by
  refine hasDerivAt_rayleighInf_pencil hsimple.1 hbdd₀ hbound fun u hu hmin ↦ ?_
  let c : ℕ → ℝ := fun n ↦ (Real.sqrt (M (u n)))⁻¹
  have hc_ne : ∀ n, c n ≠ 0 := fun n ↦ inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hu n).2))
  let v : ℕ → W := fun n ↦ c n • u n
  have hv : ∀ n, v n ∈ S ∧ M (v n) = 1 := fun n ↦ normalize_unitSphere hS hM (hu n).1 (hu n).2
  have hvQ : ∀ n, Q₀ (v n) = Q₀ (u n) / M (u n) := fun n ↦ by
    simpa only [v, (hv n).2, div_one] using
      rayleighQuotient_smul_of_isHomogTwoOn hQ₀ hM (hc_ne n) (hu n).1
  have hvP : ∀ n, P (v n) = P (u n) / M (u n) := fun n ↦ by
    simpa only [v, (hv n).2, div_one] using
      rayleighQuotient_smul_of_isHomogTwoOn hP hM (hc_ne n) (hu n).1
  obtain ⟨φ, vLim, hφ_mono, hvLimS, hvLimM, hvLim_le, hvLim_tend⟩ :=
    hcomp v hv (by simpa only [hvQ] using hmin)
  obtain ⟨α, hα, rfl⟩ := hsimple.2 vLim hvLimS hvLimM
    (le_antisymm hvLim_le (rayleighInf_le hbdd₀ hvLimS hvLimM))
  rw [rayleighQuotient_smul_of_isHomogTwoOn hP hM hα hsimple.1.1] at hvLim_tend
  exact ⟨φ, hφ_mono, by simpa only [hvP] using hvLim_tend⟩

/-- **Compact-sphere Danskin differentiability**: on a first-countable topological real vector
space `W`, if `Q₀, P, M` are continuous and 2-homogeneous on a scalar-invariant cone `S`, the
`M`-unit sphere `{w ∈ S | M w = 1}` is compact, and `u₀` is a simple Rayleigh minimizer of
`(Q₀, M)` on `S`, then `t ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S` is differentiable at `0`
with derivative `P u₀ / M u₀`. -/
theorem hasDerivAt_rayleighInf_pencil_of_compact_sphere [TopologicalSpace W]
    [FirstCountableTopology W] {Q₀ P M : W → ℝ} {S : Set W} {u₀ : W}
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S)
    (hQ₀ : IsHomogTwoOn Q₀ S) (hP : IsHomogTwoOn P S) (hM : IsHomogTwoOn M S)
    (hQ₀_cont : ContinuousOn Q₀ S) (hP_cont : ContinuousOn P S)
    (hcomp_sph : IsCompact {w ∈ S | M w = 1})
    (hsimple : IsSimpleRayleighMinimizer Q₀ M S u₀) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (fun w ↦ Q₀ w + t * P w) M S) (P u₀ / M u₀) 0 := by
  have hsub : {w ∈ S | M w = 1} ⊆ S := fun _ hw ↦ hw.1
  have hbdd₀ : BddBelow (rayleighSet Q₀ M S) := by
    obtain ⟨c, hc⟩ := (hcomp_sph.image_of_continuousOn (hQ₀_cont.mono hsub)).bddBelow
    rw [bddBelow_rayleighSet_iff]
    refine ⟨c, fun w hw hMw ↦ ?_⟩
    have hr : (Real.sqrt (M w))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hMw))
    have hmem := normalize_unitSphere hS hM hw hMw
    have hcle : c ≤ Q₀ ((Real.sqrt (M w))⁻¹ • w) := hc ⟨_, hmem, rfl⟩
    have hqeq := rayleighQuotient_smul_of_isHomogTwoOn hQ₀ hM hr hw
    rw [hmem.2, div_one] at hqeq
    exact (le_div_iff₀ hMw).mp (hqeq ▸ hcle)
  have hbound : ∃ a b : ℝ, 0 ≤ a ∧ ∀ w ∈ S, 0 < M w → |P w| ≤ a * Q₀ w + b * M w := by
    obtain ⟨B, hB⟩ := (hcomp_sph.image_of_continuousOn
      ((continuous_abs.comp_continuousOn hP_cont).mono hsub)).bddAbove
    refine ⟨0, B, le_rfl, fun w hw hMw ↦ ?_⟩
    rw [zero_mul, zero_add]
    have hr : (Real.sqrt (M w))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hMw))
    have hPle : |P ((Real.sqrt (M w))⁻¹ • w)| ≤ B := hB ⟨_, normalize_unitSphere hS hM hw hMw, rfl⟩
    rw [hP _ hr w hw, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, Real.sq_sqrt hMw.le,
      ← div_eq_inv_mul, div_le_iff₀ hMw] at hPle
    exact hPle
  refine hasDerivAt_rayleighInf_pencil_of_unique_ray hS hQ₀ hP hM hsimple hbdd₀ hbound
    fun v hv hv_min ↦ ?_
  obtain ⟨vLim, hvLim_mem, φ, hφ_mono, hφ_tend⟩ := hcomp_sph.tendsto_subseq hv
  have hwithin : Tendsto (v ∘ φ) atTop (𝓝[S] vLim) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
      (Eventually.of_forall fun n ↦ (hv (φ n)).1)
  have hQ_eq : Q₀ vLim = rayleighInf Q₀ M S :=
    tendsto_nhds_unique ((hQ₀_cont vLim hvLim_mem.1).tendsto.comp hwithin)
      (hv_min.comp hφ_mono.tendsto_atTop)
  refine ⟨φ, vLim, hφ_mono, hvLim_mem.1, by linarith [hvLim_mem.2],
    by rw [hvLim_mem.2, div_one, hQ_eq], ?_⟩
  rw [hvLim_mem.2, div_one]
  exact (hP_cont vLim hvLim_mem.1).tendsto.comp hwithin

end UniqueRayAndCompactSphere

section AffineGateaux

variable {Θ W : Type*} [Add Θ] [SMul ℝ Θ]

private lemma rayleighSet_affine_eq {Q B : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {θ h : Θ} {t : ℝ}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w) :
    rayleighSet (Q (θ + t • h)) M S = rayleighSet (fun w ↦ Q θ w + t * B h w) M S := by
  ext r; simp only [mem_rayleighSet_iff]
  exact ⟨fun ⟨w, hw, hM, hr⟩ ↦ ⟨w, hw, hM, (haff t w hw hM) ▸ hr⟩,
    fun ⟨w, hw, hM, hr⟩ ↦ ⟨w, hw, hM, (haff t w hw hM).symm ▸ hr⟩⟩

private lemma rayleighInf_affine_congr {Q B : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {θ h : Θ}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w) :
    (fun t : ℝ ↦ rayleighInf (Q (θ + t • h)) M S) =
      fun t : ℝ ↦ rayleighInf (fun w ↦ Q θ w + t * B h w) M S :=
  funext fun t ↦ by rw [rayleighInf, rayleighInf, rayleighSet_affine_eq haff]

/-- Forward directional difference-quotient upper bound for an affine parameter family
`Q (θ + t • h) w = Q θ w + t * B h w`. -/
theorem rayleighInf_affine_sub_div_le_of_pos {Q B : Θ → W → ℝ} {M : W → ℝ}
    {S : Set W} {θ h : Θ} {u₀ : W}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w)
    (hu₀ : IsRayleighMinimizer (Q θ) M S u₀) {t : ℝ} (ht : 0 < t)
    (hbdd : BddBelow (rayleighSet (Q (θ + t • h)) M S)) :
    (rayleighInf (Q (θ + t • h)) M S - rayleighInf (Q θ) M S) / t ≤ B h u₀ / M u₀ := by
  have hset := rayleighSet_affine_eq (t := t) haff
  rw [rayleighInf, hset]
  exact rayleighInf_pencil_sub_div_le_of_pos hu₀ ht (hset ▸ hbdd)

/-- Backward directional difference-quotient lower bound for an affine parameter family
`Q (θ + t • h) w = Q θ w + t * B h w`. -/
theorem le_rayleighInf_affine_sub_div_of_neg {Q B : Θ → W → ℝ} {M : W → ℝ}
    {S : Set W} {θ h : Θ} {u₀ : W}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w)
    (hu₀ : IsRayleighMinimizer (Q θ) M S u₀) {t : ℝ} (ht : t < 0)
    (hbdd : BddBelow (rayleighSet (Q (θ + t • h)) M S)) :
    B h u₀ / M u₀ ≤ (rayleighInf (Q (θ + t • h)) M S - rayleighInf (Q θ) M S) / t := by
  have hset := rayleighSet_affine_eq (t := t) haff
  rw [rayleighInf, hset]
  exact le_rayleighInf_pencil_sub_div_of_neg hu₀ ht (hset ▸ hbdd)

/-- **Gâteaux differentiability of an affine Rayleigh envelope (abstract minimizing-sequence
form)**: if `Q (θ + t • h) w = Q θ w + t * B h w` on `rayleighDomain M S`, `u₀` minimizes `Q θ / M`,
`B h` is relatively form-bounded with respect to `(Q θ, M)`, and every minimizing sequence for
`Q θ` has a subsequence along which `B h (u (φ n)) / M (u (φ n)) → B h u₀ / M u₀`, then
`t ↦ rayleighInf (Q (θ + t • h)) M S` has derivative `B h u₀ / M u₀` at `t = 0`. -/
theorem hasDerivAt_rayleighInf_affine {Q B : Θ → W → ℝ} {M : W → ℝ}
    {S : Set W} {θ h : Θ} {u₀ : W}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w)
    (hu₀ : IsRayleighMinimizer (Q θ) M S u₀) (hbdd₀ : BddBelow (rayleighSet (Q θ) M S))
    (hbound : ∃ a b : ℝ, 0 ≤ a ∧ ∀ w ∈ S, 0 < M w → |B h w| ≤ a * Q θ w + b * M w)
    (hseq : ∀ u : ℕ → W, (∀ n, u n ∈ S ∧ 0 < M (u n)) →
      Tendsto (fun n ↦ Q θ (u n) / M (u n)) atTop (𝓝 (rayleighInf (Q θ) M S)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ B h (u (φ n)) / M (u (φ n))) atTop (𝓝 (B h u₀ / M u₀))) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (Q (θ + t • h)) M S) (B h u₀ / M u₀) 0 := by
  rw [rayleighInf_affine_congr haff]
  exact hasDerivAt_rayleighInf_pencil hu₀ hbdd₀ hbound hseq

/-- **Gâteaux differentiability of an affine Rayleigh envelope (unique-ray form)**. -/
theorem hasDerivAt_rayleighInf_affine_of_unique_ray [AddCommGroup W] [Module ℝ W]
    {Q B : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {θ h : Θ} {u₀ : W}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w)
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S)
    (hQ₀ : IsHomogTwoOn (Q θ) S) (hB : IsHomogTwoOn (B h) S) (hM : IsHomogTwoOn M S)
    (hsimple : IsSimpleRayleighMinimizer (Q θ) M S u₀) (hbdd₀ : BddBelow (rayleighSet (Q θ) M S))
    (hbound : ∃ a b : ℝ, 0 ≤ a ∧ ∀ w ∈ S, 0 < M w → |B h w| ≤ a * Q θ w + b * M w)
    (hcomp : ∀ v : ℕ → W, (∀ n, v n ∈ S ∧ M (v n) = 1) →
      Tendsto (fun n ↦ Q θ (v n)) atTop (𝓝 (rayleighInf (Q θ) M S)) →
      ∃ (φ : ℕ → ℕ) (vLim : W), StrictMono φ ∧ vLim ∈ S ∧ 0 < M vLim ∧
        Q θ vLim / M vLim ≤ rayleighInf (Q θ) M S ∧
        Tendsto (fun n ↦ B h (v (φ n))) atTop (𝓝 (B h vLim / M vLim))) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (Q (θ + t • h)) M S) (B h u₀ / M u₀) 0 := by
  rw [rayleighInf_affine_congr haff]
  exact hasDerivAt_rayleighInf_pencil_of_unique_ray hS hQ₀ hB hM hsimple hbdd₀ hbound hcomp

/-- **Gâteaux differentiability of an affine Rayleigh envelope (compact-sphere form)**. -/
theorem hasDerivAt_rayleighInf_affine_of_compact_sphere [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [FirstCountableTopology W]
    {Q B : Θ → W → ℝ} {M : W → ℝ} {S : Set W} {θ h : Θ} {u₀ : W}
    (haff : ∀ s : ℝ, ∀ w ∈ S, 0 < M w → Q (θ + s • h) w = Q θ w + s * B h w)
    (hS : ∀ c : ℝ, c ≠ 0 → ∀ w ∈ S, c • w ∈ S)
    (hQ₀ : IsHomogTwoOn (Q θ) S) (hB : IsHomogTwoOn (B h) S) (hM : IsHomogTwoOn M S)
    (hQ₀_cont : ContinuousOn (Q θ) S) (hB_cont : ContinuousOn (B h) S)
    (hcomp_sph : IsCompact {w ∈ S | M w = 1})
    (hsimple : IsSimpleRayleighMinimizer (Q θ) M S u₀) :
    HasDerivAt (fun t : ℝ ↦ rayleighInf (Q (θ + t • h)) M S) (B h u₀ / M u₀) 0 := by
  rw [rayleighInf_affine_congr haff]
  exact hasDerivAt_rayleighInf_pencil_of_compact_sphere hS hQ₀ hB hM hQ₀_cont hB_cont
    hcomp_sph hsimple

end AffineGateaux

end Danskin

/-! ### 5. Non-Vacuity, Multiplicity-2 Non-Differentiability, and Boundary-Ray Witnesses -/

section Witnesses

/-- Standard squared Euclidean norm `w ↦ (w 0) ^ 2 + (w 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidNormSq (w : EuclideanSpace ℝ (Fin 2)) : ℝ := (w 0) ^ 2 + (w 1) ^ 2

/-- Unfolded formula for `euclidNormSq`. -/
lemma euclidNormSq_def (w : EuclideanSpace ℝ (Fin 2)) :
    euclidNormSq w = (w 0) ^ 2 + (w 1) ^ 2 := rfl

/-- `euclidNormSq w` equals the squared Euclidean norm `‖w‖ ^ 2`. -/
lemma euclidNormSq_eq_norm_sq (w : EuclideanSpace ℝ (Fin 2)) : euclidNormSq w = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, euclidNormSq_def]

/-- `euclidNormSq` is homogeneous of degree `2` on `Set.univ`. -/
lemma isHomogTwoOn_euclidNormSq : IsHomogTwoOn euclidNormSq Set.univ := fun c _ w _ ↦ by
  simp only [euclidNormSq_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Non-tautology witness for `IsHomogTwoOn` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isHomogTwoOn_const_one :
    ¬ IsHomogTwoOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) Set.univ := fun h ↦ by
  have h2 := h 2 two_ne_zero 0 (mem_univ 0); norm_num at h2

/-- Splitting diagonal family `Q θ (x, y) = x ^ 2 + y ^ 2 + θ * (x ^ 2 - y ^ 2)` on
`EuclideanSpace ℝ (Fin 2)`, modeling eigenvalue crossing at `θ = 0` with multiplicity `2`. -/
def diagSplitForm (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 2 + (w 1) ^ 2 + θ * ((w 0) ^ 2 - (w 1) ^ 2)

/-- Unfolded formula for `diagSplitForm`. -/
lemma diagSplitForm_def (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    diagSplitForm θ w = (w 0) ^ 2 + (w 1) ^ 2 + θ * ((w 0) ^ 2 - (w 1) ^ 2) := rfl

private lemma euclidNormSq_basis0 :
    euclidNormSq (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp [euclidNormSq_def]

private lemma euclidNormSq_basis1 :
    euclidNormSq (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by simp [euclidNormSq_def]

/-- Exact Rayleigh infimum of `diagSplitForm`: `rayleighInf (diagSplitForm θ) euclidNormSq univ =
1 - |θ|` for every `θ : ℝ`. -/
theorem rayleighInf_diagSplitForm (θ : ℝ) :
    rayleighInf (diagSplitForm θ) euclidNormSq Set.univ = 1 - |θ| := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hM0 : 0 < euclidNormSq e0 := by rw [euclidNormSq_basis0]; norm_num
  have hM1 : 0 < euclidNormSq e1 := by rw [euclidNormSq_basis1]; norm_num
  have hlb : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), 0 < euclidNormSq w →
      (1 - |θ|) * euclidNormSq w ≤ diagSplitForm θ w := fun w _ _ ↦ by
    rw [euclidNormSq_def, diagSplitForm_def]
    have hdiff : |(w 0) ^ 2 - (w 1) ^ 2| ≤ (w 0) ^ 2 + (w 1) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : -(θ * ((w 0) ^ 2 - (w 1) ^ 2)) ≤ |θ * ((w 0) ^ 2 - (w 1) ^ 2)| := neg_le_abs _
    rw [abs_mul] at h1
    linarith [mul_le_mul_of_nonneg_left hdiff (abs_nonneg θ)]
  have hbdd : BddBelow (rayleighSet (diagSplitForm θ) euclidNormSq Set.univ) :=
    (bddBelow_rayleighSet_iff _ _ _).mpr ⟨1 - |θ|, hlb⟩
  refine le_antisymm ?_ ((le_rayleighInf_iff ⟨e0, mem_univ _, hM0⟩ hbdd _).mpr hlb)
  rcases le_total θ 0 with hθ | hθ
  · have hle := rayleighInf_le hbdd (mem_univ e0) hM0
    rw [euclidNormSq_basis0, div_one, diagSplitForm_def] at hle
    simp only [e0, EuclideanSpace.basisFun_apply] at hle
    rw [abs_of_nonpos hθ]; norm_num at hle; linarith
  · have hle := rayleighInf_le hbdd (mem_univ e1) hM1
    rw [euclidNormSq_basis1, div_one, diagSplitForm_def] at hle
    simp only [e1, EuclideanSpace.basisFun_apply] at hle
    rw [abs_of_nonneg hθ]; norm_num at hle; linarith

/-- **Multiplicity-`2` non-differentiability witness**: at `θ = 0`, `diagSplitForm 0` has
multiplicity-`2` minimizing eigenspace (so `¬ IsSimpleRayleighMinimizer`), the right derivative of
`t ↦ rayleighInf (diagSplitForm t)` at `0` is `-1`, the left derivative is `+1`, and the Rayleigh
envelope is not differentiable at `0`. -/
theorem not_differentiableAt_rayleighInf_diagSplitForm_zero :
    (∃ u₀ : EuclideanSpace ℝ (Fin 2),
      IsRayleighMinimizer (diagSplitForm 0) euclidNormSq Set.univ u₀ ∧
        ¬ IsSimpleRayleighMinimizer (diagSplitForm 0) euclidNormSq Set.univ u₀) ∧
    HasDerivWithinAt (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ)
      (-1) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ)
      1 (Set.Iic 0) 0 ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ) 0 := by
  have heq : (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ) =
      fun t : ℝ ↦ 1 - |t| := funext rayleighInf_diagSplitForm
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hM0 : 0 < euclidNormSq e0 := by rw [euclidNormSq_basis0]; norm_num
  have hM1 : 0 < euclidNormSq e1 := by rw [euclidNormSq_basis1]; norm_num
  have hmin0 : IsRayleighMinimizer (diagSplitForm 0) euclidNormSq Set.univ e0 :=
    ⟨mem_univ _, hM0, by
      rw [euclidNormSq_basis0, div_one, rayleighInf_diagSplitForm, diagSplitForm_def]
      simp [e0]⟩
  have hnot_simple : ¬ IsSimpleRayleighMinimizer (diagSplitForm 0) euclidNormSq Set.univ e0 := by
    intro hsimple
    have hmin1 : diagSplitForm 0 e1 / euclidNormSq e1 =
        rayleighInf (diagSplitForm 0) euclidNormSq Set.univ := by
      rw [euclidNormSq_basis1, div_one, rayleighInf_diagSplitForm, diagSplitForm_def]
      simp [e1]
    obtain ⟨c, _, hc⟩ := hsimple.2 e1 (mem_univ _) hM1 hmin1
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e0, e1] at h1
  have hright : HasDerivWithinAt (fun t : ℝ ↦ 1 - |t|) (-1) (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (1 : ℝ)).sub
        (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0))
    rw [zero_sub] at hlin
    exact hlin.congr (fun t ht ↦ by rw [abs_of_nonneg ht]) (by simp)
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ 1 - |t|) 1 (Set.Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 : ℝ) + t) (0 + 1) (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (1 : ℝ)).add
        (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0))
    rw [zero_add] at hlin
    exact hlin.congr (fun t ht ↦ by rw [abs_of_nonpos ht]; ring) (by simp)
  have hnot_diff : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 1 - |t|) 0 := fun hdiff ↦ by
    have hr := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0)
      hdiff.hasDerivAt.hasDerivWithinAt hright
    have hl := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0)
      hdiff.hasDerivAt.hasDerivWithinAt hleft
    linarith
  exact ⟨⟨e0, hmin0, hnot_simple⟩, heq ▸ hright, heq ▸ hleft, heq ▸ hnot_diff⟩

/-- Positive non-vacuity witness for `IsSimpleRayleighMinimizer` and differentiability at a simple
eigenvalue: at `θ = 1`, `EuclideanSpace.basisFun (Fin 2) ℝ 1` is a simple minimizer of
`diagSplitForm 1` (while `EuclideanSpace.basisFun (Fin 2) ℝ 0` is not a minimizer) and
`t ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ` has derivative `-1` at `1`. -/
theorem hasDerivAt_rayleighInf_diagSplitForm_one :
    IsSimpleRayleighMinimizer (diagSplitForm 1) euclidNormSq Set.univ
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) ∧
    ¬ IsRayleighMinimizer (diagSplitForm 1) euclidNormSq Set.univ
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) ∧
    HasDerivAt (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ) (-1) 1 := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hmin1 : IsRayleighMinimizer (diagSplitForm 1) euclidNormSq Set.univ e1 :=
    ⟨mem_univ _, by rw [euclidNormSq_basis1]; norm_num, by
      rw [euclidNormSq_basis1, div_one, rayleighInf_diagSplitForm, diagSplitForm_def]
      simp [e1]⟩
  have hsimple : IsSimpleRayleighMinimizer (diagSplitForm 1) euclidNormSq Set.univ e1 := by
    refine ⟨hmin1, fun v _ hMv hqv ↦ ?_⟩
    rw [rayleighInf_diagSplitForm, diagSplitForm_def, euclidNormSq_def] at hqv
    have hnum : 2 * (v 0) ^ 2 = 0 := by
      have h1 : ((v 0) ^ 2 + (v 1) ^ 2 + 1 * ((v 0) ^ 2 - (v 1) ^ 2)) /
          ((v 0) ^ 2 + (v 1) ^ 2) = 0 := by simpa using hqv
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hMv); linarith
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v 1 ≠ 0 := fun h ↦ by
      rw [euclidNormSq_def, hv0, h] at hMv; norm_num at hMv
    refine ⟨v 1, hv1, ?_⟩
    ext i; fin_cases i <;> simp [hv0, e1]
  have hnot_min0 : ¬ IsRayleighMinimizer (diagSplitForm 1) euclidNormSq Set.univ e0 := fun h ↦ by
    have hval := h.2.2
    rw [euclidNormSq_basis0, div_one, rayleighInf_diagSplitForm, diagSplitForm_def] at hval
    simp [e0] at hval
  have hderiv : HasDerivAt (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ)
      (-1) 1 := by
    rw [show (fun t : ℝ ↦ rayleighInf (diagSplitForm t) euclidNormSq Set.univ) =
        fun t : ℝ ↦ 1 - |t| from funext rayleighInf_diagSplitForm]
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
    rw [zero_sub] at hlin
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [abs_of_pos ht]
  exact ⟨hsimple, hnot_min0, hderiv⟩

/-- Coordinate diagonal family `Q θ (x, y) = θ₀ x² + θ₁ y²` on `EuclideanSpace ℝ (Fin 2)` with
parameter `θ ∈ EuclideanSpace ℝ (Fin 2)`. -/
def diagCoordForm (θ w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ 0 * (w 0) ^ 2 + θ 1 * (w 1) ^ 2

/-- Unfolded formula for `diagCoordForm`. -/
lemma diagCoordForm_def (θ w : EuclideanSpace ℝ (Fin 2)) :
    diagCoordForm θ w = θ 0 * (w 0) ^ 2 + θ 1 * (w 1) ^ 2 := rfl

/-- Exact Rayleigh infimum of `diagCoordForm`:
`rayleighInf (diagCoordForm θ) euclidNormSq Set.univ = min (θ 0) (θ 1)`. -/
theorem rayleighInf_diagCoordForm (θ : EuclideanSpace ℝ (Fin 2)) :
    rayleighInf (diagCoordForm θ) euclidNormSq Set.univ = min (θ 0) (θ 1) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hM0 : 0 < euclidNormSq e0 := by rw [euclidNormSq_basis0]; norm_num
  have hM1 : 0 < euclidNormSq e1 := by rw [euclidNormSq_basis1]; norm_num
  have hlb : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), 0 < euclidNormSq w →
      min (θ 0) (θ 1) * euclidNormSq w ≤ diagCoordForm θ w := fun w _ _ ↦ by
    rw [euclidNormSq_def, diagCoordForm_def]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (θ 0) (θ 1)) (sq_nonneg (w 0)),
      mul_le_mul_of_nonneg_right (min_le_right (θ 0) (θ 1)) (sq_nonneg (w 1))]
  have hbdd : BddBelow (rayleighSet (diagCoordForm θ) euclidNormSq Set.univ) :=
    (bddBelow_rayleighSet_iff _ _ _).mpr ⟨min (θ 0) (θ 1), hlb⟩
  refine le_antisymm ?_ ((le_rayleighInf_iff ⟨e0, mem_univ _, hM0⟩ hbdd _).mpr hlb)
  refine le_min ?_ ?_
  · have hle := rayleighInf_le hbdd (mem_univ e0) hM0
    rw [euclidNormSq_basis0, div_one, diagCoordForm_def] at hle
    simpa [e0] using hle
  · have hle := rayleighInf_le hbdd (mem_univ e1) hM1
    rw [euclidNormSq_basis1, div_one, diagCoordForm_def] at hle
    simpa [e1] using hle

/-- The boundary ray `s ↦ (lam, lam + s)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boundaryRay (lam s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  lam • EuclideanSpace.basisFun (Fin 2) ℝ 0 + (lam + s) • EuclideanSpace.basisFun (Fin 2) ℝ 1

private lemma boundaryRay_apply (lam s : ℝ) :
    boundaryRay lam s 0 = lam ∧ boundaryRay lam s 1 = lam + s := by
  simp [boundaryRay]

/-- **Boundary-ray witness**: for every `s ≥ 0`, `boundaryRay lam s` lies in the topological
frontier of `superlevelSet diagCoordForm euclidNormSq Set.univ lam`, and attains the exact
envelope value `lam`. -/
theorem boundaryRay_mem_frontier_superlevelSet (lam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    boundaryRay lam s ∈ frontier (superlevelSet diagCoordForm euclidNormSq Set.univ lam) ∧
      rayleighInf (diagCoordForm (boundaryRay lam s)) euclidNormSq Set.univ = lam := by
  have hval : rayleighInf (diagCoordForm (boundaryRay lam s)) euclidNormSq Set.univ = lam := by
    rw [rayleighInf_diagCoordForm, (boundaryRay_apply lam s).1, (boundaryRay_apply lam s).2,
      min_eq_left (by linarith)]
  refine ⟨⟨subset_closure (by simp [hval]), ?_⟩, hval⟩
  intro hint
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let q : EuclideanSpace ℝ (Fin 2) := boundaryRay lam s - (ε / 2) • e0
  have hq_mem : q ∈ superlevelSet diagCoordForm euclidNormSq Set.univ lam := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show q - boundaryRay lam s = -((ε / 2) • e0) by simp [q],
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    have hnorm0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [← euclidNormSq_eq_norm_sq, euclidNormSq_basis0]
      nlinarith [norm_nonneg e0]
    rw [hnorm0, mul_one]; linarith
  rw [mem_superlevelSet_iff, rayleighInf_diagCoordForm] at hq_mem
  have hq0 : q 0 = lam - ε / 2 := by simp [q, e0, (boundaryRay_apply lam s).1]
  linarith [hq_mem.trans (min_le_left (q 0) (q 1))]

private lemma boundaryRay_ne_and_mid (lam : ℝ) :
    boundaryRay lam 0 ≠ boundaryRay lam 2 ∧
      (1 / 2 : ℝ) • boundaryRay lam 0 + (1 / 2 : ℝ) • boundaryRay lam 2 = boundaryRay lam 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [(boundaryRay_apply lam 0).2, (boundaryRay_apply lam 2).2] at h1; linarith
  · ext i; fin_cases i
    · simp [(boundaryRay_apply lam 0).1, (boundaryRay_apply lam 2).1, (boundaryRay_apply lam 1).1]
      ring
    · simp [(boundaryRay_apply lam 0).2, (boundaryRay_apply lam 2).2, (boundaryRay_apply lam 1).2]
      ring

/-- **Strict-convexity counterexample witness**: although
`superlevelSet diagCoordForm euclidNormSq Set.univ lam` is closed and convex, it contains the
entire boundary ray `{boundaryRay lam s | 0 ≤ s}` and is therefore not strictly convex. -/
theorem not_strictConvex_superlevelSet_diagCoordForm (lam : ℝ) :
    ¬ StrictConvex ℝ (superlevelSet diagCoordForm euclidNormSq Set.univ lam) := fun hsc ↦ by
  have h0 : boundaryRay lam 0 ∈ superlevelSet diagCoordForm euclidNormSq Set.univ lam := by
    rw [mem_superlevelSet_iff, (boundaryRay_mem_frontier_superlevelSet lam le_rfl).2]
  have h2 : boundaryRay lam 2 ∈ superlevelSet diagCoordForm euclidNormSq Set.univ lam := by
    rw [mem_superlevelSet_iff, (boundaryRay_mem_frontier_superlevelSet lam (by norm_num)).2]
  obtain ⟨hne, hmid_eq⟩ := boundaryRay_ne_and_mid lam
  have hmid_int := hsc h0 h2 hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid_eq] at hmid_int
  exact (boundaryRay_mem_frontier_superlevelSet lam zero_le_one).1.2 hmid_int

/-- **Strict-concavity counterexample witness**: the Rayleigh envelope of `diagCoordForm` is
concave but not strictly concave on `EuclideanSpace ℝ (Fin 2)`, as it is constant along the ray
`boundaryRay 0`. -/
theorem not_strictConcaveOn_rayleighInf_diagCoordForm :
    ¬ StrictConcaveOn ℝ Set.univ
        (fun θ : EuclideanSpace ℝ (Fin 2) ↦ rayleighInf (diagCoordForm θ) euclidNormSq Set.univ) :=
  fun hsc ↦ by
    obtain ⟨hne, hmid_eq⟩ := boundaryRay_ne_and_mid 0
    have hlt := hsc.2 (mem_univ (boundaryRay 0 0)) (mem_univ (boundaryRay 0 2)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only at hlt
    rw [hmid_eq, (boundaryRay_mem_frontier_superlevelSet 0 le_rfl).2,
      (boundaryRay_mem_frontier_superlevelSet 0 (by norm_num)).2,
      (boundaryRay_mem_frontier_superlevelSet 0 zero_le_one).2] at hlt
    norm_num at hlt

end Witnesses

end RayleighEnvelope
