/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Topology.Order.Compact

/-!
# Directed Hausdorff Distance and Hausdorff Distance Under Translation

This module develops the directed (asymmetric) Hausdorff distance and the translational-invariant
directed and undirected Hausdorff distances on metric and normed spaces under standard Lean axioms.

Given subsets $s, t$ of a pseudo-extended-metric space, the directed Hausdorff extended distance
$\delta_{\vec{H}}(s, t) = \sup_{x \in s} \inf_{y \in t} d(x, y)$ measures how far points of $s$ lie
from $t$; its symmetrization $\max(\delta_{\vec{H}}(s, t), \delta_{\vec{H}}(t, s))$ recovers
`Metric.hausdorffEDist`. On a seminormed additive group $E$, minimizing over translations
$\tau +ᵥ t$ yields `PaperLib.Metric.directedHausdorffDistUnderTranslation` and
`PaperLib.Metric.hausdorffDistUnderTranslation`. On a proper normed space (`ProperSpace E`),
coercivity and Lipschitz continuity of $\tau \mapsto \delta_{\vec{H}}(s, \tau +ᵥ t)$ ensure that the
translation infimum is attained whenever $s$ and $t$ are nonempty and bounded. We also construct the
canonical planar linear isometry equivalence $\ell_1^2 \simeq_{\mathrm{li}} \ell_\infty^2$ given by
$(x, y) \mapsto (x + y, x - y)$.

## Main definitions

* `PaperLib.Metric.directedHausdorffEDist`: directed Hausdorff extended distance
  $\sup_{x \in s} \mathrm{infEDist}(x, t)$ in `ℝ≥0∞`.
* `PaperLib.Metric.directedHausdorffDist`: real-valued directed Hausdorff distance on a
  pseudo-metric space.
* `PaperLib.Metric.directedHausdorffEDistUnderTranslation`,
  `PaperLib.Metric.hausdorffEDistUnderTranslation`: extended Hausdorff distances minimized over
  translations $\tau +ᵥ t$.
* `PaperLib.Metric.directedHausdorffDistUnderTranslation`,
  `PaperLib.Metric.hausdorffDistUnderTranslation`: real-valued directed and undirected Hausdorff
  distances under translation.
* `PaperLib.Metric.planarL1EquivLinf`: the linear isometry equivalence
  `PiLp 1 (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` sending $(x, y)$ to
  $(x + y, x - y)$.

## Main results

* `PaperLib.Metric.hausdorffEDist_eq_max_directed`,
  `PaperLib.Metric.hausdorffDist_eq_max_directed`: the symmetric Hausdorff distance is the maximum
  of the two directed Hausdorff distances.
* `PaperLib.Metric.directedHausdorffEDist_eq_hausdorffEDist_union`,
  `PaperLib.Metric.directedHausdorffDist_eq_hausdorffDist_union`: the identity
  $\delta_{\vec{H}}(s, t) = \delta_H(s \cup t, t)$.
* `PaperLib.Metric.directedHausdorffDist_le_iff_of_isCompact`,
  `PaperLib.Metric.hausdorffDist_le_iff_of_isCompact`: exact point-matching characterizations for
  compact sets.
* `PaperLib.Metric.exists_directedHausdorffDist_eq_underTranslation`,
  `PaperLib.Metric.exists_hausdorffDist_eq_underTranslation`: attainment of the optimal translation
  on proper normed spaces.
* `PaperLib.Metric.directedHausdorffDistUnderTranslation_le_iff`,
  `PaperLib.Metric.hausdorffDistUnderTranslation_le_iff`: threshold decision equivalences under
  translation on proper normed spaces.

## References

* Felix Hausdorff, *Grundzüge der Mengenlehre*, Veit & Comp., Leipzig, 1914.
* L. Paul Chew and Klara Kedem, *Improvements on geometric pattern matching problems*, Algorithm
  Theory — SWAT '92, Lecture Notes in Computer Science, vol. 621, pp. 318–325, Springer, 1992,
  `doi:10.1007/3-540-55706-7_28`.
* Daniel P. Huttenlocher, Klara Kedem, and Micha Sharir, *The upper envelope of Voronoi surfaces
  and its applications*, Discrete & Computational Geometry 9 (1993), no. 3, 267–291,
  `doi:10.1007/BF02189323`.
-/

public section

open scoped ENNReal NNReal Pointwise

namespace PaperLib.Metric

section DirectedEDist

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]

/-- The directed Hausdorff extended distance from `s` to `t`, defined as
`⨆ x ∈ s, Metric.infEDist x t`. -/
noncomputable def directedHausdorffEDist (s t : Set α) : ℝ≥0∞ :=
  ⨆ x ∈ s, _root_.Metric.infEDist x t

@[simp]
theorem directedHausdorffEDist_empty_left (t : Set α) :
    directedHausdorffEDist (∅ : Set α) t = 0 := by
  simp [directedHausdorffEDist]

/-- If `s` is nonempty, its directed Hausdorff extended distance to the empty set is `⊤`. -/
theorem directedHausdorffEDist_empty_right {s : Set α} (hs : s.Nonempty) :
    directedHausdorffEDist s (∅ : Set α) = ⊤ := by
  rcases hs with ⟨x, hx⟩
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = _root_.Metric.infEDist x ∅ := _root_.Metric.infEDist_empty.symm
    _ ≤ directedHausdorffEDist s ∅ := le_iSup₂ (f := fun y _ ↦ _root_.Metric.infEDist y ∅) x hx

@[simp]
theorem directedHausdorffEDist_self (s : Set α) :
    directedHausdorffEDist s s = 0 := by
  simp only [directedHausdorffEDist, ENNReal.iSup_eq_zero]
  exact fun x hx ↦ _root_.Metric.infEDist_zero_of_mem hx

/-- `Metric.hausdorffEDist` is the maximum of the two `directedHausdorffEDist` directions. -/
theorem hausdorffEDist_eq_max_directed (s t : Set α) :
    _root_.Metric.hausdorffEDist s t =
      max (directedHausdorffEDist s t) (directedHausdorffEDist t s) := by
  rw [_root_.Metric.hausdorffEDist_def]
  rfl

/-- The directed Hausdorff extended distance is bounded above by the symmetric Hausdorff extended
distance. -/
theorem directedHausdorffEDist_le_hausdorffEDist (s t : Set α) :
    directedHausdorffEDist s t ≤ _root_.Metric.hausdorffEDist s t := by
  rw [hausdorffEDist_eq_max_directed]
  exact le_max_left _ _

/-- Upper bound characterization of `directedHausdorffEDist`. -/
theorem directedHausdorffEDist_le_iff {s t : Set α} {r : ℝ≥0∞} :
    directedHausdorffEDist s t ≤ r ↔ ∀ x ∈ s, _root_.Metric.infEDist x t ≤ r :=
  iSup₂_le_iff

/-- Point-to-set distance is bounded by the directed Hausdorff extended distance. -/
theorem infEDist_le_directedHausdorffEDist_of_mem {s t : Set α} {x : α} (hx : x ∈ s) :
    _root_.Metric.infEDist x t ≤ directedHausdorffEDist s t :=
  le_iSup₂ (f := fun y _ ↦ _root_.Metric.infEDist y t) x hx

/-- Bounding `directedHausdorffEDist` by exhibiting a nearby point in `t` for every point of `s`. -/
theorem directedHausdorffEDist_le_of_mem_edist {s t : Set α} {r : ℝ≥0∞}
    (h : ∀ x ∈ s, ∃ y ∈ t, edist x y ≤ r) :
    directedHausdorffEDist s t ≤ r := by
  rw [directedHausdorffEDist_le_iff]
  intro x hx
  rcases h x hx with ⟨y, hy, hxy⟩
  exact (_root_.Metric.infEDist_le_edist_of_mem hy).trans hxy

/-- Monotonicity of `directedHausdorffEDist` in the first argument. -/
@[gcongr]
theorem directedHausdorffEDist_mono_left {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) (t : Set α) :
    directedHausdorffEDist s₁ t ≤ directedHausdorffEDist s₂ t :=
  directedHausdorffEDist_le_iff.mpr fun _ hx ↦ infEDist_le_directedHausdorffEDist_of_mem (h hx)

/-- Antitonicity of `directedHausdorffEDist` in the second argument. -/
theorem directedHausdorffEDist_anti_right (s : Set α) {t₁ t₂ : Set α} (h : t₁ ⊆ t₂) :
    directedHausdorffEDist s t₂ ≤ directedHausdorffEDist s t₁ :=
  directedHausdorffEDist_le_iff.mpr fun _ hx ↦
    (_root_.Metric.infEDist_anti h).trans (infEDist_le_directedHausdorffEDist_of_mem hx)

/-- Directed Hausdorff extended distance distributes over binary unions on the left. -/
theorem directedHausdorffEDist_union_left (s₁ s₂ t : Set α) :
    directedHausdorffEDist (s₁ ∪ s₂) t =
      max (directedHausdorffEDist s₁ t) (directedHausdorffEDist s₂ t) := by
  simp only [directedHausdorffEDist, iSup_union]

/-- Expressing the directed Hausdorff extended distance in terms of the symmetric Hausdorff
extended distance via `s ∪ t`. -/
theorem directedHausdorffEDist_eq_hausdorffEDist_union (s t : Set α) :
    directedHausdorffEDist s t = _root_.Metric.hausdorffEDist (s ∪ t) t := by
  rw [hausdorffEDist_eq_max_directed, directedHausdorffEDist_union_left,
    directedHausdorffEDist_self, max_eq_left zero_le]
  have hts : directedHausdorffEDist t (s ∪ t) = 0 := by
    refine le_antisymm ?_ zero_le
    exact (directedHausdorffEDist_anti_right t Set.subset_union_right).trans
      (directedHausdorffEDist_self t).le
  rw [hts, max_eq_left zero_le]

/-- Triangle inequality for the directed Hausdorff extended distance. -/
theorem directedHausdorffEDist_triangle (s t u : Set α) :
    directedHausdorffEDist s u ≤ directedHausdorffEDist s t + directedHausdorffEDist t u := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · simp [directedHausdorffEDist_empty_right hs]
  · rw [directedHausdorffEDist_le_iff]
    intro x hx
    have hne : Nonempty t := ht.to_subtype
    have hle : ∀ y : t, _root_.Metric.infEDist x u ≤
        edist x y.1 + directedHausdorffEDist t u := fun y ↦
      calc _root_.Metric.infEDist x u
          ≤ _root_.Metric.infEDist y.1 u + edist x y.1 :=
            _root_.Metric.infEDist_le_infEDist_add_edist
        _ = edist x y.1 + _root_.Metric.infEDist y.1 u := add_comm _ _
        _ ≤ edist x y.1 + directedHausdorffEDist t u :=
            by gcongr; exact infEDist_le_directedHausdorffEDist_of_mem y.2
    calc _root_.Metric.infEDist x u
        ≤ ⨅ y : t, (edist x y.1 + directedHausdorffEDist t u) := le_iInf hle
      _ = (⨅ y : t, edist x y.1) + directedHausdorffEDist t u := ENNReal.iInf_add.symm
      _ = _root_.Metric.infEDist x t + directedHausdorffEDist t u := by
          simp only [_root_.Metric.infEDist, iInf_subtype]
      _ ≤ directedHausdorffEDist s t + directedHausdorffEDist t u :=
          by gcongr; exact infEDist_le_directedHausdorffEDist_of_mem hx

/-- Isometries preserve the directed Hausdorff extended distance. -/
theorem directedHausdorffEDist_image {Φ : α → β} (hΦ : Isometry Φ) (s t : Set α) :
    directedHausdorffEDist (Φ '' s) (Φ '' t) = directedHausdorffEDist s t := by
  simp only [directedHausdorffEDist, iSup_image, _root_.Metric.infEDist_image hΦ]

end DirectedEDist

section DirectedDist

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- The real-valued directed Hausdorff distance from `s` to `t`, defined as
`(directedHausdorffEDist s t).toReal`. -/
noncomputable def directedHausdorffDist (s t : Set α) : ℝ :=
  (directedHausdorffEDist s t).toReal

/-- `directedHausdorffDist` is nonnegative. -/
theorem directedHausdorffDist_nonneg (s t : Set α) : 0 ≤ directedHausdorffDist s t :=
  ENNReal.toReal_nonneg

@[simp]
theorem directedHausdorffDist_empty_left (t : Set α) :
    directedHausdorffDist (∅ : Set α) t = 0 := by
  simp [directedHausdorffDist]

@[simp]
theorem directedHausdorffDist_self (s : Set α) :
    directedHausdorffDist s s = 0 := by
  simp [directedHausdorffDist]

/-- When `s` is bounded and `t` is nonempty, `directedHausdorffEDist s t` is finite. -/
theorem directedHausdorffEDist_ne_top_of_nonempty_of_bounded {s t : Set α}
    (ht : t.Nonempty) (bs : Bornology.IsBounded s) :
    directedHausdorffEDist s t ≠ ⊤ := by
  rcases ht with ⟨y₀, hy₀⟩
  rcases bs.subset_closedBall y₀ with ⟨r, hr⟩
  have hle : directedHausdorffEDist s t ≤ ENNReal.ofReal (max r 0) := by
    refine directedHausdorffEDist_le_of_mem_edist fun x hx ↦ ⟨y₀, hy₀, ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((hr hx).trans (le_max_left _ _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- For nonempty bounded subsets of a pseudo-metric space, `Metric.hausdorffDist` equals the
maximum of the two `directedHausdorffDist` directions. -/
theorem hausdorffDist_eq_max_directed {s t : Set α}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    _root_.Metric.hausdorffDist s t =
      max (directedHausdorffDist s t) (directedHausdorffDist t s) := by
  have hst := directedHausdorffEDist_ne_top_of_nonempty_of_bounded ht bs
  have hts := directedHausdorffEDist_ne_top_of_nonempty_of_bounded hs bt
  rw [_root_.Metric.hausdorffDist, hausdorffEDist_eq_max_directed, directedHausdorffDist,
    directedHausdorffDist, ENNReal.toReal_max hst hts]

/-- For nonempty bounded subsets, `directedHausdorffDist s t ≤ Metric.hausdorffDist s t`. -/
theorem directedHausdorffDist_le_hausdorffDist {s t : Set α}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    directedHausdorffDist s t ≤ _root_.Metric.hausdorffDist s t := by
  rw [hausdorffDist_eq_max_directed hs ht bs bt]
  exact le_max_left _ _

/-- Expressing `directedHausdorffDist` in terms of `Metric.hausdorffDist` via `s ∪ t`. -/
theorem directedHausdorffDist_eq_hausdorffDist_union (s t : Set α) :
    directedHausdorffDist s t = _root_.Metric.hausdorffDist (s ∪ t) t := by
  rw [_root_.Metric.hausdorffDist, ← directedHausdorffEDist_eq_hausdorffEDist_union,
    directedHausdorffDist]

/-- Bounding `directedHausdorffDist` by exhibiting a nearby point in `t` for every point of `s`. -/
theorem directedHausdorffDist_le_of_mem_dist {s t : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) :
    directedHausdorffDist s t ≤ r := by
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  refine directedHausdorffEDist_le_of_mem_edist fun x hx ↦ ?_
  rcases h x hx with ⟨y, hy, hxy⟩
  exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩

/-- If `directedHausdorffDist s t ≤ r` with `t` nonempty compact and `s` bounded, every point of
`s` has a point of `t` within distance `r`. -/
theorem exists_dist_le_of_directedHausdorffDist_le {s t : Set α} {r : ℝ}
    (ht : t.Nonempty) (hct : IsCompact t) (bs : Bornology.IsBounded s)
    (hd : directedHausdorffDist s t ≤ r) {x : α} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ r := by
  have hr : 0 ≤ r := (directedHausdorffDist_nonneg s t).trans hd
  have hfin := directedHausdorffEDist_ne_top_of_nonempty_of_bounded ht bs
  have hed : directedHausdorffEDist s t ≤ ENNReal.ofReal r :=
    (ENNReal.le_ofReal_iff_toReal_le hfin hr).mpr hd
  have hinf : _root_.Metric.infEDist x t ≤ ENNReal.ofReal r :=
    (infEDist_le_directedHausdorffEDist_of_mem hx).trans hed
  obtain ⟨y, hy, hxy⟩ := hct.exists_infEDist_eq_edist ht x
  refine ⟨y, hy, ?_⟩
  rw [hxy, edist_dist] at hinf
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hinf

/-- Exact point-matching characterization of `directedHausdorffDist s t ≤ r` when `t` is nonempty
compact and `s` is bounded. -/
theorem directedHausdorffDist_le_iff_of_isCompact {s t : Set α} {r : ℝ}
    (ht : t.Nonempty) (hct : IsCompact t) (bs : Bornology.IsBounded s) (hr : 0 ≤ r) :
    directedHausdorffDist s t ≤ r ↔ ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r :=
  ⟨fun hd _ hx ↦ exists_dist_le_of_directedHausdorffDist_le ht hct bs hd hx,
    directedHausdorffDist_le_of_mem_dist hr⟩

/-- Exact bidirectional point-matching characterization of `Metric.hausdorffDist s t ≤ r` for
nonempty compact subsets `s` and `t`. -/
theorem hausdorffDist_le_iff_of_isCompact {s t : Set α} {r : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) (hcs : IsCompact s) (hct : IsCompact t) (hr : 0 ≤ r) :
    _root_.Metric.hausdorffDist s t ≤ r ↔
      (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r) ∧ (∀ y ∈ t, ∃ x ∈ s, dist y x ≤ r) := by
  rw [hausdorffDist_eq_max_directed hs ht hcs.isBounded hct.isBounded, max_le_iff,
    directedHausdorffDist_le_iff_of_isCompact ht hct hcs.isBounded hr,
    directedHausdorffDist_le_iff_of_isCompact hs hcs hct.isBounded hr]

/-- Isometries preserve `directedHausdorffDist`. -/
theorem directedHausdorffDist_image {Φ : α → β} (hΦ : Isometry Φ) (s t : Set α) :
    directedHausdorffDist (Φ '' s) (Φ '' t) = directedHausdorffDist s t := by
  simp [directedHausdorffDist, directedHausdorffEDist_image hΦ]

end DirectedDist

section UnderTranslation

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

private theorem isometry_vadd_left (τ : E) : Isometry (fun x : E ↦ τ +ᵥ x) :=
  Isometry.of_dist_eq fun x y ↦ dist_add_left τ x y

private theorem vadd_set_eq_image_vadd (τ : E) (s : Set E) :
    τ +ᵥ s = (fun x : E ↦ τ +ᵥ x) '' s := by
  ext y
  simp only [Set.mem_vadd_set, Set.mem_image]

private theorem nonempty_vadd (τ : E) {t : Set E} (ht : t.Nonempty) :
    (τ +ᵥ t).Nonempty := by
  rw [vadd_set_eq_image_vadd]
  exact ht.image _

private theorem isBounded_vadd (τ : E) {t : Set E} (bt : Bornology.IsBounded t) :
    Bornology.IsBounded (τ +ᵥ t) := by
  rw [vadd_set_eq_image_vadd]
  exact (isometry_vadd_left τ).lipschitzWith.isBounded_image bt

/-- The directed Hausdorff extended distance under translation on `E`, minimizing
`directedHausdorffEDist s (τ +ᵥ t)` over all translations `τ : E`. -/
noncomputable def directedHausdorffEDistUnderTranslation (s t : Set E) : ℝ≥0∞ :=
  ⨅ τ : E, directedHausdorffEDist s (τ +ᵥ t)

/-- The symmetric Hausdorff extended distance under translation on `E`, minimizing
`Metric.hausdorffEDist s (τ +ᵥ t)` over all translations `τ : E`. -/
noncomputable def hausdorffEDistUnderTranslation (s t : Set E) : ℝ≥0∞ :=
  ⨅ τ : E, _root_.Metric.hausdorffEDist s (τ +ᵥ t)

/-- The real-valued directed Hausdorff distance under translation on `E`. -/
noncomputable def directedHausdorffDistUnderTranslation (s t : Set E) : ℝ :=
  (directedHausdorffEDistUnderTranslation s t).toReal

/-- The real-valued undirected Hausdorff distance under translation on `E`. -/
noncomputable def hausdorffDistUnderTranslation (s t : Set E) : ℝ :=
  (hausdorffEDistUnderTranslation s t).toReal

/-- Translating both sets by `τ` preserves `directedHausdorffEDist`. -/
theorem directedHausdorffEDist_vadd_both (τ : E) (s t : Set E) :
    directedHausdorffEDist (τ +ᵥ s) (τ +ᵥ t) = directedHausdorffEDist s t := by
  rw [vadd_set_eq_image_vadd τ s, vadd_set_eq_image_vadd τ t]
  exact directedHausdorffEDist_image (isometry_vadd_left τ) s t

/-- Translating the first set by `τ` is equivalent to translating the second set by `-τ`. -/
theorem directedHausdorffEDist_vadd_left (τ : E) (s t : Set E) :
    directedHausdorffEDist (τ +ᵥ s) t = directedHausdorffEDist s ((-τ) +ᵥ t) := by
  rw [← directedHausdorffEDist_vadd_both (-τ) (τ +ᵥ s) t, neg_vadd_vadd]

/-- Translating the first set by `τ` in `directedHausdorffDist` is equivalent to translating the
second set by `-τ`. -/
theorem directedHausdorffDist_vadd_left (τ : E) (s t : Set E) :
    directedHausdorffDist (τ +ᵥ s) t = directedHausdorffDist s ((-τ) +ᵥ t) := by
  simp [directedHausdorffDist, directedHausdorffEDist_vadd_left]

private theorem hausdorffEDist_vadd_both (τ : E) (s t : Set E) :
    _root_.Metric.hausdorffEDist (τ +ᵥ s) (τ +ᵥ t) = _root_.Metric.hausdorffEDist s t := by
  rw [vadd_set_eq_image_vadd τ s, vadd_set_eq_image_vadd τ t]
  exact _root_.Metric.hausdorffEDist_image (isometry_vadd_left τ)

private theorem hausdorffEDist_vadd_left (τ : E) (s t : Set E) :
    _root_.Metric.hausdorffEDist (τ +ᵥ s) t = _root_.Metric.hausdorffEDist s ((-τ) +ᵥ t) := by
  rw [← hausdorffEDist_vadd_both (-τ) (τ +ᵥ s) t, neg_vadd_vadd]

/-- Nonnegativity of `directedHausdorffDistUnderTranslation`. -/
theorem directedHausdorffDistUnderTranslation_nonneg (s t : Set E) :
    0 ≤ directedHausdorffDistUnderTranslation s t :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `hausdorffDistUnderTranslation`. -/
theorem hausdorffDistUnderTranslation_nonneg (s t : Set E) :
    0 ≤ hausdorffDistUnderTranslation s t :=
  ENNReal.toReal_nonneg

/-- Translational invariance of `directedHausdorffEDistUnderTranslation`. -/
theorem directedHausdorffEDistUnderTranslation_vadd (u v : E) (s t : Set E) :
    directedHausdorffEDistUnderTranslation (u +ᵥ s) (v +ᵥ t) =
      directedHausdorffEDistUnderTranslation s t := by
  simp only [directedHausdorffEDistUnderTranslation]
  refine Equiv.iInf_congr (Equiv.addLeft (v - u)) fun τ ↦ ?_
  change directedHausdorffEDist s ((v - u + τ) +ᵥ t) =
    directedHausdorffEDist (u +ᵥ s) (τ +ᵥ (v +ᵥ t))
  rw [← directedHausdorffEDist_vadd_both u s ((v - u + τ) +ᵥ t), vadd_vadd, vadd_vadd]
  congr 2
  abel

/-- Translational invariance of `hausdorffEDistUnderTranslation`. -/
theorem hausdorffEDistUnderTranslation_vadd (u v : E) (s t : Set E) :
    hausdorffEDistUnderTranslation (u +ᵥ s) (v +ᵥ t) =
      hausdorffEDistUnderTranslation s t := by
  simp only [hausdorffEDistUnderTranslation]
  refine Equiv.iInf_congr (Equiv.addLeft (v - u)) fun τ ↦ ?_
  change _root_.Metric.hausdorffEDist s ((v - u + τ) +ᵥ t) =
    _root_.Metric.hausdorffEDist (u +ᵥ s) (τ +ᵥ (v +ᵥ t))
  rw [← hausdorffEDist_vadd_both u s ((v - u + τ) +ᵥ t), vadd_vadd, vadd_vadd]
  congr 2
  abel

/-- Translational invariance of `directedHausdorffDistUnderTranslation`. -/
theorem directedHausdorffDistUnderTranslation_vadd (u v : E) (s t : Set E) :
    directedHausdorffDistUnderTranslation (u +ᵥ s) (v +ᵥ t) =
      directedHausdorffDistUnderTranslation s t := by
  simp [directedHausdorffDistUnderTranslation, directedHausdorffEDistUnderTranslation_vadd]

/-- Translational invariance of `hausdorffDistUnderTranslation`. -/
theorem hausdorffDistUnderTranslation_vadd (u v : E) (s t : Set E) :
    hausdorffDistUnderTranslation (u +ᵥ s) (v +ᵥ t) =
      hausdorffDistUnderTranslation s t := by
  simp [hausdorffDistUnderTranslation, hausdorffEDistUnderTranslation_vadd]

/-- Symmetry of `hausdorffEDistUnderTranslation`. -/
theorem hausdorffEDistUnderTranslation_comm (s t : Set E) :
    hausdorffEDistUnderTranslation s t = hausdorffEDistUnderTranslation t s := by
  simp only [hausdorffEDistUnderTranslation]
  refine Equiv.iInf_congr (Equiv.neg E) fun τ ↦ ?_
  change _root_.Metric.hausdorffEDist t ((-τ) +ᵥ s) = _root_.Metric.hausdorffEDist s (τ +ᵥ t)
  rw [_root_.Metric.hausdorffEDist_comm, hausdorffEDist_vadd_left, neg_neg]

/-- Symmetry of `hausdorffDistUnderTranslation`. -/
theorem hausdorffDistUnderTranslation_comm (s t : Set E) :
    hausdorffDistUnderTranslation s t = hausdorffDistUnderTranslation t s := by
  simp [hausdorffDistUnderTranslation, hausdorffEDistUnderTranslation_comm]

/-- `directedHausdorffEDistUnderTranslation` is bounded by `hausdorffEDistUnderTranslation`. -/
theorem directedHausdorffEDistUnderTranslation_le_hausdorffEDistUnderTranslation (s t : Set E) :
    directedHausdorffEDistUnderTranslation s t ≤ hausdorffEDistUnderTranslation s t :=
  iInf_mono fun τ ↦ directedHausdorffEDist_le_hausdorffEDist s (τ +ᵥ t)

/-- Finiteness of `directedHausdorffEDistUnderTranslation` when `t` is nonempty and `s` is
bounded. -/
theorem directedHausdorffEDistUnderTranslation_ne_top {s t : Set E}
    (ht : t.Nonempty) (bs : Bornology.IsBounded s) :
    directedHausdorffEDistUnderTranslation s t ≠ ⊤ := by
  refine ne_top_of_le_ne_top (directedHausdorffEDist_ne_top_of_nonempty_of_bounded ht bs) ?_
  calc directedHausdorffEDistUnderTranslation s t
      ≤ directedHausdorffEDist s ((0 : E) +ᵥ t) :=
        iInf_le (fun τ : E ↦ directedHausdorffEDist s (τ +ᵥ t)) 0
    _ = directedHausdorffEDist s t := by rw [zero_vadd]

/-- Finiteness of `hausdorffEDistUnderTranslation` for nonempty bounded sets. -/
theorem hausdorffEDistUnderTranslation_ne_top {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    hausdorffEDistUnderTranslation s t ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (_root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht bs bt) ?_
  calc hausdorffEDistUnderTranslation s t
      ≤ _root_.Metric.hausdorffEDist s ((0 : E) +ᵥ t) :=
        iInf_le (fun τ : E ↦ _root_.Metric.hausdorffEDist s (τ +ᵥ t)) 0
    _ = _root_.Metric.hausdorffEDist s t := by rw [zero_vadd]

/-- Any concrete translation `τ` upper-bounds `directedHausdorffDistUnderTranslation`. -/
theorem directedHausdorffDistUnderTranslation_le {s t : Set E}
    (ht : t.Nonempty) (bs : Bornology.IsBounded s) (τ : E) :
    directedHausdorffDistUnderTranslation s t ≤ directedHausdorffDist s (τ +ᵥ t) := by
  have hfin : directedHausdorffEDist s (τ +ᵥ t) ≠ ⊤ :=
    directedHausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_vadd τ ht) bs
  exact ENNReal.toReal_mono hfin (iInf_le _ τ)

/-- Any concrete translation `τ` upper-bounds `hausdorffDistUnderTranslation`. -/
theorem hausdorffDistUnderTranslation_le {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) (τ : E) :
    hausdorffDistUnderTranslation s t ≤ _root_.Metric.hausdorffDist s (τ +ᵥ t) := by
  have hfin : _root_.Metric.hausdorffEDist s (τ +ᵥ t) ≠ ⊤ :=
    _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs (nonempty_vadd τ ht) bs
      (isBounded_vadd τ bt)
  exact ENNReal.toReal_mono hfin (iInf_le _ τ)

/-- For nonempty bounded subsets, `directedHausdorffDistUnderTranslation` is at most
`hausdorffDistUnderTranslation`. -/
theorem directedHausdorffDistUnderTranslation_le_hausdorffDistUnderTranslation {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    directedHausdorffDistUnderTranslation s t ≤ hausdorffDistUnderTranslation s t :=
  ENNReal.toReal_mono (hausdorffEDistUnderTranslation_ne_top hs ht bs bt)
    (directedHausdorffEDistUnderTranslation_le_hausdorffEDistUnderTranslation s t)

/-- Linear isometric equivalences preserve `directedHausdorffEDistUnderTranslation`. -/
theorem directedHausdorffEDistUnderTranslation_linearIsometryEquiv
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s t : Set E) :
    directedHausdorffEDistUnderTranslation (e '' s) (e '' t) =
      directedHausdorffEDistUnderTranslation s t := by
  simp only [directedHausdorffEDistUnderTranslation]
  refine Equiv.iInf_congr e.toEquiv.symm fun τ ↦ ?_
  have hmap : τ +ᵥ (e '' t) = e '' (e.symm τ +ᵥ t) := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e.symm τ + x, ⟨x, hx, rfl⟩, ?_⟩
      simp [map_add]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      simp [map_add]
  rw [hmap, directedHausdorffEDist_image e.isometry]
  rfl

/-- Linear isometric equivalences preserve `hausdorffEDistUnderTranslation`. -/
theorem hausdorffEDistUnderTranslation_linearIsometryEquiv
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s t : Set E) :
    hausdorffEDistUnderTranslation (e '' s) (e '' t) =
      hausdorffEDistUnderTranslation s t := by
  simp only [hausdorffEDistUnderTranslation]
  refine Equiv.iInf_congr e.toEquiv.symm fun τ ↦ ?_
  have hmap : τ +ᵥ (e '' t) = e '' (e.symm τ +ᵥ t) := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e.symm τ + x, ⟨x, hx, rfl⟩, ?_⟩
      simp [map_add]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      simp [map_add]
  rw [hmap, _root_.Metric.hausdorffEDist_image e.isometry]
  rfl

/-- Linear isometric equivalences preserve `directedHausdorffDistUnderTranslation`. -/
theorem directedHausdorffDistUnderTranslation_linearIsometryEquiv
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s t : Set E) :
    directedHausdorffDistUnderTranslation (e '' s) (e '' t) =
      directedHausdorffDistUnderTranslation s t := by
  simp [directedHausdorffDistUnderTranslation,
    directedHausdorffEDistUnderTranslation_linearIsometryEquiv]

/-- Linear isometric equivalences preserve `hausdorffDistUnderTranslation`. -/
theorem hausdorffDistUnderTranslation_linearIsometryEquiv
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s t : Set E) :
    hausdorffDistUnderTranslation (e '' s) (e '' t) =
      hausdorffDistUnderTranslation s t := by
  simp [hausdorffDistUnderTranslation, hausdorffEDistUnderTranslation_linearIsometryEquiv]

/-- Perturbing the translation by `τ₁ - τ₂` changes `directedHausdorffEDist` by at most
`edist τ₁ τ₂`. -/
private theorem directedHausdorffEDist_vadd_le_add_edist (s t : Set E) (τ₁ τ₂ : E) :
    directedHausdorffEDist s (τ₁ +ᵥ t) ≤
      directedHausdorffEDist s (τ₂ +ᵥ t) + edist τ₁ τ₂ := by
  refine (directedHausdorffEDist_triangle s (τ₂ +ᵥ t) (τ₁ +ᵥ t)).trans ?_
  gcongr
  refine directedHausdorffEDist_le_of_mem_edist fun y hy ↦ ?_
  rcases hy with ⟨z, hz, rfl⟩
  refine ⟨τ₁ + z, ⟨z, hz, rfl⟩, ?_⟩
  change edist (τ₂ + z) (τ₁ + z) ≤ edist τ₁ τ₂
  rw [edist_comm, edist_add_right]

/-- Perturbing the translation by `τ₁ - τ₂` changes `Metric.hausdorffEDist` by at most
`edist τ₁ τ₂`. -/
private theorem hausdorffEDist_vadd_le_add_edist (s t : Set E) (τ₁ τ₂ : E) :
    _root_.Metric.hausdorffEDist s (τ₁ +ᵥ t) ≤
      _root_.Metric.hausdorffEDist s (τ₂ +ᵥ t) + edist τ₁ τ₂ := by
  refine (_root_.Metric.hausdorffEDist_triangle (t := τ₂ +ᵥ t)).trans ?_
  gcongr
  refine _root_.Metric.hausdorffEDist_le_of_mem_edist (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rcases hy with ⟨z, hz, rfl⟩
    refine ⟨τ₁ + z, ⟨z, hz, rfl⟩, ?_⟩
    change edist (τ₂ + z) (τ₁ + z) ≤ edist τ₁ τ₂
    rw [edist_comm, edist_add_right]
  · rcases hy with ⟨z, hz, rfl⟩
    refine ⟨τ₂ + z, ⟨z, hz, rfl⟩, ?_⟩
    change edist (τ₁ + z) (τ₂ + z) ≤ edist τ₁ τ₂
    rw [edist_add_right]

end UnderTranslation

section Attainment

variable {E : Type*} [NormedAddCommGroup E]

private theorem continuous_directedHausdorffDist_vadd {s t : Set E}
    (ht : t.Nonempty) (bs : Bornology.IsBounded s) :
    Continuous (fun τ : E ↦ directedHausdorffDist s (τ +ᵥ t)) := by
  refine LipschitzWith.continuous (K := 1) fun τ₁ τ₂ ↦ ?_
  simp only [ENNReal.coe_one, one_mul, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := directedHausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_vadd τ₁ ht) bs
  have h2 := directedHausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_vadd τ₂ ht) bs
  rw [Real.dist_eq, abs_le]
  constructor
  · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, edist_ne_top τ₂ τ₁⟩)
      (directedHausdorffEDist_vadd_le_add_edist s t τ₂ τ₁)
    rw [ENNReal.toReal_add h1 (edist_ne_top τ₂ τ₁), edist_comm, ← dist_edist] at hle
    change directedHausdorffDist s (τ₂ +ᵥ t) ≤
      directedHausdorffDist s (τ₁ +ᵥ t) + dist τ₁ τ₂ at hle
    linarith
  · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2, edist_ne_top τ₁ τ₂⟩)
      (directedHausdorffEDist_vadd_le_add_edist s t τ₁ τ₂)
    rw [ENNReal.toReal_add h2 (edist_ne_top τ₁ τ₂), ← dist_edist] at hle
    change directedHausdorffDist s (τ₁ +ᵥ t) ≤
      directedHausdorffDist s (τ₂ +ᵥ t) + dist τ₁ τ₂ at hle
    linarith

private theorem continuous_hausdorffDist_vadd {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    Continuous (fun τ : E ↦ _root_.Metric.hausdorffDist s (τ +ᵥ t)) := by
  refine LipschitzWith.continuous (K := 1) fun τ₁ τ₂ ↦ ?_
  simp only [ENNReal.coe_one, one_mul, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs (nonempty_vadd τ₁ ht) bs
    (isBounded_vadd τ₁ bt)
  have h2 := _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hs (nonempty_vadd τ₂ ht) bs
    (isBounded_vadd τ₂ bt)
  rw [Real.dist_eq, abs_le]
  constructor
  · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, edist_ne_top τ₂ τ₁⟩)
      (hausdorffEDist_vadd_le_add_edist s t τ₂ τ₁)
    rw [ENNReal.toReal_add h1 (edist_ne_top τ₂ τ₁), edist_comm, ← dist_edist] at hle
    change _root_.Metric.hausdorffDist s (τ₂ +ᵥ t) ≤
      _root_.Metric.hausdorffDist s (τ₁ +ᵥ t) + dist τ₁ τ₂ at hle
    linarith
  · have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2, edist_ne_top τ₁ τ₂⟩)
      (hausdorffEDist_vadd_le_add_edist s t τ₁ τ₂)
    rw [ENNReal.toReal_add h2 (edist_ne_top τ₁ τ₂), ← dist_edist] at hle
    change _root_.Metric.hausdorffDist s (τ₁ +ᵥ t) ≤
      _root_.Metric.hausdorffDist s (τ₂ +ᵥ t) + dist τ₁ τ₂ at hle
    linarith

/-- On a proper normed space, `directedHausdorffDistUnderTranslation s t` is attained at some
translation `τ : E` whenever `s` and `t` are nonempty and bounded. -/
theorem exists_directedHausdorffDist_eq_underTranslation [ProperSpace E] {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    ∃ τ : E, directedHausdorffDist s (τ +ᵥ t) = directedHausdorffDistUnderTranslation s t := by
  rcases hs with ⟨x₀, hx₀⟩
  rcases ht with ⟨y₀, hy₀⟩
  have hneT : t.Nonempty := ⟨y₀, hy₀⟩
  rcases bt.subset_closedBall 0 with ⟨B, hB⟩
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB hy₀)
  let R₀ := directedHausdorffDist s ((0 : E) +ᵥ t)
  have hR₀0 : 0 ≤ R₀ := directedHausdorffDist_nonneg _ _
  let M := ‖x₀‖ + B + R₀ + 1
  have hK : IsCompact (_root_.Metric.closedBall (0 : E) M) := isCompact_closedBall 0 M
  have hKne : (_root_.Metric.closedBall (0 : E) M).Nonempty :=
    ⟨0, _root_.Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨τMin, _, hmin⟩ := hK.exists_isMinOn hKne
    (continuous_directedHausdorffDist_vadd hneT bs).continuousOn
  have hall : ∀ τ : E, directedHausdorffDist s (τMin +ᵥ t) ≤ directedHausdorffDist s (τ +ᵥ t) := by
    intro τ
    by_cases hτ : τ ∈ _root_.Metric.closedBall (0 : E) M
    · exact isMinOn_iff.mp hmin τ hτ
    · have hnorm : M < ‖τ‖ := by
        simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hτ
      have h0K : (0 : E) ∈ _root_.Metric.closedBall (0 : E) M :=
        _root_.Metric.mem_closedBall_self (by positivity)
      have hmin0 : directedHausdorffDist s (τMin +ᵥ t) ≤ R₀ := isMinOn_iff.mp hmin 0 h0K
      have hneτ : (τ +ᵥ t).Nonempty := nonempty_vadd τ hneT
      have hfar : R₀ ≤ directedHausdorffDist s (τ +ᵥ t) := by
        have hinf : ENNReal.ofReal R₀ ≤ _root_.Metric.infEDist x₀ (τ +ᵥ t) := by
          rw [_root_.Metric.le_infEDist]
          rintro _ ⟨y, hy, rfl⟩
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have hyB : ‖y‖ ≤ B := by simpa [dist_zero_right] using hB hy
          have htri : ‖τ‖ - ‖x₀‖ - ‖y‖ ≤ ‖x₀ - (τ + y)‖ := by
            have h1 : ‖τ‖ ≤ ‖τ + y‖ + ‖y‖ := by simpa using norm_sub_le (τ + y) y
            have h2 : ‖τ + y‖ ≤ ‖x₀‖ + ‖x₀ - (τ + y)‖ := by
              have := norm_add_le x₀ (τ + y - x₀)
              simpa [norm_sub_rev] using this
            linarith
          change R₀ ≤ dist x₀ (τ + y)
          rw [dist_eq_norm]
          dsimp only [M] at hnorm
          linarith
        have hed := hinf.trans (infEDist_le_directedHausdorffEDist_of_mem hx₀)
        have hfin := directedHausdorffEDist_ne_top_of_nonempty_of_bounded hneτ bs
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hed
      exact hmin0.trans hfar
  refine ⟨τMin, le_antisymm ?_ (directedHausdorffDistUnderTranslation_le hneT bs τMin)⟩
  have hfinMin := directedHausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_vadd τMin hneT) bs
  have hed_le : directedHausdorffEDist s (τMin +ᵥ t) ≤
      directedHausdorffEDistUnderTranslation s t := by
    refine le_iInf fun τ ↦ ?_
    have hfinτ := directedHausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_vadd τ hneT) bs
    exact (ENNReal.toReal_le_toReal hfinMin hfinτ).mp (hall τ)
  exact ENNReal.toReal_mono (directedHausdorffEDistUnderTranslation_ne_top hneT bs) hed_le

/-- On a proper normed space, `hausdorffDistUnderTranslation s t` is attained at some translation
`τ : E` for nonempty bounded sets `s` and `t`. -/
theorem exists_hausdorffDist_eq_underTranslation [ProperSpace E] {s t : Set E}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    ∃ τ : E, _root_.Metric.hausdorffDist s (τ +ᵥ t) = hausdorffDistUnderTranslation s t := by
  rcases hs with ⟨x₀, hx₀⟩
  rcases ht with ⟨y₀, hy₀⟩
  have hneS : s.Nonempty := ⟨x₀, hx₀⟩
  have hneT : t.Nonempty := ⟨y₀, hy₀⟩
  rcases bt.subset_closedBall 0 with ⟨B, hB⟩
  have hB0 : 0 ≤ B := dist_nonneg.trans (hB hy₀)
  let R₀ := _root_.Metric.hausdorffDist s ((0 : E) +ᵥ t)
  have hR₀0 : 0 ≤ R₀ := _root_.Metric.hausdorffDist_nonneg
  let M := ‖x₀‖ + B + R₀ + 1
  have hK : IsCompact (_root_.Metric.closedBall (0 : E) M) := isCompact_closedBall 0 M
  have hKne : (_root_.Metric.closedBall (0 : E) M).Nonempty :=
    ⟨0, _root_.Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨τMin, _, hmin⟩ := hK.exists_isMinOn hKne
    (continuous_hausdorffDist_vadd hneS hneT bs bt).continuousOn
  have hall : ∀ τ : E,
      _root_.Metric.hausdorffDist s (τMin +ᵥ t) ≤ _root_.Metric.hausdorffDist s (τ +ᵥ t) := by
    intro τ
    by_cases hτ : τ ∈ _root_.Metric.closedBall (0 : E) M
    · exact isMinOn_iff.mp hmin τ hτ
    · have hnorm : M < ‖τ‖ := by
        simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hτ
      have h0K : (0 : E) ∈ _root_.Metric.closedBall (0 : E) M :=
        _root_.Metric.mem_closedBall_self (by positivity)
      have hmin0 : _root_.Metric.hausdorffDist s (τMin +ᵥ t) ≤ R₀ := isMinOn_iff.mp hmin 0 h0K
      have hneτ : (τ +ᵥ t).Nonempty := nonempty_vadd τ hneT
      have hfar : R₀ ≤ directedHausdorffDist s (τ +ᵥ t) := by
        have hinf : ENNReal.ofReal R₀ ≤ _root_.Metric.infEDist x₀ (τ +ᵥ t) := by
          rw [_root_.Metric.le_infEDist]
          rintro _ ⟨y, hy, rfl⟩
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have hyB : ‖y‖ ≤ B := by simpa [dist_zero_right] using hB hy
          have htri : ‖τ‖ - ‖x₀‖ - ‖y‖ ≤ ‖x₀ - (τ + y)‖ := by
            have h1 : ‖τ‖ ≤ ‖τ + y‖ + ‖y‖ := by simpa using norm_sub_le (τ + y) y
            have h2 : ‖τ + y‖ ≤ ‖x₀‖ + ‖x₀ - (τ + y)‖ := by
              have := norm_add_le x₀ (τ + y - x₀)
              simpa [norm_sub_rev] using this
            linarith
          change R₀ ≤ dist x₀ (τ + y)
          rw [dist_eq_norm]
          dsimp only [M] at hnorm
          linarith
        have hed := hinf.trans (infEDist_le_directedHausdorffEDist_of_mem hx₀)
        have hfin := directedHausdorffEDist_ne_top_of_nonempty_of_bounded hneτ bs
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hed
      exact hmin0.trans (hfar.trans (directedHausdorffDist_le_hausdorffDist hneS hneτ bs
        (isBounded_vadd τ bt)))
  refine ⟨τMin, le_antisymm ?_ (hausdorffDistUnderTranslation_le hneS hneT bs bt τMin)⟩
  have hfinMin := _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hneS
    (nonempty_vadd τMin hneT) bs (isBounded_vadd τMin bt)
  have hed_le : _root_.Metric.hausdorffEDist s (τMin +ᵥ t) ≤
      hausdorffEDistUnderTranslation s t := by
    refine le_iInf fun τ ↦ ?_
    have hfinτ := _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hneS
      (nonempty_vadd τ hneT) bs (isBounded_vadd τ bt)
    exact (ENNReal.toReal_le_toReal hfinMin hfinτ).mp (hall τ)
  exact ENNReal.toReal_mono (hausdorffEDistUnderTranslation_ne_top hneS hneT bs bt) hed_le

/-- Exact decision equivalence for `directedHausdorffDistUnderTranslation s t ≤ r` on a proper
normed space when `s` and `t` are nonempty and bounded. -/
theorem directedHausdorffDistUnderTranslation_le_iff [ProperSpace E] {s t : Set E} {r : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    directedHausdorffDistUnderTranslation s t ≤ r ↔
      ∃ τ : E, directedHausdorffDist s (τ +ᵥ t) ≤ r := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := exists_directedHausdorffDist_eq_underTranslation hs ht bs bt
    exact ⟨τ, hτ.le.trans h⟩
  · rintro ⟨τ, hτ⟩
    exact (directedHausdorffDistUnderTranslation_le ht bs τ).trans hτ

/-- Exact decision equivalence for `hausdorffDistUnderTranslation s t ≤ r` on a proper normed
space when `s` and `t` are nonempty and bounded. -/
theorem hausdorffDistUnderTranslation_le_iff [ProperSpace E] {s t : Set E} {r : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) :
    hausdorffDistUnderTranslation s t ≤ r ↔
      ∃ τ : E, _root_.Metric.hausdorffDist s (τ +ᵥ t) ≤ r := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := exists_hausdorffDist_eq_underTranslation hs ht bs bt
    exact ⟨τ, hτ.le.trans h⟩
  · rintro ⟨τ, hτ⟩
    exact (hausdorffDistUnderTranslation_le hs ht bs bt τ).trans hτ

end Attainment

section PlanarL1Linf

/-- The canonical planar linear isometry equivalence between `ℓ₁²` and `ℓ∞²`, sending `(x, y)` to
`(x + y, x - y)`. -/
noncomputable def planarL1EquivLinf :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) where
  toFun p := WithLp.toLp ⊤ ![p.ofLp 0 + p.ofLp 1, p.ofLp 0 - p.ofLp 1]
  invFun q := WithLp.toLp 1 ![(q.ofLp 0 + q.ofLp 1) / 2, (q.ofLp 0 - q.ofLp 1) / 2]
  map_add' p₁ p₂ := by
    ext i
    fin_cases i <;> (dsimp; ring)
  map_smul' c p := by
    ext i
    fin_cases i <;> (dsimp; ring)
  left_inv p := by
    ext i
    fin_cases i <;> (dsimp; ring)
  right_inv q := by
    ext i
    fin_cases i <;> (dsimp; ring)
  norm_map' p := by
    change ‖(WithLp.toLp ⊤ ![p.ofLp 0 + p.ofLp 1, p.ofLp 0 - p.ofLp 1] :
      PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))‖ = ‖p‖
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs]
    have hsup : (⨆ i : Fin 2,
        |(WithLp.toLp ⊤ ![p.ofLp 0 + p.ofLp 1, p.ofLp 0 - p.ofLp 1] :
          PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) i|) =
        max |p.ofLp 0 + p.ofLp 1| |p.ofLp 0 - p.ofLp 1| := by
      apply le_antisymm
      · refine ciSup_le fun i ↦ ?_
        fin_cases i
        · exact le_max_left |p.ofLp 0 + p.ofLp 1| |p.ofLp 0 - p.ofLp 1|
        · exact le_max_right |p.ofLp 0 + p.ofLp 1| |p.ofLp 0 - p.ofLp 1|
      · refine max_le ?_ ?_
        · exact le_ciSup (f := fun i : Fin 2 ↦
            |(WithLp.toLp ⊤ ![p.ofLp 0 + p.ofLp 1, p.ofLp 0 - p.ofLp 1] :
              PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) i|)
            (Finite.bddAbove_range _) (0 : Fin 2)
        · exact le_ciSup (f := fun i : Fin 2 ↦
            |(WithLp.toLp ⊤ ![p.ofLp 0 + p.ofLp 1, p.ofLp 0 - p.ofLp 1] :
              PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) i|)
            (Finite.bddAbove_range _) (1 : Fin 2)
    rw [hsup]
    rcases le_total 0 (p.ofLp 0) with hx | hx <;> rcases le_total 0 (p.ofLp 1) with hy | hy
    · have hsum : |p.ofLp 0 + p.ofLp 1| = p.ofLp 0 + p.ofLp 1 := abs_of_nonneg (by linarith)
      rw [abs_of_nonneg hx, abs_of_nonneg hy, hsum,
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · have hdiff : |p.ofLp 0 - p.ofLp 1| = p.ofLp 0 - p.ofLp 1 := abs_of_nonneg (by linarith)
      rw [abs_of_nonneg hx, abs_of_nonpos hy, hdiff,
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
    · have hdiff : |p.ofLp 0 - p.ofLp 1| = -(p.ofLp 0 - p.ofLp 1) := abs_of_nonpos (by linarith)
      rw [abs_of_nonpos hx, abs_of_nonneg hy, hdiff,
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
    · have hsum : |p.ofLp 0 + p.ofLp 1| = -(p.ofLp 0 + p.ofLp 1) := abs_of_nonpos (by linarith)
      rw [abs_of_nonpos hx, abs_of_nonpos hy, hsum,
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring

@[simp]
theorem planarL1EquivLinf_apply_zero (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    (planarL1EquivLinf p).ofLp 0 = p.ofLp 0 + p.ofLp 1 := by
  simp [planarL1EquivLinf]

@[simp]
theorem planarL1EquivLinf_apply_one (p : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    (planarL1EquivLinf p).ofLp 1 = p.ofLp 0 - p.ofLp 1 := by
  simp [planarL1EquivLinf]

-- Non-degenerate benchmark witness verifying translational reduction on `{0, 2}` vs `{1}`
example :
    let s : Set ℝ := {0, 2}
    let t : Set ℝ := {1}
    directedHausdorffDist s t = 1 ∧ directedHausdorffDist t s = 1 ∧
      hausdorffDistUnderTranslation s t = 1 ∧
      directedHausdorffDistUnderTranslation t s = 0 := by
  intro s t
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  have ht : t.Nonempty := ⟨1, by simp [t]⟩
  have hcs : IsCompact s := (Set.Finite.insert 0 (Set.finite_singleton 2)).isCompact
  have hct : IsCompact t := (Set.finite_singleton 1).isCompact
  have hst1 : directedHausdorffDist s t ≤ 1 := by
    refine directedHausdorffDist_le_of_mem_dist zero_le_one fun x hx ↦ ⟨1, rfl, ?_⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [Real.dist_eq]
  have hst_ge : 1 ≤ directedHausdorffDist s t := by
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_directedHausdorffDist_le ht hct hcs.isBounded le_rfl
      (x := 0) (by simp [s])
    simp only [t, Set.mem_singleton_iff] at hy
    subst hy
    norm_num [Real.dist_eq] at hxy
    exact hxy
  have hts1 : directedHausdorffDist t s ≤ 1 := by
    refine directedHausdorffDist_le_of_mem_dist zero_le_one fun x hx ↦ ⟨0, by simp [s], ?_⟩
    simp only [t, Set.mem_singleton_iff] at hx
    subst hx
    norm_num [Real.dist_eq]
  have hts_ge : 1 ≤ directedHausdorffDist t s := by
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_directedHausdorffDist_le hs hcs hct.isBounded le_rfl
      (x := 1) (by simp [t])
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> norm_num [Real.dist_eq] at hxy <;> exact hxy
  have htrans_le : hausdorffDistUnderTranslation s t ≤ 1 := by
    refine (hausdorffDistUnderTranslation_le hs ht hcs.isBounded hct.isBounded (0 : ℝ)).trans ?_
    rw [zero_vadd, hausdorffDist_eq_max_directed hs ht hcs.isBounded hct.isBounded]
    exact max_le hst1 hts1
  have htrans_ge : 1 ≤ hausdorffDistUnderTranslation s t := by
    obtain ⟨τ, hτ⟩ := exists_hausdorffDist_eq_underTranslation hs ht hcs.isBounded hct.isBounded
    rw [← hτ]
    have hct' : IsCompact (τ +ᵥ t) := by
      rw [vadd_set_eq_image_vadd]
      exact hct.image (continuous_const_add τ)
    have ht' : (τ +ᵥ t).Nonempty := nonempty_vadd τ ht
    obtain ⟨h1, _⟩ := (hausdorffDist_le_iff_of_isCompact hs ht' hcs hct'
      _root_.Metric.hausdorffDist_nonneg).mp le_rfl
    obtain ⟨y₁, ⟨_, hz₁, rfl⟩, hy₁⟩ := h1 0 (by simp [s])
    obtain ⟨y₂, ⟨_, hz₂, rfl⟩, hy₂⟩ := h1 2 (by simp [s])
    simp only [t, Set.mem_singleton_iff] at hz₁ hz₂
    subst hz₁; subst hz₂
    change dist (0 : ℝ) (τ + 1) ≤ _ at hy₁
    change dist (2 : ℝ) (τ + 1) ≤ _ at hy₂
    rw [Real.dist_eq, abs_le] at hy₁ hy₂
    linarith
  have hdtrans : directedHausdorffDistUnderTranslation t s = 0 := by
    refine le_antisymm ?_ (directedHausdorffDistUnderTranslation_nonneg t s)
    refine (directedHausdorffDistUnderTranslation_le hs hct.isBounded (1 : ℝ)).trans ?_
    refine directedHausdorffDist_le_of_mem_dist le_rfl fun x hx ↦ ?_
    simp only [t, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, ⟨0, by simp [s], by norm_num⟩, by simp⟩
  exact ⟨le_antisymm hst1 hst_ge, le_antisymm hts1 hts_ge, le_antisymm htrans_le htrans_ge,
    hdtrans⟩

end PlanarL1Linf

end PaperLib.Metric
