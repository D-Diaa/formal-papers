/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chebyshev Radius, Eccentricity, and Chebyshev Centers in Metric Spaces

Given a subset $S$ of an extended pseudometric space $(X, d)$ and a subset $C \subseteq X$ of
admissible centers, the *eccentricity* (or *farthest-point distance*) of $S$ from $x \in X$ is
$$\mathrm{ecc}_S(x) := \sup_{y \in S} d(x, y) \in [0, \infty],$$
the *Chebyshev radius* of $S$ relative to $C$ is
$$r_C(S) := \inf_{x \in C} \mathrm{ecc}_S(x) \in [0, \infty],$$
and a point $x \in X$ is a *Chebyshev center* of $S$ in $C$ if $x \in C$ and
$\mathrm{ecc}_S(x) = r_C(S)$. Geometrically, $r_C(S)$ is the infimal radius of a closed ball
centered in $C$ that encloses $S$, and a Chebyshev center realizes this minimal enclosing radius.

This module develops both the extended-real (`ℝ≥0∞`) theory on `PseudoEMetricSpace`
(`Metric.eeccentricity`, `Metric.echebyshevRadius`, `Metric.IsChebyshevCenter`) and the real-valued
(`ℝ`) theory (`Metric.eccentricity`, `Metric.relChebyshevRadius`), together with boundedness
equivalences, monotonicity and left-antitonicity, closure invariance, Jung's diameter lower bound
$\mathrm{diam}(S) \le 2\, r_C(S)$, intrinsic sandwiching
$\frac{1}{2}\mathrm{diam}(S) \le r_S(S) \le \mathrm{diam}(S)$, Lipschitz and isometric
functoriality, exact evaluation criteria, and concrete evaluations on real compact intervals,
Euclidean disks in $\mathbb{R}^2$, and discrete two-point sets. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.eeccentricity`: extended eccentricity $\sup_{y \in s} \mathrm{edist}(x, y)$ of `s` from
  `x` in a `PseudoEMetricSpace`.
- `Metric.echebyshevRadius`: extended Chebyshev radius $\inf_{x \in c} \mathrm{ecc}_s(x)$ of `s`
  relative to `c`.
- `Metric.relChebyshevRadius`: real-valued Chebyshev radius `ENNReal.toReal (echebyshevRadius c s)`.
- `Metric.IsChebyshevCenter`: Chebyshev center predicate
  `x ∈ c ∧ eeccentricity s x = echebyshevRadius c s`.
- `Metric.eccentricity`: real-valued eccentricity `ENNReal.toReal (eeccentricity s x)` in a
  `PseudoMetricSpace`.

## Main results

- `Metric.eeccentricity_def`, `Metric.edist_le_eeccentricity`, `Metric.eeccentricity_le`,
  `Metric.eeccentricity_le_iff`, `Metric.lt_eeccentricity_iff`, `Metric.eeccentricity_empty`,
  `Metric.eeccentricity_singleton`, `Metric.eeccentricity_insert`, `Metric.eeccentricity_mono`,
  `Metric.eeccentricity_closure`: supremum, lattice, and closure API for extended eccentricity.
- `Metric.echebyshevRadius_def`, `Metric.relChebyshevRadius_def`,
  `Metric.relChebyshevRadius_nonneg`, `Metric.echebyshevRadius_le`, `Metric.le_echebyshevRadius`,
  `Metric.le_echebyshevRadius_iff`, `Metric.echebyshevRadius_empty_left`,
  `Metric.echebyshevRadius_empty_right`, `Metric.echebyshevRadius_univ_empty_right`,
  `Metric.relChebyshevRadius_empty_left`, `Metric.relChebyshevRadius_empty_right`,
  `Metric.echebyshevRadius_singleton_left`, `Metric.echebyshevRadius_mono`,
  `Metric.echebyshevRadius_anti_left`, `Metric.echebyshevRadius_closure`,
  `Metric.relChebyshevRadius_closure`, `Metric.echebyshevRadius_eq_of_le_of_ge`: extended and real
  Chebyshev radii and infimum calculus.
- `Metric.isChebyshevCenter_def`, `Metric.IsChebyshevCenter.mem`,
  `Metric.IsChebyshevCenter.eeccentricity_eq`, `Metric.isChebyshevCenter_iff_eeccentricity_le`,
  `Metric.isChebyshevCenter_singleton_left`, `Metric.isChebyshevCenter_closure_iff`,
  `Metric.IsChebyshevCenter.mono_left`: Chebyshev center characterizations and stability properties.
- `Metric.ediam_le_two_mul_eeccentricity`, `Metric.ediam_le_two_mul_echebyshevRadius`,
  `Metric.echebyshevRadius_self_le_ediam`, `LipschitzWith.eeccentricity_image_le`,
  `Isometry.eeccentricity_image`, `Isometry.echebyshevRadius_image`,
  `Isometry.relChebyshevRadius_image`, `IsometryEquiv.echebyshevRadius_univ_image`,
  `IsometryEquiv.relChebyshevRadius_univ_image`: extended diameter bounds and Lipschitz/isometric
  transformation laws.
- `Metric.eccentricity_def`, `Metric.eccentricity_nonneg`, `Metric.eccentricity_empty`,
  `Metric.eccentricity_singleton`, `Metric.eeccentricity_le_of_forall_dist_le`,
  `Metric.subset_closedBall_iff_eeccentricity_le`, `Metric.isBounded_iff_eeccentricity_ne_top`,
  `Bornology.IsBounded.eeccentricity_ne_top`, `Metric.eeccentricity_eq_top_of_not_isBounded`,
  `Metric.dist_le_eccentricity`, `Bornology.IsBounded.dist_le_eccentricity`,
  `Metric.eccentricity_le_of_forall_dist_le`,
  `Metric.eccentricity_le_of_forall_dist_le_of_nonempty`, `Metric.eccentricity_le_iff_of_nonneg`,
  `Bornology.IsBounded.eccentricity_le_iff_of_nonneg`, `Metric.subset_closedBall_eccentricity`,
  `Bornology.IsBounded.subset_closedBall_eccentricity`, `Metric.eccentricity_mono`,
  `Bornology.IsBounded.eccentricity_mono`, `Metric.eccentricity_closure`: real-valued eccentricity
  and boundedness characterizations.
- `Metric.relChebyshevRadius_singleton_left`, `Bornology.IsBounded.echebyshevRadius_ne_top`,
  `Metric.relChebyshevRadius_le`, `Bornology.IsBounded.relChebyshevRadius_le`,
  `Metric.le_relChebyshevRadius`, `Metric.relChebyshevRadius_mono`,
  `Metric.relChebyshevRadius_anti_left`, `Metric.diam_le_two_mul_relChebyshevRadius`,
  `Bornology.IsBounded.diam_le_two_mul_relChebyshevRadius`,
  `Bornology.IsBounded.relChebyshevRadius_self_le_diam`, `Isometry.eccentricity_image`: real-valued
  Chebyshev radius bounds, monotonicity, and Jung diameter bounds.
- `Metric.relChebyshevRadius_eq_of_le_of_ge`, `Metric.IsChebyshevCenter.eccentricity_eq`,
  `Metric.isChebyshevCenter_iff_eccentricity_eq`, `Metric.isChebyshevCenter_iff_forall_dist_le`:
  exact real evaluation and center characterizations.
- `Metric.relChebyshevRadius_Icc_real`, `Metric.isChebyshevCenter_Icc_real`,
  `Metric.relChebyshevRadius_closedBall_euclidean`, `Metric.isChebyshevCenter_closedBall_euclidean`,
  `Metric.isChebyshevCenter_closedBall_euclidean_iff`, `Metric.relChebyshevRadius_pair_real`,
  `Metric.isChebyshevCenter_univ_pair_real`, `Metric.isChebyshevCenter_self_pair_real`: concrete
  evaluation examples and constrained-vs-unconstrained separation results.

## References

- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics **28**, Cambridge University Press, 1990, `doi:10.1017/cbo9780511526152`.

## Tags

metric space, Chebyshev center, Chebyshev radius, eccentricity, Jung inequality
-/

public section

open Set
open scoped NNReal ENNReal

namespace Metric

/-! ### Extended Eccentricity, Chebyshev Radius, and Chebyshev Centers -/

section PseudoEMetricSpace

variable {α : Type*} [PseudoEMetricSpace α]

/-- The extended eccentricity (farthest-point distance) of a subset `s` from a point `x` in an
extended pseudometric space: `⨆ y ∈ s, edist x y`. -/
@[expose]
noncomputable def eeccentricity (s : Set α) (x : α) : ℝ≥0∞ :=
  ⨆ y ∈ s, edist x y

/-- The extended Chebyshev radius of a subset `s` relative to a candidate center set `c`:
`⨅ x ∈ c, eeccentricity s x`. -/
@[expose]
noncomputable def echebyshevRadius (c s : Set α) : ℝ≥0∞ :=
  ⨅ x ∈ c, eeccentricity s x

/-- The real-valued Chebyshev radius of `s` relative to `c`:
`ENNReal.toReal (echebyshevRadius c s)`. Defaults to `0` when `echebyshevRadius c s = ⊤`. -/
@[expose]
noncomputable def relChebyshevRadius (c s : Set α) : ℝ :=
  ENNReal.toReal (echebyshevRadius c s)

/-- A point `x` is a Chebyshev center of `s` relative to `c` if `x ∈ c` and its extended
eccentricity `eeccentricity s x` attains `echebyshevRadius c s`. -/
@[expose]
def IsChebyshevCenter (c s : Set α) (x : α) : Prop :=
  x ∈ c ∧ eeccentricity s x = echebyshevRadius c s

/-- Equational unfolding of `Metric.eeccentricity`. -/
theorem eeccentricity_def (s : Set α) (x : α) :
    eeccentricity s x = ⨆ y ∈ s, edist x y :=
  rfl

/-- Equational unfolding of `Metric.echebyshevRadius`. -/
theorem echebyshevRadius_def (c s : Set α) :
    echebyshevRadius c s = ⨅ x ∈ c, eeccentricity s x :=
  rfl

/-- Equational unfolding of `Metric.relChebyshevRadius`. -/
theorem relChebyshevRadius_def (c s : Set α) :
    relChebyshevRadius c s = ENNReal.toReal (echebyshevRadius c s) :=
  rfl

/-- Real-valued Chebyshev radius is always nonnegative. -/
theorem relChebyshevRadius_nonneg (c s : Set α) : 0 ≤ relChebyshevRadius c s :=
  ENNReal.toReal_nonneg

/-- Unfolding characterization of `Metric.IsChebyshevCenter`. -/
theorem isChebyshevCenter_def (c s : Set α) (x : α) :
    IsChebyshevCenter c s x ↔ x ∈ c ∧ eeccentricity s x = echebyshevRadius c s :=
  Iff.rfl

/-- Every point `y ∈ s` satisfies `edist x y ≤ eeccentricity s x`. -/
theorem edist_le_eeccentricity {s : Set α} {x y : α} (hy : y ∈ s) :
    edist x y ≤ eeccentricity s x :=
  le_iSup₂ (f := fun y (_ : y ∈ s) ↦ edist x y) y hy

/-- Upper bound criterion for `Metric.eeccentricity`. -/
theorem eeccentricity_le {s : Set α} {x : α} {r : ℝ≥0∞} (h : ∀ y ∈ s, edist x y ≤ r) :
    eeccentricity s x ≤ r :=
  iSup₂_le h

/-- Universal characterization of upper bounds on `Metric.eeccentricity`. -/
theorem eeccentricity_le_iff {s : Set α} {x : α} {r : ℝ≥0∞} :
    eeccentricity s x ≤ r ↔ ∀ y ∈ s, edist x y ≤ r := by
  simp only [eeccentricity, iSup_le_iff]

/-- Existential characterization of strict lower bounds on `Metric.eeccentricity`. -/
theorem lt_eeccentricity_iff {s : Set α} {x : α} {r : ℝ≥0∞} :
    r < eeccentricity s x ↔ ∃ y ∈ s, r < edist x y := by
  simp only [eeccentricity, lt_iSup_iff, exists_prop]

/-- The extended eccentricity of the empty set is `0`. -/
@[simp, grind =]
theorem eeccentricity_empty (x : α) : eeccentricity (∅ : Set α) x = 0 := by
  simp [eeccentricity]

/-- The extended eccentricity of a singleton `{y}` from `x` equals `edist x y`. -/
@[simp, grind =]
theorem eeccentricity_singleton (x y : α) : eeccentricity ({y} : Set α) x = edist x y := by
  simp [eeccentricity]

/-- Extended eccentricity of an inserted set `insert y s`. -/
@[simp]
theorem eeccentricity_insert (x y : α) (s : Set α) :
    eeccentricity (insert y s) x = max (edist x y) (eeccentricity s x) := by
  refine le_antisymm (eeccentricity_le ?_) (max_le (edist_le_eeccentricity (mem_insert y s)) ?_)
  · rintro z (rfl | hz)
    · exact le_max_left _ _
    · exact (edist_le_eeccentricity hz).trans (le_max_right _ _)
  · exact eeccentricity_le fun z hz ↦ edist_le_eeccentricity (subset_insert y s hz)

/-- Extended eccentricity is monotone with respect to set inclusion in `s`. -/
@[gcongr]
theorem eeccentricity_mono {s t : Set α} (h : s ⊆ t) (x : α) :
    eeccentricity s x ≤ eeccentricity t x :=
  eeccentricity_le fun _ hy ↦ edist_le_eeccentricity (h hy)

/-- Taking the topological closure of `s` preserves `Metric.eeccentricity`. -/
@[simp]
theorem eeccentricity_closure (s : Set α) (x : α) :
    eeccentricity (closure s) x = eeccentricity s x := by
  refine le_antisymm ?_ (eeccentricity_mono subset_closure x)
  refine eeccentricity_le fun y hy ↦ ?_
  have hclosed : IsClosed {z : α | edist x z ≤ eeccentricity s x} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  exact hclosed.closure_subset_iff.mpr (fun _ hz ↦ edist_le_eeccentricity hz) hy

/-- For every candidate center `x ∈ c`, `echebyshevRadius c s ≤ eeccentricity s x`. -/
theorem echebyshevRadius_le {c s : Set α} {x : α} (hx : x ∈ c) :
    echebyshevRadius c s ≤ eeccentricity s x :=
  iInf₂_le (f := fun x (_ : x ∈ c) ↦ eeccentricity s x) x hx

/-- Lower bound criterion for `Metric.echebyshevRadius`. -/
theorem le_echebyshevRadius {c s : Set α} {r : ℝ≥0∞} (h : ∀ x ∈ c, r ≤ eeccentricity s x) :
    r ≤ echebyshevRadius c s :=
  le_iInf₂ h

/-- Universal characterization of lower bounds on `Metric.echebyshevRadius`. -/
theorem le_echebyshevRadius_iff {c s : Set α} {r : ℝ≥0∞} :
    r ≤ echebyshevRadius c s ↔ ∀ x ∈ c, r ≤ eeccentricity s x := by
  simp only [echebyshevRadius, le_iInf_iff]

/-- The extended Chebyshev radius over an empty candidate set `∅` is `⊤`. -/
@[simp, grind =]
theorem echebyshevRadius_empty_left (s : Set α) :
    echebyshevRadius (∅ : Set α) s = ⊤ := by
  simp [echebyshevRadius]

/-- The extended Chebyshev radius of the empty set over a nonempty candidate set `c` is `0`. -/
@[simp]
theorem echebyshevRadius_empty_right {c : Set α} (hc : c.Nonempty) :
    echebyshevRadius c (∅ : Set α) = 0 := by
  refine le_antisymm ?_ bot_le
  obtain ⟨x, hx⟩ := hc
  simpa using echebyshevRadius_le (s := (∅ : Set α)) hx

/-- The ambient extended Chebyshev radius of the empty set in a nonempty space is `0`. -/
theorem echebyshevRadius_univ_empty_right [Nonempty α] :
    echebyshevRadius (Set.univ : Set α) (∅ : Set α) = 0 :=
  echebyshevRadius_empty_right univ_nonempty

/-- The real-valued Chebyshev radius over an empty candidate set `∅` is `0`. -/
@[simp, grind =]
theorem relChebyshevRadius_empty_left (s : Set α) : relChebyshevRadius (∅ : Set α) s = 0 := by
  simp [relChebyshevRadius]

/-- The real-valued Chebyshev radius of the empty set is `0` for every candidate set `c`. -/
@[simp, grind =]
theorem relChebyshevRadius_empty_right (c : Set α) : relChebyshevRadius c (∅ : Set α) = 0 := by
  rcases c.eq_empty_or_nonempty with rfl | hc
  · simp
  · simp [relChebyshevRadius, hc]

/-- The extended Chebyshev radius over a singleton candidate set `{x}` equals
`eeccentricity s x`. -/
@[simp]
theorem echebyshevRadius_singleton_left (x : α) (s : Set α) :
    echebyshevRadius {x} s = eeccentricity s x := by
  simp [echebyshevRadius]

/-- Extended Chebyshev radius is monotone with respect to inclusion in the target set `s`. -/
@[gcongr]
theorem echebyshevRadius_mono {c s t : Set α} (h : s ⊆ t) :
    echebyshevRadius c s ≤ echebyshevRadius c t :=
  le_echebyshevRadius fun x hx ↦ (echebyshevRadius_le hx).trans (eeccentricity_mono h x)

/-- Extended Chebyshev radius is antitone with respect to inclusion in the candidate set `c`. -/
theorem echebyshevRadius_anti_left {c₁ c₂ s : Set α} (h : c₁ ⊆ c₂) :
    echebyshevRadius c₂ s ≤ echebyshevRadius c₁ s :=
  le_echebyshevRadius fun _ hx ↦ echebyshevRadius_le (h hx)

/-- Taking the topological closure of `s` preserves `Metric.echebyshevRadius`. -/
@[simp]
theorem echebyshevRadius_closure (c s : Set α) :
    echebyshevRadius c (closure s) = echebyshevRadius c s := by
  simp only [echebyshevRadius, eeccentricity_closure]

/-- Taking the topological closure of `s` preserves `Metric.relChebyshevRadius`. -/
@[simp]
theorem relChebyshevRadius_closure (c s : Set α) :
    relChebyshevRadius c (closure s) = relChebyshevRadius c s := by
  simp only [relChebyshevRadius, echebyshevRadius_closure]

/-- Squeezing criterion for exact evaluation of `Metric.echebyshevRadius`. -/
theorem echebyshevRadius_eq_of_le_of_ge {c s : Set α} {r : ℝ≥0∞}
    (h_le : ∀ x ∈ c, r ≤ eeccentricity s x) (h_ge : ∃ x₀ ∈ c, eeccentricity s x₀ ≤ r) :
    echebyshevRadius c s = r := by
  obtain ⟨x₀, hx₀, hx₀_le⟩ := h_ge
  exact le_antisymm ((echebyshevRadius_le hx₀).trans hx₀_le) (le_echebyshevRadius h_le)

/-- A Chebyshev center belongs to the candidate set `c`. -/
theorem IsChebyshevCenter.mem {c s : Set α} {x : α} (h : IsChebyshevCenter c s x) : x ∈ c :=
  h.1

/-- A Chebyshev center attains the extended Chebyshev radius. -/
theorem IsChebyshevCenter.eeccentricity_eq {c s : Set α} {x : α}
    (h : IsChebyshevCenter c s x) : eeccentricity s x = echebyshevRadius c s :=
  h.2

/-- Inequality characterization of `Metric.IsChebyshevCenter`: since `echebyshevRadius c s` is
already at most `eeccentricity s x` for `x ∈ c`, equality holds iff `eeccentricity s x ≤ ...`. -/
theorem isChebyshevCenter_iff_eeccentricity_le {c s : Set α} {x : α} :
    IsChebyshevCenter c s x ↔ x ∈ c ∧ eeccentricity s x ≤ echebyshevRadius c s :=
  ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, heq.le⟩,
    fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm hle (echebyshevRadius_le hx)⟩⟩

/-- Every point `x` is a Chebyshev center of `s` relative to `{x}`. -/
@[simp]
theorem isChebyshevCenter_singleton_left (x : α) (s : Set α) :
    IsChebyshevCenter {x} s x :=
  ⟨mem_singleton x, by simp⟩

/-- Taking the topological closure of `s` preserves the set of Chebyshev centers. -/
@[simp]
theorem isChebyshevCenter_closure_iff (c s : Set α) (x : α) :
    IsChebyshevCenter c (closure s) x ↔ IsChebyshevCenter c s x := by
  simp only [IsChebyshevCenter, eeccentricity_closure, echebyshevRadius_closure]

/-- If `x` is a Chebyshev center of `s` over `c₂` and `x ∈ c₁ ⊆ c₂`, then `x` is also a Chebyshev
center of `s` over `c₁`. -/
theorem IsChebyshevCenter.mono_left {c₁ c₂ s : Set α} {x : α} (hsub : c₁ ⊆ c₂) (hx : x ∈ c₁)
    (h : IsChebyshevCenter c₂ s x) : IsChebyshevCenter c₁ s x :=
  isChebyshevCenter_iff_eeccentricity_le.mpr
    ⟨hx, h.eeccentricity_eq.le.trans (echebyshevRadius_anti_left hsub)⟩

/-- Extended diameter is bounded above by twice the extended eccentricity from any point `x`. -/
theorem ediam_le_two_mul_eeccentricity {s : Set α} (hs : s.Nonempty) (x : α) :
    ediam s ≤ 2 * eeccentricity s x := by
  rw [ediam_eq_sSup]
  refine csSup_le (hs.image2 hs) ?_
  rintro _ ⟨y, hy, z, hz, rfl⟩
  calc
    edist y z ≤ edist y x + edist x z := edist_triangle y x z
    _ = edist x y + edist x z := by rw [edist_comm y x]
    _ ≤ eeccentricity s x + eeccentricity s x :=
      add_le_add (edist_le_eeccentricity hy) (edist_le_eeccentricity hz)
    _ = 2 * eeccentricity s x := (two_mul (eeccentricity s x)).symm

/-- Jung's extended diameter inequality: for any nonempty set `s`,
`ediam s ≤ 2 * echebyshevRadius c s`. -/
theorem ediam_le_two_mul_echebyshevRadius {c s : Set α} (hs : s.Nonempty) :
    ediam s ≤ 2 * echebyshevRadius c s := by
  simp_rw [echebyshevRadius_def,
    ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  exact le_iInf₂ fun x _ ↦ ediam_le_two_mul_eeccentricity hs x

/-- For any nonempty set `s`, the intrinsic extended Chebyshev radius `echebyshevRadius s s` is at
most `ediam s`. -/
theorem echebyshevRadius_self_le_ediam {s : Set α} (hs : s.Nonempty) :
    echebyshevRadius s s ≤ ediam s := by
  obtain ⟨x, hx⟩ := hs
  exact (echebyshevRadius_le hx).trans (eeccentricity_le fun _ hy ↦ edist_le_ediam_of_mem hx hy)

end PseudoEMetricSpace

/-! ### Lipschitz and Isometric Functoriality in Extended Pseudometric Spaces -/

section ExtendedMaps

variable {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]

/-- A `K`-Lipschitz map scales extended eccentricity by at most `K`. -/
theorem _root_.LipschitzWith.eeccentricity_image_le {f : α → β} {K : ℝ≥0}
    (hf : LipschitzWith K f) (s : Set α) (x : α) :
    eeccentricity (f '' s) (f x) ≤ K * eeccentricity s x := by
  refine eeccentricity_le ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hf x y).trans (mul_le_mul_right (edist_le_eeccentricity hy) K)

/-- An isometry preserves extended eccentricity of images. -/
theorem _root_.Isometry.eeccentricity_image {f : α → β} (hf : Isometry f) (s : Set α) (x : α) :
    eeccentricity (f '' s) (f x) = eeccentricity s x := by
  refine le_antisymm ?_ (eeccentricity_le fun y hy ↦ ?_)
  · simpa using hf.lipschitzWith.eeccentricity_image_le s x
  · rw [← hf.edist_eq x y]
    exact edist_le_eeccentricity (mem_image_of_mem f hy)

/-- An isometry preserves extended Chebyshev radii of images. -/
theorem _root_.Isometry.echebyshevRadius_image {f : α → β} (hf : Isometry f) (c s : Set α) :
    echebyshevRadius (f '' c) (f '' s) = echebyshevRadius c s := by
  refine le_antisymm ?_ ?_
  · refine le_echebyshevRadius fun x hx ↦ ?_
    rw [← hf.eeccentricity_image s x]
    exact echebyshevRadius_le (mem_image_of_mem f hx)
  · refine le_echebyshevRadius ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.eeccentricity_image s x]
    exact echebyshevRadius_le hx

/-- An isometry preserves real-valued Chebyshev radii of images. -/
theorem _root_.Isometry.relChebyshevRadius_image {f : α → β} (hf : Isometry f) (c s : Set α) :
    relChebyshevRadius (f '' c) (f '' s) = relChebyshevRadius c s := by
  simp only [relChebyshevRadius, hf.echebyshevRadius_image]

/-- A surjective isometry (`IsometryEquiv`) preserves ambient extended Chebyshev radii. -/
theorem _root_.IsometryEquiv.echebyshevRadius_univ_image (e : α ≃ᵢ β) (s : Set α) :
    echebyshevRadius Set.univ (e '' s) = echebyshevRadius Set.univ s := by
  have himg : (e '' Set.univ : Set β) = Set.univ := e.surjective.range_eq ▸ image_univ
  rw [← himg]
  exact e.isometry.echebyshevRadius_image Set.univ s

/-- A surjective isometry (`IsometryEquiv`) preserves ambient real-valued Chebyshev radii. -/
theorem _root_.IsometryEquiv.relChebyshevRadius_univ_image (e : α ≃ᵢ β) (s : Set α) :
    relChebyshevRadius Set.univ (e '' s) = relChebyshevRadius Set.univ s := by
  simp only [relChebyshevRadius, e.echebyshevRadius_univ_image]

end ExtendedMaps

/-! ### Real-Valued Eccentricity, Chebyshev Radius, and Boundedness -/

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α]

/-- The real-valued eccentricity of a subset `s` from a point `x` in a pseudometric space:
`ENNReal.toReal (eeccentricity s x)`. Defaults to `0` when `s` is unbounded. -/
@[expose]
noncomputable def eccentricity (s : Set α) (x : α) : ℝ :=
  ENNReal.toReal (eeccentricity s x)

/-- Equational unfolding of `Metric.eccentricity`. -/
theorem eccentricity_def (s : Set α) (x : α) :
    eccentricity s x = ENNReal.toReal (eeccentricity s x) :=
  rfl

/-- Real-valued eccentricity is always nonnegative. -/
theorem eccentricity_nonneg (s : Set α) (x : α) : 0 ≤ eccentricity s x :=
  ENNReal.toReal_nonneg

/-- The real-valued eccentricity of the empty set is `0`. -/
@[simp, grind =]
theorem eccentricity_empty (x : α) : eccentricity (∅ : Set α) x = 0 := by
  simp [eccentricity]

/-- The real-valued eccentricity of a singleton `{y}` from `x` equals `dist x y`. -/
@[simp, grind =]
theorem eccentricity_singleton (x y : α) : eccentricity ({y} : Set α) x = dist x y := by
  simp [eccentricity, dist_edist]

/-- The real-valued Chebyshev radius over a singleton candidate set `{x}` equals
`eccentricity s x`. -/
@[simp]
theorem relChebyshevRadius_singleton_left (x : α) (s : Set α) :
    relChebyshevRadius {x} s = eccentricity s x := by
  simp [relChebyshevRadius, eccentricity]

/-- If every point of `s` lies within real distance `r` of `x`, then `eeccentricity s x` is at
most `ENNReal.ofReal r`. -/
theorem eeccentricity_le_of_forall_dist_le {s : Set α} {x : α} {r : ℝ}
    (h : ∀ y ∈ s, dist x y ≤ r) : eeccentricity s x ≤ ENNReal.ofReal r :=
  eeccentricity_le fun y hy ↦ (edist_dist x y).symm ▸ ENNReal.ofReal_le_ofReal (h y hy)

/-- For `r ≥ 0`, `s` is contained in `closedBall x r` iff `eeccentricity s x ≤ ENNReal.ofReal r`. -/
theorem subset_closedBall_iff_eeccentricity_le {s : Set α} {x : α} {r : ℝ} (hr : 0 ≤ r) :
    s ⊆ closedBall x r ↔ eeccentricity s x ≤ ENNReal.ofReal r := by
  simp only [subset_def, mem_closedBall, dist_comm _ x, eeccentricity_le_iff, edist_dist,
    ENNReal.ofReal_le_ofReal_iff hr]

/-- In a pseudometric space, `s` is metrically bounded iff `eeccentricity s x ≠ ⊤` for any fixed
basepoint `x`. -/
theorem isBounded_iff_eeccentricity_ne_top {s : Set α} (x : α) :
    Bornology.IsBounded s ↔ eeccentricity s x ≠ ⊤ := by
  rw [isBounded_iff_subset_closedBall x]
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun hx ↦ ?_⟩
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (eeccentricity_le_of_forall_dist_le fun y hy ↦ dist_comm y x ▸ mem_closedBall.mp (hR hy))
  · refine ⟨eccentricity s x, fun y hy ↦ mem_closedBall.mpr ?_⟩
    rw [dist_comm, eccentricity_def, dist_edist]
    exact ENNReal.toReal_mono hx (edist_le_eeccentricity hy)

/-- Every metrically bounded set has finite extended eccentricity from every point `x`. -/
theorem _root_.Bornology.IsBounded.eeccentricity_ne_top {s : Set α}
    (hs : Bornology.IsBounded s) (x : α) : eeccentricity s x ≠ ⊤ :=
  (isBounded_iff_eeccentricity_ne_top x).mp hs

/-- An unbounded set has extended eccentricity `⊤` from every point `x`. -/
theorem eeccentricity_eq_top_of_not_isBounded {s : Set α}
    (hs : ¬ Bornology.IsBounded s) (x : α) : eeccentricity s x = ⊤ :=
  not_ne_iff.mp ((isBounded_iff_eeccentricity_ne_top x).not.mp hs)

/-- If `eeccentricity s x ≠ ⊤`, then every `y ∈ s` satisfies `dist x y ≤ eccentricity s x`. -/
theorem dist_le_eccentricity {s : Set α} {x y : α}
    (hx : eeccentricity s x ≠ ⊤) (hy : y ∈ s) : dist x y ≤ eccentricity s x := by
  rw [eccentricity_def, dist_edist]
  exact ENNReal.toReal_mono hx (edist_le_eeccentricity hy)

/-- In a metrically bounded set `s`, every `y ∈ s` satisfies `dist x y ≤ eccentricity s x`. -/
protected theorem _root_.Bornology.IsBounded.dist_le_eccentricity {s : Set α}
    (hs : Bornology.IsBounded s) {x y : α} (hy : y ∈ s) : dist x y ≤ eccentricity s x :=
  Metric.dist_le_eccentricity (hs.eeccentricity_ne_top x) hy

/-- If `0 ≤ r` and `dist x y ≤ r` for all `y ∈ s`, then `eccentricity s x ≤ r`. -/
theorem eccentricity_le_of_forall_dist_le {s : Set α} {x : α} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ y ∈ s, dist x y ≤ r) : eccentricity s x ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr (eeccentricity_le_of_forall_dist_le h)

/-- If `s` is nonempty and `dist x y ≤ r` for all `y ∈ s`, then `eccentricity s x ≤ r`. -/
theorem eccentricity_le_of_forall_dist_le_of_nonempty {s : Set α} (hs : s.Nonempty)
    {x : α} {r : ℝ} (h : ∀ y ∈ s, dist x y ≤ r) : eccentricity s x ≤ r := by
  obtain ⟨y, hy⟩ := hs
  exact eccentricity_le_of_forall_dist_le (dist_nonneg.trans (h y hy)) h

/-- For `0 ≤ r` and finite `eeccentricity s x`, `eccentricity s x ≤ r ↔ ∀ y ∈ s, dist x y ≤ r`. -/
theorem eccentricity_le_iff_of_nonneg {s : Set α} {x : α} {r : ℝ}
    (hr : 0 ≤ r) (hx : eeccentricity s x ≠ ⊤) :
    eccentricity s x ≤ r ↔ ∀ y ∈ s, dist x y ≤ r :=
  ⟨fun h _ hy ↦ (Metric.dist_le_eccentricity hx hy).trans h, eccentricity_le_of_forall_dist_le hr⟩

/-- For a bounded set `s` and `0 ≤ r`, `eccentricity s x ≤ r ↔ ∀ y ∈ s, dist x y ≤ r`. -/
protected theorem _root_.Bornology.IsBounded.eccentricity_le_iff_of_nonneg {s : Set α}
    (hs : Bornology.IsBounded s) {x : α} {r : ℝ} (hr : 0 ≤ r) :
    eccentricity s x ≤ r ↔ ∀ y ∈ s, dist x y ≤ r :=
  Metric.eccentricity_le_iff_of_nonneg hr (hs.eeccentricity_ne_top x)

/-- If `eeccentricity s x ≠ ⊤`, then `s ⊆ closedBall x (eccentricity s x)`. -/
theorem subset_closedBall_eccentricity {s : Set α} {x : α} (hx : eeccentricity s x ≠ ⊤) :
    s ⊆ closedBall x (eccentricity s x) :=
  fun y hy ↦ mem_closedBall.mpr (dist_comm y x ▸ Metric.dist_le_eccentricity hx hy)

/-- Every bounded set `s` is contained in `closedBall x (eccentricity s x)`. -/
protected theorem _root_.Bornology.IsBounded.subset_closedBall_eccentricity {s : Set α}
    (hs : Bornology.IsBounded s) (x : α) : s ⊆ closedBall x (eccentricity s x) :=
  Metric.subset_closedBall_eccentricity (hs.eeccentricity_ne_top x)

/-- If `s` is bounded and `c` is nonempty, then `echebyshevRadius c s ≠ ⊤`. -/
theorem _root_.Bornology.IsBounded.echebyshevRadius_ne_top {c s : Set α}
    (hs : Bornology.IsBounded s) (hc : c.Nonempty) : echebyshevRadius c s ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hc
  exact ne_top_of_le_ne_top (hs.eeccentricity_ne_top x) (echebyshevRadius_le hx)

/-- If `x ∈ c` and `eeccentricity s x ≠ ⊤`, then `relChebyshevRadius c s ≤ eccentricity s x`. -/
theorem relChebyshevRadius_le {c s : Set α} {x : α}
    (hx : x ∈ c) (hfin : eeccentricity s x ≠ ⊤) : relChebyshevRadius c s ≤ eccentricity s x :=
  ENNReal.toReal_mono hfin (echebyshevRadius_le hx)

/-- If `s` is bounded and `x ∈ c`, then `relChebyshevRadius c s ≤ eccentricity s x`. -/
protected theorem _root_.Bornology.IsBounded.relChebyshevRadius_le {c s : Set α}
    (hs : Bornology.IsBounded s) {x : α} (hx : x ∈ c) :
    relChebyshevRadius c s ≤ eccentricity s x :=
  Metric.relChebyshevRadius_le hx (hs.eeccentricity_ne_top x)

/-- Lower bound criterion for `Metric.relChebyshevRadius` when `c` is nonempty. -/
theorem le_relChebyshevRadius {c s : Set α} (hc : c.Nonempty) {r : ℝ}
    (h : ∀ x ∈ c, r ≤ eccentricity s x) : r ≤ relChebyshevRadius c s := by
  by_cases hs : Bornology.IsBounded s
  · have hE : ENNReal.ofReal r ≤ echebyshevRadius c s := by
      refine le_echebyshevRadius fun x hx ↦ ?_
      have hfin := hs.eeccentricity_ne_top x
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (h x hx)
    have hR := ENNReal.toReal_mono (hs.echebyshevRadius_ne_top hc) hE
    rw [ENNReal.toReal_ofReal'] at hR
    exact (le_max_left r 0).trans hR
  · obtain ⟨x, hx⟩ := hc
    have hex : eccentricity s x = 0 := by
      simp [eccentricity, eeccentricity_eq_top_of_not_isBounded hs x]
    have hrad : relChebyshevRadius c s = 0 := by
      have htop : echebyshevRadius c s = ⊤ := by
        simp [echebyshevRadius, eeccentricity_eq_top_of_not_isBounded hs]
      simp [relChebyshevRadius, htop]
    linarith [h x hx]

/-- Real-valued eccentricity is monotone in `s` provided `eeccentricity t x ≠ ⊤`. -/
theorem eccentricity_mono {s t : Set α} (h : s ⊆ t) {x : α}
    (ht : eeccentricity t x ≠ ⊤) : eccentricity s x ≤ eccentricity t x :=
  ENNReal.toReal_mono ht (eeccentricity_mono h x)

/-- Real-valued eccentricity is monotone in `s` when `t` is metrically bounded. -/
protected theorem _root_.Bornology.IsBounded.eccentricity_mono {s t : Set α}
    (ht : Bornology.IsBounded t) (h : s ⊆ t) (x : α) :
    eccentricity s x ≤ eccentricity t x :=
  Metric.eccentricity_mono h (ht.eeccentricity_ne_top x)

/-- Real-valued Chebyshev radius is monotone in `s` when the larger set `t` is bounded. -/
theorem relChebyshevRadius_mono {c s t : Set α} (h : s ⊆ t) (ht : Bornology.IsBounded t) :
    relChebyshevRadius c s ≤ relChebyshevRadius c t := by
  rcases c.eq_empty_or_nonempty with rfl | hc
  · simp
  · exact ENNReal.toReal_mono (ht.echebyshevRadius_ne_top hc) (echebyshevRadius_mono h)

/-- Real-valued Chebyshev radius is antitone in the candidate set `c` when `c₁` is nonempty. -/
theorem relChebyshevRadius_anti_left {c₁ c₂ s : Set α} (h : c₁ ⊆ c₂) (hc₁ : c₁.Nonempty) :
    relChebyshevRadius c₂ s ≤ relChebyshevRadius c₁ s := by
  by_cases hs : Bornology.IsBounded s
  · exact ENNReal.toReal_mono (hs.echebyshevRadius_ne_top hc₁) (echebyshevRadius_anti_left h)
  · have htop : echebyshevRadius c₂ s = ⊤ := by
      simp [echebyshevRadius, eeccentricity_eq_top_of_not_isBounded hs]
    rw [relChebyshevRadius_def, htop, ENNReal.toReal_top]
    exact relChebyshevRadius_nonneg c₁ s

/-- Taking the topological closure of `s` preserves `Metric.eccentricity`. -/
@[simp]
theorem eccentricity_closure (s : Set α) (x : α) :
    eccentricity (closure s) x = eccentricity s x := by
  simp only [eccentricity, eeccentricity_closure]

/-- Jung's real diameter inequality: for any nonempty set `s` with finite extended Chebyshev
radius, `diam s ≤ 2 * relChebyshevRadius c s`. -/
theorem diam_le_two_mul_relChebyshevRadius {c s : Set α} (hs : s.Nonempty)
    (hc : echebyshevRadius c s ≠ ⊤) : diam s ≤ 2 * relChebyshevRadius c s := by
  have hmul : (2 : ℝ≥0∞) * echebyshevRadius c s ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hc
  have hle := ENNReal.toReal_mono hmul (ediam_le_two_mul_echebyshevRadius hs)
  simpa [diam, relChebyshevRadius, ENNReal.toReal_mul] using hle

/-- Jung's real diameter inequality for nonempty bounded sets `s` and nonempty `c`. -/
protected theorem _root_.Bornology.IsBounded.diam_le_two_mul_relChebyshevRadius {c s : Set α}
    (hs : s.Nonempty) (hc : c.Nonempty) (hb : Bornology.IsBounded s) :
    diam s ≤ 2 * relChebyshevRadius c s :=
  Metric.diam_le_two_mul_relChebyshevRadius hs (hb.echebyshevRadius_ne_top hc)

/-- For any nonempty bounded set `s`, the intrinsic Chebyshev radius `relChebyshevRadius s s` is at
most `diam s`. -/
protected theorem _root_.Bornology.IsBounded.relChebyshevRadius_self_le_diam {s : Set α}
    (hs : s.Nonempty) (hb : Bornology.IsBounded s) :
    relChebyshevRadius s s ≤ diam s := by
  simpa [relChebyshevRadius, diam] using
    ENNReal.toReal_mono hb.ediam_ne_top (echebyshevRadius_self_le_ediam hs)

/-- Squeezing criterion for exact evaluation of `echebyshevRadius` and `relChebyshevRadius` from
real distance bounds. -/
theorem relChebyshevRadius_eq_of_le_of_ge {c s : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h_le : ∀ x ∈ c, ∃ y ∈ s, r ≤ dist x y)
    (h_ge : ∃ x₀ ∈ c, ∀ y ∈ s, dist x₀ y ≤ r) :
    echebyshevRadius c s = ENNReal.ofReal r ∧ relChebyshevRadius c s = r := by
  have hE : echebyshevRadius c s = ENNReal.ofReal r := by
    refine echebyshevRadius_eq_of_le_of_ge (fun x hx ↦ ?_) ?_
    · obtain ⟨y, hy, hxy⟩ := h_le x hx
      exact (ENNReal.ofReal_le_ofReal hxy).trans ((edist_dist x y).symm ▸ edist_le_eeccentricity hy)
    · obtain ⟨x₀, hx₀, hx₀_le⟩ := h_ge
      exact ⟨x₀, hx₀, eeccentricity_le_of_forall_dist_le hx₀_le⟩
  refine ⟨hE, ?_⟩
  rw [relChebyshevRadius_def, hE, ENNReal.toReal_ofReal hr]

/-- A Chebyshev center attains the real-valued Chebyshev radius. -/
theorem IsChebyshevCenter.eccentricity_eq {c s : Set α} {x : α}
    (h : IsChebyshevCenter c s x) : eccentricity s x = relChebyshevRadius c s := by
  simp only [eccentricity, relChebyshevRadius, h.eeccentricity_eq]

/-- In any pseudometric space, `x` is a Chebyshev center of `s` relative to `c` iff `x ∈ c` and
`eccentricity s x = relChebyshevRadius c s`. -/
theorem isChebyshevCenter_iff_eccentricity_eq (c s : Set α) (x : α) :
    IsChebyshevCenter c s x ↔ x ∈ c ∧ eccentricity s x = relChebyshevRadius c s := by
  refine ⟨fun h ↦ ⟨h.mem, h.eccentricity_eq⟩, fun ⟨hx, heq⟩ ↦ ⟨hx, ?_⟩⟩
  by_cases hs : Bornology.IsBounded s
  · have hx_fin : eeccentricity s x ≠ ⊤ := hs.eeccentricity_ne_top x
    have hc_fin : echebyshevRadius c s ≠ ⊤ := hs.echebyshevRadius_ne_top ⟨x, hx⟩
    exact (ENNReal.toReal_eq_toReal_iff' hx_fin hc_fin).mp heq
  · have hx_top : eeccentricity s x = ⊤ := eeccentricity_eq_top_of_not_isBounded hs x
    have hc_top : echebyshevRadius c s = ⊤ := by
      simp [echebyshevRadius, eeccentricity_eq_top_of_not_isBounded hs]
    rw [hx_top, hc_top]

/-- Pointwise distance characterization of Chebyshev centers when
`echebyshevRadius c s = ENNReal.ofReal r` (`0 ≤ r`). -/
theorem isChebyshevCenter_iff_forall_dist_le {c s : Set α} {r : ℝ}
    (hr : 0 ≤ r) (hR : echebyshevRadius c s = ENNReal.ofReal r) (x : α) :
    IsChebyshevCenter c s x ↔ x ∈ c ∧ ∀ y ∈ s, dist x y ≤ r := by
  rw [isChebyshevCenter_def, hR]
  refine and_congr_right fun hx ↦ ⟨fun heq y hy ↦ ?_, fun hle ↦ ?_⟩
  · have hle : ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal r := by
      rw [← edist_dist, ← heq]
      exact edist_le_eeccentricity hy
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hle
  · refine le_antisymm (eeccentricity_le_of_forall_dist_le hle) ?_
    rw [← hR]
    exact echebyshevRadius_le hx

end PseudoMetricSpace

/-! ### Isometric Functoriality for Real Eccentricity -/

section RealIsometry

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- An isometry preserves real-valued eccentricity of images. -/
theorem _root_.Isometry.eccentricity_image {f : α → β} (hf : Isometry f) (s : Set α) (x : α) :
    eccentricity (f '' s) (f x) = eccentricity s x := by
  simp only [eccentricity, hf.eeccentricity_image]

end RealIsometry

/-! ### Concrete Witnesses and Constrained-vs-Unconstrained Separation -/

section Witnesses

private theorem echebyshevRadius_Icc_real {a b : ℝ} (hab : a ≤ b) :
    echebyshevRadius Set.univ (Set.Icc a b) = ENNReal.ofReal ((b - a) / 2) ∧
      relChebyshevRadius Set.univ (Set.Icc a b) = (b - a) / 2 := by
  refine relChebyshevRadius_eq_of_le_of_ge (by linarith) (fun x _ ↦ ?_)
    ⟨(a + b) / 2, mem_univ _, ?_⟩
  · by_cases hx : x ≤ (a + b) / 2
    · refine ⟨b, right_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  · intro y hy
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2]

/-- The ambient Chebyshev radius of a nonempty closed real interval `[a, b]` (`a ≤ b`) is
`(b - a) / 2`. -/
theorem relChebyshevRadius_Icc_real {a b : ℝ} (hab : a ≤ b) :
    relChebyshevRadius Set.univ (Set.Icc a b) = (b - a) / 2 :=
  (echebyshevRadius_Icc_real hab).2

/-- The midpoint `(a + b) / 2` is the unique ambient Chebyshev center of `[a, b]` (`a ≤ b`) in
`ℝ`. -/
theorem isChebyshevCenter_Icc_real {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    IsChebyshevCenter Set.univ (Set.Icc a b) x ↔ x = (a + b) / 2 := by
  rw [isChebyshevCenter_iff_forall_dist_le (by linarith) (echebyshevRadius_Icc_real hab).1]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · have ha := h a (left_mem_Icc.mpr hab)
    have hb := h b (right_mem_Icc.mpr hab)
    rw [Real.dist_eq, abs_sub_le_iff] at ha hb
    linarith
  · rintro rfl
    refine ⟨mem_univ _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [hy.1, hy.2]

private lemma echebyshevRadius_closedBall_euclidean_mem {r x : ℝ} (hr : 0 ≤ r) (hx : |x| = r) :
    (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [hx, Real.sqrt_sq hr]

private theorem echebyshevRadius_closedBall_euclidean {r : ℝ} (hr : 0 ≤ r) :
    echebyshevRadius Set.univ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
        ENNReal.ofReal r ∧
      relChebyshevRadius Set.univ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = r := by
  refine relChebyshevRadius_eq_of_le_of_ge hr (fun x _ ↦ ?_) ⟨0, mem_univ _, fun y hy ↦ ?_⟩
  · let s₀ : ℝ := if 0 ≤ x 0 then -r else r
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, 0]
    have hs₀_abs : |s₀| = r := by
      dsimp [s₀]
      split_ifs <;> simp [abs_of_nonneg hr]
    refine ⟨y, echebyshevRadius_closedBall_euclidean_mem hr hs₀_abs, ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff0 : (x - y) 0 = x 0 - s₀ := rfl
    rw [hdiff0, Real.norm_eq_abs, sq_abs]
    have hsq_ge : r ^ 2 ≤ (x 0 - s₀) ^ 2 := by
      dsimp [s₀]
      split_ifs with hx0
      · nlinarith
      · push Not at hx0
        nlinarith
    nlinarith [sq_nonneg ‖(x - y) 1‖]
  · simpa [dist_comm] using mem_closedBall_zero_iff.mp hy

/-- The ambient Chebyshev radius of the closed Euclidean disk `closedBall 0 r` (`0 ≤ r`) in `ℝ²`
equals `r`. -/
theorem relChebyshevRadius_closedBall_euclidean {r : ℝ} (hr : 0 ≤ r) :
    relChebyshevRadius Set.univ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = r :=
  (echebyshevRadius_closedBall_euclidean hr).2

private lemma closedBall_euclidean_coord_sq_le {r s : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hdist : dist x (WithLp.toLp 2 ![s, 0]) ≤ r) :
    (x 0 - s) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  have hr : 0 ≤ r := dist_nonneg.trans hdist
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hdist
  have hsq : √(‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2) ^ 2 ≤ r ^ 2 := by
    nlinarith [Real.sqrt_nonneg (‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2)]
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hc0 : (x - y) 0 = x 0 - s := rfl
  have hc1 : (x - y) 1 = x 1 := sub_zero (x 1)
  simpa [hc0, hc1, Real.norm_eq_abs, sq_abs] using hsq

/-- The origin `0` is the unique ambient Chebyshev center of `closedBall 0 r` (`0 ≤ r`) in
`ℝ²`. -/
theorem isChebyshevCenter_closedBall_euclidean_iff {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsChebyshevCenter Set.univ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) x ↔ x = 0 := by
  rw [isChebyshevCenter_iff_forall_dist_le hr (echebyshevRadius_closedBall_euclidean hr).1]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · have hy₁ := echebyshevRadius_closedBall_euclidean_mem hr (abs_of_nonneg hr)
    have hy₂ := echebyshevRadius_closedBall_euclidean_mem hr
      ((abs_neg r).trans (abs_of_nonneg hr))
    have hd₁ : (x 0 - r) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 :=
      closedBall_euclidean_coord_sq_le (h _ hy₁)
    have hd₂ : (x 0 + r) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 := by
      simpa [sub_neg_eq_add] using closedBall_euclidean_coord_sq_le (h _ hy₂)
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    exact ⟨mem_univ _, fun y hy ↦ by simpa [dist_comm] using mem_closedBall_zero_iff.mp hy⟩

/-- The origin `0` is an ambient Chebyshev center of `closedBall 0 r` (`0 ≤ r`) in `ℝ²`. -/
theorem isChebyshevCenter_closedBall_euclidean {r : ℝ} (hr : 0 ≤ r) :
    IsChebyshevCenter Set.univ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) 0 :=
  (isChebyshevCenter_closedBall_euclidean_iff hr 0).mpr rfl

private theorem echebyshevRadius_univ_pair_real :
    echebyshevRadius Set.univ ({0, 2} : Set ℝ) = ENNReal.ofReal 1 ∧
      relChebyshevRadius Set.univ ({0, 2} : Set ℝ) = 1 := by
  refine relChebyshevRadius_eq_of_le_of_ge zero_le_one (fun x _ ↦ ?_) ⟨1, mem_univ _, ?_⟩
  · by_cases hx : x ≤ 1
    · refine ⟨2, by simp, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨0, by simp, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  · rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]

private theorem echebyshevRadius_self_pair_real :
    echebyshevRadius ({0, 2} : Set ℝ) ({0, 2} : Set ℝ) = ENNReal.ofReal 2 ∧
      relChebyshevRadius ({0, 2} : Set ℝ) ({0, 2} : Set ℝ) = 2 := by
  refine relChebyshevRadius_eq_of_le_of_ge (by norm_num) ?_ ⟨0, by simp, ?_⟩
  · rintro x (rfl | rfl)
    · exact ⟨2, by simp, by norm_num [Real.dist_eq]⟩
    · exact ⟨0, by simp, by norm_num [Real.dist_eq]⟩
  · rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]

/-- Separation witness on `{0, 2} ⊆ ℝ`: the ambient Chebyshev radius is `1` (with unique ambient
center `1 ∉ {0, 2}`), whereas the intrinsic Chebyshev radius is `2` (attained at both `0` and
`2`). -/
theorem relChebyshevRadius_pair_real :
    relChebyshevRadius Set.univ ({0, 2} : Set ℝ) = 1 ∧
      relChebyshevRadius ({0, 2} : Set ℝ) ({0, 2} : Set ℝ) = 2 :=
  ⟨echebyshevRadius_univ_pair_real.2, echebyshevRadius_self_pair_real.2⟩

/-- The unique ambient Chebyshev center of `{0, 2} ⊆ ℝ` is `1`. -/
theorem isChebyshevCenter_univ_pair_real (x : ℝ) :
    IsChebyshevCenter Set.univ ({0, 2} : Set ℝ) x ↔ x = 1 := by
  rw [isChebyshevCenter_iff_forall_dist_le zero_le_one echebyshevRadius_univ_pair_real.1]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · have h0 := h 0 (by simp)
    have h2 := h 2 (by simp)
    rw [Real.dist_eq, abs_sub_le_iff] at h0 h2
    linarith
  · rintro rfl
    refine ⟨mem_univ _, ?_⟩
    rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]

/-- Both `0` and `2` are intrinsic Chebyshev centers of `{0, 2} ⊆ ℝ`. -/
theorem isChebyshevCenter_self_pair_real (x : ℝ) :
    IsChebyshevCenter ({0, 2} : Set ℝ) ({0, 2} : Set ℝ) x ↔ x = 0 ∨ x = 2 := by
  rw [isChebyshevCenter_iff_forall_dist_le (by norm_num) echebyshevRadius_self_pair_real.1]
  refine ⟨fun ⟨hx, _⟩ ↦ by simpa using hx, ?_⟩
  rintro (rfl | rfl)
  · refine ⟨by simp, ?_⟩
    rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]
  · refine ⟨by simp, ?_⟩
    rintro y (rfl | rfl) <;> norm_num [Real.dist_eq]

end Witnesses

end Metric
