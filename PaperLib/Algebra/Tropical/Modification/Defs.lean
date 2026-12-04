/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Combinatorial Weighted Fans, Balancing, and Reduced Star Fans

This module develops combinatorial weighted rational fans in an ambient abelian group $N$ with
arbitrary codimension-one lattice spans `faceSpan : ι → Submodule ℤ N`, effective positive-weight
fan structures, codimension-one balancing and unique balancing conditions, the $\mathbb{Z}$-linear
local ray-tension map and Borel--Moore balancing module $H_{1,1}^{\mathrm{BM}}(\Sigma^r;
\mathbb{Z})$, and reduced star fans $\Sigma^r$ in the quotient module $N / L(r)$. All results
are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Tropical.CombinatorialWeightedFan`,
  `PaperLib.Tropical.CombinatorialWeightedFan.ofRaySpanGen`,
  `PaperLib.Tropical.CombinatorialWeightedFan.incidentFacets`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsEffective`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsEffective.relGen_ne_zero_of_inc`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsEffective.weight_ne_zero_of_inc`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isEffective_ofRaySpanGen_iff`,
  `PaperLib.Tropical.CombinatorialWeightedFan.weightedRelSum`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsBalancedWeightAt`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isBalancedWeightAt_ofRaySpanGen_iff`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsBalancedAt`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsBalanced`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsUniquelyBalancedAtRay`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsUniquelyBalancedAtRay.of_isEffective`,
  `PaperLib.Tropical.CombinatorialWeightedFan.not_isUniquelyBalancedAtRay_of_weight_eq_zero`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isUniquelyBalancedAtRay_iff_eq_of_const_weight`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isUniquelyBalancedAtRay_iff_eq_of_unit_weight`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsUniquelyBalanced`: combinatorial weighted fans in
  an abelian group $N$, rank-$\le 1$ ray-generator constructor, effective fan structure,
  codimension-one balancing, and unique balancing along codimension-one faces.
* `PaperLib.Tropical.CombinatorialWeightedFan.RayQuotient`,
  `PaperLib.Tropical.CombinatorialWeightedFan.rayTensionMap`,
  `PaperLib.Tropical.CombinatorialWeightedFan.rayBalancingModule`,
  `PaperLib.Tropical.CombinatorialWeightedFan.mem_rayBalancingModule_iff`,
  `PaperLib.Tropical.CombinatorialWeightedFan.incidentBalancedWeightSubmodule`,
  `PaperLib.Tropical.CombinatorialWeightedFan.rayBalancingModuleEquiv`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isUniquelyBalancedAtRay_iff_rayBalancingModule`, and
`PaperLib.Tropical.CombinatorialWeightedFan.isUniquelyBalancedAtRay_iff_rayBalancingModule_eq_span`:
  the quotient module $N / L(r)$, the $\mathbb{Z}$-linear ray tension map, the local Borel--Moore
  balancing module $\ker(\partial_r)$, the $\mathbb{Z}$-linear equivalence between
  incident-supported balanced weight functions and `rayBalancingModule`, and rational-collinearity
  and rank-$1$ generation criteria for `IsUniquelyBalancedAtRay`.
* `PaperLib.Tropical.CombinatorialWeightedFan.reducedStarFan`,
  `PaperLib.Tropical.CombinatorialWeightedFan.IsEffective.reducedStarFan`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isBalancedWeightAt_reducedStarFan_iff`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isBalanced_reducedStarFan_iff`,
  `PaperLib.Tropical.CombinatorialWeightedFan.isUniquelyBalanced_reducedStarFan_iff`: the reduced
  star fan $\Sigma^r$ in $N / L(r)$, preservation of `IsEffective`, and local-to-global balancing
  equivalences.

## References

* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics, Vol. 161, American Mathematical Society, 2015, DOI:10.1090/gsm/161,
  ISBN 978-0-8218-5198-2.
* M. Joswig, *Essentials of Tropical Combinatorics*, Graduate Studies in Mathematics, Vol. 219,
  American Mathematical Society, 2021, DOI:10.1090/gsm/219.
* K. M. Shaw, *A Tropical Intersection Product in Matroidal Fans*, SIAM Journal on Discrete
  Mathematics (2013), DOI:10.1137/110850141.
* W. Fulton and B. Sturmfels, *Intersection theory on toric varieties*, Topology (1997),
  DOI:10.1016/0040-9383(96)00016-x.
-/

public section

namespace PaperLib.Tropical

/-- A combinatorial weighted rational fan in an ambient abelian group $N$, with codimension-one
faces indexed by $\iota$ and maximal cones (facets) indexed by $\sigma$. Each codimension-one face
$r$ carries a lattice span submodule `faceSpan r : Submodule ℤ N` representing the lattice span
$L(r) \le N$ of a codimension-one cone $r$ of arbitrary dimension, and each incident pair $(r, s)$
carries a relative lattice generator $v_{s/r} \in N$ such that $L(s) = L(r) + \mathbb{Z} v_{s/r}$.
-/
@[ext]
structure CombinatorialWeightedFan (ι σ N : Type*) [AddCommGroup N] where
  /-- The finite set of codimension-one cones of the fan. -/
  codimOneFaces : Finset ι
  /-- The finite set of maximal cones (facets) of the fan. -/
  facets : Finset σ
  /-- Boolean incidence relation indicating whether a codimension-one cone is a face of a facet. -/
  inc : ι → σ → Bool
  /-- Relative primitive lattice generator $v_{s/r} \in N$ for $r \prec s$. -/
  relGen : ι → σ → N
  /-- Lattice span submodule $L(r) \le N$ of a codimension-one cone $r$. -/
  faceSpan : ι → Submodule ℤ N
  /-- Integer weight function $\omega : \sigma \to \mathbb{Z}$ on the facets of the fan. -/
  weight : σ → ℤ

namespace CombinatorialWeightedFan

section BalancingAndTension

variable {ι σ N : Type*} [AddCommGroup N]

/-- Construct a combinatorial weighted fan in the rank-$\le 1$ codimension-one case from a
generator function `raySpanGen : ι → N`, setting `faceSpan r := Submodule.span ℤ {raySpanGen r}`.
-/
@[expose, simps]
def ofRaySpanGen (codimOneFaces : Finset ι) (facets : Finset σ) (inc : ι → σ → Bool)
    (relGen : ι → σ → N) (raySpanGen : ι → N) (weight : σ → ℤ) :
    CombinatorialWeightedFan ι σ N where
  codimOneFaces := codimOneFaces
  facets := facets
  inc := inc
  relGen := relGen
  faceSpan := fun r ↦ Submodule.span ℤ ({raySpanGen r} : Set N)
  weight := weight

/-- The finite set of facets $s \in F.\mathrm{facets}$ incident to a codimension-one face $r$ in a
combinatorial weighted fan $F$. -/
@[expose]
def incidentFacets (F : CombinatorialWeightedFan ι σ N) (r : ι) : Finset σ :=
  F.facets.filter (fun s ↦ F.inc r s = true)

/-- Explicit formula for `CombinatorialWeightedFan.incidentFacets`. -/
lemma incidentFacets_def (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.incidentFacets r = F.facets.filter (fun s ↦ F.inc r s = true) := rfl

/-- Membership characterization for `CombinatorialWeightedFan.incidentFacets`. -/
@[simp, grind =]
lemma mem_incidentFacets_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) (s : σ) :
    s ∈ F.incidentFacets r ↔ s ∈ F.facets ∧ F.inc r s = true := Finset.mem_filter

/-- Typeclass asserting that a `CombinatorialWeightedFan` is an effective supported fan: facet
weights are strictly positive on `facets` and vanish outside, incidence is supported on
`codimOneFaces × facets`, non-incident pairs have zero relative generator, incident relative
generators lie outside `faceSpan r`, and codimension-one spans vanish outside `codimOneFaces`. -/
class IsEffective (F : CombinatorialWeightedFan ι σ N) : Prop where
  /-- Every facet in `F.facets` carries strictly positive weight. -/
  pos_weight : ∀ {s : σ}, s ∈ F.facets → 0 < F.weight s
  /-- Non-facets carry weight zero. -/
  weight_eq_zero_of_notMem : ∀ {s : σ}, s ∉ F.facets → F.weight s = 0
  /-- Incidence is supported on `F.codimOneFaces × F.facets`. -/
  inc_only_mem : ∀ {r : ι} {s : σ}, F.inc r s = true → r ∈ F.codimOneFaces ∧ s ∈ F.facets
  /-- Non-incident pairs carry zero relative generator. -/
  relGen_eq_zero_of_not_inc : ∀ {r : ι} {s : σ}, F.inc r s = false → F.relGen r s = 0
  /-- Incident pairs carry relative generator outside the codimension-one lattice span. -/
  relGen_notMem_faceSpan : ∀ {r : ι} {s : σ}, F.inc r s = true → F.relGen r s ∉ F.faceSpan r
  /-- Codimension-one spans vanish outside `F.codimOneFaces`. -/
  faceSpan_eq_bot_of_notMem : ∀ {r : ι}, r ∉ F.codimOneFaces → F.faceSpan r = ⊥

/-- Explicit characterization of `CombinatorialWeightedFan.IsEffective`. -/
@[grind =]
lemma isEffective_iff (F : CombinatorialWeightedFan ι σ N) :
    F.IsEffective ↔
      (∀ s ∈ F.facets, 0 < F.weight s) ∧
      (∀ s ∉ F.facets, F.weight s = 0) ∧
      (∀ r s, F.inc r s = true → r ∈ F.codimOneFaces ∧ s ∈ F.facets) ∧
      (∀ r s, F.inc r s = false → F.relGen r s = 0) ∧
      (∀ r s, F.inc r s = true → F.relGen r s ∉ F.faceSpan r) ∧
      (∀ r ∉ F.codimOneFaces, F.faceSpan r = ⊥) :=
  ⟨fun h ↦ ⟨fun _ hs ↦ h.pos_weight hs, fun _ hs ↦ h.weight_eq_zero_of_notMem hs,
      fun _ _ hi ↦ h.inc_only_mem hi, fun _ _ hi ↦ h.relGen_eq_zero_of_not_inc hi,
      fun _ _ hi ↦ h.relGen_notMem_faceSpan hi, fun _ hr ↦ h.faceSpan_eq_bot_of_notMem hr⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨fun hs ↦ h1 _ hs, fun hs ↦ h2 _ hs, fun hi ↦ h3 _ _ hi,
      fun hi ↦ h4 _ _ hi, fun hi ↦ h5 _ _ hi, fun hr ↦ h6 _ hr⟩⟩

/-- In an effective combinatorial weighted fan, every incident pair `(r, s)` has nonzero relative
generator. -/
lemma IsEffective.relGen_ne_zero_of_inc {F : CombinatorialWeightedFan ι σ N}
    [hF : F.IsEffective] {r : ι} {s : σ} (hinc : F.inc r s = true) :
    F.relGen r s ≠ 0 :=
  fun hzero ↦ hF.relGen_notMem_faceSpan hinc (hzero ▸ (F.faceSpan r).zero_mem)

/-- In an effective combinatorial weighted fan, every facet incident to a codimension-one face
carries nonzero weight. -/
lemma IsEffective.weight_ne_zero_of_inc {F : CombinatorialWeightedFan ι σ N}
    [hF : F.IsEffective] {r : ι} {s : σ} (hinc : F.inc r s = true) :
    F.weight s ≠ 0 :=
  ne_of_gt (hF.pos_weight (hF.inc_only_mem hinc).right)

/-- Explicit characterization of `IsEffective` for a rank-$\le 1$ fan constructed with
`CombinatorialWeightedFan.ofRaySpanGen`. -/
lemma isEffective_ofRaySpanGen_iff
    (codimOneFaces : Finset ι) (facets : Finset σ) (inc : ι → σ → Bool)
    (relGen : ι → σ → N) (raySpanGen : ι → N) (weight : σ → ℤ) :
    (ofRaySpanGen codimOneFaces facets inc relGen raySpanGen weight).IsEffective ↔
      (∀ s ∈ facets, 0 < weight s) ∧
      (∀ s ∉ facets, weight s = 0) ∧
      (∀ r s, inc r s = true → r ∈ codimOneFaces ∧ s ∈ facets) ∧
      (∀ r s, inc r s = false → relGen r s = 0) ∧
      (∀ r s, inc r s = true → ∀ c : ℤ, relGen r s ≠ c • raySpanGen r) ∧
      (∀ r ∉ codimOneFaces, raySpanGen r = 0) := by
  rw [isEffective_iff]
  simp only [ofRaySpanGen_facets, ofRaySpanGen_weight, ofRaySpanGen_inc,
    ofRaySpanGen_codimOneFaces, ofRaySpanGen_relGen, ofRaySpanGen_faceSpan,
    Submodule.mem_span_singleton, not_exists, Submodule.span_singleton_eq_bot]
  simp_rw [ne_comm]

/-- The weighted sum $\sum_{r \prec s} w(s) v_{s/r} \in N$ of relative generators around a
codimension-one face $r$ for a facet weight assignment $w : \sigma \to \mathbb{Z}$. -/
@[expose]
def weightedRelSum (F : CombinatorialWeightedFan ι σ N) (w : σ → ℤ) (r : ι) : N :=
  ∑ s ∈ F.incidentFacets r, w s • F.relGen r s

/-- Explicit formula for `CombinatorialWeightedFan.weightedRelSum`. -/
lemma weightedRelSum_def (F : CombinatorialWeightedFan ι σ N) (w : σ → ℤ) (r : ι) :
    F.weightedRelSum w r = ∑ s ∈ F.incidentFacets r, w s • F.relGen r s := rfl

/-- The weighted sum of relative generators vanishes for the zero weight assignment. -/
@[simp, grind =]
lemma weightedRelSum_zero (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.weightedRelSum 0 r = 0 := by
  simp [weightedRelSum]

/-- `CombinatorialWeightedFan.weightedRelSum` is additive in the weight assignment. -/
lemma weightedRelSum_add (F : CombinatorialWeightedFan ι σ N) (w₁ w₂ : σ → ℤ) (r : ι) :
    F.weightedRelSum (w₁ + w₂) r = F.weightedRelSum w₁ r + F.weightedRelSum w₂ r := by
  simp only [weightedRelSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- `CombinatorialWeightedFan.weightedRelSum` preserves subtraction of weight assignments. -/
lemma weightedRelSum_sub (F : CombinatorialWeightedFan ι σ N) (w₁ w₂ : σ → ℤ) (r : ι) :
    F.weightedRelSum (w₁ - w₂) r = F.weightedRelSum w₁ r - F.weightedRelSum w₂ r := by
  simp only [weightedRelSum, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- `CombinatorialWeightedFan.weightedRelSum` is $\mathbb{Z}$-homogeneous in the weight
assignment. -/
lemma weightedRelSum_zsmul (F : CombinatorialWeightedFan ι σ N) (k : ℤ) (w : σ → ℤ) (r : ι) :
    F.weightedRelSum (k • w) r = k • F.weightedRelSum w r := by
  simp only [weightedRelSum, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- A weight assignment $w : \sigma \to \mathbb{Z}$ is balanced at a codimension-one face $r$ of
$F$ if $\sum_{r \prec s} w(s) v_{s/r} \in L(r) = F.\mathrm{faceSpan}(r)$. -/
@[expose]
def IsBalancedWeightAt (F : CombinatorialWeightedFan ι σ N) (r : ι) (w : σ → ℤ) : Prop :=
  F.weightedRelSum w r ∈ F.faceSpan r

/-- Explicit characterization of `CombinatorialWeightedFan.IsBalancedWeightAt`. -/
@[grind =]
lemma isBalancedWeightAt_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) (w : σ → ℤ) :
    F.IsBalancedWeightAt r w ↔ F.weightedRelSum w r ∈ F.faceSpan r := Iff.rfl

/-- When the lattice span of a codimension-one face `r` is generated by a single vector `v`,
`F.IsBalancedWeightAt r w` holds if and only if `F.weightedRelSum w r = c • v` for some
`c : ℤ`. -/
lemma isBalancedWeightAt_iff_exists_zsmul_of_faceSpan_eq_span
    (F : CombinatorialWeightedFan ι σ N) (r : ι) (w : σ → ℤ) {v : N}
    (hv : F.faceSpan r = Submodule.span ℤ ({v} : Set N)) :
    F.IsBalancedWeightAt r w ↔ ∃ c : ℤ, F.weightedRelSum w r = c • v := by
  rw [isBalancedWeightAt_iff, hv, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Balancing of a weight assignment `w` at `r` for a rank-$\le 1$ fan constructed with
`CombinatorialWeightedFan.ofRaySpanGen`. -/
lemma isBalancedWeightAt_ofRaySpanGen_iff
    (codimOneFaces : Finset ι) (facets : Finset σ) (inc : ι → σ → Bool)
    (relGen : ι → σ → N) (raySpanGen : ι → N) (weight : σ → ℤ)
    (r : ι) (w : σ → ℤ) :
    (ofRaySpanGen codimOneFaces facets inc relGen raySpanGen weight).IsBalancedWeightAt r w ↔
      ∃ c : ℤ,
        (ofRaySpanGen codimOneFaces facets inc relGen raySpanGen weight).weightedRelSum w r =
          c • raySpanGen r :=
  isBalancedWeightAt_iff_exists_zsmul_of_faceSpan_eq_span _ r w rfl

/-- The zero weight assignment is balanced at every codimension-one face $r$. -/
lemma isBalancedWeightAt_zero (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.IsBalancedWeightAt r 0 := by
  rw [isBalancedWeightAt_iff, F.weightedRelSum_zero]
  exact (F.faceSpan r).zero_mem

/-- Balanced weight assignments at $r$ are closed under addition. -/
lemma IsBalancedWeightAt.add {F : CombinatorialWeightedFan ι σ N} {r : ι}
    {w₁ w₂ : σ → ℤ} (h₁ : F.IsBalancedWeightAt r w₁) (h₂ : F.IsBalancedWeightAt r w₂) :
    F.IsBalancedWeightAt r (w₁ + w₂) := by
  rw [isBalancedWeightAt_iff, F.weightedRelSum_add]
  exact (F.faceSpan r).add_mem h₁ h₂

/-- Balanced weight assignments at $r$ are closed under subtraction. -/
lemma IsBalancedWeightAt.sub {F : CombinatorialWeightedFan ι σ N} {r : ι}
    {w₁ w₂ : σ → ℤ} (h₁ : F.IsBalancedWeightAt r w₁) (h₂ : F.IsBalancedWeightAt r w₂) :
    F.IsBalancedWeightAt r (w₁ - w₂) := by
  rw [isBalancedWeightAt_iff, F.weightedRelSum_sub]
  exact (F.faceSpan r).sub_mem h₁ h₂

/-- Balanced weight assignments at $r$ are closed under integer scalar multiplication. -/
lemma IsBalancedWeightAt.zsmul {F : CombinatorialWeightedFan ι σ N} {r : ι}
    {w : σ → ℤ} (k : ℤ) (hw : F.IsBalancedWeightAt r w) :
    F.IsBalancedWeightAt r (k • w) := by
  rw [isBalancedWeightAt_iff, F.weightedRelSum_zsmul]
  exact (F.faceSpan r).smul_mem k hw

/-- A combinatorial weighted fan $F$ is balanced at a codimension-one face $r$ if its canonical
facet weight function `F.weight` satisfies `F.IsBalancedWeightAt r F.weight`. -/
@[expose]
def IsBalancedAt (F : CombinatorialWeightedFan ι σ N) (r : ι) : Prop :=
  F.IsBalancedWeightAt r F.weight

/-- Explicit characterization of `CombinatorialWeightedFan.IsBalancedAt`. -/
@[grind =]
lemma isBalancedAt_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.IsBalancedAt r ↔ F.weightedRelSum F.weight r ∈ F.faceSpan r := Iff.rfl

/-- A combinatorial weighted fan $F$ is balanced if it is balanced at every codimension-one face
$r \in F.\mathrm{codimOneFaces}$. -/
@[expose]
def IsBalanced (F : CombinatorialWeightedFan ι σ N) : Prop :=
  ∀ r ∈ F.codimOneFaces, F.IsBalancedAt r

/-- Explicit characterization of `CombinatorialWeightedFan.IsBalanced`. -/
@[grind =]
lemma isBalanced_iff (F : CombinatorialWeightedFan ι σ N) :
    F.IsBalanced ↔ ∀ r ∈ F.codimOneFaces, F.IsBalancedAt r := Iff.rfl

/-- A combinatorial weighted fan $F$ is uniquely balanced along a codimension-one face $r$ if
$F$ is balanced at $r$, at least one incident facet carries nonzero canonical weight whenever
`F.incidentFacets r` is nonempty, and every weight assignment $w : \sigma \to \mathbb{Z}$ balanced
at $r$ is proportional to `F.weight` on the facets incident to $r$. -/
@[expose]
def IsUniquelyBalancedAtRay (F : CombinatorialWeightedFan ι σ N) (r : ι) : Prop :=
  F.IsBalancedAt r ∧
    ((F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0) ∧
    ∀ w : σ → ℤ, F.IsBalancedWeightAt r w →
      ∀ s₁ ∈ F.incidentFacets r, ∀ s₂ ∈ F.incidentFacets r,
        w s₁ * F.weight s₂ = w s₂ * F.weight s₁

/-- Explicit characterization of `CombinatorialWeightedFan.IsUniquelyBalancedAtRay`. -/
@[grind =]
lemma isUniquelyBalancedAtRay_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.IsUniquelyBalancedAtRay r ↔
      F.IsBalancedAt r ∧
        ((F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0) ∧
        ∀ w : σ → ℤ, F.IsBalancedWeightAt r w →
          ∀ s₁ ∈ F.incidentFacets r, ∀ s₂ ∈ F.incidentFacets r,
            w s₁ * F.weight s₂ = w s₂ * F.weight s₁ := Iff.rfl

/-- Unique balancing at a codimension-one face $r$ implies balancing at $r$. -/
lemma IsUniquelyBalancedAtRay.isBalancedAt {F : CombinatorialWeightedFan ι σ N}
    {r : ι} (h : F.IsUniquelyBalancedAtRay r) : F.IsBalancedAt r := h.left

/-- Unique balancing at a nonempty codimension-one star guarantees a facet incident to $r$ with
nonzero canonical weight. -/
lemma IsUniquelyBalancedAtRay.exists_weight_ne_zero {F : CombinatorialWeightedFan ι σ N}
    {r : ι} (h : F.IsUniquelyBalancedAtRay r) :
    (F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0 := h.right.left

/-- Every balanced weight assignment at $r$ is proportional to `F.weight` on `F.incidentFacets r`
when $F$ is uniquely balanced along $r$. -/
lemma IsUniquelyBalancedAtRay.proportional {F : CombinatorialWeightedFan ι σ N}
    {r : ι} (h : F.IsUniquelyBalancedAtRay r) {w : σ → ℤ} (hw : F.IsBalancedWeightAt r w)
    {s₁ s₂ : σ} (hs₁ : s₁ ∈ F.incidentFacets r) (hs₂ : s₂ ∈ F.incidentFacets r) :
    w s₁ * F.weight s₂ = w s₂ * F.weight s₁ :=
  h.right.right w hw s₁ hs₁ s₂ hs₂

/-- In an effective combinatorial weighted fan, balancing at $r$ together with proportionality of
all balanced weight assignments implies unique balancing along $r$. -/
lemma IsUniquelyBalancedAtRay.of_isEffective {F : CombinatorialWeightedFan ι σ N}
    [hF : F.IsEffective] {r : ι} (hbal : F.IsBalancedAt r)
    (hprop : ∀ w : σ → ℤ, F.IsBalancedWeightAt r w →
      ∀ s₁ ∈ F.incidentFacets r, ∀ s₂ ∈ F.incidentFacets r,
        w s₁ * F.weight s₂ = w s₂ * F.weight s₁) :
    F.IsUniquelyBalancedAtRay r :=
  ⟨hbal, fun ⟨s, hs⟩ ↦
    ⟨s, hs, ne_of_gt (hF.pos_weight ((F.mem_incidentFacets_iff r s).mp hs).left)⟩, hprop⟩

/-- A fan whose facets incident to `r` are nonempty and carry identically zero canonical weights is
not uniquely balanced along `r`. -/
lemma not_isUniquelyBalancedAtRay_of_weight_eq_zero
    (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (hne : (F.incidentFacets r).Nonempty)
    (hzero : ∀ s ∈ F.incidentFacets r, F.weight s = 0) :
    ¬ F.IsUniquelyBalancedAtRay r := by
  intro h
  obtain ⟨s, hs, hsne⟩ := h.exists_weight_ne_zero hne
  exact hsne (hzero s hs)

/-- When all facets incident to a codimension-one face $r$ carry the same nonzero canonical weight
$c \ne 0$, $F$ is uniquely balanced along $r$ if and only if $F$ is balanced at $r$ and every
weight assignment $w$ balanced at $r$ takes equal values $w(s_1) = w(s_2)$ on all facets
$s_1, s_2$ incident to $r$. -/
lemma isUniquelyBalancedAtRay_iff_eq_of_const_weight
    (F : CombinatorialWeightedFan ι σ N) (r : ι) {c : ℤ} (hc : c ≠ 0)
    (hconst : ∀ s ∈ F.incidentFacets r, F.weight s = c) :
    F.IsUniquelyBalancedAtRay r ↔
      F.IsBalancedAt r ∧
        ∀ w : σ → ℤ, F.IsBalancedWeightAt r w →
          ∀ s₁ ∈ F.incidentFacets r, ∀ s₂ ∈ F.incidentFacets r, w s₁ = w s₂ := by
  rw [isUniquelyBalancedAtRay_iff]
  have hnz : (F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0 :=
    fun ⟨s, hs⟩ ↦ ⟨s, hs, (hconst s hs).symm ▸ hc⟩
  refine ⟨fun ⟨hbal, _, hprop⟩ ↦ ⟨hbal, fun w hw s₁ hs₁ s₂ hs₂ ↦ ?_⟩,
    fun ⟨hbal, hprop⟩ ↦ ⟨hbal, hnz, fun w hw s₁ hs₁ s₂ hs₂ ↦ ?_⟩⟩
  · have h := hprop w hw s₁ hs₁ s₂ hs₂
    rw [hconst s₁ hs₁, hconst s₂ hs₂] at h
    exact mul_right_cancel₀ hc h
  · have h := hprop w hw s₁ hs₁ s₂ hs₂
    rw [hconst s₁ hs₁, hconst s₂ hs₂, h]

/-- When all facets incident to a ray $r$ carry unit canonical weight $\omega(s) = 1$, $F$ is
uniquely balanced along $r$ if and only if $F$ is balanced at $r$ and every weight assignment $w$
balanced at $r$ takes equal values $w(s_1) = w(s_2)$ on all facets $s_1, s_2$ incident to $r$. -/
lemma isUniquelyBalancedAtRay_iff_eq_of_unit_weight
    (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (hunit : ∀ s ∈ F.incidentFacets r, F.weight s = 1) :
    F.IsUniquelyBalancedAtRay r ↔
      F.IsBalancedAt r ∧
        ∀ w : σ → ℤ, F.IsBalancedWeightAt r w →
          ∀ s₁ ∈ F.incidentFacets r, ∀ s₂ ∈ F.incidentFacets r, w s₁ = w s₂ :=
  F.isUniquelyBalancedAtRay_iff_eq_of_const_weight r one_ne_zero hunit

/-- A combinatorial weighted fan $F$ is uniquely balanced if it is uniquely balanced along every
codimension-one face $r \in F.\mathrm{codimOneFaces}$. -/
@[expose]
def IsUniquelyBalanced (F : CombinatorialWeightedFan ι σ N) : Prop :=
  ∀ r ∈ F.codimOneFaces, F.IsUniquelyBalancedAtRay r

/-- Explicit characterization of `CombinatorialWeightedFan.IsUniquelyBalanced`. -/
@[grind =]
lemma isUniquelyBalanced_iff (F : CombinatorialWeightedFan ι σ N) :
    F.IsUniquelyBalanced ↔ ∀ r ∈ F.codimOneFaces, F.IsUniquelyBalancedAtRay r := Iff.rfl

/-- Every uniquely balanced combinatorial weighted fan is balanced. -/
lemma IsUniquelyBalanced.isBalanced {F : CombinatorialWeightedFan ι σ N}
    (h : F.IsUniquelyBalanced) : F.IsBalanced := fun r hr ↦ (h r hr).isBalancedAt

/-- The quotient lattice $N / L(r)$ by the lattice span $L(r) = F.\mathrm{faceSpan}(r)$ of a
codimension-one face $r$. -/
abbrev RayQuotient (F : CombinatorialWeightedFan ι σ N) (r : ι) : Type _ :=
  N ⧸ F.faceSpan r

/-- The $\mathbb{Z}$-linear cellular tension map
$\partial_r : \mathbb{Z}^{\Sigma_d(r)} \to_{\mathbb{Z}} N / L(r)$ around a codimension-one face
$r$, sending an incident weight vector $u$ to $\sum_{s \in \Sigma_d(r)} u(s)\, [v_{s/r}]$. -/
def rayTensionMap (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    (F.incidentFacets r → ℤ) →ₗ[ℤ] F.RayQuotient r where
  toFun u := ∑ s : F.incidentFacets r, u s • Submodule.Quotient.mk (F.relGen r s.1)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Explicit formula for `CombinatorialWeightedFan.rayTensionMap`. -/
lemma rayTensionMap_def (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    (F.rayTensionMap r : (F.incidentFacets r → ℤ) → F.RayQuotient r) =
      fun u ↦ ∑ s : F.incidentFacets r, u s • Submodule.Quotient.mk (F.relGen r s.1) := by rfl

/-- Evaluation formula for `CombinatorialWeightedFan.rayTensionMap`. -/
@[simp, grind =]
lemma rayTensionMap_apply (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (u : F.incidentFacets r → ℤ) :
    F.rayTensionMap r u =
      ∑ s : F.incidentFacets r, u s • Submodule.Quotient.mk (F.relGen r s.1) := by rfl

/-- The local Borel--Moore balancing homology submodule
$H_{1,1}^{\mathrm{BM}}(\Sigma^r; \mathbb{Z}) := \ker(\partial_r) \le \mathbb{Z}^{\Sigma_d(r)}$ of
incident weight vectors balanced around $r$. -/
def rayBalancingModule (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    Submodule ℤ (F.incidentFacets r → ℤ) :=
  LinearMap.ker (F.rayTensionMap r)

/-- Explicit formula for `CombinatorialWeightedFan.rayBalancingModule`. -/
lemma rayBalancingModule_def (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.rayBalancingModule r = LinearMap.ker (F.rayTensionMap r) := by rfl

/-- Restricting a weight assignment $w : \sigma \to \mathbb{Z}$ to `F.incidentFacets r` yields an
element of `F.rayBalancingModule r` if and only if `F.IsBalancedWeightAt r w`. -/
@[simp]
theorem mem_rayBalancingModule_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) (w : σ → ℤ) :
    (fun s : F.incidentFacets r ↦ w s.1) ∈ F.rayBalancingModule r ↔
      F.IsBalancedWeightAt r w := by
  rw [rayBalancingModule, LinearMap.mem_ker, rayTensionMap_apply, Finset.univ_eq_attach,
    Finset.sum_attach (F.incidentFacets r)
      (fun s ↦ w s • (Submodule.Quotient.mk (F.relGen r s) : F.RayQuotient r))]
  have hq : (∑ s ∈ F.incidentFacets r,
      w s • (Submodule.Quotient.mk (F.relGen r s) : F.RayQuotient r)) =
      Submodule.Quotient.mk (F.weightedRelSum w r) := by
    rw [weightedRelSum, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_zsmul]
    rfl
  rw [hq, Submodule.Quotient.mk_eq_zero, isBalancedWeightAt_iff]

/-- The $\mathbb{Z}$-submodule of facet weight functions $w : \sigma \to \mathbb{Z}$ supported on
`F.incidentFacets r` that are balanced at $r$. -/
def incidentBalancedWeightSubmodule (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    Submodule ℤ (σ → ℤ) where
  carrier := {w : σ → ℤ | (∀ s ∉ F.incidentFacets r, w s = 0) ∧ F.IsBalancedWeightAt r w}
  add_mem' {w₁ w₂} hw₁ hw₂ :=
    ⟨fun s hs ↦ by simp [hw₁.1 s hs, hw₂.1 s hs], hw₁.2.add hw₂.2⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, F.isBalancedWeightAt_zero r⟩
  smul_mem' k w hw :=
    ⟨fun s hs ↦ by simp [hw.1 s hs], hw.2.zsmul k⟩

/-- Explicit carrier formula for `CombinatorialWeightedFan.incidentBalancedWeightSubmodule`. -/
lemma incidentBalancedWeightSubmodule_def (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    (F.incidentBalancedWeightSubmodule r : Set (σ → ℤ)) =
      {w : σ → ℤ | (∀ s ∉ F.incidentFacets r, w s = 0) ∧ F.IsBalancedWeightAt r w} := by rfl

/-- Membership characterization for `CombinatorialWeightedFan.incidentBalancedWeightSubmodule`. -/
@[grind =]
lemma mem_incidentBalancedWeightSubmodule_iff (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (w : σ → ℤ) :
    w ∈ F.incidentBalancedWeightSubmodule r ↔
      (∀ s ∉ F.incidentFacets r, w s = 0) ∧ F.IsBalancedWeightAt r w := Iff.rfl

/-- Canonical $\mathbb{Z}$-linear equivalence between incident-supported balanced weight functions
at $r$ and the local Borel--Moore balancing module `F.rayBalancingModule r`. -/
noncomputable def rayBalancingModuleEquiv (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    F.incidentBalancedWeightSubmodule r ≃ₗ[ℤ] F.rayBalancingModule r where
  toFun w := ⟨fun s ↦ w.1 s.1, (F.mem_rayBalancingModule_iff r w.1).mpr w.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := by
    classical
    refine ⟨fun s ↦ if hs : s ∈ F.incidentFacets r then u.1 ⟨s, hs⟩ else 0, ?_⟩
    refine ⟨fun s hs ↦ by simp [hs], (F.mem_rayBalancingModule_iff r _).mp ?_⟩
    convert u.2 using 1
    ext ⟨s, hs⟩
    simp [hs]
  left_inv w := by
    classical
    ext s
    by_cases hs : s ∈ F.incidentFacets r
    · simp [hs]
    · simp [hs, w.2.1 s hs]
  right_inv u := by
    classical
    ext ⟨s, hs⟩
    simp [hs]

/-- Forward evaluation formula for `CombinatorialWeightedFan.rayBalancingModuleEquiv`. -/
@[simp, grind =]
lemma rayBalancingModuleEquiv_apply (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (w : F.incidentBalancedWeightSubmodule r) (s : F.incidentFacets r) :
    (F.rayBalancingModuleEquiv r w).1 s = w.1 s.1 := by rfl

/-- Evaluation of the inverse of `CombinatorialWeightedFan.rayBalancingModuleEquiv` on an incident
facet `s ∈ F.incidentFacets r`. -/
@[simp]
lemma rayBalancingModuleEquiv_symm_apply_mem (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (u : F.rayBalancingModule r) {s : σ} (hs : s ∈ F.incidentFacets r) :
    ((F.rayBalancingModuleEquiv r).symm u).1 s = u.1 ⟨s, hs⟩ := by
  classical
  change (if h : s ∈ F.incidentFacets r then u.1 ⟨s, h⟩ else 0) = u.1 ⟨s, hs⟩
  simp [hs]

/-- **Local Borel--Moore Balancing Criterion (Rational Collinearity)**: when `F.weight` does not
vanish identically on a nonempty `F.incidentFacets r`, $F$ is uniquely balanced along $r$ if and
only if the restricted weight vector lies in `F.rayBalancingModule r` and every element of
`F.rayBalancingModule r` is rationally collinear with it. -/
theorem isUniquelyBalancedAtRay_iff_rayBalancingModule
    (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (hnz : (F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0) :
    F.IsUniquelyBalancedAtRay r ↔
      (fun s : F.incidentFacets r ↦ F.weight s.1) ∈ F.rayBalancingModule r ∧
        ∀ v ∈ F.rayBalancingModule r,
          ∃ a b : ℤ, a ≠ 0 ∧ a • v = b • (fun s : F.incidentFacets r ↦ F.weight s.1) := by
  classical
  constructor
  · intro h
    refine ⟨(F.mem_rayBalancingModule_iff r F.weight).mpr h.isBalancedAt, fun v hv ↦ ?_⟩
    by_cases hne : (F.incidentFacets r).Nonempty
    · obtain ⟨s₀, hs₀, hws₀⟩ := h.exists_weight_ne_zero hne
      let w := ((F.rayBalancingModuleEquiv r).symm ⟨v, hv⟩).1
      have hw : F.IsBalancedWeightAt r w :=
        ((F.rayBalancingModuleEquiv r).symm ⟨v, hv⟩).2.2
      refine ⟨F.weight s₀, v ⟨s₀, hs₀⟩, hws₀, ?_⟩
      ext ⟨s, hs⟩
      have heq := h.proportional hw hs hs₀
      have hws : w s = v ⟨s, hs⟩ := F.rayBalancingModuleEquiv_symm_apply_mem r ⟨v, hv⟩ hs
      have hws₀' : w s₀ = v ⟨s₀, hs₀⟩ := F.rayBalancingModuleEquiv_symm_apply_mem r ⟨v, hv⟩ hs₀
      rw [hws, hws₀'] at heq
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (F.weight s₀), heq]
    · refine ⟨1, 0, one_ne_zero, ?_⟩
      ext ⟨s, hs⟩
      exact False.elim (hne ⟨s, hs⟩)
  · rintro ⟨hmem, hcol⟩
    refine ⟨(F.mem_rayBalancingModule_iff r F.weight).mp hmem, hnz, fun w hw s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    obtain ⟨a, b, ha, hab⟩ :=
      hcol (fun s : F.incidentFacets r ↦ w s.1) ((F.mem_rayBalancingModule_iff r w).mpr hw)
    have h1 : a * w s₁ = b * F.weight s₁ := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun hab ⟨s₁, hs₁⟩
    have h2 : a * w s₂ = b * F.weight s₂ := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun hab ⟨s₂, hs₂⟩
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, h1, mul_right_comm, ← h2, mul_assoc]

/-- **Local Borel--Moore Balancing Criterion (Primitive Weights)**: when `F.weight` is primitive
on `F.incidentFacets r` (when nonempty, admitting `c : σ → ℤ` with
`∑ s ∈ F.incidentFacets r, c s * F.weight s = 1`), $F$ is uniquely balanced along $r$ if and only
if the local Borel--Moore balancing submodule `F.rayBalancingModule r` is generated over
$\mathbb{Z}$ by the restricted canonical weight vector. -/
theorem isUniquelyBalancedAtRay_iff_rayBalancingModule_eq_span
    (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (hprim : (F.incidentFacets r).Nonempty →
      ∃ c : σ → ℤ, ∑ s ∈ F.incidentFacets r, c s * F.weight s = 1) :
    F.IsUniquelyBalancedAtRay r ↔
      F.rayBalancingModule r =
        Submodule.span ℤ ({fun s : F.incidentFacets r ↦ F.weight s.1} : Set _) := by
  have hnz : (F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0 := by
    intro hne
    obtain ⟨c, hc⟩ := hprim hne
    by_contra hnone
    have hzero : ∑ s ∈ F.incidentFacets r, c s * F.weight s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hw0 : F.weight s = 0 := by_contra fun hwne ↦ hnone ⟨s, hs, hwne⟩
        rw [hw0, mul_zero]
    rw [hzero] at hc
    exact zero_ne_one hc
  rw [F.isUniquelyBalancedAtRay_iff_rayBalancingModule r hnz]
  constructor
  · rintro ⟨hmem, hcol⟩
    refine le_antisymm (fun v hv ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    rw [Submodule.mem_span_singleton]
    by_cases hne : (F.incidentFacets r).Nonempty
    · obtain ⟨c, hc⟩ := hprim hne
      obtain ⟨a, b, ha, hab⟩ := hcol v hv
      let k : ℤ := ∑ s : F.incidentFacets r, c s.1 * v s
      have hak : a * k = b := by
        calc
          a * k = ∑ s : F.incidentFacets r, c s.1 * (a * v s) := by
            rw [← smul_eq_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [smul_eq_mul, mul_left_comm]
          _ = ∑ s : F.incidentFacets r, c s.1 * (b * F.weight s.1) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hs := congr_fun hab s
            simp only [Pi.smul_apply, smul_eq_mul] at hs
            rw [hs]
          _ = b * ∑ s : F.incidentFacets r, c s.1 * F.weight s.1 := by
            rw [← smul_eq_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [smul_eq_mul, mul_left_comm]
          _ = b * ∑ s ∈ F.incidentFacets r, c s * F.weight s := by
            rw [Finset.univ_eq_attach,
              Finset.sum_attach (F.incidentFacets r) (fun s ↦ c s * F.weight s)]
          _ = b := by rw [hc, mul_one]
      refine ⟨k, ?_⟩
      ext s
      have hs := congr_fun hab s
      simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
      apply mul_left_cancel₀ ha
      rw [hs, ← hak, mul_assoc]
    · refine ⟨0, ?_⟩
      ext ⟨s, hs⟩
      exact False.elim (hne ⟨s, hs⟩)
  · intro hspan
    refine ⟨hspan ▸ Submodule.mem_span_singleton_self _, fun v hv ↦ ?_⟩
    rw [hspan, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨k, hk⟩
    exact ⟨1, k, one_ne_zero, by rw [one_smul, hk]⟩

/-- **Local Borel--Moore Balancing Criterion (Unit Weights)**: when all facets incident to $r$
carry unit weights $\omega(s) = 1$, $F$ is uniquely balanced along $r$ if and only if the local
Borel--Moore balancing submodule `F.rayBalancingModule r` is generated by the constant weight
vector $\mathbf{1}$. -/
theorem isUniquelyBalancedAtRay_iff_rayBalancingModule_eq_span_one
    (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (hunit : ∀ s ∈ F.incidentFacets r, F.weight s = 1) :
    F.IsUniquelyBalancedAtRay r ↔
      F.rayBalancingModule r = Submodule.span ℤ ({(1 : F.incidentFacets r → ℤ)} : Set _) := by
  classical
  have hone_eq : (1 : F.incidentFacets r → ℤ) = fun s ↦ F.weight s.1 := by
    ext ⟨s, hs⟩
    exact (hunit s hs).symm
  have hprim : (F.incidentFacets r).Nonempty →
      ∃ c : σ → ℤ, ∑ s ∈ F.incidentFacets r, c s * F.weight s = 1 := by
    rintro ⟨s₀, hs₀⟩
    refine ⟨fun s ↦ if s = s₀ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single s₀]
    · simp only [↓reduceIte, one_mul, hunit s₀ hs₀]
    · intro s _ hne
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot
      exact False.elim (hnot hs₀)
  rw [hone_eq]
  exact F.isUniquelyBalancedAtRay_iff_rayBalancingModule_eq_span r hprim

end BalancingAndTension

section ReducedStarFan

variable {ι σ N : Type*} [AddCommGroup N]

/-- The reduced star fan $\Sigma^r$ of a combinatorial weighted fan $F$ at a codimension-one face
$r \in \iota$, constructed as a one-dimensional weighted fan in the quotient module $N / L(r)$
whose rays correspond to the facets of $F$ incident to $r$. -/
@[expose, simps]
def reducedStarFan (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    CombinatorialWeightedFan (Fin 1) σ (F.RayQuotient r) where
  codimOneFaces := {0}
  facets := F.incidentFacets r
  inc := fun _ s ↦ F.inc r s
  relGen := fun _ s ↦ Submodule.Quotient.mk (F.relGen r s)
  faceSpan := fun _ ↦ ⊥
  weight := fun s ↦ if F.inc r s = true then F.weight s else 0

/-- The reduced star fan $\Sigma^r$ of an effective combinatorial weighted fan is effective. -/
instance IsEffective.reducedStarFan {F : CombinatorialWeightedFan ι σ N}
    [hF : F.IsEffective] (r : ι) :
    (F.reducedStarFan r).IsEffective where
  pos_weight {s} hs := by
    have hmem := (F.mem_incidentFacets_iff r s).mp hs
    simpa only [reducedStarFan_weight, hmem.right, ↓reduceIte] using hF.pos_weight hmem.left
  weight_eq_zero_of_notMem {s} hs := by
    by_cases hinc : F.inc r s = true
    · have hs' : s ∉ F.facets := fun hmem ↦ hs ((F.mem_incidentFacets_iff r s).mpr ⟨hmem, hinc⟩)
      simp only [reducedStarFan_weight, hinc, ↓reduceIte, hF.weight_eq_zero_of_notMem hs']
    · rw [reducedStarFan_weight, ite_eq_right hinc]
  inc_only_mem {i s} hinc := by
    refine ⟨Finset.mem_singleton.mpr (Subsingleton.elim i 0), (F.mem_incidentFacets_iff r s).mpr ?_⟩
    exact ⟨(hF.inc_only_mem hinc).right, hinc⟩
  relGen_eq_zero_of_not_inc {i s} hinc := by
    change Submodule.Quotient.mk (F.relGen r s) = 0
    rw [hF.relGen_eq_zero_of_not_inc hinc]
    rfl
  relGen_notMem_faceSpan {i s} hinc := by
    change Submodule.Quotient.mk (F.relGen r s) ∉ (⊥ : Submodule ℤ (F.RayQuotient r))
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hF.relGen_notMem_faceSpan hinc
  faceSpan_eq_bot_of_notMem _ := rfl

/-- The incident facets of the reduced star fan $\Sigma^r$ are the facets incident to $r$. -/
@[simp, grind =]
lemma reducedStarFan_incidentFacets (F : CombinatorialWeightedFan ι σ N) (r : ι) (i : Fin 1) :
    (F.reducedStarFan r).incidentFacets i = F.incidentFacets r := by
  ext s
  simp only [mem_incidentFacets_iff, reducedStarFan_facets, reducedStarFan_inc, and_self_right]

/-- The weighted relative-generator sum of the reduced star fan $\Sigma^r$ is the quotient image of
`F.weightedRelSum w r` in $N / L(r)$. -/
lemma reducedStarFan_weightedRelSum (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (w : σ → ℤ) (i : Fin 1) :
    (F.reducedStarFan r).weightedRelSum w i =
      Submodule.Quotient.mk (F.weightedRelSum w r) := by
  simp only [weightedRelSum, F.reducedStarFan_incidentFacets]
  rw [← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_zsmul]
  rfl

/-- A weight assignment $w : \sigma \to \mathbb{Z}$ is balanced at the origin of the reduced star
fan $\Sigma^r$ if and only if $w$ is balanced at the face $r$ in $F$. -/
theorem isBalancedWeightAt_reducedStarFan_iff (F : CombinatorialWeightedFan ι σ N) (r : ι)
    (w : σ → ℤ) :
    (F.reducedStarFan r).IsBalancedWeightAt 0 w ↔ F.IsBalancedWeightAt r w := by
  rw [isBalancedWeightAt_iff, isBalancedWeightAt_iff, F.reducedStarFan_weightedRelSum,
    reducedStarFan_faceSpan, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]

/-- The reduced star fan $\Sigma^r$ is balanced in $N / L(r)$ if and only if $F$ is balanced at
the face $r$. -/
theorem isBalanced_reducedStarFan_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    (F.reducedStarFan r).IsBalanced ↔ F.IsBalancedAt r := by
  rw [isBalanced_iff]
  have hmem : ∀ i : Fin 1, i ∈ (F.reducedStarFan r).codimOneFaces ↔ i = 0 := by
    intro i
    simp [reducedStarFan]
  simp only [hmem, forall_eq, IsBalancedAt]
  have hsum : (F.reducedStarFan r).weightedRelSum (F.reducedStarFan r).weight 0 =
      (F.reducedStarFan r).weightedRelSum F.weight 0 := by
    simp only [weightedRelSum, F.reducedStarFan_incidentFacets]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hinc : F.inc r s = true := (F.mem_incidentFacets_iff r s).mp hs |>.right
    simp [reducedStarFan, hinc]
  rw [isBalancedWeightAt_iff, hsum, ← isBalancedWeightAt_iff,
    isBalancedWeightAt_reducedStarFan_iff]

/-- If $F$ is balanced at a face $r$, then its reduced star fan $\Sigma^r$ is balanced. -/
lemma IsBalancedAt.isBalanced_reducedStarFan
    {F : CombinatorialWeightedFan ι σ N} {r : ι} (h : F.IsBalancedAt r) :
    (F.reducedStarFan r).IsBalanced :=
  (isBalanced_reducedStarFan_iff F r).mpr h

/-- The reduced star fan $\Sigma^r$ is uniquely balanced if and only if $F$ is uniquely balanced
along the face $r$. -/
theorem isUniquelyBalanced_reducedStarFan_iff (F : CombinatorialWeightedFan ι σ N) (r : ι) :
    (F.reducedStarFan r).IsUniquelyBalanced ↔ F.IsUniquelyBalancedAtRay r := by
  have hbal : (F.reducedStarFan r).IsBalancedAt 0 ↔ F.IsBalancedAt r := by
    rw [← isBalanced_reducedStarFan_iff F r, isBalanced_iff]
    exact ⟨fun h i _ ↦ Subsingleton.elim i 0 ▸ h,
      fun h ↦ h 0 (Finset.mem_singleton_self 0)⟩
  have hnz : (((F.reducedStarFan r).incidentFacets 0).Nonempty →
      ∃ s ∈ (F.reducedStarFan r).incidentFacets 0, (F.reducedStarFan r).weight s ≠ 0) ↔
      ((F.incidentFacets r).Nonempty → ∃ s ∈ F.incidentFacets r, F.weight s ≠ 0) := by
    rw [F.reducedStarFan_incidentFacets]
    refine imp_congr_right fun _ ↦ exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
    have hinc : F.inc r s = true := (F.mem_incidentFacets_iff r s).mp hs |>.right
    simp only [reducedStarFan_weight, hinc, ↓reduceIte]
  constructor
  · intro h
    rcases h 0 (Finset.mem_singleton_self 0) with ⟨hb, hne, huniq⟩
    refine ⟨hbal.mp hb, hnz.mp hne, fun w hw s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hw' := (isBalancedWeightAt_reducedStarFan_iff F r w).mpr hw
    have hs₁' : s₁ ∈ (F.reducedStarFan r).incidentFacets 0 := by simpa using hs₁
    have hs₂' : s₂ ∈ (F.reducedStarFan r).incidentFacets 0 := by simpa using hs₂
    have heq := huniq w hw' s₁ hs₁' s₂ hs₂'
    have hinc₁ : F.inc r s₁ = true := (F.mem_incidentFacets_iff r s₁).mp hs₁ |>.right
    have hinc₂ : F.inc r s₂ = true := (F.mem_incidentFacets_iff r s₂).mp hs₂ |>.right
    simpa [reducedStarFan, hinc₁, hinc₂] using heq
  · rintro ⟨hb, hne, huniq⟩ i _
    rw [Subsingleton.elim i 0]
    refine ⟨hbal.mpr hb, hnz.mpr hne, fun w hw s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hw' := (isBalancedWeightAt_reducedStarFan_iff F r w).mp hw
    have hs₁' : s₁ ∈ F.incidentFacets r := by simpa using hs₁
    have hs₂' : s₂ ∈ F.incidentFacets r := by simpa using hs₂
    have heq := huniq w hw' s₁ hs₁' s₂ hs₂'
    have hinc₁ : F.inc r s₁ = true := (F.mem_incidentFacets_iff r s₁).mp hs₁' |>.right
    have hinc₂ : F.inc r s₂ = true := (F.mem_incidentFacets_iff r s₂).mp hs₂' |>.right
    simpa [reducedStarFan, hinc₁, hinc₂] using heq

end ReducedStarFan

section NonVacuityExamples

private def rankTwoPrimitiveFan : CombinatorialWeightedFan (Fin 1) (Fin 2) (ℤ × ℤ × ℤ) where
  codimOneFaces := {0}
  facets := Finset.univ
  inc := fun _ _ ↦ true
  relGen := fun _ s ↦ match s with | 0 => (1, 0, 3) | 1 => (0, 1, -2)
  faceSpan := fun _ ↦ Submodule.span ℤ ({(1, 0, 0), (0, 1, 0)} : Set (ℤ × ℤ × ℤ))
  weight := fun s ↦ match s with | 0 => 2 | 1 => 3

private lemma mem_xySpan_iff (x y z : ℤ) :
    (x, y, z) ∈ Submodule.span ℤ ({(1, 0, 0), (0, 1, 0)} : Set (ℤ × ℤ × ℤ)) ↔ z = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    have hz := congrArg (fun t : ℤ × ℤ × ℤ ↦ t.snd.snd) h
    simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero] using hz.symm
  · rintro rfl
    exact ⟨x, y, by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]⟩

private instance instIsEffectiveRankTwoPrimitiveFan : rankTwoPrimitiveFan.IsEffective where
  pos_weight {s} _ := by revert s; decide
  weight_eq_zero_of_notMem hs := False.elim (hs (Finset.mem_univ _))
  inc_only_mem {r s} _ := ⟨Finset.mem_singleton.mpr (Subsingleton.elim r 0), Finset.mem_univ s⟩
  relGen_eq_zero_of_not_inc h := nomatch h
  relGen_notMem_faceSpan {r s} _ := by
    have hcoord : ∀ s' : Fin 2, rankTwoPrimitiveFan.relGen r s' =
        ((rankTwoPrimitiveFan.relGen r s').fst,
          (rankTwoPrimitiveFan.relGen r s').snd.fst,
          (rankTwoPrimitiveFan.relGen r s').snd.snd) := fun _ ↦ rfl
    change rankTwoPrimitiveFan.relGen r s ∉
      Submodule.span ℤ ({(1, 0, 0), (0, 1, 0)} : Set (ℤ × ℤ × ℤ))
    rw [hcoord s, mem_xySpan_iff]
    revert r s
    decide
  faceSpan_eq_bot_of_notMem {r} hr :=
    False.elim (hr (Finset.mem_singleton.mpr (Subsingleton.elim r 0)))

private lemma isBalanced_rankTwoPrimitiveFan : rankTwoPrimitiveFan.IsBalanced := by
  intro r _
  rw [isBalancedAt_iff, Subsingleton.elim r 0]
  have hsum : rankTwoPrimitiveFan.weightedRelSum rankTwoPrimitiveFan.weight 0 = (2, 3, 0) := by
    decide
  rw [hsum]
  exact (mem_xySpan_iff 2 3 0).mpr rfl

private lemma isUniquelyBalanced_rankTwoPrimitiveFan :
    rankTwoPrimitiveFan.IsUniquelyBalanced := by
  intro r _
  rw [Subsingleton.elim r 0]
  refine IsUniquelyBalancedAtRay.of_isEffective
    (isBalanced_rankTwoPrimitiveFan 0 (Finset.mem_singleton_self 0)) ?_
  intro w hw s₁ _ s₂ _
  have huniv : rankTwoPrimitiveFan.incidentFacets 0 = {0, 1} := by decide
  rw [isBalancedWeightAt_iff, weightedRelSum_def, huniv,
    Finset.sum_pair (by decide)] at hw
  simp only [rankTwoPrimitiveFan, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero, zero_add] at hw
  rw [mem_xySpan_iff] at hw
  have hrel : w 0 * 3 = w 1 * 2 := by omega
  rcases Fin.exists_fin_two.mp ⟨s₁, rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨s₂, rfl⟩ with h2 | h2 <;>
    simp only [h1, h2, rankTwoPrimitiveFan] <;> omega

example : rankTwoPrimitiveFan.IsEffective := inferInstance

example : rankTwoPrimitiveFan.IsBalanced := isBalanced_rankTwoPrimitiveFan

example : rankTwoPrimitiveFan.IsUniquelyBalanced := isUniquelyBalanced_rankTwoPrimitiveFan

example : rankTwoPrimitiveFan.rayBalancingModule 0 =
    Submodule.span ℤ ({fun s : rankTwoPrimitiveFan.incidentFacets 0 ↦
      rankTwoPrimitiveFan.weight s.1} : Set _) := by
  refine (rankTwoPrimitiveFan.isUniquelyBalancedAtRay_iff_rayBalancingModule_eq_span 0 ?_).mp
    (isUniquelyBalanced_rankTwoPrimitiveFan 0 (Finset.mem_singleton_self 0))
  intro _
  refine ⟨fun s ↦ match s with | 0 => -1 | 1 => 1, ?_⟩
  decide

example : (rankTwoPrimitiveFan.reducedStarFan 0).IsEffective := inferInstance

example : (rankTwoPrimitiveFan.reducedStarFan 0).IsBalanced :=
  (rankTwoPrimitiveFan.isBalanced_reducedStarFan_iff 0).mpr
    (isBalanced_rankTwoPrimitiveFan 0 (Finset.mem_singleton_self 0))

example : (rankTwoPrimitiveFan.reducedStarFan 0).IsUniquelyBalanced :=
  (rankTwoPrimitiveFan.isUniquelyBalanced_reducedStarFan_iff 0).mpr
    (isUniquelyBalanced_rankTwoPrimitiveFan 0 (Finset.mem_singleton_self 0))

end NonVacuityExamples

end CombinatorialWeightedFan

end PaperLib.Tropical
