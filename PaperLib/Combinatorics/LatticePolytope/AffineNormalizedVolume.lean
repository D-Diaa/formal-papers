module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Normalized Volume and Affine Index of Rational Polytopes

This module develops, under standard Lean axioms, the coordinatewise rational inclusion, affine
index, direction integer-lattice bases, and intrinsic relative and lattice-normalized volumes of
rational convex polytopes $P \subseteq \mathbb{R}^\iota$ indexed by a finite coordinate type
$\iota$, following E. Ehrhart (1962), *C. R. Acad. Sci. Paris* 254, 616--618; P. McMullen (1978),
*Arch. Math.* 31, 509--516; M. Beck and S. Robins (2015), *Computing the Continuous Discretely*,
2nd ed., Springer, Chapters 3 and 5; and W. Bruns and J. Gubeladze (2009), *Polytopes, Rings, and
K-Theory*, Springer, Section 6.C.

## Main declarations

- `LatticePolytope.ratVecCast`, `LatticePolytope.IsNonemptyRationalPolytope`,
  `LatticePolytope.affineIndex`: coordinatewise rational inclusion
  $\mathbb{Q}^\iota \to \mathbb{R}^\iota$, rational convex polytopes,
  compactness/boundedness/measurability, rationality of the standard simplex
  `Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights`, and the subgroup divisibility
  criterion $((t \cdot \mathrm{aff}_{\mathbb{R}}(P)) \cap \mathbb{Z}^\iota \neq \emptyset) \iff
  \mathrm{affineIndex}(P) \mid t$.
- `LatticePolytope.HasIntLatticeBasis`,
  `LatticePolytope.IsNonemptyRationalPolytope.hasIntLatticeBasis`,
  `LatticePolytope.addHaar_eq_of_intLatticeBasis`, `LatticePolytope.relVolume`,
  `LatticePolytope.relVolume_eq_of_mem_affineSpan`, `LatticePolytope.relNormalizedVolume`: existence
  of $\mathbb{Z}$-bases of $\mathrm{vectorSpan}_{\mathbb{R}}(P) \cap \mathbb{Z}^\iota$ forming
  $\mathbb{R}$-bases of $\mathrm{vectorSpan}_{\mathbb{R}}(P)$, unimodular basis independence of the
  associated Haar measure, and translation-independent relative and normalized volumes.
- `LatticePolytope.affineDim_stdSimplex`, `LatticePolytope.relVolume_stdSimplex`,
  `LatticePolytope.relNormalizedVolume_stdSimplex`,
  `LatticePolytope.relNormalizedVolume_eq_relVolume_div_stdSimplex`,
  `LatticePolytope.relNormalizedVolume_eq_addHaar_div_stdSimplex`: exact evaluation
  $\mathrm{relVolume}(\Delta_\iota) = (|\iota| - 1)!^{-1}$ and
  $\mathrm{relNormalizedVolume}(\Delta_\iota) = 1$ on the standard simplex, together with
  Haar-measure-independent volume-ratio identities for full-dimensional subsets of $\Delta_\iota$.
- `LatticePolytope.affineIndex_stdSimplex`, `LatticePolytope.halfShiftSegment`,
  `LatticePolytope.affineIndex_halfShiftSegment`, `LatticePolytope.relVolume_halfShiftSegment`,
  `LatticePolytope.relNormalizedVolume_halfShiftSegment`: concrete evaluations on the standard
  simplex and the half-shifted vertical segment $\{1/2\} \times [0, 1] \subseteq \mathbb{R}^2$.
-/

public section

open Finset MeasureTheory Set
open scoped Pointwise ENNReal

namespace LatticePolytope

/-! ### 1. Rational polytopes and the affine index -/

section RationalPolytope

/-- Canonical coordinatewise inclusion of rational vectors $\mathbb{Q}^\iota$ into
$\mathbb{R}^\iota$. -/
def ratVecCast {ι : Type*} (q : ι → ℚ) : ι → ℝ := fun i ↦ (q i : ℝ)

/-- Definitional characterization of `LatticePolytope.ratVecCast`. -/
theorem ratVecCast_def {ι : Type*} (q : ι → ℚ) : ratVecCast q = fun i ↦ (q i : ℝ) := (rfl)

@[simp, grind =]
theorem ratVecCast_apply {ι : Type*} (q : ι → ℚ) (i : ι) : ratVecCast q i = (q i : ℝ) := (rfl)

/-- The coordinatewise inclusion `LatticePolytope.ratVecCast` is injective. -/
theorem ratVecCast_injective {ι : Type*} : Function.Injective (ratVecCast (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ Rat.cast_injective (congrFun h i)

private lemma ratVecCast_sub {ι : Type*} (q₁ q₂ : ι → ℚ) :
    ratVecCast (q₁ - q₂) = ratVecCast q₁ - ratVecCast q₂ := by funext i; simp

private lemma exists_den_prod_smul_ratVecCast_eq_intCast {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : ι → ℤ, (D : ℝ) • ratVecCast q = intCast z := by
  have := Fintype.ofFinite ι
  let D : ℕ := ∏ i : ι, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  refine ⟨D, hD, fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ), funext fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (q j).den) (Finset.mem_univ i)
  have hD_eq : D = (q i).den * c := hc
  have hdenR : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
  have hdiv : D / (q i).den = c := by rw [hD_eq, Nat.mul_div_cancel_left _ (q i).den_pos]
  rw [Pi.smul_apply, ratVecCast_apply, smul_eq_mul, intCast_apply, hdiv, Rat.cast_def, hD_eq]
  push_cast
  field_simp [hdenR]

/-- A subset $P \subseteq \mathbb{R}^\iota$ is a rational polytope if it is the convex hull of the
image under `LatticePolytope.ratVecCast` of a nonempty finite set of rational points in
$\mathbb{Q}^\iota$. -/
def IsNonemptyRationalPolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ V : Finset (ι → ℚ), V.Nonempty ∧ P = convexHull ℝ (ratVecCast '' (V : Set (ι → ℚ)))

/-- Definitional characterization of `LatticePolytope.IsNonemptyRationalPolytope`. -/
theorem isNonemptyRationalPolytope_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsNonemptyRationalPolytope P =
      (∃ V : Finset (ι → ℚ), V.Nonempty ∧ P = convexHull ℝ (ratVecCast '' (V : Set (ι → ℚ)))) :=
  (rfl)

@[simp, grind =]
theorem isNonemptyRationalPolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsNonemptyRationalPolytope P ↔
      ∃ V : Finset (ι → ℚ), V.Nonempty ∧ P = convexHull ℝ (ratVecCast '' (V : Set (ι → ℚ))) :=
  (Iff.rfl)

/-- Every rational polytope is nonempty. -/
theorem IsNonemptyRationalPolytope.nonempty {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : P.Nonempty := by
  rcases hP with ⟨V, ⟨q, hq⟩, rfl⟩
  exact ⟨ratVecCast q, subset_convexHull ℝ _ ⟨q, hq, rfl⟩⟩

/-- Every rational polytope is convex over $\mathbb{R}$. -/
theorem IsNonemptyRationalPolytope.convex {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : Convex ℝ P := by
  rcases hP with ⟨_, _, rfl⟩; exact convex_convexHull ℝ _

/-- Every rational polytope in $\mathbb{R}^\iota$ is compact. -/
theorem IsNonemptyRationalPolytope.isCompact {ι : Type*} {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : IsCompact P := by
  rcases hP with ⟨V, _, rfl⟩
  exact (V.finite_toSet.image ratVecCast).isCompact_convexHull ℝ

/-- Over a finite coordinate type $\iota$, every rational polytope is bounded. -/
theorem IsNonemptyRationalPolytope.isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : Bornology.IsBounded P := by
  have := Fintype.ofFinite ι; exact hP.isCompact.isBounded

/-- Over a finite coordinate type $\iota$, every rational polytope is Borel measurable. -/
theorem IsNonemptyRationalPolytope.measurableSet {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : MeasurableSet P := hP.isCompact.isClosed.measurableSet

private lemma single_mem_stdSimplex_range {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  have := Fintype.ofFinite ι
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

/-- For any nonempty finite index type $\iota$, the standard simplex
`Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights` is a rational polytope. -/
theorem isNonemptyRationalPolytope_stdSimplex (ι : Type*) [Finite ι] [Nonempty ι] :
    IsNonemptyRationalPolytope
      (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℚ), Finset.univ_nonempty.image _, ?_⟩
  ext x
  have himg : ratVecCast '' ((Finset.univ.image fun i : ι ↦ Pi.single i (1 : ℚ)) : Set (ι → ℚ)) =
      (fun i : ι ↦ Pi.single i (1 : ℝ)) '' (Set.univ : Set ι) := by
    ext y; simp only [Finset.coe_image, Finset.coe_univ, Set.image_image, Set.mem_image,
      Set.mem_univ, true_and]
    exact exists_congr fun i ↦ by
      rw [show ratVecCast (Pi.single i (1 : ℚ)) = Pi.single i (1 : ℝ) by
        funext j; by_cases hij : j = i <;> simp [hij]]
  rw [himg, TauCeti.mem_convexHull_pi_single_iff,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  simp

/-- The affine index of $P \subseteq \mathbb{R}^\iota$, defined as the least positive integer
$k \ge 1$ for which $k \cdot \mathrm{aff}_{\mathbb{R}}(P)$ meets $\mathbb{Z}^\iota$ (and $0$ if
no such positive dilation exists). -/
noncomputable def affineIndex {ι : Type*} (P : Set (ι → ℝ)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    (((k : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty}

/-- Definitional characterization of `LatticePolytope.affineIndex`. -/
theorem affineIndex_def {ι : Type*} (P : Set (ι → ℝ)) :
    affineIndex P = sInf {k : ℕ | 0 < k ∧
      (((k : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty} := (rfl)

/-- The affine index of $P \subseteq \mathbb{R}^\iota$ equals $1$ if and only if
$\mathrm{aff}_{\mathbb{R}}(P)$ contains an integer point. -/
theorem affineIndex_eq_one_iff {ι : Type*} {P : Set (ι → ℝ)} :
    affineIndex P = 1 ↔ ((affineSpan ℝ P : Set (ι → ℝ)) ∩ Set.range intCast).Nonempty := by
  let S : Set ℕ := {k : ℕ | 0 < k ∧
    (((k : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty}
  change sInf S = 1 ↔ _
  refine ⟨fun hs ↦ ?_, fun h1 ↦ ?_⟩
  · have hne : S.Nonempty := by
      by_contra he; rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hs
      exact zero_ne_one hs
    have h1mem : 1 ∈ S := hs ▸ Nat.sInf_mem hne
    simpa using h1mem.2
  · have hmem : 1 ∈ S := ⟨Nat.one_pos, by simpa using h1⟩
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun _ hk ↦ hk.1)

/-- If $P \subseteq \mathbb{R}^\iota$ contains an integer lattice point, then
`affineIndex P = 1`. -/
theorem affineIndex_eq_one_of_int_mem {ι : Type*} {P : Set (ι → ℝ)} {z : ι → ℤ}
    (hz : intCast z ∈ P) : affineIndex P = 1 :=
  affineIndex_eq_one_iff.mpr ⟨intCast z, subset_affineSpan ℝ P hz, z, rfl⟩

private lemma affineIndex_set_nonempty {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) :
    ({k : ℕ | 0 < k ∧
      (((k : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty}).Nonempty := by
  rcases hP with ⟨V, ⟨q₀, hq₀⟩, rfl⟩
  obtain ⟨D, hD, z, hz⟩ := exists_den_prod_smul_ratVecCast_eq_intCast q₀
  exact ⟨D, hD, intCast z,
    ⟨ratVecCast q₀, subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨q₀, hq₀, rfl⟩), hz⟩, z, rfl⟩

/-- For every rational polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite),
`0 < affineIndex P`. -/
theorem IsNonemptyRationalPolytope.affineIndex_pos {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : 0 < affineIndex P :=
  (Nat.sInf_mem (affineIndex_set_nonempty hP)).1

/-- For every rational polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite), dilating
$\mathrm{aff}_{\mathbb{R}}(P)$ by `affineIndex P` intersects $\mathbb{Z}^\iota$. -/
theorem IsNonemptyRationalPolytope.smul_affineIndex_affineSpan_inter_intCast_nonempty {ι : Type*}
    [Finite ι] {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P) :
    (((affineIndex P : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty :=
  (Nat.sInf_mem (affineIndex_set_nonempty hP)).2

/-- Subgroup divisibility characterization of the affine index: for a rational polytope
$P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) and any $t \in \mathbb{N}$, the dilated affine hull
$t \cdot \mathrm{aff}_{\mathbb{R}}(P)$ meets $\mathbb{Z}^\iota$ if and only if
`affineIndex P ∣ t`. -/
theorem IsNonemptyRationalPolytope.smul_affineSpan_inter_intCast_nonempty_iff {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P) (t : ℕ) :
    (((t : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty ↔
      affineIndex P ∣ t := by
  obtain ⟨x₀, hx₀P⟩ := hP.nonempty
  have hx₀ : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx₀P
  let G : AddSubgroup ℤ :=
    { carrier := {k : ℤ | ∃ z : ι → ℤ, intCast z - (k : ℝ) • x₀ ∈ vectorSpan ℝ P}
      zero_mem' := ⟨0, by
        rw [show intCast (0 : ι → ℤ) - ((0 : ℤ) : ℝ) • x₀ = 0 by funext i; simp]
        exact (vectorSpan ℝ P).zero_mem⟩
      add_mem' := fun {k₁ k₂} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by
        rw [show intCast (z₁ + z₂) - ((k₁ + k₂ : ℤ) : ℝ) • x₀ =
          (intCast z₁ - (k₁ : ℝ) • x₀) + (intCast z₂ - (k₂ : ℝ) • x₀) by
          funext i; simp [add_mul]; ring]
        exact (vectorSpan ℝ P).add_mem hz₁ hz₂⟩
      neg_mem' := fun {k} ⟨z, hz⟩ ↦ ⟨-z, by
        rw [show intCast (-z) - ((-k : ℤ) : ℝ) • x₀ = -(intCast z - (k : ℝ) • x₀) by
          funext i; simp; ring]
        exact (vectorSpan ℝ P).neg_mem hz⟩ }
  have hpos_iff : ∀ {k : ℕ}, 0 < k →
      ((((k : ℝ) • (affineSpan ℝ P : Set (ι → ℝ))) ∩ Set.range intCast).Nonempty ↔
        (k : ℤ) ∈ G) := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, z, hz⟩
      have hdir := (vectorSpan ℝ P).smul_mem (k : ℝ)
        (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hy hx₀)
      exact ⟨z, by simpa [smul_sub, hz] using hdir⟩
    · rintro ⟨z, hz⟩
      refine ⟨intCast z, ⟨(k : ℝ)⁻¹ • intCast z, ?_, smul_inv_smul₀ hk0 _⟩, z, rfl⟩
      have hinv := (vectorSpan ℝ P).smul_mem (k : ℝ)⁻¹ hz
      rw [Int.cast_natCast, smul_sub, inv_smul_smul₀ hk0, ← direction_affineSpan] at hinv
      simpa [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hinv hx₀
  set m := affineIndex P
  have hm_pos : 0 < m := hP.affineIndex_pos
  have hmG : (m : ℤ) ∈ G :=
    (hpos_iff hm_pos).mp hP.smul_affineIndex_affineSpan_inter_intCast_nonempty
  by_cases ht0 : t = 0
  · subst ht0; simp only [Nat.cast_zero, dvd_zero, iff_true]
    exact ⟨0, ⟨x₀, hx₀, zero_smul ℝ x₀⟩, 0, by funext i; simp⟩
  · rw [hpos_iff (Nat.pos_of_ne_zero ht0)]
    refine ⟨fun htG ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · let r : ℕ := t % m
      have hrG : (r : ℤ) ∈ G := by
        have hsub : (r : ℤ) = (t : ℤ) - ((t / m : ℕ) : ℤ) • (m : ℤ) := by
          have hdiv := Nat.div_add_mod t m; rw [zsmul_eq_mul]; zify [r] at hdiv ⊢; linarith
        exact hsub ▸ G.sub_mem htG (G.zsmul_mem hmG _)
      by_contra hndvd
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
      have hr_lt : r < m := Nat.mod_lt t hm_pos
      have hr_ge : m ≤ r := Nat.sInf_le ⟨hr_pos, (hpos_iff hr_pos).mpr hrG⟩
      omega
    · subst hq; simpa [Nat.cast_mul, zsmul_eq_mul, mul_comm] using G.zsmul_mem hmG (q : ℤ)

/-- For a rational polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite), the Ehrhart count
`ehrCount P t` vanishes whenever `¬ affineIndex P ∣ t`. -/
theorem IsNonemptyRationalPolytope.ehrCount_eq_zero_of_not_dvd {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P) {t : ℕ}
    (ht : ¬ affineIndex P ∣ t) : ehrCount P t = 0 := by
  rw [ehrCount_def]
  suffices latticeSet P t = ∅ by simp [this]
  ext z; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, htx⟩
  exact ht ((hP.smul_affineSpan_inter_intCast_nonempty_iff t).mp
    ⟨intCast z, ⟨x, subset_affineSpan ℝ P hx, htx⟩, z, rfl⟩)

end RationalPolytope

/-! ### 2. Direction integer lattice, relative volume, and normalized volume -/

section NormalizedVolume

/-- A subset $P \subseteq \mathbb{R}^\iota$ admits a direction integer-lattice basis if its
direction subspace $\mathrm{vectorSpan}_{\mathbb{R}}(P)$ has an $\mathbb{R}$-basis indexed by
$\mathrm{Fin}(\dim_{\mathrm{aff}}(P))$ whose $\mathbb{Z}$-span equals
$\mathrm{vectorSpan}_{\mathbb{R}}(P) \cap \mathbb{Z}^\iota$. -/
def HasIntLatticeBasis {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∃ b : Module.Basis (Fin (affineDim P)) ℝ (vectorSpan ℝ P),
    (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast}

/-- Definitional characterization of `LatticePolytope.HasIntLatticeBasis`. -/
theorem hasIntLatticeBasis_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasIntLatticeBasis P =
      (∃ b : Module.Basis (Fin (affineDim P)) ℝ (vectorSpan ℝ P),
        (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ P)) =
          {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast}) := (rfl)

@[simp, grind =]
theorem hasIntLatticeBasis_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasIntLatticeBasis P ↔
      ∃ b : Module.Basis (Fin (affineDim P)) ℝ (vectorSpan ℝ P),
        (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ P)) =
          {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast} := (Iff.rfl)

private lemma closure_range_basis_eq_int_repr {κ E : Type*} [Finite κ] [AddCommGroup E]
    [Module ℝ E] (b : Module.Basis κ ℝ E) :
    (AddSubgroup.closure (Set.range b) : Set E) =
      {w : E | ∀ i : κ, ∃ k : ℤ, b.repr w i = (k : ℝ)} := by
  classical
  have := Fintype.ofFinite κ
  let H : AddSubgroup E :=
    { carrier := {w : E | ∀ i : κ, ∃ k : ℤ, b.repr w i = (k : ℝ)}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := fun {x y} hx hy i ↦
        let ⟨kx, hkx⟩ := hx i; let ⟨ky, hky⟩ := hy i; ⟨kx + ky, by simp [hkx, hky]⟩
      neg_mem' := fun {x} hx i ↦ let ⟨kx, hkx⟩ := hx i; ⟨-kx, by simp [hkx]⟩ }
  ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hle : AddSubgroup.closure (Set.range b) ≤ H := (AddSubgroup.closure_le (K := H)).mpr <| by
      rintro _ ⟨j, rfl⟩ i
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    exact hle hw
  · choose k hk using hw
    have hw_eq : w = ∑ i : κ, k i • b i := by
      conv_lhs => rw [← b.sum_repr w]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hk i, ← Int.cast_smul_eq_zsmul ℝ]
    exact hw_eq ▸ sum_mem fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (k i)

/-- Unimodular basis independence: any two finite-indexed $\mathbb{R}$-bases of
$\mathrm{vectorSpan}_{\mathbb{R}}(P)$ whose $\mathbb{Z}$-spans both equal
$\mathrm{vectorSpan}_{\mathbb{R}}(P) \cap \mathbb{Z}^\iota$ define the exact same Haar measure. -/
theorem addHaar_eq_of_intLatticeBasis {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Set (ι → ℝ)}
    (b₁ b₂ : Module.Basis κ ℝ (vectorSpan ℝ P))
    (hb₁ : (AddSubgroup.closure (Set.range b₁) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast})
    (hb₂ : (AddSubgroup.closure (Set.range b₂) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast}) :
    b₁.addHaar = b₂.addHaar := by
  classical
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := b₁.finiteDimensional_of_finite
  have : SecondCountableTopology (vectorSpan ℝ P) :=
    b₁.equivFunL.toHomeomorph.secondCountableTopology
  have h12 : ∀ i j : κ, ∃ k : ℤ, b₁.toMatrix b₂ i j = (k : ℝ) := fun i j ↦ by
    have hmem : b₂ j ∈ (AddSubgroup.closure (Set.range b₁) : Set (vectorSpan ℝ P)) := by
      rw [hb₁, ← hb₂]; exact AddSubgroup.subset_closure (Set.mem_range_self j)
    rw [closure_range_basis_eq_int_repr] at hmem
    simpa [Module.Basis.toMatrix_apply] using hmem i
  have h21 : ∀ i j : κ, ∃ k : ℤ, b₂.toMatrix b₁ i j = (k : ℝ) := fun i j ↦ by
    have hmem : b₁ j ∈ (AddSubgroup.closure (Set.range b₂) : Set (vectorSpan ℝ P)) := by
      rw [hb₂, ← hb₁]; exact AddSubgroup.subset_closure (Set.mem_range_self j)
    rw [closure_range_basis_eq_int_repr] at hmem
    simpa [Module.Basis.toMatrix_apply] using hmem i
  rw [eq_comm, Module.Basis.addHaar_eq_iff, Module.Basis.coe_parallelepiped,
    MeasureTheory.Measure.addHaar_parallelepiped]
  choose A₀ hA using h12; choose B₀ hB using h21
  let A : Matrix κ κ ℤ := Matrix.of A₀; let B : Matrix κ κ ℤ := Matrix.of B₀
  have hM1 : b₁.toMatrix b₂ = (Int.castRingHom ℝ).mapMatrix A := by ext i j; exact hA i j
  have hM2 : b₂.toMatrix b₁ = (Int.castRingHom ℝ).mapMatrix B := by ext i j; exact hB i j
  have hmul : (Int.castRingHom ℝ).mapMatrix (A * B) = (1 : Matrix κ κ ℝ) := by
    rw [map_mul, ← hM1, ← hM2, Module.Basis.toMatrix_mul_toMatrix_flip]
  have hAB : A * B = 1 := by
    ext i j; have hij := congrFun (congrFun hmul i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.one_apply] at hij ⊢
    by_cases h : i = j <;> simp only [h, ↓reduceIte] at hij ⊢ <;> exact_mod_cast hij
  have hdet_mul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet_unit : A.det = 1 ∨ A.det = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul).imp And.left And.left
  have hdet_real : |b₁.det b₂| = 1 := by
    rw [Module.Basis.det_apply, hM1, ← RingHom.map_det (Int.castRingHom ℝ) A]
    rcases hdet_unit with h | h <;> simp [h]
  rw [hdet_real, ENNReal.ofReal_one]

/-- Every rational polytope $P \subseteq \mathbb{R}^\iota$ over a finite coordinate type $\iota$
admits a direction integer-lattice basis. -/
theorem IsNonemptyRationalPolytope.hasIntLatticeBasis {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : HasIntLatticeBasis P := by
  classical
  have := Fintype.ofFinite ι
  rcases hP with ⟨V, _, hPV⟩
  let L : Submodule ℤ (ι → ℤ) :=
    { carrier := {z : ι → ℤ | intCast z ∈ vectorSpan ℝ P}
      zero_mem' := by
        change intCast 0 ∈ vectorSpan ℝ P
        rw [show intCast (0 : ι → ℤ) = 0 by funext i; simp]; exact (vectorSpan ℝ P).zero_mem
      add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
        change intCast (z₁ + z₂) ∈ vectorSpan ℝ P
        rw [show intCast (z₁ + z₂) = intCast z₁ + intCast z₂ by funext i; simp]
        exact (vectorSpan ℝ P).add_mem hz₁ hz₂
      smul_mem' := fun k {z} hz ↦ by
        change intCast (k • z) ∈ vectorSpan ℝ P
        rw [show intCast (k • z) = (k : ℝ) • intCast z by funext i; simp]
        exact (vectorSpan ℝ P).smul_mem (k : ℝ) hz }
  let ⟨r, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) L
  let v : Fin r → vectorSpan ℝ P := fun k ↦ ⟨intCast (bL k).1, (bL k).2⟩
  let u : Fin r → (ι → ℚ) := fun k i ↦ ((bL k).1 i : ℚ)
  have hu_li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ k : Fin r, (c k).den
    have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (c k).den_pos
    let m : Fin r → ℤ := fun k ↦ (c k).num * ((D / (c k).den : ℕ) : ℤ)
    have hm_cast : ∀ k : Fin r, (m k : ℚ) = (D : ℚ) * c k := fun k ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j : Fin r ↦ (c j).den) (Finset.mem_univ k)
      have hD_eq : D = (c k).den * q := hq
      have hdiv : D / (c k).den = q := by rw [hD_eq, Nat.mul_div_cancel_left _ (c k).den_pos]
      have hdenQ : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c k).den_pos.ne'
      simp only [m, hdiv, Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den (c k), hD_eq, Nat.cast_mul]
      field_simp [hdenQ]
    have hsumZ : ∑ k : Fin r, m k • bL k = 0 := by
      apply Subtype.ext
      change L.subtype (∑ k : Fin r, m k • bL k) = 0
      rw [map_sum]; funext i
      have hi : (((∑ k : Fin r, (L.subtype (m k • bL k))) i : ℤ) : ℚ) = 0 := by
        calc
          (((∑ k : Fin r, (L.subtype (m k • bL k))) i : ℤ) : ℚ)
            = ∑ k : Fin r, (m k : ℚ) * u k i := by simp [u]
          _ = ∑ k : Fin r, (D : ℚ) * (c k * u k i) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hm_cast k, mul_assoc]
          _ = (D : ℚ) * (∑ k : Fin r, c k • u k) i := by
              rw [← Finset.mul_sum, Finset.sum_apply]; rfl
          _ = 0 := by rw [hc]; simp
      simpa using Int.cast_eq_zero.mp hi
    have hm0 := Fintype.linearIndependent_iff.mp bL.linearIndependent m hsumZ
    intro k
    have h0 : (D : ℚ) * c k = 0 := by rw [← hm_cast k, hm0 k, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    obtain ⟨φ, hφ_u⟩ : ∃ φ : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ k : Fin r, φ (u k) = if k = j then 1 else 0 := by
      let U : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (Set.range u)
      let bU : Module.Basis (Fin r) ℚ U := Module.Basis.span hu_li
      obtain ⟨W, hUW⟩ := U.exists_isCompl
      refine ⟨(bU.coord j).comp (U.projectionOnto W hUW), fun k ↦ ?_⟩
      have hproj : U.projectionOnto W hUW (u k) = bU k := by
        rw [Submodule.projectionOnto_apply_of_mem_left hUW (Submodule.subset_span ⟨k, rfl⟩)]
        exact (Module.Basis.span_apply hu_li k).symm
      rw [LinearMap.comp_apply, hproj, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
    obtain ⟨Φ, hΦ_rat⟩ :
        ∃ Φ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ q : ι → ℚ, Φ (ratVecCast q) = (φ q : ℝ) := by
      refine ⟨{ toFun := fun x ↦ ∑ i : ι, (φ (Pi.single i 1) : ℝ) * x i
                map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
                map_smul' := fun a x ↦ by simp [Finset.mul_sum, mul_left_comm] }, fun q ↦ ?_⟩
      have hq : q = ∑ i : ι, q i • Pi.single i (1 : ℚ) := by
        funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro a _ hai; simp [Pi.single_eq_of_ne (Ne.symm hai)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hφq : φ q = ∑ i : ι, q i * φ (Pi.single i 1) := by
        conv_lhs => rw [hq]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ratVecCast_apply, hφq, Rat.cast_sum, Rat.cast_mul,
        mul_comm]
    have hΦ_v : ∀ k : Fin r, Φ (v k).1 = if k = j then 1 else 0 := fun k ↦ by
      rw [show (v k).1 = ratVecCast (u k) by funext i; simp [v, u], hΦ_rat, hφ_u]
      by_cases hkj : k = j <;> simp [hkj]
    have hval : Φ (∑ k : Fin r, c k • (v k).1) = 0 := by
      have h0 : ∑ k : Fin r, c k • (v k).1 = 0 := by
        have hsub0 := congrArg (vectorSpan ℝ P).subtype hc
        rw [map_sum, map_zero] at hsub0
        exact hsub0
      rw [h0, map_zero]
    rw [map_sum] at hval
    simpa [hΦ_v] using hval
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    have hdir_eq : vectorSpan ℝ P = vectorSpan ℝ (ratVecCast '' (V : Set (ι → ℚ))) := by
      rw [hPV, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have hsub : vectorSpan ℝ P ≤
        Submodule.map (vectorSpan ℝ P).subtype (Submodule.span ℝ (Set.range v)) := by
      refine hdir_eq.le.trans ?_
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂, hq₂, rfl⟩, rfl⟩
      have hmemP : ratVecCast q₁ - ratVecCast q₂ ∈ vectorSpan ℝ P :=
        hdir_eq.symm ▸ vsub_mem_vectorSpan ℝ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
      obtain ⟨D, hD, z, hz⟩ := exists_den_prod_smul_ratVecCast_eq_intCast (q₁ - q₂)
      rw [ratVecCast_sub] at hz
      have hzL : z ∈ L := by
        change intCast z ∈ vectorSpan ℝ P; rw [← hz]; exact (vectorSpan ℝ P).smul_mem (D : ℝ) hmemP
      have hz_span : (⟨intCast z, hzL⟩ : vectorSpan ℝ P) ∈ Submodule.span ℝ (Set.range v) := by
        have hveq : (⟨intCast z, hzL⟩ : vectorSpan ℝ P) =
            ∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k : ℝ) • v k := by
          apply Subtype.ext
          change intCast z =
            (vectorSpan ℝ P).subtype (∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k : ℝ) • v k)
          rw [map_sum]; funext i
          have hi := congrFun (congrArg L.subtype (bL.sum_repr ⟨z, hzL⟩)) i
          rw [map_sum L.subtype, Finset.sum_apply] at hi
          simp only [Submodule.coe_subtype, SetLike.val_smul, Pi.smul_apply, zsmul_eq_mul] at hi
          simp only [Finset.sum_apply, Submodule.coe_subtype, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul, v, intCast_apply]
          exact_mod_cast hi.symm
        rw [hveq]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      refine ⟨⟨ratVecCast q₁ - ratVecCast q₂, hmemP⟩, ?_, rfl⟩
      have hsmul := (Submodule.span ℝ (Set.range v)).smul_mem (D : ℝ)⁻¹ hz_span
      have heq : (⟨ratVecCast q₁ - ratVecCast q₂, hmemP⟩ : vectorSpan ℝ P) =
          (D : ℝ)⁻¹ • ⟨intCast z, hzL⟩ := by
        apply Subtype.ext; rw [SetLike.val_smul]; dsimp only; rw [← hz, inv_smul_smul₀ hD_ne]
      exact heq ▸ hsmul
    intro w _; obtain ⟨w', hw', hww'⟩ := hsub w.2; exact Subtype.ext hww' ▸ hw'
  let b₀ : Module.Basis (Fin r) ℝ (vectorSpan ℝ P) := Module.Basis.mk hv_li hv_span.ge
  have hr_dim : r = affineDim P := by
    rw [affineDim_def, Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  let b : Module.Basis (Fin (affineDim P)) ℝ (vectorSpan ℝ P) := b₀.reindex (finCongr hr_dim)
  refine ⟨b, ?_⟩
  have hrange : Set.range b = Set.range v := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩; exact ⟨(finCongr hr_dim).symm k, by simp [b, b₀]⟩
    · rintro ⟨k, rfl⟩; exact ⟨finCongr hr_dim k, by simp [b, b₀]⟩
  rw [hrange]; ext w; refine ⟨fun hw ↦ ?_, ?_⟩
  · let H : AddSubgroup (vectorSpan ℝ P) :=
      { carrier := {x : vectorSpan ℝ P | x.1 ∈ Set.range intCast}
        zero_mem' := ⟨0, by funext i; simp⟩
        add_mem' := fun {x y} ⟨zx, hzx⟩ ⟨zy, hzy⟩ ↦ ⟨zx + zy, by funext i; simp [← hzx, ← hzy]⟩
        neg_mem' := fun {x} ⟨zx, hzx⟩ ↦ ⟨-zx, by funext i; simp [← hzx]⟩ }
    have hle : AddSubgroup.closure (Set.range v) ≤ H :=
      (AddSubgroup.closure_le (K := H)).mpr <| by
        rintro _ ⟨k, rfl⟩
        exact ⟨(bL k).1, rfl⟩
    exact hle hw
  · rintro ⟨z, hz⟩
    have hzL : z ∈ L := by change intCast z ∈ vectorSpan ℝ P; rw [hz]; exact w.2
    have hweq : w = ∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k) • v k := by
      apply Subtype.ext; rw [← hz]
      have hsum_val : (∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k) • v k).1 =
          ∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k : ℝ) • (v k).1 := by
        change (vectorSpan ℝ P).subtype (∑ k : Fin r, (bL.repr ⟨z, hzL⟩ k) • v k) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Int.cast_smul_eq_zsmul]
      rw [hsum_val]; funext i
      have hi := congrFun (congrArg L.subtype (bL.sum_repr ⟨z, hzL⟩)) i
      rw [map_sum L.subtype, Finset.sum_apply] at hi
      simp only [Submodule.coe_subtype, SetLike.val_smul, Pi.smul_apply, zsmul_eq_mul] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, intCast_apply]
      exact_mod_cast hi.symm
    exact hweq ▸ sum_mem fun k _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self k)) _

/-- Intrinsic relative volume of $P \subseteq \mathbb{R}^\iota$ with respect to the direction
integer lattice $\mathrm{vectorSpan}_{\mathbb{R}}(P) \cap \mathbb{Z}^\iota$, equal to $0$ when $P$
is empty or admits no direction integer-lattice basis. -/
noncomputable def relVolume {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : ℝ :=
  @dite ℝ (P.Nonempty ∧ HasIntLatticeBasis P) (Classical.propDecidable _)
    (fun h ↦ (hasIntLatticeBasis_iff.mp h.2).choose.addHaar.real
      {v : vectorSpan ℝ P | h.1.some + v.1 ∈ P})
    (fun _ ↦ 0)

/-- Definitional characterization of `LatticePolytope.relVolume`. -/
theorem relVolume_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    relVolume P =
      @dite ℝ (P.Nonempty ∧ HasIntLatticeBasis P) (Classical.propDecidable _)
        (fun h ↦ (hasIntLatticeBasis_iff.mp h.2).choose.addHaar.real
          {v : vectorSpan ℝ P | h.1.some + v.1 ∈ P})
        (fun _ ↦ 0) := (rfl)

@[simp, grind =]
theorem relVolume_empty {ι : Type*} [Fintype ι] : relVolume (∅ : Set (ι → ℝ)) = 0 := by
  simp [relVolume]

/-- Basepoint and basis independence of `LatticePolytope.relVolume`: for every
$x_0 \in \mathrm{aff}_{\mathbb{R}}(P)$ and every finite-indexed $\mathbb{R}$-basis $b$ of
$\mathrm{vectorSpan}_{\mathbb{R}}(P)$ whose $\mathbb{Z}$-span equals
$\mathrm{vectorSpan}_{\mathbb{R}}(P) \cap \mathbb{Z}^\iota$,
`relVolume P = b.addHaar.real {v | x₀ + v.1 ∈ P}`. -/
theorem relVolume_eq_of_mem_affineSpan {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Set (ι → ℝ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ affineSpan ℝ P) (b : Module.Basis κ ℝ (vectorSpan ℝ P))
    (hb : (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast}) :
    relVolume P = b.addHaar.real {v : vectorSpan ℝ P | x₀ + v.1 ∈ P} := by
  classical
  have hPne : P.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, ← SetLike.mem_coe] at hx₀
    simp at hx₀
  have hcard : Fintype.card κ = affineDim P := by
    rw [affineDim_def, Module.finrank_eq_card_basis b]
  let e : κ ≃ Fin (affineDim P) := Fintype.equivFinOfCardEq hcard
  let b' : Module.Basis (Fin (affineDim P)) ℝ (vectorSpan ℝ P) := b.reindex e
  have hb' : (AddSubgroup.closure (Set.range b') : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast} := by
    have hr : Set.range b' = Set.range b := by
      ext v; refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩; exact ⟨e.symm k, by simp [b']⟩
      · rintro ⟨k, rfl⟩; exact ⟨e k, by simp [b']⟩
    rw [hr, hb]
  have hcond : P.Nonempty ∧ HasIntLatticeBasis P := ⟨hPne, ⟨b', hb'⟩⟩
  rw [relVolume_def]
  split_ifs
  have hhaar : (hasIntLatticeBasis_iff.mp hcond.2).choose.addHaar = b.addHaar := by
    rw [addHaar_eq_of_intLatticeBasis (hasIntLatticeBasis_iff.mp hcond.2).choose b'
      (hasIntLatticeBasis_iff.mp hcond.2).choose_spec hb', Module.Basis.addHaar_reindex]
  rw [hhaar]
  let x₁ : ι → ℝ := hcond.1.some
  have hx₁ : x₁ ∈ affineSpan ℝ P := subset_affineSpan ℝ P hcond.1.some_mem
  let w₀ : vectorSpan ℝ P :=
    ⟨x₀ - x₁, vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx₀ hx₁⟩
  have hset : {v : vectorSpan ℝ P | x₀ + v.1 ∈ P} =
      (fun v : vectorSpan ℝ P ↦ w₀ + v) ⁻¹' {v : vectorSpan ℝ P | x₁ + v.1 ∈ P} := by
    ext v; simp [w₀, sub_add_eq_add_sub]
  rw [Measure.real, Measure.real, hset, measure_preimage_add b.addHaar w₀]

/-- The lattice-normalized volume $\mathrm{relNormalizedVolume}(P) =
(\dim_{\mathrm{aff}}(P))! \cdot \mathrm{relVolume}(P)$ of $P \subseteq \mathbb{R}^\iota$. -/
noncomputable def relNormalizedVolume {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : ℝ :=
  (Nat.factorial (affineDim P) : ℝ) * relVolume P

/-- Definitional characterization of `LatticePolytope.relNormalizedVolume`. -/
theorem relNormalizedVolume_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    relNormalizedVolume P = (Nat.factorial (affineDim P) : ℝ) * relVolume P := (rfl)

@[simp, grind =]
theorem relNormalizedVolume_empty {ι : Type*} [Fintype ι] :
    relNormalizedVolume (∅ : Set (ι → ℝ)) = 0 := by
  rw [relNormalizedVolume_def, relVolume_empty, mul_zero]

end NormalizedVolume

/-! ### 3. The standard simplex and relative-to-simplex identities -/

section StdSimplex

/-- A vector $v \in \mathbb{R}^\iota$ ($\iota$ finite and nonempty) lies in the direction subspace
of the standard simplex if and only if $\sum_{i \in \iota} v_i = 0$. -/
theorem mem_vectorSpan_stdSimplex_iff {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ} :
    v ∈ vectorSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) ↔
      ∑ i : ι, v i = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · let K : Submodule ℝ (ι → ℝ) :=
      { carrier := {w : ι → ℝ | ∑ i : ι, w i = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ by
          change ∑ i : ι, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
        smul_mem' := fun c {x} hx ↦ by
          change ∑ i : ι, c * x i = 0; rw [← Finset.mul_sum, hx, mul_zero] }
    have hle : vectorSpan ℝ
        (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) ≤ K := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hx hy
      change ∑ i : ι, (x i - y i) = 0; rw [Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
    exact hle hv
  · have hdecomp : v = ∑ i : ι, v i • (Pi.single i (1 : ℝ) - Pi.single i₀ (1 : ℝ)) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (single_mem_stdSimplex_range i) (single_mem_stdSimplex_range i₀))

/-- A point $x \in \mathbb{R}^\iota$ ($\iota$ finite and nonempty) lies in the affine hull of the
standard simplex if and only if $\sum_{i \in \iota} x_i = 1$. -/
theorem mem_affineSpan_stdSimplex_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} :
    x ∈ affineSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) ↔
      ∑ i : ι, x i = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hp₀ : Pi.single i₀ (1 : ℝ) ∈
      affineSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) :=
    subset_affineSpan ℝ _ (single_mem_stdSimplex_range i₀)
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, direction_affineSpan,
    vsub_eq_sub, mem_vectorSpan_stdSimplex_iff]
  simp [Finset.sum_sub_distrib, sub_eq_zero]

private lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun i : ι ↦ i ≠ i₀) = Finset.univ.erase i₀ := by
    ext i; simp [and_comm]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

private noncomputable def stdSimplexDirEquiv (ι : Type*) [Fintype ι] (i₀ : ι) :
    vectorSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) ≃ₗ[ℝ]
      (Fin (Fintype.card ι - 1) → ℝ) := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  let eFin : {i : ι // i ≠ i₀} ≃ Fin (Fintype.card ι - 1) :=
    Fintype.equivFinOfCardEq (card_subtype_ne i₀)
  have hsum_compl : ∀ f : ι → ℝ, ∑ i ∈ Finset.univ.erase i₀, f i =
      ∑ k : Fin (Fintype.card ι - 1), f (eFin.symm k).1 := fun f ↦ by
    have hsub : ∑ i ∈ Finset.univ.erase i₀, f i = ∑ j : {i : ι // i ≠ i₀}, f j.1 :=
      Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) f
    rw [hsub, ← eFin.symm.sum_comp (fun j : {i : ι // i ≠ i₀} ↦ f j.1)]
  exact
    { toFun := fun v k ↦ v.1 (eFin.symm k).1
      invFun := fun u ↦ ⟨fun i ↦ if hi : i = i₀ then -∑ k, u k else u (eFin ⟨i, hi⟩), by
        rw [mem_vectorSpan_stdSimplex_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          hsum_compl]
        have h1 : (if hi : i₀ = i₀ then -∑ k, u k else u (eFin ⟨i₀, hi⟩)) = -∑ k, u k := by simp
        have h2 : ∑ k : Fin (Fintype.card ι - 1),
            (if hi : (eFin.symm k).1 = i₀ then -∑ j, u j else u (eFin ⟨(eFin.symm k).1, hi⟩)) =
            ∑ k, u k := Finset.sum_congr rfl fun k _ ↦ by simp [(eFin.symm k).2]
        rw [h1, h2, neg_add_cancel]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        apply Subtype.ext; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceDIte]
          have hv0 : ∑ j : ι, v.1 j = 0 := mem_vectorSpan_stdSimplex_iff.mp v.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum_compl] at hv0; linarith
        · simp [hi]
      right_inv := fun u ↦ by funext k; simp [(eFin.symm k).2] }

/-- For any nonempty finite index type $\iota$, the standard simplex has affine dimension
$|\iota| - 1$. -/
theorem affineDim_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    affineDim (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) =
      Fintype.card ι - 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [affineDim_def, LinearEquiv.finrank_eq (stdSimplexDirEquiv ι i₀),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma map_equiv_addHaar_eq_volume {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) :
    Measure.map e.toContinuousLinearEquiv ((Pi.basisFun ℝ (Fin d)).map e.symm).addHaar =
      volume := by
  let eL : E ≃L[ℝ] (Fin d → ℝ) := e.toContinuousLinearEquiv
  let b : Module.Basis (Fin d) ℝ E := (Pi.basisFun ℝ (Fin d)).map e.symm
  have hbasis : b.map eL.toLinearEquiv = Pi.basisFun ℝ (Fin d) := by ext k; simp [b, eL]
  change Measure.map eL b.addHaar = volume
  rw [Module.Basis.map_addHaar b eL, hbasis, Module.Basis.addHaar_def,
    Module.Basis.parallelepiped_basisFun, MeasureTheory.addHaarMeasure_eq_volume_pi]

/-- For any nonempty finite index type $\iota$, the intrinsic relative volume of the standard
simplex equals $((|\iota| - 1)!)^{-1}$. -/
theorem relVolume_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    relVolume (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) =
      ((Nat.factorial (Fintype.card ι - 1) : ℕ) : ℝ)⁻¹ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let Δ : Set (ι → ℝ) := Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)
  set d := Fintype.card ι - 1
  let eFin : {i : ι // i ≠ i₀} ≃ Fin d := Fintype.equivFinOfCardEq (card_subtype_ne i₀)
  let e : vectorSpan ℝ Δ ≃ₗ[ℝ] (Fin d → ℝ) := stdSimplexDirEquiv ι i₀
  set b : Module.Basis (Fin d) ℝ (vectorSpan ℝ Δ) := (Pi.basisFun ℝ (Fin d)).map e.symm
  have hb : (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ Δ)) =
      {v : vectorSpan ℝ Δ | v.1 ∈ Set.range intCast} := by
    rw [closure_range_basis_eq_int_repr]; ext v
    have hrepr : ∀ k : Fin d, b.repr v k = e v k := fun k ↦ by
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]; rfl
    simp only [Set.mem_ofPred_eq, hrepr]
    refine ⟨fun hv ↦ ?_, fun ⟨z, hz⟩ k ↦ ⟨z (eFin.symm k).1, (congrFun hz _).symm⟩⟩
    choose m hm using hv
    rw [show v = e.symm (fun k ↦ (m k : ℝ)) from
      (e.symm_apply_apply v).symm.trans (congrArg e.symm (funext hm))]
    refine ⟨fun i ↦ if hi : i = i₀ then -∑ k : Fin d, m k else m (eFin ⟨i, hi⟩), funext fun i ↦ ?_⟩
    by_cases hi : i = i₀ <;> simp [e, stdSimplexDirEquiv, eFin, d, hi]
  have hx₀ : Pi.single i₀ (1 : ℝ) ∈ affineSpan ℝ Δ :=
    subset_affineSpan ℝ _ (single_mem_stdSimplex_range i₀)
  have : FiniteDimensional ℝ (vectorSpan ℝ Δ) := b.finiteDimensional_of_finite
  let eL := e.toContinuousLinearEquiv
  have hpre : {v : vectorSpan ℝ Δ | (Pi.single i₀ (1 : ℝ) + v.1) ∈ Δ} =
      eL ⁻¹' MeasureTheory.orthantSimplex d 1 := by
    ext v; rw [Set.mem_ofPred_eq, Set.mem_preimage, MeasureTheory.mem_orthantSimplex_iff]
    change ((Pi.single i₀ (1 : ℝ) : ι → ℝ) + v.1 ∈ Δ) ↔
      (∀ k : Fin d, 0 ≤ e v k) ∧ ∑ k : Fin d, e v k ≤ 1
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    have hsum_single : ∑ i : ι, (Pi.single i₀ (1 : ℝ) : ι → ℝ) i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    have hsum1 : ∑ i : ι, ((Pi.single i₀ (1 : ℝ) : ι → ℝ) + v.1) i = 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsum_single,
        mem_vectorSpan_stdSimplex_iff.mp v.2, add_zero]
    have hv_i0 : v.1 i₀ = -∑ k : Fin d, e v k := by
      have heq := congrArg (fun w : vectorSpan ℝ Δ ↦ w.1 i₀) (e.symm_apply_apply v)
      simpa [e, stdSimplexDirEquiv] using heq.symm
    refine ⟨fun ⟨hnn, _⟩ ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hk, hle⟩ ↦ ⟨fun i ↦ ?_, hsum1⟩⟩
    · simpa [Pi.single_eq_of_ne (eFin.symm k).2, e, stdSimplexDirEquiv, eFin] using
        hnn (eFin.symm k).1
    · have h0 := hnn i₀; simp only [Pi.add_apply, Pi.single_eq_same, hv_i0] at h0; linarith
    · by_cases hi : i = i₀
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same, hv_i0]; linarith
      · simpa [Pi.single_eq_of_ne hi, e, stdSimplexDirEquiv, eFin] using hk (eFin ⟨i, hi⟩)
  change relVolume Δ = _
  rw [relVolume_eq_of_mem_affineSpan hx₀ b hb, Measure.real, hpre,
    ← Measure.map_apply eL.continuous.measurable (MeasureTheory.measurableSet_orthantSimplex d 1),
    map_equiv_addHaar_eq_volume e, ← Measure.real,
    MeasureTheory.volume_real_orthantSimplex d zero_le_one, one_pow, one_div]

/-- For any nonempty finite index type $\iota$, the standard simplex has normalized volume $1$. -/
theorem relNormalizedVolume_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    relNormalizedVolume (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) = 1 := by
  rw [relNormalizedVolume_def, affineDim_stdSimplex, relVolume_stdSimplex]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Every subset $P$ of the standard simplex of affine dimension $|\iota| - 1$ shares the exact
same direction subspace as the standard simplex. -/
theorem vectorSpan_eq_of_subset_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] {P : Set (ι → ℝ)}
    (hsub : P ⊆ Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))
    (hdim : affineDim P = Fintype.card ι - 1) :
    vectorSpan ℝ P =
      vectorSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) :=
  Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub)
    (by rw [← affineDim_def, ← affineDim_def, hdim, affineDim_stdSimplex])

/-- Every nonempty subset $P$ of the standard simplex of affine dimension $|\iota| - 1$ shares the
exact same affine hull as the standard simplex. -/
theorem affineSpan_eq_of_subset_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] {P : Set (ι → ℝ)}
    (hPne : P.Nonempty)
    (hsub : P ⊆ Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))
    (hdim : affineDim P = Fintype.card ι - 1) :
    affineSpan ℝ P =
      affineSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hPne
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (by rw [direction_affineSpan, direction_affineSpan,
      vectorSpan_eq_of_subset_stdSimplex hsub hdim])
    ⟨x₀, subset_affineSpan ℝ P hx₀⟩ (affineSpan_mono ℝ hsub)

/-- For any subset $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite and nonempty) of affine dimension
$|\iota| - 1$, its normalized volume equals `relVolume P` divided by the relative volume of the
standard simplex. -/
theorem relNormalizedVolume_eq_relVolume_div_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Set (ι → ℝ)} (hdim : affineDim P = Fintype.card ι - 1) :
    relNormalizedVolume P =
      relVolume P /
        relVolume (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) := by
  rw [relNormalizedVolume_def, hdim, relVolume_stdSimplex, div_inv_eq_mul, mul_comm]

/-- For any nonempty subset $P$ of the standard simplex of affine dimension $|\iota| - 1$, any Haar
measure $\mu$ on the direction subspace of the standard simplex, and any basepoint $x_0$ in its
affine hull, `relNormalizedVolume P` equals the $\mu$-measure ratio of the translates of $P$ and the
standard simplex. -/
theorem relNormalizedVolume_eq_addHaar_div_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Set (ι → ℝ)} (hPne : P.Nonempty)
    (hsub : P ⊆ Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))
    (hdim : affineDim P = Fintype.card ι - 1)
    (μ : Measure (vectorSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))))
    [μ.IsAddHaarMeasure] {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ affineSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :
    relNormalizedVolume P =
      μ.real {v | x₀ + v.1 ∈ P} /
        μ.real {v | x₀ + v.1 ∈
          Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)} := by
  obtain ⟨bS, hbS⟩ := (isNonemptyRationalPolytope_stdSimplex ι).hasIntLatticeBasis
  have : SecondCountableTopology
      (vectorSpan ℝ (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))) :=
    bS.equivFunL.toHomeomorph.secondCountableTopology
  have hV := vectorSpan_eq_of_subset_stdSimplex hsub hdim
  have hx₀P : x₀ ∈ affineSpan ℝ P := by rwa [affineSpan_eq_of_subset_stdSimplex hPne hsub hdim]
  let eV := LinearEquiv.ofEq _ _ hV
  set bP := bS.map eV.symm
  have hbP : (AddSubgroup.closure (Set.range bP) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast} := by
    rw [closure_range_basis_eq_int_repr]; have hbS' := hbS
    rw [closure_range_basis_eq_int_repr] at hbS'; ext v
    have hrepr : ∀ k, bP.repr v k = bS.repr (eV v) k := fun k ↦ by
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    simp only [Set.mem_ofPred_eq, hrepr]
    exact Set.ext_iff.mp hbS' (eV v)
  have hrelP : relVolume P = bS.addHaar.real {v | x₀ + v.1 ∈ P} := by
    rw [relVolume_eq_of_mem_affineSpan hx₀P bP hbP]
    let eVL := eV.toContinuousLinearEquiv
    have hmap : Measure.map eVL bP.addHaar = bS.addHaar := by
      have hbmap : bP.map eVL.toLinearEquiv = bS := by ext k i; rfl
      rw [Module.Basis.map_addHaar bP eVL, hbmap]
    rw [Measure.real, Measure.real, ← hmap]
    exact congrArg ENNReal.toReal
      (MeasurableEquiv.map_apply eVL.toHomeomorph.toMeasurableEquiv {v | x₀ + v.1 ∈ P}).symm
  have hrelS := relVolume_eq_of_mem_affineSpan hx₀ bS hbS
  let c := μ.addHaarScalarFactor bS.addHaar
  have hc_pos : 0 < (c : ℝ) :=
    NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ bS.addHaar)
  have hμ_eq : μ = c • bS.addHaar := Measure.isAddLeftInvariant_eq_smul μ bS.addHaar
  have hsmul : ∀ A, (c • bS.addHaar).real A = (c : ℝ) * bS.addHaar.real A := fun _ ↦ by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [relNormalizedVolume_eq_relVolume_div_stdSimplex hdim, hrelP, hrelS, hμ_eq, hsmul, hsmul,
    mul_div_mul_left _ _ hc_pos.ne']

end StdSimplex

/-! ### 4. Concrete volume and affine-index evaluations -/

section Witnesses

/-- For any nonempty finite index type $\iota$, the standard simplex has affine index $1$. -/
theorem affineIndex_stdSimplex (ι : Type*) [Finite ι] [Nonempty ι] :
    affineIndex (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcast : intCast (Pi.single i₀ (1 : ℤ)) = Pi.single i₀ (1 : ℝ) := by
    funext j; by_cases h : j = i₀ <;> simp [h]
  exact affineIndex_eq_one_of_int_mem (z := Pi.single i₀ 1)
    (hcast.symm ▸ single_mem_stdSimplex_range i₀)

/-- The half-shifted vertical rational segment $\{1/2\} \times [0, 1] \subseteq \mathbb{R}^2$,
whose affine hull misses $\mathbb{Z}^2$ and has affine index $2$. -/
def halfShiftSegment : Set (Fin 2 → ℝ) :=
  convexHull ℝ (ratVecCast '' ({![(1 / 2 : ℚ), 0], ![(1 / 2 : ℚ), 1]} : Set (Fin 2 → ℚ)))

/-- Definitional characterization of `LatticePolytope.halfShiftSegment`. -/
theorem halfShiftSegment_def :
    halfShiftSegment =
      convexHull ℝ (ratVecCast '' ({![(1 / 2 : ℚ), 0], ![(1 / 2 : ℚ), 1]} : Set (Fin 2 → ℚ))) :=
  (rfl)

/-- `LatticePolytope.halfShiftSegment` is a rational polytope. -/
theorem isNonemptyRationalPolytope_halfShiftSegment : IsNonemptyRationalPolytope halfShiftSegment :=
  ⟨{![(1 / 2 : ℚ), 0], ![(1 / 2 : ℚ), 1]}, by simp, by rw [halfShiftSegment_def]; simp⟩

/-- Coordinate characterization of `LatticePolytope.halfShiftSegment`:
$x \in \mathrm{halfShiftSegment} \iff x_0 = 1 / 2 \land 0 \le x_1 \le 1$. -/
@[simp, grind =]
theorem mem_halfShiftSegment_iff {x : Fin 2 → ℝ} :
    x ∈ halfShiftSegment ↔ x 0 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  have himg : ratVecCast '' ({![(1 / 2 : ℚ), 0], ![(1 / 2 : ℚ), 1]} : Set (Fin 2 → ℚ)) =
      {![(1 / 2 : ℝ), 0], ![(1 / 2 : ℝ), 1]} := by
    ext y; simp only [Set.image_insert_eq, Set.image_singleton]
    rw [show ratVecCast ![(1 / 2 : ℚ), 0] = ![(1 / 2 : ℝ), 0] by
      funext i; fin_cases i <;> norm_num [ratVecCast],
      show ratVecCast ![(1 / 2 : ℚ), 1] = ![(1 / 2 : ℝ), 1] by
      funext i; fin_cases i <;> norm_num [ratVecCast]]
  rw [halfShiftSegment_def, himg, convexHull_pair, segment_eq_image ℝ]
  refine ⟨?_, fun ⟨hx0, hlo, hhi⟩ ↦ ⟨x 1, ⟨hlo, hhi⟩, funext fun i ↦ ?_⟩⟩
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨by simp; ring, by simpa using h0, by simpa using h1⟩
  · fin_cases i <;> simp [hx0]; ring

private lemma mem_vectorSpan_halfShiftSegment_iff {v : Fin 2 → ℝ} :
    v ∈ vectorSpan ℝ halfShiftSegment ↔ v 0 = 0 := by
  let p₀ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]; let p₁ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1]
  have hp₀ : p₀ ∈ halfShiftSegment := by simp [p₀]
  have hp₁ : p₁ ∈ halfShiftSegment := by simp [p₁]
  refine ⟨fun hv ↦ ?_, fun hv0 ↦ ?_⟩
  · let K : Submodule ℝ (Fin 2 → ℝ) :=
      { carrier := {w : Fin 2 → ℝ | w 0 = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by change c * a 0 = 0; rw [ha, mul_zero] }
    have hle : vectorSpan ℝ halfShiftSegment ≤ K := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mem_halfShiftSegment_iff] at hx hy; change x 0 - y 0 = 0; rw [hx.1, hy.1, sub_self]
    exact hle hv
  · rw [show v = v 1 • (p₁ - p₀) by funext i; fin_cases i <;> simp [p₀, p₁, hv0]]
    exact (vectorSpan ℝ halfShiftSegment).smul_mem (v 1) (vsub_mem_vectorSpan ℝ hp₁ hp₀)

private lemma mem_affineSpan_halfShiftSegment_iff {x : Fin 2 → ℝ} :
    x ∈ affineSpan ℝ halfShiftSegment ↔ x 0 = 1 / 2 := by
  have hp₀ : ![(1 / 2 : ℝ), 0] ∈ affineSpan ℝ halfShiftSegment := subset_affineSpan ℝ _ (by simp)
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, direction_affineSpan, vsub_eq_sub,
    mem_vectorSpan_halfShiftSegment_iff]
  simp [sub_eq_zero]

private def halfShiftDirEquiv : vectorSpan ℝ halfShiftSegment ≃ₗ[ℝ] (Fin 1 → ℝ) where
  toFun v _ := v.1 1
  invFun u := ⟨![0, u 0], by rw [mem_vectorSpan_halfShiftSegment_iff]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <| funext fun i ↦ by
    fin_cases i
    · exact (mem_vectorSpan_halfShiftSegment_iff.mp v.2).symm
    · rfl
  right_inv u := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- `LatticePolytope.halfShiftSegment` has affine dimension $1$. -/
theorem affineDim_halfShiftSegment : affineDim halfShiftSegment = 1 := by
  rw [affineDim_def, LinearEquiv.finrank_eq halfShiftDirEquiv, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- `LatticePolytope.halfShiftSegment` has affine index $2$. -/
theorem affineIndex_halfShiftSegment : affineIndex halfShiftSegment = 2 := by
  have hP := isNonemptyRationalPolytope_halfShiftSegment
  have hdvd2 : affineIndex halfShiftSegment ∣ 2 := by
    rw [← hP.smul_affineSpan_inter_intCast_nonempty_iff 2]
    refine ⟨intCast ![1, 0], ⟨![(1 / 2 : ℝ), 0], ?_, ?_⟩, ![1, 0], rfl⟩
    · rw [SetLike.mem_coe, mem_affineSpan_halfShiftSegment_iff]; rfl
    · funext i; fin_cases i <;> norm_num [intCast_apply]
  have hndvd1 : ¬ affineIndex halfShiftSegment ∣ 1 := by
    rw [← hP.smul_affineSpan_inter_intCast_nonempty_iff 1]
    rintro ⟨_, ⟨x, hx, rfl⟩, z, hz⟩
    rw [SetLike.mem_coe, mem_affineSpan_halfShiftSegment_iff] at hx
    have h0 := congrFun hz 0
    simp only [intCast_apply, Nat.cast_one, one_smul, hx] at h0
    have h2z : 2 * z 0 = 1 := by
      exact_mod_cast (show ((2 * z 0 : ℤ) : ℝ) = 1 by push_cast; linarith)
    omega
  have := Nat.le_of_dvd (by decide) hdvd2; have := hP.affineIndex_pos
  have : affineIndex halfShiftSegment ≠ 1 := fun h ↦ hndvd1 (h ▸ dvd_rfl)
  omega

/-- `LatticePolytope.halfShiftSegment` has intrinsic relative volume $1$. -/
theorem relVolume_halfShiftSegment : relVolume halfShiftSegment = 1 := by
  set b : Module.Basis (Fin 1) ℝ (vectorSpan ℝ halfShiftSegment) :=
    (Pi.basisFun ℝ (Fin 1)).map halfShiftDirEquiv.symm
  have hb : (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ halfShiftSegment)) =
      {v : vectorSpan ℝ halfShiftSegment | v.1 ∈ Set.range intCast} := by
    rw [closure_range_basis_eq_int_repr]; ext v
    have hrepr : b.repr v 0 = v.1 1 := by simp [b, halfShiftDirEquiv]
    refine ⟨fun hv ↦ ?_, fun ⟨z, hz⟩ i ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hv 0; rw [hrepr] at hk
      refine ⟨![0, k], funext fun i ↦ ?_⟩
      fin_cases i
      · simpa [intCast_apply] using (mem_vectorSpan_halfShiftSegment_iff.mp v.2).symm
      · simpa [intCast_apply] using hk.symm
    · rw [Subsingleton.elim i 0, hrepr]; exact ⟨z 1, (congrFun hz 1).symm⟩
  have hx₀ : ![(1 / 2 : ℝ), 0] ∈ affineSpan ℝ halfShiftSegment := by
    rw [mem_affineSpan_halfShiftSegment_iff]; rfl
  have : FiniteDimensional ℝ (vectorSpan ℝ halfShiftSegment) := b.finiteDimensional_of_finite
  let eL := halfShiftDirEquiv.toContinuousLinearEquiv
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  have hpre : {v : vectorSpan ℝ halfShiftSegment | ![(1 / 2 : ℝ), 0] + v.1 ∈ halfShiftSegment} =
      eL ⁻¹' S := by
    ext v; have hv0 : v.1 0 = 0 := mem_vectorSpan_halfShiftSegment_iff.mp v.2
    change ![(1 / 2 : ℝ), 0] + v.1 ∈ halfShiftSegment ↔ halfShiftDirEquiv v ∈ S
    rw [mem_halfShiftSegment_iff]
    simp [S, halfShiftDirEquiv, hv0, Pi.le_def]
  rw [relVolume_eq_of_mem_affineSpan hx₀ b hb, Measure.real, hpre,
    ← Measure.map_apply eL.continuous.measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    map_equiv_addHaar_eq_volume halfShiftDirEquiv, volume_pi_pi, Fin.prod_univ_one,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]

/-- `LatticePolytope.halfShiftSegment` has normalized volume $1$. -/
theorem relNormalizedVolume_halfShiftSegment : relNormalizedVolume halfShiftSegment = 1 := by
  rw [relNormalizedVolume_def, affineDim_halfShiftSegment, relVolume_halfShiftSegment]; norm_num

end Witnesses

end LatticePolytope
