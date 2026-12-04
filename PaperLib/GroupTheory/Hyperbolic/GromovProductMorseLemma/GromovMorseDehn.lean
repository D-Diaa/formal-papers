module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Geometry.Metric.MorseStability
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.GroupTheory.Monoid.Rewriting.DehnAlgorithm
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.Graph.Stallings.Basic
import TauCeti.Combinatorics.Graph.Stallings.Basis
import TauCeti.Combinatorics.Graph.Stallings.Complete
import TauCeti.Combinatorics.Graph.Stallings.Coset.Basic
import TauCeti.Combinatorics.Graph.Stallings.Coset.FiniteIndex
import TauCeti.Combinatorics.Graph.Stallings.Folded
import TauCeti.GroupTheory.FreeGroup.Rank
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Gromov Four-Point Hyperbolicity, Morse Stability, Dehn Presentations & Free-Group Trees

Self-contained development on `Mathlib`, `TauCeti`, and canonical `PaperLib` carriers under
standard Lean axioms:

1. Quantitative equivalence between Gromov four-point hyperbolicity, tripod thinness, and Rips
   slimness on geodesic spaces (`gromovFourPoint_to_thinAndRips`, `ripsHyperbolic_to_thinAndGromov`,
   `gromovFourPoint_ripsThinTriangle_tfae`, `gromovFourPoint_ripsThinTriangle_equiv`).
2. Two-sided Hausdorff neighborhood stability (`WithinHausdorffDist`,
   `morseLemma_quasiGeodesic_hausdorffNeighborhood`, `morse_quasiGeodesic_hausdorffDist_le`),
   full `(L, C)`-quasi-isometry invariance on geodesic spaces
   (`quasiIsometry_isGromovHyperbolic_iff`), positive compact-interval witness
   (`withinHausdorffDist_Icc_witness`), and the Euclidean plane counterexample
   (`morse_euclideanFinTwo_counterexample`).
3. Dehn presentations (`IsDehnPresentation` over compiling `PaperLib.FreeMonoid.IsDehnRelatorSet`),
   `ℕ∞`-valued combinatorial relator area and Dehn function (`enatRelatorArea`, `relatorArea`,
   `enatDehnFunction`, `dehnFunction`), non-empty `ℤ / 2ℤ` Dehn presentation witness
   (`zmodTwo_dehnPresentation_witness`), linear isoperimetric area and decidable word problem
   (`dehnPresentation_linearIsoperimetric_wordProb`), and Gromov's Dehn presentation theorem
   (`ripsHyperbolic_cayley_exists_dehnPresentation_and_linearIsoperimetric`).
4. Zero-hyperbolic combinatorial trees and the rank-two free-group Schreier witness
   (`isTree_isRipsHyperbolicWith_zero`, `isTree_isGromovHyperbolicWith_zero`,
   `freeGroupFinTwoCayley_isTree`, `freeGroupTree_zeroHyperbolic_schreier_witness`).
-/

public section

namespace GroupTheory.RAAGSchreierMorse

open Filter Set
open TauCeti (IsGeodesicSegment IsGeodesicSpace)
open scoped Pointwise

/-! ### 1. Quantitative Equivalence of Gromov Four-Point Hyperbolicity & Rips Thin Triangles -/

/-- Four-point distance-sum characterization of `Metric.IsGromovHyperbolicWith`. -/
theorem gromovFourPoint_iff_deltaHyperbolic {X : Type*} [PseudoMetricSpace X] {δ : ℝ} :
    Metric.IsGromovHyperbolicWith δ X ↔ 0 ≤ δ ∧ ∀ x y z w : X,
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ :=
  Metric.isGromovHyperbolicWith_iff_four_point

/-- Quantitative forward implication: Gromov `δ`-hyperbolicity implies tripod `(4 * δ)`-thinness
and Rips `(4 * δ)`-slimness. -/
theorem gromovFourPoint_to_thinAndRips {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : Metric.IsGromovHyperbolicWith δ X) :
    Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsRipsHyperbolic X (4 * δ) :=
  have hthin : Metric.IsThinHyperbolic X (4 * δ) := Metric.IsDeltaHyperbolic.isThinHyperbolic hX
  ⟨hthin, hthin.isRipsHyperbolic⟩

/-- Quantitative backward implication on geodesic spaces: Rips `δ`-hyperbolicity implies tripod
`(4 * δ)`-thinness and Gromov `(4 * δ)`-hyperbolicity. -/
theorem ripsHyperbolic_to_thinAndGromov {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ : ℝ} (hX : Metric.IsRipsHyperbolic X δ) :
    Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsGromovHyperbolicWith (4 * δ) X :=
  ⟨hX.isThinHyperbolic, hX.isDeltaHyperbolic⟩

/-- Four-way `List.TFAE` equivalence between Gromov hyperbolicity, the four-point inequality,
tripod thinness, and Rips slimness on geodesic spaces. -/
theorem gromovFourPoint_ripsThinTriangle_tfae (X : Type*) [PseudoMetricSpace X]
    [IsGeodesicSpace X] : List.TFAE [
      Metric.IsGromovHyperbolic X,
      ∃ δ : ℝ, 0 ≤ δ ∧ ∀ x y z w : X,
        dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ,
      ∃ δ : ℝ, Metric.IsThinHyperbolic X δ,
      ∃ δ : ℝ, Metric.IsRipsHyperbolic X δ ] := by
  have ht := Metric.gromovHyperbolic_tfae X
  have h12 : Metric.IsGromovHyperbolic X ↔ ∃ δ : ℝ, 0 ≤ δ ∧ ∀ x y z w : X,
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ :=
    (Metric.isGromovHyperbolic_iff X).trans
      (exists_congr fun _ ↦ Metric.isGromovHyperbolicWith_iff_four_point)
  have h1s : Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolicSpace X :=
    (Metric.isGromovHyperbolic_iff X).trans (Metric.isGromovHyperbolicSpace_iff X).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h1s.trans (ht.out 1 2)
  tfae_have 3 ↔ 4 := ht.out 2 3
  tfae_finish

/-- **Quantitative Equivalence of Gromov Four-Point Hyperbolicity & Rips Thin Triangles**. -/
theorem gromovFourPoint_ripsThinTriangle_equiv (X : Type*) [PseudoMetricSpace X]
    [IsGeodesicSpace X] :
    (Metric.IsGromovHyperbolic X ↔ ∃ δ : ℝ, Metric.IsRipsHyperbolic X δ) ∧
      (∀ δ : ℝ, Metric.IsGromovHyperbolicWith δ X →
        Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsRipsHyperbolic X (4 * δ)) ∧
      (∀ δ : ℝ, Metric.IsRipsHyperbolic X δ →
        Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsGromovHyperbolicWith (4 * δ) X) :=
  ⟨(gromovFourPoint_ripsThinTriangle_tfae X).out 1 4,
    fun _ hX ↦ gromovFourPoint_to_thinAndRips hX,
    fun _ hX ↦ ripsHyperbolic_to_thinAndGromov hX⟩

/-! ### 2. Morse Stability Lemma, Hausdorff Distance & Quasi-Isometry Invariance -/

/-- Two sets `A, B ⊆ X` lie within two-sided closed Hausdorff neighborhood distance `R`. -/
def WithinHausdorffDist {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A B : Set X) : Prop :=
  0 ≤ R ∧ (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ R) ∧ (∀ b ∈ B, ∃ a ∈ A, dist b a ≤ R)

/-- Characterization of `WithinHausdorffDist`. -/
@[simp, grind =] theorem withinHausdorffDist_iff {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {A B : Set X} : WithinHausdorffDist R A B ↔
      0 ≤ R ∧ (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ R) ∧ (∀ b ∈ B, ∃ a ∈ A, dist b a ≤ R) :=
  Iff.rfl

/-- Unfolding of `WithinHausdorffDist`. -/
theorem withinHausdorffDist_def {X : Type*} [PseudoMetricSpace X] (R : ℝ) (A B : Set X) :
    WithinHausdorffDist R A B = (0 ≤ R ∧ (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ R) ∧
      (∀ b ∈ B, ∃ a ∈ A, dist b a ≤ R)) :=
  propext withinHausdorffDist_iff

/-- Nonnegativity of `WithinHausdorffDist`. -/
theorem WithinHausdorffDist.nonneg {X : Type*} [PseudoMetricSpace X] {R : ℝ} {A B : Set X}
    (h : WithinHausdorffDist R A B) : 0 ≤ R := h.1

/-- Symmetry of `WithinHausdorffDist`. -/
theorem WithinHausdorffDist.symm {X : Type*} [PseudoMetricSpace X] {R : ℝ} {A B : Set X}
    (h : WithinHausdorffDist R A B) : WithinHausdorffDist R B A := ⟨h.1, h.2.2, h.2.1⟩

/-- Monotonicity of `WithinHausdorffDist`. -/
theorem WithinHausdorffDist.mono {X : Type*} [PseudoMetricSpace X] {R R' : ℝ} {A B : Set X}
    (h : WithinHausdorffDist R A B) (hRR' : R ≤ R') : WithinHausdorffDist R' A B :=
  ⟨h.1.trans hRR', fun a ha ↦ let ⟨b, hb, hd⟩ := h.2.1 a ha; ⟨b, hb, hd.trans hRR'⟩,
    fun b hb ↦ let ⟨a, ha, hd⟩ := h.2.2 b hb; ⟨a, ha, hd.trans hRR'⟩⟩

/-- `WithinHausdorffDist R A B` bounds `Metric.hausdorffEDist A B` by `ENNReal.ofReal R`. -/
theorem WithinHausdorffDist.hausdorffEDist_le {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {A B : Set X} (h : WithinHausdorffDist R A B) :
    Metric.hausdorffEDist A B ≤ ENNReal.ofReal R :=
  Metric.hausdorffEDist_le_of_mem_edist
    (fun a ha ↦ let ⟨b, hb, d⟩ := h.2.1 a ha; ⟨b, hb, edist_dist a b ▸ ENNReal.ofReal_le_ofReal d⟩)
    (fun b hb ↦ let ⟨a, ha, d⟩ := h.2.2 b hb; ⟨a, ha, edist_dist b a ▸ ENNReal.ofReal_le_ofReal d⟩)

/-- `WithinHausdorffDist R A B` implies `Metric.hausdorffDist A B ≤ R`. -/
theorem WithinHausdorffDist.hausdorffDist_le {X : Type*} [PseudoMetricSpace X] {R : ℝ}
    {A B : Set X} (h : WithinHausdorffDist R A B) : Metric.hausdorffDist A B ≤ R :=
  Metric.hausdorffDist_le_of_mem_dist h.1 h.2.1 h.2.2

/-- **Morse Stability Lemma**: in any Gromov `δ`-hyperbolic pseudometric space, every
`(K, C)`-quasi-geodesic `q` on `[a, b]` and every geodesic segment `γ` joining `q a` to `q b`
lie within two-sided Hausdorff distance `R(δ, K, C)`. -/
theorem morseLemma_quasiGeodesic_hausdorffNeighborhood {X : Type*} [PseudoMetricSpace X]
    {δ K C : ℝ} (hX : Metric.IsGromovHyperbolicWith δ X) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a b : ℝ) (q γ : ℝ → X),
      Metric.IsQuasiGeodesic K C q a b → IsGeodesicSegment γ (q a) (q b) →
      WithinHausdorffDist R (q '' Icc a b) (γ '' Icc 0 1) := by
  obtain ⟨H, hH, hmorse⟩ := hX.morse_stability_continuous hK hC
  refine ⟨H, hH, fun a b q γ hq hγ ↦ ?_⟩
  obtain ⟨hγ_to_q, hq_to_γ⟩ := hmorse a b q γ hq hγ
  refine ⟨hH, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hdist⟩ := hq_to_γ s hs
    exact ⟨γ t, ⟨t, ht, rfl⟩, hdist⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hdist⟩ := hγ_to_q t ht
    exact ⟨q s, ⟨s, hs, rfl⟩, hdist⟩

/-- Corollary of Morse stability in terms of Mathlib's `Metric.hausdorffDist`. -/
theorem morse_quasiGeodesic_hausdorffDist_le {X : Type*} [PseudoMetricSpace X]
    {δ K C : ℝ} (hX : Metric.IsGromovHyperbolicWith δ X) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a b : ℝ) (q γ : ℝ → X),
      Metric.IsQuasiGeodesic K C q a b → IsGeodesicSegment γ (q a) (q b) →
      Metric.hausdorffDist (q '' Icc a b) (γ '' Icc 0 1) ≤ R :=
  let ⟨R, hR, hm⟩ := morseLemma_quasiGeodesic_hausdorffNeighborhood hX hK hC
  ⟨R, hR, fun a b q γ hq hγ ↦ (hm a b q γ hq hγ).hausdorffDist_le⟩

private lemma isRoughlyGeodesic_of_isGeodesicSpace {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] : Metric.IsRoughlyGeodesic X := by
  refine ⟨1, zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  let d : ℝ := dist x y
  let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ N := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    simp only [N, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [dist_nonneg (x := x) (y := y)]) (Nat.ceil_lt_add_one dist_nonneg).le
  refine ⟨N, fun i ↦ γ ((i : ℝ) / N), by simp [hγ.source],
    by dsimp only; rw [div_self hN_pos.ne', hγ.target], fun i j hij hjN ↦ ?_⟩
  have hi : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hij.trans hjN)⟩
  have hj : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
  have hij_nn : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hij_le : (j : ℝ) - i ≤ N := by
    linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hdist : dist (γ ((i : ℝ) / N)) (γ ((j : ℝ) / N)) = ((j : ℝ) - i) / N * d := by
    rw [hγ.dist_eq _ hi _ hj, ← sub_div, abs_div, abs_sub_comm, abs_of_nonneg hij_nn,
      abs_of_pos hN_pos]
  rw [hdist, show (j : ℝ) - i - ((j : ℝ) - i) / N * d = (((j : ℝ) - i) / N) * (N - d) by
      field_simp [hN_pos.ne'],
    abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (sub_nonneg.mpr hd_le_N))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hd_le_N)
    ((div_le_one hN_pos).mpr hij_le)).trans (by linarith)

/-- Quasi-isometry invariance of Gromov hyperbolicity on geodesic spaces. -/
theorem quasiIsometry_isGromovHyperbolic_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsGeodesicSpace X] [IsGeodesicSpace Y]
    (hXY : Metric.IsQuasiIsometric X Y) :
    Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolic Y :=
  let _ : Metric.IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace
  let _ : Metric.IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace
  hXY.isGromovHyperbolic_iff

/-- Quasi-isometry invariance along an explicit `(L, C)`-quasi-isometry `f : X → Y`. -/
theorem quasiIsometry_map_isGromovHyperbolic_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsGeodesicSpace X] [IsGeodesicSpace Y] {L C : ℝ} {f : X → Y}
    (hf : Metric.IsQuasiIsometry L C f) :
    Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolic Y :=
  quasiIsometry_isGromovHyperbolic_iff hf.isQuasiIsometric

/-- Sharp Euclidean plane counterexample: `ℝ²` is neither Gromov hyperbolic nor Rips
`δ`-hyperbolic, and Morse stability fails for every deviation radius `H`. -/
theorem morse_euclideanFinTwo_counterexample :
    ¬ Metric.IsGromovHyperbolic (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ δ : ℝ, ¬ Metric.IsRipsHyperbolic (EuclideanSpace ℝ (Fin 2)) δ) ∧
      ∀ H : ℝ, ∃ (a b : ℝ) (q γ : ℝ → EuclideanSpace ℝ (Fin 2)),
        Metric.IsQuasiGeodesic 2 0 q a b ∧ IsGeodesicSegment γ (q a) (q b) ∧
          ¬ WithinHausdorffDist H (q '' Icc a b) (γ '' Icc 0 1) := by
  refine ⟨Metric.not_isGromovHyperbolic_euclideanSpace_fin_two,
    Metric.not_isRipsHyperbolic_euclidean_fin_two, fun H ↦ ?_⟩
  obtain ⟨b, q, γ, hq, _, hγ, s, hs, hdist⟩ :=
    Metric.not_morse_stability_euclideanSpace_fin_two H
  refine ⟨0, b, q, γ, hq, hγ, fun hW ↦ ?_⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hle⟩ := hW.2.1 (q s) ⟨s, hs, rfl⟩
  exact (hdist t ht).not_ge hle

/-- Concrete non-degenerate positive and sharpness witness for `WithinHausdorffDist` on distinct
compact intervals `[0, 2]` and `[1, 3]` in `ℝ`. -/
theorem withinHausdorffDist_Icc_witness :
    (Icc (0 : ℝ) 2).Nonempty ∧ (Icc (1 : ℝ) 3).Nonempty ∧
      Icc (0 : ℝ) 2 ≠ Icc (1 : ℝ) 3 ∧
      WithinHausdorffDist 1 (Icc (0 : ℝ) 2) (Icc (1 : ℝ) 3) ∧
      ¬ WithinHausdorffDist (1 / 2) (Icc (0 : ℝ) 2) (Icc (1 : ℝ) 3) ∧
      Metric.hausdorffDist (Icc (0 : ℝ) 2) (Icc (1 : ℝ) 3) ≤ 1 := by
  have hW : WithinHausdorffDist 1 (Icc (0 : ℝ) 2) (Icc (1 : ℝ) 3) := by
    refine ⟨by norm_num, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · refine ⟨max 1 a, ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ha.2])⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [max_le (by linarith [ha.1] : (1 : ℝ) ≤ a + 1) (by linarith : a ≤ a + 1)],
        by linarith [le_max_right (1 : ℝ) a]⟩
    · refine ⟨min 2 b, ⟨le_min (by norm_num) (by linarith [hb.1]), min_le_left _ _⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [min_le_right (2 : ℝ) b],
        by linarith [le_min (by linarith [hb.2] : b - 1 ≤ 2) (by linarith : b - 1 ≤ b)]⟩
  refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, ?_, hW, ?_,
    hW.hausdorffDist_le⟩
  · intro h
    have h0 : (0 : ℝ) ∈ Icc (1 : ℝ) 3 := h ▸ ⟨by norm_num, by norm_num⟩
    linarith [h0.1]
  · intro hhalf
    obtain ⟨b, hb, hd⟩ := hhalf.2.1 0 ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hb.1])] at hd
    linarith [hb.1]

/-! ### 3. Dehn Presentations, Linear Isoperimetric Area & Gromov's Theorem -/

open FreeGroup (mk toWord reduce invRev mk_toWord mul_mk inv_mk one_eq_mk mk_eq_of mk_eq_inv_of)
open SimpleGraph (Walk mulCayley mulCayley_adj)

/-- Signed conjugates of relators in `R ⊆ FreeGroup α`. -/
def signedConjugateRelators {α : Type*} (R : Set (FreeGroup α)) : Set (FreeGroup α) :=
  { x | ∃ r ∈ R, ∃ g : FreeGroup α, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹ }

/-- Unfolding of `signedConjugateRelators`. -/
theorem signedConjugateRelators_def {α : Type*} (R : Set (FreeGroup α)) :
    signedConjugateRelators R =
      { x | ∃ r ∈ R, ∃ g : FreeGroup α, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹ } := by
  unfold signedConjugateRelators; rfl

/-- Characterization of `signedConjugateRelators`. -/
@[simp, grind =] theorem mem_signedConjugateRelators_iff {α : Type*} {R : Set (FreeGroup α)}
    {x : FreeGroup α} : x ∈ signedConjugateRelators R ↔
      ∃ r ∈ R, ∃ g : FreeGroup α, x = g * r * g⁻¹ ∨ x = g * r⁻¹ * g⁻¹ := Iff.rfl

private lemma signedConjugateRelators_subset_normalClosure {α : Type*} {R : Set (FreeGroup α)} :
    signedConjugateRelators R ⊆ (Subgroup.normalClosure R : Set (FreeGroup α)) := by
  rintro x ⟨r, hr, g, rfl | rfl⟩ <;>
    exact (inferInstance : (Subgroup.normalClosure R).Normal).conj_mem _ (by first
      | exact Subgroup.subset_normalClosure hr
      | exact (Subgroup.normalClosure R).inv_mem (Subgroup.subset_normalClosure hr)) g

private lemma exists_list_signedConjugateRelators_of_mem_normalClosure {α : Type*}
    {R : Set (FreeGroup α)} {w : FreeGroup α} (hw : w ∈ Subgroup.normalClosure R) :
    ∃ L : List (FreeGroup α), (∀ x ∈ L, x ∈ signedConjugateRelators R) ∧ L.prod = w := by
  have : (Subgroup.closure (signedConjugateRelators R)).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, h, rfl | rfl⟩
      · exact Subgroup.subset_closure ⟨r, hr, g * h, Or.inl (by group)⟩
      · exact Subgroup.subset_closure ⟨r, hr, g * h, Or.inr (by group)⟩
    | one => simp
    | mul a b _ _ iha ihb =>
      rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
      exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ iha
  have hw' : w ∈ Subgroup.closure (signedConjugateRelators R) :=
    (Subgroup.normalClosure_le_normal (N := Subgroup.closure (signedConjugateRelators R))
      fun r hr ↦ Subgroup.subset_closure ⟨r, hr, 1, Or.inl (by simp)⟩) hw
  clear hw
  induction hw' using Subgroup.closure_induction with
  | mem y hy => exact ⟨[y], fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hy, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨La, hLa, hpa⟩ := iha; obtain ⟨Lb, hLb, hpb⟩ := ihb
    exact ⟨La ++ Lb, fun x hx ↦ (List.mem_append.mp hx).elim (hLa x) (hLb x),
      by rw [List.prod_append, hpa, hpb]⟩
  | inv a _ iha =>
    obtain ⟨La, hLa, hpa⟩ := iha
    refine ⟨(La.map Inv.inv).reverse, fun x hx ↦ ?_, by rw [← List.prod_inv_reverse, hpa]⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    rcases hLa y hy with ⟨r, hr, g, rfl | rfl⟩
    · exact ⟨r, hr, g, Or.inr (by group)⟩
    · exact ⟨r, hr, g, Or.inl (by group)⟩

/-- Extended combinatorial relator area of `w : FreeGroup α` relative to `R`. -/
noncomputable def enatRelatorArea {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) : ℕ∞ :=
  ⨅ (L : List (FreeGroup α)) (_ : (∀ x ∈ L, x ∈ signedConjugateRelators R) ∧ L.prod = w),
    (L.length : ℕ∞)

/-- Unfolding of `enatRelatorArea`. -/
theorem enatRelatorArea_def {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) :
    enatRelatorArea R w =
      ⨅ (L : List (FreeGroup α)) (_ : (∀ x ∈ L, x ∈ signedConjugateRelators R) ∧ L.prod = w),
        (L.length : ℕ∞) := by unfold enatRelatorArea; rfl

/-- Combinatorial relator area of `w : FreeGroup α` relative to `R`. -/
noncomputable def relatorArea {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) : ℕ :=
  (enatRelatorArea R w).toNat

/-- Unfolding of `relatorArea`. -/
theorem relatorArea_def {α : Type*} (R : Set (FreeGroup α)) (w : FreeGroup α) :
    relatorArea R w = (enatRelatorArea R w).toNat := by unfold relatorArea; rfl

private lemma coe_relatorArea_eq_enatRelatorArea {α : Type*} {R : Set (FreeGroup α)}
    {w : FreeGroup α} (hw : w ∈ Subgroup.normalClosure R) :
    (relatorArea R w : ℕ∞) = enatRelatorArea R w := by
  obtain ⟨L, hL, hprod⟩ := exists_list_signedConjugateRelators_of_mem_normalClosure hw
  have hlt : enatRelatorArea R w < ⊤ :=
    (iInf₂_le L ⟨hL, hprod⟩).trans_lt (ENat.natCast_lt_top L.length)
  exact ENat.natCast_toNat hlt.ne

/-- Any factorization `L` with `L.prod = w` bounds `relatorArea R w ≤ L.length`. -/
theorem relatorArea_le_of_list {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    {L : List (FreeGroup α)} (hL : ∀ x ∈ L, x ∈ signedConjugateRelators R) (hw : L.prod = w) :
    relatorArea R w ≤ L.length := ENat.toNat_le_of_le_natCast (iInf₂_le L ⟨hL, hw⟩)

/-- `relatorArea R 1 = 0`. -/
@[simp] theorem relatorArea_one {α : Type*} (R : Set (FreeGroup α)) : relatorArea R 1 = 0 :=
  Nat.eq_zero_of_le_zero (relatorArea_le_of_list (L := []) (fun _ h ↦ nomatch h) rfl)

/-- A relator set `R` satisfies a linear isoperimetric inequality with constant `C`. -/
def HasLinearIsoperimetricIneq {α : Type*} [DecidableEq α] (R : Set (FreeGroup α)) (C : ℕ) :
    Prop := ∀ w ∈ Subgroup.normalClosure R, relatorArea R w ≤ C * w.toWord.length

/-- Characterization of `HasLinearIsoperimetricIneq`. -/
@[simp, grind =] theorem hasLinearIsoperimetricIneq_iff {α : Type*} [DecidableEq α]
    {R : Set (FreeGroup α)} {C : ℕ} : HasLinearIsoperimetricIneq R C ↔
      ∀ w ∈ Subgroup.normalClosure R, relatorArea R w ≤ C * w.toWord.length := Iff.rfl

/-- Unfolding of `HasLinearIsoperimetricIneq`. -/
theorem hasLinearIsoperimetricIneq_def {α : Type*} [DecidableEq α] (R : Set (FreeGroup α))
    (C : ℕ) : HasLinearIsoperimetricIneq R C =
      (∀ w ∈ Subgroup.normalClosure R, relatorArea R w ≤ C * w.toWord.length) :=
  propext hasLinearIsoperimetricIneq_iff

/-- Monotonicity of `HasLinearIsoperimetricIneq` in `C`. -/
theorem HasLinearIsoperimetricIneq.mono {α : Type*} [DecidableEq α] {R : Set (FreeGroup α)}
    {C C' : ℕ} (h : HasLinearIsoperimetricIneq R C) (hCC' : C ≤ C') :
    HasLinearIsoperimetricIneq R C' := fun w hw ↦ (h w hw).trans (Nat.mul_le_mul_right _ hCC')

/-- Extended `ℕ∞`-valued Dehn function of a finite relator list `R`. -/
noncomputable def enatDehnFunction {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) (n : ℕ) :
    ℕ∞ :=
  ⨆ (w : FreeGroup α) (_ : w ∈ Subgroup.normalClosure (R.toFinset : Set (FreeGroup α)))
    (_ : w.toWord.length ≤ n), enatRelatorArea (R.toFinset : Set (FreeGroup α)) w

/-- Unfolding of `enatDehnFunction`. -/
theorem enatDehnFunction_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) (n : ℕ) :
    enatDehnFunction R n =
      ⨆ (w : FreeGroup α) (_ : w ∈ Subgroup.normalClosure (R.toFinset : Set (FreeGroup α)))
        (_ : w.toWord.length ≤ n), enatRelatorArea (R.toFinset : Set (FreeGroup α)) w := by
  unfold enatDehnFunction; rfl

/-- Dehn function `δ_R(n)` of a finite relator list `R` as `(enatDehnFunction R n).toNat`. -/
noncomputable def dehnFunction {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) (n : ℕ) : ℕ :=
  (enatDehnFunction R n).toNat

/-- Unfolding of `dehnFunction`. -/
theorem dehnFunction_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) (n : ℕ) :
    dehnFunction R n = (enatDehnFunction R n).toNat := by unfold dehnFunction; rfl

/-- Upper bound on `enatDehnFunction R n` from a linear isoperimetric inequality. -/
theorem enatDehnFunction_le_of_linear {α : Type*} [DecidableEq α] {R : List (FreeGroup α)} {C : ℕ}
    (h : HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup α)) C) (n : ℕ) :
    enatDehnFunction R n ≤ ((C * n : ℕ) : ℕ∞) := by
  refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun hlen ↦ ?_
  rw [← coe_relatorArea_eq_enatRelatorArea hw]
  exact_mod_cast (h w hw).trans (Nat.mul_le_mul_left C hlen)

/-- Upper bound on `dehnFunction R n` from a linear isoperimetric inequality. -/
theorem dehnFunction_le_of_linear {α : Type*} [DecidableEq α] {R : List (FreeGroup α)} {C : ℕ}
    (h : HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup α)) C) (n : ℕ) :
    dehnFunction R n ≤ C * n :=
  ENat.toNat_le_of_le_natCast (enatDehnFunction_le_of_linear h n)

/-- Signed monoid words of reduced cyclic rotations of `r` and `r⁻¹` for `r ∈ R`. -/
def dehnRelatorWords {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    Set (FreeMonoid (α × Bool)) :=
  { w | ∃ r ∈ R, ∃ (s : Bool) (d : ℕ), d < r.toWord.length ∧
    w = FreeMonoid.ofList (reduce ((if s then r else r⁻¹).toWord.drop d ++
      (if s then r else r⁻¹).toWord.take d)) }

/-- Unfolding of `dehnRelatorWords`. -/
theorem dehnRelatorWords_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    dehnRelatorWords R =
      { w | ∃ r ∈ R, ∃ (s : Bool) (d : ℕ), d < r.toWord.length ∧
        w = FreeMonoid.ofList (reduce ((if s then r else r⁻¹).toWord.drop d ++
          (if s then r else r⁻¹).toWord.take d)) } := by unfold dehnRelatorWords; rfl

/-- Membership characterization for `dehnRelatorWords`. -/
@[simp, grind =] theorem mem_dehnRelatorWords_iff {α : Type*} [DecidableEq α]
    {R : List (FreeGroup α)} {w : FreeMonoid (α × Bool)} :
    w ∈ dehnRelatorWords R ↔
      ∃ r ∈ R, ∃ (s : Bool) (d : ℕ), d < r.toWord.length ∧
        w = FreeMonoid.ofList (reduce ((if s then r else r⁻¹).toWord.drop d ++
          (if s then r else r⁻¹).toWord.take d)) := Iff.rfl

private def dehnRelatorWordList {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    List (List (α × Bool)) :=
  R.flatMap fun r ↦ [true, false].flatMap fun s ↦ let w := (if s then r else r⁻¹).toWord
    (List.range r.toWord.length).map fun d ↦ reduce (w.drop d ++ w.take d)

private lemma mem_dehnRelatorWordList_iff {α : Type*} [DecidableEq α] {R : List (FreeGroup α)}
    {L : List (α × Bool)} :
    L ∈ dehnRelatorWordList R ↔ FreeMonoid.ofList L ∈ dehnRelatorWords R := by
  simp only [dehnRelatorWordList, mem_dehnRelatorWords_iff, List.mem_flatMap, List.mem_cons,
    List.mem_nil_iff, or_false, List.mem_map, List.mem_range]
  refine ⟨fun ⟨r, hr, s, _, d, hd, h⟩ ↦ ⟨r, hr, s, d, hd, congrArg FreeMonoid.ofList h.symm⟩,
    fun ⟨r, hr, s, d, hd, h⟩ ↦ ⟨r, hr, s, by cases s <;> simp, d, hd, ?_⟩⟩
  exact (congrArg FreeMonoid.toList h).symm

/-- A finite relator list `R` is a Dehn presentation (`PaperLib.FreeMonoid.IsDehnRelatorSet` with
respect to `dehnRelatorWords R`). -/
def IsDehnPresentation {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) : Prop :=
  PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α)) (dehnRelatorWords R)

/-- Characterization of `IsDehnPresentation`. -/
@[simp, grind =] theorem isDehnPresentation_iff {α : Type*} [DecidableEq α]
    {R : List (FreeGroup α)} : IsDehnPresentation R ↔
      PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α))
        (dehnRelatorWords R) :=
  Iff.rfl

/-- Unfolding of `IsDehnPresentation`. -/
theorem isDehnPresentation_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    IsDehnPresentation R =
      PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α))
        (dehnRelatorWords R) :=
  propext isDehnPresentation_iff

/-- The empty relator list is a Dehn presentation (representing the free group). -/
theorem dehnPresentation_nil {α : Type*} [DecidableEq α] :
    IsDehnPresentation ([] : List (FreeGroup α)) := by
  have h1 : (([] : List (FreeGroup α)).toFinset : Set (FreeGroup α)) = ∅ := by simp
  have h2 : dehnRelatorWords ([] : List (FreeGroup α)) = ∅ := by ext w; simp
  rw [isDehnPresentation_iff, h1, h2]
  exact PaperLib.FreeMonoid.isDehnRelatorSet_empty α

private lemma toWord_mk_length_le {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    (mk L).toWord.length ≤ L.length := by simpa [FreeGroup.norm] using FreeGroup.norm_mk_le

private lemma dehn_eq_one_of_length_zero {α : Type*} [DecidableEq α] {R : List (FreeGroup α)}
    (hR : IsDehnPresentation R) {w : FreeGroup α} (hw : w.toWord.length ≤ 0)
    (h1 : PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) w = 1) : w = 1 := by
  by_contra hne
  have hred : PaperLib.FreeMonoid.IsRewriteIrreducible (PaperLib.FreeMonoid.freeGroupCancelRel α)
      (FreeMonoid.ofList w.toWord) :=
    PaperLib.FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff.mpr FreeGroup.isReduced_toWord
  have hm_ne : FreeMonoid.ofList w.toWord ≠ 1 := fun h ↦
    hne (by simpa [PaperLib.FreeMonoid.toFreeGroup_ofList,
      mk_toWord] using congrArg PaperLib.FreeMonoid.toFreeGroup h)
  have hm1 : PresentedGroup.mk (R.toFinset : Set (FreeGroup α))
      (PaperLib.FreeMonoid.toFreeGroup (FreeMonoid.ofList w.toWord)) = 1 := by
    simpa [PaperLib.FreeMonoid.toFreeGroup_ofList, mk_toWord] using h1
  obtain ⟨p, u, q, _, hwm, _, hlt⟩ := hR.exists_shortening hred hm_ne hm1
  have hlen := congrArg (fun m : FreeMonoid (α × Bool) ↦ m.toList.length) hwm
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  omega

private lemma dehn_step_eq_mul_conj {α : Type*} [DecidableEq α] {R : List (FreeGroup α)}
    {p u q v : List (α × Bool)}
    (hc : FreeMonoid.ofList u * PaperLib.FreeMonoid.wordInv (FreeMonoid.ofList v) ∈
      dehnRelatorWords R) :
    let x := mk p * mk (u ++ invRev v) * (mk p)⁻¹
    x ∈ signedConjugateRelators (R.toFinset : Set (FreeGroup α)) ∧ x * mk (p ++ v ++ q) =
      mk (p ++ u ++ q) := by
  refine ⟨?_, by simp only [← mul_mk, ← inv_mk]; group⟩
  rcases hc with ⟨r, hr, s, d, _, heq⟩
  have hfg : mk (u ++ invRev v) =
      PaperLib.FreeMonoid.toFreeGroup
        (FreeMonoid.ofList u * PaperLib.FreeMonoid.wordInv (FreeMonoid.ofList v)) := by
    rw [PaperLib.FreeMonoid.wordInv_ofList, ← FreeMonoid.ofList_append,
      PaperLib.FreeMonoid.toFreeGroup_ofList]
  rw [hfg, heq, PaperLib.FreeMonoid.toFreeGroup_ofList, reduce.self, ← mul_mk]
  set t := mk ((if s then r else r⁻¹).toWord.take d)
  rw [eq_inv_mul_of_mul_eq (by rw [mul_mk, List.take_append_drop, mk_toWord] :
    t * mk ((if s then r else r⁻¹).toWord.drop d) = if s then r else r⁻¹)]
  exact ⟨r, List.mem_toFinset.mpr hr, mk p * t⁻¹, by cases s <;> simp [mul_assoc]⟩

private lemma dehn_step_presented_iff {α : Type*} [DecidableEq α] {R : List (FreeGroup α)}
    {w : FreeGroup α} {p u q v : List (α × Bool)} (hp : w.toWord = p ++ u ++ q)
    (hc : FreeMonoid.ofList u * PaperLib.FreeMonoid.wordInv (FreeMonoid.ofList v) ∈
      dehnRelatorWords R) :
    PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) w = 1 ↔
      PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) (mk (p ++ v ++ q)) = 1 := by
  obtain ⟨hx_mem, hx_eq⟩ := dehn_step_eq_mul_conj (p := p) (q := q) hc
  have hweq : mk p * mk (u ++ invRev v) * (mk p)⁻¹ * mk (p ++ v ++ q) = w := by
    rw [hx_eq, ← hp, mk_toWord]
  rw [← hweq, map_mul, PresentedGroup.mk_eq_one_iff.mpr
    (signedConjugateRelators_subset_normalClosure hx_mem), one_mul]

private def dehnDecidesOneAux {α : Type*} [Fintype α] [DecidableEq α] {R : List (FreeGroup α)}
    (hR : IsDehnPresentation R) : ∀ (n : ℕ) (w : FreeGroup α), w.toWord.length ≤ n →
      Decidable (PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) w = 1)
  | 0, w, hn => if hw : w = 1 then isTrue (by rw [hw, map_one])
      else isFalse fun h1 ↦ hw (dehn_eq_one_of_length_zero hR hn h1)
  | n + 1, w, hn => if hw : w = 1 then isTrue (by rw [hw, map_one]) else
      let _ (i j : Fin (w.toWord.length + 1)) (k : Fin (j.1 - i.1)) (v : Fin k.1 → α × Bool) :=
        dehnDecidesOneAux hR n (mk (w.toWord.take i.1 ++ List.ofFn v ++ w.toWord.drop j.1)) <| by
          have := k.2; have := Nat.lt_succ_iff.mp j.2
          have := toWord_mk_length_le (w.toWord.take i.1 ++ List.ofFn v ++ w.toWord.drop j.1)
          simp only [List.length_append, List.length_take, List.length_ofFn,
            List.length_drop] at *; omega
      decidable_of_iff (∃ (i j : Fin (w.toWord.length + 1)) (k : Fin (j.1 - i.1))
          (v : Fin k.1 → α × Bool), ((w.toWord.drop i.1).take (j.1 - i.1) ++
            invRev (List.ofFn v)) ∈ dehnRelatorWordList R ∧ PresentedGroup.mk
            (R.toFinset : Set (FreeGroup α))
            (mk (w.toWord.take i.1 ++ List.ofFn v ++ w.toWord.drop j.1)) = 1)
        ⟨fun ⟨i, j, k, v, hc, hnext⟩ ↦ by
          have := Nat.lt_succ_iff.mp j.2; have hi_j : i.1 < j.1 := by have := k.2; omega
          have h1 := List.take_append_drop i.1 (w.toWord.take j.1)
          rw [List.take_take, min_eq_left hi_j.le, List.drop_take] at h1
          have hc' := mem_dehnRelatorWordList_iff.mp hc
          rw [FreeMonoid.ofList_append, ← PaperLib.FreeMonoid.wordInv_ofList] at hc'
          exact (dehn_step_presented_iff (by rw [h1, List.take_append_drop]) hc').mpr hnext,
        fun h1 ↦ by
          have hred : PaperLib.FreeMonoid.IsRewriteIrreducible
              (PaperLib.FreeMonoid.freeGroupCancelRel α) (FreeMonoid.ofList w.toWord) :=
            PaperLib.FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff.mpr
              FreeGroup.isReduced_toWord
          have hm_ne : FreeMonoid.ofList w.toWord ≠ 1 := fun h ↦
            hw (by simpa [PaperLib.FreeMonoid.toFreeGroup_ofList, mk_toWord] using
              congrArg PaperLib.FreeMonoid.toFreeGroup h)
          have hm1 : PresentedGroup.mk (R.toFinset : Set (FreeGroup α))
              (PaperLib.FreeMonoid.toFreeGroup (FreeMonoid.ofList w.toWord)) = 1 := by
            simpa [PaperLib.FreeMonoid.toFreeGroup_ofList, mk_toWord] using h1
          obtain ⟨p, u, q, v, hwm, hc, hv⟩ := hR.exists_shortening hred hm_ne hm1
          have hpw : w.toWord = p.toList ++ u.toList ++ q.toList := by
            have := congrArg FreeMonoid.toList hwm
            simpa [FreeMonoid.toList_mul, List.append_assoc] using this
          have := congrArg List.length hpw; simp only [List.length_append] at this
          have hc_list : u.toList ++ invRev v.toList ∈ dehnRelatorWordList R := by
            rw [mem_dehnRelatorWordList_iff, FreeMonoid.ofList_append,
              ← PaperLib.FreeMonoid.wordInv_ofList]
            simpa [FreeMonoid.ofList_toList] using hc
          have hc' : FreeMonoid.ofList u.toList *
              PaperLib.FreeMonoid.wordInv (FreeMonoid.ofList v.toList) ∈
              dehnRelatorWords R := by
            simpa [FreeMonoid.ofList_toList] using hc
          exact ⟨⟨p.toList.length, by omega⟩, ⟨p.toList.length + u.toList.length, by omega⟩,
            ⟨v.toList.length, by simp; omega⟩, fun r ↦ v.toList[r.1],
            by simpa [hpw, List.append_assoc] using hc_list,
            by simpa [hpw, List.append_assoc] using (dehn_step_presented_iff hpw hc').mp h1⟩⟩

/-- Computable decidability of equality in `PresentedGroup R.toFinset`. -/
def dehnPresentationDecidableEq {α : Type*} [Fintype α] [DecidableEq α]
    {R : List (FreeGroup α)} (hR : IsDehnPresentation R) :
    DecidableEq (PresentedGroup (R.toFinset : Set (FreeGroup α))) := fun x y ↦
  Quotient.recOnSubsingleton₂ x y fun a b ↦
    let _ := dehnDecidesOneAux hR (a⁻¹ * b).toWord.length (a⁻¹ * b) le_rfl
    decidable_of_iff (PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) (a⁻¹ * b) = 1)
      (by rw [map_mul, map_inv, inv_mul_eq_one]; rfl)

private lemma dehn_exists_list_of_mem_normalClosure {α : Type*} [DecidableEq α]
    {R : List (FreeGroup α)} (hR : IsDehnPresentation R) :
    ∀ (n : ℕ) (w : FreeGroup α), w.toWord.length ≤ n →
      PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) w = 1 → ∃ L : List (FreeGroup α),
        (∀ x ∈ L, x ∈ signedConjugateRelators (R.toFinset : Set (FreeGroup α))) ∧
          L.prod = w ∧ L.length ≤ w.toWord.length
  | 0, w, hn, hw => (dehn_eq_one_of_length_zero hR hn hw) ▸ ⟨[], by simp, rfl, Nat.zero_le _⟩
  | n + 1, w, hn, hw => by
    by_cases hw1 : w = 1; · exact hw1 ▸ ⟨[], by simp, rfl, Nat.zero_le _⟩
    have hred : PaperLib.FreeMonoid.IsRewriteIrreducible
        (PaperLib.FreeMonoid.freeGroupCancelRel α) (FreeMonoid.ofList w.toWord) :=
      PaperLib.FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff.mpr FreeGroup.isReduced_toWord
    have hm_ne : FreeMonoid.ofList w.toWord ≠ 1 := fun h ↦
      hw1 (by simpa [PaperLib.FreeMonoid.toFreeGroup_ofList,
        mk_toWord] using congrArg PaperLib.FreeMonoid.toFreeGroup h)
    have hm1 : PresentedGroup.mk (R.toFinset : Set (FreeGroup α))
        (PaperLib.FreeMonoid.toFreeGroup (FreeMonoid.ofList w.toWord)) = 1 := by
      simpa [PaperLib.FreeMonoid.toFreeGroup_ofList, mk_toWord] using hw
    obtain ⟨p, u, q, v, hwm, hc, hv⟩ := hR.exists_shortening hred hm_ne hm1
    have hpw : w.toWord = p.toList ++ u.toList ++ q.toList := by
      have := congrArg FreeMonoid.toList hwm
      simpa [FreeMonoid.toList_mul, List.append_assoc] using this
    have hc' : FreeMonoid.ofList u.toList *
        PaperLib.FreeMonoid.wordInv (FreeMonoid.ofList v.toList) ∈
        dehnRelatorWords R := by
      simpa [FreeMonoid.ofList_toList] using hc
    have := congrArg List.length hpw; have := toWord_mk_length_le (p.toList ++ v.toList ++ q.toList)
    simp only [List.length_append] at *
    obtain ⟨L', hL'm, hL'p, hL'l⟩ := dehn_exists_list_of_mem_normalClosure hR n
      (mk (p.toList ++ v.toList ++ q.toList)) (by omega) ((dehn_step_presented_iff hpw hc').mp hw)
    obtain ⟨hx_mem, hx_eq⟩ := dehn_step_eq_mul_conj (p := p.toList) (q := q.toList) hc'
    have hweq : mk p.toList * mk (u.toList ++ invRev v.toList) * (mk p.toList)⁻¹ *
        mk (p.toList ++ v.toList ++ q.toList) = w := by
      rw [hx_eq, ← hpw, mk_toWord]
    exact ⟨_ :: L', fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx_mem) (hL'm y),
      by rw [List.prod_cons, hL'p, hweq], by simp; omega⟩

/-- **Dehn presentations imply linear isoperimetric area (`C = 1`), `δ_R(n) ≤ n`, and
decidable word problem**. -/
theorem dehnPresentation_linearIsoperimetric_wordProb {α : Type*} [Finite α] [DecidableEq α]
    {R : List (FreeGroup α)} (hR : IsDehnPresentation R) :
    HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup α)) 1 ∧
      (∀ n : ℕ, dehnFunction R n ≤ n) ∧
      Nonempty (DecidableEq (PresentedGroup (R.toFinset : Set (FreeGroup α)))) := by
  let _ := Fintype.ofFinite α
  have hiso : HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup α)) 1 := fun w hw ↦ by
    obtain ⟨L, hL, hprod, hlen⟩ := dehn_exists_list_of_mem_normalClosure hR w.toWord.length w
      le_rfl (PresentedGroup.mk_eq_one_iff.mpr hw)
    simpa [one_mul] using (relatorArea_le_of_list hL hprod).trans hlen
  exact ⟨hiso, fun n ↦ by simpa [one_mul] using dehnFunction_le_of_linear hiso n,
    ⟨dehnPresentationDecidableEq hR⟩⟩

/-- Concrete non-empty relator Dehn presentation witness for `ℤ / 2ℤ`:
`R = [FreeGroup.of () ^ 2]` is a non-empty Dehn presentation with linear isoperimetric constant
`1`, combinatorial relator area `1` on `FreeGroup.of () ^ 2`, `1 ≤ dehnFunction R 2`, and
nontrivial presented group. -/
theorem zmodTwo_dehnPresentation_witness :
    let R : List (FreeGroup Unit) := [FreeGroup.of () ^ 2]
    R ≠ [] ∧ IsDehnPresentation R ∧
      HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup Unit)) 1 ∧
      relatorArea (R.toFinset : Set (FreeGroup Unit)) (FreeGroup.of () ^ 2) = 1 ∧
      1 ≤ dehnFunction R 2 ∧
      Nontrivial (PresentedGroup (R.toFinset : Set (FreeGroup Unit))) := by
  let R : List (FreeGroup Unit) := [FreeGroup.of () ^ 2]
  have hR_set : (R.toFinset : Set (FreeGroup Unit)) = PaperLib.FreeMonoid.unitSqRelators := by
    ext r; simp [R, PaperLib.FreeMonoid.mem_unitSqRelators_iff]
  have hsq_word : (FreeGroup.of () ^ 2 : FreeGroup Unit).toWord = [((), true), ((), true)] := by
    have : FreeGroup.of () ^ 2 = mk [((), true), ((), true)] := by
      rw [sq, show [((), true), ((), true)] = [((), true)] ++ [((), true)] from rfl,
        ← mul_mk, mk_eq_of]
    rw [this, FreeGroup.toWord_mk]; rfl
  have hsq_inv_word :
      ((FreeGroup.of () ^ 2 : FreeGroup Unit)⁻¹).toWord = [((), false), ((), false)] := by
    have : (FreeGroup.of () ^ 2 : FreeGroup Unit)⁻¹ = mk [((), false), ((), false)] := by
      rw [sq, mul_inv_rev,
        show [((), false), ((), false)] = [((), false)] ++ [((), false)] from rfl,
        ← mul_mk, mk_eq_inv_of]
    rw [this, FreeGroup.toWord_mk]; rfl
  have hwords : dehnRelatorWords R = PaperLib.FreeMonoid.symmSqDehnWords := by
    ext w
    simp only [mem_dehnRelatorWords_iff, PaperLib.FreeMonoid.mem_symmSqDehnWords_iff, R,
      List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨s, d, hd, rfl⟩
      rw [hsq_word] at hd
      have hd2 : d = 0 ∨ d = 1 := by simp at hd; omega
      cases s
      · rcases hd2 with rfl | rfl <;>
          exact Or.inr (FreeMonoid.ext (by simp [reduce, sq]; rfl))
      · rcases hd2 with rfl | rfl <;>
          exact Or.inl (FreeMonoid.ext (by simp [reduce, sq]))
    · rintro (rfl | rfl)
      · exact ⟨true, 0, by simp [hsq_word], FreeMonoid.ext (by simp [reduce, sq])⟩
      · exact ⟨false, 0, by simp [hsq_word], FreeMonoid.ext (by simp [reduce, sq]; rfl)⟩
  have hD : IsDehnPresentation R := by
    rw [isDehnPresentation_iff, hR_set, hwords]
    exact PaperLib.FreeMonoid.isDehnRelatorSet_symmSqDehnWords
  have hiso := (dehnPresentation_linearIsoperimetric_wordProb hD).1
  have hmem : FreeGroup.of () ^ 2 ∈ (R.toFinset : Set (FreeGroup Unit)) := by simp [R]
  have hle1 : relatorArea (R.toFinset : Set (FreeGroup Unit)) (FreeGroup.of () ^ 2) ≤ 1 :=
    relatorArea_le_of_list (L := [FreeGroup.of () ^ 2])
      (fun x hx ↦ by
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨FreeGroup.of () ^ 2, hmem, 1, Or.inl (by simp)⟩) (by simp)
  have hge1_enat : (1 : ℕ∞) ≤ enatRelatorArea (R.toFinset : Set (FreeGroup Unit))
      (FreeGroup.of () ^ 2) := by
    refine le_iInf fun L ↦ le_iInf fun ⟨_, hprod⟩ ↦ ?_
    cases L with
    | nil =>
      exfalso
      have hlen2 : (FreeGroup.of () ^ 2 : FreeGroup Unit).toWord.length = 2 := by
        rw [hsq_word]; rfl
      rw [← hprod, List.prod_nil, FreeGroup.toWord_one] at hlen2
      simp at hlen2
    | cons _ _ => exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have harea : relatorArea (R.toFinset : Set (FreeGroup Unit)) (FreeGroup.of () ^ 2) = 1 := by
    have hnc : FreeGroup.of () ^ 2 ∈ Subgroup.normalClosure (R.toFinset : Set (FreeGroup Unit)) :=
      Subgroup.subset_normalClosure hmem
    have hge1 : 1 ≤ relatorArea (R.toFinset : Set (FreeGroup Unit)) (FreeGroup.of () ^ 2) := by
      rw [← coe_relatorArea_eq_enatRelatorArea hnc] at hge1_enat
      exact_mod_cast hge1_enat
    exact le_antisymm hle1 hge1
  have hdehn_ge : 1 ≤ dehnFunction R 2 := by
    have hnc : FreeGroup.of () ^ 2 ∈ Subgroup.normalClosure (R.toFinset : Set (FreeGroup Unit)) :=
      Subgroup.subset_normalClosure hmem
    have hlen2 : (FreeGroup.of () ^ 2 : FreeGroup Unit).toWord.length ≤ 2 := by
      rw [hsq_word]; decide
    have hle_e : enatRelatorArea (R.toFinset : Set (FreeGroup Unit)) (FreeGroup.of () ^ 2) ≤
        enatDehnFunction R 2 :=
      le_iSup_of_le (FreeGroup.of () ^ 2) (le_iSup_of_le hnc (le_iSup_of_le hlen2 le_rfl))
    have hfin : enatDehnFunction R 2 ≠ ⊤ :=
      ((enatDehnFunction_le_of_linear hiso 2).trans_lt (ENat.natCast_lt_top _)).ne
    have hge_e : (1 : ℕ∞) ≤ (dehnFunction R 2 : ℕ∞) := by
      rw [dehnFunction_def, ENat.natCast_toNat hfin]
      exact hge1_enat.trans hle_e
    exact_mod_cast hge_e
  have hnt : Nontrivial (PresentedGroup (R.toFinset : Set (FreeGroup Unit))) := by
    rw [hR_set]
    exact PaperLib.FreeMonoid.nontrivial_presentedGroup_unitSqRelators
  exact ⟨by simp, hD, hiso, harea, hdehn_ge, hnt⟩

private lemma cayley_exists_list_of_walk {α G : Type*} [Group G] (φ : FreeGroup α →* G) :
    let S := (φ '' Set.range FreeGroup.of ∪ (φ '' Set.range FreeGroup.of)⁻¹) \ {1}
    ∀ {u v : G} (p : (mulCayley S).Walk u v),
      ∃ L : List (α × Bool), L.length = p.length ∧ φ (mk L) = u⁻¹ * v := by
  intro S u v p
  induction p with
  | nil => exact ⟨[], rfl, by simp [← one_eq_mk]⟩
  | @cons u x v hadj _ ih =>
    obtain ⟨L, hL, hq⟩ := ih
    suffices ∃ c : α × Bool, φ (mk [c]) = u⁻¹ * x from let ⟨c, hc⟩ := this
      ⟨c :: L, by simp [hL], by rw [← List.singleton_append, ← mul_mk, map_mul, hc, hq]; group⟩
    rcases (mulCayley_adj S u x).mp hadj |>.2 with
        ⟨⟨_, ⟨a, rfl⟩, h⟩ | ⟨_, ⟨a, rfl⟩, h⟩, _⟩ | ⟨⟨_, ⟨a, rfl⟩, h⟩ | ⟨_, ⟨a, rfl⟩, h⟩, _⟩ <;>
      [exact ⟨(a, true), by rw [mk_eq_of, h]⟩;
       exact ⟨(a, false), by rw [mk_eq_inv_of, map_inv, h, inv_inv]⟩;
       exact ⟨(a, false), by rw [mk_eq_inv_of, map_inv, h]; group⟩;
       exact ⟨(a, true), by rw [mk_eq_of, h]; group⟩]

private def cayleyWalkOfList {α G : Type*} [Group G] (φ : FreeGroup α →* G) :
    ∀ (u : G) (L : List (α × Bool)), (∀ c ∈ L, φ (mk [c]) ≠ 1) → (mulCayley
      ((φ '' Set.range FreeGroup.of ∪ (φ '' Set.range FreeGroup.of)⁻¹) \ {1})).Walk u
        (u * φ (mk L))
  | u, [], _ => Walk.nil.copy rfl (by simp [← one_eq_mk])
  | u, c :: L, hL => (Walk.cons (by
        rw [mulCayley_adj, inv_mul_cancel_left]
        refine ⟨fun e ↦ hL c (by simp) (by simpa using congrArg (u⁻¹ * ·) e.symm),
          Or.inl ⟨?_, hL c (by simp)⟩⟩
        rcases c with ⟨a, b⟩; cases b
        · exact Or.inr ⟨FreeGroup.of a, ⟨a, rfl⟩, by rw [mk_eq_inv_of, map_inv, inv_inv]⟩
        · exact Or.inl ⟨FreeGroup.of a, ⟨a, rfl⟩, by rw [mk_eq_of]⟩)
      (cayleyWalkOfList φ (u * φ (mk [c])) L fun d hd ↦ hL d (by simp [hd]))).copy rfl
      (by rw [show c :: L = [c] ++ L from rfl, ← mul_mk, map_mul, mul_assoc])

private lemma cayleyWalkOfList_length {α G : Type*} [Group G] (φ : FreeGroup α →* G)
    (u : G) (L : List (α × Bool)) (hL : ∀ c ∈ L, φ (mk [c]) ≠ 1) :
    (cayleyWalkOfList φ u L hL).length = L.length := by
  induction L generalizing u <;> simp [cayleyWalkOfList, *]

private lemma cayleyWalkOfList_getVert {α G : Type*} [Group G] (φ : FreeGroup α →* G)
    (u : G) (L : List (α × Bool)) (hL : ∀ c ∈ L, φ (mk [c]) ≠ 1) (i : ℕ) :
    (cayleyWalkOfList φ u L hL).getVert i = u * φ (mk (L.take i)) := by
  induction L generalizing u i with
  | nil => simp [cayleyWalkOfList, ← one_eq_mk]
  | cons c L ih => cases i with
    | zero => simp [cayleyWalkOfList, ← one_eq_mk]
    | succ i =>
      simp only [cayleyWalkOfList, Walk.getVert_copy, Walk.getVert_cons_succ, ih,
        List.take_succ_cons]
      rw [show c :: L.take i = [c] ++ L.take i from rfl, ← mul_mk, map_mul, mul_assoc]

private lemma finite_freeGroup_length_le (α : Type*) [Finite α] [DecidableEq α] (N : ℕ) :
    ({ w : FreeGroup α | w.toWord.length ≤ N } : Set (FreeGroup α)).Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective (fun (w : { w : FreeGroup α // w.toWord.length ≤ N })
    (i : Fin N) ↦ w.1.toWord[i.1]?) fun w₁ w₂ heq ↦ Subtype.ext (FreeGroup.toWord_injective
    (List.ext_getElem? fun i ↦ if hi : i < N then congrFun heq ⟨i, hi⟩ else by
      have h1 : w₁.1.toWord.length ≤ N := w₁.2; have h2 : w₂.1.toWord.length ≤ N := w₂.2
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])))

private lemma peel_matching_ends {α G : Type*} [Group G] (φ : FreeGroup α →* G) :
    ∀ (n : ℕ) (p u q v : List (α × Bool)), v.length ≤ n →
      FreeGroup.IsReduced u → FreeGroup.IsReduced v →
      v.length < u.length → φ (mk u) = φ (mk v) →
      ∃ p' u' q' v' : List (α × Bool),
        p ++ u ++ q = p' ++ u' ++ q' ∧
        FreeGroup.IsReduced u' ∧ FreeGroup.IsReduced v' ∧
        u'.length ≤ u.length ∧ v'.length < u'.length ∧
        φ (mk u') = φ (mk v') ∧
        u'.head? ≠ v'.head? ∧ u'.getLast? ≠ v'.getLast?
  | 0, p, u, q, v, hvn, hu, hv, hlt, hφ => by
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hvn)
    have hune : u ≠ [] := List.ne_nil_of_length_pos (by simp at hlt; omega)
    exact ⟨p, u, q, [], rfl, hu, hv, le_rfl, hlt, hφ,
      by simp [List.head?_eq_some_head hune], by simp [List.getLast?_eq_some_getLast hune]⟩
  | n + 1, p, u, q, v, hvn, hu, hv, hlt, hφ => by
    by_cases hv0 : v = []
    · subst hv0
      have hune : u ≠ [] := List.ne_nil_of_length_pos (by simp at hlt; omega)
      exact ⟨p, u, q, [], rfl, hu, hv, le_rfl, hlt, hφ,
        by simp [List.head?_eq_some_head hune], by simp [List.getLast?_eq_some_getLast hune]⟩
    have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases hhead : u.head? = v.head?
    · obtain ⟨a, u₁, hu_eq⟩ := List.exists_cons_of_ne_nil hune
      obtain ⟨b, v₁, hv_eq⟩ := List.exists_cons_of_ne_nil hv0
      have hab : a = b := by simpa [hu_eq, hv_eq] using hhead
      subst hab
      have hu₁ : FreeGroup.IsReduced u₁ := hu.infix ⟨[a], [], by simp [hu_eq]⟩
      have hv₁ : FreeGroup.IsReduced v₁ := hv.infix ⟨[a], [], by simp [hv_eq]⟩
      have hφ₁ : φ (mk u₁) = φ (mk v₁) := by
        have h' := hφ
        rw [hu_eq, hv_eq, show a :: u₁ = [a] ++ u₁ from rfl,
          show a :: v₁ = [a] ++ v₁ from rfl, ← mul_mk, ← mul_mk, map_mul, map_mul] at h'
        exact mul_left_cancel h'
      have hlt₁ : v₁.length < u₁.length := by
        have hlu : u.length = u₁.length + 1 := by simp [hu_eq]
        have hlv : v.length = v₁.length + 1 := by simp [hv_eq]
        omega
      have hv₁n : v₁.length ≤ n := by
        have hlv : v.length = v₁.length + 1 := by simp [hv_eq]
        omega
      obtain ⟨p', u', q', v', happ, hu', hv', hul, hlt', hφ', hh', hl'⟩ :=
        peel_matching_ends φ n (p ++ [a]) u₁ q v₁ hv₁n hu₁ hv₁ hlt₁ hφ₁
      refine ⟨p', u', q', v', ?_, hu', hv', ?_, hlt', hφ', hh', hl'⟩
      · rw [← happ, hu_eq]; simp [List.append_assoc]
      · exact hul.trans (by simp [hu_eq])
    · by_cases hlast : u.getLast? = v.getLast?
      · let a := u.getLast hune
        let b := v.getLast hv0
        have hu_eq : u.dropLast ++ [a] = u := List.dropLast_append_getLast hune
        have hv_eq : v.dropLast ++ [b] = v := List.dropLast_append_getLast hv0
        have hab : a = b := by
          rw [List.getLast?_eq_some_getLast hune, List.getLast?_eq_some_getLast hv0] at hlast
          exact Option.some.inj hlast
        have hu₁ : FreeGroup.IsReduced u.dropLast := hu.infix ⟨[], [a], by simpa using hu_eq⟩
        have hv₁ : FreeGroup.IsReduced v.dropLast := hv.infix ⟨[], [b], by simpa using hv_eq⟩
        have hφ₁ : φ (mk u.dropLast) = φ (mk v.dropLast) := by
          have h' := hφ
          rw [← hu_eq, ← hv_eq, hab, ← mul_mk, ← mul_mk, map_mul, map_mul] at h'
          exact mul_right_cancel h'
        have hlt₁ : v.dropLast.length < u.dropLast.length := by
          have hlu := congrArg List.length hu_eq
          have hlv := congrArg List.length hv_eq
          simp only [List.length_append, List.length_singleton] at hlu hlv
          omega
        have hv₁n : v.dropLast.length ≤ n := by
          have hlv := congrArg List.length hv_eq
          simp only [List.length_append, List.length_singleton] at hlv
          omega
        obtain ⟨p', u', q', v', happ, hu', hv', hul, hlt', hφ', hh', hl'⟩ :=
          peel_matching_ends φ n p u.dropLast (a :: q) v.dropLast hv₁n hu₁ hv₁ hlt₁ hφ₁
        refine ⟨p', u', q', v', ?_, hu', hv', ?_, hlt', hφ', hh', hl'⟩
        · rw [← happ, ← hu_eq]; simp [List.append_assoc]
        · exact hul.trans (by simp [List.length_dropLast])
      · exact ⟨p, u, q, v, rfl, hu, hv, le_rfl, hlt, hφ, hhead, hlast⟩

private lemma isReduced_append_invRev_of_getLast_ne {α : Type*} {u v : List (α × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) (hlast : u.getLast? ≠ v.getLast?) :
    FreeGroup.IsReduced (u ++ invRev v) := by
  refine List.isChain_append.mpr ⟨hu, hv.invRev, fun x hx y hy hfst ↦ ?_⟩
  rw [invRev, List.head?_reverse, List.getLast?_map, Option.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  by_contra hbool
  rcases x with ⟨x1, x2⟩; rcases z with ⟨z1, z2⟩
  have h1 : x1 = z1 := hfst
  have h2 : x2 = z2 := by cases x2 <;> cases z2 <;> simp_all
  exact hlast (by rw [Option.mem_def.mp hx, Option.mem_def.mp hz, h1, h2])

/-- **Gromov's Dehn Presentation Theorem**: any finitely generated group with a `δ`-Rips
hyperbolic Cayley graph admits relators of length `≤ 8 * δ + 3` forming a Dehn presentation with
linear isoperimetric inequality (`C = 1`), `δ_R(n) ≤ n`, and decidable equality. -/
theorem ripsHyperbolic_cayley_exists_dehnPresentation_and_linearIsoperimetric
    {α : Type*} [Finite α] [DecidableEq α] {G : Type*} [Group G]
    (φ : FreeGroup α →* G) (hφ : Function.Surjective φ) {δ : ℕ}
    (hΓ : SimpleGraph.IsRipsHyperbolicWith δ (mulCayley
      ((φ '' Set.range FreeGroup.of ∪ (φ '' Set.range FreeGroup.of)⁻¹) \ {1}))) :
    ∃ R : List (FreeGroup α), (∀ r ∈ R, r.toWord.length ≤ 8 * δ + 3) ∧
      Subgroup.normalClosure (R.toFinset : Set (FreeGroup α)) = φ.ker ∧ IsDehnPresentation R ∧
      HasLinearIsoperimetricIneq (R.toFinset : Set (FreeGroup α)) 1 ∧
      (∀ n : ℕ, dehnFunction R n ≤ n) ∧ Nonempty (DecidableEq G) := by
  classical
  let _ := Fintype.ofFinite α
  let Γ := mulCayley ((φ '' Set.range FreeGroup.of ∪ (φ '' Set.range FreeGroup.of)⁻¹) \ {1})
  change Γ.IsRipsHyperbolicWith δ at hΓ
  let R : List (FreeGroup α) := ((finite_freeGroup_length_le α (8 * δ + 3)).subset
    (Set.inter_subset_right : (φ.ker : Set (FreeGroup α)) ∩ _ ⊆ _)).toFinset.toList
  have hR_mem r : r ∈ R ↔ r ∈ φ.ker ∧ r.toWord.length ≤ 8 * δ + 3 := by simp [R]
  have hshort w (hw : φ w = 1) (hne : w ≠ 1) : ∃ p u q v : List (α × Bool),
      w.toWord = p ++ u ++ q ∧ 1 ≤ u.length ∧ u.length ≤ 4 * δ + 2 ∧ v.length < u.length ∧
      φ (mk u) = φ (mk v) := by
    by_cases htriv : ∃ c ∈ w.toWord, φ (mk [c]) = 1
    · obtain ⟨c, hc, hc1⟩ := htriv; obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
      exact ⟨p, [c], q, [], by simpa [List.append_assoc] using hpq, by simp, by simp, by simp,
        by simpa [← one_eq_mk] using hc1⟩
    push Not at htriv; let p' : Γ.Walk 1 1 :=
      (cayleyWalkOfList φ 1 w.toWord htriv).copy rfl (by rw [mk_toWord, hw, mul_one])
    let gv := p'.getVert
    have hp'_len : p'.length = w.toWord.length := by simp [p', cayleyWalkOfList_length]
    have hp'_gv i : gv i = φ (mk (w.toWord.take i)) := by simp [gv, p', cayleyWalkOfList_getVert]
    by_cases hn : w.toWord.length ≤ 4 * δ + 2
    · have hwnil := List.length_pos_of_ne_nil fun h ↦ hne (FreeGroup.toWord_eq_nil_iff.mp h)
      exact ⟨[], w.toWord, [], [], by simp, hwnil, hn, hwnil,
        by rw [mk_toWord, hw, ← one_eq_mk, map_one]⟩
    push Not at hn
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.range (w.toWord.length + 1))
      (fun i ↦ Γ.dist 1 (gv i)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have hi₀_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem); set D := Γ.dist 1 (gv i₀)
    have hD_max i (hi : i ≤ w.toWord.length) : Γ.dist 1 (gv i) ≤ D :=
      hi₀_max i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    by_cases hD : D ≤ 2 * δ + 1
    · obtain ⟨qwalk, hqlen⟩ := hΓ.connected.exists_walk_length_eq_dist 1 (gv (4 * δ + 2))
      obtain ⟨v, hvlen, hvφ⟩ := cayley_exists_list_of_walk φ qwalk
      exact ⟨[], w.toWord.take (4 * δ + 2), w.toWord.drop (4 * δ + 2), v, by simp, by simp; omega,
        by simp, by have := hD_max (4 * δ + 2) (by omega); simp [hvlen, hqlen]; omega,
        by rw [inv_one, one_mul, hp'_gv] at hvφ; exact hvφ.symm⟩
    push Not at hD
    have hi₀_lo : 2 * δ + 1 ≤ i₀ := (hD.trans_le ((Γ.dist_le (p'.take i₀)).trans_eq
      (by rw [p'.take_length, hp'_len, min_eq_left hi₀_le]))).le
    have hi₀_hi : i₀ + (2 * δ + 1) ≤ w.toWord.length := by
      have := (Γ.dist_le (p'.drop i₀)).trans_eq (by rw [p'.drop_length, hp'_len])
      dsimp only [D] at hD; rw [Γ.dist_comm] at hD; dsimp only [gv] at hD; omega
    let a := i₀ - (2 * δ + 1); let b := i₀ + (2 * δ + 1)
    let wab : Γ.Walk (gv a) (gv b) := ((p'.drop a).take (4 * δ + 2)).copy rfl
      (by rw [Walk.drop_getVert, show a + (4 * δ + 2) = b by omega])
    have hwab_len : wab.length = 4 * δ + 2 := by
      simp [wab, Walk.take_length, Walk.drop_length, hp'_len]; omega
    have hab_lt : Γ.dist (gv a) (gv b) < 4 * δ + 2 := by
      by_contra! hge; have hwab_geod : wab.IsGeodesic :=
        le_antisymm (hwab_len ▸ hge) (Γ.dist_le wab)
      have hwab_gv : wab.getVert (2 * δ + 1) = gv i₀ := by
        rw [Walk.getVert_copy, Walk.take_getVert, min_eq_right (by omega), Walk.drop_getVert,
          show a + (2 * δ + 1) = i₀ by omega]
      have hta := Γ.dist_le (wab.take (2 * δ + 1)); rw [Walk.take_length, hwab_len] at hta
      have htb := Γ.dist_le (wab.drop (2 * δ + 1)); rw [Walk.drop_length, hwab_len] at htb
      have := hΓ.connected.dist_triangle (u := gv a) (v := gv i₀) (w := gv b)
      rw [hwab_gv] at hta htb; have := Γ.dist_comm (u := gv b) (v := gv i₀)
      obtain ⟨q1, hq1⟩ := hΓ.connected.exists_walk_length_eq_dist (gv b) 1
      obtain ⟨q2, hq2⟩ := hΓ.connected.exists_walk_length_eq_dist (gv a) 1
      have hcontra c (qc : Γ.Walk (gv c) 1) z (hqc : qc.length = Γ.dist (gv c) 1)
          (hzc : z ∈ qc.support) (hdz : Γ.dist (gv i₀) z ≤ δ)
          (hc_lo : 2 * δ + 1 ≤ Γ.dist (gv c) (gv i₀)) (hcw : c ≤ w.toWord.length) : False := by
        have := congrArg Walk.length (Walk.take_spec qc hzc); rw [Walk.length_append] at this
        have := Γ.dist_le (qc.takeUntil z hzc); have := Γ.dist_le (qc.dropUntil z hzc)
        have hmaxc : Γ.dist 1 (gv c) ≤ Γ.dist 1 (gv i₀) := hD_max c hcw
        have h1' := hΓ.connected.dist_triangle (u := gv c) (v := z) (w := gv i₀)
        have h2' := hΓ.connected.dist_triangle (u := 1) (v := z) (w := gv i₀)
        rw [Γ.dist_comm (u := z)] at h1' h2'
        rw [Γ.dist_comm (u := 1) (v := z)] at h2'; rw [Γ.dist_comm (u := 1)] at hmaxc; omega
      have hq2_geod : q2.IsGeodesic := hq2
      have hq1_geod : q1.reverse.IsGeodesic := by
        simpa [SimpleGraph.Walk.isGeodesic_iff, Γ.dist_comm] using hq1
      obtain ⟨z, hz | hz, hdz⟩ := hΓ.2 hwab_geod hq2_geod hq1_geod (gv i₀)
        (by rw [← hwab_gv]; exact Walk.getVert_mem_support wab (2 * δ + 1))
      · exact hcontra a q2 z hq2 hz hdz (by omega) (by omega)
      · rw [Walk.support_reverse, List.mem_reverse] at hz
        exact hcontra b q1 z hq1 hz hdz (by omega) (by omega)
    obtain ⟨qwalk, hqlen⟩ := hΓ.connected.exists_walk_length_eq_dist (gv a) (gv b)
    obtain ⟨v, hvlen, hvφ⟩ := cayley_exists_list_of_walk φ qwalk
    have htb : w.toWord.take b = w.toWord.take a ++ (w.toWord.drop a).take (4 * δ + 2) := by
      simpa [List.take_take, List.drop_take, min_eq_left (by omega : a ≤ b),
        show b - a = 4 * δ + 2 by omega] using (List.take_append_drop a (w.toWord.take b)).symm
    refine ⟨w.toWord.take a, (w.toWord.drop a).take (4 * δ + 2), w.toWord.drop b, v,
      by rw [← htb, List.take_append_drop], by simp; omega, List.length_take_le _ _,
      by simp only [List.length_take, List.length_drop]; rw [hvlen, hqlen]; omega,
      by rw [hvφ, hp'_gv, hp'_gv, htb, ← mul_mk, map_mul, inv_mul_cancel_left]⟩
  have hR_sub : Subgroup.normalClosure (R.toFinset : Set (FreeGroup α)) ≤ φ.ker :=
    Subgroup.normalClosure_subset_iff.mp fun r hr ↦
      (hR_mem r).mp (List.mem_toFinset.mp hr) |>.1
  have hr_props {u v : List (α × Bool)} (hφuv : φ (mk u) = φ (mk v)) (hu4 : u.length ≤ 4 * δ + 2)
      (hv : v.length < u.length) : mk (u ++ invRev v) ∈ R := (hR_mem _).mpr
    ⟨by simp [MonoidHom.mem_ker, ← mul_mk, ← inv_mk, hφuv],
      (toWord_mk_length_le _).trans (by simp; omega)⟩
  have hdehn : IsDehnPresentation R := by
    rw [isDehnPresentation_iff, PaperLib.FreeMonoid.isDehnRelatorSet_iff]
    refine ⟨fun rw hrw ↦ ?_, fun wm hred hne hw_mk ↦ ?_⟩
    · rcases hrw with ⟨r, hr, s, d, _, rfl⟩
      rw [PaperLib.FreeMonoid.toFreeGroup_ofList, reduce.self, ← mul_mk]
      set t := mk ((if s then r else r⁻¹).toWord.take d)
      have hconj : t * mk ((if s then r else r⁻¹).toWord.drop d) = if s then r else r⁻¹ := by
        rw [mul_mk, List.take_append_drop, mk_toWord]
      have hmem : mk ((if s then r else r⁻¹).toWord.drop d) * t ∈
          signedConjugateRelators (R.toFinset : Set (FreeGroup α)) := by
        rw [eq_inv_mul_of_mul_eq hconj]
        exact ⟨r, List.mem_toFinset.mpr hr, t⁻¹, by cases s <;> simp [mul_assoc]⟩
      exact PresentedGroup.mk_eq_one_iff.mpr (signedConjugateRelators_subset_normalClosure hmem)
    · let w : FreeGroup α := PaperLib.FreeMonoid.toFreeGroup wm
      have hwm_red : FreeGroup.IsReduced wm.toList :=
        PaperLib.FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff.mp hred
      have hw_word : w.toWord = wm.toList := by
        dsimp only [w]
        rw [← FreeMonoid.ofList_toList wm, PaperLib.FreeMonoid.toFreeGroup_ofList,
          FreeGroup.toWord_mk, hwm_red.reduce_eq]
      have hw_ne : w ≠ 1 := fun h1 ↦ by
        apply hne
        apply FreeMonoid.ext
        rw [← hw_word, h1, FreeGroup.toWord_one]
        rfl
      obtain ⟨p, u, q, v, hpw, _, hu4, hv_lt, hφuv⟩ := hshort w
        (hR_sub (PresentedGroup.mk_eq_one_iff.mp hw_mk)) hw_ne
      let v₀ := (mk v).toWord
      have hu_red : FreeGroup.IsReduced u :=
        hwm_red.infix ⟨p, q, by rw [← hw_word, hpw, List.append_assoc]⟩
      have hv₀_red : FreeGroup.IsReduced v₀ := FreeGroup.isReduced_toWord
      have hv₀_lt : v₀.length < u.length := (toWord_mk_length_le v).trans_lt hv_lt
      have hφuv₀ : φ (mk u) = φ (mk v₀) := by dsimp only [v₀]; rw [mk_toWord, hφuv]
      obtain ⟨p', u', q', v', happ, hu', hv', hu'l, hv'l, hφ', _, hl'⟩ :=
        peel_matching_ends φ v₀.length p u q v₀ le_rfl hu_red hv₀_red hv₀_lt hφuv₀
      have hr_red : FreeGroup.IsReduced (u' ++ invRev v') :=
        isReduced_append_invRev_of_getLast_ne hu' hv' hl'
      let r := mk (u' ++ invRev v')
      have hr_word : r.toWord = u' ++ invRev v' := by
        rw [FreeGroup.toWord_mk, hr_red.reduce_eq]
      have hr_in_R : r ∈ R := hr_props hφ' (hu'l.trans hu4) hv'l
      have hr_pos : 0 < r.toWord.length := by rw [hr_word]; simp; omega
      refine ⟨FreeMonoid.ofList p', FreeMonoid.ofList u', FreeMonoid.ofList q',
        FreeMonoid.ofList v', ?_, ?_, by simpa using hv'l⟩
      · apply FreeMonoid.ext
        rw [← hw_word, hpw, happ]
        simp [FreeMonoid.toList_mul, List.append_assoc]
      · refine ⟨r, hr_in_R, true, 0, hr_pos, ?_⟩
        rw [PaperLib.FreeMonoid.wordInv_ofList, ← FreeMonoid.ofList_append]
        simp [hr_word, hr_red.reduce_eq]
  have hker_eq : Subgroup.normalClosure (R.toFinset : Set (FreeGroup α)) = φ.ker := by
    refine le_antisymm hR_sub fun w hw ↦ ?_
    induction hn : w.toWord.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases hw1 : w = 1; · exact hw1 ▸ Subgroup.one_mem _
      obtain ⟨p, u, q, v, hpw, _, hu4, hv, hφuv⟩ := hshort w hw hw1
      have h1 := toWord_mk_length_le (p ++ v ++ q); have := congrArg List.length hpw
      simp only [List.length_append] at h1 this
      have hmul : (mk p * mk (u ++ invRev v) * (mk p)⁻¹) * mk (p ++ v ++ q) = w := by
        rw [← mk_toWord (x := w), hpw]; simp only [← mul_mk, ← inv_mk]; group
      refine hmul ▸ (Subgroup.normalClosure _).mul_mem (Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (List.mem_toFinset.mpr (hr_props hφuv hu4 hv))) _)
        (ih _ (by omega) _ ?_ rfl)
      rw [← mk_toWord (x := w), hpw] at hw; simpa [← mul_mk, map_mul, ← hφuv, mul_assoc] using hw
  obtain ⟨hiso, hdehn_fn, ⟨hdec⟩⟩ := dehnPresentation_linearIsoperimetric_wordProb hdehn
  exact ⟨R, fun r hr ↦ (hR_mem r).mp hr |>.2, hker_eq, hdehn, hiso, hdehn_fn,
    ⟨@Equiv.decidableEq _ _ ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)).toEquiv.symm hdec⟩⟩

/-! ### 4. Zero-Hyperbolic Free-Group Trees and Schreier Witness -/

/-- Every combinatorial tree is `0`-Rips hyperbolic. -/
theorem isTree_isRipsHyperbolicWith_zero {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) :
    G.IsRipsHyperbolicWith 0 := by
  classical
  refine ⟨hT.connected, fun x y z p₁ p₂ p₃ hp₁ _ _ w hw ↦ ?_⟩
  have hp₁_eq : p₁ = (p₂.append p₃).toPath.1 := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path x y).elim ⟨p₁, hp₁.isPath⟩ (p₂.append p₃).toPath)
  have hw_app := Walk.support_toPath_subset_support _ (hp₁_eq ▸ hw)
  rw [Walk.support_append] at hw_app
  rcases List.mem_append.mp hw_app with hw₂ | hw₃
  · exact ⟨w, Or.inl hw₂, by simp⟩
  · exact ⟨w, Or.inr (List.tail_subset _ hw₃), by simp⟩

private lemma isTree_path_length_eq_dist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.length = G.dist u v :=
  let ⟨q, hqp, hql⟩ := hT.connected.exists_path_of_dist u v
  (congrArg (fun a : G.Path u v ↦ a.1.length)
    ((hT.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hqp⟩)).trans hql

private lemma walk_dist_getVert_le {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) ≤ j - i :=
  (show (p.drop i).getVert (j - i) = p.getVert j by rw [Walk.drop_getVert]; congr 1; omega) ▸
    (G.dist_le ((p.drop i).take (j - i))).trans_eq
      (by rw [Walk.take_length, Walk.drop_length, min_eq_left (by omega)])

private lemma isTree_exists_tripod_center {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (w x y : V) : let pwy := (hT.existsUnique_path w y).choose
    ∃ k ≤ G.dist w y, 2 * (k : ℝ) = (G.dist w x : ℝ) + (G.dist w y : ℝ) - (G.dist x y : ℝ) ∧
      (G.dist x (pwy.getVert k) : ℝ) = (G.dist w x : ℝ) - (k : ℝ) := by
  classical
  obtain ⟨pwx, hpwx, _⟩ := hT.existsUnique_path w x
  obtain ⟨pxy, hpxy, _⟩ := hT.existsUnique_path x y
  let pwy := (hT.existsUnique_path w y).choose
  have hpwy := (hT.existsUnique_path w y).choose_spec.1
  have hex : ∃ k ≤ pwx.length, pwx.getVert k ∈ pxy.support :=
    ⟨pwx.length, le_rfl, pwx.getVert_length.symm ▸ pxy.start_mem_support⟩
  let k := Nat.find hex; obtain ⟨hk_le, hk_mem⟩ := Nat.find_spec hex
  let m := pwx.getVert k; let p₁ := pwx.take k; let p₂ := pxy.dropUntil m hk_mem
  have hp₁ : p₁.length = k := by rw [Walk.take_length, min_eq_left hk_le]
  have hp12 : (p₁.append p₂).IsPath := (Walk.isPath_append' p₁ p₂).mpr
    ⟨(hpwx.take k).dropLast, hpxy.dropUntil hk_mem, fun z hz₁ hz₂ ↦ by
      rw [Walk.support_take, List.dropLast_eq_take, List.length_take, pwx.length_support,
        min_eq_left (by omega), Nat.add_sub_cancel, List.take_take, min_eq_left (by omega)] at hz₁
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz₁
      have hj_k : j < k := by rw [List.length_take, pwx.length_support] at hj_lt; omega
      have hj_gv : pwx.getVert j = z := by
        rw [← pwx.support_getElem_eq_getVert (by rw [pwx.length_support]; omega)]
        simpa [List.getElem_take] using hj_eq
      exact Nat.find_min hex hj_k
        ⟨hj_k.le.trans hk_le, hj_gv ▸ Walk.support_dropUntil_subset_support _ _ hz₂⟩⟩
  have hm_eq : pwy.getVert k = m := by
    have heq := congrArg (fun q : G.Path w y ↦ (q : G.Walk w y).getVert k)
      ((hT.isAcyclic.subsingleton_path _ _).elim (⟨p₁.append p₂, hp12⟩ : G.Path w y) ⟨pwy, hpwy⟩)
    rw [← heq, Walk.getVert_append, hp₁]; simp [p₂.getVert_zero]
  have hL := @isTree_path_length_eq_dist _ _ hT; have := hL _ hpwx; have := hL _ hp12
  have := hL _ hpxy; have := pwx.drop_length k; have := G.dist_comm (u := x) (v := m)
  have : (pwx.drop k).length = G.dist m x := hL _ (hpwx.drop k); have := Walk.length_append p₁ p₂
  have : (pxy.takeUntil m hk_mem).length = G.dist x m := hL _ (hpxy.takeUntil hk_mem)
  have : (pxy.takeUntil m hk_mem).length + p₂.length = pxy.length :=
    (Walk.length_append _ _).symm.trans (congrArg Walk.length (Walk.take_spec pxy hk_mem))
  exact ⟨k, by omega, eq_sub_iff_add_eq.mpr (by exact_mod_cast (by omega :
      2 * k + G.dist x y = G.dist w x + G.dist w y)),
    by rw [hm_eq, eq_sub_iff_add_eq]; exact_mod_cast (by omega : G.dist x m + k = G.dist w x)⟩

/-- Every combinatorial tree equipped with its shortest-walk metric is Gromov `0`-hyperbolic. -/
theorem isTree_isGromovHyperbolicWith_zero {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) :
    @Metric.IsGromovHyperbolicWith 0 V hT.connected.metricSpace.toPseudoMetricSpace := by
  let _ := hT.connected.metricSpace
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  let pwy := (hT.existsUnique_path w y).choose
  have _ := isTree_path_length_eq_dist hT pwy (hT.existsUnique_path w y).choose_spec.1
  obtain ⟨k₁, _, hgp₁, hdx₁⟩ := isTree_exists_tripod_center hT w x y
  obtain ⟨k₂, _, hgp₂, hdz₂⟩ := isTree_exists_tripod_center hT w z y
  have h12 : (G.dist (pwy.getVert k₁) (pwy.getVert k₂) : ℝ) ≤ |(k₂ : ℝ) - k₁| := by
    rcases le_total k₁ k₂ with h | h <;> [skip; rw [G.dist_comm, abs_sub_comm]] <;>
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
        exact_mod_cast walk_dist_getVert_le pwy h (by omega)
  have htri := dist_triangle4 x (pwy.getVert k₁) (pwy.getVert k₂) z
  rw [dist_comm (pwy.getVert k₂) z] at htri; rw [Metric.gromovProduct_comm w y z]
  simp only [SimpleGraph.Connected.metricSpace_dist_eq, Metric.gromovProduct_eq, sub_zero] at htri ⊢
  rcases le_total (k₁ : ℝ) k₂ with h | h <;>
    [rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)] at *;
     rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)] at *] <;> linarith

/-- Standard symmetric generating set `{a₀, a₁, a₀⁻¹, a₁⁻¹}` of `FreeGroup (Fin 2)`. -/
def freeGroupFinTwoSymmGen : Set (FreeGroup (Fin 2)) :=
  Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹

/-- Unfolding of `freeGroupFinTwoSymmGen`. -/
theorem freeGroupFinTwoSymmGen_def :
    freeGroupFinTwoSymmGen = Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹ := by
  unfold freeGroupFinTwoSymmGen; rfl

/-- Membership in `freeGroupFinTwoSymmGen`. -/
@[simp, grind =] theorem mem_freeGroupFinTwoSymmGen_iff {g : FreeGroup (Fin 2)} :
    g ∈ freeGroupFinTwoSymmGen ↔
      (∃ i : Fin 2, g = FreeGroup.of i) ∨ ∃ i : Fin 2, g = (FreeGroup.of i)⁻¹ := by
  simp [freeGroupFinTwoSymmGen, inv_eq_iff_eq_inv, eq_comm]

/-- The Cayley graph of `FreeGroup (Fin 2)` with respect to `freeGroupFinTwoSymmGen` is a tree. -/
theorem freeGroupFinTwoCayley_isTree : (mulCayley freeGroupFinTwoSymmGen).IsTree := by
  let Γ := mulCayley freeGroupFinTwoSymmGen
  have hrm d {a b : FreeGroup (Fin 2)} : Γ.Reachable a b → Γ.Reachable (d * a) (d * b) :=
    fun ⟨p⟩ ↦ ⟨p.map ⟨(d * ·), fun h ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr h⟩⟩
  have h1 (g : FreeGroup (Fin 2)) : Γ.Reachable 1 g := FreeGroup.induction_on g (.refl 1)
    (fun i ↦ SimpleGraph.Adj.reachable ((mulCayley_adj _ 1 (FreeGroup.of i)).mpr
      ⟨FreeGroup.one_ne_of i, Or.inl (by simp)⟩))
    (fun a h ↦ by simpa using (hrm (FreeGroup.of a)⁻¹ h).symm)
    (fun x _ hx hy ↦ hx.trans (by simpa using hrm x hy))
  have hstep {v y : FreeGroup (Fin 2)} (hadj : Γ.Adj v y)
      (hlen : y.toWord.length ≤ v.toWord.length) : ∃ hne : v.toWord ≠ [],
        y = v * mk [((v.toWord.getLast hne).1, !(v.toWord.getLast hne).2)] := by
    obtain ⟨a, b, rfl⟩ : ∃ (a : Fin 2) (b : Bool), y = v * mk [(a, b)] := by
      rcases (mulCayley_adj _ v y).mp hadj |>.2 with h | h <;>
        rcases mem_freeGroupFinTwoSymmGen_iff.mp h with ⟨a, e⟩ | ⟨a, e⟩ <;>
        [exact ⟨a, true, by rw [mk_eq_of, ← e]; group⟩;
         exact ⟨a, false, by rw [mk_eq_inv_of, ← e]; group⟩;
         exact ⟨a, false, by rw [mk_eq_inv_of, ← e]; group⟩;
         exact ⟨a, true, by rw [mk_eq_of, ← inv_inv (FreeGroup.of a), ← e]; group⟩]
    by_cases hlast : v.toWord.getLast? = some ⟨a, !b⟩
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
      exact ⟨by simp [hl], by simp [show v.toWord.getLast (by simp [hl]) = ⟨a, !b⟩ by simp [hl]]⟩
    · rw [FreeGroup.toWord_mul_mk_eq] at hlen
      simp only [hlast, ↓reduceIte, List.length_concat] at hlen; omega
  refine ⟨⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩, fun u c hc ↦ ?_⟩
  obtain ⟨v, hvm, hvM⟩ := Finset.exists_max_image c.support.toFinset (·.toWord.length)
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  have hv := List.mem_toFinset.mp hvm; let c' := c.rotate v hv
  have hc' := (Walk.isCycle_rotate hv).mpr hc
  have hm z hz := hvM z (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c v hv).mp hz))
  obtain ⟨_, h1'⟩ := hstep (c'.adj_snd hc'.not_nil)
    (hm _ (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil)))
  obtain ⟨_, h2'⟩ := hstep (c'.adj_penultimate hc'.not_nil).symm
    (hm _ (List.mem_of_mem_dropLast (c'.penultimate_mem_dropLast_support hc'.not_nil)))
  exact hc'.snd_ne_penultimate (h1'.trans h2'.symm)

/-- **Joint Zero-Hyperbolic Free-Group Tree and Schreier Witness**: `FreeGroup (Fin 2)` with
`freeGroupFinTwoSymmGen` has a Cayley tree which is `0`-Rips and `0`-Gromov hyperbolic, admits
the empty Dehn presentation, and contains an index-`2` finitely generated subgroup of rank `3`. -/
theorem freeGroupTree_zeroHyperbolic_schreier_witness :
    let Γ := mulCayley freeGroupFinTwoSymmGen
    Γ.IsTree ∧ Γ.IsRipsHyperbolicWith 0 ∧ (∃ (hconn : Γ.Connected),
      @Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin 2))
        hconn.metricSpace.toPseudoMetricSpace) ∧
      IsDehnPresentation ([] : List (FreeGroup (Fin 2))) ∧
      ∃ (H : Subgroup (FreeGroup (Fin 2))) (_ : H.FiniteIndex) (_ : Group.FG H),
        H.index = 2 ∧ Group.rank H = 3 := by
  have hT := freeGroupFinTwoCayley_isTree
  refine ⟨hT, isTree_isRipsHyperbolicWith_zero hT,
    ⟨hT.connected, isTree_isGromovHyperbolicWith_zero hT⟩, dehnPresentation_nil, ?_⟩
  let ψ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  let H := ψ.ker
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases z <;> [exact ⟨1, by rw [map_one]; rfl⟩; exact ⟨FreeGroup.of 0, by simp [ψ]; rfl⟩]
  have hidx : H.index = 2 := by rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]; simp
  let _ : H.FiniteIndex := ⟨by omega⟩
  let G := H.subgroupGraph
  have hcardV := H.index_eq_natCard_subgroupGraph.symm.trans hidx
  have hcardO : Nat.card { e : G.graph.E | (G.label e).2 = true } = 4 := by
    rw [H.subgroupGraph_isComplete.natCard_setOf_label_snd H.subgroupGraph_isFolded, hcardV]; simp
  have hfgG : Group.FG (G.subgroup G.base) := TauCeti.StallingsGraph.instFGSubgroup G G.base
  let _ : Group.FG H := H.subgroupGraph_subgroup ▸ hfgG
  have hrank := TauCeti.StallingsGraph.rank_subgroup_add_card G H.subgroupGraph_isFolded
    G.isOrientation_setOf_label_snd H.subgroupGraph_connected (a := G.base)
  rw [Subgroup.rank_congr H.subgroupGraph_subgroup, hcardV, hcardO] at hrank
  exact ⟨H, inferInstance, inferInstance, hidx, by omega⟩

end GroupTheory.RAAGSchreierMorse
