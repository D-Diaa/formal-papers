module

public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.Basic
public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.VOLEPSI
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Defs

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Structure-Aware PSI Foundations: Spatial Hashing, Slack OKVS, and Single-VOLE OPRF

This module develops the lattice-geometry, spatial-hashing, and slack linear-OKVS foundations for
structure-aware private set intersection (`sa-PSI`) and fuzzy matching [GarimellaRS2022] under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Metric balls and `2δ`-separation.** Lattice metrics `distLinf` and `distL1`, closed balls
   `ballLinf δ c` (cardinality `(2 * δ + 1) ^ d`) and `ballL1 δ c ⊆ ballLinf δ c`, disjointness
   under strict `2δ`-separation (`disjoint_balls_of_separated`), and sharpness at distance `2 * δ`
   (`exists_overlap_of_dist_eq_two_mul`).
2. **GRS '22 spatial hashing and `3δ` single-stage separation.** Grid cells
   `gridCell (2 * δ + 1) x i = x i / (2 * δ + 1)` give zero bucket overflows on `2δ`-separated
   centers (`gridCell_injective_of_separated`), and every query point has a cover
   `cellCoverLinf δ y` of size `≤ 2 ^ d` containing all `L_∞`/`L_1` neighbors within `δ`. We also
   prove the negative separation `spatialCellOnly_leaks_threeDelta`: any single-stage protocol
   revealing `cellInter` leaks non-matches at distance `3 * δ` with distinguishing advantage `1`.
3. **Randomized linear OKVS with genuine slack (`m > n_Q`) and single-VOLE OPRF.** Replacing any
   unsatisfiable worst-case decoding-separation hypothesis with the natural linear-independence
   condition `RowOutsideSpan O keys x` (`O.row x ∉ span(rows M)`), we prove that randomized
   affine-fiber encodings evaluate uniformly at `x`
   (`encodeDist_decode_eq_uniform_of_rowOutsideSpan`, `encodeDist_decode_eq_prob_eq`), instantiate
   this unconditionally for `vandermondeOKVS` at slack `n_Q + 1 ≤ m`
   (`vandermondeOKVS_rowOutsideSpan`), and prove single-VOLE unmatched-key pseudorandomness
   (`singleVOLE_unmatched_oprf_closeTo_uniform`) and multi-key outer random oracle closeness
   (`singleVOLE_multiKey_ro_closeTo_uniform`) using ONE length-`m` VOLE correlation.

Companion modules:
* `StructureAwareBallFSS`: succinct `d`-dimensional `L_∞` ball FSS (`succinctBallDIF`) built on
  `FunctionSecretSharing.{DCF,DCFPrivacy}` with key size `O(d * w * (λ + m))` independent of `δ`.
* `StructureAwareProtocol`: full two-stage GRS '22 spatial-hashing fuzzy PSI (`twoStageSpatialFPSI`)
  eliminating `3δ` leakage with complete view structures and ideal `(Y, fuzzyInter)` simulation.

## Scope and limitations

* The multi-key single-VOLE OPRF theorem models the outer hash `H₂ : F → Tag` as a uniform random
  function (random oracle model) and uses a single ideal VOLE correlation `voleIdealDist F m`.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRS2022]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*][RindalS2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPRTY2021]
-/

public section

open Matrix Cslib.Crypto.Protocols.VOLE Cslib.Probability
open PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
open scoped ENNReal Cslib.Probability.PMF

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware

/-! ### 1. Metric balls and `2δ`-separation -/

section MetricBalls

variable {d n : ℕ}

/-- The `L_∞` (Chebyshev) distance on the integer lattice `Fin d → ℤ`. -/
@[expose] def distLinf (x y : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (x i - y i).natAbs

/-- The `L_1` (Manhattan) distance on the integer lattice `Fin d → ℤ`. -/
@[expose] def distL1 (x y : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

/-- `distLinf x y ≤ r` if and only if every coordinate differs by at most `r`. -/
theorem distLinf_le_iff {x y : Fin d → ℤ} {r : ℕ} :
    distLinf x y ≤ r ↔ ∀ i, (x i - y i).natAbs ≤ r := by
  simp [distLinf, Finset.sup_le_iff]

/-- Every coordinate difference is bounded by `distLinf`. -/
theorem natAbs_sub_le_distLinf (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ distLinf x y := distLinf_le_iff.mp le_rfl i

/-- The `L_∞` distance from a point to itself is zero. -/
@[simp] theorem distLinf_self (x : Fin d → ℤ) : distLinf x x = 0 := by simp [distLinf]

/-- Symmetry of `distLinf`. -/
theorem distLinf_comm (x y : Fin d → ℤ) : distLinf x y = distLinf y x :=
  Finset.sup_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `distLinf`. -/
theorem distLinf_triangle (x y z : Fin d → ℤ) :
    distLinf x z ≤ distLinf x y + distLinf y z := distLinf_le_iff.mpr fun i ↦
  calc (x i - z i).natAbs
      ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
        rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
        exact Int.natAbs_add_le _ _
    _ ≤ distLinf x y + distLinf y z :=
        add_le_add (natAbs_sub_le_distLinf x y i) (natAbs_sub_le_distLinf y z i)

/-- `distLinf` is always bounded above by `distL1`. -/
theorem distLinf_le_distL1 (x y : Fin d → ℤ) : distLinf x y ≤ distL1 x y :=
  distLinf_le_iff.mpr fun i ↦ Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The closed `L_∞` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
@[expose] def ballLinf (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))

/-- Membership in `ballLinf δ c` is equivalent to `distLinf x c ≤ δ`. -/
theorem mem_ballLinf_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballLinf δ c ↔ distLinf x c ≤ δ := by
  rw [ballLinf, Fintype.mem_piFinset, distLinf_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]
  omega

/-- Every center belongs to its own `L_∞` ball. -/
theorem self_mem_ballLinf (δ : ℕ) (c : Fin d → ℤ) : c ∈ ballLinf δ c :=
  mem_ballLinf_iff.mpr (by simp)

/-- The exact cardinality of an `L_∞` ball of radius `δ` in `ℤ^d` is `(2 * δ + 1) ^ d`. -/
theorem card_ballLinf (δ : ℕ) (c : Fin d → ℤ) :
    (ballLinf δ c).card = (2 * δ + 1) ^ d := by
  rw [ballLinf, Fintype.card_piFinset]
  have hcoord : ∀ i : Fin d, (Finset.Icc (c i - (δ : ℤ)) (c i + (δ : ℤ))).card = 2 * δ + 1 :=
    fun i ↦ by rw [Int.card_Icc]; omega
  simp [hcoord]

/-- The closed `L_1` ball of radius `δ` centered at `c` in `Fin d → ℤ`. -/
@[expose] def ballL1 (δ : ℕ) (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (ballLinf δ c).filter fun x ↦ distL1 x c ≤ δ

/-- The `L_1` ball is contained in the `L_∞` ball of the same radius. -/
theorem ballL1_subset_ballLinf (δ : ℕ) (c : Fin d → ℤ) : ballL1 δ c ⊆ ballLinf δ c :=
  Finset.filter_subset _ _

/-- Membership in `ballL1 δ c` is equivalent to `distL1 x c ≤ δ`. -/
theorem mem_ballL1_iff {δ : ℕ} {c x : Fin d → ℤ} :
    x ∈ ballL1 δ c ↔ distL1 x c ≤ δ := by
  rw [ballL1, Finset.mem_filter, mem_ballLinf_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(distLinf_le_distL1 x c).trans h, h⟩⟩

/-- Strict `2δ`-separation in `L_∞`: distinct centers have `L_∞` distance strictly `> 2 * δ`. -/
@[expose] def IsSeparated (δ : ℕ) (X : Fin n → Fin d → ℤ) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < distLinf (X i) (X j)

/-- **Disjointness of `δ`-balls under `2δ`-separation**: if `X` is `2δ`-separated in `L_∞`, then
the closed `L_∞` balls `ballLinf δ (X i)` are pairwise disjoint. -/
theorem disjoint_balls_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ} (hX : IsSeparated δ X) :
    Pairwise fun i j ↦ Disjoint (ballLinf δ (X i)) (ballLinf δ (X j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hzi hzj
  have hi : distLinf (X i) z ≤ δ := by rw [distLinf_comm]; exact mem_ballLinf_iff.mp hzi
  have hj : distLinf z (X j) ≤ δ := mem_ballLinf_iff.mp hzj
  have htri : distLinf (X i) (X j) ≤ 2 * δ := by
    have := distLinf_triangle (X i) z (X j)
    omega
  exact absurd (hX i j hij) (not_lt.mpr htri)

/-- Corollary: `L_1` balls around `2δ`-separated centers are also pairwise disjoint. -/
theorem disjoint_ballL1_of_separated {δ : ℕ} {X : Fin n → Fin d → ℤ} (hX : IsSeparated δ X) :
    Pairwise fun i j ↦ Disjoint (ballL1 δ (X i)) (ballL1 δ (X j)) :=
  fun i j hij ↦ (disjoint_balls_of_separated hX hij).mono
    (ballL1_subset_ballLinf δ (X i)) (ballL1_subset_ballLinf δ (X j))

/-- **Sharpness of strict `2δ`-separation**: in any positive dimension `d > 0` and for every radius
`δ : ℕ`, there exist centers `x, y` at exact `L_∞` distance `2 * δ` whose `δ`-balls overlap at the
midpoint `z` (and hence are not disjoint). -/
theorem exists_overlap_of_dist_eq_two_mul (hd : 0 < d) (δ : ℕ) :
    ∃ x y z : Fin d → ℤ,
      distLinf x y = 2 * δ ∧ z ∈ ballLinf δ x ∧ z ∈ ballLinf δ y ∧
        ¬ Disjoint (ballLinf δ x) (ballLinf δ y) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ (2 * δ : ℤ), fun _ ↦ (δ : ℤ), ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (distLinf_le_iff.mpr fun _ ↦ by omega) ?_
    have h0 := natAbs_sub_le_distLinf (fun _ : Fin d ↦ (0 : ℤ)) (fun _ ↦ (2 * δ : ℤ)) ⟨0, hd⟩
    omega
  · rw [mem_ballLinf_iff, distLinf_le_iff]
    intro _
    omega
  · rw [mem_ballLinf_iff, distLinf_le_iff]
    intro _
    omega
  · intro hdisj
    refine Finset.disjoint_left.mp hdisj (?_ : (fun _ ↦ (δ : ℤ)) ∈ ballLinf δ (fun _ ↦ 0)) ?_
    · rw [mem_ballLinf_iff, distLinf_le_iff]
      intro _
      omega
    · rw [mem_ballLinf_iff, distLinf_le_iff]
      intro _
      omega

end MetricBalls

/-! ### 2. GRS '22 spatial hashing and `3δ` single-stage separation -/

section SpatialHashing

variable {d nX nY : ℕ}

/-- Spatial hashing grid cell of width `w`: divides each integer coordinate by `w` using Euclidean
division (`Int.ediv`), so for `w = 2 * δ + 1` every cell has `L_∞` diameter `2 * δ`. -/
@[expose] def gridCell (w : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i / (w : ℤ)

/-- Two integers in the same width-`2δ + 1` Euclidean quotient bucket differ by at most `2 * δ`. -/
private theorem natAbs_sub_le_two_mul_of_ediv_eq {δ : ℕ} {a b : ℤ}
    (h : a / ((2 * δ + 1 : ℕ) : ℤ) = b / ((2 * δ + 1 : ℕ) : ℤ)) :
    (a - b).natAbs ≤ 2 * δ := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := by positivity
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have ham := Int.mul_ediv_add_emod a w
  have hbm := Int.mul_ediv_add_emod b w
  have hdiff : a - b = a % w - b % w := by linear_combination -ham + hbm + w * h
  have ha0 := Int.emod_nonneg a hw.ne'
  have hb0 := Int.emod_nonneg b hw.ne'
  have haw := Int.emod_lt_of_pos a hw
  have hbw := Int.emod_lt_of_pos b hw
  omega

/-- Two points mapped to the same cell of width `2 * δ + 1` have `L_∞` distance at most `2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x = gridCell (2 * δ + 1) y) :
    distLinf x y ≤ 2 * δ :=
  distLinf_le_iff.mpr fun i ↦ natAbs_sub_le_two_mul_of_ediv_eq (congrFun h i)

/-- **Zero-overflow spatial hashing**: on any `2δ`-separated set of centers `X`, the grid cell map
`gridCell (2 * δ + 1)` is injective — every cell contains at most one sender center. -/
theorem gridCell_injective_of_separated {δ : ℕ} {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X) :
    Function.Injective fun i ↦ gridCell (2 * δ + 1) (X i) := by
  intro i j hij
  by_contra hne
  exact absurd (hX i j hne) (not_lt.mpr (distLinf_le_of_gridCell_eq hij))

/-- The at most two 1D grid cells of width `2 * δ + 1` spanned by `[a - δ, a + δ]`. -/
@[expose] def coordCells (δ : ℕ) (a : ℤ) : Finset ℤ :=
  {(a - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ), (a + (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ)}

/-- Every coordinate interval `[a - δ, a + δ]` intersects at most `2` cells of width `2 * δ + 1`. -/
theorem card_coordCells_le (δ : ℕ) (a : ℤ) : (coordCells δ a).card ≤ 2 :=
  Finset.card_le_two

/-- Any integer `x` within `δ` of `a` falls in one of the two endpoint cells `coordCells δ a`. -/
theorem mem_coordCells_of_natAbs_sub_le {δ : ℕ} {x a : ℤ} (h : (x - a).natAbs ≤ δ) :
    x / ((2 * δ + 1 : ℕ) : ℤ) ∈ coordCells δ a := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := by positivity
  have hlo : (a - (δ : ℤ)) / w ≤ x / w := Int.ediv_le_ediv hw (by omega)
  have hhi : x / w ≤ (a + (δ : ℤ)) / w := Int.ediv_le_ediv hw (by omega)
  have hgap : (a + (δ : ℤ)) / w ≤ (a - (δ : ℤ)) / w + 1 := by
    have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
    have hmod := Int.mul_ediv_add_emod (a - (δ : ℤ)) w
    have hlt := Int.emod_lt_of_pos (a - (δ : ℤ)) hw
    have hmod2 := Int.mul_ediv_add_emod (a + (δ : ℤ)) w
    have hnn2 := Int.emod_nonneg (a + (δ : ℤ)) hw.ne'
    nlinarith
  have hcases : x / w = (a - (δ : ℤ)) / w ∨ x / w = (a + (δ : ℤ)) / w := by omega
  simp only [coordCells, Finset.mem_insert, Finset.mem_singleton]
  exact hcases

/-- The GRS '22 spatial cell cover of a query point `y`: Cartesian product of `coordCells δ (y i)`.
-/
@[expose] def cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ coordCells δ (y i)

/-- **Spatial cover completeness (`L_∞`)**: whenever `distLinf x y ≤ δ`, the grid cell of `x` lies
in the cell cover `cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distLinf_le {δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y := by
  rw [cellCoverLinf, Fintype.mem_piFinset]
  exact fun i ↦ mem_coordCells_of_natAbs_sub_le (distLinf_le_iff.mp h i)

/-- **Spatial cover completeness (`L_1`)**: whenever `distL1 x y ≤ δ`, the grid cell of `x` lies in
`cellCoverLinf δ y`. -/
theorem mem_cellCoverLinf_of_distL1_le {δ : ℕ} {x y : Fin d → ℤ} (h : distL1 x y ≤ δ) :
    gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y :=
  mem_cellCoverLinf_of_distLinf_le ((distLinf_le_distL1 x y).trans h)

/-- Every point's own grid cell belongs to its cell cover. -/
theorem gridCell_mem_cellCoverLinf (δ : ℕ) (y : Fin d → ℤ) :
    gridCell (2 * δ + 1) y ∈ cellCoverLinf δ y :=
  mem_cellCoverLinf_of_distLinf_le (by simp)

/-- **Cell-cover distance upper bound**: any point `x` whose grid cell falls in `cellCoverLinf δ y`
has `L_∞` distance at most `3 * δ` from `y` (sharp by `spatialCellOnly_leaks_threeDelta`). -/
theorem distLinf_le_three_mul_of_mem_cellCoverLinf {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y) :
    distLinf x y ≤ 3 * δ := by
  rw [cellCoverLinf, Fintype.mem_piFinset] at h
  rw [distLinf_le_iff]
  intro i
  have hi := h i
  simp only [gridCell, coordCells, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hlo | hhi
  · have h2 := natAbs_sub_le_two_mul_of_ediv_eq hlo
    omega
  · have h2 := natAbs_sub_le_two_mul_of_ediv_eq hhi
    omega

/-- **Spatial cover size bound**: `cellCoverLinf δ y` contains at most `2 ^ d` grid cells. -/
theorem card_cellCoverLinf_le (δ : ℕ) (y : Fin d → ℤ) :
    (cellCoverLinf δ y).card ≤ 2 ^ d := by
  rw [cellCoverLinf, Fintype.card_piFinset]
  calc ∏ i : Fin d, (coordCells δ (y i)).card
      ≤ ∏ _i : Fin d, 2 := Finset.prod_le_prod fun i _ ↦ card_coordCells_le δ (y i)
    _ = 2 ^ d := by simp

/-- At radius `δ = 0`, `cellCoverLinf 0 y` reduces to the singleton `{y}`. -/
theorem cellCoverLinf_zero (y : Fin d → ℤ) : cellCoverLinf 0 y = {y} := by
  ext z
  simp only [cellCoverLinf, Fintype.mem_piFinset, coordCells, Finset.mem_insert,
    Finset.mem_singleton, Nat.cast_zero, sub_zero, add_zero, mul_zero, zero_add, Nat.cast_one,
    Int.ediv_one, or_self, funext_iff]

/-- The union of spatial cell covers across all receiver query points `Y : Fin nY → Fin d → ℤ`. -/
@[expose] def queryCells (δ : ℕ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun b ↦ cellCoverLinf δ (Y b)

/-- The total number of distinct receiver cell queries is at most `n_Y * 2 ^ d`. -/
theorem card_queryCells_le (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    (queryCells δ Y).card ≤ nY * 2 ^ d := by
  calc (queryCells δ Y).card
      ≤ ∑ b : Fin nY, (cellCoverLinf δ (Y b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin nY, 2 ^ d := Finset.sum_le_sum fun b _ ↦ card_cellCoverLinf_le δ (Y b)
    _ = nY * 2 ^ d := by simp

/-- The exact `L_∞` fuzzy intersection of receiver points `Y` with `δ`-balls around `X`. -/
@[expose] def fuzzyInter (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, distLinf (X a) y ≤ δ

/-- The spatial-cell candidate intersection: receiver points whose `cellCoverLinf δ y` contains
some sender center's grid cell `gridCell (2 * δ + 1) (X a)`. -/
@[expose] def cellInter (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, gridCell (2 * δ + 1) (X a) ∈ cellCoverLinf δ y

/-- **Soundness of spatial-cell candidate filtering**: `fuzzyInter δ X Y ⊆ cellInter δ X Y`. -/
theorem fuzzyInter_subset_cellInter (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    fuzzyInter δ X Y ⊆ cellInter δ X Y := by
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyY, a, mem_cellCoverLinf_of_distLinf_le ha⟩

/-- **Negative separation (`3δ` leakage of 1-stage spatial-cell PSI)**: for EVERY `d ≥ 1` and
`δ ≥ 1`, taking `X 0 = 0` and `Y 0 = (3δ, …, 3δ)` gives a `2δ`-separated instance where
`distLinf (X 0) (Y 0) = 3 * δ > δ` (so `Y 0 ∉ fuzzyInter δ X Y`) YET `Y 0 ∈ cellInter δ X Y`.
Hence any 1-stage protocol leaking `cellInter` has distinguishing advantage `= 1` against the ideal
fuzzy-intersection functionality `fuzzyInter`. -/
theorem spatialCellOnly_leaks_threeDelta {δ : ℕ} (hd : 0 < d) (hδ : 0 < δ) :
    let X : Fin 1 → Fin d → ℤ := fun _ _ ↦ 0
    let Y : Fin 1 → Fin d → ℤ := fun _ _ ↦ (3 * δ : ℤ)
    IsSeparated δ X ∧
      distLinf (X 0) (Y 0) = 3 * δ ∧
      Y 0 ∉ fuzzyInter δ X Y ∧
      Y 0 ∈ cellInter δ X Y ∧
      dist (PMF.pure (decide (Y 0 ∈ cellInter δ X Y)))
        (PMF.pure (decide (Y 0 ∈ fuzzyInter δ X Y))) = 1 := by
  intro X Y
  have hsep : IsSeparated δ X := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hdist : distLinf (X 0) (Y 0) = 3 * δ := by
    refine le_antisymm (distLinf_le_iff.mpr fun _ ↦ by simp [X, Y]; omega) ?_
    have h0 := natAbs_sub_le_distLinf (X 0) (Y 0) ⟨0, hd⟩
    change ((0 : ℤ) - (3 * (δ : ℤ))).natAbs ≤ distLinf (X 0) (Y 0) at h0
    rw [zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h0
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    rw [h3] at h0
    exact h0
  have hnotFuzzy : Y 0 ∉ fuzzyInter δ X Y := by
    intro hmem
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hmem
    have ha0 : a = 0 := Subsingleton.elim a 0
    rw [ha0, hdist] at ha
    omega
  have hcell : Y 0 ∈ cellInter δ X Y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, 0, ?_⟩
    rw [cellCoverLinf, Fintype.mem_piFinset]
    intro i
    simp only [gridCell, coordCells, X, Y, Finset.mem_insert, Finset.mem_singleton]
    left
    have hdiv1 : (0 : ℤ) / ((2 * δ + 1 : ℕ) : ℤ) = 0 := Int.zero_ediv _
    have hdiv2 : ((3 * δ : ℤ) - (δ : ℤ)) / ((2 * δ + 1 : ℕ) : ℤ) = 0 := by
      rw [show (3 * (δ : ℤ) - (δ : ℤ)) = ((2 * δ : ℕ) : ℤ) by push_cast; ring]
      exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)
    rw [hdiv1, hdiv2]
  have htv : dist (PMF.pure (decide (Y 0 ∈ cellInter δ X Y)))
      (PMF.pure (decide (Y 0 ∈ fuzzyInter δ X Y))) = 1 := by
    rw [decide_eq_true hcell, decide_eq_false hnotFuzzy]
    exact PMF.dist_eq_one_of_disjoint_support (by simp)
  exact ⟨hsep, hdist, hnotFuzzy, hcell, htv⟩

end SpatialHashing

/-! ### 3. Randomized linear OKVS with genuine slack (`m > n_Q`) and single-VOLE OPRF -/

section SlackOKVS

variable {K K' F : Type*} [Field F]

/-- Canonical enumeration of the elements of a finite set `s : Finset K`. -/
noncomputable def finsetKeys (s : Finset K) : Fin s.card → K :=
  fun idx ↦ (s.equivFin.symm idx).val

/-- `finsetKeys s` is always injective. -/
theorem finsetKeys_injective (s : Finset K) : Function.Injective (finsetKeys s) :=
  fun _ _ h ↦ s.equivFin.symm.injective (Subtype.ext h)

/-- The image of `finsetKeys s` is `s`. -/
theorem image_finsetKeys [DecidableEq K] (s : Finset K) :
    Finset.univ.image (finsetKeys s) = s := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, finsetKeys]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).2, fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp⟩⟩

/-- Every element of `s` appears in `finsetKeys s`. -/
theorem mem_finsetKeys_iff (s : Finset K) (k : K) :
    (∃ idx : Fin s.card, finsetKeys s idx = k) ↔ k ∈ s :=
  ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).2,
    fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp [finsetKeys]⟩⟩

/-- Pull back a `LinearOKVS` along a key embedding `f : K → K'`. -/
@[expose] def pullbackOKVS {m : ℕ} (O : LinearOKVS K' F m) (f : K → K') : LinearOKVS K F m where
  row k := O.row (f k)

/-- Row-outside-span condition for a linear OKVS `O`: the row vector of an unmatched key `x` does
not lie in the row space spanned by the encoded keys `keys`. Unlike worst-case decoding separation
`∀ P, O.decode P x ≠ H x` (which is unsatisfiable whenever `m > n_Q`), `RowOutsideSpan` holds
unconditionally for slack linear OKVS constructions such as Vandermonde with `m ≥ n_Q + 1`. -/
@[expose] def RowOutsideSpan {m nQ : ℕ} (O : LinearOKVS K F m) (keys : Fin nQ → K) (x : K) :
    Prop :=
  O.row x ∉ Submodule.span F (Set.range (O.rowMatrix keys))

/-- Finite-dimensional duality on `Fin m → F`: a vector `r` outside the row space of `M` admits a
kernel vector `z` (`M *ᵥ z = 0`) with `r ⬝ᵥ z = 1`. -/
theorem exists_ker_dotProduct_one_of_not_mem_span {m nQ : ℕ}
    {M : Matrix (Fin nQ) (Fin m) F} {r : Fin m → F}
    (hr : r ∉ Submodule.span F (Set.range M)) :
    ∃ z : Fin m → F, M *ᵥ z = 0 ∧ r ⬝ᵥ z = 1 := by
  set W : Submodule F (Fin m → F) := Submodule.span F (Set.range M)
  obtain ⟨f, hfr, hker⟩ := W.exists_dual_map_eq_bot_of_notMem hr inferInstance
  let z : Fin m → F := fun j ↦ (f r)⁻¹ * f (Pi.single j 1)
  have hdot : ∀ u : Fin m → F, u ⬝ᵥ z = (f r)⁻¹ * f u := fun u ↦ by
    have hu : u = ∑ j : Fin m, u j • Pi.single (M := fun _ ↦ F) j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu]
    rw [map_sum, Finset.mul_sum]
    simp only [dotProduct, z, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨z, ?_, ?_⟩
  · funext i
    change M i ⬝ᵥ z = 0
    rw [hdot (M i)]
    have hmem : M i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hf0 : f (M i) = 0 := by
      have hbot : f (M i) ∈ (⊥ : Submodule F F) := hker ▸ Submodule.mem_map_of_mem hmem
      exact (Submodule.mem_bot F).mp hbot
    simp [hf0]
  · rw [hdot r, inv_mul_cancel₀ hfr]

/-- **Kernel separation vector from `RowOutsideSpan`**: if `O.row x` lies outside the row space of
`O.rowMatrix keys`, there exists `z ∈ ker (O.rowMatrix keys)` with `O.decode z x = 1`. -/
theorem exists_ker_decode_one_of_rowOutsideSpan {m nQ : ℕ}
    {O : LinearOKVS K F m} {keys : Fin nQ → K} {x : K} (h : RowOutsideSpan O keys x) :
    ∃ z : Fin m → F, O.rowMatrix keys *ᵥ z = 0 ∧ O.decode z x = 1 :=
  exists_ker_dotProduct_one_of_not_mem_span h

/-- `RowOutsideSpan O keys x` is equivalent to the existence of a kernel vector decoding to `1` at
`x`. -/
theorem rowOutsideSpan_iff_exists_ker_decode_one {m nQ : ℕ}
    (O : LinearOKVS K F m) (keys : Fin nQ → K) (x : K) :
    RowOutsideSpan O keys x ↔ ∃ z : Fin m → F, O.rowMatrix keys *ᵥ z = 0 ∧ O.decode z x = 1 := by
  refine ⟨exists_ker_decode_one_of_rowOutsideSpan, ?_⟩
  rintro ⟨z, hz, hdec⟩ hmem
  let φ : (Fin m → F) →ₗ[F] F :=
    { toFun := fun r ↦ r ⬝ᵥ z
      map_add' := fun r₁ r₂ ↦ add_dotProduct r₁ r₂ z
      map_smul' := fun c r ↦ smul_dotProduct c r z }
  have hle : Submodule.span F (Set.range (O.rowMatrix keys)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hz i
  have h0 : O.decode z x = 0 := hle hmem
  exact zero_ne_one (h0.symm.trans hdec)

private theorem eq_uniformOfFintype_of_map_add {G : Type*} [AddGroup G] [Fintype G]
    [Nonempty G] (D : PMF G) (hD : ∀ t : G, D.map (· + t) = D) :
    D = PMF.uniformOfFintype G := by
  have hconst : ∀ x : G, D x = D 0 := fun x ↦ by
    have h := congrArg (fun q : PMF G ↦ q x) (hD x)
    rw [← h, show (· + x) = (Equiv.addRight x : G → G) from rfl, PMF.map_equiv_apply]
    simp
  have hsum : ∑ x : G, D x = 1 := by rw [← D.tsum_coe, tsum_fintype]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  ext x
  rw [hconst, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- General linear-functional uniformity on `encodeDist`: for ANY vector `r` outside the row space
of `M`, `r ⬝ᵥ P` is exactly uniform over `F` when `P ← encodeDist M R v`. -/
theorem encodeDist_dotProduct_uniform_of_not_mem_span [Fintype F] {m nQ : ℕ}
    (M : Matrix (Fin nQ) (Fin m) F) (R : Matrix (Fin m) (Fin nQ) F) (v : Fin nQ → F)
    {r : Fin m → F} (hr : r ∉ Submodule.span F (Set.range M)) :
    (encodeDist M R v).map (fun P ↦ r ⬝ᵥ P) = PMF.uniformOfFintype F := by
  obtain ⟨z, hz, hrz⟩ := exists_ker_dotProduct_one_of_not_mem_span hr
  apply eq_uniformOfFintype_of_map_add
  intro c
  have hker : ∀ u : Fin m → F, M *ᵥ (u + c • z) = M *ᵥ u := fun u ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, smul_zero, add_zero]
  have hshift : ∀ u : Fin m → F,
      R *ᵥ v + ((u + c • z) - R *ᵥ (M *ᵥ (u + c • z))) =
        (R *ᵥ v + (u - R *ᵥ (M *ᵥ u))) + c • z := fun u ↦ by
    rw [hker u]
    abel
  simp only [encodeDist, PMF.map_comp]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight (c • z)), PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, Equiv.coe_addRight, hshift, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hrz, mul_one]

/-- **Exact uniformity of randomized OKVS decoding outside the row space**: if
`RowOutsideSpan O keys x`, then for EVERY right inverse `R` and EVERY encoded value vector `v`,
decoding `P ← encodeDist (O.rowMatrix keys) R v` at `x` is exactly uniform on `F`. -/
theorem encodeDist_decode_eq_uniform_of_rowOutsideSpan [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K F m) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F) (v : Fin nQ → F)
    {x : K} (hx : RowOutsideSpan O keys x) :
    (encodeDist (O.rowMatrix keys) R v).map (fun P ↦ O.decode P x) = PMF.uniformOfFintype F :=
  encodeDist_dotProduct_uniform_of_not_mem_span (O.rowMatrix keys) R v hx

/-- Exact bad-OKVS probability (`ENNReal` form): under `RowOutsideSpan O keys x`, the event
`O.decode P x = h` occurs with probability exactly `|F|⁻¹`. -/
theorem encodeDist_decode_eq_toOuterMeasure [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K F m) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F) (v : Fin nQ → F)
    {x : K} (hx : RowOutsideSpan O keys x) (h : F) :
    (encodeDist (O.rowMatrix keys) R v).toOuterMeasure {P | O.decode P x = h} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : {P | O.decode P x = h} = (fun P ↦ O.decode P x) ⁻¹' {h} := by
    ext P
    simp
  rw [hset, ← PMF.toOuterMeasure_map_apply,
    encodeDist_decode_eq_uniform_of_rowOutsideSpan O keys R v hx,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- **Exact bad-OKVS probability (`ℝ` form)**: under `RowOutsideSpan O keys x`, for every target
`h : F`, `Pr_{P ← encodeDist}[O.decode P x = h] = 1 / |F|`. -/
theorem encodeDist_decode_eq_prob_eq [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K F m) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F) (v : Fin nQ → F)
    {x : K} (hx : RowOutsideSpan O keys x) (h : F) :
    ((encodeDist (O.rowMatrix keys) R v).toOuterMeasure {P | O.decode P x = h}).toReal =
      (1 : ℝ) / Fintype.card F := by
  rw [encodeDist_decode_eq_toOuterMeasure O keys R v hx h, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Slack Vandermonde OKVS (`n_Q ≤ m`) has full row rank at any `n_Q` distinct keys. -/
theorem vandermondeOKVS_surjective_of_le {m nQ : ℕ} {keys : Fin nQ → F}
    (hkeys : Function.Injective keys) (hnm : nQ ≤ m) :
    Function.Surjective ((vandermondeOKVS F m).rowMatrix keys).mulVec := by
  refine surjective_mulVec_of_det_submatrix_ne_zero _ (Fin.castLE hnm) ?_
  have hsub : ((vandermondeOKVS F m).rowMatrix keys).submatrix id (Fin.castLE hnm) =
      Matrix.vandermonde keys := by
    ext i j
    simp [vandermondeOKVS, LinearOKVS.rowMatrix, Matrix.vandermonde]
  rw [hsub]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hkeys

/-- Slack Vandermonde OKVS (`n_Q ≤ m`) admits a right inverse at any `n_Q` distinct keys. -/
theorem vandermondeOKVS_exists_rightInv_of_le {m nQ : ℕ} {keys : Fin nQ → F}
    (hkeys : Function.Injective keys) (hnm : nQ ≤ m) :
    ∃ R : Matrix (Fin m) (Fin nQ) F, (vandermondeOKVS F m).rowMatrix keys * R = 1 :=
  (exists_rightInv_of_rowRank _).mp (vandermondeOKVS_surjective_of_le hkeys hnm)

private theorem vandermondeOKVS_decode_coeff {m : ℕ} (p : Polynomial F) (hp : p.natDegree < m)
    (k : F) :
    (vandermondeOKVS F m).decode (fun j : Fin m ↦ p.coeff j.val) k = p.eval k := by
  simp only [LinearOKVS.decode_def, vandermondeOKVS]
  rw [Polynomial.eval_eq_sum_range' hp, Fin.sum_univ_eq_sum_range (fun j ↦ k ^ j * p.coeff j) m]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Slack Vandermonde satisfies `RowOutsideSpan` unconditionally**: for `n_Q + 1 ≤ m` and any
`x ∉ Set.range keys`, `RowOutsideSpan (vandermondeOKVS F m) keys x` holds. -/
theorem vandermondeOKVS_rowOutsideSpan {m nQ : ℕ} {keys : Fin nQ → F}
    (hm : nQ + 1 ≤ m) {x : F} (hx : x ∉ Set.range keys) :
    RowOutsideSpan (vandermondeOKVS F m) keys x := by
  rw [rowOutsideSpan_iff_exists_ker_decode_one]
  let p : Polynomial F := ∏ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i))
  have hdeg : p.natDegree < m := by
    calc p.natDegree
        ≤ ∑ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = nQ := by simp
      _ < m := by omega
  have hpx : p.eval x ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq ↦ hx ⟨i, heq.symm⟩
  let z : Fin m → F := (p.eval x)⁻¹ • fun j : Fin m ↦ p.coeff j.val
  refine ⟨z, ?_, ?_⟩
  · funext i
    change (vandermondeOKVS F m).decode z (keys i) = 0
    rw [LinearOKVS.decode_smul, vandermondeOKVS_decode_coeff p hdeg (keys i)]
    have h0 : p.eval (keys i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [h0]
  · rw [LinearOKVS.decode_smul, vandermondeOKVS_decode_coeff p hdeg x, inv_mul_cancel₀ hpx]

/-- **Slack Vandermonde pairwise-difference independence**: for `n_Q + 2 ≤ m` and distinct keys
`x₁ ≠ x₂` with `x₁ ∉ Set.range keys`, the row difference `row x₁ - row x₂` lies outside the row
space of `keys`. -/
theorem vandermondeOKVS_diff_not_mem_span {m nQ : ℕ} {keys : Fin nQ → F}
    (hm : nQ + 2 ≤ m) {x₁ x₂ : F} (hne : x₁ ≠ x₂) (hx₁ : x₁ ∉ Set.range keys) :
    (vandermondeOKVS F m).row x₁ - (vandermondeOKVS F m).row x₂ ∉
      Submodule.span F (Set.range ((vandermondeOKVS F m).rowMatrix keys)) := by
  let q : Polynomial F :=
    (Polynomial.X - Polynomial.C x₂) * ∏ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i))
  have hdeg : q.natDegree < m := by
    have hpdeg : (∏ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i))).natDegree ≤ nQ := by
      calc (∏ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i))).natDegree
          ≤ ∑ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = nQ := by simp
    calc q.natDegree
        ≤ (Polynomial.X - Polynomial.C x₂).natDegree +
            (∏ i : Fin nQ, (Polynomial.X - Polynomial.C (keys i))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + nQ := by rw [Polynomial.natDegree_X_sub_C]; omega
      _ < m := by omega
  have hqx₁ : q.eval x₁ ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine mul_ne_zero (sub_ne_zero.mpr hne) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun heq ↦ hx₁ ⟨i, heq.symm⟩
  have hqx₂ : q.eval x₂ = 0 := by simp [q]
  let c : Fin m → F := fun j ↦ q.coeff j.val
  intro hmem
  let φ : (Fin m → F) →ₗ[F] F :=
    { toFun := fun r ↦ r ⬝ᵥ c
      map_add' := fun r₁ r₂ ↦ add_dotProduct r₁ r₂ c
      map_smul' := fun s r ↦ smul_dotProduct s r c }
  have hle : Submodule.span F (Set.range ((vandermondeOKVS F m).rowMatrix keys)) ≤
      LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (vandermondeOKVS F m).decode c (keys i) = 0
    rw [vandermondeOKVS_decode_coeff q hdeg (keys i), Polynomial.eval_mul, Polynomial.eval_prod]
    simp [Finset.prod_eq_zero (Finset.mem_univ i)]
  have h0 : φ ((vandermondeOKVS F m).row x₁ - (vandermondeOKVS F m).row x₂) = 0 := hle hmem
  have hval : φ ((vandermondeOKVS F m).row x₁ - (vandermondeOKVS F m).row x₂) = q.eval x₁ := by
    change ((vandermondeOKVS F m).row x₁ - (vandermondeOKVS F m).row x₂) ⬝ᵥ c = q.eval x₁
    rw [sub_dotProduct, ← LinearOKVS.decode_eq_dotProduct, ← LinearOKVS.decode_eq_dotProduct,
      vandermondeOKVS_decode_coeff q hdeg x₁, vandermondeOKVS_decode_coeff q hdeg x₂, hqx₂,
      sub_zero]
  exact hqx₁ (hval.symm.trans h0)

/-- Shared single-VOLE execution distribution `(P, c)` sampling ONE randomized OKVS store `P` and
ONE length-`m` VOLE correlation `c ← voleIdealDist F m`. -/
@[expose] noncomputable def singleVOLEExecDist [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F) :
    PMF ((Fin m → F) × VOLECorrelation F m) :=
  (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P ↦
    (voleIdealDist F m).map fun c ↦ (P, c)

private theorem dotProduct_uniform_of_ne_zero [Fintype F] {m : ℕ} {a : Fin m → F} (ha : a ≠ 0) :
    (PMF.uniformOfFintype (Fin m → F)).map (fun v ↦ a ⬝ᵥ v) = PMF.uniformOfFintype F := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  apply eq_uniformOfFintype_of_map_add
  intro t
  set s : Fin m → F := Pi.single j₀ (t / a j₀)
  have hfun : ((· + t) ∘ fun v : Fin m → F ↦ a ⬝ᵥ v) =
      (fun v ↦ a ⬝ᵥ v) ∘ (Equiv.addRight s) := by
    funext v
    simp only [Function.comp_apply, Equiv.coe_addRight, dotProduct_add, s, dotProduct_single,
      mul_div_cancel₀ _ hj₀]
  rw [PMF.map_comp, hfun, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-- **Exact pairwise VOLE-OPRF cross-collision probability**: for ANY store `P` and keys `x, y`
with `O.row x ≠ O.row y`, `senderOPRF O H c P x = receiverOPRF O c y` with probability `1 / |F|`
over `c ← voleIdealDist F m`. -/
theorem voleIdealDist_collision_prob [Fintype F] {m : ℕ} (O : LinearOKVS K F m) (H : K → F)
    (P : Fin m → F) {x y : K} (hrow : O.row x ≠ O.row y) :
    (voleIdealDist F m).toOuterMeasure
        {c | senderOPRF O H c P x = receiverOPRF O c y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let g : VOLECorrelation F m → F := fun c ↦ senderOPRF O H c P x - receiverOPRF O c y
  have hmap : (voleIdealDist F m).map g = PMF.uniformOfFintype F := by
    have h1 : (voleIdealDist F m).map g =
        (PMF.uniformOfFintype (Fin m → F)).bind fun u ↦
          (PMF.uniformOfFintype F).bind fun Δ ↦
            (PMF.uniformOfFintype (Fin m → F)).map fun v ↦ g (voleSample u v Δ) := by
      simp only [voleIdealDist, pmf_norm, PMF.map]
      refine congrArg _ (funext fun u ↦ ?_)
      rw [PMF.bind_comm]
    have h2 : ∀ (u : Fin m → F) (Δ : F),
        (PMF.uniformOfFintype (Fin m → F)).map (fun v ↦ g (voleSample u v Δ)) =
          PMF.uniformOfFintype F := fun u Δ ↦ by
      have hfun : (fun v : Fin m → F ↦ g (voleSample u v Δ)) =
          (Equiv.addRight (Δ * (O.decode P x - H x))) ∘ (fun v ↦ (O.row x - O.row y) ⬝ᵥ v) := by
        funext v
        simp only [g, Function.comp_apply, Equiv.coe_addRight,
          senderOPRF_eq O H (valid_voleSample u v Δ), receiverOPRF, voleSample_v, voleSample_delta,
          LinearOKVS.decode_eq_dotProduct, sub_dotProduct]
        ring
      rw [hfun, ← PMF.map_comp, dotProduct_uniform_of_ne_zero (sub_ne_zero.mpr hrow),
        PMF.uniformOfFintype_map_equiv]
    simp only [h1, h2, PMF.bind_const]
  have hset : {c | senderOPRF O H c P x = receiverOPRF O c y} = g ⁻¹' {0} := by
    ext c
    simp [g, sub_eq_zero]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- **Exact pairwise sender-OPRF self-collision probability**: for ANY store `P` and keys `x₁, x₂`
with `O.row x₁ ≠ O.row x₂`, `senderOPRF O H c P x₁ = senderOPRF O H c P x₂` with probability
`1 / |F|` over `c ← voleIdealDist F m`. -/
theorem voleIdealDist_sender_self_collision_prob [Fintype F] {m : ℕ} (O : LinearOKVS K F m)
    (H : K → F) (P : Fin m → F) {x₁ x₂ : K} (hrow : O.row x₁ ≠ O.row x₂) :
    (voleIdealDist F m).toOuterMeasure
        {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let g : VOLECorrelation F m → F := fun c ↦ senderOPRF O H c P x₁ - senderOPRF O H c P x₂
  have hmap : (voleIdealDist F m).map g = PMF.uniformOfFintype F := by
    have h1 : (voleIdealDist F m).map g =
        (PMF.uniformOfFintype (Fin m → F)).bind fun u ↦
          (PMF.uniformOfFintype F).bind fun Δ ↦
            (PMF.uniformOfFintype (Fin m → F)).map fun v ↦ g (voleSample u v Δ) := by
      simp only [voleIdealDist, pmf_norm, PMF.map]
      refine congrArg _ (funext fun u ↦ ?_)
      rw [PMF.bind_comm]
    have h2 : ∀ (u : Fin m → F) (Δ : F),
        (PMF.uniformOfFintype (Fin m → F)).map (fun v ↦ g (voleSample u v Δ)) =
          PMF.uniformOfFintype F := fun u Δ ↦ by
      let c0 : F := Δ * ((O.decode P x₁ - H x₁) - (O.decode P x₂ - H x₂))
      have hfun : (fun v : Fin m → F ↦ g (voleSample u v Δ)) =
          (Equiv.addRight c0) ∘ (fun v ↦ (O.row x₁ - O.row x₂) ⬝ᵥ v) := by
        funext v
        simp only [g, c0, Function.comp_apply, Equiv.coe_addRight,
          senderOPRF_eq O H (valid_voleSample u v Δ), receiverOPRF, voleSample_v, voleSample_delta,
          LinearOKVS.decode_eq_dotProduct, sub_dotProduct]
        ring
      rw [hfun, ← PMF.map_comp, dotProduct_uniform_of_ne_zero (sub_ne_zero.mpr hrow),
        PMF.uniformOfFintype_map_equiv]
    simp only [h1, h2, PMF.bind_const]
  have hset : {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} = g ⁻¹' {0} := by
    ext c
    simp [g, sub_eq_zero]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- Convexity of statistical distance across a common first-stage distribution `p`. -/
theorem dist_bind_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f g : α → PMF β) :
    dist (p.bind f) (p.bind g) ≤ ∑ a, (p a).toReal * dist (f a) (g a) := by
  have hf : p.bind f = (p.bind fun a ↦ (f a).map (a, ·)).map Prod.snd := by
    simp [pmf_norm, PMF.map_id]
  have hg : p.bind g = (p.bind fun a ↦ (g a).map (a, ·)).map Prod.snd := by
    simp [pmf_norm, PMF.map_id]
  rw [hf, hg, ← PMF.dist_bind_pair]
  exact PMF.dist_map_le _ _ Prod.snd

/-- **Single-VOLE unmatched OPRF closeness to uniform (NO `hsep` hypothesis!)**: over ONE
randomized slack OKVS store `P ← encodeDist (O.rowMatrix keys) R (H ∘ keys)` and ONE length-`m`
VOLE correlation `c ← voleIdealDist F m`, for any key `x` with `RowOutsideSpan O keys x`, the
joint law of `(P, c.senderView, senderOPRF O H c P x)` is within `1 / |F|` of replacing the OPRF
output with an independent uniform element of `F`. -/
theorem singleVOLE_unmatched_oprf_closeTo_uniform [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F)
    {x : K} (hx : RowOutsideSpan O keys x) :
    dist ((singleVOLEExecDist O H keys R).map fun p ↦
            (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x))
        ((singleVOLEExecDist O H keys R).bind fun p ↦
          (PMF.uniformOfFintype F).map fun r ↦ (p.1, p.2.senderView, r)) ≤
      (1 : ℝ) / Fintype.card F := by
  classical
  let base : PMF ((Fin m → F) × (Fin m → F) × (Fin m → F)) :=
    (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P ↦
      (PMF.uniformOfFintype (Fin m → F)).bind fun u ↦
        (PMF.uniformOfFintype (Fin m → F)).map fun v ↦ (P, u, v)
  let reassoc : (((Fin m → F) × (Fin m → F) × (Fin m → F)) × F) →
      (Fin m → F) × ((Fin m → F) × (Fin m → F)) × F := fun q ↦ (q.1.1, q.1.2, q.2)
  have hreal : (singleVOLEExecDist O H keys R).map
        (fun p ↦ (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x)) =
      (base.bind fun t ↦
        ((PMF.uniformOfFintype F).map fun Δ ↦ senderOPRF O H (voleSample t.2.1 t.2.2 Δ) t.1 x).map
          (t, ·)).map reassoc := by
    simp only [singleVOLEExecDist, base, voleIdealDist, reassoc, pmf_norm]
    rfl
  have hideal : (singleVOLEExecDist O H keys R).bind (fun p ↦
        (PMF.uniformOfFintype F).map fun r ↦ (p.1, p.2.senderView, r)) =
      (base.bind fun t ↦ (PMF.uniformOfFintype F).map (t, ·)).map reassoc := by
    simp only [singleVOLEExecDist, base, voleIdealDist, reassoc, pmf_norm,
      VOLECorrelation.senderView, voleSample_u, voleSample_v, PMF.bind_const]
  rw [hreal, hideal]
  refine (PMF.dist_map_le _ _ reassoc).trans ?_
  rw [PMF.dist_bind_pair]
  have hterm : ∀ t : (Fin m → F) × (Fin m → F) × (Fin m → F),
      (base t).toReal * dist
        ((PMF.uniformOfFintype F).map fun Δ ↦ senderOPRF O H (voleSample t.2.1 t.2.2 Δ) t.1 x)
        (PMF.uniformOfFintype F) ≤
      (base t).toReal * if O.decode t.1 x = H x then 1 else 0 := fun t ↦ by
    by_cases hbad : O.decode t.1 x = H x
    · simp only [hbad, ↓reduceIte, mul_one]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.dist_le_one _ _)
    · rw [senderOPRF_uniform O H t.2.1 t.2.2 t.1 hbad]
      simp [hbad]
  calc ∑ t, (base t).toReal * dist _ (PMF.uniformOfFintype F)
      ≤ ∑ t, (base t).toReal * if O.decode t.1 x = H x then 1 else 0 :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (base.toOuterMeasure {t | O.decode t.1 x = H x}).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : O.decode t.1 x = H x <;> simp [h]
    _ = ((encodeDist (O.rowMatrix keys) R (H ∘ keys)).toOuterMeasure
          {P | O.decode P x = H x}).toReal := by
        have hfst : base.map Prod.fst = encodeDist (O.rowMatrix keys) R (H ∘ keys) := by
          simp only [base, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
        rw [← hfst, PMF.toOuterMeasure_map_apply]
        rfl
    _ = (1 : ℝ) / Fintype.card F :=
        encodeDist_decode_eq_prob_eq O keys R (H ∘ keys) hx (H x)

omit [Field F] in
/-- Splitting a uniform function `F → Tag` on an injective `nX`-tuple `oprfX` disjoint from
`Set.range oprfY` makes `H₂ ∘ oprfX` exactly uniform and independent of `H₂ ∘ oprfY`. -/
private theorem uniform_ro_split_of_inj_disjoint {Tag : Type*} [Fintype F] [DecidableEq F]
    [Fintype Tag] [Nonempty Tag] {nQ nX : ℕ} {oprfY : Fin nQ → F} {oprfX : Fin nX → F}
    (hinj : Function.Injective oprfX) (hdisj : ∀ a j, oprfX a ≠ oprfY j) :
    (PMF.uniformOfFintype (F → Tag)).map (fun H₂ ↦ (fun j ↦ H₂ (oprfY j), fun a ↦ H₂ (oprfX a))) =
      (PMF.uniformOfFintype (F → Tag)).bind fun H₂ ↦
        (PMF.uniformOfFintype (Fin nX → Tag)).map fun r ↦ (fun j ↦ H₂ (oprfY j), r) := by
  classical
  let S : Finset F := Finset.univ.image oprfX
  let e : (F → Tag) ≃ (Fin nX → Tag) × ({z : F // z ∉ S} → Tag) :=
    { toFun := fun H₂ ↦ (fun a ↦ H₂ (oprfX a), fun z ↦ H₂ z.1)
      invFun := fun p z ↦
        if h : ∃ a, oprfX a = z then p.1 h.choose else p.2 ⟨z, by
          intro hS; obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hS; exact h ⟨a, ha⟩⟩
      left_inv := fun H₂ ↦ funext fun z ↦ by
        by_cases h : ∃ a, oprfX a = z
        · simp [h, h.choose_spec]
        · simp [h]
      right_inv := fun ⟨r, g⟩ ↦ Prod.ext
        (funext fun a ↦ by
          have hex : ∃ a', oprfX a' = oprfX a := ⟨a, rfl⟩
          simp only [hex, ↓reduceDIte]
          exact congrArg r (hinj hex.choose_spec))
        (funext fun ⟨z, hz⟩ ↦ by
          have hnot : ¬ ∃ a, oprfX a = z := fun ⟨a, ha⟩ ↦
            hz (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
          simp [hnot]) }
  have hYnot : ∀ j : Fin nQ, oprfY j ∉ S := fun j hS ↦ by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hS
    exact hdisj a j ha
  have hLHS : (PMF.uniformOfFintype (F → Tag)).map
        (fun H₂ ↦ (fun j ↦ H₂ (oprfY j), fun a ↦ H₂ (oprfX a))) =
      (PMF.uniformOfFintype ((Fin nX → Tag) × ({z : F // z ∉ S} → Tag))).map
        (fun p ↦ (fun j ↦ p.2 ⟨oprfY j, hYnot j⟩, p.1)) := by
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    rfl
  have hRHS : (PMF.uniformOfFintype (F → Tag)).bind (fun H₂ ↦
        (PMF.uniformOfFintype (Fin nX → Tag)).map fun r ↦ (fun j ↦ H₂ (oprfY j), r)) =
      (PMF.uniformOfFintype ((Fin nX → Tag) × ({z : F // z ∉ S} → Tag))).map
        (fun p ↦ (fun j ↦ p.2 ⟨oprfY j, hYnot j⟩, p.1)) := by
    conv_rhs => rw [← PMF.uniformOfFintype_prod (α := Fin nX → Tag) (β := {z : F // z ∉ S} → Tag)]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e.symm]
    simp only [pmf_norm, PMF.map]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r ↦ ?_)
    have hproj : ((PMF.uniformOfFintype ((Fin nX → Tag) × ({z : F // z ∉ S} → Tag))).map
        Prod.snd) = PMF.uniformOfFintype ({z : F // z ∉ S} → Tag) :=
      PMF.uniformOfFintype_prod_map_snd
    have heq : (fun p : (Fin nX → Tag) × ({z : F // z ∉ S} → Tag) ↦
          PMF.pure (fun j ↦ (e.symm p) (oprfY j), r)) =
        (fun g : {z : F // z ∉ S} → Tag ↦ PMF.pure (fun j ↦ g ⟨oprfY j, hYnot j⟩, r)) ∘
          Prod.snd := by
      funext ⟨r', g⟩
      congr 1
      refine Prod.ext (funext fun j ↦ ?_) rfl
      have hnot : ¬ ∃ a, oprfX a = oprfY j := fun ⟨a, ha⟩ ↦ hdisj a j ha
      simp [e, hnot]
    change (PMF.uniformOfFintype ((Fin nX → Tag) × ({z : F // z ∉ S} → Tag))).bind
        (fun p ↦ PMF.pure (fun j ↦ (e.symm p) (oprfY j), r)) = _
    rw [heq, ← PMF.bind_map, hproj]
  rw [hLHS, hRHS]

private theorem card_fin_lt_pairs (nX : ℕ) :
    (Finset.univ.filter fun q : Fin nX × Fin nX ↦ q.1 < q.2).card = nX.choose 2 := by
  have hbij : (Finset.univ.filter fun q : Fin nX × Fin nX ↦ q.1 < q.2).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin nX))).card := by
    refine Finset.card_bij (fun q _ ↦ {q.1, q.2}) ?_ ?_ ?_
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
      have h2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
      have hmem1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin nX)) := heq ▸ Finset.mem_insert_self _ _
      have hmem2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin nX)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exact absurd (h11.trans h21.symm) h1.ne
      · exact Prod.ext h11 h22
      · omega
      · exact absurd (h12.trans h22.symm) h1.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem voleIdealDist_multiKey_bad_le [Fintype F] {m nQ nX : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (keys : Fin nQ → K) (P : Fin m → F)
    (xs : Fin nX → K) (hspan : ∀ a, RowOutsideSpan O keys (xs a))
    (hpair : ∀ a b : Fin nX, a ≠ b → O.row (xs a) ≠ O.row (xs b)) :
    (voleIdealDist F m).toOuterMeasure
        {c | (∃ a j, senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)) ∨
          (∃ a b : Fin nX, a < b ∧
            senderOPRF O H c P (xs a) = senderOPRF O H c P (xs b))} ≤
      ((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let E₁ : Set (VOLECorrelation F m) :=
    ⋃ a : Fin nX, ⋃ j : Fin nQ, {c | senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)}
  let pairs : Finset (Fin nX × Fin nX) := Finset.univ.filter fun q ↦ q.1 < q.2
  let E₂ : Set (VOLECorrelation F m) :=
    ⋃ q ∈ pairs, {c | senderOPRF O H c P (xs q.1) = senderOPRF O H c P (xs q.2)}
  have hsub : {c | (∃ a j, senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)) ∨
        (∃ a b : Fin nX, a < b ∧ senderOPRF O H c P (xs a) = senderOPRF O H c P (xs b))} ⊆
      E₁ ∪ E₂ := by
    rintro c (⟨a, j, h⟩ | ⟨a, b, hlt, h⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, h⟩⟩)
  have hE₁ : (voleIdealDist F m).toOuterMeasure E₁ ≤
      ((nX * nQ : ℕ) : ℝ≥0∞) / Fintype.card F := by
    calc (voleIdealDist F m).toOuterMeasure E₁
        ≤ ∑ a : Fin nX, ∑ j : Fin nQ, (voleIdealDist F m).toOuterMeasure
            {c | senderOPRF O H c P (xs a) = receiverOPRF O c (keys j)} :=
          (MeasureTheory.measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun a _ ↦ MeasureTheory.measure_iUnion_fintype_le _ _)
      _ = ∑ _a : Fin nX, ∑ _j : Fin nQ, (Fintype.card F : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
            voleIdealDist_collision_prob O H P fun heq ↦
              hspan a (heq ▸ Submodule.subset_span ⟨j, rfl⟩)
      _ = ((nX * nQ : ℕ) : ℝ≥0∞) / Fintype.card F := by
          simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]
  have hE₂ : (voleIdealDist F m).toOuterMeasure E₂ ≤
      ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
    calc (voleIdealDist F m).toOuterMeasure E₂
        ≤ ∑ q ∈ pairs, (voleIdealDist F m).toOuterMeasure
            {c | senderOPRF O H c P (xs q.1) = senderOPRF O H c P (xs q.2)} :=
          MeasureTheory.measure_biUnion_finset_le pairs _
      _ = ∑ _q ∈ pairs, (Fintype.card F : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun q hq ↦
            voleIdealDist_sender_self_collision_prob O H P
              (hpair q.1 q.2 (Finset.mem_filter.mp hq).2.ne)
      _ = ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
          simp [Finset.sum_const, pairs, card_fin_lt_pairs, div_eq_mul_inv]
  calc (voleIdealDist F m).toOuterMeasure _
      ≤ (voleIdealDist F m).toOuterMeasure (E₁ ∪ E₂) :=
        (voleIdealDist F m).toOuterMeasure.mono hsub
    _ ≤ (voleIdealDist F m).toOuterMeasure E₁ + (voleIdealDist F m).toOuterMeasure E₂ :=
        MeasureTheory.measure_union_le E₁ E₂
    _ ≤ ((nX * nQ : ℕ) : ℝ≥0∞) / Fintype.card F +
          ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := add_le_add hE₁ hE₂
    _ = ((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [← ENNReal.add_div, Nat.cast_add]

private theorem singleVOLE_multiKey_bad_le [Fintype F] {m nQ nX : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F)
    (xs : Fin nX → K) (hspan : ∀ a, RowOutsideSpan O keys (xs a))
    (hpair : ∀ a b : Fin nX, a ≠ b → O.row (xs a) ≠ O.row (xs b)) :
    (singleVOLEExecDist O H keys R).toOuterMeasure
        {p | (∃ a j, senderOPRF O H p.2 p.1 (xs a) = receiverOPRF O p.2 (keys j)) ∨
          (∃ a b : Fin nX, a < b ∧
            senderOPRF O H p.2 p.1 (xs a) = senderOPRF O H p.2 p.1 (xs b))} ≤
      ((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [singleVOLEExecDist, PMF.toOuterMeasure_bind_apply]
  have hP : ∀ P : Fin m → F,
      ((voleIdealDist F m).map fun c ↦ (P, c)).toOuterMeasure
          {p | (∃ a j, senderOPRF O H p.2 p.1 (xs a) = receiverOPRF O p.2 (keys j)) ∨
            (∃ a b : Fin nX, a < b ∧
              senderOPRF O H p.2 p.1 (xs a) = senderOPRF O H p.2 p.1 (xs b))} ≤
        ((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := fun P ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    exact voleIdealDist_multiKey_bad_le O H keys P xs hspan hpair
  calc ∑' P, encodeDist (O.rowMatrix keys) R (H ∘ keys) P * _
      ≤ ∑' P, encodeDist (O.rowMatrix keys) R (H ∘ keys) P *
          (((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
        tsum_le_tsum fun P ↦ mul_le_mul_right (hP P) _
    _ = ((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Multi-key single-VOLE OPRF with outer random oracle `H₂ : F → Tag`**: using ONE single
length-`m` VOLE correlation `c ← voleIdealDist F m` and ONE slack OKVS store `P`, for ANY `nX`
unmatched keys `xs : Fin nX → K` with `RowOutsideSpan O keys (xs a)` and pairwise distinct rows,
the `nX` tags `H₂ (senderOPRF c P (xs a))` are within `(n_X * n_Q + n_X.choose 2) / |F|` of `n_X`
independent uniform tags in `Tag`, jointly with `(P, c.senderView, H₂ ∘ receiverOPRF ∘ keys)`. -/
theorem singleVOLE_multiKey_ro_closeTo_uniform {Tag : Type*} [Fintype F] [DecidableEq F]
    [Fintype Tag] [Nonempty Tag] {m nQ nX : ℕ}
    (O : LinearOKVS K F m) (H : K → F) (keys : Fin nQ → K) (R : Matrix (Fin m) (Fin nQ) F)
    (xs : Fin nX → K) (hspan : ∀ a, RowOutsideSpan O keys (xs a))
    (hpair : ∀ a b : Fin nX, a ≠ b → O.row (xs a) ≠ O.row (xs b)) :
    dist ((singleVOLEExecDist O H keys R).bind fun p ↦
          (PMF.uniformOfFintype (F → Tag)).map fun H₂ ↦
            (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)),
              fun a ↦ H₂ (senderOPRF O H p.2 p.1 (xs a))))
        ((singleVOLEExecDist O H keys R).bind fun p ↦
          (PMF.uniformOfFintype (F → Tag)).bind fun H₂ ↦
            (PMF.uniformOfFintype (Fin nX → Tag)).map fun r ↦
              (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)), r)) ≤
      ((nX * nQ + nX.choose 2 : ℕ) : ℝ) / Fintype.card F := by
  let Bad : (Fin m → F) × VOLECorrelation F m → Prop := fun p ↦
    (∃ a j, senderOPRF O H p.2 p.1 (xs a) = receiverOPRF O p.2 (keys j)) ∨
      (∃ a b : Fin nX, a < b ∧ senderOPRF O H p.2 p.1 (xs a) = senderOPRF O H p.2 p.1 (xs b))
  have hstep := dist_bind_le_sum (singleVOLEExecDist O H keys R)
    (fun p ↦ (PMF.uniformOfFintype (F → Tag)).map fun H₂ ↦
      (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)),
        fun a ↦ H₂ (senderOPRF O H p.2 p.1 (xs a))))
    (fun p ↦ (PMF.uniformOfFintype (F → Tag)).bind fun H₂ ↦
      (PMF.uniformOfFintype (Fin nX → Tag)).map fun r ↦
        (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)), r))
  have hgood : ∀ p, ¬ Bad p →
      dist ((PMF.uniformOfFintype (F → Tag)).map fun H₂ ↦
            (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)),
              fun a ↦ H₂ (senderOPRF O H p.2 p.1 (xs a))))
          ((PMF.uniformOfFintype (F → Tag)).bind fun H₂ ↦
            (PMF.uniformOfFintype (Fin nX → Tag)).map fun r ↦
              (p.1, p.2.senderView, fun j ↦ H₂ (receiverOPRF O p.2 (keys j)), r)) = 0 := by
    intro p hp
    simp only [Bad, not_or, not_exists, not_and] at hp
    have hinj : Function.Injective (fun a ↦ senderOPRF O H p.2 p.1 (xs a)) := fun a b hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hp.2 a b hlt)
      · rfl
      · exact absurd hab.symm (hp.2 b a hgt)
    have hsplit := congrArg
      (PMF.map fun q : (Fin nQ → Tag) × (Fin nX → Tag) ↦ (p.1, p.2.senderView, q.1, q.2))
      (uniform_ro_split_of_inj_disjoint (Tag := Tag) hinj hp.1)
    simp only [PMF.map_comp, PMF.map_bind] at hsplit
    exact hsplit ▸ dist_self _
  have htop : (((nX * nQ + nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F) ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by simp)).ne
  have hbad_real : ((singleVOLEExecDist O H keys R).toOuterMeasure {p | Bad p}).toReal ≤
      ((nX * nQ + nX.choose 2 : ℕ) : ℝ) / Fintype.card F := by
    have h := ENNReal.toReal_mono htop (singleVOLE_multiKey_bad_le O H keys R xs hspan hpair)
    rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
  refine hstep.trans (le_trans ?_ hbad_real)
  rw [PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hbad : Bad p
  · simp only [Set.mem_ofPred_eq, hbad, ↓reduceIte]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.dist_le_one _ _)
  · simp [hbad, hgood p hbad]

end SlackOKVS

/-! ### 4. Concrete non-vacuity witnesses (Layers 1–3) -/

section Witnesses

private local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- **Concrete witness #1 (`witness_randomizedOKVS_slack_F17`)**: `vandermondeOKVS (ZMod 17) 4`
with `keys = ![1, 2]` (`n_Q = 2 < m = 4`, genuine slack `2`, non-singleton kernel of cardinality
`17 ^ 2 = 289`) and unmatched key `x = 3`: verifies `RowOutsideSpan`, `Pr[decode P 3 = H 3] =
1 / 17`, and `singleVOLE_unmatched_oprf_closeTo_uniform` bound `≤ 1 / 17 < 1` (zero `hsep`!). -/
theorem witness_randomizedOKVS_slack_F17 :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : LinearOKVS (ZMod 17) (ZMod 17) 4 := vandermondeOKVS (ZMod 17) 4
    let keys : Fin 2 → ZMod 17 := ![1, 2]
    let H : ZMod 17 → ZMod 17 := fun k ↦ k ^ 2
    ∃ R : Matrix (Fin 4) (Fin 2) (ZMod 17),
      O.rowMatrix keys * R = 1 ∧
      RowOutsideSpan O keys 3 ∧
      Fintype.card {z : Fin 4 → ZMod 17 // O.rowMatrix keys *ᵥ z = 0} = 289 ∧
      ((encodeDist (O.rowMatrix keys) R (H ∘ keys)).toOuterMeasure
        {P | O.decode P 3 = H 3}).toReal = 1 / 17 ∧
      dist ((singleVOLEExecDist O H keys R).map fun p ↦
            (p.1, p.2.senderView, senderOPRF O H p.2 p.1 3))
          ((singleVOLEExecDist O H keys R).bind fun p ↦
            (PMF.uniformOfFintype (ZMod 17)).map fun r ↦ (p.1, p.2.senderView, r)) ≤ 1 / 17 ∧
      (1 : ℝ) / 17 < 1 := by
  intro O keys H
  have hinj : Function.Injective keys := by decide
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv_of_le (F := ZMod 17) (m := 4) hinj (by omega)
  have hnot : (3 : ZMod 17) ∉ Set.range keys := by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)
  have hspan : RowOutsideSpan O keys 3 := vandermondeOKVS_rowOutsideSpan (by omega) hnot
  have hprob : ((encodeDist (O.rowMatrix keys) R (H ∘ keys)).toOuterMeasure
      {P | O.decode P 3 = H 3}).toReal = 1 / 17 := by
    simpa [ZMod.card] using encodeDist_decode_eq_prob_eq O keys R (H ∘ keys) hspan (H 3)
  have hdist : dist ((singleVOLEExecDist O H keys R).map fun p ↦
        (p.1, p.2.senderView, senderOPRF O H p.2 p.1 3))
      ((singleVOLEExecDist O H keys R).bind fun p ↦
        (PMF.uniformOfFintype (ZMod 17)).map fun r ↦ (p.1, p.2.senderView, r)) ≤ 1 / 17 := by
    simpa [ZMod.card] using singleVOLE_unmatched_oprf_closeTo_uniform O H keys R hspan
  have hker : Fintype.card {z : Fin 4 → ZMod 17 // O.rowMatrix keys *ᵥ z = 0} = 289 := by
    let e : (ZMod 17 × ZMod 17) ≃ {z : Fin 4 → ZMod 17 // O.rowMatrix keys *ᵥ z = 0} :=
      { toFun := fun ⟨c, d⟩ ↦
          ⟨![2 * c + 6 * d, -(3 * c + 7 * d), c, d], by
            funext i
            fin_cases i <;> simp [O, keys, vandermondeOKVS, LinearOKVS.rowMatrix, Matrix.mulVec,
              dotProduct, Fin.sum_univ_four] <;> ring⟩
        invFun := fun z ↦ (z.1 2, z.1 3)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨z, hz⟩ ↦ by
          apply Subtype.ext
          have h0 := congrFun hz 0
          have h1 := congrFun hz 1
          simp only [O, keys, vandermondeOKVS, LinearOKVS.rowMatrix, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, Pi.zero_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
            one_mul] at h0 h1
          have h3 : (3 : Fin 4).val = 3 := rfl
          rw [h3] at h0 h1
          have hz1 : z 1 = -(3 * z 2 + 7 * z 3) := by linear_combination h1 - h0
          have hz0 : z 0 = 2 * z 2 + 6 * z 3 := by linear_combination h0 - hz1
          funext j
          fin_cases j <;> simp [hz0, hz1] }
    rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  exact ⟨R, hR, hspan, hker, hprob, hdist, by norm_num⟩

/-- **Concrete witness #3 (`witness_spatialCellOnly_leaks_3delta`)**: at `d = 1, δ = 1`,
`X = ![ ![0] ]` and `Y = ![ ![3] ]` satisfy `Y 0 ∉ fuzzyInter` yet `Y 0 ∈ cellInter`, with
distinguishing advantage `1`. -/
theorem witness_spatialCellOnly_leaks_3delta :
    let X : Fin 1 → Fin 1 → ℤ := ![ ![(0 : ℤ)] ]
    let Y : Fin 1 → Fin 1 → ℤ := ![ ![(3 : ℤ)] ]
    IsSeparated 1 X ∧
      distLinf (X 0) (Y 0) = 3 ∧
      Y 0 ∉ fuzzyInter 1 X Y ∧
      Y 0 ∈ cellInter 1 X Y ∧
      dist (PMF.pure (decide (Y 0 ∈ cellInter 1 X Y)))
        (PMF.pure (decide (Y 0 ∈ fuzzyInter 1 X Y))) = 1 := by
  intro X Y
  have hX : X = fun _ _ ↦ (0 : ℤ) := by
    funext i j
    fin_cases i
    fin_cases j
    rfl
  have hY : Y = fun _ _ ↦ (3 * (1 : ℕ) : ℤ) := by
    funext i j
    fin_cases i
    fin_cases j
    rfl
  rw [hX, hY]
  simpa using spatialCellOnly_leaks_threeDelta (d := 1) (δ := 1) (by omega) (by omega)

end Witnesses

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware
