module

public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.Basic
public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.VOLEPSI
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.Prime

/-!
# Structure-Aware Private Set Intersection and Spatial Hashing

Structure-aware private set intersection (`sa-PSI`) [GarimellaRS2022] intersects a receiver's
unstructured set `Y` with a sender's structured set `S = ⋃ᵢ Sᵢ` (such as metric balls around
`2δ`-separated centers) with cost scaling in the description size rather than `|S|`.

This module formalizes four layers over an arbitrary finite field `F` under standard Lean axioms:

1. **Metric balls & `2δ`-separation.** `distLinf`, `distL1`, `ballLinf δ c` (of cardinality
   `(2 * δ + 1) ^ d`), `ballL1 δ c ⊆ ballLinf δ c`, `disjoint_balls_of_separated`, and the
   sharpness guard `exists_overlap_of_dist_eq_two_mul` at distance `2 * δ`.
2. **GRS '22 spatial hashing.** Axis-aligned grid cells `gridCell w x i = x i / w` (`Int.ediv`,
   `w = 2 * δ + 1`) have diameter `≤ 2 * δ`, giving zero bucket overflows on `2δ`-separated sets
   (`gridCell_injective_of_separated`), while every query point `y` has a cover `cellCoverLinf δ y`
   of size `≤ 2 ^ d` (`card_cellCoverLinf_le`) covering `L_∞` and `L_1` neighbors
   (`mem_cellCoverLinf_of_distLinf_le`, `mem_cellCoverLinf_of_distL1_le`).
3. **Structure-aware OKVS.** `StructureAwareEncoder` encodes per-set constant values `v i` over
   disjoint sets `S` via `LinearOKVS` (`encodeConst_correct`), instantiated on disjoint `L_∞` balls
   and on the `n_X` distinct spatial cells (`spatialCellEncode_correct`,
   `spatialCellEncode_uniform`).
4. **`sa-PSI` over `VOLEPSI`.** Over a shared `encodeDist` + `voleIdealDist` distribution:
   zero false negatives (`saPSI_correct_subset`, `spatialSaPSI_correct_subset`), false-positive
   bounds `≤ n_X * n_Y / |F|` and `≤ n_X * n_Y * 2 ^ d / |F|` (`saPSI_falsePositive_le`,
   `spatialSaPSI_falsePositive_le_pow`), exact zero-error receiver privacy
   (`saPSI_receiver_private`, `saPSISingle_receiver_private`, `saPSI_receiver_private_world`,
   `spatialSaPSI_receiver_private`), and semi-honest sender simulation (`saPSI_sender_sim_le`,
   `spatialSaPSI_sender_sim_le`).

## Main definitions

* `distLinf`, `distL1`, `ballLinf`, `ballL1`, `IsSeparated`: lattice metrics, balls, separation.
* `gridCell`, `coordCells`, `cellCoverLinf`, `queryCells`: spatial hashing and cell covers.
* `StructureAwareEncoder`, `StructureAwareEncoder.encodeConst`: structure-aware linear OKVS.
* `structInter`, `fuzzyInter`, `cellInter`: structured, fuzzy `L_∞`, and spatial-cell intersections.
* `voleBatchDist`, `saPSISingleDist`, `saPSIExecDist`, `saPSIOutput`, `spatialSaPSIOutput`,
  `voleBatchRealViewDist`, `voleBatchSimViewDist`: shared distributions, outputs, and simulators.

## Main results

* `disjoint_balls_of_separated`, `exists_overlap_of_dist_eq_two_mul`: disjointness & sharpness.
* `gridCell_injective_of_separated`, `mem_cellCoverLinf_of_distLinf_le`,
  `mem_cellCoverLinf_of_distL1_le`, `card_cellCoverLinf_le`: zero-overflow hashing & `2 ^ d` cover.
* `StructureAwareEncoder.encodeConst_correct`, `spatialCellEncode_correct`,
  `spatialCellEncode_uniform`: correctness & obliviousness of structure-aware OKVS.
* `saPSI_correct_subset`, `saPSI_falsePositive_le`, `saPSI_receiver_private`,
  `saPSI_sender_sim_le`: abstract `sa-PSI` correctness, FP bound, privacy, and simulation.
* `spatialSaPSI_correct_subset`, `spatialSaPSI_falsePositive_le`,
  `spatialSaPSI_falsePositive_le_pow`, `spatialSaPSI_receiver_private`,
  `spatialSaPSI_sender_sim_le`: spatial-cell `sa-PSI` with `n_X` keys and `≤ 2 ^ d * n_Y` queries.
* `witness_grs22_d2_delta1_F17`: concrete non-vacuity witness at `d = 2, δ = 1, w = 3, F = ZMod 17`.

## Implementation notes

* `gridCell` uses `Int.ediv` (`/`), partitioning `ℤ` into width-`2δ` cells uniformly for all
  `δ : ℕ` (including `δ = 0`) and negative coordinates.
* Spatial-cell matching (`cellInter δ X Y`) is a sound candidate filter (`fuzzyInter ⊆ cellInter`);
  both the exact candidate error `cellInter` and `fuzzyInter ⊆ cellInter` are stated explicitly,
  while ball-level `StructureAwareEncoder` mode recovers exact `fuzzyInter`.
* `voleBatchDist` provides independent `voleIdealDist F m` correlations per sender key (each
  marginal equals `voleIdealDist F m`) for full joint multi-key view simulation, alongside direct
  single-VOLE bridges to `VOLEPSI`.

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
        rw [show x i - z i = (x i - y i) + (y i - z i) by ring]; exact Int.natAbs_add_le _ _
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
  rw [Finset.mem_Icc]; omega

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
    have := distLinf_triangle (X i) z (X j); omega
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
  · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
  · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
  · intro hdisj
    refine Finset.disjoint_left.mp hdisj (?_ : (fun _ ↦ (δ : ℤ)) ∈ ballLinf δ (fun _ ↦ 0)) ?_
    · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega
    · rw [mem_ballLinf_iff, distLinf_le_iff]; intro _; omega

end MetricBalls

/-! ### 2. GRS '22 spatial hashing -/

section SpatialHashing

variable {d nX nY : ℕ}

/-- Spatial hashing grid cell of width `w`: divides each integer coordinate by `w` using Euclidean
division (`Int.ediv`), so for `w = 2 * δ + 1` every cell has `L_∞` diameter `2 * δ`. -/
@[expose] def gridCell (w : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ x i / (w : ℤ)

/-- Two points mapped to the same cell of width `2 * δ + 1` have `L_∞` distance at most `2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x = gridCell (2 * δ + 1) y) :
    distLinf x y ≤ 2 * δ := by
  rw [distLinf_le_iff]
  intro i
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hi : x i / w = y i / w := congrFun h i
  have hw : 0 < w := by positivity
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have hxm := Int.mul_ediv_add_emod (x i) w
  have hym := Int.mul_ediv_add_emod (y i) w
  have hdiff : x i - y i = x i % w - y i % w := by linear_combination -hxm + hym + w * hi
  have hx0 := Int.emod_nonneg (x i) hw.ne'
  have hy0 := Int.emod_nonneg (y i) hw.ne'
  have hxw := Int.emod_lt_of_pos (x i) hw
  have hyw := Int.emod_lt_of_pos (y i) hw
  omega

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

end SpatialHashing

/-! ### 3. Structure-aware OKVS encoder -/

section StructureAwareOKVS

variable {K F : Type*} [Field F]

/-- Canonical enumeration of the elements of a finite set `s : Finset K`. -/
noncomputable def finsetKeys (s : Finset K) : Fin s.card → K :=
  fun idx ↦ (s.equivFin.symm idx).val

/-- `finsetKeys s` is always injective. -/
theorem finsetKeys_injective (s : Finset K) : Function.Injective (finsetKeys s) :=
  fun _ _ h ↦ s.equivFin.symm.injective (Subtype.ext h)

/-- The image of `finsetKeys s` is `s`. -/
theorem image_finsetKeys [DecidableEq K] (s : Finset K) : Finset.univ.image (finsetKeys s) = s := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, finsetKeys]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).2, fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp⟩⟩

/-- Every element of `s` appears in `finsetKeys s`. -/
theorem mem_finsetKeys_iff (s : Finset K) (k : K) :
    (∃ idx : Fin s.card, finsetKeys s idx = k) ↔ k ∈ s :=
  ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).2,
    fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp [finsetKeys]⟩⟩

/-- Any finite set `s : Finset F` of cardinality `n` admits a right inverse for
`vandermondeOKVS F n` on `finsetKeys s`. -/
theorem vandermonde_exists_rightInv_of_card_eq {n : ℕ} {s : Finset F} (hcard : s.card = n) :
    ∃ R : Matrix (Fin n) (Fin s.card) F,
      (vandermondeOKVS F n).rowMatrix (finsetKeys s) * R = 1 := by
  let e : Fin n ≃ Fin s.card := finCongr hcard.symm
  have hinj : Function.Injective (finsetKeys s ∘ e) := (finsetKeys_injective s).comp e.injective
  obtain ⟨R', hR'⟩ := (exists_rightInv_of_rowRank _).mp (vandermondeOKVS_surjective hinj)
  refine ⟨R'.submatrix id e.symm, ?_⟩
  ext i j
  have h := congrFun (congrFun hR' (e.symm i)) (e.symm j)
  simpa [Matrix.mul_apply, Matrix.one_apply, LinearOKVS.rowMatrix_apply,
    Function.comp_apply] using h

variable [DecidableEq K]

/-- The union of a finite family of key sets `S : Fin nS → Finset K`. -/
@[expose] def unionFinset {nS : ℕ} (S : Fin nS → Finset K) : Finset K :=
  Finset.univ.biUnion S

/-- Canonical enumeration of the union `⋃ i, S i`. -/
noncomputable def unionKeys {nS : ℕ} (S : Fin nS → Finset K) : Fin (unionFinset S).card → K :=
  finsetKeys (unionFinset S)

/-- `unionKeys S` is injective. -/
theorem unionKeys_injective {nS : ℕ} (S : Fin nS → Finset K) :
    Function.Injective (unionKeys S) :=
  finsetKeys_injective (unionFinset S)

/-- Expand per-set constant values `v : Fin nS → α` to the enumerated union `unionKeys S`. -/
noncomputable def expandConst {α : Type*} {nS : ℕ} (S : Fin nS → Finset K) (v : Fin nS → α) :
    Fin (unionFinset S).card → α :=
  fun idx ↦ v (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).2).choose

/-- When `S` is pairwise disjoint, `expandConst S v` evaluates to `v i` at every key in `S i`. -/
theorem expandConst_apply_of_mem {α : Type*} {nS : ℕ} {S : Fin nS → Finset K}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (v : Fin nS → α)
    {i : Fin nS} {idx : Fin (unionFinset S).card} (hk : unionKeys S idx ∈ S i) :
    expandConst S v idx = v i := by
  unfold expandConst
  set j := (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).2).choose
  have hj : unionKeys S idx ∈ S j :=
    (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).2).choose_spec.2
  exact congrArg v (by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) hj hk)

/-- A **structure-aware OKVS encoder** over pairwise disjoint sets `S : Fin nS → Finset K`: a
`LinearOKVS K F m` together with a right inverse `rightInv` of its row matrix on `⋃ i, S i`. -/
structure StructureAwareEncoder (K F : Type*) [Field F] [DecidableEq K]
    (m nS : ℕ) (S : Fin nS → Finset K) where
  /-- The underlying linear OKVS. -/
  okvs : LinearOKVS K F m
  /-- Right inverse of `okvs.rowMatrix (unionKeys S)`. -/
  rightInv : Matrix (Fin m) (Fin (unionFinset S).card) F
  /-- Right-inverse specification guaranteeing exact decoding on every key in `⋃ i, S i`. -/
  rightInv_spec : okvs.rowMatrix (unionKeys S) * rightInv = 1

namespace StructureAwareEncoder

variable {m nS : ℕ} {S : Fin nS → Finset K}

/-- Randomized affine-fiber encoding of per-set constant values `v : Fin nS → F` on `S`. -/
noncomputable def encodeConst [Fintype F] (E : StructureAwareEncoder K F m nS S)
    (v : Fin nS → F) : PMF (Fin m → F) :=
  encodeDist (E.okvs.rowMatrix (unionKeys S)) E.rightInv (expandConst S v)

/-- **Correctness of constant-per-set structure-aware encoding**: when `S` is pairwise disjoint,
every store in the support of `E.encodeConst v` decodes to `v i` at every key `k ∈ S i`. -/
theorem encodeConst_correct [Fintype F] (E : StructureAwareEncoder K F m nS S)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (v : Fin nS → F)
    {P : Fin m → F} (hP : P ∈ (E.encodeConst v).support) {i : Fin nS} {k : K} (hk : k ∈ S i) :
    E.okvs.decode P k = v i := by
  obtain ⟨idx, hidx⟩ := (mem_finsetKeys_iff (unionFinset S) k).mpr
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩)
  have hidx' : unionKeys S idx = k := hidx
  rw [← hidx', encodeDist_correct E.okvs (unionKeys S) E.rightInv_spec (expandConst S v) P hP idx]
  exact expandConst_apply_of_mem hdisj v (hidx'.symm ▸ hk)

/-- **Perfect obliviousness on the union**: encoding uniform values on `unionKeys S` is uniform. -/
theorem encodeDist_uniform_on_union [Fintype F] (E : StructureAwareEncoder K F m nS S) :
    (PMF.uniformOfFintype (Fin (unionFinset S).card → F)).bind
        (encodeDist (E.okvs.rowMatrix (unionKeys S)) E.rightInv) =
      PMF.uniformOfFintype (Fin m → F) :=
  encodeDist_uniform_of_uniform_values (E.okvs.rowMatrix (unionKeys S)) E.rightInv

end StructureAwareEncoder

/-- Public indicator linear OKVS over a finite key universe `D : Finset K`. -/
noncomputable def indicatorOKVS (D : Finset K) : LinearOKVS K F D.card where
  row k j := if finsetKeys D j = k then 1 else 0

/-- Any family `S : Fin nS → Finset K` contained in a finite key universe `D` admits a concrete
`StructureAwareEncoder` backed by `indicatorOKVS D`. -/
noncomputable def indicatorEncoder {nS : ℕ} (D : Finset K) (S : Fin nS → Finset K)
    (hSD : unionFinset S ⊆ D) : StructureAwareEncoder K F D.card nS S where
  okvs := indicatorOKVS D
  rightInv := ((indicatorOKVS D).rowMatrix (unionKeys S))ᵀ
  rightInv_spec := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearOKVS.rowMatrix_apply, indicatorOKVS,
      Matrix.one_apply]
    obtain ⟨idx, hidx⟩ := (mem_finsetKeys_iff D (unionKeys S i)).mpr
      (hSD ((unionFinset S).equivFin.symm i).2)
    rw [Finset.sum_eq_single idx]
    · by_cases hij : i = j
      · subst hij; simp [hidx]
      · have hne : unionKeys S i ≠ unionKeys S j := fun h ↦ hij (unionKeys_injective S h)
        simp [hidx, hne, hij]
    · intro k _ hki
      have hne : finsetKeys D k ≠ unionKeys S i := fun h ↦
        hki (finsetKeys_injective D (h.trans hidx.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h

/-- Decoding the deterministic store `rightInv *ᵥ expandConst S v` of `indicatorEncoder` at any
key outside `⋃ i, S i` yields `0`. -/
theorem indicatorEncoder_decode_zero_of_not_mem {nS : ℕ} (D : Finset K) (S : Fin nS → Finset K)
    (hSD : unionFinset S ⊆ D) (v : Fin nS → F) {k : K} (hk : k ∉ unionFinset S) :
    (indicatorEncoder (F := F) D S hSD).okvs.decode
        ((indicatorEncoder (F := F) D S hSD).rightInv *ᵥ expandConst S v) k = 0 := by
  rw [LinearOKVS.decode_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [indicatorEncoder, indicatorOKVS, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    LinearOKVS.rowMatrix_apply]
  split_ifs with hjk
  · rw [one_mul]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hne : finsetKeys D j ≠ unionKeys S idx := by
      rw [hjk]; intro heq; exact hk (heq ▸ ((unionFinset S).equivFin.symm idx).2)
    simp [hne]
  · simp

/-- **Ball-level structure-aware OKVS correctness**: for `2δ`-separated centers `X`, any
`StructureAwareEncoder` on `fun i ↦ ballLinf δ (X i)` decodes to `v i` on `ballLinf δ (X i)`. -/
theorem ballEncoder_encodeConst_correct [Fintype F] {d m nX : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (E : StructureAwareEncoder (Fin d → ℤ) F m nX (fun i ↦ ballLinf δ (X i)))
    (v : Fin nX → F) {P : Fin m → F} (hP : P ∈ (E.encodeConst v).support)
    {i : Fin nX} {y : Fin d → ℤ} (hy : distLinf (X i) y ≤ δ) :
    E.okvs.decode P y = v i :=
  E.encodeConst_correct (disjoint_balls_of_separated hX) v hP
    (by rw [mem_ballLinf_iff, distLinf_comm]; exact hy)

/-- **Spatial-cell OKVS correctness**: encoding `v : Fin nX → F` on the `n_X` distinct grid cells
`gridCell (2 * δ + 1) (X i)` requires only `n_X` OKVS constraints. -/
theorem spatialCellEncode_correct [Fintype F] {d m nX : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (X : Fin nX → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin nX) F}
    (hR : O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i)) * R = 1)
    (v : Fin nX → F) {P : Fin m → F}
    (hP : P ∈ (encodeDist (O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i))) R v).support)
    (i : Fin nX) :
    O.decode P (gridCell (2 * δ + 1) (X i)) = v i :=
  encodeDist_correct O (fun j ↦ gridCell (2 * δ + 1) (X j)) hR v P hP i

/-- **Spatial-cell OKVS obliviousness**: encoding uniformly random per-cell values `v : Fin nX → F`
on `gridCell (2 * δ + 1) ∘ X` produces an exactly uniform store on `Fin m → F`. -/
theorem spatialCellEncode_uniform [Fintype F] {d m nX : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (X : Fin nX → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin nX) F) :
    (PMF.uniformOfFintype (Fin nX → F)).bind
        (encodeDist (O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i))) R) =
      PMF.uniformOfFintype (Fin m → F) :=
  encodeDist_uniform_of_uniform_values _ R

end StructureAwareOKVS

/-! ### 4. Structure-aware PSI (`sa-PSI`) over `VOLEPSI` -/

section SAPSI

variable {K K' F : Type*} [Field F]

/-! #### 4.1. Shared VOLE-batch primitives and simulation core -/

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

private theorem toOuterMeasure_bind_le {α β : Type*} (μ : PMF α) (κ : α → PMF β) (s : Set β)
    {C : ℝ≥0∞} (hC : ∀ a ∈ μ.support, (κ a).toOuterMeasure s ≤ C) :
    (μ.bind κ).toOuterMeasure s ≤ C := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (κ a).toOuterMeasure s
      ≤ ∑' a, μ a * C := tsum_le_tsum fun a ↦ by
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_right (hC a ha) _
        · rw [(μ.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]
    _ = (∑' a, μ a) * C := ENNReal.tsum_mul_right
    _ = C := by rw [μ.tsum_coe, one_mul]

private theorem toOuterMeasure_mono_on_support {α : Type*} (μ : PMF α) {s t : Set α}
    (h : ∀ x ∈ μ.support, x ∈ s → x ∈ t) :
    μ.toOuterMeasure s ≤ μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · by_cases hs : x ∈ s
    · simp [hs, h x hx hs]
    · simp [hs]
  · classical
    have h0 : μ x = 0 := (μ.apply_eq_zero_iff x).mpr hx
    rw [Set.indicator_apply, Set.indicator_apply, h0]; simp

private theorem toReal_le_div_of_toOuterMeasure_le {G α : Type*} [Fintype G] [Nonempty G]
    (μ : PMF α) {s : Set α} {N : ℕ} (h : μ.toOuterMeasure s ≤ (N : ℝ≥0∞) / Fintype.card G) :
    (μ.toOuterMeasure s).toReal ≤ (N : ℝ) / Fintype.card G := by
  have htop : ((N : ℝ≥0∞) / Fintype.card G) ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top N) (by simp)).ne
  simpa [ENNReal.toReal_div] using ENNReal.toReal_mono htop h

private theorem bind_congr_on_support {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · simp [(μ.apply_eq_zero_iff a).mpr ha]

/-- Statistical distance between two deterministic pairings over a shared distribution `D` is at
most the probability that the two functions disagree. -/
theorem dist_map_pair_le_toOuterMeasure_ne {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) (f g : α → β) :
    dist (D.map fun x ↦ (x, f x)) (D.map fun x ↦ (x, g x)) ≤
      (D.toOuterMeasure {x | f x ≠ g x}).toReal := by
  classical
  have hf : (D.map fun x ↦ (x, f x)) = D.bind fun x ↦ (PMF.pure (f x)).map (x, ·) := by
    simp [PMF.map, Function.comp_def]
  have hg : (D.map fun x ↦ (x, g x)) = D.bind fun x ↦ (PMF.pure (g x)).map (x, ·) := by
    simp [PMF.map, Function.comp_def]
  rw [hf, hg, PMF.dist_bind_pair, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hfg : f x = g x
  · simp [hfg]
  · have hmem : x ∈ {x | f x ≠ g x} := hfg
    rw [ite_eq_left hmem]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (PMF.dist_le_one (PMF.pure (f x)) (PMF.pure (g x)))

/-- **Exact pairwise VOLE-OPRF collision probability under `voleIdealDist`**: for ANY store `P` and
any keys `x, y` with distinct OKVS rows (`O.row x ≠ O.row y`), the sender and receiver OPRF values
collide with probability exactly `1 / |F|` over `c ← voleIdealDist F m`. -/
theorem voleIdealDist_collision_prob [Fintype F] {m : ℕ} (O : LinearOKVS K' F m) (H : K' → F)
    (P : Fin m → F) {x y : K'} (hrow : O.row x ≠ O.row y) :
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
    ext c; simp [g, sub_eq_zero]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- Independent batch of `nX` ideal VOLE correlations of length `m` over `F`, each marginally
distributed as `voleIdealDist F m`. -/
@[expose] noncomputable def voleBatchDist (F : Type*) [Field F] [Fintype F] (m nX : ℕ) :
    PMF (Fin nX → VOLECorrelation F m) := do
  let u ← PMF.uniformOfFintype (Fin nX → Fin m → F)
  let v ← PMF.uniformOfFintype (Fin nX → Fin m → F)
  let delta ← PMF.uniformOfFintype (Fin nX → F)
  return fun a ↦ voleSample (u a) (v a) (delta a)

/-- Every tuple in the support of `voleBatchDist` consists of valid VOLE correlations. -/
theorem valid_of_mem_support_voleBatchDist [Fintype F] {m nX : ℕ}
    {cs : Fin nX → VOLECorrelation F m} (hcs : cs ∈ (voleBatchDist F m nX).support) (a : Fin nX) :
    (cs a).Valid := by
  simp only [voleBatchDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcs
  obtain ⟨u, -, v, -, delta, -, rfl⟩ := hcs
  exact valid_voleSample (u a) (v a) (delta a)

private theorem uniformOfFintype_pi_map_eval {α : Type*} [Fintype α] [Nonempty α] {nX : ℕ}
    (a : Fin nX) :
    (PMF.uniformOfFintype (Fin nX → α)).map (fun f ↦ f a) = PMF.uniformOfFintype α := by
  have heq : (fun f : Fin nX → α ↦ f a) =
      Prod.fst ∘ (Equiv.piSplitAt a (fun _ : Fin nX ↦ α)) := rfl
  rw [heq, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod_map_fst]

private theorem uniformOfFintype_pi_bind_eval {α β : Type*} [Fintype α] [Nonempty α] {nX : ℕ}
    (a : Fin nX) (κ : α → PMF β) :
    (PMF.uniformOfFintype (Fin nX → α)).bind (fun f ↦ κ (f a)) =
      (PMF.uniformOfFintype α).bind κ := by
  conv_rhs => rw [← uniformOfFintype_pi_map_eval (nX := nX) a]
  rw [PMF.bind_map]
  rfl

/-- Every coordinate marginal of `voleBatchDist F m nX` is exactly `voleIdealDist F m`. -/
theorem voleBatchDist_map_eval [Fintype F] {m nX : ℕ} (a : Fin nX) :
    (voleBatchDist F m nX).map (fun cs ↦ cs a) = voleIdealDist F m := by
  simp only [voleBatchDist, voleIdealDist, pmf_norm]
  refine (uniformOfFintype_pi_bind_eval a fun ua ↦
      (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun v ↦
        (PMF.uniformOfFintype (Fin nX → F)).bind fun d ↦
          PMF.pure (voleSample ua (v a) (d a))).trans ?_
  refine congrArg _ (funext fun ua ↦ ?_)
  refine (uniformOfFintype_pi_bind_eval a fun va ↦
      (PMF.uniformOfFintype (Fin nX → F)).bind fun d ↦
        PMF.pure (voleSample ua va (d a))).trans ?_
  refine congrArg _ (funext fun va ↦ ?_)
  exact uniformOfFintype_pi_bind_eval a fun da ↦ PMF.pure (voleSample ua va da)

private theorem uniformOfFintype_bind_bind_pure (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a ↦ (PMF.uniformOfFintype β).bind fun b ↦
      PMF.pure (a, b)) = PMF.uniformOfFintype (α × β) := by
  rw [← PMF.uniformOfFintype_prod]; rfl

/-- **Exact batch receiver privacy (fixed store)**: under `voleBatchDist`, the sender's combined
view `fun a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)` is exactly uniform. -/
theorem voleBatchDist_map_senderView [Fintype F] {m nX : ℕ} (P : Fin m → F) :
    (voleBatchDist F m nX).map
        (fun cs a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  set U := PMF.uniformOfFintype (Fin nX → Fin m → F)
  set D := PMF.uniformOfFintype (Fin nX → F)
  have h1 : (voleBatchDist F m nX).map
        (fun cs a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦
        PMF.pure (fun a ↦ ((Δ a, fun i ↦ u a i * Δ a + v a i), P - u a)) := by
    simp only [voleBatchDist, pmf_norm]
    refine congrArg _ (funext fun u ↦ ?_); rw [PMF.bind_comm]; rfl
  have h2 : ∀ (u : Fin nX → Fin m → F) (Δ : Fin nX → F),
      (U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, fun i ↦ u a i * Δ a + v a i), P - u a))) =
      U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), P - u a)) := fun u Δ ↦
    PMF.uniformOfFintype_bind_equiv (Equiv.addLeft fun a i ↦ u a i * Δ a)
      (fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), P - u a)))
  have h3 : (U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦
        PMF.pure (fun a ↦ ((Δ a, v a), P - u a))) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), u a)) :=
    PMF.uniformOfFintype_bind_sub_left (fun _ ↦ P)
      (fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), u a)))
  rw [h1]; simp only [h2]; rw [h3]
  let e : ((Fin nX → F) × (Fin nX → Fin m → F)) × (Fin nX → Fin m → F) ≃
      (Fin nX → (F × (Fin m → F)) × (Fin m → F)) :=
    { toFun := fun p a ↦ ((p.1.1 a, p.1.2 a), p.2 a)
      invFun := fun f ↦ ((fun a ↦ (f a).1.1, fun a ↦ (f a).1.2), fun a ↦ (f a).2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← PMF.uniformOfFintype_map_equiv e,
    ← uniformOfFintype_bind_bind_pure ((Fin nX → F) × (Fin nX → Fin m → F)) (Fin nX → Fin m → F),
    ← uniformOfFintype_bind_bind_pure (Fin nX → F) (Fin nX → Fin m → F)]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, e]
  rw [PMF.bind_comm]; refine congrArg _ (funext fun Δ ↦ ?_); rw [PMF.bind_comm]; rfl

/-- Shared single-VOLE execution distribution `(P, c)` sampling `encodeDist` and `voleIdealDist`. -/
@[expose] noncomputable def saPSISingleDist [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F) :
    PMF ((Fin m → F) × VOLECorrelation F m) :=
  (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).bind fun P ↦
    (voleIdealDist F m).map fun c ↦ (P, c)

/-- Shared batch-VOLE execution distribution `(P, cs)` sampling `encodeDist` and `voleBatchDist`. -/
@[expose] noncomputable def saPSIExecDist [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (nX : ℕ) : PMF ((Fin m → F) × (Fin nX → VOLECorrelation F m)) :=
  (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).bind fun P ↦
    (voleBatchDist F m nX).map fun cs ↦ (P, cs)

/-- Every `(P, cs)` in the support of `saPSIExecDist` decodes to `H` on `keysY` and has valid VOLE
correlations. -/
theorem saPSIExecDist_support_spec [Fintype F] {m nQ nX : ℕ}
    {O : LinearOKVS K' F m} {H : K' → F} {keysY : Fin nQ → K'} {R : Matrix (Fin m) (Fin nQ) F}
    (hR : O.rowMatrix keysY * R = 1) {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H keysY R nX).support) :
    (∀ j, O.decode p.1 (keysY j) = H (keysY j)) ∧ ∀ a, (p.2 a).Valid := by
  simp only [saPSIExecDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨P, hP, cs, hcs, heq⟩ := hp
  cases heq
  exact ⟨encodeDist_correct O keysY hR (H ∘ keysY) P hP, valid_of_mem_support_voleBatchDist hcs⟩

/-- Generic union bound over `saPSIExecDist` for pairwise OPRF collisions at distinct OKVS rows. -/
private theorem saPSIExecDist_collision_union_le [Fintype F] {m nQ nX nB : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (x : Fin nX → K') (y : Fin nB → K') (Bad : Fin nX → Fin nB → Prop)
    (hrow : ∀ a b, Bad a b → O.row (x a) ≠ O.row (y b)) :
    (saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | ∃ a b, Bad a b ∧ senderOPRF O H (p.2 a) p.1 (x a) = receiverOPRF O (p.2 a) (y b)} ≤
      ((nX * nB : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine toOuterMeasure_bind_le _ _ _ fun P _ ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun cs : Fin nX → VOLECorrelation F m ↦ (P, cs)) ⁻¹'
      {p : (Fin m → F) × (Fin nX → VOLECorrelation F m) | ∃ a b, Bad a b ∧
        senderOPRF O H (p.2 a) p.1 (x a) = receiverOPRF O (p.2 a) (y b)} =
      ⋃ a : Fin nX, ⋃ b : Fin nB, {cs | Bad a b ∧
        senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)} := by
    ext cs; simp
  rw [hset]
  calc _ ≤ ∑ a : Fin nX, (voleBatchDist F m nX).toOuterMeasure
        (⋃ b : Fin nB, {cs | Bad a b ∧
          senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)}) :=
      MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin nX, ∑ _b : Fin nB, (Fintype.card F : ℝ≥0∞)⁻¹ :=
      Finset.sum_le_sum fun a _ ↦
        (MeasureTheory.measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
          by_cases hbad : Bad a b
          · have hcoll := voleIdealDist_collision_prob O H P (hrow a b hbad)
            rw [← voleBatchDist_map_eval (F := F) (m := m) (nX := nX) a,
              PMF.toOuterMeasure_map_apply] at hcoll
            rw [← hcoll]
            exact (voleBatchDist F m nX).toOuterMeasure.mono fun cs hcs ↦ hcs.2
          · have hemp : {cs : Fin nX → VOLECorrelation F m | Bad a b ∧
                senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)} = ∅ := by
              ext cs; simp [hbad]
            simp [hemp])
    _ = ((nX * nB : ℕ) : ℝ≥0∞) / Fintype.card F := by
      simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]

/-- Match-indicator oracle for the ideal simulator: keeps a key iff it lies in `image keysY`. -/
@[expose] def matchOption [DecidableEq K'] {nQ : ℕ} (keysY : Fin nQ → K') (k : K') : Option K' :=
  if k ∈ Finset.univ.image keysY then some k else none

/-- Simulated sender message vector built solely from `matchMap`, receiver VOLE vectors `v`, and
fresh independent uniform masks `r` on non-matches. -/
@[expose] def simSenderMsg {m nX : ℕ} (O : LinearOKVS K' F m) (matchMap : Fin nX → Option K')
    (v : Fin nX → Fin m → F) (r : Fin nX → F) : Fin nX → F :=
  fun a ↦ match matchMap a with
    | some k => O.decode (v a) k
    | none => r a

/-- Receiver's view type in batch VOLE-PSI: store `P`, VOLE shares `(u, v)`, and messages `msg`. -/
abbrev SaPSIReceiverView (F : Type*) (m nX : ℕ) :=
  (Fin m → F) × (Fin nX → (Fin m → F) × (Fin m → F)) × (Fin nX → F)

/-- Real receiver view distribution extracted from `saPSIExecDist`. -/
noncomputable def voleBatchRealViewDist [Fintype F] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysX : Fin nX → K') (keysY : Fin nQ → K')
    (R : Matrix (Fin m) (Fin nQ) F) : PMF (SaPSIReceiverView F m nX) :=
  (saPSIExecDist O H keysY R nX).map fun p ↦
    (p.1, fun a ↦ (p.2 a).senderView, fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a))

/-- Ideal simulator for the receiver's view: uses only `(P, u, v)` and `matchMap` (erasing all
unmatched sender keys to `none`, where independent uniform masks are sampled). -/
noncomputable def voleBatchSimViewDist [Fintype F] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (matchMap : Fin nX → Option K') : PMF (SaPSIReceiverView F m nX) :=
  (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).bind fun P ↦
    (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun u ↦
      (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun v_vec ↦
        (PMF.uniformOfFintype (Fin nX → F)).map fun r ↦
          (P, fun a ↦ (u a, v_vec a), simSenderMsg O matchMap v_vec r)

/-- **Exact simulation of the receiver's view** (`dist = 0`) under `saPSIExecDist`. -/
theorem voleBatch_receiverView_eq_sim [Fintype F] [DecidableEq K'] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysX : Fin nX → K') (keysY : Fin nQ → K')
    {R : Matrix (Fin m) (Fin nQ) F} (hR : O.rowMatrix keysY * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).support,
      ∀ a, keysX a ∉ Finset.univ.image keysY → O.decode P (keysX a) ≠ H (keysX a)) :
    voleBatchRealViewDist O H keysX keysY R =
      voleBatchSimViewDist O H keysY R (matchOption keysY ∘ keysX) := by
  unfold voleBatchRealViewDist voleBatchSimViewDist saPSIExecDist
  rw [PMF.map_bind]
  refine bind_congr_on_support _ fun P hP ↦ ?_
  have hP_mem := encodeDist_correct O keysY hR (H ∘ keysY) P hP
  simp only [voleBatchDist, pmf_norm]
  refine congrArg _ (funext fun u ↦ congrArg _ (funext fun v ↦ ?_))
  let e : (Fin nX → F) ≃ (Fin nX → F) := Equiv.piCongrRight fun a ↦
    if h : keysX a ∈ Finset.univ.image keysY then Equiv.refl F
    else (Equiv.mulRight₀ (O.decode P (keysX a) - H (keysX a))
      (sub_ne_zero.mpr (hsep P hP a h))).trans (Equiv.addLeft (O.decode (v a) (keysX a)))
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  simp only [PMF.map]
  refine congrArg _ (funext fun delta ↦ congrArg PMF.pure ?_)
  refine Prod.ext rfl (Prod.ext rfl (funext fun a ↦ ?_))
  simp only [Function.comp_apply, simSenderMsg, matchOption]
  by_cases ha : keysX a ∈ Finset.univ.image keysY
  · simp only [ha, ↓reduceIte]
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
    rw [← hj]
    exact voleOPRF_eq_on_mem O H (valid_voleSample (u a) (v a) (delta a)) hP_mem j
  · rw [senderOPRF_eq O H (valid_voleSample (u a) (v a) (delta a))]
    have ha' : ¬ ∃ j, keysY j = keysX a := by simpa using ha
    simp [ha, ha', e, receiverOPRF]

/-- Generic sender-simulation distance bound from view equality and output disagreement bound. -/
private theorem voleBatch_sender_sim_of_ne_le [Fintype F] [DecidableEq K'] [DecidableEq K]
    {m nX nQ nY : ℕ} {O : LinearOKVS K' F m} {H : K' → F} {keysX : Fin nX → K'}
    {keysY : Fin nQ → K'} {R : Matrix (Fin m) (Fin nQ) F}
    (hR : O.rowMatrix keysY * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).support,
      ∀ a, keysX a ∉ Finset.univ.image keysY → O.decode P (keysX a) ≠ H (keysX a))
    (Y : Fin nY → K) (outOfView : SaPSIReceiverView F m nX → Finset K) (ideal : Finset K)
    {B : ℝ}
    (hfp : ((saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | outOfView (p.1, fun a ↦ (p.2 a).senderView,
          fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a)) ≠ ideal}).toReal ≤ B) :
    dist ((voleBatchRealViewDist O H keysX keysY R).map fun view ↦
          (view, fun b : Fin nY ↦ decide (Y b ∈ outOfView view)))
        ((voleBatchSimViewDist O H keysY R (matchOption keysY ∘ keysX)).map fun view ↦
          (view, fun b : Fin nY ↦ decide (Y b ∈ ideal))) ≤ B := by
  rw [← voleBatch_receiverView_eq_sim O H keysX keysY hR hsep]
  refine (dist_map_pair_le_toOuterMeasure_ne _ _ _).trans ?_
  have hmono : ((voleBatchRealViewDist O H keysX keysY R).toOuterMeasure
      {view | (fun b : Fin nY ↦ decide (Y b ∈ outOfView view)) ≠
        (fun b : Fin nY ↦ decide (Y b ∈ ideal))}).toReal ≤
      ((saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | outOfView (p.1, fun a ↦ (p.2 a).senderView,
          fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a)) ≠ ideal}).toReal := by
    rw [voleBatchRealViewDist, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_toReal_mono _ fun p hp heq ↦ hp (funext fun b ↦ ?_)
    dsimp only; rw [heq]
  exact hmono.trans hfp

/-! #### 4.2. Structured, fuzzy, and spatial-cell intersections -/

/-- The exact structured intersection of a receiver set `Y` with a sender family `S`. -/
@[expose] def structInter [DecidableEq K] {nX nY : ℕ}
    (S : Fin nX → Finset K) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, y ∈ S a

/-- The exact `L_∞` fuzzy intersection of a receiver point set `Y` with `δ`-balls around `X`. -/
@[expose] def fuzzyInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, distLinf (X a) y ≤ δ

/-- `fuzzyInter δ X Y` is the structured intersection for `S a = ballLinf δ (X a)`. -/
theorem fuzzyInter_eq_structInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    fuzzyInter δ X Y = structInter (fun a ↦ ballLinf δ (X a)) Y := by
  ext y
  simp only [fuzzyInter, structInter, Finset.mem_filter, mem_ballLinf_iff, distLinf_comm]

/-- The spatial-cell candidate intersection: receiver points whose `cellCoverLinf δ y` contains
some sender center's grid cell `gridCell (2 * δ + 1) (X a)`. -/
@[expose] def cellInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, gridCell (2 * δ + 1) (X a) ∈ cellCoverLinf δ y

/-- **Soundness of spatial-cell candidate filtering**: `fuzzyInter δ X Y ⊆ cellInter δ X Y`. -/
theorem fuzzyInter_subset_cellInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    fuzzyInter δ X Y ⊆ cellInter δ X Y := by
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyY, a, mem_cellCoverLinf_of_distLinf_le ha⟩

/-! #### 4.3. Abstract `sa-PSI` via `StructureAwareEncoder` + `VOLEPSI` -/

section AbstractSAPSI

variable [DecidableEq K]

/-- Set of distinct receiver tags decoded from `P_S` on `Y`. -/
@[expose] def saPSITagSet [DecidableEq F] {mS nX nY : ℕ} {S : Fin nX → Finset K}
    (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F) (Y : Fin nY → K) : Finset F :=
  Finset.univ.image fun b ↦ E.okvs.decode P_S (Y b)

/-- Deduplicated receiver tag list, always injective and of size `≤ nY`. -/
noncomputable def saPSITags [DecidableEq F] {mS nX nY : ℕ} {S : Fin nX → Finset K}
    (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F) (Y : Fin nY → K) :
    Fin (saPSITagSet E P_S Y).card → F :=
  finsetKeys (saPSITagSet E P_S Y)

/-- Receiver-side `sa-PSI` output from sender messages `msg` and receiver VOLE vectors `v_vec`. -/
@[expose] def saPSIOutputOfMsg [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F)
    (v_vec : Fin nX → Fin m → F) (msg : Fin nX → F) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y ↦
    ∃ a : Fin nX, msg a = O.decode (v_vec a) (E.okvs.decode P_S y)

/-- Full `sa-PSI` output under batch VOLE correlations `cs` and receiver OKVS store `P`. -/
@[expose] def saPSIOutput [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (v : Fin nX → F)
    (cs : Fin nX → VOLECorrelation F m) (P : Fin m → F) (Y : Fin nY → K) : Finset K :=
  saPSIOutputOfMsg O E P_S (fun a ↦ (cs a).v) (fun a ↦ senderOPRF O H (cs a) P (v a)) Y

/-- **Abstract `sa-PSI` correctness (zero false negatives)** under `saPSIExecDist`. -/
theorem structInter_subset_saPSIOutput [Fintype F] [DecidableEq F] {m mS nX nY : ℕ}
    {S : Fin nX → Finset K} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → K) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (saPSITags E P_S Y) R nX).support) :
    structInter S Y ⊆ saPSIOutput O H E P_S v p.2 p.1 Y := by
  obtain ⟨hP, hvalid⟩ := saPSIExecDist_support_spec hR hp
  intro y hy
  obtain ⟨hyY, a, hya⟩ := Finset.mem_filter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  have hdec : E.okvs.decode P_S (Y b) = v a := E.encodeConst_correct hdisj v hP_S hya
  have hmem : v a ∈ saPSITagSet E P_S Y :=
    Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hdec⟩
  obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (saPSITagSet E P_S Y) (v a)).mpr hmem
  have hj' : saPSITags E P_S Y j = v a := hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, ?_⟩
  change senderOPRF O H (p.2 a) p.1 (v a) = receiverOPRF O (p.2 a) (E.okvs.decode P_S (Y b))
  rw [hdec, ← hj']
  exact voleOPRF_eq_on_mem O H (hvalid a) hP j

/-- **Fuzzy `sa-PSI` correctness (zero false negatives)**: for `2δ`-separated centers `X`, every
sample `(P, cs)` from `saPSIExecDist` recovers a superset of `fuzzyInter δ X Y`. -/
theorem saPSI_correct_subset [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (saPSITags E P_S Y) R nX).support) :
    fuzzyInter δ X Y ⊆ saPSIOutput O H E P_S v p.2 p.1 Y := by
  rw [fuzzyInter_eq_structInter]
  exact structInter_subset_saPSIOutput (disjoint_balls_of_separated hX) O H E hP_S Y hR hp

/-- **Abstract `sa-PSI` false-positive bound** under `saPSIExecDist`:
`Pr[saPSIOutput ≠ structInter S Y] ≤ (n_X * n_Y : ℝ) / |F|`. -/
theorem structInter_saPSI_falsePositive_le [Fintype F] [DecidableEq F] {m mS nX nY : ℕ}
    {S : Fin nX → Finset K} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → K) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (htag : ∀ b, (∀ a, Y b ∉ S a) → ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    ((saPSIExecDist O H (saPSITags E P_S Y) R nX).toOuterMeasure
        {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ structInter S Y}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  have hmono := toOuterMeasure_mono_on_support (saPSIExecDist O H (saPSITags E P_S Y) R nX)
    (s := {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ structInter S Y})
    (t := {p | ∃ a b, (∀ a', Y b ∉ S a') ∧
      senderOPRF O H (p.2 a) p.1 (v a) = receiverOPRF O (p.2 a) (E.okvs.decode P_S (Y b))})
    (fun p hp hne ↦ by
      have hinc := structInter_subset_saPSIOutput hdisj O H E hP_S Y hR hp
      obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
      obtain ⟨hyY, a, hmatch⟩ := Finset.mem_filter.mp hy_out
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
      refine ⟨a, b, fun a' h' ↦ hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a', h'⟩), hmatch⟩)
  have hle := hmono.trans (saPSIExecDist_collision_union_le O H (saPSITags E P_S Y) R v
    (fun b ↦ E.okvs.decode P_S (Y b)) (fun _ b ↦ ∀ a', Y b ∉ S a') (fun a b hb ↦ htag b hb a))
  simpa [Nat.cast_mul] using toReal_le_div_of_toOuterMeasure_le _ hle

/-- **Fuzzy `sa-PSI` false-positive bound**: for `2δ`-separated centers `X`, under the shared
`saPSIExecDist` distribution, `Pr[saPSIOutput ≠ fuzzyInter δ X Y] ≤ (n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_falsePositive_le [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (htag : ∀ b, (∀ a, δ < distLinf (X a) (Y b)) →
      ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    ((saPSIExecDist O H (saPSITags E P_S Y) R nX).toOuterMeasure
        {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ fuzzyInter δ X Y}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  rw [fuzzyInter_eq_structInter]
  refine structInter_saPSI_falsePositive_le (disjoint_balls_of_separated hX) O H E hP_S Y hR ?_
  intro b hb a
  refine htag b (fun a' ↦ ?_) a
  have hnot := hb a'
  rw [mem_ballLinf_iff, distLinf_comm] at hnot
  omega

/-- **Direct bridge to `VOLEPSI.voleOPRF_falsePositive_le`**: for fixed `(u, w, P)`, over
`Δ ← PMF.uniformOfFintype F`, non-encoded sender tags collide with receiver tags with probability
at most `(n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_falsePositive_le_of_voleOPRF [Fintype F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (v : Fin nX → F) (Y : Fin nY → K) (u w P : Fin m → F) :
    ((PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ a b, O.decode P (v a) ≠ H (v a) ∧
          senderOPRF O H (voleSample u w Δ) P (v a) =
            receiverOPRF O (voleSample u w Δ) (E.okvs.decode P_S (Y b))}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  have h := voleOPRF_falsePositive_le O H u w P v (fun b ↦ E.okvs.decode P_S (Y b))
  have h' : (PMF.uniformOfFintype F).toOuterMeasure
      {Δ | ∃ a b, O.decode P (v a) ≠ H (v a) ∧
        senderOPRF O H (voleSample u w Δ) P (v a) =
          receiverOPRF O (voleSample u w Δ) (E.okvs.decode P_S (Y b))} ≤
      ((nX * nY : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simpa [Nat.cast_mul] using h
  simpa [Nat.cast_mul] using toReal_le_div_of_toOuterMeasure_le (G := F) _ h'

/-- **Exact zero-error receiver privacy of `sa-PSI` (batch VOLE)** under `saPSIExecDist`. -/
theorem saPSI_receiver_private [Fintype F] [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (Y : Fin nY → K) (R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F) :
    (saPSIExecDist O H (saPSITags E P_S Y) R nX).map
        (fun p a ↦ ((p.2 a).receiverView, voleReceiverMessage (p.2 a) p.1)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  simp only [saPSIExecDist, PMF.map_bind, PMF.map_comp, Function.comp_def,
    voleBatchDist_map_senderView, PMF.bind_const]

/-- **Exact zero-error receiver privacy of `sa-PSI` (single VOLE)** via
`VOLEPSI.voleOPRF_receiver_private`. -/
theorem saPSISingle_receiver_private [Fintype F] [DecidableEq F] {m mS nX nY : ℕ}
    {S : Fin nX → Finset K} (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F) (Y : Fin nY → K)
    (R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F) :
    (saPSISingleDist O H (saPSITags E P_S Y) R).map
        (fun p ↦ (p.2.receiverView, voleReceiverMessage p.2 p.1)) =
      PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) := by
  have h := voleOPRF_receiver_private O H (saPSITags E P_S Y) R
  simpa [saPSISingleDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using h

/-- **Exact zero-error receiver privacy in the cached ideal VOLE world** via
`VOLEPSI.volePSISenderViewWorld_eq_uniform`. -/
theorem saPSI_receiver_private_world {F : Type} [Field F] [Fintype F] {m : ℕ} (P : Fin m → F) :
    volePSISenderViewWorld P = PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) :=
  volePSISenderViewWorld_eq_uniform P

/-- **Semi-honest sender simulation for `sa-PSI`**: joint `(view, output)` statistical distance
from the ideal simulator outputting `fuzzyInter δ X Y` and uniform masks on non-matches is at
most `(n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_sender_sim_le [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix (saPSITags E P_S Y)) R
        (H ∘ saPSITags E P_S Y)).support,
      ∀ a, v a ∉ Finset.univ.image (saPSITags E P_S Y) → O.decode P (v a) ≠ H (v a))
    (htag : ∀ b, (∀ a, δ < distLinf (X a) (Y b)) →
      ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    dist ((voleBatchRealViewDist O H v (saPSITags E P_S Y) R).map fun view ↦
          (view, fun b : Fin nY ↦
            decide (Y b ∈ saPSIOutputOfMsg O E P_S (fun a ↦ (view.2.1 a).2) view.2.2 Y)))
        ((voleBatchSimViewDist O H (saPSITags E P_S Y) R
            (matchOption (saPSITags E P_S Y) ∘ v)).map
          fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ fuzzyInter δ X Y))) ≤
      (nX * nY : ℝ) / Fintype.card F :=
  voleBatch_sender_sim_of_ne_le hR hsep Y
    (fun view ↦ saPSIOutputOfMsg O E P_S (fun a ↦ (view.2.1 a).2) view.2.2 Y)
    (fuzzyInter δ X Y) (saPSI_falsePositive_le hX O H E hP_S Y hR htag)

end AbstractSAPSI

/-! #### 4.4. Spatial-cell `sa-PSI` over `VOLEPSI` (`n_X` sender cells, `≤ 2^d · n_Y` queries) -/

section SpatialSAPSI

/-- Canonical enumeration of the receiver's spatial cell query set `queryCells δ Y`, of size at
most `n_Y * 2 ^ d`. -/
noncomputable def spatialQueryKeys {d nY : ℕ} (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Fin (queryCells δ Y).card → Fin d → ℤ :=
  finsetKeys (queryCells δ Y)

/-- Receiver-side spatial-cell `sa-PSI` output from `n_X` cell-OPRF messages `msg`. -/
@[expose] def spatialSaPSIOutputOfMsg [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (δ : ℕ)
    (v_vec : Fin nX → Fin m → F) (msg : Fin nX → F) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦
    ∃ a : Fin nX, ∃ q ∈ cellCoverLinf δ y, msg a = O.decode (v_vec a) q

/-- Full spatial-cell `sa-PSI` output: the sender evaluates ONLY `n_X` cell keys
`gridCell (2 * δ + 1) (X a)`, and the receiver checks its `≤ 2 ^ d` cell cover keys. -/
@[expose] def spatialSaPSIOutput [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ : ℕ) (X : Fin nX → Fin d → ℤ)
    (cs : Fin nX → VOLECorrelation F m) (P : Fin m → F) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  spatialSaPSIOutputOfMsg O δ (fun a ↦ (cs a).v)
    (fun a ↦ senderOPRF O H (cs a) P (gridCell (2 * δ + 1) (X a))) Y

/-- Every `(P, cs)` in the support of `saPSIExecDist` over `spatialQueryKeys δ Y` recovers a
superset of `cellInter δ X Y`. -/
theorem cellInter_subset_spatialSaPSIOutput [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).support) :
    cellInter δ X Y ⊆ spatialSaPSIOutput O H δ X p.2 p.1 Y := by
  obtain ⟨hP, hvalid⟩ := saPSIExecDist_support_spec hR hp
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (queryCells δ Y) _).mpr
    (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ha⟩)
  have hj' : spatialQueryKeys δ Y j = gridCell (2 * δ + 1) (X a) := hj
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, gridCell (2 * δ + 1) (X a), ha, ?_⟩
  change senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
    receiverOPRF O (p.2 a) (gridCell (2 * δ + 1) (X a))
  rw [← hj']
  exact voleOPRF_eq_on_mem O H (hvalid a) hP j

/-- **Spatial-cell `sa-PSI` correctness (zero false negatives)**: `fuzzyInter δ X Y ⊆
spatialSaPSIOutput` on every execution in the support of `saPSIExecDist`. -/
theorem spatialSaPSI_correct_subset [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).support) :
    fuzzyInter δ X Y ⊆ spatialSaPSIOutput O H δ X p.2 p.1 Y :=
  (fuzzyInter_subset_cellInter δ X Y).trans
    (cellInter_subset_spatialSaPSIOutput O H X Y hR hp)

/-- **Spatial-cell `sa-PSI` false-positive bound (exact query-count form)**:
`Pr[spatialSaPSIOutput ≠ cellInter δ X Y] ≤ (n_X * (queryCells δ Y).card : ℝ) / |F|`. -/
theorem spatialSaPSI_falsePositive_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    ((saPSIExecDist O H (spatialQueryKeys δ Y) R nX).toOuterMeasure
        {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y}).toReal ≤
      (nX * (queryCells δ Y).card : ℝ) / Fintype.card F := by
  have hmono := toOuterMeasure_mono_on_support (saPSIExecDist O H (spatialQueryKeys δ Y) R nX)
    (s := {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y})
    (t := {p | ∃ a j, gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y j ∧
      senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
        receiverOPRF O (p.2 a) (spatialQueryKeys δ Y j)})
    (fun p hp hne ↦ by
      have hinc := cellInter_subset_spatialSaPSIOutput O H X Y hR hp
      obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
      obtain ⟨hyY, a, q, hqy, hmatch⟩ := Finset.mem_filter.mp hy_out
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (queryCells δ Y) q).mpr
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hqy⟩)
      have hj' : spatialQueryKeys δ Y j = q := hj
      refine ⟨a, j, fun heq ↦ hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, (heq.trans hj').symm ▸ hqy⟩), ?_⟩
      change senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
        O.decode (p.2 a).v (spatialQueryKeys δ Y j)
      rw [hj']
      exact hmatch)
  have hle := hmono.trans (saPSIExecDist_collision_union_le O H (spatialQueryKeys δ Y) R
    (fun a ↦ gridCell (2 * δ + 1) (X a)) (spatialQueryKeys δ Y)
    (fun a j ↦ gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y j)
    (fun a j hne ↦ hrow a _ ((queryCells δ Y).equivFin.symm j).2 hne))
  simpa [Nat.cast_mul] using toReal_le_div_of_toOuterMeasure_le _ hle

/-- **Spatial-cell `sa-PSI` false-positive bound (`2^d` form)**:
`Pr[spatialSaPSIOutput ≠ cellInter δ X Y] ≤ (n_X * n_Y * 2 ^ d : ℝ) / |F|`. -/
theorem spatialSaPSI_falsePositive_le_pow [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    ((saPSIExecDist O H (spatialQueryKeys δ Y) R nX).toOuterMeasure
        {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y}).toReal ≤
      (nX * nY * 2 ^ d : ℝ) / Fintype.card F := by
  refine (spatialSaPSI_falsePositive_le O H X Y hR hrow).trans ?_
  have hcard : ((queryCells δ Y).card : ℝ) ≤ (nY : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast card_queryCells_le δ Y
  have hmul : (nX : ℝ) * ((queryCells δ Y).card : ℝ) ≤ (nX : ℝ) * (nY : ℝ) * (2 : ℝ) ^ d := by
    calc (nX : ℝ) * ((queryCells δ Y).card : ℝ)
        ≤ (nX : ℝ) * ((nY : ℝ) * (2 : ℝ) ^ d) := by gcongr
      _ = (nX : ℝ) * (nY : ℝ) * (2 : ℝ) ^ d := by ring
  exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)

/-- **Exact zero-error receiver privacy of spatial-cell `sa-PSI`** under `saPSIExecDist`. -/
theorem spatialSaPSI_receiver_private [Fintype F] {d m nX nY : ℕ} (δ : ℕ)
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) :
    (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).map
        (fun p a ↦ ((p.2 a).receiverView, voleReceiverMessage (p.2 a) p.1)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  simp only [saPSIExecDist, PMF.map_bind, PMF.map_comp, Function.comp_def,
    voleBatchDist_map_senderView, PMF.bind_const]

/-- **Semi-honest sender simulation for spatial-cell `sa-PSI`**: joint `(view, output)` distance
against `cellInter δ X Y` is at most `(n_X * n_Y * 2 ^ d : ℝ) / |F|`. -/
theorem spatialSaPSI_sender_sim_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ} (δ : ℕ)
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R
        (H ∘ spatialQueryKeys δ Y)).support,
      ∀ a, gridCell (2 * δ + 1) (X a) ∉ Finset.univ.image (spatialQueryKeys δ Y) →
        O.decode P (gridCell (2 * δ + 1) (X a)) ≠ H (gridCell (2 * δ + 1) (X a)))
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    dist ((voleBatchRealViewDist O H (fun a ↦ gridCell (2 * δ + 1) (X a))
            (spatialQueryKeys δ Y) R).map fun view ↦
          (view, fun b : Fin nY ↦
            decide (Y b ∈ spatialSaPSIOutputOfMsg O δ (fun a ↦ (view.2.1 a).2) view.2.2 Y)))
        ((voleBatchSimViewDist O H (spatialQueryKeys δ Y) R
            (matchOption (spatialQueryKeys δ Y) ∘ fun a ↦ gridCell (2 * δ + 1) (X a))).map
          fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ cellInter δ X Y))) ≤
      (nX * nY * 2 ^ d : ℝ) / Fintype.card F :=
  voleBatch_sender_sim_of_ne_le hR hsep Y
    (fun view ↦ spatialSaPSIOutputOfMsg O δ (fun a ↦ (view.2.1 a).2) view.2.2 Y)
    (cellInter δ X Y) (spatialSaPSI_falsePositive_le_pow O H X Y hR hrow)

end SpatialSAPSI

end SAPSI

/-! ### 5. Concrete non-vacuity witness (`d = 2, δ = 1, w = 3, F = ZMod 17`) -/

section Witness

private local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private def witnessX : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]

private def witnessY : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]

private def witnessTags : Fin 2 → ZMod 17 := ![3, 11]

private def witnessBox : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 5

private theorem witnessX_separated : IsSeparated 1 witnessX := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem witnessBalls_subset_box :
    unionFinset (fun a ↦ ballLinf 1 (witnessX a)) ⊆ witnessBox := by
  intro x hx; obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx
  rw [mem_ballLinf_iff, distLinf_le_iff] at ha; rw [witnessBox, Fintype.mem_piFinset]
  intro i; rw [Finset.mem_Icc]; have hi := ha i
  fin_cases a <;> fin_cases i <;> simp [witnessX] at hi ⊢ <;> omega

private theorem witnessFuzzyInter_eq : fuzzyInter 1 witnessX witnessY = { ![(1 : ℤ), 1] } := by
  ext y
  simp only [fuzzyInter, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, 0, by decide⟩⟩
  rintro ⟨⟨b, rfl⟩, a, ha⟩
  fin_cases b
  · rfl
  · fin_cases a <;> simp [witnessX, witnessY, distLinf] at ha

private noncomputable def witnessEncoder :
    StructureAwareEncoder (Fin 2 → ℤ) (ZMod 17) witnessBox.card 2
      (fun a ↦ ballLinf 1 (witnessX a)) :=
  indicatorEncoder witnessBox (fun a ↦ ballLinf 1 (witnessX a)) witnessBalls_subset_box

private noncomputable def witnessStoreS : Fin witnessBox.card → ZMod 17 :=
  witnessEncoder.rightInv *ᵥ expandConst (fun a ↦ ballLinf 1 (witnessX a)) witnessTags

private theorem witnessStoreS_mem_support :
    witnessStoreS ∈ (witnessEncoder.encodeConst witnessTags).support := by
  apply mem_support_encodeDist_of_mulVec_eq
  rw [witnessStoreS, Matrix.mulVec_mulVec, witnessEncoder.rightInv_spec, Matrix.one_mulVec]

private theorem witnessDecode_Y0 : witnessEncoder.okvs.decode witnessStoreS (witnessY 0) = 3 :=
  ballEncoder_encodeConst_correct witnessX_separated witnessEncoder witnessTags
    witnessStoreS_mem_support (i := 0) (by decide)

private theorem witnessDecode_Y1 : witnessEncoder.okvs.decode witnessStoreS (witnessY 1) = 0 := by
  refine indicatorEncoder_decode_zero_of_not_mem witnessBox _ witnessBalls_subset_box witnessTags ?_
  intro hmem
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hmem
  rw [mem_ballLinf_iff] at ha
  fin_cases a <;> simp [witnessX, witnessY, distLinf] at ha

private theorem witnessTagSet_eq :
    saPSITagSet witnessEncoder witnessStoreS witnessY = {(3 : ZMod 17), 0} := by
  ext z
  simp only [saPSITagSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    fin_cases b
    · exact Or.inl witnessDecode_Y0
    · exact Or.inr witnessDecode_Y1
  · rintro (rfl | rfl)
    · exact ⟨0, witnessDecode_Y0⟩
    · exact ⟨1, witnessDecode_Y1⟩

private theorem witnessStoreY_eq (P : Fin 2 → ZMod 17)
    (hP : ∀ j, (vandermondeOKVS (ZMod 17) 2).decode P
      (saPSITags witnessEncoder witnessStoreS witnessY j) =
      (saPSITags witnessEncoder witnessStoreS witnessY j) ^ 2) :
    P = ![0, 3] := by
  obtain ⟨j0, hj0⟩ := (mem_finsetKeys_iff (saPSITagSet witnessEncoder witnessStoreS witnessY)
    (0 : ZMod 17)).mpr (by rw [witnessTagSet_eq]; simp)
  obtain ⟨j3, hj3⟩ := (mem_finsetKeys_iff (saPSITagSet witnessEncoder witnessStoreS witnessY)
    (3 : ZMod 17)).mpr (by rw [witnessTagSet_eq]; simp)
  have eq0 : P 0 = 0 := by
    have := hP j0; rw [saPSITags, hj0] at this
    simpa [vandermondeOKVS, LinearOKVS.decode, Fin.sum_univ_two] using this
  have eq3 : P 0 + 3 * P 1 = 9 := by
    have := hP j3; rw [saPSITags, hj3] at this
    have hsq : (3 : ZMod 17) ^ 2 = 9 := by decide
    simpa [vandermondeOKVS, LinearOKVS.decode, Fin.sum_univ_two, hsq] using this
  have hP1 : P 1 = 3 := by
    rw [eq0, zero_add] at eq3
    have hinv : (3 : ZMod 17) * 6 = 1 := by decide
    calc P 1 = (3 * 6) * P 1 := by rw [hinv, one_mul]
      _ = 6 * (3 * P 1) := by ring
      _ = 6 * 9 := by rw [eq3]
      _ = 3 := by decide
  ext i; fin_cases i <;> assumption

private theorem witness_htag :
    ∀ b, (∀ a, 1 < distLinf (witnessX a) (witnessY b)) →
      ∀ a, (vandermondeOKVS (ZMod 17) 2).row (witnessTags a) ≠
        (vandermondeOKVS (ZMod 17) 2).row
          (witnessEncoder.okvs.decode witnessStoreS (witnessY b)) := by
  intro b hb a hrow
  have hval := congrFun hrow 1
  simp only [vandermondeOKVS, Fin.val_one, pow_one] at hval
  fin_cases b
  · have := hb 0; simp [witnessX, witnessY, distLinf] at this
  · have h1 : witnessEncoder.okvs.decode witnessStoreS (witnessY ⟨1, by omega⟩) = 0 :=
      witnessDecode_Y1
    dsimp only at hval
    rw [h1] at hval
    fin_cases a
    · exact absurd hval (by decide)
    · exact absurd hval (by decide)

/-- **Concrete non-vacuity witness (`d = 2, δ = 1, w = 3, F = ZMod 17`)**: jointly witnesses
1. strict `2δ`-separation of `X = [(0,0), (4,4)]` (`distLinf = 4 > 2`) and ball disjointness,
2. exact fuzzy intersection `fuzzyInter 1 X Y = {(1,1)}` (`(1,1)` matches `(0,0)`, `(2,2)` matches
   neither),
3. zero-overflow spatial hashing (`gridCell 3` injective on `X`) and `cellCoverLinf` cardinality
   `≤ 4 = 2 ^ 2`,
4. sharpness of `2δ`-separation (`exists_overlap_of_dist_eq_two_mul`),
5. non-vacuous `sa-PSI` execution over `ZMod 17` with false-positive bound `≤ 4 / 17 < 1` and
   semi-honest sender simulation distance `≤ 4 / 17 < 1`. -/
theorem witness_grs22_d2_delta1_F17 :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let X : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]
    let Y : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]
    IsSeparated 1 X ∧
      Pairwise (fun i j ↦ Disjoint (ballLinf 1 (X i)) (ballLinf 1 (X j))) ∧
      fuzzyInter 1 X Y = { ![(1 : ℤ), 1] } ∧
      Function.Injective (fun i ↦ gridCell 3 (X i)) ∧
      (cellCoverLinf 1 (Y 0)).card ≤ 4 ∧
      (cellCoverLinf 1 (Y 1)).card ≤ 4 ∧
      (∃ x y z : Fin 2 → ℤ, distLinf x y = 2 ∧ z ∈ ballLinf 1 x ∧ z ∈ ballLinf 1 y) ∧
      ∃ (mS : ℕ) (E : StructureAwareEncoder (Fin 2 → ℤ) (ZMod 17) mS 2 (fun i ↦ ballLinf 1 (X i)))
        (P_S : Fin mS → ZMod 17) (v : Fin 2 → ZMod 17)
        (R : Matrix (Fin 2) (Fin (saPSITagSet E P_S Y).card) (ZMod 17)),
        P_S ∈ (E.encodeConst v).support ∧
        ((saPSIExecDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
            (saPSITags E P_S Y) R 2).toOuterMeasure
          {p | saPSIOutput (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
            E P_S v p.2 p.1 Y ≠ fuzzyInter 1 X Y}).toReal ≤ 4 / 17 ∧
        dist ((voleBatchRealViewDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
              v (saPSITags E P_S Y) R).map fun view ↦
            (view, fun b : Fin 2 ↦
              decide (Y b ∈ saPSIOutputOfMsg (vandermondeOKVS (ZMod 17) 2)
                E P_S (fun a ↦ (view.2.1 a).2) view.2.2 Y)))
          ((voleBatchSimViewDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
              (saPSITags E P_S Y) R (matchOption (saPSITags E P_S Y) ∘ v)).map
            fun view ↦ (view, fun b : Fin 2 ↦ decide (Y b ∈ fuzzyInter 1 X Y))) ≤ 4 / 17 ∧
        (4 : ℝ) / 17 < 1 := by
  have hcard : (saPSITagSet witnessEncoder witnessStoreS witnessY).card = 2 := by
    rw [witnessTagSet_eq]; exact Finset.card_pair (by decide)
  obtain ⟨R, hR⟩ := vandermonde_exists_rightInv_of_card_eq hcard
  obtain ⟨x, y, z, hxy, hzx, hzy, -⟩ := exists_overlap_of_dist_eq_two_mul (d := 2) (by omega) 1
  have hsep : ∀ P ∈ (encodeDist ((vandermondeOKVS (ZMod 17) 2).rowMatrix
        (saPSITags witnessEncoder witnessStoreS witnessY)) R
        ((fun k : ZMod 17 ↦ k ^ 2) ∘ saPSITags witnessEncoder witnessStoreS witnessY)).support,
      ∀ a, witnessTags a ∉ Finset.univ.image (saPSITags witnessEncoder witnessStoreS witnessY) →
        (vandermondeOKVS (ZMod 17) 2).decode P (witnessTags a) ≠ (witnessTags a) ^ 2 := by
    intro P hP a hnot
    rw [witnessStoreY_eq P (encodeDist_correct (vandermondeOKVS (ZMod 17) 2) _ hR _ P hP)]
    fin_cases a
    · exfalso; apply hnot; rw [saPSITags, image_finsetKeys, witnessTagSet_eq]; simp [witnessTags]
    · decide
  have hfp := saPSI_falsePositive_le witnessX_separated (vandermondeOKVS (ZMod 17) 2)
    (fun k ↦ k ^ 2) witnessEncoder witnessStoreS_mem_support witnessY hR witness_htag
  have hsim := saPSI_sender_sim_le witnessX_separated (vandermondeOKVS (ZMod 17) 2)
    (fun k ↦ k ^ 2) witnessEncoder witnessStoreS_mem_support witnessY hR hsep witness_htag
  have h417 : ((2 : ℕ) * (2 : ℕ) : ℝ) / Fintype.card (ZMod 17) = 4 / 17 := by
    rw [ZMod.card]; norm_num
  exact ⟨witnessX_separated, disjoint_balls_of_separated witnessX_separated, witnessFuzzyInter_eq,
    gridCell_injective_of_separated witnessX_separated, card_cellCoverLinf_le 1 (witnessY 0),
    card_cellCoverLinf_le 1 (witnessY 1), ⟨x, y, z, hxy, hzx, hzy⟩,
    ⟨witnessBox.card, witnessEncoder, witnessStoreS, witnessTags, R, witnessStoreS_mem_support,
      h417 ▸ hfp, h417 ▸ hsim, by norm_num⟩⟩

end Witness

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware
