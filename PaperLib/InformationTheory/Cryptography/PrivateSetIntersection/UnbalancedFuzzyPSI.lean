/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Partitioned
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Unbalanced `L_∞` Fuzzy PSI with Sublinear Communication via Partitioned cPIR

Unbalanced fuzzy private set intersection: a client with a small set `Y` (`|Y| = n`) of lattice
points `Fin d → ℤ` learns which of its points lie within `L_∞` distance `δ` of some center of a
server's large `2δ`-separated set `X` (`|X| = N ≫ n`), while the server learns nothing. Following
Meng–Wang–Zhou–Liang (USENIX Security '26), the client avoids downloading any `O(N)`-size encoding
by combining GRS '22 spatial hashing with batch private information retrieval: the server's
database is hashed by grid cell into `P` partitions and queried with a partitioned (Palette-style)
batch cPIR, so communication is `R * ∑ c, B c κ` for per-partition cPIR cost `B c`.

All guarantees are stated about ONE execution distribution `unbalancedFPSI`, which runs a single
batch of `R * P` independent slot queries (`repeatCPIR`) and returns a `Transcript` recording the
server's framed view, the communication, and the client output:

1. **Spatial-hash partitioned DB.** `gridCell (2 * δ + 1)` (`Int.ediv`) is injective on
   `2δ`-separated sets (`gridCell_injective_of_separated`), every query point has `≤ 2 ^ d` cover
   cells containing the cell of every `δ`-close center (`exists_coverCell_eq_gridCell`,
   `card_image_coverCell_le`), and `spatialPartitionDB` stores, at key `(g, offset)` in partition
   `cellColor g`, the exact ball-membership bit
   `decide (∃ i, distLinf (cellBase δ g + offset) (X i) ≤ δ)` (`ballBitDB_apply`).
2. **Multi-query collisions and dummy padding.** `PartitionedCPIR` answers one query per
   partition per round, so the client's `≤ n * 2 ^ d` keys are scheduled over `R` rounds
   (`scheduleIdx`); every partition is queried in every round, with the public dummy key on
   partitions without a real query (`scheduleIdx_eq_dummy`). `R = n * 2 ^ d` always suffices
   (`length_keysOfColor_le`).
3. **Headline theorems.** Exact correctness with zero false negatives and zero false positives
   (`unbalancedFPSI_correct`), the communication bound `R * ∑ c, B c κ` with a sublinearity
   corollary (`unbalancedFPSI_comm_bound`, `unbalancedFPSI_comm_lt`), computational client privacy
   for arbitrary client sets of arbitrary sizes (`unbalancedFPSI_client_private`) with the concrete
   `R * P`-slot hybrid bound (`unbalancedFPSI_client_advantage_le_sum`, `..._le_mul`), and
   retrieval-level sender privacy of exact ball bits (`unbalancedFPSI_retrieval_sender_private`).
4. **Raw-center leakage trap.** Storing raw cell centers instead of ball bits leaks a non-matching
   center at distance exactly `2 * δ > δ` (`unbalancedFPSI_rawCenter_leakage`) and makes the
   client's retrieved distribution depend on non-matching server data
   (`rawCenterPIR_retrieved_ne`).
5. **Non-vacuity.** `witness_mwzl26_d2_delta1_P4` (`d = 2`, `δ = 1`, `P = 4`, `N = 4`, `n = 1`).

## Main definitions

* `distLinf`, `IsSeparated`, `gridCell`, `cellBase`, `coverCell`, `ballBit`, `fuzzyMatch`:
  lattice geometry, spatial hashing, and the ideal functionality.
* `UFPSIParams`, `UFPSIParams.ballBitDB`, `spatialPartitionDB`: public parameters (key encoding,
  spatial hash into partitions, dummy keys) and the exact ball-membership partitioned database.
* `clientKeys`, `keysOfColor`, `slotRound`, `slotColor`, `scheduleIdx`, `slotKey`: the padded
  `R`-round batch schedule.
* `repeatCPIR`, `repeatDB`: `R`-round repetition of a partitioned scheme over `R * P` slots.
* `Transcript`, `clientOutput`, `unbalancedFPSI`: the unified execution distribution.
* `rawCenterAt`, `rawCenterDB`: the insecure raw-center payload.
* `downloadCPIR`: trivial perfectly correct and private download cPIR on finite tables.

## Main results

* `gridCell_injective_of_separated`, `exists_coverCell_eq_gridCell`, `card_image_coverCell_le`.
* `unbalancedFPSI_correct`, `unbalancedFPSI_correct_of_le`.
* `unbalancedFPSI_comm_bound`, `unbalancedFPSI_comm_lt`.
* `unbalancedFPSI_client_private`, `unbalancedFPSI_client_advantage_le_sum`,
  `unbalancedFPSI_client_advantage_le_mul`.
* `unbalancedFPSI_retrieval_sender_private`.
* `unbalancedFPSI_rawCenter_leakage`, `rawCenterPIR_retrieved_ne`.
* `witness_mwzl26_d2_delta1_P4`.

## Scope and modeling boundaries

* **Finite key space.** The PIR database is indexed by an abstract key type `K` with a public
  encoding `key g offset` of (grid cell, offset) pairs; correctness assumes the encoding is
  faithful on the client's queries (`IsFaithfulOn`), as for any bounded coordinate universe.
* **Union ball bits.** The stored bit at `(g, offset)` is membership of `cellBase δ g + offset` in
  the union of all server balls, so every cover query of `y` returns `ballBit δ X y`; the client
  still queries all `≤ 2 ^ d` cover cells of each point, matching the spatial-hashing query
  pattern, and client privacy covers this full pattern.
* **Sender privacy at retrieval level.** Single-server cPIR answers need not hide unqueried
  entries; sender privacy is stated for the client's retrieved payloads
  (`unbalancedFPSI_retrieval_sender_private`). Full transcript-level sender privacy requires
  symmetric PIR / OPRF-masked payloads and is out of scope. The bits retrieved on dummy slots are
  at fixed public keys, independent of the client's input.
* **Semi-honest server view.** Client privacy concerns the framed tuple of all `R * P` slot
  queries, the server's entire view; the round count `R` is public.

## References

* S. Meng, X. Wang, X. Zhou, and B. Liang, *Unbalanced Fuzzy Private Set Intersection for `L_∞`
  Distance: Achieving Sublinear Communication with Large Set Size*, 35th USENIX Security
  Symposium (USENIX Security 2026).
* G. Garimella, M. Rosulek, and J. Singh, *Structure-Aware Private Set Intersection, with
  Applications to Fuzzy Matching*, CRYPTO 2022, LNCS, pp. 323–352,
  doi:10.1007/978-3-031-15802-5_12.
* E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*, FOCS 1997, pp. 364–373,
  doi:10.1109/SFCS.1997.646125.
* Y. Ishai, E. Kushilevitz, R. Ostrovsky, and A. Sahai, *Batch Codes and Their Applications*,
  STOC 2004, pp. 262–271, doi:10.1145/1007352.1007396.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.UnbalancedFuzzyPSI

open PaperLib.InformationTheory.Cryptography.ComputationalPIR
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. `L_∞` geometry and spatial hashing -/

section Geometry

variable {d N : ℕ}

/-- The `L_∞` (Chebyshev) distance on the integer lattice `Fin d → ℤ`. -/
@[expose] def distLinf (x y : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (x i - y i).natAbs

/-- `distLinf x y ≤ r` if and only if every coordinate differs by at most `r`. -/
theorem distLinf_le_iff {x y : Fin d → ℤ} {r : ℕ} :
    distLinf x y ≤ r ↔ ∀ i, (x i - y i).natAbs ≤ r := by
  simp [distLinf, Finset.sup_le_iff]

/-- Every coordinate difference is bounded by `distLinf`. -/
theorem natAbs_sub_le_distLinf (x y : Fin d → ℤ) (i : Fin d) :
    (x i - y i).natAbs ≤ distLinf x y :=
  distLinf_le_iff.mp le_rfl i

/-- The `L_∞` distance from a point to itself is zero. -/
@[simp] theorem distLinf_self (x : Fin d → ℤ) : distLinf x x = 0 := by
  simp [distLinf]

/-- Symmetry of `distLinf`. -/
theorem distLinf_comm (x y : Fin d → ℤ) : distLinf x y = distLinf y x :=
  Finset.sup_congr rfl fun i _ => by rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `distLinf`. -/
theorem distLinf_triangle (x y z : Fin d → ℤ) :
    distLinf x z ≤ distLinf x y + distLinf y z :=
  distLinf_le_iff.mpr fun i =>
    calc (x i - z i).natAbs
        ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
          rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
          exact Int.natAbs_add_le _ _
      _ ≤ distLinf x y + distLinf y z :=
          add_le_add (natAbs_sub_le_distLinf x y i) (natAbs_sub_le_distLinf y z i)

/-- Strict `2δ`-separation in `L_∞`: distinct centers have `L_∞` distance strictly `> 2 * δ`. -/
@[expose] def IsSeparated (δ : ℕ) (X : Fin N → Fin d → ℤ) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < distLinf (X i) (X j)

/-- Under `2δ`-separation, every lattice point lies within `δ` of at most one center. -/
theorem eq_of_separated_of_distLinf_le {δ : ℕ} {X : Fin N → Fin d → ℤ} (hX : IsSeparated δ X)
    {z : Fin d → ℤ} {i j : Fin N} (hi : distLinf z (X i) ≤ δ) (hj : distLinf z (X j) ≤ δ) :
    i = j := by
  by_contra hne
  have htri := distLinf_triangle (X i) z (X j)
  rw [distLinf_comm (X i) z] at htri
  have := hX i j hne
  omega

/-- Spatial-hashing grid cell of width `w`: Euclidean division (`Int.ediv`) of every coordinate by
`w`, uniform for all widths and negative coordinates. -/
@[expose] def gridCell (w : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i => x i / (w : ℤ)

/-- Lower corner `(2 * δ + 1) • g` of the width-`(2 * δ + 1)` grid cell `g`. -/
@[expose] def cellBase (δ : ℕ) (g : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ((2 * δ + 1 : ℕ) : ℤ) * g i

/-- Two points in the same grid cell of width `2 * δ + 1` have `L_∞` distance at most `2 * δ`. -/
theorem distLinf_le_of_gridCell_eq {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell (2 * δ + 1) x = gridCell (2 * δ + 1) y) : distLinf x y ≤ 2 * δ := by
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

/-- **Zero-overflow spatial hashing**: on a `2δ`-separated server set `X`, `gridCell (2 * δ + 1)`
is injective, so every grid cell contains at most one server center. -/
theorem gridCell_injective_of_separated {δ : ℕ} {X : Fin N → Fin d → ℤ} (hX : IsSeparated δ X) :
    Function.Injective fun i => gridCell (2 * δ + 1) (X i) := by
  intro i j hij
  by_contra hne
  exact absurd (hX i j hne) (not_lt.mpr (distLinf_le_of_gridCell_eq hij))

/-- The cover cell of `y` selected by `s : Fin d → Bool`: coordinate `i` uses the cell of
`y i + δ` if `s i` and the cell of `y i - δ` otherwise. -/
@[expose] def coverCell (δ : ℕ) (y : Fin d → ℤ) (s : Fin d → Bool) : Fin d → ℤ :=
  fun i => (if s i then y i + δ else y i - δ) / ((2 * δ + 1 : ℕ) : ℤ)

private theorem ediv_mem_endpoints {δ : ℕ} {x a : ℤ} (h : (x - a).natAbs ≤ δ) :
    x / ((2 * δ + 1 : ℕ) : ℤ) = (a + δ) / ((2 * δ + 1 : ℕ) : ℤ) ∨
      x / ((2 * δ + 1 : ℕ) : ℤ) = (a - δ) / ((2 * δ + 1 : ℕ) : ℤ) := by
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
  omega

/-- **Spatial cover completeness**: if `distLinf x y ≤ δ`, the grid cell of `x` is one of the
`2 ^ d` cover cells `coverCell δ y s`. -/
theorem exists_coverCell_eq_gridCell {δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    ∃ s, coverCell δ y s = gridCell (2 * δ + 1) x := by
  refine ⟨fun i => decide (x i / ((2 * δ + 1 : ℕ) : ℤ) = (y i + δ) / ((2 * δ + 1 : ℕ) : ℤ)),
    funext fun i => ?_⟩
  have hc := ediv_mem_endpoints (δ := δ) ((natAbs_sub_le_distLinf x y i).trans h)
  by_cases hh : x i / ((2 * δ + 1 : ℕ) : ℤ) = (y i + δ) / ((2 * δ + 1 : ℕ) : ℤ)
  · simp only [coverCell, gridCell, hh, decide_true, ite_true]
  · simp only [coverCell, gridCell, hh, decide_false, Bool.false_eq_true, ite_false]
    exact (hc.resolve_left hh).symm

/-- **Spatial cover size bound**: every query point has at most `2 ^ d` distinct cover cells. -/
theorem card_image_coverCell_le (δ : ℕ) (y : Fin d → ℤ) :
    (Finset.univ.image (coverCell δ y)).card ≤ 2 ^ d :=
  Finset.card_image_le.trans (by simp)

/-- Exact `L_∞` ball-membership bit of `z` against the server set `X`. -/
@[expose] def ballBit (δ : ℕ) (X : Fin N → Fin d → ℤ) (z : Fin d → ℤ) : Bool :=
  decide (∃ i, distLinf z (X i) ≤ δ)

/-- The ideal unbalanced fuzzy-PSI output: indices of client points within `L_∞` distance `δ` of
some server center. -/
@[expose] def fuzzyMatch {n : ℕ} (δ : ℕ) (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) :
    Finset (Fin n) :=
  Finset.univ.filter fun b => ∃ i, distLinf (Y b) (X i) ≤ δ

/-- The matched client points are exactly `{y ∈ Y | ∃ i, distLinf y (X i) ≤ δ}`. -/
theorem image_fuzzyMatch {n : ℕ} [DecidableEq (Fin d → ℤ)] (δ : ℕ) (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) :
    (fuzzyMatch δ X Y).image Y =
      (Finset.univ.image Y).filter fun y => ∃ i, distLinf y (X i) ≤ δ := by
  ext y
  simp only [fuzzyMatch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, hb⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    exact ⟨b, hb, rfl⟩

/-- The ball bit of a client point is the indicator of membership in the ideal output. -/
theorem ballBit_eq_decide_mem_fuzzyMatch {n : ℕ} (δ : ℕ) (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (b : Fin n) :
    ballBit δ X (Y b) = decide (b ∈ fuzzyMatch δ X Y) := by
  simp [ballBit, fuzzyMatch]

end Geometry

/-! ### 2. Spatial-hash partitioned database -/

/-- Public parameters of the unbalanced fuzzy-PSI protocol over a finite PIR key space `K`:
radius `δ`, number `R` of batch rounds, the key encoding `key g o` of a (grid cell, in-cell offset)
pair with its decoders `cell`/`offset`, the spatial hash `cellColor` of grid cells into `P`
partitions, and one public dummy key per partition. -/
structure UFPSIParams (d P : ℕ) (K : Type) where
  /-- `L_∞` matching radius. -/
  δ : ℕ
  /-- Number of batch rounds; each round queries every partition exactly once. -/
  R : ℕ
  /-- Encoding of a (grid cell, offset) pair as a PIR key. -/
  key : (Fin d → ℤ) → (Fin d → ℤ) → K
  /-- Grid-cell component of a PIR key. -/
  cell : K → Fin d → ℤ
  /-- Offset component of a PIR key, relative to `cellBase δ (cell k)`. -/
  offset : K → Fin d → ℤ
  /-- Spatial hash of grid cells into the `P` partitions. -/
  cellColor : (Fin d → ℤ) → Fin P
  /-- Public dummy key for every partition, queried on partitions without a real query. -/
  dummy : (c : Fin P) → {k : K // cellColor (cell k) = c}

namespace UFPSIParams

variable {d P : ℕ} {K : Type} (pp : UFPSIParams d P K)

/-- Partition of a PIR key: the spatial hash of its grid cell. -/
@[expose] def color : K → Fin P := fun k => pp.cellColor (pp.cell k)

/-- Lattice point `cellBase δ g + offset` addressed by a PIR key. -/
@[expose] def point (k : K) : Fin d → ℤ := cellBase pp.δ (pp.cell k) + pp.offset k

/-- PIR key queried by the client for point `y` in its cover cell `coverCell δ y s`. -/
@[expose] def queryKey (y : Fin d → ℤ) (s : Fin d → Bool) : K :=
  pp.key (coverCell pp.δ y s) (y - cellBase pp.δ (coverCell pp.δ y s))

/-- The key encoding faithfully represents every (cover cell, offset) pair queried for `Y`. -/
@[expose] def IsFaithfulOn {n : ℕ} (Y : Fin n → Fin d → ℤ) : Prop :=
  ∀ b s, pp.cell (pp.queryKey (Y b) s) = coverCell pp.δ (Y b) s ∧
    pp.offset (pp.queryKey (Y b) s) = Y b - cellBase pp.δ (coverCell pp.δ (Y b) s)

/-- On faithful keys, the addressed lattice point is the queried client point. -/
theorem point_queryKey {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y) (b : Fin n)
    (s : Fin d → Bool) : pp.point (pp.queryKey (Y b) s) = Y b := by
  rw [point, (h b s).1, (h b s).2, add_sub_cancel]

/-- **Cell-level query structure**: if `Y b` is within `δ` of a server center `x`, one of the
client's `2 ^ d` cover queries for `Y b` addresses exactly the grid cell of `x` (and hence its
partition `cellColor (gridCell (2 * δ + 1) x)`). -/
theorem exists_queryKey_cell_eq_gridCell {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y)
    {b : Fin n} {x : Fin d → ℤ} (hx : distLinf x (Y b) ≤ pp.δ) :
    ∃ s, pp.cell (pp.queryKey (Y b) s) = gridCell (2 * pp.δ + 1) x := by
  obtain ⟨s, hs⟩ := exists_coverCell_eq_gridCell hx
  exact ⟨s, (h b s).1.trans hs⟩

/-- On faithful keys, the partition of a query is the spatial hash of its cover cell. -/
theorem color_queryKey {n : ℕ} {Y : Fin n → Fin d → ℤ} (h : pp.IsFaithfulOn Y) (b : Fin n)
    (s : Fin d → Bool) : pp.color (pp.queryKey (Y b) s) = pp.cellColor (coverCell pp.δ (Y b) s) :=
  by rw [color, (h b s).1]

/-- The public dummy key of partition `c`, typed as an element of its color fiber. -/
@[expose] def dummyKey (c : Fin P) : colorFiber pp.color c := pp.dummy c

/-- Exact ball-membership payload: key `k = (g, offset)` stores
`decide (∃ i, distLinf (cellBase δ g + offset) (X i) ≤ δ)` (never a raw center). -/
@[expose] def ballBitDB {N : ℕ} (X : Fin N → Fin d → ℤ) : K → Bool :=
  fun k => ballBit pp.δ X (pp.point k)

/-- Unfolded form of `ballBitDB`. -/
theorem ballBitDB_apply {N : ℕ} (X : Fin N → Fin d → ℤ) (k : K) :
    pp.ballBitDB X k =
      decide (∃ i, distLinf (cellBase pp.δ (pp.cell k) + pp.offset k) (X i) ≤ pp.δ) :=
  rfl

end UFPSIParams

section Protocol

variable {d P : ℕ} {K : Type}

/-- The spatial-hash partitioned server database: `ballBitDB` split across the `P` partitions
along `color = cellColor ∘ cell`. -/
@[expose] def spatialPartitionDB (pp : UFPSIParams d P K) {N : ℕ} (X : Fin N → Fin d → ℤ) :
    PartitionedDB P (colorFiber pp.color) Bool :=
  partitionDB pp.color (pp.ballBitDB X)

/-! ### 3. Round schedule with mandatory dummy padding -/

/-- Explicit enumeration of all `2 ^ d` selectors `Fin d → Bool`. -/
@[expose] def cubeList : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d + 1 => (cubeList d).flatMap fun s => [Fin.cons false s, Fin.cons true s]

/-- `cubeList d` lists every selector. -/
theorem mem_cubeList : ∀ {d : ℕ} (s : Fin d → Bool), s ∈ cubeList d
  | 0, s => by
    simp only [cubeList, List.mem_singleton]
    funext i
    exact i.elim0
  | d + 1, s => by
    simp only [cubeList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail s, mem_cubeList _, ?_⟩
    rw [← Fin.cons_self_tail s]
    cases s 0 <;> simp

/-- `cubeList d` has exactly `2 ^ d` entries. -/
theorem length_cubeList : ∀ d : ℕ, (cubeList d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    rw [cubeList, List.length_flatMap, pow_succ, ← length_cubeList d]
    induction cubeList d with
    | nil => rfl
    | cons a l ih => simp; ring

variable [DecidableEq K]

/-- The client's deduplicated PIR keys: one key per client point and cover selector. -/
@[expose] def clientKeys (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) : List K :=
  ((List.finRange n).flatMap fun b => (cubeList d).map (pp.queryKey (Y b))).dedup

/-- Membership in `clientKeys`. -/
theorem mem_clientKeys_iff (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (k : K) :
    k ∈ clientKeys pp Y ↔ ∃ b s, pp.queryKey (Y b) s = k := by
  simp only [clientKeys, List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map]
  exact exists_congr fun b => ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_cubeList s, h⟩⟩

/-- The client issues at most `n * 2 ^ d` distinct PIR keys. -/
theorem length_clientKeys_le (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) :
    (clientKeys pp Y).length ≤ n * 2 ^ d := by
  refine (List.dedup_sublist _).length_le.trans_eq ?_
  simp [List.length_flatMap, length_cubeList]

/-- Client keys falling into partition `c`, in schedule order. -/
@[expose] def keysOfColor (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (c : Fin P) :
    List (colorFiber pp.color c) :=
  (clientKeys pp Y).filterMap fun k => if h : pp.color k = c then some ⟨k, h⟩ else none

/-- Membership in `keysOfColor`. -/
theorem mem_keysOfColor_iff (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    {c : Fin P} (x : colorFiber pp.color c) : x ∈ keysOfColor pp Y c ↔ x.1 ∈ clientKeys pp Y := by
  simp only [keysOfColor, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hx⟩
    split_ifs at hx with h
    cases hx
    exact hk
  · intro hx
    exact ⟨x.1, hx, by simp [x.2]⟩

/-- Every partition receives at most `n * 2 ^ d` real queries, so `R = n * 2 ^ d` rounds always
suffice. -/
theorem length_keysOfColor_le (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (c : Fin P) : (keysOfColor pp Y c).length ≤ n * 2 ^ d :=
  (List.length_filterMap_le _ _).trans (length_clientKeys_le pp Y)

end Protocol

/-- Round of batch slot `j : Fin (R * P)`. -/
@[expose] def slotRound {R P : ℕ} (j : Fin (R * P)) : Fin R := (finProdFinEquiv.symm j).1

/-- Partition of batch slot `j : Fin (R * P)`. -/
@[expose] def slotColor {R P : ℕ} (j : Fin (R * P)) : Fin P := (finProdFinEquiv.symm j).2

/-- Summing a per-partition quantity over all `R * P` slots gives `R` copies of its sum. -/
theorem sum_slotColor {R P : ℕ} (f : Fin P → ℕ) :
    ∑ j : Fin (R * P), f (slotColor j) = R * ∑ c, f c := by
  rw [← finProdFinEquiv.sum_comp]
  simp [slotColor, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]

/-- The slot carrying round `r` of partition `c`. -/
theorem slotRound_slotColor_mk {R P : ℕ} (r : Fin R) (c : Fin P) :
    slotRound (finProdFinEquiv (r, c)) = r ∧ slotColor (finProdFinEquiv (r, c)) = c := by
  simp [slotRound, slotColor]

/-- `R`-round repetition of a partitioned scheme as one batch scheme over `R * P` slots: slot
`j` runs the protocol of partition `slotColor j`. -/
@[expose] def repeatCPIR {P : ℕ} {ι : Fin P → Type} {β : Type} (S : PartitionedCPIR P ι β)
    (R : ℕ) : PartitionedCPIR (R * P) (fun j => ι (slotColor j)) β :=
  ⟨fun j => S.proto (slotColor j)⟩

/-- `R`-round repetition of a partitioned database. -/
@[expose] def repeatDB {P : ℕ} {ι : Fin P → Type} {β : Type} (D : PartitionedDB P ι β) (R : ℕ) :
    PartitionedDB (R * P) (fun j => ι (slotColor j)) β :=
  fun j => D (slotColor j)

section Schedule

variable {d P : ℕ} {K : Type} [DecidableEq K]

/-- Batch index of slot `j`: the `slotRound j`-th real key of partition `slotColor j`, or the
public dummy key when that partition has fewer real keys (mandatory dummy padding). -/
@[expose] def scheduleIdx (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) :
    (j : Fin (pp.R * P)) → colorFiber pp.color (slotColor j) :=
  fun j =>
    ((keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]?).getD (pp.dummyKey (slotColor j))

/-- The real key (if any) carried by slot `j`; `none` marks a dummy slot. -/
@[expose] def slotKey (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) : Option K :=
  ((keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]?).map Subtype.val

/-- A real slot queries exactly its real key. -/
theorem scheduleIdx_val_of_slotKey (pp : UFPSIParams d P K) {n : ℕ} {Y : Fin n → Fin d → ℤ}
    {j : Fin (pp.R * P)} {k : K} (h : slotKey pp Y j = some k) : (scheduleIdx pp Y j).1 = k := by
  simp only [slotKey, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  simp [scheduleIdx, hx]

/-- **Dummy padding**: a slot beyond the real load of its partition queries the dummy key. -/
theorem scheduleIdx_eq_dummy (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) (h : (keysOfColor pp Y (slotColor j)).length ≤ slotRound j) :
    scheduleIdx pp Y j = pp.dummyKey (slotColor j) := by
  simp [scheduleIdx, List.getElem?_eq_none h]

/-- Every scheduled slot is either a dummy slot or a real slot carrying a client key. -/
theorem scheduleIdx_cases (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (j : Fin (pp.R * P)) :
    scheduleIdx pp Y j = pp.dummyKey (slotColor j) ∨ (scheduleIdx pp Y j).1 ∈ clientKeys pp Y := by
  rcases h : (keysOfColor pp Y (slotColor j))[(slotRound j : ℕ)]? with _ | x
  · left
    simp [scheduleIdx, h]
  · right
    simp only [scheduleIdx, h]
    exact (mem_keysOfColor_iff pp Y x).mp (List.mem_of_getElem? h)

/-- Unfolded form of `slotKey` at the slot carrying round `r` of partition `c`. -/
theorem slotKey_mk (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ) (r : Fin pp.R)
    (c : Fin P) :
    slotKey pp Y (finProdFinEquiv (r, c)) = ((keysOfColor pp Y c)[(r : ℕ)]?).map Subtype.val := by
  obtain ⟨h1, h2⟩ := slotRound_slotColor_mk r c
  unfold slotKey
  rw [h1, h2]

/-- If no partition is overloaded (`≤ R` real keys each), every client key occupies a slot. -/
theorem exists_slotKey_of_mem (pp : UFPSIParams d P K) {n : ℕ} {Y : Fin n → Fin d → ℤ}
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) {k : K} (hk : k ∈ clientKeys pp Y) :
    ∃ j, slotKey pp Y j = some k := by
  have hmem : (⟨k, rfl⟩ : colorFiber pp.color (pp.color k)) ∈ keysOfColor pp Y (pp.color k) :=
    (mem_keysOfColor_iff pp Y _).mpr hk
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  refine ⟨finProdFinEquiv (⟨r, hr.trans_le (hload _)⟩, pp.color k), ?_⟩
  rw [slotKey_mk, List.getElem?_eq_getElem hr, hget]
  rfl

end Schedule

/-! ### 4. The unbalanced fuzzy-PSI protocol and its unified execution distribution -/

/-- One execution transcript: the framed server-visible query word, the total number of bits
exchanged, and the client's output set. -/
structure Transcript (n : ℕ) where
  /-- Prefix-free framed tuple of all `R * P` slot queries (the server's entire view). -/
  queryWord : List Bool
  /-- Total query plus answer bit length over all `R * P` slots. -/
  comm : ℕ
  /-- Client output: indices of client points declared to be fuzzy matches. -/
  output : Finset (Fin n)

section Execution

variable {d P : ℕ} {K : Type} [DecidableEq K]

/-- Client output from the `R * P` retrieved bits: `Y b` is declared matched if some real slot
whose key addresses `Y b` returned `true`. -/
@[expose] def clientOutput (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (res : Fin (pp.R * P) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun b =>
    ∃ j, ((slotKey pp Y j).any fun k => decide (pp.point k = Y b) && res j) = true

/-- Transcript produced from sampled client states and queries `stq`. -/
@[expose] def transcriptOf (pp : UFPSIParams d P K) (S : PartitionedCPIR P (colorFiber pp.color))
    {N n : ℕ} (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) (κ : ℕ)
    (stq : ((j : Fin (pp.R * P)) → List Bool) × ((j : Fin (pp.R * P)) → List Bool)) :
    Transcript n :=
  let ans := batchAnswer (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R) stq.2
  { queryWord := encodeWordVec stq.2
    comm := ∑ j, ((stq.2 j).length + (ans j).length)
    output := clientOutput pp Y (batchReconstruct (repeatCPIR S pp.R) κ (scheduleIdx pp Y) stq.1
      ans) }

/-- **Unbalanced `L_∞` fuzzy PSI (`unbalancedFPSI`)**: one batch of `R * P` independent cPIR
slot queries on the spatial-hash partitioned ball-membership database, with every partition
queried in every round (real or dummy key). Correctness, communication, and client privacy are
all stated about this single execution distribution. -/
@[expose] def unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) : ProbComp (Transcript n) :=
  transcriptOf pp S X Y κ <$> batchQuery (repeatCPIR S pp.R) κ (scheduleIdx pp Y)

/-- The client output marginal of `unbalancedFPSI` is the output of the batch run. -/
theorem eval_map_output_unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      (ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y))).map (clientOutput pp Y) := by
  simp only [unbalancedFPSI, batchRun, pmf_norm, PMF.map_comp]
  rfl

/-- The server-view marginal of `unbalancedFPSI` is the framed batch query word. -/
theorem eval_map_queryWord_unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.queryWord =
      ProbComp.eval (batchServerQueryWord (repeatCPIR S pp.R) κ (scheduleIdx pp Y)) := by
  simp only [unbalancedFPSI, batchServerQueryWord, batchServerQuery, pmf_norm, PMF.map_comp]
  rfl

/-- With perfectly correct per-partition cPIR, the retrieved slot bits are exactly the
ball-membership bits of the scheduled keys. -/
theorem unbalancedFPSI_retrieved (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y)) =
      PMF.pure fun j => pp.ballBitDB X (scheduleIdx pp Y j).1 :=
  isCorrect_partitionedCPIR (repeatCPIR S pp.R) (fun j => hS (slotColor j)) κ _ _

/-- Exact decoding of the retrieved bits: zero false negatives (every match has a scheduled real
slot when no partition is overloaded) and zero false positives (exact ball-membership bits). -/
theorem clientOutput_retrieved (pp : UFPSIParams d P K) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) :
    clientOutput pp Y (fun j => pp.ballBitDB X (scheduleIdx pp Y j).1) = fuzzyMatch pp.δ X Y := by
  ext b
  simp only [clientOutput, fuzzyMatch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rcases hk : slotKey pp Y j with _ | k
    · simp [hk] at hj
    · simp only [hk, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨hpt, hbit⟩ := hj
      simpa only [UFPSIParams.ballBitDB, scheduleIdx_val_of_slotKey pp hk, hpt, ballBit,
        decide_eq_true_eq] using hbit
  · intro hb
    obtain ⟨j, hj⟩ := exists_slotKey_of_mem pp hload
      ((mem_clientKeys_iff pp Y _).mpr ⟨b, fun _ => false, rfl⟩)
    refine ⟨j, ?_⟩
    simp only [hj, Option.any_some, UFPSIParams.ballBitDB, scheduleIdx_val_of_slotKey pp hj,
      pp.point_queryKey hfaith, ballBit, decide_true, Bool.true_and, decide_eq_true_eq]
    exact hb

/-- **Exact correctness (`unbalancedFPSI_correct`)**: with perfectly correct per-partition cPIR,
faithful keys, and no overloaded partition (`≤ R` real keys each; `R = n * 2 ^ d` always
suffices), the client outputs exactly `{b | ∃ i, distLinf (Y b) (X i) ≤ δ}` with probability
one: zero false negatives and zero false positives. -/
theorem unbalancedFPSI_correct (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      PMF.pure (fuzzyMatch pp.δ X Y) := by
  rw [eval_map_output_unbalancedFPSI, unbalancedFPSI_retrieved pp S hS, PMF.pure_map,
    clientOutput_retrieved pp X hfaith hload]

/-- Exact correctness with the always-sufficient round count `n * 2 ^ d ≤ R`. -/
theorem unbalancedFPSI_correct_of_le (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hR : n * 2 ^ d ≤ pp.R) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      PMF.pure (fuzzyMatch pp.δ X Y) :=
  unbalancedFPSI_correct pp S hS X hfaith (fun c => (length_keysOfColor_le pp Y c).trans hR) κ

/-- **Communication bound (`unbalancedFPSI_comm_bound`)**: if partition `c` uses a cPIR with
worst-case communication `B c`, every execution exchanges at most `R * ∑ c, B c κ` bits. -/
theorem unbalancedFPSI_comm_bound (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) {t : Transcript n}
    (ht : t ∈ (ProbComp.eval (unbalancedFPSI pp S X Y κ)).support) :
    t.comm ≤ pp.R * ∑ c : Fin P, B c κ := by
  simp only [unbalancedFPSI, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  obtain ⟨⟨st, qs⟩, hstq, rfl⟩ := ht
  rw [← sum_slotColor]
  exact hasCommBound_partitionedCPIR (repeatCPIR S pp.R) (B := fun j => B (slotColor j))
    (fun j => hB (slotColor j)) κ _ _ st qs hstq

/-- **Sublinear communication**: if every partition's cPIR costs at most `b` bits and
`R * (P * b) < M`, then every execution exchanges strictly fewer than `M` bits (e.g. `M = N` for
a server set of size `N`). -/
theorem unbalancedFPSI_comm_lt (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) {b M : ℕ} (hb : ∀ c, B c κ ≤ b) (hM : pp.R * (P * b) < M)
    {t : Transcript n} (ht : t ∈ (ProbComp.eval (unbalancedFPSI pp S X Y κ)).support) :
    t.comm < M := by
  refine lt_of_le_of_lt ((unbalancedFPSI_comm_bound pp S hB X Y κ ht).trans ?_) hM
  refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun c _ => hb c).trans_eq ?_)
  simp

private theorem bind_queryWord_eq (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment) :
    ((ProbComp.eval (unbalancedFPSI pp S X Y κ)).bind fun t => ProbComp.eval (A t.queryWord)) =
      ProbComp.eval (batchServerQuery (repeatCPIR S pp.R) κ (scheduleIdx pp Y) >>=
        fun qs => A (encodeWordVec qs)) := by
  have h := congrArg (fun p => p.bind fun w => ProbComp.eval (A w))
    (eval_map_queryWord_unbalancedFPSI pp S X Y κ)
  simp only [PMF.bind_map] at h
  refine h.trans ?_
  simp only [batchServerQueryWord, encodeWordVec, pmf_norm]

/-- **Concrete `R * P`-slot hybrid bound**: the advantage of any test `A` on the server's view
for client sets `Y₀` versus `Y₁` (of possibly different sizes) is at most the sum of the `R * P`
single-slot cPIR advantages of `partitionedCPIR_parallel_advantage_le_sum`. -/
theorem unbalancedFPSI_client_advantage_le_sum (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ)
    (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment) :
    Game.advantage
        ((ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).bind fun t => ProbComp.eval (A t.queryWord))
        ((ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).bind fun t => ProbComp.eval (A t.queryWord))
      ≤ ∑ j : Fin (pp.R * P),
        Game.advantage
          (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₀ j) >>=
            slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
              (fun qs => A (encodeWordVec qs)) κ j))
          (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₁ j) >>=
            slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
              (fun qs => A (encodeWordVec qs)) κ j)) := by
  rw [bind_queryWord_eq, bind_queryWord_eq]
  exact partitionedCPIR_parallel_advantage_le_sum _ _ _ κ _

/-- Uniform corollary: if every slot advantage is at most `ε`, the server's advantage in telling
`Y₀` from `Y₁` is at most `R * P * ε`. -/
theorem unbalancedFPSI_client_advantage_le_mul (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ)
    (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment)
    {ε : ℝ≥0}
    (hslot : ∀ j : Fin (pp.R * P),
      Game.advantage
        (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₀ j) >>=
          slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
            (fun qs => A (encodeWordVec qs)) κ j))
        (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₁ j) >>=
          slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
            (fun qs => A (encodeWordVec qs)) κ j)) ≤ ε) :
    Game.advantage
        ((ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).bind fun t => ProbComp.eval (A t.queryWord))
        ((ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).bind fun t => ProbComp.eval (A t.queryWord))
      ≤ (pp.R * P : ℕ) * ε := by
  rw [bind_queryWord_eq, bind_queryWord_eq]
  exact partitionedCPIR_parallel_advantage_le_mul _ _ _ κ _ hslot

/-- **Computational client privacy (`unbalancedFPSI_client_private`)**: if every per-partition
cPIR is `IsCompPrivate` with uniform strict-PPT query samplers, then for any two client sets
`Y₀, Y₁` (even of different sizes) the server's views in `unbalancedFPSI` are
`ComputationallyIndistinguishable`; in particular the server never learns which partitions hold
real queries. -/
theorem unbalancedFPSI_client_private (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hpriv : ∀ c, (S.proto c).IsCompPrivate)
    (hppt : ∀ c i, IsPPTOn encUnary encBits (fun κ => (S.proto c).serverQuery κ i))
    {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ) (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) :
    ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).map Transcript.queryWord)
      (fun κ => (ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).map Transcript.queryWord) := by
  simp only [eval_map_queryWord_unbalancedFPSI]
  exact isCompPrivate_partitionedCPIR (repeatCPIR S pp.R) (fun j => hpriv (slotColor j))
    (scheduleIdx pp Y₀) (scheduleIdx pp Y₁) (fun j => hppt _ _) (fun j => hppt _ _)

/-- **Retrieval-level sender privacy of exact ball bits**: if two server sets induce the same
ideal output on `Y` and agree on the (public, input-independent) dummy keys, the client's
retrieved bits have identical distributions; nothing about non-matching centers is retrieved. -/
theorem unbalancedFPSI_retrieval_sender_private (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect)
    {N N' n : ℕ} {X : Fin N → Fin d → ℤ} {X' : Fin N' → Fin d → ℤ} {Y : Fin n → Fin d → ℤ}
    (hfaith : pp.IsFaithfulOn Y) (hmatch : fuzzyMatch pp.δ X Y = fuzzyMatch pp.δ X' Y)
    (hdummy : ∀ c, pp.ballBitDB X (pp.dummy c).1 = pp.ballBitDB X' (pp.dummy c).1) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y)) =
      ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X') pp.R)
        (scheduleIdx pp Y)) := by
  rw [unbalancedFPSI_retrieved pp S hS, unbalancedFPSI_retrieved pp S hS]
  congr 1
  funext j
  rcases scheduleIdx_cases pp Y j with h | h
  · rw [h]
    exact hdummy _
  · obtain ⟨b, s, hk⟩ := (mem_clientKeys_iff pp Y _).mp h
    rw [← hk]
    simp only [UFPSIParams.ballBitDB, pp.point_queryKey hfaith, ballBit_eq_decide_mem_fuzzyMatch,
      hmatch]

end Execution

/-! ### 5. The raw-center leakage trap -/

section RawCenter

variable {d N : ℕ}

/-- The naive (insecure) cell payload: the raw server center stored in grid cell `g`, if any. -/
@[expose] def rawCenterAt (δ : ℕ) (X : Fin N → Fin d → ℤ) (g : Fin d → ℤ) :
    Option (Fin d → ℤ) :=
  ((List.finRange N).find? fun i => decide (gridCell (2 * δ + 1) (X i) = g)).map X

/-- On a `2δ`-separated server set, the raw payload of an occupied cell is its unique center. -/
theorem rawCenterAt_eq_some {δ : ℕ} {X : Fin N → Fin d → ℤ} (hX : IsSeparated δ X) {i : Fin N}
    {g : Fin d → ℤ} (hi : gridCell (2 * δ + 1) (X i) = g) : rawCenterAt δ X g = some (X i) := by
  unfold rawCenterAt
  rcases h : (List.finRange N).find? (fun i => decide (gridCell (2 * δ + 1) (X i) = g)) with
    _ | j
  · rw [List.find?_eq_none] at h
    exact absurd (decide_eq_true hi) (h i (List.mem_finRange i))
  · have hj : gridCell (2 * δ + 1) (X j) = g := by simpa using List.find?_some h
    rw [Option.map_some, gridCell_injective_of_separated hX (hj.trans hi.symm)]

/-- The raw payload of an empty cell is `none`. -/
theorem rawCenterAt_eq_none {δ : ℕ} {X : Fin N → Fin d → ℤ} {g : Fin d → ℤ}
    (h : ∀ i, gridCell (2 * δ + 1) (X i) ≠ g) : rawCenterAt δ X g = none := by
  unfold rawCenterAt
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro i _ hi
  exact h i (of_decide_eq_true hi)

/-- The naive raw-center partitioned database: key `k` stores `rawCenterAt δ X (cell k)`. -/
@[expose] def rawCenterDB {P : ℕ} {K : Type} (pp : UFPSIParams d P K) (X : Fin N → Fin d → ℤ) :
    PartitionedDB P (colorFiber pp.color) (Option (Fin d → ℤ)) :=
  partitionDB pp.color fun k => rawCenterAt pp.δ X (pp.cell k)

private theorem distLinf_const (hd : 0 < d) (a b : ℤ) :
    distLinf (fun _ : Fin d => a) (fun _ => b) = (a - b).natAbs :=
  le_antisymm (distLinf_le_iff.mpr fun _ => le_rfl)
    (natAbs_sub_le_distLinf (fun _ : Fin d => a) (fun _ => b) ⟨0, hd⟩)

private theorem ediv_eq_of_le_of_lt {a w q : ℤ} (hw : 0 < w) (h₁ : w * q ≤ a)
    (h₂ : a < w * q + w) : a / w = q :=
  ((Int.ediv_emod_unique (r := a - w * q) hw).mpr ⟨by ring, by linarith, by linarith⟩).1

/-- **Raw-center leakage (`unbalancedFPSI_rawCenter_leakage`)**: in every dimension `d > 0` and
radius `δ > 0`, the client point `y = (2δ, …, 2δ)` matches neither `X = {(4δ, …, 4δ)}` nor
`X' = {(8δ + 4, …)}` (identical ideal outputs), yet the raw-center payload of the cover cell
`coverCell δ y (fun _ => true)` returns the non-matching center `X 0` at distance exactly
`2 * δ > δ` for `X` and `none` for `X'`, so raw cell-center storage breaks sender privacy, while
the exact ball bits of `y` agree (`false`) on both. -/
theorem unbalancedFPSI_rawCenter_leakage (hd : 0 < d) {δ : ℕ} (hδ : 0 < δ) :
    let y : Fin d → ℤ := fun _ => 2 * δ
    let X : Fin 1 → Fin d → ℤ := fun _ _ => 4 * δ
    let X' : Fin 1 → Fin d → ℤ := fun _ _ => 8 * δ + 4
    fuzzyMatch δ X (fun _ : Fin 1 => y) = ∅ ∧ fuzzyMatch δ X' (fun _ : Fin 1 => y) = ∅ ∧
      rawCenterAt δ X (coverCell δ y fun _ => true) = some (X 0) ∧
      distLinf y (X 0) = 2 * δ ∧ δ < distLinf y (X 0) ∧
      rawCenterAt δ X' (coverCell δ y fun _ => true) = none ∧
      ballBit δ X y = false ∧ ballBit δ X' y = false := by
  intro y X X'
  have hw : (0 : ℤ) < ((2 * δ + 1 : ℕ) : ℤ) := by positivity
  have hcast : ((2 * δ + 1 : ℕ) : ℤ) = 2 * (δ : ℤ) + 1 := by push_cast; ring
  have hcov : coverCell δ y (fun _ => true) = fun _ => 1 := funext fun _ => by
    simp only [coverCell, ↓reduceIte, y]
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hX : gridCell (2 * δ + 1) (X 0) = fun _ => 1 := funext fun _ => by
    simp only [gridCell, X]
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hX' : gridCell (2 * δ + 1) (X' 0) = fun _ => 4 := funext fun _ => by
    simp only [gridCell, X']
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hd₀ : distLinf y (X 0) = 2 * δ := by
    simp only [y, X, distLinf_const hd]
    omega
  have hd₁ : distLinf y (X' 0) = 6 * δ + 4 := by
    simp only [y, X', distLinf_const hd]
    omega
  have hsep : IsSeparated δ X := fun i j hij => absurd (Subsingleton.elim i j) hij
  have hnm : ∀ i, ¬ distLinf y (X i) ≤ δ := fun i => by
    rw [Subsingleton.elim i 0, hd₀]; omega
  have hnm' : ∀ i, ¬ distLinf y (X' i) ≤ δ := fun i => by
    rw [Subsingleton.elim i 0, hd₁]; omega
  refine ⟨?_, ?_, rawCenterAt_eq_some hsep (i := 0) (hX.trans hcov.symm), hd₀, by omega,
    rawCenterAt_eq_none fun i => ?_, ?_, ?_⟩
  · simpa [fuzzyMatch, Finset.filter_eq_empty_iff] using hnm
  · simpa [fuzzyMatch, Finset.filter_eq_empty_iff] using hnm'
  · rw [Subsingleton.elim i 0, hX', hcov]
    intro h
    have := congrFun h ⟨0, hd⟩
    omega
  · simpa [ballBit] using hnm
  · simpa [ballBit] using hnm'

/-- **Protocol-level raw-center leakage**: with any perfectly correct cPIR on the raw-center
database, if two server sets disagree on the raw payload of one cover cell of a client point,
the client's retrieved distributions differ (a deterministic client distinguisher exists), even
when the ideal fuzzy-PSI outputs coincide as in `unbalancedFPSI_rawCenter_leakage`. -/
theorem rawCenterPIR_retrieved_ne {P : ℕ} {K : Type} [DecidableEq K] (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color) (Option (Fin d → ℤ)))
    (hS : ∀ c, (S.proto c).IsCorrect) {N' n : ℕ} {X : Fin N → Fin d → ℤ}
    {X' : Fin N' → Fin d → ℤ} {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) (b : Fin n) (s : Fin d → Bool)
    (hne : rawCenterAt pp.δ X (coverCell pp.δ (Y b) s) ≠
      rawCenterAt pp.δ X' (coverCell pp.δ (Y b) s)) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (rawCenterDB pp X) pp.R)
        (scheduleIdx pp Y)) ≠
      ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (rawCenterDB pp X') pp.R)
        (scheduleIdx pp Y)) := by
  rw [isCorrect_partitionedCPIR _ (fun j => hS (slotColor j)),
    isCorrect_partitionedCPIR _ (fun j => hS (slotColor j))]
  intro h
  have hfun := Set.singleton_eq_singleton_iff.mp
    (by simpa only [PMF.support_pure] using congrArg PMF.support h)
  obtain ⟨j, hj⟩ := exists_slotKey_of_mem pp hload
    ((mem_clientKeys_iff pp Y _).mpr ⟨b, s, rfl⟩)
  have hval := congrFun hfun j
  simp only [repeatDB, rawCenterDB, partitionDB, scheduleIdx_val_of_slotKey pp hj,
    (hfaith b s).1] at hval
  exact hne hval

end RawCenter

/-! ### 6. Trivial download cPIR and concrete non-vacuity witness -/

section Download

variable (ι : Type) [Fintype ι]

/-- Trivial download cPIR on a finite table: the client sends the empty query and the server
returns the whole table in a fixed enumeration (perfectly correct and perfectly private, with
communication `Fintype.card ι`). -/
@[expose] noncomputable def downloadCPIR : SingleServerCPIR ι Bool where
  query _ _ := pure ([], [])
  answer _ x _ := List.ofFn fun j => x ((Fintype.equivFin ι).symm j)
  reconstruct _ i _ ans := ans.getD (Fintype.equivFin ι i) false

/-- `downloadCPIR` is perfectly correct. -/
theorem isCorrect_downloadCPIR : (downloadCPIR ι).IsCorrect := by
  intro n x i
  simp [SingleServerCPIR.run, downloadCPIR]

/-- `downloadCPIR` communicates exactly `Fintype.card ι` bits. -/
theorem hasCommBound_downloadCPIR : (downloadCPIR ι).HasCommBound fun _ => Fintype.card ι := by
  intro n x i r q h
  simp only [downloadCPIR, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [downloadCPIR]

/-- `downloadCPIR` is (perfectly, hence computationally) private. -/
theorem isCompPrivate_downloadCPIR : (downloadCPIR ι).IsCompPrivate :=
  fun _ _ => ComputationallyIndistinguishable.refl _

end Download

section Witness

private abbrev WKey : Type := (Fin 2 → Fin 2) × (Fin 2 → Fin 4)

private def wCellColor (g : Fin 2 → ℤ) : Fin 4 :=
  ⟨(2 * g 0 + g 1).toNat % 4, Nat.mod_lt _ (by norm_num)⟩

private def wKeyOf (g o : Fin 2 → ℤ) : WKey :=
  (fun i => ⟨(g i).toNat % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun i => ⟨(o i + 1).toNat % 4, Nat.mod_lt _ (by norm_num)⟩)

private def wCell (k : WKey) : Fin 2 → ℤ := fun i => ((k.1 i : ℕ) : ℤ)

private def wOffset (k : WKey) : Fin 2 → ℤ := fun i => ((k.2 i : ℕ) : ℤ) - 1

private def wDummyKey (c : Fin 4) : WKey :=
  (![⟨c.val / 2, by have := c.isLt; omega⟩, ⟨c.val % 2, by have := c.isLt; omega⟩], fun _ => 3)

private theorem wDummyKey_color : ∀ c, wCellColor (wCell (wDummyKey c)) = c := by decide

private def wParams : UFPSIParams 2 4 WKey where
  δ := 1
  R := 1
  key := wKeyOf
  cell := wCell
  offset := wOffset
  cellColor := wCellColor
  dummy c := ⟨wDummyKey c, wDummyKey_color c⟩

private def wX : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![4, 4], ![0, 8], ![8, 0]]

private def wYin : Fin 1 → Fin 2 → ℤ := ![![1, 1]]

private def wYout : Fin 1 → Fin 2 → ℤ := ![![2, 2]]

private noncomputable def wS : PartitionedCPIR 4 (colorFiber wParams.color) :=
  ⟨fun c => downloadCPIR (colorFiber wParams.color c)⟩

private theorem wX_separated : IsSeparated 1 wX := by
  unfold IsSeparated
  decide

private theorem wYin_faithful : wParams.IsFaithfulOn wYin := by
  unfold UFPSIParams.IsFaithfulOn
  decide

private theorem wYout_faithful : wParams.IsFaithfulOn wYout := by
  unfold UFPSIParams.IsFaithfulOn
  decide

private theorem wYin_load : ∀ c, (keysOfColor wParams wYin c).length = if c = 0 then 1 else 0 := by
  decide

private theorem wYout_load : ∀ c, (keysOfColor wParams wYout c).length = 1 := by decide

private theorem wMatch_in : fuzzyMatch 1 wX wYin = {0} := by decide

private theorem wMatch_out : fuzzyMatch 1 wX wYout = ∅ := by decide

private theorem wS_correct : ∀ c, (wS.proto c).IsCorrect := fun _ => isCorrect_downloadCPIR _

private theorem wS_comm : ∀ c, (wS.proto c).HasCommBound
    fun _ => Fintype.card (colorFiber wParams.color c) :=
  fun _ => hasCommBound_downloadCPIR _

/-- **Concrete non-vacuity witness (`d = 2, δ = 1, P = 4`)**: for the `2δ`-separated server set
`X = {(0,0), (4,4), (0,8), (8,0)}` (`N = 4`), a key space of `64` (cell, offset) keys hashed into
`P = 4` partitions by cell, `R = 1` round, and perfectly correct and private download cPIR on
every partition, the single execution distribution `unbalancedFPSI` jointly witnesses:
1. exact match: client `{(1,1)}` outputs `{0}` (`(1,1)` is within `1` of `(0,0)`);
2. exact non-match: client `{(2,2)}` outputs `∅`;
3. dummy padding: the cover of `(1,1)` hits only partition `0`, so partitions `1, 2, 3` are
   queried with their public dummy keys, while the four cover cells of `(2,2)` fill all four
   partitions with real keys;
4. the concrete communication bound `R * ∑ c, |partition c| = 1 * 64`;
5. the raw-center leakage: the cover cell `(1,1)` of `(2,2)` stores the non-matching center
   `(4,4)` at distance `2 = 2 * δ > δ`. -/
theorem witness_mwzl26_d2_delta1_P4 :
    let X : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![4, 4], ![0, 8], ![8, 0]]
    let yIn : Fin 1 → Fin 2 → ℤ := ![![1, 1]]
    let yOut : Fin 1 → Fin 2 → ℤ := ![![2, 2]]
    IsSeparated 1 X ∧ fuzzyMatch 1 X yIn = {0} ∧ fuzzyMatch 1 X yOut = ∅ ∧
      ∃ (pp : UFPSIParams 2 4 ((Fin 2 → Fin 2) × (Fin 2 → Fin 4)))
        (S : PartitionedCPIR 4 (colorFiber pp.color)),
        pp.δ = 1 ∧ pp.R = 1 ∧ (∀ c, (S.proto c).IsCorrect ∧ (S.proto c).IsCompPrivate) ∧
        (∀ κ, (ProbComp.eval (unbalancedFPSI pp S X yIn κ)).map Transcript.output =
          PMF.pure {0}) ∧
        (∀ κ, (ProbComp.eval (unbalancedFPSI pp S X yOut κ)).map Transcript.output =
          PMF.pure ∅) ∧
        (keysOfColor pp yIn 0).length = 1 ∧
        (∀ j : Fin (pp.R * 4), slotColor j ≠ 0 →
          scheduleIdx pp yIn j = pp.dummyKey (slotColor j)) ∧
        (∀ c, (keysOfColor pp yOut c).length = 1) ∧
        (∀ κ t, t ∈ (ProbComp.eval (unbalancedFPSI pp S X yIn κ)).support → t.comm ≤ 64) ∧
        rawCenterAt 1 X (coverCell 1 (yOut 0) fun _ => true) = some (X 1) ∧
        distLinf (yOut 0) (X 1) = 2 * 1 ∧ 1 < distLinf (yOut 0) (X 1) := by
  intro X yIn yOut
  have hloadIn : ∀ c, (keysOfColor wParams wYin c).length ≤ wParams.R := fun c => by
    rw [wYin_load]; split_ifs <;> decide
  have hloadOut : ∀ c, (keysOfColor wParams wYout c).length ≤ wParams.R := fun c => by
    rw [wYout_load]; rfl
  have hcard : ∑ c : Fin 4, Fintype.card (colorFiber wParams.color c) = 64 := by
    rw [partitionedDB_oneScan_work_eq]
    simp [WKey]
  refine ⟨wX_separated, wMatch_in, wMatch_out, wParams, wS, rfl, rfl,
    fun c => ⟨wS_correct c, isCompPrivate_downloadCPIR _⟩, fun κ => ?_, fun κ => ?_,
    wYin_load 0, fun j hj => ?_, wYout_load, fun κ t ht => ?_, by decide, by decide,
    by decide⟩
  · exact (unbalancedFPSI_correct wParams wS wS_correct wX wYin_faithful hloadIn κ).trans
      (congrArg PMF.pure wMatch_in)
  · exact (unbalancedFPSI_correct wParams wS wS_correct wX wYout_faithful hloadOut κ).trans
      (congrArg PMF.pure wMatch_out)
  · refine scheduleIdx_eq_dummy wParams wYin j ?_
    rw [wYin_load]
    simp [hj]
  · have h := unbalancedFPSI_comm_bound wParams wS wS_comm wX wYin κ ht
    rw [hcard] at h
    simpa [wParams] using h

end Witness

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.UnbalancedFuzzyPSI
