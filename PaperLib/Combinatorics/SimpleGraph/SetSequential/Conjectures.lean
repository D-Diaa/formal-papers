module

public import PaperLib.Combinatorics.SimpleGraph.SetSequential.Basic
public import PaperLib.Combinatorics.SimpleGraph.SetSequential.PairPartition

import PaperLib.Combinatorics.SimpleGraph.SetSequential.Obstructions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Open Conjectures on Set-Sequential Odd Trees and Binary Pair Partitions

Canonical open-conjecture `Prop` predicates (under standard Lean axioms) for the Odd Tree
Conjecture on set-sequential graphs, the Balister–Győri–Schelp pair-partition conjecture on
$\mathbb{F}_2^n$, and the Eckels–Győri–Liu–Nasir Pairing Conjecture, together with equivalence
and elimination interfaces, conditional implications, unconditional low-order base cases, and
hypothesis-sharpness witnesses:

1. **Odd Tree Conjecture (`namespace PaperLib.SimpleGraph`)**:
   - `PaperLib.SimpleGraph.OddTreeConjectureAt`, `PaperLib.SimpleGraph.OddTreeConjecture`: every
     finite tree on $2^n$ vertices in which every vertex has odd degree admits a set-sequential
     labeling (in the sense of Acharya and Hegde 1985; conjectured and studied in Golowich and
     Kim 2020 and Eckels, Győri, Liu, and Nasir 2020).
   - Equivalence across arbitrary `[Fintype V]` vertex types
     (`PaperLib.SimpleGraph.oddTreeConjectureAt_iff_forall_type`,
     `PaperLib.SimpleGraph.oddTreeConjecture_iff_forall_type`) and elimination lemmas
     (`PaperLib.SimpleGraph.OddTreeConjectureAt.isSetSequential`,
     `PaperLib.SimpleGraph.OddTreeConjectureAt.isSetSequential_of_ncard`,
     `PaperLib.SimpleGraph.OddTreeConjecture.isSetSequential`,
     `PaperLib.SimpleGraph.OddTreeConjecture.isSetSequential_of_ncard`).
   - Unconditional base cases `PaperLib.SimpleGraph.oddTreeConjectureAt_zero`,
     `PaperLib.SimpleGraph.oddTreeConjectureAt_one`, and
     `PaperLib.SimpleGraph.oddTreeConjectureAt_two`, together with the even-degree sharpness
     obstruction `PaperLib.SimpleGraph.not_oddTreeConjecture_without_odd_degree` (via
     `PaperLib.SimpleGraph.not_isSetSequential_pathGraph_four`).
2. **Balister–Győri–Schelp Pair-Partition Conjecture & Pairing Conjecture
   (`namespace PaperLib.ZMod`)**:
   - `PaperLib.ZMod.BalisterPairPartitionConjectureAt`,
     `PaperLib.ZMod.BalisterPairPartitionConjecture`: every zero-sum family of $2^{n-1}$ nonzero
     vectors in $\mathbb{F}_2^n$ ($n \ge 2$) admits a pair partition of $\mathbb{F}_2^n$
     (Balister, Győri, and Schelp 2011; also studied in Golowich and Kim 2020 and Eckels, Győri,
     Liu, and Nasir 2020).
   - `PaperLib.ZMod.PairingConjectureAt`, `PaperLib.ZMod.PairingConjecture`: the paired special
     case where consecutive pairs $v_{2i} = v_{2i+1}$ agree (Eckels, Győri, Liu, and Nasir 2020).
   - Unmarked conditional reductions
     `PaperLib.ZMod.pairingConjectureAt_of_balisterPairPartitionConjectureAt` and
     `PaperLib.ZMod.pairingConjecture_of_balisterPairPartitionConjecture`.
   - Unconditional base cases `PaperLib.ZMod.balisterPairPartitionConjectureAt_two`,
     `PaperLib.ZMod.pairingConjectureAt_two`, and `PaperLib.ZMod.pairingConjectureAt_three` via
     `PaperLib.ZMod.exists_isPairPartition_of_first_half_eq_of_pair_eq`, and sharpness
     obstructions `PaperLib.ZMod.not_balisterPairPartition_without_zero_sum`,
     `PaperLib.ZMod.not_balisterPairPartition_without_ne_zero`, and
     `PaperLib.ZMod.not_pairingConjecture_without_ne_zero`.

## Main declarations

- `PaperLib.SimpleGraph.OddTreeConjectureAt`, `PaperLib.SimpleGraph.oddTreeConjectureAt_def`,
  `PaperLib.SimpleGraph.oddTreeConjectureAt_iff_forall_type`,
  `PaperLib.SimpleGraph.OddTreeConjectureAt.isSetSequential`,
  `PaperLib.SimpleGraph.OddTreeConjectureAt.isSetSequential_of_ncard`.
- `PaperLib.SimpleGraph.OddTreeConjecture`, `PaperLib.SimpleGraph.oddTreeConjecture_def`,
  `PaperLib.SimpleGraph.oddTreeConjecture_iff`,
  `PaperLib.SimpleGraph.oddTreeConjecture_iff_forall_type`,
  `PaperLib.SimpleGraph.OddTreeConjecture.isSetSequential`,
  `PaperLib.SimpleGraph.OddTreeConjecture.isSetSequential_of_ncard`.
- `PaperLib.SimpleGraph.oddTreeConjectureAt_zero`,
  `PaperLib.SimpleGraph.oddTreeConjectureAt_one`,
  `PaperLib.SimpleGraph.oddTreeConjectureAt_two`,
  `PaperLib.SimpleGraph.not_oddTreeConjecture_without_odd_degree`.
- `PaperLib.ZMod.BalisterPairPartitionConjectureAt`,
  `PaperLib.ZMod.balisterPairPartitionConjectureAt_def`,
  `PaperLib.ZMod.BalisterPairPartitionConjecture`,
  `PaperLib.ZMod.balisterPairPartitionConjecture_def`,
  `PaperLib.ZMod.balisterPairPartitionConjecture_iff`.
- `PaperLib.ZMod.PairingConjectureAt`, `PaperLib.ZMod.pairingConjectureAt_def`,
  `PaperLib.ZMod.PairingConjecture`, `PaperLib.ZMod.pairingConjecture_def`,
  `PaperLib.ZMod.pairingConjecture_iff`.
- `PaperLib.ZMod.pairingConjectureAt_of_balisterPairPartitionConjectureAt`,
  `PaperLib.ZMod.pairingConjecture_of_balisterPairPartitionConjecture`,
  `PaperLib.ZMod.balisterPairPartitionConjectureAt_two`,
  `PaperLib.ZMod.pairingConjectureAt_two`, `PaperLib.ZMod.pairingConjectureAt_three`.
- `PaperLib.ZMod.not_balisterPairPartition_without_zero_sum`,
  `PaperLib.ZMod.not_balisterPairPartition_without_ne_zero`,
  `PaperLib.ZMod.not_pairingConjecture_without_ne_zero`.

## References

- B. D. Acharya and S. M. Hegde, *Set sequential graphs*, Natl. Acad. Sci. Lett. **8** (1985),
  no. 12, 387–390.
- P. N. Balister, E. Győri, and R. H. Schelp, *Coloring vertices and edges of a graph by nonempty
  subsets of a set*, European J. Combin. **32** (2011), no. 4, 533–537.
- L. Golowich and C. Kim, *New classes of set-sequential trees*, Discrete Math. **343** (2020),
  no. 3, 111741.
- E. N. Eckels, E. Győri, J. Liu, and S. Nasir, *Set-Sequential Labelings of Odd Trees* (2020).
-/

public section

open _root_.Finset

/-! ### 1. The Odd Tree Conjecture -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section OddTreeConjecture

/-- Pointwise **Odd Tree Conjecture** at order `n` (Golowich and Kim 2020; Eckels, Győri, Liu,
and Nasir 2020; building on Acharya and Hegde 1985): every tree on `Fin (2 ^ n)` whose vertices
all have odd degree is set-sequential. -/
def OddTreeConjectureAt (n : ℕ) : Prop :=
  ∀ (T : _root_.SimpleGraph (Fin (2 ^ n))) [DecidableRel T.Adj],
    T.IsTree → (∀ v, Odd (T.degree v)) → IsSetSequential T

/-- Definitional expansion of `PaperLib.SimpleGraph.OddTreeConjectureAt`. -/
theorem oddTreeConjectureAt_def (n : ℕ) :
    OddTreeConjectureAt n ↔
      ∀ (T : _root_.SimpleGraph (Fin (2 ^ n))) [DecidableRel T.Adj],
        T.IsTree → (∀ v, Odd (T.degree v)) → IsSetSequential T :=
  Iff.rfl

/-- Equivalence between `PaperLib.SimpleGraph.OddTreeConjectureAt n` on `Fin (2 ^ n)` and
quantifying over all finite vertex types `V : Type u` of cardinality `2 ^ n`. -/
theorem oddTreeConjectureAt_iff_forall_type.{u} (n : ℕ) :
    OddTreeConjectureAt n ↔
      ∀ {V : Type u} [Fintype V] (T : _root_.SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → Fintype.card V = 2 ^ n → (∀ v, Odd (T.degree v)) → IsSetSequential T := by
  refine ⟨fun h V _ T _ hT hcard hodd ↦ ?_, fun h T _ hT hodd ↦ ?_⟩
  · let e : V ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
    let iso : T.comap e.symm ≃g T := _root_.SimpleGraph.Iso.comap e.symm T
    have hT' : (T.comap e.symm).IsTree := iso.isTree_iff.mpr hT
    have hodd' : ∀ v, Odd ((T.comap e.symm).degree v) := fun v ↦ by
      rw [← iso.degree_eq v]
      exact hodd (iso v)
    exact (Iso.isSetSequential_iff iso).mp (h (T.comap e.symm) hT' hodd')
  · let iso : T.comap Equiv.ulift.{u} ≃g T := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} T
    have hT' : (T.comap Equiv.ulift.{u}).IsTree := iso.isTree_iff.mpr hT
    have hcard' : Fintype.card (ULift.{u} (Fin (2 ^ n))) = 2 ^ n := by
      rw [Fintype.card_ulift, Fintype.card_fin]
    have hodd' : ∀ v, Odd ((T.comap Equiv.ulift.{u}).degree v) := fun v ↦ by
      rw [← iso.degree_eq v]
      exact hodd (iso v)
    exact (Iso.isSetSequential_iff iso).mp (h (T.comap Equiv.ulift.{u}) hT' hcard' hodd')

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.OddTreeConjectureAt` using
`degree`. -/
theorem OddTreeConjectureAt.isSetSequential.{u} {n : ℕ} (h : OddTreeConjectureAt n)
    {V : Type u} [Fintype V] (T : _root_.SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : Fintype.card V = 2 ^ n) (hodd : ∀ v, Odd (T.degree v)) :
    IsSetSequential T :=
  (oddTreeConjectureAt_iff_forall_type.{u} n).mp h T hT hcard hodd

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.OddTreeConjectureAt` without
`DecidableRel T.Adj`, expressed via `(T.neighborSet v).ncard`. -/
theorem OddTreeConjectureAt.isSetSequential_of_ncard.{u} {n : ℕ} (h : OddTreeConjectureAt n)
    {V : Type u} [Fintype V] (T : _root_.SimpleGraph V)
    (hT : T.IsTree) (hcard : Fintype.card V = 2 ^ n)
    (hodd : ∀ v, Odd (T.neighborSet v).ncard) :
    IsSetSequential T := by
  classical
  refine (oddTreeConjectureAt_iff_forall_type.{u} n).mp h T hT hcard fun v ↦ ?_
  rw [← ncard_neighborSet]
  exact hodd v

/-- **Odd Tree Conjecture** (Golowich and Kim 2020; Eckels, Győri, Liu, and Nasir 2020;
building on Acharya and Hegde 1985 and Balister, Győri, and Schelp 2011): every finite tree on
`2 ^ n` vertices in which every vertex has odd degree is set-sequential. -/
def OddTreeConjecture : Prop :=
  ∀ n : ℕ, OddTreeConjectureAt n

/-- Definitional expansion of `PaperLib.SimpleGraph.OddTreeConjecture`. -/
theorem oddTreeConjecture_def :
    OddTreeConjecture ↔ ∀ n : ℕ, OddTreeConjectureAt n :=
  Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.OddTreeConjecture` on `Fin (2 ^ n)`. -/
@[grind =]
theorem oddTreeConjecture_iff :
    OddTreeConjecture ↔
      ∀ (n : ℕ) (T : _root_.SimpleGraph (Fin (2 ^ n))) [DecidableRel T.Adj],
        T.IsTree → (∀ v, Odd (T.degree v)) → IsSetSequential T :=
  Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.OddTreeConjecture` over
arbitrary finite vertex types `V : Type u`. -/
theorem oddTreeConjecture_iff_forall_type.{u} :
    OddTreeConjecture ↔
      ∀ (n : ℕ) {V : Type u} [Fintype V] (T : _root_.SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → Fintype.card V = 2 ^ n → (∀ v, Odd (T.degree v)) → IsSetSequential T :=
  forall_congr' fun n ↦ oddTreeConjectureAt_iff_forall_type.{u} n

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.OddTreeConjecture` using
`degree`. -/
theorem OddTreeConjecture.isSetSequential.{u} (h : OddTreeConjecture) {n : ℕ}
    {V : Type u} [Fintype V] (T : _root_.SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : Fintype.card V = 2 ^ n) (hodd : ∀ v, Odd (T.degree v)) :
    IsSetSequential T :=
  (h n).isSetSequential T hT hcard hodd

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.OddTreeConjecture` via
`(T.neighborSet v).ncard`. -/
theorem OddTreeConjecture.isSetSequential_of_ncard.{u} (h : OddTreeConjecture) {n : ℕ}
    {V : Type u} [Fintype V] (T : _root_.SimpleGraph V)
    (hT : T.IsTree) (hcard : Fintype.card V = 2 ^ n)
    (hodd : ∀ v, Odd (T.neighborSet v).ncard) :
    IsSetSequential T :=
  (h n).isSetSequential_of_ncard T hT hcard hodd

end OddTreeConjecture

section OddTreeBaseCases

/-- Unconditional base case `n = 0` of `PaperLib.SimpleGraph.OddTreeConjectureAt`: vacuously true
on `Fin 1`, since the unique vertex `0` has `T.degree 0 = 0`, which is not odd. -/
theorem oddTreeConjectureAt_zero : OddTreeConjectureAt 0 := by
  intro T _ _ hodd
  have h0 : Odd (T.degree 0) := hodd 0
  have hlt := T.degree_lt_card_verts 0
  rw [Fintype.card_fin] at hlt
  have hzero : T.degree 0 = 0 := by omega
  rw [hzero] at h0
  exact absurd h0 (by decide)

/-- Unconditional base case `n = 1` of `PaperLib.SimpleGraph.OddTreeConjectureAt`: any tree on
`Fin 2` has `T.Adj 0 1`, hence `T ≃g pathGraph 2`, so `PaperLib.SimpleGraph.IsSetSequential T` by
`PaperLib.SimpleGraph.isSetSequential_pathGraph_two`. -/
theorem oddTreeConjectureAt_one : OddTreeConjectureAt 1 := by
  intro T _ hT _
  obtain ⟨w⟩ := hT.connected (0 : Fin 2) 1
  have hadj : T.Adj 0 1 := by
    cases w with
    | @cons _ y _ h0y _ =>
      have hy1 : y = 1 := by
        fin_cases y
        · exact absurd (T.ne_of_adj h0y) (by decide)
        · rfl
      exact hy1 ▸ h0y
  let iso : T ≃g pathGraph 2 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v
        · simp
        · simpa [pathGraph_adj] using hadj
        · simpa [pathGraph_adj] using hadj.symm
        · simp }
  exact (Iso.isSetSequential_iff iso).mpr isSetSequential_pathGraph_two

/-- Unconditional base case `n = 2` of `PaperLib.SimpleGraph.OddTreeConjectureAt`: any odd tree
on `Fin 4` has degree sequence `(3, 1, 1, 1)` up to permutation, hence equals `starGraph r` for
its unique degree-`3` vertex `r`, and is set-sequential by
`PaperLib.SimpleGraph.isSetSequential_starGraph_of_card_pow_two`. -/
theorem oddTreeConjectureAt_two : OddTreeConjectureAt 2 := by
  intro T _ hT hodd
  have hle3 : ∀ v : Fin (2 ^ 2), T.degree v ≤ 3 := fun v ↦ by
    have hlt := T.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  have h13 : ∀ v : Fin (2 ^ 2), T.degree v = 1 ∨ T.degree v = 3 := fun v ↦ by
    rcases hodd v with ⟨k, hk⟩
    have hle := hle3 v
    omega
  have hsum : ∑ v : Fin (2 ^ 2), T.degree v = 6 := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h2
    omega
  have hex : ∃ r : Fin (2 ^ 2), T.degree r = 3 := by
    by_contra hno
    push Not at hno
    have hall : ∀ v : Fin (2 ^ 2), T.degree v = 1 := fun v ↦ (h13 v).resolve_right (hno v)
    have hsum4 : ∑ v : Fin (2 ^ 2), T.degree v = 4 := by simp [hall]
    omega
  obtain ⟨r, hr⟩ := hex
  have huniv : T.IsUniversal r := (T.degree_eq_card_sub_one r).mp (by
    rw [hr, Fintype.card_fin]
    decide)
  have hle : starGraph r ≤ T := starGraph_le_iff.mpr huniv
  have hEeq : (starGraph r).edgeFinset = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le (edgeFinset_mono hle)
    have h1 := (isTree_starGraph r).card_edgeFinset
    have h2 := hT.card_edgeFinset
    omega
  have hTeq : T = starGraph r := (edgeFinset_inj.mp hEeq).symm
  rw [hTeq]
  exact isSetSequential_starGraph_of_card_pow_two r 2 (by decide) (by simp)

/-- Sharpness of the odd-degree hypothesis in `PaperLib.SimpleGraph.OddTreeConjecture`: dropping
`∀ v, Odd (T.degree v)` already fails at `n = 2` on `pathGraph 4` (by
`PaperLib.SimpleGraph.not_isSetSequential_pathGraph_four`). -/
theorem not_oddTreeConjecture_without_odd_degree :
    ¬ ∀ (n : ℕ) (T : _root_.SimpleGraph (Fin (2 ^ n))) [DecidableRel T.Adj],
        T.IsTree → IsSetSequential T := by
  intro h
  exact not_isSetSequential_pathGraph_four (h 2 (pathGraph 4) (isTree_pathGraph.mpr (by decide)))

end OddTreeBaseCases

end PaperLib.SimpleGraph

/-! ### 2. The Balister–Győri–Schelp Pair-Partition Conjecture and Pairing Conjecture -/

namespace PaperLib.ZMod

section PairPartitionConjectures

/-- Pointwise **Balister–Győri–Schelp Pair-Partition Conjecture** at dimension `n` (Balister,
Győri, and Schelp 2011; also studied in Golowich and Kim 2020 and Eckels, Győri, Liu, and Nasir
2020): for `2 ≤ n`, any zero-sum family of `2 ^ (n - 1)` nonzero vectors in `Fin n → ZMod 2`
admits a pair partition of `Fin n → ZMod 2`. -/
def BalisterPairPartitionConjectureAt (n : ℕ) : Prop :=
  2 ≤ n → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
    (∀ i, v i ≠ 0) → ∑ i, v i = 0 → IsPairPartition n v

/-- Definitional expansion of `PaperLib.ZMod.BalisterPairPartitionConjectureAt`. -/
theorem balisterPairPartitionConjectureAt_def (n : ℕ) :
    BalisterPairPartitionConjectureAt n ↔
      (2 ≤ n → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, v i ≠ 0) → ∑ i, v i = 0 → IsPairPartition n v) :=
  Iff.rfl

/-- **Balister–Győri–Schelp Pair-Partition Conjecture** (Balister, Győri, and Schelp 2011;
Golowich and Kim 2020; Eckels, Győri, Liu, and Nasir 2020):
`PaperLib.ZMod.BalisterPairPartitionConjectureAt n` holds for all `n : ℕ`. -/
def BalisterPairPartitionConjecture : Prop :=
  ∀ n : ℕ, BalisterPairPartitionConjectureAt n

/-- Definitional expansion of `PaperLib.ZMod.BalisterPairPartitionConjecture`. -/
theorem balisterPairPartitionConjecture_def :
    BalisterPairPartitionConjecture ↔ ∀ n : ℕ, BalisterPairPartitionConjectureAt n :=
  Iff.rfl

/-- Expanded logical characterization of `PaperLib.ZMod.BalisterPairPartitionConjecture`. -/
@[grind =]
theorem balisterPairPartitionConjecture_iff :
    BalisterPairPartitionConjecture ↔
      ∀ n : ℕ, 2 ≤ n → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, v i ≠ 0) → ∑ i, v i = 0 → IsPairPartition n v :=
  Iff.rfl

/-- Pointwise **Pairing Conjecture** at dimension `n` (Eckels, Győri, Liu, and Nasir 2020;
motivated by Balister, Győri, and Schelp 2011): for `2 ≤ n`, any family of `2 ^ (n - 1)` nonzero
vectors in `Fin n → ZMod 2` satisfying `v (2i) = v (2i + 1)` for all `i : Fin (2 ^ (n - 2))`
admits a pair partition of `Fin n → ZMod 2`. -/
def PairingConjectureAt (n : ℕ) : Prop :=
  (hn : 2 ≤ n) → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
    (∀ i, v i ≠ 0) →
    (∀ i : Fin (2 ^ (n - 2)),
      v ⟨2 * i.1, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
        v ⟨2 * i.1 + 1, by
          have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩) →
    IsPairPartition n v

/-- Definitional expansion of `PaperLib.ZMod.PairingConjectureAt`. -/
theorem pairingConjectureAt_def (n : ℕ) :
    PairingConjectureAt n ↔
      ((hn : 2 ≤ n) → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, v i ≠ 0) →
        (∀ i : Fin (2 ^ (n - 2)),
          v ⟨2 * i.1, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
            v ⟨2 * i.1 + 1, by
              have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩) →
        IsPairPartition n v) :=
  Iff.rfl

/-- **Pairing Conjecture** (Eckels, Győri, Liu, and Nasir 2020; paired specialization of Balister,
Győri, and Schelp 2011): `PaperLib.ZMod.PairingConjectureAt n` holds for all `n : ℕ`. -/
def PairingConjecture : Prop :=
  ∀ n : ℕ, PairingConjectureAt n

/-- Definitional expansion of `PaperLib.ZMod.PairingConjecture`. -/
theorem pairingConjecture_def :
    PairingConjecture ↔ ∀ n : ℕ, PairingConjectureAt n :=
  Iff.rfl

/-- Expanded logical characterization of `PaperLib.ZMod.PairingConjecture`. -/
@[grind =]
theorem pairingConjecture_iff :
    PairingConjecture ↔
      ∀ (n : ℕ) (hn : 2 ≤ n), ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, v i ≠ 0) →
        (∀ i : Fin (2 ^ (n - 2)),
          v ⟨2 * i.1, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
            v ⟨2 * i.1 + 1, by
              have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩) →
        IsPairPartition n v :=
  Iff.rfl

/-- At each dimension `n`, `PaperLib.ZMod.BalisterPairPartitionConjectureAt n` implies
`PaperLib.ZMod.PairingConjectureAt n` (Eckels, Győri, Liu, and Nasir 2020): pairing
`v (2i) = v (2i + 1)` forces `∑ i, v i = 0` in `Fin n → ZMod 2`. -/
theorem pairingConjectureAt_of_balisterPairPartitionConjectureAt (n : ℕ) :
    BalisterPairPartitionConjectureAt n → PairingConjectureAt n := by
  intro hB hn v hne hpair
  refine hB hn v hne ?_
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  let e : Fin (2 ^ (n - 2)) × Fin 2 ≃ Fin (2 ^ (n - 1)) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        omega⟩
      invFun := fun k ↦
        (⟨k.1 / 2, by have hk := k.isLt; omega⟩, ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ by
        ext <;> dsimp <;> omega
      right_inv := fun ⟨k, hk⟩ ↦ by
        ext; dsimp; omega }
  calc ∑ k : Fin (2 ^ (n - 1)), v k
    _ = ∑ p : Fin (2 ^ (n - 2)) × Fin 2, v (e p) :=
        (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    _ = ∑ i : Fin (2 ^ (n - 2)), (v (e (i, 0)) + v (e (i, 1))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Fin.sum_univ_two _
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : e (i, 0) = ⟨2 * i.1, by
            have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ :=
          Fin.ext (by simp [e])
        have h1 : e (i, 1) = ⟨2 * i.1 + 1, by
            have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ :=
          Fin.ext (by simp [e])
        rw [h0, h1, hpair i]
        ext k
        exact two_add_self _

/-- `PaperLib.ZMod.BalisterPairPartitionConjecture` (Balister, Győri, and Schelp 2011) implies
`PaperLib.ZMod.PairingConjecture` (Eckels, Győri, Liu, and Nasir 2020). -/
theorem pairingConjecture_of_balisterPairPartitionConjecture :
    BalisterPairPartitionConjecture → PairingConjecture :=
  fun hB n ↦ pairingConjectureAt_of_balisterPairPartitionConjectureAt n (hB n)

end PairPartitionConjectures

section PairPartitionBaseCases

/-- Unconditional base case `n = 2` of `PaperLib.ZMod.BalisterPairPartitionConjectureAt` (Balister,
Győri, and Schelp 2011): `v 0 + v 1 = 0` in `Fin 2 → ZMod 2` forces `v 0 = v 1`, so
`PaperLib.ZMod.exists_isPairPartition_of_first_half_eq_of_pair_eq` constructs the pair
partition. -/
theorem balisterPairPartitionConjectureAt_two : BalisterPairPartitionConjectureAt 2 := by
  intro hn v hne hsum
  have hv01 : v 0 = v 1 := by
    change (∑ i : Fin 2, v i) = 0 at hsum
    rw [Fin.sum_univ_two] at hsum
    ext k
    exact (two_eq_iff_add_eq_zero (v 0 k) (v 1 k)).mpr (congrFun hsum k)
  refine exists_isPairPartition_of_first_half_eq_of_pair_eq 2 hn v hne ?_ ?_
  · intro i hi
    change i.1 < 1 at hi
    have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hi0]
    rfl
  · intro i
    have hleft : (⟨2 * i.1, by
        have := i.isLt; rw [show 2 - 1 = (2 - 2) + 1 by omega, pow_succ']; omega⟩ :
        Fin (2 ^ (2 - 1))) = 0 := Fin.ext (by simp)
    have hright : (⟨2 * i.1 + 1, by
        have := i.isLt; rw [show 2 - 1 = (2 - 2) + 1 by omega, pow_succ']; omega⟩ :
        Fin (2 ^ (2 - 1))) = 1 := Fin.ext (by simp)
    rw [hleft, hright, hv01]

/-- Unconditional base case `n = 2` of `PaperLib.ZMod.PairingConjectureAt` (Eckels, Győri, Liu,
and Nasir 2020), deduced from `PaperLib.ZMod.balisterPairPartitionConjectureAt_two`. -/
theorem pairingConjectureAt_two : PairingConjectureAt 2 :=
  pairingConjectureAt_of_balisterPairPartitionConjectureAt 2 balisterPairPartitionConjectureAt_two

/-- Unconditional base case `n = 3` of `PaperLib.ZMod.PairingConjectureAt` (Balister, Győri, and
Schelp 2011; Eckels, Győri, Liu, and Nasir 2020): for `n = 3`, the first half has size
`2 ^ (3 - 2) = 2`, so `v 0 = v 1` already supplies the constant first-half hypothesis of
`PaperLib.ZMod.exists_isPairPartition_of_first_half_eq_of_pair_eq`. -/
theorem pairingConjectureAt_three : PairingConjectureAt 3 := by
  intro hn v hne hpair
  refine exists_isPairPartition_of_first_half_eq_of_pair_eq 3 hn v hne ?_ hpair
  intro i hi
  change i.1 < 2 at hi
  have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
  rcases h01 with hi0 | hi1
  · have h0 : i = ⟨0, by decide⟩ := Fin.ext hi0
    rw [h0]
  · have h1 : i = ⟨1, by decide⟩ := Fin.ext hi1
    have hp : v ⟨0, by decide⟩ = v ⟨1, by decide⟩ := hpair ⟨0, by decide⟩
    rw [h1, ← hp]

/-- Sharpness obstruction for the zero-sum hypothesis in
`PaperLib.ZMod.BalisterPairPartitionConjecture`: dropping `∑ i, v i = 0` already fails at `n = 2`
on the nonvanishing family `(1, 0), (0, 1)` by
`PaperLib.ZMod.not_isPairPartition_of_sum_ne_zero`. -/
theorem not_balisterPairPartition_without_zero_sum :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, v i ≠ 0) → IsPairPartition n v := by
  intro h
  let v : Fin (2 ^ (2 - 1)) → Fin 2 → _root_.ZMod 2 :=
    fun i k ↦ if i.val = k.val then 1 else 0
  refine not_isPairPartition_of_sum_ne_zero (by decide) (v := v) (by decide)
    (h 2 (by decide) v fun i h0 ↦ ?_)
  fin_cases i
  · exact one_ne_zero (congrFun h0 0)
  · exact one_ne_zero (congrFun h0 1)

/-- Sharpness obstruction for the nonvanishing hypothesis in
`PaperLib.ZMod.BalisterPairPartitionConjecture`: dropping `∀ i, v i ≠ 0` already fails at `n = 2`
on the identically zero family by `PaperLib.ZMod.not_isPairPartition_zero_mem`. -/
theorem not_balisterPairPartition_without_ne_zero :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        ∑ i, v i = 0 → IsPairPartition n v := by
  intro h
  exact not_isPairPartition_zero_mem (v := fun _ _ ↦ (0 : _root_.ZMod 2))
    (i := ⟨0, by decide⟩) rfl (h 2 (by decide) _ (by ext k; simp))

/-- Sharpness obstruction for the nonvanishing hypothesis in `PaperLib.ZMod.PairingConjecture`:
dropping `∀ i, v i ≠ 0` already fails at `n = 2` on the identically zero family by
`PaperLib.ZMod.not_isPairPartition_zero_mem`. -/
theorem not_pairingConjecture_without_ne_zero :
    ¬ ∀ (n : ℕ) (hn : 2 ≤ n), ∀ v : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i : Fin (2 ^ (n - 2)),
          v ⟨2 * i.1, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
            v ⟨2 * i.1 + 1, by
              have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩) →
        IsPairPartition n v := by
  intro h
  exact not_isPairPartition_zero_mem (v := fun _ _ ↦ (0 : _root_.ZMod 2))
    (i := ⟨0, by decide⟩) rfl (h 2 (by decide) _ fun _ ↦ rfl)

end PairPartitionBaseCases

end PaperLib.ZMod
