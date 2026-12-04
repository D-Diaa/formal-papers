module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.BigOperators

/-!
# Block Partitions, Block Selector Families, and Selector Fibers

This module formalizes consecutive equal-size block partitions of $\mathrm{Fin}\,N$, the block
selector family $\mathcal{V}(N, k)$ choosing one coordinate from each of $k$ blocks, its canonical
bijection with offset tuples $\mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$, lifted selector subsets
$V(T) \subseteq \mathrm{Fin}\,N$, active block recovery, and cardinality upper bounds on selector
fibers:
1. Consecutive blocks $I_i \subseteq \mathrm{Fin}\,N$ of size $N / k$, block-element indexing
   `CommunicationComplexity.blockElem`, quotient and remainder coordinates
   (`CommunicationComplexity.blockIndex`, `CommunicationComplexity.blockOffset`), pairwise
   disjointness, and full partition coverage when $k \mid N$.
2. The block selector family `CommunicationComplexity.blockSelectorFamily` ($\mathcal{V}(N, k)$),
   unique within-block coordinates `CommunicationComplexity.selectorCoord`, the canonical bijection
   `CommunicationComplexity.blockSelectorEquiv` with $\mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$ when
   $k \mid N$, and the cardinality formula $|\mathcal{V}(N, k)| = (N / k)^k$.
3. Lifted selector subsets `CommunicationComplexity.liftSelectorSubset` ($V(T)$), active block sets
   `CommunicationComplexity.activeBlocks` ($B(S)$), and selector fibers
   `CommunicationComplexity.selectorFiber` with the fiber cardinality bound
   $|\{V \in \mathcal{V}(N, k) : V(T) = S\}| \le (N / k)^{k - d}$ whenever $d \le |T|$.

## Main declarations

- `CommunicationComplexity.blockElem`, `CommunicationComplexity.block`,
  `CommunicationComplexity.blockIndex`, `CommunicationComplexity.blockOffset`: consecutive block
  partition of $\mathrm{Fin}\,N$ and quotient-remainder coordinates when $k \mid N$.
- `CommunicationComplexity.blockSelectorFamily`, `CommunicationComplexity.selectorCoord`,
  `CommunicationComplexity.selectorOfFun`, `CommunicationComplexity.funOfSelector`,
  `CommunicationComplexity.blockSelectorEquiv`,
  `CommunicationComplexity.card_blockSelectorFamily`: block selector family $\mathcal{V}(N, k)$ and
  canonical bijection with $\mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$.
- `CommunicationComplexity.liftSelectorSubset`, `CommunicationComplexity.activeBlocks`,
  `CommunicationComplexity.selectorFiber`, `CommunicationComplexity.card_selectorFiber_le`: lifted
  subsets $V(T)$, active block recovery $B(S)$, and selector fiber cardinality bound.
-/

@[expose] public section

section BlockSelectors

namespace CommunicationComplexity

private lemma mul_div_add_lt {N k : ℕ} (i : Fin k) (b : Fin (N / k)) :
    i.1 * (N / k) + b.1 < N := by
  have h1 : i.1 * (N / k) + b.1 < (i.1 + 1) * (N / k) := by
    rw [Nat.add_one_mul]
    omega
  exact h1.trans_le ((Nat.mul_le_mul_right (N / k) i.2).trans (Nat.mul_div_le N k))

/-- The element of $\mathrm{Fin}\,N$ at offset $b \in \mathrm{Fin}(N / k)$ inside the $i$-th block
($i \in \mathrm{Fin}\,k$). -/
def blockElem (N k : ℕ) (i : Fin k) (b : Fin (N / k)) : Fin N :=
  ⟨i.1 * (N / k) + b.1, by exact mul_div_add_lt i b⟩

/-- Explicit `Fin` constructor representation of `CommunicationComplexity.blockElem`. -/
lemma blockElem_def (N k : ℕ) (i : Fin k) (b : Fin (N / k)) :
    blockElem N k i b = ⟨i.1 * (N / k) + b.1, by exact mul_div_add_lt i b⟩ :=
  rfl

/-- Natural-number value of `CommunicationComplexity.blockElem`. -/
@[simp, grind =]
lemma coe_blockElem (N k : ℕ) (i : Fin k) (b : Fin (N / k)) :
    (blockElem N k i b).1 = i.1 * (N / k) + b.1 :=
  rfl

/-- The $i$-th consecutive block $I_i \subseteq \mathrm{Fin}\,N$ of size $N / k$, consisting of
all indices $u \in \mathrm{Fin}\,N$ with $i (N / k) \le u < (i + 1)(N / k)$. -/
def block (N k : ℕ) (i : Fin k) : Finset (Fin N) :=
  Finset.univ.filter (fun u : Fin N ↦ i.1 * (N / k) ≤ u.1 ∧ u.1 < (i.1 + 1) * (N / k))

/-- Explicit filter representation of `CommunicationComplexity.block`. -/
lemma block_def (N k : ℕ) (i : Fin k) :
    block N k i =
      Finset.univ.filter (fun u : Fin N ↦ i.1 * (N / k) ≤ u.1 ∧ u.1 < (i.1 + 1) * (N / k)) :=
  rfl

/-- Membership characterization for `CommunicationComplexity.block`. -/
@[simp, grind =]
lemma mem_block_iff (N k : ℕ) (i : Fin k) (u : Fin N) :
    u ∈ block N k i ↔ i.1 * (N / k) ≤ u.1 ∧ u.1 < (i.1 + 1) * (N / k) := by
  simp [block]

/-- Every element constructed via `CommunicationComplexity.blockElem` at block index $i$ belongs to
`CommunicationComplexity.block` at $i$. -/
lemma blockElem_mem_block (N k : ℕ) (i : Fin k) (b : Fin (N / k)) :
    blockElem N k i b ∈ block N k i := by
  rw [mem_block_iff, coe_blockElem]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_one_mul]
  exact Nat.add_lt_add_left b.2 _

variable {N k : ℕ}

/-- If $i < j$, every element of $I_i$ is strictly less than every element of $I_j$. -/
lemma lt_of_mem_block_of_lt {i j : Fin k} (hij : i < j) {u v : Fin N}
    (hu : u ∈ block N k i) (hv : v ∈ block N k j) : u < v := by
  rw [mem_block_iff] at hu hv
  exact Fin.mk_lt_mk.mpr (hu.2.trans_le ((Nat.mul_le_mul_right (N / k) hij).trans hv.1))

/-- Distinct blocks $I_i$ and $I_j$ are disjoint. -/
lemma disjoint_block_of_ne {i j : Fin k} (hij : i ≠ j) :
    Disjoint (block N k i) (block N k j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lt_of_mem_block_of_lt hlt hui huj).false
  · exact hij rfl
  · exact (lt_of_mem_block_of_lt hgt huj hui).false

/-- If an index $u \in \mathrm{Fin}\,N$ belongs to both $I_i$ and $I_j$, then $i = j$. -/
lemma eq_of_mem_block_of_mem_block {i j : Fin k} {u : Fin N}
    (hi : u ∈ block N k i) (hj : u ∈ block N k j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (disjoint_block_of_ne hij) hi hj

private lemma div_div_lt_of_dvd (hkN : k ∣ N) (u : Fin N) : u.1 / (N / k) < k := by
  have hB : 0 < N / k := Nat.div_pos (Nat.le_of_dvd u.pos hkN) (Nat.pos_of_dvd_of_pos hkN u.pos)
  rw [Nat.div_lt_iff_lt_mul hB, mul_comm, Nat.div_mul_cancel hkN]
  exact u.2

/-- The block index $\lfloor u / (N / k) \rfloor \in \mathrm{Fin}\,k$ of an element
$u \in \mathrm{Fin}\,N$ when $k \mid N$. -/
def blockIndex (hkN : k ∣ N) (u : Fin N) : Fin k :=
  ⟨u.1 / (N / k), by exact div_div_lt_of_dvd hkN u⟩

/-- Explicit `Fin` constructor representation of `CommunicationComplexity.blockIndex`. -/
lemma blockIndex_def (hkN : k ∣ N) (u : Fin N) :
    blockIndex hkN u = ⟨u.1 / (N / k), by exact div_div_lt_of_dvd hkN u⟩ :=
  rfl

/-- Natural-number value of `CommunicationComplexity.blockIndex`. -/
@[simp, grind =]
lemma coe_blockIndex (hkN : k ∣ N) (u : Fin N) : (blockIndex hkN u).1 = u.1 / (N / k) := rfl

private lemma mod_div_lt_of_dvd (hkN : k ∣ N) (u : Fin N) : u.1 % (N / k) < N / k :=
  Nat.mod_lt u.1 (Nat.div_pos (Nat.le_of_dvd u.pos hkN) (Nat.pos_of_dvd_of_pos hkN u.pos))

/-- The within-block offset $u \bmod (N / k) \in \mathrm{Fin}(N / k)$ of an element
$u \in \mathrm{Fin}\,N$ when $k \mid N$. -/
def blockOffset (hkN : k ∣ N) (u : Fin N) : Fin (N / k) :=
  ⟨u.1 % (N / k), by exact mod_div_lt_of_dvd hkN u⟩

/-- Explicit `Fin` constructor representation of `CommunicationComplexity.blockOffset`. -/
lemma blockOffset_def (hkN : k ∣ N) (u : Fin N) :
    blockOffset hkN u = ⟨u.1 % (N / k), by exact mod_div_lt_of_dvd hkN u⟩ :=
  rfl

/-- Natural-number value of `CommunicationComplexity.blockOffset`. -/
@[simp, grind =]
lemma coe_blockOffset (hkN : k ∣ N) (u : Fin N) : (blockOffset hkN u).1 = u.1 % (N / k) := rfl

/-- Reassembling `CommunicationComplexity.blockIndex` and `CommunicationComplexity.blockOffset` via
`CommunicationComplexity.blockElem` recovers $u$. -/
@[simp, grind =]
lemma blockElem_blockIndex_blockOffset (hkN : k ∣ N) (u : Fin N) :
    blockElem N k (blockIndex hkN u) (blockOffset hkN u) = u := by
  ext
  simpa [blockElem, blockIndex, blockOffset, mul_comm] using Nat.div_add_mod u.1 (N / k)

/-- The block index of `CommunicationComplexity.blockElem` at $(i, b)$ is $i$. -/
@[simp, grind =]
lemma blockIndex_blockElem (hkN : k ∣ N) (i : Fin k) (b : Fin (N / k)) :
    blockIndex hkN (blockElem N k i b) = i := by
  ext
  have hB : 0 < N / k := Nat.zero_lt_of_lt b.2
  simp only [coe_blockIndex, coe_blockElem]
  rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.2, add_zero]

/-- The within-block offset of `CommunicationComplexity.blockElem` at $(i, b)$ is $b$. -/
@[simp, grind =]
lemma blockOffset_blockElem (hkN : k ∣ N) (i : Fin k) (b : Fin (N / k)) :
    blockOffset hkN (blockElem N k i b) = b := by
  ext
  simp only [coe_blockOffset, coe_blockElem]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]

/-- When $k \mid N$, every $u \in \mathrm{Fin}\,N$ belongs to some block $I_i$. -/
lemma exists_mem_block_of_dvd (hkN : k ∣ N) (u : Fin N) : ∃ i : Fin k, u ∈ block N k i := by
  refine ⟨blockIndex hkN u, ?_⟩
  have hmem := blockElem_mem_block N k (blockIndex hkN u) (blockOffset hkN u)
  rwa [blockElem_blockIndex_blockOffset hkN u] at hmem

/-- Each consecutive block $I_i \subseteq \mathrm{Fin}\,N$ has cardinality $N / k$. -/
@[simp]
lemma card_block (N k : ℕ) (i : Fin k) : (block N k i).card = N / k := by
  have heq : block N k i = Finset.univ.image (blockElem N k i) := by
    ext u
    simp only [mem_block_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ (mem_block_iff N k i _).mp
      (blockElem_mem_block N k i b)⟩
    have hlt : u.1 - i.1 * (N / k) < N / k := by
      rw [Nat.add_one_mul] at hhi
      omega
    refine ⟨⟨u.1 - i.1 * (N / k), hlt⟩, ?_⟩
    ext
    simp only [coe_blockElem]
    omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro b₁ b₂ hb
    have hval := congr_arg Fin.val hb
    simp only [coe_blockElem] at hval
    exact Fin.ext (Nat.add_left_cancel hval)

/-- When $k \mid N$, the union of all $k$ blocks $I_i$ covers $\mathrm{Fin}\,N$. -/
@[simp]
lemma biUnion_block_eq_univ (hkN : k ∣ N) :
    Finset.univ.biUnion (block N k) = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact exists_mem_block_of_dvd hkN u

variable (N k) in
/-- The block selector family
$\mathcal{V}(N, k) :=
  \{V \subseteq \mathrm{Fin}\,N : |V \cap I_i| = 1 \text{ for all } i \in \mathrm{Fin}\,k\}$. -/
def blockSelectorFamily : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun V : Finset (Fin N) ↦ ∀ i : Fin k, (V ∩ block N k i).card = 1)

variable (N k) in
/-- Explicit filter representation of `CommunicationComplexity.blockSelectorFamily`. -/
lemma blockSelectorFamily_def :
    blockSelectorFamily N k =
      Finset.univ.filter (fun V : Finset (Fin N) ↦ ∀ i : Fin k, (V ∩ block N k i).card = 1) :=
  rfl

variable (N k) in
/-- Membership characterization for `CommunicationComplexity.blockSelectorFamily`. -/
@[simp, grind =]
lemma mem_blockSelectorFamily_iff (V : Finset (Fin N)) :
    V ∈ blockSelectorFamily N k ↔ ∀ i : Fin k, (V ∩ block N k i).card = 1 := by
  simp [blockSelectorFamily]

/-- For every selector $V \in \mathcal{V}(N, k)$ and block index $i \in \mathrm{Fin}\,k$, the
intersection $V \cap I_i$ is nonempty. -/
lemma inter_block_nonempty (V : blockSelectorFamily N k) (i : Fin k) :
    (V.1 ∩ block N k i).Nonempty :=
  Finset.card_pos.mp (by
    rw [(mem_blockSelectorFamily_iff N k V.1).mp V.2 i]
    exact zero_lt_one)

/-- For $V \in \mathcal{V}(N, k)$ and $i \in \mathrm{Fin}\,k$, the unique coordinate
$v_i \in V \cap I_i$. -/
def selectorCoord (V : blockSelectorFamily N k) (i : Fin k) : Fin N :=
  (V.1 ∩ block N k i).min' (inter_block_nonempty V i)

/-- Explicit minimum-element representation of `CommunicationComplexity.selectorCoord`. -/
lemma selectorCoord_def (V : blockSelectorFamily N k) (i : Fin k) :
    selectorCoord V i = (V.1 ∩ block N k i).min' (inter_block_nonempty V i) :=
  rfl

/-- `CommunicationComplexity.selectorCoord` belongs to the intersection $V \cap I_i$. -/
lemma selectorCoord_mem_inter (V : blockSelectorFamily N k) (i : Fin k) :
    selectorCoord V i ∈ V.1 ∩ block N k i :=
  Finset.min'_mem _ _

/-- `CommunicationComplexity.selectorCoord` belongs to the selector $V$. -/
lemma selectorCoord_mem_selector (V : blockSelectorFamily N k) (i : Fin k) :
    selectorCoord V i ∈ V.1 :=
  (Finset.mem_inter.mp (selectorCoord_mem_inter V i)).1

/-- `CommunicationComplexity.selectorCoord` at $i$ belongs to the $i$-th block $I_i$. -/
lemma selectorCoord_mem_block (V : blockSelectorFamily N k) (i : Fin k) :
    selectorCoord V i ∈ block N k i :=
  (Finset.mem_inter.mp (selectorCoord_mem_inter V i)).2

/-- Any element $u \in V \cap I_i$ equals `CommunicationComplexity.selectorCoord` at $i$. -/
lemma eq_selectorCoord_of_mem (V : blockSelectorFamily N k) {i : Fin k} {u : Fin N}
    (huV : u ∈ V.1) (huB : u ∈ block N k i) : u = selectorCoord V i := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((mem_blockSelectorFamily_iff N k V.1).mp V.2 i)
  have hu : u ∈ ({a} : Finset (Fin N)) := ha ▸ Finset.mem_inter.mpr ⟨huV, huB⟩
  have hs : selectorCoord V i ∈ ({a} : Finset (Fin N)) := ha ▸ selectorCoord_mem_inter V i
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hs]

/-- For every $V \in \mathcal{V}(N, k)$ and $i \in \mathrm{Fin}\,k$, $V \cap I_i = \{v_i\}$. -/
lemma inter_block_eq_singleton_selectorCoord (V : blockSelectorFamily N k) (i : Fin k) :
    V.1 ∩ block N k i = {selectorCoord V i} := by
  ext u
  simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun ⟨huV, huB⟩ ↦ eq_selectorCoord_of_mem V huV huB,
    fun h ↦ h ▸ ⟨selectorCoord_mem_selector V i, selectorCoord_mem_block V i⟩⟩

/-- The coordinates $v_0 < \dots < v_{k-1}$ of $V \in \mathcal{V}(N, k)$ are strictly
increasing. -/
lemma selectorCoord_strictMono (V : blockSelectorFamily N k) : StrictMono (selectorCoord V) :=
  fun _ _ hij ↦
    lt_of_mem_block_of_lt hij (selectorCoord_mem_block V _) (selectorCoord_mem_block V _)

/-- Construct a finite subset of $\mathrm{Fin}\,N$ from a tuple of block offsets
$s : \mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$. -/
def selectorOfFun (s : Fin k → Fin (N / k)) : Finset (Fin N) :=
  Finset.univ.image (fun i : Fin k ↦ blockElem N k i (s i))

/-- Explicit image representation of `CommunicationComplexity.selectorOfFun`. -/
lemma selectorOfFun_def (s : Fin k → Fin (N / k)) :
    selectorOfFun s = Finset.univ.image (fun i : Fin k ↦ blockElem N k i (s i)) :=
  rfl

/-- Membership characterization for `CommunicationComplexity.selectorOfFun`. -/
@[simp, grind =]
lemma mem_selectorOfFun_iff (s : Fin k → Fin (N / k)) (u : Fin N) :
    u ∈ selectorOfFun s ↔ ∃ i : Fin k, blockElem N k i (s i) = u := by
  simp [selectorOfFun]

/-- Intersecting `CommunicationComplexity.selectorOfFun` with the $i$-th block yields the singleton
$\{i(N/k) + s_i\}$. -/
lemma selectorOfFun_inter_block (s : Fin k → Fin (N / k)) (i : Fin k) :
    selectorOfFun s ∩ block N k i = {blockElem N k i (s i)} := by
  ext u
  simp only [Finset.mem_inter, mem_selectorOfFun_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨i, rfl⟩, blockElem_mem_block N k i (s i)⟩⟩
  rintro ⟨⟨j, rfl⟩, huB⟩
  obtain rfl : j = i := eq_of_mem_block_of_mem_block (blockElem_mem_block N k j (s j)) huB
  rfl

/-- Every subset built via `CommunicationComplexity.selectorOfFun` belongs to
`CommunicationComplexity.blockSelectorFamily`. -/
lemma selectorOfFun_mem_blockSelectorFamily (s : Fin k → Fin (N / k)) :
    selectorOfFun s ∈ blockSelectorFamily N k := by
  rw [mem_blockSelectorFamily_iff]
  intro i
  rw [selectorOfFun_inter_block, Finset.card_singleton]

/-- The $i$-th coordinate of `CommunicationComplexity.selectorOfFun` at $s$ is the block element
`CommunicationComplexity.blockElem` at $(i, s_i)$. -/
@[simp, grind =]
lemma selectorCoord_selectorOfFun (s : Fin k → Fin (N / k)) (i : Fin k) :
    selectorCoord ⟨selectorOfFun s, selectorOfFun_mem_blockSelectorFamily s⟩ i =
      blockElem N k i (s i) :=
  (eq_selectorCoord_of_mem ⟨selectorOfFun s, selectorOfFun_mem_blockSelectorFamily s⟩
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (blockElem_mem_block N k i (s i))).symm

private lemma selectorCoord_sub_lt (V : blockSelectorFamily N k) (i : Fin k) :
    (selectorCoord V i).1 - i.1 * (N / k) < N / k := by
  have h := (mem_block_iff N k i (selectorCoord V i)).mp (selectorCoord_mem_block V i)
  rw [Nat.add_one_mul] at h
  omega

/-- Extract the tuple of within-block offsets $\mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$ from a
selector $V \in \mathcal{V}(N, k)$. -/
def funOfSelector (V : blockSelectorFamily N k) (i : Fin k) : Fin (N / k) :=
  ⟨(selectorCoord V i).1 - i.1 * (N / k), by exact selectorCoord_sub_lt V i⟩

/-- Explicit `Fin` constructor representation of `CommunicationComplexity.funOfSelector`. -/
lemma funOfSelector_def (V : blockSelectorFamily N k) (i : Fin k) :
    funOfSelector V i =
      ⟨(selectorCoord V i).1 - i.1 * (N / k), by exact selectorCoord_sub_lt V i⟩ :=
  rfl

/-- Natural-number value of `CommunicationComplexity.funOfSelector`. -/
@[simp, grind =]
lemma coe_funOfSelector (V : blockSelectorFamily N k) (i : Fin k) :
    (funOfSelector V i).1 = (selectorCoord V i).1 - i.1 * (N / k) :=
  rfl

/-- Reconstructing the $i$-th block element from `CommunicationComplexity.funOfSelector` recovers
`CommunicationComplexity.selectorCoord`. -/
@[simp, grind =]
lemma blockElem_funOfSelector (V : blockSelectorFamily N k) (i : Fin k) :
    blockElem N k i (funOfSelector V i) = selectorCoord V i := by
  ext
  have h := (mem_block_iff N k i (selectorCoord V i)).mp (selectorCoord_mem_block V i)
  simp only [coe_blockElem, coe_funOfSelector]
  omega

/-- When $k \mid N$, every selector $V \in \mathcal{V}(N, k)$ equals the image of
`CommunicationComplexity.selectorCoord`. -/
lemma selector_eq_image_selectorCoord (hkN : k ∣ N) (V : blockSelectorFamily N k) :
    V.1 = Finset.univ.image (selectorCoord V) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hu ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ selectorCoord_mem_selector V i⟩
  obtain ⟨i, hi⟩ := exists_mem_block_of_dvd hkN u
  exact ⟨i, (eq_selectorCoord_of_mem V hu hi).symm⟩

/-- When $k \mid N$, every selector $V \in \mathcal{V}(N, k)$ has cardinality $k$. -/
@[simp]
lemma card_selector_of_dvd (hkN : k ∣ N) (V : blockSelectorFamily N k) :
    V.1.card = k := by
  rw [selector_eq_image_selectorCoord hkN V,
    Finset.card_image_of_injective _ (selectorCoord_strictMono V).injective]
  simp

/-- Canonical bijection between $\mathrm{Fin}\,k \to \mathrm{Fin}(N / k)$ and the block selector
family $\mathcal{V}(N, k)$ when $k \mid N$. -/
def blockSelectorEquiv (hkN : k ∣ N) :
    (Fin k → Fin (N / k)) ≃ blockSelectorFamily N k where
  toFun s := ⟨selectorOfFun s, selectorOfFun_mem_blockSelectorFamily s⟩
  invFun V := funOfSelector V
  left_inv s := by
    ext i
    simp
  right_inv V := by
    ext u
    rw [selector_eq_image_selectorCoord hkN V]
    simp [selectorOfFun_def, blockElem_funOfSelector]

/-- Underlying finite set of `CommunicationComplexity.blockSelectorEquiv` at $s$. -/
@[simp, grind =]
lemma coe_blockSelectorEquiv_apply (hkN : k ∣ N) (s : Fin k → Fin (N / k)) :
    (blockSelectorEquiv hkN s).1 = selectorOfFun s :=
  rfl

/-- Inverse evaluation of `CommunicationComplexity.blockSelectorEquiv`. -/
@[simp, grind =]
lemma blockSelectorEquiv_symm_apply (hkN : k ∣ N) (V : blockSelectorFamily N k)
    (i : Fin k) : (blockSelectorEquiv hkN).symm V i = funOfSelector V i :=
  rfl

/-- The $i$-th selector coordinate of `CommunicationComplexity.blockSelectorEquiv` at $s$. -/
@[simp, grind =]
lemma selectorCoord_blockSelectorEquiv (hkN : k ∣ N) (s : Fin k → Fin (N / k)) (i : Fin k) :
    selectorCoord (blockSelectorEquiv hkN s) i = blockElem N k i (s i) :=
  selectorCoord_selectorOfFun s i

/-- When $k \mid N$, the cardinality of $\mathcal{V}(N, k)$ is $(N / k)^k$. -/
@[simp]
lemma card_blockSelectorFamily (hkN : k ∣ N) :
    (blockSelectorFamily N k).card = (N / k) ^ k := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (blockSelectorEquiv hkN)]
  simp

/-- If $1 \le N$ and $k \mid N$, the block selector family $\mathcal{V}(N, k)$ is nonempty. -/
lemma nonempty_blockSelectorFamily (hN : 1 ≤ N) (hkN : k ∣ N) :
    (blockSelectorFamily N k).Nonempty := by
  rw [← Finset.card_pos, card_blockSelectorFamily hkN]
  exact Nat.pow_pos (Nat.div_pos (Nat.le_of_dvd hN hkN) (Nat.pos_of_dvd_of_pos hkN hN))

/-- Non-vacuity witness: block $0$ of $\mathrm{Fin}\,4$ at $k = 2$ is inhabited. -/
lemma exists_mem_block : ∃ u : Fin 4, u ∈ block 4 2 0 :=
  ⟨0, by simp⟩

/-- Non-tautology witness: block $0$ of $\mathrm{Fin}\,4$ at $k = 2$ omits indices in block $1$. -/
lemma exists_notMem_block : ∃ u : Fin 4, u ∉ block 4 2 0 :=
  ⟨2, by simp⟩

/-- Non-vacuity witness: the block selector family $\mathcal{V}(4, 2)$ is inhabited. -/
lemma exists_mem_blockSelectorFamily : ∃ V : Finset (Fin 4), V ∈ blockSelectorFamily 4 2 :=
  nonempty_blockSelectorFamily (by decide) (by decide)

/-- Non-tautology witness: the empty subset of $\mathrm{Fin}\,4$ does not belong to
$\mathcal{V}(4, 2)$. -/
lemma exists_notMem_blockSelectorFamily : ∃ V : Finset (Fin 4), V ∉ blockSelectorFamily 4 2 :=
  ⟨∅, by simp⟩

end CommunicationComplexity

end BlockSelectors

section SelectorFibers

namespace CommunicationComplexity

variable {N k : ℕ}

/-- Lift a subset $T \subseteq \mathrm{Fin}\,k$ to a subset of $\mathrm{Fin}\,N$ via a block
selector $V \in \mathcal{V}(N, k)$. -/
def liftSelectorSubset (V : blockSelectorFamily N k) (T : Finset (Fin k)) : Finset (Fin N) :=
  T.image (selectorCoord V)

/-- Explicit image representation of `CommunicationComplexity.liftSelectorSubset`. -/
lemma liftSelectorSubset_def (V : blockSelectorFamily N k) (T : Finset (Fin k)) :
    liftSelectorSubset V T = T.image (selectorCoord V) :=
  rfl

/-- Membership characterization for `CommunicationComplexity.liftSelectorSubset`. -/
@[simp, grind =]
lemma mem_liftSelectorSubset_iff (V : blockSelectorFamily N k) (T : Finset (Fin k)) (u : Fin N) :
    u ∈ liftSelectorSubset V T ↔ ∃ i ∈ T, selectorCoord V i = u := by
  simp [liftSelectorSubset]

/-- Lifting the empty subset along any block selector yields the empty subset. -/
@[simp, grind =]
lemma liftSelectorSubset_empty (V : blockSelectorFamily N k) :
    liftSelectorSubset V ∅ = ∅ :=
  Finset.image_empty _

/-- When $k \mid N$, lifting `Finset.univ` along $V \in \mathcal{V}(N, k)$ recovers $V$. -/
@[simp]
lemma liftSelectorSubset_univ (hkN : k ∣ N) (V : blockSelectorFamily N k) :
    liftSelectorSubset V Finset.univ = V.1 :=
  (selector_eq_image_selectorCoord hkN V).symm

/-- Lifting a subset $T \subseteq \mathrm{Fin}\,k$ along a block selector $V \in \mathcal{V}(N, k)$
preserves cardinality: $|V(T)| = |T|$. -/
@[simp, grind =]
lemma card_liftSelectorSubset (V : blockSelectorFamily N k) (T : Finset (Fin k)) :
    (liftSelectorSubset V T).card = T.card :=
  Finset.card_image_of_injective T (selectorCoord_strictMono V).injective

/-- An index $u \in \mathrm{Fin}\,N$ belongs to $V(T) \cap I_i$ if and only if $i \in T$ and
$u$ is the $i$-th coordinate of $V$. -/
lemma mem_liftSelectorSubset_inter_block_iff (V : blockSelectorFamily N k)
    (T : Finset (Fin k)) (i : Fin k) (u : Fin N) :
    u ∈ liftSelectorSubset V T ∩ block N k i ↔ i ∈ T ∧ u = selectorCoord V i := by
  simp only [Finset.mem_inter, mem_liftSelectorSubset_iff]
  refine ⟨?_, fun ⟨hiT, hEq⟩ ↦ hEq ▸ ⟨⟨i, hiT, rfl⟩, selectorCoord_mem_block V i⟩⟩
  rintro ⟨⟨j, hjT, rfl⟩, huB⟩
  obtain rfl : j = i := eq_of_mem_block_of_mem_block (selectorCoord_mem_block V j) huB
  exact ⟨hjT, rfl⟩

variable (N k) in
/-- For a subset $S \subseteq \mathrm{Fin}\,N$, the set of block indices $i \in \mathrm{Fin}\,k$
for which $S \cap I_i$ is nonempty. -/
def activeBlocks (S : Finset (Fin N)) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ (S ∩ block N k i).Nonempty)

variable (N k) in
/-- Explicit filter representation of `CommunicationComplexity.activeBlocks`. -/
lemma activeBlocks_def (S : Finset (Fin N)) :
    activeBlocks N k S = Finset.univ.filter (fun i : Fin k ↦ (S ∩ block N k i).Nonempty) :=
  rfl

/-- A block index $i \in \mathrm{Fin}\,k$ belongs to `CommunicationComplexity.activeBlocks` for
$S \subseteq \mathrm{Fin}\,N$ if and only if $S \cap I_i$ is nonempty. -/
@[simp, grind =]
lemma mem_activeBlocks_iff {S : Finset (Fin N)} {i : Fin k} :
    i ∈ activeBlocks N k S ↔ (S ∩ block N k i).Nonempty := by
  simp [activeBlocks]

/-- If $V(T) = S$, then $T$ equals the active block set of $S$. -/
lemma eq_activeBlocks_of_liftSubset_eq {V : blockSelectorFamily N k}
    {T : Finset (Fin k)} {S : Finset (Fin N)} (h : liftSelectorSubset V T = S) :
    T = activeBlocks N k S := by
  subst h
  ext i
  simp only [mem_activeBlocks_iff, Finset.Nonempty, mem_liftSelectorSubset_inter_block_iff]
  exact ⟨fun hi ↦ ⟨selectorCoord V i, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩

/-- If $V_1(T) = V_2(T)$, then the selector coordinates of $V_1$ and $V_2$ agree on $T$. -/
lemma selectorCoord_eq_of_liftSubset_eq {V₁ V₂ : blockSelectorFamily N k}
    {T : Finset (Fin k)} (h : liftSelectorSubset V₁ T = liftSelectorSubset V₂ T)
    {i : Fin k} (hi : i ∈ T) : selectorCoord V₁ i = selectorCoord V₂ i := by
  have hmem : selectorCoord V₁ i ∈ liftSelectorSubset V₂ T ∩ block N k i := by
    rw [← h, mem_liftSelectorSubset_inter_block_iff]
    exact ⟨hi, rfl⟩
  exact ((mem_liftSelectorSubset_inter_block_iff V₂ T i (selectorCoord V₁ i)).mp hmem).2

variable (N k) in
/-- The fiber of block selectors $V \in \mathcal{V}(N, k)$ satisfying $V(T) = S$. -/
def selectorFiber (T : Finset (Fin k)) (S : Finset (Fin N)) :
    Finset (blockSelectorFamily N k) :=
  Finset.univ.filter (fun V : blockSelectorFamily N k ↦ liftSelectorSubset V T = S)

variable (N k) in
/-- Explicit filter representation of `CommunicationComplexity.selectorFiber`. -/
lemma selectorFiber_def (T : Finset (Fin k)) (S : Finset (Fin N)) :
    selectorFiber N k T S =
      Finset.univ.filter (fun V : blockSelectorFamily N k ↦ liftSelectorSubset V T = S) :=
  rfl

/-- A block selector $V \in \mathcal{V}(N, k)$ belongs to `CommunicationComplexity.selectorFiber`
for $(T, S)$ if and only if $V(T) = S$. -/
@[simp, grind =]
lemma mem_selectorFiber_iff {T : Finset (Fin k)} {S : Finset (Fin N)}
    {V : blockSelectorFamily N k} :
    V ∈ selectorFiber N k T S ↔ liftSelectorSubset V T = S := by
  simp [selectorFiber]

/-- When $1 \le N$, $k \mid N$, and $d \le |T|$, at most $(N / k)^{k - d}$ block selectors
$V \in \mathcal{V}(N, k)$ satisfy $V(T) = S$. -/
lemma card_selectorFiber_le (hN : 1 ≤ N) (hkN : k ∣ N) {d : ℕ} {T : Finset (Fin k)}
    (hd : d ≤ T.card) (S : Finset (Fin N)) :
    (selectorFiber N k T S).card ≤ (N / k) ^ (k - d) := by
  let restrictCompl : selectorFiber N k T S → ({i : Fin k // i ∉ T} → Fin (N / k)) :=
    fun V i ↦ funOfSelector V.1 i.1
  have hinj : Function.Injective restrictCompl := by
    intro V₁ V₂ hEq
    apply Subtype.ext
    apply (blockSelectorEquiv hkN).symm.injective
    funext i
    by_cases hi : i ∈ T
    · have hV₁ : liftSelectorSubset V₁.1 T = S := mem_selectorFiber_iff.mp V₁.2
      have hV₂ : liftSelectorSubset V₂.1 T = S := mem_selectorFiber_iff.mp V₂.2
      have hcoord := selectorCoord_eq_of_liftSubset_eq (hV₁.trans hV₂.symm) hi
      ext
      simp [hcoord]
    · exact congr_fun hEq ⟨i, hi⟩
  have hcard :
      (selectorFiber N k T S).card ≤ Fintype.card ({i : Fin k // i ∉ T} → Fin (N / k)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective restrictCompl hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin] at hcard
  exact hcard.trans
    (Nat.pow_le_pow_right (Nat.div_pos (Nat.le_of_dvd hN hkN) (Nat.pos_of_dvd_of_pos hkN hN))
      (Nat.sub_le_sub_left hd k))

end CommunicationComplexity

end SelectorFibers
