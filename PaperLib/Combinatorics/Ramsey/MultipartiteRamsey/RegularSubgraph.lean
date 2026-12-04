module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Regular Spanning Subgraphs of Complete Balanced Multipartite Graphs

This module develops cyclic neighborhood operators on `Fin w` and constructs $d$-regular
spanning subgraphs of the complete balanced $j$-partite graph $K_j(s)$
(`SimpleGraph.completeEquipartiteGraph j s`) for every feasible degree $d$, proving the complete
necessary and sufficient characterization: for $1 \le j$ and $1 \le s$, $K_j(s)$ contains a
$d$-regular spanning subgraph if and only if $d \le (j - 1) s$ and $2 \mid j s d$.

The construction decomposes $K_j(s)$ into pairwise edge-disjoint atomic $2$-factors and $1$-factors:

1. **Cyclic neighborhood operators (`PaperLib.Fin.cyclicStepPlus`, `PaperLib.Fin.cyclicStepMinus`,
   `PaperLib.Fin.cyclicPair`, `PaperLib.Fin.cyclicBall`)**: forward and backward modular shifts on
   `Fin w`, symmetric step-$c$ pairs of cardinality $2$ when $0 < c$ and $2c < w$ (or cardinality
   $1$ at the half-step $c = w / 2$ for even $w$), and nested cyclic balls of cardinality $2k$ for
   $2k < w$.
2. **Atomic spanning factors of $K_j(s)$**:
   - `PaperLib.SimpleGraph.equipartiteCyclicStep`: $2$-regular spanning subgraphs on
     `Fin j × Fin s` pairing part-step $\pm a$ ($0 < a$, $2a < j$) with fiber-step $\pm b$
     ($b \in \mathrm{Fin}\, s$).
   - `PaperLib.SimpleGraph.bipartiteCirculant`: $1$-regular spanning matchings of $K_2(s)$ for
     $j = 2$.
   - `PaperLib.SimpleGraph.equipartiteHalfMatching`: $1$-regular spanning matchings across
     antipodal parts $i \mapsto i + j / 2$ for even $j \ge 2$.
   - `PaperLib.SimpleGraph.equipartiteOddMatching`: a $1$-regular spanning matching for odd
     $j \ge 3$ and even $s \ge 2$, embedded inside a $4$-regular union of two step-$1$ $2$-factors
     whose complement yields a $3$-regular spanning subgraph disjoint from all remaining
     $2$-factors.
3. **Existence and characterization**: combining subsets of edge-disjoint $2$-factors and
   $1$-factors covers all even degrees $d \le (j - 1) s$ when $j$ and $s$ are odd, all degrees
   $d \le (j - 1) s$ when $j$ or $s$ is even, and matches the degree bound and handshaking
   parity condition $2 \mid j s d$ for all $1 \le j, s$.

## Main definitions

- `PaperLib.Fin.cyclicStepPlus`, `PaperLib.Fin.cyclicStepMinus`, `PaperLib.Fin.cyclicPair`,
  `PaperLib.Fin.cyclicBall`: cyclic shift, symmetric pair, and punctured ball operators on `Fin w`.
- `PaperLib.SimpleGraph.equipartiteCyclicStep`, `PaperLib.SimpleGraph.bipartiteCirculant`,
  `PaperLib.SimpleGraph.equipartiteHalfMatching`, `PaperLib.SimpleGraph.equipartiteOddMatching`:
  atomic $2$-regular and $1$-regular spanning factors of `SimpleGraph.completeEquipartiteGraph j s`.

## Main results

- `PaperLib.Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq`, `PaperLib.Fin.mem_cyclicPair_iff`,
  `PaperLib.Fin.mem_cyclicPair_comm`, `PaperLib.Fin.notMem_cyclicPair_self`,
  `PaperLib.Fin.card_cyclicPair_of_two_mul_lt`,
  `PaperLib.Fin.cyclicStepPlus_half_eq_cyclicStepMinus_half`, `PaperLib.Fin.card_cyclicPair_half`,
  `PaperLib.Fin.cyclicPair_half_lt_or_gt`.
- `PaperLib.Fin.cyclicBall_zero`, `PaperLib.Fin.cyclicBall_succ`,
  `PaperLib.Fin.mem_cyclicBall_iff`, `PaperLib.Fin.mem_cyclicBall_comm`,
  `PaperLib.Fin.notMem_cyclicBall_self`, `PaperLib.Fin.disjoint_cyclicBall_cyclicPair`,
  `PaperLib.Fin.card_cyclicBall`.
- `PaperLib.SimpleGraph.degree_sup_of_disjoint_adj`, `PaperLib.SimpleGraph.degree_sup_of_disjoint`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.sup_of_disjoint`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.sdiff_of_le`.
- `PaperLib.SimpleGraph.exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even`,
  `PaperLib.SimpleGraph.exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts`,
  `PaperLib.SimpleGraph.exists_isRegularOfDegree_le_completeEquipartiteGraph`,
  `PaperLib.SimpleGraph.exists_isRegularOfDegree_le_completeEquipartiteGraph_iff`.

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  DOI: 10.1007/978-1-84628-970-5.
- A. P. Burger and J. H. van Vuuren, *Ramsey numbers in complete balanced multipartite graphs.
  Part I: Set numbers*, Discrete Mathematics 283 (2004), no. 1–3, 37–43,
  DOI: 10.1016/j.disc.2004.02.004.
- A. P. Burger and J. H. van Vuuren, *Ramsey numbers in complete balanced multipartite graphs.
  Part II: Size numbers*, Discrete Mathematics 283 (2004), no. 1–3, 45–49,
  DOI: 10.1016/j.disc.2004.02.003.
- B. Landman and A. Robertson, *Ramsey Theory on the Integers*, American Mathematical Society,
  2003, DOI: 10.1090/stml/024.
- Y. Li and Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  DOI: 10.1007/978-3-031-12762-5.
-/

public section

namespace PaperLib.Fin

open _root_.Fin

section CyclicOperators

private lemma mod_ne_add_mod {a d w : ℕ} (hd0 : 0 < d) (hdw : d < w) :
    a % w ≠ (a + d) % w := by
  have hw : 0 < w := lt_trans hd0 hdw
  set r := a % w
  have hr : r < w := Nat.mod_lt a hw
  have hadd : (a + d) % w = (r + d) % w := (Nat.mod_add_mod a w d).symm
  rw [hadd]
  rcases lt_or_ge (r + d) w with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hsub : (r + d) % w = r + d - w := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Forward cyclic shift by `c` steps modulo `w` on `Fin w`. -/
def cyclicStepPlus (c : ℕ) {w : ℕ} (i : Fin w) : Fin w :=
  ⟨(i.val + c) % w, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding lemma for `PaperLib.Fin.cyclicStepPlus`. -/
theorem cyclicStepPlus_def (c : ℕ) {w : ℕ} (i : Fin w) :
    cyclicStepPlus c i = ⟨(i.val + c) % w, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- Underlying natural-number value of `PaperLib.Fin.cyclicStepPlus`. -/
@[simp]
theorem val_cyclicStepPlus (c : ℕ) {w : ℕ} (i : Fin w) :
    (cyclicStepPlus c i).val = (i.val + c) % w := by rfl

/-- Backward cyclic shift by `c` steps modulo `w` on `Fin w`. -/
def cyclicStepMinus (c : ℕ) {w : ℕ} (i : Fin w) : Fin w :=
  ⟨(i.val + (w - c % w)) % w, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding lemma for `PaperLib.Fin.cyclicStepMinus`. -/
theorem cyclicStepMinus_def (c : ℕ) {w : ℕ} (i : Fin w) :
    cyclicStepMinus c i = ⟨(i.val + (w - c % w)) % w, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl

/-- Underlying natural-number value of `PaperLib.Fin.cyclicStepMinus`. -/
@[simp]
theorem val_cyclicStepMinus (c : ℕ) {w : ℕ} (i : Fin w) :
    (cyclicStepMinus c i).val = (i.val + (w - c % w)) % w := by rfl

/-- Forward and backward cyclic shifts are mutually inverse on `Fin w`. -/
theorem cyclicStepPlus_eq_iff_cyclicStepMinus_eq {c w : ℕ} {i p : Fin w} :
    cyclicStepPlus c i = p ↔ cyclicStepMinus c p = i := by
  have hw : 0 < w := Fin.pos i
  set r := c % w
  have hr : r < w := Nat.mod_lt c hw
  have hplus : (i.val + c) % w = (i.val + r) % w := by simp [r]
  rw [Fin.ext_iff, Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepMinus, hplus]
  rcases lt_or_ge (i.val + r) w with hi_lt | hi_ge
  · rw [Nat.mod_eq_of_lt hi_lt]
    constructor
    · intro hp
      rw [← hp]
      have hsub : i.val + r + (w - r) = i.val + w := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · intro hp
      rcases lt_or_ge (p.val + (w - r)) w with hp_lt | hp_ge
      · rw [Nat.mod_eq_of_lt hp_lt] at hp; omega
      · have hsub : (p.val + (w - r)) % w = p.val + (w - r) - w := by
          rw [Nat.mod_eq_sub_mod hp_ge, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hp; omega
  · have hisub : (i.val + r) % w = i.val + r - w := by
      rw [Nat.mod_eq_sub_mod hi_ge, Nat.mod_eq_of_lt (by omega)]
    rw [hisub]
    constructor
    · intro hp
      rw [← hp]
      have hsub : i.val + r - w + (w - r) = i.val := by omega
      rw [hsub, Nat.mod_eq_of_lt i.isLt]
    · intro hp
      rcases lt_or_ge (p.val + (w - r)) w with hp_lt | hp_ge
      · rw [Nat.mod_eq_of_lt hp_lt] at hp; omega
      · have hsub : (p.val + (w - r)) % w = p.val + (w - r) - w := by
          rw [Nat.mod_eq_sub_mod hp_ge, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hp; omega

private lemma cyclicStepPlus_inj_right {w : ℕ} (x : Fin w) {b₁ b₂ : Fin w}
    (h : cyclicStepPlus b₁.val x = cyclicStepPlus b₂.val x) : b₁ = b₂ := by
  rw [Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus] at h
  rcases lt_trichotomy b₁.val b₂.val with hlt | heq | hgt
  · exfalso
    have hadd : x.val + b₂.val = (x.val + b₁.val) + (b₂.val - b₁.val) := by omega
    rw [hadd] at h
    exact mod_ne_add_mod (by omega) (by omega) h
  · exact Fin.ext heq
  · exfalso
    have hadd : x.val + b₁.val = (x.val + b₂.val) + (b₁.val - b₂.val) := by omega
    rw [hadd] at h
    exact mod_ne_add_mod (by omega) (by omega) h.symm

/-- Two-element (or singleton at half-step) cyclic neighborhood at step `c` around `i : Fin w`. -/
def cyclicPair (c : ℕ) {w : ℕ} (i : Fin w) : Finset (Fin w) :=
  {cyclicStepPlus c i, cyclicStepMinus c i}

/-- Definitional unfolding lemma for `PaperLib.Fin.cyclicPair`. -/
theorem cyclicPair_def (c : ℕ) {w : ℕ} (i : Fin w) :
    cyclicPair c i = {cyclicStepPlus c i, cyclicStepMinus c i} := by rfl

/-- Membership characterization for `PaperLib.Fin.cyclicPair`. -/
@[simp, grind =]
theorem mem_cyclicPair_iff {c w : ℕ} {i p : Fin w} :
    p ∈ cyclicPair c i ↔ p = cyclicStepPlus c i ∨ p = cyclicStepMinus c i := by
  simp [cyclicPair]

/-- Symmetry of membership in `PaperLib.Fin.cyclicPair`. -/
theorem mem_cyclicPair_comm {c w : ℕ} {i p : Fin w} :
    p ∈ cyclicPair c i ↔ i ∈ cyclicPair c p := by
  simp only [mem_cyclicPair_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr (cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp rfl).symm
    · exact Or.inl (cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr rfl).symm
  · rintro (rfl | rfl)
    · exact Or.inr (cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp rfl).symm
    · exact Or.inl (cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr rfl).symm

/-- A vertex is never in its own cyclic pair for `0 < c < w`. -/
theorem notMem_cyclicPair_self {c w : ℕ} (hc0 : 0 < c) (hcw : c < w) (i : Fin w) :
    i ∉ cyclicPair c i := by
  rw [mem_cyclicPair_iff]
  have hmod := mod_ne_add_mod hc0 hcw (a := i.val)
  rw [Nat.mod_eq_of_lt i.isLt] at hmod
  rintro (h | h)
  · rw [Fin.ext_iff, val_cyclicStepPlus] at h; exact hmod h
  · have h' := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr h.symm
    rw [Fin.ext_iff, val_cyclicStepPlus] at h'; exact hmod h'.symm

/-- When `0 < c` and `2 * c < w`, the cyclic pair around any vertex has cardinality `2`. -/
theorem card_cyclicPair_of_two_mul_lt {c w : ℕ} (hc0 : 0 < c) (hc : 2 * c < w) (i : Fin w) :
    (cyclicPair c i).card = 2 := by
  rw [cyclicPair_def, Finset.card_pair]
  intro h
  have h2 := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr h.symm
  rw [Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus, Nat.mod_add_mod] at h2
  have hcc : i.val + c + c = i.val + 2 * c := by omega
  rw [hcc] at h2
  have hmod := mod_ne_add_mod (a := i.val) (by omega : 0 < 2 * c) hc
  rw [Nat.mod_eq_of_lt i.isLt] at hmod
  exact hmod h2.symm

/-- For even `w`, the forward and backward half-step cyclic shifts agree. -/
theorem cyclicStepPlus_half_eq_cyclicStepMinus_half {w : ℕ} (hw : Even w) (i : Fin w) :
    cyclicStepPlus (w / 2) i = cyclicStepMinus (w / 2) i := by
  have hw_pos : 0 < w := Fin.pos i
  obtain ⟨k, rfl⟩ := hw
  have hk_lt : (k + k) / 2 < k + k := by omega
  have hhalf : k + k - (k + k) / 2 % (k + k) = (k + k) / 2 := by
    rw [Nat.mod_eq_of_lt hk_lt]; omega
  ext; simp [hhalf]

/-- For even `w ≥ 2`, the half-step cyclic pair around any vertex has cardinality `1`. -/
theorem card_cyclicPair_half {w : ℕ} (hw : Even w) (_hw2 : 2 ≤ w) (i : Fin w) :
    (cyclicPair (w / 2) i).card = 1 := by
  rw [cyclicPair_def, cyclicStepPlus_half_eq_cyclicStepMinus_half hw i, Finset.pair_eq_singleton,
    Finset.card_singleton]

/-- Order comparison between a vertex and its half-step cyclic partner for even `w ≥ 2`. -/
theorem cyclicPair_half_lt_or_gt {w : ℕ} (hw : Even w) (hw2 : 2 ≤ w) {l r : Fin w}
    (hr : r ∈ cyclicPair (w / 2) l) :
    (l < r ↔ l.val < w / 2) ∧ (r < l ↔ w / 2 ≤ l.val) := by
  rw [mem_cyclicPair_iff, ← cyclicStepPlus_half_eq_cyclicStepMinus_half hw l, or_self] at hr
  have hrval : r.val = (l.val + w / 2) % w := by rw [hr, val_cyclicStepPlus]
  obtain ⟨k, rfl⟩ := hw
  have hk_pos : 0 < k := by omega
  have hk_eq : (k + k) / 2 = k := by omega
  rw [hk_eq] at hrval ⊢
  rcases lt_or_ge l.val k with hl | hl
  · have hlt : l.val + k < k + k := by omega
    rw [Nat.mod_eq_of_lt hlt] at hrval
    have hlt_fin : l < r := by rw [Fin.lt_def, hrval]; omega
    have hnot_gt : ¬ (r < l) := not_lt.mpr (le_of_lt hlt_fin)
    omega
  · have hge : k + k ≤ l.val + k := by omega
    have hsub : (l.val + k) % (k + k) = l.val + k - (k + k) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hrval
    have hgt_fin : r < l := by rw [Fin.lt_def, hrval]; omega
    have hnot_lt : ¬ (l < r) := not_lt.mpr (le_of_lt hgt_fin)
    omega

/-- Union of cyclic pairs for steps `1 ≤ c ≤ k` around `i : Fin w`. -/
def cyclicBall (k : ℕ) {w : ℕ} (i : Fin w) : Finset (Fin w) :=
  (Finset.Icc 1 k).biUnion fun c ↦ cyclicPair c i

/-- Definitional unfolding lemma for `PaperLib.Fin.cyclicBall`. -/
theorem cyclicBall_def (k : ℕ) {w : ℕ} (i : Fin w) :
    cyclicBall k i = (Finset.Icc 1 k).biUnion fun c ↦ cyclicPair c i := by rfl

/-- The radius-`0` cyclic ball is empty. -/
@[simp]
theorem cyclicBall_zero {w : ℕ} (i : Fin w) : cyclicBall 0 i = ∅ := by simp [cyclicBall]

/-- Inductive step decomposing `PaperLib.Fin.cyclicBall (k + 1) i` into `cyclicBall k i` and
`cyclicPair (k + 1) i`. -/
theorem cyclicBall_succ (k : ℕ) {w : ℕ} (i : Fin w) :
    cyclicBall (k + 1) i = cyclicBall k i ∪ cyclicPair (k + 1) i := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [cyclicBall_def, cyclicBall_def, hIcc, Finset.biUnion_insert, Finset.union_comm]

/-- Membership characterization for `PaperLib.Fin.cyclicBall`. -/
@[grind =]
theorem mem_cyclicBall_iff {k w : ℕ} {i p : Fin w} :
    p ∈ cyclicBall k i ↔ ∃ c ∈ Finset.Icc 1 k, p ∈ cyclicPair c i := by simp [cyclicBall]

/-- Symmetry of membership in `PaperLib.Fin.cyclicBall`. -/
theorem mem_cyclicBall_comm {k w : ℕ} {i p : Fin w} :
    p ∈ cyclicBall k i ↔ i ∈ cyclicBall k p := by
  simp only [mem_cyclicBall_iff]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦ mem_cyclicPair_comm

/-- A vertex is never in its own cyclic ball when `2 * k < w`. -/
theorem notMem_cyclicBall_self {k w : ℕ} (hk : 2 * k < w) (i : Fin w) :
    i ∉ cyclicBall k i := by
  rw [mem_cyclicBall_iff]
  rintro ⟨c, hc, hic⟩
  rw [Finset.mem_Icc] at hc
  exact notMem_cyclicPair_self (by omega) (by omega) i hic

private lemma disjoint_cyclicPair_of_lt {a c w : ℕ} (ha0 : 0 < a) (hac : a < c)
    (hcw : a + c < w) (i : Fin w) :
    Disjoint (cyclicPair a i) (cyclicPair c i) := by
  rw [Finset.disjoint_left]
  intro p hpa hpc
  rw [mem_cyclicPair_iff] at hpa hpc
  rcases hpa with rfl | hpa <;> rcases hpc with hpc | hpc
  · rw [Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus] at hpc
    have hadd : i.val + c = (i.val + a) + (c - a) := by omega
    rw [hadd] at hpc
    exact mod_ne_add_mod (a := i.val + a) (by omega : 0 < c - a) (by omega : c - a < w) hpc
  · have hcp := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hpc.symm
    rw [Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus, Nat.mod_add_mod] at hcp
    have hac_eq : i.val + a + c = i.val + (a + c) := by omega
    rw [hac_eq] at hcp
    have hmod := mod_ne_add_mod (a := i.val) (by omega : 0 < a + c) hcw
    rw [Nat.mod_eq_of_lt i.isLt] at hmod; exact hmod hcp.symm
  · have hap := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hpa.symm
    rw [hpc, Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus, Nat.mod_add_mod] at hap
    have hca_eq : i.val + c + a = i.val + (c + a) := by omega
    rw [hca_eq] at hap
    have hmod := mod_ne_add_mod (a := i.val) (by omega : 0 < c + a) (by omega : c + a < w)
    rw [Nat.mod_eq_of_lt i.isLt] at hmod; exact hmod hap.symm
  · have hap := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hpa.symm
    have hcp := cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hpc.symm
    rw [← hcp, Fin.ext_iff, val_cyclicStepPlus, val_cyclicStepPlus] at hap
    have hadd : p.val + c = (p.val + a) + (c - a) := by omega
    rw [hadd] at hap
    exact mod_ne_add_mod (a := p.val + a) (by omega : 0 < c - a) (by omega : c - a < w) hap

/-- The cyclic ball of radius `k` is disjoint from the cyclic pair at step `c > k` when
`2 * c < w`. -/
theorem disjoint_cyclicBall_cyclicPair {k c w : ℕ} (hc : 2 * c < w) (hkc : k < c) (i : Fin w) :
    Disjoint (cyclicBall k i) (cyclicPair c i) := by
  rw [Finset.disjoint_left]
  intro p hpk hpc
  rw [mem_cyclicBall_iff] at hpk
  obtain ⟨a, ha, hpa⟩ := hpk
  rw [Finset.mem_Icc] at ha
  exact (Finset.disjoint_left.mp
    (disjoint_cyclicPair_of_lt (by omega) (by omega) (by omega) i)) hpa hpc

/-- The cyclic ball of radius `k` around any vertex has cardinality `2 * k` when `2 * k < w`. -/
theorem card_cyclicBall {k w : ℕ} (hk : 2 * k < w) (i : Fin w) :
    (cyclicBall k i).card = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cyclicBall_succ, Finset.card_union_of_disjoint
      (disjoint_cyclicBall_cyclicPair hk (Nat.lt_succ_self k) i),
      ih (by omega), card_cyclicPair_of_two_mul_lt (Nat.succ_pos k) hk i]
    omega

end CyclicOperators

end PaperLib.Fin

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DisjointDegree

/-- If two graphs on the same vertex type share no edges, the degree of a vertex in their
supremum is the sum of their degrees. -/
theorem degree_sup_of_disjoint_adj {V : Type*} {G₁ G₂ : SimpleGraph V} {v : V}
    [Fintype ((G₁ ⊔ G₂).neighborSet v)] [Fintype (G₁.neighborSet v)]
    [Fintype (G₂.neighborSet v)]
    (h : ∀ u w, ¬ (G₁.Adj u w ∧ G₂.Adj u w)) :
    (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v := by
  have hdisj : Disjoint G₁ G₂ := by
    rw [disjoint_iff_inf_le]
    intro u w huw
    exact (h u w huw).elim
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint (v := v) hdisj,
    Finset.card_disjUnion]

/-- If two graphs on the same vertex type are disjoint, the degree of a vertex in their
supremum is the sum of their degrees. -/
theorem degree_sup_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V} {v : V}
    [Fintype ((G₁ ⊔ G₂).neighborSet v)] [Fintype (G₁.neighborSet v)]
    [Fintype (G₂.neighborSet v)] (h : Disjoint G₁ G₂) :
    (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v :=
  degree_sup_of_disjoint_adj (disjoint_iff_inf_le.mp h)

/-- The supremum of two edge-disjoint regular graphs is regular of the sum of their degrees. -/
theorem IsRegularOfDegree.sup_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V}
    [LocallyFinite G₁] [LocallyFinite G₂] [LocallyFinite (G₁ ⊔ G₂)]
    {d₁ d₂ : ℕ} (h₁ : G₁.IsRegularOfDegree d₁) (h₂ : G₂.IsRegularOfDegree d₂)
    (hdisj : Disjoint G₁ G₂) :
    (G₁ ⊔ G₂).IsRegularOfDegree (d₁ + d₂) := by
  intro v
  rw [degree_sup_of_disjoint hdisj, h₁ v, h₂ v]

/-- Removing a `d₂`-regular subgraph from a `d₁`-regular graph yields a `(d₁ - d₂)`-regular
graph. -/
theorem IsRegularOfDegree.sdiff_of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    [LocallyFinite G₁] [LocallyFinite G₂] [LocallyFinite (G₁ \ G₂)]
    {d₁ d₂ : ℕ} (h₁ : G₁.IsRegularOfDegree d₁) (h₂ : G₂.IsRegularOfDegree d₂)
    (hle : G₂ ≤ G₁) :
    (G₁ \ G₂).IsRegularOfDegree (d₁ - d₂) := by
  intro v
  have hsup : (G₁ \ G₂) ⊔ G₂ = G₁ := by
    ext x y
    simp only [sup_adj, sdiff_adj]
    have hxy := @hle x y
    tauto
  let inst : Fintype ↑(((G₁ \ G₂) ⊔ G₂).neighborSet v) :=
    Fintype.ofEquiv ↑(G₁.neighborSet v)
      (Equiv.subtypeEquivRight fun w ↦ by simp only [mem_neighborSet, hsup])
  have hdeg := @degree_sup_of_disjoint V (G₁ \ G₂) G₂ v inst _ _ disjoint_sdiff_self_left
  have h1v : @degree V ((G₁ \ G₂) ⊔ G₂) v inst = d₁ := by
    rw [← @ncard_neighborSet V ((G₁ \ G₂) ⊔ G₂) v inst, hsup, ncard_neighborSet, h₁ v]
  rw [h1v, h₂ v] at hdeg
  omega

private lemma isRegularOfDegree_iff_forall_ncard_neighborSet {V : Type*} (G : SimpleGraph V)
    [LocallyFinite G] (d : ℕ) :
    G.IsRegularOfDegree d ↔ ∀ v : V, (G.neighborSet v).ncard = d :=
  forall_congr' fun v ↦ by rw [ncard_neighborSet]

private lemma ncard_neighborSet_sup_of_disjoint {V : Type*} [Finite V]
    {G₁ G₂ : SimpleGraph V} (hdisj : Disjoint G₁ G₂) (v : V) :
    ((G₁ ⊔ G₂).neighborSet v).ncard = (G₁.neighborSet v).ncard + (G₂.neighborSet v).ncard := by
  classical
  have h1 : Fintype (G₁.neighborSet v) := Fintype.ofFinite _
  have h2 : Fintype (G₂.neighborSet v) := Fintype.ofFinite _
  have h12 : Fintype ((G₁ ⊔ G₂).neighborSet v) := Fintype.ofFinite _
  simp_rw [ncard_neighborSet]
  exact @degree_sup_of_disjoint V G₁ G₂ v h12 h1 h2 hdisj

private lemma ncard_neighborSet_sdiff_of_le {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (hle : G₂ ≤ G₁) (v : V) :
    ((G₁ \ G₂).neighborSet v).ncard = (G₁.neighborSet v).ncard - (G₂.neighborSet v).ncard := by
  have hsup : (G₁ \ G₂) ⊔ G₂ = G₁ := by
    ext x y
    simp only [sup_adj, sdiff_adj]
    have hxy := @hle x y
    tauto
  have hdisj : Disjoint (G₁ \ G₂) G₂ := disjoint_sdiff_self_left
  have hsum := ncard_neighborSet_sup_of_disjoint hdisj v
  rw [hsup] at hsum
  omega

private lemma finsetSup_adj {V ι : Type*} (s : Finset ι)
    (f : ι → SimpleGraph V) (u v : V) :
    (s.sup f).Adj u v ↔ ∃ i ∈ s, (f i).Adj u v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ih]

private lemma disjoint_finsetSup {V ι : Type*} (s : Finset ι)
    (f : ι → SimpleGraph V) (H : SimpleGraph V)
    (h : ∀ i ∈ s, Disjoint (f i) H) :
    Disjoint (s.sup f) H := by
  classical
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  rw [finsetSup_adj] at h1
  obtain ⟨i, hi, hi1⟩ := h1
  exact disjoint_iff_inf_le.mp (h i hi) ⟨hi1, h2⟩

private lemma ncard_neighborSet_finsetSup {V ι : Type*} [Finite V]
    (s : Finset ι) (f : ι → SimpleGraph V) (r : ℕ)
    (hreg : ∀ i ∈ s, ∀ v : V, ((f i).neighborSet v).ncard = r)
    (hdisj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂)) (v : V) :
    ((s.sup f).neighborSet v).ncard = s.card * r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hreg' : ∀ i ∈ s, ∀ w : V, ((f i).neighborSet w).ncard = r :=
      fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi)
    have hdisj' : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂) :=
      fun i₁ hi₁ i₂ hi₂ hne ↦ hdisj i₁ (Finset.mem_insert_of_mem hi₁) i₂
        (Finset.mem_insert_of_mem hi₂) hne
    have hdisj_a : Disjoint (f a) (s.sup f) :=
      (disjoint_finsetSup s f (f a) fun b hb ↦
        (hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))).symm).symm
    rw [Finset.sup_insert, ncard_neighborSet_sup_of_disjoint hdisj_a v,
      hreg a (Finset.mem_insert_self a s) v, ih hreg' hdisj',
      Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]

end DisjointDegree

section AtomicFactors

/-- Atomic `2`-regular spanning subgraph of `completeEquipartiteGraph j s` pairing cyclic part
step `±a` (`0 < a < j`) with cyclic fiber step `±b`. -/
def equipartiteCyclicStep (j s a : ℕ) (b : Fin s) : SimpleGraph (Fin j × Fin s) where
  Adj u v := (0 < a ∧ a < j) ∧
    ((v.1 = Fin.cyclicStepPlus a u.1 ∧ v.2 = Fin.cyclicStepPlus b.val u.2) ∨
     (v.1 = Fin.cyclicStepMinus a u.1 ∧ v.2 = Fin.cyclicStepMinus b.val u.2))
  symm := ⟨fun _ _ huv ↦ by
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨(Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp h1.symm).symm,
        (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp h2.symm).symm⟩
    · exact Or.inl ⟨(Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr h1.symm).symm,
        (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr h2.symm).symm⟩⟩
  loopless := ⟨fun u hu ↦ by
    rcases hu.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.notMem_cyclicPair_self hu.1.1 hu.1.2 u.1
        (Fin.mem_cyclicPair_iff.mpr (Or.inl h1))
    · exact Fin.notMem_cyclicPair_self hu.1.1 hu.1.2 u.1
        (Fin.mem_cyclicPair_iff.mpr (Or.inr h1))⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.equipartiteCyclicStep`. -/
@[simp, grind =]
theorem equipartiteCyclicStep_adj (j s a : ℕ) (b : Fin s) (u v : Fin j × Fin s) :
    (equipartiteCyclicStep j s a b).Adj u v ↔
      (0 < a ∧ a < j) ∧
        ((v.1 = Fin.cyclicStepPlus a u.1 ∧ v.2 = Fin.cyclicStepPlus b.val u.2) ∨
         (v.1 = Fin.cyclicStepMinus a u.1 ∧ v.2 = Fin.cyclicStepMinus b.val u.2)) :=
  Iff.rfl

/-- Every `equipartiteCyclicStep j s a b` is a spanning subgraph of
`completeEquipartiteGraph j s`. -/
theorem equipartiteCyclicStep_le (j s a : ℕ) (b : Fin s) :
    equipartiteCyclicStep j s a b ≤ completeEquipartiteGraph j s := by
  intro u v huv
  rw [completeEquipartiteGraph_adj]
  intro hEq
  rcases huv.2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Fin.notMem_cyclicPair_self huv.1.1 huv.1.2 u.1
      (Fin.mem_cyclicPair_iff.mpr (Or.inl (hEq.trans h1)))
  · exact Fin.notMem_cyclicPair_self huv.1.1 huv.1.2 u.1
      (Fin.mem_cyclicPair_iff.mpr (Or.inr (hEq.trans h1)))

private lemma ncard_neighborSet_equipartiteCyclicStep {j s a : ℕ} (ha0 : 0 < a) (haj : 2 * a < j)
    (b : Fin s) (u : Fin j × Fin s) :
    ((equipartiteCyclicStep j s a b).neighborSet u).ncard = 2 := by
  have haj' : a < j := by omega
  let p : Fin j × Fin s := (Fin.cyclicStepPlus a u.1, Fin.cyclicStepPlus b.val u.2)
  let m : Fin j × Fin s := (Fin.cyclicStepMinus a u.1, Fin.cyclicStepMinus b.val u.2)
  have hne : p ≠ m := by
    intro hpm
    have h1 : Fin.cyclicStepPlus a u.1 = Fin.cyclicStepMinus a u.1 := congrArg Prod.fst hpm
    have hcard := Fin.card_cyclicPair_of_two_mul_lt ha0 haj u.1
    rw [Fin.cyclicPair_def, h1, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  have hset : (equipartiteCyclicStep j s a b).neighborSet u = {p, m} := by
    ext v
    rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [equipartiteCyclicStep, ha0, haj', and_self, true_and, Prod.ext_iff, p, m]
  rw [hset, Set.ncard_pair hne]

/-- When `0 < a` and `2 * a < j`, `equipartiteCyclicStep j s a b` is `2`-regular. -/
theorem isRegularOfDegree_equipartiteCyclicStep {j s a : ℕ} (ha0 : 0 < a) (haj : 2 * a < j)
    (b : Fin s) [LocallyFinite (equipartiteCyclicStep j s a b)] :
    (equipartiteCyclicStep j s a b).IsRegularOfDegree 2 :=
  (isRegularOfDegree_iff_forall_ncard_neighborSet _ 2).mpr
    (ncard_neighborSet_equipartiteCyclicStep ha0 haj b)

/-- Distinct pairs `(a₁, b₁) ≠ (a₂, b₂)` with `0 < a₁, a₂` and `2 * a₁, 2 * a₂ < j` yield
edge-disjoint `equipartiteCyclicStep` graphs. -/
theorem disjoint_equipartiteCyclicStep {j s a₁ a₂ : ℕ} {b₁ b₂ : Fin s}
    (ha₁ : 0 < a₁) (haj₁ : 2 * a₁ < j) (ha₂ : 0 < a₂) (haj₂ : 2 * a₂ < j)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (equipartiteCyclicStep j s a₁ b₁) (equipartiteCyclicStep j s a₂ b₂) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  change (equipartiteCyclicStep j s a₁ b₁).Adj u v at h1
  change (equipartiteCyclicStep j s a₂ b₂).Adj u v at h2
  have hv1 : v.1 ∈ Fin.cyclicPair a₁ u.1 := by
    rcases h1.2 with ⟨hp, _⟩ | ⟨hm, _⟩
    · simp [hp]
    · simp [hm]
  have hv2 : v.1 ∈ Fin.cyclicPair a₂ u.1 := by
    rcases h2.2 with ⟨hp, _⟩ | ⟨hm, _⟩
    · simp [hp]
    · simp [hm]
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hball : v.1 ∈ Fin.cyclicBall (a₂ - 1) u.1 :=
      Fin.mem_cyclicBall_iff.mpr ⟨a₁, Finset.mem_Icc.mpr ⟨ha₁, by omega⟩, hv1⟩
    exact (Finset.disjoint_left.mp
      (Fin.disjoint_cyclicBall_cyclicPair haj₂ (by omega) u.1)) hball hv2
  · have hb : b₁ ≠ b₂ := fun hb ↦ hne (hb ▸ rfl)
    have hpm : Fin.cyclicStepPlus a₁ u.1 ≠ Fin.cyclicStepMinus a₁ u.1 := by
      intro h
      have hcard := Fin.card_cyclicPair_of_two_mul_lt ha₁ haj₁ u.1
      rw [Fin.cyclicPair_def, h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
      omega
    rcases h1.2 with ⟨hp1, hbp1⟩ | ⟨hm1, hbm1⟩ <;>
        rcases h2.2 with ⟨hp2, hbp2⟩ | ⟨hm2, hbm2⟩
    · exact hb (Fin.cyclicStepPlus_inj_right u.2 (hbp1.symm.trans hbp2))
    · exact hpm (hp1.symm.trans hm2)
    · exact hpm (hp2.symm.trans hm1)
    · have hp1' := Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hbm1.symm
      have hp2' := Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hbm2.symm
      exact hb (Fin.cyclicStepPlus_inj_right v.2 (hp1'.trans hp2'.symm))
  · have hball : v.1 ∈ Fin.cyclicBall (a₁ - 1) u.1 :=
      Fin.mem_cyclicBall_iff.mpr ⟨a₂, Finset.mem_Icc.mpr ⟨ha₂, by omega⟩, hv2⟩
    exact (Finset.disjoint_left.mp
      (Fin.disjoint_cyclicBall_cyclicPair haj₁ (by omega) u.1)) hball hv1

/-- Atomic `1`-regular bipartite circulant matching of `completeEquipartiteGraph 2 s` shifting
part `0` to part `1` by `b : Fin s`. -/
def bipartiteCirculant (s : ℕ) (b : Fin s) : SimpleGraph (Fin 2 × Fin s) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ v.2 = Fin.cyclicStepPlus b.val u.2) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ u.2 = Fin.cyclicStepPlus b.val v.2)
  symm := ⟨fun _ _ huv ↦ by
    rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩⟩
  loopless := ⟨fun _ hu ↦ by
    rcases hu with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.bipartiteCirculant`. -/
@[simp, grind =]
theorem bipartiteCirculant_adj (s : ℕ) (b : Fin s) (u v : Fin 2 × Fin s) :
    (bipartiteCirculant s b).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ v.2 = Fin.cyclicStepPlus b.val u.2) ∨
      (u.1 = 1 ∧ v.1 = 0 ∧ u.2 = Fin.cyclicStepPlus b.val v.2) :=
  Iff.rfl

/-- Every `bipartiteCirculant s b` is a spanning subgraph of `completeEquipartiteGraph 2 s`. -/
theorem bipartiteCirculant_le (s : ℕ) (b : Fin s) :
    bipartiteCirculant s b ≤ completeEquipartiteGraph 2 s := by
  intro u v huv
  rw [completeEquipartiteGraph_adj]
  intro hEq
  rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact absurd (h1.symm.trans (hEq.trans h2)) (by decide)
  · exact absurd (h1.symm.trans (hEq.trans h2)) (by decide)

private lemma ncard_neighborSet_bipartiteCirculant (s : ℕ) (b : Fin s) (u : Fin 2 × Fin s) :
    ((bipartiteCirculant s b).neighborSet u).ncard = 1 := by
  rcases u with ⟨i, x⟩
  fin_cases i <;> dsimp
  · have hset : (bipartiteCirculant s b).neighborSet (0, x) =
        {(1, Fin.cyclicStepPlus b.val x)} := by
      ext ⟨j, y⟩
      rw [mem_neighborSet, Set.mem_singleton_iff]
      simp only [bipartiteCirculant, Prod.ext_iff]
      constructor
      · rintro (⟨_, hj, hy⟩ | ⟨h01, _⟩)
        · exact ⟨hj, hy⟩
        · exact absurd h01 (by decide)
      · rintro ⟨hj, hy⟩
        exact Or.inl ⟨trivial, hj, hy⟩
    rw [hset, Set.ncard_singleton]
  · have hset : (bipartiteCirculant s b).neighborSet (1, x) =
        {(0, Fin.cyclicStepMinus b.val x)} := by
      ext ⟨j, y⟩
      rw [mem_neighborSet, Set.mem_singleton_iff]
      simp only [bipartiteCirculant, Prod.ext_iff]
      constructor
      · rintro (⟨h10, _⟩ | ⟨_, hj, hx⟩)
        · exact absurd h10 (by decide)
        · exact ⟨hj, (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp hx.symm).symm⟩
      · rintro ⟨hj, hy⟩
        exact Or.inr ⟨trivial, hj, (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hy.symm).symm⟩
    rw [hset, Set.ncard_singleton]

/-- Every `bipartiteCirculant s b` is `1`-regular. -/
theorem isRegularOfDegree_bipartiteCirculant (s : ℕ) (b : Fin s)
    [LocallyFinite (bipartiteCirculant s b)] :
    (bipartiteCirculant s b).IsRegularOfDegree 1 :=
  (isRegularOfDegree_iff_forall_ncard_neighborSet _ 1).mpr
    (ncard_neighborSet_bipartiteCirculant s b)

/-- Distinct shifts `b₁ ≠ b₂` give edge-disjoint `bipartiteCirculant` matchings. -/
theorem disjoint_bipartiteCirculant {s : ℕ} {b₁ b₂ : Fin s} (hne : b₁ ≠ b₂) :
    Disjoint (bipartiteCirculant s b₁) (bipartiteCirculant s b₂) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  change (bipartiteCirculant s b₁).Adj u v at h1
  change (bipartiteCirculant s b₂).Adj u v at h2
  rcases h1 with ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hu2⟩ <;>
      rcases h2 with ⟨hu1', hv1', hv2'⟩ | ⟨hu1', hv1', hu2'⟩
  · exact hne (Fin.cyclicStepPlus_inj_right u.2 (hv2.symm.trans hv2'))
  · exact absurd (hu1.symm.trans hu1') (by decide)
  · exact absurd (hu1.symm.trans hu1') (by decide)
  · exact hne (Fin.cyclicStepPlus_inj_right v.2 (hu2.symm.trans hu2'))

/-- Atomic `1`-regular half-step matching of `completeEquipartiteGraph j s` for even `j ≥ 2`,
matching part `i` with its antipodal part in `PaperLib.Fin.cyclicPair (j / 2) i` via cyclic shift
`b`. -/
def equipartiteHalfMatching (j s : ℕ) (b : Fin s) : SimpleGraph (Fin j × Fin s) where
  Adj u v := (Even j ∧ 2 ≤ j) ∧ v.1 ∈ Fin.cyclicPair (j / 2) u.1 ∧
    if u.1 < v.1 then v.2 = Fin.cyclicStepPlus b.val u.2
    else u.2 = Fin.cyclicStepPlus b.val v.2
  symm := ⟨fun u v huv ↦ by
    rcases huv with ⟨⟨hj, hj2⟩, hv1, hv2⟩
    refine ⟨⟨hj, hj2⟩, Fin.mem_cyclicPair_comm.mp hv1, ?_⟩
    have hj0 : 0 < j / 2 := by omega
    have hjj : j / 2 < j := by omega
    have hne : u.1 ≠ v.1 := fun h ↦
      Fin.notMem_cyclicPair_self hj0 hjj u.1 (h ▸ hv1)
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have hnot : ¬ (v.1 < u.1) := not_lt.mpr (le_of_lt hlt)
      rw [ite_eq_left hlt] at hv2
      rw [ite_eq_right hnot]
      exact hv2
    · exact absurd heq hne
    · have hnot : ¬ (u.1 < v.1) := not_lt.mpr (le_of_lt hgt)
      rw [ite_eq_right hnot] at hv2
      rw [ite_eq_left hgt]
      exact hv2⟩
  loopless := ⟨fun u hu ↦ by
    have hj2 := hu.1.2
    have hj0 : 0 < j / 2 := by omega
    have hjj : j / 2 < j := by omega
    exact Fin.notMem_cyclicPair_self hj0 hjj u.1 hu.2.1⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.equipartiteHalfMatching`. -/
@[simp, grind =]
theorem equipartiteHalfMatching_adj (j s : ℕ) (b : Fin s) (u v : Fin j × Fin s) :
    (equipartiteHalfMatching j s b).Adj u v ↔
      (Even j ∧ 2 ≤ j) ∧ v.1 ∈ Fin.cyclicPair (j / 2) u.1 ∧
        if u.1 < v.1 then v.2 = Fin.cyclicStepPlus b.val u.2
        else u.2 = Fin.cyclicStepPlus b.val v.2 :=
  Iff.rfl

/-- Every `equipartiteHalfMatching j s b` is a spanning subgraph of
`completeEquipartiteGraph j s`. -/
theorem equipartiteHalfMatching_le (j s : ℕ) (b : Fin s) :
    equipartiteHalfMatching j s b ≤ completeEquipartiteGraph j s := by
  intro u v huv
  rw [completeEquipartiteGraph_adj]
  intro hEq
  have hj2 := huv.1.2
  have hj0 : 0 < j / 2 := by omega
  have hjj : j / 2 < j := by omega
  exact Fin.notMem_cyclicPair_self hj0 hjj u.1 (hEq ▸ huv.2.1)

private lemma ncard_neighborSet_equipartiteHalfMatching {j s : ℕ} (hj : Even j) (hj2 : 2 ≤ j)
    (b : Fin s) (u : Fin j × Fin s) :
    ((equipartiteHalfMatching j s b).neighborSet u).ncard = 1 := by
  rcases u with ⟨i, x⟩
  let i' := Fin.cyclicStepPlus (j / 2) i
  have hi' : i' ∈ Fin.cyclicPair (j / 2) i := Fin.mem_cyclicPair_iff.mpr (Or.inl rfl)
  let y := if i < i' then Fin.cyclicStepPlus b.val x else Fin.cyclicStepMinus b.val x
  have hset : (equipartiteHalfMatching j s b).neighborSet (i, x) = {(i', y)} := by
    ext ⟨i₂, x₂⟩
    rw [mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hi₂, hx₂⟩
      rw [Fin.mem_cyclicPair_iff, ← Fin.cyclicStepPlus_half_eq_cyclicStepMinus_half hj i, or_self]
        at hi₂
      have hi₂' : i₂ = i' := hi₂
      subst hi₂'
      refine Prod.ext rfl ?_
      change x₂ = if i < i' then Fin.cyclicStepPlus b.val x else Fin.cyclicStepMinus b.val x
      by_cases hlt : i < i'
      · rw [ite_eq_left hlt] at hx₂ ⊢
        exact hx₂
      · rw [ite_eq_right hlt] at hx₂ ⊢
        exact (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp hx₂.symm).symm
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨hj, hj2⟩, hi', ?_⟩
      change if i < i' then
          (if i < i' then Fin.cyclicStepPlus b.val x else Fin.cyclicStepMinus b.val x) =
            Fin.cyclicStepPlus b.val x
        else
          x = Fin.cyclicStepPlus b.val
            (if i < i' then Fin.cyclicStepPlus b.val x else Fin.cyclicStepMinus b.val x)
      by_cases hlt : i < i'
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        exact (Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr rfl).symm
  rw [hset, Set.ncard_singleton]

/-- For even `j ≥ 2`, `equipartiteHalfMatching j s b` is `1`-regular. -/
theorem isRegularOfDegree_equipartiteHalfMatching {j s : ℕ} (hj : Even j) (hj2 : 2 ≤ j)
    (b : Fin s) [LocallyFinite (equipartiteHalfMatching j s b)] :
    (equipartiteHalfMatching j s b).IsRegularOfDegree 1 :=
  (isRegularOfDegree_iff_forall_ncard_neighborSet _ 1).mpr
    (ncard_neighborSet_equipartiteHalfMatching hj hj2 b)

/-- Distinct shifts `b₁ ≠ b₂` yield edge-disjoint `equipartiteHalfMatching` graphs. -/
theorem disjoint_equipartiteHalfMatching {j s : ℕ} {b₁ b₂ : Fin s} (hne : b₁ ≠ b₂) :
    Disjoint (equipartiteHalfMatching j s b₁) (equipartiteHalfMatching j s b₂) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  change (equipartiteHalfMatching j s b₁).Adj u v at h1
  change (equipartiteHalfMatching j s b₂).Adj u v at h2
  have hb1 := h1.2.2
  have hb2 := h2.2.2
  by_cases hlt : u.1 < v.1
  · rw [ite_eq_left hlt] at hb1 hb2
    exact hne (Fin.cyclicStepPlus_inj_right u.2 (hb1.symm.trans hb2))
  · rw [ite_eq_right hlt] at hb1 hb2
    exact hne (Fin.cyclicStepPlus_inj_right v.2 (hb1.symm.trans hb2))

/-- For even `j ≥ 2` and `0 < a < j / 2`, `equipartiteCyclicStep j s a b₁` is edge-disjoint from
`equipartiteHalfMatching j s b₂`. -/
theorem disjoint_equipartiteCyclicStep_equipartiteHalfMatching {j s a : ℕ} (hj : Even j)
    (_hj2 : 2 ≤ j) (ha0 : 0 < a) (haj : a < j / 2) (b₁ b₂ : Fin s) :
    Disjoint (equipartiteCyclicStep j s a b₁) (equipartiteHalfMatching j s b₂) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨h1, h2⟩
  change (equipartiteCyclicStep j s a b₁).Adj u v at h1
  change (equipartiteHalfMatching j s b₂).Adj u v at h2
  have hv1 : v.1 ∈ Fin.cyclicPair a u.1 := by
    rcases h1.2 with ⟨hp, _⟩ | ⟨hm, _⟩
    · simp [hp]
    · simp [hm]
  have hv2 := h2.2.1
  rw [Fin.mem_cyclicPair_iff, ← Fin.cyclicStepPlus_half_eq_cyclicStepMinus_half hj u.1, or_self]
    at hv2
  rw [Fin.mem_cyclicPair_iff] at hv1
  obtain ⟨k, rfl⟩ := hj
  have hk_eq : (k + k) / 2 = k := by omega
  rw [hk_eq] at hv2 haj
  rcases hv1 with hp | hm
  · have heq := hp.symm.trans hv2
    rw [Fin.ext_iff, Fin.val_cyclicStepPlus, Fin.val_cyclicStepPlus] at heq
    have hadd : u.1.val + k = (u.1.val + a) + (k - a) := by omega
    rw [hadd] at heq
    exact Fin.mod_ne_add_mod (by omega) (by omega) heq
  · have hap := Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr hm.symm
    rw [hv2, Fin.ext_iff, Fin.val_cyclicStepPlus, Fin.val_cyclicStepPlus, Nat.mod_add_mod] at hap
    have hka : u.1.val + k + a = u.1.val + (k + a) := by omega
    rw [hka] at hap
    have hmod := Fin.mod_ne_add_mod (a := u.1.val) (by omega : 0 < k + a) (by omega : k + a < k + k)
    rw [Nat.mod_eq_of_lt u.1.isLt] at hmod
    exact hmod hap.symm

private lemma val_cyclicStepPlus_one {j : ℕ} (hj : 3 ≤ j) (i : Fin j) :
    (Fin.cyclicStepPlus 1 i).val = if i.val = j - 1 then 0 else i.val + 1 := by
  rw [Fin.val_cyclicStepPlus]
  split_ifs with hi
  · have h : i.val + 1 = j := by omega
    rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma val_cyclicStepMinus_one {j : ℕ} (hj : 3 ≤ j) (i : Fin j) :
    (Fin.cyclicStepMinus 1 i).val = if i.val = 0 then j - 1 else i.val - 1 := by
  rw [Fin.val_cyclicStepMinus]
  have h1 : 1 % j = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with hi
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega)]
  · have hadd : i.val + (j - 1) = (i.val - 1) + j := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def oddMate (j s : ℕ) (v : Fin j × Fin s) : Fin j × Fin s :=
  if v.1.val = 0 then
    if v.2 < Fin.cyclicStepPlus (s / 2) v.2 then (Fin.cyclicStepPlus 1 v.1, v.2)
    else (Fin.cyclicStepMinus 1 v.1, Fin.cyclicStepPlus (s / 2) v.2)
  else if v.1.val = j - 1 then
    if v.2 < Fin.cyclicStepPlus (s / 2) v.2 then
      (Fin.cyclicStepPlus 1 v.1, Fin.cyclicStepPlus (s / 2) v.2)
    else (Fin.cyclicStepMinus 1 v.1, v.2)
  else
    if Even v.1.val ↔ v.2 < Fin.cyclicStepPlus (s / 2) v.2 then
      (Fin.cyclicStepPlus 1 v.1, v.2)
    else (Fin.cyclicStepMinus 1 v.1, v.2)

private lemma oddMate_apply (j s : ℕ) (i : Fin j) (z : Fin s) :
    oddMate j s (i, z) =
      if i.val = 0 then
        if z < Fin.cyclicStepPlus (s / 2) z then (Fin.cyclicStepPlus 1 i, z)
        else (Fin.cyclicStepMinus 1 i, Fin.cyclicStepPlus (s / 2) z)
      else if i.val = j - 1 then
        if z < Fin.cyclicStepPlus (s / 2) z then
          (Fin.cyclicStepPlus 1 i, Fin.cyclicStepPlus (s / 2) z)
        else (Fin.cyclicStepMinus 1 i, z)
      else
        if Even i.val ↔ z < Fin.cyclicStepPlus (s / 2) z then
          (Fin.cyclicStepPlus 1 i, z)
        else (Fin.cyclicStepMinus 1 i, z) :=
  rfl

private lemma oddMate_involutive {j s : ℕ} (hj : Odd j) (hj3 : 3 ≤ j) (hs : Even s)
    (hs2 : 2 ≤ s) (v : Fin j × Fin s) :
    oddMate j s (oddMate j s v) = v := by
  rcases v with ⟨i, z⟩
  let z' := Fin.cyclicStepPlus (s / 2) z
  have hz' : z' ∈ Fin.cyclicPair (s / 2) z := Fin.mem_cyclicPair_iff.mpr (Or.inl rfl)
  have hlt_iff : z < z' ↔ z.val < s / 2 := (Fin.cyclicPair_half_lt_or_gt hs hs2 hz').1
  have hgt_iff : z' < z ↔ s / 2 ≤ z.val := (Fin.cyclicPair_half_lt_or_gt hs hs2 hz').2
  have hz'_half : Fin.cyclicStepPlus (s / 2) z' = z := by
    have h := Fin.cyclicStepPlus_half_eq_cyclicStepMinus_half hs z
    exact Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mpr h.symm
  have hz'_lt : (z' < Fin.cyclicStepPlus (s / 2) z') ↔ ¬ (z < Fin.cyclicStepPlus (s / 2) z) := by
    change (z' < Fin.cyclicStepPlus (s / 2) z') ↔ ¬ (z < z')
    rw [hz'_half]
    omega
  have hp_lt : ∀ a : Fin j, a.val < j - 1 → Fin.cyclicStepMinus 1 (Fin.cyclicStepPlus 1 a) = a := by
    intro a ha
    ext
    have h1 : (Fin.cyclicStepPlus 1 a).val = a.val + 1 := by
      rw [val_cyclicStepPlus_one hj3, ite_eq_right (by omega)]
    rw [val_cyclicStepMinus_one hj3, h1, ite_eq_right (by omega)]
    omega
  have hm_gt : ∀ a : Fin j, 0 < a.val → Fin.cyclicStepPlus 1 (Fin.cyclicStepMinus 1 a) = a := by
    intro a ha
    ext
    have h1 : (Fin.cyclicStepMinus 1 a).val = a.val - 1 := by
      rw [val_cyclicStepMinus_one hj3, ite_eq_right (by omega)]
    rw [val_cyclicStepPlus_one hj3, h1, ite_eq_right (by omega)]
    omega
  nth_rw 2 [oddMate_apply]
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0]
    by_cases hz : z < Fin.cyclicStepPlus (s / 2) z
    · rw [ite_eq_left hz, oddMate_apply]
      have hp1 : (Fin.cyclicStepPlus 1 i).val = 1 := by
        rw [val_cyclicStepPlus_one hj3, ite_eq_right (by omega), hi0]
      have hp_ne0 : (Fin.cyclicStepPlus 1 i).val ≠ 0 := by omega
      have hp_nej : (Fin.cyclicStepPlus 1 i).val ≠ j - 1 := by
        obtain ⟨m, rfl⟩ := hj
        omega
      have hnot_even : ¬ Even (Fin.cyclicStepPlus 1 i).val := by rw [hp1]; decide
      rw [ite_eq_right hp_ne0, ite_eq_right hp_nej, ite_eq_right (by tauto)]
      exact Prod.ext (hp_lt i (by omega)) rfl
    · rw [ite_eq_right hz, oddMate_apply]
      have hm1 : (Fin.cyclicStepMinus 1 i).val = j - 1 := by
        rw [val_cyclicStepMinus_one hj3, ite_eq_left hi0]
      have hm_ne0 : (Fin.cyclicStepMinus 1 i).val ≠ 0 := by omega
      rw [ite_eq_right hm_ne0, ite_eq_left hm1, ite_eq_left (hz'_lt.mpr hz)]
      have hp0 : Fin.cyclicStepPlus 1 (Fin.cyclicStepMinus 1 i) = i := by
        ext
        rw [val_cyclicStepPlus_one hj3, hm1, ite_eq_left rfl, hi0]
      exact Prod.ext hp0 hz'_half
  · rw [ite_eq_right hi0]
    by_cases hij : i.val = j - 1
    · rw [ite_eq_left hij]
      by_cases hz : z < Fin.cyclicStepPlus (s / 2) z
      · rw [ite_eq_left hz, oddMate_apply]
        have hp0 : (Fin.cyclicStepPlus 1 i).val = 0 := by
          rw [val_cyclicStepPlus_one hj3, ite_eq_left hij]
        rw [ite_eq_left hp0, ite_eq_right (by rw [hz'_lt]; exact not_not.mpr hz)]
        have hij' : Fin.cyclicStepMinus 1 (Fin.cyclicStepPlus 1 i) = i := by
          ext
          rw [val_cyclicStepMinus_one hj3, hp0, ite_eq_left rfl, hij]
        exact Prod.ext hij' hz'_half
      · rw [ite_eq_right hz, oddMate_apply]
        have hm1 : (Fin.cyclicStepMinus 1 i).val = j - 2 := by
          rw [val_cyclicStepMinus_one hj3, ite_eq_right hi0, hij]
          omega
        have hm_ne0 : (Fin.cyclicStepMinus 1 i).val ≠ 0 := by omega
        have hm_nej : (Fin.cyclicStepMinus 1 i).val ≠ j - 1 := by omega
        have hnot_even : ¬ Even (Fin.cyclicStepMinus 1 i).val := by
          obtain ⟨m, rfl⟩ := hj
          have hval : (Fin.cyclicStepMinus 1 i).val = 2 * m - 1 := by omega
          rw [hval]
          intro ⟨k, hk⟩
          omega
        rw [ite_eq_right hm_ne0, ite_eq_right hm_nej, ite_eq_left (by tauto)]
        exact Prod.ext (hm_gt i (by omega)) rfl
    · rw [ite_eq_right hij]
      by_cases hev : Even i.val ↔ z < Fin.cyclicStepPlus (s / 2) z
      · rw [ite_eq_left hev, oddMate_apply]
        have hp1 : (Fin.cyclicStepPlus 1 i).val = i.val + 1 := by
          rw [val_cyclicStepPlus_one hj3, ite_eq_right hij]
        have hp_ne0 : (Fin.cyclicStepPlus 1 i).val ≠ 0 := by omega
        rw [ite_eq_right hp_ne0]
        by_cases hpj : (Fin.cyclicStepPlus 1 i).val = j - 1
        · rw [ite_eq_left hpj]
          have hnot_even : ¬ Even i.val := by
            obtain ⟨m, rfl⟩ := hj
            have hval : i.val = 2 * m - 1 := by omega
            rw [hval]
            intro ⟨k, hk⟩
            omega
          have hnot_z : ¬ (z < Fin.cyclicStepPlus (s / 2) z) := by tauto
          rw [ite_eq_right hnot_z]
          exact Prod.ext (hp_lt i (by omega)) rfl
        · rw [ite_eq_right hpj]
          have hev_succ : Even (Fin.cyclicStepPlus 1 i).val ↔ ¬ Even i.val := by
            rw [hp1, Nat.even_add_one]
          rw [ite_eq_right (by tauto)]
          exact Prod.ext (hp_lt i (by omega)) rfl
      · rw [ite_eq_right hev, oddMate_apply]
        have hm1 : (Fin.cyclicStepMinus 1 i).val = i.val - 1 := by
          rw [val_cyclicStepMinus_one hj3, ite_eq_right hi0]
        by_cases hm0 : (Fin.cyclicStepMinus 1 i).val = 0
        · rw [ite_eq_left hm0]
          have hnot_even : ¬ Even i.val := by
            have hval : i.val = 1 := by omega
            rw [hval]
            decide
          have hz : z < Fin.cyclicStepPlus (s / 2) z := by tauto
          rw [ite_eq_left hz]
          exact Prod.ext (hm_gt i (by omega)) rfl
        · rw [ite_eq_right hm0]
          have hm_nej : (Fin.cyclicStepMinus 1 i).val ≠ j - 1 := by omega
          rw [ite_eq_right hm_nej]
          have hev_pred : Even (Fin.cyclicStepMinus 1 i).val ↔ ¬ Even i.val := by
            rw [hm1]
            have hi_eq : i.val = (i.val - 1) + 1 := by omega
            conv_rhs => rw [hi_eq, Nat.even_add_one]
            exact not_not.symm
          rw [ite_eq_left (by tauto)]
          exact Prod.ext (hm_gt i (by omega)) rfl

private lemma oddMate_fst_mem_cyclicPair {j s : ℕ} (v : Fin j × Fin s) :
    (oddMate j s v).1 ∈ Fin.cyclicPair 1 v.1 := by
  dsimp only [oddMate]
  split_ifs <;> simp

/-- Atomic `1`-regular spanning matching of `completeEquipartiteGraph j s` for odd `j ≥ 3`
and even `s ≥ 2`. -/
def equipartiteOddMatching (j s : ℕ) : SimpleGraph (Fin j × Fin s) where
  Adj u v := (Odd j ∧ 3 ≤ j ∧ Even s ∧ 2 ≤ s) ∧
    (if u.1.val = 0 then
      if u.2 < Fin.cyclicStepPlus (s / 2) u.2 then (Fin.cyclicStepPlus 1 u.1, u.2)
      else (Fin.cyclicStepMinus 1 u.1, Fin.cyclicStepPlus (s / 2) u.2)
    else if u.1.val = j - 1 then
      if u.2 < Fin.cyclicStepPlus (s / 2) u.2 then
        (Fin.cyclicStepPlus 1 u.1, Fin.cyclicStepPlus (s / 2) u.2)
      else (Fin.cyclicStepMinus 1 u.1, u.2)
    else
      if Even u.1.val ↔ u.2 < Fin.cyclicStepPlus (s / 2) u.2 then
        (Fin.cyclicStepPlus 1 u.1, u.2)
      else (Fin.cyclicStepMinus 1 u.1, u.2)) = v
  symm := ⟨fun u v huv ↦ by
    change (Odd j ∧ 3 ≤ j ∧ Even s ∧ 2 ≤ s) ∧ oddMate j s u = v at huv
    rcases huv with ⟨⟨hj, hj3, hs, hs2⟩, rfl⟩
    exact ⟨⟨hj, hj3, hs, hs2⟩, oddMate_involutive hj hj3 hs hs2 u⟩⟩
  loopless := ⟨fun u hu ↦ by
    change (Odd j ∧ 3 ≤ j ∧ Even s ∧ 2 ≤ s) ∧ oddMate j s u = u at hu
    rcases hu with ⟨⟨_, hj3, _, _⟩, heq⟩
    have hmem : u.1 ∈ Fin.cyclicPair 1 u.1 := by
      have h := oddMate_fst_mem_cyclicPair (j := j) (s := s) u
      rwa [heq] at h
    exact Fin.notMem_cyclicPair_self Nat.one_pos (by omega) u.1 hmem⟩

private lemma equipartiteOddMatching_adj_iff (j s : ℕ) (u v : Fin j × Fin s) :
    (equipartiteOddMatching j s).Adj u v ↔
      (Odd j ∧ 3 ≤ j ∧ Even s ∧ 2 ≤ s) ∧ oddMate j s u = v :=
  Iff.rfl

/-- Every `equipartiteOddMatching j s` is a spanning subgraph of
`completeEquipartiteGraph j s`. -/
theorem equipartiteOddMatching_le (j s : ℕ) :
    equipartiteOddMatching j s ≤ completeEquipartiteGraph j s := by
  intro u v huv
  rw [completeEquipartiteGraph_adj]
  intro hEq
  rw [equipartiteOddMatching_adj_iff] at huv
  rcases huv with ⟨⟨_, hj3, _, _⟩, rfl⟩
  exact Fin.notMem_cyclicPair_self Nat.one_pos (by omega) u.1
    (hEq ▸ oddMate_fst_mem_cyclicPair (j := j) (s := s) u)

private lemma ncard_neighborSet_equipartiteOddMatching {j s : ℕ} (hj : Odd j) (hj3 : 3 ≤ j)
    (hs : Even s) (hs2 : 2 ≤ s) (u : Fin j × Fin s) :
    ((equipartiteOddMatching j s).neighborSet u).ncard = 1 := by
  have hset : (equipartiteOddMatching j s).neighborSet u = {oddMate j s u} := by
    ext v
    rw [mem_neighborSet, equipartiteOddMatching_adj_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨hj, hj3, hs, hs2⟩, h.symm⟩⟩
  rw [hset, Set.ncard_singleton]

/-- For odd `j ≥ 3` and even `s ≥ 2`, `equipartiteOddMatching j s` is `1`-regular. -/
theorem isRegularOfDegree_equipartiteOddMatching {j s : ℕ} (hj : Odd j) (hj3 : 3 ≤ j)
    (hs : Even s) (hs2 : 2 ≤ s) [LocallyFinite (equipartiteOddMatching j s)] :
    (equipartiteOddMatching j s).IsRegularOfDegree 1 :=
  (isRegularOfDegree_iff_forall_ncard_neighborSet _ 1).mpr
    (ncard_neighborSet_equipartiteOddMatching hj hj3 hs hs2)

/-- For odd `j ≥ 3` and even `s ≥ 2`, `equipartiteOddMatching j s` is contained in the union
of the two `2`-factors `equipartiteCyclicStep j s 1 ⟨0, ...⟩` and
`equipartiteCyclicStep j s 1 ⟨s / 2, ...⟩`. -/
theorem equipartiteOddMatching_le_sup {j s : ℕ} (_hj : Odd j) (hj3 : 3 ≤ j) (hs : Even s)
    (hs2 : 2 ≤ s) :
    equipartiteOddMatching j s ≤
      equipartiteCyclicStep j s 1 ⟨0, by omega⟩ ⊔
        equipartiteCyclicStep j s 1 ⟨s / 2, Nat.div_lt_self (by omega) (by omega)⟩ := by
  intro u v huv
  rw [equipartiteOddMatching_adj_iff] at huv
  rcases huv with ⟨_, rfl⟩
  have h1j : 0 < 1 ∧ 1 < j := ⟨Nat.one_pos, by omega⟩
  have hhalf : Fin.cyclicStepPlus (s / 2) u.2 = Fin.cyclicStepMinus (s / 2) u.2 :=
    Fin.cyclicStepPlus_half_eq_cyclicStepMinus_half hs u.2
  have hzero : Fin.cyclicStepPlus (⟨0, by omega⟩ : Fin s).val u.2 = u.2 := by
    ext
    simp [Nat.mod_eq_of_lt u.2.isLt]
  have hzero_minus : Fin.cyclicStepMinus (⟨0, by omega⟩ : Fin s).val u.2 = u.2 :=
    Fin.cyclicStepPlus_eq_iff_cyclicStepMinus_eq.mp hzero
  change (equipartiteCyclicStep j s 1 ⟨0, by omega⟩).Adj u (oddMate j s u) ∨
    (equipartiteCyclicStep j s 1 ⟨s / 2, _⟩).Adj u (oddMate j s u)
  dsimp only [oddMate]
  split_ifs
  · exact Or.inl ⟨h1j, Or.inl ⟨rfl, hzero.symm⟩⟩
  · exact Or.inr ⟨h1j, Or.inr ⟨rfl, hhalf⟩⟩
  · exact Or.inr ⟨h1j, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨h1j, Or.inr ⟨rfl, hzero_minus.symm⟩⟩
  · exact Or.inl ⟨h1j, Or.inl ⟨rfl, hzero.symm⟩⟩
  · exact Or.inl ⟨h1j, Or.inr ⟨rfl, hzero_minus.symm⟩⟩

end AtomicFactors

section MainTheorems

attribute [local instance] neighborSetFintypeOfFinite

private theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_deg
    {j s d : ℕ} (hd : Even d) (hds : d ≤ 2 * ((j - 1) / 2 * s)) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  let pool : Finset (ℕ × Fin s) := Finset.Icc 1 ((j - 1) / 2) ×ˢ Finset.univ
  have hcard_pool : pool.card = (j - 1) / 2 * s := by
    simp [pool]
  have hk_le : d / 2 ≤ pool.card := by
    rw [hcard_pool]
    omega
  obtain ⟨Q, hQpool, hQcard⟩ := Finset.exists_subset_card_eq hk_le
  let F : ℕ × Fin s → SimpleGraph (Fin j × Fin s) :=
    fun p ↦ equipartiteCyclicStep j s p.1 p.2
  refine ⟨Q.sup F, Finset.sup_le fun p _ ↦ equipartiteCyclicStep_le j s p.1 p.2, ?_⟩
  rw [isRegularOfDegree_iff_forall_ncard_neighborSet]
  have hreg : ∀ p ∈ Q, ∀ v : Fin j × Fin s, ((F p).neighborSet v).ncard = 2 := by
    intro p hp
    have hp' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQpool hp)).1
    exact ncard_neighborSet_equipartiteCyclicStep hp'.1 (by omega) p.2
  have hdisj : ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, p₁ ≠ p₂ → Disjoint (F p₁) (F p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQpool hp₁)).1
    have hp₂' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQpool hp₂)).1
    exact disjoint_equipartiteCyclicStep hp₁'.1 (by omega) hp₂'.1 (by omega) hne
  intro v
  rw [ncard_neighborSet_finsetSup Q F 2 hreg hdisj v, hQcard]
  obtain ⟨m, rfl⟩ := hd
  omega

/-- For odd `j` and odd `s`, `completeEquipartiteGraph j s` contains a `d`-regular spanning
subgraph for every even `d ≤ (j - 1) * s`. -/
theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even
    {j s d : ℕ} (hd : Even d) (hj : Odd j) (_hs : Odd s) (hds : d ≤ (j - 1) * s) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  obtain ⟨m, rfl⟩ := hj
  have hbound : d ≤ 2 * ((2 * m + 1 - 1) / 2 * s) := by
    have h1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hdiv]
    rw [h1, mul_assoc] at hds
    exact hds
  exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_deg hd hbound

private theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_two
    {s d : ℕ} (hds : d ≤ (2 - 1) * s) :
    ∃ H : SimpleGraph (Fin 2 × Fin s),
      H ≤ completeEquipartiteGraph 2 s ∧ H.IsRegularOfDegree d := by
  have hk_le : d ≤ (Finset.univ : Finset (Fin s)).card := by
    simpa using hds
  obtain ⟨Q, _, hQcard⟩ := Finset.exists_subset_card_eq hk_le
  refine ⟨Q.sup (bipartiteCirculant s),
    Finset.sup_le fun b _ ↦ bipartiteCirculant_le s b, ?_⟩
  rw [isRegularOfDegree_iff_forall_ncard_neighborSet]
  have hreg : ∀ b ∈ Q, ∀ v : Fin 2 × Fin s,
      ((bipartiteCirculant s b).neighborSet v).ncard = 1 :=
    fun b _ ↦ ncard_neighborSet_bipartiteCirculant s b
  have hdisj : ∀ b₁ ∈ Q, ∀ b₂ ∈ Q, b₁ ≠ b₂ →
      Disjoint (bipartiteCirculant s b₁) (bipartiteCirculant s b₂) :=
    fun _ _ _ _ hne ↦ disjoint_bipartiteCirculant hne
  intro v
  rw [ncard_neighborSet_finsetSup Q (bipartiteCirculant s) 1 hreg hdisj v, hQcard, mul_one]

private theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_j
    {j s d : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hs1 : 1 ≤ s) (hds : d ≤ (j - 1) * s) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  let pool₂ : Finset (ℕ × Fin s) := Finset.Icc 1 (j / 2 - 1) ×ˢ Finset.univ
  let pool₁ : Finset (Fin s) := Finset.univ
  have hcard₂ : pool₂.card = (j / 2 - 1) * s := by simp [pool₂]
  have hcard₁ : pool₁.card = s := by simp [pool₁]
  obtain ⟨k, rfl⟩ := hj
  have hk_pos : 1 ≤ k := by omega
  have htotal : 2 * pool₂.card + pool₁.card = (k + k - 1) * s := by
    rw [hcard₂, hcard₁]
    have hdiv : (k + k) / 2 - 1 = k - 1 := by omega
    have hk2 : k + k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hdiv, hk2, add_mul, one_mul, mul_assoc]
  rw [← htotal] at hds
  let q := min (d / 2) pool₂.card
  let r := d - 2 * q
  have hq_le : q ≤ pool₂.card := min_le_right _ _
  have hr_le : r ≤ pool₁.card := by
    rcases le_total (d / 2) pool₂.card with hle | hge
    · have hq_eq : q = d / 2 := min_eq_left hle
      omega
    · have hq_eq : q = pool₂.card := min_eq_right hge
      omega
  have hqr_eq : q * 2 + r * 1 = d := by
    have hq_le' : q ≤ d / 2 := min_le_left _ _
    omega
  obtain ⟨Q₂, hQ₂, hQ₂card⟩ := Finset.exists_subset_card_eq hq_le
  obtain ⟨Q₁, _, hQ₁card⟩ := Finset.exists_subset_card_eq hr_le
  let F₂ : ℕ × Fin s → SimpleGraph (Fin (k + k) × Fin s) :=
    fun p ↦ equipartiteCyclicStep (k + k) s p.1 p.2
  let F₁ : Fin s → SimpleGraph (Fin (k + k) × Fin s) :=
    equipartiteHalfMatching (k + k) s
  refine ⟨Q₂.sup F₂ ⊔ Q₁.sup F₁,
    sup_le (Finset.sup_le fun p _ ↦ equipartiteCyclicStep_le (k + k) s p.1 p.2)
      (Finset.sup_le fun b _ ↦ equipartiteHalfMatching_le (k + k) s b), ?_⟩
  rw [isRegularOfDegree_iff_forall_ncard_neighborSet]
  have hreg₂ : ∀ p ∈ Q₂, ∀ v : Fin (k + k) × Fin s, ((F₂ p).neighborSet v).ncard = 2 := by
    intro p hp
    have hp' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQ₂ hp)).1
    exact ncard_neighborSet_equipartiteCyclicStep hp'.1 (by omega) p.2
  have hdisj₂ : ∀ p₁ ∈ Q₂, ∀ p₂ ∈ Q₂, p₁ ≠ p₂ → Disjoint (F₂ p₁) (F₂ p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQ₂ hp₁)).1
    have hp₂' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQ₂ hp₂)).1
    exact disjoint_equipartiteCyclicStep hp₁'.1 (by omega) hp₂'.1 (by omega) hne
  have hreg₁ : ∀ b ∈ Q₁, ∀ v : Fin (k + k) × Fin s, ((F₁ b).neighborSet v).ncard = 1 :=
    fun b _ ↦ ncard_neighborSet_equipartiteHalfMatching ⟨k, rfl⟩ hj2 b
  have hdisj₁ : ∀ b₁ ∈ Q₁, ∀ b₂ ∈ Q₁, b₁ ≠ b₂ → Disjoint (F₁ b₁) (F₁ b₂) :=
    fun _ _ _ _ hne ↦ disjoint_equipartiteHalfMatching hne
  have hdisj₂₁ : Disjoint (Q₂.sup F₂) (Q₁.sup F₁) := by
    refine disjoint_finsetSup Q₂ F₂ (Q₁.sup F₁) fun p hp ↦ ?_
    refine (disjoint_finsetSup Q₁ F₁ (F₂ p) fun b _ ↦ ?_).symm
    have hp' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQ₂ hp)).1
    exact (disjoint_equipartiteCyclicStep_equipartiteHalfMatching ⟨k, rfl⟩ hj2
      hp'.1 (by omega) p.2 b).symm
  intro v
  rw [ncard_neighborSet_sup_of_disjoint hdisj₂₁ v,
    ncard_neighborSet_finsetSup Q₂ F₂ 2 hreg₂ hdisj₂ v,
    ncard_neighborSet_finsetSup Q₁ F₁ 1 hreg₁ hdisj₁ v,
    hQ₂card, hQ₁card, hqr_eq]

private theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_of_odd_j_even_s
    {j s d : ℕ} (hj : Odd j) (hj3 : 3 ≤ j) (hs : Even s) (hs2 : 2 ≤ s)
    (hds : d ≤ (j - 1) * s) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  have hj_half : 2 * ((j - 1) / 2) < j := by
    obtain ⟨m, rfl⟩ := hj
    omega
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨m, rfl⟩ := hj
    have hbound : d ≤ 2 * ((2 * m + 1 - 1) / 2 * s) := by
      have h1 : 2 * m + 1 - 1 = 2 * m := by omega
      have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hdiv]
      rw [h1, mul_assoc] at hds
      exact hds
    exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_deg hd hbound
  · rcases eq_or_ne d 1 with rfl | hd1
    · exact ⟨equipartiteOddMatching j s, equipartiteOddMatching_le j s,
        isRegularOfDegree_equipartiteOddMatching hj hj3 hs hs2⟩
    · have hd3 : 3 ≤ d := by
        obtain ⟨k, rfl⟩ := hd
        omega
      let b0 : Fin s := ⟨0, by omega⟩
      let bHalf : Fin s := ⟨s / 2, Nat.div_lt_self (by omega) (by omega)⟩
      have hbHalf_ne : b0 ≠ bHalf := by
        intro h
        have hval := congrArg Fin.val h
        change 0 = s / 2 at hval
        omega
      let G4 : SimpleGraph (Fin j × Fin s) :=
        equipartiteCyclicStep j s 1 b0 ⊔ equipartiteCyclicStep j s 1 bHalf
      let G3 : SimpleGraph (Fin j × Fin s) := G4 \ equipartiteOddMatching j s
      have hG4_le : G4 ≤ completeEquipartiteGraph j s :=
        sup_le (equipartiteCyclicStep_le j s 1 b0) (equipartiteCyclicStep_le j s 1 bHalf)
      have hG3_le : G3 ≤ completeEquipartiteGraph j s := sdiff_le.trans hG4_le
      have hdisj4 : Disjoint (equipartiteCyclicStep j s 1 b0)
          (equipartiteCyclicStep j s 1 bHalf) :=
        disjoint_equipartiteCyclicStep Nat.one_pos (by omega) Nat.one_pos (by omega)
          (fun h ↦ hbHalf_ne (congrArg Prod.snd h))
      have hncard3 : ∀ v : Fin j × Fin s, (G3.neighborSet v).ncard = 3 := by
        intro v
        rw [ncard_neighborSet_sdiff_of_le (equipartiteOddMatching_le_sup hj hj3 hs hs2) v,
          ncard_neighborSet_sup_of_disjoint hdisj4 v,
          ncard_neighborSet_equipartiteCyclicStep Nat.one_pos (by omega) b0 v,
          ncard_neighborSet_equipartiteCyclicStep Nat.one_pos (by omega) bHalf v,
          ncard_neighborSet_equipartiteOddMatching hj hj3 hs hs2 v]
      let basePool : Finset (ℕ × Fin s) := Finset.Icc 1 ((j - 1) / 2) ×ˢ Finset.univ
      let pool : Finset (ℕ × Fin s) := (basePool.erase (1, b0)).erase (1, bHalf)
      have hmem10 : (1, b0) ∈ basePool :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_univ _⟩
      have hmem1h : (1, bHalf) ∈ basePool.erase (1, b0) :=
        Finset.mem_erase.mpr ⟨fun h ↦ hbHalf_ne (congrArg Prod.snd h).symm,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_univ _⟩⟩
      have hIcc_card : (Finset.Icc 1 ((j - 1) / 2)).card = (j - 1) / 2 := by
        rw [Nat.card_Icc]
        omega
      have hcard_pool : pool.card = (j - 1) / 2 * s - 2 := by
        rw [Finset.card_erase_of_mem hmem1h, Finset.card_erase_of_mem hmem10]
        simp only [basePool, Finset.card_product, hIcc_card, Finset.card_univ, Fintype.card_fin]
        omega
      have hmax_even : Even ((j - 1) * s) := hs.mul_left (j - 1)
      have hds_lt : d ≤ (j - 1) * s - 1 := by
        rcases eq_or_lt_of_le hds with heq | hlt
        · exfalso
          rw [heq] at hd
          exact (Nat.not_even_iff_odd.mpr hd) hmax_even
        · omega
      have hk_le : (d - 3) / 2 ≤ pool.card := by
        rw [hcard_pool]
        obtain ⟨m, rfl⟩ := hj
        have h1 : 2 * m + 1 - 1 = 2 * m := by omega
        have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
        rw [hdiv]
        rw [h1, mul_assoc] at hds_lt
        omega
      obtain ⟨Q, hQpool, hQcard⟩ := Finset.exists_subset_card_eq hk_le
      let F : ℕ × Fin s → SimpleGraph (Fin j × Fin s) :=
        fun p ↦ equipartiteCyclicStep j s p.1 p.2
      have hQbase : ∀ p ∈ Q, p ∈ basePool ∧ p ≠ (1, b0) ∧ p ≠ (1, bHalf) := by
        intro p hp
        have h1 := Finset.mem_erase.mp (hQpool hp)
        have h2 := Finset.mem_erase.mp h1.2
        exact ⟨h2.2, h2.1, h1.1⟩
      refine ⟨G3 ⊔ Q.sup F,
        sup_le hG3_le (Finset.sup_le fun p _ ↦ equipartiteCyclicStep_le j s p.1 p.2), ?_⟩
      rw [isRegularOfDegree_iff_forall_ncard_neighborSet]
      have hregQ : ∀ p ∈ Q, ∀ v : Fin j × Fin s, ((F p).neighborSet v).ncard = 2 := by
        intro p hp
        have hp' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQbase p hp).1).1
        exact ncard_neighborSet_equipartiteCyclicStep hp'.1 (by omega) p.2
      have hdisjQ : ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, p₁ ≠ p₂ → Disjoint (F p₁) (F p₂) := by
        intro p₁ hp₁ p₂ hp₂ hne
        have hp₁' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQbase p₁ hp₁).1).1
        have hp₂' := Finset.mem_Icc.mp (Finset.mem_product.mp (hQbase p₂ hp₂).1).1
        exact disjoint_equipartiteCyclicStep hp₁'.1 (by omega) hp₂'.1 (by omega) hne
      have hdisj3Q : Disjoint G3 (Q.sup F) := by
        refine (disjoint_finsetSup Q F G3 fun p hp ↦ ?_).symm
        obtain ⟨hp_base, hp10, hp1h⟩ := hQbase p hp
        have hp' := Finset.mem_Icc.mp (Finset.mem_product.mp hp_base).1
        have hd10 := disjoint_equipartiteCyclicStep hp'.1 (by omega : 2 * p.1 < j)
          Nat.one_pos (by omega : 2 * 1 < j) hp10
        have hd1h := disjoint_equipartiteCyclicStep hp'.1 (by omega : 2 * p.1 < j)
          Nat.one_pos (by omega : 2 * 1 < j) hp1h
        exact Disjoint.mono_right sdiff_le (disjoint_sup_right.mpr ⟨hd10, hd1h⟩)
      intro v
      rw [ncard_neighborSet_sup_of_disjoint hdisj3Q v, hncard3 v,
        ncard_neighborSet_finsetSup Q F 2 hregQ hdisjQ v, hQcard]
      obtain ⟨t, ht⟩ := hd
      omega

/-- When `j` or `s` is even, `completeEquipartiteGraph j s` contains a `d`-regular spanning
subgraph for every `d ≤ (j - 1) * s`. -/
theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts
    {j s d : ℕ} (hjs : Even j ∨ Even s) (hds : d ≤ (j - 1) * s) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨⊥, bot_le, (isRegularOfDegree_iff_forall_ncard_neighborSet _ 0).mpr (fun _ ↦ by simp)⟩
  · have hpos : 0 < (j - 1) * s := by omega
    obtain ⟨hj1, hs1⟩ := CanonicallyOrderedAdd.mul_pos.mp hpos
    have hj2 : 2 ≤ j := by omega
    rcases hjs with hj | hs
    · rcases eq_or_ne j 2 with rfl | hj_ne2
      · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_two hds
      · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_j hj hj2 hs1 hds
    · have hs2 : 2 ≤ s := by
        obtain ⟨k, rfl⟩ := hs
        omega
      rcases Nat.even_or_odd j with hj | hj
      · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_j hj hj2 hs1 hds
      · have hj3 : 3 ≤ j := by
          obtain ⟨m, rfl⟩ := hj
          omega
        exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_odd_j_even_s
          hj hj3 hs hs2 hds

/-- `completeEquipartiteGraph j s` contains a `d`-regular spanning subgraph whenever
`Even (j * s * d)` and `d ≤ (j - 1) * s`. -/
theorem exists_isRegularOfDegree_le_completeEquipartiteGraph
    {j s d : ℕ} (hjsd : Even (j * s * d)) (hds : d ≤ (j - 1) * s) :
    ∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d := by
  rw [Nat.even_mul, Nat.even_mul] at hjsd
  rcases hjsd with hjs | hd
  · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts hjs hds
  · rcases Nat.even_or_odd j with hj | hj
    · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts (Or.inl hj) hds
    · rcases Nat.even_or_odd s with hs | hs
      · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts (Or.inr hs) hds
      · exact exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even hd hj hs hds

/-- For `1 ≤ j` and `1 ≤ s`, `completeEquipartiteGraph j s` contains a `d`-regular spanning
subgraph if and only if `d ≤ (j - 1) * s` and `Even (j * s * d)`. -/
theorem exists_isRegularOfDegree_le_completeEquipartiteGraph_iff
    {j s d : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) :
    (∃ H : SimpleGraph (Fin j × Fin s),
      H ≤ completeEquipartiteGraph j s ∧ H.IsRegularOfDegree d) ↔
    d ≤ (j - 1) * s ∧ Even (j * s * d) := by
  refine ⟨?_, fun ⟨hds, hjsd⟩ ↦ exists_isRegularOfDegree_le_completeEquipartiteGraph hjsd hds⟩
  rintro ⟨H, hle, hreg⟩
  have hds : d ≤ (j - 1) * s := by
    let v₀ : Fin j × Fin s := (⟨0, hj⟩, ⟨0, hs⟩)
    have hv₀ : (H.neighborSet v₀).ncard = d := by
      rw [ncard_neighborSet]
      exact hreg v₀
    have hle_ncard : (H.neighborSet v₀).ncard ≤
        ((completeEquipartiteGraph j s).neighborSet v₀).ncard :=
      Set.ncard_le_ncard (neighborSet_mono hle v₀) (Set.toFinite _)
    have hceq : ((completeEquipartiteGraph j s).neighborSet v₀).ncard = (j - 1) * s := by
      have hdeg := degree_completeEquipartiteGraph v₀
      rwa [← ncard_neighborSet] at hdeg
    omega
  classical
  have hsum := sum_degrees_eq_twice_card_edges H
  simp_rw [← ncard_neighborSet] at hsum
  have hcard : ∑ v : Fin j × Fin s, (H.neighborSet v).ncard = j * s * d := by
    have hconst : ∑ _ : Fin j × Fin s, d = j * s * d := by
      simp [mul_assoc]
    rw [← hconst]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ncard_neighborSet]
    exact hreg v
  rw [hcard] at hsum
  exact ⟨hds, even_iff_two_dvd.mpr ⟨H.edgeFinset.card, hsum⟩⟩

/-- Non-vacuity witness: `completeEquipartiteGraph 3 2` contains a `3`-regular spanning
subgraph. -/
theorem exists_isRegularOfDegree_completeEquipartiteGraph_three_two :
    ∃ H : SimpleGraph (Fin 3 × Fin 2),
      H ≤ completeEquipartiteGraph 3 2 ∧ H.IsRegularOfDegree 3 :=
  exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even_parts
    (Or.inr even_two) (by decide)

/-- Non-vacuity witness: `completeEquipartiteGraph 3 3` contains a `4`-regular spanning
subgraph. -/
theorem exists_isRegularOfDegree_completeEquipartiteGraph_three_three :
    ∃ H : SimpleGraph (Fin 3 × Fin 3),
      H ≤ completeEquipartiteGraph 3 3 ∧ H.IsRegularOfDegree 4 :=
  exists_isRegularOfDegree_le_completeEquipartiteGraph_of_even
    (by decide) (by decide) (by decide) (by decide)

/-- Sharpness witness: `completeEquipartiteGraph 3 3` admits no `3`-regular spanning subgraph,
showing the parity hypothesis `Even (j * s * d)` is necessary. -/
theorem not_exists_isRegularOfDegree_completeEquipartiteGraph_three_three_odd :
    ¬ ∃ H : SimpleGraph (Fin 3 × Fin 3),
      H ≤ completeEquipartiteGraph 3 3 ∧ H.IsRegularOfDegree 3 := by
  rw [exists_isRegularOfDegree_le_completeEquipartiteGraph_iff (by decide) (by decide)]
  decide

/-- Sharpness witness: `completeEquipartiteGraph 2 3` admits no `4`-regular spanning subgraph,
showing the degree bound `d ≤ (j - 1) * s` is necessary. -/
theorem not_exists_isRegularOfDegree_completeEquipartiteGraph_two_three_gt :
    ¬ ∃ H : SimpleGraph (Fin 2 × Fin 3),
      H ≤ completeEquipartiteGraph 2 3 ∧ H.IsRegularOfDegree 4 := by
  rw [exists_isRegularOfDegree_le_completeEquipartiteGraph_iff (by decide) (by decide)]
  decide

end MainTheorems

end PaperLib.SimpleGraph
