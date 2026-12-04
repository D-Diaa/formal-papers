module

public import PaperLib.Combinatorics.Enumerative.PatriciaTree.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Combinatorial Height Bounds and Self-Bounding Inequalities for PATRICIA Trees

This module develops the extremal, monotonicity, shift-invariance, prefix-slice, chain lower-bound,
and leave-one-out self-bounding theory of `PaperLib.PatriciaTree.patriciaHeight` on finite sets
`S : Finset (ℕ → Fin 2)` under standard Lean axioms.

## Main definitions

* `PaperLib.PatriciaTree.prependWord`: prepending a finite binary word `w : List (Fin 2)` to an
  infinite binary sequence `x : ℕ → Fin 2`.
* `PaperLib.PatriciaTree.firstOneIndex`: index of the first `1` in `x : ℕ → Fin 2` (or `0` when
  `x` is identically zero).

## Main results

* `PaperLib.PatriciaTree.patriciaHeight_empty`, `PaperLib.PatriciaTree.patriciaHeight_singleton`,
  `PaperLib.PatriciaTree.patriciaHeight_le_card_sub_one`,
  `PaperLib.PatriciaTree.patriciaHeight_mono`: trivial, cardinality, and subset-monotonicity bounds.
* `PaperLib.PatriciaTree.prependWord_nil`, `PaperLib.PatriciaTree.prependWord_injective`,
  `PaperLib.PatriciaTree.lcp_prependWord`,
  `PaperLib.PatriciaTree.patriciaHeight_image_prependWord`: invariance of `patriciaHeight` under
  prepending a common finite prefix word `w : List (Fin 2)`.
* `PaperLib.PatriciaTree.patriciaHeight_le_add_of_prefix_card_le`,
  `PaperLib.PatriciaTree.patriciaHeight_le_add_of_prefix_card_le'`: upper bound
  `patriciaHeight S ≤ k + (M - 1)` when every length-`k` prefix fiber has cardinality at most `M`.
* `PaperLib.PatriciaTree.card_image_firstOneIndex_sub_one_le_patriciaHeight`: lower bound from
  distinct first-`1` indices.
* `PaperLib.PatriciaTree.patriciaHeight_insert_le_add_one`,
  `PaperLib.PatriciaTree.patriciaHeight_sub_erase_le_one`,
  `PaperLib.PatriciaTree.patriciaHeight_le_erase_add_one`,
  `PaperLib.PatriciaTree.sum_patriciaHeight_sub_erase_le`: marginal `≤ 1` and self-bounding
  leave-one-out sum inequality.
* `PaperLib.PatriciaTree.ex_figure_one_patriciaHeight`: concrete 6-string witness with
  `patriciaHeight = 3`.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  doi:10.1017/cbo9780511801655.
* S. Boucheron, G. Lugosi, and P. Massart, "A sharp concentration inequality with applications",
  *Random Structures & Algorithms* (2000),
  doi:10.1002/(sici)1098-2418(200005)16:3<277::aid-rsa4>3.0.co;2-1.
* L. Devroye, "A note on the probabilistic analysis of patricia trees",
  *Random Structures & Algorithms* (1992), doi:10.1002/rsa.3240030209.
* L. Devroye, "Laws of large numbers and tail inequalities for random tries and PATRICIA trees",
  *Journal of Computational and Applied Mathematics* (2002), doi:10.1016/s0377-0427(01)00458-7.
-/

public section

namespace PaperLib.PatriciaTree

section BasicBounds

/-- The PATRICIA height of the empty set is `0`. -/
@[simp]
theorem patriciaHeight_empty : patriciaHeight ∅ = 0 := by
  rw [patriciaHeight_eq_sup, Finset.sup_empty]
  rfl

/-- The PATRICIA height of a singleton set is `0`. -/
@[simp]
theorem patriciaHeight_singleton (x : ℕ → Fin 2) : patriciaHeight {x} = 0 := by
  classical
  rw [patriciaHeight_eq_sup, Finset.sup_singleton, branchingPrefixes_def, Finset.erase_singleton]
  simp

/-- The PATRICIA height of `S` is at most `S.card - 1`. -/
theorem patriciaHeight_le_card_sub_one (S : Finset (ℕ → Fin 2)) :
    patriciaHeight S ≤ S.card - 1 := by
  by_cases hS : S.Nonempty
  · rw [patriciaHeight_of_nonempty hS]
    calc (ofFinset S hS).height ≤ (ofFinset S hS).numLeaves - 1 :=
        height_le_numLeaves_sub_one _
      _ = S.card - 1 := by rw [numLeaves_ofFinset S hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, patriciaHeight_empty]
    simp

/-- `patriciaHeight` is monotone with respect to set inclusion. -/
theorem patriciaHeight_mono {U S : Finset (ℕ → Fin 2)} (hUS : U ⊆ S) :
    patriciaHeight U ≤ patriciaHeight S := by
  classical
  rw [patriciaHeight_eq_sup, patriciaHeight_eq_sup]
  refine Finset.sup_le fun x hxU ↦ ?_
  have hsub : branchingPrefixes U x ⊆ branchingPrefixes S x := by
    rw [branchingPrefixes_def, branchingPrefixes_def]
    exact Finset.image_subset_image (Finset.erase_subset_erase x hUS)
  exact (Finset.card_le_card hsub).trans
    (Finset.le_sup (f := fun z ↦ (branchingPrefixes S z).card) (hUS hxU))

end BasicBounds

section PrependWord

/-- Prepend a finite binary word `w : List (Fin 2)` to an infinite sequence `x : ℕ → Fin 2`. -/
def prependWord (w : List (Fin 2)) (x : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun i ↦ if h : i < w.length then w[i] else x (i - w.length)

/-- Defining equation for `prependWord`. -/
theorem prependWord_def (w : List (Fin 2)) (x : ℕ → Fin 2) :
    prependWord w x = fun i ↦ if h : i < w.length then w[i] else x (i - w.length) := by
  unfold prependWord
  rfl

/-- Coordinate evaluation of `prependWord w x` below `w.length`. -/
@[simp, grind =]
theorem prependWord_apply_lt {w : List (Fin 2)} (x : ℕ → Fin 2) {i : ℕ}
    (hi : i < w.length) : prependWord w x i = w[i] := by
  rw [prependWord_def]
  dsimp only
  split_ifs
  rfl

/-- Coordinate evaluation of `prependWord w x` at or above `w.length`. -/
theorem prependWord_apply_ge {w : List (Fin 2)} (x : ℕ → Fin 2) {i : ℕ}
    (hi : w.length ≤ i) : prependWord w x i = x (i - w.length) := by
  rw [prependWord_def]
  dsimp only
  split_ifs with h
  · exact absurd hi (Nat.not_le_of_gt h)
  · rfl

/-- Shifted coordinate evaluation of `prependWord w x`. -/
@[simp, grind =]
theorem prependWord_apply_add (w : List (Fin 2)) (x : ℕ → Fin 2) (j : ℕ) :
    prependWord w x (w.length + j) = x j := by
  rw [prependWord_apply_ge x (Nat.le_add_right _ _)]
  simp

/-- Prepending the empty word `[]` is the identity on `ℕ → Fin 2`. -/
@[simp]
theorem prependWord_nil (x : ℕ → Fin 2) : prependWord [] x = x := by
  funext i
  simpa using prependWord_apply_add [] x i

/-- Prepending a fixed word `w` is injective. -/
theorem prependWord_injective (w : List (Fin 2)) : Function.Injective (prependWord w) := by
  intro x y h
  funext j
  have h' := congrFun h (w.length + j)
  simpa using h'

/-- Equality characterization for `prependWord w`. -/
@[simp]
theorem prependWord_inj {w : List (Fin 2)} {x y : ℕ → Fin 2} :
    prependWord w x = prependWord w y ↔ x = y :=
  (prependWord_injective w).eq_iff

/-- Prepending `w` shifts `lcp` between distinct sequences by `w.length`. -/
@[simp]
theorem lcp_prependWord (w : List (Fin 2)) {x y : ℕ → Fin 2} (hxy : x ≠ y) :
    lcp (prependWord w x) (prependWord w y) = w.length + lcp x y := by
  have hne : prependWord w x ≠ prependWord w y := (prependWord_injective w).ne hxy
  rw [lcp_eq_iff hne]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_cases hjw : j < w.length
    · rw [prependWord_apply_lt x hjw, prependWord_apply_lt y hjw]
    · have hle : w.length ≤ j := Nat.le_of_not_lt hjw
      rw [prependWord_apply_ge x hle, prependWord_apply_ge y hle]
      exact eq_of_lt_lcp (by omega)
  · simp [apply_lcp_ne hxy]

/-- Prepending a common word `w` to every sequence in `S` preserves `patriciaHeight`. -/
theorem patriciaHeight_image_prependWord [DecidableEq (ℕ → Fin 2)] (w : List (Fin 2))
    (S : Finset (ℕ → Fin 2)) :
    patriciaHeight (S.image (prependWord w)) = patriciaHeight S := by
  rw [patriciaHeight_eq_sup, patriciaHeight_eq_sup, Finset.sup_image]
  refine Finset.sup_congr rfl fun x _hx ↦ ?_
  have himg : branchingPrefixes (S.image (prependWord w)) (prependWord w x) =
      (branchingPrefixes S x).image (w.length + ·) := by
    ext k
    simp only [branchingPrefixes_def, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨z, ⟨hzne, y, hyS, rfl⟩, rfl⟩
      have hyx : y ≠ x := fun h ↦ hzne (congrArg (prependWord w) h)
      refine ⟨lcp x y, ⟨y, ⟨hyx, hyS⟩, rfl⟩, ?_⟩
      exact (lcp_prependWord w hyx.symm).symm
    · rintro ⟨m, ⟨y, ⟨hyx, hyS⟩, rfl⟩, rfl⟩
      refine ⟨prependWord w y, ⟨(prependWord_injective w).ne hyx, y, hyS, rfl⟩, ?_⟩
      exact lcp_prependWord w hyx.symm
  change (branchingPrefixes (S.image (prependWord w)) (prependWord w x)).card =
    (branchingPrefixes S x).card
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]

end PrependWord

section PrefixSliceAndFirstOne

/-- If every length-`k` prefix fiber of `S` has cardinality at most `M`, then
`patriciaHeight S ≤ k + (M - 1)`. -/
theorem patriciaHeight_le_add_of_prefix_card_le (S : Finset (ℕ → Fin 2)) (k M : ℕ)
    (hM : ∀ v : Fin k → Fin 2,
      (S.filter (fun (x : ℕ → Fin 2) ↦ (fun i : Fin k ↦ x i.val) = v)).card ≤ M) :
    patriciaHeight S ≤ k + (M - 1) := by
  classical
  rw [patriciaHeight_eq_sup]
  refine Finset.sup_le fun x hx ↦ ?_
  let v : Fin k → Fin 2 := fun i ↦ x i.val
  let Sv : Finset (ℕ → Fin 2) := S.filter (fun (y : ℕ → Fin 2) ↦ (fun i : Fin k ↦ y i.val) = v)
  have hxv : x ∈ Sv := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hlt : ((branchingPrefixes S x).filter (· < k)).card ≤ k := by
    calc ((branchingPrefixes S x).filter (· < k)).card
      _ ≤ (Finset.range k).card := Finset.card_le_card fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          exact Finset.mem_range.mpr hj.2
      _ = k := Finset.card_range k
  have hge : ((branchingPrefixes S x).filter (k ≤ ·)).card ≤ M - 1 := by
    have hsub : (branchingPrefixes S x).filter (k ≤ ·) ⊆ (Sv.erase x).image (lcp x) := by
      intro j hj
      rw [Finset.mem_filter, mem_branchingPrefixes_iff] at hj
      rcases hj with ⟨⟨y, hyS, hyx, hall, hne⟩, hjk⟩
      refine Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyS, ?_⟩⟩, ?_⟩
      · exact funext fun i ↦ hall i.val (lt_of_lt_of_le i.isLt hjk)
      · rw [lcp_comm]
        exact (lcp_eq_iff hyx).mpr ⟨hall, hne⟩
    have hcard_er : (Sv.erase x).card = Sv.card - 1 := Finset.card_erase_of_mem hxv
    calc ((branchingPrefixes S x).filter (k ≤ ·)).card
      _ ≤ ((Sv.erase x).image (lcp x)).card := Finset.card_le_card hsub
      _ ≤ (Sv.erase x).card := Finset.card_image_le
      _ = Sv.card - 1 := hcard_er
      _ ≤ M - 1 := Nat.sub_le_sub_right (hM v) 1
  have hsplit : (branchingPrefixes S x).card =
      ((branchingPrefixes S x).filter (· < k)).card +
        ((branchingPrefixes S x).filter (k ≤ ·)).card := by
    have hnot : (branchingPrefixes S x).filter (k ≤ ·) =
        (branchingPrefixes S x).filter (fun j ↦ ¬ j < k) := by
      ext j
      simp only [Finset.mem_filter, not_lt]
    rw [hnot, Finset.card_filter_add_card_filter_not]
  omega

/-- Coarse prefix-slice bound `patriciaHeight S ≤ k + M` when every length-`k` prefix fiber has
cardinality at most `M`. -/
theorem patriciaHeight_le_add_of_prefix_card_le' (S : Finset (ℕ → Fin 2)) (k M : ℕ)
    (hM : ∀ v : Fin k → Fin 2,
      (S.filter (fun (x : ℕ → Fin 2) ↦ (fun i : Fin k ↦ x i.val) = v)).card ≤ M) :
    patriciaHeight S ≤ k + M :=
  (patriciaHeight_le_add_of_prefix_card_le S k M hM).trans (Nat.add_le_add_left (Nat.sub_le M 1) k)

/-- Index of the first `1` in an infinite binary sequence `x : ℕ → Fin 2` (or `0` if `x` is
identically `0`). -/
noncomputable def firstOneIndex (x : ℕ → Fin 2) : ℕ :=
  @dite ℕ (∃ i, x i = 1) (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Defining equation for `firstOneIndex`. -/
theorem firstOneIndex_def (x : ℕ → Fin 2) :
    firstOneIndex x = @dite ℕ (∃ i, x i = 1) (Classical.propDecidable _)
      (fun h ↦ Nat.find h) (fun _ ↦ 0) := by
  unfold firstOneIndex
  rfl

/-- Evaluation of `firstOneIndex x` as `Nat.find` when `x` contains a `1`. -/
theorem firstOneIndex_eq_find {x : ℕ → Fin 2} (h : ∃ i, x i = 1) :
    firstOneIndex x = Nat.find h := by
  rw [firstOneIndex_def]
  split_ifs
  rfl

/-- If `x` contains a `1`, then `x (firstOneIndex x) = 1`. -/
theorem apply_firstOneIndex {x : ℕ → Fin 2} (h : ∃ i, x i = 1) :
    x (firstOneIndex x) = 1 := by
  rw [firstOneIndex_eq_find h]
  exact Nat.find_spec h

/-- Every coordinate strictly before `firstOneIndex x` equals `0`. -/
theorem lt_firstOneIndex {x : ℕ → Fin 2} {j : ℕ} (hj : j < firstOneIndex x) : x j = 0 := by
  by_cases h : ∃ i, x i = 1
  · rw [firstOneIndex_eq_find h] at hj
    have hne : x j ≠ 1 := Nat.find_min h hj
    omega
  · exfalso
    have h0 : firstOneIndex x = 0 := by
      rw [firstOneIndex_def]
      split_ifs
      rfl
    rw [h0] at hj
    exact Nat.not_lt_zero _ hj

/-- If every sequence in `S` contains at least one `1`, then `patriciaHeight S` is at least
`(S.image firstOneIndex).card - 1`. -/
theorem card_image_firstOneIndex_sub_one_le_patriciaHeight (S : Finset (ℕ → Fin 2))
    (hS : ∀ x ∈ S, ∃ i, x i = 1) :
    (S.image firstOneIndex).card - 1 ≤ patriciaHeight S := by
  let I : Finset ℕ := S.image firstOneIndex
  by_cases hI : I.Nonempty
  · let m := I.max' hI
    have hm_mem : m ∈ I := Finset.max'_mem I hI
    obtain ⟨x, hxS, hxm⟩ := Finset.mem_image.mp hm_mem
    have hsub : I.erase m ⊆ branchingPrefixes S x := by
      intro k hk
      rw [Finset.mem_erase] at hk
      have hkm : k < m := lt_of_le_of_ne (Finset.le_max' I k hk.2) hk.1
      obtain ⟨y, hyS, hyk⟩ := Finset.mem_image.mp hk.2
      rw [mem_branchingPrefixes_iff]
      have hxk0 : x k = 0 := lt_firstOneIndex (hxm.symm ▸ hkm)
      have hyk1 : y k = 1 := hyk ▸ apply_firstOneIndex (hS y hyS)
      have hne_yx : y ≠ x := fun h ↦ by
        rw [h, hxk0] at hyk1
        exact (by decide : (0 : Fin 2) ≠ 1) hyk1
      refine ⟨y, hyS, hne_yx, fun j hj ↦ ?_, ?_⟩
      · have hjx : x j = 0 := lt_firstOneIndex (hxm.symm ▸ (hj.trans hkm))
        have hjy : y j = 0 := lt_firstOneIndex (hyk.symm ▸ hj)
        exact hjy.trans hjx.symm
      · rw [hyk1, hxk0]
        decide
    calc I.card - 1 = (I.erase m).card := (Finset.card_erase_of_mem hm_mem).symm
      _ ≤ (branchingPrefixes S x).card := Finset.card_le_card hsub
      _ ≤ patriciaHeight S := by
        rw [patriciaHeight_eq_sup]
        exact Finset.le_sup (f := fun z ↦ (branchingPrefixes S z).card) hxS
  · change I.card - 1 ≤ patriciaHeight S
    rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

end PrefixSliceAndFirstOne

section SelfBounding

/-- Inserting one element into a finite set `T` increases `patriciaHeight` by at most `1`. -/
theorem patriciaHeight_insert_le_add_one [DecidableEq (ℕ → Fin 2)] (s : ℕ → Fin 2)
    (T : Finset (ℕ → Fin 2)) :
    patriciaHeight (insert s T) ≤ patriciaHeight T + 1 := by
  by_cases hs : s ∈ T
  · rw [Finset.insert_eq_of_mem hs]
    exact Nat.le_succ _
  · by_cases hT : T.Nonempty
    · rw [patriciaHeight_eq_sup]
      refine Finset.sup_le fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · have hbp : branchingPrefixes (insert x T) x = T.image (lcp x) := by
          rw [branchingPrefixes_def, Finset.erase_insert hs]
        have himg_ne : (T.image (lcp x)).Nonempty := hT.image (lcp x)
        let kmax := (T.image (lcp x)).max' himg_ne
        obtain ⟨y, hyT, hxy⟩ := Finset.mem_image.mp (Finset.max'_mem _ himg_ne)
        have hsub : (T.image (lcp x)).erase kmax ⊆ branchingPrefixes T y := by
          intro k hk
          rw [Finset.mem_erase] at hk
          have hklt : k < kmax := lt_of_le_of_ne (Finset.le_max' _ k hk.2) hk.1
          obtain ⟨z, hzT, hxz⟩ := Finset.mem_image.mp hk.2
          have hzx : z ≠ x := fun h ↦ by subst h; exact absurd hzT hs
          have hyx : y ≠ x := fun h ↦ by subst h; exact absurd hyT hs
          have hlcp_lt : lcp x z < lcp x y := by rw [hxz, hxy]; exact hklt
          have ⟨hzy, hyz_eq⟩ := lcp_eq_of_lt_lcp hzx hyx hlcp_lt
          rw [branchingPrefixes_def]
          refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzy.symm, hzT⟩, ?_⟩
          rw [hyz_eq, hxz]
        calc (branchingPrefixes (insert x T) x).card
          _ = (T.image (lcp x)).card := by rw [hbp]
          _ = ((T.image (lcp x)).erase kmax).card + 1 :=
            (Finset.card_erase_add_one (Finset.max'_mem _ himg_ne)).symm
          _ ≤ (branchingPrefixes T y).card + 1 :=
            Nat.add_le_add_right (Finset.card_le_card hsub) 1
          _ ≤ patriciaHeight T + 1 := by
            rw [patriciaHeight_eq_sup]
            exact Nat.add_le_add_right
              (Finset.le_sup (f := fun z ↦ (branchingPrefixes T z).card) hyT) 1
      · have hsub : branchingPrefixes (insert s T) x ⊆
            insert (lcp x s) (branchingPrefixes T x) := by
          intro k hk
          rw [branchingPrefixes_def, Finset.mem_image] at hk
          obtain ⟨y, hy, rfl⟩ := hk
          rw [Finset.mem_erase] at hy
          rcases Finset.mem_insert.mp hy.2 with rfl | hyT
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (by
                rw [branchingPrefixes_def]
                exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy.1, hyT⟩, rfl⟩)
        calc (branchingPrefixes (insert s T) x).card
          _ ≤ (insert (lcp x s) (branchingPrefixes T x)).card := Finset.card_le_card hsub
          _ ≤ (branchingPrefixes T x).card + 1 := Finset.card_insert_le _ _
          _ ≤ patriciaHeight T + 1 := by
            rw [patriciaHeight_eq_sup]
            exact Nat.add_le_add_right
              (Finset.le_sup (f := fun z ↦ (branchingPrefixes T z).card) hxT) 1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp

/-- Removing any element `s ∈ S` decreases `patriciaHeight` by at most `1`. -/
theorem patriciaHeight_sub_erase_le_one [DecidableEq (ℕ → Fin 2)] (S : Finset (ℕ → Fin 2)) :
    ∀ s ∈ S, patriciaHeight S ≤ patriciaHeight (S.erase s) + 1 := by
  intro s hs
  have h := patriciaHeight_insert_le_add_one s (S.erase s)
  rw [Finset.insert_erase hs] at h
  exact h

/-- Unconditional leave-one-out upper bound `patriciaHeight S ≤ patriciaHeight (S.erase s) + 1`. -/
theorem patriciaHeight_le_erase_add_one [DecidableEq (ℕ → Fin 2)] (S : Finset (ℕ → Fin 2))
    (s : ℕ → Fin 2) :
    patriciaHeight S ≤ patriciaHeight (S.erase s) + 1 := by
  by_cases hs : s ∈ S
  · exact patriciaHeight_sub_erase_le_one S s hs
  · rw [Finset.erase_eq_of_notMem hs]
    exact Nat.le_succ _

/-- Leave-one-out self-bounding inequality:
`∑ s ∈ S, (patriciaHeight S - patriciaHeight (S.erase s)) ≤ patriciaHeight S + 1`. -/
theorem sum_patriciaHeight_sub_erase_le [DecidableEq (ℕ → Fin 2)] (S : Finset (ℕ → Fin 2)) :
    ∑ s ∈ S, (patriciaHeight S - patriciaHeight (S.erase s)) ≤ patriciaHeight S + 1 := by
  by_cases hS : S.Nonempty
  · have hsup := patriciaHeight_eq_sup S
    obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
      Finset.exists_mem_eq_sup S hS (fun x ↦ (branchingPrefixes S x).card)
    have hx₀_card : (branchingPrefixes S x₀).card = patriciaHeight S := by
      rw [hsup, hx₀_eq]
    let B : Finset (ℕ → Fin 2) := S.filter (fun s ↦ patriciaHeight (S.erase s) < patriciaHeight S)
    let A : Finset (ℕ → Fin 2) := B.erase x₀
    have hsum_le_B : ∑ s ∈ S, (patriciaHeight S - patriciaHeight (S.erase s)) ≤ B.card := by
      calc ∑ s ∈ S, (patriciaHeight S - patriciaHeight (S.erase s))
        _ = (∑ s ∈ S \ B, (patriciaHeight S - patriciaHeight (S.erase s))) +
              (∑ s ∈ B, (patriciaHeight S - patriciaHeight (S.erase s))) :=
            (Finset.sum_sdiff (Finset.filter_subset _ S)).symm
        _ = ∑ s ∈ B, (patriciaHeight S - patriciaHeight (S.erase s)) := by
            have hz : ∑ s ∈ S \ B, (patriciaHeight S - patriciaHeight (S.erase s)) = 0 := by
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hs
              have hle := hs.2 hs.1
              omega
            rw [hz, zero_add]
        _ ≤ ∑ _s ∈ B, 1 := by
            refine Finset.sum_le_sum fun s hsB ↦ ?_
            have hsS : s ∈ S := (Finset.mem_filter.mp hsB).1
            have h1 := patriciaHeight_sub_erase_le_one S s hsS
            omega
        _ = B.card := by simp
    have hinj : Set.InjOn (lcp x₀) A := by
      intro s₁ hs₁ s₂ hs₂ hlcp
      by_contra hne
      have hs₁B : s₁ ∈ B := (Finset.mem_erase.mp hs₁).2
      have hs₂B : s₂ ∈ B := (Finset.mem_erase.mp hs₂).2
      have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp hs₂B).1
      have hx₀_er : x₀ ∈ S.erase s₁ := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs₁).1.symm, hx₀⟩
      have hsub : branchingPrefixes S x₀ ⊆ branchingPrefixes (S.erase s₁) x₀ := by
        intro k hk
        rw [branchingPrefixes_def, Finset.mem_image] at hk ⊢
        obtain ⟨y, hy, rfl⟩ := hk
        rw [Finset.mem_erase] at hy
        by_cases hys₁ : y = s₁
        · subst hys₁
          refine ⟨s₂, Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hs₂).1, Finset.mem_erase.mpr ⟨Ne.symm hne, hs₂S⟩⟩, ?_⟩
          exact hlcp.symm
        · exact ⟨y, Finset.mem_erase.mpr ⟨hy.1, Finset.mem_erase.mpr ⟨hys₁, hy.2⟩⟩, rfl⟩
      have hle : patriciaHeight S ≤ patriciaHeight (S.erase s₁) := by
        calc patriciaHeight S = (branchingPrefixes S x₀).card := hx₀_card.symm
          _ ≤ (branchingPrefixes (S.erase s₁) x₀).card := Finset.card_le_card hsub
          _ ≤ patriciaHeight (S.erase s₁) := by
            rw [patriciaHeight_eq_sup]
            exact Finset.le_sup (f := fun z ↦ (branchingPrefixes (S.erase s₁) z).card) hx₀_er
      have hlt : patriciaHeight (S.erase s₁) < patriciaHeight S := (Finset.mem_filter.mp hs₁B).2
      omega
    have hmap : ∀ s ∈ A, lcp x₀ s ∈ branchingPrefixes S x₀ := by
      intro s hsA
      have hsx₀ : s ≠ x₀ := (Finset.mem_erase.mp hsA).1
      have hsS : s ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hsA).2).1
      rw [branchingPrefixes_def]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hsx₀, hsS⟩, rfl⟩
    have hA_le : A.card ≤ patriciaHeight S := by
      rw [← hx₀_card]
      exact Finset.card_le_card_of_injOn (lcp x₀) hmap hinj
    have hB_le : B.card ≤ A.card + 1 := by
      by_cases hx₀B : x₀ ∈ B
      · dsimp only [A]
        rw [Finset.card_erase_add_one hx₀B]
      · dsimp only [A]
        rw [Finset.erase_eq_of_notMem hx₀B]
        exact Nat.le_succ _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

end SelfBounding

section BenchmarkWitness

private lemma card_branchingPrefixes_le_three_of_no_three
    {S : Finset (ℕ → Fin 2)} {x : ℕ → Fin 2}
    (hlt5 : ∀ k ∈ branchingPrefixes S x, k < 5)
    (hno2 : 2 ∉ branchingPrefixes S x) (hno3 : 3 ∉ branchingPrefixes S x) :
    (branchingPrefixes S x).card ≤ 3 := by
  have hsub : branchingPrefixes S x ⊆ {0, 1, 4} := fun k hk ↦ by
    have hk5 := hlt5 k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact absurd hk hno2
    · exact absurd hk hno3
    · exact by decide
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma card_branchingPrefixes_le_three_of_no_four
    {S : Finset (ℕ → Fin 2)} {x : ℕ → Fin 2}
    (hlt5 : ∀ k ∈ branchingPrefixes S x, k < 5)
    (hno2 : 2 ∉ branchingPrefixes S x) (hno4 : 4 ∉ branchingPrefixes S x) :
    (branchingPrefixes S x).card ≤ 3 := by
  have hsub : branchingPrefixes S x ⊆ {0, 1, 3} := fun k hk ↦ by
    have hk5 := hlt5 k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact absurd hk hno2
    · exact by decide
    · exact absurd hk hno4
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma mem_branchingPrefixes_s01_no_three [DecidableEq (ℕ → Fin 2)]
    {s₀ s₁ s₂ s₃ s₄ s₅ x : ℕ → Fin 2}
    (hs₀ : s₀ = prependWord [0, 0, 0, 0, 0] (fun _ ↦ 0))
    (hs₁ : s₁ = prependWord [0, 0, 0, 0, 1] (fun _ ↦ 0))
    (hs₂ : s₂ = prependWord [0, 1, 0, 0] (fun _ ↦ 0))
    (hs₃ : s₃ = prependWord [0, 1, 0, 1] (fun _ ↦ 0))
    (hs₄ : s₄ = prependWord [1, 1, 0, 0] (fun _ ↦ 0))
    (hs₅ : s₅ = prependWord [1, 1, 0, 1] (fun _ ↦ 0))
    (hx : x = s₀ ∨ x = s₁) :
    3 ∉ branchingPrefixes ({s₀, s₁, s₂, s₃, s₄, s₅} : Finset (ℕ → Fin 2)) x := by
  rw [mem_branchingPrefixes_iff]
  rintro ⟨y, hyS, -, hall, hne⟩
  have hx0 : x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0 := by
    rcases hx with rfl | rfl <;> simp [hs₀, hs₁]
  have hy0 : y 0 = 0 := (hall 0 (by decide)).trans hx0.1
  have hy1 : y 1 = 0 := (hall 1 (by decide)).trans hx0.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
  rcases hyS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne (by simp [hs₀, hx0.2.2])
  · exact hne (by simp [hs₁, hx0.2.2])
  · simp [hs₂] at hy1
  · simp [hs₃] at hy1
  · simp [hs₄] at hy0
  · simp [hs₅] at hy0

private lemma mem_branchingPrefixes_s2345_no_four [DecidableEq (ℕ → Fin 2)]
    {s₀ s₁ s₂ s₃ s₄ s₅ x : ℕ → Fin 2}
    (hs₀ : s₀ = prependWord [0, 0, 0, 0, 0] (fun _ ↦ 0))
    (hs₁ : s₁ = prependWord [0, 0, 0, 0, 1] (fun _ ↦ 0))
    (hs₂ : s₂ = prependWord [0, 1, 0, 0] (fun _ ↦ 0))
    (hs₃ : s₃ = prependWord [0, 1, 0, 1] (fun _ ↦ 0))
    (hs₄ : s₄ = prependWord [1, 1, 0, 0] (fun _ ↦ 0))
    (hs₅ : s₅ = prependWord [1, 1, 0, 1] (fun _ ↦ 0))
    (hx : x = s₂ ∨ x = s₃ ∨ x = s₄ ∨ x = s₅) :
    4 ∉ branchingPrefixes ({s₀, s₁, s₂, s₃, s₄, s₅} : Finset (ℕ → Fin 2)) x := by
  rw [mem_branchingPrefixes_iff]
  rintro ⟨y, hyS, -, hall, hne⟩
  have hx14 : x 1 = 1 ∧ x 4 = 0 := by
    rcases hx with rfl | rfl | rfl | rfl
    · simp [hs₂, prependWord_apply_ge]
    · simp [hs₃, prependWord_apply_ge]
    · simp [hs₄, prependWord_apply_ge]
    · simp [hs₅, prependWord_apply_ge]
  have hy1 : y 1 = 1 := (hall 1 (by decide)).trans hx14.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
  rcases hyS with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hs₀] at hy1
  · simp [hs₁] at hy1
  · exact hne (by simp [hs₂, prependWord_apply_ge, hx14.2])
  · exact hne (by simp [hs₃, prependWord_apply_ge, hx14.2])
  · exact hne (by simp [hs₄, prependWord_apply_ge, hx14.2])
  · exact hne (by simp [hs₅, prependWord_apply_ge, hx14.2])

/-- Concrete 6-string PATRICIA tree witness: the sequences `00000...`, `00001...`, `0100...`,
`0101...`, `1100...`, `1101...` (zero-padded) form a 6-element set of `patriciaHeight = 3`. -/
theorem ex_figure_one_patriciaHeight [DecidableEq (ℕ → Fin 2)] :
    let s₀ : ℕ → Fin 2 := prependWord [0, 0, 0, 0, 0] (fun _ ↦ 0)
    let s₁ : ℕ → Fin 2 := prependWord [0, 0, 0, 0, 1] (fun _ ↦ 0)
    let s₂ : ℕ → Fin 2 := prependWord [0, 1, 0, 0] (fun _ ↦ 0)
    let s₃ : ℕ → Fin 2 := prependWord [0, 1, 0, 1] (fun _ ↦ 0)
    let s₄ : ℕ → Fin 2 := prependWord [1, 1, 0, 0] (fun _ ↦ 0)
    let s₅ : ℕ → Fin 2 := prependWord [1, 1, 0, 1] (fun _ ↦ 0)
    let S : Finset (ℕ → Fin 2) := {s₀, s₁, s₂, s₃, s₄, s₅}
    S.card = 6 ∧ patriciaHeight S = 3 := by
  intro s₀ s₁ s₂ s₃ s₄ s₅ S
  have hs01 : s₀ ≠ s₁ := fun h ↦ by have := congrFun h 4; simp [s₀, s₁] at this
  have hs02 : s₀ ≠ s₂ := fun h ↦ by have := congrFun h 1; simp [s₀, s₂] at this
  have hs03 : s₀ ≠ s₃ := fun h ↦ by have := congrFun h 1; simp [s₀, s₃] at this
  have hs04 : s₀ ≠ s₄ := fun h ↦ by have := congrFun h 0; simp [s₀, s₄] at this
  have hs05 : s₀ ≠ s₅ := fun h ↦ by have := congrFun h 0; simp [s₀, s₅] at this
  have hs12 : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 1; simp [s₁, s₂] at this
  have hs13 : s₁ ≠ s₃ := fun h ↦ by have := congrFun h 1; simp [s₁, s₃] at this
  have hs14 : s₁ ≠ s₄ := fun h ↦ by have := congrFun h 0; simp [s₁, s₄] at this
  have hs15 : s₁ ≠ s₅ := fun h ↦ by have := congrFun h 0; simp [s₁, s₅] at this
  have hs23 : s₂ ≠ s₃ := fun h ↦ by have := congrFun h 3; simp [s₂, s₃] at this
  have hs24 : s₂ ≠ s₄ := fun h ↦ by have := congrFun h 0; simp [s₂, s₄] at this
  have hs25 : s₂ ≠ s₅ := fun h ↦ by have := congrFun h 0; simp [s₂, s₅] at this
  have hs34 : s₃ ≠ s₄ := fun h ↦ by have := congrFun h 0; simp [s₃, s₄] at this
  have hs35 : s₃ ≠ s₅ := fun h ↦ by have := congrFun h 0; simp [s₃, s₅] at this
  have hs45 : s₄ ≠ s₅ := fun h ↦ by have := congrFun h 3; simp [s₄, s₅] at this
  have hcard : S.card = 6 := by
    simp [S, hs01, hs02, hs03, hs04, hs05, hs12, hs13, hs14, hs15, hs23, hs24, hs25, hs34, hs35,
      hs45]
  have hlower : 3 ≤ patriciaHeight S := by
    have h0 : 0 ∈ branchingPrefixes S s₀ := by
      rw [mem_branchingPrefixes_iff]
      exact ⟨s₄, by simp [S], hs04.symm, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
        by simp [s₀, s₄]⟩
    have h1 : 1 ∈ branchingPrefixes S s₀ := by
      rw [mem_branchingPrefixes_iff]
      refine ⟨s₂, by simp [S], hs02.symm, fun j hj ↦ ?_, by simp [s₀, s₂]⟩
      have : j = 0 := by omega
      subst this
      simp [s₀, s₂]
    have h4 : 4 ∈ branchingPrefixes S s₀ := by
      rw [mem_branchingPrefixes_iff]
      refine ⟨s₁, by simp [S], hs01.symm, fun j hj ↦ ?_, by simp [s₀, s₁]⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [s₀, s₁]
    have hsub : ({0, 1, 4} : Finset ℕ) ⊆ branchingPrefixes S s₀ := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    calc 3 = ({0, 1, 4} : Finset ℕ).card := by decide
      _ ≤ (branchingPrefixes S s₀).card := Finset.card_le_card hsub
      _ ≤ patriciaHeight S := by
        rw [patriciaHeight_eq_sup]
        exact Finset.le_sup (f := fun z ↦ (branchingPrefixes S z).card) (by simp [S])
  have hupper : patriciaHeight S ≤ 3 := by
    rw [patriciaHeight_eq_sup]
    refine Finset.sup_le fun x hx ↦ ?_
    have hlt5 : ∀ k ∈ branchingPrefixes S x, k < 5 := by
      intro k hk
      rw [mem_branchingPrefixes_iff] at hk
      obtain ⟨y, hyS, -, -, hne⟩ := hk
      by_contra! hk5
      have htail : ∀ z ∈ S, ∀ t ≥ 5, z t = 0 := by
        intro z hz t ht
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact prependWord_apply_ge (w := [0, 0, 0, 0, 0]) _ (by simp; omega)
        · exact prependWord_apply_ge (w := [0, 0, 0, 0, 1]) _ (by simp; omega)
        · exact prependWord_apply_ge (w := [0, 1, 0, 0]) _ (by simp; omega)
        · exact prependWord_apply_ge (w := [0, 1, 0, 1]) _ (by simp; omega)
        · exact prependWord_apply_ge (w := [1, 1, 0, 0]) _ (by simp; omega)
        · exact prependWord_apply_ge (w := [1, 1, 0, 1]) _ (by simp; omega)
      exact hne ((htail y hyS k hk5).trans (htail x hx k hk5).symm)
    have hno2 : 2 ∉ branchingPrefixes S x := by
      rw [mem_branchingPrefixes_iff]
      rintro ⟨y, hyS, -, -, hne⟩
      have hcoord2 : ∀ z ∈ S, z 2 = 0 := by
        intro z hz
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s₀, s₁, s₂, s₃, s₄, s₅]
      exact hne ((hcoord2 y hyS).trans (hcoord2 x hx).symm)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact card_branchingPrefixes_le_three_of_no_three hlt5 hno2
        (mem_branchingPrefixes_s01_no_three rfl rfl rfl rfl rfl rfl (Or.inl rfl))
    · exact card_branchingPrefixes_le_three_of_no_three hlt5 hno2
        (mem_branchingPrefixes_s01_no_three rfl rfl rfl rfl rfl rfl (Or.inr rfl))
    · exact card_branchingPrefixes_le_three_of_no_four hlt5 hno2
        (mem_branchingPrefixes_s2345_no_four rfl rfl rfl rfl rfl rfl (Or.inl rfl))
    · exact card_branchingPrefixes_le_three_of_no_four hlt5 hno2
        (mem_branchingPrefixes_s2345_no_four rfl rfl rfl rfl rfl rfl (Or.inr (Or.inl rfl)))
    · exact card_branchingPrefixes_le_three_of_no_four hlt5 hno2
        (mem_branchingPrefixes_s2345_no_four rfl rfl rfl rfl rfl rfl
          (Or.inr (Or.inr (Or.inl rfl))))
    · exact card_branchingPrefixes_le_three_of_no_four hlt5 hno2
        (mem_branchingPrefixes_s2345_no_four rfl rfl rfl rfl rfl rfl
          (Or.inr (Or.inr (Or.inr rfl))))
  exact ⟨hcard, le_antisymm hupper hlower⟩

end BenchmarkWitness

end PaperLib.PatriciaTree
