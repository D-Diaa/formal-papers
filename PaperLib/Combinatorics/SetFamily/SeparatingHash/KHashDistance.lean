module

public import PaperLib.Combinatorics.SetFamily.SeparatingHash.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Tetracode
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum $k$-Hash Distance, Bassalygo Averaging Bound, and the Körner--Marton Rate Bound

This module develops coordinatewise $k$-hashing, joint $k$-hash distance, minimum $k$-hash
distance of codes, its bridges to minimum Hamming distance (`Set.hammingMinDist`) and
$k$-perfect hash families (`PaperLib.HashFamily.IsPerfectHashFamily`), coordinate and additive
symmetries, the nonlinear Bassalygo $k$-tuple averaging upper bound (including the $q = k = 3$
rate-zero threshold for $\delta_3 > 2 / 9$), and the Körner--Marton rate bound function.

## Main definitions

* `PaperLib.HashFamily.IsKHashed`: coordinatewise injectivity predicate
  `Set.InjOn (fun x ↦ x i) S`.
* `PaperLib.HashFamily.jointHashDist`: number of coordinates on which a finite set `S` is
  $k$-hashed.
* `PaperLib.HashFamily.kHashDist`: minimum $k$-hash distance `d_k(C)` over all `k`-element
  subsets of `C`.
* `PaperLib.HashFamily.kornerMartonTerm`, `PaperLib.HashFamily.kornerMartonBound`: the
  Körner--Marton exponential rate upper bound function.

## Main results

* `PaperLib.HashFamily.isPerfectHashFamily_iff_forall_jointHashDist_pos`: characterization of
  `t`-PHFs by positivity of `jointHashDist` on all `t`-element subfamilies.
* `PaperLib.HashFamily.kHashDist_two_eq_hammingMinDist`: unconditional identity
  `kHashDist C 2 = C.hammingMinDist`.
* `PaperLib.HashFamily.one_le_kHashDist_iff_isPerfectHashFamily` and
  `PaperLib.HashFamily.one_le_kHashDist_coe_iff_isPerfectHashFamily`: equivalence between
  `1 ≤ kHashDist C k` and `IsPerfectHashFamily` for `k ≤ C.ncard`.
* `PaperLib.HashFamily.kHashDist_image_coordEquiv`, `PaperLib.HashFamily.kHashDist_image_symbolInj`,
  `PaperLib.HashFamily.kHashDist_image_coordScale`, `PaperLib.HashFamily.kHashDist_image_add`:
  coordinate permutation, symbol injection, nonzero scaling, and translation invariance of
  `kHashDist`.
* `PaperLib.HashFamily.exists_kHashDist_zero_mem`: attainment of `kHashDist C k` for an additive
  code at a `k`-element subset containing `0`.
* `PaperLib.HashFamily.sum_powersetCard_prod_le_choose`: Maclaurin's elementary symmetric
  polynomial inequality on the nonnegative simplex.
* `PaperLib.HashFamily.kHashDist_mul_choose_le`: Bassalygo $k$-tuple averaging upper bound on
  `kHashDist (C : Set (ι → α)) k`.
* `PaperLib.HashFamily.kHashDist_three_le_two_ninths`,
  `PaperLib.HashFamily.kHashDist_three_div_le_two_ninths`,
  `PaperLib.HashFamily.tendsto_logb_card_div_eq_zero_of_two_ninths_lt`: specialization to
  `q = k = 3` and the asymptotic rate-zero theorem for $\delta_3 > 2 / 9$.
* `PaperLib.HashFamily.kornerMartonBound_le`, `PaperLib.HashFamily.kornerMartonBound_pos`,
  `PaperLib.HashFamily.kornerMartonBound_three_three`: properties and exact `(3, 3)` evaluation
  of the Körner--Marton rate bound.
* Explicit examples on `TauCeti.tetracode` and `Fin 2 → ZMod 3`.

## References

* J. Körner and K. Marton, *New bounds for perfect hashing via information theory*, European J.
  Combin. (1988), doi:10.1016/s0195-6698(88)80048-9.
* D. R. Stinson, R. Wei, and K. Chen, *On generalized separating hash families*, J. Combin. Theory
  Ser. A **115** (2008), 105–120, doi:10.1016/j.jcta.2007.04.005.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008, doi:10.1002/9780470277331.
-/

public section

open Finset Function

namespace PaperLib.HashFamily

/-! ### Coordinatewise $k$-hashing and joint $k$-hash distance -/

section JointHashDist

variable {ι α β κ : Type*}

/-- A set `S` of codewords is $k$-hashed at coordinate `i` when evaluation `x ↦ x i` is
injective on `S`. -/
def IsKHashed (i : ι) (S : Set (ι → α)) : Prop :=
  Set.InjOn (fun x ↦ x i) S

/-- Definitional expansion of `PaperLib.HashFamily.IsKHashed`. -/
theorem isKHashed_def (i : ι) (S : Set (ι → α)) :
    IsKHashed i S ↔ Set.InjOn (fun x ↦ x i) S := by
  rfl

/-- The empty set of codewords is vacuously $k$-hashed at every coordinate. -/
@[simp]
theorem isKHashed_empty (i : ι) : IsKHashed i (∅ : Set (ι → α)) :=
  Set.injOn_empty _

/-- Every singleton set of codewords is $k$-hashed at every coordinate. -/
@[simp]
theorem isKHashed_singleton (i : ι) (x : ι → α) : IsKHashed i ({x} : Set (ι → α)) :=
  Set.injOn_singleton _ _

/-- A pair `{x, y}` is $k$-hashed at coordinate `i` iff `x i = y i` implies `x = y`. -/
@[simp, grind =]
theorem isKHashed_pair_iff (i : ι) (x y : ι → α) :
    IsKHashed i ({x, y} : Set (ι → α)) ↔ x i = y i → x = y :=
  Set.injOn_pair

/-- Downward closure of `IsKHashed` under subsets. -/
theorem IsKHashed.mono {i : ι} {S T : Set (ι → α)} (hT : IsKHashed i T) (hST : S ⊆ T) :
    IsKHashed i S :=
  Set.InjOn.mono hST hT

/-- If two words differ at coordinate `i`, then `{x, y}` is $k$-hashed at `i`. -/
theorem isKHashed_pair_of_ne {i : ι} {x y : ι → α} (hi : x i ≠ y i) :
    IsKHashed i ({x, y} : Set (ι → α)) :=
  (isKHashed_pair_iff i x y).mpr fun h ↦ False.elim (hi h)

/-- The joint $k$-hash distance of a finite set `S` of codewords is the number of coordinates at
which all elements of `S` take pairwise distinct values. -/
noncomputable def jointHashDist [Fintype ι] (S : Finset (ι → α)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ Set.InjOn (fun x ↦ x i) (S : Set (ι → α))).card

/-- Definitional expansion of `PaperLib.HashFamily.jointHashDist` for any `DecidablePred`
instance. -/
theorem jointHashDist_def [Fintype ι] (S : Finset (ι → α))
    [DecidablePred fun i ↦ Set.InjOn (fun x ↦ x i) (S : Set (ι → α))] :
    jointHashDist S =
      (Finset.univ.filter fun i ↦ Set.InjOn (fun x ↦ x i) (S : Set (ι → α))).card := by
  unfold jointHashDist
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- `jointHashDist S` expressed via `Set.ncard`, avoiding decidability instances. -/
theorem jointHashDist_eq_ncard [Fintype ι] (S : Finset (ι → α)) :
    jointHashDist S = {i : ι | IsKHashed i (S : Set (ι → α))}.ncard := by
  classical
  rw [jointHashDist_def, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  rfl

/-- The empty set of codewords is $k$-hashed at all coordinates. -/
@[simp, grind =]
theorem jointHashDist_empty [Fintype ι] :
    jointHashDist (∅ : Finset (ι → α)) = Fintype.card ι := by
  classical
  rw [jointHashDist_def, Finset.filter_true_of_mem (fun i _ ↦ by simp), Finset.card_univ]

/-- Every singleton set of codewords is $k$-hashed at all coordinates. -/
@[simp, grind =]
theorem jointHashDist_singleton [Fintype ι] (x : ι → α) :
    jointHashDist ({x} : Finset (ι → α)) = Fintype.card ι := by
  classical
  rw [jointHashDist_def, Finset.filter_true_of_mem (fun i _ ↦ by simp), Finset.card_univ]

/-- For two distinct words, `jointHashDist {x, y}` equals their Hamming distance. -/
theorem jointHashDist_pair_eq_hammingDist [Fintype ι] [DecidableEq α] {x y : ι → α}
    (hxy : x ≠ y) :
    jointHashDist ({x, y} : Finset (ι → α)) = hammingDist x y := by
  classical
  rw [jointHashDist_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_insert,
    Finset.coe_singleton, Set.injOn_pair]
  exact ⟨fun h hi ↦ hxy (h hi), fun h hi ↦ False.elim (h hi)⟩

/-- For any two words `x, y`, `jointHashDist {x, y}` equals `Fintype.card ι` if `x = y` and
`hammingDist x y` otherwise. -/
theorem jointHashDist_pair [Fintype ι] [DecidableEq α] (x y : ι → α) :
    jointHashDist ({x, y} : Finset (ι → α)) =
      if x = y then Fintype.card ι else hammingDist x y := by
  split_ifs with h
  · subst h; simp
  · exact jointHashDist_pair_eq_hammingDist h

/-- The joint $k$-hash distance of any `S` never exceeds the number of coordinates. -/
theorem jointHashDist_le_card [Fintype ι] (S : Finset (ι → α)) :
    jointHashDist S ≤ Fintype.card ι := by
  classical
  rw [jointHashDist_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Positivity of `jointHashDist S` is equivalent to the existence of a coordinate at which `S`
is $k$-hashed. -/
theorem jointHashDist_pos_iff [Fintype ι] (S : Finset (ι → α)) :
    0 < jointHashDist S ↔ ∃ i : ι, Set.InjOn (fun x ↦ x i) (S : Set (ι → α)) := by
  classical
  rw [jointHashDist_def, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Taking subsets cannot decrease joint $k$-hash distance. -/
theorem jointHashDist_mono [Fintype ι] {S T : Finset (ι → α)} (hST : S ⊆ T) :
    jointHashDist T ≤ jointHashDist S := by
  classical
  rw [jointHashDist_def, jointHashDist_def]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.mono hST⟩

/-- If `S` has strictly more elements than the alphabet, then `jointHashDist S = 0`. -/
theorem jointHashDist_eq_zero_of_card_gt [Fintype ι] [Fintype α] {S : Finset (ι → α)}
    (hS : Fintype.card α < S.card) : jointHashDist S = 0 := by
  classical
  rw [jointHashDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hinj
  have hle : S.card ≤ Fintype.card α := by
    calc S.card = (S.image fun x ↦ x i).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card α := Finset.card_univ
  omega

/-- A finite hash family `F` is a `t`-PHF iff every `t`-element subset `S ⊆ F` has positive
joint $k$-hash distance. -/
theorem isPerfectHashFamily_iff_forall_jointHashDist_pos [Fintype ι] (F : Finset (ι → α))
    (t : ℕ) :
    IsPerfectHashFamily F t ↔ ∀ S ⊆ F, S.card = t → 0 < jointHashDist S := by
  rw [isPerfectHashFamily_def]
  simp_rw [jointHashDist_pos_iff]

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves `jointHashDist`. -/
theorem jointHashDist_image_coordEquiv [Fintype ι] [Fintype κ] [DecidableEq (κ → α)]
    (e : κ ≃ ι) (S : Finset (ι → α)) :
    jointHashDist (S.image fun x ↦ x ∘ e) = jointHashDist S := by
  classical
  rw [jointHashDist_def, jointHashDist_def]
  refine Finset.card_equiv e fun j ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_image]
  exact ⟨fun hinj x hx y hy hxy ↦
      funext fun i ↦ by
        simpa using congrFun (hinj (Set.mem_image_of_mem _ hx)
          (Set.mem_image_of_mem _ hy) hxy) (e.symm i),
    fun hinj _ hx' _ hy' hxy ↦ by
      rcases hx' with ⟨x, hx, rfl⟩; rcases hy' with ⟨y, hy, rfl⟩
      exact congrArg (· ∘ e) (hinj hx hy hxy)⟩

/-- Applying coordinatewise symbol injections preserves `jointHashDist`. -/
theorem jointHashDist_image_symbolInj [Fintype ι] [DecidableEq (ι → β)]
    (f : ι → α → β) (hf : ∀ i, Function.Injective (f i)) (S : Finset (ι → α)) :
    jointHashDist (S.image fun x i ↦ f i (x i)) = jointHashDist S := by
  classical
  rw [jointHashDist_def, jointHashDist_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_image]
  exact ⟨fun hinj x hx y hy hxy ↦
      funext fun j ↦ hf j (congrFun (hinj (Set.mem_image_of_mem _ hx)
        (Set.mem_image_of_mem _ hy) (congrArg (f i) hxy)) j),
    fun hinj _ hx' _ hy' hxy ↦ by
      rcases hx' with ⟨x, hx, rfl⟩; rcases hy' with ⟨y, hy, rfl⟩
      rw [hinj hx hy (hf i hxy)]⟩

end JointHashDist

/-! ### Minimum $k$-hash distance of a set of words -/

section KHashDist

variable {ι α β κ : Type*} [Fintype ι]

/-- The minimum $k$-hash distance of a code `C ⊆ ι → α` is the least joint $k$-hash distance of
a `k`-element subset `S ⊆ C`, defaulting to `0` when `C` has fewer than `k` elements. -/
noncomputable def kHashDist (C : Set (ι → α)) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C ∧ S.card = k ∧
    jointHashDist S = d}

/-- Definitional expansion of `PaperLib.HashFamily.kHashDist`. -/
theorem kHashDist_def (C : Set (ι → α)) (k : ℕ) :
    kHashDist C k =
      sInf {d : ℕ | ∃ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C ∧ S.card = k ∧
        jointHashDist S = d} := by
  rfl

private lemma exists_finset_subset_card_eq_of_le_encard {γ : Type*} {C : Set γ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ C.encard) :
    ∃ S : Finset γ, (S : Set γ) ⊆ C ∧ S.card = k := by
  classical
  rcases C.infinite_or_finite with hinf | hfin
  · obtain ⟨t, htC, htfin, htcard⟩ := hinf.exists_subset_ncard_eq k
    exact ⟨htfin.toFinset, by simpa [Set.Finite.coe_toFinset] using htC,
      by simpa [Set.ncard_eq_toFinset_card t htfin] using htcard⟩
  · have hk_ncard : k ≤ C.ncard := by rwa [← hfin.cast_ncard_eq, Nat.cast_le] at hk
    obtain ⟨t, htC, htcard⟩ := Set.exists_subset_card_eq hk_ncard
    have htfin : t.Finite := hfin.subset htC
    exact ⟨htfin.toFinset, by simpa [Set.Finite.coe_toFinset] using htC,
      by simpa [Set.ncard_eq_toFinset_card t htfin] using htcard⟩

/-- A code with `C.encard < k` has `kHashDist C k = 0`. -/
theorem kHashDist_eq_zero_of_lt_encard {C : Set (ι → α)} {k : ℕ} (hlt : C.encard < k) :
    kHashDist C k = 0 := by
  rw [kHashDist_def, Nat.sInf_eq_zero]
  right; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro S hSC hScard _
  have hle : (k : ℕ∞) ≤ C.encard := by
    calc (k : ℕ∞) = (S : Set (ι → α)).encard := by
          rw [← hScard, Set.encard_coe_eq_coe_finsetCard]
      _ ≤ C.encard := Set.encard_le_encard hSC
  exact hlt.not_ge hle

/-- A finite code with fewer than `k` elements has `kHashDist C k = 0`. -/
theorem kHashDist_eq_zero_of_ncard_lt {C : Set (ι → α)} [Finite C] {k : ℕ}
    (hlt : C.ncard < k) : kHashDist C k = 0 :=
  kHashDist_eq_zero_of_lt_encard (by rwa [← (Set.toFinite C).cast_ncard_eq, Nat.cast_lt])

/-- `kHashDist C k` is bounded above by the joint $k$-hash distance of any `k`-subset of `C`. -/
theorem kHashDist_le {C : Set (ι → α)} {k : ℕ} {S : Finset (ι → α)}
    (hS : (S : Set (ι → α)) ⊆ C) (hcard : S.card = k) :
    kHashDist C k ≤ jointHashDist S := by
  rw [kHashDist_def]; exact Nat.sInf_le ⟨S, hS, hcard, rfl⟩

/-- Whenever `(k : ℕ∞) ≤ C.encard`, `kHashDist C k` is attained by some `k`-element subset
`S ⊆ C`. -/
theorem exists_finset_card_eq_jointHashDist_eq_kHashDist {C : Set (ι → α)} {k : ℕ}
    (hk : (k : ℕ∞) ≤ C.encard) :
    ∃ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C ∧ S.card = k ∧
      jointHashDist S = kHashDist C k := by
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_finset_subset_card_eq_of_le_encard hk
  rw [kHashDist_def]
  exact Nat.sInf_mem (s := {d : ℕ | ∃ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C ∧ S.card = k ∧
    jointHashDist S = d}) ⟨_, S₀, hS₀, hS₀card, rfl⟩

/-- Lower-bound characterization of `kHashDist C k` when `(k : ℕ∞) ≤ C.encard`. -/
theorem le_kHashDist_iff {C : Set (ι → α)} {k : ℕ} (hk : (k : ℕ∞) ≤ C.encard) {d : ℕ} :
    d ≤ kHashDist C k ↔
      ∀ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C → S.card = k →
        d ≤ jointHashDist S := by
  refine ⟨fun hd S hS hcard ↦ hd.trans (kHashDist_le hS hcard), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard, hdist⟩ := exists_finset_card_eq_jointHashDist_eq_kHashDist hk
  exact hdist ▸ h S hS hcard

/-- Lower-bound characterization of `kHashDist C k` for a finite code with `k ≤ C.ncard`. -/
theorem le_kHashDist_iff_of_le_ncard {C : Set (ι → α)} [Finite C] {k : ℕ} (hk : k ≤ C.ncard)
    {d : ℕ} :
    d ≤ kHashDist C k ↔
      ∀ S : Finset (ι → α), (S : Set (ι → α)) ⊆ C → S.card = k →
        d ≤ jointHashDist S :=
  le_kHashDist_iff (by rwa [← (Set.toFinite C).cast_ncard_eq, Nat.cast_le])

/-- The minimum $k$-hash distance of any code never exceeds the block length `Fintype.card ι`. -/
theorem kHashDist_le_card (C : Set (ι → α)) (k : ℕ) :
    kHashDist C k ≤ Fintype.card ι := by
  rcases lt_or_ge C.encard (k : ℕ∞) with hlt | hle
  · rw [kHashDist_eq_zero_of_lt_encard hlt]; exact Nat.zero_le _
  · obtain ⟨S, _, _, hdist⟩ := exists_finset_card_eq_jointHashDist_eq_kHashDist hle
    exact hdist ▸ jointHashDist_le_card S

/-- Inclusion reverses minimum $k$-hash distance when the smaller code has at least `k` words. -/
theorem kHashDist_le_of_subset {C D : Set (ι → α)} {k : ℕ} (hk : (k : ℕ∞) ≤ C.encard)
    (hCD : C ⊆ D) : kHashDist D k ≤ kHashDist C k := by
  obtain ⟨S, hSC, hcard, hdist⟩ := exists_finset_card_eq_jointHashDist_eq_kHashDist hk
  exact hdist ▸ kHashDist_le (hSC.trans hCD) hcard

/-- `kHashDist C k` is antitone in `k`. -/
theorem kHashDist_mono_k (C : Set (ι → α)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kHashDist C k₂ ≤ kHashDist C k₁ := by
  classical
  rcases lt_or_ge C.encard (k₂ : ℕ∞) with hlt | hle
  · rw [kHashDist_eq_zero_of_lt_encard hlt]; exact Nat.zero_le _
  · obtain ⟨S₁, hS₁, hcard₁, hdist₁⟩ :=
      exists_finset_card_eq_jointHashDist_eq_kHashDist ((Nat.cast_le.mpr hk).trans hle)
    have hdiff : (k₂ - k₁ : ℕ∞) ≤ (C \ (S₁ : Set (ι → α))).encard := by
      rcases C.infinite_or_finite with hinf | hfin
      · rw [Set.Infinite.encard_eq (hinf.sdiff S₁.finite_toSet)]; exact le_top
      · have hnc : k₂ ≤ C.ncard := by rwa [← hfin.cast_ncard_eq, Nat.cast_le] at hle
        rw [← hfin.sdiff.cast_ncard_eq, Set.ncard_sdiff hS₁ S₁.finite_toSet,
          Set.ncard_coe_finset, hcard₁]
        exact_mod_cast (by omega : k₂ - k₁ ≤ C.ncard - k₁)
    obtain ⟨T, hTC, hTcard⟩ := exists_finset_subset_card_eq_of_le_encard hdiff
    have hdisj : Disjoint S₁ T := Finset.disjoint_left.mpr fun _ _ hxT ↦ (hTC hxT).2 ‹_›
    have hsub₂ : ((S₁ ∪ T : Finset (ι → α)) : Set (ι → α)) ⊆ C := by
      rw [Finset.coe_union]; exact Set.union_subset hS₁ fun _ hx ↦ (hTC hx).1
    have hcard₂ : (S₁ ∪ T).card = k₂ := by
      rw [Finset.card_union_of_disjoint hdisj, hcard₁, hTcard]; omega
    calc kHashDist C k₂ ≤ jointHashDist (S₁ ∪ T) := kHashDist_le hsub₂ hcard₂
      _ ≤ jointHashDist S₁ := jointHashDist_mono Finset.subset_union_left
      _ = kHashDist C k₁ := hdist₁

/-- The $0$-hash distance of any code is the block length `Fintype.card ι`. -/
@[simp, grind =]
theorem kHashDist_zero (C : Set (ι → α)) : kHashDist C 0 = Fintype.card ι := by
  refine le_antisymm (kHashDist_le_card C 0) ?_
  rw [le_kHashDist_iff (by simp)]
  intro S _ hcard; rw [Finset.card_eq_zero.mp hcard, jointHashDist_empty]

/-- The $1$-hash distance of any nonempty code is the block length `Fintype.card ι`. -/
theorem kHashDist_one {C : Set (ι → α)} (hC : C.Nonempty) :
    kHashDist C 1 = Fintype.card ι := by
  refine le_antisymm (kHashDist_le_card C 1) ?_
  rw [le_kHashDist_iff (Set.one_le_encard_iff_nonempty.mpr hC)]
  intro S _ hcard; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [jointHashDist_singleton]

/-- If the alphabet has fewer than `k` symbols, then every code has `kHashDist C k = 0`. -/
theorem kHashDist_eq_zero_of_card_lt [Fintype α] (C : Set (ι → α)) {k : ℕ}
    (hk : Fintype.card α < k) : kHashDist C k = 0 := by
  rcases lt_or_ge C.encard (k : ℕ∞) with hlt | hle
  · exact kHashDist_eq_zero_of_lt_encard hlt
  · obtain ⟨S, _, hScard, hdist⟩ := exists_finset_card_eq_jointHashDist_eq_kHashDist hle
    exact hdist ▸ jointHashDist_eq_zero_of_card_gt (hScard ▸ hk)

/-- Unconditional equivalence between $2$-hash distance and minimum Hamming distance. -/
theorem kHashDist_two_eq_hammingMinDist [DecidableEq α] (C : Set (ι → α)) :
    kHashDist C 2 = C.hammingMinDist := by
  classical
  rw [kHashDist_def, Set.hammingMinDist_def]
  congr 1; ext d; constructor
  · rintro ⟨S, hSC, hcard, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨x, hSC (by simp), y, hSC (by simp), hxy,
      (jointHashDist_pair_eq_hammingDist hxy).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨{x, y}, ?_, Finset.card_pair hxy, jointHashDist_pair_eq_hammingDist hxy⟩
    intro z hz; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption

/-- A finite code with `k ≤ C.ncard` has minimum $k$-hash distance at least `1` iff its
finset is a `k`-perfect hash family. -/
theorem one_le_kHashDist_iff_isPerfectHashFamily {C : Set (ι → α)} [Fintype C] {k : ℕ}
    (hk : k ≤ C.ncard) :
    1 ≤ kHashDist C k ↔ IsPerfectHashFamily C.toFinset k := by
  rw [le_kHashDist_iff_of_le_ncard hk, isPerfectHashFamily_iff_forall_jointHashDist_pos]
  exact ⟨fun h S hS hcard ↦ h S (by simpa [Set.coe_toFinset] using Finset.coe_subset.mpr hS) hcard,
    fun h S hS hcard ↦ h S (fun _ hx ↦ Set.mem_toFinset.mpr (hS hx)) hcard⟩

/-- Finite-set version of `PaperLib.HashFamily.one_le_kHashDist_iff_isPerfectHashFamily`
assuming `[Finite C]`. -/
theorem one_le_kHashDist_iff_isPerfectHashFamily_of_finite {C : Set (ι → α)} [Finite C] {k : ℕ}
    (hk : k ≤ C.ncard) :
    1 ≤ kHashDist C k ↔ IsPerfectHashFamily (Set.toFinite C).toFinset k := by
  rw [le_kHashDist_iff_of_le_ncard hk, isPerfectHashFamily_iff_forall_jointHashDist_pos]
  exact ⟨fun h S hS hcard ↦
      h S (by simpa [Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hS) hcard,
    fun h S hS hcard ↦ h S (fun _ hx ↦ (Set.Finite.mem_toFinset _).mpr (hS hx)) hcard⟩

end KHashDist

/-- `Finset` specialization of `PaperLib.HashFamily.one_le_kHashDist_iff_isPerfectHashFamily`. -/
theorem one_le_kHashDist_coe_iff_isPerfectHashFamily {ι α : Type*} [Fintype ι]
    (F : Finset (ι → α)) {k : ℕ} (hk : k ≤ F.card) :
    1 ≤ kHashDist (F : Set (ι → α)) k ↔ IsPerfectHashFamily F k := by
  have hk' : (k : ℕ∞) ≤ (F : Set (ι → α)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hk
  rw [le_kHashDist_iff hk', isPerfectHashFamily_iff_forall_jointHashDist_pos]
  simp only [Finset.coe_subset, Nat.succ_le_iff]

section KHashDistSymm

variable {ι α β κ : Type*} [Fintype ι]

private lemma kHashDist_image_of_inj {κ γ : Type*} [Fintype κ] [DecidableEq (κ → γ)]
    (φ : (ι → α) → (κ → γ)) (hφ : Function.Injective φ)
    (hdist : ∀ S : Finset (ι → α), jointHashDist (S.image φ) = jointHashDist S)
    (C : Set (ι → α)) (k : ℕ) : kHashDist (φ '' C) k = kHashDist C k := by
  classical
  rw [kHashDist_def, kHashDist_def]; congr 1; ext d; constructor
  · rintro ⟨T, hTC, hTcard, rfl⟩
    choose g hgC hgEq using fun y (hy : y ∈ T) ↦ hTC (Finset.mem_coe.mpr hy)
    let S : Finset (ι → α) := T.attach.image fun y ↦ g y.1 y.2
    have hST : S.image φ = T := by
      ext y; simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by subst h; rw [hgEq z hz]; exact hz,
        fun hy ↦ ⟨g y hy, ⟨y, hy, rfl⟩, hgEq y hy⟩⟩
    have hSC : (S : Set (ι → α)) ⊆ C := fun _ hm ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨⟨y, hy⟩, _, rfl⟩; exact hgC y hy
    have hScard : S.card = k := by
      have h1 := Finset.card_image_of_injective S hφ; rw [hST, hTcard] at h1; exact h1.symm
    exact ⟨S, hSC, hScard, ((congrArg jointHashDist hST.symm).trans (hdist S)).symm⟩
  · rintro ⟨S, hSC, hScard, rfl⟩
    exact ⟨S.image φ, by rw [Finset.coe_image]; exact Set.image_mono hSC,
      (Finset.card_image_of_injective S hφ).trans hScard, hdist S⟩

/-- Coordinate relabeling preserves `PaperLib.HashFamily.kHashDist`. -/
theorem kHashDist_image_coordEquiv [Fintype κ] (e : κ ≃ ι) (C : Set (ι → α)) (k : ℕ) :
    kHashDist ((fun x : ι → α ↦ x ∘ e) '' C) k = kHashDist C k := by
  classical
  exact kHashDist_image_of_inj (· ∘ e) e.surjective.injective_comp_right
    (jointHashDist_image_coordEquiv e) C k

/-- Applying coordinatewise symbol injections preserves `PaperLib.HashFamily.kHashDist`. -/
theorem kHashDist_image_symbolInj (f : ι → α → β) (hf : ∀ i, Function.Injective (f i))
    (C : Set (ι → α)) (k : ℕ) :
    kHashDist ((fun x i ↦ f i (x i)) '' C) k = kHashDist C k := by
  classical
  exact kHashDist_image_of_inj (fun x i ↦ f i (x i))
    (fun _ _ hxy ↦ funext fun i ↦ hf i (congrFun hxy i))
    (jointHashDist_image_symbolInj f hf) C k

/-- Coordinatewise multiplication by nonzero scalars preserves
`PaperLib.HashFamily.kHashDist`. -/
theorem kHashDist_image_coordScale {F : Type*} [GroupWithZero F] (u : ι → F)
    (hu : ∀ i, u i ≠ 0) (C : Set (ι → F)) (k : ℕ) :
    kHashDist ((fun x i ↦ u i * x i) '' C) k = kHashDist C k :=
  kHashDist_image_symbolInj (fun i a ↦ u i * a) (fun i ↦ mul_right_injective₀ (hu i)) C k

/-- Coordinatewise translation preserves `PaperLib.HashFamily.kHashDist`. -/
theorem kHashDist_image_add {A : Type*} [AddGroup A] (v : ι → A) (C : Set (ι → A)) (k : ℕ) :
    kHashDist ((fun x ↦ v + x) '' C) k = kHashDist C k :=
  kHashDist_image_symbolInj (fun i a ↦ v i + a) (fun i ↦ add_right_injective (v i)) C k

end KHashDistSymm

section AdditiveCode

/-- For any additive code `C` with `1 ≤ k` and `(k : ℕ∞) ≤ (C : Set _).encard`, the minimum
$k$-hash distance `kHashDist (C : Set _) k` is attained at a `k`-element subset of `C` containing
`0`. -/
theorem exists_kHashDist_zero_mem_of_le_encard {ι A : Type*} [Fintype ι] [AddGroup A]
    (C : AddSubgroup (ι → A)) {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℕ∞) ≤ (C : Set (ι → A)).encard) :
    ∃ S : Finset (ι → A), (S : Set (ι → A)) ⊆ C ∧ (0 : ι → A) ∈ S ∧ S.card = k ∧
      jointHashDist S = kHashDist (C : Set (ι → A)) k := by
  classical
  obtain ⟨S₀, hS₀C, hS₀card, hS₀dist⟩ := exists_finset_card_eq_jointHashDist_eq_kHashDist hk
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hS₀card ▸ hk1)
  have hx₀C : x₀ ∈ C := hS₀C hx₀
  refine ⟨S₀.image (fun x ↦ -x₀ + x), ?_, Finset.mem_image.mpr ⟨x₀, hx₀, neg_add_cancel x₀⟩,
    ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact C.add_mem (C.neg_mem hx₀C) (hS₀C hx)
  · rw [Finset.card_image_of_injective S₀ (fun _ _ h ↦ add_left_cancel h), hS₀card]
  · rw [← hS₀dist]
    exact jointHashDist_image_symbolInj (fun i a ↦ -x₀ i + a)
      (fun i ↦ add_right_injective (-x₀ i)) S₀

/-- For any additive code `C` with `1 ≤ k ≤ Nat.card C`, the minimum $k$-hash distance
`kHashDist (C : Set _) k` is attained at a `k`-element subset of `C` containing `0`. -/
theorem exists_kHashDist_zero_mem {ι A : Type*} [Fintype ι] [AddGroup A]
    (C : AddSubgroup (ι → A)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Nat.card C) :
    ∃ S : Finset (ι → A), (S : Set (ι → A)) ⊆ C ∧ (0 : ι → A) ∈ S ∧ S.card = k ∧
      jointHashDist S = kHashDist (C : Set (ι → A)) k := by
  have hfin : Finite C := Nat.finite_of_card_ne_zero (lt_of_lt_of_le hk1 hk).ne'
  have hk' : (k : ℕ∞) ≤ (C : Set (ι → A)).encard := by
    rw [← (Set.finite_coe_iff.mp hfin).cast_ncard_eq, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    exact Nat.cast_le.mpr hk
  exact exists_kHashDist_zero_mem_of_le_encard C hk1 hk'

end AdditiveCode

/-! ### Maclaurin's inequality and the Bassalygo $k$-tuple averaging upper bound -/

section MaclaurinAndBassalygo

private def esymmSum {α : Type*} (s : Finset α) (k : ℕ) (x : α → ℝ) : ℝ :=
  ∑ S ∈ s.powersetCard k, ∏ u ∈ S, x u

private lemma esymmSum_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (n : ℕ) (x : α → ℝ) :
    esymmSum (insert a s) (n + 1) x = esymmSum s (n + 1) x + x a * esymmSum s n x := by
  rw [esymmSum, Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · have hinj : Set.InjOn (insert a) ((s.powersetCard n : Finset (Finset α)) : Set (Finset α)) :=
      fun R₁ hR₁ R₂ hR₂ hEq ↦ by
        have ha₁ : a ∉ R₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hR₁).1 h)
        have ha₂ : a ∉ R₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hR₂).1 h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) hEq
    rw [Finset.sum_image hinj, esymmSum, esymmSum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun R hR ↦
      Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hR).1 h)
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂; rcases Finset.mem_image.mp hT₂ with ⟨R, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_insert_self a R))

private lemma exists_lt_gt_of_sum_sub_eq_zero {α : Type*} [Fintype α] {x : α → ℝ} {μ : ℝ}
    (hsum : ∑ a : α, x a = (Fintype.card α : ℝ) * μ) (hne : ∃ a : α, x a ≠ μ) :
    (∃ a : α, x a < μ) ∧ (∃ b : α, μ < x b) := by
  have hdiff : ∑ a : α, (x a - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, sub_self]
  constructor
  · by_contra hall; push Not at hall
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_nonneg.mpr (hall a)).mp hdiff
    obtain ⟨a, ha⟩ := hne; exact ha (sub_eq_zero.mp (h0 a (Finset.mem_univ a)))
  · by_contra hall; push Not at hall
    have hneg : ∑ a : α, (μ - x a) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_nonneg.mpr (hall a)).mp hneg
    obtain ⟨a, ha⟩ := hne; exact ha (sub_eq_zero.mp (h0 a (Finset.mem_univ a))).symm

private lemma esymmSum_le_const_aux {α : Type*} [Fintype α]
    (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (hq : 1 ≤ Fintype.card α) :
    ∀ (m : ℕ) (x : α → ℝ), (∀ a, 0 ≤ x a) → ∑ a, x a = M →
      (by classical exact (Finset.univ.filter fun a ↦ x a ≠ M / Fintype.card α).card) ≤ m →
      esymmSum Finset.univ k x ≤
        (Nat.choose (Fintype.card α) k : ℝ) * (M / Fintype.card α) ^ k := by
  classical
  set μ : ℝ := M / Fintype.card α
  have hμ : 0 ≤ μ := div_nonneg hM (Nat.cast_nonneg _)
  have hq_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq
  have hq_mul : (Fintype.card α : ℝ) * μ = M := mul_div_cancel₀ _ hq_pos.ne'
  intro m
  induction m with
  | zero =>
    intro x _ _ hm
    have hconst : ∀ a : α, x a = μ := fun a ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun a ↦ x a ≠ μ).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩⟩
      omega
    rw [esymmSum, Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.prod_congr rfl fun a _ ↦ hconst a, Finset.prod_const,
        (Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  | succ m ih =>
    intro x hx hsum hm
    by_cases hzero : (Finset.univ.filter fun a ↦ x a ≠ μ).card = 0
    · exact ih x hx hsum (by omega)
    · obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_lt_gt_of_sum_sub_eq_zero
        (hsum.trans hq_mul.symm) ⟨a0, (Finset.mem_filter.mp ha0).2⟩
      have hab : a ≠ b := fun h ↦ by subst h; linarith
      let x' : α → ℝ := Function.update (Function.update x a μ) b (x a + x b - μ)
      have hx'_a : x' a = μ := by simp [x', hab]
      have hx'_b : x' b = x a + x b - μ := by simp [x']
      have hx'_other : ∀ u, u ≠ a → u ≠ b → x' u = x u := fun u hua hub ↦ by simp [x', hua, hub]
      have hx'_nonneg : ∀ u, 0 ≤ x' u := fun u ↦ by
        by_cases hub : u = b
        · subst hub; rw [hx'_b]; have := hx a; linarith
        · by_cases hua : u = a
          · subst hua; rw [hx'_a]; exact hμ
          · rw [hx'_other u hua hub]; exact hx u
      have hx'_sum : ∑ u, x' u = M := by
        have hdiff : ∑ u : α, x' u - ∑ u : α, x u = 0 := by
          rw [← Finset.sum_sub_distrib]
          have hsub : ∀ u ∈ (Finset.univ : Finset α), u ∉ ({a, b} : Finset α) → x' u - x u = 0 :=
            fun u _ hu ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              rw [hx'_other u hu.1 hu.2, sub_self]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α)) hsub,
            Finset.sum_pair hab, hx'_a, hx'_b]; ring
        linarith
      have hcard_lt :
          (Finset.univ.filter fun u ↦ x' u ≠ μ).card <
            (Finset.univ.filter fun u ↦ x u ≠ μ).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          by_cases hua : u = a
          · subst hua; exact absurd hx'_a hu
          · by_cases hub : u = b
            · subst hub; exact hb.ne'
            · rwa [hx'_other u hua hub] at hu
        · exact (by simp [hx'_a] : a ∉ Finset.univ.filter fun u ↦ x' u ≠ μ)
            (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.ne⟩)
      have hstep : esymmSum Finset.univ k x ≤ esymmSum Finset.univ k x' := by
        cases k with
        | zero => simp [esymmSum]
        | succ k₁ =>
          cases k₁ with
          | zero =>
            rw [show (0 + 1 : ℕ) = 1 from rfl, esymmSum, esymmSum, Finset.powersetCard_one]
            simp [hsum, hx'_sum]
          | succ n =>
            let t : Finset α := (Finset.univ.erase a).erase b
            have hat : a ∉ t := fun h ↦ Finset.notMem_erase a _ (Finset.mem_of_mem_erase h)
            have hbt : b ∉ t := Finset.notMem_erase b _
            have hat' : a ∉ insert b t := by simp [hab, hat]
            have huniv : Finset.univ = insert a (insert b t) := by
              ext u; simp only [t, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
            have hcongr : ∀ j, esymmSum t j x' = esymmSum t j x := fun j ↦
              Finset.sum_congr rfl fun _ hS ↦ Finset.prod_congr rfl fun u hu ↦ by
                have hut := (Finset.mem_powersetCard.mp hS).1 hu
                exact hx'_other u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hut))
                  (Finset.ne_of_mem_erase hut)
            have hexp : ∀ y : α → ℝ, esymmSum (insert a (insert b t)) (n + 2) y =
                esymmSum t (n + 2) y + (y a + y b) * esymmSum t (n + 1) y +
                  (y a * y b) * esymmSum t n y := fun y ↦ by
              rw [esymmSum_insert hat' (n + 1) y, esymmSum_insert hbt (n + 1) y,
                esymmSum_insert hbt n y]; ring
            rw [huniv, hexp x, hexp x', hcongr (n + 2), hcongr (n + 1), hcongr n]
            have hsum_pair : x' a + x' b = x a + x b := by rw [hx'_a, hx'_b]; ring
            have hprod_pair : x a * x b ≤ x' a * x' b := by rw [hx'_a, hx'_b]; nlinarith
            have he_nonneg : 0 ≤ esymmSum t n x :=
              Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun u _ ↦ hx u
            rw [hsum_pair]; gcongr
      exact hstep.trans (ih x' hx'_nonneg hx'_sum (by omega))

private lemma sum_powersetCard_prod_le_aux {α : Type*} [Fintype α] (k : ℕ) (c : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) {M : ℝ} (hM : ∑ a, c a = M) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∏ a ∈ S, c a ≤
      (Nat.choose (Fintype.card α) k : ℝ) * (M / Fintype.card α) ^ k := by
  classical
  have hM_nonneg : 0 ≤ M := hM ▸ Finset.sum_nonneg fun a _ ↦ hc a
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hcard0 | hq
  · cases k with
    | zero => simp
    | succ k' =>
      have hpe : (Finset.univ : Finset α).powersetCard (k' + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, hcard0]; omega)
      rw [hpe, Finset.sum_empty, hcard0, Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
  · exact esymmSum_le_const_aux k M hM_nonneg hq (Fintype.card α) c hc hM
      ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

private lemma sum_ite_isKHashed_eq_sum_prod {ι α : Type*} [Fintype α]
    (C : Finset (ι → α)) (k : ℕ) (i : ι) :
    (∑ S ∈ C.powersetCard k,
        @ite ℕ (IsKHashed i (S : Set (ι → α))) (Classical.propDecidable _) 1 0) =
      ∑ A ∈ (Finset.univ : Finset α).powersetCard k,
        ∏ a ∈ A, (@Finset.filter (ι → α) (fun x ↦ x i = a) (Classical.decPred _) C).card := by
  classical
  let Good : Finset (Finset (ι → α)) :=
    @Finset.filter (Finset (ι → α))
      (fun S ↦ IsKHashed i (S : Set (ι → α))) (Classical.decPred _) (C.powersetCard k)
  let img : Finset (ι → α) → Finset α := fun S ↦ S.image fun x ↦ x i
  have hsum_good :
      (∑ S ∈ C.powersetCard k,
        @ite ℕ (IsKHashed i (S : Set (ι → α))) (Classical.propDecidable _) 1 0) =
          Good.card := by
    rw [Finset.card_filter]
  have himg : ∀ S ∈ Good, img S ∈ (Finset.univ : Finset α).powersetCard k := fun S hS ↦ by
    have hS' := Finset.mem_filter.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injOn hS'.2).trans (Finset.mem_powersetCard.mp hS'.1).2⟩
  rw [hsum_good, Finset.card_eq_sum_card_fiberwise (f := img) (s := Good)
    (t := (Finset.univ : Finset α).powersetCard k) himg]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
  let t : α → Finset (ι → α) := fun a ↦ C.filter fun y ↦ y i = a
  have hpi_card : (A.pi t).card = ∏ a ∈ A,
      (@Finset.filter (ι → α) (fun x ↦ x i = a) (Classical.decPred _) C).card := by
    rw [Finset.card_pi]
  rw [← hpi_card]
  refine (Finset.card_bij (fun f _ ↦ A.attach.image fun a ↦ f a.1 a.2) ?_ ?_ ?_).symm
  · intro f hf
    rw [Finset.mem_pi] at hf
    have hf_inj : Function.Injective (fun a : A ↦ f a.1 a.2) := fun a₁ a₂ hEq ↦
      Subtype.ext <| (Finset.mem_filter.mp (hf a₁.1 a₁.2)).2.symm.trans
        ((congrFun hEq i).trans (Finset.mem_filter.mp (hf a₂.1 a₂.2)).2)
    have hSC : (A.attach.image fun a ↦ f a.1 a.2) ⊆ C := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (Finset.mem_filter.mp (hf a.1 a.2)).1
    have hSk : IsKHashed i ((A.attach.image fun a ↦ f a.1 a.2 : Finset (ι → α)) :
        Set (ι → α)) := fun x hx y hy hxy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a₂, _, rfl⟩
      have ha : a₁ = a₂ := Subtype.ext <| (Finset.mem_filter.mp (hf a₁.1 a₁.2)).2.symm.trans
        (hxy.trans (Finset.mem_filter.mp (hf a₂.1 a₂.2)).2)
      rw [ha]
    have himg_eq : img (A.attach.image fun a ↦ f a.1 a.2) = A := by
      ext b; simp only [img, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨a, haA, rfl⟩, h⟩ ↦ by
          rw [← h, (Finset.mem_filter.mp (hf a haA)).2]; exact haA,
        fun hbA ↦ ⟨f b hbA, ⟨b, hbA, rfl⟩, (Finset.mem_filter.mp (hf b hbA)).2⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hSC, (Finset.card_image_of_injective _ hf_inj).trans (by rw [Finset.card_attach, hAcard])⟩,
      hSk⟩, himg_eq⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [Finset.mem_pi] at hf₁ hf₂
    funext a ha
    have hmem : f₁ a ha ∈ A.attach.image (fun b ↦ f₂ b.1 b.2) := by
      rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_attach A ⟨a, ha⟩)
    rcases Finset.mem_image.mp hmem with ⟨b, _, hb_eq⟩
    have hba : b.1 = a := (Finset.mem_filter.mp (hf₂ b.1 b.2)).2.symm.trans
      ((congrFun hb_eq i).trans (Finset.mem_filter.mp (hf₁ a ha)).2)
    subst hba; exact hb_eq.symm
  · intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hSgood := Finset.mem_filter.mp hS'.1
    choose f hfS hfi using fun a (ha : a ∈ A) ↦ Finset.mem_image.mp (hS'.2 ▸ ha)
    refine ⟨f, Finset.mem_pi.mpr fun a ha ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_powersetCard.mp hSgood.1).1 (hfS a ha), hfi a ha⟩, ?_⟩
    ext x; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ hfS a ha, fun hxS ↦
      ⟨x i, hS'.2 ▸ Finset.mem_image_of_mem _ hxS,
        hSgood.2 (hfS (x i) (hS'.2 ▸ Finset.mem_image_of_mem _ hxS)) hxS
          (hfi (x i) (hS'.2 ▸ Finset.mem_image_of_mem _ hxS))⟩⟩

private lemma kHashDist_mul_choose_mul_pow_le {ι α : Type*} [Fintype ι] [Fintype α]
    (C : Finset (ι → α)) (k : ℕ) :
    (kHashDist (C : Set (ι → α)) k : ℝ) * (Nat.choose C.card k : ℝ) *
        (Fintype.card α : ℝ) ^ k ≤
      (Fintype.card ι : ℝ) * (Nat.choose (Fintype.card α) k : ℝ) * (C.card : ℝ) ^ k := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hq0 | hq
  · cases k with
    | zero => simp
    | succ k' =>
      rw [hq0, Nat.choose_eq_zero_of_lt (by omega : 0 < k' + 1)]; norm_num
  · have hd_le : ∀ S ∈ C.powersetCard k,
        kHashDist (C : Set (ι → α)) k ≤ jointHashDist S := fun S hS ↦
      kHashDist_le (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS).1)
        (Finset.mem_powersetCard.mp hS).2
    have hsum_nat :
        kHashDist (C : Set (ι → α)) k * Nat.choose C.card k ≤
          ∑ S ∈ C.powersetCard k, jointHashDist S := by
      calc kHashDist (C : Set (ι → α)) k * Nat.choose C.card k
          = ∑ _S ∈ C.powersetCard k, kHashDist (C : Set (ι → α)) k := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ C.powersetCard k, jointHashDist S := Finset.sum_le_sum hd_le
    have h1 : ∀ S : Finset (ι → α), jointHashDist S =
        ∑ i : ι, @ite ℕ (IsKHashed i (S : Set (ι → α)))
          (Classical.propDecidable _) 1 0 := fun S ↦ by
      rw [jointHashDist_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : Set.InjOn (fun x ↦ x i) (S : Set (ι → α)) <;>
        simp [IsKHashed, h]
    have hcoord_sum : ∀ i : ι,
        ((∑ S ∈ C.powersetCard k, @ite ℕ (IsKHashed i (S : Set (ι → α)))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) ≤
          (Nat.choose (Fintype.card α) k : ℝ) * ((C.card : ℝ) / Fintype.card α) ^ k := fun i ↦ by
      rw [sum_ite_isKHashed_eq_sum_prod C k i, Nat.cast_sum]
      simp only [Nat.cast_prod]
      refine sum_powersetCard_prod_le_aux k
        (fun a ↦ ((@Finset.filter (ι → α) (fun x ↦ x i = a)
          (Classical.decPred _) C).card : ℝ)) (fun _ ↦ Nat.cast_nonneg _) ?_
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : ι → α ↦ x i)
        (s := C) (t := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.mem_univ _)
      have hfib' : (∑ a : α, (@Finset.filter (ι → α) (fun x ↦ x i = a)
          (Classical.decPred _) C).card) = C.card := by
        convert hfib.symm using 2
      exact_mod_cast hfib'
    have hreal :
        (kHashDist (C : Set (ι → α)) k : ℝ) * (Nat.choose C.card k : ℝ) ≤
          (Fintype.card ι : ℝ) * (Nat.choose (Fintype.card α) k : ℝ) *
            ((C.card : ℝ) / Fintype.card α) ^ k := by
      have hreal0 :
          (kHashDist (C : Set (ι → α)) k : ℝ) * (Nat.choose C.card k : ℝ) ≤
            ∑ i : ι, ((∑ S ∈ C.powersetCard k, @ite ℕ (IsKHashed i (S : Set (ι → α)))
              (Classical.propDecidable _) 1 0 : ℕ) : ℝ) := by
        have hswap :
            kHashDist (C : Set (ι → α)) k * Nat.choose C.card k ≤
              ∑ i : ι, ∑ S ∈ C.powersetCard k, @ite ℕ (IsKHashed i (S : Set (ι → α)))
                (Classical.propDecidable _) 1 0 := by
          calc kHashDist (C : Set (ι → α)) k * Nat.choose C.card k
              ≤ ∑ S ∈ C.powersetCard k, jointHashDist S := hsum_nat
            _ = ∑ S ∈ C.powersetCard k, ∑ i : ι,
                  @ite ℕ (IsKHashed i (S : Set (ι → α)))
                    (Classical.propDecidable _) 1 0 :=
                Finset.sum_congr rfl fun S _ ↦ h1 S
            _ = ∑ i : ι, ∑ S ∈ C.powersetCard k,
                  @ite ℕ (IsKHashed i (S : Set (ι → α)))
                    (Classical.propDecidable _) 1 0 := Finset.sum_comm
        exact_mod_cast hswap
      calc (kHashDist (C : Set (ι → α)) k : ℝ) * (Nat.choose C.card k : ℝ)
          ≤ ∑ i : ι, ((∑ S ∈ C.powersetCard k, @ite ℕ (IsKHashed i (S : Set (ι → α)))
              (Classical.propDecidable _) 1 0 : ℕ) : ℝ) := hreal0
        _ ≤ ∑ _i : ι, (Nat.choose (Fintype.card α) k : ℝ) *
              ((C.card : ℝ) / Fintype.card α) ^ k := Finset.sum_le_sum fun i _ ↦ hcoord_sum i
        _ = (Fintype.card ι : ℝ) * (Nat.choose (Fintype.card α) k : ℝ) *
              ((C.card : ℝ) / Fintype.card α) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    have hq_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (by exact_mod_cast hq) k
    rw [div_pow] at hreal
    simpa only [mul_assoc, div_mul_cancel₀ _ hq_pos.ne'] using
      mul_le_mul_of_nonneg_right hreal hq_pos.le

end MaclaurinAndBassalygo

section BassalygoBounds

/-- **Maclaurin's elementary symmetric polynomial inequality on the nonnegative simplex**:
if `0 ≤ c a` for all `a : α` and `∑ a, c a = M`, then
`∑ S ∈ univ.powersetCard k, ∏ a ∈ S, c a ≤ Nat.choose (card α) k * (M / card α) ^ k`. -/
theorem sum_powersetCard_prod_le_choose {α : Type*} [Fintype α] (k : ℕ) (c : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) {M : ℝ} (hM : ∑ a, c a = M) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard k, ∏ a ∈ S, c a ≤
      (Nat.choose (Fintype.card α) k : ℝ) * (M / Fintype.card α) ^ k :=
  sum_powersetCard_prod_le_aux k c hc hM

/-- **Bassalygo $k$-tuple averaging upper bound**: for any finite code `C ⊆ ι → α` with
`k ≤ C.card` and `1 ≤ Fintype.card α`,
`d_k(C) * Nat.choose C.card k ≤ card ι * Nat.choose (card α) k * (C.card / card α) ^ k`. -/
theorem kHashDist_mul_choose_le {ι α : Type*} [Fintype ι] [Fintype α]
    (C : Finset (ι → α)) {k : ℕ} (hk : k ≤ C.card) (hq : 1 ≤ Fintype.card α) :
    (kHashDist (C : Set (ι → α)) k : ℝ) * (Nat.choose C.card k : ℝ) ≤
      (Fintype.card ι : ℝ) * (Nat.choose (Fintype.card α) k : ℝ) *
        ((C.card : ℝ) / Fintype.card α) ^ k := by
  have hchoose_pos : (0 : ℝ) < Nat.choose C.card k := by exact_mod_cast Nat.choose_pos hk
  have hq_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k := pow_pos (by exact_mod_cast hq) k
  have havg :
      (kHashDist (C : Set (ι → α)) k : ℝ) ≤
        ((Fintype.card ι : ℝ) * (Nat.choose (Fintype.card α) k : ℝ) *
          ((C.card : ℝ) / Fintype.card α) ^ k) / (Nat.choose C.card k : ℝ) := by
    rw [le_div_iff₀ hchoose_pos, div_pow, mul_div_assoc', le_div_iff₀ hq_pos]
    exact kHashDist_mul_choose_mul_pow_le C k
  exact (le_div_iff₀ hchoose_pos).mp havg

end BassalygoBounds

/-! ### Specialization to $q = k = 3$ and asymptotic rate zero for $\delta_3 > 2 / 9$ -/

section TernaryThreshold

/-- Exact integer form of the Bassalygo bound for `q = k = 3`: for any finite code
`C ⊆ ι → α` over a `3`-element alphabet with `3 ≤ C.card`,
`kHashDist (C : Set (ι → α)) 3 * 9 * (C.card - 1) * (C.card - 2) ≤`
`2 * Fintype.card ι * C.card ^ 2`. -/
theorem kHashDist_three_le_two_ninths {ι α : Type*} [Fintype ι] [Fintype α]
    (C : Finset (ι → α)) (hq : Fintype.card α = 3) (hC : 3 ≤ C.card) :
    kHashDist (C : Set (ι → α)) 3 * 9 * (C.card - 1) * (C.card - 2) ≤
      2 * Fintype.card ι * C.card ^ 2 := by
  have hbass := kHashDist_mul_choose_le C hC (by omega : 1 ≤ Fintype.card α)
  rw [hq] at hbass
  have hch3 : Nat.choose 3 3 = 1 := by decide
  have hchC : 6 * Nat.choose C.card 3 = C.card * (C.card - 1) * (C.card - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose C.card 3
    have h3f : Nat.factorial 3 = 6 := by decide
    have hdesc_val : C.card.descFactorial 3 = C.card * (C.card - 1) * (C.card - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [h3f, hdesc_val] at hdesc; linarith
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  have hchC_real :
      (C.card : ℝ) * ((C.card - 1 : ℕ) : ℝ) * ((C.card - 2 : ℕ) : ℝ) =
        6 * (Nat.choose C.card 3 : ℝ) := by exact_mod_cast hchC.symm
  rw [hch3] at hbass
  have hdiv :
      (kHashDist (C : Set (ι → α)) 3 : ℝ) * 9 * ((C.card - 1 : ℕ) : ℝ) *
        ((C.card - 2 : ℕ) : ℝ) ≤ 2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
    have hle :
        ((kHashDist (C : Set (ι → α)) 3 : ℝ) * 9 * ((C.card - 1 : ℕ) : ℝ) *
          ((C.card - 2 : ℕ) : ℝ)) * (C.card : ℝ) ≤
          (2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2) * (C.card : ℝ) := by
      norm_num at hbass; nlinarith
    exact le_of_mul_le_mul_right hle hCpos
  exact_mod_cast hdiv

/-- Real ratio form of `PaperLib.HashFamily.kHashDist_three_le_two_ninths`. -/
theorem kHashDist_three_div_le_two_ninths {ι α : Type*} [Fintype ι] [Fintype α]
    (C : Finset (ι → α)) (hq : Fintype.card α = 3) (hn : 0 < Fintype.card ι) (hC : 3 ≤ C.card) :
    (kHashDist (C : Set (ι → α)) 3 : ℝ) / (Fintype.card ι : ℝ) ≤
      (2 / 9 : ℝ) * ((C.card : ℝ) ^ 2 / (((C.card : ℝ) - 1) * ((C.card : ℝ) - 2))) := by
  have hint :
      (kHashDist (C : Set (ι → α)) 3 : ℝ) * 9 * ((C.card : ℝ) - 1) * ((C.card : ℝ) - 2) ≤
        2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
    have hnat :
        (kHashDist (C : Set (ι → α)) 3 : ℝ) * 9 * ((C.card - 1 : ℕ) : ℝ) *
          ((C.card - 2 : ℕ) : ℝ) ≤ 2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by
      exact_mod_cast kHashDist_three_le_two_ninths C hq hC
    rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_two] at hnat
  have hn_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hC3 : (3 : ℝ) ≤ C.card := by exact_mod_cast hC
  have h1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by linarith
  have h2_pos : (0 : ℝ) < (C.card : ℝ) - 2 := by linarith
  rw [div_le_iff₀ hn_pos]
  have h1 :
      (kHashDist (C : Set (ι → α)) 3 : ℝ) ≤
        (2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2) /
          (9 * (((C.card : ℝ) - 1) * ((C.card : ℝ) - 2))) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 :
      (2 * (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2) /
          (9 * (((C.card : ℝ) - 1) * ((C.card : ℝ) - 2))) =
        (2 / 9 : ℝ) * ((C.card : ℝ) ^ 2 / (((C.card : ℝ) - 1) * ((C.card : ℝ) - 2))) *
          (Fintype.card ι : ℝ) := by
    field_simp [h1_pos.ne', h2_pos.ne']
  exact h1.trans_eq h2

/-- For `q = k = 3`, any sequence of ternary codes with asymptotic relative $3$-hash distance
`δ₃ > 2 / 9` has asymptotic rate `0`. -/
theorem tendsto_logb_card_div_eq_zero_of_two_ninths_lt
    (C : ∀ n : ℕ, Finset (Fin n → Fin 3)) {δ₃ : ℝ} (hδ : 2 / 9 < δ₃)
    (hdist : ∀ᶠ (n : ℕ) in Filter.atTop,
      δ₃ * (n : ℝ) ≤ (kHashDist (C n : Set (Fin n → Fin 3)) 3 : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 3 (C n).card / (n : ℝ)) Filter.atTop (nhds 0) := by
  let B : ℝ := max 3 (27 * δ₃ / (9 * δ₃ - 2))
  have hB3 : 3 ≤ B := le_max_left _ _
  have hBound : ∀ᶠ n in Filter.atTop, 1 ≤ n ∧ ((C n).card : ℝ) ≤ B := by
    filter_upwards [hdist, Filter.eventually_ge_atTop 1] with n hn_dist hn1
    refine ⟨hn1, ?_⟩
    by_cases hC3 : 3 ≤ (C n).card
    · have hint :
          (kHashDist (C n : Set (Fin n → Fin 3)) 3 : ℝ) * 9 * (((C n).card : ℝ) - 1) *
            (((C n).card : ℝ) - 2) ≤ 2 * (n : ℝ) * ((C n).card : ℝ) ^ 2 := by
        have hnat :
            (kHashDist (C n : Set (Fin n → Fin 3)) 3 : ℝ) * 9 *
              (((C n).card - 1 : ℕ) : ℝ) * (((C n).card - 2 : ℕ) : ℝ) ≤
              2 * (Fintype.card (Fin n) : ℝ) * ((C n).card : ℝ) ^ 2 := by
          exact_mod_cast kHashDist_three_le_two_ninths (C n) (Fintype.card_fin 3) hC3
        rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_two,
          Fintype.card_fin] at hnat
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hM_pos : (0 : ℝ) < (C n).card := by exact_mod_cast (by omega : 0 < (C n).card)
      have hM3 : (3 : ℝ) ≤ (C n).card := by exact_mod_cast hC3
      have hprod_nonneg : 0 ≤ (((C n).card : ℝ) - 1) * (((C n).card : ℝ) - 2) := by nlinarith
      have hquad :
          9 * δ₃ * (n : ℝ) * (((C n).card : ℝ) - 1) * (((C n).card : ℝ) - 2) ≤
            2 * (n : ℝ) * ((C n).card : ℝ) ^ 2 := by
        have h1 : (δ₃ * (n : ℝ)) * 9 * ((((C n).card : ℝ) - 1) * (((C n).card : ℝ) - 2)) ≤
            (kHashDist (C n : Set (Fin n → Fin 3)) 3 : ℝ) * 9 *
              ((((C n).card : ℝ) - 1) * (((C n).card : ℝ) - 2)) := by gcongr
        linarith
      have hquad_cancel :
          9 * δ₃ * (((C n).card : ℝ) - 1) * (((C n).card : ℝ) - 2) ≤ 2 * ((C n).card : ℝ) ^ 2 :=
        le_of_mul_le_mul_right (by linarith) hn_pos
      have hM_le : ((C n).card : ℝ) ≤ 27 * δ₃ / (9 * δ₃ - 2) := by
        rw [le_div_iff₀ (by linarith : 0 < 9 * δ₃ - 2)]
        have hstep : (9 * δ₃ - 2) * ((C n).card : ℝ) ^ 2 ≤ 27 * δ₃ * ((C n).card : ℝ) := by
          have : 0 < δ₃ := by linarith
          nlinarith
        exact le_of_mul_le_mul_right (by linarith) hM_pos
      exact hM_le.trans (le_max_right _ _)
    · have hzero : kHashDist (C n : Set (Fin n → Fin 3)) 3 = 0 :=
        kHashDist_eq_zero_of_ncard_lt (C := (C n : Set (Fin n → Fin 3)))
          (by rw [Set.ncard_coe_finset]; omega)
      rw [hzero, Nat.cast_zero] at hn_dist
      have hpos : 0 < δ₃ * (n : ℝ) := mul_pos (by linarith) (by exact_mod_cast hn1)
      linarith
  have hlogB_nonneg : 0 ≤ Real.logb 3 B :=
    Real.logb_nonneg (by norm_num) (by linarith : (1 : ℝ) ≤ B)
  have hle_top : ∀ᶠ n in Filter.atTop,
      Real.logb 3 (C n).card / (n : ℝ) ≤ Real.logb 3 B / (n : ℝ) := by
    filter_upwards [hBound] with n ⟨_, hnB⟩
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rcases Nat.eq_zero_or_pos (C n).card with h0 | hpos
    · simpa [h0] using hlogB_nonneg
    · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) hnB
  have hzero_le : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ Real.logb 3 (C n).card / (n : ℝ) := by
    filter_upwards [hBound] with n _
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    rcases Nat.eq_zero_or_pos (C n).card with h0 | hpos
    · simp [h0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 3 B)) hzero_le hle_top

end TernaryThreshold

/-! ### Körner--Marton rate bound function -/

section KornerMarton

/-- Single index-$j$ term `(q^{\underline{j+1}} / q^{j+1}) * log_q ((q - j) / (k - j - 1))`
in the Körner--Marton upper bound on the rate of `(q, k)`-hash codes. -/
noncomputable def kornerMartonTerm (q k j : ℕ) : ℝ :=
  ((q.descFactorial (j + 1) : ℝ) / (q : ℝ) ^ (j + 1)) *
    Real.logb q (((q : ℝ) - j) / ((k : ℝ) - j - 1))

/-- Definitional expansion of `PaperLib.HashFamily.kornerMartonTerm`. -/
theorem kornerMartonTerm_def (q k j : ℕ) :
    kornerMartonTerm q k j =
      ((q.descFactorial (j + 1) : ℝ) / (q : ℝ) ^ (j + 1)) *
        Real.logb q (((q : ℝ) - j) / ((k : ℝ) - j - 1)) := by
  rfl

/-- The Körner--Marton exponential rate upper bound
`min_{0 ≤ j ≤ k - 2} (q^{\underline{j+1}} / q^{j+1}) * log_q ((q - j) / (k - j - 1))`
for `2 ≤ k`, and `0` otherwise. -/
noncomputable def kornerMartonBound (q k : ℕ) : ℝ :=
  if h : 2 ≤ k then
    Finset.inf' (Finset.range (k - 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun j ↦ kornerMartonTerm q k j)
  else 0

/-- Definitional expansion of `PaperLib.HashFamily.kornerMartonBound`. -/
theorem kornerMartonBound_def (q k : ℕ) :
    kornerMartonBound q k =
      if h : 2 ≤ k then
        Finset.inf' (Finset.range (k - 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun j ↦ kornerMartonTerm q k j)
      else 0 := by
  rfl

private lemma kornerMartonBound_eq_inf' {q k : ℕ} (hk : 2 ≤ k) :
    kornerMartonBound q k =
      Finset.inf' (Finset.range (k - 1)) (Finset.nonempty_range_iff.mpr (by omega))
        (fun j ↦ kornerMartonTerm q k j) := by
  rw [kornerMartonBound_def]; split_ifs; rfl

/-- For `k < 2`, `kornerMartonBound q k` evaluates to `0`. -/
@[simp]
theorem kornerMartonBound_of_lt_two (q : ℕ) {k : ℕ} (hk : k < 2) :
    kornerMartonBound q k = 0 := by
  simp [kornerMartonBound_def, show ¬ 2 ≤ k by omega]

/-- Every term `kornerMartonTerm q k j` with `j < k - 1` bounds `kornerMartonBound q k` from
above when `2 ≤ k`. -/
theorem kornerMartonBound_le {q k j : ℕ} (hk : 2 ≤ k) (hj : j < k - 1) :
    kornerMartonBound q k ≤ kornerMartonTerm q k j := by
  rw [kornerMartonBound_eq_inf' hk]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hj)

/-- Lower-bound characterization of `kornerMartonBound q k` when `2 ≤ k`. -/
theorem le_kornerMartonBound_iff {q k : ℕ} (hk : 2 ≤ k) {r : ℝ} :
    r ≤ kornerMartonBound q k ↔ ∀ j < k - 1, r ≤ kornerMartonTerm q k j := by
  rw [kornerMartonBound_eq_inf' hk]
  exact ⟨fun h j hj ↦ h.trans (Finset.inf'_le _ (Finset.mem_range.mpr hj)),
    fun h ↦ Finset.le_inf' _ _ fun j hj ↦ h j (Finset.mem_range.mp hj)⟩

/-- For `2 ≤ k ≤ q` (in particular `3 ≤ k ≤ q`), the Körner--Marton rate bound is strictly
positive. -/
theorem kornerMartonBound_pos {q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) :
    0 < kornerMartonBound q k := by
  rw [kornerMartonBound_eq_inf' hk, Finset.lt_inf'_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have hdesc_pos : 0 < q.descFactorial (j + 1) := Nat.descFactorial_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hcoeff_pos : 0 < (q.descFactorial (j + 1) : ℝ) / (q : ℝ) ^ (j + 1) := by positivity
  have hden_pos : (0 : ℝ) < (k : ℝ) - j - 1 := by
    have : (j : ℝ) + 1 < k := by exact_mod_cast (by omega : j + 1 < k)
    linarith
  have hnum_gt : (k : ℝ) - j - 1 < (q : ℝ) - j := by
    have : (k : ℝ) ≤ q := by exact_mod_cast hkq
    linarith
  exact mul_pos hcoeff_pos (Real.logb_pos hq_gt1 ((one_lt_div hden_pos).mpr hnum_gt))

/-- Exact evaluation of `kornerMartonBound 3 3`: for ternary trifferent codes, the
Körner--Marton bound equals `Real.logb 3 (3 / 2)`. -/
theorem kornerMartonBound_three_three :
    kornerMartonBound 3 3 = Real.logb 3 (3 / 2) := by
  have h0 : kornerMartonTerm 3 3 0 = Real.logb 3 (3 / 2) := by
    norm_num [kornerMartonTerm_def]
  have h1 : kornerMartonTerm 3 3 1 = (2 / 3 : ℝ) * Real.logb 3 2 := by
    norm_num [kornerMartonTerm_def, Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hle : kornerMartonTerm 3 3 0 ≤ kornerMartonTerm 3 3 1 := by
    rw [h0, h1]
    have h3 : ((3 : ℕ) : ℝ) * Real.logb 3 (3 / 2 : ℝ) = Real.logb 3 ((3 / 2 : ℝ) ^ (3 : ℕ)) :=
      (Real.logb_pow (3 : ℝ) (3 / 2) 3).symm
    have h2 : ((2 : ℕ) : ℝ) * Real.logb 3 (2 : ℝ) = Real.logb 3 ((2 : ℝ) ^ (2 : ℕ)) :=
      (Real.logb_pow (3 : ℝ) 2 2).symm
    have hlog : Real.logb 3 ((3 / 2 : ℝ) ^ (3 : ℕ)) ≤ Real.logb 3 ((2 : ℝ) ^ (2 : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num)
    norm_num at h3 h2; linarith
  refine le_antisymm ((kornerMartonBound_le (by omega) (by omega : 0 < 3 - 1)).trans_eq h0) ?_
  rw [le_kornerMartonBound_iff (by omega)]
  intro j hj; interval_cases j
  · exact h0.ge
  · exact h0.symm.le.trans hle

end KornerMarton

/-! ### Concrete nontrivial witnesses -/

section Witnesses

private lemma card_zero_coord_tetracode {x : Fin 4 → ZMod 3}
    (hxT : x ∈ TauCeti.tetracode) (hx0 : x ≠ 0) :
    (Finset.univ.filter fun i : Fin 4 ↦ x i = 0).card = 1 := by
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin 4 ↦ x i = 0)
  have hwt : (Finset.univ.filter fun i : Fin 4 ↦ ¬ x i = 0).card = 3 :=
    TauCeti.hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hxT hx0
  rw [Finset.card_univ, Fintype.card_fin] at hsplit; omega

/-- The minimum $2$-hash distance of the ternary tetracode equals `3`, matching its minimum
Hamming distance. -/
theorem kHashDist_two_tetracode :
    kHashDist (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 2 = 3 := by
  rw [kHashDist_two_eq_hammingMinDist, TauCeti.hammingMinDist_tetracode]

/-- Positive witness: the ternary tetracode is a `3`-perfect hash family of size `9` and length
`4` over `ZMod 3`. -/
theorem isPerfectHashFamily_tetracode_three :
    IsPerfectHashFamily
      (Set.toFinite (TauCeti.tetracode : Set (Fin 4 → ZMod 3))).toFinset 3 := by
  rw [← one_le_kHashDist_iff_isPerfectHashFamily_of_finite (by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, TauCeti.natCard_tetracode]; decide)]
  have hcard9 : Nat.card TauCeti.tetracode.toAddSubgroup = 9 := TauCeti.natCard_tetracode
  obtain ⟨S, hSC, h0S, hScard, hdist⟩ :=
    exists_kHashDist_zero_mem TauCeti.tetracode.toAddSubgroup (k := 3)
      (by omega) (by rw [hcard9]; decide)
  rw [Submodule.coe_toAddSubgroup] at hSC hdist; rw [← hdist]
  obtain ⟨x, y, hxy, hS0_eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h0S, hScard])
  have hxS : x ∈ S := Finset.mem_of_mem_erase (hS0_eq ▸ Finset.mem_insert_self x {y})
  have hyS : y ∈ S := Finset.mem_of_mem_erase (hS0_eq ▸ Finset.mem_insert_of_mem (by simp))
  have hx0 : x ≠ 0 := Finset.ne_of_mem_erase (hS0_eq ▸ Finset.mem_insert_self x {y})
  have hy0 : y ≠ 0 := Finset.ne_of_mem_erase (hS0_eq ▸ Finset.mem_insert_of_mem (by simp))
  let Z₀ : Finset (Fin 4) := Finset.univ.filter fun i ↦ x i = 0
  let Z₁ : Finset (Fin 4) := Finset.univ.filter fun i ↦ y i = 0
  let Z₂ : Finset (Fin 4) := Finset.univ.filter fun i ↦ x i = y i
  have hZ₀ : Z₀.card = 1 := card_zero_coord_tetracode (hSC hxS) hx0
  have hZ₁ : Z₁.card = 1 := card_zero_coord_tetracode (hSC hyS) hy0
  have hZ₂ : Z₂.card = 1 := by
    have h := card_zero_coord_tetracode
      (TauCeti.tetracode.sub_mem (hSC hxS) (hSC hyS)) (sub_ne_zero.mpr hxy)
    simpa [Z₂, sub_eq_zero] using h
  have hU_lt : (Z₀ ∪ Z₁ ∪ Z₂).card < (Finset.univ : Finset (Fin 4)).card := by
    calc (Z₀ ∪ Z₁ ∪ Z₂).card ≤ (Z₀ ∪ Z₁).card + Z₂.card := Finset.card_union_le _ _
      _ ≤ Z₀.card + Z₁.card + Z₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 3 := by rw [hZ₀, hZ₁, hZ₂]
      _ < (Finset.univ : Finset (Fin 4)).card := by decide
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  have hi0 : x i ≠ 0 := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
  have hi1 : y i ≠ 0 := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
  have hi2 : x i ≠ y i := fun h ↦ hi (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  rw [Nat.succ_le_iff, jointHashDist_pos_iff]
  refine ⟨i, fun a ha b hb hab ↦ ?_⟩
  have hS_eq : S = insert 0 {x, y} := by rw [← hS0_eq, Finset.insert_erase h0S]
  rw [Finset.mem_coe, hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact False.elim (hi0 hab.symm)
  · exact False.elim (hi1 hab.symm)
  · exact False.elim (hi0 hab)
  · rfl
  · exact False.elim (hi2 hab)
  · exact False.elim (hi1 hab)
  · exact False.elim (hi2 hab.symm)
  · rfl

/-- The ternary tetracode has exact minimum $3$-hash distance `1`. -/
theorem kHashDist_three_tetracode :
    kHashDist (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 3 = 1 := by
  classical
  let T : Finset (Fin 4 → ZMod 3) :=
    (Set.toFinite (TauCeti.tetracode : Set (Fin 4 → ZMod 3))).toFinset
  have hTcoe : (T : Set (Fin 4 → ZMod 3)) = TauCeti.tetracode := Set.Finite.coe_toFinset _
  have hTcard : T.card = 9 := by
    rw [← Set.ncard_coe_finset, hTcoe, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
      TauCeti.natCard_tetracode]
  have hle : kHashDist (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 3 ≤ 1 := by
    have hbass := kHashDist_three_le_two_ninths T (ZMod.card 3) (by omega)
    rw [hTcoe, hTcard, Fintype.card_fin] at hbass; omega
  have hge : 1 ≤ kHashDist (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 3 := by
    rw [one_le_kHashDist_iff_isPerfectHashFamily_of_finite (by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, TauCeti.natCard_tetracode]; decide)]
    exact isPerfectHashFamily_tetracode_three
  omega

/-- Because the ternary alphabet has only `3` symbols, `tetracode` has $4$-hash distance `0`. -/
theorem kHashDist_four_tetracode :
    kHashDist (TauCeti.tetracode : Set (Fin 4 → ZMod 3)) 4 = 0 :=
  kHashDist_eq_zero_of_card_lt _ (by rw [ZMod.card 3]; decide)

/-- Negative witness via the Bassalygo $q = k = 3$ bound: all `9` words of `Fin 2 → ZMod 3` have
minimum $3$-hash distance `0`. -/
theorem kHashDist_three_univ_fin_two_zmod_three :
    kHashDist (Set.univ : Set (Fin 2 → ZMod 3)) 3 = 0 := by
  have hcard : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 3]; norm_num
  have hbass := kHashDist_three_le_two_ninths (Finset.univ : Finset (Fin 2 → ZMod 3))
    (ZMod.card 3) (by omega)
  rw [Finset.coe_univ, hcard, Fintype.card_fin] at hbass; omega

/-- Negative witness: `Finset.univ : Finset (Fin 2 → ZMod 3)` is not a `3`-perfect hash
family. -/
theorem not_isPerfectHashFamily_univ_fin_two_zmod_three :
    ¬ IsPerfectHashFamily (Finset.univ : Finset (Fin 2 → ZMod 3)) 3 := by
  have hle3 : 3 ≤ (Finset.univ : Finset (Fin 2 → ZMod 3)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 3]; decide
  rw [← one_le_kHashDist_coe_iff_isPerfectHashFamily (Finset.univ : Finset (Fin 2 → ZMod 3))
      hle3,
    Finset.coe_univ, kHashDist_three_univ_fin_two_zmod_three]
  decide

end Witnesses

end PaperLib.HashFamily
