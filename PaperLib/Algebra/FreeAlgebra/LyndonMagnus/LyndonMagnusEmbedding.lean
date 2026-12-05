module

public import PaperLib.Algebra.Lie.LyndonShirshov.WittFormula
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RingTheory.WordSeries.Filtration

import PaperLib.Algebra.Lie.LyndonShirshov.ShirshovOrder
import PaperLib.Algebra.Lie.LyndonShirshov.ShirshovWords
import PaperLib.Combinatorics.Words.Lyndon
import PaperLib.GroupTheory.FreeGroup.WittFormula
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Ideal.Defs
import TauCeti.Algebra.Lie.Free.Grading
import TauCeti.Algebra.Lie.Free.LowerCentral
import TauCeti.GroupTheory.FreeGroup.Syllables
import TauCeti.RingTheory.WordSeries.Basic

/-!
# Lyndon Words, Chen–Fox–Lyndon Factorization, Witt Formula, and the Magnus Embedding

This module unifies the classical combinatorics and algebra of Lyndon words, free Lie algebras,
and free groups under standard Lean axioms:

1. **Lyndon words and proper-suffix characterization (`Data.GrayKleeneLyndon.IsLyndonWord`,
   `Data.GrayKleeneLyndon.isLyndonWord_iff_lt_proper_suffix`)**: equivalence with `List.IsLyndon`
   and the theorem that over a linear order, a nonempty word `w` is Lyndon iff `w < v` for every
   proper nonempty suffix `v` of `w`.
2. **Duval's standard factorization and Chen–Fox–Lyndon unique factorization
   (`Data.GrayKleeneLyndon.duvalStandardFactorization`,
   `Data.GrayKleeneLyndon.chenFoxLyndonFactor`,
   `Data.GrayKleeneLyndon.chenFoxLyndon_uniqueFactorization`)**: splitting any Lyndon word of
   length `≥ 2` into `u ++ v = w` where `v` is the longest proper nonempty Lyndon suffix (`u < v`),
   and decomposing any word uniquely into a lexicographically nonincreasing chain
   `l₁ ≥ l₂ ≥ ⋯ ≥ l_k` of Lyndon words.
3. **Witt's necklace-counting dimension formula via Möbius inversion
   (`Data.GrayKleeneLyndon.wittNecklaceCount`,
   `Data.GrayKleeneLyndon.card_lyndonWords_eq_wittNecklaceCount`,
   `Data.GrayKleeneLyndon.freeLieAlgebra_homogeneous_finrank_eq_witt`)**: divisor-sum identity,
   Möbius inversion formula, Lyndon word count, and homogeneous / lower-central-quotient rank of
   `FreeLieAlgebra`.
4. **Magnus faithful embedding and residual torsion-free nilpotence of free groups
   (`Data.GrayKleeneLyndon.magnusPowerSeriesHom`,
   `Data.GrayKleeneLyndon.magnusPowerSeries_injective_freeGroup`,
   `Data.GrayKleeneLyndon.freeGroupMagnusSubgroup`,
   `Data.GrayKleeneLyndon.freeGroup_residually_torsionFree_nilpotent`,
   `Data.GrayKleeneLyndon.iInf_lowerCentralSeries_freeGroup_eq_bot`)**: embedding `FreeGroup α` into
   the integral Magnus unit group `1 + I ⊆ ℤ⟨⟨α⟩⟩` via `x_i ↦ 1 + X_i`, congruence subgroups
   `M_n(α)`, torsion-freeness and nilpotency of `FreeGroup α ⧸ M_n(α)`, trivial intersection of
   the lower central series, and concrete witnesses on `FreeGroup (Fin 2)` and `List Bool`.

## Main declarations

- `Data.GrayKleeneLyndon.IsLyndonWord`, `Data.GrayKleeneLyndon.isLyndonWord_iff_listIsLyndon`,
  `Data.GrayKleeneLyndon.isLyndonWord_iff_lt_proper_suffix`
- `Data.GrayKleeneLyndon.duvalStandardFactorization`,
  `Data.GrayKleeneLyndon.duvalStandardFactorization_spec`,
  `Data.GrayKleeneLyndon.chenFoxLyndonFactor`,
  `Data.GrayKleeneLyndon.chenFoxLyndonFactor_flatten`,
  `Data.GrayKleeneLyndon.mem_chenFoxLyndonFactor_isLyndonWord`,
  `Data.GrayKleeneLyndon.isChain_chenFoxLyndonFactor`,
  `Data.GrayKleeneLyndon.chenFoxLyndon_uniqueFactorization`
- `Data.GrayKleeneLyndon.wittNecklaceCount`,
  `Data.GrayKleeneLyndon.sum_mul_wittNecklaceCount_eq_pow`,
  `Data.GrayKleeneLyndon.wittNecklaceCount_moebius_formula`,
  `Data.GrayKleeneLyndon.card_lyndonWords_eq_wittNecklaceCount`,
  `Data.GrayKleeneLyndon.freeLieAlgebra_homogeneous_finrank_eq_witt`,
  `Data.GrayKleeneLyndon.freeLieAlgebra_lowerCentralQuotient_finrank_eq_witt`
- `Data.GrayKleeneLyndon.magnusPowerSeriesHom`, `Data.GrayKleeneLyndon.magnusPowerSeriesHom_of`,
  `Data.GrayKleeneLyndon.magnusPowerSeries_injective_freeGroup`,
  `Data.GrayKleeneLyndon.magnusCongruenceSubgroup`,
  `Data.GrayKleeneLyndon.freeGroupMagnusSubgroup`,
  `Data.GrayKleeneLyndon.quotient_freeGroupMagnusSubgroup_torsionFree`,
  `Data.GrayKleeneLyndon.lowerCentralSeries_le_freeGroupMagnusSubgroup`,
  `Data.GrayKleeneLyndon.quotient_freeGroupMagnusSubgroup_isNilpotent`,
  `Data.GrayKleeneLyndon.freeGroup_residually_torsionFree_nilpotent`,
  `Data.GrayKleeneLyndon.iInf_lowerCentralSeries_freeGroup_eq_bot`
-/

public section

namespace Data.GrayKleeneLyndon

universe u

/-! ### 1. Lyndon Words and Proper-Nonempty-Suffix Characterization -/

section LyndonWords

/-- A finite word `w : List α` over a strict-ordered alphabet `[LT α]` is a Lyndon word if it is
nonempty and strictly lexicographically smaller than every nontrivial cyclic rotation. -/
@[expose] def IsLyndonWord {α : Type u} [LT α] (w : List α) : Prop :=
  List.IsLyndon w

/-- Definitional unfolding of `IsLyndonWord`. -/
theorem isLyndonWord_def {α : Type u} [LT α] (w : List α) :
    IsLyndonWord w = List.IsLyndon w := rfl

/-- Equivalence between `IsLyndonWord w` and `List.IsLyndon w`. -/
@[simp, grind =]
theorem isLyndonWord_iff_listIsLyndon {α : Type u} [LT α] {w : List α} :
    IsLyndonWord w ↔ List.IsLyndon w := Iff.rfl

/-- Decidability of `IsLyndonWord` over decidable strict-ordered alphabets. -/
instance instDecidablePredIsLyndonWord {α : Type u} [DecidableEq α] [LT α] [DecidableLT α] :
    DecidablePred (IsLyndonWord (α := α)) :=
  fun _ ↦ decidable_of_iff _ isLyndonWord_iff_listIsLyndon.symm

/-- Every single-letter word `[a]` is a Lyndon word. -/
theorem isLyndonWord_singleton {α : Type u} [LT α] (a : α) : IsLyndonWord [a] :=
  List.isLyndon_singleton a

/-- Every Lyndon word is nonempty. -/
theorem IsLyndonWord.ne_nil {α : Type u} [LT α] {w : List α} (hw : IsLyndonWord w) : w ≠ [] :=
  List.IsLyndon.ne_nil hw

/-- Every Lyndon word over a linear order is bifix-free (unbordered). -/
theorem IsLyndonWord.isBifixFree {α : Type u} [LinearOrder α] {w : List α}
    (hw : IsLyndonWord w) : List.IsBifixFree w :=
  List.IsLyndon.isBifixFree hw

/-- **Proper-nonempty-suffix characterization of Lyndon words**: over a linearly ordered alphabet
`α`, `w : List α` is a Lyndon word if and only if `w` is nonempty and `w < v` in lexicographic
order for every decomposition `w = u ++ v` with `u ≠ []` and `v ≠ []`. -/
theorem isLyndonWord_iff_lt_proper_suffix {α : Type u} [LinearOrder α] {w : List α} :
    IsLyndonWord w ↔
      w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v := by
  rw [isLyndonWord_iff_listIsLyndon]
  let w' : FreeMonoid (OrderDual α) := FreeMonoid.ofList (w.map OrderDual.toDual)
  have hmap_w : w'.toList.map OrderDual.toDual = w := by
    change (w.map OrderDual.toDual).map OrderDual.toDual = w
    rw [List.map_map]
    exact List.map_id' w
  have hal_iff : FreeMonoid.IsALSW w' ↔ List.IsLyndon w := by
    rw [FreeMonoid.isALSW_iff_list_isLyndon]
    exact Iff.of_eq (congrArg List.IsLyndon hmap_w)
  rw [← hal_iff, FreeMonoid.isALSW_iff_lt_suffix]
  constructor
  · rintro ⟨hw', hsuff⟩
    refine ⟨fun hnil ↦ hw' (by simp [w', hnil]), fun u v hu hv huv ↦ ?_⟩
    let u' : FreeMonoid (OrderDual α) := FreeMonoid.ofList (u.map OrderDual.toDual)
    let v' : FreeMonoid (OrderDual α) := FreeMonoid.ofList (v.map OrderDual.toDual)
    have hu' : u' ≠ 1 := fun h0 ↦ hu (by simpa [u', FreeMonoid.ext_iff] using h0)
    have hv' : v' ≠ 1 := fun h0 ↦ hv (by simpa [v', FreeMonoid.ext_iff] using h0)
    have hwuv : w' = u' * v' := FreeMonoid.ext (by simp [w', u', v', huv])
    have hsh := hsuff u' v' hu' hv' hwuv
    rw [FreeMonoid.shirshovLex_lt_iff] at hsh
    have hmap_v : v'.toList.map OrderDual.toDual = v := by
      change (v.map OrderDual.toDual).map OrderDual.toDual = v
      rw [List.map_map]
      exact List.map_id' v
    change List.Lex (· < ·) w v
    rwa [hmap_w, hmap_v] at hsh
  · rintro ⟨hw, hsuff⟩
    refine ⟨fun h1 ↦ hw (by simpa [w', FreeMonoid.ext_iff] using h1), fun u' v' hu' hv' hwuv ↦ ?_⟩
    let u : List α := u'.toList.map OrderDual.ofDual
    let v : List α := v'.toList.map OrderDual.ofDual
    have hu : u ≠ [] := fun hnil ↦ hu' (FreeMonoid.ext (by simpa [u] using hnil))
    have hv : v ≠ [] := fun hnil ↦ hv' (FreeMonoid.ext (by simpa [v] using hnil))
    have huv : w = u ++ v := by
      have h1 := congrArg (fun z : FreeMonoid (OrderDual α) ↦ z.toList.map OrderDual.ofDual) hwuv
      simpa [w', u, v, FreeMonoid.toList_mul, List.map_append] using h1
    have hlt : List.Lex (· < ·) w v := hsuff u v hu hv huv
    rw [FreeMonoid.shirshovLex_lt_iff]
    have hmap_v : v'.toList.map OrderDual.toDual = v := rfl
    rwa [hmap_w, hmap_v]

end LyndonWords

/-! ### 2. Duval's Standard Factorization & Chen–Fox–Lyndon Unique Factorization -/

section Factorization

private def dualWord {α : Type u} (w : List α) : FreeMonoid (OrderDual α) :=
  FreeMonoid.ofList (w.map OrderDual.toDual)

private def ofDualWord {α : Type u} (w : FreeMonoid (OrderDual α)) : List α :=
  w.toList.map OrderDual.ofDual

private lemma ofDualWord_dualWord {α : Type u} (w : List α) :
    ofDualWord (dualWord w) = w := by
  change (w.map OrderDual.toDual).map OrderDual.ofDual = w
  rw [List.map_map]
  exact List.map_id' w

private lemma dualWord_ofDualWord {α : Type u} (w : FreeMonoid (OrderDual α)) :
    dualWord (ofDualWord w) = w := by
  apply FreeMonoid.ext
  change (w.toList.map OrderDual.ofDual).map OrderDual.toDual = w.toList
  rw [List.map_map]
  exact List.map_id' w.toList

private lemma dualWord_map_toDual {α : Type u} (w : List α) :
    (dualWord w).toList.map OrderDual.toDual = w := by
  change (w.map OrderDual.toDual).map OrderDual.toDual = w
  rw [List.map_map]
  exact List.map_id' w

private lemma isALSW_dualWord_iff {α : Type u} [LinearOrder α] (w : List α) :
    FreeMonoid.IsALSW (dualWord w) ↔ IsLyndonWord w := by
  rw [FreeMonoid.isALSW_iff_list_isLyndon, isLyndonWord_iff_listIsLyndon]
  exact Iff.of_eq (congrArg List.IsLyndon (dualWord_map_toDual w))

private lemma shirshovLex_dualWord_lt_iff {α : Type u} [LinearOrder α] (u v : List α) :
    FreeMonoid.toShirshovLex (dualWord u) < FreeMonoid.toShirshovLex (dualWord v) ↔ v < u := by
  rw [FreeMonoid.shirshovLex_lt_iff, dualWord_map_toDual, dualWord_map_toDual]
  rfl

private lemma shirshovLex_dualWord_le_iff {α : Type u} [LinearOrder α] (u v : List α) :
    FreeMonoid.toShirshovLex (dualWord u) ≤ FreeMonoid.toShirshovLex (dualWord v) ↔ v ≤ u := by
  simp only [← not_lt, shirshovLex_dualWord_lt_iff]

/-- **Duval's standard factorization** of a Lyndon word `w` of length at least `2`: splits `w` as
`(u, v)` where `v` is the longest proper nonempty Lyndon suffix of `w`. -/
@[expose] def duvalStandardFactorization {α : Type u} [LinearOrder α]
    (w : List α) (_hw : IsLyndonWord w) (_hlen : 2 ≤ w.length) : List α × List α :=
  let k := FreeMonoid.longestALSWProperSuffixIdx (FreeMonoid.ofList (w.map OrderDual.toDual))
  (w.take k, w.drop k)

/-- Definitional formula for `duvalStandardFactorization`. -/
theorem duvalStandardFactorization_def {α : Type u} [LinearOrder α]
    (w : List α) (hw : IsLyndonWord w) (hlen : 2 ≤ w.length) :
    duvalStandardFactorization w hw hlen =
      let k := FreeMonoid.longestALSWProperSuffixIdx (FreeMonoid.ofList (w.map OrderDual.toDual))
      (w.take k, w.drop k) := rfl

private lemma findFirstALSWIdxAux_bounds_and_spec {X : Type*} [LinearOrder X] (l : List X) :
    ∀ fuel k : ℕ, 1 ≤ k → k < l.length → l.length - k ≤ fuel →
      k ≤ FreeMonoid.findFirstALSWIdxAux l fuel k ∧
        FreeMonoid.findFirstALSWIdxAux l fuel k < l.length ∧
        FreeMonoid.IsALSW
          (FreeMonoid.ofList (l.drop (FreeMonoid.findFirstALSWIdxAux l fuel k))) ∧
        (∀ j, k ≤ j → j < l.length → FreeMonoid.IsALSW (FreeMonoid.ofList (l.drop j)) →
          FreeMonoid.findFirstALSWIdxAux l fuel k ≤ j)
  | 0, _, _, _, _ => False.elim (by omega)
  | fuel + 1, k, hk1, hk, hle => by
    simp only [FreeMonoid.findFirstALSWIdxAux]
    split_ifs with hlt hal
    · exact ⟨le_rfl, hk, hal, fun _ hj _ _ ↦ hj⟩
    · have ih := findFirstALSWIdxAux_bounds_and_spec l fuel (k + 1) (by omega) hlt (by omega)
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j hj1 hj2 hj_al ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact False.elim (hal hj_al)
      · exact ih.2.2.2 j hgt hj2 hj_al
    · have hk_eq : k = l.length - 1 := by omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (l.drop (l.length - 1)).length = 1 by
        simp only [List.length_drop]; omega)
      exact ⟨by omega, by omega,
        by rw [ha, FreeMonoid.ofList_singleton]; exact FreeMonoid.isALSW_of a,
        fun _ _ _ _ ↦ by omega⟩

private lemma longestALSWProperSuffixIdx_bounds {X : Type*} [LinearOrder X]
    (w : FreeMonoid X) (hw : 1 < w.toList.length) :
    1 ≤ FreeMonoid.longestALSWProperSuffixIdx w ∧
      FreeMonoid.longestALSWProperSuffixIdx w < w.toList.length ∧
      FreeMonoid.IsALSW
        (FreeMonoid.ofList (w.toList.drop (FreeMonoid.longestALSWProperSuffixIdx w))) ∧
      (∀ j, 1 ≤ j → j < w.toList.length → FreeMonoid.IsALSW (FreeMonoid.ofList (w.toList.drop j)) →
        FreeMonoid.longestALSWProperSuffixIdx w ≤ j) :=
  findFirstALSWIdxAux_bounds_and_spec w.toList w.toList.length 1 le_rfl hw (by omega)

private lemma stdBracketAux_succ_of_two_le {X : Type*} [LinearOrder X] (m : ℕ) (w : FreeMonoid X)
    (fb : FreeMagma X) (h : 2 ≤ w.toList.length) :
    FreeMonoid.stdBracketAux (m + 1) w fb =
      FreeMonoid.stdBracketAux m
          (FreeMonoid.ofList (w.toList.take (FreeMonoid.longestALSWProperSuffixIdx w))) fb *
        FreeMonoid.stdBracketAux m
          (FreeMonoid.ofList (w.toList.drop (FreeMonoid.longestALSWProperSuffixIdx w))) fb := by
  rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [hlist] at h
  · simp [hlist] at h
  · have hw_eq : w = FreeMonoid.ofList (a :: b :: t) := FreeMonoid.ext hlist; subst hw_eq; rfl

private lemma yield_stdBracketAux {X : Type*} [LinearOrder X] :
    ∀ (fuel : ℕ) (w : FreeMonoid X) (fb : FreeMagma X),
      w ≠ 1 → w.toList.length ≤ fuel → (FreeMonoid.stdBracketAux fuel w fb).yield = w
  | 0, w, _, hw, hle => False.elim (by have := FreeMonoid.ne_one_iff_length_pos.mp hw; omega)
  | fuel + 1, w, fb, hw, hle => by
    have hpos := FreeMonoid.ne_one_iff_length_pos.mp hw
    by_cases h2 : 2 ≤ w.toList.length
    · rw [stdBracketAux_succ_of_two_le fuel w fb h2, FreeMagma.yield_mul]
      have hk := longestALSWProperSuffixIdx_bounds w (by omega)
      set k := FreeMonoid.longestALSWProperSuffixIdx w
      have hk1 : 1 ≤ k := hk.1; have hk2 : k < w.toList.length := hk.2.1
      have hu_ne : FreeMonoid.ofList (w.toList.take k) ≠ 1 :=
        FreeMonoid.ne_one_iff_length_pos.mpr (by simp only [List.length_take]; omega)
      have hv_ne : FreeMonoid.ofList (w.toList.drop k) ≠ 1 :=
        FreeMonoid.ne_one_iff_length_pos.mpr (by simp only [List.length_drop]; omega)
      rw [yield_stdBracketAux fuel _ fb hu_ne (by simp only [List.length_take]; omega),
        yield_stdBracketAux fuel _ fb hv_ne (by simp only [List.length_drop]; omega)]
      exact FreeMonoid.ext (by simp)
    · rcases hlist : w.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [hlist] at hpos
      · have hw_eq : w = FreeMonoid.ofList [a] := FreeMonoid.ext hlist; subst hw_eq
        change (FreeMagma.of a).yield = FreeMonoid.ofList [a]
        rw [FreeMagma.yield_of]; exact FreeMonoid.ext rfl
      · simp [hlist] at h2

/-- **Specification of Duval's standard factorization**: for any Lyndon word `w` of length `≥ 2`,
setting `(u, v) = duvalStandardFactorization w hw hlen`, we have `u ++ v = w`, both `u` and `v`
are Lyndon words, `u < v` in lexicographic order, and `v` has maximum length among all proper
nonempty Lyndon suffixes of `w`. -/
theorem duvalStandardFactorization_spec {α : Type u} [LinearOrder α]
    (w : List α) (hw : IsLyndonWord w) (hlen : 2 ≤ w.length) :
    let uv := duvalStandardFactorization w hw hlen
    uv.1 ++ uv.2 = w ∧ IsLyndonWord uv.1 ∧ IsLyndonWord uv.2 ∧ uv.1 < uv.2 ∧
      ∀ u' v' : List α, u' ≠ [] → v' ≠ [] → u' ++ v' = w → IsLyndonWord v' →
        v'.length ≤ uv.2.length := by
  rw [duvalStandardFactorization_def]; dsimp only
  change let k := FreeMonoid.longestALSWProperSuffixIdx (dualWord w); _
  set k := FreeMonoid.longestALSWProperSuffixIdx (dualWord w)
  have hdw_len : (dualWord w).toList.length = w.length := by simp [dualWord]
  have hk := longestALSWProperSuffixIdx_bounds (dualWord w) (by omega)
  set u := w.take k; set v := w.drop k
  have huv_cat : u ++ v = w := List.take_append_drop k w
  have hdw_al : FreeMonoid.IsALSW (dualWord w) := (isALSW_dualWord_iff w).mpr hw
  have hnlsw := FreeMonoid.isNLSW_stdBracket hdw_al
  set fb := FreeMagma.of ((dualWord w).toList.head
    (by simpa [FreeMonoid.ext_iff] using hdw_al.ne_one))
  have hsplit : FreeMonoid.stdBracket (dualWord w) hdw_al.ne_one =
      FreeMonoid.stdBracketAux (w.length - 1)
          (FreeMonoid.ofList ((dualWord w).toList.take k)) fb *
        FreeMonoid.stdBracketAux (w.length - 1)
          (FreeMonoid.ofList ((dualWord w).toList.drop k)) fb := by
    rw [FreeMonoid.stdBracket_def, hdw_len, show w.length = (w.length - 1) + 1 by omega]
    exact stdBracketAux_succ_of_two_le (w.length - 1) (dualWord w) fb (by omega)
  rw [hsplit] at hnlsw
  have hdu : FreeMonoid.ofList ((dualWord w).toList.take k) = dualWord u :=
    FreeMonoid.ext (by simp [dualWord, u, List.map_take])
  have hdv : FreeMonoid.ofList ((dualWord w).toList.drop k) = dualWord v :=
    FreeMonoid.ext (by simp [dualWord, v, List.map_drop])
  have hk1 : 1 ≤ k := hk.1
  have hk2 : k < w.length := hdw_len ▸ hk.2.1
  have hy_l : (FreeMonoid.stdBracketAux (w.length - 1)
      (FreeMonoid.ofList ((dualWord w).toList.take k)) fb).yield = dualWord u := by
    rw [yield_stdBracketAux _ _ _
      (FreeMonoid.ne_one_iff_length_pos.mpr (by simp only [List.length_take, hdw_len]; omega))
      (by simp only [List.length_take, hdw_len]; omega), hdu]
  have hy_r : (FreeMonoid.stdBracketAux (w.length - 1)
      (FreeMonoid.ofList ((dualWord w).toList.drop k)) fb).yield = dualWord v := by
    rw [yield_stdBracketAux _ _ _
      (FreeMonoid.ne_one_iff_length_pos.mpr (by simp only [List.length_drop, hdw_len]; omega))
      (by simp only [List.length_drop, hdw_len]; omega), hdv]
  have hu_ly : IsLyndonWord u := (isALSW_dualWord_iff u).mp (hy_l ▸ hnlsw.left.isALSW)
  have hv_ly : IsLyndonWord v := (isALSW_dualWord_iff v).mp (hy_r ▸ hnlsw.right.isALSW)
  have huv_lt : u < v := by
    have hlt := hnlsw.right_lt_left; rw [hy_l, hy_r] at hlt
    exact (shirshovLex_dualWord_lt_iff v u).mp hlt
  have hmax : ∀ u' v' : List α, u' ≠ [] → v' ≠ [] → u' ++ v' = w → IsLyndonWord v' →
      v'.length ≤ v.length := by
    intro u' v' hu' hv' huv' hv'_ly
    have hu'_pos : 0 < u'.length := List.length_pos_of_ne_nil hu'
    have hv'_pos : 0 < v'.length := List.length_pos_of_ne_nil hv'
    have hlen_sum : u'.length + v'.length = w.length := by
      simpa [List.length_append] using congrArg List.length huv'
    have hv'_eq : v' = w.drop u'.length := by rw [← huv', List.drop_left]
    have hv'_al : FreeMonoid.IsALSW (FreeMonoid.ofList ((dualWord w).toList.drop u'.length)) := by
      rw [show FreeMonoid.ofList ((dualWord w).toList.drop u'.length) = dualWord v' from
        FreeMonoid.ext (by simp [dualWord, hv'_eq, List.map_drop])]
      exact (isALSW_dualWord_iff v').mpr hv'_ly
    have hk_le := hk.2.2.2 u'.length hu'_pos (by omega) hv'_al
    have hv_len : v.length = w.length - k := List.length_drop
    omega
  exact ⟨huv_cat, hu_ly, hv_ly, huv_lt, hmax⟩

/-- **Chen–Fox–Lyndon factorization** of a word `w : List α` over a linearly ordered alphabet:
decomposes `w` into a lexicographically nonincreasing list of Lyndon words `l₁ ≥ l₂ ≥ ⋯ ≥ l_k`
whose concatenation equals `w`. -/
@[expose] def chenFoxLyndonFactor {α : Type u} [LinearOrder α] (w : List α) : List (List α) :=
  (FreeMonoid.cflFactor (FreeMonoid.ofList (w.map OrderDual.toDual))).map
    (fun c ↦ c.toList.map OrderDual.ofDual)

/-- Definitional formula for `chenFoxLyndonFactor`. -/
theorem chenFoxLyndonFactor_def {α : Type u} [LinearOrder α] (w : List α) :
    chenFoxLyndonFactor w =
      (FreeMonoid.cflFactor (FreeMonoid.ofList (w.map OrderDual.toDual))).map
        (fun c ↦ c.toList.map OrderDual.ofDual) := rfl

private lemma chenFoxLyndonFactor_eq_dual {α : Type u} [LinearOrder α] (w : List α) :
    chenFoxLyndonFactor w = (FreeMonoid.cflFactor (dualWord w)).map ofDualWord := rfl

/-- The concatenation (`List.flatten`) of `chenFoxLyndonFactor w` equals `w`. -/
@[simp]
theorem chenFoxLyndonFactor_flatten {α : Type u} [LinearOrder α] (w : List α) :
    (chenFoxLyndonFactor w).flatten = w := by
  rw [chenFoxLyndonFactor_eq_dual]
  have hprod : (FreeMonoid.cflFactor (dualWord w)).prod = dualWord w :=
    FreeMonoid.prod_cflFactor (dualWord w)
  have h1 := congrArg ofDualWord hprod
  rw [ofDualWord_dualWord] at h1
  have hflat : ∀ cs : List (FreeMonoid (OrderDual α)),
      (cs.map ofDualWord).flatten = ofDualWord cs.prod := by
    intro cs
    induction cs with
    | nil => simp [ofDualWord]
    | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, ih, List.prod_cons]
      simp [ofDualWord, FreeMonoid.toList_mul, List.map_append]
  rw [hflat, h1]

/-- Every factor in `chenFoxLyndonFactor w` is a Lyndon word. -/
theorem mem_chenFoxLyndonFactor_isLyndonWord {α : Type u} [LinearOrder α]
    {w l : List α} (hl : l ∈ chenFoxLyndonFactor w) : IsLyndonWord l := by
  rw [chenFoxLyndonFactor_eq_dual, List.mem_map] at hl
  rcases hl with ⟨c, hc, rfl⟩
  have hcal : FreeMonoid.IsALSW c := FreeMonoid.mem_cflFactor_isALSW hc
  rw [← isALSW_dualWord_iff, dualWord_ofDualWord]
  exact hcal

/-- The factors in `chenFoxLyndonFactor w` form a lexicographically nonincreasing chain
`l₁ ≥ l₂ ≥ ⋯ ≥ l_k`. -/
theorem isChain_chenFoxLyndonFactor {α : Type u} [LinearOrder α] (w : List α) :
    (chenFoxLyndonFactor w).IsChain (· ≥ ·) := by
  rw [chenFoxLyndonFactor_eq_dual, List.isChain_map]
  refine (FreeMonoid.isChain_cflFactor (dualWord w)).imp fun a b hab ↦ ?_
  change ofDualWord b ≤ ofDualWord a
  rw [← shirshovLex_dualWord_le_iff, dualWord_ofDualWord, dualWord_ofDualWord]
  exact hab

/-- **Chen–Fox–Lyndon Unique Factorization Theorem**: every finite word `w : List α` over a
linearly ordered alphabet admits a unique factorization `fs : List (List α)` into Lyndon words
satisfying `l₁ ≥ l₂ ≥ ⋯ ≥ l_k` in lexicographic order. -/
theorem chenFoxLyndon_uniqueFactorization {α : Type u} [LinearOrder α] (w : List α) :
    ∃! fs : List (List α),
      (∀ l ∈ fs, IsLyndonWord l) ∧ fs.IsChain (· ≥ ·) ∧ fs.flatten = w := by
  refine ⟨chenFoxLyndonFactor w,
    ⟨fun _ hl ↦ mem_chenFoxLyndonFactor_isLyndonWord hl,
     isChain_chenFoxLyndonFactor w,
     chenFoxLyndonFactor_flatten w⟩,
    fun fs ⟨hly, hch, hflat⟩ ↦ ?_⟩
  let cs : List (FreeMonoid (OrderDual α)) := fs.map dualWord
  have hcs_al : ∀ c ∈ cs, FreeMonoid.IsALSW c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨l, hl, rfl⟩
    exact (isALSW_dualWord_iff l).mpr (hly l hl)
  have hcs_ch : cs.IsChain (fun a b ↦ FreeMonoid.toShirshovLex a ≤ FreeMonoid.toShirshovLex b) := by
    rw [List.isChain_map]
    refine hch.imp fun a b hab ↦ ?_
    exact (shirshovLex_dualWord_le_iff a b).mpr hab
  have hcs_prod : cs.prod = dualWord w := by
    have hprod_list : ∀ ls : List (List α),
        (ls.map dualWord).prod = dualWord ls.flatten := by
      intro ls
      induction ls with
      | nil =>
        apply FreeMonoid.ext
        simp [dualWord]
      | cons l ls ih =>
        simp only [List.map_cons, List.prod_cons, ih, List.flatten_cons]
        apply FreeMonoid.ext
        simp [dualWord, FreeMonoid.toList_mul, List.map_append]
    rw [hprod_list fs, hflat]
  have hcs_eq := FreeMonoid.cflFactor_unique hcs_al hcs_ch hcs_prod
  have hmap := congrArg (List.map ofDualWord) hcs_eq
  rw [chenFoxLyndonFactor_eq_dual, ← hmap, List.map_map]
  have hid : ofDualWord ∘ dualWord = (id : List α → List α) := by
    funext l
    exact ofDualWord_dualWord l
  rw [hid, List.map_id]

end Factorization

/-! ### 3. Witt's Necklace-Counting Dimension Formula via Möbius Inversion -/

section WittFormula

open scoped ArithmeticFunction.Moebius

/-- Witt's necklace count $M_n(q) = \frac{1}{n} \sum_{d \mid n} \mu(n / d) q^d$ counting primitive
necklaces (and Lyndon words) of length $n$ over an alphabet of size $q$. -/
@[expose] def wittNecklaceCount (q n : ℕ) : ℕ :=
  FreeGroup.wittNecklace q n

/-- Definitional unfolding of `wittNecklaceCount`. -/
theorem wittNecklaceCount_def (q n : ℕ) :
    wittNecklaceCount q n = FreeGroup.wittNecklace q n := rfl

private lemma shiftWord_mod_eq {q r d : ℕ} (hr : 0 < r) (hd : 0 < d) (hdr : d ∣ r)
    {w : Fin r → Fin q} (hw : FreeGroup.minPeriod hr w = d) (j : Fin r) :
    w ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hr hdr)⟩ = w j := by
  have hper : FreeGroup.shiftWord hr d w = w :=
    (FreeGroup.minPeriod_dvd_iff hr w d).mp (hw ▸ dvd_rfl)
  have ha := congrFun (FreeGroup.shiftWord_mul_of_eq hr hper (j.1 / d))
    ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hr hdr)⟩
  have hrem : (j.1 % d + d * (j.1 / d)) % r = j.1 := by
    rw [Nat.mod_add_div, Nat.mod_eq_of_lt j.2]
  simp only [FreeGroup.shiftWord_apply, hrem, Fin.eta] at ha
  exact ha.symm

private lemma mem_aperiodicWords_mod_map {q r n d : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hd : 0 < d) (hdr : d ∣ r) (hdn : d ∣ n) {w : Fin r → Fin q}
    (hw : w ∈ FreeGroup.aperiodicWords q hr d) :
    (fun j : Fin n ↦ w ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hr hdr)⟩) ∈
      FreeGroup.aperiodicWords q hn d := by
  have hr_le : d ≤ r := Nat.le_of_dvd hr hdr
  have hn_le : d ≤ n := Nat.le_of_dvd hn hdn
  simp only [FreeGroup.mem_aperiodicWords] at hw ⊢
  refine Nat.dvd_antisymm ?_ ?_
  · rw [FreeGroup.minPeriod_dvd_iff]; funext j; simp only [FreeGroup.shiftWord_apply]
    have hmod : (j.1 + d) % n % d = j.1 % d := by rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod_right]
    exact congrArg w (Fin.ext hmod)
  · have hmin_dvd : FreeGroup.minPeriod hr w ∣
        FreeGroup.minPeriod hn
          (fun i : Fin n ↦ w ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hr_le⟩) := by
      rw [FreeGroup.minPeriod_dvd_iff]; funext j
      set u : Fin n → Fin q := fun i ↦ w ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hr_le⟩
      set m := FreeGroup.minPeriod hn u
      have hi_fix := FreeGroup.shiftWord_minPeriod hn u
      have hj1 := shiftWord_mod_eq hr hd hdr hw j
      have hj3 := (shiftWord_mod_eq hr hd hdr hw ⟨(j.1 + m) % r, Nat.mod_lt _ hr⟩).symm
      have hpt : w ⟨(j.1 + m) % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hr_le⟩ =
          w ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hr_le⟩ := by
        have ha := congrFun hi_fix ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hn_le⟩
        simp only [FreeGroup.shiftWord_apply, u] at ha
        have hmod1 : (j.1 % d + m) % n % d = (j.1 + m) % d := by
          rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact (congrArg w (Fin.ext hmod1.symm)).trans
          (ha.trans (congrArg w (Fin.ext (Nat.mod_mod _ _))))
      have hmod3 : (j.1 + m) % r % d = (j.1 + m) % d := Nat.mod_mod_of_dvd _ hdr
      rw [FreeGroup.shiftWord_apply]
      exact hj3.trans ((congrArg w (Fin.ext hmod3)).trans (hpt.trans hj1))
    exact hw ▸ hmin_dvd

private lemma aperiodicWords_ext_shiftWord {q r n d : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hd : 0 < d) (hdr : d ∣ r) (hdn : d ∣ n) :
    (FreeGroup.aperiodicWords q hr d).card = (FreeGroup.aperiodicWords q hn d).card := by
  have hr_le : d ≤ r := Nat.le_of_dvd hr hdr
  have hn_le : d ≤ n := Nat.le_of_dvd hn hdn
  refine Finset.card_bij
    (fun (w : Fin r → Fin q) _ (j : Fin n) ↦ w ⟨j.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hr_le⟩)
    (fun _ hw ↦ mem_aperiodicWords_mod_map hr hn hd hdr hdn hw) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    (fun u hu ↦ ?_)
  · simp only [FreeGroup.mem_aperiodicWords] at hw₁ hw₂
    funext i
    have h1 := (shiftWord_mod_eq hr hd hdr hw₁ i).symm
    have h2 := shiftWord_mod_eq hr hd hdr hw₂ i
    have ha := congrFun h ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hn_le⟩
    have hmod : i.1 % d % d = i.1 % d := Nat.mod_mod _ _
    exact h1.trans ((congrArg w₁ (Fin.ext hmod.symm)).trans
      (ha.trans ((congrArg w₂ (Fin.ext hmod)).trans h2)))
  · refine ⟨fun i ↦ u ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hn_le⟩,
      mem_aperiodicWords_mod_map hn hr hd hdn hdr hu, ?_⟩
    simp only [FreeGroup.mem_aperiodicWords] at hu
    funext j
    have hmod : j.1 % d % d = j.1 % d := Nat.mod_mod _ _
    exact (congrArg u (Fin.ext hmod)).trans (shiftWord_mod_eq hn hd hdn hu j)

/-- Divisor-sum identity: $\sum_{d \mid n} d \cdot M_d(q) = q^n$ for all $q, n \in \mathbb{N}$
with $n > 0$. -/
theorem sum_mul_wittNecklaceCount_eq_pow (q : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ Nat.divisors n, d * wittNecklaceCount q d = q ^ n := by
  have hdiv : ∀ d ∈ Nat.divisors n, (d * wittNecklaceCount q d : ℤ) = FreeGroup.wittSum q d := by
    intro d _
    rw [wittNecklaceCount_def, ← FreeGroup.wittSum_eq_mul_wittNecklace]
  have hsum : (∑ d ∈ Nat.divisors n, (d * wittNecklaceCount q d : ℤ)) = (q : ℤ) ^ n := by
    rw [Finset.sum_congr rfl hdiv]
    have hcard : ∀ d ∈ Nat.divisors n,
        FreeGroup.wittSum q d = ((FreeGroup.aperiodicWords q hn d).card : ℤ) := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [FreeGroup.wittSum_eq_card_aperiodicWords q hd_pos]
      exact_mod_cast aperiodicWords_ext_shiftWord hd_pos hn hd_pos dvd_rfl
        (Nat.dvd_of_mem_divisors hd)
    rw [Finset.sum_congr rfl hcard]
    exact_mod_cast FreeGroup.sum_card_aperiodicWords hn hn dvd_rfl
  exact_mod_cast hsum

/-- **Möbius inversion formula for Witt's necklace count**: for all $q, n \in \mathbb{N}$,
$n \cdot M_n(q) = \sum_{d \mid n} \mu(n / d) q^d$. -/
theorem wittNecklaceCount_moebius_formula (q n : ℕ) :
    (wittNecklaceCount q n : ℤ) * n =
      ∑ d ∈ Nat.divisors n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
  rw [wittNecklaceCount_def, mul_comm, ← FreeGroup.wittSum_eq_mul_wittNecklace,
    FreeGroup.wittSum_def,
    ← Nat.sum_divisorsAntidiagonal (fun a k ↦ μ a * (q : ℤ) ^ k) (n := n),
    Nat.sum_divisorsAntidiagonal' (fun a k ↦ μ a * (q : ℤ) ^ k) (n := n)]

/-- **Witt's Lyndon word counting theorem**: over a finite linearly ordered alphabet `α` of
cardinality `q = Fintype.card α`, the number of Lyndon words of length `n > 0` equals
`wittNecklaceCount (Fintype.card α) n`. -/
theorem card_lyndonWords_eq_wittNecklaceCount (α : Type*) [Fintype α] [LinearOrder α]
    {n : ℕ} (hn : 0 < n) :
    (List.lyndonWords α n).card = wittNecklaceCount (Fintype.card α) n :=
  List.card_lyndonWords_eq_wittNecklace α hn

/-- **Witt's dimension formula for free Lie algebras**: over any field `K` and finite linearly
ordered alphabet `α`, the `n`-th homogeneous component of `FreeLieAlgebra K α` (`n > 0`) has
dimension `wittNecklaceCount (Fintype.card α) n`. -/
theorem freeLieAlgebra_homogeneous_finrank_eq_witt
    (K : Type*) [Field K] (α : Type*) [Fintype α] [LinearOrder α] {n : ℕ} (hn : 0 < n) :
    Module.finrank K (TauCeti.FreeLieAlgebra.homogeneousSubmodule K α n) =
      wittNecklaceCount (Fintype.card α) n :=
  FreeLieAlgebra.finrank_homogeneousSubmodule K α hn

/-- **Witt's dimension formula for lower central quotients of free Lie algebras**: for any field
`K`, finite linearly ordered alphabet `α`, and `n > 0`, the `n`-th lower central quotient
`γ_{n-1}(L) ⧸ γ_n(L)` of `L = FreeLieAlgebra K α` has dimension
`wittNecklaceCount (Fintype.card α) n`. -/
theorem freeLieAlgebra_lowerCentralQuotient_finrank_eq_witt
    (K : Type*) [Field K] (α : Type*) [Fintype α] [LinearOrder α] {n : ℕ} (hn : 0 < n) :
    Module.finrank K
        (↥(LieModule.lowerCentralSeries K (FreeLieAlgebra K α)
            (FreeLieAlgebra K α) (n - 1)).toSubmodule ⧸
          ((LieModule.lowerCentralSeries K (FreeLieAlgebra K α)
              (FreeLieAlgebra K α) n).toSubmodule.comap
            (LieModule.lowerCentralSeries K (FreeLieAlgebra K α)
              (FreeLieAlgebra K α) (n - 1)).toSubmodule.subtype)) =
      wittNecklaceCount (Fintype.card α) n :=
  FreeLieAlgebra.finrank_lowerCentralSeries_quotient K α hn

end WittFormula

/-! ### 4. Magnus Faithful Embedding and Residual Torsion-Free Nilpotence of Free Groups -/

section MagnusEmbedding

open TauCeti TauCeti.WordSeries
open scoped commutatorElement

/-- The **integral Magnus unit group** `magnusUnitGroup α ≤ (WordSeries α ℤ)ˣ` consisting of
all unit noncommutative formal power series over `ℤ` whose constant coefficient equals `1`. -/
@[expose] noncomputable def magnusUnitGroup (α : Type u) :
    Subgroup (WordSeries α ℤ)ˣ :=
  (Units.map (WordSeries.constantCoeff (ι := α) (R := ℤ)).toMonoidHom).ker

/-- Definitional formula for `magnusUnitGroup`. -/
theorem magnusUnitGroup_def (α : Type u) :
    magnusUnitGroup α =
      (Units.map (WordSeries.constantCoeff (ι := α) (R := ℤ)).toMonoidHom).ker := rfl

/-- Membership characterization for `magnusUnitGroup`. -/
@[simp, grind =]
theorem mem_magnusUnitGroup_iff {α : Type u} {u : (WordSeries α ℤ)ˣ} :
    u ∈ magnusUnitGroup α ↔ constantCoeff (u : WordSeries α ℤ) = 1 := by
  rw [magnusUnitGroup_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- The constant coefficient of every element of `magnusUnitGroup α` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_coe_magnusUnitGroup {α : Type u} (u : magnusUnitGroup α) :
    constantCoeff ((u : (WordSeries α ℤ)ˣ) : WordSeries α ℤ) = 1 :=
  mem_magnusUnitGroup_iff.mp u.2

private def wsLeftDeriv {α : Type*} (a : α) (f : WordSeries α ℤ) : WordSeries α ℤ :=
  mk fun w ↦ coeff (FreeMonoid.of a * w) f

private lemma coeff_wsLeftDeriv {α : Type*} (a : α) (f : WordSeries α ℤ) (w : FreeMonoid α) :
    coeff w (wsLeftDeriv a f) = coeff (FreeMonoid.of a * w) f := coeff_mk _ _

private lemma wsLeftDeriv_mul {α : Type*} (a : α) (f g : WordSeries α ℤ) :
    wsLeftDeriv a (f * g) = C (constantCoeff f) * wsLeftDeriv a g + wsLeftDeriv a f * g := by
  ext w
  rw [coeff_wsLeftDeriv, coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, List.singleton_append, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, FreeMonoid.ofList_nil, List.take_succ_cons,
    List.drop_succ_cons, FreeMonoid.ofList_cons]
  rw [coeff_add, coeff_C_mul, coeff_wsLeftDeriv, coeff_mul, FreeMonoid.sum_mulAntidiagonal,
    add_comm]
  exact congrArg₂ (· + ·) (by rw [← constantCoeff_apply, FreeMonoid.ofList_toList])
    (Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_wsLeftDeriv])

private lemma ext_coeff_one_wsLeftDeriv {α : Type*} {f g : WordSeries α ℤ}
    (h1 : coeff 1 f = coeff 1 g) (hd : ∀ a, wsLeftDeriv a f = wsLeftDeriv a g) : f = g := by
  ext w; rw [← FreeMonoid.ofList_toList w]
  rcases w.toList with _ | ⟨a, l⟩
  · exact h1
  · simpa only [FreeMonoid.ofList_cons, coeff_wsLeftDeriv] using
      congrArg (coeff (FreeMonoid.ofList l)) (hd a)

private lemma wsLeftDeriv_one {α : Type*} (a : α) : wsLeftDeriv a (1 : WordSeries α ℤ) = 0 := by
  classical ext w; simp [coeff_wsLeftDeriv, FreeMonoid.ext_iff]

private lemma wsLeftDeriv_X_self {α : Type*} (a : α) :
    wsLeftDeriv a (WordSeries.X a : WordSeries α ℤ) = 1 := by
  classical
  ext w; rw [coeff_wsLeftDeriv, coeff_X, coeff_one]
  by_cases hw : w = 1
  · subst hw; simp
  · simp only [hw, ↓reduceIte, ite_eq_right_iff]
    intro h; exact (hw (mul_left_cancel (h.trans (mul_one _).symm))).elim

private lemma wsLeftDeriv_X_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    wsLeftDeriv a (WordSeries.X b : WordSeries α ℤ) = 0 := by
  let : DecidableEq α := Classical.decEq α
  ext w; rw [coeff_wsLeftDeriv, coeff_X, coeff_zero]
  exact ite_eq_right fun heq ↦ by
    have hl := congrArg FreeMonoid.toList heq
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hl
    exact h hl.1

private noncomputable def wsElemInvSeries {α : Type*} (x : α) : WordSeries α ℤ :=
  mk fun w ↦ by classical exact if ∀ y ∈ w.toList, y = x then (-1 : ℤ) ^ w.toList.length else 0

private lemma one_add_X_mul_wsElemInvSeries {α : Type*} (x : α) :
    (1 + WordSeries.X x : WordSeries α ℤ) * wsElemInvSeries x = 1 := by
  let : DecidableEq α := Classical.decEq α
  refine ext_coeff_one_wsLeftDeriv ?_ fun a ↦ ?_
  · rw [← constantCoeff_apply, ← constantCoeff_apply, map_mul, map_add, map_one, constantCoeff_X,
      add_zero, one_mul, constantCoeff_apply, wsElemInvSeries, coeff_mk]; simp
  · rw [wsLeftDeriv_mul, wsLeftDeriv_one, map_add, map_one, constantCoeff_X, add_zero, map_one,
      one_mul]
    have hadd : wsLeftDeriv a (1 + WordSeries.X x : WordSeries α ℤ) =
        wsLeftDeriv a (WordSeries.X x) := by
      ext v; rw [coeff_wsLeftDeriv, coeff_add, ← coeff_wsLeftDeriv, wsLeftDeriv_one, coeff_zero,
        zero_add, coeff_wsLeftDeriv]
    rw [hadd]
    by_cases hax : a = x
    · subst hax; rw [wsLeftDeriv_X_self, one_mul]; ext v
      simp only [coeff_add, coeff_wsLeftDeriv, coeff_zero, wsElemInvSeries, coeff_mk,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons,
        forall_eq_or_imp, true_and, List.length_cons]
      split_ifs
      · rw [pow_succ', neg_one_mul, neg_add_cancel]
      · simp
    · rw [wsLeftDeriv_X_of_ne hax, zero_mul, add_zero]; ext v
      simp [wsElemInvSeries, coeff_wsLeftDeriv, hax]

private lemma wsElemInvSeries_mul_one_add_X {α : Type*} (x : α) :
    wsElemInvSeries x * (1 + WordSeries.X x : WordSeries α ℤ) = 1 := by
  let : DecidableEq α := Classical.decEq α
  ext w; rw [mul_add, mul_one, coeff_add, coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  rcases List.eq_nil_or_concat w.toList with hnil | ⟨init, a, hwa⟩
  · have hw1 : w = 1 := FreeMonoid.ext hnil
    subst hw1; simp [wsElemInvSeries, coeff_X, FreeMonoid.ext_iff]
  · rw [List.concat_eq_append] at hwa
    have hw1 : w ≠ 1 := fun h ↦ by
      have := congrArg FreeMonoid.toList h; rw [hwa, FreeMonoid.toList_one] at this; simp at this
    have hsum : (∑ k ∈ Finset.range (w.toList.length + 1),
        coeff (FreeMonoid.ofList (w.toList.take k)) (wsElemInvSeries x) *
          coeff (FreeMonoid.ofList (w.toList.drop k)) (WordSeries.X x : WordSeries α ℤ)) =
        coeff (FreeMonoid.ofList init) (wsElemInvSeries x) * (if a = x then 1 else 0) := by
      rw [Finset.sum_eq_single init.length]
      · rw [hwa, List.take_left, List.drop_left, coeff_X]; simp [FreeMonoid.ext_iff]
      · intro k _ hkne
        have h0 : coeff (FreeMonoid.ofList (w.toList.drop k))
            (WordSeries.X x : WordSeries α ℤ) = 0 := by
          rw [coeff_X]; exact ite_eq_right fun h ↦ by
            have hl := congrArg (fun u : FreeMonoid α ↦ u.toList.length) h
            simp only [List.length_drop, hwa, List.length_append, List.length_singleton,
              FreeMonoid.toList_of] at hl; omega
        rw [h0, mul_zero]
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_range, hwa, List.length_append, List.length_singleton]; omega
    rw [hsum, coeff_one, ite_eq_right fun h ↦ hw1 h]
    have hwa_len : w.toList.length = init.length + 1 := by
      rw [hwa, List.length_append, List.length_singleton]
    have hwa_all : (∀ y ∈ w.toList, y = x) ↔ (∀ y ∈ init, y = x) ∧ a = x := by
      simp [hwa, or_imp, forall_and]
    rw [wsElemInvSeries, coeff_mk, coeff_mk, hwa_len]
    split_ifs <;> simp_all [pow_succ]
    grind

/-- The elementary Magnus unit `1 + X_i ∈ magnusUnitGroup α` associated to a generator `i : α`. -/
noncomputable def magnusElemUnit (α : Type u) (i : α) : magnusUnitGroup α :=
  ⟨⟨1 + WordSeries.X i, wsElemInvSeries i, one_add_X_mul_wsElemInvSeries i,
      wsElemInvSeries_mul_one_add_X i⟩,
    mem_magnusUnitGroup_iff.mpr (by simp)⟩

/-- Definitional formula for the underlying word series of `magnusElemUnit`. -/
@[simp, grind =]
theorem coe_magnusElemUnit (α : Type u) (i : α) :
    (((magnusElemUnit α i : magnusUnitGroup α) : (WordSeries α ℤ)ˣ) : WordSeries α ℤ) =
      1 + WordSeries.X i := by rfl

/-- The **Magnus power-series homomorphism** `FreeGroup α →* magnusUnitGroup α`
mapping each free generator `x_i` to `1 + X_i` in `ℤ⟨⟨α⟩⟩`. -/
@[expose] noncomputable def magnusPowerSeriesHom (α : Type u) :
    FreeGroup α →* magnusUnitGroup α :=
  FreeGroup.lift (magnusElemUnit α)

/-- Definitional formula for `magnusPowerSeriesHom`. -/
theorem magnusPowerSeriesHom_def (α : Type u) :
    magnusPowerSeriesHom α = FreeGroup.lift (magnusElemUnit α) := rfl

/-- Evaluation of `magnusPowerSeriesHom` on a free generator `FreeGroup.of i` inside `ℤ⟨⟨α⟩⟩`. -/
@[simp, grind =]
theorem magnusPowerSeriesHom_of (α : Type u) (i : α) :
    (((magnusPowerSeriesHom α (FreeGroup.of i) : magnusUnitGroup α) :
      (WordSeries α ℤ)ˣ) : WordSeries α ℤ) = 1 + WordSeries.X i := by
  rw [magnusPowerSeriesHom_def, FreeGroup.lift_apply_of, coe_magnusElemUnit]

private abbrev unitVal {α : Type*} (u : magnusUnitGroup α) : WordSeries α ℤ :=
  ((u : (WordSeries α ℤ)ˣ) : WordSeries α ℤ)

private lemma unitVal_one {α : Type*} : unitVal (1 : magnusUnitGroup α) = 1 := rfl

private lemma unitVal_mul {α : Type*} (u v : magnusUnitGroup α) :
    unitVal (u * v) = unitVal u * unitVal v := rfl

private lemma unitVal_mul_inv {α : Type*} (u : magnusUnitGroup α) :
    unitVal u * unitVal u⁻¹ = 1 := by rw [← unitVal_mul, mul_inv_cancel, unitVal_one]

private lemma unitVal_inv_mul {α : Type*} (u : magnusUnitGroup α) :
    unitVal u⁻¹ * unitVal u = 1 := by rw [← unitVal_mul, inv_mul_cancel, unitVal_one]

private lemma unitVal_pow {α : Type*} (u : magnusUnitGroup α) :
    ∀ k : ℕ, unitVal (u ^ k) = (unitVal u) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, unitVal_mul, unitVal_pow u k]

private lemma unitVal_inv_magnusElemUnit {α : Type u} (x : α) :
    unitVal (magnusElemUnit α x)⁻¹ = wsElemInvSeries x := rfl

private lemma coeff_of_unitVal_mul {α : Type*} (x : α) (u v : magnusUnitGroup α) :
    coeff (FreeMonoid.of x) (unitVal (u * v)) =
      coeff (FreeMonoid.of x) (unitVal u) + coeff (FreeMonoid.of x) (unitVal v) := by
  have h1 : coeff (FreeMonoid.of x * 1) (unitVal u * unitVal v) =
      coeff (FreeMonoid.of x) (unitVal v) + coeff (FreeMonoid.of x) (unitVal u) := by
    rw [← coeff_wsLeftDeriv, wsLeftDeriv_mul, coeff_add, coeff_C_mul,
      constantCoeff_coe_magnusUnitGroup, one_mul, coeff_wsLeftDeriv, mul_one,
      coeff_mul, Finset.sum_eq_single (1, 1), coeff_wsLeftDeriv, mul_one,
      ← constantCoeff_apply, constantCoeff_coe_magnusUnitGroup, mul_one]
    · intro p hp hne
      have hp2 := List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList
        (Finset.mem_mulAntidiagonal.mp hp))
      exact (hne (Prod.ext (FreeMonoid.ext hp2.1) (FreeMonoid.ext hp2.2))).elim
    · simp
  simpa [unitVal_mul, add_comm] using h1

private lemma coeff_of_magnusElemUnit_zpow {α : Type u} (x : α) (e : ℤ) :
    coeff (FreeMonoid.of x) (unitVal (magnusElemUnit α x ^ e)) = e := by
  let : DecidableEq α := Classical.decEq α
  have hpos : ∀ n : ℕ, coeff (FreeMonoid.of x) (unitVal (magnusElemUnit α x ^ n)) = n := by
    intro n; induction n with
    | zero => simp [unitVal_one]
    | succ k ih =>
      rw [pow_succ, coeff_of_unitVal_mul, ih]
      change (k : ℤ) + coeff (FreeMonoid.of x) (1 + WordSeries.X x) = ↑(k + 1); simp
  have hinv : coeff (FreeMonoid.of x) (unitVal (magnusElemUnit α x)⁻¹) = -1 := by
    rw [unitVal_inv_magnusElemUnit]; simp [wsElemInvSeries]
  have hneg : ∀ n : ℕ,
      coeff (FreeMonoid.of x) (unitVal ((magnusElemUnit α x)⁻¹ ^ n)) = -(n : ℤ) := by
    intro n; induction n with
    | zero => simp [unitVal_one]
    | succ k ih => rw [pow_succ, coeff_of_unitVal_mul, ih, hinv]; push_cast; ring
  cases e with
  | ofNat n => exact hpos n
  | negSucc n => rw [zpow_negSucc, ← inv_pow, hneg (n + 1)]; omega

private def IsLetterSupported {α : Type*} (x : α) (f : WordSeries α ℤ) : Prop :=
  ∀ w : FreeMonoid α, (∃ y ∈ w.toList, y ≠ x) → coeff w f = 0

private lemma isLetterSupported_one {α : Type*} (x : α) :
    IsLetterSupported x (1 : WordSeries α ℤ) := by
  let : DecidableEq α := Classical.decEq α
  rintro w ⟨y, hy, _⟩; rw [coeff_one]
  exact ite_eq_right fun hw1 ↦ by rw [hw1, FreeMonoid.toList_one] at hy; simp at hy

private lemma isLetterSupported_mul {α : Type*} {x : α} {f g : WordSeries α ℤ}
    (hf : IsLetterSupported x f) (hg : IsLetterSupported x g) :
    IsLetterSupported x (f * g) := fun w ⟨y, hy, hyx⟩ ↦ by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlist := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
  rw [← hlist, FreeMonoid.toList_mul, List.mem_append] at hy
  rcases hy with hy1 | hy2
  · rw [hf p.1 ⟨y, hy1, hyx⟩, zero_mul]
  · rw [hg p.2 ⟨y, hy2, hyx⟩, mul_zero]

private lemma isLetterSupported_magnusElemUnit_zpow {α : Type u} (x : α) (e : ℤ) :
    IsLetterSupported x (unitVal (magnusElemUnit α x ^ e)) := by
  let : DecidableEq α := Classical.decEq α
  have hpos : ∀ n : ℕ, IsLetterSupported x (unitVal (magnusElemUnit α x ^ n)) := fun n ↦ by
    induction n with
    | zero => simpa [unitVal_one] using isLetterSupported_one x
    | succ k ih =>
      rw [pow_succ, unitVal_mul]
      refine isLetterSupported_mul ih fun w ⟨y, hy, hyx⟩ ↦ ?_
      change coeff w (1 + WordSeries.X x : WordSeries α ℤ) = 0
      rw [coeff_add, isLetterSupported_one x w ⟨y, hy, hyx⟩, zero_add, coeff_X]
      exact ite_eq_right fun hwx ↦ by
        rw [hwx, FreeMonoid.toList_of, List.mem_singleton] at hy; exact hyx hy
  have hneg : ∀ n : ℕ, IsLetterSupported x (unitVal ((magnusElemUnit α x)⁻¹ ^ n)) := fun n ↦ by
    induction n with
    | zero => simpa [unitVal_one] using isLetterSupported_one x
    | succ k ih =>
      rw [pow_succ, unitVal_mul]
      refine isLetterSupported_mul ih fun w ⟨y, hy, hyx⟩ ↦ ?_
      rw [unitVal_inv_magnusElemUnit, wsElemInvSeries, coeff_mk]
      exact ite_eq_right fun hall ↦ hyx (hall y hy)
  cases e with
  | ofNat n => simpa using hpos n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hneg (n + 1)

private lemma coeff_magnusElem_zpow_mul_ne {α : Type u} (x : α) (e : ℤ) {y : α} (hyx : y ≠ x)
    (w : List α) (G : WordSeries α ℤ) :
    coeff (FreeMonoid.ofList (y :: w)) (unitVal (magnusElemUnit α x ^ e) * G) =
      coeff (FreeMonoid.ofList (y :: w)) G := by
  have hd0 : wsLeftDeriv y (unitVal (magnusElemUnit α x ^ e)) = 0 := by
    ext v; rw [coeff_wsLeftDeriv, coeff_zero]
    exact isLetterSupported_magnusElemUnit_zpow x e _ ⟨y, by simp, hyx⟩
  rw [FreeMonoid.ofList_cons, ← coeff_wsLeftDeriv, wsLeftDeriv_mul,
    constantCoeff_coe_magnusUnitGroup, _root_.map_one, one_mul, hd0, zero_mul, add_zero,
    coeff_wsLeftDeriv]

private lemma coeff_magnusElem_zpow_mul_eq_ne {α : Type u} (x : α) (e : ℤ) {y : α} (hyx : y ≠ x)
    (w : List α) (G : WordSeries α ℤ) :
    coeff (FreeMonoid.ofList (x :: y :: w)) (unitVal (magnusElemUnit α x ^ e) * G) =
      coeff (FreeMonoid.ofList (x :: y :: w)) G + e * coeff (FreeMonoid.ofList (y :: w)) G := by
  set f : WordSeries α ℤ := unitVal (magnusElemUnit α x ^ e)
  have hf_cst : constantCoeff (wsLeftDeriv x f) = e := by
    rw [constantCoeff_apply, coeff_wsLeftDeriv, mul_one]; exact coeff_of_magnusElemUnit_zpow x e
  have hdd0 : wsLeftDeriv y (wsLeftDeriv x f) = 0 := by
    ext v; rw [coeff_wsLeftDeriv, coeff_wsLeftDeriv, coeff_zero]
    exact isLetterSupported_magnusElemUnit_zpow x e _ ⟨y, by simp, hyx⟩
  have hadd : ∀ p q : WordSeries α ℤ, wsLeftDeriv y (p + q) = wsLeftDeriv y p + wsLeftDeriv y q :=
    fun _ _ ↦ by ext v; simp [coeff_wsLeftDeriv]
  rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, ← coeff_wsLeftDeriv, ← coeff_wsLeftDeriv,
    wsLeftDeriv_mul, constantCoeff_coe_magnusUnitGroup, _root_.map_one, one_mul, hadd,
    wsLeftDeriv_mul, hf_cst, hdd0, zero_mul, add_zero, coeff_add, coeff_wsLeftDeriv,
    coeff_wsLeftDeriv, coeff_C_mul, coeff_wsLeftDeriv]

private lemma coeff_magnusPowerSeriesHom_syllableProd {α : Type u} :
    ∀ (s : List (α × ℤ)), FreeGroup.IsSyllableNormal s →
      (∀ (v : List α), v.IsChain (· ≠ ·) → s.length < v.length →
        coeff (FreeMonoid.ofList v) (unitVal (magnusPowerSeriesHom α (FreeGroup.syllableProd s))) =
          0) ∧
      coeff (FreeMonoid.ofList (s.map Prod.fst))
          (unitVal (magnusPowerSeriesHom α (FreeGroup.syllableProd s))) =
        (s.map Prod.snd).prod
  | [], _ => ⟨fun v _ hv ↦ by
      let : DecidableEq α := Classical.decEq α
      rcases v with _ | ⟨y, v'⟩; · simp at hv
      rw [FreeGroup.syllableProd_nil, _root_.map_one, unitVal_one, coeff_one]
      exact ite_eq_right fun h1 ↦ by
        have hlen := congrArg (fun u : FreeMonoid α ↦ u.toList.length) h1; simp at hlen,
    by simp [unitVal_one]⟩
  | (x, e) :: s', hs => by
    obtain ⟨hs0, hsc⟩ := FreeGroup.isSyllableNormal_iff.mp hs
    have hs' : FreeGroup.IsSyllableNormal s' :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun a ha ↦ hs0 a (List.mem_cons_of_mem _ ha), hsc.tail⟩
    obtain ⟨ih_zero, ih_prod⟩ := coeff_magnusPowerSeriesHom_syllableProd s' hs'
    have hmul_s : unitVal (magnusPowerSeriesHom α (FreeGroup.syllableProd ((x, e) :: s'))) =
        unitVal (magnusElemUnit α x ^ e) *
          unitVal (magnusPowerSeriesHom α (FreeGroup.syllableProd s')) := by
      rw [FreeGroup.syllableProd_cons, _root_.map_mul, _root_.map_zpow, magnusPowerSeriesHom_def,
        FreeGroup.lift_apply_of, unitVal_mul]
    refine ⟨fun v hv_chain hv_len ↦ ?_, ?_⟩
    · rcases v with _ | ⟨y₁, _ | ⟨y₂, w⟩⟩
      · simp at hv_len
      · simp at hv_len
      · have hy12 : y₁ ≠ y₂ := (List.isChain_cons_cons.mp hv_chain).1
        have hv_len' : s'.length < (y₁ :: y₂ :: w).length := by
          simp only [List.length_cons] at hv_len ⊢; omega
        have hv'_len' : s'.length < (y₂ :: w).length := by
          simp only [List.length_cons] at hv_len ⊢; omega
        rw [hmul_s]
        by_cases hy1x : y₁ = x
        · subst hy1x
          rw [coeff_magnusElem_zpow_mul_eq_ne y₁ e hy12.symm w,
            ih_zero (y₁ :: y₂ :: w) hv_chain hv_len',
            ih_zero (y₂ :: w) hv_chain.tail hv'_len', mul_zero, add_zero]
        · rw [coeff_magnusElem_zpow_mul_ne x e hy1x (y₂ :: w),
            ih_zero (y₁ :: y₂ :: w) hv_chain hv_len']
    · rw [hmul_s]
      rcases s' with _ | ⟨⟨x₂, e₂⟩, s''⟩
      · simp only [FreeGroup.syllableProd_nil, _root_.map_one, unitVal_one, mul_one,
          List.map, List.prod_cons, List.prod_nil]
        simpa [FreeMonoid.ofList_singleton] using coeff_of_magnusElemUnit_zpow x e
      · have hx12 : x ≠ x₂ := (List.isChain_cons_cons.mp hsc).1
        have hmap_chain : (x :: x₂ :: s''.map Prod.fst).IsChain (· ≠ ·) := by
          simpa using List.isChain_map_of_isChain Prod.fst (fun _ _ h ↦ h) hsc
        simp only [List.map_cons, List.prod_cons] at ih_prod ⊢
        rw [coeff_magnusElem_zpow_mul_eq_ne x e hx12.symm (s''.map Prod.fst),
          ih_zero (x :: x₂ :: s''.map Prod.fst) hmap_chain (by simp), zero_add, ih_prod]

/-- **Magnus's Injectivity Theorem**: the Magnus homomorphism
`magnusPowerSeriesHom α : FreeGroup α →* magnusUnitGroup α` is injective for every alphabet `α`. -/
theorem magnusPowerSeries_injective_freeGroup (α : Type u) :
    Function.Injective (magnusPowerSeriesHom α) := by
  let : DecidableEq α := Classical.decEq α
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  obtain ⟨s, hs, rfl⟩ := FreeGroup.exists_isSyllableNormal w
  rcases s with _ | ⟨⟨x, e⟩, s'⟩; · exact FreeGroup.syllableProd_nil
  exfalso
  have hcoeff := (coeff_magnusPowerSeriesHom_syllableProd ((x, e) :: s') hs).2
  have hprod_ne : (((x, e) :: s').map Prod.snd).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ by
      obtain ⟨a, ha, ha0⟩ := List.mem_map.mp h0
      exact (FreeGroup.isSyllableNormal_iff.mp hs).1 a ha ha0
  have hcoeff_zero : coeff (FreeMonoid.ofList (((x, e) :: s').map Prod.fst))
      (unitVal (magnusPowerSeriesHom α (FreeGroup.syllableProd ((x, e) :: s')))) = 0 := by
    rw [hw, unitVal_one, coeff_one]
    exact ite_eq_right fun h1 ↦ by
      have hlen := congrArg (fun u : FreeMonoid α ↦ u.toList.length) h1; simp at hlen
  exact hprod_ne (hcoeff.symm.trans hcoeff_zero)

/-- The `n`-th **Magnus congruence subgroup** `M_n^U(α) ≤ magnusUnitGroup α`, consisting of
Magnus units `u` satisfying `u - 1 ∈ filtration n`. -/
noncomputable def magnusCongruenceSubgroup (α : Type u) (n : ℕ) :
    Subgroup (magnusUnitGroup α) where
  carrier := {u | ((u : (WordSeries α ℤ)ˣ) : WordSeries α ℤ) - 1 ∈
    filtration (ι := α) (R := ℤ) n}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have hid : unitVal (u * v) - 1 =
        (unitVal u - 1) * (unitVal v - 1) + (unitVal u - 1) + (unitVal v - 1) := by
      rw [unitVal_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one]
      abel_nf
      simp only [neg_smul, one_smul, one_mul]
      abel
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    change unitVal (u * v) - 1 ∈ filtration n
    rw [hid]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ hu) hv
    exact filtration_antitone (Nat.le_add_right n n) (mul_mem_filtration hu hv)
  inv_mem' {u} hu := by
    have hid : unitVal u⁻¹ - 1 = -(unitVal u⁻¹ * (unitVal u - 1)) := by
      rw [mul_sub, mul_one, unitVal_inv_mul, neg_sub]
    rw [Set.mem_ofPred_eq] at hu ⊢
    change unitVal u⁻¹ - 1 ∈ filtration n
    rw [hid]
    exact (filtration (ι := α) (R := ℤ) n).neg_mem_iff.mpr (Ideal.mul_mem_left _ _ hu)

/-- Membership characterization for `magnusCongruenceSubgroup`. -/
@[simp, grind =]
theorem mem_magnusCongruenceSubgroup_iff {α : Type u} {n : ℕ} {u : magnusUnitGroup α} :
    u ∈ magnusCongruenceSubgroup α n ↔
      ((u : (WordSeries α ℤ)ˣ) : WordSeries α ℤ) - 1 ∈
        filtration (ι := α) (R := ℤ) n := Iff.rfl

private lemma mul_mem_filtration_right {ι R : Type*} [Ring R] {f g : WordSeries ι R}
    {n : ℕ} (hf : f ∈ filtration n) : f * g ∈ filtration n := by
  have hg : g ∈ filtration (ι := ι) (R := R) 0 := by
    rw [filtration_zero]
    exact Submodule.mem_top
  simpa using mul_mem_filtration hf hg

/-- Every Magnus congruence subgroup `magnusCongruenceSubgroup α n` is normal in
`magnusUnitGroup α`. -/
instance instNormalMagnusCongruenceSubgroup (α : Type u) (n : ℕ) :
    (magnusCongruenceSubgroup α n).Normal where
  conj_mem u hu g := by
    rw [mem_magnusCongruenceSubgroup_iff] at hu ⊢
    change unitVal (g * u * g⁻¹) - 1 ∈ filtration n
    have hid : unitVal (g * u * g⁻¹) - 1 =
        unitVal g * (unitVal u - 1) * unitVal g⁻¹ := by
      rw [unitVal_mul, unitVal_mul, mul_sub, mul_one, sub_mul, unitVal_mul_inv]
    rw [hid]
    exact mul_mem_filtration_right (Ideal.mul_mem_left _ _ hu)

private lemma commutator_unitVal_sub_one {α : Type*} (u v : magnusUnitGroup α) :
    unitVal ⁅u, v⁆ - 1 =
      ((unitVal u - 1) * (unitVal v - 1) - (unitVal v - 1) * (unitVal u - 1)) *
        unitVal u⁻¹ * unitVal v⁻¹ := by
  change unitVal (u * v * u⁻¹ * v⁻¹) - 1 = _
  rw [unitVal_mul, unitVal_mul, unitVal_mul]
  have hu : unitVal u * unitVal u⁻¹ = 1 := unitVal_mul_inv u
  have hv : unitVal v * unitVal v⁻¹ = 1 := unitVal_mul_inv v
  have h1 : unitVal u * unitVal v * unitVal u⁻¹ * unitVal v⁻¹ - 1 =
      (unitVal u * unitVal v - unitVal v * unitVal u) * unitVal u⁻¹ * unitVal v⁻¹ := by
    rw [sub_mul, sub_mul, mul_assoc (unitVal v) (unitVal u) (unitVal u⁻¹), hu, mul_one, hv,
      sub_left_inj, mul_assoc (unitVal u) (unitVal v) (unitVal u⁻¹)]
  have h2 : (unitVal u - 1) * (unitVal v - 1) - (unitVal v - 1) * (unitVal u - 1) =
      unitVal u * unitVal v - unitVal v * unitVal u := by
    rw [sub_mul, sub_mul, one_mul, one_mul, mul_sub, mul_sub, mul_one, mul_one]
    abel_nf
  rw [h1, h2]

private lemma commutator_mem_magnusCongruenceSubgroup {α : Type u} {m n : ℕ}
    {u v : magnusUnitGroup α}
    (hu : u ∈ magnusCongruenceSubgroup α m) (hv : v ∈ magnusCongruenceSubgroup α n) :
    ⁅u, v⁆ ∈ magnusCongruenceSubgroup α (m + n) := by
  rw [mem_magnusCongruenceSubgroup_iff] at hu hv ⊢
  change unitVal ⁅u, v⁆ - 1 ∈ filtration (m + n)
  rw [commutator_unitVal_sub_one]
  refine mul_mem_filtration_right (mul_mem_filtration_right ?_)
  exact Ideal.sub_mem _ (mul_mem_filtration hu hv)
    (Nat.add_comm n m ▸ mul_mem_filtration hv hu)

private lemma magnusCongruenceSubgroup_one (α : Type u) :
    magnusCongruenceSubgroup α 1 = ⊤ := by
  ext u
  simp only [mem_magnusCongruenceSubgroup_iff, filtration_one, RingHom.mem_ker, map_sub,
    constantCoeff_coe_magnusUnitGroup, map_one, sub_self, Subgroup.mem_top]

/-- The `n`-th **Magnus congruence subgroup** `freeGroupMagnusSubgroup α n ≤ FreeGroup α`,
defined as the preimage of `magnusCongruenceSubgroup α n` along `magnusPowerSeriesHom α`. -/
@[expose] noncomputable def freeGroupMagnusSubgroup (α : Type u) (n : ℕ) :
    Subgroup (FreeGroup α) :=
  (magnusCongruenceSubgroup α n).comap (magnusPowerSeriesHom α)

/-- Definitional formula for `freeGroupMagnusSubgroup`. -/
theorem freeGroupMagnusSubgroup_def (α : Type u) (n : ℕ) :
    freeGroupMagnusSubgroup α n =
      (magnusCongruenceSubgroup α n).comap (magnusPowerSeriesHom α) := rfl

/-- Membership characterization for `freeGroupMagnusSubgroup`. -/
@[simp, grind =]
theorem mem_freeGroupMagnusSubgroup_iff {α : Type u} {n : ℕ} {g : FreeGroup α} :
    g ∈ freeGroupMagnusSubgroup α n ↔
      magnusPowerSeriesHom α g ∈ magnusCongruenceSubgroup α n := Iff.rfl

/-- Every Magnus congruence subgroup `freeGroupMagnusSubgroup α n` is normal in `FreeGroup α`. -/
instance instNormalFreeGroupMagnusSubgroup (α : Type u) (n : ℕ) :
    (freeGroupMagnusSubgroup α n).Normal :=
  Subgroup.Normal.comap (instNormalMagnusCongruenceSubgroup α n) (magnusPowerSeriesHom α)

/-- **Trivial intersection (residual separation) of Magnus congruence subgroups**:
`⨅ n : ℕ, freeGroupMagnusSubgroup α n = ⊥`. -/
theorem iInf_freeGroupMagnusSubgroup_eq_bot (α : Type u) :
    (⨅ n : ℕ, freeGroupMagnusSubgroup α n) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply magnusPowerSeries_injective_freeGroup α
  rw [map_one]
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_one, Units.val_one, ← sub_eq_zero]
  apply eq_zero_of_mem_filtration
  intro n
  have hn : g ∈ freeGroupMagnusSubgroup α n :=
    (Subgroup.mem_iInf (S := freeGroupMagnusSubgroup α)).mp hg n
  rwa [mem_freeGroupMagnusSubgroup_iff, mem_magnusCongruenceSubgroup_iff] at hn

private lemma one_add_pow_sub_one_mem_filtration {α : Type*} (f : WordSeries α ℤ) (d : ℕ)
    (hf : f ∈ filtration (ι := α) (R := ℤ) d) :
    ∀ k : ℕ, (1 + f) ^ k - 1 ∈ filtration (ι := α) (R := ℤ) d
  | 0 => by simp
  | m + 1 => by
    have hid : (1 + f) ^ (m + 1) - 1 =
        ((1 + f) ^ m - 1) * f + ((1 + f) ^ m - 1) + f := by
      rw [pow_succ, mul_add, mul_one, sub_mul, one_mul]
      abel_nf
    rw [hid]
    exact Ideal.add_mem _
      (Ideal.add_mem _ (mul_mem_filtration_right (one_add_pow_sub_one_mem_filtration f d hf m))
        (one_add_pow_sub_one_mem_filtration f d hf m)) hf

private lemma coeff_pow_one_add_eq {α : Type*} (f : WordSeries α ℤ) (d : ℕ) (hd : 0 < d)
    (hf : f ∈ filtration (ι := α) (R := ℤ) d) (w : FreeMonoid α) (hw : w.toList.length = d) :
    ∀ k : ℕ, coeff w ((1 + f) ^ k) = (k : ℤ) * coeff w f
  | 0 => by
    have hw1 : w ≠ 1 := FreeMonoid.ne_one_iff_length_pos.mpr (by omega)
    simp [hw1]
  | k + 1 => by
    rw [pow_succ, mul_add, mul_one, coeff_add, coeff_pow_one_add_eq f d hd hf w hw k]
    have hmul : coeff w ((1 + f) ^ k * f) = coeff w f := by
      have hpow_mem := one_add_pow_sub_one_mem_filtration f d hf k
      have hprod_mem : ((1 + f) ^ k - 1) * f ∈ filtration (ι := α) (R := ℤ) (d + d) :=
        mul_mem_filtration hpow_mem hf
      have hzero : coeff w (((1 + f) ^ k - 1) * f) = 0 :=
        (mem_filtration _ _).mp hprod_mem w (by omega)
      rw [sub_mul, one_mul, sub_eq_add_neg, coeff_add, coeff_neg, add_neg_eq_zero] at hzero
      exact hzero
    rw [hmul]
    push_cast
    ring

/-- **Torsion-freeness of Magnus congruence quotients**: for every alphabet `α` and every `n : ℕ`,
the quotient group `FreeGroup α ⧸ freeGroupMagnusSubgroup α n` is torsion-free (`IsMulTorsionFree`),
and every element of finite order in the quotient is trivial. -/
theorem quotient_freeGroupMagnusSubgroup_isMulTorsionFree (α : Type u) (n : ℕ) :
    IsMulTorsionFree (FreeGroup α ⧸ freeGroupMagnusSubgroup α n) := by
  classical
  refine { eq_of_pow_eq_pow_of_commute := ?_ }
  intro k hk a b hab hpow
  suffices h : ∀ x : FreeGroup α ⧸ freeGroupMagnusSubgroup α n, x ^ k = 1 → x = 1 by
    have hcomm : Commute a b⁻¹ := hab.inv_right
    have hmul : (a * b⁻¹) ^ k = 1 := by
      rw [hcomm.mul_pow, inv_pow, hpow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (h (a * b⁻¹) hmul)
  intro q hqk
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change ((g ^ k : FreeGroup α) : FreeGroup α ⧸ freeGroupMagnusSubgroup α n) = 1 at hqk
  rw [QuotientGroup.eq_one_iff, mem_freeGroupMagnusSubgroup_iff,
    mem_magnusCongruenceSubgroup_iff, map_pow] at hqk
  rw [QuotientGroup.eq_one_iff, mem_freeGroupMagnusSubgroup_iff, mem_magnusCongruenceSubgroup_iff]
  by_contra hg_not
  let u := magnusPowerSeriesHom α g
  let f : WordSeries α ℤ := unitVal u - 1
  have hf1 : f ∈ filtration (ι := α) (R := ℤ) 1 := by
    rw [filtration_one, RingHom.mem_ker, map_sub, constantCoeff_coe_magnusUnitGroup, map_one,
      sub_self]
  let S : Set ℕ := {m : ℕ | f ∉ filtration (ι := α) (R := ℤ) (m + 1)}
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    simp at hg_not
  have hSne : S.Nonempty := by
    refine ⟨n - 1, ?_⟩
    rw [Set.mem_ofPred_eq, show n - 1 + 1 = n by omega]
    exact hg_not
  let m := Nat.find hSne
  have hm_spec : f ∉ filtration (ι := α) (R := ℤ) (m + 1) := Nat.find_spec hSne
  have hm_le : m ≤ n - 1 := Nat.find_min' hSne (by
    rw [Set.mem_ofPred_eq, show n - 1 + 1 = n by omega]
    exact hg_not)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, zero_add] at hm_spec
    exact hm_spec hf1
  have hf_mem : f ∈ filtration (ι := α) (R := ℤ) m := by
    by_contra hnot
    have hlt : m - 1 < m := by omega
    have hmem_S : m - 1 ∈ S := by
      rw [Set.mem_ofPred_eq, show m - 1 + 1 = m by omega]
      exact hnot
    exact Nat.find_min hSne hlt hmem_S
  rw [mem_filtration] at hm_spec
  push Not at hm_spec
  obtain ⟨w, hw_lt, hw_ne⟩ := hm_spec
  have hw_len : w.toList.length = m := by
    have hge : ¬ w.toList.length < m := fun h ↦ hw_ne ((mem_filtration _ _).mp hf_mem w h)
    omega
  have hu_eq : unitVal u = 1 + f := by simp [f]
  have hpow_coeff : coeff w (unitVal (u ^ k)) = (k : ℤ) * coeff w f := by
    rw [unitVal_pow, hu_eq]
    exact coeff_pow_one_add_eq f m hm_pos hf_mem w hw_len k
  have hpow_zero : coeff w (unitVal (u ^ k) - 1) = 0 :=
    (mem_filtration _ _).mp hqk w (by omega)
  have hw1 : w ≠ 1 := FreeMonoid.ne_one_iff_length_pos.mpr (by omega)
  have h1_zero : coeff w (1 : WordSeries α ℤ) = 0 := by
    simp [hw1]
  rw [sub_eq_add_neg, coeff_add, coeff_neg, h1_zero, neg_zero, add_zero, hpow_coeff] at hpow_zero
  rcases mul_eq_zero.mp hpow_zero with hk0 | hf0
  · exact hk (Int.natCast_eq_zero.mp hk0)
  · exact hw_ne hf0

/-- Explicit finite-order statement for `FreeGroup α ⧸ freeGroupMagnusSubgroup α n`:
every torsion element is equal to `1`. -/
theorem quotient_freeGroupMagnusSubgroup_torsionFree (α : Type u) (n : ℕ) :
    ∀ q : FreeGroup α ⧸ freeGroupMagnusSubgroup α n, IsOfFinOrder q → q = 1 := by
  have := quotient_freeGroupMagnusSubgroup_isMulTorsionFree α n
  intro q hq
  exact hq.eq_one'

/-- **Lower central series containment**: for every `n : ℕ`, the `n`-th term of the lower central
series of `FreeGroup α` is contained in `freeGroupMagnusSubgroup α (n + 1)`. -/
theorem lowerCentralSeries_le_freeGroupMagnusSubgroup (α : Type u) (n : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup α)) n ≤
      freeGroupMagnusSubgroup α (n + 1) := by
  induction n with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, zero_add]
    intro g _
    rw [mem_freeGroupMagnusSubgroup_iff, magnusCongruenceSubgroup_one]
    exact Subgroup.mem_top _
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ _
    rw [mem_freeGroupMagnusSubgroup_iff, map_commutatorElement]
    have hg₁' := ih hg₁
    rw [mem_freeGroupMagnusSubgroup_iff] at hg₁'
    have hg₂' : magnusPowerSeriesHom α g₂ ∈ magnusCongruenceSubgroup α 1 := by
      rw [magnusCongruenceSubgroup_one]
      exact Subgroup.mem_top _
    exact commutator_mem_magnusCongruenceSubgroup hg₁' hg₂'

/-- **Nilpotency of Magnus congruence quotients**: for every alphabet `α` and every `n : ℕ`,
the quotient group `FreeGroup α ⧸ freeGroupMagnusSubgroup α n` is nilpotent (`Group.IsNilpotent`).
-/
theorem quotient_freeGroupMagnusSubgroup_isNilpotent (α : Type u) (n : ℕ) :
    Group.IsNilpotent (FreeGroup α ⧸ freeGroupMagnusSubgroup α n) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  rw [eq_bot_iff]
  intro q hq
  have hmap : (⊤ : Subgroup (FreeGroup α)).map (QuotientGroup.mk' (freeGroupMagnusSubgroup α n)) =
      ⊤ :=
    MonoidHom.range_eq_map (QuotientGroup.mk' (freeGroupMagnusSubgroup α n)) ▸
      MonoidHom.range_eq_top_of_surjective
        (QuotientGroup.mk' (freeGroupMagnusSubgroup α n))
        (QuotientGroup.mk'_surjective (freeGroupMagnusSubgroup α n))
  rw [← hmap, ← Subgroup.map_lowerCentralSeries] at hq
  rcases hq with ⟨g, hg, rfl⟩
  rw [QuotientGroup.mk'_apply, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have hle : freeGroupMagnusSubgroup α (n + 1) ≤ freeGroupMagnusSubgroup α n := fun x hx ↦
    filtration_antitone (Nat.le_succ n) hx
  exact hle (lowerCentralSeries_le_freeGroupMagnusSubgroup α n hg)

/-- **Magnus's Residual Torsion-Free Nilpotence Theorem for Free Groups**: for every alphabet `α`
and every nonidentity element `g ≠ 1` in `FreeGroup α`, there exists a normal subgroup
`N ⊴ FreeGroup α` such that `FreeGroup α ⧸ N` is nilpotent and torsion-free, and `g ∉ N`. -/
theorem freeGroup_residually_torsionFree_nilpotent (α : Type u) (g : FreeGroup α) (hg : g ≠ 1) :
    ∃ (N : Subgroup (FreeGroup α)) (_ : N.Normal),
      Group.IsNilpotent (FreeGroup α ⧸ N) ∧
      (∀ q : FreeGroup α ⧸ N, IsOfFinOrder q → q = 1) ∧
      g ∉ N := by
  have hnot_inf : g ∉ ⨅ n : ℕ, freeGroupMagnusSubgroup α n := by
    rw [iInf_freeGroupMagnusSubgroup_eq_bot α, Subgroup.mem_bot]
    exact hg
  rw [Subgroup.mem_iInf] at hnot_inf
  push Not at hnot_inf
  obtain ⟨n, hn⟩ := hnot_inf
  exact ⟨freeGroupMagnusSubgroup α n,
    instNormalFreeGroupMagnusSubgroup α n,
    quotient_freeGroupMagnusSubgroup_isNilpotent α n,
    quotient_freeGroupMagnusSubgroup_torsionFree α n,
    hn⟩

/-- **Magnus's Lower Central Series Intersection Theorem**: for every alphabet `α`, the
intersection of the lower central series of `FreeGroup α` is trivial:
`⨅ n : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup α)) n = ⊥`. -/
theorem iInf_lowerCentralSeries_freeGroup_eq_bot (α : Type u) :
    (⨅ n : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup α)) n) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hg1
  have hnot_inf : g ∉ ⨅ n : ℕ, freeGroupMagnusSubgroup α n := by
    rw [iInf_freeGroupMagnusSubgroup_eq_bot α, Subgroup.mem_bot]
    exact hg1
  rw [Subgroup.mem_iInf] at hnot_inf
  push Not at hnot_inf
  obtain ⟨n, hn⟩ := hnot_inf
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact hn (by simp [freeGroupMagnusSubgroup])
  · have hg_lcs := (Subgroup.mem_iInf
      (S := Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup α)))).mp hg (n - 1)
    have hle := lowerCentralSeries_le_freeGroupMagnusSubgroup α (n - 1)
    rw [show n - 1 + 1 = n by omega] at hle
    exact hn (hle hg_lcs)

/-! ### 5. Non-Vacuity Witnesses on `FreeGroup (Fin 2)` and `List Bool` -/

section Witnesses

/-- Binary Lyndon word witness: `[false, false, true, false, true]` is a Lyndon word whose
proper nonempty suffixes are all strictly lexicographically larger than the whole word. -/
theorem isLyndonWord_witness_00101 :
    IsLyndonWord [false, false, true, false, true] := by
  decide

/-- Duval standard factorization witness on `[false, false, true, false, true]`: splits into
`[false, false, true]` and `[false, true]`, both Lyndon words with
`[false, false, true] < [false, true]`. -/
theorem duvalStandardFactorization_witness_00101 :
    let w := [false, false, true, false, true]
    let uv := duvalStandardFactorization w isLyndonWord_witness_00101 (by decide)
    uv = ([false, false, true], [false, true]) ∧
      IsLyndonWord uv.1 ∧ IsLyndonWord uv.2 ∧ uv.1 < uv.2 := by
  decide

/-- Chen–Fox–Lyndon factorization witness on `[false, true, true, false, true, false, false, true]`:
factors uniquely into the lexicographically nonincreasing chain
`[[false, true, true], [false, true], [false, false, true]]`. -/
theorem chenFoxLyndonFactor_witness :
    chenFoxLyndonFactor [false, true, true, false, true, false, false, true] =
      [[false, true, true], [false, true], [false, false, true]] := by
  decide

/-- Witt necklace and free Lie algebra dimension witness on `2` generators in degree `3`:
`wittNecklaceCount 2 3 = 2` and `dim (FreeLieAlgebra ℚ (Fin 2))_3 = 2`. -/
theorem wittNecklaceCount_fin_two_three_witness :
    wittNecklaceCount 2 3 = 2 ∧
      Module.finrank ℚ (TauCeti.FreeLieAlgebra.homogeneousSubmodule ℚ (Fin 2) 3) = 2 := by
  refine ⟨FreeGroup.wittNecklace_two_three, ?_⟩
  rw [freeLieAlgebra_homogeneous_finrank_eq_witt ℚ (Fin 2) (by decide : 0 < 3),
    Fintype.card_fin]
  exact FreeGroup.wittNecklace_two_three

/-- Magnus congruence separation witness on `FreeGroup (Fin 2)`: the commutator
`⁅FreeGroup.of 0, FreeGroup.of 1⁆` is nontrivial and separated from `1` in a torsion-free
nilpotent quotient `FreeGroup (Fin 2) ⧸ N`. -/
theorem freeGroup_fin_two_commutator_witness :
    let g : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆
    g ≠ 1 ∧ ∃ (N : Subgroup (FreeGroup (Fin 2))) (_ : N.Normal),
      Group.IsNilpotent (FreeGroup (Fin 2) ⧸ N) ∧
      (∀ q : FreeGroup (Fin 2) ⧸ N, IsOfFinOrder q → q = 1) ∧
      g ∉ N := by
  have hne : (⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ : FreeGroup (Fin 2)) ≠ 1 := by
    intro h
    have hword : FreeGroup.toWord (⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ : FreeGroup (Fin 2)) =
        FreeGroup.toWord (1 : FreeGroup (Fin 2)) := congrArg FreeGroup.toWord h
    have hcomp : FreeGroup.toWord (⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ : FreeGroup (Fin 2)) =
        [(0, true), (1, true), (0, false), (1, false)] := by
      decide
    rw [hcomp, FreeGroup.toWord_one] at hword
    exact List.cons_ne_nil _ _ hword
  exact ⟨hne, freeGroup_residually_torsionFree_nilpotent (Fin 2) _ hne⟩

end Witnesses

end MagnusEmbedding

end Data.GrayKleeneLyndon
