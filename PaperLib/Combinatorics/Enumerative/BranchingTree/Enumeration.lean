module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.BranchingTree.Basic
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Root-Child Decomposition and Raney Fuss--Catalan Enumeration for `PaperLib.ArityTree`

This module develops the size-graded enumeration of uniform-arity branching trees
`PaperLib.ArityTree ι` indexed by their internal-vertex count `PaperLib.ArityTree.numInternal`
for finite branching alphabets `ι`. Via the recursive root decomposition at internal nodes, the
ordinary generating series `PaperLib.ArityTree.treeSeries ι` satisfies Raney's functional equation
`G(X) = 1 + X * G(X) ^ |ι|`, yielding exact Raney Fuss--Catalan, Fuss--Catalan
(`PaperLib.Nat.fussCatalan`), small-arity, binary-tree, and branch-restricted enumeration
formulas.

## Main definitions

* `PaperLib.ArityTree.zeroEquiv`, `PaperLib.ArityTree.succEquiv`,
  `PaperLib.ArityTree.instFintypeSized`: recursive root-child decomposition equivalences and
  finiteness of graded tree levels.
* `PaperLib.ArityTree.treeSeries`: ordinary generating series over `ℤ` enumerating
  `PaperLib.ArityTree ι` by internal-vertex count.
* `PaperLib.ArityTree.equivTreesOfNumNodesEq`: level-preserving bijection between
  `PaperLib.ArityTree (Fin 2)` and Mathlib's `BinaryTree.treesOfNumNodesEq`.
* `PaperLib.ArityTree.instFintypeAllBranchesIn`: finiteness of graded branch-restricted tree
  levels.

## Main results

* `PaperLib.ArityTree.card_zero`, `PaperLib.ArityTree.card_one`, `PaperLib.ArityTree.card_succ`:
  base counts and recursive cardinality recurrence for graded tree levels.
* `PaperLib.ArityTree.treeSeries_eq_one_add_X_mul_pow`,
  `PaperLib.ArityTree.eq_map_treeSeries_iff`,
  `PaperLib.ArityTree.treeSeries_eq_map_raneyCatalanSeries`: Raney's functional equation,
  uniqueness over any commutative ring, and identification with `PowerSeries.raneyCatalanSeries`.
* `PaperLib.ArityTree.card_arityTree_numInternal`,
  `PaperLib.ArityTree.mul_card_arityTree_numInternal_eq_choose`,
  `PaperLib.ArityTree.card_arityTree_numInternal_eq_choose_div`,
  `PaperLib.ArityTree.card_arityTree_numInternal_eq_fussCatalan`,
  `PaperLib.ArityTree.mul_card_arityTree_numInternal_eq_choose_of_pos`: Raney Fuss--Catalan
  enumeration, exact binomial divisibility, and `PaperLib.Nat.fussCatalan` reformulation for
  nonempty finite alphabets.
* `PaperLib.ArityTree.card_arityTree_fin2_eq_catalan`, `PaperLib.ArityTree.card_arityTree_fin1`,
  `PaperLib.ArityTree.card_arityTree_empty`, `PaperLib.ArityTree.card_arityTree_of_card_eq_two`,
  `PaperLib.ArityTree.card_arityTree_of_card_eq_one`,
  `PaperLib.ArityTree.card_arityTree_of_isEmpty`,
  `PaperLib.ArityTree.card_arityTree_eq_card_binaryTree`: small-arity specializations and binary
  tree cardinality bridge.
* `PaperLib.ArityTree.card_arityTree_allBranchesIn`,
  `PaperLib.ArityTree.card_arityTree_allBranchesIn_finset`,
  `PaperLib.ArityTree.card_arityTree_allBranchesIn_eq_fussCatalan`: Raney and
  `PaperLib.Nat.fussCatalan` enumeration for branch-restricted trees.

## References

* G. N. Raney, *Functional composition patterns and power series reversion*,
  Trans. Amer. Math. Soc. **94** (1960), 441–451,
  DOI: `10.1090/s0002-9947-1960-0114765-9`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed.,
  Cambridge University Press, 2012, ISBN: `978-1-107-60262-5`.
* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015,
  DOI: `10.1017/cbo9781139871495`.
-/

public section

namespace PaperLib

namespace ArityTree

section Decomposition

private theorem succSigma_ext {ι : Type*} [Fintype ι] {n : ℕ}
    {g₁ g₂ : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n}}
    (hg : g₁ = g₂)
    {f₁ : ∀ i, {t : ArityTree ι // t.numInternal = (g₁.1 i).1}}
    {f₂ : ∀ i, {t : ArityTree ι // t.numInternal = (g₂.1 i).1}}
    (hf : ∀ i, (f₁ i).1 = (f₂ i).1) :
    (⟨g₁, f₁⟩ : Σ g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n},
      ∀ i, {t : ArityTree ι // t.numInternal = (g.1 i).1}) = ⟨g₂, f₂⟩ := by
  subst hg
  exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ Subtype.ext (hf i)))

/-- Equivalence between `ι`-ary trees with `0` internal vertices and `Unit`, sending the unique
leaf tree `.leaf` to `()`. -/
@[expose] def zeroEquiv (ι : Type*) [Fintype ι] :
    {t : ArityTree ι // t.numInternal = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.leaf, numInternal_leaf⟩
  left_inv t := Subtype.ext (numInternal_eq_zero_iff.mp t.2).symm
  right_inv _ := rfl

@[simp]
theorem zeroEquiv_apply (ι : Type*) [Fintype ι] (t : {t : ArityTree ι // t.numInternal = 0}) :
    zeroEquiv ι t = () :=
  rfl

@[simp]
theorem zeroEquiv_symm_apply (ι : Type*) [Fintype ι] (u : Unit) :
    (zeroEquiv ι).symm u = ⟨.leaf, numInternal_leaf⟩ :=
  rfl

/-- Root decomposition equivalence for `ι`-ary trees with `n + 1` internal vertices, splitting at
the root into an `ι`-tuple of child internal-vertex counts summing to `n` and the corresponding
child subtrees. -/
@[expose] def succEquiv (ι : Type*) [Fintype ι] (n : ℕ) :
    {t : ArityTree ι // t.numInternal = n + 1} ≃
      Σ g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n},
        ∀ i : ι, {t : ArityTree ι // t.numInternal = (g.1 i).1} where
  toFun
    | ⟨.leaf, ht⟩ => False.elim (by simp at ht)
    | ⟨.node c, ht⟩ =>
      let g : ι → Fin (n + 1) := fun i ↦ ⟨(c i).numInternal, ht ▸ numInternal_child_lt c i⟩
      have hg : ∑ i : ι, (g i).1 = n := by
        have hnode : (∑ i : ι, (c i).numInternal) + 1 = n + 1 := by
          simpa [numInternal_node] using ht
        exact Nat.succ.inj hnode
      ⟨⟨g, hg⟩, fun i ↦ ⟨c i, rfl⟩⟩
  invFun x :=
    ⟨.node (fun i ↦ (x.2 i).1), by
      rw [numInternal_node]
      have hsum : ∑ i : ι, (x.2 i).1.numInternal = ∑ i : ι, (x.1.1 i).1 :=
        Finset.sum_congr rfl fun i _ ↦ (x.2 i).2
      rw [hsum, x.1.2]⟩
  left_inv t := by
    rcases t with ⟨t, ht⟩
    cases t with
    | leaf => simp at ht
    | node c => rfl
  right_inv x := by
    rcases x with ⟨⟨g, hg⟩, f⟩
    refine succSigma_ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)) (fun _ ↦ rfl)
    exact (f i).2

@[simp]
theorem succEquiv_node_fst_val {ι : Type*} [Fintype ι] (n : ℕ)
    (c : ι → ArityTree ι) (hc : (node c).numInternal = n + 1) (i : ι) :
    ((succEquiv ι n ⟨.node c, hc⟩).1.1 i).1 = (c i).numInternal :=
  rfl

@[simp]
theorem coe_succEquiv_node_snd {ι : Type*} [Fintype ι] (n : ℕ)
    (c : ι → ArityTree ι) (hc : (node c).numInternal = n + 1) (i : ι) :
    ((succEquiv ι n ⟨.node c, hc⟩).2 i).1 = c i :=
  rfl

@[simp]
theorem coe_succEquiv_symm {ι : Type*} [Fintype ι] (n : ℕ)
    (x : Σ g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n},
      ∀ i : ι, {t : ArityTree ι // t.numInternal = (g.1 i).1}) :
    ((succEquiv ι n).symm x).1 = .node (fun i ↦ (x.2 i).1) :=
  rfl

/-- Finiteness of the level set `{t : ArityTree ι // t.numInternal = n}` for any finite branching
alphabet `ι` and `n : ℕ`, constructed recursively from `zeroEquiv` and `succEquiv`. -/
noncomputable instance instFintypeSized (ι : Type*) [Fintype ι] :
    (n : ℕ) → Fintype {t : ArityTree ι // t.numInternal = n}
  | 0 => Fintype.ofEquiv Unit (zeroEquiv ι).symm
  | n + 1 => by
    classical
    have hchild : ∀ (g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n}) (i : ι),
        Fintype {t : ArityTree ι // t.numInternal = (g.1 i).1} :=
      fun g i ↦ instFintypeSized ι (g.1 i).1
    exact Fintype.ofEquiv
      (Σ g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n},
        ∀ i : ι, {t : ArityTree ι // t.numInternal = (g.1 i).1})
      (succEquiv ι n).symm
  decreasing_by
    simp_wf
    exact Nat.le_of_lt_succ (g.1 i).isLt

/-- There is a unique `ι`-ary tree with `0` internal vertices, namely `.leaf`. -/
theorem card_zero (ι : Type*) [Fintype ι] :
    Fintype.card {t : ArityTree ι // t.numInternal = 0} = 1 := by
  rw [Fintype.card_congr (zeroEquiv ι), Fintype.card_unit]

/-- Recursive cardinality formula for `ι`-ary trees with `n + 1` internal vertices. -/
theorem card_succ (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n + 1} =
      ∑ g : {g : ι → Fin (n + 1) // ∑ i, (g i).1 = n},
        ∏ i : ι, Fintype.card {t : ArityTree ι // t.numInternal = (g.1 i).1} := by
  rw [Fintype.card_congr (succEquiv ι n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Fintype.card_pi]

/-- There is a unique `ι`-ary tree with `1` internal vertex, namely `corolla`. -/
theorem card_one (ι : Type*) [Fintype ι] :
    Fintype.card {t : ArityTree ι // t.numInternal = 1} = 1 := by
  classical
  rw [card_succ ι 0]
  have huniq : Unique {g : ι → Fin 1 // ∑ i, (g i).1 = 0} :=
    { default := ⟨fun _ ↦ 0, by simp⟩
      uniq := fun g ↦ Subtype.ext (funext fun i ↦ Fin.ext (Fin.val_eq_zero (g.1 i))) }
  rw [Fintype.sum_unique]
  simp

end Decomposition

section GeneratingSeries

/-- Ordinary generating series over `ℤ` enumerating `ArityTree ι` by internal-vertex count
`numInternal`. -/
@[expose] noncomputable def treeSeries (ι : Type*) [Fintype ι] : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Fintype.card {t : ArityTree ι // t.numInternal = n} : ℤ)

/-- Unfolding formula for `ArityTree.treeSeries`. -/
theorem treeSeries_def (ι : Type*) [Fintype ι] :
    treeSeries ι =
      PowerSeries.mk fun n ↦ (Fintype.card {t : ArityTree ι // t.numInternal = n} : ℤ) :=
  rfl

/-- The `n`-th coefficient of `treeSeries ι` equals the number of `ι`-ary trees with `n` internal
vertices. -/
@[simp, grind =]
theorem coeff_treeSeries (ι : Type*) [Fintype ι] (n : ℕ) :
    PowerSeries.coeff n (treeSeries ι) =
      (Fintype.card {t : ArityTree ι // t.numInternal = n} : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `treeSeries ι` is `1`. -/
@[simp, grind =]
theorem constantCoeff_treeSeries (ι : Type*) [Fintype ι] :
    PowerSeries.constantCoeff (treeSeries ι) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_treeSeries, card_zero, Nat.cast_one]

/-- Functional equation for the ordinary generating series of `ι`-ary trees:
`treeSeries ι = 1 + PowerSeries.X * treeSeries ι ^ Fintype.card ι`. -/
theorem treeSeries_eq_one_add_X_mul_pow (ι : Type*) [Fintype ι] :
    treeSeries ι = 1 + PowerSeries.X * treeSeries ι ^ Fintype.card ι := by
  classical
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    simp only [coeff_treeSeries, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, PowerSeries.coeff_succ_X_mul]
    rw [card_succ ι n, Nat.cast_sum]
    have hpow : treeSeries ι ^ Fintype.card ι = ∏ _ : ι, treeSeries ι := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hpow, PowerSeries.coeff_prod]
    refine Finset.sum_bij
      (fun g _ ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g.1 i).1))
      (fun g _ ↦ Finset.mem_finsuppAntidiag.mpr ⟨by simpa using g.2, Finset.subset_univ _⟩)
      (fun g₁ _ g₂ _ h ↦ ?_)
      (fun l hl ↦ ?_)
      (fun g _ ↦ by simp)
    · apply Subtype.ext
      funext i
      apply Fin.ext
      have hi := DFunLike.congr_fun h i
      simpa using hi
    · have hl_sum : ∑ i : ι, l i = n := (Finset.mem_finsuppAntidiag.mp hl).1
      refine ⟨⟨fun i ↦ ⟨l i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hl_sum)⟩,
        hl_sum⟩, Finset.mem_univ _, ?_⟩
      ext i
      simp

/-- Uniqueness characterization over any commutative ring `R`: a series `H : PowerSeries R` equals
the scalar cast of `treeSeries ι` if and only if `H = 1 + PowerSeries.X * H ^ Fintype.card ι`. -/
theorem eq_map_treeSeries_iff {R : Type*} [CommRing R] (ι : Type*) [Fintype ι]
    {H : PowerSeries R} :
    H = (treeSeries ι).map (Int.castRingHom R) ↔
      H = 1 + PowerSeries.X * H ^ Fintype.card ι := by
  have htree : treeSeries ι =
      (PowerSeries.raneyCatalanSeries (Fintype.card ι)).map (Nat.castRingHom ℤ) :=
    (PowerSeries.eq_map_raneyCatalanSeries_iff (Fintype.card ι)).mpr
      (treeSeries_eq_one_add_X_mul_pow ι)
  have hcomp : ((PowerSeries.raneyCatalanSeries (Fintype.card ι)).map
      (Nat.castRingHom ℤ)).map (Int.castRingHom R) =
      (PowerSeries.raneyCatalanSeries (Fintype.card ι)).map (Nat.castRingHom R) := by
    ext k
    simp
  rw [htree, hcomp, PowerSeries.eq_map_raneyCatalanSeries_iff (Fintype.card ι)]

/-- Identification of `treeSeries ι` with the `ℤ`-cast of `PowerSeries.raneyCatalanSeries`. -/
theorem treeSeries_eq_map_raneyCatalanSeries (ι : Type*) [Fintype ι] :
    treeSeries ι = (PowerSeries.raneyCatalanSeries (Fintype.card ι)).map (Nat.castRingHom ℤ) :=
  (PowerSeries.eq_map_raneyCatalanSeries_iff (Fintype.card ι)).mpr
    (treeSeries_eq_one_add_X_mul_pow ι)

end GeneratingSeries

section Enumeration

/-- **Raney Fuss--Catalan enumeration of `ι`-ary trees**: the number of `ArityTree ι` trees
with `n` internal vertices is `Nat.raneyCatalan (Fintype.card ι) n`. -/
@[simp]
theorem card_arityTree_numInternal (ι : Type*) [Fintype ι] (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} =
      Nat.raneyCatalan (Fintype.card ι) n := by
  have hcoeff := congrArg (PowerSeries.coeff n) (treeSeries_eq_map_raneyCatalanSeries ι)
  simp only [coeff_treeSeries, PowerSeries.coeff_map, PowerSeries.coeff_raneyCatalanSeries,
    Nat.coe_castRingHom] at hcoeff
  exact Nat.cast_injective (R := ℤ) hcoeff

/-- Exact product-binomial identity `(m * n + 1) * |T_n(ι)| = choose (m * n + 1) n`, where
`m = Fintype.card ι`. -/
theorem mul_card_arityTree_numInternal_eq_choose (ι : Type*) [Fintype ι] (n : ℕ) :
    (Fintype.card ι * n + 1) * Fintype.card {t : ArityTree ι // t.numInternal = n} =
      (Fintype.card ι * n + 1).choose n := by
  rw [card_arityTree_numInternal, Nat.mul_raneyCatalan_eq_choose]

/-- Closed-form Raney quotient formula for the number of `ι`-ary trees with `n` internal
vertices. -/
theorem card_arityTree_numInternal_eq_choose_div (ι : Type*) [Fintype ι] (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} =
      (Fintype.card ι * n + 1).choose n / (Fintype.card ι * n + 1) := by
  rw [card_arityTree_numInternal, Nat.raneyCatalan_def]

/-- Fuss--Catalan enumeration for nonempty finite branching alphabets `ι`: when
`0 < Fintype.card ι`, the number of `ι`-ary trees with `n` internal vertices equals
`PaperLib.Nat.fussCatalan (Fintype.card ι - 1) n`. -/
theorem card_arityTree_numInternal_eq_fussCatalan (ι : Type*) [Fintype ι]
    (h : 0 < Fintype.card ι) (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} =
      Nat.fussCatalan (Fintype.card ι - 1) n := by
  set m := Fintype.card ι
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel h
  have hbinom := Nat.choose_mul_succ_eq (m * n) n
  have hsub : m * n + 1 - n = (m - 1) * n + 1 := by
    conv_lhs => rw [← hm, Nat.succ_mul]
    omega
  have hfuss : ((m - 1) * n + 1) * Nat.fussCatalan (m - 1) n = (m * n).choose n := by
    simpa [hm] using Nat.mul_fussCatalan_eq_choose (m - 1) n
  have hraney : (m * n + 1) * Fintype.card {t : ArityTree ι // t.numInternal = n} =
      (m * n + 1).choose n :=
    mul_card_arityTree_numInternal_eq_choose ι n
  have hmul : (m * n + 1) * ((m - 1) * n + 1) *
      Fintype.card {t : ArityTree ι // t.numInternal = n} =
      (m * n + 1) * ((m - 1) * n + 1) * Nat.fussCatalan (m - 1) n := by
    calc
      (m * n + 1) * ((m - 1) * n + 1) * Fintype.card {t : ArityTree ι // t.numInternal = n}
          = ((m - 1) * n + 1) * ((m * n + 1) *
              Fintype.card {t : ArityTree ι // t.numInternal = n}) := by ring
      _ = ((m - 1) * n + 1) * (m * n + 1).choose n := by rw [hraney]
      _ = (m * n + 1).choose n * (m * n + 1 - n) := by rw [hsub, mul_comm]
      _ = (m * n).choose n * (m * n + 1) := hbinom.symm
      _ = (m * n + 1) * ((m - 1) * n + 1) * Nat.fussCatalan (m - 1) n := by
        rw [← hfuss]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- Exact Fuss--Catalan product-binomial identity `((m - 1) * n + 1) * |T_n(ι)| = choose (m * n) n`
when `0 < m = Fintype.card ι`. -/
theorem mul_card_arityTree_numInternal_eq_choose_of_pos (ι : Type*) [Fintype ι]
    (h : 0 < Fintype.card ι) (n : ℕ) :
    ((Fintype.card ι - 1) * n + 1) * Fintype.card {t : ArityTree ι // t.numInternal = n} =
      (Fintype.card ι * n).choose n := by
  rw [card_arityTree_numInternal_eq_fussCatalan ι h n, Nat.mul_fussCatalan_eq_choose,
    Nat.sub_add_cancel h]

/-- Binary-tree specialization (`Fin 2`): the number of `ArityTree (Fin 2)` trees with `n`
internal vertices equals the `n`-th Catalan number `catalan n`. -/
theorem card_arityTree_fin2_eq_catalan (n : ℕ) :
    Fintype.card {t : ArityTree (Fin 2) // t.numInternal = n} = catalan n := by
  rw [card_arityTree_numInternal, Fintype.card_fin, Nat.raneyCatalan_two]

/-- Specialization to an arbitrary `2`-element finite branching alphabet `ι`: `ArityTree ι` trees
with `n` internal vertices are counted by `catalan n`. -/
theorem card_arityTree_of_card_eq_two (ι : Type*) [Fintype ι] (h : Fintype.card ι = 2) (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} = catalan n := by
  rw [card_arityTree_numInternal, h, Nat.raneyCatalan_two]

/-- Unary-tree specialization (`Fin 1`): for every `n : ℕ`, there is a unique `ArityTree (Fin 1)`
with `n` internal vertices. -/
theorem card_arityTree_fin1 (n : ℕ) :
    Fintype.card {t : ArityTree (Fin 1) // t.numInternal = n} = 1 := by
  rw [card_arityTree_numInternal, Fintype.card_fin, Nat.raneyCatalan_one_left]

/-- Specialization to an arbitrary `1`-element finite branching alphabet `ι`: there is a unique
`ArityTree ι` with `n` internal vertices. -/
theorem card_arityTree_of_card_eq_one (ι : Type*) [Fintype ι] (h : Fintype.card ι = 1) (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} = 1 := by
  rw [card_arityTree_numInternal, h, Nat.raneyCatalan_one_left]

/-- Nullary-tree specialization (`Empty`): the number of `ArityTree Empty` trees with `n`
internal vertices is `Nat.choose 1 n` (`1` for `n = 0, 1` and `0` for `n ≥ 2`). -/
theorem card_arityTree_empty (n : ℕ) :
    Fintype.card {t : ArityTree Empty // t.numInternal = n} = Nat.choose 1 n := by
  rw [card_arityTree_numInternal, Fintype.card_empty, Nat.raneyCatalan_def, zero_mul, zero_add,
    Nat.div_one]

/-- Specialization to an arbitrary empty finite branching alphabet `ι`: the number of `ArityTree ι`
trees with `n` internal vertices is `Nat.choose 1 n`. -/
theorem card_arityTree_of_isEmpty (ι : Type*) [Fintype ι] [IsEmpty ι] (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.numInternal = n} = Nat.choose 1 n := by
  rw [card_arityTree_numInternal, Fintype.card_eq_zero, Nat.raneyCatalan_def, zero_mul, zero_add,
    Nat.div_one]

/-- Equivalence between `ArityTree (Fin 2)` trees with `n` internal vertices and Mathlib's finset
`BinaryTree.treesOfNumNodesEq n`. -/
@[expose] def equivTreesOfNumNodesEq (n : ℕ) :
    {t : ArityTree (Fin 2) // t.numInternal = n} ≃ BinaryTree.treesOfNumNodesEq n where
  toFun t := ⟨equivBinaryTree t.1, BinaryTree.mem_treesOfNumNodesEq.mpr (by simp [t.2])⟩
  invFun b := ⟨equivBinaryTree.symm b.1, by
    have hb : b.1.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp b.2
    simpa [← numNodes_equivBinaryTree] using hb⟩
  left_inv t := Subtype.ext (equivBinaryTree.symm_apply_apply t.1)
  right_inv b := Subtype.ext (equivBinaryTree.apply_symm_apply b.1)

@[simp]
theorem coe_equivTreesOfNumNodesEq (n : ℕ) (t : {t : ArityTree (Fin 2) // t.numInternal = n}) :
    (equivTreesOfNumNodesEq n t).1 = equivBinaryTree t.1 :=
  rfl

@[simp]
theorem coe_equivTreesOfNumNodesEq_symm (n : ℕ) (b : BinaryTree.treesOfNumNodesEq n) :
    ((equivTreesOfNumNodesEq n).symm b).1 = equivBinaryTree.symm b.1 :=
  rfl

/-- Cardinality bridge to Mathlib's binary tree enumeration: `ArityTree (Fin 2)` with `n`
internal vertices has the same cardinality as `BinaryTree.treesOfNumNodesEq n`. -/
theorem card_arityTree_eq_card_binaryTree (n : ℕ) :
    Fintype.card {t : ArityTree (Fin 2) // t.numInternal = n} =
      (BinaryTree.treesOfNumNodesEq n).card := by
  rw [Fintype.card_congr (equivTreesOfNumNodesEq n), Fintype.card_coe]

end Enumeration

section BranchRestricted

/-- Finiteness of branch-restricted `ι`-ary trees `{t : ArityTree ι // t.AllBranchesIn F ∧
t.numInternal = n}` for any finite alphabet `ι` and arbitrary subset `F : Set ι`. -/
noncomputable instance instFintypeAllBranchesIn (ι : Type*) [Fintype ι] (F : Set ι) (n : ℕ) :
    Fintype {t : ArityTree ι // t.AllBranchesIn F ∧ t.numInternal = n} := by
  classical
  exact Fintype.ofEquiv {s : ArityTree F // s.numInternal = n} (pruneSizedEquiv F n).symm

/-- **Branch-restricted Raney enumeration**: for any finite branching alphabet `ι` and subset
`F : Set ι` with `[Fintype F]`, the number of `ArityTree ι` trees with `n` internal vertices and
all internal branches in `F` equals `Nat.raneyCatalan (Fintype.card F) n`. -/
@[simp]
theorem card_arityTree_allBranchesIn (ι : Type*) [Fintype ι] (F : Set ι) [Fintype F] (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.AllBranchesIn F ∧ t.numInternal = n} =
      Nat.raneyCatalan (Fintype.card F) n := by
  rw [Fintype.card_congr (pruneSizedEquiv F n), card_arityTree_numInternal]

/-- Branch-restricted Raney enumeration for a finset `F : Finset ι`. -/
theorem card_arityTree_allBranchesIn_finset (ι : Type*) [Fintype ι] (F : Finset ι) (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.AllBranchesIn (F : Set ι) ∧ t.numInternal = n} =
      Nat.raneyCatalan F.card n := by
  rw [card_arityTree_allBranchesIn, ← Set.toFinset_card, Finset.toFinset_coe]

/-- Branch-restricted Fuss--Catalan enumeration when `0 < Fintype.card F`. -/
theorem card_arityTree_allBranchesIn_eq_fussCatalan (ι : Type*) [Fintype ι]
    (F : Set ι) [Fintype F] (h : 0 < Fintype.card F) (n : ℕ) :
    Fintype.card {t : ArityTree ι // t.AllBranchesIn F ∧ t.numInternal = n} =
      Nat.fussCatalan (Fintype.card F - 1) n := by
  rw [Fintype.card_congr (pruneSizedEquiv F n), card_arityTree_numInternal_eq_fussCatalan F h n]

end BranchRestricted

section Witnesses

/-- Concrete enumeration witness: there are `3` ternary trees (`Fin 3`) with `2` internal
vertices. -/
private theorem witness_card_fin3_two :
    Fintype.card {t : ArityTree (Fin 3) // t.numInternal = 2} = 3 := by
  rw [card_arityTree_numInternal, Fintype.card_fin, Nat.raneyCatalan_def]
  decide

/-- Concrete enumeration witness: there is `1` nullary tree (`Empty`) with `0` internal
vertices. -/
private theorem witness_card_empty_zero :
    Fintype.card {t : ArityTree Empty // t.numInternal = 0} = 1 := by
  rw [card_arityTree_empty]
  decide

/-- Concrete enumeration witness: there are `0` nullary trees (`Empty`) with `2` internal
vertices. -/
private theorem witness_card_empty_two :
    Fintype.card {t : ArityTree Empty // t.numInternal = 2} = 0 := by
  rw [card_arityTree_empty]
  decide

/-- Concrete enumeration witness: there is `1` unary tree (`Fin 1`) with `4` internal
vertices. -/
private theorem witness_card_fin1_four :
    Fintype.card {t : ArityTree (Fin 1) // t.numInternal = 4} = 1 := by
  rw [card_arityTree_fin1]

/-- Concrete enumeration witness: there are `5` binary trees (`Fin 2`) with `3` internal
vertices. -/
private theorem witness_card_fin2_three :
    Fintype.card {t : ArityTree (Fin 2) // t.numInternal = 3} = 5 := by
  rw [card_arityTree_fin2_eq_catalan, catalan_three]

/-- Concrete branch-restricted witness: restricting `Fin 3` to `{0, 1}` yields `5` trees with `3`
internal vertices. -/
private theorem witness_card_fin3_allBranchesIn_two_three :
    let F : Finset (Fin 3) := {0, 1}
    Fintype.card {t : ArityTree (Fin 3) // t.AllBranchesIn (F : Set (Fin 3)) ∧ t.numInternal = 3} =
      5 := by
  intro F
  rw [card_arityTree_allBranchesIn_finset]
  have hF : F.card = 2 := by decide
  rw [hF, Nat.raneyCatalan_two, catalan_three]

end Witnesses

end ArityTree

end PaperLib
