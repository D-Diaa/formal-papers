module

public import PaperLib.Combinatorics.Digraph.Switching
public import PaperLib.LinearAlgebra.Matrix.DobrushinBackward

/-!
# Block Primitivity and Uniform Joint Strong Connectivity of Backward Products

This module develops positivity-support expansion and uniform positive block-product theory for
discrete-time backward matrix products `PaperLib.Matrix.backwardProd`, bridging
`PaperLib.LinearAlgebra.Matrix.DobrushinBackward`,
`PaperLib.Combinatorics.Digraph.Switching`, and `PaperLib.LinearAlgebra.Matrix.Substochastic`:

1. **Positivity propagation in nonnegative matrix products and backward products**:
   `Matrix.mul_apply_pos_of_pos`, `Matrix.mul_pos_of_pos_of_nonneg`,
   `Matrix.mul_pos_of_nonneg_of_pos`, `Matrix.backwardProd_diag_pos`,
   `Matrix.backwardProd_pos_of_pos_diag`, `Matrix.backwardProd_pos_of_pos_right`,
   `Matrix.backwardProd_pos_of_pos_left`, and block factorization `Matrix.backwardProd_block`.
2. **Row-support expansion and finite-horizon positivity for irreducible sequences**:
   `Matrix.card_pos_backwardProd_ge_of_isIrreducible_of_pos_diag`,
   `Matrix.backwardProd_pos_of_isIrreducible_of_pos_diag`, and
   `Matrix.backwardProd_pos_of_isIrreducible_of_pos_diag_of_le`.
3. **Uniform positive block products from uniform joint strong connectivity**:
   `Matrix.HasUniformPosBlockProd`, `Matrix.hasUniformPosBlockProd_const_iff`,
   `Matrix.jointInterval_supportDigraph_le_backwardProd`,
   `Matrix.isIrreducible_backwardProd_of_isStronglyConnected_jointInterval`,
   `Matrix.backwardProd_pos_of_isStronglyConnected_jointInterval`,
   `Matrix.exists_backwardProd_pos_of_isUniformlyJointlyStronglyConnected`,
   `Matrix.backwardProd_pos_ge_pow_of_pos_le`,
   `Matrix.hasUniformPosBlockProd_of_exists_pos_of_backwardProd_pos`,
   `Matrix.hasUniformPosBlockProd_of_isUniformlyJointlyStronglyConnected`,
   `Matrix.hasUniformPosBlockProd_of_rowStochastic_of_jointlyStronglyConnected`, and
   `Matrix.exists_dobrushinCoeff_backwardProd_lt_one_of_hasUniformPosBlockProd`.
4. **Switching and zero-diagonal separation witnesses**:
   a non-constant 3-periodic lazy random-walk sequence `Matrix.lazyCycleStochastic` built from
   `PaperLib.Digraph.cycleStepFinThree` whose individual time slices are reducible yet whose
   backward products achieve uniform positive blocks and strict Dobrushin contraction, together with
   the 4-state primitive row-stochastic matrix `Matrix.primitiveZeroDiagWitness` with identically
   zero diagonal (`^ 6 > 0`), showing that uniform positive block primitivity does not require
   positive diagonal entries.

## Main declarations

* `Matrix.mul_apply_pos_of_pos`, `Matrix.mul_pos_of_pos_of_nonneg`,
  `Matrix.mul_pos_of_nonneg_of_pos`, `Matrix.backwardProd_diag_pos`,
  `Matrix.backwardProd_pos_of_pos_diag`
* `Matrix.card_pos_backwardProd_ge_of_isIrreducible_of_pos_diag`,
  `Matrix.backwardProd_pos_of_isIrreducible_of_pos_diag`
* `Matrix.HasUniformPosBlockProd`, `Matrix.hasUniformPosBlockProd_const_iff`,
  `Matrix.exists_backwardProd_pos_of_isUniformlyJointlyStronglyConnected`,
  `Matrix.hasUniformPosBlockProd_of_isUniformlyJointlyStronglyConnected`,
  `Matrix.exists_dobrushinCoeff_backwardProd_lt_one_of_hasUniformPosBlockProd`
* `Matrix.lazyCycleStochastic`, `Matrix.lazyCycleStochastic_properties`,
  `Matrix.primitiveZeroDiagWitness`, `Matrix.primitiveZeroDiagWitness_properties`
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Positivity propagation in nonnegative products and backward products -/

section MulPos

variable {ι R : Type*} [Fintype ι] [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- If `A` and `B` are entrywise nonnegative and `0 < A i k` and `0 < B k j`, then
`0 < (A * B) i j`. -/
theorem mul_apply_pos_of_pos {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {i k j : ι} (hik : 0 < A i k) (hkj : 0 < B k j) :
    0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hA i l) (hB l j))
    ⟨k, Finset.mem_univ k, mul_pos hik hkj⟩

/-- If `A` and `B` are entrywise nonnegative and `B` has strictly positive diagonal entries, then
right multiplication by `B` preserves strictly positive entries: `0 < A i j → 0 < (A * B) i j`. -/
theorem mul_pos_of_pos_of_nonneg {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hBdiag : ∀ j, 0 < B j j) {i j : ι} (hij : 0 < A i j) :
    0 < (A * B) i j :=
  mul_apply_pos_of_pos hA hB hij (hBdiag j)

/-- If `A` and `B` are entrywise nonnegative and `A` has strictly positive diagonal entries, then
left multiplication by `A` preserves strictly positive entries: `0 < B i j → 0 < (A * B) i j`. -/
theorem mul_pos_of_nonneg_of_pos {A B : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAdiag : ∀ i, 0 < A i i) {i j : ι} (hij : 0 < B i j) :
    0 < (A * B) i j :=
  mul_apply_pos_of_pos hA hB (hAdiag i) hij

end MulPos

section BackwardProdPos

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Partitioning a block backward product into `backwardProd` of contiguous `t₀`-blocks. -/
theorem backwardProd_block [Semiring R] (A : ℕ → Matrix ι ι R) (t₀ t m : ℕ) :
    backwardProd (fun k ↦ backwardProd A (t + (k + 1) * t₀) (t + k * t₀)) m 0 =
      backwardProd A (t + m * t₀) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [backwardProd_succ_left (Nat.zero_le m), ih]
    exact backwardProd_mul_backwardProd (Nat.le_add_right t (m * t₀))
      (Nat.add_le_add_left (Nat.mul_le_mul_right t₀ (Nat.le_succ m)) t)

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Every backward product of entrywise nonnegative matrices with strictly positive diagonal
entries has strictly positive diagonal entries. -/
theorem backwardProd_diag_pos {A : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ A m i j) (hdiag : ∀ m i, 0 < A m i i)
    (t t₀ : ℕ) (i : ι) : 0 < backwardProd A t t₀ i i := by
  have _ : Nontrivial R := ⟨⟨0, A 0 i i, (hdiag 0 i).ne⟩⟩
  induction t with
  | zero =>
    rw [backwardProd_of_le (Nat.zero_le _)]
    simp
  | succ t ih =>
    rcases le_or_gt t₀ t with h | h
    · rw [backwardProd_succ_left h]
      exact mul_apply_pos_of_pos (hnn t) (backwardProd_nonneg hnn t t₀) (hdiag t i) ih
    · rw [backwardProd_of_le h]
      simp

/-- If every factor in `A` is entrywise nonnegative with strictly positive diagonal entries, then
any positive entry of a factor `A k` with `t₀ ≤ k < t` yields a positive entry at the same
coordinates in `backwardProd A t t₀`. -/
theorem backwardProd_pos_of_pos_diag {A : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ A m i j) (hdiag : ∀ m i, 0 < A m i i)
    {t₀ k t : ℕ} (ht₀k : t₀ ≤ k) (hkt : k < t) {i j : ι} (hk : 0 < A k i j) :
    0 < backwardProd A t t₀ i j := by
  rw [← backwardProd_mul_backwardProd (show t₀ ≤ k + 1 by omega) hkt,
    backwardProd_succ_left ht₀k]
  exact mul_pos_of_nonneg_of_pos
    (backwardProd_nonneg hnn t (k + 1))
    (fun x y ↦ (backwardProd_succ_left (Q := A) ht₀k ▸ backwardProd_nonneg hnn (k + 1) t₀ x y))
    (backwardProd_diag_pos hnn hdiag t (k + 1))
    (mul_pos_of_pos_of_nonneg (hnn k) (backwardProd_nonneg hnn k t₀)
      (backwardProd_diag_pos hnn hdiag k t₀) hk)

/-- Extending a backward product on the left (`s ≤ m ≤ t`) preserves strict entrywise positivity
when all factors are nonnegative with strictly positive diagonal. -/
theorem backwardProd_pos_of_pos_right {A : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ A m i j) (hdiag : ∀ m i, 0 < A m i i)
    {s m t : ℕ} (hsm : s ≤ m) (hmt : m ≤ t) {i j : ι}
    (hpos : 0 < backwardProd A m s i j) :
    0 < backwardProd A t s i j := by
  rw [← backwardProd_mul_backwardProd hsm hmt]
  exact mul_pos_of_nonneg_of_pos (backwardProd_nonneg hnn t m) (backwardProd_nonneg hnn m s)
    (backwardProd_diag_pos hnn hdiag t m) hpos

/-- Extending a backward product on the right (`s ≤ m ≤ t`) preserves strict entrywise positivity
when all factors are nonnegative with strictly positive diagonal. -/
theorem backwardProd_pos_of_pos_left {A : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ A m i j) (hdiag : ∀ m i, 0 < A m i i)
    {s m t : ℕ} (hsm : s ≤ m) (hmt : m ≤ t) {i j : ι}
    (hpos : 0 < backwardProd A t m i j) :
    0 < backwardProd A t s i j := by
  rw [← backwardProd_mul_backwardProd hsm hmt]
  exact mul_pos_of_pos_of_nonneg (backwardProd_nonneg hnn t m) (backwardProd_nonneg hnn m s)
    (backwardProd_diag_pos hnn hdiag m s) hpos

end BackwardProdPos

/-! ### 2. Row-support expansion and positivity for irreducible positive-diagonal sequences -/

section IrreducibleSupportGrowth

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Row-support expansion**: if every matrix `A m` is irreducible with strictly positive
diagonal entries, then for every starting index `t₀`, every length `k < Fintype.card ι`, and
every row `i : ι`, the `i`-th row of `backwardProd A (t₀ + k) t₀` has at least `k + 1` strictly
positive entries. -/
theorem card_pos_backwardProd_ge_of_isIrreducible_of_pos_diag
    {A : ℕ → Matrix ι ι R} (hirr : ∀ m, (A m).IsIrreducible)
    (hdiag : ∀ m i, 0 < A m i i) (t₀ : ℕ) {k : ℕ} (hk : k < Fintype.card ι) (i : ι) :
    k + 1 ≤
      (Finset.univ.filter fun j : ι ↦ 0 < backwardProd A (t₀ + k) t₀ i j).card := by
  induction k generalizing t₀ with
  | zero =>
    have _ : Nontrivial R := ⟨⟨0, A 0 i i, (hdiag 0 i).ne⟩⟩
    have hi : i ∈ Finset.univ.filter fun j : ι ↦ 0 < backwardProd A (t₀ + 0) t₀ i j := by
      simp
    exact Finset.card_pos.mpr ⟨i, hi⟩
  | succ k ih =>
    have hk' : k < Fintype.card ι := Nat.lt_of_succ_lt hk
    have hih := ih (t₀ + 1) hk'
    have hprod : backwardProd A (t₀ + (k + 1)) t₀ =
        backwardProd A ((t₀ + 1) + k) (t₀ + 1) * A t₀ := by
      rw [backwardProd_step_right (show t₀ < t₀ + (k + 1) by omega),
        show t₀ + (k + 1) = (t₀ + 1) + k by omega]
    set B := backwardProd A ((t₀ + 1) + k) (t₀ + 1)
    set S : Finset ι := Finset.univ.filter fun j : ι ↦ 0 < B i j
    set S' : Finset ι := Finset.univ.filter fun j : ι ↦ 0 < (B * A t₀) i j
    have hBnn : ∀ x y, 0 ≤ B x y := backwardProd_nonneg (fun m ↦ (hirr m).nonneg) _ _
    have hCnn : ∀ x y, 0 ≤ A t₀ x y := (hirr t₀).nonneg
    have hsub : S ⊆ S' := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, mul_pos_of_pos_of_nonneg hBnn hCnn (hdiag t₀) hj.2⟩
    rw [hprod]
    change k + 2 ≤ S'.card
    by_cases hS : S.card < Fintype.card ι
    · have hne : (S : Set ι).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos k) hih)
        exact ⟨x, hx⟩
      have hnu : (S : Set ι) ≠ Set.univ := fun huniv ↦ by
        have hSu : S = Finset.univ := Finset.coe_injective (by simpa using huniv)
        rw [hSu, Finset.card_univ] at hS
        exact lt_irrefl _ hS
      obtain ⟨u, huS, v, hvS, hadj⟩ :=
        (hirr t₀).isStronglyConnected_supportDigraph.exists_adj_mem_notMem hne hnu
      rw [supportDigraph_adj] at hadj
      have huB : 0 < B i u := (Finset.mem_filter.mp huS).2
      have hvS' : v ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, mul_apply_pos_of_pos hBnn hCnn huB hadj⟩
      have hvnotS : v ∉ S := hvS
      have hcard_ins : S.card + 1 ≤ S'.card := by
        rw [← Finset.card_insert_of_notMem hvnotS]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hvS', hsub⟩)
      omega
    · have hle : Fintype.card ι ≤ S.card := Nat.le_of_not_lt hS
      have hcard_le : S.card ≤ S'.card := Finset.card_le_card hsub
      omega

/-- **Finite-horizon strict positivity for irreducible positive-diagonal sequences**: if every
matrix `A m` is irreducible with strictly positive diagonal entries, then every block product
`backwardProd A (t₀ + max 1 (Fintype.card ι - 1)) t₀` is entrywise strictly positive. -/
theorem backwardProd_pos_of_isIrreducible_of_pos_diag
    {A : ℕ → Matrix ι ι R} (hirr : ∀ m, (A m).IsIrreducible)
    (hdiag : ∀ m i, 0 < A m i i) (t₀ : ℕ) (i j : ι) :
    0 < backwardProd A (t₀ + max 1 (Fintype.card ι - 1)) t₀ i j := by
  by_cases h0 : Fintype.card ι = 0
  · exact (Fintype.card_eq_zero_iff.mp h0).elim i
  · by_cases h1 : Fintype.card ι = 1
    · have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hmax : max 1 (Fintype.card ι - 1) = 1 := by omega
      rw [hmax, backwardProd_add_one, Subsingleton.elim j i]
      exact hdiag t₀ i
    · have h2 : 2 ≤ Fintype.card ι := by omega
      have hmax : max 1 (Fintype.card ι - 1) = Fintype.card ι - 1 := by omega
      rw [hmax]
      have hk : Fintype.card ι - 1 < Fintype.card ι := by omega
      have hcard := card_pos_backwardProd_ge_of_isIrreducible_of_pos_diag hirr hdiag t₀ hk i
      rw [Nat.sub_add_cancel (by omega)] at hcard
      have heq :
          Finset.univ.filter
            (fun x : ι ↦ 0 < backwardProd A (t₀ + (Fintype.card ι - 1)) t₀ i x) =
            Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
      have hj :
          j ∈ Finset.univ.filter
            (fun x : ι ↦ 0 < backwardProd A (t₀ + (Fintype.card ι - 1)) t₀ i x) := by
        rw [heq]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2

/-- Monotone-horizon extension of `backwardProd_pos_of_isIrreducible_of_pos_diag`: every backward
product `backwardProd A t t₀` of length at least `max 1 (Fintype.card ι - 1)` is entrywise
strictly positive. -/
theorem backwardProd_pos_of_isIrreducible_of_pos_diag_of_le
    {A : ℕ → Matrix ι ι R} (hirr : ∀ m, (A m).IsIrreducible)
    (hdiag : ∀ m i, 0 < A m i i) {t₀ t : ℕ}
    (ht : t₀ + max 1 (Fintype.card ι - 1) ≤ t) (i j : ι) :
    0 < backwardProd A t t₀ i j :=
  backwardProd_pos_of_pos_right (fun m ↦ (hirr m).nonneg) hdiag (Nat.le_add_right t₀ _) ht
    (backwardProd_pos_of_isIrreducible_of_pos_diag hirr hdiag t₀ i j)

end IrreducibleSupportGrowth

/-! ### 3. Uniform joint strong connectivity and uniform positive block products -/

section UniformBlockPrimitivity

section HasUniformPosBlockProdDefs

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [PartialOrder R]

/-- A matrix sequence `P : ℕ → Matrix ι ι R` has uniform positive block products if there exist a
uniform positive lower bound `ε > 0` and a uniform block length `T ≥ 1` such that every entry of
`backwardProd P (t + T) t` is at least `ε` for all `t`. -/
def HasUniformPosBlockProd (P : ℕ → Matrix ι ι R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t i j, ε ≤ backwardProd P (t + T) t i j

/-- Definitional unfolding of `Matrix.HasUniformPosBlockProd`. -/
theorem hasUniformPosBlockProd_def (P : ℕ → Matrix ι ι R) :
    HasUniformPosBlockProd P ↔
      ∃ ε : R, 0 < ε ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t i j, ε ≤ backwardProd P (t + T) t i j :=
  Iff.rfl

/-- Characterization of `Matrix.HasUniformPosBlockProd`. -/
@[grind =]
theorem hasUniformPosBlockProd_iff {P : ℕ → Matrix ι ι R} :
    HasUniformPosBlockProd P ↔
      ∃ ε : R, 0 < ε ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t i j, ε ≤ backwardProd P (t + T) t i j :=
  Iff.rfl

/-- Uniform positive block products yield a uniform block length `T ≥ 1` for which every block
product `backwardProd P (t + T) t` is entrywise strictly positive. -/
theorem HasUniformPosBlockProd.exists_backwardProd_pos {P : ℕ → Matrix ι ι R}
    (h : HasUniformPosBlockProd P) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t i j, 0 < backwardProd P (t + T) t i j :=
  let ⟨_, hε, T, hT, hge⟩ := h
  ⟨T, hT, fun t i j ↦ hε.trans_le (hge t i j)⟩

end HasUniformPosBlockProdDefs

section JointConnectivityBridge

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For an entrywise nonnegative matrix sequence `P` with strictly positive diagonal entries, the
interval joint support digraph over `[s, t)` is a spanning subdigraph of the support digraph of
`backwardProd P t s`. -/
theorem jointInterval_supportDigraph_le_backwardProd {P : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ P m i j) (hdiag : ∀ m i, 0 < P m i i) (t s : ℕ) :
    PaperLib.Digraph.jointInterval (fun k ↦ (P k).supportDigraph) s t ≤
      (backwardProd P t s).supportDigraph := by
  intro u v huv
  obtain ⟨k, hsk, hkt, hP⟩ := (PaperLib.Digraph.jointInterval_adj _ s t u v).mp huv
  rw [Matrix.supportDigraph_adj] at hP ⊢
  exact backwardProd_pos_of_pos_diag hnn hdiag hsk hkt hP

/-- If `P` is entrywise nonnegative with strictly positive diagonal entries and the joint support
digraph over `[s, t)` is strongly connected, then `backwardProd P t s` is irreducible. -/
theorem isIrreducible_backwardProd_of_isStronglyConnected_jointInterval {P : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ P m i j) (hdiag : ∀ m i, 0 < P m i i) {s t : ℕ}
    (hconn :
      (PaperLib.Digraph.jointInterval (fun k ↦ (P k).supportDigraph) s t).IsStronglyConnected) :
    (backwardProd P t s).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos (backwardProd_nonneg hnn t s)]
  exact ⟨hconn.mono (jointInterval_supportDigraph_le_backwardProd hnn hdiag t s),
    fun i ↦ ⟨i, backwardProd_diag_pos hnn hdiag t s i⟩⟩

/-- Explicit block-length version of uniform block positivity: if every `t₀`-window
`jointInterval (fun k ↦ (P k).supportDigraph) t (t + t₀)` is strongly connected, then
`backwardProd P (t + max 1 (Fintype.card ι - 1) * t₀) t` is entrywise strictly positive for all
`t`. -/
theorem backwardProd_pos_of_isStronglyConnected_jointInterval {P : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ P m i j) (hdiag : ∀ m i, 0 < P m i i) (t₀ : ℕ)
    (hstrong : ∀ t : ℕ, (PaperLib.Digraph.jointInterval
      (fun k ↦ (P k).supportDigraph) t (t + t₀)).IsStronglyConnected)
    (t : ℕ) (i j : ι) :
    0 < backwardProd P (t + max 1 (Fintype.card ι - 1) * t₀) t i j := by
  let A : ℕ → Matrix ι ι R := fun k ↦ backwardProd P (t + (k + 1) * t₀) (t + k * t₀)
  have hblock : ∀ k, A k = backwardProd P ((t + k * t₀) + t₀) (t + k * t₀) := fun k ↦ by
    simp only [A, Nat.add_mul, one_mul, Nat.add_assoc]
  have hirr : ∀ k, (A k).IsIrreducible := fun k ↦ by
    rw [hblock k]
    exact isIrreducible_backwardProd_of_isStronglyConnected_jointInterval hnn hdiag
      (hstrong (t + k * t₀))
  have hdiagA : ∀ k x, 0 < A k x x := fun k x ↦ backwardProd_diag_pos hnn hdiag _ _ x
  have hpos := backwardProd_pos_of_isIrreducible_of_pos_diag hirr hdiagA 0 i j
  rwa [zero_add, backwardProd_block] at hpos

/-- **Uniform joint strong connectivity implies uniform positive block products** (without
requiring a uniform positive lower bound on entries): if `P` is entrywise nonnegative with strictly
positive diagonal entries and `fun t ↦ (P t).supportDigraph` is uniformly jointly strongly
connected, then there exists `T ≥ 1` such that `backwardProd P (t + T) t` is entrywise strictly
positive for all `t`. -/
theorem exists_backwardProd_pos_of_isUniformlyJointlyStronglyConnected {P : ℕ → Matrix ι ι R}
    (hnn : ∀ t i j, 0 ≤ P t i j) (hdiag : ∀ t i, 0 < P t i i)
    (hconn :
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected (fun t ↦ (P t).supportDigraph)) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t i j, 0 < backwardProd P (t + T) t i j := by
  obtain ⟨t₀, ht₀, hstrong⟩ := PaperLib.Digraph.isUniformlyJointlyStronglyConnected_iff.mp hconn
  exact ⟨max 1 (Fintype.card ι - 1) * t₀,
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) ht₀),
    fun t i j ↦ backwardProd_pos_of_isStronglyConnected_jointInterval hnn hdiag t₀ hstrong t i j⟩

/-- A constant nonnegative matrix sequence `fun _ ↦ A` has uniform positive block products if and
only if `A` is primitive. -/
theorem hasUniformPosBlockProd_const_iff {A : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) :
    HasUniformPosBlockProd (fun _ ↦ A) ↔ A.IsPrimitive := by
  constructor
  · rintro ⟨ε, hε, T, hT, hge⟩
    refine ⟨hA, T, hT, fun i j ↦ ?_⟩
    simpa [backwardProd_const A (Nat.zero_le T)] using hε.trans_le (hge 0 i j)
  · rintro ⟨_, T, hT, hpos⟩
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact ⟨1, zero_lt_one, 1, le_rfl, fun _ i ↦ isEmptyElim i⟩
    | inr _ =>
      set ε : R :=
        Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ (A ^ T) p.1 p.2)
      have hε : 0 < ε :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hpos p.1 p.2
      refine ⟨ε, hε, T, hT, fun t i j ↦ ?_⟩
      rw [backwardProd_const A (Nat.le_add_right t T), Nat.add_sub_cancel_left]
      exact Finset.inf'_le (fun p : ι × ι ↦ (A ^ T) p.1 p.2) (Finset.mem_univ (i, j))

/-- Entrywise lower bound for positive entries of a backward product: if every positive entry of
each factor `P m` is at least `p₀ ≥ 0`, then any strictly positive entry of `backwardProd P t t₀`
(`t₀ ≤ t`) is at least `p₀ ^ (t - t₀)`. -/
theorem backwardProd_pos_ge_pow_of_pos_le {P : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ P m i j) {p₀ : R} (hp₀ : 0 ≤ p₀)
    (hlow : ∀ m i j, 0 < P m i j → p₀ ≤ P m i j)
    {t₀ t : ℕ} (ht : t₀ ≤ t) {i j : ι} (hpos : 0 < backwardProd P t t₀ i j) :
    p₀ ^ (t - t₀) ≤ backwardProd P t t₀ i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  rw [Nat.add_sub_cancel_left]
  induction d generalizing i with
  | zero =>
    rw [add_zero, backwardProd_self] at hpos ⊢
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij] at hpos
  | succ d ih =>
    rw [← add_assoc, backwardProd_succ_left (Nat.le_add_right t₀ d), Matrix.mul_apply]
      at hpos ⊢
    obtain ⟨k, _, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
      mul_nonneg (hnn (t₀ + d) i l) (backwardProd_nonneg hnn (t₀ + d) t₀ l j)).mp hpos
    have hk1 : 0 < P (t₀ + d) i k :=
      lt_of_le_of_ne (hnn (t₀ + d) i k) fun h0 ↦ by simp [← h0] at hkpos
    have hk2 : 0 < backwardProd P (t₀ + d) t₀ k j :=
      lt_of_le_of_ne (backwardProd_nonneg hnn (t₀ + d) t₀ k j) fun h0 ↦ by simp [← h0] at hkpos
    have hmul : p₀ ^ (d + 1) ≤ P (t₀ + d) i k * backwardProd P (t₀ + d) t₀ k j := by
      rw [pow_succ']
      exact mul_le_mul (hlow (t₀ + d) i k hk1) (ih hk2) (pow_nonneg hp₀ d)
        (hnn (t₀ + d) i k)
    exact hmul.trans (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (hnn (t₀ + d) i l) (backwardProd_nonneg hnn (t₀ + d) t₀ l j))
      (Finset.mem_univ k))

/-- If `P` is nonnegative, positive entries of every `P m` are uniformly bounded below by
`p₀ > 0`, and `backwardProd P (t + T) t` is entrywise strictly positive for some `T ≥ 1`, then
`HasUniformPosBlockProd P` holds with lower bound `p₀ ^ T`. -/
theorem hasUniformPosBlockProd_of_exists_pos_of_backwardProd_pos {P : ℕ → Matrix ι ι R}
    (hnn : ∀ m i j, 0 ≤ P m i j) {p₀ : R} (hp₀ : 0 < p₀)
    (hlow : ∀ m i j, 0 < P m i j → p₀ ≤ P m i j) {T : ℕ} (hT : 1 ≤ T)
    (hpos : ∀ t i j, 0 < backwardProd P (t + T) t i j) :
    HasUniformPosBlockProd P :=
  ⟨p₀ ^ T, pow_pos hp₀ T, T, hT, fun t i j ↦ by
    simpa [Nat.add_sub_cancel_left] using
      backwardProd_pos_ge_pow_of_pos_le hnn hp₀.le hlow (Nat.le_add_right t T) (hpos t i j)⟩

/-- Uniform joint strong connectivity with positive diagonal and a uniform positive lower bound
on nonzero entries implies `HasUniformPosBlockProd`. -/
theorem hasUniformPosBlockProd_of_isUniformlyJointlyStronglyConnected {P : ℕ → Matrix ι ι R}
    (hnn : ∀ t i j, 0 ≤ P t i j) (hdiag : ∀ t i, 0 < P t i i)
    (hp₀ : ∃ p₀ : R, 0 < p₀ ∧ ∀ t i j, 0 < P t i j → p₀ ≤ P t i j)
    (hconn :
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected (fun t ↦ (P t).supportDigraph)) :
    HasUniformPosBlockProd P := by
  obtain ⟨p₀, hp₀_pos, hlow⟩ := hp₀
  obtain ⟨T, hT, hpos⟩ :=
    exists_backwardProd_pos_of_isUniformlyJointlyStronglyConnected hnn hdiag hconn
  exact hasUniformPosBlockProd_of_exists_pos_of_backwardProd_pos hnn hp₀_pos hlow hT hpos

/-- Row-stochastic specialization: uniform joint strong connectivity of a row-stochastic
sequence with positive diagonal and a uniform positive lower bound on positive entries implies
`HasUniformPosBlockProd`. -/
theorem hasUniformPosBlockProd_of_rowStochastic_of_jointlyStronglyConnected
    {P : ℕ → Matrix ι ι R} (hsto : ∀ t, P t ∈ rowStochastic R ι)
    (hdiag : ∀ t i, 0 < P t i i)
    (hp₀ : ∃ p₀ : R, 0 < p₀ ∧ ∀ t i j, 0 < P t i j → p₀ ≤ P t i j)
    (hconn :
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected (fun t ↦ (P t).supportDigraph)) :
    HasUniformPosBlockProd P :=
  hasUniformPosBlockProd_of_isUniformlyJointlyStronglyConnected
    (fun t _ _ ↦ nonneg_of_mem_rowStochastic (hsto t)) hdiag hp₀ hconn

end JointConnectivityBridge

section DobrushinBlockContraction

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Any row-stochastic sequence with uniform positive block products satisfies uniform strict
Dobrushin contraction over fixed-length blocks `backwardProd P (t + T) t`. -/
theorem exists_dobrushinCoeff_backwardProd_lt_one_of_hasUniformPosBlockProd
    {P : ℕ → Matrix ι ι ℝ} (hsto : ∀ t, P t ∈ rowStochastic ℝ ι)
    (hblock : HasUniformPosBlockProd P) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∃ T : ℕ, 1 ≤ T ∧
      ∀ t : ℕ, dobrushinCoeff (backwardProd P (t + T) t) ≤ γ := by
  obtain ⟨ε, hε, T, hT, hge⟩ := hblock
  let γ : ℝ := 1 - (Fintype.card ι : ℝ) * ε
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_le : (Fintype.card ι : ℝ) * ε ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    calc (Fintype.card ι : ℝ) * ε
        = ∑ _j : ι, ε := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : ι, backwardProd P (0 + T) 0 i₀ j :=
          Finset.sum_le_sum fun j _ ↦ hge 0 i₀ j
      _ = 1 := sum_row_of_mem_rowStochastic (backwardProd_mem_rowStochastic hsto (0 + T) 0) i₀
  refine ⟨γ, sub_nonneg.mpr hprod_le, by linarith [mul_pos hcard_pos hε], T, hT, fun t ↦ ?_⟩
  have hstoB := backwardProd_mem_rowStochastic hsto (t + T) t
  have hinf : ε ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun ij : ι × ι ↦ backwardProd P (t + T) t ij.1 ij.2) :=
    Finset.le_inf' _ _ fun ij _ ↦ hge t ij.1 ij.2
  have hdob := dobrushinCoeff_le_one_sub_card_mul_inf' hstoB
  have hmul : (Fintype.card ι : ℝ) * ε ≤
      (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty
        (fun ij : ι × ι ↦ backwardProd P (t + T) t ij.1 ij.2) :=
    mul_le_mul_of_nonneg_left hinf hcard_pos.le
  linarith

end DobrushinBlockContraction

end UniformBlockPrimitivity

/-! ### 4. Switching and zero-diagonal separation witnesses -/

section Witnesses

/-- Concrete 4-state primitive row-stochastic matrix with identically zero diagonal, separating
uniform positive block primitivity from positive-diagonal uniform joint strong connectivity. -/
@[expose] noncomputable def primitiveZeroDiagWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1 / 2, 0, 0, 1 / 2], ![0, 0, 1, 0]]

/-- Definitional unfolding of `Matrix.primitiveZeroDiagWitness`. -/
theorem primitiveZeroDiagWitness_def :
    primitiveZeroDiagWitness =
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1 / 2, 0, 0, 1 / 2], ![0, 0, 1, 0]] := rfl

/-- Entrywise evaluation of `Matrix.primitiveZeroDiagWitness`. -/
@[grind =]
theorem primitiveZeroDiagWitness_apply (i j : Fin 4) :
    primitiveZeroDiagWitness i j =
      ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1 / 2, 0, 0, 1 / 2], ![0, 0, 1, 0]] i j := rfl

private lemma primitiveZeroDiagWitness_pow_two :
    primitiveZeroDiagWitness ^ 2 =
      Matrix.of ![![0, 0, 1, 0], ![1 / 2, 0, 0, 1 / 2],
        ![0, 1 / 2, 1 / 2, 0], ![1 / 2, 0, 0, 1 / 2]] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primitiveZeroDiagWitness_apply, Matrix.mul_apply, Fin.sum_univ_four]

private lemma primitiveZeroDiagWitness_pow_three :
    primitiveZeroDiagWitness ^ 3 =
      Matrix.of ![![1 / 2, 0, 0, 1 / 2], ![0, 1 / 2, 1 / 2, 0],
        ![1 / 4, 0, 1 / 2, 1 / 4], ![0, 1 / 2, 1 / 2, 0]] := by
  rw [pow_succ, primitiveZeroDiagWitness_pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primitiveZeroDiagWitness_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma primitiveZeroDiagWitness_pow_six :
    primitiveZeroDiagWitness ^ 6 =
      Matrix.of ![![1 / 4, 1 / 4, 1 / 4, 1 / 4], ![1 / 8, 1 / 4, 1 / 2, 1 / 8],
        ![1 / 4, 1 / 8, 3 / 8, 1 / 4], ![1 / 8, 1 / 4, 1 / 2, 1 / 8]] := by
  rw [show primitiveZeroDiagWitness ^ 6 =
      primitiveZeroDiagWitness ^ 3 * primitiveZeroDiagWitness ^ 3 by rw [← pow_add],
    primitiveZeroDiagWitness_pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `primitiveZeroDiagWitness` is row-stochastic. -/
theorem primitiveZeroDiagWitness_mem_rowStochastic :
    primitiveZeroDiagWitness ∈ rowStochastic ℝ (Fin 4) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [primitiveZeroDiagWitness_apply]
  · fin_cases i <;> simp [primitiveZeroDiagWitness_apply, Fin.sum_univ_four]; norm_num

/-- Every strictly positive entry of `primitiveZeroDiagWitness` is at least `1 / 2`. -/
theorem primitiveZeroDiagWitness_pos_ge (i j : Fin 4)
    (h : 0 < primitiveZeroDiagWitness i j) :
    (1 / 2 : ℝ) ≤ primitiveZeroDiagWitness i j := by
  fin_cases i <;> fin_cases j <;>
    simp [primitiveZeroDiagWitness_apply] at h ⊢ <;> norm_num at h ⊢

/-- All diagonal entries of `primitiveZeroDiagWitness` vanish. -/
@[simp]
theorem primitiveZeroDiagWitness_diag_eq_zero (i : Fin 4) :
    primitiveZeroDiagWitness i i = 0 := by
  fin_cases i <;> simp [primitiveZeroDiagWitness_apply]

/-- Every entry of `primitiveZeroDiagWitness ^ 6` is strictly positive. -/
theorem primitiveZeroDiagWitness_pow_six_pos (i j : Fin 4) :
    0 < (primitiveZeroDiagWitness ^ 6) i j := by
  rw [primitiveZeroDiagWitness_pow_six]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `primitiveZeroDiagWitness` is primitive. -/
theorem isPrimitive_primitiveZeroDiagWitness : primitiveZeroDiagWitness.IsPrimitive :=
  ⟨fun _ _ ↦ nonneg_of_mem_rowStochastic primitiveZeroDiagWitness_mem_rowStochastic,
    6, by decide, primitiveZeroDiagWitness_pow_six_pos⟩

/-- Combined separation theorem for `primitiveZeroDiagWitness`: the constant sequence
`fun _ ↦ primitiveZeroDiagWitness` is row-stochastic with uniform lower bound `1 / 2` on
positive entries, has uniformly positive `6`-step backward products (`HasUniformPosBlockProd`), and
has uniformly jointly strongly connected support digraphs, yet has all diagonal entries equal to
`0` (so the positive-diagonal hypothesis fails). -/
theorem primitiveZeroDiagWitness_properties :
    primitiveZeroDiagWitness ∈ rowStochastic ℝ (Fin 4) ∧
      (∀ i j : Fin 4, 0 < primitiveZeroDiagWitness i j →
        (1 / 2 : ℝ) ≤ primitiveZeroDiagWitness i j) ∧
      (∀ i j : Fin 4, 0 < (primitiveZeroDiagWitness ^ 6) i j) ∧
      primitiveZeroDiagWitness.IsPrimitive ∧
      (∀ t : ℕ, ∀ i j : Fin 4,
        0 < backwardProd (fun _ ↦ primitiveZeroDiagWitness) (t + 6) t i j) ∧
      HasUniformPosBlockProd (fun _ ↦ primitiveZeroDiagWitness) ∧
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected
        (fun _ ↦ primitiveZeroDiagWitness.supportDigraph) ∧
      (∀ i : Fin 4, primitiveZeroDiagWitness i i = 0) ∧
      ¬ (∀ t : ℕ, ∀ i : Fin 4, 0 < (fun _ ↦ primitiveZeroDiagWitness) t i i) := by
  have hsto := primitiveZeroDiagWitness_mem_rowStochastic
  have hprim := isPrimitive_primitiveZeroDiagWitness
  have hback : ∀ t : ℕ, ∀ i j : Fin 4,
      0 < backwardProd (fun _ ↦ primitiveZeroDiagWitness) (t + 6) t i j := fun t i j ↦ by
    rw [backwardProd_const _ (Nat.le_add_right t 6), Nat.add_sub_cancel_left]
    exact primitiveZeroDiagWitness_pow_six_pos i j
  have hblock : HasUniformPosBlockProd (fun _ ↦ primitiveZeroDiagWitness) :=
    (hasUniformPosBlockProd_const_iff (fun _ _ ↦ nonneg_of_mem_rowStochastic hsto)).mpr hprim
  have hconn : PaperLib.Digraph.IsUniformlyJointlyStronglyConnected
      (fun _ ↦ primitiveZeroDiagWitness.supportDigraph) :=
    PaperLib.Digraph.isUniformlyJointlyStronglyConnected_const_iff.mpr
      hprim.isIrreducible.isStronglyConnected_supportDigraph
  have hnotdiag : ¬ (∀ t : ℕ, ∀ i : Fin 4, 0 < (fun _ ↦ primitiveZeroDiagWitness) t i i) := by
    intro h
    simpa [primitiveZeroDiagWitness_diag_eq_zero 0] using h 0 0
  exact ⟨hsto, primitiveZeroDiagWitness_pos_ge, primitiveZeroDiagWitness_pow_six_pos, hprim,
    hback, hblock, hconn, primitiveZeroDiagWitness_diag_eq_zero, hnotdiag⟩

/-- Non-constant 3-periodic lazy random-walk sequence on `Fin 3` supported on the diagonal
together with the single rotating arc `Fin.ofNat 3 t → Fin.ofNat 3 t + 1` of
`PaperLib.Digraph.cycleStepFinThree t`. -/
@[expose] noncomputable def lazyCycleStochastic (t : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = Fin.ofNat 3 t then
      if j = Fin.ofNat 3 t then 1 / 2 else if j = Fin.ofNat 3 t + 1 then 1 / 2 else 0
    else if j = i then 1 else 0

/-- Definitional unfolding of `Matrix.lazyCycleStochastic`. -/
theorem lazyCycleStochastic_def (t : ℕ) :
    lazyCycleStochastic t =
      Matrix.of fun i j ↦
        if i = Fin.ofNat 3 t then
          if j = Fin.ofNat 3 t then 1 / 2 else if j = Fin.ofNat 3 t + 1 then 1 / 2 else 0
        else if j = i then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.lazyCycleStochastic`. -/
@[grind =]
theorem lazyCycleStochastic_apply (t : ℕ) (i j : Fin 3) :
    lazyCycleStochastic t i j =
      if i = Fin.ofNat 3 t then
        if j = Fin.ofNat 3 t then 1 / 2 else if j = Fin.ofNat 3 t + 1 then 1 / 2 else 0
      else if j = i then 1 else 0 := rfl

/-- Witness showing that the uniform joint strong connectivity hypotheses hold on the non-constant
switching sequence `lazyCycleStochastic` (whose individual time slices are all reducible),
producing uniform positive block products and strict Dobrushin block contraction. -/
theorem lazyCycleStochastic_properties :
    (∀ t : ℕ, lazyCycleStochastic t ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ t : ℕ, ∀ i : Fin 3, 0 < lazyCycleStochastic t i i) ∧
      (∀ t : ℕ, ∀ i j : Fin 3,
        0 < lazyCycleStochastic t i j → (1 / 2 : ℝ) ≤ lazyCycleStochastic t i j) ∧
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected
        (fun t ↦ (lazyCycleStochastic t).supportDigraph) ∧
      (∀ t : ℕ, ¬ (lazyCycleStochastic t).IsIrreducible) ∧
      HasUniformPosBlockProd lazyCycleStochastic ∧
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∃ T : ℕ, 1 ≤ T ∧
        ∀ t : ℕ, dobrushinCoeff (backwardProd lazyCycleStochastic (t + T) t) ≤ γ := by
  have hsto : ∀ t : ℕ, lazyCycleStochastic t ∈ rowStochastic ℝ (Fin 3) := fun t ↦ by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [lazyCycleStochastic_apply]
      split_ifs <;> norm_num
    · simp only [lazyCycleStochastic_apply, Fin.sum_univ_three]
      obtain ⟨k, hk⟩ : ∃ k : Fin 3, k = Fin.ofNat 3 t := ⟨_, rfl⟩
      rw [← hk]
      fin_cases i <;> fin_cases k <;> norm_num
  have hdiag : ∀ t : ℕ, ∀ i : Fin 3, 0 < lazyCycleStochastic t i i := fun t i ↦ by
    simp only [lazyCycleStochastic_apply]
    split_ifs <;> norm_num
  have hlow : ∀ t : ℕ, ∀ i j : Fin 3,
      0 < lazyCycleStochastic t i j → (1 / 2 : ℝ) ≤ lazyCycleStochastic t i j := fun t i j h ↦ by
    simp only [lazyCycleStochastic_apply] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have hsub : ∀ t : ℕ,
      PaperLib.Digraph.cycleStepFinThree t ≤ (lazyCycleStochastic t).supportDigraph := by
    intro t u v huv
    rw [PaperLib.Digraph.cycleStepFinThree_adj] at huv
    rw [supportDigraph_adj, lazyCycleStochastic_apply, huv.1, huv.2]
    simp
  have hconn : PaperLib.Digraph.IsUniformlyJointlyStronglyConnected
      (fun t ↦ (lazyCycleStochastic t).supportDigraph) := by
    obtain ⟨T, hT, hstrong⟩ :=
      PaperLib.Digraph.isUniformlyJointlyStronglyConnected_iff.mp
        PaperLib.Digraph.isUniformlyJointlyStronglyConnected_cycleStepFinThree
    refine PaperLib.Digraph.isUniformlyJointlyStronglyConnected_iff.mpr ⟨T, hT, fun t ↦ ?_⟩
    refine (hstrong t).mono fun u v huv ↦ ?_
    obtain ⟨k, htk, hkT, hadj⟩ := (PaperLib.Digraph.jointInterval_adj _ t (t + T) u v).mp huv
    exact (PaperLib.Digraph.jointInterval_adj _ t (t + T) u v).mpr ⟨k, htk, hkT, hsub k hadj⟩
  have hnot_irr : ∀ t : ℕ, ¬ (lazyCycleStochastic t).IsIrreducible := fun t hirr ↦ by
    let u : Fin 3 := Fin.ofNat 3 t + 1
    let v : Fin 3 := Fin.ofNat 3 t
    have huv : u ≠ v := by simp [u, v]
    have hreach := hirr.isStronglyConnected_supportDigraph u v
    have hstay : ∀ w : Fin 3,
        Relation.ReflTransGen (lazyCycleStochastic t).supportDigraph.Adj u w → w = u := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail x y _ hxy ih =>
        subst ih
        rw [supportDigraph_adj, lazyCycleStochastic_apply] at hxy
        by_cases hy : y = u
        · exact hy
        · exfalso
          simp [u] at hxy hy
          simp [hy] at hxy
    exact huv (hstay v hreach).symm
  have hblock : HasUniformPosBlockProd lazyCycleStochastic :=
    hasUniformPosBlockProd_of_rowStochastic_of_jointlyStronglyConnected
      hsto hdiag ⟨1 / 2, by norm_num, hlow⟩ hconn
  exact ⟨hsto, hdiag, hlow, hconn, hnot_irr, hblock,
    exists_dobrushinCoeff_backwardProd_lt_one_of_hasUniformPosBlockProd hsto hblock⟩

end Witnesses

end Matrix
