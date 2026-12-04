module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.OrderDual
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tuple-Word Descents, Major Index, Interleaving Shuffles, and the Garsia–Gessel Shuffle Theorem

This module develops descent sets and MacMahon's major index for finite tuple words `Fin n → α`,
combinatorial shuffle masks and subword interleaving for pairs of words `(u : Fin j → α,
v : Fin k → α)`, and Garsia–Gessel's $q$-binomial shuffle theorem for disjoint injective words
over any linearly ordered alphabet and commutative semiring.

## Main declarations

- `FinWord.descentSet`, `FinWord.majorIndex`:
  the $0$-indexed descent finset and $1$-indexed major index $\mathrm{maj}(w) =
  \sum_{i \in \mathrm{Des}(w)} (i + 1)$ of a finite word $w : \mathrm{Fin}\, n \to \alpha$, with
  monotonicity vanishing, strict-monotone order invariance, upper bound $\binom{n}{2}$, and
  compatibility with `Equiv.Perm.descentSet` and `Equiv.Perm.majorIndex`.
- `FinWord.ShuffleMask`, `FinWord.interleave`, `FinWord.shuffleFinset`:
  size-$j$ position masks in $\mathrm{Fin}(j + k)$, order-preserving interleaving of
  $u : \mathrm{Fin}\, j \to \alpha$ and $v : \mathrm{Fin}\, k \to \alpha$, subword extraction and
  uniqueness characterization, additive weight preservation, and injectivity on alphabet-disjoint
  words.
- `FinWord.sum_pow_majorIndex_interleave`, `FinWord.sum_pow_majorIndex_shuffleFinset`:
  Garsia–Gessel's Shuffle Theorem showing that summing $q^{\mathrm{maj}(w)}$ over all
  $\binom{j + k}{k}$ shuffles of disjoint injective words $u$ and $v$ equals
  $q^{\mathrm{maj}(u) + \mathrm{maj}(v)} \binom{j + k}{k}_q$ in any commutative semiring.
-/

public section

namespace FinWord

/-! ### 1. Word Descent Set and Major Index -/

section DescentAndMajor

/-- The $0$-indexed descent set $\{i \in \mathrm{Fin}\, n \mid i + 1 < n \text{ and }
w(i + 1) < w(i)\}$ of a finite tuple word $w : \mathrm{Fin}\, n \to \alpha$. -/
noncomputable def descentSet {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) :
    Finset (Fin n) :=
  let _ := Classical.decPred fun i : Fin n ↦ ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i
  Finset.univ.filter fun i : Fin n ↦ ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i

/-- Unfolded filtering representation of `FinWord.descentSet`. -/
theorem descentSet_def {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) :
    descentSet w =
      let _ := Classical.decPred fun i : Fin n ↦ ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i
      Finset.univ.filter fun i : Fin n ↦ ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i := by
  rfl

/-- An index $i \in \mathrm{Fin}\, n$ belongs to `descentSet w` if and only if $i + 1 < n$ and
$w(i + 1) < w(i)$. -/
@[simp, grind =]
theorem mem_descentSet_iff {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) (i : Fin n) :
    i ∈ descentSet w ↔ ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i := by
  simp [descentSet]

/-- On a nonempty word $w : \mathrm{Fin}(n + 1) \to \alpha$, `i.castSucc` is a descent if and
only if $w(i + 1) < w(i)$. -/
theorem castSucc_mem_descentSet_iff {α : Type*} [Preorder α] {n : ℕ}
    (w : Fin (n + 1) → α) (i : Fin n) :
    i.castSucc ∈ descentSet w ↔ w i.succ < w i.castSucc := by
  rw [mem_descentSet_iff]
  exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_lt_succ i.isLt, hlt⟩⟩

/-- The final position `Fin.last n` is never a descent of $w : \mathrm{Fin}(n + 1) \to \alpha$. -/
theorem last_notMem_descentSet {α : Type*} [Preorder α] {n : ℕ} (w : Fin (n + 1) → α) :
    Fin.last n ∉ descentSet w := by
  rw [mem_descentSet_iff]
  rintro ⟨h, _⟩
  exact Nat.lt_irrefl (n + 1) h

/-- Every empty word $w : \mathrm{Fin}\, 0 \to \alpha$ has empty descent set. -/
@[simp, grind =]
theorem descentSet_zero {α : Type*} [Preorder α] (w : Fin 0 → α) : descentSet w = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every length-$1$ word $w : \mathrm{Fin}\, 1 \to \alpha$ has empty descent set. -/
@[simp, grind =]
theorem descentSet_one {α : Type*} [Preorder α] (w : Fin 1 → α) : descentSet w = ∅ := by
  ext i
  fin_cases i
  exact iff_of_false (last_notMem_descentSet w) (Finset.notMem_empty _)

/-- A monotone word $w : \mathrm{Fin}\, n \to \alpha$ has no descents. -/
theorem descentSet_eq_empty_of_monotone {α : Type*} [Preorder α] {n : ℕ} {w : Fin n → α}
    (hw : Monotone w) : descentSet w = ∅ := by
  ext i
  simp only [mem_descentSet_iff, Finset.notMem_empty, iff_false, not_exists]
  intro h hlt
  exact not_le_of_gt hlt (hw (Nat.le_succ (i : ℕ)))

/-- Post-composing a word over a linearly ordered alphabet with a strictly monotone map preserves
its descent set. -/
@[simp]
theorem descentSet_comp_of_strictMono {α β : Type*} [LinearOrder α] [Preorder β] {n : ℕ}
    {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    descentSet (f ∘ w) = descentSet w := by
  ext i
  simp [hf.lt_iff_lt]

/-- MacMahon's major index $\mathrm{maj}(w) = \sum_{i \in \mathrm{Des}(w)} (i + 1)$ of a finite
tuple word $w : \mathrm{Fin}\, n \to \alpha$. -/
noncomputable def majorIndex {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) : ℕ :=
  ∑ i ∈ descentSet w, ((i : ℕ) + 1)

/-- Definitional expansion of `FinWord.majorIndex` as a sum over `FinWord.descentSet`. -/
theorem majorIndex_def {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) :
    majorIndex w = ∑ i ∈ descentSet w, ((i : ℕ) + 1) := by
  rfl

/-- Every empty word $w : \mathrm{Fin}\, 0 \to \alpha$ has major index $0$. -/
@[simp, grind =]
theorem majorIndex_zero {α : Type*} [Preorder α] (w : Fin 0 → α) : majorIndex w = 0 := by
  simp [majorIndex_def]

/-- Every length-$1$ word $w : \mathrm{Fin}\, 1 \to \alpha$ has major index $0$. -/
@[simp, grind =]
theorem majorIndex_one {α : Type*} [Preorder α] (w : Fin 1 → α) : majorIndex w = 0 := by
  simp [majorIndex_def]

/-- A monotone word $w : \mathrm{Fin}\, n \to \alpha$ has major index $0$. -/
theorem majorIndex_eq_zero_of_monotone {α : Type*} [Preorder α] {n : ℕ} {w : Fin n → α}
    (hw : Monotone w) : majorIndex w = 0 := by
  rw [majorIndex_def, descentSet_eq_empty_of_monotone hw, Finset.sum_empty]

/-- Post-composing a word over a linearly ordered alphabet with a strictly monotone map preserves
its major index. -/
@[simp]
theorem majorIndex_comp_of_strictMono {α β : Type*} [LinearOrder α] [Preorder β] {n : ℕ}
    {f : α → β} (hf : StrictMono f) (w : Fin n → α) :
    majorIndex (f ∘ w) = majorIndex w := by
  rw [majorIndex_def, descentSet_comp_of_strictMono hf, ← majorIndex_def]

private lemma sum_fin_succ_eq_choose_two (m : ℕ) :
    (∑ j : Fin m, ((j : ℕ) + 1)) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    simp only [Fin.val_castSucc]
    rw [ih, add_comm]

/-- For every word $w : \mathrm{Fin}\, n \to \alpha$, its major index satisfies
$\mathrm{maj}(w) \le \binom{n}{2}$. -/
theorem majorIndex_le_choose_two {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α) :
    majorIndex w ≤ n.choose 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : descentSet w ⊆ Finset.univ.map Fin.castSuccEmb := by
      intro i hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · exact False.elim (last_notMem_descentSet w hi)
    calc
      majorIndex w ≤ ∑ i ∈ Finset.univ.map Fin.castSuccEmb, ((i : ℕ) + 1) :=
        Finset.sum_le_sum_of_subset hsub
      _ = ∑ j : Fin m, ((j : ℕ) + 1) := by
        rw [Finset.sum_map]
        rfl
      _ = (m + 1).choose 2 := sum_fin_succ_eq_choose_two m

/-- Viewing a permutation $\sigma \in \mathfrak{S}_n$ as a tuple word agrees with
`Equiv.Perm.descentSet`. -/
@[simp]
theorem descentSet_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    descentSet (σ : Fin n → Fin n) = σ.descentSet := by
  ext i
  simp [Equiv.Perm.isDescentAt_iff]

/-- Viewing a permutation $\sigma \in \mathfrak{S}_n$ as a tuple word agrees with
`Equiv.Perm.majorIndex`. -/
@[simp]
theorem majorIndex_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    majorIndex (σ : Fin n → Fin n) = σ.majorIndex := by
  rw [majorIndex_def, descentSet_perm, Equiv.Perm.majorIndex_def]

end DescentAndMajor

/-! ### 2. Shuffle Masks and Word Interleaving -/

section ShuffleAndInterleave

/-- A $(j, k)$-shuffle mask is a subset $S \subseteq \mathrm{Fin}(j + k)$ of cardinality $j$,
specifying the positions occupied by the first word in a length-$(j + k)$ interleaving. -/
@[expose]
def ShuffleMask (j k : ℕ) : Type :=
  {S : Finset (Fin (j + k)) // S.card = j}

/-- Extensionality of shuffle masks via their underlying `Finset`. -/
@[ext]
theorem ShuffleMask.ext {j k : ℕ} {S₁ S₂ : ShuffleMask j k} (h : S₁.1 = S₂.1) : S₁ = S₂ :=
  Subtype.ext h

/-- Finite enumeration of $(j, k)$-shuffle masks. -/
instance instFintypeShuffleMask (j k : ℕ) : Fintype (ShuffleMask j k) :=
  Subtype.fintype fun S : Finset (Fin (j + k)) ↦ S.card = j

/-- Decidable equality on $(j, k)$-shuffle masks. -/
instance instDecidableEqShuffleMask (j k : ℕ) : DecidableEq (ShuffleMask j k) :=
  inferInstanceAs (DecidableEq {S : Finset (Fin (j + k)) // S.card = j})

/-- There are $\binom{j + k}{j}$ shuffle masks of type `(j, k)`. -/
theorem card_shuffleMask_eq_choose_left (j k : ℕ) :
    Fintype.card (ShuffleMask j k) = (j + k).choose j := by
  let e : ShuffleMask j k ≃ Finset.powersetCard j (Finset.univ : Finset (Fin (j + k))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun S ↦ rfl
      right_inv := fun S ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- There are $\binom{j + k}{k}$ shuffle masks of type `(j, k)`. -/
@[simp]
theorem card_shuffleMask (j k : ℕ) :
    Fintype.card (ShuffleMask j k) = (j + k).choose k := by
  rw [card_shuffleMask_eq_choose_left, ← Nat.choose_symm_add, Nat.add_comm]

/-- The complement $S^c \subseteq \mathrm{Fin}(j + k)$ of a $(j, k)$-shuffle mask $S$ has
cardinality $k$. -/
@[simp, grind =]
theorem card_compl_shuffleMask {j k : ℕ} (S : ShuffleMask j k) : S.1ᶜ.card = k := by
  rw [Finset.card_compl, Fintype.card_fin, S.2, Nat.add_sub_cancel_left]

/-- Order-preserving interleaving of $u : \mathrm{Fin}\, j \to \alpha$ along $S$ and
$v : \mathrm{Fin}\, k \to \alpha$ along $S^c$. -/
def interleave {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (S : ShuffleMask j k) : Fin (j + k) → α :=
  fun i ↦
    if hi : i ∈ S.1 then
      u ((S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩)
    else
      v ((S.1ᶜ.orderIsoOfFin (card_compl_shuffleMask S)).symm ⟨i, Finset.mem_compl.mpr hi⟩)

/-- Definitional expansion of `FinWord.interleave`. -/
theorem interleave_def {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (S : ShuffleMask j k) :
    interleave u v S = fun i ↦
      if hi : i ∈ S.1 then
        u ((S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩)
      else
        v ((S.1ᶜ.orderIsoOfFin (card_compl_shuffleMask S)).symm ⟨i, Finset.mem_compl.mpr hi⟩) := by
  rfl

/-- Pointwise evaluation of `FinWord.interleave`. -/
theorem interleave_apply {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (S : ShuffleMask j k) (i : Fin (j + k)) :
    interleave u v S i =
      if hi : i ∈ S.1 then
        u ((S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩)
      else
        v ((S.1ᶜ.orderIsoOfFin (card_compl_shuffleMask S)).symm ⟨i, Finset.mem_compl.mpr hi⟩) := by
  rfl

/-- Extracting the $r$-th element of $S$ from `interleave u v S` recovers $u(r)$. -/
@[simp, grind =]
theorem interleave_orderEmbOfFin_left {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (S : ShuffleMask j k) (r : Fin j) :
    interleave u v S (S.1.orderEmbOfFin S.2 r) = u r := by
  have hi : S.1.orderEmbOfFin S.2 r ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 r
  rw [interleave_apply]
  split_ifs
  congr 1
  have hsub : (⟨S.1.orderEmbOfFin S.2 r, hi⟩ : ↥S.1) = S.1.orderIsoOfFin S.2 r := by
    ext
    rfl
  rw [hsub, OrderIso.symm_apply_apply]

/-- Extracting the $s$-th element of $S^c$ from `interleave u v S` recovers $v(s)$. -/
@[simp, grind =]
theorem interleave_orderEmbOfFin_compl {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (S : ShuffleMask j k) (s : Fin k) :
    interleave u v S (S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) s) = v s := by
  have hmem : S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) s ∈ S.1ᶜ :=
    Finset.orderEmbOfFin_mem S.1ᶜ (card_compl_shuffleMask S) s
  have hi : S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) s ∉ S.1 :=
    Finset.mem_compl.mp hmem
  rw [interleave_apply]
  split_ifs
  congr 1
  have hsub :
      (⟨S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) s, hmem⟩ : ↥(S.1ᶜ)) =
        S.1ᶜ.orderIsoOfFin (card_compl_shuffleMask S) s := by
    ext
    rfl
  rw [hsub, OrderIso.symm_apply_apply]

/-- Interleaving two alphabet-disjoint injective words produces an injective word. -/
theorem injective_interleave {α : Type*} {j k : ℕ} {u : Fin j → α} {v : Fin k → α}
    (hu : Function.Injective u) (hv : Function.Injective v) (hdisj : ∀ r s, u r ≠ v s)
    (S : ShuffleMask j k) : Function.Injective (interleave u v S) := by
  intro i₁ i₂ heq
  rw [interleave_apply, interleave_apply] at heq
  split_ifs at heq with hi₁ hi₂
  · have h := (S.1.orderIsoOfFin S.2).symm.injective (hu heq)
    exact congrArg Subtype.val h
  · exact False.elim (hdisj _ _ heq)
  · exact False.elim (hdisj _ _ heq.symm)
  · have h := (S.1ᶜ.orderIsoOfFin (card_compl_shuffleMask S)).symm.injective (hv heq)
    exact congrArg Subtype.val h

private lemma sum_subset_eq_sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] {n m : ℕ}
    (T : Finset (Fin n)) (hT : T.card = m) (g : Fin n → M) :
    (∑ i ∈ T, g i) = ∑ r : Fin m, g (T.orderEmbOfFin hT r) := by
  have hmap : Finset.univ.map (T.orderEmbOfFin hT).toEmbedding = T := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem T hT r,
      fun hi ↦ ⟨(T.orderIsoOfFin hT).symm ⟨i, hi⟩, by
        change (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨i, hi⟩) : Fin n) = i
        rw [OrderIso.apply_symm_apply]⟩⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- Summing any additive weight along `interleave u v S` equals the sum along `u` plus the sum
along `v`. -/
theorem sum_comp_interleave {α M : Type*} [AddCommMonoid M] {j k : ℕ} (wt : α → M)
    (u : Fin j → α) (v : Fin k → α) (S : ShuffleMask j k) :
    (∑ i : Fin (j + k), wt (interleave u v S i)) =
      (∑ r : Fin j, wt (u r)) + ∑ s : Fin k, wt (v s) := by
  rw [← Finset.sum_add_sum_compl S.1,
    sum_subset_eq_sum_orderEmbOfFin S.1 S.2,
    sum_subset_eq_sum_orderEmbOfFin S.1ᶜ (card_compl_shuffleMask S)]
  simp only [interleave_orderEmbOfFin_left, interleave_orderEmbOfFin_compl]

/-- When `u` and `v` use disjoint alphabets, distinct shuffle masks yield distinct interleaved
words. -/
theorem interleave_injective_of_disjoint {α : Type*} {j k : ℕ} {u : Fin j → α} {v : Fin k → α}
    (hdisj : ∀ r s, u r ≠ v s) : Function.Injective (interleave u v) := by
  intro S₁ S₂ h
  ext i
  have hi := congr_fun h i
  rw [interleave_apply, interleave_apply] at hi
  constructor
  · intro h₁
    by_contra h₂
    split_ifs at hi
    exact hdisj _ _ hi
  · intro h₂
    by_contra h₁
    split_ifs at hi
    exact hdisj _ _ hi.symm

/-- Subword characterization of interleaving: if restricting $w : \mathrm{Fin}(j + k) \to \alpha$
to $S$ gives $u$ and restricting $w$ to $S^c$ gives $v$, then $w = \mathrm{interleave}\, u\, v\,
\langle S, hS\rangle$. -/
theorem eq_interleave_of_subwords {α : Type*} {j k : ℕ} {u : Fin j → α} {v : Fin k → α}
    {w : Fin (j + k) → α} {S : Finset (Fin (j + k))} (hS : S.card = j)
    (hu : ∀ r : Fin j, w (S.orderEmbOfFin hS r) = u r)
    (hv : ∀ s : Fin k, w (Sᶜ.orderEmbOfFin (card_compl_shuffleMask ⟨S, hS⟩) s) = v s) :
    w = interleave u v ⟨S, hS⟩ := by
  let mask : ShuffleMask j k := ⟨S, hS⟩
  change w = interleave u v mask
  funext i
  rw [interleave_apply]
  split_ifs with hi
  · rw [← hu]
    congr 1
    change i = (S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi⟩) : Fin (j + k))
    rw [OrderIso.apply_symm_apply]
  · rw [← hv]
    congr 1
    have hmem : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    let hSc := card_compl_shuffleMask mask
    change i = (Sᶜ.orderIsoOfFin hSc ((Sᶜ.orderIsoOfFin hSc).symm ⟨i, hmem⟩) : Fin (j + k))
    rw [OrderIso.apply_symm_apply]

/-- The finite set of all interleaved shuffles of $u : \mathrm{Fin}\, j \to \alpha$ and
$v : \mathrm{Fin}\, k \to \alpha$. -/
noncomputable def shuffleFinset {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α) :
    Finset (Fin (j + k) → α) :=
  let _ := Classical.decEq (Fin (j + k) → α)
  Finset.univ.image (interleave u v)

/-- Unfolded image representation of `FinWord.shuffleFinset`. -/
theorem shuffleFinset_def {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α) :
    shuffleFinset u v =
      let _ := Classical.decEq (Fin (j + k) → α)
      Finset.univ.image (interleave u v) := by
  rfl

/-- A word $w$ belongs to `shuffleFinset u v` if and only if $w = \mathrm{interleave}\, u\, v\, S$
for some shuffle mask $S$. -/
@[simp, grind =]
theorem mem_shuffleFinset_iff {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (w : Fin (j + k) → α) :
    w ∈ shuffleFinset u v ↔ ∃ S : ShuffleMask j k, interleave u v S = w := by
  simp [shuffleFinset]

/-- When $u$ and $v$ have disjoint alphabets, `shuffleFinset u v` has exact cardinality
$\binom{j + k}{k}$. -/
theorem card_shuffleFinset_of_disjoint {α : Type*} {j k : ℕ} {u : Fin j → α} {v : Fin k → α}
    (hdisj : ∀ r s, u r ≠ v s) :
    (shuffleFinset u v).card = (j + k).choose k := by
  let _ := Classical.decEq (Fin (j + k) → α)
  change (Finset.univ.image (interleave u v)).card = (j + k).choose k
  rw [Finset.card_image_of_injective _ (interleave_injective_of_disjoint hdisj),
    Finset.card_univ, card_shuffleMask]

end ShuffleAndInterleave

/-! ### 3. Garsia–Gessel Shuffle Theorem -/

section GarsiaGessel

open scoped Polynomial

private def pairLex {α : Type*} {n : ℕ} (f : Fin n → ℕ) (w : Fin n → α) (i : Fin n) :
    ℕᵒᵈ ×ₗ α :=
  toLex (OrderDual.toDual (f i), w i)

private def Compatible {α : Type*} [LinearOrder α] {n : ℕ} (w : Fin n → α)
    (f : Fin n → ℕ) : Prop :=
  StrictMono (pairLex f w)

private lemma strictMono_fin_of_step {β : Type*} [Preorder β] {n : ℕ} {g : Fin n → β}
    (hstep : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), g i < g ⟨(i : ℕ) + 1, h⟩) :
    StrictMono g := by
  intro i j hij
  change (i : ℕ) < (j : ℕ) at hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  have hgen : ∀ (d : ℕ) (hd : (i : ℕ) + d + 1 < n),
      g i < g ⟨(i : ℕ) + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hstep i hd
    | succ d ih =>
      intro hd
      have hd' : (i : ℕ) + d + 1 < n := by omega
      exact lt_trans (ih hd') (hstep ⟨(i : ℕ) + d + 1, hd'⟩ hd)
  have hj : (i : ℕ) + k + 1 < n := by omega
  have heq : (⟨(i : ℕ) + k + 1, hj⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  exact heq ▸ hgen k hj

private lemma compatible_iff {α : Type*} [LinearOrder α] {n : ℕ} {w : Fin n → α}
    (hw : Function.Injective w) (f : Fin n → ℕ) :
    Compatible w f ↔
      Antitone f ∧
        ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), i ∈ descentSet w → f ⟨(i : ℕ) + 1, h⟩ < f i := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hlex := (Prod.Lex.lt_iff.mp (hf hlt))
        rcases hlex with h1 | ⟨h1, _⟩
        · exact le_of_lt (OrderDual.toDual_lt_toDual.mp h1)
        · exact le_of_eq (congrArg OrderDual.ofDual h1).symm
    · intro i h hi
      rw [mem_descentSet_iff] at hi
      obtain ⟨_, hwlt⟩ := hi
      have hilt : i < ⟨(i : ℕ) + 1, h⟩ := Nat.lt_succ_self (i : ℕ)
      rcases Prod.Lex.lt_iff.mp (hf hilt) with h1 | ⟨_, h2⟩
      · exact OrderDual.toDual_lt_toDual.mp h1
      · exact False.elim (lt_asymm hwlt h2)
  · rintro ⟨hant, hdes⟩
    refine strictMono_fin_of_step fun i h ↦ ?_
    rw [Prod.Lex.lt_iff]
    have hle : f ⟨(i : ℕ) + 1, h⟩ ≤ f i := hant (le_of_lt (Nat.lt_succ_self (i : ℕ)))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (OrderDual.toDual_lt_toDual.mpr hlt)
    · refine Or.inr ⟨congrArg OrderDual.toDual heq.symm, ?_⟩
      have hnot : i ∉ descentSet w := fun hi ↦ (ne_of_lt (hdes i h hi)) heq
      rw [mem_descentSet_iff, not_exists] at hnot
      have hwle : w i ≤ w ⟨(i : ℕ) + 1, h⟩ := le_of_not_gt (hnot h)
      have hne : i ≠ ⟨(i : ℕ) + 1, h⟩ := by
        intro heqi
        exact Nat.ne_of_lt (Nat.lt_succ_self (i : ℕ)) (congrArg Fin.val heqi)
      exact lt_of_le_of_ne hwle (hw.ne hne)

private noncomputable def macMahonMap {α : Type*} [Preorder α] {n : ℕ}
    (w : Fin n → α) (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ r : Fin n, if i ≤ r then d r + (if r ∈ descentSet w then 1 else 0) else 0

private noncomputable def macMahonInv {α : Type*} [Preorder α] {n : ℕ}
    (w : Fin n → α) (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : (i : ℕ) + 1 < n then
    f i - f ⟨(i : ℕ) + 1, h⟩ - (if i ∈ descentSet w then 1 else 0)
  else
    f i

private lemma macMahonMap_step {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α)
    (d : Fin n → ℕ) (i : Fin n) (h : (i : ℕ) + 1 < n) :
    macMahonMap w d i =
      d i + (if i ∈ descentSet w then 1 else 0) + macMahonMap w d ⟨(i : ℕ) + 1, h⟩ := by
  let i' : Fin n := ⟨(i : ℕ) + 1, h⟩
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun r : Fin n ↦ if i ≤ r then d r + (if r ∈ descentSet w then 1 else 0) else 0)
    (Finset.mem_univ i)).symm
  have h2 := (Finset.add_sum_erase Finset.univ
    (fun r : Fin n ↦ if i' ≤ r then d r + (if r ∈ descentSet w then 1 else 0) else 0)
    (Finset.mem_univ i)).symm
  have hi' : ¬ (i' ≤ i) := by
    change ¬ ((i : ℕ) + 1 ≤ (i : ℕ))
    omega
  simp only [le_refl, ↓reduceIte] at h1
  simp only [hi', ↓reduceIte, zero_add] at h2
  change _ = d i + (if i ∈ descentSet w then 1 else 0) + macMahonMap w d i'
  rw [macMahonMap, macMahonMap, h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hne : r ≠ i := Finset.ne_of_mem_erase hr
  have hiff : i ≤ r ↔ i' ≤ r := by
    change (i : ℕ) ≤ (r : ℕ) ↔ (i : ℕ) + 1 ≤ (r : ℕ)
    have hval : (r : ℕ) ≠ (i : ℕ) := fun hv ↦ hne (Fin.ext hv)
    omega
  by_cases hir : i ≤ r
  · have hir' : i' ≤ r := hiff.mp hir
    simp [hir, hir']
  · have hir' : ¬ (i' ≤ r) := mt hiff.mpr hir
    simp [hir, hir']

private lemma macMahonMap_of_not_lt {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α)
    (d : Fin n → ℕ) (i : Fin n) (h : ¬ ((i : ℕ) + 1 < n)) :
    macMahonMap w d i = d i := by
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun r : Fin n ↦ if i ≤ r then d r + (if r ∈ descentSet w then 1 else 0) else 0)
    (Finset.mem_univ i)).symm
  have hni : i ∉ descentSet w := by
    rw [mem_descentSet_iff]
    rintro ⟨hlt, _⟩
    exact h hlt
  have hrest : ∑ x ∈ Finset.univ.erase i,
      (if i ≤ x then d x + (if x ∈ descentSet w then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : (r : ℕ) ≠ (i : ℕ) := fun hv ↦ Finset.ne_of_mem_erase hr (Fin.ext hv)
    have hnotle : ¬ (i ≤ r) := by
      change ¬ ((i : ℕ) ≤ (r : ℕ))
      have := r.isLt
      omega
    exact ite_eq_right_iff.mpr fun hle ↦ False.elim (hnotle hle)
  rw [macMahonMap, h1, hrest]
  simp [hni]

private lemma compatible_macMahonMap {α : Type*} [LinearOrder α] {n : ℕ} {w : Fin n → α}
    (hw : Function.Injective w) (d : Fin n → ℕ) :
    Compatible w (macMahonMap w d) := by
  rw [compatible_iff hw]
  refine ⟨?_, ?_⟩
  · intro i j hij
    simp only [macMahonMap]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hjr : j ≤ r
    · have hir : i ≤ r := le_trans hij hjr
      simp [hjr, hir]
    · simp [hjr]
  · intro i h hi
    have hstep := macMahonMap_step w d i h
    simp only [hi, ↓reduceIte] at hstep
    omega

private lemma macMahonInv_macMahonMap {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α)
    (d : Fin n → ℕ) : macMahonInv w (macMahonMap w d) = d := by
  funext i
  rw [macMahonInv]
  by_cases h : (i : ℕ) + 1 < n
  · simp only [h, ↓reduceDIte]
    have hstep := macMahonMap_step w d i h
    omega
  · simp only [h, ↓reduceDIte]
    exact macMahonMap_of_not_lt w d i h

private lemma macMahonMap_macMahonInv {α : Type*} [LinearOrder α] {n : ℕ} {w : Fin n → α}
    (hw : Function.Injective w) {f : Fin n → ℕ} (hf : Compatible w f) :
    macMahonMap w (macMahonInv w f) = f := by
  obtain ⟨hant, hdes⟩ := (compatible_iff hw f).mp hf
  funext i
  suffices ∀ (k : ℕ) (j : Fin n), n - 1 - (j : ℕ) = k →
      macMahonMap w (macMahonInv w f) j = f j from
    this (n - 1 - (i : ℕ)) i rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    have hnot : ¬ ((j : ℕ) + 1 < n) := by
      have := j.isLt
      omega
    rw [macMahonMap_of_not_lt w _ j hnot]
    simp [macMahonInv, hnot]
  | succ k ih =>
    intro j hj
    have hlt : (j : ℕ) + 1 < n := by
      have := j.isLt
      omega
    let j' : Fin n := ⟨(j : ℕ) + 1, hlt⟩
    have hj' : n - 1 - (j' : ℕ) = k := by
      change n - 1 - ((j : ℕ) + 1) = k
      omega
    have hstep := macMahonMap_step w (macMahonInv w f) j hlt
    rw [ih j' hj'] at hstep
    have hinv : macMahonInv w f j =
        f j - f j' - (if j ∈ descentSet w then 1 else 0) := by
      simp [macMahonInv, hlt, j']
    rw [hinv] at hstep
    by_cases hjd : j ∈ descentSet w
    · have hflt : f j' < f j := hdes j hlt hjd
      simp only [hjd, ↓reduceIte] at hstep
      omega
    · have hfle : f j' ≤ f j := hant (le_of_lt (Nat.lt_succ_self (j : ℕ)))
      simp only [hjd, ↓reduceIte] at hstep
      omega

private lemma sum_macMahonMap {α : Type*} [Preorder α] {n : ℕ} (w : Fin n → α)
    (d : Fin n → ℕ) :
    (∑ i : Fin n, macMahonMap w d i) =
      majorIndex w + ∑ r : Fin n, ((r : ℕ) + 1) * d r := by
  simp only [macMahonMap]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin n,
      (∑ i : Fin n, if i ≤ r then d r + (if r ∈ descentSet w then 1 else 0) else 0) =
        ((r : ℕ) + 1) * d r + if r ∈ descentSet w then (r : ℕ) + 1 else 0 := by
    intro r
    rw [← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ i ≤ r) = Finset.Iic r := by
      ext i
      simp
    rw [hflt, Finset.sum_const, Fin.card_Iic, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hinner, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [majorIndex_def, ← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def compatFinset {α : Type*} [LinearOrder α] {n : ℕ}
    (w : Fin n → α) (N : ℕ) : Finset (Fin n → Fin (N + 1)) :=
  let _ := Classical.decPred fun f : Fin n → Fin (N + 1) ↦
    Compatible w (fun i ↦ (f i : ℕ)) ∧ (∑ i : Fin n, (f i : ℕ)) = N
  Finset.univ.filter fun f ↦
    Compatible w (fun i ↦ (f i : ℕ)) ∧ (∑ i : Fin n, (f i : ℕ)) = N

private noncomputable def wtFinset (n N : ℕ) : Finset (Fin n → Fin (N + 1)) :=
  let _ := Classical.decPred fun d : Fin n → Fin (N + 1) ↦
    (∑ r : Fin n, ((r : ℕ) + 1) * (d r : ℕ)) = N
  Finset.univ.filter fun d ↦ (∑ r : Fin n, ((r : ℕ) + 1) * (d r : ℕ)) = N

private lemma mem_compatFinset_iff {α : Type*} [LinearOrder α] {n : ℕ} {w : Fin n → α}
    {N : ℕ} {f : Fin n → Fin (N + 1)} :
    f ∈ compatFinset w N ↔
      Compatible w (fun i ↦ (f i : ℕ)) ∧ (∑ i : Fin n, (f i : ℕ)) = N := by
  simp [compatFinset]

private lemma mem_wtFinset_iff {n N : ℕ} {d : Fin n → Fin (N + 1)} :
    d ∈ wtFinset n N ↔ (∑ r : Fin n, ((r : ℕ) + 1) * (d r : ℕ)) = N := by
  simp [wtFinset]

private lemma card_compatFinset_eq_zero_of_lt {α : Type*} [LinearOrder α] {n : ℕ}
    {w : Fin n → α} (hw : Function.Injective w) {N : ℕ} (hN : N < majorIndex w) :
    (compatFinset w N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hcomp, hsum⟩ := mem_compatFinset_iff.mp hf
  have heq := macMahonMap_macMahonInv hw hcomp
  have hsum2 := sum_macMahonMap w (macMahonInv w (fun i ↦ (f i : ℕ)))
  rw [heq, hsum] at hsum2
  omega

private lemma card_compatFinset_add {α : Type*} [LinearOrder α] {n : ℕ} {w : Fin n → α}
    (hw : Function.Injective w) (M : ℕ) :
    (compatFinset w (majorIndex w + M)).card = (wtFinset n M).card := by
  symm
  refine Finset.card_bij'
    (fun d hd i ↦ ⟨macMahonMap w (fun r ↦ (d r : ℕ)) i, ?_⟩)
    (fun f hf r ↦ ⟨macMahonInv w (fun i ↦ (f i : ℕ)) r, ?_⟩)
    ?_ ?_ ?_ ?_
  · have hd' := mem_wtFinset_iff.mp hd
    have hle : macMahonMap w (fun r ↦ (d r : ℕ)) i ≤
        ∑ j : Fin n, macMahonMap w (fun r ↦ (d r : ℕ)) j :=
      Finset.single_le_sum (f := fun j : Fin n ↦ macMahonMap w (fun r ↦ (d r : ℕ)) j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_macMahonMap, hd'] at hle
    omega
  · obtain ⟨hcomp, hsum⟩ := mem_compatFinset_iff.mp hf
    let g := macMahonInv w (fun i ↦ (f i : ℕ))
    have heq := macMahonMap_macMahonInv hw hcomp
    have hsum2 := sum_macMahonMap w g
    rw [heq, hsum] at hsum2
    have hle : ((r : ℕ) + 1) * g r ≤ ∑ s : Fin n, ((s : ℕ) + 1) * g s :=
      Finset.single_le_sum (f := fun s : Fin n ↦ ((s : ℕ) + 1) * g s)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hle' : g r ≤ ((r : ℕ) + 1) * g r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change g r < M + 1
    omega
  · intro d hd
    rw [mem_compatFinset_iff]
    exact ⟨compatible_macMahonMap hw _, by
      simpa [mem_wtFinset_iff.mp hd] using sum_macMahonMap w (fun r ↦ (d r : ℕ))⟩
  · intro f hf
    obtain ⟨hcomp, hsum⟩ := mem_compatFinset_iff.mp hf
    rw [mem_wtFinset_iff]
    have hsum2 := sum_macMahonMap w (macMahonInv w (fun i ↦ (f i : ℕ)))
    rw [macMahonMap_macMahonInv hw hcomp, hsum] at hsum2
    dsimp only
    omega
  · intro d _
    funext r
    ext
    exact congr_fun (macMahonInv_macMahonMap w (fun s ↦ (d s : ℕ))) r
  · intro f hf
    obtain ⟨hcomp, _⟩ := mem_compatFinset_iff.mp hf
    funext i
    ext
    exact congr_fun (macMahonMap_macMahonInv hw hcomp) i

private noncomputable def compatSeries {α : Type*} [LinearOrder α] {n : ℕ}
    (w : Fin n → α) : PowerSeries ℤ :=
  PowerSeries.mk fun N ↦ ((compatFinset w N).card : ℤ)

private noncomputable def wtSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun N ↦ ((wtFinset n N).card : ℤ)

private lemma compatSeries_eq_X_pow_mul_wtSeries {α : Type*} [LinearOrder α] {n : ℕ}
    {w : Fin n → α} (hw : Function.Injective w) :
    compatSeries w = PowerSeries.X ^ majorIndex w * wtSeries n := by
  ext N
  rw [compatSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [wtSeries, PowerSeries.coeff_mk]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left, card_compatFinset_add hw M]
  · push Not at hle
    rw [card_compatFinset_eq_zero_of_lt hw hle, Nat.cast_zero]

private lemma card_wtFinset_zero (N : ℕ) :
    (wtFinset 0 N).card = if N = 0 then 1 else 0 := by
  split_ifs with hN
  · subst hN
    have huniv : wtFinset 0 0 = Finset.univ := by
      ext d
      simp only [mem_wtFinset_iff, Finset.mem_univ, iff_true]
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_wtFinset_iff] at hd
    simp at hd
    exact hN hd.symm

private lemma card_wtFinset_succ (n N : ℕ) :
    (wtFinset (n + 1) N).card =
      (wtFinset n N).card + if n + 1 ≤ N then (wtFinset (n + 1) (N - (n + 1))).card else 0 := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := wtFinset (n + 1) N)
    (p := fun d : Fin (n + 1) → Fin (N + 1) ↦ (d (Fin.last n) : ℕ) = 0)]
  congr 1
  · refine Finset.card_bij' (fun d _ r ↦ d r.castSucc)
      (fun d' _ i ↦ Fin.lastCases ⟨0, Nat.succ_pos N⟩ d' i) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdw, hd0⟩ := Finset.mem_filter.mp hd
      rw [mem_wtFinset_iff] at hdw ⊢
      rw [Fin.sum_univ_castSucc, Fin.val_last, hd0, mul_zero, add_zero] at hdw
      exact hdw
    · intro d' hd'
      rw [Finset.mem_filter, mem_wtFinset_iff]
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_castSucc]
      simp [mem_wtFinset_iff.mp hd']
    · intro d hd
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
      · simp
      · ext; simp [(Finset.mem_filter.mp hd).2]
    · intro d' _; funext r; simp
  · have hmul_sub : ∀ m : ℕ, 1 ≤ m → (n + 1) * (m - 1) + (n + 1) = (n + 1) * m := by
      rintro (_ | m) hm
      · omega
      · simp only [Nat.add_sub_cancel]; ring
    split_ifs with hle
    · refine Finset.card_bij'
        (fun d hd i ↦
          if hi : i = Fin.last n then ⟨(d (Fin.last n) : ℕ) - 1, ?_⟩ else ⟨(d i : ℕ), ?_⟩)
        (fun d' hd' i ↦
          if hi : i = Fin.last n then ⟨(d' (Fin.last n) : ℕ) + 1, ?_⟩ else ⟨(d' i : ℕ), ?_⟩)
        ?_ ?_ ?_ ?_
      · obtain ⟨hdw, hdnz⟩ := Finset.mem_filter.mp hd
        rw [mem_wtFinset_iff, Fin.sum_univ_castSucc, Fin.val_last] at hdw
        have hterm := hmul_sub _ (Nat.pos_of_ne_zero hdnz)
        have hle1 : (d (Fin.last n) : ℕ) - 1 ≤ (n + 1) * ((d (Fin.last n) : ℕ) - 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
        omega
      · obtain ⟨hdw, hdnz⟩ := Finset.mem_filter.mp hd
        rw [mem_wtFinset_iff, Fin.sum_univ_castSucc, Fin.val_last] at hdw
        obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        have hle1 := Finset.single_le_sum
          (f := fun s : Fin n ↦ ((s.castSucc : ℕ) + 1) * (d s.castSucc : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        rw [Fin.val_castSucc] at hle1
        have hle2 : (d r.castSucc : ℕ) ≤ ((r : ℕ) + 1) * (d r.castSucc : ℕ) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
        have hle3 := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_of_ne_zero hdnz)
        omega
      · have hd'w := mem_wtFinset_iff.mp hd'
        have hle1 := Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ ((j : ℕ) + 1) * (d' j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last n))
        rw [Fin.val_last, hd'w] at hle1
        have hle2 : (d' (Fin.last n) : ℕ) ≤ (n + 1) * (d' (Fin.last n) : ℕ) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
        omega
      · have := (d' i).isLt; omega
      · intro d hd
        obtain ⟨hdw, hdnz⟩ := Finset.mem_filter.mp hd
        rw [mem_wtFinset_iff, Fin.sum_univ_castSucc, Fin.val_last] at hdw
        rw [mem_wtFinset_iff, Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.val_last]
        have hterm := hmul_sub _ (Nat.pos_of_ne_zero hdnz)
        omega
      · intro d' hd'
        rw [Finset.mem_filter, mem_wtFinset_iff]
        have hd'w := mem_wtFinset_iff.mp hd'
        rw [Fin.sum_univ_castSucc, Fin.val_last] at hd'w
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_ne_last, ↓reduceDIte, Fin.val_last]
        have hterm : (n + 1) * ((d' (Fin.last n) : ℕ) + 1) =
            (n + 1) * (d' (Fin.last n) : ℕ) + (n + 1) := by ring
        omega
      · intro d hd
        obtain ⟨_, hdnz⟩ := Finset.mem_filter.mp hd
        funext i; ext
        by_cases hi : i = Fin.last n
        · subst hi; simp only [↓reduceDIte]; omega
        · simp [hi]
      · intro d' _
        funext i; ext
        by_cases hi : i = Fin.last n
        · subst hi; simp
        · simp [hi]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      obtain ⟨hdw, hdnz⟩ := Finset.mem_filter.mp hd
      rw [mem_wtFinset_iff, Fin.sum_univ_castSucc, Fin.val_last] at hdw
      have hle3 := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_of_ne_zero hdnz)
      omega

private lemma one_sub_X_pow_mul_wtSeries_succ (n : ℕ) :
    (1 - PowerSeries.X ^ (n + 1)) * wtSeries (n + 1) = wtSeries n := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', wtSeries, wtSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, card_wtFinset_succ]
  split_ifs with hle <;> simp

private lemma polyQPochhammer_mul_wtSeries (n : ℕ) :
    (QAnalogue.polyQPochhammer ℤ n : PowerSeries ℤ) * wtSeries n = 1 := by
  induction n with
  | zero =>
    rw [QAnalogue.polyQPochhammer_zero, Polynomial.coe_one, one_mul]
    ext N
    rw [wtSeries, PowerSeries.coeff_mk, card_wtFinset_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
      ← QAnalogue.polyQPochhammer_def, ← pow_succ', Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
      one_sub_X_pow_mul_wtSeries_succ, ih]

private def unmergePair {j k : ℕ} (S : ShuffleMask j k) (f : Fin (j + k) → ℕ) :
    (Fin j → ℕ) × (Fin k → ℕ) :=
  (fun r ↦ f (S.1.orderEmbOfFin S.2 r),
   fun s ↦ f (S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) s))

private lemma compatible_unmergePair_left {α : Type*} [LinearOrder α] {j k : ℕ}
    {u : Fin j → α} {v : Fin k → α} {S : ShuffleMask j k} {f : Fin (j + k) → ℕ}
    (hf : Compatible (interleave u v S) f) :
    Compatible u (unmergePair S f).1 := by
  have heq : pairLex (unmergePair S f).1 u =
      pairLex f (interleave u v S) ∘ S.1.orderEmbOfFin S.2 := by
    funext r; simp [pairLex, unmergePair]
  rw [Compatible, heq]
  exact hf.comp (S.1.orderEmbOfFin S.2).strictMono

private lemma compatible_unmergePair_right {α : Type*} [LinearOrder α] {j k : ℕ}
    {u : Fin j → α} {v : Fin k → α} {S : ShuffleMask j k} {f : Fin (j + k) → ℕ}
    (hf : Compatible (interleave u v S) f) :
    Compatible v (unmergePair S f).2 := by
  have heq : pairLex (unmergePair S f).2 v =
      pairLex f (interleave u v S) ∘ S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S) := by
    funext s; simp [pairLex, unmergePair]
  rw [Compatible, heq]
  exact hf.comp (S.1ᶜ.orderEmbOfFin (card_compl_shuffleMask S)).strictMono

private lemma sum_unmergePair {j k : ℕ} (S : ShuffleMask j k) (f : Fin (j + k) → ℕ) :
    (∑ r : Fin j, (unmergePair S f).1 r) + (∑ s : Fin k, (unmergePair S f).2 s) =
      ∑ i : Fin (j + k), f i := by
  rw [← Finset.sum_add_sum_compl S.1,
    sum_subset_eq_sum_orderEmbOfFin S.1 S.2,
    sum_subset_eq_sum_orderEmbOfFin S.1ᶜ (card_compl_shuffleMask S)]
  rfl

private def lexSet {α : Type*} [LinearOrder α] {m : ℕ} {w : Fin m → α} {g : Fin m → ℕ}
    (hg : Compatible w g) : Finset (ℕᵒᵈ ×ₗ α) :=
  Finset.univ.map (OrderEmbedding.ofStrictMono (pairLex g w) hg).toEmbedding

private lemma card_lexSet {α : Type*} [LinearOrder α] {m : ℕ} {w : Fin m → α}
    {g : Fin m → ℕ} (hg : Compatible w g) : (lexSet hg).card = m := by
  simp [lexSet]

private lemma mem_lexSet_iff {α : Type*} [LinearOrder α] {m : ℕ} {w : Fin m → α}
    {g : Fin m → ℕ} (hg : Compatible w g) {x : ℕᵒᵈ ×ₗ α} :
    x ∈ lexSet hg ↔ ∃ r : Fin m, pairLex g w r = x := by
  simp only [lexSet, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  rfl

section MergeBijection

variable {α : Type*} [LinearOrder α] {j k : ℕ} {u : Fin j → α} {v : Fin k → α}

private lemma disjoint_lexSet (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) : Disjoint (lexSet hg) (lexSet hh) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨r, rfl⟩ := (mem_lexSet_iff hg).mp hxA
  obtain ⟨s, hs⟩ := (mem_lexSet_iff hh).mp hxB
  exact hdisj r s (congrArg (fun z ↦ (ofLex z).2) hs).symm

private def mergeUnion (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) : Finset (ℕᵒᵈ ×ₗ α) :=
  (lexSet hg).disjUnion (lexSet hh) (disjoint_lexSet hdisj hg hh)

private lemma card_mergeUnion (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) : (mergeUnion hdisj hg hh).card = j + k := by
  rw [mergeUnion, Finset.card_disjUnion, card_lexSet, card_lexSet]

private def mergeLeftIdx (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) (r : Fin j) : Fin (j + k) :=
  ((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh)).symm
    ⟨pairLex g u r, Finset.mem_disjUnion.mpr (Or.inl ((mem_lexSet_iff hg).mpr ⟨r, rfl⟩))⟩

private def mergeRightIdx (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) (s : Fin k) : Fin (j + k) :=
  ((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh)).symm
    ⟨pairLex h v s, Finset.mem_disjUnion.mpr (Or.inr ((mem_lexSet_iff hh).mpr ⟨s, rfl⟩))⟩

private lemma strictMono_mergeLeftIdx (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ}
    {h : Fin k → ℕ} (hg : Compatible u g) (hh : Compatible v h) :
    StrictMono (mergeLeftIdx hdisj hg hh) := fun _ _ hr ↦
  ((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh)).symm.strictMono
    (Subtype.mk_lt_mk.mpr (hg hr))

private lemma strictMono_mergeRightIdx (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ}
    {h : Fin k → ℕ} (hg : Compatible u g) (hh : Compatible v h) :
    StrictMono (mergeRightIdx hdisj hg hh) := fun _ _ hs ↦
  ((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh)).symm.strictMono
    (Subtype.mk_lt_mk.mpr (hh hs))

private def mergeMask (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) : ShuffleMask j k :=
  ⟨Finset.univ.map (OrderEmbedding.ofStrictMono (mergeLeftIdx hdisj hg hh)
    (strictMono_mergeLeftIdx hdisj hg hh)).toEmbedding, by simp⟩

private def mergeFun (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) (i : Fin (j + k)) : ℕ :=
  OrderDual.ofDual (ofLex ((mergeUnion hdisj hg hh).orderEmbOfFin
    (card_mergeUnion hdisj hg hh) i)).1

private lemma orderEmbOfFin_mergeMask_left (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ}
    {h : Fin k → ℕ} (hg : Compatible u g) (hh : Compatible v h) :
    (mergeMask hdisj hg hh).1.orderEmbOfFin (mergeMask hdisj hg hh).2 =
      OrderEmbedding.ofStrictMono (mergeLeftIdx hdisj hg hh)
        (strictMono_mergeLeftIdx hdisj hg hh) :=
  (Finset.orderEmbOfFin_unique' (mergeMask hdisj hg hh).2 fun _ ↦ by simp [mergeMask]).symm

private lemma mem_mergeMask_iff (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) (i : Fin (j + k)) :
    i ∈ (mergeMask hdisj hg hh).1 ↔
      (mergeUnion hdisj hg hh).orderEmbOfFin (card_mergeUnion hdisj hg hh) i ∈ lexSet hg := by
  simp only [mergeMask, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, OrderEmbedding.coe_ofStrictMono, mem_lexSet_iff]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    change pairLex g u r = (((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh))
      (mergeLeftIdx hdisj hg hh r) : ℕᵒᵈ ×ₗ α)
    rw [mergeLeftIdx, OrderIso.apply_symm_apply]
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [mergeLeftIdx]
    have hsub :
        (⟨pairLex g u r, Finset.mem_disjUnion.mpr (Or.inl ((mem_lexSet_iff hg).mpr ⟨r, rfl⟩))⟩ :
          ↥(mergeUnion hdisj hg hh)) =
        (mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh) i := by
      ext; exact hr
    rw [hsub, OrderIso.symm_apply_apply]

private lemma orderEmbOfFin_mergeMask_compl (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ}
    {h : Fin k → ℕ} (hg : Compatible u g) (hh : Compatible v h) :
    (mergeMask hdisj hg hh).1ᶜ.orderEmbOfFin (card_compl_shuffleMask (mergeMask hdisj hg hh)) =
      OrderEmbedding.ofStrictMono (mergeRightIdx hdisj hg hh)
        (strictMono_mergeRightIdx hdisj hg hh) := by
  symm
  refine Finset.orderEmbOfFin_unique' (card_compl_shuffleMask (mergeMask hdisj hg hh)) fun s ↦ ?_
  rw [Finset.mem_compl, mem_mergeMask_iff]
  change (((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh))
    (mergeRightIdx hdisj hg hh s) : ℕᵒᵈ ×ₗ α) ∉ lexSet hg
  rw [mergeRightIdx, OrderIso.apply_symm_apply]
  exact Finset.disjoint_right.mp (disjoint_lexSet hdisj hg hh) ((mem_lexSet_iff hh).mpr ⟨s, rfl⟩)

private lemma unmergePair_merge (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) :
    unmergePair (mergeMask hdisj hg hh) (mergeFun hdisj hg hh) = (g, h) := by
  ext r
  · simp only [unmergePair, orderEmbOfFin_mergeMask_left, OrderEmbedding.coe_ofStrictMono,
      mergeFun]
    change OrderDual.ofDual (ofLex
      ((((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh))
        (mergeLeftIdx hdisj hg hh r) : ℕᵒᵈ ×ₗ α))).1 = g r
    rw [mergeLeftIdx, OrderIso.apply_symm_apply]; rfl
  · simp only [unmergePair, orderEmbOfFin_mergeMask_compl, OrderEmbedding.coe_ofStrictMono,
      mergeFun]
    change OrderDual.ofDual (ofLex
      ((((mergeUnion hdisj hg hh).orderIsoOfFin (card_mergeUnion hdisj hg hh))
        (mergeRightIdx hdisj hg hh r) : ℕᵒᵈ ×ₗ α))).1 = h r
    rw [mergeRightIdx, OrderIso.apply_symm_apply]; rfl

private lemma compatible_merge (hdisj : ∀ r s, u r ≠ v s) {g : Fin j → ℕ} {h : Fin k → ℕ}
    (hg : Compatible u g) (hh : Compatible v h) :
    Compatible (interleave u v (mergeMask hdisj hg hh)) (mergeFun hdisj hg hh) := by
  let C := mergeUnion hdisj hg hh
  let hC := card_mergeUnion hdisj hg hh
  let w : Fin (j + k) → α := fun i ↦ (ofLex (C.orderEmbOfFin hC i)).2
  have hw : w = interleave u v (mergeMask hdisj hg hh) := by
    refine eq_interleave_of_subwords (mergeMask hdisj hg hh).2 (fun r ↦ ?_) (fun s ↦ ?_)
    · change (ofLex (C.orderEmbOfFin hC
        ((mergeMask hdisj hg hh).1.orderEmbOfFin (mergeMask hdisj hg hh).2 r))).2 = u r
      rw [orderEmbOfFin_mergeMask_left]
      change (ofLex ((C.orderIsoOfFin hC (mergeLeftIdx hdisj hg hh r) : ℕᵒᵈ ×ₗ α))).2 = u r
      rw [mergeLeftIdx, OrderIso.apply_symm_apply]; rfl
    · change (ofLex (C.orderEmbOfFin hC
        ((mergeMask hdisj hg hh).1ᶜ.orderEmbOfFin
          (card_compl_shuffleMask (mergeMask hdisj hg hh)) s))).2 = v s
      rw [orderEmbOfFin_mergeMask_compl]
      change (ofLex ((C.orderIsoOfFin hC (mergeRightIdx hdisj hg hh s) : ℕᵒᵈ ×ₗ α))).2 = v s
      rw [mergeRightIdx, OrderIso.apply_symm_apply]; rfl
  rw [← hw, Compatible]
  have hlex : pairLex (mergeFun hdisj hg hh) w = C.orderEmbOfFin hC := by
    funext i; simp [pairLex, mergeFun, w, C]
  rw [hlex]
  exact (C.orderEmbOfFin hC).strictMono

private lemma merge_unmergePair (hdisj : ∀ r s, u r ≠ v s) (S : ShuffleMask j k)
    {f : Fin (j + k) → ℕ} (hf : Compatible (interleave u v S) f) :
    mergeMask hdisj (compatible_unmergePair_left hf) (compatible_unmergePair_right hf) = S ∧
      mergeFun hdisj (compatible_unmergePair_left hf) (compatible_unmergePair_right hf) = f := by
  let hg := compatible_unmergePair_left hf
  let hh := compatible_unmergePair_right hf
  let C := mergeUnion hdisj hg hh
  let hC := card_mergeUnion hdisj hg hh
  have hmemA : ∀ {i : Fin (j + k)} (hi : i ∈ S.1),
      pairLex f (interleave u v S) i ∈ lexSet hg := by
    intro i hi
    rw [mem_lexSet_iff]
    let r := (S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩
    have hir : S.1.orderEmbOfFin S.2 r = i := by
      change (S.1.orderIsoOfFin S.2 r : Fin (j + k)) = i
      rw [OrderIso.apply_symm_apply]
    exact ⟨r, by rw [← hir]; simp [pairLex, unmergePair]⟩
  have hmemB : ∀ {i : Fin (j + k)} (hi : i ∉ S.1),
      pairLex f (interleave u v S) i ∈ lexSet hh := by
    intro i hi
    rw [mem_lexSet_iff]
    have hmem : i ∈ S.1ᶜ := Finset.mem_compl.mpr hi
    let hSc := card_compl_shuffleMask S
    let s := (S.1ᶜ.orderIsoOfFin hSc).symm ⟨i, hmem⟩
    have his : S.1ᶜ.orderEmbOfFin hSc s = i := by
      change (S.1ᶜ.orderIsoOfFin hSc s : Fin (j + k)) = i
      rw [OrderIso.apply_symm_apply]
    exact ⟨s, by rw [← his]; simp [pairLex, unmergePair]⟩
  have hmemC : ∀ i : Fin (j + k), pairLex f (interleave u v S) i ∈ C := by
    intro i
    change pairLex f (interleave u v S) i ∈ (lexSet hg).disjUnion (lexSet hh) _
    rw [Finset.mem_disjUnion]
    by_cases hi : i ∈ S.1
    · exact Or.inl (hmemA hi)
    · exact Or.inr (hmemB hi)
  have hemb : (C.orderEmbOfFin hC : Fin (j + k) → ℕᵒᵈ ×ₗ α) = pairLex f (interleave u v S) :=
    (Finset.orderEmbOfFin_unique hC hmemC hf).symm
  refine ⟨?_, ?_⟩
  · ext i
    rw [mem_mergeMask_iff]
    change C.orderEmbOfFin hC i ∈ lexSet hg ↔ i ∈ S.1
    rw [congr_fun hemb i]
    exact ⟨fun hxA ↦ by
      by_contra hi
      exact Finset.disjoint_left.mp (disjoint_lexSet hdisj hg hh) hxA (hmemB hi),
      fun hi ↦ hmemA hi⟩
  · funext i
    change OrderDual.ofDual (ofLex (C.orderEmbOfFin hC i)).1 = f i
    rw [congr_fun hemb i]; rfl

end MergeBijection

private lemma sum_compatSeries_interleave {α : Type*} [LinearOrder α] {j k : ℕ}
    {u : Fin j → α} {v : Fin k → α} (hdisj : ∀ r s, u r ≠ v s) :
    (∑ S : ShuffleMask j k, compatSeries (interleave u v S)) =
      compatSeries u * compatSeries v := by
  ext N
  rw [map_sum, PowerSeries.coeff_mul]
  simp only [compatSeries, PowerSeries.coeff_mk]
  norm_cast
  rw [← Finset.card_sigma]
  have hprod : (∑ p ∈ Finset.antidiagonal N,
      (compatFinset u p.1).card * (compatFinset v p.2).card) =
      ((Finset.antidiagonal N).sigma fun p ↦ compatFinset u p.1 ×ˢ compatFinset v p.2).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_product]
  rw [hprod]
  refine Finset.card_bij'
    (fun sf hsf ↦
      let p1 := ∑ r : Fin j, (unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).1 r
      let p2 := ∑ s : Fin k, (unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).2 s
      ⟨(p1, p2),
        (fun r ↦ ⟨(unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).1 r, ?_⟩,
         fun s ↦ ⟨(unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).2 s, ?_⟩)⟩)
    (fun pg hpg ↦
      have hgh1 : Compatible u (fun r ↦ (pg.2.1 r : ℕ)) :=
        (mem_compatFinset_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hpg).2).1).1
      have hgh2 : Compatible v (fun s ↦ (pg.2.2 s : ℕ)) :=
        (mem_compatFinset_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hpg).2).2).1
      ⟨mergeMask hdisj hgh1 hgh2,
       fun i ↦ ⟨mergeFun hdisj hgh1 hgh2 i, ?_⟩⟩)
    ?_ ?_ ?_ ?_
  · have hle := Finset.single_le_sum
      (f := fun r' : Fin j ↦ (unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).1 r')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  · have hle := Finset.single_le_sum
      (f := fun s' : Fin k ↦ (unmergePair sf.1 (fun i ↦ (sf.2 i : ℕ))).2 s')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    omega
  · obtain ⟨hanti, hprod_mem⟩ := Finset.mem_sigma.mp hpg
    obtain ⟨hg_mem, hh_mem⟩ := Finset.mem_product.mp hprod_mem
    obtain ⟨hgh1, hg_sum⟩ := mem_compatFinset_iff.mp hg_mem
    obtain ⟨hgh2, hh_sum⟩ := mem_compatFinset_iff.mp hh_mem
    have hanti' : pg.1.1 + pg.1.2 = N := Finset.mem_antidiagonal.mp hanti
    have hsum := sum_unmergePair (mergeMask hdisj hgh1 hgh2) (mergeFun hdisj hgh1 hgh2)
    rw [unmergePair_merge hdisj hgh1 hgh2] at hsum
    dsimp only at hsum
    rw [hg_sum, hh_sum, hanti'] at hsum
    have hle := Finset.single_le_sum (f := mergeFun hdisj hgh1 hgh2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro sf hsf
    obtain ⟨_, hf_mem⟩ := Finset.mem_sigma.mp hsf
    obtain ⟨hf_comp, hf_sum⟩ := mem_compatFinset_iff.mp hf_mem
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      mem_compatFinset_iff, mem_compatFinset_iff]
    refine ⟨?_, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
    · rw [sum_unmergePair, hf_sum]
    · exact compatible_unmergePair_left hf_comp
    · exact compatible_unmergePair_right hf_comp
  · intro pg hpg
    obtain ⟨hanti, hprod_mem⟩ := Finset.mem_sigma.mp hpg
    obtain ⟨hg_mem, hh_mem⟩ := Finset.mem_product.mp hprod_mem
    obtain ⟨hgh1, hg_sum⟩ := mem_compatFinset_iff.mp hg_mem
    obtain ⟨hgh2, hh_sum⟩ := mem_compatFinset_iff.mp hh_mem
    have hanti' : pg.1.1 + pg.1.2 = N := Finset.mem_antidiagonal.mp hanti
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, mem_compatFinset_iff.mpr ⟨compatible_merge hdisj hgh1 hgh2, ?_⟩⟩
    have hsum := sum_unmergePair (mergeMask hdisj hgh1 hgh2) (mergeFun hdisj hgh1 hgh2)
    rw [unmergePair_merge hdisj hgh1 hgh2] at hsum
    dsimp only at hsum ⊢
    rw [← hsum, hg_sum, hh_sum, hanti']
  · intro sf hsf
    obtain ⟨_, hf_mem⟩ := Finset.mem_sigma.mp hsf
    obtain ⟨hf_comp, _⟩ := mem_compatFinset_iff.mp hf_mem
    have hmu := merge_unmergePair hdisj sf.1 hf_comp
    rcases sf with ⟨S, f⟩
    refine Sigma.ext hmu.1 (heq_of_eq ?_)
    funext i
    ext
    exact congr_fun hmu.2 i
  · intro pg hpg
    obtain ⟨_, hprod_mem⟩ := Finset.mem_sigma.mp hpg
    obtain ⟨hg_mem, hh_mem⟩ := Finset.mem_product.mp hprod_mem
    obtain ⟨hgh1, hg_sum⟩ := mem_compatFinset_iff.mp hg_mem
    obtain ⟨hgh2, hh_sum⟩ := mem_compatFinset_iff.mp hh_mem
    have hun := unmergePair_merge hdisj hgh1 hgh2
    have h1 : (unmergePair (mergeMask hdisj hgh1 hgh2) (mergeFun hdisj hgh1 hgh2)).1 =
        fun r ↦ (pg.2.1 r : ℕ) := congrArg Prod.fst hun
    have h2 : (unmergePair (mergeMask hdisj hgh1 hgh2) (mergeFun hdisj hgh1 hgh2)).2 =
        fun s ↦ (pg.2.2 s : ℕ) := congrArg Prod.snd hun
    have h_ext : ∀ {p q : ℕ × ℕ}
        {fg1 : (Fin j → Fin (p.1 + 1)) × (Fin k → Fin (p.2 + 1))}
        {fg2 : (Fin j → Fin (q.1 + 1)) × (Fin k → Fin (q.2 + 1))},
        p = q → (∀ r, (fg1.1 r : ℕ) = (fg2.1 r : ℕ)) →
        (∀ s, (fg1.2 s : ℕ) = (fg2.2 s : ℕ)) →
        (⟨p, fg1⟩ : (x : ℕ × ℕ) × (Fin j → Fin (x.1 + 1)) × (Fin k → Fin (x.2 + 1))) =
          ⟨q, fg2⟩ := by
      rintro p q fg1 fg2 rfl hfg1 hfg2
      congr 1
      ext r
      · exact hfg1 r
      · exact hfg2 r
    refine h_ext (Prod.ext ?_ ?_) (fun r ↦ ?_) (fun s ↦ ?_)
    · dsimp only
      rw [h1, hg_sum]
    · dsimp only
      rw [h2, hh_sum]
    · exact congr_fun h1 r
    · exact congr_fun h2 s

private lemma polyQPochhammer_add_eq (j k : ℕ) :
    QAnalogue.polyQPochhammer ℤ (j + k) =
      QAnalogue.polyQBinom ℤ (j + k) k * QAnalogue.polyQPochhammer ℤ j *
        QAnalogue.polyQPochhammer ℤ k := by
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.polyQPochhammer_def,
    QAnalogue.polyQPochhammer_def, QAnalogue.polyQBinom_def,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    ← QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : ℤ[X]) (Nat.le_add_left k j),
    Nat.add_sub_cancel_right, pow_add]
  ring

private lemma sum_X_pow_majorIndex_interleave_int {α : Type*} [LinearOrder α] {j k : ℕ}
    {u : Fin j → α} {v : Fin k → α} (hu : Function.Injective u)
    (hv : Function.Injective v) (hdisj : ∀ r s, u r ≠ v s) :
    (∑ S : ShuffleMask j k, (Polynomial.X : ℤ[X]) ^ majorIndex (interleave u v S)) =
      (Polynomial.X : ℤ[X]) ^ (majorIndex u + majorIndex v) *
        QAnalogue.polyQBinom ℤ (j + k) k := by
  rw [← Polynomial.coe_inj (R := ℤ)]
  have hmerge := sum_compatSeries_interleave (u := u) (v := v) hdisj
  have hlhs : (∑ S : ShuffleMask j k, compatSeries (interleave u v S)) =
      (↑(∑ S : ShuffleMask j k, (Polynomial.X : ℤ[X]) ^ majorIndex (interleave u v S)) :
        PowerSeries ℤ) * wtSeries (j + k) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [compatSeries_eq_X_pow_mul_wtSeries (injective_interleave hu hv hdisj S),
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  have hrhs : compatSeries u * compatSeries v =
      PowerSeries.X ^ (majorIndex u + majorIndex v) * (wtSeries j * wtSeries k) := by
    rw [compatSeries_eq_X_pow_mul_wtSeries hu, compatSeries_eq_X_pow_mul_wtSeries hv, pow_add]
    ring
  rw [hlhs, hrhs] at hmerge
  have hmul := congrArg (· * (QAnalogue.polyQPochhammer ℤ (j + k) : PowerSeries ℤ)) hmerge
  have h1 : wtSeries (j + k) * (QAnalogue.polyQPochhammer ℤ (j + k) : PowerSeries ℤ) = 1 := by
    rw [mul_comm]
    exact polyQPochhammer_mul_wtSeries (j + k)
  have h2 : wtSeries j * (QAnalogue.polyQPochhammer ℤ j : PowerSeries ℤ) = 1 := by
    rw [mul_comm]
    exact polyQPochhammer_mul_wtSeries j
  have h3 : wtSeries k * (QAnalogue.polyQPochhammer ℤ k : PowerSeries ℤ) = 1 := by
    rw [mul_comm]
    exact polyQPochhammer_mul_wtSeries k
  rw [mul_assoc, h1, mul_one, polyQPochhammer_add_eq j k, Polynomial.coe_mul, Polynomial.coe_mul]
    at hmul
  calc
    (↑(∑ S : ShuffleMask j k, (Polynomial.X : ℤ[X]) ^ majorIndex (interleave u v S)) :
        PowerSeries ℤ) =
        PowerSeries.X ^ (majorIndex u + majorIndex v) * (wtSeries j * wtSeries k) *
          ((QAnalogue.polyQBinom ℤ (j + k) k : PowerSeries ℤ) *
            (QAnalogue.polyQPochhammer ℤ j : PowerSeries ℤ) *
            (QAnalogue.polyQPochhammer ℤ k : PowerSeries ℤ)) := hmul
    _ = PowerSeries.X ^ (majorIndex u + majorIndex v) *
          (QAnalogue.polyQBinom ℤ (j + k) k : PowerSeries ℤ) *
          (wtSeries j * (QAnalogue.polyQPochhammer ℤ j : PowerSeries ℤ)) *
          (wtSeries k * (QAnalogue.polyQPochhammer ℤ k : PowerSeries ℤ)) := by ring
    _ = PowerSeries.X ^ (majorIndex u + majorIndex v) *
          (QAnalogue.polyQBinom ℤ (j + k) k : PowerSeries ℤ) := by
        rw [h2, h3, mul_one, mul_one]
    _ = ↑((Polynomial.X : ℤ[X]) ^ (majorIndex u + majorIndex v) *
          QAnalogue.polyQBinom ℤ (j + k) k) := by
        rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- **Garsia–Gessel Shuffle Theorem**: summing $q^{\mathrm{maj}(\mathrm{interleave}\, u\, v\, S)}$
over all $(j, k)$-shuffle masks $S$ of alphabet-disjoint injective words $u : \mathrm{Fin}\, j \to
\alpha$ and $v : \mathrm{Fin}\, k \to \alpha$ yields
$q^{\mathrm{maj}(u) + \mathrm{maj}(v)} \binom{j + k}{k}_q$ in any commutative semiring. -/
theorem sum_pow_majorIndex_interleave {α : Type*} [LinearOrder α] {R : Type*} [CommSemiring R]
    {j k : ℕ} {u : Fin j → α} {v : Fin k → α} (hu : Function.Injective u)
    (hv : Function.Injective v) (hdisj : ∀ r s, u r ≠ v s) (q : R) :
    (∑ S : ShuffleMask j k, q ^ majorIndex (interleave u v S)) =
      q ^ (majorIndex u + majorIndex v) * QAnalogue.qBinom q (j + k) k := by
  have hnat : (∑ S : ShuffleMask j k, (Polynomial.X : Polynomial ℕ) ^
        majorIndex (interleave u v S)) =
      (Polynomial.X : Polynomial ℕ) ^ (majorIndex u + majorIndex v) *
        QAnalogue.polyQBinom ℕ (j + k) k := by
    refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      QAnalogue.map_polyQBinom]
    exact sum_X_pow_majorIndex_interleave_int hu hv hdisj
  let ψ : Polynomial ℕ →+* R := Polynomial.eval₂RingHom (Nat.castRingHom R) q
  have hψ := congrArg ψ hnat
  simp only [ψ, map_sum, map_pow, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hψ
  rw [hψ, QAnalogue.polyQBinom_def]
  congr 1
  simpa [ψ] using QAnalogue.map_qBinom ψ (Polynomial.X : Polynomial ℕ) (j + k) k

/-- **Garsia–Gessel Shuffle Theorem** on `shuffleFinset`: summing $q^{\mathrm{maj}(w)}$ over the
set of interleaved shuffles of alphabet-disjoint injective words $u : \mathrm{Fin}\, j \to \alpha$
and $v : \mathrm{Fin}\, k \to \alpha$ equals
$q^{\mathrm{maj}(u) + \mathrm{maj}(v)} \binom{j + k}{k}_q$. -/
theorem sum_pow_majorIndex_shuffleFinset {α : Type*} [LinearOrder α] {R : Type*} [CommSemiring R]
    {j k : ℕ} {u : Fin j → α} {v : Fin k → α} (hu : Function.Injective u)
    (hv : Function.Injective v) (hdisj : ∀ r s, u r ≠ v s) (q : R) :
    (∑ w ∈ shuffleFinset u v, q ^ majorIndex w) =
      q ^ (majorIndex u + majorIndex v) * QAnalogue.qBinom q (j + k) k := by
  let _ := Classical.decEq (Fin (j + k) → α)
  change (∑ w ∈ Finset.univ.image (interleave u v), q ^ majorIndex w) = _
  rw [Finset.sum_image (fun _ _ _ _ h ↦ interleave_injective_of_disjoint hdisj h)]
  exact sum_pow_majorIndex_interleave hu hv hdisj q

end GarsiaGessel

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete length-$3$ descent and major-index evaluations: `![2, 0, 1]` has descent set `{0}`
and major index `1`, while the strictly decreasing word `![2, 1, 0]` has descent set `{0, 1}` and
maximal major index `3 = Nat.choose 3 2`. -/
theorem majorIndex_fin3_witness :
    descentSet (![2, 0, 1] : Fin 3 → ℕ) = {0} ∧
      majorIndex (![2, 0, 1] : Fin 3 → ℕ) = 1 ∧
      descentSet (![2, 1, 0] : Fin 3 → ℕ) = {0, 1} ∧
      majorIndex (![2, 1, 0] : Fin 3 → ℕ) = 3 := by
  have hd1 : descentSet (![2, 0, 1] : Fin 3 → ℕ) = {0} := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [castSucc_mem_descentSet_iff]
      fin_cases j <;> decide
    · exact iff_of_false (last_notMem_descentSet _) (by decide)
  have hd2 : descentSet (![2, 1, 0] : Fin 3 → ℕ) = {0, 1} := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [castSucc_mem_descentSet_iff]
      fin_cases j <;> decide
    · exact iff_of_false (last_notMem_descentSet _) (by decide)
  refine ⟨hd1, ?_, hd2, ?_⟩
  · simp [majorIndex_def, hd1]
  · simp [majorIndex_def, hd2]

/-- Concrete Garsia–Gessel shuffle evaluation for $u = [2, 0] : \mathrm{Fin}\, 2 \to \mathbb{N}$
($\mathrm{maj}(u) = 1$) and $v = [1] : \mathrm{Fin}\, 1 \to \mathbb{N}$ ($\mathrm{maj}(v) = 0$):
their $\binom{3}{1} = 3$ shuffles $[2, 0, 1]$, $[2, 1, 0]$, and $[1, 2, 0]$ have major indices
$1, 3, 2$, summing to $q + q^2 + q^3 = q^1 \binom{3}{1}_q$. -/
theorem sum_pow_majorIndex_interleave_fin2_fin1_witness {R : Type*} [CommSemiring R] (q : R) :
    (∑ S : ShuffleMask 2 1,
        q ^ majorIndex (interleave (![2, 0] : Fin 2 → ℕ) (![1] : Fin 1 → ℕ) S)) =
      q + q ^ 2 + q ^ 3 := by
  have hu : Function.Injective (![2, 0] : Fin 2 → ℕ) := by decide
  have hv : Function.Injective (![1] : Fin 1 → ℕ) := by decide
  have hdisj : ∀ (r : Fin 2) (s : Fin 1), (![2, 0] : Fin 2 → ℕ) r ≠ (![1] : Fin 1 → ℕ) s := by
    decide
  have hmaj : majorIndex (![2, 0] : Fin 2 → ℕ) = 1 := by
    have hd : descentSet (![2, 0] : Fin 2 → ℕ) = {0} := by
      ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [castSucc_mem_descentSet_iff]
        fin_cases j
        decide
      · exact iff_of_false (last_notMem_descentSet _) (by decide)
    simp [majorIndex_def, hd]
  rw [sum_pow_majorIndex_interleave hu hv hdisj q, hmaj, majorIndex_one,
    QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
  ring

end ConcreteWitnesses

end FinWord
