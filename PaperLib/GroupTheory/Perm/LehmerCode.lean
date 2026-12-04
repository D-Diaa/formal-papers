module

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.Finset.Inversions

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Finset.Sort
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Remaining-Value Order Embeddings, Lehmer Codes, and Partial-Permutation Sign Factorization

This module develops combinatorial infrastructure on finite symmetric groups `Equiv.Perm (Fin k)`
and partial permutations `Fin m ↪ Fin k`:

1. **Remaining-value sets and sorted order-embeddings**: for
   $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ and $m \le k$, the remaining-value finset
   `Equiv.Perm.remainingVals` collects $\{\sigma(i) \mid m \le i\}$ of cardinality $k - m$, and its
   canonical increasing enumeration `Equiv.Perm.remainingVal : Fin (k - m) ↪o Fin k` satisfies the
   exact prefix-exceedance identity
   $|\{i < m \mid \beta_{\sigma,m,j} < \sigma(i)\}| + \beta_{\sigma,m,j} = m + j$.
2. **Lehmer code**: `Equiv.Perm.lehmerCode σ i` counts right inversions
   $|\{j \mid i < j \wedge \sigma(j) < \sigma(i)\}|$, equals the rank of $\sigma(i)$ inside
   `σ.remainingVals i.val`, is bounded by $k - i$, sums to `(Finset.univ.inversions σ).card`, and
   determines `Equiv.Perm.sign σ`.
3. **Partial permutations and residual permutation sign factorization**: working directly on
   canonical embeddings `π : Fin m ↪ Fin k`, we define the complement values
   `Function.Embedding.complementVals`, sorted enumeration `Function.Embedding.complementVal`,
   partial inversion count `Function.Embedding.partialInversionCount`, and partial sign
   `Function.Embedding.partialSign`. Decomposing $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ into
   its prefix restriction `Equiv.Perm.restrictPrefix` and residual permutation
   `Equiv.Perm.residualPerm` yields the canonical equivalence `Equiv.Perm.prefixResidualEquiv` and
   the exact sign factorization
   $\mathrm{sgn}(\sigma) = \mathrm{sgn}_{\mathrm{part}}(\sigma|_{<m}) \cdot
   \mathrm{sgn}(\sigma_{\ge m})$.

## Main declarations

- `Equiv.Perm.remainingVals`, `Equiv.Perm.card_remainingVals`, `Equiv.Perm.remainingVal`,
  `Equiv.Perm.card_filter_lt_of_gt_remainingVal`,
  `Equiv.Perm.card_filter_lt_of_gt_remainingVal_int`: remaining-value sets, sorted order-embeddings,
  and the exact prefix-exceedance counting identities in `ℕ` and `ℤ`.
- `Equiv.Perm.lehmerCode`, `Equiv.Perm.lehmerCode_lt`,
  `Equiv.Perm.lehmerCode_eq_card_lt_remainingVals`,
  `Equiv.Perm.sum_lehmerCode_eq_card_inversions`,
  `Equiv.Perm.sign_eq_neg_one_pow_sum_lehmerCode`, `Equiv.Perm.lehmerCode_one`: Lehmer code API,
  remaining-value rank identity, total inversion sum, and sign formula.
- `Function.Embedding.complementVals`, `Function.Embedding.card_complementVals`,
  `Function.Embedding.complementVal`, `Function.Embedding.partialInversionCount`,
  `Function.Embedding.partialSign`: complement-value sets, sorted enumerations, partial inversion
  counts, and partial signs on `Fin m ↪ Fin k`.
- `Equiv.Perm.restrictPrefix`, `Equiv.Perm.residualPerm`, `Equiv.Perm.extendPrefix`,
  `Equiv.Perm.prefixResidualEquiv`, `Equiv.Perm.card_inversions_eq_partial_add_residual`,
  `Equiv.Perm.sign_eq_partialSign_mul_sign_residualPerm`: prefix/residual bijection and exact
  inversion-count and sign factorization.
- `Equiv.Perm.lehmerCode_finRotate_three`, `Equiv.Perm.remainingVal_finRotate_three_one`,
  `Equiv.Perm.partialSign_finRotate_three_one`: concrete `[Nontrivial]` witnesses on `Fin 3`.
-/

@[expose] public section

section RemainingValsAndLehmerCode

namespace Equiv.Perm

variable {k : ℕ}

/-- The finset of remaining values $\{\sigma(i) \mid m \le i\}$ attained by a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ on indices at least $m$. -/
def remainingVals (σ : Perm (Fin k)) (m : ℕ) : Finset (Fin k) :=
  (Finset.univ.filter fun i : Fin k ↦ m ≤ i.val).image σ

theorem remainingVals_def (σ : Perm (Fin k)) (m : ℕ) :
    σ.remainingVals m = (Finset.univ.filter fun i : Fin k ↦ m ≤ i.val).image σ := rfl

@[simp, grind =]
theorem mem_remainingVals_iff (σ : Perm (Fin k)) (m : ℕ) (x : Fin k) :
    x ∈ σ.remainingVals m ↔ m ≤ (σ.symm x).val := by
  simp only [remainingVals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by simpa using hi, fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

theorem mem_remainingVals_iff_exists (σ : Perm (Fin k)) (m : ℕ) (x : Fin k) :
    x ∈ σ.remainingVals m ↔ ∃ i : Fin k, m ≤ i.val ∧ σ i = x := by
  simp [remainingVals]

theorem apply_mem_remainingVals_iff (σ : Perm (Fin k)) (m : ℕ) (i : Fin k) :
    σ i ∈ σ.remainingVals m ↔ m ≤ i.val := by simp

@[simp, grind =]
theorem remainingVals_zero (σ : Perm (Fin k)) : σ.remainingVals 0 = Finset.univ := by
  ext x; simp

@[simp, grind =]
theorem remainingVals_self (σ : Perm (Fin k)) : σ.remainingVals k = ∅ := by
  ext x; simp only [mem_remainingVals_iff, Finset.notMem_empty, iff_false, not_le]
  exact (σ.symm x).isLt

theorem remainingVals_eq_empty_of_le (σ : Perm (Fin k)) {m : ℕ} (hm : k ≤ m) :
    σ.remainingVals m = ∅ := by
  ext x; simp only [mem_remainingVals_iff, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le (σ.symm x).isLt hm

/-- For $m \le k$, the remaining-value finset `σ.remainingVals m` has cardinality $k - m$. -/
theorem card_remainingVals (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (σ.remainingVals m).card = k - m := by
  rw [remainingVals, Finset.card_image_of_injective _ σ.injective]
  have hsub := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i : Fin k ↦ i.val < m)
  have hlt : (Finset.univ.filter fun i : Fin k ↦ i.val < m).card = m := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]
  have hnot : (Finset.univ.filter fun i : Fin k ↦ ¬i.val < m) =
      Finset.univ.filter fun i : Fin k ↦ m ≤ i.val := by ext i; simp
  rw [hlt, hnot, Finset.card_univ, Fintype.card_fin] at hsub
  omega

/-- The canonical strictly increasing order-embedding `Fin (k - m) ↪o Fin k` enumerating
`σ.remainingVals m` for $m \le k$. -/
def remainingVal (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) : Fin (k - m) ↪o Fin k :=
  (σ.remainingVals m).orderEmbOfFin (σ.card_remainingVals hm)

theorem remainingVal_def (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    σ.remainingVal hm = (σ.remainingVals m).orderEmbOfFin (σ.card_remainingVals hm) := rfl

theorem remainingVal_mem (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) (j : Fin (k - m)) :
    σ.remainingVal hm j ∈ σ.remainingVals m :=
  Finset.orderEmbOfFin_mem (σ.remainingVals m) (σ.card_remainingVals hm) j

theorem remainingVal_strictMono (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    StrictMono (σ.remainingVal hm) := (σ.remainingVal hm).strictMono

theorem remainingVal_injective (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    Function.Injective (σ.remainingVal hm) := (σ.remainingVal hm).injective

@[simp, grind =]
theorem range_remainingVal (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    Set.range (σ.remainingVal hm) = (σ.remainingVals m : Set (Fin k)) :=
  Finset.range_orderEmbOfFin (σ.remainingVals m) (σ.card_remainingVals hm)

@[simp, grind =]
theorem image_remainingVal_univ (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    Finset.univ.image (σ.remainingVal hm) = σ.remainingVals m :=
  Finset.image_orderEmbOfFin_univ (σ.remainingVals m) (σ.card_remainingVals hm)

/-- Exactly `j.val` elements of `σ.remainingVals m` are strictly smaller than
`σ.remainingVal hm j`. -/
theorem card_filter_lt_remainingVal (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) (j : Fin (k - m)) :
    ((σ.remainingVals m).filter fun x ↦ x < σ.remainingVal hm j).card = j.val :=
  Finset.card_filter_lt_orderEmbOfFin (σ.remainingVals m) (σ.card_remainingVals hm) j

/-- Exact prefix-exceedance identity for $q = \sigma.\mathrm{remainingVal}\;hm\;j$: the number of
prefix indices $i < m$ with $q < \sigma(i)$, plus $q$, equals $m + j$. -/
theorem card_filter_lt_of_gt_remainingVal (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k)
    (j : Fin (k - m)) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ.remainingVal hm j < σ i).card +
        (σ.remainingVal hm j).val = m + j.val := by
  set q : Fin k := σ.remainingVal hm j
  have hqmem : m ≤ (σ.symm q).val := (mem_remainingVals_iff σ m q).mp (σ.remainingVal_mem hm j)
  have hqne : ∀ i : Fin k, i.val < m → σ i ≠ q := fun i hi heq ↦ by
    have : i = σ.symm q := by rw [← heq, Equiv.symm_apply_apply]
    omega
  have hsplit_m :
      (Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ i < q).card +
        (Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ q < σ i).card = m := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin k ↦ i.val < m) (fun i : Fin k ↦ σ i < q)
    have hleft : (Finset.univ.filter fun i : Fin k ↦ i.val < m).card = m := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]
    have h2 : (Finset.univ.filter fun i : Fin k ↦ i.val < m).filter (fun i ↦ ¬σ i < q) =
        Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ q < σ i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, lt_of_le_of_ne (not_lt.mp h) (hqne i hi).symm⟩,
        fun ⟨hi, h⟩ ↦ ⟨hi, not_lt.mpr h.le⟩⟩
    rw [Finset.filter_filter, h2, hleft] at hcard
    exact hcard
  have hsplit_q :
      (Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ i < q).card + j.val = q.val := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : Fin k ↦ x < q) (fun x : Fin k ↦ x ∈ σ.remainingVals m)
    have hqval : (Finset.univ.filter fun x : Fin k ↦ x < q).card = q.val := by
      rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
    have hrem : ((Finset.univ.filter fun x : Fin k ↦ x < q).filter
        (fun x ↦ x ∈ σ.remainingVals m)).card = j.val := by
      have heq : (Finset.univ.filter fun x : Fin k ↦ x < q).filter
          (fun x ↦ x ∈ σ.remainingVals m) = (σ.remainingVals m).filter fun x ↦ x < q := by
        ext x; simp [and_comm]
      rw [heq]; exact σ.card_filter_lt_remainingVal hm j
    have hpref : ((Finset.univ.filter fun x : Fin k ↦ x < q).filter
        (fun x ↦ x ∉ σ.remainingVals m)).card =
        (Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ i < q).card := by
      have himg : ((Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ i < q).image σ) =
          (Finset.univ.filter fun x : Fin k ↦ x < q).filter (fun x ↦ x ∉ σ.remainingVals m) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_remainingVals_iff, not_le]
        exact ⟨fun ⟨i, ⟨hi, hlt⟩, h⟩ ↦ h ▸ ⟨hlt, by simpa using hi⟩,
          fun ⟨hlt, hi⟩ ↦ ⟨σ.symm x, ⟨hi, by simpa using hlt⟩, σ.apply_symm_apply x⟩⟩
      rw [← himg, Finset.card_image_of_injective _ σ.injective]
    rw [hrem, hpref, hqval] at hcard; omega
  omega

/-- Integer-cast form of `Equiv.Perm.card_filter_lt_of_gt_remainingVal`. -/
theorem card_filter_lt_of_gt_remainingVal_int (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k)
    (j : Fin (k - m)) :
    ((Finset.univ.filter fun i : Fin k ↦ i.val < m ∧ σ.remainingVal hm j < σ i).card : ℤ) =
      (m : ℤ) + (j.val : ℤ) - ((σ.remainingVal hm j).val : ℤ) := by
  have h := σ.card_filter_lt_of_gt_remainingVal hm j
  omega

/-- The Lehmer code entry of $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ at $i \in \mathrm{Fin}\,k$,
counting right inversions $|\{j \in \mathrm{Fin}\,k \mid i < j \wedge \sigma(j) < \sigma(i)\}|$. -/
def lehmerCode (σ : Perm (Fin k)) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ i < j ∧ σ j < σ i).card

theorem lehmerCode_def (σ : Perm (Fin k)) (i : Fin k) :
    σ.lehmerCode i = (Finset.univ.filter fun j : Fin k ↦ i < j ∧ σ j < σ i).card := rfl

/-- Each Lehmer code entry `σ.lehmerCode i` is strictly less than $k - i$. -/
theorem lehmerCode_lt (σ : Perm (Fin k)) (i : Fin k) : σ.lehmerCode i < k - i.val := by
  have hsub : (Finset.univ.filter fun j : Fin k ↦ i < j ∧ σ j < σ i) ⊆
      Finset.univ.filter fun j : Fin k ↦ i.val + 1 ≤ j.val := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢
    omega
  have hle := Finset.card_le_card hsub
  have hcard : (Finset.univ.filter fun j : Fin k ↦ i.val + 1 ≤ j.val).card = k - (i.val + 1) := by
    have h := (1 : Perm (Fin k)).card_remainingVals (show i.val + 1 ≤ k by omega)
    simpa [remainingVals] using h
  rw [lehmerCode_def]; omega

/-- The Lehmer code entry `σ.lehmerCode i` equals the number of values in `σ.remainingVals i.val`
strictly smaller than `σ i`. -/
theorem lehmerCode_eq_card_lt_remainingVals (σ : Perm (Fin k)) (i : Fin k) :
    σ.lehmerCode i = ((σ.remainingVals i.val).filter fun x ↦ x < σ i).card := by
  rw [lehmerCode_def, ← Finset.card_image_of_injective _ σ.injective]
  congr 1; ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_remainingVals_iff]
  constructor
  · rintro ⟨j, ⟨hij, hlt⟩, rfl⟩; exact ⟨by simpa using hij.le, hlt⟩
  · rintro ⟨hle, hlt⟩
    refine ⟨σ.symm x, ⟨?_, by simpa using hlt⟩, σ.apply_symm_apply x⟩
    have hne : σ.symm x ≠ i := fun h ↦ by
      have : x = σ i := by rw [← h, σ.apply_symm_apply]
      exact (this ▸ hlt).false
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle fun h ↦ hne (Fin.ext h.symm))

/-- Summing the Lehmer code entries over all indices yields the total inversion count
`(Finset.univ.inversions σ).card`. -/
theorem sum_lehmerCode_eq_card_inversions (σ : Perm (Fin k)) :
    ∑ i : Fin k, σ.lehmerCode i = (Finset.univ.inversions σ).card := by
  rw [Finset.inversions_univ, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lehmerCode_def, Finset.card_filter]

/-- The sign of $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ equals
$(-1)^{\sum_i \mathrm{lehmerCode}(\sigma, i)}$. -/
theorem sign_eq_neg_one_pow_sum_lehmerCode (σ : Perm (Fin k)) :
    Perm.sign σ = (-1 : ℤˣ) ^ (∑ i : Fin k, σ.lehmerCode i) := by
  rw [sum_lehmerCode_eq_card_inversions, TauCeti.sign_eq_neg_one_pow_card_inversion]

/-- Every Lehmer code entry of the identity permutation is zero. -/
@[simp, grind =]
theorem lehmerCode_one (i : Fin k) : (1 : Perm (Fin k)).lehmerCode i = 0 := by
  rw [lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ h ↦ (lt_asymm h.1 h.2).elim

end Equiv.Perm

end RemainingValsAndLehmerCode

section PartialPermutations

namespace Function.Embedding

variable {k m : ℕ}

/-- The complement-value finset `Finset.univ \ Finset.univ.image π` of a partial permutation
`π : Fin m ↪ Fin k`. -/
def complementVals (π : Fin m ↪ Fin k) : Finset (Fin k) :=
  Finset.univ \ Finset.univ.image π

theorem complementVals_def (π : Fin m ↪ Fin k) :
    π.complementVals = Finset.univ \ Finset.univ.image π := rfl

@[simp, grind =]
theorem mem_complementVals_iff (π : Fin m ↪ Fin k) (x : Fin k) :
    x ∈ π.complementVals ↔ ∀ i : Fin m, π i ≠ x := by simp [complementVals]

/-- The complement-value finset of `π : Fin m ↪ Fin k` has cardinality $k - m$. -/
theorem card_complementVals (π : Fin m ↪ Fin k) : π.complementVals.card = k - m := by
  rw [complementVals, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Finset.card_image_of_injective _ π.injective, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- The canonical strictly increasing order-embedding `Fin (k - m) ↪o Fin k` enumerating
`π.complementVals`. -/
def complementVal (π : Fin m ↪ Fin k) : Fin (k - m) ↪o Fin k :=
  π.complementVals.orderEmbOfFin π.card_complementVals

theorem complementVal_def (π : Fin m ↪ Fin k) :
    π.complementVal = π.complementVals.orderEmbOfFin π.card_complementVals := rfl

theorem complementVal_mem (π : Fin m ↪ Fin k) (j : Fin (k - m)) :
    π.complementVal j ∈ π.complementVals :=
  Finset.orderEmbOfFin_mem π.complementVals π.card_complementVals j

theorem complementVal_strictMono (π : Fin m ↪ Fin k) : StrictMono π.complementVal :=
  π.complementVal.strictMono

theorem complementVal_injective (π : Fin m ↪ Fin k) : Function.Injective π.complementVal :=
  π.complementVal.injective

@[simp, grind =]
theorem range_complementVal (π : Fin m ↪ Fin k) :
    Set.range π.complementVal = (π.complementVals : Set (Fin k)) :=
  Finset.range_orderEmbOfFin π.complementVals π.card_complementVals

@[simp, grind =]
theorem image_complementVal_univ (π : Fin m ↪ Fin k) :
    Finset.univ.image π.complementVal = π.complementVals :=
  Finset.image_orderEmbOfFin_univ π.complementVals π.card_complementVals

/-- The partial inversion count of a partial permutation `π : Fin m ↪ Fin k`: the number of
internal inversions `(i, j)` with $i < j$ and $\pi(j) < \pi(i)$, plus the number of cross
inversions `(i, q)` with $q \in \pi.\mathrm{complementVals}$ and $q < \pi(i)$. -/
def partialInversionCount (π : Fin m ↪ Fin k) : ℕ :=
  (Finset.univ.inversions π).card +
    (Finset.univ.filter fun p : Fin m × Fin k ↦ p.2 ∈ π.complementVals ∧ p.2 < π p.1).card

theorem partialInversionCount_def (π : Fin m ↪ Fin k) :
    π.partialInversionCount = (Finset.univ.inversions π).card +
      (Finset.univ.filter fun p : Fin m × Fin k ↦ p.2 ∈ π.complementVals ∧ p.2 < π p.1).card :=
  rfl

/-- The partial sign `(-1 : ℤˣ) ^ π.partialInversionCount` of a partial permutation
`π : Fin m ↪ Fin k`. -/
def partialSign (π : Fin m ↪ Fin k) : ℤˣ := (-1 : ℤˣ) ^ π.partialInversionCount

theorem partialSign_def (π : Fin m ↪ Fin k) :
    π.partialSign = (-1 : ℤˣ) ^ π.partialInversionCount := rfl

end Function.Embedding

end PartialPermutations

section PrefixResidualFactorization

namespace Equiv.Perm

variable {k : ℕ}

/-- Restricting a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ to its first $m$ indices
along $hm : m \le k$, viewed as a partial permutation `Fin m ↪ Fin k`. -/
def restrictPrefix (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) : Fin m ↪ Fin k :=
  (Fin.castLEEmb hm).trans σ.toEmbedding

theorem restrictPrefix_def (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    σ.restrictPrefix hm = (Fin.castLEEmb hm).trans σ.toEmbedding := rfl

@[simp, grind =]
theorem restrictPrefix_apply (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) (i : Fin m) :
    σ.restrictPrefix hm i = σ (Fin.castLE hm i) := rfl

@[simp, grind =]
theorem complementVals_restrictPrefix (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (σ.restrictPrefix hm).complementVals = σ.remainingVals m := by
  ext x
  simp only [Function.Embedding.mem_complementVals_iff, restrictPrefix_apply,
    mem_remainingVals_iff]
  constructor
  · intro hx
    by_contra hlt
    exact hx ⟨(σ.symm x).val, Nat.lt_of_not_ge hlt⟩ (by simp)
  · intro hx i hi
    have hval : i.val = (σ.symm x).val := by
      simpa using congrArg Fin.val (show Fin.castLE hm i = σ.symm x by
        rw [← hi, Equiv.symm_apply_apply])
    omega

@[simp, grind =]
theorem complementVal_restrictPrefix (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (σ.restrictPrefix hm).complementVal = σ.remainingVal hm := by
  have h := σ.complementVals_restrictPrefix hm
  ext j
  simp only [Function.Embedding.complementVal_def, remainingVal_def, Finset.orderEmbOfFin_apply, h]

/-- The residual permutation $\sigma_{\ge m} \in \mathrm{Perm}(\mathrm{Fin}\,(k - m))$ induced by
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ on `σ.remainingVals m`, uniquely characterized by
`σ.remainingVal hm (σ.residualPerm hm j) = σ ⟨m + j.val, _⟩`. -/
def residualPerm (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) : Perm (Fin (k - m)) where
  toFun j :=
    ((σ.remainingVals m).orderIsoOfFin (σ.card_remainingVals hm)).symm
      ⟨σ ⟨m + j.val, by omega⟩, (apply_mem_remainingVals_iff σ m _).mpr (Nat.le_add_right m j.val)⟩
  invFun r :=
    ⟨(σ.symm (σ.remainingVal hm r)).val - m, by
      have := (σ.symm (σ.remainingVal hm r)).isLt
      have := (mem_remainingVals_iff σ m _).mp (σ.remainingVal_mem hm r)
      omega⟩
  left_inv j := by
    apply Fin.ext
    set e := (σ.remainingVals m).orderIsoOfFin (σ.card_remainingVals hm)
    have hval : σ.remainingVal hm (e.symm
        ⟨σ ⟨m + j.val, by omega⟩,
          (apply_mem_remainingVals_iff σ m _).mpr (Nat.le_add_right m j.val)⟩) =
        σ ⟨m + j.val, by omega⟩ := by
      rw [remainingVal_def, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    change (σ.symm (σ.remainingVal hm (e.symm _))).val - m = j.val
    rw [hval, Equiv.symm_apply_apply]; simp
  right_inv r := by
    set e := (σ.remainingVals m).orderIsoOfFin (σ.card_remainingVals hm)
    have hge : m ≤ (σ.symm (σ.remainingVal hm r)).val :=
      (mem_remainingVals_iff σ m _).mp (σ.remainingVal_mem hm r)
    have hfin : (⟨m + ((σ.symm (σ.remainingVal hm r)).val - m), by
        have := (σ.symm (σ.remainingVal hm r)).isLt; omega⟩ : Fin k) =
        σ.symm (σ.remainingVal hm r) := Fin.ext (by dsimp; omega)
    have hsub : (⟨σ ⟨m + ((σ.symm (σ.remainingVal hm r)).val - m), by
        have := (σ.symm (σ.remainingVal hm r)).isLt; omega⟩,
        (apply_mem_remainingVals_iff σ m _).mpr (Nat.le_add_right m _)⟩ :
        σ.remainingVals m) = e r := by
      apply Subtype.ext; dsimp only
      rw [hfin, σ.apply_symm_apply, Finset.coe_orderIsoOfFin_apply]; rfl
    change e.symm _ = r
    rw [hsub, e.symm_apply_apply]

@[simp, grind =]
theorem remainingVal_residualPerm (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) (j : Fin (k - m)) :
    σ.remainingVal hm (σ.residualPerm hm j) = σ ⟨m + j.val, by omega⟩ := by
  set e := (σ.remainingVals m).orderIsoOfFin (σ.card_remainingVals hm)
  rw [remainingVal_def, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (e.apply_symm_apply _)

theorem residualPerm_apply_eq_iff (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) (j r : Fin (k - m)) :
    σ.residualPerm hm j = r ↔ σ ⟨m + j.val, by omega⟩ = σ.remainingVal hm r :=
  ⟨fun h ↦ h ▸ (σ.remainingVal_residualPerm hm j).symm,
    fun h ↦ (σ.remainingVal_injective hm) (by rw [σ.remainingVal_residualPerm hm j, h])⟩

/-- Extending a partial permutation `π : Fin m ↪ Fin k` by a residual permutation
`τ : Perm (Fin (k - m))` on the sorted complement values `π.complementVal` yields a permutation
in `Perm (Fin k)`. -/
noncomputable def extendPrefix {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) : Perm (Fin k) :=
  Equiv.ofBijective
    (fun i : Fin k ↦
      if hi : i.val < m then π ⟨i.val, hi⟩
      else π.complementVal (τ ⟨i.val - m, by omega⟩))
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [dite_eq_left hi, dite_eq_left hj] at hij
        exact Fin.ext (show (⟨i.val, hi⟩ : Fin m).val = (⟨j.val, hj⟩ : Fin m).val from
          congrArg Fin.val (π.injective hij))
      · simp only [dite_eq_left hi, dite_eq_right hj] at hij
        exact ((Function.Embedding.mem_complementVals_iff π _).mp
          (hij ▸ π.complementVal_mem _) ⟨i.val, hi⟩ rfl).elim
      · simp only [dite_eq_right hi, dite_eq_left hj] at hij
        exact ((Function.Embedding.mem_complementVals_iff π _).mp
          (hij.symm ▸ π.complementVal_mem _) ⟨j.val, hj⟩ rfl).elim
      · simp only [dite_eq_right hi, dite_eq_right hj] at hij
        have hval : (⟨i.val - m, by omega⟩ : Fin (k - m)).val =
            (⟨j.val - m, by omega⟩ : Fin (k - m)).val :=
          congrArg Fin.val (τ.injective (π.complementVal_injective hij))
        dsimp only at hval; exact Fin.ext (by omega))

theorem extendPrefix_apply_lt {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) (i : Fin k) (hi : i.val < m) :
    extendPrefix hm π τ i = π ⟨i.val, hi⟩ := by
  change (if h : i.val < m then π ⟨i.val, h⟩
    else π.complementVal (τ ⟨i.val - m, by omega⟩)) = π ⟨i.val, hi⟩
  rw [dite_eq_left hi]

theorem extendPrefix_apply_ge {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) (i : Fin k) (hi : m ≤ i.val) :
    extendPrefix hm π τ i = π.complementVal (τ ⟨i.val - m, by omega⟩) := by
  have hnot : ¬ i.val < m := Nat.not_lt.mpr hi
  change (if h : i.val < m then π ⟨i.val, h⟩
    else π.complementVal (τ ⟨i.val - m, by omega⟩)) = _
  rw [dite_eq_right hnot]

@[simp, grind =]
theorem restrictPrefix_extendPrefix {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) :
    (extendPrefix hm π τ).restrictPrefix hm = π := by
  ext i
  rw [restrictPrefix_apply, extendPrefix_apply_lt hm π τ (Fin.castLE hm i) i.isLt]
  rfl

@[simp, grind =]
theorem residualPerm_extendPrefix {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) :
    (extendPrefix hm π τ).residualPerm hm = τ := by
  ext j
  have hrem := (extendPrefix hm π τ).remainingVal_residualPerm hm j
  rw [← complementVal_restrictPrefix _ hm, restrictPrefix_extendPrefix] at hrem
  have hcomb : extendPrefix hm π τ ⟨m + j.val, by omega⟩ = π.complementVal (τ j) := by
    rw [extendPrefix_apply_ge hm π τ ⟨m + j.val, by omega⟩ (Nat.le_add_right m j.val)]
    congr 2; exact Fin.ext (by dsimp; omega)
  exact congrArg Fin.val (π.complementVal_injective (hrem.trans hcomb))

/-- Canonical bijection decomposing $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ into its prefix
embedding `σ.restrictPrefix hm : Fin m ↪ Fin k` and its residual permutation
`σ.residualPerm hm : Perm (Fin (k - m))`. -/
noncomputable def prefixResidualEquiv {k m : ℕ} (hm : m ≤ k) :
    Perm (Fin k) ≃ (Fin m ↪ Fin k) × Perm (Fin (k - m)) where
  toFun σ := (σ.restrictPrefix hm, σ.residualPerm hm)
  invFun p := extendPrefix hm p.1 p.2
  left_inv σ := by
    ext i
    by_cases hi : i.val < m
    · rw [extendPrefix_apply_lt hm _ _ i hi, restrictPrefix_apply]; rfl
    · have hge : m ≤ i.val := Nat.le_of_not_lt hi
      rw [extendPrefix_apply_ge hm _ _ i hge, complementVal_restrictPrefix,
        remainingVal_residualPerm]
      rw [show (⟨m + (i.val - m), by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
  right_inv := fun ⟨π, τ⟩ ↦
    Prod.ext (restrictPrefix_extendPrefix hm π τ) (residualPerm_extendPrefix hm π τ)

@[simp, grind =]
theorem prefixResidualEquiv_apply {k m : ℕ} (hm : m ≤ k) (σ : Perm (Fin k)) :
    prefixResidualEquiv hm σ = (σ.restrictPrefix hm, σ.residualPerm hm) := rfl

@[simp, grind =]
theorem prefixResidualEquiv_symm_apply {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) :
    (prefixResidualEquiv hm).symm (π, τ) = extendPrefix hm π τ := rfl

theorem prefixResidualEquiv_symm_apply_lt {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) (i : Fin k) (hi : i.val < m) :
    (prefixResidualEquiv hm).symm (π, τ) i = π ⟨i.val, hi⟩ :=
  extendPrefix_apply_lt hm π τ i hi

theorem prefixResidualEquiv_symm_apply_ge {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) (i : Fin k) (hi : m ≤ i.val) :
    (prefixResidualEquiv hm).symm (π, τ) i = π.complementVal (τ ⟨i.val - m, by omega⟩) :=
  extendPrefix_apply_ge hm π τ i hi

@[grind =]
theorem restrictPrefix_prefixResidualEquiv_symm {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) :
    ((prefixResidualEquiv hm).symm (π, τ)).restrictPrefix hm = π :=
  restrictPrefix_extendPrefix hm π τ

@[grind =]
theorem residualPerm_prefixResidualEquiv_symm {k m : ℕ} (hm : m ≤ k)
    (π : Fin m ↪ Fin k) (τ : Perm (Fin (k - m))) :
    ((prefixResidualEquiv hm).symm (π, τ)).residualPerm hm = τ :=
  residualPerm_extendPrefix hm π τ

/-- The partial inversion count of `σ.restrictPrefix hm` equals the sum of the first $m$ Lehmer
code entries of $\sigma$. -/
theorem partialInversionCount_restrictPrefix (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (σ.restrictPrefix hm).partialInversionCount =
      ∑ i : Fin m, σ.lehmerCode (Fin.castLE hm i) := by
  rw [Function.Embedding.partialInversionCount_def, Finset.inversions_univ, Finset.card_filter,
    Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lehmerCode_def, Finset.card_filter]
  have hsplit :
      (∑ j : Fin k, if Fin.castLE hm i < j ∧ σ j < σ (Fin.castLE hm i) then 1 else 0) =
        (∑ j : Fin k, if j.val < m ∧ Fin.castLE hm i < j ∧ σ j < σ (Fin.castLE hm i)
          then 1 else 0) +
        (∑ j : Fin k, if m ≤ j.val ∧ Fin.castLE hm i < j ∧ σ j < σ (Fin.castLE hm i)
          then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m
    · have : ¬ m ≤ j.val := by omega
      simp [hj, this]
    · have : m ≤ j.val := by omega
      simp [hj, this]
  rw [hsplit]
  congr 1
  · have hleft :
        (∑ j : Fin k, if j.val < m ∧ Fin.castLE hm i < j ∧ σ j < σ (Fin.castLE hm i)
          then 1 else 0) =
        ∑ j ∈ Finset.univ.filter fun j : Fin k ↦ j.val < m,
          if Fin.castLE hm i < j ∧ σ j < σ (Fin.castLE hm i) then 1 else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val < m <;> simp [hj]
    rw [hleft]
    refine Finset.sum_bij (fun (j : Fin m) _ ↦ Fin.castLE hm j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ by simp only [restrictPrefix_apply, Fin.castLE_lt_castLE_iff]; rfl)
  · symm
    rw [← Equiv.sum_comp σ (fun q : Fin k ↦
      if q ∈ (σ.restrictPrefix hm).complementVals ∧ q < σ.restrictPrefix hm i then 1 else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [complementVals_restrictPrefix, apply_mem_remainingVals_iff, restrictPrefix_apply]
    by_cases hmj : m ≤ j.val
    · have hij : Fin.castLE hm i < j := Fin.lt_def.mpr (lt_of_lt_of_le i.isLt hmj)
      simp [hmj, hij]
    · simp [hmj]

/-- Exact inversion-count decomposition: the total inversions of
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$ split as the partial inversion count of its length-$m$
prefix plus the inversion count of its residual permutation on `Fin (k - m)`. -/
theorem card_inversions_eq_partial_add_residual (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (Finset.univ.inversions σ).card =
      (σ.restrictPrefix hm).partialInversionCount +
        (Finset.univ.inversions (σ.residualPerm hm)).card := by
  rw [← sum_lehmerCode_eq_card_inversions, partialInversionCount_restrictPrefix σ hm]
  have hpart :
      (∑ i : Fin k, σ.lehmerCode i) =
        (∑ i : Fin m, σ.lehmerCode (Fin.castLE hm i)) +
          ∑ a : Fin (k - m), σ.lehmerCode ⟨m + a.val, by omega⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun i ↦ i.val < m)]
    congr 1
    · exact (Finset.sum_bij (fun (i : Fin m) _ ↦ Fin.castLE hm i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
        (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · exact (Finset.sum_bij (fun (a : Fin (k - m)) _ ↦ (⟨m + a.val, by omega⟩ : Fin k))
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ ⟨⟨i.val - m, by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
        (fun _ _ ↦ rfl)).symm
  rw [hpart]; congr 1
  rw [← sum_lehmerCode_eq_card_inversions]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lehmerCode_def, lehmerCode_def]
  refine Finset.card_bij (fun b hb ↦ (⟨b.val - m, by
    have := b.isLt; have : m + a.val < b.val := (Finset.mem_filter.mp hb).2.1; omega⟩ :
    Fin (k - m))) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hb ⊢
    refine ⟨by omega, (σ.remainingVal hm).lt_iff_lt.mp ?_⟩
    rw [σ.remainingVal_residualPerm hm, σ.remainingVal_residualPerm hm,
      show (⟨m + (b.val - m), by omega⟩ : Fin k) = b from Fin.ext (by dsimp; omega)]
    exact hb.2
  · intro b₁ hb₁ b₂ hb₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hb₁ hb₂
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨m + c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (by have := Fin.lt_def.mp hc.1; dsimp; omega), ?_⟩,
      Fin.ext (by dsimp; omega)⟩
    rw [← σ.remainingVal_residualPerm hm c, ← σ.remainingVal_residualPerm hm a]
    exact (σ.remainingVal hm).lt_iff_lt.mpr hc.2

/-- **Partial-permutation sign factorization**: for any $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,k)$
and $m \le k$, the sign of $\sigma$ factors as the partial sign of its length-$m$ prefix times the
sign of its residual permutation on `Fin (k - m)`. -/
theorem sign_eq_partialSign_mul_sign_residualPerm (σ : Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    Perm.sign σ = (σ.restrictPrefix hm).partialSign * Perm.sign (σ.residualPerm hm) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, TauCeti.sign_eq_neg_one_pow_card_inversion,
    Function.Embedding.partialSign_def, σ.card_inversions_eq_partial_add_residual hm, pow_add]

end Equiv.Perm

end PrefixResidualFactorization

section Witnesses

namespace Equiv.Perm

/-- Concrete `[Nontrivial]` Lehmer code witness on `Fin 3`: `finRotate 3` has Lehmer code
`(1, 1, 0)`. -/
theorem lehmerCode_finRotate_three :
    (finRotate 3).lehmerCode 0 = 1 ∧
      (finRotate 3).lehmerCode 1 = 1 ∧
      (finRotate 3).lehmerCode 2 = 0 := by decide

/-- Concrete `[Nontrivial]` remaining-value enumeration witness on `Fin 3`: after the first entry
`finRotate 3 0 = 1`, the sorted remaining values are `0` and `2`. -/
theorem remainingVal_finRotate_three_one :
    (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 0 = 0 ∧
      (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 1 = 2 := by
  have hmem : (finRotate 3).remainingVals 1 = {0, 2} := by decide
  have h0 : (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 0 <
      (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 1 :=
    (finRotate 3).remainingVal_strictMono (show 1 ≤ 3 by omega) (by decide)
  have hm0 : (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 0 ∈ ({0, 2} : Finset (Fin 3)) :=
    hmem ▸ (finRotate 3).remainingVal_mem (show 1 ≤ 3 by omega) 0
  have hm1 : (finRotate 3).remainingVal (show 1 ≤ 3 by omega) 1 ∈ ({0, 2} : Finset (Fin 3)) :=
    hmem ▸ (finRotate 3).remainingVal_mem (show 1 ≤ 3 by omega) 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0' | h0' <;> rcases hm1 with h1' | h1'
  · rw [h0', h1'] at h0; exact absurd h0 (lt_irrefl _)
  · exact ⟨h0', h1'⟩
  · rw [h0', h1'] at h0; exact absurd h0 (by decide)
  · rw [h0', h1'] at h0; exact absurd h0 (lt_irrefl _)

/-- Concrete `[Nontrivial]` partial-sign and sign-factorization witness on `Fin 3`: for
`finRotate 3` at prefix length $m = 1$, both the partial sign and the residual permutation sign
equal $-1$, multiplying to `Perm.sign (finRotate 3) = 1`. -/
theorem partialSign_finRotate_three_one :
    ((finRotate 3).restrictPrefix (show 1 ≤ 3 by omega)).partialSign = -1 ∧
      Perm.sign ((finRotate 3).residualPerm (show 1 ≤ 3 by omega)) = -1 ∧
      Perm.sign (finRotate 3) =
        ((finRotate 3).restrictPrefix (show 1 ≤ 3 by omega)).partialSign *
          Perm.sign ((finRotate 3).residualPerm (show 1 ≤ 3 by omega)) := by
  have hm : 1 ≤ 3 := by omega
  have hpart : ((finRotate 3).restrictPrefix hm).partialInversionCount = 1 := by
    rw [partialInversionCount_restrictPrefix (finRotate 3) hm, Fin.sum_univ_one]
    exact lehmerCode_finRotate_three.1
  have hpsign : ((finRotate 3).restrictPrefix hm).partialSign = -1 := by
    rw [Function.Embedding.partialSign_def, hpart, pow_one]
  have hfac := (finRotate 3).sign_eq_partialSign_mul_sign_residualPerm hm
  have hsign : Perm.sign (finRotate 3) = 1 := by rw [sign_finRotate]; decide
  have hres : Perm.sign ((finRotate 3).residualPerm hm) = -1 := by
    rw [hsign, hpsign] at hfac
    simpa [← mul_assoc] using (congrArg ((-1 : ℤˣ) * ·) hfac).symm
  exact ⟨hpsign, hres, hfac⟩

end Equiv.Perm

end Witnesses
