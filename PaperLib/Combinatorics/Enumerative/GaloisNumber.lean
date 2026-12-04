module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Fintype.Fin

/-!
# Subset Cross-Inversions, $q$-Binomial Specializations, and Galois Numbers

This module develops the subset cross-inversion combinatorial model of Gaussian $q$-binomial
coefficients (`QAnalogue.qBinom`), root-of-unity and derivative specializations of universal
$q$-binomial polynomials (`QAnalogue.polyQBinom`), and the theory of Galois numbers
$G_n(q) = \sum_{k = 0}^n \binom{n}{k}_q$ together with the Goldman--Rota two-term recurrence.

For a subset $S \subseteq \{0, \dots, n - 1\}$ (`Finset (Fin n)`), `Finset.subsetInvCount S`
counts ordered cross-inversion pairs $(s, t) \in S \times S^{\mathrm{c}}$ with $t < s$, matching
the inversions created between $S$ and $S^{\mathrm{c}}$ when all elements of $S$ precede all
elements of $S^{\mathrm{c}}$ (equivalently, the inversions of the binary indicator word assigning
$0$ to $S$ and $1$ to $S^{\mathrm{c}}$).

## Main declarations

- `Finset.subsetInvCount`: cross-inversion count $|\{(s, t) \in S \times S^{\mathrm{c}} : t < s\}|$
  for $S \subseteq \mathrm{Fin}\,n$, with `Finset.subsetInvCount_eq_card_inversions`,
  `Finset.subsetInvCount_compl`, and `Finset.subsetInvCount_add_subsetInvCount_compl`.
- `Finset.subsetInvCount_eq_zero_iff`, `Finset.subsetInvCount_pos_iff`: vanishing of
  cross-inversions characterizes the unique initial prefix $\{i \in \mathrm{Fin}\,n : i < |S|\}$.
- `Finset.sum_pow_subsetInvCount`, `Finset.sum_pow_subsetInvCount_of_pos`,
  `Finset.sum_pow_subsetInvCount_filter_ne`: Stanley's subset-inversion $q$-binomial identity
  $\sum_{S \in \binom{[n]}{k}} q^{\mathrm{inv}(S)} = \binom{n}{k}_q$ and its non-prefix corollaries.
- `QAnalogue.qBinom_neg_one`, `QAnalogue.qBinom_neg_one_eq_mul`,
  `QAnalogue.qBinom_neg_one_eq_mul_div`: specialization of $\binom{n}{k}_q$ at $q = -1$.
- `QAnalogue.two_mul_eval_one_derivative_polyQBinom`,
  `QAnalogue.eval_one_derivative_polyQBinom`, `QAnalogue.eval_one_derivative_polyQBinom_div`:
  derivative $\frac{d}{dX}\binom{n}{k}_X\big|_{X = 1} = \frac{1}{2} k(n - k)\binom{n}{k}$.
- `QAnalogue.galoisNumber`, `QAnalogue.polyGaloisNumber`: the $n$-th Galois number
  $G_n(q) = \sum_{k = 0}^n \binom{n}{k}_q$ and its universal polynomial $G_n(X) \in R[X]$.
- `QAnalogue.sum_pow_mul_qBinom_Icc`, `QAnalogue.galoisNumber_add_two`,
  `QAnalogue.galoisNumber_succ_of_pos`: shifted row-sum identity and the Goldman--Rota recurrence
  $G_{n + 1}(q) = 2 G_n(q) + (q^n - 1) G_{n - 1}(q)$ for $n \ge 1$.

-/

/-! ### Subset Cross-Inversions and the Binary-Word $q$-Binomial Theorem -/

namespace Finset

section SubsetInvCount

/-- The cross-inversion count of a subset `S ⊆ Fin n`, defined as the number of ordered pairs
`(s, t) ∈ S ×ˢ Sᶜ` with `t < s`. When all elements of `S` are placed before all elements of `Sᶜ`,
this equals the number of inversions between `S` and `Sᶜ`. -/
@[expose] public def subsetInvCount {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1)).card

/-- Explicit unfolding of `Finset.subsetInvCount` as the cardinality of filtered `S ×ˢ Sᶜ`. -/
public lemma subsetInvCount_def {n : ℕ} (S : Finset (Fin n)) :
    S.subsetInvCount = ((S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1)).card := rfl

/-- The empty subset of `Fin n` has zero cross-inversions. -/
@[simp, grind =] public lemma subsetInvCount_empty (n : ℕ) :
    subsetInvCount (∅ : Finset (Fin n)) = 0 := by
  simp [subsetInvCount_def]

/-- The full subset `Finset.univ` of `Fin n` has zero cross-inversions. -/
@[simp, grind =] public lemma subsetInvCount_univ (n : ℕ) :
    subsetInvCount (Finset.univ : Finset (Fin n)) = 0 := by
  simp [subsetInvCount_def]

/-- Complement duality: the cross-inversion count of `Sᶜ` equals the number of ordered pairs
`(s, t) ∈ S ×ˢ Sᶜ` with `s < t`. -/
public theorem subsetInvCount_compl {n : ℕ} (S : Finset (Fin n)) :
    subsetInvCount Sᶜ = ((S ×ˢ Sᶜ).filter (fun p ↦ p.1 < p.2)).card := by
  rw [subsetInvCount_def, compl_compl]
  refine card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rcases p with ⟨t, s⟩
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · rintro ⟨s, t⟩ hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(t, s), mem_filter.2 ⟨mem_product.2 ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩

/-- Partition of `S ×ˢ Sᶜ` into inversions of `S` and inversions of `Sᶜ`:
`S.subsetInvCount + Sᶜ.subsetInvCount = #S * (n - #S)`. -/
public theorem subsetInvCount_add_subsetInvCount_compl {n : ℕ} (S : Finset (Fin n)) :
    S.subsetInvCount + Sᶜ.subsetInvCount = #S * (n - #S) := by
  rw [subsetInvCount_def, subsetInvCount_compl]
  have hpart :
      ((S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1)) ∪ ((S ×ˢ Sᶜ).filter (fun p ↦ p.1 < p.2)) =
        S ×ˢ Sᶜ := by
    ext ⟨s, t⟩
    simp only [mem_union, mem_filter, mem_product, mem_compl]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hs, ht⟩
      have hne : s ≠ t := fun h ↦ ht (h ▸ hs)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hs, ht⟩, hlt⟩
      · exact Or.inl ⟨⟨hs, ht⟩, hgt⟩
  have hdisj :
      Disjoint ((S ×ˢ Sᶜ).filter (fun p ↦ p.2 < p.1))
        ((S ×ˢ Sᶜ).filter (fun p ↦ p.1 < p.2)) := by
    rw [disjoint_left]
    rintro ⟨s, t⟩ h₁ h₂
    simp only [mem_filter] at h₁ h₂
    exact lt_asymm h₁.2 h₂.2
  rw [← card_union_of_disjoint hdisj, hpart, card_product, card_compl, Fintype.card_fin]

/-- Bridge to `Finset.inversions`: `S.subsetInvCount` equals the number of inversions on
`Finset.univ` of the indicator map assigning `0` to elements of `S` and `1` to elements of `Sᶜ`. -/
public theorem subsetInvCount_eq_card_inversions {n : ℕ} (S : Finset (Fin n)) :
    S.subsetInvCount =
      #(Finset.univ.inversions (fun i : Fin n ↦ if i ∈ S then (0 : ℕ) else 1)) := by
  rw [subsetInvCount_def]
  refine card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rcases p with ⟨s, t⟩
    simp only [mem_filter, mem_product, mem_compl] at hp
    rcases hp with ⟨⟨hs, ht⟩, hts⟩
    simp [hs, ht, hts]
  · rintro ⟨t, s⟩ hp
    simp only [mem_inversions, mem_univ, true_and] at hp
    rcases hp with ⟨hts, hval⟩
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
    · simp [hs, ht] at hval
    · exact ⟨(s, t), mem_filter.2 ⟨mem_product.2 ⟨hs, mem_compl.2 ht⟩, hts⟩, rfl⟩
    · simp [hs, ht] at hval
    · simp [hs, ht] at hval

/-- Zero cross-inversion characterization: `S ⊆ Fin n` has zero cross-inversions if and only if `S`
is the initial prefix `{i : Fin n | i.val < #S}`. -/
public theorem subsetInvCount_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) :
    S.subsetInvCount = 0 ↔ S = Finset.univ.filter (fun i : Fin n ↦ i.val < #S) := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < #S)
  have hcardP : #P = #S := by
    have hle : #S ≤ n := by simpa using card_le_univ S
    simpa [P, Nat.min_eq_right hle] using (Fin.card_filter_val_lt (n := n) (m := #S))
  rw [subsetInvCount_def, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro hno
    refine eq_of_subset_of_card_le (fun s hs ↦ ?_) (by rw [hcardP])
    simp only [mem_filter, mem_univ, true_and]
    by_contra hge
    have hlt : #S < #(Finset.Iic s) := by
      rw [Fin.card_Iic]
      omega
    have hnot : ¬ Finset.Iic s ⊆ S := fun hsub ↦ absurd (card_le_card hsub) (by omega)
    obtain ⟨t, hts, htS⟩ := not_subset.1 hnot
    have hts_le : t ≤ s := mem_Iic.1 hts
    have hne : t ≠ s := fun heq ↦ htS (heq ▸ hs)
    have hmem : (s, t) ∈ S ×ˢ Sᶜ := mem_product.2 ⟨hs, mem_compl.2 htS⟩
    exact hno hmem (lt_of_le_of_ne hts_le hne)
  · rintro hSP ⟨s, t⟩ hp hts
    simp only [mem_product, mem_compl] at hp
    rw [hSP] at hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hts' : t.val < s.val := Fin.lt_def.1 hts
    omega

/-- Positivity of `Finset.subsetInvCount`: `0 < S.subsetInvCount` if and only if `S` is not the
initial prefix `{i : Fin n | i.val < #S}`. -/
public theorem subsetInvCount_pos_iff {n : ℕ} (S : Finset (Fin n)) :
    0 < S.subsetInvCount ↔ S ≠ Finset.univ.filter (fun i : Fin n ↦ i.val < #S) := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, subsetInvCount_eq_zero_iff]

/-- Embedding `T ⊆ Fin n` into `Fin (n + 1)` via `Fin.castSuccEmb` preserves `subsetInvCount`,
since `Fin.last n ∉ T.map Fin.castSuccEmb` lies above every element of `T.map Fin.castSuccEmb`. -/
public theorem subsetInvCount_map_castSuccEmb {n : ℕ} (T : Finset (Fin n)) :
    subsetInvCount (T.map Fin.castSuccEmb) = T.subsetInvCount := by
  rw [subsetInvCount_def, subsetInvCount_def]
  symm
  refine card_bij (fun p _ ↦ (Fin.castSucc p.1, Fin.castSucc p.2)) (fun p hp ↦ ?_) ?_ ?_
  · rcases p with ⟨s, t⟩
    simp only [mem_filter, mem_product, mem_compl, mem_map] at hp ⊢
    rcases hp with ⟨⟨hs, ht⟩, hts⟩
    refine ⟨⟨⟨s, hs, rfl⟩, ?_⟩, Fin.castSucc_lt_castSucc_iff.2 hts⟩
    rintro ⟨u, hu, heq⟩
    exact ht (Fin.castSucc_injective n heq ▸ hu)
  · rintro ⟨s₁, t₁⟩ _ ⟨s₂, t₂⟩ _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.castSucc_injective n h₁) (Fin.castSucc_injective n h₂)
  · rintro ⟨s, t⟩ hp
    simp only [mem_filter, mem_product, mem_compl, mem_map] at hp
    rcases hp with ⟨⟨⟨s', hs', rfl⟩, ht⟩, hts⟩
    have ht_lt : t < Fin.last n := lt_trans hts (Fin.castSucc_lt_last s')
    have ht_mem : t ∈ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
      rw [← Fin.Iio_last_eq_map]
      exact mem_Iio.2 ht_lt
    obtain ⟨t', _, rfl⟩ := mem_map.1 ht_mem
    have ht'T : t' ∉ T := fun h ↦ ht ⟨t', h, rfl⟩
    exact ⟨(s', t'), mem_filter.2 ⟨mem_product.2 ⟨hs', mem_compl.2 ht'T⟩,
      Fin.castSucc_lt_castSucc_iff.1 hts⟩, rfl⟩

/-- Inserting `Fin.last n` into `T.map Fin.castSuccEmb` adds `n - #T` cross-inversions, one for
each element of `Tᶜ`. -/
public theorem subsetInvCount_insert_last {n : ℕ} (T : Finset (Fin n)) :
    subsetInvCount (insert (Fin.last n) (T.map Fin.castSuccEmb)) =
      (n - #T) + T.subsetInvCount := by
  let S : Finset (Fin (n + 1)) := insert (Fin.last n) (T.map Fin.castSuccEmb)
  have hcompl : Sᶜ = Tᶜ.map Fin.castSuccEmb := by
    ext x
    cases x using Fin.lastCases with
    | last =>
      simp [S, Fin.castSucc_ne_last]
    | cast i =>
      simp [S, Fin.castSucc_ne_last]
  have hnotMem : Fin.last n ∉ T.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [subsetInvCount_def, show insert (Fin.last n) (T.map Fin.castSuccEmb) = S from rfl, hcompl]
  have hprod :
      S ×ˢ (Tᶜ.map Fin.castSuccEmb) =
        ({Fin.last n} ×ˢ (Tᶜ.map Fin.castSuccEmb)) ∪
          ((T.map Fin.castSuccEmb) ×ˢ (Tᶜ.map Fin.castSuccEmb)) := by
    ext ⟨a, b⟩
    simp only [S, mem_product, mem_insert, mem_union, mem_singleton]
    constructor
    · rintro ⟨rfl | ha, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨rfl, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨Or.inl rfl, hb⟩
      · exact ⟨Or.inr ha, hb⟩
  have hdisj :
      Disjoint (({Fin.last n} ×ˢ (Tᶜ.map Fin.castSuccEmb)).filter (fun p ↦ p.2 < p.1))
        (((T.map Fin.castSuccEmb) ×ˢ (Tᶜ.map Fin.castSuccEmb)).filter (fun p ↦ p.2 < p.1)) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [mem_filter, mem_product, mem_singleton] at h₁ h₂
    exact hnotMem (h₁.1.1 ▸ h₂.1.1)
  rw [hprod, filter_union, card_union_of_disjoint hdisj]
  have hfirst :
      #(({Fin.last n} ×ˢ (Tᶜ.map Fin.castSuccEmb)).filter (fun p ↦ p.2 < p.1)) = n - #T := by
    have hfilt :
        ({Fin.last n} ×ˢ (Tᶜ.map Fin.castSuccEmb)).filter (fun p ↦ p.2 < p.1) =
          {Fin.last n} ×ˢ (Tᶜ.map Fin.castSuccEmb) := by
      rw [filter_eq_self]
      rintro ⟨a, b⟩ hp
      simp only [mem_product, mem_singleton, mem_map] at hp
      obtain ⟨rfl, ⟨j, _, rfl⟩⟩ := hp
      exact Fin.castSucc_lt_last j
    rw [hfilt, card_product, card_singleton, one_mul, card_map, card_compl, Fintype.card_fin]
  have hsecond :
      #(((T.map Fin.castSuccEmb) ×ˢ (Tᶜ.map Fin.castSuccEmb)).filter (fun p ↦ p.2 < p.1)) =
        T.subsetInvCount := by
    rw [subsetInvCount_def]
    symm
    refine card_bij (fun p _ ↦ (Fin.castSucc p.1, Fin.castSucc p.2)) (fun p hp ↦ ?_) ?_ ?_
    · rcases p with ⟨s, t⟩
      simp only [mem_filter, mem_product, mem_map, mem_compl] at hp ⊢
      exact ⟨⟨⟨s, hp.1.1, rfl⟩, ⟨t, hp.1.2, rfl⟩⟩, Fin.castSucc_lt_castSucc_iff.2 hp.2⟩
    · rintro ⟨s₁, t₁⟩ _ ⟨s₂, t₂⟩ _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.castSucc_injective n h₁) (Fin.castSucc_injective n h₂)
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product, mem_map, mem_compl] at hp
      rcases hp with ⟨⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, hts⟩
      exact ⟨(s, t), mem_filter.2 ⟨mem_product.2 ⟨hs, mem_compl.2 ht⟩,
        Fin.castSucc_lt_castSucc_iff.1 hts⟩, rfl⟩
  rw [hfirst, hsecond]

end SubsetInvCount

section QBinomSubsetInv

/-- **Stanley's subset-inversion $q$-binomial theorem**: over any commutative semiring `A`, summing
`q ^ S.subsetInvCount` over all `k`-element subsets `S` of `Fin n` yields the Gaussian $q$-binomial
coefficient `QAnalogue.qBinom q n k`. -/
public theorem sum_pow_subsetInvCount {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, q ^ S.subsetInvCount) =
      QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have hemp : (Finset.univ : Finset (Fin 0)).powersetCard (k + 1) = ∅ :=
        powersetCard_eq_empty.2 (by simp)
      rw [hemp, sum_empty, QAnalogue.qBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · have hemp : (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1) = ∅ :=
          powersetCard_eq_empty.2 (by simp; omega)
        rw [hemp, sum_empty, QAnalogue.qBinom_eq_zero_of_lt q (by omega)]
      · let U : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
        have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) U := by
          ext x
          cases x using Fin.lastCases <;> simp [U, Fin.castSucc_ne_last]
        have hnotMem : Fin.last n ∉ U := by simp [U, Fin.castSucc_ne_last]
        have hdisj :
            Disjoint (U.powersetCard (k + 1))
              ((U.powersetCard k).image (insert (Fin.last n))) := by
          rw [disjoint_left]
          intro S hS₁ hS₂
          obtain ⟨T, _, rfl⟩ := mem_image.1 hS₂
          exact hnotMem ((mem_powersetCard.1 hS₁).1 (mem_insert_self _ _))
        rw [huniv, powersetCard_succ_insert hnotMem k, sum_union hdisj]
        have hsum₁ :
            (∑ S ∈ U.powersetCard (k + 1), q ^ S.subsetInvCount) =
              QAnalogue.qBinom q n (k + 1) := by
          rw [show U = (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb from rfl,
            powersetCard_map, sum_map]
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
            subsetInvCount_map_castSuccEmb]
          exact ih (k + 1)
        have hinj :
            ∀ ⦃S₁⦄, S₁ ∈ U.powersetCard k → ∀ ⦃S₂⦄, S₂ ∈ U.powersetCard k →
              insert (Fin.last n) S₁ = insert (Fin.last n) S₂ → S₁ = S₂ := by
          intro S₁ hS₁ S₂ hS₂ heq
          have h₁ : Fin.last n ∉ S₁ := fun h ↦ hnotMem ((mem_powersetCard.1 hS₁).1 h)
          have h₂ : Fin.last n ∉ S₂ := fun h ↦ hnotMem ((mem_powersetCard.1 hS₂).1 h)
          have her := congrArg (fun X : Finset (Fin (n + 1)) ↦ X.erase (Fin.last n)) heq
          simpa [erase_insert h₁, erase_insert h₂] using her
        have hsum₂ :
            (∑ S ∈ (U.powersetCard k).image (insert (Fin.last n)), q ^ S.subsetInvCount) =
              q ^ (n - k) * QAnalogue.qBinom q n k := by
          rw [sum_image hinj,
            show U = (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb from rfl,
            powersetCard_map, sum_map]
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, subsetInvCount_insert_last]
          calc
            (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                q ^ (n - #T + T.subsetInvCount))
              = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                  q ^ (n - k) * q ^ T.subsetInvCount := by
                refine sum_congr rfl fun T hT ↦ ?_
                rw [(mem_powersetCard.1 hT).2, pow_add]
            _ = q ^ (n - k) * QAnalogue.qBinom q n k := by
                rw [← mul_sum, ih k]
        rw [hsum₁, hsum₂, ← QAnalogue.qBinom_succ_succ']

/-- Over a commutative ring `R`, summing `q ^ S.subsetInvCount` over all `k`-element subsets of
`Fin n` other than the initial prefix `{i : Fin n | i.val < k}` yields `QAnalogue.qBinom q n k - 1`
whenever `k ≤ n`. -/
public theorem sum_pow_subsetInvCount_filter_ne {R : Type*} [CommRing R] (q : R) {n k : ℕ}
    (hk : k ≤ n) :
    (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S ↦ S ≠ Finset.univ.filter (fun i : Fin n ↦ i.val < k)), q ^ S.subsetInvCount) =
      QAnalogue.qBinom q n k - 1 := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hcardP : #P = k := by
    simpa [P, Nat.min_eq_right hk] using (Fin.card_filter_val_lt (n := n) (m := k))
  have hmemP : P ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    mem_powersetCard.2 ⟨subset_univ P, hcardP⟩
  have hinvP : P.subsetInvCount = 0 := by
    rw [subsetInvCount_eq_zero_iff, hcardP]
  have herase :
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ S ≠ P) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).erase P := by
    ext S
    simp [mem_erase, and_comm]
  rw [show (Finset.univ.filter fun i : Fin n ↦ i.val < k) = P from rfl, herase]
  have hadd := add_sum_erase ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S ↦ q ^ S.subsetInvCount) hmemP
  rw [hinvP, pow_zero, sum_pow_subsetInvCount] at hadd
  exact eq_sub_of_add_eq' hadd

/-- Over a commutative ring `R`, summing `q ^ S.subsetInvCount` over all `k`-element subsets of
`Fin n` with `0 < S.subsetInvCount` yields `QAnalogue.qBinom q n k - 1` whenever `k ≤ n`. -/
public theorem sum_pow_subsetInvCount_of_pos {R : Type*} [CommRing R] (q : R) {n k : ℕ}
    (hk : k ≤ n) :
    (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S ↦ 0 < S.subsetInvCount), q ^ S.subsetInvCount) =
      QAnalogue.qBinom q n k - 1 := by
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ 0 < S.subsetInvCount) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S ↦ S ≠ Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
    refine filter_congr fun S hS ↦ ?_
    rw [subsetInvCount_pos_iff, (mem_powersetCard.1 hS).2]
  rw [hfilt, sum_pow_subsetInvCount_filter_ne q hk]

end QBinomSubsetInv

end Finset

/-! ### Gaussian $q$-Binomial Specializations at $q = -1$ and Derivative at $q = 1$ -/

namespace QAnalogue

section QBinomNegOne

/-- Specialization of the Gaussian $q$-binomial coefficient at $q = -1$ over any commutative ring
`R`: $\binom{n}{k}_{-1} = 0$ when $n$ is even and $k$ is odd, and
$\binom{n}{k}_{-1} = \binom{\lfloor n / 2 \rfloor}{\lfloor k / 2 \rfloor}$ otherwise. -/
public theorem qBinom_neg_one {R : Type*} [CommRing R] (n k : ℕ) :
    qBinom (-1 : R) n k = if Even n ∧ Odd k then 0 else ((n / 2).choose (k / 2) : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rcases k.even_or_odd' with ⟨b, rfl | rfl⟩
      · have hodd : Odd (2 * b + 1) := ⟨b, rfl⟩
        simp [hodd]
      · have hnotodd : ¬ Odd (2 * (b + 1)) := Nat.not_odd_iff_even.2 ⟨b + 1, by ring⟩
        rw [qBinom_zero_left_succ, show 2 * b + 1 + 1 = 2 * (b + 1) by ring]
        simp [hnotodd, show 2 * (b + 1) / 2 = b + 1 by omega]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ, ih (k + 1), ih k]
      rcases n.even_or_odd' with ⟨a, rfl | rfl⟩ <;> rcases k.even_or_odd' with ⟨b, rfl | rfl⟩
      · have he_n : Even (2 * a) := ⟨a, by ring⟩
        have hne_n1 : ¬ Even (2 * a + 1) := Nat.not_even_iff_odd.2 ⟨a, rfl⟩
        have hno_k : ¬ Odd (2 * b) := Nat.not_odd_iff_even.2 ⟨b, by ring⟩
        have ho_k1 : Odd (2 * b + 1) := ⟨b, rfl⟩
        simp [he_n, hne_n1, hno_k, ho_k1, show (2 * a + 1) / 2 = a by omega,
          show (2 * b + 1) / 2 = b by omega]
      · have he_n : Even (2 * a) := ⟨a, by ring⟩
        have hne_n1 : ¬ Even (2 * a + 1) := Nat.not_even_iff_odd.2 ⟨a, rfl⟩
        have ho_k : Odd (2 * b + 1) := ⟨b, rfl⟩
        have hno_k1 : ¬ Odd (2 * b + 1 + 1) := Nat.not_odd_iff_even.2 ⟨b + 1, by ring⟩
        have hpow : (-1 : R) ^ (2 * b + 1 + 1) = 1 :=
          Even.neg_one_pow ⟨b + 1, by ring⟩
        simp [he_n, hne_n1, ho_k, hno_k1, hpow, show (2 * a + 1) / 2 = a by omega,
          show (2 * b + 1 + 1) / 2 = b + 1 by omega]
      · have hne_n : ¬ Even (2 * a + 1) := Nat.not_even_iff_odd.2 ⟨a, rfl⟩
        have he_n1 : Even (2 * a + 1 + 1) := ⟨a + 1, by ring⟩
        have hno_k : ¬ Odd (2 * b) := Nat.not_odd_iff_even.2 ⟨b, by ring⟩
        have ho_k1 : Odd (2 * b + 1) := ⟨b, rfl⟩
        have hpow : (-1 : R) ^ (2 * b + 1) = -1 := Odd.neg_one_pow ho_k1
        simp [hne_n, he_n1, hno_k, ho_k1, hpow, show (2 * a + 1) / 2 = a by omega,
          show (2 * b + 1) / 2 = b by omega]
      · have hne_n : ¬ Even (2 * a + 1) := Nat.not_even_iff_odd.2 ⟨a, rfl⟩
        have hno_k1 : ¬ Odd (2 * b + 1 + 1) := Nat.not_odd_iff_even.2 ⟨b + 1, by ring⟩
        have hpow : (-1 : R) ^ (2 * b + 1 + 1) = 1 :=
          Even.neg_one_pow ⟨b + 1, by ring⟩
        simp only [hne_n, hno_k1, false_and, and_false, ↓reduceIte]
        rw [hpow, one_mul, show (2 * a + 1) / 2 = a by omega,
          show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * b + 1) / 2 = b by omega,
          show (2 * b + 1 + 1) / 2 = b + 1 by omega, ← Nat.cast_add, add_comm,
          ← Nat.choose_succ_succ]

/-- Parity-factor formula for $\binom{n}{k}_{-1}$ over any commutative $\mathbb{Q}$-algebra `R`:
$\binom{n}{k}_{-1} = \binom{\lfloor n / 2 \rfloor}{\lfloor k / 2 \rfloor}
\bigl(1 - \frac{1 + (-1)^n}{2} \frac{1 - (-1)^k}{2}\bigr)$. -/
public theorem qBinom_neg_one_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    qBinom (-1 : R) n k =
      ((n / 2).choose (k / 2) : R) *
        algebraMap ℚ R (1 - ((1 + (-1 : ℚ) ^ n) / 2) * ((1 - (-1 : ℚ) ^ k) / 2)) := by
  rw [qBinom_neg_one]
  by_cases hn : Even n <;> by_cases hk : Odd k
  · have hpn : (-1 : ℚ) ^ n = 1 := hn.neg_one_pow
    have hpk : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
    simp [hn, hk, hpn, hpk]
  · have hpk : (-1 : ℚ) ^ k = 1 := (Nat.not_odd_iff_even.1 hk).neg_one_pow
    simp [hn, hk, hpk]
  · have hpn : (-1 : ℚ) ^ n = -1 := (Nat.not_even_iff_odd.1 hn).neg_one_pow
    simp [hn, hk, hpn]
  · have hpn : (-1 : ℚ) ^ n = -1 := (Nat.not_even_iff_odd.1 hn).neg_one_pow
    simp [hn, hk, hpn]

/-- Parity-factor formula for $\binom{n}{k}_{-1}$ over any characteristic-zero field `K` using
native field division by $2$. -/
public theorem qBinom_neg_one_eq_mul_div {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    qBinom (-1 : K) n k =
      ((n / 2).choose (k / 2) : K) *
        (1 - ((1 + (-1 : K) ^ n) / 2) * ((1 - (-1 : K) ^ k) / 2)) := by
  rw [qBinom_neg_one]
  by_cases hn : Even n <;> by_cases hk : Odd k
  · have hpn : (-1 : K) ^ n = 1 := hn.neg_one_pow
    have hpk : (-1 : K) ^ k = -1 := hk.neg_one_pow
    simp [hn, hk, hpn, hpk, one_add_one_eq_two, sub_neg_eq_add]
  · have hpk : (-1 : K) ^ k = 1 := (Nat.not_odd_iff_even.1 hk).neg_one_pow
    simp [hn, hk, hpk]
  · have hpn : (-1 : K) ^ n = -1 := (Nat.not_even_iff_odd.1 hn).neg_one_pow
    simp [hn, hk, hpn]
  · have hpn : (-1 : K) ^ n = -1 := (Nat.not_even_iff_odd.1 hn).neg_one_pow
    simp [hn, hk, hpn]

end QBinomNegOne

section DerivativePolyQBinom
open scoped Polynomial

private lemma choose_deriv_step (n k : ℕ) :
    2 * (k + 1) * n.choose (k + 1) + (k + 1) * (n - (k + 1)) * n.choose (k + 1) +
      k * (n - k) * n.choose k =
    (k + 1) * (n - k) * (n + 1).choose (k + 1) := by
  rcases le_or_gt n k with hle | hgt
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.sub_eq_zero_of_le hle]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    have hsub1 : n - (k + 1) = m := by omega
    have hsub2 : n - k = m + 1 := by omega
    have habs : (k + 1) * n.choose (k + 1) = (m + 1) * n.choose k := by
      rw [mul_comm, Nat.choose_succ_right_eq, hsub2, mul_comm]
    rw [hsub1, hsub2, Nat.choose_succ_succ]
    calc
      2 * (k + 1) * n.choose (k + 1) + (k + 1) * m * n.choose (k + 1) +
          k * (m + 1) * n.choose k
        = (m + 1) * (k + 1) * n.choose (k + 1) + (k + 1) * n.choose (k + 1) +
            k * (m + 1) * n.choose k := by ring
      _ = (m + 1) * (k + 1) * n.choose (k + 1) + (m + 1) * n.choose k +
            k * (m + 1) * n.choose k := by rw [habs]
      _ = (k + 1) * (m + 1) * (n.choose k + n.choose (k + 1)) := by ring

/-- Denominator-cleared derivative of the universal Gaussian $q$-binomial polynomial at $X = 1$
over any commutative ring `R`:
$2 \cdot \frac{d}{dX}\binom{n}{k}_X\big|_{X = 1} = k (n - k) \binom{n}{k}$. -/
public theorem two_mul_eval_one_derivative_polyQBinom {R : Type*} [CommRing R] (n k : ℕ) :
    2 * Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k)) =
      ((k * (n - k) * n.choose k : ℕ) : R) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [polyQBinom_succ_succ, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow, Polynomial.eval_X_pow, one_pow, one_pow, mul_one, one_mul,
        polyQBinom_eval_one]
      have hmul :
          2 * (((k + 1 : ℕ) : R) * (n.choose (k + 1) : R) +
              Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n (k + 1))) +
              Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k))) =
            2 * ((k + 1 : ℕ) : R) * (n.choose (k + 1) : R) +
              2 * Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n (k + 1))) +
              2 * Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k)) := by ring
      rw [hmul, ih (k + 1), ih k, Nat.succ_sub_succ_eq_sub, ← choose_deriv_step n k]
      push_cast
      ring

/-- Derivative of `QAnalogue.polyQBinom` at $X = 1$ over any commutative $\mathbb{Q}$-algebra `R`:
$\frac{d}{dX}\binom{n}{k}_X\big|_{X = 1} = \frac{1}{2} k (n - k) \binom{n}{k}$. -/
public theorem eval_one_derivative_polyQBinom {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k)) =
      algebraMap ℚ R (((k * (n - k) * n.choose k : ℕ) : ℚ) / 2) := by
  have htwo := two_mul_eval_one_derivative_polyQBinom (R := R) n k
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  calc
    Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k))
      = (algebraMap ℚ R (1 / 2) * (2 : R)) *
          Polynomial.eval (1 : R) (Polynomial.derivative (polyQBinom R n k)) := by
          rw [hhalf, one_mul]
    _ = algebraMap ℚ R (1 / 2) * ((k * (n - k) * n.choose k : ℕ) : R) := by
          rw [mul_assoc, htwo]
    _ = algebraMap ℚ R (((k * (n - k) * n.choose k : ℕ) : ℚ) / 2) := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul]
          congr 1
          push_cast
          ring

/-- Derivative of `QAnalogue.polyQBinom` at $X = 1$ over any characteristic-zero field `K`:
$\frac{d}{dX}\binom{n}{k}_X\big|_{X = 1} = k (n - k) \binom{n}{k} / 2$. -/
public theorem eval_one_derivative_polyQBinom_div {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    Polynomial.eval (1 : K) (Polynomial.derivative (polyQBinom K n k)) =
      ((k * (n - k) * n.choose k : ℕ) : K) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, two_mul_eval_one_derivative_polyQBinom]

end DerivativePolyQBinom

/-! ### Galois Numbers and the Goldman--Rota Recurrence -/

section GaloisNumberSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The $n$-th Galois number $G_n(q) = \sum_{k = 0}^n \binom{n}{k}_q$ over a semiring `A`. When
$q$ is a prime power, $G_n(q)$ counts the subspaces of $\mathbb{F}_q^n$. -/
def galoisNumber (q : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), qBinom q n k

/-- Explicit unfolding of `QAnalogue.galoisNumber` as a row sum over `Finset.range (n + 1)`. -/
lemma galoisNumber_def (q : A) (n : ℕ) :
    galoisNumber q n = ∑ k ∈ Finset.range (n + 1), qBinom q n k := rfl

/-- Base case $G_0(q) = 1$ in any semiring `A`. -/
@[simp, grind =] lemma galoisNumber_zero (q : A) : galoisNumber q 0 = 1 := by
  simp [galoisNumber_def]

/-- Evaluation $G_1(q) = 2$ in any semiring `A`. -/
@[simp, grind =] lemma galoisNumber_one_right (q : A) : galoisNumber q 1 = 2 := by
  rw [galoisNumber_def, Finset.sum_range_succ, Finset.sum_range_one, qBinom_zero_right, qBinom_self,
    one_add_one_eq_two]

/-- Specialization $G_n(1) = 2^n$ at $q = 1$ in any semiring `A`. -/
@[simp, grind =] lemma galoisNumber_one_left (n : ℕ) : galoisNumber (1 : A) n = 2 ^ n := by
  rw [galoisNumber_def]
  simp_rw [qBinom_one_left, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Every ring homomorphism between semirings preserves `QAnalogue.galoisNumber`. -/
lemma map_galoisNumber (f : A →+* B) (q : A) (n : ℕ) :
    f (galoisNumber q n) = galoisNumber (f q) n := by
  simp [galoisNumber_def, map_qBinom]

end GaloisNumberSemiring

section PolyGaloisNumber
open scoped Polynomial

/-- The universal Galois polynomial $G_n(X) = \sum_{k = 0}^n \binom{n}{k}_X \in R[X]$ over a
semiring `R`. -/
noncomputable def polyGaloisNumber (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  galoisNumber (Polynomial.X : R[X]) n

/-- Explicit unfolding of `QAnalogue.polyGaloisNumber` in terms of `QAnalogue.galoisNumber`. -/
lemma polyGaloisNumber_def (R : Type*) [Semiring R] (n : ℕ) :
    polyGaloisNumber R n = galoisNumber (Polynomial.X : R[X]) n := rfl

/-- Base case $G_0(X) = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyGaloisNumber_zero (R : Type*) [Semiring R] :
    polyGaloisNumber R 0 = 1 := galoisNumber_zero _

/-- Evaluation $G_1(X) = 2$ in $R[X]$. -/
@[simp, grind =] lemma polyGaloisNumber_one (R : Type*) [Semiring R] :
    polyGaloisNumber R 1 = 2 := galoisNumber_one_right _

/-- Evaluating `QAnalogue.polyGaloisNumber` at $q \in R$ recovers `QAnalogue.galoisNumber` over any
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyGaloisNumber {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (polyGaloisNumber R n).eval q = galoisNumber q n := by
  simpa [polyGaloisNumber_def] using
    map_galoisNumber (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n

/-- Mapping `QAnalogue.polyGaloisNumber` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyGaloisNumber` over `S`. -/
@[simp, grind =]
lemma map_polyGaloisNumber {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (polyGaloisNumber R n).map f = polyGaloisNumber S n := by
  simpa [polyGaloisNumber_def] using
    map_galoisNumber (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n

/-- Algebra evaluation of `QAnalogue.polyGaloisNumber` at $q \in A$ recovers
`QAnalogue.galoisNumber`. -/
@[simp, grind =]
lemma aeval_polyGaloisNumber {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (n : ℕ) :
    Polynomial.aeval q (polyGaloisNumber R n) = galoisNumber q n := by
  simpa [polyGaloisNumber_def] using
    map_galoisNumber (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n

end PolyGaloisNumber

section GaloisNumberCommSemiring

/-- Full-powerset cross-inversion generating function: summing `q ^ S.subsetInvCount` over all
subsets `S ⊆ Fin n` yields the Galois number `QAnalogue.galoisNumber q n`. -/
theorem sum_univ_pow_subsetInvCount {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    (∑ S : Finset (Fin n), q ^ S.subsetInvCount) = galoisNumber q n := by
  rw [galoisNumber_def]
  simp_rw [← Finset.sum_pow_subsetInvCount]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.1 hSi).2.symm.trans (Finset.mem_powersetCard.1 hSj).2)

end GaloisNumberCommSemiring

section GoldmanRotaRecurrence

variable {R : Type*} [CommRing R]

private lemma sum_pow_succ_mul_qBinom_range (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, q ^ (k + 1) * qBinom q n (k + 1)) =
      ∑ k ∈ Finset.Icc 1 n, q ^ k * qBinom q n k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_ (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩

/-- Shifted Gaussian $q$-binomial row-sum identity over a commutative ring `R`:
$\sum_{k = 1}^n q^k \binom{n}{k}_q = G_{n + 1}(q) - G_n(q) - 1$. -/
theorem sum_pow_mul_qBinom_Icc (q : R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, q ^ k * qBinom q n k) =
      galoisNumber q (n + 1) - galoisNumber q n - 1 := by
  have hstep :
      galoisNumber q (n + 1) =
        1 + (∑ k ∈ Finset.Icc 1 n, q ^ k * qBinom q n k) + galoisNumber q n := by
    rw [galoisNumber_def q (n + 1), Finset.sum_range_succ' _ (n + 1), qBinom_zero_right]
    simp_rw [qBinom_succ_succ]
    rw [Finset.sum_add_distrib, ← galoisNumber_def q n, Finset.sum_range_succ _ n,
      qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, add_zero,
      sum_pow_succ_mul_qBinom_range]
    ring
  rw [hstep]
  ring

/-- **Goldman--Rota recurrence** for Galois numbers over any commutative ring `R` (two-step form):
$G_{n + 2}(q) = 2 G_{n + 1}(q) + (q^{n + 1} - 1) G_n(q)$ for all $n \in \mathbb{N}$. -/
theorem galoisNumber_add_two (q : R) (n : ℕ) :
    galoisNumber q (n + 2) =
      2 * galoisNumber q (n + 1) + (q ^ (n + 1) - 1) * galoisNumber q n := by
  have h1 := sum_pow_mul_qBinom_Icc q (n + 1)
  rw [← sum_pow_succ_mul_qBinom_range q (n + 1)] at h1
  have h2 :
      (∑ k ∈ Finset.range (n + 1), q ^ (k + 1) * qBinom q (n + 1) (k + 1)) =
        (∑ k ∈ Finset.Icc 1 n, q ^ k * qBinom q n k) + q ^ (n + 1) * galoisNumber q n := by
    have hcongr :
        (∑ k ∈ Finset.range (n + 1), q ^ (k + 1) * qBinom q (n + 1) (k + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            (q ^ (k + 1) * qBinom q n (k + 1) + q ^ (n + 1) * qBinom q n k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [qBinom_succ_succ', mul_add, ← mul_assoc, ← pow_add,
        show k + 1 + (n - k) = n + 1 by omega]
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← galoisNumber_def q n,
      Finset.sum_range_succ _ n, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, add_zero,
      sum_pow_succ_mul_qBinom_range]
  rw [h2, sum_pow_mul_qBinom_Icc q n] at h1
  have hsub := congrArg (fun x ↦ x + galoisNumber q (n + 1) + 1) h1.symm
  calc
    galoisNumber q (n + 2)
      = galoisNumber q (n + 2) - galoisNumber q (n + 1) - 1 + galoisNumber q (n + 1) + 1 := by ring
    _ = galoisNumber q (n + 1) - galoisNumber q n - 1 + q ^ (n + 1) * galoisNumber q n +
          galoisNumber q (n + 1) + 1 := hsub
    _ = 2 * galoisNumber q (n + 1) + (q ^ (n + 1) - 1) * galoisNumber q n := by ring

/-- **Goldman--Rota recurrence** for Galois numbers over any commutative ring `R` (guarded
single-step form): for $1 \le n$, $G_{n + 1}(q) = 2 G_n(q) + (q^n - 1) G_{n - 1}(q)$. -/
theorem galoisNumber_succ_of_pos (q : R) {n : ℕ} (hn : 1 ≤ n) :
    galoisNumber q (n + 1) =
      2 * galoisNumber q n + (q ^ n - 1) * galoisNumber q (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [add_comm 1 m] using galoisNumber_add_two q m

end GoldmanRotaRecurrence

/-! ### Concrete Benchmark Witnesses -/

/-- Concrete evaluation $G_3(2) = 16$, counting the $1 + 7 + 7 + 1 = 16$ subspaces of
$\mathbb{F}_2^3$. -/
theorem galoisNumber_two_three : galoisNumber (2 : ℕ) 3 = 16 := by
  decide

end QAnalogue

namespace Finset

/-- Concrete cross-inversion separation witnesses on `Fin 4`: among $2$-element subsets, the
initial prefix `{0, 1}` has $0$ cross-inversions, `{0, 2}` has $1$ cross-inversion, and the final
suffix `{2, 3}` has $4$ cross-inversions. -/
theorem subsetInvCount_fin_four_witnesses :
    subsetInvCount ({0, 1} : Finset (Fin 4)) = 0 ∧
      subsetInvCount ({0, 2} : Finset (Fin 4)) = 1 ∧
      subsetInvCount ({2, 3} : Finset (Fin 4)) = 4 := by
  decide

end Finset
