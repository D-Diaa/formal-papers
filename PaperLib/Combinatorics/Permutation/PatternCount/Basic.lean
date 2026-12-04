module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Pattern Occurrence Counts, Avoidance Classes, Dihedral Symmetries, and Extremal Records

Foundational enumeration theory for permutation pattern occurrences:
- Partition of all `k`-element subpermutations (`k ≥ 1`) by pattern standardization
  (`PaperLib.PatternPerm.sum_embeddingCount_permsOfSize`,
  `PaperLib.PatternPerm.sum_embeddingCount_three`).
- Occurrence counts `PaperLib.Equiv.Perm.patternCount q ω` on `Equiv.Perm (Fin n)` for all
  `n : ℕ` (including `n = 0`), characterization via order embeddings
  (`PaperLib.Equiv.Perm.patternCount_eq_card_orderEmbedding`), and explicit triple-filter
  cardinality formulas for all six length-3 patterns (`patternCount_perm123_eq_card` through
  `patternCount_perm321_eq_card`).
- Aggregate pattern counts `PaperLib.Equiv.Perm.totalPatternCount q Ω` and avoidance sets
  `PaperLib.Equiv.Perm.avoidsSet n R`, together with summation identities over `permsOfSize k`
  and length-3 patterns (`sum_patternCount_permsOfSize`, `sum_patternCount_three`,
  `sum_totalPatternCount_permsOfSize`, `sum_totalPatternCount_three`).
- Dihedral symmetries (reversal, complement, reverse-complement, and inversion) for
  `patternCount`, `avoidsSet` membership and cardinality, and `totalPatternCount`.
- Left-to-right maxima (`PaperLib.Equiv.Perm.IsLTRMax`) and right-to-left maxima
  (`PaperLib.Equiv.Perm.IsRTLMax`) with decidability instances, endpoint lemmas (`isLTRMax_zero`,
  `isRTLMax_last`), and global maximum position lemmas (`isLTRMax_max_pos`, `isRTLMax_max_pos`).
- Concrete pattern-count, avoidance, and extremal-record witnesses on `Fin 3`, `Fin 4`, and
  `Fin 0`.

## Main definitions

- `PaperLib.PatternPerm.perm1EmbeddingEquiv`,
  `PaperLib.PatternPerm.instDecidableIsOrderIsomorphic`: bijection between `perm1` embeddings
  into `π` and positions `Fin π.size`, and computable decidability of `IsOrderIsomorphic`.
- `PaperLib.Equiv.Perm.patternCount`, `PaperLib.Equiv.Perm.patternEmbeddingEquiv`: pattern
  occurrence counts on `Equiv.Perm (Fin n)` and the corresponding order-embedding bijection.
- `PaperLib.Equiv.Perm.totalPatternCount`, `PaperLib.Equiv.Perm.avoidsSet`: aggregate pattern
  counts over finite subsets of `Equiv.Perm (Fin n)` and permutation avoidance classes `S_n(R)`.
- `PaperLib.Equiv.Perm.IsLTRMax`, `PaperLib.Equiv.Perm.IsRTLMax`,
  `PaperLib.Equiv.Perm.instDecidablePredIsLTRMax`,
  `PaperLib.Equiv.Perm.instDecidablePredIsRTLMax`: left-to-right and right-to-left maxima with
  computable decidability instances.

## Main results

- `PaperLib.PatternPerm.sum_embeddingCount_permsOfSize`,
  `PaperLib.PatternPerm.sum_embeddingCount_three`, `PaperLib.PatternPerm.embeddingCount_perm1`,
  `PaperLib.PatternPerm.embeddingCount_eq_zero_iff`, `PaperLib.PatternPerm.reverse_ofPerm`,
  `PaperLib.PatternPerm.complement_ofPerm`, `PaperLib.PatternPerm.revComplement_ofPerm`,
  `PaperLib.PatternPerm.inv_ofPerm`: standardization partitions and dihedral correspondence for
  `ofPerm`.
- `PaperLib.Equiv.Perm.patternCount_def`, `PaperLib.Equiv.Perm.patternCount_zero`,
  `PaperLib.Equiv.Perm.patternCount_ofPerm`, `PaperLib.Equiv.Perm.patternCount_perm`,
  `PaperLib.Equiv.Perm.patternCount_pos_iff`, `PaperLib.Equiv.Perm.patternCount_eq_zero_iff`,
  `PaperLib.Equiv.Perm.patternCount_eq_zero_of_lt`, `PaperLib.Equiv.Perm.patternCount_perm1`,
  `PaperLib.Equiv.Perm.patternCount_le_choose`,
  `PaperLib.Equiv.Perm.patternCount_eq_card_orderEmbedding`,
  `PaperLib.Equiv.Perm.patternCount_perm123_eq_card`,
  `PaperLib.Equiv.Perm.patternCount_perm132_eq_card`,
  `PaperLib.Equiv.Perm.patternCount_perm213_eq_card`,
  `PaperLib.Equiv.Perm.patternCount_perm231_eq_card`,
  `PaperLib.Equiv.Perm.patternCount_perm312_eq_card`,
  `PaperLib.Equiv.Perm.patternCount_perm321_eq_card`.
- `PaperLib.Equiv.Perm.sum_patternCount_permsOfSize`,
  `PaperLib.Equiv.Perm.sum_patternCount_three`, `PaperLib.Equiv.Perm.totalPatternCount_def`,
  `PaperLib.Equiv.Perm.sum_totalPatternCount_permsOfSize`,
  `PaperLib.Equiv.Perm.sum_totalPatternCount_three`.
- `PaperLib.Equiv.Perm.mem_avoidsSet`, `PaperLib.Equiv.Perm.avoidsSet_empty`,
  `PaperLib.Equiv.Perm.avoidsSet_singleton`, `PaperLib.Equiv.Perm.avoidsSet_insert`,
  `PaperLib.Equiv.Perm.avoidsSet_pair`, `PaperLib.Equiv.Perm.avoidsSet_zero`,
  `PaperLib.Equiv.Perm.card_avoidsSet_zero`.
- `PaperLib.Equiv.Perm.patternCount_inv`, `PaperLib.Equiv.Perm.patternCount_mul_revPerm`,
  `PaperLib.Equiv.Perm.patternCount_revPerm_mul`, `PaperLib.Equiv.Perm.patternCount_revComplement`,
  `PaperLib.Equiv.Perm.mem_avoidsSet_inv_iff`,
  `PaperLib.Equiv.Perm.mem_avoidsSet_mul_revPerm_iff`,
  `PaperLib.Equiv.Perm.mem_avoidsSet_revPerm_mul_iff`,
  `PaperLib.Equiv.Perm.mem_avoidsSet_revComplement_iff`, `PaperLib.Equiv.Perm.card_avoidsSet_inv`,
  `PaperLib.Equiv.Perm.card_avoidsSet_reverse`, `PaperLib.Equiv.Perm.card_avoidsSet_complement`,
  `PaperLib.Equiv.Perm.card_avoidsSet_revComplement`,
  `PaperLib.Equiv.Perm.totalPatternCount_avoidsSet_inv`,
  `PaperLib.Equiv.Perm.totalPatternCount_avoidsSet_reverse`,
  `PaperLib.Equiv.Perm.totalPatternCount_avoidsSet_complement`,
  `PaperLib.Equiv.Perm.totalPatternCount_avoidsSet_revComplement`.
- `PaperLib.Equiv.Perm.isLTRMax_def`, `PaperLib.Equiv.Perm.isLTRMax_iff`,
  `PaperLib.Equiv.Perm.isRTLMax_def`, `PaperLib.Equiv.Perm.isRTLMax_iff`,
  `PaperLib.Equiv.Perm.isLTRMax_zero`, `PaperLib.Equiv.Perm.isRTLMax_last`,
  `PaperLib.Equiv.Perm.isLTRMax_max_pos`, `PaperLib.Equiv.Perm.isRTLMax_max_pos`,
  `PaperLib.Equiv.Perm.isLTRMax_mul_revPerm_iff`,
  `PaperLib.Equiv.Perm.isRTLMax_mul_revPerm_iff`.

## References

- Rodica Simion and Frank W. Schmidt, *Restricted Permutations*, European Journal of Combinatorics
  (1985) (DOI: `10.1016/s0195-6698(85)80052-4`).
- Anders Claesson and Sergey Kitaev, *Classification of bijections between 321- and 132-avoiding
  permutations*, Discrete Mathematics & Theoretical Computer Science (2008)
  (DOI: `10.46298/dmtcs.3594`).
- Sergey Kitaev, *Patterns in Permutations and Words*, Springer, 2011
  (DOI: `10.1007/978-3-642-17333-2`).
- Yannic Vargas, *Hopf algebra of permutation pattern functions*, Discrete Mathematics &
  Theoretical Computer Science (2014) (DOI: `10.46298/dmtcs.2446`).
- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022
  (DOI: `10.1201/9780429274107`).
-/

public section

namespace PaperLib.PatternPerm

open _root_.PatternPerm

section EmbeddingCounts

/-- A pattern `σ` has zero embeddings into `π` iff `π` avoids `σ`. -/
theorem embeddingCount_eq_zero_iff (σ π : PatternPerm) :
    embeddingCount σ π = 0 ↔ π.Avoids σ := by
  rw [avoids_iff, ← embeddingCount_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- Canonical bijection between embeddings of `perm1` into `π` and positions `Fin π.size`. -/
@[expose] def perm1EmbeddingEquiv (π : PatternPerm) :
    PatternEmbedding perm1 π ≃ Fin π.size where
  toFun f := f ⟨0, by decide⟩
  invFun i :=
    { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦ by
        fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
      orderIso_values a b := by
        fin_cases a; fin_cases b
        exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩ }
  left_inv f := PatternEmbedding.ext fun a ↦ by fin_cases a; rfl
  right_inv _ := rfl

@[simp] theorem perm1EmbeddingEquiv_apply (π : PatternPerm) (f : PatternEmbedding perm1 π) :
    perm1EmbeddingEquiv π f = f ⟨0, by decide⟩ := rfl

theorem perm1EmbeddingEquiv_symm_apply (π : PatternPerm) (i : Fin π.size)
    (a : Fin perm1.size) : (perm1EmbeddingEquiv π).symm i a = i := rfl

/-- The number of embeddings of `perm1` into `π` equals `π.size`. -/
@[simp, grind =] theorem embeddingCount_perm1 (π : PatternPerm) :
    embeddingCount perm1 π = π.size := by
  rw [embeddingCount_eq_card, Fintype.card_congr (perm1EmbeddingEquiv π), Fintype.card_fin]

/-- Reversal of `ofPerm hn ω` corresponds to right multiplication by `Fin.revPerm`. -/
theorem reverse_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).reverse = ofPerm hn (ω * Fin.revPerm) := by
  refine eq_of_size_eq rfl fun i ↦ ?_
  have h1 : (ofPerm hn ω).reverse.perm i = (ofPerm hn ω).perm (i.cast (size_reverse _)).rev :=
    perm_reverse_apply (ofPerm hn ω) _
  rw [h1, perm_ofPerm, perm_ofPerm]
  rfl

/-- Complement of `ofPerm hn ω` corresponds to left multiplication by `Fin.revPerm`. -/
theorem complement_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).complement = ofPerm hn (Fin.revPerm * ω) := by
  refine eq_of_size_eq rfl fun i ↦ ?_
  have h1 :
      (ofPerm hn ω).complement.perm i = ((ofPerm hn ω).perm (i.cast (size_complement _))).rev :=
    perm_complement_apply (ofPerm hn ω) _
  rw [h1, perm_ofPerm, perm_ofPerm]
  rfl

/-- Reverse-complement of `ofPerm hn ω` corresponds to conjugation by `Fin.revPerm`. -/
theorem revComplement_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).revComplement = ofPerm hn (Fin.revPerm * ω * Fin.revPerm) := by
  rw [revComplement_def, reverse_ofPerm, complement_ofPerm, mul_assoc]

/-- Inversion of `ofPerm hn ω` corresponds to group inversion `ω⁻¹`. -/
theorem inv_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).inv = ofPerm hn ω⁻¹ := by
  refine eq_of_size_eq rfl fun i ↦ ?_
  have h1 : (ofPerm hn ω).inv.perm i = (ofPerm hn ω).perm.symm (i.cast (size_inv _)) :=
    perm_inv_apply (ofPerm hn ω) _
  rw [h1, perm_ofPerm, perm_ofPerm]
  rfl

/-- Partition of pattern embeddings by standardization: for every `k ≥ 1`, summing
`embeddingCount q π` over all permutations `q` of size `k` equals `π.size.choose k`. -/
theorem sum_embeddingCount_permsOfSize (π : PatternPerm) {k : ℕ} (hk : 1 ≤ k) :
    ∑ q ∈ permsOfSize k, embeddingCount q π = π.size.choose k := by
  let U : Finset (Finset (Fin π.size)) := Finset.powersetCard k (Finset.univ : Finset (Fin π.size))
  let e :
      {S : Finset (Fin π.size) // S ∈ U} ≃
        Σ q : {q : PatternPerm // q ∈ permsOfSize k}, PatternEmbedding q.1 π :=
    { toFun := fun S ↦
        have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        have hS : S.1.Nonempty := Finset.card_pos.mp (hcard ▸ hk)
        have hmem : (π.subpermEquiv ⟨S.1, hS⟩).1 ∈ permsOfSize k := by
          rw [mem_permsOfSize, subpermEquiv_apply, size_subperm, hcard]
        ⟨⟨(π.subpermEquiv ⟨S.1, hS⟩).1, hmem⟩, (π.subpermEquiv ⟨S.1, hS⟩).2⟩
      invFun := fun ⟨⟨q, hq⟩, f⟩ ↦
        have hT : (π.subpermEquiv.symm ⟨q, f⟩).1 ∈ U := by
          rw [Finset.mem_powersetCard, subpermEquiv_symm_apply]
          exact ⟨Finset.subset_univ _,
            f.card_img.trans (mem_permsOfSize.mp hq)⟩
        ⟨(π.subpermEquiv.symm ⟨q, f⟩).1, hT⟩
      left_inv := fun S ↦ Subtype.ext <| by
        have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        have hS : S.1.Nonempty := Finset.card_pos.mp (hcard ▸ hk)
        change (π.subpermEquiv.symm (π.subpermEquiv ⟨S.1, hS⟩)).1 = S.1
        exact congrArg Subtype.val (π.subpermEquiv.left_inv ⟨S.1, hS⟩)
      right_inv := fun ⟨⟨q, hq⟩, f⟩ ↦ by
        have haux :
            ∀ (p₁ p₂ : Σ ρ : PatternPerm, PatternEmbedding ρ π)
              (h₁ : p₁.1 ∈ permsOfSize k) (h₂ : p₂.1 ∈ permsOfSize k),
              p₁ = p₂ →
              (⟨⟨p₁.1, h₁⟩, p₁.2⟩ :
                Σ ρ : {ρ : PatternPerm // ρ ∈ permsOfSize k}, PatternEmbedding ρ.1 π) =
                ⟨⟨p₂.1, h₂⟩, p₂.2⟩ := by
          intro p₁ p₂ h₁ h₂ hp; subst hp; rfl
        exact haux _ _ _ hq (π.subpermEquiv.right_inv ⟨q, f⟩) }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Fintype.card_sigma] at hcard
  have hsum :
      (∑ q : {q : PatternPerm // q ∈ permsOfSize k}, Fintype.card (PatternEmbedding q.1 π)) =
        ∑ q ∈ permsOfSize k, embeddingCount q π := by
    calc
      (∑ q : {q : PatternPerm // q ∈ permsOfSize k}, Fintype.card (PatternEmbedding q.1 π))
          = ∑ q : {q : PatternPerm // q ∈ permsOfSize k}, embeddingCount q.1 π :=
            Finset.sum_congr rfl fun q _ ↦ (embeddingCount_eq_card q.1 π).symm
      _ = ∑ q ∈ permsOfSize k, embeddingCount q π :=
            Finset.sum_coe_sort (permsOfSize k) (fun q ↦ embeddingCount q π)
  exact hsum.symm.trans hcard.symm

/-- The sum of occurrence counts of the six length-3 patterns in `π` equals `π.size.choose 3`. -/
theorem sum_embeddingCount_three (π : PatternPerm) :
    embeddingCount perm123 π + embeddingCount perm132 π + embeddingCount perm213 π +
      embeddingCount perm231 π + embeddingCount perm312 π + embeddingCount perm321 π =
      π.size.choose 3 := by
  have hsum := sum_embeddingCount_permsOfSize π (by decide : 1 ≤ 3)
  rw [permsOfSize_three_eq] at hsum
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; decide),
    Finset.sum_singleton] at hsum
  omega

end EmbeddingCounts

/-- Computable decidability of `IsOrderIsomorphic` on finite index types. -/
instance instDecidableIsOrderIsomorphic {ι α β : Type*} [Fintype ι] [LT α] [LT β]
    [DecidableRel ((· < ·) : α → α → Prop)] [DecidableRel ((· < ·) : β → β → Prop)]
    (a : ι → α) (b : ι → β) : Decidable (IsOrderIsomorphic a b) :=
  decidable_of_iff (∀ i j : ι, a i < a j ↔ b i < b j) (isOrderIsomorphic_def a b).symm

end PaperLib.PatternPerm

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section PatternCount

/-- The number of occurrences (pattern embeddings) of `q` in `ω : Perm (Fin n)`
(defined as `0` when `n = 0`). -/
@[expose] def patternCount {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) : ℕ :=
  if hn : 0 < n then _root_.PatternPerm.embeddingCount q (_root_.PatternPerm.ofPerm hn ω) else 0

theorem patternCount_def {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω =
      if hn : 0 < n then _root_.PatternPerm.embeddingCount q (_root_.PatternPerm.ofPerm hn ω)
      else 0 := rfl

@[simp, grind =] theorem patternCount_zero (q : PatternPerm) (ω : Perm (Fin 0)) :
    patternCount q ω = 0 := dite_eq_right (Nat.not_lt_zero 0)

/-- For positive `n`, `patternCount q ω` equals
`_root_.PatternPerm.embeddingCount q (_root_.PatternPerm.ofPerm hn ω)`. -/
theorem patternCount_ofPerm {n : ℕ} (hn : 0 < n) (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω = _root_.PatternPerm.embeddingCount q (_root_.PatternPerm.ofPerm hn ω) :=
  dite_eq_left hn

/-- Pattern count on `π.perm` recovers `PatternPerm.embeddingCount q π`. -/
@[simp, grind =] theorem patternCount_perm (q π : PatternPerm) :
    patternCount q π.perm = _root_.PatternPerm.embeddingCount q π := by
  rw [patternCount_ofPerm π.size_pos, _root_.PatternPerm.ofPerm_perm]

/-- `patternCount q ω > 0` iff `ω` contains the pattern `q`. -/
theorem patternCount_pos_iff {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    0 < patternCount q ω ↔ ω.ContainsPattern q := by
  by_cases hn : 0 < n
  · rw [patternCount_ofPerm hn, _root_.PatternPerm.embeddingCount_pos_iff,
      containsPattern_iff_le_ofPerm hn]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [not_containsPattern_zero]

/-- `patternCount q ω = 0` iff `ω` avoids the pattern `q`. -/
theorem patternCount_eq_zero_iff {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω = 0 ↔ ω.AvoidsPattern q := by
  rw [avoidsPattern_iff, ← patternCount_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- If `n < q.size`, then `ω : Perm (Fin n)` has zero occurrences of `q`. -/
theorem patternCount_eq_zero_of_lt {n : ℕ} (ω : Perm (Fin n)) {q : PatternPerm}
    (h : n < q.size) : patternCount q ω = 0 :=
  (patternCount_eq_zero_iff q ω).mpr (ω.avoidsPattern_of_lt h)

/-- Every position of `ω : Perm (Fin n)` gives a unique occurrence of `perm1`. -/
@[simp, grind =] theorem patternCount_perm1 {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm1 ω = n := by
  by_cases hn : 0 < n
  · rw [patternCount_ofPerm hn, PaperLib.PatternPerm.embeddingCount_perm1,
      _root_.PatternPerm.size_ofPerm]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; exact patternCount_zero _ _

/-- The occurrence count of `q` in `ω : Perm (Fin n)` is at most `n.choose q.size`. -/
theorem patternCount_le_choose {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω ≤ n.choose q.size := by
  by_cases hn : 0 < n
  · rw [patternCount_ofPerm hn]
    simpa only [_root_.PatternPerm.size_ofPerm] using
      _root_.PatternPerm.embeddingCount_le_choose q (_root_.PatternPerm.ofPerm hn ω)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp

/-- For positive `n`, pattern embeddings of `q` into `PatternPerm.ofPerm hn ω` correspond
bijectively to order-preserving embeddings `e : Fin q.size ↪o Fin n` whose image sequence
`fun i ↦ ω (e i)` is order-isomorphic to `q.perm`. -/
@[expose] def patternEmbeddingEquiv {n : ℕ} (hn : 0 < n) (q : PatternPerm) (ω : Perm (Fin n)) :
    PatternEmbedding q (_root_.PatternPerm.ofPerm hn ω) ≃
      {e : Fin q.size ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm} where
  toFun f :=
    ⟨f.toOrderEmbedding.trans
        (Fin.castOrderIso (_root_.PatternPerm.size_ofPerm hn ω)).toOrderEmbedding,
      fun i j ↦ by
        have h := f.orderIso_values i j
        have hval : ∀ x : Fin (_root_.PatternPerm.ofPerm hn ω).size,
            ((_root_.PatternPerm.ofPerm hn ω).perm x).val =
              (ω (x.cast (_root_.PatternPerm.size_ofPerm hn ω))).val := fun x ↦ by
          rw [_root_.PatternPerm.perm_ofPerm]; rfl
        rw [Fin.lt_def, hval, hval, ← Fin.lt_def] at h
        exact h⟩
  invFun e :=
    ⟨e.1.trans (Fin.castOrderIso (_root_.PatternPerm.size_ofPerm hn ω).symm).toOrderEmbedding,
      fun i j ↦ by
        have h := e.2 i j
        have hval : ∀ x : Fin n,
            (ω x).val =
              ((_root_.PatternPerm.ofPerm hn ω).perm
                (x.cast (_root_.PatternPerm.size_ofPerm hn ω).symm)).val :=
          fun x ↦ by rw [_root_.PatternPerm.perm_ofPerm]; rfl
        rw [Fin.lt_def, hval, hval, ← Fin.lt_def] at h
        exact h⟩
  left_inv _ := PatternEmbedding.ext fun _ ↦ Fin.ext rfl
  right_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ Fin.ext rfl)

@[simp] theorem patternEmbeddingEquiv_apply_val {n : ℕ} (hn : 0 < n) (q : PatternPerm)
    (ω : Perm (Fin n)) (f : PatternEmbedding q (_root_.PatternPerm.ofPerm hn ω)) (i : Fin q.size) :
    ((patternEmbeddingEquiv hn q ω f).1 i).val = (f i).val := rfl

theorem patternEmbeddingEquiv_symm_apply_val {n : ℕ} (hn : 0 < n) (q : PatternPerm)
    (ω : Perm (Fin n))
    (e : {e : Fin q.size ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm})
    (i : Fin q.size) :
    ((patternEmbeddingEquiv hn q ω).symm e i).val = (e.1 i).val := rfl

/-- `patternCount q ω` equals the cardinality of order embeddings `e : Fin q.size ↪o Fin n`
whose induced sequence `fun i ↦ ω (e i)` is order-isomorphic to `q.perm`. -/
theorem patternCount_eq_card_orderEmbedding {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω =
      Fintype.card {e : Fin q.size ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm} := by
  by_cases hn : 0 < n
  · rw [patternCount_ofPerm hn, _root_.PatternPerm.embeddingCount_eq_card]
    exact Fintype.card_congr (patternEmbeddingEquiv hn q ω)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hempty :
        IsEmpty {e : Fin q.size ↪o Fin 0 // IsOrderIsomorphic (fun i ↦ ω (e i)) q.perm} :=
      ⟨fun ⟨e, _⟩ ↦ Fin.elim0 (e ⟨0, q.size_pos⟩)⟩
    rw [patternCount_zero, Fintype.card_eq_zero]

private def pos3 {α : Type*} (i j k : α) : Fin 3 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k

private lemma strictMono_fin3_iff {α : Type*} [Preorder α] (f : Fin 3 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma patternCount_eq_card_triple {n : ℕ} (ω : Perm (Fin n)) {q : PatternPerm}
    (hsz : q.size = 3) (a b c : Fin 3)
    (ha : (q.perm (a.cast hsz.symm)).val = 0)
    (hb : (q.perm (b.cast hsz.symm)).val = 1)
    (hc : (q.perm (c.cast hsz.symm)).val = 2) :
    patternCount q ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          ω (pos3 t.1 t.2.1 t.2.2 a) < ω (pos3 t.1 t.2.1 t.2.2 b) ∧
          ω (pos3 t.1 t.2.1 t.2.2 b) < ω (pos3 t.1 t.2.1 t.2.2 c)).card := by
  rw [patternCount_eq_card_orderEmbedding, ← Fintype.card_subtype]
  cases q with
  | mk m hm p =>
    dsimp only at hsz ha hb hc; subst hsz
    have ha' : p a = 0 := Fin.ext ha
    have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    let equivTriple :
        {e : Fin 3 ↪o Fin n // IsOrderIsomorphic (fun i ↦ ω (e i)) p} ≃
          {t : Fin n × Fin n × Fin n //
            t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
              ω (pos3 t.1 t.2.1 t.2.2 a) < ω (pos3 t.1 t.2.1 t.2.2 b) ∧
              ω (pos3 t.1 t.2.1 t.2.2 b) < ω (pos3 t.1 t.2.1 t.2.2 c)} :=
      { toFun := fun ⟨e, hiso⟩ ↦
          have hpos : ∀ x : Fin 3, pos3 (e 0) (e 1) (e 2) x = e x := fun x ↦ by
            fin_cases x <;> rfl
          ⟨(e 0, e 1, e 2), e.strictMono (by decide : (0 : Fin 3) < 1),
            e.strictMono (by decide : (1 : Fin 3) < 2),
            by
              rw [hpos, hpos, (isOrderIsomorphic_def _ _).mp hiso a b]
              rw [Fin.lt_def, ha', hb']; decide,
            by
              rw [hpos, hpos, (isOrderIsomorphic_def _ _).mp hiso b c]
              rw [Fin.lt_def, hb', hc']; decide⟩
        invFun := fun ⟨⟨i, j, k⟩, hij, hjk, hab, hbc⟩ ↦
          have hsm_pos : StrictMono (pos3 i j k) := (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩
          have hsm_val : StrictMono (fun x : Fin 3 ↦ ω (pos3 i j k (p.symm x))) :=
            (strictMono_fin3_iff _).mpr
              ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc⟩
          ⟨OrderEmbedding.ofStrictMono (pos3 i j k) hsm_pos,
            (isOrderIsomorphic_def _ _).mpr fun u v ↦ by
              simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
                hsm_val.lt_iff_lt (a := p u) (b := p v)⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| DFunLike.ext _ _ fun x ↦ by
          fin_cases x <;> rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    exact Fintype.card_congr equivTriple

/-- Explicit triple-filter cardinality formula for occurrences of `123` in `ω`. -/
theorem patternCount_perm123_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm123 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.1 < ω t.2.1 ∧ ω t.2.1 < ω t.2.2).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm123 0 1 2 rfl rfl rfl

/-- Explicit triple-filter cardinality formula for occurrences of `132` in `ω`. -/
theorem patternCount_perm132_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm132 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.1 < ω t.2.2 ∧ ω t.2.2 < ω t.2.1).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm132 0 2 1 rfl rfl rfl

/-- Explicit triple-filter cardinality formula for occurrences of `213` in `ω`. -/
theorem patternCount_perm213_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm213 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.1 < ω t.1 ∧ ω t.1 < ω t.2.2).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm213 1 0 2 rfl rfl rfl

/-- Explicit triple-filter cardinality formula for occurrences of `231` in `ω`. -/
theorem patternCount_perm231_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm231 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.2 < ω t.1 ∧ ω t.1 < ω t.2.1).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm231 2 0 1 rfl rfl rfl

/-- Explicit triple-filter cardinality formula for occurrences of `312` in `ω`. -/
theorem patternCount_perm312_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm312 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.1 < ω t.2.2 ∧ ω t.2.2 < ω t.1).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm312 1 2 0 rfl rfl rfl

/-- Explicit triple-filter cardinality formula for occurrences of `321` in `ω`. -/
theorem patternCount_perm321_eq_card {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm321 ω =
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.2 < ω t.2.1 ∧ ω t.2.1 < ω t.1).card :=
  patternCount_eq_card_triple ω _root_.PatternPerm.size_perm321 2 1 0 rfl rfl rfl

/-- For every `k ≥ 1`, summing `patternCount q ω` over all patterns `q` of size `k` equals
`n.choose k`. -/
theorem sum_patternCount_permsOfSize {n : ℕ} (ω : Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    ∑ q ∈ _root_.PatternPerm.permsOfSize k, patternCount q ω = n.choose k := by
  by_cases hn : 0 < n
  · simp only [patternCount_ofPerm hn]
    simpa only [_root_.PatternPerm.size_ofPerm] using
      PaperLib.PatternPerm.sum_embeddingCount_permsOfSize (_root_.PatternPerm.ofPerm hn ω) hk
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The sum of occurrence counts of the six length-3 patterns in `ω : Perm (Fin n)` equals
`n.choose 3`. -/
theorem sum_patternCount_three {n : ℕ} (ω : Perm (Fin n)) :
    patternCount _root_.PatternPerm.perm123 ω + patternCount _root_.PatternPerm.perm132 ω +
      patternCount _root_.PatternPerm.perm213 ω + patternCount _root_.PatternPerm.perm231 ω +
      patternCount _root_.PatternPerm.perm312 ω + patternCount _root_.PatternPerm.perm321 ω =
      n.choose 3 := by
  by_cases hn : 0 < n
  · simp only [patternCount_ofPerm hn]
    simpa only [_root_.PatternPerm.size_ofPerm] using
      PaperLib.PatternPerm.sum_embeddingCount_three (_root_.PatternPerm.ofPerm hn ω)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp

end PatternCount

section TotalPatternCountAndAvoidsSet

/-- Total number of occurrences of pattern `q` across a finite set `Ω : Finset (Perm (Fin n))`. -/
@[expose] def totalPatternCount {n : ℕ} (q : PatternPerm) (Ω : Finset (Perm (Fin n))) : ℕ :=
  ∑ ω ∈ Ω, patternCount q ω

theorem totalPatternCount_def {n : ℕ} (q : PatternPerm) (Ω : Finset (Perm (Fin n))) :
    totalPatternCount q Ω = ∑ ω ∈ Ω, patternCount q ω := rfl

@[simp, grind =] theorem totalPatternCount_empty {n : ℕ} (q : PatternPerm) :
    totalPatternCount q (∅ : Finset (Perm (Fin n))) = 0 := by
  simp [totalPatternCount_def]

@[simp, grind =] theorem totalPatternCount_singleton {n : ℕ} (q : PatternPerm)
    (ω : Perm (Fin n)) : totalPatternCount q {ω} = patternCount q ω := by
  simp [totalPatternCount_def]

@[simp, grind =] theorem totalPatternCount_zero (q : PatternPerm) (Ω : Finset (Perm (Fin 0))) :
    totalPatternCount q Ω = 0 := by
  simp [totalPatternCount_def]

@[simp, grind =] theorem totalPatternCount_perm1 {n : ℕ} (Ω : Finset (Perm (Fin n))) :
    totalPatternCount _root_.PatternPerm.perm1 Ω = Ω.card * n := by
  simp [totalPatternCount_def]

/-- If `n < q.size`, then the total pattern count of `q` on any `Ω ⊆ S_n` is `0`. -/
theorem totalPatternCount_eq_zero_of_lt {n : ℕ} (Ω : Finset (Perm (Fin n))) {q : PatternPerm}
    (h : n < q.size) : totalPatternCount q Ω = 0 := by
  simp [totalPatternCount_def, patternCount_eq_zero_of_lt _ h]

/-- Total pattern count of `q` on `Ω` is at most `Ω.card * n.choose q.size`. -/
theorem totalPatternCount_le_card_mul_choose {n : ℕ} (q : PatternPerm)
    (Ω : Finset (Perm (Fin n))) : totalPatternCount q Ω ≤ Ω.card * n.choose q.size := by
  rw [totalPatternCount_def]
  calc
    ∑ ω ∈ Ω, patternCount q ω ≤ ∑ _ω ∈ Ω, n.choose q.size :=
      Finset.sum_le_sum fun ω _ ↦ patternCount_le_choose q ω
    _ = Ω.card * n.choose q.size := by rw [Finset.sum_const, smul_eq_mul]

/-- For every `k ≥ 1` and `Ω : Finset (Perm (Fin n))`, summing `totalPatternCount q Ω` over all
patterns `q` of size `k` equals `Ω.card * n.choose k`. -/
theorem sum_totalPatternCount_permsOfSize {n : ℕ} (Ω : Finset (Perm (Fin n))) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ q ∈ _root_.PatternPerm.permsOfSize k, totalPatternCount q Ω = Ω.card * n.choose k := by
  simp only [totalPatternCount_def]
  rw [Finset.sum_comm]
  simp_rw [sum_patternCount_permsOfSize _ hk]
  rw [Finset.sum_const, smul_eq_mul]

/-- The sum of `totalPatternCount q Ω` over the six length-3 patterns `q` equals
`Ω.card * n.choose 3`. -/
theorem sum_totalPatternCount_three {n : ℕ} (Ω : Finset (Perm (Fin n))) :
    totalPatternCount _root_.PatternPerm.perm123 Ω +
      totalPatternCount _root_.PatternPerm.perm132 Ω +
      totalPatternCount _root_.PatternPerm.perm213 Ω +
      totalPatternCount _root_.PatternPerm.perm231 Ω +
      totalPatternCount _root_.PatternPerm.perm312 Ω +
      totalPatternCount _root_.PatternPerm.perm321 Ω =
      Ω.card * n.choose 3 := by
  simp only [totalPatternCount_def]
  calc
    (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm123 ω) +
        (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm132 ω) +
        (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm213 ω) +
        (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm231 ω) +
        (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm312 ω) +
        (∑ ω ∈ Ω, patternCount _root_.PatternPerm.perm321 ω) =
        ∑ ω ∈ Ω,
          (patternCount _root_.PatternPerm.perm123 ω + patternCount _root_.PatternPerm.perm132 ω +
            patternCount _root_.PatternPerm.perm213 ω + patternCount _root_.PatternPerm.perm231 ω +
            patternCount _root_.PatternPerm.perm312 ω +
            patternCount _root_.PatternPerm.perm321 ω) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ _ω ∈ Ω, n.choose 3 := Finset.sum_congr rfl fun ω _ ↦ sum_patternCount_three ω
    _ = Ω.card * n.choose 3 := by rw [Finset.sum_const, smul_eq_mul]

/-- The permutation avoidance class `S_n(R)` of all `ω : Perm (Fin n)` avoiding every pattern
`q ∈ R`. -/
noncomputable def avoidsSet (n : ℕ) (R : Set PatternPerm) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun ω : Perm (Fin n) ↦ ∀ q ∈ R, ω.AvoidsPattern q

@[simp, grind =] theorem mem_avoidsSet {n : ℕ} {R : Set PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ avoidsSet n R ↔ ∀ q ∈ R, ω.AvoidsPattern q := by
  classical
  simp [avoidsSet]

@[simp, grind =] theorem avoidsSet_empty (n : ℕ) :
    avoidsSet n ∅ = (Finset.univ : Finset (Perm (Fin n))) := by
  ext ω; simp

/-- Single-pattern avoidance set as a computable finset filter. -/
theorem avoidsSet_singleton (n : ℕ) (q : PatternPerm) :
    avoidsSet n {q} = Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern q) := by
  ext ω; simp

/-- Inserting a forbidden pattern `q` into `R` filters `avoidsSet n R` by `ω.AvoidsPattern q`. -/
theorem avoidsSet_insert (n : ℕ) (q : PatternPerm) (R : Set PatternPerm) :
    avoidsSet n (insert q R) = (avoidsSet n R).filter (fun ω ↦ ω.AvoidsPattern q) := by
  ext ω
  simp only [mem_avoidsSet, Set.mem_insert_iff, forall_eq_or_imp, Finset.mem_filter, and_comm]

/-- Pairwise pattern avoidance set as a computable finset filter. -/
theorem avoidsSet_pair (n : ℕ) (p q : PatternPerm) :
    avoidsSet n {p, q} =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦ ω.AvoidsPattern p ∧ ω.AvoidsPattern q) := by
  ext ω; simp

@[simp, grind =] theorem avoidsSet_zero (R : Set PatternPerm) :
    avoidsSet 0 R = (Finset.univ : Finset (Perm (Fin 0))) := by
  ext ω
  simp only [mem_avoidsSet, Finset.mem_univ, iff_true]
  exact fun q _ ↦ avoidsPattern_zero ω q

/-- On `Fin 0`, `avoidsSet 0 R` has cardinality `1`. -/
theorem card_avoidsSet_zero (R : Set PatternPerm) :
    (avoidsSet 0 R).card = 1 := by
  rw [avoidsSet_zero, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

end TotalPatternCountAndAvoidsSet

section DihedralSymmetries

private lemma patternCount_dihedral_aux {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n))
    (α : Perm (Fin n) → Perm (Fin n)) (β : PatternPerm → PatternPerm)
    (hβ_inv : β (β q) = q)
    (hof : ∀ (hn : 0 < n),
      _root_.PatternPerm.ofPerm hn (α ω) = β (_root_.PatternPerm.ofPerm hn ω))
    (hemb : ∀ σ π : PatternPerm,
      _root_.PatternPerm.embeddingCount (β σ) (β π) = _root_.PatternPerm.embeddingCount σ π) :
    patternCount q (α ω) = patternCount (β q) ω := by
  by_cases hn : 0 < n
  · rw [patternCount_ofPerm hn, patternCount_ofPerm hn, hof hn]
    conv_lhs => rw [← hβ_inv]
    exact hemb (β q) (_root_.PatternPerm.ofPerm hn ω)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp

/-- Inversion transfers pattern occurrence counts via `q.inv`. -/
theorem patternCount_inv {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q ω⁻¹ = patternCount q.inv ω :=
  patternCount_dihedral_aux q ω Inv.inv _root_.PatternPerm.inv (_root_.PatternPerm.inv_inv q)
    (fun hn ↦ (PaperLib.PatternPerm.inv_ofPerm hn ω).symm) _root_.PatternPerm.embeddingCount_inv

/-- Reversing positions (`ω * Fin.revPerm`) transfers pattern occurrence counts via `q.reverse`. -/
theorem patternCount_mul_revPerm {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q (ω * Fin.revPerm) = patternCount q.reverse ω :=
  patternCount_dihedral_aux q ω (· * Fin.revPerm) _root_.PatternPerm.reverse
    (_root_.PatternPerm.reverse_reverse q)
    (fun hn ↦ (PaperLib.PatternPerm.reverse_ofPerm hn ω).symm)
    _root_.PatternPerm.embeddingCount_reverse

/-- Complementing values (`Fin.revPerm * ω`) transfers pattern occurrence counts via
`q.complement`. -/
theorem patternCount_revPerm_mul {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q (Fin.revPerm * ω) = patternCount q.complement ω :=
  patternCount_dihedral_aux q ω (Fin.revPerm * ·) _root_.PatternPerm.complement
    (_root_.PatternPerm.complement_complement q)
    (fun hn ↦ (PaperLib.PatternPerm.complement_ofPerm hn ω).symm)
    _root_.PatternPerm.embeddingCount_complement

/-- Reverse-complement (`Fin.revPerm * ω * Fin.revPerm`) transfers pattern occurrence counts via
`q.revComplement`. -/
theorem patternCount_revComplement {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    patternCount q (Fin.revPerm * ω * Fin.revPerm) = patternCount q.revComplement ω := by
  rw [patternCount_mul_revPerm, patternCount_revPerm_mul, ← _root_.PatternPerm.revComplement_def]

private lemma mem_avoidsSet_dihedral_aux {n : ℕ} (ω : Perm (Fin n)) (R : Set PatternPerm)
    (α : Perm (Fin n) → Perm (Fin n)) (β : PatternPerm → PatternPerm)
    (hav : ∀ q, (α ω).AvoidsPattern q ↔ ω.AvoidsPattern (β q)) :
    α ω ∈ avoidsSet n R ↔ ω ∈ avoidsSet n (β '' R) := by
  simp only [mem_avoidsSet, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun q _ ↦ hav q

/-- Inversion maps membership in `avoidsSet n R` to
`avoidsSet n (_root_.PatternPerm.inv '' R)`. -/
theorem mem_avoidsSet_inv_iff {n : ℕ} (ω : Perm (Fin n)) (R : Set PatternPerm) :
    ω⁻¹ ∈ avoidsSet n R ↔ ω ∈ avoidsSet n (_root_.PatternPerm.inv '' R) :=
  mem_avoidsSet_dihedral_aux ω R Inv.inv _root_.PatternPerm.inv (avoidsPattern_inv_iff ω)

/-- Position reversal maps membership in `avoidsSet n R` to
`avoidsSet n (_root_.PatternPerm.reverse '' R)`. -/
theorem mem_avoidsSet_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (R : Set PatternPerm) :
    ω * Fin.revPerm ∈ avoidsSet n R ↔ ω ∈ avoidsSet n (_root_.PatternPerm.reverse '' R) :=
  mem_avoidsSet_dihedral_aux ω R (· * Fin.revPerm) _root_.PatternPerm.reverse
    (avoidsPattern_mul_revPerm_iff ω)

/-- Value complementation maps membership in `avoidsSet n R` to
`avoidsSet n (_root_.PatternPerm.complement '' R)`. -/
theorem mem_avoidsSet_revPerm_mul_iff {n : ℕ} (ω : Perm (Fin n)) (R : Set PatternPerm) :
    Fin.revPerm * ω ∈ avoidsSet n R ↔ ω ∈ avoidsSet n (_root_.PatternPerm.complement '' R) :=
  mem_avoidsSet_dihedral_aux ω R (Fin.revPerm * ·) _root_.PatternPerm.complement
    (avoidsPattern_revPerm_mul_iff ω)

/-- Reverse-complement maps membership in `avoidsSet n R` to
`avoidsSet n (_root_.PatternPerm.revComplement '' R)`. -/
theorem mem_avoidsSet_revComplement_iff {n : ℕ} (ω : Perm (Fin n)) (R : Set PatternPerm) :
    Fin.revPerm * ω * Fin.revPerm ∈ avoidsSet n R ↔
      ω ∈ avoidsSet n (_root_.PatternPerm.revComplement '' R) :=
  mem_avoidsSet_dihedral_aux ω R (fun σ ↦ Fin.revPerm * σ * Fin.revPerm)
    _root_.PatternPerm.revComplement (avoidsPattern_revComplement_iff ω)

private lemma mul_revPerm_mul_revPerm {n : ℕ} (ω : Perm (Fin n)) :
    ω * Fin.revPerm * Fin.revPerm = ω := by
  ext i; simp

private lemma revPerm_mul_revPerm_mul {n : ℕ} (ω : Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * ω) = ω := by
  ext i; simp

private lemma revComplement_invol {n : ℕ} (ω : Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * ω * Fin.revPerm) * Fin.revPerm = ω := by
  ext i; simp

private lemma image_image_invol {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (R : Set α) : f '' (f '' R) = R := by
  ext x
  simp only [Set.mem_image]
  exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ (hx ▸ hy ▸ hf z).symm ▸ hz,
    fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hf x⟩⟩

private lemma card_and_totalPatternCount_dihedral_aux (n : ℕ) (q : PatternPerm)
    (R : Set PatternPerm) (α : Perm (Fin n) → Perm (Fin n)) (β : PatternPerm → PatternPerm)
    (hα_invol : Function.Involutive α) (hβ_invol : Function.Involutive β)
    (hmem : ∀ ω S, α ω ∈ avoidsSet n S ↔ ω ∈ avoidsSet n (β '' S))
    (hcnt : ∀ ω p, patternCount p (α ω) = patternCount (β p) ω) :
    (avoidsSet n (β '' R)).card = (avoidsSet n R).card ∧
      totalPatternCount (β q) (avoidsSet n (β '' R)) = totalPatternCount q (avoidsSet n R) := by
  have hmem_img : ∀ ω, α ω ∈ avoidsSet n (β '' R) ↔ ω ∈ avoidsSet n R := fun ω ↦ by
    rw [hmem, image_image_invol β hβ_invol R]
  constructor
  · refine Finset.card_bij (fun ω _ ↦ α ω) (fun ω hω ↦ (hmem_img (α ω)).mp ?_)
      (fun ω₁ _ ω₂ _ h ↦ hα_invol.injective h)
      (fun ω hω ↦ ⟨α ω, (hmem_img ω).mpr hω, hα_invol ω⟩)
    rw [hα_invol ω]; exact hω
  · simp only [totalPatternCount_def]
    refine Finset.sum_bij (fun ω _ ↦ α ω) (fun ω hω ↦ (hmem_img (α ω)).mp ?_)
      (fun ω₁ _ ω₂ _ h ↦ hα_invol.injective h)
      (fun ω hω ↦ ⟨α ω, (hmem_img ω).mpr hω, hα_invol ω⟩)
      (fun ω _ ↦ (hcnt ω q).symm)
    rw [hα_invol ω]; exact hω

/-- Inversion preserves the cardinality of `avoidsSet n R`: `|S_n(R⁻¹)| = |S_n(R)|`. -/
theorem card_avoidsSet_inv (n : ℕ) (R : Set PatternPerm) :
    (avoidsSet n (_root_.PatternPerm.inv '' R)).card = (avoidsSet n R).card :=
  (card_and_totalPatternCount_dihedral_aux n _root_.PatternPerm.perm1 R Inv.inv
    _root_.PatternPerm.inv inv_inv _root_.PatternPerm.inv_inv mem_avoidsSet_inv_iff
    (fun ω p ↦ patternCount_inv p ω)).1

/-- Position reversal preserves the cardinality of `avoidsSet n R`: `|S_n(Rʳ)| = |S_n(R)|`. -/
theorem card_avoidsSet_reverse (n : ℕ) (R : Set PatternPerm) :
    (avoidsSet n (_root_.PatternPerm.reverse '' R)).card = (avoidsSet n R).card :=
  (card_and_totalPatternCount_dihedral_aux n _root_.PatternPerm.perm1 R (· * Fin.revPerm)
    _root_.PatternPerm.reverse mul_revPerm_mul_revPerm _root_.PatternPerm.reverse_reverse
    mem_avoidsSet_mul_revPerm_iff (fun ω p ↦ patternCount_mul_revPerm p ω)).1

/-- Value complementation preserves the cardinality of `avoidsSet n R`: `|S_n(Rᶜ)| = |S_n(R)|`. -/
theorem card_avoidsSet_complement (n : ℕ) (R : Set PatternPerm) :
    (avoidsSet n (_root_.PatternPerm.complement '' R)).card = (avoidsSet n R).card :=
  (card_and_totalPatternCount_dihedral_aux n _root_.PatternPerm.perm1 R (Fin.revPerm * ·)
    _root_.PatternPerm.complement revPerm_mul_revPerm_mul _root_.PatternPerm.complement_complement
    mem_avoidsSet_revPerm_mul_iff (fun ω p ↦ patternCount_revPerm_mul p ω)).1

/-- Reverse-complement preserves the cardinality of `avoidsSet n R`: `|S_n(Rʳᶜ)| = |S_n(R)|`. -/
theorem card_avoidsSet_revComplement (n : ℕ) (R : Set PatternPerm) :
    (avoidsSet n (_root_.PatternPerm.revComplement '' R)).card = (avoidsSet n R).card :=
  (card_and_totalPatternCount_dihedral_aux n _root_.PatternPerm.perm1 R
    (fun σ ↦ Fin.revPerm * σ * Fin.revPerm) _root_.PatternPerm.revComplement revComplement_invol
    _root_.PatternPerm.revComplement_revComplement mem_avoidsSet_revComplement_iff
    (fun ω p ↦ patternCount_revComplement p ω)).1

/-- Inversion transfers total pattern counts on avoidance classes:
`totalPatternCount q.inv (avoidsSet n (_root_.PatternPerm.inv '' R))` equals
`totalPatternCount q (avoidsSet n R)`. -/
theorem totalPatternCount_avoidsSet_inv (n : ℕ) (q : PatternPerm) (R : Set PatternPerm) :
    totalPatternCount q.inv (avoidsSet n (_root_.PatternPerm.inv '' R)) =
      totalPatternCount q (avoidsSet n R) :=
  (card_and_totalPatternCount_dihedral_aux n q R Inv.inv _root_.PatternPerm.inv inv_inv
    _root_.PatternPerm.inv_inv mem_avoidsSet_inv_iff (fun ω p ↦ patternCount_inv p ω)).2

/-- Reversal transfers total pattern counts on avoidance classes:
`totalPatternCount q.reverse (avoidsSet n (_root_.PatternPerm.reverse '' R))` equals
`totalPatternCount q (avoidsSet n R)`. -/
theorem totalPatternCount_avoidsSet_reverse (n : ℕ) (q : PatternPerm) (R : Set PatternPerm) :
    totalPatternCount q.reverse (avoidsSet n (_root_.PatternPerm.reverse '' R)) =
      totalPatternCount q (avoidsSet n R) :=
  (card_and_totalPatternCount_dihedral_aux n q R (· * Fin.revPerm) _root_.PatternPerm.reverse
    mul_revPerm_mul_revPerm _root_.PatternPerm.reverse_reverse mem_avoidsSet_mul_revPerm_iff
    (fun ω p ↦ patternCount_mul_revPerm p ω)).2

/-- Complement transfers total pattern counts on avoidance classes:
`totalPatternCount q.complement (avoidsSet n (_root_.PatternPerm.complement '' R))` equals
`totalPatternCount q (avoidsSet n R)`. -/
theorem totalPatternCount_avoidsSet_complement (n : ℕ) (q : PatternPerm) (R : Set PatternPerm) :
    totalPatternCount q.complement (avoidsSet n (_root_.PatternPerm.complement '' R)) =
      totalPatternCount q (avoidsSet n R) :=
  (card_and_totalPatternCount_dihedral_aux n q R (Fin.revPerm * ·) _root_.PatternPerm.complement
    revPerm_mul_revPerm_mul _root_.PatternPerm.complement_complement mem_avoidsSet_revPerm_mul_iff
    (fun ω p ↦ patternCount_revPerm_mul p ω)).2

/-- Reverse-complement transfers total pattern counts on avoidance classes:
`totalPatternCount q.revComplement (avoidsSet n (_root_.PatternPerm.revComplement '' R))` equals
`totalPatternCount q (avoidsSet n R)`. -/
theorem totalPatternCount_avoidsSet_revComplement (n : ℕ) (q : PatternPerm) (R : Set PatternPerm) :
    totalPatternCount q.revComplement (avoidsSet n (_root_.PatternPerm.revComplement '' R)) =
      totalPatternCount q (avoidsSet n R) :=
  (card_and_totalPatternCount_dihedral_aux n q R (fun σ ↦ Fin.revPerm * σ * Fin.revPerm)
    _root_.PatternPerm.revComplement revComplement_invol
    _root_.PatternPerm.revComplement_revComplement mem_avoidsSet_revComplement_iff
    (fun ω p ↦ patternCount_revComplement p ω)).2

end DihedralSymmetries

section ExtremalRecords

/-- Position `i` is a left-to-right maximum of `ω` when `ω j < ω i` for every `j < i`. -/
@[expose] def IsLTRMax {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → ω j < ω i

/-- Position `i` is a right-to-left maximum of `ω` when `ω j < ω i` for every `j > i`. -/
@[expose] def IsRTLMax {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, i < j → ω j < ω i

theorem isLTRMax_def {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsLTRMax ω i ↔ ∀ j : Fin n, j < i → ω j < ω i := Iff.rfl

@[grind =] theorem isLTRMax_iff {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsLTRMax ω i ↔ ∀ j : Fin n, j < i → ω j < ω i := Iff.rfl

theorem isRTLMax_def {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsRTLMax ω i ↔ ∀ j : Fin n, i < j → ω j < ω i := Iff.rfl

@[grind =] theorem isRTLMax_iff {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsRTLMax ω i ↔ ∀ j : Fin n, i < j → ω j < ω i := Iff.rfl

/-- Computable decidability of `PaperLib.Equiv.Perm.IsLTRMax` (providing `DecidablePred`). -/
instance instDecidablePredIsLTRMax {n : ℕ} (ω : Perm (Fin n)) :
    DecidablePred (IsLTRMax ω) :=
  fun i ↦ inferInstanceAs (Decidable (∀ j : Fin n, j < i → ω j < ω i))

/-- Computable decidability of `PaperLib.Equiv.Perm.IsRTLMax` (providing `DecidablePred`). -/
instance instDecidablePredIsRTLMax {n : ℕ} (ω : Perm (Fin n)) :
    DecidablePred (IsRTLMax ω) :=
  fun i ↦ inferInstanceAs (Decidable (∀ j : Fin n, i < j → ω j < ω i))

/-- Position `0` is always a left-to-right maximum when `n ≠ 0`. -/
theorem isLTRMax_zero {n : ℕ} [NeZero n] (ω : Perm (Fin n)) : IsLTRMax ω 0 :=
  fun j hj ↦ absurd hj (Fin.not_lt_zero j)

/-- Position `⟨0, hn⟩` is always a left-to-right maximum when `0 < n`. -/
theorem isLTRMax_zero_of_pos {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) :
    IsLTRMax ω ⟨0, hn⟩ :=
  fun j hj ↦ absurd hj (Nat.not_lt_zero j.val)

/-- The last position `Fin.last n` is always a right-to-left maximum of `ω : Perm (Fin (n + 1))`.
-/
theorem isRTLMax_last {n : ℕ} (ω : Perm (Fin (n + 1))) : IsRTLMax ω (Fin.last n) :=
  fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))

/-- Any position whose value bounds all entries of `ω` is a left-to-right maximum. -/
theorem isLTRMax_of_forall_le {n : ℕ} (ω : Perm (Fin n)) {i : Fin n}
    (h : ∀ j : Fin n, ω j ≤ ω i) : IsLTRMax ω i :=
  fun j hj ↦ lt_of_le_of_ne (h j) (ω.injective.ne hj.ne)

/-- Any position whose value bounds all entries of `ω` is a right-to-left maximum. -/
theorem isRTLMax_of_forall_le {n : ℕ} (ω : Perm (Fin n)) {i : Fin n}
    (h : ∀ j : Fin n, ω j ≤ ω i) : IsRTLMax ω i :=
  fun j hj ↦ lt_of_le_of_ne (h j) (ω.injective.ne hj.ne')

/-- The position `ω.symm (Fin.last n)` of the maximum entry is always a left-to-right maximum. -/
theorem isLTRMax_max_pos {n : ℕ} (ω : Perm (Fin (n + 1))) :
    IsLTRMax ω (ω.symm (Fin.last n)) :=
  isLTRMax_of_forall_le ω fun j ↦ by simp [Fin.le_last]

/-- The position `ω.symm (Fin.last n)` of the maximum entry is always a right-to-left maximum. -/
theorem isRTLMax_max_pos {n : ℕ} (ω : Perm (Fin (n + 1))) :
    IsRTLMax ω (ω.symm (Fin.last n)) :=
  isRTLMax_of_forall_le ω fun j ↦ by simp [Fin.le_last]

/-- Reversal exchanges left-to-right maxima and right-to-left maxima. -/
theorem isLTRMax_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsLTRMax (ω * Fin.revPerm) i ↔ IsRTLMax ω i.rev := by
  simp only [isLTRMax_iff, isRTLMax_iff, mul_apply, Fin.revPerm_apply]
  exact ⟨fun h j hj ↦ by simpa [Fin.rev_rev] using h j.rev (Fin.rev_lt_rev.mp (by simpa using hj)),
    fun h j hj ↦ h j.rev (Fin.rev_lt_rev.mpr hj)⟩

/-- Reversal exchanges right-to-left maxima and left-to-right maxima. -/
theorem isRTLMax_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    IsRTLMax (ω * Fin.revPerm) i ↔ IsLTRMax ω i.rev := by
  simp only [isRTLMax_iff, isLTRMax_iff, mul_apply, Fin.revPerm_apply]
  exact ⟨fun h j hj ↦ by simpa [Fin.rev_rev] using h j.rev (Fin.rev_lt_rev.mp (by simpa using hj)),
    fun h j hj ↦ h j.rev (Fin.rev_lt_rev.mpr hj)⟩

end ExtremalRecords

section Witnesses

/-- Concrete `n = 3` witnesses (`213 = swap 0 1` and `231 = swap 0 1 * swap 1 2`) for
`patternCount`, `avoidsSet`, `IsLTRMax`, and `IsRTLMax`. -/
private theorem ppc_witnesses_fin3 :
    Equiv.swap (0 : Fin 3) 1 = _root_.PatternPerm.perm213.perm ∧
      (Equiv.swap (0 : Fin 3) 1) ∈
        avoidsSet 3 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm231} ∧
      patternCount _root_.PatternPerm.perm213 (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      patternCount _root_.PatternPerm.perm123 (Equiv.swap (0 : Fin 3) 1) = 0 ∧
      IsLTRMax (Equiv.swap (0 : Fin 3) 1) 0 ∧
      ¬ IsLTRMax (Equiv.swap (0 : Fin 3) 1) 1 ∧
      IsLTRMax (Equiv.swap (0 : Fin 3) 1) 2 ∧
      ¬ IsRTLMax (Equiv.swap (0 : Fin 3) 1) 0 ∧
      IsRTLMax (Equiv.swap (0 : Fin 3) 1) 2 ∧
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = _root_.PatternPerm.perm231.perm ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∈
        avoidsSet 3 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm312} ∧
      patternCount _root_.PatternPerm.perm231 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 ∧
      IsRTLMax (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1 := by
  refine ⟨by ext i; fin_cases i <;> decide, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by ext i; fin_cases i <;> decide, ?_, by decide, by decide⟩ <;>
  · rw [mem_avoidsSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    decide

/-- Concrete `n = 3` avoidance-set and total-pattern-count witnesses. -/
private theorem ppc_totalPatternCount_witnesses_fin3 :
    (avoidsSet 3 {_root_.PatternPerm.perm132}).card = 5 ∧
      totalPatternCount _root_.PatternPerm.perm123
        (avoidsSet 3 {_root_.PatternPerm.perm132}) = 1 ∧
      totalPatternCount _root_.PatternPerm.perm132
        (avoidsSet 3 {_root_.PatternPerm.perm132}) = 0 ∧
      totalPatternCount _root_.PatternPerm.perm213
        (avoidsSet 3 {_root_.PatternPerm.perm132}) = 1 ∧
      (avoidsSet 3 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm231}).card = 4 ∧
      totalPatternCount _root_.PatternPerm.perm213
        (avoidsSet 3 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm231}) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_pair]; decide
  · rw [avoidsSet_pair]; decide

/-- Concrete `n = 4` witness (`3412 = swap 0 2 * swap 1 3`) for `patternCount`, `IsLTRMax`, and
`IsRTLMax`, together with `S_4(132)` and `S_4(132, 231)` cardinalities and total pattern counts.
-/
private theorem ppc_witnesses_fin4 :
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 = _root_.PatternPerm.perm3412.perm ∧
      patternCount _root_.PatternPerm.perm231 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 2 ∧
      patternCount _root_.PatternPerm.perm312 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 2 ∧
      patternCount _root_.PatternPerm.perm123 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) = 0 ∧
      IsLTRMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 0 ∧
      IsLTRMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 1 ∧
      ¬ IsLTRMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 2 ∧
      ¬ IsRTLMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 0 ∧
      IsRTLMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 1 ∧
      IsRTLMax (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) 3 ∧
      (avoidsSet 4 {_root_.PatternPerm.perm132}).card = 14 ∧
      totalPatternCount _root_.PatternPerm.perm123
        (avoidsSet 4 {_root_.PatternPerm.perm132}) = 10 ∧
      (avoidsSet 4 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm231}).card = 8 ∧
      totalPatternCount _root_.PatternPerm.perm213
        (avoidsSet 4 {_root_.PatternPerm.perm132, _root_.PatternPerm.perm231}) = 8 := by
  refine ⟨by ext i; fin_cases i <;> decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_pair]; decide
  · rw [avoidsSet_pair]; decide

/-- Zero-length boundary witness: `patternCount` vanishes and `avoidsSet 0 {perm132}` has
cardinality `1`. -/
private theorem ppc_witness_fin0 :
    patternCount _root_.PatternPerm.perm1 (1 : Perm (Fin 0)) = 0 ∧
      patternCount _root_.PatternPerm.perm132 (1 : Perm (Fin 0)) = 0 ∧
      (avoidsSet 0 {_root_.PatternPerm.perm132}).card = 1 ∧
      totalPatternCount _root_.PatternPerm.perm132
        (avoidsSet 0 {_root_.PatternPerm.perm132}) = 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [avoidsSet_singleton]; decide
  · rw [avoidsSet_singleton]; decide

end Witnesses

end PaperLib.Equiv.Perm
