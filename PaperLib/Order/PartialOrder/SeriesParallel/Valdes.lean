module

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Valdes's Characterization of Series–Parallel Posets

Characterization of finite nonempty series–parallel posets as precisely the $N$-free posets
(Valdes's theorem): every nontrivial finite $N$-free poset is either disjoint-union decomposable
or ordinal-sum decomposable (`PaperLib.Order.isSum_or_isOrdinalSum_of_isNFree`), whence strong
induction on cardinality shows every nonempty finite $N$-free poset is series–parallel
(`PaperLib.Order.isSeriesParallel_of_isNFree`), yielding the full equivalence
`PaperLib.Order.isNFree_iff_isSeriesParallel`. We also prove that every nontrivial series–parallel
poset is disjoint-union or ordinal-sum decomposable directly by structural induction
(`PaperLib.Order.IsSeriesParallel.exists_sum_or_sumLex_of_nontrivial`), that every series–parallel
poset is finite (`PaperLib.Order.IsSeriesParallel.finite`), and concrete separation and sharpness
witnesses on `Fin 2`, `PaperLib.Order.AntichainPoset (Fin 2)`, `Finset (Fin 2)`, `Finset (Fin 3)`,
`PaperLib.Order.NPoset`, `ℕ`, and `Empty`.

## Main results

- `PaperLib.Order.isSum_or_isOrdinalSum_of_isNFree`: Valdes decomposition lemma for nontrivial
  finite $N$-free posets.
- `PaperLib.Order.isSeriesParallel_of_isNFree`: strong-induction construction showing finite
  nonempty $N$-free posets are series–parallel.
- `PaperLib.Order.isNFree_iff_isSeriesParallel`: Valdes's characterization
  `IsNFree P ↔ IsSeriesParallel P` for finite nonempty posets.
- `PaperLib.Order.IsSeriesParallel.exists_sum_or_sumLex_of_nontrivial`: structural-induction
  decomposability of nontrivial series–parallel posets.
- `PaperLib.Order.IsSeriesParallel.finite`: finiteness of series–parallel posets.
- Positive, negative, and hypothesis-sharpness witnesses: `PaperLib.Order.isNFree_finset_fin_two`,
  `PaperLib.Order.isSeriesParallel_finset_fin_two`,
  `PaperLib.Order.isOrdinalSumDecomposable_finset_fin_two`,
  `PaperLib.Order.not_isNFree_finset_fin_three`,
  `PaperLib.Order.not_isSeriesParallel_finset_fin_three`,
  `PaperLib.Order.isNFree_of_linearOrder`,
  `PaperLib.Order.isNFree_nat_and_not_isSeriesParallel`,
  `PaperLib.Order.isNFree_empty_and_not_isSeriesParallel`,
  `PaperLib.Order.valdes_witness_fin_two`, `PaperLib.Order.valdes_witness_antichain_fin_two`,
  `PaperLib.Order.valdes_witness_nPoset`, `PaperLib.Order.valdes_witness_finset_fin_two`.

## References

- J. Valdes, R. E. Tarjan, and E. L. Lawler, *The Recognition of Series Parallel Digraphs*,
  SIAM J. Comput. 11 (1982), no. 2, 298–313 (preliminary version in STOC 1979).
  DOI: `10.1137/0211023`.
- R. H. Möhring, *Computationally Tractable Classes of Ordered Sets*, in: I. Rival (ed.),
  *Algorithms and Order*, NATO ASI Series C 255, Kluwer, 1989, pp. 105–193.
  DOI: `10.1007/978-94-009-2639-4_4`.
- A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*,
  SIAM Monographs on Discrete Mathematics and Applications, 1999.
  DOI: `10.1137/1.9780898719796`.
-/

public section

universe u

namespace PaperLib.Order

section ValdesDecomposition

private lemma exists_le_isMax {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    ∃ m : P, x ≤ m ∧ IsMax m := by
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ : P ↦ True) x trivial
  exact ⟨m, hxm, maximal_true.mp hm⟩

private def nPosetEmbeddingOfMaximal {P : Type*} [PartialOrder P] {p₀ p₁ p₂ p₃ : P}
    (h02 : p₀ ≤ p₂) (h12 : p₁ ≤ p₂) (h13 : p₁ ≤ p₃) (hm2 : IsMax p₂) (hm3 : IsMax p₃)
    (hn03 : ¬ p₀ ≤ p₃) (hn10 : ¬ p₁ ≤ p₀) : NPoset ↪o P := by
  let f : NPoset → P := fun z ↦ match z.val with
    | 0 => p₀
    | 1 => p₁
    | 2 => p₂
    | 3 => p₃
  have hrel : ∀ x y : NPoset, f x ≤ f y ↔ x ≤ y := by
    rintro ⟨i⟩ ⟨j⟩
    have hn23 : p₂ ≠ p₃ := fun h ↦ hn03 (h ▸ h02)
    have hn01 : ¬ p₀ ≤ p₁ := fun h ↦ hn03 (h.trans h13)
    have hn20 : ¬ p₂ ≤ p₀ := fun h ↦ hn10 (h12.trans h)
    have hn21 : ¬ p₂ ≤ p₁ := fun h ↦ hn23 (hm2.eq_of_le (h.trans h13))
    have hn23_le : ¬ p₂ ≤ p₃ := fun h ↦ hn23 (hm2.eq_of_le h)
    have hn30 : ¬ p₃ ≤ p₀ := fun h ↦ hn23 (hm3.eq_of_ge (h.trans h02))
    have hn31 : ¬ p₃ ≤ p₁ := fun h ↦ hn23 (hm3.eq_of_ge (h.trans h12))
    have hn32 : ¬ p₃ ≤ p₂ := fun h ↦ hn23 (hm3.eq_of_ge h)
    fin_cases i <;> fin_cases j
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_false hn01 NPoset.not_of_zero_le_one
    · exact iff_of_true h02 NPoset.of_zero_le_two
    · exact iff_of_false hn03 NPoset.not_of_zero_le_three
    · exact iff_of_false hn10 NPoset.not_of_one_le_zero
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true h12 NPoset.of_one_le_two
    · exact iff_of_true h13 NPoset.of_one_le_three
    · exact iff_of_false hn20 (by decide)
    · exact iff_of_false hn21 (by decide)
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_false hn23_le (by decide)
    · exact iff_of_false hn30 (by decide)
    · exact iff_of_false hn31 (by decide)
    · exact iff_of_false hn32 (by decide)
    · exact iff_of_true le_rfl le_rfl
  exact ⟨⟨f, fun x y h ↦ le_antisymm ((hrel x y).mp h.le) ((hrel y x).mp h.ge)⟩,
    fun {x y} ↦ hrel x y⟩

/-- Every nontrivial finite $N$-free poset is either disjoint-union decomposable or ordinal-sum
decomposable (Valdes's decomposition lemma). -/
theorem isSum_or_isOrdinalSum_of_isNFree {P : Type u} [PartialOrder P] [Finite P] [Nontrivial P]
    (hP : IsNFree P) : IsSumDecomposable P ∨ IsOrdinalSumDecomposable P := by
  by_cases hsum : IsSumDecomposable P
  · exact Or.inl hsum
  · right
    classical
    have instFin : Fintype P := Fintype.ofFinite P
    by_cases htwo : ∃ m₁ m₂ : P, IsMax m₁ ∧ IsMax m₂ ∧ m₁ ≠ m₂
    · let S : P → Finset P := fun z ↦ Finset.univ.filter (fun m : P ↦ IsMax m ∧ z ≤ m)
      have hS_anti : ∀ ⦃u v : P⦄, u ≤ v → S v ⊆ S u := fun u v huv m hm ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact ⟨hm.1, huv.trans hm.2⟩
      let L : Set P := {x : P | ∀ m : P, IsMax m → x ≤ m}
      have hL_ne : L.Nonempty := by
        obtain ⟨x, -, hx_max⟩ :=
          Finset.exists_max_image (Finset.univ : Finset P) (fun z ↦ (S z).card)
            Finset.univ_nonempty
        refine ⟨x, fun m hm ↦ ?_⟩
        by_contra hnxm
        let D : Set P := {w : P | S w ⊆ S x}
        have hxD : x ∈ D := Finset.Subset.rfl
        have hmD : m ∉ D := fun hsub ↦ by
          have hmm : m ∈ S m := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hm, le_rfl⟩
          have hmx : m ∈ S x := hsub hmm
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmx
          exact hnxm hmx.2
        have hcomp : ∃ u ∈ D, ∃ v ∉ D, u ≤ v ∨ v ≤ u := by
          by_contra hnone
          push Not at hnone
          exact hsum ⟨D, ⟨x, hxD⟩, ⟨m, hmD⟩, hnone⟩
        obtain ⟨u, huD, v, hvD, huv⟩ := hcomp
        have hvu : v ≤ u := huv.resolve_left fun hle ↦ hvD (fun w hw ↦ huD (hS_anti hle hw))
        obtain ⟨m₁, hum₁, hm₁⟩ := exists_le_isMax u
        have hm₁Sx : m₁ ∈ S x := huD (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hm₁, hum₁⟩)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁Sx
        have hm₂_ex : ∃ m₂ ∈ S v, m₂ ∉ S x := by
          by_contra hnone
          push Not at hnone
          exact hvD hnone
        obtain ⟨m₂, hm₂_mem, hm₂nSx⟩ := hm₂_ex
        have hm₂Sv : IsMax m₂ ∧ v ≤ m₂ := by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hm₂_mem
        have hnxm₂ : ¬ x ≤ m₂ := fun hle ↦ hm₂nSx (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hm₂Sv.1, hle⟩)
        have hnvx : ¬ v ≤ x := fun hle ↦ by
          have hsub : S x ⊂ S v := Finset.ssubset_iff_subset_ne.mpr
            ⟨hS_anti hle, fun heq ↦ hm₂nSx (heq ▸ hm₂_mem)⟩
          exact (Finset.card_lt_card hsub).not_ge (hx_max v (Finset.mem_univ v))
        exact (isNFree_iff.mp hP).false (nPosetEmbeddingOfMaximal hm₁Sx.2 (hvu.trans hum₁)
          hm₂Sv.2 hm₁Sx.1 hm₂Sv.1 hnxm₂ hnvx)
      have hLc_ne : Lᶜ.Nonempty := by
        obtain ⟨m₁, m₂, hm₁, hm₂, hne⟩ := htwo
        exact ⟨m₁, fun hm₁L ↦ hne (hm₁.eq_of_le (hm₁L m₂ hm₂))⟩
      refine ⟨L, hL_ne, hLc_ne, fun a ha b hb ↦ ?_⟩
      by_contra hnab
      have hb_not_all : ¬ ∀ m : P, IsMax m → b ≤ m := hb
      push Not at hb_not_all
      obtain ⟨m₂, hm₂, hnbm₂⟩ := hb_not_all
      obtain ⟨m₁, hbm₁, hm₁⟩ := exists_le_isMax b
      exact (isNFree_iff.mp hP).false (nPosetEmbeddingOfMaximal hbm₁ (ha m₁ hm₁) (ha m₂ hm₂)
        hm₁ hm₂ hnbm₂ hnab)
    · push Not at htwo
      obtain ⟨a₀⟩ := (inferInstance : Nonempty P)
      obtain ⟨m₀, _, hm₀⟩ := exists_le_isMax a₀
      have htop : ∀ x : P, x ≤ m₀ := fun x ↦ by
        obtain ⟨m, hxm, hm⟩ := exists_le_isMax x
        exact (htwo m m₀ hm hm₀) ▸ hxm
      obtain ⟨a₁, ha₁⟩ := exists_ne m₀
      exact ⟨{x : P | x ≠ m₀}, ⟨a₁, ha₁⟩, ⟨m₀, fun h ↦ h rfl⟩, fun a _ b hb ↦ by
        have hbm : b = m₀ := by_contra fun hne ↦ hb hne
        exact hbm ▸ htop a⟩

end ValdesDecomposition

section ValdesTheorem

/-- Every finite nonempty $N$-free partial order is series–parallel (Valdes's theorem, sufficiency
direction). -/
theorem isSeriesParallel_of_isNFree {P : Type u} [PartialOrder P] [Finite P] [Nonempty P]
    (hP : IsNFree P) : IsSeriesParallel P := by
  suffices h : ∀ (n : ℕ) (Q : Type u) [PartialOrder Q] [Finite Q] [Nonempty Q],
      Nat.card Q = n → IsNFree Q → IsSeriesParallel Q from
    h (Nat.card P) P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ _ hcard hQ
    have hpos : 0 < Nat.card Q := Nat.card_pos
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hgt
    · omega
    · obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp hcard
      let u : Unique Q := Classical.choice (unique_iff_subsingleton_and_nonempty Q |>.mpr
        ⟨hsub, hne⟩)
      exact @IsSeriesParallel.of_unique Q _ u
    · have hnotSub : ¬ Subsingleton Q := fun _ ↦ (Nat.card_unique (α := Q)).not_gt (hcard ▸ hgt)
      have hnt : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hnotSub
      rcases @isSum_or_isOrdinalSum_of_isNFree Q _ _ hnt hQ with hsum | hlex
      · obtain ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcl⟩ := isSumDecomposable_iff.mp hsum
        let A := ↥s
        let B := ↥(sᶜ : Set Q)
        have hneA : Nonempty A := ⟨⟨a, ha⟩⟩
        have hneB : Nonempty B := ⟨⟨b, hb⟩⟩
        have hcard_eq : Nat.card A + Nat.card B = n := by
          rw [← Nat.card_sum, ← Nat.card_congr (orderIsoSumOfClopen s hcl).toEquiv, hcard]
        have hcardA : Nat.card A < n := by
          have hposB : 0 < Nat.card B := @Nat.card_pos B hneB inferInstance
          omega
        have hcardB : Nat.card B < n := by
          have hposA : 0 < Nat.card A := @Nat.card_pos A hneA inferInstance
          omega
        have hNA : IsNFree A := hQ.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))
        have hNB : IsNFree B := hQ.of_orderEmbedding (OrderEmbedding.subtype (· ∈ sᶜ))
        have hspA : IsSeriesParallel A := @ih (Nat.card A) hcardA A _ _ hneA rfl hNA
        have hspB : IsSeriesParallel B := @ih (Nat.card B) hcardB B _ _ hneB rfl hNB
        exact IsSumOrdinalGenerated.iso (hspA.sum hspB) ⟨(orderIsoSumOfClopen s hcl).symm⟩
      · obtain ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcut⟩ := isOrdinalSumDecomposable_iff.mp hlex
        let A := ↥s
        let B := ↥(sᶜ : Set Q)
        have hneA : Nonempty A := ⟨⟨a, ha⟩⟩
        have hneB : Nonempty B := ⟨⟨b, hb⟩⟩
        have hcard_eq : Nat.card A + Nat.card B = n := by
          rw [← Nat.card_sum,
            ← Nat.card_congr ((orderIsoSumLexOfCut s hcut).toEquiv.trans ofLex), hcard]
        have hcardA : Nat.card A < n := by
          have hposB : 0 < Nat.card B := @Nat.card_pos B hneB inferInstance
          omega
        have hcardB : Nat.card B < n := by
          have hposA : 0 < Nat.card A := @Nat.card_pos A hneA inferInstance
          omega
        have hNA : IsNFree A := hQ.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))
        have hNB : IsNFree B := hQ.of_orderEmbedding (OrderEmbedding.subtype (· ∈ sᶜ))
        have hspA : IsSeriesParallel A := @ih (Nat.card A) hcardA A _ _ hneA rfl hNA
        have hspB : IsSeriesParallel B := @ih (Nat.card B) hcardB B _ _ hneB rfl hNB
        exact IsSumOrdinalGenerated.iso (hspA.sumLex hspB) ⟨(orderIsoSumLexOfCut s hcut).symm⟩

/-- **Valdes's Theorem**: a finite nonempty partially ordered set is $N$-free iff it is
series–parallel. -/
theorem isNFree_iff_isSeriesParallel {P : Type u} [PartialOrder P] [Finite P] [Nonempty P] :
    IsNFree P ↔ IsSeriesParallel P :=
  ⟨isSeriesParallel_of_isNFree, IsSeriesParallel.isNFree⟩

/-- Every nontrivial series–parallel poset is either disjoint-union decomposable or ordinal-sum
decomposable, proved directly by structural induction. -/
theorem IsSeriesParallel.exists_sum_or_sumLex_of_nontrivial {P : Type u} [PartialOrder P]
    [Nontrivial P] (hP : IsSeriesParallel P) :
    IsSumDecomposable P ∨ IsOrdinalSumDecomposable P := by
  have hgen : ∀ {Q : Type u} [PartialOrder Q],
      IsSeriesParallel Q → Nontrivial Q → IsSumDecomposable Q ∨ IsOrdinalSumDecomposable Q := by
    intro Q _ hQ
    rw [isSeriesParallel_iff] at hQ
    induction hQ with
    | of hunit =>
      intro hnt
      obtain ⟨e⟩ := hunit
      obtain ⟨a, b, hab⟩ := @exists_pair_ne _ hnt
      exact absurd (e.injective (Subsingleton.elim _ _)) hab
    | iso _ hiso ih =>
      intro hnt
      obtain ⟨e⟩ := hiso
      exact (ih e.symm.injective.nontrivial).imp
        (fun h ↦ (isSumDecomposable_congr e).mp h)
        (fun h ↦ (isOrdinalSumDecomposable_congr e).mp h)
    | sum hA hB =>
      intro _
      exact Or.inl (@isSumDecomposable_sum _ _ _ _
        (IsSeriesParallel.nonempty hA) (IsSeriesParallel.nonempty hB))
    | sumLex hA hB =>
      intro _
      exact Or.inr (@isOrdinalSumDecomposable_sumLex _ _ _ _
        (IsSeriesParallel.nonempty hA) (IsSeriesParallel.nonempty hB))
  exact hgen hP ‹Nontrivial P›

/-- Every series–parallel poset generated from `PUnit` is finite. -/
theorem IsSeriesParallel.finite {P : Type u} [PartialOrder P] (hP : IsSeriesParallel P) :
    Finite P := by
  rw [isSeriesParallel_iff] at hP
  induction hP with
  | of hgen => obtain ⟨e⟩ := hgen; exact Finite.of_equiv PUnit.{1} e.symm.toEquiv
  | iso _ hiso ih => obtain ⟨e⟩ := hiso; exact @Finite.of_equiv _ _ ih e.toEquiv
  | sum _ _ ih₁ ih₂ =>
    exact have := @Fintype.ofFinite _ ih₁; have := @Fintype.ofFinite _ ih₂; inferInstance
  | sumLex _ _ ih₁ ih₂ =>
    exact have := @Fintype.ofFinite _ ih₁; have := @Fintype.ofFinite _ ih₂
      Finite.of_equiv _ toLex

end ValdesTheorem

section Witnesses

/-- Every linear order is $N$-free. -/
theorem isNFree_of_linearOrder (P : Type*) [LinearOrder P] : IsNFree P := by
  rw [isNFree_iff]
  refine ⟨fun f ↦ (le_total (f (NPoset.of 0)) (f (NPoset.of 1))).elim ?_ ?_⟩
  · intro h; exact NPoset.not_of_zero_le_one (f.le_iff_le.mp h)
  · intro h; exact NPoset.not_of_one_le_zero (f.le_iff_le.mp h)

/-- The Boolean lattice `Finset (Fin 2)` is $N$-free. -/
theorem isNFree_finset_fin_two : IsNFree (Finset (Fin 2)) := by
  rw [isNFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hs1 : f (NPoset.of 1) ≠ ∅ := by
    intro h
    have h10 : f (NPoset.of 1) ≤ f (NPoset.of 0) := by rw [h]; exact Finset.empty_subset _
    exact NPoset.not_of_one_le_zero (f.le_iff_le.mp h10)
  have hcard1 : 0 < (f (NPoset.of 1)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs1)
  have h12 : f (NPoset.of 1) < f (NPoset.of 2) :=
    f.lt_iff_lt.mpr (lt_of_le_of_ne NPoset.of_one_le_two (by decide))
  have h13 : f (NPoset.of 1) < f (NPoset.of 3) :=
    f.lt_iff_lt.mpr (lt_of_le_of_ne NPoset.of_one_le_three (by decide))
  have hcard2 : 2 ≤ (f (NPoset.of 2)).card := by
    have := Finset.card_lt_card h12; omega
  have hcard3 : 2 ≤ (f (NPoset.of 3)).card := by
    have := Finset.card_lt_card h13; omega
  have heq2 : f (NPoset.of 2) = Finset.univ := Finset.eq_univ_of_card _
    ((Finset.card_le_univ _).antisymm (by rw [Fintype.card_fin]; exact hcard2))
  have heq3 : f (NPoset.of 3) = Finset.univ := Finset.eq_univ_of_card _
    ((Finset.card_le_univ _).antisymm (by rw [Fintype.card_fin]; exact hcard3))
  have hinj : NPoset.of 2 = NPoset.of 3 := f.injective (heq2.trans heq3.symm)
  exact (by decide : NPoset.of 2 ≠ NPoset.of 3) hinj

/-- By Valdes's theorem, `Finset (Fin 2)` is series–parallel despite containing a $B_2$ diamond. -/
theorem isSeriesParallel_finset_fin_two : IsSeriesParallel (Finset (Fin 2)) :=
  isSeriesParallel_of_isNFree isNFree_finset_fin_two

/-- `Finset (Fin 2)` is ordinal-sum decomposable via the bottom cut `{∅}`. -/
theorem isOrdinalSumDecomposable_finset_fin_two : IsOrdinalSumDecomposable (Finset (Fin 2)) := by
  rw [isOrdinalSumDecomposable_iff]
  refine ⟨{∅}, ⟨∅, rfl⟩, ⟨Finset.univ, by decide⟩, fun a ha b _ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp ha]
  exact Finset.empty_subset b

/-- The Boolean lattice `Finset (Fin 3)` embeds `PaperLib.Order.NPoset` (`0 ↦ {0}`, `1 ↦ {1}`,
`2 ↦ {0, 1}`, `3 ↦ {1, 2}`), hence is not $N$-free. -/
theorem not_isNFree_finset_fin_three : ¬ IsNFree (Finset (Fin 3)) := by
  rw [isNFree_iff, not_isEmpty_iff]
  let g : NPoset → Finset (Fin 3) := fun z ↦ match z.val with
    | 0 => {0}
    | 1 => {1}
    | 2 => {0, 1}
    | 3 => {1, 2}
  have hrel : ∀ x y : NPoset, g x ≤ g y ↔ x ≤ y := by
    rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨⟨⟨g, fun x y h ↦ le_antisymm ((hrel x y).mp h.le) ((hrel y x).mp h.ge)⟩,
    fun {x y} ↦ hrel x y⟩⟩

/-- By `PaperLib.Order.IsSeriesParallel.isNFree`, `Finset (Fin 3)` is not series–parallel. -/
theorem not_isSeriesParallel_finset_fin_three : ¬ IsSeriesParallel (Finset (Fin 3)) :=
  fun h ↦ not_isNFree_finset_fin_three h.isNFree

/-- Sharpness of `[Finite P]` in `PaperLib.Order.isSeriesParallel_of_isNFree`: `ℕ` is $N$-free
(and nontrivial) yet not series–parallel. -/
theorem isNFree_nat_and_not_isSeriesParallel : IsNFree ℕ ∧ ¬ IsSeriesParallel ℕ :=
  ⟨isNFree_of_linearOrder ℕ, fun h ↦ @not_finite ℕ inferInstance h.finite⟩

/-- Sharpness of `[Nonempty P]` in `PaperLib.Order.isSeriesParallel_of_isNFree`: `Empty` is
finite and $N$-free yet not series–parallel. -/
theorem isNFree_empty_and_not_isSeriesParallel : IsNFree Empty ∧ ¬ IsSeriesParallel Empty :=
  ⟨isNFree_iff.mpr ⟨fun f ↦ (f (NPoset.of 0)).elim⟩, fun h ↦ h.nonempty.elim Empty.elim⟩

/-- Nontrivial positive witness for Valdes's theorem (`Fin 2`): ordinal-sum decomposable and
disjoint-union indecomposable. -/
theorem valdes_witness_fin_two :
    Nontrivial (Fin 2) ∧ IsNFree (Fin 2) ∧ IsSeriesParallel (Fin 2) ∧
      IsOrdinalSumDecomposable (Fin 2) ∧ ¬ IsSumDecomposable (Fin 2) :=
  ⟨inferInstance, (isSeriesParallel_fin_succ 1).isNFree, isSeriesParallel_fin_succ 1,
    exists_nontrivial_isOrdinalSumDecomposable.2,
    fun hsum ↦ by
      obtain ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcl⟩ := isSumDecomposable_iff.mp hsum
      have h01 : (0 : Fin 2) ≤ 1 := by decide
      have h0mem : (0 : Fin 2) ∈ s ↔ (1 : Fin 2) ∈ s :=
        ⟨fun h0 ↦ by_contra fun h1 ↦ (hcl _ h0 _ h1).1 h01,
         fun h1 ↦ by_contra fun h0 ↦ (hcl _ h1 _ h0).2 h01⟩
      fin_cases a <;> fin_cases b <;>
        [exact hb ha; exact hb (h0mem.mp ha); exact hb (h0mem.mpr ha); exact hb ha]⟩

/-- Nontrivial positive witness for Valdes's theorem (`AntichainPoset (Fin 2)`): disjoint-union
decomposable and ordinal-sum indecomposable. -/
theorem valdes_witness_antichain_fin_two :
    Nontrivial (AntichainPoset (Fin 2)) ∧ IsNFree (AntichainPoset (Fin 2)) ∧
      IsSeriesParallel (AntichainPoset (Fin 2)) ∧
      IsSumDecomposable (AntichainPoset (Fin 2)) ∧
      ¬ IsOrdinalSumDecomposable (AntichainPoset (Fin 2)) :=
  let hsp := isSeriesParallel_antichainPoset_fin 1
  ⟨inferInstance, hsp.isNFree, hsp, AntichainPoset.isSumDecomposable,
    AntichainPoset.not_isOrdinalSumDecomposable⟩

/-- Nontrivial negative witness for Valdes's theorem (`PaperLib.Order.NPoset`): neither $N$-free,
series–parallel, disjoint-union decomposable, nor ordinal-sum decomposable. -/
theorem valdes_witness_nPoset :
    Nontrivial NPoset ∧ ¬ IsNFree NPoset ∧ ¬ IsSeriesParallel NPoset ∧
      ¬ IsSumDecomposable NPoset ∧ ¬ IsOrdinalSumDecomposable NPoset :=
  ⟨inferInstance, not_isNFree_nPoset, not_isSeriesParallel_nPoset,
    not_isSumDecomposable_nPoset, not_isOrdinalSumDecomposable_nPoset⟩

/-- Nontrivial separating witness (`Finset (Fin 2)`): $N$-free and series–parallel (with an ordinal
cut) while containing a $B_2$-pattern. -/
theorem valdes_witness_finset_fin_two :
    Nontrivial (Finset (Fin 2)) ∧ IsNFree (Finset (Fin 2)) ∧ IsSeriesParallel (Finset (Fin 2)) ∧
      IsOrdinalSumDecomposable (Finset (Fin 2)) ∧ HasB2Pattern (Finset (Fin 2)) :=
  ⟨inferInstance, isNFree_finset_fin_two, isSeriesParallel_finset_fin_two,
    isOrdinalSumDecomposable_finset_fin_two, hasB2Pattern_finset_fin_two⟩

end Witnesses

end PaperLib.Order
