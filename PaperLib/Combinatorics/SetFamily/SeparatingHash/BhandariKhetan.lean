module

public import PaperLib.Combinatorics.SetFamily.SeparatingHash.Trifference

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# The Bhandari--Khetan Polynomial Improvement for Ternary Trifference Codes

This module establishes the Bhandari--Khetan (2025) polynomial improvement over the Körner upper
bound $T(n) \le c \cdot (3/2)^n$ for ternary perfect $3$-hash (trifferent) codes, together with
its generalized $m$-trifference corollary:

1. Restricting via the $S$-set translation averaging bound
   (`PaperLib.HashFamily.trifferentNumber_div_pow_le_trifferentNumberWithin_div_card`) to ternary
   words having exactly two coordinates equal to $2$ in the left half and two in the right half
   reduces the code size to at most twice the edge count of a bipartite graph whose left and right
   vertex classes have size $\binom{\lfloor n / 2 \rfloor}{2}$ and
   $\binom{\lceil n / 2 \rceil}{2}$.
2. Because any $K_{5, 3^{50} + 1}$ subgraph forces five left pairs with identical coordinates on all
   rows of the left $2$-element supports together with two left rows having identical values outside
   a small difference set, any $1$-trifferent subcode of this shell induces a
   $K_{5, 3^{50} + 1}$-free bipartite graph.
3. Applying the asymmetric Kővári--Sós--Turán theorem
   (`SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph`) yields $T(n, 1) \le c \cdot
   n^{-2/5} (3/2)^n$ for all $n \ge 1$, and puncturing $m - 1$ times yields
   $T(n, m) \le c \cdot (n - m + 1)^{-2/5} (3/2)^{n - m}$ for all $1 \le m \le n$.

## Main results

* `PaperLib.HashFamily.exists_trifferentNumber_one_le_rpow_mul_pow`: Bhandari--Khetan upper bound
  `T(n, 1) ≤ c · n^(-2/5) · (3/2)^n` for all `n ≥ 1`.
* `PaperLib.HashFamily.exists_trifferentNumber_le_rpow_mul_pow`: generalized `m`-trifference
  corollary `T(n, m) ≤ c · (n - m + 1)^(-2/5) · (3/2)^(n - m)` for all `1 ≤ m ≤ n`.

## References

* S. Bhandari and A. Khetan, *Improved Upper Bound for the Size of a Trifferent Code*,
  Combinatorica (2024), doi:10.1007/s00493-024-00130-2.
* J. Körner and K. Marton, *New Bounds for Perfect Hashing via Information Theory*, European J.
  Combin. (1988), doi:10.1016/s0195-6698(88)80048-9.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008,
  doi:10.1002/9780470277331.
-/

public section

open Finset Function

namespace PaperLib.HashFamily

/-! ### Bhandari--Khetan polynomial improvement -/

section BhandariKhetan

private lemma exists_third_mem {α : Type*} {F : Finset α}
    (hF : 3 ≤ F.card) {x y : α} (hx : x ∈ F) (_hy : y ∈ F) :
    ∃ z ∈ F, z ≠ x ∧ z ≠ y := by
  classical
  have hne : ((F.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_of_mem hx
    have h2 : (F.erase x).card - 1 ≤ ((F.erase x).erase y).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1⟩

private def halfLeft (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < n / 2

private def halfRight (n : ℕ) : Finset (Fin n) :=
  Finset.univ \ halfLeft n

private lemma card_halfLeft (n : ℕ) : (halfLeft n).card = n / 2 := by
  have himg : halfLeft n =
      (Finset.univ : Finset (Fin (n / 2))).map
        ⟨Fin.castLE (Nat.div_le_self n 2), Fin.castLE_injective _⟩ := by
    ext i
    simp only [halfLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_halfRight (n : ℕ) : (halfRight n).card = n - n / 2 := by
  rw [halfRight, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_halfLeft]

private lemma mem_halfLeft_or_halfRight {n : ℕ} (i : Fin n) :
    i ∈ halfLeft n ∨ i ∈ halfRight n := by
  by_cases h : i ∈ halfLeft n
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)

private def twoWeightSet (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Finset.univ.filter fun x ↦
    ((halfLeft n).filter fun i ↦ x i = 2).card = 2 ∧
      ((halfRight n).filter fun i ↦ x i = 2).card = 2

private lemma zmod3_not_triff_of_ne_two (a b c : ZMod 3) (ha : a ≠ 2) (hb : b ≠ 2) (hc : c ≠ 2) :
    ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  revert a b c ha hb hc; decide

private lemma zmod3_eq_of_ne_two_decide (a b : ZMod 3) (ha : a ≠ 2) (hb : b ≠ 2)
    (heq : decide (a = 0) = decide (b = 0)) : a = b := by
  revert a b ha hb heq; decide

private def zmod3NeTwoEquiv : Bool ≃ {z : ZMod 3 // z ≠ 2} where
  toFun b := if b then ⟨0, by decide⟩ else ⟨1, by decide⟩
  invFun z := decide (z.1 = 0)
  left_inv := by decide
  right_inv z := by rcases z with ⟨z, hz⟩; revert z hz; decide

private lemma card_twoWeightSet {n : ℕ} (_hn : 4 ≤ n) :
    (twoWeightSet n).card = (n / 2).choose 2 * (n - n / 2).choose 2 * 2 ^ (n - 4) := by
  classical
  let u : (Fin n → ZMod 3) → Finset (Fin n) := fun x ↦ (halfLeft n).filter fun i ↦ x i = 2
  let v : (Fin n → ZMod 3) → Finset (Fin n) := fun x ↦ (halfRight n).filter fun i ↦ x i = 2
  let t := (halfLeft n).powersetCard 2 ×ˢ (halfRight n).powersetCard 2
  have hmaps : Set.MapsTo (fun x ↦ (u x, v x)) (twoWeightSet n : Set (Fin n → ZMod 3)) t := by
    intro x hx
    rw [Finset.mem_coe, twoWeightSet, Finset.mem_filter] at hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hx.2.1⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hx.2.2⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ p ∈ t, ((twoWeightSet n).filter fun x ↦ (u x, v x) = p).card = 2 ^ (n - 4) := by
    rintro ⟨I, J⟩ hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hIA, hI2⟩, ⟨hJB, hJ2⟩⟩
    have hIJdisj : Disjoint I J :=
      disjoint_sdiff_self_right.mono hIA hJB
    let R := Finset.univ \ (I ∪ J)
    have hRcard : R.card = n - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hIJdisj, hI2, hJ2]
    let e : {x : Fin n → ZMod 3 // x ∈ twoWeightSet n ∧ (u x, v x) = (I, J)} ≃ (↥R → Bool) :=
      { toFun := fun x i ↦ decide (x.1 i.1 = 0)
        invFun := fun g ↦ ⟨fun i ↦
          if h : i ∈ I ∪ J then 2 else (zmod3NeTwoEquiv (g ⟨i, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ i, h⟩⟩)).1, by
          have hu : u (fun i ↦ if h : i ∈ I ∪ J then 2 else
              (zmod3NeTwoEquiv (g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)).1) = I := by
            ext i
            simp only [u, Finset.mem_filter]
            constructor
            · rintro ⟨hiA, hi2⟩
              by_cases hij : i ∈ I ∪ J
              · rcases Finset.mem_union.mp hij with hiI | hiJ
                · exact hiI
                · exact False.elim
                    (Finset.disjoint_left.mp disjoint_sdiff_self_right hiA (hJB hiJ))
              · simp only [hij, dite_false] at hi2
                exact False.elim ((zmod3NeTwoEquiv _).2 hi2)
            · intro hiI
              refine ⟨hIA hiI, ?_⟩
              simp [Finset.mem_union.mpr (Or.inl hiI)]
          have hv : v (fun i ↦ if h : i ∈ I ∪ J then 2 else
              (zmod3NeTwoEquiv (g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩)).1) = J := by
            ext i
            simp only [v, Finset.mem_filter]
            constructor
            · rintro ⟨hiB, hi2⟩
              by_cases hij : i ∈ I ∪ J
              · rcases Finset.mem_union.mp hij with hiI | hiJ
                · exact False.elim
                    (Finset.disjoint_left.mp disjoint_sdiff_self_right (hIA hiI) hiB)
                · exact hiJ
              · simp only [hij, dite_false] at hi2
                exact False.elim ((zmod3NeTwoEquiv _).2 hi2)
            · intro hiJ
              refine ⟨hJB hiJ, ?_⟩
              simp [Finset.mem_union.mpr (Or.inr hiJ)]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hu hv⟩
          · change (u _).card = 2; rw [hu, hI2]
          · change (v _).card = 2; rw [hv, hJ2]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext i
          have hux : u x = I := congrArg Prod.fst hx.2
          have hvx : v x = J := congrArg Prod.snd hx.2
          by_cases hij : i ∈ I ∪ J
          · simp only [hij, dite_true]
            rcases Finset.mem_union.mp hij with hiI | hiJ
            · have : i ∈ u x := hux ▸ hiI
              exact (Finset.mem_filter.mp this).2.symm
            · have : i ∈ v x := hvx ▸ hiJ
              exact (Finset.mem_filter.mp this).2.symm
          · simp only [hij, dite_false]
            have hne2 : x i ≠ 2 := by
              rcases mem_halfLeft_or_halfRight i with hiA | hiB
              · intro heq
                exact hij
                  (Finset.mem_union.mpr (Or.inl (hux ▸ Finset.mem_filter.mpr ⟨hiA, heq⟩)))
              · intro heq
                exact hij
                  (Finset.mem_union.mpr (Or.inr (hvx ▸ Finset.mem_filter.mpr ⟨hiB, heq⟩)))
            have hinv := zmod3NeTwoEquiv.right_inv ⟨x i, hne2⟩
            simpa [zmod3NeTwoEquiv] using congrArg Subtype.val hinv
        right_inv := fun g ↦ by
          ext i
          have hni : i.1 ∉ I ∪ J := (Finset.mem_sdiff.mp i.2).2
          simp only [hni, dite_false]
          exact zmod3NeTwoEquiv.left_inv (g i) }
    rw [← Fintype.card_coe]
    have hcard_eq : Fintype.card ((twoWeightSet n).filter fun x ↦ (u x, v x) = (I, J)) =
        Fintype.card (↥R → Bool) := by
      refine Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ by simp).trans e)
    rw [hcard_eq, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hRcard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard, card_halfLeft, card_halfRight]

private lemma twoWeightSet_nonempty {n : ℕ} (hn : 4 ≤ n) : (twoWeightSet n).Nonempty := by
  rw [← Finset.card_pos, card_twoWeightSet hn]
  have ha : 2 ≤ n / 2 := by omega
  have hb : 2 ≤ n - n / 2 := by omega
  have h1 : 0 < (n / 2).choose 2 := Nat.choose_pos ha
  have h2 : 0 < (n - n / 2).choose 2 := Nat.choose_pos hb
  positivity

private lemma card_le_two_mul_image_twoCoords {n : ℕ} {C : Finset (Fin n → ZMod 3)}
    (_hCS : C ⊆ twoWeightSet n) (hC : IsTrifferent (C : Set (Fin n → ZMod 3)) 1) :
    C.card ≤ 2 * (C.image fun x ↦
      ((halfLeft n).filter fun i ↦ x i = 2, (halfRight n).filter fun i ↦ x i = 2)).card := by
  classical
  let f : (Fin n → ZMod 3) → Finset (Fin n) × Finset (Fin n) := fun x ↦
    ((halfLeft n).filter fun i ↦ x i = 2, (halfRight n).filter fun i ↦ x i = 2)
  rw [Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem f hx)]
  calc ∑ p ∈ C.image f, (C.filter fun x ↦ f x = p).card
      ≤ ∑ _p ∈ C.image f, 2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_contra hgt
        push Not at hgt
        let Fp := C.filter fun x ↦ f x = p
        change 2 < Fp.card at hgt
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Fp.card)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
          have := Finset.card_erase_of_mem hx
          omega : 0 < (Fp.erase x).card)
        have hyFp : y ∈ Fp := (Finset.mem_erase.mp hy).2
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        obtain ⟨z, hz, hzx, hzy⟩ := exists_third_mem (by omega) hx hyFp
        have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
        have hyC : y ∈ C := (Finset.mem_filter.mp hyFp).1
        have hzC : z ∈ C := (Finset.mem_filter.mp hz).1
        have hfx : f x = p := (Finset.mem_filter.mp hx).2
        have hfy : f y = p := (Finset.mem_filter.mp hyFp).2
        have hfz : f z = p := (Finset.mem_filter.mp hz).2
        rw [isTrifferent_coe] at hC
        obtain ⟨i, hi⟩ := (trifferCount_pos_iff x y z).mp
          (hC x hxC y hyC z hzC hxy hzy.symm hzx.symm)
        rw [trifferAt_def] at hi
        rcases mem_halfLeft_or_halfRight i with hiA | hiB
        · have hux : (halfLeft n).filter (fun j ↦ x j = 2) = p.1 := congrArg Prod.fst hfx
          have huy : (halfLeft n).filter (fun j ↦ y j = 2) = p.1 := congrArg Prod.fst hfy
          have huz : (halfLeft n).filter (fun j ↦ z j = 2) = p.1 := congrArg Prod.fst hfz
          by_cases hip : i ∈ p.1
          · have h1 : i ∈ (halfLeft n).filter fun j ↦ x j = 2 := hux.symm ▸ hip
            have h2 : i ∈ (halfLeft n).filter fun j ↦ y j = 2 := huy.symm ▸ hip
            exact hi.1 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          · have hx2 : x i ≠ 2 := fun h ↦ hip (hux ▸ Finset.mem_filter.mpr ⟨hiA, h⟩)
            have hy2 : y i ≠ 2 := fun h ↦ hip (huy ▸ Finset.mem_filter.mpr ⟨hiA, h⟩)
            have hz2 : z i ≠ 2 := fun h ↦ hip (huz ▸ Finset.mem_filter.mpr ⟨hiA, h⟩)
            exact zmod3_not_triff_of_ne_two (x i) (y i) (z i) hx2 hy2 hz2 hi
        · have hvx : (halfRight n).filter (fun j ↦ x j = 2) = p.2 := congrArg Prod.snd hfx
          have hvy : (halfRight n).filter (fun j ↦ y j = 2) = p.2 := congrArg Prod.snd hfy
          have hvz : (halfRight n).filter (fun j ↦ z j = 2) = p.2 := congrArg Prod.snd hfz
          by_cases hip : i ∈ p.2
          · have h1 : i ∈ (halfRight n).filter fun j ↦ x j = 2 := hvx.symm ▸ hip
            have h2 : i ∈ (halfRight n).filter fun j ↦ y j = 2 := hvy.symm ▸ hip
            exact hi.1 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          · have hx2 : x i ≠ 2 := fun h ↦ hip (hvx ▸ Finset.mem_filter.mpr ⟨hiB, h⟩)
            have hy2 : y i ≠ 2 := fun h ↦ hip (hvy ▸ Finset.mem_filter.mpr ⟨hiB, h⟩)
            have hz2 : z i ≠ 2 := fun h ↦ hip (hvz ▸ Finset.mem_filter.mpr ⟨hiB, h⟩)
            exact zmod3_not_triff_of_ne_two (x i) (y i) (z i) hx2 hy2 hz2 hi
    _ = 2 * (C.image f).card := by simp [mul_comm]

private lemma not_completeBetween_twoCoords {n : ℕ}
    {P Q : Finset (Fin n)} (hPQ_cov : ∀ i : Fin n, i ∈ P ∨ i ∈ Q)
    {C : Finset (Fin n → ZMod 3)} (hC : IsTrifferent (C : Set (Fin n → ZMod 3)) 1)
    (L : Fin 5 → P.powersetCard 2) (hLinj : Function.Injective L)
    (R : Fin (3 ^ 50 + 1) → Q.powersetCard 2) (hRinj : Function.Injective R)
    (w : Fin 5 → Fin (3 ^ 50 + 1) → Fin n → ZMod 3)
    (hwC : ∀ p q, w p q ∈ C)
    (hwP : ∀ p q, P.filter (fun i ↦ w p q i = 2) = (L p).1)
    (hwQ : ∀ p q, Q.filter (fun i ↦ w p q i = 2) = (R q).1) : False := by
  classical
  let U₀ : Finset (Fin n) := Finset.univ.biUnion fun p : Fin 5 ↦ (L p).1
  have hU₀_le : U₀.card ≤ 10 := by
    calc U₀.card
        ≤ ∑ p : Fin 5, ((L p).1).card := Finset.card_biUnion_le
      _ = ∑ _p : Fin 5, 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ (Finset.mem_powersetCard.mp (L p).2).2
      _ = 10 := by simp
  have hcard_lt : Fintype.card (Fin 5 → ↥U₀ → ZMod 3) < Fintype.card (Fin (3 ^ 50 + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, ← pow_mul]
    have hpow : 3 ^ (U₀.card * 5) ≤ 3 ^ 50 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨q₁, q₂, hqne, hqeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun q p (i : ↥U₀) ↦ w p q i.1) hcard_lt
  let D : Finset (Fin n) := (R q₂).1 \ (R q₁).1
  have hD_le : D.card ≤ 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.mem_powersetCard.mp (R q₂).2).2
  have hcard_lt2 : Fintype.card (↥D → Bool) < Fintype.card (Fin 5) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
    calc 2 ^ D.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hD_le
      _ < 5 := by decide
  obtain ⟨p₁, p₂, hpne, hpeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun p (i : ↥D) ↦ decide (w p q₁ i.1 = 0)) hcard_lt2
  let x₁ := w p₁ q₁
  let x₂ := w p₂ q₁
  let x₃ := w p₁ q₂
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hpne <| hLinj <| Subtype.ext <| by
    dsimp only [x₁, x₂] at h; rw [← hwP p₁ q₁, ← hwP p₂ q₁, h]
  have hx₁₃ : x₁ ≠ x₃ := fun h ↦ hqne <| hRinj <| Subtype.ext <| by
    dsimp only [x₁, x₃] at h; rw [← hwQ p₁ q₁, ← hwQ p₁ q₂, h]
  have hx₂₃ : x₂ ≠ x₃ := fun h ↦ hpne <| hLinj <| Subtype.ext <| by
    dsimp only [x₂, x₃] at h; rw [← hwP p₂ q₁, ← hwP p₁ q₂, h]
  rw [isTrifferent_coe] at hC
  obtain ⟨i, hi⟩ := (trifferCount_pos_iff x₁ x₂ x₃).mp
    (hC x₁ (hwC p₁ q₁) x₂ (hwC p₂ q₁) x₃ (hwC p₁ q₂) hx₁₂ hx₂₃ hx₁₃)
  rw [trifferAt_def] at hi
  rcases hPQ_cov i with hiP | hiQ
  · by_cases hiU₀ : i ∈ U₀
    · have heq := congrFun (congrFun hqeq p₁) ⟨i, hiU₀⟩
      exact hi.2.2 heq
    · have hiL₁ : i ∉ (L p₁).1 := fun h ↦ hiU₀ (Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ _, h⟩)
      have hiL₂ : i ∉ (L p₂).1 := fun h ↦ hiU₀ (Finset.mem_biUnion.mpr ⟨p₂, Finset.mem_univ _, h⟩)
      have h1 : x₁ i ≠ 2 := fun h ↦ hiL₁ (hwP p₁ q₁ ▸ Finset.mem_filter.mpr ⟨hiP, h⟩)
      have h2 : x₂ i ≠ 2 := fun h ↦ hiL₂ (hwP p₂ q₁ ▸ Finset.mem_filter.mpr ⟨hiP, h⟩)
      have h3 : x₃ i ≠ 2 := fun h ↦ hiL₁ (hwP p₁ q₂ ▸ Finset.mem_filter.mpr ⟨hiP, h⟩)
      exact zmod3_not_triff_of_ne_two (x₁ i) (x₂ i) (x₃ i) h1 h2 h3 hi
  · by_cases hiR₁ : i ∈ (R q₁).1
    · have hm1 : i ∈ Q.filter (fun j ↦ w p₁ q₁ j = 2) := (hwQ p₁ q₁).symm ▸ hiR₁
      have hm2 : i ∈ Q.filter (fun j ↦ w p₂ q₁ j = 2) := (hwQ p₂ q₁).symm ▸ hiR₁
      exact hi.1 ((Finset.mem_filter.mp hm1).2.trans (Finset.mem_filter.mp hm2).2.symm)
    · by_cases hiR₂ : i ∈ (R q₂).1
      · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiR₂, hiR₁⟩
        have h1 : x₁ i ≠ 2 := fun h ↦ hiR₁ (hwQ p₁ q₁ ▸ Finset.mem_filter.mpr ⟨hiQ, h⟩)
        have h2 : x₂ i ≠ 2 := fun h ↦ hiR₁ (hwQ p₂ q₁ ▸ Finset.mem_filter.mpr ⟨hiQ, h⟩)
        have heqd := congrFun hpeq ⟨i, hiD⟩
        exact hi.1 (zmod3_eq_of_ne_two_decide (x₁ i) (x₂ i) h1 h2 heqd)
      · have h1 : x₁ i ≠ 2 := fun h ↦ hiR₁ (hwQ p₁ q₁ ▸ Finset.mem_filter.mpr ⟨hiQ, h⟩)
        have h2 : x₂ i ≠ 2 := fun h ↦ hiR₁ (hwQ p₂ q₁ ▸ Finset.mem_filter.mpr ⟨hiQ, h⟩)
        have h3 : x₃ i ≠ 2 := fun h ↦ hiR₂ (hwQ p₁ q₂ ▸ Finset.mem_filter.mpr ⟨hiQ, h⟩)
        exact zmod3_not_triff_of_ne_two (x₁ i) (x₂ i) (x₃ i) h1 h2 h3 hi

private lemma free_k5t_bipartite_twoCoords {n : ℕ} {C : Finset (Fin n → ZMod 3)}
    (_hCS : C ⊆ twoWeightSet n) (hC : IsTrifferent (C : Set (Fin n → ZMod 3)) 1) :
    (completeBipartiteGraph (Fin 5) (Fin (3 ^ 50 + 1))).Free
      ((C.image fun x ↦
        ((halfLeft n).filter fun i ↦ x i = 2, (halfRight n).filter fun i ↦ x i = 2)).bipartiteGraph
          ((halfLeft n).powersetCard 2) ((halfRight n).powersetCard 2)) := by
  classical
  set U := (halfLeft n).powersetCard 2
  set V := (halfRight n).powersetCard 2
  set E := C.image fun x ↦
    ((halfLeft n).filter fun i ↦ x i = 2, (halfRight n).filter fun i ↦ x i = 2)
  intro hcont
  let G := E.bipartiteGraph U V
  have hG : G ≤ completeBipartiteGraph ↥U ↥V :=
    Finset.bipartiteGraph_le_completeBipartiteGraph E U V
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨Lset, Rset, hLcard, hRcard, hcomp⟩
  rw [Fintype.card_fin] at hLcard hRcard
  have hLne : Lset.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : Rset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hLne
  obtain ⟨y₀, hy₀⟩ := hRne
  have eL : Fin 5 ≃ Lset :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hLcard)).symm
  have eR : Fin (3 ^ 50 + 1) ≃ Rset :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hRcard)).symm
  cases hx₀' : x₀ with
  | inl u₀ =>
    have hR_inr : ∀ y ∈ Rset, ∃ v : ↥V, y = Sum.inr v := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl _ => simp [completeBipartiteGraph_adj] at hadj
      | inr v => exact ⟨v, rfl⟩
    obtain ⟨v₀, hv₀⟩ := hR_inr y₀ hy₀
    have hL_inl : ∀ x ∈ Lset, ∃ u : ↥U, x = Sum.inl u := fun x hx ↦ by
      have hadj := hG (hcomp hx hy₀)
      rw [hv₀] at hadj
      cases x with
      | inl u => exact ⟨u, rfl⟩
      | inr _ => simp [completeBipartiteGraph_adj] at hadj
    let fL : Fin 5 → ↥U := fun p ↦ Classical.choose (hL_inl (eL p).1 (eL p).2)
    let fR : Fin (3 ^ 50 + 1) → ↥V := fun q ↦ Classical.choose (hR_inr (eR q).1 (eR q).2)
    have hfL : ∀ p, (eL p).1 = Sum.inl (fL p) := fun p ↦
      Classical.choose_spec (hL_inl (eL p).1 (eL p).2)
    have hfR : ∀ q, (eR q).1 = Sum.inr (fR q) := fun q ↦
      Classical.choose_spec (hR_inr (eR q).1 (eR q).2)
    have hLinj : Function.Injective fL := fun p₁ p₂ h ↦ eL.injective <| Subtype.ext <| by
      rw [hfL p₁, hfL p₂, h]
    have hRinj : Function.Injective fR := fun q₁ q₂ h ↦ eR.injective <| Subtype.ext <| by
      rw [hfR q₁, hfR q₂, h]
    have hadj : ∀ p q, ((fL p).1, (fR q).1) ∈ E := fun p q ↦ by
      have h := hcomp (eL p).2 (eR q).2
      rw [hfL p, hfR q] at h
      exact (Finset.bipartiteGraph_adj_inl_inr E U V (fL p) (fR q)).mp h
    let w : Fin 5 → Fin (3 ^ 50 + 1) → Fin n → ZMod 3 := fun p q ↦
      Classical.choose (Finset.mem_image.mp (hadj p q))
    exact not_completeBetween_twoCoords mem_halfLeft_or_halfRight hC fL hLinj fR hRinj w
      (fun p q ↦ (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).1)
      (fun p q ↦ congrArg Prod.fst
        (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).2)
      (fun p q ↦ congrArg Prod.snd
        (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).2)
  | inr v₀ =>
    have hR_inl : ∀ y ∈ Rset, ∃ u : ↥U, y = Sum.inl u := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl u => exact ⟨u, rfl⟩
      | inr _ => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨u₀, hu₀⟩ := hR_inl y₀ hy₀
    have hL_inr : ∀ x ∈ Lset, ∃ v : ↥V, x = Sum.inr v := fun x hx ↦ by
      have hadj := hG (hcomp hx hy₀)
      rw [hu₀] at hadj
      cases x with
      | inl _ => simp [completeBipartiteGraph_adj] at hadj
      | inr v => exact ⟨v, rfl⟩
    let fL : Fin 5 → ↥V := fun p ↦ Classical.choose (hL_inr (eL p).1 (eL p).2)
    let fR : Fin (3 ^ 50 + 1) → ↥U := fun q ↦ Classical.choose (hR_inl (eR q).1 (eR q).2)
    have hfL : ∀ p, (eL p).1 = Sum.inr (fL p) := fun p ↦
      Classical.choose_spec (hL_inr (eL p).1 (eL p).2)
    have hfR : ∀ q, (eR q).1 = Sum.inl (fR q) := fun q ↦
      Classical.choose_spec (hR_inl (eR q).1 (eR q).2)
    have hLinj : Function.Injective fL := fun p₁ p₂ h ↦ eL.injective <| Subtype.ext <| by
      rw [hfL p₁, hfL p₂, h]
    have hRinj : Function.Injective fR := fun q₁ q₂ h ↦ eR.injective <| Subtype.ext <| by
      rw [hfR q₁, hfR q₂, h]
    have hadj : ∀ p q, ((fR q).1, (fL p).1) ∈ E := fun p q ↦ by
      have h := hcomp (eL p).2 (eR q).2
      rw [hfL p, hfR q] at h
      exact (Finset.bipartiteGraph_adj_inr_inl E U V (fL p) (fR q)).mp h
    let w : Fin 5 → Fin (3 ^ 50 + 1) → Fin n → ZMod 3 := fun p q ↦
      Classical.choose (Finset.mem_image.mp (hadj p q))
    exact not_completeBetween_twoCoords (fun i ↦ (mem_halfLeft_or_halfRight i).symm)
      hC fL hLinj fR hRinj w
      (fun p q ↦ (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).1)
      (fun p q ↦ congrArg Prod.snd
        (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).2)
      (fun p q ↦ congrArg Prod.fst
        (Classical.choose_spec (Finset.mem_image.mp (hadj p q))).2)

private lemma trifferentNumber_one_le_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    (trifferentNumber n 1 : ℝ) ≤
      (16 * (2 * (3 : ℝ) ^ 10 * (18 : ℝ) ^ ((1 : ℝ) / 5) + 144)) *
        (n : ℝ) ^ (-(2 : ℝ) / 5) * (3 / 2 : ℝ) ^ n := by
  classical
  let S := twoWeightSet n
  obtain ⟨C, hCS, hCcard, hC⟩ := exists_subset_card_eq_trifferentNumberWithin S 1
  let U := (halfLeft n).powersetCard 2
  let V := (halfRight n).powersetCard 2
  let E := C.image fun x ↦
    ((halfLeft n).filter fun i ↦ x i = 2, (halfRight n).filter fun i ↦ x i = 2)
  have hEsub : E ⊆ U ×ˢ V := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨x, hxC, rfl⟩
    have hxS := Finset.mem_filter.mp (hCS hxC)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hxS.2.1⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hxS.2.2⟩⟩
  let G := E.bipartiteGraph U V
  have hG : G ≤ completeBipartiteGraph ↥U ↥V :=
    Finset.bipartiteGraph_le_completeBipartiteGraph E U V
  have hfree := free_k5t_bipartite_twoCoords hCS hC
  have hkst := SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph
    (by norm_num : 1 ≤ 5) (Nat.le_add_left 1 (3 ^ 50)) hG hfree
  rw [Finset.card_edgeFinset_bipartiteGraph hEsub] at hkst
  have hUcard : Fintype.card ↥U = (n / 2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, card_halfLeft]
  have hVcard : Fintype.card ↥V = (n - n / 2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, card_halfRight]
  rw [hUcard, hVcard] at hkst
  have hC_le_2E : (C.card : ℝ) ≤ 2 * (E.card : ℝ) := by
    exact_mod_cast card_le_two_mul_image_twoCoords hCS hC
  have hpow50 : ((3 ^ 50 + 1 : ℕ) : ℝ) - 1 = (3 : ℝ) ^ 50 := by push_cast; ring
  have hrpow10 : ((3 : ℝ) ^ 50) ^ ((1 : ℝ) / ((5 : ℕ) : ℝ)) = (3 : ℝ) ^ 10 := by
    rw [← Real.rpow_natCast (3 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h45 : (1 : ℝ) - (1 : ℝ) / ((5 : ℕ) : ℝ) = (4 : ℝ) / 5 := by norm_num
  have h51 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
  rw [hpow50, hrpow10, h45, h51] at hkst
  set a := n / 2
  set b := n - n / 2
  have ha4 : 4 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hna : n ≤ 3 * (a - 1) := by omega
  have hna' : n ≤ 3 * a := by omega
  have hsq_a : n ^ 2 ≤ 18 * a.choose 2 := by
    have hchoose : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
    calc n ^ 2 = n * n := sq n
      _ ≤ (3 * a) * (3 * (a - 1)) := Nat.mul_le_mul hna' hna
      _ = 9 * (a * (a - 1)) := by ring
      _ = 18 * a.choose 2 := by rw [← hchoose]; ring
  have hsq_b : n ^ 2 ≤ 18 * b.choose 2 :=
    hsq_a.trans (Nat.mul_le_mul_left 18 (Nat.choose_le_choose 2 hab))
  have ha_pos : (0 : ℝ) < (a.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb_pos : (0 : ℝ) < (b.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (twoWeightSet_nonempty (by omega)).card_pos
  have hScard : (S.card : ℝ) = (a.choose 2 : ℝ) * (b.choose 2 : ℝ) * (2 : ℝ) ^ (n - 4) := by
    exact_mod_cast card_twoWeightSet (by omega)
  have hC_div : (C.card : ℝ) / (S.card : ℝ) ≤
      (2 * (3 : ℝ) ^ 10 * (b.choose 2 : ℝ) ^ (-(1 : ℝ) / 5) + 8 / (a.choose 2 : ℝ)) /
        (2 : ℝ) ^ (n - 4) := by
    have hC2 : (C.card : ℝ) ≤
        2 * (3 : ℝ) ^ 10 * (a.choose 2 : ℝ) * (b.choose 2 : ℝ) ^ ((4 : ℝ) / 5) +
          8 * (b.choose 2 : ℝ) := by linarith
    have hb_rpow : (b.choose 2 : ℝ) ^ ((4 : ℝ) / 5) / (b.choose 2 : ℝ) =
        (b.choose 2 : ℝ) ^ (-(1 : ℝ) / 5) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (b.choose 2 : ℝ), ← Real.rpow_add hb_pos]
      ring_nf
    rw [hScard]
    calc (C.card : ℝ) / ((a.choose 2 : ℝ) * (b.choose 2 : ℝ) * (2 : ℝ) ^ (n - 4))
        ≤ (2 * (3 : ℝ) ^ 10 * (a.choose 2 : ℝ) * (b.choose 2 : ℝ) ^ ((4 : ℝ) / 5) +
            8 * (b.choose 2 : ℝ)) /
            ((a.choose 2 : ℝ) * (b.choose 2 : ℝ) * (2 : ℝ) ^ (n - 4)) := by gcongr
      _ = (2 * (3 : ℝ) ^ 10 * ((b.choose 2 : ℝ) ^ ((4 : ℝ) / 5) / (b.choose 2 : ℝ)) +
            8 / (a.choose 2 : ℝ)) / (2 : ℝ) ^ (n - 4) := by
          field_simp [ha_pos.ne', hb_pos.ne', h2_pos.ne']
      _ = (2 * (3 : ℝ) ^ 10 * (b.choose 2 : ℝ) ^ (-(1 : ℝ) / 5) + 8 / (a.choose 2 : ℝ)) /
            (2 : ℝ) ^ (n - 4) := by rw [hb_rpow]
  have hb_rpow_le : (b.choose 2 : ℝ) ^ (-(1 : ℝ) / 5) ≤
      (18 : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have hnb : (n : ℝ) ^ 2 / 18 ≤ (b.choose 2 : ℝ) := by
      have : ((n : ℝ) ^ 2) ≤ 18 * (b.choose 2 : ℝ) := by exact_mod_cast hsq_b
      linarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 18) hnb
      (by norm_num : (-(1 : ℝ) / 5) ≤ 0)
    refine h1.trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have ha_div_le : 8 / (a.choose 2 : ℝ) ≤ 144 * (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have hna_real : (n : ℝ) ^ 2 / 18 ≤ (a.choose 2 : ℝ) := by
      have : ((n : ℝ) ^ 2) ≤ 18 * (a.choose 2 : ℝ) := by exact_mod_cast hsq_a
      linarith
    have h1 : 8 / (a.choose 2 : ℝ) ≤ 8 / ((n : ℝ) ^ 2 / 18) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hna_real
    have h2 : 8 / ((n : ℝ) ^ 2 / 18) = 144 * (n : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
      ring
    have h3 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    nlinarith
  have hC_div2 : (C.card : ℝ) / (S.card : ℝ) ≤
      ((2 * (3 : ℝ) ^ 10 * ((18 : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 5)) +
          144 * (n : ℝ) ^ (-(2 : ℝ) / 5)) / (2 : ℝ) ^ (n - 4)) := by
    refine hC_div.trans ?_
    gcongr
  have h2_pow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 4) * 16 := by
    have hsplit : n = (n - 4) + 4 := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have havg := trifferentNumber_div_pow_le_trifferentNumberWithin_div_card
    (n := n) (m := 1) (twoWeightSet_nonempty (by omega))
  rw [← hCcard] at havg
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  calc (trifferentNumber n 1 : ℝ)
      = ((trifferentNumber n 1 : ℝ) / (3 : ℝ) ^ n) * (3 : ℝ) ^ n := by
          field_simp [h3_pos.ne']
    _ ≤ ((C.card : ℝ) / (S.card : ℝ)) * (3 : ℝ) ^ n := by gcongr
    _ ≤ ((2 * (3 : ℝ) ^ 10 * ((18 : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 5)) +
            144 * (n : ℝ) ^ (-(2 : ℝ) / 5)) / (2 : ℝ) ^ (n - 4)) * (3 : ℝ) ^ n := by
          gcongr
    _ = (16 * (2 * (3 : ℝ) ^ 10 * (18 : ℝ) ^ ((1 : ℝ) / 5) + 144)) *
          (n : ℝ) ^ (-(2 : ℝ) / 5) * (3 / 2 : ℝ) ^ n := by
          rw [div_pow, h2_pow]
          field_simp [h2_pos.ne']

/-- **Bhandari--Khetan (2025) polynomial improvement**: there exists `c > 0` such that for all
`n ≥ 1`, `T(n, 1) ≤ c · n^(-2/5) · (3/2)^n`. -/
theorem exists_trifferentNumber_one_le_rpow_mul_pow :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      (trifferentNumber n 1 : ℝ) ≤ c * (n : ℝ) ^ (-(2 : ℝ) / 5) * (3 / 2 : ℝ) ^ n := by
  let c₀ : ℝ := 16 * (2 * (3 : ℝ) ^ 10 * (18 : ℝ) ^ ((1 : ℝ) / 5) + 144)
  let c : ℝ := max c₀ ((3 : ℝ) ^ 7 * (8 : ℝ) ^ ((2 : ℝ) / 5))
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  by_cases hn8 : 8 ≤ n
  · exact (trifferentNumber_one_le_of_eight_le hn8).trans (by
      gcongr
      exact le_max_left _ _)
  · have hn_le7 : n ≤ 7 := by omega
    have hpow3 : (trifferentNumber n 1 : ℝ) ≤ (3 : ℝ) ^ 7 := by
      have h1 : (trifferentNumber n 1 : ℝ) ≤ (3 : ℝ) ^ n := by
        exact_mod_cast trifferentNumber_le_pow n 1
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hn_le7)
    have hrpow_le : (8 : ℝ) ^ (-(2 : ℝ) / 5) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast (by omega : n ≤ 8))
        (by norm_num)
    have hpow32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hcancel : (8 : ℝ) ^ ((2 : ℝ) / 5) * (8 : ℝ) ^ (-(2 : ℝ) / 5) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc (trifferentNumber n 1 : ℝ)
        ≤ (3 : ℝ) ^ 7 := hpow3
      _ = ((3 : ℝ) ^ 7 * (8 : ℝ) ^ ((2 : ℝ) / 5)) * (8 : ℝ) ^ (-(2 : ℝ) / 5) * 1 := by
          rw [mul_one, mul_assoc, hcancel, mul_one]
      _ ≤ c * (n : ℝ) ^ (-(2 : ℝ) / 5) * (3 / 2 : ℝ) ^ n := by
          gcongr
          exact le_max_right _ _

private lemma trifferentNumber_le_sub_add_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    trifferentNumber n m ≤ trifferentNumber (n - m + 1) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k generalizing n with
  | zero =>
    have heq : n - (1 + 0) + 1 = n := by omega
    rw [heq]
  | succ k ih =>
    have hstep := trifferentNumber_le_sub_one (by omega : 2 ≤ 1 + (k + 1)) hmn
    have hrec := ih (n := n - 1) (by omega) (by omega)
    have heq : n - 1 - (1 + k) + 1 = n - (1 + (k + 1)) + 1 := by omega
    rw [heq] at hrec
    exact hstep.trans hrec

/-- Generalized `m`-trifference corollary of the Bhandari--Khetan bound: there exists `c > 0`
such that for all `1 ≤ m ≤ n`, `T(n, m) ≤ c · (n - m + 1)^(-2/5) · (3/2)^(n - m)`. -/
theorem exists_trifferentNumber_le_rpow_mul_pow :
    ∃ c > 0, ∀ n m : ℕ, 1 ≤ m → m ≤ n →
      (trifferentNumber n m : ℝ) ≤
        c * ((n - m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5) * (3 / 2 : ℝ) ^ (n - m) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_trifferentNumber_one_le_rpow_mul_pow
  refine ⟨(3 / 2 : ℝ) * c₁, by positivity, fun n m hm hmn ↦ ?_⟩
  have hred : (trifferentNumber n m : ℝ) ≤ (trifferentNumber (n - m + 1) 1 : ℝ) := by
    exact_mod_cast trifferentNumber_le_sub_add_one hm hmn
  have hbk := hc₁ (n - m + 1) (by omega)
  rw [pow_succ'] at hbk
  exact hred.trans (hbk.trans_eq (by ring))

end BhandariKhetan

end PaperLib.HashFamily
