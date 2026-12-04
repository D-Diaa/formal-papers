/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.CompositionOrder.Basic
public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis

/-!
# Prolific Compositions, Minimal Prolific Bases, and Multiplicity

This module develops the order-theoretic foundation of `u`-prolific positive compositions,
self-prolificity, minimal `u`-prolific bases via Higman's well-quasi-order theorem, and the open
Albert–Tannock Prolific Multiplicity Conjecture:

1. **Prolificity and one-element insertions**: characterizations of `u`-prolificity via size-`1`
   extensions, one-element insertions, and covering relations; exact occurrence-increase criteria
   for incrementing a part or inserting `1`; upward closure under the containment order; and
   reversal symmetry.
2. **Minimal prolific bases and well-quasi-order finiteness**: minimal `u`-prolific elements form
   a finite antichain `u.minimalProlificFinset` generating the upper set of `u`-prolific
   compositions and serving as the canonical forbidden basis of non-`u`-prolific compositions.
3. **Multiplicity base cases and the Albert–Tannock conjecture**: explicit evaluation for `u = [1]`
   (multiplicity `1`) and `u = [2]` (multiplicity `0`), together with the open
   `AlbertTannockProlificConjecture` asserting that every multiplicity `r : ℕ` is attained.

## Main definitions

- `Combinatorics.PosComposition.IsProlific`: predicate asserting that every proper extension of `v`
  strictly increases the number of occurrences of `u`.
- `Combinatorics.PosComposition.IsSelfProlific`: predicate asserting `u.IsProlific u`.
- `Combinatorics.PosComposition.IsMinimalProlific`: minimality among `u`-prolific compositions.
- `Combinatorics.PosComposition.minimalProlificFinset`: finite antichain basis of minimal
  `u`-prolific compositions.
- `Combinatorics.AlbertTannockProlificConjecture`: open problem asserting that every `r : ℕ`
  occurs as `u.minimalProlificFinset.card` for some `u : PosComposition`.

## Main results

- `Combinatorics.PosComposition.isProlific_iff_forall_size_eq_add_one`,
  `Combinatorics.PosComposition.isProlific_iff_forall_oneInsertion`,
  `Combinatorics.PosComposition.isProlific_iff_forall_covBy`: one-step and covering criteria for
  prolificity.
- `Combinatorics.PosComposition.occ_lt_applyInsertion_incPart_iff`,
  `Combinatorics.PosComposition.occ_lt_applyInsertion_insertOne_iff`: exact embedding criteria
  for strict occurrence increase under part inflation and `1`-insertion.
- `Combinatorics.PosComposition.IsProlific.mono`: upward closure of prolificity under `≤`.
- `Combinatorics.PosComposition.isProlific_reverse_iff`,
  `Combinatorics.PosComposition.isSelfProlific_reverse_iff`,
  `Combinatorics.PosComposition.isMinimalProlific_reverse_iff`,
  `Combinatorics.PosComposition.card_minimalProlificFinset_reverse`: reversal duality.
- `Combinatorics.PosComposition.isAntichain_isMinimalProlific`,
  `Combinatorics.PosComposition.finite_isMinimalProlific`,
  `Combinatorics.PosComposition.exists_mem_minimalProlificFinset_le`,
  `Combinatorics.PosComposition.isProlific_iff_exists_mem_minimalProlificFinset_le`,
  `Combinatorics.PosComposition.isForbiddenBasis_minimalProlificFinset`: finite antichain basis and
  forbidden-basis characterization.
- `Combinatorics.PosComposition.isProlific_one`,
  `Combinatorics.PosComposition.minimalProlificFinset_one`,
  `Combinatorics.PosComposition.not_isProlific_singleton_two`,
  `Combinatorics.PosComposition.minimalProlificFinset_singleton_two`,
  `Combinatorics.exists_card_minimalProlificFinset_eq_zero`,
  `Combinatorics.exists_card_minimalProlificFinset_eq_one`: unconditional base cases for
  multiplicities `0` and `1`.

## References

- M. Albert and M. Tannock, *Prolific Compositions*, Discrete Mathematics & Theoretical Computer
  Science, Vol. 21 no. 2, Permutation Patterns, #10 (2019), doi:10.23638/DMTCS-21-2-10.
- G. Higman, *Ordering by Divisibility in Abstract Algebras*, Proc. London Math. Soc. (3) **2**
  (1952), 326–336, doi:10.1112/plms/s3-2.1.326.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press (1997),
  doi:10.1017/cbo9780511805967.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  doi:10.1201/9780429274107.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University Press
  (2002), doi:10.1017/cbo9780511809088.

## Tags

positive composition, dominated subword order, prolific composition, minimal prolific basis,
well-quasi-order, Albert–Tannock conjecture
-/

public section

namespace Combinatorics

open scoped Finset

namespace PosComposition

/-! ### 1. Prolific Compositions, One-Element Insertions, Upward Closure, and Duality -/

section ProlificCore

/-- A positive composition `v` is `u`-prolific if every proper extension `v' > v` contains
strictly more occurrences of `u` than `v`. -/
@[expose]
def IsProlific (u v : PosComposition) : Prop :=
  ∀ v' : PosComposition, v < v' → u.occ v < u.occ v'

/-- Definitional characterization of `PosComposition.IsProlific`. -/
lemma isProlific_def (u v : PosComposition) :
    u.IsProlific v ↔ ∀ v' : PosComposition, v < v' → u.occ v < u.occ v' := Iff.rfl

/-- A composition `v` is `u`-prolific if and only if every proper extension of `v` of size
`v.size + 1` contains strictly more occurrences of `u` than `v`. -/
theorem isProlific_iff_forall_size_eq_add_one {u v : PosComposition} :
    u.IsProlific v ↔ ∀ w : PosComposition, w.size = v.size + 1 → v < w → u.occ v < u.occ w := by
  refine ⟨fun h w _ hvw ↦ h w hvw, fun h w hvw ↦ ?_⟩
  obtain ⟨v', hv'_sz, hvv', hv'w⟩ := lt_iff_exists_size_eq_add_one_and_lt.mp hvw
  exact lt_of_lt_of_le (h v' hv'_sz hvv') (occ_mono hv'w)

/-- A composition `v` is `u`-prolific if and only if every one-element insertion into `v`
strictly increases the occurrence count of `u`. -/
theorem isProlific_iff_forall_oneInsertion {u v : PosComposition} :
    u.IsProlific v ↔ ∀ ins : OneInsertion v, u.occ v < u.occ (v.applyInsertion ins) := by
  refine ⟨fun h ins ↦ h _ (lt_applyInsertion v ins), fun h w hvw ↦ ?_⟩
  obtain ⟨ins, hins⟩ := lt_iff_exists_oneInsertion_le.mp hvw
  exact lt_of_lt_of_le (h ins) (occ_mono hins)

/-- A composition `v` is `u`-prolific if and only if every cover of `v` in the containment order
contains strictly more occurrences of `u` than `v`. -/
theorem isProlific_iff_forall_covBy {u v : PosComposition} :
    u.IsProlific v ↔ ∀ w : PosComposition, v ⋖ w → u.occ v < u.occ w := by
  simp only [covBy_iff_lt_and_size_eq_add_one, isProlific_iff_forall_size_eq_add_one]
  exact ⟨fun h w ⟨h1, h2⟩ ↦ h w h2 h1, fun h w h2 h1 ↦ h w ⟨h1, h2⟩⟩

private noncomputable def occTerm (u v : PosComposition) (X : Finset (Fin v.length)) : ℕ :=
  if hX : X.card = u.length then
    ∏ i : Fin u.length, Nat.choose (v.part (X.orderEmbOfFin hX i) : ℕ) (u.part i : ℕ)
  else 0

private lemma occTerm_of_card (u v : PosComposition) {X : Finset (Fin v.length)}
    (hX : X.card = u.length) :
    occTerm u v X =
      ∏ i : Fin u.length, Nat.choose (v.part (X.orderEmbOfFin hX i) : ℕ) (u.part i : ℕ) :=
  dite_eq_left hX

private lemma occ_eq_sum_powersetCard (u v : PosComposition) :
    u.occ v = ∑ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
      occTerm u v X := by
  rw [occ_def]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hc : X.card = u.length := (Finset.mem_powersetCard.mp hX).2
  rw [occTerm_of_card u v hc, ← Finset.listMap_orderEmbOfFin_finRange X hc]
  have hblk : u.blocks = (List.finRange u.length).map u.part := by
    rw [← List.ofFn_eq_map, ofFn_part]
  rw [hblk, List.zipWith_map, List.zipWith_self, ← List.ofFn_eq_map, Fin.prod_ofFn]

private lemma sum_powersetCard_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype α] [Fintype β] (e : α ≃o β) (k : ℕ) (f : Finset β → ℕ) :
    ∑ Y ∈ (Finset.univ : Finset β).powersetCard k, f Y =
      ∑ X ∈ (Finset.univ : Finset α).powersetCard k, f (X.map e.toEmbedding) := by
  rw [← Finset.map_univ_equiv e.toEquiv, Finset.powersetCard_map, Finset.sum_map]
  rfl

private lemma orderEmbOfFin_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (X : Finset α) {k : ℕ} (hX : X.card = k) :
    (X.map e.toEmbedding).orderEmbOfFin (by simp [hX]) =
      (X.orderEmbOfFin hX).trans e.toOrderEmbedding :=
  DFunLike.ext' (Finset.orderEmbOfFin_unique (by simp [hX])
    (fun i ↦ Finset.mem_map_of_mem e.toEmbedding (Finset.orderEmbOfFin_mem X hX i))
    (e.strictMono.comp (X.orderEmbOfFin hX).strictMono)).symm

private lemma orderEmbOfFin_map_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (X : Finset α) {k : ℕ} (hX : X.card = k) :
    (X.map e.toEmbedding).orderEmbOfFin (by simp [hX]) = (X.orderEmbOfFin hX).trans e :=
  DFunLike.ext' (Finset.orderEmbOfFin_unique (by simp [hX])
    (fun i ↦ Finset.mem_map_of_mem e.toEmbedding (Finset.orderEmbOfFin_mem X hX i))
    (e.strictMono.comp (X.orderEmbOfFin hX).strictMono)).symm

private lemma orderEmbOfFin_univ_map {α : Type*} [LinearOrder α] {k : ℕ} (e : Fin k ↪o α) :
    (Finset.univ.map e.toEmbedding).orderEmbOfFin (by simp) = e :=
  DFunLike.ext' (Finset.orderEmbOfFin_unique (by simp)
    (fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)) e.strictMono).symm

private lemma part_applyInsertion_incPart_cast (v : PosComposition) (r j : Fin v.length)
    (h : (v.applyInsertion (.incPart r)).length = v.length :=
      length_applyInsertion_incPart v r) :
    (v.applyInsertion (.incPart r)).part (j.cast h.symm) =
      if j = r then v.part r + 1 else v.part j := by
  have hj : j.val < (v.blocks.set r.val (v.part r + 1)).length := by
    rw [List.length_set]
    exact j.isLt
  change (v.blocks.set r.val (v.part r + 1))[j.val]'hj = _
  rw [List.getElem_set]
  by_cases hjr : j = r
  · subst hjr
    simp
  · have hne : r.val ≠ j.val := fun h1 ↦ hjr (Fin.ext h1.symm)
    simp only [hjr, hne, ↓reduceIte]
    rfl

private lemma part_applyInsertion_insertOne_self (v : PosComposition) (gap : Fin (v.length + 1))
    (h : (v.applyInsertion (.insertOne gap)).length = v.length + 1 :=
      length_applyInsertion_insertOne v gap) :
    (v.applyInsertion (.insertOne gap)).part (gap.cast h.symm) = 1 :=
  List.getElem_insertIdx_self _

private lemma part_applyInsertion_insertOne_succAbove (v : PosComposition)
    (gap : Fin (v.length + 1)) (j : Fin v.length)
    (h : (v.applyInsertion (.insertOne gap)).length = v.length + 1 :=
      length_applyInsertion_insertOne v gap) :
    (v.applyInsertion (.insertOne gap)).part ((gap.succAbove j).cast h.symm) = v.part j := by
  have hlen : (v.blocks.insertIdx gap.val 1).length = v.length + 1 :=
    List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt) 1
  change (v.blocks.insertIdx gap.val 1)[(gap.succAbove j).val]'(by
    rw [hlen]
    exact (gap.succAbove j).isLt) = v.part j
  rcases lt_or_ge j.val gap.val with hj | hj
  · have hval : (gap.succAbove j).val = j.val := by
      rw [Fin.succAbove_of_castSucc_lt gap j hj, Fin.val_castSucc]
    simp only [hval]
    exact List.getElem_insertIdx_of_lt hj _
  · have hval : (gap.succAbove j).val = j.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc gap j hj, Fin.val_succ]
    simp only [hval]
    exact List.getElem_insertIdx_of_gt (Nat.lt_succ_of_le hj) _

private lemma choose_incPart_term_eq (u v : PosComposition) (r : Fin v.length)
    (X : Finset (Fin v.length)) (hc : X.card = u.length)
    (hlen : (v.applyInsertion (.incPart r)).length = v.length :=
      length_applyInsertion_incPart v r) :
    occTerm u (v.applyInsertion (.incPart r))
        (X.map (Fin.castOrderIso hlen.symm).toEmbedding) =
      ∏ i : Fin u.length, Nat.choose
        (if X.orderEmbOfFin hc i = r then (v.part r : ℕ) + 1
          else (v.part (X.orderEmbOfFin hc i) : ℕ))
        (u.part i : ℕ) := by
  let v' := v.applyInsertion (.incPart r)
  let c : Fin v.length ≃o Fin v'.length := Fin.castOrderIso hlen.symm
  rw [occTerm_of_card u v' (by simp [hc]), orderEmbOfFin_map_orderIso c X hc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, c,
    Fin.castOrderIso_apply]
  rw [part_applyInsertion_incPart_cast]
  split_ifs <;> rfl

/-- Inflating part `r` of `v` strictly increases occurrences of `u` if and only if there is an
order embedding `e : Fin u.length ↪o Fin v.length` hitting `r` at some `i₀` such that `u.part i₀ ≤
v.part r + 1` and `u.part i ≤ v.part (e i)` for all `i ≠ i₀`. -/
theorem occ_lt_applyInsertion_incPart_iff (u v : PosComposition) (r : Fin v.length) :
    u.occ v < u.occ (v.applyInsertion (.incPart r)) ↔
      ∃ (e : Fin u.length ↪o Fin v.length) (i₀ : Fin u.length),
        e i₀ = r ∧ (u.part i₀ : ℕ) ≤ v.part r + 1 ∧
          ∀ i : Fin u.length, i ≠ i₀ → u.part i ≤ v.part (e i) := by
  -- Step 1: Express `u.occ (v.applyInsertion (.incPart r))` over `Fin v.length` and note termwise
  -- monotonicity `occTerm u v X ≤ occTerm u v' (X.map c)`.
  set v' := v.applyInsertion (.incPart r)
  have hlen : v'.length = v.length := length_applyInsertion_incPart v r
  let c : Fin v.length ≃o Fin v'.length := Fin.castOrderIso hlen.symm
  have hocc' : u.occ v' =
      ∑ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
        occTerm u v' (X.map c.toEmbedding) := by
    rw [occ_eq_sum_powersetCard u v', sum_powersetCard_map_orderIso c u.length]
  have hterm_le : ∀ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
      occTerm u v X ≤ occTerm u v' (X.map c.toEmbedding) := fun X hX ↦ by
    have hc : X.card = u.length := (Finset.mem_powersetCard.mp hX).2
    rw [occTerm_of_card u v hc, choose_incPart_term_eq u v r X hc]
    refine Finset.prod_le_prod fun i _ ↦ Nat.choose_le_choose _ ?_
    split_ifs with h
    · rw [h]
      exact Nat.le_succ _
    · exact le_rfl
  constructor
  -- Step 2: Forward direction — extract a strictly increasing summand `X` and its index `i₀`.
  · intro hlt
    rw [occ_eq_sum_powersetCard u v, hocc'] at hlt
    obtain ⟨X, hX, hXlt⟩ :
        ∃ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
          occTerm u v X < occTerm u v' (X.map c.toEmbedding) := by
      by_contra! hle
      exact absurd hlt (not_lt_of_ge (Finset.sum_le_sum hle))
    have hc : X.card = u.length := (Finset.mem_powersetCard.mp hX).2
    rw [occTerm_of_card u v hc, choose_incPart_term_eq u v r X hc] at hXlt
    set e := X.orderEmbOfFin hc
    have hr : ∃ i₀ : Fin u.length, e i₀ = r := by
      by_contra! hne
      have hsame :
          (∏ i : Fin u.length, Nat.choose (v.part (e i) : ℕ) (u.part i : ℕ)) =
            ∏ i : Fin u.length, Nat.choose
              (if e i = r then (v.part r : ℕ) + 1 else (v.part (e i) : ℕ)) (u.part i : ℕ) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [hne i]
      exact hXlt.ne hsame
    have hpos : ∀ i : Fin u.length,
        0 < Nat.choose
          (if e i = r then (v.part r : ℕ) + 1 else (v.part (e i) : ℕ)) (u.part i : ℕ) :=
      fun i ↦ Nat.pos_iff_ne_zero.mpr fun h0 ↦ by
        have hzero :
            (∏ j : Fin u.length, Nat.choose
              (if e j = r then (v.part r : ℕ) + 1 else (v.part (e j) : ℕ)) (u.part j : ℕ)) =
              0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        rw [hzero] at hXlt
        exact Nat.not_lt_zero _ hXlt
    rcases hr with ⟨i₀, hi₀⟩
    refine ⟨e, i₀, hi₀, ?_, fun i hii₀ ↦ ?_⟩
    · have hi := hpos i₀
      simp only [hi₀, ↓reduceIte] at hi
      exact Nat.le_of_not_lt fun hgt ↦ absurd (Nat.choose_eq_zero_of_lt hgt ▸ hi) (lt_irrefl 0)
    · have hi := hpos i
      have hne_r : e i ≠ r := fun h ↦ hii₀ (e.injective (h.trans hi₀.symm))
      simp only [hne_r, ↓reduceIte] at hi
      exact Nat.le_of_not_lt fun hgt ↦ absurd (Nat.choose_eq_zero_of_lt hgt ▸ hi) (lt_irrefl 0)
  -- Step 3: Backward direction — evaluate at `X = Finset.univ.map e` where the `i₀` factor grows.
  · rintro ⟨e, i₀, hi₀, hi₀_le, hi_le⟩
    let X : Finset (Fin v.length) := Finset.univ.map e.toEmbedding
    have hX : X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [X]⟩
    have hc : X.card = u.length := (Finset.mem_powersetCard.mp hX).2
    rw [occ_eq_sum_powersetCard u v, hocc']
    refine Finset.sum_lt_sum hterm_le ⟨X, hX, ?_⟩
    rw [occTerm_of_card u v hc, choose_incPart_term_eq u v r X hc, orderEmbOfFin_univ_map e,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀, Nat.choose (v.part (e i) : ℕ) (u.part i : ℕ)) =
          ∏ i ∈ Finset.univ.erase i₀, Nat.choose
            (if e i = r then (v.part r : ℕ) + 1 else (v.part (e i) : ℕ)) (u.part i : ℕ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hner : e i ≠ r := fun h ↦ Finset.ne_of_mem_erase hi (e.injective (h.trans hi₀.symm))
        simp [hner]
    have hrest_pos :
        0 < ∏ i ∈ Finset.univ.erase i₀, Nat.choose (v.part (e i) : ℕ) (u.part i : ℕ) :=
      Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi ↦
        (Nat.choose_pos (hi_le i (Finset.ne_of_mem_erase hi))).ne')
    have hhead_lt :
        Nat.choose (v.part (e i₀) : ℕ) (u.part i₀ : ℕ) <
          Nat.choose
            (if e i₀ = r then (v.part r : ℕ) + 1 else (v.part (e i₀) : ℕ)) (u.part i₀ : ℕ) := by
      simp only [hi₀, ↓reduceIte]
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (u.part i₀).pos.ne'
      rw [ha, Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    rw [← hrest]
    exact Nat.mul_lt_mul_of_pos_right hhead_lt hrest_pos

/-- Inserting `1` at gap `gap` of `v` strictly increases occurrences of `u` if and only if there
is an order embedding `e : Fin u.length ↪o Fin (v.length + 1)` hitting `gap` at some `i₀` such
that `u.part i ≤ v'.part (e i)` for all `i`, where `v' = v.applyInsertion (.insertOne gap)`. -/
theorem occ_lt_applyInsertion_insertOne_iff (u v : PosComposition) (gap : Fin (v.length + 1)) :
    u.occ v < u.occ (v.applyInsertion (.insertOne gap)) ↔
      ∃ (e : Fin u.length ↪o Fin (v.length + 1)) (i₀ : Fin u.length),
        e i₀ = gap ∧
          ∀ i : Fin u.length,
            u.part i ≤ (v.applyInsertion (.insertOne gap)).part
              ((e i).cast (length_applyInsertion_insertOne v gap).symm) := by
  -- Step 1: Split `u.occ (v.applyInsertion (.insertOne gap))` at subsets containing `gap` vs
  -- subsets avoiding `gap`, and identify the avoiding subsum with `u.occ v` via `succAbove`.
  set v' := v.applyInsertion (.insertOne gap)
  have hlen : v'.length = v.length + 1 := length_applyInsertion_insertOne v gap
  let c : Fin (v.length + 1) ≃o Fin v'.length := Fin.castOrderIso hlen.symm
  let S := (Finset.univ : Finset (Fin (v.length + 1))).powersetCard u.length
  let term' : Finset (Fin (v.length + 1)) → ℕ := fun Y ↦ occTerm u v' (Y.map c.toEmbedding)
  have hocc' : u.occ v' = (∑ Y ∈ S.filter (fun Y ↦ gap ∈ Y), term' Y) +
      (∑ Y ∈ S.filter (fun Y ↦ gap ∉ Y), term' Y) := by
    rw [occ_eq_sum_powersetCard u v', sum_powersetCard_map_orderIso c u.length,
      ← Finset.sum_filter_add_sum_filter_not S (fun Y ↦ gap ∈ Y)]
  have hnot : (∑ Y ∈ S.filter (fun Y ↦ gap ∉ Y), term' Y) = u.occ v := by
    rw [occ_eq_sum_powersetCard u v]
    refine (Finset.sum_bij (fun X _ ↦ X.map (Fin.succAboveOrderEmb gap).toEmbedding)
      (fun X hX ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hX).2]⟩,
        by simp [Finset.mem_map, Fin.succAbove_ne]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective (Fin.succAboveOrderEmb gap).toEmbedding h)
      (fun Y hY ↦ ?_) fun X hX ↦ ?_).symm
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hY
      have hmap :
          (Y.preimage (Fin.succAboveOrderEmb gap).toEmbedding
            (Fin.succAboveOrderEmb gap).injective.injOn).map
              (Fin.succAboveOrderEmb gap).toEmbedding = Y := by
        ext y
        simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding,
          Fin.succAboveOrderEmb_apply]
        refine ⟨fun ⟨_, hj, hj_eq⟩ ↦ hj_eq ▸ hj, fun hy ↦ ?_⟩
        obtain ⟨j, hj_eq⟩ := Fin.exists_succAbove_eq (y := gap) (fun h ↦ hY.2 (h ▸ hy))
        exact ⟨j, hj_eq ▸ hy, hj_eq⟩
      exact ⟨_, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simpa using (congrArg Finset.card hmap).trans hY.1.2⟩, hmap⟩
    · have hc : X.card = u.length := (Finset.mem_powersetCard.mp hX).2
      have hc1 : (X.map (Fin.succAboveOrderEmb gap).toEmbedding).card = u.length := by simp [hc]
      dsimp only [term']
      rw [occTerm_of_card u v hc, occTerm_of_card u v' (by simp [hc]),
        orderEmbOfFin_map_orderIso c (X.map (Fin.succAboveOrderEmb gap).toEmbedding) hc1,
        orderEmbOfFin_map_orderEmb (Fin.succAboveOrderEmb gap) X hc]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, c,
        Fin.castOrderIso_apply, Fin.succAboveOrderEmb_apply]
      rw [part_applyInsertion_insertOne_succAbove]
  -- Step 2: Reduce strict inequality to positivity of a `gap`-containing term `term' Y`.
  rw [hocc', hnot]
  have hpos_iff : u.occ v < (∑ Y ∈ S.filter (fun Y ↦ gap ∈ Y), term' Y) + u.occ v ↔
      ∃ Y ∈ S.filter (fun Y ↦ gap ∈ Y), 0 < term' Y := by
    rw [lt_add_iff_pos_left, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
    push Not
    simp only [← Nat.pos_iff_ne_zero]
  rw [hpos_iff]
  constructor
  · rintro ⟨Y, hY, hterm_pos⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hY
    have hc : Y.card = u.length := hY.1.2
    dsimp only [term'] at hterm_pos
    rw [occTerm_of_card u v' (by simp [hc]), orderEmbOfFin_map_orderIso c Y hc] at hterm_pos
    set e := Y.orderEmbOfFin hc
    have hgap_mem : gap ∈ Finset.univ.map e.toEmbedding := by
      rw [Finset.map_orderEmbOfFin_univ Y hc]
      exact hY.2
    rcases Finset.mem_map.mp hgap_mem with ⟨i₀, _, hi₀⟩
    refine ⟨e, i₀, hi₀, fun i ↦ ?_⟩
    by_contra! hlt
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hlt)] at hterm_pos
    exact lt_irrefl 0 hterm_pos
  · rintro ⟨e, i₀, hi₀, hpart⟩
    let Y : Finset (Fin (v.length + 1)) := Finset.univ.map e.toEmbedding
    have hY_card : Y.card = u.length := by simp [Y]
    have hY : Y ∈ S.filter (fun Y ↦ gap ∈ Y) := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY_card⟩,
        Finset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, hi₀⟩⟩
    refine ⟨Y, hY, ?_⟩
    dsimp only [term']
    rw [occTerm_of_card u v' (by simp [hY_card]), orderEmbOfFin_map_orderIso c Y hY_card,
      orderEmbOfFin_univ_map e]
    exact Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Nat.choose_pos (hpart i)).ne')

private def split3Fun {n m : ℕ} (r : Fin n) (t : Fin m)
    (fL : ∀ j : Fin n, j.val < r.val → Fin m) (fR : ∀ j : Fin n, r.val < j.val → Fin m)
    (j : Fin n) : Fin m :=
  if hlt : j.val < r.val then fL j hlt else if _ : j.val = r.val then t else fR j (by omega)

private def split3Emb {n m : ℕ} (r : Fin n) (t : Fin m)
    (fL : ∀ j : Fin n, j.val < r.val → Fin m) (fR : ∀ j : Fin n, r.val < j.val → Fin m)
    (hLL : ∀ j₁ j₂ h1 h2, j₁ < j₂ → fL j₁ h1 < fL j₂ h2)
    (hLt : ∀ j h, fL j h < t) (htR : ∀ j h, t < fR j h)
    (hRR : ∀ j₁ j₂ h1 h2, j₁ < j₂ → fR j₁ h1 < fR j₂ h2) : Fin n ↪o Fin m :=
  OrderEmbedding.ofStrictMono (split3Fun r t fL fR) fun j₁ j₂ hj ↦ by
    dsimp only [split3Fun]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hLL j₁ j₂ h1 h2 hj
    · exact hLt j₁ h1
    · exact lt_trans (hLt j₁ h1) (htR j₂ _)
    · omega
    · omega
    · exact htR j₂ _
    · omega
    · omega
    · exact hRR j₁ j₂ _ _ hj

private lemma split3Emb_of_lt {n m : ℕ} (r : Fin n) (t : Fin m)
    (fL : ∀ j : Fin n, j.val < r.val → Fin m) (fR : ∀ j : Fin n, r.val < j.val → Fin m)
    {hLL hLt htR hRR} (j : Fin n) (hj : j.val < r.val) :
    split3Emb r t fL fR hLL hLt htR hRR j = fL j hj := by
  change split3Fun r t fL fR j = fL j hj
  dsimp only [split3Fun]
  split_ifs
  rfl

private lemma split3Emb_self {n m : ℕ} (r : Fin n) (t : Fin m)
    (fL : ∀ j : Fin n, j.val < r.val → Fin m) (fR : ∀ j : Fin n, r.val < j.val → Fin m)
    {hLL hLt htR hRR} :
    split3Emb r t fL fR hLL hLt htR hRR r = t := by
  change split3Fun r t fL fR r = t
  dsimp only [split3Fun]
  split_ifs with h1 h2
  · exact absurd h1 (lt_irrefl _)
  · rfl
  · exact absurd rfl h2

private lemma split3Emb_of_gt {n m : ℕ} (r : Fin n) (t : Fin m)
    (fL : ∀ j : Fin n, j.val < r.val → Fin m) (fR : ∀ j : Fin n, r.val < j.val → Fin m)
    {hLL hLt htR hRR} (j : Fin n) (hj : r.val < j.val) :
    split3Emb r t fL fR hLL hLt htR hRR j = fR j hj := by
  change split3Fun r t fL fR j = fR j hj
  dsimp only [split3Fun]
  split_ifs <;> [omega; omega; rfl]

private noncomputable def insertPointEmb {n m : ℕ} (e : Fin n ↪o Fin m) (y₀ : Fin m)
    (hy₀ : y₀ ∉ Set.range e) :
    Σ gap : Fin (n + 1),
      { f : Fin (n + 1) ↪o Fin m // f gap = y₀ ∧ ∀ j : Fin n, f (gap.succAbove j) = e j } := by
  classical
  let s := Finset.univ.filter fun j : Fin n ↦ e j < y₀
  let gap : Fin (n + 1) :=
    ⟨s.card, Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n))⟩
  have hlt_iff : ∀ j : Fin n, e j < y₀ ↔ j.val < gap.val := fun j ↦ ⟨fun hj ↦ by
    have hsub : Finset.Iic j ⊆ s := fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_le_of_lt (e.monotone (Finset.mem_Iic.mp hi)) hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact hcard,
  fun hj ↦ by
    by_contra! hge
    have hgt : y₀ < e j := lt_of_le_of_ne hge fun h ↦ hy₀ ⟨j, h.symm⟩
    have hsub : s ⊆ Finset.Iio j := fun i hi ↦
      Finset.mem_Iio.mpr (e.lt_iff_lt.mp (lt_trans (Finset.mem_filter.mp hi).2 hgt))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact absurd (lt_of_lt_of_le hj hcard) (lt_irrefl _)⟩
  let fL : ∀ k : Fin (n + 1), k.val < gap.val → Fin m := fun k hlt ↦
    e ⟨k.val, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp gap.isLt)⟩
  let fR : ∀ k : Fin (n + 1), gap.val < k.val → Fin m := fun k _ ↦
    e ⟨k.val - 1, by have := k.isLt; omega⟩
  let f := split3Emb gap y₀ fL fR (fun _ _ _ _ h ↦ e.strictMono h) (fun _ h ↦ (hlt_iff _).mpr h)
    (fun k h ↦ by
      have hk_lt : k.val - 1 < n := by have := k.isLt; omega
      change y₀ < e ⟨k.val - 1, hk_lt⟩
      have hge : ¬ (⟨k.val - 1, hk_lt⟩ : Fin n).val < gap.val := by simp; omega
      have hle : y₀ ≤ e ⟨k.val - 1, hk_lt⟩ :=
        le_of_not_gt ((hlt_iff ⟨k.val - 1, hk_lt⟩).not.mpr hge)
      exact lt_of_le_of_ne hle fun h' ↦ hy₀ ⟨_, h'.symm⟩)
    (fun _ _ _ _ h ↦ e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  refine ⟨gap, ⟨f, split3Emb_self gap y₀ fL fR, fun j ↦ ?_⟩⟩
  rcases lt_or_ge j.val gap.val with hj | hj
  · rw [Fin.succAbove_of_castSucc_lt gap j hj]
    exact (split3Emb_of_lt gap y₀ fL fR j.castSucc hj).trans (congrArg e (Fin.ext rfl))
  · rw [Fin.succAbove_of_le_castSucc gap j hj]
    exact (split3Emb_of_gt gap y₀ fL fR j.succ (by simp; omega)).trans (congrArg e (Fin.ext rfl))

private lemma insertOne_part_le_of_insertPointEmb {v w : PosComposition}
    (e : Fin v.length ↪o Fin w.length) (he : ∀ j : Fin v.length, v.part j ≤ w.part (e j))
    (y₀ : Fin w.length) (gap : Fin (v.length + 1)) (f : Fin (v.length + 1) ↪o Fin w.length)
    (hf_gap : f gap = y₀) (hf_succ : ∀ j : Fin v.length, f (gap.succAbove j) = e j)
    (k : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).part
      (k.cast (length_applyInsertion_insertOne v gap).symm) ≤ w.part (f k) := by
  rcases eq_or_ne k gap with rfl | hne
  · rw [hf_gap, part_applyInsertion_insertOne_self]
    exact (w.part y₀).pos
  · rcases Fin.exists_succAbove_eq (y := gap) hne with ⟨j, rfl⟩
    rw [part_applyInsertion_insertOne_succAbove, hf_succ j]
    exact he j

/-- Upward closure of prolificity: if `v` is `u`-prolific and `v ≤ w`, then `w` is `u`-prolific. -/
theorem IsProlific.mono {u v w : PosComposition} (hv : u.IsProlific v) (hvw : v ≤ w) :
    u.IsProlific w := by
  rw [isProlific_iff_forall_oneInsertion] at hv ⊢
  obtain ⟨e, he⟩ := le_iff_exists_orderEmbedding.mp hvw
  intro ins
  cases ins with
  | incPart r =>
    -- Step 1: When inflating part `r` of `w`, branch on whether `r ∈ range e`.
    rw [occ_lt_applyInsertion_incPart_iff]
    by_cases hr : r ∈ Set.range e
    · rcases hr with ⟨k, rfl⟩
      obtain ⟨g, i₀, hi₀, hi₀_le, hi_le⟩ :=
        (occ_lt_applyInsertion_incPart_iff u v k).mp (hv (.incPart k))
      refine ⟨g.trans e, i₀, by simp [hi₀], ?_, fun i hii₀ ↦ le_trans (hi_le i hii₀) (he (g i))⟩
      have hvk : (v.part k : ℕ) ≤ w.part (e k) := he k
      omega
    · obtain ⟨gap, f, hf_gap, hf_succ⟩ := insertPointEmb e r hr
      have hpart_le := insertOne_part_le_of_insertPointEmb e he r gap f hf_gap hf_succ
      obtain ⟨g, i₀, hi₀, hg_le⟩ :=
        (occ_lt_applyInsertion_insertOne_iff u v gap).mp (hv (.insertOne gap))
      refine ⟨g.trans f, i₀, by simp [hi₀, hf_gap], ?_,
        fun i _ ↦ le_trans (hg_le i) (hpart_le (g i))⟩
      have hle1 : (u.part i₀ : ℕ) ≤ w.part ((g.trans f) i₀) :=
        le_trans (hg_le i₀) (hpart_le (g i₀))
      simp only [RelEmbedding.coe_trans, Function.comp_apply, hi₀, hf_gap] at hle1
      exact Nat.le_succ_of_le hle1
  | insertOne gap_w =>
    -- Step 2: When inserting `1` at `gap_w`, insert `gap_w` into the shifted embedding of `v`.
    rw [occ_lt_applyInsertion_insertOne_iff]
    set w' := w.applyInsertion (.insertOne gap_w)
    have hlen : w'.length = w.length + 1 := length_applyInsertion_insertOne w gap_w
    let c : Fin (w.length + 1) ≃o Fin w'.length := Fin.castOrderIso hlen.symm
    let e₁ : Fin v.length ↪o Fin w'.length :=
      (e.trans (Fin.succAboveOrderEmb gap_w)).trans c.toOrderEmbedding
    let y₀ : Fin w'.length := c gap_w
    have hy₀ : y₀ ∉ Set.range e₁ :=
      fun ⟨j, hj⟩ ↦ Fin.succAbove_ne gap_w (e j) (c.injective hj)
    have he₁ : ∀ j : Fin v.length, v.part j ≤ w'.part (e₁ j) := fun j ↦ by
      simp only [e₁, RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding,
        Fin.succAboveOrderEmb_apply, c, Fin.castOrderIso_apply]
      rw [part_applyInsertion_insertOne_succAbove]
      exact he j
    obtain ⟨gap_v, f, hf_gap, hf_succ⟩ := insertPointEmb e₁ y₀ hy₀
    have hpart_le := insertOne_part_le_of_insertPointEmb e₁ he₁ y₀ gap_v f hf_gap hf_succ
    obtain ⟨g, i₀, hi₀, hg_le⟩ :=
      (occ_lt_applyInsertion_insertOne_iff u v gap_v).mp (hv (.insertOne gap_v))
    refine ⟨(g.trans f).trans c.symm.toOrderEmbedding, i₀, by simp [hi₀, hf_gap, y₀], fun i ↦ ?_⟩
    simpa [c, Fin.castOrderIso_apply] using le_trans (hg_le i) (hpart_le (g i))

private lemma isProlific_reverse_imp {u v : PosComposition} (h : u.IsProlific v) :
    u.reverse.IsProlific v.reverse := fun w' hw' ↦ by
  rw [← reverse_reverse w', reverse_lt_reverse_iff] at hw'
  rw [← reverse_reverse w', occ_reverse, occ_reverse]
  exact h w'.reverse hw'

/-- Reversal symmetry of prolificity: `v.reverse` is `u.reverse`-prolific if and only if `v` is
`u`-prolific. -/
@[simp, grind =]
theorem isProlific_reverse_iff {u v : PosComposition} :
    u.reverse.IsProlific v.reverse ↔ u.IsProlific v :=
  ⟨fun h ↦ by
    have h' := isProlific_reverse_imp h
    rwa [reverse_reverse, reverse_reverse] at h',
    isProlific_reverse_imp⟩

/-- A positive composition `u` is self-prolific if `u` is `u`-prolific. -/
@[expose]
def IsSelfProlific (u : PosComposition) : Prop := u.IsProlific u

/-- Definitional characterization of `PosComposition.IsSelfProlific`. -/
lemma isSelfProlific_def (u : PosComposition) : u.IsSelfProlific ↔ u.IsProlific u := Iff.rfl

/-- Reversal symmetry of self-prolificity. -/
@[simp, grind =]
theorem isSelfProlific_reverse_iff {u : PosComposition} :
    u.reverse.IsSelfProlific ↔ u.IsSelfProlific := isProlific_reverse_iff

end ProlificCore

/-! ### 2. Minimal Prolific Compositions and Finite Bases -/

section MinimalProlific

/-- A positive composition `v` is minimally `u`-prolific if `v` is minimal among `u`-prolific
compositions in the containment order. -/
@[expose]
def IsMinimalProlific (u v : PosComposition) : Prop := Minimal u.IsProlific v

/-- Definitional characterization of `PosComposition.IsMinimalProlific`. -/
lemma isMinimalProlific_def (u v : PosComposition) :
    u.IsMinimalProlific v ↔ Minimal u.IsProlific v := Iff.rfl

/-- Order-theoretic characterization of minimal `u`-prolific compositions. -/
theorem isMinimalProlific_iff {u v : PosComposition} :
    u.IsMinimalProlific v ↔
      u.IsProlific v ∧ ∀ v' : PosComposition, u.IsProlific v' → v' ≤ v → v' = v := by
  rw [isMinimalProlific_def, minimal_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h a b ↦ (h a b).symm, fun h a b ↦ (h a b).symm⟩

/-- Strict-order characterization of minimal `u`-prolific compositions. -/
theorem isMinimalProlific_iff_forall_lt {u v : PosComposition} :
    u.IsMinimalProlific v ↔ u.IsProlific v ∧ ∀ v' : PosComposition, v' < v → ¬ u.IsProlific v' :=
  minimal_iff_forall_lt

/-- For every `u : PosComposition`, the set of minimal `u`-prolific compositions is an antichain. -/
theorem isAntichain_isMinimalProlific (u : PosComposition) :
    IsAntichain (· ≤ ·) {v : PosComposition | u.IsMinimalProlific v} := fun v₁ hv₁ _ hv₂ hne hle ↦
  hne ((isMinimalProlific_iff.mp hv₂).2 v₁ (isMinimalProlific_iff.mp hv₁).1 hle)

/-- For every `u : PosComposition`, the set of minimal `u`-prolific compositions is finite. -/
theorem finite_isMinimalProlific (u : PosComposition) :
    {v : PosComposition | u.IsMinimalProlific v}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isAntichain_isMinimalProlific u)

/-- The finite antichain basis of minimal `u`-prolific compositions. -/
@[expose]
noncomputable def minimalProlificFinset (u : PosComposition) : Finset PosComposition :=
  (finite_isMinimalProlific u).toFinset

/-- Definitional characterization of `PosComposition.minimalProlificFinset`. -/
lemma minimalProlificFinset_def (u : PosComposition) :
    u.minimalProlificFinset = (finite_isMinimalProlific u).toFinset := rfl

/-- Membership in `u.minimalProlificFinset` characterizes `u.IsMinimalProlific`. -/
@[simp, grind =]
theorem mem_minimalProlificFinset_iff {u v : PosComposition} :
    v ∈ u.minimalProlificFinset ↔ u.IsMinimalProlific v :=
  Set.Finite.mem_toFinset (finite_isMinimalProlific u)

/-- Every `u`-prolific composition lies above some element of `u.minimalProlificFinset`. -/
theorem exists_mem_minimalProlificFinset_le {u v : PosComposition} (hv : u.IsProlific v) :
    ∃ w ∈ u.minimalProlificFinset, w ≤ v := by
  obtain ⟨w, ⟨hw_pro, hwv⟩, hmin⟩ :=
    wellFounded_lt.has_min {w : PosComposition | u.IsProlific w ∧ w ≤ v} ⟨v, hv, le_rfl⟩
  refine ⟨w, mem_minimalProlificFinset_iff.mpr (isMinimalProlific_iff.mpr ⟨hw_pro, ?_⟩), hwv⟩
  intro w' hw'_pro hw'w
  by_contra hne
  exact hmin w' ⟨hw'_pro, hw'w.trans hwv⟩ (lt_of_le_of_ne hw'w hne)

/-- Upper-set basis generation: `v` is `u`-prolific if and only if `w ≤ v` for some `w` in
`u.minimalProlificFinset`. -/
theorem isProlific_iff_exists_mem_minimalProlificFinset_le {u v : PosComposition} :
    u.IsProlific v ↔ ∃ w ∈ u.minimalProlificFinset, w ≤ v :=
  ⟨exists_mem_minimalProlificFinset_le,
    fun ⟨_, hw, hwv⟩ ↦ (mem_minimalProlificFinset_iff.mp hw).1.mono hwv⟩

private lemma isMinimalProlific_reverse_imp {u v : PosComposition}
    (h : u.IsMinimalProlific v) : u.reverse.IsMinimalProlific v.reverse := by
  rw [isMinimalProlific_iff] at h ⊢
  refine ⟨isProlific_reverse_iff.mpr h.1, fun w' hw' hw'v ↦ reverse_injective ?_⟩
  have h1 : w'.reverse ≤ v := by
    rw [← reverse_le_reverse_iff, reverse_reverse]
    exact hw'v
  have h2 : u.IsProlific w'.reverse := by
    rw [← isProlific_reverse_iff, reverse_reverse]
    exact hw'
  simpa only [reverse_reverse] using h.2 w'.reverse h2 h1

/-- Reversal symmetry of minimal `u`-prolific compositions. -/
@[simp, grind =]
theorem isMinimalProlific_reverse_iff {u v : PosComposition} :
    u.reverse.IsMinimalProlific v.reverse ↔ u.IsMinimalProlific v :=
  ⟨fun h ↦ by
    have h' := isMinimalProlific_reverse_imp h
    rwa [reverse_reverse, reverse_reverse] at h',
    isMinimalProlific_reverse_imp⟩

/-- Reversal preserves the cardinality of `minimalProlificFinset`. -/
@[simp, grind =]
theorem card_minimalProlificFinset_reverse (u : PosComposition) :
    u.reverse.minimalProlificFinset.card = u.minimalProlificFinset.card :=
  Finset.card_bij (fun v _ ↦ v.reverse)
    (fun v hv ↦ mem_minimalProlificFinset_iff.mpr
      ((@isMinimalProlific_reverse_iff u v.reverse).mp
        (by simpa using mem_minimalProlificFinset_iff.mp hv)))
    (fun _ _ _ _ h ↦ reverse_injective h)
    (fun w hw ↦ ⟨w.reverse, mem_minimalProlificFinset_iff.mpr
      ((@isMinimalProlific_reverse_iff u w).mpr (mem_minimalProlificFinset_iff.mp hw)),
      reverse_reverse w⟩)

/-- The non-`u`-prolific compositions form a lower set whose canonical forbidden basis is
`u.minimalProlificFinset`. -/
theorem isForbiddenBasis_minimalProlificFinset (u : PosComposition) :
    Order.IsForbiddenBasis {w : PosComposition | ¬ u.IsProlific w}
      (u.minimalProlificFinset : Set PosComposition) := by
  rw [Order.isForbiddenBasis_iff_forall_mem_iff]
  intro v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_minimalProlificFinset_iff,
    isProlific_iff_exists_mem_minimalProlificFinset_le, not_exists, not_and]

end MinimalProlific

/-! ### 3. Multiplicity Base Cases -/

section BaseCases

/-- The single-part composition `one = [1]` occurs `v.size` times in `v`. -/
@[simp, grind =]
theorem occ_one (v : PosComposition) : one.occ v = v.size := by
  rw [occ_def, length_one, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.sort_singleton, blocks_one, List.zipWith,
    List.prod_cons, List.prod_nil, mul_one, PNat.one_coe, Nat.choose_one_right, sum_part]

/-- `one = [1]` is the minimum element of `PosComposition`. -/
theorem one_le (v : PosComposition) : one ≤ v := by
  rw [le_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, v.length_pos⟩) fun i₁ i₂ _ ↦ ?_, fun i ↦ ?_⟩
  · have h1 := i₁.isLt
    have h2 := i₂.isLt
    simp only [length_one] at h1 h2
    omega
  · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
    rw [hi]
    exact (v.part _).pos

/-- Every positive composition is `one`-prolific. -/
theorem isProlific_one (v : PosComposition) : one.IsProlific v := fun _ hvv' ↦ by
  rw [occ_one, occ_one]
  exact size_lt_of_lt hvv'

/-- The minimal `one`-prolific basis is `{one}`. -/
@[simp, grind =]
theorem minimalProlificFinset_one : one.minimalProlificFinset = {one} := by
  ext v
  simp only [mem_minimalProlificFinset_iff, isMinimalProlific_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hmin⟩ ↦ (hmin one (isProlific_one one) (one_le v)).symm, fun h ↦ ?_⟩
  subst h
  exact ⟨isProlific_one one, fun v' _ hv' ↦ le_antisymm hv' (one_le v')⟩

/-- No positive composition is `(singleton 2)`-prolific. -/
theorem not_isProlific_singleton_two (v : PosComposition) : ¬ (singleton 2).IsProlific v := by
  intro hv
  let gap : Fin (v.length + 1) := ⟨v.length, Nat.lt_succ_self _⟩
  obtain ⟨_, i₀, hi₀, hpart⟩ := (occ_lt_applyInsertion_insertOne_iff (singleton 2) v gap).mp
    (isProlific_iff_forall_oneInsertion.mp hv (.insertOne gap))
  have h1 := hpart i₀
  rw [part_singleton, hi₀, part_applyInsertion_insertOne_self] at h1
  exact absurd h1 (by decide)

/-- The minimal `(singleton 2)`-prolific basis is empty. -/
@[simp, grind =]
theorem minimalProlificFinset_singleton_two : (singleton 2).minimalProlificFinset = ∅ := by
  ext v
  simp only [mem_minimalProlificFinset_iff, isMinimalProlific_iff, Finset.notMem_empty,
    iff_false, not_and]
  exact fun hv ↦ absurd hv (not_isProlific_singleton_two v)

end BaseCases

end PosComposition

/-! ### 4. Albert–Tannock Prolific Multiplicity Conjecture and Base Witnesses -/

section Conjecture

/-- **Albert–Tannock Prolific Multiplicity Conjecture** (open problem): for every nonnegative
integer `r : ℕ`, there exists a positive composition `u` whose minimal `u`-prolific basis
`u.minimalProlificFinset` has cardinality `r`.

Reference: Michael Albert and Murray Tannock, *Prolific Compositions*, Discrete Mathematics &
Theoretical Computer Science, Vol. 21 no. 2, Permutation Patterns, #10, 2019,
DOI: `10.23638/DMTCS-21-2-10`. -/
@[expose]
def AlbertTannockProlificConjecture : Prop :=
  ∀ r : ℕ, ∃ u : PosComposition, u.minimalProlificFinset.card = r

/-- Definitional equality for `Combinatorics.AlbertTannockProlificConjecture`. -/
lemma albertTannockProlificConjecture_def :
    AlbertTannockProlificConjecture =
      (∀ r : ℕ, ∃ u : PosComposition, u.minimalProlificFinset.card = r) := rfl

/-- Unfolding equivalence for `Combinatorics.AlbertTannockProlificConjecture`. -/
theorem albertTannockProlificConjecture_iff :
    AlbertTannockProlificConjecture ↔
      ∀ r : ℕ, ∃ u : PosComposition, u.minimalProlificFinset.card = r := Iff.rfl

/-- Conditional elimination for `Combinatorics.AlbertTannockProlificConjecture`. -/
theorem exists_card_minimalProlificFinset_eq_of_conjecture
    (h : AlbertTannockProlificConjecture) (r : ℕ) :
    ∃ u : PosComposition, u.minimalProlificFinset.card = r :=
  h r

/-- Multiplicity `r = 0` is unconditionally realized by `PosComposition.singleton 2`. -/
theorem exists_card_minimalProlificFinset_eq_zero :
    ∃ u : PosComposition, u.minimalProlificFinset.card = 0 :=
  ⟨PosComposition.singleton 2, by simp⟩

/-- Multiplicity `r = 1` is unconditionally realized by `PosComposition.one`. -/
theorem exists_card_minimalProlificFinset_eq_one :
    ∃ u : PosComposition, u.minimalProlificFinset.card = 1 :=
  ⟨PosComposition.one, by simp⟩

end Conjecture

end Combinatorics
