module

public import PaperLib.Combinatorics.Additive.GaoConstant

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Erdős–Ginzburg–Ziv Constant for `C_m × C_2` with `m` Even

This module determines the Erdős–Ginzburg–Ziv exponent-length constant `s_m(C_m × C_2) = 2 * m + 1`
for every even integer `m ≥ 2`, together with its `4 * m`-product-one subsequence corollary at
length `5 * m + 1` and exact sharpness lower bounds at length `2 * m`, under standard Lean axioms.

## Proof overview

- **Base case `C_2 × C_2`**: since `|ZMod 2 × ZMod 2| = 4`, every multiset of cardinality at
  least `5` contains a repeated element `(a, b)`, and `(a, b) + (a, b) = (0, 0)`. Conversely, the
  `4`-element multiset of all elements of `ZMod 2 × ZMod 2` contains no `2`-element zero-sum
  submultiset.
- **Inductive lifting for `m = 2 * k` (`1 ≤ k`)**: projecting along the canonical additive
  homomorphism `ZMod (2 * k) × ZMod 2 →+ ZMod 2 × ZMod 2` extracts `2 * k - 1` disjoint
  `2`-element blocks whose sums lie in the cyclic kernel `{(2 * x, 0) : x ∈ ZMod k} ≅ ZMod k`,
  and applying `ZMod.erdos_ginzburg_ziv_multiset` selects `k` blocks summing to `(0, 0)`.
- **Multiplicative transfer & `4 * m`-subsequence corollary**: transferring across
  `e : G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod 2)` yields `m`-product-one
  subsequences at length `2 * m + 1`, and iterating four extractions yields `4 * m`-product-one
  subsequences at length `5 * m + 1`.
- **Sharpness**: `(0, 0)^[m - 1] + (1, 0)^[m - 1] + {(0, 1), (1, 1)}` of cardinality `2 * m` has
  no `m`-element zero-sum submultiset for any `m ≥ 2`.

## Main declarations

- `ZMod.exists_submultiset_card_two_sum_eq_zero_prod_two`: `5 ≤ S.card` implies a `2`-element
  zero-sum submultiset in `ZMod 2 × ZMod 2`.
- `ZMod.exists_not_submultiset_card_two_sum_eq_zero_prod_two`: sharpness witness of cardinality `4`
  in `ZMod 2 × ZMod 2`.
- `ZMod.exists_submultiset_card_sum_eq_zero_prod_two`: for even `m ≥ 2`, `2 * m + 1 ≤ S.card`
  implies an `m`-element zero-sum submultiset in `ZMod m × ZMod 2`.
- `ZMod.exists_not_submultiset_card_sum_eq_zero_prod_two`: sharpness witness of cardinality `2 * m`
  in `ZMod m × ZMod 2` (`m ≥ 2`).
- `Multiset.hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo`: multiplicative
  `m`-product-one subsequence theorem for
  `G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod 2)`.
- `Multiset.hasProdOneSubseq_four_mul_of_cyclicProdTwo`: `4 * m`-product-one subsequence theorem at
  length `≥ 5 * m + 1`.
- `Multiset.exists_not_hasProdOneSubseq_two_mul_cyclicProdTwo`: multiplicative sharpness witness at
  cardinality `2 * m`.
- `ZMod.exists_submultiset_card_four_sum_eq_zero_zmod4_prod_two`,
  `ZMod.exists_not_submultiset_card_four_sum_eq_zero_zmod4_prod_two`,
  `Multiset.exists_hasProdOneSubseq_four_zmod4_prod_two`,
  `Multiset.exists_not_hasProdOneSubseq_four_zmod4_prod_two`: concrete non-vacuity and sharpness
  witnesses on `ZMod 4 × ZMod 2` and `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`.
-/

@[expose] public section

namespace CyclicProdTwoHelpers

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, Multiset.map_zero f⟩
  | cons b T' ih =>
    rcases Multiset.mem_map.mp (Multiset.mem_of_le h (Multiset.mem_cons_self b T')) with
      ⟨a, ha, rfl⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, Multiset.cons_le_cons a hT₁, by simp [hmap]⟩

private lemma multiset_card_sum {α : Type*} {𝓜 : Multiset (Multiset α)} {d : ℕ}
    (h : ∀ U ∈ 𝓜, U.card = d) : 𝓜.sum.card = 𝓜.card * d := by
  induction 𝓜 using Multiset.induction_on with
  | empty => simp
  | cons U 𝓜 ih =>
    have hU : U.card = d := h U (Multiset.mem_cons_self U 𝓜)
    have h𝓜 : ∀ V ∈ 𝓜, V.card = d := fun V hV ↦ h V (Multiset.mem_cons_of_mem hV)
    rw [Multiset.sum_cons, Multiset.card_add, hU, ih h𝓜, Multiset.card_cons, add_mul, one_mul,
      add_comm]

private lemma multiset_sum_sum {M : Type*} [AddCommMonoid M] (𝓜 : Multiset (Multiset M)) :
    𝓜.sum.sum = (𝓜.map Multiset.sum).sum := by
  induction 𝓜 using Multiset.induction_on with
  | empty => simp
  | cons U 𝓜 ih =>
    rw [Multiset.sum_cons, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons]

private lemma multiset_map_fst_sum {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (T : Multiset (A × B)) : (T.map Prod.fst).sum = T.sum.1 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons p T ih => simp [ih]

private lemma multiset_map_snd_sum {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (T : Multiset (A × B)) : (T.map Prod.snd).sum = T.sum.2 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons p T ih => simp [ih]

private lemma multiset_prod_map_ofAdd {M : Type*} [AddCommMonoid M] (t : Multiset M) :
    (t.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd t.sum := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons x tl ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, ofAdd_add]

private def mulProdEquiv (A B : Type*) [AddZeroClass A] [AddZeroClass B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun p := (Multiplicative.ofAdd p.toAdd.1, Multiplicative.ofAdd p.toAdd.2)
  invFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by simp [Prod.mul_def, toAdd_mul, ofAdd_add]

private lemma le_replicate_zero_add_one {α : Type*} {k₁ k₂ : ℕ} {a b : α} {t : Multiset α}
    (h : t ≤ Multiset.replicate k₁ a + Multiset.replicate k₂ b) :
    ∃ i ≤ k₁, ∃ j ≤ k₂, t = Multiset.replicate i a + Multiset.replicate j b := by
  classical
  induction k₁ generalizing t with
  | zero =>
    rw [Multiset.replicate_zero, zero_add] at h
    refine ⟨0, le_rfl, t.card,
      (Multiset.card_le_card h).trans_eq (Multiset.card_replicate _ _), ?_⟩
    simpa using Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦
      Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hx)⟩
  | succ k₁ ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    by_cases ha : a ∈ t
    · rcases Multiset.exists_cons_of_mem ha with ⟨t', rfl⟩
      rcases ih ((Multiset.cons_le_cons_iff a).mp h) with ⟨i, hi, j, hj, rfl⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, j, hj,
        by simp [Multiset.replicate_succ, Multiset.cons_add]⟩
    · have ht : t ≤ Multiset.replicate k₁ a + Multiset.replicate k₂ b := by
        rw [Multiset.le_iff_count] at h ⊢
        intro x
        have hx := h x
        by_cases hxa : x = a
        · subst hxa; simp [Multiset.count_eq_zero.mpr ha]
        · simpa [Multiset.count_cons_of_ne hxa] using hx
      rcases ih ht with ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, Nat.le_succ_of_le hi, j, hj, rfl⟩

private lemma zmod_not_zero_sum_zero_one {n : ℕ} (hn : 2 ≤ n) {t : Multiset (ZMod n)}
    (ht : t ≤ Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1) (htc : t.card = n) :
    t.sum ≠ 0 := by
  rcases le_replicate_zero_add_one ht with ⟨i, hi, j, hj, rfl⟩
  simp only [Multiset.card_add, Multiset.card_replicate] at htc
  intro hsum0
  simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, zero_add, nsmul_one] at hsum0
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    ((ZMod.natCast_eq_zero_iff j n).mp hsum0)

end CyclicProdTwoHelpers

namespace ZMod

section BaseCase

/-- Every multiset of cardinality at least `5` over `ZMod 2 × ZMod 2` contains a `2`-element
zero-sum submultiset. -/
theorem exists_submultiset_card_two_sum_eq_zero_prod_two {S : Multiset (ZMod 2 × ZMod 2)}
    (hS : 5 ≤ S.card) : ∃ T ≤ S, T.card = 2 ∧ T.sum = 0 := by
  classical
  have hnot_nodup : ¬ S.Nodup := by
    intro hnd
    have hle : S.card ≤ Fintype.card (ZMod 2 × ZMod 2) :=
      (Multiset.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
    have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    omega
  rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
  push Not at hnot_nodup
  rcases hnot_nodup with ⟨a, ha⟩
  refine ⟨Multiset.replicate 2 a, Multiset.le_count_iff_replicate_le.mp (by omega),
    Multiset.card_replicate 2 a, ?_⟩
  rw [Multiset.sum_replicate]
  fin_cases a <;> decide

/-- Sharpness witness for `C₂ × C₂`: the `4`-element multiset consisting of all elements of
`ZMod 2 × ZMod 2` has no `2`-element zero-sum submultiset. -/
theorem exists_not_submultiset_card_two_sum_eq_zero_prod_two :
    ∃ S : Multiset (ZMod 2 × ZMod 2), S.card = 4 ∧ ¬ ∃ T ≤ S, T.card = 2 ∧ T.sum = 0 := by
  let S : Multiset (ZMod 2 × ZMod 2) := (Finset.univ : Finset (ZMod 2 × ZMod 2)).val
  refine ⟨S, by decide, ?_⟩
  rintro ⟨T, hTS, hTc, hT0⟩
  have hnd : T.Nodup := Multiset.nodup_of_le hTS (Finset.univ : Finset (ZMod 2 × ZMod 2)).nodup
  rcases Multiset.card_eq_two.mp hTc with ⟨a, b, rfl⟩
  have hab : a ≠ b :=
    fun heq ↦ (Multiset.nodup_cons.mp hnd).1 (Multiset.mem_singleton.mpr heq)
  rw [Multiset.sum_pair] at hT0
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact absurd hT0 (by decide)

end BaseCase

section EvenLifting

private def projProdTwo (k : ℕ) : ZMod (2 * k) × ZMod 2 →+ ZMod 2 × ZMod 2 where
  toFun p := (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) p.1, p.2)
  map_zero' := by simp
  map_add' p q := by simp [Prod.add_def, map_add]

private def prodTwoKernelHom (k : ℕ) [NeZero k] : ZMod k →+ ZMod (2 * k) × ZMod 2 where
  toFun y := (((2 * y.val : ℕ) : ZMod (2 * k)), 0)
  map_zero' := by simp
  map_add' x y := by
    have hdiv := Nat.div_add_mod (x.val + y.val) k
    rw [Prod.mk_add_mk, zero_add, ZMod.val_add]
    refine Prod.ext ?_ rfl
    have hmul : 2 * ((x.val + y.val) % k) + (2 * k) * ((x.val + y.val) / k) =
        2 * x.val + 2 * y.val := by linear_combination 2 * hdiv
    have hcast : ((2 * ((x.val + y.val) % k) + (2 * k) * ((x.val + y.val) / k) : ℕ) :
        ZMod (2 * k)) = ((2 * x.val + 2 * y.val : ℕ) : ZMod (2 * k)) := congrArg Nat.cast hmul
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast

private lemma prodTwoKernelHom_div {k : ℕ} [NeZero k] (hk : 0 < k) {x : ZMod (2 * k) × ZMod 2}
    (hx : projProdTwo k x = 0) :
    prodTwoKernelHom k ((x.1.val / 2 : ℕ) : ZMod k) = x := by
  have _ : NeZero (2 * k) := ⟨(Nat.mul_pos (by decide) hk).ne'⟩
  rcases Prod.ext_iff.mp hx with ⟨hx1, hx2⟩
  have hcast_x : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) x.1 = (x.1.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x.1]
    exact map_natCast _ x.1.val
  have hdvd : 2 ∣ x.1.val := (ZMod.natCast_eq_zero_iff x.1.val 2).mp (hcast_x.symm.trans hx1)
  have hdiv_lt : x.1.val / 2 < k :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (x.1.val_lt.trans_eq (mul_comm 2 k))
  apply Prod.ext
  · simp only [prodTwoKernelHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.val_natCast_of_lt hdiv_lt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  · exact hx2.symm

private lemma extract_two_blocks {k : ℕ} {S : Multiset (ZMod (2 * k) × ZMod 2)}
    (hS : 4 * k + 1 ≤ S.card) :
    ∀ j ≤ 2 * k - 1,
      ∃ 𝓜 : Multiset (Multiset (ZMod (2 * k) × ZMod 2)),
        ∃ R : Multiset (ZMod (2 * k) × ZMod 2),
          𝓜.card = j ∧ 𝓜.sum + R = S ∧
          ∀ U ∈ 𝓜, U.card = 2 ∧ projProdTwo k U.sum = 0
  | 0, _ => ⟨0, S, by simp, by simp, by simp⟩
  | j + 1, hj => by
    rcases extract_two_blocks hS j (Nat.le_of_succ_le hj) with ⟨𝓜, R, h𝓜c, hsum, h𝓜⟩
    have hRcard : 5 ≤ (R.map (projProdTwo k)).card := by
      have h𝓜sum_card : 𝓜.sum.card = j * 2 :=
        (CyclicProdTwoHelpers.multiset_card_sum fun U hU ↦ (h𝓜 U hU).1).trans (by rw [h𝓜c])
      have hsc : j * 2 + R.card = S.card := by
        rw [← h𝓜sum_card, ← Multiset.card_add, hsum]
      rw [Multiset.card_map]
      omega
    rcases exists_submultiset_card_two_sum_eq_zero_prod_two hRcard with ⟨U', hU'R, hU'c, hU'sum⟩
    rcases CyclicProdTwoHelpers.exists_le_of_le_map (projProdTwo k) hU'R with ⟨U, hUR, rfl⟩
    rcases Multiset.le_iff_exists_add.mp hUR with ⟨R', rfl⟩
    refine ⟨U ::ₘ 𝓜, R', by simp [h𝓜c], ?_, ?_⟩
    · rw [Multiset.sum_cons, ← hsum]; ac_rfl
    · intro V hV
      rcases Multiset.mem_cons.mp hV with rfl | hV
      · exact ⟨by simpa using hU'c, by simpa [map_multiset_sum] using hU'sum⟩
      · exact h𝓜 V hV

/-- For every even integer `m ≥ 2`, every multiset of cardinality at least `2 * m + 1` over
`ZMod m × ZMod 2` contains an `m`-element zero-sum submultiset. -/
theorem exists_submultiset_card_sum_eq_zero_prod_two {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {S : Multiset (ZMod m × ZMod 2)} (hS : 2 * m + 1 ≤ S.card) :
    ∃ T ≤ S, T.card = m ∧ T.sum = 0 := by
  rcases even_iff_two_dvd.mp hm_even with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have _ : NeZero k := ⟨by omega⟩
  have hS' : 4 * k + 1 ≤ S.card := by omega
  rcases extract_two_blocks hS' (2 * k - 1) le_rfl with ⟨𝓜, R, h𝓜c, hsum, h𝓜⟩
  let q : Multiset (ZMod (2 * k) × ZMod 2) → ZMod k := fun U ↦ ((U.sum.1.val / 2 : ℕ) : ZMod k)
  have hq_card : 2 * k - 1 ≤ (𝓜.map q).card := by simp [h𝓜c]
  rcases ZMod.erdos_ginzburg_ziv_multiset (𝓜.map q) hq_card with ⟨w, hw_le, hw_card, hw_sum⟩
  rcases CyclicProdTwoHelpers.exists_le_of_le_map q hw_le with ⟨𝓑, h𝓑_le, rfl⟩
  have h𝓑_card : 𝓑.card = k := by simpa using hw_card
  have h𝓑_mem : ∀ U ∈ 𝓑, U.card = 2 ∧ projProdTwo k U.sum = 0 :=
    fun U hU ↦ h𝓜 U (Multiset.mem_of_le h𝓑_le hU)
  refine ⟨𝓑.sum, ?_, ?_, ?_⟩
  · rcases Multiset.le_iff_exists_add.mp h𝓑_le with ⟨𝓒, rfl⟩
    rw [Multiset.sum_add] at hsum
    have hle : 𝓑.sum ≤ 𝓑.sum + 𝓒.sum + R := le_self_add.trans le_self_add
    simpa [add_assoc, hsum] using hle
  · rw [CyclicProdTwoHelpers.multiset_card_sum (fun U hU ↦ (h𝓑_mem U hU).1), h𝓑_card, mul_comm]
  · rw [CyclicProdTwoHelpers.multiset_sum_sum]
    have hmap_eq : 𝓑.map Multiset.sum = 𝓑.map (fun U ↦ prodTwoKernelHom k (q U)) :=
      Multiset.map_congr rfl fun U hU ↦
        (prodTwoKernelHom_div hk (h𝓑_mem U hU).2).symm
    have hcomp :
        𝓑.map (fun U ↦ prodTwoKernelHom k (q U)) = (𝓑.map q).map (prodTwoKernelHom k) :=
      (Multiset.map_map (prodTwoKernelHom k) q 𝓑).symm
    rw [hmap_eq, hcomp, ← map_multiset_sum, hw_sum, map_zero]

/-- Sharpness witness for `C_m × C_2`: for every integer `m ≥ 2`, the multiset
`(0, 0)^[m - 1] + (1, 0)^[m - 1] + {(0, 1), (1, 1)}` of cardinality `2 * m` in
`ZMod m × ZMod 2` contains no `m`-element zero-sum submultiset. -/
theorem exists_not_submultiset_card_sum_eq_zero_prod_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : Multiset (ZMod m × ZMod 2), S.card = 2 * m ∧ ¬ ∃ T ≤ S, T.card = m ∧ T.sum = 0 := by
  have _ : Fact (1 < m) := ⟨by omega⟩
  let S₀ : Multiset (ZMod m × ZMod 2) :=
    Multiset.replicate (m - 1) (0, 0) + Multiset.replicate (m - 1) (1, 0)
  let S : Multiset (ZMod m × ZMod 2) := (0, 1) ::ₘ (1, 1) ::ₘ S₀
  have hSc : S.card = 2 * m := by
    simp only [S, S₀, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    omega
  refine ⟨S, hSc, ?_⟩
  rintro ⟨T, hTS, hTc, hT0⟩
  have hS₀_snd : ∀ x ∈ S₀, x.2 = 0 := by
    intro x hx
    simp only [S₀, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have h01_ne_11 : ((0, 1) : ZMod m × ZMod 2) ≠ (1, 1) := by
    intro h
    exact absurd (congrArg Prod.fst h) zero_ne_one
  have hT_snd : (T.map Prod.snd).sum = 0 := by
    rw [CyclicProdTwoHelpers.multiset_map_snd_sum, hT0]
    rfl
  have hsnd_zero_of_le : ∀ U : Multiset (ZMod m × ZMod 2), U ≤ S₀ → (U.map Prod.snd).sum = 0 := by
    intro U hU
    have hmem : ∀ y ∈ U.map Prod.snd, y = (0 : ZMod 2) := by
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hS₀_snd x (Multiset.mem_of_le hU hx)
    rw [Multiset.eq_replicate.mpr ⟨rfl, hmem⟩, Multiset.sum_replicate, smul_zero]
  have hle_cons : ∀ {a : ZMod m × ZMod 2} {U R : Multiset (ZMod m × ZMod 2)},
      U ≤ a ::ₘ R → a ∉ U → U ≤ R := by
    classical
    intro a U R hU ha
    rw [Multiset.le_iff_count] at hU ⊢
    intro x
    by_cases hx : x = a
    · subst hx; simp [Multiset.count_eq_zero.mpr ha]
    · simpa [Multiset.count_cons_of_ne hx] using hU x
  by_cases h01 : (0, 1) ∈ T <;> by_cases h11 : (1, 1) ∈ T
  · rcases Multiset.exists_cons_of_mem h01 with ⟨T₁, rfl⟩
    have h11' : (1, 1) ∈ T₁ := by
      rcases Multiset.mem_cons.mp h11 with heq | hmem
      · exact absurd heq.symm h01_ne_11
      · exact hmem
    rcases Multiset.exists_cons_of_mem h11' with ⟨T₀, rfl⟩
    have hT₀_le : T₀ ≤ S₀ :=
      (Multiset.cons_le_cons_iff (1, 1)).mp ((Multiset.cons_le_cons_iff (0, 1)).mp hTS)
    have hT₀_fst :
        T₀.map Prod.fst ≤ Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1 := by
      simpa [S₀, Multiset.map_add, Multiset.map_replicate] using
        Multiset.map_le_map (f := Prod.fst) hT₀_le
    rcases CyclicProdTwoHelpers.le_replicate_zero_add_one hT₀_fst with ⟨i, hi, j, hj, hT₀_eq⟩
    have hT₀c : T₀.card = m - 2 := by simp only [Multiset.card_cons] at hTc; omega
    have hij : i + j = m - 2 := by
      have hcard : (T₀.map Prod.fst).card = m - 2 := by simpa using hT₀c
      rw [hT₀_eq, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hcard
      exact hcard
    have hfst0 : ((0, 1) ::ₘ (1, 1) ::ₘ T₀).sum.1 = 0 := congrArg Prod.fst hT0
    have hT₀sum : (T₀.map Prod.fst).sum = (j : ZMod m) := by
      rw [hT₀_eq, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, nsmul_zero,
        zero_add, nsmul_one]
    have h1j : ((1 + j : ℕ) : ZMod m) = 0 := by
      have hfst' : (1 : ZMod m) + (T₀.map Prod.fst).sum = 0 := by
        simpa [Multiset.sum_cons, CyclicProdTwoHelpers.multiset_map_fst_sum] using hfst0
      rw [hT₀sum] at hfst'
      simpa [Nat.cast_add] using hfst'
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff (1 + j) m).mp h1j)
  · rcases Multiset.exists_cons_of_mem h01 with ⟨T₀, rfl⟩
    have hT₀_le : T₀ ≤ S₀ :=
      hle_cons ((Multiset.cons_le_cons_iff (0, 1)).mp hTS)
        fun hm1 ↦ h11 (Multiset.mem_cons_of_mem hm1)
    have hT₀_snd := hsnd_zero_of_le T₀ hT₀_le
    simp only [Multiset.map_cons, Multiset.sum_cons, hT₀_snd, add_zero] at hT_snd
    exact absurd hT_snd (by decide)
  · rcases Multiset.exists_cons_of_mem h11 with ⟨T₀, rfl⟩
    have hT₀_le : T₀ ≤ S₀ :=
      (Multiset.cons_le_cons_iff (1, 1)).mp (hle_cons hTS h01)
    have hT₀_snd := hsnd_zero_of_le T₀ hT₀_le
    simp only [Multiset.map_cons, Multiset.sum_cons, hT₀_snd, add_zero] at hT_snd
    exact absurd hT_snd (by decide)
  · have hT_le : T ≤ S₀ := hle_cons (hle_cons hTS h01) h11
    have hT_fst :
        T.map Prod.fst ≤ Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1 := by
      simpa [S₀, Multiset.map_add, Multiset.map_replicate] using
        Multiset.map_le_map (f := Prod.fst) hT_le
    exact CyclicProdTwoHelpers.zmod_not_zero_sum_zero_one hm hT_fst (by simpa using hTc)
      (by rw [CyclicProdTwoHelpers.multiset_map_fst_sum, hT0]; rfl)

end EvenLifting

end ZMod

namespace Multiset

/-- For every even integer `m ≥ 2` and any group `G` isomorphic to
`Multiplicative (ZMod m) × Multiplicative (ZMod 2)`, every multiset over `G` of cardinality at
least `2 * m + 1` has an `m`-product-one subsequence. -/
theorem hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo {G : Type*} [Group G]
    {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    (e : G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod 2))
    {S : Multiset G} (hS : 2 * m + 1 ≤ S.card) : S.HasProdOneSubseq m := by
  let f : G ≃* Multiplicative (ZMod m × ZMod 2) :=
    e.trans (CyclicProdTwoHelpers.mulProdEquiv (ZMod m) (ZMod 2)).symm
  rw [← hasProdOneSubseq_map_mulEquiv_iff f]
  let s : Multiset (ZMod m × ZMod 2) := (S.map f).map Multiplicative.toAdd
  have hs : 2 * m + 1 ≤ s.card := by simpa [s] using hS
  rcases ZMod.exists_submultiset_card_sum_eq_zero_prod_two hm hm_even hs with ⟨t, hts, htc, htsum⟩
  refine ⟨t.map Multiplicative.ofAdd, ?_, by simpa using htc, ?_⟩
  · simpa [s] using map_le_map (f := Multiplicative.ofAdd) hts
  · rw [isProdOne_iff_prod_eq_one, CyclicProdTwoHelpers.multiset_prod_map_ofAdd, htsum, ofAdd_zero]

/-- For every even integer `m ≥ 2` and any group `G` isomorphic to
`Multiplicative (ZMod m) × Multiplicative (ZMod 2)`, every multiset over `G` of cardinality at
least `5 * m + 1` has a `4 * m`-product-one subsequence. -/
theorem hasProdOneSubseq_four_mul_of_cyclicProdTwo {G : Type*} [Group G]
    {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    (e : G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod 2))
    {S : Multiset G} (hS : 5 * m + 1 ≤ S.card) : S.HasProdOneSubseq (4 * m) := by
  obtain ⟨T₁, hT₁, hc1, hp1⟩ :=
    hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo hm hm_even e (S := S) (by omega)
  rcases le_iff_exists_add.mp hT₁ with ⟨R₁, rfl⟩
  have hR₁ : 4 * m + 1 ≤ R₁.card := by rw [card_add, hc1] at hS; omega
  obtain ⟨T₂, hT₂, hc2, hp2⟩ :=
    hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo hm hm_even e (S := R₁) (by omega)
  rcases le_iff_exists_add.mp hT₂ with ⟨R₂, rfl⟩
  have hR₂ : 3 * m + 1 ≤ R₂.card := by rw [card_add, hc2] at hR₁; omega
  obtain ⟨T₃, hT₃, hc3, hp3⟩ :=
    hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo hm hm_even e (S := R₂) (by omega)
  rcases le_iff_exists_add.mp hT₃ with ⟨R₃, rfl⟩
  have hR₃ : 2 * m + 1 ≤ R₃.card := by rw [card_add, hc3] at hR₂; omega
  obtain ⟨T₄, hT₄, hc4, hp4⟩ :=
    hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo hm hm_even e (S := R₃) hR₃
  have hsum : T₁ + (T₂ + (T₃ + T₄)) ≤ T₁ + (T₂ + (T₃ + R₃)) :=
    add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hT₄))
  refine ⟨T₁ + (T₂ + (T₃ + T₄)), hsum, ?_, hp1.add (hp2.add (hp3.add hp4))⟩
  simp only [card_add, hc1, hc2, hc3, hc4]
  ring

/-- Multiplicative sharpness witness for `C_m × C_2`: for every `m ≥ 2` and any group `G`
isomorphic to `Multiplicative (ZMod m) × Multiplicative (ZMod 2)`, there exists a multiset over
`G` of cardinality `2 * m` with no `m`-product-one subsequence. -/
theorem exists_not_hasProdOneSubseq_two_mul_cyclicProdTwo {G : Type*} [Group G]
    {m : ℕ} (hm : 2 ≤ m)
    (e : G ≃* Multiplicative (ZMod m) × Multiplicative (ZMod 2)) :
    ∃ S : Multiset G, S.card = 2 * m ∧ ¬ S.HasProdOneSubseq m := by
  let f : G ≃* Multiplicative (ZMod m × ZMod 2) :=
    e.trans (CyclicProdTwoHelpers.mulProdEquiv (ZMod m) (ZMod 2)).symm
  rcases ZMod.exists_not_submultiset_card_sum_eq_zero_prod_two hm with ⟨s, hs, hno⟩
  let S' : Multiset (Multiplicative (ZMod m × ZMod 2)) := s.map Multiplicative.ofAdd
  refine ⟨S'.map f.symm, by simp [S', hs], ?_⟩
  intro hsub
  rw [← hasProdOneSubseq_map_mulEquiv_iff f, map_map] at hsub
  have hid : S'.map (f ∘ f.symm) = S' := by simp
  rw [hid] at hsub
  rcases hsub with ⟨T, hTS', hTc, hT1⟩
  rcases CyclicProdTwoHelpers.exists_le_of_le_map Multiplicative.ofAdd hTS' with ⟨t, hts, rfl⟩
  rw [isProdOne_iff_prod_eq_one, CyclicProdTwoHelpers.multiset_prod_map_ofAdd] at hT1
  exact hno ⟨t, hts, by simpa using hTc, Multiplicative.ofAdd.injective hT1⟩

end Multiset

namespace ZMod

/-- Non-vacuity witness on `ZMod 4 × ZMod 2` at cardinality `2 * 4 + 1 = 9`. -/
theorem exists_submultiset_card_four_sum_eq_zero_zmod4_prod_two :
    ∃ S : Multiset (ZMod 4 × ZMod 2), S.card = 9 ∧ ∃ T ≤ S, T.card = 4 ∧ T.sum = 0 := by
  refine ⟨Multiset.replicate 9 (0, 0), Multiset.card_replicate 9 (0, 0), ?_⟩
  exact exists_submultiset_card_sum_eq_zero_prod_two (by decide) ⟨2, rfl⟩ (by simp)

/-- Concrete sharpness witness on `ZMod 4 × ZMod 2` at cardinality `2 * 4 = 8`. -/
theorem exists_not_submultiset_card_four_sum_eq_zero_zmod4_prod_two :
    ∃ S : Multiset (ZMod 4 × ZMod 2), S.card = 8 ∧ ¬ ∃ T ≤ S, T.card = 4 ∧ T.sum = 0 :=
  exists_not_submultiset_card_sum_eq_zero_prod_two (by decide)

end ZMod

namespace Multiset

/-- Concrete non-vacuity witness on `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)` at
cardinality `2 * 4 + 1 = 9`. -/
theorem exists_hasProdOneSubseq_four_zmod4_prod_two :
    ∃ S : Multiset (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
      S.card = 9 ∧ S.HasProdOneSubseq 4 :=
  ⟨replicate 9 1, card_replicate 9 1,
    hasProdOneSubseq_of_card_ge_two_mul_add_one_cyclicProdTwo (by decide) ⟨2, rfl⟩
      (MulEquiv.refl _) (by simp)⟩

/-- Concrete sharpness witness on `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)` at
cardinality `2 * 4 = 8`. -/
theorem exists_not_hasProdOneSubseq_four_zmod4_prod_two :
    ∃ S : Multiset (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)),
      S.card = 8 ∧ ¬ S.HasProdOneSubseq 4 :=
  exists_not_hasProdOneSubseq_two_mul_cyclicProdTwo (m := 4) (by decide) (MulEquiv.refl _)

end Multiset
