module

public import PaperLib.Combinatorics.Additive.GaoConstant
public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Linear DeVos–Goddyn–Mohar Bound and Two-Reflection Theorem for Dihedral Groups

This module proves the linear DeVos–Goddyn–Mohar lower bound for finsets and the unified
two-reflection theorem for `DihedralGroup n` (`4 ≤ n`), showing that every sequence of length
`3 * n - 1` containing at least two reflections admits a `(2 * n)`-product-one subsequence.

## Main declarations

- `Multiset.card_subprodSet_ge_card_sub_add_one_of_nodup`,
  `Multiset.card_subsumSet_ge_card_sub_add_one_of_nodup`: linear DeVos–Goddyn–Mohar lower bound
  for finsets.
- `Multiset.exists_submultiset_card_eq`, `Multiset.exists_list_of_coe_eq_map`,
  `Multiset.exists_le_of_le_map`: multiset lifting and cardinality-extraction lemmas.
- `ZMod.one_ne_neg_one`: `1 ≠ -1` in `ZMod n` for `3 ≤ n`.
- `DihedralGroup.list_prod_map_r`, `DihedralGroup.exists_rot_refl_decomp`,
  `DihedralGroup.le_of_map_r_add_sr`, `DihedralGroup.even_refl_card_of_isProdOne`,
  `DihedralGroup.isProdOne_of_signed_sum`, `DihedralGroup.hasProdOneSubseq_of_rot_zero_sum`:
  rotation-reflection decomposition, reflection-parity constraint, and signed-sum criterion.
- `DihedralGroup.hasProdOneSubseq_two_mul_of_two_sr`: unified two-reflection theorem for
  `DihedralGroup n` (`4 ≤ n`).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### Linear DeVos–Goddyn–Mohar lower bound for sets and multiset helpers -/

namespace Multiset

/-- **Linear DeVos–Goddyn–Mohar lower bound for finsets**: for any finset `V` in a finite
commutative group `G` and `1 ≤ k ≤ #V`, `min |G| (#V - k + 1) ≤ #(V.val.subprodSet k)`. -/
@[to_additive card_subsumSet_ge_card_sub_add_one_of_nodup
/-- **Linear DeVos–Goddyn–Mohar lower bound for finsets** (additive): for any finset `V` in a
finite additive commutative group `G` and `1 ≤ k ≤ #V`,
`min |G| (#V - k + 1) ≤ #(V.val.subsumSet k)`. -/]
theorem card_subprodSet_ge_card_sub_add_one_of_nodup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {V : Finset G} {k : ℕ} (hk1 : 1 ≤ k) (hkV : k ≤ V.card) :
    min (Fintype.card G) (V.card - k + 1) ≤ #(V.val.subprodSet k) := by
  classical
  set X := V.val.subprodSet k; set H := MulAction.stabilizer G X
  set K := X.mulStabilizer; set h := Nat.card H
  have hX_ne : X.Nonempty := subprodSet_nonempty_iff.mpr hkV
  have hK_eq : #K = h := Finset.card_mulStabilizer_eq_natCard hX_ne
  have hh_pos : 0 < h := hK_eq ▸ Finset.card_mulStabilizer_pos hX_ne
  by_cases hVh : V.card < h
  · have hh_le : h ≤ #X :=
      Nat.le_of_dvd hX_ne.card_pos (hK_eq ▸ Finset.card_mulStabilizer_dvd_card hX_ne)
    exact (min_le_right _ _).trans ((by omega : V.card - k + 1 ≤ h).trans hh_le)
  · push Not at hVh; set π := QuotientGroup.mk' H
    have hm_le : ∀ q : G ⧸ H, (V.val.map π).count q ≤ h := fun q ↦ by
      by_cases hq : q ∈ V.val.map π
      · obtain ⟨a, _, rfl⟩ := mem_map.mp hq
        have hsub : V.filter (fun x ↦ π x = π a) ⊆ a • K := fun x hx ↦ by
          have hmemH : a⁻¹ * x ∈ H := by
            rw [← QuotientGroup.eq_one_iff]; change π (a⁻¹ * x) = 1
            rw [map_mul, map_inv, (Finset.mem_filter.mp hx).2, inv_mul_cancel]
          exact Finset.mem_smul_finset.mpr
            ⟨a⁻¹ * x, (Finset.mem_mulStabilizer_iff_mem_stabilizer hX_ne).mpr hmemH, by simp⟩
        have hcnt : (V.val.map π).count (π a) = #(V.filter (fun x ↦ π x = π a)) := by
          rw [count_map, Finset.card_def, Finset.filter_val]; congr 2; ext x; exact eq_comm
        rw [hcnt, ← hK_eq, ← Finset.card_smul_finset a K]; exact Finset.card_le_card hsub
      · simp [count_eq_zero.mpr hq]
    set S := ∑ q : G ⧸ H, min k ((V.val.map π).count q)
    have hsum_eq : ∑ q : G ⧸ H, (V.val.map π).count q = V.card := by
      have : ∑ q : G ⧸ H, (V.val.map π).count q = (V.val.map π).card := by simp
      simp [this]
    have hkS : k ≤ S := le_sum_min_count_map_quotient H hkV
    have hDGM := card_subprodSet_ge_devos_goddyn_mohar V.val hk1 hkV
    have hlin : V.card - k + 1 ≤ (S - k + 1) * h := by
      by_cases hk_h : h ≤ k
      · have hS_eq : S = V.card := by
          rw [← hsum_eq]
          exact Finset.sum_congr rfl fun q _ ↦ Nat.min_eq_right ((hm_le q).trans hk_h)
        rw [hS_eq]; exact Nat.le_mul_of_pos_right _ hh_pos
      · have hsum_mul : k * V.card ≤ h * S := calc
          k * V.card = ∑ q : G ⧸ H, k * (V.val.map π).count q := by
              rw [← hsum_eq, Finset.mul_sum]
          _ ≤ ∑ q : G ⧸ H, h * min k ((V.val.map π).count q) :=
              Finset.sum_le_sum fun q _ ↦ by
                rcases le_total ((V.val.map π).count q) k with hle | hge
                · rw [Nat.min_eq_right hle]; exact Nat.mul_le_mul_right _ (by omega)
                · rw [Nat.min_eq_left hge, mul_comm h k]; exact Nat.mul_le_mul_left k (hm_le q)
          _ = h * S := by rw [← Finset.mul_sum]
        have h3 : V.card + (k - 1) * V.card = k * V.card := by
          calc V.card + (k - 1) * V.card = (1 + (k - 1)) * V.card := by ring
            _ = k * V.card := by rw [Nat.add_sub_of_le hk1]
        have h4 : h * S = (S - k + 1) * h + (k - 1) * h := by
          rw [mul_comm h S, ← add_mul]; congr 1; omega
        have h2 : (k - 1) * h ≤ (k - 1) * V.card := Nat.mul_le_mul_left _ hVh
        omega
    exact (min_le_min_left _ hlin).trans hDGM

/-- Every multiset of cardinality at least `k` contains a submultiset of cardinality `k`. -/
theorem exists_submultiset_card_eq {α : Type*} {S : Multiset α} {k : ℕ}
    (hk : k ≤ S.card) : ∃ T ≤ S, T.card = k := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep S
  have hl' : (l : Multiset α) = S := hl
  have hkl : k ≤ l.length := by simpa [← hl'] using hk
  exact ⟨(l.take k : List α), hl' ▸ coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

/-- Any list representation of a mapped multiset `S.map f` lifts to a list representation of `S`. -/
theorem exists_list_of_coe_eq_map {α β : Type*} (f : α → β) {l' : List β}
    {S : Multiset α} (h : (l' : Multiset β) = S.map f) :
    ∃ l : List α, (l : Multiset α) = S ∧ l.map f = l' := by
  induction l' generalizing S with
  | nil => exact ⟨[], by simp [map_eq_zero.mp h.symm], rfl⟩
  | cons b tl ih =>
    have hb : b ∈ S.map f := h ▸ mem_cons_self b tl
    rcases mem_map.mp hb with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S', rfl⟩
    rw [map_cons, ← cons_coe, cons_inj_right] at h
    rcases ih h with ⟨l₁, rfl, hl₁⟩
    exact ⟨a :: l₁, rfl, by simp [hl₁]⟩

/-- Any submultiset of `S.map f` lifts to a submultiset of `S`. -/
theorem exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α}
    {T' : Multiset β} (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, zero_le S, map_zero f⟩
  | cons b T' ih =>
    rcases mem_map.mp (mem_of_le h (mem_cons_self b T')) with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [map_cons, cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, cons_le_cons a hT₁, by simp [hmap]⟩

end Multiset

namespace ZMod

private lemma natCast_ne_zero_of_pos_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hk0 hkn ((natCast_eq_zero_iff k n).mp h)

/-- In `ZMod n` for `3 ≤ n`, `1 ≠ -1`. -/
theorem one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := fun h ↦
  natCast_ne_zero_of_pos_of_lt (n := n) (k := 2) (by omega) (by omega)
    (by calc ((2 : ℕ) : ZMod n) = 1 - (-1) := by push_cast; ring
          _ = 1 - 1 := by rw [← h]
          _ = 0 := sub_self 1)

end ZMod

/-! ### Dihedral decomposition and signed-sum criterion -/

namespace DihedralGroup

/-- The product of a list of rotations in `DihedralGroup n` is the rotation by its sum. -/
theorem list_prod_map_r {n : ℕ} (l : List (ZMod n)) : (l.map r).prod = r l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, r_mul_r]

private lemma list_prod_interleave_sr {n : ℕ} :
    ∀ l₁ l₂ : List (ZMod n), l₁.length = l₂.length →
      ((l₁.zip l₂).flatMap fun p ↦ [sr p.1, sr p.2]).prod = r (l₂.sum - l₁.sum)
  | [], [], _ => by simp [r_zero]
  | a :: l₁, b :: l₂, hlen => by
    simp only [List.length_cons, Nat.succ_inj] at hlen
    simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.prod_cons, list_prod_interleave_sr l₁ l₂ hlen, sr_mul_r, sr_mul_sr, List.sum_cons]
    congr 1; ring

private lemma list_coe_interleave_sr {n : ℕ} :
    ∀ l₁ l₂ : List (ZMod n), l₁.length = l₂.length →
      (((l₁.zip l₂).flatMap fun p ↦ [sr p.1, sr p.2] : List (DihedralGroup n)) :
          Multiset (DihedralGroup n)) =
        (l₁ : Multiset (ZMod n)).map sr + (l₂ : Multiset (ZMod n)).map sr
  | [], [], _ => by simp
  | a :: l₁, b :: l₂, hlen => by
    simp only [List.length_cons, Nat.succ_inj] at hlen
    simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      ← Multiset.cons_coe, list_coe_interleave_sr l₁ l₂ hlen, ← Multiset.singleton_add,
      Multiset.map_add, Multiset.map_singleton]
    ac_rfl

/-- Every multiset over `DihedralGroup n` decomposes into rotations and reflections. -/
theorem exists_rot_refl_decomp {n : ℕ} (S : Multiset (DihedralGroup n)) :
    ∃ R F : Multiset (ZMod n), S = R.map r + F.map sr := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons x S ih =>
    rcases ih with ⟨R, F, rfl⟩
    cases x with
    | r a => exact ⟨a ::ₘ R, F, by simp [Multiset.cons_add]⟩
    | sr a => exact ⟨R, a ::ₘ F, by simp [Multiset.add_cons]⟩

/-- Inclusion of rotation-reflection multisets decomposes componentwise. -/
theorem le_of_map_r_add_sr {n : ℕ} {R' F' R F : Multiset (ZMod n)}
    (h : R'.map r + F'.map sr ≤ R.map r + F.map sr) : R' ≤ R ∧ F' ≤ F := by
  classical
  have hc0 : ∀ {M : Multiset (ZMod n)} {a : ZMod n}, Multiset.count (r a) (M.map sr) = 0 :=
    fun {M a} ↦ Multiset.count_eq_zero.mpr fun hm ↦ by
      rcases Multiset.mem_map.mp hm with ⟨_, _, hb⟩; exact absurd hb (by simp)
  have hc1 : ∀ {M : Multiset (ZMod n)} {a : ZMod n}, Multiset.count (sr a) (M.map r) = 0 :=
    fun {M a} ↦ Multiset.count_eq_zero.mpr fun hm ↦ by
      rcases Multiset.mem_map.mp hm with ⟨_, _, hb⟩; exact absurd hb (by simp)
  refine ⟨Multiset.le_iff_count.mpr fun a ↦ ?_, Multiset.le_iff_count.mpr fun a ↦ ?_⟩
  · simpa [Multiset.count_add, hc0, Multiset.count_map_eq_count' r _ (fun _ _ hxy ↦ r.inj hxy)]
      using (Multiset.le_iff_count.mp h) (r a)
  · simpa [Multiset.count_add, hc1, Multiset.count_map_eq_count' sr _ (fun _ _ hxy ↦ sr.inj hxy)]
      using (Multiset.le_iff_count.mp h) (sr a)

/-- Every product-one sequence over `DihedralGroup n` contains an even number of reflections. -/
theorem even_refl_card_of_isProdOne {n : ℕ} {R F : Multiset (ZMod n)}
    (h : (R.map r + F.map sr).IsProdOne) : Even F.card := by
  rcases h with ⟨l, hl, hprod⟩
  have hmap :
      (l.map (TauCeti.dihedralReflectionParity n) : Multiset (Multiplicative (ZMod 2))) =
        (R.map fun _ ↦ (1 : Multiplicative (ZMod 2))) +
          F.map fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [← Multiset.map_coe, hl, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    exact congrArg₂ (· + ·)
      (Multiset.map_congr rfl fun a _ ↦ TauCeti.dihedralReflectionParity_r a)
      (Multiset.map_congr rfl fun a _ ↦ TauCeti.dihedralReflectionParity_sr a)
  have hprod_par : (l.map (TauCeti.dihedralReflectionParity n)).prod =
      Multiplicative.ofAdd (F.card : ZMod 2) := by
    rw [← Multiset.prod_coe, hmap, Multiset.prod_add, Multiset.map_const',
      Multiset.prod_replicate, one_pow, one_mul, Multiset.map_const', Multiset.prod_replicate,
      ← ofAdd_nsmul, nsmul_one]
  rw [← map_list_prod, hprod, map_one] at hprod_par
  exact even_iff_two_dvd.mpr
    ((ZMod.natCast_eq_zero_iff F.card 2).mp (Multiplicative.ofAdd.injective hprod_par.symm))

/-- **Signed-sum criterion for dihedral product-one sequences**: if `R = R₁ + R₂`, `F = F₁ + F₂`
with `1 ≤ F₁.card = F₂.card`, and `F₁.sum - F₂.sum + R₁.sum - R₂.sum = 0`, then
`R.map r + F.map sr` is a product-one sequence in `DihedralGroup n`. -/
theorem isProdOne_of_signed_sum {n : ℕ} {R₁ R₂ R F₁ F₂ F : Multiset (ZMod n)}
    (hR : R₁ + R₂ = R) (hF : F₁ + F₂ = F) (hF1 : 1 ≤ F₁.card)
    (hF12 : F₁.card = F₂.card) (hsum : F₁.sum - F₂.sum + R₁.sum - R₂.sum = 0) :
    (R.map r + F.map sr).IsProdOne := by
  obtain ⟨a₁, ha₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hF1)
  rcases Multiset.exists_cons_of_mem ha₁ with ⟨F₁', hF₁'⟩
  obtain ⟨b₁, hb₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (hF12 ▸ hF1))
  rcases Multiset.exists_cons_of_mem hb₁ with ⟨F₂', hF₂'⟩
  have hr₁ : ∃ r₁ : List (ZMod n), (r₁ : Multiset (ZMod n)) = R₁ := Quotient.exists_rep R₁
  obtain ⟨r₁, hr₁⟩ := hr₁
  have hr₂ : ∃ r₂ : List (ZMod n), (r₂ : Multiset (ZMod n)) = R₂ := Quotient.exists_rep R₂
  obtain ⟨r₂, hr₂⟩ := hr₂
  have hl₁ : ∃ l₁ : List (ZMod n), (l₁ : Multiset (ZMod n)) = F₁' := Quotient.exists_rep F₁'
  obtain ⟨l₁, hl₁⟩ := hl₁
  have hl₂ : ∃ l₂ : List (ZMod n), (l₂ : Multiset (ZMod n)) = F₂' := Quotient.exists_rep F₂'
  obtain ⟨l₂, hl₂⟩ := hl₂
  have hlen : l₂.length = l₁.length := by
    have hc₁ : F₁.card = l₁.length + 1 := by rw [hF₁', ← hl₁]; simp
    have hc₂ : F₂.card = l₂.length + 1 := by rw [hF₂', ← hl₂]; simp
    omega
  let L : List (DihedralGroup n) :=
    r₁.map r ++ [sr b₁] ++ r₂.map r ++ [sr a₁] ++ ((l₂.zip l₁).flatMap fun p ↦ [sr p.1, sr p.2])
  refine ⟨L, ?_, ?_⟩
  · have hL : (L : Multiset (DihedralGroup n)) =
        (r₁ : Multiset (ZMod n)).map r + {sr b₁} + (r₂ : Multiset (ZMod n)).map r + {sr a₁} +
          ((l₂ : Multiset (ZMod n)).map sr + (l₁ : Multiset (ZMod n)).map sr) := by
      simp only [L, List.append_assoc, ← Multiset.coe_add]
      rw [list_coe_interleave_sr l₂ l₁ hlen]
      simp only [Multiset.coe_singleton, ← Multiset.map_coe]; ac_rfl
    rw [hL, ← hR, ← hF, ← hr₁, ← hr₂, hF₁', hF₂', ← hl₁, ← hl₂,
      Multiset.map_add, Multiset.map_add, Multiset.map_cons, Multiset.map_cons,
      ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl
  · simp only [L, List.prod_append, list_prod_map_r, list_prod_interleave_sr l₂ l₁ hlen,
      List.prod_cons, List.prod_nil, mul_one, r_mul_sr, sr_mul_r, sr_mul_sr, r_mul_r]
    rw [show F₁.sum = a₁ + l₁.sum by rw [hF₁', ← hl₁]; simp,
        show F₂.sum = b₁ + l₂.sum by rw [hF₂', ← hl₂]; simp,
        show R₁.sum = r₁.sum by rw [← hr₁]; simp,
        show R₂.sum = r₂.sum by rw [← hr₂]; simp] at hsum
    rw [show a₁ - (b₁ - r₁.sum + r₂.sum) + (l₁.sum - l₂.sum) =
      (a₁ + l₁.sum) - (b₁ + l₂.sum) + r₁.sum - r₂.sum by ring, hsum, r_zero]

private lemma hasProdOneSubseq_of_signed_sum {n k : ℕ}
    {R₁ R₂ R F₁ F₂ F : Multiset (ZMod n)} (hR : R₁ + R₂ ≤ R) (hF : F₁ + F₂ ≤ F)
    (hF1 : 1 ≤ F₁.card) (hF12 : F₁.card = F₂.card)
    (hcard : R₁.card + R₂.card + F₁.card + F₂.card = k)
    (hsum : F₁.sum - F₂.sum + R₁.sum - R₂.sum = 0) :
    (R.map r + F.map sr).HasProdOneSubseq k :=
  ⟨(R₁ + R₂).map r + (F₁ + F₂).map sr,
    add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF),
    by simp; omega, isProdOne_of_signed_sum rfl rfl hF1 hF12 hsum⟩

/-- Any `k`-element zero-sum submultiset of rotations yields a `k`-product-one subsequence. -/
theorem hasProdOneSubseq_of_rot_zero_sum {n k : ℕ} {R F : Multiset (ZMod n)}
    {T : Multiset (ZMod n)} (hTR : T ≤ R) (hTc : T.card = k) (hTsum : T.sum = 0) :
    (R.map r + F.map sr).HasProdOneSubseq k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep T
  refine ⟨(l : Multiset (ZMod n)).map r, (Multiset.map_le_map hTR).trans le_self_add,
    by simpa using hTc, ⟨l.map r, by rw [← Multiset.map_coe], ?_⟩⟩
  rw [list_prod_map_r, show l.sum = 0 by simpa using hTsum, r_zero]

end DihedralGroup

/-! ### Pair-finset decomposition, difference-set cosets, and zero-sum-free bounds -/

section AdditiveHelpers

private lemma exists_pair_finset_decomp {α : Type*} (M : Multiset α) :
    ∃ (P : Multiset α) (U : Finset α), M = P + P + U.val := by
  classical
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, ∅, by simp⟩
  | cons a M ih =>
    rcases ih with ⟨P, U, rfl⟩
    by_cases ha : a ∈ U
    · refine ⟨a ::ₘ P, U.erase a, ?_⟩
      rw [← Multiset.cons_erase (Finset.mem_val.mpr ha)]
      simp only [← Multiset.singleton_add]; ac_rfl
    · exact ⟨P, insert a U, by rw [show (insert a U).val = a ::ₘ U.val by simp [ha]]; simp⟩

private lemma mem_sdiff_zero_diff_iff {A : Type*} [AddCommGroup A] [DecidableEq A]
    {U : Finset A} {d : A} :
    d ∈ (U - U).erase 0 ↔ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ a - b = d := by
  simp only [Finset.mem_erase, Finset.mem_sub, ne_eq]
  exact ⟨fun ⟨hd0, a, ha, b, hb, h⟩ ↦
      ⟨a, ha, b, hb, fun hab ↦ hd0 (h ▸ sub_eq_zero.mpr hab), h⟩,
    fun ⟨a, ha, b, hb, hab, h⟩ ↦ ⟨h ▸ sub_ne_zero.mpr hab, a, ha, b, hb, h⟩⟩

private lemma card_sub_one_le_card_diff {A : Type*} [AddCommGroup A] [DecidableEq A]
    {U : Finset A} (hU : U.Nonempty) : #U - 1 ≤ #((U - U).erase 0) := by
  obtain ⟨x₀, hx₀⟩ := hU
  have hsub : (U.erase x₀).image (· - x₀) ⊆ (U - U).erase 0 := fun d hd ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hyne, hyU⟩ := Finset.mem_erase.mp hy
    exact mem_sdiff_zero_diff_iff.mpr ⟨y, hyU, x₀, hx₀, hyne, rfl⟩
  rw [← Finset.card_erase_of_mem hx₀,
    ← Finset.card_image_of_injective (U.erase x₀) (sub_left_injective (b := x₀))]
  exact Finset.card_le_card hsub

private lemma exists_addSubgroup_coset_of_card_diff_eq_pred {A : Type*} [AddCommGroup A]
    [Fintype A] [DecidableEq A] {U : Finset A} (hU : U.Nonempty)
    (hdiff : #((U - U).erase 0) = #U - 1) :
    ∃ (x₀ : A) (H : AddSubgroup A) (K : Finset A),
      (∀ x, x ∈ K ↔ x ∈ H) ∧ U = x₀ +ᵥ K ∧ (U - U).erase 0 = K.erase 0 ∧
        #K = #U ∧ Nat.card H = #U ∧ #U ∣ Fintype.card A := by
  classical
  have h0UU : (0 : A) ∈ U - U := by
    obtain ⟨x₀, hx₀⟩ := hU; exact Finset.mem_sub.mpr ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩
  have hUU_card : #(U - U) = #U := by
    have := Finset.card_erase_add_one h0UU; have := hU.card_pos; omega
  set K := (U - U).addStabilizer; set H := AddAction.stabilizer A (U - U)
  have hUU_ne : (U - U).Nonempty := ⟨0, h0UU⟩
  have hkn := Finset.card_add_card_le_card_add_add_card_stabilizer hU hU.neg
  rw [Finset.card_neg, (sub_eq_add_neg U U).symm, hUU_card] at hkn
  change #U + #U ≤ #U + #K at hkn
  have hK_dvd : #K ∣ #(U - U) := Finset.card_addStabilizer_dvd_card hUU_ne
  rw [hUU_card] at hK_dvd
  have hK_le : #K ≤ #U := Nat.le_of_dvd hU.card_pos hK_dvd
  have hK_eq : #K = #U := by omega
  have hK_sub : K ⊆ U - U := fun k hk ↦ by
    rw [← Finset.add_addStabilizer_eq_self hUU_ne]
    exact Finset.mem_add.mpr ⟨0, h0UU, k, hk, zero_add k⟩
  have hUU_eq_K : U - U = K := (Finset.eq_of_subset_of_card_le hK_sub (by omega)).symm
  obtain ⟨x₀, hx₀⟩ := hU
  have hU_sub : U ⊆ x₀ +ᵥ K := fun y hy ↦ Finset.mem_vadd_finset.mpr
    ⟨y - x₀, hUU_eq_K ▸ Finset.mem_sub.mpr ⟨y, hy, x₀, hx₀, rfl⟩, add_sub_cancel x₀ y⟩
  have hU_eq : U = x₀ +ᵥ K :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [Finset.card_vadd_finset, hK_eq])
  have hH_card : Nat.card H = #U := (Finset.card_addStabilizer_eq_natCard hUU_ne).symm.trans hK_eq
  have hdvd : #U ∣ Fintype.card A := by
    rw [← hH_card, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card H.toSubgroup
  exact ⟨x₀, H, K, fun x ↦ Finset.mem_addStabilizer_iff_mem_stabilizer hUU_ne,
    hU_eq, by rw [hUU_eq_K], hK_eq, hH_card, hdvd⟩

private noncomputable def zeroSumSubsumSet {A : Type*} [AddCommGroup A] [DecidableEq A]
    (U : Multiset A) : Finset A := U.powerset.toFinset.image Multiset.sum

private lemma mem_zeroSumSubsumSet {A : Type*} [AddCommGroup A] [DecidableEq A]
    {U : Multiset A} {x : A} : x ∈ zeroSumSubsumSet U ↔ ∃ T ≤ U, T.sum = x := by
  simp [zeroSumSubsumSet]

private lemma sub_mem_zeroSumSubsumSet {A : Type*} [AddCommGroup A] [DecidableEq A]
    {U : Multiset A} {x : A} (hx : x ∈ zeroSumSubsumSet U) :
    U.sum - x ∈ zeroSumSubsumSet U := by
  obtain ⟨T, hTU, rfl⟩ := mem_zeroSumSubsumSet.mp hx
  refine mem_zeroSumSubsumSet.mpr ⟨U - T, Multiset.sub_le_self U T, ?_⟩
  have h := congrArg Multiset.sum (Multiset.sub_add_cancel hTU)
  rw [Multiset.sum_add] at h; exact eq_sub_of_add_eq h

private lemma card_zeroSumFree_subsum_ge {A : Type*} [AddCommGroup A] [Finite A] [DecidableEq A]
    (U : Multiset A) (hfree : ∀ T ≤ U, T ≠ 0 → T.sum ≠ 0) :
    U.card + 1 ≤ (zeroSumSubsumSet U).card := by
  induction U using Multiset.induction_on with
  | empty => simp [zeroSumSubsumSet]
  | cons u U ih =>
    have hIH := ih fun T hT hT0 ↦ hfree T (hT.trans (Multiset.le_cons_self U u)) hT0
    have hsub : zeroSumSubsumSet U ⊆ zeroSumSubsumSet (u ::ₘ U) := fun x hx ↦ by
      obtain ⟨T, hTU, rfl⟩ := mem_zeroSumSubsumSet.mp hx
      exact mem_zeroSumSubsumSet.mpr ⟨T, hTU.trans (Multiset.le_cons_self U u), rfl⟩
    have hex : ∃ y ∈ zeroSumSubsumSet (u ::ₘ U), y ∉ zeroSumSubsumSet U := by
      by_contra hall; push Not at hall
      have hadd : ∀ x ∈ zeroSumSubsumSet U, u + x ∈ zeroSumSubsumSet U := fun x hx ↦ by
        obtain ⟨T, hTU, rfl⟩ := mem_zeroSumSubsumSet.mp hx
        exact hall _ (mem_zeroSumSubsumSet.mpr
          ⟨u ::ₘ T, Multiset.cons_le_cons u hTU, Multiset.sum_cons u T⟩)
      have hnsmul : ∀ k : ℕ, k • u ∈ zeroSumSubsumSet U := fun k ↦ by
        induction k with
        | zero => simpa using mem_zeroSumSubsumSet.mpr ⟨0, Multiset.zero_le U, Multiset.sum_zero⟩
        | succ k ihk => rw [add_nsmul, one_nsmul, add_comm]; exact hadd _ ihk
      have hord_pos : 0 < addOrderOf u := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite u)
      have hneg_mem : -u ∈ zeroSumSubsumSet U := by
        have h := hnsmul (addOrderOf u - 1)
        have hord : (addOrderOf u - 1) • u = -u := eq_neg_of_add_eq_zero_left (by
          calc (addOrderOf u - 1) • u + u
              = (addOrderOf u - 1) • u + 1 • u := by rw [one_nsmul]
            _ = (addOrderOf u - 1 + 1) • u := (add_nsmul _ _ _).symm
            _ = addOrderOf u • u := by rw [Nat.sub_add_cancel hord_pos]
            _ = 0 := addOrderOf_nsmul_eq_zero (x := u))
        rwa [hord] at h
      obtain ⟨T, hTU, hTsum⟩ := mem_zeroSumSubsumSet.mp hneg_mem
      exact hfree (u ::ₘ T) (Multiset.cons_le_cons u hTU) Multiset.cons_ne_zero
        (by rw [Multiset.sum_cons, hTsum, add_neg_cancel])
    obtain ⟨y, hy1, hy2⟩ := hex
    have := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hy2 (heq ▸ hy1)⟩)
    rw [Multiset.card_cons]; omega

end AdditiveHelpers

/-! ### Unified two-reflection theorem -/

section TwoReflectionProof

open DihedralGroup

private lemma pair_le_finset_val {α : Type*} {U : Finset α} {a b : α}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) : ({a, b} : Multiset α) ≤ U.val := by
  classical
  rw [Multiset.le_iff_count]
  intro x
  by_cases hxa : x = a
  · subst hxa
    simpa [Multiset.insert_eq_cons, hab] using
      Nat.succ_le_of_lt (Multiset.count_pos.mpr (Finset.mem_val.mpr ha))
  · by_cases hxb : x = b
    · subst hxb
      simpa [Multiset.insert_eq_cons, hxa] using
        Nat.succ_le_of_lt (Multiset.count_pos.mpr (Finset.mem_val.mpr hb))
    · simp [Multiset.insert_eq_cons, hxa, hxb]

private lemma not_disjoint_of_card_add_gt {A : Type*} [Fintype A]
    {X Y : Finset A} (h : Fintype.card A < #X + #Y) : ∃ z, z ∈ X ∧ z ∈ Y := by
  classical
  have := Finset.card_union_add_card_inter X Y
  have := Finset.card_le_univ (X ∪ Y)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(X ∩ Y))
  exact ⟨z, Finset.mem_inter.mp hz⟩

private lemma zmod_zero_one_two_neg_one_le_univ {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ({0, 1} : Multiset (ZMod n)) + {2, -1} ≤ (Finset.univ : Finset (ZMod n)).val := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_pos_of_lt (n := n) (k := 1) (by omega) (by omega)
  have h20 : (2 : ZMod n) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_pos_of_lt (n := n) (k := 2) (by omega) (by omega)
  have h30 : ((3 : ℕ) : ZMod n) ≠ 0 := ZMod.natCast_ne_zero_of_pos_of_lt (by omega) (by omega)
  have h21 : (2 : ZMod n) ≠ 1 := fun h ↦ h10 (by
    calc (1 : ZMod n) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1)
  have hn10 : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr h10
  have h1n1 : (1 : ZMod n) ≠ -1 := ZMod.one_ne_neg_one (by omega)
  have h2n1 : (2 : ZMod n) ≠ -1 := fun h ↦ h30 (by
    calc ((3 : ℕ) : ZMod n) = 2 - (-1) := by push_cast; ring
      _ = 2 - 2 := by rw [← h]
      _ = 0 := sub_self 2)
  have hnodup : (({0, 1} : Multiset (ZMod n)) + {2, -1}).Nodup := by
    have heq : ({0, 1} : Multiset (ZMod n)) + {2, -1} = 0 ::ₘ 1 ::ₘ 2 ::ₘ -1 ::ₘ 0 := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rw [heq]; simp [h10.symm, h20.symm, hn10.symm, h21.symm, h1n1, h2n1]
  rw [Multiset.le_iff_count]; intro x
  simpa [Multiset.count_eq_one_of_mem Finset.univ.nodup
    (Finset.mem_val.mpr (Finset.mem_univ x))] using Multiset.nodup_iff_count_le_one.mp hnodup x

private lemma zmod_card_filter_two_mul_eq_zero_le_two {n : ℕ} [NeZero n] :
    #(Finset.univ.filter fun x : ZMod n ↦ (2 : ZMod n) * x = 0) ≤ 2 := by
  let S := Finset.univ.filter fun x : ZMod n ↦ (2 : ZMod n) * x = 0
  have hsub : S.image ZMod.val ⊆ {0, n / 2} := fun v hv ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hdvd : n ∣ 2 * x.val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2
    have hlt := x.val_lt; rcases hdvd with ⟨q, hq⟩
    have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (by omega : n * q < n * 2)
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · simp [show x.val = 0 by omega]
    · simp [show x.val = n / 2 by omega]
  calc #S = #(S.image ZMod.val) := (Finset.card_image_of_injective _ (ZMod.val_injective n)).symm
    _ ≤ #({0, n / 2} : Finset ℕ) := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma dihedral_case1 {n : ℕ} (hn : 4 ≤ n) {R F P_R P_F : Multiset (ZMod n)}
    {U_R U_F : Finset (ZMod n)} (hF_eq : F = P_F + P_F + U_F.val)
    (hR_eq : R = P_R + P_R + U_R.val) (hpF1 : 1 ≤ P_F.card) (hn_le : n ≤ P_F.card + P_R.card) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  set kF := min P_F.card n; set kR := n - kF
  obtain ⟨F₁, hF₁_le, hF₁_c⟩ := Multiset.exists_submultiset_card_eq (min_le_left P_F.card n)
  obtain ⟨R₁, hR₁_le, hR₁_c⟩ := Multiset.exists_submultiset_card_eq (by omega : kR ≤ P_R.card)
  refine hasProdOneSubseq_of_signed_sum (R₁ := R₁) (R₂ := R₁) (F₁ := F₁) (F₂ := F₁)
    (hR_eq ▸ (add_le_add hR₁_le hR₁_le).trans le_self_add)
    (hF_eq ▸ (add_le_add hF₁_le hF₁_le).trans le_self_add)
    (by have : 1 ≤ kF := le_min hpF1 (by omega); omega) rfl
    (by rw [hF₁_c, hR₁_c]; omega) (by simp)

private lemma dihedral_case2 {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {R F P_R P_F : Multiset (ZMod n)} {U_R U_F : Finset (ZMod n)}
    (hF_eq : F = P_F + P_F + U_F.val) (hR_eq : R = P_R + P_R + U_R.val)
    (hcard : R.card + F.card = 3 * n - 1) (hp_le : P_F.card + P_R.card ≤ n - 2) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  set d := n - (P_F.card + P_R.card)
  have hFc : F.card = 2 * P_F.card + #U_F := by rw [hF_eq]; simp; ring
  have hRc : R.card = 2 * P_R.card + #U_R := by rw [hR_eq]; simp; ring
  have huF_le : #U_F ≤ n := by simpa using Finset.card_le_univ U_F
  have huR_le : #U_R ≤ n := by simpa using Finset.card_le_univ U_R
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #U_F)
  let V₁ := (U_F.erase a).image (· - a)
  have hV₁_c : #V₁ = #U_F - 1 := by
    rw [Finset.card_image_of_injective _ (sub_left_injective (b := a)), Finset.card_erase_of_mem ha]
  set k₂ := 2 * d - 2
  have hDGM := Multiset.card_subsumSet_ge_card_sub_add_one_of_nodup (V := U_R) (k := k₂)
    (by omega) (by omega)
  rw [ZMod.card, min_eq_right (by omega)] at hDGM
  let V₂ := (U_R.val.subsumSet k₂).image (- ·)
  have hV₂_c : #U_R - k₂ + 1 ≤ #V₂ := by rwa [Finset.card_image_of_injective _ neg_injective]
  obtain ⟨z, hz₁, hz₂⟩ := not_disjoint_of_card_add_gt
    (by rw [ZMod.card]; omega : Fintype.card (ZMod n) < #V₁ + #V₂)
  obtain ⟨b, hb, hba_eq⟩ := Finset.mem_image.mp hz₁
  obtain ⟨hbne, hbU⟩ := Finset.mem_erase.mp hb
  obtain ⟨s, hs_mem, hs_neg⟩ := Finset.mem_image.mp hz₂
  obtain ⟨R1, hR1_le, hR1_c, hR1_sum⟩ := Multiset.mem_subsumSet.mp hs_mem
  refine hasProdOneSubseq_of_signed_sum (R₁ := P_R + R1) (R₂ := P_R)
    (F₁ := P_F + {b}) (F₂ := P_F + {a}) ?_ ?_ (by simp) (by simp) (by simp [hR1_c]; omega) ?_
  · rw [hR_eq]; exact le_of_eq_of_le (by ac_rfl) (add_le_add le_rfl hR1_le)
  · rw [hF_eq]
    have hba : ({b} : Multiset (ZMod n)) + {a} ≤ U_F.val := by
      simpa [← Multiset.singleton_add] using pair_le_finset_val hbU ha hbne
    exact le_of_eq_of_le (by ac_rfl) (add_le_add le_rfl hba)
  · simp only [Multiset.sum_add, Multiset.sum_singleton]
    calc P_F.sum + b - (P_F.sum + a) + (P_R.sum + R1.sum) - P_R.sum = b - a + R1.sum := by ring
      _ = 0 := by rw [hba_eq, hR1_sum, ← hs_neg, neg_add_cancel]

private lemma dihedral_case3a {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {R F P_R P_F : Multiset (ZMod n)} {U_R U_F : Finset (ZMod n)}
    (hF_eq : F = P_F + P_F + U_F.val) (hR_eq : R = P_R + P_R + U_R.val)
    (hcard : R.card + F.card = 3 * n - 1) (hp_eq : P_F.card + P_R.card = n - 1)
    (hpF1 : 1 ≤ P_F.card) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  have hFc : F.card = 2 * P_F.card + #U_F := by rw [hF_eq]; simp; ring
  have hRc : R.card = 2 * P_R.card + #U_R := by rw [hR_eq]; simp; ring
  have huF_le : #U_F ≤ n := by simpa using Finset.card_le_univ U_F
  have huR_le : #U_R ≤ n := by simpa using Finset.card_le_univ U_R
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpF1)
  rcases Multiset.exists_cons_of_mem hc with ⟨P_F', hP_F⟩
  have hPF'_c : P_F'.card + 1 = P_F.card := by rw [hP_F]; simp
  have hc1_ne : c + 1 ≠ c - 1 := fun h ↦ ZMod.one_ne_neg_one (n := n) (by omega)
    (by calc (1 : ZMod n) = (c + 1) - c := by ring
      _ = (c - 1) - c := by rw [h]
      _ = -1 := by ring)
  have hpair_F : c + 1 ∈ U_F → c - 1 ∈ U_F →
      (R.map r + F.map sr).HasProdOneSubseq (2 * n) := fun hp hm ↦ by
    refine hasProdOneSubseq_of_signed_sum (R₁ := P_R) (R₂ := P_R)
      (F₁ := P_F' + {c, c}) (F₂ := P_F' + {c + 1, c - 1}) (hR_eq ▸ le_self_add) ?_
      (by simp) (by simp) (by simp [Multiset.insert_eq_cons]; omega)
      (by simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
        Multiset.sum_singleton]; ring)
    rw [hF_eq, hP_F]
    have heq : P_F' + {c, c} + (P_F' + {c + 1, c - 1}) =
        c ::ₘ P_F' + c ::ₘ P_F' + {c + 1, c - 1} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rw [heq]; exact add_le_add le_rfl (pair_le_finset_val hp hm hc1_ne)
  by_cases huF_n : #U_F = n
  · have hU := Finset.eq_univ_of_card U_F (by simpa using huF_n)
    exact hpair_F (hU ▸ Finset.mem_univ _) (hU ▸ Finset.mem_univ _)
  · by_cases huR_n : #U_R = n
    · have hU := Finset.eq_univ_of_card U_R (by simpa using huR_n)
      refine hasProdOneSubseq_of_signed_sum (R₁ := P_R + {1, -1}) (R₂ := P_R)
        (F₁ := P_F) (F₂ := P_F) ?_ (hF_eq ▸ le_self_add) hpF1 rfl (by simp; omega)
        (by simp [Multiset.insert_eq_cons])
      rw [hR_eq]
      exact le_of_eq_of_le (by ac_rfl)
        (add_le_add le_rfl (pair_le_finset_val (hU ▸ Finset.mem_univ _)
          (hU ▸ Finset.mem_univ _) (ZMod.one_ne_neg_one (by omega))))
    · let X := U_F.image (c - ·)
      let D := (U_R - U_R).erase 0
      let B₂ := D ∪ U_R.val.subsumSet 2 ∪ (U_R.val.subsumSet 2).image (- ·)
      have hX_c : #X = #U_F := Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h
      have hfrom_inter : (∃ z, z ∈ X ∧ z ∈ B₂) →
          (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
        rintro ⟨z, hzX, hzB⟩
        obtain ⟨a, haU, hca⟩ := Finset.mem_image.mp hzX
        have hRpair : ∃ R₁ R₂ : Multiset (ZMod n), R₁ + R₂ ≤ U_R.val ∧
            R₁.card + R₂.card = 2 ∧ R₁.sum - R₂.sum = -z := by
          rcases Finset.mem_union.mp hzB with hz12 | hz3
          · rcases Finset.mem_union.mp hz12 with hz1 | hz2
            · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_sdiff_zero_diff_iff.mp hz1
              exact ⟨{y}, {x},
                by simpa [← Multiset.singleton_add] using pair_le_finset_val hy hx hxy.symm,
                by simp, by simp⟩
            · obtain ⟨T, hTU, hTc, rfl⟩ := Multiset.mem_subsumSet.mp hz2
              exact ⟨0, T, by simpa using hTU, by simp [hTc], by simp⟩
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz3
            obtain ⟨T, hTU, hTc, rfl⟩ := Multiset.mem_subsumSet.mp hs
            exact ⟨T, 0, by simpa using hTU, by simp [hTc], by simp⟩
        obtain ⟨R₁, R₂, hR_sub, hR_c, hR_sum⟩ := hRpair
        refine hasProdOneSubseq_of_signed_sum (R₁ := P_R + R₁) (R₂ := P_R + R₂)
          (F₁ := P_F' + {c}) (F₂ := P_F' + {a}) ?_ ?_ (by simp) (by simp) (by simp; omega) ?_
        · rw [hR_eq]
          calc P_R + R₁ + (P_R + R₂) = P_R + P_R + (R₁ + R₂) := by ac_rfl
            _ ≤ P_R + P_R + U_R.val := add_le_add le_rfl hR_sub
        · rw [hF_eq, hP_F, ← Multiset.singleton_add c P_F']
          calc P_F' + {c} + (P_F' + {a}) = (P_F' + ({c} + P_F')) + {a} := by ac_rfl
            _ ≤ ({c} + P_F' + ({c} + P_F')) + U_F.val :=
              add_le_add (add_le_add le_add_self le_rfl)
                (Multiset.singleton_le.mpr (Finset.mem_val.mpr haU))
        · simp only [Multiset.sum_add, Multiset.sum_singleton]
          calc P_F'.sum + c - (P_F'.sum + a) + (P_R.sum + R₁.sum) - (P_R.sum + R₂.sum)
              = (c - a) + (R₁.sum - R₂.sum) := by ring
            _ = z + (-z) := by rw [hca, hR_sum]
            _ = 0 := add_neg_cancel z
      by_cases hD_ge : #U_R ≤ #D
      · have hB₂_ge : #U_R ≤ #B₂ := hD_ge.trans (Finset.card_le_card
          (Finset.subset_union_left.trans Finset.subset_union_left))
        exact hfrom_inter (not_disjoint_of_card_add_gt
          (by rw [ZMod.card]; omega : Fintype.card (ZMod n) < #X + #B₂))
      · have hD_le : #U_R - 1 ≤ #D :=
          card_sub_one_le_card_diff (Finset.card_pos.mp (by omega : 0 < #U_R))
        have hD_eq : #D = #U_R - 1 := by omega
        obtain ⟨x₀, H, K, hKH, hUR_cos, hD_cos, hK_c, _, _⟩ :=
          exists_addSubgroup_coset_of_card_diff_eq_pred
            (Finset.card_pos.mp (by omega : 0 < #U_R)) hD_eq
        by_cases h2x₀ : 2 * x₀ ∈ H
        · have hneg_mem : ∀ y ∈ U_R, -y ∈ U_R := fun y hy ↦ by
            rw [hUR_cos] at hy ⊢
            obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hy
            refine Finset.mem_vadd_finset.mpr ⟨-(2 * x₀) - k,
              (hKH _).mpr (H.sub_mem (H.neg_mem h2x₀) ((hKH k).mp hk)), ?_⟩
            simp only [vadd_eq_add]; ring
          by_cases hne_neg : ∃ a ∈ U_R, a ≠ -a
          · obtain ⟨a, haU, hne⟩ := hne_neg
            refine hasProdOneSubseq_of_signed_sum (R₁ := P_R + {a, -a}) (R₂ := P_R)
              (F₁ := P_F) (F₂ := P_F) ?_ (hF_eq ▸ le_self_add) hpF1 rfl (by simp; omega)
              (by simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
                Multiset.sum_singleton]; ring)
            rw [hR_eq]
            exact le_of_eq_of_le (by ac_rfl)
              (add_le_add le_rfl (pair_le_finset_val haU (hneg_mem a haU) hne))
          · push Not at hne_neg
            have h2a : ∀ a ∈ U_R, (2 : ZMod n) * a = 0 := fun a ha ↦ by
              calc (2 : ZMod n) * a = a + a := two_mul a
                _ = a + (-a) := by nth_rewrite 2 [hne_neg a ha]; rfl
                _ = 0 := add_neg_cancel a
            have hle2 := (Finset.card_le_card fun a ha ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2a a ha⟩).trans
              zmod_card_filter_two_mul_eq_zero_le_two
            obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < #U_R)
            set d₀ := y₁ - y₂
            have hd₀_2 : (2 : ZMod n) * d₀ = 0 := by
              have h1 := h2a y₁ hy₁; have h2 := h2a y₂ hy₂
              calc (2 : ZMod n) * (y₁ - y₂) = 2 * y₁ - 2 * y₂ := by ring
                _ = 0 := by rw [h1, h2, sub_zero]
            have hd₀_neg : -d₀ = d₀ :=
              (eq_neg_of_add_eq_zero_left (by rw [← two_mul, hd₀_2])).symm
            by_cases hcd : c + d₀ ∈ U_F
            · exact hfrom_inter ⟨d₀, Finset.mem_image.mpr
                  ⟨c + d₀, hcd, by rw [sub_add_cancel_left, hd₀_neg]⟩,
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (mem_sdiff_zero_diff_iff.mpr ⟨y₁, hy₁, y₂, hy₂, hy12, rfl⟩))⟩
            · have hUF_eq : U_F = Finset.univ.erase (c + d₀) :=
                Finset.eq_of_subset_of_card_le
                  (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hcd (h ▸ hx), Finset.mem_univ _⟩)
                  (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                        ZMod.card]; omega)
              have h2ne0 : (2 : ZMod n) ≠ 0 := by
                simpa using ZMod.natCast_ne_zero_of_pos_of_lt (n := n) (k := 2)
                  (by omega) (by omega)
              refine hpair_F
                (hUF_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ h2ne0 ?_, Finset.mem_univ _⟩)
                (hUF_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ h2ne0 ?_, Finset.mem_univ _⟩)
              · have hd1 : d₀ = 1 := by
                  calc d₀ = (c + d₀) - c := by ring
                    _ = (c + 1) - c := by rw [h]
                    _ = 1 := by ring
                calc (2 : ZMod n) = 2 * 1 := (mul_one _).symm
                  _ = 2 * d₀ := by rw [hd1]
                  _ = 0 := hd₀_2
              · have hdn1 : d₀ = -1 := by
                  calc d₀ = (c + d₀) - c := by ring
                    _ = (c - 1) - c := by rw [h]
                    _ = -1 := by ring
                calc (2 : ZMod n) = -(2 * (-1)) := by ring
                  _ = -(2 * d₀) := by rw [hdn1]
                  _ = 0 := by rw [hd₀_2, neg_zero]
        · obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < #U_R)
          have hsum2 : y₁ + y₂ ∈ U_R.val.subsumSet 2 :=
            Multiset.mem_subsumSet.mpr
              ⟨{y₁, y₂}, pair_le_finset_val hy₁ hy₂ hy12, by simp, by simp⟩
          have hnotD : y₁ + y₂ ∉ D := fun hmem ↦ by
            have hmem' : y₁ + y₂ ∈ K.erase 0 := by
              change y₁ + y₂ ∈ (U_R - U_R).erase 0 at hmem; rwa [← hD_cos]
            have hk_mem : y₁ + y₂ ∈ H := (hKH _).mp (Finset.mem_of_mem_erase hmem')
            rw [hUR_cos] at hy₁ hy₂
            obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_vadd_finset.mp hy₁
            obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_vadd_finset.mp hy₂
            have hk_mem' : (x₀ + k₁) + (x₀ + k₂) ∈ H := by simpa [vadd_eq_add] using hk_mem
            apply h2x₀
            rw [show 2 * x₀ = ((x₀ + k₁) + (x₀ + k₂)) - (k₁ + k₂) by ring]
            exact H.sub_mem hk_mem' (H.add_mem ((hKH _).mp hk₁) ((hKH _).mp hk₂))
          have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hsum2),
              Finset.subset_union_left.trans Finset.subset_union_left⟩ :
            insert (y₁ + y₂) D ⊆ B₂)
          rw [Finset.card_insert_of_notMem hnotD, hD_eq] at hc
          exact hfrom_inter (not_disjoint_of_card_add_gt
            (by rw [ZMod.card]; omega : Fintype.card (ZMod n) < #X + #B₂))

private lemma dihedral_case3b {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {R F P_R P_F : Multiset (ZMod n)} {U_R U_F : Finset (ZMod n)}
    (hF_eq : F = P_F + P_F + U_F.val) (hR_eq : R = P_R + P_R + U_R.val)
    (hcard : R.card + F.card = 3 * n - 1) (hF2 : 2 ≤ F.card)
    (hp_eq : P_F.card + P_R.card = n - 1) (hpF0 : P_F.card = 0) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  have hF_U : F = U_F.val := by rw [hF_eq, Multiset.card_eq_zero.mp hpF0]; simp
  have hRc : R.card = 2 * P_R.card + #U_R := by rw [hR_eq]; simp; ring
  have hFc : F.card = #U_F := by rw [hF_U]; simp
  obtain ⟨c, hc⟩ :=
    Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < P_R.card))
  rcases Multiset.exists_cons_of_mem hc with ⟨P_R', hP_R⟩
  have hPR'_c : P_R'.card = n - 2 := by
    have : P_R'.card + 1 = P_R.card := by rw [hP_R]; simp
    omega
  let D := (U_F - U_F).erase 0
  let Y := U_R.image (c - ·)
  have hY_c : #Y = #U_R := Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h
  have hfrom_inter : (∃ z, z ∈ D ∧ z ∈ Y) →
      (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
    rintro ⟨z, hzD, hzY⟩
    obtain ⟨a, ha, b, hb, hab, hab_eq⟩ := mem_sdiff_zero_diff_iff.mp hzD
    obtain ⟨x, hxU, hcx⟩ := Finset.mem_image.mp hzY
    refine hasProdOneSubseq_of_signed_sum (R₁ := P_R' + {x}) (R₂ := P_R' + {c})
      (F₁ := {a}) (F₂ := {b}) ?_
      (hF_U ▸ by simpa [← Multiset.singleton_add] using pair_le_finset_val ha hb hab)
      (by simp) (by simp) (by simp [hPR'_c]; omega) ?_
    · rw [hR_eq, hP_R, ← Multiset.singleton_add c P_R']
      calc P_R' + {x} + (P_R' + {c}) = (P_R' + ({c} + P_R')) + {x} := by ac_rfl
        _ ≤ ({c} + P_R' + ({c} + P_R')) + U_R.val :=
          add_le_add (add_le_add le_add_self le_rfl)
            (Multiset.singleton_le.mpr (Finset.mem_val.mpr hxU))
    · simp only [Multiset.sum_add, Multiset.sum_singleton]
      calc a - b + (P_R'.sum + x) - (P_R'.sum + c) = (a - b) - (c - x) := by ring
        _ = z - z := by rw [hab_eq, hcx]
        _ = 0 := sub_self z
  by_cases hD_ge : #U_F ≤ #D
  · exact hfrom_inter (not_disjoint_of_card_add_gt
      (by rw [ZMod.card]; omega : Fintype.card (ZMod n) < #D + #Y))
  · have hD_le : #U_F - 1 ≤ #D :=
      card_sub_one_le_card_diff (Finset.card_pos.mp (by omega : 0 < #U_F))
    have hD_eq : #D = #U_F - 1 := by omega
    obtain ⟨x₀, H, K, hKH, hUF_cos, hD_cos, hK_c, _, _⟩ :=
      exists_addSubgroup_coset_of_card_diff_eq_pred
        (Finset.card_pos.mp (by omega : 0 < #U_F)) hD_eq
    have huF_le : #U_F ≤ n := by simpa using Finset.card_le_univ U_F
    by_cases huF_n : #U_F = n
    · have hUF_univ : U_F = Finset.univ := Finset.eq_univ_of_card U_F (by simpa using huF_n)
      refine hasProdOneSubseq_of_signed_sum (R₁ := P_R') (R₂ := P_R')
        (F₁ := {0, 1}) (F₂ := {2, -1}) ?_
        (hF_U ▸ hUF_univ ▸ zmod_zero_one_two_neg_one_le_univ hn)
        (by simp) (by simp) (by simp [hPR'_c]; omega)
        (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; ring)
      rw [hR_eq, hP_R]
      exact (add_le_add (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)).trans le_self_add
    · by_cases hinter : ∃ z, z ∈ D ∧ z ∈ Y
      · exact hfrom_inter hinter
      · have hdisj : Disjoint D Y :=
          Finset.disjoint_left.mpr fun z hzD hzY ↦ hinter ⟨z, hzD, hzY⟩
        let C₀ := c +ᵥ K
        have hC₀_c : #C₀ = #U_F := by rw [Finset.card_vadd_finset, hK_c]
        have h_inter_c : #(U_R ∩ C₀) ≤ 1 := by
          refine (Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr (by
            by_contra hxc
            obtain ⟨hxU, hxC⟩ := Finset.mem_inter.mp hx
            obtain ⟨k, hk, hkx⟩ := Finset.mem_vadd_finset.mp hxC
            have hcx_D : c - x ∈ D := by
              change c - x ∈ (U_F - U_F).erase 0; rw [hD_cos]
              refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxc), (hKH _).mpr ?_⟩
              have hcx_eq : c - x = -k := by
                simp only [vadd_eq_add] at hkx; calc c - x = c - (c + k) := by rw [← hkx]
                  _ = -k := by ring
              exact hcx_eq ▸ H.neg_mem ((hKH k).mp hk)
            exact Finset.disjoint_left.mp hdisj hcx_D (Finset.mem_image.mpr ⟨x, hxU, rfl⟩)) :
            U_R ∩ C₀ ⊆ {c})).trans (by simp)
        have hsdiff_le := Finset.card_le_card
          (Finset.sdiff_subset_sdiff (Finset.subset_univ U_R) (Finset.Subset.refl C₀))
        have hsplit := Finset.card_inter_add_card_sdiff U_R C₀
        have hc_univ : #(Finset.univ \ C₀) = n - #U_F := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            hC₀_c]
        have hcomp_eq : U_R \ C₀ = Finset.univ \ C₀ := Finset.eq_of_subset_of_card_le
          (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl C₀)) (by omega)
        obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ZMod n, y₀ ∉ C₀ := by
          by_contra hall; push Not at hall
          have hcard_c := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
          rw [hC₀_c, Finset.card_univ, ZMod.card] at hcard_c; exact huF_n hcard_c
        let q := y₀ +ᵥ K
        have hq_sub : q ⊆ U_R := fun x hx ↦ by
          have hx_not : x ∉ C₀ := fun hxC ↦ by
            obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_vadd_finset.mp hx
            obtain ⟨k₂, hk₂, hkx⟩ := Finset.mem_vadd_finset.mp hxC
            apply hy₀; refine Finset.mem_vadd_finset.mpr
              ⟨k₂ - k₁, (hKH _).mpr (H.sub_mem ((hKH _).mp hk₂) ((hKH _).mp hk₁)), ?_⟩
            simp only [vadd_eq_add] at hkx ⊢
            calc c + (k₂ - k₁) = (c + k₂) - k₁ := by ring
              _ = (y₀ + k₁) - k₁ := by rw [← hkx]
              _ = y₀ := by ring
          have hx_mem : x ∈ Finset.univ \ C₀ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩
          rw [← hcomp_eq] at hx_mem; exact (Finset.mem_sdiff.mp hx_mem).1
        have hq_c : #q = #U_F := by rw [Finset.card_vadd_finset, hK_c]
        obtain ⟨x, hx_q, y, hy_q, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #q)
        have hxy_D : x - y ∈ D := by
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_vadd_finset.mp hx_q
          obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_vadd_finset.mp hy_q
          change (y₀ +ᵥ k₁) - (y₀ +ᵥ k₂) ∈ (U_F - U_F).erase 0
          rw [hD_cos, show (y₀ +ᵥ k₁) - (y₀ +ᵥ k₂) = k₁ - k₂ by simp [vadd_eq_add]]
          exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (by simpa [vadd_eq_add] using hxy),
            (hKH _).mpr (H.sub_mem ((hKH _).mp hk₁) ((hKH _).mp hk₂))⟩
        obtain ⟨a, ha, b, hb, hab, hab_eq⟩ := mem_sdiff_zero_diff_iff.mp hxy_D
        refine hasProdOneSubseq_of_signed_sum (R₁ := P_R' + {y}) (R₂ := P_R' + {x})
          (F₁ := {a}) (F₂ := {b}) ?_
          (hF_U ▸ by simpa [← Multiset.singleton_add] using pair_le_finset_val ha hb hab)
          (by simp) (by simp) (by simp [hPR'_c]; omega) ?_
        · rw [hR_eq, hP_R]
          have hle1 := add_le_add (Multiset.le_cons_self P_R' c) (Multiset.le_cons_self P_R' c)
          exact le_of_eq_of_le
            (by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
            (add_le_add hle1 (pair_le_finset_val (hq_sub hy_q) (hq_sub hx_q) hxy.symm))
        · simp only [Multiset.sum_add, Multiset.sum_singleton]
          calc a - b + (P_R'.sum + y) - (P_R'.sum + x) = (a - b) - (x - y) := by ring
            _ = 0 := sub_eq_zero.mpr hab_eq

private lemma multiset_map_sub_sum {A : Type*} [AddCommGroup A] (T : Multiset A) (c : A) :
    (T.map (· - c)).sum = T.sum - T.card • c := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x tl ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.card_cons,
      add_nsmul, one_nsmul, sub_add_sub_comm, add_comm c (tl.card • c)]

private lemma dihedral_case4_h_eq_one {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {R R₀ R₁ : Multiset (ZMod n)} {U_F : Finset (ZMod n)} (c : ZMod n)
    (hF2 : 2 ≤ #U_F) (hUF_le : #U_F ≤ n) (hR_card : R.card = 3 * n - 1 - #U_F)
    (hR_split : R₀ + R₁ = R) (hR₀_rep : R₀ = Multiset.replicate R₀.card c)
    (hR₁_le : R₁.card ≤ n - #U_F)
    (hno : ¬ (R.map r + U_F.val.map sr).HasProdOneSubseq (2 * n)) : False := by
  have hR_no : ∀ T ≤ R, T.card = 2 * n → T.sum ≠ 0 := fun T hTR hTc hTs ↦
    hno (hasProdOneSubseq_of_rot_zero_sum hTR hTc hTs)
  have hadd_c : R₀.card + R₁.card = R.card := by rw [← Multiset.card_add, hR_split]
  have hR₀_le : R₀.card ≤ 2 * n - 1 := by
    by_contra hgt
    have h2n_le : Multiset.replicate (2 * n) c ≤ R₀ :=
      ((Multiset.replicate_le_replicate c).mpr (by omega)).trans_eq hR₀_rep.symm
    refine hR_no (Multiset.replicate (2 * n) c) (h2n_le.trans (hR_split ▸ le_self_add))
      (Multiset.card_replicate _ _) (by rw [Multiset.sum_replicate, nsmul_eq_mul]; push_cast; simp)
  have hR₀_eq : R₀.card = 2 * n - 1 := by omega
  have hR₁_eq : R₁.card = n - #U_F := by omega
  by_cases hfn : #U_F = n
  · have hUF_univ : U_F = Finset.univ := Finset.eq_univ_of_card U_F (by simpa using hfn)
    have hrep_le : Multiset.replicate (n - 2) c + Multiset.replicate (n - 2) c ≤ R := by
      rw [← hR_split, ← Multiset.replicate_add]
      exact (((Multiset.replicate_le_replicate c).mpr (by omega)).trans_eq hR₀_rep.symm).trans
        le_self_add
    exact hno (hasProdOneSubseq_of_signed_sum (R₁ := Multiset.replicate (n - 2) c)
      (R₂ := Multiset.replicate (n - 2) c) (F₁ := {0, 1}) (F₂ := {2, -1}) hrep_le
      (hUF_univ ▸ zmod_zero_one_two_neg_one_le_univ hn) (by simp) (by simp) (by simp; omega)
      (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Multiset.sum_replicate]; ring))
  · set U := R₁.map (· - c)
    have hU_c : U.card = n - #U_F := by simpa [U] using hR₁_eq
    have hU_free : ∀ T ≤ U, T ≠ 0 → T.sum ≠ 0 := fun T hTU hT0 hTsum ↦ by
      obtain ⟨T', hT'R₁, rfl⟩ := Multiset.exists_le_of_le_map (· - c) hTU
      have hT'_pos : 1 ≤ T'.card :=
        Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h0 ↦ hT0 (by simp [h0]))
      have hT'_le : T'.card ≤ n - #U_F := (Multiset.card_le_card hT'R₁).trans_eq hR₁_eq
      have hrep_le : Multiset.replicate (2 * n - T'.card) c ≤ R₀ :=
        ((Multiset.replicate_le_replicate c).mpr (by omega)).trans_eq hR₀_rep.symm
      refine hR_no (T' + Multiset.replicate (2 * n - T'.card) c)
        ((add_le_add hT'R₁ hrep_le).trans_eq (by rw [add_comm, hR_split])) (by simp; omega) ?_
      have h2n_c : (2 * n) • c = 0 := by rw [nsmul_eq_mul]; push_cast; simp
      rw [Multiset.sum_add, Multiset.sum_replicate]
      calc T'.sum + (2 * n - T'.card) • c
          = (T'.sum - T'.card • c) + (T'.card + (2 * n - T'.card)) • c := by
            rw [add_nsmul]; ring
        _ = (T'.map (· - c)).sum + (2 * n) • c := by
            rw [multiset_map_sub_sum, Nat.add_sub_of_le (by omega)]
        _ = 0 := by rw [hTsum, h2n_c, add_zero]
    have hS_ge : n - #U_F + 1 ≤ #(zeroSumSubsumSet U) := by
      simpa [hU_c] using card_zeroSumFree_subsum_ge U hU_free
    let D := (U_F - U_F).erase 0
    have hdisj_S : Disjoint D (zeroSumSubsumSet U) := Finset.disjoint_left.mpr fun d hd hS ↦ by
      obtain ⟨a, ha, b, hb, hab, hab_eq⟩ := mem_sdiff_zero_diff_iff.mp hd
      obtain ⟨T, hTU, hTsum⟩ := mem_zeroSumSubsumSet.mp hS
      obtain ⟨T', hT'R₁, rfl⟩ := Multiset.exists_le_of_le_map (· - c) hTU
      have hT'_le : T'.card ≤ n - #U_F := (Multiset.card_le_card hT'R₁).trans_eq hR₁_eq
      have hrep_le : Multiset.replicate (2 * n - 2 - T'.card) c ≤ R₀ :=
        ((Multiset.replicate_le_replicate c).mpr (by omega)).trans_eq hR₀_rep.symm
      have hR_le : (T' + Multiset.replicate (n - 1 - T'.card) c) +
          Multiset.replicate (n - 1) c ≤ R := by
        rw [← hR_split, add_comm R₀ R₁, add_assoc, ← Multiset.replicate_add,
          show n - 1 - T'.card + (n - 1) = 2 * n - 2 - T'.card by omega]
        exact add_le_add hT'R₁ hrep_le
      refine hno (hasProdOneSubseq_of_signed_sum
        (R₁ := T' + Multiset.replicate (n - 1 - T'.card) c)
        (R₂ := Multiset.replicate (n - 1) c) (F₁ := {b}) (F₂ := {a}) hR_le
        (by simpa [← Multiset.singleton_add] using pair_le_finset_val hb ha hab.symm)
        (by simp) (by simp) (by simp; omega) ?_)
      simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate]
      calc b - a + (T'.sum + (n - 1 - T'.card) • c) - (n - 1) • c
          = (b - a) + (T'.sum - T'.card • c) +
              ((n - 1 - T'.card + T'.card) • c - (n - 1) • c) := by rw [add_nsmul]; ring
        _ = (b - a) + (T'.map (· - c)).sum := by
            rw [show n - 1 - T'.card + T'.card = n - 1 by omega, sub_self, add_zero,
              multiset_map_sub_sum]
        _ = (b - a) + (a - b) := by rw [hTsum, ← hab_eq]
        _ = 0 := by ring
    have hD_le : #U_F - 1 ≤ #D :=
      card_sub_one_le_card_diff (Finset.card_pos.mp (by omega : 0 < #U_F))
    have hcard_union := Finset.card_union_of_disjoint hdisj_S
    have hunion_le : #(D ∪ zeroSumSubsumSet U) ≤ n := by
      simpa [ZMod.card] using Finset.card_le_univ (D ∪ zeroSumSubsumSet U)
    have hD_eq : #D = #U_F - 1 := by omega
    have hunion_eq : D ∪ zeroSumSubsumSet U = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    obtain ⟨_, H, K, hKH, _, hD_cos, _, _, _⟩ :=
      exists_addSubgroup_coset_of_card_diff_eq_pred
        (Finset.card_pos.mp (by omega : 0 < #U_F)) hD_eq
    obtain ⟨k, hk_er⟩ :=
      Finset.card_pos.mp (by rw [← hD_cos, hD_eq]; omega : 0 < #(K.erase 0))
    have hkH : k ∈ H := (hKH k).mp (Finset.mem_of_mem_erase hk_er)
    have hkD : k ∈ D := by change k ∈ (U_F - U_F).erase 0; rw [hD_cos]; exact hk_er
    have hk_not_S : k ∉ zeroSumSubsumSet U := Finset.disjoint_left.mp hdisj_S hkD
    have hUsum_ne : U.sum ≠ 0 := hU_free U le_rfl (fun h0 ↦ by
      have := congrArg Multiset.card h0; rw [hU_c] at this; simp at this; omega)
    have hUsum_not_H : U.sum ∉ H := fun hmem ↦ Finset.disjoint_right.mp hdisj_S
      (mem_zeroSumSubsumSet.mpr ⟨U, le_rfl, rfl⟩)
      (by change U.sum ∈ (U_F - U_F).erase 0; rw [hD_cos]
          exact Finset.mem_erase.mpr ⟨hUsum_ne, (hKH _).mpr hmem⟩)
    have hdiff_not_D : U.sum - k ∉ D := fun hmem ↦ by
      change U.sum - k ∈ (U_F - U_F).erase 0 at hmem
      rw [hD_cos] at hmem
      exact hUsum_not_H (by simpa using H.add_mem ((hKH _).mp (Finset.mem_of_mem_erase hmem)) hkH)
    have hk_mem_S := sub_mem_zeroSumSubsumSet
      ((Finset.mem_union.mp (hunion_eq ▸ Finset.mem_univ (U.sum - k))).resolve_left hdiff_not_D)
    rw [sub_sub_cancel] at hk_mem_S
    exact hk_not_S hk_mem_S

private lemma dihedral_case4_h_ge_two {n : ℕ} [NeZero n]
    {R R₀ : Multiset (ZMod n)} (H : AddSubgroup (ZMod n)) (c : ZMod n)
    (hR₀_le : R₀ ≤ R) (hR₀_mem : ∀ x ∈ R₀, x - c ∈ H)
    (h2n_h : 2 * n + Nat.card H - 1 ≤ R₀.card) (hh_dvd : Nat.card H ∣ n)
    (hR_no : ∀ T ≤ R, T.card = 2 * n → T.sum ≠ 0) : False := by
  classical
  set h := Nat.card H
  have hh_pos : 0 < h := Nat.card_pos
  change 2 * n + h - 1 ≤ R₀.card at h2n_h
  let Hsub : Subgroup (Multiplicative (ZMod n)) := H.toSubgroup
  let toH : ZMod n → Hsub := fun x ↦
    if hx : x - c ∈ H then ⟨Multiplicative.ofAdd (x - c), hx⟩ else 1
  have hm_mul : (2 * n / h) * h = 2 * n := Nat.div_mul_cancel (hh_dvd.trans (dvd_mul_left n 2))
  have hm_le : (2 * n / h) * Nat.card Hsub + (Group.gaoConstant Hsub - Nat.card Hsub) ≤
      (R₀.map toH).card := by
    rw [Group.gaoConstant_eq_two_mul_card_sub_one, show Nat.card Hsub = h from rfl, hm_mul,
      Multiset.card_map]
    omega
  obtain ⟨T_H, hT_H_le, hT_H_c, hT_H_1⟩ := Multiset.hasProdOneSubseq_mul_card_of_le_card hm_le
  rw [show Nat.card Hsub = h from rfl, hm_mul] at hT_H_c
  obtain ⟨T, hTR₀, rfl⟩ := Multiset.exists_le_of_le_map toH hT_H_le
  have hT_c : T.card = 2 * n := by simpa using hT_H_c
  have hcoe_prod : ((T.map toH).map Hsub.subtype).prod = 1 := by
    rw [← MonoidHom.map_multiset_prod, Multiset.isProdOne_iff_prod_eq_one.mp hT_H_1, map_one]
  have hcongr : (T.map toH).map Hsub.subtype = T.map (fun x ↦ Multiplicative.ofAdd (x - c)) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x hx ↦ by
      have hxH := hR₀_mem x (Multiset.mem_of_le hTR₀ hx); simp [toH, hxH]
  rw [hcongr] at hcoe_prod
  have hprod_add : ∀ U : Multiset (ZMod n),
      (U.map fun x ↦ Multiplicative.ofAdd (x - c)).prod =
        Multiplicative.ofAdd (U.map (· - c)).sum := fun U ↦ by
    induction U using Multiset.induction_on with
    | empty => rfl
    | cons a tl ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.sum_cons,
        ofAdd_add]
  have hmap_sub : (T.map (· - c)).sum = 0 :=
    Multiplicative.ofAdd.injective (hprod_add T ▸ hcoe_prod)
  have h2n_c : (2 * n) • c = 0 := by rw [nsmul_eq_mul]; push_cast; simp
  have hT_sum : T.sum = 0 := by
    have hsub := multiset_map_sub_sum T c
    rw [hT_c, h2n_c, sub_zero] at hsub
    exact hsub.symm.trans hmap_sub
  exact hR_no T (hTR₀.trans hR₀_le) hT_c hT_sum

private lemma dihedral_case4_tail {n h sH : ℕ} [NeZero n] (hn : 4 ≤ n)
    {U_F : Finset (ZMod n)} (hh1 : h ≠ 1) (hh_dvd_n : h ∣ n) (hsH_pos : 1 ≤ sH)
    (hF2 : 2 ≤ #U_F) (hsH_h_le : sH * h + #((U_F - U_F).erase 0) ≤ n)
    (hD_le : #U_F - 1 ≤ #((U_F - U_F).erase 0)) (h_ineq : n + 2 ≤ #U_F + h + sH) : False := by
  have hh_pos : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp at hh_dvd_n; omega
  have h2h_le : 2 * h ≤ n := by
    rcases hh_dvd_n with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · simp at hq; omega
      · rw [mul_one] at hq
        have h1h : 1 * h ≤ sH * h := Nat.mul_le_mul_right h hsH_pos
        omega
    exact (Nat.mul_le_mul_right h hq2).trans_eq (by rw [mul_comm, hq])
  have hsH_h_le' : sH * h ≤ n - #U_F + 1 := by omega
  have hUF_le_n : #U_F ≤ n := by simpa [ZMod.card] using Finset.card_le_univ U_F
  have hRHS : h * (n + 2) ≤ (h - 1) * #U_F + h * h + n + 1 := by
    have hmul := Nat.mul_le_mul_left h h_ineq
    have hexp : h * (#U_F + h + sH) = (h - 1) * #U_F + #U_F + h * h + sH * h := by
      have hsub : h = (h - 1) + 1 := by omega
      rw [mul_add, mul_add]
      nth_rw 1 [hsub]
      rw [add_mul, one_mul, mul_comm h sH]
    omega
  have hLHS : (h - 1) * (n - h + 1) + h * h + n + 1 = h * (n + 2) := by
    have hsub : h = (h - 1) + 1 := by omega
    calc (h - 1) * (n - h + 1) + h * h + n + 1
        = ((h - 1) * (n - h + 1) + (n - h + 1)) + h * h + h := by omega
      _ = h * (n - h + 1) + h * h + h := by
          have hA : (h - 1) * (n - h + 1) + (n - h + 1) = h * (n - h + 1) := by
            conv_rhs => lhs; rw [hsub]
            rw [add_mul, one_mul]
          rw [hA]
      _ = (h * (n - h) + h * h) + 2 * h := by rw [mul_add, mul_one]; ring
      _ = h * n + 2 * h := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
      _ = h * (n + 2) := by ring
  have hf_ge : n - h + 1 ≤ #U_F := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < h - 1)
  have hsH_lt2 : sH < 2 := by
    have : sH * h < 2 * h := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hsH_eq1 : sH = 1 := by omega
  have hf_eq : #U_F = n - h + 1 := by rw [hsH_eq1, one_mul] at hsH_h_le'; omega
  have hD_eq : #((U_F - U_F).erase 0) = #U_F - 1 := by
    rw [hsH_eq1, one_mul] at hsH_h_le; omega
  obtain ⟨_, _, _, _, _, _, _, _, hdvd⟩ :=
    exists_addSubgroup_coset_of_card_diff_eq_pred
      (Finset.card_pos.mp (by omega : 0 < #U_F)) hD_eq
  rw [ZMod.card, hf_eq] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    by_contra hlt; rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
  have h2f : 2 * (n - h + 1) ≤ (n - h + 1) * q := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left (n - h + 1) hq2
  omega

private lemma dgm_heavy_coset_split {A : Type*} [AddCommGroup A] [DecidableEq A]
    (R : Multiset A) {cR : ℕ} (hcR1 : 1 ≤ cR) (hcRR : 2 * cR ≤ R.card)
    (hX_le_cR : #(R.subsumSet cR) ≤ cR) :
    let X := R.subsumSet cR
    let H := AddAction.stabilizer A X
    ∃ (c : A) (R₀ R₁ : Multiset A),
      R₀ + R₁ = R ∧ (∀ x ∈ R₀, x - c ∈ H) ∧
      R₁.card ≤ #X / #X.addStabilizer - 1 ∧
      R.card + 1 ≤ R₀.card + #X / #X.addStabilizer := by
  classical
  set X := R.subsumSet cR
  set H := AddAction.stabilizer A X
  set K := X.addStabilizer
  have hX_ne : X.Nonempty := Multiset.subsumSet_nonempty_iff.mpr (by omega)
  have hh_pos : 0 < #K := Finset.card_addStabilizer_pos hX_ne
  have hh_dvd_X : #K ∣ #X := Finset.card_addStabilizer_dvd_card hX_ne
  set sH := #X / #K
  have hsH_mul : sH * #K = #X := Nat.div_mul_cancel hh_dvd_X
  have hsH_pos : 1 ≤ sH := Nat.div_pos (Nat.le_of_dvd hX_ne.card_pos hh_dvd_X) hh_pos
  have hsH_le : sH ≤ cR := (Nat.le_mul_of_pos_right sH hh_pos).trans (hsH_mul.symm ▸ hX_le_cR)
  set π := QuotientAddGroup.mk' H
  let m := fun q : A ⧸ H ↦ (R.map π).count q
  set smin := ∑ q ∈ (R.map π).toFinset, min cR (m q)
  have hDGM : (smin - cR + 1) * #K ≤ sH * #K :=
    hsH_mul.symm ▸ Multiset.card_subsumSet_ge_add_stabilizer R hcR1 (by omega)
  have hsmin_ge : cR ≤ smin := Multiset.le_sum_min_count (by simpa using (by omega : cR ≤ R.card))
  have hsmin_le : smin ≤ cR + sH - 1 := by
    have := Nat.le_of_mul_le_mul_right hDGM hh_pos; omega
  let Q := (R.map π).toFinset.filter fun q ↦ cR ≤ m q
  have hQ_lt2 : #Q < 2 := by
    by_contra hge2
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < #Q)
    have hsub : {q₁, q₂} ⊆ (R.map π).toFinset := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_filter.mp hq₁).1,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq₂).1⟩
    have hsum2 : min cR (m q₁) + min cR (m q₂) ≤ smin := by
      rw [← Finset.sum_pair (f := fun q ↦ min cR (m q)) hq12]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    rw [Nat.min_eq_left (Finset.mem_filter.mp hq₁).2,
      Nat.min_eq_left (Finset.mem_filter.mp hq₂).2] at hsum2
    omega
  have hsum_m : ∑ q ∈ (R.map π).toFinset, m q = R.card := by
    simp [m]
  have hQ_pos : 0 < #Q := by
    by_contra h0
    have hlt_all : ∀ q ∈ (R.map π).toFinset, m q < cR := fun q hq ↦ by
      by_contra hge
      exact absurd (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, by omega⟩⟩) h0
    have hmin_eq : smin = R.card := by
      rw [← hsum_m]; exact Finset.sum_congr rfl fun q hq ↦ Nat.min_eq_right (hlt_all q hq).le
    omega
  obtain ⟨q₀, hQ_singleton⟩ := Finset.card_eq_one.mp (by omega : #Q = 1)
  have hq₀_mem : q₀ ∈ Q := hQ_singleton ▸ Finset.mem_singleton_self q₀
  have hq₀_fin : q₀ ∈ (R.map π).toFinset := (Finset.mem_filter.mp hq₀_mem).1
  have hc_rep : ∃ c : A, π c = q₀ := QuotientAddGroup.induction_on q₀ fun c ↦ ⟨c, rfl⟩
  obtain ⟨c, rfl⟩ := hc_rep
  let R₀ := R.filter fun x ↦ π x = π c
  let R₁ := R.filter fun x ↦ π x ≠ π c
  have hR_split : R₀ + R₁ = R := Multiset.filter_add_not _ R
  have hR₀_c : R₀.card = m (π c) := by
    simp only [m, R₀, Multiset.count_map]
    congr 2; ext x; exact eq_comm
  have hadd_c : R₀.card + R₁.card = R.card := by rw [← Multiset.card_add, hR_split]
  have hR₁_c : R₁.card = ∑ q ∈ (R.map π).toFinset.erase (π c), m q := by
    have := Finset.add_sum_erase (R.map π).toFinset m hq₀_fin; omega
  have hq_light : ∀ q ∈ (R.map π).toFinset.erase (π c), m q < cR := fun q hq ↦ by
    by_contra hge
    have hmem : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq, by omega⟩
    rw [hQ_singleton, Finset.mem_singleton] at hmem; exact (Finset.mem_erase.mp hq).1 hmem
  have hsum_split : smin = cR + R₁.card := by
    change ∑ q ∈ (R.map π).toFinset, min cR (m q) = cR + R₁.card
    rw [← Finset.add_sum_erase _ (fun q ↦ min cR (m q)) hq₀_fin,
      Nat.min_eq_left (Finset.mem_filter.mp hq₀_mem).2, hR₁_c]
    exact congrArg (cR + ·) (Finset.sum_congr rfl fun q hq ↦ Nat.min_eq_right (hq_light q hq).le)
  have hsH_def : sH = #X / #X.addStabilizer := rfl
  refine ⟨c, R₀, R₁, hR_split, fun x hx ↦ ?_,
    by rw [← hsH_def]; omega, by rw [← hsH_def]; omega⟩
  rw [← QuotientAddGroup.eq_zero_iff]; change π (x - c) = 0
  rw [map_sub, (Multiset.mem_filter.mp hx).2, sub_self]

private lemma dihedral_case4 {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {R : Multiset (ZMod n)} {U_F : Finset (ZMod n)}
    (hF2 : 2 ≤ #U_F) (hUF_le : #U_F ≤ n) (hcard : R.card + #U_F = 3 * n - 1)
    (hno : ¬ (R.map r + U_F.val.map sr).HasProdOneSubseq (2 * n)) : False := by
  have hR_no : ∀ T ≤ R, T.card = 2 * n → T.sum ≠ 0 := fun T hTR hTc hTs ↦
    hno (hasProdOneSubseq_of_rot_zero_sum hTR hTc hTs)
  let D := (U_F - U_F).erase 0
  have hdisj_D : Disjoint D (R.subsumSet (2 * n - 2)) :=
    Finset.disjoint_left.mpr fun d hd hsub ↦ by
      obtain ⟨a, ha, b, hb, hab, hab_eq⟩ := mem_sdiff_zero_diff_iff.mp hd
      obtain ⟨T, hTR, hTc, hTsum⟩ := Multiset.mem_subsumSet.mp hsub
      refine hno (hasProdOneSubseq_of_signed_sum (R₁ := T) (R₂ := 0) (F₁ := {b}) (F₂ := {a})
        (by simpa using hTR)
        (by simpa [← Multiset.singleton_add] using pair_le_finset_val hb ha hab.symm)
        (by simp) (by simp) (by simp [hTc]; omega)
        (by simp only [Multiset.sum_singleton, Multiset.sum_zero, sub_zero]
            calc b - a + T.sum = T.sum - (a - b) := by ring
              _ = 0 := by rw [hTsum, hab_eq, sub_self]))
  set cR := n + 1 - #U_F
  have hcomp_eq : R.subsumSet (2 * n - 2) = (R.subsumSet cR).image (R.sum - ·) := by
    ext x; simp only [Finset.mem_image, Multiset.mem_subsumSet]
    constructor
    · rintro ⟨T, hTR, hTc, rfl⟩
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hTR); rw [Multiset.sum_add] at hs
      exact ⟨(R - T).sum,
        ⟨R - T, Multiset.sub_le_self R T, by rw [Multiset.card_sub hTR]; omega, rfl⟩,
        (eq_sub_of_add_eq' hs).symm⟩
    · rintro ⟨y, ⟨T', hT'R, hT'c, rfl⟩, rfl⟩
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hT'R); rw [Multiset.sum_add] at hs
      exact ⟨R - T', Multiset.sub_le_self R T',
        by rw [Multiset.card_sub hT'R]; omega, eq_sub_of_add_eq hs⟩
  have hcard_eq : #(R.subsumSet (2 * n - 2)) = #(R.subsumSet cR) := by
    rw [hcomp_eq, Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h]
  set X := R.subsumSet cR
  set H := AddAction.stabilizer (ZMod n) X
  set K := X.addStabilizer
  set h := Nat.card H
  have hX_ne : X.Nonempty := Multiset.subsumSet_nonempty_iff.mpr (by omega)
  have hK_eq : #K = h := Finset.card_addStabilizer_eq_natCard hX_ne
  have hh_pos : 0 < h := hK_eq ▸ Finset.card_addStabilizer_pos hX_ne
  have hh_dvd_X : h ∣ #X := hK_eq ▸ Finset.card_addStabilizer_dvd_card hX_ne
  have hh_dvd_n : h ∣ n :=
    ⟨H.index, by rw [mul_comm, H.index_mul_card, Nat.card_zmod]⟩
  have hD_le : #U_F - 1 ≤ #D :=
    card_sub_one_le_card_diff (Finset.card_pos.mp (by omega : 0 < #U_F))
  have hX_add_D_le : #X + #D ≤ n := by
    have := Finset.card_union_of_disjoint hdisj_D
    have : #(D ∪ R.subsumSet (2 * n - 2)) ≤ n := by
      simpa [ZMod.card] using Finset.card_le_univ (D ∪ R.subsumSet (2 * n - 2))
    omega
  obtain ⟨c, R₀, R₁, hR_split, hR₀_mem, hR₁_le, hR₀_ge⟩ :=
    dgm_heavy_coset_split R (by omega : 1 ≤ cR) (by omega) (by change #X ≤ cR; omega)
  rw [hK_eq] at hR₁_le hR₀_ge
  set sH := #X / h
  have hsH_mul : sH * h = #X := Nat.div_mul_cancel hh_dvd_X
  have hsH_pos : 1 ≤ sH := Nat.div_pos (Nat.le_of_dvd hX_ne.card_pos hh_dvd_X) hh_pos
  have hsH_le : sH ≤ cR := (Nat.le_mul_of_pos_right sH hh_pos).trans (by omega)
  by_cases hh1 : h = 1
  · have hH_sub : ∀ x ∈ H, x = 0 := fun x hx ↦ by
      have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hh1.le
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0)
    have hR₀_rep : R₀ = Multiset.replicate R₀.card c :=
      Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ sub_eq_zero.mp (hH_sub _ (hR₀_mem x hx))⟩
    exact dihedral_case4_h_eq_one hn c hF2 hUF_le (by omega) hR_split hR₀_rep (by omega) hno
  · by_cases hR₀_big : 2 * n + h - 1 ≤ R₀.card
    · exact dihedral_case4_h_ge_two H c (hR_split ▸ le_self_add) hR₀_mem hR₀_big hh_dvd_n hR_no
    · exact dihedral_case4_tail hn hh1 hh_dvd_n hsH_pos hF2
        (by rw [hsH_mul]; exact hX_add_D_le) hD_le (by omega)

end TwoReflectionProof

namespace DihedralGroup

/-- **Unified two-reflection theorem**: for `4 ≤ n`, every sequence over `DihedralGroup n` of
length `3 * n - 1` containing at least `2` reflections has a `(2 * n)`-product-one subsequence. -/
theorem hasProdOneSubseq_two_mul_of_two_sr {n : ℕ} (hn : 4 ≤ n) {R F : Multiset (ZMod n)}
    (hcard : R.card + F.card = 3 * n - 1) (hF : 2 ≤ F.card) :
    (R.map r + F.map sr).HasProdOneSubseq (2 * n) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨P_F, U_F, hF_eq⟩ := exists_pair_finset_decomp F
  obtain ⟨P_R, U_R, hR_eq⟩ := exists_pair_finset_decomp R
  by_cases hsum_ge : n ≤ P_F.card + P_R.card
  · by_cases hpF : 1 ≤ P_F.card
    · exact dihedral_case1 hn hF_eq hR_eq hpF hsum_ge
    · have hFU : F = U_F.val := by
        rw [hF_eq, Multiset.card_eq_zero.mp (by omega : P_F.card = 0)]; simp
      by_contra hno; rw [hFU] at hno
      exact dihedral_case4 hn (by simpa [hFU] using hF) (by simpa using Finset.card_le_univ U_F)
        (by simpa [hFU] using hcard) hno
  · by_cases hp_eq : P_F.card + P_R.card = n - 1
    · by_cases hpF : 1 ≤ P_F.card
      · exact dihedral_case3a hn hF_eq hR_eq hcard hp_eq hpF
      · exact dihedral_case3b hn hF_eq hR_eq hcard hF hp_eq (by omega)
    · exact dihedral_case2 hn hF_eq hR_eq hcard (by omega)

end DihedralGroup
