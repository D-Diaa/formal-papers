module

public import PaperLib.Combinatorics.Additive.GaoConstant
public import PaperLib.Combinatorics.Additive.ZeroSum.Constant
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent

import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Short Zero-Sum Subsequences, Properties C and D, and `m`-Good Sets

Building on `PaperLib.Combinatorics.Additive.ZeroSum.Constant`
(`PaperLib.Multiset.HasZeroSumSubseq`, `PaperLib.AddCommGroup.egzConstant`,
`PaperLib.AddCommGroup.etaConstant`), this module defines short zero-sum
subsequences (`Multiset.HasShortZeroSumSubseq`), `k`-term subsequence sum sets
(`Multiset.nTermSums`), uniform set-repetition multisets (`Finset.repeatElem`,
`Multiset.OfFormSetRep`), Gao's Properties C and D (`AddCommGroup.HasPropertyC`,
`AddCommGroup.HasPropertyD`), and `m`-good sets (`Finset.IsMGood`, `Finset.IsShortMGood`,
`AddCommGroup.goodSetMaxCard`, `AddCommGroup.goodShortMaxCard`), together with short-subsequence
characterizations of `etaConstant`.

## Main declarations

- `Finset.repeatElem`, `Multiset.OfFormSetRep`, `Multiset.ofFormSetRep_iff_forall_count`:
  uniform repetition multisets `T^k` and their count characterization.
- `Multiset.hasZeroSumSubseq_iff_hasProdOneSubseq`,
  `Multiset.hasZeroSumSubseq_map_add_const_iff`, `Multiset.HasShortZeroSumSubseq`,
  `Multiset.hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc`,
  `Multiset.hasZeroSumSubseq_replicate_zero_add_iff`: product-one bridge, translation permanence,
  short zero-sum subsequences, interval bridge, and `0`-padding equivalence.
- `Multiset.nTermSums`: set `Σ_k(S)` of `k`-term subsequence sums.
- `AddMonoid.exponent_pi_zmod`: additive exponent of `Fin r → ZMod n` (`r ≥ 1`).
- `AddCommGroup.etaConstant_le_iff_short`, `AddCommGroup.lt_etaConstant_iff_short`,
  `AddCommGroup.etaConstant_eq_iff_short`, `AddCommGroup.exponent_le_etaConstant`,
  `AddCommGroup.etaConstant_le_egzConstant`,
  `AddCommGroup.egzConstant_eq_gaoConstant_of_isAddCyclic`: short-subsequence thresholds,
  fundamental bounds, and cyclic bridge.
- `AddCommGroup.HasPropertyC`, `AddCommGroup.HasPropertyD`, `Finset.IsMGood`,
  `Finset.IsShortMGood`, `AddCommGroup.goodSetMaxCard`, `AddCommGroup.goodShortMaxCard`:
  Properties C and D and maximal `m`-good set cardinalities `M_m(r)` and `N_m(r)`.
-/

@[expose] public section

open scoped BigOperators

section Helpers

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

private lemma multiset_sum_map_ofAdd {G : Type*} [AddCommMonoid G] (T : Multiset G) :
    (T.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd T.sum := by
  induction T using Multiset.induction_on with
  | empty => rfl
  | cons x tl ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, ofAdd_add]

end Helpers

namespace Finset

variable {α β : Type*}

/-- The multiset `T^k` obtained by repeating each element of a finite set `T` exactly `k`
times. -/
def repeatElem (k : ℕ) (T : Finset α) : Multiset α :=
  T.val.bind fun t ↦ Multiset.replicate k t

theorem repeatElem_def (k : ℕ) (T : Finset α) :
    T.repeatElem k = T.val.bind fun t ↦ Multiset.replicate k t :=
  rfl

theorem repeatElem_eq_sum (k : ℕ) (T : Finset α) :
    T.repeatElem k = ∑ t ∈ T, Multiset.replicate k t :=
  rfl

@[simp]
theorem repeatElem_zero (T : Finset α) : T.repeatElem 0 = 0 := by
  simp [repeatElem_eq_sum]

@[simp]
theorem repeatElem_empty (k : ℕ) : (∅ : Finset α).repeatElem k = 0 := by
  simp [repeatElem_def]

theorem repeatElem_insert [DecidableEq α] {a : α} {T : Finset α} (ha : a ∉ T) (k : ℕ) :
    (insert a T).repeatElem k = Multiset.replicate k a + T.repeatElem k := by
  simp [repeatElem_eq_sum, Finset.sum_insert ha]

@[simp]
theorem card_repeatElem (k : ℕ) (T : Finset α) : (T.repeatElem k).card = T.card * k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [repeatElem_insert ha, Multiset.card_add, Multiset.card_replicate, ih,
      Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]

@[simp]
theorem count_repeatElem [DecidableEq α] (k : ℕ) (T : Finset α) (x : α) :
    (T.repeatElem k).count x = if x ∈ T then k else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [repeatElem_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases hax : a = x
    · subst hax; simp [ha]
    · simp [hax, Ne.symm hax]

@[simp]
theorem mem_repeatElem {k : ℕ} {T : Finset α} {x : α} :
    x ∈ T.repeatElem k ↔ k ≠ 0 ∧ x ∈ T := by
  classical
  rw [← Multiset.count_pos, count_repeatElem]
  by_cases hx : x ∈ T <;> simp [hx, Nat.pos_iff_ne_zero]

theorem mem_repeatElem_of_pos {k : ℕ} (hk : 1 ≤ k) (T : Finset α) (x : α) :
    x ∈ T.repeatElem k ↔ x ∈ T := by
  simp [show k ≠ 0 by omega]

theorem sum_repeatElem [AddCommMonoid α] (k : ℕ) (T : Finset α) :
    (T.repeatElem k).sum = k • ∑ t ∈ T, t := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [repeatElem_insert ha, Multiset.sum_add, Multiset.sum_replicate, ih,
      Finset.sum_insert ha, smul_add]

theorem map_repeatElem_of_injOn [DecidableEq β] {k : ℕ} {T : Finset α} {f : α → β}
    (hf : Set.InjOn f T) : (T.repeatElem k).map f = (T.image f).repeatElem k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hfT : Set.InjOn f T := hf.mono fun _ hx ↦ mem_insert_of_mem hx
    have hfa : f a ∉ T.image f := by
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      exact ha (hf (mem_insert_of_mem hb) (mem_insert_self a T) hba ▸ hb)
    rw [repeatElem_insert ha, Multiset.map_add, Multiset.map_replicate, ih hfT,
      Finset.image_insert, repeatElem_insert hfa]

theorem le_repeatElem_iff [DecidableEq α] {k : ℕ} {T : Finset α} {W : Multiset α} :
    W ≤ T.repeatElem k ↔ (∀ x ∈ W, x ∈ T) ∧ ∀ x, W.count x ≤ k := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩, fun ⟨hmem, hcnt⟩ x ↦ ?_⟩
  · have hpos : 0 < W.count x := Multiset.count_pos.mpr hx
    have hx' := hpos.trans_le (h x)
    rw [count_repeatElem] at hx'
    by_contra hnot
    simp [hnot] at hx'
  · exact (h x).trans (by rw [count_repeatElem]; split_ifs <;> omega)
  · rw [count_repeatElem]
    split_ifs with hx
    · exact hcnt x
    · exact (Multiset.count_eq_zero.mpr fun hW ↦ hx (hmem x hW)).le

theorem repeatElem_le_repeatElem {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T₁ T₂ : Finset α}
    (hT : T₁ ⊆ T₂) : T₁.repeatElem k₁ ≤ T₂.repeatElem k₂ := by
  classical
  rw [Multiset.le_iff_count]
  intro x
  simp only [count_repeatElem]
  split_ifs with h₁ h₂
  · exact hk
  · exact absurd (hT h₁) h₂
  · exact Nat.zero_le _
  · exact le_rfl

end Finset

namespace Multiset

section OfFormSetRep

variable {α β : Type*}

/-- A multiset `S` has the form `T^k` (`OfFormSetRep k S`) if there exists a finite set
`T : Finset α` such that `S = T.val.bind (fun t ↦ Multiset.replicate k t)`. -/
def OfFormSetRep (k : ℕ) (S : Multiset α) : Prop :=
  ∃ T : Finset α, S = T.repeatElem k

theorem ofFormSetRep_def (k : ℕ) (S : Multiset α) :
    S.OfFormSetRep k = (∃ T : Finset α, S = T.repeatElem k) :=
  rfl

theorem ofFormSetRep_iff {k : ℕ} {S : Multiset α} :
    S.OfFormSetRep k ↔ ∃ T : Finset α, S = T.repeatElem k :=
  Iff.rfl

theorem ofFormSetRep_iff_bind {k : ℕ} {S : Multiset α} :
    S.OfFormSetRep k ↔ ∃ T : Finset α, S = T.val.bind fun t ↦ Multiset.replicate k t :=
  Iff.rfl

theorem ofFormSetRep_iff_forall_count [DecidableEq α] {k : ℕ} {S : Multiset α} :
    S.OfFormSetRep k ↔ ∀ x ∈ S, S.count x = k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, rfl⟩ x hx
    have hx' : k ≠ 0 ∧ x ∈ T := Finset.mem_repeatElem.mp hx
    simp [hx'.2]
  · intro h
    refine ⟨S.toFinset, ?_⟩
    rw [Multiset.ext]
    intro x
    rw [Finset.count_repeatElem]
    by_cases hx : x ∈ S
    · simp [hx, h x hx]
    · simp [hx]

theorem ofFormSetRep_iff_exists_count [DecidableEq α] {k : ℕ} {S : Multiset α} :
    S.OfFormSetRep k ↔ ∃ T : Finset α, ∀ x : α, S.count x = if x ∈ T then k else 0 := by
  simp_rw [ofFormSetRep_iff, Multiset.ext, Finset.count_repeatElem]

@[simp]
theorem ofFormSetRep_zero_iff {S : Multiset α} : S.OfFormSetRep 0 ↔ S = 0 := by
  simp [ofFormSetRep_def]

@[simp]
theorem zero_ofFormSetRep (k : ℕ) : (0 : Multiset α).OfFormSetRep k :=
  ⟨∅, by simp⟩

theorem OfFormSetRep.map_of_injective {k : ℕ} {S : Multiset α} {f : α → β}
    (hf : Function.Injective f) (hS : S.OfFormSetRep k) : (S.map f).OfFormSetRep k := by
  classical
  rcases hS with ⟨T, rfl⟩
  exact ⟨T.image f, Finset.map_repeatElem_of_injOn hf.injOn⟩

theorem ofFormSetRep_map_addEquiv_iff {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) {k : ℕ} {S : Multiset G} :
    (S.map e).OfFormSetRep k ↔ S.OfFormSetRep k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_injective e.injective⟩
  have hback : (S.map e).map e.symm = S := by simp
  rw [← hback]
  exact h.map_of_injective e.symm.injective

end OfFormSetRep

section ZeroSumDefs

open PaperLib.Multiset

variable {G H F : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- Bridge between additive zero-sum subsequences and multiplicative product-one subsequences on
`Multiplicative G`. -/
theorem hasZeroSumSubseq_iff_hasProdOneSubseq {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k S ↔ (S.map Multiplicative.ofAdd).HasProdOneSubseq k := by
  rw [hasProdOneSubseq_iff_exists_prod_eq_one, hasZeroSumSubseq_iff]
  constructor
  · rintro ⟨T, hTS, hcard, hsum⟩
    exact ⟨T.map Multiplicative.ofAdd, map_le_map hTS, by simpa using hcard,
      by rw [multiset_sum_map_ofAdd, hsum, ofAdd_zero]⟩
  · rintro ⟨T', hT'S, hcard, hprod⟩
    rcases exists_le_of_le_map Multiplicative.ofAdd hT'S with ⟨T, hTS, rfl⟩
    rw [multiset_sum_map_ofAdd] at hprod
    exact ⟨T, hTS, by simpa using hcard, Multiplicative.ofAdd.injective hprod⟩

theorem hasZeroSumSubseq_map_iff_of_injective [FunLike F G H] [AddMonoidHomClass F G H]
    {f : F} (hf : Function.Injective f) {k : ℕ} {S : Multiset G} :
    HasZeroSumSubseq k (S.map f) ↔ HasZeroSumSubseq k S :=
  ⟨fun h ↦ HasZeroSumSubseq.of_map_injective (f := AddMonoidHom.ofClass f) hf h,
    fun h ↦ h.map (AddMonoidHom.ofClass f)⟩

/-- Translation permanence for `k`-zero-sum subsequences: adding a constant `a` with `k • a = 0`
preserves the existence of a `k`-zero-sum subsequence. -/
theorem hasZeroSumSubseq_map_add_const_iff {k : ℕ} {a : G} (ha : k • a = 0) {S : Multiset G} :
    HasZeroSumSubseq k (S.map (· + a)) ↔ HasZeroSumSubseq k S := by
  constructor
  · rintro ⟨T', hT'S, hcard, hsum⟩
    rcases exists_le_of_le_map (· + a) hT'S with ⟨T, hTS, rfl⟩
    have hTc : T.card = k := by simpa using hcard
    have hmap : (T.map (· + a)).sum = T.sum + T.card • a := by
      simp [sum_map_add]
    rw [hTc, ha, add_zero] at hmap
    exact ⟨T, hTS, hTc, hmap.symm.trans hsum⟩
  · rintro ⟨T, hTS, hcard, hsum⟩
    refine ⟨T.map (· + a), map_le_map hTS, by simp [hcard], ?_⟩
    simp [sum_map_add, hcard, ha, hsum]

theorem HasZeroSumSubseq.map_add_const {k : ℕ} {a : G} (ha : k • a = 0) {S : Multiset G}
    (hS : HasZeroSumSubseq k S) : HasZeroSumSubseq k (S.map (· + a)) :=
  (hasZeroSumSubseq_map_add_const_iff ha).mpr hS

theorem hasZeroSumSubseq_map_add_const_exponent_iff {G : Type*} [AddCommGroup G]
    (a : G) {S : Multiset G} :
    HasZeroSumSubseq (AddMonoid.exponent G) (S.map (· + a)) ↔
      HasZeroSumSubseq (AddMonoid.exponent G) S :=
  hasZeroSumSubseq_map_add_const_iff (AddMonoid.exponent_nsmul_eq_zero a)

/-- A multiset `S` over an additive commutative monoid `G` has an **`n`-short zero-sum
subsequence** if it has a zero-sum submultiset of cardinality `k` with `1 ≤ k ≤ n`. -/
def HasShortZeroSumSubseq (n : ℕ) (S : Multiset G) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasZeroSumSubseq k S

theorem hasShortZeroSumSubseq_def (n : ℕ) (S : Multiset G) :
    S.HasShortZeroSumSubseq n = (∃ k, 1 ≤ k ∧ k ≤ n ∧ HasZeroSumSubseq k S) :=
  rfl

theorem hasShortZeroSumSubseq_iff {n : ℕ} {S : Multiset G} :
    S.HasShortZeroSumSubseq n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasZeroSumSubseq k S :=
  Iff.rfl

theorem hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc {n : ℕ} {S : Multiset G} :
    S.HasShortZeroSumSubseq n ↔ HasZeroSumSubseqIn (Set.Icc 1 n) S := by
  constructor
  · rintro ⟨k, hk1, hkn, T, hTS, hTc, hTsum⟩
    exact ⟨T, hTS, hTc ▸ ⟨hk1, hkn⟩, hTsum⟩
  · rintro ⟨T, hTS, ⟨hT1, hTn⟩, hTsum⟩
    exact ⟨T.card, hT1, hTn, T, hTS, rfl, hTsum⟩

theorem HasZeroSumSubseq.hasShortZeroSumSubseq {k n : ℕ} {S : Multiset G}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hS : HasZeroSumSubseq k S) : S.HasShortZeroSumSubseq n :=
  ⟨k, hk1, hkn, hS⟩

@[simp]
theorem hasShortZeroSumSubseq_zero_iff (S : Multiset G) :
    S.HasShortZeroSumSubseq 0 ↔ False := by
  simp only [hasShortZeroSumSubseq_iff, iff_false, not_exists, not_and]
  intro k hk1 hkn
  omega

@[simp]
theorem zero_hasShortZeroSumSubseq_iff (n : ℕ) :
    (0 : Multiset G).HasShortZeroSumSubseq n ↔ False := by
  simp only [hasShortZeroSumSubseq_iff, zero_hasZeroSumSubseq_iff, iff_false, not_exists, not_and]
  rintro k hk1 _ rfl
  omega

theorem zero_mem_hasShortZeroSumSubseq {n : ℕ} (hn : 1 ≤ n) {S : Multiset G} (h0 : (0 : G) ∈ S) :
    S.HasShortZeroSumSubseq n :=
  ⟨1, le_rfl, hn, {0}, singleton_le.mpr h0, card_singleton 0, sum_singleton 0⟩

/-- Monotonicity of `HasShortZeroSumSubseq` with respect to multiset inclusion. -/
theorem HasShortZeroSumSubseq.mono {n : ℕ} {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : S₁.HasShortZeroSumSubseq n) : S₂.HasShortZeroSumSubseq n := by
  rcases hS₁ with ⟨k, hk1, hkn, hT⟩
  exact ⟨k, hk1, hkn, hT.mono h⟩

theorem HasShortZeroSumSubseq.mono_length {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {S : Multiset G}
    (hS : S.HasShortZeroSumSubseq n₁) : S.HasShortZeroSumSubseq n₂ := by
  rcases hS with ⟨k, hk1, hkn, hT⟩
  exact ⟨k, hk1, hkn.trans hn, hT⟩

theorem HasShortZeroSumSubseq.map [FunLike F G H] [AddMonoidHomClass F G H] {n : ℕ}
    {S : Multiset G} (hS : S.HasShortZeroSumSubseq n) (f : F) :
    (S.map f).HasShortZeroSumSubseq n := by
  rcases hS with ⟨k, hk1, hkn, hT⟩
  exact ⟨k, hk1, hkn, hT.map (AddMonoidHom.ofClass f)⟩

theorem HasShortZeroSumSubseq.of_map_injective [FunLike F G H] [AddMonoidHomClass F G H]
    {f : F} (hf : Function.Injective f) {n : ℕ} {S : Multiset G}
    (h : (S.map f).HasShortZeroSumSubseq n) : S.HasShortZeroSumSubseq n := by
  rcases h with ⟨k, hk1, hkn, hT⟩
  exact ⟨k, hk1, hkn, hT.of_map_injective (f := AddMonoidHom.ofClass f) hf⟩

theorem hasShortZeroSumSubseq_map_iff_of_injective [FunLike F G H] [AddMonoidHomClass F G H]
    {f : F} (hf : Function.Injective f) {n : ℕ} {S : Multiset G} :
    (S.map f).HasShortZeroSumSubseq n ↔ S.HasShortZeroSumSubseq n :=
  ⟨HasShortZeroSumSubseq.of_map_injective hf, fun h ↦ h.map f⟩

@[simp]
theorem hasShortZeroSumSubseq_map_addEquiv_iff (e : G ≃+ H) {n : ℕ} {S : Multiset G} :
    (S.map e).HasShortZeroSumSubseq n ↔ S.HasShortZeroSumSubseq n :=
  hasShortZeroSumSubseq_map_iff_of_injective e.injective

/-- Padding with `n - 1` copies of `0` converts short zero-sum subsequences of length in `[1, n]`
into exact `n`-term zero-sum subsequences. -/
theorem hasZeroSumSubseq_replicate_zero_add_iff {n : ℕ} (hn : 1 ≤ n) (S : Multiset G) :
    HasZeroSumSubseq n (replicate (n - 1) 0 + S) ↔ S.HasShortZeroSumSubseq n := by
  classical
  constructor
  · rintro ⟨U, hUS, hUc, hUsum⟩
    let j : ℕ := U.count 0 - S.count 0
    have hj_le_U : j ≤ U.count 0 := Nat.sub_le _ _
    have hU0_le : U.count 0 ≤ (n - 1) + S.count 0 := by
      have hcnt := (le_iff_count.mp hUS) 0
      rwa [count_add, count_replicate_self] at hcnt
    have hj_le_n : j ≤ n - 1 := by omega
    have hrep_le : replicate j 0 ≤ U := le_count_iff_replicate_le.mp hj_le_U
    rcases le_iff_exists_add.mp hrep_le with ⟨T, hU_eq⟩
    have hTS : T ≤ S := by
      rw [le_iff_count]
      intro x
      have hx := (le_iff_count.mp hUS) x
      by_cases hx0 : x = 0
      · subst hx0
        have hcnt_U : U.count 0 = j + T.count 0 := by
          rw [hU_eq, count_add, count_replicate_self]
        omega
      · have hcnt_U : U.count x = T.count x := by
          rw [hU_eq, count_add, count_eq_zero.mpr (fun hm ↦ hx0 (eq_of_mem_replicate hm)),
            zero_add]
        have hcnt_S : (replicate (n - 1) 0 + S).count x = S.count x := by
          rw [count_add, count_eq_zero.mpr (fun hm ↦ hx0 (eq_of_mem_replicate hm)), zero_add]
        omega
    have hTc : T.card = n - j := by
      rw [hU_eq, card_add, card_replicate] at hUc
      omega
    have hTsum : T.sum = 0 := by
      have hsum_eq : j • (0 : G) + T.sum = 0 := by
        rw [← sum_replicate j (0 : G), ← sum_add, ← hU_eq, hUsum]
      simpa using hsum_eq
    exact ⟨T.card, by omega, by omega, T, hTS, rfl, hTsum⟩
  · rintro ⟨k, hk1, hkn, T, hTS, hTc, hTsum⟩
    refine ⟨replicate (n - k) 0 + T, ?_, ?_, ?_⟩
    · exact add_le_add ((Multiset.replicate_le_replicate 0).mpr (by omega)) hTS
    · rw [card_add, card_replicate, hTc]; omega
    · simp [hTsum]

/-- The set `Σ_k(S)` of sums of all `k`-element submultisets of `S`. -/
def nTermSums (k : ℕ) (S : Multiset G) : Set G :=
  {g : G | ∃ T ≤ S, T.card = k ∧ T.sum = g}

theorem nTermSums_def (k : ℕ) (S : Multiset G) :
    S.nTermSums k = {g : G | ∃ T ≤ S, T.card = k ∧ T.sum = g} :=
  rfl

@[simp, grind =]
theorem mem_nTermSums {k : ℕ} {S : Multiset G} {g : G} :
    g ∈ S.nTermSums k ↔ ∃ T ≤ S, T.card = k ∧ T.sum = g :=
  Iff.rfl

theorem zero_mem_nTermSums_iff {k : ℕ} {S : Multiset G} :
    (0 : G) ∈ S.nTermSums k ↔ HasZeroSumSubseq k S :=
  Iff.rfl

theorem nTermSums_eq_set_powersetCard (k : ℕ) (S : Multiset G) :
    S.nTermSums k = {g : G | g ∈ (S.powersetCard k).map Multiset.sum} := by
  ext g
  simp [mem_powersetCard, and_assoc]

theorem nTermSums_map_addEquiv (e : G ≃+ H) (k : ℕ) (S : Multiset G) :
    (S.map e).nTermSums k = e '' S.nTermSums k := by
  ext h
  simp only [mem_nTermSums, Set.mem_image]
  constructor
  · rintro ⟨T', hT'S, hcard, hsum⟩
    rcases exists_le_of_le_map e hT'S with ⟨T, hTS, rfl⟩
    refine ⟨T.sum, ⟨T, hTS, by simpa using hcard, rfl⟩, ?_⟩
    rw [map_multiset_sum, hsum]
  · rintro ⟨g, ⟨T, hTS, hcard, rfl⟩, rfl⟩
    exact ⟨T.map e, map_le_map hTS, by simp [hcard], by rw [← map_multiset_sum]⟩

theorem nTermSums_map_add_const {k : ℕ} {a : G} (ha : k • a = 0) (S : Multiset G) :
    (S.map (· + a)).nTermSums k = S.nTermSums k := by
  ext g
  simp only [mem_nTermSums]
  constructor
  · rintro ⟨T', hT'S, hcard, hsum⟩
    rcases exists_le_of_le_map (· + a) hT'S with ⟨T, hTS, rfl⟩
    have hTc : T.card = k := by simpa using hcard
    have hmap : (T.map (· + a)).sum = T.sum + T.card • a := by
      simp [sum_map_add]
    rw [hTc, ha, add_zero] at hmap
    exact ⟨T, hTS, hTc, hmap.symm.trans hsum⟩
  · rintro ⟨T, hTS, hcard, hsum⟩
    refine ⟨T.map (· + a), map_le_map hTS, by simp [hcard], ?_⟩
    simp [sum_map_add, hcard, ha, hsum]

end ZeroSumDefs

end Multiset

namespace Finset

theorem repeatElem_ofFormSetRep {α : Type*} (k : ℕ) (T : Finset α) :
    (T.repeatElem k).OfFormSetRep k :=
  ⟨T, rfl⟩

end Finset

namespace AddMonoid

/-- The additive exponent of `Fin r → ZMod n` equals `n` whenever `r ≥ 1`. -/
theorem exponent_pi_zmod {n r : ℕ} [NeZero r] :
    AddMonoid.exponent (Fin r → ZMod n) = n := by
  rw [AddMonoid.exponent_pi]
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    rw [ZMod.exponent]
  · have h := Finset.dvd_lcm (Finset.mem_univ (0 : Fin r))
      (f := fun _ ↦ AddMonoid.exponent (ZMod n))
    simpa [ZMod.exponent] using h

end AddMonoid

namespace AddCommGroup

open PaperLib.AddCommGroup

section Constants

variable (G : Type*) [AddCommGroup G] [Finite G]

theorem egzConstant_le_card_mul_pred_add_one :
    egzConstant G ≤ Nat.card G * (AddMonoid.exponent G - 1) + 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [egzConstant_le_iff]
  refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
  by_contra hnot
  set n := AddMonoid.exponent G
  have hcnt : ∀ g : G, S.count g ≤ n - 1 := fun g ↦ by
    by_contra hlt
    have hrep : Multiset.replicate n g ≤ S := Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hnot ⟨Multiset.replicate n g, hrep, Multiset.card_replicate _ _,
      by simp [n, AddMonoid.exponent_nsmul_eq_zero]⟩
  have hsum : S.card ≤ Nat.card G * (n - 1) := calc
    S.card = ∑ g : G, S.count g := by simp
    _ ≤ ∑ _ : G, (n - 1) := Finset.sum_le_sum fun g _ ↦ hcnt g
    _ = Fintype.card G * (n - 1) := by simp
    _ = Nat.card G * (n - 1) := by rw [Nat.card_eq_fintype_card]
  omega

variable {G}

theorem hasShortZeroSumSubseq_of_etaConstant_le {S : Multiset G} (h : etaConstant G ≤ S.card) :
    S.HasShortZeroSumSubseq (AddMonoid.exponent G) :=
  Multiset.hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc.mpr
    (hasZeroSumSubseqIn_Icc_of_etaConstant_le h)

/-- Upper-bound characterization of `etaConstant G` in terms of `HasShortZeroSumSubseq`. -/
theorem etaConstant_le_iff_short {ℓ : ℕ} :
    etaConstant G ≤ ℓ ↔
      0 < ℓ ∧ ∀ S : Multiset G, ℓ ≤ S.card →
        S.HasShortZeroSumSubseq (AddMonoid.exponent G) := by
  simpa only [Multiset.hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc] using
    (etaConstant_le_iff (G := G) (d := ℓ))

/-- Strict lower-bound characterization of `etaConstant G` in terms of `HasShortZeroSumSubseq`. -/
theorem lt_etaConstant_iff_short {ℓ : ℕ} :
    ℓ < etaConstant G ↔
      ∃ S : Multiset G, S.card = ℓ ∧ ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) := by
  simpa only [Multiset.hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc] using
    (lt_etaConstant_iff (G := G) (d := ℓ))

/-- Exact characterization of `etaConstant G = ℓ` in terms of `HasShortZeroSumSubseq`. -/
theorem etaConstant_eq_iff_short {ℓ : ℕ} :
    etaConstant G = ℓ ↔
      0 < ℓ ∧
        (∀ S : Multiset G, ℓ ≤ S.card → S.HasShortZeroSumSubseq (AddMonoid.exponent G)) ∧
        (∃ S : Multiset G, S.card = ℓ - 1 ∧
          ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G)) := by
  simpa only [Multiset.hasShortZeroSumSubseq_iff_hasZeroSumSubseqIn_Icc] using
    (etaConstant_eq_iff (G := G) (d := ℓ))

variable (G)

theorem exists_not_hasShortZeroSumSubseq_etaConstant_sub_one :
    ∃ S : Multiset G,
      S.card = etaConstant G - 1 ∧ ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) :=
  ((etaConstant_eq_iff_short (G := G)).mp rfl).2.2

/-- Every finite abelian group satisfies `AddMonoid.exponent G ≤ etaConstant G`. -/
theorem exponent_le_etaConstant : AddMonoid.exponent G ≤ etaConstant G :=
  (exponent_le_davenportConstant G).trans (davenportConstant_le_etaConstant G)

theorem etaConstant_le_egzConstant : etaConstant G ≤ egzConstant G := by
  rw [etaConstant_le_iff_short]
  have hexp : 0 < AddMonoid.exponent G :=
    AddMonoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ card_nsmul_eq_zero'
  refine ⟨egzConstant_pos G, fun S hS ↦ ?_⟩
  exact Multiset.HasZeroSumSubseq.hasShortZeroSumSubseq hexp le_rfl
    (hasZeroSumSubseq_of_egzConstant_le hS)

theorem exponent_le_egzConstant : AddMonoid.exponent G ≤ egzConstant G :=
  (exponent_le_etaConstant G).trans (etaConstant_le_egzConstant G)

/-- For any finite cyclic additive group `G`,
`egzConstant G = Group.gaoConstant (Multiplicative G)`. -/
theorem egzConstant_eq_gaoConstant_of_isAddCyclic [IsAddCyclic G] :
    egzConstant G = Group.gaoConstant (Multiplicative G) := by
  have hcard : Nat.card (Multiplicative G) = AddMonoid.exponent G := by
    rw [Nat.card_congr Multiplicative.toAdd, IsAddCyclic.exponent_eq_card]
  apply le_antisymm
  · rw [egzConstant_le_iff]
    refine ⟨Group.gaoConstant_pos _, fun S hS ↦ ?_⟩
    rw [Multiset.hasZeroSumSubseq_iff_hasProdOneSubseq, ← hcard]
    exact Group.hasProdOneSubseq_of_gaoConstant_le (by simpa using hS)
  · rw [Group.gaoConstant_le_iff]
    refine ⟨egzConstant_pos G, fun S hS ↦ ?_⟩
    let S' : Multiset G := S.map Multiplicative.toAdd
    have hmap : S'.map Multiplicative.ofAdd = S := by simp [S']
    rw [← hmap, ← Multiset.hasZeroSumSubseq_iff_hasProdOneSubseq, hcard]
    exact hasZeroSumSubseq_of_egzConstant_le (by simpa [S'] using hS)

end Constants

section PropertiesCD

open PaperLib.Multiset

variable (G : Type*) [AddCommGroup G]

/-- A finite abelian group `G` has **Property C** if every multiset over `G` of cardinality
`etaConstant G - 1` without a short zero-sum subsequence has the form `T^(exp G - 1)` for some
finite set `T ⊆ G`. -/
def HasPropertyC : Prop :=
  ∀ S : Multiset G, S.card = etaConstant G - 1 →
    ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) →
    S.OfFormSetRep (AddMonoid.exponent G - 1)

/-- A finite abelian group `G` has **Property D** if every multiset over `G` of cardinality
`egzConstant G - 1` without an `(exp G)`-term zero-sum subsequence has the form `T^(exp G - 1)`
for some finite set `T ⊆ G`. -/
def HasPropertyD : Prop :=
  ∀ S : Multiset G, S.card = egzConstant G - 1 →
    ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
    S.OfFormSetRep (AddMonoid.exponent G - 1)

theorem hasPropertyC_def :
    HasPropertyC G = (∀ S : Multiset G, S.card = etaConstant G - 1 →
      ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) →
      S.OfFormSetRep (AddMonoid.exponent G - 1)) :=
  rfl

theorem hasPropertyD_def :
    HasPropertyD G = (∀ S : Multiset G, S.card = egzConstant G - 1 →
      ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
      S.OfFormSetRep (AddMonoid.exponent G - 1)) :=
  rfl

theorem hasPropertyC_iff :
    HasPropertyC G ↔ ∀ S : Multiset G, S.card = etaConstant G - 1 →
      ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) →
      ∃ T : Finset G, S = T.val.bind fun t ↦ Multiset.replicate (AddMonoid.exponent G - 1) t :=
  Iff.rfl

theorem hasPropertyD_iff :
    HasPropertyD G ↔ ∀ S : Multiset G, S.card = egzConstant G - 1 →
      ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
      ∃ T : Finset G, S = T.val.bind fun t ↦ Multiset.replicate (AddMonoid.exponent G - 1) t :=
  Iff.rfl

theorem hasPropertyC_iff_count [DecidableEq G] :
    HasPropertyC G ↔ ∀ S : Multiset G, S.card = etaConstant G - 1 →
      ¬ S.HasShortZeroSumSubseq (AddMonoid.exponent G) →
      ∃ T : Finset G, ∀ g : G, S.count g = if g ∈ T then AddMonoid.exponent G - 1 else 0 := by
  simp_rw [hasPropertyC_def, Multiset.ofFormSetRep_iff_exists_count]

theorem hasPropertyD_iff_count [DecidableEq G] :
    HasPropertyD G ↔ ∀ S : Multiset G, S.card = egzConstant G - 1 →
      ¬ HasZeroSumSubseq (AddMonoid.exponent G) S →
      ∃ T : Finset G, ∀ g : G, S.count g = if g ∈ T then AddMonoid.exponent G - 1 else 0 := by
  simp_rw [hasPropertyD_def, Multiset.ofFormSetRep_iff_exists_count]

variable {G}

theorem hasPropertyC_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) :
    HasPropertyC G ↔ HasPropertyC H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  have heta : etaConstant G = etaConstant H := etaConstant_congr e
  refine ⟨fun h S hS hno ↦ ?_, fun h S hS hno ↦ ?_⟩
  · have hback : (S.map e.symm).map e = S := by simp
    rw [← hback, Multiset.ofFormSetRep_map_addEquiv_iff, ← hexp]
    refine h (S.map e.symm) (by simpa [heta] using hS) ?_
    rw [Multiset.hasShortZeroSumSubseq_map_addEquiv_iff, hexp]
    exact hno
  · rw [← Multiset.ofFormSetRep_map_addEquiv_iff e, hexp]
    refine h (S.map e) (by simpa [heta] using hS) ?_
    rwa [Multiset.hasShortZeroSumSubseq_map_addEquiv_iff, ← hexp]

theorem hasPropertyD_congr {H : Type*} [AddCommGroup H] (e : G ≃+ H) :
    HasPropertyD G ↔ HasPropertyD H := by
  have hexp : AddMonoid.exponent G = AddMonoid.exponent H := AddMonoid.exponent_eq_of_addEquiv e
  have hegz : egzConstant G = egzConstant H := egzConstant_congr e
  refine ⟨fun h S hS hno ↦ ?_, fun h S hS hno ↦ ?_⟩
  · have hback : (S.map e.symm).map e = S := by simp
    rw [← hback, Multiset.ofFormSetRep_map_addEquiv_iff, ← hexp]
    refine h (S.map e.symm) (by simpa [hegz] using hS) ?_
    rw [hasZeroSumSubseq_map_addEquiv_iff, hexp]
    exact hno
  · rw [← Multiset.ofFormSetRep_map_addEquiv_iff e, hexp]
    refine h (S.map e) (by simpa [hegz] using hS) ?_
    rwa [hasZeroSumSubseq_map_addEquiv_iff, ← hexp]

end PropertiesCD

end AddCommGroup

namespace Finset

open PaperLib.Multiset

/-- A finite subset `T ⊆ (Fin r → ZMod m)` is **`m`-good** if `T^(m - 1)` has no `m`-term
zero-sum subsequence. -/
def IsMGood {m r : ℕ} (T : Finset (Fin r → ZMod m)) : Prop :=
  ¬ HasZeroSumSubseq m (T.repeatElem (m - 1))

/-- A finite subset `T ⊆ (Fin r → ZMod m)` is **short `m`-good** if `T^(m - 1)` has no nonempty
zero-sum subsequence of length at most `m`. -/
def IsShortMGood {m r : ℕ} (T : Finset (Fin r → ZMod m)) : Prop :=
  ¬ (T.repeatElem (m - 1)).HasShortZeroSumSubseq m

theorem isMGood_def {m r : ℕ} (T : Finset (Fin r → ZMod m)) :
    T.IsMGood = ¬ HasZeroSumSubseq m (T.repeatElem (m - 1)) :=
  rfl

theorem isShortMGood_def {m r : ℕ} (T : Finset (Fin r → ZMod m)) :
    T.IsShortMGood = ¬ (T.repeatElem (m - 1)).HasShortZeroSumSubseq m :=
  rfl

theorem isMGood_iff {m r : ℕ} (T : Finset (Fin r → ZMod m)) :
    T.IsMGood ↔ ¬ HasZeroSumSubseq m (T.val.bind fun t ↦ Multiset.replicate (m - 1) t) :=
  Iff.rfl

theorem isShortMGood_iff {m r : ℕ} (T : Finset (Fin r → ZMod m)) :
    T.IsShortMGood ↔ ¬ (T.val.bind fun t ↦ Multiset.replicate (m - 1) t).HasShortZeroSumSubseq m :=
  Iff.rfl

theorem isMGood_empty {m r : ℕ} (hm : 1 ≤ m) : (∅ : Finset (Fin r → ZMod m)).IsMGood := by
  rw [isMGood_def, repeatElem_empty, zero_hasZeroSumSubseq_iff]
  omega

@[simp]
theorem isShortMGood_empty (m r : ℕ) : (∅ : Finset (Fin r → ZMod m)).IsShortMGood := by
  rw [isShortMGood_def, repeatElem_empty]
  simp

theorem IsMGood.subset {m r : ℕ} {T₁ T₂ : Finset (Fin r → ZMod m)}
    (hsub : T₁ ⊆ T₂) (hT₂ : T₂.IsMGood) : T₁.IsMGood :=
  fun h ↦ hT₂ (h.mono (repeatElem_le_repeatElem le_rfl hsub))

theorem IsShortMGood.subset {m r : ℕ} {T₁ T₂ : Finset (Fin r → ZMod m)}
    (hsub : T₁ ⊆ T₂) (hT₂ : T₂.IsShortMGood) : T₁.IsShortMGood :=
  fun h ↦ hT₂ (h.mono (repeatElem_le_repeatElem le_rfl hsub))

theorem IsShortMGood.isMGood {m r : ℕ} (hm : 1 ≤ m) {T : Finset (Fin r → ZMod m)}
    (hT : T.IsShortMGood) : T.IsMGood :=
  fun h ↦ hT (Multiset.HasZeroSumSubseq.hasShortZeroSumSubseq hm le_rfl h)

theorem isMGood_image_add_const_iff {m r : ℕ} (T : Finset (Fin r → ZMod m))
    (a : Fin r → ZMod m) : (T.image (· + a)).IsMGood ↔ T.IsMGood := by
  have hinj : Function.Injective (· + a : (Fin r → ZMod m) → _) := fun _ _ h ↦ add_right_cancel h
  have ha : m • a = 0 := by ext i; simp
  rw [isMGood_def, isMGood_def, ← map_repeatElem_of_injOn hinj.injOn]
  exact not_congr (Multiset.hasZeroSumSubseq_map_add_const_iff ha)

theorem IsMGood.erase_zero_isShortMGood {m r : ℕ} (hm : 1 ≤ m)
    {T : Finset (Fin r → ZMod m)} (hT : T.IsMGood) (h0 : (0 : Fin r → ZMod m) ∈ T) :
    (T.erase 0).IsShortMGood := by
  classical
  rw [isShortMGood_def, ← Multiset.hasZeroSumSubseq_replicate_zero_add_iff hm,
    ← repeatElem_insert (notMem_erase 0 T), insert_erase h0]
  exact hT

end Finset

namespace AddCommGroup

/-- `M_m(r)`: the maximum cardinality of an `m`-good subset of `Fin r → ZMod m`. -/
noncomputable def goodSetMaxCard (m r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsMGood ∧ T.card = k}

/-- `N_m(r)`: the maximum cardinality of a short `m`-good subset of `Fin r → ZMod m`. -/
noncomputable def goodShortMaxCard (m r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsShortMGood ∧ T.card = k}

theorem goodSetMaxCard_def (m r : ℕ) :
    goodSetMaxCard m r = sSup {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsMGood ∧ T.card = k} :=
  rfl

theorem goodShortMaxCard_def (m r : ℕ) :
    goodShortMaxCard m r =
      sSup {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsShortMGood ∧ T.card = k} :=
  rfl

private lemma goodSetMaxCard_bddAbove (m r : ℕ) [NeZero m] :
    BddAbove {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsMGood ∧ T.card = k} :=
  ⟨m ^ r, by
    rintro k ⟨T, _, rfl⟩
    calc
      T.card ≤ Fintype.card (Fin r → ZMod m) := Finset.card_le_univ T
      _ = m ^ r := by simp⟩

private lemma goodShortMaxCard_bddAbove (m r : ℕ) [NeZero m] :
    BddAbove {k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsShortMGood ∧ T.card = k} :=
  ⟨m ^ r, by
    rintro k ⟨T, _, rfl⟩
    calc
      T.card ≤ Fintype.card (Fin r → ZMod m) := Finset.card_le_univ T
      _ = m ^ r := by simp⟩

end AddCommGroup

namespace Finset

theorem IsMGood.le_goodSetMaxCard {m r : ℕ} [NeZero m]
    {T : Finset (Fin r → ZMod m)} (hT : T.IsMGood) : T.card ≤ AddCommGroup.goodSetMaxCard m r :=
  le_csSup (AddCommGroup.goodSetMaxCard_bddAbove m r) ⟨T, hT, rfl⟩

theorem IsShortMGood.le_goodShortMaxCard {m r : ℕ} [NeZero m]
    {T : Finset (Fin r → ZMod m)} (hT : T.IsShortMGood) :
    T.card ≤ AddCommGroup.goodShortMaxCard m r :=
  le_csSup (AddCommGroup.goodShortMaxCard_bddAbove m r) ⟨T, hT, rfl⟩

end Finset

namespace AddCommGroup

theorem exists_isMGood_card_eq_goodSetMaxCard (m r : ℕ) [NeZero m] :
    ∃ T : Finset (Fin r → ZMod m), T.IsMGood ∧ T.card = goodSetMaxCard m r := by
  have hne : ({k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsMGood ∧ T.card = k}).Nonempty :=
    ⟨0, ∅, Finset.isMGood_empty (NeZero.one_le), rfl⟩
  exact Nat.sSup_mem hne (goodSetMaxCard_bddAbove m r)

theorem exists_isShortMGood_card_eq_goodShortMaxCard (m r : ℕ) [NeZero m] :
    ∃ T : Finset (Fin r → ZMod m), T.IsShortMGood ∧ T.card = goodShortMaxCard m r := by
  have hne : ({k : ℕ | ∃ T : Finset (Fin r → ZMod m), T.IsShortMGood ∧ T.card = k}).Nonempty :=
    ⟨0, ∅, Finset.isShortMGood_empty m r, rfl⟩
  exact Nat.sSup_mem hne (goodShortMaxCard_bddAbove m r)

theorem goodSetMaxCard_le_pow (m r : ℕ) [NeZero m] : goodSetMaxCard m r ≤ m ^ r := by
  obtain ⟨T, _, hT⟩ := exists_isMGood_card_eq_goodSetMaxCard m r
  rw [← hT]
  calc
    T.card ≤ Fintype.card (Fin r → ZMod m) := Finset.card_le_univ T
    _ = m ^ r := by simp

theorem goodShortMaxCard_le_pow (m r : ℕ) [NeZero m] : goodShortMaxCard m r ≤ m ^ r := by
  obtain ⟨T, _, hT⟩ := exists_isShortMGood_card_eq_goodShortMaxCard m r
  rw [← hT]
  calc
    T.card ≤ Fintype.card (Fin r → ZMod m) := Finset.card_le_univ T
    _ = m ^ r := by simp

theorem goodSetMaxCard_pos (m r : ℕ) [NeZero m] : 0 < goodSetMaxCard m r := by
  have hm : 1 ≤ m := NeZero.one_le
  have h0 : ({0} : Finset (Fin r → ZMod m)).IsMGood := by
    rw [Finset.isMGood_def]
    intro h
    have hcard := h.le_card
    simp only [Finset.card_repeatElem, Finset.card_singleton, one_mul] at hcard
    omega
  have h1 : 1 ≤ goodSetMaxCard m r := by simpa using h0.le_goodSetMaxCard
  exact h1

theorem goodShortMaxCard_le_goodSetMaxCard (m r : ℕ) [NeZero m] :
    goodShortMaxCard m r ≤ goodSetMaxCard m r := by
  obtain ⟨T, hT, hcard⟩ := exists_isShortMGood_card_eq_goodShortMaxCard m r
  rw [← hcard]
  exact (hT.isMGood NeZero.one_le).le_goodSetMaxCard

end AddCommGroup
