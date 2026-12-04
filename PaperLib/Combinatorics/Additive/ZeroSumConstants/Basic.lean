module

public import PaperLib.Combinatorics.Additive.ZeroSumConstants.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Structural Zero-Sum Tools: `η` Bound, Doubling, Divisor Lemma, and Harborth Bounds

This module develops the general structural tools for zero-sum constants and `m`-good sets:

- `AddCommGroup.card_add_two_le_etaConstant_add_exponent` (`sub_exponent_add_two_le_etaConstant`):
  when a sequence without an `(exp G)`-term zero-sum subsequence has a term of multiplicity
  `exp G - 1`, its length yields the lower bound `etaConstant G ≥ |S| - exp G + 2`.
- `Multiset.doubleZeroPair`: the doubling construction `S × {0, 1}` preserving multiplicities
  and zero-sum-freeness, together with coordinate rotation equivalence to `Fin.cons`.
- Divisor lemma (`Finset.IsMGood.injOn_castHom`, `Finset.IsMGood.image_castHom`,
  `Finset.IsShortMGood.image_castHom`, `AddCommGroup.goodSetMaxCard_le_of_dvd`,
  `AddCommGroup.goodShortMaxCard_le_of_dvd`): reduction modulo `d ∣ m` (`2 ≤ d`).
- Concatenation product (`Finset.appendProd`, `Finset.IsMGood.appendProd`) and the binary cube
  (`Finset.binaryBox`, `Finset.isMGood_binaryBox`, `Finset.isShortMGood_binaryBox_erase_zero`).
- Basic extremal identities (`Multiset.nodup_of_not_hasZeroSumSubseq_bind`,
  `AddCommGroup.goodSetMaxCard_mul_pred_add_one_le_egzConstant`,
  `AddCommGroup.goodShortMaxCard_mul_pred_add_one_le_etaConstant`,
  `AddCommGroup.HasPropertyD.egzConstant_sub_one_eq`,
  `AddCommGroup.HasPropertyC.etaConstant_sub_one_eq`,
  `AddCommGroup.goodSetMaxCard_sub_one_le_goodShortMaxCard`,
  `AddCommGroup.hasPropertyD_iff_egzConstant_eq_and`,
  `AddCommGroup.hasPropertyC_iff_etaConstant_eq_and`), even-modulus values `M_m(r) = 2 ^ r` and
  `N_m(r) = 2 ^ r - 1`, and Harborth's lower bounds (`AddCommGroup.harborth_le_egzConstant`,
  `AddCommGroup.harborth_le_etaConstant`).

## Main declarations

- `AddCommGroup.card_add_two_le_etaConstant_add_exponent`,
  `AddCommGroup.sub_exponent_add_two_le_etaConstant`
- `Multiset.doubleZeroPair`, `Multiset.not_hasZeroSumSubseq_doubleZeroPair`,
  `Multiset.map_finRotate_doubleZeroPair`
- `Finset.IsMGood.injOn_castHom`, `Finset.IsMGood.image_castHom`,
  `Finset.IsShortMGood.image_castHom`, `AddCommGroup.goodSetMaxCard_le_of_dvd`,
  `AddCommGroup.goodShortMaxCard_le_of_dvd`
- `Finset.appendProd`, `Finset.IsMGood.appendProd`, `Finset.isMGood_binaryPair_finOne`,
  `Finset.binaryBox`, `Finset.card_binaryBox`, `Finset.isMGood_binaryBox`,
  `Finset.isShortMGood_binaryBox_erase_zero`
- `Multiset.nodup_of_not_hasZeroSumSubseq_bind`,
  `AddCommGroup.goodSetMaxCard_eq_two_pow_of_even`,
  `AddCommGroup.goodShortMaxCard_eq_two_pow_sub_one_of_even`,
  `AddCommGroup.harborth_le_egzConstant`, `AddCommGroup.harborth_le_etaConstant`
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

private lemma zmod_zero_ne_one {n : ℕ} (hn : 2 ≤ n) : (0 : ZMod n) ≠ 1 := by
  have hne : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma binary_multiset_eq_replicate {n : ℕ} (hn : 2 ≤ n) (U : Multiset (ZMod n))
    (hmem : ∀ x ∈ U, x = 0 ∨ x = 1) :
    U = Multiset.replicate (U.count 0) 0 + Multiset.replicate (U.count 1) 1 := by
  have h01 := zmod_zero_ne_one hn
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hx0 : x = 0
  · subst hx0; simp [h01.symm]
  · by_cases hx1 : x = 1
    · subst hx1; simp [h01]
    · simp only [Ne.symm hx0, Ne.symm hx1, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases hmem x hm with rfl | rfl <;> contradiction

end Helpers

namespace AddCommGroup

open PaperLib.AddCommGroup PaperLib.Multiset

/-- If `S` over `G` has no `(exp G)`-term zero-sum subsequence and contains a term of multiplicity
at least `exp G - 1`, then `S.card + 2 ≤ etaConstant G + AddMonoid.exponent G`. -/
theorem card_add_two_le_etaConstant_add_exponent {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {S : Multiset G} (hno : ¬ HasZeroSumSubseq (AddMonoid.exponent G) S)
    (ht : ∃ t : G, AddMonoid.exponent G - 1 ≤ S.count t) :
    S.card + 2 ≤ etaConstant G + AddMonoid.exponent G := by
  set n := AddMonoid.exponent G
  have hn_pos : 1 ≤ n := by
    have hfin := AddGroup.exponent_dvd_nat_card (G := G)
    have hne0 : AddMonoid.exponent G ≠ 0 := fun h ↦ by
      rw [h, zero_dvd_iff] at hfin
      exact Nat.card_pos.ne' hfin
    omega
  rcases ht with ⟨t, htcnt⟩
  let S' : Multiset G := S.map (· - t)
  have hS'_no : ¬ HasZeroSumSubseq n S' := by
    simpa [S', sub_eq_add_neg] using
      (Multiset.hasZeroSumSubseq_map_add_const_exponent_iff (-t)).not.mpr hno
  have hcnt0 : n - 1 ≤ S'.count 0 := by
    have hinj : Function.Injective (· - t : G → G) := sub_left_injective
    have heq := Multiset.count_map_eq_count' (· - t) S hinj t
    simpa [S'] using htcnt.trans_eq heq.symm
  rcases Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hcnt0) with
    ⟨R, hS'_eq⟩
  have hR_no : ¬ R.HasShortZeroSumSubseq n := by
    intro hR
    rw [← Multiset.hasZeroSumSubseq_replicate_zero_add_iff hn_pos] at hR
    exact hS'_no (hS'_eq ▸ hR)
  have hR_lt : R.card < etaConstant G := lt_etaConstant_iff_short.mpr ⟨R, rfl, hR_no⟩
  have hSc : S.card = (n - 1) + R.card := by
    have h1 : S'.card = S.card := Multiset.card_map _ _
    rw [hS'_eq, Multiset.card_add, Multiset.card_replicate] at h1
    exact h1.symm
  omega

/-- Subtraction form of the `η` lower bound for sequences containing a term of multiplicity at
least `AddMonoid.exponent G - 1`. -/
theorem sub_exponent_add_two_le_etaConstant {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] (hexp : 2 ≤ AddMonoid.exponent G) {S : Multiset G}
    (hno : ¬ HasZeroSumSubseq (AddMonoid.exponent G) S)
    (ht : ∃ t : G, AddMonoid.exponent G - 1 ≤ S.count t) :
    S.card - AddMonoid.exponent G + 2 ≤ etaConstant G := by
  have hle := card_add_two_le_etaConstant_add_exponent hno ht
  have heta := exponent_le_etaConstant G
  omega

end AddCommGroup

namespace Multiset

section Doubling

/-- The doubling construction `S × {0, 1}` over `Fin (r + 1) → ZMod n`, replacing each term `g`
by `Fin.snoc g 0` and `Fin.snoc g 1`. -/
def doubleZeroPair {n r : ℕ} (S : Multiset (Fin r → ZMod n)) :
    Multiset (Fin (r + 1) → ZMod n) :=
  S.map (fun g ↦ Fin.snoc g 0) + S.map (fun g ↦ Fin.snoc g 1)

theorem doubleZeroPair_def {n r : ℕ} (S : Multiset (Fin r → ZMod n)) :
    doubleZeroPair S = S.map (fun g ↦ Fin.snoc g 0) + S.map (fun g ↦ Fin.snoc g 1) :=
  rfl

@[simp]
theorem card_doubleZeroPair {n r : ℕ} (S : Multiset (Fin r → ZMod n)) :
    (doubleZeroPair S).card = 2 * S.card := by
  simp [doubleZeroPair_def, two_mul]

private lemma count_map_snoc_const {n r : ℕ} (c : ZMod n) (S : Multiset (Fin r → ZMod n))
    (v : Fin (r + 1) → ZMod n) :
    (S.map (fun g ↦ Fin.snoc g c)).count v =
      if v (Fin.last r) = c then S.count (Fin.init v) else 0 := by
  classical
  let f : (Fin r → ZMod n) → Fin (r + 1) → ZMod n := fun g ↦ Fin.snoc g c
  have hinj : Function.Injective f := Fin.snoc_left_injective (α := fun _ ↦ ZMod n) c
  split_ifs with hv
  · have hv_eq : v = f (Fin.init v) := by
      conv_lhs => rw [← Fin.snoc_init_self v, hv]
    rw [hv_eq]
    simpa [f, Fin.init_snoc (α := fun _ ↦ ZMod n) c] using
      count_map_eq_count' f S hinj (Fin.init v)
  · rw [count_eq_zero]
    intro hmem
    rcases mem_map.mp hmem with ⟨g, _, rfl⟩
    exact hv (by simp)

theorem count_doubleZeroPair {n r : ℕ} (hn : 2 ≤ n) (S : Multiset (Fin r → ZMod n))
    (v : Fin (r + 1) → ZMod n) :
    (doubleZeroPair S).count v =
      if v (Fin.last r) = 0 ∨ v (Fin.last r) = 1 then S.count (Fin.init v) else 0 := by
  have h01 := zmod_zero_ne_one hn
  rw [doubleZeroPair_def, count_add, count_map_snoc_const 0, count_map_snoc_const 1]
  by_cases h0 : v (Fin.last r) = 0
  · simp [h0, h01]
  · by_cases h1 : v (Fin.last r) = 1
    · simp [h1, h01.symm]
    · simp [h0, h1]

theorem count_doubleZeroPair_snoc_zero {n r : ℕ} (hn : 2 ≤ n) (S : Multiset (Fin r → ZMod n))
    (g : Fin r → ZMod n) :
    (doubleZeroPair S).count (Fin.snoc g 0) = S.count g := by
  simp [count_doubleZeroPair hn]

theorem count_doubleZeroPair_snoc_one {n r : ℕ} (hn : 2 ≤ n) (S : Multiset (Fin r → ZMod n))
    (g : Fin r → ZMod n) :
    (doubleZeroPair S).count (Fin.snoc g 1) = S.count g := by
  simp [count_doubleZeroPair hn]

/-- Doubling preserves the absence of `n`-term zero-sum subsequences when `2 ≤ n`. -/
theorem not_hasZeroSumSubseq_doubleZeroPair {n r : ℕ} (hn : 2 ≤ n)
    {S : Multiset (Fin r → ZMod n)} (hno : ¬ PaperLib.Multiset.HasZeroSumSubseq n S) :
    ¬ PaperLib.Multiset.HasZeroSumSubseq n (doubleZeroPair S) := by
  classical
  have hne : NeZero n := ⟨by omega⟩
  rw [PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨T, hTS, hTc, hTsum⟩
  let lastHom : (Fin (r + 1) → ZMod n) →+ ZMod n :=
    { toFun := fun v ↦ v (Fin.last r)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let initHom : (Fin (r + 1) → ZMod n) →+ (Fin r → ZMod n) :=
    { toFun := Fin.init
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hlast_mem : ∀ x ∈ T.map lastHom, x = 0 ∨ x = 1 := by
    intro x hx
    rcases mem_map.mp hx with ⟨v, hv, rfl⟩
    have hvS : v ∈ doubleZeroPair S := mem_of_le hTS hv
    rw [doubleZeroPair_def] at hvS
    rcases mem_add.mp hvS with h0 | h1
    · rcases mem_map.mp h0 with ⟨g, _, rfl⟩; exact Or.inl (by simp [lastHom])
    · rcases mem_map.mp h1 with ⟨g, _, rfl⟩; exact Or.inr (by simp [lastHom])
  let k₀ : ℕ := (T.map lastHom).count 0
  let k₁ : ℕ := (T.map lastHom).count 1
  have hmap_eq : T.map lastHom = replicate k₀ 0 + replicate k₁ 1 :=
    binary_multiset_eq_replicate hn (T.map lastHom) hlast_mem
  have hk_sum_card : k₀ + k₁ = n := by
    have h1 := congrArg card hmap_eq
    simpa [hTc] using h1.symm
  have hk₁_zero : (k₁ : ZMod n) = 0 := by
    have hsum : (T.map lastHom).sum = 0 := by rw [← map_multiset_sum, hTsum, _root_.map_zero]
    rw [hmap_eq] at hsum
    simpa using hsum
  have hdvd : n ∣ k₁ := (ZMod.natCast_eq_zero_iff k₁ n).mp hk₁_zero
  have hT_le_of_all : ∀ c : ZMod n, (c = 0 ∨ c = 1) →
      (∀ v ∈ T, v (Fin.last r) = c) → T ≤ S.map (fun g ↦ Fin.snoc g c) := by
    intro c hc hall
    rw [le_iff_count]
    intro v
    by_cases hvT : v ∈ T
    · have hvc : v (Fin.last r) = c := hall v hvT
      have hcnt1 := (le_iff_count.mp hTS) v
      rw [count_doubleZeroPair hn] at hcnt1
      have hcnt2 := count_map_snoc_const c S v
      simp only [hvc, ↓reduceIte] at hcnt2
      rw [hcnt2]
      exact hcnt1.trans_eq (by simp [hc, hvc])
    · simp [count_eq_zero.mpr hvT]
  have hproj_no : ∀ c : ZMod n, (c = 0 ∨ c = 1) → (∀ v ∈ T, v (Fin.last r) = c) → False := by
    intro c hc hall
    have hT_le := hT_le_of_all c hc hall
    refine hno ⟨T.map initHom, ?_, by simpa using hTc,
      by rw [← map_multiset_sum, hTsum, _root_.map_zero]⟩
    have hinit : (S.map (fun g ↦ Fin.snoc g c)).map initHom = S := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id S]
      exact Multiset.map_congr rfl fun g _ ↦ by
        dsimp [initHom]
        exact Fin.init_snoc (α := fun _ ↦ ZMod n) c g
    exact hinit ▸ map_le_map hT_le
  rcases eq_or_ne k₁ 0 with hk₁0 | hk₁_ne
  · refine hproj_no 0 (Or.inl rfl) fun v hv ↦ ?_
    have hmem : v (Fin.last r) ∈ T.map lastHom := mem_map_of_mem lastHom hv
    rw [hmap_eq, hk₁0, replicate_zero, add_zero] at hmem
    exact eq_of_mem_replicate hmem
  · have hk₁_ge : n ≤ k₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hk₁_ne) hdvd
    have hk₀_eq : k₀ = 0 := by omega
    refine hproj_no 1 (Or.inr rfl) fun v hv ↦ ?_
    have hmem : v (Fin.last r) ∈ T.map lastHom := mem_map_of_mem lastHom hv
    rw [hmap_eq, hk₀_eq, replicate_zero, zero_add] at hmem
    exact eq_of_mem_replicate hmem

/-- Equivalence of `doubleZeroPair` with `Fin.cons 0 g` and `Fin.cons 1 g` via coordinate
rotation `finRotate`. -/
theorem map_finRotate_doubleZeroPair {n r : ℕ} (S : Multiset (Fin r → ZMod n)) :
    (doubleZeroPair S).map (fun v ↦ v ∘ (finRotate (r + 1)).symm) =
      S.map (fun g ↦ Fin.cons (α := fun _ ↦ ZMod n) 0 g) +
        S.map (fun g ↦ Fin.cons (α := fun _ ↦ ZMod n) 1 g) := by
  have hcomp : ∀ c : ZMod n,
      (fun v : Fin (r + 1) → ZMod n ↦ v ∘ (finRotate (r + 1)).symm) ∘ (fun g ↦ Fin.snoc g c) =
        fun g ↦ Fin.cons (α := fun _ ↦ ZMod n) c g := by
    intro c
    ext g i
    simp [Fin.snoc_eq_cons_rotate]
  simp only [doubleZeroPair_def, map_add, map_map, hcomp]

end Doubling

end Multiset

section DivisorAndProd

private def piCastHom (r m d : ℕ) (hd : d ∣ m) : (Fin r → ZMod m) →+ (Fin r → ZMod d) where
  toFun v i := ZMod.castHom hd (ZMod d) (v i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; exact map_add (ZMod.castHom hd (ZMod d)) (x i) (y i)

private lemma nsmul_div_eq_zero_of_castHom_eq_zero {m d : ℕ} (hd : d ∣ m) {x : ZMod m}
    (hx : ZMod.castHom hd (ZMod d) x = 0) : (m / d) • x = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hne : NeZero m := ⟨hm0⟩
  have hcast : ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ x.val
  have hdvd : d ∣ x.val := (ZMod.natCast_eq_zero_iff x.val d).mp (hcast.symm.trans hx)
  rcases hdvd with ⟨k, hk⟩
  calc
    (m / d) • x = (m / d) • (x.val : ZMod m) := by rw [ZMod.natCast_zmod_val]
    _ = (((m / d) * (d * k) : ℕ) : ZMod m) := by simp [hk, nsmul_eq_mul]
    _ = (((m / d * d) * k : ℕ) : ZMod m) := by rw [mul_assoc]
    _ = ((m * k : ℕ) : ZMod m) := by rw [Nat.div_mul_cancel hd]
    _ = 0 := by simp

private lemma sum_piCastHom_eval {r m d : ℕ} (hd : d ∣ m) (W' : Multiset (Fin r → ZMod m))
    (i : Fin r) : ZMod.castHom hd (ZMod d) (W'.sum i) = ((W'.map (piCastHom r m d hd)).sum) i := by
  induction W' using Multiset.induction_on with
  | empty => simp
  | cons x tl ih =>
    simp only [Multiset.sum_cons, Pi.add_apply, map_add, Multiset.map_cons,
      piCastHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ih]

private lemma lift_zero_sum_of_piCastHom {r m d : ℕ} [NeZero m] (hd : d ∣ m) (hd1 : 1 ≤ d)
    {T : Finset (Fin r → ZMod m)} (hT : T.IsMGood)
    {W' : Multiset (Fin r → ZMod m)} (hW'mem : ∀ x ∈ W', x ∈ T) (hW'cnt : ∀ x, W'.count x ≤ d - 1)
    (hW'sum : (W'.map (piCastHom r m d hd)).sum = 0) (hW'card : W'.card = d) : False := by
  classical
  let q := m / d
  have hqd : q * d = m := Nat.div_mul_cancel hd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) hd1
  let W : Multiset (Fin r → ZMod m) := q • W'
  have hW_le : W ≤ T.repeatElem (m - 1) := by
    rw [Finset.le_repeatElem_iff]
    refine ⟨fun x hx ↦ hW'mem x (Multiset.mem_of_mem_nsmul hx), fun x ↦ ?_⟩
    rw [Multiset.count_nsmul]
    calc
      q * W'.count x ≤ q * (d - 1) := Nat.mul_le_mul_left q (hW'cnt x)
      _ = q * d - q := Nat.mul_sub_left_distrib q d 1 |>.trans (by simp)
      _ ≤ m - 1 := by omega
  have hW_card : W.card = m := by rw [Multiset.card_nsmul, hW'card, hqd]
  have hW_sum : W.sum = 0 := by
    rw [Multiset.sum_nsmul]
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply]
    refine nsmul_div_eq_zero_of_castHom_eq_zero hd ?_
    rw [sum_piCastHom_eval hd W' i, hW'sum, Pi.zero_apply]
  rw [Finset.isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff] at hT
  exact hT ⟨W, hW_le, hW_card, hW_sum⟩

namespace Finset

/-- **Divisor lemma (injectivity)**: if `d ∣ m` with `2 ≤ d` and `[NeZero m]`, then coordinatewise
reduction modulo `d` is injective on every `m`-good set `T ⊆ Fin r → ZMod m`. -/
theorem IsMGood.injOn_castHom {m d r : ℕ} [NeZero m] (hd : d ∣ m) (hd2 : 2 ≤ d)
    {T : Finset (Fin r → ZMod m)} (hT : T.IsMGood) :
    Set.InjOn (fun (v : Fin r → ZMod m) i ↦ ZMod.castHom hd (ZMod d) (v i)) T := by
  classical
  intro t₁ ht₁ t₂ ht₂ hpi
  by_contra hne
  let W' : Multiset (Fin r → ZMod m) := Multiset.replicate (d - 1) t₁ + {t₂}
  refine lift_zero_sum_of_piCastHom hd (by omega) hT (W' := W') ?_ ?_ ?_ ?_
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (Multiset.eq_of_mem_replicate h) ▸ ht₁
    · exact (Multiset.mem_singleton.mp h) ▸ ht₂
  · intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
    by_cases hx1 : x = t₁
    · subst hx1; simp [hne]
    · by_cases hx2 : x = t₂
      · subst hx2; simp [Ne.symm hx1]; omega
      · simp [Ne.symm hx1, hx2]
  · have hpi' : piCastHom r m d hd t₁ = piCastHom r m d hd t₂ := hpi
    have hd_ne : NeZero d := ⟨by omega⟩
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_replicate, Multiset.sum_singleton, ← hpi', ← succ_nsmul,
      Nat.sub_add_cancel (by omega)]
    ext i
    simp
  · simp [W']; omega

/-- **Divisor lemma (`m`-goodness)**: if `d ∣ m` with `2 ≤ d` and `[NeZero m]`, then the reduction
modulo `d` of an `m`-good set is `d`-good. -/
theorem IsMGood.image_castHom {m d r : ℕ} [NeZero m] (hd : d ∣ m) (hd2 : 2 ≤ d)
    {T : Finset (Fin r → ZMod m)} (hT : T.IsMGood) :
    (T.image (fun v i ↦ ZMod.castHom hd (ZMod d) (v i))).IsMGood := by
  classical
  have hinj := hT.injOn_castHom hd hd2
  let π := piCastHom r m d hd
  rw [isMGood_def, ← map_repeatElem_of_injOn hinj, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨U, hUle, hUc, hUsum⟩
  rcases exists_le_of_le_map π hUle with ⟨W', hW'le, rfl⟩
  rw [le_repeatElem_iff] at hW'le
  exact lift_zero_sum_of_piCastHom hd (by omega) hT hW'le.1 hW'le.2 hUsum (by simpa using hUc)

/-- **Divisor lemma (short `m`-goodness)**: if `d ∣ m` with `2 ≤ d` and `[NeZero m]`, then the
reduction modulo `d` of a short `m`-good set is short `d`-good. -/
theorem IsShortMGood.image_castHom {m d r : ℕ} [NeZero m] (hd : d ∣ m) (hd2 : 2 ≤ d)
    {T : Finset (Fin r → ZMod m)} (hT : T.IsShortMGood) :
    (T.image (fun v i ↦ ZMod.castHom hd (ZMod d) (v i))).IsShortMGood := by
  classical
  have hTm : T.IsMGood := hT.isMGood NeZero.one_le
  have hinj := hTm.injOn_castHom hd hd2
  let π := piCastHom r m d hd
  rw [isShortMGood_def, ← map_repeatElem_of_injOn hinj, Multiset.hasShortZeroSumSubseq_iff]
  rintro ⟨k, hk1, hkd, U, hUle, hUc, hUsum⟩
  rcases exists_le_of_le_map π hUle with ⟨W', hW'le, rfl⟩
  rw [le_repeatElem_iff] at hW'le
  let q := m / d
  have hqd : q * d = m := Nat.div_mul_cancel hd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) (by omega)
  let W : Multiset (Fin r → ZMod m) := q • W'
  rw [isShortMGood_def, Multiset.hasShortZeroSumSubseq_iff] at hT
  refine hT ⟨W.card, ?_, ?_, W, ?_, rfl, ?_⟩
  · rw [Multiset.card_nsmul]
    have hW'c : W'.card = k := by simpa using hUc
    rw [hW'c]
    exact Nat.mul_pos hq_pos hk1
  · rw [Multiset.card_nsmul]
    have hW'c : W'.card = k := by simpa using hUc
    rw [hW'c]
    exact (Nat.mul_le_mul_left q hkd).trans_eq hqd
  · rw [le_repeatElem_iff]
    refine ⟨fun x hx ↦ hW'le.1 x (Multiset.mem_of_mem_nsmul hx), fun x ↦ ?_⟩
    rw [Multiset.count_nsmul]
    calc
      q * W'.count x ≤ q * (d - 1) := Nat.mul_le_mul_left q (hW'le.2 x)
      _ = q * d - q := Nat.mul_sub_left_distrib q d 1 |>.trans (by simp)
      _ ≤ m - 1 := by omega
  · rw [Multiset.sum_nsmul]
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply]
    refine nsmul_div_eq_zero_of_castHom_eq_zero hd ?_
    rw [sum_piCastHom_eval hd W' i, hUsum, Pi.zero_apply]

end Finset

namespace AddCommGroup

theorem goodSetMaxCard_le_of_dvd {m d r : ℕ} [NeZero m] (hd : d ∣ m) (hd2 : 2 ≤ d) :
    goodSetMaxCard m r ≤ goodSetMaxCard d r := by
  have hne : NeZero d := ⟨by omega⟩
  obtain ⟨T, hT, hcard⟩ := exists_isMGood_card_eq_goodSetMaxCard m r
  have hinj := hT.injOn_castHom hd hd2
  have himg := hT.image_castHom hd hd2
  rw [← hcard, ← Finset.card_image_of_injOn hinj]
  exact himg.le_goodSetMaxCard

theorem goodShortMaxCard_le_of_dvd {m d r : ℕ} [NeZero m] (hd : d ∣ m) (hd2 : 2 ≤ d) :
    goodShortMaxCard m r ≤ goodShortMaxCard d r := by
  have hne : NeZero d := ⟨by omega⟩
  obtain ⟨T, hT, hcard⟩ := exists_isShortMGood_card_eq_goodShortMaxCard m r
  have hinj := (hT.isMGood NeZero.one_le).injOn_castHom hd hd2
  have himg := hT.image_castHom hd hd2
  rw [← hcard, ← Finset.card_image_of_injOn hinj]
  exact himg.le_goodShortMaxCard

end AddCommGroup

namespace Finset

/-- Concatenation product of subsets `A ⊆ Fin r₁ → α` and `B ⊆ Fin r₂ → α` in
`Fin (r₁ + r₂) → α`. -/
def appendProd {α : Type*} [DecidableEq α] {r₁ r₂ : ℕ}
    (A : Finset (Fin r₁ → α)) (B : Finset (Fin r₂ → α)) : Finset (Fin (r₁ + r₂) → α) :=
  (A ×ˢ B).image fun p ↦ Fin.append p.1 p.2

theorem appendProd_def {α : Type*} [DecidableEq α] {r₁ r₂ : ℕ}
    (A : Finset (Fin r₁ → α)) (B : Finset (Fin r₂ → α)) :
    A.appendProd B = (A ×ˢ B).image fun p ↦ Fin.append p.1 p.2 :=
  rfl

private lemma fin_append_injective {α : Type*} {r₁ r₂ : ℕ} :
    Function.Injective (fun p : (Fin r₁ → α) × (Fin r₂ → α) ↦ Fin.append p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : a₁ = a₂ := by
    ext i
    simpa [Fin.append_left] using congrFun h (Fin.castAdd r₂ i)
  have h2 : b₁ = b₂ := by
    ext j
    simpa [Fin.append_right] using congrFun h (Fin.natAdd r₁ j)
  exact Prod.ext h1 h2

@[simp]
theorem mem_appendProd {α : Type*} [DecidableEq α] {r₁ r₂ : ℕ}
    {A : Finset (Fin r₁ → α)} {B : Finset (Fin r₂ → α)} {v : Fin (r₁ + r₂) → α} :
    v ∈ A.appendProd B ↔
      (fun i ↦ v (Fin.castAdd r₂ i)) ∈ A ∧ (fun j ↦ v (Fin.natAdd r₁ j)) ∈ B := by
  rw [appendProd_def, mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab
    simpa [Fin.append_left, Fin.append_right] using hab
  · rintro ⟨hv1, hv2⟩
    refine ⟨(fun i ↦ v (Fin.castAdd r₂ i), fun j ↦ v (Fin.natAdd r₁ j)),
      mem_product.mpr ⟨hv1, hv2⟩, ?_⟩
    exact Fin.append_castAdd_natAdd

@[simp]
theorem card_appendProd {α : Type*} [DecidableEq α] {r₁ r₂ : ℕ}
    (A : Finset (Fin r₁ → α)) (B : Finset (Fin r₂ → α)) :
    (A.appendProd B).card = A.card * B.card := by
  rw [appendProd_def, card_image_of_injective _ fin_append_injective, card_product]

/-- Product of `m`-good sets: if `A` and `B` are `m`-good (`1 ≤ m`), then `A.appendProd B` is
`m`-good. -/
theorem IsMGood.appendProd {m r₁ r₂ : ℕ} (_hm : 1 ≤ m) {A : Finset (Fin r₁ → ZMod m)}
    {B : Finset (Fin r₂ → ZMod m)} (hA : A.IsMGood) (hB : B.IsMGood) :
    (A.appendProd B).IsMGood := by
  classical
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨W, hWle, hWc, hWsum⟩
  rw [le_repeatElem_iff] at hWle
  let p₁ : (Fin (r₁ + r₂) → ZMod m) →+ (Fin r₁ → ZMod m) :=
    { toFun := fun v i ↦ v (Fin.castAdd r₂ i)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let p₂ : (Fin (r₁ + r₂) → ZMod m) →+ (Fin r₂ → ZMod m) :=
    { toFun := fun v j ↦ v (Fin.natAdd r₁ j)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let W₁ := W.map p₁
  by_cases hcnt : ∀ x, W₁.count x ≤ m - 1
  · rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff] at hA
    refine hA ⟨W₁, ?_, by simpa [W₁] using hWc, by rw [← map_multiset_sum, hWsum, map_zero]⟩
    rw [le_repeatElem_iff]
    refine ⟨fun x hx ↦ ?_, hcnt⟩
    rcases Multiset.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact (mem_appendProd.mp (hWle.1 v hv)).1
  · push Not at hcnt
    rcases hcnt with ⟨x, hxm⟩
    have hW₁_card : W₁.card = m := by simpa [W₁] using hWc
    have hW₁_rep : W₁ = Multiset.replicate m x := by
      have hm_le : m ≤ W₁.count x := by omega
      have hrep_le := Multiset.le_count_iff_replicate_le.mp hm_le
      exact (Multiset.eq_of_le_of_card_le hrep_le (by simp [hW₁_card])).symm
    have hall_p₁ : ∀ v ∈ W, p₁ v = x := by
      intro v hv
      have hmem : p₁ v ∈ W₁ := Multiset.mem_map_of_mem p₁ hv
      rw [hW₁_rep] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    let W₂ := W.map p₂
    rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff] at hB
    refine hB ⟨W₂, ?_, by simpa [W₂] using hWc, by rw [← map_multiset_sum, hWsum, map_zero]⟩
    rw [le_repeatElem_iff]
    refine ⟨fun y hy ↦ ?_, fun y ↦ ?_⟩
    · rcases Multiset.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact (mem_appendProd.mp (hWle.1 v hv)).2
    · have hcnt_eq : W₂.count y ≤ W.count (Fin.append x y) := by
        have hp₂_eq : ∀ v ∈ W, p₂ v = y → v = Fin.append x y := by
          intro v hv hvy
          have hv1 : p₁ v = x := hall_p₁ v hv
          ext k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simpa [p₁, Fin.append_left] using congrFun hv1 i
          · simpa [p₂, Fin.append_right] using congrFun hvy j
        have hp₂_app : p₂ (Fin.append x y) = y := by ext j; simp [p₂, Fin.append_right]
        clear hWle hWc hWsum hW₁_card hW₁_rep hxm
        induction W using Multiset.induction_on with
        | empty => simp [W₂]
        | cons v tl ih =>
          have htl := ih (fun w hw ↦ hall_p₁ w (Multiset.mem_cons_of_mem hw))
            (fun w hw hwy ↦ hp₂_eq w (Multiset.mem_cons_of_mem hw) hwy)
          simp only [W₂, Multiset.map_cons]
          by_cases hvy : p₂ v = y
          · have hv_eq : v = Fin.append x y := hp₂_eq v (Multiset.mem_cons_self v tl) hvy
            subst hv_eq
            rw [hp₂_app, Multiset.count_cons_self, Multiset.count_cons_self]
            omega
          · rw [Multiset.count_cons_of_ne (Ne.symm hvy)]
            exact htl.trans (Multiset.count_le_count_cons _ _ _)
      exact hcnt_eq.trans (hWle.2 (Fin.append x y))

/-- The binary cube `{0, 1}^r` inside `Fin r → ZMod m`. -/
def binaryBox (m r : ℕ) [NeZero m] : Finset (Fin r → ZMod m) :=
  Finset.univ.filter fun v ↦ ∀ i, v i = 0 ∨ v i = 1

theorem mem_binaryBox {m r : ℕ} [NeZero m] {v : Fin r → ZMod m} :
    v ∈ binaryBox m r ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  simp [binaryBox]

theorem card_binaryBox {m r : ℕ} [NeZero m] (hm : 2 ≤ m) : (binaryBox m r).card = 2 ^ r := by
  classical
  have h01 := zmod_zero_ne_one hm
  let e : (Fin r → Bool) ≃ {v : Fin r → ZMod m // v ∈ binaryBox m r} :=
    { toFun := fun f ↦ ⟨fun i ↦ if f i then 1 else 0,
        mem_binaryBox.mpr fun i ↦ by cases f i <;> simp⟩
      invFun := fun v i ↦ decide (v.1 i = 1)
      left_inv := fun f ↦ by
        ext i
        cases hfi : f i <;> simp [hfi, h01]
      right_inv := fun v ↦ by
        ext i
        rcases mem_binaryBox.mp v.2 i with h0 | h1
        · simp [h0, h01]
        · simp [h1] }
  have hcard : Fintype.card {v : Fin r → ZMod m // v ∈ binaryBox m r} =
      Fintype.card (Fin r → Bool) := Fintype.card_congr e.symm
  simpa [Fintype.card_coe] using hcard

theorem isMGood_binaryBox (m r : ℕ) [NeZero m] (hm : 1 ≤ m) : (binaryBox m r).IsMGood := by
  classical
  rw [isMGood_def, PaperLib.Multiset.hasZeroSumSubseq_iff]
  rintro ⟨W, hWle, hWc, hWsum⟩
  rw [le_repeatElem_iff] at hWle
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hWc]; omega))
    have h1 := hWle.2 w
    have h2 := Multiset.count_pos.mpr hw
    omega
  · obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hWc]; omega))
    have hall : ∀ w ∈ W, w = w₀ := by
      intro w hw
      ext i
      let evalHom : (Fin r → ZMod m) →+ ZMod m :=
        { toFun := fun v ↦ v i
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      let k₀ : ℕ := (W.map evalHom).count 0
      let k₁ : ℕ := (W.map evalHom).count 1
      have hmem : ∀ x ∈ W.map evalHom, x = 0 ∨ x = 1 := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact mem_binaryBox.mp (hWle.1 v hv) i
      have hmap_eq : W.map evalHom = Multiset.replicate k₀ 0 + Multiset.replicate k₁ 1 :=
        binary_multiset_eq_replicate hm2 (W.map evalHom) hmem
      have hk_sum : k₀ + k₁ = m := by
        have h1 := congrArg Multiset.card hmap_eq
        simpa [hWc] using h1.symm
      have hksum : (k₁ : ZMod m) = 0 := by
        have hs : (W.map evalHom).sum = 0 := by rw [← map_multiset_sum, hWsum, map_zero]
        rw [hmap_eq] at hs
        simpa using hs
      have hdvd : m ∣ k₁ := (ZMod.natCast_eq_zero_iff k₁ m).mp hksum
      have hmatch : ∀ c : ZMod m, (W.map evalHom = Multiset.replicate m c) → w i = w₀ i := by
        intro c hc
        have h1 : w i = c := Multiset.eq_of_mem_replicate (by
          rw [← hc]; exact Multiset.mem_map_of_mem evalHom hw)
        have h2 : w₀ i = c := Multiset.eq_of_mem_replicate (by
          rw [← hc]; exact Multiset.mem_map_of_mem evalHom hw₀)
        exact h1.trans h2.symm
      rcases eq_or_ne k₁ 0 with hk10 | hk1_ne
      · refine hmatch 0 ?_
        rw [hmap_eq, hk10, Multiset.replicate_zero, add_zero, show k₀ = m by omega]
      · have hk1_ge : m ≤ k₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hk1_ne) hdvd
        have hk0_eq : k₀ = 0 := by omega
        refine hmatch 1 ?_
        rw [hmap_eq, hk0_eq, Multiset.replicate_zero, zero_add, show k₁ = m by omega]
    have hW_rep : W = Multiset.replicate m w₀ := Multiset.eq_replicate.mpr ⟨hWc, hall⟩
    have hcnt := hWle.2 w₀
    rw [hW_rep, Multiset.count_replicate_self] at hcnt
    omega

/-- The binary pair `{0, 1}` in `Fin 1 → ZMod m` is `m`-good whenever `2 ≤ m`. -/
theorem isMGood_binaryPair_finOne {m : ℕ} (hm : 2 ≤ m) :
    ({fun _ ↦ (0 : ZMod m), fun _ ↦ (1 : ZMod m)} : Finset (Fin 1 → ZMod m)).IsMGood := by
  have hne : NeZero m := ⟨by omega⟩
  refine (isMGood_binaryBox m 1 (by omega)).subset fun v hv ↦ ?_
  rw [mem_binaryBox]
  intro i
  fin_cases i
  rcases mem_insert.mp hv with rfl | hv1
  · exact Or.inl rfl
  · rw [mem_singleton.mp hv1]; exact Or.inr rfl

theorem isShortMGood_binaryBox_erase_zero (m r : ℕ) [NeZero m] (hm : 1 ≤ m) :
    ((binaryBox m r).erase 0).IsShortMGood :=
  (isMGood_binaryBox m r hm).erase_zero_isShortMGood hm
    (mem_binaryBox.mpr fun _ ↦ Or.inl rfl)

end Finset

end DivisorAndProd

namespace Multiset

/-- If `T^(m - 1)` has no `m`-term zero-sum subsequence over `Fin r → ZMod m` (`2 ≤ m`), then
`T` has no repeated elements. -/
theorem nodup_of_not_hasZeroSumSubseq_bind {m r : ℕ} (hm : 2 ≤ m)
    {T : Multiset (Fin r → ZMod m)}
    (hno : ¬ PaperLib.Multiset.HasZeroSumSubseq m (T.bind fun t ↦ replicate (m - 1) t)) :
    T.Nodup := by
  classical
  by_contra hdup
  rw [nodup_iff_count_le_one] at hdup
  push Not at hdup
  rcases hdup with ⟨t, ht⟩
  have hrep2 : replicate 2 t ≤ T := le_count_iff_replicate_le.mp ht
  rcases le_iff_exists_add.mp hrep2 with ⟨T', rfl⟩
  have hbind_le : replicate (2 * (m - 1)) t ≤
      (replicate 2 t + T').bind fun x ↦ replicate (m - 1) x := by
    rw [add_bind, two_mul, replicate_add]
    refine le_trans ?_ le_self_add
    have h2 : replicate 2 t = t ::ₘ t ::ₘ 0 := by simp [replicate_succ]
    rw [h2, cons_bind, cons_bind, zero_bind, add_zero]
  have hm_le : replicate m t ≤ replicate (2 * (m - 1)) t :=
    (Multiset.replicate_le_replicate t).mpr (by omega)
  rw [PaperLib.Multiset.hasZeroSumSubseq_iff] at hno
  refine hno ⟨replicate m t, hm_le.trans hbind_le, card_replicate m t, ?_⟩
  ext i
  simp [sum_replicate]

end Multiset

namespace AddCommGroup

open PaperLib.AddCommGroup PaperLib.Multiset

section BasicLemmas

theorem goodSetMaxCard_mul_pred_add_one_le_egzConstant {m r : ℕ} [NeZero m] [NeZero r]
    (_hm : 2 ≤ m) :
    (m - 1) * goodSetMaxCard m r + 1 ≤ egzConstant (Fin r → ZMod m) := by
  obtain ⟨T, hT, hcard⟩ := exists_isMGood_card_eq_goodSetMaxCard m r
  suffices (m - 1) * goodSetMaxCard m r < egzConstant (Fin r → ZMod m) by omega
  rw [lt_egzConstant_iff, AddMonoid.exponent_pi_zmod]
  refine ⟨T.repeatElem (m - 1), ?_, ?_⟩
  · rw [Finset.card_repeatElem, hcard, mul_comm]
  · rwa [← Finset.isMGood_def]

theorem goodShortMaxCard_mul_pred_add_one_le_etaConstant {m r : ℕ} [NeZero m] [NeZero r]
    (_hm : 2 ≤ m) :
    (m - 1) * goodShortMaxCard m r + 1 ≤ etaConstant (Fin r → ZMod m) := by
  obtain ⟨T, hT, hcard⟩ := exists_isShortMGood_card_eq_goodShortMaxCard m r
  suffices (m - 1) * goodShortMaxCard m r < etaConstant (Fin r → ZMod m) by omega
  rw [lt_etaConstant_iff_short, AddMonoid.exponent_pi_zmod]
  refine ⟨T.repeatElem (m - 1), ?_, ?_⟩
  · rw [Finset.card_repeatElem, hcard, mul_comm]
  · rwa [← Finset.isShortMGood_def]

theorem HasPropertyD.egzConstant_sub_one_eq {m r : ℕ} [NeZero m] [NeZero r] (hm : 2 ≤ m)
    (hD : HasPropertyD (Fin r → ZMod m)) :
    egzConstant (Fin r → ZMod m) - 1 = (m - 1) * goodSetMaxCard m r := by
  have hlb := goodSetMaxCard_mul_pred_add_one_le_egzConstant (r := r) hm
  obtain ⟨S, hSc, hSno⟩ := exists_not_hasZeroSumSubseq_egzConstant_sub_one (Fin r → ZMod m)
  rw [hasPropertyD_def] at hD
  obtain ⟨T, rfl⟩ := hD S hSc hSno
  rw [AddMonoid.exponent_pi_zmod] at hSc hSno
  have hTm : T.IsMGood := by rwa [Finset.isMGood_def]
  have hTcard := hTm.le_goodSetMaxCard
  have hub : egzConstant (Fin r → ZMod m) - 1 ≤ (m - 1) * goodSetMaxCard m r := by
    rw [← hSc, Finset.card_repeatElem, mul_comm]
    exact Nat.mul_le_mul_left (m - 1) hTcard
  omega

theorem HasPropertyC.etaConstant_sub_one_eq {m r : ℕ} [NeZero m] [NeZero r] (hm : 2 ≤ m)
    (hC : HasPropertyC (Fin r → ZMod m)) :
    etaConstant (Fin r → ZMod m) - 1 = (m - 1) * goodShortMaxCard m r := by
  have hlb := goodShortMaxCard_mul_pred_add_one_le_etaConstant (r := r) hm
  obtain ⟨S, hSc, hSno⟩ := exists_not_hasShortZeroSumSubseq_etaConstant_sub_one (Fin r → ZMod m)
  rw [hasPropertyC_def] at hC
  obtain ⟨T, rfl⟩ := hC S hSc hSno
  rw [AddMonoid.exponent_pi_zmod] at hSc hSno
  have hTm : T.IsShortMGood := by rwa [Finset.isShortMGood_def]
  have hTcard := hTm.le_goodShortMaxCard
  have hub : etaConstant (Fin r → ZMod m) - 1 ≤ (m - 1) * goodShortMaxCard m r := by
    rw [← hSc, Finset.card_repeatElem, mul_comm]
    exact Nat.mul_le_mul_left (m - 1) hTcard
  omega

theorem goodSetMaxCard_sub_one_le_goodShortMaxCard (m r : ℕ) [NeZero m] :
    goodSetMaxCard m r - 1 ≤ goodShortMaxCard m r := by
  obtain ⟨T, hT, hcard⟩ := exists_isMGood_card_eq_goodSetMaxCard m r
  have hpos := goodSetMaxCard_pos m r
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T' := T.image (· - t)
  have hT'good : T'.IsMGood := by
    have himg : T' = T.image (· + (-t)) := by simp only [T', sub_eq_add_neg]
    rw [himg, Finset.isMGood_image_add_const_iff]
    exact hT
  have h0T' : (0 : Fin r → ZMod m) ∈ T' := Finset.mem_image.mpr ⟨t, ht, sub_self t⟩
  have hT'card : T'.card = T.card :=
    Finset.card_image_of_injective T (sub_left_injective (b := t))
  have hshort := hT'good.erase_zero_isShortMGood NeZero.one_le h0T'
  have herase_card : (T'.erase 0).card = goodSetMaxCard m r - 1 := by
    rw [Finset.card_erase_of_mem h0T', hT'card, hcard]
  rw [← herase_card]
  exact hshort.le_goodShortMaxCard

/-- Equivalence between Property D and exact critical length `(m - 1) * M_m(r) + 1` together with
uniqueness of `T^(m - 1)` form at that critical length. -/
theorem hasPropertyD_iff_egzConstant_eq_and {m r : ℕ} [NeZero m] [NeZero r] (hm : 2 ≤ m) :
    HasPropertyD (Fin r → ZMod m) ↔
      egzConstant (Fin r → ZMod m) = (m - 1) * goodSetMaxCard m r + 1 ∧
        ∀ S : Multiset (Fin r → ZMod m), S.card = (m - 1) * goodSetMaxCard m r →
          ¬ HasZeroSumSubseq m S → S.OfFormSetRep (m - 1) := by
  constructor
  · intro hD
    have hsub := hD.egzConstant_sub_one_eq hm
    have hpos := egzConstant_pos (Fin r → ZMod m)
    rw [hasPropertyD_def] at hD
    refine ⟨by omega, fun S hSc hSno ↦ ?_⟩
    simpa [AddMonoid.exponent_pi_zmod] using
      hD S (by omega) (by simpa [AddMonoid.exponent_pi_zmod] using hSno)
  · rintro ⟨hegz, hall⟩
    rw [hasPropertyD_def]
    intro S hSc hSno
    rw [AddMonoid.exponent_pi_zmod] at hSno ⊢
    exact hall S (by rw [hSc, hegz]; omega) hSno

/-- Equivalence between Property C and exact critical length `(m - 1) * N_m(r) + 1` together with
uniqueness of `T^(m - 1)` form at that critical length. -/
theorem hasPropertyC_iff_etaConstant_eq_and {m r : ℕ} [NeZero m] [NeZero r] (hm : 2 ≤ m) :
    HasPropertyC (Fin r → ZMod m) ↔
      etaConstant (Fin r → ZMod m) = (m - 1) * goodShortMaxCard m r + 1 ∧
        ∀ S : Multiset (Fin r → ZMod m), S.card = (m - 1) * goodShortMaxCard m r →
          ¬ S.HasShortZeroSumSubseq m → S.OfFormSetRep (m - 1) := by
  constructor
  · intro hC
    have hsub := hC.etaConstant_sub_one_eq hm
    have hpos := etaConstant_pos (Fin r → ZMod m)
    rw [hasPropertyC_def] at hC
    refine ⟨by omega, fun S hSc hSno ↦ ?_⟩
    simpa [AddMonoid.exponent_pi_zmod] using
      hC S (by omega) (by simpa [AddMonoid.exponent_pi_zmod] using hSno)
  · rintro ⟨heta, hall⟩
    rw [hasPropertyC_def]
    intro S hSc hSno
    rw [AddMonoid.exponent_pi_zmod] at hSno ⊢
    exact hall S (by rw [hSc, heta]; omega) hSno

/-- For even `m ≥ 2`, `goodSetMaxCard m r = 2 ^ r`. -/
theorem goodSetMaxCard_eq_two_pow_of_even {m r : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    goodSetMaxCard m r = 2 ^ r := by
  have hne : NeZero m := ⟨by omega⟩
  apply le_antisymm
  · exact (goodSetMaxCard_le_of_dvd (even_iff_two_dvd.mp heven) le_rfl).trans
      (goodSetMaxCard_le_pow 2 r)
  · rw [← Finset.card_binaryBox (r := r) hm]
    exact (Finset.isMGood_binaryBox m r (by omega)).le_goodSetMaxCard

/-- For even `m ≥ 2`, `goodShortMaxCard m r = 2 ^ r - 1`. -/
theorem goodShortMaxCard_eq_two_pow_sub_one_of_even {m r : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    goodShortMaxCard m r = 2 ^ r - 1 := by
  have hne : NeZero m := ⟨by omega⟩
  have h0mem : (0 : Fin r → ZMod m) ∈ Finset.binaryBox m r :=
    Finset.mem_binaryBox.mpr fun _ ↦ Or.inl rfl
  have hlb : 2 ^ r - 1 ≤ goodShortMaxCard m r := by
    rw [← Finset.card_binaryBox (m := m) (r := r) hm, ← Finset.card_erase_of_mem h0mem]
    exact (Finset.isShortMGood_binaryBox_erase_zero m r (by omega)).le_goodShortMaxCard
  have hub : goodShortMaxCard m r ≤ 2 ^ r - 1 := by
    have hdvd := goodShortMaxCard_le_of_dvd (r := r) (even_iff_two_dvd.mp heven) le_rfl
    obtain ⟨T, hT, hcard⟩ := exists_isShortMGood_card_eq_goodShortMaxCard 2 r
    rw [Finset.isShortMGood_def] at hT
    have h0_not : (0 : Fin r → ZMod 2) ∉ T := fun h0 ↦
      hT (Multiset.zero_mem_hasShortZeroSumSubseq (by omega)
        (Finset.mem_repeatElem.mpr ⟨by omega, h0⟩))
    have hsub : T ⊆ Finset.univ.erase (0 : Fin r → ZMod 2) :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0_not (h ▸ hx), Finset.mem_univ x⟩
    have hle : T.card ≤ 2 ^ r - 1 := by
      calc
        T.card ≤ (Finset.univ.erase (0 : Fin r → ZMod 2)).card := Finset.card_le_card hsub
        _ = 2 ^ r - 1 := by simp [Finset.card_erase_of_mem]
    omega
  omega

/-- Harborth's lower bound `2 ^ r * (n - 1) + 1 ≤ egzConstant (Fin r → ZMod n)` (`2 ≤ n`,
`1 ≤ r`). -/
theorem harborth_le_egzConstant {n r : ℕ} [NeZero n] [NeZero r] (hn : 2 ≤ n) :
    2 ^ r * (n - 1) + 1 ≤ egzConstant (Fin r → ZMod n) := by
  suffices 2 ^ r * (n - 1) < egzConstant (Fin r → ZMod n) by omega
  rw [lt_egzConstant_iff, AddMonoid.exponent_pi_zmod]
  refine ⟨(Finset.binaryBox n r).repeatElem (n - 1), ?_, ?_⟩
  · rw [Finset.card_repeatElem, Finset.card_binaryBox hn]
  · simpa [← Finset.isMGood_def] using Finset.isMGood_binaryBox n r (by omega)

/-- Harborth's lower bound `(2 ^ r - 1) * (n - 1) + 1 ≤ etaConstant (Fin r → ZMod n)` (`2 ≤ n`,
`1 ≤ r`). -/
theorem harborth_le_etaConstant {n r : ℕ} [NeZero n] [NeZero r] (hn : 2 ≤ n) :
    (2 ^ r - 1) * (n - 1) + 1 ≤ etaConstant (Fin r → ZMod n) := by
  suffices (2 ^ r - 1) * (n - 1) < etaConstant (Fin r → ZMod n) by omega
  rw [lt_etaConstant_iff_short, AddMonoid.exponent_pi_zmod]
  have h0mem : (0 : Fin r → ZMod n) ∈ Finset.binaryBox n r :=
    Finset.mem_binaryBox.mpr fun _ ↦ Or.inl rfl
  refine ⟨((Finset.binaryBox n r).erase 0).repeatElem (n - 1), ?_, ?_⟩
  · rw [Finset.card_repeatElem, Finset.card_erase_of_mem h0mem, Finset.card_binaryBox hn]
  · simpa [← Finset.isShortMGood_def] using Finset.isShortMGood_binaryBox_erase_zero n r (by omega)

theorem HasPropertyD.egzConstant_eq_harborth_of_even {m r : ℕ} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (heven : Even m) (hD : HasPropertyD (Fin r → ZMod m)) :
    egzConstant (Fin r → ZMod m) = 2 ^ r * (m - 1) + 1 := by
  have hsub := hD.egzConstant_sub_one_eq hm
  rw [goodSetMaxCard_eq_two_pow_of_even hm heven] at hsub
  have hpos := egzConstant_pos (Fin r → ZMod m)
  rw [mul_comm] at hsub
  omega

theorem HasPropertyC.etaConstant_eq_harborth_of_even {m r : ℕ} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (heven : Even m) (hC : HasPropertyC (Fin r → ZMod m)) :
    etaConstant (Fin r → ZMod m) = (2 ^ r - 1) * (m - 1) + 1 := by
  have hsub := hC.etaConstant_sub_one_eq hm
  rw [goodShortMaxCard_eq_two_pow_sub_one_of_even hm heven] at hsub
  have hpos := etaConstant_pos (Fin r → ZMod m)
  rw [mul_comm] at hsub
  omega

end BasicLemmas

end AddCommGroup
