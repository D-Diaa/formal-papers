module

public import PaperLib.RepresentationTheory.SymmetricGroup.PrincipalHooks
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.RepresentationTheory.Induction.Conjugate

import PaperLib.RepresentationTheory.Symmetric.Alternating
import Mathlib.Analysis.Complex.Norm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Alternating Character Difference and Clifford Pairing Machinery

Defines the alternating-group Clifford splitting pair `SymmetricGroup.cliffordPair` and character
difference `SymmetricGroup.altCharDiff` for self-conjugate partitions, proves conjugacy/sign
covariance, vanishing outside odd-distinct cycle types, inversion symmetry, orthogonality,
$L^2$-norm identity, and the simple `A_m`-dichotomy and pairing vanishings used for block
restriction.

## Main declarations

* `SymmetricGroup.blockPerm`, `SymmetricGroup.exists_perm_of_parts`,
  `SymmetricGroup.zPart_eq_prod_of_isOddDistinct`
* `SymmetricGroup.cliffordPair`, `SymmetricGroup.cliffordPair_spec`, `SymmetricGroup.altCharDiff`
* `SymmetricGroup.altCharDiff_eq_zero_of_notMem`, `SymmetricGroup.altCharDiff_conj`,
  `SymmetricGroup.norm_altCharDiff_eq_of_isConj`,
  `SymmetricGroup.altCharDiff_eq_zero_of_not_isOddDistinct`,
  `SymmetricGroup.star_altCharDiff`, `SymmetricGroup.altCharDiff_sq_eq_sign_mul_norm_sq`,
  `SymmetricGroup.sum_altCharDiff_mul_star`, `SymmetricGroup.sum_norm_sq_altCharDiff`
* `SymmetricGroup.finrank_hom_clifford_resSpecht`,
  `SymmetricGroup.pairing_clifford_diff_eq_zero_of_fix`,
  `SymmetricGroup.pairing_clifford_diff_eq_zero_of_ne`,
  `SymmetricGroup.simple_alternatingGroup_dichotomy`,
  `SymmetricGroup.spechtChar_finSumPerm_eq_sum`
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped BigOperators

/-! ### Part 3: Cycle-type centralizers, inversion sign, and alternating character difference -/

namespace SymmetricGroup

open TauCeti
open YoungDiagram (ofPartition)

section PermOddDistinct

private theorem exists_odd_commute_of_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hconj : IsConj σ τ)
    (hτ : ∃ w : Equiv.Perm (Fin n), Equiv.Perm.sign w = -1 ∧ w * τ * w⁻¹ = τ) :
    ∃ w : Equiv.Perm (Fin n), Equiv.Perm.sign w = -1 ∧ w * σ * w⁻¹ = σ := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hconj; obtain ⟨w, hsign, hw⟩ := hτ
  refine ⟨g⁻¹ * w * g, by simp [hsign], ?_⟩
  have h1 : w * (g * σ * g⁻¹) = g * σ * g⁻¹ * w := by
    calc w * (g * σ * g⁻¹) = w * (g * σ * g⁻¹) * w⁻¹ * w := by group
      _ = g * σ * g⁻¹ * w := by rw [hw]
  calc g⁻¹ * w * g * σ * (g⁻¹ * w * g)⁻¹ = g⁻¹ * (w * (g * σ * g⁻¹)) * w⁻¹ * g := by group
    _ = g⁻¹ * (g * σ * g⁻¹ * w) * w⁻¹ * g := by rw [h1]
    _ = σ := by group

/-- Block-sum permutation on `Fin n` constructed along `m + b = n`. -/
def blockPerm {m b n : ℕ} (h : m + b = n) (σ₀ : Equiv.Perm (Fin m))
    (τ₀ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin n) :=
  (finCongr h).permCongrHom (Equiv.Perm.finSumPerm σ₀ τ₀)

/-- Definitional unfolding of `SymmetricGroup.blockPerm`. -/
theorem blockPerm_def {m b n : ℕ} (h : m + b = n) (σ₀ : Equiv.Perm (Fin m))
    (τ₀ : Equiv.Perm (Fin b)) :
    blockPerm h σ₀ τ₀ = (finCongr h).permCongrHom (Equiv.Perm.finSumPerm σ₀ τ₀) := by
  rfl

/-- `blockPerm` sends `(1, 1)` to `1`. -/
@[simp]
theorem blockPerm_one {m b n : ℕ} (h : m + b = n) :
    blockPerm h (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin b)) = 1 := by
  rw [blockPerm, Equiv.Perm.finSumPerm_one, map_one]

/-- Cycle-type parts of `SymmetricGroup.blockPerm`. -/
@[simp]
theorem parts_partition_blockPerm {m b n : ℕ} (h : m + b = n) (σ₀ : Equiv.Perm (Fin m))
    (τ₀ : Equiv.Perm (Fin b)) :
    (blockPerm h σ₀ τ₀).partition.parts = σ₀.partition.parts + τ₀.partition.parts := by
  rw [blockPerm, Equiv.permCongrHom_coe, Equiv.Perm.parts_partition_permCongr,
    Equiv.Perm.parts_partition_finSumPerm]

/-- Sign of `SymmetricGroup.blockPerm`. -/
@[simp]
theorem sign_blockPerm {m b n : ℕ} (h : m + b = n) (σ₀ : Equiv.Perm (Fin m))
    (τ₀ : Equiv.Perm (Fin b)) :
    Equiv.Perm.sign (blockPerm h σ₀ τ₀) = Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ₀ := by
  rw [blockPerm, Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_finSumPerm]

theorem blockPerm_conj {m b n : ℕ} (h : m + b = n) (w₁ σ₀ : Equiv.Perm (Fin m))
    (w₂ τ₀ : Equiv.Perm (Fin b)) :
    blockPerm h w₁ w₂ * blockPerm h σ₀ τ₀ * (blockPerm h w₁ w₂)⁻¹ =
      blockPerm h (w₁ * σ₀ * w₁⁻¹) (w₂ * τ₀ * w₂⁻¹) := by
  simp only [blockPerm, ← map_inv, ← map_mul, Equiv.Perm.finSumPerm_inv, Equiv.Perm.finSumPerm_mul]

private def swapBlocks (k : ℕ) : Equiv.Perm (Fin (k + k)) :=
  finSumFinEquiv.permCongrHom (Equiv.sumComm (Fin k) (Fin k))

private theorem swapBlocks_conj_finSumPerm {k : ℕ} (σ₀ : Equiv.Perm (Fin k)) :
    swapBlocks k * Equiv.Perm.finSumPerm σ₀ σ₀ * (swapBlocks k)⁻¹ =
      Equiv.Perm.finSumPerm σ₀ σ₀ := by
  have h1 : Equiv.Perm.finSumPerm σ₀ σ₀ =
      finSumFinEquiv.permCongrHom (Equiv.Perm.sumCongr σ₀ σ₀) := by
    ext x; rw [Equiv.Perm.finSumPerm_apply, Equiv.permCongrHom_coe, Equiv.permCongr_apply]; rfl
  rw [swapBlocks, h1, ← map_inv, ← map_mul, ← map_mul]
  congr 1; ext x; cases x <;> rfl

private theorem sign_swapBlocks (k : ℕ) : Equiv.Perm.sign (swapBlocks k) = (-1 : ℤˣ) ^ k := by
  rw [swapBlocks, Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr]
  have hprod : (Equiv.sumComm (Fin k) (Fin k) : Equiv.Perm (Fin k ⊕ Fin k)) =
      ((List.finRange k).map fun i ↦ Equiv.swap (Sum.inl i : Fin k ⊕ Fin k) (Sum.inr i)).prod := by
    have heval : ∀ (l : List (Fin k)), l.Nodup → ∀ (x : Fin k ⊕ Fin k),
        ((l.map fun i ↦ Equiv.swap (Sum.inl i : Fin k ⊕ Fin k) (Sum.inr i)).prod) x =
          match x with
          | Sum.inl i => if i ∈ l then Sum.inr i else Sum.inl i
          | Sum.inr i => if i ∈ l then Sum.inl i else Sum.inr i := by
      intro l hl
      induction l with
      | nil => intro x; cases x <;> simp
      | cons a t ih =>
        obtain ⟨hat, htn⟩ := List.nodup_cons.mp hl
        intro x
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htn x]
        cases x with
        | inl i =>
          by_cases hi : i ∈ t
          · have hai : i ≠ a := fun h ↦ hat (h ▸ hi)
            simp [hi, hai, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hai : i = a
            · subst hai; simp [hi]
            · simp [hi, hai, Equiv.swap_apply_of_ne_of_ne]
        | inr i =>
          by_cases hi : i ∈ t
          · have hai : i ≠ a := fun h ↦ hat (h ▸ hi)
            simp [hi, hai, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hai : i = a
            · subst hai; simp [hi]
            · simp [hi, hai, Equiv.swap_apply_of_ne_of_ne]
    ext x; rw [heval _ (List.nodup_finRange k) x]; cases x <;> simp
  rw [hprod, map_list_prod, List.map_map]
  have hmap : ((List.finRange k).map (Equiv.Perm.sign ∘
      fun i : Fin k ↦ Equiv.swap (Sum.inl i : Fin k ⊕ Fin k) (Sum.inr i))) =
      List.replicate k (-1 : ℤˣ) := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun u hu ↦ ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    exact Equiv.Perm.sign_swap (by simp)
  rw [hmap, List.prod_replicate]

/-- Existence of a permutation with prescribed positive part multiset summing to `m`. -/
theorem exists_perm_of_parts {m : ℕ} (p : Multiset ℕ) (hp : ∀ x ∈ p, 0 < x)
    (hsum : p.sum = m) : ∃ τ : Equiv.Perm (Fin m), τ.partition.parts = p := by
  let P : m.Partition := ⟨p, fun {_} hx ↦ hp _ hx, hsum⟩
  obtain ⟨τ, hτ⟩ := exists_perm_partition_eq
    (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m).symm) P)
  exact ⟨τ, by rw [hτ, parts_equivCast (Fintype.card_fin m).symm P]⟩

private theorem exists_odd_commute_of_not_isOddDistinct {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hnot : ¬ σ.partition.IsOddDistinct) :
    ∃ w : Equiv.Perm (Fin n), Equiv.Perm.sign w = -1 ∧ w * σ * w⁻¹ = σ := by
  classical
  have hconj : ∀ {τ : Equiv.Perm (Fin n)}, τ.partition.parts = σ.partition.parts → IsConj σ τ :=
    fun h ↦ Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext h.symm)
  rw [Nat.Partition.isOddDistinct_iff, not_and_or] at hnot
  rcases hnot with heven | hdup
  · push Not at heven; obtain ⟨k, hk_mem, hk_even⟩ := heven
    have hk_pos : 0 < k := σ.partition.parts_pos hk_mem
    have hk_le : k ≤ n := by
      have := Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) k hk_mem
      rwa [σ.partition.parts_sum, Fintype.card_fin] at this
    let rest := σ.partition.parts.erase k
    have hcons : k ::ₘ rest = σ.partition.parts := Multiset.cons_erase hk_mem
    have hrest_sum : rest.sum = n - k := by
      have hs := congrArg Multiset.sum hcons
      rw [Multiset.sum_cons, σ.partition.parts_sum, Fintype.card_fin] at hs; omega
    obtain ⟨τ_rest, hτ_rest⟩ := exists_perm_of_parts rest
      (fun x hx ↦ σ.partition.parts_pos (Multiset.mem_of_mem_erase hx)) hrest_sum
    have hkb : k + (n - k) = n := Nat.add_sub_of_le hk_le
    let τ : Equiv.Perm (Fin n) := blockPerm hkb (finRotate k) τ_rest
    have hparts : τ.partition.parts = σ.partition.parts := by
      rw [parts_partition_blockPerm, parts_partition_finRotate hk_pos.ne', hτ_rest,
        Multiset.singleton_add, hcons]
    refine exists_odd_commute_of_isConj (hconj hparts) ⟨blockPerm hkb (finRotate k) 1, ?_, ?_⟩
    · rw [sign_blockPerm, map_one, mul_one, sign_finRotate]
      obtain ⟨r, hr⟩ := hk_even
      have hodd_pred : Odd (k - 1) := ⟨r - 1, by omega⟩
      exact hodd_pred.neg_one_pow
    · rw [blockPerm_conj]; simp [τ]
  · rw [Multiset.nodup_iff_count_le_one] at hdup; push Not at hdup
    obtain ⟨k, hk_gt⟩ := hdup
    have hk_mem : k ∈ σ.partition.parts := Multiset.count_pos.mp (by omega)
    have hk_pos : 0 < k := σ.partition.parts_pos hk_mem
    let rest1 := σ.partition.parts.erase k
    have hcons1 : k ::ₘ rest1 = σ.partition.parts := Multiset.cons_erase hk_mem
    have hk_mem2 : k ∈ rest1 := by rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    let rest2 := rest1.erase k
    have hcons2 : k ::ₘ rest2 = rest1 := Multiset.cons_erase hk_mem2
    have hsum_all : k + k + rest2.sum = n := by
      have hs := congrArg Multiset.sum (hcons2 ▸ hcons1)
      simp only [Multiset.sum_cons, σ.partition.parts_sum, Fintype.card_fin] at hs; omega
    obtain ⟨τ_rest, hτ_rest⟩ := exists_perm_of_parts rest2
      (fun x hx ↦ σ.partition.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
      (by omega : rest2.sum = n - (k + k))
    have h2kb : (k + k) + (n - (k + k)) = n := by omega
    let τ : Equiv.Perm (Fin n) :=
      blockPerm h2kb (Equiv.Perm.finSumPerm (finRotate k) (finRotate k)) τ_rest
    have hparts : τ.partition.parts = σ.partition.parts := by
      rw [parts_partition_blockPerm, Equiv.Perm.parts_partition_finSumPerm,
        parts_partition_finRotate hk_pos.ne', hτ_rest, Multiset.singleton_add,
        Multiset.cons_add, Multiset.singleton_add, hcons2, hcons1]
    by_cases hk_odd : Odd k
    · refine exists_odd_commute_of_isConj (hconj hparts) ⟨blockPerm h2kb (swapBlocks k) 1, ?_, ?_⟩
      · rw [sign_blockPerm, map_one, mul_one, sign_swapBlocks]; exact hk_odd.neg_one_pow
      · rw [blockPerm_conj, swapBlocks_conj_finSumPerm]; simp [τ]
    · refine exists_odd_commute_of_isConj (hconj hparts)
        ⟨blockPerm h2kb (Equiv.Perm.finSumPerm (finRotate k) 1) 1, ?_, ?_⟩
      · rw [sign_blockPerm, Equiv.Perm.sign_finSumPerm, map_one, map_one, mul_one, mul_one,
          sign_finRotate]
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hk_odd
        have hodd_pred : Odd (k - 1) := ⟨r - 1, by omega⟩
        exact hodd_pred.neg_one_pow
      · rw [blockPerm_conj]
        simp only [Equiv.Perm.finSumPerm_inv, Equiv.Perm.finSumPerm_mul, inv_one, mul_one, one_mul,
          mul_inv_cancel_right]
        rfl

private theorem revPerm_conj_finRotate (k : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin k)) * finRotate k * Fin.revPerm⁻¹ = (finRotate k)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · have : NeZero k := ⟨hk.ne'⟩
    have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin k))⁻¹ = Fin.revPerm := by
      ext i; simp [Fin.revPerm]
    rw [hrev_inv, eq_inv_iff_mul_eq_one]
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have hrev (x : Fin k) : (Fin.revPerm x).val = k - 1 - x.val := by
      change x.rev.val = k - 1 - x.val; rw [Fin.val_rev]; omega
    have hrot (x : Fin k) : (finRotate k x).val = (x.val + 1) % k := by
      rw [finRotate_apply]; simp [Fin.val_add]
    rw [hrev, hrot, hrev, hrot]
    have hi := i.isLt
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hlast | hlt
    · have hi' : i.val = k - 1 := by omega
      rw [hi', Nat.sub_add_cancel hk, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel hk,
        Nat.mod_self, Nat.sub_zero]
    · have h1 : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (k - 1 - (i.val + 1) + 1) % k = k - 1 - i.val := by
        rw [show k - 1 - (i.val + 1) + 1 = k - 1 - i.val by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega

private theorem exists_conj_inv_of_all_odd {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hodd : ∀ k ∈ σ.partition.parts, Odd k) :
    ∃ w : Equiv.Perm (Fin n),
      Equiv.Perm.sign w = (-1 : ℤˣ) ^ ((n - σ.partition.parts.card) / 2) ∧
        w * σ * w⁻¹ = σ⁻¹ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp, Subsingleton.elim _ _⟩
    · have hnonempty : σ.partition.parts ≠ 0 := fun h0 ↦ by
        have hs := σ.partition.parts_sum; rw [h0, Multiset.sum_zero, Fintype.card_fin] at hs; omega
      obtain ⟨k, hk_mem⟩ := Multiset.exists_mem_of_ne_zero hnonempty
      have hk_odd := hodd k hk_mem; have hk_pos := σ.partition.parts_pos hk_mem
      have hk_le : k ≤ n := by
        have := Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) k hk_mem
        rwa [σ.partition.parts_sum, Fintype.card_fin] at this
      let rest := σ.partition.parts.erase k
      have hcons : k ::ₘ rest = σ.partition.parts := Multiset.cons_erase hk_mem
      have hrest_sum : rest.sum = n - k := by
        have hs := congrArg Multiset.sum hcons
        rw [Multiset.sum_cons, σ.partition.parts_sum, Fintype.card_fin] at hs; omega
      obtain ⟨τ_rest, hτ_rest_parts⟩ := exists_perm_of_parts rest
        (fun x hx ↦ σ.partition.parts_pos (Multiset.mem_of_mem_erase hx)) hrest_sum
      have hrest_odd : ∀ x ∈ τ_rest.partition.parts, Odd x := fun x hx ↦
        hodd x (Multiset.mem_of_mem_erase (hτ_rest_parts ▸ hx))
      obtain ⟨w_rest, hw_rest_sign, hw_rest_conj⟩ := ih (n - k) (by omega) τ_rest hrest_odd
      have hkb : k + (n - k) = n := Nat.add_sub_of_le hk_le
      let τ : Equiv.Perm (Fin n) := blockPerm hkb (finRotate k) τ_rest
      have hparts : τ.partition.parts = σ.partition.parts := by
        rw [parts_partition_blockPerm, parts_partition_finRotate hk_pos.ne', hτ_rest_parts,
          Multiset.singleton_add, hcons]
      obtain ⟨g, hg⟩ := isConj_iff.mp
        (Equiv.Perm.partition_eq_of_isConj.mpr (Nat.Partition.ext hparts.symm))
      let w_τ : Equiv.Perm (Fin n) := blockPerm hkb Fin.revPerm w_rest
      have hw_τ_conj : w_τ * τ * w_τ⁻¹ = τ⁻¹ := by
        rw [blockPerm_conj, revPerm_conj_finRotate, hw_rest_conj]
        simp only [τ, blockPerm, ← map_inv, Equiv.Perm.finSumPerm_inv]
      have hw_τ_sign : Equiv.Perm.sign w_τ = (-1 : ℤˣ) ^ ((n - σ.partition.parts.card) / 2) := by
        rw [sign_blockPerm, Fin.sign_revPerm, hw_rest_sign, ← pow_add]
        have hcard_eq : σ.partition.parts.card = τ_rest.partition.parts.card + 1 := by
          rw [← hcons, Multiset.card_cons, hτ_rest_parts]
        have hchoose_par : (k.choose 2) % 2 = ((k - 1) / 2) % 2 := by
          obtain ⟨m, rfl⟩ := hk_odd
          have hc : (2 * m + 1).choose 2 = m * (2 * m + 1) := by
            rw [Nat.choose_two_right, show (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1)) by
              rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ (by decide)]
          rw [hc, show (2 * m + 1 - 1) / 2 = m by omega,
            show m * (2 * m + 1) = 2 * (m * m) + m by ring, Nat.mul_add_mod]
        have hall : ∀ s : Multiset ℕ, (∀ x ∈ s, Odd x) →
            s.card ≤ s.sum ∧ Even (s.sum - s.card) := fun s ↦ by
          induction s using Multiset.induction_on with
          | empty => intro _; exact ⟨le_rfl, Even.zero⟩
          | @cons a s ihs =>
            intro hs
            obtain ⟨r, rfl⟩ := hs a (Multiset.mem_cons_self _ _)
            obtain ⟨h1, t, ht⟩ := ihs fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
            rw [Multiset.sum_cons, Multiset.card_cons]; exact ⟨by omega, ⟨r + t, by omega⟩⟩
        have hsum_rest : τ_rest.partition.parts.sum = n - k := by
          rw [τ_rest.partition.parts_sum, Fintype.card_fin]
        obtain ⟨hcard_le, t, ht⟩ := hall τ_rest.partition.parts hrest_odd
        rw [hsum_rest] at hcard_le ht
        have hdiv : (n - σ.partition.parts.card) / 2 =
            (k - 1) / 2 + (n - k - τ_rest.partition.parts.card) / 2 := by
          obtain ⟨m, rfl⟩ := hk_odd; rw [hcard_eq]; omega
        rw [hdiv]
        have hpow_mod (a b : ℕ) (h : a % 2 = b % 2) : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
          rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, h]
          simp
        exact hpow_mod _ _ (by omega)
      refine ⟨g⁻¹ * w_τ * g, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign g)⁻¹, mul_assoc,
          inv_mul_cancel, mul_one, hw_τ_sign]
      · have h2 : g * σ⁻¹ * g⁻¹ = τ⁻¹ := by rw [← hg]; group
        calc g⁻¹ * w_τ * g * σ * (g⁻¹ * w_τ * g)⁻¹
            = g⁻¹ * (w_τ * (g * σ * g⁻¹) * w_τ⁻¹) * g := by group
          _ = g⁻¹ * τ⁻¹ * g := by rw [hg, hw_τ_conj]
          _ = σ⁻¹ := by rw [← h2]; group

/-- Centralizer order `zPart ρ` of an odd-distinct partition equals the product of its parts. -/
theorem zPart_eq_prod_of_isOddDistinct {n : ℕ} {ρ : n.Partition} (hρ : ρ.IsOddDistinct) :
    zPart ρ = ρ.parts.prod := by
  rw [zPart_def]
  have hcnt : ∀ i ∈ ρ.parts.toFinset, partMultiplicity ρ i = 1 := fun i hi ↦ by
    rw [partMultiplicity_eq_count]
    have hle := Multiset.nodup_iff_count_le_one.mp (Nat.Partition.isOddDistinct_iff.mp hρ).2 i
    have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi); omega
  calc ∏ i ∈ ρ.parts.toFinset, i ^ partMultiplicity ρ i * (partMultiplicity ρ i).factorial
      = ∏ i ∈ ρ.parts.toFinset, i :=
        Finset.prod_congr rfl fun i hi ↦ by rw [hcnt i hi]; simp
    _ = ρ.parts.prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr (Nat.Partition.isOddDistinct_iff.mp hρ).2,
          Multiset.map_id']

end PermOddDistinct

/-! ### Part 4: Alternating character difference `altCharDiff` -/

section AltCharDiff

/-- Canonical pair of non-isomorphic simple `A_n`-summands in the Clifford splitting of a
self-conjugate Specht module. -/
noncomputable def cliffordPair {n : ℕ} (hn : 2 ≤ n) {lam : n.Partition}
    (hlam : lam.conjugate = lam) :
    FDRep ℂ (alternatingGroup (Fin n)) × FDRep ℂ (alternatingGroup (Fin n)) :=
  let h := exists_clifford_splitting_resAlternating_spechtModuleℂ hn hlam
  (h.choose, h.choose_spec.choose)

/-- Specification of `SymmetricGroup.cliffordPair`. -/
theorem cliffordPair_spec {n : ℕ} (hn : 2 ≤ n) {lam : n.Partition}
    (hlam : lam.conjugate = lam) :
    let p := cliffordPair hn hlam
    Simple p.1 ∧ Simple p.2 ∧
      Nonempty ((alternatingGroup (Fin n)).resFDRep (spechtModuleℂ lam) ≅ p.1 ⊞ p.2) ∧
      IsEmpty (p.1 ≅ p.2) ∧
      (∀ s : Equiv.Perm (Fin n), s ∉ alternatingGroup (Fin n) →
        Nonempty (conjNormalFDRep s p.1 ≅ p.2)) ∧
      2 * finrank ℂ p.1 = finrank ℚ (spechtModule (R := ℚ) lam) ∧
      2 * finrank ℂ p.2 = finrank ℚ (spechtModule (R := ℚ) lam) :=
  (exists_clifford_splitting_resAlternating_spechtModuleℂ hn hlam).choose_spec.choose_spec

/-- The **alternating character difference** $d_\lambda : S_n \to \mathbb{C}$ of a self-conjugate
partition $\lambda \vdash n$ ($n \ge 2$): equals $\chi_{W_+}(g) - \chi_{W_-}(g)$ for $g \in A_n$
(where $\mathrm{Res}^{S_n}_{A_n} S_{\mathbb{C}}^\lambda \cong W_+ \oplus W_-$ is the Clifford
splitting) and $0$ for $g \notin A_n$. -/
noncomputable def altCharDiff {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) (g : Equiv.Perm (Fin n)) : ℂ := by
  classical
  exact if hg : g ∈ alternatingGroup (Fin n) then
    (cliffordPair hn hlam).1.character ⟨g, hg⟩ - (cliffordPair hn hlam).2.character ⟨g, hg⟩
  else 0

/-- Evaluation of `altCharDiff` on even permutations `g ∈ A_n`. -/
theorem altCharDiff_apply_mem {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)} (hg : g ∈ alternatingGroup (Fin n)) :
    altCharDiff hn lam hlam g =
      (cliffordPair hn hlam).1.character ⟨g, hg⟩ - (cliffordPair hn hlam).2.character ⟨g, hg⟩ := by
  classical
  change (if hg' : g ∈ alternatingGroup (Fin n) then _ else 0) = _
  rw [dite_eq_left hg]

/-- `altCharDiff` vanishes on odd permutations. -/
@[simp]
theorem altCharDiff_eq_zero_of_notMem {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)} (hg : g ∉ alternatingGroup (Fin n)) :
    altCharDiff hn lam hlam g = 0 := by
  classical
  change (if hg' : g ∈ alternatingGroup (Fin n) then _ else 0) = 0
  rw [dite_eq_right hg]

/-- `altCharDiff` transforms by the sign character under $S_n$-conjugation:
$d_\lambda(w g w^{-1}) = \mathrm{sgn}(w)\, d_\lambda(g)$. -/
theorem altCharDiff_conj {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) (w g : Equiv.Perm (Fin n)) :
    altCharDiff hn lam hlam (w * g * w⁻¹) =
      (Equiv.Perm.sign w : ℂ) * altCharDiff hn lam hlam g := by
  have hspec := cliffordPair_spec hn hlam
  set W₁ := (cliffordPair hn hlam).1; set W₂ := (cliffordPair hn hlam).2
  by_cases hg : g ∈ alternatingGroup (Fin n)
  · have hwg : w * g * w⁻¹ ∈ alternatingGroup (Fin n) :=
      (inferInstance : (alternatingGroup (Fin n)).Normal).conj_mem g hg w
    rw [altCharDiff_apply_mem hn lam hlam hwg, altCharDiff_apply_mem hn lam hlam hg]
    by_cases hw : w ∈ alternatingGroup (Fin n)
    · have hsign : (Equiv.Perm.sign w : ℂ) = 1 := by
        rw [Equiv.Perm.mem_alternatingGroup.mp hw]; simp
      rw [hsign, one_mul]
      have hconj_eq : (⟨w * g * w⁻¹, hwg⟩ : alternatingGroup (Fin n)) =
          ⟨w, hw⟩ * ⟨g, hg⟩ * ⟨w, hw⟩⁻¹ := Subtype.ext (by simp)
      rw [hconj_eq, W₁.char_conj, W₂.char_conj]
    · have hsign_u : Equiv.Perm.sign w = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign w)).resolve_left
          fun h ↦ hw (Equiv.Perm.mem_alternatingGroup.mpr h)
      have hsign : (Equiv.Perm.sign w : ℂ) = -1 := by rw [hsign_u]; simp
      rw [hsign, neg_one_mul]
      have hw_inv : w⁻¹ ∉ alternatingGroup (Fin n) := fun h ↦ hw (by simpa using inv_mem h)
      obtain ⟨e₁₂⟩ := hspec.2.2.2.2.1 w⁻¹ hw_inv
      have h12 (x : alternatingGroup (Fin n)) :
          W₁.character (MulAut.conjNormal w x) = W₂.character x := by
        have hch := congrFun (FDRep.char_iso e₁₂) x
        have hstep : (conjNormalFDRep w⁻¹ W₁).character x =
            W₁.character (MulAut.conjNormal w x) := by
          change W₁.character (MulAut.conjNormal (w⁻¹)⁻¹ x) = _; rw [inv_inv]
        rw [← hstep, hch]
      have h21 (x : alternatingGroup (Fin n)) :
          W₂.character (MulAut.conjNormal w x) = W₁.character x := by
        rw [← h12 (MulAut.conjNormal w x), ← MulAut.mul_apply, ← map_mul]
        have hww : w * w ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hsign_u]; decide
        have hinner : MulAut.conjNormal (w * w) x = ⟨w * w, hww⟩ * x * ⟨w * w, hww⟩⁻¹ :=
          Subtype.ext (by simp [mul_assoc])
        rw [hinner, W₁.char_conj]
      have harg : (⟨w * g * w⁻¹, hwg⟩ : alternatingGroup (Fin n)) =
          MulAut.conjNormal w ⟨g, hg⟩ := Subtype.ext (by simp)
      rw [harg, h12, h21]; ring
  · have hwg : w * g * w⁻¹ ∉ alternatingGroup (Fin n) := fun h ↦ hg <| by
      simpa [mul_assoc] using (inferInstance : (alternatingGroup (Fin n)).Normal).conj_mem _ h w⁻¹
    rw [altCharDiff_eq_zero_of_notMem hn lam hlam hwg,
      altCharDiff_eq_zero_of_notMem hn lam hlam hg, mul_zero]

/-- `‖altCharDiff hn lam hlam g‖` depends only on the $S_n$-conjugacy class (cycle type) of `g`. -/
theorem norm_altCharDiff_eq_of_isConj {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g₁ g₂ : Equiv.Perm (Fin n)} (h : IsConj g₁ g₂) :
    ‖altCharDiff hn lam hlam g₁‖ = ‖altCharDiff hn lam hlam g₂‖ := by
  obtain ⟨w, rfl⟩ := isConj_iff.mp h; rw [altCharDiff_conj, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with hs | hs <;> simp [hs]

/-- `altCharDiff` vanishes on every permutation whose cycle type is not odd-distinct. -/
theorem altCharDiff_eq_zero_of_not_isOddDistinct {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)} (hnot : ¬ g.partition.IsOddDistinct) :
    altCharDiff hn lam hlam g = 0 := by
  obtain ⟨w, hsign, hw⟩ := exists_odd_commute_of_not_isOddDistinct g hnot
  have hconj := altCharDiff_conj hn lam hlam w g
  rw [hw, hsign] at hconj
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hconj
  have h2 : (2 : ℂ) * altCharDiff hn lam hlam g = 0 := by linear_combination hconj
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Inversion conjugation of `altCharDiff`**: `star (d_lam g) = d_lam g⁻¹`. -/
theorem star_altCharDiff {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) (g : Equiv.Perm (Fin n)) :
    star (altCharDiff hn lam hlam g) = altCharDiff hn lam hlam g⁻¹ := by
  by_cases hg : g ∈ alternatingGroup (Fin n)
  · have hginv : g⁻¹ ∈ alternatingGroup (Fin n) := inv_mem hg
    rw [altCharDiff_apply_mem hn lam hlam hg, altCharDiff_apply_mem hn lam hlam hginv]
    simp only [star_sub, Complex.star_def, FDRep.conj_char]; rfl
  · have hginv : g⁻¹ ∉ alternatingGroup (Fin n) := fun h ↦ hg (by simpa using inv_mem h)
    rw [altCharDiff_eq_zero_of_notMem hn lam hlam hg,
      altCharDiff_eq_zero_of_notMem hn lam hlam hginv, star_zero]

private theorem ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Square-to-norm relation**: for every `g` of odd-distinct cycle type `ρ`,
`d_lam(g)^2 = (-1) ^ ((n - ρ.parts.card) / 2) * (‖d_lam g‖^2 : ℂ)`. -/
theorem altCharDiff_sq_eq_sign_mul_norm_sq {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) {g : Equiv.Perm (Fin n)} (hodd : g.partition.IsOddDistinct) :
    (altCharDiff hn lam hlam g) ^ 2 =
      ((-1 : ℤ) ^ ((n - g.partition.parts.card) / 2) : ℂ) *
        ((‖altCharDiff hn lam hlam g‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨w, hsign, hw⟩ := exists_conj_inv_of_all_odd g (Nat.Partition.isOddDistinct_iff.mp hodd).1
  have h1 : altCharDiff hn lam hlam g⁻¹ =
      ((-1 : ℤ) ^ ((n - g.partition.parts.card) / 2) : ℂ) * altCharDiff hn lam hlam g := by
    rw [← hw, altCharDiff_conj, hsign]; simp
  rw [ofReal_norm_sq_eq_mul_star, star_altCharDiff, h1]
  have hsq : (((-1 : ℤ) ^ ((n - g.partition.parts.card) / 2) : ℂ) *
      ((-1 : ℤ) ^ ((n - g.partition.parts.card) / 2) : ℂ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination -(altCharDiff hn lam hlam g) ^ 2 * hsq

/-- **Orthogonality of alternating character differences**: for self-conjugate `lam, μ ⊢ n`
(`2 ≤ n`), `∑ g : S_n, d_lam g * star (d_μ g) = if lam = μ then n! else 0`. -/
theorem sum_altCharDiff_mul_star {n : ℕ} (hn : 2 ≤ n) {lam μ : n.Partition}
    (hlam : lam.conjugate = lam) (hμ : μ.conjugate = μ) :
    ∑ g : Equiv.Perm (Fin n),
        altCharDiff hn lam hlam g * star (altCharDiff hn μ hμ g) =
      if lam = μ then (n.factorial : ℂ) else 0 := by
  classical
  let N := alternatingGroup (Fin n)
  let _ : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set W₁ := (cliffordPair hn hlam).1; set W₂ := (cliffordPair hn hlam).2
  set U₁ := (cliffordPair hn hμ).1; set U₂ := (cliffordPair hn hμ).2
  have hspec_l := cliffordPair_spec hn hlam; have hspec_m := cliffordPair_spec hn hμ
  have : Simple W₁ := hspec_l.1; have : Simple W₂ := hspec_l.2.1
  have : Simple U₁ := hspec_m.1; have : Simple U₂ := hspec_m.2.1
  have hsum_N :
      ∑ g : Equiv.Perm (Fin n), altCharDiff hn lam hlam g * star (altCharDiff hn μ hμ g) =
      (Nat.card N : ℂ) *
        ClassFunction.characterPairing (ClassFunction.ofFDRep W₁ - ClassFunction.ofFDRep W₂)
          (ClassFunction.ofFDRep U₁ - ClassFunction.ofFDRep U₂) := by
    rw [ClassFunction.characterPairing_apply, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    calc _ = ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) ↦ g ∈ N),
              altCharDiff hn lam hlam g * star (altCharDiff hn μ hμ g) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_).symm
            have hgn : g ∉ N := fun hm ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            rw [altCharDiff_eq_zero_of_notMem hn lam hlam hgn, zero_mul]
      _ = ∑ x : N, altCharDiff hn lam hlam x.1 * star (altCharDiff hn μ hμ x.1) :=
          Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩) (fun _ _ ↦ rfl)
      _ = _ := Finset.sum_congr rfl fun x _ ↦ by
          rw [altCharDiff_apply_mem hn lam hlam x.2, star_altCharDiff,
            altCharDiff_apply_mem hn μ hμ (inv_mem x.2)]
          simp only [Submodule.coe_sub, Pi.sub_apply, ClassFunction.ofFDRep_apply]
          rfl
  rw [hsum_N]
  have hcard_N : (2 : ℂ) * (Nat.card N : ℂ) = (n.factorial : ℂ) := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hidx := Subgroup.index_mul_card N
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hidx
    exact_mod_cast hidx
  have hpair_expand :
      ClassFunction.characterPairing (ClassFunction.ofFDRep W₁ - ClassFunction.ofFDRep W₂)
        (ClassFunction.ofFDRep U₁ - ClassFunction.ofFDRep U₂) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep W₁) (ClassFunction.ofFDRep U₁) -
      ClassFunction.characterPairing (ClassFunction.ofFDRep W₁) (ClassFunction.ofFDRep U₂) -
      ClassFunction.characterPairing (ClassFunction.ofFDRep W₂) (ClassFunction.ofFDRep U₁) +
      ClassFunction.characterPairing (ClassFunction.ofFDRep W₂) (ClassFunction.ofFDRep U₂) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hpair_expand]
  by_cases hlm : lam = μ
  · subst hlm; rw [ite_eq_left rfl]
    have h12 : IsEmpty (W₁ ≅ W₂) := hspec_l.2.2.2.1
    have h21 : IsEmpty (W₂ ≅ W₁) := ⟨fun e ↦ h12.elim e.symm⟩
    rw [ClassFunction.characterPairing_ofFDRep_self W₁,
      ClassFunction.characterPairing_ofFDRep_self W₂,
      ClassFunction.characterPairing_ofFDRep_eq_zero W₁ W₂ h12,
      ClassFunction.characterPairing_ofFDRep_eq_zero W₂ W₁ h21]
    linear_combination hcard_N
  · rw [ite_eq_right hlm]
    obtain ⟨isoL⟩ := hspec_l.2.2.1; obtain ⟨isoM⟩ := hspec_m.2.2.1
    have hsum_zero :
        ClassFunction.characterPairing (ClassFunction.ofFDRep W₁) (ClassFunction.ofFDRep U₁) +
        ClassFunction.characterPairing (ClassFunction.ofFDRep W₁) (ClassFunction.ofFDRep U₂) +
        ClassFunction.characterPairing (ClassFunction.ofFDRep W₂) (ClassFunction.ofFDRep U₁) +
        ClassFunction.characterPairing (ClassFunction.ofFDRep W₂) (ClassFunction.ofFDRep U₂) =
          0 := by
      have hL : ClassFunction.ofFDRep (N.resFDRep (spechtModuleℂ lam)) =
          ClassFunction.ofFDRep W₁ + ClassFunction.ofFDRep W₂ :=
        Subtype.ext <| funext fun x ↦ by
          simpa [ClassFunction.ofFDRep_apply, FDRep.char_biprod] using
            congrFun (FDRep.char_iso isoL) x
      have hM : ClassFunction.ofFDRep (N.resFDRep (spechtModuleℂ μ)) =
          ClassFunction.ofFDRep U₁ + ClassFunction.ofFDRep U₂ :=
        Subtype.ext <| funext fun x ↦ by
          simpa [ClassFunction.ofFDRep_apply, FDRep.char_biprod] using
            congrFun (FDRep.char_iso isoM) x
      have h0 : ClassFunction.characterPairing
          (ClassFunction.ofFDRep (N.resFDRep (spechtModuleℂ lam)))
          (ClassFunction.ofFDRep (N.resFDRep (spechtModuleℂ μ))) = 0 := by
        rw [ClassFunction.characterPairing_ofFDRep_eq_finrank,
          finrank_hom_resAlternating_spechtModuleℂ hn μ lam, ite_eq_right (Ne.symm hlm),
          ite_eq_right (by rwa [hlam, eq_comm])]
        simp
      rw [hL, hM] at h0; simp only [map_add, LinearMap.add_apply] at h0; linear_combination h0
    have hnat (A B : FDRep ℂ N) :
        ClassFunction.characterPairing (ClassFunction.ofFDRep A) (ClassFunction.ofFDRep B) =
          (finrank ℂ (B ⟶ A) : ℂ) := ClassFunction.characterPairing_ofFDRep_eq_finrank A B
    rw [hnat, hnat, hnat, hnat] at hsum_zero ⊢
    have hnat0 : finrank ℂ (U₁ ⟶ W₁) + finrank ℂ (U₂ ⟶ W₁) +
        finrank ℂ (U₁ ⟶ W₂) + finrank ℂ (U₂ ⟶ W₂) = 0 := by exact_mod_cast hsum_zero
    have h1 : finrank ℂ (U₁ ⟶ W₁) = 0 := by omega
    have h2 : finrank ℂ (U₂ ⟶ W₁) = 0 := by omega
    have h3 : finrank ℂ (U₁ ⟶ W₂) = 0 := by omega
    have h4 : finrank ℂ (U₂ ⟶ W₂) = 0 := by omega
    rw [h1, h2, h3, h4]; simp

/-- **Real $L^2$-norm identity**: `∑ g : S_n, ‖altCharDiff hn lam hlam g‖ ^ 2 = n!`. -/
theorem sum_norm_sq_altCharDiff {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition)
    (hlam : lam.conjugate = lam) :
    ∑ g : Equiv.Perm (Fin n), ‖altCharDiff hn lam hlam g‖ ^ 2 = (n.factorial : ℝ) := by
  have h := sum_altCharDiff_mul_star hn hlam hlam; rw [ite_eq_left rfl] at h
  have hreal : ((∑ g : Equiv.Perm (Fin n), ‖altCharDiff hn lam hlam g‖ ^ 2 : ℝ) : ℂ) =
      (n.factorial : ℂ) := by
    rw [Complex.ofReal_sum, ← h]
    exact Finset.sum_congr rfl fun g _ ↦ ofReal_norm_sq_eq_mul_star _
  exact_mod_cast hreal

end AltCharDiff

/-! ### Part 5: Restriction of `altCharDiff` to $A_a \times A_b$ via Littlewood–Richardson -/

/-- Intertwining dimension between a Clifford summand and restricted Specht modules. -/
theorem finrank_hom_clifford_resSpecht {m : ℕ} (hm : 2 ≤ m) {p : m.Partition}
    (hp : p.conjugate = p) (p' : m.Partition) :
    finrank ℂ ((cliffordPair hm hp).1 ⟶ (alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p')) =
      if p' = p then 1 else 0 := by
  classical
  have hsp := cliffordPair_spec hm hp
  have : Simple (cliffordPair hm hp).1 := hsp.1
  have : Simple (cliffordPair hm hp).2 := hsp.2.1
  obtain ⟨iso⟩ := hsp.2.2.1
  have hchar : ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p)).character =
      ∑ u : Bool, (1 : ℕ) • (bif u then (cliffordPair hm hp).1
        else (cliffordPair hm hp).2).character := by
    rw [FDRep.char_iso iso, FDRep.char_biprod, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, one_smul]
  by_cases h : p' = p
  · subst h
    rw [ite_eq_left rfl, FDRep.finrank_hom_eq_sum_of_character_eq _ hchar, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, one_mul, FDRep.finrank_hom_simple_simple]
    have hself : Nonempty ((cliffordPair hm hp).1 ≅ (cliffordPair hm hp).1) := ⟨Iso.refl _⟩
    rw [ite_eq_left hself, ite_eq_right (not_nonempty_iff.mpr hsp.2.2.2.1), add_zero]
  · rw [ite_eq_right h]
    let _ : Invertible (Nat.card (alternatingGroup (Fin m)) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have h0 : finrank ℂ ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p) ⟶
        (alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p')) = 0 := by
      rw [finrank_hom_resAlternating_spechtModuleℂ hm p p', ite_eq_right (Ne.symm h),
        ite_eq_right (fun he ↦ h (by
          rw [← Nat.Partition.conjugate_conjugate p', ← he, hp]))]
    have hsum := FDRep.finrank_hom_eq_sum_of_character_eq
      ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p')) hchar
    rw [← FDRep.finrank_hom_comm, h0, Fintype.sum_bool] at hsum
    simp only [Bool.cond_true, Bool.cond_false, one_mul] at hsum
    rw [FDRep.finrank_hom_comm ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p'))
      (cliffordPair hm hp).1] at hsum
    omega

/-- Pairing of a simple `A_m`-representation `X` fixed by odd conjugation `s` with the Clifford
difference of any self-conjugate partition vanishes. -/
theorem pairing_clifford_diff_eq_zero_of_fix {m : ℕ} (hm : 2 ≤ m)
    (s : Equiv.Perm (Fin m)) (hs : s ∉ alternatingGroup (Fin m))
    (X : FDRep ℂ (alternatingGroup (Fin m))) [Simple X]
    (eX : conjNormalFDRep s X ≅ X) (p : m.Partition) (hp : p.conjugate = p) :
    let _ : Invertible (Nat.card (alternatingGroup (Fin m)) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    ClassFunction.characterPairing (ClassFunction.ofFDRep X)
        (ClassFunction.ofFDRep (cliffordPair hm hp).1) -
      ClassFunction.characterPairing (ClassFunction.ofFDRep X)
        (ClassFunction.ofFDRep (cliffordPair hm hp).2) = 0 := by
  have hsp := cliffordPair_spec hm hp
  have : Simple (cliffordPair hm hp).1 := hsp.1; have : Simple (cliffordPair hm hp).2 := hsp.2.1
  obtain ⟨e12⟩ := hsp.2.2.2.2.1 s hs
  have hne1 : IsEmpty (X ≅ (cliffordPair hm hp).1) := ⟨fun e ↦
    hsp.2.2.2.1.elim (e.symm ≪≫ eX.symm ≪≫ (conjNormalFDRepFunctor s).mapIso e ≪≫ e12)⟩
  have hne2 : IsEmpty (X ≅ (cliffordPair hm hp).2) := ⟨fun e ↦ by
    have hci (Y : FDRep ℂ (alternatingGroup (Fin m))) :
        (conjNormalFDRepFunctor s⁻¹).obj (conjNormalFDRep s Y) = Y := by
      change conjNormalFDRep s⁻¹ (conjNormalFDRep s Y) = Y
      rw [← conjNormalFDRep_mul, inv_mul_cancel, conjNormalFDRep_one]
    have hX_fix' : conjNormalFDRep s⁻¹ X ≅ X :=
      ((conjNormalFDRepFunctor s⁻¹).mapIso eX).symm ≪≫ eqToIso (hci X)
    exact hne1.elim (hX_fix'.symm ≪≫ (conjNormalFDRepFunctor s⁻¹).mapIso (e ≪≫ e12.symm) ≪≫
      eqToIso (hci (cliffordPair hm hp).1))⟩
  rw [ClassFunction.characterPairing_ofFDRep_eq_zero X _ hne1,
    ClassFunction.characterPairing_ofFDRep_eq_zero X _ hne2, sub_self]

/-- Pairing of a simple Clifford constituent of `p₀` with the Clifford difference of `p ≠ p₀`
vanishes. -/
theorem pairing_clifford_diff_eq_zero_of_ne {m : ℕ} (hm : 2 ≤ m) {p₀ p : m.Partition}
    (hp₀ : p₀.conjugate = p₀) (hp : p.conjugate = p) (hne : p ≠ p₀)
    (X : FDRep ℂ (alternatingGroup (Fin m)))
    (hX : Nonempty (X ≅ (cliffordPair hm hp₀).1) ∨ Nonempty (X ≅ (cliffordPair hm hp₀).2)) :
    let _ : Invertible (Nat.card (alternatingGroup (Fin m)) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    ClassFunction.characterPairing (ClassFunction.ofFDRep X)
        (ClassFunction.ofFDRep (cliffordPair hm hp).1) -
      ClassFunction.characterPairing (ClassFunction.ofFDRep X)
        (ClassFunction.ofFDRep (cliffordPair hm hp).2) = 0 := by
  let _ : Invertible (Nat.card (alternatingGroup (Fin m)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsp₀ := cliffordPair_spec hm hp₀; have hsp := cliffordPair_spec hm hp
  have : Simple (cliffordPair hm hp).1 := hsp.1; have : Simple (cliffordPair hm hp).2 := hsp.2.1
  have hhom0 : finrank ℂ (X ⟶ (alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p)) = 0 := by
    have hsum0 : finrank ℂ ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p₀) ⟶
        (alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p)) = 0 := by
      rw [finrank_hom_resAlternating_spechtModuleℂ hm p₀ p, ite_eq_right (Ne.symm hne),
        ite_eq_right (by rwa [hp, eq_comm])]
    obtain ⟨iso₀⟩ := hsp₀.2.2.1
    have hch : ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p₀)).character =
        ∑ u : Bool, (1 : ℕ) • (bif u then (cliffordPair hm hp₀).1
          else (cliffordPair hm hp₀).2).character := by
      rw [FDRep.char_iso iso₀, FDRep.char_biprod, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, one_smul]
    have hs := FDRep.finrank_hom_eq_sum_of_character_eq
      ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p)) hch
    rw [← FDRep.finrank_hom_comm, hsum0, Fintype.sum_bool] at hs
    simp only [Bool.cond_true, Bool.cond_false, one_mul] at hs
    rcases hX with hX1 | hX2
    · obtain ⟨e⟩ := hX1
      rw [← Nat.cast_inj (R := ℂ), ← ClassFunction.characterPairing_ofFDRep_eq_finrank]
      have hcf : ClassFunction.ofFDRep X = ClassFunction.ofFDRep (cliffordPair hm hp₀).1 :=
        Subtype.ext <| funext fun g ↦ by
          rw [ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply]
          exact congrFun (FDRep.char_iso e) g
      rw [hcf, ClassFunction.characterPairing_ofFDRep_eq_finrank, FDRep.finrank_hom_comm]
      exact_mod_cast (by omega : finrank ℂ ((alternatingGroup (Fin m)).resFDRep
        (spechtModuleℂ p) ⟶ (cliffordPair hm hp₀).1) = 0)
    · obtain ⟨e⟩ := hX2
      rw [← Nat.cast_inj (R := ℂ), ← ClassFunction.characterPairing_ofFDRep_eq_finrank]
      have hcf : ClassFunction.ofFDRep X = ClassFunction.ofFDRep (cliffordPair hm hp₀).2 :=
        Subtype.ext <| funext fun g ↦ by
          rw [ClassFunction.ofFDRep_apply, ClassFunction.ofFDRep_apply]
          exact congrFun (FDRep.char_iso e) g
      rw [hcf, ClassFunction.characterPairing_ofFDRep_eq_finrank, FDRep.finrank_hom_comm]
      exact_mod_cast (by omega : finrank ℂ ((alternatingGroup (Fin m)).resFDRep
        (spechtModuleℂ p) ⟶ (cliffordPair hm hp₀).2) = 0)
  obtain ⟨iso⟩ := hsp.2.2.1
  have hch : ((alternatingGroup (Fin m)).resFDRep (spechtModuleℂ p)).character =
      ∑ u : Bool, (1 : ℕ) • (bif u then (cliffordPair hm hp).1
        else (cliffordPair hm hp).2).character := by
    rw [FDRep.char_iso iso, FDRep.char_biprod, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, one_smul]
  have hs := FDRep.finrank_hom_eq_sum_of_character_eq X hch
  rw [hhom0, Fintype.sum_bool] at hs; simp only [Bool.cond_true, Bool.cond_false, one_mul] at hs
  rw [ClassFunction.characterPairing_symm, ClassFunction.characterPairing_symm _
      (ClassFunction.ofFDRep (cliffordPair hm hp).2),
    ClassFunction.characterPairing_ofFDRep_eq_finrank,
    ClassFunction.characterPairing_ofFDRep_eq_finrank]
  have h1 : finrank ℂ (X ⟶ (cliffordPair hm hp).1) = 0 := by omega
  have h2 : finrank ℂ (X ⟶ (cliffordPair hm hp).2) = 0 := by omega
  rw [h1, h2]; simp

/-- Every simple `A_n`-representation is either fixed by odd conjugation or isomorphic to a
Clifford summand of a self-conjugate partition. -/
theorem simple_alternatingGroup_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (V : FDRep ℂ (alternatingGroup (Fin n))) [Simple V] :
    (∀ s : Equiv.Perm (Fin n), s ∉ alternatingGroup (Fin n) → Nonempty (conjNormalFDRep s V ≅ V)) ∨
    ∃ (lam : n.Partition) (hlam : lam.conjugate = lam),
      Nonempty (V ≅ (cliffordPair hn hlam).1) ∨ Nonempty (V ≅ (cliffordPair hn hlam).2) := by
  classical
  let N := alternatingGroup (Fin n)
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card N : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hex : ∃ lam : n.Partition, 0 < finrank ℂ (V ⟶ N.resFDRep (spechtModuleℂ lam)) := by
    by_contra! h0
    have hind0 (lam : n.Partition) : finrank ℂ (spechtModuleℂ lam ⟶ indFDRep V) = 0 := by
      rw [FDRep.finrank_hom_comm, FDRep.finrank_hom_indFDRep]
      exact Nat.eq_zero_of_le_zero (h0 lam)
    have hirr : ∀ lam : n.Partition, Representation.IsIrreducible (spechtModuleℂ lam).ρ :=
      fun lam ↦ FDRep.isIrreducible_of_simple (spechtModuleℂ lam)
    have hchar_zero : (indFDRep V).character 1 = 0 := by
      have hexp := ClassFunction.apply_eq_sum_characterPairing_mul_character
        (fun lam : n.Partition ↦ (spechtModuleℂ lam).ρ)
        (fun lam μ hne ↦ not_nonempty_iff.mp fun h ↦ hne
          ((spechtModuleℂ_iso_iff _ _).mp (nonempty_fdRepIso_iff.mpr h)))
        (by rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, card_conjClasses_perm])
        (ClassFunction.ofFDRep (indFDRep V)) 1
      rw [ClassFunction.ofFDRep_apply] at hexp; rw [hexp]
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      rw [← ClassFunction.ofFDRep_eq_ofCharacter, ClassFunction.characterPairing_symm,
        ClassFunction.characterPairing_ofFDRep_eq_finrank, hind0 lam]; simp
    have hchar_pos : (indFDRep V).character 1 ≠ 0 := by
      rw [character_indFDRep_sum_quotient]
      have h1_mem (x : Equiv.Perm (Fin n)) : x⁻¹ * 1 * x ∈ alternatingGroup (Fin n) := by
        simp [(alternatingGroup (Fin n)).one_mem]
      have hval (q : Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) :
          (if h : q.out⁻¹ * 1 * q.out ∈ alternatingGroup (Fin n) then
            V.character ⟨q.out⁻¹ * 1 * q.out, h⟩ else 0) = (finrank ℂ V : ℂ) := by
        rw [dite_eq_left (h1_mem q.out)]
        have hsub1 : (⟨q.out⁻¹ * 1 * q.out, h1_mem q.out⟩ : N) = 1 := Subtype.ext (by simp)
        rw [hsub1, ← FDRep.character_ρ, Representation.char_one]
      simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hposV : 0 < finrank ℂ V :=
        Module.finrank_pos_iff.mpr (FDRep.isIrreducible_of_simple V).nontrivial
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr hposV.ne')
    exact hchar_pos hchar_zero
  obtain ⟨lam, hlam_pos⟩ := hex
  by_cases hconj : lam.conjugate = lam
  · right; have hspec := cliffordPair_spec hn hconj; obtain ⟨iso⟩ := hspec.2.2.1
    have : Simple (cliffordPair hn hconj).1 := hspec.1
    have : Simple (cliffordPair hn hconj).2 := hspec.2.1
    have hchar : (N.resFDRep (spechtModuleℂ lam)).character =
        ∑ u : Bool, (1 : ℕ) • (bif u then (cliffordPair hn hconj).1
          else (cliffordPair hn hconj).2).character := by
      rw [FDRep.char_iso iso, FDRep.char_biprod, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, one_smul]
    rw [FDRep.finrank_hom_eq_sum_of_character_eq V hchar, Fintype.sum_bool] at hlam_pos
    simp only [Bool.cond_true, Bool.cond_false, one_mul,
      FDRep.finrank_hom_simple_simple] at hlam_pos
    by_cases h1 : Nonempty (V ≅ (cliffordPair hn hconj).1)
    · exact ⟨lam, hconj, Or.inl h1⟩
    · rw [ite_eq_right h1, zero_add] at hlam_pos
      by_cases h2 : Nonempty (V ≅ (cliffordPair hn hconj).2)
      · exact ⟨lam, hconj, Or.inr h2⟩
      · rw [ite_eq_right h2] at hlam_pos; omega
  · left
    have hS : Simple (N.resFDRep (spechtModuleℂ lam)) :=
      (simple_resAlternating_spechtModuleℂ_iff lam).mpr (Or.inr fun h ↦ hconj h.symm)
    rw [FDRep.finrank_hom_simple_simple] at hlam_pos
    obtain ⟨e⟩ : Nonempty (V ≅ N.resFDRep (spechtModuleℂ lam)) := by
      by_contra hne; rw [ite_eq_right hne] at hlam_pos; omega
    intro s _
    obtain ⟨efix⟩ : Nonempty (conjNormalFDRep s (N.resFDRep (spechtModuleℂ lam)) ≅
        N.resFDRep (spechtModuleℂ lam)) :=
      FDRep.nonempty_iso_of_character_eq _ _ <| funext fun x ↦ by
        change (spechtModuleℂ lam).character (s⁻¹ * x.1 * s) = (spechtModuleℂ lam).character x.1
        simpa [mul_assoc] using (spechtModuleℂ lam).char_conj x.1 s⁻¹
    exact ⟨(conjNormalFDRepFunctor s).mapIso e ≪≫ efix ≪≫ e.symm⟩

/-- Littlewood–Richardson branching formula for complex Specht characters on `finSumPerm`. -/
theorem spechtChar_finSumPerm_eq_sum {a b : ℕ} (lam : (a + b).Partition)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (spechtModuleℂ lam).character (Equiv.Perm.finSumPerm σ τ) =
      ∑ α : a.Partition, ∑ β : b.Partition,
        (littlewoodRichardsonCoeff α β lam : ℂ) *
          (spechtModuleℂ α).character σ * (spechtModuleℂ β).character τ := by
  classical
  let G := Equiv.Perm (Fin a) × Equiv.Perm (Fin b)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (Equiv.Perm (Fin a)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (Equiv.Perm (Fin b)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let fam : a.Partition × b.Partition → FDRep ℂ G := fun p ↦
    FDRep.of (Representation.externalTensor (spechtModuleℂ p.1).ρ (spechtModuleℂ p.2).ρ)
  have hfam_irr : ∀ p, Representation.IsIrreducible (fam p).ρ := fun p ↦ by
    rw [FDRep.of_ρ']
    exact Representation.isIrreducible_externalTensor (spechtModuleℂ p.1).ρ (spechtModuleℂ p.2).ρ
      (FDRep.isIrreducible_of_simple _) (FDRep.isIrreducible_of_simple _)
  have hfam_pw : Pairwise fun p q ↦ IsEmpty (Representation.Equiv (fam p).ρ (fam q).ρ) := by
    intro p q hpq; rw [← not_nonempty_iff]; intro hne
    have := FDRep.isIrreducible_of_simple (spechtModuleℂ p.1)
    have := FDRep.isIrreducible_of_simple (spechtModuleℂ p.2)
    have := FDRep.isIrreducible_of_simple (spechtModuleℂ q.1)
    have := FDRep.isIrreducible_of_simple (spechtModuleℂ q.2)
    rw [FDRep.of_ρ', FDRep.of_ρ', Representation.nonempty_equiv_externalTensor_iff] at hne
    exact hpq (Prod.ext
      ((spechtModuleℂ_iso_iff _ _).mp (nonempty_fdRepIso_iff.mpr hne.1))
      ((spechtModuleℂ_iso_iff _ _).mp (nonempty_fdRepIso_iff.mpr hne.2)))
  have hcard_fam : Nat.card (a.Partition × b.Partition) = Nat.card (ConjClasses G) := by
    rw [Nat.card_prod, ConjClasses.natCard_prod, ← Fintype.card_eq_nat_card,
      ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
      card_conjClasses_perm, card_conjClasses_perm]
  let ResL : FDRep ℂ G :=
    (Action.res (FGModuleCat ℂ) (Equiv.Perm.finSumPermHom a b)).obj (spechtModuleℂ lam)
  have hexp := ClassFunction.apply_eq_sum_characterPairing_mul_character
    (fun p ↦ (fam p).ρ) hfam_pw hcard_fam (ClassFunction.ofFDRep ResL) (σ, τ)
  rw [ClassFunction.ofFDRep_apply, FDRep.character_actionRes,
    Equiv.Perm.finSumPermHom_apply] at hexp
  rw [hexp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hmult : ClassFunction.characterPairing (ClassFunction.ofCharacter (fam (α, β)).ρ)
      (ClassFunction.ofFDRep ResL) = (littlewoodRichardsonCoeff α β lam : ℂ) := by
    rw [← ClassFunction.ofFDRep_eq_ofCharacter, ClassFunction.characterPairing_symm,
      ClassFunction.characterPairing_ofFDRep_eq_finrank,
      FDRep.finrank_hom_externalTensor_res_finSumPermHom, FDRep.finrank_hom_comm,
      finrank_hom_spechtModuleℂ_outerTensorInd]
  rw [hmult, FDRep.of_ρ', Representation.char_externalTensor, FDRep.character_ρ, FDRep.character_ρ,
    mul_assoc]

end SymmetricGroup
