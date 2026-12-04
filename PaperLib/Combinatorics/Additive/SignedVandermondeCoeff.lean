module

public import PaperLib.Combinatorics.Additive.ShiftedHook
public import PaperLib.Combinatorics.Additive.SignedVandermonde

import PaperLib.Combinatorics.Additive.ThresholdSubsetSum
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Shifted Hook-Length Coefficient Formula for Signed Vandermonde Polynomials

This module establishes the bijection between `(k - α)`-element subsets `L ⊆ [1, k]` of sum `r`
and the bounded multi-indices `tOfL k α L hH : Fin k →₀ ℕ`, and proves by induction on `r`
using `MvPolynomial.signedVandermonde_universal_recurrence` and `Nat.shiftedHookNumber_recurrence`
the exact shifted hook-length coefficient formula for
`signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r`, together with its nonvanishing over fields
whose characteristic does not divide `2 * r!`.

## Main results

- `PaperLib.MvPolynomial.exists_coeff_signedVandermonde_mul_sum_pow_eq`: exact shifted hook-length
  coefficient formula for `signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r` on bounded
  multi-indices, with `N = Nat.shiftedHookNumber L`.
- `PaperLib.MvPolynomial.exists_coeff_signedVandermonde_mul_sum_pow_ne_zero`: nonvanishing of a
  bounded top-degree coefficient of `signedVandermonde F k α * (∑ i : Fin k, X i) ^ r` over any
  field `F` satisfying `(2 : F) ≠ 0` and `(r.factorial : F) ≠ 0`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Oxford University Press, 1995.
  DOI: `10.1093/oso/9780198534891.001.0001`.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011. DOI: `10.1007/978-3-642-17364-6`.
- B. E. Sagan, *Shifted tableaux, Schur Q-functions, and a conjecture of R. Stanley*, Journal of
  Combinatorial Theory, Series A (1987). DOI: `10.1016/0097-3165(87)90047-1`.
- N. Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing (1999).
  DOI: `10.1017/s0963548398003411`.
- R. N. Karasev and F. V. Petrov, *Partitions of nonzero elements of a finite field into pairs*,
  Israel Journal of Mathematics (2012). DOI: `10.1007/s11856-012-0020-5`.
-/

public section

namespace PaperLib

namespace MvPolynomial

open _root_.MvPolynomial
open _root_.Finset
open Nat (shiftedHookNumber shiftedHookNumber_def exists_nat_eq_shiftedHookNumber
  prime_le_sum_of_nat_cast_eq_shiftedHookNumber shiftedHookNumber_recurrence)

/-! ### Correspondence between `L`-subsets and Vandermonde exponent tuples -/

private def complementSet (k : ℕ) (L : Finset ℕ) : Finset ℕ :=
  Finset.range k \ L.image (fun d ↦ k - d)

private lemma mem_complementSet {k : ℕ} {L : Finset ℕ} (hL : L ⊆ Finset.Icc 1 k) {x : ℕ} :
    x ∈ complementSet k L ↔ x < k ∧ k - x ∉ L := by
  simp only [complementSet, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
  refine ⟨fun ⟨hxk, hnot⟩ ↦ ⟨hxk, fun hm ↦ hnot ⟨k - x, hm, by omega⟩⟩, fun ⟨hxk, hnot⟩ ↦
    ⟨hxk, fun ⟨d, hdL, hdx⟩ ↦ hnot (by
      have := Finset.mem_Icc.mp (hL hdL); rwa [show k - x = d by omega])⟩⟩

private lemma card_complementSet {k α : ℕ} {L : Finset ℕ} (hα : α ≤ k)
    (hL : L ⊆ Finset.Icc 1 k) (hcard : #L = k - α) :
    #(complementSet k L) = α := by
  have himg_sub : L.image (fun d ↦ k - d) ⊆ Finset.range k := fun x hx ↦ by
    obtain ⟨d, hdL, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hL hdL); rw [Finset.mem_range]; omega
  have himg_card : #(L.image (fun d ↦ k - d)) = #L :=
    Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ heq ↦ by
      have := Finset.mem_Icc.mp (hL hd₁); have := Finset.mem_Icc.mp (hL hd₂); omega
  rw [complementSet, Finset.card_sdiff_of_subset himg_sub, Finset.card_range, himg_card, hcard]
  omega

private noncomputable def tOfL (k α : ℕ) (L : Finset ℕ) (hH : #(complementSet k L) = α) :
    Fin k →₀ ℕ :=
  tOfTuple k α ((complementSet k L).orderEmbOfFin hH)

private lemma tOfL_lt_head {k α : ℕ} {L : Finset ℕ} (hH : #(complementSet k L) = α)
    {i : Fin k} (hi : i.1 < α) : tOfL k α L hH i < k := by
  simp only [tOfL, tOfTuple_apply, dite_eq_left hi]
  exact Finset.mem_range.mp (Finset.sdiff_subset
    (Finset.orderEmbOfFin_mem (complementSet k L) hH ⟨i.1, hi⟩))

private lemma tOfL_lt_tail {k α : ℕ} {L : Finset ℕ} (hH : #(complementSet k L) = α)
    {i : Fin k} (hi : α ≤ i.1) : tOfL k α L hH i < 2 * k := by
  simp only [tOfL, tOfTuple_apply, dite_eq_right (not_lt.mpr hi)]
  have := i.isLt; omega

private lemma degree_tOfL {k α : ℕ} {L : Finset ℕ} (hα : α ≤ k) (hL : L ⊆ Finset.Icc 1 k)
    (hcard : #L = k - α) (hH : #(complementSet k L) = α) :
    (tOfL k α L hH).degree = (k * (k - 1) - α * (α - 1) / 2) + ∑ x ∈ L, x := by
  rw [Finsupp.degree_eq_sum]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < α)
    (fun i ↦ (tOfL k α L hH i : ℤ))
  have hhead : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (tOfL k α L hH i : ℤ)) =
      ∑ x ∈ complementSet k L, (x : ℤ) := by
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (tOfL k α L hH i : ℤ) =
        ∑ j : Fin α, ((complementSet k L).orderEmbOfFin hH j : ℤ) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ Fin.castLE hα j) (fun _ _ ↦ by simp)
        (fun _ _ _ _ heq ↦ Fin.castLE_injective hα heq)
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩) ?_
      intro j _; simp [tOfL, j.isLt]
    rw [hbij, ← Finset.sum_image (f := fun x : ℕ ↦ (x : ℤ))
        (fun _ _ _ _ hab ↦ ((complementSet k L).orderEmbOfFin hH).injective hab),
      Finset.image_orderEmbOfFin_univ]
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < α), (tOfL k α L hH i : ℤ)) =
      ∑ i ∈ Finset.Ico α k, ((k : ℤ) + (i : ℤ)) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ heq ↦ Fin.ext heq) ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_Ico]; exact ⟨not_lt.mp hi.2, i.isLt⟩
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    · intro i hi; rw [Finset.mem_filter] at hi; simp [tOfL, dite_eq_right hi.2]
  have hsum_range (n : ℕ) : (∑ x ∈ Finset.range n, (x : ℤ)) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  have hcompl_sum : (∑ x ∈ complementSet k L, (x : ℤ)) =
      ((k * (k - 1) / 2 : ℕ) : ℤ) - ((#L : ℤ) * k - ∑ d ∈ L, (d : ℤ)) := by
    have himg_sub : L.image (fun d ↦ k - d) ⊆ Finset.range k := fun x hx ↦ by
      obtain ⟨d, hdL, rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_Icc.mp (hL hdL); rw [Finset.mem_range]; omega
    rw [complementSet, Finset.sum_sdiff_eq_sub himg_sub, hsum_range,
      Finset.sum_image (fun d₁ hd₁ d₂ hd₂ heq ↦ by
        have := Finset.mem_Icc.mp (hL hd₁); have := Finset.mem_Icc.mp (hL hd₂); omega),
      Finset.sum_congr rfl (fun d hd ↦ Nat.cast_sub (Finset.mem_Icc.mp (hL hd)).2),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hico_sum : (∑ i ∈ Finset.Ico α k, ((k : ℤ) + (i : ℤ))) =
      ((k - α : ℕ) : ℤ) * k + (((k * (k - 1) / 2 : ℕ) : ℤ) - ((α * (α - 1) / 2 : ℕ) : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 1
    have hdisj : Disjoint (Finset.range α) (Finset.Ico α k) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hunion : Finset.range α ∪ Finset.Ico α k = Finset.range k := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hadd := Finset.sum_union hdisj (f := fun x : ℕ ↦ (x : ℤ))
    rw [hunion, hsum_range, hsum_range] at hadd; omega
  have hz : ((∑ i : Fin k, tOfL k α L hH i : ℕ) : ℤ) =
      (((k * (k - 1) - α * (α - 1) / 2) + ∑ x ∈ L, x : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← hpart, hhead, htail, hcompl_sum, hico_sum, hcard]
    have hdvd_k : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by rw [← two_mul, mul_assoc]⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩; simp; ring
    have _h2k_nat := Nat.mul_div_cancel' hdvd_k
    have h2k : ((k * (k - 1) / 2 : ℕ) : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) = (k * (k - 1) : ℕ) := by
      exact_mod_cast (by omega : k * (k - 1) / 2 + k * (k - 1) / 2 = k * (k - 1))
    have hle : α * (α - 1) / 2 ≤ k * (k - 1) :=
      le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul hα (Nat.sub_le_sub_right hα 1))
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sum]; linarith
  exact Nat.cast_injective hz

private lemma snoc_eq_orderEmbOfFin_erase_one {k α : ℕ} {L : Finset ℕ} (hαk : α < k)
    (hL : L ⊆ Finset.Icc 1 k) (h1 : 1 ∈ L) (hH : #(complementSet k L) = α)
    (hH' : #(complementSet k (L.erase 1)) = α + 1) :
    Fin.snoc ((complementSet k L).orderEmbOfFin hH) (k - 1) =
      (complementSet k (L.erase 1)).orderEmbOfFin hH' := by
  have hL' : L.erase 1 ⊆ Finset.Icc 1 k := Finset.Subset.trans (Finset.erase_subset _ _) hL
  have hcs' : complementSet k (L.erase 1) = insert (k - 1) (complementSet k L) := by
    ext x; rw [Finset.mem_insert, mem_complementSet hL', mem_complementSet hL]
    constructor
    · rintro ⟨hxk, hnot⟩
      by_cases hkx : k - x = 1
      · left; omega
      · right; exact ⟨hxk, fun hxL ↦ hnot (Finset.mem_erase.mpr ⟨hkx, hxL⟩)⟩
    · rintro (rfl | ⟨hxk, hnot⟩)
      · exact ⟨by omega, fun hm ↦ by have := (Finset.mem_erase.mp hm).1; omega⟩
      · exact ⟨hxk, fun hm ↦ hnot (Finset.erase_subset _ _ hm)⟩
  refine Finset.orderEmbOfFin_unique hH' (fun i ↦ ?_) ?_
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, hcs']; exact Finset.mem_insert_self _ _
    · rw [Fin.snoc_castSucc, hcs']
      exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem (complementSet k L) hH j)
  · intro a b
    refine Fin.lastCases ?_ (fun ja ↦ ?_) a <;> refine Fin.lastCases ?_ (fun jb ↦ ?_) b
    · intro hlt; exact absurd hlt (lt_irrefl _)
    · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last _))
    · intro _
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hmem := (mem_complementSet hL).mp (Finset.orderEmbOfFin_mem (complementSet k L) hH ja)
      have hne : (complementSet k L).orderEmbOfFin hH ja ≠ k - 1 := fun heq ↦
        hmem.2 (by rw [heq, Nat.sub_sub_self (by omega)]; exact h1)
      have := hmem.1; omega
    · intro hlt
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ((complementSet k L).orderEmbOfFin hH).strictMono (by simpa using hlt)

private lemma update_eq_orderEmbOfFin_replace {k α : ℕ} {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 1 k) (hH : #(complementSet k L) = α) (i : Fin α)
    (hi_pos : 1 ≤ (complementSet k L).orderEmbOfFin hH i)
    (hnot_cs : (complementSet k L).orderEmbOfFin hH i - 1 ∉ complementSet k L)
    (hH_u : #(complementSet k
      (insert (k - (complementSet k L).orderEmbOfFin hH i)
        (L.erase (k - (complementSet k L).orderEmbOfFin hH i + 1)))) = α) :
    Function.update ((complementSet k L).orderEmbOfFin hH) i
        ((complementSet k L).orderEmbOfFin hH i - 1) =
      (complementSet k
        (insert (k - (complementSet k L).orderEmbOfFin hH i)
          (L.erase (k - (complementSet k L).orderEmbOfFin hH i + 1)))).orderEmbOfFin hH_u := by
  set h := (complementSet k L).orderEmbOfFin hH
  have hi_mem := (mem_complementSet hL).mp (Finset.orderEmbOfFin_mem (complementSet k L) hH i)
  have hi_lt : h i < k := hi_mem.1
  have hLu : insert (k - h i) (L.erase (k - h i + 1)) ⊆ Finset.Icc 1 k := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    · exact hL (Finset.erase_subset _ _ hx')
  have hcs_u : complementSet k (insert (k - h i) (L.erase (k - h i + 1))) =
      insert (h i - 1) ((complementSet k L).erase (h i)) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_erase, mem_complementSet hLu, mem_complementSet hL]
    constructor
    · rintro ⟨hxk, hnot⟩
      by_cases hkx : k - x = k - h i + 1
      · left; omega
      · right
        have hxne : x ≠ h i := fun heq ↦ hnot (by rw [heq]; exact Finset.mem_insert_self _ _)
        exact ⟨hxne, hxk, fun hxL ↦
          hnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkx, hxL⟩))⟩
    · rintro (rfl | ⟨hxne, hxk, hnot⟩)
      · refine ⟨by omega, fun hm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with heq | hm'
        · omega
        · exact (Finset.mem_erase.mp hm').1 (by omega)
      · refine ⟨hxk, fun hm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact hxne (by omega)
        · exact hnot (Finset.erase_subset _ _ hm')
  refine Finset.orderEmbOfFin_unique hH_u (fun j ↦ ?_) ?_
  · rw [hcs_u]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hj]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨h.injective.ne hj, Finset.orderEmbOfFin_mem (complementSet k L) hH j⟩)
  · intro a b hab
    by_cases ha : a = i
    · rw [ha, Function.update_self, Function.update_of_ne (ha ▸ hab.ne')]
      have hlt := h.strictMono hab
      rw [ha] at hlt
      change h i - 1 < h b
      omega
    · by_cases hb : b = i
      · rw [hb, Function.update_of_ne (hb ▸ hab.ne), Function.update_self]
        have hlt := h.strictMono hab
        rw [hb] at hlt
        have hne : h a ≠ h i - 1 := fun heq ↦ hnot_cs
          (heq ▸ Finset.orderEmbOfFin_mem (complementSet k L) hH a)
        change h a < h i - 1
        omega
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact h.strictMono hab

private lemma coeff_tOfL_eq (r : ℕ) :
    ∀ {k α : ℕ} {L : Finset ℕ}, α ≤ k → L ⊆ Finset.Icc 1 k →
      #L = k - α → ∑ x ∈ L, x = r → ∀ (hH : #(complementSet k L) = α),
      ((signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r).coeff (tOfL k α L hH) : ℚ) =
        (2 : ℚ) ^ (r - (k - α)) * shiftedHookNumber L := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k α L hα hL hcard hsum hH
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hL_e : L = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1x := (Finset.mem_Icc.mp (hL hx)).1
        have hsum_le := Finset.single_le_sum (f := fun y : ℕ ↦ y) (fun _ _ ↦ Nat.zero_le _) hx
        omega
      subst hL_e; simp only [Finset.card_empty] at hcard
      have hak : α = k := by omega
      subst hak
      have hemb : ((complementSet α ∅).orderEmbOfFin hH : Fin α → ℕ) = Fin.val := by
        symm
        exact Finset.orderEmbOfFin_unique hH
          (fun j ↦ by simp [complementSet, j.isLt]) Fin.val_strictMono
      have ht_eq : tOfL α α ∅ hH = Finsupp.equivFunOnFinite.symm Fin.val := by
        ext j; simp [tOfL, hemb]
      rw [ht_eq, pow_zero, mul_one, signedVandermonde_self_eq_alternant]
      have hc := TauCeti.coeff_alternant_of_injective (σ := Fin α) (R := ℤ) Fin.val_injective 1
      simp only [Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one] at hc
      rw [hc]; simp
    have hL_ne : L.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hsum; omega
    have hq_pos : 0 < k - α := hcard ▸ hL_ne.card_pos
    have hαk : α < k := by omega
    let h := (complementSet k L).orderEmbOfFin hH
    have hh : ∀ i : Fin α, h i < k := fun i ↦
      Finset.mem_range.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem (complementSet k L) hH i))
    have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hL hx)).1
    have hmid :
        ((signedVandermonde ℤ k (α + 1) * (∑ i : Fin k, X i) ^ (r - 1)).coeff
            (tOfTuple k (α + 1) (Fin.snoc h (k - 1))) : ℚ) =
          if 1 ∈ L then (2 : ℚ) ^ (r - (k - α)) * shiftedHookNumber (L.erase 1) else 0 := by
      by_cases h1 : 1 ∈ L
      · rw [ite_eq_left h1]
        have hL' : L.erase 1 ⊆ Finset.Icc 1 k := Finset.Subset.trans (Finset.erase_subset _ _) hL
        have hc' : #(L.erase 1) = k - (α + 1) := by rw [Finset.card_erase_of_mem h1, hcard]; omega
        have hs' : ∑ x ∈ L.erase 1, x = r - 1 := by
          have := Finset.add_sum_erase L (fun x ↦ x) h1; omega
        have hH' : #(complementSet k (L.erase 1)) = α + 1 := card_complementSet hαk hL' hc'
        have ht' : tOfTuple k (α + 1) (Fin.snoc h (k - 1)) = tOfL k (α + 1) (L.erase 1) hH' := by
          rw [tOfL, snoc_eq_orderEmbOfFin_erase_one hαk hL h1 hH hH']
        rw [ht', ih (r - 1) (by omega) hαk hL' hc' hs' hH',
          show r - 1 - (k - (α + 1)) = r - (k - α) by omega]
      · rw [ite_eq_right h1]
        have hmem : k - 1 ∈ complementSet k L :=
          (mem_complementSet hL).mpr ⟨by omega, by simpa [show k - (k - 1) = 1 by omega] using h1⟩
        have himg : k - 1 ∈ Finset.image h Finset.univ := by
          simpa [h] using (Finset.image_orderEmbOfFin_univ (complementSet k L) hH).symm ▸ hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
        let u : Fin k := Fin.castLE hαk j.castSucc
        let v : Fin k := ⟨α, hαk⟩
        have huv : u ≠ v := fun heq ↦ by have := congrArg Fin.val heq; simp [u, v] at this; omega
        have hcoord : tOfTuple k (α + 1) (Fin.snoc h (k - 1)) u =
            tOfTuple k (α + 1) (Fin.snoc h (k - 1)) v := by
          have hu_lt : u.1 < α + 1 := by simp [u]
          have hv_lt : v.1 < α + 1 := by simp [v]
          simp only [tOfTuple_apply, dite_eq_left hu_lt, dite_eq_left hv_lt]
          have hcast : (⟨u.1, hu_lt⟩ : Fin (α + 1)) = j.castSucc := by ext; simp [u]
          have hlast : (⟨v.1, hv_lt⟩ : Fin (α + 1)) = Fin.last α := by ext; simp [v]
          rw [hcast, hlast]
          have hsn : Fin.snoc (α := fun _ ↦ ℕ) (⇑h) (k - 1) j.castSucc = h j := by simp
          have hsl : Fin.snoc (α := fun _ ↦ ℕ) (⇑h) (k - 1) (Fin.last α) = k - 1 := by simp
          rw [hsn, hsl, hj]
        rw [coeff_signedVandermonde_mul_eq_zero_of_eq (k := k) (α := α + 1) huv
          (Or.inl ⟨by simp [u], by simp [v]⟩) (by rw [map_pow, rename_sum_X]) hcoord]
        simp
    have hsum_idx :
        (2 : ℚ) * (∑ i : Fin α, if 1 ≤ h i then
            ((signedVandermonde ℤ k α * (∑ j : Fin k, X j) ^ (r - 1)).coeff
              (tOfTuple k α (Function.update h i (h i - 1))) : ℚ) else 0) =
          (2 : ℚ) ^ (r - (k - α)) * ∑ u ∈ L.filter (fun u ↦ 2 ≤ u ∧ u - 1 ∉ L),
            shiftedHookNumber (insert (u - 1) (L.erase u)) := by
      have hkill :
          (∑ i : Fin α, if 1 ≤ h i then
              ((signedVandermonde ℤ k α * (∑ j : Fin k, X j) ^ (r - 1)).coeff
                (tOfTuple k α (Function.update h i (h i - 1))) : ℚ) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin α ↦ 1 ≤ h i ∧ h i - 1 ∉ complementSet k L),
              ((signedVandermonde ℤ k α * (∑ j : Fin k, X j) ^ (r - 1)).coeff
                (tOfTuple k α (Function.update h i (h i - 1))) : ℚ) := by
        rw [← Finset.sum_filter_of_ne (p := fun i : Fin α ↦ 1 ≤ h i)
          (fun i _ hne ↦ by_contra fun hn ↦ hne (ite_eq_right hn)),
          ← Finset.sum_filter_of_ne (p := fun i : Fin α ↦ h i - 1 ∉ complementSet k L)]
        · rw [Finset.filter_filter]
          exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2.1
        · intro i hi hne
          by_contra hmem_not
          have hmem : h i - 1 ∈ complementSet k L := by simpa using hmem_not
          rw [ite_eq_left (Finset.mem_filter.mp hi).2] at hne
          have himg : h i - 1 ∈ Finset.image (⇑h) Finset.univ := by
            rw [Finset.image_orderEmbOfFin_univ]; exact hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
          have hij : i ≠ j := fun heq ↦ by subst heq; have := (Finset.mem_filter.mp hi).2; omega
          let u : Fin k := Fin.castLE hα i
          let v : Fin k := Fin.castLE hα j
          have huv : u ≠ v := fun heq ↦ hij (Fin.ext (by
            simpa [u, v] using congrArg Fin.val heq))
          have hcoord : tOfTuple k α (Function.update h i (h i - 1)) u =
              tOfTuple k α (Function.update h i (h i - 1)) v := by
            simp only [tOfTuple_apply, dite_eq_left i.isLt, dite_eq_left j.isLt, u, v,
              Fin.val_castLE]
            rw [show (⟨i.1, i.isLt⟩ : Fin α) = i from rfl,
              show (⟨j.1, j.isLt⟩ : Fin α) = j from rfl,
              Function.update_self, Function.update_of_ne hij.symm, hj]
          exact hne (by rw [coeff_signedVandermonde_mul_eq_zero_of_eq (k := k) (α := α) huv
            (Or.inl ⟨i.isLt, j.isLt⟩) (by rw [map_pow, rename_sum_X]) hcoord, Int.cast_zero])
      rw [hkill, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ k - h i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hle_k := hh i
        have hi_m := (mem_complementSet hL).mp (Finset.orderEmbOfFin_mem (complementSet k L) hH i)
        have hnot := hi.2.2; rw [mem_complementSet hL] at hnot; push Not at hnot
        have hu_m := hnot (by omega)
        rw [show k - (h i - 1) = k - h i + 1 by have := hi.2.1; omega] at hu_m
        exact Finset.mem_filter.mpr ⟨hu_m, by omega,
          by simpa [show k - h i + 1 - 1 = k - h i by omega] using hi_m.2⟩
      · intro i₁ _ i₂ _ heq
        have := hh i₁; have := hh i₂; exact h.injective (by omega)
      · intro u hu
        rw [Finset.mem_filter] at hu
        have huL := Finset.mem_Icc.mp (hL hu.1)
        have hm : k - (u - 1) ∈ complementSet k L := (mem_complementSet hL).mpr
          ⟨by omega, by simpa [show k - (k - (u - 1)) = u - 1 by omega] using hu.2.2⟩
        have himg : k - (u - 1) ∈ Finset.image h Finset.univ := by
          simpa [h] using (Finset.image_orderEmbOfFin_univ (complementSet k L) hH).symm ▸ hm
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩, by omega⟩
        rw [mem_complementSet hL]; push Not; intro _
        simpa [show k - (h i - 1) = u by omega] using hu.1
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hle_k := hh i
        have hi_pos : 1 ≤ h i := hi.2.1
        set u := k - h i + 1
        have hu_m : u ∈ L := by
          have hnot := hi.2.2; rw [mem_complementSet hL] at hnot; push Not at hnot
          have := hnot (by omega)
          rwa [show k - (h i - 1) = u by dsimp [u]; omega] at this
        have hu1_not : u - 1 ∉ L := by
          have hi_m := (mem_complementSet hL).mp
            (Finset.orderEmbOfFin_mem (complementSet k L) hH i)
          simpa [u, show k - h i + 1 - 1 = k - h i by omega] using hi_m.2
        let L_u := insert (u - 1) (L.erase u)
        have hu1_ne : u - 1 ∉ L.erase u := fun hm ↦ hu1_not (Finset.erase_subset _ _ hm)
        have hLu : L_u ⊆ Finset.Icc 1 k := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [Finset.mem_Icc]; dsimp [u]; omega
          · exact hL (Finset.erase_subset _ _ hx')
        have hc_u : #L_u = k - α := by
          rw [Finset.card_insert_of_notMem hu1_ne, Finset.card_erase_of_mem hu_m]; omega
        have hs_u : ∑ x ∈ L_u, x = r - 1 := by
          rw [Finset.sum_insert hu1_ne]; have := Finset.add_sum_erase L (fun x ↦ x) hu_m; omega
        have hH_u : #(complementSet k L_u) = α := card_complementSet hα hLu hc_u
        have hLu_eq : insert (k - h i) (L.erase (k - h i + 1)) = L_u := by
          simp only [L_u, u, show k - h i + 1 - 1 = k - h i by omega]
        have hH_u' : #(complementSet k (insert (k - h i) (L.erase (k - h i + 1)))) = α := by
          rw [hLu_eq]; exact hH_u
        have ht_u : tOfTuple k α (Function.update h i (h i - 1)) = tOfL k α L_u hH_u := by
          rw [tOfL, update_eq_orderEmbOfFin_replace hL hH i hi_pos hi.2.2 hH_u']
          have heq_set : ∀ (S₁ S₂ : Finset ℕ) (h₁ : #(complementSet k S₁) = α)
              (h₂ : #(complementSet k S₂) = α), S₁ = S₂ →
              ((complementSet k S₁).orderEmbOfFin h₁ : Fin α → ℕ) =
                (complementSet k S₂).orderEmbOfFin h₂ := by
            rintro S₁ _ h₁ h₂ rfl; rfl
          exact congrArg (tOfTuple k α) (heq_set _ _ hH_u' hH_u hLu_eq)
        rw [ht_u, ih (r - 1) (by omega) hα hLu hc_u hs_u hH_u]
        have hr_ge : k - α + 1 ≤ r := by
          have he_ge : k - α - 1 ≤ ∑ x ∈ L.erase u, x := by
            calc k - α - 1 = #(L.erase u) := by rw [Finset.card_erase_of_mem hu_m, hcard]
              _ = ∑ _ ∈ L.erase u, 1 := by simp
              _ ≤ ∑ x ∈ L.erase u, x := Finset.sum_le_sum fun x hx ↦
                  hL_pos x (Finset.erase_subset _ _ hx)
          have := Finset.add_sum_erase L (fun x ↦ x) hu_m
          have : 2 ≤ u := by dsimp [u]; omega
          omega
        rw [show r - (k - α) = (r - 1 - (k - α)) + 1 by omega, pow_succ']; ring
    have hrec_q := congrArg (Int.cast (R := ℚ)) (signedVandermonde_universal_recurrence hαk hr h hh)
    change ((signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r).coeff (tOfL k α L hH) : ℚ) = _
      at hrec_q
    push_cast at hrec_q
    rw [hrec_q, hmid, hsum_idx, shiftedHookNumber_recurrence hL_ne hL_pos, mul_add]
    by_cases h1 : 1 ∈ L
    · simp [h1]
    · simp [h1]

/-! ### Main shifted hook-length coefficient theorems -/

private lemma nat_div_two_cast_int (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) / 2 := by
  have hdvd : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have h2Z : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have h2Z' : 2 * ((n : ℤ) * ((n : ℤ) + 1) / 2) = (n : ℤ) * ((n : ℤ) + 1) :=
    Int.mul_ediv_cancel' ⟨((n * (n + 1) / 2 : ℕ) : ℤ), h2Z.symm⟩
  linarith

/-- **Shifted hook-length coefficient formula**: for `0 ≤ α ≤ k` and
`(k - α)(k - α + 1)/2 ≤ r ≤ k(k + 1)/2 - α(α + 1)/2`, there exist a `(k - α)`-element subset
`L ⊆ [1, k]` summing to `r`, a multi-index `t : Fin k →₀ ℕ` bounded by `t i < k` on `i < α` and
`t i < 2 * k` on `α ≤ i` of degree `k * (k - 1) - α * (α - 1) / 2 + r`, and a positive integer
`N ≥ 1` equal to `Nat.shiftedHookNumber L` whose prime divisors are at most `r`, such that
`coeff t (signedVandermonde ℤ k α * (∑ i, X i) ^ r) = 2 ^ (r - (k - α)) * N`. -/
theorem exists_coeff_signedVandermonde_mul_sum_pow_eq {k α r : ℕ} (hα : α ≤ k)
    (hr_lo : (k - α) * (k - α + 1) / 2 ≤ r)
    (hr_hi : r ≤ k * (k + 1) / 2 - α * (α + 1) / 2) :
    ∃ (L : Finset ℕ) (t : Fin k →₀ ℕ) (N : ℕ),
      L ⊆ Finset.Icc 1 k ∧ #L = k - α ∧ ∑ x ∈ L, x = r ∧
      (∀ i : Fin k, i.1 < α → t i < k) ∧
      (∀ i : Fin k, α ≤ i.1 → t i < 2 * k) ∧
      t.degree = (k * (k - 1) - α * (α - 1) / 2) + r ∧
      1 ≤ N ∧ (N : ℚ) = shiftedHookNumber L ∧
      (∀ p : ℕ, p.Prime → p ∣ N → p ≤ r) ∧
      (signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r).coeff t =
        2 ^ (r - (k - α)) * (N : ℤ) := by
  let q := k - α
  have hloZ : ((q : ℤ) * (q + 1) / 2) ≤ (r : ℤ) := by
    rw [← nat_div_two_cast_int q]; exact_mod_cast hr_lo
  have hhiZ : (r : ℤ) ≤ ((q : ℤ) * (2 * (k : ℤ) - q + 1) / 2) := by
    have hsub_nat : α * (α + 1) / 2 ≤ k * (k + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hα (Nat.add_le_add_right hα 1))
    have hmul : (q : ℤ) * (2 * (k : ℤ) - q + 1) =
        (k : ℤ) * ((k : ℤ) + 1) - (α : ℤ) * ((α : ℤ) + 1) := by
      rw [show (q : ℤ) = (k : ℤ) - α from Nat.cast_sub hα]; ring
    have h2 : ∀ n : ℕ, 2 * ((n : ℤ) * ((n : ℤ) + 1) / 2) = (n : ℤ) * ((n : ℤ) + 1) := fun n ↦ by
      have hdvd : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) + 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m : ℤ) * (2 * (m : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (m : ℤ) + 1) * ((m : ℤ) + 1), by push_cast; ring⟩
      exact Int.mul_ediv_cancel' hdvd
    have hk2 : 2 * (((k * (k + 1) / 2 : ℕ) : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
      rw [nat_div_two_cast_int]; exact h2 k
    have hα2 : 2 * (((α * (α + 1) / 2 : ℕ) : ℤ)) = (α : ℤ) * ((α : ℤ) + 1) := by
      rw [nat_div_two_cast_int]; exact h2 α
    have hq2 : 2 * (((q : ℤ) * (2 * (k : ℤ) - q + 1)) / 2) = (q : ℤ) * (2 * (k : ℤ) - q + 1) :=
      Int.mul_ediv_cancel' ⟨((k * (k + 1) / 2 : ℕ) : ℤ) - ((α * (α + 1) / 2 : ℕ) : ℤ), by
        linarith⟩
    have hq_nat : ((k * (k + 1) / 2 - α * (α + 1) / 2 : ℕ) : ℤ) =
        (q : ℤ) * (2 * (k : ℤ) - q + 1) / 2 := by
      rw [Nat.cast_sub hsub_nat]; linarith
    rw [← hq_nat]; exact_mod_cast hr_hi
  have hmem : (r : ℤ) ∈ PaperLib.Finset.subsetSumCard q (_root_.Finset.Icc (1 : ℤ) k) := by
    rw [PaperLib.Finset.subsetSumCard_Icc_one (Nat.sub_le k α), Finset.mem_Icc]
    exact ⟨hloZ, hhiZ⟩
  obtain ⟨B, hBIcc, hBcard, hBsum⟩ := PaperLib.Finset.mem_subsetSumCard.mp hmem
  let L := B.image Int.toNat
  have hB_nn : ∀ b ∈ B, 0 ≤ b := fun b hb ↦ by have := (Finset.mem_Icc.mp (hBIcc hb)).1; omega
  have hL : L ⊆ Finset.Icc 1 k := fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hBIcc hb); rw [Finset.mem_Icc]; omega
  have hL_card : #L = k - α := by
    rw [← show #B = k - α from hBcard]
    exact Finset.card_image_of_injOn fun a ha b hb hab ↦ by
      have := hB_nn a ha; have := hB_nn b hb; omega
  have hL_sum : ∑ x ∈ L, x = r := Nat.cast_injective <| by
    have hsum1 : ((∑ x ∈ L, x : ℕ) : ℤ) = ∑ b ∈ B, (b.toNat : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_image fun a ha b hb hab ↦ by
        have := hB_nn a ha; have := hB_nn b hb; omega
    have hsum2 : ∑ b ∈ B, (b.toNat : ℤ) = ∑ b ∈ B, b :=
      Finset.sum_congr rfl fun b hb ↦ Int.toNat_of_nonneg (hB_nn b hb)
    exact (hsum1.trans hsum2).trans hBsum |>.trans rfl
  have hH : #(complementSet k L) = α := card_complementSet hα hL hL_card
  have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hL hx)).1
  obtain ⟨N, hN_pos, hN_eq⟩ := exists_nat_eq_shiftedHookNumber r L hL_pos hL_sum
  have hprime := hL_sum ▸ prime_le_sum_of_nat_cast_eq_shiftedHookNumber hN_eq
  have hcoeff : (signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r).coeff (tOfL k α L hH) =
      2 ^ (r - (k - α)) * (N : ℤ) := Int.cast_injective (α := ℚ) <| by
    rw [coeff_tOfL_eq r hα hL hL_card hL_sum hH, ← hN_eq]; push_cast; rfl
  exact ⟨L, tOfL k α L hH, N, hL, hL_card, hL_sum,
    fun _ hi ↦ tOfL_lt_head hH hi, fun _ hi ↦ tOfL_lt_tail hH hi,
    by rw [degree_tOfL hα hL hL_card hH, hL_sum], hN_pos, hN_eq, hprime, hcoeff⟩

/-- Over any field `F` with `(2 : F) ≠ 0` and `(r.factorial : F) ≠ 0`, for `α ≤ k` and
`(k - α)(k - α + 1)/2 ≤ r ≤ k(k + 1)/2 - α(α + 1)/2`, the product
`signedVandermonde F k α * (∑ i, X i) ^ r` has a nonzero coefficient at some bounded multi-index
`t : Fin k →₀ ℕ` of degree `k * (k - 1) - α * (α - 1) / 2 + r`. -/
theorem exists_coeff_signedVandermonde_mul_sum_pow_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {k α r : ℕ} (hα : α ≤ k)
    (hr_lo : (k - α) * (k - α + 1) / 2 ≤ r)
    (hr_hi : r ≤ k * (k + 1) / 2 - α * (α + 1) / 2)
    (hr_fact : (r.factorial : F) ≠ 0) :
    ∃ t : Fin k →₀ ℕ,
      (∀ i : Fin k, i.1 < α → t i < k) ∧
      (∀ i : Fin k, α ≤ i.1 → t i < 2 * k) ∧
      t.degree = (k * (k - 1) - α * (α - 1) / 2) + r ∧
      (signedVandermonde F k α * (∑ i : Fin k, X i) ^ r).coeff t ≠ 0 := by
  obtain ⟨_, t, N, _, _, _, ht_head, ht_tail, hdeg, hN_pos, _, hprime, hcoeff⟩ :=
    exists_coeff_signedVandermonde_mul_sum_pow_eq hα hr_lo hr_hi
  have hN_ne : (N : F) ≠ 0 := by
    have haux : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ r) → (n : F) ≠ 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro hn hpn
        rcases eq_or_lt_of_le hn with rfl | hn1
        · simp
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        have hpfact : p ∣ r.factorial := hp.dvd_factorial.mpr (hpn p hp hpdvd)
        have hp_ne : (p : F) ≠ 0 := fun hp0 ↦ by
          obtain ⟨m, hm⟩ := hpfact
          exact hr_fact (by rw [hm, Nat.cast_mul, hp0, zero_mul])
        have hdiv_ne : ((n / p : ℕ) : F) ≠ 0 :=
          ihn (n / p) (Nat.div_lt_self (by omega) hp.one_lt)
            (Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos)
            fun q hq hqd ↦ hpn q hq (hqd.trans (Nat.div_dvd_of_dvd hpdvd))
        rw [← Nat.mul_div_cancel' hpdvd, Nat.cast_mul]
        exact mul_ne_zero hp_ne hdiv_ne
    exact haux N hN_pos hprime
  have hmap : signedVandermonde F k α * (∑ i : Fin k, X i : MvPolynomial (Fin k) F) ^ r =
      map (Int.castRingHom F)
        (signedVandermonde ℤ k α * (∑ i : Fin k, X i : MvPolynomial (Fin k) ℤ) ^ r) := by
    simp [map_signedVandermonde, map_sum, map_X]
  refine ⟨t, ht_head, ht_tail, hdeg, ?_⟩
  rw [hmap, coeff_map, hcoeff]
  simp only [map_mul, map_pow, map_ofNat, eq_intCast, Int.cast_natCast]
  exact mul_ne_zero (pow_ne_zero _ h2) hN_ne

/-- Concrete non-vacuity witness for `exists_coeff_signedVandermonde_mul_sum_pow_eq` and
`exists_coeff_signedVandermonde_mul_sum_pow_ne_zero` at `k = 3`, `α = 1`, `r = 4`, where
`L = {1, 3}`, `N = 2`, `t = (1, 4, 5)`, and the extracted coefficient equals `2 ^ (4 - 2) * 2 = 8`.
-/
private theorem signedVandermonde_witness_fin_three :
    let L : Finset ℕ := {1, 3}
    let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 4, 5]
    1 ≤ 3 ∧ (3 - 1) * (3 - 1 + 1) / 2 ≤ 4 ∧ 4 ≤ 3 * (3 + 1) / 2 - 1 * (1 + 1) / 2 ∧
      L ⊆ Finset.Icc 1 3 ∧ #L = 3 - 1 ∧ ∑ x ∈ L, x = 4 ∧
      (∀ i : Fin 3, i.1 < 1 → t i < 3) ∧ (∀ i : Fin 3, 1 ≤ i.1 → t i < 2 * 3) ∧
      t.degree = (3 * (3 - 1) - 1 * (1 - 1) / 2) + 4 ∧
      shiftedHookNumber L = (2 : ℚ) ∧
      (signedVandermonde ℤ 3 1 * (∑ i : Fin 3, X i) ^ 4).coeff t = 8 ∧
      (signedVandermonde ℚ 3 1 * (∑ i : Fin 3, X i) ^ 4).coeff t ≠ 0 := by
  let L : Finset ℕ := {1, 3}
  let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 4, 5]
  have hcs : complementSet 3 L = {1} := by decide
  have hH : #(complementSet 3 L) = 1 := by rw [hcs]; decide
  have ht_eq : t = tOfL 3 1 L hH := by
    have hemb : ⇑((complementSet 3 L).orderEmbOfFin hH) = ![1] :=
      (Finset.orderEmbOfFin_unique hH (fun i ↦ by fin_cases i; rw [hcs]; simp)
        (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _))).symm
    ext i; fin_cases i <;> simp [t, tOfL, hemb]
  have hhook : shiftedHookNumber L = (2 : ℚ) := by
    rw [shiftedHookNumber_def]
    have hsumL : ∑ x ∈ L, x = 4 := by decide
    have hprodL : ∏ x ∈ L, (x.factorial : ℚ) = 6 := by
      dsimp [L]; rw [Finset.prod_pair (by decide)]; norm_num [Nat.factorial]
    have hP : (L ×ˢ L).filter (fun p ↦ p.2 < p.1) = {(3, 1)} := by decide
    rw [hsumL, hprodL, hP, Finset.prod_singleton]; norm_num [Nat.factorial]
  have hcoeff_Z : (signedVandermonde ℤ 3 1 * (∑ i : Fin 3, X i) ^ 4).coeff t = 8 := by
    have hq := coeff_tOfL_eq 4 (by decide : 1 ≤ 3) (by decide : L ⊆ Finset.Icc 1 3)
      (by decide : #L = 3 - 1) (by decide : ∑ x ∈ L, x = 4) hH
    rw [← ht_eq, hhook] at hq
    exact Int.cast_injective (α := ℚ) (by simpa using hq.trans (by norm_num))
  have hcoeff_Q : (signedVandermonde ℚ 3 1 * (∑ i : Fin 3, X i) ^ 4).coeff t ≠ 0 := by
    have hmap : signedVandermonde ℚ 3 1 * (∑ i : Fin 3, X i : MvPolynomial (Fin 3) ℚ) ^ 4 =
        map (Int.castRingHom ℚ)
          (signedVandermonde ℤ 3 1 * (∑ i : Fin 3, X i : MvPolynomial (Fin 3) ℤ) ^ 4) := by
      simp [map_signedVandermonde, map_sum, map_X]
    rw [hmap, coeff_map, hcoeff_Z]; norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, hhook,
    hcoeff_Z, hcoeff_Q⟩
  · intro i hi; fin_cases i
    · dsimp [t]; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
  · intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · dsimp [t]; decide
    · dsimp [t]; decide
  · rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    decide

end MvPolynomial

end PaperLib
