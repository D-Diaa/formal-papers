/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graded Exterior Wedge Algebra Laws and Sorted Trace-Wedge Spanning

Building on `PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms`, this module proves
the graded exterior algebra laws for the alternating wedge product `altWedge` over char-zero
fields and reduces both `unitaryTraceSpan` and `orthogTraceSpan` to spans of strictly sorted
`Finset`-indexed odd trace wedges:

1. **Iterated Wedge and Alternatization Identity**: `listDeg`, `degFactProd`, `iterAltWedge`,
   `iterBlockProdML`, `alternatization_iterBlockProdML`, and `altWedge_mul_factorial_apply`.
2. **Graded Skew-Commutativity and Associativity**: `altWedge_comm`
   ($\beta \wedge \alpha = (-1)^{pq} \alpha \wedge \beta$) and `altWedge_assoc`
   ($(\alpha \wedge \beta) \wedge \gamma = \alpha \wedge (\beta \wedge \gamma)$).
3. **Odd-Degree Sorting Reduction and `Finset` Spanning**: `iterAltWedge_swap_head`,
   `iterAltWedge_dup_head`, `iterAltWedge_eq_zero_or_sort`, `unitaryTraceSpan_eq_finset_span`,
   and `orthogTraceSpan_eq_finset_span`.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra

/-! ### 1. Iterated Alternating Wedge and Alternatization Product Formula -/

/-- Total degree $\sum_{a \in L} d(a)$ of a generator weight list (`\label{def:br-awa-iter}`). -/
@[expose] def listDeg (d : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => d a + listDeg d L

/-- `listDeg` on the empty list is `0`. -/
theorem listDeg_nil (d : ℕ → ℕ) : listDeg d [] = 0 := rfl

/-- `listDeg` on a cons list adds the head degree. -/
theorem listDeg_cons (d : ℕ → ℕ) (a : ℕ) (L : List ℕ) :
    listDeg d (a :: L) = d a + listDeg d L := rfl

/-- Product of factorials $\prod_{a \in L} d(a)!$ (`\label{def:br-awa-iter}`). -/
@[expose] def degFactProd (d : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: L => (d a).factorial * degFactProd d L

/-- `degFactProd` on the empty list is `1`. -/
@[simp] theorem degFactProd_nil (d : ℕ → ℕ) : degFactProd d [] = 1 := rfl

/-- `degFactProd` on a cons list multiplies by `(d a)!`. -/
@[simp] theorem degFactProd_cons (d : ℕ → ℕ) (a : ℕ) (L : List ℕ) :
    degFactProd d (a :: L) = (d a).factorial * degFactProd d L := rfl

/-- Iterated `altWedge` of a family of scalar alternating forms along a list `L`
(`\label{def:br-awa-iter}`). -/
@[expose] def iterAltWedge {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (d : ℕ → ℕ) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) :
    (L : List ℕ) → E [⋀^Fin (listDeg d L)]→ₗ[K] K
  | [] => AlternatingMap.constOfIsEmpty K E (Fin 0) 1
  | a :: L => altWedge (d a) (listDeg d L) (f a) (iterAltWedge d f L)

/-- Unalternatized block product of a list of alternating forms (`\label{def:br-awa-iter}`). -/
@[expose] def iterBlockProdML {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (d : ℕ → ℕ) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) :
    (L : List ℕ) → (Fin (listDeg d L) → E) →ₘₗ[K] K
  | [] => (AlternatingMap.constOfIsEmpty K E (Fin 0) 1).toMultilinearMap
  | a :: L =>
      ((LinearMap.mul' K K).compMultilinearMap
        ((f a).toMultilinearMap.domCoprod (iterBlockProdML d f L))).domDomCongr finSumFinEquiv

theorem degFactProd_pos (d : ℕ → ℕ) (L : List ℕ) : 0 < degFactProd d L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons a L ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem listDeg_append (d : ℕ → ℕ) (L₁ L₂ : List ℕ) :
    listDeg d (L₁ ++ L₂) = listDeg d L₁ + listDeg d L₂ := by
  induction L₁ with
  | nil => simp [listDeg]
  | cons a L₁ ih => simp [listDeg, ih, Nat.add_assoc]

theorem oddTraceDeg_eq_listDeg (L : List ℕ) :
    oddTraceDeg L = listDeg (fun j ↦ 2 * j - 1) L := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    change (2 * a - 1) + oddTraceDeg r = (2 * a - 1) + listDeg (fun j ↦ 2 * j - 1) r
    rw [ih]

theorem realTraceDeg_eq_listDeg (L : List ℕ) :
    realTraceDeg L = listDeg (fun m ↦ 4 * m + 1) L := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    change (4 * a + 1) + realTraceDeg r = (4 * a + 1) + listDeg (fun m ↦ 4 * m + 1) r
    rw [ih]

/-- Evaluation of `iterBlockProdML` on a `cons` list (`\label{lem:br-awa-altwedge}`). -/
theorem iterBlockProdML_cons_apply {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (d : ℕ → ℕ) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) (a : ℕ) (L : List ℕ)
    (v : Fin (d a + listDeg d L) → E) :
    iterBlockProdML d f (a :: L) v =
      f a (fun i ↦ v (Fin.castAdd (listDeg d L) i)) *
        iterBlockProdML d f L (fun j ↦ v (Fin.natAdd (d a) j)) := rfl

/-- Alternatization of `iterBlockProdML` equals `(degFactProd d L) • iterAltWedge d f L`
(`\label{lem:br-awa-altwedge}`). -/
theorem alternatization_iterBlockProdML {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (d : ℕ → ℕ) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) (L : List ℕ) :
    MultilinearMap.alternatization (iterBlockProdML d f L) =
      degFactProd d L • iterAltWedge d f L := by
  induction L with
  | nil =>
    change MultilinearMap.alternatization
      (AlternatingMap.constOfIsEmpty K E (Fin 0) 1).toMultilinearMap =
      1 • AlternatingMap.constOfIsEmpty K E (Fin 0) 1
    rw [AlternatingMap.coe_alternatization, Fintype.card_fin, Nat.factorial_zero]; rfl
  | cons a L ih =>
    change MultilinearMap.alternatization
      (((LinearMap.mul' K K).compMultilinearMap
        ((f a).toMultilinearMap.domCoprod (iterBlockProdML d f L))).domDomCongr finSumFinEquiv) =
      ((d a).factorial * degFactProd d L) •
        altWedge (d a) (listDeg d L) (f a) (iterAltWedge d f L)
    rw [alternatization_mul_eq_altWedge, ih, AlternatingMap.coe_alternatization (f a)]
    simp only [Fintype.card_fin, map_nsmul, LinearMap.smul_apply, smul_smul]
    congr 1; exact Nat.mul_comm _ _

/-- Factorial-scaled full permutation expansion of `altWedge` (`\label{lem:br-awa-altwedge}`). -/
theorem altWedge_mul_factorial_apply {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {p q : ℕ} (α : E [⋀^Fin p]→ₗ[K] K) (β : E [⋀^Fin q]→ₗ[K] K) (v : Fin (p + q) → E) :
    ((p.factorial * q.factorial : ℕ) : K) * altWedge p q α β v =
      ∑ σ : Equiv.Perm (Fin (p + q)),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          (α (fun i ↦ v (σ (Fin.castAdd q i))) * β (fun j ↦ v (σ (Fin.natAdd p j)))) := by
  let M : (Fin (p + q) → E) →ₘₗ[K] K :=
    ((LinearMap.mul' K K).compMultilinearMap
      (α.toMultilinearMap.domCoprod β.toMultilinearMap)).domDomCongr finSumFinEquiv
  have halt : MultilinearMap.alternatization M = (p.factorial * q.factorial) • altWedge p q α β :=
    by
      rw [alternatization_mul_eq_altWedge, AlternatingMap.coe_alternatization α,
        AlternatingMap.coe_alternatization β]
      simp only [Fintype.card_fin, map_nsmul, LinearMap.smul_apply, smul_smul]
      congr 1; exact Nat.mul_comm _ _
  have hv := AlternatingMap.congr_fun halt.symm v
  simp only [smul_apply, nsmul_eq_mul, MultilinearMap.alternatization_def, sum_apply,
    Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply] at hv
  exact hv

/-! ### 2. Graded Skew-Commutativity and Associativity of `altWedge` -/

private def blockSwapPerm (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv)).trans
    (finCongr (add_comm q p))

/-- Explicit modular formula for powers of `finRotate` (`\label{prop:br-awa-laws}`). -/
theorem finRotate_pow_apply (n : ℕ) (hn : 0 < n) (k : ℕ) (x : Fin n) :
    ((finRotate n ^ k) x).1 = (x.1 + k) % n := by
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    change ((finRotate (m + 1) x : ℕ) + k) % (m + 1) = (x.1 + (k + 1)) % (m + 1)
    rw [coe_finRotate]; split_ifs with hx
    · subst hx; simp only [Fin.val_last, zero_add]
      rw [show m + (k + 1) = (m + 1) + k by omega, Nat.add_mod_left]
    · rw [Nat.add_assoc, Nat.add_comm 1 k]

private theorem blockSwapPerm_eq_finRotate_pow (p q : ℕ) :
    blockSwapPerm p q = finRotate (p + q) ^ q := by
  rcases Nat.eq_zero_or_pos (p + q) with h0 | hpos
  · ext x; exact False.elim (by have := x.2; omega)
  · ext x
    rw [finRotate_pow_apply (p + q) hpos q x]
    by_cases hx : x.1 < p
    · have h1 : x = Fin.castAdd q ⟨x.1, hx⟩ := Fin.ext rfl
      rw [h1]
      simp only [blockSwapPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 : x = Fin.natAdd p ⟨x.1 - p, by omega⟩ := Fin.ext (by simp; omega)
      rw [h1]
      simp only [blockSwapPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [show p + (x.1 - p) + q = (x.1 - p) + (p + q) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

private theorem sign_blockSwapPerm (p q : ℕ) :
    Equiv.Perm.sign (blockSwapPerm p q) = (-1 : ℤˣ) ^ (p * q) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h1 : blockSwapPerm 0 q = 1 := by
      ext x
      have hx : x = Fin.natAdd 0 (finCongr (zero_add q) x) := Fin.ext (by simp)
      rw [hx]
      simp only [blockSwapPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, finCongr_apply,
        Equiv.Perm.one_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, zero_add]
    rw [h1, map_one, zero_mul, pow_zero]
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [blockSwapPerm_eq_finRotate_pow]
    · rw [blockSwapPerm_eq_finRotate_pow, map_pow]
      have hrot : Equiv.Perm.sign (finRotate (p + q)) = (-1 : ℤˣ) ^ (p + q - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, p + q = m + 1 := ⟨p + q - 1, by omega⟩
        rw [hm, sign_finRotate, Nat.add_sub_cancel]
      rw [hrot, ← pow_mul]
      have hpar : (p + q - 1) * q = p * q + q * (q - 1) := by
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        have h1 : p + (r + 1) - 1 = p + r := by omega
        rw [h1, Nat.add_sub_cancel]; ring
      have hev : Even (q * (q - 1)) := by
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      rw [hpar, pow_add, hev.neg_one_pow, mul_one]

/-- **Graded Skew-Commutativity of `altWedge`**: over any characteristic-zero field `K`,
$\beta \wedge \alpha = (-1)^{pq} \alpha \wedge \beta$ (`\label{prop:br-awa-laws}`). -/
theorem altWedge_comm {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    {p q : ℕ} (α : E [⋀^Fin p]→ₗ[K] K) (β : E [⋀^Fin q]→ₗ[K] K) :
    (altWedge q p β α).domDomCongr (finCongr (add_comm q p)) =
      ((-1 : ℤˣ) ^ (p * q)) • altWedge p q α β := by
  ext v
  have hfac_ne : ((p.factorial * q.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)).ne'
  apply mul_left_cancel₀ hfac_ne
  rw [smul_apply, Units.smul_def, zsmul_eq_mul, mul_left_comm, altWedge_mul_factorial_apply,
    Finset.mul_sum, AlternatingMap.domDomCongr_apply,
    show p.factorial * q.factorial = q.factorial * p.factorial by ring,
    altWedge_mul_factorial_apply]
  let eC : Equiv.Perm (Fin (p + q)) ≃ Equiv.Perm (Fin (q + p)) :=
    Equiv.permCongr (finCongr (add_comm p q))
  let e : Equiv.Perm (Fin (p + q)) ≃ Equiv.Perm (Fin (q + p)) :=
    (Equiv.mulRight (blockSwapPerm p q)⁻¹).trans eC
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign : Equiv.Perm.sign (e σ) = (-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign σ := by
    have hinv : ((-1 : ℤˣ) ^ (p * q))⁻¹ = (-1 : ℤˣ) ^ (p * q) := by
      rw [← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 from inv_eq_iff_mul_eq_one.mpr (by decide)]
    simp only [e, eC, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.sign_permCongr, map_mul,
      map_inv, sign_blockSwapPerm, hinv, mul_comm]
  have hswap1 : ∀ j : Fin q,
      (blockSwapPerm p q)⁻¹ (finCongr (add_comm q p) (Fin.castAdd p j)) = Fin.natAdd p j := by
    intro j; apply (blockSwapPerm p q).injective
    change (blockSwapPerm p q * (blockSwapPerm p q)⁻¹) _ = _
    rw [mul_inv_cancel, Equiv.Perm.one_apply]
    simp only [blockSwapPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
  have hswap2 : ∀ i : Fin p,
      (blockSwapPerm p q)⁻¹ (finCongr (add_comm q p) (Fin.natAdd q i)) = Fin.castAdd q i := by
    intro i; apply (blockSwapPerm p q).injective
    change (blockSwapPerm p q * (blockSwapPerm p q)⁻¹) _ = _
    rw [mul_inv_cancel, Equiv.Perm.one_apply]
    simp only [blockSwapPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
  have hL : (fun j : Fin q ↦ (v ∘ finCongr (add_comm q p)) (e σ (Fin.castAdd p j))) =
      fun j : Fin q ↦ v (σ (Fin.natAdd p j)) := funext fun j ↦ by
    simp only [Function.comp_apply, e, eC, Equiv.trans_apply, Equiv.coe_mulRight,
      Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    have h1 : (finCongr (add_comm p q)).symm (Fin.castAdd p j) =
        finCongr (add_comm q p) (Fin.castAdd p j) := Fin.ext (by simp)
    rw [h1, hswap1]; congr 1
  have hR : (fun i : Fin p ↦ (v ∘ finCongr (add_comm q p)) (e σ (Fin.natAdd q i))) =
      fun i : Fin p ↦ v (σ (Fin.castAdd q i)) := funext fun i ↦ by
    simp only [Function.comp_apply, e, eC, Equiv.trans_apply, Equiv.coe_mulRight,
      Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    have h1 : (finCongr (add_comm p q)).symm (Fin.natAdd q i) =
        finCongr (add_comm q p) (Fin.natAdd q i) := Fin.ext (by simp)
    rw [h1, hswap2]; congr 1
  rw [hsign, hL, hR, Units.val_mul, Int.cast_mul]; ring

/-- **Associativity of `altWedge`**: over any characteristic-zero field `K`,
$(\alpha \wedge \beta) \wedge \gamma = \alpha \wedge (\beta \wedge \gamma)$
(`\label{prop:br-awa-laws}`). -/
theorem altWedge_assoc {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    {p q r : ℕ} (α : E [⋀^Fin p]→ₗ[K] K) (β : E [⋀^Fin q]→ₗ[K] K) (γ : E [⋀^Fin r]→ₗ[K] K) :
    (altWedge (p + q) r (altWedge p q α β) γ).domDomCongr (finCongr (add_assoc p q r)) =
      altWedge p (q + r) α (altWedge q r β γ) := by
  let M₁ : (Fin (p + q) → E) →ₘₗ[K] K :=
    ((LinearMap.mul' K K).compMultilinearMap
      (α.toMultilinearMap.domCoprod β.toMultilinearMap)).domDomCongr finSumFinEquiv
  let M₂ : (Fin (q + r) → E) →ₘₗ[K] K :=
    ((LinearMap.mul' K K).compMultilinearMap
      (β.toMultilinearMap.domCoprod γ.toMultilinearMap)).domDomCongr finSumFinEquiv
  let T₁ : (Fin (p + q + r) → E) →ₘₗ[K] K :=
    ((LinearMap.mul' K K).compMultilinearMap
      (M₁.domCoprod γ.toMultilinearMap)).domDomCongr finSumFinEquiv
  let T₂ : (Fin (p + (q + r)) → E) →ₘₗ[K] K :=
    ((LinearMap.mul' K K).compMultilinearMap
      (α.toMultilinearMap.domCoprod M₂)).domDomCongr finSumFinEquiv
  have hT_eq : T₁.domDomCongr (finCongr (add_assoc p q r)) = T₂ := by
    ext v
    simp only [T₁, T₂, M₁, M₂, MultilinearMap.domDomCongr_apply,
      LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply,
      AlternatingMap.coe_multilinearMap]
    have h1 : (fun i : Fin p ↦
        v (finCongr (add_assoc p q r) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i)))))) =
        fun i : Fin p ↦ v (finSumFinEquiv (Sum.inl i)) :=
      funext fun i ↦ congrArg v (Fin.ext (by simp))
    have h2 : (fun j : Fin q ↦
        v (finCongr (add_assoc p q r) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j)))))) =
        fun j : Fin q ↦ v (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl j)))) :=
      funext fun j ↦ congrArg v (Fin.ext (by simp))
    have h3 : (fun k : Fin r ↦
        v (finCongr (add_assoc p q r) (finSumFinEquiv (Sum.inr k)))) =
        fun k : Fin r ↦ v (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr k)))) :=
      funext fun k ↦ congrArg v (Fin.ext (by simp [Nat.add_assoc]))
    rw [h1, h2, h3, mul_assoc]
  have hL : MultilinearMap.alternatization T₁ =
      (p.factorial * q.factorial * r.factorial) • altWedge (p + q) r (altWedge p q α β) γ := by
    rw [show T₁ = ((LinearMap.mul' K K).compMultilinearMap
        (M₁.domCoprod γ.toMultilinearMap)).domDomCongr finSumFinEquiv from rfl,
      alternatization_mul_eq_altWedge, alternatization_mul_eq_altWedge,
      AlternatingMap.coe_alternatization α, AlternatingMap.coe_alternatization β,
      AlternatingMap.coe_alternatization γ]
    simp only [Fintype.card_fin, map_nsmul, LinearMap.smul_apply, smul_smul]
    congr 1; ring
  have hR : MultilinearMap.alternatization T₂ =
      (p.factorial * q.factorial * r.factorial) • altWedge p (q + r) α (altWedge q r β γ) := by
    rw [show T₂ = ((LinearMap.mul' K K).compMultilinearMap
        (α.toMultilinearMap.domCoprod M₂)).domDomCongr finSumFinEquiv from rfl,
      alternatization_mul_eq_altWedge, alternatization_mul_eq_altWedge,
      AlternatingMap.coe_alternatization α, AlternatingMap.coe_alternatization β,
      AlternatingMap.coe_alternatization γ]
    simp only [Fintype.card_fin, map_nsmul, LinearMap.smul_apply, smul_smul]
    congr 1; ring
  have hdom : (MultilinearMap.alternatization T₁).domDomCongr (finCongr (add_assoc p q r)) =
      MultilinearMap.alternatization (T₁.domDomCongr (finCongr (add_assoc p q r))) := by
    ext v
    simp only [AlternatingMap.domDomCongr_apply, MultilinearMap.alternatization_def, sum_apply,
      smul_apply, MultilinearMap.domDomCongr_apply, Function.comp_apply]
    let eP := Equiv.permCongr (finCongr (add_assoc p q r))
    rw [← eP.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
  have hsc : (p.factorial * q.factorial * r.factorial) •
      (altWedge (p + q) r (altWedge p q α β) γ).domDomCongr (finCongr (add_assoc p q r)) =
      (p.factorial * q.factorial * r.factorial) • altWedge p (q + r) α (altWedge q r β γ) := by
    rw [← hR, ← hT_eq, ← hdom, hL]; ext v; simp
  have hne : ((p.factorial * q.factorial * r.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q))
      (Nat.factorial_pos r)).ne'
  ext v
  have hv := AlternatingMap.congr_fun hsc v
  simp only [smul_apply, nsmul_eq_mul] at hv
  exact mul_left_cancel₀ hne hv

/-! ### 3. Odd-Degree Sorting Reduction and Sorted `Finset` Spanning -/

private theorem altWedge_domDomCongr_right {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (α : E [⋀^Fin p]→ₗ[K] K) (β : E [⋀^Fin q₁]→ₗ[K] K) :
    altWedge p q₂ α (β.domDomCongr (finCongr hq)) =
      (altWedge p q₁ α β).domDomCongr (finCongr (congrArg (p + ·) hq)) := by
  subst hq; ext v; rfl

private theorem altWedge_domDomCongr_left {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {p₁ p₂ q : ℕ} (hp : p₁ = p₂) (α : E [⋀^Fin p₁]→ₗ[K] K) (β : E [⋀^Fin q]→ₗ[K] K) :
    altWedge p₂ q (α.domDomCongr (finCongr hp)) β =
      (altWedge p₁ q α β).domDomCongr (finCongr (congrArg (· + q) hp)) := by
  subst hp; ext v; rfl

private theorem iterAltWedge_eq_cast {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (d : ℕ → ℕ) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) {L₁ L₂ : List ℕ} (h : L₁ = L₂) :
    (iterAltWedge d f L₁).domDomCongr (finCongr (congrArg (listDeg d) h)) =
      iterAltWedge d f L₂ := by
  subst h; ext v; rfl

/-- Adjacent transposition of two odd-degree factors negates `iterAltWedge`
(`\label{prop:br-awa-laws}`). -/
theorem iterAltWedge_swap_head {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    {d : ℕ → ℕ} (hd : ∀ a, Odd (d a)) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) (a b : ℕ) (L : List ℕ) :
    (iterAltWedge d f (b :: a :: L)).domDomCongr
        (finCongr (show listDeg d (b :: a :: L) = listDeg d (a :: b :: L) by
          simp [listDeg, Nat.add_left_comm])) =
      -(iterAltWedge d f (a :: b :: L)) := by
  have hba : d b + d a = d a + d b := add_comm _ _
  have hodd : Odd (d a * d b) := (hd a).mul (hd b)
  have hcomm := altWedge_comm (f a) (f b)
  rw [hodd.neg_one_pow, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] at hcomm
  have h1 := altWedge_assoc (f b) (f a) (iterAltWedge d f L)
  have h2 := altWedge_assoc (f a) (f b) (iterAltWedge d f L)
  ext v
  change altWedge (d b) (d a + listDeg d L) (f b)
      (altWedge (d a) (listDeg d L) (f a) (iterAltWedge d f L))
      (v ∘ finCongr (show listDeg d (b :: a :: L) = listDeg d (a :: b :: L) by
        simp [listDeg, Nat.add_left_comm])) =
    -(altWedge (d a) (d b + listDeg d L) (f a)
      (altWedge (d b) (listDeg d L) (f b) (iterAltWedge d f L)) v)
  have hv1 := AlternatingMap.congr_fun h1
    (v ∘ finCongr (show listDeg d (b :: a :: L) = listDeg d (a :: b :: L) by
      simp [listDeg, Nat.add_left_comm]))
  have hv2 := AlternatingMap.congr_fun h2 v
  simp only [AlternatingMap.domDomCongr_apply] at hv1 hv2
  rw [← hv1, ← hv2]
  have hleft := altWedge_domDomCongr_left hba (altWedge (d b) (d a) (f b) (f a))
    (iterAltWedge d f L)
  have hneg : altWedge (d a + d b) (listDeg d L)
      ((altWedge (d b) (d a) (f b) (f a)).domDomCongr (finCongr hba)) (iterAltWedge d f L) =
      -(altWedge (d a + d b) (listDeg d L) (altWedge (d a) (d b) (f a) (f b))
        (iterAltWedge d f L)) := by
    rw [hcomm, map_neg, LinearMap.neg_apply]
  have h3' := AlternatingMap.congr_fun (hleft.symm.trans hneg)
    (v ∘ finCongr (add_assoc (d a) (d b) (listDeg d L)))
  simp only [AlternatingMap.domDomCongr_apply, _root_.neg_apply] at h3'
  change altWedge (d b + d a) (listDeg d L) (altWedge (d b) (d a) (f b) (f a))
      (iterAltWedge d f L)
      ((v ∘ finCongr (show listDeg d (b :: a :: L) = listDeg d (a :: b :: L) by
        simp [listDeg, Nat.add_left_comm])) ∘ finCongr (add_assoc (d b) (d a) (listDeg d L))) =
    -(altWedge (d a + d b) (listDeg d L) (altWedge (d a) (d b) (f a) (f b))
      (iterAltWedge d f L) (v ∘ finCongr (add_assoc (d a) (d b) (listDeg d L))))
  rw [← h3']; congr 1

/-- Duplicate head element annihilates `iterAltWedge` in odd degrees
(`\label{prop:br-awa-laws}`). -/
theorem iterAltWedge_dup_head {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    {d : ℕ → ℕ} (hd : ∀ a, Odd (d a)) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K) (a : ℕ) (L : List ℕ) :
    iterAltWedge d f (a :: a :: L) = 0 := by
  have h := iterAltWedge_swap_head hd f a a L
  ext v
  have hv := AlternatingMap.congr_fun h v
  simp only [AlternatingMap.domDomCongr_apply, finCongr_refl, Equiv.coe_refl,
    Function.comp_id, _root_.neg_apply] at hv
  have h2 : (2 : K) * iterAltWedge d f (a :: a :: L) v = 0 := by
    calc (2 : K) * iterAltWedge d f (a :: a :: L) v
        = iterAltWedge d f (a :: a :: L) v + iterAltWedge d f (a :: a :: L) v := two_mul _
      _ = -(iterAltWedge d f (a :: a :: L) v) + iterAltWedge d f (a :: a :: L) v := by
            conv_lhs => arg 1; rw [hv]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem iterAltWedge_insert_sorted {K E : Type*} [Field K] [CharZero K] [AddCommGroup E]
    [Module K E] {d : ℕ → ℕ} (hd : ∀ a, Odd (d a)) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K)
    (a : ℕ) : ∀ (S : Finset ℕ),
      (a ∈ S → iterAltWedge d f (a :: S.sort (· ≤ ·)) = 0) ∧
      (a ∉ S → ∃ (ε : ℤˣ) (h : listDeg d ((insert a S).sort (· ≤ ·)) =
          listDeg d (a :: S.sort (· ≤ ·))),
        iterAltWedge d f (a :: S.sort (· ≤ ·)) =
          ε • (iterAltWedge d f ((insert a S).sort (· ≤ ·))).domDomCongr (finCongr h)) := by
  intro S
  have hgen : ∀ (L : List ℕ), L.Pairwise (· < ·) →
      (a ∈ L → iterAltWedge d f (a :: L) = 0) ∧
      (a ∉ L → ∃ (L' : List ℕ), L'.Pairwise (· < ·) ∧ (∀ x, x ∈ L' ↔ x = a ∨ x ∈ L) ∧
        ∃ (ε : ℤˣ) (h : listDeg d L' = listDeg d (a :: L)),
          iterAltWedge d f (a :: L) = ε • (iterAltWedge d f L').domDomCongr (finCongr h)) := by
    intro L; induction L with
    | nil =>
      intro _
      exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨[a], List.pairwise_singleton _ _, fun x ↦ by simp,
        1, rfl, by ext v; simp⟩⟩
    | cons b rest ih =>
      intro hpw
      obtain ⟨hb_lt, hrest_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨ih_in, ih_out⟩ := ih hrest_pw
      constructor
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha_rest
        · exact iterAltWedge_dup_head hd f a rest
        · have hsw := iterAltWedge_swap_head hd f a b rest
          have h0 : iterAltWedge d f (b :: a :: rest) = 0 := by
            rw [iterAltWedge, ih_in ha_rest, map_zero]; rfl
          rw [h0] at hsw
          have hneg : -(iterAltWedge d f (a :: b :: rest)) = 0 := by
            rw [← hsw]; ext v; simp
          exact neg_eq_zero.mp hneg
      · intro ha
        have hab : a ≠ b := fun h ↦ ha (List.mem_cons.mpr (Or.inl h))
        have ha_rest : a ∉ rest := fun h ↦ ha (List.mem_cons.mpr (Or.inr h))
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨a :: b :: rest, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpw⟩,
            fun _ ↦ List.mem_cons, 1, rfl, by ext v; simp⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlt
          · exact lt_trans hlt (hb_lt x hx')
        · obtain ⟨L', hL'_pw, hL'_mem, ε, hdeg, heq⟩ := ih_out ha_rest
          have hpw' : (b :: L').Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun x hx ↦ by
            rcases (hL'_mem x).mp hx with rfl | hx'
            · exact hgt
            · exact hb_lt x hx', hL'_pw⟩
          have hdeg' : listDeg d (b :: L') = listDeg d (a :: b :: rest) := by
            simp only [listDeg, hdeg]; omega
          refine ⟨b :: L', hpw', fun x ↦ by
            simp only [List.mem_cons, hL'_mem]; tauto, -ε, hdeg', ?_⟩
          have hsw := iterAltWedge_swap_head hd f a b rest
          have hcon : iterAltWedge d f (b :: a :: rest) =
              ε • (iterAltWedge d f (b :: L')).domDomCongr
                (finCongr (congrArg (d b + ·) hdeg)) := by
            rw [iterAltWedge, heq, Units.smul_def, map_zsmul, altWedge_domDomCongr_right,
              ← Units.smul_def]; rfl
          ext v
          have hv := AlternatingMap.congr_fun hsw v
          simp only [AlternatingMap.domDomCongr_apply, _root_.neg_apply] at hv
          have hv2 : iterAltWedge d f (a :: b :: rest) v =
              -(iterAltWedge d f (b :: a :: rest)
                (v ∘ finCongr (show listDeg d (b :: a :: rest) = listDeg d (a :: b :: rest) by
                  simp [listDeg, Nat.add_left_comm]))) := by
            rw [hv, neg_neg]
          rw [hv2, hcon]
          change -((ε : ℤ) • iterAltWedge d f (b :: L')
              ((v ∘ finCongr (show listDeg d (b :: a :: rest) = listDeg d (a :: b :: rest) by
                simp [listDeg, Nat.add_left_comm])) ∘
                finCongr (congrArg (d b + ·) hdeg))) =
            ((-ε : ℤˣ) : ℤ) • iterAltWedge d f (b :: L') (v ∘ finCongr hdeg')
          simp only [Units.val_neg, zsmul_eq_mul, Int.cast_neg, neg_mul]
          congr 2
  have hpwS : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    have h1 := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
        (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij)))
  obtain ⟨hin, hout⟩ := hgen (S.sort (· ≤ ·)) hpwS
  refine ⟨fun h ↦ hin ((Finset.mem_sort (· ≤ ·)).mpr h), fun h ↦ ?_⟩
  obtain ⟨L', hL'_pw, hL'_mem, ε, hdeg, heq⟩ := hout (by simpa [Finset.mem_sort] using h)
  have hsort_eq : L' = (insert a S).sort (· ≤ ·) := by
    have hnd1 : L'.Nodup := hL'_pw.imp ne_of_lt
    have hnd2 : ((insert a S).sort (· ≤ ·)).Nodup := (insert a S).sort_nodup (· ≤ ·)
    have hle1 : L'.Pairwise (· ≤ ·) := hL'_pw.imp le_of_lt
    have hle2 : ((insert a S).sort (· ≤ ·)).Pairwise (· ≤ ·) := (insert a S).pairwise_sort (· ≤ ·)
    have hperm : L'.Perm ((insert a S).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ by
        rw [hL'_mem, Finset.mem_sort, Finset.mem_sort, Finset.mem_insert]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hle1 hle2
  subst hsort_eq; exact ⟨ε, hdeg, heq⟩

/-- **Sorting Reduction for Odd-Degree `iterAltWedge`**: every `iterAltWedge` of odd-degree forms
either vanishes (when `L` has a repeated entry) or equals $\pm$ the sorted `Finset` wedge
(`\label{thm:br-awa-sort}`). -/
theorem iterAltWedge_eq_zero_or_sort {K E : Type*} [Field K] [CharZero K] [AddCommGroup E]
    [Module K E] {d : ℕ → ℕ} (hd : ∀ a, Odd (d a)) (f : ∀ a, E [⋀^Fin (d a)]→ₗ[K] K)
    (L : List ℕ) :
    iterAltWedge d f L = 0 ∨
      ∃ (ε : ℤˣ) (h : listDeg d (L.toFinset.sort (· ≤ ·)) = listDeg d L),
        iterAltWedge d f L =
          ε • (iterAltWedge d f (L.toFinset.sort (· ≤ ·))).domDomCongr (finCongr h) := by
  induction L with
  | nil =>
    refine Or.inr ⟨1, by simp [listDeg], ?_⟩
    ext v
    have hs : (∅ : Finset ℕ).sort (· ≤ ·) = [] := Finset.sort_empty (· ≤ ·)
    simp only [one_smul, AlternatingMap.domDomCongr_apply]
    have hcast := iterAltWedge_eq_cast d f hs
    have hv := AlternatingMap.congr_fun hcast v
    simp only [AlternatingMap.domDomCongr_apply] at hv
    rw [← hv]
    exact congrArg (iterAltWedge d f _)
      (funext fun t ↦ Fin.elim0 (finCongr (by simp [hs, listDeg]) t))
  | cons a rest ih =>
    rcases ih with h0 | ⟨ε, hdeg, heq⟩
    · left; rw [iterAltWedge, h0, map_zero]; rfl
    · have hcon : iterAltWedge d f (a :: rest) =
          ε • (iterAltWedge d f (a :: rest.toFinset.sort (· ≤ ·))).domDomCongr
            (finCongr (congrArg (d a + ·) hdeg)) := by
        rw [iterAltWedge, heq, Units.smul_def, map_zsmul, altWedge_domDomCongr_right,
          ← Units.smul_def]; rfl
      by_cases ha : a ∈ rest.toFinset
      · left
        rw [hcon, (iterAltWedge_insert_sorted hd f a rest.toFinset).1 ha]
        ext v
        change (ε : ℤ) • (0 : K) = 0
        simp
      · right
        obtain ⟨ε', hdeg', heq'⟩ := (iterAltWedge_insert_sorted hd f a rest.toFinset).2 ha
        have hfs : (insert a rest.toFinset).sort (· ≤ ·) = (a :: rest).toFinset.sort (· ≤ ·) := by
          rw [List.toFinset_cons]
        have htot : listDeg d ((a :: rest).toFinset.sort (· ≤ ·)) = listDeg d (a :: rest) := by
          rw [← hfs, hdeg']; exact congrArg (d a + ·) hdeg
        refine ⟨ε * ε', htot, ?_⟩
        have hcast := iterAltWedge_eq_cast d f hfs
        ext v
        have hv1 := AlternatingMap.congr_fun hcon v
        rw [hv1]
        change (ε : ℤ) • iterAltWedge d f (a :: rest.toFinset.sort (· ≤ ·))
            (v ∘ finCongr (congrArg (d a + ·) hdeg)) =
          ((ε * ε' : ℤˣ) : ℤ) • iterAltWedge d f ((a :: rest).toFinset.sort (· ≤ ·))
            (v ∘ finCongr htot)
        rw [heq']
        change (ε : ℤ) • ((ε' : ℤ) • iterAltWedge d f ((insert a rest.toFinset).sort (· ≤ ·))
            ((v ∘ finCongr (congrArg (d a + ·) hdeg)) ∘ finCongr hdeg')) = _
        simp only [Units.val_mul, zsmul_eq_mul, Int.cast_mul, mul_assoc]
        congr 1; congr 1
        have hv2 := AlternatingMap.congr_fun hcast (v ∘ finCongr htot)
        simp only [AlternatingMap.domDomCongr_apply] at hv2
        rw [← hv2]
        exact congrArg (iterAltWedge d f _)
          (funext fun t ↦ congrArg v (Fin.ext rfl))

theorem listDeg_sort_eq_sum (d : ℕ → ℕ) (S : Finset ℕ) :
    listDeg d (S.sort (· ≤ ·)) = ∑ a ∈ S, d a := by
  have h1 : ∀ L : List ℕ, listDeg d L = (L.map d).sum := fun L ↦ by
    induction L with | nil => rfl | cons a r ih => simp [listDeg, ih]
  have hperm : (S.sort (· ≤ ·)).Perm S.toList :=
    (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) S.nodup_toList).mpr fun x ↦ by
      simp [Finset.mem_sort]
  rw [h1, (hperm.map d).sum_eq]
  have hcoe : (S.toList : Multiset ℕ) = S.1 := S.coe_toList
  change (S.toList.map d).sum = (S.1.map d).sum
  rw [← hcoe, Multiset.map_coe, Multiset.sum_coe]

/-- Sorted `Finset` index type for unitary odd trace wedges of degree `q` on `SL_N(ℂ)`
(`\label{def:br-awa-indices}`). -/
@[expose] def UnitaryWedgeIndex (N q : ℕ) : Type :=
  { S : Finset ℕ // (∀ j ∈ S, 2 ≤ j ∧ j ≤ N) ∧ (∑ j ∈ S, (2 * j - 1)) = q }

/-- Sorted `Finset` index type for orthogonal odd trace wedges of degree `q` on `SL_N(ℝ)`
(`\label{def:br-awa-indices}`). -/
@[expose] def OrthogWedgeIndex (N q : ℕ) : Type :=
  { S : Finset ℕ // (∀ m ∈ S, 1 ≤ m ∧ 4 * m + 1 ≤ N) ∧ (∑ m ∈ S, (4 * m + 1)) = q }

/-- Canonical sorted unitary trace wedge indexed by `S : UnitaryWedgeIndex N q`
(`\label{def:br-awa-indices}`). -/
@[expose] def unitaryWedgeBasisVec (N q : ℕ) (S : UnitaryWedgeIndex N q) :
    hermCartanSpace N [⋀^Fin q]→ₗ[ℝ] ℝ :=
  (hermTraceWedge N (S.1.sort (· ≤ ·))).domDomCongr
    (finCongr ((oddTraceDeg_eq_listDeg _).trans
      ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2)))

/-- Canonical sorted real orthogonal trace wedge indexed by `S : OrthogWedgeIndex N q`
(`\label{def:br-awa-indices}`). -/
@[expose] def orthogWedgeBasisVec (N q : ℕ) (S : OrthogWedgeIndex N q) :
    compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ :=
  (realTraceWedge N (S.1.sort (· ≤ ·))).domDomCongr
    (finCongr ((realTraceDeg_eq_listDeg _).trans
      ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S.1).trans S.2.2)))

theorem realTraceWedge_eq_iterAltWedge (N : ℕ) (L : List ℕ) :
    (realTraceWedge N L).domDomCongr (finCongr (realTraceDeg_eq_listDeg L)) =
      iterAltWedge (fun m ↦ 4 * m + 1) (fun m ↦ realTraceSubspace N (4 * m + 1)) L := by
  induction L with
  | nil => ext _; rfl
  | cons a r ih =>
    rw [iterAltWedge, ← ih, altWedge_domDomCongr_right]
    ext v; rfl

/-- `unitaryTraceSpan N q` is spanned by the strictly sorted `Finset` wedges
`unitaryWedgeBasisVec N q` (`\label{thm:br-awa-sort}`). -/
theorem unitaryTraceSpan_eq_finset_span (N q : ℕ) :
    unitaryTraceSpan N q = Submodule.span ℝ (Set.range (unitaryWedgeBasisVec N q)) := by
  refine le_antisymm ?_ ?_
  · change Submodule.span ℝ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨L, hq, hL, rfl⟩
    let d : ℕ → ℕ := fun j ↦ if 2 ≤ j then 2 * j - 1 else 1
    have hd_odd : ∀ j, Odd (d j) := fun j ↦ by
      dsimp only [d]; split_ifs with h
      · exact ⟨j - 1, by omega⟩
      · exact ⟨0, rfl⟩
    have hdeg_eq : ∀ M : List ℕ, (∀ j ∈ M, 2 ≤ j) → oddTraceDeg M = listDeg d M := by
      intro M; induction M with
      | nil => intro _; rfl
      | cons a r ih =>
        intro hM
        change (2 * a - 1) + oddTraceDeg r = d a + listDeg d r
        rw [ih fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)]
        simp [d, hM a List.mem_cons_self]
    let f : ∀ j, hermCartanSpace N [⋀^Fin (d j)]→ₗ[ℝ] ℝ := fun j ↦
      if h : 2 ≤ j then (hermTraceSubspace N j).domDomCongr (finCongr (by simp [d, h]))
      else 0
    have hwedge_eq : ∀ (M : List ℕ) (hM : ∀ j ∈ M, 2 ≤ j),
        (hermTraceWedge N M).domDomCongr (finCongr (hdeg_eq M hM)) = iterAltWedge d f M := by
      intro M; induction M with
      | nil => intro _; ext _; rfl
      | cons a r ih =>
        intro hM
        have ha : 2 ≤ a := hM a List.mem_cons_self
        have hr : ∀ x ∈ r, 2 ≤ x := fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)
        have h1 : f a = (hermTraceSubspace N a).domDomCongr (finCongr (by simp [d, ha])) := by
          simp [f, ha]
        rw [iterAltWedge, h1, ← ih hr, altWedge_domDomCongr_left, altWedge_domDomCongr_right]
        ext v
        exact congrArg (altWedge _ _ _ _)
          (funext fun t ↦ congrArg v (Fin.ext rfl))
    have hL2 : ∀ j ∈ L, 2 ≤ j := fun j hj ↦ (hL j hj).1
    have hS2 : ∀ j ∈ L.toFinset.sort (· ≤ ·), 2 ≤ j := fun j hj ↦
      hL2 j (List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hj))
    rcases iterAltWedge_eq_zero_or_sort hd_odd f L with h0 | ⟨ε, hdeg_s, heq⟩
    · have hzero : hermTraceWedge N L = 0 := by
        ext v
        have hv := AlternatingMap.congr_fun (hwedge_eq L hL2) (v ∘ finCongr (hdeg_eq L hL2).symm)
        simp only [h0, AlternatingMap.domDomCongr_apply, zero_apply] at hv
        convert hv using 2; ext t; simp
      rw [show (hermTraceWedge N L).domDomCongr (finCongr hq) = 0 by rw [hzero]; ext; simp]
      exact Submodule.zero_mem _
    · have hsum_q : ∑ j ∈ L.toFinset, (2 * j - 1) = q := by
        have h1 := listDeg_sort_eq_sum d L.toFinset
        have h2 : ∑ j ∈ L.toFinset, d j = ∑ j ∈ L.toFinset, (2 * j - 1) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [d, hL2 j (List.mem_toFinset.mp hj)]
        rw [← h2, ← h1, hdeg_s, ← hdeg_eq L hL2, hq]
      let idx : UnitaryWedgeIndex N q :=
        ⟨L.toFinset, fun j hj ↦ hL j (List.mem_toFinset.mp hj), hsum_q⟩
      have hvec : (hermTraceWedge N L).domDomCongr (finCongr hq) =
          (ε : ℤ) • unitaryWedgeBasisVec N q idx := by
        ext v
        have hq_d : listDeg d L = q := (hdeg_eq L hL2).symm.trans hq
        have hs_d : listDeg d (L.toFinset.sort (· ≤ ·)) = q := hdeg_s.trans hq_d
        have hv1 := AlternatingMap.congr_fun ((hwedge_eq L hL2).trans heq) (v ∘ finCongr hq_d)
        have hv2 := AlternatingMap.congr_fun (hwedge_eq (L.toFinset.sort (· ≤ ·)) hS2)
          (v ∘ finCongr hs_d)
        simp only [AlternatingMap.domDomCongr_apply, smul_apply, Units.smul_def] at hv1 hv2 ⊢
        have harg1 : (v ∘ finCongr hq_d) ∘ finCongr (hdeg_eq L hL2) = v ∘ finCongr hq :=
          funext fun t ↦ congrArg v (Fin.ext (by simp))
        rw [harg1] at hv1
        rw [hv1]
        have harg2 : (v ∘ finCongr hq_d) ∘ finCongr hdeg_s = v ∘ finCongr hs_d :=
          funext fun t ↦ congrArg v (Fin.ext (by simp))
        rw [harg2, ← hv2]
        congr 1
      rw [hvec, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨S, rfl⟩
    exact Submodule.subset_span ⟨S.1.sort (· ≤ ·),
      (oddTraceDeg_eq_listDeg _).trans ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2),
      fun j hj ↦ S.2.1 j ((Finset.mem_sort (· ≤ ·)).mp hj), rfl⟩

/-- `orthogTraceSpan N q` is spanned by the strictly sorted `Finset` wedges
`orthogWedgeBasisVec N q` (`\label{thm:br-awa-sort}`). -/
theorem orthogTraceSpan_eq_finset_span (N q : ℕ) :
    orthogTraceSpan N q = Submodule.span ℝ (Set.range (orthogWedgeBasisVec N q)) := by
  refine le_antisymm ?_ ?_
  · change Submodule.span ℝ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨L, hq, hL, rfl⟩
    let d : ℕ → ℕ := fun m ↦ 4 * m + 1
    have hd_odd : ∀ m, Odd (d m) := fun m ↦ ⟨2 * m, by dsimp [d]; ring⟩
    let f : ∀ m, compactDualCartanSubmodule N [⋀^Fin (d m)]→ₗ[ℝ] ℝ :=
      fun m ↦ realTraceSubspace N (4 * m + 1)
    have hq_d : listDeg d L = q := (realTraceDeg_eq_listDeg L).symm.trans hq
    rcases iterAltWedge_eq_zero_or_sort hd_odd f L with h0 | ⟨ε, hdeg_s, heq⟩
    · have hzero : realTraceWedge N L = 0 := by
        ext v
        have hv := AlternatingMap.congr_fun (realTraceWedge_eq_iterAltWedge N L)
          (v ∘ finCongr (realTraceDeg_eq_listDeg L).symm)
        have h0' : iterAltWedge (fun m ↦ 4 * m + 1)
            (fun m ↦ realTraceSubspace N (4 * m + 1)) L = 0 := h0
        simp only [h0', AlternatingMap.domDomCongr_apply, zero_apply] at hv
        convert hv using 2; ext t; simp
      rw [show (realTraceWedge N L).domDomCongr (finCongr hq) = 0 by rw [hzero]; ext; simp]
      exact Submodule.zero_mem _
    · have hsum_q : ∑ m ∈ L.toFinset, (4 * m + 1) = q := by
        rw [← listDeg_sort_eq_sum d L.toFinset, hdeg_s]; exact hq_d
      let idx : OrthogWedgeIndex N q :=
        ⟨L.toFinset, fun m hm ↦ hL m (List.mem_toFinset.mp hm), hsum_q⟩
      have hvec : (realTraceWedge N L).domDomCongr (finCongr hq) =
          (ε : ℤ) • orthogWedgeBasisVec N q idx := by
        ext v
        have hs_d : listDeg d (L.toFinset.sort (· ≤ ·)) = q := hdeg_s.trans hq_d
        have hv1 := AlternatingMap.congr_fun ((realTraceWedge_eq_iterAltWedge N L).trans heq)
          (v ∘ finCongr hq_d)
        have hv2 := AlternatingMap.congr_fun
          (realTraceWedge_eq_iterAltWedge N (L.toFinset.sort (· ≤ ·))) (v ∘ finCongr hs_d)
        simp only [AlternatingMap.domDomCongr_apply, smul_apply, Units.smul_def] at hv1 hv2 ⊢
        have harg1 : (v ∘ finCongr hq_d) ∘ finCongr (realTraceDeg_eq_listDeg L) = v ∘ finCongr hq :=
          funext fun t ↦ congrArg v (Fin.ext (by simp))
        rw [harg1] at hv1
        rw [hv1]
        have harg2 : (v ∘ finCongr hq_d) ∘ finCongr hdeg_s = v ∘ finCongr hs_d :=
          funext fun t ↦ congrArg v (Fin.ext (by simp))
        rw [harg2, ← hv2]
        congr 1
      rw [hvec, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨S, rfl⟩
    exact Submodule.subset_span ⟨S.1.sort (· ≤ ·),
      (realTraceDeg_eq_listDeg _).trans ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S.1).trans S.2.2),
      fun m hm ↦ S.2.1 m ((Finset.mem_sort (· ≤ ·)).mp hm), rfl⟩

end PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
