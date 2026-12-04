/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Order.Hom.PowersetCard

import PaperLib.LinearAlgebra.ExteriorPower.Coproduct
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Subset-Indexed Laplace Expansions and Zero-Block Determinant Factorizations

For matrices over an arbitrary commutative ring `R`, this module builds directly on
`Matrix.det_eq_sum_powersetCard_columns` (`PaperLib.LinearAlgebra.ExteriorPower.Coproduct`)
and `Set.powersetCard.sign` (`Mathlib.Order.Hom.PowersetCard`) to establish:

1. **Shuffle-sign evaluations**: parity formula `sign s = (-1) ^ (∑ i ∈ s, i + ∑ a : Fin k, a)`
   via `TauCeti.sign_shuffle`, `Finset`-card complement sign relation bridged to
   `Set.powersetCard.sign_mul_sign_compl`, and exact evaluations on initial intervals (`1`),
   terminal intervals / `TauCeti.topBlock` (`(-1) ^ (k * (n - k))`), and singletons (`(-1) ^ i`).
2. **Subset-indexed `k`-column and `k`-row Laplace expansions**: `Matrix.columnMinorSum` and
   `Matrix.rowMinorSum`, `det_eq_sign_mul_columnMinorSum` / `det_eq_sign_mul_rowMinorSum`,
   initial/terminal specializations, and zero-complement restricted sums.
3. **Zero-block vanishing**: over any finite type `α`, an `a × b` zero submatrix forces
   `A.det = 0` whenever `Fintype.card α < a + b` (`Finset` and injective-embedding forms).
4. **Zero-block complementary factorization**: when `A` vanishes on `I × J` with `I.card = a`,
   `J.card = b`, and `a + b = n`, `A.det` factors as a signed `Matrix.complBlockDetProd` (sign `1`
   when `Disjoint I J` or first-`a`-row / last-`b`-column; sign `(-1) ^ (a * b)` for first-`a`-row /
   first-`b`-column).
5. **Non-vacuity and sharpness witnesses**: showing the outer shuffle sign cannot be dropped when
   `(2 : R) ≠ 0`, and that `Fintype.card α < I.card + J.card` is sharp via `Matrix.swapMatrix2`.

## Main declarations

* `Set.powersetCard.sign_eq_neg_one_pow_sum`, `Set.powersetCard.sign_mul_sign_compl_of_card`,
  `Set.powersetCard.sign_mul_sign_compl_fin`,
  `Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt`,
  `Set.powersetCard.sign_eq_neg_one_pow_of_forall_mem_iff_le`,
  `Set.powersetCard.sign_topBlock`, `Set.powersetCard.sign_filter_lt`,
  `Set.powersetCard.sign_filter_le`, `Set.powersetCard.sign_singleton`
* `Matrix.columnMinorSum`, `Matrix.rowMinorSum`, `Matrix.det_eq_sign_mul_columnMinorSum`,
  `Matrix.columnMinorSum_eq_sign_smul_det`, `Matrix.det_eq_sign_mul_rowMinorSum`,
  `Matrix.rowMinorSum_eq_sign_smul_det`, `Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt`,
  `Matrix.det_eq_neg_one_pow_columnMinorSum_of_forall_mem_iff_le`,
  `Matrix.det_eq_rowMinorSum_of_forall_mem_iff_lt`,
  `Matrix.det_eq_neg_one_pow_rowMinorSum_of_forall_mem_iff_le`,
  `Matrix.columnMinorSum_eq_sum_filter_subset`,
  `Matrix.det_eq_sum_powersetCard_columns_of_zero_compl`,
  `Matrix.rowMinorSum_eq_sum_filter_subset`, `Matrix.det_eq_sum_powersetCard_rows_of_zero_compl`
* `Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt`,
  `Matrix.det_eq_zero_of_embedding_eq_zero_of_add_gt`
* `Matrix.complBlockDetProd`, `Matrix.det_eq_sign_mul_complBlockDetProd`,
  `Matrix.det_eq_neg_one_pow_sign_mul_complBlockDetProd`,
  `Matrix.det_eq_complBlockDetProd_of_disjoint`, `Matrix.det_eq_complBlockDetProd_of_lt_of_le`,
  `Matrix.det_eq_neg_one_pow_complBlockDetProd_of_lt_of_lt`
* `Matrix.swapMatrix2`, `Matrix.det_swapMatrix2`, `Matrix.columnMinorSum_one_singleton_one`,
  `Matrix.det_one_ne_columnMinorSum_singleton_one`,
  `Matrix.complBlockDetProd_swapMatrix2_zero_zero`,
  `Matrix.det_swapMatrix2_ne_complBlockDetProd`, `Matrix.det_swapMatrix2_ne_zero`
-/

@[expose] public section

open Finset

/-! ### 1. Shuffle-sign bridge lemmas on `Set.powersetCard` -/

namespace Set.powersetCard

private theorem card_le_fin {n k : ℕ} (s : Set.powersetCard (Fin n) k) : k ≤ n := by
  simpa [s.prop] using Finset.card_le_univ s.val

private theorem orderEmbOfFin_disjUnion_eq_finCongr {n k l : ℕ} (hkl : k + l = n)
    (s : Set.powersetCard (Fin n) k) (t : Set.powersetCard (Fin n) l)
    (hst : Disjoint s.val t.val) (x : Fin (k + l)) :
    (disjUnion hst).val.orderEmbOfFin (disjUnion hst).prop x = finCongr hkl x := by
  have huniv : (disjUnion hst).val = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [(disjUnion hst).prop, Fintype.card_fin, hkl])
  have huniq :
      (Fin.castOrderIso hkl).toOrderEmbedding =
        (disjUnion hst).val.orderEmbOfFin (disjUnion hst).prop :=
    Finset.orderEmbOfFin_unique' (disjUnion hst).prop
      (fun y ↦ by rw [huniv]; exact Finset.mem_univ _)
  exact (congrFun (congrArg DFunLike.coe huniq) x).symm

/-- **Classical parity formula for the unshuffle sign**: for any `k`-subset `s` of `Fin n`,
`Set.powersetCard.sign s = (-1 : ℤˣ) ^ (∑ i ∈ s.val, (i : ℕ) + ∑ a : Fin k, (a : ℕ))`. -/
theorem sign_eq_neg_one_pow_sum {n k : ℕ} (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard.sign s =
      (-1 : ℤˣ) ^ (∑ i ∈ s.val, (i : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
  have hkn : k ≤ n := card_le_fin s
  set l := n - k
  have hkl : k + l = n := by omega
  have hlk : l + k = Fintype.card (Fin n) := by simp [l]; omega
  let t : Set.powersetCard (Fin n) l := compl hlk s
  have hst : Disjoint s.val t.val :=
    (disjoint_iff_eq_compl (m := k) (by simp [l]; omega)).2 ((compl hlk).symm_apply_apply s).symm
  rw [sign_eq_permOfDisjoint_sign (by simp [l]; omega) s t hst]
  let e : Fin k ⊕ Fin l ≃ Fin n :=
    finSumFinEquiv.trans ((permOfDisjoint hst).trans (finCongr hkl))
  have he : ∀ x, e x = Sum.elim (s.val.orderEmbOfFin s.prop) (t.val.orderEmbOfFin t.prop) x :=
    fun x ↦ by
      have h := orderEmbOfFin_permOfDisjoint s t hst (finSumFinEquiv x)
      rwa [orderEmbOfFin_disjUnion_eq_finCongr hkl s t hst, finSumFinEquiv.symm_apply_apply] at h
  have hl : StrictMono (e ∘ Sum.inl) := by
    convert (s.val.orderEmbOfFin s.prop).strictMono using 1; exact funext (fun a ↦ he (.inl a))
  have hr : StrictMono (e ∘ Sum.inr) := by
    convert (t.val.orderEmbOfFin t.prop).strictMono using 1; exact funext (fun b ↦ he (.inr b))
  have hperm :
      ((finSumFinEquiv.trans (finCongr hkl)).symm.trans e) =
        (finCongr hkl).permCongr (permOfDisjoint hst) := by
    ext y; simp [e, Equiv.permCongr_apply]
  have hshuf := TauCeti.sign_shuffle hkl e hl hr
  rw [hperm, Equiv.Perm.sign_permCongr] at hshuf
  rw [hshuf]
  congr 1
  have hsum : ∑ a : Fin k, (e (.inl a) : ℕ) = ∑ i ∈ s.val, (i : ℕ) := by
    have h1 : (fun a : Fin k ↦ (e (.inl a) : ℕ)) = fun a ↦ (ofFinEmbEquiv.symm s a : ℕ) := by
      funext a; rw [he (.inl a), Sum.elim_inl, ofFinEmbEquiv_symm_apply]
    rw [h1]; exact sum_comp_ofFinEmbEquiv_symm s (fun i : Fin n ↦ (i : ℕ))
  rw [hsum]

/-- Complement sign relation in `Finset`-card form: for `H : Finset I` with `H.card = k` and
`Hᶜ.card = l` inside a finite linearly ordered type `I`,
`sign ⟨H, hH⟩ * sign ⟨Hᶜ, hHc⟩ = (-1 : ℤˣ) ^ (k * l)`. -/
theorem sign_mul_sign_compl_of_card {I : Type*} [LinearOrder I] [Fintype I]
    {k l : ℕ} {H : Finset I} (hH : H.card = k) (hHc : Hᶜ.card = l) :
    Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard I k) *
      Set.powersetCard.sign (⟨Hᶜ, hHc⟩ : Set.powersetCard I l) =
      (-1 : ℤˣ) ^ (k * l) := by
  have hlk : l + k = Fintype.card I := by have := Finset.card_compl_add_card H; omega
  have heq : (⟨Hᶜ, hHc⟩ : Set.powersetCard I l) = compl hlk ⟨H, hH⟩ := Subtype.ext rfl
  rw [heq]
  exact Set.powersetCard.sign_mul_sign_compl hlk ⟨H, hH⟩

/-- Complement sign relation on `Fin n`: for `H : Finset (Fin n)` with `H.card = k`,
`sign ⟨H, hH⟩ * sign ⟨Hᶜ, _⟩ = (-1 : ℤˣ) ^ (k * (n - k))`. -/
theorem sign_mul_sign_compl_fin {n k : ℕ} {H : Finset (Fin n)} (hH : H.card = k) :
    Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) *
      Set.powersetCard.sign
        (⟨Hᶜ, by rw [Set.powersetCard.mem_iff, card_compl, Fintype.card_fin, hH]⟩ :
          Set.powersetCard (Fin n) (n - k)) =
      (-1 : ℤˣ) ^ (k * (n - k)) :=
  sign_mul_sign_compl_of_card hH (by rw [card_compl, Fintype.card_fin, hH])

/-- The unshuffle sign of the initial `k`-interval `{i : Fin n | i.val < k}` is `1`. -/
theorem sign_eq_one_of_forall_mem_iff_lt {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    (hs : ∀ i : Fin n, i ∈ s ↔ i.val < k) :
    Set.powersetCard.sign s = 1 := by
  rw [sign_eq_neg_one_pow_sum]
  have hkn : k ≤ n := card_le_fin s
  have hsum : ∑ i ∈ s.val, (i : ℕ) = ∑ a : Fin k, (a : ℕ) := by
    refine Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.val, (hs i).mp hi⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨Fin.castLE hkn a, (hs _).mpr a.isLt, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum, ← two_mul, pow_mul]
  norm_num

/-- The unshuffle sign of the terminal `k`-interval `{i : Fin n | n - k ≤ i.val}` is
`(-1 : ℤˣ) ^ (k * (n - k))`. -/
theorem sign_eq_neg_one_pow_of_forall_mem_iff_le {n k : ℕ} (s : Set.powersetCard (Fin n) k)
    (hs : ∀ i : Fin n, i ∈ s ↔ n - k ≤ i.val) :
    Set.powersetCard.sign s = (-1 : ℤˣ) ^ (k * (n - k)) := by
  have hHc : s.valᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, s.prop]
  have h1 : Set.powersetCard.sign (⟨s.valᶜ, hHc⟩ : Set.powersetCard (Fin n) (n - k)) = 1 := by
    refine sign_eq_one_of_forall_mem_iff_lt _ fun i ↦ ?_
    change i ∈ s.valᶜ ↔ i.val < n - k
    rw [Finset.mem_compl, show i ∈ s.val ↔ n - k ≤ i.val from hs i]
    omega
  have hmul := sign_mul_sign_compl_of_card s.prop hHc
  rwa [h1, mul_one] at hmul

/-- The unshuffle sign of `TauCeti.topBlock h` (`{m, …, n - 1}` of size `k` with `m + k = n`)
is `(-1 : ℤˣ) ^ (k * m)`. -/
theorem sign_topBlock {m k n : ℕ} (h : m + k = n) :
    Set.powersetCard.sign (TauCeti.topBlock h) = (-1 : ℤˣ) ^ (k * m) := by
  have hsub : n - k = m := by omega
  have hs := sign_eq_neg_one_pow_of_forall_mem_iff_le (TauCeti.topBlock h) fun i ↦ by
    rw [TauCeti.mem_topBlock h, hsub]
  rwa [hsub] at hs

/-- The unshuffle sign of `Finset.univ.filter (fun i : Fin n ↦ i.val < k)` is `1`. -/
theorem sign_filter_lt {n k : ℕ}
    (hcard : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k) :
    Set.powersetCard.sign
      (⟨Finset.univ.filter (fun i : Fin n ↦ i.val < k), hcard⟩ : Set.powersetCard (Fin n) k) =
      1 :=
  sign_eq_one_of_forall_mem_iff_lt _ fun i ↦ by
    change i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k) ↔ i.val < k; simp

/-- The unshuffle sign of `Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.val)` is
`(-1 : ℤˣ) ^ (k * (n - k))`. -/
theorem sign_filter_le {n k : ℕ}
    (hcard : (Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.val)).card = k) :
    Set.powersetCard.sign
      (⟨Finset.univ.filter (fun i : Fin n ↦ n - k ≤ i.val), hcard⟩ :
        Set.powersetCard (Fin n) k) =
      (-1 : ℤˣ) ^ (k * (n - k)) :=
  sign_eq_neg_one_pow_of_forall_mem_iff_le _ fun i ↦ by
    change i ∈ Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.val) ↔ n - k ≤ i.val; simp

/-- The unshuffle sign of a singleton `{i}` in `Fin n` is `(-1 : ℤˣ) ^ (i : ℕ)`. -/
@[simp]
theorem sign_singleton {n : ℕ} (i : Fin n) :
    Set.powersetCard.sign (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard (Fin n) 1) =
      (-1 : ℤˣ) ^ (i : ℕ) := by
  rw [sign_eq_neg_one_pow_sum]; simp

end Set.powersetCard

/-! ### 2. General subset-indexed Laplace expansions -/

namespace Matrix

section Laplace

variable {R : Type*} [CommRing R]

/-- The unnormalized column Laplace minor sum of `A : Matrix (Fin n) (Fin n) R` along a
`k`-element column subset `H : Finset (Fin n)`, weighted by `Set.powersetCard.sign s`. -/
noncomputable def columnMinorSum {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) : R :=
  ∑ s : Set.powersetCard (Fin n) k,
    Set.powersetCard.sign s •
      ((A.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
        (A.submatrix
          (s.valᶜ.orderEmbOfFin (k := n - k)
            (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
          (Hᶜ.orderEmbOfFin (k := n - k) (by rw [card_compl, Fintype.card_fin, hH]))).det)

/-- Defining formula for `Matrix.columnMinorSum`. -/
theorem columnMinorSum_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.columnMinorSum H hH =
      ∑ s : Set.powersetCard (Fin n) k,
        Set.powersetCard.sign s •
          ((A.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
            (A.submatrix
              (s.valᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
              (Hᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, hH]))).det) :=
  rfl

/-- The unnormalized row Laplace minor sum of `A : Matrix (Fin n) (Fin n) R` along a
`k`-element row subset `H : Finset (Fin n)`, weighted by `Set.powersetCard.sign s`. -/
noncomputable def rowMinorSum {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) : R :=
  ∑ s : Set.powersetCard (Fin n) k,
    Set.powersetCard.sign s •
      ((A.submatrix (H.orderEmbOfFin hH) (s.val.orderEmbOfFin s.prop)).det *
        (A.submatrix
          (Hᶜ.orderEmbOfFin (k := n - k) (by rw [card_compl, Fintype.card_fin, hH]))
          (s.valᶜ.orderEmbOfFin (k := n - k)
            (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))).det)

/-- Defining formula for `Matrix.rowMinorSum`. -/
theorem rowMinorSum_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.rowMinorSum H hH =
      ∑ s : Set.powersetCard (Fin n) k,
        Set.powersetCard.sign s •
          ((A.submatrix (H.orderEmbOfFin hH) (s.val.orderEmbOfFin s.prop)).det *
            (A.submatrix
              (Hᶜ.orderEmbOfFin (k := n - k) (by rw [card_compl, Fintype.card_fin, hH]))
              (s.valᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))).det) :=
  rfl

@[simp]
theorem columnMinorSum_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    Aᵀ.columnMinorSum H hH = A.rowMinorSum H hH := by
  simp only [columnMinorSum_def, rowMinorSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    Matrix.det_transpose]

@[simp]
theorem rowMinorSum_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    Aᵀ.rowMinorSum H hH = A.columnMinorSum H hH := by
  rw [← columnMinorSum_transpose, Matrix.transpose_transpose]

@[simp]
theorem map_columnMinorSum {S : Type*} [CommRing S] (f : R →+* S) {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (H : Finset (Fin n)) (hH : H.card = k) :
    f (A.columnMinorSum H hH) = (A.map f).columnMinorSum H hH := by
  simp only [columnMinorSum_def, map_sum, Units.smul_def, map_zsmul, map_mul, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.submatrix_map]

@[simp]
theorem map_rowMinorSum {S : Type*} [CommRing S] (f : R →+* S) {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (H : Finset (Fin n)) (hH : H.card = k) :
    f (A.rowMinorSum H hH) = (A.map f).rowMinorSum H hH := by
  rw [← columnMinorSum_transpose, map_columnMinorSum, Matrix.transpose_map,
    columnMinorSum_transpose]

private theorem orderEmbOfFin_sub_eq_compl {k l : ℕ} (H : Finset (Fin (k + l)))
    (hHc : Hᶜ.card = k + l - k) (hHc' : Hᶜ.card = l) (b : Fin (k + l - k)) :
    Hᶜ.orderEmbOfFin hHc b = Hᶜ.orderEmbOfFin hHc' (finCongr (by omega) b) :=
  Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)

private theorem columnMinorSum_eq_sign_smul_det_add {k l : ℕ}
    (A : Matrix (Fin (k + l)) (Fin (k + l)) R) (H : Finset (Fin (k + l))) (hH : H.card = k) :
    A.columnMinorSum H hH =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin (k + l)) k) • A.det := by
  let tH : Set.powersetCard (Fin (k + l)) k := ⟨H, hH⟩
  have hlk : l + k = Fintype.card (Fin (k + l)) := by simp [Nat.add_comm]
  let tHc : Set.powersetCard (Fin (k + l)) l := Set.powersetCard.compl hlk tH
  have hdisj : Disjoint tH.val tHc.val :=
    (Set.powersetCard.disjoint_iff_eq_compl (m := k) (by simp)).2
      ((Set.powersetCard.compl hlk).symm_apply_apply tH).symm
  let π : Equiv.Perm (Fin (k + l)) := Set.powersetCard.permOfDisjoint hdisj
  have hπ_sign : Equiv.Perm.sign π = Set.powersetCard.sign tH :=
    (Set.powersetCard.sign_eq_permOfDisjoint_sign (by simp) tH tHc hdisj).symm
  have hπ : ∀ j, π j = Sum.elim (H.orderEmbOfFin hH) (tHc.val.orderEmbOfFin tHc.prop)
      (finSumFinEquiv.symm j) := fun j ↦ by
    have hu := Set.powersetCard.orderEmbOfFin_permOfDisjoint tH tHc hdisj j
    rwa [Set.powersetCard.orderEmbOfFin_disjUnion_eq_finCongr rfl tH tHc hdisj,
      finCongr_refl, Equiv.refl_apply] at hu
  have hπ_l : ∀ a, π (Fin.castAdd l a) = H.orderEmbOfFin hH a := fun a ↦ by
    rw [hπ, show finSumFinEquiv.symm (Fin.castAdd l a) = Sum.inl a from
      finSumFinEquiv.injective (by simp), Sum.elim_inl]
  have hπ_r : ∀ b, π (Fin.natAdd k b) = tHc.val.orderEmbOfFin tHc.prop b := fun b ↦ by
    rw [hπ, show finSumFinEquiv.symm (Fin.natAdd k b) = Sum.inr b from
      finSumFinEquiv.injective (by simp), Sum.elim_inr]
  let B : Matrix (Fin (k + l)) (Fin (k + l)) R := A.submatrix id π
  have hBdet : B.det = Set.powersetCard.sign tH • A.det := by
    rw [Matrix.det_permute', hπ_sign, Units.smul_def, zsmul_eq_mul]
  rw [← hBdet, Matrix.det_eq_sum_powersetCard_columns B, columnMinorSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (Set.powersetCard.sign s • ·) (congrArg₂ (· * ·)
    (by congr 1; ext i j; simp [B, Set.powersetCard.ofFinEmbEquiv_symm_apply, hπ_l]) ?_)
  let e : Fin (k + l - k) ≃ Fin l := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1; ext i j
  simp only [B, Matrix.submatrix_apply, id_eq, Set.powersetCard.ofFinEmbEquiv_symm_apply, hπ_r]
  rw [orderEmbOfFin_sub_eq_compl s.val _ (Set.powersetCard.compl hlk s).prop i,
    orderEmbOfFin_sub_eq_compl H _ tHc.prop j]
  rfl

/-- **General subset-indexed `k`-column Laplace expansion (unnormalized form)**: for any
`k`-element column subset `H` of `Fin n`, `A.columnMinorSum H hH = sign ⟨H, hH⟩ • A.det`. -/
theorem columnMinorSum_eq_sign_smul_det {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.columnMinorSum H hH =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) • A.det := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Set.powersetCard.card_le_fin ⟨H, hH⟩)
  exact columnMinorSum_eq_sign_smul_det_add A H hH

/-- **General subset-indexed `k`-column Laplace expansion**: for any `k`-element column subset `H`
of `Fin n`, `A.det = Set.powersetCard.sign ⟨H, hH⟩ • A.columnMinorSum H hH`. -/
theorem det_eq_sign_mul_columnMinorSum {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.det =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) • A.columnMinorSum H hH := by
  rw [columnMinorSum_eq_sign_smul_det, smul_smul, Int.units_mul_self, one_smul]

/-- **General subset-indexed `k`-row Laplace expansion (unnormalized form)**: for any `k`-element
row subset `H` of `Fin n`, `A.rowMinorSum H hH = sign ⟨H, hH⟩ • A.det`. -/
theorem rowMinorSum_eq_sign_smul_det {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.rowMinorSum H hH =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) • A.det := by
  rw [← columnMinorSum_transpose, columnMinorSum_eq_sign_smul_det, Matrix.det_transpose]

/-- **General subset-indexed `k`-row Laplace expansion**: for any `k`-element row subset `H` of
`Fin n`, `A.det = Set.powersetCard.sign ⟨H, hH⟩ • A.rowMinorSum H hH`. -/
theorem det_eq_sign_mul_rowMinorSum {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) :
    A.det =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) • A.rowMinorSum H hH := by
  rw [rowMinorSum_eq_sign_smul_det, smul_smul, Int.units_mul_self, one_smul]

/-- Specialization of column Laplace expansion to the first `k` columns (sign `+1`). -/
theorem det_eq_columnMinorSum_of_forall_mem_iff_lt {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) (hinit : ∀ i : Fin n, i ∈ H ↔ i.val < k) :
    A.det = A.columnMinorSum H hH := by
  rw [det_eq_sign_mul_columnMinorSum A H hH,
    Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt ⟨H, hH⟩ hinit, one_smul]

/-- Specialization of column Laplace expansion to the last `k` columns
(sign `(-1 : ℤˣ) ^ (k * (n - k))`). -/
theorem det_eq_neg_one_pow_columnMinorSum_of_forall_mem_iff_le {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (H : Finset (Fin n)) (hH : H.card = k)
    (hterm : ∀ i : Fin n, i ∈ H ↔ n - k ≤ i.val) :
    A.det = (-1 : ℤˣ) ^ (k * (n - k)) • A.columnMinorSum H hH := by
  rw [det_eq_sign_mul_columnMinorSum A H hH,
    Set.powersetCard.sign_eq_neg_one_pow_of_forall_mem_iff_le ⟨H, hH⟩ hterm]

/-- Specialization of row Laplace expansion to the first `k` rows (sign `+1`). -/
theorem det_eq_rowMinorSum_of_forall_mem_iff_lt {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (H : Finset (Fin n)) (hH : H.card = k) (hinit : ∀ i : Fin n, i ∈ H ↔ i.val < k) :
    A.det = A.rowMinorSum H hH := by
  rw [det_eq_sign_mul_rowMinorSum A H hH,
    Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt ⟨H, hH⟩ hinit, one_smul]

/-- Specialization of row Laplace expansion to the last `k` rows
(sign `(-1 : ℤˣ) ^ (k * (n - k))`). -/
theorem det_eq_neg_one_pow_rowMinorSum_of_forall_mem_iff_le {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (H : Finset (Fin n)) (hH : H.card = k)
    (hterm : ∀ i : Fin n, i ∈ H ↔ n - k ≤ i.val) :
    A.det = (-1 : ℤˣ) ^ (k * (n - k)) • A.rowMinorSum H hH := by
  rw [det_eq_sign_mul_rowMinorSum A H hH,
    Set.powersetCard.sign_eq_neg_one_pow_of_forall_mem_iff_le ⟨H, hH⟩ hterm]

/-- When rows outside `T` vanish on columns `H`, `columnMinorSum A H hH` restricts to `s ⊆ T`. -/
theorem columnMinorSum_eq_sum_filter_subset {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (T H : Finset (Fin n)) (hH : H.card = k) (hzero : ∀ i ∉ T, ∀ j ∈ H, A i j = 0) :
    A.columnMinorSum H hH =
      ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin n) k ↦ s.val ⊆ T),
        Set.powersetCard.sign s •
          ((A.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
            (A.submatrix
              (s.valᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
              (Hᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, hH]))).det) := by
  rw [columnMinorSum_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
  have hnot : ¬ s.val ⊆ T := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hs
  obtain ⟨i, his, hiT⟩ := Finset.not_subset.mp hnot
  obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
  have hdet0 : (A.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero r fun c ↦ by
      rw [Matrix.submatrix_apply, show s.val.orderEmbOfFin s.prop r = i from hr]
      exact hzero i hiT _ (Finset.orderEmbOfFin_mem H hH c)
  simp [hdet0]

/-- Column Laplace expansion restricted to row subsets `s ⊆ T` when rows outside `T` vanish on
columns `H`. -/
theorem det_eq_sum_powersetCard_columns_of_zero_compl {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (T H : Finset (Fin n)) (hH : H.card = k) (hzero : ∀ i ∉ T, ∀ j ∈ H, A i j = 0) :
    A.det =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) •
        ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin n) k ↦ s.val ⊆ T),
          Set.powersetCard.sign s •
            ((A.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
              (A.submatrix
                (s.valᶜ.orderEmbOfFin (k := n - k)
                  (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
                (Hᶜ.orderEmbOfFin (k := n - k)
                  (by rw [card_compl, Fintype.card_fin, hH]))).det) := by
  rw [det_eq_sign_mul_columnMinorSum A H hH, columnMinorSum_eq_sum_filter_subset A T H hH hzero]

/-- When columns outside `T` vanish on rows `H`, `rowMinorSum A H hH` restricts to `s ⊆ T`. -/
theorem rowMinorSum_eq_sum_filter_subset {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (T H : Finset (Fin n)) (hH : H.card = k) (hzero : ∀ i ∈ H, ∀ j ∉ T, A i j = 0) :
    A.rowMinorSum H hH =
      ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin n) k ↦ s.val ⊆ T),
        Set.powersetCard.sign s •
          ((A.submatrix (H.orderEmbOfFin hH) (s.val.orderEmbOfFin s.prop)).det *
            (A.submatrix
              (Hᶜ.orderEmbOfFin (k := n - k) (by rw [card_compl, Fintype.card_fin, hH]))
              (s.valᶜ.orderEmbOfFin (k := n - k)
                (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))).det) := by
  rw [← columnMinorSum_transpose,
    columnMinorSum_eq_sum_filter_subset Aᵀ T H hH (fun i hi j hj ↦ hzero j hj i hi)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    Matrix.det_transpose]

/-- Row Laplace expansion restricted to column subsets `s ⊆ T` when columns outside `T` vanish on
rows `H`. -/
theorem det_eq_sum_powersetCard_rows_of_zero_compl {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (T H : Finset (Fin n)) (hH : H.card = k) (hzero : ∀ i ∈ H, ∀ j ∉ T, A i j = 0) :
    A.det =
      Set.powersetCard.sign (⟨H, hH⟩ : Set.powersetCard (Fin n) k) •
        ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin n) k ↦ s.val ⊆ T),
          Set.powersetCard.sign s •
            ((A.submatrix (H.orderEmbOfFin hH) (s.val.orderEmbOfFin s.prop)).det *
              (A.submatrix
                (Hᶜ.orderEmbOfFin (k := n - k) (by rw [card_compl, Fintype.card_fin, hH]))
                (s.valᶜ.orderEmbOfFin (k := n - k)
                  (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))).det) := by
  rw [det_eq_sign_mul_rowMinorSum A H hH, rowMinorSum_eq_sum_filter_subset A T H hH hzero]

end Laplace

/-! ### 3. Zero-block determinant vanishing -/

section ZeroBlockVanishing

variable {R : Type*} [CommRing R]

private theorem det_eq_zero_of_submatrix_eq_zero_of_add_gt_fin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) (hgt : n < I.card + J.card)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) : A.det = 0 := by
  have hcomp : ∀ i ∉ Iᶜ, ∀ j ∈ J, A i j = 0 := fun i hi j hj ↦
    hzero i (by rwa [Finset.mem_compl, not_not] at hi) j hj
  rw [det_eq_sum_powersetCard_columns_of_zero_compl A Iᶜ J rfl hcomp]
  have hI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hempty :
      Finset.univ.filter (fun s : Set.powersetCard (Fin n) J.card ↦ s.val ⊆ Iᶜ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s _ hsub
    have hle := Finset.card_le_card hsub
    rw [Set.powersetCard.card_eq s, Finset.card_compl, Fintype.card_fin] at hle
    omega
  rw [hempty, Finset.sum_empty, smul_zero]

/-- **Zero-block determinant vanishing (`Finset` form)**: over any commutative ring `R` and finite
index type `α`, if `A : Matrix α α R` vanishes on `I × J` with `Fintype.card α < I.card + J.card`,
then `A.det = 0`. -/
theorem det_eq_zero_of_submatrix_eq_zero_of_add_gt {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (I J : Finset α) (hgt : Fintype.card α < I.card + J.card)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) : A.det = 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [← Matrix.det_submatrix_equiv_self e A]
  refine det_eq_zero_of_submatrix_eq_zero_of_add_gt_fin (A.submatrix e e)
    (I.map e.symm.toEmbedding) (J.map e.symm.toEmbedding) (by simpa using hgt) ?_
  intro i hi j hj
  obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
  simpa [Matrix.submatrix_apply] using hzero i' hi' j' hj'

/-- **Zero-block determinant vanishing (embedding form)**: over any commutative ring `R` and finite
index type `α`, if `r : Fin a ↪ α` and `c : Fin b ↪ α` satisfy `Fintype.card α < a + b` and
`A (r i) (c j) = 0` for all `i, j`, then `A.det = 0`. -/
theorem det_eq_zero_of_embedding_eq_zero_of_add_gt {α : Type*} [Fintype α] [DecidableEq α]
    {a b : ℕ} (A : Matrix α α R) (r : Fin a ↪ α) (c : Fin b ↪ α)
    (hgt : Fintype.card α < a + b) (hzero : ∀ i j, A (r i) (c j) = 0) : A.det = 0 := by
  refine det_eq_zero_of_submatrix_eq_zero_of_add_gt A
    (Finset.univ.map r) (Finset.univ.map c) (by simpa using hgt) ?_
  intro i hi j hj
  obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j', -, rfl⟩ := Finset.mem_map.mp hj
  exact hzero i' j'

end ZeroBlockVanishing

/-! ### 4. Zero-block complementary factorization -/

section ZeroBlockFactorization

variable {R : Type*} [CommRing R]

/-- Product of the determinants of the complementary submatrices `A[Iᶜ, J]` and `A[I, Jᶜ]` for
subsets `I, J : Finset (Fin n)` with `I.card = a`, `J.card = b`, and `a + b = n`. -/
noncomputable def complBlockDetProd {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n) : R :=
  (A.submatrix (Iᶜ.orderEmbOfFin (k := b) (by rw [card_compl, Fintype.card_fin, hI]; omega))
      (J.orderEmbOfFin hJ)).det *
    (A.submatrix (I.orderEmbOfFin hI)
      (Jᶜ.orderEmbOfFin (k := a) (by rw [card_compl, Fintype.card_fin, hJ]; omega))).det

/-- Defining formula for `Matrix.complBlockDetProd`. -/
theorem complBlockDetProd_def {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n) :
    A.complBlockDetProd I J hI hJ hab =
      (A.submatrix (Iᶜ.orderEmbOfFin (k := b)
          (by rw [card_compl, Fintype.card_fin, hI]; omega))
          (J.orderEmbOfFin hJ)).det *
        (A.submatrix (I.orderEmbOfFin hI)
          (Jᶜ.orderEmbOfFin (k := a)
            (by rw [card_compl, Fintype.card_fin, hJ]; omega))).det :=
  rfl

@[simp]
theorem complBlockDetProd_transpose {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hba : b + a = n) :
    Aᵀ.complBlockDetProd J I hJ hI hba = A.complBlockDetProd I J hI hJ (by omega) := by
  simp only [complBlockDetProd_def]
  rw [← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    Matrix.det_transpose, mul_comm]

@[simp]
theorem map_complBlockDetProd {S : Type*} [CommRing S] (f : R →+* S) {n a b : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n))
    (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n) :
    f (A.complBlockDetProd I J hI hJ hab) = (A.map f).complBlockDetProd I J hI hJ hab := by
  simp only [complBlockDetProd_def, map_mul, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.submatrix_map]

/-- **Zero-block complementary factorization (sign via `Iᶜ` and `J`)**: if `A` vanishes on `I × J`
with `I.card = a`, `J.card = b`, and `a + b = n`, then `A.det` equals
`(sign ⟨Iᶜ, _⟩ * sign ⟨J, hJ⟩) • A.complBlockDetProd I J hI hJ hab`. -/
theorem det_eq_sign_mul_complBlockDetProd {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    A.det =
      (Set.powersetCard.sign
          (⟨Iᶜ, by rw [Set.powersetCard.mem_iff, card_compl, Fintype.card_fin, hI]; omega⟩ :
            Set.powersetCard (Fin n) b) *
        Set.powersetCard.sign (⟨J, hJ⟩ : Set.powersetCard (Fin n) b)) •
        A.complBlockDetProd I J hI hJ hab := by
  have hcomp : ∀ i ∉ Iᶜ, ∀ j ∈ J, A i j = 0 := fun i hi j hj ↦
    hzero i (by rwa [Finset.mem_compl, not_not] at hi) j hj
  rw [det_eq_sum_powersetCard_columns_of_zero_compl A Iᶜ J hJ hcomp]
  have hIc_card : Iᶜ.card = b := by rw [card_compl, Fintype.card_fin, hI]; omega
  let s₀ : Set.powersetCard (Fin n) b := ⟨Iᶜ, hIc_card⟩
  have hfilter : Finset.univ.filter (fun s : Set.powersetCard (Fin n) b ↦ s.val ⊆ Iᶜ) = {s₀} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hsub ↦ Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.prop, hIc_card])),
      fun hs ↦ hs ▸ Subset.rfl⟩
  rw [hfilter, Finset.sum_singleton, smul_smul, mul_comm (Set.powersetCard.sign ⟨J, hJ⟩),
    complBlockDetProd_def]
  refine congrArg (_ • ·) (congrArg (_ * ·) ?_)
  let e : Fin a ≃ Fin (n - b) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1; ext i j
  simp only [Matrix.submatrix_apply]
  have hrow :
      s₀.valᶜ.orderEmbOfFin (k := n - b)
          (by rw [card_compl, Fintype.card_fin, Set.powersetCard.card_eq s₀]) (e i) =
        I.orderEmbOfFin hI i := by
    have key : ∀ (S : Finset (Fin n)) (hS : S = I) (hSc : S.card = n - b),
        S.orderEmbOfFin hSc (e i) = I.orderEmbOfFin hI i := by
      rintro S rfl hSc; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [e])
    exact key s₀.valᶜ (compl_compl I) _
  have hcol :
      Jᶜ.orderEmbOfFin (k := n - b) (by rw [card_compl, Fintype.card_fin, hJ]) (e j) =
        Jᶜ.orderEmbOfFin (k := a) (by rw [card_compl, Fintype.card_fin, hJ]; omega) j :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [e])
  rw [hrow, hcol]

/-- **Zero-block complementary factorization (sign via `I`, `J`, and `(-1)^(a * b)`)**: if `A`
vanishes on `I × J` with `I.card = a`, `J.card = b`, and `a + b = n`, then `A.det` equals
`((-1 : ℤˣ) ^ (a * b) * sign ⟨I, hI⟩ * sign ⟨J, hJ⟩) • A.complBlockDetProd I J hI hJ hab`. -/
theorem det_eq_neg_one_pow_sign_mul_complBlockDetProd {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    A.det =
      ((-1 : ℤˣ) ^ (a * b) *
          Set.powersetCard.sign (⟨I, hI⟩ : Set.powersetCard (Fin n) a) *
          Set.powersetCard.sign (⟨J, hJ⟩ : Set.powersetCard (Fin n) b)) •
        A.complBlockDetProd I J hI hJ hab := by
  rw [det_eq_sign_mul_complBlockDetProd A I J hI hJ hab hzero]
  have hIc : Iᶜ.card = b := by rw [card_compl, Fintype.card_fin, hI]; omega
  have hrel := Set.powersetCard.sign_mul_sign_compl_of_card hI hIc
  have hsignIc :
      Set.powersetCard.sign (⟨Iᶜ, hIc⟩ : Set.powersetCard (Fin n) b) =
        (-1 : ℤˣ) ^ (a * b) * Set.powersetCard.sign (⟨I, hI⟩ : Set.powersetCard (Fin n) a) := by
    have := congrArg (Set.powersetCard.sign (⟨I, hI⟩ : Set.powersetCard (Fin n) a) * ·) hrel
    simpa only [← mul_assoc, Int.units_mul_self, one_mul, mul_comm] using this
  rw [hsignIc]

/-- Disjoint specialization: when `I` and `J` are disjoint with `I.card + J.card = n`, we have
`Iᶜ = J`, so the sign is `1` and `A.det = A.complBlockDetProd I J hI hJ hab`. -/
theorem det_eq_complBlockDetProd_of_disjoint {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n)
    (hdisj : Disjoint I J) (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    A.det = A.complBlockDetProd I J hI hJ hab := by
  rw [det_eq_sign_mul_complBlockDetProd A I J hI hJ hab hzero]
  have hIc_eq : Iᶜ = J :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_left.mpr hdisj)
      (by rw [card_compl, Fintype.card_fin, hI, hJ]; omega)).symm
  have hsub :
      (⟨Iᶜ, by rw [Set.powersetCard.mem_iff, card_compl, Fintype.card_fin, hI]; omega⟩ :
          Set.powersetCard (Fin n) b) = ⟨J, hJ⟩ := Subtype.ext hIc_eq
  rw [hsub, Int.units_mul_self, one_smul]

/-- Upper-right block-triangular specialization: if the first `a` rows vanish on the last `b`
columns (`a + b = n`), then `A.det = A.complBlockDetProd I J hI hJ hab` with sign `+1`. -/
theorem det_eq_complBlockDetProd_of_lt_of_le {n a b : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n)
    (hI_lt : ∀ i : Fin n, i ∈ I ↔ i.val < a) (hJ_le : ∀ j : Fin n, j ∈ J ↔ n - b ≤ j.val)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    A.det = A.complBlockDetProd I J hI hJ hab := by
  refine det_eq_complBlockDetProd_of_disjoint A I J hI hJ hab ?_ hzero
  rw [Finset.disjoint_left]
  intro i hiI hiJ
  have h1 := (hI_lt i).mp hiI
  have h2 := (hJ_le i).mp hiJ
  omega

/-- Upper-left zero-block specialization: if the first `a` rows vanish on the first `b` columns
(`a + b = n`), then `A.det = (-1 : ℤˣ) ^ (a * b) • A.complBlockDetProd I J hI hJ hab`. -/
theorem det_eq_neg_one_pow_complBlockDetProd_of_lt_of_lt {n a b : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n))
    (hI : I.card = a) (hJ : J.card = b) (hab : a + b = n)
    (hI_lt : ∀ i : Fin n, i ∈ I ↔ i.val < a) (hJ_lt : ∀ j : Fin n, j ∈ J ↔ j.val < b)
    (hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    A.det = (-1 : ℤˣ) ^ (a * b) • A.complBlockDetProd I J hI hJ hab := by
  rw [det_eq_neg_one_pow_sign_mul_complBlockDetProd A I J hI hJ hab hzero,
    Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt ⟨I, hI⟩ hI_lt,
    Set.powersetCard.sign_eq_one_of_forall_mem_iff_lt ⟨J, hJ⟩ hJ_lt, mul_one, mul_one]

end ZeroBlockFactorization

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The `2 × 2` transposition matrix with `0` on the diagonal and `1` off the diagonal, defined
via `Matrix.of` for uniform evaluation under the Lean `module` system. -/
def swapMatrix2 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Defining formula for `Matrix.swapMatrix2`. -/
theorem swapMatrix2_def (R : Type*) [Zero R] [One R] :
    swapMatrix2 R = Matrix.of fun i j ↦ if i = j then 0 else 1 :=
  rfl

@[simp, grind =]
theorem swapMatrix2_apply {R : Type*} [Zero R] [One R] (i j : Fin 2) :
    swapMatrix2 R i j = if i = j then 0 else 1 :=
  rfl

variable {R : Type*} [CommRing R]

private theorem one_ne_neg_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) : (1 : R) ≠ -1 := fun h ↦
  h2 <| by
    calc (2 : R) = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := congrArg (· + 1) h
      _ = 0 := neg_add_cancel 1

@[simp]
theorem det_swapMatrix2 : (swapMatrix2 R).det = -1 := by
  rw [Matrix.det_fin_two]; simp [swapMatrix2_apply]

/-- Expanding the `2 × 2` identity matrix along column `{1}` yields `columnMinorSum = -1`. -/
theorem columnMinorSum_one_singleton_one :
    (1 : Matrix (Fin 2) (Fin 2) R).columnMinorSum {1} (Finset.card_singleton 1) = -1 := by
  rw [columnMinorSum_eq_sign_smul_det, Set.powersetCard.sign_singleton, Matrix.det_one]; simp

/-- Sharpness of the outer shuffle sign in `Matrix.det_eq_sign_mul_columnMinorSum`: over any
commutative ring `R` with `(2 : R) ≠ 0`, `det 1 = 1 ≠ -1 = columnMinorSum 1 {1}`. -/
theorem det_one_ne_columnMinorSum_singleton_one (h2 : (2 : R) ≠ 0) :
    (1 : Matrix (Fin 2) (Fin 2) R).det ≠
      (1 : Matrix (Fin 2) (Fin 2) R).columnMinorSum {1} (Finset.card_singleton 1) := by
  rw [Matrix.det_one, columnMinorSum_one_singleton_one]
  exact one_ne_neg_one_of_two_ne_zero h2

/-- On `swapMatrix2 R` with `I = J = {0}`, the complementary minor product is `1`. -/
theorem complBlockDetProd_swapMatrix2_zero_zero :
    (swapMatrix2 R).complBlockDetProd {0} {0}
      (Finset.card_singleton 0) (Finset.card_singleton 0) rfl = 1 := by
  have hzero : ∀ i ∈ ({0} : Finset (Fin 2)), ∀ j ∈ ({0} : Finset (Fin 2)),
      swapMatrix2 R i j = 0 := fun i hi j hj ↦ by
    simp only [Finset.mem_singleton] at hi hj; simp [hi, hj]
  have h := det_eq_neg_one_pow_sign_mul_complBlockDetProd (swapMatrix2 R) {0} {0}
    (Finset.card_singleton 0) (Finset.card_singleton 0) rfl hzero
  rw [det_swapMatrix2, Set.powersetCard.sign_singleton] at h
  simp only [Fin.val_zero, pow_zero, mul_one, pow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul] at h
  exact neg_inj.mp h.symm

/-- Sharpness of the shuffle sign in `Matrix.det_eq_sign_mul_complBlockDetProd`: over any
commutative ring `R` with `(2 : R) ≠ 0`, `swapMatrix2 R` vanishes on `{0} × {0}` yet
`det (swapMatrix2 R) = -1 ≠ 1 = complBlockDetProd (swapMatrix2 R) {0} {0}`. -/
theorem det_swapMatrix2_ne_complBlockDetProd (h2 : (2 : R) ≠ 0) :
    (swapMatrix2 R).det ≠
      (swapMatrix2 R).complBlockDetProd {0} {0}
        (Finset.card_singleton 0) (Finset.card_singleton 0) rfl := by
  rw [det_swapMatrix2, complBlockDetProd_swapMatrix2_zero_zero]
  exact (one_ne_neg_one_of_two_ne_zero h2).symm

/-- Sharpness of `Fintype.card α < I.card + J.card` in zero-block vanishing: over any nontrivial
commutative ring `R`, `swapMatrix2 R` vanishes on `{0} × {0}` (`I.card + J.card = 2`), yet
`(swapMatrix2 R).det ≠ 0`. -/
theorem det_swapMatrix2_ne_zero [Nontrivial R] : (swapMatrix2 R).det ≠ 0 := by
  rw [det_swapMatrix2]; exact neg_ne_zero.mpr one_ne_zero

end Witnesses

end Matrix
