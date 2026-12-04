module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# MDS Column Extensions of Reed–Solomon Codes (Seroussi–Roth Theorem)

This module formalizes the Seroussi–Roth characterization of all column vectors `w : Fin s → F`
that can be appended to the `(s × n)` Reed–Solomon generator matrix `grsVandermonde α 1 s` over a
finite field `F` of order `q = Fintype.card F` while preserving the Maximum Distance Separable
(`IsMDS`) property, whenever `2 ≤ s` and `2 * s + q - 1 ≤ 2 * n`:

1. **Determinant factorization (`srEval` and `det_vandermondeSnoc`)**: appending a column
   `w : Fin (m + 1) → F` to the `(m + 1) × m` Vandermonde matrix on `v : Fin m → F` yields
   determinant `(Matrix.vandermonde v).det * ∑ i, (-1) ^ (m - i) * w i * e_{m - i}(v)`.
2. **Main classification (`CodingTheory.exists_vector_eq_eval_or_infty_of_isMDS_snoc`)**: for
   `2 ≤ s`, `2 * s + Fintype.card F - 1 ≤ 2 * n`, and injective `α : Fin n → F`, the augmented
   `(s × (n + 1))` matrix `G'` with columns `(α j ^ i)_{i < s}` and `w` generates an MDS code if
   and only if `w` is either:
   - a nonzero scalar multiple of an evaluation column `(δ ^ i)_{i < s}` with `δ ∉ Set.range α`,
   - a nonzero scalar multiple of the point-at-infinity column `Pi.single ⟨s - 1, _⟩ 1`, or
   - (exclusively when `Fintype.card F` is even and `s = 3`) a nonzero middle-coordinate vector
     `Pi.single ⟨1, _⟩ a = (0, a, 0)`.
3. **Concrete witnesses**: non-vacuity and sharpness examples over `ZMod 5` (fresh evaluation
   point, point at infinity, non-MDS duplicate evaluation point, and odd-characteristic length
   sharpness at `s = 3, n = 4`) and over `GaloisField 2 3` (the sporadic `(0, a, 0)` even-`q`
   extension at `s = 3, n = 7`).

## Main declarations

* `CodingTheory.exists_vector_eq_eval_or_infty_of_isMDS_snoc`.
* `CodingTheory.isMDS_vandermondeSnoc_zmod_five_eval`,
  `CodingTheory.isMDS_vandermondeSnoc_zmod_five_infty`,
  `CodingTheory.not_isMDS_vandermondeSnoc_zmod_five_mem_range`,
  `CodingTheory.isMDS_vandermondeSnoc_galoisField_two_three_middle`,
  `CodingTheory.isMDS_vandermondeSnoc_zmod_five_sharpness`.
-/

public section

open Finset Function Matrix Polynomial Set TauCeti

namespace CodingTheory

section Helpers

private lemma castSucc_ne_last {n : ℕ} (k : Fin n) : k.castSucc ≠ Fin.last n :=
  Fin.ne_of_lt k.castSucc_lt_last

private lemma exists_castSucc_of_ne_last {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    ∃ k : Fin n, j = k.castSucc :=
  Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun k _ ↦ ⟨k, rfl⟩) j hj

private noncomputable def vandermondeSnoc {F : Type*} [CommRing F] {n s : ℕ}
    (α : Fin n → F) (w : Fin s → F) : Matrix (Fin s) (Fin (n + 1)) F :=
  Matrix.of fun i j ↦ Fin.lastCases (w i) (fun j₀ ↦ α j₀ ^ (i : ℕ)) j

private noncomputable def srEval {F : Type*} [CommRing F] {m : ℕ}
    (v : Fin m → F) (w : Fin (m + 1) → F) : F :=
  ∑ i : Fin (m + 1),
    (-1 : F) ^ (m - (i : ℕ)) * w i * (Finset.univ.val.map v).esymm (m - (i : ℕ))

private lemma det_vandermondeSnoc {F : Type*} [CommRing F] {m : ℕ}
    (v : Fin m → F) (w : Fin (m + 1) → F) :
    (vandermondeSnoc v w).det = (Matrix.vandermonde v).det * srEval v w := by
  let C : Fin (m + 1) → F := fun i ↦
    (-1 : F) ^ ((i : ℕ) + m) *
      ((vandermondeSnoc v w).submatrix i.succAbove (Fin.last m).succAbove).det
  have hlap : (vandermondeSnoc v w).det = ∑ i : Fin (m + 1), C i * w i := by
    rw [Matrix.det_succ_column (vandermondeSnoc v w) (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hent : vandermondeSnoc v w i (Fin.last m) = w i := by simp [vandermondeSnoc]
    rw [hent]; dsimp [C]; ring
  let Mpoly : Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
    vandermondeSnoc (fun j₀ ↦ Polynomial.C (v j₀)) (fun i : Fin (m + 1) ↦ Polynomial.X ^ (i : ℕ))
  have hsub_eq : ∀ i : Fin (m + 1),
      Mpoly.submatrix i.succAbove (Fin.last m).succAbove =
        ((vandermondeSnoc v w).submatrix i.succAbove (Fin.last m).succAbove).map Polynomial.C := by
    intro i; ext k j₀; simp [Mpoly, vandermondeSnoc, Fin.succAbove_last]
  have hlap_poly :
      Mpoly.det = ∑ i : Fin (m + 1), Polynomial.C (C i) * Polynomial.X ^ (i : ℕ) := by
    rw [Matrix.det_succ_column Mpoly (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hent : Mpoly i (Fin.last m) = Polynomial.X ^ (i : ℕ) := by simp [Mpoly, vandermondeSnoc]
    rw [hent, hsub_eq i]
    change (-1 : F[X]) ^ ((i : ℕ) + (Fin.last m : ℕ)) * Polynomial.X ^ (i : ℕ) *
      (Polynomial.C.mapMatrix
        ((vandermondeSnoc v w).submatrix i.succAbove (Fin.last m).succAbove)).det =
      Polynomial.C (C i) * Polynomial.X ^ (i : ℕ)
    rw [← RingHom.map_det Polynomial.C]
    dsimp [C]; simp only [map_mul, map_pow, map_neg, map_one]; ring
  have htrans : Mpolyᵀ = Matrix.vandermonde (Fin.snoc (Polynomial.C ∘ v) Polynomial.X) := by
    refine Matrix.ext fun j i ↦ ?_
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [Mpoly, vandermondeSnoc]
  have hpoly_prod :
      Mpoly.det = (∏ k : Fin m, (Polynomial.X - Polynomial.C (v k))) *
        Polynomial.C (Matrix.vandermonde v).det := by
    rw [← Matrix.det_transpose, htrans, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
    have hlast : (∏ j ∈ Finset.Ioi (Fin.last m),
        ((Fin.snoc (Polynomial.C ∘ v) Polynomial.X : Fin (m + 1) → F[X]) j -
          (Fin.snoc (Polynomial.C ∘ v) Polynomial.X : Fin (m + 1) → F[X]) (Fin.last m))) = 1 :=
      Finset.prod_eq_one fun j hj ↦
        False.elim (Fin.not_lt.mpr (Fin.le_last j) (Finset.mem_Ioi.mp hj))
    rw [hlast, mul_one, Matrix.det_vandermonde, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hIoi : (Finset.Ioi k.castSucc : Finset (Fin (m + 1))) =
        insert (Fin.last m) ((Finset.Ioi k).map Fin.castSuccEmb) := by
      ext b
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp [Fin.castSucc_lt_last]
      · simp [Fin.castSucc_lt_castSucc_iff, Fin.le_last]
    rw [hIoi, Finset.prod_insert (by simp), Finset.prod_map]
    simp [map_prod, map_sub]
  have hC_eq : ∀ i : Fin (m + 1),
      C i = (-1 : F) ^ (m - (i : ℕ)) * (Finset.univ.val.map v).esymm (m - (i : ℕ)) *
        (Matrix.vandermonde v).det := by
    intro i
    have hcoeff_lhs : Mpoly.det.coeff (i : ℕ) = C i := by
      rw [hlap_poly]
      change (Polynomial.lcoeff F (i : ℕ))
        (∑ j : Fin (m + 1), Polynomial.C (C j) * Polynomial.X ^ (j : ℕ)) = C i
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hji (Fin.ext h.symm)]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hprod_ms : (∏ k : Fin m, (Polynomial.X - Polynomial.C (v k))) =
        ((Finset.univ.val.map v).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.map_map]; rfl
    have hcoeff_rhs : Mpoly.det.coeff (i : ℕ) =
        (-1 : F) ^ (m - (i : ℕ)) * (Finset.univ.val.map v).esymm (m - (i : ℕ)) *
          (Matrix.vandermonde v).det := by
      rw [hpoly_prod, Polynomial.coeff_mul_C, hprod_ms, Multiset.prod_X_sub_C_coeff]
      · simp
      · simp [Nat.lt_succ_iff.mp i.2]
    exact hcoeff_lhs.symm.trans hcoeff_rhs
  rw [hlap, srEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hC_eq i]; ring

private lemma isMDS_vandermondeSnoc_iff {F : Type*} [Field F] [DecidableEq F] {n s : ℕ}
    (hs2 : 2 ≤ s) (hsn : s ≤ n) {α : Fin n → F} (hα : Function.Injective α) (w : Fin s → F) :
    IsMDS (vandermondeSnoc α w).generatedBy ↔
      ∀ v : Fin (s - 1) → F, Function.Injective v → Set.range v ⊆ Set.range α →
        srEval v (w ∘ finCongr (by omega)) ≠ 0 := by
  let eFin : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
  let G' := vandermondeSnoc α w
  have hsub_eq : (LinearMap.funLeft F F (Fin.castSucc : Fin n → Fin (n + 1))) ∘ G'.row =
      (grsVandermonde α 1 s).row := by
    ext i j; simp [G', vandermondeSnoc]
  have hli_row : LinearIndependent F G'.row :=
    LinearIndependent.of_comp (LinearMap.funLeft F F (Fin.castSucc : Fin n → Fin (n + 1)))
      (hsub_eq ▸ linearIndependent_row_grsVandermonde hα 1 (by simpa using hsn))
  have hfin : Module.finrank F G'.generatedBy = s := by
    simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G') hli_row).symm
  have hne_bot : G'.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hne_bot (Matrix.isGeneratorMatrix_generatedBy G') hli_row, hfin]
  constructor
  · intro hcols v hv hv_sub
    choose idx hidx using fun k : Fin (s - 1) ↦ hv_sub ⟨k, rfl⟩
    have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦
      hv ((hidx k₁).symm.trans ((congrArg α h).trans (hidx k₂)))
    let f : Fin ((s - 1) + 1) → Fin (n + 1) := Fin.snoc (Fin.castSucc ∘ idx) (Fin.last n)
    have hf_inj : Function.Injective f :=
      Fin.snoc_injective_of_injective ((Fin.castSucc_injective n).comp hidx_inj)
        fun ⟨k, hk⟩ ↦ castSucc_ne_last (idx k) hk
    have hli_f : LinearIndependent F (G'.col ∘ f) :=
      (linearIndepOn_range_iff hf_inj G'.col).mp
        (hcols (Set.range f) (by rw [Set.ncard_range_of_injective hf_inj]; simp; omega))
    let φ := (LinearEquiv.funCongrLeft F F eFin).toLinearMap
    have hli_f' : LinearIndependent F (fun j : Fin ((s - 1) + 1) ↦ (G'.col (f j)) ∘ eFin) :=
      (φ.linearIndependent_iff (LinearEquiv.ker _)).mpr hli_f
    let M : Matrix (Fin ((s - 1) + 1)) (Fin ((s - 1) + 1)) F :=
      vandermondeSnoc v (w ∘ eFin)
    have hM_trans : Mᵀ.row = fun j : Fin ((s - 1) + 1) ↦ (G'.col (f j)) ∘ eFin := by
      ext j i
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
        simp [M, G', f, vandermondeSnoc, eFin, hidx, Function.swap]
    have hdet_ne : M.det ≠ 0 := by
      rw [← Matrix.det_transpose]
      exact ((Matrix.isUnit_iff_isUnit_det Mᵀ).mp
        (Matrix.linearIndependent_row_iff_isUnit.mp (hM_trans.symm ▸ hli_f'))).ne_zero
    rw [det_vandermondeSnoc] at hdet_ne
    exact right_ne_zero_of_mul hdet_ne
  · intro hsr S hS
    let _ := (Set.toFinite S).fintype
    have hS_card : Fintype.card S = s := by
      rw [← Nat.card_coe_set_eq] at hS
      exact (Nat.card_eq_fintype_card (α := S)).symm.trans hS
    let f₀ : Fin s → Fin (n + 1) := Subtype.val ∘ (Fintype.equivFinOfCardEq hS_card).symm
    have hf₀_inj : Function.Injective f₀ :=
      Subtype.val_injective.comp (Fintype.equivFinOfCardEq hS_card).symm.injective
    have hf₀_range : Set.range f₀ = S := by
      ext x; simp only [f₀, Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Fintype.equivFinOfCardEq hS_card).symm i).2,
        fun hx ↦ ⟨Fintype.equivFinOfCardEq hS_card ⟨x, hx⟩, by simp⟩⟩
    by_cases hlast : Fin.last n ∈ S
    · rw [← hf₀_range, Set.mem_range] at hlast
      obtain ⟨j₀, hj₀⟩ := hlast
      let ilast : Fin ((s - 1) + 1) := Fin.last (s - 1)
      let f : Fin ((s - 1) + 1) → Fin (n + 1) := f₀ ∘ eFin ∘ Equiv.swap (eFin.symm j₀) ilast
      have hf_inj : Function.Injective f :=
        hf₀_inj.comp (eFin.injective.comp (Equiv.injective _))
      have hf_range : Set.range f = S := by
        rw [← hf₀_range]; ext x; simp only [f, Set.mem_range, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩,
          fun ⟨j, hj⟩ ↦ ⟨Equiv.swap (eFin.symm j₀) ilast (eFin.symm j), by simpa using hj⟩⟩
      have hf_last : f (Fin.last (s - 1)) = Fin.last n := by simp [f, ilast, hj₀]
      choose idx hidx using fun k : Fin (s - 1) ↦
        exists_castSucc_of_ne_last (fun h ↦ hf_inj.ne (castSucc_ne_last k) (h.trans hf_last.symm))
      have hidx_inj : Function.Injective idx := fun k₁ k₂ h ↦ by
        have hcast : Fin.castSucc (idx k₁) = Fin.castSucc (idx k₂) := congrArg Fin.castSucc h
        rw [← hidx k₁, ← hidx k₂] at hcast
        exact Fin.castSucc_injective (s - 1) (hf_inj hcast)
      let v : Fin (s - 1) → F := α ∘ idx
      have hsr_v : srEval v (w ∘ eFin) ≠ 0 :=
        hsr v (hα.comp hidx_inj) (by rintro _ ⟨k, rfl⟩; exact ⟨idx k, rfl⟩)
      let M : Matrix (Fin ((s - 1) + 1)) (Fin ((s - 1) + 1)) F :=
        vandermondeSnoc v (w ∘ eFin)
      have hM_det : M.det ≠ 0 := by
        rw [det_vandermondeSnoc]
        exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (hα.comp hidx_inj)) hsr_v
      have hM_trans : Mᵀ.row = fun j : Fin ((s - 1) + 1) ↦ (G'.col (f j)) ∘ eFin := by
        ext j i
        refine Fin.lastCases ?_ (fun k ↦ ?_) j <;>
          simp [M, G', vandermondeSnoc, hf_last, hidx, v, eFin, Function.swap]
      rw [← hf_range, linearIndepOn_range_iff hf_inj]
      let φ := (LinearEquiv.funCongrLeft F F eFin).toLinearMap
      refine (φ.linearIndependent_iff (LinearEquiv.ker _)).mp ?_
      change LinearIndependent F (fun j : Fin ((s - 1) + 1) ↦ (G'.col (f j)) ∘ eFin)
      rw [← hM_trans]
      exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Mᵀ) (by rwa [Matrix.det_transpose])
    · have hf₀_ne_last : ∀ j : Fin s, f₀ j ≠ Fin.last n := fun j h ↦
        hlast (hf₀_range ▸ ⟨j, h⟩)
      choose idx hidx using fun j : Fin s ↦ exists_castSucc_of_ne_last (hf₀_ne_last j)
      have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
        have hcast : Fin.castSucc (idx j₁) = Fin.castSucc (idx j₂) := congrArg Fin.castSucc h
        rw [← hidx j₁, ← hidx j₂] at hcast
        exact hf₀_inj hcast
      let M : Matrix (Fin s) (Fin s) F := Matrix.vandermonde (α ∘ idx)
      have hM_eq : M.row = G'.col ∘ f₀ := by
        ext j i; simp [M, G', vandermondeSnoc, hidx j, Function.swap]
      rw [← hf₀_range, linearIndepOn_range_iff hf₀_inj, ← hM_eq]
      exact Matrix.linearIndependent_rows_of_det_ne_zero
        (Matrix.det_vandermonde_ne_zero_iff.mpr (hα.comp hidx_inj))

private lemma srEval_fin_one {F : Type*} [CommRing F] (v : Fin 1 → F) (w : Fin 2 → F) :
    srEval v w = w 1 - w 0 * v 0 := by
  rw [srEval, Fin.sum_univ_two]
  simp [Finset.univ_unique, Multiset.esymm, Multiset.powersetCard_one]
  ring

private lemma srEval_fin_two {F : Type*} [CommRing F] (v : Fin 2 → F) (w : Fin 3 → F) :
    srEval v w = w 2 - w 1 * (v 0 + v 1) + w 0 * (v 0 * v 1) := by
  rw [srEval, Fin.sum_univ_three]
  have hms : (Finset.univ.val.map v) = v 0 ::ₘ {v 1} := by rw [Fin.univ_succ]; simp
  simp [hms]; ring

private lemma srEval_snoc {F : Type*} [CommRing F] {m : ℕ}
    (v : Fin m → F) (a : F) (w : Fin (m + 2) → F) :
    srEval (Fin.snoc v a) w =
      srEval v (fun i : Fin (m + 1) ↦ w i.succ - a * w i.castSucc) := by
  let S : Multiset F := Finset.univ.val.map v
  have hS_snoc : Finset.univ.val.map (Fin.snoc v a) = a ::ₘ S := by
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    rw [huniv, Finset.insert_val_of_notMem (by simp), Multiset.map_cons,
      Fin.snoc_last, Finset.map_val, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun k _ ↦ by simp
  let E : ℕ → F := fun k ↦ (-1 : F) ^ k * S.esymm k
  let E' : ℕ → F := fun k ↦ (-1 : F) ^ k * (a ::ₘ S).esymm k
  have hE'_rec : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → E' k = E k - a * E (k - 1) := by
    intro k hk1 hk
    let P : F[X] := (S.map fun t ↦ Polynomial.X - Polynomial.C t).prod
    let P' : F[X] := ((a ::ₘ S).map fun t ↦ Polynomial.X - Polynomial.C t).prod
    have hP_rel : P' = (Polynomial.X - Polynomial.C a) * P := by simp [P', P]
    have hScard : S.card = m := by simp [S]
    rcases eq_or_ne k (m + 1) with rfl | hkm1
    · have hE'm1 : E' (m + 1) = P'.coeff 0 := by
        have hcard : (a ::ₘ S).card = m + 1 := by simp [S]
        have h0 := Multiset.prod_X_sub_C_coeff (a ::ₘ S) (Nat.zero_le _)
        rw [hcard, Nat.sub_zero] at h0
        exact h0.symm
      have hEm : E m = P.coeff 0 := by
        have h0 := Multiset.prod_X_sub_C_coeff S (Nat.zero_le _)
        rw [hScard, Nat.sub_zero] at h0
        exact h0.symm
      have hEm1' : E (m + 1) = 0 := by
        simp [E, Multiset.esymm_of_card_lt (by omega : S.card < m + 1)]
      rw [hE'm1, hP_rel, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_mul, zero_sub, hEm1', ← hEm]
      change -(a * E m) = 0 - a * E m
      ring
    · have hcoeff_lhs : P'.coeff (m + 1 - k) = E' k := by
        have hcard : (a ::ₘ S).card = m + 1 := by simp [S]
        have hle : m + 1 - k ≤ (a ::ₘ S).card := by omega
        have hidx : (a ::ₘ S).card - (m + 1 - k) = k := by omega
        rw [Multiset.prod_X_sub_C_coeff (a ::ₘ S) hle, hidx]
      have hcoeff_rhs : ((Polynomial.X - Polynomial.C a) * P).coeff (m + 1 - k) =
          E k - a * E (k - 1) := by
        rw [sub_mul, Polynomial.coeff_sub,
          show m + 1 - k = (m - k) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        have h1 : P.coeff (m - k) = E k := by
          have hle : m - k ≤ S.card := by omega
          have hidx : S.card - (m - k) = k := by omega
          rw [Multiset.prod_X_sub_C_coeff S hle, hidx]
        have h2 : P.coeff ((m - k) + 1) = E (k - 1) := by
          have hle : (m - k) + 1 ≤ S.card := by omega
          have hidx : S.card - ((m - k) + 1) = k - 1 := by omega
          rw [Multiset.prod_X_sub_C_coeff S hle, hidx]
        rw [h1, h2]
      rw [← hcoeff_lhs, hP_rel, hcoeff_rhs]
  have hEm1 : E (m + 1) = 0 := by
    have hlt : S.card < m + 1 := by simp [S]
    simp [E, Multiset.esymm_of_card_lt hlt]
  have hsr_lhs : srEval (Fin.snoc v a) w =
      ∑ i : Fin (m + 2), w i * E' (m + 1 - (i : ℕ)) := by
    unfold srEval; rw [hS_snoc]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [E']; ring
  have hsr_rhs : srEval v (fun i : Fin (m + 1) ↦ w i.succ - a * w i.castSucc) =
      ∑ i : Fin (m + 1), (w i.succ - a * w i.castSucc) * E (m - (i : ℕ)) := by
    unfold srEval; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [E, S]; ring
  rw [hsr_lhs, hsr_rhs, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, hE'_rec (m + 1) (by omega) le_rfl, hEm1, zero_sub,
    Fin.val_succ, Nat.succ_sub_succ_eq_sub]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, E', E, Multiset.esymm_zero, pow_zero,
    mul_one]
  have hterm' : ∀ i : Fin m,
      w i.castSucc.succ * ((-1 : F) ^ (m - (i : ℕ)) * (a ::ₘ S).esymm (m - (i : ℕ))) =
        w i.castSucc.succ * ((-1 : F) ^ (m - (i : ℕ)) * S.esymm (m - (i : ℕ))) -
          a * w i.castSucc.succ * ((-1 : F) ^ (m - 1 - (i : ℕ)) * S.esymm (m - 1 - (i : ℕ))) :=
    fun i ↦ by
      have hrec := hE'_rec (m - (i : ℕ)) (by omega) (by omega)
      dsimp [E', E] at hrec
      rw [hrec, show m - (i : ℕ) - 1 = m - 1 - (i : ℕ) by omega]
      ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm' i), Finset.sum_sub_distrib]
  have htail :
      a * w 0 * ((-1 : F) ^ m * S.esymm m) +
        ∑ i : Fin m,
          a * w i.castSucc.succ * ((-1 : F) ^ (m - 1 - (i : ℕ)) * S.esymm (m - 1 - (i : ℕ))) =
      (∑ i : Fin m,
        a * w i.castSucc.castSucc * ((-1 : F) ^ (m - (i : ℕ)) * S.esymm (m - (i : ℕ)))) +
        a * w (Fin.last m).castSucc := by
    rcases m with _ | m
    · simp
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_sub_succ_eq_sub, Nat.sub_self,
        Multiset.esymm_zero, pow_zero, mul_one, Fin.val_zero, Nat.sub_zero,
        Fin.castSucc_zero, Fin.val_succ, Fin.castSucc_succ]
      have hlast_w : (Fin.last m).castSucc.succ = (Fin.last (m + 1)).castSucc := Fin.ext rfl
      rw [hlast_w]
      ring
  have hdistrib :
      ∑ i : Fin m,
        (w i.castSucc.succ - a * w i.castSucc.castSucc) *
          ((-1 : F) ^ (m - (i : ℕ)) * S.esymm (m - (i : ℕ))) =
      (∑ i : Fin m,
        w i.castSucc.succ * ((-1 : F) ^ (m - (i : ℕ)) * S.esymm (m - (i : ℕ)))) -
        ∑ i : Fin m,
          a * w i.castSucc.castSucc * ((-1 : F) ^ (m - (i : ℕ)) * S.esymm (m - (i : ℕ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdistrib]
  linear_combination -htail

private lemma two_eq_zero_of_even_card {F : Type*} [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) : (2 : F) = 0 := by
  have hchar : ringChar F = 2 :=
    FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp heven)
  have _ : CharP F 2 := ringChar.of_eq hchar
  exact CharTwo.two_eq_zero

private lemma forall_srEval_ne_zero_of_forms {F : Type*} [Field F] [Fintype F] {n s : ℕ}
    (hs2 : 2 ≤ s) {α : Fin n → F} (w : Fin s → F)
    (hw : (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin s ↦ a * δ ^ (i : ℕ)) ∨
      (∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨s - 1, by omega⟩ a) ∨
      (Even (Fintype.card F) ∧ s = 3 ∧ ∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨1, by omega⟩ a)) :
    ∀ v : Fin (s - 1) → F, Function.Injective v → Set.range v ⊆ Set.range α →
      srEval v (w ∘ finCongr (by omega)) ≠ 0 := by
  intro v hv hv_sub
  rcases hw with ⟨a, ha0, δ, hδ, rfl⟩ | ⟨a, ha0, rfl⟩ | ⟨heven, hs3, a, ha0, rfl⟩
  · have hscale : srEval v ((fun i : Fin s ↦ a * δ ^ (i : ℕ)) ∘ finCongr (by omega)) =
        a * srEval v (fun i : Fin ((s - 1) + 1) ↦ δ ^ (i : ℕ)) := by
      unfold srEval; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring
    rw [hscale]
    refine mul_ne_zero ha0 ?_
    have hdet := det_vandermondeSnoc v (fun i : Fin ((s - 1) + 1) ↦ δ ^ (i : ℕ))
    have hmat : vandermondeSnoc v (fun i : Fin ((s - 1) + 1) ↦ δ ^ (i : ℕ)) =
        (Matrix.vandermonde (Fin.snoc v δ))ᵀ := by
      ext i j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [vandermondeSnoc]
    rw [hmat, Matrix.det_transpose] at hdet
    have hdet_ne : (Matrix.vandermonde (Fin.snoc v δ)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr
        (Fin.snoc_injective_of_injective hv fun h ↦ hδ (hv_sub h))
    rw [hdet] at hdet_ne
    exact right_ne_zero_of_mul hdet_ne
  · unfold srEval
    rw [Finset.sum_eq_single (Fin.last (s - 1))]
    · have hlast_eq : finCongr (by omega : (s - 1) + 1 = s) (Fin.last (s - 1)) =
          (⟨s - 1, by omega⟩ : Fin s) := Fin.ext rfl
      simp [Function.comp_apply, hlast_eq, ha0]
    · intro i _ hi
      have hi' : finCongr (by omega : (s - 1) + 1 = s) i ≠ (⟨s - 1, by omega⟩ : Fin s) := fun h ↦
        hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [Function.comp_apply, Pi.single_eq_of_ne hi', zero_mul, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · subst hs3
    have hcomp : ((Pi.single (⟨1, by omega⟩ : Fin 3) a) ∘ finCongr (by omega : 3 - 1 + 1 = 3)) =
        Pi.single (⟨1, by omega⟩ : Fin 3) a := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, srEval_fin_two]
    simp only [Fin.isValue, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ ⟨1, by omega⟩),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ ⟨1, by omega⟩),
      zero_sub, zero_mul, add_zero, neg_ne_zero]
    change (Pi.single (⟨1, by omega⟩ : Fin 3) a : Fin 3 → F) ⟨1, by omega⟩ * (v 0 + v 1) ≠ 0
    rw [Pi.single_eq_same]
    refine mul_ne_zero ha0 fun hsum ↦ ?_
    have htwo : (2 : F) = 0 := two_eq_zero_of_even_card heven
    have hv01 : v 0 = v 1 := by
      have hsub : v 0 - v 1 = (v 0 + v 1) - 2 * v 1 := by ring
      rw [hsum, htwo] at hsub
      exact sub_eq_zero.mp (by simpa using hsub)
    exact (by decide : (0 : Fin 2) ≠ 1) (hv hv01)

private lemma sr_base_two {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hsn : 2 * 2 + Fintype.card F - 1 ≤ 2 * n) {α : Fin n → F} (w : Fin 2 → F)
    (hsr : ∀ v : Fin 1 → F, Function.Injective v → Set.range v ⊆ Set.range α →
      srEval v (w ∘ finCongr (by omega)) ≠ 0) :
    (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin 2 ↦ a * δ ^ (i : ℕ)) ∨
      (∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨1, by omega⟩ a) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnpos : 0 < n := by omega
  have hne_all : ∀ j : Fin n, w 1 - w 0 * α j ≠ 0 := fun j ↦ by
    have hv := hsr (fun _ : Fin 1 ↦ α j)
      (Function.injective_of_subsingleton (α := Fin 1) (β := F) _)
      (by rintro _ ⟨_, rfl⟩; exact ⟨j, rfl⟩)
    rwa [srEval_fin_one] at hv
  by_cases hw0 : w 0 = 0
  · refine Or.inr ⟨w 1, by simpa [hw0] using hne_all ⟨0, hnpos⟩, ?_⟩
    ext i; fin_cases i <;> simp [hw0]
  · refine Or.inl ⟨w 0, hw0, w 1 / w 0, ?_, ?_⟩
    · rintro ⟨j, hj⟩; apply hne_all j; rw [hj, mul_div_cancel₀ _ hw0, sub_self]
    · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hw0]

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · have h0 : (1 : F) = 0 := by simpa [h1] using ringChar.spec F 1
    exact one_ne_zero h0
  · exact hchar h2'

private lemma sr_base_three_w0_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hsn : 2 * 3 + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin 3 → F) (hw0 : w 0 = 0)
    (hsr : ∀ v : Fin 2 → F, Function.Injective v → Set.range v ⊆ Set.range α → srEval v w ≠ 0) :
    (∃ a : F, a ≠ 0 ∧ Pi.single ⟨2, by omega⟩ a = w) ∨
      (Even (Fintype.card F) ∧ ∃ a : F, a ≠ 0 ∧ Pi.single ⟨1, by omega⟩ a = w) := by
  classical
  let B : Finset F := Finset.univ.image α
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → w 2 - w 1 * (x + y) ≠ 0 := by
    intro x hx y hy hxy
    let v : Fin 2 → F := ![x, y]
    have hv_inj : Function.Injective v := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have hv_sub : Set.range v ⊆ Set.range α := by
      obtain ⟨jx, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨jy, -, rfl⟩ := Finset.mem_image.mp hy
      rintro z ⟨i, rfl⟩; fin_cases i
      · exact ⟨jx, rfl⟩
      · exact ⟨jy, rfl⟩
    have hval := hsr v hv_inj hv_sub
    rw [srEval_fin_two, hw0] at hval
    simpa [v] using hval
  by_cases hw1 : w 1 = 0
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    refine Or.inl ⟨w 2, by simpa [hw1] using hpair x hx y hy hxy, ?_⟩
    ext i; fin_cases i <;> simp [hw0, hw1]
  · let u : F := w 2 / w 1
    let S : Finset F := B.filter fun x ↦ u - x ≠ x
    have hS_map : S.image (fun x ↦ u - x) ⊆ Finset.univ \ B := by
      intro z hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter] at hxS
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      apply hpair x hxS.1 (u - x) hmem (Ne.symm hxS.2)
      rw [add_sub_cancel, mul_div_cancel₀ _ hw1, sub_self]
    have hS_le : S.card ≤ Fintype.card F - n := by
      calc S.card = (S.image fun x ↦ u - x).card :=
            (Finset.card_image_of_injective _ sub_right_injective).symm
        _ ≤ (Finset.univ \ B).card := Finset.card_le_card hS_map
        _ = Fintype.card F - n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hB_card]
    rcases Nat.even_or_odd (Fintype.card F) with heven | hodd
    · have htwo : (2 : F) = 0 := two_eq_zero_of_even_card heven
      have hsub_self : ∀ x : F, u - x = x ↔ u = 0 := fun x ↦ by
        have h2x : x + x = 0 := by
          calc x + x = 2 * x := (two_mul x).symm
            _ = 0 := by rw [htwo, zero_mul]
        exact ⟨fun h ↦ by have hu := sub_eq_iff_eq_add.mp h; rwa [h2x] at hu,
          fun hu0 ↦ by rw [hu0, zero_sub]; exact neg_eq_iff_add_eq_zero.mpr h2x⟩
      by_cases hu0 : u = 0
      · have hw2 : w 2 = 0 := by
          have := mul_div_cancel₀ (w 2) hw1
          rw [← this, show w 2 / w 1 = u from rfl, hu0, mul_zero]
        refine Or.inr ⟨heven, w 1, hw1, ?_⟩
        ext i; fin_cases i <;> simp [hw0, hw2]
      · exfalso
        have hSB : S = B := by ext x; simp [S, hsub_self x, hu0]
        rw [hSB, hB_card] at hS_le
        omega
    · exfalso
      have hchar_ne : ringChar F ≠ 2 := fun h2 ↦
        Nat.not_even_iff_odd.mpr hodd
          (Nat.even_iff.mpr (FiniteField.even_card_iff_char_two.mp h2))
      have htwo_ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar_ne
      have hfixed_sub : B \ S ⊆ {u / 2} := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_ne_iff] at hx
        rw [Finset.mem_singleton]
        have h2x : 2 * x = u := by linear_combination -(hx.2 hx.1)
        exact eq_div_of_mul_eq htwo_ne (by simpa [mul_comm] using h2x)
      have hBS_le : (B \ S).card ≤ 1 :=
        (Finset.card_le_card hfixed_sub).trans (Finset.card_singleton _).le
      have hcard_sum : (B \ S).card + S.card = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B), hB_card]
      omega

private lemma sr_base_three_w0_ne_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hsn : 2 * 3 + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin 3 → F) (hw0 : w 0 ≠ 0)
    (hsr : ∀ v : Fin 2 → F, Function.Injective v → Set.range v ⊆ Set.range α → srEval v w ≠ 0) :
    ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin 3 ↦ w 0 * δ ^ (i : ℕ) := by
  classical
  let B : Finset F := Finset.univ.image α
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let c₁ : F := w 1 / w 0
  let c₂ : F := w 2 / w 0
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x * y - c₁ * (x + y) + c₂ ≠ 0 := by
    intro x hx y hy hxy
    let v : Fin 2 → F := ![x, y]
    have hv_inj : Function.Injective v := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have hv_sub : Set.range v ⊆ Set.range α := by
      obtain ⟨jx, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨jy, -, rfl⟩ := Finset.mem_image.mp hy
      rintro z ⟨i, rfl⟩; fin_cases i
      · exact ⟨jx, rfl⟩
      · exact ⟨jy, rfl⟩
    have hval := hsr v hv_inj hv_sub
    rw [srEval_fin_two] at hval
    intro h0; apply hval
    have hrel : w 2 - w 1 * (x + y) + w 0 * (x * y) = w 0 * (x * y - c₁ * (x + y) + c₂) := by
      dsimp [c₁, c₂]; field_simp [hw0]; ring
    simp [v, hrel, h0]
  let Δ : F := c₁ ^ 2 - c₂
  by_cases hΔ : Δ = 0
  · have hc₂ : c₂ = c₁ ^ 2 := (sub_eq_zero.mp hΔ).symm
    have hc₁_notMem : c₁ ∉ B := by
      intro hc₁B
      obtain ⟨y, hyB, hyc₁⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) c₁
      apply hpair c₁ hc₁B y hyB hyc₁.symm
      rw [hc₂]; ring
    refine ⟨c₁, fun ⟨j, hj⟩ ↦ hc₁_notMem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩), ?_⟩
    ext i; fin_cases i
    · simp
    · simp [c₁, mul_div_cancel₀ _ hw0]
    · have hw2 : w 2 = w 0 * c₂ := (mul_div_cancel₀ (w 2) hw0).symm
      simp [hw2, hc₂]
  · exfalso
    let T : F → F := fun x ↦ c₁ + Δ / (x - c₁)
    have hTT : ∀ x : F, x ≠ c₁ → T (T x) = x := fun x hx ↦ by
      have hsub : x - c₁ ≠ 0 := sub_ne_zero.mpr hx
      dsimp only [T]
      rw [add_sub_cancel_left, div_div_eq_mul_div, mul_div_cancel_left₀ _ hΔ, add_sub_cancel]
    have hT_root : ∀ x : F, x ≠ c₁ → x * T x - c₁ * (x + T x) + c₂ = 0 := fun x hx ↦ by
      have hsub : x - c₁ ≠ 0 := sub_ne_zero.mpr hx
      dsimp only [T, Δ]
      field_simp [hsub]
      ring
    have hT_fix : ∀ x : F, x ≠ c₁ → (T x = x ↔ (x - c₁) ^ 2 = Δ) := fun x hx ↦ by
      have hsub : x - c₁ ≠ 0 := sub_ne_zero.mpr hx
      constructor
      · intro h
        have h1 : Δ / (x - c₁) = x - c₁ := by dsimp [T] at h; linear_combination h
        rw [sq, ← (div_eq_iff hsub).mp h1]
      · intro h
        have h1 : Δ / (x - c₁) = x - c₁ := (div_eq_iff hsub).mpr (by rw [← sq]; exact h.symm)
        dsimp [T]; linear_combination h1
    let Pfix : F[X] := (Polynomial.X - Polynomial.C c₁) ^ 2 - Polynomial.C Δ
    have hPfix_ne : Pfix ≠ 0 := fun h0 ↦ by
      have hcoeff2 := congrArg (fun p : F[X] ↦ p.coeff 2) h0
      have hc2 : Pfix.coeff 2 = 1 := by simp [Pfix, sq, sub_mul, mul_sub]
      rw [hc2, Polynomial.coeff_zero] at hcoeff2
      exact one_ne_zero hcoeff2
    have hPfix_deg : Pfix.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_pow_le).trans (by simp)
    let Fix : Finset F := Finset.univ.filter fun x ↦ (x - c₁) ^ 2 = Δ
    have hFix_le : Fix.card ≤ 2 := by
      have hsub : Fix.val ≤ Pfix.roots :=
        (Multiset.le_iff_subset Fix.nodup).mpr fun x hx ↦ by
          rw [Finset.mem_val, Finset.mem_filter] at hx
          rw [Polynomial.mem_roots hPfix_ne, Polynomial.IsRoot.def]
          simp [Pfix, hx.2]
      exact (Multiset.card_le_card hsub).trans ((Polynomial.card_roots' Pfix).trans hPfix_deg)
    let Bad : Finset F := insert c₁ Fix
    have hBad_le : Bad.card ≤ 3 := (Finset.card_insert_le c₁ Fix).trans (by omega)
    let G : Finset F := B \ Bad
    have hG_map : G.image T ⊆ Finset.univ \ B := by
      intro z hz
      obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hxG
      push Not at hxG
      obtain ⟨hxB, hxc₁, hnotFix⟩ := hxG
      have hTx_ne : T x ≠ x := fun h ↦
        hnotFix (Finset.mem_univ x) ((hT_fix x hxc₁).mp h)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hTxB ↦ ?_⟩
      exact hpair x hxB (T x) hTxB hTx_ne.symm (hT_root x hxc₁)
    have hG_inj : Set.InjOn T (G : Set F) := fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert] at hx hy
      push Not at hx hy
      rw [← hTT x hx.2.1, ← hTT y hy.2.1, hxy]
    have hG_le : G.card ≤ Fintype.card F - n := by
      calc G.card = (G.image T).card := (Finset.card_image_of_injOn hG_inj).symm
        _ ≤ (Finset.univ \ B).card := Finset.card_le_card hG_map
        _ = Fintype.card F - n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hB_card]
    have hn_le_q : n ≤ Fintype.card F := by
      rw [← hB_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ B)
    have hG_ge : n - 3 ≤ G.card := by
      have hdiff : B.card - Bad.card ≤ G.card := Finset.le_card_sdiff Bad B
      rw [hB_card] at hdiff
      omega
    omega

private lemma sr_base_three {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hsn : 2 * 3 + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin 3 → F)
    (hsr : ∀ v : Fin 2 → F, Function.Injective v → Set.range v ⊆ Set.range α → srEval v w ≠ 0) :
    (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin 3 ↦ a * δ ^ (i : ℕ)) ∨
      (∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨2, by omega⟩ a) ∨
      (Even (Fintype.card F) ∧ ∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨1, by omega⟩ a) := by
  by_cases hw0 : w 0 = 0
  · rcases sr_base_three_w0_zero hsn hα w hw0 hsr with ⟨a, ha0, rfl⟩ | ⟨heven, a, ha0, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha0, rfl⟩)
    · exact Or.inr (Or.inr ⟨heven, a, ha0, rfl⟩)
  · obtain ⟨δ, hδ, hw⟩ := sr_base_three_w0_ne_zero hsn hα w hw0 hsr
    exact Or.inl ⟨w 0, hw0, δ, hδ, hw⟩

private lemma quadratic_relations_of_ind_step {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hsn : 2 * (k + 4) + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin (k + 4) → F)
    (hsr : ∀ v : Fin (k + 3) → F, Function.Injective v → Set.range v ⊆ Set.range α → srEval v w ≠ 0)
    (ih : ∀ {n' : ℕ}, 2 * (k + 3) + Fintype.card F - 1 ≤ 2 * n' →
      ∀ {α' : Fin n' → F}, Function.Injective α' → ∀ w' : Fin (k + 3) → F,
        (∀ v' : Fin (k + 2) → F, Function.Injective v' → Set.range v' ⊆ Set.range α' →
          srEval v' w' ≠ 0) →
        (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α' ∧ w' = fun i : Fin (k + 3) ↦ a * δ ^ (i : ℕ)) ∨
          (∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨k + 2, by omega⟩ a) ∨
          (Even (Fintype.card F) ∧ k + 3 = 3 ∧ ∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨1, by omega⟩ a)) :
    ∀ i : Fin (k + 1),
      w ⟨i.1 + 1, by omega⟩ ^ 2 = w ⟨i.1, by omega⟩ * w ⟨i.1 + 2, by omega⟩ ∧
        w ⟨i.1, by omega⟩ * w ⟨i.1 + 3, by omega⟩ =
          w ⟨i.1 + 1, by omega⟩ * w ⟨i.1 + 2, by omega⟩ ∧
        w ⟨i.1 + 2, by omega⟩ ^ 2 = w ⟨i.1 + 1, by omega⟩ * w ⟨i.1 + 3, by omega⟩ := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn5 : 5 ≤ n := by omega
  let eN : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
  have hpoint : ∀ j : Fin n,
      (∀ i : Fin (k + 1),
        (w ⟨i.1 + 2, by omega⟩ - α j * w ⟨i.1 + 1, by omega⟩) ^ 2 -
          (w ⟨i.1 + 1, by omega⟩ - α j * w ⟨i.1, by omega⟩) *
            (w ⟨i.1 + 3, by omega⟩ - α j * w ⟨i.1 + 2, by omega⟩) = 0) ∨
      (k = 0 ∧ w ⟨1, by omega⟩ - α j * w ⟨0, by omega⟩ = 0 ∧
        w ⟨3, by omega⟩ - α j * w ⟨2, by omega⟩ = 0) := by
    intro j
    let α' : Fin (n - 1) → F := fun r ↦ α (eN.symm ((eN j).succAbove r))
    have hα' : Function.Injective α' :=
      hα.comp (eN.symm.injective.comp Fin.succAbove_right_injective)
    let w' : Fin (k + 3) → F := fun r ↦ w r.succ - α j * w r.castSucc
    have hsr' : ∀ v' : Fin (k + 2) → F, Function.Injective v' → Set.range v' ⊆ Set.range α' →
        srEval v' w' ≠ 0 := by
      intro v' hv' hv'_sub
      have hnot_mem : α j ∉ Set.range v' := by
        rintro ⟨t, ht⟩
        obtain ⟨r, hr⟩ := hv'_sub ⟨t, rfl⟩
        exact Fin.succAbove_ne (eN j) r (eN.symm.injective (hα (hr.trans ht)))
      have hsnoc_sub : Set.range (Fin.snoc v' (α j)) ⊆ Set.range α := by
        rw [Fin.range_snoc]; rintro z (rfl | ⟨t, rfl⟩)
        · exact ⟨j, rfl⟩
        · obtain ⟨r, hr⟩ := hv'_sub ⟨t, rfl⟩; exact ⟨_, hr⟩
      have hval := hsr (Fin.snoc v' (α j)) (Fin.snoc_injective_of_injective hv' hnot_mem) hsnoc_sub
      rwa [srEval_snoc v' (α j) w] at hval
    rcases ih (by omega) hα' w' hsr' with
      ⟨a, -, δ, -, hw'⟩ | ⟨a, -, hw'⟩ | ⟨_, hk3, a, -, hw'⟩
    · refine Or.inl fun i ↦ ?_
      have h0 := congrFun hw' ⟨i.1, by omega⟩
      have h1 := congrFun hw' ⟨i.1 + 1, by omega⟩
      have h2 := congrFun hw' ⟨i.1 + 2, by omega⟩
      dsimp [w'] at h0 h1 h2; rw [h0, h1, h2]; ring
    · refine Or.inl fun i ↦ ?_
      have hi0 : (⟨i.1, by omega⟩ : Fin (k + 3)) ≠ ⟨k + 2, by omega⟩ :=
        Fin.ne_of_lt (by simp; omega)
      have hi1 : (⟨i.1 + 1, by omega⟩ : Fin (k + 3)) ≠ ⟨k + 2, by omega⟩ :=
        Fin.ne_of_lt (by simp; omega)
      have h0 := congrFun hw' ⟨i.1, by omega⟩
      have h1 := congrFun hw' ⟨i.1 + 1, by omega⟩
      rw [Pi.single_eq_of_ne hi0] at h0
      rw [Pi.single_eq_of_ne hi1] at h1
      dsimp [w'] at h0 h1; rw [h0, h1]; ring
    · refine Or.inr ⟨by omega, ?_, ?_⟩
      · have h0 := congrFun hw' ⟨0, by omega⟩
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp))] at h0
        exact h0
      · have h2 := congrFun hw' ⟨2, by omega⟩
        rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp))] at h2
        exact h2
  have hex_good_set : ∃ J : Finset (Fin n), 4 ≤ J.card ∧ ∀ j ∈ J, ∀ i : Fin (k + 1),
      (w ⟨i.1 + 2, by omega⟩ - α j * w ⟨i.1 + 1, by omega⟩) ^ 2 -
        (w ⟨i.1 + 1, by omega⟩ - α j * w ⟨i.1, by omega⟩) *
          (w ⟨i.1 + 3, by omega⟩ - α j * w ⟨i.1 + 2, by omega⟩) = 0 := by
    by_cases hall : ∀ j : Fin n, ∀ i : Fin (k + 1),
        (w ⟨i.1 + 2, by omega⟩ - α j * w ⟨i.1 + 1, by omega⟩) ^ 2 -
          (w ⟨i.1 + 1, by omega⟩ - α j * w ⟨i.1, by omega⟩) *
            (w ⟨i.1 + 3, by omega⟩ - α j * w ⟨i.1 + 2, by omega⟩) = 0
    · exact ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega, fun j _ ↦ hall j⟩
    · push Not at hall
      obtain ⟨j₀, i₀, hj₀_bad⟩ := hall
      obtain ⟨hk0, hj₀_1, hj₀_3⟩ := (hpoint j₀).resolve_left fun h ↦ hj₀_bad (h i₀)
      have hw02_ne : w ⟨0, by omega⟩ ≠ 0 ∨ w ⟨2, by omega⟩ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hw1 : w ⟨1, by omega⟩ = 0 := by
          have h := hj₀_1; rw [hboth.1, mul_zero, sub_zero] at h; exact h
        have hw3 : w ⟨3, by omega⟩ = 0 := by
          have h := hj₀_3; rw [hboth.2, mul_zero, sub_zero] at h; exact h
        subst hk0
        have hw_zero : w = 0 := by
          ext r; fin_cases r
          · exact hboth.1
          · exact hw1
          · exact hboth.2
          · exact hw3
        have hval := hsr (fun t : Fin 3 ↦ α ⟨t.1, by omega⟩)
          (hα.comp fun a b h ↦ Fin.ext (Fin.mk.inj h))
          (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
        simp [srEval, hw_zero] at hval
      refine ⟨Finset.univ.erase j₀, ?_, fun j hj ↦ ?_⟩
      · rw [Finset.card_erase_eq_ite, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j₀)).elim,
          Finset.card_univ, Fintype.card_fin]
        omega
      · have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        refine (hpoint j).resolve_right ?_
        rintro ⟨_, hj1, hj3⟩
        rcases hw02_ne with hw0_ne | hw2_ne
        · apply hj_ne (hα _)
          have h1 : α j * w ⟨0, by omega⟩ = α j₀ * w ⟨0, by omega⟩ := by
            linear_combination -hj1 + hj₀_1
          exact mul_right_cancel₀ hw0_ne h1
        · apply hj_ne (hα _)
          have h2 : α j * w ⟨2, by omega⟩ = α j₀ * w ⟨2, by omega⟩ := by
            linear_combination -hj3 + hj₀_3
          exact mul_right_cancel₀ hw2_ne h2
  obtain ⟨J, hJ_card, hJ_eq⟩ := hex_good_set
  intro i
  let c0 : F := w ⟨i.1 + 1, by omega⟩ ^ 2 - w ⟨i.1, by omega⟩ * w ⟨i.1 + 2, by omega⟩
  let c1 : F := w ⟨i.1, by omega⟩ * w ⟨i.1 + 3, by omega⟩ -
    w ⟨i.1 + 1, by omega⟩ * w ⟨i.1 + 2, by omega⟩
  let c2 : F := w ⟨i.1 + 2, by omega⟩ ^ 2 - w ⟨i.1 + 1, by omega⟩ * w ⟨i.1 + 3, by omega⟩
  let Q : F[X] := Polynomial.C c2 + Polynomial.C c1 * Polynomial.X +
    Polynomial.C c0 * Polynomial.X ^ 2
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hQ_deg : Q.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hroots_sub : (J.image α).val ≤ Q.roots :=
      (Multiset.le_iff_subset (J.image α).nodup).mpr fun x hx ↦ by
        rw [Finset.mem_val] at hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        have hrel := hJ_eq j hj i
        simp only [Q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_pow]
        dsimp only [c0, c1, c2]
        linear_combination hrel
    have hcard_le : (J.image α).card ≤ 2 :=
      (Multiset.card_le_card hroots_sub).trans ((Polynomial.card_roots' Q).trans hQ_deg)
    rw [Finset.card_image_of_injective _ hα] at hcard_le
    omega
  exact ⟨sub_eq_zero.mp (by simpa [Q] using congrArg (fun p : F[X] ↦ p.coeff 2) hQ_zero),
    sub_eq_zero.mp (by simpa [Q] using congrArg (fun p : F[X] ↦ p.coeff 1) hQ_zero),
    sub_eq_zero.mp (by simpa [Q] using congrArg (fun p : F[X] ↦ p.coeff 0) hQ_zero)⟩

private lemma sr_ind_step {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hsn : 2 * (k + 4) + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin (k + 4) → F)
    (hsr : ∀ v : Fin (k + 3) → F, Function.Injective v → Set.range v ⊆ Set.range α → srEval v w ≠ 0)
    (ih : ∀ {n' : ℕ}, 2 * (k + 3) + Fintype.card F - 1 ≤ 2 * n' →
      ∀ {α' : Fin n' → F}, Function.Injective α' → ∀ w' : Fin (k + 3) → F,
        (∀ v' : Fin (k + 2) → F, Function.Injective v' → Set.range v' ⊆ Set.range α' →
          srEval v' w' ≠ 0) →
        (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α' ∧ w' = fun i : Fin (k + 3) ↦ a * δ ^ (i : ℕ)) ∨
          (∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨k + 2, by omega⟩ a) ∨
          (Even (Fintype.card F) ∧ k + 3 = 3 ∧ ∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨1, by omega⟩ a)) :
    (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin (k + 4) ↦ a * δ ^ (i : ℕ)) ∨
      (∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨k + 3, by omega⟩ a) := by
  have hrel := quadratic_relations_of_ind_step hsn hα w hsr
    (fun hsn' _ hα_inj' w' hsr' ↦ ih hsn' hα_inj' w' (by simpa using hsr'))
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn5 : 5 ≤ n := by omega
  let v₀ : Fin (k + 3) → F := fun t ↦ α ⟨t.1, by omega⟩
  have hv₀_inj : Function.Injective v₀ := hα.comp fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hv₀_sub : Set.range v₀ ⊆ Set.range α := by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  by_cases hw0 : w ⟨0, by omega⟩ = 0
  · have hw_init_zero : ∀ r : ℕ, (hr : r < k + 3) → w ⟨r, by omega⟩ = 0 := by
      intro r hr
      induction r with
      | zero => exact hw0
      | succ r ihr =>
        rcases eq_or_ne r 0 with rfl | hr0
        · have h0 := (hrel ⟨0, by omega⟩).1; rw [hw0, zero_mul] at h0; exact sq_eq_zero_iff.mp h0
        · have hi := (hrel ⟨r - 1, by omega⟩).2.2
          have hsub1 : (⟨r - 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨r + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hsub2 : (⟨r - 1 + 1, by omega⟩ : Fin (k + 4)) = ⟨r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsub1, hsub2, ihr (by omega)] at hi
          exact sq_eq_zero_iff.mp (hi.trans (zero_mul _))
    have hlast_ne : w ⟨k + 3, by omega⟩ ≠ 0 := fun hlast0 ↦ by
      have hw_zero : w = 0 := by
        ext i; refine Fin.lastCases hlast0 (fun j ↦ hw_init_zero j.1 j.2) i
      have hval := hsr v₀ hv₀_inj hv₀_sub
      simp [srEval, hw_zero] at hval
    refine Or.inr ⟨w ⟨k + 3, by omega⟩, hlast_ne, ?_⟩
    ext i
    refine Fin.lastCases
      (by simp [show (⟨k + 3, by omega⟩ : Fin (k + 4)) = Fin.last (k + 3) from rfl])
      (fun j ↦ ?_) i
    have hj_ne : j.castSucc ≠ (⟨k + 3, by omega⟩ : Fin (k + 4)) := castSucc_ne_last j
    rw [Pi.single_eq_of_ne hj_ne]
    exact hw_init_zero j.1 j.2
  · let δ : F := w ⟨1, by omega⟩ / w ⟨0, by omega⟩
    have hw_geom : ∀ r : ℕ, (hr : r < k + 4) → w ⟨r, hr⟩ = w ⟨0, by omega⟩ * δ ^ r := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        intro hr
        rcases r with _ | _ | r'
        · simp
        · simp only [Nat.zero_add, pow_one]
          exact (mul_div_cancel₀ (w ⟨1, by omega⟩) hw0).symm
        · have h_ih_prev := ihr (r' + 1) (by omega) (by omega)
          rcases eq_or_ne δ 0 with hδ0 | hδ0
          · have hw1_zero : w ⟨1, by omega⟩ = 0 := (div_eq_zero_iff.mp hδ0).resolve_right hw0
            have hw2_zero : w ⟨2, by omega⟩ = 0 := by
              have h0 := (hrel ⟨0, by omega⟩).1
              rw [hw1_zero, zero_pow (by decide)] at h0
              exact (mul_eq_zero.mp h0.symm).resolve_left hw0
            have hex_j : ∃ j : Fin n, α j ≠ 0 := by
              by_cases h0 : α ⟨0, by omega⟩ = 0
              · exact ⟨⟨1, by omega⟩, fun h1 ↦
                  (Fin.ne_of_val_ne (by simp) : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
                    (hα (h0.trans h1.symm))⟩
              · exact ⟨⟨0, by omega⟩, h0⟩
            obtain ⟨j, hj_ne⟩ := hex_j
            let eN : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
            let α' : Fin (n - 1) → F := fun t ↦ α (eN.symm ((eN j).succAbove t))
            have hα' : Function.Injective α' :=
              hα.comp (eN.symm.injective.comp Fin.succAbove_right_injective)
            let w' : Fin (k + 3) → F := fun t ↦ w t.succ - α j * w t.castSucc
            have hsr' : ∀ v' : Fin (k + 2) → F, Function.Injective v' →
                Set.range v' ⊆ Set.range α' → srEval v' w' ≠ 0 := by
              intro v' hv' hv'_sub
              have hnot_mem : α j ∉ Set.range v' := by
                rintro ⟨t, ht⟩
                obtain ⟨s', hs'⟩ := hv'_sub ⟨t, rfl⟩
                exact Fin.succAbove_ne (eN j) s' (eN.symm.injective (hα (hs'.trans ht)))
              have hsnoc_sub : Set.range (Fin.snoc v' (α j)) ⊆ Set.range α := by
                rw [Fin.range_snoc]; rintro z (rfl | ⟨t, rfl⟩)
                · exact ⟨j, rfl⟩
                · obtain ⟨s', hs'⟩ := hv'_sub ⟨t, rfl⟩; exact ⟨_, hs'⟩
              have hval := hsr (Fin.snoc v' (α j))
                (Fin.snoc_injective_of_injective hv' hnot_mem) hsnoc_sub
              rwa [srEval_snoc v' (α j) w] at hval
            have hw'0_ne : w' ⟨0, by omega⟩ ≠ 0 := by
              dsimp [w']
              change w ⟨1, by omega⟩ - α j * w ⟨0, by omega⟩ ≠ 0
              rw [hw1_zero, zero_sub, neg_ne_zero]
              exact mul_ne_zero hj_ne hw0
            have hw'1_zero : w' ⟨1, by omega⟩ = 0 := by
              dsimp [w']
              change w ⟨2, by omega⟩ - α j * w ⟨1, by omega⟩ = 0
              rw [hw2_zero, hw1_zero, mul_zero, sub_zero]
            have hw'_tail_zero : ∀ t : ℕ, (ht : t < k + 3) → 1 ≤ t → w' ⟨t, ht⟩ = 0 := by
              rcases ih (by omega) hα' w' hsr' with
                ⟨a', ha'0, δ', -, hw'⟩ | ⟨a', -, hw'⟩ | ⟨_, _, a', -, hw'⟩
              · have hδ'0 : δ' = 0 := by
                  have h1 := congrFun hw' ⟨1, by omega⟩
                  rw [hw'1_zero] at h1
                  simp only [pow_one] at h1
                  exact (mul_eq_zero.mp h1.symm).resolve_left ha'0
                intro t ht ht1
                have h_t := congrFun hw' ⟨t, ht⟩
                rw [h_t, hδ'0, zero_pow (Nat.ne_of_gt ht1), mul_zero]
              · exfalso
                have h0 := congrFun hw' ⟨0, by omega⟩
                rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp))] at h0
                exact hw'0_ne h0
              · exfalso
                have h0 := congrFun hw' ⟨0, by omega⟩
                rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp))] at h0
                exact hw'0_ne h0
            have h_init : ∀ m : ℕ, (hm : m < k + 3) → w ⟨m + 1, by omega⟩ = 0 := by
              intro m
              induction m with
              | zero => intro _; exact hw1_zero
              | succ m' ihm =>
                intro hm
                have hstep := hw'_tail_zero (m' + 1) hm (by omega)
                dsimp [w'] at hstep
                have hsub1 : w ⟨(m' + 1) + 1, Nat.succ_lt_succ hm⟩ -
                    α j * w ⟨m' + 1, Nat.lt_succ_of_lt hm⟩ = 0 := hstep
                rw [ihm (Nat.lt_of_succ_lt hm), mul_zero, sub_zero] at hsub1
                exact hsub1
            have hr1 : (⟨r' + 2, hr⟩ : Fin (k + 4)) =
                ⟨(r' + 1) + 1, hr⟩ := Fin.ext rfl
            rw [hr1, h_init (r' + 1) (Nat.lt_of_succ_lt_succ hr), hδ0,
              zero_pow (Nat.succ_ne_zero _), mul_zero]
          · rcases r' with _ | r''
            · have hi := (hrel ⟨0, by omega⟩).1
              have h0 := ihr 0 (by omega) (by omega)
              have h1 := ihr 1 (by omega) (by omega)
              rw [h1, h0] at hi
              have hpow_eq : (w ⟨0, by omega⟩ * δ ^ 0 * δ ^ 1) ^ 2 =
                  (w ⟨0, by omega⟩ * δ ^ 0) * (w ⟨0, by omega⟩ * δ ^ 2) := by ring
              rw [hpow_eq] at hi
              exact (mul_left_cancel₀ (mul_ne_zero hw0 (pow_ne_zero _ hδ0)) hi).symm
            · have hr'' : r'' < k + 1 :=
                Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr))
              have hi := (hrel ⟨r'', hr''⟩).2.2
              have hsub2 : (⟨r'' + 2, Nat.lt_of_succ_lt hr⟩ : Fin (k + 4)) =
                  ⟨r'' + 1 + 1, Nat.lt_of_succ_lt hr⟩ := Fin.ext rfl
              have hsub1 : (⟨r'' + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ : Fin (k + 4)) =
                  ⟨r'' + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ := rfl
              have hsub3 : (⟨r'' + 3, hr⟩ : Fin (k + 4)) = ⟨r'' + 1 + 2, hr⟩ := Fin.ext rfl
              rw [hsub2, hsub1, hsub3, h_ih_prev, ihr (r'' + 1) (by omega) (by omega)] at hi
              have hfac_ne : w ⟨0, by omega⟩ * δ ^ (r'' + 1) ≠ 0 :=
                mul_ne_zero hw0 (pow_ne_zero _ hδ0)
              have hpow_eq : (w ⟨0, by omega⟩ * δ ^ (r'' + 1 + 1)) ^ 2 =
                  (w ⟨0, by omega⟩ * δ ^ (r'' + 1)) * (w ⟨0, by omega⟩ * δ ^ (r'' + 1 + 2)) := by
                ring
              rw [hpow_eq] at hi
              exact (mul_left_cancel₀ hfac_ne hi).symm
    have hδ_notMem : δ ∉ Set.range α := by
      rintro ⟨j, hj⟩
      let w' : Fin (k + 3) → F := fun t ↦ w t.succ - α j * w t.castSucc
      have hw'_zero : w' = 0 := by
        ext t
        change w ⟨t.1 + 1, by omega⟩ - α j * w ⟨t.1, by omega⟩ = 0
        rw [hw_geom (t.1 + 1) (by omega), hw_geom t.1 (by omega), hj, pow_succ]
        ring
      let eN : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
      let v_avoid : Fin (k + 2) → F := fun t ↦ α (eN.symm ((eN j).succAbove ⟨t.1, by omega⟩))
      have hv_avoid_inj : Function.Injective v_avoid :=
        hα.comp (eN.symm.injective.comp
          (Fin.succAbove_right_injective.comp fun a b h ↦ Fin.ext (Fin.mk.inj h)))
      have hnot_mem : α j ∉ Set.range v_avoid := by
        rintro ⟨t, ht⟩
        exact Fin.succAbove_ne (eN j) ⟨t.1, by omega⟩ (eN.symm.injective (hα ht))
      have hsnoc_inj : Function.Injective (Fin.snoc v_avoid (α j)) :=
        Fin.snoc_injective_of_injective hv_avoid_inj hnot_mem
      have hsnoc_sub : Set.range (Fin.snoc v_avoid (α j)) ⊆ Set.range α := by
        rw [Fin.range_snoc]; rintro z (rfl | ⟨t, rfl⟩); exacts [⟨j, rfl⟩, ⟨_, rfl⟩]
      have hval := hsr _ hsnoc_inj hsnoc_sub
      rw [srEval_snoc _ (α j) w] at hval
      change srEval _ w' ≠ 0 at hval
      simp [srEval, hw'_zero] at hval
    refine Or.inl ⟨w ⟨0, by omega⟩, hw0, δ, hδ_notMem, ?_⟩
    ext i; exact hw_geom i.1 i.2

private lemma srEval_finCongr {F : Type*} [CommRing F] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (v : Fin m₁ → F) (w : Fin (m₁ + 1) → F) :
    srEval (v ∘ finCongr hm.symm) (w ∘ finCongr (congrArg (· + 1) hm.symm)) = srEval v w := by
  subst hm; rfl

end Helpers

/-! ### Seroussi–Roth classification of MDS column extensions -/

/-- **Seroussi–Roth Theorem on MDS extensions of Reed–Solomon codes**: over a finite field `F` of
cardinality `q = Fintype.card F`, let `2 ≤ s`, `2 * s + q - 1 ≤ 2 * n`, and `α : Fin n → F` be
injective. Appending a column vector `w : Fin s → F` to the `(s × n)` Reed–Solomon generator
matrix `grsVandermonde α 1 s` yields an `(s × (n + 1))` matrix generating an `IsMDS` code if and
only if `w` is a nonzero multiple of an evaluation column `(δ ^ i)_{i < s}` with `δ ∉ Set.range α`,
a nonzero multiple of the point-at-infinity column `Pi.single ⟨s - 1, _⟩ 1`, or
(exclusively when `q` is even and `s = 3`) a nonzero middle-coordinate vector
`Pi.single ⟨1, _⟩ a`. -/
theorem exists_vector_eq_eval_or_infty_of_isMDS_snoc
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ}
    (hs2 : 2 ≤ s) (hsn : 2 * s + Fintype.card F - 1 ≤ 2 * n)
    {α : Fin n → F} (hα : Function.Injective α) (w : Fin s → F) :
    IsMDS (Matrix.of fun i j ↦
      Fin.lastCases (motive := fun _ ↦ F) (w i) (fun j₀ ↦ α j₀ ^ (i : ℕ)) j).generatedBy ↔
      (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α ∧ w = fun i : Fin s ↦ a * δ ^ (i : ℕ)) ∨
        (∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨s - 1, by omega⟩ a) ∨
        (Even (Fintype.card F) ∧ s = 3 ∧ ∃ a : F, a ≠ 0 ∧ w = Pi.single ⟨1, by omega⟩ a) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsn_le : s ≤ n := by omega
  change IsMDS (vandermondeSnoc α w).generatedBy ↔ _
  rw [isMDS_vandermondeSnoc_iff hs2 hsn_le hα w]
  clear hsn_le
  refine ⟨fun hsr ↦ ?_, forall_srEval_ne_zero_of_forms hs2 w⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs2
  induction d generalizing n α with
  | zero =>
    simp only [Nat.add_zero] at hsn hsr ⊢
    rcases sr_base_two hsn w hsr with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | succ d ih =>
    rcases d with _ | k
    · simp only [Nat.reduceAdd] at hsn hsr ⊢
      have hsr3 : ∀ v : Fin 2 → F, Function.Injective v → Set.range v ⊆ Set.range α →
          srEval v w ≠ 0 := fun v hv hv_sub ↦ by
        have h := hsr v hv hv_sub
        have hw : w ∘ finCongr (by omega : 3 - 1 + 1 = 3) = w := by ext i; rfl
        rwa [hw] at h
      rcases sr_base_three hsn hα w hsr3
        with ⟨a, ha0, δ, hδ, hw⟩ | ⟨a, ha0, hw⟩ | ⟨heven, a, ha0, hw⟩
      · exact Or.inl ⟨a, ha0, δ, hδ, hw⟩
      · exact Or.inr (Or.inl ⟨a, ha0, hw⟩)
      · exact Or.inr (Or.inr ⟨heven, True.intro, a, ha0, hw⟩)
    · let e4 : Fin (k + 4) ≃ Fin (2 + (k + 1 + 1)) := finCongr (by omega)
      let u : Fin (k + 4) → F := w ∘ e4
      have hu' : ∀ v : Fin (k + 3) → F, Function.Injective v → Set.range v ⊆ Set.range α →
          srEval v u ≠ 0 := by
        intro v hv hv_sub
        have h := hsr (v ∘ finCongr (by omega : 2 + (k + 1 + 1) - 1 = k + 3))
          (hv.comp (Equiv.injective _)) (by rintro _ ⟨t, rfl⟩; exact hv_sub ⟨_, rfl⟩)
        rw [← srEval_finCongr (by omega : k + 3 = 2 + (k + 1 + 1) - 1) v u]
        convert h using 2
        ext i; rfl
      have ih' : ∀ {n' : ℕ}, 2 * (k + 3) + Fintype.card F - 1 ≤ 2 * n' →
          ∀ {α' : Fin n' → F}, Function.Injective α' → ∀ w' : Fin (k + 3) → F,
            (∀ v' : Fin (k + 2) → F, Function.Injective v' → Set.range v' ⊆ Set.range α' →
              srEval v' w' ≠ 0) →
            (∃ a : F, a ≠ 0 ∧ ∃ δ : F, δ ∉ Set.range α' ∧
              w' = fun i : Fin (k + 3) ↦ a * δ ^ (i : ℕ)) ∨
              (∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨k + 2, by omega⟩ a) ∨
              (Even (Fintype.card F) ∧ k + 3 = 3 ∧
                ∃ a : F, a ≠ 0 ∧ w' = Pi.single ⟨1, by omega⟩ a) := by
        intro n' hsn' α' hα' w' hsr'
        let e3 : Fin (2 + (k + 1)) ≃ Fin (k + 3) := finCongr (by omega)
        have hsr3 : ∀ v' : Fin (2 + (k + 1) - 1) → F, Function.Injective v' →
            Set.range v' ⊆ Set.range α' →
            srEval v' ((w' ∘ e3) ∘ finCongr (by omega)) ≠ 0 := by
          intro v' hv' hv_sub'
          have h := hsr' (v' ∘ finCongr (by omega : k + 2 = 2 + (k + 1) - 1))
            (hv'.comp (Equiv.injective _)) (by rintro _ ⟨t, rfl⟩; exact hv_sub' ⟨_, rfl⟩)
          rw [← srEval_finCongr (by omega : 2 + (k + 1) - 1 = k + 2) v'
            ((w' ∘ e3) ∘ finCongr (by omega))]
          convert h using 2
          ext i; rfl
        have hsn3 : 2 * (2 + (k + 1)) + Fintype.card F - 1 ≤ 2 * n' := by
          have hk3 : 2 + (k + 1) = k + 3 := by omega
          rwa [hk3]
        rcases ih hα' (by omega) hsn3 (w' ∘ e3) hsr3 with
          ⟨a, ha0, δ, hδ, hw3⟩ | ⟨a, ha0, hw3⟩ | ⟨heven, h3, a, ha0, hw3⟩
        · refine Or.inl ⟨a, ha0, δ, hδ, ?_⟩
          ext i; exact congrFun hw3 (e3.symm i)
        · refine Or.inr (Or.inl ⟨a, ha0, ?_⟩)
          ext i
          have hi := congrFun hw3 (e3.symm i)
          simp only [Function.comp_apply, e3, finCongr_apply, finCongr_symm] at hi
          have hi_id : Fin.cast (by omega : 2 + (k + 1) = k + 3)
              (Fin.cast (by omega : k + 3 = 2 + (k + 1)) i) = i := Fin.ext rfl
          rw [hi_id] at hi
          rw [hi]
          by_cases hval : (i : ℕ) = k + 2
          · have hi1 : Fin.cast (by omega : k + 3 = 2 + (k + 1)) i =
                ⟨2 + (k + 1) - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_cast]; omega)
            have hi2 : i = ⟨k + 2, by omega⟩ := Fin.ext hval
            rw [hi1, Pi.single_eq_same]
            simp [hi2]
          · have hi1 : Fin.cast (by omega : k + 3 = 2 + (k + 1)) i ≠
                ⟨2 + (k + 1) - 1, by omega⟩ :=
              Fin.ne_of_val_ne (by simp only [Fin.val_cast]; omega)
            have hi2 : i ≠ ⟨k + 2, by omega⟩ := Fin.ne_of_val_ne hval
            rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
        · refine Or.inr (Or.inr ⟨heven, by omega, a, ha0, ?_⟩)
          ext i
          have hi := congrFun hw3 (e3.symm i)
          simp only [Function.comp_apply, e3, finCongr_apply, finCongr_symm] at hi
          have hi_id : Fin.cast (by omega : 2 + (k + 1) = k + 3)
              (Fin.cast (by omega : k + 3 = 2 + (k + 1)) i) = i := Fin.ext rfl
          rw [hi_id] at hi
          rw [hi]
          by_cases hval : (i : ℕ) = 1
          · have hi1 : Fin.cast (by omega : k + 3 = 2 + (k + 1)) i =
                ⟨1, by omega⟩ := Fin.ext hval
            have hi2 : i = ⟨1, by omega⟩ := Fin.ext hval
            rw [hi1, hi2, Pi.single_eq_same, Pi.single_eq_same]
          · have hi1 : Fin.cast (by omega : k + 3 = 2 + (k + 1)) i ≠
                ⟨1, by omega⟩ := Fin.ne_of_val_ne hval
            have hi2 : i ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne hval
            rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
      have hsn4 : 2 * (k + 4) + Fintype.card F - 1 ≤ 2 * n := by
        have hk4 : 2 + (k + 1 + 1) = k + 4 := by omega
        rwa [hk4] at hsn
      rcases sr_ind_step hsn4 hα u hu' ih' with ⟨a, ha0, δ, hδ, hu_eq⟩ | ⟨a, ha0, hu_eq⟩
      · refine Or.inl ⟨a, ha0, δ, hδ, ?_⟩
        ext i; exact congrFun hu_eq (e4.symm i)
      · refine Or.inr (Or.inl ⟨a, ha0, ?_⟩)
        ext i
        have hi := congrFun hu_eq (e4.symm i)
        simp only [u, Function.comp_apply, e4, finCongr_apply, finCongr_symm] at hi
        have hi_id : Fin.cast (by omega : k + 4 = 2 + (k + 1 + 1))
            (Fin.cast (by omega : 2 + (k + 1 + 1) = k + 4) i) = i := Fin.ext rfl
        rw [hi_id] at hi
        rw [hi]
        by_cases hval : (i : ℕ) = k + 3
        · have hi1 : Fin.cast (by omega : 2 + (k + 1 + 1) = k + 4) i =
              ⟨k + 3, by omega⟩ := Fin.ext hval
          have hi2 : i = ⟨2 + (k + 1 + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi1, Pi.single_eq_same]
          simp [hi2]
        · have hi1 : Fin.cast (by omega : 2 + (k + 1 + 1) = k + 4) i ≠
              ⟨k + 3, by omega⟩ := Fin.ne_of_val_ne hval
          have hi2 : i ≠ ⟨2 + (k + 1 + 1) - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma injective_zmodFiveFourPoints :
    Function.Injective (fun j : Fin 4 ↦ (j.1 : ZMod 5)) := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- **Non-vacuity witness (fresh evaluation point)**: over `ZMod 5` with `s = 2` and `n = 4`
(`2 * 2 + 5 - 1 = 8 ≤ 8`), appending the evaluation column `![1, 4]` at the missing point
`4 ∉ {0, 1, 2, 3}` yields an MDS `[5, 2, 4]_5` code. -/
theorem isMDS_vandermondeSnoc_zmod_five_eval :
    IsMDS (Matrix.of fun i : Fin 2 ↦ fun j : Fin 5 ↦
      Fin.lastCases (motive := fun _ ↦ ZMod 5) (![(1 : ZMod 5), 4] i)
        (fun j₀ : Fin 4 ↦ (j₀.1 : ZMod 5) ^ (i : ℕ)) j).generatedBy := by
  rw [exists_vector_eq_eval_or_infty_of_isMDS_snoc (by omega) (by decide)
    injective_zmodFiveFourPoints]
  refine Or.inl ⟨1, one_ne_zero, 4, ?_, ?_⟩
  · rintro ⟨j, hj⟩; fin_cases j <;> revert hj <;> decide
  · ext i; fin_cases i <;> decide

/-- **Non-vacuity witness (point at infinity)**: over `ZMod 5` with `s = 2` and `n = 4`, appending
`Pi.single ⟨1, _⟩ 1 = ![0, 1]` yields an MDS `[5, 2, 4]_5` extended Reed–Solomon code. -/
theorem isMDS_vandermondeSnoc_zmod_five_infty :
    IsMDS (Matrix.of fun i : Fin 2 ↦ fun j : Fin 5 ↦
      Fin.lastCases (motive := fun _ ↦ ZMod 5)
        ((Pi.single ⟨1, by omega⟩ (1 : ZMod 5) : Fin 2 → ZMod 5) i)
        (fun j₀ : Fin 4 ↦ (j₀.1 : ZMod 5) ^ (i : ℕ)) j).generatedBy := by
  rw [exists_vector_eq_eval_or_infty_of_isMDS_snoc (by omega) (by decide)
    injective_zmodFiveFourPoints]
  exact Or.inr (Or.inl ⟨1, one_ne_zero, rfl⟩)

/-- **Negative witness (repeated evaluation point)**: over `ZMod 5` with `s = 2` and `n = 4`,
appending `![1, 0]` (corresponding to `δ = 0 ∈ {0, 1, 2, 3}`) fails to be MDS. -/
theorem not_isMDS_vandermondeSnoc_zmod_five_mem_range :
    ¬ IsMDS (Matrix.of fun i : Fin 2 ↦ fun j : Fin 5 ↦
      Fin.lastCases (motive := fun _ ↦ ZMod 5) (![(1 : ZMod 5), 0] i)
        (fun j₀ : Fin 4 ↦ (j₀.1 : ZMod 5) ^ (i : ℕ)) j).generatedBy := by
  rw [exists_vector_eq_eval_or_infty_of_isMDS_snoc (by omega) (by decide)
    injective_zmodFiveFourPoints]
  rintro (⟨a, _, δ, hδ, hw⟩ | ⟨a, _, hw⟩ | ⟨heven, _⟩)
  · have h0 : (1 : ZMod 5) = a := by simpa using congrFun hw 0
    have h1 : (0 : ZMod 5) = a * δ := by simpa using congrFun hw 1
    have hδ0 : δ = 0 := by rw [← h0, one_mul] at h1; exact h1.symm
    exact hδ ⟨0, by simp [hδ0]⟩
  · have h0 : (1 : ZMod 5) = 0 := by simpa using congrFun hw 0
    exact one_ne_zero h0
  · exact absurd heven (by decide)

/-- **Non-vacuity witness (even-`q`, `s = 3` sporadic middle-coordinate extension)**: over
`GaloisField 2 3` (`q = 8`, `s = 3`, `n = 7`, `2 * 3 + 8 - 1 = 13 ≤ 14`), appending
`Pi.single ⟨1, _⟩ 1 = (0, 1, 0)` yields an MDS `[8, 3, 6]_8` code. -/
theorem isMDS_vandermondeSnoc_galoisField_two_three_middle :
    let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
    ∃ (α : Fin 7 → GaloisField 2 3), Function.Injective α ∧
      IsMDS (Matrix.of fun i : Fin 3 ↦ fun j : Fin 8 ↦
        Fin.lastCases (motive := fun _ ↦ GaloisField 2 3)
          ((Pi.single ⟨1, by omega⟩ (1 : GaloisField 2 3) : Fin 3 → GaloisField 2 3) i)
          (fun j₀ ↦ α j₀ ^ (i : ℕ)) j).generatedBy := by
  let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  let e : Fin 8 ≃ GaloisField 2 3 :=
    (finCongr hcard.symm).trans (Fintype.equivFin (GaloisField 2 3)).symm
  let α : Fin 7 → GaloisField 2 3 := fun j ↦ e (Fin.castLE (by omega) j)
  have hα : Function.Injective α := e.injective.comp (Fin.castLE_injective _)
  refine ⟨α, hα, ?_⟩
  rw [exists_vector_eq_eval_or_infty_of_isMDS_snoc (by omega) (by rw [hcard]; decide) hα]
  exact Or.inr (Or.inr ⟨by rw [hcard]; decide, rfl, 1, one_ne_zero, rfl⟩)

/-- **Length-bound sharpness witness**: over `ZMod 5` with `s = 3` and `n = 4` (where
`2 * 3 + 5 - 1 = 10 > 8 = 2 * 4`), appending `![1, 0, 1]` yields an MDS `[5, 3, 3]_5` code that
does not belong to any of the three Seroussi–Roth families. -/
theorem isMDS_vandermondeSnoc_zmod_five_sharpness :
    IsMDS (Matrix.of fun i : Fin 3 ↦ fun j : Fin 5 ↦
      Fin.lastCases (motive := fun _ ↦ ZMod 5) (![(1 : ZMod 5), 0, 1] i)
        (fun j₀ : Fin 4 ↦ (j₀.1 : ZMod 5) ^ (i : ℕ)) j).generatedBy ∧
      ¬ ((∃ a : ZMod 5, a ≠ 0 ∧ ∃ δ : ZMod 5,
          δ ∉ Set.range (fun j₀ : Fin 4 ↦ (j₀.1 : ZMod 5)) ∧
          ![(1 : ZMod 5), 0, 1] = fun i : Fin 3 ↦ a * δ ^ (i : ℕ)) ∨
        (∃ a : ZMod 5, a ≠ 0 ∧ ![(1 : ZMod 5), 0, 1] = Pi.single ⟨2, by omega⟩ a) ∨
        (Even (Fintype.card (ZMod 5)) ∧ (3 : ℕ) = 3 ∧
          ∃ a : ZMod 5, a ≠ 0 ∧ ![(1 : ZMod 5), 0, 1] = Pi.single ⟨1, by omega⟩ a)) := by
  refine ⟨?_, ?_⟩
  · exact (isMDS_vandermondeSnoc_iff (s := 3) (by omega) (by omega)
      injective_zmodFiveFourPoints ![(1 : ZMod 5), 0, 1]).mpr fun v hv hv_sub ↦ by
      have hcomp : (![(1 : ZMod 5), 0, 1] ∘ finCongr (by omega : 3 - 1 + 1 = 3)) =
          ![(1 : ZMod 5), 0, 1] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, srEval_fin_two]
      obtain ⟨j₀, hj₀⟩ := hv_sub ⟨0, rfl⟩
      obtain ⟨j₁, hj₁⟩ := hv_sub ⟨1, rfl⟩
      have hne : j₀ ≠ j₁ := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (hv (hj₀.symm.trans (h ▸ hj₁)))
      rw [← hj₀, ← hj₁]
      fin_cases j₀ <;> fin_cases j₁ <;>
        first | exact absurd rfl hne | decide
  · rintro (⟨a, -, δ, -, hw⟩ | ⟨a, -, hw⟩ | ⟨heven, _⟩)
    · have h0 : (1 : ZMod 5) = a := by simpa using congrFun hw 0
      have h1 : (0 : ZMod 5) = a * δ := by simpa using congrFun hw 1
      have h2 : (1 : ZMod 5) = a * δ ^ 2 := by simpa using congrFun hw 2
      rw [← h0, one_mul] at h1 h2
      rw [← h1] at h2
      revert h2
      decide
    · have h0 : (1 : ZMod 5) = 0 := by simpa using congrFun hw 0
      exact one_ne_zero h0
    · exact absurd heven (by decide)

end Witnesses

end CodingTheory
