/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SectorialPhase.Defs

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.OrderedSchur
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sectorial Matrix Congruence Diagonalization and Ordered Congruence Phases

Spectral $*$-congruence diagonalization and continuous-branch ordered phase theory for sectorial
complex matrices ($0 \notin W(A)$):

1. **Sectorial $*$-congruence diagonalization & uniqueness**:
   `Matrix.IsSectorial.exists_conjTranspose_mul_diagonal_mul` ($A = Q^H \mathrm{diag}(d) Q$ with
   $|d_i| = 1$), `Matrix.inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul` for
   $A^{-1} A^H$, and uniqueness up to permutation via characteristic-polynomial roots
   (`Matrix.IsSectorial.unique_diagonal_multiset`, `Matrix.IsSectorial.unique_diagonal_perm`).
2. **Half-plane-centered ordered congruence phases**:
   `Matrix.sectorialPhaseIn` in $(c - \pi/2, c + \pi/2)$, antitonicity, congruence decomposition,
   uniqueness (`Matrix.sectorialPhaseIn_eq_of_decomp`,
   `Matrix.sectorialPhaseIn_eq_of_decomp_fin`), and $*$-congruence invariance.
3. **Canonical phase center and ordered phases**:
   `Matrix.phaseCenter`, `Matrix.sectorialPhase`, `Matrix.maxPhase`, `Matrix.minPhase`, sub-$\pi$
   phase spread `Matrix.maxPhase_sub_minPhase_lt_pi`, midpoint center
   `Matrix.phaseCenter_eq_midpoint` in $(-\pi, \pi]$, uniqueness
   (`Matrix.sectorialPhase_eq_of_decomp`, `Matrix.sectorialPhase_eq_of_decomp_fin`),
   $*$-congruence and reindexing invariance, diagonal evaluation, and ordered Schur form of
   $A^{-1} A^H$ (`Matrix.exists_unitary_isUpperTriangular_inv_mul_conjTranspose`).

## Main declarations

- `Matrix.IsSectorial.exists_conjTranspose_mul_diagonal_mul`,
  `Matrix.inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul`,
  `Matrix.IsSectorial.unique_diagonal_multiset`, `Matrix.IsSectorial.unique_diagonal_perm`.
- `Matrix.sectorialPhaseIn`, `Matrix.sectorialPhaseIn_of_not_isInHalfPlane`,
  `Matrix.sectorialPhaseIn_antitone`, `Matrix.sectorialPhaseIn_mem_Ioo`,
  `Matrix.exists_sectorial_decomp_of_sectorialPhaseIn`,
  `Matrix.exists_sectorial_decomp_of_sectorialPhaseIn_fin`,
  `Matrix.sectorialPhaseIn_eq_of_decomp`, `Matrix.sectorialPhaseIn_eq_of_decomp_fin`,
  `Matrix.sectorialPhaseIn_conjTranspose_mul_mul`.
- `Matrix.phaseCenter`, `Matrix.sectorialPhase`, `Matrix.sectorialPhase_def`,
  `Matrix.maxPhase`, `Matrix.minPhase`, `Matrix.phaseCenter_of_isEmpty`,
  `Matrix.maxPhase_of_isEmpty`, `Matrix.minPhase_of_isEmpty`,
  `Matrix.phaseCenter_of_not_isSectorial`, `Matrix.sectorialPhase_of_not_isSectorial`,
  `Matrix.maxPhase_of_not_isSectorial`, `Matrix.minPhase_of_not_isSectorial`,
  `Matrix.maxPhase_eq_sectorialPhase_zero`, `Matrix.minPhase_eq_sectorialPhase_last`.
- `Matrix.IsSectorial.isInHalfPlane_phaseCenter`, `Matrix.sectorialPhase_antitone`,
  `Matrix.maxPhase_sub_minPhase_lt_pi`, `Matrix.phaseCenter_eq_midpoint`,
  `Matrix.phaseCenter_mem_Ioc`, `Matrix.sectorialPhase_mem_Ioo_phaseCenter`,
  `Matrix.exists_sectorial_decomp_of_sectorialPhase`,
  `Matrix.exists_sectorial_decomp_of_sectorialPhase_fin`,
  `Matrix.sectorialPhase_eq_of_decomp`, `Matrix.sectorialPhase_eq_of_decomp_fin`,
  `Matrix.sectorialPhase_conjTranspose_mul_mul`, `Matrix.sectorialPhase_reindex_apply`,
  `Matrix.sectorialPhase_reindex`, `Matrix.sectorialPhase_diagonal_exp`,
  `Matrix.exists_unitary_isUpperTriangular_inv_mul_conjTranspose`.
-/

public section

noncomputable section

open Complex Matrix Polynomial Set
open scoped ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Sectorial Matrix Congruence Diagonalization and Uniqueness -/

section CongruenceDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Sectorial matrix congruence decomposition**: every sectorial matrix `A : Matrix n n ℂ`
factors as `A = Qᴴ * diagonal d * Q` with `Q` invertible (`IsUnit Q`) and `‖d i‖ = 1` for all
`i`. -/
theorem IsSectorial.exists_conjTranspose_mul_diagonal_mul {A : Matrix n n ℂ}
    (hA : A.IsSectorial) :
    ∃ (Q : Matrix n n ℂ) (d : n → ℂ),
      IsUnit Q ∧ (∀ i, ‖d i‖ = 1) ∧ A = Qᴴ * diagonal d * Q := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, fun _ ↦ 1, isUnit_one, fun i ↦ IsEmpty.elim hn i, ?_⟩
    ext i; exact IsEmpty.elim hn i
  · obtain ⟨u, hu, c, hc, hz⟩ := hA.exists_unit_re_mul_pos
    let B : Matrix n n ℂ := u • A
    have hB_strict : B.IsStrictlyAccretive := by
      rw [isStrictlyAccretive_iff]; intro x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : EuclideanSpace ℂ n := ((‖x‖ : ℂ)⁻¹) • x
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnx.le,
          inv_mul_cancel₀ hnx.ne']
      have hx_eq : x = (‖x‖ : ℂ) • w :=
        (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnx.ne') x).symm
      have hinner : ⟪x, B.toEuclideanLin x⟫_ℂ =
          ((‖x‖ ^ 2 : ℝ) : ℂ) * (u * ⟪w, A.toEuclideanLin w⟫_ℂ) := by
        conv_lhs => rw [hx_eq]
        simp only [B, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hinner]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      exact mul_pos (sq_pos_of_pos hnx)
        (hc.trans_le (hz _ (mem_numericalRange_iff.mpr ⟨w, hw, rfl⟩)))
    let H : Matrix n n ℂ := (1 / 2 : ℂ) • (B + Bᴴ)
    let K : Matrix n n ℂ := (-Complex.I / 2 : ℂ) • (B - Bᴴ)
    have hH_pd : H.PosDef := by
      rw [show H = (1 / 2 : ℝ) • (B + Bᴴ) by ext i j; simp [H, Complex.real_smul]]
      exact (isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hB_strict).smul
        (by norm_num : (0 : ℝ) < 1 / 2)
    have hK_herm : K.IsHermitian := by ext i j; apply Complex.ext <;> simp [K] <;> ring
    have hB_eq : B = H + Complex.I • K := by ext i j; apply Complex.ext <;> simp [H, K] <;> ring
    obtain ⟨P, lam, hP_unit, hPHP, hPKP⟩ :=
      PosDef.exists_simultaneous_conjTranspose_congruence_diag hH_pd hK_herm
    let z : n → ℂ := fun i ↦ 1 + Complex.I * (lam i : ℂ)
    have hPBP : Pᴴ * B * P = diagonal z := by
      calc Pᴴ * B * P = Pᴴ * (H + Complex.I • K) * P := by rw [hB_eq]
        _ = Pᴴ * H * P + Complex.I • (Pᴴ * K * P) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul Pᴴ Complex.I K, Matrix.smul_mul]
        _ = diagonal z := by
            rw [hPHP, hPKP]; ext i j; by_cases hij : i = j <;> simp [z, hij]
    have hnz : ∀ i, 0 < ‖z i‖ := fun i ↦ norm_pos_iff.mpr fun h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre
    let s : n → ℝ := fun i ↦ Real.sqrt ‖z i‖
    let w : n → ℂ := fun i ↦ z i / (‖z i‖ : ℂ)
    let S : Matrix n n ℂ := diagonal (fun i ↦ (s i : ℂ))
    have hS_unit : IsUnit S := (sectorial_isUnit_diagonal_iff _).mpr fun i ↦
      Ne.isUnit (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hnz i)).ne')
    have hSwS : Sᴴ * diagonal w * S = diagonal z := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i; simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      have hsq : (s i : ℂ) * (s i : ℂ) = (‖z i‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hnz i).le]
      calc (s i : ℂ) * w i * (s i : ℂ) = w i * ((s i : ℂ) * (s i : ℂ)) := by ring
        _ = z i := by rw [hsq, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hnz i).ne')]
    have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
    refine ⟨S * P⁻¹, fun i ↦ u⁻¹ * w i, hS_unit.mul (isUnit_nonsing_inv_iff.mpr hP_unit),
      fun i ↦ ?_, ?_⟩
    · rw [norm_mul, norm_inv, hu, inv_one, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hnz i).le, div_self (hnz i).ne']
    · have hdiag_smul : diagonal (fun i ↦ u⁻¹ * w i) = u⁻¹ • diagonal w := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hconj : (P⁻¹)ᴴ * (Pᴴ * B * P) * P⁻¹ = B :=
        sectorial_conjTranspose_mul_mul_inv_eq hP_unit
      calc A = u⁻¹ • B := (inv_smul_smul₀ hu_ne A).symm
        _ = u⁻¹ • ((P⁻¹)ᴴ * (Sᴴ * diagonal w * S) * P⁻¹) := by rw [← hconj, hPBP, hSwS]
        _ = (S * P⁻¹)ᴴ * diagonal (fun i ↦ u⁻¹ * w i) * (S * P⁻¹) := by
            simp only [conjTranspose_mul, hdiag_smul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]

/-- Algebraic identity for `A⁻¹ * Aᴴ` under `A = Qᴴ * diagonal d * Q`. -/
theorem inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul
    {A Q : Matrix n n ℂ} {d : n → ℂ} (hQ : IsUnit Q) (hd : ∀ i, ‖d i‖ = 1)
    (hA : A = Qᴴ * diagonal d * Q) :
    A⁻¹ * Aᴴ = Q⁻¹ * diagonal (fun i ↦ star (d i) * (d i)⁻¹) * Q := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i h ↦ by
    have := hd i; rw [h, norm_zero] at this; norm_num at this
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hQh_det : IsUnit Qᴴ.det := by rw [det_conjTranspose]; exact hQ_det.star
  have hA_inv : A⁻¹ = Q⁻¹ * diagonal (fun i ↦ (d i)⁻¹) * (Qᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (Q⁻¹ * diagonal (fun i ↦ (d i)⁻¹) * (Qᴴ)⁻¹)
        = Qᴴ * (diagonal d * (Q * Q⁻¹) * diagonal (fun i ↦ (d i)⁻¹)) * (Qᴴ)⁻¹ := by
          rw [hA]; simp only [Matrix.mul_assoc]
      _ = Qᴴ * (diagonal d * diagonal (fun i ↦ (d i)⁻¹)) * (Qᴴ)⁻¹ := by
          rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one]
      _ = Qᴴ * (Qᴴ)⁻¹ := by
          rw [← sectorial_inv_diagonal d hd_ne,
            mul_nonsing_inv (diagonal d) ((isUnit_iff_isUnit_det _).mp
              ((sectorial_isUnit_diagonal_iff d).mpr fun i ↦ Ne.isUnit (hd_ne i))),
            Matrix.mul_one]
      _ = 1 := mul_nonsing_inv Qᴴ hQh_det
  have hAh : Aᴴ = Qᴴ * diagonal (fun i ↦ star (d i)) * Q := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, ← Matrix.mul_assoc]
    rfl
  calc A⁻¹ * Aᴴ
      = Q⁻¹ * (diagonal (fun i ↦ (d i)⁻¹) * ((Qᴴ)⁻¹ * Qᴴ) *
          diagonal (fun i ↦ star (d i))) * Q := by
        rw [hA_inv, hAh]; simp only [Matrix.mul_assoc]
    _ = Q⁻¹ * diagonal (fun i ↦ star (d i) * (d i)⁻¹) * Q := by
        rw [nonsing_inv_mul Qᴴ hQh_det, Matrix.mul_one, diagonal_mul_diagonal]
        congr 3; funext i; exact mul_comm _ _

/-- **Uniqueness of unitary congruence diagonal entries (multiset form)**. -/
theorem IsSectorial.unique_diagonal_multiset {A Q₁ Q₂ : Matrix n n ℂ} {d₁ d₂ : n → ℂ}
    (hA : A.IsSectorial) (hQ₁ : IsUnit Q₁) (hQ₂ : IsUnit Q₂)
    (hd₁ : ∀ i, ‖d₁ i‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1)
    (h₁ : A = Q₁ᴴ * diagonal d₁ * Q₁) (h₂ : A = Q₂ᴴ * diagonal d₂ * Q₂) :
    Finset.univ.val.map d₁ = Finset.univ.val.map d₂ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Finset.univ_eq_empty]
  · obtain ⟨u, _, c, hc, huz⟩ := hA.exists_unit_re_mul_pos
    have huz_pos : ∀ z ∈ A.numericalRange, 0 < (u * z).re := fun z hz ↦ hc.trans_le (huz z hz)
    have hstar_inv (d : n → ℂ) (hd : ∀ i, ‖d i‖ = 1) (i : n) :
        star (d i) * (d i)⁻¹ = (d i)⁻¹ ^ 2 := by
      have hmul : star (d i) * d i = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i,
          one_pow, Complex.ofReal_one]
      rw [eq_inv_of_mul_eq_one_left hmul, sq]
    have hchar : (diagonal (fun i ↦ (d₁ i)⁻¹ ^ 2)).charpoly =
        (diagonal (fun i ↦ (d₂ i)⁻¹ ^ 2)).charpoly := by
      have h1' : A⁻¹ * Aᴴ = Q₁⁻¹ * diagonal (fun i ↦ (d₁ i)⁻¹ ^ 2) * Q₁ := by
        simpa only [hstar_inv d₁ hd₁] using
          inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul hQ₁ hd₁ h₁
      have h2' : A⁻¹ * Aᴴ = Q₂⁻¹ * diagonal (fun i ↦ (d₂ i)⁻¹ ^ 2) * Q₂ := by
        simpa only [hstar_inv d₂ hd₂] using
          inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul hQ₂ hd₂ h₂
      rw [← sectorial_charpoly_inv_conj_diagonal hQ₁, ← h1', h2',
        sectorial_charpoly_inv_conj_diagonal hQ₂]
    have hroots : Finset.univ.val.map (fun i ↦ (d₁ i)⁻¹ ^ 2) =
        Finset.univ.val.map (fun i ↦ (d₂ i)⁻¹ ^ 2) := by
      have hr := congrArg Polynomial.roots hchar
      rwa [sectorial_roots_charpoly_diagonal, sectorial_roots_charpoly_diagonal] at hr
    refine sectorial_multiset_map_eq_of_injOn (fun z : ℂ ↦ z⁻¹ ^ 2) (fun z₁ hz₁ z₂ hz₂ hsq ↦ ?_)
      (by simpa [Multiset.map_map, Function.comp_def] using hroots)
    have hre₁ : 0 < (u * z₁).re := by
      rcases Multiset.mem_add.mp hz₁ with hmem | hmem <;>
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem
      · exact sectorial_re_unit_mul_diag_pos_of_decomp huz_pos hQ₁ h₁ i
      · exact sectorial_re_unit_mul_diag_pos_of_decomp huz_pos hQ₂ h₂ i
    have hre₂ : 0 < (u * z₂).re := by
      rcases Multiset.mem_add.mp hz₂ with hmem | hmem <;>
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem
      · exact sectorial_re_unit_mul_diag_pos_of_decomp huz_pos hQ₁ h₁ i
      · exact sectorial_re_unit_mul_diag_pos_of_decomp huz_pos hQ₂ h₂ i
    rcases mul_eq_zero.mp (by linear_combination hsq : (z₁⁻¹ - z₂⁻¹) * (z₁⁻¹ + z₂⁻¹) = 0) with
      hsub | hadd
    · exact inv_injective (sub_eq_zero.mp hsub)
    · have hz_neg : z₁ = -z₂ := by
        rw [← inv_inv z₁, eq_neg_of_add_eq_zero_left hadd, inv_neg, inv_inv]
      rw [hz_neg, mul_neg, Complex.neg_re] at hre₁; linarith

end CongruenceDecomposition

/-- **Uniqueness of unitary congruence diagonal entries (`List.ofFn` multiset form)**. -/
theorem IsSectorial.unique_diagonal_perm {k : ℕ} {A Q₁ Q₂ : Matrix (Fin k) (Fin k) ℂ}
    {d₁ d₂ : Fin k → ℂ} (hA : A.IsSectorial) (hQ₁ : IsUnit Q₁) (hQ₂ : IsUnit Q₂)
    (hd₁ : ∀ i, ‖d₁ i‖ = 1) (hd₂ : ∀ i, ‖d₂ i‖ = 1)
    (h₁ : A = Q₁ᴴ * diagonal d₁ * Q₁) (h₂ : A = Q₂ᴴ * diagonal d₂ * Q₂) :
    Multiset.ofList (List.ofFn d₁) = Multiset.ofList (List.ofFn d₂) := by
  have h := hA.unique_diagonal_multiset hQ₁ hQ₂ hd₁ hd₂ h₁ h₂
  simpa only [Fin.univ_val_map] using h

/-! ### 2. Half-Plane-Centered and Canonical Ordered Congruence Phases -/

section SectorialPhase

private lemma antitone_eq_of_exp_map_eq {k : ℕ} {φ₁ φ₂ : Fin k → ℝ}
    (h₁ : Antitone φ₁) (h₂ : Antitone φ₂) {a b : ℝ} (hab : b - a ≤ 2 * Real.pi)
    (hm₁ : ∀ i, φ₁ i ∈ Set.Ioo a b) (hm₂ : ∀ i, φ₂ i ∈ Set.Ioo a b)
    (hmap : (Finset.univ.val.map φ₁).map (fun x : ℝ ↦ Complex.exp (Complex.I * x)) =
      (Finset.univ.val.map φ₂).map (fun x : ℝ ↦ Complex.exp (Complex.I * x))) :
    φ₁ = φ₂ := by
  have huniv : Finset.univ.val.map φ₁ = Finset.univ.val.map φ₂ := by
    refine sectorial_multiset_map_eq_of_injOn _ (fun x hx y hy hxy ↦ ?_) hmap
    have hx_mem : x ∈ Set.Ioo a b := by
      rcases Multiset.mem_add.mp hx with h | h <;> obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
      exacts [hm₁ i, hm₂ i]
    have hy_mem : y ∈ Set.Ioo a b := by
      rcases Multiset.mem_add.mp hy with h | h <;> obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
      exacts [hm₁ i, hm₂ i]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
    have hreal : x - y = 2 * Real.pi * m := by
      have hdiff :
          ((x - y : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hm
      simpa using congrArg Complex.re (mul_right_cancel₀ Complex.I_ne_zero hdiff)
    have hm_zero : m = 0 := by
      have hm1 : m < 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hx_mem.2, hy_mem.1] : (m : ℝ) < 1)
      have hm2 : -1 < m := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hx_mem.1, hy_mem.2] : (-1 : ℝ) < m)
      omega
    rw [hm_zero, Int.cast_zero, mul_zero] at hreal; linarith
  funext j
  have hcard_eq : ∀ x : ℝ, (Finset.univ.filter (fun i ↦ x ≤ φ₁ i)).card =
      (Finset.univ.filter (fun i ↦ x ≤ φ₂ i)).card := fun x ↦ by
    have hf := congrArg (Multiset.card ∘ Multiset.filter (x ≤ ·)) huniv
    dsimp only [Function.comp_apply] at hf
    rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map] at hf
    simpa only [Finset.card_def, Finset.filter_val, Function.comp_def] using hf
  exact le_antisymm
    ((Tuple.lt_card_ge_iff_apply_ge_of_antitone h₂).mp
      ((hcard_eq (φ₁ j)).symm ▸ (Tuple.lt_card_ge_iff_apply_ge_of_antitone h₁).mpr le_rfl))
    ((Tuple.lt_card_ge_iff_apply_ge_of_antitone h₁).mp
      (hcard_eq (φ₂ j) ▸ (Tuple.lt_card_ge_iff_apply_ge_of_antitone h₂).mpr le_rfl))

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_sectorialPhaseIn_spec {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) :
    ∃ φ : Fin (Fintype.card n) → ℝ, Antitone φ ∧
      (∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2)) ∧
      ∃ Q : Matrix n n ℂ, IsUnit Q ∧
        A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * φ (Fintype.equivFin n a))) * Q := by
  classical
  obtain ⟨Q₀, d, hQ₀, hd, hA⟩ := hc.isSectorial.exists_conjTranspose_mul_diagonal_mul
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let η : Fin (Fintype.card n) → ℝ := fun i ↦ halfPlaneAngle c (d (e.symm i))
  let σ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sortDesc η
  let φ : Fin (Fintype.card n) → ℝ := η ∘ σ
  have hφ_mem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := fun i ↦
    halfPlaneAngle_mem_Ioo
      (sectorial_re_unit_mul_diag_pos_of_decomp (isInHalfPlane_iff.mp hc) hQ₀ hA (e.symm (σ i)))
  let τ : Equiv.Perm n := e.trans (σ.trans e.symm)
  obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm τ
  have hd_eq : diagonal d = Pᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * φ (e a))) * P := by
    have hfun : (fun a ↦ d (τ a)) = fun a ↦ Complex.exp (Complex.I * φ (e a)) := funext fun a ↦
      (exp_I_mul_halfPlaneAngle_of_norm_eq_one c (hd (e.symm (σ (e a))))).symm
    rw [← hfun]; exact hP_diag d
  refine ⟨φ, Tuple.antitone_sortDesc η, hφ_mem, P * Q₀, hP.mul hQ₀, ?_⟩
  rw [hA, hd_eq, conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl

/-- Descending ordered congruence phases of `A` measured in the continuous branch centered at `c`
(defaulting to `0` when `¬ IsInHalfPlane c A` or `IsEmpty n`). -/
def sectorialPhaseIn (c : ℝ) (A : Matrix n n ℂ) : Fin (Fintype.card n) → ℝ := by
  classical
  exact if hc : IsInHalfPlane c A then Classical.choose (exists_sectorialPhaseIn_spec hc) else 0

/-- Outside the open half-plane centered at `c`, `sectorialPhaseIn c A` defaults to `0`. -/
theorem sectorialPhaseIn_of_not_isInHalfPlane {c : ℝ} {A : Matrix n n ℂ}
    (hc : ¬ IsInHalfPlane c A) : sectorialPhaseIn c A = 0 := by
  classical unfold sectorialPhaseIn; exact dite_eq_right hc

/-- `sectorialPhaseIn c A` is antitone (non-increasing) in the index. -/
theorem sectorialPhaseIn_antitone (c : ℝ) (A : Matrix n n ℂ) :
    Antitone (sectorialPhaseIn c A) := by
  classical
  by_cases hc : IsInHalfPlane c A
  · simp only [sectorialPhaseIn, dite_eq_left hc]
    exact (Classical.choose_spec (exists_sectorialPhaseIn_spec hc)).1
  · simp only [sectorialPhaseIn, dite_eq_right hc]; exact fun _ _ _ ↦ le_rfl

/-- When `IsInHalfPlane c A`, every phase `sectorialPhaseIn c A i` lies in
`(c - π/2, c + π/2)`. -/
theorem sectorialPhaseIn_mem_Ioo {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A)
    (i : Fin (Fintype.card n)) :
    sectorialPhaseIn c A i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := by
  classical
  simp only [sectorialPhaseIn, dite_eq_left hc]
  exact (Classical.choose_spec (exists_sectorialPhaseIn_spec hc)).2.1 i

/-- Existence of a $*$-congruence decomposition realizing `sectorialPhaseIn c A`. -/
theorem exists_sectorial_decomp_of_sectorialPhaseIn {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) :
    ∃ Q : Matrix n n ℂ, IsUnit Q ∧
      A = Qᴴ * diagonal (fun a ↦
        Complex.exp (Complex.I * sectorialPhaseIn c A (Fintype.equivFin n a))) * Q := by
  classical
  simp only [sectorialPhaseIn, dite_eq_left hc]
  exact (Classical.choose_spec (exists_sectorialPhaseIn_spec hc)).2.2

/-- Uniqueness characterization of `sectorialPhaseIn c A` from any antitone congruence
decomposition with phases in `(c - π/2, c + π/2)`. -/
theorem sectorialPhaseIn_eq_of_decomp {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) {φ : Fin (Fintype.card n) → ℝ} (hφ : Antitone φ)
    (hmem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    {Q : Matrix n n ℂ} (hQ : IsUnit Q)
    (hA : A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * φ (Fintype.equivFin n a))) * Q) :
    sectorialPhaseIn c A = φ := by
  obtain ⟨Q₀, hQ₀, hA₀⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
  have hmult := hc.isSectorial.unique_diagonal_multiset hQ₀ hQ
    (fun _ ↦ by simp) (fun _ ↦ by simp) hA₀ hA
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x)
  have he_map : ∀ ψ : Fin (Fintype.card n) → ℝ,
      Finset.univ.val.map (fun a ↦ g (ψ (e a))) = (Finset.univ.val.map ψ).map g := fun ψ ↦ by
    have he_val : Finset.univ.val.map e = Finset.univ.val := by simp
    calc Finset.univ.val.map (fun a ↦ g (ψ (e a)))
        = ((Finset.univ.val.map e).map ψ).map g := by
          simp only [Multiset.map_map, Function.comp_def]
      _ = (Finset.univ.val.map ψ).map g := by rw [he_val]
  have hg_map : (Finset.univ.val.map (sectorialPhaseIn c A)).map g =
      (Finset.univ.val.map φ).map g := by
    rw [← he_map (sectorialPhaseIn c A), ← he_map φ]; exact hmult
  exact antitone_eq_of_exp_map_eq (sectorialPhaseIn_antitone c A) hφ
    (by linarith [Real.pi_pos]) (sectorialPhaseIn_mem_Ioo hc) hmem hg_map

/-- Invertible $*$-congruence invariance of `sectorialPhaseIn c A`. -/
theorem sectorialPhaseIn_conjTranspose_mul_mul (c : ℝ) (A : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : IsUnit Q) :
    sectorialPhaseIn c (Qᴴ * A * Q) = sectorialPhaseIn c A := by
  have hiff : IsInHalfPlane c (Qᴴ * A * Q) ↔ IsInHalfPlane c A :=
    isInHalfPlane_conjTranspose_mul_mul_iff hQ
  by_cases hc : IsInHalfPlane c A
  · obtain ⟨Q₀, hQ₀, hA₀⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
    refine sectorialPhaseIn_eq_of_decomp (hiff.mpr hc) (sectorialPhaseIn_antitone c A)
      (sectorialPhaseIn_mem_Ioo hc) (hQ₀.mul hQ) ?_
    conv_lhs => rw [hA₀]
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [sectorialPhaseIn_of_not_isInHalfPlane hc,
      sectorialPhaseIn_of_not_isInHalfPlane (fun h ↦ hc (hiff.mp h))]

/-- Canonical continuous-branch phase center `phaseCenter A ∈ Set.Ioc (-π) π` of a sectorial
matrix `A` (defaulting to `0` when `¬ A.IsSectorial` or `IsEmpty n`). -/
def phaseCenter (A : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : A.IsSectorial ∧ Nonempty n then
    have : Nonempty n := h.2
    let c₀ := Classical.choose h.1.exists_angle_re_exp_mul_pos
    let ψ := sectorialPhaseIn c₀ A
    let cMid := (ψ ⟨0, Fintype.card_pos⟩ +
      ψ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2
    let m : ℤ := Int.floor ((Real.pi - cMid) / (2 * Real.pi))
    cMid + 2 * Real.pi * m
  else 0

/-- Canonical descending ordered congruence phases of `A`, centered at `phaseCenter A`. -/
def sectorialPhase (A : Matrix n n ℂ) : Fin (Fintype.card n) → ℝ :=
  sectorialPhaseIn (phaseCenter A) A

/-- Definitional expansion of `Matrix.sectorialPhase`. -/
theorem sectorialPhase_def (A : Matrix n n ℂ) :
    sectorialPhase A = sectorialPhaseIn (phaseCenter A) A := by
  unfold sectorialPhase; rfl

/-- Maximum congruence phase of `A` (defaulting to `0` when `¬ A.IsSectorial` or `IsEmpty n`). -/
def maxPhase (A : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : Nonempty n then
    have : Nonempty n := h
    sectorialPhase A ⟨0, Fintype.card_pos⟩
  else 0

/-- Minimum congruence phase of `A` (defaulting to `0` when `¬ A.IsSectorial` or `IsEmpty n`). -/
def minPhase (A : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : Nonempty n then
    have : Nonempty n := h
    sectorialPhase A ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  else 0

/-- On an empty index type, `phaseCenter A = 0`. -/
@[simp]
theorem phaseCenter_of_isEmpty [IsEmpty n] (A : Matrix n n ℂ) : phaseCenter A = 0 := by
  classical unfold phaseCenter
  exact dite_eq_right fun h ↦ (not_nonempty_iff.mpr ‹IsEmpty n›) h.2

/-- On an empty index type, `maxPhase A = 0`. -/
@[simp]
theorem maxPhase_of_isEmpty [IsEmpty n] (A : Matrix n n ℂ) : maxPhase A = 0 := by
  classical unfold maxPhase
  exact dite_eq_right (not_nonempty_iff.mpr ‹IsEmpty n›)

/-- On an empty index type, `minPhase A = 0`. -/
@[simp]
theorem minPhase_of_isEmpty [IsEmpty n] (A : Matrix n n ℂ) : minPhase A = 0 := by
  classical unfold minPhase
  exact dite_eq_right (not_nonempty_iff.mpr ‹IsEmpty n›)

/-- For a non-sectorial matrix, `phaseCenter A = 0`. -/
theorem phaseCenter_of_not_isSectorial {A : Matrix n n ℂ} (hA : ¬ A.IsSectorial) :
    phaseCenter A = 0 := by
  classical unfold phaseCenter; exact dite_eq_right fun h ↦ hA h.1

/-- For a non-sectorial matrix, `sectorialPhase A = 0`. -/
theorem sectorialPhase_of_not_isSectorial {A : Matrix n n ℂ} (hA : ¬ A.IsSectorial) :
    sectorialPhase A = 0 := by
  rw [sectorialPhase_def, phaseCenter_of_not_isSectorial hA]
  exact sectorialPhaseIn_of_not_isInHalfPlane fun h ↦ hA h.isSectorial

/-- For a non-sectorial matrix, `maxPhase A = 0`. -/
theorem maxPhase_of_not_isSectorial {A : Matrix n n ℂ} (hA : ¬ A.IsSectorial) :
    maxPhase A = 0 := by
  classical unfold maxPhase
  by_cases hn : Nonempty n <;> simp [hn, sectorialPhase_of_not_isSectorial hA]

/-- For a non-sectorial matrix, `minPhase A = 0`. -/
theorem minPhase_of_not_isSectorial {A : Matrix n n ℂ} (hA : ¬ A.IsSectorial) :
    minPhase A = 0 := by
  classical unfold minPhase
  by_cases hn : Nonempty n <;> simp [hn, sectorialPhase_of_not_isSectorial hA]

/-- On nonempty `n`, `maxPhase A` equals the largest ordered phase `sectorialPhase A 0`. -/
theorem maxPhase_eq_sectorialPhase_zero [Nonempty n] (A : Matrix n n ℂ) :
    maxPhase A = sectorialPhase A ⟨0, Fintype.card_pos⟩ := by
  classical unfold maxPhase; exact dite_eq_left ‹Nonempty n›

/-- On nonempty `n`, `minPhase A` equals the smallest ordered phase
`sectorialPhase A ⟨card n - 1, ...⟩`. -/
theorem minPhase_eq_sectorialPhase_last [Nonempty n] (A : Matrix n n ℂ) :
    minPhase A = sectorialPhase A ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  by classical unfold minPhase; exact dite_eq_left ‹Nonempty n›

private lemma sectorialPhase_core_props {A : Matrix n n ℂ} (hA : A.IsSectorial) [Nonempty n] :
    IsInHalfPlane (phaseCenter A) A ∧ phaseCenter A ∈ Set.Ioc (-Real.pi) Real.pi ∧
    maxPhase A - minPhase A < Real.pi ∧ phaseCenter A = (maxPhase A + minPhase A) / 2 := by
  classical
  have hcomb : A.IsSectorial ∧ Nonempty n := ⟨hA, inferInstance⟩
  set c₀ := Classical.choose hA.exists_angle_re_exp_mul_pos
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := Classical.choose_spec hA.exists_angle_re_exp_mul_pos
  have hc₀ : IsInHalfPlane c₀ A :=
    isInHalfPlane_iff.mpr fun z hz ↦ hc₁_pos.trans_le (hc₁ z hz)
  set ψ := sectorialPhaseIn c₀ A
  let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set cMid := (ψ i₀ + ψ i₁) / 2
  set m : ℤ := Int.floor ((Real.pi - cMid) / (2 * Real.pi))
  have hc_eq : phaseCenter A = cMid + 2 * Real.pi * m := by
    unfold phaseCenter; simp only [dite_eq_left hcomb]; rfl
  set c := phaseCenter A
  have hc_mem : c ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hfl := Int.floor_le ((Real.pi - cMid) / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one ((Real.pi - cMid) / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    rw [le_div_iff₀ h2pi] at hfl; rw [div_lt_iff₀ h2pi] at hlt; rw [hc_eq]
    exact ⟨by linarith, by linarith⟩
  have hψ₀_mem : ψ i₀ ∈ Set.Ioo (c₀ - Real.pi / 2) (c₀ + Real.pi / 2) :=
    sectorialPhaseIn_mem_Ioo hc₀ i₀
  have hψ₁_mem : ψ i₁ ∈ Set.Ioo (c₀ - Real.pi / 2) (c₀ + Real.pi / 2) :=
    sectorialPhaseIn_mem_Ioo hc₀ i₁
  let φ : Fin (Fintype.card n) → ℝ := fun i ↦ ψ i + 2 * Real.pi * m
  have hφ_mem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := fun i ↦ by
    have hle₁ : ψ i₁ ≤ ψ i := sectorialPhaseIn_antitone c₀ A
      (by rw [Fin.le_def]; change i.1 ≤ Fintype.card n - 1; have := i.2; omega)
    have hle₀ : ψ i ≤ ψ i₀ := sectorialPhaseIn_antitone c₀ A (Fin.zero_le i)
    dsimp only [φ]; rw [hc_eq]; dsimp only [cMid]
    exact ⟨by linarith [hψ₀_mem.2, hψ₁_mem.1], by linarith [hψ₀_mem.2, hψ₁_mem.1]⟩
  obtain ⟨Q, hQ, hAQ⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc₀
  have hAQ' : A = Qᴴ * diagonal (fun a ↦
      Complex.exp (Complex.I * φ (Fintype.equivFin n a))) * Q := by
    have hdiag : (fun a ↦ Complex.exp (Complex.I * ψ (Fintype.equivFin n a))) =
        fun a ↦ Complex.exp (Complex.I * φ (Fintype.equivFin n a)) := funext fun a ↦ by
      dsimp only [φ]; push_cast; rw [mul_add, Complex.exp_add]
      have hper : Complex.exp (Complex.I * (2 * Real.pi * m)) = 1 := by
        rw [show Complex.I * (2 * Real.pi * m) = (m : ℤ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hper, mul_one]
    rwa [hdiag] at hAQ
  have hc_half : IsInHalfPlane c A := sectorial_isInHalfPlane_of_decomp hQ (fun a ↦ hφ_mem _) hAQ'
  have hsec_eq : sectorialPhase A = φ := by
    rw [sectorialPhase_def]
    exact sectorialPhaseIn_eq_of_decomp hc_half
      (fun i j hij ↦ by dsimp only [φ]; linarith [sectorialPhaseIn_antitone c₀ A hij])
      hφ_mem hQ hAQ'
  have hmax : maxPhase A = ψ i₀ + 2 * Real.pi * m := by
    rw [maxPhase_eq_sectorialPhase_zero, hsec_eq]
  have hmin : minPhase A = ψ i₁ + 2 * Real.pi * m := by
    rw [minPhase_eq_sectorialPhase_last, hsec_eq]
  refine ⟨hc_half, hc_mem, ?_, ?_⟩
  · rw [hmax, hmin]; linarith [hψ₀_mem.2, hψ₁_mem.1]
  · rw [hc_eq, hmax, hmin]; dsimp only [cMid]; ring

/-- Every sectorial matrix lies in the open half-plane centered at `phaseCenter A`. -/
theorem IsSectorial.isInHalfPlane_phaseCenter {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    IsInHalfPlane (phaseCenter A) A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [isInHalfPlane_iff]; intro z hz
    simp only [numericalRange_eq_empty_of_isEmpty, mem_empty_iff_false] at hz
  · exact (sectorialPhase_core_props hA).1

/-- `sectorialPhase A` is antitone (non-increasing) in the index. -/
theorem sectorialPhase_antitone (A : Matrix n n ℂ) : Antitone (sectorialPhase A) :=
  sectorialPhaseIn_antitone (phaseCenter A) A

/-- Sub-$\pi$ phase spread: `maxPhase A - minPhase A < π`. -/
theorem maxPhase_sub_minPhase_lt_pi (A : Matrix n n ℂ) : maxPhase A - minPhase A < Real.pi := by
  by_cases hA : A.IsSectorial
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp [Real.pi_pos]
    · exact (sectorialPhase_core_props hA).2.2.1
  · rw [maxPhase_of_not_isSectorial hA, minPhase_of_not_isSectorial hA, sub_zero]
    exact Real.pi_pos

/-- `phaseCenter A` equals the midpoint `(maxPhase A + minPhase A) / 2`. -/
theorem phaseCenter_eq_midpoint (A : Matrix n n ℂ) :
    phaseCenter A = (maxPhase A + minPhase A) / 2 := by
  by_cases hA : A.IsSectorial
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp
    · exact (sectorialPhase_core_props hA).2.2.2
  · rw [phaseCenter_of_not_isSectorial hA, maxPhase_of_not_isSectorial hA,
      minPhase_of_not_isSectorial hA]
    ring

/-- `phaseCenter A` always lies in `Set.Ioc (-π) π`. -/
theorem phaseCenter_mem_Ioc (A : Matrix n n ℂ) :
    phaseCenter A ∈ Set.Ioc (-Real.pi) Real.pi := by
  by_cases hA : A.IsSectorial
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp [Real.pi_pos, Real.pi_pos.le]
    · exact (sectorialPhase_core_props hA).2.1
  · rw [phaseCenter_of_not_isSectorial hA]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩

/-- Every canonical phase `sectorialPhase A i` lies in
`(phaseCenter A - π/2, phaseCenter A + π/2)`. -/
theorem sectorialPhase_mem_Ioo_phaseCenter (A : Matrix n n ℂ) (i : Fin (Fintype.card n)) :
    sectorialPhase A i ∈ Set.Ioo (phaseCenter A - Real.pi / 2) (phaseCenter A + Real.pi / 2) := by
  by_cases hA : A.IsSectorial
  · exact sectorialPhaseIn_mem_Ioo hA.isInHalfPlane_phaseCenter i
  · rw [sectorialPhase_of_not_isSectorial hA, phaseCenter_of_not_isSectorial hA]
    simp [Real.pi_pos]

/-- Existence of a $*$-congruence decomposition realizing `sectorialPhase A`. -/
theorem exists_sectorial_decomp_of_sectorialPhase {A : Matrix n n ℂ}
    (hA : A.IsSectorial) :
    ∃ Q : Matrix n n ℂ, IsUnit Q ∧
      A = Qᴴ * diagonal (fun a ↦
        Complex.exp (Complex.I * sectorialPhase A (Fintype.equivFin n a))) * Q :=
  exists_sectorial_decomp_of_sectorialPhaseIn hA.isInHalfPlane_phaseCenter

private lemma phase_shift_impossible {k : ℕ} {ψ φ : Fin k → ℝ} (hψ : Antitone ψ) (hφ : Antitone φ)
    {c₁ c : ℝ} (hc₁ : c₁ ∈ Set.Ioc (-Real.pi) Real.pi) (hc : c ∈ Set.Ioc (-Real.pi) Real.pi)
    (hmem₁ : ∀ i, ψ i ∈ Set.Ioo (c₁ - Real.pi / 2) (c₁ + Real.pi / 2))
    (hmem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (i₀ i₁ : Fin k) (hc₁_mid : c₁ = (ψ i₀ + ψ i₁) / 2) (hc_mid : c = (φ i₀ + φ i₁) / 2)
    (hmap : (Finset.univ.val.map ψ).map (fun x : ℝ ↦ Complex.exp (Complex.I * x)) =
      (Finset.univ.val.map φ).map (fun x : ℝ ↦ Complex.exp (Complex.I * x)))
    (hpi : Real.pi < c₁ - c) : False := by
  have hlt2 : c₁ - c < 2 * Real.pi := by linarith [hc₁.2, hc.1]
  have hexp_shift : (Finset.univ.val.map (fun i ↦ φ i + 2 * Real.pi)).map
      (fun x : ℝ ↦ Complex.exp (Complex.I * x)) =
      (Finset.univ.val.map φ).map (fun x : ℝ ↦ Complex.exp (Complex.I * x)) := by
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    dsimp only [Function.comp_apply]; push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * Real.pi : ℂ), Complex.exp_two_pi_mul_I,
      mul_one]
  have heq := antitone_eq_of_exp_map_eq (φ₂ := fun i ↦ φ i + 2 * Real.pi)
    (a := c₁ - Real.pi / 2) (b := c₁ + 3 * Real.pi / 2)
    hψ (fun i j hij ↦ by dsimp only; linarith [hφ hij])
    (by linarith [Real.pi_pos])
    (fun i ↦ ⟨(hmem₁ i).1, by linarith [(hmem₁ i).2, Real.pi_pos]⟩)
    (fun i ↦ ⟨by linarith [(hmem i).1, hlt2], by linarith [(hmem i).2, hpi]⟩)
    (by rw [hexp_shift]; exact hmap)
  have h0 : ψ i₀ = φ i₀ + 2 * Real.pi := congrFun heq i₀
  have h1 : ψ i₁ = φ i₁ + 2 * Real.pi := congrFun heq i₁
  linarith

/-- Uniqueness characterization of `sectorialPhase A` from any antitone congruence decomposition
with span `< π` and midpoint in `(-π, π]`. -/
theorem sectorialPhase_eq_of_decomp {A Q : Matrix n n ℂ}
    {φ : Fin (Fintype.card n) → ℝ} (hQ : IsUnit Q) (hφ : Antitone φ)
    (hspan : ∀ _ : Nonempty n,
      φ ⟨0, Fintype.card_pos⟩ -
        φ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < Real.pi)
    (hmid : ∀ _ : Nonempty n,
      (φ ⟨0, Fintype.card_pos⟩ +
        φ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2 ∈
          Set.Ioc (-Real.pi) Real.pi)
    (hA : A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * φ (Fintype.equivFin n a))) * Q) :
    sectorialPhase A = φ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · ext i; exact Fin.elim0 (Fin.cast Fintype.card_eq_zero i)
  · let i₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    let i₁ : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set c := (φ i₀ + φ i₁) / 2; have hsp : φ i₀ - φ i₁ < Real.pi := hspan hn
    have hcm : c ∈ Set.Ioc (-Real.pi) Real.pi := hmid hn
    have hmem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := fun i ↦ by
      have hle₁ : φ i₁ ≤ φ i := hφ (by
        rw [Fin.le_def]; change i.1 ≤ Fintype.card n - 1; have := i.2; omega)
      have hle₀ : φ i ≤ φ i₀ := hφ (Fin.zero_le i)
      dsimp only [c]; exact ⟨by linarith, by linarith⟩
    have hc_half : IsInHalfPlane c A := sectorial_isInHalfPlane_of_decomp hQ (fun a ↦ hmem _) hA
    have hA_sec : A.IsSectorial := hc_half.isSectorial
    obtain ⟨Q₁, hQ₁, hA₁⟩ := exists_sectorial_decomp_of_sectorialPhase hA_sec
    let ψ := sectorialPhase A; set c₁ := phaseCenter A
    have hc₁_mem : c₁ ∈ Set.Ioc (-Real.pi) Real.pi := phaseCenter_mem_Ioc A
    have hmem₁ : ∀ i, ψ i ∈ Set.Ioo (c₁ - Real.pi / 2) (c₁ + Real.pi / 2) :=
      sectorialPhase_mem_Ioo_phaseCenter A
    have hmult := hA_sec.unique_diagonal_multiset hQ₁ hQ
      (fun _ ↦ by simp) (fun _ ↦ by simp) hA₁ hA
    let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x)
    have he_map : ∀ η : Fin (Fintype.card n) → ℝ,
        Finset.univ.val.map (fun a ↦ g (η (e a))) = (Finset.univ.val.map η).map g := fun η ↦ by
      have he_val : Finset.univ.val.map e = Finset.univ.val := by simp
      calc Finset.univ.val.map (fun a ↦ g (η (e a)))
          = ((Finset.univ.val.map e).map η).map g := by
            simp only [Multiset.map_map, Function.comp_def]
        _ = (Finset.univ.val.map η).map g := by rw [he_val]
    have hg_map : (Finset.univ.val.map ψ).map g = (Finset.univ.val.map φ).map g := by
      rw [← he_map ψ, ← he_map φ]; exact hmult
    have hc1_eq : c₁ = (ψ i₀ + ψ i₁) / 2 := by
      dsimp only [c₁]
      rw [phaseCenter_eq_midpoint A, maxPhase_eq_sectorialPhase_zero,
        minPhase_eq_sectorialPhase_last]
    by_cases hdist : |c - c₁| ≤ Real.pi
    · obtain ⟨hl, hr⟩ := abs_le.mp hdist
      have hdiff : max c c₁ - min c c₁ ≤ Real.pi := by
        rcases le_total c c₁ with h | h
        · rw [max_eq_right h, min_eq_left h]; linarith
        · rw [max_eq_left h, min_eq_right h]; linarith
      exact antitone_eq_of_exp_map_eq
        (a := min c c₁ - Real.pi / 2) (b := max c c₁ + Real.pi / 2)
        (sectorialPhase_antitone A) hφ (by linarith)
        (fun i ↦ ⟨by linarith [min_le_right c c₁, (hmem₁ i).1],
          by linarith [le_max_right c c₁, (hmem₁ i).2]⟩)
        (fun i ↦ ⟨by linarith [min_le_left c c₁, (hmem i).1],
          by linarith [le_max_left c c₁, (hmem i).2]⟩) hg_map
    · rw [not_le] at hdist
      rcases lt_trichotomy c c₁ with hlt | heq | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdist
        exact False.elim (phase_shift_impossible (sectorialPhase_antitone A) hφ hc₁_mem hcm
          hmem₁ hmem i₀ i₁ hc1_eq rfl hg_map hdist)
      · exact False.elim (absurd hdist (by simpa [heq] using Real.pi_pos.not_gt))
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        exact False.elim (phase_shift_impossible hφ (sectorialPhase_antitone A) hcm hc₁_mem
          hmem hmem₁ i₀ i₁ rfl hc1_eq hg_map.symm hdist)

/-- Invertible $*$-congruence invariance of `sectorialPhase A`. -/
theorem sectorialPhase_conjTranspose_mul_mul (A : Matrix n n ℂ)
    {Q : Matrix n n ℂ} (hQ : IsUnit Q) : sectorialPhase (Qᴴ * A * Q) = sectorialPhase A := by
  by_cases hA : A.IsSectorial
  · obtain ⟨Q₀, hQ₀, hA₀⟩ := exists_sectorial_decomp_of_sectorialPhase hA
    refine sectorialPhase_eq_of_decomp (hQ₀.mul hQ) (sectorialPhase_antitone A)
      (fun _ ↦ by
        rw [← maxPhase_eq_sectorialPhase_zero, ← minPhase_eq_sectorialPhase_last]
        exact maxPhase_sub_minPhase_lt_pi A)
      (fun _ ↦ by
        rw [← maxPhase_eq_sectorialPhase_zero, ← minPhase_eq_sectorialPhase_last,
          ← phaseCenter_eq_midpoint]
        exact phaseCenter_mem_Ioc A) ?_
    calc Qᴴ * A * Q
        = Qᴴ * (Q₀ᴴ * diagonal (fun a ↦
            Complex.exp (Complex.I * sectorialPhase A (Fintype.equivFin n a))) * Q₀) * Q := by
          conv_lhs => rw [hA₀]
      _ = (Q₀ * Q)ᴴ * diagonal (fun a ↦
            Complex.exp (Complex.I * sectorialPhase A (Fintype.equivFin n a))) * (Q₀ * Q) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [sectorialPhase_of_not_isSectorial hA,
      sectorialPhase_of_not_isSectorial (by rwa [isSectorial_conjTranspose_mul_mul_iff hQ])]

/-- Pointwise reindexing invariance of `sectorialPhase` along `e : n ≃ m`. -/
theorem sectorialPhase_reindex_apply {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℂ)
    (e : n ≃ m) (i : Fin (Fintype.card m)) :
    sectorialPhase (Matrix.reindex e e A) i =
      sectorialPhase A (Fin.cast (Fintype.card_congr e).symm i) := by
  classical
  by_cases hA : A.IsSectorial
  · rcases isEmpty_or_nonempty m with hm | hm
    · exact Fin.elim0 (Fin.cast Fintype.card_eq_zero i)
    · have : Nonempty n := ⟨e.symm hm.some⟩
      let φ : Fin (Fintype.card m) → ℝ :=
        fun j ↦ sectorialPhase A (Fin.cast (Fintype.card_congr e).symm j)
      obtain ⟨Q₀, hQ₀, hA₀⟩ := exists_sectorial_decomp_of_sectorialPhase hA
      let eN := Fintype.equivFin n; let eM := Fintype.equivFin m
      let τ : Equiv.Perm m :=
        eM.trans ((finCongr (Fintype.card_congr e)).symm.trans (eN.symm.trans e))
      obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm τ
      have hQ₀' : IsUnit (Matrix.reindex e e Q₀) :=
        sectorial_isUnit_of_mulVec_injective fun v₁ v₂ h ↦ by
          have hinj := sectorial_mulVec_injective_of_isUnit hQ₀
          have h' : Q₀.mulVecLin (v₁ ∘ e) = Q₀.mulVecLin (v₂ ∘ e) := by
            ext a
            have ha := congrFun h (e a)
            simp only [mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
              Equiv.symm_apply_apply] at ha ⊢
            rw [← e.sum_comp (fun j ↦ Q₀ a (e.symm j) * v₁ j),
              ← e.sum_comp (fun j ↦ Q₀ a (e.symm j) * v₂ j)] at ha
            simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ha
          ext b; simpa using congrFun (hinj h') (e.symm b)
      have hre_eq : Matrix.reindex e e A =
          (P * Matrix.reindex e e Q₀)ᴴ *
            diagonal (fun b ↦ Complex.exp (Complex.I * φ (eM b))) *
          (P * Matrix.reindex e e Q₀) := by
        let d₀ : n → ℂ := fun a ↦ Complex.exp (Complex.I * sectorialPhase A (eN a))
        have hA₀' : A = Q₀ᴴ * diagonal d₀ * Q₀ := hA₀
        have h1 : Matrix.reindex e e A =
            (Matrix.reindex e e Q₀)ᴴ * diagonal (fun b ↦ d₀ (e.symm b)) *
              (Matrix.reindex e e Q₀) := by
          have hdsub : (diagonal d₀).submatrix e.symm e.symm =
              diagonal (fun b ↦ d₀ (e.symm b)) := by
            ext a b; simp [diagonal_apply, e.symm.injective.eq_iff]
          rw [reindex_apply, reindex_apply, hA₀', ← submatrix_mul_equiv (Q₀ᴴ * diagonal d₀) Q₀
            e.symm e.symm e.symm, ← submatrix_mul_equiv Q₀ᴴ (diagonal d₀) e.symm e.symm e.symm,
            ← conjTranspose_submatrix, hdsub]
        have hdiag : diagonal (fun b ↦ d₀ (e.symm b)) =
            Pᴴ * diagonal (fun b ↦ Complex.exp (Complex.I * φ (eM b))) * P := by
          have hfun : (fun b ↦ d₀ (e.symm (τ b))) =
              fun b ↦ Complex.exp (Complex.I * φ (eM b)) := funext fun b ↦ by
            have hτ : eN (e.symm (τ b)) = Fin.cast (Fintype.card_congr e).symm (eM b) := by
              simp [τ]
            simp only [d₀, hτ, φ]
          rw [← hfun]; exact hP_diag _
        rw [h1, hdiag, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have h0 : Fin.cast (Fintype.card_congr e).symm ⟨0, Fintype.card_pos⟩ =
          ⟨0, Fintype.card_pos⟩ := rfl
      have h1 : Fin.cast (Fintype.card_congr e).symm
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        ext; simp [Fintype.card_congr e]
      exact congrFun (sectorialPhase_eq_of_decomp (hP.mul hQ₀')
        (fun j₁ j₂ hij ↦ sectorialPhase_antitone A
          (show Fin.cast (Fintype.card_congr e).symm j₁ ≤
            Fin.cast (Fintype.card_congr e).symm j₂ from hij))
        (fun _ ↦ by
          rw [h0, h1, ← maxPhase_eq_sectorialPhase_zero, ← minPhase_eq_sectorialPhase_last]
          exact maxPhase_sub_minPhase_lt_pi A)
        (fun _ ↦ by
          rw [h0, h1, ← maxPhase_eq_sectorialPhase_zero, ← minPhase_eq_sectorialPhase_last,
            ← phaseCenter_eq_midpoint]
          exact phaseCenter_mem_Ioc A) hre_eq) i
  · have hA' : ¬ (Matrix.reindex e e A).IsSectorial := by rwa [isSectorial_reindex_iff]
    rw [sectorialPhase_of_not_isSectorial hA, sectorialPhase_of_not_isSectorial hA']; rfl

/-- Self-reindexing invariance `sectorialPhase (Matrix.reindex e e A) = sectorialPhase A`. -/
theorem sectorialPhase_reindex (A : Matrix n n ℂ) (e : n ≃ n) :
    sectorialPhase (Matrix.reindex e e A) = sectorialPhase A := by
  ext i; simpa using sectorialPhase_reindex_apply A e i

end SectorialPhase

/-! ### 3. `Fin k` Uniqueness Helpers and Ordered Schur Form of `A⁻¹ * Aᴴ` -/

section FinSpecialization

/-- `Fin k` specialization of `exists_sectorial_decomp_of_sectorialPhaseIn`. -/
theorem exists_sectorial_decomp_of_sectorialPhaseIn_fin {c : ℝ} {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hc : IsInHalfPlane c A) :
    ∃ Q : Matrix (Fin k) (Fin k) ℂ, IsUnit Q ∧
      A = Qᴴ * diagonal (fun i : Fin k ↦
        Complex.exp (Complex.I * sectorialPhaseIn c A (Fin.cast (Fintype.card_fin k).symm i))) *
        Q := by
  classical
  obtain ⟨Q₀, hQ₀, hA₀⟩ := exists_sectorial_decomp_of_sectorialPhaseIn hc
  let e := Fintype.equivFin (Fin k)
  let fc := finCongr (Fintype.card_fin k)
  obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm (fc.symm.trans e.symm)
  refine ⟨P * Q₀, hP.mul hQ₀, ?_⟩
  have hd : diagonal (fun a : Fin k ↦ Complex.exp (Complex.I * sectorialPhaseIn c A (e a))) =
      Pᴴ * diagonal (fun i : Fin k ↦
        Complex.exp (Complex.I * sectorialPhaseIn c A (fc.symm i))) * P := by
    simpa [fc] using
      hP_diag (fun a : Fin k ↦ Complex.exp (Complex.I * sectorialPhaseIn c A (e a)))
  conv_lhs => rw [hA₀]
  rw [hd, conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl

/-- `Fin k` specialization of `exists_sectorial_decomp_of_sectorialPhase`. -/
theorem exists_sectorial_decomp_of_sectorialPhase_fin {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsSectorial) :
    ∃ Q : Matrix (Fin k) (Fin k) ℂ, IsUnit Q ∧
      A = Qᴴ * diagonal (fun i : Fin k ↦
        Complex.exp (Complex.I * sectorialPhase A (Fin.cast (Fintype.card_fin k).symm i))) * Q :=
  exists_sectorial_decomp_of_sectorialPhaseIn_fin hA.isInHalfPlane_phaseCenter

/-- `Fin k` specialization of `sectorialPhaseIn_eq_of_decomp`. -/
theorem sectorialPhaseIn_eq_of_decomp_fin {c : ℝ} {k : ℕ}
    {B Q : Matrix (Fin k) (Fin k) ℂ} (hc : IsInHalfPlane c B)
    {φ : Fin k → ℝ} (hφ : Antitone φ)
    (hmem : ∀ i, φ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hQ : IsUnit Q)
    (hB : B = Qᴴ * diagonal (fun i : Fin k ↦ Complex.exp (Complex.I * φ i)) * Q) :
    ∀ i : Fin k, sectorialPhaseIn c B (Fin.cast (Fintype.card_fin k).symm i) = φ i := by
  classical
  let e := Fintype.equivFin (Fin k); let fc := finCongr (Fintype.card_fin k)
  let φ' : Fin (Fintype.card (Fin k)) → ℝ := fun j ↦ φ (fc j)
  obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm (e.trans fc)
  have hB' :
      B = (P * Q)ᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ' (e i))) * (P * Q) := by
    have hd : diagonal (fun i : Fin k ↦ Complex.exp (Complex.I * φ i)) =
        Pᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ' (e i))) * P :=
      hP_diag (fun i : Fin k ↦ Complex.exp (Complex.I * φ i))
    rw [hB, hd, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hsec := sectorialPhaseIn_eq_of_decomp hc (fun j₁ j₂ hij ↦ hφ hij)
    (fun j ↦ hmem (fc j)) (hP.mul hQ) hB'
  intro i; exact congrFun hsec (Fin.cast (Fintype.card_fin k).symm i)

/-- `Fin k` specialization of `sectorialPhase_eq_of_decomp`. -/
theorem sectorialPhase_eq_of_decomp_fin {k : ℕ} {B Q : Matrix (Fin k) (Fin k) ℂ}
    {φ : Fin k → ℝ} (hQ : IsUnit Q) (hφ : Antitone φ)
    (hspan : ∀ hk : 0 < k, φ ⟨0, hk⟩ - φ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ < Real.pi)
    (hmid : ∀ hk : 0 < k,
      (φ ⟨0, hk⟩ + φ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) / 2 ∈ Set.Ioc (-Real.pi) Real.pi)
    (hB : B = Qᴴ * diagonal (fun i : Fin k ↦ Complex.exp (Complex.I * φ i)) * Q) :
    ∀ i : Fin k, sectorialPhase B (Fin.cast (Fintype.card_fin k).symm i) = φ i := by
  classical
  let e := Fintype.equivFin (Fin k); let fc := finCongr (Fintype.card_fin k)
  let φ' : Fin (Fintype.card (Fin k)) → ℝ := fun j ↦ φ (fc j)
  obtain ⟨P, hP, hP_diag⟩ := sectorial_exists_permMatrix_of_perm (e.trans fc)
  have hB' :
      B = (P * Q)ᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ' (e i))) * (P * Q) := by
    have hd : diagonal (fun i : Fin k ↦ Complex.exp (Complex.I * φ i)) =
        Pᴴ * diagonal (fun i ↦ Complex.exp (Complex.I * φ' (e i))) * P :=
      hP_diag (fun i : Fin k ↦ Complex.exp (Complex.I * φ i))
    rw [hB, hd, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h0 (hn : Nonempty (Fin k)) :
      fc ⟨0, Fintype.card_pos⟩ = ⟨0, Fin.pos hn.some⟩ := rfl
  have h1 (hn : Nonempty (Fin k)) :
      fc ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        ⟨k - 1, Nat.sub_lt (Fin.pos hn.some) Nat.one_pos⟩ := by
    ext; simp [fc]
  have hsec := sectorialPhase_eq_of_decomp (hP.mul hQ) (fun j₁ j₂ hij ↦ hφ hij)
    (fun hn ↦ by rw [h0 hn, h1 hn]; exact hspan (Fin.pos hn.some))
    (fun hn ↦ by rw [h0 hn, h1 hn]; exact hmid (Fin.pos hn.some)) hB'
  intro i; exact congrFun hsec (Fin.cast (Fintype.card_fin k).symm i)

/-- Canonical phases of a diagonal unitary matrix `diagonal (fun j ↦ exp (I * φ j))` equal `φ`
when `φ` is antitone with span `< π` and midpoint in `(-π, π]`. -/
theorem sectorialPhase_diagonal_exp {k : ℕ} {φ : Fin k → ℝ} (hφ : Antitone φ)
    (hspan : ∀ hk : 0 < k, φ ⟨0, hk⟩ - φ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ < Real.pi)
    (hmid : ∀ hk : 0 < k,
      (φ ⟨0, hk⟩ + φ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) / 2 ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∀ i : Fin k, sectorialPhase (diagonal fun j : Fin k ↦ Complex.exp (Complex.I * φ j))
      (Fin.cast (Fintype.card_fin k).symm i) = φ i :=
  sectorialPhase_eq_of_decomp_fin isUnit_one hφ hspan hmid
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one])

/-- **Ordered Schur form of `A⁻¹ * Aᴴ`**: for sectorial `A : Matrix (Fin k) (Fin k) ℂ`, there
exists `U ∈ unitaryGroup (Fin k) ℂ` such that `star U * (A⁻¹ * Aᴴ) * U` is upper triangular with
diagonal entries `exp (-2 * I * sectorialPhase A (Fin.cast (Fintype.card_fin k).symm i))`. -/
theorem exists_unitary_isUpperTriangular_inv_mul_conjTranspose {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsSectorial) :
    ∃ U ∈ unitaryGroup (Fin k) ℂ,
      (star U * (A⁻¹ * Aᴴ) * U).IsUpperTriangular ∧
      ∀ i : Fin k, (star U * (A⁻¹ * Aᴴ) * U) i i =
        Complex.exp (-2 * Complex.I *
          sectorialPhase A (Fin.cast (Fintype.card_fin k).symm i)) := by
  obtain ⟨Q, hQ, hAQ⟩ := exists_sectorial_decomp_of_sectorialPhase_fin hA
  let φ : Fin k → ℝ := fun i ↦ sectorialPhase A (Fin.cast (Fintype.card_fin k).symm i)
  let d : Fin k → ℂ := fun i ↦ Complex.exp (Complex.I * φ i)
  have hinv := inv_mul_conjTranspose_eq_of_conjTranspose_mul_diagonal_mul hQ
    (fun _ ↦ by simp) hAQ
  let f : Fin k → ℂ := fun i ↦ Complex.exp (-2 * Complex.I * φ i)
  have hstar_inv : (fun i ↦ star (d i) * (d i)⁻¹) = f := funext fun i ↦ by
    have h1 : star (d i) = Complex.exp (-Complex.I * φ i) := by
      simp [d, ← Complex.exp_conj]
    have h2 : (d i)⁻¹ = Complex.exp (-Complex.I * φ i) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [h1, h2, ← Complex.exp_add]; congr 1; ring
  have hroots : (List.ofFn f : Multiset ℂ) = (A⁻¹ * Aᴴ).charpoly.roots := by
    rw [hinv, hstar_inv, sectorial_charpoly_inv_conj_diagonal hQ,
      sectorial_roots_charpoly_diagonal, Fin.univ_val_map]
  obtain ⟨U, hU, htri, hdiag⟩ :=
    exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex (A⁻¹ * Aᴴ) hroots
  exact ⟨U, hU, htri, fun i ↦ by simpa [f, φ] using hdiag i⟩

end FinSpecialization

end Matrix
