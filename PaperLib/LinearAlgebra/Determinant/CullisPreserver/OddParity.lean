/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.CullisPreserver.Basic

import PaperLib.LinearAlgebra.Determinant.CullisPreserver.RankOne
import PaperLib.LinearAlgebra.Determinant.CullisPreserver.SymplecticForm

/-!
# Linear Preservers of Cullis' Determinant in Odd Parity

Over an arbitrary field `F`, this module classifies all `F`-linear maps
`T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F` preserving `Matrix.cullisDet` in odd
parity `Odd (n + k)` with `3 ≤ k`, `k + 2 ≤ n`, and `(k : ENat) < ENat.card F`.

In odd parity (`2 ≤ k ≤ n`), the additive translation radical of `Matrix.cullisDet` equals
`Matrix.equalRowsSubmodule n k F` over every field. Every linear `Matrix.cullisDet` preserver `T`
stabilizes `Matrix.equalRowsSubmodule n k F` and descends via `Matrix.diffLastRow` to an even-parity
preserver on `Matrix (Fin (n - 1)) (Fin k) F`; lifting back via orthogonal idempotents yields
invertible `A`, `B` and `ω : Matrix (Fin n) (Fin k) F →ₗ[F] equalRowsSubmodule n k F` with
`T X = A * X * B + ω X`.

## Main declarations

* `Matrix.forall_cullisDet_add_eq_iff_mem_equalRowsSubmodule`: when `Odd (n + k)` and `2 ≤ k ≤ n`,
  `∀ A, cullisDet (A + X) = cullisDet A` iff `X ∈ Matrix.equalRowsSubmodule n k F`.
* `Matrix.map_mem_equalRowsSubmodule_of_cullisDet_map_eq`: when `Odd (n + k)` and `2 ≤ k ≤ n`,
  every linear `Matrix.cullisDet` preserver stabilizes `Matrix.equalRowsSubmodule n k F`.
* `Matrix.exists_isUnit_mul_mul_add_equalRows_of_cullisDet_map_eq_odd`: decomposition
  `T X = A * X * B + ω X` with invertible `A`, `B` in odd parity (`3 ≤ k`, `k + 2 ≤ n`,
  `(k : ENat) < ENat.card F`).
* `Matrix.cullisDet_linear_preserver_odd_iff`: necessary and sufficient characterization of linear
  `Matrix.cullisDet` preservers in odd parity over any field `F` with `(k : ENat) < ENat.card F`.
* `Matrix.exists_nonbijective_cullisDet_preserver_fin_six_three`: concrete non-injective,
  non-surjective linear `Matrix.cullisDet` preserver on `Matrix (Fin 6) (Fin 3) ℚ`.
-/

public section

namespace Matrix

/-! ### 1. Private even-parity linear preserver engine -/

section EvenParityEngine

private lemma poly_eq_zero_of_natDegree_le_of_card_gt {F : Type*} [Field F] {k : ℕ}
    (hF : (k : ENat) < ENat.card F) {p : Polynomial F} (hdeg : p.natDegree ≤ k)
    (heval : ∀ t : F, p.eval t = 0) : p = 0 := by
  classical
  by_contra hp
  let s : Finset F := p.roots.toFinset
  let f : F → {x : F // x ∈ s} := fun t ↦
    ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (heval t))⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ congrArg Subtype.val h
  have hfin : Finite F := Finite.of_injective f hfinj
  cases nonempty_fintype F
  have hcard : Fintype.card F ≤ k :=
    ((Fintype.card_le_of_injective f hfinj).trans_eq (Fintype.card_coe s)).trans
      ((Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg))
  rw [ENat.card_eq_coe_fintype_card] at hF
  exact not_lt_of_ge (Nat.cast_le.mpr hcard) hF

private lemma bijective_of_cullisDet_map_eq_even {m k : ℕ} {F : Type*} [Field F]
    (heven : Even (m + k)) (hk : 2 ≤ k) (hkm : k ≤ m)
    (S : Matrix (Fin m) (Fin k) F →ₗ[F] Matrix (Fin m) (Fin k) F)
    (hS : ∀ Y, cullisDet (S Y) = cullisDet Y) : Function.Bijective S := by
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Y hY
    have hSY : S Y = 0 := LinearMap.mem_ker.mp hY
    exact eq_zero_of_forall_cullisDet_add_eq_of_even heven hk hkm fun A ↦ by
      rw [← hS (A + Y), map_add, hSY, add_zero, hS A]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private def IsDegLeOne {m k : ℕ} {F : Type*} [CommRing F] (Y : Matrix (Fin m) (Fin k) F) : Prop :=
  ∀ A : Matrix (Fin m) (Fin k) F,
    (cullisDet (A.map Polynomial.C +
      (Polynomial.X : Polynomial F) • Y.map Polynomial.C)).natDegree ≤ 1

private lemma isDegLeOne_map_iff {m k : ℕ} {F : Type*} [Field F] (hF : (k : ENat) < ENat.card F)
    (Se : Matrix (Fin m) (Fin k) F ≃ₗ[F] Matrix (Fin m) (Fin k) F)
    (hSe : ∀ Y, cullisDet (Se Y) = cullisDet Y) (Y : Matrix (Fin m) (Fin k) F) :
    IsDegLeOne (Se Y) ↔ IsDegLeOne Y := by
  have hpencil : ∀ A : Matrix (Fin m) (Fin k) F,
      cullisDet (A.map Polynomial.C + (Polynomial.X : Polynomial F) • (Se Y).map Polynomial.C) =
      cullisDet ((Se.symm A).map Polynomial.C +
        (Polynomial.X : Polynomial F) • Y.map Polynomial.C) := fun A ↦
    sub_eq_zero.mp <| poly_eq_zero_of_natDegree_le_of_card_gt hF
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (natDegree_cullisDet_add_X_smul_le _ _) (natDegree_cullisDet_add_X_smul_le _ _)))
      fun t ↦ by
        rw [Polynomial.eval_sub, eval_cullisDet_add_X_smul, eval_cullisDet_add_X_smul,
          ← hSe (Se.symm A + t • Y), map_add, map_smul, Se.apply_symm_apply, sub_self]
  refine ⟨fun h B ↦ ?_, fun h A ↦ (hpencil A).symm ▸ h (Se.symm A)⟩
  have h1 := h (Se B)
  rwa [hpencil (Se B), Se.symm_apply_apply] at h1

private def IsIsoCols {m : ℕ} {F : Type*} [CommRing F] (Y : Matrix (Fin m) (Fin 3) F) : Prop :=
  (∀ j : Fin 3, cullisOneForm m F (Y.col j) = 0) ∧
    ∀ j₁ j₂ : Fin 3, cullisBilinForm m F (Y.col j₁) (Y.col j₂) = 0

private lemma col_vecMulVec_eq_smul {m k : ℕ} {F : Type*} [CommRing F] (u : Fin m → F)
    (v : Fin k → F) (j : Fin k) : (vecMulVec u v).col j = v j • u := by
  ext i; simp [col_apply, vecMulVec_apply, mul_comm]

private lemma isIsoCols_of_rank_le_one_of_oneForm_eq_zero {m : ℕ} {F : Type*} [Field F]
    {Y : Matrix (Fin m) (Fin 3) F} (hrank : Y.rank ≤ 1)
    (hker : ∀ j : Fin 3, cullisOneForm m F (Y.col j) = 0) : IsIsoCols Y := by
  refine ⟨hker, fun j₁ j₂ ↦ ?_⟩
  obtain ⟨u, v, rfl⟩ := rank_le_one_iff_exists_vecMulVec.mp hrank
  rw [col_vecMulVec_eq_smul, col_vecMulVec_eq_smul, map_smul, map_smul, LinearMap.smul_apply,
    isAlt_cullisBilinForm m F u, smul_zero, smul_zero]

private lemma natDegree_C_add_X_mul_C_le {F : Type*} [Field F] (a b : F) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_C]; omega
  · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C])

private lemma dichotomy_isDegLeOne_three {m : ℕ} {F : Type*} [Field F]
    (hF : (3 : ENat) < ENat.card F) (hodd : Odd m) (hm : 3 ≤ m)
    (U : Submodule F (Matrix (Fin m) (Fin 3) F)) (hU : ∀ Y ∈ U, IsDegLeOne Y) :
    (∀ Y ∈ U, Y.rank ≤ 1) ∨ ∀ Y ∈ U, IsIsoCols Y := by
  by_cases hall : ∀ Y ∈ U, Y.rank ≤ 1
  · exact Or.inl hall
  · push Not at hall
    rcases hall with ⟨X₀, hX₀U, hX₀rank⟩
    have hX₀iso : IsIsoCols X₀ :=
      ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd hm X₀).mp (hU X₀ hX₀U)).resolve_left
        (not_le_of_gt hX₀rank)
    obtain ⟨i₁, i₂, j₁, j₂, hd₀⟩ : ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin 3),
        X₀ i₁ j₁ * X₀ i₂ j₂ - X₀ i₁ j₂ * X₀ i₂ j₁ ≠ 0 := by
      by_contra! h0
      exact not_le_of_gt hX₀rank ((rank_le_one_iff_det_two_submatrix_eq_zero X₀).mpr h0)
    refine Or.inr fun Y hYU ↦ ?_
    let p : Polynomial F :=
      (Polynomial.C (X₀ i₁ j₁) + Polynomial.X * Polynomial.C (Y i₁ j₁)) *
        (Polynomial.C (X₀ i₂ j₂) + Polynomial.X * Polynomial.C (Y i₂ j₂)) -
      (Polynomial.C (X₀ i₁ j₂) + Polynomial.X * Polynomial.C (Y i₁ j₂)) *
        (Polynomial.C (X₀ i₂ j₁) + Polynomial.X * Polynomial.C (Y i₂ j₁))
    have hp_ne : p ≠ 0 := fun h ↦ (by simpa [p] using hd₀ : p.eval 0 ≠ 0) (by simp [h])
    have hp_deg : p.natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C_add_X_mul_C_le _ _) (natDegree_C_add_X_mul_C_le _ _)))
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C_add_X_mul_C_le _ _) (natDegree_C_add_X_mul_C_le _ _))))
    have hXp_deg : (Polynomial.X * p).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
    obtain ⟨t₀, ht₀_eval⟩ : ∃ t₀ : F, (Polynomial.X * p).eval t₀ ≠ 0 := by
      by_contra! hall0
      exact mul_ne_zero Polynomial.X_ne_zero hp_ne
        (poly_eq_zero_of_natDegree_le_of_card_gt hF hXp_deg hall0)
    rw [Polynomial.eval_mul, Polynomial.eval_X] at ht₀_eval
    have ht₀ : t₀ ≠ 0 := left_ne_zero_of_mul ht₀_eval
    have ht₀_rank : ¬ (X₀ + t₀ • Y).rank ≤ 1 := fun hr ↦ right_ne_zero_of_mul ht₀_eval (by
      have h := (rank_le_one_iff_det_two_submatrix_eq_zero (X₀ + t₀ • Y)).mp hr i₁ i₂ j₁ j₂
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      linear_combination h)
    have ht₀_iso : IsIsoCols (X₀ + t₀ • Y) :=
      ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd hm _).mp
        (hU _ (U.add_mem hX₀U (U.smul_mem t₀ hYU)))).resolve_left ht₀_rank
    have hY_ker : ∀ j : Fin 3, cullisOneForm m F (Y.col j) = 0 := fun j ↦ by
      have h := ht₀_iso.1 j
      change cullisOneForm m F (X₀.col j + t₀ • Y.col j) = 0 at h
      rw [map_add, map_smul, hX₀iso.1 j, zero_add, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left ht₀
    have hall_iso : ∀ t : F, IsIsoCols (X₀ + t • Y) := fun t ↦
      ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd hm _).mp
        (hU _ (U.add_mem hX₀U (U.smul_mem t hYU)))).elim
        (fun hr ↦ isIsoCols_of_rank_le_one_of_oneForm_eq_zero hr fun j ↦ by
          change cullisOneForm m F (X₀.col j + t • Y.col j) = 0
          rw [map_add, map_smul, hX₀iso.1 j, hY_ker j, smul_zero, add_zero]) id
    refine ⟨hY_ker, fun a b ↦ ?_⟩
    let c₁ : F := cullisBilinForm m F (X₀.col a) (Y.col b) +
      cullisBilinForm m F (Y.col a) (X₀.col b)
    let c₂ : F := cullisBilinForm m F (Y.col a) (Y.col b)
    let r : Polynomial F := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2
    have hr_deg : r.natDegree ≤ 3 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega))
        ((Polynomial.natDegree_C_mul_X_pow_le c₂ 2).trans (by omega)))
    have hr_zero : r = 0 := poly_eq_zero_of_natDegree_le_of_card_gt hF hr_deg fun t ↦ by
      have h := (hall_iso t).2 a b
      change cullisBilinForm m F (X₀.col a + t • Y.col a) (X₀.col b + t • Y.col b) = 0 at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hX₀iso.2 a b, zero_add] at h
      simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, c₁, c₂]
      linear_combination h
    simpa [r, c₂, Polynomial.coeff_C_mul_X_pow] using congrArg (fun q : Polynomial F ↦ q.coeff 2)
      hr_zero

private def colsMemSubmodule {m k : ℕ} {F : Type*} [Field F]
    (I : Submodule F (Fin m → F)) : Submodule F (Matrix (Fin m) (Fin k) F) where
  carrier := {Y | ∀ j : Fin k, Y.col j ∈ I}
  add_mem' h1 h2 j := I.add_mem (h1 j) (h2 j)
  zero_mem' _ := I.zero_mem
  smul_mem' c {_} h j := I.smul_mem c (h j)

private lemma mem_colsMemSubmodule_iff {m k : ℕ} {F : Type*} [Field F]
    {I : Submodule F (Fin m → F)} {Y : Matrix (Fin m) (Fin k) F} :
    Y ∈ colsMemSubmodule (k := k) I ↔ ∀ j : Fin k, Y.col j ∈ I := Iff.rfl

private lemma finrank_colsMemSubmodule {m k : ℕ} {F : Type*} [Field F]
    (I : Submodule F (Fin m → F)) :
    Module.finrank F (colsMemSubmodule (k := k) I) = k * Module.finrank F I := by
  let e : (Fin k → I) ≃ₗ[F] colsMemSubmodule (k := k) I :=
    { toFun := fun f ↦
        ⟨Matrix.of fun i j ↦ (f j : Fin m → F) i, mem_colsMemSubmodule_iff.mpr fun j ↦ (f j).2⟩
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl
      invFun := fun Y j ↦ ⟨Y.1.col j, mem_colsMemSubmodule_iff.mp Y.2 j⟩
      left_inv := fun f ↦ by ext j i; rfl
      right_inv := fun Y ↦ by apply Subtype.ext; ext i j; rfl }
  rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma isIsoCols_iff_exists_submodule {m : ℕ} {F : Type*} [Field F]
    (hF : (3 : ENat) < ENat.card F) (hodd : Odd m) (hm : 5 ≤ m) (X : Matrix (Fin m) (Fin 3) F) :
    IsIsoCols X ↔ ∃ W : Submodule F (Matrix (Fin m) (Fin 3) F),
      X ∈ W ∧ Module.finrank F W = 3 * ((m - 1) / 2) ∧ ∀ Y ∈ W, IsDegLeOne Y := by
  constructor
  · intro hX
    obtain ⟨I, hI_ker, hI_iso, hI_dim, hX_mem⟩ :=
      exists_lagrangian_containing_cols hodd X hX.1 hX.2
    refine ⟨colsMemSubmodule I, mem_colsMemSubmodule_iff.mpr hX_mem,
      by rw [finrank_colsMemSubmodule, hI_dim], fun Y hY ↦ ?_⟩
    have hYI := mem_colsMemSubmodule_iff.mp hY
    exact (natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) Y).mpr
      (Or.inr ⟨fun j ↦ LinearMap.mem_ker.mp (hI_ker (hYI j)),
        fun j₁ j₂ ↦ hI_iso _ (hYI j₁) _ (hYI j₂)⟩)
  · rintro ⟨W, hXW, hWdim, hWdeg⟩
    rcases dichotomy_isDegLeOne_three hF hodd (by omega) W hWdeg with hrank | hiso
    · exfalso; rcases hodd with ⟨r, rfl⟩
      rcases le_colRankOneSubmodule_or_le_rowRankOneSubmodule (Or.inr (by decide)) W hrank with
          ⟨v, hv, hle⟩ | ⟨u, hu, hle⟩
      · have h := Submodule.finrank_mono hle; rw [hWdim, finrank_colRankOneSubmodule hv] at h; omega
      · have h := Submodule.finrank_mono hle; rw [hWdim, finrank_rowRankOneSubmodule hu] at h; omega
    · exact hiso X hXW

private lemma exists_mul_mul_of_cullisDet_map_eq_three {m : ℕ} {F : Type*} [Field F]
    (hF : (3 : ENat) < ENat.card F) (hm : 5 ≤ m) (hodd : Odd m)
    (Se : Matrix (Fin m) (Fin 3) F ≃ₗ[F] Matrix (Fin m) (Fin 3) F)
    (hSe : ∀ Y, cullisDet (Se Y) = cullisDet Y) :
    ∃ (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin 3) (Fin 3) F),
      IsUnit A ∧ IsUnit B ∧ ∀ Y, Se Y = A * Y * B := by
  have hSe_symm : ∀ Y, cullisDet (Se.symm Y) = cullisDet Y := fun Y ↦ by
    conv_rhs => rw [← Se.apply_symm_apply Y, hSe]
  have hiso_of : ∀ (L : Matrix (Fin m) (Fin 3) F ≃ₗ[F] Matrix (Fin m) (Fin 3) F),
      (∀ Y, cullisDet (L Y) = cullisDet Y) → ∀ X, IsIsoCols (L X) ↔ IsIsoCols X := by
    intro L hL X
    have hdegL := isDegLeOne_map_iff hF L hL
    have hdegL_symm := isDegLeOne_map_iff hF L.symm fun Y ↦ by
      conv_rhs => rw [← L.apply_symm_apply Y, hL]
    rw [isIsoCols_iff_exists_submodule hF hodd hm, isIsoCols_iff_exists_submodule hF hodd hm]
    exact ⟨fun ⟨W, hLX, hdim, hW⟩ ↦ ⟨W.map L.symm.toLinearMap, ⟨L X, hLX, L.symm_apply_apply X⟩,
        by rw [LinearEquiv.finrank_map_eq, hdim], fun _ ⟨Y, hY, hYe⟩ ↦
          hYe ▸ (hdegL_symm Y).mpr (hW Y hY)⟩,
      fun ⟨W, hX, hdim, hW⟩ ↦ ⟨W.map L.toLinearMap, ⟨X, hX, rfl⟩,
        by rw [LinearEquiv.finrank_map_eq, hdim], fun _ ⟨Y, hY, hYe⟩ ↦
          hYe ▸ (hdegL Y).mpr (hW Y hY)⟩⟩
  have hcol_of : ∀ (L : Matrix (Fin m) (Fin 3) F ≃ₗ[F] Matrix (Fin m) (Fin 3) F),
      (∀ Y, cullisDet (L Y) = cullisDet Y) → ∀ v : Fin 3 → F, v ≠ 0 →
        ∃ w : Fin 3 → F, w ≠ 0 ∧
          (colRankOneSubmodule m v).map L.toLinearMap = colRankOneSubmodule m w := by
    intro L hL v hv
    let U := (colRankOneSubmodule m v).map L.toLinearMap
    have hUdeg : ∀ Y ∈ U, IsDegLeOne Y := fun _ ⟨X, hX, hXe⟩ ↦ hXe ▸
      (isDegLeOne_map_iff hF L hL X).mpr
        ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) X).mpr
          (Or.inl (rank_le_one_of_mem_colRankOneSubmodule hX)))
    have hnot_iso : ¬ ∀ Y ∈ U, IsIsoCols Y := fun hall ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
      let X₀ := vecMulVec (cullisKernelVec m F) v
      have hX₀iso : IsIsoCols X₀ :=
        (hiso_of L hL X₀).mp (hall (L X₀) ⟨X₀, mem_colRankOneSubmodule_iff.mpr ⟨_, rfl⟩, rfl⟩)
      have h0 := hX₀iso.1 j₀
      rw [col_vecMulVec_eq_smul, map_smul, cullisOneForm_cullisKernelVec_of_odd hodd, smul_eq_mul,
        mul_one] at h0
      exact hj₀ h0
    have hUrank : ∀ Y ∈ U, Y.rank ≤ 1 :=
      (dichotomy_isDegLeOne_three hF hodd (by omega) U hUdeg).resolve_right hnot_iso
    have hdimU : Module.finrank F U = m := by
      rw [LinearEquiv.finrank_map_eq, finrank_colRankOneSubmodule hv]
    rcases le_colRankOneSubmodule_or_le_rowRankOneSubmodule (Or.inr (by decide)) U hUrank with
        ⟨w, hw, hle⟩ | ⟨u, hu, hle⟩
    · exact ⟨w, hw, Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdimU, finrank_colRankOneSubmodule hw])⟩
    · have hle_dim := Submodule.finrank_mono hle
      rw [hdimU, finrank_rowRankOneSubmodule hu] at hle_dim; omega
  let V := LinearMap.ker (cullisOneForm m F)
  have hV : V ≠ ⊤ := fun htop ↦ by
    have h0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : cullisKernelVec m F ∈ V)
    rw [cullisOneForm_cullisKernelVec_of_odd hodd] at h0; exact one_ne_zero h0
  have hrow : ∀ u : Fin m → F, u ∉ V →
      ∃ u' : Fin m → F, u' ≠ 0 ∧
        (rowRankOneSubmodule u 3).map Se.toLinearMap = rowRankOneSubmodule u' 3 := by
    intro u huV
    have hu_one : cullisOneForm m F u ≠ 0 := fun h0 ↦ huV (LinearMap.mem_ker.mpr h0)
    have hune : u ≠ 0 := fun h0 ↦ hu_one (by simp [h0])
    let W := (rowRankOneSubmodule u 3).map Se.toLinearMap
    have hWrank : ∀ Y ∈ W, Y.rank ≤ 1 := by
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨v, rfl⟩ := mem_rowRankOneSubmodule_iff.mp hX
      by_cases hv : v = 0
      · have hz : vecMulVec u (0 : Fin 3 → F) = 0 := by ext i j; simp [vecMulVec_apply]
        simp [hv, hz]
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
        have hnot_iso : ¬ IsIsoCols (vecMulVec u v) := fun hiso ↦ mul_ne_zero hj₀ hu_one <| by
          have h0 := hiso.1 j₀; rwa [col_vecMulVec_eq_smul, map_smul, smul_eq_mul] at h0
        have hdeg : IsDegLeOne (Se (vecMulVec u v)) :=
          (isDegLeOne_map_iff hF Se hSe _).mpr
            ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) _).mpr
              (Or.inl (rank_vecMulVec_le u v)))
        exact ((natDegree_cullisDet_three_add_X_smul_le_one_iff hodd (by omega) _).mp
          hdeg).resolve_right (mt (hiso_of Se hSe _).mp hnot_iso)
    have hdimW : Module.finrank F W = 3 := by
      rw [LinearEquiv.finrank_map_eq, finrank_rowRankOneSubmodule hune]
    rcases le_colRankOneSubmodule_or_le_rowRankOneSubmodule (Or.inr (by decide)) W hWrank with
        ⟨w, hw, hle⟩ | ⟨u', hu', hle⟩
    · exfalso
      obtain ⟨v', hv', hsymm⟩ := hcol_of Se.symm hSe_symm w hw
      have hsub : rowRankOneSubmodule u 3 ≤ colRankOneSubmodule m v' := fun X hX ↦
        hsymm ▸ ⟨Se X, hle ⟨X, hX, rfl⟩, Se.symm_apply_apply X⟩
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv'
      let j₁ : Fin 3 := if j₀ = 0 then 1 else 0
      have hj₁ : j₁ ≠ j₀ := by
        by_cases h0 : j₀ = 0
        · subst h0; decide
        · simpa [j₁, h0] using Ne.symm h0
      let y : Fin 3 → F := Pi.single j₁ 1
      have hy : y ≠ 0 := fun h ↦ (one_ne_zero (α := F)) (by simpa [y] using congrFun h j₁)
      obtain ⟨_, hvec⟩ := mem_colRankOneSubmodule_iff.mp
        (hsub (mem_rowRankOneSubmodule_iff.mpr ⟨y, rfl⟩))
      obtain ⟨_, _, -, hv_eq⟩ := (vecMulVec_eq_vecMulVec_iff hune hy).mp hvec
      exact hj₀ (by simpa [y, Pi.single_apply, hj₁.symm] using congrFun hv_eq j₀)
    · exact ⟨u', hu', Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdimW, finrank_rowRankOneSubmodule hu'])⟩
  exact exists_mul_mul_of_preserves_colRankOne_and_offSubspace_rowRankOne Se V hV (by decide)
    (hcol_of Se hSe) hrow (Or.inr (lt_trans (by norm_num : (2 : ENat) < 3) hF))

private lemma rank_ne_zero_of_ne_zero {m k : ℕ} {F : Type*} [Field F]
    {Y : Matrix (Fin m) (Fin k) F} (hY : Y ≠ 0) : Y.rank ≠ 0 := fun hr0 ↦
  hY <| Matrix.ext fun i j ↦ by
    have hmem : Y.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (Fin m → F)) :=
      Submodule.finrank_eq_zero.mp hr0 ▸ ⟨Pi.single j 1, rfl⟩
    simpa [mulVecLin_apply, mulVec, dotProduct, Pi.single_apply] using
      congrFun ((Submodule.mem_bot F).mp hmem) i

private lemma exists_mul_mul_of_cullisDet_map_eq_even {m k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hkm : k + 2 ≤ m) (heven : Even (m + k))
    (S : Matrix (Fin m) (Fin k) F →ₗ[F] Matrix (Fin m) (Fin k) F)
    (hS : ∀ Y, cullisDet (S Y) = cullisDet Y) :
    ∃ (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin k) (Fin k) F),
      IsUnit A ∧ IsUnit B ∧ ∀ Y, S Y = A * Y * B := by
  let Se : Matrix (Fin m) (Fin k) F ≃ₗ[F] Matrix (Fin m) (Fin k) F :=
    LinearEquiv.ofBijective S (bijective_of_cullisDet_map_eq_even heven (by omega) (by omega) S hS)
  have hSe : ∀ Y, cullisDet (Se Y) = cullisDet Y := hS
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have hodd_m : Odd m := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
    exact exists_mul_mul_of_cullisDet_map_eq_three hF (by omega) hodd_m Se hSe
  · have hrank_le : ∀ Y, (Se Y).rank ≤ 1 ↔ Y.rank ≤ 1 := fun Y ↦ by
      rw [← natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one heven hk4 (by omega),
        ← natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one heven hk4 (by omega)]
      exact isDegLeOne_map_iff hF Se hSe Y
    have hrank_eq : ∀ Y, (Se Y).rank = 1 ↔ Y.rank = 1 := fun Y ↦ by
      by_cases hY : Y = 0
      · simp [hY]
      · have hY0 : Y.rank ≠ 0 := rank_ne_zero_of_ne_zero hY
        have hSeY0 : (Se Y).rank ≠ 0 :=
          rank_ne_zero_of_ne_zero fun h0 ↦ hY (Se.injective (by simpa using h0))
        have hle := hrank_le Y
        omega
    exact exists_mul_mul_of_bijective_preserves_rank_one (by omega) (by omega) (by omega) Se
      hrank_eq

end EvenParityEngine

/-! ### 2. Odd-parity additive radical, quotient reduction, and orthogonal idempotent lift -/

section OddParityPreserver

/-- Over any field `F`, when `Odd (n + k)` and `2 ≤ k ≤ n`, the additive translation radical of
`Matrix.cullisDet` on `Matrix (Fin n) (Fin k) F` is precisely `Matrix.equalRowsSubmodule n k F`. -/
theorem forall_cullisDet_add_eq_iff_mem_equalRowsSubmodule {n k : ℕ} {F : Type*} [Field F]
    (hodd : Odd (n + k)) (hk : 2 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin n) (Fin k) F) :
    (∀ A : Matrix (Fin n) (Fin k) F, cullisDet (A + X) = cullisDet A) ↔
      X ∈ equalRowsSubmodule n k F := by
  refine ⟨fun hX ↦ ?_, fun hX A ↦
    cullisDet_add_of_mem_equalRowsSubmodule hodd (by omega) hkn A X hX⟩
  cases n with
  | zero => omega
  | succ m =>
    have heven : Even (m + k) := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have hkm : k ≤ m := by rcases hodd with ⟨r, hr⟩; omega
    rw [← ker_diffLastRow, LinearMap.mem_ker]
    exact eq_zero_of_forall_cullisDet_add_eq_of_even heven hk hkm fun Y ↦ by
      rw [← diffLastRow_padZeroLastRow (R := F) Y, ← map_add,
        ← cullisDet_eq_cullisDet_diffLastRow hodd (by omega) hkn, hX, cullisDet_padZeroLastRow,
        diffLastRow_padZeroLastRow]

private def quotRowMap {m k : ℕ} {F : Type*} [CommRing F]
    (T : Matrix (Fin (m + 1)) (Fin k) F →ₗ[F] Matrix (Fin (m + 1)) (Fin k) F) :
    Matrix (Fin m) (Fin k) F →ₗ[F] Matrix (Fin m) (Fin k) F :=
  (diffLastRow m k F).comp (T.comp (padZeroLastRow m k F))

private lemma cullisDet_quotRowMap {m k : ℕ} {F : Type*} [CommRing F]
    (hodd : Odd (m + 1 + k)) (hk : 1 ≤ k) (hkn : k ≤ m + 1)
    (T : Matrix (Fin (m + 1)) (Fin k) F →ₗ[F] Matrix (Fin (m + 1)) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) (Y : Matrix (Fin m) (Fin k) F) :
    cullisDet (quotRowMap T Y) = cullisDet Y := by
  change cullisDet (diffLastRow m k F (T (padZeroLastRow m k F Y))) = cullisDet Y
  rw [← cullisDet_eq_cullisDet_diffLastRow hodd hk hkn, hT, cullisDet_padZeroLastRow]

/-- Over any field `F`, when `Odd (n + k)` and `2 ≤ k ≤ n`, every `F`-linear map `T` on
`Matrix (Fin n) (Fin k) F` preserving `Matrix.cullisDet` maps `Matrix.equalRowsSubmodule n k F`
into itself. -/
theorem map_mem_equalRowsSubmodule_of_cullisDet_map_eq {n k : ℕ} {F : Type*} [Field F]
    (hodd : Odd (n + k)) (hk : 2 ≤ k) (hkn : k ≤ n)
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) {X : Matrix (Fin n) (Fin k) F}
    (hX : X ∈ equalRowsSubmodule n k F) : T X ∈ equalRowsSubmodule n k F := by
  cases n with
  | zero => omega
  | succ m =>
    have heven : Even (m + k) := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have hkm : k ≤ m := by rcases hodd with ⟨r, hr⟩; omega
    have hTbar := cullisDet_quotRowMap hodd (by omega) hkn T hT
    have hsurj := (bijective_of_cullisDet_map_eq_even heven hk hkm (quotRowMap T) hTbar).2
    rw [← ker_diffLastRow, LinearMap.mem_ker]
    exact eq_zero_of_forall_cullisDet_add_eq_of_even heven hk hkm fun Z ↦ by
      obtain ⟨Y, rfl⟩ := hsurj Z
      change cullisDet (diffLastRow m k F (T (padZeroLastRow m k F Y)) +
        diffLastRow m k F (T X)) = cullisDet (quotRowMap T Y)
      rw [← map_add, ← map_add, ← cullisDet_eq_cullisDet_diffLastRow hodd (by omega) hkn, hT,
        cullisDet_add_of_mem_equalRowsSubmodule hodd (by omega) hkn _ X hX,
        cullisDet_padZeroLastRow, hTbar]

private def diffMat (m : ℕ) (F : Type*) [CommRing F] : Matrix (Fin m) (Fin (m + 1)) F :=
  Matrix.of fun i r ↦ (if r = i.castSucc then 1 else 0) - (if r = Fin.last m then 1 else 0)

private def padMat (m : ℕ) (F : Type*) [CommRing F] : Matrix (Fin (m + 1)) (Fin m) F :=
  padZeroLastRow m m F 1

private def lastColConstMat (m : ℕ) (F : Type*) [CommRing F] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun _ r ↦ if r = Fin.last m then 1 else 0

private lemma diffMat_mul {m l : ℕ} {F : Type*} [CommRing F] (X : Matrix (Fin (m + 1)) (Fin l) F) :
    diffMat m F * X = diffLastRow m l F X := by
  ext i j
  simp only [diffMat, Matrix.mul_apply, of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diffLastRow_apply]

private lemma padMat_mul {m l : ℕ} {F : Type*} [CommRing F] (Y : Matrix (Fin m) (Fin l) F) :
    padMat m F * Y = padZeroLastRow m l F Y := by
  ext i j
  refine Fin.lastCases ?_ (fun s ↦ ?_) i
  · simp [padMat, Matrix.mul_apply]
  · simp [padMat, Matrix.mul_apply, Matrix.one_apply]

private lemma diffMat_mul_padMat (m : ℕ) (F : Type*) [CommRing F] :
    diffMat m F * padMat m F = 1 := by rw [diffMat_mul]; exact diffLastRow_padZeroLastRow 1

private lemma diffMat_mul_lastColConstMat (m : ℕ) (F : Type*) [CommRing F] :
    diffMat m F * lastColConstMat m F = 0 := by rw [diffMat_mul]; ext i r; simp [lastColConstMat]

private def liftMat {m : ℕ} {F : Type*} [CommRing F] (M : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  padMat m F * M * diffMat m F + lastColConstMat m F

private lemma liftMat_one (m : ℕ) (F : Type*) [CommRing F] :
    liftMat (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  simp only [liftMat, Matrix.mul_one]; ext i r; rw [Matrix.add_apply, padMat_mul]
  refine Fin.lastCases ?_ (fun s ↦ ?_) i
  · simp [lastColConstMat, Matrix.one_apply, eq_comm]
  · simp [diffMat, lastColConstMat, Matrix.one_apply, eq_comm]

private lemma liftMat_mul {m : ℕ} {F : Type*} [CommRing F] (M₁ M₂ : Matrix (Fin m) (Fin m) F) :
    liftMat (M₁ * M₂) = liftMat M₁ * liftMat M₂ := by
  have hRE : lastColConstMat m F * padMat m F = 0 := by
    ext i s; simp [lastColConstMat, padMat, Matrix.mul_apply]
  have hRR : lastColConstMat m F * lastColConstMat m F = lastColConstMat m F := by
    ext i r; simp [lastColConstMat, Matrix.mul_apply]
  dsimp only [liftMat]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h1 : padMat m F * M₁ * diffMat m F * (padMat m F * M₂ * diffMat m F) =
      padMat m F * (M₁ * M₂) * diffMat m F := by
    calc padMat m F * M₁ * diffMat m F * (padMat m F * M₂ * diffMat m F)
        = padMat m F * M₁ * (diffMat m F * padMat m F) * M₂ * diffMat m F := by
            simp only [Matrix.mul_assoc]
      _ = padMat m F * (M₁ * M₂) * diffMat m F := by
            rw [diffMat_mul_padMat, Matrix.mul_one, Matrix.mul_assoc (padMat m F)]
  have h2 : padMat m F * M₁ * diffMat m F * lastColConstMat m F = 0 := by
    rw [Matrix.mul_assoc, diffMat_mul_lastColConstMat, Matrix.mul_zero]
  have h3 : lastColConstMat m F * (padMat m F * M₂ * diffMat m F) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRE, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, h3, hRR, add_zero, zero_add]

private lemma isUnit_liftMat {m : ℕ} {F : Type*} [CommRing F] {M : Matrix (Fin m) (Fin m) F}
    (hM : IsUnit M) : IsUnit (liftMat M) := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨liftMat u.val, liftMat u.inv, by rw [← liftMat_mul, u.val_inv, liftMat_one],
    by rw [← liftMat_mul, u.inv_val, liftMat_one]⟩, rfl⟩

private lemma diffMat_mul_liftMat {m : ℕ} {F : Type*} [CommRing F] (M : Matrix (Fin m) (Fin m) F) :
    diffMat m F * liftMat M = M * diffMat m F := by
  dsimp only [liftMat]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diffMat_mul_padMat, Matrix.one_mul,
    diffMat_mul_lastColConstMat, add_zero]

/-- In odd parity `Odd (n + k)` with `3 ≤ k`, `k + 2 ≤ n`, and `(k : ENat) < ENat.card F`, every
`F`-linear map `T` on `Matrix (Fin n) (Fin k) F` preserving `Matrix.cullisDet` decomposes as
`T X = A * X * B + ω X` for invertible matrices `A`, `B` satisfying the signed maximal-minor
identity and a linear map `ω : Matrix (Fin n) (Fin k) F →ₗ[F] equalRowsSubmodule n k F`. -/
theorem exists_isUnit_mul_mul_add_equalRows_of_cullisDet_map_eq_odd {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (hodd : Odd (n + k))
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, cullisDet (T X) = cullisDet X) :
    ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F)
      (ω : Matrix (Fin n) (Fin k) F →ₗ[F] equalRowsSubmodule n k F),
      IsUnit A ∧ IsUnit B ∧
        (∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : F)) ∧
        ∀ X, T X = A * X * B + (ω X : Matrix (Fin n) (Fin k) F) := by
  cases n with
  | zero => omega
  | succ m =>
    have heven : Even (m + k) := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have hkm : k + 2 ≤ m := by rcases hodd with ⟨r, hr⟩; omega
    have hTbar := cullisDet_quotRowMap hodd (by omega) (by omega) T hT
    have hintertwine : ∀ X : Matrix (Fin (m + 1)) (Fin k) F,
        diffLastRow m k F (T X) = quotRowMap T (diffLastRow m k F X) := fun X ↦ by
      let Z := padZeroLastRow m k F (diffLastRow m k F X)
      have hXZ : X - Z ∈ equalRowsSubmodule (m + 1) k F := by
        rw [← ker_diffLastRow, LinearMap.mem_ker, map_sub, diffLastRow_padZeroLastRow, sub_self]
      have hTXZ : diffLastRow m k F (T (X - Z)) = 0 :=
        LinearMap.mem_ker.mp ((ker_diffLastRow m k F).symm ▸
          map_mem_equalRowsSubmodule_of_cullisDet_map_eq hodd (by omega) (by omega) T hT hXZ)
      rwa [map_sub, map_sub, sub_eq_zero] at hTXZ
    obtain ⟨Abar, B, hAbar, hB, hTbar_eq⟩ :=
      exists_mul_mul_of_cullisDet_map_eq_even hF hk hkm heven (quotRowMap T) hTbar
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) F := liftMat Abar
    have hdiff_AXB : ∀ X : Matrix (Fin (m + 1)) (Fin k) F,
        diffLastRow m k F (A * X * B) = quotRowMap T (diffLastRow m k F X) := fun X ↦ by
      rw [← diffMat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diffMat_mul_liftMat,
        Matrix.mul_assoc Abar, diffMat_mul, hTbar_eq]
    have hAXB_det : ∀ X : Matrix (Fin (m + 1)) (Fin k) F,
        cullisDet (A * X * B) = cullisDet X := fun X ↦ by
      rw [cullisDet_eq_cullisDet_diffLastRow hodd (by omega) (by omega) (A * X * B), hdiff_AXB,
        hTbar, ← cullisDet_eq_cullisDet_diffLastRow hodd (by omega) (by omega)]
    let mulLin : Matrix (Fin (m + 1)) (Fin k) F →ₗ[F] Matrix (Fin (m + 1)) (Fin k) F :=
      { toFun := fun X ↦ A * X * B
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    let ω : Matrix (Fin (m + 1)) (Fin k) F →ₗ[F] equalRowsSubmodule (m + 1) k F :=
      (T - mulLin).codRestrict (equalRowsSubmodule (m + 1) k F) fun X ↦ by
        rw [← ker_diffLastRow, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, hintertwine]
        change quotRowMap T (diffLastRow m k F X) - diffLastRow m k F (A * X * B) = 0
        rw [hdiff_AXB, sub_self]
    refine ⟨A, B, ω, isUnit_liftMat hAbar, hB, (cullisDet_mul_mul_eq_iff A B).mp hAXB_det,
      fun X ↦ ?_⟩
    change T X = A * X * B + (T X - A * X * B); abel

/-- **Classification of linear preservers of Cullis' determinant in odd parity.** Over any field
`F` with `(k : ENat) < ENat.card F`, when `3 ≤ k`, `k + 2 ≤ n`, and `Odd (n + k)`, an `F`-linear
map `T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F` preserves `Matrix.cullisDet` if
and only if there exist matrices `A : Matrix (Fin n) (Fin n) F` and `B : Matrix (Fin k) (Fin k) F`
with `cullisDet (A.submatrix id σ) * B.det = cullisSign σ` for all `σ : Fin k ↪o Fin n` and a
linear map `ω : Matrix (Fin n) (Fin k) F →ₗ[F] equalRowsSubmodule n k F` such that
`T X = A * X * B + ω X` for all `X`. -/
theorem cullisDet_linear_preserver_odd_iff {n k : ℕ} {F : Type*} [Field F]
    (hF : (k : ENat) < ENat.card F) (hk : 3 ≤ k) (hnk : k + 2 ≤ n) (hodd : Odd (n + k))
    (T : Matrix (Fin n) (Fin k) F →ₗ[F] Matrix (Fin n) (Fin k) F) :
    (∀ X, cullisDet (T X) = cullisDet X) ↔
      ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F)
        (ω : Matrix (Fin n) (Fin k) F →ₗ[F] equalRowsSubmodule n k F),
        (∀ σ : Fin k ↪o Fin n, cullisDet (A.submatrix id σ) * B.det = (cullisSign σ : F)) ∧
          ∀ X, T X = A * X * B + (ω X : Matrix (Fin n) (Fin k) F) :=
  ⟨fun hT ↦ let ⟨A, B, ω, _, _, hm, hX⟩ :=
      exists_isUnit_mul_mul_add_equalRows_of_cullisDet_map_eq_odd hF hk hnk hodd T hT
    ⟨A, B, ω, hm, hX⟩,
   fun ⟨A, B, ω, hm, hX⟩ X ↦ by
    rw [hX X, cullisDet_add_of_mem_equalRowsSubmodule hodd (by omega) (by omega) _ _ (ω X).2]
    exact (cullisDet_mul_mul_eq_iff A B).mpr hm X⟩

end OddParityPreserver

/-! ### 3. Concrete odd-parity non-bijective preserver witness -/

section ConcreteWitness

/-- Concrete witness on `Matrix (Fin 6) (Fin 3) ℚ` (`Odd (6 + 3)`, `3 ≤ 3`, `3 + 2 ≤ 6`,
`(3 : ENat) < ENat.card ℚ`): subtracting the first row from every row defines a `ℚ`-linear
`Matrix.cullisDet` preserver `T X = 1 * X * 1 + ω X` with nonzero `ω` that is neither injective nor
surjective. -/
theorem exists_nonbijective_cullisDet_preserver_fin_six_three :
    ∃ (T : Matrix (Fin 6) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 6) (Fin 3) ℚ)
      (ω : Matrix (Fin 6) (Fin 3) ℚ →ₗ[ℚ] equalRowsSubmodule 6 3 ℚ),
      (∀ X, cullisDet (T X) = cullisDet X) ∧ ω ≠ 0 ∧
      (∀ X, T X = (1 : Matrix (Fin 6) (Fin 6) ℚ) * X * (1 : Matrix (Fin 3) (Fin 3) ℚ) +
        (ω X : Matrix (Fin 6) (Fin 3) ℚ)) ∧
      ¬ Function.Injective T ∧ ¬ Function.Surjective T := by
  let ω : Matrix (Fin 6) (Fin 3) ℚ →ₗ[ℚ] equalRowsSubmodule 6 3 ℚ :=
    { toFun := fun X ↦ ⟨Matrix.of fun _ j ↦ -X 0 j, mem_equalRowsSubmodule_iff.mpr fun _ _ _ ↦ rfl⟩
      map_add' := fun X Y ↦ by
        apply Subtype.ext; ext i j; simp only [Submodule.coe_add, Matrix.add_apply, of_apply]; ring
      map_smul' := fun c X ↦ by apply Subtype.ext; ext i j; simp }
  let T : Matrix (Fin 6) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 6) (Fin 3) ℚ :=
    LinearMap.id + (equalRowsSubmodule 6 3 ℚ).subtype.comp ω
  have hF : (3 : ENat) < ENat.card ℚ := by
    rw [show (3 : ENat) = ((3 : ℕ) : ENat) from rfl, ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top 3
  have hminor : ∀ σ : Fin 3 ↪o Fin 6, cullisDet ((1 : Matrix (Fin 6) (Fin 6) ℚ).submatrix id σ) *
      (1 : Matrix (Fin 3) (Fin 3) ℚ).det = (cullisSign σ : ℚ) :=
    (cullisDet_mul_mul_eq_iff 1 1).mp fun X ↦ by simp
  have hdecomp : ∀ X, T X = (1 : Matrix (Fin 6) (Fin 6) ℚ) * X * (1 : Matrix (Fin 3) (Fin 3) ℚ) +
      (ω X : Matrix (Fin 6) (Fin 3) ℚ) := fun X ↦ by simp [T]
  let X₀ : Matrix (Fin 6) (Fin 3) ℚ := Matrix.of fun _ _ ↦ 1
  refine ⟨T, ω, (cullisDet_linear_preserver_odd_iff hF (le_refl 3) (by decide) ⟨4, rfl⟩ T).mpr
    ⟨1, 1, ω, hminor, hdecomp⟩, fun h0 ↦ ?_, hdecomp, fun hinj ↦ ?_, fun hsurj ↦ ?_⟩
  · have h := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h0 X₀)) 0) 0
    norm_num [ω, X₀] at h
  · have hX₀0 := congrFun (congrFun (hinj (by ext i j; simp [T, ω, X₀] : T X₀ = T 0)) 0) 0
    norm_num [X₀] at hX₀0
  · obtain ⟨Y, hY⟩ := hsurj X₀
    have h00 := congrFun (congrFun hY 0) 0; simp [T, ω, X₀] at h00

end ConcreteWitness

end Matrix
