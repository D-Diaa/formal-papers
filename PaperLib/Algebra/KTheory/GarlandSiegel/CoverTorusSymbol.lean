/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift

/-!
# Central Cover Steinberg Symbols and Diagonal Torus Multiplicativity

Builds on `PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift` to establish matrix base
formulas, Steinberg symbol laws, and diagonal torus group structure in `CentralCover (SL_N(R)) α`
for `5 ≤ N` with central fiber `ℝ`:

1. **Base Matrix Identities and Diagonal Conjugation (`weyl_base_ring`, `diag_base_ring`,
   `diag_weyl_ring` and field specializations `weyl_base`, `diag_base`, `diag_weyl`)**:
   computes explicit `Matrix.single` formulas for `(liftWeyl hN hij u).base` and
   `(liftDiag hN hij u).base`, and proves `h̃_{ik}(u) w̃_{ij}(v) h̃_{ik}(u)⁻¹ = w̃_{ij}(u * v)`
   together with `⁅h̃_{ik}(u), h̃_{ij}(v)⁆ = h̃_{ij}(u * v) h̃_{ij}(u)⁻¹ h̃_{ij}(v)⁻¹`.
2. **Bimultiplicativity and Steinberg Relation for `coverSym`**:
   defines `coverSym` over any commutative ring `R`, proves bimultiplicativity
   (`coverSym_left_ring`, `coverSym_right_ring`, and field versions `coverSym_left`,
   `coverSym_right`), and proves `coverSym_steinberg` (`coverSym a (1 - a) = 0` for `a ≠ 0, 1`)
   over any field `K` (`5 ≤ N`).
3. **Diagonal Torus Multiplicativity, Swap Inversion, and Commutativity (`coverSym = 0`)**:
   proves `weyl_flip_ring`, `weyl_flip`, `liftDiag_one_ring`, `liftDiag_one`, and—whenever
   `coverSym` vanishes identically over a field `K`—`liftDiag_mul`, `liftDiag_inv`,
   `liftDiag_swap`, `weyl_diag_same`, `liftDiag_split`, and `liftDiag_comm`.
4. **Ground Realization (`ground_torus_sym`)**:
   verifies `coverSym 1 1 = 0` and `coverSym 2 (1 - 2) = 0` for the trivial cocycle on `SL_5(ℚ)`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open scoped BigOperators commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol

universe u

/-! ### 1. Base Matrix Identities, Diagonal Conjugation, and `coverSym` -/

private theorem base_three_ne {N : ℕ} (hN : 5 ≤ N) :
    (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ ∧
      (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ :=
  ⟨fun h ↦ absurd (congrArg Fin.val h) (by norm_num),
   fun h ↦ absurd (congrArg Fin.val h) (by norm_num),
   fun h ↦ absurd (congrArg Fin.val h) (by norm_num)⟩

private theorem weyl_eq {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    liftWeyl hN (α := α) hij u =
      liftGen hN hij (u : R) * liftGen hN hij.symm (-((u⁻¹ : Rˣ) : R)) *
        liftGen hN hij (u : R) :=
  rfl

private theorem diag_eq {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    liftDiag hN (α := α) hij u = liftWeyl hN hij u * (liftWeyl hN hij 1)⁻¹ :=
  rfl

/-- Central Steinberg symbol fiber `(⁅h̃_{01}(u), h̃_{02}(w)⁆).fiber` in `ℝ` (`5 ≤ N`)
(`\label{def:gs-cts-sym}`). -/
@[expose]
def coverSym {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    (u w : Rˣ) : ℝ :=
  (⁅liftDiag hN (α := α)
      (show (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ from
        fun h ↦ absurd (congrArg Fin.val h) (by norm_num)) u,
    liftDiag hN (α := α)
      (show (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ from
        fun h ↦ absurd (congrArg Fin.val h) (by norm_num)) w⁆).fiber

private theorem single_neg_eq {N : ℕ} {K : Type u} [Field K] (i j : Fin N) (r : K) :
    Matrix.single i j (-r) = -Matrix.single i j r := by
  ext p q
  by_cases h : i = p ∧ j = q
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- Explicit matrix formula for `(liftWeyl hN hij u).base.1` over any field `K`
(`\label{prop:gs-cts-base}`). -/
theorem weyl_base {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    (liftWeyl hN (α := α) hij u).base.1 =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j (u : K) + Matrix.single j i (-((u⁻¹ : Kˣ) : K)) := by
  have hbase0 : (liftWeyl hN (α := α) hij u).base =
      slTransvec hij (u : K) * slTransvec hij.symm (-((u⁻¹ : Kˣ) : K)) *
        slTransvec hij (u : K) := by
    change (liftGen hN (α := α) hij (u : K)).base *
      (liftGen hN (α := α) hij.symm (-((u⁻¹ : Kˣ) : K))).base *
      (liftGen hN (α := α) hij (u : K)).base = _
    rw [liftGen_base, liftGen_base]
  have hbase : (liftWeyl hN (α := α) hij u).base.1 =
      (1 + Matrix.single i j (u : K)) *
        (1 + Matrix.single j i (-((u⁻¹ : Kˣ) : K))) *
        (1 + Matrix.single i j (u : K)) := by
    rw [hbase0, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      slTransvec_coe, slTransvec_coe]
    rfl
  have h12 :
      ((1 + Matrix.single i j (u : K)) *
          (1 + Matrix.single j i (-((u⁻¹ : Kˣ) : K))) : Matrix (Fin N) (Fin N) K) =
        1 - Matrix.single i i 1 + Matrix.single i j (u : K) +
          Matrix.single j i (-((u⁻¹ : Kˣ) : K)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      Units.val_inv_eq_inv_val, mul_neg, mul_inv_cancel₀ u.ne_zero, single_neg_eq]
    abel
  rw [hbase, h12]
  simp only [add_mul, sub_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Units.val_inv_eq_inv_val, neg_mul,
    inv_mul_cancel₀ u.ne_zero, single_neg_eq]
  abel

/-- Explicit diagonal matrix formula for `(liftDiag hN hij u).base.1` over any field `K`
(`\label{prop:gs-cts-base}`). -/
theorem diag_base {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    (liftDiag hN (α := α) hij u).base.1 =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i i (u : K) + Matrix.single j j ((u⁻¹ : Kˣ) : K) := by
  have hbase : (liftDiag hN (α := α) hij u).base.1 =
      (liftWeyl hN (α := α) hij u).base.1 * (liftWeyl hN (α := α) hij (-1)).base.1 := by
    change (liftWeyl hN (α := α) hij u * (liftWeyl hN (α := α) hij 1)⁻¹).base.1 = _
    rw [weyl_inv hN hij 1]
    rfl
  rw [hbase, weyl_base hN hij u, weyl_base hN hij (-1)]
  have hm1 : ((-1 : Kˣ) : K) = -1 := rfl
  have hm1i : (-(((-1 : Kˣ)⁻¹ : Kˣ) : K)) = 1 := by simp
  rw [hm1, hm1i]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    single_neg_eq, mul_neg, neg_mul]
  abel_nf

private theorem diag_base_mul {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u v : Kˣ) :
    (liftDiag hN (α := α) hij (u * v)).base =
      (liftDiag hN (α := α) hij u).base * (liftDiag hN (α := α) hij v).base := by
  apply Subtype.ext
  change (liftDiag hN (α := α) hij (u * v)).base.1 =
    (liftDiag hN (α := α) hij u).base.1 * (liftDiag hN (α := α) hij v).base.1
  rw [diag_base hN hij (u * v), diag_base hN hij u, diag_base hN hij v, mul_inv_rev,
    Units.val_mul, Units.val_mul]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    mul_comm ((v⁻¹ : Kˣ) : K) ((u⁻¹ : Kˣ) : K)]
  abel_nf

/-- Diagonal conjugation `h̃_{ik}(u) w̃_{ij}(v) h̃_{ik}(u)⁻¹ = w̃_{ij}(u * v)` over any field `K`
for distinct `i, k, j` in `Fin N` (`\label{prop:gs-cts-base}`). -/
theorem diag_weyl {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i k j : Fin N} (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) (u v : Kˣ) :
    liftDiag hN (α := α) hik u * liftWeyl hN hij v * (liftDiag hN hik u)⁻¹ =
      liftWeyl hN hij (u * v) := by
  let h := liftDiag hN (α := α) hik u
  have hg_ij : h * liftGen hN hij (v : K) * h⁻¹ = liftGen hN hij ((u * v : Kˣ) : K) := by
    have hexp : h * liftGen hN hij (v : K) * h⁻¹ =
        liftWeyl hN hik u *
          (liftWeyl hN hik (-1) * liftGen hN hij (v : K) * (liftWeyl hN hik (-1))⁻¹) *
          (liftWeyl hN hik u)⁻¹ := by
      dsimp [h]
      rw [diag_eq, weyl_inv hN hik 1]
      group
    rw [hexp, weyl_left hN hik hkj hij (-1) (v : K)]
    have hm : -(((-1 : Kˣ)⁻¹ : Kˣ) : K) * (v : K) = (v : K) := by simp
    rw [hm, weyl_right hN hik hkj hij u (v : K), Units.val_mul]
  have hg_ji : h * liftGen hN hij.symm (-((v⁻¹ : Kˣ) : K)) * h⁻¹ =
      liftGen hN hij.symm (-(((u * v)⁻¹ : Kˣ) : K)) := by
    have hexp : h * liftGen hN hij.symm (-((v⁻¹ : Kˣ) : K)) * h⁻¹ =
        liftWeyl hN hik u *
          (liftWeyl hN hik (-1) * liftGen hN hij.symm (-((v⁻¹ : Kˣ) : K)) *
            (liftWeyl hN hik (-1))⁻¹) *
          (liftWeyl hN hik u)⁻¹ := by
      dsimp [h]
      rw [diag_eq, weyl_inv hN hik 1]
      group
    rw [hexp, weyl_in hN hik hkj.symm hij.symm (-1) (-((v⁻¹ : Kˣ) : K))]
    have hm : -(-((v⁻¹ : Kˣ) : K)) * ((-1 : Kˣ) : K) = -((v⁻¹ : Kˣ) : K) := by simp
    rw [hm, weyl_out hN hik hkj.symm hij.symm u (-((v⁻¹ : Kˣ) : K))]
    congr 1
    rw [mul_inv_rev, Units.val_mul]
    ring
  calc h * liftWeyl hN hij v * h⁻¹
      = (h * liftGen hN hij (v : K) * h⁻¹) *
          (h * liftGen hN hij.symm (-((v⁻¹ : Kˣ) : K)) * h⁻¹) *
          (h * liftGen hN hij (v : K) * h⁻¹) := by
          rw [weyl_eq]
          group
    _ = liftWeyl hN hij (u * v) := by
          rw [hg_ij, hg_ji, weyl_eq]

/-- Commutator identity `⁅h̃_{ik}(u), h̃_{ij}(v)⁆ = h̃_{ij}(u * v) h̃_{ij}(u)⁻¹ h̃_{ij}(v)⁻¹`
(`\label{prop:gs-cts-sym}`). -/
theorem comm_diag_eq {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i k j : Fin N} (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) (u v : Kˣ) :
    ⁅liftDiag hN (α := α) hik u, liftDiag hN (α := α) hij v⁆ =
      liftDiag hN (α := α) hij (u * v) * (liftDiag hN (α := α) hij u)⁻¹ *
        (liftDiag hN (α := α) hij v)⁻¹ := by
  let h1 := liftDiag hN (α := α) hik u
  have hconj : h1 * liftDiag hN hij v * h1⁻¹ =
      liftDiag hN hij (u * v) * (liftDiag hN hij u)⁻¹ := by
    calc h1 * (liftWeyl hN hij v * (liftWeyl hN hij 1)⁻¹) * h1⁻¹
        = (h1 * liftWeyl hN hij v * h1⁻¹) * (h1 * liftWeyl hN hij (-1) * h1⁻¹) := by
            rw [weyl_inv hN hij 1]
            group
      _ = liftWeyl hN hij (u * v) * liftWeyl hN hij (-u) := by
            rw [diag_weyl hN hik hij hkj u v, diag_weyl hN hik hij hkj u (-1)]
            have hu : u * (-1 : Kˣ) = -u := Units.ext (by simp)
            rw [hu]
      _ = liftDiag hN hij (u * v) * (liftDiag hN hij u)⁻¹ := by
            rw [diag_eq, diag_eq, ← weyl_inv hN hij u]
            group
  change h1 * liftDiag hN (α := α) hij v * h1⁻¹ * (liftDiag hN (α := α) hij v)⁻¹ = _
  rw [hconj]

private theorem comm_diag_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (u v : Kˣ) :
    (⁅liftDiag hN (α := α) hij u, liftDiag hN (α := α) hkl v⁆).base = 1 := by
  change coverBase (α := α) ⁅liftDiag hN (α := α) hij u, liftDiag hN (α := α) hkl v⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, commute_iff_eq]
  apply Subtype.ext
  change (liftDiag hN (α := α) hij u).base.1 * (liftDiag hN (α := α) hkl v).base.1 =
    (liftDiag hN (α := α) hkl v).base.1 * (liftDiag hN (α := α) hij u).base.1
  let dFun1 : Fin N → K := fun m ↦
    if m = i then (u : K) else if m = j then ((u⁻¹ : Kˣ) : K) else 1
  let dFun2 : Fin N → K := fun m ↦
    if m = k then (v : K) else if m = l then ((v⁻¹ : Kˣ) : K) else 1
  have hd1 : (liftDiag hN (α := α) hij u).base.1 = Matrix.diagonal dFun1 := by
    ext p q
    rw [diag_base hN hij u]
    by_cases hpq : p = q
    · subst hpq
      by_cases hpi : p = i
      · subst hpi
        simp [dFun1, hij.symm]
      · by_cases hpj : p = j
        · subst hpj
          simp [dFun1, hpi, hij]
        · simp [dFun1, hpi, hpj, Ne.symm hpi, Ne.symm hpj]
    · have hi : ¬(i = p ∧ i = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
      have hj : ¬(j = p ∧ j = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
      simp [dFun1, hpq, hi, hj]
  have hd2 : (liftDiag hN (α := α) hkl v).base.1 = Matrix.diagonal dFun2 := by
    ext p q
    rw [diag_base hN hkl v]
    by_cases hpq : p = q
    · subst hpq
      by_cases hpk : p = k
      · subst hpk
        simp [dFun2, hkl.symm]
      · by_cases hpl : p = l
        · subst hpl
          simp [dFun2, hpk, hkl]
        · simp [dFun2, hpk, hpl, Ne.symm hpk, Ne.symm hpl]
    · have hk : ¬(k = p ∧ k = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
      have hl : ¬(l = p ∧ l = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
      simp [dFun2, hpq, hk, hl]
  rw [hd1, hd2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext m
  exact mul_comm _ _

/-! ### 2. Bimultiplicativity and Steinberg Relation for `coverSym` -/

/-- Left multiplicativity `coverSym (u * v) w = coverSym u w + coverSym v w` over any field `K`
(`\label{prop:gs-cts-sym}`). -/
theorem coverSym_left {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [hα : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (u v w : Kˣ) :
    coverSym hN (α := α) (u * v) w =
      coverSym hN (α := α) u w + coverSym hN (α := α) v w := by
  have h01 := (base_three_ne hN).1
  have h02 := (base_three_ne hN).2.1
  let du := liftDiag hN (α := α) h01 u
  let dv := liftDiag hN (α := α) h01 v
  let duv := liftDiag hN (α := α) h01 (u * v)
  let dw := liftDiag hN (α := α) h02 w
  have hc_v : (⁅dv, dw⁆).base = 1 := comm_diag_one hN h01 h02 v w
  have hc_u : (⁅du, dw⁆).base = 1 := comm_diag_one hN h01 h02 u w
  have hduv_base : duv.base = (du * dv).base := diag_base_mul hN h01 u v
  have hstep1 : ⁅duv, dw⁆ = ⁅du * dv, dw⁆ := by
    rw [comm_eq_lift, hduv_base, ← comm_eq_lift]
  have hstep2 : ⁅du * dv, dw⁆ = ⁅du, dw⁆ * ⁅dv, dw⁆ := by
    have hcent_u : Commute ⁅dv, dw⁆ du := comm_base_one hc_v du
    have hcent_c : Commute ⁅dv, dw⁆ ⁅du, dw⁆ := comm_base_one hc_v ⁅du, dw⁆
    calc ⁅du * dv, dw⁆
        = du * (⁅dv, dw⁆ * (dw * du⁻¹ * dw⁻¹)) := by
            rw [commutatorElement_def, commutatorElement_def]
            group
      _ = (du * ⁅dv, dw⁆) * (dw * du⁻¹ * dw⁻¹) := by group
      _ = ⁅dv, dw⁆ * ⁅du, dw⁆ := by
            rw [hcent_u.symm.eq, commutatorElement_def]
            group
      _ = ⁅du, dw⁆ * ⁅dv, dw⁆ := hcent_c.eq
  have heq : ⁅duv, dw⁆ = ⁅du, dw⁆ * ⁅dv, dw⁆ := hstep1.trans hstep2
  change (⁅duv, dw⁆).fiber = (⁅du, dw⁆).fiber + (⁅dv, dw⁆).fiber
  rw [heq]
  change (⁅du, dw⁆).fiber + (⁅dv, dw⁆).fiber + α ((⁅du, dw⁆).base, (⁅dv, dw⁆).base) = _
  rw [hc_u, hc_v, hα.out.2, add_zero]

/-- Right multiplicativity `coverSym u (v * w) = coverSym u v + coverSym u w` over any field `K`
(`\label{prop:gs-cts-sym}`). -/
theorem coverSym_right {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [hα : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (u v w : Kˣ) :
    coverSym hN (α := α) u (v * w) =
      coverSym hN (α := α) u v + coverSym hN (α := α) u w := by
  have h01 := (base_three_ne hN).1
  have h02 := (base_three_ne hN).2.1
  let du := liftDiag hN (α := α) h01 u
  let dv := liftDiag hN (α := α) h02 v
  let dw := liftDiag hN (α := α) h02 w
  let dvw := liftDiag hN (α := α) h02 (v * w)
  have hc_v : (⁅du, dv⁆).base = 1 := comm_diag_one hN h01 h02 u v
  have hc_w : (⁅du, dw⁆).base = 1 := comm_diag_one hN h01 h02 u w
  have hdvw_base : dvw.base = (dv * dw).base := diag_base_mul hN h02 v w
  have hstep1 : ⁅du, dvw⁆ = ⁅du, dv * dw⁆ := by
    rw [comm_eq_lift, hdvw_base, ← comm_eq_lift]
  have hstep2 : ⁅du, dv * dw⁆ = ⁅du, dv⁆ * ⁅du, dw⁆ := by
    have hcent : Commute ⁅du, dw⁆ dv := comm_base_one hc_w dv
    calc ⁅du, dv * dw⁆
        = ⁅du, dv⁆ * (dv * ⁅du, dw⁆ * dv⁻¹) := by
            rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
            group
      _ = ⁅du, dv⁆ * ⁅du, dw⁆ := by
            rw [hcent.symm.eq]
            group
  have heq : ⁅du, dvw⁆ = ⁅du, dv⁆ * ⁅du, dw⁆ := hstep1.trans hstep2
  change (⁅du, dvw⁆).fiber = (⁅du, dv⁆).fiber + (⁅du, dw⁆).fiber
  rw [heq]
  change (⁅du, dv⁆).fiber + (⁅du, dw⁆).fiber + α ((⁅du, dv⁆).base, (⁅du, dw⁆).base) = _
  rw [hc_v, hc_w, hα.out.2, add_zero]

private theorem diag_sum_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {u v : Kˣ} (huv : (u : K) + (v : K) = 1) :
    let i0 : Fin N := ⟨0, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    have h02 : i0 ≠ i2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
    liftDiag hN (α := α) h02 (u * v) =
      liftDiag hN (α := α) h02 u * liftDiag hN (α := α) h02 v := by
  intro i0 i2 h02
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have h12 : i1 ≠ i2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let x := fun r : K ↦ liftGen hN (α := α) h02 r
  let y := fun r : K ↦ liftGen hN (α := α) h02.symm r
  let w := fun t : Kˣ ↦ liftWeyl hN (α := α) h02 t
  have hx_mul : ∀ r s : K, x r * x s = x (r + s) := fun r s ↦ liftGen_add hN h02 r s
  have hy_mul : ∀ r s : K, y r * y s = y (r + s) := fun r s ↦ liftGen_add hN h02.symm r s
  have hx_zero : x 0 = 1 := liftGen_zero hN h02
  have hw_one : x 1 = w 1 * x (-1) * y 1 := by
    have hm1 : (-(((1 : Kˣ)⁻¹ : Kˣ) : K)) = -1 := by simp
    have hx1 : x 1 * x (-1) = 1 := by rw [hx_mul, add_neg_cancel, hx_zero]
    have hy1 : y (-1) * y 1 = 1 := by
      rw [hy_mul, neg_add_cancel]
      exact liftGen_zero hN h02.symm
    have hw1_expand : w 1 = x 1 * y (-1) * x 1 := by
      dsimp [w, x, y]
      rw [weyl_eq, Units.val_one, hm1]
    calc x 1
        = x 1 * (y (-1) * y 1) := by rw [hy1, mul_one]
      _ = x 1 * y (-1) * (x 1 * x (-1)) * y 1 := by rw [hx1, mul_one, mul_assoc]
      _ = w 1 * x (-1) * y 1 := by
          rw [hw1_expand]
          group
  have halg_a : (1 : K) + (-((v⁻¹ : Kˣ) : K)) = -((u : K) * ((v⁻¹ : Kˣ) : K)) :=
    mul_right_cancel₀ v.ne_zero <| by
      rw [add_mul, one_mul, Units.val_inv_eq_inv_val, neg_mul, neg_mul, mul_assoc,
        inv_mul_cancel₀ v.ne_zero, mul_one]
      linear_combination huv
  have halg_b : -((u⁻¹ : Kˣ) : K) + ((u⁻¹ : Kˣ) : K) * (v : K) = (-1 : K) :=
    mul_left_cancel₀ u.ne_zero <| by
      rw [mul_add, Units.val_inv_eq_inv_val, mul_neg, ← mul_assoc, mul_inv_cancel₀ u.ne_zero,
        one_mul, mul_neg_one]
      linear_combination huv
  have halg_c : ((u⁻¹ : Kˣ) : K) * (v : K) + (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2) = (v : K) :=
    mul_left_cancel₀ u.ne_zero <| by
      rw [mul_add, Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ u.ne_zero, one_mul,
        neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ u.ne_zero, one_mul]
      linear_combination -(v : K) * huv
  have hyv : y 1 * y (-((v⁻¹ : Kˣ) : K)) = y (-(((u⁻¹ * v)⁻¹ : Kˣ) : K)) := by
    rw [hy_mul, halg_a]
    congr 1
    rw [mul_inv_rev, inv_inv]
    simp [mul_comm]
  have hstep : x (u : K) * w v =
      w 1 * x (-((u⁻¹ : Kˣ) : K)) * w (u⁻¹ * v) * x (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2) := by
    calc x (u : K) * w v
        = (x (u : K) * x (v : K)) * y (-((v⁻¹ : Kˣ) : K)) * x (v : K) := by
            dsimp [w, x, y]
            rw [weyl_eq]
            group
      _ = w 1 * x (-1) * (y 1 * y (-((v⁻¹ : Kˣ) : K))) * x (v : K) := by
            rw [hx_mul, huv, hw_one]
            group
      _ = w 1 * (x (-((u⁻¹ : Kˣ) : K)) * x (((u⁻¹ : Kˣ) : K) * (v : K))) *
            y (-(((u⁻¹ * v)⁻¹ : Kˣ) : K)) *
            (x (((u⁻¹ : Kˣ) : K) * (v : K)) * x (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2)) := by
            rw [hx_mul (-((u⁻¹ : Kˣ) : K)), halg_b, hyv,
              hx_mul (((u⁻¹ : Kˣ) : K) * (v : K)), halg_c]
      _ = w 1 * x (-((u⁻¹ : Kˣ) : K)) * w (u⁻¹ * v) * x (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2) := by
            dsimp only [w, x, y]
            rw [weyl_eq hN h02 (u⁻¹ * v), Units.val_mul]
            group
  have hw_conj : w (u⁻¹ * v) * x (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2) = y (u : K) * w (u⁻¹ * v) :=
    eq_mul_of_mul_inv_eq <| by
      dsimp [w, x, y]
      rw [weyl_same hN h02]
      congr 1
      have hinv : (((u⁻¹ * v)⁻¹ : Kˣ) : K) = (u : K) * (v : K)⁻¹ := by
        rw [mul_inv_rev, inv_inv]
        simp [Units.val_inv_eq_inv_val, mul_comm]
      rw [hinv, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero, v.ne_zero]
  have hw_left : x (-((u⁻¹ : Kˣ) : K)) * y (u : K) = w (-u⁻¹) * x ((u⁻¹ : Kˣ) : K) := by
    have hx_canc : x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [hx_mul, neg_add_cancel, hx_zero]
    have hw_neg : w (-u⁻¹) = x (-((u⁻¹ : Kˣ) : K)) * y (u : K) * x (-((u⁻¹ : Kˣ) : K)) := by
      dsimp only [w, x, y]
      rw [weyl_eq]
      have hneg_inv : (-(((-u⁻¹)⁻¹ : Kˣ) : K)) = (u : K) := by
        have heq : ((-u⁻¹)⁻¹ : Kˣ) = -u := Units.ext (by simp)
        rw [heq, Units.val_neg, neg_neg]
      rw [hneg_inv, Units.val_neg]
    calc x (-((u⁻¹ : Kˣ) : K)) * y (u : K)
        = x (-((u⁻¹ : Kˣ) : K)) * y (u : K) *
            (x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K)) := by rw [hx_canc, mul_one]
      _ = w (-u⁻¹) * x ((u⁻¹ : Kˣ) : K) := by
            rw [hw_neg]
            group
  have hx_push : x (-(u : K)) * w 1 = w 1 * y (u : K) :=
    (eq_mul_of_mul_inv_eq <| by
      dsimp [w, x, y]
      rw [weyl_opp hN h02]
      simp).symm
  have hy_push : y (u : K) * w (-u⁻¹) = w (-u⁻¹) * x (-((u⁻¹ : Kˣ) : K)) :=
    (eq_mul_of_mul_inv_eq <| by
      dsimp [w, x, y]
      rw [weyl_same hN h02]
      congr 1
      have hneg_inv : (((-u⁻¹)⁻¹ : Kˣ) : K) = -(u : K) := by
        have heq : ((-u⁻¹)⁻¹ : Kˣ) = -u := Units.ext (by simp)
        rw [heq, Units.val_neg]
      rw [hneg_inv, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]).symm
  have hw_eq : w v = w 1 * w (-u⁻¹) * w (u⁻¹ * v) := by
    have hx_inv : x (-(u : K)) * x (u : K) = 1 := by rw [hx_mul, neg_add_cancel, hx_zero]
    have hxu_inv : x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [hx_mul, neg_add_cancel, hx_zero]
    calc w v
        = x (-(u : K)) * (x (u : K) * w v) := by rw [← mul_assoc, hx_inv, one_mul]
      _ = x (-(u : K)) *
            (w 1 * x (-((u⁻¹ : Kˣ) : K)) *
              (w (u⁻¹ * v) * x (-((u⁻¹ : Kˣ) : K) * (v : K) ^ 2))) := by
            rw [hstep]
            group
      _ = (x (-(u : K)) * w 1) * w (-u⁻¹) * x ((u⁻¹ : Kˣ) : K) * w (u⁻¹ * v) := by
            rw [hw_conj]
            have hassoc : w 1 * x (-((u⁻¹ : Kˣ) : K)) * (y (u : K) * w (u⁻¹ * v)) =
                w 1 * (x (-((u⁻¹ : Kˣ) : K)) * y (u : K)) * w (u⁻¹ * v) := by group
            rw [hassoc, hw_left]
            group
      _ = w 1 * w (-u⁻¹) * (x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K)) * w (u⁻¹ * v) := by
            rw [hx_push]
            have hassoc : w 1 * y (u : K) * w (-u⁻¹) = w 1 * (y (u : K) * w (-u⁻¹)) := by group
            rw [hassoc, hy_push]
            group
      _ = w 1 * w (-u⁻¹) * w (u⁻¹ * v) := by rw [hxu_inv, mul_one]
  let d1 := liftDiag hN (α := α) h01 u
  have hconj := congrArg (fun g ↦ d1 * g * d1⁻¹) hw_eq
  have hconj_rhs : d1 * (w 1 * w (-u⁻¹) * w (u⁻¹ * v)) * d1⁻¹ = w u * w (-1) * w v := by
    calc d1 * (w 1 * w (-u⁻¹) * w (u⁻¹ * v)) * d1⁻¹
        = (d1 * w 1 * d1⁻¹) * (d1 * w (-u⁻¹) * d1⁻¹) * (d1 * w (u⁻¹ * v) * d1⁻¹) := by group
      _ = w (u * 1) * w (u * (-u⁻¹)) * w (u * (u⁻¹ * v)) := by
            dsimp [w]
            rw [diag_weyl hN h01 h02 h12, diag_weyl hN h01 h02 h12, diag_weyl hN h01 h02 h12]
      _ = w u * w (-1) * w v := by
            have hu1 : u * (-u⁻¹) = (-1 : Kˣ) := Units.ext (by simp)
            have hu2 : u * (u⁻¹ * v) = v := by group
            rw [mul_one, hu1, hu2]
  rw [diag_weyl hN h01 h02 h12 u v, hconj_rhs] at hconj
  dsimp [w] at hconj
  rw [diag_eq, diag_eq, diag_eq, weyl_inv hN h02 1, hconj]
  group

/-- Steinberg symbol law `coverSym a (1 - a) = 0` for `a : Kˣ` with `1 - a ≠ 0`
(`\label{prop:gs-cts-sym}`). -/
theorem coverSym_steinberg {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (a : Kˣ) (ha : (1 : K) - (a : K) ≠ 0) :
    coverSym hN (α := α) a (Units.mk0 ((1 : K) - (a : K)) ha) = 0 := by
  let b : Kˣ := Units.mk0 ((1 : K) - (a : K)) ha
  have hab : (a : K) + (b : K) = 1 := by simp [b]
  rcases base_three_ne hN with ⟨h01, h02, h12⟩
  have hd_ba : liftDiag hN (α := α) h02 (a * b) =
      liftDiag hN h02 b * liftDiag hN h02 a := by
    rw [mul_comm a b]
    exact diag_sum_one hN (by rw [add_comm]; exact hab)
  have hcomm_one :
      ⁅liftDiag hN (α := α) h01 a, liftDiag hN (α := α) h02 b⁆ =
        (1 : CentralCover _ α) := by
    rw [comm_diag_eq hN h01 h02 h12 a b, hd_ba]
    group
  change (⁅liftDiag hN (α := α) h01 a, liftDiag hN (α := α) h02 b⁆).fiber = 0
  rw [hcomm_one]
  rfl

/-! ### 3. Diagonal Torus Multiplicativity, Inversion, and Commutation under `coverSym = 0` -/

/-- Weyl flip identity `liftWeyl hij (u⁻¹) = liftWeyl hij.symm (-u)` over any field `K`
(`\label{prop:gs-cts-torus}`). -/
theorem weyl_flip {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftWeyl hN (α := α) hij u⁻¹ = liftWeyl hN (α := α) hij.symm (-u) := by
  let x := fun r : K ↦ liftGen hN (α := α) hij r
  let y := fun r : K ↦ liftGen hN (α := α) hij.symm r
  have hopp := weyl_opp (α := α) hN hij u⁻¹ (u : K)
  have hval : -((u⁻¹ : Kˣ) : K) ^ 2 * (u : K) = -((u⁻¹ : Kˣ) : K) := by
    rw [Units.val_inv_eq_inv_val]
    field_simp [u.ne_zero]
  rw [hval] at hopp
  have hmul : liftWeyl hN (α := α) hij u⁻¹ * y (u : K) =
      x (-((u⁻¹ : Kˣ) : K)) * liftWeyl hN hij u⁻¹ :=
    eq_mul_of_mul_inv_eq hopp
  have hux : x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K) = 1 := by
    dsimp [x]
    rw [liftGen_add, neg_add_cancel, liftGen_zero]
  have hy_canc : y (u : K) * y (-(u : K)) = 1 := by
    dsimp [y]
    rw [liftGen_add, add_neg_cancel, liftGen_zero]
  have hrhs_expand : liftWeyl hN (α := α) hij.symm (-u) =
      y (-(u : K)) * x ((u⁻¹ : Kˣ) : K) * y (-(u : K)) := by
    dsimp [x, y]
    rw [weyl_eq]
    have hneg : (-(((-u)⁻¹ : Kˣ) : K)) = ((u⁻¹ : Kˣ) : K) := by
      have heq : ((-u)⁻¹ : Kˣ) = -(u⁻¹) := Units.ext (by simp)
      rw [heq, Units.val_neg, neg_neg]
    rw [hneg, Units.val_neg]
  rw [hrhs_expand]
  calc liftWeyl hN (α := α) hij u⁻¹
      = (liftWeyl hN (α := α) hij u⁻¹ * y (u : K)) * y (-(u : K)) := by
          rw [mul_assoc, hy_canc, mul_one]
    _ = (x (-((u⁻¹ : Kˣ) : K)) * (x ((u⁻¹ : Kˣ) : K) * y (-(u : K)) * x ((u⁻¹ : Kˣ) : K))) *
          y (-(u : K)) := by
          rw [hmul, weyl_eq]
          dsimp [x, y]
          rw [inv_inv]
    _ = (x (-((u⁻¹ : Kˣ) : K)) * x ((u⁻¹ : Kˣ) : K)) * y (-(u : K)) * x ((u⁻¹ : Kˣ) : K) *
          y (-(u : K)) := by group
    _ = y (-(u : K)) * x ((u⁻¹ : Kˣ) : K) * y (-(u : K)) := by rw [hux, one_mul]

private theorem weyl_shift_right {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Kˣ) :
    liftWeyl hN (α := α) hbc (-1) * liftWeyl hN hab t * (liftWeyl hN hbc (-1))⁻¹ =
      liftWeyl hN hac t := by
  let w := liftWeyl hN (α := α) hbc (-1)
  calc w * liftWeyl hN hab t * w⁻¹
      = (w * liftGen hN hab (t : K) * w⁻¹) *
          (w * liftGen hN hab.symm (-((t⁻¹ : Kˣ) : K)) * w⁻¹) *
          (w * liftGen hN hab (t : K) * w⁻¹) := by
          rw [weyl_eq hN hab t]
          group
    _ = liftWeyl hN hac t := by
          rw [weyl_in hN hbc hac hab (-1) (t : K),
            weyl_left hN hbc hac.symm hab.symm (-1) (-((t⁻¹ : Kˣ) : K)),
            weyl_eq hN hac t]
          simp

private theorem weyl_shift_left {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b) (t : Kˣ) :
    liftWeyl hN (α := α) hac (-1) * liftWeyl hN hab t * (liftWeyl hN hac (-1))⁻¹ =
      liftWeyl hN hcb t := by
  let w := liftWeyl hN (α := α) hac (-1)
  calc w * liftWeyl hN hab t * w⁻¹
      = (w * liftGen hN hab (t : K) * w⁻¹) *
          (w * liftGen hN hab.symm (-((t⁻¹ : Kˣ) : K)) * w⁻¹) *
          (w * liftGen hN hab (t : K) * w⁻¹) := by
          rw [weyl_eq hN hab t]
          group
    _ = liftWeyl hN hcb t := by
          rw [weyl_left hN hac hcb hab (-1) (t : K),
            weyl_in hN hac hcb.symm hab.symm (-1) (-((t⁻¹ : Kˣ) : K)),
            weyl_eq hN hcb t]
          simp

private theorem diag_shift_right {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Kˣ) :
    liftWeyl hN (α := α) hbc (-1) * liftDiag hN hab t * (liftWeyl hN hbc (-1))⁻¹ =
      liftDiag hN hac t := by
  let w := liftWeyl hN (α := α) hbc (-1)
  calc w * (liftWeyl hN hab t * (liftWeyl hN hab 1)⁻¹) * w⁻¹
      = (w * liftWeyl hN hab t * w⁻¹) * (w * liftWeyl hN hab 1 * w⁻¹)⁻¹ := by group
    _ = liftDiag hN hac t := by
          rw [weyl_shift_right hN hab hac hbc t, weyl_shift_right hN hab hac hbc 1]
          rfl

private theorem diag_shift_left {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b) (t : Kˣ) :
    liftWeyl hN (α := α) hac (-1) * liftDiag hN hab t * (liftWeyl hN hac (-1))⁻¹ =
      liftDiag hN hcb t := by
  let w := liftWeyl hN (α := α) hac (-1)
  calc w * (liftWeyl hN hab t * (liftWeyl hN hab 1)⁻¹) * w⁻¹
      = (w * liftWeyl hN hab t * w⁻¹) * (w * liftWeyl hN hab 1 * w⁻¹)⁻¹ := by group
    _ = liftDiag hN hcb t := by
          rw [weyl_shift_left hN hab hac hcb t, weyl_shift_left hN hab hac hcb 1]
          rfl

/-- When `coverSym` vanishes identically, `liftDiag hab` is multiplicative for all `a ≠ b`
(`\label{prop:gs-cts-torus}`). -/
theorem liftDiag_mul {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {a b : Fin N} (hab : a ≠ b) (u v : Kˣ) :
    liftDiag hN (α := α) hab (u * v) =
      liftDiag hN (α := α) hab u * liftDiag hN (α := α) hab v := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  rcases base_three_ne hN with ⟨h01, h02, h12⟩
  have hmul_02 : ∀ x y : Kˣ,
      liftDiag hN (α := α) h02 (x * y) = liftDiag hN h02 x * liftDiag hN h02 y := by
    intro x y
    have hc_one :
        ⁅liftDiag hN (α := α) h01 y, liftDiag hN (α := α) h02 x⁆ =
          (1 : CentralCover _ α) :=
      CentralCover.ext (comm_diag_one (α := α) hN h01 h02 y x) (hSym y x)
    rw [comm_diag_eq (α := α) hN h01 h02 h12 y x, mul_comm y x] at hc_one
    calc liftDiag hN (α := α) h02 (x * y)
        = (liftDiag hN (α := α) h02 (x * y) * (liftDiag hN (α := α) h02 y)⁻¹ *
            (liftDiag hN (α := α) h02 x)⁻¹) *
            (liftDiag hN (α := α) h02 x * liftDiag hN (α := α) h02 y) := by group
      _ = liftDiag hN (α := α) h02 x * liftDiag hN (α := α) h02 y := by rw [hc_one, one_mul]
  have hmul_0c : ∀ (c : Fin N) (h0c : i0 ≠ c) (x y : Kˣ),
      liftDiag hN (α := α) h0c (x * y) = liftDiag hN h0c x * liftDiag hN h0c y := by
    intro c h0c x y
    by_cases h2c : i2 = c
    · subst h2c
      exact hmul_02 x y
    · rw [← diag_shift_right (α := α) hN h02 h0c h2c (x * y), hmul_02 x y,
        ← diag_shift_right (α := α) hN h02 h0c h2c x,
        ← diag_shift_right (α := α) hN h02 h0c h2c y]
      group
  let c := thirdIdx (by omega : 3 ≤ N) i0 a
  have hc := thirdIdx_ne (by omega : 3 ≤ N) i0 a
  have hmul_ac : ∀ x y : Kˣ,
      liftDiag hN (α := α) hc.2.symm (x * y) =
        liftDiag hN hc.2.symm x * liftDiag hN hc.2.symm y := by
    intro x y
    by_cases h0a : i0 = a
    · subst h0a
      exact hmul_0c c hc.2.symm x y
    · rw [← diag_shift_left (α := α) hN hc.1.symm h0a hc.2.symm (x * y),
        hmul_0c c hc.1.symm x y,
        ← diag_shift_left (α := α) hN hc.1.symm h0a hc.2.symm x,
        ← diag_shift_left (α := α) hN hc.1.symm h0a hc.2.symm y]
      group
  by_cases hcb : c = b
  · subst hcb
    exact hmul_ac u v
  · rw [← diag_shift_right (α := α) hN hc.2.symm hab hcb (u * v), hmul_ac u v,
      ← diag_shift_right (α := α) hN hc.2.symm hab hcb u,
      ← diag_shift_right (α := α) hN hc.2.symm hab hcb v]
    group

/-- Identity law `liftDiag hab 1 = 1` over any field `K` (`\label{prop:gs-cts-torus}`). -/
@[simp]
theorem liftDiag_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {a b : Fin N} (hab : a ≠ b) :
    liftDiag hN (α := α) hab (1 : Kˣ) = 1 :=
  mul_inv_cancel _

/-- Inverse law `(liftDiag hab u)⁻¹ = liftDiag hab (u⁻¹)` when `coverSym = 0`
(`\label{prop:gs-cts-torus}`). -/
theorem liftDiag_inv {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {a b : Fin N} (hab : a ≠ b) (u : Kˣ) :
    (liftDiag hN (α := α) hab u)⁻¹ = liftDiag hN (α := α) hab u⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← liftDiag_mul hN hSym hab u u⁻¹, mul_inv_cancel, liftDiag_one]

/-- Index-swap inversion `liftDiag hij.symm u = (liftDiag hij u)⁻¹` when `coverSym = 0`
(`\label{prop:gs-cts-torus}`). -/
theorem liftDiag_swap {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftDiag hN (α := α) hij.symm u = (liftDiag hN (α := α) hij u)⁻¹ := by
  have hf1 : liftWeyl hN (α := α) hij.symm u = liftWeyl hN hij (-u⁻¹) := by
    have h := weyl_flip (α := α) hN hij (-u)
    have hi : (-u)⁻¹ = -u⁻¹ := Units.ext (by simp)
    have hn : -(-u) = u := neg_neg u
    rw [hi, hn] at h
    exact h.symm
  have hf2 : liftWeyl hN (α := α) hij.symm 1 = liftWeyl hN hij (-1) := by
    have h := weyl_flip (α := α) hN hij (-1)
    have hi : (-1 : Kˣ)⁻¹ = -1 := Units.ext (by simp)
    have hn : -(-1 : Kˣ) = 1 := neg_neg 1
    rw [hi, hn] at h
    exact h.symm
  have hw_eq : ∀ t : Kˣ, liftWeyl hN (α := α) hij t =
      liftDiag hN hij t * liftWeyl hN hij 1 := fun t ↦ by
    rw [diag_eq]
    group
  rw [diag_eq, hf1, hf2, hw_eq (-u⁻¹), hw_eq (-1)]
  calc (liftDiag hN (α := α) hij (-u⁻¹) * liftWeyl hN hij 1) *
        (liftDiag hN hij (-1) * liftWeyl hN hij 1)⁻¹
      = liftDiag hN hij (-u⁻¹) * (liftDiag hN hij (-1))⁻¹ := by group
    _ = liftDiag hN hij ((-u⁻¹) * (-1)⁻¹) := by
        rw [liftDiag_inv hN hSym hij (-1), ← liftDiag_mul hN hSym hij]
    _ = (liftDiag hN hij u)⁻¹ := by
        have hval : (-u⁻¹) * (-1 : Kˣ)⁻¹ = u⁻¹ := Units.ext (by simp)
        rw [hval, liftDiag_inv hN hSym hij u]

/-- Same-root Weyl inversion `w̃_{ij}(1) h̃_{ij}(u) w̃_{ij}(1)⁻¹ = (h̃_{ij}(u))⁻¹` when
`coverSym = 0` (`\label{prop:gs-cts-torus}`). -/
theorem weyl_diag_same {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftWeyl hN (α := α) hij 1 * liftDiag hN hij u * (liftWeyl hN hij 1)⁻¹ =
      (liftDiag hN (α := α) hij u)⁻¹ := by
  let w1 := liftWeyl hN (α := α) hij 1
  have hw_conj : w1 * liftWeyl hN hij u * w1⁻¹ = liftWeyl hN hij u⁻¹ := by
    calc w1 * liftWeyl hN hij u * w1⁻¹
        = (w1 * liftGen hN hij (u : K) * w1⁻¹) *
            (w1 * liftGen hN hij.symm (-((u⁻¹ : Kˣ) : K)) * w1⁻¹) *
            (w1 * liftGen hN hij (u : K) * w1⁻¹) := by
            rw [weyl_eq hN hij u]
            group
      _ = liftWeyl hN hij.symm (-u) := by
            rw [weyl_same hN hij 1 (u : K), weyl_opp hN hij 1 (-((u⁻¹ : Kˣ) : K)),
              weyl_eq hN hij.symm (-u)]
            have hneg : (-(((-u)⁻¹ : Kˣ) : K)) = ((u⁻¹ : Kˣ) : K) := by
              have heq : ((-u)⁻¹ : Kˣ) = -(u⁻¹) := Units.ext (by simp)
              rw [heq, Units.val_neg, neg_neg]
            rw [hneg]
            simp
      _ = liftWeyl hN hij u⁻¹ := (weyl_flip hN hij u).symm
  calc w1 * (liftWeyl hN hij u * w1⁻¹) * w1⁻¹
      = (w1 * liftWeyl hN hij u * w1⁻¹) * w1⁻¹ := by group
    _ = liftDiag hN hij u⁻¹ := by
          rw [hw_conj]
          rfl
    _ = (liftDiag hN hij u)⁻¹ := (liftDiag_inv hN hSym hij u).symm

/-- Zero-anchored decomposition `h̃_{ab}(u) = (h̃_{0a}(u))⁻¹ h̃_{0b}(u)` when `coverSym = 0`
(`\label{prop:gs-cts-torus}`). -/
theorem liftDiag_split {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {a b : Fin N} (h0a : (⟨0, by omega⟩ : Fin N) ≠ a)
    (h0b : (⟨0, by omega⟩ : Fin N) ≠ b) (hab : a ≠ b) (u : Kˣ) :
    liftDiag hN (α := α) hab u =
      (liftDiag hN (α := α) h0a u)⁻¹ * liftDiag hN (α := α) h0b u := by
  let w := liftWeyl hN (α := α) h0b 1
  have hdw : liftDiag hN (α := α) h0a u * w * (liftDiag hN h0a u)⁻¹ =
      liftDiag hN h0b u * w := by
    dsimp [w]
    rw [diag_weyl hN h0a h0b hab u 1, mul_one, diag_eq hN h0b u]
    group
  have hmul : liftDiag hN (α := α) h0a u * w = liftDiag hN h0b u * w * liftDiag hN h0a u := by
    calc liftDiag hN (α := α) h0a u * w
        = (liftDiag hN h0a u * w * (liftDiag hN h0a u)⁻¹) * liftDiag hN h0a u := by group
      _ = liftDiag hN h0b u * w * liftDiag hN h0a u := by rw [hdw]
  have hconj : w⁻¹ * liftDiag hN (α := α) h0a u * w =
      (w⁻¹ * liftDiag hN h0b u * w) * liftDiag hN h0a u := by
    calc w⁻¹ * liftDiag hN (α := α) h0a u * w
        = w⁻¹ * (liftDiag hN h0a u * w) := by group
      _ = w⁻¹ * (liftDiag hN h0b u * w * liftDiag hN h0a u) := by rw [hmul]
      _ = (w⁻¹ * liftDiag hN h0b u * w) * liftDiag hN h0a u := by group
  have hlhs : w⁻¹ * liftDiag hN (α := α) h0a u * w = (liftDiag hN hab u)⁻¹ := by
    have hwi : w⁻¹ = liftWeyl hN (α := α) h0b (-1) := weyl_inv hN h0b 1
    let wb := liftWeyl hN (α := α) h0b (-1)
    have hwi_inv : wb⁻¹ = w := by
      dsimp [wb]
      rw [← hwi, inv_inv]
    calc w⁻¹ * liftDiag hN (α := α) h0a u * w
        = wb * liftDiag hN h0a u * wb⁻¹ := by rw [hwi, hwi_inv]
      _ = liftDiag hN hab.symm u := diag_shift_left hN h0a h0b hab.symm u
      _ = (liftDiag hN hab u)⁻¹ := liftDiag_swap hN hSym hab u
  have hrhs_b : w⁻¹ * liftDiag hN (α := α) h0b u * w = (liftDiag hN h0b u)⁻¹ := by
    have hsame := weyl_diag_same (α := α) hN hSym h0b u
    have hc : w⁻¹ * (w * liftDiag hN (α := α) h0b u * w⁻¹) * w =
        w⁻¹ * (liftDiag hN (α := α) h0b u)⁻¹ * w :=
      congrArg (fun x ↦ w⁻¹ * x * w) hsame
    have hsimp : w⁻¹ * (w * liftDiag hN (α := α) h0b u * w⁻¹) * w = liftDiag hN h0b u := by
      group
    rw [hsimp] at hc
    calc w⁻¹ * liftDiag hN (α := α) h0b u * w
        = (w⁻¹ * (liftDiag hN (α := α) h0b u)⁻¹ * w)⁻¹ := by group
      _ = (liftDiag hN (α := α) h0b u)⁻¹ := by rw [← hc]
  rw [hlhs, hrhs_b] at hconj
  calc liftDiag hN (α := α) hab u
      = ((liftDiag hN (α := α) hab u)⁻¹)⁻¹ := (inv_inv _).symm
    _ = ((liftDiag hN (α := α) h0b u)⁻¹ * liftDiag hN (α := α) h0a u)⁻¹ := by rw [hconj]
    _ = (liftDiag hN (α := α) h0a u)⁻¹ * liftDiag hN (α := α) h0b u := by group

/-- Pairwise commutation of all `liftDiag` torus elements when `coverSym = 0`
(`\label{prop:gs-cts-torus}`). -/
theorem liftDiag_comm {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d) (u v : Kˣ) :
    Commute (liftDiag hN (α := α) hab u) (liftDiag hN (α := α) hcd v) := by
  let i0 : Fin N := ⟨0, by omega⟩
  have hcomm_0 : ∀ {x y : Fin N} (hx : i0 ≠ x) (hy : i0 ≠ y) (s t : Kˣ),
      Commute (liftDiag hN (α := α) hx s) (liftDiag hN (α := α) hy t) := by
    intro x y hx hy s t
    by_cases hxy : x = y
    · subst hxy
      rw [commute_iff_eq, ← liftDiag_mul hN hSym hx, ← liftDiag_mul hN hSym hx, mul_comm s t]
    · rw [← commutatorElement_eq_one_iff_commute, comm_diag_eq (α := α) hN hx hy hxy s t,
        mul_comm s t, liftDiag_mul (α := α) hN hSym hy t s]
      group
  have hexpr : ∀ {p q : Fin N} (hpq : p ≠ q) (s : Kˣ) {z : CentralCover _ α},
      (∀ (x : Fin N) (hx : i0 ≠ x) (t : Kˣ), Commute (liftDiag hN (α := α) hx t) z) →
      Commute (liftDiag hN (α := α) hpq s) z := by
    intro p q hpq s z hz
    by_cases hp0 : i0 = p
    · subst hp0
      exact hz q hpq s
    · by_cases hq0 : i0 = q
      · subst hq0
        have hsw : liftDiag hN (α := α) hpq s = (liftDiag hN hpq.symm s)⁻¹ :=
          liftDiag_swap (α := α) hN hSym hpq.symm s
        rw [hsw]
        exact (hz p hpq.symm s).inv_left
      · rw [liftDiag_split hN hSym hp0 hq0 hpq s]
        exact (hz p hp0 s).inv_left.mul_left (hz q hq0 s)
  refine hexpr hab u fun x hx s ↦ ?_
  refine (hexpr hcd v fun y hy t ↦ ?_).symm
  exact hcomm_0 hy hx t s

/-! ### 4. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `coverSym`, `coverSym_left`, and `coverSym_steinberg` over `ℚ` at
rank `5` (`\label{prop:gs-cts-ground}`). -/
theorem ground_torus_sym :
    have _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) :=
      ⟨⟨isCocycle_zero _, rfl⟩⟩
    coverSym (N := 5) le_rfl (α := 0) (1 : ℚˣ) (1 : ℚˣ) = 0 ∧
      coverSym (N := 5) le_rfl (α := 0) (Units.mk0 (2 : ℚ) (by norm_num))
        (Units.mk0 ((1 : ℚ) - 2) (by norm_num)) = 0 := by
  have hnorm0 : NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0 :=
    ⟨isCocycle_zero _, rfl⟩
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) := ⟨hnorm0⟩
  refine ⟨?_, coverSym_steinberg (N := 5) le_rfl (α := 0)
    (Units.mk0 (2 : ℚ) (by norm_num)) (by norm_num)⟩
  have hadd := coverSym_left (N := 5) le_rfl (α := 0) (1 : ℚˣ) 1 1
  rw [mul_one] at hadd
  linarith

end PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol

end
