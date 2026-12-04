/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.RankTwoSatake

import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Sign

/-!
# Levi-Block Reduction and Combinatorial Weyl-Group Invariance of the `GL_n(F)` Satake Transform

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, uniformizer `π`, and residue
field cardinality `q = Nat.card 𝓀[F]`, this module proves `Equiv.Perm (Fin n)`-invariance of the
combinatorial spherical Hecke Satake transform on
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ` for every `n : ℕ`:

* **Rank-two Levi block embedding**: `leviGL2Embed`, `leviGL2Embed_apply`, and
  `leviGL2Embed_integral`, embedding `GL_2(F)` into the `{k, k + 1}`-Levi block of
  `GL_{n + 1}(F)` and carrying `GL_2(𝒪[F])` into `GL_{n + 1}(𝒪[F])`.
* **Adjacent-transposition swap invariance**: `glSatakeTransform_single_coeff_swap_eq`, proved via
  the `{k, k + 1}` unipotent fiber decomposition, constancy of fiber cardinality across `GL_2(F)`
  double cosets, and `RankTwoSatake.gl2_satake_swap_coeff_eq`.
* **Full `S_n`-invariance**: `glSatakeTransform_mem_wInvariantSubalgebra`,
  `satakeTransform_doubleCoset_mem_wInvariantSubalgebra`, and
  `satakeTransform_cartanDoubleCoset_mem_wInvariantSubalgebra`.
* **Non-vacuity sanity check**: verified privately over `GL_3(ℚ_[2])`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. `{k, k + 1}` Levi `GL_2` Block Embedding -/

section LeviBlockAlgebraic

variable {F : Type*} [Field F]

/-- Embed `GL_2(F)` into the `{k, k + 1}`-Levi block of `GL_{n + 1}(F)`, acting as the identity
on all coordinates outside `{k.castSucc, k.succ}`. -/
def leviGL2Embed {n : ℕ} (k : Fin n) : GL (Fin 2) F →* GL (Fin (n + 1)) F :=
  let embMat (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦
      if i = k.castSucc then
        if j = k.castSucc then M 0 0 else if j = k.succ then M 0 1 else 0
      else if i = k.succ then
        if j = k.castSucc then M 1 0 else if j = k.succ then M 1 1 else 0
      else if i = j then 1 else 0
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  have hemb_mul (A B : Matrix (Fin 2) (Fin 2) F) : embMat A * embMat B = embMat (A * B) := by
    ext i j; rw [Matrix.mul_apply]
    rcases eq_or_ne i k.castSucc with rfl | hi₀
    · rw [Finset.sum_eq_add k.castSucc k.succ hne
        (fun l _ hl ↦ by simp [embMat, hl.1, hl.2]) (by simp) (by simp)]
      rcases eq_or_ne j k.castSucc with rfl | hj₀
      · simp [embMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · rcases eq_or_ne j k.succ with rfl | hj₁
        · simp [embMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [embMat, hne.symm, hj₀, hj₁]
    · rcases eq_or_ne i k.succ with rfl | hi₁
      · rw [Finset.sum_eq_add k.castSucc k.succ hne
          (fun l _ hl ↦ by simp [embMat, hl.1, hl.2, hi₀]) (by simp) (by simp)]
        rcases eq_or_ne j k.castSucc with rfl | hj₀
        · simp [embMat, hi₀, Matrix.mul_apply, Fin.sum_univ_two]
        · rcases eq_or_ne j k.succ with rfl | hj₁
          · simp [embMat, hi₀, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [embMat, hi₀, hj₀, hj₁]
      · rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [embMat, hi₀, hi₁, hli.symm])
          (by simp)]
        rcases eq_or_ne i j with rfl | hij
        · simp [embMat, hi₀, hi₁]
        · simp [embMat, hi₀, hi₁, hij]
  have hemb_one : embMat 1 = 1 := by
    ext i j; simp only [embMat, Matrix.of_apply, Matrix.one_apply]
    by_cases hi₀ : i = k.castSucc
    · subst hi₀; by_cases hj₀ : j = k.castSucc
      · subst hj₀; simp
      · by_cases hj₁ : j = k.succ
        · subst hj₁; simp [hne, hne.symm]
        · simp [hj₀, hj₁, Ne.symm hj₀]
    · by_cases hi₁ : i = k.succ
      · subst hi₁; by_cases hj₀ : j = k.castSucc
        · subst hj₀; simp [hi₀]
        · by_cases hj₁ : j = k.succ
          · subst hj₁; simp [hi₀]
          · simp [hi₀, hj₀, hj₁, Ne.symm hj₁]
      · by_cases hij : i = j
        · subst hij; simp [hi₀, hi₁]
        · simp [hi₀, hi₁, hij]
  { toFun g := ⟨embMat g, embMat (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F),
      by rw [hemb_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hemb_one],
      by rw [hemb_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hemb_one]⟩
    map_one' := Units.ext hemb_one
    map_mul' a b := Units.ext (hemb_mul a b).symm }

/-- Entrywise evaluation of `leviGL2Embed k M`. -/
@[simp]
theorem leviGL2Embed_apply {n : ℕ} (k : Fin n) (M : GL (Fin 2) F) (i j : Fin (n + 1)) :
    ((leviGL2Embed k M : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if i = k.castSucc then
        if j = k.castSucc then (M : Matrix (Fin 2) (Fin 2) F) 0 0
        else if j = k.succ then (M : Matrix (Fin 2) (Fin 2) F) 0 1 else 0
      else if i = k.succ then
        if j = k.castSucc then (M : Matrix (Fin 2) (Fin 2) F) 1 0
        else if j = k.succ then (M : Matrix (Fin 2) (Fin 2) F) 1 1 else 0
      else if i = j then 1 else 0 := by
  dsimp only [leviGL2Embed]; rfl

private lemma leviGL2Embed_apply_of_ne_left {n : ℕ} (k : Fin n) (M : GL (Fin 2) F)
    {i j : Fin (n + 1)} (hi₀ : i ≠ k.castSucc) (hi₁ : i ≠ k.succ) :
    ((leviGL2Embed k M : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if i = j then 1 else 0 := by
  rw [leviGL2Embed_apply, ite_eq_right hi₀, ite_eq_right hi₁]

private lemma leviGL2Embed_apply_of_ne_right {n : ℕ} (k : Fin n) (M : GL (Fin 2) F)
    {i j : Fin (n + 1)} (hj₀ : j ≠ k.castSucc) (hj₁ : j ≠ k.succ) :
    ((leviGL2Embed k M : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if i = j then 1 else 0 := by
  rw [leviGL2Embed_apply]
  by_cases hi₀ : i = k.castSucc
  · subst hi₀; simp [hj₀, hj₁, hj₀.symm]
  · by_cases hi₁ : i = k.succ
    · subst hi₁; simp [hi₀, hj₀, hj₁, hj₁.symm]
    · simp [hi₀, hi₁]

end LeviBlockAlgebraic

section LeviBlockIntegral

variable {F : Type*} [Field F] [ValuativeRel F]

/-- `leviGL2Embed k` carries `GL_2(𝒪[F])` into `GL_{n + 1}(𝒪[F])`. -/
theorem leviGL2Embed_integral {n : ℕ} (k : Fin n) (g : GL (Fin 2) F)
    (hg : g ∈ integralSubgroup (Fin 2) 𝒪[F]) :
    leviGL2Embed k g ∈ integralSubgroup (Fin (n + 1)) 𝒪[F] := by
  have hent (M : GL (Fin 2) F) (hM : ∀ r c, (M : Matrix (Fin 2) (Fin 2) F) r c ∈ 𝒪[F])
      (i j : Fin (n + 1)) :
      ((leviGL2Embed k M : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j ∈
        𝒪[F] := by
    rw [leviGL2Embed_apply]
    split_ifs <;> first | exact hM _ _ | exact one_mem _ | exact zero_mem _
  exact ⟨hent g hg.1, fun i j ↦ by simpa [← map_inv] using hent g⁻¹ hg.2 i j⟩

end LeviBlockIntegral

/-! ### 2. Levi Fiber Decomposition and Adjacent-Transposition Swap Invariance -/

section LeviFiberAlgebraic

private lemma adjacent_swap_exp_diff {n : ℕ} (k : Fin n)
    (ν : Multiplicative (Fin (n + 1) → ℤ)) :
    (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (i < ·),
      (Multiplicative.toAdd (Equiv.swap k.castSucc k.succ • ν) i -
        Multiplicative.toAdd (Equiv.swap k.castSucc k.succ • ν) j)) -
    (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (i < ·),
      (Multiplicative.toAdd ν i - Multiplicative.toAdd ν j)) =
      2 * (Multiplicative.toAdd ν k.succ - Multiplicative.toAdd ν k.castSucc) := by
  let s := Equiv.swap k.castSucc k.succ
  have hs_inv : s⁻¹ = s := Equiv.symm_swap k.castSucc k.succ
  rw [← twoRhoPairing_eq_sum_lt, ← twoRhoPairing_eq_sum_lt, twoRhoPairing_def,
    twoRhoPairing_def, ← Finset.sum_sub_distrib]
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  have hterm (i : Fin (n + 1)) :
      twoRho (n + 1) i * Multiplicative.toAdd (Equiv.swap k.castSucc k.succ • ν) i -
        twoRho (n + 1) i * Multiplicative.toAdd ν i =
        twoRho (n + 1) i * (Multiplicative.toAdd ν (s i) - Multiplicative.toAdd ν i) := by
    simp only [HeckeCosetModule.perm_smul_multiplicative_apply, show (Equiv.swap k.castSucc
      k.succ)⁻¹ = s from hs_inv, mul_sub]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩),
    Finset.sum_eq_zero (fun x hx ↦ by
      obtain ⟨hx2, hx1⟩ := Finset.mem_erase.mp hx
      rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hx1).1 hx2, sub_self, mul_zero]),
    add_zero]
  simp only [twoRho_apply, s, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.val_castSucc, Fin.val_succ]
  push_cast; ring

variable {F : Type*} [Field F]

private noncomputable def unipotentAdjEntryHom {n : ℕ} (k : Fin n) :
    TauCeti.upperUnitriangularGroup (Fin (n + 1)) F →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (((u : GL (Fin (n + 1)) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ)
  map_one' := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ) = 1
    rw [Matrix.one_apply_ne (Fin.ne_of_lt Fin.castSucc_lt_succ), ofAdd_zero]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    have ha := TauCeti.UpperUnitriangularGroup.isUpperTriangular a
    have hb := TauCeti.UpperUnitriangularGroup.isUpperTriangular b
    rw [Finset.sum_eq_add k.castSucc k.succ (Fin.ne_of_lt Fin.castSucc_lt_succ)
      (fun l _ hl ↦ by
        rcases lt_trichotomy l k.castSucc with h1 | h1 | h1
        · rw [show ((a : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
              k.castSucc l = 0 from ha h1, zero_mul]
        · exact absurd h1 hl.1
        · rcases lt_trichotomy l k.succ with h2 | h2 | h2
          · exfalso; exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ h2)) h1
          · exact absurd h2 hl.2
          · rw [show ((b : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
              l k.succ = 0 from hb h2, mul_zero]) (by simp) (by simp)]
    rw [TauCeti.UpperUnitriangularGroup.apply_diag a k.castSucc,
      TauCeti.UpperUnitriangularGroup.apply_diag b k.succ, one_mul, mul_one, add_comm]

private lemma unipotentAdjEntryHom_apply {n : ℕ} (k : Fin n)
    (u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) :
    Multiplicative.toAdd (unipotentAdjEntryHom k u) =
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ :=
  rfl

private noncomputable def unipotentSubgroupExc {n : ℕ} (k : Fin n) :
    Subgroup (TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) :=
  (unipotentAdjEntryHom k).ker

private lemma unipotentAdjEntryHom_transvection {n : ℕ} (k : Fin n) (c : F) :
    unipotentAdjEntryHom (F := F) k (upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) c) =
      Multiplicative.ofAdd c := by
  apply Multiplicative.toAdd.injective; rw [unipotentAdjEntryHom_apply, coe_upperTransvectionUnit]
  simp [Matrix.transvection, Fin.ne_of_lt Fin.castSucc_lt_succ]

private lemma upperTransvectionUnit_adj_mul_mem_unipotentSubgroupExc {n : ℕ} (k : Fin n)
    (u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) :
    upperTransvectionUnit (Fin.castSucc_lt_succ (i := k))
      (-(((u : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ)) * u ∈
      unipotentSubgroupExc (F := F) k := by
  rw [unipotentSubgroupExc, MonoidHom.mem_ker, map_mul, unipotentAdjEntryHom_transvection]
  apply Multiplicative.toAdd.injective
  simp [unipotentAdjEntryHom_apply]

private def adjIdx {n : ℕ} (k : Fin n) (a : Fin 2) : Fin (n + 1) :=
  if a = 0 then k.castSucc else k.succ

private lemma fin_succ_cases_adj {n : ℕ} (k : Fin n) (l : Fin (n + 1)) :
    l < k.castSucc ∨ l = k.castSucc ∨ l = k.succ ∨ k.succ < l := by
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega

private lemma leviGL2Embed_transvection {n : ℕ} (k : Fin n) (c : F) :
    leviGL2Embed k ((upperTransvectionUnit (n := 2) Fin.zero_lt_one c :
        TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) =
      (upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) c : GL (Fin (n + 1)) F) := by
  ext i j
  simp only [leviGL2Embed_apply, coe_upperTransvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  by_cases hi₀ : i = k.castSucc
  · subst hi₀; by_cases hj₀ : j = k.castSucc
    · subst hj₀; simp [hne.symm]
    · by_cases hj₁ : j = k.succ
      · subst hj₁; simp [hne, hne.symm]
      · simp [hj₀, hj₁, Ne.symm hj₀, Ne.symm hj₁]
  · by_cases hi₁ : i = k.succ
    · subst hi₁; by_cases hj₀ : j = k.castSucc
      · subst hj₀; simp [hne, hne.symm]
      · by_cases hj₁ : j = k.succ
        · subst hj₁; simp [hne, hne.symm]
        · simp [hi₀, hj₀, hj₁, Ne.symm hj₁]
    · by_cases hij : i = j
      · subst hij; simp [hi₀, hi₁, Ne.symm hi₀]
      · simp [hi₀, hi₁, hij, Ne.symm hi₀]

private lemma leviGL2Embed_upperTriangular {n : ℕ} (k : Fin n)
    (b : TauCeti.upperTriangularGroup (Fin 2) F) :
    (leviGL2Embed k (b : GL (Fin 2) F) : GL (Fin (n + 1)) F) ∈
      TauCeti.upperTriangularGroup (Fin (n + 1)) F := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]; intro i j hij
  rw [leviGL2Embed_apply]
  have hb10 : ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
    TauCeti.UpperTriangularGroup.isUpperTriangular b Fin.zero_lt_one
  split_ifs with hi₀ hj₀ hj₁ hi₁ hj₀' hj₁' hij'
  · subst hi₀; subst hj₀; exact absurd hij (lt_irrefl _)
  · subst hi₀; subst hj₁; exact absurd hij (Fin.castSucc_lt_succ (i := k)).not_gt
  · rfl
  · subst hi₁; subst hj₀'; exact hb10
  · subst hi₁; subst hj₁'; exact absurd hij (lt_irrefl _)
  · rfl
  · subst hij'; exact absurd hij (lt_irrefl _)
  · rfl

private lemma unipotentSubgroupExc_entry_zero {n : ℕ} (k : Fin n)
    {u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F}
    (hu : u ∈ unipotentSubgroupExc (F := F) k) :
    ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ = 0 := by
  rw [unipotentSubgroupExc, MonoidHom.mem_ker] at hu
  simpa [unipotentAdjEntryHom_apply] using congrArg Multiplicative.toAdd hu

private lemma leviGL2Embed_mul_row_out {n : ℕ} (k : Fin n) (h : GL (Fin 2) F)
    (u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F)
    {x : Fin (n + 1)} (hx : ¬ (x = k.castSucc ∨ x = k.succ)) (y : Fin (n + 1)) :
    (((leviGL2Embed k h : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) x y =
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) x y := by
  have hx0 : x ≠ k.castSucc := fun h' ↦ hx (Or.inl h')
  have hx1 : x ≠ k.succ := fun h' ↦ hx (Or.inr h')
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun r _ hr ↦ by
    rw [leviGL2Embed_apply_of_ne_left k h hx0 hx1, ite_eq_right hr.symm, zero_mul]) (by simp),
    leviGL2Embed_apply_of_ne_left k h hx0 hx1, ite_eq_left rfl, one_mul]

private lemma leviGL2Embed_mul_row_in {n : ℕ} (k : Fin n) (h : GL (Fin 2) F)
    (u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F)
    {x : Fin (n + 1)} (hx : x = k.castSucc ∨ x = k.succ) (y : Fin (n + 1)) :
    (((leviGL2Embed k h : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) x y =
      ∑ r : Fin 2, ((leviGL2Embed k h : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) x (adjIdx k r) *
        ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k r) y := by
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ hne (fun r _ hr ↦ by
    rcases hx with rfl | rfl
    · rw [leviGL2Embed_apply]; simp [hr.1, hr.2]
    · rw [leviGL2Embed_apply, ite_eq_right hne.symm]; simp [hr.1, hr.2]) (by simp) (by simp)]
  simp only [Fin.sum_univ_two, adjIdx, Fin.isValue, ↓reduceIte, one_ne_zero]

private lemma leviGL2Embed_conj_entry {n : ℕ} (k : Fin n) (h : GL (Fin 2) F)
    {u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F}
    (hu : u ∈ unipotentSubgroupExc (F := F) k) (i j : Fin (n + 1)) :
    ((leviGL2Embed k h * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹ : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if i = k.castSucc ∨ i = k.succ then
        if j = k.castSucc ∨ j = k.succ then if i = j then 1 else 0
        else ∑ r : Fin 2, ((leviGL2Embed k h : GL (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) i (adjIdx k r) *
          ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k r) j
      else
        if j = k.castSucc ∨ j = k.succ then
          ∑ s : Fin 2, ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
              i (adjIdx k s) *
            ((leviGL2Embed k h⁻¹ : GL (Fin (n + 1)) F) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k s) j
        else ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.isUpperTriangular u
  have hu01 := unipotentSubgroupExc_entry_zero k hu
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  have hmul : ((leviGL2Embed k h * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹ :
      GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      ((leviGL2Embed k h : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
      ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
      ((leviGL2Embed k h⁻¹ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
    simp [map_inv, Units.val_mul]
  rw [hmul, Matrix.mul_apply]
  have hinv_col (y : Fin (n + 1)) (hy : y = k.castSucc ∨ y = k.succ) (s : Fin (n + 1))
      (hs : s ≠ k.castSucc ∧ s ≠ k.succ) :
      ((leviGL2Embed k h⁻¹ : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) s y = 0 := by
    rw [leviGL2Embed_apply_of_ne_left k h⁻¹ hs.1 hs.2,
      ite_eq_right (by rcases hy with rfl | rfl <;> [exact hs.1; exact hs.2])]
  by_cases hi : i = k.castSucc ∨ i = k.succ
  · by_cases hj : j = k.castSucc ∨ j = k.succ
    · simp only [hi, hj, ↓reduceIte]
      rw [Finset.sum_eq_add k.castSucc k.succ hne (fun s _ hs ↦ by
        rw [hinv_col j hj s hs, mul_zero]) (by simp) (by simp),
        leviGL2Embed_mul_row_in k h u hi, leviGL2Embed_mul_row_in k h u hi]
      have hu10 : ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          k.succ k.castSucc = 0 := hu_tri (Fin.castSucc_lt_succ (i := k))
      have hHH : (((leviGL2Embed k h : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
          ((leviGL2Embed k h⁻¹ : GL (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F)) i j = if i = j then 1 else 0 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply]
      rw [← hHH, Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ hne (fun r _ hr ↦ by
        rcases hi with rfl | rfl
        · rw [leviGL2Embed_apply]; simp [hr.1, hr.2]
        · rw [leviGL2Embed_apply, ite_eq_right hne.symm]; simp [hr.1, hr.2]) (by simp) (by simp)]
      simp [Fin.sum_univ_two, adjIdx, hu01, hu10]
    · simp only [hi, hj, ↓reduceIte]
      have hj0 : j ≠ k.castSucc := fun h' ↦ hj (Or.inl h')
      have hj1 : j ≠ k.succ := fun h' ↦ hj (Or.inr h')
      rw [Finset.sum_eq_single j (fun s _ hs ↦ by
        rw [leviGL2Embed_apply_of_ne_right k h⁻¹ hj0 hj1, ite_eq_right hs, mul_zero]) (by simp),
        leviGL2Embed_apply_of_ne_right k h⁻¹ hj0 hj1, ite_eq_left rfl, mul_one,
        leviGL2Embed_mul_row_in k h u hi]
  · by_cases hj : j = k.castSucc ∨ j = k.succ
    · simp only [hi, hj, ↓reduceIte]
      rw [Finset.sum_eq_add k.castSucc k.succ hne (fun s _ hs ↦ by
        rw [hinv_col j hj s hs, mul_zero]) (by simp) (by simp),
        leviGL2Embed_mul_row_out k h u hi, leviGL2Embed_mul_row_out k h u hi]
      simp [Fin.sum_univ_two, adjIdx]
    · simp only [hi, hj, ↓reduceIte]
      have hj0 : j ≠ k.castSucc := fun h' ↦ hj (Or.inl h')
      have hj1 : j ≠ k.succ := fun h' ↦ hj (Or.inr h')
      rw [Finset.sum_eq_single j (fun s _ hs ↦ by
        rw [leviGL2Embed_apply_of_ne_right k h⁻¹ hj0 hj1, ite_eq_right hs, mul_zero]) (by simp),
        leviGL2Embed_apply_of_ne_right k h⁻¹ hj0 hj1, ite_eq_left rfl, mul_one,
        leviGL2Embed_mul_row_out k h u hi]

private lemma leviGL2Embed_conj_unipotentSubgroupExc {n : ℕ} (k : Fin n) (h : GL (Fin 2) F)
    {u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F}
    (hu : u ∈ unipotentSubgroupExc (F := F) k) :
    ∃ v ∈ unipotentSubgroupExc (F := F) k,
      (v : GL (Fin (n + 1)) F) =
        leviGL2Embed k h * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹ := by
  let g : GL (Fin (n + 1)) F := leviGL2Embed k h * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹
  have hu_tri := TauCeti.UpperUnitriangularGroup.isUpperTriangular u
  have hg_mem : g ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) F := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j (hij : j < i) ↦ ?_, fun i ↦ ?_⟩
    · rw [leviGL2Embed_conj_entry k h hu]
      by_cases hi : i = k.castSucc ∨ i = k.succ <;> by_cases hj : j = k.castSucc ∨ j = k.succ
      · simp only [hi, hj, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne'
      · simp only [hi, hj, ↓reduceIte]
        have hjk : j < k.castSucc := by
          rcases fin_succ_cases_adj k j with h1 | rfl | rfl | h1
          · exact h1
          · exact absurd (Or.inl rfl) hj
          · exact absurd (Or.inr rfl) hj
          · exfalso; rcases hi with rfl | rfl
            · exact hij.not_gt (Fin.castSucc_lt_succ.trans h1)
            · exact hij.not_gt h1
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hjr : j < adjIdx k r := by
          fin_cases r <;> [exact hjk; exact hjk.trans Fin.castSucc_lt_succ]
        rw [show ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          (adjIdx k r) j = 0 from hu_tri hjr, mul_zero]
      · simp only [hi, hj, ↓reduceIte]
        have hki : k.succ < i := by
          rcases fin_succ_cases_adj k i with h1 | rfl | rfl | h1
          · exfalso; rcases hj with rfl | rfl
            · exact hij.not_gt h1
            · exact hij.not_gt (h1.trans Fin.castSucc_lt_succ)
          · exact absurd (Or.inl rfl) hi
          · exact absurd (Or.inr rfl) hi
          · exact h1
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hsi : adjIdx k s < i := by
          fin_cases s <;> [exact Fin.castSucc_lt_succ.trans hki; exact hki]
        rw [show ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          i (adjIdx k s) = 0 from hu_tri hsi, zero_mul]
      · simp only [hi, hj, ↓reduceIte]; exact hu_tri hij
    · rw [leviGL2Embed_conj_entry k h hu]
      by_cases hi : i = k.castSucc ∨ i = k.succ <;> simp [hi]
  refine ⟨⟨g, hg_mem⟩, ?_, rfl⟩
  rw [unipotentSubgroupExc, MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [unipotentAdjEntryHom_apply, toAdd_one]
  rw [show (((⟨g, hg_mem⟩ : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) : GL (Fin (n + 1)) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ =
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ from rfl,
    leviGL2Embed_conj_entry k h hu]
  simp [Fin.castSucc_lt_succ.ne]

private lemma adjIdx_block_mul {n : ℕ} (k : Fin n)
    {x y : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F}
    (hx : x ∈ unipotentSubgroupExc (F := F) k) (hy : y ∈ unipotentSubgroupExc (F := F) k)
    (m : GL (Fin 2) F) (a b : Fin 2) :
    (((x : GL (Fin (n + 1)) F) * leviGL2Embed k m * (y : GL (Fin (n + 1)) F) :
        GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k a) (adjIdx k b) =
      (m : Matrix (Fin 2) (Fin 2) F) a b := by
  have hx_tri := TauCeti.UpperUnitriangularGroup.isUpperTriangular x
  have hy_tri := TauCeti.UpperUnitriangularGroup.isUpperTriangular y
  have hx01 := unipotentSubgroupExc_entry_zero k hx
  have hy01 := unipotentSubgroupExc_entry_zero k hy
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  have hx10 : ((x : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      k.succ k.castSucc = 0 := hx_tri (Fin.castSucc_lt_succ (i := k))
  have hy10 : ((y : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      k.succ k.castSucc = 0 := hy_tri (Fin.castSucc_lt_succ (i := k))
  have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb2 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have hm_block (c d : Fin 2) :
      ((leviGL2Embed k m : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        (adjIdx k c) (adjIdx k d) = (m : Matrix (Fin 2) (Fin 2) F) c d := by
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp [adjIdx, hne.symm]
  have hxm (l : Fin (n + 1)) (hl : l = k.castSucc ∨ l = k.succ) :
      (((x : GL (Fin (n + 1)) F) * leviGL2Embed k m : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k a) l =
      ((leviGL2Embed k m : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k a) l := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ hne
      (fun r _ hr ↦ by
        rcases hl with rfl | rfl
        · rw [leviGL2Embed_apply]; simp [hr.1, hr.2]
        · rw [leviGL2Embed_apply, ite_eq_right hne.symm]; simp [hr.1, hr.2]) (by simp) (by simp)]
    rcases ha2 with rfl | rfl <;>
      simp [adjIdx, hx01, hx10, TauCeti.UpperUnitriangularGroup.apply_diag]
  have hxm_lt (l : Fin (n + 1)) (hl : l < k.castSucc) :
      (((x : GL (Fin (n + 1)) F) * leviGL2Embed k m : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) (adjIdx k a) l = 0 := by
    rw [Units.val_mul, Matrix.mul_apply]
    have hl0 : l ≠ k.castSucc := hl.ne
    have hl1 : l ≠ k.succ := (hl.trans Fin.castSucc_lt_succ).ne
    rw [Finset.sum_eq_single l (fun r _ hr ↦ by
      rw [leviGL2Embed_apply_of_ne_right k m hl0 hl1, ite_eq_right hr, mul_zero]) (by simp),
      leviGL2Embed_apply_of_ne_right k m hl0 hl1, ite_eq_left rfl, mul_one]
    have hla : l < adjIdx k a := by
      rcases ha2 with rfl | rfl
      · exact hl
      · exact hl.trans Fin.castSucc_lt_succ
    exact hx_tri hla
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add k.castSucc k.succ hne (fun l _ hl ↦ by
    rcases fin_succ_cases_adj k l with hlt | h0 | h1 | hgt
    · rw [hxm_lt l hlt, zero_mul]
    · exact absurd h0 hl.1
    · exact absurd h1 hl.2
    · have hbl : adjIdx k b < l := by
        rcases hb2 with rfl | rfl
        · exact Fin.castSucc_lt_succ.trans hgt
        · exact hgt
      rw [show ((y : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        l (adjIdx k b) = 0 from hy_tri hbl, mul_zero]) (by simp) (by simp)]
  rw [hxm k.castSucc (Or.inl rfl), hxm k.succ (Or.inr rfl)]
  rcases hb2 with rfl | rfl
  · rw [show adjIdx k 0 = k.castSucc from rfl,
      TauCeti.UpperUnitriangularGroup.apply_diag y k.castSucc, hy10,
      mul_one, mul_zero, add_zero]
    exact hm_block a 0
  · rw [show adjIdx k 1 = k.succ from rfl, hy01,
      TauCeti.UpperUnitriangularGroup.apply_diag y k.succ, mul_zero, mul_one, zero_add]
    exact hm_block a 1

private def offBlockMask {n : ℕ} (k : Fin n) (ν : Multiplicative (Fin (n + 1) → ℤ)) :
    Multiplicative (Fin (n + 1) → ℤ) :=
  Multiplicative.ofAdd fun i ↦ if i = k.castSucc ∨ i = k.succ then 0 else Multiplicative.toAdd ν i

private def OffCoweight {n : ℕ} (k : Fin n) : Type :=
  {ν : Multiplicative (Fin (n + 1) → ℤ) //
    Multiplicative.toAdd ν k.castSucc = 0 ∧ Multiplicative.toAdd ν k.succ = 0}

private def joinCoweight {n : ℕ} (k : Fin n) (d : OffCoweight k)
    (ν₂ : Multiplicative (Fin 2 → ℤ)) : Multiplicative (Fin (n + 1) → ℤ) :=
  Multiplicative.ofAdd fun i ↦
    if i = k.castSucc then Multiplicative.toAdd ν₂ 0
    else if i = k.succ then Multiplicative.toAdd ν₂ 1
    else Multiplicative.toAdd d.1 i

private lemma cartanDiag_offCoweight_comm_leviGL2Embed {n : ℕ} (k : Fin n) (π : Fˣ)
    (d : OffCoweight k) (h : GL (Fin 2) F) :
    cartanDiag π d.1 * leviGL2Embed k h = leviGL2Embed k h * cartanDiag π d.1 := by
  ext i j
  simp only [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    leviGL2Embed_apply]
  have hd0 : Multiplicative.toAdd d.1 k.castSucc = 0 := d.2.1
  have hd1 : Multiplicative.toAdd d.1 k.succ = 0 := d.2.2
  split_ifs with hi₀ hj₀ hj₁ hi₁ hj₀' hj₁' hij
  · subst hi₀; subst hj₀; rw [mul_comm]
  · subst hi₀; subst hj₁; simp [hd0, hd1]
  · simp
  · subst hi₁; subst hj₀'; simp [hd0, hd1]
  · subst hi₁; subst hj₁'; rw [mul_comm]
  · simp
  · subst hij; rw [mul_one, one_mul]
  · simp

private lemma cartanDiag_joinCoweight {n : ℕ} (k : Fin n) (π : Fˣ) (d : OffCoweight k)
    (ν₂ : Multiplicative (Fin 2 → ℤ)) :
    cartanDiag π (joinCoweight k d ν₂) =
      cartanDiag π d.1 * leviGL2Embed k (cartanDiag π ν₂) := by
  ext i j
  simp only [Units.val_mul, coe_cartanDiag, Matrix.diagonal_mul, Matrix.diagonal_apply,
    leviGL2Embed_apply, joinCoweight, toAdd_ofAdd]
  have hd0 : Multiplicative.toAdd d.1 k.castSucc = 0 := d.2.1
  have hd1 : Multiplicative.toAdd d.1 k.succ = 0 := d.2.2
  have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  split_ifs with hij hi₀ hi₁ hj₀ hj₁ <;>
    simp_all [hne.symm]

private lemma joinCoweight_swap {n : ℕ} (k : Fin n) (d : OffCoweight k)
    (ν₂ : Multiplicative (Fin 2 → ℤ)) :
    joinCoweight k d (Equiv.swap (0 : Fin 2) 1 • ν₂) =
      Equiv.swap k.castSucc k.succ • joinCoweight k d ν₂ := by
  apply Multiplicative.toAdd.injective; ext i
  simp only [joinCoweight, HeckeCosetModule.perm_smul_multiplicative_apply, toAdd_ofAdd]
  by_cases hi₀ : i = k.castSucc
  · subst hi₀; simp [Equiv.swap_apply_left, (Fin.castSucc_lt_succ (i := k)).ne']
  · by_cases hi₁ : i = k.succ
    · subst hi₁; simp [hi₀, Equiv.swap_apply_right]
    · simp [hi₀, hi₁, Equiv.swap_apply_of_ne_of_ne hi₀ hi₁]

private lemma joinCoweight_offBlockMask {n : ℕ} (k : Fin n)
    (ν : Multiplicative (Fin (n + 1) → ℤ)) :
    joinCoweight k ⟨offBlockMask k ν, by simp [offBlockMask]⟩
        (Multiplicative.ofAdd ![Multiplicative.toAdd ν k.castSucc,
          Multiplicative.toAdd ν k.succ]) = ν := by
  apply Multiplicative.toAdd.injective; ext i
  by_cases hi₀ : i = k.castSucc
  · subst hi₀; simp [joinCoweight]
  · by_cases hi₁ : i = k.succ
    · subst hi₁; simp [joinCoweight, hi₀]
    · simp [joinCoweight, offBlockMask, hi₀, hi₁]

end LeviFiberAlgebraic

section LeviFiberValuative

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma mem_integralSubgroup_gl2_of_exc_mul {n : ℕ} (k : Fin n)
    {x y : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F}
    (hx : x ∈ unipotentSubgroupExc (F := F) k) (hy : y ∈ unipotentSubgroupExc (F := F) k)
    {m : GL (Fin 2) F}
    (hmem : (x : GL (Fin (n + 1)) F) * leviGL2Embed k m * (y : GL (Fin (n + 1)) F) ∈
      integralSubgroup (Fin (n + 1)) 𝒪[F]) :
    m ∈ integralSubgroup (Fin 2) 𝒪[F] := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [← adjIdx_block_mul k hx hy m a b]; exact hmem.1 (adjIdx k a) (adjIdx k b)
  · have hinv : ((x : GL (Fin (n + 1)) F) * leviGL2Embed k m * (y : GL (Fin (n + 1)) F))⁻¹ =
        ((y⁻¹ : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) : GL (Fin (n + 1)) F) *
          leviGL2Embed k m⁻¹ *
          ((x⁻¹ : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) : GL (Fin (n + 1)) F) := by
      simp [map_inv, mul_assoc]
    rw [← adjIdx_block_mul k ((unipotentSubgroupExc k).inv_mem hy)
      ((unipotentSubgroupExc k).inv_mem hx) m⁻¹ a b]
    exact (hinv ▸ hmem.2) (adjIdx k a) (adjIdx k b)

private noncomputable def leviFiberMap {n : ℕ} (k : Fin n) (π : Fˣ) (d : OffCoweight k)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F]))
    (u : unipotentSubgroupExc (F := F) k) :
    HeckeCoset (⊤ : Submonoid (GL (Fin (n + 1)) F)) ⊥ (integralSubgroup (Fin (n + 1)) 𝒪[F]) :=
  HeckeCoset.mk ⊥ (integralSubgroup (Fin (n + 1)) 𝒪[F])
    ⟨(cartanDiag π d.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q.rep : GL (Fin 2) F) *
      ((u : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F) : GL (Fin (n + 1)) F),
      Submonoid.mem_top _⟩

private noncomputable def leviFiberPhi {n : ℕ} (k : Fin n) (π : Fˣ) :
    OffCoweight k ×
      HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F]) ×
      (unipotentSubgroupExc (F := F) k ⧸
        ((integralSubgroup (Fin (n + 1)) 𝒪[F]).subgroupOf
          (TauCeti.upperUnitriangularGroup (Fin (n + 1)) F)).subgroupOf
            (unipotentSubgroupExc (F := F) k)) →
      HeckeCoset (⊤ : Submonoid (GL (Fin (n + 1)) F)) ⊥ (integralSubgroup (Fin (n + 1)) 𝒪[F]) :=
  fun ⟨d, q, x⟩ ↦ Quotient.lift (fun u ↦ leviFiberMap k π d q u) (fun u₁ u₂ hu ↦ by
    change (QuotientGroup.leftRel _) u₁ u₂ at hu
    rw [QuotientGroup.leftRel_apply] at hu
    change ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) ∈
      integralSubgroup (Fin (n + 1)) 𝒪[F] at hu
    dsimp [leviFiberMap]; rw [HeckeCoset.mk_bot_eq_mk_bot]
    have heq : ((cartanDiag π d.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q.rep : GL (Fin 2) F) *
        (u₁ : GL (Fin (n + 1)) F))⁻¹ * ((cartanDiag π d.1 : GL (Fin (n + 1)) F) *
        leviGL2Embed k (q.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F)) =
        ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    exact heq ▸ hu) x

end LeviFiberValuative

section LeviSatakeInvariance

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma iwasawaWeight_leviFiberMap {n : ℕ} (k : Fin n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (d : OffCoweight k)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F]))
    (u : unipotentSubgroupExc (F := F) k) :
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1)) (coweightHom F (n + 1))
        (leviFiberMap k π d q u) =
      joinCoweight k d
        (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) q) := by
  obtain ⟨b₂, hb₂, k₂, hk₂, hq_rep⟩ := exists_iwasawa_upper F 2 (q.rep : GL (Fin 2) F)
  obtain ⟨u', -, hu'_eq⟩ := leviGL2Embed_conj_unipotentSubgroupExc k k₂ u.2
  let d_tri : TauCeti.upperTriangularGroup (Fin (n + 1)) F :=
    TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd d.1 i)
  have hd_coe : (d_tri : GL (Fin (n + 1)) F) = cartanDiag π d.1 :=
    coe_diagonalHom_coweight π d.1
  let b₂_tri : TauCeti.upperTriangularGroup (Fin (n + 1)) F :=
    ⟨leviGL2Embed k b₂, leviGL2Embed_upperTriangular k ⟨b₂, hb₂⟩⟩
  let u'_tri : TauCeti.upperTriangularGroup (Fin (n + 1)) F :=
    ⟨u', by
      rw [TauCeti.UpperTriangularGroup.mem_iff]; intro _ _ hij
      exact TauCeti.UpperUnitriangularGroup.isUpperTriangular u' hij⟩
  have hmul : (cartanDiag π d.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q.rep : GL (Fin 2) F) *
      (u : GL (Fin (n + 1)) F) =
      ((d_tri * b₂_tri * u'_tri : TauCeti.upperTriangularGroup (Fin (n + 1)) F) :
        GL (Fin (n + 1)) F) * leviGL2Embed k k₂ := by
    rw [← hd_coe, hq_rep, map_mul, show (d_tri : GL (Fin (n + 1)) F) *
        (leviGL2Embed k b₂ * leviGL2Embed k k₂) * (u : GL (Fin (n + 1)) F) =
        (d_tri : GL (Fin (n + 1)) F) * leviGL2Embed k b₂ *
          (leviGL2Embed k k₂ * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k k₂)⁻¹) *
          leviGL2Embed k k₂ by group, ← hu'_eq]; rfl
  have hq_wt : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) q =
      coweightHom F 2 ⟨b₂, hb₂⟩ := by
    conv_lhs => rw [← HeckeCoset.mk_rep q]
    exact HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F 2)
      (integralSubgroup_le_ker_coweightHom (F := F) 2) hb₂ hk₂ hq_rep
  rw [leviFiberMap, HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F (n + 1))
    (integralSubgroup_le_ker_coweightHom (F := F) (n + 1))
    (d_tri * b₂_tri * u'_tri).2 (leviGL2Embed_integral k k₂ hk₂) hmul, hq_wt]
  apply Multiplicative.toAdd.injective; ext i
  have hu'_diag : TauCeti.UpperTriangularGroup.diag u'_tri = 1 :=
    TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr u'.2
  change Multiplicative.toAdd (coweightHom F (n + 1) (d_tri * b₂_tri * u'_tri)) i = _
  simp only [map_mul, toAdd_mul, Pi.add_apply]
  rw [coweightHom_apply u'_tri i, hu'_diag, Pi.one_apply, map_one, toAdd_one, add_zero,
    coweightHom_apply d_tri i, TauCeti.UpperTriangularGroup.diag_diagonalHom,
    coweightHom_apply b₂_tri i, joinCoweight, toAdd_ofAdd]
  have hdiag_b2 : TauCeti.UpperTriangularGroup.diag b₂_tri i =
      if i = k.castSucc then TauCeti.UpperTriangularGroup.diag ⟨b₂, hb₂⟩ 0
      else if i = k.succ then TauCeti.UpperTriangularGroup.diag ⟨b₂, hb₂⟩ 1 else 1 := by
    apply Units.ext; rw [TauCeti.UpperTriangularGroup.diag_apply_val]
    change ((leviGL2Embed k b₂ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i i = _
    rw [leviGL2Embed_apply]
    by_cases hi₀ : i = k.castSucc
    · subst hi₀; simp [TauCeti.UpperTriangularGroup.diag_apply_val]
    · by_cases hi₁ : i = k.succ
      · subst hi₁; simp [TauCeti.UpperTriangularGroup.diag_apply_val, hi₀]
      · simp [hi₀, hi₁]
  rw [hdiag_b2, map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
    smul_eq_mul, _root_.mul_one]
  split_ifs with hi₀ hi₁
  · subst hi₀; rw [d.2.1, zero_add, coweightHom_apply ⟨b₂, hb₂⟩ 0]
  · subst hi₁; rw [d.2.2, zero_add, coweightHom_apply ⟨b₂, hb₂⟩ 1]
  · rw [map_one, toAdd_one, add_zero]

private lemma leviFiberPhi_bijective {n : ℕ} (k : Fin n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) : Function.Bijective (leviFiberPhi (F := F) k π) := by
  let K₀ := integralSubgroup (Fin (n + 1)) 𝒪[F]
  let K₂ := integralSubgroup (Fin 2) 𝒪[F]
  refine ⟨fun ⟨d₁, q₁, x₁⟩ ⟨d₂, q₂, x₂⟩ h ↦ ?_, fun z ↦ ?_⟩
  · induction x₁ using Quotient.inductionOn' with
    | h u₁ =>
      induction x₂ using Quotient.inductionOn' with
      | h u₂ =>
        have hwt := congrArg (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1))
          (coweightHom F (n + 1))) h
        change HeckeCosetModule.iwasawaWeight _ _ (leviFiberMap k π d₁ q₁ u₁) =
          HeckeCosetModule.iwasawaWeight _ _ (leviFiberMap k π d₂ q₂ u₂) at hwt
        rw [iwasawaWeight_leviFiberMap k hπ, iwasawaWeight_leviFiberMap k hπ] at hwt
        have hd_eq : d₁ = d₂ := by
          apply Subtype.ext; apply Multiplicative.toAdd.injective; ext i
          by_cases hi₀ : i = k.castSucc
          · subst hi₀; rw [d₁.2.1, d₂.2.1]
          · by_cases hi₁ : i = k.succ
            · subst hi₁; rw [d₁.2.2, d₂.2.2]
            · have hi := congrFun (congrArg Multiplicative.toAdd hwt) i
              simpa [joinCoweight, hi₀, hi₁] using hi
        subst hd_eq
        have hmk : HeckeCoset.mk ⊥ K₀ ⟨leviGL2Embed k (q₁.rep : GL (Fin 2) F) *
            (u₁ : GL (Fin (n + 1)) F), Submonoid.mem_top _⟩ =
            HeckeCoset.mk ⊥ K₀ ⟨leviGL2Embed k (q₂.rep : GL (Fin 2) F) *
            (u₂ : GL (Fin (n + 1)) F), Submonoid.mem_top _⟩ := by
          have h' := h
          change HeckeCoset.mk ⊥ K₀ _ = HeckeCoset.mk ⊥ K₀ _ at h'
          rw [HeckeCoset.mk_bot_eq_mk_bot] at h' ⊢
          rwa [show ((leviGL2Embed k (q₁.rep : GL (Fin 2) F) * (u₁ : GL (Fin (n + 1)) F))⁻¹ *
            (leviGL2Embed k (q₂.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F))) =
            ((cartanDiag π d₁.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q₁.rep : GL (Fin 2) F) *
              (u₁ : GL (Fin (n + 1)) F))⁻¹ * ((cartanDiag π d₁.1 : GL (Fin (n + 1)) F) *
              leviGL2Embed k (q₂.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F)) by group]
        rw [HeckeCoset.mk_bot_eq_mk_bot] at hmk
        have hq_mem : (q₁.rep : GL (Fin 2) F)⁻¹ * (q₂.rep : GL (Fin 2) F) ∈ K₂ := by
          have hre : ((leviGL2Embed k (q₁.rep : GL (Fin 2) F) * (u₁ : GL (Fin (n + 1)) F))⁻¹ *
              (leviGL2Embed k (q₂.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F))) =
              ((u₁⁻¹ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) *
                leviGL2Embed k ((q₁.rep : GL (Fin 2) F)⁻¹ * (q₂.rep : GL (Fin 2) F)) *
                ((u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) := by
            simp [map_mul, map_inv, mul_assoc]
          exact mem_integralSubgroup_gl2_of_exc_mul k
            ((unipotentSubgroupExc k).inv_mem u₁.2) u₂.2 (hre ▸ hmk)
        have hq_eq : q₁ = q₂ := by
          rw [← HeckeCoset.mk_rep q₁, ← HeckeCoset.mk_rep q₂, HeckeCoset.mk_bot_eq_mk_bot]
          exact hq_mem
        subst hq_eq
        have hu_mem : u₁⁻¹ * u₂ ∈
            (K₀.subgroupOf (TauCeti.upperUnitriangularGroup (Fin (n + 1)) F)).subgroupOf
              (unipotentSubgroupExc (F := F) k) := by
          change ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) ∈ K₀
          rwa [show ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) =
            (leviGL2Embed k (q₁.rep : GL (Fin 2) F) * (u₁ : GL (Fin (n + 1)) F))⁻¹ *
              (leviGL2Embed k (q₁.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F)) by
            simp [mul_assoc]]
        exact congrArg (fun x ↦ (d₁, q₁, x)) (QuotientGroup.eq.mpr hu_mem)
  · obtain ⟨u₀, hz_eq⟩ :=
      (NumberTheory.HyperbolaSatakeProth.exists_cartanDiag_mul_upperUnitriangular_rep hπ z _).mp
        rfl
    set ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1))
      (coweightHom F (n + 1)) z
    let d : OffCoweight k := ⟨offBlockMask k ν, by simp [offBlockMask]⟩
    let ν₂ : Multiplicative (Fin 2 → ℤ) :=
      Multiplicative.ofAdd ![Multiplicative.toAdd ν k.castSucc, Multiplicative.toAdd ν k.succ]
    let c : F := ((u₀ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      k.castSucc k.succ
    let u₁ : unipotentSubgroupExc (F := F) k :=
      ⟨upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) (-c) * u₀,
        upperTransvectionUnit_adj_mul_mem_unipotentSubgroupExc k u₀⟩
    have hu₀_eq : (u₀ : GL (Fin (n + 1)) F) =
        leviGL2Embed k ((upperTransvectionUnit (n := 2) Fin.zero_lt_one c :
            TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) *
          (u₁ : GL (Fin (n + 1)) F) := by
      rw [leviGL2Embed_transvection]
      have hmul_u : upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) c *
          (upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) (-c) * u₀) = u₀ := by
        rw [← mul_assoc, upperTransvectionUnit_mul, add_neg_cancel]
        have hz : upperTransvectionUnit (Fin.castSucc_lt_succ (i := k)) (0 : F) = 1 := by
          apply Subtype.ext; apply Units.ext
          rw [coe_upperTransvectionUnit, Matrix.transvection_zero]
          rfl
        rw [hz, one_mul]
      exact congrArg (fun x : TauCeti.upperUnitriangularGroup (Fin (n + 1)) F ↦
        (x : GL (Fin (n + 1)) F)) hmul_u.symm
    let h₂ : GL (Fin 2) F := (cartanDiag π ν₂ : GL (Fin 2) F) *
      ((upperTransvectionUnit (n := 2) Fin.zero_lt_one c :
        TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F)
    let q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₂ :=
      HeckeCoset.mk ⊥ K₂ ⟨h₂, Submonoid.mem_top h₂⟩
    let k₂ : GL (Fin 2) F := (q.rep : GL (Fin 2) F)⁻¹ * h₂
    have hk₂_mem : k₂ ∈ K₂ := HeckeCoset.inv_rep_mul_mem ⟨h₂, Submonoid.mem_top h₂⟩
    obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := leviGL2Embed_conj_unipotentSubgroupExc k k₂ u₁.2
    refine ⟨⟨d, q, QuotientGroup.mk ⟨u₂, hu₂_mem⟩⟩, ?_⟩
    change leviFiberMap k π d q ⟨u₂, hu₂_mem⟩ = z
    rw [leviFiberMap, hz_eq, HeckeCoset.mk_bot_eq_mk_bot]
    have hprod : (cartanDiag π d.1 : GL (Fin (n + 1)) F) *
        leviGL2Embed k (q.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F) =
        ((cartanDiag π ν : GL (Fin (n + 1)) F) * (u₀ : GL (Fin (n + 1)) F)) *
          (leviGL2Embed k k₂)⁻¹ := by
      have hν : ν = joinCoweight k d ν₂ := (joinCoweight_offBlockMask k ν).symm
      let t₂ : GL (Fin 2) F := ((upperTransvectionUnit (n := 2) Fin.zero_lt_one c :
        TauCeti.upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F)
      have hq2 : leviGL2Embed k (q.rep : GL (Fin 2) F) * leviGL2Embed k k₂ =
          leviGL2Embed k (cartanDiag π ν₂ : GL (Fin 2) F) * leviGL2Embed k t₂ := by
        rw [← map_mul, show (q.rep : GL (Fin 2) F) * k₂ =
          (cartanDiag π ν₂ : GL (Fin 2) F) * t₂ by simp [k₂, h₂, t₂], map_mul]
      calc (cartanDiag π d.1 : GL (Fin (n + 1)) F) *
            leviGL2Embed k (q.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F)
          = (cartanDiag π d.1 : GL (Fin (n + 1)) F) *
              ((leviGL2Embed k (q.rep : GL (Fin 2) F) * leviGL2Embed k k₂) *
                (u₁ : GL (Fin (n + 1)) F)) * (leviGL2Embed k k₂)⁻¹ := by
            rw [hu₂_eq]; group
        _ = (cartanDiag π d.1 : GL (Fin (n + 1)) F) *
              (leviGL2Embed k (cartanDiag π ν₂) *
                (leviGL2Embed k t₂ * (u₁ : GL (Fin (n + 1)) F))) *
              (leviGL2Embed k k₂)⁻¹ := by
            rw [hq2, mul_assoc (leviGL2Embed k (cartanDiag π ν₂))]
        _ = ((cartanDiag π ν : GL (Fin (n + 1)) F) * (u₀ : GL (Fin (n + 1)) F)) *
              (leviGL2Embed k k₂)⁻¹ := by
            rw [← hu₀_eq, ← mul_assoc (cartanDiag π d.1 : _), ← cartanDiag_joinCoweight, ← hν]
    have hinv : ((cartanDiag π d.1 : GL (Fin (n + 1)) F) *
          leviGL2Embed k (q.rep : GL (Fin 2) F) * (u₂ : GL (Fin (n + 1)) F))⁻¹ *
        ((cartanDiag π ν : GL (Fin (n + 1)) F) * (u₀ : GL (Fin (n + 1)) F)) =
        leviGL2Embed k k₂ := by rw [hprod]; group
    exact hinv ▸ leviGL2Embed_integral k k₂ hk₂_mem

private lemma leviFiber_ncard_conj_eq {n : ℕ} (k : Fin n) (π : Fˣ)
    (g : (⊤ : Submonoid (GL (Fin (n + 1)) F))) (d : OffCoweight k)
    {q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F])}
    {μ : HeckeCosetModule.DominantCoweight 2}
    (hq : q ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
      ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩ 1) :
    {x | leviFiberPhi (F := F) k π (d, q, x) ∈
        HeckeCoset.smulOrbit (integralSubgroup (Fin (n + 1)) 𝒪[F]) g 1}.ncard =
      {x | leviFiberPhi (F := F) k π (d, HeckeCoset.mk ⊥ (integralSubgroup (Fin 2) 𝒪[F])
        ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩, x) ∈
        HeckeCoset.smulOrbit (integralSubgroup (Fin (n + 1)) 𝒪[F]) g 1}.ncard := by
  let K₀ := integralSubgroup (Fin (n + 1)) 𝒪[F]
  let K₂ := integralSubgroup (Fin 2) 𝒪[F]
  let q₀ := HeckeCoset.mk ⊥ K₂ ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩
  have hq_mem : (q.rep : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π μ.val : GL (Fin 2) F) K₂ K₂ := by
    have hq' := hq
    rw [← HeckeCoset.mk_rep q, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one,
      one_mul] at hq'
    exact hq'
  obtain ⟨a, ha, b, hb, hq_eq⟩ := DoubleCoset.mem_doubleCoset.mp hq_mem
  have hk₀ : (cartanDiag π μ.val : GL (Fin 2) F)⁻¹ * (q₀.rep : GL (Fin 2) F) ∈ K₂ := by
    have hmem := HeckeCoset.inv_rep_mul_mem (H := K₂)
      (⟨cartanDiag π μ.val, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin 2) F)))
    exact (show ((q₀.rep : GL (Fin 2) F)⁻¹ * cartanDiag π μ.val)⁻¹ =
      (cartanDiag π μ.val)⁻¹ * (q₀.rep : GL (Fin 2) F) by group) ▸ K₂.inv_mem hmem
  let k₁ : GL (Fin 2) F := a
  have hk₁ : k₁ ∈ K₂ := ha
  let k₂ : GL (Fin 2) F := (q.rep : GL (Fin 2) F)⁻¹ * (k₁ * (q₀.rep : GL (Fin 2) F))
  have hk₂ : k₂ ∈ K₂ := by
    have hk₂_eq : k₂ = b⁻¹ * ((cartanDiag π μ.val : GL (Fin 2) F)⁻¹ * (q₀.rep : GL (Fin 2) F)) := by
      simp only [k₂, k₁, hq_eq]; group
    rw [hk₂_eq]; exact K₂.mul_mem (K₂.inv_mem hb) hk₀
  let U := TauCeti.upperUnitriangularGroup (Fin (n + 1)) F
  let U₀ := (K₀.subgroupOf U).subgroupOf (unipotentSubgroupExc (F := F) k)
  let conjU (h : GL (Fin 2) F) (u : unipotentSubgroupExc (F := F) k) :
      unipotentSubgroupExc (F := F) k :=
    let res := leviGL2Embed_conj_unipotentSubgroupExc k h u.2
    ⟨res.choose, res.choose_spec.1⟩
  have hconjU_coe (h : GL (Fin 2) F) (u : unipotentSubgroupExc (F := F) k) :
      ((conjU h u : U) : GL (Fin (n + 1)) F) =
        leviGL2Embed k h * (u : GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹ :=
    (leviGL2Embed_conj_unipotentSubgroupExc k h u.2).choose_spec.2
  have hconj_well (h : GL (Fin 2) F) (hh : h ∈ K₂) (u₁ u₂ : unipotentSubgroupExc (F := F) k)
      (hu : u₁⁻¹ * u₂ ∈ U₀) : (conjU h u₁)⁻¹ * conjU h u₂ ∈ U₀ := by
    change ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) ∈ K₀ at hu
    change (((conjU h u₁)⁻¹ * conjU h u₂ : unipotentSubgroupExc (F := F) k) :
      GL (Fin (n + 1)) F) ∈ K₀
    have heq : (((conjU h u₁)⁻¹ * conjU h u₂ : unipotentSubgroupExc (F := F) k) :
        GL (Fin (n + 1)) F) =
        leviGL2Embed k h * ((u₁⁻¹ * u₂ : unipotentSubgroupExc (F := F) k) :
          GL (Fin (n + 1)) F) * (leviGL2Embed k h)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hconjU_coe]; group
    rw [heq]
    exact K₀.mul_mem (K₀.mul_mem (leviGL2Embed_integral k h hh) hu)
      (K₀.inv_mem (leviGL2Embed_integral k h hh))
  let φ (h : GL (Fin 2) F) (hh : h ∈ K₂) : unipotentSubgroupExc (F := F) k ⧸ U₀ →
      unipotentSubgroupExc (F := F) k ⧸ U₀ :=
    Quotient.lift (fun u ↦ QuotientGroup.mk (conjU h u))
      (fun u₁ u₂ hu ↦ QuotientGroup.eq.mpr
        (hconj_well h hh u₁ u₂ (QuotientGroup.leftRel_apply.mp hu)))
  have hφ_inv (h : GL (Fin 2) F) (hh : h ∈ K₂) (x) :
      φ h⁻¹ (K₂.inv_mem hh) (φ h hh x) = x := by
    induction x using Quotient.inductionOn' with
    | h u =>
      apply QuotientGroup.eq.mpr
      change (((conjU h⁻¹ (conjU h u))⁻¹ * u :
        unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) ∈ K₀
      have heq : (((conjU h⁻¹ (conjU h u))⁻¹ * u :
          unipotentSubgroupExc (F := F) k) : GL (Fin (n + 1)) F) = 1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hconjU_coe, map_inv]; group
      rw [heq]; exact K₀.one_mem
  have hmap_orb (x : unipotentSubgroupExc (F := F) k ⧸ U₀) :
      leviFiberPhi (F := F) k π (d, q₀, x) ∈ HeckeCoset.smulOrbit K₀ g 1 ↔
        leviFiberPhi (F := F) k π (d, q, φ k₂ hk₂ x) ∈ HeckeCoset.smulOrbit K₀ g 1 := by
    induction x using Quotient.inductionOn' with
    | h u =>
      change leviFiberMap k π d q₀ u ∈ HeckeCoset.smulOrbit K₀ g 1 ↔
        leviFiberMap k π d q (conjU k₂ u) ∈ HeckeCoset.smulOrbit K₀ g 1
      rw [leviFiberMap, leviFiberMap, HeckeCoset.mk_bot_mem_smulOrbit_iff,
        HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul, one_mul]
      have hrel : (cartanDiag π d.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q.rep : GL (Fin 2) F) *
          ((conjU k₂ u : U) : GL (Fin (n + 1)) F) =
          leviGL2Embed k k₁ * ((cartanDiag π d.1 : GL (Fin (n + 1)) F) *
            leviGL2Embed k (q₀.rep : GL (Fin 2) F) * (u : GL (Fin (n + 1)) F)) *
            (leviGL2Embed k k₂)⁻¹ := by
        rw [hconjU_coe, ← mul_assoc, ← mul_assoc, mul_assoc (cartanDiag π d.1 : _),
          ← map_mul, show (q.rep : GL (Fin 2) F) * k₂ = k₁ * (q₀.rep : GL (Fin 2) F) by
            simp [k₂], map_mul, ← mul_assoc (cartanDiag π d.1 : _),
          cartanDiag_offCoweight_comm_leviGL2Embed]
        group
      rw [hrel]
      have hK1 := leviGL2Embed_integral k k₁ hk₁
      have hK2 := leviGL2Embed_integral k k₂ hk₂
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨a₁, ha₁, b₁, hb₁, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        change (cartanDiag π d.1 : GL (Fin (n + 1)) F) * leviGL2Embed k (q₀.rep : GL (Fin 2) F) *
          (u : GL (Fin (n + 1)) F) = a₁ * (g : GL (Fin (n + 1)) F) * b₁ at h
        refine DoubleCoset.mem_doubleCoset.mpr ⟨leviGL2Embed k k₁ * a₁, K₀.mul_mem hK1 ha₁,
          b₁ * (leviGL2Embed k k₂)⁻¹, K₀.mul_mem hb₁ (K₀.inv_mem hK2), ?_⟩
        rw [h]; group
      · obtain ⟨a₁, ha₁, b₁, hb₁, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        change leviGL2Embed k k₁ * ((cartanDiag π d.1 : GL (Fin (n + 1)) F) *
            leviGL2Embed k (q₀.rep : GL (Fin 2) F) * (u : GL (Fin (n + 1)) F)) *
            (leviGL2Embed k k₂)⁻¹ = a₁ * (g : GL (Fin (n + 1)) F) * b₁ at h
        refine DoubleCoset.mem_doubleCoset.mpr ⟨(leviGL2Embed k k₁)⁻¹ * a₁,
          K₀.mul_mem (K₀.inv_mem hK1) ha₁, b₁ * leviGL2Embed k k₂, K₀.mul_mem hb₁ hK2, ?_⟩
        have hrhs : (leviGL2Embed k k₁)⁻¹ * a₁ * (g : GL (Fin (n + 1)) F) *
            (b₁ * leviGL2Embed k k₂) =
            (leviGL2Embed k k₁)⁻¹ * (a₁ * (g : GL (Fin (n + 1)) F) * b₁) *
              leviGL2Embed k k₂ := by group
        rw [hrhs, ← h]; group
  have hφ_right (y : unipotentSubgroupExc (F := F) k ⧸ U₀) :
      φ k₂ hk₂ (φ k₂⁻¹ (K₂.inv_mem hk₂) y) = y := by
    simpa [inv_inv] using hφ_inv k₂⁻¹ (K₂.inv_mem hk₂) y
  exact (Set.ncard_congr (fun x _ ↦ φ k₂ hk₂ x) (fun x hx ↦ (hmap_orb x).mp hx)
    (fun x₁ x₂ _ _ h ↦ by simpa [hφ_inv] using congrArg (φ k₂⁻¹ (K₂.inv_mem hk₂)) h)
    (fun y hy ↦ ⟨φ k₂⁻¹ (K₂.inv_mem hk₂) y,
      (hmap_orb _).mpr (by rw [hφ_right]; exact hy), hφ_right y⟩)).symm

private noncomputable def cartanDecompOf {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F])) :
    HeckeCosetModule.DominantCoweight 2 :=
  (exists_cartan_decomp hπ (q.rep : GL (Fin 2) F)).choose

private lemma mem_smulOrbit_cartanDecompOf {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F])) :
    q ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
      ⟨cartanDiag π (cartanDecompOf hπ q).val, Submonoid.mem_top _⟩ 1 := by
  have hspec : (q.rep : GL (Fin 2) F) ∈ DoubleCoset.doubleCoset
      (cartanDiag π (cartanDecompOf hπ q).val : GL (Fin 2) F)
      (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F]) :=
    (exists_cartan_decomp hπ (q.rep : GL (Fin 2) F)).choose_spec
  have hmem := (HeckeCoset.mk_bot_mem_smulOrbit_iff (H := integralSubgroup (Fin 2) 𝒪[F])
    (g := ⟨cartanDiag π (cartanDecompOf hπ q).val, Submonoid.mem_top _⟩) (ξ := q.rep) (w := 1)).mpr
    (by simpa using hspec)
  rwa [HeckeCoset.mk_rep] at hmem

private lemma iwasawaWeight_leviFiberPhi {n : ℕ} (k : Fin n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (d : OffCoweight k)
    (q : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ (integralSubgroup (Fin 2) 𝒪[F]))
    (x : unipotentSubgroupExc (F := F) k ⧸
      ((integralSubgroup (Fin (n + 1)) 𝒪[F]).subgroupOf
        (TauCeti.upperUnitriangularGroup (Fin (n + 1)) F)).subgroupOf
          (unipotentSubgroupExc (F := F) k)) :
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1)) (coweightHom F (n + 1))
        (leviFiberPhi (F := F) k π (d, q, x)) =
      joinCoweight k d
        (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) q) := by
  induction x using Quotient.inductionOn' with
  | h u => exact iwasawaWeight_leviFiberMap k hπ d q u

private lemma leviFiber_filter_card_eq {n : ℕ} (k : Fin n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : (⊤ : Submonoid (GL (Fin (n + 1)) F)))
    (d : OffCoweight k) (M : Finset (HeckeCosetModule.DominantCoweight 2))
    (α : Multiplicative (Fin 2 → ℤ))
    (hsub : ∀ z ∈ (HeckeCoset.smulOrbit (integralSubgroup (Fin (n + 1)) 𝒪[F]) g 1).filter
        (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1))
          (coweightHom F (n + 1)) z = joinCoweight k d α),
      cartanDecompOf hπ ((Equiv.ofBijective (leviFiberPhi (F := F) k π)
        (leviFiberPhi_bijective k hπ)).symm z).2.1 ∈ M) :
    ((HeckeCoset.smulOrbit (integralSubgroup (Fin (n + 1)) 𝒪[F]) g 1).filter fun z ↦
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1))
          (coweightHom F (n + 1)) z = joinCoweight k d α).card =
      ∑ μ ∈ M,
        {x | leviFiberPhi (F := F) k π (d, HeckeCoset.mk ⊥ (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩, x) ∈
            HeckeCoset.smulOrbit (integralSubgroup (Fin (n + 1)) 𝒪[F]) g 1}.ncard *
          ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
            ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩ 1).filter fun q ↦
            HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
              (coweightHom F 2) q = α).card := by
  classical
  let K₀ := integralSubgroup (Fin (n + 1)) 𝒪[F]
  let K₂ := integralSubgroup (Fin 2) 𝒪[F]
  have hΦ_bij := leviFiberPhi_bijective (F := F) k hπ
  let eΦ := Equiv.ofBijective (leviFiberPhi (F := F) k π) hΦ_bij
  let Sα := (HeckeCoset.smulOrbit K₀ g 1).filter fun z ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1)) (coweightHom F (n + 1)) z =
      joinCoweight k d α
  have hpre (z) (hz : z ∈ Sα) :
      (eΦ.symm z).1 = d ∧
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
          (eΦ.symm z).2.1 = α := by
    have hz_e : leviFiberPhi (F := F) k π (eΦ.symm z) = z := eΦ.apply_symm_apply z
    have hwt := congrArg (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1))
      (coweightHom F (n + 1))) hz_e
    rw [iwasawaWeight_leviFiberPhi k hπ, (Finset.mem_filter.mp hz).2] at hwt
    refine ⟨Subtype.ext (Multiplicative.toAdd.injective (funext fun i ↦ ?_)),
      Multiplicative.toAdd.injective (funext fun a ↦ ?_)⟩
    · by_cases hi₀ : i = k.castSucc
      · subst hi₀; rw [(eΦ.symm z).1.2.1, d.2.1]
      · by_cases hi₁ : i = k.succ
        · subst hi₁; rw [(eΦ.symm z).1.2.2, d.2.2]
        · simpa [joinCoweight, hi₀, hi₁] using congrFun (congrArg Multiplicative.toAdd hwt) i
    · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha with rfl | rfl
      · simpa [joinCoweight] using congrFun (congrArg Multiplicative.toAdd hwt) k.castSucc
      · simpa [joinCoweight, Fin.castSucc_lt_succ.ne'] using
          congrFun (congrArg Multiplicative.toAdd hwt) k.succ
  change Sα.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z ↦ cartanDecompOf hπ (eΦ.symm z).2.1)
    (t := M) hsub]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  let Sαμ := Sα.filter fun z ↦ cartanDecompOf hπ (eΦ.symm z).2.1 = μ
  let Q₂ := (HeckeCoset.smulOrbit K₂ ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩ 1).filter fun q ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) q = α
  have hq_sub : ∀ z ∈ Sαμ, (eΦ.symm z).2.1 ∈ Q₂ := fun z hz ↦ by
    obtain ⟨hzS, hμz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr
      ⟨hμz ▸ mem_smulOrbit_cartanDecompOf hπ (eΦ.symm z).2.1, (hpre z hzS).2⟩
  change Sαμ.card = _ * Q₂.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z ↦ (eΦ.symm z).2.1) (t := Q₂) hq_sub,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← leviFiber_ncard_conj_eq k π g d (Finset.mem_filter.mp hq).1]
  have hfib_fin :
      {x | leviFiberPhi (F := F) k π (d, q, x) ∈ HeckeCoset.smulOrbit K₀ g 1}.Finite :=
    (HeckeCoset.smulOrbit K₀ g 1).finite_toSet.preimage fun _ _ _ _ h ↦
      congrArg (fun t ↦ t.2.2) (hΦ_bij.1 h)
  rw [Set.ncard_eq_toFinset_card _ hfib_fin]
  refine Finset.card_bij (fun z _ ↦ (eΦ.symm z).2.2) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
    (fun x hx ↦ ?_)
  · obtain ⟨hzSμ, hqz⟩ := Finset.mem_filter.mp hz
    have hzS := (Finset.mem_filter.mp hzSμ).1
    rw [Set.Finite.mem_toFinset]
    change leviFiberPhi (F := F) k π (d, q, (eΦ.symm z).2.2) ∈ HeckeCoset.smulOrbit K₀ g 1
    rw [← (hpre z hzS).1, ← hqz, show ((eΦ.symm z).1, (eΦ.symm z).2.1, (eΦ.symm z).2.2) =
      eΦ.symm z from rfl]
    change eΦ (eΦ.symm z) ∈ HeckeCoset.smulOrbit K₀ g 1
    rw [eΦ.apply_symm_apply z]
    exact (Finset.mem_filter.mp hzS).1
  · obtain ⟨hz₁Sμ, hqz₁⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hz₂Sμ, hqz₂⟩ := Finset.mem_filter.mp hz₂
    exact eΦ.symm.injective (Prod.ext ((hpre z₁ (Finset.mem_filter.mp hz₁Sμ).1).1.trans
      (hpre z₂ (Finset.mem_filter.mp hz₂Sμ).1).1.symm) (Prod.ext (hqz₁.trans hqz₂.symm) h))
  · rw [Set.Finite.mem_toFinset] at hx
    refine ⟨leviFiberPhi (F := F) k π (d, q, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [iwasawaWeight_leviFiberPhi k hπ, (Finset.mem_filter.mp hq).2]
    · have hs := eΦ.symm_apply_apply (d, q, x)
      rw [show (eΦ.symm (leviFiberPhi (F := F) k π (d, q, x))).2.1 = q from
        congrArg (fun t ↦ t.2.1) hs]
      have hm1 := (Finset.mem_filter.mp hq).1
      have hm2 := (exists_cartan_decomp hπ (q.rep : GL (Fin 2) F)).choose_spec
      rw [← HeckeCoset.mk_rep q, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one,
        inv_one, one_mul] at hm1
      exact (cartan_eq_iff hπ).mp
        ((DoubleCoset.doubleCoset_eq_of_mem hm2).symm.trans (DoubleCoset.doubleCoset_eq_of_mem hm1))
    · exact congrArg (fun t ↦ t.2.1) (eΦ.symm_apply_apply (d, q, x))
    · exact congrArg (fun t ↦ t.2.2) (eΦ.symm_apply_apply (d, q, x))

/-- Adjacent-transposition swap invariance of the combinatorial `GL_{n + 1}(F)` Satake transform
on a single double-coset basis element `single ℂ (HeckeCoset.mk K₀ K₀ g) 1`, swapping
`k.castSucc` and `k.succ`. -/
theorem glSatakeTransform_single_coeff_swap_eq {n : ℕ} (k : Fin n)
    (g : (⊤ : Submonoid (GL (Fin (n + 1)) F))) (ν : Multiplicative (Fin (n + 1) → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F (n + 1))
        (integralSubgroup_le_ker_coweightHom (F := F) (n + 1)) (modularHalfChar F (n + 1))
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin (n + 1)) 𝒪[F])
          (integralSubgroup (Fin (n + 1)) 𝒪[F]) g) 1)).coeff
        (Equiv.swap k.castSucc k.succ • ν) =
      (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F (n + 1))
        (integralSubgroup_le_ker_coweightHom (F := F) (n + 1)) (modularHalfChar F (n + 1))
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin (n + 1)) 𝒪[F])
          (integralSubgroup (Fin (n + 1)) 𝒪[F]) g) 1)).coeff ν := by
  classical
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let K₀ := integralSubgroup (Fin (n + 1)) 𝒪[F]
  let K₂ := integralSubgroup (Fin 2) 𝒪[F]
  let eΦ := Equiv.ofBijective (leviFiberPhi (F := F) k π) (leviFiberPhi_bijective (F := F) k hπ)
  let d : OffCoweight k := ⟨offBlockMask k ν, by simp [offBlockMask]⟩
  let ν₂ : Multiplicative (Fin 2 → ℤ) :=
    Multiplicative.ofAdd ![Multiplicative.toAdd ν k.castSucc, Multiplicative.toAdd ν k.succ]
  have hν_join : joinCoweight k d ν₂ = ν := joinCoweight_offBlockMask k ν
  have hνs_join : joinCoweight k d (Equiv.swap (0 : Fin 2) 1 • ν₂) =
      Equiv.swap k.castSucc k.succ • ν := by
    rw [joinCoweight_swap, hν_join]
  let S₀ := (HeckeCoset.smulOrbit K₀ g 1).filter fun z ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1)) (coweightHom F (n + 1)) z = ν
  let Ss := (HeckeCoset.smulOrbit K₀ g 1).filter fun z ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F (n + 1)) (coweightHom F (n + 1)) z =
      Equiv.swap k.castSucc k.succ • ν
  let M : Finset (HeckeCosetModule.DominantCoweight 2) :=
    (S₀ ∪ Ss).image (fun z ↦ cartanDecompOf hπ (eΦ.symm z).2.1)
  let N (μ : HeckeCosetModule.DominantCoweight 2) : ℕ :=
    {x | leviFiberPhi (F := F) k π (d, HeckeCoset.mk ⊥ K₂
        ⟨cartanDiag π μ.val, Submonoid.mem_top _⟩, x) ∈
      HeckeCoset.smulOrbit K₀ g 1}.ncard
  have hS₀_card := leviFiber_filter_card_eq k hπ g d M ν₂ fun z hz ↦ by
    have hz' : z ∈ S₀ := by simpa [S₀, hν_join] using hz
    exact Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hz', rfl⟩
  have hSs_card := leviFiber_filter_card_eq k hπ g d M (Equiv.swap (0 : Fin 2) 1 • ν₂) fun z hz ↦ by
    have hz' : z ∈ Ss := by simpa [Ss, hνs_join] using hz
    exact Finset.mem_image.mpr ⟨z, Finset.mem_union_right _ hz', rfl⟩
  rw [hν_join] at hS₀_card; rw [hνs_join] at hSs_card
  rw [satakeTransform_single_coeff_eq, satakeTransform_single_coeff_eq]
  change (Ss.card : ℂ) * (modularHalfChar F (n + 1) (Equiv.swap k.castSucc k.succ • ν) : ℂ) =
    (S₀.card : ℂ) * (modularHalfChar F (n + 1) ν : ℂ)
  rw [hSs_card, hS₀_card]; push_cast
  let ratio : ℂ := (modularHalfChar F (n + 1) ν : ℂ) / (modularHalfChar F 2 ν₂ : ℂ)
  have hrat_ν : (modularHalfChar F (n + 1) ν : ℂ) = ratio * (modularHalfChar F 2 ν₂ : ℂ) :=
    (div_mul_cancel₀ _ (Units.ne_zero _)).symm
  have hrat_s : (modularHalfChar F (n + 1) (Equiv.swap k.castSucc k.succ • ν) : ℂ) =
      ratio * (modularHalfChar F 2 (Equiv.swap (0 : Fin 2) 1 • ν₂) : ℂ) := by
    have hsr_ne : ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
    have hdiff_n : (modularHalfChar F (n + 1) (Equiv.swap k.castSucc k.succ • ν) : ℂ) =
        (modularHalfChar F (n + 1) ν : ℂ) *
          ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^
            (-(2 * (Multiplicative.toAdd ν k.succ - Multiplicative.toAdd ν k.castSucc)))) := by
      rw [modularHalfChar_apply, modularHalfChar_apply, ← zpow_add₀ hsr_ne]
      congr 1; linarith [adjacent_swap_exp_diff k ν]
    have hdiff_2 : (modularHalfChar F 2 (Equiv.swap (0 : Fin 2) 1 • ν₂) : ℂ) =
        (modularHalfChar F 2 ν₂ : ℂ) *
          ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^
            (-(2 * (Multiplicative.toAdd ν k.succ - Multiplicative.toAdd ν k.castSucc)))) := by
      rw [modularHalfChar_apply, modularHalfChar_apply, ← zpow_add₀ hsr_ne]
      congr 1
      have h2 := adjacent_swap_exp_diff (0 : Fin 1) ν₂
      have h0s : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h1s : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      rw [h0s, h1s] at h2
      have hv0 : Multiplicative.toAdd ν₂ 0 = Multiplicative.toAdd ν k.castSucc := by simp [ν₂]
      have hv1 : Multiplicative.toAdd ν₂ 1 = Multiplicative.toAdd ν k.succ := by simp [ν₂]
      linarith [h2, hv0, hv1]
    dsimp only [ratio]; rw [hdiff_n, hdiff_2]
    field_simp [Units.ne_zero (modularHalfChar F 2 ν₂)]
  rw [hrat_s, hrat_ν, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hgl2 := gl2_satake_swap_coeff_eq hπ μ ν₂
  rw [satakeTransform_single_coeff_eq, satakeTransform_single_coeff_eq] at hgl2
  calc (N μ : ℂ) * (Finset.filter _ _).card *
        (ratio * (modularHalfChar F 2 (Equiv.swap (0 : Fin 2) 1 • ν₂) : ℂ))
      = (N μ : ℂ) * ratio * ((Finset.filter _ _).card *
          (modularHalfChar F 2 (Equiv.swap (0 : Fin 2) 1 • ν₂) : ℂ)) := by ring
    _ = (N μ : ℂ) * ratio * ((Finset.filter _ _).card * (modularHalfChar F 2 ν₂ : ℂ)) := by
        rw [hgl2]
    _ = _ := by ring

/-! ### 3. Weyl-Group Invariance of the Combinatorial Satake Transform -/

/-- **Weyl-group (`Equiv.Perm (Fin n)`) invariance** of the combinatorial `GL_n(F)` Satake
transform: for every `f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ`,
`satakeTransform ... (modularHalfChar F n) f` lies in `HeckeCosetModule.wInvariantSubalgebra`. -/
theorem glSatakeTransform_mem_wInvariantSubalgebra {n : ℕ}
    (f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) f ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) := by
  let W_sub := HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
    (Multiplicative (Fin n → ℤ))
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [map_zero]; exact W_sub.zero_mem
  | hadd f₁ f₂ h₁ h₂ => rw [map_add]; exact W_sub.add_mem h₁ h₂
  | hsingle D r =>
    rw [← HeckeCosetModule.smul_single_one ℂ D r, AlgHom.map_smul_of_tower]
    refine W_sub.smul_mem ?_ r
    refine HeckeCoset.induction
      (motive := fun D ↦ HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ D 1) ∈ W_sub)
      (fun g ↦ ?_) D
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]
    cases n with
    | zero => intro w ν; rw [Subsingleton.elim w 1, one_smul]
    | succ m =>
      intro w
      have hw : w ∈ Submonoid.closure (Set.range fun k : Fin m ↦ Equiv.swap k.castSucc k.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hw using Submonoid.closure_induction with
      | mem s hs =>
        obtain ⟨k, rfl⟩ := hs
        intro ν; exact glSatakeTransform_single_coeff_swap_eq k g ν
      | one => intro ν; rw [one_smul]
      | mul w₁ w₂ _ _ ih₁ ih₂ => intro ν; rw [mul_smul, ih₁ (w₂ • ν), ih₂ ν]

/-- Every double-coset generator `[D]` maps into the `Equiv.Perm (Fin n)`-invariant subalgebra
under the combinatorial `GL_n(F)` Satake transform. -/
theorem satakeTransform_doubleCoset_mem_wInvariantSubalgebra {n : ℕ}
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ D 1) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  glSatakeTransform_mem_wInvariantSubalgebra (HeckeCosetModule.single ℂ D 1)

/-- Every Cartan double-coset generator `[K₀ π^λ K₀]` maps into the `Equiv.Perm (Fin n)`-invariant
subalgebra under the combinatorial `GL_n(F)` Satake transform. -/
theorem satakeTransform_cartanDoubleCoset_mem_wInvariantSubalgebra {n : ℕ} (π : Fˣ)
    (lam : HeckeCosetModule.dominantCoweightSet n) :
    HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ (cartanDoubleCoset (F := F) π lam) 1) ∈
      HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
        (Multiplicative (Fin n → ℤ)) :=
  satakeTransform_doubleCoset_mem_wInvariantSubalgebra (cartanDoubleCoset (F := F) π lam)

end LeviSatakeInvariance

/-! ### 4. Concrete Non-Vacuity Witness over `GL_3(ℚ_[2])` -/

section PadicWitness

/-- Concrete non-vacuity witness over `GL_3(ℚ_[2])` verifying `leviGL2Embed` integrality on
both adjacent blocks `k = 0` and `k = 1`, `S_3`-invariance via
`glSatakeTransform_mem_wInvariantSubalgebra`, nontriviality `S(T_1) ≠ 0` with coefficient `2` at
`ω_1`, and explicit nonzero coefficient invariance under both `Equiv.swap 0 1` and
`Equiv.swap 1 2`. -/
private theorem exists_leviSatakeInvariance_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let k₂ : GL (Fin 2) ℚ_[2] :=
      (upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 : ℚ_[2]) :
        GL (Fin 2) ℚ_[2])
    let T₁ := Matrix.GeneralLinearGroup.minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1
    let ω₁ := (minusculeDominantCoweight 3 1).val
    let ω₁' := Equiv.swap (0 : Fin 3) 1 • ω₁
    let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
    leviGL2Embed (0 : Fin 2) k₂ ∈ integralSubgroup (Fin 3) 𝒪[ℚ_[2]] ∧
      leviGL2Embed (1 : Fin 2) k₂ ∈ integralSubgroup (Fin 3) 𝒪[ℚ_[2]] ∧
      leviGL2Embed (0 : Fin 2) k₂ ≠ 1 ∧
      leviGL2Embed (1 : Fin 2) k₂ ≠ 1 ∧
      S T₁ ∈ HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin 3)) ℂ
        (Multiplicative (Fin 3 → ℤ)) ∧
      S T₁ ≠ 0 ∧
      (S T₁).coeff ω₁ = 2 ∧
      ω₁' ≠ ω₁ ∧
      (S T₁).coeff (Equiv.swap (0 : Fin 3) 1 • ω₁) = (S T₁).coeff ω₁ ∧
      Equiv.swap (1 : Fin 3) 2 • ω₁' ≠ ω₁' ∧
      (S T₁).coeff (Equiv.swap (1 : Fin 3) 2 • ω₁') = (S T₁).coeff ω₁' ∧
      (S T₁).coeff (Equiv.swap (1 : Fin 3) 2 • ω₁) = (S T₁).coeff ω₁ := by
  dsimp only; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let k₂ : GL (Fin 2) ℚ_[2] :=
    (upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 : ℚ_[2]) :
      GL (Fin 2) ℚ_[2])
  have hk₂_mem : k₂ ∈ integralSubgroup (Fin 2) 𝒪[ℚ_[2]] :=
    (upperTransvectionUnit_mem_integral_iff (n := 2) (F := ℚ_[2]) Fin.zero_lt_one
      (1 : ℚ_[2])).mpr (one_mem _)
  have h0_ne : leviGL2Embed (0 : Fin 2) k₂ ≠ 1 := fun h ↦ by
    have h01 := congrArg (fun g : GL (Fin 3) ℚ_[2] ↦ (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) 0 1) h
    rw [leviGL2Embed_apply] at h01; simp [k₂, Matrix.transvection] at h01
  have h1_ne : leviGL2Embed (1 : Fin 2) k₂ ≠ 1 := fun h ↦ by
    have h12 := congrArg (fun g : GL (Fin 3) ℚ_[2] ↦ (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) 1 2) h
    rw [leviGL2Embed_apply] at h12; simp [k₂, Matrix.transvection] at h12
  let T₁ := Matrix.GeneralLinearGroup.minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1
  let ω₁ := (minusculeDominantCoweight 3 1).val
  let ω₁' := Equiv.swap (0 : Fin 3) 1 • ω₁
  let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
    (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
  have hcoeff : (S T₁).coeff ω₁ = 2 := by
    dsimp only [S, T₁, ω₁]
    rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 3 ℂ π₂ (by decide),
      minusculeDoubleCoset_def, satakeTransform_single_coeff_eq,
      card_iwasawa_fiber_minuscule hπ₂ (by decide), modularHalfChar_apply,
        ← twoRhoPairing_eq_sum_lt,
      show twoRhoPairing (minusculeDominantCoweight 3 1).val = 2 from by
        simpa using twoRhoPairing_minusculeDominantCoweight (n := 3) (k := 1) (by decide),
      _root_.Padic.natCard_residueField 2,
      show ((Real.sqrt ((2 : ℕ) : ℝ) : ℂ) ^ (-2 : ℤ)) = (2 : ℂ)⁻¹ by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast,
          ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg 2)]; norm_num, Nat.cast_pow]
    norm_num
  have hT₁_ne : S T₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MonoidAlgebra ℂ (Multiplicative (Fin 3 → ℤ)) ↦ p.coeff ω₁) h0
    rw [hcoeff, MonoidAlgebra.coeff_zero] at hc; norm_num at hc
  have hswap01_ne : ω₁' ≠ ω₁ := fun h ↦ by
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0
    rw [HeckeCosetModule.perm_smul_multiplicative_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_left] at h0
    simp [ω₁] at h0
  have hswap12_ne : Equiv.swap (1 : Fin 3) 2 • ω₁' ≠ ω₁' := by
    intro h
    have h1 := congrFun (congrArg Multiplicative.toAdd h) 1
    have h02 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    simp only [ω₁', ω₁, HeckeCosetModule.perm_smul_multiplicative_apply, Equiv.Perm.inv_def,
      Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, h02,
      minusculeDominantCoweight_apply] at h1
    norm_num at h1
  have hsw (j : Fin 2) (ν : Multiplicative (Fin 3 → ℤ)) :
      (S T₁).coeff (Equiv.swap j.castSucc j.succ • ν) = (S T₁).coeff ν := by
    dsimp only [S, T₁]
    rw [minusculeHeckeElem_eq_single_minusculeDoubleCoset 3 ℂ π₂ (k := 1) (by decide),
      minusculeDoubleCoset_def]
    exact glSatakeTransform_single_coeff_swap_eq (F := ℚ_[2]) (n := 2) j
      ⟨cartanDiag π₂ (minusculeDominantCoweight 3 1).val, Submonoid.mem_top _⟩ ν
  exact ⟨leviGL2Embed_integral 0 k₂ hk₂_mem, leviGL2Embed_integral 1 k₂ hk₂_mem,
    h0_ne, h1_ne, glSatakeTransform_mem_wInvariantSubalgebra T₁, hT₁_ne, hcoeff,
    hswap01_ne, hsw 0 ω₁, hswap12_ne, hsw 1 ω₁', hsw 1 ω₁⟩

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
