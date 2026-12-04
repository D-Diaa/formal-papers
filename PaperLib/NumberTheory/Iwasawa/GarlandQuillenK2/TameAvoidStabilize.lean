/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.Determinant.Basic
import PaperLib.Algebra.KTheory.Determinant.Morita

/-!
# Coordinate-Avoiding Stabilization and `2 × 2` Coordinate-Pair Matrices

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the coordinate-avoiding stabilization endomorphisms `avoidGL` and `avoidElem` together with
explicit `2 × 2` coordinate-pair matrices `pairMat2` and `pairGL2`:

1. **Coordinate-Avoiding Stabilization (`avoidIdx`, `avoidPerm`, `avoidGL`, `avoidElem`)**: shifts
   coordinates `≥ N` up by `1` to fix coordinate `N`, intertwines
   `IndexedSteinbergGroup.mapIndex (avoidIdx_injective N)` with `SteinbergGroup.toStableGL`, and
   computes the induced action on `ℕ →₀ F₀`.
2. **`2 × 2` Coordinate-Pair Matrices (`pairMat2`, `pairGL2`)**: explicit `M × M` matrices acting
   as `[[p, q], [r, s]]` on a pair of distinct coordinates `{a, b}`, with determinant
   `p * s - q * r` and explicit action on `ℕ →₀ F₀`.
-/

public noncomputable section

open Matrix TauCeti
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize

/-! ### 1. Coordinate-Avoiding Stabilization `avoidIdx`, `avoidGL`, and `avoidElem` -/

section AvoidIndex

/-- Index map `ℕ → ℕ` avoiding coordinate `N` by shifting indices `≥ N` up by `1`
(`\label{def:gqk2-tss-avoid}`). -/
@[expose]
def avoidIdx (N i : ℕ) : ℕ :=
  if i < N then i else i + 1

lemma avoidIdx_injective (N : ℕ) : Function.Injective (avoidIdx N) := fun i j h ↦ by
  simp only [avoidIdx] at h; split_ifs at h <;> omega

lemma avoidIdx_ne (N i : ℕ) : avoidIdx N i ≠ N := by
  simp only [avoidIdx]; split_ifs <;> omega

@[simp]
lemma avoidIdx_lt (N : ℕ) {i : ℕ} (hi : i < N) : avoidIdx N i = i := by
  simp [avoidIdx, hi]

@[simp]
lemma avoidIdx_ge (N : ℕ) {i : ℕ} (hi : N ≤ i) : avoidIdx N i = i + 1 := by
  simp [avoidIdx, not_lt_of_ge hi]

lemma avoidIdx_lt_succ_of_lt (N m : ℕ) {i : ℕ} (hi : i < m) : avoidIdx N i < m + 1 := by
  simp only [avoidIdx]; split_ifs <;> omega

lemma avoidIdx_unavoid (N i : ℕ) :
    (if avoidIdx N i < N then avoidIdx N i else avoidIdx N i - 1) = i := by
  simp only [avoidIdx]; split_ifs <;> omega

lemma avoidIdx_gt_of_gt (N d i : ℕ) (hi : d < i) : d < avoidIdx N i := by
  simp only [avoidIdx]; split_ifs <;> omega

lemma avoidIdx_of_unavoid (N k : ℕ) (hk : k ≠ N) :
    avoidIdx N (if k < N then k else k - 1) = k := by
  simp only [avoidIdx]; split_ifs <;> omega

/-- Permutation on `Fin (m + 1)` (`N ≤ m`) mapping `j < m` to `avoidIdx N j` and `m` to `N`. -/
def avoidPerm (N m : ℕ) (hNm : N ≤ m) : Equiv.Perm (Fin (m + 1)) where
  toFun j :=
    if h1 : j.1 < m then
      if h2 : j.1 < N then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    else ⟨N, by omega⟩
  invFun i :=
    if h1 : i.1 = N then ⟨m, by omega⟩
    else if h2 : i.1 < N then ⟨i.1, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  left_inv j := by
    ext; dsimp only; have hj := j.isLt; split_ifs <;> dsimp only at * <;> omega
  right_inv i := by
    ext; dsimp only; have hi := i.isLt
    by_cases h1 : i.1 = N
    · simp [h1]
    · by_cases h2 : i.1 < N
      · simp [h1, h2, show i.1 < m by omega]
      · simp [h1, h2, show i.1 - 1 < m by omega, show ¬ i.1 - 1 < N by omega]; omega

lemma avoidPerm_apply_lt (N m : ℕ) (hNm : N ≤ m) (j : Fin (m + 1)) (hj : j.1 < m) :
    (avoidPerm N m hNm j).1 = avoidIdx N j.1 := by
  dsimp only [avoidPerm, avoidIdx, Equiv.coe_fn_mk]
  rw [dite_eq_left hj]; split_ifs <;> rfl

lemma avoidPerm_apply_last (N m : ℕ) (hNm : N ≤ m) :
    avoidPerm N m hNm ⟨m, Nat.lt_succ_self m⟩ = ⟨N, Nat.lt_succ_of_le hNm⟩ := by
  ext; dsimp only [avoidPerm, Equiv.coe_fn_mk]; rw [dite_eq_right (lt_irrefl m)]

lemma avoidPerm_symm_eq_last (N m : ℕ) (hNm : N ≤ m) :
    (avoidPerm N m hNm).symm ⟨N, Nat.lt_succ_of_le hNm⟩ = ⟨m, Nat.lt_succ_self m⟩ :=
  (avoidPerm N m hNm).symm_apply_eq.mpr (avoidPerm_apply_last N m hNm).symm

lemma avoidPerm_symm_val (N m : ℕ) (hNm : N ≤ m) (i : Fin (m + 1)) :
    ((avoidPerm N m hNm).symm i).1 =
      if i.1 = N then m else if i.1 < N then i.1 else i.1 - 1 := by
  dsimp only [avoidPerm, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl

lemma avoidPerm_refl (N : ℕ) : avoidPerm N N le_rfl = Equiv.refl (Fin (N + 1)) := by
  ext j; dsimp only [avoidPerm, Equiv.coe_fn_mk, Equiv.refl_apply]; have hj := j.isLt
  by_cases h1 : j.1 < N
  · simp [h1]
  · simp [h1]; omega

private lemma reindex_one {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix.reindex σ σ (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_mul {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.reindex σ σ (A * B) = Matrix.reindex σ σ A * Matrix.reindex σ σ B := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp σ.symm fun k ↦ A (σ.symm i) k * B k (σ.symm j)).symm

/-- Reindexing automorphism on `GL (Fin m) R` induced by a permutation `σ : Perm (Fin m)`. -/
def reindexGL {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    GL (Fin m) R →* GL (Fin m) R where
  toFun u :=
    { val := Matrix.reindex σ σ u.1
      inv := Matrix.reindex σ σ u⁻¹.1
      val_inv := by
        rw [← reindex_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, reindex_one]
      inv_val := by
        rw [← reindex_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, reindex_one] }
  map_one' := Units.ext (reindex_one σ)
  map_mul' u₁ u₂ := Units.ext (reindex_mul σ u₁.1 u₂.1)

lemma val_reindexGL {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : GL (Fin m) R) :
    (reindexGL σ u).1 = Matrix.reindex σ σ u.1 := by rfl

lemma coe_reindexGL_apply {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (u : GL (Fin m) R) (i j : Fin m) :
    (reindexGL σ u).1 i j = u.1 (σ.symm i) (σ.symm j) := by
  change (Matrix.reindex σ σ u.1) i j = _; simp [Matrix.reindex_apply]

lemma reindexGL_transvectionUnit {R : Type*} [Ring R] {m : ℕ} (σ : Equiv.Perm (Fin m))
    {a b : Fin m} (hab : a ≠ b) (r : R) :
    reindexGL σ (TauCeti.transvectionUnit hab r) =
      TauCeti.transvectionUnit (σ.injective.ne hab) r := by
  apply Units.ext; ext i j
  rw [coe_reindexGL_apply, TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  have h1 : σ.symm i = σ.symm j ↔ i = j := σ.symm.injective.eq_iff
  have h2 : a = σ.symm i ↔ σ a = i := by rw [eq_comm, σ.symm_apply_eq, eq_comm]
  have h3 : b = σ.symm j ↔ σ b = j := by rw [eq_comm, σ.symm_apply_eq, eq_comm]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2, h3]

lemma reindexGL_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (u : GL (Fin m) R) :
    Units.map (f.mapMatrix (m := Fin m)).toMonoidHom (reindexGL σ u) =
      reindexGL σ (Units.map (f.mapMatrix (m := Fin m)).toMonoidHom u) := by
  apply Units.ext; ext i j; rfl

/-- Finite-rank coordinate-avoiding embedding `GL (Fin n) R →* GL (Fin (max N n + 1)) R`. -/
def avoidFinGL (R : Type*) [Ring R] (N n : ℕ) : GL (Fin n) R →* GL (Fin (max N n + 1)) R :=
  (reindexGL (avoidPerm N (max N n) (le_max_left N n))).comp
    ((TauCeti.stabilizeGL R (Nat.le_succ (max N n))).comp
      (TauCeti.stabilizeGL R (le_max_right N n)))

lemma avoidFinGL_apply (R : Type*) [Ring R] (N n : ℕ) (u : GL (Fin n) R) :
    avoidFinGL R N n u =
      reindexGL (avoidPerm N (max N n) (le_max_left N n))
        (TauCeti.stabilizeGL R (Nat.le_succ (max N n))
          (TauCeti.stabilizeGL R (le_max_right N n) u)) := by rfl

private lemma avoidFinGL_stabilizeGL (R : Type*) [Ring R] (N : ℕ) {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) (u : GL (Fin n₁) R) :
    TauCeti.StableGeneralLinearGroup.of R (max N n₂ + 1)
        (avoidFinGL R N n₂ (TauCeti.stabilizeGL R h u)) =
      TauCeti.StableGeneralLinearGroup.of R (max N n₁ + 1) (avoidFinGL R N n₁ u) := by
  let m₁ := max N n₁
  let m₂ := max N n₂
  have hm : m₁ ≤ m₂ := max_le_max_left N h
  symm; rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.add_le_add_right hm 1)]
  congr 1; symm; apply Units.ext; ext i j
  rw [TauCeti.coe_stabilizeGL_apply]
  change (reindexGL (avoidPerm N m₂ (le_max_left N n₂))
      (TauCeti.stabilizeGL R (Nat.le_succ m₂)
        (TauCeti.stabilizeGL R (le_max_right N n₂) (TauCeti.stabilizeGL R h u)))).1 i j = _
  have hstab : TauCeti.stabilizeGL R (le_max_right N n₂) (TauCeti.stabilizeGL R h u) =
      TauCeti.stabilizeGL R hm (TauCeti.stabilizeGL R (le_max_right N n₁) u) := by
    rw [TauCeti.stabilizeGL_stabilizeGL, TauCeti.stabilizeGL_stabilizeGL]
  rw [hstab]
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : GL (Fin m₁) R,
      u₁ = TauCeti.stabilizeGL R (le_max_right N n₁) u := ⟨_, rfl⟩
  rw [← hu₁, coe_reindexGL_apply, TauCeti.stabilizeGL_stabilizeGL, TauCeti.coe_stabilizeGL_apply]
  have hp : ∀ k : Fin (m₂ + 1),
      ((avoidPerm N m₂ (le_max_left N n₂)).symm k).1 =
        if k.1 = N then m₂ else if k.1 < N then k.1 else k.1 - 1 := fun k ↦ by
    dsimp only [avoidPerm, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
    split_ifs <;> rfl
  have hp₁ : ∀ (k : Fin (m₂ + 1)) (hk : k.1 < m₁ + 1),
      ((avoidPerm N m₁ (le_max_left N n₁)).symm ⟨k.1, hk⟩).1 =
        if k.1 = N then m₁ else if k.1 < N then k.1 else k.1 - 1 := fun k hk ↦ by
    dsimp only [avoidPerm, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl
  by_cases hiN : i.1 = N
  · have hi_lt : i.1 < m₁ + 1 := by omega
    have hpi : ((avoidPerm N m₂ (le_max_left N n₂)).symm i).1 = m₂ := by rw [hp]; simp [hiN]
    rw [dite_eq_right (by omega)]
    by_cases hj_lt : j.1 < m₁ + 1
    · rw [dite_eq_left ⟨hi_lt, hj_lt⟩, avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply,
        coe_reindexGL_apply, TauCeti.coe_stabilizeGL_apply,
        dite_eq_right (fun hc ↦ by
          have h1 := hc.1; rw [hp₁ i hi_lt] at h1; simp only [hiN, ↓reduceIte] at h1
          dsimp only [m₁] at h1; omega)]
      simp only [Matrix.one_apply, Equiv.injective _ |>.eq_iff, Fin.ext_iff]
    · rw [dite_eq_right (fun hc ↦ hj_lt hc.2)]
      simp only [Matrix.one_apply, Equiv.injective _ |>.eq_iff]
  · by_cases hjN : j.1 = N
    · have hj_lt : j.1 < m₁ + 1 := by omega
      have hpj : ((avoidPerm N m₂ (le_max_left N n₂)).symm j).1 = m₂ := by rw [hp]; simp [hjN]
      rw [dite_eq_right (by omega)]
      by_cases hi_lt : i.1 < m₁ + 1
      · rw [dite_eq_left ⟨hi_lt, hj_lt⟩, avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply,
          coe_reindexGL_apply, TauCeti.coe_stabilizeGL_apply,
          dite_eq_right (fun hc ↦ by
            have h1 := hc.2; rw [hp₁ j hj_lt] at h1; simp only [hjN, ↓reduceIte] at h1
            dsimp only [m₁] at h1; omega)]
        simp only [Matrix.one_apply, Equiv.injective _ |>.eq_iff, Fin.ext_iff]
      · rw [dite_eq_right (fun hc ↦ hi_lt hc.1)]
        simp only [Matrix.one_apply, Equiv.injective _ |>.eq_iff]
    · by_cases hlt : i.1 < m₁ + 1 ∧ j.1 < m₁ + 1
      · have hpi2 : ((avoidPerm N m₂ (le_max_left N n₂)).symm i).1 < m₁ := by
          rw [hp]; split_ifs <;> omega
        have hpj2 : ((avoidPerm N m₂ (le_max_left N n₂)).symm j).1 < m₁ := by
          rw [hp]; split_ifs <;> omega
        have hpi1 : ((avoidPerm N m₁ (le_max_left N n₁)).symm ⟨i.1, hlt.1⟩).1 < m₁ := by
          rw [hp₁ i hlt.1]; split_ifs <;> omega
        have hpj1 : ((avoidPerm N m₁ (le_max_left N n₁)).symm ⟨j.1, hlt.2⟩).1 < m₁ := by
          rw [hp₁ j hlt.2]; split_ifs <;> omega
        rw [dite_eq_left ⟨hpi2, hpj2⟩, dite_eq_left hlt, avoidFinGL, MonoidHom.comp_apply,
          MonoidHom.comp_apply, coe_reindexGL_apply, ← hu₁, TauCeti.coe_stabilizeGL_apply,
          dite_eq_left ⟨hpi1, hpj1⟩]
        refine congrArg₂ u₁.1 (Fin.ext ?_) (Fin.ext ?_)
        · rw [hp, hp₁]; simp only [hiN, ↓reduceIte]
        · rw [hp, hp₁]; simp only [hjN, ↓reduceIte]
      · have hnot : ¬(((avoidPerm N m₂ (le_max_left N n₂)).symm i).1 < m₁ ∧
            ((avoidPerm N m₂ (le_max_left N n₂)).symm j).1 < m₁) := by
          rw [hp, hp]; split_ifs <;> omega
        rw [dite_eq_right hnot, dite_eq_right hlt]
        simp only [Matrix.one_apply, Equiv.injective _ |>.eq_iff]

/-- Coordinate-avoiding endomorphism `avoidGL R N : GL(R) →* GL(R)` fixing coordinate `N`
(`\label{def:gqk2-tss-avoid}`). -/
def avoidGL (R : Type*) [Ring R] (N : ℕ) :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦ (TauCeti.StableGeneralLinearGroup.of R (max N n + 1)).comp (avoidFinGL R N n))
    (fun _ _ h u ↦ avoidFinGL_stabilizeGL R N h u)

lemma avoidGL_of (R : Type*) [Ring R] (N n : ℕ) (u : GL (Fin n) R) :
    avoidGL R N (TauCeti.StableGeneralLinearGroup.of R n u) =
      TauCeti.StableGeneralLinearGroup.of R (max N n + 1) (avoidFinGL R N n u) :=
  TauCeti.StableGeneralLinearGroup.lift_of _ _ n u

lemma avoidGL_of_le (R : Type*) [Ring R] (N n : ℕ) (hn : n ≤ N) (u : GL (Fin n) R) :
    avoidGL R N (TauCeti.StableGeneralLinearGroup.of R n u) =
      TauCeti.StableGeneralLinearGroup.of R n u := by
  rw [avoidGL_of, avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply]
  have hm : max N n = N := max_eq_left hn
  have hsym : ∀ x : Fin (max N n + 1), (avoidPerm N (max N n) (le_max_left N n)).symm x = x :=
    fun x ↦ by
      ext; dsimp only [avoidPerm, Equiv.coe_fn_symm_mk]; have hx := x.isLt
      by_cases h1 : x.1 = N
      · simp [h1, hm]
      · by_cases h2 : x.1 < N
        · simp [h1, h2]
        · omega
  have hid : reindexGL (avoidPerm N (max N n) (le_max_left N n))
      (TauCeti.stabilizeGL R (Nat.le_succ (max N n))
        (TauCeti.stabilizeGL R (le_max_right N n) u)) =
      TauCeti.stabilizeGL R (Nat.le_succ (max N n))
        (TauCeti.stabilizeGL R (le_max_right N n) u) := by
    apply Units.ext; ext i j; rw [coe_reindexGL_apply, hsym, hsym]
  rw [hid, TauCeti.StableGeneralLinearGroup.of_stabilizeGL,
    TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

lemma avoidGL_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : ℕ)
    (g : TauCeti.StableGeneralLinearGroup R) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map f (avoidGL R N g) =
      avoidGL S N (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map f g) := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g
  rw [avoidGL_of, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of,
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of, avoidGL_of]
  congr 1; simp only [avoidFinGL, MonoidHom.comp_apply, reindexGL_map, TauCeti.stabilizeGL_map]

lemma avoidGL_toStableGL (R : Type*) [Ring R] (N : ℕ) (s : PaperLib.Algebra.KTheory.SteinbergGroup
  R) :
    avoidGL R N (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R s) =
      PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R
        (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex (avoidIdx_injective N) s) := by
  refine DFunLike.congr_fun
    (show (avoidGL R N).comp (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R) =
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).comp
          (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex (avoidIdx_injective N)) from
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.hom_ext fun {i j} hij r ↦ ?_) s
  simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex_gen]
  let M := max N (max i j + 1)
  have hiM : i < M := (Nat.lt_succ_of_le (le_max_left i j)).trans_le (le_max_right N _)
  have hjM : j < M := (Nat.lt_succ_of_le (le_max_right i j)).trans_le (le_max_right N _)
  have hNM : N ≤ M := le_max_left N _
  have hm_eq : max N M = M := max_eq_right hNM
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt hiM hjM hij r, avoidGL_of]
  have ha_lt : avoidIdx N i < M + 1 := by simp only [avoidIdx]; split_ifs <;> omega
  have hb_lt : avoidIdx N j < M + 1 := by simp only [avoidIdx]; split_ifs <;> omega
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt ha_lt hb_lt ((avoidIdx_injective
    N).ne hij) r]
  have htrans : avoidFinGL R N M (TauCeti.transvectionUnit
        (show (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩ from Fin.ne_of_val_ne hij) r) =
      TauCeti.transvectionUnit
        (show (⟨avoidIdx N i, by omega⟩ : Fin (max N M + 1)) ≠ ⟨avoidIdx N j, by omega⟩ from
          Fin.ne_of_val_ne ((avoidIdx_injective N).ne hij)) r := by
    simp only [avoidFinGL, MonoidHom.comp_apply, TauCeti.stabilizeGL_transvectionUnit,
      reindexGL_transvectionUnit]
    apply Units.ext; ext p q
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.single_apply]
    have h1 : avoidPerm N (max N M) (le_max_left N M)
        (Fin.castLE (Nat.le_succ (max N M)) (Fin.castLE (le_max_right N M) ⟨i, hiM⟩)) =
        ⟨avoidIdx N i, by omega⟩ :=
      Fin.ext (avoidPerm_apply_lt N _ _ _ (by exact hiM.trans_le (le_max_right N M)))
    have h2 : avoidPerm N (max N M) (le_max_left N M)
        (Fin.castLE (Nat.le_succ (max N M)) (Fin.castLE (le_max_right N M) ⟨j, hjM⟩)) =
        ⟨avoidIdx N j, by omega⟩ :=
      Fin.ext (avoidPerm_apply_lt N _ _ _ (by exact hjM.trans_le (le_max_right N M)))
    rw [h1, h2]
  rw [htrans]
  have hstep := TauCeti.StableGeneralLinearGroup.of_stabilizeGL
    (show M + 1 ≤ max N M + 1 by omega)
    (TauCeti.transvectionUnit (show (⟨avoidIdx N i, ha_lt⟩ : Fin (M + 1)) ≠
      ⟨avoidIdx N j, hb_lt⟩ from Fin.ne_of_val_ne ((avoidIdx_injective N).ne hij)) r)
  rw [← hstep, TauCeti.stabilizeGL_transvectionUnit]

/-- Restriction of `avoidGL R N` to the stable elementary subgroup `E(R)`
(`\label{def:gqk2-tss-avoid}`). -/
def avoidElem (R : Type*) [Ring R] (N : ℕ) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup R →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  ((avoidGL R N).comp (Subgroup.subtype _)).codRestrict _ fun g ↦ by
    have hg : g.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).range := by
      rw [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R]; exact g.2
    obtain ⟨s, hs⟩ := hg
    have hmem : avoidGL R N g.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).range :=
      ⟨PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex (avoidIdx_injective N) s, by
        rw [← avoidGL_toStableGL, hs]⟩
    rwa [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R] at hmem

lemma avoidElem_val (R : Type*) [Ring R] (N : ℕ)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :
    (avoidElem R N g).1 = avoidGL R N g.1 := by rfl

lemma avoidElem_toStableElem (R : Type*) [Ring R] (N : ℕ) (s :
  PaperLib.Algebra.KTheory.SteinbergGroup R) :
    avoidElem R N (toStableElem R s) =
      toStableElem R (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.mapIndex (avoidIdx_injective
        N) s) :=
  Subtype.ext (avoidGL_toStableGL R N s)

lemma stableGLToAut_avoidGL_self (F₀ : Type) [Field F₀] (N : ℕ)
    (g : TauCeti.StableGeneralLinearGroup F₀) (w : ℕ →₀ F₀) :
    stableGLToAut F₀ (avoidGL F₀ N g) w N = w N := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g
  let M := max N n
  have hN_lt : N < M + 1 := Nat.lt_succ_of_le (le_max_left N n)
  rw [avoidGL_of, stableGLToAut_of_apply_lt F₀ (M + 1) _ w hN_lt]
  have hrow : ∀ j : Fin (M + 1),
      (avoidFinGL F₀ N n u).1 ⟨N, hN_lt⟩ j = if j.1 = N then 1 else 0 := fun j ↦ by
    rw [avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply, coe_reindexGL_apply,
      avoidPerm_symm_eq_last, TauCeti.coe_stabilizeGL_apply,
      dite_eq_right (by intro hc; exact lt_irrefl M hc.1), Matrix.one_apply]
    have heq : (⟨max N n, Nat.lt_succ_self (max N n)⟩ : Fin (max N n + 1)) =
        (avoidPerm N (max N n) (le_max_left N n)).symm j ↔ j.1 = N := by
      rw [eq_comm, Equiv.symm_apply_eq, avoidPerm_apply_last, Fin.ext_iff]
    split_ifs with h1 h2 <;> simp_all
  simp only [hrow]
  rw [Finset.sum_eq_single ⟨N, hN_lt⟩]
  · simp
  · intro j _ hj; simp [Fin.ext_iff] at hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma stableGLToAut_avoidGL_apply_ne (F₀ : Type) [Field F₀] (N M : ℕ) (hNM : N ≤ M)
    (u : GL (Fin M) F₀) (w : ℕ →₀ F₀) {k : ℕ} (hk : k ≠ N) :
    stableGLToAut F₀ (avoidGL F₀ N (TauCeti.StableGeneralLinearGroup.of F₀ M u)) w k =
      if hkM : k < M + 1 then
        ∑ j : Fin M, u.1 ⟨if k < N then k else k - 1, by split_ifs <;> omega⟩ j * w (avoidIdx N j.1)
      else w k := by
  have hmax : max N M = M := max_eq_right hNM
  rw [avoidGL_of]
  by_cases hkM : k < M + 1
  · rw [dite_eq_left hkM, stableGLToAut_of_apply_lt F₀ (max N M + 1) _ w (by omega)]
    let e := avoidPerm N (max N M) (le_max_left N M)
    have hsum : (∑ l : Fin (max N M + 1), (avoidFinGL F₀ N M u).1 ⟨k, by omega⟩ l * w l.1) =
        ∑ l : Fin (max N M + 1),
          (avoidFinGL F₀ N M u).1 ⟨k, by omega⟩ (e l) * w (e l).1 :=
      (Equiv.sum_comp e fun l ↦ (avoidFinGL F₀ N M u).1 ⟨k, by omega⟩ l * w l.1).symm
    rw [hsum, Fin.sum_univ_castSucc]
    have hlast : (avoidFinGL F₀ N M u).1 ⟨k, by omega⟩ (e (Fin.last (max N M))) = 0 := by
      rw [avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply, coe_reindexGL_apply,
        e.symm_apply_apply, TauCeti.coe_stabilizeGL_apply,
        dite_eq_right (by simp [Fin.last]), Matrix.one_apply_ne]
      intro heq
      have h1 := congrArg e heq
      rw [e.apply_symm_apply, show e (Fin.last (max N M)) = ⟨N, by omega⟩ from
        avoidPerm_apply_last N (max N M) (le_max_left N M)] at h1
      exact hk (congrArg Fin.val h1)
    rw [hlast, zero_mul, add_zero]
    let eFin : Fin M ≃ Fin (max N M) := finCongr hmax.symm
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej : (e (eFin j).castSucc).1 = avoidIdx N j.1 :=
      avoidPerm_apply_lt N (max N M) (le_max_left N M) _ (by simp [eFin])
    have hsymk : (e.symm ⟨k, by omega⟩).1 = if k < N then k else k - 1 := by
      dsimp only [e, avoidPerm, Equiv.coe_fn_symm_mk]; rw [dite_eq_right hk]; split_ifs <;> rfl
    have hsymk_lt : (e.symm ⟨k, by omega⟩).1 < M := by rw [hsymk]; split_ifs <;> omega
    have hent : (avoidFinGL F₀ N M u).1 ⟨k, by omega⟩ (e (eFin j).castSucc) =
        u.1 ⟨if k < N then k else k - 1, by split_ifs <;> omega⟩ j := by
      rw [avoidFinGL, MonoidHom.comp_apply, MonoidHom.comp_apply, coe_reindexGL_apply,
        e.symm_apply_apply, TauCeti.stabilizeGL_stabilizeGL, TauCeti.coe_stabilizeGL_apply,
        dite_eq_left ⟨hsymk_lt, by simp [eFin]⟩]
      refine congrArg₂ u.1 (Fin.ext hsymk) (Fin.ext (by simp [eFin]))
    rw [hent, hej]
  · rw [dite_eq_right hkM, stableGLToAut_of_apply_ge F₀ (max N M + 1) _ w (by omega)]

end AvoidIndex

/-! ### 2. `2 × 2` Coordinate-Pair Matrices and Steinitz Conjugation -/

section PairMat2

/-- `M × M` matrix acting as `[[p, q], [r, s]]` on coordinates `{a, b}` and identity elsewhere. -/
def pairMat2 {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (_hab : a ≠ b) (p q r s : R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j ↦
    if i = a ∧ j = a then p
    else if i = a ∧ j = b then q
    else if i = b ∧ j = a then r
    else if i = b ∧ j = b then s
    else (1 : Matrix (Fin M) (Fin M) R) i j

lemma pairMat2_apply {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b)
    (p q r s : R) (i j : Fin M) :
    pairMat2 M hab p q r s i j =
      if i = a ∧ j = a then p
      else if i = a ∧ j = b then q
      else if i = b ∧ j = a then r
      else if i = b ∧ j = b then s
      else (1 : Matrix (Fin M) (Fin M) R) i j := by rfl

lemma pairMat2_one {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) :
    pairMat2 M hab (1 : R) 0 0 1 = 1 := by
  ext i j; simp only [pairMat2, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : i = a ∧ j = a
  · rw [ite_eq_left h1, ite_eq_left (h1.1.trans h1.2.symm)]
  · rw [ite_eq_right h1]; by_cases h2 : i = a ∧ j = b
    · rw [ite_eq_left h2, ite_eq_right fun hij ↦ hab (h2.1.symm.trans (hij.trans h2.2))]
    · rw [ite_eq_right h2]; by_cases h3 : i = b ∧ j = a
      · rw [ite_eq_left h3, ite_eq_right fun hij ↦ hab (h3.2.symm.trans (hij.symm.trans h3.1))]
      · rw [ite_eq_right h3]; by_cases h4 : i = b ∧ j = b
        · rw [ite_eq_left h4, ite_eq_left (h4.1.trans h4.2.symm)]
        · rw [ite_eq_right h4]

lemma pairMat2_mul {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b)
    (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : R) :
    pairMat2 M hab p₁ q₁ r₁ s₁ * pairMat2 M hab p₂ q₂ r₂ s₂ =
      pairMat2 M hab (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
        (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hia : i = a
  · subst i
    rw [Finset.sum_eq_add a b hab
      (fun k _ ⟨hka, hkb⟩ ↦ by simp [pairMat2, Matrix.one_apply, hka, hkb, hka.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [pairMat2, Matrix.of_apply, Matrix.one_apply, hab, hab.symm, and_self,
      and_false, false_and, ↓reduceIte]
    by_cases hja : j = a
    · subst j; simp
    · by_cases hjb : j = b
      · subst j; simp [hab.symm]
      · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
  · by_cases hib : i = b
    · subst i
      rw [Finset.sum_eq_add a b hab
        (fun k _ ⟨hka, hkb⟩ ↦ by simp [pairMat2, Matrix.one_apply, hka, hkb, hkb.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [pairMat2, Matrix.of_apply, Matrix.one_apply, hab, hab.symm, and_self,
        and_false, false_and, ↓reduceIte]
      by_cases hja : j = a
      · subst j; simp
      · by_cases hjb : j = b
        · subst j; simp [hab.symm]
        · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
    · rw [Finset.sum_eq_single i]
      · simp only [pairMat2, Matrix.of_apply, Matrix.one_apply, hia, hib, false_and, ↓reduceIte,
          one_mul]
      · intro k _ hki
        simp only [pairMat2, Matrix.of_apply, Matrix.one_apply, hia, hib, hki.symm, false_and,
          ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))

lemma pairMat2_det {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) (p q r s : R) :
    (pairMat2 M hab p q r s).det = p * s - q * r := by
  classical
  let e : Fin 2 ⊕ {x : Fin M // x ≠ a ∧ x ≠ b} ≃ Fin M :=
    { toFun := fun z ↦ match z with
        | Sum.inl 0 => a
        | Sum.inl 1 => b
        | Sum.inr x => x.1
      invFun := fun i ↦
        if ha : i = a then Sum.inl 0
        else if hb : i = b then Sum.inl 1
        else Sum.inr ⟨i, ha, hb⟩
      left_inv := fun z ↦ by
        cases z with
        | inl t => fin_cases t <;> simp [hab.symm]
        | inr x => simp [x.2.1, x.2.2]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> simp_all }
  have hre : Matrix.reindex e.symm e.symm (pairMat2 M hab p q r s) =
      Matrix.fromBlocks !![p, q; r, s] 0 0 1 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, pairMat2, e,
            hab, hab.symm]
      | inr j =>
        fin_cases i <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, pairMat2, e,
            j.2.1, j.2.2, j.2.1.symm, j.2.2.symm, Matrix.one_apply]
    | inr i =>
      cases y with
      | inl j =>
        fin_cases j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, pairMat2, e,
            i.2.1, i.2.2, Matrix.one_apply]
      | inr j =>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, pairMat2, e,
          i.2.1, i.2.2, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_reindex_self e.symm, hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two,
    Matrix.det_one, mul_one]; rfl

/-- Invertible `pairMat2` unit in `GL (Fin M) R` when `p * s - q * r = 1`. -/
def pairGL2 {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) (p q r s : R)
    (hdet : p * s - q * r = 1) : GL (Fin M) R where
  val := pairMat2 M hab p q r s
  inv := pairMat2 M hab s (-q) (-r) p
  val_inv := by
    rw [pairMat2_mul, show p * s + q * -r = 1 by linear_combination hdet,
      show p * -q + q * p = 0 by ring, show r * s + s * -r = 0 by ring,
      show r * -q + s * p = 1 by linear_combination hdet, pairMat2_one]
  inv_val := by
    rw [pairMat2_mul, show s * p + -q * r = 1 by linear_combination hdet,
      show s * q + -q * s = 0 by ring, show -r * p + p * r = 0 by ring,
      show -r * q + p * s = 1 by linear_combination hdet, pairMat2_one]

lemma val_pairGL2 {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) (p q r s : R)
    (hdet : p * s - q * r = 1) :
    (pairGL2 M hab p q r s hdet).1 = pairMat2 M hab p q r s := by rfl

lemma val_inv_pairGL2 {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) (p q r s : R)
    (hdet : p * s - q * r = 1) :
    ((pairGL2 M hab p q r s hdet)⁻¹).1 = pairMat2 M hab s (-q) (-r) p := by rfl

lemma pairGL2_det {R : Type*} [CommRing R] (M : ℕ) {a b : Fin M} (hab : a ≠ b) (p q r s : R)
    (hdet : p * s - q * r = 1) :
    Matrix.GeneralLinearGroup.det (pairGL2 M hab p q r s hdet) = 1 :=
  Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]; exact
    (pairMat2_det M hab p q r s).trans hdet)

lemma pairGL2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : ℕ)
    {a b : Fin M} (hab : a ≠ b) (p q r s : R) (hdet : p * s - q * r = 1) :
    Units.map (f.mapMatrix (m := Fin M)).toMonoidHom (pairGL2 M hab p q r s hdet) =
      pairGL2 M hab (f p) (f q) (f r) (f s)
        (by rw [← map_mul, ← map_mul, ← map_sub, hdet, map_one]) := by
  apply Units.ext; ext i j
  change f (pairMat2 M hab p q r s i j) = pairMat2 M hab (f p) (f q) (f r) (f s) i j
  simp only [pairMat2, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma stableGLToAut_pairGL2 (F₀ : Type) [Field F₀] (M : ℕ) {a b : Fin M} (hab : a ≠ b)
    (p q r s : F₀) (hdet : p * s - q * r = 1) (w : ℕ →₀ F₀) (k : ℕ) :
    stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ M (pairGL2 M hab p q r s hdet)) w k =
      if k = a.1 then p * w a.1 + q * w b.1
      else if k = b.1 then r * w a.1 + s * w b.1
      else w k := by
  by_cases hk : k < M
  · rw [stableGLToAut_of_apply_lt F₀ M _ w hk]
    by_cases hka : k = a.1
    · rw [ite_eq_left hka]
      have ha : (⟨k, hk⟩ : Fin M) = a := Fin.ext hka
      rw [ha, Finset.sum_eq_add a b hab
        (fun j _ ⟨hja, hjb⟩ ↦ by simp [pairGL2, pairMat2, hja, hjb, hja.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [pairGL2, pairMat2, hab.symm]
    · by_cases hkb : k = b.1
      · rw [ite_eq_right hka, ite_eq_left hkb]
        have hb : (⟨k, hk⟩ : Fin M) = b := Fin.ext hkb
        rw [hb, Finset.sum_eq_add a b hab
          (fun j _ ⟨hja, hjb⟩ ↦ by simp [pairGL2, pairMat2, hja, hjb, hjb.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [pairGL2, pairMat2, hab, hab.symm]
      · rw [ite_eq_right hka, ite_eq_right hkb, Finset.sum_eq_single ⟨k, hk⟩]
        · have hne_a : (⟨k, hk⟩ : Fin M) ≠ a := fun h ↦ hka (congrArg Fin.val h)
          have hne_b : (⟨k, hk⟩ : Fin M) ≠ b := fun h ↦ hkb (congrArg Fin.val h)
          simp [pairGL2, pairMat2, hne_a, hne_b]
        · intro j _ hj
          have hne_a : (⟨k, hk⟩ : Fin M) ≠ a := fun h ↦ hka (congrArg Fin.val h)
          have hne_b : (⟨k, hk⟩ : Fin M) ≠ b := fun h ↦ hkb (congrArg Fin.val h)
          simp [pairGL2, pairMat2, hne_a, hne_b, Matrix.one_apply_ne (Ne.symm hj)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [stableGLToAut_of_apply_ge F₀ M _ w (not_lt.mp hk),
      ite_eq_right (by omega), ite_eq_right (by omega)]


end PairMat2

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize
