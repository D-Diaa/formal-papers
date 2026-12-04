/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Recursive Row-Representation and General-Rank Tensor Algebra

This module develops a basis-independent algebraic and analytic calculus for general-rank real
tensors on a finite-dimensional real inner product space `E`, modeled directly on Mathlib's
canonical continuous multilinear map carrier `ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ E) ℝ`.

## Main declarations

* `TensorCalculus.Tensor`: rank-`q` covariant tensor space
  `ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ E) ℝ`.
* `TensorCalculus.castTensor`, `TensorCalculus.rankZeroEquiv`, `TensorCalculus.rankOneEquiv`,
  `TensorCalculus.covectorOfVec`, `TensorCalculus.vecOfCovector`, `TensorCalculus.identityTensor`:
  rank reindexing, low-rank canonical isometries, Riesz covector/vector identification, and the
  rank-2 metric identity tensor `(u, v) ↦ ⟪u, v⟫_ℝ`.
* `TensorCalculus.rowComp`, `TensorCalculus.rowComponents`, `TensorCalculus.ofRowComponents`,
  `TensorCalculus.rowEquiv`, `TensorCalculus.eval_eq_sum_rowComponents`: recursive left-curried
  row representation of `(q + 1)`-tensors over an arbitrary orthonormal basis.
* `TensorCalculus.frobInner`, `TensorCalculus.frobNormSq`: basis-independent Frobenius inner product
  and squared norm with basis-invariance, recursive row expansion, and positive definiteness.
* `TensorCalculus.outerProd`: tensor outer product `Tensor E s → Tensor E q → Tensor E (s + q)`.
* `TensorCalculus.leftInsert`, `TensorCalculus.rightInsert`: left and right vector insertions.
* `TensorCalculus.leftContract`, `TensorCalculus.rightContract`: left and right block contractions
  with basis-independence, recursive formulas, covector identifications, and insertion
  associativity.
* `TensorCalculus.circProd`, `TensorCalculus.circProd_assoc`: single contraction product `T ○ S`
  and its associativity for middle rank at least `2`.
* `TensorCalculus.transposeTensor`: rank-2 transposition and its insertion/Frobenius laws.
* `TensorCalculus.exists_not_circProd_assoc_rank_one`,
  `TensorCalculus.exists_circProd_assoc_nontrivial_fin_three`: sharpness counterexample on
  `EuclideanSpace ℝ (Fin 2)` at middle rank `1` and nontrivial associative witness on
  `EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TensorCalculus

section FinHelpers

-- `[DecidableEq (Fin (s + q))]` is kept polymorphic to match the arbitrary instance bound by
-- `MultilinearMap.map_update_add'` and `MultilinearMap.map_update_smul'`.
private lemma update_comp_castAdd {α : Type*} {s q : ℕ} [DecidableEq (Fin (s + q))]
    (v : Fin (s + q) → α) (i : Fin s) (x : α) :
    Function.update v (Fin.castAdd q i) x ∘ Fin.castAdd q =
      Function.update (v ∘ Fin.castAdd q) i x := by
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private lemma update_castAdd_comp_natAdd {α : Type*} {s q : ℕ} [DecidableEq (Fin (s + q))]
    (v : Fin (s + q) → α) (i : Fin s) (x : α) :
    Function.update v (Fin.castAdd q i) x ∘ Fin.natAdd s = v ∘ Fin.natAdd s := by
  ext j
  have hne : Fin.natAdd s j ≠ Fin.castAdd q i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
  simp [Function.update_of_ne hne]

private lemma update_natAdd_comp_castAdd {α : Type*} {s q : ℕ} [DecidableEq (Fin (s + q))]
    (v : Fin (s + q) → α) (j : Fin q) (x : α) :
    Function.update v (Fin.natAdd s j) x ∘ Fin.castAdd q = v ∘ Fin.castAdd q := by
  ext i
  have hne : Fin.castAdd q i ≠ Fin.natAdd s j := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  simp [Function.update_of_ne hne]

private lemma update_comp_natAdd {α : Type*} {s q : ℕ} [DecidableEq (Fin (s + q))]
    (v : Fin (s + q) → α) (j : Fin q) (x : α) :
    Function.update v (Fin.natAdd s j) x ∘ Fin.natAdd s =
      Function.update (v ∘ Fin.natAdd s) j x := by
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private lemma cons_cast_succ_add_comp_castAdd {α : Type*} {s q : ℕ} (v : α) (m : Fin (s + q) → α) :
    Fin.cons v m ∘ Fin.cast (Nat.succ_add s q) ∘ Fin.castAdd q =
      Fin.cons v (m ∘ Fin.castAdd q) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have hcast :
        Fin.cast (Nat.succ_add s q) (Fin.castAdd q i.succ) = (Fin.castAdd q i).succ := by
      ext; simp
    simp only [Function.comp_apply, hcast, Fin.cons_succ]

private lemma cons_cast_succ_add_comp_natAdd {α : Type*} {s q : ℕ} (v : α) (m : Fin (s + q) → α) :
    Fin.cons v m ∘ Fin.cast (Nat.succ_add s q) ∘ Fin.natAdd (s + 1) = m ∘ Fin.natAdd s := by
  ext j
  have hcast : Fin.cast (Nat.succ_add s q) (Fin.natAdd (s + 1) j) = (Fin.natAdd s j).succ := by
    ext; simp; omega
  simp only [Function.comp_apply, hcast, Fin.cons_succ]

private lemma append_cons_cast_succ_add {α : Type*} {s r : ℕ} (v : α) (u : Fin s → α)
    (m : Fin r → α) :
    Fin.append (Fin.cons v u) m =
      Fin.cons v (Fin.append u m) ∘ Fin.cast (Nat.succ_add s r) := by
  rw [Fin.append_cons]

private lemma snoc_comp_castAdd_one {α : Type*} (v : Fin 1 → α) (x : α) :
    Fin.snoc v x ∘ Fin.castAdd 1 = v := by ext i; fin_cases i; rfl

private lemma snoc_comp_natAdd_one {α : Type*} (v : Fin 1 → α) (x : α) :
    Fin.snoc v x ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ ↦ x := by ext i; fin_cases i; rfl

private lemma cons_comp_castAdd_one {α : Type*} (x : α) (v : Fin 1 → α) :
    Fin.cons x v ∘ Fin.castAdd 1 = fun _ ↦ x := by ext i; fin_cases i; rfl

private lemma cons_comp_natAdd_one {α : Type*} (x : α) (v : Fin 1 → α) :
    Fin.cons x v ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = v := by ext i; fin_cases i; rfl

end FinHelpers

/-! ### Canonical tensor carrier, casts, and low-rank identifications -/

/-- Rank-`q` real covariant tensor over `E`, realized as a continuous `q`-multilinear functional
on `E`. -/
abbrev Tensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) : Type _ :=
  ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ E) ℝ

section BasicCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- Reindex a rank-`q₁` tensor along a rank equality `h : q₁ = q₂` as a linear isometric
equivalence. -/
def castTensor {q₁ q₂ : ℕ} (h : q₁ = q₂) : Tensor E q₁ ≃ₗᵢ[ℝ] Tensor E q₂ :=
  ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ (finCongr h)

theorem castTensor_def {q₁ q₂ : ℕ} (h : q₁ = q₂) (T : Tensor E q₁) :
    castTensor E h T = T.domDomCongr (finCongr h) := rfl

@[simp] theorem castTensor_apply {q₁ q₂ : ℕ} (h : q₁ = q₂) (T : Tensor E q₁) (v : Fin q₂ → E) :
    castTensor E h T v = T (v ∘ Fin.cast h) := rfl

@[simp] theorem castTensor_symm {q₁ q₂ : ℕ} (h : q₁ = q₂) :
    (castTensor E h).symm = castTensor E h.symm := rfl

@[simp] theorem castTensor_refl {q : ℕ} (h : q = q) (T : Tensor E q) :
    castTensor E h T = T := by
  ext v; rfl

@[simp] theorem castTensor_castTensor {q₁ q₂ q₃ : ℕ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃)
    (T : Tensor E q₁) : castTensor E h₂ (castTensor E h₁ T) = castTensor E (h₁.trans h₂) T := by
  ext v; rfl

variable (E) in
/-- Rank-`0` tensors are canonically isometrically isomorphic to `ℝ`. -/
def rankZeroEquiv : Tensor E 0 ≃ₗᵢ[ℝ] ℝ := continuousMultilinearCurryFin0 ℝ E ℝ

@[simp] theorem rankZeroEquiv_apply (T : Tensor E 0) : rankZeroEquiv E T = T 0 := rfl

@[simp] theorem rankZeroEquiv_symm_apply (c : ℝ) (v : Fin 0 → E) :
    (rankZeroEquiv E).symm c v = c := rfl

variable (E) in
/-- Rank-`1` tensors are canonically isometrically isomorphic to `E →L[ℝ] ℝ`. -/
def rankOneEquiv : Tensor E 1 ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := continuousMultilinearCurryFin1 ℝ E ℝ

@[simp] theorem rankOneEquiv_apply (T : Tensor E 1) (x : E) :
    rankOneEquiv E T x = T (fun _ ↦ x) := by
  change T (Fin.snoc 0 x) = T (fun _ ↦ x)
  exact congrArg T (funext fun i ↦ by fin_cases i; simp)

@[simp] theorem rankOneEquiv_symm_apply (f : E →L[ℝ] ℝ) (v : Fin 1 → E) :
    (rankOneEquiv E).symm f v = f (v 0) := rfl

/-! ### Recursive row access, insertions, outer product, block slices, and transpose -/

/-- Left-curried row component `T.curryLeft v : Tensor E q` of a `(q + 1)`-tensor at `v : E`. -/
def rowComp {q : ℕ} (T : Tensor E (q + 1)) (v : E) : Tensor E q := T.curryLeft v

theorem rowComp_def {q : ℕ} (T : Tensor E (q + 1)) (v : E) : rowComp T v = T.curryLeft v := rfl
@[simp] theorem rowComp_apply {q : ℕ} (T : Tensor E (q + 1)) (v : E) (m : Fin q → E) :
    rowComp T v m = T (Fin.cons v m) := rfl
@[simp] theorem rowComp_add_left {q : ℕ} (T₁ T₂ : Tensor E (q + 1)) (v : E) :
    rowComp (T₁ + T₂) v = rowComp T₁ v + rowComp T₂ v := rfl
@[simp] theorem rowComp_add_right {q : ℕ} (T : Tensor E (q + 1)) (u v : E) :
    rowComp T (u + v) = rowComp T u + rowComp T v := map_add T.curryLeft u v
@[simp] theorem rowComp_smul_left {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    rowComp (c • T) v = c • rowComp T v := rfl
@[simp] theorem rowComp_smul_right {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    rowComp T (c • v) = c • rowComp T v := map_smul T.curryLeft c v
@[simp] theorem rowComp_zero_left {q : ℕ} (v : E) : rowComp (0 : Tensor E (q + 1)) v = 0 := rfl
@[simp] theorem rowComp_zero_right {q : ℕ} (T : Tensor E (q + 1)) :
    rowComp T 0 = 0 := map_zero T.curryLeft

/-- Left insertion of `v : E` into the first slot of `T : Tensor E (q + 1)`.
Definitionally equal to `rowComp T v` (`T.curryLeft v`). -/
def leftInsert {q : ℕ} (T : Tensor E (q + 1)) (v : E) : Tensor E q := T.curryLeft v

theorem leftInsert_def {q : ℕ} (T : Tensor E (q + 1)) (v : E) :
    leftInsert T v = T.curryLeft v := rfl
@[simp] theorem leftInsert_apply {q : ℕ} (T : Tensor E (q + 1)) (v : E) (m : Fin q → E) :
    leftInsert T v m = T (Fin.cons v m) := rfl
@[simp] theorem leftInsert_add_left {q : ℕ} (T₁ T₂ : Tensor E (q + 1)) (v : E) :
    leftInsert (T₁ + T₂) v = leftInsert T₁ v + leftInsert T₂ v := rfl
@[simp] theorem leftInsert_add_right {q : ℕ} (T : Tensor E (q + 1)) (u v : E) :
    leftInsert T (u + v) = leftInsert T u + leftInsert T v := map_add T.curryLeft u v
@[simp] theorem leftInsert_smul_left {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    leftInsert (c • T) v = c • leftInsert T v := rfl
@[simp] theorem leftInsert_smul_right {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    leftInsert T (c • v) = c • leftInsert T v := map_smul T.curryLeft c v
@[simp] theorem leftInsert_zero_left {q : ℕ} (v : E) :
    leftInsert (0 : Tensor E (q + 1)) v = 0 := rfl
@[simp] theorem leftInsert_zero_right {q : ℕ} (T : Tensor E (q + 1)) :
    leftInsert T 0 = 0 := map_zero T.curryLeft

/-- Right insertion of `v : E` into the last slot of `T : Tensor E (q + 1)`. -/
def rightInsert {q : ℕ} (T : Tensor E (q + 1)) (v : E) : Tensor E q :=
  (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap T.curryRight

theorem rightInsert_def {q : ℕ} (T : Tensor E (q + 1)) (v : E) :
    rightInsert T v =
      (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap T.curryRight := rfl
@[simp] theorem rightInsert_apply {q : ℕ} (T : Tensor E (q + 1)) (v : E) (m : Fin q → E) :
    rightInsert T v m = T (Fin.snoc m v) := rfl
@[simp] theorem rightInsert_add_left {q : ℕ} (T₁ T₂ : Tensor E (q + 1)) (v : E) :
    rightInsert (T₁ + T₂) v = rightInsert T₁ v + rightInsert T₂ v := by ext m; simp
@[simp] theorem rightInsert_add_right {q : ℕ} (T : Tensor E (q + 1)) (u v : E) :
    rightInsert T (u + v) = rightInsert T u + rightInsert T v := by
  ext m; simp only [rightInsert_apply, add_apply, ← ContinuousMultilinearMap.curryRight_apply,
    map_add]
@[simp] theorem rightInsert_smul_left {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    rightInsert (c • T) v = c • rightInsert T v := by ext m; simp
@[simp] theorem rightInsert_smul_right {q : ℕ} (c : ℝ) (T : Tensor E (q + 1)) (v : E) :
    rightInsert T (c • v) = c • rightInsert T v := by
  ext m; simp only [rightInsert_apply, smul_apply, smul_eq_mul,
    ← ContinuousMultilinearMap.curryRight_apply, map_smul]
@[simp] theorem rightInsert_zero_left {q : ℕ} (v : E) :
    rightInsert (0 : Tensor E (q + 1)) v = 0 := by ext m; simp
@[simp] theorem rightInsert_zero_right {q : ℕ} (T : Tensor E (q + 1)) :
    rightInsert T 0 = 0 := by
  ext m; simp only [rightInsert_apply, zero_apply, ← ContinuousMultilinearMap.curryRight_apply,
    map_zero]

/-- Left currying commutes with right insertion. -/
theorem rightInsert_curryLeft_comm {q : ℕ} (T : Tensor E (q + 2)) (u v : E) :
    (rightInsert T v).curryLeft u = rightInsert (T.curryLeft u) v := by
  ext m; simp [Fin.cons_snoc_eq_snoc_cons]

/-- Left and right vector insertions commute on tensors of rank at least `2`. -/
theorem leftInsert_rightInsert_comm {q : ℕ} (T : Tensor E (q + 2)) (u v : E) :
    leftInsert (rightInsert T v) u = rightInsert (leftInsert T u) v :=
  rightInsert_curryLeft_comm T u v

/-- A `(q + 1)`-tensor vanishes if and only if all of its left insertions vanish. -/
theorem eq_zero_iff_forall_leftInsert {q : ℕ} (T : Tensor E (q + 1)) :
    T = 0 ↔ ∀ v : E, leftInsert T v = 0 := by
  refine ⟨fun h v ↦ by simp [h], fun h ↦ ?_⟩
  ext m; rw [← Fin.cons_self_tail m]
  exact congrArg (fun f : Tensor E q ↦ f (Fin.tail m)) (h (m 0))

/-- A `(q + 1)`-tensor vanishes if and only if all of its right insertions vanish. -/
theorem eq_zero_iff_forall_rightInsert {q : ℕ} (T : Tensor E (q + 1)) :
    T = 0 ↔ ∀ v : E, rightInsert T v = 0 := by
  refine ⟨fun h v ↦ by simp [h], fun h ↦ ?_⟩
  ext m; rw [← Fin.snoc_init_self m]
  exact congrArg (fun f : Tensor E q ↦ f (Fin.init m)) (h (m (Fin.last q)))

/-- Left and right insertions coincide on rank-`1` tensors. -/
theorem rightInsert_rankOne_eq_leftInsert (T : Tensor E 1) (v : E) :
    rightInsert T v = leftInsert T v := by
  ext m; simp only [rightInsert_apply, leftInsert_apply]
  exact congrArg T (funext fun i ↦ by fin_cases i; rfl)

/-- Tensor outer product `S ⊗ T` of `S : Tensor E s` and `T : Tensor E q`, evaluated on
`v : Fin (s + q) → E` as `S (v ∘ Fin.castAdd q) * T (v ∘ Fin.natAdd s)`. -/
def outerProd {s q : ℕ} (S : Tensor E s) (T : Tensor E q) : Tensor E (s + q) :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ S (v ∘ Fin.castAdd q) * T (v ∘ Fin.natAdd s)
      map_update_add' := fun v i x y ↦ by
        cases i using Fin.addCases with
        | left i =>
          simp_rw [update_comp_castAdd, update_castAdd_comp_natAdd]
          rw [S.map_update_add, add_mul]
        | right j =>
          simp_rw [update_natAdd_comp_castAdd, update_comp_natAdd]
          rw [T.map_update_add, mul_add]
      map_update_smul' := fun v i c x ↦ by
        cases i using Fin.addCases with
        | left i =>
          simp_rw [update_comp_castAdd, update_castAdd_comp_natAdd]
          rw [S.map_update_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
        | right j =>
          simp_rw [update_natAdd_comp_castAdd, update_comp_natAdd]
          rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (‖S‖ * ‖T‖)
    (fun v ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      calc ‖S (v ∘ Fin.castAdd q)‖ * ‖T (v ∘ Fin.natAdd s)‖
          ≤ (‖S‖ * ∏ i, ‖v (Fin.castAdd q i)‖) * (‖T‖ * ∏ j, ‖v (Fin.natAdd s j)‖) := by
            gcongr <;> exact ContinuousMultilinearMap.le_opNorm _ _
        _ = (‖S‖ * ‖T‖) * ∏ i : Fin (s + q), ‖v i‖ := by rw [Fin.prod_univ_add]; ring)

theorem outerProd_def {s q : ℕ} (S : Tensor E s) (T : Tensor E q) (v : Fin (s + q) → E) :
    outerProd S T v = S (v ∘ Fin.castAdd q) * T (v ∘ Fin.natAdd s) := rfl
@[simp] theorem outerProd_apply {s q : ℕ} (S : Tensor E s) (T : Tensor E q) (v : Fin (s + q) → E) :
    outerProd S T v = S (v ∘ Fin.castAdd q) * T (v ∘ Fin.natAdd s) := rfl
@[simp] theorem outerProd_add_left {s q : ℕ} (S₁ S₂ : Tensor E s) (T : Tensor E q) :
    outerProd (S₁ + S₂) T = outerProd S₁ T + outerProd S₂ T := by ext v; simp [add_mul]
@[simp] theorem outerProd_add_right {s q : ℕ} (S : Tensor E s) (T₁ T₂ : Tensor E q) :
    outerProd S (T₁ + T₂) = outerProd S T₁ + outerProd S T₂ := by ext v; simp [mul_add]
@[simp] theorem outerProd_smul_left {s q : ℕ} (c : ℝ) (S : Tensor E s) (T : Tensor E q) :
    outerProd (c • S) T = c • outerProd S T := by ext v; simp [mul_assoc]
@[simp] theorem outerProd_smul_right {s q : ℕ} (c : ℝ) (S : Tensor E s) (T : Tensor E q) :
    outerProd S (c • T) = c • outerProd S T := by ext v; simp [mul_left_comm]
@[simp] theorem outerProd_sub_left {s q : ℕ} (S₁ S₂ : Tensor E s) (T : Tensor E q) :
    outerProd (S₁ - S₂) T = outerProd S₁ T - outerProd S₂ T := by ext v; simp [sub_mul]
@[simp] theorem outerProd_sub_right {s q : ℕ} (S : Tensor E s) (T₁ T₂ : Tensor E q) :
    outerProd S (T₁ - T₂) = outerProd S T₁ - outerProd S T₂ := by ext v; simp [mul_sub]
@[simp] theorem outerProd_neg_left {s q : ℕ} (S : Tensor E s) (T : Tensor E q) :
    outerProd (-S) T = -outerProd S T := by ext v; simp
@[simp] theorem outerProd_neg_right {s q : ℕ} (S : Tensor E s) (T : Tensor E q) :
    outerProd S (-T) = -outerProd S T := by ext v; simp
@[simp] theorem zero_outerProd {s q : ℕ} (T : Tensor E q) :
    outerProd (0 : Tensor E s) T = 0 := by ext v; simp
@[simp] theorem outerProd_zero {s q : ℕ} (S : Tensor E s) :
    outerProd S (0 : Tensor E q) = 0 := by ext v; simp

/-- Recursive left-currying formula for `outerProd` when the left factor has rank `s + 1`. -/
theorem curryLeft_outerProd_succ {s q : ℕ} (S : Tensor E (s + 1)) (T : Tensor E q) (v : E) :
    (castTensor E (Nat.succ_add s q) (outerProd S T)).curryLeft v =
      outerProd (S.curryLeft v) T := by
  ext m; simp only [ContinuousMultilinearMap.curryLeft_apply, castTensor_apply, outerProd_apply]
  rw [Function.comp_assoc, cons_cast_succ_add_comp_castAdd,
    Function.comp_assoc, cons_cast_succ_add_comp_natAdd]

/-- Recursive left-currying formula for `outerProd` when the left factor has rank `1`. -/
theorem curryLeft_outerProd_one {q : ℕ} (S : Tensor E 1) (T : Tensor E q) (v : E) :
    (castTensor E (Nat.add_comm 1 q) (outerProd S T)).curryLeft v = S (fun _ ↦ v) • T := by
  ext m
  have h0 : Fin.cons v m ∘ Fin.cast (Nat.add_comm 1 q) ∘ Fin.castAdd q = fun _ ↦ v := by
    ext i; fin_cases i; rfl
  have h1 : Fin.cons v m ∘ Fin.cast (Nat.add_comm 1 q) ∘ Fin.natAdd 1 = m := by
    ext j
    have hcast : Fin.cast (Nat.add_comm 1 q) (Fin.natAdd 1 j) = j.succ := by ext; simp
    simp only [Function.comp_apply, hcast, Fin.cons_succ]
  simp only [ContinuousMultilinearMap.curryLeft_apply, castTensor_apply, outerProd_apply,
    smul_apply, smul_eq_mul]
  rw [Function.comp_assoc, h0, Function.comp_assoc, h1]

/-- Outer product with a rank-`0` left factor reduces to scalar multiplication. -/
theorem outerProd_zero_left_rank {q : ℕ} (S : Tensor E 0) (T : Tensor E q) :
    castTensor E (Nat.zero_add q) (outerProd S T) = S 0 • T := by
  ext m
  have hm : m ∘ Fin.cast (Nat.zero_add q) ∘ Fin.natAdd 0 = m := by ext i; simp
  simp only [castTensor_apply, outerProd_apply, smul_apply, smul_eq_mul]
  simp_rw [Function.comp_assoc]
  rw [Subsingleton.elim (m ∘ Fin.cast (Nat.zero_add q) ∘ Fin.castAdd q) 0, hm]

/-- Right insertion on `outerProd S T` inserts into the right factor `T`. -/
theorem rightInsert_outerProd_succ {s q : ℕ} (S : Tensor E s) (T : Tensor E (q + 1)) (v : E) :
    rightInsert (outerProd S T : Tensor E (s + (q + 1))) v = outerProd S (rightInsert T v) := by
  ext m
  change outerProd S T (Fin.snoc m v) = S (m ∘ Fin.castAdd q) * T (Fin.snoc (m ∘ Fin.natAdd s) v)
  rw [outerProd_apply, Fin.snoc_comp_castAdd, Fin.snoc_comp_natAdd]

/-- Associativity of the tensor outer product up to canonical rank reindexing. -/
theorem outerProd_assoc {a b c : ℕ} (A : Tensor E a) (B : Tensor E b) (C : Tensor E c) :
    castTensor E (Nat.add_assoc a b c) (outerProd (outerProd A B) C) =
      outerProd A (outerProd B C) := by
  ext v
  have h1 : (v ∘ Fin.cast (Nat.add_assoc a b c)) ∘ Fin.castAdd c ∘ Fin.castAdd b =
      v ∘ Fin.castAdd (b + c) := by ext i; simp [Fin.castAdd_castAdd]
  have h2 : (v ∘ Fin.cast (Nat.add_assoc a b c)) ∘ Fin.castAdd c ∘ Fin.natAdd a =
      (v ∘ Fin.natAdd a) ∘ Fin.castAdd c := by
    ext i; refine congrArg v (Fin.ext ?_); simp
  have h3 : (v ∘ Fin.cast (Nat.add_assoc a b c)) ∘ Fin.natAdd (a + b) =
      (v ∘ Fin.natAdd a) ∘ Fin.natAdd b := by
    ext i; refine congrArg v (Fin.ext ?_); simp [Nat.add_assoc]
  simp only [castTensor_apply, outerProd_apply]
  rw [Function.comp_assoc, h1, Function.comp_assoc, h2, h3, mul_assoc]

/-- Slice a `(s + r)`-tensor by fixing its last `r` slots at `m : Fin r → E`. -/
def fixRight {s r : ℕ} (T : Tensor E (s + r)) (m : Fin r → E) : Tensor E s :=
  (T.domDomCongr (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin s) (Fin r)))).currySum m

/-- Slice an `(r + s)`-tensor by fixing its first `r` slots at `m : Fin r → E`. -/
def fixLeft {r s : ℕ} (T : Tensor E (r + s)) (m : Fin r → E) : Tensor E s :=
  (T.domDomCongr finSumFinEquiv.symm).currySum m

@[simp]
theorem fixRight_apply {s r : ℕ} (T : Tensor E (s + r)) (m : Fin r → E) (u : Fin s → E) :
    fixRight T m u = T (Fin.append u m) := by
  change T (Sum.elim m u ∘ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin s) (Fin r)))) =
    T (Fin.append u m)
  refine congrArg T (funext fun k ↦ ?_)
  cases k using Fin.addCases with
  | left i => simp [finSumFinEquiv_symm_apply_castAdd]
  | right j => simp [finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem fixLeft_apply {r s : ℕ} (T : Tensor E (r + s)) (m : Fin r → E) (u : Fin s → E) :
    fixLeft T m u = T (Fin.append m u) := by
  change T (Sum.elim m u ∘ finSumFinEquiv.symm) = T (Fin.append m u)
  refine congrArg T (funext fun k ↦ ?_)
  cases k using Fin.addCases with
  | left i => simp [finSumFinEquiv_symm_apply_castAdd]
  | right j => simp [finSumFinEquiv_symm_apply_natAdd]

/-- Rank-`2` tensor transposition swapping the two input slots: `(u, v) ↦ T ![v, u]`. -/
def transposeTensor (T : Tensor E 2) : Tensor E 2 := T.domDomCongr (Equiv.swap 0 1)

theorem transposeTensor_def (T : Tensor E 2) :
    transposeTensor T = T.domDomCongr (Equiv.swap 0 1) := rfl

@[simp] theorem transposeTensor_apply (T : Tensor E 2) (v : Fin 2 → E) :
    transposeTensor T v = T ![v 1, v 0] := by
  change T (v ∘ Equiv.swap (0 : Fin 2) 1) = T ![v 1, v 0]
  exact congrArg T (funext fun i ↦ by fin_cases i <;> rfl)

@[simp] theorem transposeTensor_add (S T : Tensor E 2) :
    transposeTensor (S + T) = transposeTensor S + transposeTensor T := by ext v; simp
@[simp] theorem transposeTensor_smul (c : ℝ) (T : Tensor E 2) :
    transposeTensor (c • T) = c • transposeTensor T := by ext v; simp
@[simp] theorem transposeTensor_sub (S T : Tensor E 2) :
    transposeTensor (S - T) = transposeTensor S - transposeTensor T := by ext v; simp
@[simp] theorem transposeTensor_neg (T : Tensor E 2) :
    transposeTensor (-T) = -transposeTensor T := by ext v; simp
@[simp] theorem transposeTensor_zero : transposeTensor (0 : Tensor E 2) = 0 := by ext v; simp

@[simp]
theorem transposeTensor_transposeTensor (T : Tensor E 2) :
    transposeTensor (transposeTensor T) = T := by
  ext v; simp only [transposeTensor_apply]
  exact congrArg T (funext fun i ↦ by fin_cases i <;> rfl)

/-- Right insertion into `transposeTensor T` equals left insertion into `T`. -/
theorem rightInsert_transposeTensor (T : Tensor E 2) (v : E) :
    rightInsert (transposeTensor T) v = leftInsert T v := by
  ext m; rw [rightInsert_apply, transposeTensor_apply, leftInsert_apply]
  exact congrArg T (funext fun i ↦ by fin_cases i <;> rfl)

/-- Left insertion into `transposeTensor T` equals right insertion into `T`. -/
theorem leftInsert_transposeTensor (T : Tensor E 2) (v : E) :
    leftInsert (transposeTensor T) v = rightInsert T v := by
  rw [← rightInsert_transposeTensor (transposeTensor T) v, transposeTensor_transposeTensor]

/-- Transposing the outer product of two rank-`1` tensors swaps the factors. -/
theorem transposeTensor_outerProd (u v : Tensor E 1) :
    transposeTensor (outerProd u v) = outerProd v u := by
  ext m
  have h0 : ![m 1, m 0] ∘ Fin.castAdd 1 = fun _ ↦ m 1 := funext fun i ↦ by fin_cases i; rfl
  have h1 : ![m 1, m 0] ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ ↦ m 0 :=
    funext fun i ↦ by fin_cases i; rfl
  have h2 : m ∘ Fin.castAdd 1 = fun _ ↦ m 0 := funext fun i ↦ by fin_cases i; rfl
  have h3 : m ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ ↦ m 1 :=
    funext fun i ↦ by fin_cases i; rfl
  rw [transposeTensor_apply, outerProd_apply, outerProd_apply, h0, h1, h2, h3, mul_comm]

end BasicCarrier

/-! ### Inner-product identifications (`covectorOfVec`, `vecOfCovector`, `identityTensor`) -/

section InnerProductIds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- Canonical linear isometric embedding of `E` into `Tensor E 1`, mapping `u` to
`v ↦ ⟪u, v 0⟫_ℝ`. -/
def covectorOfVec : E →ₗᵢ[ℝ] Tensor E 1 :=
  (rankOneEquiv E).symm.toLinearIsometry.comp (InnerProductSpace.toDualMap ℝ E)

theorem covectorOfVec_def (u : E) :
    covectorOfVec E u = (rankOneEquiv E).symm (InnerProductSpace.toDualMap ℝ E u) := rfl

@[simp]
theorem covectorOfVec_apply (u : E) (v : Fin 1 → E) : covectorOfVec E u v = ⟪u, v 0⟫_ℝ := rfl

variable (E) in
/-- Canonical Riesz linear isometric equivalence `Tensor E 1 ≃ₗᵢ[ℝ] E` when `E` is complete
(in particular whenever `E` is finite-dimensional over `ℝ`). -/
def vecOfCovector [CompleteSpace E] : Tensor E 1 ≃ₗᵢ[ℝ] E :=
  (rankOneEquiv E).trans (InnerProductSpace.toDual ℝ E).symm

theorem vecOfCovector_def [CompleteSpace E] (T : Tensor E 1) :
    vecOfCovector E T = (InnerProductSpace.toDual ℝ E).symm (rankOneEquiv E T) := rfl

@[simp]
theorem inner_vecOfCovector [CompleteSpace E] (T : Tensor E 1) (v : E) :
    ⟪vecOfCovector E T, v⟫_ℝ = T (fun _ ↦ v) := by
  rw [vecOfCovector_def, InnerProductSpace.toDual_symm_apply, rankOneEquiv_apply]

@[simp]
theorem vecOfCovector_covectorOfVec [CompleteSpace E] (u : E) :
    vecOfCovector E (covectorOfVec E u) = u := by refine ext_inner_right ℝ fun v ↦ ?_; simp

@[simp]
theorem covectorOfVec_vecOfCovector [CompleteSpace E] (T : Tensor E 1) :
    covectorOfVec E (vecOfCovector E T) = T := by
  ext v; simp only [covectorOfVec_apply, inner_vecOfCovector]
  exact congrArg T (funext fun i ↦ by fin_cases i; rfl)

/-- Rank-`2` metric identity tensor `identityTensor : Tensor E 2` defined by `(u, v) ↦ ⟪u, v⟫_ℝ`. -/
def identityTensor : Tensor E 2 :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ⟪v 0, v 1⟫_ℝ
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [inner_add_left, inner_add_right]
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [real_inner_smul_left, real_inner_smul_right] }
    1
    (fun v ↦ by
      dsimp only [MultilinearMap.coe_mk]
      rw [one_mul, Fin.prod_univ_two, Real.norm_eq_abs]
      exact abs_real_inner_le_norm (v 0) (v 1))

theorem identityTensor_def :
    (identityTensor (E := E) : (Fin 2 → E) → ℝ) = fun v ↦ ⟪v 0, v 1⟫_ℝ := rfl

@[simp]
theorem identityTensor_apply (v : Fin 2 → E) : identityTensor v = ⟪v 0, v 1⟫_ℝ := rfl

@[simp]
theorem curryLeft_identityTensor (u : E) :
    (identityTensor (E := E)).curryLeft u = covectorOfVec E u := by ext m; simp

@[simp]
theorem transposeTensor_identityTensor :
    transposeTensor (identityTensor (E := E)) = identityTensor := by
  ext v; simp [real_inner_comm]

end InnerProductIds

/-! ### Orthonormal-basis row representation -/

section OrthonormalRow

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector of left-curried row components of `T : Tensor E (q + 1)` along an orthonormal basis
`b : OrthonormalBasis ι ℝ E`. -/
def rowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ} (T : Tensor E (q + 1)) : ι → Tensor E q :=
  fun i ↦ T.curryLeft (b i)

theorem rowComponents_def (b : OrthonormalBasis ι ℝ E) {q : ℕ} (T : Tensor E (q + 1)) :
    rowComponents b T = fun i ↦ T.curryLeft (b i) := rfl

@[simp]
theorem rowComponents_apply (b : OrthonormalBasis ι ℝ E) {q : ℕ} (T : Tensor E (q + 1)) (i : ι)
    (m : Fin q → E) : rowComponents b T i m = T (Fin.cons (b i) m) := rfl

/-- Assemble a `(q + 1)`-tensor from its `ι`-indexed row components `r : ι → Tensor E q` along an
orthonormal basis `b : OrthonormalBasis ι ℝ E`. -/
def ofRowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ} (r : ι → Tensor E q) :
    Tensor E (q + 1) :=
  ∑ i : ι, ((innerSL ℝ (b i)).smulRight (r i)).uncurryLeft

theorem ofRowComponents_def (b : OrthonormalBasis ι ℝ E) {q : ℕ} (r : ι → Tensor E q) :
    ofRowComponents b r = ∑ i : ι, ((innerSL ℝ (b i)).smulRight (r i)).uncurryLeft := rfl

@[simp]
theorem ofRowComponents_apply (b : OrthonormalBasis ι ℝ E) {q : ℕ} (r : ι → Tensor E q)
    (v : Fin (q + 1) → E) :
    ofRowComponents b r v = ∑ i : ι, ⟪b i, v 0⟫_ℝ * r i (Fin.tail v) := by
  simp [ofRowComponents_def, sum_apply, smul_eq_mul]

/-- Recursive evaluation formula expanding `T v` in terms of its row components along `b`. -/
theorem eval_eq_sum_rowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ} (T : Tensor E (q + 1))
    (v : Fin (q + 1) → E) :
    T v = ∑ i : ι, ⟪b i, v 0⟫_ℝ * rowComponents b T i (Fin.tail v) := by
  have hv0 : v 0 = ∑ i : ι, ⟪b i, v 0⟫_ℝ • b i := (b.sum_repr' (v 0)).symm
  conv_lhs => rw [← Fin.cons_self_tail v, hv0]
  change (T.curryLeft (∑ i : ι, ⟪b i, v 0⟫_ℝ • b i)) (Fin.tail v) = _
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]; rfl

@[simp]
theorem rowComponents_ofRowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ}
    (r : ι → Tensor E q) : rowComponents b (ofRowComponents b r) = r := by
  classical
  ext j m
  simp [rowComponents_apply, ofRowComponents_apply, b.inner_eq_ite]

@[simp]
theorem ofRowComponents_rowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ}
    (T : Tensor E (q + 1)) : ofRowComponents b (rowComponents b T) = T := by
  ext v; rw [ofRowComponents_apply, ← eval_eq_sum_rowComponents b T v]

/-- Linear equivalence between `Tensor E (q + 1)` and `ι → Tensor E q` via row components along
an orthonormal basis `b`. -/
def rowEquiv (b : OrthonormalBasis ι ℝ E) (q : ℕ) : Tensor E (q + 1) ≃ₗ[ℝ] (ι → Tensor E q) where
  toFun := rowComponents b
  invFun := ofRowComponents b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := ofRowComponents_rowComponents b
  right_inv := rowComponents_ofRowComponents b

@[simp] theorem rowEquiv_apply (b : OrthonormalBasis ι ℝ E) (q : ℕ) (T : Tensor E (q + 1)) :
    rowEquiv b q T = rowComponents b T := rfl
@[simp] theorem rowEquiv_symm_apply (b : OrthonormalBasis ι ℝ E) (q : ℕ) (r : ι → Tensor E q) :
    (rowEquiv b q).symm r = ofRowComponents b r := rfl

/-- Left insertion expressed as a linear combination of the row components along `b`. -/
theorem leftInsert_eq_sum_rowComponents (b : OrthonormalBasis ι ℝ E) {q : ℕ}
    (T : Tensor E (q + 1)) (v : E) :
    leftInsert T v = ∑ i : ι, ⟪b i, v⟫_ℝ • rowComponents b T i := by
  have hv : v = ∑ i : ι, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  rw [leftInsert_def]; conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; rfl

/-- Riesz representative of a rank-`1` tensor expanded along an orthonormal basis `b`. -/
theorem vecOfCovector_eq_sum [CompleteSpace E] (b : OrthonormalBasis ι ℝ E) (T : Tensor E 1) :
    vecOfCovector E T = ∑ i : ι, T (fun _ ↦ b i) • b i := by
  conv_lhs => rw [← b.sum_repr' (vecOfCovector E T)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_comm, inner_vecOfCovector]

end OrthonormalRow

/-! ### Basis-independent Frobenius inner product, contractions, and `circProd` -/

section TensorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def frobInnerAux {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (q : ℕ) → Tensor E q → Tensor E q → ℝ
  | 0, S, T => S 0 * T 0
  | q + 1, S, T => ∑ i : ι, frobInnerAux b q (S.curryLeft (b i)) (T.curryLeft (b i))

private lemma frobInnerAux_add_left {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ {q : ℕ} (S₁ S₂ T : Tensor E q),
      frobInnerAux b q (S₁ + S₂) T = frobInnerAux b q S₁ T + frobInnerAux b q S₂ T
  | 0, _, _, _ => by simp [frobInnerAux, add_mul]
  | q + 1, S₁, S₂, T => by
    simp only [frobInnerAux]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      frobInnerAux_add_left b (S₁.curryLeft (b i)) (S₂.curryLeft (b i)) (T.curryLeft (b i))

private lemma frobInnerAux_add_right {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ {q : ℕ} (S T₁ T₂ : Tensor E q),
      frobInnerAux b q S (T₁ + T₂) = frobInnerAux b q S T₁ + frobInnerAux b q S T₂
  | 0, _, _, _ => by simp [frobInnerAux, mul_add]
  | q + 1, S, T₁, T₂ => by
    simp only [frobInnerAux]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      frobInnerAux_add_right b (S.curryLeft (b i)) (T₁.curryLeft (b i)) (T₂.curryLeft (b i))

private lemma frobInnerAux_smul_left {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ {q : ℕ} (c : ℝ) (S T : Tensor E q), frobInnerAux b q (c • S) T = c * frobInnerAux b q S T
  | 0, _, _, _ => by simp [frobInnerAux, mul_assoc]
  | q + 1, c, S, T => by
    simp only [frobInnerAux, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      frobInnerAux_smul_left b c (S.curryLeft (b i)) (T.curryLeft (b i))

private lemma frobInnerAux_smul_right {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ {q : ℕ} (c : ℝ) (S T : Tensor E q), frobInnerAux b q S (c • T) = c * frobInnerAux b q S T
  | 0, _, _, _ => by simp [frobInnerAux]; ring
  | q + 1, c, S, T => by
    simp only [frobInnerAux, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      frobInnerAux_smul_right b c (S.curryLeft (b i)) (T.curryLeft (b i))

private lemma frobInnerAux_sum_left {ι κ : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : Finset κ) {q : ℕ} (U : κ → Tensor E q) (V : Tensor E q) :
    frobInnerAux b q (∑ j ∈ s, U j) V = ∑ j ∈ s, frobInnerAux b q (U j) V := by
  induction s using Finset.cons_induction with
  | empty => simpa using frobInnerAux_smul_left b 0 0 V
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, frobInnerAux_add_left, ih]

private lemma frobInnerAux_sum_right {ι κ : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : Finset κ) {q : ℕ} (U : Tensor E q) (V : κ → Tensor E q) :
    frobInnerAux b q U (∑ k ∈ s, V k) = ∑ k ∈ s, frobInnerAux b q U (V k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using frobInnerAux_smul_right b 0 U 0
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, frobInnerAux_add_right, ih]

private lemma frobInnerAux_eq_frobInnerAux {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : OrthonormalBasis ι₁ ℝ E) (b : OrthonormalBasis ι₂ ℝ E) :
    ∀ {q : ℕ} (S T : Tensor E q), frobInnerAux a q S T = frobInnerAux b q S T
  | 0, _, _ => rfl
  | q + 1, S, T => by
    classical
    simp only [frobInnerAux]
    have hterm : ∀ i : ι₁,
        frobInnerAux a q (S.curryLeft (a i)) (T.curryLeft (a i)) =
          ∑ j : ι₂, ∑ k : ι₂, (⟪b j, a i⟫_ℝ * ⟪b k, a i⟫_ℝ) *
            frobInnerAux a q (S.curryLeft (b j)) (T.curryLeft (b k)) := by
      intro i
      conv_lhs => rw [← b.sum_repr' (a i)]
      have hS : S.curryLeft (∑ j : ι₂, ⟪b j, a i⟫_ℝ • b j) =
          ∑ j : ι₂, ⟪b j, a i⟫_ℝ • S.curryLeft (b j) := by simp_rw [map_sum, map_smul]
      have hT : T.curryLeft (∑ k : ι₂, ⟪b k, a i⟫_ℝ • b k) =
          ∑ k : ι₂, ⟪b k, a i⟫_ℝ • T.curryLeft (b k) := by simp_rw [map_sum, map_smul]
      rw [hS, hT, frobInnerAux_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobInnerAux_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [frobInnerAux_smul_left, frobInnerAux_smul_right]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ j : ι₂, ∑ k : ι₂, (∑ i : ι₁, ⟪b j, a i⟫_ℝ * ⟪a i, b k⟫_ℝ) *
        frobInnerAux a q (S.curryLeft (b j)) (T.curryLeft (b k))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b k) (a i)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjk : ∀ k : ι₂, (∑ i : ι₁, ⟪b j, a i⟫_ℝ * ⟪a i, b k⟫_ℝ) *
          frobInnerAux a q (S.curryLeft (b j)) (T.curryLeft (b k)) =
            if k = j then frobInnerAux a q (S.curryLeft (b j)) (T.curryLeft (b j)) else 0 := by
        intro k; rw [a.sum_inner_mul_inner (b j) (b k), b.inner_eq_ite]
        by_cases h : k = j
        · subst h; simp
        · simp [Ne.symm h, h]
      simp_rw [hjk, Finset.sum_ite_eq']
      simp [frobInnerAux_eq_frobInnerAux a b]

variable [FiniteDimensional ℝ E]

/-- Basis-independent Frobenius inner product on rank-`q` tensors over `E`. -/
def frobInner {q : ℕ} (S T : Tensor E q) : ℝ :=
  match q with
  | 0 => S 0 * T 0
  | _ + 1 => ∑ i, frobInner (S.curryLeft (stdOrthonormalBasis ℝ E i))
      (T.curryLeft (stdOrthonormalBasis ℝ E i))

private lemma frobInner_eq_frobInnerAux :
    ∀ {q : ℕ} (S T : Tensor E q),
      frobInner S T = frobInnerAux (stdOrthonormalBasis ℝ E) q S T
  | 0, _, _ => rfl
  | q + 1, S, T => by
    simp only [frobInner, frobInnerAux]
    exact Finset.sum_congr rfl fun i _ ↦ frobInner_eq_frobInnerAux _ _

/-- Basis-independent Frobenius squared norm `frobInner T T` of a rank-`q` tensor. -/
def frobNormSq {q : ℕ} (T : Tensor E q) : ℝ := frobInner T T

theorem frobNormSq_def {q : ℕ} (T : Tensor E q) : frobNormSq T = frobInner T T := rfl

/-- Frobenius inner product of rank-`0` tensors is the product of their scalar values. -/
theorem frobInner_zero (S T : Tensor E 0) : frobInner S T = S 0 * T 0 := rfl

/-- Recursive orthonormal-basis expansion of `frobInner` in terms of `curryLeft`. -/
theorem frobInner_succ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {q : ℕ}
    (S T : Tensor E (q + 1)) :
    frobInner S T = ∑ i : ι, frobInner (S.curryLeft (b i)) (T.curryLeft (b i)) := by
  rw [frobInner_eq_frobInnerAux, frobInnerAux_eq_frobInnerAux (stdOrthonormalBasis ℝ E) b S T,
    frobInnerAux]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_eq_frobInnerAux, frobInnerAux_eq_frobInnerAux b (stdOrthonormalBasis ℝ E) _ _]

/-- Frobenius inner product of rank-`1` tensors along any orthonormal basis `b`. -/
theorem frobInner_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (S T : Tensor E 1) :
    frobInner S T = ∑ i : ι, S (fun _ ↦ b i) * T (fun _ ↦ b i) := by
  rw [frobInner_succ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_zero]; simp only [ContinuousMultilinearMap.curryLeft_apply]
  congr 1 <;> exact congrArg _ (funext fun k ↦ by fin_cases k; rfl)

/-- Basis invariance of `frobInner`: explicit full sum over multi-indices `Fin q → ι` in any
orthonormal basis `b : OrthonormalBasis ι ℝ E`. -/
theorem frobInner_eq_sum_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∀ {q : ℕ} (S T : Tensor E q),
      frobInner S T = ∑ f : Fin q → ι, S (b ∘ f) * T (b ∘ f)
  | 0, S, T => by
    rw [frobInner_zero, Fintype.sum_unique]
    congr 1 <;> exact congrArg _ (Subsingleton.elim _ _)
  | q + 1, S, T => by
    rw [frobInner_succ b]
    have hstep : ∀ i : ι,
        frobInner (S.curryLeft (b i)) (T.curryLeft (b i)) =
          ∑ f : Fin q → ι, S (b ∘ Fin.cons i f) * T (b ∘ Fin.cons i f) := by
      intro i; rw [frobInner_eq_sum_basis b (S.curryLeft (b i)) (T.curryLeft (b i))]
      refine Finset.sum_congr rfl fun f _ ↦ ?_; simp [Fin.comp_cons]
    simp_rw [hstep, ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ ι)).symm _ _ fun g ↦ by
      simp [Fin.cons_self_tail]

/-- Recursive orthonormal-basis expansion of `frobInner` in terms of `rightInsert`. -/
theorem frobInner_succ_right {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {q : ℕ}
    (S T : Tensor E (q + 1)) :
    frobInner S T = ∑ i : ι, frobInner (rightInsert S (b i)) (rightInsert T (b i)) := by
  rw [frobInner_eq_sum_basis b]
  have hstep : ∀ i : ι,
      frobInner (rightInsert S (b i)) (rightInsert T (b i)) =
        ∑ f : Fin q → ι, S (b ∘ Fin.snoc f i) * T (b ∘ Fin.snoc f i) := by
    intro i; rw [frobInner_eq_sum_basis b (rightInsert S (b i)) (rightInsert T (b i))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; simp [Fin.comp_snoc]
  simp_rw [hstep, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ ι)).symm _ _ fun g ↦ by
    simp [Fin.snoc_init_self]

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm : ∀ {q : ℕ} (S T : Tensor E q), frobInner S T = frobInner T S
  | 0, S, T => by simp [frobInner_zero, mul_comm]
  | q + 1, S, T => by
    rw [frobInner_succ (stdOrthonormalBasis ℝ E), frobInner_succ (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_congr rfl fun i _ ↦ frobInner_comm _ _

@[simp] theorem frobInner_add_left {q : ℕ} (S₁ S₂ T : Tensor E q) :
    frobInner (S₁ + S₂) T = frobInner S₁ T + frobInner S₂ T := by
  simp_rw [frobInner_eq_frobInnerAux]; exact frobInnerAux_add_left _ S₁ S₂ T
@[simp] theorem frobInner_add_right {q : ℕ} (S T₁ T₂ : Tensor E q) :
    frobInner S (T₁ + T₂) = frobInner S T₁ + frobInner S T₂ := by
  simp_rw [frobInner_eq_frobInnerAux]; exact frobInnerAux_add_right _ S T₁ T₂
@[simp] theorem frobInner_smul_left {q : ℕ} (c : ℝ) (S T : Tensor E q) :
    frobInner (c • S) T = c * frobInner S T := by
  simp_rw [frobInner_eq_frobInnerAux]; exact frobInnerAux_smul_left _ c S T
@[simp] theorem frobInner_smul_right {q : ℕ} (c : ℝ) (S T : Tensor E q) :
    frobInner S (c • T) = c * frobInner S T := by
  simp_rw [frobInner_eq_frobInnerAux]; exact frobInnerAux_smul_right _ c S T
@[simp] theorem frobInner_neg_left {q : ℕ} (S T : Tensor E q) :
    frobInner (-S) T = -frobInner S T := by simpa using frobInner_smul_left (-1) S T
@[simp] theorem frobInner_neg_right {q : ℕ} (S T : Tensor E q) :
    frobInner S (-T) = -frobInner S T := by simpa using frobInner_smul_right (-1) S T
@[simp] theorem frobInner_sub_left {q : ℕ} (S₁ S₂ T : Tensor E q) :
    frobInner (S₁ - S₂) T = frobInner S₁ T - frobInner S₂ T := by
  rw [sub_eq_add_neg, frobInner_add_left, frobInner_neg_left, sub_eq_add_neg]
@[simp] theorem frobInner_sub_right {q : ℕ} (S T₁ T₂ : Tensor E q) :
    frobInner S (T₁ - T₂) = frobInner S T₁ - frobInner S T₂ := by
  rw [sub_eq_add_neg, frobInner_add_right, frobInner_neg_right, sub_eq_add_neg]
@[simp] theorem zero_frobInner {q : ℕ} (T : Tensor E q) :
    frobInner (0 : Tensor E q) T = 0 := by simpa using frobInner_smul_left 0 T T
@[simp] theorem frobInner_zero_right {q : ℕ} (S : Tensor E q) :
    frobInner S (0 : Tensor E q) = 0 := by simpa using frobInner_smul_right 0 S S

/-- Nonnegativity of `frobNormSq`. -/
theorem frobNormSq_nonneg {q : ℕ} (T : Tensor E q) : 0 ≤ frobNormSq T := by
  rw [frobNormSq_def, frobInner_eq_sum_basis (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positive definiteness of `frobNormSq`: `frobNormSq T = 0` if and only if `T = 0`. -/
@[simp]
theorem frobNormSq_eq_zero_iff : ∀ {q : ℕ} {T : Tensor E q}, frobNormSq T = 0 ↔ T = 0
  | 0, T => by
    rw [frobNormSq_def, frobInner_zero, mul_self_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    ext v; rw [Subsingleton.elim v 0]; exact h
  | q + 1, T => by
    let b := stdOrthonormalBasis ℝ E
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [frobNormSq_def, h]⟩
    rw [frobNormSq_def, frobInner_succ b] at h
    have hcomp := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      frobNormSq_nonneg (T.curryLeft (b i))).mp h
    have hrow : rowComponents b T = 0 := by
      ext1 i; exact frobNormSq_eq_zero_iff.mp (hcomp i (Finset.mem_univ i))
    rw [← ofRowComponents_rowComponents b T, hrow]; ext v; simp

/-- Frobenius pairing against `covectorOfVec E u` on the left evaluates `T` at `u`. -/
@[simp]
theorem frobInner_covectorOfVec_left (u : E) (T : Tensor E 1) :
    frobInner (covectorOfVec E u) T = T (fun _ ↦ u) := by
  let b := stdOrthonormalBasis ℝ E
  rw [frobInner_one b]
  have hu : u = ∑ i, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
  conv_rhs => rw [hu]
  change _ = (rankOneEquiv E T) (∑ i, ⟪b i, u⟫_ℝ • b i)
  have hsum : (rankOneEquiv E T) (∑ i, ⟪b i, u⟫_ℝ • b i) =
      ∑ i, (rankOneEquiv E T) (⟪b i, u⟫_ℝ • b i) :=
    map_sum (rankOneEquiv E T) (fun i ↦ ⟪b i, u⟫_ℝ • b i) Finset.univ
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, rankOneEquiv_apply, covectorOfVec_apply, real_inner_comm]

/-- Frobenius pairing against `covectorOfVec E u` on the right evaluates `T` at `u`. -/
@[simp]
theorem frobInner_covectorOfVec_right (T : Tensor E 1) (u : E) :
    frobInner T (covectorOfVec E u) = T (fun _ ↦ u) := by
  rw [frobInner_comm, frobInner_covectorOfVec_left]

/-- Frobenius pairing of two covectors recovers the inner product on `E`. -/
theorem frobInner_covectorOfVec (u v : E) :
    frobInner (covectorOfVec E u) (covectorOfVec E v) = ⟪u, v⟫_ℝ := by simp

/-- Invariance of `frobInner` under index permutations (`domDomCongr`). -/
theorem frobInner_domDomCongr {q₁ q₂ : ℕ} (e : Fin q₁ ≃ Fin q₂) (S T : Tensor E q₁) :
    frobInner (S.domDomCongr e) (T.domDomCongr e) = frobInner S T := by
  let b := stdOrthonormalBasis ℝ E
  rw [frobInner_eq_sum_basis b, frobInner_eq_sum_basis b]
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin (Module.finrank ℝ E)))).symm
    _ _ fun _ ↦ rfl

@[simp] theorem frobInner_castTensor {q₁ q₂ : ℕ} (h : q₁ = q₂) (S T : Tensor E q₁) :
    frobInner (castTensor E h S) (castTensor E h T) = frobInner S T :=
  frobInner_domDomCongr (finCongr h) S T

@[simp] theorem frobNormSq_castTensor {q₁ q₂ : ℕ} (h : q₁ = q₂) (T : Tensor E q₁) :
    frobNormSq (castTensor E h T) = frobNormSq T := frobInner_castTensor h T T

/-- Transposition preserves the Frobenius inner product on rank-`2` tensors. -/
@[simp] theorem frobInner_transposeTensor (S T : Tensor E 2) :
    frobInner (transposeTensor S) (transposeTensor T) = frobInner S T :=
  frobInner_domDomCongr (Equiv.swap 0 1) S T

/-- The Frobenius squared norm of `identityTensor` equals `Module.finrank ℝ E`. -/
theorem frobNormSq_identityTensor :
    frobNormSq (identityTensor (E := E)) = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [frobNormSq_def, frobInner_succ b]
  simp

/-- `frobInner S` as a continuous linear functional `Tensor E q →L[ℝ] ℝ`. -/
def frobInnerCLM {q : ℕ} (S : Tensor E q) : Tensor E q →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ frobInner S T
      map_add' := frobInner_add_right S
      map_smul' := fun c T ↦ by simp }
    (∑ f : Fin q → Fin (Module.finrank ℝ E), |S (stdOrthonormalBasis ℝ E ∘ f)|)
    (fun T ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let b := stdOrthonormalBasis ℝ E
      rw [Real.norm_eq_abs, frobInner_eq_sum_basis b]
      calc |∑ f, S (b ∘ f) * T (b ∘ f)|
          ≤ ∑ f, |S (b ∘ f) * T (b ∘ f)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ f, |S (b ∘ f)| * ‖T (b ∘ f)‖ := by
            refine Finset.sum_congr rfl fun f _ ↦ by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ∑ f, |S (b ∘ f)| * ‖T‖ := by
            refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc ‖T (b ∘ f)‖ ≤ ‖T‖ * ∏ k, ‖b (f k)‖ := T.le_opNorm _
              _ = ‖T‖ := by simp [b.norm_eq_one]
        _ = (∑ f, |S (b ∘ f)|) * ‖T‖ := by rw [Finset.sum_mul])

@[simp]
theorem frobInnerCLM_apply {q : ℕ} (S T : Tensor E q) : frobInnerCLM S T = frobInner S T := rfl

/-! ### Block contractions (`leftContract`, `rightContract`) -/

/-- Left contraction `leftContract S T : Tensor E r`, contracting the first `s` slots of
`T : Tensor E (s + r)` against `S : Tensor E s`. -/
def leftContract {s r : ℕ} (S : Tensor E s) (T : Tensor E (s + r)) : Tensor E r :=
  (frobInnerCLM S).compContinuousMultilinearMap
    (T.domDomCongr (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin s) (Fin r)))).currySum

/-- Right contraction `rightContract T S : Tensor E r`, contracting the last `s` slots of
`T : Tensor E (r + s)` against `S : Tensor E s`. -/
def rightContract {r s : ℕ} (T : Tensor E (r + s)) (S : Tensor E s) : Tensor E r :=
  (frobInnerCLM S).compContinuousMultilinearMap (T.domDomCongr finSumFinEquiv.symm).currySum

theorem leftContract_def {s r : ℕ} (S : Tensor E s) (T : Tensor E (s + r)) :
    leftContract S T = (frobInnerCLM S).compContinuousMultilinearMap
      (T.domDomCongr (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin s) (Fin r)))).currySum :=
  rfl

theorem rightContract_def {r s : ℕ} (T : Tensor E (r + s)) (S : Tensor E s) :
    rightContract T S = (frobInnerCLM S).compContinuousMultilinearMap
      (T.domDomCongr finSumFinEquiv.symm).currySum := rfl

@[simp]
theorem leftContract_apply {s r : ℕ} (S : Tensor E s) (T : Tensor E (s + r)) (m : Fin r → E) :
    leftContract S T m = frobInner S (fixRight T m) := rfl

@[simp]
theorem rightContract_apply {r s : ℕ} (T : Tensor E (r + s)) (S : Tensor E s) (m : Fin r → E) :
    rightContract T S m = frobInner (fixLeft T m) S := frobInner_comm S (fixLeft T m)

/-- Basis-independent coordinate sum formula for `leftContract` in any orthonormal basis `b`. -/
theorem leftContract_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {s r : ℕ}
    (S : Tensor E s) (T : Tensor E (s + r)) (m : Fin r → E) :
    leftContract S T m = ∑ f : Fin s → ι, S (b ∘ f) * T (Fin.append (b ∘ f) m) := by
  rw [leftContract_apply, frobInner_eq_sum_basis b]; simp [fixRight_apply]

/-- Basis-independent coordinate sum formula for `rightContract` in any orthonormal basis `b`. -/
theorem rightContract_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {r s : ℕ}
    (T : Tensor E (r + s)) (S : Tensor E s) (m : Fin r → E) :
    rightContract T S m = ∑ f : Fin s → ι, T (Fin.append m (b ∘ f)) * S (b ∘ f) := by
  rw [rightContract_apply, frobInner_eq_sum_basis b]; simp [fixLeft_apply]

@[simp] theorem leftContract_add_left {s r : ℕ} (S₁ S₂ : Tensor E s) (T : Tensor E (s + r)) :
    leftContract (S₁ + S₂) T = leftContract S₁ T + leftContract S₂ T := by ext m; simp
@[simp] theorem leftContract_add_right {s r : ℕ} (S : Tensor E s) (T₁ T₂ : Tensor E (s + r)) :
    leftContract S (T₁ + T₂) = leftContract S T₁ + leftContract S T₂ := by
  ext m; have hfix : fixRight (T₁ + T₂) m = fixRight T₁ m + fixRight T₂ m := by ext u; simp
  simp [hfix]
@[simp] theorem leftContract_smul_left {s r : ℕ} (c : ℝ) (S : Tensor E s) (T : Tensor E (s + r)) :
    leftContract (c • S) T = c • leftContract S T := by ext m; simp
@[simp] theorem leftContract_smul_right {s r : ℕ} (c : ℝ) (S : Tensor E s)
    (T : Tensor E (s + r)) : leftContract S (c • T) = c • leftContract S T := by
  ext m; have hfix : fixRight (c • T) m = c • fixRight T m := by ext u; simp
  simp [hfix]
@[simp] theorem zero_leftContract {s r : ℕ} (T : Tensor E (s + r)) :
    leftContract (0 : Tensor E s) T = 0 := by ext m; simp
@[simp] theorem leftContract_zero_tensor {s r : ℕ} (S : Tensor E s) :
    leftContract S (0 : Tensor E (s + r)) = 0 := by
  simpa using leftContract_smul_right (0 : ℝ) S 0

@[simp] theorem rightContract_add_left {r s : ℕ} (T₁ T₂ : Tensor E (r + s)) (S : Tensor E s) :
    rightContract (T₁ + T₂) S = rightContract T₁ S + rightContract T₂ S := by
  ext m; have hfix : fixLeft (T₁ + T₂) m = fixLeft T₁ m + fixLeft T₂ m := by ext u; simp
  simp [hfix]
@[simp] theorem rightContract_add_right {r s : ℕ} (T : Tensor E (r + s)) (S₁ S₂ : Tensor E s) :
    rightContract T (S₁ + S₂) = rightContract T S₁ + rightContract T S₂ := by ext m; simp
@[simp] theorem rightContract_smul_left {r s : ℕ} (c : ℝ) (T : Tensor E (r + s)) (S : Tensor E s) :
    rightContract (c • T) S = c • rightContract T S := by
  ext m; have hfix : fixLeft (c • T) m = c • fixLeft T m := by ext u; simp
  simp [hfix]
@[simp] theorem rightContract_smul_right {r s : ℕ} (c : ℝ) (T : Tensor E (r + s))
    (S : Tensor E s) : rightContract T (c • S) = c • rightContract T S := by ext m; simp
@[simp] theorem zero_rightContract {r s : ℕ} (S : Tensor E s) :
    rightContract (0 : Tensor E (r + s)) S = 0 := by
  simpa using rightContract_smul_left (0 : ℝ) 0 S
@[simp] theorem rightContract_zero_tensor {r s : ℕ} (T : Tensor E (r + s)) :
    rightContract T (0 : Tensor E s) = 0 := by ext m; simp

/-- Rank-`0` base case of `leftContract`. -/
theorem leftContract_zero {r : ℕ} (S : Tensor E 0) (T : Tensor E (0 + r)) :
    leftContract S T = S 0 • castTensor E (Nat.zero_add r) T := by
  ext m
  simp only [leftContract_apply, frobInner_zero, fixRight_apply, smul_apply, smul_eq_mul,
    castTensor_apply]
  rw [Subsingleton.elim (0 : Fin 0 → E) Fin.elim0, Fin.elim0_append]

/-- Recursive orthonormal-basis step for `leftContract` at contraction rank `s + 1`. -/
theorem leftContract_succ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {s r : ℕ}
    (S : Tensor E (s + 1)) (T : Tensor E ((s + 1) + r)) :
    leftContract S T = ∑ i : ι, leftContract (S.curryLeft (b i))
      ((castTensor E (Nat.succ_add s r) T).curryLeft (b i)) := by
  ext m; rw [sum_apply, leftContract_apply, frobInner_succ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [leftContract_apply]; congr 1; ext u; simp [append_cons_cast_succ_add]

/-- When `r = 0`, `rightContract T S` evaluates to the Frobenius inner product of `T` and `S`. -/
theorem rightContract_zero_left {s : ℕ} (T : Tensor E (0 + s)) (S : Tensor E s) :
    rightContract T S 0 = frobInner (castTensor E (Nat.zero_add s) T) S := by
  rw [rightContract_apply]; congr 1; ext u
  rw [fixLeft_apply, castTensor_apply, Subsingleton.elim (0 : Fin 0 → E) Fin.elim0,
    Fin.elim0_append]

/-- Rank-`0` right factor base case of `rightContract`. -/
theorem rightContract_zero_right {r : ℕ} (T : Tensor E r) (S : Tensor E 0) :
    rightContract T S = S 0 • T := by
  ext m; simp only [rightContract_apply, frobInner_zero, fixLeft_apply, smul_apply, smul_eq_mul]
  rw [Subsingleton.elim (0 : Fin 0 → E) Fin.elim0, Fin.append_elim0]
  have hm : m ∘ Fin.cast (Nat.add_zero r) = m := by ext i; rfl
  rw [hm, mul_comm]

/-- Recursive left-currying formula for `rightContract` when the remaining rank is `r + 1`. -/
theorem rightContract_succ {r s : ℕ} (T : Tensor E ((r + 1) + s)) (S : Tensor E s) (v : E) :
    (rightContract T S).curryLeft v =
      rightContract ((castTensor E (Nat.succ_add r s) T).curryLeft v) S := by
  ext m; simp only [ContinuousMultilinearMap.curryLeft_apply, rightContract_apply]
  congr 1; ext u; simp [append_cons_cast_succ_add]

/-- Recursive orthonormal-basis step for `rightContract` at contraction rank `s + 1`. -/
theorem rightContract_succ_right {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {r s : ℕ}
    (T : Tensor E (r + (s + 1))) (S : Tensor E (s + 1)) :
    rightContract T S = ∑ i : ι, rightContract (rightInsert T (b i)) (rightInsert S (b i)) := by
  ext m; rw [sum_apply, rightContract_apply, frobInner_succ_right b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rightContract_apply]; congr 1; ext u; simp [Fin.append_snoc]

/-- Left contraction by `covectorOfVec E u` equals left vector insertion of `u`. -/
theorem leftContract_one_covector {r : ℕ} (u : E) (T : Tensor E (1 + r)) :
    leftContract (covectorOfVec E u) T = leftInsert (castTensor E (Nat.one_add r) T) u := by
  ext m
  rw [leftContract_apply, frobInner_covectorOfVec_left, fixRight_apply, leftInsert_apply,
    castTensor_apply, Fin.append_left_eq_cons]

/-- Right contraction by `covectorOfVec E u` equals right vector insertion of `u`. -/
theorem rightContract_one_covector {r : ℕ} (T : Tensor E (r + 1)) (u : E) :
    rightContract T (covectorOfVec E u) = rightInsert T u := by
  ext m
  rw [rightContract_apply, frobInner_covectorOfVec_right, fixLeft_apply, rightInsert_apply,
    Fin.append_right_eq_snoc]

/-- Associativity between right insertion and left contraction: `rightInsert` into the remaining
slots of `leftContract S T` commutes with `leftContract S`. -/
theorem rightInsert_leftContract {s r : ℕ} (S : Tensor E s) (T : Tensor E (s + (r + 1)))
    (v : E) :
    rightInsert (leftContract S T) v = leftContract S (rightInsert T v) := by
  ext m; rw [rightInsert_apply, leftContract_apply, leftContract_apply]
  congr 1; ext u; simp [Fin.append_snoc]

/-! ### Single contraction product (`circProd`) and associativity -/

/-- Single contraction product `T ○ S : Tensor E (q + s)` contracting the last slot of
`T : Tensor E (q + 1)` with the first slot of `S : Tensor E (s + 1)`. -/
def circProd {q s : ℕ} (T : Tensor E (q + 1)) (S : Tensor E (s + 1)) : Tensor E (q + s) :=
  ∑ i : Fin (Module.finrank ℝ E),
    outerProd (rightInsert T (stdOrthonormalBasis ℝ E i))
      (S.curryLeft (stdOrthonormalBasis ℝ E i))

theorem circProd_def {q s : ℕ} (T : Tensor E (q + 1)) (S : Tensor E (s + 1)) :
    circProd T S = ∑ i : Fin (Module.finrank ℝ E),
      outerProd (rightInsert T (stdOrthonormalBasis ℝ E i))
        (S.curryLeft (stdOrthonormalBasis ℝ E i)) := rfl

/-- Basis invariance of `circProd`: expansion in any orthonormal basis `b`. -/
theorem circProd_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {q s : ℕ}
    (T : Tensor E (q + 1)) (S : Tensor E (s + 1)) :
    circProd T S = ∑ i : ι, outerProd (rightInsert T (b i)) (S.curryLeft (b i)) := by
  ext v
  simp only [circProd_def, sum_apply, outerProd_apply, rightInsert_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  let fL : Tensor E 1 := (rankOneEquiv E).symm (T.curryRight (v ∘ Fin.castAdd s))
  let gL : Tensor E 1 := (rankOneEquiv E).symm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s ↦ E) ℝ (v ∘ Fin.natAdd q) ∘L S.curryLeft)
  have hfL : ∀ w : E, fL (fun _ ↦ w) = T (Fin.snoc (v ∘ Fin.castAdd s) w) := fun _ ↦ rfl
  have hgL : ∀ w : E, gL (fun _ ↦ w) = S (Fin.cons w (v ∘ Fin.natAdd q)) := fun _ ↦ rfl
  have h1 : ∑ i : Fin (Module.finrank ℝ E),
      T (Fin.snoc (v ∘ Fin.castAdd s) (stdOrthonormalBasis ℝ E i)) *
        S (Fin.cons (stdOrthonormalBasis ℝ E i) (v ∘ Fin.natAdd q)) = frobInner fL gL := by
    rw [frobInner_one (stdOrthonormalBasis ℝ E)]; simp_rw [hfL, hgL]
  have h2 : ∑ i : ι, T (Fin.snoc (v ∘ Fin.castAdd s) (b i)) *
      S (Fin.cons (b i) (v ∘ Fin.natAdd q)) = frobInner fL gL := by
    rw [frobInner_one b]; simp_rw [hfL, hgL]
  exact h1.trans h2.symm

@[simp]
theorem circProd_apply {q s : ℕ} (T : Tensor E (q + 1)) (S : Tensor E (s + 1))
    (v : Fin (q + s) → E) :
    circProd T S v = ∑ i : Fin (Module.finrank ℝ E),
      T (Fin.snoc (v ∘ Fin.castAdd s) (stdOrthonormalBasis ℝ E i)) *
        S (Fin.cons (stdOrthonormalBasis ℝ E i) (v ∘ Fin.natAdd q)) := by simp [circProd_def]

@[simp] theorem circProd_add_left {q s : ℕ} (T₁ T₂ : Tensor E (q + 1)) (S : Tensor E (s + 1)) :
    circProd (T₁ + T₂) S = circProd T₁ S + circProd T₂ S := by
  ext v; simp [add_mul, Finset.sum_add_distrib]
@[simp] theorem circProd_add_right {q s : ℕ} (T : Tensor E (q + 1)) (S₁ S₂ : Tensor E (s + 1)) :
    circProd T (S₁ + S₂) = circProd T S₁ + circProd T S₂ := by
  ext v; simp [mul_add, Finset.sum_add_distrib]
@[simp] theorem circProd_smul_left {q s : ℕ} (c : ℝ) (T : Tensor E (q + 1))
    (S : Tensor E (s + 1)) : circProd (c • T) S = c • circProd T S := by
  ext v; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem circProd_smul_right {q s : ℕ} (c : ℝ) (T : Tensor E (q + 1))
    (S : Tensor E (s + 1)) : circProd T (c • S) = c • circProd T S := by
  ext v; simp [mul_left_comm, Finset.mul_sum]
@[simp] theorem circProd_sub_left {q s : ℕ} (T₁ T₂ : Tensor E (q + 1)) (S : Tensor E (s + 1)) :
    circProd (T₁ - T₂) S = circProd T₁ S - circProd T₂ S := by
  rw [sub_eq_add_neg, circProd_add_left, ← neg_one_smul ℝ T₂, circProd_smul_left]
  simp [sub_eq_add_neg]
@[simp] theorem circProd_sub_right {q s : ℕ} (T : Tensor E (q + 1)) (S₁ S₂ : Tensor E (s + 1)) :
    circProd T (S₁ - S₂) = circProd T S₁ - circProd T S₂ := by
  rw [sub_eq_add_neg, circProd_add_right, ← neg_one_smul ℝ S₂, circProd_smul_right]
  simp [sub_eq_add_neg]
@[simp] theorem zero_circProd {q s : ℕ} (S : Tensor E (s + 1)) :
    circProd (0 : Tensor E (q + 1)) S = 0 := by simpa using circProd_smul_left (0 : ℝ) 0 S
@[simp] theorem circProd_zero {q s : ℕ} (T : Tensor E (q + 1)) :
    circProd T (0 : Tensor E (s + 1)) = 0 := by simpa using circProd_smul_right (0 : ℝ) T 0

/-- Contracting a covector `covectorOfVec E u` on the left with `S` equals left insertion of `u`
into `S`. -/
theorem circProd_zero_left {s : ℕ} (u : E) (S : Tensor E (s + 1)) :
    castTensor E (Nat.zero_add s) (circProd (covectorOfVec E u) S) = leftInsert S u := by
  let b := stdOrthonormalBasis ℝ E
  ext m
  have hm : m ∘ Fin.cast (Nat.zero_add s) ∘ Fin.natAdd 0 = m := by
    ext i; exact congrArg m (Fin.ext (Nat.zero_add _))
  rw [castTensor_apply, circProd_eq_sum b, sum_apply, leftInsert_apply]
  have hsnoc : ∀ i,
      Fin.snoc ((m ∘ Fin.cast (Nat.zero_add s)) ∘ Fin.castAdd s) (b i) = fun _ ↦ b i := by
    intro i; ext k; fin_cases k; exact Fin.snoc_last _ _
  have hterm : ∀ i,
      outerProd (rightInsert (covectorOfVec E u) (b i)) (S.curryLeft (b i))
          (m ∘ Fin.cast (Nat.zero_add s)) =
        ⟪b i, u⟫_ℝ * S.curryLeft (b i) m := by
    intro i
    rw [outerProd_apply, rightInsert_apply, hsnoc i, covectorOfVec_apply, real_inner_comm,
      Function.comp_assoc, hm]
  simp_rw [hterm]
  have hu : u = ∑ i, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
  conv_rhs => rw [hu]
  change _ = (S.curryLeft (∑ i, ⟪b i, u⟫_ℝ • b i)) m
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]

/-- Link between `circProd (covectorOfVec E u) S` and `leftContract (covectorOfVec E u)`. -/
theorem circProd_zero_left_eq_leftContract {s : ℕ} (u : E) (S : Tensor E (s + 1)) :
    castTensor E (Nat.zero_add s) (circProd (covectorOfVec E u) S) =
      leftContract (covectorOfVec E u) (castTensor E (Nat.add_comm s 1) S) := by
  rw [circProd_zero_left, leftContract_one_covector, castTensor_castTensor]; congr 1

/-- Contracting `T` on the right with `covectorOfVec E u` equals right insertion of `u` into
`T`. -/
theorem circProd_zero_right {q : ℕ} (T : Tensor E (q + 1)) (u : E) :
    circProd T (covectorOfVec E u) = rightInsert T u := by
  let b := stdOrthonormalBasis ℝ E
  ext m
  have hm : m ∘ Fin.castAdd 0 = m := by ext i; rfl
  rw [circProd_eq_sum b, sum_apply, rightInsert_apply]
  have hterm : ∀ i,
      outerProd (rightInsert T (b i)) ((covectorOfVec E u).curryLeft (b i)) m =
        T.curryRight m (⟪b i, u⟫_ℝ • b i) := by
    intro i
    rw [outerProd_apply, rightInsert_apply, hm, ContinuousMultilinearMap.curryLeft_apply,
      covectorOfVec_apply, Fin.cons_zero, mul_comm, real_inner_comm,
      ← ContinuousMultilinearMap.curryRight_apply, map_smul, smul_eq_mul]
  simp_rw [hterm]
  rw [← map_sum (T.curryRight m), b.sum_repr' u]
  rfl

/-- Contraction product of two rank-`2` elementary tensors `(u ⊗ v) ○ (w ⊗ z)`. -/
theorem circProd_outerProd_covector (u v w z : E) :
    circProd (outerProd (covectorOfVec E u) (covectorOfVec E v))
      (outerProd (covectorOfVec E w) (covectorOfVec E z)) =
      ⟪v, w⟫_ℝ • outerProd (covectorOfVec E u) (covectorOfVec E z) := by
  let b := stdOrthonormalBasis ℝ E
  ext m
  simp only [circProd_apply, outerProd_apply, snoc_comp_castAdd_one, snoc_comp_natAdd_one,
    cons_comp_castAdd_one, cons_comp_natAdd_one, covectorOfVec_apply, smul_apply, smul_eq_mul]
  calc ∑ i, ⟪u, (m ∘ Fin.castAdd 1) 0⟫_ℝ * ⟪v, b i⟫_ℝ *
        (⟪w, b i⟫_ℝ * ⟪z, (m ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) 0⟫_ℝ)
      = (∑ i, ⟪v, b i⟫_ℝ * ⟪b i, w⟫_ℝ) *
          (⟪u, (m ∘ Fin.castAdd 1) 0⟫_ℝ * ⟪z, (m ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) 0⟫_ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (b i) w]; ring
    _ = ⟪v, w⟫_ℝ *
          (⟪u, (m ∘ Fin.castAdd 1) 0⟫_ℝ * ⟪z, (m ∘ (Fin.natAdd 1 : Fin 1 → Fin 2)) 0⟫_ℝ) := by
        rw [b.sum_inner_mul_inner]

/-- Recursive left-currying identity for `circProd` when the left factor has rank `q + 2`. -/
theorem circProd_curryLeft {q s : ℕ} (T : Tensor E (q + 2)) (S : Tensor E (s + 1)) (v : E) :
    (castTensor E (Nat.succ_add q s) (circProd T S)).curryLeft v =
      circProd (T.curryLeft v) S := by
  ext m
  simp only [ContinuousMultilinearMap.curryLeft_apply, castTensor_apply, circProd_apply]
  rw [Function.comp_assoc, cons_cast_succ_add_comp_castAdd,
    Function.comp_assoc, cons_cast_succ_add_comp_natAdd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.cons_snoc_eq_snoc_cons]

/-- Right-unit identity for `circProd` with `identityTensor`. -/
@[simp]
theorem circProd_identity_right {q : ℕ} (T : Tensor E (q + 1)) :
    circProd T (identityTensor (E := E)) = T := by
  let b := stdOrthonormalBasis ℝ E
  ext v
  rw [circProd_eq_sum b, sum_apply]
  have hterm : ∀ i,
      outerProd (rightInsert T (b i)) ((identityTensor (E := E)).curryLeft (b i)) v =
        T.curryRight (Fin.init v) (⟪b i, v (Fin.last q)⟫_ℝ • b i) := by
    intro i
    rw [outerProd_apply, rightInsert_apply, curryLeft_identityTensor, covectorOfVec_apply]
    have hlast : v (Fin.natAdd q 0) = v (Fin.last q) := congrArg v (Fin.ext (Nat.add_zero q))
    change T (Fin.snoc (Fin.init v) (b i)) * ⟪b i, v (Fin.natAdd q 0)⟫_ℝ = _
    rw [hlast, ← ContinuousMultilinearMap.curryRight_apply, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← map_sum (T.curryRight (Fin.init v)), b.sum_repr' (v (Fin.last q))]
  exact congrArg T (Fin.snoc_init_self v)

/-- Left-unit identity for `circProd` with `identityTensor`. -/
@[simp]
theorem circProd_identity_left {s : ℕ} (S : Tensor E (s + 1)) :
    castTensor E (Nat.add_comm 1 s) (circProd (identityTensor (E := E)) S) = S := by
  let b := stdOrthonormalBasis ℝ E
  ext v
  have h0 : ∀ i, Fin.snoc ((v ∘ Fin.cast (Nat.add_comm 1 s)) ∘ Fin.castAdd s) (b i) =
      ![v 0, b i] := fun i ↦ funext fun k ↦ by
    fin_cases k
    · change v (Fin.cast (Nat.add_comm 1 s) (Fin.castAdd s 0)) = v 0
      exact congrArg v (Fin.ext rfl)
    · exact Fin.snoc_last _ _
  have hcast : ∀ j : Fin s, Fin.cast (Nat.add_comm 1 s) (Fin.natAdd 1 j) = j.succ := fun j ↦ by
    ext; simp
  have h1 : v ∘ Fin.cast (Nat.add_comm 1 s) ∘ Fin.natAdd 1 = Fin.tail v := by
    ext j; exact congrArg v (hcast j)
  rw [castTensor_apply, circProd_eq_sum b, sum_apply]
  have hterm : ∀ i,
      outerProd (rightInsert (identityTensor (E := E)) (b i)) (S.curryLeft (b i))
          (v ∘ Fin.cast (Nat.add_comm 1 s)) =
        (⟪b i, v 0⟫_ℝ • S.curryLeft (b i)) (Fin.tail v) := by
    intro i
    rw [outerProd_apply, rightInsert_apply, h0 i, identityTensor_apply,
      show (![v 0, b i] : Fin 2 → E) 0 = v 0 from rfl,
      show (![v 0, b i] : Fin 2 → E) 1 = b i from rfl,
      real_inner_comm, Function.comp_assoc, h1, smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [← sum_apply]
  have hsum : (∑ i, ⟪b i, v 0⟫_ℝ • S.curryLeft (b i)) =
      S.curryLeft (∑ i, ⟪b i, v 0⟫_ℝ • b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
  rw [hsum, b.sum_repr' (v 0)]
  exact congrArg S (Fin.cons_self_tail v)

/-- **Associativity of `circProd` for middle rank ≥ 2**: for `T : Tensor E (q + 1)`,
`S : Tensor E (s + 2)`, and `R : Tensor E (r + 1)`, `(T ○ S) ○ R = T ○ (S ○ R)` up to
canonical rank reindexing. -/
theorem circProd_assoc {q s r : ℕ} (T : Tensor E (q + 1)) (S : Tensor E (s + 2))
    (R : Tensor E (r + 1)) :
    castTensor E (Nat.add_assoc q s r)
        (circProd (circProd T S : Tensor E (q + (s + 1))) R) =
      circProd T (castTensor E (Nat.succ_add s r) (circProd S R)) := by
  let b := stdOrthonormalBasis ℝ E
  ext v
  have hLHS_q : ∀ j,
      Fin.snoc ((v ∘ Fin.cast (Nat.add_assoc q s r)) ∘ Fin.castAdd r) (b j) ∘
        Fin.castAdd (s + 1) = v ∘ Fin.castAdd (s + r) := by
    intro j; rw [Fin.snoc_comp_castAdd]; ext i; refine congrArg v (Fin.ext ?_); simp
  have hLHS_s : ∀ j,
      Fin.snoc ((v ∘ Fin.cast (Nat.add_assoc q s r)) ∘ Fin.castAdd r) (b j) ∘ Fin.natAdd q =
        Fin.snoc (v ∘ Fin.natAdd q ∘ Fin.castAdd r) (b j) := by
    intro j; rw [Fin.snoc_comp_natAdd]; congr 1
  have hLHS_r : (v ∘ Fin.cast (Nat.add_assoc q s r)) ∘ Fin.natAdd (q.add s) =
      v ∘ Fin.natAdd q ∘ Fin.natAdd s := by
    ext i; refine congrArg v (Fin.ext ?_); simp [Nat.add_assoc]
  rw [castTensor_apply]
  conv_lhs => rw [circProd_eq_sum b]
  conv_rhs => rw [circProd_eq_sum b]
  rw [sum_apply, sum_apply]
  have hL : ∀ j,
      outerProd (rightInsert (circProd T S : Tensor E (q + (s + 1))) (b j)) (R.curryLeft (b j))
          (v ∘ Fin.cast (Nat.add_assoc q s r)) =
        ∑ i, T (Fin.snoc (v ∘ Fin.castAdd (s + r)) (b i)) *
          S (Fin.cons (b i) (Fin.snoc (v ∘ Fin.natAdd q ∘ Fin.castAdd r) (b j))) *
          R (Fin.cons (b j) (v ∘ Fin.natAdd q ∘ Fin.natAdd s)) := by
    intro j
    rw [outerProd_apply, rightInsert_apply, circProd_eq_sum b, sum_apply,
      ContinuousMultilinearMap.curryLeft_apply, hLHS_r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [outerProd_apply, rightInsert_apply, ContinuousMultilinearMap.curryLeft_apply,
      hLHS_q j, hLHS_s j]
  have hR : ∀ i,
      outerProd (rightInsert T (b i))
          ((castTensor E (Nat.succ_add s r) (circProd S R)).curryLeft (b i)) v =
        ∑ j, T (Fin.snoc (v ∘ Fin.castAdd (s + r)) (b i)) *
          (S (Fin.cons (b i) (Fin.snoc (v ∘ Fin.natAdd q ∘ Fin.castAdd r) (b j))) *
            R (Fin.cons (b j) (v ∘ Fin.natAdd q ∘ Fin.natAdd s))) := by
    intro i
    have hnat :
        (Fin.cons (b i) (v ∘ Fin.natAdd q) ∘ Fin.cast (Nat.succ_add s r)) ∘ Fin.natAdd s.succ =
          v ∘ Fin.natAdd q ∘ Fin.natAdd s := by
      rw [Function.comp_assoc]; exact cons_cast_succ_add_comp_natAdd _ _
    rw [outerProd_apply, rightInsert_apply, ContinuousMultilinearMap.curryLeft_apply,
      castTensor_apply, circProd_eq_sum b, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerProd_apply, rightInsert_apply, ContinuousMultilinearMap.curryLeft_apply,
      Function.comp_assoc, cons_cast_succ_add_comp_castAdd, hnat, Fin.cons_snoc_eq_snoc_cons]
    simp_rw [Function.comp_assoc]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end TensorAlgebra

/-! ### Non-vacuity witnesses and sharpness counterexamples -/

section Witnesses

/-- **Sharpness of middle-rank ≥ 2 associativity**: `circProd` is NOT associative when the middle
tensor has rank `1` (`q = 1, s = 0, r = 1`, i.e., ranks `2, 1, 2`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_circProd_assoc_rank_one :
    ∃ (T : Tensor (EuclideanSpace ℝ (Fin 2)) 2)
      (S : Tensor (EuclideanSpace ℝ (Fin 2)) 1)
      (R : Tensor (EuclideanSpace ℝ (Fin 2)) 2),
      circProd (circProd T S : Tensor (EuclideanSpace ℝ (Fin 2)) 1) R ≠
        circProd T (circProd S R) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : E₂ := b 0
  let e₁ : E₂ := b 1
  let T : Tensor E₂ 2 := outerProd (covectorOfVec E₂ e₀) (covectorOfVec E₂ e₁)
  let S : Tensor E₂ 1 := covectorOfVec E₂ e₁
  let R : Tensor E₂ 2 := outerProd (covectorOfVec E₂ e₁) (covectorOfVec E₂ e₁)
  refine ⟨T, S, R, ?_⟩
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := b.inner_eq_one 1
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := b.inner_eq_one 0
  have hTS : (circProd T S : Tensor E₂ 1) = covectorOfVec E₂ e₀ := by
    rw [circProd_zero_right]; ext v
    simp only [rightInsert_apply, T, outerProd_apply, snoc_comp_castAdd_one,
      snoc_comp_natAdd_one, covectorOfVec_apply, he₁₁, mul_one]
  have hSR : circProd S R = covectorOfVec E₂ e₁ := by
    have hcast : circProd S R = castTensor E₂ (Nat.zero_add 1) (circProd S R) := by ext v; rfl
    rw [hcast, show S = covectorOfVec E₂ e₁ from rfl, circProd_zero_left]; ext v
    simp only [leftInsert_apply, R, outerProd_apply, cons_comp_castAdd_one,
      cons_comp_natAdd_one, covectorOfVec_apply, he₁₁, one_mul]
  have hLHS : circProd (circProd T S : Tensor E₂ 1) R = 0 := by
    rw [hTS]
    have hcast : circProd (covectorOfVec E₂ e₀) R =
        castTensor E₂ (Nat.zero_add 1) (circProd (covectorOfVec E₂ e₀) R) := by ext v; rfl
    rw [hcast, circProd_zero_left]; ext v
    simp only [leftInsert_apply, R, outerProd_apply, cons_comp_castAdd_one,
      cons_comp_natAdd_one, covectorOfVec_apply, he₁₀, zero_mul, zero_apply]
  have hRHS : circProd T (circProd S R) = covectorOfVec E₂ e₀ := by
    rw [hSR, circProd_zero_right]; ext v
    simp only [rightInsert_apply, T, outerProd_apply, snoc_comp_castAdd_one,
      snoc_comp_natAdd_one, covectorOfVec_apply, he₁₁, mul_one]
  intro heq; rw [hLHS, hRHS] at heq
  have hval := congrArg (fun f : Tensor E₂ 1 ↦ f (fun _ ↦ e₀)) heq
  simp only [zero_apply, covectorOfVec_apply, he₀₀] at hval
  exact zero_ne_one hval

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 3)`: `circProd` is associative at middle rank `2`
with strictly positive Frobenius squared norm on the resulting rank-`2` tensor. -/
theorem exists_circProd_assoc_nontrivial_fin_three :
    ∃ (T : Tensor (EuclideanSpace ℝ (Fin 3)) 2)
      (S : Tensor (EuclideanSpace ℝ (Fin 3)) 2)
      (R : Tensor (EuclideanSpace ℝ (Fin 3)) 2),
      0 < frobNormSq (circProd (circProd T S : Tensor (EuclideanSpace ℝ (Fin 3)) 2) R) ∧
      castTensor (EuclideanSpace ℝ (Fin 3)) (Nat.add_assoc 1 0 1)
        (circProd (circProd T S : Tensor (EuclideanSpace ℝ (Fin 3)) 2) R) =
        circProd T (castTensor (EuclideanSpace ℝ (Fin 3)) (Nat.succ_add 0 1) (circProd S R)) := by
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e₀ : E₃ := b 0
  let e₁ : E₃ := b 1
  let e₂ : E₃ := b 2
  let T : Tensor E₃ 2 := outerProd (covectorOfVec E₃ e₀) (covectorOfVec E₃ e₁)
  let S : Tensor E₃ 2 := identityTensor
  let R : Tensor E₃ 2 := outerProd (covectorOfVec E₃ e₁) (covectorOfVec E₃ e₂)
  refine ⟨T, S, R, ?_, circProd_assoc T S R⟩
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := b.inner_eq_one 0
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := b.inner_eq_one 1
  have he₂₂ : ⟪e₂, e₂⟫_ℝ = 1 := b.inner_eq_one 2
  have hTSR : circProd (circProd T S : Tensor E₃ 2) R =
      outerProd (covectorOfVec E₃ e₀) (covectorOfVec E₃ e₂) := by
    rw [circProd_identity_right, circProd_outerProd_covector, he₁₁, one_smul]
  rw [hTSR]
  have hne : outerProd (covectorOfVec E₃ e₀) (covectorOfVec E₃ e₂) ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : Tensor E₃ 2 ↦ f ![e₀, e₂]) h0
    have ha : ![e₀, e₂] ∘ Fin.castAdd 1 = fun _ ↦ e₀ := funext fun i ↦ by fin_cases i; rfl
    have hb : ![e₀, e₂] ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ ↦ e₂ :=
      funext fun i ↦ by fin_cases i; rfl
    simp only [zero_apply] at hval
    rw [outerProd_apply, ha, hb] at hval
    simp only [covectorOfVec_apply, he₀₀, he₂₂, mul_one] at hval
    exact one_ne_zero hval
  exact lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm (frobNormSq_eq_zero_iff.not.mpr hne))

/-- Existence of a non-symmetric rank-`2` tensor on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_non_symmetric_rank_two_fin_two :
    ∃ T : Tensor (EuclideanSpace ℝ (Fin 2)) 2, transposeTensor T ≠ T := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : E₂ := b 0
  let e₁ : E₂ := b 1
  refine ⟨outerProd (covectorOfVec E₂ e₀) (covectorOfVec E₂ e₁), ?_⟩
  intro heq
  have hval := congrArg (fun f : Tensor E₂ 2 ↦ f ![e₀, e₁]) heq
  rw [transposeTensor_outerProd] at hval
  have ha : ![e₀, e₁] ∘ Fin.castAdd 1 = fun _ ↦ e₀ := funext fun i ↦ by fin_cases i; rfl
  have hb : ![e₀, e₁] ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) = fun _ ↦ e₁ :=
    funext fun i ↦ by fin_cases i; rfl
  rw [outerProd_apply, outerProd_apply, ha, hb] at hval
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := b.inner_eq_one 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := b.inner_eq_one 1
  simp only [covectorOfVec_apply, h01, h10, zero_mul, h00, h11, mul_one] at hval
  exact zero_ne_one hval

/-- Specialization of `frobNormSq_identityTensor` to `EuclideanSpace ℝ (Fin n)`. -/
theorem frobNormSq_identityTensor_fin (n : ℕ) :
    frobNormSq (identityTensor (E := EuclideanSpace ℝ (Fin n))) = n := by
  rw [frobNormSq_identityTensor, finrank_euclideanSpace_fin]

end Witnesses

end TensorCalculus

end
