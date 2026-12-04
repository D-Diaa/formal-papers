/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.WeilAlgebra
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Basic Weil Rigs and the Semiring Carrier of `WeilOne`

This module defines the objects of the category `Algebra.WeilOne` of basic Weil rigs over `ℕ`,
their basis monomials `Algebra.WeilOne.Monomial`, the finitely supported semiring presentation
`Algebra.WeilOne.Carrier`, the universal property `Algebra.WeilOne.liftRingHom`, and the
`Algebra.WeilAlgebra ℕ (Carrier X)` instance.

## Main declarations

* `Algebra.WeilOne`, `Algebra.WeilOne.W₀`, `Algebra.WeilOne.W`, `Algebra.WeilOne.Wₙ`: strict
  list-of-blocks presentation of basic Weil rigs over `ℕ`.
* `Algebra.WeilOne.Monomial`, `Algebra.WeilOne.Monomial.one`, `Algebra.WeilOne.Monomial.var`,
  `Algebra.WeilOne.Monomial.wnVar`, `Algebra.WeilOne.Monomial.mul?`,
  `Algebra.WeilOne.Monomial.pair`, `Algebra.WeilOne.Monomial.fst`,
  `Algebra.WeilOne.Monomial.snd`, `Algebra.WeilOne.Monomial.weight`: finite basis monomials and
  blockwise partial multiplication.
* `Algebra.WeilOne.Carrier`, `Algebra.WeilOne.coeff`, `Algebra.WeilOne.single`,
  `Algebra.WeilOne.var`, `Algebra.WeilOne.varWn`, `Algebra.WeilOne.instCommSemiringCarrier`:
  concrete `Finsupp` commutative semiring carrier.
* `Algebra.WeilOne.evalMonomial`, `Algebra.WeilOne.liftRingHom`, `Algebra.WeilOne.liftWnHom`,
  `Algebra.WeilOne.ringHom_ext`, `Algebra.WeilOne.ringHom_ext_wn`,
  `Algebra.WeilOne.instWeilAlgebra`: universal property and `ℕ`-Weil algebra structure.
-/

public section

namespace Algebra

/-- An object of the category `WeilOne` of basic Weil rigs over `ℕ`, strictly presented by a
list `dims` of positive block sizes `[n₀, ..., n_{k-1}]`. -/
@[ext] structure WeilOne : Type where
  /-- The list of generator counts in each tensor factor. -/
  dims : List ℕ+
  deriving DecidableEq

namespace WeilOne

/-- The empty tensor product `W₀ = ℕ`, serving as the monoidal unit and biterminal object. -/
abbrev W₀ : WeilOne := ⟨[]⟩

/-- Definitional unfolding of `W₀`. -/
theorem W₀_def : W₀ = ⟨[]⟩ := rfl

/-- The dual-number rig `W = ℕ[x]/(x^2)` with a single generator. -/
abbrev W : WeilOne := ⟨[1]⟩

/-- Definitional unfolding of `W`. -/
theorem W_def : W = ⟨[1]⟩ := rfl

/-- The basic `n`-generator Weil rig `W_n = ℕ[x₀, ..., x_{n-1}]/(x_i x_j)_{i, j}` (`W_0 = ℕ`). -/
@[expose] def Wₙ : ℕ → WeilOne
  | 0 => W₀
  | n + 1 => ⟨[⟨n + 1, Nat.succ_pos n⟩]⟩

/-- Definitional unfolding of `Wₙ`. -/
theorem Wₙ_def :
    Wₙ = fun n ↦ match n with | 0 => W₀ | n + 1 => ⟨[⟨n + 1, Nat.succ_pos n⟩]⟩ := rfl

/-- `Wₙ 0` equals the empty tensor product `W₀`. -/
@[simp] theorem Wₙ_zero : Wₙ 0 = W₀ := rfl

/-- `Wₙ 1` equals the dual-number rig `W`. -/
@[simp] theorem Wₙ_one : Wₙ 1 = W := rfl

/-- Explicit block presentation of `Wₙ (n + 1)`. -/
theorem Wₙ_succ (n : ℕ) : Wₙ (n + 1) = ⟨[⟨n + 1, Nat.succ_pos n⟩]⟩ := rfl

/-- `Wₙ (n + 1)` consists of a single block. -/
theorem Wₙ_succ_length (n : ℕ) : (Wₙ (n + 1)).dims.length = 1 := rfl

/-- Piecewise description of `Wₙ n`. -/
theorem Wₙ_eq_ite (n : ℕ) :
    Wₙ n = if h : n = 0 then ⟨[]⟩ else ⟨[⟨n, Nat.pos_of_ne_zero h⟩]⟩ := by
  cases n <;> simp [Wₙ, W₀]

scoped instance instNeZeroWDimsLength : NeZero W.dims.length := ⟨by decide⟩

scoped instance instNeZeroWnSuccDimsLength (n : ℕ) : NeZero (Wₙ (n + 1)).dims.length :=
  ⟨Nat.one_ne_zero⟩

/-- Index bounds for the single block and generator coordinates of `Wₙ k`. -/
theorem Wₙ_index_lt {k : ℕ} {i : Fin (Wₙ k).dims.length} (j : Fin (Wₙ k).dims[i]) :
    0 < k ∧ i.1 = 0 ∧ j.1 < k := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    exact ⟨Nat.succ_pos k', rfl, j.isLt⟩

/-- Basis monomials of `WeilOne.Carrier X`, choosing at most one generator per block. -/
@[ext] structure Monomial (X : WeilOne) : Type where
  /-- The generator index chosen in each block, or `none` if degree `0` there. -/
  toFun : ∀ i : Fin X.dims.length, Option (Fin X.dims[i])

namespace Monomial

instance instDFunLike (X : WeilOne) :
    DFunLike (Monomial X) (Fin X.dims.length) (fun i ↦ Option (Fin X.dims[i])) where
  coe m := m.toFun
  coe_injective m₁ m₂ h := by cases m₁; cases m₂; congr

/-- Equivalence between `Monomial X` and dependent functions on block indices. -/
def equivPi (X : WeilOne) : Monomial X ≃ ∀ i : Fin X.dims.length, Option (Fin X.dims[i]) :=
  ⟨Monomial.toFun, Monomial.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `Monomial.equivPi`. -/
theorem equivPi_def (X : WeilOne) :
    equivPi X = ⟨Monomial.toFun, Monomial.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `Monomial.equivPi`. -/
@[simp] theorem equivPi_apply {X : WeilOne} (m : Monomial X) (i : Fin X.dims.length) :
    equivPi X m i = m i := by rfl

/-- Evaluation of `(Monomial.equivPi X).symm`. -/
@[simp] theorem equivPi_symm_apply {X : WeilOne}
    (f : ∀ i : Fin X.dims.length, Option (Fin X.dims[i])) (i : Fin X.dims.length) :
    (equivPi X).symm f i = f i := by rfl

instance instFintype (X : WeilOne) : Fintype (Monomial X) :=
  Fintype.ofEquiv _ (equivPi X).symm

instance instDecidableEq (X : WeilOne) : DecidableEq (Monomial X) :=
  Equiv.decidableEq (equivPi X)

/-- The identity monomial `1`, taking value `none` in every block. -/
def one (X : WeilOne) : Monomial X := ⟨fun _ ↦ none⟩

/-- Definitional unfolding of `Monomial.one`. -/
theorem one_def (X : WeilOne) : one X = ⟨fun _ ↦ none⟩ := by rfl

/-- Every coordinate of `Monomial.one X` is `none`. -/
@[simp] theorem one_apply {X : WeilOne} (i : Fin X.dims.length) : one X i = none := by rfl

instance instInhabited (X : WeilOne) : Inhabited (Monomial X) := ⟨one X⟩

/-- The generator monomial `x_{i, j}` in block `i` and coordinate `j`. -/
def var (X : WeilOne) (i : Fin X.dims.length) (j : Fin X.dims[i]) : Monomial X :=
  ⟨fun i' ↦ if h : i' = i then some (h ▸ j) else none⟩

/-- Definitional unfolding of `Monomial.var`. -/
theorem var_def (X : WeilOne) (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    var X i j = ⟨fun i' ↦ if h : i' = i then some (h ▸ j) else none⟩ := by rfl

/-- Coordinate `i` of `Monomial.var X i j` is `some j`. -/
@[simp] theorem var_apply_self {X : WeilOne} (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    var X i j i = some j := by
  change (if h : i = i then some (h ▸ j) else none) = some j; simp

/-- Coordinates `i' ≠ i` of `Monomial.var X i j` are `none`. -/
@[simp] theorem var_apply_ne {X : WeilOne} {i i' : Fin X.dims.length} (h : i' ≠ i)
    (j : Fin X.dims[i]) : var X i j i' = none := by
  change (if h' : i' = i then some (h' ▸ j) else none) = none; simp [h]

/-- Generator monomial `x_j` in `W_k` for `j : Fin k`. -/
def wnVar {k : ℕ} (j : Fin k) : Monomial (Wₙ k) :=
  match k, j with
  | 0, j => Fin.elim0 j
  | k' + 1, j => var (Wₙ (k' + 1)) ⟨0, Nat.zero_lt_one⟩ ⟨j.1, j.isLt⟩

/-- Definitional unfolding of `Monomial.wnVar`. -/
theorem wnVar_def {k : ℕ} (j : Fin k) :
    wnVar j = match k, j with
      | 0, j => Fin.elim0 j
      | k' + 1, j => var (Wₙ (k' + 1)) ⟨0, Nat.zero_lt_one⟩ ⟨j.1, j.isLt⟩ := by rfl

/-- Explicit `var` formula for `Monomial.wnVar` in positive degree `k' + 1`. -/
theorem wnVar_succ {k' : ℕ} (j : Fin (k' + 1)) :
    wnVar j = var (Wₙ (k' + 1)) ⟨0, Nat.zero_lt_one⟩ ⟨j.1, j.isLt⟩ := by rfl

/-- Partial multiplication of basis monomials (`x_{i, j} * x_{i, k} = 0`). -/
def mul? {X : WeilOne} (m₁ m₂ : Monomial X) : Option (Monomial X) :=
  if ∀ i : Fin X.dims.length, m₁ i = none ∨ m₂ i = none then
    some ⟨fun i ↦ (m₁ i).or (m₂ i)⟩
  else none

/-- Definitional unfolding of `Monomial.mul?`. -/
theorem mul?_def {X : WeilOne} (m₁ m₂ : Monomial X) :
    mul? m₁ m₂ = if ∀ i : Fin X.dims.length, m₁ i = none ∨ m₂ i = none then
      some ⟨fun i ↦ (m₁ i).or (m₂ i)⟩ else none := by rfl

/-- Characterization of `mul? m₁ m₂ = some m`. -/
theorem mul?_eq_some_iff {X : WeilOne} {m₁ m₂ m : Monomial X} :
    mul? m₁ m₂ = some m ↔
      (∀ i, m₁ i = none ∨ m₂ i = none) ∧ (∀ i, m i = (m₁ i).or (m₂ i)) := by
  rw [mul?_def]; split_ifs with h
  · simp only [Option.some.injEq, DFunLike.ext_iff]
    exact ⟨fun hm ↦ ⟨h, fun i ↦ (hm i).symm⟩, fun ⟨_, hm⟩ i ↦ (hm i).symm⟩
  · simp [h]

/-- Characterization of `mul? m₁ m₂ = none`. -/
theorem mul?_eq_none_iff {X : WeilOne} {m₁ m₂ : Monomial X} :
    mul? m₁ m₂ = none ↔ ∃ i, m₁ i ≠ none ∧ m₂ i ≠ none := by
  rw [mul?_def]; split_ifs with h
  · simp only [false_iff, not_exists, not_and, not_not]; exact fun i hi ↦ (h i).resolve_left hi
  · simp only [true_iff]; push Not at h; exact h

/-- Left identity for partial monomial multiplication. -/
@[simp] theorem one_mul? {X : WeilOne} (m : Monomial X) : mul? (one X) m = some m :=
  mul?_eq_some_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩

/-- Right identity for partial monomial multiplication. -/
@[simp] theorem mul?_one {X : WeilOne} (m : Monomial X) : mul? m (one X) = some m :=
  mul?_eq_some_iff.mpr ⟨fun _ ↦ Or.inr rfl, fun i ↦ by cases m i <;> rfl⟩

/-- Commutativity of partial monomial multiplication. -/
theorem mul?_comm {X : WeilOne} (m₁ m₂ : Monomial X) : mul? m₁ m₂ = mul? m₂ m₁ := by
  rw [mul?_def, mul?_def]
  have hiff : (∀ i : Fin X.dims.length, m₁ i = none ∨ m₂ i = none) ↔
      (∀ i : Fin X.dims.length, m₂ i = none ∨ m₁ i = none) := forall_congr' fun _ ↦ or_comm
  split_ifs with h₁ h₂ h₂
  · congr 1; refine DFunLike.ext _ _ fun i ↦ ?_; change (m₁ i).or (m₂ i) = (m₂ i).or (m₁ i)
    rcases h₁ i with hi | hi <;> [cases m₂ i; cases m₁ i] <;> simp [hi]
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- Generators in the same block multiply to `0` (`none`). -/
theorem mul?_var_same {X : WeilOne} (i : Fin X.dims.length) (j₁ j₂ : Fin X.dims[i]) :
    mul? (var X i j₁) (var X i j₂) = none := mul?_eq_none_iff.mpr ⟨i, by simp, by simp⟩

private lemma mul?_bind_left_iff {X : WeilOne} {m₁ m₂ m₃ m : Monomial X} :
    (mul? m₁ m₂).bind (fun m₁₂ ↦ mul? m₁₂ m₃) = some m ↔
      (∀ i, (m₁ i = none ∧ m₂ i = none) ∨ (m₁ i = none ∧ m₃ i = none) ∨
        (m₂ i = none ∧ m₃ i = none)) ∧ (∀ i, m i = ((m₁ i).or (m₂ i)).or (m₃ i)) := by
  constructor
  · intro h; cases hm12 : mul? m₁ m₂ with
    | none => simp [hm12] at h
    | some m₁₂ =>
      rw [hm12, Option.bind_some] at h
      obtain ⟨h12, v12⟩ := mul?_eq_some_iff.mp hm12; obtain ⟨h3, v3⟩ := mul?_eq_some_iff.mp h
      refine ⟨fun i ↦ ?_, fun i ↦ by rw [v3 i, v12 i]⟩
      have := h12 i; have := h3 i; rw [v12 i] at this
      cases h1 : m₁ i <;> cases h2 : m₂ i <;> cases h3' : m₃ i <;> simp_all
  · rintro ⟨hc, hv⟩
    have hm12 : mul? m₁ m₂ = some ⟨fun i ↦ (m₁ i).or (m₂ i)⟩ :=
      mul?_eq_some_iff.mpr ⟨fun i ↦ by rcases hc i with h | h | h <;> tauto, fun _ ↦ rfl⟩
    rw [hm12, Option.bind_some]; refine mul?_eq_some_iff.mpr ⟨fun i ↦ ?_, hv⟩
    rcases hc i with ⟨a, b⟩ | ⟨_, c⟩ | ⟨_, c⟩
    · exact Or.inl (by change (m₁ i).or (m₂ i) = none; rw [a, b]; rfl)
    · exact Or.inr c
    · exact Or.inr c

/-- Associativity of partial monomial multiplication. -/
theorem mul?_assoc {X : WeilOne} (m₁ m₂ m₃ : Monomial X) :
    (mul? m₁ m₂).bind (fun m₁₂ ↦ mul? m₁₂ m₃) =
      (mul? m₂ m₃).bind (fun m₂₃ ↦ mul? m₁ m₂₃) := by
  have hcomm : (mul? m₂ m₃).bind (fun m₂₃ ↦ mul? m₁ m₂₃) =
      (mul? m₂ m₃).bind (fun m₂₃ ↦ mul? m₂₃ m₁) := by cases mul? m₂ m₃ <;> simp [mul?_comm]
  rw [hcomm]
  have step {α : Type} {a b c : Option α}
      (h : (a = none ∧ b = none) ∨ (a = none ∧ c = none) ∨ (b = none ∧ c = none)) :
      (a.or b).or c = (b.or c).or a := by
    cases a <;> cases b <;> cases c <;> first | rfl | simp at h
  have hiff (m : Monomial X) : (mul? m₁ m₂).bind (fun m₁₂ ↦ mul? m₁₂ m₃) = some m ↔
      (mul? m₂ m₃).bind (fun m₂₃ ↦ mul? m₂₃ m₁) = some m := by
    rw [mul?_bind_left_iff, mul?_bind_left_iff]; constructor <;> rintro ⟨hc, hv⟩
    · exact ⟨fun i ↦ by rcases hc i with h | h | h <;> tauto, fun i ↦ (hv i).trans (step (hc i))⟩
    · exact ⟨fun i ↦ by rcases hc i with h | h | h <;> tauto,
        fun i ↦ (hv i).trans (step (by rcases hc i with h | h | h <;> tauto)).symm⟩
  cases h1 : (mul? m₁ m₂).bind (fun m₁₂ ↦ mul? m₁₂ m₃) with
  | some m => exact ((hiff m).mp h1).symm
  | none => cases h2 : (mul? m₂ m₃).bind (fun m₂₃ ↦ mul? m₂₃ m₁) with
    | none => rfl | some m => exact absurd ((hiff m).mpr h2) (by simp [h1])

/-- Composition of `Fin.cast` under `Option.map`. -/
theorem option_cast_comp {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (o : Option (Fin a)) :
    (o.map (Fin.cast h₁)).map (Fin.cast h₂) = o.map (Fin.cast (h₁.trans h₂)) := by cases o <;> rfl

/-- Transport of a monomial entry along equal block positions. -/
theorem option_map_cast {X : WeilOne} {m : Monomial X} {k₁ k₂ : Fin X.dims.length}
    (hk : k₁.1 = k₂.1) {hc : (X.dims[k₁] : ℕ) = X.dims[k₂]} :
    (m k₁).map (Fin.cast hc) = m k₂ := by obtain rfl : k₁ = k₂ := Fin.ext hk; cases m k₁ <;> rfl

/-- Concatenation of monomials along `X.dims ++ Y.dims`. -/
def pair {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y) :
    Monomial ⟨X.dims ++ Y.dims⟩ where
  toFun i :=
    if h : i.1 < X.dims.length then
      (m₁ ⟨i.1, h⟩).map (Fin.cast (congrArg PNat.val (List.getElem_append_left h).symm))
    else
      (m₂ ⟨i.1 - X.dims.length, by
        have := i.isLt; simp only [List.length_append] at this; omega⟩).map
        (Fin.cast (congrArg PNat.val (List.getElem_append_right (Nat.le_of_not_lt h)).symm))

/-- Definitional unfolding of `Monomial.pair`. -/
theorem pair_def {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y) :
    pair m₁ m₂ = ⟨fun i ↦ if h : i.1 < X.dims.length then
      (m₁ ⟨i.1, h⟩).map (Fin.cast (congrArg PNat.val (List.getElem_append_left h).symm))
    else (m₂ ⟨i.1 - X.dims.length, by
      have := i.isLt; simp only [List.length_append] at this; omega⟩).map
      (Fin.cast (congrArg PNat.val
        (List.getElem_append_right (Nat.le_of_not_lt h)).symm))⟩ := by rfl

/-- Left projection of a monomial on `⟨X.dims ++ Y.dims⟩`. -/
def fst {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩) : Monomial X where
  toFun i := (m ⟨i.1, by have := i.isLt; simp only [List.length_append]; omega⟩).map
    (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt)))

/-- Definitional unfolding of `Monomial.fst`. -/
theorem fst_def {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩) :
    fst m = ⟨fun i ↦ (m ⟨i.1, by have := i.isLt; simp only [List.length_append]; omega⟩).map
      (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt)))⟩ := by rfl

/-- Right projection of a monomial on `⟨X.dims ++ Y.dims⟩`. -/
def snd {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩) : Monomial Y where
  toFun j :=
    (m ⟨X.dims.length + j.1, by have := j.isLt; simp only [List.length_append]; omega⟩).map
      (Fin.cast (congrArg PNat.val (by simp [List.getElem_append_right])))

/-- Definitional unfolding of `Monomial.snd`. -/
theorem snd_def {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩) :
    snd m = ⟨fun j ↦
      (m ⟨X.dims.length + j.1, by have := j.isLt; simp only [List.length_append]; omega⟩).map
        (Fin.cast (congrArg PNat.val (by simp [List.getElem_append_right])))⟩ := by rfl

/-- Coordinate evaluation of `Monomial.fst`. -/
@[simp] theorem fst_apply {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩)
    (i : Fin X.dims.length) :
    fst m i = (m ⟨i.1, by have := i.isLt; simp only [List.length_append]; omega⟩).map
      (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt))) := by rfl

/-- Coordinate evaluation of `Monomial.snd`. -/
@[simp] theorem snd_apply {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩)
    (j : Fin Y.dims.length) :
    snd m j =
      (m ⟨X.dims.length + j.1, by have := j.isLt; simp only [List.length_append]; omega⟩).map
        (Fin.cast (congrArg PNat.val (by simp [List.getElem_append_right]))) := by rfl

/-- Left-block coordinate evaluation of `Monomial.pair`. -/
theorem pair_apply_left {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y)
    {i : Fin (⟨X.dims ++ Y.dims⟩ : WeilOne).dims.length} (h : i.1 < X.dims.length) :
    pair m₁ m₂ i =
      (m₁ ⟨i.1, h⟩).map (Fin.cast (congrArg PNat.val (List.getElem_append_left h).symm)) := by
  rw [pair_def]; change (if h' : i.1 < X.dims.length then _ else _) = _; split_ifs; rfl

/-- Right-block coordinate evaluation of `Monomial.pair`. -/
theorem pair_apply_right {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y)
    {i : Fin (⟨X.dims ++ Y.dims⟩ : WeilOne).dims.length} (h : ¬ i.1 < X.dims.length) :
    pair m₁ m₂ i = (m₂ ⟨i.1 - X.dims.length, by
      have := i.isLt; simp only [List.length_append] at this; omega⟩).map
      (Fin.cast (congrArg PNat.val
        (List.getElem_append_right (Nat.le_of_not_lt h)).symm)) := by
  rw [pair_def]; change (if h' : i.1 < X.dims.length then _ else _) = _; split_ifs; rfl

/-- Left projection cancels `Monomial.pair`. -/
@[simp] theorem fst_pair {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y) :
    fst (pair m₁ m₂) = m₁ := DFunLike.ext _ _ fun i ↦ by
  rw [fst_apply, pair_apply_left _ _ i.isLt, option_cast_comp]; exact option_map_cast rfl

/-- Right projection cancels `Monomial.pair`. -/
@[simp] theorem snd_pair {X Y : WeilOne} (m₁ : Monomial X) (m₂ : Monomial Y) :
    snd (pair m₁ m₂) = m₂ := DFunLike.ext _ _ fun j ↦ by
  rw [snd_apply, pair_apply_right _ _ (by omega : ¬ X.dims.length + j.1 < X.dims.length),
    option_cast_comp]
  exact option_map_cast (k₁ := ⟨X.dims.length + j.1 - X.dims.length, by have := j.isLt; omega⟩)
    (Nat.add_sub_cancel_left _ _)

/-- Reconstructing a concatenated monomial from `fst` and `snd`. -/
@[simp] theorem pair_fst_snd {X Y : WeilOne} (m : Monomial ⟨X.dims ++ Y.dims⟩) :
    pair (fst m) (snd m) = m := DFunLike.ext _ _ fun i ↦ by
  by_cases h : i.1 < X.dims.length
  · rw [pair_apply_left _ _ h, fst_apply, option_cast_comp]; exact option_map_cast rfl
  · rw [pair_apply_right _ _ h, snd_apply, option_cast_comp]
    exact option_map_cast (k₁ := ⟨X.dims.length + (i.1 - X.dims.length), by
      have := i.isLt; simp only [List.length_append] at *; omega⟩) (by dsimp; omega)

/-- Partial multiplication of concatenated monomials splits componentwise. -/
theorem mul?_pair {X Y : WeilOne} (m₁ m₁' : Monomial X) (m₂ m₂' : Monomial Y) :
    mul? (pair m₁ m₂) (pair m₁' m₂') =
      match mul? m₁ m₁', mul? m₂ m₂' with
      | some a, some b => some (pair a b)
      | _, _ => none := by
  have map_or {α β : Type} (f : α → β) (o₁ o₂ : Option α) :
      (o₁.map f).or (o₂.map f) = (o₁.or o₂).map f := by cases o₁ <;> rfl
  cases hm1 : mul? m₁ m₁' with
  | none =>
    obtain ⟨i, h1, h1'⟩ := mul?_eq_none_iff.mp hm1
    refine mul?_eq_none_iff.mpr
      ⟨⟨i.1, by simp only [List.length_append]; exact Nat.lt_add_right _ i.isLt⟩, ?_, ?_⟩ <;>
      rw [pair_apply_left _ _ i.isLt, Option.map_eq_none_iff.ne] <;> assumption
  | some a =>
    cases hm2 : mul? m₂ m₂' with
    | none =>
      obtain ⟨j, h2, h2'⟩ := mul?_eq_none_iff.mp hm2
      have hn : ¬ X.dims.length + j.1 < X.dims.length := by omega
      have hk : ∀ {m : Monomial Y}, m j ≠ none →
          m ⟨X.dims.length + j.1 - X.dims.length, by have := j.isLt; omega⟩ ≠ none := by
        intro m hm
        have heq : (⟨X.dims.length + j.1 - X.dims.length, by
            have := j.isLt; omega⟩ : Fin Y.dims.length) = j :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rwa [heq]
      refine mul?_eq_none_iff.mpr ⟨⟨X.dims.length + j.1, by simp [List.length_append]⟩, ?_, ?_⟩
      · rw [pair_apply_right _ _ hn, Option.map_eq_none_iff.ne]; exact hk h2
      · rw [pair_apply_right _ _ hn, Option.map_eq_none_iff.ne]; exact hk h2'
    | some b =>
      obtain ⟨h1, v1⟩ := mul?_eq_some_iff.mp hm1; obtain ⟨h2, v2⟩ := mul?_eq_some_iff.mp hm2
      refine mul?_eq_some_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases h : i.1 < X.dims.length
        · simpa [pair_apply_left _ _ h] using h1 ⟨i.1, h⟩
        · simpa [pair_apply_right _ _ h] using h2 ⟨i.1 - X.dims.length, by
            have := i.isLt; simp [List.length_append] at *; omega⟩
      · by_cases h : i.1 < X.dims.length
        · simp [pair_apply_left _ _ h, map_or, v1 ⟨i.1, h⟩]
        · simp [pair_apply_right _ _ h, map_or, v2]

/-- The number of active blocks (`m i ≠ none`) in a monomial `m`. -/
def weight {X : WeilOne} (m : Monomial X) : ℕ :=
  (Finset.univ.filter fun i : Fin X.dims.length ↦ (m i).isSome).card

/-- Definitional unfolding of `Monomial.weight`. -/
theorem weight_def {X : WeilOne} (m : Monomial X) :
    weight m = (Finset.univ.filter fun i : Fin X.dims.length ↦ (m i).isSome).card := by rfl

/-- The weight of a monomial never exceeds the number of blocks `X.dims.length`. -/
theorem weight_le_length {X : WeilOne} (m : Monomial X) : weight m ≤ X.dims.length := by
  simpa [weight_def] using Finset.card_filter_le Finset.univ (fun i ↦ (m i).isSome)

/-- Every non-identity monomial has strictly positive weight. -/
theorem weight_pos_of_ne_one {X : WeilOne} {m : Monomial X} (hm : m ≠ one X) : 0 < weight m := by
  by_contra! hw; apply hm; refine DFunLike.ext _ _ fun i ↦ ?_; by_contra hn
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hn
  have hne : (Finset.univ.filter fun k : Fin X.dims.length ↦ (m k).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hj]⟩⟩
  exact absurd (Finset.card_pos.mpr hne) (by rw [← weight_def]; omega)

/-- Partial multiplication adds monomial weights whenever defined. -/
theorem weight_mul? {X : WeilOne} {m₁ m₂ m : Monomial X} (hm : mul? m₁ m₂ = some m) :
    weight m = weight m₁ + weight m₂ := by
  obtain ⟨hc, hv⟩ := mul?_eq_some_iff.mp hm
  let f (g : Monomial X) := Finset.univ.filter fun i : Fin X.dims.length ↦ (g i).isSome
  have hdisj : Disjoint (f m₁) (f m₂) := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases hc i with h | h <;> [simp [h] at h₁; simp [h] at h₂]
  have hunion : f m = f m₁ ∪ f m₂ := by
    ext i; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hv i]
    rcases hc i with h | h <;> [simp [h]; (cases m₁ i <;> simp [h])]
  change (f m).card = (f m₁).card + (f m₂).card; rw [hunion, Finset.card_union_of_disjoint hdisj]

end Monomial

/-- The concrete commutative semiring carrier of `X : WeilOne`. -/
@[ext] structure Carrier (X : WeilOne) : Type where
  /-- Underlying finitely supported `ℕ`-valued function on monomials. -/
  toFinsupp : Monomial X →₀ ℕ

/-- Equivalence between `Carrier X` and `Monomial X →₀ ℕ`. -/
def carrierEquiv (X : WeilOne) : Carrier X ≃ (Monomial X →₀ ℕ) :=
  ⟨Carrier.toFinsupp, Carrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `carrierEquiv`. -/
theorem carrierEquiv_def (X : WeilOne) :
    carrierEquiv X = ⟨Carrier.toFinsupp, Carrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `carrierEquiv`. -/
@[simp] theorem carrierEquiv_apply (X : WeilOne) (a : Carrier X) :
    carrierEquiv X a = a.toFinsupp := by rfl

/-- Evaluation of `(carrierEquiv X).symm`. -/
@[simp] theorem carrierEquiv_symm_apply (X : WeilOne) (f : Monomial X →₀ ℕ) :
    (carrierEquiv X).symm f = ⟨f⟩ := by rfl

/-- Coefficient of a monomial `m` in an element `a : Carrier X`. -/
@[expose] def coeff (X : WeilOne) (a : Carrier X) (m : Monomial X) : ℕ := a.toFinsupp m

/-- Definitional unfolding of `coeff`. -/
theorem coeff_def (X : WeilOne) (a : Carrier X) (m : Monomial X) :
    coeff X a m = a.toFinsupp m := by rfl

/-- Single monomial term `c • m` in `Carrier X`. -/
@[expose] noncomputable def single (X : WeilOne) (m : Monomial X) (c : ℕ) : Carrier X :=
  ⟨Finsupp.single m c⟩

/-- Definitional unfolding of `single`. -/
theorem single_def (X : WeilOne) (m : Monomial X) (c : ℕ) :
    single X m c = ⟨Finsupp.single m c⟩ := by rfl

/-- Generator `x_{i, j}` in `Carrier X`. -/
@[expose] noncomputable def var (X : WeilOne) (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    Carrier X :=
  single X (Monomial.var X i j) 1

/-- Definitional unfolding of `var`. -/
theorem var_def (X : WeilOne) (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    var X i j = single X (Monomial.var X i j) 1 := by rfl

/-- Generator `x_j` in `Carrier (Wₙ k)` for `j : Fin k`. -/
@[expose] noncomputable def varWn {k : ℕ} (j : Fin k) : Carrier (Wₙ k) :=
  single (Wₙ k) (Monomial.wnVar j) 1

/-- Definitional unfolding of `varWn`. -/
theorem varWn_def {k : ℕ} (j : Fin k) :
    varWn j = single (Wₙ k) (Monomial.wnVar j) 1 := by rfl

/-- Congruence of generator elements `var X i j` under equal indices. -/
theorem var_congr {X : WeilOne} {i₁ i₂ : Fin X.dims.length} (hi : i₁ = i₂)
    {j₁ : Fin X.dims[i₁]} {j₂ : Fin X.dims[i₂]} (hj : j₁.1 = j₂.1) :
    var X i₁ j₁ = var X i₂ j₂ := by subst hi; congr 1; exact Fin.ext hj

/-- Coefficient extensionality for `Carrier X`. -/
theorem carrier_ext {X : WeilOne} {a b : Carrier X}
    (h : ∀ m, coeff X a m = coeff X b m) : a = b := Carrier.ext (Finsupp.ext h)

instance instDecidableEqCarrier (X : WeilOne) : DecidableEq (Carrier X) :=
  Equiv.decidableEq (carrierEquiv X)

/-- Extracting coefficients from `⟨Finsupp.equivFunOnFinite.symm f⟩`. -/
theorem coeff_equivFunOnFinite_symm {X : WeilOne} (f : Monomial X → ℕ) (m : Monomial X) :
    coeff X ⟨Finsupp.equivFunOnFinite.symm f⟩ m = f m :=
  congrFun (Finsupp.equivFunOnFinite.right_inv f) m

private lemma sum_ite_eq_elim {X : WeilOne} {β : Type*} [AddCommMonoid β]
    (o : Option (Monomial X)) (f : Monomial X → β) :
    (∑ x : Monomial X, if o = some x then f x else 0) = o.elim 0 f := by cases o <;> simp

private lemma mulSum_comm {X : WeilOne} (fa fb : Monomial X → ℕ) (m : Monomial X) :
    (∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
      if Monomial.mul? m₁ m₂ = some m then fa m₁ * fb m₂ else 0) =
    ∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
      if Monomial.mul? m₁ m₂ = some m then fb m₁ * fa m₂ else 0 := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Monomial.mul?_comm, Nat.mul_comm]

private lemma mulSum_one_left {X : WeilOne} (fb : Monomial X → ℕ) (m : Monomial X) :
    (∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
      if Monomial.mul? m₁ m₂ = some m then
        (if Monomial.one X = m₁ then 1 else 0) * fb m₂ else 0) = fb m := by
  rw [Finset.sum_eq_single (Monomial.one X) (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp only [Monomial.one_mul?, Option.some.injEq]
  rw [Finset.sum_eq_single m (fun _ _ h ↦ by simp [h]) (by simp)]
  simp

private lemma mulSum_assoc {X : WeilOne} (fa fb fc : Monomial X → ℕ) (m : Monomial X) :
    (∑ m₁₂ : Monomial X, ∑ m₃ : Monomial X, if Monomial.mul? m₁₂ m₃ = some m then
      (∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
        if Monomial.mul? m₁ m₂ = some m₁₂ then fa m₁ * fb m₂ else 0) * fc m₃ else 0) =
    ∑ m₁ : Monomial X, ∑ m₂₃ : Monomial X, if Monomial.mul? m₁ m₂₃ = some m then
      fa m₁ * (∑ m₂ : Monomial X, ∑ m₃ : Monomial X,
        if Monomial.mul? m₂ m₃ = some m₂₃ then fb m₂ * fc m₃ else 0) else 0 := by
  have stepL (m₁ m₂ m₃ : Monomial X) :
      (∑ m₁₂ : Monomial X, if Monomial.mul? m₁₂ m₃ = some m then
        (if Monomial.mul? m₁ m₂ = some m₁₂ then fa m₁ * fb m₂ else 0) * fc m₃ else 0) =
      if (Monomial.mul? m₁ m₂).bind (fun m₁₂ ↦ Monomial.mul? m₁₂ m₃) = some m then
        fa m₁ * fb m₂ * fc m₃ else 0 := by
    have h := sum_ite_eq_elim (Monomial.mul? m₁ m₂)
      (fun m₁₂ ↦ if Monomial.mul? m₁₂ m₃ = some m then fa m₁ * fb m₂ * fc m₃ else 0)
    have heq : (∑ m₁₂ : Monomial X, if Monomial.mul? m₁₂ m₃ = some m then
        (if Monomial.mul? m₁ m₂ = some m₁₂ then fa m₁ * fb m₂ else 0) * fc m₃ else 0) =
        ∑ m₁₂ : Monomial X, if Monomial.mul? m₁ m₂ = some m₁₂ then
          (if Monomial.mul? m₁₂ m₃ = some m then fa m₁ * fb m₂ * fc m₃ else 0) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq, h]; cases Monomial.mul? m₁ m₂ <;> simp
  have stepR (m₁ m₂ m₃ : Monomial X) :
      (∑ m₂₃ : Monomial X, if Monomial.mul? m₁ m₂₃ = some m then
        fa m₁ * (if Monomial.mul? m₂ m₃ = some m₂₃ then fb m₂ * fc m₃ else 0) else 0) =
      if (Monomial.mul? m₂ m₃).bind (fun m₂₃ ↦ Monomial.mul? m₁ m₂₃) = some m then
        fa m₁ * (fb m₂ * fc m₃) else 0 := by
    have h := sum_ite_eq_elim (Monomial.mul? m₂ m₃)
      (fun m₂₃ ↦ if Monomial.mul? m₁ m₂₃ = some m then fa m₁ * (fb m₂ * fc m₃) else 0)
    have heq : (∑ m₂₃ : Monomial X, if Monomial.mul? m₁ m₂₃ = some m then
        fa m₁ * (if Monomial.mul? m₂ m₃ = some m₂₃ then fb m₂ * fc m₃ else 0) else 0) =
        ∑ m₂₃ : Monomial X, if Monomial.mul? m₂ m₃ = some m₂₃ then
          (if Monomial.mul? m₁ m₂₃ = some m then fa m₁ * (fb m₂ * fc m₃) else 0) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [heq, h]; cases Monomial.mul? m₂ m₃ <;> simp
  have hL : (∑ m₁₂ : Monomial X, ∑ m₃ : Monomial X, if Monomial.mul? m₁₂ m₃ = some m then
      (∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
        if Monomial.mul? m₁ m₂ = some m₁₂ then fa m₁ * fb m₂ else 0) * fc m₃ else 0) =
      ∑ m₁, ∑ m₂, ∑ m₃,
        if (Monomial.mul? m₁ m₂).bind (fun m₁₂ ↦ Monomial.mul? m₁₂ m₃) = some m then
          fa m₁ * fb m₂ * fc m₃ else 0 := by
    simp_rw [Finset.sum_mul, Finset.ite_sum_zero]; simp_rw [← stepL]
    conv_lhs => arg 2; ext m₁₂; rw [Finset.sum_comm]; arg 2; ext m₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hR : (∑ m₁ : Monomial X, ∑ m₂₃ : Monomial X, if Monomial.mul? m₁ m₂₃ = some m then
      fa m₁ * (∑ m₂ : Monomial X, ∑ m₃ : Monomial X,
        if Monomial.mul? m₂ m₃ = some m₂₃ then fb m₂ * fc m₃ else 0) else 0) =
      ∑ m₁, ∑ m₂, ∑ m₃,
        if (Monomial.mul? m₂ m₃).bind (fun m₂₃ ↦ Monomial.mul? m₁ m₂₃) = some m then
          fa m₁ * (fb m₂ * fc m₃) else 0 := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.ite_sum_zero]; simp_rw [← stepR]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hL, hR]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [Monomial.mul?_assoc, Nat.mul_assoc]

noncomputable instance instCommSemiringCarrier (X : WeilOne) :
    CommSemiring (Carrier X) :=
  let zeroX : Carrier X := ⟨0⟩
  let oneX : Carrier X := ⟨Finsupp.single (Monomial.one X) 1⟩
  let addX (a b : Carrier X) : Carrier X := ⟨a.toFinsupp + b.toFinsupp⟩
  let mulX (a b : Carrier X) : Carrier X := ⟨Finsupp.equivFunOnFinite.symm fun m ↦
    ∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
      if Monomial.mul? m₁ m₂ = some m then coeff X a m₁ * coeff X b m₂ else 0⟩
  have hmulX (a b : Carrier X) (m : Monomial X) : coeff X (mulX a b) m =
      ∑ m₁, ∑ m₂, if Monomial.mul? m₁ m₂ = some m then coeff X a m₁ * coeff X b m₂ else 0 :=
    coeff_equivFunOnFinite_symm _ m
  have hzeroX (m : Monomial X) : coeff X zeroX m = 0 := rfl
  have honeX (m : Monomial X) : coeff X oneX m = if Monomial.one X = m then 1 else 0 :=
    Finsupp.single_apply
  have haddX (a b : Carrier X) (m : Monomial X) :
      coeff X (addX a b) m = coeff X a m + coeff X b m := rfl
  { zero := zeroX, add := addX, nsmul := fun k a ↦ ⟨k • a.toFinsupp⟩, one := oneX,
    natCast := fun n ↦ ⟨Finsupp.single (Monomial.one X) n⟩, mul := mulX,
    npow := @npowRec (Carrier X) ⟨oneX⟩ ⟨mulX⟩,
    npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl,
    add_assoc := fun a b c ↦ Carrier.ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp),
    zero_add := fun a ↦ Carrier.ext (zero_add a.toFinsupp),
    add_zero := fun a ↦ Carrier.ext (add_zero a.toFinsupp),
    nsmul_zero := fun a ↦ Carrier.ext (zero_nsmul a.toFinsupp),
    nsmul_succ := fun k a ↦ Carrier.ext (succ_nsmul a.toFinsupp k),
    add_comm := fun a b ↦ Carrier.ext (add_comm a.toFinsupp b.toFinsupp),
    zero_mul := fun b ↦ carrier_ext fun m ↦ by
      change coeff X (mulX zeroX b) m = coeff X zeroX m; simp [hmulX, hzeroX],
    mul_zero := fun a ↦ carrier_ext fun m ↦ by
      change coeff X (mulX a zeroX) m = coeff X zeroX m; simp [hmulX, hzeroX],
    left_distrib := fun a b₁ b₂ ↦ carrier_ext fun m ↦ by
      change coeff X (mulX a (addX b₁ b₂)) m = coeff X (addX (mulX a b₁) (mulX a b₂)) m
      simp only [hmulX, haddX, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    right_distrib := fun a₁ a₂ b ↦ carrier_ext fun m ↦ by
      change coeff X (mulX (addX a₁ a₂) b) m = coeff X (addX (mulX a₁ b) (mulX a₂ b)) m
      simp only [hmulX, haddX, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    mul_comm := fun a b ↦ carrier_ext fun m ↦ by
      change coeff X (mulX a b) m = coeff X (mulX b a) m; rw [hmulX, hmulX, mulSum_comm],
    one_mul := fun b ↦ carrier_ext fun m ↦ by
      change coeff X (mulX oneX b) m = coeff X b m
      simp only [hmulX, honeX]; exact mulSum_one_left _ m,
    mul_one := fun a ↦ carrier_ext fun m ↦ by
      change coeff X (mulX a oneX) m = coeff X a m
      simp only [hmulX, honeX]; rw [mulSum_comm]; exact mulSum_one_left _ m,
    mul_assoc := fun a b c ↦ carrier_ext fun m ↦ by
      change coeff X (mulX (mulX a b) c) m = coeff X (mulX a (mulX b c)) m
      simp only [hmulX]; exact mulSum_assoc _ _ _ m,
    natCast_zero := Carrier.ext (Finsupp.single_zero _),
    natCast_succ := fun n ↦ Carrier.ext (Finsupp.single_add _ n 1) }

noncomputable instance instInhabitedCarrier (X : WeilOne) : Inhabited (Carrier X) := ⟨0⟩

/-- The zero element has zero coefficient at every monomial. -/
@[simp] theorem coeff_zero (X : WeilOne) (m : Monomial X) : coeff X 0 m = 0 := by
  rw [coeff_def]; rfl

/-- Coefficients are additive. -/
@[simp] theorem coeff_add (X : WeilOne) (a b : Carrier X) (m : Monomial X) :
    coeff X (a + b) m = coeff X a m + coeff X b m := by
  rw [coeff_def, coeff_def, coeff_def]; rfl

/-- Scalar multiplication by `ℕ` scales coefficients. -/
theorem coeff_nsmul (X : WeilOne) (k : ℕ) (a : Carrier X) (m : Monomial X) :
    coeff X (k • a) m = k * coeff X a m := by rw [coeff_def, coeff_def]; rfl

/-- Coefficient of a single monomial term. -/
@[simp] theorem coeff_single (X : WeilOne) (m m' : Monomial X) (c : ℕ) :
    coeff X (single X m c) m' = if m = m' then c else 0 := by
  rw [coeff_def, single_def]; exact Finsupp.single_apply

/-- A single monomial with zero coefficient equals `0`. -/
@[simp] theorem single_zero (X : WeilOne) (m : Monomial X) : single X m 0 = 0 := by
  rw [single_def]; exact Carrier.ext (Finsupp.single_zero m)

/-- Additivity of `single` in the scalar argument. -/
@[simp] theorem single_add (X : WeilOne) (m : Monomial X) (c₁ c₂ : ℕ) :
    single X m (c₁ + c₂) = single X m c₁ + single X m c₂ := by
  rw [single_def, single_def, single_def]; exact Carrier.ext (Finsupp.single_add m c₁ c₂)

/-- Structural induction on `Carrier X` by adding single monomial terms. -/
theorem carrier_induction {X : WeilOne} {P : Carrier X → Prop}
    (zero : P 0) (add_single : ∀ m c a, P a → P (single X m c + a)) (a : Carrier X) : P a := by
  rcases a with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact zero
  | single_add m c f' _ _ ih =>
    have h : single X m c + ⟨f'⟩ = ⟨Finsupp.single m c + f'⟩ := by rw [single_def]; rfl
    exact h ▸ add_single m c ⟨f'⟩ ih

/-- A natural number cast equals a scalar multiple of the identity monomial. -/
theorem natCast_eq_single (X : WeilOne) (n : ℕ) :
    (n : Carrier X) = single X (Monomial.one X) n := by rw [single_def]; rfl

/-- Coefficients of the multiplicative unit `1 : Carrier X`. -/
@[simp] theorem coeff_one (X : WeilOne) (m : Monomial X) :
    coeff X 1 m = if Monomial.one X = m then 1 else 0 := by
  rw [← Nat.cast_one, natCast_eq_single]; exact coeff_single X (Monomial.one X) m 1

/-- Coefficients of a natural number cast in `Carrier X`. -/
@[simp] theorem coeff_natCast (X : WeilOne) (n : ℕ) (m : Monomial X) :
    coeff X (n : Carrier X) m = if Monomial.one X = m then n else 0 := by
  rw [natCast_eq_single]; exact coeff_single X (Monomial.one X) m n

/-- Convolution formula for coefficients of a product in `Carrier X`. -/
theorem coeff_mul {X : WeilOne} (a b : Carrier X) (m : Monomial X) :
    coeff X (a * b) m = ∑ m₁ : Monomial X, ∑ m₂ : Monomial X,
      if Monomial.mul? m₁ m₂ = some m then coeff X a m₁ * coeff X b m₂ else 0 := by
  rw [coeff_def]; exact congrFun (Finsupp.equivFunOnFinite.right_inv _) m

/-- Multiplication formula for single monomial terms in `Carrier X`. -/
theorem single_mul_single {X : WeilOne} (m₁ m₂ : Monomial X) (c₁ c₂ : ℕ) :
    single X m₁ c₁ * single X m₂ c₂ =
      (Monomial.mul? m₁ m₂).elim 0 (fun m ↦ single X m (c₁ * c₂)) := by
  refine carrier_ext fun m ↦ ?_; rw [coeff_mul]
  simp only [coeff_single, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single m₁ (fun _ _ h ↦ by simp [h.symm]) (by simp),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Finset.sum_eq_single m₂ (fun _ _ h ↦ by simp [h.symm]) (by simp),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  cases Monomial.mul? m₁ m₂ <;> simp

instance instNontrivialCarrier (X : WeilOne) : Nontrivial (Carrier X) where
  exists_pair_ne := ⟨1, 0, fun h ↦ by
    have hc := congrArg (fun a : Carrier X ↦ coeff X a (Monomial.one X)) h
    simp only [coeff_one, ↓reduceIte, coeff_zero] at hc; exact one_ne_zero hc⟩

/-- Generators in the same block multiply to `0` in `Carrier X`. -/
@[simp] theorem var_mul_var_same (X : WeilOne) (i : Fin X.dims.length) (j₁ j₂ : Fin X.dims[i]) :
    var X i j₁ * var X i j₂ = 0 := by
  rw [var_def, var_def, single_mul_single, Monomial.mul?_var_same]; rfl

/-- Any two generators in `Carrier (Wₙ k)` multiply to `0`. -/
@[simp] theorem varWn_mul_varWn {k : ℕ} (j₁ j₂ : Fin k) : varWn j₁ * varWn j₂ = 0 := by
  cases k with
  | zero => exact Fin.elim0 j₁
  | succ k' => exact var_mul_var_same (Wₙ (k' + 1)) ⟨0, Nat.zero_lt_one⟩ ⟨j₁.1, j₁.isLt⟩ _

/-- Expressing `single X m c` as `c * single X m 1`. -/
theorem single_eq_natCast_mul {X : WeilOne} (m : Monomial X) (c : ℕ) :
    single X m c = (c : Carrier X) * single X m 1 := by
  rw [natCast_eq_single, single_mul_single, Monomial.one_mul?, Option.elim_some, mul_one]

/-- Evaluation of a basis monomial `m` at a family `v i j : R`. -/
def evalMonomial {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R) (m : Monomial X) : R :=
  ∏ i : Fin X.dims.length, match m i with | none => 1 | some j => v i j

/-- Definitional unfolding of `evalMonomial`. -/
theorem evalMonomial_def {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R) (m : Monomial X) :
    evalMonomial v m =
      ∏ i : Fin X.dims.length, match m i with | none => 1 | some j => v i j := by rfl

/-- Evaluating `Monomial.one X` gives `1`. -/
@[simp] theorem evalMonomial_one {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R) :
    evalMonomial v (Monomial.one X) = 1 := by simp [evalMonomial]

/-- Evaluating `Monomial.var X i j` gives `v i j`. -/
@[simp] theorem evalMonomial_var {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    evalMonomial v (Monomial.var X i j) = v i j := by
  rw [evalMonomial_def, Finset.prod_eq_single i (fun _ _ hb ↦ by rw [Monomial.var_apply_ne hb])
    (by simp)]
  simp

private lemma evalMonomial_mul {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (hv : ∀ i j₁ j₂, v i j₁ * v i j₂ = 0) (m₁ m₂ : Monomial X) :
    evalMonomial v m₁ * evalMonomial v m₂ = (Monomial.mul? m₁ m₂).elim 0 (evalMonomial v) := by
  rw [Monomial.mul?_def]; split_ifs with h
  · simp only [Option.elim_some, evalMonomial_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (match m₁ i with | none => 1 | some j => v i j) *
      (match m₂ i with | none => 1 | some j => v i j) =
      match (m₁ i).or (m₂ i) with | none => 1 | some j => v i j
    rcases h i with hi | hi <;> [cases m₂ i; cases m₁ i] <;> simp [hi]
  · push Not at h; rcases h with ⟨i, hi1, hi2⟩
    obtain ⟨j₁, hj₁⟩ := Option.ne_none_iff_exists'.mp hi1
    obtain ⟨j₂, hj₂⟩ := Option.ne_none_iff_exists'.mp hi2
    simp only [Option.elim_none, evalMonomial_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hj₁, hj₂, hv i j₁ j₂])

/-- Universal property of `Carrier X`: nilpotent families `v i j : R` extend uniquely to
`Carrier X →+* R`. -/
noncomputable def liftRingHom {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (hv : ∀ i j₁ j₂, v i j₁ * v i j₂ = 0) : Carrier X →+* R where
  toFun a := ∑ m : Monomial X, coeff X a m • evalMonomial v m
  map_one' := by
    rw [Finset.sum_eq_single (Monomial.one X) (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    simp
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' a b := by
    simp only [coeff_mul, Finset.sum_smul, Finset.sum_mul_sum]
    have hpush (m : Monomial X) :
        (∑ m₁, ∑ m₂, (if Monomial.mul? m₁ m₂ = some m then coeff X a m₁ * coeff X b m₂ else 0) •
          evalMonomial v m) = ∑ m₁, ∑ m₂, if Monomial.mul? m₁ m₂ = some m then
          (coeff X a m₁ * coeff X b m₂) • evalMonomial v m else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp_rw [hpush]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [sum_ite_eq_elim, nsmul_eq_mul, nsmul_eq_mul, mul_mul_mul_comm,
      evalMonomial_mul v hv m₁ m₂]
    cases Monomial.mul? m₁ m₂ <;> simp [nsmul_eq_mul, Nat.cast_mul]

/-- Pointwise formula for `liftRingHom`. -/
theorem liftRingHom_def {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (hv : ∀ i j₁ j₂, v i j₁ * v i j₂ = 0) (a : Carrier X) :
    liftRingHom v hv a = ∑ m : Monomial X, coeff X a m • evalMonomial v m := by rfl

/-- Action of `liftRingHom` on a single monomial term. -/
@[simp] theorem liftRingHom_single {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (hv : ∀ i j₁ j₂, v i j₁ * v i j₂ = 0) (m : Monomial X) (c : ℕ) :
    liftRingHom v hv (single X m c) = c • evalMonomial v m := by
  rw [liftRingHom_def]
  exact (Finset.sum_eq_single m (fun _ _ hm ↦ by simp [hm.symm]) (by simp)).trans (by simp)

/-- Action of `liftRingHom` on a generator `var X i j`. -/
@[simp] theorem liftRingHom_var {X : WeilOne} {R : Type*} [CommSemiring R]
    (v : ∀ i : Fin X.dims.length, Fin X.dims[i] → R)
    (hv : ∀ i j₁ j₂, v i j₁ * v i j₂ = 0) (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    liftRingHom v hv (var X i j) = v i j := by
  rw [var_def, liftRingHom_single, one_smul, evalMonomial_var]

/-- Universal property of `Carrier (Wₙ k)`: any square-zero family `Fin k → R` extends to
`Carrier (Wₙ k) →+* R`. -/
noncomputable def liftWnHom {k : ℕ} {R : Type*} [CommSemiring R] (f : Fin k → R)
    (hf : ∀ j₁ j₂, f j₁ * f j₂ = 0) : Carrier (Wₙ k) →+* R :=
  match k, f, hf with
  | 0, _, _ => liftRingHom (X := W₀) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  | k' + 1, f, hf =>
    liftRingHom (X := Wₙ (k' + 1)) (fun _ j ↦ f ⟨j.1, (Wₙ_index_lt j).2.2⟩)
      (fun _ j₁ j₂ ↦ hf ⟨j₁.1, (Wₙ_index_lt j₁).2.2⟩ ⟨j₂.1, (Wₙ_index_lt j₂).2.2⟩)

/-- Definitional unfolding of `liftWnHom`. -/
theorem liftWnHom_def {k : ℕ} {R : Type*} [CommSemiring R] (f : Fin k → R)
    (hf : ∀ j₁ j₂, f j₁ * f j₂ = 0) :
    liftWnHom f hf = match k, f, hf with
      | 0, _, _ => liftRingHom (X := W₀) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      | k' + 1, f, hf =>
        liftRingHom (X := Wₙ (k' + 1)) (fun _ j ↦ f ⟨j.1, (Wₙ_index_lt j).2.2⟩)
          (fun _ j₁ j₂ ↦ hf ⟨j₁.1, (Wₙ_index_lt j₁).2.2⟩ ⟨j₂.1, (Wₙ_index_lt j₂).2.2⟩) := by rfl

/-- Explicit formula for `liftWnHom` in positive degree `k' + 1`. -/
theorem liftWnHom_succ {k' : ℕ} {R : Type*} [CommSemiring R] (f : Fin (k' + 1) → R)
    (hf : ∀ j₁ j₂, f j₁ * f j₂ = 0) :
    liftWnHom f hf = liftRingHom (X := Wₙ (k' + 1)) (fun _ j ↦ f ⟨j.1, (Wₙ_index_lt j).2.2⟩)
      (fun _ j₁ j₂ ↦ hf ⟨j₁.1, (Wₙ_index_lt j₁).2.2⟩ ⟨j₂.1, (Wₙ_index_lt j₂).2.2⟩) := by rfl

/-- Action of `liftWnHom` on a generator `varWn j`. -/
@[simp] theorem liftWnHom_varWn {k : ℕ} {R : Type*} [CommSemiring R] (f : Fin k → R)
    (hf : ∀ j₁ j₂, f j₁ * f j₂ = 0) (j : Fin k) : liftWnHom f hf (varWn j) = f j := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k' => rw [liftWnHom_succ, varWn_def, Monomial.wnVar_succ, ← var_def, liftRingHom_var]

/-- Factorization of a basis monomial `single X m 1` as a product of block generators. -/
theorem single_eq_prod_var (X : WeilOne) (m : Monomial X) :
    single X m 1 =
      ∏ i : Fin X.dims.length, match m i with | none => 1 | some j => var X i j := by
  let f (i : Fin X.dims.length) : Carrier X := match m i with | none => 1 | some j => var X i j
  have htrunc : ∀ k : ℕ, ∀ hk : k ≤ X.dims.length,
      single X ⟨fun i ↦ if i.1 < k then m i else none⟩ 1 =
        ∏ i : Fin k, f ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ := by
    intro k hk; induction k with
    | zero =>
      rw [Fin.prod_univ_zero, ← Nat.cast_one (R := Carrier X), natCast_eq_single]
      exact congrArg (single X · 1) (DFunLike.ext _ _ fun i ↦ by simp; rfl)
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk)]
      change _ = single X ⟨fun i ↦ if i.1 < k then m i else none⟩ 1 * f ⟨k, hk⟩
      cases hm : m ⟨k, hk⟩ with
      | none =>
        rw [show f ⟨k, hk⟩ = 1 by simp [f, hm], mul_one]; congr 1
        refine DFunLike.ext _ _ fun i ↦ ?_
        change (if i.1 < k + 1 then m i else none) = (if i.1 < k then m i else none)
        by_cases h1 : i.1 < k <;> by_cases h2 : i.1 < k + 1
        · simp [h1, h2]
        · omega
        · obtain rfl : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega); simp [h2, hm]
        · simp [h1, h2]
      | some j =>
        rw [show f ⟨k, hk⟩ = var X ⟨k, hk⟩ j by simp [f, hm], var_def, single_mul_single]
        have hmul : Monomial.mul? ⟨fun i ↦ if i.1 < k then m i else none⟩
            (Monomial.var X ⟨k, hk⟩ j) =
            some ⟨fun i ↦ if i.1 < k + 1 then m i else none⟩ := by
          refine Monomial.mul?_eq_some_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · by_cases heq : i = ⟨k, hk⟩
            · subst heq; left; change (if k < k then _ else none) = none; simp
            · right; exact Monomial.var_apply_ne heq j
          · by_cases heq : i = ⟨k, hk⟩
            · subst heq; change (if k < k + 1 then m _ else none) =
                (if k < k then _ else none).or (Monomial.var X ⟨k, hk⟩ j ⟨k, hk⟩); simp [hm]
            · change (if i.1 < k + 1 then m i else none) = (if i.1 < k then m i else none).or
                (Monomial.var X ⟨k, hk⟩ j i); rw [Monomial.var_apply_ne heq]
              have hne : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
              split_ifs with h₁ h₂ <;> [cases m i <;> rfl; omega; omega; rfl]
        rw [hmul, Option.elim_some, mul_one]
  have hfull : (⟨fun i ↦ if i.1 < X.dims.length then m i else none⟩ : Monomial X) = m :=
    DFunLike.ext _ _ fun i ↦ by
      change (if i.1 < X.dims.length then m i else none) = m i; simp
  have hlen := htrunc X.dims.length le_rfl
  rwa [hfull] at hlen

/-- Extensionality for semiring homomorphisms out of `Carrier X` on generators `var X i j`. -/
theorem ringHom_ext {X : WeilOne} {R : Type*} [CommSemiring R] {f g : Carrier X →+* R}
    (h : ∀ i j, f (var X i j) = g (var X i j)) : f = g := by
  ext a; induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, map_add, ih, single_eq_natCast_mul, map_mul, map_mul, map_natCast, map_natCast,
      single_eq_prod_var, map_prod, map_prod]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by
      cases m i with | none => simp | some j => exact h i j

/-- Extensionality for semiring homomorphisms out of `Carrier (Wₙ k)` on generators `varWn`. -/
theorem ringHom_ext_wn {k : ℕ} {R : Type*} [CommSemiring R] {f g : Carrier (Wₙ k) →+* R}
    (h : ∀ j : Fin k, f (varWn j) = g (varWn j)) : f = g := by
  cases k with
  | zero => exact ringHom_ext fun i ↦ Fin.elim0 i
  | succ k' =>
    refine ringHom_ext fun i j ↦ ?_
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    exact h ⟨j.1, j.isLt⟩

/-- Every `Carrier X` is an `ℕ`-Weil algebra. -/
instance instWeilAlgebra (X : WeilOne) : WeilAlgebra ℕ (Carrier X) where
  finite := by
    classical
    refine ⟨⟨Finset.univ.image (fun m : Monomial X ↦ single X m 1), top_unique fun a _ ↦ ?_⟩⟩
    clear ‹a ∈ ⊤›
    induction a using carrier_induction with
    | zero => exact Submodule.zero_mem _
    | add_single m c a' ih =>
      refine Submodule.add_mem _ ?_ ih
      have hsc : single X m c = c • single X m 1 := carrier_ext fun m' ↦ by
        simp only [coeff_nsmul, coeff_single]; split_ifs <;> simp
      rw [hsc]; exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
  exists_isNilpotent_isCompl := by
    let augN : Carrier X →+* ℕ := liftRingHom (fun _ _ ↦ 0) (fun _ _ _ ↦ mul_zero 0)
    let I : Ideal (Carrier X) := RingHom.ker augN
    have hev0 (m : Monomial X) :
        evalMonomial (fun _ _ ↦ (0 : ℕ)) m = if m = Monomial.one X then 1 else 0 := by
      by_cases hm : m = Monomial.one X
      · subst hm; simp
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Monomial.weight_pos_of_ne_one hm)
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
        rw [evalMonomial_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hj]),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have haug_one (a : Carrier X) : augN a = coeff X a (Monomial.one X) := by
      rw [liftRingHom_def]; simp only [hev0, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
      exact (Finset.sum_eq_single (Monomial.one X) (fun _ _ h ↦ by simp [h]) (by simp)).trans
        (by simp)
    have hcoeff_mul (a b : Carrier X) (m : Monomial X) (hm : coeff X (a * b) m ≠ 0) :
        ∃ m₁ m₂, coeff X a m₁ ≠ 0 ∧ coeff X b m₂ ≠ 0 ∧ Monomial.mul? m₁ m₂ = some m := by
      rw [coeff_mul] at hm; by_contra! hnone; apply hm
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      split_ifs with hmul
      · by_cases ha : coeff X a m₁ = 0 <;> [simp [ha]; skip]
        by_cases hb : coeff X b m₂ = 0 <;> [simp [hb]; exact absurd hmul (hnone m₁ m₂ ha hb)]
      · rfl
    have hpow : ∀ k : ℕ, ∀ x ∈ I ^ k, ∀ m : Monomial X,
        coeff X x m ≠ 0 → k ≤ Monomial.weight m := by
      intro k; induction k with
      | zero => intro _ _ _ _; exact Nat.zero_le _
      | succ k ih =>
        intro x hx; rw [pow_succ'] at hx
        refine Submodule.mul_induction_on hx (fun a ha b hb m hm ↦ ?_)
          (fun u v hu hv m hm ↦ ?_)
        · obtain ⟨m₁, m₂, ha1, hb2, hmul⟩ := hcoeff_mul a b m hm
          have hm1 : m₁ ≠ Monomial.one X := fun h1 ↦ by
            apply ha1; subst h1; change augN a = 0 at ha; rwa [haug_one] at ha
          have := Monomial.weight_pos_of_ne_one hm1
          have := ih b hb m₂ hb2; rw [Monomial.weight_mul? hmul]; omega
        · rw [coeff_add] at hm
          by_cases h0 : coeff X u m = 0
          · exact hv m (by rwa [h0, zero_add] at hm)
          · exact hu m h0
    refine ⟨I, ⟨X.dims.length + 1, ?_⟩, IsCompl.of_eq ?_ ?_⟩
    · rw [Ideal.zero_eq_bot, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; apply carrier_ext
      intro m; rw [coeff_zero]; by_contra hnz
      have := hpow (X.dims.length + 1) x hx m hnz; have := Monomial.weight_le_length m; omega
    · rw [eq_bot_iff]; rintro x ⟨⟨n, rfl⟩, hxI⟩
      have h0 : augN (n : Carrier X) = 0 := hxI; rw [map_natCast, Nat.cast_id] at h0; subst h0
      change Algebra.linearMap ℕ (Carrier X) 0 ∈ (⊥ : Submodule ℕ (Carrier X))
      rw [map_zero]; exact Submodule.zero_mem _
    · refine top_unique fun x _ ↦ ?_
      let n : ℕ := coeff X x (Monomial.one X)
      let y : Carrier X := ⟨Finsupp.equivFunOnFinite.symm
        fun m ↦ if m = Monomial.one X then 0 else coeff X x m⟩
      have hy_coeff (m) : coeff X y m = if m = Monomial.one X then 0 else coeff X x m :=
        coeff_equivFunOnFinite_symm _ m
      have hx : x = Algebra.linearMap ℕ (Carrier X) n + y := carrier_ext fun m ↦ by
        change coeff X x m = coeff X ((n : Carrier X) + y) m
        rw [coeff_add, coeff_natCast, hy_coeff]
        by_cases hm : m = Monomial.one X <;> simp [hm, Ne.symm, n]
      have hyI : y ∈ I := by
        change augN y = 0
        rw [haug_one, hy_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [hx]; exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨n, rfl⟩)
        (Submodule.mem_sup_right hyI)

end WeilOne

end Algebra
