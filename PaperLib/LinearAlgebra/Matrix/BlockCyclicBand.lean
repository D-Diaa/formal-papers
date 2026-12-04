module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Cyclic Distance, Block Cyclic Banded Matrices, and Block Circulant Matrices

General algebraic and combinatorial theory of the symmetric cyclic (Lee) distance on `Fin n`,
cyclic balls, 1D and 2D cyclic banded matrices, block cyclic banded matrices, and block circulant
matrices over arbitrary semirings and rings `R`.

## Main declarations

1. **Cyclic distance & cyclic balls**: `Matrix.cyclicDist`, `Matrix.cyclicDist_self`,
   `Matrix.cyclicDist_comm`, `Matrix.cyclicDist_of_le`, `Matrix.cyclicDist_eq_zero_iff`,
   `Matrix.cyclicDist_le_half`, `Matrix.cyclicDist_lt`, `Matrix.cyclicDist_le_iff`,
   `Matrix.cyclicDist_add_right`, `Matrix.cyclicDist_add_left`, `Matrix.cyclicDist_sub_right`,
   `Matrix.cyclicDist_triangle`, `Matrix.cyclicBall`, `Matrix.card_cyclicBall_of_le`,
   `Matrix.card_cyclicBall_of_two_mul_lt`.
2. **1D cyclic banded matrices**: `Matrix.IsCyclicBanded`, closure under `0`, `1`, `diagonal`, `+`,
   `-`, `•`, `ᵀ`, `ᴴ`, `*` (bandwidth `b₁ + b₂`), `Matrix.isCyclicBanded_zero_iff_eq_diagonal`,
   and `Matrix.isCyclicBanded_circulant_iff`.
3. **1D block cyclic banded & block circulant matrices**: `Matrix.IsBlockCyclicBanded`, closure
   under matrix operations, `Matrix.isBlockCyclicBanded_zero_iff_blockDiagonal`,
   `Matrix.blockCyclicBandSupport`, `Matrix.card_blockCyclicBandSupport_of_two_mul_lt`,
   `Matrix.IsBlockCirculant`, `Matrix.blockCyclicShift`, `Matrix.isBlockCirculant_iff_sub`,
   `Matrix.isBlockCirculant_unit_iff_exists_circulant`, and
   `Matrix.isBlockCirculant_iff_mulVec_blockCyclicShift`.
4. **2D product-grid generalization**: `Matrix.IsBlockCyclicBanded2D`, `Matrix.IsBlockCirculant2D`,
   `Matrix.IsBlockCyclicBanded.kronecker_reindex`, `Matrix.IsBlockCirculant.kronecker_reindex`,
   `Matrix.blockCyclicBandSupport2D`, `Matrix.card_blockCyclicBandSupport2D_of_two_mul_lt`.
5. **Non-vacuity & sharpness witnesses**: `Matrix.exists_isCyclicBanded_witness_fin4`,
   `Matrix.exists_isBlockCyclicBanded_witness_fin4`,
   `Matrix.exists_isBlockCyclicBanded2D_witness_fin4`.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

/-! ### 1. Cyclic distance and cyclic balls on `Fin n` -/

section CyclicDist

/-- The symmetric cyclic (Lee) distance between `i` and `j` on `Fin n`, defined as the minimum of
the forward and backward modular differences modulo `n`. -/
def cyclicDist {n : ℕ} (i j : Fin n) : ℕ :=
  min ((i.val + n - j.val) % n) ((j.val + n - i.val) % n)

theorem cyclicDist_def {n : ℕ} (i j : Fin n) :
    cyclicDist i j = min ((i.val + n - j.val) % n) ((j.val + n - i.val) % n) := rfl

@[simp, grind =]
theorem cyclicDist_self {n : ℕ} (i : Fin n) : cyclicDist i i = 0 := by simp [cyclicDist_def]

/-- Cyclic distance is symmetric. -/
theorem cyclicDist_comm {n : ℕ} (i j : Fin n) : cyclicDist i j = cyclicDist j i := min_comm _ _

/-- Closed form for `cyclicDist i j` when `j.val ≤ i.val`. -/
theorem cyclicDist_of_le {n : ℕ} {i j : Fin n} (h : j.val ≤ i.val) :
    cyclicDist i j = min (i.val - j.val) (n - (i.val - j.val)) := by
  have h1 : (i.val + n - j.val) % n = i.val - j.val := by
    rw [show i.val + n - j.val = (i.val - j.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [cyclicDist_def, h1]
  by_cases heq : j.val = i.val
  · simp [heq]
  · rw [show j.val + n - i.val = n - (i.val - j.val) by omega, Nat.mod_eq_of_lt (by omega)]

@[simp, grind =]
theorem cyclicDist_eq_zero_iff {n : ℕ} {i j : Fin n} : cyclicDist i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact cyclicDist_self i⟩
  rcases le_total j.val i.val with hle | hle
  · rw [cyclicDist_of_le hle] at h; have := i.isLt; exact Fin.ext (by omega)
  · rw [cyclicDist_comm, cyclicDist_of_le hle] at h; have := j.isLt; exact Fin.ext (by omega)

/-- Cyclic distance on `Fin n` never exceeds `n / 2`. -/
theorem cyclicDist_le_half {n : ℕ} (i j : Fin n) : 2 * cyclicDist i j ≤ n := by
  rcases le_total j.val i.val with hle | hle
  · rw [cyclicDist_of_le hle]; omega
  · rw [cyclicDist_comm, cyclicDist_of_le hle]; omega

/-- Cyclic distance on `Fin n` is strictly less than `n`. -/
theorem cyclicDist_lt {n : ℕ} (i j : Fin n) : cyclicDist i j < n := by
  have := i.isLt; have := cyclicDist_le_half i j; omega

private theorem mod_add_of_ge {n a b : ℕ} (ha : a < n) (hb : b < n) (h : n ≤ a + b) :
    (a + b) % n = a + b - n := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_sub_cancel {n a b k : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + k) % n = b) : (b + n - a) % n = k % n := by
  have hmod : (a + k % n) % n = b := by rw [Nat.add_mod_mod, h]
  have hlt : k % n < n := Nat.mod_lt k (by omega)
  by_cases hsum : a + k % n < n
  · rw [Nat.mod_eq_of_lt hsum] at hmod
    rw [show b + n - a = k % n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rw [mod_add_of_ge ha hlt (by omega)] at hmod
    rw [show b + n - a = k % n by omega, Nat.mod_eq_of_lt hlt]

private theorem mod_add_cancel_right {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have h1 : (a + c % n) % n = (b + c % n) % n := by rw [Nat.add_mod_mod, Nat.add_mod_mod, h]
  have hc : c % n < n := Nat.mod_lt c (by omega)
  by_cases hA : a + c % n < n <;> by_cases hB : b + c % n < n
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; omega
  · rw [Nat.mod_eq_of_lt hA, mod_add_of_ge hb hc (by omega)] at h1; omega
  · rw [mod_add_of_ge ha hc (by omega), Nat.mod_eq_of_lt hB] at h1; omega
  · rw [mod_add_of_ge ha hc (by omega), mod_add_of_ge hb hc (by omega)] at h1; omega

/-- Modular characterization of the cyclic distance bound `cyclicDist i j ≤ b`. -/
theorem cyclicDist_le_iff {n : ℕ} {i j : Fin n} {b : ℕ} :
    cyclicDist i j ≤ b ↔
      ∃ k : ℕ, k ≤ b ∧ ((i.val + k) % n = j.val ∨ (j.val + k) % n = i.val) := by
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    rw [cyclicDist_def, min_le_iff] at h
    rcases h with h1 | h2
    · refine ⟨(i.val + n - j.val) % n, h1, Or.inr ?_⟩
      rw [Nat.add_mod_mod, show j.val + (i.val + n - j.val) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · refine ⟨(j.val + n - i.val) % n, h2, Or.inl ?_⟩
      rw [Nat.add_mod_mod, show i.val + (j.val + n - i.val) = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rintro ⟨k, hk, h1 | h2⟩
    · exact le_trans (min_le_right _ _)
        (by rw [mod_add_sub_cancel hi hj h1]; exact le_trans (Nat.mod_le k n) hk)
    · exact le_trans (min_le_left _ _)
        (by rw [mod_add_sub_cancel hj hi h2]; exact le_trans (Nat.mod_le k n) hk)

private theorem forward_add_right {n : ℕ} (i j k : Fin n) :
    ((i + k).val + n - (j + k).val) % n = (i.val + n - j.val) % n := by
  have hi := i.isLt; have hj := j.isLt
  refine mod_add_sub_cancel (j + k).isLt (i + k).isLt ?_
  simp only [Fin.val_add]
  rw [Nat.mod_add_mod, show j.val + k.val + (i.val + n - j.val) = (i.val + k.val) + n by omega,
    Nat.add_mod_right]

private theorem fin_sub_add_cancel {n : ℕ} (q k : Fin n) : (q - k) + k = q := by
  apply Fin.ext; simp only [Fin.val_add, Fin.val_sub]
  rw [Nat.mod_add_mod, show n - k.val + q.val + k.val = q.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]

/-- Cyclic distance is invariant under right translation on `Fin n`. -/
@[simp, grind =]
theorem cyclicDist_add_right {n : ℕ} (i j k : Fin n) :
    cyclicDist (i + k) (j + k) = cyclicDist i j := by
  simp only [cyclicDist_def, forward_add_right]

/-- Cyclic distance is invariant under left translation on `Fin n`. -/
@[simp, grind =]
theorem cyclicDist_add_left {n : ℕ} (k i j : Fin n) :
    cyclicDist (k + i) (k + j) = cyclicDist i j := by
  rw [add_comm k i, add_comm k j, cyclicDist_add_right]

/-- Cyclic distance is invariant under right subtraction on `Fin n`. -/
@[simp, grind =]
theorem cyclicDist_sub_right {n : ℕ} (i j k : Fin n) :
    cyclicDist (i - k) (j - k) = cyclicDist i j := by
  rw [← cyclicDist_add_right (i - k) (j - k) k, fin_sub_add_cancel, fin_sub_add_cancel]

/-- Triangle inequality for the cyclic distance on `Fin n`. -/
theorem cyclicDist_triangle {n : ℕ} (i j k : Fin n) :
    cyclicDist i k ≤ cyclicDist i j + cyclicDist j k := by
  have hi := i.isLt; have hk := k.isLt
  obtain ⟨d₁, hd₁, h1⟩ := cyclicDist_le_iff.mp (le_refl (cyclicDist i j))
  obtain ⟨d₂, hd₂, h2⟩ := cyclicDist_le_iff.mp (le_refl (cyclicDist j k))
  apply cyclicDist_le_iff.mpr
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨d₁ + d₂, by omega,
      Or.inl (by rw [← Nat.add_assoc, ← Nat.mod_add_mod, h1, h2])⟩
  · rcases le_total d₁ d₂ with hle | hle
    · refine ⟨d₂ - d₁, by omega, Or.inr (mod_add_cancel_right (c := d₁)
        (Nat.mod_lt _ (by omega)) hi ?_)⟩
      rw [Nat.mod_add_mod, show k.val + (d₂ - d₁) + d₁ = k.val + d₂ by omega, h2, h1]
    · refine ⟨d₁ - d₂, by omega, Or.inl (mod_add_cancel_right (c := d₂)
        (Nat.mod_lt _ (by omega)) hk ?_)⟩
      rw [Nat.mod_add_mod, show i.val + (d₁ - d₂) + d₂ = i.val + d₁ by omega, h1, h2]
  · rcases le_total d₁ d₂ with hle | hle
    · refine ⟨d₂ - d₁, by omega, Or.inl ?_⟩
      rw [← h1, Nat.mod_add_mod, show j.val + d₁ + (d₂ - d₁) = j.val + d₂ by omega, h2]
    · refine ⟨d₁ - d₂, by omega, Or.inr ?_⟩
      rw [← h2, Nat.mod_add_mod, show j.val + d₂ + (d₁ - d₂) = j.val + d₁ by omega, h1]
  · refine ⟨d₁ + d₂, by omega, Or.inr ?_⟩
    rw [show k.val + (d₁ + d₂) = k.val + d₂ + d₁ by omega, ← Nat.mod_add_mod, h2, h1]

/-- The closed cyclic ball of radius `b` centered at `i : Fin n`. -/
def cyclicBall (n b : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ cyclicDist i j ≤ b)

theorem cyclicBall_def (n b : ℕ) (i : Fin n) :
    cyclicBall n b i = Finset.univ.filter (fun j ↦ cyclicDist i j ≤ b) := rfl

@[simp, grind =]
theorem mem_cyclicBall {n b : ℕ} {i j : Fin n} :
    j ∈ cyclicBall n b i ↔ cyclicDist i j ≤ b := by simp [cyclicBall_def]

theorem self_mem_cyclicBall {n b : ℕ} (i : Fin n) : i ∈ cyclicBall n b i := by simp

theorem cyclicBall_mono {n b₁ b₂ : ℕ} (h : b₁ ≤ b₂) (i : Fin n) :
    cyclicBall n b₁ i ⊆ cyclicBall n b₂ i :=
  fun _ hj ↦ mem_cyclicBall.mpr (le_trans (mem_cyclicBall.mp hj) h)

/-- The cyclic ball of radius `0` centered at `i` is the singleton `{i}`. -/
@[simp, grind =]
theorem cyclicBall_zero {n : ℕ} (i : Fin n) : cyclicBall n 0 i = {i} := by ext j; simp [eq_comm]

/-- When `n ≤ 2 * b + 1`, the cyclic ball of radius `b` covers all of `Fin n`. -/
theorem cyclicBall_eq_univ_of_le {n b : ℕ} (h : n ≤ 2 * b + 1) (i : Fin n) :
    cyclicBall n b i = Finset.univ := by
  ext j; have := cyclicDist_le_half i j; simp only [mem_cyclicBall, Finset.mem_univ, iff_true]
  omega

/-- When `n ≤ 2 * b + 1`, the cyclic ball of radius `b` has cardinality `n`. -/
theorem card_cyclicBall_of_le {n b : ℕ} (h : n ≤ 2 * b + 1) (i : Fin n) :
    (cyclicBall n b i).card = n := by
  rw [cyclicBall_eq_univ_of_le h i, Finset.card_univ, Fintype.card_fin]

/-- When `2 * b < n`, the cyclic ball of radius `b` centered at `i` has exact cardinality
`2 * b + 1`. -/
theorem card_cyclicBall_of_two_mul_lt {n b : ℕ} (h : 2 * b < n) (i : Fin n) :
    (cyclicBall n b i).card = 2 * b + 1 := by
  let f : Fin (2 * b + 1) → Fin n := fun m ↦
    ⟨(i.val + m.val + n - b) % n, Nat.mod_lt _ (by omega)⟩
  have hf_mem : ∀ m : Fin (2 * b + 1), f m ∈ cyclicBall n b i := by
    intro m; rw [mem_cyclicBall, cyclicDist_le_iff]
    by_cases hm : b ≤ m.val
    · refine ⟨m.val - b, by omega, Or.inl ?_⟩
      change (i.val + (m.val - b)) % n = (i.val + m.val + n - b) % n
      rw [show i.val + m.val + n - b = i.val + (m.val - b) + n by omega, Nat.add_mod_right]
    · refine ⟨b - m.val, by omega, Or.inr ?_⟩
      change ((i.val + m.val + n - b) % n + (b - m.val)) % n = i.val
      rw [Nat.mod_add_mod, show i.val + m.val + n - b + (b - m.val) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ Fin.ext <|
    mod_add_cancel_right (n := n) (a := m₁.val) (b := m₂.val) (c := i.val + n - b)
      (by omega) (by omega) <| by
      simpa only [show m₁.val + (i.val + n - b) = i.val + m₁.val + n - b by omega,
        show m₂.val + (i.val + n - b) = i.val + m₂.val + n - b by omega]
        using congrArg Fin.val heq
  have hf_surj : ∀ j ∈ cyclicBall n b i, ∃ m : Fin (2 * b + 1), f m = j := by
    intro j hj
    obtain ⟨k, hk, h1 | h2⟩ := cyclicDist_le_iff.mp (mem_cyclicBall.mp hj)
    · refine ⟨⟨b + k, by omega⟩, Fin.ext ?_⟩
      change (i.val + (b + k) + n - b) % n = j.val
      rw [show i.val + (b + k) + n - b = (i.val + k) + n by omega, Nat.add_mod_right, h1]
    · refine ⟨⟨b - k, by omega⟩, Fin.ext ?_⟩
      change (i.val + (b - k) + n - b) % n = j.val
      rw [show i.val + (b - k) + n - b = i.val + (n - k) by omega, ← h2, Nat.mod_add_mod,
        show j.val + k + (n - k) = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hbij : (cyclicBall n b i).card = (Finset.univ : Finset (Fin (2 * b + 1))).card :=
    (Finset.card_bij (fun m _ ↦ f m) (fun m _ ↦ hf_mem m) (fun _ _ _ _ hEq ↦ hf_inj hEq)
      (fun j hj ↦ by
        obtain ⟨m, rfl⟩ := hf_surj j hj; exact ⟨m, Finset.mem_univ m, rfl⟩)).symm
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem card_cyclicBandPairs (n b : ℕ) :
    (Finset.univ.filter (fun ij : Fin n × Fin n ↦ cyclicDist ij.1 ij.2 ≤ b)).card =
      ∑ i : Fin n, (cyclicBall n b i).card := by
  have hEq : Finset.univ.filter (fun ij : Fin n × Fin n ↦ cyclicDist ij.1 ij.2 ≤ b) =
      (Finset.univ.sigma (fun i : Fin n ↦ cyclicBall n b i)).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      mem_cyclicBall, Sigma.exists]
    exact ⟨fun h ↦ ⟨i, j, h, rfl⟩, by rintro ⟨_, _, h, hEq⟩; cases hEq; exact h⟩
  rw [hEq, Finset.card_map, Finset.card_sigma]

private theorem bijective_addRight_prod {n : ℕ} {β : Type*} (k : Fin n) :
    Function.Bijective (fun p : Fin n × β ↦ (p.1 + k, p.2)) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) h.2,
    fun ⟨q, b⟩ ↦ ⟨(q - k, b), Prod.ext (fin_sub_add_cancel q k) rfl⟩⟩

end CyclicDist

/-! ### 2. 1D cyclic banded matrices -/

section CyclicBanded

variable {n b : ℕ} {R : Type*} {A B : Matrix (Fin n) (Fin n) R}

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is **cyclic banded** with half-bandwidth `b` if
`A i j = 0` whenever `b < cyclicDist i j`. -/
def IsCyclicBanded [Zero R] (b : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, b < cyclicDist i j → A i j = 0

theorem isCyclicBanded_def [Zero R] (b : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicBanded b A ↔ ∀ i j : Fin n, b < cyclicDist i j → A i j = 0 := Iff.rfl

@[simp, grind =]
theorem isCyclicBanded_iff [Zero R] :
    IsCyclicBanded b A ↔ ∀ i j : Fin n, b < cyclicDist i j → A i j = 0 := Iff.rfl

/-- Cyclic bandedness is monotone in the half-bandwidth `b`. -/
theorem IsCyclicBanded.mono [Zero R] {b₁ b₂ : ℕ} (hA : IsCyclicBanded b₁ A) (hle : b₁ ≤ b₂) :
    IsCyclicBanded b₂ A := fun i j hij ↦ hA i j (lt_of_le_of_lt hle hij)

theorem isCyclicBanded_zero [Zero R] (b : ℕ) :
    IsCyclicBanded b (0 : Matrix (Fin n) (Fin n) R) := fun _ _ _ ↦ rfl

theorem isCyclicBanded_one [Zero R] [One R] (b : ℕ) :
    IsCyclicBanded b (1 : Matrix (Fin n) (Fin n) R) := fun i j hij ↦ by
  have hne : i ≠ j := fun h ↦ by subst h; simp at hij
  simp [hne]

theorem isCyclicBanded_diagonal [Zero R] (b : ℕ) (d : Fin n → R) :
    IsCyclicBanded b (Matrix.diagonal d) := fun i j hij ↦ by
  have hne : i ≠ j := fun h ↦ by subst h; simp at hij
  simp [hne]

/-- A matrix has cyclic bandwidth `0` if and only if it is diagonal. -/
theorem isCyclicBanded_zero_iff_eq_diagonal [Zero R] :
    IsCyclicBanded 0 A ↔ A = Matrix.diagonal (Matrix.diag A) := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ isCyclicBanded_diagonal 0 (Matrix.diag A)⟩
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hA i j (Nat.pos_of_ne_zero (by simp [hij]))]

theorem IsCyclicBanded.transpose [Zero R] (hA : IsCyclicBanded b A) : IsCyclicBanded b Aᵀ :=
  fun i j hij ↦ hA j i (by rwa [cyclicDist_comm])

theorem isCyclicBanded_transpose_iff [Zero R] : IsCyclicBanded b Aᵀ ↔ IsCyclicBanded b A :=
  ⟨fun h ↦ by simpa using h.transpose, IsCyclicBanded.transpose⟩

/-- A circulant matrix `Matrix.circulant v` is cyclic banded with half-bandwidth `b` if and only
if its generator `v` vanishes outside the cyclic ball of radius `b` around `0`. -/
theorem isCyclicBanded_circulant_iff [Zero R] [NeZero n] {v : Fin n → R} :
    IsCyclicBanded b (Matrix.circulant v) ↔ ∀ k : Fin n, b < cyclicDist k 0 → v k = 0 := by
  refine ⟨fun h k hk ↦ by simpa [Matrix.circulant_apply] using h k 0 hk, fun h i j hij ↦ ?_⟩
  have hd : cyclicDist (i - j) 0 = cyclicDist i j := by rw [← sub_self j, cyclicDist_sub_right]
  exact h (i - j) (by rwa [hd])

theorem IsCyclicBanded.add [AddZeroClass R] (hA : IsCyclicBanded b A) (hB : IsCyclicBanded b B) :
    IsCyclicBanded b (A + B) := fun i j hij ↦ by simp [hA i j hij, hB i j hij]

theorem IsCyclicBanded.neg [NegZeroClass R] (hA : IsCyclicBanded b A) : IsCyclicBanded b (-A) :=
  fun i j hij ↦ by simp [hA i j hij]

theorem IsCyclicBanded.sub [SubNegZeroMonoid R] (hA : IsCyclicBanded b A)
    (hB : IsCyclicBanded b B) : IsCyclicBanded b (A - B) :=
  fun i j hij ↦ by simp [hA i j hij, hB i j hij]

theorem IsCyclicBanded.smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (hA : IsCyclicBanded b A) : IsCyclicBanded b (s • A) :=
  fun i j hij ↦ by simp [hA i j hij]

theorem IsCyclicBanded.conjTranspose [AddMonoid R] [StarAddMonoid R] (hA : IsCyclicBanded b A) :
    IsCyclicBanded b Aᴴ :=
  fun i j hij ↦ by simp [Matrix.conjTranspose_apply, hA j i (by rwa [cyclicDist_comm])]

theorem isCyclicBanded_conjTranspose_iff [AddMonoid R] [StarAddMonoid R] :
    IsCyclicBanded b Aᴴ ↔ IsCyclicBanded b A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsCyclicBanded.conjTranspose⟩

/-- The product of cyclic banded matrices with half-bandwidths `b₁` and `b₂` is cyclic banded
with half-bandwidth `b₁ + b₂`. -/
theorem IsCyclicBanded.mul [NonUnitalNonAssocSemiring R] {b₁ b₂ : ℕ}
    (hA : IsCyclicBanded b₁ A) (hB : IsCyclicBanded b₂ B) :
    IsCyclicBanded (b₁ + b₂) (A * B) := by
  intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have htri := cyclicDist_triangle i k j
  by_cases h1 : b₁ < cyclicDist i k
  · simp [hA i k h1]
  · simp [hB k j (by omega)]

end CyclicBanded

/-! ### 3. 1D block cyclic banded and block circulant matrices -/

section BlockCyclicBanded

variable {n b : ℕ} {α β γ R : Type*} {A B : Matrix (Fin n × α) (Fin n × β) R}

/-- A block matrix `A : Matrix (Fin n × α) (Fin n × β) R` is **block cyclic banded** with
half-bandwidth `b` if every block `(i, j)` with `b < cyclicDist i j` vanishes identically. -/
def IsBlockCyclicBanded [Zero R] (b : ℕ) (A : Matrix (Fin n × α) (Fin n × β) R) : Prop :=
  ∀ (i j : Fin n) (a : α) (c : β), b < cyclicDist i j → A (i, a) (j, c) = 0

theorem isBlockCyclicBanded_def [Zero R] (b : ℕ) (A : Matrix (Fin n × α) (Fin n × β) R) :
    IsBlockCyclicBanded b A ↔
      ∀ (i j : Fin n) (a : α) (c : β), b < cyclicDist i j → A (i, a) (j, c) = 0 := Iff.rfl

@[simp, grind =]
theorem isBlockCyclicBanded_iff [Zero R] :
    IsBlockCyclicBanded b A ↔
      ∀ (i j : Fin n) (a : α) (c : β), b < cyclicDist i j → A (i, a) (j, c) = 0 := Iff.rfl

/-- Block cyclic bandedness is monotone in the half-bandwidth `b`. -/
theorem IsBlockCyclicBanded.mono [Zero R] {b₁ b₂ : ℕ}
    (hA : IsBlockCyclicBanded b₁ A) (hle : b₁ ≤ b₂) : IsBlockCyclicBanded b₂ A :=
  fun i j a c hij ↦ hA i j a c (lt_of_le_of_lt hle hij)

theorem isBlockCyclicBanded_zero [Zero R] (b : ℕ) :
    IsBlockCyclicBanded b (0 : Matrix (Fin n × α) (Fin n × β) R) := fun _ _ _ _ _ ↦ rfl

theorem isBlockCyclicBanded_one [DecidableEq α] [Zero R] [One R] (b : ℕ) :
    IsBlockCyclicBanded b (1 : Matrix (Fin n × α) (Fin n × α) R) := fun i j a c hij ↦ by
  have hne : (i, a) ≠ (j, c) := fun h ↦ by have hi := congrArg Prod.fst h; subst hi; simp at hij
  simp [hne]

theorem IsBlockCyclicBanded.transpose [Zero R] (hA : IsBlockCyclicBanded b A) :
    IsBlockCyclicBanded b Aᵀ := fun i j a c hij ↦ hA j i c a (by rwa [cyclicDist_comm])

theorem isBlockCyclicBanded_transpose_iff [Zero R] :
    IsBlockCyclicBanded b Aᵀ ↔ IsBlockCyclicBanded b A :=
  ⟨fun h ↦ by simpa using h.transpose, IsBlockCyclicBanded.transpose⟩

/-- A matrix has block cyclic bandwidth `0` if and only if all off-diagonal blocks vanish. -/
theorem isBlockCyclicBanded_zero_iff [Zero R] :
    IsBlockCyclicBanded 0 A ↔
      ∀ (i j : Fin n) (a : α) (c : β), i ≠ j → A (i, a) (j, c) = 0 :=
  ⟨fun hA i j a c hij ↦ hA i j a c (Nat.pos_of_ne_zero (by simp [hij])),
   fun hA i j a c hij ↦ hA i j a c (fun h ↦ by subst h; simp at hij)⟩

/-- A block matrix has cyclic bandwidth `0` if and only if it is a reindexed `Matrix.blockDiagonal`
matrix. -/
theorem isBlockCyclicBanded_zero_iff_blockDiagonal [Zero R] :
    IsBlockCyclicBanded 0 A ↔
      ∃ M : Fin n → Matrix α β R,
        A = (Matrix.blockDiagonal M).reindex (Equiv.prodComm α (Fin n))
          (Equiv.prodComm β (Fin n)) := by
  refine ⟨fun hA ↦ ⟨fun i ↦ Matrix.of fun a c ↦ A (i, a) (i, c), ?_⟩, ?_⟩
  · ext ⟨i, a⟩ ⟨j, c⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, isBlockCyclicBanded_zero_iff.mp hA i j a c hij]
  · rintro ⟨M, rfl⟩
    exact isBlockCyclicBanded_zero_iff.mpr fun i j a c hij ↦ by
      simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, hij]

theorem IsBlockCyclicBanded.add [AddZeroClass R] (hA : IsBlockCyclicBanded b A)
    (hB : IsBlockCyclicBanded b B) : IsBlockCyclicBanded b (A + B) :=
  fun i j a c hij ↦ by simp [hA i j a c hij, hB i j a c hij]

theorem IsBlockCyclicBanded.neg [NegZeroClass R] (hA : IsBlockCyclicBanded b A) :
    IsBlockCyclicBanded b (-A) := fun i j a c hij ↦ by simp [hA i j a c hij]

theorem IsBlockCyclicBanded.sub [SubNegZeroMonoid R] (hA : IsBlockCyclicBanded b A)
    (hB : IsBlockCyclicBanded b B) : IsBlockCyclicBanded b (A - B) :=
  fun i j a c hij ↦ by simp [hA i j a c hij, hB i j a c hij]

theorem IsBlockCyclicBanded.smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (hA : IsBlockCyclicBanded b A) : IsBlockCyclicBanded b (s • A) :=
  fun i j a c hij ↦ by simp [hA i j a c hij]

theorem IsBlockCyclicBanded.conjTranspose [AddMonoid R] [StarAddMonoid R]
    (hA : IsBlockCyclicBanded b A) : IsBlockCyclicBanded b Aᴴ :=
  fun i j a c hij ↦ by simp [Matrix.conjTranspose_apply, hA j i c a (by rwa [cyclicDist_comm])]

theorem isBlockCyclicBanded_conjTranspose_iff [AddMonoid R] [StarAddMonoid R] :
    IsBlockCyclicBanded b Aᴴ ↔ IsBlockCyclicBanded b A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsBlockCyclicBanded.conjTranspose⟩

/-- The product of block cyclic banded matrices with half-bandwidths `b₁` and `b₂` is block
cyclic banded with half-bandwidth `b₁ + b₂`. -/
theorem IsBlockCyclicBanded.mul [Fintype β] [NonUnitalNonAssocSemiring R] {b₁ b₂ : ℕ}
    {C : Matrix (Fin n × β) (Fin n × γ) R}
    (hA : IsBlockCyclicBanded b₁ A) (hC : IsBlockCyclicBanded b₂ C) :
    IsBlockCyclicBanded (b₁ + b₂) (A * C) := by
  intro i j a c hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have htri := cyclicDist_triangle i p.1 j
  by_cases h1 : b₁ < cyclicDist i p.1
  · simp [hA i p.1 a p.2 h1]
  · simp [hC p.1 j p.2 c (by omega)]

/-- The allowed index support of a 1D block cyclic banded matrix of half-bandwidth `b`. -/
def blockCyclicBandSupport (n b : ℕ) (α β : Type*) [Fintype α] [Fintype β] :
    Finset ((Fin n × α) × (Fin n × β)) :=
  Finset.univ.filter (fun p ↦ cyclicDist p.1.1 p.2.1 ≤ b)

theorem blockCyclicBandSupport_def (n b : ℕ) (α β : Type*) [Fintype α] [Fintype β] :
    blockCyclicBandSupport n b α β =
      Finset.univ.filter (fun p ↦ cyclicDist p.1.1 p.2.1 ≤ b) := rfl

@[simp, grind =]
theorem mem_blockCyclicBandSupport [Fintype α] [Fintype β] {p : (Fin n × α) × (Fin n × β)} :
    p ∈ blockCyclicBandSupport n b α β ↔ cyclicDist p.1.1 p.2.1 ≤ b := by
  simp [blockCyclicBandSupport_def]

private theorem card_blockCyclicBandSupport_eq_sum (n b : ℕ) (α β : Type*)
    [Fintype α] [Fintype β] :
    (blockCyclicBandSupport n b α β).card =
      (∑ i : Fin n, (cyclicBall n b i).card) * Fintype.card α * Fintype.card β := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij ↦ cyclicDist ij.1 ij.2 ≤ b)
  have hcard : (blockCyclicBandSupport n b α β).card =
      (S ×ˢ (Finset.univ : Finset (α × β))).card :=
    Finset.card_equiv (Equiv.prodProdProdComm (Fin n) α (Fin n) β) fun p ↦ by
      rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [S, Equiv.prodProdProdComm]
  rw [hcard, Finset.card_product, card_cyclicBandPairs, Finset.card_univ, Fintype.card_prod]
  ring

/-- Exact cardinality of the 1D block cyclic band support when `2 * b < n`. -/
theorem card_blockCyclicBandSupport_of_two_mul_lt (h : 2 * b < n)
    (α β : Type*) [Fintype α] [Fintype β] :
    (blockCyclicBandSupport n b α β).card =
      n * Fintype.card α * Fintype.card β * (2 * b + 1) := by
  rw [card_blockCyclicBandSupport_eq_sum]
  have hsum : ∑ i : Fin n, (cyclicBall n b i).card = n * (2 * b + 1) := by
    simp [card_cyclicBall_of_two_mul_lt h]
  rw [hsum]; ring

/-- Exact cardinality of the 1D block cyclic band support when `n ≤ 2 * b + 1`. -/
theorem card_blockCyclicBandSupport_of_le (h : n ≤ 2 * b + 1)
    (α β : Type*) [Fintype α] [Fintype β] :
    (blockCyclicBandSupport n b α β).card = n * n * Fintype.card α * Fintype.card β := by
  rw [card_blockCyclicBandSupport_eq_sum]
  have hsum : ∑ i : Fin n, (cyclicBall n b i).card = n * n := by simp [card_cyclicBall_of_le h]
  rw [hsum]

/-- A block matrix `A : Matrix (Fin n × α) (Fin n × β) R` is **block circulant** if its blocks
are invariant under simultaneous cyclic shifts of the block row and column indices. -/
def IsBlockCirculant (A : Matrix (Fin n × α) (Fin n × β) R) : Prop :=
  ∀ (i j k : Fin n) (a : α) (c : β), A (i + k, a) (j + k, c) = A (i, a) (j, c)

theorem isBlockCirculant_def (A : Matrix (Fin n × α) (Fin n × β) R) :
    IsBlockCirculant A ↔
      ∀ (i j k : Fin n) (a : α) (c : β), A (i + k, a) (j + k, c) = A (i, a) (j, c) := Iff.rfl

@[simp, grind =]
theorem isBlockCirculant_iff :
    IsBlockCirculant A ↔
      ∀ (i j k : Fin n) (a : α) (c : β), A (i + k, a) (j + k, c) = A (i, a) (j, c) := Iff.rfl

/-- A block matrix over `Fin n` (`[NeZero n]`) is block circulant if and only if every block
`(i, j)` depends only on `i - j` via the `0`-th block column. -/
theorem isBlockCirculant_iff_sub [NeZero n] :
    IsBlockCirculant A ↔
      ∀ (i j : Fin n) (a : α) (c : β), A (i, a) (j, c) = A (i - j, a) (0, c) :=
  ⟨fun hA i j a c ↦ by simpa [sub_add_cancel, zero_add] using hA (i - j) 0 j a c,
   fun hA i j k a c ↦ by rw [hA (i + k) (j + k) a c, hA i j a c, add_sub_add_right_eq_sub]⟩

theorem isBlockCirculant_zero [Zero R] :
    IsBlockCirculant (0 : Matrix (Fin n × α) (Fin n × β) R) := fun _ _ _ _ _ ↦ rfl

theorem isBlockCirculant_one [DecidableEq α] [Zero R] [One R] :
    IsBlockCirculant (1 : Matrix (Fin n × α) (Fin n × α) R) := fun i j k a c ↦ by
  have hiff : (i + k, a) = (j + k, c) ↔ (i, a) = (j, c) := by simp
  simp only [Matrix.one_apply, hiff]

theorem IsBlockCirculant.add [Add R] (hA : IsBlockCirculant A) (hB : IsBlockCirculant B) :
    IsBlockCirculant (A + B) := fun i j k a c ↦ by simp [hA i j k a c, hB i j k a c]

theorem IsBlockCirculant.neg [Neg R] (hA : IsBlockCirculant A) : IsBlockCirculant (-A) :=
  fun i j k a c ↦ by simp [hA i j k a c]

theorem IsBlockCirculant.sub [Sub R] (hA : IsBlockCirculant A) (hB : IsBlockCirculant B) :
    IsBlockCirculant (A - B) := fun i j k a c ↦ by simp [hA i j k a c, hB i j k a c]

theorem IsBlockCirculant.smul {S : Type*} [SMul S R] (s : S) (hA : IsBlockCirculant A) :
    IsBlockCirculant (s • A) := fun i j k a c ↦ by simp [hA i j k a c]

theorem IsBlockCirculant.transpose (hA : IsBlockCirculant A) : IsBlockCirculant Aᵀ :=
  fun i j k a c ↦ hA j i k c a

theorem isBlockCirculant_transpose_iff : IsBlockCirculant Aᵀ ↔ IsBlockCirculant A :=
  ⟨fun h ↦ by simpa using h.transpose, IsBlockCirculant.transpose⟩

theorem IsBlockCirculant.conjTranspose [Star R] (hA : IsBlockCirculant A) :
    IsBlockCirculant Aᴴ := fun i j k a c ↦ by simp [Matrix.conjTranspose_apply, hA j i k c a]

/-- The product of two block circulant matrices is block circulant. -/
theorem IsBlockCirculant.mul [Fintype β] [NonUnitalNonAssocSemiring R]
    {C : Matrix (Fin n × β) (Fin n × γ) R}
    (hA : IsBlockCirculant A) (hC : IsBlockCirculant C) : IsBlockCirculant (A * C) := by
  intro i j k a c; simp only [Matrix.mul_apply]
  refine (Fintype.sum_bijective (fun p : Fin n × β ↦ (p.1 + k, p.2))
    (bijective_addRight_prod k) _ _ ?_).symm
  rintro ⟨r, d⟩; exact congrArg₂ (· * ·) (hA i r k a d).symm (hC r j k d c).symm

/-- A `Unit`-block matrix on `Fin n` (`[NeZero n]`) is block circulant if and only if it is
induced by a scalar `Matrix.circulant v`. -/
theorem isBlockCirculant_unit_iff_exists_circulant [NeZero n]
    {U : Matrix (Fin n × Unit) (Fin n × Unit) R} :
    IsBlockCirculant U ↔
      ∃ v : Fin n → R, ∀ i j : Fin n, U (i, ()) (j, ()) = Matrix.circulant v i j := by
  rw [isBlockCirculant_iff_sub]
  refine ⟨fun hU ↦ ⟨fun k ↦ U (k, ()) (0, ()), fun i j ↦ by
      simpa [Matrix.circulant_apply] using hU i j () ()⟩, ?_⟩
  rintro ⟨v, hv⟩ i j ⟨⟩ ⟨⟩
  rw [hv i j, hv (i - j) 0]; simp [Matrix.circulant_apply]

/-- Cyclic shift by `k : Fin n` on block-indexed vectors `Fin n × α → R`. -/
def blockCyclicShift (k : Fin n) (x : Fin n × α → R) : Fin n × α → R :=
  fun p ↦ x (p.1 + k, p.2)

theorem blockCyclicShift_def (k : Fin n) (x : Fin n × α → R) :
    blockCyclicShift k x = fun p ↦ x (p.1 + k, p.2) := rfl

@[simp, grind =]
theorem blockCyclicShift_apply (k : Fin n) (x : Fin n × α → R) (p : Fin n × α) :
    blockCyclicShift k x p = x (p.1 + k, p.2) := rfl

/-- Block circulant matrices commute with cyclic block shifts under `Matrix.mulVec`. -/
theorem IsBlockCirculant.mulVec_blockCyclicShift [Fintype β] [NonUnitalNonAssocSemiring R]
    (hA : IsBlockCirculant A) (k : Fin n) (x : Fin n × β → R) :
    A *ᵥ blockCyclicShift k x = blockCyclicShift k (A *ᵥ x) := by
  ext ⟨i, a⟩; simp only [Matrix.mulVec, dotProduct, blockCyclicShift_apply]
  refine Fintype.sum_bijective (fun p : Fin n × β ↦ (p.1 + k, p.2))
    (bijective_addRight_prod k) _ _ ?_
  rintro ⟨r, d⟩; exact congrArg (· * x (r + k, d)) (hA i r k a d).symm

/-- Over a semiring `R`, a block matrix is block circulant if and only if its `mulVec` action is
equivariant under all cyclic block shifts. -/
theorem isBlockCirculant_iff_mulVec_blockCyclicShift [Fintype β] [Semiring R] :
    IsBlockCirculant A ↔
      ∀ (k : Fin n) (x : Fin n × β → R),
        A *ᵥ blockCyclicShift k x = blockCyclicShift k (A *ᵥ x) := by
  refine ⟨IsBlockCirculant.mulVec_blockCyclicShift, fun h i j k a c ↦ ?_⟩
  classical
  let e : Fin n × β → R := Pi.single (j + k, c) (1 : R)
  have hfun := congrFun (h k e) (i, a)
  simp only [Matrix.mulVec, dotProduct, blockCyclicShift_apply] at hfun
  have hlhs : (∑ p : Fin n × β, A (i, a) p * e (p.1 + k, p.2)) = A (i, a) (j, c) := by
    rw [Finset.sum_eq_single (j, c)]
    · simp [e]
    · intro p _ hp
      have hne : (p.1 + k, p.2) ≠ (j + k, c) := fun hEq ↦ by
        simp only [Prod.mk.injEq] at hEq; exact hp (Prod.ext (add_right_cancel hEq.1) hEq.2)
      simp [e, Pi.single_eq_of_ne hne]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  have hrhs : (∑ p : Fin n × β, A (i + k, a) p * e p) = A (i + k, a) (j + k, c) := by
    rw [Finset.sum_eq_single (j + k, c)]
    · simp [e]
    · intro p _ hp; simp [e, Pi.single_eq_of_ne hp]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  rw [hlhs, hrhs] at hfun; exact hfun.symm

end BlockCyclicBanded

/-! ### 4. 2D product-grid block cyclic banded and block circulant matrices -/

section BlockCyclicBanded2D

variable {n₁ n₂ b₁ b₂ : ℕ} {α β γ R : Type*}
  {A B : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R}

/-- A 2D product-grid block matrix is **2D block cyclic banded** with half-bandwidths `(b₁, b₂)`
if block `(i, j)` vanishes whenever `b₁ < cyclicDist i.1 j.1` or `b₂ < cyclicDist i.2 j.2`. -/
def IsBlockCyclicBanded2D [Zero R] (b₁ b₂ : ℕ)
    (A : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) : Prop :=
  ∀ (i j : Fin n₁ × Fin n₂) (a : α) (c : β),
    b₁ < cyclicDist i.1 j.1 ∨ b₂ < cyclicDist i.2 j.2 → A (i, a) (j, c) = 0

theorem isBlockCyclicBanded2D_def [Zero R] (b₁ b₂ : ℕ)
    (A : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) :
    IsBlockCyclicBanded2D b₁ b₂ A ↔
      ∀ (i j : Fin n₁ × Fin n₂) (a : α) (c : β),
        b₁ < cyclicDist i.1 j.1 ∨ b₂ < cyclicDist i.2 j.2 → A (i, a) (j, c) = 0 := Iff.rfl

@[simp, grind =]
theorem isBlockCyclicBanded2D_iff [Zero R] :
    IsBlockCyclicBanded2D b₁ b₂ A ↔
      ∀ (i j : Fin n₁ × Fin n₂) (a : α) (c : β),
        b₁ < cyclicDist i.1 j.1 ∨ b₂ < cyclicDist i.2 j.2 → A (i, a) (j, c) = 0 := Iff.rfl

/-- 2D block cyclic bandedness is monotone in both half-bandwidths. -/
theorem IsBlockCyclicBanded2D.mono [Zero R] {b₁' b₂' : ℕ} (hA : IsBlockCyclicBanded2D b₁ b₂ A)
    (h1 : b₁ ≤ b₁') (h2 : b₂ ≤ b₂') : IsBlockCyclicBanded2D b₁' b₂' A :=
  fun i j a c hij ↦ hA i j a c (hij.elim (fun h ↦ Or.inl (lt_of_le_of_lt h1 h))
    (fun h ↦ Or.inr (lt_of_le_of_lt h2 h)))

theorem isBlockCyclicBanded2D_zero [Zero R] (b₁ b₂ : ℕ) :
    IsBlockCyclicBanded2D b₁ b₂
      (0 : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) :=
  fun _ _ _ _ _ ↦ rfl

theorem isBlockCyclicBanded2D_one [DecidableEq α] [Zero R] [One R] (b₁ b₂ : ℕ) :
    IsBlockCyclicBanded2D b₁ b₂
      (1 : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × α) R) := by
  intro i j a c hij
  have hne : (i, a) ≠ (j, c) := fun h ↦ by have hi := congrArg Prod.fst h; subst hi; simp at hij
  simp [hne]

theorem IsBlockCyclicBanded2D.transpose [Zero R] (hA : IsBlockCyclicBanded2D b₁ b₂ A) :
    IsBlockCyclicBanded2D b₁ b₂ Aᵀ :=
  fun i j a c hij ↦ hA j i c a (by rwa [cyclicDist_comm j.1 i.1, cyclicDist_comm j.2 i.2])

theorem isBlockCyclicBanded2D_transpose_iff [Zero R] :
    IsBlockCyclicBanded2D b₁ b₂ Aᵀ ↔ IsBlockCyclicBanded2D b₁ b₂ A :=
  ⟨fun h ↦ by simpa using h.transpose, IsBlockCyclicBanded2D.transpose⟩

theorem IsBlockCyclicBanded2D.add [AddZeroClass R] (hA : IsBlockCyclicBanded2D b₁ b₂ A)
    (hB : IsBlockCyclicBanded2D b₁ b₂ B) : IsBlockCyclicBanded2D b₁ b₂ (A + B) :=
  fun i j a c hij ↦ by simp [hA i j a c hij, hB i j a c hij]

theorem IsBlockCyclicBanded2D.neg [NegZeroClass R] (hA : IsBlockCyclicBanded2D b₁ b₂ A) :
    IsBlockCyclicBanded2D b₁ b₂ (-A) := fun i j a c hij ↦ by simp [hA i j a c hij]

theorem IsBlockCyclicBanded2D.sub [SubNegZeroMonoid R] (hA : IsBlockCyclicBanded2D b₁ b₂ A)
    (hB : IsBlockCyclicBanded2D b₁ b₂ B) : IsBlockCyclicBanded2D b₁ b₂ (A - B) :=
  fun i j a c hij ↦ by simp [hA i j a c hij, hB i j a c hij]

theorem IsBlockCyclicBanded2D.smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (hA : IsBlockCyclicBanded2D b₁ b₂ A) : IsBlockCyclicBanded2D b₁ b₂ (s • A) :=
  fun i j a c hij ↦ by simp [hA i j a c hij]

theorem IsBlockCyclicBanded2D.conjTranspose [AddMonoid R] [StarAddMonoid R]
    (hA : IsBlockCyclicBanded2D b₁ b₂ A) : IsBlockCyclicBanded2D b₁ b₂ Aᴴ := by
  intro i j a c hij; simp only [Matrix.conjTranspose_apply]
  rw [hA j i c a (by rwa [cyclicDist_comm j.1 i.1, cyclicDist_comm j.2 i.2]), star_zero]

/-- The product of 2D block cyclic banded matrices of half-bandwidths `(b₁, b₂)` and
`(b₁', b₂')` is 2D block cyclic banded of half-bandwidths `(b₁ + b₁', b₂ + b₂')`. -/
theorem IsBlockCyclicBanded2D.mul [Fintype β] [NonUnitalNonAssocSemiring R] {b₁' b₂' : ℕ}
    {C : Matrix ((Fin n₁ × Fin n₂) × β) ((Fin n₁ × Fin n₂) × γ) R}
    (hA : IsBlockCyclicBanded2D b₁ b₂ A) (hC : IsBlockCyclicBanded2D b₁' b₂' C) :
    IsBlockCyclicBanded2D (b₁ + b₁') (b₂ + b₂') (A * C) := by
  intro i j a c hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rcases hij with h1 | h2
  · have htri := cyclicDist_triangle i.1 p.1.1 j.1
    by_cases hA1 : b₁ < cyclicDist i.1 p.1.1
    · simp [hA i p.1 a p.2 (Or.inl hA1)]
    · simp [hC p.1 j p.2 c (Or.inl (by omega))]
  · have htri := cyclicDist_triangle i.2 p.1.2 j.2
    by_cases hA2 : b₂ < cyclicDist i.2 p.1.2
    · simp [hA i p.1 a p.2 (Or.inr hA2)]
    · simp [hC p.1 j p.2 c (Or.inr (by omega))]

/-- A 2D product-grid block matrix is **2D block circulant** if its blocks are invariant under
simultaneous cyclic shifts along both grid axes. -/
def IsBlockCirculant2D
    (A : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) : Prop :=
  ∀ (i j : Fin n₁ × Fin n₂) (k₁ : Fin n₁) (k₂ : Fin n₂) (a : α) (c : β),
    A ((i.1 + k₁, i.2 + k₂), a) ((j.1 + k₁, j.2 + k₂), c) = A (i, a) (j, c)

theorem isBlockCirculant2D_def
    (A : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) :
    IsBlockCirculant2D A ↔
      ∀ (i j : Fin n₁ × Fin n₂) (k₁ : Fin n₁) (k₂ : Fin n₂) (a : α) (c : β),
        A ((i.1 + k₁, i.2 + k₂), a) ((j.1 + k₁, j.2 + k₂), c) = A (i, a) (j, c) := Iff.rfl

@[simp, grind =]
theorem isBlockCirculant2D_iff :
    IsBlockCirculant2D A ↔
      ∀ (i j : Fin n₁ × Fin n₂) (k₁ : Fin n₁) (k₂ : Fin n₂) (a : α) (c : β),
        A ((i.1 + k₁, i.2 + k₂), a) ((j.1 + k₁, j.2 + k₂), c) = A (i, a) (j, c) := Iff.rfl

theorem isBlockCirculant2D_zero [Zero R] :
    IsBlockCirculant2D
      (0 : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × β) R) :=
  fun _ _ _ _ _ _ ↦ rfl

theorem isBlockCirculant2D_one [DecidableEq α] [Zero R] [One R] :
    IsBlockCirculant2D
      (1 : Matrix ((Fin n₁ × Fin n₂) × α) ((Fin n₁ × Fin n₂) × α) R) := by
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ k₁ k₂ a c
  have hiff : ((i₁ + k₁, i₂ + k₂), a) = ((j₁ + k₁, j₂ + k₂), c) ↔
      ((i₁, i₂), a) = ((j₁, j₂), c) := by simp
  simp only [Matrix.one_apply, hiff]

theorem IsBlockCirculant2D.add [Add R] (hA : IsBlockCirculant2D A) (hB : IsBlockCirculant2D B) :
    IsBlockCirculant2D (A + B) :=
  fun i j k₁ k₂ a c ↦ by simp [hA i j k₁ k₂ a c, hB i j k₁ k₂ a c]

theorem IsBlockCirculant2D.neg [Neg R] (hA : IsBlockCirculant2D A) : IsBlockCirculant2D (-A) :=
  fun i j k₁ k₂ a c ↦ by simp [hA i j k₁ k₂ a c]

theorem IsBlockCirculant2D.sub [Sub R] (hA : IsBlockCirculant2D A) (hB : IsBlockCirculant2D B) :
    IsBlockCirculant2D (A - B) :=
  fun i j k₁ k₂ a c ↦ by simp [hA i j k₁ k₂ a c, hB i j k₁ k₂ a c]

theorem IsBlockCirculant2D.smul {S : Type*} [SMul S R] (s : S) (hA : IsBlockCirculant2D A) :
    IsBlockCirculant2D (s • A) := fun i j k₁ k₂ a c ↦ by simp [hA i j k₁ k₂ a c]

theorem IsBlockCirculant2D.transpose (hA : IsBlockCirculant2D A) : IsBlockCirculant2D Aᵀ :=
  fun i j k₁ k₂ a c ↦ hA j i k₁ k₂ c a

theorem isBlockCirculant2D_transpose_iff : IsBlockCirculant2D Aᵀ ↔ IsBlockCirculant2D A :=
  ⟨fun h ↦ by simpa using h.transpose, IsBlockCirculant2D.transpose⟩

/-- The product of two 2D block circulant matrices is 2D block circulant. -/
theorem IsBlockCirculant2D.mul [Fintype β] [NonUnitalNonAssocSemiring R]
    {C : Matrix ((Fin n₁ × Fin n₂) × β) ((Fin n₁ × Fin n₂) × γ) R}
    (hA : IsBlockCirculant2D A) (hC : IsBlockCirculant2D C) : IsBlockCirculant2D (A * C) := by
  intro i j k₁ k₂ a c
  have hbij : Function.Bijective
      (fun p : (Fin n₁ × Fin n₂) × β ↦ ((p.1.1 + k₁, p.1.2 + k₂), p.2)) :=
    ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext (add_right_cancel h.1.1) (add_right_cancel h.1.2)) h.2,
      fun ⟨⟨q₁, q₂⟩, b⟩ ↦ ⟨((q₁ - k₁, q₂ - k₂), b),
        Prod.ext (Prod.ext (fin_sub_add_cancel q₁ k₁) (fin_sub_add_cancel q₂ k₂)) rfl⟩⟩
  simp only [Matrix.mul_apply]
  refine (Fintype.sum_bijective
    (fun p : (Fin n₁ × Fin n₂) × β ↦ ((p.1.1 + k₁, p.1.2 + k₂), p.2)) hbij _ _ ?_).symm
  rintro ⟨⟨r₁, r₂⟩, d⟩
  exact congrArg₂ (· * ·)
    (hA i (r₁, r₂) k₁ k₂ a d).symm (hC (r₁, r₂) j k₁ k₂ d c).symm

/-- The reindexed Kronecker product of two 1D block cyclic banded matrices is 2D block cyclic
banded. -/
theorem IsBlockCyclicBanded.kronecker_reindex {α₁ α₂ β₁ β₂ : Type*} [MulZeroClass R]
    {M₁ : Matrix (Fin n₁ × α₁) (Fin n₁ × β₁) R}
    {M₂ : Matrix (Fin n₂ × α₂) (Fin n₂ × β₂) R}
    (h₁ : IsBlockCyclicBanded b₁ M₁) (h₂ : IsBlockCyclicBanded b₂ M₂) :
    IsBlockCyclicBanded2D b₁ b₂
      ((Matrix.kroneckerMap (· * ·) M₁ M₂).reindex
        (Equiv.prodProdProdComm (Fin n₁) α₁ (Fin n₂) α₂)
        (Equiv.prodProdProdComm (Fin n₁) β₁ (Fin n₂) β₂)) := by
  intro i j a c hij
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Matrix.kroneckerMap_apply]
  rcases hij with h1 | h2
  · rw [h₁ i.1 j.1 a.1 c.1 h1, zero_mul]
  · rw [h₂ i.2 j.2 a.2 c.2 h2, mul_zero]

/-- The reindexed Kronecker product of two 1D block circulant matrices is 2D block circulant. -/
theorem IsBlockCirculant.kronecker_reindex {α₁ α₂ β₁ β₂ : Type*} [Mul R]
    {M₁ : Matrix (Fin n₁ × α₁) (Fin n₁ × β₁) R}
    {M₂ : Matrix (Fin n₂ × α₂) (Fin n₂ × β₂) R}
    (h₁ : IsBlockCirculant M₁) (h₂ : IsBlockCirculant M₂) :
    IsBlockCirculant2D
      ((Matrix.kroneckerMap (· * ·) M₁ M₂).reindex
        (Equiv.prodProdProdComm (Fin n₁) α₁ (Fin n₂) α₂)
        (Equiv.prodProdProdComm (Fin n₁) β₁ (Fin n₂) β₂)) := fun i j k₁ k₂ a c ↦ by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Matrix.kroneckerMap_apply]
  exact congrArg₂ (· * ·) (h₁ i.1 j.1 k₁ a.1 c.1) (h₂ i.2 j.2 k₂ a.2 c.2)

/-- The allowed index support of a 2D block cyclic banded matrix of half-bandwidths
`(b₁, b₂)`. -/
def blockCyclicBandSupport2D (n₁ n₂ b₁ b₂ : ℕ) (α β : Type*) [Fintype α] [Fintype β] :
    Finset (((Fin n₁ × Fin n₂) × α) × ((Fin n₁ × Fin n₂) × β)) :=
  Finset.univ.filter
    (fun p ↦ cyclicDist p.1.1.1 p.2.1.1 ≤ b₁ ∧ cyclicDist p.1.1.2 p.2.1.2 ≤ b₂)

theorem blockCyclicBandSupport2D_def (n₁ n₂ b₁ b₂ : ℕ) (α β : Type*)
    [Fintype α] [Fintype β] :
    blockCyclicBandSupport2D n₁ n₂ b₁ b₂ α β =
      Finset.univ.filter
        (fun p ↦ cyclicDist p.1.1.1 p.2.1.1 ≤ b₁ ∧ cyclicDist p.1.1.2 p.2.1.2 ≤ b₂) :=
  rfl

@[simp, grind =]
theorem mem_blockCyclicBandSupport2D [Fintype α] [Fintype β]
    {p : ((Fin n₁ × Fin n₂) × α) × ((Fin n₁ × Fin n₂) × β)} :
    p ∈ blockCyclicBandSupport2D n₁ n₂ b₁ b₂ α β ↔
      cyclicDist p.1.1.1 p.2.1.1 ≤ b₁ ∧ cyclicDist p.1.1.2 p.2.1.2 ≤ b₂ := by
  simp [blockCyclicBandSupport2D_def]

/-- Exact cardinality of the 2D block cyclic band support when `2 * b₁ < n₁` and
`2 * b₂ < n₂`. -/
theorem card_blockCyclicBandSupport2D_of_two_mul_lt (h₁ : 2 * b₁ < n₁) (h₂ : 2 * b₂ < n₂)
    (α β : Type*) [Fintype α] [Fintype β] :
    (blockCyclicBandSupport2D n₁ n₂ b₁ b₂ α β).card =
      n₁ * n₂ * Fintype.card α * Fintype.card β * (2 * b₁ + 1) * (2 * b₂ + 1) := by
  let S₁ : Finset (Fin n₁ × Fin n₁) := Finset.univ.filter (fun ij ↦ cyclicDist ij.1 ij.2 ≤ b₁)
  let S₂ : Finset (Fin n₂ × Fin n₂) := Finset.univ.filter (fun ij ↦ cyclicDist ij.1 ij.2 ≤ b₂)
  have hS₁ : S₁.card = n₁ * (2 * b₁ + 1) := by
    rw [card_cyclicBandPairs]; simp [card_cyclicBall_of_two_mul_lt h₁]
  have hS₂ : S₂.card = n₂ * (2 * b₂ + 1) := by
    rw [card_cyclicBandPairs]; simp [card_cyclicBall_of_two_mul_lt h₂]
  let e := (Equiv.prodProdProdComm (Fin n₁ × Fin n₂) α (Fin n₁ × Fin n₂) β).trans
    ((Equiv.prodProdProdComm (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂)).prodCongr
      (Equiv.refl (α × β)))
  have hcard : (blockCyclicBandSupport2D n₁ n₂ b₁ b₂ α β).card =
      ((S₁ ×ˢ S₂) ×ˢ (Finset.univ : Finset (α × β))).card :=
    Finset.card_equiv e fun p ↦ by
      rcases p with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; simp [e, S₁, S₂, Equiv.prodProdProdComm]
  rw [hcard, Finset.card_product, Finset.card_product, hS₁, hS₂,
    Finset.card_univ, Fintype.card_prod]
  ring

end BlockCyclicBanded2D

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and bandwidth-addition sharpness witness for 1D cyclic banded matrices over `ℤ`
on `Fin 4`. -/
theorem exists_isCyclicBanded_witness_fin4 :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℤ,
      IsCyclicBanded 1 A ∧ ¬ IsCyclicBanded 0 A ∧ ¬ IsCyclicBanded 1 (A * A) ∧
      IsCyclicBanded 2 B ∧ ¬ IsCyclicBanded 1 B := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if cyclicDist i j ≤ 1 then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if cyclicDist i j = 2 then 1 else 0
  refine ⟨A, B, fun i j hij ↦ by simp [A, show ¬ cyclicDist i j ≤ 1 by omega],
    fun h ↦ absurd (h 0 1 (by decide)) (by decide),
    fun h ↦ absurd (h 0 2 (by decide)) (by decide),
    fun i j hij ↦ by simp [B, show cyclicDist i j ≠ 2 by omega],
    fun h ↦ absurd (h 0 2 (by decide)) (by decide)⟩

/-- Non-vacuity and separation witnesses for 1D block cyclic banded and block circulant matrices
over `ℤ` on `Fin 4 × Fin 2`. -/
theorem exists_isBlockCyclicBanded_witness_fin4 :
    ∃ A B C : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℤ,
      (IsBlockCyclicBanded 1 A ∧ IsBlockCirculant A ∧ ¬ IsBlockCyclicBanded 0 A) ∧
      (IsBlockCyclicBanded 0 B ∧ ¬ IsBlockCirculant B) ∧
      (IsBlockCirculant C ∧ ¬ IsBlockCyclicBanded 1 C) := by
  let A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℤ :=
    Matrix.of fun p q ↦ if cyclicDist p.1 q.1 ≤ 1 then 1 else 0
  let B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℤ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then 1 else 0
  let C : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℤ :=
    Matrix.of fun p q ↦ if cyclicDist p.1 q.1 = 2 then 1 else 0
  refine ⟨A, B, C,
    ⟨fun i j _ _ hij ↦ by simp [A, show ¬ cyclicDist i j ≤ 1 by omega],
     fun _ _ _ _ _ ↦ by simp [A], fun h ↦ absurd (h 0 1 0 0 (by decide)) (by decide)⟩,
    ⟨fun i j _ _ hij ↦ by
       have hne : i ≠ j := fun h ↦ by subst h; simp at hij
       simp [B, show ¬ (i = 0 ∧ j = 0) from fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)],
     fun h ↦ absurd (h 0 0 1 0 0) (by decide)⟩,
    ⟨fun _ _ _ _ _ ↦ by simp [C], fun h ↦ absurd (h 0 2 0 0 (by decide)) (by decide)⟩⟩

/-- Non-vacuity and separation witnesses for 2D block cyclic banded and 2D block circulant
matrices over `ℤ` on `(Fin 4 × Fin 4) × Fin 2`. -/
theorem exists_isBlockCyclicBanded2D_witness_fin4 :
    ∃ A B : Matrix ((Fin 4 × Fin 4) × Fin 2) ((Fin 4 × Fin 4) × Fin 2) ℤ,
      (IsBlockCyclicBanded2D 1 1 A ∧ IsBlockCirculant2D A ∧
        ¬ IsBlockCyclicBanded2D 0 1 A ∧ ¬ IsBlockCyclicBanded2D 1 0 A) ∧
      (IsBlockCyclicBanded2D 2 0 B ∧ ¬ IsBlockCyclicBanded2D 1 1 B) := by
  let A : Matrix ((Fin 4 × Fin 4) × Fin 2) ((Fin 4 × Fin 4) × Fin 2) ℤ :=
    Matrix.of fun p q ↦
      if cyclicDist p.1.1 q.1.1 ≤ 1 ∧ cyclicDist p.1.2 q.1.2 ≤ 1 then 1 else 0
  let B : Matrix ((Fin 4 × Fin 4) × Fin 2) ((Fin 4 × Fin 4) × Fin 2) ℤ :=
    Matrix.of fun p q ↦ if cyclicDist p.1.1 q.1.1 = 2 ∧ p.1.2 = q.1.2 then 1 else 0
  refine ⟨A, B,
    ⟨fun i j _ _ hij ↦ by
       simp [A, show ¬ (cyclicDist i.1 j.1 ≤ 1 ∧ cyclicDist i.2 j.2 ≤ 1) by omega],
     fun _ _ _ _ _ _ ↦ by simp [A],
     fun h ↦ absurd (h (0, 0) (1, 0) 0 0 (Or.inl (by decide))) (by decide),
     fun h ↦ absurd (h (0, 0) (0, 1) 0 0 (Or.inr (by decide))) (by decide)⟩,
    ⟨fun i j _ _ hij ↦ by
       rcases hij with h1 | h2
       · simp [B, show cyclicDist i.1 j.1 ≠ 2 by omega]
       · have hne : i.2 ≠ j.2 := fun h ↦ by rw [h, cyclicDist_self] at h2; omega
         simp [B, hne],
     fun h ↦ absurd (h (0, 0) (2, 0) 0 0 (Or.inl (by decide))) (by decide)⟩⟩

end Witnesses

end Matrix
