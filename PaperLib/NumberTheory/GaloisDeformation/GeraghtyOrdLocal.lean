module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DualNumber.Matrix
/-!
# Inertial-Ordinary Local Galois Deformations and Geraghty's Dimension Formula
Formalizes dominant weights, Borel exact sequences, square-zero ordinary cocycles, flag uniqueness,
and Geraghty's dimension $n^2 + d_K n(n - 1)/2$ (Geraghty 2019, Sec. 3, Thorne 2012, Sec. 4.2).
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.GeraghtyOrdLocal
universe u
/-- Dominant algebraic weight predicate $w_0 \ge w_1 \ge \dots \ge w_{n-1}$ (`Antitone w`). -/
def IsDominantWeight {n : ℕ} (w : Fin n → ℤ) : Prop := Antitone w
/-- Constant integer weight tuple `(c, ..., c)` on `Fin n`. -/
def constWeight (n : ℕ) (c : ℤ) : Fin n → ℤ := fun _ ↦ c
/-- Evaluating `constWeight n c` at any index yields `c`. -/
@[scoped simp] theorem constWeight_apply (n : ℕ) (c : ℤ) (i : Fin n) : constWeight n c i = c := rfl
/-- Constant weights and sums of dominant weights are dominant. -/
theorem isDominantWeight_const_and_add (n : ℕ) (c : ℤ) {w₁ w₂ : Fin n → ℤ}
    (hw₁ : IsDominantWeight w₁) (hw₂ : IsDominantWeight w₂) :
    IsDominantWeight (constWeight n c) ∧ IsDominantWeight (w₁ + w₂) :=
  ⟨antitone_const, hw₁.add hw₂⟩
/-- Integral Weyl shift $\rho_{\mathrm{Weyl}}(i) = n - 1 - i$ on `Fin n`. -/
def weylShift (n : ℕ) : Fin n → ℤ := fun i ↦ (n : ℤ) - 1 - (i : ℤ)
/-- Coordinate evaluation of `weylShift`. -/
@[scoped simp]
theorem weylShift_apply (n : ℕ) (i : Fin n) : weylShift n i = (n : ℤ) - 1 - (i : ℤ) := rfl
/-- Strict decrease and pairwise difference identity of `weylShift`. -/
theorem strictAnti_and_sub_weylShift (n : ℕ) : StrictAnti (weylShift n) ∧
      ∀ i j : Fin n, weylShift n i - weylShift n j = (j : ℤ) - (i : ℤ) := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [weylShift_apply]
    omega
  · simp only [weylShift_apply]
    ring
/-- Shifted Hodge–Tate weight tuple $\mu_i = w_i + (n - 1 - i)$ attached to `w : Fin n → ℤ`. -/
def shiftedWeight {n : ℕ} (w : Fin n → ℤ) : Fin n → ℤ := fun i ↦ w i + weylShift n i
/-- Coordinate evaluation of `shiftedWeight`. -/
@[scoped simp] theorem shiftedWeight_apply {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    shiftedWeight w i = w i + ((n : ℤ) - 1 - (i : ℤ)) := rfl
/-- Inverse shift recovering `w_i = μ_i - (n - 1 - i)` from `μ : Fin n → ℤ`. -/
def unshiftedWeight {n : ℕ} (μ : Fin n → ℤ) : Fin n → ℤ := fun i ↦ μ i - weylShift n i
/-- Left-inverse law `unshiftedWeight (shiftedWeight w) = w`. -/
@[scoped simp] theorem unshiftedWeight_shiftedWeight {n : ℕ} (w : Fin n → ℤ) :
    unshiftedWeight (shiftedWeight w) = w := by
  funext i
  simp only [unshiftedWeight, shiftedWeight, add_sub_cancel_right]
/-- Right-inverse law `shiftedWeight (unshiftedWeight μ) = μ`. -/
@[scoped simp] theorem shiftedWeight_unshiftedWeight {n : ℕ} (μ : Fin n → ℤ) :
    shiftedWeight (unshiftedWeight μ) = μ := by
  funext i
  simp only [shiftedWeight, unshiftedWeight, sub_add_cancel]
/-- Regular decreasing Hodge–Tate predicate $\mu_0 > \mu_1 > \dots > \mu_{n-1}$. -/
def IsRegularHodge {n : ℕ} (μ : Fin n → ℤ) : Prop := StrictAnti μ
/-- The Weyl shift `weylShift n` is a regular decreasing Hodge–Tate tuple. -/
theorem isRegularHodge_weylShift (n : ℕ) : IsRegularHodge (weylShift n) :=
  (strictAnti_and_sub_weylShift n).1
private theorem antitone_of_step_fin {n : ℕ} {w : Fin n → ℤ}
    (hstep : ∀ k : ℕ, ∀ hk : k + 1 < n, w ⟨k + 1, hk⟩ ≤ w ⟨k, Nat.lt_of_succ_lt hk⟩) :
    Antitone w := by
  intro i j hij
  have hle : i.val ≤ j.val := hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing j with
  | zero =>
      rw [show i = j from Fin.ext (by omega)]
  | succ d ih =>
      let m : Fin n := ⟨i.val + d, by omega⟩
      have hm_le : i ≤ m := Nat.le_add_right i.val d
      have hsucc_lt : m.val + 1 < n := by
        dsimp only [m]
        omega
      have hj_eq : j = ⟨m.val + 1, hsucc_lt⟩ := by
        apply Fin.ext
        dsimp only [m]
        omega
      rw [hj_eq]
      exact le_trans (hstep m.val hsucc_lt) (ih hm_le hm_le rfl)
/-- **Weyl shift dominance equivalence**: `IsRegularHodge ↔ IsDominantWeight w`. -/
theorem isRegularHodge_shiftedWeight_iff {n : ℕ} {w : Fin n → ℤ} :
    IsRegularHodge (shiftedWeight w) ↔ IsDominantWeight w := by
  refine ⟨fun hreg ↦ antitone_of_step_fin fun k hk ↦ ?_, fun hdom i j hij ↦ ?_⟩
  · let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let b : Fin n := ⟨k + 1, hk⟩
    have hab : a < b := Nat.lt_succ_self k
    have hlt := hreg hab
    simp only [shiftedWeight_apply, a, b] at hlt
    omega
  · have hw_le : w j ≤ w i := hdom (le_of_lt hij)
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [shiftedWeight_apply]
    omega
/-- Injectivity and gap lower bound $\mu_i - \mu_j \ge j - i$ ($i < j$) on dominant weights. -/
theorem injective_and_gap_shiftedWeight {n : ℕ} {w : Fin n → ℤ} (hw : IsDominantWeight w) :
    Function.Injective (shiftedWeight w) ∧
      ∀ ⦃i j : Fin n⦄, i < j → (j : ℤ) - (i : ℤ) ≤ shiftedWeight w i - shiftedWeight w j := by
  refine ⟨(isRegularHodge_shiftedWeight_iff.mpr hw).injective, fun i j hij ↦ ?_⟩
  have hw_le : w j ≤ w i := hw (le_of_lt hij)
  simp only [shiftedWeight_apply]
  omega
/-- Pointwise dominance order preservation under `shiftedWeight`. -/
theorem shiftedWeight_le_iff {n : ℕ} {w₁ w₂ : Fin n → ℤ} :
    (∀ i : Fin n, shiftedWeight w₁ i ≤ shiftedWeight w₂ i) ↔ ∀ i : Fin n, w₁ i ≤ w₂ i := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [shiftedWeight_apply] at hi
    omega
  · have hi := h i
    simp only [shiftedWeight_apply]
    omega
/-- Finset of positive Borel root pairs $\Phi^+ = \{(i, j) \in \mathrm{Fin}\,n^2 \mid i < j\}$. -/
def posRootSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
/-- Finset of non-strict Borel pairs $\{(i, j) \in \mathrm{Fin}\,n^2 \mid i \le j\}$. -/
def borelPairSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
/-- Finset of opposite negative root pairs $\Phi^- = \{ \in \mathrm{Fin}\,n^2 \mid j < i\}$. -/
def oppRootSet (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
/-- Membership in `posRootSet n` unfolds to `p.1 < p.2`. -/
@[scoped simp]
theorem mem_posRootSet_iff {n : ℕ} {p : Fin n × Fin n} : p ∈ posRootSet n ↔ p.1 < p.2 := by
  simp only [posRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
/-- Coordinate swap bijects positive roots onto opposite negative roots: $|\Phi^+| = |\Phi^-|$. -/
theorem card_posRootSet_eq_opp (n : ℕ) : (posRootSet n).card = (oppRootSet n).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
  · simp only [posRootSet, oppRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · simp only [oppRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [posRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
private theorem card_borelPairSet_eq_pos_add (n : ℕ) :
    (borelPairSet n).card = (posRootSet n).card + n := by
  let diagSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hdisj : Disjoint (posRootSet n) diagSet := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_posRootSet_iff] at hp₁
    simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
    exact ne_of_lt hp₁ hp₂
  have hunion : posRootSet n ∪ diagSet = borelPairSet n := by
    ext p
    simp only [Finset.mem_union, mem_posRootSet_iff, borelPairSet, diagSet, Finset.mem_filter,
      Finset.mem_univ, true_and, le_iff_lt_or_eq]
  have hdiag_card : diagSet.card = n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_univ p.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), ?_, rfl⟩)
    · simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
/-- Root-space partition $2 |\Phi^+| + n = n^2$ and parity of $n$ and $n$ for $n \ge 1$. -/
theorem root_partition_and_even (n : ℕ) (hn : 1 ≤ n) :
    2 * (posRootSet n).card + n = n ^ 2 ∧ Even (n * (n - 1)) ∧ Even (n * (n + 1)) := by
  have hdisj : Disjoint (borelPairSet n) (oppRootSet n) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [borelPairSet, oppRootSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact not_lt_of_ge hp₁ hp₂
  have hunion : borelPairSet n ∪ oppRootSet n = Finset.univ := by
    ext p
    simp only [Finset.mem_union, borelPairSet, oppRootSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact le_or_gt p.1 p.2
  have htot : (borelPairSet n).card + (oppRootSet n).card = n ^ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hbor := card_borelPairSet_eq_pos_add n
  have hopp := card_posRootSet_eq_opp n
  have hpart : 2 * (posRootSet n).card + n = n ^ 2 := by omega
  have hmul_pred : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  have hmul_succ : n ^ 2 + n = n * (n + 1) := by ring
  exact ⟨hpart, ⟨(posRootSet n).card, by omega⟩, ⟨(borelPairSet n).card, by omega⟩⟩
/-- Exact cardinality of the positive Borel roots: $|\Phi^+| = n(n - 1)/2$ for $n \ge 1$. -/
theorem card_posRootSet (n : ℕ) (hn : 1 ≤ n) : (posRootSet n).card = n * (n - 1) / 2 := by
  have hpart := (root_partition_and_even n hn).1
  have hmul : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  omega
/-- Exact cardinalities of `oppRootSet n` ($n \ge 1$) and `borelPairSet n`. -/
theorem card_opp_and_borel_pairs (n : ℕ) (hn : 1 ≤ n) :
    (oppRootSet n).card = n * (n - 1) / 2 ∧ (borelPairSet n).card = n * (n + 1) / 2 := by
  have hpos := card_posRootSet n hn
  have hopp := card_posRootSet_eq_opp n
  have hbor := card_borelPairSet_eq_pos_add n
  have hpart := (root_partition_and_even n hn).1
  have hmul : n ^ 2 + n = n * (n + 1) := by ring
  exact ⟨by omega, by omega⟩
/-- Exact cardinality of `borelPairSet n` for arbitrary $n \in \mathbb{N}$. -/
theorem card_borelPairSet (n : ℕ) : (borelPairSet n).card = n * (n + 1) / 2 := by
  cases n with
  | zero => decide
  | succ m => exact (card_opp_and_borel_pairs (m + 1) (Nat.succ_pos m)).2
/-- Strict-decrease inversion finset $\{(i, j) \mid i < j \text{ and } \mu_j < \mu_i\}$. -/
def weightInvSet {n : ℕ} (μ : Fin n → ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ μ p.2 < μ p.1)
/-- For $n \ge 1$ and dominant `w`, `weightInvSet (shiftedWeight w) = posRootSet n`. -/
theorem weightInvSet_of_dominant {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw : IsDominantWeight w) :
    weightInvSet (shiftedWeight w) = posRootSet n ∧
      (weightInvSet (shiftedWeight w)).card = n * (n - 1) / 2 := by
  have hreg : IsRegularHodge (shiftedWeight w) := isRegularHodge_shiftedWeight_iff.mpr hw
  have heq : weightInvSet (shiftedWeight w) = posRootSet n := by
    ext p
    simp only [weightInvSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootSet_iff,
      and_iff_left_iff_imp]
    exact fun hp ↦ hreg hp
  exact ⟨heq, heq.symm ▸ card_posRootSet n hn⟩
/-- Upper-triangular matrix predicate: $M_{i,j} = 0$ whenever $j < i$. -/
def IsUpperTri {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0
/-- Equivalence between `IsUpperTri M` and `M.BlockTriangular id`. -/
theorem isUpperTri_iff_blockTriangular {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} : IsUpperTri M ↔ M.BlockTriangular id :=
  ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩
/-- Strictly upper-triangular matrix predicate: $N_{i,j} = 0$ whenever $j \le i$. -/
def IsStrictUpper {n : ℕ} {R : Type*} [Zero R] (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → N i j = 0
/-- Upper-unitriangular matrix predicate: upper-triangular with unit diagonal entries. -/
def IsUnitri {n : ℕ} {R : Type*} [Zero R] [One R] (U : Matrix (Fin n) (Fin n) R) : Prop :=
  IsUpperTri U ∧ ∀ i : Fin n, U i i = 1
/-- The identity matrix $I_n$ is upper-triangular. -/
theorem isUpperTri_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    IsUpperTri (1 : Matrix (Fin n) (Fin n) R) :=
  isUpperTri_iff_blockTriangular.mpr Matrix.blockTriangular_one
/-- Every elementary matrix `Matrix.single i j c` with $i < j$ is strictly upper-triangular. -/
theorem isStrictUpper_single {n : ℕ} {R : Type*} [Zero R] {i j : Fin n} (hij : i < j) (c : R) :
    IsStrictUpper (Matrix.single i j c) := by
  intro r s hrs
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact not_lt_of_ge hrs hij
/-- Adding a strictly upper-triangular matrix to $I_n$ yields an upper-unitriangular matrix. -/
theorem isUnitri_one_add {n : ℕ} {R : Type*} [AddGroupWithOne R]
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictUpper N) : IsUnitri (1 + N) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), hN i j (le_of_lt hij), add_zero]
  · rw [Matrix.add_apply, Matrix.one_apply_eq, hN i i le_rfl, add_zero]
/-- Multiplicative closure and diagonal product $(A B)_{i,i} = A_{i,i} B_{i,i}$ on
  $\mathfrak{b}_n$.
-/
theorem isUpperTri_mul_and_diag {n : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (A * B) ∧ ∀ i : Fin n, (A * B) i i = A i i * B i i := by
  refine ⟨isUpperTri_iff_blockTriangular.mpr
    ((isUpperTri_iff_blockTriangular.mp hA).mul (isUpperTri_iff_blockTriangular.mp hB)), fun i
      ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA i k hlt, zero_mul]
    · rw [hB k i hgt, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Two-sided ideal closure of $\mathfrak{u}_n$ in $\mathfrak{b}_n$ and commutator closure. -/
theorem isStrictUpper_ideal_and_comm {n : ℕ} {R : Type*} [CommRing R]
    {A B N : Matrix (Fin n) (Fin n) R} (hA : IsUpperTri A) (hB : IsUpperTri B)
    (hN : IsStrictUpper N) :
    IsStrictUpper (N * A) ∧ IsStrictUpper (A * N) ∧ IsStrictUpper (A * B - B * A) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : k ≤ i
    · rw [hN i k hik, zero_mul]
    · rw [hA k j (lt_of_le_of_lt hij (lt_of_not_ge hik)), mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hA i k hki, zero_mul]
    · rw [hN k j (le_trans hij (le_of_not_gt hki)), mul_zero]
  · rcases lt_or_eq_of_le hij with hlt | rfl
    · rw [Matrix.sub_apply, (isUpperTri_mul_and_diag hA hB).1 i j hlt,
        (isUpperTri_mul_and_diag hB hA).1 i j hlt, sub_zero]
    · rw [Matrix.sub_apply, (isUpperTri_mul_and_diag hA hB).2 j,
        (isUpperTri_mul_and_diag hB hA).2 j, mul_comm, sub_self]
/-- **Nilpotency of $\mathfrak{u}_n$**: every strictly upper-triangular $N$ satisfies $N^n = 0$. -/
theorem pow_eq_zero_of_isStrictUpper {n : ℕ} {R : Type*} [Semiring R]
    {N : Matrix (Fin n) (Fin n) R} (hN : IsStrictUpper N) : N ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i j hji
        rw [pow_zero, Matrix.one_apply_ne]
        rintro rfl
        omega
    | succ k ih =>
        intro i j hji
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases him : i.val + k ≤ m.val
        · rw [hN m j (by omega), mul_zero]
        · rw [ih i m (by omega), zero_mul]
  ext i j
  exact hstep n i j (by omega)
/-- Upper-triangular Borel $R$-submodule $\mathfrak{b}_n(R) \le M_n(R)$. -/
def borelSubmod (n : ℕ) (R : Type*) [CommRing R] : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | IsUpperTri M}
  add_mem' hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j hij := by rw [Matrix.smul_apply, hA i j hij, smul_zero]
/-- Strictly upper-triangular unipotent Lie $R$-submodule $\mathfrak{u}_n(R) \le M_n(R)$. -/
def unipotentSubmod (n : ℕ) (R : Type*) [CommRing R] : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {N | IsStrictUpper N}
  add_mem' hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j hij := by rw [Matrix.smul_apply, hA i j hij, smul_zero]
/-- Upper-triangular Borel $R$-subalgebra of $M_n(R)$. -/
def borelSubalg (n : ℕ) (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin n) (Fin n) R) :=
  Matrix.blockTriangularSubalgebra R R (id : Fin n → Fin n)
/-- Membership in `borelSubmod n R` unfolds to `IsUpperTri`. -/
@[scoped simp]
theorem mem_borelSubmod_iff {n : ℕ} {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R} :
    M ∈ borelSubmod n R ↔ IsUpperTri M := Iff.rfl
/-- Inclusion $\mathfrak{u}_n(R) \le \mathfrak{b}_n(R)$ and subalgebra membership equivalence. -/
theorem unipotent_le_borel_and_subalg {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} :
    unipotentSubmod n R ≤ borelSubmod n R ∧ (M ∈ borelSubalg n R ↔ IsUpperTri M) := by
  refine ⟨fun _ hN i j hij ↦ hN i j (le_of_lt hij), ?_⟩
  rw [borelSubalg, Matrix.mem_blockTriangularSubalgebra, ← isUpperTri_iff_blockTriangular]
/-- If $A \in \mathfrak{b}_n(R)$ and $A B = I_n$, then $A_{i,i} \in R^\times$ and $B \in
\mathfrak{b}_n(R)$. -/
theorem isUnit_diag_and_inv_upper {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperTri A) (hAB : A * B = 1) :
    (∀ i : Fin n, IsUnit (A i i)) ∧ IsUpperTri B := by
  have hdet_unit : IsUnit A.det :=
    IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
  rw [Matrix.det_of_isUpperTriangular (isUpperTri_iff_blockTriangular.mp hA),
    IsUnit.prod_univ_iff] at hdet_unit
  refine ⟨hdet_unit, ?_⟩
  have hdesc : ∀ m : ℕ, ∀ i j : Fin n, n - 1 - i.val = m → j < i → B i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro i j hm hji
        have hi_lt := i.isLt
        have hsum : (A * B) i j = A i i * B i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · intro k _ hki
            have hk_lt := k.isLt
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [hA i k hlt, zero_mul]
            · have hgt_val : i.val < k.val := hgt
              rw [ih (n - 1 - k.val) (by omega) k j rfl (lt_trans hji hgt), mul_zero]
          · exact fun hi ↦ absurd (Finset.mem_univ i) hi
        have hzero : (A * B) i j = 0 := by rw [hAB, Matrix.one_apply_ne (ne_of_gt hji)]
        exact (hdet_unit i).mul_right_eq_zero.mp (hsum ▸ hzero)
  exact fun i j hji ↦ hdesc (n - 1 - i.val) i j rfl hji
/-- Upper-triangular Borel subgroup $B_n(R) \le \mathrm{GL}_n(R)$. -/
def borelSubgrp (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsUpperTri (g : Matrix (Fin n) (Fin n) R)}
  mul_mem' ha hb := (isUpperTri_mul_and_diag ha hb).1
  one_mem' := isUpperTri_one n R
  inv_mem' {g} hg := (isUnit_diag_and_inv_upper hg (Units.mul_inv g)).2
/-- Membership in `borelSubgrp n R` unfolds to `IsUpperTri`. -/
@[scoped simp] theorem mem_borelSubgrp_iff {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ borelSubgrp n R ↔ IsUpperTri (g : Matrix (Fin n) (Fin n) R) := Iff.rfl
/-- Upper-unitriangular unipotent radical subgroup $U_n(R) \le \mathrm{GL}_n(R)$. -/
def unipotentSubgrp (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {u | IsUnitri (u : Matrix (Fin n) (Fin n) R)}
  mul_mem' ha hb := ⟨(isUpperTri_mul_and_diag ha.1 hb.1).1, fun i ↦ by
    change ((_ : Matrix (Fin n) (Fin n) R) * (_ : Matrix (Fin n) (Fin n) R)) i i = 1
    rw [(isUpperTri_mul_and_diag ha.1 hb.1).2 i, ha.2 i, hb.2 i, mul_one]⟩
  one_mem' := ⟨isUpperTri_one n R, fun i ↦ Matrix.one_apply_eq i⟩
  inv_mem' {u} hu := by
    have hinv_tri := (isUnit_diag_and_inv_upper hu.1 (Units.mul_inv u)).2
    refine ⟨hinv_tri, fun i ↦ ?_⟩
    have hdiag := (isUpperTri_mul_and_diag hu.1 hinv_tri).2 i
    rw [Units.mul_inv u, Matrix.one_apply_eq, hu.2 i, one_mul] at hdiag
    exact hdiag.symm
/-- Membership in `unipotentSubgrp n R` unfolds to `IsUnitri`. -/
@[scoped simp] theorem mem_unipotentSubgrp_iff {n : ℕ} {R : Type*} [CommRing R]
    {u : Matrix.GeneralLinearGroup (Fin n) R} :
    u ∈ unipotentSubgrp n R ↔ IsUnitri (u : Matrix (Fin n) (Fin n) R) := Iff.rfl
/-- $U_n(R)$ is a subgroup of $B_n(R)$. -/
theorem unipotentSubgrp_le_borel (n : ℕ) (R : Type*) [CommRing R] :
    unipotentSubgrp n R ≤ borelSubgrp n R := fun _ hu ↦ hu.1
/-- Truncated geometric-series unit embedding an upper-unitriangular $U$ into $\mathrm{GL}_n$. -/
def unitriUnit {n : ℕ} {R : Type*} [CommRing R] {U : Matrix (Fin n) (Fin n) R}
    (hU : IsUnitri U) : Matrix.GeneralLinearGroup (Fin n) R where
  val := U
  inv := ∑ k ∈ Finset.range n, (1 - U) ^ k
  val_inv := by
    have hnil : (1 - U) ^ n = 0 := pow_eq_zero_of_isStrictUpper fun i j hij ↦ by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hlt), hU.1 i j hlt, sub_zero]
      · rw [Matrix.sub_apply, Matrix.one_apply_eq, hU.2 j, sub_self]
    calc U * ∑ k ∈ Finset.range n, (1 - U) ^ k
        = (1 - (1 - U)) * ∑ k ∈ Finset.range n, (1 - U) ^ k := by rw [sub_sub_cancel]
      _ = 1 - (1 - U) ^ n := mul_neg_geom_sum (1 - U) n
      _ = 1 := by rw [hnil, sub_zero]
  inv_val := by
    have hnil : (1 - U) ^ n = 0 := pow_eq_zero_of_isStrictUpper fun i j hij ↦ by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hlt), hU.1 i j hlt, sub_zero]
      · rw [Matrix.sub_apply, Matrix.one_apply_eq, hU.2 j, sub_self]
    calc (∑ k ∈ Finset.range n, (1 - U) ^ k) * U
        = (∑ k ∈ Finset.range n, (1 - U) ^ k) * (1 - (1 - U)) := by rw [sub_sub_cancel]
      _ = 1 - (1 - U) ^ n := geom_sum_mul_neg (1 - U) n
      _ = 1 := by rw [hnil, sub_zero]
/-- Every `unitriUnit hU` belongs to `unipotentSubgrp n R`. -/
theorem unitriUnit_mem_unipotent {n : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) R} (hU : IsUnitri U) : unitriUnit hU ∈ unipotentSubgrp n R := hU
/-- Computable $i$-th diagonal character $\delta_i : B_n(R) \to* R^\times$. -/
def diagChar (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) : borelSubgrp n R →* Rˣ where
  toFun b :=
    { val := (b.1 : Matrix (Fin n) (Fin n) R) i i
      inv := ((b⁻¹).1 : Matrix (Fin n) (Fin n) R) i i
      val_inv := by
        have hdiag := (isUpperTri_mul_and_diag b.2 (b⁻¹).2).2 i
        have hmul : (b.1 : Matrix (Fin n) (Fin n) R) * ((b⁻¹).1 : Matrix (Fin n) (Fin n) R) = 1 :=
          Units.mul_inv b.1
        rw [hmul, Matrix.one_apply_eq] at hdiag
        exact hdiag.symm
      inv_val := by
        have hdiag := (isUpperTri_mul_and_diag (b⁻¹).2 b.2).2 i
        have hmul : ((b⁻¹).1 : Matrix (Fin n) (Fin n) R) * (b.1 : Matrix (Fin n) (Fin n) R) = 1 :=
          Units.inv_mul b.1
        rw [hmul, Matrix.one_apply_eq] at hdiag
        exact hdiag.symm }
  map_one' := Units.ext (Matrix.one_apply_eq i)
  map_mul' a b := Units.ext ((isUpperTri_mul_and_diag a.2 b.2).2 i)
/-- Underlying ring value of `diagChar n R i b`. -/
@[scoped simp]
theorem val_diagChar_apply {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (b : borelSubgrp n R) :
    (diagChar n R i b : R) = (b.1 : Matrix (Fin n) (Fin n) R) i i := rfl
/-- Bundled diagonal torus projection $\delta : B_n(R) \to* (R^\times)^n$. -/
def diagTorusHom (n : ℕ) (R : Type*) [CommRing R] : borelSubgrp n R →* (Fin n → Rˣ) :=
  MonoidHom.pi (diagChar n R)
/-- Diagonal torus section homomorphism $\sigma : (R^\times)^n \to* B_n(R)$. -/
def torusSectionHom (n : ℕ) (R : Type*) [CommRing R] : (Fin n → Rˣ) →* borelSubgrp n R where
  toFun t :=
    ⟨{ val := Matrix.diagonal fun i ↦ (t i).val
       inv := Matrix.diagonal fun i ↦ ((t i)⁻¹).val
       val_inv := by simp [Matrix.diagonal_mul_diagonal]
       inv_val := by simp [Matrix.diagonal_mul_diagonal] },
     isUpperTri_iff_blockTriangular.mpr (Matrix.blockTriangular_diagonal _)⟩
  map_one' := Subtype.ext (Units.ext (by simp [Matrix.diagonal_one]))
  map_mul' _ _ := Subtype.ext (Units.ext (by simp [Matrix.diagonal_mul_diagonal]))
/-- `torusSectionHom` splits `diagTorusHom`. -/
@[scoped simp] theorem diagTorusHom_section {n : ℕ} {R : Type*} [CommRing R] (t : Fin n → Rˣ) :
    diagTorusHom n R (torusSectionHom n R t) = t := by
  funext i
  exact Units.ext (by simp [diagTorusHom, torusSectionHom])
/-- Kernel characterization: $b \in \ker(\delta)$ if and only if $b \in U_n(R)$. -/
theorem mem_ker_diagTorusHom_iff {n : ℕ} {R : Type*} [CommRing R] (b : borelSubgrp n R) :
    b ∈ (diagTorusHom n R).ker ↔ b.1 ∈ unipotentSubgrp n R := by
  rw [MonoidHom.mem_ker, mem_unipotentSubgrp_iff]
  exact ⟨fun hb ↦ ⟨b.2, fun i ↦ congr_arg Units.val (congr_fun hb i)⟩,
    fun hb ↦ funext fun i ↦ Units.ext (hb.2 i)⟩
/-- **Split exactness of $1 \to U_n \to B_n \to^n \to 1$** and normality of $U_n$. -/
theorem borel_unipotent_torus_exact (n : ℕ) (R : Type*) [CommRing R] :
    MonoidHom.range ((unipotentSubgrp n R).subgroupOf (borelSubgrp n R)).subtype =
        (diagTorusHom n R).ker ∧ Function.Surjective (diagTorusHom n R) ∧
      ∀ b ∈ borelSubgrp n R, ∀ u ∈ unipotentSubgrp n R, b * u * b⁻¹ ∈ unipotentSubgrp n R := by
  refine ⟨?_, Function.RightInverse.surjective diagTorusHom_section, fun b hb u hu ↦ ?_⟩
  · ext b
    rw [MonoidHom.mem_range, mem_ker_diagTorusHom_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  · let b' : borelSubgrp n R := ⟨b, hb⟩
    let u' : borelSubgrp n R := ⟨u, unipotentSubgrp_le_borel n R hu⟩
    have hker : u' ∈ (diagTorusHom n R).ker := (mem_ker_diagTorusHom_iff u').mpr hu
    refine (mem_ker_diagTorusHom_iff (b' * u' * (b')⁻¹)).mp ?_
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp hker, mul_one, map_inv,
      mul_inv_cancel]
/-- Coordinate $R$-linear isomorphism on $\mathfrak{b}_n(R)$. -/
def borelCoordEquiv (n : ℕ) (R : Type*) [CommRing R] :
    borelSubmod n R ≃ₗ[R] ({p : Fin n × Fin n // p.1 ≤ p.2} → R) where
  toFun M p := M.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if hij : i ≤ j then f ⟨(i, j), hij⟩ else 0,
    fun i j hji ↦ by simp [Matrix.of_apply, not_le_of_gt hji]⟩
  left_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (M.2 i j (lt_of_not_ge hij)).symm
  right_inv f := funext fun p ↦ by simp [Matrix.of_apply, p.2]
/-- Coordinate $R$-linear isomorphism on $\mathfrak{u}_n(R)$. -/
def unipotentCoordEquiv (n : ℕ) (R : Type*) [CommRing R] :
    unipotentSubmod n R ≃ₗ[R] ({p : Fin n × Fin n // p.1 < p.2} → R) where
  toFun N p := N.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if hij : i < j then f ⟨(i, j), hij⟩ else 0,
    fun i j hji ↦ by simp [Matrix.of_apply, not_lt_of_ge hji]⟩
  left_inv N := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (N.2 i j (le_of_not_gt hij)).symm
  right_inv f := funext fun p ↦ by simp [Matrix.of_apply, p.2]
/-- Coordinate $R$-linear isomorphism on the flag quotient $\mathfrak{gl}_n(R) /
  \mathfrak{b}_n(R)$.
-/
def borelQuotEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix (Fin n) (Fin n) R ⧸ borelSubmod n R) ≃ₗ[R] ({p : Fin n × Fin n // p.2 < p.1} → R) where
  toLinearMap := (borelSubmod n R).liftQ
    { toFun := fun (M : Matrix (Fin n) (Fin n) R) (p : {p : Fin n × Fin n // p.2 < p.1}) ↦
        M p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun M hM ↦ funext fun p ↦ hM p.1.1 p.1.2 p.2)
  invFun f := Submodule.Quotient.mk
    (Matrix.of fun i j ↦ if hji : j < i then f ⟨(i, j), hji⟩ else 0)
  left_inv q := Submodule.Quotient.induction_on (borelSubmod n R) q fun M ↦
    (Submodule.Quotient.eq (borelSubmod n R)).mpr fun i j hji ↦ by
      change (if h : j < i then M i j else 0) - M i j = 0
      simp only [hji, ↓reduceDIte, sub_self]
  right_inv f := funext fun ⟨⟨i, j⟩, hji⟩ ↦ by
    change (if h : j < i then f ⟨(i, j), h⟩ else 0) = f ⟨(i, j), hji⟩
    simp only [hji, ↓reduceDIte]
/-- Coordinate evaluations of `borelCoordEquiv`, `unipotentCoordEquiv`, and `borelQuotEquiv`. -/
theorem coordEquiv_apply_eq {n : ℕ} {R : Type*} [CommRing R]
    (M : borelSubmod n R) (p : {p : Fin n × Fin n // p.1 ≤ p.2})
    (N : unipotentSubmod n R) (q : {p : Fin n × Fin n // p.1 < p.2})
    (A : Matrix (Fin n) (Fin n) R) (r : {p : Fin n × Fin n // p.2 < p.1}) :
    borelCoordEquiv n R M p = M.1 p.1.1 p.1.2 ∧ unipotentCoordEquiv n R N q = N.1 q.1.1 q.1.2 ∧
      borelQuotEquiv n R (Submodule.Quotient.mk A) r = A r.1.1 r.1.2 := ⟨rfl, rfl, rfl⟩
/-- Free $R$-module rank of $\mathfrak{b}_n$: $\mathrm{rank}_R \mathfrak{b}_n = n/2$. -/
theorem rank_borelSubmod (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.rank R (borelSubmod n R) = (n * (n + 1) / 2 : ℕ) := by
  rw [(borelCoordEquiv n R).rank_eq, rank_fun']
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = (borelPairSet n).card := by
    simp only [borelPairSet, Fintype.card_subtype]
  rw [hcard, card_borelPairSet n]
/-- Free $R$-module rank of $\mathfrak{u}_n(R)$ for $n \ge 1$: $n(n - 1)/2$. -/
theorem rank_unipotentSubmod (n : ℕ) (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.rank R (unipotentSubmod n R) = (n * (n - 1) / 2 : ℕ) := by
  rw [(unipotentCoordEquiv n R).rank_eq, rank_fun']
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = (posRootSet n).card := by
    simp only [posRootSet, Fintype.card_subtype]
  rw [hcard, card_posRootSet n hn]
/-- Free $R$-module rank of $\mathfrak{gl}_n / \mathfrak{b}_n$ for $n \ge 1$: $n/2$. -/
theorem rank_borelQuot (n : ℕ) (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    Module.rank R (Matrix (Fin n) (Fin n) R ⧸ borelSubmod n R) = (n * (n - 1) / 2 : ℕ) := by
  rw [(borelQuotEquiv n R).rank_eq, rank_fun']
  have hcard : Fintype.card {p : Fin n × Fin n // p.2 < p.1} = (oppRootSet n).card := by
    simp only [oppRootSet, Fintype.card_subtype]
  rw [hcard, (card_opp_and_borel_pairs n hn).1]
private theorem map_inl_mul_inr {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    A.map (TrivSqZeroExt.inl : R → DualNumber R) * B.map TrivSqZeroExt.inr =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j
  · simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp only [Matrix.mul_apply, Matrix.map_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
private theorem map_inr_mul_inl {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    A.map (TrivSqZeroExt.inr : R → DualNumber R) * B.map TrivSqZeroExt.inl =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j
  · simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp only [Matrix.mul_apply, Matrix.map_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- Square-zero matrix unit $I_n + \varepsilon X \in \mathrm{GL}_n(R[\varepsilon])$. -/
def epsUnit {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) (DualNumber R) where
  val := 1 + X.map TrivSqZeroExt.inr
  inv := 1 - X.map TrivSqZeroExt.inr
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.map_inr_mul_map_inr, sub_zero]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.map_inr_mul_map_inr, add_zero]
    abel
/-- At $X = 0$, `epsUnit 0 = 1`. -/
@[scoped simp] theorem epsUnit_zero (n : ℕ) (R : Type*) [CommRing R] :
    epsUnit (0 : Matrix (Fin n) (Fin n) R) = 1 :=
  Units.ext (by simp [epsUnit, Matrix.map_zero _ (TrivSqZeroExt.inr_zero R)])
/-- Addition maps to multiplication under `epsUnit`. -/
@[scoped simp]
theorem epsUnit_add {n : ℕ} {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    epsUnit (X + Y) = epsUnit X * epsUnit Y := by
  apply Units.ext
  change 1 + (X + Y).map TrivSqZeroExt.inr =
    (1 + X.map TrivSqZeroExt.inr) * (1 + Y.map TrivSqZeroExt.inr)
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.map_inr_mul_map_inr, add_zero,
    Matrix.map_add _ (TrivSqZeroExt.inr_add R)]
  abel
/-- Negation maps to inversion and `epsUnit` is injective. -/
theorem epsUnit_neg_and_injective {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    epsUnit (-X) = (epsUnit X)⁻¹ ∧ Function.Injective (epsUnit : Matrix (Fin n) (Fin n) R →
        Matrix.GeneralLinearGroup (Fin n) (DualNumber R)) := by
  refine ⟨Units.ext ?_, fun A B hAB ↦ Matrix.ext fun i j ↦ ?_⟩
  · change 1 + (-X).map TrivSqZeroExt.inr = 1 - X.map TrivSqZeroExt.inr
    rw [Matrix.map_neg _ (TrivSqZeroExt.inr_neg R), sub_eq_add_neg]
  · have hij := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin n) (DualNumber R) ↦
      ((u : Matrix (Fin n) (Fin n) (DualNumber R)) i j).snd) hAB
    simpa [epsUnit, Matrix.one_apply, apply_ite TrivSqZeroExt.snd] using hij
/-- Matrix conjugation $\mathrm{Ad}(u)(M) = u M u^{-1}$ on $\mathfrak{gl}_n(R)$. -/
def adjAct {n : ℕ} {R : Type*} [CommRing R] (u : Matrix.GeneralLinearGroup (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (u : Matrix (Fin n) (Fin n) R) * M * (↑u⁻¹ : Matrix (Fin n) (Fin n) R)
/-- `adjAct 1` acts as the identity on $\mathfrak{gl}_n(R)$. -/
@[scoped simp] theorem adjAct_one {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    adjAct 1 M = M := by simp [adjAct]
/-- Multiplicativity and $R$-linearity of `adjAct`. -/
theorem adjAct_mul_and_linear {n : ℕ} {R : Type*} [CommRing R]
    (u v : Matrix.GeneralLinearGroup (Fin n) R) (c : R) (A B : Matrix (Fin n) (Fin n) R) :
    adjAct (u * v) A = adjAct u (adjAct v A) ∧
      adjAct u (c • A + B) = c • adjAct u A + adjAct u B :=
  ⟨by simp only [adjAct, mul_inv_rev, Units.val_mul, Matrix.mul_assoc],
   by simp only [adjAct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]⟩
private theorem inl_mul_epsUnit {n : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) u * epsUnit X =
      epsUnit (adjAct u X) * Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) u := by
  apply Units.ext
  change (u : Matrix (Fin n) (Fin n) R).map TrivSqZeroExt.inl * (1 + X.map TrivSqZeroExt.inr) =
    (1 + (adjAct u X).map TrivSqZeroExt.inr) * (u : Matrix (Fin n) (Fin n) R).map TrivSqZeroExt.inl
  rw [mul_add, mul_one, add_mul, one_mul, map_inl_mul_inr, map_inr_mul_inl]
  have hcancel : adjAct u X * (u : Matrix (Fin n) (Fin n) R) =
      (u : Matrix (Fin n) (Fin n) R) * X := by
    simp only [adjAct, Matrix.mul_assoc, Units.inv_mul, mul_one]
  rw [hcancel]
/-- Twisted inhomogeneous $1$-cocycle predicate $X(gh) = X(g) + \mathrm{Ad}(\rho_0(g)) X(h)$. -/
def IsGlCocycle {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (X : G → Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ g h : G, X (g * h) = X g + adjAct (ρ₀ g) (X h)
/-- Raw square-zero framed map $g \mapsto (I_n + \varepsilon X(g)) \rho_0(g)$. -/
def framedEpsRaw {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (X : G → Matrix (Fin n) (Fin n) R) (g : G) :
    Matrix.GeneralLinearGroup (Fin n) (DualNumber R) :=
  epsUnit (X g) * Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)
/-- **First-order lift cocycle equivalence**: `framedEpsRaw ρ₀ X` is multiplicative iff cocycle. -/
theorem framedEpsRaw_mul_iff {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R} {X : G → Matrix (Fin n) (Fin n) R} :
    (∀ g h : G, framedEpsRaw ρ₀ X (g * h) = framedEpsRaw ρ₀ X g * framedEpsRaw ρ₀ X h) ↔
      IsGlCocycle ρ₀ X := by
  refine forall₂_congr fun g h ↦ ?_
  dsimp only [framedEpsRaw]
  rw [map_mul, map_mul, mul_assoc (epsUnit (X g)),
    ← mul_assoc (Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)), inl_mul_epsUnit,
    mul_assoc _ (Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)),
    ← mul_assoc (epsUnit (X g)), ← epsUnit_add, mul_left_inj,
    (epsUnit_neg_and_injective (0 : Matrix (Fin n) (Fin n) R)).2.eq_iff]
/-- Bundled square-zero framed lift $\rho_X : G \to* \mathrm{GL}_n(R[\varepsilon])$. -/
def framedEpsLift {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R} {X : G → Matrix (Fin n) (Fin n) R}
    (hX : IsGlCocycle ρ₀ X) : G →* Matrix.GeneralLinearGroup (Fin n) (DualNumber R) where
  toFun := framedEpsRaw ρ₀ X
  map_one' := by
    have h1 := hX 1 1
    rw [mul_one, map_one, adjAct_one] at h1
    dsimp only [framedEpsRaw]
    rw [left_eq_add.mp h1, epsUnit_zero, map_one, map_one, mul_one]
  map_mul' := framedEpsRaw_mul_iff.mpr hX
/-- Conjugating `framedEpsLift hX` by `epsUnit Y` shifts $X$ by $Y - \mathrm{Ad}(\rho_0(g)) Y$. -/
theorem conj_epsUnit_framedEpsLift {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R} {X : G → Matrix (Fin n) (Fin n) R}
    (hX : IsGlCocycle ρ₀ X) (Y : Matrix (Fin n) (Fin n) R) (g : G) :
    framedEpsLift hX g = framedEpsRaw ρ₀ X g ∧ epsUnit Y * framedEpsLift hX g * (epsUnit Y)⁻¹ =
        framedEpsRaw ρ₀ (fun x ↦ X x + (Y - adjAct (ρ₀ x) Y)) g := by
  refine ⟨rfl, ?_⟩
  change epsUnit Y * (epsUnit (X g) *
      Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)) * (epsUnit Y)⁻¹ =
    epsUnit (X g + (Y - adjAct (ρ₀ g) Y)) *
      Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)
  rw [← (epsUnit_neg_and_injective Y).1, mul_assoc (epsUnit Y), mul_assoc (epsUnit (X g)),
    inl_mul_epsUnit, ← mul_assoc (epsUnit (X g)), ← epsUnit_add, ← mul_assoc (epsUnit Y),
    ← epsUnit_add]
  have heq : Y + (X g + adjAct (ρ₀ g) (-Y)) = X g + (Y - adjAct (ρ₀ g) Y) := by
    simp only [adjAct, mul_neg, neg_mul]
    abel
  rw [heq]
/-- For $b \in B_n(R)$, `adjAct b` preserves $\mathfrak{b}_n$, $\mathfrak{u}_n$, and diagonals. -/
theorem borel_adjAct_tri_and_diag {n : ℕ} {R : Type*} [CommRing R]
    {b : Matrix.GeneralLinearGroup (Fin n) R} (hb : b ∈ borelSubgrp n R)
    {M N : Matrix (Fin n) (Fin n) R} (hM : IsUpperTri M) (hN : IsStrictUpper N) :
    IsUpperTri (adjAct b M) ∧ IsStrictUpper (adjAct b N) ∧
      ∀ i : Fin n, adjAct b M i i = M i i := by
  have hbinv : b⁻¹ ∈ borelSubgrp n R := (borelSubgrp n R).inv_mem hb
  refine ⟨(isUpperTri_mul_and_diag (isUpperTri_mul_and_diag hb hM).1 hbinv).1,
    (isStrictUpper_ideal_and_comm hbinv hb (isStrictUpper_ideal_and_comm hb hb hN).2.1).1,
    fun i ↦ ?_⟩
  simp only [adjAct]
  rw [(isUpperTri_mul_and_diag (isUpperTri_mul_and_diag hb hM).1 hbinv).2 i,
    (isUpperTri_mul_and_diag hb hM).2 i]
  have hunit_i :
      (b : Matrix (Fin n) (Fin n) R) i i * (↑b⁻¹ : Matrix (Fin n) (Fin n) R) i i = 1 := by
    rw [← (isUpperTri_mul_and_diag hb hbinv).2 i, Units.mul_inv b, Matrix.one_apply_eq]
  calc (b : Matrix (Fin n) (Fin n) R) i i * M i i * (↑b⁻¹ : Matrix (Fin n) (Fin n) R) i i
      = M i i * ((b : Matrix (Fin n) (Fin n) R) i i *
          (↑b⁻¹ : Matrix (Fin n) (Fin n) R) i i) := by ring
    _ = M i i := by rw [hunit_i, mul_one]
/-- Predicate for inertial-ordinary Borel $1$-cocycles relative to $(\rho_0, I)$. -/
def IsOrdCocycle {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (I : Subgroup G)
    (X : G → Matrix (Fin n) (Fin n) R) : Prop :=
  IsGlCocycle ρ₀ X ∧ (∀ g : G, IsUpperTri (X g)) ∧ ∀ γ ∈ I, IsStrictUpper (X γ)
/-- **Inertial fixed-weight tangent characterization** (Geraghty 2019, Section 3.1). -/
theorem fixed_inertial_diag_iff {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R} (hB : ∀ g : G, ρ₀ g ∈ borelSubgrp n R)
    (I : Subgroup G) {X : G → Matrix (Fin n) (Fin n) R} (hX : IsGlCocycle ρ₀ X)
    (htri : ∀ g : G, IsUpperTri (X g)) : (∀ γ ∈ I, ∀ i : Fin n,
        ((framedEpsLift hX γ : Matrix (Fin n) (Fin n) (DualNumber R)) i i) =
          TrivSqZeroExt.inl ((ρ₀ γ : Matrix (Fin n) (Fin n) R) i i)) ↔
      ∀ γ ∈ I, IsStrictUpper (X γ) := by
  have hlift_tri : ∀ g : G,
      IsUpperTri (epsUnit (X g) : Matrix (Fin n) (Fin n) (DualNumber R)) := fun g i j hji ↦ by
    simp [epsUnit, Matrix.one_apply_ne (ne_of_gt hji), htri g i j hji]
  have hinl_tri : ∀ g : G,
      IsUpperTri ((Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ g)) :
        Matrix (Fin n) (Fin n) (DualNumber R)) := fun g i j hji ↦ by
    change TrivSqZeroExt.inl ((ρ₀ g : Matrix (Fin n) (Fin n) R) i j) = 0
    rw [hB g i j hji, TrivSqZeroExt.inl_zero]
  refine ⟨fun hfix γ hγ i j hij ↦ ?_, fun hstrict γ hγ i ↦ ?_⟩
  · rcases lt_or_eq_of_le hij with hlt | rfl
    · exact htri γ i j hlt
    · have hdiag := hfix γ hγ j
      change (epsUnit (X γ) * Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ γ) :
          Matrix.GeneralLinearGroup (Fin n) (DualNumber R)).val j j =
        TrivSqZeroExt.inl ((ρ₀ γ : Matrix (Fin n) (Fin n) R) j j) at hdiag
      rw [Units.val_mul, (isUpperTri_mul_and_diag (hlift_tri γ) (hinl_tri γ)).2 j] at hdiag
      have hsnd := congr_arg TrivSqZeroExt.snd hdiag
      rw [DualNumber.snd_mul] at hsnd
      simp only [epsUnit, Matrix.add_apply, Matrix.one_apply_eq, Matrix.map_apply,
        Matrix.GeneralLinearGroup.map_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_inl, mul_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.fst_inl] at hsnd
      rw [mul_comm] at hsnd
      have hu := (isUnit_diag_and_inv_upper (hB γ) (Units.mul_inv (ρ₀ γ))).1 j
      exact hu.mul_right_eq_zero.mp hsnd
  · change (epsUnit (X γ) * Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom R R) (ρ₀ γ) :
        Matrix.GeneralLinearGroup (Fin n) (DualNumber R)).val i i =
      TrivSqZeroExt.inl ((ρ₀ γ : Matrix (Fin n) (Fin n) R) i i)
    rw [Units.val_mul, (isUpperTri_mul_and_diag (hlift_tri γ) (hinl_tri γ)).2 i]
    have hzero : X γ i i = 0 := hstrict γ hγ i i le_rfl
    ext
    · simp [epsUnit, hzero]
    · simp [epsUnit, hzero]
/-- Full adjoint $1$-cocycle $R$-submodule $Z^1(G, \mathfrak{gl}_n(R))$. -/
def glCocycleSubmod {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    Submodule R (G → Matrix (Fin n) (Fin n) R) where
  carrier := {X | IsGlCocycle ρ₀ X}
  add_mem' h₁ h₂ g h := by
    simp only [Pi.add_apply, h₁ g h, h₂ g h, adjAct, mul_add, add_mul]
    abel
  zero_mem' _ _ := by simp [adjAct]
  smul_mem' c X hX g h := by
    rw [Pi.smul_apply, hX g h, smul_add]
    simp only [Pi.smul_apply, adjAct, Matrix.mul_smul, Matrix.smul_mul]
/-- Upper-triangular Borel $1$-cocycle $R$-submodule $Z^1(G, \mathfrak{b}_n(R))$. -/
def borelCocycleSubmod {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    Submodule R (G → Matrix (Fin n) (Fin n) R) where
  carrier := {X | IsGlCocycle ρ₀ X ∧ ∀ g : G, IsUpperTri (X g)}
  add_mem' h₁ h₂ := ⟨(glCocycleSubmod ρ₀).add_mem h₁.1 h₂.1,
    fun g ↦ (borelSubmod n R).add_mem (h₁.2 g) (h₂.2 g)⟩
  zero_mem' := ⟨(glCocycleSubmod ρ₀).zero_mem, fun _ ↦ (borelSubmod n R).zero_mem⟩
  smul_mem' c _ hX := ⟨(glCocycleSubmod ρ₀).smul_mem c hX.1,
    fun g ↦ (borelSubmod n R).smul_mem c (hX.2 g)⟩
/-- Inertial-ordinary $1$-cocycle $R$-submodule $Z^1_{\mathrm{ord}}(G, I, \mathfrak{b}_n(R))$. -/
def ordCocycleSubmod {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (I : Subgroup G) :
    Submodule R (G → Matrix (Fin n) (Fin n) R) where
  carrier := {X | IsOrdCocycle ρ₀ I X}
  add_mem' h₁ h₂ := ⟨(glCocycleSubmod ρ₀).add_mem h₁.1 h₂.1,
    fun g ↦ (borelSubmod n R).add_mem (h₁.2.1 g) (h₂.2.1 g),
    fun γ hγ ↦ (unipotentSubmod n R).add_mem (h₁.2.2 γ hγ) (h₂.2.2 γ hγ)⟩
  zero_mem' := ⟨(glCocycleSubmod ρ₀).zero_mem, fun _ ↦ (borelSubmod n R).zero_mem,
    fun _ _ ↦ (unipotentSubmod n R).zero_mem⟩
  smul_mem' c _ hX := ⟨(glCocycleSubmod ρ₀).smul_mem c hX.1,
    fun g ↦ (borelSubmod n R).smul_mem c (hX.2.1 g),
    fun γ hγ ↦ (unipotentSubmod n R).smul_mem c (hX.2.2 γ hγ)⟩
/-- Chain of cocycle inclusions $Z^1_{\mathrm{ord}} \le Z^1 \le Z^1$. -/
theorem ordCocycle_le_borel_le_gl {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (I : Subgroup G) :
    ordCocycleSubmod ρ₀ I ≤ borelCocycleSubmod ρ₀ ∧ borelCocycleSubmod ρ₀ ≤ glCocycleSubmod ρ₀ :=
  ⟨fun _ hX ↦ ⟨hX.1, hX.2.1⟩, fun _ hX ↦ hX.1⟩
/-- Every coboundary $g \mapsto Y - \mathrm{Ad}(\rho_0(g)) Y$ is a $\mathfrak{gl}_n$-cocycle. -/
theorem isGlCocycle_coboundary {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) (Y : Matrix (Fin n) (Fin n) R) :
    IsGlCocycle ρ₀ (fun g ↦ Y - adjAct (ρ₀ g) Y) := by
  intro g h
  dsimp only
  rw [map_mul, (adjAct_mul_and_linear (ρ₀ g) (ρ₀ h) 1 Y 0).1]
  simp only [adjAct, mul_sub, sub_mul]
  abel
/-- Every Borel coboundary with $Y \in \mathfrak{b}_n(R)$ satisfies `IsOrdCocycle ρ₀ I`. -/
theorem isOrdCocycle_borelCoboundary {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R} (hB : ∀ g : G, ρ₀ g ∈ borelSubgrp n R)
    (I : Subgroup G) {Y : Matrix (Fin n) (Fin n) R} (hY : IsUpperTri Y) :
    IsOrdCocycle ρ₀ I (fun g ↦ Y - adjAct (ρ₀ g) Y) := by
  have h0 : IsStrictUpper (0 : Matrix (Fin n) (Fin n) R) := fun _ _ _ ↦ rfl
  refine ⟨isGlCocycle_coboundary ρ₀ Y, fun g ↦ ?_, fun γ _ i j hij ↦ ?_⟩
  · exact (borelSubmod n R).sub_mem hY (borel_adjAct_tri_and_diag (hB g) hY h0).1
  · dsimp only
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rw [Matrix.sub_apply, hY i j hlt, (borel_adjAct_tri_and_diag (hB γ) hY h0).1 i j hlt,
        sub_zero]
    · rw [Matrix.sub_apply, (borel_adjAct_tri_and_diag (hB γ) hY h0).2.2 j, sub_self]
/-- Adjoint invariant centralizer submodule $H^0 \le \mathfrak{gl}_n$. -/
def centralizerSubmod {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {Y | ∀ g : G, adjAct (ρ₀ g) Y = Y}
  add_mem' {A B} hA hB g := by
    simpa only [one_smul] using
      (adjAct_mul_and_linear (ρ₀ g) 1 1 A B).2.trans (by rw [one_smul, hA g, hB g])
  zero_mem' _ := by simp [adjAct]
  smul_mem' c A hA g := by
    have hsmul : adjAct (ρ₀ g) (c • A) = c • adjAct (ρ₀ g) A := by
      simp only [adjAct, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, hA g]
/-- Framing coboundary $R$-linear map $\partial_0 : \mathfrak{gl}_n(R) \to Z^1(G,
  \mathfrak{gl}_n)$.
-/
def coboundaryMap {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R →ₗ[R] glCocycleSubmod ρ₀ where
  toFun Y := ⟨fun g ↦ Y - adjAct (ρ₀ g) Y, isGlCocycle_coboundary ρ₀ Y⟩
  map_add' A B := Subtype.ext <| funext fun g ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, adjAct, mul_add, add_mul]
    abel
  map_smul' c A := Subtype.ext <| funext fun g ↦ by
    simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_sub, adjAct,
      Matrix.mul_smul, Matrix.smul_mul]
/-- Kernel identification $\ker(\partial_0) = H^0(G, \mathrm{ad}\,\rho_0)$ and exactness. -/
theorem ker_and_exact_coboundaryMap {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    LinearMap.ker (coboundaryMap ρ₀) = centralizerSubmod ρ₀ ∧
      Function.Exact (centralizerSubmod ρ₀).subtype (coboundaryMap ρ₀) ∧
      Function.Exact (coboundaryMap ρ₀) (LinearMap.range (coboundaryMap ρ₀)).mkQ ∧
      Function.Surjective (LinearMap.range (coboundaryMap ρ₀)).mkQ := by
  have hker : LinearMap.ker (coboundaryMap ρ₀) = centralizerSubmod ρ₀ := by
    ext Y
    rw [LinearMap.mem_ker, Subtype.ext_iff, funext_iff]
    refine forall_congr' fun g ↦ ?_
    change Y - adjAct (ρ₀ g) Y = 0 ↔ adjAct (ρ₀ g) Y = Y
    rw [sub_eq_zero, eq_comm]
  refine ⟨hker, fun Y ↦ ?_, fun Z ↦ ?_, Submodule.mkQ_surjective _⟩
  · change coboundaryMap ρ₀ Y = 0 ↔ Y ∈ Set.range (centralizerSubmod ρ₀).subtype
    rw [← LinearMap.mem_ker, hker]
    exact ⟨fun hY ↦ ⟨⟨Y, hY⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  · change (LinearMap.range (coboundaryMap ρ₀)).mkQ Z = 0 ↔ Z ∈ Set.range (coboundaryMap ρ₀)
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, LinearMap.mem_range]
    rfl
/-- Over any field $k$, $\mathrm{rank}_k B^1 + \mathrm{rank}_k H^0 = n^2$. -/
theorem rank_coboundary_add_cent {n : ℕ} {k G : Type u} [Field k] [Group G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin n) k) :
    Module.rank k (LinearMap.range (coboundaryMap ρ₀)) +
        Module.rank k (centralizerSubmod ρ₀) = (n ^ 2 : ℕ) := by
  rw [← (ker_and_exact_coboundaryMap ρ₀).1, LinearMap.rank_range_add_rank_ker]
  let hmat : Matrix (Fin n) (Fin n) k ≃ₗ[k] (Fin n × Fin n → k) :=
    { toFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j),
      left_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl, right_inv := fun _ ↦ funext fun _ ↦ rfl }
  rw [hmat.rank_eq, rank_fun', Fintype.card_prod, Fintype.card_fin, sq]
/-- The $k$-th step $\mathcal{F}_{\mathrm{std}}(k) \le R^n$ of the standard ascending full flag. -/
def stdFlagStep (n : ℕ) (R : Type*) [CommRing R] (k : Fin (n + 1)) : Submodule R (Fin n → R) where
  carrier := {v | ∀ i : Fin n, k.val ≤ i.val → v i = 0}
  add_mem' hu hv i hik := by rw [Pi.add_apply, hu i hik, hv i hik, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hik := by rw [Pi.smul_apply, hv i hik, smul_zero]
/-- Membership in `stdFlagStep n R k`. -/
@[scoped simp]
theorem mem_stdFlagStep_iff {n : ℕ} {R : Type*} [CommRing R] {k : Fin (n + 1)} {v : Fin n → R} :
    v ∈ stdFlagStep n R k ↔ ∀ i : Fin n, k.val ≤ i.val → v i = 0 := Iff.rfl
/-- Monotonicity and boundary steps $\mathcal{F}_{\mathrm{std}}(0) = \bot$,
$\mathcal{F}_{\mathrm{std}}(n) = \top$. -/
theorem stdFlagStep_mono_and_bounds (n : ℕ) (R : Type*) [CommRing R]
    {k₁ k₂ : Fin (n + 1)} (hk : k₁ ≤ k₂) : stdFlagStep n R k₁ ≤ stdFlagStep n R k₂ ∧
      stdFlagStep n R 0 = ⊥ ∧ stdFlagStep n R (Fin.last n) = ⊤ := by
  refine ⟨fun v hv i hik₂ ↦ hv i (le_trans hk hik₂), ?_, ?_⟩
  · ext v
    rw [mem_stdFlagStep_iff, Submodule.mem_bot]
    exact ⟨fun hv ↦ funext fun i ↦ hv i (Nat.zero_le i.val), fun hv i _ ↦ hv ▸ rfl⟩
  · ext v
    rw [mem_stdFlagStep_iff]
    simp only [Fin.val_last, Submodule.mem_top, iff_true]
    intro i hi
    have hi_lt := i.isLt
    omega
/-- Predicate asserting that `M.mulVec` preserves every step of the standard full flag on $R^n$. -/
def FixesStdFlag {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ k : Fin (n + 1), ∀ v ∈ stdFlagStep n R k, M.mulVec v ∈ stdFlagStep n R k
/-- Every upper-triangular matrix preserves the standard full flag. -/
theorem fixesStdFlag_of_upper {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperTri M) : FixesStdFlag M := by
  intro k v hv i hik
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j < i
  · rw [hM i j hji, zero_mul]
  · rw [hv j (le_trans hik (le_of_not_gt hji)), mul_zero]
/-- **Flag–Borel correspondence**: `FixesStdFlag M ↔ IsUpperTri M`. -/
theorem fixesStdFlag_iff_upper {n : ℕ} {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R} :
    FixesStdFlag M ↔ IsUpperTri M := by
  refine ⟨fun hf i j hji ↦ ?_, fixesStdFlag_of_upper⟩
  let k : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hej : (Pi.single j 1 : Fin n → R) ∈ stdFlagStep n R k := fun m hkm ↦
    Pi.single_eq_of_ne (by
      rintro rfl
      dsimp only [k] at hkm
      omega) 1
  have hzero := hf k (Pi.single j 1) hej i hji
  rwa [Matrix.mulVec_single_one] at hzero
/-- **Intertwiner upper-triangularity under unit-separated diagonal characters**. -/
theorem isUpperTri_of_intertwines {n : ℕ} {R α : Type*} [CommRing R]
    (S : Set α) (A B : α → Matrix (Fin n) (Fin n) R)
    (hA : ∀ γ ∈ S, IsUpperTri (A γ)) (hB : ∀ γ ∈ S, IsUpperTri (B γ))
    (hdiag : ∀ γ ∈ S, ∀ j : Fin n, B γ j j = A γ j j)
    (hsep : ∀ i j : Fin n, i ≠ j → ∃ γ ∈ S, IsUnit (A γ i i - A γ j j))
    {Y : Matrix (Fin n) (Fin n) R} (hY : ∀ γ ∈ S, A γ * Y = Y * B γ) : IsUpperTri Y := by
  have hstep : ∀ m : ℕ, ∀ i j : Fin n, j.val + (n - 1 - i.val) = m → j < i → Y i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro i j hm hji
        have hi_lt := i.isLt
        obtain ⟨γ, hγS, hunit⟩ := hsep i j (ne_of_gt hji)
        have hlhs : (A γ * Y) i j = A γ i i * Y i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · intro r _ hri
            have hr_lt := r.isLt
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · rw [hA γ hγS i r hlt, zero_mul]
            · have hgt_v : i.val < r.val := hgt
              rw [ih (j.val + (n - 1 - r.val)) (by omega) r j rfl (lt_trans hji hgt), mul_zero]
          · exact fun hi ↦ absurd (Finset.mem_univ i) hi
        have hrhs : (Y * B γ) i j = Y i j * A γ j j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [hdiag γ hγS j]
          · intro k _ hkj
            rcases lt_or_gt_of_ne hkj with hlt | hgt
            · have hlt_v : k.val < j.val := hlt
              rw [ih (k.val + (n - 1 - i.val)) (by omega) i k rfl (lt_trans hlt hji), zero_mul]
            · rw [hB γ hγS k j hgt, mul_zero]
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj
        have heq : A γ i i * Y i j = Y i j * A γ j j := by rw [← hlhs, ← hrhs, hY γ hγS]
        have hsub : (A γ i i - A γ j j) * Y i j = 0 := by
          calc (A γ i i - A γ j j) * Y i j = A γ i i * Y i j - Y i j * A γ j j := by ring
            _ = 0 := sub_eq_zero.mpr heq
        exact hunit.mul_right_eq_zero.mp hsub
  exact fun i j hji ↦ hstep (j.val + (n - 1 - i.val)) i j rfl hji
/-- **Generic-fiber uniqueness of the ordered ordinary filtration**. -/
theorem unique_ordFlag_of_unit_sep {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) R} (I : Subgroup G)
    (hρ : ∀ γ ∈ I, ρ γ ∈ borelSubgrp n R) (hsep : ∀ i j : Fin n, i ≠ j → ∃ γ ∈ I,
      IsUnit ((ρ γ : Matrix (Fin n) (Fin n) R) i i - (ρ γ : Matrix (Fin n) (Fin n) R) j j))
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hconjB : ∀ γ ∈ I, g⁻¹ * ρ γ * g ∈ borelSubgrp n R)
    (hconjD : ∀ γ ∈ I, ∀ j : Fin n, ((g⁻¹ * ρ γ * g : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R) j j = (ρ γ : Matrix (Fin n) (Fin n) R) j j) :
    g ∈ borelSubgrp n R ∧ FixesStdFlag (g : Matrix (Fin n) (Fin n) R) := by
  have hg : IsUpperTri (g : Matrix (Fin n) (Fin n) R) :=
    isUpperTri_of_intertwines (I : Set G) (fun γ ↦ (ρ γ : Matrix (Fin n) (Fin n) R))
      (fun γ ↦ ((g⁻¹ * ρ γ * g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R))
      (fun γ hγ ↦ hρ γ hγ) (fun γ hγ ↦ hconjB γ hγ) (fun γ hγ j ↦ hconjD γ hγ j) hsep
      (fun γ _ ↦ by simp only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul])
  exact ⟨hg, fixesStdFlag_of_upper hg⟩
/-- Borel centralizer submodule $H^0) = H^0) \cap \mathfrak{b}_n$. -/
def borelCentralizer {n : ℕ} {R G : Type*} [CommRing R] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Submodule R (Matrix (Fin n) (Fin n) R) :=
  centralizerSubmod ρ ⊓ borelSubmod n R
/-- Over a field $E$ at a dominant weight `w` with separated inertial characters, $H^0) = H^0)$. -/
theorem cent_eq_borelCentralizer {n : ℕ} {E G : Type*} [Field E] [Group G]
    {w : Fin n → ℤ} (hw : IsDominantWeight w) {ρ : G →* Matrix.GeneralLinearGroup (Fin n) E}
    (I : Subgroup G) (hρ : ∀ γ ∈ I, ρ γ ∈ borelSubgrp n E)
    (hchar : ∀ i j : Fin n, shiftedWeight w i ≠ shiftedWeight w j → ∃ γ ∈ I,
      (ρ γ : Matrix (Fin n) (Fin n) E) i i ≠ (ρ γ : Matrix (Fin n) (Fin n) E) j j) :
    centralizerSubmod ρ = borelCentralizer ρ := by
  have hinj := (injective_and_gap_shiftedWeight hw).1
  refine le_antisymm (fun Y hY ↦ ⟨hY, isUpperTri_of_intertwines (I : Set G)
    (fun γ ↦ (ρ γ : Matrix (Fin n) (Fin n) E)) (fun γ ↦ (ρ γ : Matrix (Fin n) (Fin n) E))
    (fun γ hγ ↦ hρ γ hγ) (fun γ hγ ↦ hρ γ hγ) (fun _ _ _ ↦ rfl) (fun i j hij ↦ ?_)
    (fun γ _ ↦ ?_)⟩) inf_le_left
  · obtain ⟨γ, hγ, hne⟩ := hchar i j (fun hμ ↦ hij (hinj hμ))
    exact ⟨γ, hγ, (sub_ne_zero.mpr hne).isUnit⟩
  · calc (ρ γ : Matrix (Fin n) (Fin n) E) * Y
        = adjAct (ρ γ) Y * (ρ γ : Matrix (Fin n) (Fin n) E) := by
          simp only [adjAct, Matrix.mul_assoc, Units.inv_mul, mul_one]
      _ = Y * (ρ γ : Matrix (Fin n) (Fin n) E) := by rw [hY γ]
/-- Relative generic-fiber dimension $d^{\square, \triangle}_{\mathrm{ord}} = n^2 + d_K n/2$. -/
def ordRelDim (n dK : ℕ) : ℕ := n ^ 2 + dK * (n * (n - 1) / 2)
/-- Krull dimension $1 + n^2 + d_K n(n - 1)/2$ of $R^{\square, \triangle}_{\lambda, \bar{\rho}}$
over $\mathcal{O}$. -/
def ordSpecDim (n dK : ℕ) : ℕ := 1 + ordRelDim n dK
/-- Relative generic-fiber dimension $n^2 + d_K n^2$ of unrestricted framed local lifts. -/
def fullRelDim (n dK : ℕ) : ℕ := n ^ 2 + dK * n ^ 2
/-- Codimension $d_K n(n + 1)/2$ of the ordinary locus inside unrestricted framed local lifts. -/
def ordCodim (n dK : ℕ) : ℕ := dK * (n * (n + 1) / 2)
/-- Exact dimension decomposition and doubled division-free identity for $n \ge 1$. -/
theorem ordRelDim_add_codim_and_double (n dK : ℕ) (hn : 1 ≤ n) :
    ordRelDim n dK + ordCodim n dK = fullRelDim n dK ∧
      2 * ordRelDim n dK = 2 * n ^ 2 + dK * (n * (n - 1)) := by
  simp only [ordRelDim, ordCodim, fullRelDim]
  obtain ⟨u, hu⟩ := (root_partition_and_even n hn).2.1
  obtain ⟨b, hb⟩ := (root_partition_and_even n hn).2.2
  have hu_div : n * (n - 1) / 2 = u := by omega
  have hb_div : n * (n + 1) / 2 = b := by omega
  rw [hu_div, hb_div]
  have hsum : u + b = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel] at hu
        have hsq : (m + 1) * m + (m + 1) * (m + 1 + 1) = 2 * (m + 1) ^ 2 := by ring
        omega
  have htwo : 2 * u = n * (n - 1) := by omega
  exact ⟨by nlinarith, by nlinarith⟩
/-- Linear Taylor coefficient projection $R\llbracket X_0, \dots, X_{d-1}\rrbracket \toₗ[R] R^d$.
-/
noncomputable def powerLinearPart (d : ℕ) (R : Type*) [CommRing R] :
    MvPowerSeries (Fin d) R →ₗ[R] (Fin d → R) :=
  LinearMap.pi fun i : Fin d ↦ MvPowerSeries.coeff (Finsupp.single i 1)
/-- Canonical $R$-linear degree-one section $R^d \toₗ[R] R\llbracket X_0, \dots,
  X_{d-1}\rrbracket$.
-/
noncomputable def powerLinearSec (d : ℕ) (R : Type*) [CommRing R] :
    (Fin d → R) →ₗ[R] MvPowerSeries (Fin d) R where
  toFun v := ∑ i : Fin d, v i • MvPowerSeries.X i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
/-- `powerLinearSec` splits `powerLinearPart`. -/
@[scoped simp] theorem powerLinearPart_sec {d : ℕ} {R : Type*} [CommRing R] (v : Fin d → R) :
    powerLinearPart d R (powerLinearSec d R v) = v := by
  funext i
  simp only [powerLinearPart, powerLinearSec, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, LinearMap.map_smul, smul_eq_mul, MvPowerSeries.coeff_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun heq ↦ by
      have hi1 := Finsupp.ext_iff.mp heq i
      simp [hji] at hi1
    simp [hne]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Surjectivity of `powerLinearPart` and cotangent quotient rank `ordRelDim n dK`. -/
theorem rank_powerCotangent_ord (n dK : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Surjective (powerLinearPart (ordRelDim n dK) R) ∧
      Module.rank R (MvPowerSeries (Fin (ordRelDim n dK)) R ⧸
        LinearMap.ker (powerLinearPart (ordRelDim n dK) R)) = (ordRelDim n dK : ℕ) := by
  have hsurj : Function.Surjective (powerLinearPart (ordRelDim n dK) R) :=
    Function.RightInverse.surjective powerLinearPart_sec
  refine ⟨hsurj, ?_⟩
  rw [((powerLinearPart (ordRelDim n dK) R).quotKerEquivOfSurjective hsurj).rank_eq, rank_fun',
    Fintype.card_fin]
private theorem exists_nat_rank (E V : Type*) [Field E] [AddCommGroup V] [Module E V]
    [Module.Finite E V] : ∃ m : ℕ, Module.rank E V = (m : Cardinal) :=
  Cardinal.lt_aleph0.mp (Module.rank_lt_aleph0 E V)
private theorem exact_nat_rank {E A B C : Type u} [Field E]
    [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B] [AddCommGroup C] [Module E C]
    (f : A →ₗ[E] B) (g : B →ₗ[E] C) (he : Function.Exact f g) {ra rb rg : ℕ}
    (hfa : Module.rank E (LinearMap.range f) = ra) (hb : Module.rank E B = rb)
    (hgb : Module.rank E (LinearMap.range g) = rg) : rg + ra = rb := by
  have hrn := LinearMap.rank_range_add_rank_ker g
  rw [he.linearMap_ker_eq, hgb, hfa, hb, ← Nat.cast_add] at hrn
  exact Nat.cast_injective hrn
/-- **Geraghty's ordinary framed tangent-obstruction rank formula** (Geraghty 2019, Section 3). -/
theorem geraghty_ord_tangent_rank {n dK : ℕ} (hn : 1 ≤ n)
    {E G : Type u} [Field E] [Group G] {w : Fin n → ℤ} (hw : IsDominantWeight w)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) E} (I : Subgroup G)
    (hρ : ∀ γ ∈ I, ρ γ ∈ borelSubgrp n E)
    (hchar : ∀ i j : Fin n, shiftedWeight w i ≠ shiftedWeight w j → ∃ γ ∈ I,
      (ρ γ : Matrix (Fin n) (Fin n) E) i i ≠ (ρ γ : Matrix (Fin n) (Fin n) E) j j)
    {H0u H1u H2u H1ord H2ord : Type u} [AddCommGroup H0u] [Module E H0u] [Module.Finite E H0u]
    [AddCommGroup H1u] [Module E H1u] [Module.Finite E H1u]
    [AddCommGroup H2u] [Module E H2u] [Module.Finite E H2u]
    [AddCommGroup H1ord] [Module E H1ord] [Module.Finite E H1ord]
    [AddCommGroup H2ord] [Module E H2ord] [Module.Finite E H2ord]
    (f0 : H0u →ₗ[E] borelCentralizer ρ) (f1 : borelCentralizer ρ →ₗ[E] (Fin n → E))
    (f2 : (Fin n → E) →ₗ[E] H1u) (f3 : H1u →ₗ[E] H1ord)
    (f4 : H1ord →ₗ[E] (Fin n → E)) (f5 : (Fin n → E) →ₗ[E] H2u) (f6 : H2u →ₗ[E] H2ord)
    (hf0 : Function.Injective f0) (he01 : Function.Exact f0 f1) (he12 : Function.Exact f1 f2)
    (he23 : Function.Exact f2 f3) (he34 : Function.Exact f3 f4) (he45 : Function.Exact f4 f5)
    (he56 : Function.Exact f5 f6) (hf6 : Function.Surjective f6)
    (hep : Module.rank E H1u = Module.rank E H0u + Module.rank E H2u +
      (dK : Cardinal) * Module.rank E (unipotentSubmod n E)) :
    Module.rank E ((Matrix (Fin n) (Fin n) E ⧸ centralizerSubmod ρ) × H1ord) =
      (ordRelDim n dK : Cardinal) + Module.rank E H2ord := by
  have hcent_eq : centralizerSubmod ρ = borelCentralizer ρ :=
    cent_eq_borelCentralizer hw I hρ hchar
  obtain ⟨⟨m0u, hm0u⟩, ⟨m0b, hm0b⟩, m1u, hm1u⟩ := And.intro (exists_nat_rank E H0u)
    (And.intro (exists_nat_rank E (borelCentralizer ρ)) (exists_nat_rank E H1u))
  obtain ⟨⟨m2u, hm2u⟩, ⟨m1o, hm1o⟩, m2o, hm2o⟩ := And.intro (exists_nat_rank E H2u)
    (And.intro (exists_nat_rank E H1ord) (exists_nat_rank E H2ord))
  obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, r2, hr2⟩ := And.intro (exists_nat_rank E (LinearMap.range f0))
    (And.intro (exists_nat_rank E (LinearMap.range f1)) (exists_nat_rank E (LinearMap.range f2)))
  obtain ⟨⟨r3, hr3⟩, ⟨r4, hr4⟩, r5, hr5⟩ := And.intro (exists_nat_rank E (LinearMap.range f3))
    (And.intro (exists_nat_rank E (LinearMap.range f4)) (exists_nat_rank E (LinearMap.range f5)))
  obtain ⟨q0, hq0⟩ := exists_nat_rank E (Matrix (Fin n) (Fin n) E ⧸ centralizerSubmod ρ)
  have hfin : Module.rank E (Fin n → E) = (n : ℕ) := by rw [rank_fun', Fintype.card_fin]
  have hrn0 := LinearMap.rank_range_add_rank_ker f0
  rw [LinearMap.ker_eq_bot.mpr hf0, rank_bot, add_zero, hr0, hm0u] at hrn0
  have hn0 : r0 = m0u := Nat.cast_injective hrn0
  have hn1 := exact_nat_rank f0 f1 he01 hr0 hm0b hr1
  have hn2 := exact_nat_rank f1 f2 he12 hr1 hfin hr2
  have hn3 := exact_nat_rank f2 f3 he23 hr2 hm1u hr3
  have hn4 := exact_nat_rank f3 f4 he34 hr3 hm1o hr4
  have hn5 := exact_nat_rank f4 f5 he45 hr4 hfin hr5
  have hn6 := exact_nat_rank f5 f6 he56 hr5 hm2u
    (by rw [LinearMap.range_eq_top.mpr hf6, rank_top, hm2o])
  have hep_nat : m1u = m0u + m2u + dK * (n * (n - 1) / 2) := by
    rw [hm1u, hm0u, hm2u, rank_unipotentSubmod n hn E, ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.cast_add] at hep
    exact Nat.cast_injective hep
  have hquot := Submodule.rank_quotient_add_rank (centralizerSubmod ρ)
  have hmat_rk : Module.rank E (Matrix (Fin n) (Fin n) E) = (n ^ 2 : ℕ) := by
    have hrng_ker := LinearMap.rank_range_add_rank_ker (coboundaryMap ρ)
    rw [(ker_and_exact_coboundaryMap ρ).1] at hrng_ker
    exact hrng_ker.symm.trans (rank_coboundary_add_cent ρ)
  rw [hq0, hcent_eq, hm0b, hmat_rk, ← Nat.cast_add] at hquot
  have hnq : q0 + m0b = n ^ 2 := Nat.cast_injective hquot
  have hprod : q0 + m1o = ordRelDim n dK + m2o := by
    dsimp only [ordRelDim]
    omega
  rw [rank_prod]
  simp only [Cardinal.lift_id, hq0, hm1o, hm2o, ← Nat.cast_add, hprod]
/-- **Geraghty's Unobstructed Ordinary Framed Dimension Theorem** (Geraghty 2019, Prop. 3.14). -/
theorem geraghty_ord_framed_dim {n dK : ℕ} (hn : 1 ≤ n) (hdK : 1 ≤ dK)
    {E G : Type u} [Field E] [Group G] {w : Fin n → ℤ} (hw : IsDominantWeight w)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) E} (I : Subgroup G)
    (hρ : ∀ γ ∈ I, ρ γ ∈ borelSubgrp n E)
    (hchar : ∀ i j : Fin n, shiftedWeight w i ≠ shiftedWeight w j → ∃ γ ∈ I,
      (ρ γ : Matrix (Fin n) (Fin n) E) i i ≠ (ρ γ : Matrix (Fin n) (Fin n) E) j j)
    {H0u H1u H2u H1ord H2ord : Type u} [AddCommGroup H0u] [Module E H0u] [Module.Finite E H0u]
    [AddCommGroup H1u] [Module E H1u] [Module.Finite E H1u]
    [AddCommGroup H2u] [Module E H2u] [Module.Finite E H2u]
    [AddCommGroup H1ord] [Module E H1ord] [Module.Finite E H1ord]
    [AddCommGroup H2ord] [Module E H2ord] [Subsingleton H2ord]
    (f0 : H0u →ₗ[E] borelCentralizer ρ) (f1 : borelCentralizer ρ →ₗ[E] (Fin n → E))
    (f2 : (Fin n → E) →ₗ[E] H1u) (f3 : H1u →ₗ[E] H1ord)
    (f4 : H1ord →ₗ[E] (Fin n → E)) (f5 : (Fin n → E) →ₗ[E] H2u) (f6 : H2u →ₗ[E] H2ord)
    (hf0 : Function.Injective f0) (he01 : Function.Exact f0 f1) (he12 : Function.Exact f1 f2)
    (he23 : Function.Exact f2 f3) (he34 : Function.Exact f3 f4) (he45 : Function.Exact f4 f5)
    (he56 : Function.Exact f5 f6) (hf6 : Function.Surjective f6)
    (hep : Module.rank E H1u = Module.rank E H0u + Module.rank E H2u +
      (dK : Cardinal) * Module.rank E (unipotentSubmod n E)) :
    Module.rank E ((Matrix (Fin n) (Fin n) E ⧸ centralizerSubmod ρ) × H1ord) =
        (ordRelDim n dK : Cardinal) ∧ n ^ 2 + (n * (n - 1) / 2) ≤ ordRelDim n dK := by
  refine ⟨?_, ?_⟩
  · rw [geraghty_ord_tangent_rank hn hw I hρ hchar f0 f1 f2 f3 f4 f5 f6 hf0 he01 he12 he23
      he34 he45 he56 hf6 hep, rank_subsingleton', add_zero]
  · simp only [ordRelDim]
    have hle := Nat.mul_le_mul_right (n * (n - 1) / 2) hdK
    omega
/-- Trivial three-dimensional algebraic weight $\lambda = (0, 0, 0) \in \mathbb{Z}^3_{+}$. -/
def trivWeightThree : Fin 3 → ℤ := constWeight 3 0
/-- Strict four-dimensional dominant weight $\lambda = (5, 3, 3, 0) \in \mathbb{Z}^4_{+}$. -/
def regWeightFour : Fin 4 → ℤ := ![5, 3, 3, 0]
/-- Explicit upper-unitriangular transvection sum $I_3 + E_{0,1} + E_{1,2} \in M_3(\mathbb{Z})$. -/
def upperTransvecThree : Matrix (Fin 3) (Fin 3) ℤ := 1 + Matrix.single 0 1 1 + Matrix.single 1 2 1
/-- Diagonal Borel element $\mathrm{diag}(1, 2, 4) \in B_3(\mathrm{ZMod}\,7)$. -/
def diagEigenSeven : borelSubgrp 3 (ZMod 7) :=
  torusSectionHom 3 (ZMod 7)
    ![⟨1, 1, by decide, by decide⟩, ⟨2, 4, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩]
/-- Explicit ordinary $1$-cocycle on $\mathrm{Multiplicative}\,\mathbb{Z} \times
\mathrm{Multiplicative}\,\mathbb{Z}$ in $\mathfrak{b}_3(\mathbb{Q})$. -/
def frobUnipCocycle : Multiplicative ℤ × Multiplicative ℤ → Matrix (Fin 3) (Fin 3) ℚ :=
  fun p ↦ p.1.toAdd • Matrix.single 0 0 1 + p.2.toAdd • Matrix.single 0 1 1
/-- Cyclotomic character-ratio invariant submodule modeling Tate-dual $H^0)$. -/
def cycRatioSubmod {G : Type*} [Group G] (R : Type*) [CommRing R]
    (χ₁ χ₂ ω : G →* Rˣ) : Submodule R R where
  carrier := {v | ∀ g : G, (((χ₁ g * (χ₂ g)⁻¹ * (ω g)⁻¹ : Rˣ) : R) * v) = v}
  add_mem' ha hb g := by rw [mul_add, ha g, hb g]
  zero_mem' _ := mul_zero _
  smul_mem' c a ha g := by
    simp only [smul_eq_mul]
    calc ((χ₁ g * (χ₂ g)⁻¹ * (ω g)⁻¹ : Rˣ) : R) * (c * a)
        = c * (((χ₁ g * (χ₂ g)⁻¹ * (ω g)⁻¹ : Rˣ) : R) * a) := by ring
      _ = c * a := by rw [ha g]
/-- Closed producer for `trivWeightThree` and `IsDominantWeight`. -/
theorem isDominantWeight_trivThree : IsDominantWeight trivWeightThree := by
  intro i j _
  simp only [trivWeightThree, constWeight_apply, le_refl]
/-- Closed producer for `IsRegularHodge` at `trivWeightThree`. -/
theorem isRegularHodge_trivThree : IsRegularHodge (shiftedWeight trivWeightThree) :=
  isRegularHodge_shiftedWeight_iff.mpr isDominantWeight_trivThree
/-- Closed evaluations of ground weights, `diagEigenSeven`, and Geraghty's dimension formulas. -/
theorem ground_weight_and_dim_evals : IsDominantWeight regWeightFour ∧
      (shiftedWeight trivWeightThree, shiftedWeight regWeightFour) = (![2, 1, 0], ![8, 5, 4, 0]) ∧
      (ordRelDim 2 1, ordRelDim 3 1, ordSpecDim 3 1, ordRelDim 3 2, ordRelDim 4 2,
        fullRelDim 3 1, ordCodim 3 1) = (5, 12, 13, 15, 28, 18, 6) ∧
      (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) 1 1 = 2 := by
  refine ⟨fun i j hij ↦ ?_, Prod.ext (by decide) (by decide), by decide, by decide⟩
  exact (by decide : ∀ a b : Fin 4, a ≤ b → regWeightFour b ≤ regWeightFour a) i j hij
/-- Closed unitriangularity and sharp nilpotency of `upperTransvecThree`. -/
theorem isUnitri_upperTransvecThree : IsUnitri upperTransvecThree ∧
      (upperTransvecThree - 1) ^ 2 ≠ 0 ∧ (upperTransvecThree - 1) ^ 3 = 0 := by
  refine ⟨?_, by decide, by decide⟩
  dsimp only [upperTransvecThree]
  rw [add_assoc]
  exact isUnitri_one_add ((unipotentSubmod 3 ℤ).add_mem
    (isStrictUpper_single (by decide) 1) (isStrictUpper_single (by decide) 1))
/-- Zero-binder producer for `frobUnipCocycle` and `IsOrdCocycle` over $\mathbb{Q}$. -/
theorem isOrdCocycle_frobUnip :
    IsOrdCocycle (1 : Multiplicative ℤ × Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 3) ℚ)
        (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range frobUnipCocycle := by
  refine ⟨fun g h ↦ ?_, fun g i j hji ↦ ?_, ?_⟩
  · simp only [frobUnipCocycle, Prod.fst_mul, Prod.snd_mul, toAdd_mul, add_smul,
      MonoidHom.one_apply, adjAct_one]
    abel
  · simp only [frobUnipCocycle, Matrix.add_apply, Matrix.smul_apply]
    have h00 : Matrix.single (0 : Fin 3) 0 (1 : ℚ) i j = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      exact lt_irrefl 0 hji
    have h01 : Matrix.single (0 : Fin 3) 1 (1 : ℚ) i j = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      omega
    simp only [h00, h01, zsmul_zero, add_zero]
  · rintro γ ⟨m, rfl⟩ i j hij
    change (1 : Multiplicative ℤ).toAdd • Matrix.single 0 0 (1 : ℚ) i j +
        m.toAdd • Matrix.single 0 1 (1 : ℚ) i j = 0
    have h01 : Matrix.single (0 : Fin 3) 1 (1 : ℚ) i j = 0 := by
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      omega
    simp [h01]
/-- **Unique invariant flag over `ZMod 7`** under `diagEigenSeven` $= \mathrm{diag}(1, 2, 4)$. -/
theorem unique_flag_diagEigenSeven (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 7))
    (hB : g⁻¹ * diagEigenSeven.1 * g ∈ borelSubgrp 3 (ZMod 7)) (hD : ∀ j : Fin 3,
      ((g⁻¹ * diagEigenSeven.1 * g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 7)) :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) j j =
        (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) j j) :
    g ∈ borelSubgrp 3 (ZMod 7) ∧ FixesStdFlag (g : Matrix (Fin 3) (Fin 3) (ZMod 7)) := by
  let ρ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 3) (ZMod 7) :=
    zpowersHom (Matrix.GeneralLinearGroup (Fin 3) (ZMod 7)) diagEigenSeven.1
  have h1 : ρ (Multiplicative.ofAdd 1) = diagEigenSeven.1 := by simp [ρ, zpowersHom]
  have hconj : ∀ γ : Multiplicative ℤ,
      g⁻¹ * ρ γ * g = (g⁻¹ * diagEigenSeven.1 * g) ^ γ.toAdd := fun γ ↦ by
    change g⁻¹ * diagEigenSeven.1 ^ γ.toAdd * g = (g⁻¹ * diagEigenSeven.1 * g) ^ γ.toAdd
    have hsemi : SemiconjBy g⁻¹ diagEigenSeven.1 (g⁻¹ * diagEigenSeven.1 * g) :=
      (mul_inv_cancel_right (g⁻¹ * diagEigenSeven.1) g).symm
    rw [(hsemi.zpow_right γ.toAdd).eq, inv_mul_cancel_right]
  refine unique_ordFlag_of_unit_sep (ρ := ρ) ⊤
    (fun γ _ ↦ (borelSubgrp 3 (ZMod 7)).zpow_mem diagEigenSeven.2 γ.toAdd)
    (fun i j hij ↦ ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _, ?_⟩)
    (fun γ _ ↦ hconj γ ▸ (borelSubgrp 3 (ZMod 7)).zpow_mem hB γ.toAdd) (fun γ _ j ↦ ?_)
  · rw [h1]
    set d : ZMod 7 := (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) i i -
      (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) j j
    have hd6 : d * d ^ 5 = 1 :=
      (by decide : ∀ a b : Fin 3, a ≠ b →
        (((diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) a a -
          (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) b b) *
        ((diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) a a -
          (diagEigenSeven.1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) b b) ^ 5) = 1) i j hij
    exact IsUnit.of_mul_eq_one (d ^ 5) hd6
  · rw [hconj γ]
    have hd_eq : diagChar 3 (ZMod 7) j ⟨g⁻¹ * diagEigenSeven.1 * g, hB⟩ =
      diagChar 3 (ZMod 7) j diagEigenSeven := Units.ext (hD j)
    have hpow_d := congr_arg (fun u : (ZMod 7)ˣ ↦ (u ^ γ.toAdd : (ZMod 7)ˣ).val) hd_eq
    rwa [← map_zpow, ← map_zpow] at hpow_d
/-- **Sharpness 1 (colliding weights destroy flag uniqueness over `ZMod 5`)**. -/
theorem exists_distinct_flags_modFive : ¬ IsDominantWeight (![0, 1] : Fin 2 → ℤ) ∧
      shiftedWeight (![0, 1] : Fin 2 → ℤ) 0 = shiftedWeight (![0, 1] : Fin 2 → ℤ) 1 ∧
      ∃ L : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5), L ∉ borelSubgrp 2 (ZMod 5) ∧
        Submodule.map (Matrix.mulVecLin (L : Matrix (Fin 2) (Fin 2) (ZMod 5)))
          (stdFlagStep 2 (ZMod 5) 1) ≠ stdFlagStep 2 (ZMod 5) 1 := by
  refine ⟨fun hdom ↦ absurd (hdom (by decide : (0 : Fin 2) ≤ 1)) (by decide), by decide, ?_⟩
  let L : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
    { val := Matrix.of ![![1, 0], ![1, 1]], inv := Matrix.of ![![1, 0], ![-1, 1]],
      val_inv := by decide, inv_val := by decide }
  refine ⟨L, fun htri ↦ absurd (htri 1 0 (by decide)) (by decide), fun heq ↦ ?_⟩
  have he0 : (![1, 0] : Fin 2 → ZMod 5) ∈ stdFlagStep 2 (ZMod 5) 1 := fun i hi ↦ by
    have hi_val : 1 ≤ i.val := hi
    have hi_lt : i.val < 2 := i.isLt
    rw [show i = 1 from Fin.ext (by omega)]
    rfl
  have hmem : Matrix.mulVecLin (L : Matrix (Fin 2) (Fin 2) (ZMod 5)) ![1, 0] ∈
      stdFlagStep 2 (ZMod 5) 1 := heq ▸ Submodule.mem_map_of_mem he0
  have hval1 : (L : Matrix (Fin 2) (Fin 2) (ZMod 5)).mulVec ![1, 0] 1 = 0 := hmem 1 (by decide)
  exact absurd hval1 (by decide)
/-- **Sharpness 2 (lower-triangular non-membership and non-abelianness of $B_3(\mathbb{Z})$)**. -/
theorem commutator_transvec_ne_one : (1 + Matrix.single (1 : Fin 2) 0 (1 : ℤ)) ∉ borelSubmod 2 ℤ ∧
      ∃ u₁ ∈ unipotentSubgrp 3 ℤ, ∃ u₂ ∈ unipotentSubgrp 3 ℤ, u₁ * u₂ * u₁⁻¹ * u₂⁻¹ ≠ 1 ∧
        ((u₁ * u₂ * u₁⁻¹ * u₂⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) = 1 + Matrix.single 0 2 1 := by
  refine ⟨fun htri ↦ by
    have h10 := htri 1 0 (by decide)
    simp at h10, ?_⟩
  have hu₁ := isUnitri_one_add (isStrictUpper_single (by decide : (0 : Fin 3) < 1) (1 : ℤ))
  have hu₂ := isUnitri_one_add (isStrictUpper_single (by decide : (1 : Fin 3) < 2) (1 : ℤ))
  have hmat : (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℤ)) *
      (1 + Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ)) *
      (∑ k ∈ Finset.range 3, (1 - (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℤ))) ^ k) *
      (∑ k ∈ Finset.range 3, (1 - (1 + Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℤ))) ^ k) =
      1 + Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℤ) := by decide
  have hcomm : ((unitriUnit hu₁ * unitriUnit hu₂ * (unitriUnit hu₁)⁻¹ * (unitriUnit hu₂)⁻¹ :
      Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      1 + Matrix.single 0 2 1 := hmat
  refine ⟨unitriUnit hu₁, unitriUnit_mem_unipotent hu₁, unitriUnit hu₂,
    unitriUnit_mem_unipotent hu₂, fun hone ↦ ?_, hcomm⟩
  have h02 := congr_arg
    (fun g : Matrix.GeneralLinearGroup (Fin 3) ℤ ↦ (g : Matrix (Fin 3) (Fin 3) ℤ) 0 2) hone
  rw [hcomm] at h02
  exact absurd h02 (by decide)
/-- **Sharpness 3 (strict positive codimension of ordinary vs unrestricted local lifts)**. -/
theorem ordRelDim_lt_full (n dK : ℕ) (hn : 1 ≤ n) (hdK : 1 ≤ dK) :
    ordRelDim n dK < fullRelDim n dK ∧ 1 ≤ ordCodim n dK ∧
      ordCocycleSubmod (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) ⊤ <
        glCocycleSubmod (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) := by
  have hpos_codim : 1 ≤ ordCodim n dK := by
    simp only [ordCodim]
    obtain ⟨b, hb⟩ := (root_partition_and_even n hn).2.2
    have hb_div : n * (n + 1) / 2 = b := by omega
    have hprod : 2 ≤ n * (n + 1) := by nlinarith
    have hb_pos : 1 ≤ b := by omega
    rw [hb_div]
    exact Nat.mul_le_mul hdK hb_pos
  have hsum := (ordRelDim_add_codim_and_double n dK hn).1
  refine ⟨by omega, hpos_codim, lt_of_le_of_ne
    (le_trans (ordCocycle_le_borel_le_gl _ ⊤).1 (ordCocycle_le_borel_le_gl _ ⊤).2) fun heq ↦ ?_⟩
  let Xlow : Multiplicative ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun m ↦ m.toAdd • Matrix.single 1 0 1
  have hgl : Xlow ∈ glCocycleSubmod (1 : Multiplicative ℤ →*
      Matrix.GeneralLinearGroup (Fin 2) ℤ) := fun g h ↦ by
    dsimp only [Xlow]
    rw [toAdd_mul, add_smul, MonoidHom.one_apply, adjAct_one]
  rw [← heq] at hgl
  have htri := hgl.2.1 (Multiplicative.ofAdd 1) 1 0 (by decide)
  simp [Xlow] at htri
/-- **Sharpness 4 (cyclotomic $H^2$ obstruction tangent excess when $\chi_1 \chi_2^{-1} =
  \omega$)**.
-/
theorem rank_ordTangent_gt_of_h2 {n dK : ℕ} (hn : 1 ≤ n)
    {E G : Type u} [Field E] [Group G] {w : Fin n → ℤ} (hw : IsDominantWeight w)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) E} (I : Subgroup G)
    (hρ : ∀ γ ∈ I, ρ γ ∈ borelSubgrp n E)
    (hchar : ∀ i j : Fin n, shiftedWeight w i ≠ shiftedWeight w j → ∃ γ ∈ I,
      (ρ γ : Matrix (Fin n) (Fin n) E) i i ≠ (ρ γ : Matrix (Fin n) (Fin n) E) j j)
    {H0u H1u H2u H1ord H2ord : Type u} [AddCommGroup H0u] [Module E H0u] [Module.Finite E H0u]
    [AddCommGroup H1u] [Module E H1u] [Module.Finite E H1u]
    [AddCommGroup H2u] [Module E H2u] [Module.Finite E H2u]
    [AddCommGroup H1ord] [Module E H1ord] [Module.Finite E H1ord]
    [AddCommGroup H2ord] [Module E H2ord] [Module.Finite E H2ord] [Nontrivial H2ord]
    (f0 : H0u →ₗ[E] borelCentralizer ρ) (f1 : borelCentralizer ρ →ₗ[E] (Fin n → E))
    (f2 : (Fin n → E) →ₗ[E] H1u) (f3 : H1u →ₗ[E] H1ord)
    (f4 : H1ord →ₗ[E] (Fin n → E)) (f5 : (Fin n → E) →ₗ[E] H2u) (f6 : H2u →ₗ[E] H2ord)
    (hf0 : Function.Injective f0) (he01 : Function.Exact f0 f1) (he12 : Function.Exact f1 f2)
    (he23 : Function.Exact f2 f3) (he34 : Function.Exact f3 f4) (he45 : Function.Exact f4 f5)
    (he56 : Function.Exact f5 f6) (hf6 : Function.Surjective f6)
    (hep : Module.rank E H1u = Module.rank E H0u + Module.rank E H2u +
      (dK : Cardinal) * Module.rank E (unipotentSubmod n E)) : (ordRelDim n dK : Cardinal) <
        Module.rank E ((Matrix (Fin n) (Fin n) E ⧸ centralizerSubmod ρ) × H1ord) ∧
      ∀ (H : Type*) [Group H] (ω : H →* (ZMod 5)ˣ),
        cycRatioSubmod (ZMod 5) ω 1 ω = ⊤ ∧ cycRatioSubmod (ZMod 5) ω 1 ω ≠ ⊥ := by
  refine ⟨?_, fun H _ ω ↦ ⟨?_, fun hbot ↦ ?_⟩⟩
  · rw [geraghty_ord_tangent_rank hn hw I hρ hchar f0 f1 f2 f3 f4 f5 f6 hf0 he01 he12 he23
      he34 he45 he56 hf6 hep]
    obtain ⟨m2o, hm2o⟩ := exists_nat_rank E H2ord
    have hpos : 0 < Module.rank E H2ord := rank_pos_iff_nontrivial.mpr inferInstance
    rw [hm2o] at hpos ⊢
    have hm2o_pos : 0 < m2o := by exact_mod_cast hpos
    rw [← Nat.cast_add]
    exact_mod_cast Nat.lt_add_of_pos_right hm2o_pos
  · ext v
    simp only [Submodule.mem_top, iff_true]
    exact fun g ↦ by simp
  · have h1 : (1 : ZMod 5) ∈ cycRatioSubmod (ZMod 5) ω 1 ω := fun g ↦ by simp
    rw [hbot, Submodule.mem_bot] at h1
    exact absurd h1 (by decide)
end NumberTheory.GaloisDeformation.GeraghtyOrdLocal
