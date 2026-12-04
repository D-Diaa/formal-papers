module

public import PaperLib.Algebra.QuantumGroup.SimplexEquation.Linear
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Polynomial.Quotient

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Classical $n$-Simplex Equations and Classical Limit Theorems

The classical $n$-simplex equation `PaperLib.SimplexEquation.IsClassicalSolution`, its
specialization at $n = 2$ to the classical Yang--Baxter equation, and algebraic and normed-space
classical limit theorems extracting solutions of the classical $n$-SE from first-order
perturbations of solutions of the linear $n$-SE.

## Main declarations

- `PaperLib.SimplexEquation.IsClassicalSolution`,
  `PaperLib.SimplexEquation.isClassicalSolution_def`,
  `PaperLib.SimplexEquation.isClassicalSolution_iff`,
  `PaperLib.SimplexEquation.isClassicalSolution_zero`,
  `PaperLib.SimplexEquation.isClassicalSolution_two_iff`: the classical $n$-SE
  $\sum_{i < j} [r_{\overline{i}}, r_{\overline{j}}] = 0$ and its specialization to the CYBE.
- `PaperLib.SimplexEquation.baseChangeEnd`,
  `PaperLib.SimplexEquation.isClassicalSolution_of_truncated_polynomial_perturbation`,
  `PaperLib.SimplexEquation.isClassicalSolution_of_quadratic_perturbation`,
  `PaperLib.SimplexEquation.isClassicalSolution_of_forall_quadratic_perturbation`: algebraic
  classical limits over $A[\hbar]/(\hbar^3)$, over $A[X]$, and over an infinite integral domain.
- `PaperLib.SimplexEquation.isClassicalSolution_of_tendsto_linearSolution`: analytic classical limit
  over a real normed space for $R(\hbar) = \mathrm{id} + \hbar r + O(\hbar^2)$.

## References

- J. M. Maillet and F. W. Nijhoff, *The tetrahedron equation and the four-simplex equation*,
  Physics Letters A **134** (1989), 221–228, DOI:10.1016/0375-9601(89)90400-3.
- I. Frenkel and G. Moore, *Simplex equations and their solutions*, Comm. Math. Phys. **138**
  (1991), no. 2, 259–271, DOI:10.1007/BF02099492.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, DOI:10.1007/978-1-4612-0783-2.
-/

public section

open scoped TensorProduct

namespace PaperLib.SimplexEquation

section ClassicalCore

variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]

/-- Solution of the classical $n$-simplex equation:
$\sum_{0 \le i < j \le n} [r_{\overline{i}}, r_{\overline{j}}] = 0$. -/
def IsClassicalSolution (n : ℕ)
    (r : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) : Prop :=
  (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0) = 0

lemma isClassicalSolution_def (n : ℕ)
    (r : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    IsClassicalSolution n r =
      ((∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0) = 0) := by rfl

@[simp, grind =]
lemma isClassicalSolution_iff (n : ℕ)
    (r : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    IsClassicalSolution n r ↔
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0) = 0 := by rfl

theorem isClassicalSolution_zero (n : ℕ) :
    IsClassicalSolution n (0 : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) := by
  rw [isClassicalSolution_def]
  have hleg : ∀ i : Fin (n + 1),
      linearLegAction n (0 : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) i = 0 := by
    intro i; simpa using linearLegAction_smul (A := A) (V := V) n (0 : A) 0 i
  simp [hleg, Ring.lie_def]

/-- For $n = 2$, `IsClassicalSolution 2 r` is equivalent to the classical Yang--Baxter equation. -/
theorem isClassicalSolution_two_iff
    (r : (⨂[A] _ : Fin 2, V) →ₗ[A] (⨂[A] _ : Fin 2, V)) :
    IsClassicalSolution 2 r ↔
      ⁅linearLegAction 2 r 0, linearLegAction 2 r 1⁆ +
      ⁅linearLegAction 2 r 0, linearLegAction 2 r 2⁆ +
      ⁅linearLegAction 2 r 1, linearLegAction 2 r 2⁆ = 0 := by
  rw [isClassicalSolution_def, Fin.sum_univ_three]; simp [Fin.sum_univ_three, add_assoc]

end ClassicalCore

/-! ### Ring Perturbation Expansion -/

section Perturbation

private def dirMul {E : Type*} [Mul E] (bwd : Bool) (x y : E) : E :=
  if bwd then y * x else x * y

private def seqProd {E : Type*} [Ring E] (bwd : Bool) (L : ℕ → E) : ℕ → E
  | 0 => 1
  | k + 1 => dirMul bwd (seqProd bwd L k) (L k)

private lemma foldr_mul_eq_seqProd {E : Type*} [Ring E] (m : ℕ) (L : Fin m → E) :
    Fin.foldr m (fun i acc ↦ L i * acc) 1 =
      seqProd false (fun k ↦ if h : k < m then L ⟨k, h⟩ else 1) m := by
  have hacc : ∀ (k : ℕ) (f : Fin k → E) (acc : E),
      Fin.foldr k (fun i y ↦ f i * y) acc = Fin.foldr k (fun i y ↦ f i * y) 1 * acc := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih => intro f acc; rw [Fin.foldr_succ, Fin.foldr_succ, ih _ acc, mul_assoc]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldr_succ_last, hacc m (fun i ↦ L i.castSucc) (L (Fin.last m) * 1),
      mul_one, ih (fun i ↦ L i.castSucc), seqProd, dirMul, dite_eq_left (Nat.lt_succ_self m)]
    simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
    have hc : ∀ k ≤ m, seqProd false (fun j ↦ if h : j < m then L ⟨j, by omega⟩ else 1) k =
        seqProd false (fun j ↦ if h : j < m + 1 then L ⟨j, h⟩ else 1) k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [seqProd, seqProd, ihk (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    exact hc m le_rfl

private lemma foldl_mul_eq_seqProd {E : Type*} [Ring E] (m : ℕ) (L : Fin m → E) :
    Fin.foldl m (fun acc i ↦ L i * acc) 1 =
      seqProd true (fun k ↦ if h : k < m then L ⟨k, h⟩ else 1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last, ih (fun i ↦ L i.castSucc), seqProd, dirMul,
      dite_eq_left (Nat.lt_succ_self m)]
    simp only [↓reduceIte]; congr 1
    have hc : ∀ k ≤ m, seqProd true (fun j ↦ if h : j < m then L ⟨j, by omega⟩ else 1) k =
        seqProd true (fun j ↦ if h : j < m + 1 then L ⟨j, h⟩ else 1) k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [seqProd, seqProd, ihk (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    exact hc m le_rfl

private def pertS1 {E : Type*} [Ring E] (P : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => pertS1 P k + P k

private def pertS2 {E : Type*} [Ring E] (Q : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => pertS2 Q k + Q k

private def pert2 {E : Type*} [Ring E] (bwd : Bool) (P : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => pert2 bwd P k + dirMul bwd (pertS1 P k) (P k)

private def polySeq {E : Type*} [Ring E] (bwd : Bool) (P Q : ℕ → E) : ℕ → ℕ → E
  | 0, d => if d = 0 then 1 else 0
  | k + 1, d =>
    polySeq bwd P Q k d +
      (if 1 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 1)) (P k) else 0) +
      (if 2 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 2)) (Q k) else 0)

private lemma polySeq_zero_deg {E : Type*} [Ring E] (bwd : Bool) (P Q : ℕ → E) (k : ℕ) :
    polySeq bwd P Q k 0 = 1 := by
  induction k with | zero => simp [polySeq] | succ k ih => simp [polySeq, ih]

private lemma polySeq_one_deg {E : Type*} [Ring E] (bwd : Bool) (P Q : ℕ → E) (k : ℕ) :
    polySeq bwd P Q k 1 = pertS1 P k := by
  induction k with
  | zero => simp [polySeq, pertS1]
  | succ k ih => simp [polySeq, pertS1, ih, polySeq_zero_deg]; cases bwd <;> simp [dirMul]

private lemma polySeq_two_deg {E : Type*} [Ring E] (bwd : Bool) (P Q : ℕ → E) (k : ℕ) :
    polySeq bwd P Q k 2 = pertS2 Q k + pert2 bwd P k := by
  induction k with
  | zero => simp [polySeq, pertS2, pert2]
  | succ k ih =>
    simp only [polySeq, Nat.one_le_ofNat, ↓reduceIte, Nat.reduceSub, le_refl,
      polySeq_one_deg, polySeq_zero_deg, pertS2, pert2]
    have h1 : dirMul bwd (1 : E) (Q k) = Q k := by cases bwd <;> simp [dirMul]
    rw [h1, ih]; abel

private lemma polySeq_eq_zero_of_lt {E : Type*} [Ring E] (bwd : Bool) (P Q : ℕ → E) (k d : ℕ)
    (hd : 2 * k < d) : polySeq bwd P Q k d = 0 := by
  induction k generalizing d with
  | zero => simp [polySeq, show d ≠ 0 by omega]
  | succ k ih =>
    rw [polySeq, ih d (by omega)]
    have h0 : ∀ x : E, dirMul bwd (0 : E) x = 0 := fun x ↦ by cases bwd <;> simp [dirMul]
    have h1 : (if 1 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 1)) (P k) else 0) = 0 := by
      split_ifs with h <;> [rw [ih (d - 1) (by omega), h0]; rfl]
    have h2 : (if 2 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 2)) (Q k) else 0) = 0 := by
      split_ifs with h <;> [rw [ih (d - 2) (by omega), h0]; rfl]
    rw [h1, h2, add_zero, add_zero]

private lemma sum_range_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

private lemma sum_range_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, sum_range_two]

private lemma seqProd_eq_sum_polySeq {B E : Type*} [CommRing B] [Ring E] [Module B E]
    [IsScalarTower B E E] [SMulCommClass B E E]
    (bwd : Bool) (P Q : ℕ → E) (ℏ : B) (k : ℕ) :
    seqProd bwd (fun i ↦ 1 + ℏ • P i + ℏ ^ 2 • Q i) k =
      ∑ d ∈ Finset.range (2 * k + 1), ℏ ^ d • polySeq bwd P Q k d := by
  induction k with
  | zero => simp [seqProd, polySeq]
  | succ k ih =>
    rw [seqProd, ih]
    set S := ∑ d ∈ Finset.range (2 * k + 1), ℏ ^ d • polySeq bwd P Q k d
    have hmul : dirMul bwd S (1 + ℏ • P k + ℏ ^ 2 • Q k) =
        S + ℏ • dirMul bwd S (P k) + ℏ ^ 2 • dirMul bwd S (Q k) := by
      cases bwd <;> simp [dirMul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hsum_dir : ∀ (z : E), dirMul bwd S z =
        ∑ d ∈ Finset.range (2 * k + 1), ℏ ^ d • dirMul bwd (polySeq bwd P Q k d) z := by
      intro z; cases bwd <;> simp [S, dirMul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
    have h0 : S = ∑ d ∈ Finset.range (2 * (k + 1) + 1), ℏ ^ d • polySeq bwd P Q k d := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_add, sum_range_two,
        polySeq_eq_zero_of_lt bwd P Q k ((2 * k + 1) + 0) (by omega),
        polySeq_eq_zero_of_lt bwd P Q k ((2 * k + 1) + 1) (by omega)]
      simp only [smul_zero, add_zero]; rfl
    have h1 : ℏ • dirMul bwd S (P k) = ∑ d ∈ Finset.range (2 * (k + 1) + 1),
        ℏ ^ d • (if 1 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 1)) (P k) else 0) := by
      rw [show 2 * (k + 1) + 1 = 1 + (2 * k + 2) by omega, Finset.sum_range_add,
        Finset.sum_range_one]
      simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, smul_zero, zero_add,
        Nat.le_add_right, Nat.add_sub_cancel_left]
      rw [Finset.sum_range_succ _ (2 * k + 1),
        polySeq_eq_zero_of_lt bwd P Q k (2 * k + 1) (by omega)]
      have hz0 : dirMul bwd (0 : E) (P k) = 0 := by cases bwd <;> simp [dirMul]
      rw [hz0, smul_zero, add_zero, hsum_dir, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, pow_add, pow_one]
    have h2 : ℏ ^ 2 • dirMul bwd S (Q k) = ∑ d ∈ Finset.range (2 * (k + 1) + 1),
        ℏ ^ d • (if 2 ≤ d then dirMul bwd (polySeq bwd P Q k (d - 2)) (Q k) else 0) := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, Finset.sum_range_add, sum_range_two]
      simp only [Nat.not_le_of_gt (by decide : 0 < 2), Nat.not_le_of_gt (by decide : 1 < 2),
        ↓reduceIte, smul_zero, add_zero, zero_add, Nat.le_add_right, Nat.add_sub_cancel_left,
        hsum_dir, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, pow_add]
    rw [hmul, h1, h2, h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [polySeq, smul_add, smul_add]

private lemma pertS1_comm {E : Type*} [Ring E] (P : ℕ → E) (x : E) :
    ∀ k, pertS1 P k * x - x * pertS1 P k = ∑ i ∈ Finset.range k, ⁅P i, x⁆
  | 0 => by simp [pertS1]
  | k + 1 => by
    rw [pertS1, add_mul, mul_add, Finset.sum_range_succ, ← pertS1_comm P x k, Ring.lie_def]; abel

private lemma pert2_sub_eq_range {E : Type*} [Ring E] (P : ℕ → E) :
    ∀ k, pert2 false P k - pert2 true P k =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, ⁅P i, P j⁆
  | 0 => by simp [pert2]
  | k + 1 => by
    rw [pert2, pert2, dirMul, dirMul]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, ← pert2_sub_eq_range P k, ← pertS1_comm P (P k) k]; abel

private lemma pert2_sub_eq {E : Type*} [Ring E] (m : ℕ) (f : Fin m → E) :
    pert2 false (fun i ↦ if h : i < m then f ⟨i, h⟩ else 0) m -
      pert2 true (fun i ↦ if h : i < m then f ⟨i, h⟩ else 0) m =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then ⁅f i, f j⁆ else 0 := by
  rw [pert2_sub_eq_range, ← Fin.sum_univ_eq_sum_range]
  have h1 : ∀ j : Fin m,
      (∑ i ∈ Finset.range j.val,
        ⁅if h : i < m then f ⟨i, h⟩ else 0, if h : j.val < m then f ⟨j.val, h⟩ else 0⁆) =
      ∑ i : Fin m, if i < j then ⁅f i, f j⁆ else 0 := by
    intro j; rw [← Finset.sum_filter (p := fun i : Fin m ↦ i < j)]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, Nat.lt_trans (Finset.mem_range.mp hi) j.isLt⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun i hi ↦ by
        have him : i < m := Nat.lt_trans (Finset.mem_range.mp hi) j.isLt
        rw [dite_eq_left him, dite_eq_left j.isLt])
  simp_rw [h1]; exact Finset.sum_comm

private lemma foldr_sub_foldl_cubic {B E : Type*} [CommRing B] [Ring E] [Module B E]
    [IsScalarTower B E E] [SMulCommClass B E E]
    (n : ℕ) (P Q : Fin (n + 1) → E) (ℏ : B) :
    Fin.foldr (n + 1) (fun i acc ↦ (1 + ℏ • P i + ℏ ^ 2 • Q i) * acc) 1 -
      Fin.foldl (n + 1) (fun acc i ↦ (1 + ℏ • P i + ℏ ^ 2 • Q i) * acc) 1 =
    ℏ ^ 2 • (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then ⁅P i, P j⁆ else 0) +
      ℏ ^ 3 • ∑ d ∈ Finset.range (2 * n),
        ℏ ^ d •
          (polySeq false (fun i ↦ if h : i < n + 1 then P ⟨i, h⟩ else 0)
            (fun i ↦ if h : i < n + 1 then Q ⟨i, h⟩ else 0) (n + 1) (3 + d) -
           polySeq true (fun i ↦ if h : i < n + 1 then P ⟨i, h⟩ else 0)
            (fun i ↦ if h : i < n + 1 then Q ⟨i, h⟩ else 0) (n + 1) (3 + d)) := by
  let P' : ℕ → E := fun i ↦ if h : i < n + 1 then P ⟨i, h⟩ else 0
  let Q' : ℕ → E := fun i ↦ if h : i < n + 1 then Q ⟨i, h⟩ else 0
  have hL : (fun k ↦ if h : k < n + 1 then 1 + ℏ • P ⟨k, h⟩ + ℏ ^ 2 • Q ⟨k, h⟩ else 1) =
      (fun k ↦ 1 + ℏ • P' k + ℏ ^ 2 • Q' k) := by
    ext k; dsimp only [P', Q']; split_ifs <;> simp
  rw [foldr_mul_eq_seqProd, foldl_mul_eq_seqProd, hL,
    seqProd_eq_sum_polySeq false P' Q' ℏ (n + 1), seqProd_eq_sum_polySeq true P' Q' ℏ (n + 1),
    show 2 * (n + 1) + 1 = 3 + 2 * n by omega, Finset.sum_range_add, Finset.sum_range_add]
  simp only [sum_range_three, polySeq_zero_deg, polySeq_one_deg, polySeq_two_deg]
  have htail : (∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq false P' Q' (n + 1) (3 + x)) -
      (∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq true P' Q' (n + 1) (3 + x)) =
      ℏ ^ 3 • ∑ d ∈ Finset.range (2 * n),
        ℏ ^ d • (polySeq false P' Q' (n + 1) (3 + d) - polySeq true P' Q' (n + 1) (3 + d)) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [← smul_sub, smul_smul, pow_add]
  have hhead :
      ((ℏ ^ 0 • (1 : E) + ℏ ^ 1 • pertS1 P' (n + 1) +
          ℏ ^ 2 • (pertS2 Q' (n + 1) + pert2 false P' (n + 1))) +
        ∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq false P' Q' (n + 1) (3 + x)) -
      ((ℏ ^ 0 • (1 : E) + ℏ ^ 1 • pertS1 P' (n + 1) +
          ℏ ^ 2 • (pertS2 Q' (n + 1) + pert2 true P' (n + 1))) +
        ∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq true P' Q' (n + 1) (3 + x)) =
      ℏ ^ 2 • (pert2 false P' (n + 1) - pert2 true P' (n + 1)) +
        ((∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq false P' Q' (n + 1) (3 + x)) -
         (∑ x ∈ Finset.range (2 * n), ℏ ^ (3 + x) • polySeq true P' Q' (n + 1) (3 + x))) := by
    simp only [smul_add, smul_sub]; abel
  rw [hhead, htail, pert2_sub_eq (n + 1) P]

end Perturbation

/-! ### Algebraic Perturbation Classical Limit Theorems -/

section AlgebraicLimit

/-- Canonical base-change isomorphism
$B \otimes_A (V^{\otimes m}) \simeq_B (B \otimes_A V)^{\otimes m}$. -/
noncomputable def baseChangePiTensorEquiv (A B : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    (V : Type*) [AddCommGroup V] [Module A V] :
    ∀ m : ℕ, B ⊗[A] (⨂[A] _ : Fin m, V) ≃ₗ[B] (⨂[B] _ : Fin m, B ⊗[A] V)
  | 0 =>
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (PiTensorProduct.isEmptyEquiv (Fin 0))).trans
      ((TensorProduct.AlgebraTensorModule.rid A B B).trans
        (PiTensorProduct.isEmptyEquiv (Fin 0)).symm)
  | m + 1 =>
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (PiTensorProduct.finConsEquiv A (fun _ : Fin (m + 1) ↦ V)).symm).trans
      ((TensorProduct.AlgebraTensorModule.distribBaseChange A B V (⨂[A] _ : Fin m, V)).trans
        ((TensorProduct.congr (LinearEquiv.refl B (B ⊗[A] V))
          (baseChangePiTensorEquiv A B V m)).trans
          (PiTensorProduct.finConsEquiv B (fun _ : Fin (m + 1) ↦ B ⊗[A] V))))

@[simp]
lemma baseChangePiTensorEquiv_tmul (A B : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    (V : Type*) [AddCommGroup V] [Module A V] :
    ∀ (m : ℕ) (b : B) (v : Fin m → V),
      baseChangePiTensorEquiv A B V m (b ⊗ₜ[A] (⨂ₜ[A] i, v i)) =
        b • (⨂ₜ[B] i, (1 : B) ⊗ₜ[A] v i)
  | 0, b, v => by
    simp only [baseChangePiTensorEquiv, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.AlgebraTensorModule.rid_tmul,
      PiTensorProduct.isEmptyEquiv_symm_apply, one_smul]
    congr 1; apply congrArg (PiTensorProduct.tprod B); exact Subsingleton.elim _ _
  | m + 1, b, v => by
    simp only [baseChangePiTensorEquiv, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.finConsEquiv_symm_tprod,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
      baseChangePiTensorEquiv_tmul A B V m (1 : B) (Fin.tail v), one_smul,
      PiTensorProduct.finConsEquiv_tmul]
    have hsmul : (Fin.cons (b ⊗ₜ[A] v 0) fun i ↦ (1 : B) ⊗ₜ[A] Fin.tail v i) =
        Function.update (fun i : Fin (m + 1) ↦ (1 : B) ⊗ₜ[A] v i) 0
          (b • ((1 : B) ⊗ₜ[A] v 0)) := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Function.update_self, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      · intro j; rw [Function.update_of_ne (Fin.succ_ne_zero j)]; rfl
    rw [hsmul, MultilinearMap.map_update_smul, Function.update_eq_self]; rfl

private lemma ext_baseChange_tprod (A B : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    (V : Type*) [AddCommGroup V] [Module A V] (m : ℕ)
    {M : Type*} [AddCommMonoid M] [Module B M]
    {L₁ L₂ : (⨂[B] _ : Fin m, B ⊗[A] V) →ₗ[B] M}
    (h : ∀ v : Fin m → V,
      L₁ (⨂ₜ[B] i, (1 : B) ⊗ₜ[A] v i) = L₂ (⨂ₜ[B] i, (1 : B) ⊗ₜ[A] v i)) :
    L₁ = L₂ := by
  let _ : Module A M := Module.compHom M (algebraMap A B)
  have _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ := (baseChangePiTensorEquiv A B V m).surjective z
  induction w using TensorProduct.inductionOn with
  | tmul b u =>
    rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      LinearEquiv.map_smul, map_smul, map_smul]
    congr 1
    let F : ((⨂[B] _ : Fin m, B ⊗[A] V) →ₗ[B] M) → (⨂[A] _ : Fin m, V) →ₗ[A] M := fun L ↦
      { toFun := fun x ↦ L (baseChangePiTensorEquiv A B V m ((1 : B) ⊗ₜ[A] x))
        map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
        map_smul' := fun a x ↦ by
          change L ((baseChangePiTensorEquiv A B V m) ((1 : B) ⊗ₜ[A] (a • x))) =
            a • L ((baseChangePiTensorEquiv A B V m) ((1 : B) ⊗ₜ[A] x))
          rw [TensorProduct.tmul_smul]
          change L ((baseChangePiTensorEquiv A B V m) (a • ((1 : B) ⊗ₜ[A] x))) =
            a • L ((baseChangePiTensorEquiv A B V m) ((1 : B) ⊗ₜ[A] x))
          rw [← IsScalarTower.algebraMap_smul B a ((1 : B) ⊗ₜ[A] x), LinearEquiv.map_smul,
            map_smul, IsScalarTower.algebraMap_smul] }
    have hF : F L₁ = F L₂ := by
      apply PiTensorProduct.ext; ext v
      simp only [F, LinearMap.compMultilinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
        baseChangePiTensorEquiv_tmul, one_smul]
      exact h v
    exact LinearMap.congr_fun hF u
  | add x y hx hy => simp only [map_add, hx, hy]

section BaseChange

variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]

/-- Base change of an $A$-linear endomorphism on $V^{\otimes m}$ to
$(B \otimes_A V)^{\otimes m}$. -/
noncomputable def baseChangeEnd (B : Type*) [CommRing B] [Algebra A B] {m : ℕ}
    (f : (⨂[A] _ : Fin m, V) →ₗ[A] (⨂[A] _ : Fin m, V)) :
    (⨂[B] _ : Fin m, B ⊗[A] V) →ₗ[B] (⨂[B] _ : Fin m, B ⊗[A] V) :=
  (baseChangePiTensorEquiv A B V m).toLinearMap ∘ₗ
    f.baseChange B ∘ₗ
    (baseChangePiTensorEquiv A B V m).symm.toLinearMap

lemma baseChangeEnd_def (B : Type*) [CommRing B] [Algebra A B] {m : ℕ}
    (f : (⨂[A] _ : Fin m, V) →ₗ[A] (⨂[A] _ : Fin m, V)) :
    baseChangeEnd B f =
      (baseChangePiTensorEquiv A B V m).toLinearMap ∘ₗ
        f.baseChange B ∘ₗ
        (baseChangePiTensorEquiv A B V m).symm.toLinearMap := by rfl

private lemma linearLegAction_baseChangeEnd (B : Type*) [CommRing B] [Algebra A B] (n : ℕ)
    (f : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) (i : Fin (n + 1)) :
    linearLegAction n (baseChangeEnd B f) i = baseChangeEnd B (linearLegAction n f i) := by
  apply ext_baseChange_tprod A B V (edgeCount n); intro v
  have h1 : baseChangeEnd B f (⨂ₜ[B] j, (1 : B) ⊗ₜ[A] v (mi n i j)) =
      baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] f (⨂ₜ[A] j, v (mi n i j))) := by
    have hv : (⨂ₜ[B] j, (1 : B) ⊗ₜ[A] v (mi n i j)) =
        baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] (⨂ₜ[A] j, v (mi n i j))) := by
      rw [baseChangePiTensorEquiv_tmul, one_smul]
    rw [hv, baseChangeEnd, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [(baseChangePiTensorEquiv A B V n).symm_apply_apply]
    rw [LinearMap.baseChange_tmul]
  have h2 : baseChangePiTensorEquiv A B V (edgeCount n)
        ((1 : B) ⊗ₜ[A] linearLegAction n f i (⨂ₜ[A] e', v e')) =
      baseChangeEnd B (linearLegAction n f i) (⨂ₜ[B] e, (1 : B) ⊗ₜ[A] v e) := by
    have hv : (⨂ₜ[B] e, (1 : B) ⊗ₜ[A] v e) =
        baseChangePiTensorEquiv A B V (edgeCount n) ((1 : B) ⊗ₜ[A] (⨂ₜ[A] e, v e)) := by
      rw [baseChangePiTensorEquiv_tmul, one_smul]
    rw [hv, baseChangeEnd, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [(baseChangePiTensorEquiv A B V (edgeCount n)).symm_apply_apply]
    rw [LinearMap.baseChange_tmul]
  rw [linearLegAction_tprod, h1, ← h2, linearLegAction_tprod]
  generalize f (⨂ₜ[A] j, v (mi n i j)) = w
  let L₁ : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[B] _ : Fin (edgeCount n), B ⊗[A] V) :=
    { toFun := fun u ↦ legInsert B (B ⊗[A] V) n i (fun e ↦ (1 : B) ⊗ₜ[A] v e)
        (baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] u))
      map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun a u ↦ by
        change legInsert B (B ⊗[A] V) n i (fun e ↦ (1 : B) ⊗ₜ[A] v e)
            (baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] (a • u))) =
          a • legInsert B (B ⊗[A] V) n i (fun e ↦ (1 : B) ⊗ₜ[A] v e)
            (baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] u))
        rw [TensorProduct.tmul_smul]
        change legInsert B (B ⊗[A] V) n i (fun e ↦ (1 : B) ⊗ₜ[A] v e)
            (baseChangePiTensorEquiv A B V n (a • ((1 : B) ⊗ₜ[A] u))) =
          a • legInsert B (B ⊗[A] V) n i (fun e ↦ (1 : B) ⊗ₜ[A] v e)
            (baseChangePiTensorEquiv A B V n ((1 : B) ⊗ₜ[A] u))
        rw [← IsScalarTower.algebraMap_smul B a ((1 : B) ⊗ₜ[A] u), LinearEquiv.map_smul,
          map_smul, IsScalarTower.algebraMap_smul] }
  let L₂ : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[B] _ : Fin (edgeCount n), B ⊗[A] V) :=
    { toFun := fun u ↦ baseChangePiTensorEquiv A B V (edgeCount n)
        ((1 : B) ⊗ₜ[A] legInsert A V n i v u)
      map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun a u ↦ by
        change baseChangePiTensorEquiv A B V (edgeCount n)
            ((1 : B) ⊗ₜ[A] (legInsert A V n i v (a • u))) =
          a • baseChangePiTensorEquiv A B V (edgeCount n)
            ((1 : B) ⊗ₜ[A] (legInsert A V n i v u))
        rw [map_smul, TensorProduct.tmul_smul]
        change baseChangePiTensorEquiv A B V (edgeCount n)
            (a • ((1 : B) ⊗ₜ[A] (legInsert A V n i v u))) =
          a • baseChangePiTensorEquiv A B V (edgeCount n)
            ((1 : B) ⊗ₜ[A] (legInsert A V n i v u))
        rw [← IsScalarTower.algebraMap_smul B a ((1 : B) ⊗ₜ[A] (legInsert A V n i v u)),
          LinearEquiv.map_smul, IsScalarTower.algebraMap_smul] }
  have hL : L₁ = L₂ := by
    apply PiTensorProduct.ext; ext u
    simp only [L₁, L₂, LinearMap.compMultilinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
      baseChangePiTensorEquiv_tmul, one_smul, legInsert_tprod]
    congr 1; ext e; cases miSlot n i e <;> rfl
  exact LinearMap.congr_fun hL w

private lemma classicalSum_baseChangeEnd (B : Type*) [CommRing B] [Algebra A B] (n : ℕ)
    (r : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i < j then
        ⁅linearLegAction n (baseChangeEnd B r) i, linearLegAction n (baseChangeEnd B r) j⁆
      else 0) =
      baseChangeEnd B
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0) := by
  have hadd : ∀ f g : (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A]
      (⨂[A] _ : Fin (edgeCount n), V),
      baseChangeEnd B (f + g) = baseChangeEnd B f + baseChangeEnd B g := by
    intro f g; refine LinearMap.ext fun x ↦ ?_; simp [baseChangeEnd, LinearMap.baseChange_add]
  have hmap : ∀ (s : Finset (Fin (n + 1)))
      (g : Fin (n + 1) → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A]
        (⨂[A] _ : Fin (edgeCount n), V)),
      baseChangeEnd B (∑ i ∈ s, g i) = ∑ i ∈ s, baseChangeEnd B (g i) := by
    intro s g; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; refine LinearMap.ext fun x ↦ ?_; simp [baseChangeEnd]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [hmap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hmap]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, linearLegAction_baseChangeEnd,
      linearLegAction_baseChangeEnd, Ring.lie_def, Ring.lie_def]
    refine LinearMap.ext fun x ↦ ?_
    change (baseChangeEnd B (linearLegAction n r i) ∘ₗ
      baseChangeEnd B (linearLegAction n r j) -
      baseChangeEnd B (linearLegAction n r j) ∘ₗ
      baseChangeEnd B (linearLegAction n r i)) x =
      baseChangeEnd B (linearLegAction n r i ∘ₗ linearLegAction n r j -
        linearLegAction n r j ∘ₗ linearLegAction n r i) x
    simp only [baseChangeEnd, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearEquiv.symm_apply_apply]
    simp [map_sub]
  · simp only [hij, ↓reduceIte]; refine LinearMap.ext fun x ↦ ?_; simp [baseChangeEnd]

private lemma isClassicalSolution_of_perturbation_aux {n : ℕ}
    (B : Type*) [CommRing B] [Algebra A B] (ℏ : B)
    (φ : B →ₗ[A] A) (h2 : φ (ℏ ^ 2) = 1) (h3 : ∀ b : B, φ (ℏ ^ 3 * b) = 0)
    (r s : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (hSol : IsLinearSolution n
      (LinearMap.id + ℏ • baseChangeEnd B r + ℏ ^ 2 • baseChangeEnd B s)) :
    IsClassicalSolution n r := by
  rw [isLinearSolution_iff] at hSol
  have hsub : linearForwardProduct n
      (LinearMap.id + ℏ • baseChangeEnd B r + ℏ ^ 2 • baseChangeEnd B s) -
      linearBackwardProduct n
      (LinearMap.id + ℏ • baseChangeEnd B r + ℏ ^ 2 • baseChangeEnd B s) = 0 :=
    sub_eq_zero.mpr hSol
  have hleg : ∀ i : Fin (n + 1),
      linearLegAction n (LinearMap.id + ℏ • baseChangeEnd B r + ℏ ^ 2 • baseChangeEnd B s) i =
        LinearMap.id + ℏ • linearLegAction n (baseChangeEnd B r) i +
          ℏ ^ 2 • linearLegAction n (baseChangeEnd B s) i := by
    intro i; rw [linearLegAction_add, linearLegAction_add, linearLegAction_id,
      linearLegAction_smul, linearLegAction_smul]
  rw [linearForwardProduct_def, linearBackwardProduct_def] at hsub
  simp only [hleg] at hsub
  change Fin.foldr (n + 1) (fun i acc ↦
    (1 + ℏ • linearLegAction n (baseChangeEnd B r) i +
      ℏ ^ 2 • linearLegAction n (baseChangeEnd B s) i) * acc) 1 -
    Fin.foldl (n + 1) (fun acc i ↦
      (1 + ℏ • linearLegAction n (baseChangeEnd B r) i +
        ℏ ^ 2 • linearLegAction n (baseChangeEnd B s) i) * acc) 1 = 0 at hsub
  rw [foldr_sub_foldl_cubic, classicalSum_baseChangeEnd] at hsub
  let W := ⨂[A] _ : Fin (edgeCount n), V
  let C : W →ₗ[A] W := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0
  let R_rem := ∑ d ∈ Finset.range (2 * n), ℏ ^ d •
    (polySeq false
      (fun i ↦ if h : i < n + 1 then linearLegAction n (baseChangeEnd B r) ⟨i, h⟩ else 0)
      (fun i ↦ if h : i < n + 1 then linearLegAction n (baseChangeEnd B s) ⟨i, h⟩ else 0)
      (n + 1) (3 + d) -
     polySeq true
      (fun i ↦ if h : i < n + 1 then linearLegAction n (baseChangeEnd B r) ⟨i, h⟩ else 0)
      (fun i ↦ if h : i < n + 1 then linearLegAction n (baseChangeEnd B s) ⟨i, h⟩ else 0)
      (n + 1) (3 + d))
  have heq : ℏ ^ 2 • C.baseChange B + ℏ ^ 3 •
      ((baseChangePiTensorEquiv A B V (edgeCount n)).symm.toLinearMap ∘ₗ
        R_rem ∘ₗ (baseChangePiTensorEquiv A B V (edgeCount n)).toLinearMap) = 0 := by
    have hconj := congrArg
      (fun T ↦ (baseChangePiTensorEquiv A B V (edgeCount n)).symm.toLinearMap ∘ₗ
        T ∘ₗ (baseChangePiTensorEquiv A B V (edgeCount n)).toLinearMap) hsub
    refine LinearMap.ext fun z ↦ ?_
    have hz := LinearMap.congr_fun hconj z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, map_zero] at hz
    have hz' : (baseChangePiTensorEquiv A B V (edgeCount n)).symm
        (ℏ ^ 2 • baseChangeEnd B C ((baseChangePiTensorEquiv A B V (edgeCount n)) z) +
          ℏ ^ 3 • R_rem ((baseChangePiTensorEquiv A B V (edgeCount n)) z)) = 0 := by
      simpa [C, R_rem] using hz
    rw [map_add, map_smul, map_smul] at hz'
    have hC' : (baseChangePiTensorEquiv A B V (edgeCount n)).symm
        (baseChangeEnd B C ((baseChangePiTensorEquiv A B V (edgeCount n)) z)) =
        (C.baseChange B) z := by
      simp [baseChangeEnd]
    rw [hC'] at hz'
    exact hz'
  rw [isClassicalSolution_def]; change C = 0; refine LinearMap.ext fun w ↦ ?_
  have hw := LinearMap.congr_fun heq ((1 : B) ⊗ₜ[A] w)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.zero_apply] at hw
  have hvanish : ∀ z : B ⊗[A] W, (φ.rTensor W) ((ℏ ^ 3) • z) = 0 := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul b u =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, h3 b,
        TensorProduct.zero_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp only [smul_add, map_add, hz₁, hz₂, add_zero]
  have hmap := congrArg ((TensorProduct.lid A W).toLinearMap ∘ₗ φ.rTensor W) hw
  simp only [LinearMap.comp_apply, map_add, LinearMap.rTensor_tmul, h2,
    hvanish, add_zero, map_zero] at hmap
  simpa using hmap

/-- **Algebraic classical limit over $A[\hbar]/(\hbar^3)$**: if
$R(\hbar) = \mathrm{id} + \hbar r + \hbar^2 s$ over $A[\hbar]/(\hbar^3)$ satisfies the linear
$n$-SE, then $r$ satisfies the classical $n$-SE. -/
theorem isClassicalSolution_of_truncated_polynomial_perturbation {n : ℕ}
    (r s : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (hSol : IsLinearSolution n
      (LinearMap.id +
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial A) ^ 3}) Polynomial.X) •
          baseChangeEnd (Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ 3}) r +
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial A) ^ 3}) Polynomial.X) ^ 2 •
          baseChangeEnd (Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ 3}) s)) :
    IsClassicalSolution n r := by
  let I : Ideal (Polynomial A) := Ideal.span {(Polynomial.X : Polynomial A) ^ 3}
  let B := Polynomial A ⧸ I
  let ℏ : B := Ideal.Quotient.mk I Polynomial.X
  let p : Submodule A (Polynomial A) := I.restrictScalars A
  have hker : p ≤ LinearMap.ker (Polynomial.lcoeff A 2) := by
    intro f hf; rw [LinearMap.mem_ker, Polynomial.lcoeff_apply]
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [Polynomial.coeff_X_pow_mul']; simp
  let φ₀ : (Polynomial A ⧸ p) →ₗ[A] A := p.liftQ (Polynomial.lcoeff A 2) hker
  let eQ : B ≃ₗ[A] (Polynomial A ⧸ p) :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : B →ₗ[A] A := φ₀ ∘ₗ eQ.toLinearMap
  have h2 : φ (ℏ ^ 2) = 1 := by
    change φ₀ (Submodule.Quotient.mk (Polynomial.X ^ 2)) = 1
    rw [Submodule.liftQ_apply, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]; simp
  have h3 : ∀ b : B, φ (ℏ ^ 3 * b) = 0 := by
    intro b
    have hcube : ℏ ^ 3 = 0 := by
      change (Ideal.Quotient.mk I Polynomial.X) ^ 3 = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
    rw [hcube, zero_mul, map_zero]
  exact isClassicalSolution_of_perturbation_aux B ℏ φ h2 h3 r s hSol

/-- **Algebraic polynomial classical limit**: if
$R(X) = \mathrm{id} + X r + X^2 s$ over $A[X]$ satisfies the linear $n$-SE, then $r$ satisfies the
classical $n$-SE. -/
theorem isClassicalSolution_of_quadratic_perturbation {n : ℕ}
    (r s : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (hSol : IsLinearSolution n
      ((LinearMap.id :
          (⨂[Polynomial A] _ : Fin n, Polynomial A ⊗[A] V) →ₗ[Polynomial A] _) +
        (Polynomial.X : Polynomial A) • baseChangeEnd (Polynomial A) r +
        (Polynomial.X : Polynomial A) ^ 2 • baseChangeEnd (Polynomial A) s)) :
    IsClassicalSolution n r := by
  have h2 : Polynomial.lcoeff A 2 (Polynomial.X ^ 2) = 1 := by simp [Polynomial.coeff_X_pow]
  have h3 : ∀ b : Polynomial A, Polynomial.lcoeff A 2 (Polynomial.X ^ 3 * b) = 0 := by
    intro b; rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul']; simp
  exact isClassicalSolution_of_perturbation_aux (Polynomial A) Polynomial.X
    (Polynomial.lcoeff A 2) h2 h3 r s hSol

end BaseChange

/-- **Parameter-family algebraic classical limit**: over an infinite integral domain $A$ acting
torsion-freely on $V^{\otimes \mathrm{edgeCount}(n)}$, if
$\mathrm{id} + \hbar r + \hbar^2 s$ is a linear solution of the $n$-SE for all $\hbar \in A$, then
$r$ satisfies the classical $n$-SE. -/
theorem isClassicalSolution_of_forall_quadratic_perturbation
    {A : Type*} [CommRing A] [IsDomain A] [Infinite A]
    {V : Type*} [AddCommGroup V] [Module A V] {n : ℕ}
    [NoZeroSMulDivisors A (⨂[A] _ : Fin (edgeCount n), V)]
    (r s : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (hSol : ∀ ℏ : A, IsLinearSolution n (LinearMap.id + ℏ • r + ℏ ^ 2 • s)) :
    IsClassicalSolution n r := by
  let P : ℕ → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
    fun i ↦ if h : i < n + 1 then linearLegAction n r ⟨i, h⟩ else 0
  let Q : ℕ → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
    fun i ↦ if h : i < n + 1 then linearLegAction n s ⟨i, h⟩ else 0
  let M := 2 * (n + 1) + 1
  let D : Fin M → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
    fun d ↦ polySeq false P Q (n + 1) d.val - polySeq true P Q (n + 1) d.val
  have hvan : ∀ ℏ : A, ∑ d : Fin M, ℏ ^ d.val • D d = 0 := by
    intro ℏ
    have hS := sub_eq_zero.mpr (isLinearSolution_iff _ _ |>.mp (hSol ℏ))
    have hleg : ∀ i : Fin (n + 1),
        linearLegAction n (LinearMap.id + ℏ • r + ℏ ^ 2 • s) i =
          LinearMap.id + ℏ • linearLegAction n r i + ℏ ^ 2 • linearLegAction n s i := by
      intro i; rw [linearLegAction_add, linearLegAction_add, linearLegAction_id,
        linearLegAction_smul, linearLegAction_smul]
    rw [linearForwardProduct_def, linearBackwardProduct_def] at hS
    simp only [hleg] at hS
    change Fin.foldr (n + 1) (fun i acc ↦
      (1 + ℏ • linearLegAction n r i + ℏ ^ 2 • linearLegAction n s i) * acc) 1 -
      Fin.foldl (n + 1) (fun acc i ↦
        (1 + ℏ • linearLegAction n r i + ℏ ^ 2 • linearLegAction n s i) * acc) 1 = 0 at hS
    have hL : (fun k ↦ if h : k < n + 1 then
        (1 : (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V)) +
          ℏ • linearLegAction n r ⟨k, h⟩ + ℏ ^ 2 • linearLegAction n s ⟨k, h⟩
        else 1) = (fun k ↦ 1 + ℏ • P k + ℏ ^ 2 • Q k) := by
      ext k; by_cases hk : k < n + 1
      · rw [dite_eq_left hk]; dsimp only [P, Q]; rw [dite_eq_left hk, dite_eq_left hk]
      · rw [dite_eq_right hk]; dsimp only [P, Q]; rw [dite_eq_right hk, dite_eq_right hk]; simp
    rw [foldr_mul_eq_seqProd, foldl_mul_eq_seqProd, hL,
      seqProd_eq_sum_polySeq false P Q ℏ (n + 1), seqProd_eq_sum_polySeq true P Q ℏ (n + 1),
      ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range] at hS
    simpa [D, smul_sub] using hS
  let c : Fin M → A := fun i ↦ Infinite.natEmbedding A i.val
  have hc : Function.Injective c := (Infinite.natEmbedding A).injective.comp Fin.val_injective
  let Vmat : Matrix (Fin M) (Fin M) A := Matrix.vandermonde c
  let k₂ : Fin M := ⟨2, by omega⟩
  have hdet_mul : Vmat.det • D k₂ = 0 := by
    calc
      Vmat.det • D k₂ = ∑ d : Fin M, (Vmat.det • (1 : Matrix (Fin M) (Fin M) A) k₂ d) • D d := by
        simp [Matrix.one_apply]
      _ = ∑ d : Fin M, (∑ i : Fin M, Vmat.adjugate k₂ i * Vmat i d) • D d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd := congr_fun (congr_fun (Matrix.adjugate_mul Vmat) k₂) d
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢; rw [hd]
      _ = ∑ i : Fin M, Vmat.adjugate k₂ i • ∑ d : Fin M, (c i) ^ d.val • D d := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, Vmat, Matrix.vandermonde_apply]
        exact Finset.sum_comm
      _ = 0 := by simp [hvan]
  have hdet_ne : Vmat.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hc
  have hD2 : D k₂ = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun hdet_mul x
    rw [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_zero] at hx
    exact hx.resolve_left hdet_ne
  have hD2_eq : D k₂ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i < j then ⁅linearLegAction n r i, linearLegAction n r j⁆ else 0 := by
    dsimp only [D, k₂]
    rw [polySeq_two_deg, polySeq_two_deg, add_sub_add_left_eq_sub,
      pert2_sub_eq (n + 1) (fun i ↦ linearLegAction n r i)]
  rw [isClassicalSolution_def, ← hD2_eq, hD2]

end AlgebraicLimit

/-! ### Analytic Normed-Space Classical Limit -/

section AnalyticLimit

open scoped Topology

private lemma exists_finSum_smul_tprod {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (z : ⨂[ℝ] _ : Fin N, V) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (v : Fin k → Fin N → V),
      z = ∑ m : Fin k, c m • ⨂ₜ[ℝ] i, v m i := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f => exact ⟨1, fun _ ↦ r, fun _ ↦ f, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, c₁, v₁, rfl⟩ := hx; obtain ⟨k₂, c₂, v₂, rfl⟩ := hy
    refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;>
      simp [Fin.append_left, Fin.append_right]

private lemma eq_zero_of_norm_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {z : ⨂[ℝ] _ : Fin N, V} (hz : ‖z‖ = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨k, c, v, rfl⟩ := exists_finSum_smul_tprod z
  let S : Set V := Set.range (fun p : Fin k × Fin N ↦ v p.1 p.2)
  let V₀ : Submodule ℝ V := Submodule.span ℝ S
  have hfin : FiniteDimensional ℝ V₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let v₀ : Fin k → Fin N → V₀ := fun m i ↦ ⟨v m i, Submodule.subset_span ⟨(m, i), rfl⟩⟩
  let z₀ : ⨂[ℝ] _ : Fin N, V₀ := ∑ m : Fin k, c m • ⨂ₜ[ℝ] i, v₀ m i
  have hz₀_ne : z₀ ≠ 0 := by
    intro hzero
    have hmap := congrArg (PiTensorProduct.map (fun _ : Fin N ↦ V₀.subtype)) hzero
    simp only [z₀, map_sum, map_smul, PiTensorProduct.map_tprod, Submodule.coe_subtype,
      v₀, map_zero] at hmap
    exact hz0 hmap
  let b := Module.finBasis ℝ V₀
  let B := Basis.piTensorProduct (fun _ : Fin N ↦ b)
  have hrepr : B.repr z₀ ≠ 0 := fun h ↦ hz₀_ne (B.repr.injective (by simpa using h))
  obtain ⟨p, hp⟩ := DFunLike.ne_iff.mp hrepr
  choose g hg using fun i : Fin N ↦
    exists_extension_norm_eq V₀ ⟨b.coord (p i), (b.coord (p i)).continuous_of_finiteDimensional⟩
  let φ₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin N ↦ V) ℝ :=
    { toFun := fun u ↦ ∏ i : Fin N, g i (u i)
      map_update_add' := fun u j x y ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, map_add, add_mul]
        congr 1 <;> congr 1 <;> refine Finset.prod_congr rfl fun i hi ↦ ?_ <;>
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
            Function.update_of_ne (Finset.mem_erase.mp hi).1]
      map_update_smul' := fun u j r x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]
        congr 2; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
          Function.update_of_ne (Finset.mem_erase.mp hi).1] }
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ V) ℝ :=
    MultilinearMap.mkContinuous φ₀ (∏ i : Fin N, ‖g i‖) fun u ↦ by
      change |∏ i : Fin N, g i (u i)| ≤ (∏ i : Fin N, ‖g i‖) * ∏ i : Fin N, ‖u i‖
      rw [Finset.abs_prod]
      have hprod_le : ∀ s : Finset (Fin N),
          (∏ i ∈ s, |g i (u i)|) ≤ (∏ i ∈ s, ‖g i‖) * ∏ i ∈ s, ‖u i‖ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
          calc |g i (u i)| * ∏ j ∈ s, |g j (u j)|
              ≤ (‖g i‖ * ‖u i‖) * ((∏ j ∈ s, ‖g j‖) * ∏ j ∈ s, ‖u j‖) :=
                mul_le_mul ((g i).le_opNorm (u i)) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (‖g i‖ * ∏ j ∈ s, ‖g j‖) * (‖u i‖ * ∏ j ∈ s, ‖u j‖) := by ring
      exact hprod_le Finset.univ
  have hz₀_repr : B.repr z₀ = ∑ m : Fin k, c m • B.repr (⨂ₜ[ℝ] i, v₀ m i) := by
    simp [z₀]
  have heval : PiTensorProduct.lift Φ.toMultilinearMap (∑ m : Fin k, c m • ⨂ₜ[ℝ] i, v m i) =
      B.repr z₀ p := by
    rw [hz₀_repr, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, map_sum, map_smul, PiTensorProduct.lift.tprod,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (c m * ·) ?_
    change (∏ i : Fin N, g i (v m i)) = B.repr (⨂ₜ[ℝ] i, v₀ m i) p
    rw [Basis.piTensorProduct_repr_tprod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (hg i).1 (v₀ m i)
  have hle := PiTensorProduct.norm_eval_le_projectiveSeminorm Φ
    (∑ m : Fin k, c m • ⨂ₜ[ℝ] i, v m i)
  rw [hz, mul_zero, norm_le_zero_iff, heval] at hle
  exact hp hle

private noncomputable def linearLegActionL {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (T : (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V)) (i : Fin (n + 1)) :
    (⨂[ℝ] _ : Fin (edgeCount n), V) →L[ℝ] (⨂[ℝ] _ : Fin (edgeCount n), V) :=
  PiTensorProduct.liftIsometry ℝ (fun _ : Fin (edgeCount n) ↦ V)
      (⨂[ℝ] _ : Fin (edgeCount n), V)
    (MultilinearMap.mkContinuous
      ((linearLegAction n T.toLinearMap i).compMultilinearMap (PiTensorProduct.tprod ℝ))
      ‖T‖
      (fun v ↦ by
        simp only [LinearMap.compMultilinearMap_apply, linearLegAction_tprod]
        let ψ₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ V)
            (⨂[ℝ] _ : Fin (edgeCount n), V) :=
          (legInsert ℝ V n i v).compMultilinearMap (PiTensorProduct.tprod ℝ)
        let Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V)
            (⨂[ℝ] _ : Fin (edgeCount n), V) :=
          MultilinearMap.mkContinuous ψ₀ (∏ c : rowCompl n i, ‖v c.1‖) fun u ↦ by
            simp only [ψ₀, LinearMap.compMultilinearMap_apply, legInsert_tprod]
            refine (PiTensorProduct.projectiveSeminorm_tprod_le _).trans_eq ?_
            rw [Fintype.prod_equiv (rowSumEquiv n i).symm _
              (fun s ↦ ‖match s with | Sum.inl j => u j | Sum.inr c => v c.1‖)
              (fun e ↦ by
                rcases s : (rowSumEquiv n i).symm e with j | c
                · have he := (rowSumEquiv n i).symm_apply_eq.mp s
                  rw [rowSumEquiv_apply_inl] at he; subst he
                  change ‖match miSlot n i (mi n i j) with | some j => u j | none => v _‖ = ‖u j‖
                  rw [miSlot_mi]
                · have he := (rowSumEquiv n i).symm_apply_eq.mp s
                  rw [rowSumEquiv_apply_inr] at he; subst he
                  change ‖match miSlot n i c.1 with | some j => u j | none => v c.1‖ = ‖v c.1‖
                  rw [c.2]),
              Fintype.prod_sum_type, mul_comm]
        have hΨlift : PiTensorProduct.lift Ψ.toMultilinearMap = legInsert ℝ V n i v :=
          PiTensorProduct.lift.apply_symm_apply (legInsert ℝ V n i v)
        have hΨnorm : ‖Ψ‖ ≤ ∏ c : rowCompl n i, ‖v c.1‖ :=
          MultilinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _
        rw [← hΨlift]
        refine (PiTensorProduct.norm_eval_le_projectiveSeminorm Ψ _).trans ?_
        calc ‖Ψ‖ * ‖T (⨂ₜ[ℝ] j, v (mi n i j))‖
            ≤ (∏ c : rowCompl n i, ‖v c.1‖) * (‖T‖ * ‖⨂ₜ[ℝ] j, v (mi n i j)‖) := by
              gcongr; exact T.le_opNorm _
          _ ≤ (∏ c : rowCompl n i, ‖v c.1‖) * (‖T‖ * ∏ j : Fin n, ‖v (mi n i j)‖) := by
              gcongr; exact PiTensorProduct.projectiveSeminorm_tprod_le _
          _ = ‖T‖ * ((∏ j : Fin n, ‖v (mi n i j)‖) * (∏ c : rowCompl n i, ‖v c.1‖)) := by ring
          _ = ‖T‖ * ∏ e : Fin (edgeCount n), ‖v e‖ := by
              congr 1
              rw [Fintype.prod_equiv (rowSumEquiv n i).symm (fun e ↦ ‖v e‖)
                (fun s ↦ ‖match s with | Sum.inl j => v (mi n i j) | Sum.inr c => v c.1‖)
                (fun e ↦ by
                  rcases s : (rowSumEquiv n i).symm e with j | c
                  · have he := (rowSumEquiv n i).symm_apply_eq.mp s
                    rw [rowSumEquiv_apply_inl] at he; subst he; rfl
                  · have he := (rowSumEquiv n i).symm_apply_eq.mp s
                    rw [rowSumEquiv_apply_inr] at he; subst he; rfl),
                Fintype.prod_sum_type]))

private lemma linearLegActionL_toLinearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (T : (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V)) (i : Fin (n + 1)) :
    (linearLegActionL n T i).toLinearMap = linearLegAction n T.toLinearMap i := by
  apply PiTensorProduct.ext; ext v; simp [linearLegActionL]

private lemma norm_linearLegActionL_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (T : (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V)) (i : Fin (n + 1)) :
    ‖linearLegActionL n T i‖ ≤ ‖T‖ := by
  rw [linearLegActionL, LinearIsometryEquiv.norm_map]
  exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private lemma eventually_norm_le_polySeq {E : Type*} [SeminormedRing E]
    (hone : ‖(1 : E)‖ ≤ 1) (bwd : Bool) (P Q : ℝ → ℕ → E)
    (hP : ∀ i, ∃ C, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖P ℏ i‖ ≤ C)
    (hQ : ∀ i, ∃ C, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖Q ℏ i‖ ≤ C) :
    ∀ k d, ∃ M, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖polySeq bwd (P ℏ) (Q ℏ) k d‖ ≤ M := by
  have hdir : ∀ a b : E, ‖dirMul bwd a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    cases bwd <;> simp only [dirMul, Bool.false_eq_true, ↓reduceIte]
    · exact norm_mul_le a b
    · exact (norm_mul_le b a).trans_eq (mul_comm _ _)
  intro k; induction k with
  | zero =>
    intro d; refine ⟨1, Filter.Eventually.of_forall fun _ ↦ ?_⟩
    rw [polySeq]; split_ifs
    · exact hone
    · rw [norm_zero]; exact zero_le_one
  | succ k ih =>
    intro d
    obtain ⟨M₀, hM₀⟩ := ih d; obtain ⟨M₁, hM₁⟩ := ih (d - 1); obtain ⟨M₂, hM₂⟩ := ih (d - 2)
    obtain ⟨CP, hCP⟩ := hP k; obtain ⟨CQ, hCQ⟩ := hQ k
    refine ⟨max M₀ 0 + max M₁ 0 * max CP 0 + max M₂ 0 * max CQ 0, ?_⟩
    filter_upwards [hM₀, hM₁, hM₂, hCP, hCQ] with ℏ h0 h1 h2 hp hq
    rw [polySeq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (h0.trans (le_max_left _ _)) ?_)) ?_)
    · split_ifs
      · exact (hdir _ _).trans (mul_le_mul (h1.trans (le_max_left _ _))
          (hp.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      · rw [norm_zero]; positivity
    · split_ifs
      · exact (hdir _ _).trans (mul_le_mul (h2.trans (le_max_left _ _))
          (hq.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      · rw [norm_zero]; positivity

/-- **Analytic normed-space classical limit**: if $V$ is a real normed space and
$R(\hbar) : V^{\otimes n} \to V^{\otimes n}$ is a family of bounded linear operators satisfying the
linear $n$-SE for $\hbar \neq 0$ near $0$ with $\|R(\hbar) - (\mathrm{id} + \hbar r)\| = O(\hbar^2)$
as $\hbar \to 0$, then $r$ satisfies the classical $n$-SE. -/
theorem isClassicalSolution_of_tendsto_linearSolution
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (R : ℝ → (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V))
    (r : (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V))
    (hSol : ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), IsLinearSolution n (R ℏ).toLinearMap)
    (hBigO : (fun ℏ : ℝ ↦ R ℏ - (ContinuousLinearMap.id ℝ _ + ℏ • r))
      =O[𝓝 (0 : ℝ)] (fun ℏ : ℝ ↦ ℏ ^ 2)) :
    IsClassicalSolution n r.toLinearMap := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hBigO
  let C := max c 0
  let S : ℝ → (⨂[ℝ] _ : Fin n, V) →L[ℝ] (⨂[ℝ] _ : Fin n, V) :=
    fun ℏ ↦ (ℏ ^ 2)⁻¹ • (R ℏ - (ContinuousLinearMap.id ℝ _ + ℏ • r))
  have hS_bound : ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖S ℏ‖ ≤ C := by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ℏ hle hne
    have hne' : ℏ ≠ 0 := hne
    have hpos : 0 < ‖ℏ ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hne')
    dsimp only [S]; rw [norm_smul, norm_inv]
    calc ‖ℏ ^ 2‖⁻¹ * ‖R ℏ - (ContinuousLinearMap.id ℝ _ + ℏ • r)‖
        ≤ ‖ℏ ^ 2‖⁻¹ * (c * ‖ℏ ^ 2‖) := by gcongr
      _ ≤ ‖ℏ ^ 2‖⁻¹ * (C * ‖ℏ ^ 2‖) := by gcongr; exact le_max_left c 0
      _ = C := by rw [mul_comm C, inv_mul_cancel_left₀ (ne_of_gt hpos)]
  let E := (⨂[ℝ] _ : Fin (edgeCount n), V) →L[ℝ] (⨂[ℝ] _ : Fin (edgeCount n), V)
  let P : ℝ → ℕ → E := fun _ i ↦ if h : i < n + 1 then linearLegActionL n r ⟨i, h⟩ else 0
  let Q : ℝ → ℕ → E := fun ℏ i ↦ if h : i < n + 1 then linearLegActionL n (S ℏ) ⟨i, h⟩ else 0
  have hP_bdd : ∀ i, ∃ M, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖P ℏ i‖ ≤ M := fun i ↦ by
    by_cases hi : i < n + 1
    · exact ⟨‖r‖, Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [P]; rw [dite_eq_left hi]; exact norm_linearLegActionL_le n r ⟨i, hi⟩⟩
    · exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [P]; rw [dite_eq_right hi, norm_zero]⟩
  have hQ_bdd : ∀ i, ∃ M, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖Q ℏ i‖ ≤ M := fun i ↦ by
    by_cases hi : i < n + 1
    · refine ⟨C, ?_⟩
      filter_upwards [hS_bound] with ℏ hS
      dsimp only [Q]; rw [dite_eq_left hi]
      exact (norm_linearLegActionL_le n (S ℏ) ⟨i, hi⟩).trans hS
    · exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Q]; rw [dite_eq_right hi, norm_zero]⟩
  have hpolyF :=
    eventually_norm_le_polySeq ContinuousLinearMap.norm_id_le false P Q hP_bdd hQ_bdd (n + 1)
  have hpolyB :=
    eventually_norm_le_polySeq ContinuousLinearMap.norm_id_le true P Q hP_bdd hQ_bdd (n + 1)
  let rem : ℝ → E := fun ℏ ↦ ∑ d ∈ Finset.range (2 * n),
    ℏ ^ d • (polySeq false (P ℏ) (Q ℏ) (n + 1) (3 + d) -
      polySeq true (P ℏ) (Q ℏ) (n + 1) (3 + d))
  have hsmall : ∀ᶠ ℏ : ℝ in 𝓝[≠] (0 : ℝ), ‖ℏ‖ ≤ 1 := by
    have ht : Filter.Tendsto (fun ℏ : ℝ ↦ ‖ℏ‖) (𝓝[≠] 0) (𝓝 ‖(0 : ℝ)‖) :=
      continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [norm_zero] at ht
    exact ((tendsto_order.1 ht).2 1 zero_lt_one).mono fun _ h ↦ le_of_lt h
  have hrem_bdd : ∃ M : ℝ, ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖rem ℏ‖ ≤ M := by
    choose Mf hMf using fun d ↦ hpolyF (3 + d)
    choose Mb hMb using fun d ↦ hpolyB (3 + d)
    have hall : ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ),
        ∀ d ∈ Finset.range (2 * n),
          ‖polySeq false (P ℏ) (Q ℏ) (n + 1) (3 + d)‖ ≤ Mf d ∧
          ‖polySeq true (P ℏ) (Q ℏ) (n + 1) (3 + d)‖ ≤ Mb d :=
      (Finset.eventually_all (Finset.range (2 * n))).mpr fun d _ ↦ (hMf d).and (hMb d)
    refine ⟨∑ d ∈ Finset.range (2 * n), (max (Mf d) 0 + max (Mb d) 0), ?_⟩
    filter_upwards [hall, hsmall] with ℏ hd h1
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hmem ↦ ?_)
    rw [norm_smul, norm_pow]
    have hpow : ‖ℏ‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg ℏ) h1
    have hsub : ‖polySeq false (P ℏ) (Q ℏ) (n + 1) (3 + d) -
        polySeq true (P ℏ) (Q ℏ) (n + 1) (3 + d)‖ ≤ max (Mf d) 0 + max (Mb d) 0 :=
      (norm_sub_le _ _).trans (add_le_add ((hd d hmem).1.trans (le_max_left _ _))
        ((hd d hmem).2.trans (le_max_left _ _)))
    calc ‖ℏ‖ ^ d * ‖polySeq false (P ℏ) (Q ℏ) (n + 1) (3 + d) -
          polySeq true (P ℏ) (Q ℏ) (n + 1) (3 + d)‖
        ≤ 1 * (max (Mf d) 0 + max (Mb d) 0) :=
          mul_le_mul hpow hsub (norm_nonneg _) zero_le_one
      _ = max (Mf d) 0 + max (Mb d) 0 := one_mul _
  obtain ⟨M, hM⟩ := hrem_bdd
  let C_op : E := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then ⁅linearLegActionL n r i, linearLegActionL n r j⁆ else 0
  have hnorm_le : ∀ᶠ ℏ in 𝓝[≠] (0 : ℝ), ‖C_op‖ ≤ ‖ℏ‖ * M := by
    filter_upwards [hSol, hM, self_mem_nhdsWithin] with ℏ hSolℏ hremℏ hne
    have hne' : ℏ ≠ 0 := hne
    have hR : R ℏ = ContinuousLinearMap.id ℝ _ + ℏ • r + ℏ ^ 2 • S ℏ := by
      simp only [S, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hne'), one_smul]; abel
    have hleg : ∀ i : Fin (n + 1),
        linearLegActionL n (R ℏ) i =
          1 + ℏ • linearLegActionL n r i + ℏ ^ 2 • linearLegActionL n (S ℏ) i := by
      intro i; apply ContinuousLinearMap.coe_injective
      change (linearLegActionL n (R ℏ) i).toLinearMap =
        ((ContinuousLinearMap.id ℝ (⨂[ℝ] _ : Fin (edgeCount n), V) +
          ℏ • linearLegActionL n r i + ℏ ^ 2 • linearLegActionL n (S ℏ) i).toLinearMap)
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        linearLegActionL_toLinearMap, hR, linearLegAction_add, linearLegAction_smul]
      rw [show (ContinuousLinearMap.id ℝ (⨂[ℝ] _ : Fin n, V)).toLinearMap = LinearMap.id from rfl,
        linearLegAction_id]; rfl
    have hfwd_coe : ∀ (m : ℕ) (f : Fin m → E),
        (Fin.foldr m (fun i acc ↦ f i * acc) 1).toLinearMap =
          Fin.foldr m (fun i acc ↦ (f i).toLinearMap ∘ₗ acc) LinearMap.id := by
      intro m f; induction m with
      | zero => rfl
      | succ m ih => rw [Fin.foldr_succ, Fin.foldr_succ, ← ih (fun i ↦ f i.succ)]; rfl
    have hbwd_coe : ∀ (m : ℕ) (f : Fin m → E) (acc : E),
        (Fin.foldl m (fun acc i ↦ f i * acc) acc).toLinearMap =
          Fin.foldl m (fun acc i ↦ (f i).toLinearMap ∘ₗ acc) acc.toLinearMap := by
      intro m f acc; induction m generalizing acc with
      | zero => rfl
      | succ m ih => rw [Fin.foldl_succ, Fin.foldl_succ]; exact ih (fun i ↦ f i.succ) (f 0 * acc)
    have hfold : Fin.foldr (n + 1) (fun i acc ↦ linearLegActionL n (R ℏ) i * acc) 1 -
        Fin.foldl (n + 1) (fun acc i ↦ linearLegActionL n (R ℏ) i * acc) 1 = 0 := by
      apply ContinuousLinearMap.coe_injective
      change (Fin.foldr (n + 1) (fun i acc ↦ linearLegActionL n (R ℏ) i * acc) 1).toLinearMap -
        (Fin.foldl (n + 1) (fun acc i ↦ linearLegActionL n (R ℏ) i * acc) 1).toLinearMap = 0
      rw [hfwd_coe, hbwd_coe]
      simp only [linearLegActionL_toLinearMap]
      have hSol' := (isLinearSolution_iff _ _).mp hSolℏ
      rw [linearForwardProduct_def, linearBackwardProduct_def] at hSol'
      exact sub_eq_zero.mpr hSol'
    have hcub := foldr_sub_foldl_cubic n
      (fun i ↦ linearLegActionL n r i) (fun i ↦ linearLegActionL n (S ℏ) i) ℏ
    simp only [← hleg] at hcub; rw [hfold] at hcub
    have hCeq : C_op = - (ℏ • rem ℏ) := by
      have hmul := congrArg ((ℏ ^ 2)⁻¹ • ·) hcub.symm
      simp only [smul_zero, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hne'),
        one_smul] at hmul
      have hpow3 : (ℏ ^ 2)⁻¹ * ℏ ^ 3 = ℏ := by field_simp
      rw [hpow3] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    rw [hCeq, norm_neg, norm_smul]
    exact mul_le_mul_of_nonneg_left hremℏ (norm_nonneg ℏ)
  have htend : Filter.Tendsto (fun ℏ : ℝ ↦ ‖ℏ‖ * M - ‖C_op‖) (𝓝[≠] 0) (𝓝 (0 - ‖C_op‖)) := by
    have ht := ((continuous_norm.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).mul_const M
    rw [norm_zero, zero_mul] at ht
    exact ht.sub tendsto_const_nhds
  have hle0 : ‖C_op‖ ≤ 0 := by
    have hsub : 0 ≤ 0 - ‖C_op‖ :=
      ge_of_tendsto htend (hnorm_le.mono fun _ h ↦ sub_nonneg.mpr h)
    linarith
  have hnorm0 : ‖C_op‖ = 0 := le_antisymm hle0 (norm_nonneg C_op)
  rw [isClassicalSolution_def]; refine LinearMap.ext fun x ↦ ?_
  have hCx : C_op x = 0 := eq_zero_of_norm_eq_zero
    (le_antisymm ((C_op.le_opNorm x).trans (by rw [hnorm0, zero_mul])) (norm_nonneg _))
  rw [LinearMap.zero_apply, ← hCx]
  change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then
      ⁅linearLegAction n r.toLinearMap i, linearLegAction n r.toLinearMap j⁆ else 0) x =
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i < j then ⁅linearLegActionL n r i, linearLegActionL n r j⁆ else 0) x
  simp only [LinearMap.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Ring.lie_def, LinearMap.sub_apply, FunLike.coe_sub, ← linearLegActionL_toLinearMap]
    rfl
  · simp

end AnalyticLimit

end PaperLib.SimplexEquation
