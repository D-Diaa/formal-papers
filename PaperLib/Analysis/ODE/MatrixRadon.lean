module

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# The Rectangular Matrix Radon Lemma and Riccati–Linear Block Correspondence

Equivalence between non-symmetric rectangular `m × n` matrix Riccati differential equations
`W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)` and the
homogeneous `(n + m) × n` linear block matrix system
`Y'(t) = M(t) * Y(t)`, `M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`, `Y = fromRows Q P`, via `W = P * Q⁻¹`
on arbitrary order-connected real intervals `J ⊆ ℝ`.

## Main declarations

* **Block matrix derivative calculus**: `Matrix.hasDerivWithinAt_iff_entry`,
  `Matrix.hasDerivAt_iff_entry`, `Matrix.hasDerivWithinAt_fromRows_iff`,
  `Matrix.hasDerivAt_fromRows_iff`, `Matrix.hasDerivWithinAt_fromBlocks_iff`,
  `Matrix.continuousOn_of_entries`, `Matrix.continuousOn_fromBlocks`.
* **Rectangular matrix Riccati equation**: `Matrix.riccatiRHS`, `Matrix.riccatiRHS_def`,
  `Matrix.riccatiRHS_apply`, `Matrix.IsRectRiccatiSolOn`, `Matrix.isRectRiccatiSolOn_def`,
  `Matrix.isRectRiccatiSolOn_iff`, `Matrix.IsBlockLinearSolOn`,
  `Matrix.isBlockLinearSolOn_def`, `Matrix.isBlockLinearSolOn_iff`.
* **Radon Lemma (forward, converse, and propagator representation)**:
  `Matrix.hasDerivWithinAt_inv_rect`, `Matrix.hasDerivWithinAt_mul_inv_riccati`,
  `Matrix.isRectRiccatiSolOn_mul_inv`, `Matrix.mul_eq_of_isBlockLinearSolOn`,
  `Matrix.exists_isBlockLinearSolOn_of_isRectRiccatiSolOn`,
  `Matrix.isRectRiccatiSolOn_iff_exists_isBlockLinearSolOn`,
  `Matrix.radonFundamental`, `Matrix.radonFundamental_def`,
  `Matrix.isRectRiccatiSolOn_radonFundamental`.
* **`[Nontrivial]` `2 × 1` witnesses**: `Matrix.radonCouplingRow`, `Matrix.radonOscSubmatrix`,
  `Matrix.radonDampedOscBlock`, `Matrix.exists_finTwo_finOne_global_and_finiteTime_blowup`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

/-! ### 1. Matrix Entry, Block, and Inversion Calculus -/

section EntryBlockCalculus

private noncomputable def evalEntryCLM {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : Matrix m n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem eq_sum_smul_single_rect {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

private theorem continuousOn_finset_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {J : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) J) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Equivalence between `HasDerivWithinAt` on a real matrix path and entrywise
`HasDerivWithinAt` across all `(i, j)`. -/
theorem hasDerivWithinAt_iff_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔ ∀ i j, HasDerivWithinAt (fun τ ↦ X τ i j) (X' i j) s t := by
  classical
  have hm := Fintype.ofFinite m
  have hn := Fintype.ofFinite n
  refine ⟨fun h i j ↦ (evalEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ)) = X from
    funext fun τ ↦ (eq_sum_smul_single_rect (X τ)).symm,
    ← eq_sum_smul_single_rect X'] at hd

/-- Equivalence between `HasDerivAt` on a real matrix path and entrywise `HasDerivAt`. -/
theorem hasDerivAt_iff_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun τ ↦ X τ i j) (X' i j) t := by
  have h := hasDerivWithinAt_iff_entry (X := X) (X' := X') (s := univ) (t := t)
  simpa only [HasDerivWithinAt, HasDerivAt, nhdsWithin_univ] using h

private theorem hasDerivWithinAt_rect_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {A : ℝ → Matrix a b ℝ} {B : ℝ → Matrix b c ℝ} {A' : Matrix a b ℝ} {B' : Matrix b c ℝ}
    {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hB : HasDerivWithinAt B B' s t) :
    HasDerivWithinAt (fun τ ↦ A τ * B τ) (A' * B t + A t * B') s t := by
  rw [hasDerivWithinAt_iff_entry]
  have hAe := hasDerivWithinAt_iff_entry.mp hA
  have hBe := hasDerivWithinAt_iff_entry.mp hB
  intro i j
  have hs := HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hAe i k).fun_mul (hBe k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hs

/-- A matrix-valued path is `ContinuousOn J` when each of its entries is `ContinuousOn J`. -/
theorem continuousOn_of_entries {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {J : Set ℝ} (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) J) :
    ContinuousOn A J := by
  classical
  have hm := Fintype.ofFinite m
  have hn := Fintype.ofFinite n
  rw [show A = fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ) from
    funext fun t ↦ eq_sum_smul_single_rect (A t)]
  exact continuousOn_finset_sum _ fun i _ ↦ continuousOn_finset_sum _ fun j _ ↦
    (hA i j).smul continuousOn_const

private theorem continuousOn_rect_mul {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {A : ℝ → Matrix a b ℝ} {B : ℝ → Matrix b c ℝ} {J : Set ℝ}
    (hA : ContinuousOn A J) (hB : ContinuousOn B J) :
    ContinuousOn (fun t ↦ A t * B t) J := by
  classical
  have ha := Fintype.ofFinite a
  have hc := Fintype.ofFinite c
  exact continuousOn_of_entries fun i j ↦ continuousOn_finset_sum _ fun k _ ↦
    ((evalEntryCLM i k).continuous.comp_continuousOn hA).mul
      ((evalEntryCLM k j).continuous.comp_continuousOn hB)

/-- Characterization of `HasDerivWithinAt` for a vertically stacked block matrix
`fromRows (Q τ) (P τ)`. -/
theorem hasDerivWithinAt_fromRows_iff {n m k : Type*} [Finite n] [Finite m] [Finite k]
    {Q : ℝ → Matrix n k ℝ} {P : ℝ → Matrix m k ℝ}
    {Q' : Matrix n k ℝ} {P' : Matrix m k ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ fromRows (Q τ) (P τ)) (fromRows Q' P') s t ↔
      HasDerivWithinAt Q Q' s t ∧ HasDerivWithinAt P P' s t := by
  rw [hasDerivWithinAt_iff_entry, hasDerivWithinAt_iff_entry, hasDerivWithinAt_iff_entry]
  refine ⟨fun h ↦ ⟨fun i j ↦ h (Sum.inl i) j, fun i j ↦ h (Sum.inr i) j⟩,
    fun ⟨hQ, hP⟩ i j ↦ ?_⟩
  rcases i with i | i
  · exact hQ i j
  · exact hP i j

/-- Characterization of `HasDerivAt` for a vertically stacked block matrix
`fromRows (Q τ) (P τ)`. -/
theorem hasDerivAt_fromRows_iff {n m k : Type*} [Finite n] [Finite m] [Finite k]
    {Q : ℝ → Matrix n k ℝ} {P : ℝ → Matrix m k ℝ}
    {Q' : Matrix n k ℝ} {P' : Matrix m k ℝ} {t : ℝ} :
    HasDerivAt (fun τ ↦ fromRows (Q τ) (P τ)) (fromRows Q' P') t ↔
      HasDerivAt Q Q' t ∧ HasDerivAt P P' t := by
  have h := hasDerivWithinAt_fromRows_iff (Q := Q) (P := P) (Q' := Q') (P' := P')
    (s := univ) (t := t)
  simpa only [HasDerivWithinAt, HasDerivAt, nhdsWithin_univ] using h

/-- Characterization of `HasDerivWithinAt` for a `2 × 2` block matrix
`fromBlocks (A τ) (B τ) (C τ) (D τ)`. -/
theorem hasDerivWithinAt_fromBlocks_iff {n m l k : Type*}
    [Finite n] [Finite m] [Finite l] [Finite k]
    {A : ℝ → Matrix n l ℝ} {B : ℝ → Matrix n k ℝ}
    {C : ℝ → Matrix m l ℝ} {D : ℝ → Matrix m k ℝ}
    {A' : Matrix n l ℝ} {B' : Matrix n k ℝ} {C' : Matrix m l ℝ} {D' : Matrix m k ℝ}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ fromBlocks (A τ) (B τ) (C τ) (D τ)) (fromBlocks A' B' C' D') s t ↔
      HasDerivWithinAt A A' s t ∧ HasDerivWithinAt B B' s t ∧
        HasDerivWithinAt C C' s t ∧ HasDerivWithinAt D D' s t := by
  rw [hasDerivWithinAt_iff_entry, hasDerivWithinAt_iff_entry, hasDerivWithinAt_iff_entry,
    hasDerivWithinAt_iff_entry, hasDerivWithinAt_iff_entry]
  refine ⟨fun h ↦ ⟨fun i j ↦ h (Sum.inl i) (Sum.inl j), fun i j ↦ h (Sum.inl i) (Sum.inr j),
      fun i j ↦ h (Sum.inr i) (Sum.inl j), fun i j ↦ h (Sum.inr i) (Sum.inr j)⟩,
    fun ⟨hA, hB, hC, hD⟩ i j ↦ ?_⟩
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- Continuity on `J` of a `2 × 2` block matrix path from continuity on `J` of its four blocks. -/
theorem continuousOn_fromBlocks {n m l k : Type*}
    [Finite n] [Finite m] [Finite l] [Finite k]
    {A : ℝ → Matrix n l ℝ} {B : ℝ → Matrix n k ℝ}
    {C : ℝ → Matrix m l ℝ} {D : ℝ → Matrix m k ℝ} {J : Set ℝ}
    (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hC : ContinuousOn C J) (hD : ContinuousOn D J) :
    ContinuousOn (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) J := by
  classical
  have hn := Fintype.ofFinite n
  have hm := Fintype.ofFinite m
  have hl := Fintype.ofFinite l
  have hk := Fintype.ofFinite k
  refine continuousOn_of_entries fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · exact (evalEntryCLM i j).continuous.comp_continuousOn hA
  · exact (evalEntryCLM i j).continuous.comp_continuousOn hB
  · exact (evalEntryCLM i j).continuous.comp_continuousOn hC
  · exact (evalEntryCLM i j).continuous.comp_continuousOn hD

/-- Derivative of square matrix inversion within a set `s` at a point `t` where `IsUnit (Q t)`. -/
theorem hasDerivWithinAt_inv_rect {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℝ} {Q' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q Q' s t) (hQu : IsUnit (Q t)) :
    HasDerivWithinAt (fun τ ↦ (Q τ)⁻¹) (-(Q t)⁻¹ * Q' * (Q t)⁻¹) s t := by
  rw [show (fun τ ↦ (Q τ)⁻¹) = Ring.inverse ∘ Q from
    funext fun τ ↦ Matrix.nonsing_inv_eq_ringInverse (Q τ)]
  obtain ⟨u, hu⟩ := hQu
  have hF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) (Q t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hval : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = (Q t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  refine (hF.comp_hasDerivWithinAt t hQ).congr_deriv ?_
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hval, neg_mul]

end EntryBlockCalculus

/-! ### 2. Rectangular Riccati Equation and Linear Block Predicates -/

section RiccatiPredicates

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Right-hand side of the non-symmetric rectangular `m × n` matrix Riccati ODE
`W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)`. -/
def riccatiRHS (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (t : ℝ) (W : Matrix m n ℝ) :
    Matrix m n ℝ :=
  M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W

theorem riccatiRHS_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ =
      fun t W ↦ M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

@[simp, grind =]
theorem riccatiRHS_apply (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (t : ℝ) (W : Matrix m n ℝ) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t W =
      M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

/-- A matrix-valued curve `W : ℝ → Matrix m n ℝ` solves the rectangular Riccati ODE
associated with `(M₁₁, M₁₂, M₂₁, M₂₂)` on a subset `J ⊆ ℝ` if at every `t ∈ J`,
`HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t`. -/
def IsRectRiccatiSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W : ℝ → Matrix m n ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t

theorem isRectRiccatiSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J =
      (∀ t ∈ J, HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t) := rfl

@[grind =]
theorem isRectRiccatiSolOn_iff {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∀ t ∈ J, HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t := Iff.rfl

/-- A block matrix curve `(Q, P)` (`Q : ℝ → Matrix n n ℝ`, `P : ℝ → Matrix m n ℝ`) solves the
homogeneous linear `(n + m) × n` block ODE `Y' = M * Y` on `J ⊆ ℝ` with `Y = fromRows Q P` and
`M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`. -/
def IsBlockLinearSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt (fun τ ↦ fromRows (Q τ) (P τ))
    (fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * fromRows (Q t) (P t)) J t

theorem isBlockLinearSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J =
      (∀ t ∈ J, HasDerivWithinAt (fun τ ↦ fromRows (Q τ) (P τ))
        (fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * fromRows (Q t) (P t)) J t) := rfl

@[grind =]
theorem isBlockLinearSolOn_iff {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ↔
      (∀ t ∈ J, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) J t ∧
        HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) J t) := by
  simp only [IsBlockLinearSolOn, fromBlocks_mul_fromRows, hasDerivWithinAt_fromRows_iff]

/-- Every solution of `IsRectRiccatiSolOn` on `J` is continuous on `J`. -/
theorem IsRectRiccatiSolOn.continuousOn {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J) : ContinuousOn W J :=
  fun t ht ↦ (hW t ht).continuousWithinAt

/-- Every block linear solution `(Q, P)` on `J` has continuous upper block `Q` on `J`. -/
theorem IsBlockLinearSolOn.continuousOn_fst {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) : ContinuousOn Q J :=
  fun t ht ↦ ((isBlockLinearSolOn_iff.mp hQP t ht).1).continuousWithinAt

/-- Every block linear solution `(Q, P)` on `J` has continuous lower block `P` on `J`. -/
theorem IsBlockLinearSolOn.continuousOn_snd {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) : ContinuousOn P J :=
  fun t ht ↦ ((isBlockLinearSolOn_iff.mp hQP t ht).2).continuousWithinAt

end RiccatiPredicates

/-! ### 3. Rectangular Matrix Radon Lemma (Forward, Converse, and Propagator Form) -/

section MatrixRadon

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Pointwise forward Radon lemma** for rectangular `m × n` matrices:
if `Q'(t) = M₁₁(t) * Q(t) + M₁₂(t) * P(t)` and `P'(t) = M₂₁(t) * Q(t) + M₂₂(t) * P(t)` within `J`
at `t` and `IsUnit (Q t)`, then `W(τ) := P(τ) * (Q(τ))⁻¹` satisfies the rectangular matrix Riccati
derivative identity `W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)`. -/
theorem hasDerivWithinAt_mul_inv_riccati [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) J t)
    (hP : HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) J t)
    (hQu : IsUnit (Q t)) :
    HasDerivWithinAt (fun τ ↦ P τ * (Q τ)⁻¹)
      (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (P t * (Q t)⁻¹)) J t := by
  have hQd : IsUnit (Q t).det := (isUnit_iff_isUnit_det _).1 hQu
  have hinv := hasDerivWithinAt_inv_rect hQ hQu
  refine (hasDerivWithinAt_rect_mul hP hinv).congr_deriv ?_
  set W : Matrix m n ℝ := P t * (Q t)⁻¹
  calc (M₂₁ t * Q t + M₂₂ t * P t) * (Q t)⁻¹ +
          P t * (-(Q t)⁻¹ * (M₁₁ t * Q t + M₁₂ t * P t) * (Q t)⁻¹)
      = M₂₁ t * (Q t * (Q t)⁻¹) + M₂₂ t * W -
          W * (M₁₁ t * (Q t * (Q t)⁻¹)) - W * M₁₂ t * W := by
            simp only [W, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.mul_assoc]
            abel
    _ = riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t W := by
          rw [mul_nonsing_inv _ hQd, Matrix.mul_one, Matrix.mul_one, riccatiRHS_apply]

/-- **Forward rectangular matrix Radon lemma on a set `J`:**
if `(Q, P)` solves the linear block system `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` and
`IsUnit (Q t)` for all `t ∈ J`, then `W(t) := P(t) * (Q(t))⁻¹` solves `IsRectRiccatiSolOn` on
`J`. -/
theorem isRectRiccatiSolOn_mul_inv [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) (hQu : ∀ t ∈ J, IsUnit (Q t)) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J := fun t ht ↦ by
  obtain ⟨hQ, hP⟩ := isBlockLinearSolOn_iff.mp hQP t ht
  exact hasDerivWithinAt_mul_inv_riccati hQ hP (hQu t ht)

/-- **Uniqueness/compatibility along any linear block trajectory:**
on an order-connected interval `J ⊆ ℝ` containing `t₀`, if `W` solves the rectangular Riccati ODE
`IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J`, `(Q, P)` solves `IsBlockLinearSolOn` on `J`,
`M₁₂` and `M₂₂` are continuous on `J`, and `P t₀ = W t₀ * Q t₀`, then `P t = W t * Q t` for all
`t ∈ J` (and hence `W t = P t * (Q t)⁻¹` wherever `Q t` is a unit). -/
theorem mul_eq_of_isBlockLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (hM₁₂ : ContinuousOn M₁₂ J) (hM₂₂ : ContinuousOn M₂₂ J)
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J)
    (hinit : P t₀ = W t₀ * Q t₀) :
    ∀ t ∈ J, P t = W t * Q t := by
  intro t ht
  set a : ℝ := min t₀ t
  set b : ℝ := max t₀ t
  have ha : a ∈ J := by rcases le_total t₀ t with h | h <;> simp [a, h, ht₀, ht]
  have hb : b ∈ J := by rcases le_total t₀ t with h | h <;> simp [b, h, ht₀, ht]
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  let Z : ℝ → Matrix m n ℝ := fun s ↦ P s - W s * Q s
  let B : ℝ → Matrix m m ℝ := fun s ↦ M₂₂ s - W s * M₁₂ s
  have hZ_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt Z (B s * Z s) (Icc a b) s := by
    intro s hs
    have hsJ : s ∈ J := hsub hs
    obtain ⟨hQs, hPs⟩ := isBlockLinearSolOn_iff.mp hQP s hsJ
    have hWs := hW s hsJ
    have hsubd := (hPs.mono hsub).sub (hasDerivWithinAt_rect_mul (hWs.mono hsub) (hQs.mono hsub))
    refine hsubd.congr_deriv ?_
    simp only [B, Z, riccatiRHS_apply, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hB_cont : ContinuousOn B (Icc a b) :=
    (hM₂₂.mono hsub).sub (continuousOn_rect_mul (hW.continuousOn.mono hsub) (hM₁₂.mono hsub))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hB_cont.norm
  have hbound : ∀ s ∈ Icc a b, ‖B s * Z s‖ ≤ K * ‖Z s‖ := fun s hs ↦
    (Matrix.linfty_opNorm_mul (B s) (Z s)).trans
      (mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hs)) (norm_nonneg _))
  have hZ0 : Z t₀ = 0 := sub_eq_zero.mpr hinit
  have ht_Icc : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hZ_deriv hbound ht₀_Icc hZ0 t ht_Icc)

private noncomputable def propIcc {k : Type*} [Fintype k] [DecidableEq k]
    (A : ℝ → Matrix k k ℝ) (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (Q₀ : Matrix k k ℝ) (t : ℝ) :
    Matrix k k ℝ :=
  TauCeti.linearPropagator (fun s ↦ A (Set.projIcc a b hab s)) t t₀ * Q₀

private theorem continuous_projIcc_comp {E : Type*} [TopologicalSpace E] {A : ℝ → E}
    {J : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hA : ContinuousOn A J) :
    Continuous (fun s ↦ A ((Set.projIcc a b hab s : ℝ))) :=
  (hA.mono hsub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun _ ↦ Subtype.coe_prop _

private theorem hasDerivWithinAt_propIcc {k : Type*} [Fintype k] [DecidableEq k]
    {A : ℝ → Matrix k k ℝ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hA : ContinuousOn A J) (t₀ : ℝ) (Q₀ : Matrix k k ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (propIcc A a b hab t₀ Q₀) (A t * propIcc A a b hab t₀ Q₀ t)
      (Icc a b) t := by
  have hc := continuous_projIcc_comp hab hsub hA
  have hd := (TauCeti.hasDerivAt_linearPropagator_left hc t t₀).mul_const Q₀
  rw [Set.projIcc_of_mem hab ht, Matrix.mul_assoc] at hd
  exact hd.hasDerivWithinAt

private theorem propIcc_congr {k : Type*} [Fintype k] [DecidableEq k]
    {A : ℝ → Matrix k k ℝ} {J : Set ℝ} {a₁ b₁ a₂ b₂ t₀ t : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hsub₁ : Icc a₁ b₁ ⊆ J) (hsub₂ : Icc a₂ b₂ ⊆ J)
    (hsub₁₂ : Icc a₁ b₁ ⊆ Icc a₂ b₂) (hA : ContinuousOn A J) (Q₀ : Matrix k k ℝ)
    (ht₀ : t₀ ∈ Icc a₁ b₁) (ht : t ∈ Icc a₁ b₁) :
    propIcc A a₁ b₁ h₁ t₀ Q₀ t = propIcc A a₂ b₂ h₂ t₀ Q₀ t := by
  let Z : ℝ → Matrix k k ℝ := fun s ↦ propIcc A a₁ b₁ h₁ t₀ Q₀ s - propIcc A a₂ b₂ h₂ t₀ Q₀ s
  have hZ_deriv : ∀ s ∈ Icc a₁ b₁, HasDerivWithinAt Z (A s * Z s) (Icc a₁ b₁) s := fun s hs ↦ by
    have hd₁ := hasDerivWithinAt_propIcc h₁ hsub₁ hA t₀ Q₀ hs
    have hd₂ := (hasDerivWithinAt_propIcc h₂ hsub₂ hA t₀ Q₀ (hsub₁₂ hs)).mono hsub₁₂
    exact (hd₁.sub hd₂).congr_deriv (by simp [Z, mul_sub])
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hA.mono hsub₁).norm
  have hbound : ∀ s ∈ Icc a₁ b₁, ‖A s * Z s‖ ≤ K * ‖Z s‖ := fun s hs ↦
    (norm_mul_le (A s) (Z s)).trans
      (mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hs)) (norm_nonneg _))
  have hZ0 : Z t₀ = 0 := by
    simp [Z, propIcc, TauCeti.linearPropagator_self (continuous_projIcc_comp h₁ hsub₁ hA) t₀,
      TauCeti.linearPropagator_self (continuous_projIcc_comp h₂ hsub₂ hA) t₀]
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hZ_deriv hbound ht₀ hZ0 t ht)

private theorem ordConnected_exists_Icc_mem_nhdsWithin {J : Set ℝ}
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∃ a b, a ∈ J ∧ b ∈ J ∧ a ≤ min t₀ t ∧ max t₀ t ≤ b ∧ Icc a b ∈ 𝓝[J] t := by
  by_cases hlt : ∃ x ∈ J, x < t
  · obtain ⟨x, hxJ, hxt⟩ := hlt
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt
      refine ⟨min t₀ x, max t₀ y, ?_, ?_, min_le_min le_rfl hxt.le, max_le_max le_rfl hty.le, ?_⟩
      · rcases le_total t₀ x with h | h <;> simp [h, ht₀, hxJ]
      · rcases le_total t₀ y with h | h <;> simp [h, ht₀, hyJ]
      · refine mem_nhdsWithin.mpr ⟨Ioo (min t₀ x) (max t₀ y), isOpen_Ioo,
          ⟨lt_of_le_of_lt (min_le_right _ _) hxt, lt_of_lt_of_le hty (le_max_right _ _)⟩,
          fun _ hz ↦ Ioo_subset_Icc_self hz.1⟩
    · have hmax : ∀ z ∈ J, z ≤ t := fun z hz ↦ not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩
      refine ⟨min t₀ x, t, ?_, ht, min_le_min le_rfl hxt.le, max_le (hmax t₀ ht₀) le_rfl, ?_⟩
      · rcases le_total t₀ x with h | h <;> simp [h, ht₀, hxJ]
      · refine mem_nhdsWithin.mpr ⟨Ioi (min t₀ x), isOpen_Ioi,
          lt_of_le_of_lt (min_le_right _ _) hxt, fun z hz ↦ ⟨le_of_lt hz.1, hmax z hz.2⟩⟩
  · have hmin : ∀ z ∈ J, t ≤ z := fun z hz ↦ not_lt.mp fun hzt ↦ hlt ⟨z, hz, hzt⟩
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt
      refine ⟨t, max t₀ y, ht, ?_, le_min (hmin t₀ ht₀) le_rfl, max_le_max le_rfl hty.le, ?_⟩
      · rcases le_total t₀ y with h | h <;> simp [h, ht₀, hyJ]
      · refine mem_nhdsWithin.mpr ⟨Iio (max t₀ y), isOpen_Iio,
          lt_of_lt_of_le hty (le_max_right _ _), fun z hz ↦ ⟨hmin z hz.2, le_of_lt hz.1⟩⟩
    · have hsing : ∀ z ∈ J, z = t := fun z hz ↦
        le_antisymm (not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩) (hmin z hz)
      refine ⟨t, t, ht, ht, le_min (le_of_eq (hsing t₀ ht₀).symm) le_rfl,
        max_le (le_of_eq (hsing t₀ ht₀)) le_rfl, ?_⟩
      exact mem_nhdsWithin.mpr ⟨univ, isOpen_univ, mem_univ _, fun z hz ↦ by
        simp [hsing z hz.2]⟩

/-- **Converse rectangular matrix Radon lemma on any order-connected interval `J ⊆ ℝ`:**
given a solution `W : ℝ → Matrix m n ℝ` of `IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J` with
`M₁₁` and `M₁₂` continuous on `J`, `t₀ ∈ J`, and a unit initial matrix `Q₀ : Matrix n n ℝ`,
there exist `(Q, P)` solving `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` with `Q t₀ = Q₀`,
`P t₀ = W t₀ * Q₀`, `IsUnit (Q t)` for all `t ∈ J`, and `W t = P t * (Q t)⁻¹` for all `t ∈ J`. -/
theorem exists_isBlockLinearSolOn_of_isRectRiccatiSolOn [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J)
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (Q₀ : Matrix n n ℝ) (hQ₀ : IsUnit Q₀) :
    ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
      IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
      Q t₀ = Q₀ ∧ P t₀ = W t₀ * Q₀ ∧
      (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) := by
  let A : ℝ → Matrix n n ℝ := fun s ↦ M₁₁ s + M₁₂ s * W s
  have hA : ContinuousOn A J := hM₁₁.add (continuousOn_rect_mul hM₁₂ hW.continuousOn)
  let Q : ℝ → Matrix n n ℝ := fun t ↦ propIcc A (min t₀ t) (max t₀ t) min_le_max t₀ Q₀ t
  let P : ℝ → Matrix m n ℝ := fun t ↦ W t * Q t
  have hQ_eq_on : ∀ {a b : ℝ}, a ∈ J → b ∈ J → (hab : a ≤ b) → t₀ ∈ Icc a b →
      Set.EqOn Q (propIcc A a b hab t₀ Q₀) (Icc a b) := by
    intro a b ha hb hab ht₀ab s hs
    have hsJ : s ∈ J := hJ.out ha hb hs
    have hminJ : min t₀ s ∈ J := by rcases le_total t₀ s with h | h <;> simp [h, ht₀, hsJ]
    have hmaxJ : max t₀ s ∈ J := by rcases le_total t₀ s with h | h <;> simp [h, ht₀, hsJ]
    have ha_le : a ≤ min t₀ s := le_min ht₀ab.1 hs.1
    have hb_le : max t₀ s ≤ b := max_le ht₀ab.2 hs.2
    exact propIcc_congr min_le_max hab (hJ.out hminJ hmaxJ)
      (hJ.out ha hb) (fun _ hx ↦ ⟨ha_le.trans hx.1, hx.2.trans hb_le⟩) hA Q₀
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hQ_deriv : ∀ t ∈ J, HasDerivWithinAt Q (A t * Q t) J t := by
    intro t ht
    obtain ⟨a, b, ha, hb, hmin, hmax, hnhds⟩ := ordConnected_exists_Icc_mem_nhdsWithin ht₀ ht
    have hab : a ≤ b := hmin.trans (min_le_max.trans hmax)
    have ht₀ab : t₀ ∈ Icc a b := ⟨hmin.trans (min_le_left _ _), (le_max_left _ _).trans hmax⟩
    have htab : t ∈ Icc a b := ⟨hmin.trans (min_le_right _ _), (le_max_right _ _).trans hmax⟩
    have heq := hQ_eq_on ha hb hab ht₀ab
    have hd := (hasDerivWithinAt_propIcc hab (hJ.out ha hb) hA t₀ Q₀ htab).congr heq (heq htab)
    rw [← heq htab] at hd
    exact hd.mono_of_mem_nhdsWithin hnhds
  have hQ_t₀ : Q t₀ = Q₀ := by
    dsimp [Q, propIcc]
    have hsub0 : Icc (min t₀ t₀) (max t₀ t₀) ⊆ J := by simpa using hJ.out ht₀ ht₀
    rw [TauCeti.linearPropagator_self (continuous_projIcc_comp min_le_max hsub0 hA) t₀,
      Matrix.one_mul]
  have hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J := by
    rw [isBlockLinearSolOn_iff]
    intro t ht
    have hQt := hQ_deriv t ht
    refine ⟨hQt.congr_deriv (by simp [A, P, add_mul, Matrix.mul_assoc]), ?_⟩
    refine (hasDerivWithinAt_rect_mul (hW t ht) hQt).congr_deriv ?_
    simp only [P, A, riccatiRHS_apply, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hQu : ∀ t ∈ J, IsUnit (Q t) := by
    intro t ht
    rw [Matrix.isUnit_iff_of_hasDerivWithinAt_mul_left hJ hA hQ_deriv ht₀ ht]
    simpa [hQ_t₀] using hQ₀
  refine ⟨Q, P, hQP, hQ_t₀, ?_, hQu, fun t ht ↦ ?_⟩
  · simp [P, hQ_t₀]
  · have hQd : IsUnit (Q t).det := (isUnit_iff_isUnit_det _).1 (hQu t ht)
    simp only [P, Matrix.mul_assoc, mul_nonsing_inv _ hQd, Matrix.mul_one]

/-- **Full rectangular Radon equivalence theorem on any order-connected interval `J ⊆ ℝ`:**
with continuous coefficient blocks `M₁₁, M₁₂` on `J` and `t₀ ∈ J`, `W : ℝ → Matrix m n ℝ` solves
`IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J` if and only if there exists a linear block solution
`(Q, P)` of `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` with `Q t₀ = 1`, `P t₀ = W t₀`,
`IsUnit (Q t)` everywhere on `J`, and `W t = P t * (Q t)⁻¹` on `J`. -/
theorem isRectRiccatiSolOn_iff_exists_isBlockLinearSolOn [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
        IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
        Q t₀ = 1 ∧ P t₀ = W t₀ ∧
        (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) := by
  refine ⟨fun hW ↦ ?_, fun ⟨Q, P, hQP, _, _, hQu, hW⟩ ↦ ?_⟩
  · obtain ⟨Q, P, hQP, hQ₀, hP₀, hQu, hW⟩ :=
      exists_isBlockLinearSolOn_of_isRectRiccatiSolOn hJ ht₀ hM₁₁ hM₁₂ hW 1 isUnit_one
    exact ⟨Q, P, hQP, hQ₀, by simpa using hP₀, hQu, hW⟩
  · have hPQ := isRectRiccatiSolOn_mul_inv hQP hQu
    intro t ht
    rw [hW t ht]
    exact (hPQ t ht).congr (fun s hs ↦ hW s hs) (hW t ht)

/-- Fundamental `(n + m) × n` block trajectory generated by the two-parameter Dyson propagator of
`M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂` from initial state `fromRows 1 W₀` at time `t₀`. -/
noncomputable def radonFundamental [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) : Matrix (n ⊕ m) n ℝ :=
  TauCeti.linearPropagator (fun s ↦ fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)) t t₀ *
    fromRows (1 : Matrix n n ℝ) W₀

theorem radonFundamental_def [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) :
    radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀ t =
      TauCeti.linearPropagator (fun s ↦ fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)) t t₀ *
        fromRows (1 : Matrix n n ℝ) W₀ := rfl

/-- **Dyson propagator construction for the rectangular Riccati Cauchy problem:**
for continuous `M₁₁, M₁₂, M₂₁, M₂₂` on `ℝ`, the upper and lower block rows `Q` and `P` of
`radonFundamental` solve `IsBlockLinearSolOn` globally on `ℝ` with `Q t₀ = 1` and `P t₀ = W₀`, and
`P t * (Q t)⁻¹` solves `IsRectRiccatiSolOn` on any set `J ⊆ ℝ` where `Q` stays invertible. -/
theorem isRectRiccatiSolOn_radonFundamental [DecidableEq m] [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    (hM₁₁ : Continuous M₁₁) (hM₁₂ : Continuous M₁₂)
    (hM₂₁ : Continuous M₂₁) (hM₂₂ : Continuous M₂₂)
    (W₀ : Matrix m n ℝ) (t₀ : ℝ) :
    let Y := radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀
    let Q := fun t ↦ (Y t).toRows₁
    let P := fun t ↦ (Y t).toRows₂
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P univ ∧
      Q t₀ = 1 ∧ P t₀ = W₀ ∧
      ∀ {J : Set ℝ}, (∀ t ∈ J, IsUnit (Q t)) →
        IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J := by
  intro Y Q P
  let M : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    fun s ↦ fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)
  have hM_cont : Continuous M := continuousOn_univ.mp <|
    continuousOn_fromBlocks hM₁₁.continuousOn hM₁₂.continuousOn
      hM₂₁.continuousOn hM₂₂.continuousOn
  have hY₀ : Y t₀ = fromRows (1 : Matrix n n ℝ) W₀ := by
    change TauCeti.linearPropagator M t₀ t₀ * fromRows (1 : Matrix n n ℝ) W₀ = _
    rw [TauCeti.linearPropagator_self hM_cont t₀, Matrix.one_mul]
  have hBL : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P univ := by
    intro t _
    have hfun : (fun τ ↦ fromRows (Q τ) (P τ)) = Y := funext fun τ ↦ Matrix.fromRows_toRows (Y τ)
    rw [hfun, Matrix.fromRows_toRows]
    refine (hasDerivWithinAt_rect_mul
      (TauCeti.hasDerivAt_linearPropagator_left hM_cont t t₀).hasDerivWithinAt
      (hasDerivWithinAt_const t univ (fromRows (1 : Matrix n n ℝ) W₀))).congr_deriv ?_
    change M t * TauCeti.linearPropagator M t t₀ * fromRows (1 : Matrix n n ℝ) W₀ +
      TauCeti.linearPropagator M t t₀ * 0 = M t * Y t
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    rfl
  refine ⟨hBL, ?_, ?_, fun hQu ↦
    isRectRiccatiSolOn_mul_inv (fun t ht ↦ (hBL t (mem_univ t)).mono (subset_univ _)) hQu⟩
  · change (Y t₀).toRows₁ = 1; rw [hY₀]; simp
  · change (Y t₀).toRows₂ = W₀; rw [hY₀]; simp

end MatrixRadon

/-! ### 4. `[Nontrivial]` `2 × 1` Rectangular Radon Witnesses -/

section Witnesses

/-- Upper-right `1 × 2` coupling block `[1, 0]` of `radonDampedOscBlock`. -/
def radonCouplingRow : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Lower-right `2 × 2` oscillator block `[[-ν, -1], [1, 0]]`. -/
def radonOscSubmatrix (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0)

/-- `2 × 1` damped harmonic oscillator block matrix `[[0, 1, 0], [0, -ν, -1], [0, 1, 0]]` on
`(Fin 1 ⊕ Fin 2)`. -/
def radonDampedOscBlock (ν : ℝ) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks 0 radonCouplingRow 0 (radonOscSubmatrix ν)

theorem radonCouplingRow_def :
    radonCouplingRow = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := rfl

theorem radonOscSubmatrix_def (ν : ℝ) :
    radonOscSubmatrix ν =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0) := rfl

theorem radonDampedOscBlock_def (ν : ℝ) :
    radonDampedOscBlock ν = fromBlocks 0 radonCouplingRow 0 (radonOscSubmatrix ν) := rfl

@[simp, grind =]
theorem radonCouplingRow_apply (i : Fin 1) (j : Fin 2) :
    radonCouplingRow i j = if j = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem radonOscSubmatrix_apply (ν : ℝ) (i j : Fin 2) :
    radonOscSubmatrix ν i j =
      if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0) := rfl

@[simp, grind =]
theorem radonDampedOscBlock_toBlocks₁₂ (ν : ℝ) :
    (radonDampedOscBlock ν).toBlocks₁₂ = radonCouplingRow := rfl

@[simp, grind =]
theorem radonDampedOscBlock_toBlocks₂₂ (ν : ℝ) :
    (radonDampedOscBlock ν).toBlocks₂₂ = radonOscSubmatrix ν := rfl

/-- Constant global `2 × 1` Riccati witness vs finite-time blowup witness (`ν = 0`, `Q(t) = cos t`
vanishing at `t_* = π / 2` with `(p₁(π/2), p₂(π/2)) = (-1, 0) ≠ 0`). -/
theorem exists_finTwo_finOne_global_and_finiteTime_blowup :
    (∃ W₀ : Matrix (Fin 2) (Fin 1) ℝ,
      IsRectRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 2) (fun _ ↦ W₀) univ ∧
      W₀ 0 0 = -1) ∧
    (∃ Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ, ∃ P : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) Q P univ ∧
      Q 0 = 1 ∧ P 0 = Matrix.of (fun i _ ↦ if i = 0 then 0 else 1) ∧
      (∀ t ∈ Ico (0 : ℝ) (Real.pi / 2), IsUnit (Q t)) ∧
      IsRectRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) (fun t ↦ P t * (Q t)⁻¹)
        (Ico 0 (Real.pi / 2)) ∧
      ¬ IsUnit (Q (Real.pi / 2)) ∧ P (Real.pi / 2) ≠ 0) := by
  refine ⟨⟨Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1, ?_, by simp⟩, ?_⟩
  · intro t _
    have hzero : riccatiRHS (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 2) t
        (Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [riccatiRHS_apply, Matrix.mul_apply, Fin.sum_univ_two] ; ring
    rw [hzero]
    exact hasDerivWithinAt_const t univ _
  · let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cos t
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
      Matrix.of fun i _ ↦ if i = 0 then -Real.sin t else Real.cos t
    have hBL : IsBlockLinearSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ radonCouplingRow) (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) Q P univ := by
      rw [isBlockLinearSolOn_iff]
      intro t _
      refine ⟨hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_, hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
      · fin_cases i; fin_cases j
        refine ((Real.hasDerivAt_cos t).hasDerivWithinAt (s := univ)).congr
          (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
        simp [P, Matrix.mul_apply]
      · fin_cases i <;> fin_cases j
        · refine ((Real.hasDerivAt_sin t).neg.hasDerivWithinAt (s := univ)).congr
            (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
          simp [P, Matrix.mul_apply]
        · refine ((Real.hasDerivAt_cos t).hasDerivWithinAt (s := univ)).congr
            (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
          simp [P, Matrix.mul_apply]
    have hQu : ∀ t ∈ Ico (0 : ℝ) (Real.pi / 2), IsUnit (Q t) := fun t ht ↦ by
      have hpos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Q, Matrix.det_unique] using hpos.isUnit
    refine ⟨Q, P, hBL, by ext i j; fin_cases i; fin_cases j; simp [Q],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [P], hQu,
      isRectRiccatiSolOn_mul_inv
        (fun t ht ↦ (hBL t (mem_univ t)).mono (subset_univ _)) hQu, ?_, ?_⟩
    · intro hunit
      have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
      simp [Q, Matrix.det_unique, Real.cos_pi_div_two] at hdet
    · intro hP0
      have h00 := congrFun (congrFun hP0 0) 0
      simp [P, Real.sin_pi_div_two] at h00

end Witnesses

end Matrix

end
