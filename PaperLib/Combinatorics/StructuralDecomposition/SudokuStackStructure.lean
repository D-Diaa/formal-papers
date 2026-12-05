module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuFastAction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sudoku Tensor Decomposition and 2,520-Triple Stack Collapse

This module proves transitivity of `Stab(0)` on the 54 mixed stack pairs, establishes $S_9$, $S_3$,
and swap symmetries of `Matrix.innerSum`, decomposes `Matrix.sudokuTensorSum` into Pure-Pure,
Pure-Mixed, and Mixed-Mixed parts, and verifies the 2,520 strictly increasing mixed triples stored
in `Matrix.triTree` together with exact summation collapse lemmas.

## Main declarations

* `Matrix.s0Star`, `Matrix.stab0Mix`, `Matrix.innerSum`, `Matrix.mixStack`
* `Matrix.sudokuTensorSum_decomp`
* `Matrix.CTree`, `Matrix.triTree`, `Matrix.mixedOrderedFinset`
* `Matrix.sum_mixedOrdered_eq_triTree`, `Matrix.sum_stackMult_triTree`,
  `Matrix.sum_pureMixed_triTree`
-/

public section
namespace Matrix
/-- Inner stack contraction sum `I(s₀, s₁)` over the third stack `(a, b, c)`. -/
def innerSum (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) : ℕ :=
  ∑ a : Fin 280, ∑ b : Fin 280, ∑ c : Fin 280,
    stackMult a b c * bandWeight s₀.1 s₁.1 a *
      bandWeight s₀.2.1 s₁.2.1 b * bandWeight s₀.2.2 s₁.2.2 c

/-- Unfolding lemma for `Matrix.innerSum`. -/
lemma innerSum_def (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) :
    innerSum s₀ s₁ =
      ∑ a : Fin 280, ∑ b : Fin 280, ∑ c : Fin 280,
        stackMult a b c * bandWeight s₀.1 s₁.1 a *
          bandWeight s₀.2.1 s₁.2.1 b * bandWeight s₀.2.2 s₁.2.2 c := by
  unfold innerSum; rfl
end Matrix
end

@[expose] public section
namespace Matrix

section TensorReduction

/-- Canonical reference mixed stack `s0Star = (0, 17, 64)`. -/
def s0Star : Fin 280 × Fin 280 × Fin 280 := (0, (mix0Pair 0).1, (mix0Pair 0).2)

/-- Explicit numeric value of `Matrix.s0Star`. -/
@[simp]
lemma s0Star_eq : s0Star = (0, 17, 64) := rfl

/-- Packed 36-bit codes of `Stab(0)` elements mapping `(17, 64)` to `Matrix.mix0Pair t`. -/
def stab0MixTable : ℕ := packWords 288 [
  0x786354210876354210768534210786534210876534210768543210786543210876543210,
  0x354876210534768210534786210534876210543768210543786210543876210768354210,
  0x768534120786534120876534120768543120786543120876543120354768210354786210,
  0x534786120534876120543768120543786120543876120768354120786354120876354120,
  0x543786102354876102534876102543876102354768120354786120354876120534768120,
  0x876354102876534102876543102354768102534768102543768102354786102534786102,
  0x000000000000000000768354102768534102768543102786354102786534102786543102]

/-- 36-bit inverse code of a `Stab(0)` permutation sending `s0Star` to `(0, mix0Pair t)`. -/
def stab0MixCode (t : ℕ) : ℕ :=
  (stab0MixTable >>> (36 * t)) % 68719476736

private theorem stab0MixCode_spec (t : Fin 54) :
    validPerm9Code (stab0MixCode t.val) = true ∧
      actPartFast (stab0MixCode t.val) 0 = 0 ∧
      actPartFast (stab0MixCode t.val) (mix0Pair 0).1.val = (mix0Pair t).1.val ∧
      actPartFast (stab0MixCode t.val) (mix0Pair 0).2.val = (mix0Pair t).2.val := by
  have hcheck : checkPow2
      (fun n ↦ if Nat.ble 54 n then true else
        let c := stab0MixCode n
        validPerm9Code c && Nat.beq (actPartFast c 0) 0 &&
          Nat.beq (actPartFast c (mix0P1 0)) (mix0P1 n) &&
          Nat.beq (actPartFast c (mix0P2 0)) (mix0P2 n)) 6 0 = true := by
    decide
  have ht := forall_of_checkPow2 hcheck t.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le t.isLt (by decide))
  have hble : Nat.ble 54 t.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at ht
  exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

/-- Explicit `Stab(0)` permutation sending `s0Star` to `(0, (mix0Pair t).1, (mix0Pair t).2)`. -/
noncomputable def stab0Mix (t : Fin 54) : Equiv.Perm (Fin 9) :=
  perm9OfCode (stab0MixCode t.val)

/-- `Matrix.stab0Mix t` maps `Matrix.s0Star` to `(0, (mix0Pair t).1, (mix0Pair t).2)`. -/
theorem stab0Mix_act (t : Fin 54) :
    actPart (stab0Mix t) s0Star.1 = 0 ∧
      actPart (stab0Mix t) s0Star.2.1 = (mix0Pair t).1 ∧
      actPart (stab0Mix t) s0Star.2.2 = (mix0Pair t).2 := by
  have h := stab0MixCode_spec t
  exact ⟨actPart_perm9OfCode_eq h.1 h.2.1, actPart_perm9OfCode_eq h.1 h.2.2.1,
    actPart_perm9OfCode_eq h.1 h.2.2.2⟩

/-- `Matrix.innerSum` is $S_9$-invariant. -/
theorem innerSum_actPart (g : Equiv.Perm (Fin 9)) (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) :
    innerSum (actPart g s₀.1, actPart g s₀.2.1, actPart g s₀.2.2)
      (actPart g s₁.1, actPart g s₁.2.1, actPart g s₁.2.2) = innerSum s₀ s₁ := by
  unfold innerSum
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun a ↦ ?_
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun b ↦ ?_
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun c ↦ ?_
  simp only [actPartEquiv_symm_apply]
  have hs := stackMult_actPart g⁻¹ a b c
  have h1 := bandWeight_actPart g⁻¹ (actPart g s₀.1) (actPart g s₁.1) a
  have h2 := bandWeight_actPart g⁻¹ (actPart g s₀.2.1) (actPart g s₁.2.1) b
  have h3 := bandWeight_actPart g⁻¹ (actPart g s₀.2.2) (actPart g s₁.2.2) c
  simp only [← actPart_mul, inv_mul_cancel, actPart_one] at h1 h2 h3
  rw [hs, h1, h2, h3]

/-- `Matrix.innerSum` is symmetric in its two stack arguments `s₀` and `s₁`. -/
theorem innerSum_swap (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) :
    innerSum s₁ s₀ = innerSum s₀ s₁ := by
  unfold innerSum
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [bandWeight_swap01 s₁.1 s₀.1 a, bandWeight_swap01 s₁.2.1 s₀.2.1 b,
    bandWeight_swap01 s₁.2.2 s₀.2.2 c]

/-- `Matrix.innerSum` is invariant under simultaneously swapping coordinates 0 and 1. -/
theorem innerSum_swap01 (a₀ b₀ c₀ a₁ b₁ c₁ : Fin 280) :
    innerSum (b₀, a₀, c₀) (b₁, a₁, c₁) = innerSum (a₀, b₀, c₀) (a₁, b₁, c₁) := by
  unfold innerSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stackMult_swap01]
  ring

/-- `Matrix.innerSum` is invariant under simultaneously swapping coordinates 1 and 2. -/
theorem innerSum_swap12 (a₀ b₀ c₀ a₁ b₁ c₁ : Fin 280) :
    innerSum (a₀, c₀, b₀) (a₁, c₁, b₁) = innerSum (a₀, b₀, c₀) (a₁, b₁, c₁) := by
  unfold innerSum
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stackMult_swap12]
  ring

/-- Helper: apply a coordinate permutation `π : Equiv.Perm (Fin 3)` to a triple. -/
def permTriple (π : Equiv.Perm (Fin 3)) (s : Fin 280 × Fin 280 × Fin 280) :
    Fin 280 × Fin 280 × Fin 280 :=
  let f : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2
  (f (π.symm 0), f (π.symm 1), f (π.symm 2))

/-- Unfolding lemma for `Matrix.permTriple`. -/
lemma permTriple_def (π : Equiv.Perm (Fin 3)) (s : Fin 280 × Fin 280 × Fin 280) :
    permTriple π s =
      let f : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2
      (f (π.symm 0), f (π.symm 1), f (π.symm 2)) :=
  rfl

/-- Identity law for `Matrix.permTriple`. -/
@[simp]
lemma permTriple_one (s : Fin 280 × Fin 280 × Fin 280) : permTriple 1 s = s := rfl

/-- Composition law for `Matrix.permTriple`. -/
@[simp]
lemma permTriple_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (s : Fin 280 × Fin 280 × Fin 280) :
    permTriple (π₁ * π₂) s = permTriple π₁ (permTriple π₂ s) := by
  let f : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => s.1 | 1 => s.2.1 | 2 => s.2.2
  have h : ∀ i : Fin 3,
      (match i with | 0 => f (π₂.symm 0) | 1 => f (π₂.symm 1) | 2 => f (π₂.symm 2)) =
        f (π₂.symm i) := fun i ↦ by fin_cases i <;> rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (h (π₁.symm 0)).symm
  · exact (h (π₁.symm 1)).symm
  · exact (h (π₁.symm 2)).symm

/-- `Matrix.innerSum` is invariant under simultaneous band permutation `π : Equiv.Perm (Fin 3)`. -/
theorem innerSum_permTriple (π : Equiv.Perm (Fin 3)) (s₀ s₁ : Fin 280 × Fin 280 × Fin 280) :
    innerSum (permTriple π s₀) (permTriple π s₁) = innerSum s₀ s₁ := by
  rcases s₀ with ⟨a₀, b₀, c₀⟩; rcases s₁ with ⟨a₁, b₁, c₁⟩
  have hgen : ∀ (F : (Fin 280 × Fin 280 × Fin 280) → (Fin 280 × Fin 280 × Fin 280) → ℕ),
      (∀ x₀ y₀ z₀ x₁ y₁ z₁, F (y₀, x₀, z₀) (y₁, x₁, z₁) = F (x₀, y₀, z₀) (x₁, y₁, z₁)) →
      (∀ x₀ y₀ z₀ x₁ y₁ z₁, F (x₀, z₀, y₀) (x₁, z₁, y₁) = F (x₀, y₀, z₀) (x₁, y₁, z₁)) →
      F (permTriple π (a₀, b₀, c₀)) (permTriple π (a₁, b₁, c₁)) = F (a₀, b₀, c₀) (a₁, b₁, c₁) := by
    intro F h01 h12
    let f₀ : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => a₀ | 1 => b₀ | 2 => c₀
    let f₁ : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => a₁ | 1 => b₁ | 2 => c₁
    have hmain : ∀ i0 i1 i2 : Fin 3, i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
        F (f₀ i0, f₀ i1, f₀ i2) (f₁ i0, f₁ i1, f₁ i2) = F (a₀, b₀, c₀) (a₁, b₁, c₁) := by
      intro i0 i1 i2 hne01 hne02 hne12
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
      all_goals try exact absurd rfl hne01
      all_goals try exact absurd rfl hne02
      all_goals try exact absurd rfl hne12
      all_goals dsimp only [f₀, f₁]
      · exact h12 a₀ b₀ c₀ a₁ b₁ c₁
      · exact h01 a₀ b₀ c₀ a₁ b₁ c₁
      · rw [h12, h01]
      · rw [h01, h12]
      · rw [h01, h12, h01]
    exact hmain (π.symm 0) (π.symm 1) (π.symm 2)
      (fun h ↦ absurd (π.symm.injective h) (by decide))
      (fun h ↦ absurd (π.symm.injective h) (by decide))
      (fun h ↦ absurd (π.symm.injective h) (by decide))
  exact hgen innerSum innerSum_swap01 innerSum_swap12

/-- Ordered mixed stack at `(p, t) : Fin 280 × Fin 54`. -/
noncomputable def mixStack (p : Fin 280) (t : Fin 54) : Fin 280 × Fin 280 × Fin 280 :=
  (p, actPart (permOfIdx p) (mix0Pair t).1, actPart (permOfIdx p) (mix0Pair t).2)

/-- Exact Pure-Pure / Pure-Mixed / Mixed-Mixed decomposition of `Matrix.sudokuTensorSum`. -/
theorem sudokuTensorSum_decomp :
    sudokuTensorSum =
      3360 * (12 * ∑ p : Fin 280, innerSum (0, 0, 0) (p, p, p)) +
      6720 * (6 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t)) +
      90720 * (6 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum s0Star (mixStack p t)) := by
  have hbase : sudokuTensorSum =
      ∑ a0 : Fin 280, ∑ b0 : Fin 280, ∑ c0 : Fin 280,
      ∑ a1 : Fin 280, ∑ b1 : Fin 280, ∑ c1 : Fin 280,
        stackMult a0 b0 c0 * stackMult a1 b1 c1 * innerSum (a0, b0, c0) (a1, b1, c1) := by
    rw [sudokuTensorSum_def]
    refine Finset.sum_congr rfl fun a0 _ ↦ Finset.sum_congr rfl fun b0 _ ↦
      Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun a1 _ ↦
      Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun c1 _ ↦ ?_
    rw [innerSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c2 _ ↦ by ring
  let outerF (s₀ : Fin 280 × Fin 280 × Fin 280) : ℕ :=
    ∑ a1 : Fin 280, ∑ b1 : Fin 280, ∑ c1 : Fin 280,
      stackMult a1 b1 c1 * innerSum s₀ (a1, b1, c1)
  have houter_act : ∀ (g : Equiv.Perm (Fin 9)) (s₀ : Fin 280 × Fin 280 × Fin 280),
      outerF (actPart g s₀.1, actPart g s₀.2.1, actPart g s₀.2.2) = outerF s₀ := by
    intro g s₀
    simp only [outerF]
    refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun a1 ↦ ?_
    refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun b1 ↦ ?_
    refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun c1 ↦ ?_
    simp only [actPartEquiv_symm_apply]
    have h1 := stackMult_actPart g⁻¹ a1 b1 c1
    have h2 := innerSum_actPart g⁻¹
      (actPart g s₀.1, actPart g s₀.2.1, actPart g s₀.2.2) (a1, b1, c1)
    simp only [← actPart_mul, inv_mul_cancel, actPart_one] at h2
    rw [h1, h2]
  have houter_split : ∀ s₀, outerF s₀ =
      (12 * ∑ p : Fin 280, innerSum s₀ (p, p, p)) +
      (6 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum s₀ (mixStack p t)) := fun s₀ ↦ by
    simp only [outerF]
    have h1 : ∀ a1 : Fin 280,
        (∑ b1 : Fin 280, ∑ c1 : Fin 280, stackMult a1 b1 c1 * innerSum s₀ (a1, b1, c1)) =
          12 * innerSum s₀ (a1, a1, a1) +
            6 * ∑ t : Fin 54, innerSum s₀ (mixStack a1 t) := fun a1 ↦
      sum_stackMult_eq a1 (fun b1 c1 ↦ innerSum s₀ (a1, b1, c1))
    rw [Finset.sum_congr rfl fun a1 _ ↦ h1 a1, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hpure_const : ∀ p : Fin 280, outerF (p, p, p) = outerF (0, 0, 0) := fun p ↦ by
    have h := houter_act (permOfIdx p) (0, 0, 0)
    rw [actPart_permOfIdx_zero] at h
    exact h
  have hmix_const : ∀ p : Fin 280, ∀ t : Fin 54,
      outerF (mixStack p t) = outerF s0Star := fun p t ↦ by
    have h1 := houter_act (permOfIdx p * stab0Mix t) s0Star
    have hact := stab0Mix_act t
    have hc1 : actPart (permOfIdx p * stab0Mix t) s0Star.1 = p := by
      rw [actPart_mul, hact.1, actPart_permOfIdx_zero]
    have hc2 : actPart (permOfIdx p * stab0Mix t) s0Star.2.1 =
        actPart (permOfIdx p) (mix0Pair t).1 := by
      rw [actPart_mul, hact.2.1]
    have hc3 : actPart (permOfIdx p * stab0Mix t) s0Star.2.2 =
        actPart (permOfIdx p) (mix0Pair t).2 := by
      rw [actPart_mul, hact.2.2]
    rw [hc1, hc2, hc3] at h1
    dsimp only [mixStack]
    exact h1
  have hsc : ∀ (n c : ℕ), (∑ _ : Fin n, c) = n * c := fun n c ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpm_sym :
      90720 * (12 * ∑ p : Fin 280, innerSum s0Star (p, p, p)) =
        3360 * (6 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t)) := by
    have hL : (∑ p0 : Fin 280, ∑ t0 : Fin 54, ∑ p1 : Fin 280,
          72 * innerSum (mixStack p0 t0) (p1, p1, p1)) =
        90720 * (12 * ∑ p : Fin 280, innerSum s0Star (p, p, p)) := by
      have hterm : ∀ p0 : Fin 280, ∀ t0 : Fin 54,
          (∑ p1 : Fin 280, 72 * innerSum (mixStack p0 t0) (p1, p1, p1)) =
            72 * ∑ p : Fin 280, innerSum s0Star (p, p, p) := fun p0 t0 ↦ by
        rw [← Finset.mul_sum]
        refine congrArg (72 * ·) ?_
        let g := permOfIdx p0 * stab0Mix t0
        have hact := stab0Mix_act t0
        refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun p1 ↦ ?_
        simp only [actPartEquiv_symm_apply]
        have h := innerSum_actPart g⁻¹ (mixStack p0 t0) (p1, p1, p1)
        have hc1 : actPart g⁻¹ (mixStack p0 t0).1 = s0Star.1 := by
          have : actPart g s0Star.1 = p0 := by
            simp only [g, actPart_mul, hact.1, actPart_permOfIdx_zero]
          dsimp only [mixStack]
          rw [← this, ← actPart_mul, inv_mul_cancel, actPart_one]
        have hc2 : actPart g⁻¹ (mixStack p0 t0).2.1 = s0Star.2.1 := by
          have : actPart g s0Star.2.1 = actPart (permOfIdx p0) (mix0Pair t0).1 := by
            simp only [g, actPart_mul, hact.2.1]
          dsimp only [mixStack]
          rw [← this, ← actPart_mul, inv_mul_cancel, actPart_one]
        have hc3 : actPart g⁻¹ (mixStack p0 t0).2.2 = s0Star.2.2 := by
          have : actPart g s0Star.2.2 = actPart (permOfIdx p0) (mix0Pair t0).2 := by
            simp only [g, actPart_mul, hact.2.2]
          dsimp only [mixStack]
          rw [← this, ← actPart_mul, inv_mul_cancel, actPart_one]
        rw [hc1, hc2, hc3, Prod.mk.eta] at h
        dsimp only at h
        exact h.symm
      rw [Finset.sum_congr rfl fun p0 _ ↦ Finset.sum_congr rfl fun t0 _ ↦ hterm p0 t0]
      simp_rw [hsc]
      generalize (∑ p : Fin 280, innerSum s0Star (p, p, p)) = X
      ring
    have hR : (∑ p1 : Fin 280, ∑ p0 : Fin 280, ∑ t0 : Fin 54,
          72 * innerSum (p1, p1, p1) (mixStack p0 t0)) =
        3360 * (6 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t)) := by
      have hterm : ∀ p1 : Fin 280,
          (∑ p0 : Fin 280, ∑ t0 : Fin 54, 72 * innerSum (p1, p1, p1) (mixStack p0 t0)) =
            72 * ∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t) := fun p1 ↦ by
        rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
        refine congrArg (72 * ·) ?_
        let g := permOfIdx p1
        have hsum_all : ∀ s₀ : Fin 280 × Fin 280 × Fin 280,
            6 * (∑ p : Fin 280, ∑ t : Fin 54, innerSum s₀ (mixStack p t)) +
              12 * (∑ p : Fin 280, innerSum s₀ (p, p, p)) = outerF s₀ := fun s₀ ↦ by
          rw [houter_split s₀]; exact Nat.add_comm _ _
        have hpure_eq : (∑ p : Fin 280, innerSum (p1, p1, p1) (p, p, p)) =
            ∑ p : Fin 280, innerSum (0, 0, 0) (p, p, p) := by
          refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun p ↦ ?_
          simp only [actPartEquiv_symm_apply]
          have h := innerSum_actPart g⁻¹ (p1, p1, p1) (p, p, p)
          have h0 : actPart g⁻¹ p1 = 0 := by
            have : actPart g 0 = p1 := actPart_permOfIdx_zero p1
            rw [← this, ← actPart_mul, inv_mul_cancel, actPart_one]
          rw [h0] at h
          dsimp only at h
          exact h.symm
        have h1 := hsum_all (p1, p1, p1)
        have h2 := hsum_all (0, 0, 0)
        rw [hpure_const p1, hpure_eq] at h1
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
          (Nat.add_right_cancel (h1.trans h2.symm))
      rw [Finset.sum_congr rfl fun p1 _ ↦ hterm p1, hsc]
      generalize (∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t)) = X
      ring
    rw [← hL, ← hR]
    calc (∑ p0 : Fin 280, ∑ t0 : Fin 54, ∑ p1 : Fin 280,
            72 * innerSum (mixStack p0 t0) (p1, p1, p1))
        = ∑ p0 : Fin 280, ∑ p1 : Fin 280, ∑ t0 : Fin 54,
            72 * innerSum (mixStack p0 t0) (p1, p1, p1) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p1 : Fin 280, ∑ p0 : Fin 280, ∑ t0 : Fin 54,
            72 * innerSum (mixStack p0 t0) (p1, p1, p1) := Finset.sum_comm
      _ = ∑ p1 : Fin 280, ∑ p0 : Fin 280, ∑ t0 : Fin 54,
            72 * innerSum (p1, p1, p1) (mixStack p0 t0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ congrArg (72 * ·) (innerSum_swap _ _)
  rw [hbase]
  have hrewrite : (∑ a0 : Fin 280, ∑ b0 : Fin 280, ∑ c0 : Fin 280,
      ∑ a1 : Fin 280, ∑ b1 : Fin 280, ∑ c1 : Fin 280,
        stackMult a0 b0 c0 * stackMult a1 b1 c1 * innerSum (a0, b0, c0) (a1, b1, c1)) =
      ∑ a0 : Fin 280, ∑ b0 : Fin 280, ∑ c0 : Fin 280,
        stackMult a0 b0 c0 * outerF (a0, b0, c0) := by
    refine Finset.sum_congr rfl fun a0 _ ↦ Finset.sum_congr rfl fun b0 _ ↦
      Finset.sum_congr rfl fun c0 _ ↦ ?_
    simp only [outerF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
      Finset.sum_congr rfl fun c1 _ ↦ mul_assoc _ _ _
  rw [hrewrite]
  have hstep : ∀ a0 : Fin 280,
      (∑ b0 : Fin 280, ∑ c0 : Fin 280, stackMult a0 b0 c0 * outerF (a0, b0, c0)) =
        12 * outerF (0, 0, 0) + 6 * (54 * outerF s0Star) := fun a0 ↦ by
    rw [sum_stackMult_eq a0 (fun b0 c0 ↦ outerF (a0, b0, c0)), hpure_const a0]
    refine congrArg (12 * outerF (0, 0, 0) + 6 * ·) ?_
    have hm : ∀ t : Fin 54, outerF (a0, actPart (permOfIdx a0) (mix0Pair t).1,
        actPart (permOfIdx a0) (mix0Pair t).2) = outerF s0Star := fun t ↦ hmix_const a0 t
    rw [Finset.sum_congr rfl fun t _ ↦ hm t, hsc]
  rw [Finset.sum_congr rfl fun a0 _ ↦ hstep a0, hsc, houter_split (0, 0, 0), houter_split s0Star]
  have hfin : ∀ sPP sMP sPM sMM : ℕ, 90720 * (12 * sMP) = 3360 * (6 * sPM) →
      280 * (12 * (12 * sPP + 6 * sPM) + 6 * (54 * (12 * sMP + 6 * sMM))) =
        3360 * (12 * sPP) + 6720 * (6 * sPM) + 90720 * (6 * sMM) := fun _ _ _ _ h ↦ by linarith
  exact hfin _ _ _ _ hpm_sym
end TensorReduction

section Triples2520

/-- Balanced binary tree of 240-bit leaves, each packing 8 triples of 10-bit indices. -/
inductive CTree where
  | leaf (w : ℕ) : CTree
  | node (l r : CTree) : CTree

/-- Four-leaf balanced subtree constructor for `Matrix.CTree`. -/
def mkL4 (a b c d : ℕ) : CTree :=
  .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d))

/-- Eight-leaf balanced subtree constructor for `Matrix.CTree`. -/
def mkL8 (a b c d e f g h : ℕ) : CTree :=
  .node (mkL4 a b c d) (mkL4 e f g h)

/-- Quarter 0 of the 2,520 strictly increasing mixed triples (79 leaves = 632 triples). -/
def triQ0 : CTree :=
  .node
  (.node
    (.node
      (.node
        (mkL8
            0x0c8260003c094000a41d00033070000f41b0002c04c000d8120004004400
            0x1e06100065164001bc580007915c001a04f00072138001f04d0002809c00
            0x3ec8f001052380043c8d000fc21400418840011020c00190630006e18800
            0x0d01a0043e064010881300437040011040f004fa2dc00410b60010e2d400
            0x1e8550045e13c011cc4c0047d12c010c8300043c0bc010c41e0041f07401
            0x3a085004f221001444820046e1b0011e06b0046d1680116c590047015801
            0x0b4100084203802398c1004f030001438bf004e7264013c4980050f25c01
            0x1f84a0083c0e4020e8280083b078020801c0082a068020fc180082304802)
        (mkL8
            0x1e07500876190021dc5a0085c16002198560087b1500217c4e0086913002
            0x3c0ca0090432402374a3008f128802414a1008de214023cc830090720802
            0x1141e00c2106c030ac1900c35060030901100c2e03c030e00e00cdc32c02
            0x1745700c67154031c45400c60134031a84b00c741280310c3200c440a003
            0x39cac00cfb2ac0337c8400ce920c033f48200c7f1b8032006400c8116803
            0x0c4140101804c040e40d0104303004370d500ce6350033e8d300cdd2b403
            0x1504f01075124041fc48010330b8040f42d01034090040f8230102705404
            0x3508e01111230041bc6a010791a4041c0600107a17c0418c510106d14004))
      (mkL8
          0x1100b0150e37404378d2010df3200432499010d32600444096010ca23c04
          0x0f437014380a4050a8240143f08805098160143b05005064120142f03405
          0x1d06501466180051ec5e01462148051dc5001455138051ac490148011c05
          0x3a4be014bf28c0534ca201506280053008f014d52340541c8c014791cc05
          0x0d4220182505c06114140181a044060c00c0183a02c06410e7014e834805
          0x1845301881140061584d0186c120061d847018410cc06108290182b08c06
          0x3f0aa018c12380632c8d018fd230061f46f0187e1940619c5f0187117806
          0x06c1001c25034071140a01cfa3c4063c8c8018f32f8062fcad018c92b006))
    (.node
      (mkL8
          0x1844901c81118070f83601c3f0b0070b82001c3807c070c01601c3a05407
          0x3cc9601c7a1c8071ec6801c6a170071d05b01c6c148071d85101c5713007
          0x3ecf001cfc348073f4b401cb528c07350a101cf2280072d89901cd525c07
          0x0d42c0202d084081081f0202f05c08110150201c03c080980c0203b02808
          0x1a45d0207e16c081ac5302080144081604b02062120081dc46020400d008
          0x2d4ad020ca2ac083a0aa020b72600832c97020e9258081f070020711a008
          0x0e41702443058090740e0242702c090c40a0250539808418c8021072d008
          0x1fc52024591280918c470246d118090d82b024400a8090dc210244108009)
      (mkL8
          0x2dca2024c12840937ca00247219c091f06602473174091f45c0247514c09
          0x0cc19028290600a43cdc025102f809444b4024b62b009300ab024de2a809
          0x44c510289a13c0a2904e028ae1340a0f0240283208c0a0a0220283d0680a
          0x25c8b028a12280a2ac89028fe1740a4205c0291216c0a3fc53029091480a
          0x0d01b02c1f0600b3e8ba029042e40a438b8028962540a28094028aa24c0a
          0x4505002c9013c0b2944c02caf12c0b0f02e02c320b40b0b01e02c3e0700b
          0x2348b02ca22200b2b08702cea19c0b3d06602d121940b3ac5302cf51480b
          0x0a81b030200640c398c402cf030c0b438c202ca02780b2a89d02c9f2300b)))
  (.node
    (.node
      (.node
        (mkL8
            0x42850030911380c26c4c030b01280c0f038030370a00c0d81e0303f0740c
            0x2388a030982200c2b486030e01c40c3d070031081bc0c38453030f61440c
            0x0ac1c034210680d370ce030f03340c410cc030aa29c0c2a096030a92300c
            0x40050034921340d2704b034a61280d10832034410a00d1001e034350740d
            0x23c890349921c0d28c86034e01ec0d3a87a034fe1e40d38852034ec1440d
            0x088150382c0500e370d8034e635c0d3e8d6034b12800d2c896034b32300d
            0x4505a0388613c0e29c49038b11200e0f430038330bc0e0f826038340940e
            0x2b0910389520c0e27c82038cc19c0e35866039131900e3345d038d71700e)
        (mkL8
            0x08c1603c360500f438e0038e13480e388c8038a12700e2ac9b038a22480e
            0x4285a03c871380f2744903cb211c0f0f43a03c390a40f0fc2703c2a0940f
            0x2b49003c942100f2a48203cc21c40f3587003d091b80f30c5d03cd816c0f
            0x090170404005010410ea03ceb3480f3b0be03cab2940f2989703c982480f
            0x4005a040881341027848040a811c1011033040430a4100d4270402b09810
            0x28c9004093214102cc82040c21ec103307a040ff1e0103105c040ce16c10
            0x0b41604437054113e8f4040f5320103d8be040af284102c0970409924410
            0x3d864044891301124c49044b3118110f83b0443f0c4110bc200443907c11))
      (mkL8
          0x2988d0449e210112a083044b81c41135c6f044f51b8112e467044d819411
          0x0b81704841054123f8f0044ff34811400b4044ac290112b49a0449c23811
          0x3b0640488a12c1225048048a91181211434048350c4120c0210484307c12
          0x2c08d0489d214122c883048b81ec1233479048eb1e0122e866048ce19412
          0x0e01704c4205813420e60490932012428b4048ae2881228c9a0489b23c12
          0x3886e04c8b128132544704c9f118130ec2b04c450a8130e82104c4408013
          0x2bc8e04ca7214132c48404cb91e81330c7904ce11e0132e87004cc41bc13
          0x0c8200502807c14448dc04d132f813450b404ca4264132b89804ca523c13))
    (.node
      (mkL8
          0x4485e050c21641433058050d615c14404490510b12014454470503c08414
          0x3ec92051052441443c90050bf22c143248a050d3224143f8600510817c14
          0x3dc4805516118150f02b054320a8150a41e054be2f414320bc050d22ec14
          0x35087054ea1a8153d069055121a0152e059054cd1581535c55054ed12415
          0x320c6054d23141531cb4054e7270153c49b0550f268152d48b054ca22015
          0x30c56058d81501638c49058f811c16430460583c0d4160d0280583307816
          0x414a4058b62281630088058d52181638074058f41cc1642072058b916016
          0x0fc3205c3e0a0170f41e05cd233c16340be058d12d016374a6058f129416)
      (.node
        (.node
          (.leaf 0x3a87d05cfe1f0172e85705cc4154173385405ce4120173b84705d0211817)
          (.node
            (.leaf 0x36cb405cdd2c01739caf05cfb2b8172dc8905cc121c1732c8605ce01f817)
            (.leaf 0x33c53060d91481810030060360bc18104260603709418364c805cda2f817)))
        (mkL4
            0x31c82060a41a8182b869061151901829460060af17c184585a0608616418
            0x43ce0060c93101834cc3060ca2e818350b9060e32a818390a0060bd20c18
            0x4305a064871601931453064da144191003a064390b019108270642d09419
            0x3b896064bc21019344820649a1d0192b8730650b1b81926c60064b017819))))

/-- Quarter 1 of the 2,520 strictly increasing mixed triples (79 leaves = 632 triples). -/
def triQ1 : CTree :=
  .node
  (.node
    (.node
      (.node
        (mkL8
            0x0e0270682e0981a414ea064d333419338bf064c02e819354b8064ed2a819
            0x2705f068a61781a4085a0688815c1a31852068d01441a11036068430b01a
            0x32cb8068f72801a3e096068bb2141a36c820689a1f81a2907d069011e01a
            0x1043b06c420c41b0bc2306c390881b3ecf4068d73241a360bf068c12e41a
            0x2bc7206cf71b81b2446a06cb01a01b3e06406c891581b2ec5306cdb1401b
            0x354c206cc42d81b338b506d012a81b4088c06cc62101b3408306c901d01b
            0x2f052070d11401c11437070380c41c0c024070430881c3f8f106cd43301b
            0x36883070901f81c2947c070ed1e01c24869070a61a01c3b8640708a1541c)
        (mkL8
            0x420e7070d63281c32cc2070c32dc1c360b50710b2801c4308c070c52141c
            0x3906e0748b1501d2f451074c71401d0ec2e074450b41d0e8240744408c1d
            0x4588c074cf2141d36484074911f41d26c7c074e31e01d248730749c1c81d
            0x42c4b079151281e448dd074cc3041d358c0074cd2dc1d35cb6075152581d
            0x44086078e018c1e3a862078f41841e3fc56079091541e44c54079011301e
            0x370bd078e62f01e3c0bb078dd2541e39c94078f124c1e3f0880790621c1e
            0x2e06307ceb1801f3d45f07ccf1301f3644b07d171181f0f42b07c330a81f
            0x34c9d07d102681f2d49507ce82481f3c89107ccc1b01f3586b07d131a01f))
      (mkL8
          0x3684a0810d118200f435080340a420398e407cf038c1f394b407cc92781f
          0x3cc90080c21d82035875081091c8202e462080e1180203d85e080c513020
          0x3c0ed080ee370203bcb4080bf2a02034ca708106290202d894080de24820
          0x2e861084e217c213b05e084c612c213404a08503118210fc330843e0a421
          0x324b1084fc2b8212dc93084df244213a490084c2200213307f084ff1f021
          0x2c45508917140221002e088360b4223dce6084f8370213e4b4084bf2c821
          0x3948c088a41b0222b86b089151942224063088ed174223dc5c088a715822
          0x39ce2088f138422440c2088e82e8223c8b9088c52ac22318a1088bd23422))
    (.node
      (mkL8
          0x2446208ce3174233e05b08c9d158232c85408d0d140231003808c370b023
          0x3ccb808ccf2ac233409708cbc238233bc8c08c9a1d8232b87508d0b1bc23
          0x2a054091031402410836090410b0243c4eb08cec37423418cc08cde2e823
          0x3e48c0909a200242907f091011e42424861090e4170243b85b0909e15424
          0x3d4e7090f6374243f0d6090df2e4243a4b8090d92842436897090bb23c24
          0x21c6c094b21a0253686509493180252ec5d094f91682510c3b094440c425
          0x3b0b5095012ac253908e094ee2342540c82094861d8252c472094d91bc25
          0x2f05c098ef16826114390983a0c4263c8ea094f3380253fcd3094e22d825)
      (mkL8
          0x43482098862002629c7c098cf1e4262206b098a81a026340650989417c26
          0x3d0e8098e938026424c9098e12dc263d8b50990b2842638c8f098f823426
          0x2207509c9e1c8273186f09c95178272f45b09ce5168270ec3009c450bc27
          0x3d4b609d1525c273b48f09cf72382745c8209c871fc272747c09cc51e427
          0x450540a0ed138283dc4d0a116128283a8df09cf43782744cbf09ceb2dc27
          0x3a08a0a0f222428444860a0e01b4283f86c0a1081ac283ac580a0f515c28
          0x3644d0a51711c29370c70a0fa31828410c50a0dd27c283ec9e0a10527428
          0x444900a4c21b4293fc6a0a5091a429334620a4d7184294505e0a4cf13829)))
  (.node
    (.node
      (.node
        (mkL8
            0x3e8e40a50438c29394be0a4bf27c293f09c0a50626c29328940a4d424c29
            0x3d4730a8c31b02a3846a0a90a1a02a2ec4e0a8db1282a3e4470a83e0d42a
            0x2d4a90a8d429c2a3c8a50a8c02782a3789c0a9072682a2e0770a8d71d42a
            0x400680acbc1342b3444a0acef11c2b0fc340ad044042a408dc0a9032f82a
            0x3049d0acdf26c2b3f49a0acb82042b3347f0aceb1f42b3106b0ace21a42b
            0x2c4570b1171442c42cfa0ad0c3702b434be0acb52cc2b328b10ace82bc2b
            0x394960b09a1b42c404670b10b1982c294620b0af1842c4585b0b0a71602c
            0x3ece20b1053842c3f0c40b10630c2c444b80b0bb2b02c2f0a20b0c725c2c)
        (mkL8
            0x3dc700b49b1b02d38c670b50c1942d24c580b4b31502d3e4510b4410e02d
            0x378c40b5073082d33cac0b4c62602d40c960b4d12342d240770b4af1d42d
            0x408650b89415c2e2a4540b8ef1442e108370b9053fc2d400dd0b4f23342d
            0x314990b90d2582e36c8d0b8902042e2947f0b8ed1e82e2706b0b8e41982e
            0x36c5b0bc430e82f424fb0b90a3742e3a0d70b8df30c2e3f4c20b8d92882e
            0x218770bcb11cc2f364700bc9d1a82f314670bd0d1902f224620bcb31782f
            0x41ce00bceb3502f388c00bd002fc2f3b4ac0bce42602f408970bcef20c2f
            0x278690c0c61983040c640c08a184302a45e0c0d116c30110390c1063f82f))
      (mkL8
          0x428bf0c0f72883038c990c10c25c303e4830c0862043029c7d0c0cf1e830
          0x2f0700c49f1a03131c650c4e519031420fc0c0fd380303d4ca0c0e130430
          0x42c980c5162343145c830c4891fc3124c7d0c4bb1e831228750c4941cc31
          0x3e04d0c90c12c323f8df0c508378313fcc10c50930031450b50c50126431
          0x41c870c8ea1dc323f8760c9121d432384590c8f615c32428550c8e313c32
          0x398d10c8fa34032438cf0c8e72a4323eca80c90f29c323788b0c8f322432
          0x3fc740cd131cc3330c630ccd8184334285f0ccc513c333684d0cd0d12033
          0x3bcc80ccc92a4333f0a60cd1029433300950ccd524c3341c910cccc1dc33))
    (.node
      (mkL8
          0x2e46d0d0d81ac343d8690d0bb13c3436c4b0d0f9120343e8ee0cd0e3b433
          0x3a0a60d111290342d89f0d0d5274343cc9b0d0cd1d8343ac740d1141c834
          0x400720d4bd1343531c4b0d4e512035439010d1023983440cc80d0ca2a034
          0x32ca70d4e9294353f4a40d4b92043530c800d4e11f835338750d4ec1cc35
          0x2c8570d90d14836454fa0d5163983545cc80d4b62cc35300b20d4de2c035
          0x2f4980d8a41dc36404710d9151c03626c630d8b0184364305c0d89d16436
          0x3ecec0d90f3ac363f0ce0d9103343641cb90d8bb2b436344a10d8ef28036
          0x3b4710dd161bc372446d0dcb01ac373e0660dc93164372cc550dcf914837)
      (.node
        (.node
          (.leaf 0x3a0ce0dd11330373ccc30dcc52b437340a20dd032803731c8e0dca51d837)
          (.node
            (.leaf 0x298750e0ee1c0384086f0e09515c3827c550e0e51483843cff0dd0039c37)
            (.leaf 0x3f4cc0e0cf28c3845ca00e0da2603836c8e0e0912043826c800e0e31ec38)))
        (mkL4
            0x368660e48918c392cc5f0e4db1703944cfb0e11439c38378d80e0e933438
            0x3b8a20e50228439394840e4a71d03933c710e5171b83921c6d0e4b21a439
            0x27c5f0e8c71703a440fe0e5113a839384d50e4ec32839400c90e4e32b439
            0x3e4840e8872043a2747e0e8c51ec3a2a0730e8d01c03a40c6e0e88b1843a))))

/-- Quarter 2 of the 2,520 strictly increasing mixed triples (79 leaves = 632 triples). -/
def triQ2 : CTree :=
  .node
  (.node
    (.node
      (.node
        (mkL8
            0x448fc0e8fd3a83a3accb0e9143243a3d8c00e8ed28c3a458a10e8f82603a
            0x24c7e0ecbb1ec3b2a4720ecd11bc3b3bc6e0ec8b1ac3b254690ecbd1983b
            0x3fccb0ed133283b428b60ed0128c3b454a20ed0c2383b434840ec892003b
            0x388590f0ec1603c400560f0e413c3c3b84e0f1021303c3f8e90ed123a03b
            0x414b20f10f2c43c37c8b0f0e92283c3f4880f0f42043c420800f1121fc3c
            0x400600f4c613c3d3404e0f5031243d3c0db0f1043683c438d90f0f12cc3c
            0x304950f4cb2503d3f4920f4d62043d4247e0f5131f43d310630f4ce1883d
            0x3444c0f8ef1243e410f80f50e3dc3d3e4d20f4d32cc3d418b00f5102bc3d)
        (mkL8
            0x3a49c0f8d72003e3d47e0f9141f03e2e86d0f8ce1b03e3b06a0f8bc13c3e
            0x4390b0f90c3c03e434d20f8d42c83e3c8b00f9112b83e2dc9f0f8cb2783e
            0x3d87d0fd0a1f03f2e8770fcc41d83f388740fcbd1383f31c4c0fce51243f
            0x45cd20fcd52c43f3ccaf0fd072b83f2dca90fcc12a03f37ca60fcd81fc3f
            0x27063100a6188404085d1009e164402a0581010314c40455040fd163c03f
            0x3f4ba100db2ac403e4aa100bc28c402f499100ae2044042c7b101151e840
            0x3b86710494164412a456104ef14c41414f61010f3d440418d81011035c40
            0x434aa104c628c4131c8f104af200413dc7b105161e4412486d104a61b041))
      (mkL8
          0x27c56108e514c4243d091050a3c4413c8d810511358413a4c4104da2b041
          0x3448f108b01fc423e07a1090c1e442248771089c1d842390711089516042
          0x44d05109143c4423ccd7109073584237cce108d92b44245caa108d026442
          0x3647b10d171e0432206d10ca81a8433406710c8a18c432a46010cd117443
          0x3d8d410d0a34c43388cb10cf82b043430ab10ce428c433948510cb11f843
          0x220771109e1d044318711108b1884427c60110c7174444410810d113d043
          0x3b0c1110f72b444458ab110ee264443bc85110b21f4443687a1110d1e044
          0x2f0711148b1b0452546a114bd19c4544906111073d0443d4d51111434c44))
    (.node
      (mkL8
          0x454ac1150223c4540c85114b31f04536c79114f91e04522876114941d045
          0x1bc551186515046420f3115123c845424d51151335045400b71150b2b445
          0x25890118ab220462848711897218461e0601186e17c461905e1187915846
          0x1e85811c7015c4716c5411d0e2f446410bc118fa2ec462a892118a024446
          0x2809b11c9a230472b08a11ca2224472348611c781a8471b86911c6816847
          0x1c85a1207b16448198571205c15448438c711cf031847398c511caa27047
          0x2a8a6120a5258482908c120ad22c48260891208e21c481e0741207319048
          0x1f4641247c168491c45912467160491745612504344483c0d0120dc33c48)
      (mkL8
          0x370d9124b0280492bc96124ae2304928c8b124992284923c881247e1b849
          0x1e46c1286f1ac4a1e862128701844a17851128681404a3e8db124e636849
          0x390d2128e33204a2ac9e128a12744a2b094128a224c4a240831289a2084a
          0x2908212c791d84b1d46512c7b18c4b1986112c5f1484b1c85012d0e3944a
          0x410ef12cee3484b3b4be12cab2a04b29c9712cad2544b2609312c912104b
          0x24885130ae2084c2006f1307f1944c1c463130671884c180531307c1404c
          0x1cc51134fa3e44c3e0c8130f72f84c2c8a1130b125c4c28c95130992504c
          0x29c8d1349b2104d294831347a1dc4d1ec6d1346b1704d1d45b134691484d)))
  (.node
    (.node
      (.node
        (mkL8
            0x1a8531387d1444e40cf0135023484d404b4134ac2a44d2b49f1349d2384d
            0x2788f138b12344e27085138af20c4e20470138711b44e1b05d1387f16c4e
            0x2005c13c7414c4f1f85213d0d3984e430c81390b2d04e2cca2138a327c4e
            0x2cc9813ca823c4f2c88e13ca62144f2c08413c7719c4f2046613c761744f
            0x2fc8614078174501b85c1406416c5045cdc13d162f84f454b413ca92644f
            0x348ba140c82e4502f8b81410f2545041494140fb24c5034c88140c921c50
            0x3c49e144e7274513508a144ca224512d4861447819c511b8661446516851
            0x2d887148781c4521c0641486f16852348c4144c830c51308b41450f27c51)
        (mkL8
            0x348ce148cd2f852330b4149052a4523c4a8148dd29c523548b148c022452
            0x39cb214cdd2c45332c8b14cc1228532dc8814c7b1b8531e86414c7916853
            0x1f06c150721ac541f4621507318454360c814cd72f853358b414cfb2cc53
            0x34cc6150c931454350bc150ca2ec54388aa150e1280542e083150c220854
            0x3ac96154b921055330821547c1d8551d4681547e18c551a4611550f39454
            0x1d0631586a18856414ef154d33405533cbf154d52f455300bb154ec2a855
            0x32cbd158c12f0563d8a0158f5258562e885158d620856200721587f1a056
            0x3348315c7d1dc571f86d15c6b17c571d45e15cfb3e456368c9158d92fc56))
      (mkL8
          0x40cf115cd434457354c715cc52d85733cb515d002a8573fc8c15cc321057
          0x428a0161092305831085160d720c5820473160741b4581b0601607f17858
          0x2046916476180592005f1650d39c5836cca160cb31c58318b7160d92d458
          0x36cc0164d02dc59368b6165142585944c8c164ce2145936084164771a859
          0x3c492168e72445a374901691022c5a4188a168fc2245a45cdd164d130459
          0x3c89416ce824c5b2d49016c7919c5b1bc6616cf02e85a398b9168dc2e05a
          0x1e471170701945c3c0e216ce63845b380b416d1027c5b34c9c16cc926c5b
          0x3acdc170ea2d05c418a9170d32985c2fca5170f32545c37893170b62445c))
    (.node
      (mkL8
          0x324b0174bf2bc5d3a495174df2505d2dc921747b1bc5d1e865174f03b05c
          0x2e08d178e02305e1f06a178721a45e3d8e6174f53705d3d0b4174fc2cc5d
          0x1cc6817cf13905e39ce31791031c5e3c8bc178e82ec5e310ab178c32845e
          0x418d117cf32f45f378bb17cce2ac5f3349717cb92385f3a88c17c7c1d05f
          0x360a1180d725c602e88f180f4230601f8721807d1a0603c4ee17ced3745f
          0x3f8821847f1dc612006d184f839c603dcdd180fc36c603a4bd180df2f060
          0x3c8ef184f339461408d3184e32d8613b4b5185002ac613848e184eb23461
          0x390b7188f72d462428a1188e223c623d48d189082086220475188761b462)
      (.node
        (.node
          (.leaf 0x3b08f18cf6238634488218c771b0632046b18cf93a0623a4e51890c32462)
          (.node
            (.leaf 0x3c888190e821c643bcdf18cf937863458bf18cee2dc633e0b618d1425c63)
            (.leaf 0x3289119504310643e8c3190dc308644149c190fb26c643749a1911122c64)))
        (mkL4
            0x410e2194fa38465380be19506278653f09d194bf2686544495194d424865
            0x3f8be198f22a066350a6198b52906641c9f198de274663009b1987a1c466
            0x328b019cb52b8673f49f19cdf278673049c19c7b1c06741100198ff37066
            0x2e8ac1a0b928868308971a0e025868428fa19d0937067420be19ce82c867))))

/-- Quarter 3 of the 2,520 strictly increasing mixed triples (78 leaves = 624 triples). -/
def triQ3 : CTree :=
  .node
  (.node
    (.node
      (.node
        (mkL8
            0x3f8961a4cc234691f4741a505390683ece31a106318683f0c51a1112f468
            0x1f8731a90540869404dd1a4f23406941cc71a4de31469338ac1a4c326069
            0x42cdd1a8e83686a3f4c71a8df3186a360a21a8c42646a420961a8d62346a
            0x38cc01ad012fc6b3b0ac1ace12606b3fc971acea20c6b1fc761ad0c3ec6a
            0x3d8a21b0e22646c424971b0f420c6c200751b10640c6b41ce51acee3506b
            0x428981b5132346d448831b50d3f06c3f4e51b0f83286c390c11b10b2fc6c
            0x3cc881b8de2186e40cdf1b50d3786d408c11b50c3006d454b51b5002646d
            0x300901bd0e3386e3e8cd1b8e63306e43ca61b8fb2946e39ca41b9072286e)
        (mkL8
            0x438ec1bcfa3ac6f3a8c81bd102a06f3f0a71bcc92906f41c941bcd52486f
            0x3fce61c0fe32070444a91c0e829c70328a51c0f3278703549c1c0b626870
            0x448c81c4de2c471300af1c4b62b8713f4a91c4e92a07132ca61c50e40070
            0x3f0cf1c9072f0722e8ad1c8cc284723a8a01c8b826072450fa1c51339871
            0x3ccc61ccc42b473334a21ccfe280733088e1cd0f3b8723eced1c91034072
            0x338a31d1122807435c981d0d62387443d021cd0139c73444d11cce833c73
            0x3aca21d4ff28475380841d5163ec74454e71d0de364743f4d11d0e934074
            0x3d4981d8f421076441031d5113bc75390d51d4ed32875404c91d4e22b475))
      (mkL8
          0x420841dd173f0763f4ef1d8ee32c76454c91d8f7300763b0a31d91328476
          0x40ce91dd173a077408cb1dd163287742cb61dd0028c77450a21dd0923877
          0x410d71e0f03587843cb01e1052bc783c4ae1e0fd224783a4871e0df21878
          0x3d0d21e5102c879418b11e4d32b8793f4931e4cb24479304901e50e36078
          0x444b31e8f22c47a350af1e8e92747a32c9b1e8b72687a438f61e5043d479
          0x3ccb21ecd52c07b37ca71ecc12947b2dca41ed0e4287a424f01e9083487a
          0x358ab1f0f42a87c2e4a31f0b82647c451041ed133c07b448d21ed072cc7b
          0x420aa1f4c328c7d3088f1f50f3e07c414f71f1103687c418d91f0fd2ec7c))
    (.node
      (mkL8
          0x334991f8cc23c7e43d0c1f50b3c47d444db1f4f23647d3a4c51f4d72b07d
          0x380851fd164147e454f11f90736c7e3ccda1f8df33c7e360ad1f9122a87e
          0x4410d1fd113e47f3dcd41fd0b34c7f38ccb1fcf52b07f424ab1fce128c7f
          0x41cf9200f835480454d3200ed304803d8ad201132ac803ac99200ea21480
          0x430d52051635081404b72050a2b481450ac204ff23c813f8852051741880
          0x348b7208c82d8822f8b5208aa23c822808e2089623482434f3205173c881
          0x28896210a123084348c120cc8300832fcb420caa264832809820c9723083
          0x34cb4214ad280852b096214ab23085348cb210ca2f884324b4210aa28c84)
      (mkL8
          0x35cbc218cd2ec862b89e218a4274862bc94218a524c86354c8214d42f885
          0x30cbb21cae2a08729c9a21cb02548726c9321d1239486358c6218cc31486
          0x2c8a4220b126888298952209c25088420ef21cd63408733cc221cd82f487
          0x2c09f2249d2448929c90224fe3e488368cc220d930888338bd220c42f088
          0x27892228b12408a40cf4224d734489360c7224c52e48933cb8224af2a489
          0x2c89122d0d3a88a36ccd228ce31c8a318ba228d92e08a2cca5228a627c8a
          0x45ce022cd13108b36cc322cd02e88b368b922ca92708b2cc9b22ca82488b
          0x3c0df234e63788d374b4234ab2648d28498234f02dc8c398b6230dc2d48c)))
  (.node
    (.node
      (.node
        (mkL8
            0x3c4b423cad2848f2b09723cf03a48e3a0dc238e72d08e2aca3238a225c8e
            0x3a8e32411331c903d4bc240eb2ec902b89c240a426c903cce623cf23708f
            0x3d0ee244ed38091424d1244f62f491384bb244ae298912949a244f439090
            0x2c89f24cf83a8923dce0248ff36c923b0bd248e22f0922c0a4248af26892
            0x2cca7250a827c943d4ef24cf639493408d624ce32e4933b4b824cb12a493
            0x3e0b9254a9278952cc9d254f93ac943b0e52510c33094390ba250f72e094
            0x374be25d04304963e8c0258dc2fc963bce2254f938495458c2254ee2e895
            0x414be264ad28899410fd260fc370983ecbe260ac28c98410df25cfa37897)
        (mkL8
            0x2bca626d083909a3f8e3269093189a3fcc5269142f49a41cfa2650637099
            0x400c7270e23189c2c0a5271084089b404e026cf53409b428c726ce13149b
            0x428e5274ee35c9d38cc3275013089d2c4a82750c3f89c42ce0270eb3689c
            0x454b827d0d3fc9e400e5278f83349e390c42790b3089e2c8a72790940c9d
            0x39cc82850e32ca03e8ca280e6324a040ce227d0d3849f408c427d0c30c9f
            0x444fa28d10398a343cc828d0e3f4a23f0e6288fb320a2438e9284fa3a0a1
            0x450d1294eb33ca53d8c6295123b8a43f8ed29113340a43fccf2910a2f0a4
            0x404cc29d163f8a6454ea298e1364a6400d1298ec340a644902295013a8a5))
      (mkL8
          0x400ef2a0ee338a8454cc2a0f730ca844d0329d143bca7390d829ced334a7
          0x410d42a8f034caa40cec2a5173aca9408ce2a516334a942cb92a5173fca8
          0x43cd22b50e41cac418f02b105348ac438f32ad043c8ab3c4d22ad0e354aa
          0x3b0c52bd123e0ae420f72b913368ae424d92b9002ecae445042b5103c0ad
          0x454f42c10a36cb03d8da2c0e233cb04490c2bd0b3d0af450db2bcf5364af
          0x454d62c8ed310b244d0d2c5143e4b13dcd72c50b358b138cce2c516420b0
          0x434f62cd173d4b3430d82cd1635cb3404ba2cd17424b2428f92c8f8360b2
          0x3c4e92d8e8374b634ccb2d8ca2fcb63c4df2d4e7378b534cc12d4c9300b5))
    (.node
      (mkL8
          0x3d0e22e0ea384b8358c42e0cc30cb83cce72dcf2374b7354c92dcd42fcb7
          0x3d8ea2e8f5380ba360cc2e8d7308ba3d0ec2e4eb380b9358ce2e4cd308b9
          0x3e4ed2f0ee394bc36ccf2f0d031cbc3dcef2ecf8394bb364d12ecda31cbb
          0x3f0dd300d432cc0414df2fcfb378bf3bce42f4f938cbd344c62f4db314bd
          0x3fce030cd7338c3420e2308fe384c241cfb30506374c1354ca305053f4c0
          0x368cf3190b40cc5430e5314d9340c5428fe31109380c4360cd31108400c3
          0x43cfd328fc39cca43ce9324fb3a0c940ce431d0d38cc74350131902394c6
          0x450fe339133a8ce44900334ff3a8cd448ec330fe3accc444fb32d1039ccb)
      (.node
        (.node
          (.leaf 0x43cf334d053c8d340cee345173b4d145d01341023bcd04550333d163bccf)
          (.node
            (.leaf 0x4490a35d093d0d7448f6359083d4d644505355103c4d543d07351063c4d4)
            (.leaf 0x434f836d173dcdb45d0b3690c3e4da4550d365163e4d945108361133d0d8)))
        (.node
          (.leaf 0x428ff388f63ace242500384f53b0e141cfc37cf33a0df418fd378f23a4de)
          (.node
            (.leaf 0x450ff3b113400eb444fc3a5103f4e843101390f83b4e442d0238cf73b8e3)
            (.leaf 0x4590b3e115430f7451093d913428f5445063cd1041cf2459013b915408ed))))))

/-- Balanced binary tree holding all 2,520 strictly increasing mixed triples `(a < x < y)`. -/
def triTree : CTree :=
  .node (.node triQ0 triQ1) (.node triQ2 triQ3)

private def triW0 : ℕ := packWords 360 [
  0x75d75d75d75d75d75d75d75d76b75d75d75d75dadd75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d,
  0x75d75d75d76badd75d75d75d75d75d76baeb75d75d75daebadd75d75d75d75d75d75d75d76badd75d75d75daeb,
  0xaeb75daeb75d76badd76badd75d76badd75d75d75dadd76badd75d76b75daeb75d75daeb75d75d75d75d75daeb,
  0x75d75d75daddaebaeb75d76b76baebadd75daebadd75d75d75d76baebadd75d75daebaeb75d75daeb75d75d75d,
  0x71c8dc71c75d75d75d75d75d75d75d75d75d71c71c71caebadd75d75d76baebaebadd75daebaebaeb75d76baeb,
  0x75d75d75d75d75d75d8e38dc71c75d75daeb75d75d75d75d75d75d7238dc71c75d75d76b75d75d75d75d75d75d,
  0x8e371c8e376baddadd76badd75d75d75d75d72371c8e376badd75d76badd75d75d75d75d71c71c8e375d76baeb,
  0xaebadd75d75d75d75d8dc8e38e3aebadd76baebadd75d75d75d75d71c8e38e376baebadd76badd75d75d75d75d,
  0x75d75d75d71c8dd75d75d75d75d75d75d75d75d75c71caebaebaebaebadd75d75d75d75d8e38e38e3aebaeb76b,
  0x75d71c71caebadd75d75d75d75d75d75d75d8e38ddaeb75d75d75d75d75d75d75d75c8e375dadd75d75d75d75d,
  0x000000000000000000000000000000000000000000aebadd75d75d75d75d72371c75d75d76baebadd75d75d75d]

private def triW1 : ℕ := packWords 360 [
  0x75d75d75d8dc8e3add76baebaebadd75d75d75d75d71c8e376badd76baebadd75d75d75d75d8e371c75dadd76b,
  0x75d75d75d71c75d75d75d75d75d75d75d75d75daebaebaebaebadd75d75d75d75d8e38e3aeb76baebaebadd75d,
  0x75d75d75d71caebadd75d75d75d75d75d75d75d8e376badd75d75d75d75d75d75d75d72375dadd75d75d75d75d,
  0x75d75d75d71caeb75d76baebadd75d75d75d75d8e376b75d76baebadd75d75d75d75d72375d75d76baebadd75d,
  0x75d75d75d75daebaebaebaebadd75d75d75d75d8e3addaebaebaebadd75d75d75d75d8dc75daebaebaebadd75d,
  0x75d75d75d75d75d75d8ddaeb75d75d75d75d75d75d75d75c75dadd75d75d75d75d75d75d75d75d75d75d75d75d,
  0x75d76baebadd75d75d75d75d8ddadd75daebaeb75d75d75d75d75c75d75d76baebadd75d75d75d75daebadd75d,
  0x75daebaebaebaebadd75d75d75d75daddaebaebaebadd75d75d75d75d8dd76baebaebaeb75d75d75d75d75caeb,
  0x75d75d75d75d76badd75d75d75d75d75d75d75d75dadd75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d,
  0x76baebadd75d75d75d75d76b75d76baebadd75d75d75d75d75d75d76baebadd75d75d75d75daebadd75d75d75d,
  0x000000000000000000000000000000000000000000add75d75d75d75d75daebaebaebadd75d75d75d75daeb75d]

private def triW2 : ℕ := packWords 360 [
  0xadd75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75daebaebaebaebadd75d75d75d75daddaebaebaeb,
  0x75d75d75d75d76baebadd75d75d75d75daebadd75d75d75d75d75d75d75d76badd75d75d75d75d75d75d75d75d,
  0xadd75d75d75d75d75daebaebaebadd75d75d75d75daeb75d76baebadd75d75d75d75d76b75d76baebadd75d75d,
  0x8dc71c71c71c72371c71c72371c71c71c71c71c71c71c71c71caebaebaebaebadd75d75d75d75daddaebaebaeb,
  0x71c8e37238dc8dc7238dc8dc7238dc8e371c71c8e371c71c8e371c7238e371c7238e371c71c71c7238dc71c723,
  0x71c71c8e38e38e38e38e38e38e38e38e38dc8e38e38dc8e38e38e38dc7238e38dc7238e38dc8e38e371c8e38e3,
  0x8dc71c71c71c8e38e371c71c8e38dc71c71c7238e37238dc71c71c71c8e371c8dc71c71c71c72371c71c71c71c,
  0x8e38e38e38e38e38e38dc8e38e38e38dc8e38dc7238e38e38dc7238dc8e371c8e38e38e371c71c8dc7238e38dc,
  0x8e38dc8dc71c71c8e38e371c8e38dc71c71c7238dc8e371c71c71c72371c8dc71c71c71c71c71c71c71c71c8e3,
  0x71c71c71c71c71c8e38e38e38e38e38e37238e38e38e38dc71c8e38e38e38dc7238dc71c8e38e38e372371c723,
  0x0000000000000000000000000000000000000000008e38e38e38dc71c71c7237238dc71c71c71c71c8dc71c71c]

private def triW3 : ℕ := packWords 360 [
  0x71c71c71c8e38e38e38e38e37238e38e38e38dc7238e38e38e37238dc71c8e38e38dc8dc71c8e38e371c71c71c,
  0x8e38e38dc71c8e38e372371c7238e38dc71c71c8e38e38e38dc71c71c71c8e371c71c71c71c8dc71c71c71c71c,
  0x8e38dc71c71c71c8e371c71c71c71c8dc71c71c71c71c71c71c71c8e38e38e38e38e37238e38e38e371c8e38e3,
  0x71c71c71c8e38e38e38e38e37238e38e38e371c8e38e38e38e38dc71c8e38e372371c7238e38dc71c71c8e38e3,
  0x8e38dc8e38dc7238dc7238dc8e371c8e371c71c8dc71c8dc71c71c71c71c71c8e38e38e37238dc8e371c8dc723,
  0x8dc71c8e38dc7238dc71c8e372371c71c8dc71c71c71c8e38e38dc8e372371c8dc71c71c8e38e38e38e38e38dc,
  0x8e38e38e37238e38dc7238e37238dc71c8dc8dc71c71c71c71c8e38e37238dc71c8dc71c8e38e38e38e37238e3,
  0x71c71c71c8e38dc8e371c8dc71c8e38e38e37238e371c8e38e38dc71c72371c71c71c71c8e38dc8e371c8dc71c,
  0x8e38e38dc8dc71c71c8e38e372372371c71c8e38e372372371c71c8e38e38e37238e371c8e38e38dc71c72371c,
  0x8e38dc71c8e372371c8e372371c8e38dc71c8e372371c8e372371c8e38dc8dc71c8e38dc8dc71c8e38dc8dc71c,
  0x0000000000000000000000000000000000000000000000000000008dc8dc8dc8dc8dc8dc8e371c8e371c8e371c]

/-- Decode a 30-bit triple `(a, x, y)` into `ℕ × ℕ × ℕ`. -/
def unpackTri (code : ℕ) : ℕ × ℕ × ℕ :=
  let a := code % 1024
  let r1 := code >>> 10
  (a, r1 % 1024, r1 >>> 10)

/-- Decode a 30-bit triple into `Fin 280 × Fin 280 × Fin 280` (defaulting to `0` out of range). -/
def unpackTriFin (code : ℕ) : Fin 280 × Fin 280 × Fin 280 :=
  let t := unpackTri code
  (if ha : t.1 < 280 then ⟨t.1, ha⟩ else 0,
   if hx : t.2.1 < 280 then ⟨t.2.1, hx⟩ else 0,
   if hy : t.2.2 < 280 then ⟨t.2.2, hy⟩ else 0)

/-- Coordinate values of `Matrix.unpackTriFin` when all three 10-bit fields are `< 280`. -/
lemma unpackTriFin_vals_of_lt {code : ℕ}
    (ha : code % 1024 < 280) (hx : (code >>> 10) % 1024 < 280) (hy : code >>> 20 < 280) :
    (unpackTriFin code).1.val = code % 1024 ∧
      (unpackTriFin code).2.1.val = (code >>> 10) % 1024 ∧
      (unpackTriFin code).2.2.val = code >>> 20 := by
  have hy' : (code >>> 10) >>> 10 = code >>> 20 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]
  simp only [unpackTriFin, unpackTri, hy', ha, hx, hy, dite_true, and_self]

/-- List of 8 decoded triples from a 240-bit leaf `w`. -/
def leafTriples (w : ℕ) : List (Fin 280 × Fin 280 × Fin 280) :=
  let w1 := Nat.shiftRight w 30; let w2 := Nat.shiftRight w1 30
  let w3 := Nat.shiftRight w2 30; let w4 := Nat.shiftRight w3 30
  let w5 := Nat.shiftRight w4 30; let w6 := Nat.shiftRight w5 30; let w7 := Nat.shiftRight w6 30
  [unpackTriFin (Nat.mod w 1073741824), unpackTriFin (Nat.mod w1 1073741824),
   unpackTriFin (Nat.mod w2 1073741824), unpackTriFin (Nat.mod w3 1073741824),
   unpackTriFin (Nat.mod w4 1073741824), unpackTriFin (Nat.mod w5 1073741824),
   unpackTriFin (Nat.mod w6 1073741824), unpackTriFin w7]

/-- Unfolding lemma for `Matrix.leafTriples` using infix shifts and modulo. -/
lemma leafTriples_def (w : ℕ) :
    leafTriples w =
      let w1 := w >>> 30; let w2 := w1 >>> 30; let w3 := w2 >>> 30
      let w4 := w3 >>> 30; let w5 := w4 >>> 30; let w6 := w5 >>> 30; let w7 := w6 >>> 30
      [unpackTriFin (w % 1073741824), unpackTriFin (w1 % 1073741824),
       unpackTriFin (w2 % 1073741824), unpackTriFin (w3 % 1073741824),
       unpackTriFin (w4 % 1073741824), unpackTriFin (w5 % 1073741824),
       unpackTriFin (w6 % 1073741824), unpackTriFin w7] :=
  rfl

/-- Flatten a `Matrix.CTree` into its list of triples in `Fin 280 × Fin 280 × Fin 280`. -/
def CTree.triples : CTree → List (Fin 280 × Fin 280 × Fin 280)
  | .leaf w => leafTriples w
  | .node l r => l.triples ++ r.triples

/-- Leaf equation for `Matrix.CTree.triples`. -/
@[simp]
lemma CTree.triples_leaf (w : ℕ) : (CTree.leaf w).triples = leafTriples w := rfl

/-- Node equation for `Matrix.CTree.triples`. -/
@[simp]
lemma CTree.triples_node (l r : CTree) : (CTree.node l r).triples = l.triples ++ r.triples := rfl

/-- Strict lexicographic order on triples in `ℕ × ℕ × ℕ`. -/
def lexLt3 (p q : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt p.1 q.1 ||
    (Nat.beq p.1 q.1 && (Nat.blt p.2.1 q.2.1 || (Nat.beq p.2.1 q.2.1 && Nat.blt p.2.2 q.2.2)))

private lemma lexLt3_trans {a b c : ℕ × ℕ × ℕ}
    (h1 : lexLt3 a b = true) (h2 : lexLt3 b c = true) : lexLt3 a c = true := by
  simp only [lexLt3, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 ⊢
  omega

private lemma lexLt3_irrefl (a : ℕ × ℕ × ℕ) : lexLt3 a a = false := by
  have hlt : ∀ n : ℕ, Nat.blt n n = false := fun n ↦ by
    simp only [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
  simp only [lexLt3, hlt, Bool.false_or, Bool.and_false]

private def triOk (code : ℕ) : Bool :=
  let t := unpackTri code
  Nat.blt t.1 t.2.1 && Nat.blt t.2.1 t.2.2 && Nat.blt t.2.2 280

private def checkSortedTree : CTree → Bool × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ
  | .leaf w =>
    let w1 := Nat.shiftRight w 30; let w2 := Nat.shiftRight w1 30
    let w3 := Nat.shiftRight w2 30; let w4 := Nat.shiftRight w3 30
    let w5 := Nat.shiftRight w4 30; let w6 := Nat.shiftRight w5 30; let w7 := Nat.shiftRight w6 30
    let c0 := Nat.mod w 1073741824; let c1 := Nat.mod w1 1073741824
    let c2 := Nat.mod w2 1073741824; let c3 := Nat.mod w3 1073741824
    let c4 := Nat.mod w4 1073741824; let c5 := Nat.mod w5 1073741824
    let c6 := Nat.mod w6 1073741824; let c7 := w7
    let t0 := unpackTri c0; let t1 := unpackTri c1; let t2 := unpackTri c2; let t3 := unpackTri c3
    let t4 := unpackTri c4; let t5 := unpackTri c5; let t6 := unpackTri c6; let t7 := unpackTri c7
    let ok :=
      triOk c0 && triOk c1 && triOk c2 && triOk c3 &&
      triOk c4 && triOk c5 && triOk c6 && triOk c7 &&
      lexLt3 t0 t1 && lexLt3 t1 t2 && lexLt3 t2 t3 && lexLt3 t3 t4 &&
      lexLt3 t4 t5 && lexLt3 t5 t6 && lexLt3 t6 t7
    (ok, t0, t7, 8)
  | .node l r =>
    let rl := checkSortedTree l
    let rr := checkSortedTree r
    (rl.1 && rr.1 && lexLt3 rl.2.2.1 rr.2.1, rl.2.1, rr.2.2.1, Nat.add rl.2.2.2 rr.2.2.2)

private def finTriToNat (p : Fin 280 × Fin 280 × Fin 280) : ℕ × ℕ × ℕ :=
  (p.1.val, p.2.1.val, p.2.2.val)

private lemma unpackTriFin_val {code : ℕ} (h : triOk code = true) :
    finTriToNat (unpackTriFin code) = unpackTri code ∧
      (unpackTriFin code).1.val < (unpackTriFin code).2.1.val ∧
      (unpackTriFin code).2.1.val < (unpackTriFin code).2.2.val := by
  simp only [triOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ha : (unpackTri code).1 < 280 := by omega
  have hx : (unpackTri code).2.1 < 280 := by omega
  have hy : (unpackTri code).2.2 < 280 := by omega
  simp only [finTriToNat, unpackTriFin, ha, hx, hy, dite_true, true_and]
  exact ⟨h1, h2⟩

private lemma ctree_triples_ne_nil (tr : CTree) : tr.triples ≠ [] := by
  induction tr with
  | leaf _ => simp [CTree.triples, leafTriples]
  | node l _ ihl _ => exact List.append_ne_nil_of_left_ne_nil ihl _

private lemma checkSortedTree_sound (tr : CTree) :
    (checkSortedTree tr).1 = true →
      tr.triples.length = (checkSortedTree tr).2.2.2 ∧
      (∀ p ∈ tr.triples, p.1.val < p.2.1.val ∧ p.2.1.val < p.2.2.val) ∧
      (∀ p ∈ tr.triples,
        lexLt3 (checkSortedTree tr).2.1 (finTriToNat p) = true ∨
          finTriToNat p = (checkSortedTree tr).2.1) ∧
      (∀ p ∈ tr.triples,
        lexLt3 (finTriToNat p) (checkSortedTree tr).2.2.1 = true ∨
          finTriToNat p = (checkSortedTree tr).2.2.1) ∧
      tr.triples.Pairwise (fun p q ↦ lexLt3 (finTriToNat p) (finTriToNat q) = true) := by
  induction tr with
  | leaf w =>
    intro hok
    simp only [checkSortedTree, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho0, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩,
      hl01⟩, hl12⟩, hl23⟩, hl34⟩, hl45⟩, hl56⟩, hl67⟩ := hok
    have hv0 := unpackTriFin_val ho0; have hv1 := unpackTriFin_val ho1
    have hv2 := unpackTriFin_val ho2; have hv3 := unpackTriFin_val ho3
    have hv4 := unpackTriFin_val ho4; have hv5 := unpackTriFin_val ho5
    have hv6 := unpackTriFin_val ho6; have hv7 := unpackTriFin_val ho7
    have hl02 := lexLt3_trans hl01 hl12; have hl03 := lexLt3_trans hl02 hl23
    have hl04 := lexLt3_trans hl03 hl34; have hl05 := lexLt3_trans hl04 hl45
    have hl06 := lexLt3_trans hl05 hl56; have hl07 := lexLt3_trans hl06 hl67
    have hl13 := lexLt3_trans hl12 hl23; have hl14 := lexLt3_trans hl13 hl34
    have hl15 := lexLt3_trans hl14 hl45; have hl16 := lexLt3_trans hl15 hl56
    have hl17 := lexLt3_trans hl16 hl67; have hl24 := lexLt3_trans hl23 hl34
    have hl25 := lexLt3_trans hl24 hl45; have hl26 := lexLt3_trans hl25 hl56
    have hl27 := lexLt3_trans hl26 hl67; have hl35 := lexLt3_trans hl34 hl45
    have hl36 := lexLt3_trans hl35 hl56; have hl37 := lexLt3_trans hl36 hl67
    have hl46 := lexLt3_trans hl45 hl56; have hl47 := lexLt3_trans hl46 hl67
    have hl57 := lexLt3_trans hl56 hl67
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [CTree.triples, leafTriples, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv0.2, hv1.2, hv2.2, hv3.2, hv4.2, hv5.2, hv6.2, hv7.2, and_self]
    · intro p hp
      simp only [CTree.triples, leafTriples, List.mem_cons, List.not_mem_nil, or_false] at hp
      dsimp only [checkSortedTree]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv0.1, hv1.1, hv2.1, hv3.1, hv4.1, hv5.1, hv6.1, hv7.1,
          hl01, hl02, hl03, hl04, hl05, hl06, hl07, true_or, or_true]
    · intro p hp
      simp only [CTree.triples, leafTriples, List.mem_cons, List.not_mem_nil, or_false] at hp
      dsimp only [checkSortedTree]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hv0.1, hv1.1, hv2.1, hv3.1, hv4.1, hv5.1, hv6.1, hv7.1,
          hl07, hl17, hl27, hl37, hl47, hl57, hl67, true_or, or_true]
    · simp only [CTree.triples, leafTriples, List.pairwise_cons, List.Pairwise.nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
        hv0.1, hv1.1, hv2.1, hv3.1, hv4.1, hv5.1, hv6.1, hv7.1]
      exact ⟨⟨hl01, hl02, hl03, hl04, hl05, hl06, hl07⟩,
        ⟨hl12, hl13, hl14, hl15, hl16, hl17⟩, ⟨hl23, hl24, hl25, hl26, hl27⟩,
        ⟨hl34, hl35, hl36, hl37⟩, ⟨hl45, hl46, hl47⟩, ⟨hl56, hl57⟩, hl67, fun _ h ↦ False.elim h⟩
  | node l r ihl ihr =>
    intro hok
    simp only [checkSortedTree, Bool.and_eq_true] at hok
    obtain ⟨⟨hl, hr⟩, hlr⟩ := hok
    obtain ⟨hlenL, hordL, hminL, hmaxL, hpwL⟩ := ihl hl
    obtain ⟨hlenR, hordR, hminR, hmaxR, hpwR⟩ := ihr hr
    have hcross : ∀ p ∈ l.triples, ∀ q ∈ r.triples,
        lexLt3 (finTriToNat p) (finTriToNat q) = true := by
      intro p hp q hq
      have hp' : lexLt3 (finTriToNat p) (checkSortedTree r).2.1 = true := by
        rcases hmaxL p hp with h1 | h1
        · exact lexLt3_trans h1 hlr
        · rwa [h1]
      rcases hminR q hq with h2 | h2
      · exact lexLt3_trans hp' h2
      · rwa [h2]
    refine ⟨by simp [CTree.triples, checkSortedTree, hlenL, hlenR, Nat.add_eq], ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hpL | hpR
      · exact hordL p hpL
      · exact hordR p hpR
    · intro p hp
      rcases List.mem_append.mp hp with hpL | hpR
      · exact hminL p hpL
      · left
        have h1 : lexLt3 (checkSortedTree l).2.1 (checkSortedTree r).2.1 = true := by
          obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil l.triples (ctree_triples_ne_nil l)
          have ha := hminL p0 hp0
          have hb := hmaxL p0 hp0
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2
          · exact lexLt3_trans (lexLt3_trans h1 h2) hlr
          · rw [h2] at h1; exact lexLt3_trans h1 hlr
          · rw [← h1]; exact lexLt3_trans h2 hlr
          · rw [← h1, h2]; exact hlr
        rcases hminR p hpR with h2 | h2
        · exact lexLt3_trans h1 h2
        · rwa [h2]
    · intro p hp
      rcases List.mem_append.mp hp with hpL | hpR
      · left
        obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil r.triples (ctree_triples_ne_nil r)
        have h1 := hcross p hpL q0 hq0
        rcases hmaxR q0 hq0 with h2 | h2
        · exact lexLt3_trans h1 h2
        · rwa [h2] at h1
      · exact hmaxR p hpR
    · exact List.pairwise_append.mpr ⟨hpwL, hpwR, hcross⟩

private lemma triTree_sorted_ok :
    (checkSortedTree triTree).1 = true ∧ (checkSortedTree triTree).2.2.2 = 2520 := by
  decide

/-- `Matrix.triTree.triples` has length 2,520, strictly increasing entries, and no duplicates. -/
theorem triTree_sorted_spec :
    triTree.triples.length = 2520 ∧
      (∀ p ∈ triTree.triples, p.1.val < p.2.1.val ∧ p.2.1.val < p.2.2.val) ∧
      triTree.triples.Nodup := by
  obtain ⟨hlen, hord, _, _, hpw⟩ := checkSortedTree_sound triTree triTree_sorted_ok.1
  refine ⟨hlen.trans triTree_sorted_ok.2, hord, hpw.imp fun hne heq ↦ ?_⟩
  rw [heq, lexLt3_irrefl] at hne
  exact absurd hne (by decide)

private def s3Nat (k c : ℕ) : ℕ :=
  match k with
  | 0 => c
  | 1 => match c with | 0 => 0 | 1 => 2 | _ => 1
  | 2 => match c with | 0 => 1 | 1 => 0 | _ => 2
  | 3 => match c with | 0 => 1 | 1 => 2 | _ => 0
  | 4 => match c with | 0 => 2 | 1 => 0 | _ => 1
  | _ => match c with | 0 => 2 | 1 => 1 | _ => 0

private def s3ColorPerm : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 1 2
  | ⟨2, _⟩ => Equiv.swap 0 1
  | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
  | ⟨5, _⟩ => Equiv.swap 0 2

private lemma s3ColorPerm_val (k : Fin 6) (c : Fin 3) :
    (s3ColorPerm k c).val = s3Nat k.val c.val := by
  revert k c; decide

private lemma disj_of_shift_sum (a b c : Fin 3)
    (h : Nat.add (Nat.add (Nat.shiftLeft 1 a.val) (Nat.shiftLeft 1 b.val))
      (Nat.shiftLeft 1 c.val) = 7) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  revert a b c h; decide

private lemma stackMult_eq_six_of_disjoint {p₀ p₁ p₂ : Fin 280} (hne : p₀ ≠ p₁)
    {σ₁ σ₂ : Equiv.Perm (Fin 3)}
    (hd : IsDisjointTriple (partOfIdx p₀) (σ₁ ∘ partOfIdx p₁) (σ₂ ∘ partOfIdx p₂)) :
    stackMult p₀ p₁ p₂ = 6 := by
  have hpos : 0 < stackMult p₀ p₁ p₂ := by
    rw [stackMult_def]
    exact Finset.card_pos.mpr ⟨(1, σ₁, σ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  let g : Equiv.Perm (Fin 9) := (permOfIdx p₀)⁻¹
  have hg0 : actPart g p₀ = 0 := by
    rw [← actPart_permOfIdx_zero p₀, ← actPart_mul, inv_mul_cancel, actPart_one]
  have hne1 : actPart g p₁ ≠ 0 := fun h ↦
    hne ((actPartEquiv g).injective (by simpa [actPartEquiv_apply, hg0] using h.symm))
  rw [← stackMult_actPart g p₀ p₁ p₂, hg0] at hpos ⊢
  rw [stackMult_zero_eq] at hpos ⊢
  simp only [hne1, false_and, ↓reduceIte, zero_add] at hpos ⊢
  have hle : (∑ t : Fin 54, if actPart g p₁ = (mix0Pair t).1 ∧ actPart g p₂ = (mix0Pair t).2
      then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact mix0Pair_fst_strictMono.injective (ht₁.1.symm.trans ht₂.1)
  omega

private def disjAt (c0 c1 c2 k1 k2 sh : ℕ) : Bool :=
  let x0 := Nat.mod (Nat.shiftRight c0 sh) 4
  let x1 := s3Nat k1 (Nat.mod (Nat.shiftRight c1 sh) 4)
  let x2 := s3Nat k2 (Nat.mod (Nat.shiftRight c2 sh) 4)
  Nat.beq (Nat.add (Nat.add (Nat.shiftLeft 1 x0) (Nat.shiftLeft 1 x1)) (Nat.shiftLeft 1 x2)) 7

private def checkOneDisj (tbl code idx : ℕ) : Bool :=
  let tri := unpackTri code
  let c0 := partCode tri.1
  let c1 := partCode tri.2.1
  let c2 := partCode tri.2.2
  let w := get6 tbl idx
  let k1 := Nat.mod w 8
  let k2 := Nat.shiftRight w 3
  Nat.blt k1 6 && Nat.blt k2 6 &&
  disjAt c0 c1 c2 k1 k2 0 && disjAt c0 c1 c2 k1 k2 2 && disjAt c0 c1 c2 k1 k2 4 &&
  disjAt c0 c1 c2 k1 k2 6 && disjAt c0 c1 c2 k1 k2 8 && disjAt c0 c1 c2 k1 k2 10 &&
  disjAt c0 c1 c2 k1 k2 12 && disjAt c0 c1 c2 k1 k2 14 && disjAt c0 c1 c2 k1 k2 16

private def checkLeafDisj (tbl w idx : ℕ) : Bool :=
  let w1 := Nat.shiftRight w 30; let w2 := Nat.shiftRight w1 30
  let w3 := Nat.shiftRight w2 30; let w4 := Nat.shiftRight w3 30
  let w5 := Nat.shiftRight w4 30; let w6 := Nat.shiftRight w5 30
  let w7 := Nat.shiftRight w6 30
  checkOneDisj tbl (Nat.mod w 1073741824) idx &&
  checkOneDisj tbl (Nat.mod w1 1073741824) (Nat.add idx 1) &&
  checkOneDisj tbl (Nat.mod w2 1073741824) (Nat.add idx 2) &&
  checkOneDisj tbl (Nat.mod w3 1073741824) (Nat.add idx 3) &&
  checkOneDisj tbl (Nat.mod w4 1073741824) (Nat.add idx 4) &&
  checkOneDisj tbl (Nat.mod w5 1073741824) (Nat.add idx 5) &&
  checkOneDisj tbl (Nat.mod w6 1073741824) (Nat.add idx 6) &&
  checkOneDisj tbl w7 (Nat.add idx 7)

private def checkTreeDisj (tbl : ℕ) : CTree → ℕ → Bool × ℕ
  | .leaf w, idx => (checkLeafDisj tbl w idx, Nat.add idx 8)
  | .node l r, idx =>
    let rl := checkTreeDisj tbl l idx
    let rr := checkTreeDisj tbl r rl.2
    (rl.1 && rr.1, rr.2)

private lemma partCode_color_eq (q : Fin 280) (x : Fin 9) :
    Nat.mod (Nat.shiftRight (partCode q.val) (2 * x.val)) 4 = (partOfIdx q x).val := by
  rw [partCode_eq_encode18 q]
  exact encode18_getColor (partOfIdx q) x

private lemma checkOneDisj_sound {tbl code idx : ℕ}
    (hok : triOk code = true) (hm : checkOneDisj tbl code idx = true) :
    let p := unpackTriFin code
    stackMult p.1 p.2.1 p.2.2 = 6 := by
  have hv := unpackTriFin_val hok
  let p := unpackTriFin code
  have ha : (unpackTri code).1 = p.1.val := (congrArg Prod.fst hv.1).symm
  have hb : (unpackTri code).2.1 = p.2.1.val := (congrArg (fun q ↦ q.2.1) hv.1).symm
  have hc : (unpackTri code).2.2 = p.2.2.val := (congrArg (fun q ↦ q.2.2) hv.1).symm
  have hne : p.1 ≠ p.2.1 := fun h ↦ Nat.ne_of_lt hv.2.1 (congrArg Fin.val h)
  simp only [checkOneDisj, ha, hb, hc, Bool.and_eq_true, Nat.blt_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hm
  let k1 : Fin 6 := ⟨Nat.mod (get6 tbl idx) 8, hk1⟩
  let k2 : Fin 6 := ⟨Nat.shiftRight (get6 tbl idx) 3, hk2⟩
  refine stackMult_eq_six_of_disjoint hne (σ₁ := s3ColorPerm k1) (σ₂ := s3ColorPerm k2) ?_
  rw [isDisjointTriple_iff]
  intro x
  have hstep : disjAt (partCode p.1.val) (partCode p.2.1.val) (partCode p.2.2.val)
      k1.val k2.val (2 * x.val) = true := by
    fin_cases x <;> assumption
  simp only [disjAt, Nat.beq_eq, partCode_color_eq, ← s3ColorPerm_val] at hstep
  exact disj_of_shift_sum (partOfIdx p.1 x) (s3ColorPerm k1 (partOfIdx p.2.1 x))
    (s3ColorPerm k2 (partOfIdx p.2.2 x)) hstep

private lemma checkTreeDisj_sound (tbl : ℕ) (tr : CTree) (idx : ℕ)
    (hs : (checkSortedTree tr).1 = true) (hm : (checkTreeDisj tbl tr idx).1 = true) :
    ∀ p ∈ tr.triples, stackMult p.1 p.2.1 p.2.2 = 6 := by
  induction tr generalizing idx with
  | leaf w =>
    simp only [checkSortedTree, Bool.and_eq_true] at hs
    simp only [checkTreeDisj, checkLeafDisj, Bool.and_eq_true] at hm
    intro p hp
    simp only [CTree.triples, leafTriples, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hm.1.1.1.1.1.1.1
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hm.1.1.1.1.1.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.1.1.1.2 hm.1.1.1.1.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.1.1.2 hm.1.1.1.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.1.2 hm.1.1.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.1.2 hm.1.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.1.2 hm.1.2
    · exact checkOneDisj_sound hs.1.1.1.1.1.1.1.2 hm.2
  | node l r ihl ihr =>
    simp only [checkSortedTree, Bool.and_eq_true] at hs
    simp only [checkTreeDisj, Bool.and_eq_true] at hm
    intro p hp
    rcases List.mem_append.mp hp with hpL | hpR
    · exact ihl idx hs.1.1 hm.1 p hpL
    · exact ihr (checkTreeDisj tbl l idx).2 hs.1.2 hm.2 p hpR

private lemma triQ0_disj : (checkTreeDisj triW0 triQ0 0).1 = true := by decide

private lemma triQ1_disj : (checkTreeDisj triW1 triQ1 0).1 = true := by decide

private lemma triQ2_disj : (checkTreeDisj triW2 triQ2 0).1 = true := by decide

private lemma triQ3_disj : (checkTreeDisj triW3 triQ3 0).1 = true := by decide

private lemma checkSortedTree_node_left {l r : CTree}
    (h : (checkSortedTree (.node l r)).1 = true) : (checkSortedTree l).1 = true := by
  simp only [checkSortedTree, Bool.and_eq_true] at h; exact h.1.1

private lemma checkSortedTree_node_right {l r : CTree}
    (h : (checkSortedTree (.node l r)).1 = true) : (checkSortedTree r).1 = true := by
  simp only [checkSortedTree, Bool.and_eq_true] at h; exact h.1.2

/-- Every triple `(a, b, c)` in `Matrix.triTree.triples` satisfies `Matrix.stackMult a b c = 6`. -/
theorem triTree_all_mix : ∀ p ∈ triTree.triples, stackMult p.1 p.2.1 p.2.2 = 6 := by
  have hL := checkSortedTree_node_left triTree_sorted_ok.1
  have hR := checkSortedTree_node_right triTree_sorted_ok.1
  intro p hp
  simp only [triTree, CTree.triples_node, List.mem_append] at hp
  rcases hp with (h0 | h1) | (h2 | h3)
  · exact checkTreeDisj_sound triW0 triQ0 0 (checkSortedTree_node_left hL) triQ0_disj p h0
  · exact checkTreeDisj_sound triW1 triQ1 0 (checkSortedTree_node_right hL) triQ1_disj p h1
  · exact checkTreeDisj_sound triW2 triQ2 0 (checkSortedTree_node_left hR) triQ2_disj p h2
  · exact checkTreeDisj_sound triW3 triQ3 0 (checkSortedTree_node_right hR) triQ3_disj p h3

end Triples2520
end Matrix
end

public section
namespace Matrix

/-- Finset of all 15,120 ordered mixed stacks `(a, x, y)` (those with `stackMult a x y = 6`). -/
noncomputable def mixedOrderedFinset : Finset (Fin 280 × Fin 280 × Fin 280) :=
  Finset.univ.image fun pt : Fin 280 × Fin 54 ↦ mixStack pt.1 pt.2

/-- Membership in `Matrix.mixedOrderedFinset` is equivalent to `Matrix.stackMult a x y = 6`. -/
lemma mem_mixedOrderedFinset_iff (s : Fin 280 × Fin 280 × Fin 280) :
    s ∈ mixedOrderedFinset ↔ stackMult s.1 s.2.1 s.2.2 = 6 := by
  rcases s with ⟨a₀, b₀, c₀⟩
  rw [mixedOrderedFinset, Finset.mem_image, stackMult_eq_six_iff]; dsimp only
  constructor
  · rintro ⟨⟨a, t⟩, _, h⟩; dsimp only [mixStack] at h
    rcases Prod.mk.inj h with ⟨ha, h2⟩; rcases Prod.mk.inj h2 with ⟨hb, hc⟩; subst ha
    exact ⟨t, hb.symm, hc.symm⟩
  · rintro ⟨t, hb, hc⟩
    exact ⟨(a₀, t), by simp only [Finset.mem_univ], by dsimp only [mixStack]; rw [hb, hc]⟩

private lemma mixStack_injective :
    Function.Injective (fun pt : Fin 280 × Fin 54 ↦ mixStack pt.1 pt.2) := by
  rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h; dsimp only [mixStack] at h
  rcases Prod.mk.inj h with ⟨ha, h2⟩; subst ha
  have h1 := (Prod.mk.inj h2).1; generalize permOfIdx a₁ = g at h1
  rw [← actPartEquiv_apply g, ← actPartEquiv_apply g] at h1
  exact Prod.ext rfl (mix0Pair_fst_strictMono.injective ((actPartEquiv g).injective h1))

/-- `Matrix.mixedOrderedFinset` has cardinality `15120`. -/
theorem card_mixedOrderedFinset : mixedOrderedFinset.card = 15120 := by
  rw [mixedOrderedFinset, Finset.card_image_of_injective _ mixStack_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Summing over `Fin 280 × Fin 54` via `Matrix.mixStack` equals summing over
`Matrix.mixedOrderedFinset`. -/
theorem sum_mixStack_eq_sum_mixedOrdered (F : Fin 280 × Fin 280 × Fin 280 → ℕ) :
    (∑ p : Fin 280, ∑ t : Fin 54, F (mixStack p t)) = ∑ s ∈ mixedOrderedFinset, F s := by
  rw [mixedOrderedFinset, Finset.sum_image (fun a _ b _ h ↦ mixStack_injective h),
    Fintype.sum_prod_type]

/-- Exact sum over `Fin 280 × Fin 54` equals the sum over all 6 permutations of each of the 2,520
triples in `Matrix.triTree`. -/
theorem sum_mixedOrdered_eq_triTree (F : Fin 280 × Fin 280 × Fin 280 → ℕ) :
    (∑ p : Fin 280, ∑ t : Fin 54, F (mixStack p t)) =
      (triTree.triples.map fun s ↦
        F (s.1, s.2.1, s.2.2) + F (s.1, s.2.2, s.2.1) +
        F (s.2.1, s.1, s.2.2) + F (s.2.1, s.2.2, s.1) +
        F (s.2.2, s.1, s.2.1) + F (s.2.2, s.2.1, s.1)).sum := by
  rw [sum_mixStack_eq_sum_mixedOrdered]
  have hspec := triTree_sorted_spec; have hmix := triTree_all_mix
  generalize triTree.triples = L at hspec hmix ⊢
  let S2520 : Finset (Fin 280 × Fin 280 × Fin 280) := L.toFinset
  have hnodup := hspec.2.2
  have hcard2520 : S2520.card = 2520 := by
    rw [List.toFinset_card_of_nodup hnodup, hspec.1]
  let φ : (Fin 280 × Fin 280 × Fin 280) × Equiv.Perm (Fin 3) → Fin 280 × Fin 280 × Fin 280 :=
    fun p ↦ permTriple p.2 p.1
  have hsub : (S2520 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 3)))).image φ ⊆
      mixedOrderedFinset := by
    rw [Finset.image_subset_iff]
    rintro ⟨s, π⟩ hmem
    have hs : s ∈ L := List.mem_toFinset.mp (Finset.mem_product.mp hmem).1
    have hsm : stackMult s.1 s.2.1 s.2.2 = 6 := hmix s hs
    rw [mem_mixedOrderedFinset_iff]
    rcases s with ⟨a, b, c⟩
    let τ : Fin 3 → Fin 3 := fun i ↦ π.symm i
    have h01 : τ 0 ≠ τ 1 := fun h ↦ absurd (π.symm.injective h) (by decide)
    have h02 : τ 0 ≠ τ 2 := fun h ↦ absurd (π.symm.injective h) (by decide)
    have h12 : τ 1 ≠ τ 2 := fun h ↦ absurd (π.symm.injective h) (by decide)
    change stackMult (match τ 0 with | 0 => a | 1 => b | 2 => c)
      (match τ 1 with | 0 => a | 1 => b | 2 => c)
      (match τ 2 with | 0 => a | 1 => b | 2 => c) = 6
    generalize τ 0 = i0 at h01 h02; generalize τ 1 = i1 at h01 h12; generalize τ 2 = i2 at h02 h12
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
      first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | dsimp only
    · exact hsm
    · rwa [stackMult_swap12]
    · rwa [stackMult_swap01]
    · rw [stackMult_swap12, stackMult_swap01]; exact hsm
    · rw [stackMult_swap01, stackMult_swap12]; exact hsm
    · rw [stackMult_swap01, stackMult_swap12, stackMult_swap01]; exact hsm
  have hinjOn : Set.InjOn φ ↑(S2520 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 3)))) := by
    rintro ⟨s₁, π₁⟩ h₁ ⟨s₂, π₂⟩ h₂ heq
    have hs₁ := hspec.2.1 s₁ (List.mem_toFinset.mp (Finset.mem_product.mp h₁).1)
    have hs₂ := hspec.2.1 s₂ (List.mem_toFinset.mp (Finset.mem_product.mp h₂).1)
    let f₁ : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => s₁.1 | 1 => s₁.2.1 | 2 => s₁.2.2
    let f₂ : Fin 3 → Fin 280 := fun i ↦ match i with | 0 => s₂.1 | 1 => s₂.2.1 | 2 => s₂.2.2
    have hmono1 : StrictMono f₁ := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f₁]; omega
    have hmono2 : StrictMono f₂ := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f₂]; omega
    have hcomp : f₁ ∘ π₁.symm = f₂ ∘ π₂.symm := funext fun i ↦ by
      fin_cases i
      · exact congrArg Prod.fst heq
      · exact congrArg (fun q ↦ q.2.1) heq
      · exact congrArg (fun q ↦ q.2.2) heq
    let σ : Equiv.Perm (Fin 3) := π₁.symm * π₂
    have hf12 : ∀ i : Fin 3, f₁ (σ i) = f₂ i := fun i ↦ by
      have h := congrFun hcomp (π₂ i)
      simpa [σ, Function.comp_apply] using h
    have hσ : σ = 1 := by
      have hsm : StrictMono (f₁ ∘ σ) := by
        intro i j hij; simp only [Function.comp_apply, hf12]; exact hmono2 hij
      have hσmono : StrictMono σ := fun i j hij ↦ by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heqσ | hltσ
        · exact absurd (σ.injective heqσ) (ne_of_gt hij)
        · exact absurd (hmono1 hltσ) (not_lt_of_gt (hsm hij))
      have h01 : (σ 0).val < (σ 1).val := hσmono (show (0 : Fin 3) < 1 by decide)
      have h12 : (σ 1).val < (σ 2).val := hσmono (show (1 : Fin 3) < 2 by decide)
      have hlt2 := (σ 2).isLt
      ext i; fin_cases i <;> simp <;> omega
    have hπ : π₁ = π₂ := inv_mul_eq_one.mp (show π₁⁻¹ * π₂ = 1 from hσ)
    subst hπ
    have hs : s₁ = s₂ := by
      have h0 := hf12 0; have h1 := hf12 1; have h2 := hf12 2
      rw [hσ] at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2)
    exact Prod.ext hs rfl
  have hEq : (S2520 ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 3)))).image φ =
      mixedOrderedFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_product, hcard2520, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, card_mixedOrderedFinset]
    decide
  rw [← hEq, Finset.sum_image hinjOn, Finset.sum_product]
  have hperm6 : ∀ s : Fin 280 × Fin 280 × Fin 280,
      (∑ π : Equiv.Perm (Fin 3), F (permTriple π s)) =
        F (s.1, s.2.1, s.2.2) + F (s.1, s.2.2, s.2.1) +
        F (s.2.1, s.1, s.2.2) + F (s.2.1, s.2.2, s.1) +
        F (s.2.2, s.1, s.2.1) + F (s.2.2, s.2.1, s.1) := fun s ↦ by
    let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let p012 := p01 * p12; let p021 := p12 * p01
    have hnd : (1 : Equiv.Perm (Fin 3)) ∉ ({p12, p01, p012, p021, p02} : Finset _) ∧
        p12 ∉ ({p01, p012, p021, p02} : Finset _) ∧
        p01 ∉ ({p012, p021, p02} : Finset _) ∧
        p012 ∉ ({p021, p02} : Finset _) ∧ p021 ∉ ({p02} : Finset _) := by decide
    have hcard : ({1, p12, p01, p012, p021, p02} : Finset (Equiv.Perm (Fin 3))).card =
        (Finset.univ : Finset (Equiv.Perm (Fin 3))).card := by
      rw [Finset.card_insert_of_notMem hnd.1, Finset.card_insert_of_notMem hnd.2.1,
        Finset.card_insert_of_notMem hnd.2.2.1, Finset.card_insert_of_notMem hnd.2.2.2.1,
        Finset.card_insert_of_notMem hnd.2.2.2.2, Finset.card_singleton,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [(Finset.eq_univ_of_card _ hcard).symm, Finset.sum_insert hnd.1, Finset.sum_insert hnd.2.1,
      Finset.sum_insert hnd.2.2.1, Finset.sum_insert hnd.2.2.2.1,
      Finset.sum_insert hnd.2.2.2.2, Finset.sum_singleton]
    have hc : (1 : Equiv.Perm (Fin 3)).symm 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)).symm 1 = 1 ∧
        (1 : Equiv.Perm (Fin 3)).symm 2 = 2 ∧ p12.symm 0 = 0 ∧ p12.symm 1 = 2 ∧ p12.symm 2 = 1 ∧
        p01.symm 0 = 1 ∧ p01.symm 1 = 0 ∧ p01.symm 2 = 2 ∧ p012.symm 0 = 2 ∧ p012.symm 1 = 0 ∧
        p012.symm 2 = 1 ∧ p021.symm 0 = 1 ∧ p021.symm 1 = 2 ∧ p021.symm 2 = 0 ∧
        p02.symm 0 = 2 ∧ p02.symm 1 = 1 ∧ p02.symm 2 = 0 := by decide
    simp only [permTriple, hc]; ring
  dsimp only [φ]
  rw [Finset.sum_congr rfl fun s _ ↦ hperm6 s, ← List.sum_toFinset _ hnodup]

/-- Exact collapse of `∑ a b c, stackMult a b c * u a * v b * w c` to 280 pure terms + 2,520
ordered-triple permutation terms from `Matrix.triTree`. -/
theorem sum_stackMult_triTree (u v w : Fin 280 → ℕ) :
    (∑ a : Fin 280, ∑ b : Fin 280, ∑ c : Fin 280, stackMult a b c * u a * v b * w c) =
      12 * (∑ a : Fin 280, u a * v a * w a) +
        6 * (triTree.triples.map fun s ↦
          u s.1 * (v s.2.1 * w s.2.2 + v s.2.2 * w s.2.1) +
          u s.2.1 * (v s.1 * w s.2.2 + v s.2.2 * w s.1) +
          u s.2.2 * (v s.1 * w s.2.1 + v s.2.1 * w s.1)).sum := by
  have h1 : ∀ a : Fin 280,
      (∑ b : Fin 280, ∑ c : Fin 280, stackMult a b c * u a * v b * w c) =
        12 * (u a * v a * w a) +
          6 * ∑ t : Fin 54,
            u a * v (actPart (permOfIdx a) (mix0Pair t).1) *
              w (actPart (permOfIdx a) (mix0Pair t).2) := fun a ↦ by
    have hr : ∀ b c : Fin 280, stackMult a b c * u a * v b * w c =
        stackMult a b c * (u a * v b * w c) := fun _ _ ↦ by ring
    simp_rw [hr]; exact sum_stackMult_eq a (fun b c ↦ u a * v b * w c)
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  refine congrArg (12 * (∑ a : Fin 280, u a * v a * w a) + 6 * ·) ?_
  have hms : (∑ a : Fin 280, ∑ t : Fin 54,
      u a * v (actPart (permOfIdx a) (mix0Pair t).1) *
        w (actPart (permOfIdx a) (mix0Pair t).2)) =
      ∑ a : Fin 280, ∑ t : Fin 54,
        (fun s : Fin 280 × Fin 280 × Fin 280 ↦ u s.1 * v s.2.1 * w s.2.2) (mixStack a t) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ by dsimp only [mixStack]
  rw [hms, sum_mixedOrdered_eq_triTree (fun s ↦ u s.1 * v s.2.1 * w s.2.2)]
  generalize triTree.triples = L
  exact congrArg List.sum (List.map_congr_left fun s _ ↦ by ring)

/-- Sixfold permutation collapse over `Matrix.triTree` for any swap-invariant function `G`. -/
theorem sum_sym6_triTree (G : Fin 280 × Fin 280 × Fin 280 → ℕ)
    (h01 : ∀ a b c, G (b, a, c) = G (a, b, c)) (h12 : ∀ a b c, G (a, c, b) = G (a, b, c)) :
    (∑ p : Fin 280, ∑ t : Fin 54, G (mixStack p t)) =
      6 * (triTree.triples.map fun s ↦ G s).sum := by
  rw [sum_mixedOrdered_eq_triTree G]; generalize triTree.triples = L
  have h6 : ∀ s : Fin 280 × Fin 280 × Fin 280,
      G (s.1, s.2.1, s.2.2) + G (s.1, s.2.2, s.2.1) + G (s.2.1, s.1, s.2.2) +
      G (s.2.1, s.2.2, s.1) + G (s.2.2, s.1, s.2.1) + G (s.2.2, s.2.1, s.1) = 6 * G s := by
    rintro ⟨a, b, c⟩
    rw [h12 a b c, h01 a b c, show G (b, c, a) = G (a, b, c) by rw [h12, h01],
      show G (c, a, b) = G (a, b, c) by rw [h01, h12],
      show G (c, b, a) = G (a, b, c) by rw [h01, h12, h01]]; ring
  rw [List.map_congr_left fun s _ ↦ h6 s, ← List.sum_map_mul_left]

/-- Pure-Mixed sum collapse: summing `innerSum (0, 0, 0)` over all 15,120 ordered mixed stacks
equals `6` times its sum over the 2,520 unordered mixed triples in `Matrix.triTree`. -/
theorem sum_pureMixed_triTree :
    (∑ p : Fin 280, ∑ t : Fin 54, innerSum (0, 0, 0) (mixStack p t)) =
      6 * (triTree.triples.map fun s ↦ innerSum (0, 0, 0) s).sum :=
  sum_sym6_triTree (innerSum (0, 0, 0)) (innerSum_swap01 0 0 0) (innerSum_swap12 0 0 0)

end Matrix
