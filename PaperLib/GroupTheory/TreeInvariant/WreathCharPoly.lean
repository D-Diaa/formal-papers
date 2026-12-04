module

public import PaperLib.GroupTheory.TreeInvariant.FixedPointProp
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Convex.Function
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomials and Fixed-Point Proportions of Iterated Wreath Sets

Develops the characteristic polynomial `Equiv.Perm.iteratedWreathCharPoly` of a subset
$S \subseteq \mathrm{Sym}(X)$, its derivatives and strict concavity on $[0, 1]$, the finite-level
recurrence and greatest-fixed-point characterization of
`TreeAut.fixedPointProp (iteratedWreathSet X S)`, the `0`/`1` dichotomy when $f_S'(0) \le 1$,
algebraic-number criteria over $\mathbb{Z}$, $\mathbb{Q}$, and $\mathbb{Z}[1/|S|]$, and the
repaired integrality criteria (`TreeAut.isIntegral_fixedPointProp_iteratedWreathSet` and
`TreeAut.isIntegral_fixedPointProp_iteratedWreathSet_of_one_mem`).

## Main declarations

- `Equiv.Perm.derangementCount`, `Equiv.Perm.derangementCount_def`,
  `Equiv.Perm.derangementCount_conj`, `Equiv.Perm.sum_derangementCount_eq_card`,
  `Equiv.Perm.iteratedWreathCharPoly`, `Equiv.Perm.iteratedWreathCharPoly_def`,
  `Equiv.Perm.iteratedWreathCharPoly_conj`, `Equiv.Perm.iteratedWreathCharPoly_eval_zero`,
  `Equiv.Perm.iteratedWreathCharPoly_eval_one`, `Equiv.Perm.iteratedWreathCharPoly_eval_mem_Icc`,
  `Equiv.Perm.iteratedWreathCharPoly_monotoneOn`,
  `Equiv.Perm.derivative_iteratedWreathCharPoly`,
  `Equiv.Perm.derivative_derivative_iteratedWreathCharPoly`,
  `Equiv.Perm.eval_derivative_iteratedWreathCharPoly_nonneg`,
  `Equiv.Perm.eval_derivative_derivative_iteratedWreathCharPoly_nonpos`,
  `Equiv.Perm.natDegree_iteratedWreathCharPoly_gt_one_iff`,
  `Equiv.Perm.strictConcaveOn_iteratedWreathCharPoly`,
  `Equiv.Perm.ncard_fixedPoints_iteratedWreathCharPoly_le_two`
- `TreeAut.levelLeafFixingRatio_iteratedWreathSet_eq`,
  `TreeAut.levelLeafFixingRatio_iteratedWreathSet_succ`,
  `TreeAut.fixedPointProp_iteratedWreathSet_isGreatest`,
  `TreeAut.fixedPointProp_iteratedWreathSet_eq_one_iff`,
  `TreeAut.fixedPointProp_iteratedWreathSet_eq_zero_iff`,
  `TreeAut.fixedPointProp_iteratedWreathSet_eq_one_or_zero_of_deriv_le_one`,
  `TreeAut.exists_int_poly_root_fixedPointProp_iteratedWreathSet`,
  `TreeAut.exists_rat_poly_root_fixedPointProp_iteratedWreathSet`,
  `TreeAut.exists_invCard_poly_root_fixedPointProp_iteratedWreathSet`,
  `TreeAut.isIntegral_fixedPointProp_iteratedWreathSet`,
  `TreeAut.isIntegral_fixedPointProp_iteratedWreathSet_of_one_mem`
-/

@[expose] public section

open Filter Topology

/-! ### 1. Characteristic Polynomial `iteratedWreathCharPoly` -/

namespace Equiv.Perm

section CharPoly

variable {X : Type*}

private theorem sum_range_succ_eq_zero_add_sum_Icc {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  exact Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩) fun _ _ ↦ rfl

private theorem eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem natDegree_one_sub_X_pow_le {R : Type*} [CommRing R] (k : ℕ) :
    ((1 - Polynomial.X : Polynomial R) ^ k).natDegree ≤ k :=
  Polynomial.natDegree_pow_le.trans (by
    have h1 : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    simpa using Nat.mul_le_mul_left k h1)

private theorem coeff_one_sub_X_pow_self {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    ((1 - Polynomial.X : Polynomial R) ^ k).coeff k = (-1 : R) ^ k := by
  have hmon1 : (Polynomial.X - 1 : Polynomial R).Monic := Polynomial.monic_X_sub_C 1
  have hdeg : ((Polynomial.X - 1 : Polynomial R) ^ k).natDegree = k := by
    rw [hmon1.natDegree_pow, show (Polynomial.X - 1 : Polynomial R) = Polynomial.X - Polynomial.C 1
      by simp, Polynomial.natDegree_X_sub_C, mul_one]
  have hc : ((Polynomial.X - 1 : Polynomial R) ^ k).coeff k = 1 := by
    simpa [hdeg] using (hmon1.pow k).coeff_natDegree
  rw [show (1 - Polynomial.X : Polynomial R) ^ k =
      Polynomial.C ((-1 : R) ^ k) * (Polynomial.X - 1) ^ k by
    rw [show (1 - Polynomial.X : Polynomial R) = -(Polynomial.X - 1) by ring, neg_pow, map_pow,
      map_neg, map_one], Polynomial.coeff_C_mul, hc, mul_one]

private theorem card_fixedPoints_le [Fintype X] (σ : Equiv.Perm X) :
    Nat.card {x : X // σ x = x} ≤ Fintype.card X := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.card_le_univ _

/-- Number $D_S(k) = |\{\sigma \in S \mid |\mathrm{Fix}(\sigma)| = k\}|$ of permutations in $S$
having exactly $k$ fixed points. -/
noncomputable def derangementCount (S : Set (Equiv.Perm X)) (k : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = k}

/-- Definitional unfolding of `Equiv.Perm.derangementCount`. -/
theorem derangementCount_def (S : Set (Equiv.Perm X)) (k : ℕ) :
    derangementCount S k =
      Nat.card {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = k} := rfl

private theorem card_fixedPoints_conj (τ σ : Equiv.Perm X) :
    Nat.card {x : X // (τ * σ * τ⁻¹) x = x} = Nat.card {x : X // σ x = x} :=
  Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨τ⁻¹ x, by
      have h := congrArg (⇑τ⁻¹) hx; simpa [Equiv.Perm.mul_apply] using h⟩,
    fun ⟨x, hx⟩ ↦ ⟨τ x, by simp [Equiv.Perm.mul_apply, hx]⟩,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩

/-- Conjugacy invariance of `Equiv.Perm.derangementCount`. -/
@[simp]
theorem derangementCount_conj (τ : Equiv.Perm X) (S : Set (Equiv.Perm X)) (k : ℕ) :
    derangementCount ((fun σ ↦ τ * σ * τ⁻¹) '' S) k = derangementCount S k :=
  Nat.card_congr ⟨fun ⟨σ', hσ', hcard⟩ ↦ ⟨τ⁻¹ * σ' * τ, by
      obtain ⟨σ, hσ, rfl⟩ := hσ'; simpa [mul_assoc] using hσ, by
      rw [← hcard]; simpa [mul_assoc] using card_fixedPoints_conj τ⁻¹ σ'⟩,
    fun ⟨σ, hσ, hcard⟩ ↦ ⟨τ * σ * τ⁻¹, ⟨σ, hσ, rfl⟩, by rw [card_fixedPoints_conj, hcard]⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩

/-- Sum of `derangementCount S k` over `k ∈ Finset.range (Fintype.card X + 1)` equals
`Nat.card S`. -/
theorem sum_derangementCount_eq_card [Fintype X] (S : Set (Equiv.Perm X)) :
    ∑ k ∈ Finset.range (Fintype.card X + 1), derangementCount S k = Nat.card S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  nth_rw 2 [← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : S ↦ Nat.card {x : X // σ.1 x = x}) (t := Finset.range (Fintype.card X + 1))
    fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_fixedPoints_le σ.1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derangementCount_def, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun ⟨σ, hσ, hk⟩ ↦ ⟨⟨σ, hσ⟩, hk⟩, fun ⟨⟨σ, hσ⟩, hk⟩ ↦ ⟨σ, hσ, hk⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Characteristic polynomial
$f_S(x) = \frac{1}{|S|} \sum_{k=1}^{|X|} D_S(k)\,(1 - (1 - x)^k) \in \mathbb{R}[X]$
of an iterated wreath subset $W_S$. -/
noncomputable def iteratedWreathCharPoly (X : Type*) [Fintype X] (S : Set (Equiv.Perm X)) :
    Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card X),
    ((derangementCount S k : ℝ) / (Nat.card S : ℝ)) • (1 - (1 - Polynomial.X) ^ k)

/-- Definitional unfolding of `Equiv.Perm.iteratedWreathCharPoly`. -/
theorem iteratedWreathCharPoly_def (X : Type*) [Fintype X] (S : Set (Equiv.Perm X)) :
    iteratedWreathCharPoly X S =
      ∑ k ∈ Finset.Icc 1 (Fintype.card X),
        ((derangementCount S k : ℝ) / (Nat.card S : ℝ)) • (1 - (1 - Polynomial.X) ^ k) := rfl

/-- Conjugacy invariance of `Equiv.Perm.iteratedWreathCharPoly`. -/
@[simp]
theorem iteratedWreathCharPoly_conj [Fintype X] (τ : Equiv.Perm X) (S : Set (Equiv.Perm X)) :
    iteratedWreathCharPoly X ((fun σ ↦ τ * σ * τ⁻¹) '' S) = iteratedWreathCharPoly X S := by
  have himg : (fun σ ↦ τ * σ * τ⁻¹) '' S = (MulAut.conj τ) '' S := rfl
  have hcard : Nat.card ↥((fun σ ↦ τ * σ * τ⁻¹) '' S) = Nat.card S := by
    rw [himg]; exact Nat.card_image_of_injective (MulAut.conj τ).injective S
  rw [iteratedWreathCharPoly_def, iteratedWreathCharPoly_def, hcard]
  simp only [derangementCount_conj]

/-- `iteratedWreathCharPoly X S` vanishes at `0`. -/
@[simp]
theorem iteratedWreathCharPoly_eval_zero [Fintype X] (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPoly X S).eval 0 = 0 := by
  rw [iteratedWreathCharPoly_def, eval_finset_sum_poly]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Evaluation of `iteratedWreathCharPoly X S` at `1`. -/
theorem iteratedWreathCharPoly_eval_one [Fintype X] (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPoly X S).eval 1 =
      (∑ k ∈ Finset.Icc 1 (Fintype.card X), (derangementCount S k : ℝ)) / (Nat.card S : ℝ) := by
  rw [iteratedWreathCharPoly_def, eval_finset_sum_poly]
  simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, sub_self, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k hk ↦ by
    rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), sub_zero, mul_one],
    div_eq_mul_inv, Finset.sum_mul]; simp_rw [div_eq_mul_inv]

/-- `iteratedWreathCharPoly X S` maps `[0, 1]` into `[0, 1]`. -/
theorem iteratedWreathCharPoly_eval_mem_Icc [Fintype X] (S : Set (Equiv.Perm X))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (iteratedWreathCharPoly X S).eval x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [iteratedWreathCharPoly_def, eval_finset_sum_poly]
  simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul]
  have hle1 : ∀ k : ℕ, 1 - (1 - x) ^ k ≤ 1 := fun k ↦ by
    linarith [pow_nonneg (by linarith [hx.2] : 0 ≤ 1 - x) k]
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (by
    linarith [pow_le_one₀ (by linarith [hx.2] : 0 ≤ 1 - x) (by linarith [hx.1] : 1 - x ≤ 1)
      (n := k)]),
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle1 k) (by positivity)).trans ?_⟩
  simp only [mul_one, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  rcases eq_or_ne (Nat.card S) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast (Finset.sum_le_sum_of_subset (f := derangementCount S) fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)).trans_eq
        (sum_derangementCount_eq_card S)

/-- `iteratedWreathCharPoly X S` is monotone on `[0, 1]`. -/
theorem iteratedWreathCharPoly_monotoneOn [Fintype X] (S : Set (Equiv.Perm X)) :
    MonotoneOn (fun x ↦ (iteratedWreathCharPoly X S).eval x) (Set.Icc (0 : ℝ) 1) := by
  intro x _ y hy hxy
  dsimp only
  rw [iteratedWreathCharPoly_def, eval_finset_sum_poly, eval_finset_sum_poly]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by
    linarith [pow_le_pow_left₀ (by linarith [hy.2] : 0 ≤ 1 - y) (by linarith : 1 - y ≤ 1 - x) k])
    (by positivity)

private theorem derivative_one_sub_X_pow (k : ℕ) :
    Polynomial.derivative ((1 - Polynomial.X : Polynomial ℝ) ^ k) =
      -Polynomial.C (k : ℝ) * (1 - Polynomial.X) ^ (k - 1) := by
  have hcomp : ((1 - Polynomial.X : Polynomial ℝ) ^ k) =
      (Polynomial.X ^ k).comp (1 - Polynomial.X) := by rw [Polynomial.pow_comp, Polynomial.X_comp]
  rw [hcomp, Polynomial.derivative_comp, Polynomial.derivative_X_pow, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]; ring

/-- First derivative formula for `iteratedWreathCharPoly X S`. -/
theorem derivative_iteratedWreathCharPoly [Fintype X] (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPoly X S).derivative =
      ∑ k ∈ Finset.Icc 1 (Fintype.card X),
        Polynomial.C ((derangementCount S k : ℝ) / (Nat.card S : ℝ) * (k : ℝ)) *
          (1 - Polynomial.X) ^ (k - 1) := by
  rw [iteratedWreathCharPoly_def, Polynomial.derivative_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_one, zero_sub, derivative_one_sub_X_pow k,
    neg_mul, neg_neg, ← mul_assoc, ← Polynomial.C_mul]

/-- Second derivative formula for `iteratedWreathCharPoly X S`. -/
theorem derivative_derivative_iteratedWreathCharPoly [Fintype X] (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPoly X S).derivative.derivative =
      - ∑ k ∈ Finset.Icc 2 (Fintype.card X),
        Polynomial.C ((derangementCount S k : ℝ) / (Nat.card S : ℝ) *
          (k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (1 - Polynomial.X) ^ (k - 2) := by
  rw [derivative_iteratedWreathCharPoly, Polynomial.derivative_sum, ← Finset.sum_neg_distrib]
  rcases le_or_gt 1 (Fintype.card X) with hX | hX
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩),
      show Polynomial.derivative (Polynomial.C ((derangementCount S 1 : ℝ) / (Nat.card S : ℝ) *
        ((1 : ℕ) : ℝ)) * (1 - Polynomial.X) ^ (1 - 1)) = 0 by simp, zero_add,
      show (Finset.Icc 1 (Fintype.card X)).erase 1 = Finset.Icc 2 (Fintype.card X) by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Polynomial.derivative_C_mul, derivative_one_sub_X_pow (k - 1),
      show k - 1 - 1 = k - 2 by omega]; simp only [Polynomial.C_mul]; ring
  · simp [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ Fintype.card X),
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ Fintype.card X)]

/-- First derivative of `iteratedWreathCharPoly X S` is nonnegative on `[0, 1]`. -/
theorem eval_derivative_iteratedWreathCharPoly_nonneg [Fintype X] (S : Set (Equiv.Perm X))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (iteratedWreathCharPoly X S).derivative.eval x := by
  rw [derivative_iteratedWreathCharPoly, eval_finset_sum_poly]
  exact Finset.sum_nonneg fun _ _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have : 0 ≤ 1 - x := by linarith [hx.2]
    positivity

/-- Second derivative of `iteratedWreathCharPoly X S` is nonpositive on `[0, 1]`. -/
theorem eval_derivative_derivative_iteratedWreathCharPoly_nonpos [Fintype X]
    (S : Set (Equiv.Perm X)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (iteratedWreathCharPoly X S).derivative.derivative.eval x ≤ 0 := by
  rw [derivative_derivative_iteratedWreathCharPoly, Polynomial.eval_neg, eval_finset_sum_poly,
    neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have : 0 ≤ 1 - x := by linarith [hx.2]
    positivity

/-- `1 < (iteratedWreathCharPoly X S).natDegree` iff `S` contains a permutation with `≥ 2`
fixed points (`∃ k ∈ Icc 2 |X|, derangementCount S k ≠ 0`) when `S.Nonempty`. -/
theorem natDegree_iteratedWreathCharPoly_gt_one_iff [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) :
    1 < (iteratedWreathCharPoly X S).natDegree ↔
      ∃ k ∈ Finset.Icc 2 (Fintype.card X), derangementCount S k ≠ 0 := by
  classical
  have hSne : (Nat.card S : ℝ) ≠ 0 := by
    have : Nonempty S := hS.to_subtype; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  constructor
  · intro hdeg; by_contra hnone; push Not at hnone
    have hlin : iteratedWreathCharPoly X S =
        Polynomial.C ((derangementCount S 1 : ℝ) / (Nat.card S : ℝ)) * Polynomial.X := by
      rw [iteratedWreathCharPoly_def]
      rcases le_or_gt 1 (Fintype.card X) with hX | hX
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩),
          Finset.sum_eq_zero fun k hk ↦ by
            have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
            have := (Finset.mem_erase.mp hk).1
            simp [hnone k (Finset.mem_Icc.mpr ⟨by omega, hI.2⟩)],
          add_zero, Polynomial.smul_eq_C_mul]; simp [pow_one]
      · have hD1 : derangementCount S 1 = 0 :=
          @Nat.card_of_isEmpty _ ⟨fun ⟨σ, _, hk⟩ ↦ by have := card_fixedPoints_le σ; omega⟩
        simp [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ Fintype.card X), hD1]
    rw [hlin] at hdeg
    have := (Polynomial.natDegree_C_mul_le ((derangementCount S 1 : ℝ) / (Nat.card S : ℝ))
      Polynomial.X).trans Polynomial.natDegree_X_le
    omega
  · rintro ⟨k, hk, hk0⟩
    let T := (Finset.Icc 2 (Fintype.card X)).filter (fun j ↦ derangementCount S j ≠ 0)
    let m := T.max' ⟨k, Finset.mem_filter.mpr ⟨hk, hk0⟩⟩
    have hm := Finset.mem_filter.mp (Finset.max'_mem T ⟨k, Finset.mem_filter.mpr ⟨hk, hk0⟩⟩)
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm.1).1
    have hcoeff_m : (iteratedWreathCharPoly X S).coeff m ≠ 0 := by
      rw [iteratedWreathCharPoly_def, coeff_finset_sum_poly,
        ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm.1).2⟩),
        Finset.sum_eq_zero fun j hj ↦ ?_, add_zero, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega : m = 0 → _),
        zero_sub, coeff_one_sub_X_pow_self m, smul_eq_mul]
      · exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hm.2) hSne)
          (neg_ne_zero.mpr (pow_ne_zero m (by norm_num)))
      · have hne := (Finset.mem_erase.mp hj).1
        have hjI := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
        by_cases hjm : j < m
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt <|
            ((Polynomial.natDegree_smul_le _ _).trans <|
              (Polynomial.natDegree_sub_le (1 : Polynomial ℝ) _).trans <|
                max_le (by simp) (natDegree_one_sub_X_pow_le j)).trans_lt hjm
        · have hj0 : derangementCount S j = 0 := by_contra fun hne0 ↦ by
            have := Finset.le_max' T j
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjI.2⟩, hne0⟩)
            omega
          simp [hj0]
    exact lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero hcoeff_m)

private theorem eval_deriv2_neg_on_Ioo [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) (hdeg : 1 < (iteratedWreathCharPoly X S).natDegree)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (iteratedWreathCharPoly X S).derivative.derivative.eval x < 0 := by
  obtain ⟨k₀, hk₀, hk₀_ne⟩ := (natDegree_iteratedWreathCharPoly_gt_one_iff hS).mp hdeg
  rw [derivative_derivative_iteratedWreathCharPoly, Polynomial.eval_neg, eval_finset_sum_poly,
    neg_lt_zero]
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hSpos : (0 : ℝ) < Nat.card S := by
    have : Nonempty S := hS.to_subtype; exact Nat.cast_pos.mpr Nat.card_pos
  have hk₀2 : 2 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
  have hk₀1_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast show 0 < k₀ - 1 by omega
  have hDpos : (0 : ℝ) < derangementCount S k₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₀_ne)
  refine lt_of_lt_of_le (by positivity :
    0 < (derangementCount S k₀ : ℝ) / (Nat.card S : ℝ) * (k₀ : ℝ) * ((k₀ - 1 : ℕ) : ℝ) *
      (1 - x) ^ (k₀ - 2)) ?_
  have hmem := Finset.single_le_sum (f := fun k ↦ (Polynomial.C ((derangementCount S k : ℝ) /
    (Nat.card S : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (1 - Polynomial.X) ^ (k - 2)).eval x)
    (fun _ _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      have : 0 ≤ 1 - x := h1x.le
      positivity) hk₀
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X] using hmem

/-- When `1 < (iteratedWreathCharPoly X S).natDegree`, the evaluation of
`iteratedWreathCharPoly X S` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_iteratedWreathCharPoly [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) (hdeg : 1 < (iteratedWreathCharPoly X S).natDegree) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ (iteratedWreathCharPoly X S).eval x) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
    (iteratedWreathCharPoly X S).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfun : deriv (fun y ↦ (iteratedWreathCharPoly X S).eval y) =
      fun y ↦ (iteratedWreathCharPoly X S).derivative.eval y :=
    funext fun y ↦ (Polynomial.hasDerivAt _ y).deriv
  change deriv (deriv (fun y ↦ (iteratedWreathCharPoly X S).eval y)) x < 0
  rw [hfun, (Polynomial.hasDerivAt _ x).deriv]; exact eval_deriv2_neg_on_Ioo hS hdeg hx

private theorem eq_zero_of_eval_eq_self_of_natDegree_le_one [Fintype X] (S : Set (Equiv.Perm X))
    (hdeg : (iteratedWreathCharPoly X S).natDegree ≤ 1)
    (hne : iteratedWreathCharPoly X S ≠ Polynomial.X) {x : ℝ}
    (hx : (iteratedWreathCharPoly X S).eval x = x) : x = 0 := by
  let f := iteratedWreathCharPoly X S
  have h0 : f.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [f]
  have hlin : f = Polynomial.C (f.coeff 1) * Polynomial.X := by
    have h0' : (iteratedWreathCharPoly X S).coeff 0 = 0 := h0
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
    rwa [h0', map_zero, add_zero] at h
  have hcoeff_ne : f.coeff 1 ≠ 1 := fun h1 ↦ hne (show f = Polynomial.X by
    rw [hlin, h1, map_one, one_mul])
  change f.eval x = x at hx
  rw [hlin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hx
  exact (mul_eq_zero.mp (by linarith : (f.coeff 1 - 1) * x = 0)).resolve_left
    (sub_ne_zero.mpr hcoeff_ne)

/-- Whenever `iteratedWreathCharPoly X S ≠ Polynomial.X`, it has at most 2 fixed points in
`[0, 1]`. -/
theorem ncard_fixedPoints_iteratedWreathCharPoly_le_two [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) (hne : iteratedWreathCharPoly X S ≠ Polynomial.X) :
    {x ∈ Set.Icc (0 : ℝ) 1 | (iteratedWreathCharPoly X S).eval x = x}.ncard ≤ 2 := by
  let f := iteratedWreathCharPoly X S; let F : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | f.eval x = x}
  have hFfin : F.Finite := (f - Polynomial.X).roots.toFinset.finite_toSet.subset fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, hx.2, sub_self]
  by_cases hdeg : 1 < f.natDegree
  · have hconc := strictConcaveOn_iteratedWreathCharPoly hS hdeg
    by_contra hgt
    have hcard : 2 < hFfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, hFfin.coe_toFinset]
      exact Nat.lt_of_not_le hgt
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hcard
    rw [hFfin.mem_toFinset] at hu hv hw
    have no3 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a < b → b < c → False := fun a ha b hb c hc hab hbc ↦ by
      let t : ℝ := (c - b) / (c - a)
      have hca : c - a ≠ 0 := by linarith
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hcomb : t * a + (1 - t) * c = b := by dsimp only [t]; field_simp [hca]; ring
      have hlt := hconc.2 ha.1 hc.1 (ne_of_lt (hab.trans hbc)) ht0 ht1 (add_sub_cancel t 1)
      simp only [smul_eq_mul] at hlt
      rw [ha.2, hc.2, hcomb, hb.2] at hlt; exact lt_irrefl b hlt
    rcases lt_trichotomy u v with huv' | huv_eq | huv' <;>
      rcases lt_trichotomy v w with hvw' | hvw_eq | hvw' <;>
      rcases lt_trichotomy u w with huw' | huw_eq | huw'
    all_goals first
      | exact absurd huv_eq huv | exact absurd huw_eq huw | exact absurd hvw_eq hvw
      | exact no3 u hu v hv w hw huv' hvw' | exact no3 u hu w hw v hv huw' hvw'
      | exact no3 w hw u hu v hv huw' huv' | exact no3 v hv u hu w hw huv' huw'
      | exact no3 v hv w hw u hu hvw' huw' | exact no3 w hw v hv u hu hvw' huv'
  · exact (Set.ncard_le_ncard (s := F) (fun x hx ↦ Set.mem_singleton_iff.mpr
      (eq_zero_of_eval_eq_self_of_natDegree_le_one S (Nat.le_of_not_lt hdeg) hne hx.2))
      (Set.finite_singleton 0)).trans (by simp)

end CharPoly

end Equiv.Perm

/-! ### 2. Finite-Level Recurrence, `FPP(W_S)`, and Integrality -/

namespace TreeAut

section WreathCharPolyFPP

variable {X : Type*}

/-- Express `levelLeafFixingRatio (iteratedWreathSet X S) n` directly in terms of the finite-level
truncation `TruncatedTreeAut.iteratedWreathSet X S n`. -/
theorem levelLeafFixingRatio_iteratedWreathSet_eq (S : Set (Equiv.Perm X)) (n : ℕ) :
    levelLeafFixingRatio (iteratedWreathSet X S) n =
      (Nat.card {p : TruncatedTreeAut.iteratedWreathSet X S n // p.1.FixesLeaf} : ℝ) /
        (Nat.card (TruncatedTreeAut.iteratedWreathSet X S n) : ℝ) := by
  rw [levelLeafFixingRatio_def, ← TruncatedTreeAut.iteratedWreathSet_def, Nat.card_congr
    (⟨fun ⟨p, hp, hf⟩ ↦ ⟨⟨p, hp⟩, hf⟩, fun ⟨⟨p, hp⟩, hf⟩ ↦ ⟨p, hp, hf⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {p : TruncatedTreeAut X n // p ∈ TruncatedTreeAut.iteratedWreathSet X S n ∧ p.FixesLeaf} ≃
        {p : TruncatedTreeAut.iteratedWreathSet X S n // p.1.FixesLeaf})]

/-- Cardinality of functions `f : α → H` satisfying `P (f x)` for at least one `x ∈ s`. -/
theorem natCard_exists_mem_finset {α H : Type*} [Fintype α] [Finite H]
    (s : Finset α) (P : H → Prop) :
    Nat.card {f : α → H // ∃ x ∈ s, P (f x)} =
      Nat.card H ^ (Fintype.card α - s.card) *
        (Nat.card H ^ s.card - (Nat.card H - Nat.card {h : H // P h}) ^ s.card) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hcompl : Nat.card {f : α → H // ∃ x ∈ s, P (f x)} +
      Nat.card {f : α → H // ¬ ∃ x ∈ s, P (f x)} = Nat.card (α → H) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  have hneg : Nat.card {f : α → H // ¬ ∃ x ∈ s, P (f x)} =
      (Nat.card H - Nat.card {h : H // P h}) ^ s.card *
        Nat.card H ^ (Fintype.card α - s.card) := by
    rw [Nat.card_congr (⟨fun ⟨f, hf⟩ ↦ (fun x ↦ ⟨f x.1, fun hp ↦ hf ⟨x.1, x.2, hp⟩⟩, fun x ↦ f x.1),
        fun ⟨f₁, f₂⟩ ↦ ⟨fun a ↦ if h : a ∈ s then (f₁ ⟨a, h⟩).1 else f₂ ⟨a, h⟩, fun ⟨x, hx, hp⟩ ↦ by
          simp only [hx, ↓reduceDIte] at hp; exact (f₁ ⟨x, hx⟩).2 hp⟩,
        fun _ ↦ Subtype.ext (funext fun a ↦ by by_cases h : a ∈ s <;> simp [h]),
        fun _ ↦ Prod.ext (funext fun ⟨_, ha⟩ ↦ Subtype.ext (by simp [ha]))
          (funext fun ⟨_, ha⟩ ↦ by simp [ha])⟩ :
        {f : α → H // ¬ ∃ x ∈ s, P (f x)} ≃ (↥s → {h : H // ¬ P h}) × ({a : α // a ∉ s} → H)),
      Nat.card_prod, Nat.card_fun, Nat.card_fun]
    have hsub : Nat.card {h : H // ¬ P h} = Nat.card H - Nat.card {h : H // P h} := by
      have : Nat.card {h : H // P h} + Nat.card {h : H // ¬ P h} = Nat.card H := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_filter_add_card_filter_not _
      omega
    rw [hsub, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe,
      Nat.card_eq_fintype_card (α := {a : α // a ∉ s}), Fintype.card_subtype_compl,
      Fintype.card_coe]
  have htot : Nat.card (α → H) = Nat.card H ^ (Fintype.card α - s.card) * Nat.card H ^ s.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := α), ← pow_add,
      Nat.sub_add_cancel (Finset.card_le_univ s)]
  rw [htot, hneg, mul_comm ((Nat.card H - Nat.card {h : H // P h}) ^ s.card)] at hcompl
  rw [Nat.mul_sub]; omega

/-- Exact finite-level recurrence for iterated wreath sets:
`levelLeafFixingRatio (iteratedWreathSet X S) (n + 1) =
(iteratedWreathCharPoly X S).eval (levelLeafFixingRatio (iteratedWreathSet X S) n)`. -/
theorem levelLeafFixingRatio_iteratedWreathSet_succ [Fintype X]
    (S : Set (Equiv.Perm X)) (n : ℕ) :
    levelLeafFixingRatio (iteratedWreathSet X S) (n + 1) =
      (Equiv.Perm.iteratedWreathCharPoly X S).eval
        (levelLeafFixingRatio (iteratedWreathSet X S) n) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [Equiv.Perm.iteratedWreathCharPoly_def, Equiv.Perm.derangementCount_def]
  · have : Fintype S := Fintype.ofFinite S
    let W := TruncatedTreeAut.iteratedWreathSet X S n
    let a := Nat.card W; let b := Nat.card {q : W // q.1.FixesLeaf}
    have hSpos : 0 < Nat.card S := by have : Nonempty S := hS.to_subtype; exact Nat.card_pos
    have ha_pos : 0 < a := by
      change 0 < Nat.card (TruncatedTreeAut.iteratedWreathSet X S n)
      rw [TruncatedTreeAut.card_iteratedWreathSet_of_nonempty hS n]; exact pow_pos hSpos _
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
    have hba : b ≤ a := Finite.card_subtype_le _
    let e_succ : {p : TruncatedTreeAut.iteratedWreathSet X S (n + 1) // p.1.FixesLeaf} ≃
        Σ σ : S, {f : X → W // ∃ x : X, σ.1 x = x ∧ (f x).1.FixesLeaf} :=
      { toFun := fun ⟨⟨p, hp⟩, hfix⟩ ↦
          ⟨⟨p.firstLevelPerm, (TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp hp).1⟩,
            fun x ↦ ⟨p.restrictLetter x,
              (TruncatedTreeAut.mem_iteratedWreathSet_succ_iff.mp hp).2 x⟩,
            (TruncatedTreeAut.fixesLeaf_succ_iff p).mp hfix⟩
        invFun := fun ⟨σ, f, hfix⟩ ↦
          ⟨⟨TruncatedTreeAut.wreathMk σ.1 (fun x ↦ (f x).1),
            TruncatedTreeAut.wreathMk_mem_iteratedWreathSet_iff.mpr ⟨σ.2, fun x ↦ (f x).2⟩⟩,
            (TruncatedTreeAut.fixesLeaf_succ_iff _).mpr <| by
              obtain ⟨x, hx, hfx⟩ := hfix; exact ⟨x, by simp [hx], by simpa using hfx⟩⟩
        left_inv := fun ⟨⟨p, _⟩, _⟩ ↦ Subtype.ext <| Subtype.ext <|
          TruncatedTreeAut.wreathMk_firstLevelPerm_restrictLetter p
        right_inv := fun _ ↦ Sigma.ext (Subtype.ext (by simp))
          (heq_of_eq <| Subtype.ext <| funext fun _ ↦ Subtype.ext (by simp)) }
    have : ∀ σ : S, Fintype {f : X → W // ∃ x : X, σ.1 x = x ∧ (f x).1.FixesLeaf} :=
      fun _ ↦ Fintype.ofFinite _
    have hnum_nat : Nat.card {p : TruncatedTreeAut.iteratedWreathSet X S (n + 1) // p.1.FixesLeaf} =
        ∑ σ : S, let k := (Finset.univ.filter fun x : X ↦ σ.1 x = x).card;
          a ^ (Fintype.card X - k) * (a ^ k - (a - b) ^ k) := by
      rw [Nat.card_congr e_succ, Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      let s := Finset.univ.filter fun x : X ↦ σ.1 x = x
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [s] :
          {f : X → W // ∃ x : X, σ.1 x = x ∧ (f x).1.FixesLeaf} ≃
            {f : X → W // ∃ x ∈ s, (f x).1.FixesLeaf}),
        natCard_exists_mem_finset s (fun q : W ↦ q.1.FixesLeaf)]
    have hterm_real : ∀ σ : S,
        ((a ^ (Fintype.card X - (Finset.univ.filter fun x : X ↦ σ.1 x = x).card) *
          (a ^ (Finset.univ.filter fun x : X ↦ σ.1 x = x).card -
            (a - b) ^ (Finset.univ.filter fun x : X ↦ σ.1 x = x).card) : ℕ) : ℝ) =
        (a : ℝ) ^ Fintype.card X *
          (1 - (1 - (b : ℝ) / (a : ℝ)) ^ Nat.card {x : X // σ.1 x = x}) := fun σ ↦ by
      let k := (Finset.univ.filter fun x : X ↦ σ.1 x = x).card
      have hk_eq : k = Nat.card {x : X // σ.1 x = x} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hle_pow : (a - b) ^ k ≤ a ^ k := Nat.pow_le_pow_left (Nat.sub_le a b) k
      change ((a ^ (Fintype.card X - k) * (a ^ k - (a - b) ^ k) : ℕ) : ℝ) = _
      push_cast [hle_pow, hba]
      rw [← hk_eq, show (a : ℝ) ^ Fintype.card X = (a : ℝ) ^ (Fintype.card X - k) * (a : ℝ) ^ k by
          rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ _)],
        mul_assoc, show (a : ℝ) ^ k * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ k) =
          (a : ℝ) ^ k - ((a : ℝ) - (b : ℝ)) ^ k by
            rw [show 1 - (b : ℝ) / (a : ℝ) = ((a : ℝ) - (b : ℝ)) / (a : ℝ) by
              rw [sub_div, div_self ha_ne], div_pow, mul_sub, mul_one,
              mul_div_cancel₀ _ (pow_ne_zero k ha_ne)]]
    rw [levelLeafFixingRatio_iteratedWreathSet_eq, levelLeafFixingRatio_iteratedWreathSet_eq,
      TruncatedTreeAut.card_iteratedWreathSet_succ, hnum_nat, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow]
    change (∑ σ : S, _) / ((Nat.card S : ℝ) * (a : ℝ) ^ Fintype.card X) = _
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm_real σ, ← Finset.mul_sum, mul_comm (Nat.card S : ℝ),
      mul_div_mul_left _ _ (pow_ne_zero _ ha_ne)]
    have hfib : ∑ σ : S, (1 - (1 - (b : ℝ) / (a : ℝ)) ^ Nat.card {x : X // σ.1 x = x}) =
        ∑ k ∈ Finset.Icc 1 (Fintype.card X),
          (Equiv.Perm.derangementCount S k : ℝ) * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card X + 1))
        (g := fun σ : S ↦ Nat.card {x : X // σ.1 x = x})
        (f := fun σ : S ↦ 1 - (1 - (b : ℝ) / (a : ℝ)) ^ Nat.card {x : X // σ.1 x = x})
        fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Equiv.Perm.card_fixedPoints_le σ.1)),
        Equiv.Perm.sum_range_succ_eq_zero_add_sum_Icc,
        Finset.sum_eq_zero fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2, pow_zero, sub_self],
        zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
        nsmul_eq_mul]
      congr 1
      rw [Equiv.Perm.derangementCount_def, Nat.card_eq_fintype_card]
      exact_mod_cast (show (Finset.univ.filter fun τ : S ↦
          Nat.card {x : X // τ.1 x = x} = k).card =
          Fintype.card {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = k} by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.1, σ.2, hσ⟩,
            fun ⟨σ, hσ, hk⟩ ↦ ⟨⟨σ, hσ⟩, hk⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩)
    rw [hfib, div_eq_mul_inv, Finset.sum_mul, Equiv.Perm.iteratedWreathCharPoly_def,
      Equiv.Perm.eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul]; ring

/-- For any nonempty $S \subseteq \mathrm{Sym}(X)$ over a finite alphabet $X$,
`fixedPointProp (iteratedWreathSet X S)` is the greatest fixed point of
`Equiv.Perm.iteratedWreathCharPoly X S` in `[0, 1]`. -/
theorem fixedPointProp_iteratedWreathSet_isGreatest [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) :
    IsGreatest {x ∈ Set.Icc (0 : ℝ) 1 | (Equiv.Perm.iteratedWreathCharPoly X S).eval x = x}
      (fixedPointProp (iteratedWreathSet X S)) := by
  let f := Equiv.Perm.iteratedWreathCharPoly X S
  have htend := tendsto_levelLeafFixingRatio_iteratedWreathSet S
  have hfix : f.eval (fixedPointProp (iteratedWreathSet X S)) =
      fixedPointProp (iteratedWreathSet X S) :=
    tendsto_nhds_unique ((f.continuous.tendsto _ |>.comp htend).congr fun n ↦
        (levelLeafFixingRatio_iteratedWreathSet_succ S n).symm)
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr htend)
  refine ⟨⟨fixedPointProp_mem_Icc _, hfix⟩, fun y hy ↦ ge_of_tendsto htend
    (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  induction n with
  | zero =>
    rw [levelLeafFixingRatio_zero_of_nonempty (nonempty_iteratedWreathSet_of_nonempty hS)]
    exact hy.1.2
  | succ k ih =>
    rw [levelLeafFixingRatio_iteratedWreathSet_succ S k, ← hy.2]
    exact Equiv.Perm.iteratedWreathCharPoly_monotoneOn S hy.1 (levelLeafFixingRatio_mem_Icc _ k) ih

/-- `fixedPointProp (iteratedWreathSet X S) = 1` iff every permutation in $S$ fixes a letter. -/
theorem fixedPointProp_iteratedWreathSet_eq_one_iff [Finite X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) :
    fixedPointProp (iteratedWreathSet X S) = 1 ↔ ∀ σ ∈ S, ∃ x : X, σ x = x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hSpos : (0 : ℝ) < Nat.card S := by
    have : Nonempty S := hS.to_subtype; exact Nat.cast_pos.mpr Nat.card_pos
  have hD0_iff : Equiv.Perm.derangementCount S 0 = 0 ↔ ∀ σ ∈ S, ∃ x : X, σ x = x := by
    have : Fintype {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = 0} :=
      Fintype.ofFinite _
    rw [Equiv.Perm.derangementCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff,
      isEmpty_subtype]
    refine ⟨fun h σ hσ ↦ by_contra fun hnot ↦ h σ ⟨hσ,
      @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hnot ⟨x, hx⟩⟩⟩, fun h σ ⟨hσ, h0⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := h σ hσ
    have : Nonempty {y : X // σ y = y} := ⟨⟨x, hx⟩⟩; exact Nat.ne_of_gt Nat.card_pos h0
  have hsum_eq : Equiv.Perm.derangementCount S 0 +
      ∑ k ∈ Finset.Icc 1 (Fintype.card X), Equiv.Perm.derangementCount S k = Nat.card S := by
    rw [← Equiv.Perm.sum_range_succ_eq_zero_add_sum_Icc, Equiv.Perm.sum_derangementCount_eq_card]
  have heval1 : (Equiv.Perm.iteratedWreathCharPoly X S).eval 1 = 1 ↔
      Equiv.Perm.derangementCount S 0 = 0 := by
    rw [Equiv.Perm.iteratedWreathCharPoly_eval_one, div_eq_one_iff_eq hSpos.ne']; norm_cast; omega
  refine ⟨fun h1 ↦ hD0_iff.mp <| heval1.mp <| le_antisymm
    (Equiv.Perm.iteratedWreathCharPoly_eval_mem_Icc S ⟨zero_le_one, le_rfl⟩).2 ?_,
    fun hall ↦ le_antisymm (fixedPointProp_le_one _)
      ((fixedPointProp_iteratedWreathSet_isGreatest hS).2
        ⟨⟨zero_le_one, le_rfl⟩, heval1.mpr (hD0_iff.mpr hall)⟩)⟩
  have h := (fixedPointProp_iteratedWreathSet_isGreatest hS).1.2; rw [h1] at h; exact h.ge

/-- `fixedPointProp (iteratedWreathSet X S) = 0` iff
`(iteratedWreathCharPoly X S).derivative.eval 0 ≤ 1` and
`iteratedWreathCharPoly X S ≠ Polynomial.X`. -/
theorem fixedPointProp_iteratedWreathSet_eq_zero_iff [Fintype X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty) :
    fixedPointProp (iteratedWreathSet X S) = 0 ↔
      (Equiv.Perm.iteratedWreathCharPoly X S).derivative.eval 0 ≤ 1 ∧
        Equiv.Perm.iteratedWreathCharPoly X S ≠ Polynomial.X := by
  let f := Equiv.Perm.iteratedWreathCharPoly X S; let L := fixedPointProp (iteratedWreathSet X S)
  have hL_max := fixedPointProp_iteratedWreathSet_isGreatest hS
  constructor
  · intro hL0
    refine ⟨by_contra fun hgt ↦ ?_, fun hX ↦ by
      linarith [hL_max.2 ⟨⟨zero_le_one, le_rfl⟩, by simp [hX]⟩]⟩
    push Not at hgt
    have htend : Filter.Tendsto (fun t : ℝ ↦ (f.eval t - f.eval 0) / (t - 0))
        (𝓝[>] 0) (𝓝 (f.derivative.eval 0)) :=
      ((f.hasDerivAt 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr
        fun t ↦ by simp [sub_zero, div_eq_inv_mul]
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < (f.eval t - f.eval 0) / (t - 0) :=
      (Filter.eventually_iff.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
        (htend.eventually (lt_mem_nhds hgt))
    obtain ⟨t, htIoo, ht_gt⟩ := hev.exists
    simp only [Equiv.Perm.iteratedWreathCharPoly_eval_zero, sub_zero, f] at ht_gt
    have hft : t < f.eval t := by linarith [(lt_div_iff₀ htIoo.1).mp ht_gt]
    have hf1 : f.eval 1 - 1 ≤ 0 := by
      linarith [(Equiv.Perm.iteratedWreathCharPoly_eval_mem_Icc S ⟨zero_le_one, le_rfl⟩).2]
    obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc' htIoo.2.le
      ((f.continuous.sub continuous_id).continuousOn) ⟨hf1, by simp [hft.le]⟩
    have hy_eq : f.eval y = y := by
      have : f.eval y - y = 0 := hy0
      linarith
    linarith [hL_max.2 ⟨⟨le_trans htIoo.1.le hyIcc.1, hyIcc.2⟩, hy_eq⟩, htIoo.1, hyIcc.1]
  · rintro ⟨hderiv, hneX⟩; by_contra hne0
    have hL_pos : 0 < L := lt_of_le_of_ne (fixedPointProp_nonneg _) (Ne.symm hne0)
    by_cases hdeg : 1 < f.natDegree
    · obtain ⟨c, hcIoo, hc⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f.eval x)
        (fun x ↦ f.derivative.eval x) hL_pos f.continuousOn (fun x _ ↦ f.hasDerivAt x)
      have hc_eq1 : f.derivative.eval c = 1 := by
        rw [hc, hL_max.1.2, Equiv.Perm.iteratedWreathCharPoly_eval_zero, sub_zero,
          div_self hL_pos.ne']
      have hanti : StrictAntiOn (fun x ↦ f.derivative.eval x) (Set.Icc (0 : ℝ) 1) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 1) f.derivative.continuousOn fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(f.derivative.hasDerivAt x).deriv]
          exact Equiv.Perm.eval_deriv2_neg_on_Ioo hS hdeg hx
      linarith [hanti ⟨le_rfl, zero_le_one⟩ ⟨hcIoo.1.le, hcIoo.2.le.trans hL_max.1.1.2⟩ hcIoo.1]
    · exact hL_pos.ne' (Equiv.Perm.eq_zero_of_eval_eq_self_of_natDegree_le_one S
        (Nat.le_of_not_lt hdeg) hneX hL_max.1.2)

/-- `{0, 1}` dichotomy: whenever `(iteratedWreathCharPoly X S).derivative.eval 0 ≤ 1`,
`fixedPointProp (iteratedWreathSet X S)` equals `1` or `0`. -/
theorem fixedPointProp_iteratedWreathSet_eq_one_or_zero_of_deriv_le_one [Fintype X]
    {S : Set (Equiv.Perm X)} (hS : S.Nonempty)
    (hderiv : (Equiv.Perm.iteratedWreathCharPoly X S).derivative.eval 0 ≤ 1) :
    fixedPointProp (iteratedWreathSet X S) = 1 ∨
      fixedPointProp (iteratedWreathSet X S) = 0 := by
  by_cases hX : Equiv.Perm.iteratedWreathCharPoly X S = Polynomial.X
  · left
    exact le_antisymm (fixedPointProp_le_one _)
      ((fixedPointProp_iteratedWreathSet_isGreatest hS).2 ⟨⟨zero_le_one, le_rfl⟩, by simp [hX]⟩)
  · right
    exact (fixedPointProp_iteratedWreathSet_eq_zero_iff hS).mpr ⟨hderiv, hX⟩

private noncomputable def iteratedWreathCharPolyInt (X : Type*) [Fintype X]
    (S : Set (Equiv.Perm X)) : Polynomial ℤ :=
  (∑ k ∈ Finset.Icc 1 (Fintype.card X),
    Polynomial.C (Equiv.Perm.derangementCount S k : ℤ) * (1 - (1 - Polynomial.X) ^ k)) -
      Polynomial.C (Nat.card S : ℤ) * Polynomial.X

private theorem aeval_iteratedWreathCharPolyInt [Fintype X] (S : Set (Equiv.Perm X)) (x : ℝ) :
    Polynomial.aeval x (iteratedWreathCharPolyInt X S) =
      (Nat.card S : ℝ) * ((Equiv.Perm.iteratedWreathCharPoly X S).eval x - x) := by
  classical
  rw [iteratedWreathCharPolyInt, Equiv.Perm.iteratedWreathCharPoly_def, map_sub, map_sum,
    Equiv.Perm.eval_finset_sum_poly]
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X, map_natCast,
    Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul]
  rcases eq_or_ne (Nat.card S) 0 with h0 | hne
  · have : Fintype S := Fintype.ofFinite S
    have hE : IsEmpty S := Fintype.card_eq_zero_iff.mp (by rwa [← Nat.card_eq_fintype_card])
    have hD0 : ∀ k, Equiv.Perm.derangementCount S k = 0 := fun k ↦
      @Nat.card_of_isEmpty _ ⟨fun ⟨σ, hσ, _⟩ ↦ hE.false ⟨σ, hσ⟩⟩
    simp [hD0]
  · have hSne : (Nat.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp

private theorem natDegree_iteratedWreathCharPolyInt_le [Fintype X] (hX : 1 ≤ Fintype.card X)
    (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPolyInt X S).natDegree ≤ Fintype.card X :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_sub_le _ _).trans <|
        max_le (by simp)
          ((Equiv.Perm.natDegree_one_sub_X_pow_le k).trans (Finset.mem_Icc.mp hk).2)))
    ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hX)))

private theorem coeff_zero_iteratedWreathCharPolyInt [Fintype X] (S : Set (Equiv.Perm X)) :
    (iteratedWreathCharPolyInt X S).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, iteratedWreathCharPolyInt, Polynomial.eval_sub,
    Equiv.Perm.eval_finset_sum_poly]
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow]

/-- For `2 ≤ Fintype.card X` and nonempty `S`, `fixedPointProp (iteratedWreathSet X S)` is a
root of a nonzero integer polynomial of degree `≤ Fintype.card X - 1`. -/
theorem exists_int_poly_root_fixedPointProp_iteratedWreathSet [Fintype X]
    (hX : 2 ≤ Fintype.card X) {S : Set (Equiv.Perm X)} (hS : S.Nonempty) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ Fintype.card X - 1 ∧
      Polynomial.aeval (fixedPointProp (iteratedWreathSet X S)) p = 0 := by
  let L := fixedPointProp (iteratedWreathSet X S)
  by_cases hL0 : L = 0
  · exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp; omega,
      by dsimp only [L] at hL0; rw [hL0, Polynomial.aeval_X]⟩
  · have hSne : (Nat.card S : ℝ) ≠ 0 := by
      have : Nonempty S := hS.to_subtype; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    by_cases hp0 : iteratedWreathCharPolyInt X S = 0
    · have hL1 : L = 1 := le_antisymm (fixedPointProp_le_one _)
        ((fixedPointProp_iteratedWreathSet_isGreatest hS).2 ⟨⟨zero_le_one, le_rfl⟩, by
          have hae := aeval_iteratedWreathCharPolyInt S 1; rw [hp0, map_zero] at hae
          linarith [(mul_eq_zero.mp hae.symm).resolve_left hSne]⟩)
      exact ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1,
        by rw [show (1 : Polynomial ℤ) = Polynomial.C 1 by rfl, Polynomial.natDegree_X_sub_C]
           omega,
        by rw [map_sub, Polynomial.aeval_X, map_one]; dsimp only [L] at hL1; rw [hL1, sub_self]⟩
    · let q := (iteratedWreathCharPolyInt X S).divX
      have hmul : Polynomial.X * q = iteratedWreathCharPolyInt X S := by
        have h := Polynomial.X_mul_divX_add (iteratedWreathCharPolyInt X S)
        rwa [coeff_zero_iteratedWreathCharPolyInt S, map_zero, add_zero] at h
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [← hmul, h, mul_zero])
      have hdeg : q.natDegree ≤ Fintype.card X - 1 := by
        have hnat := natDegree_iteratedWreathCharPolyInt_le (by omega) S
        rw [← hmul, Polynomial.natDegree_mul Polynomial.X_ne_zero hq0,
          Polynomial.natDegree_X] at hnat; omega
      have hfull : Polynomial.aeval L (iteratedWreathCharPolyInt X S) = 0 := by
        rw [aeval_iteratedWreathCharPolyInt, (fixedPointProp_iteratedWreathSet_isGreatest hS).1.2,
          sub_self, mul_zero]
      rw [← hmul, map_mul, Polynomial.aeval_X] at hfull
      exact ⟨q, hq0, hdeg, (mul_eq_zero.mp hfull).resolve_left hL0⟩

/-- For `2 ≤ Fintype.card X` and nonempty `S`, `fixedPointProp (iteratedWreathSet X S)` is a
root of a nonzero rational polynomial of degree `≤ Fintype.card X - 1`. -/
theorem exists_rat_poly_root_fixedPointProp_iteratedWreathSet [Fintype X]
    (hX : 2 ≤ Fintype.card X) {S : Set (Equiv.Perm X)} (hS : S.Nonempty) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ Fintype.card X - 1 ∧
      Polynomial.aeval (fixedPointProp (iteratedWreathSet X S)) p = 0 := by
  obtain ⟨p, hp0, hdeg, hroot⟩ := exists_int_poly_root_fixedPointProp_iteratedWreathSet hX hS
  have hinj : Function.Injective (algebraMap ℤ ℚ) := fun a b h ↦ by simpa using h
  refine ⟨p.map (algebraMap ℤ ℚ),
    fun h ↦ hp0 (Polynomial.map_injective _ hinj (by rw [Polynomial.map_zero]; exact h)),
    Polynomial.natDegree_map_le.trans hdeg, ?_⟩
  rwa [← Polynomial.aeval_eq_aeval_map (by ext n; simp)]

/-- For `2 ≤ Fintype.card X` and nonempty `S`, `fixedPointProp (iteratedWreathSet X S)` is a
root of a nonzero polynomial over $\mathbb{Z}[1 / |S|]$ of degree `≤ Fintype.card X - 1`. -/
theorem exists_invCard_poly_root_fixedPointProp_iteratedWreathSet [Fintype X]
    (hX : 2 ≤ Fintype.card X) {S : Set (Equiv.Perm X)} (hS : S.Nonempty) :
    ∃ p : Polynomial (Subring.closure {((Nat.card S : ℝ))⁻¹}),
      p ≠ 0 ∧ p.natDegree ≤ Fintype.card X - 1 ∧
        Polynomial.aeval (fixedPointProp (iteratedWreathSet X S)) p = 0 := by
  let R := Subring.closure {((Nat.card S : ℝ))⁻¹}
  obtain ⟨p, hp0, hdeg, hroot⟩ := exists_int_poly_root_fixedPointProp_iteratedWreathSet hX hS
  have hinj : Function.Injective (Int.castRingHom R) := fun a b h ↦
    Int.cast_injective (α := ℝ) (congrArg Subtype.val h)
  refine ⟨p.map (Int.castRingHom R),
    fun h ↦ hp0 (Polynomial.map_injective _ hinj (by rw [Polynomial.map_zero]; exact h)),
    Polynomial.natDegree_map_le.trans hdeg, ?_⟩
  rwa [← Polynomial.aeval_eq_aeval_map (by ext n; simp)]

/-- Repaired integrality criterion: if `S` is nonempty and its unique maximal fixed-point count
has `derangementCount S k = 1` (with `derangementCount S j = 0` for all `j > k`), then
`fixedPointProp (iteratedWreathSet X S)` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_fixedPointProp_iteratedWreathSet [Finite X] {S : Set (Equiv.Perm X)}
    (hS : S.Nonempty)
    (hk : ∃ k : ℕ, Equiv.Perm.derangementCount S k = 1 ∧
      ∀ j > k, Equiv.Perm.derangementCount S j = 0) :
    IsIntegral ℤ (fixedPointProp (iteratedWreathSet X S)) := by
  have : Fintype X := Fintype.ofFinite X; obtain ⟨k, hk1, hk_gt⟩ := hk
  let L := fixedPointProp (iteratedWreathSet X S)
  by_cases hL0 : L = 0
  · rw [show fixedPointProp (iteratedWreathSet X S) = 0 from hL0]; exact isIntegral_zero
  · by_cases hk2 : k < 2
    · have hdeg_le : (Equiv.Perm.iteratedWreathCharPoly X S).natDegree ≤ 1 := by_contra fun hgt ↦ by
        obtain ⟨j, hj, hj0⟩ := (Equiv.Perm.natDegree_iteratedWreathCharPoly_gt_one_iff hS).mp
          (Nat.lt_of_not_le hgt)
        exact hj0 (hk_gt j (by have := (Finset.mem_Icc.mp hj).1; omega))
      have hX : Equiv.Perm.iteratedWreathCharPoly X S = Polynomial.X := by_contra fun hne ↦
        hL0 (Equiv.Perm.eq_zero_of_eval_eq_self_of_natDegree_le_one S hdeg_le hne
          (fixedPointProp_iteratedWreathSet_isGreatest hS).1.2)
      have hL1 : L = 1 := le_antisymm (fixedPointProp_le_one _)
        ((fixedPointProp_iteratedWreathSet_isGreatest hS).2 ⟨⟨zero_le_one, le_rfl⟩, by simp [hX]⟩)
      rw [show fixedPointProp (iteratedWreathSet X S) = 1 from hL1]; exact isIntegral_one
    · have hk_ge2 : 2 ≤ k := Nat.le_of_not_lt hk2
      have hk_le : k ≤ Fintype.card X := by
        obtain ⟨⟨σ, _, hcard⟩⟩ :=
          (Nat.card_pos_iff.mp (by omega : 0 < Equiv.Perm.derangementCount S k)).1
        exact hcard ▸ Equiv.Perm.card_fixedPoints_le σ
      let p := iteratedWreathCharPolyInt X S
      have hterm_deg : ∀ j ∈ (Finset.Icc 1 (Fintype.card X)).erase k,
          (Polynomial.C (Equiv.Perm.derangementCount S j : ℤ) *
            (1 - (1 - Polynomial.X : Polynomial ℤ) ^ j)).natDegree < k := fun j hj ↦ by
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        by_cases hjk : j < k
        · exact ((Polynomial.natDegree_C_mul_le _ _).trans <|
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by simp) (Equiv.Perm.natDegree_one_sub_X_pow_le j))).trans_lt hjk
        · rw [hk_gt j (lt_of_le_of_ne (le_of_not_gt hjk) (Ne.symm hne))]; simp; omega
      have hp_coeff_k : p.coeff k = -((-1 : ℤ) ^ k) := by
        rw [show p = iteratedWreathCharPolyInt X S from rfl, iteratedWreathCharPolyInt,
          Polynomial.coeff_sub, Equiv.Perm.coeff_finset_sum_poly, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, ite_eq_right_iff.mpr (by omega : 1 = k → _), mul_zero, sub_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩),
          Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hterm_deg j hj),
          add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
          ite_eq_right_iff.mpr (by omega : k = 0 → _), zero_sub,
          Equiv.Perm.coeff_one_sub_X_pow_self k, hk1, Nat.cast_one, one_mul]
      have hp_deg : p.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ by
          by_cases hjk : j ≤ k
          · exact (Polynomial.natDegree_C_mul_le _ _).trans <|
              (Polynomial.natDegree_sub_le _ _).trans
                (max_le (by simp) ((Equiv.Perm.natDegree_one_sub_X_pow_le j).trans hjk))
          · simp [hk_gt j (Nat.lt_of_not_le hjk)]))
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))))
      have hp_nat : p.natDegree = k :=
        le_antisymm hp_deg (Polynomial.le_natDegree_of_ne_zero (by rw [hp_coeff_k]; simp))
      have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp_coeff_k
      have hmul : Polynomial.X * p.divX = p := by
        have h := Polynomial.X_mul_divX_add p
        rwa [coeff_zero_iteratedWreathCharPolyInt S, map_zero, add_zero] at h
      have hdiv_ne : p.divX ≠ 0 := fun h ↦ hp0 (by rw [← hmul, h, mul_zero])
      have hdiv_deg : p.divX.natDegree = k - 1 := by
        have h := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdiv_ne, Polynomial.natDegree_X,
          hp_nat] at h; omega
      have hdiv_lead : p.divX.leadingCoeff = -((-1 : ℤ) ^ k) := by
        rw [Polynomial.leadingCoeff, hdiv_deg]
        have hcoeff := congrArg (fun r : Polynomial ℤ ↦ r.coeff ((k - 1) + 1)) hmul
        rwa [Polynomial.coeff_X_mul, show k - 1 + 1 = k by omega, hp_coeff_k] at hcoeff
      refine ⟨Polynomial.C (-((-1 : ℤ) ^ k)) * p.divX, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hdiv_lead,
          neg_mul_neg, ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      · have hfull : Polynomial.aeval L p = 0 := by
          rw [aeval_iteratedWreathCharPolyInt,
            (fixedPointProp_iteratedWreathSet_isGreatest hS).1.2, sub_self, mul_zero]
        rw [← hmul, map_mul, Polynomial.aeval_X] at hfull
        change Polynomial.aeval L (Polynomial.C (-((-1 : ℤ) ^ k)) * p.divX) = 0
        rw [map_mul, (mul_eq_zero.mp hfull).resolve_left hL0, mul_zero]

/-- Whenever `1 ∈ S`, `fixedPointProp (iteratedWreathSet X S)` is an algebraic integer
(`IsIntegral ℤ`). -/
theorem isIntegral_fixedPointProp_iteratedWreathSet_of_one_mem [Finite X]
    {S : Set (Equiv.Perm X)} (h1 : (1 : Equiv.Perm X) ∈ S) :
    IsIntegral ℤ (fixedPointProp (iteratedWreathSet X S)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  refine isIntegral_fixedPointProp_iteratedWreathSet ⟨1, h1⟩ ⟨Fintype.card X, ?_, fun j hj ↦
    @Nat.card_of_isEmpty _ ⟨fun ⟨σ, _, hcard⟩ ↦ by
      have := Equiv.Perm.card_fixedPoints_le σ; omega⟩⟩
  have : Unique {σ : Equiv.Perm X // σ ∈ S ∧ Nat.card {x : X // σ x = x} = Fintype.card X} :=
    ⟨⟨⟨1, h1, by simp [Nat.card_eq_fintype_card]⟩⟩, fun ⟨σ, _, hcard⟩ ↦ Subtype.ext <| by
      have hsub : (Finset.univ.filter fun x : X ↦ σ x = x) = Finset.univ :=
        Finset.eq_univ_of_card _
          (by simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard)
      ext x
      have hx := Finset.mem_univ x
      rw [← hsub] at hx
      exact (Finset.mem_filter.mp hx).2⟩
  exact Nat.card_unique

end WreathCharPolyFPP

end TreeAut
