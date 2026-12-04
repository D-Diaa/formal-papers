module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Siegel's Lemma and Dyadic Scales of Bounded Integer Linear Combinations

This module develops classical pigeonhole bounds for integer linear systems (Siegel's lemma)
together with sharp bounds on the number of dyadic scales attained by bounded integer linear
combinations of a finite set of real numbers, as well as the polynomial-degree function field
analogue.

## Main definitions

* `PaperLib.NumberTheory.DiophantineApproximation.boundedIntComb`: the set $A(X, C)$ of integer
  linear combinations $\sum_{x \in X} f(x) x$ with $|f(x)| \le C$.
* `PaperLib.NumberTheory.DiophantineApproximation.dyadicDegree`: the dyadic degree
  $\lfloor \log_2 |y| \rfloor \in \mathbb{Z}$ of a nonzero real number.
* `PaperLib.NumberTheory.DiophantineApproximation.dyadicInterval`: the signed dyadic interval
  containing a real number (with $\{0\}$ as a separate interval).
* `PaperLib.NumberTheory.DiophantineApproximation.dyadicIntervalsOf`: the set $\mathrm{Dyad}(Y)$
  of dyadic intervals intersecting $Y \subseteq \mathbb{R}$.
* `PaperLib.NumberTheory.DiophantineApproximation.dyadicDegreeSet`: the set of dyadic degrees
  of positive elements in $Y \subseteq \mathbb{R}$.
* `PaperLib.NumberTheory.DiophantineApproximation.IsBoundedLinearIndependent`: $C_1$-linear
  independence over bounded integer coefficient vectors.
* `PaperLib.NumberTheory.DiophantineApproximation.IsRatioSeparated`: $R$-separated positive
  sequences $z_{i+1} \ge R z_i$.

## Main results

* `PaperLib.NumberTheory.DiophantineApproximation.siegel_lemma`: classical pigeonhole Siegel's
  lemma bounding the $\ell_\infty$ norm of a nonzero integer kernel vector by
  $(N H)^{M / (N - M)}$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_degree_boundedPolyComb_le`: function
  field degree bound $(m + 1) |X|$ for polynomial combinations of degree at most $m$.
* `PaperLib.NumberTheory.DiophantineApproximation.exists_degreeGap_boundedLinearIndependent`:
  degree-gap criterion for $C_1$-linear independence.
* `PaperLib.NumberTheory.DiophantineApproximation.exists_leftKernel_bound_of_log_rows`:
  Siegel left-kernel norm bound $O(C)$ for $N \times n$ integer matrices with
  $n \ln n - 1 \le N \le n \ln n$ and $n \ge 9$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_ratioSeparated_le`: gap principle
  showing any $(2kC+1)$-separated positive sequence in $A(X, C)$ has length at most $2k - 1$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_dyadic_intersect_Ico_le`: dyadic
  interval covering bound $\lfloor \log_2(b/a) \rfloor + 2$ for $[a, b)$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_dyadicIntervalsOf_boundedIntComb_le`:
  effective bound
  $|\mathrm{Dyad}(A(X, C))| \le 2(2|X| - 1)(\lfloor \log_2(2|X|C + 1) \rfloor + 2) + 1$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_dyadicIntervalsOf_boundedIntComb_asymp`:
  asymptotic bound $|\mathrm{Dyad}(A(X, C))| = O_C(|X| \log |X|)$.
* `PaperLib.NumberTheory.DiophantineApproximation.card_dyadicDegreeSet_unitaryComb_asymp`:
  unitary signed subset sum bound $|\mathrm{Deg}(A(X, 1))| = O(|X| \log |X|)$.

## References

* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Springer, 2000,
  Part D, Lemma D.4.1 (Siegel's lemma).
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation

open scoped BigOperators Matrix

/-- Classical pigeonhole Siegel's lemma: for an $M \times N$ integer matrix $B$ with
$0 < M < N$ and entrywise bound $|B_{i,j}| \le H$ ($H \ge 1$), there exists a nonzero integer
vector $c \in \mathbb{Z}^N$ with $B c = 0$ and $\|c\|_\infty \le (N H)^{M / (N - M)}$. -/
theorem siegel_lemma {M N : ℕ} (hM : 0 < M) (hMN : M < N)
    (B : Matrix (Fin M) (Fin N) ℤ) {H : ℝ} (hH : 1 ≤ H)
    (hB : ∀ i j, |(B i j : ℝ)| ≤ H) :
    ∃ c : Fin N → ℤ, c ≠ 0 ∧ B.mulVec c = 0 ∧
      ∀ j, |(c j : ℝ)| ≤ ((N : ℝ) * H) ^ ((M : ℝ) / ((N : ℝ) - (M : ℝ))) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hM hMN)
  have hNH_ge_one : (1 : ℝ) ≤ (N : ℝ) * H := by
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (lt_trans hM hMN)
    nlinarith
  set exp : ℝ := (M : ℝ) / ((N : ℝ) - (M : ℝ)) with hexp_def
  have hNM_pos : (0 : ℝ) < (N : ℝ) - (M : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hMN)
  have hexp_pos : 0 < exp := div_pos (Nat.cast_pos.mpr hM) hNM_pos
  set bound : ℝ := ((N : ℝ) * H) ^ exp with hbound_def
  have hbound_ge_one : 1 ≤ bound := Real.one_le_rpow hNH_ge_one (le_of_lt hexp_pos)
  set K : ℕ := ⌊bound⌋₊ with hK_def
  have hK_le : (K : ℝ) ≤ bound := Nat.floor_le (by linarith)
  have hbound_lt_K1 : bound < (K : ℝ) + 1 := Nat.lt_floor_add_one bound
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  -- Define positive and negative row sums
  let posSum (i : Fin M) : ℕ := ∑ j : Fin N, (B i j).toNat
  let negSum (i : Fin M) : ℕ := ∑ j : Fin N, (-B i j).toNat
  have hrow_sum : ∀ i : Fin M, ((posSum i + negSum i : ℕ) : ℝ) ≤ (N : ℝ) * H := by
    intro i
    have hsum_eq :
        ((posSum i + negSum i : ℕ) : ℝ) = ∑ j : Fin N, |(B i j : ℝ)| := by
      simp only [posSum, negSum, Nat.cast_add, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases le_total 0 (B i j) with h | h
      · have h1 : (B i j).toNat = B i j := Int.toNat_of_nonneg h
        have h2 : (-B i j).toNat = 0 := Int.toNat_eq_zero.mpr (by linarith)
        rw [h2, Nat.cast_zero, add_zero, abs_of_nonneg (by exact_mod_cast h)]
        exact_mod_cast h1
      · have h1 : (B i j).toNat = 0 := Int.toNat_eq_zero.mpr h
        have h2 : ((-B i j).toNat : ℤ) = -B i j := Int.toNat_of_nonneg (by linarith)
        rw [h1, Nat.cast_zero, zero_add, abs_of_nonpos (by exact_mod_cast h)]
        exact_mod_cast h2
    rw [hsum_eq]
    calc
      ∑ j : Fin N, |(B i j : ℝ)| ≤ ∑ _j : Fin N, H :=
        Finset.sum_le_sum fun j _ ↦ hB i j
      _ = (N : ℝ) * H := by simp [Finset.sum_const, Finset.card_univ]
  -- Map {0, ..., K}^N into the box of row sums
  let dom := Fin N → Fin (K + 1)
  let cod := (i : Fin M) → Fin (K * (posSum i + negSum i) + 1)
  have hrow_bounds : ∀ (x : dom) (i : Fin M),
      -(K : ℤ) * (negSum i : ℤ) ≤ (B.mulVec (fun j ↦ (x j : ℤ))) i ∧
      (B.mulVec (fun j ↦ (x j : ℤ))) i ≤ (K : ℤ) * (posSum i : ℤ) := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, posSum, negSum, Nat.cast_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hx0 : (0 : ℤ) ≤ (x j : ℤ) := Nat.cast_nonneg _
      have hxK : (x j : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
      rcases le_total 0 (B i j) with h | h
      · have hneg : (-B i j).toNat = 0 := Int.toNat_eq_zero.mpr (by linarith)
        simp only [hneg, Nat.cast_zero, mul_zero]
        exact mul_nonneg h hx0
      · have hneg : ((-B i j).toNat : ℤ) = -B i j := Int.toNat_of_nonneg (by linarith)
        rw [hneg]
        nlinarith
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hx0 : (0 : ℤ) ≤ (x j : ℤ) := Nat.cast_nonneg _
      have hxK : (x j : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
      rcases le_total 0 (B i j) with h | h
      · have hpos : ((B i j).toNat : ℤ) = B i j := Int.toNat_of_nonneg h
        rw [hpos]
        nlinarith
      · have hpos : (B i j).toNat = 0 := Int.toNat_eq_zero.mpr h
        simp only [hpos, Nat.cast_zero, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg h hx0
  let f : dom → cod := fun x i ↦
    ⟨((B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)).toNat, by
      have ⟨hlo, hhi⟩ := hrow_bounds x i
      have hnonneg : 0 ≤ (B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ) := by
        linarith
      have hle_int :
          (B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ) ≤
            (K : ℤ) * (posSum i : ℤ) + (K : ℤ) * (negSum i : ℤ) := by linarith
      have hcast :
          (((B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)).toNat : ℤ) =
            (B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ) :=
        Int.toNat_of_nonneg hnonneg
      have hdist :
          (K : ℤ) * (posSum i : ℤ) + (K : ℤ) * (negSum i : ℤ) =
            (K : ℤ) * ((posSum i + negSum i : ℕ) : ℤ) := by push_cast; ring
      omega⟩
  have hcard_lt : Fintype.card cod < Fintype.card dom := by
    rw [Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    -- Compare via ℝ
    have hreal :
        ((∏ i : Fin M, (K * (posSum i + negSum i) + 1) : ℕ) : ℝ) < (((K + 1) ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hprod_le :
          ∏ i : Fin M, ((K * (posSum i + negSum i) + 1 : ℕ) : ℝ) ≤
            (((K : ℝ) + 1) * ((N : ℝ) * H)) ^ M := by
        calc
          ∏ i : Fin M, ((K * (posSum i + negSum i) + 1 : ℕ) : ℝ)
              ≤ ∏ _i : Fin M, (((K : ℝ) + 1) * ((N : ℝ) * H)) := by
                refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
                push_cast
                have hi := hrow_sum i
                push_cast at hi
                nlinarith
          _ = (((K : ℝ) + 1) * ((N : ℝ) * H)) ^ M := by
                simp [Finset.prod_const, Finset.card_univ]
      refine lt_of_le_of_lt hprod_le ?_
      rw [mul_pow]
      have hNH_pow_lt : ((N : ℝ) * H) ^ M < ((K : ℝ) + 1) ^ (N - M) := by
        have h1 : ((N : ℝ) * H) ^ (M : ℝ) < ((K : ℝ) + 1) ^ ((N : ℝ) - (M : ℝ)) := by
          have hpow :
              (((N : ℝ) * H) ^ exp) ^ ((N : ℝ) - (M : ℝ)) = ((N : ℝ) * H) ^ (M : ℝ) := by
            rw [← Real.rpow_mul (by linarith), hexp_def, div_mul_cancel₀ _ (ne_of_gt hNM_pos)]
          rw [← hpow]
          exact Real.rpow_lt_rpow (by positivity) hbound_lt_K1 hNM_pos
        have h2 : ((N : ℝ) * H) ^ (M : ℝ) = ((N : ℝ) * H) ^ M := Real.rpow_natCast _ M
        have h3 : ((K : ℝ) + 1) ^ ((N : ℝ) - (M : ℝ)) = ((K : ℝ) + 1) ^ (N - M) := by
          rw [← Nat.cast_sub (le_of_lt hMN), Real.rpow_natCast]
        linarith
      have hpow_split :
          ((K : ℝ) + 1) ^ N = ((K : ℝ) + 1) ^ M * ((K : ℝ) + 1) ^ (N - M) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hMN)]
      rw [hpow_split]
      exact mul_lt_mul_of_pos_left hNH_pow_lt (pow_pos hK1_pos M)
    exact_mod_cast hreal
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  refine ⟨fun j ↦ (x j : ℤ) - (y j : ℤ), ?_, ?_, ?_⟩
  · intro hzero
    apply hxy
    funext j
    have hj : (x j : ℤ) - (y j : ℤ) = 0 := congr_fun hzero j
    exact Fin.ext (by omega)
  · ext i
    have hi_val := congr_arg Fin.val (congr_fun hfxy i)
    dsimp only [f] at hi_val
    have hnx := (hrow_bounds x i).1
    have hny := (hrow_bounds y i).1
    have hpx :
        (((B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)).toNat : ℤ) =
          (B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ) :=
      Int.toNat_of_nonneg (by linarith)
    have hpy :
        (((B.mulVec (fun j ↦ (y j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)).toNat : ℤ) =
          (B.mulVec (fun j ↦ (y j : ℤ))) i + (K : ℤ) * (negSum i : ℤ) :=
      Int.toNat_of_nonneg (by linarith)
    have heq : (B.mulVec (fun j ↦ (x j : ℤ))) i = (B.mulVec (fun j ↦ (y j : ℤ))) i := by
      have : ((B.mulVec (fun j ↦ (x j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)) =
          ((B.mulVec (fun j ↦ (y j : ℤ))) i + (K : ℤ) * (negSum i : ℤ)) := by
        rw [← hpx, ← hpy, hi_val]
      linarith
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at heq ⊢
    rw [← sub_eq_zero] at heq
    rw [← Finset.sum_sub_distrib] at heq
    convert heq using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro j
    have hx : (x j : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
    have hy : (y j : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (y j).isLt
    have hx0 : (0 : ℤ) ≤ (x j : ℤ) := Nat.cast_nonneg _
    have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Nat.cast_nonneg _
    have habs : |(x j : ℝ) - (y j : ℝ)| ≤ (K : ℝ) := by
      rw [abs_le]
      have hx' : (x j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hx
      have hy' : (y j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hy
      have hx0' : (0 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx0
      have hy0' : (0 : ℝ) ≤ (y j : ℝ) := by exact_mod_cast hy0
      constructor <;> linarith
    push_cast
    exact le_trans habs hK_le

/-- The set $A(X, C)$ of real numbers expressible as $\sum_{x \in X} f(x) x$ for integer
coefficients $f : X \to \mathbb{Z}$ satisfying $|f(x)| \le C$. -/
def boundedIntComb (X : Finset ℝ) (C : ℝ) : Set ℝ :=
  {y : ℝ | ∃ f : ℝ → ℤ, (∀ x ∈ X, |(f x : ℝ)| ≤ C) ∧ y = ∑ x ∈ X, (f x : ℝ) * x}

/-- Membership characterization for `boundedIntComb`. -/
theorem mem_boundedIntComb_iff {X : Finset ℝ} {C y : ℝ} :
    y ∈ boundedIntComb X C ↔
      ∃ f : ℝ → ℤ, (∀ x ∈ X, |(f x : ℝ)| ≤ C) ∧ y = ∑ x ∈ X, (f x : ℝ) * x :=
  Iff.rfl

/-- Difference of two elements in `boundedIntComb X C` lies in `boundedIntComb X (2 * C)`. -/
theorem sub_mem_boundedIntComb {X : Finset ℝ} {C y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ boundedIntComb X C) (hy₂ : y₂ ∈ boundedIntComb X C) :
    y₁ - y₂ ∈ boundedIntComb X (2 * C) := by
  rcases hy₁ with ⟨f₁, hf₁, rfl⟩
  rcases hy₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨fun x ↦ f₁ x - f₂ x, fun x hx ↦ ?_, ?_⟩
  · have h1 := hf₁ x hx
    have h2 := hf₂ x hx
    push_cast
    have htri := abs_sub (f₁ x : ℝ) (f₂ x : ℝ)
    linarith
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast; ring

/-- Symmetry of $A(X, C)$ under negation. -/
theorem neg_mem_boundedIntComb {X : Finset ℝ} {C y : ℝ} (hy : y ∈ boundedIntComb X C) :
    -y ∈ boundedIntComb X C := by
  rcases hy with ⟨f, hf, rfl⟩
  refine ⟨fun x ↦ -f x, fun x hx ↦ ?_, ?_⟩
  · simpa only [Int.cast_neg, abs_neg] using hf x hx
  · simp [Finset.sum_neg_distrib]

/-- Zero always belongs to $A(X, C)$ when $C \ge 0$. -/
theorem zero_mem_boundedIntComb (X : Finset ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (0 : ℝ) ∈ boundedIntComb X C :=
  ⟨fun _ ↦ 0, fun _ _ ↦ by simpa using hC, by simp⟩

/-- Scaling $X$ by a real constant $\lambda$ scales $A(X, C)$ by $\lambda$ (for $\lambda \neq 0$,
bijectively). -/
theorem smul_mem_boundedIntComb {X : Finset ℝ} {C lam y : ℝ} (hlam : lam ≠ 0)
    (hy : y ∈ boundedIntComb X C) :
    lam * y ∈ boundedIntComb (X.image (fun x ↦ lam * x)) C := by
  classical
  rcases hy with ⟨f, hf, rfl⟩
  refine ⟨fun z ↦ f (z / lam), fun z hz ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    simpa [mul_div_cancel_left₀ _ hlam] using hf x hx
  · rw [Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hlam hab), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [mul_div_cancel_left₀ _ hlam]
    ring

/-- The set $A(X, C)$ is finite for every finite set $X$ and real bound $C$. -/
theorem finite_boundedIntComb (X : Finset ℝ) (C : ℝ) : (boundedIntComb X C).Finite := by
  classical
  let B : ℤ := ⌈|C|⌉
  have hsub :
      boundedIntComb X C ⊆
        (fun f : X → Finset.Icc (-B) B ↦ ∑ x : X, ((f x : ℤ) : ℝ) * (x : ℝ)) ''
          Set.univ := by
    intro y hy
    rcases hy with ⟨f, hf, rfl⟩
    have hmem : ∀ x : X, f x ∈ Finset.Icc (-B) B := by
      intro x
      rw [Finset.mem_Icc]
      have h1 : |(f x : ℝ)| ≤ |C| := le_trans (hf x x.2) (le_abs_self C)
      have h2 : |(f x : ℝ)| ≤ (B : ℝ) := le_trans h1 (Int.le_ceil |C|)
      rw [abs_le] at h2
      exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    refine ⟨fun x ↦ ⟨f x, hmem x⟩, Set.mem_univ _, ?_⟩
    exact Finset.sum_attach X (fun x ↦ (f x : ℝ) * x)
  exact (Set.finite_univ.image _).subset hsub

/-- The dyadic degree $\lfloor \log_2 |y| \rfloor \in \mathbb{Z}$ of a real number $y$.
Meaningful for $y \neq 0$, where $|y| \in [2^{\mathrm{dyadicDegree}\, y},
2^{\mathrm{dyadicDegree}\, y + 1})$. -/
noncomputable def dyadicDegree (y : ℝ) : ℤ :=
  ⌊Real.logb 2 |y|⌋

/-- Characterization of `dyadicDegree` for nonzero real numbers. -/
theorem two_zpow_dyadicDegree_le_abs {y : ℝ} (hy : y ≠ 0) :
    (2 : ℝ) ^ (dyadicDegree y) ≤ |y| := by
  have hpos : 0 < |y| := abs_pos.mpr hy
  have hlog : (dyadicDegree y : ℝ) ≤ Real.logb 2 |y| := Int.floor_le _
  calc
    (2 : ℝ) ^ (dyadicDegree y) = (2 : ℝ) ^ (dyadicDegree y : ℝ) := (Real.rpow_intCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 |y|) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = |y| := Real.rpow_logb (by norm_num) (by norm_num) hpos

/-- Strict upper bound for `dyadicDegree` of nonzero real numbers. -/
theorem abs_lt_two_zpow_dyadicDegree_add_one {y : ℝ} (hy : y ≠ 0) :
    |y| < (2 : ℝ) ^ (dyadicDegree y + 1) := by
  have hpos : 0 < |y| := abs_pos.mpr hy
  have hlog : Real.logb 2 |y| < (dyadicDegree y : ℝ) + 1 := Int.lt_floor_add_one _
  calc
    |y| = (2 : ℝ) ^ (Real.logb 2 |y|) := (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    _ < (2 : ℝ) ^ ((dyadicDegree y : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
    _ = (2 : ℝ) ^ (dyadicDegree y + 1) := by
      rw [← Real.rpow_intCast 2 (dyadicDegree y + 1), Int.cast_add, Int.cast_one]

/-- Uniqueness of the dyadic degree: $2^k \le |y| < 2^{k+1}$ implies `dyadicDegree y = k`. -/
theorem dyadicDegree_eq_of_mem {y : ℝ} {k : ℤ}
    (hlo : (2 : ℝ) ^ k ≤ |y|) (hhi : |y| < (2 : ℝ) ^ (k + 1)) :
    dyadicDegree y = k := by
  have hpos : 0 < |y| := lt_of_lt_of_le (zpow_pos (by norm_num) k) hlo
  rw [dyadicDegree, Int.floor_eq_iff]
  refine ⟨by rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_intCast]; exact hlo, ?_⟩
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
  simpa only [← Real.rpow_intCast, Int.cast_add, Int.cast_one] using hhi

/-- Scaling a nonzero real by $2^m$ shifts its dyadic degree by $m$. -/
theorem dyadicDegree_two_zpow_mul {y : ℝ} (hy : y ≠ 0) (m : ℤ) :
    dyadicDegree ((2 : ℝ) ^ m * y) = dyadicDegree y + m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hlo : (2 : ℝ) ^ (dyadicDegree y + m) ≤ |(2 : ℝ) ^ m * y| := by
    rw [abs_mul, abs_of_pos h2pos, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (two_zpow_dyadicDegree_le_abs hy) (le_of_lt h2pos)
  have hhi : |(2 : ℝ) ^ m * y| < (2 : ℝ) ^ (dyadicDegree y + m + 1) := by
    rw [abs_mul, abs_of_pos h2pos,
      show dyadicDegree y + m + 1 = m + (dyadicDegree y + 1) by ring, zpow_add₀ (by norm_num)]
    exact mul_lt_mul_of_pos_left (abs_lt_two_zpow_dyadicDegree_add_one hy) h2pos
  exact dyadicDegree_eq_of_mem hlo hhi

/-- The dyadic degree of $2^k$ is $k$. -/
@[simp] theorem dyadicDegree_two_zpow (k : ℤ) : dyadicDegree ((2 : ℝ) ^ k) = k := by
  have h := abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)
  refine dyadicDegree_eq_of_mem (by rw [h]) ?_
  rw [h]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

/-- Signed dyadic interval partition of $\mathbb{R}$: positive $[2^i, 2^{i+1})$, negative
$[-2^{i+1}, -2^i)$, and the zero interval $\{0\}$. -/
inductive DyadicInterval : Type
  | zero
  | pos (i : ℤ)
  | neg (i : ℤ)
  deriving DecidableEq

/-- The dyadic interval containing a real number $y \in \mathbb{R}$. -/
noncomputable def dyadicInterval (y : ℝ) : DyadicInterval :=
  if y = 0 then .zero
  else if 0 < y then .pos (dyadicDegree y)
  else .neg (dyadicDegree y)

/-- The dyadic interval of $0$ is `.zero`. -/
@[simp] theorem dyadicInterval_zero : dyadicInterval 0 = .zero := by simp [dyadicInterval]

/-- The set $\mathrm{Dyad}(Y)$ of dyadic intervals intersecting $Y \subseteq \mathbb{R}$. -/
noncomputable def dyadicIntervalsOf (Y : Set ℝ) : Set DyadicInterval :=
  dyadicInterval '' Y

/-- The empty set intersects no dyadic intervals. -/
@[simp] theorem dyadicIntervalsOf_empty : dyadicIntervalsOf ∅ = ∅ := Set.image_empty _

/-- The set of dyadic degrees of positive reals in $Y \subseteq \mathbb{R}$. -/
noncomputable def dyadicDegreeSet (Y : Set ℝ) : Set ℤ :=
  dyadicDegree '' (Y ∩ Set.Ioi 0)

/-- The empty set has empty dyadic degree set. -/
@[simp] theorem dyadicDegreeSet_empty : dyadicDegreeSet ∅ = ∅ := by simp [dyadicDegreeSet]

/-- Monotonicity of `dyadicDegreeSet`. -/
@[gcongr] theorem dyadicDegreeSet_mono {Y₁ Y₂ : Set ℝ} (h : Y₁ ⊆ Y₂) :
    dyadicDegreeSet Y₁ ⊆ dyadicDegreeSet Y₂ :=
  Set.image_mono (Set.inter_subset_inter_left _ h)

/-- Membership characterization for `dyadicDegreeSet`. -/
theorem mem_dyadicDegreeSet_iff {Y : Set ℝ} {d : ℤ} :
    d ∈ dyadicDegreeSet Y ↔ ∃ y ∈ Y, 0 < y ∧ dyadicDegree y = d := by
  simp [dyadicDegreeSet, Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi, and_assoc]

/-- `dyadicDegreeSet Y` is finite whenever `Y` is finite. -/
theorem finite_dyadicDegreeSet {Y : Set ℝ} (hY : Y.Finite) : (dyadicDegreeSet Y).Finite :=
  (hY.subset Set.inter_subset_left).image dyadicDegree

/-- Function field analogue: over any field $F$, nonzero polynomial linear
combinations $\sum_{p \in X} f(p) p$ with $\deg(f(p)) \le m$ attain at most
$(m + 1) |X|$ distinct degrees. -/
theorem card_degree_boundedPolyComb_le {F : Type*} [Field F] (m : ℕ)
    (X : Finset (Polynomial F)) :
    let S : Set (Polynomial F) :=
      {q | q ≠ 0 ∧ ∃ f : Polynomial F → Polynomial F,
        (∀ p ∈ X, (f p).natDegree ≤ m) ∧ q = ∑ p ∈ X, f p * p}
    (Polynomial.natDegree '' S).ncard ≤ (m + 1) * X.card := by
  classical
  intro S
  -- Span of {T^j * p | j ≤ m, p ∈ X}
  let gens : Finset (Polynomial F) :=
    (Finset.range (m + 1) ×ˢ X).image (fun jp ↦ Polynomial.monomial jp.1 (1 : F) * jp.2)
  let V : Submodule F (Polynomial F) := Submodule.span F (gens : Set (Polynomial F))
  have hS_sub : S ⊆ (V : Set (Polynomial F)) := by
    intro q hq
    rcases hq with ⟨_, f, hf, rfl⟩
    refine V.sum_mem fun p hp ↦ ?_
    rw [Polynomial.as_sum_range_C_mul_X_pow (f p)]
    rw [Finset.sum_mul]
    refine V.sum_mem fun j hj ↦ ?_
    have hjm : j < m + 1 :=
      Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (hf p hp))
    have hcoeff :
        Polynomial.C ((f p).coeff j) * Polynomial.X ^ j * p =
          (f p).coeff j • (Polynomial.monomial j (1 : F) * p) := by
      rw [Polynomial.monomial_one_right_eq_X_pow, Polynomial.smul_eq_C_mul, mul_assoc]
    rw [hcoeff]
    refine V.smul_mem _ (Submodule.subset_span ?_)
    exact Finset.mem_image.mpr ⟨(j, p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjm, hp⟩, rfl⟩
  have hdim : Module.finrank F V ≤ (m + 1) * X.card := by
    calc
      Module.finrank F V ≤ (gens : Set (Polynomial F)).toFinset.card :=
        finrank_span_le_card (gens : Set (Polynomial F))
      _ = gens.card := by simp
      _ ≤ (Finset.range (m + 1) ×ˢ X).card := Finset.card_image_le
      _ = (m + 1) * X.card := by rw [Finset.card_product, Finset.card_range]
  -- Pick one nonzero polynomial in S for each attained degree
  by_contra hlt
  push Not at hlt
  have hinf_or_gt : (m + 1) * X.card < (Polynomial.natDegree '' S).ncard := hlt
  have hcard_le : ∀ T : Finset ℕ, (T : Set ℕ) ⊆ Polynomial.natDegree '' S →
      T.card ≤ (m + 1) * X.card := by
    intro T hT
    have hchoice : ∀ d ∈ T, ∃ q ∈ S, q.natDegree = d := fun d hd ↦ hT hd
    choose g hgS hgd using hchoice
    let gV : T → V := fun d ↦ ⟨g d.1 d.2, hS_sub (hgS d.1 d.2)⟩
    have hlin : LinearIndependent F gV := by
      rw [linearIndependent_iff']
      intro s c hsum d hd
      by_contra hcd
      -- Consider the nonzero element in s with maximum degree
      have hne : (s.filter fun x ↦ c x ≠ 0).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hd, hcd⟩⟩
      obtain ⟨dmax, hdmax_mem, hdmax_ge⟩ :=
        Finset.exists_max_image (s.filter fun x ↦ c x ≠ 0) (fun x : T ↦ x.1) hne
      have hdmax_s : dmax ∈ s := (Finset.mem_filter.mp hdmax_mem).1
      have hcdmax : c dmax ≠ 0 := (Finset.mem_filter.mp hdmax_mem).2
      have hpoly_zero : ∑ x ∈ s, c x • g x.1 x.2 = 0 := by
        have hval := congr_arg Subtype.val hsum
        simpa [gV] using hval
      have hsplit :
          c dmax • g dmax.1 dmax.2 = -(∑ x ∈ s.erase dmax, c x • g x.1 x.2) := by
        have hadd := Finset.add_sum_erase s (fun x ↦ c x • g x.1 x.2) hdmax_s
        rw [hpoly_zero] at hadd
        exact eq_neg_of_add_eq_zero_left hadd
      have hdeg_lhs : (c dmax • g dmax.1 dmax.2).natDegree = dmax.1 := by
        rw [Polynomial.natDegree_smul (g dmax.1 dmax.2) hcdmax, hgd dmax.1 dmax.2]
      have hdeg_rhs : (∑ x ∈ s.erase dmax, c x • g x.1 x.2).natDegree < dmax.1 ∨
          ∑ x ∈ s.erase dmax, c x • g x.1 x.2 = 0 := by
        by_cases hsum0 : ∑ x ∈ s.erase dmax, c x • g x.1 x.2 = 0
        · exact Or.inr hsum0
        · left
          refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨?_, fun x hx ↦ ?_⟩
          · by_cases h0 : dmax.1 = 0
            · exfalso
              apply hsum0
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              by_cases hcx : c x = 0
              · rw [hcx, zero_smul]
              · exfalso
                have hx_lt : x.1 ≤ dmax.1 := hdmax_ge x (Finset.mem_filter.mpr
                  ⟨(Finset.mem_erase.mp hx).2, hcx⟩)
                have hxeq : x = dmax := Subtype.ext (by omega)
                exact (Finset.mem_erase.mp hx).1 hxeq
            · omega
          · dsimp only [Function.comp_apply]
            by_cases hcx : c x = 0
            · rw [hcx, zero_smul, Polynomial.natDegree_zero]
              by_cases h0 : dmax.1 = 0
              · exfalso
                apply hsum0
                refine Finset.sum_eq_zero fun y hy ↦ ?_
                by_cases hcy : c y = 0
                · rw [hcy, zero_smul]
                · exfalso
                  have hy_lt : y.1 ≤ dmax.1 := hdmax_ge y (Finset.mem_filter.mpr
                    ⟨(Finset.mem_erase.mp hy).2, hcy⟩)
                  exact (Finset.mem_erase.mp hy).1 (Subtype.ext (by omega))
              · omega
            · rw [Polynomial.natDegree_smul (g x.1 x.2) hcx, hgd x.1 x.2]
              have hx_le : x.1 ≤ dmax.1 := hdmax_ge x (Finset.mem_filter.mpr
                ⟨(Finset.mem_erase.mp hx).2, hcx⟩)
              have hx_ne : x.1 ≠ dmax.1 := fun heq ↦
                (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
              omega
      rcases hdeg_rhs with hlt_deg | hzero_sum
      · rw [hsplit, Polynomial.natDegree_neg] at hdeg_lhs
        omega
      · rw [hzero_sum, neg_zero] at hsplit
        have hg_ne : g dmax.1 dmax.2 ≠ 0 := (hgS dmax.1 dmax.2).1
        exact hg_ne ((smul_eq_zero.mp hsplit).resolve_left hcdmax)
    have hcard_finrank := hlin.fintype_card_le_finrank
    rw [Fintype.card_coe] at hcard_finrank
    exact le_trans hcard_finrank hdim
  have hfin : (Polynomial.natDegree '' S).Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m + 1) * X.card + 1)
    have := hcard_le T hTsub
    omega
  rw [← hfin.coe_toFinset] at hinf_or_gt
  rw [Set.ncard_coe_finset] at hinf_or_gt
  have := hcard_le hfin.toFinset (by rw [hfin.coe_toFinset])
  omega

/-- A tuple $y : \mathrm{Fin}\, N \to \mathbb{R}$ is $C_1$-linearly independent if no nonzero
integer vector $x \in \mathbb{Z}^N$ with $\|x\|_\infty \le C_1$ satisfies
$\sum_i x_i y_i = 0$. -/
def IsBoundedLinearIndependent {N : ℕ} (C₁ : ℝ) (y : Fin N → ℝ) : Prop :=
  ∀ x : Fin N → ℤ, x ≠ 0 → (∀ i, |(x i : ℝ)| ≤ C₁) → ∑ i, (x i : ℝ) * y i ≠ 0

/-- Degree-gap criterion for $C_1$-linear independence: for any $C_1 > 0$, there
exists a positive integer $D$ such that any tuple of nonzero reals with
$\mathrm{deg}(y_{i+1}) > D + \mathrm{deg}(y_i)$ is $C_1$-linearly independent. -/
theorem exists_degreeGap_boundedLinearIndependent {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ D : ℕ, 0 < D ∧ ∀ (N : ℕ) (y : Fin N → ℝ),
      (∀ i, y i ≠ 0) →
      (∀ (i : ℕ) (hi : i + 1 < N),
        dyadicDegree (y ⟨i, by omega⟩) + (D : ℤ) < dyadicDegree (y ⟨i + 1, hi⟩)) →
      IsBoundedLinearIndependent C₁ y := by
  -- Choose D large enough so 2^D > 2 * C₁ + 1
  obtain ⟨D, hD_gt⟩ := exists_nat_gt (Real.logb 2 (2 * C₁ + 2))
  refine ⟨D + 1, Nat.succ_pos D, fun N y hy_ne hgap x hx_ne hx_bound hsum ↦ ?_⟩
  have h2D : 2 * C₁ + 2 < (2 : ℝ) ^ (D + 1) := by
    have hpos : 0 < 2 * C₁ + 2 := by linarith
    have hlt : Real.logb 2 (2 * C₁ + 2) < ((D + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc
      2 * C₁ + 2 = (2 : ℝ) ^ (Real.logb 2 (2 * C₁ + 2)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ < (2 : ℝ) ^ ((D + 1 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = (2 : ℝ) ^ (D + 1) := Real.rpow_natCast 2 (D + 1)
  -- Stepwise ratio bound: |y_{i+1}| > 2^{D+1} |y_i|
  have hratio : ∀ (i : ℕ) (hi : i + 1 < N),
      (2 : ℝ) ^ (D + 1) * |y ⟨i, by omega⟩| < |y ⟨i + 1, hi⟩| := by
    intro i hi
    have hg := hgap i hi
    have h1 := abs_lt_two_zpow_dyadicDegree_add_one (hy_ne ⟨i, by omega⟩)
    have h2 := two_zpow_dyadicDegree_le_abs (hy_ne ⟨i + 1, hi⟩)
    have hexp :
        dyadicDegree (y ⟨i, by omega⟩) + 1 + ((D + 1 : ℕ) : ℤ) ≤
          dyadicDegree (y ⟨i + 1, hi⟩) := by omega
    have hpow :
        (2 : ℝ) ^ (D + 1) * (2 : ℝ) ^ (dyadicDegree (y ⟨i, by omega⟩) + 1) ≤
          (2 : ℝ) ^ (dyadicDegree (y ⟨i + 1, hi⟩)) := by
      have h3 : (2 : ℝ) ^ (D + 1) = (2 : ℝ) ^ ((D + 1 : ℕ) : ℤ) := (zpow_natCast 2 (D + 1)).symm
      rw [h3, mul_comm, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) hexp
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (D + 1) := by positivity
    calc
      (2 : ℝ) ^ (D + 1) * |y ⟨i, by omega⟩|
          < (2 : ℝ) ^ (D + 1) * (2 : ℝ) ^ (dyadicDegree (y ⟨i, by omega⟩) + 1) :=
            mul_lt_mul_of_pos_left h1 hpos_pow
      _ ≤ (2 : ℝ) ^ (dyadicDegree (y ⟨i + 1, hi⟩)) := hpow
      _ ≤ |y ⟨i + 1, hi⟩| := h2
  -- Find the largest index J with x J ≠ 0
  have hsupp : (Finset.univ.filter fun i : Fin N ↦ x i ≠ 0).Nonempty := by
    by_contra hemp
    apply hx_ne
    funext i
    by_contra hxi
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun i : Fin N ↦ x i ≠ 0) (fun i ↦ i.1) hsupp
  have hxJ : x J ≠ 0 := (Finset.mem_filter.mp hJ_mem).2
  have hxJ_abs : (1 : ℝ) ≤ |(x J : ℝ)| := by
    have : (1 : ℤ) ≤ |x J| := Int.one_le_abs hxJ
    exact_mod_cast this
  -- Express (x J) * y J = - ∑_{i < J} x_i * y_i
  have hisol : (x J : ℝ) * y J = -(∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1),
      (x i : ℝ) * y i) := by
    have hsplit :
        ∑ i : Fin N, (x i : ℝ) * y i =
          (x J : ℝ) * y J +
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1), (x i : ℝ) * y i := by
      have hzero_gt :
          ∀ i : Fin N, i ≠ J → ¬(i.1 < J.1) → (x i : ℝ) * y i = 0 := by
        intro i hi hnotlt
        have hxi0 : x i = 0 := by
          by_contra hxi
          have hle := hJ_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
          have heq : i = J := Fin.ext (by omega)
          exact hi heq
        simp [hxi0]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J)]
      congr 1
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ by have := (Finset.mem_filter.mp hi).2; subst heq; omega,
         Finset.mem_univ i⟩) fun i hi hnotin ↦ ?_
      have hiJ : i ≠ J := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬(i.1 < J.1) :=
        fun hlt ↦ hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      exact hzero_gt i hiJ hnotlt
    linarith
  -- Geometric bound on ∑_{i < J} |y i|
  have hgeom : ∀ (k : ℕ) (hk : k < N),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), |y i| ≤
        (if hk0 : k = 0 then (0 : ℝ) else 2 * |y ⟨k - 1, by omega⟩|) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [dite_eq_right (Nat.succ_ne_zero k)]
      have hsplit :
          Finset.univ.filter (fun i : Fin N ↦ i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin N ↦ i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih (by omega)
      by_cases hk0 : k = 0
      · subst hk0
        rw [dite_eq_left rfl] at hih
        have h0 : |y ⟨0, by omega⟩| ≥ 0 := abs_nonneg _
        have heq_idx : (⟨0 + 1 - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext rfl
        rw [heq_idx]
        linarith
      · rw [dite_eq_right hk0] at hih
        have hstep := hratio (k - 1) (by omega)
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (D + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le D))
          simpa using this
        have hstep2 : 2 * |y ⟨k - 1, by omega⟩| ≤ |y ⟨k, by omega⟩| := by
          have hpos : 0 ≤ |y ⟨k - 1, by omega⟩| := abs_nonneg _
          have : 2 * |y ⟨k - 1, by omega⟩| ≤ (2 : ℝ) ^ (D + 1) * |y ⟨k - 1, by omega⟩| :=
            mul_le_mul_of_nonneg_right h2le hpos
          have heq : (⟨k - 1 + 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hstep
          linarith
        have heq_idx : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ := Fin.ext rfl
        rw [heq_idx]
        linarith
  have hJ_pos : J.1 ≠ 0 := by
    intro h0
    have hemp : Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1) = ∅ := by
      ext i; simp [h0]
    rw [hemp, Finset.sum_empty, neg_zero] at hisol
    rcases mul_eq_zero.mp hisol with h1 | h2
    · exact hxJ (by exact_mod_cast h1)
    · exact hy_ne J h2
  have hsum_abs :
      |y J| ≤ C₁ * (2 * |y ⟨J.1 - 1, by omega⟩|) := by
    calc
      |y J| ≤ |(x J : ℝ)| * |y J| := le_mul_of_one_le_left (abs_nonneg _) hxJ_abs
      _ = |(x J : ℝ) * y J| := (abs_mul _ _).symm
      _ = |∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1), (x i : ℝ) * y i| := by
            rw [hisol, abs_neg]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1), |(x i : ℝ) * y i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1), C₁ * |y i| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hx_bound i) (abs_nonneg _)
      _ = C₁ * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < J.1), |y i| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * (2 * |y ⟨J.1 - 1, by omega⟩|) := by
            have := hgeom J.1 J.isLt
            rw [dite_eq_right hJ_pos] at this
            exact mul_le_mul_of_nonneg_left this (le_of_lt hC₁)
  have hbig := hratio (J.1 - 1) (by omega)
  have hJeq : (⟨J.1 - 1 + 1, by omega⟩ : Fin N) = J := Fin.ext (by dsimp; omega)
  rw [hJeq] at hbig
  have hy_prev_pos : 0 < |y ⟨J.1 - 1, by omega⟩| := abs_pos.mpr (hy_ne _)
  have hcontra : (2 * C₁ + 2) * |y ⟨J.1 - 1, by omega⟩| < 2 * C₁ * |y ⟨J.1 - 1, by omega⟩| := by
    calc
      (2 * C₁ + 2) * |y ⟨J.1 - 1, by omega⟩| < (2 : ℝ) ^ (D + 1) * |y ⟨J.1 - 1, by omega⟩| :=
        mul_lt_mul_of_pos_right h2D hy_prev_pos
      _ < |y J| := hbig
      _ ≤ 2 * C₁ * |y ⟨J.1 - 1, by omega⟩| := by linarith
  linarith

/-- Siegel left-kernel bound for logarithmic row-to-column ratio: there exists an absolute
constant $C_0 > 0$ such that for every integer $n \ge 9$, every $C \ge 1$, every integer $N$
with $n \ln n - 1 \le N \le n \ln n$, and every $N \times n$ integer matrix $A$ with
$\|A\|_\infty \le C$, there exists a nonzero integer vector $x \in \mathbb{Z}^N$ in the left
kernel of $A$ ($A^\top x = 0$) with $\|x\|_\infty \le C_0 C$. -/
theorem exists_leftKernel_bound_of_log_rows :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n N : ℕ) (C : ℝ),
      9 ≤ n → 1 ≤ C →
      (n : ℝ) * Real.log (n : ℝ) - 1 ≤ (N : ℝ) →
      (N : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
      ∀ (A : Matrix (Fin N) (Fin n) ℤ), (∀ i j, |(A i j : ℝ)| ≤ C) →
      ∃ x : Fin N → ℤ, x ≠ 0 ∧ Aᵀ.mulVec x = 0 ∧ ∀ i, |(x i : ℝ)| ≤ C₀ * C := by
  -- Use C₀ = 200; for n ≥ 9, N ≥ 2n, so n/(N-n) ≤ 1 and (N)^(n/(N-n)) ≤ C₀.
  refine ⟨200, by norm_num, fun n N C hn hC hN_lo hN_hi A hA ↦ ?_⟩
  have hlog9 : (2 : ℝ) + 1 / (9 : ℝ) ≤ Real.log (9 : ℝ) := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hexp : Real.exp (19 / 9 : ℝ) ≤ 9 := by
      -- exp(19/9) = exp(2.111...) < 8.26 < 9; prove via exp(1) < 2.72
      have he1 : Real.exp 1 ≤ 2.72 := by
        have := Real.exp_one_lt_d9
        linarith
      have h212 : (19 : ℝ) / 9 < (2.12 : ℝ) := by norm_num
      -- Bound exp(19/9) = exp(19/18)^2 via exp(1) ≤ 2.72 and exp(1/18) ≤ 18/17.
      have he18 : Real.exp (1 / 18 : ℝ) ≤ 18 / 17 := by
        have h := Real.add_one_le_exp (-(1 / 18 : ℝ))
        have hpos : 0 < Real.exp (-(1 / 18 : ℝ)) := Real.exp_pos _
        have hmul : Real.exp (1 / 18 : ℝ) * Real.exp (-(1 / 18 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have hge : (17 / 18 : ℝ) ≤ Real.exp (-(1 / 18 : ℝ)) := by linarith
        nlinarith [Real.exp_pos (1 / 18 : ℝ)]
      have hhalf : Real.exp (19 / 18 : ℝ) ≤ 2.72 * (18 / 17) := by
        have : (19 / 18 : ℝ) = 1 + 1 / 18 := by norm_num
        rw [this, Real.exp_add]
        exact mul_le_mul he1 he18 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hsq : Real.exp (19 / 9 : ℝ) = Real.exp (19 / 18 : ℝ) * Real.exp (19 / 18 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (19 / 18 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at this
    linarith
  have hlogn : (2 : ℝ) + 1 / (n : ℝ) ≤ Real.log (n : ℝ) := by
    have hn_ge : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : Real.log (9 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge
    have h2 : 1 / (n : ℝ) ≤ 1 / (9 : ℝ) := one_div_le_one_div_of_le (by norm_num) hn_ge
    linarith
  have h2n_le_N : (2 * n : ℝ) ≤ (N : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul := mul_le_mul_of_nonneg_left hlogn (le_of_lt hn_pos)
    rw [mul_add, mul_one_div_cancel (ne_of_gt hn_pos)] at hmul
    linarith
  have hn_pos_nat : 0 < n := by omega
  have hnN_nat : n < N := by
    have : (n : ℝ) < (N : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      linarith
    exact_mod_cast this
  obtain ⟨x, hx_ne, hAx, hx_bound⟩ :=
    siegel_lemma hn_pos_nat hnN_nat Aᵀ hC (fun i j ↦ hA j i)
  refine ⟨x, hx_ne, hAx, fun i ↦ ?_⟩
  refine le_trans (hx_bound i) ?_
  have hNM_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN_nat
    linarith
  have hexp_le_one : (n : ℝ) / ((N : ℝ) - (n : ℝ)) ≤ 1 := by
    rw [div_le_one hNM_pos]
    linarith
  have hexp_pos : 0 < (n : ℝ) / ((N : ℝ) - (n : ℝ)) :=
    div_pos (by exact_mod_cast hn_pos_nat) hNM_pos
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (lt_trans hn_pos_nat hnN_nat)
  have hNC_split :
      ((N : ℝ) * C) ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) =
        (N : ℝ) ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) * C ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) :=
    Real.mul_rpow (by linarith) (by linarith)
  rw [hNC_split]
  have hC_pow : C ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) ≤ C := by
    calc
      C ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) ≤ C ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hC hexp_le_one
      _ = C := Real.rpow_one C
  -- Bound N^(n/(N-n)) ≤ 200 via (n/(N-n)) * log N ≤ 10/3 ≤ log 200,
  -- using N - n ≥ (9/20) * n * log n and log N ≤ (3/2) * log n.
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    linarith [hlogn, (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  have hN_sub : (9 / 20 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ (N : ℝ) - (n : ℝ) := by
    have hn_ge : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1n : 1 / (n : ℝ) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hn_ge
    -- (11/20) * log n ≥ (11/20) * (19/9) = 209/180 > 200/180 = 10/9 ≥ 1 + 1/n
    have hkey : 1 + 1 / (n : ℝ) ≤ (11 / 20 : ℝ) * Real.log (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt hn_pos)
    rw [mul_add, mul_one, mul_one_div_cancel (ne_of_gt hn_pos)] at hmul
    linarith
  have hlog_log_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlogn_pos (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div (ne_of_gt hlogn_pos) (by norm_num)] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : Real.log (N : ℝ) ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.log_le_log hN_pos hN_hi
    rw [Real.log_mul (by exact_mod_cast (ne_of_gt hn_pos_nat)) (ne_of_gt hlogn_pos)] at h1
    linarith
  have hlog_prod : ((n : ℝ) / ((N : ℝ) - (n : ℝ))) * Real.log (N : ℝ) ≤ Real.log 200 := by
    have hfrac : (n : ℝ) / ((N : ℝ) - (n : ℝ)) ≤ (20 / 9 : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hNM_pos hlogn_pos]
      linarith
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge_one
    have h1 : ((n : ℝ) / ((N : ℝ) - (n : ℝ))) * Real.log (N : ℝ) ≤ (10 / 3 : ℝ) := by
      calc
        ((n : ℝ) / ((N : ℝ) - (n : ℝ))) * Real.log (N : ℝ)
            ≤ ((20 / 9 : ℝ) / Real.log (n : ℝ)) * ((3 / 2 : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul hfrac hlogN hlogN_nonneg (by positivity)
        _ = 10 / 3 := by field_simp; ring
    have h2 : Real.exp (10 / 3 : ℝ) ≤ 200 := by
      have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
        have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (1 / 3 : ℝ), Real.exp_pos (-(1 / 3 : ℝ))]
      have hsplit : Real.exp (10 / 3 : ℝ) =
          Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (1 / 3 : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      have hsq : Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 :=
        mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hcu : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 * 2.72 :=
        mul_le_mul hsq he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have := mul_le_mul hcu he3 (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    linarith
  have hN_pow : (N : ℝ) ^ ((n : ℝ) / ((N : ℝ) - (n : ℝ))) ≤ 200 := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    calc
      Real.exp (((n : ℝ) / ((N : ℝ) - (n : ℝ))) * Real.log (N : ℝ))
          ≤ Real.exp (Real.log 200) := Real.exp_le_exp.mpr hlog_prod
      _ = 200 := Real.exp_log (by norm_num)
  exact mul_le_mul hN_pow hC_pow (by positivity) (by norm_num)

/-- A sequence $z : \mathrm{Fin}\, m \to \mathbb{R}$ is $R$-separated if every element is positive
and $z_{i+1} \ge R z_i$ for all $i + 1 < m$. -/
def IsRatioSeparated {m : ℕ} (R : ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i, 0 < z i) ∧ ∀ (i : ℕ) (hi : i + 1 < m), R * z ⟨i, by omega⟩ ≤ z ⟨i + 1, hi⟩

/-- Gap principle: for $k = |X| \ge 1$ and $C \ge 1$, with $R = 2 k C + 1$, every
$R$-separated sequence of positive elements in $A(X, C)$ has length at most $2k - 1$. -/
theorem card_ratioSeparated_le {X : Finset ℝ} {C : ℝ} (hX : 1 ≤ X.card) (hC : 1 ≤ C)
    {m : ℕ} {z : Fin m → ℝ}
    (hsep : IsRatioSeparated (2 * (X.card : ℝ) * C + 1) z)
    (hmem : ∀ i, z i ∈ boundedIntComb X C) :
    m ≤ 2 * X.card - 1 := by
  classical
  by_contra hgt
  have hm_ge : 2 * X.card ≤ m := by omega
  set k : ℕ := X.card with hk_def
  set C' : ℝ := 2 * (k : ℝ) * C with hC'_def
  set R : ℝ := C' + 1 with hR_def
  have hk_pos : 0 < k := hX
  have hk_lt_2k : k < 2 * k := by omega
  -- Extract coefficient vectors for the first 2k elements
  have hex : ∀ i : Fin (2 * k), ∃ f : ℝ → ℤ,
      (∀ x ∈ X, |(f x : ℝ)| ≤ C) ∧ z ⟨i.1, lt_of_lt_of_le i.isLt hm_ge⟩ =
        ∑ x ∈ X, (f x : ℝ) * x :=
    fun i ↦ hmem ⟨i.1, lt_of_lt_of_le i.isLt hm_ge⟩
  choose coeff hcoeff_bound hcoeff_eq using hex
  let e : Fin k ≃ X := (Fintype.equivFinOfCardEq (by simp [hk_def])).symm
  let B : Matrix (Fin k) (Fin (2 * k)) ℤ := fun j i ↦ coeff i (e j).1
  have hB : ∀ j i, |(B j i : ℝ)| ≤ C := fun j i ↦ hcoeff_bound i (e j).1 (e j).2
  obtain ⟨c, hc_ne, hBc, hc_bound⟩ := siegel_lemma hk_pos hk_lt_2k B hC hB
  -- Bound on c: ‖c‖_∞ ≤ (2kC)^(k/(2k-k)) = 2kC = C'
  have hc_le : ∀ i, |(c i : ℝ)| ≤ C' := by
    intro i
    have h1 := hc_bound i
    have hexp : ((k : ℝ) / (((2 * k : ℕ) : ℝ) - (k : ℝ))) = 1 := by
      push_cast; field_simp; ring
    rw [hexp, Real.rpow_one] at h1
    simpa [C'] using h1
  -- Linear relation ∑ c_i z_i = 0
  have hlin : ∑ i : Fin (2 * k), (c i : ℝ) * z ⟨i.1, lt_of_lt_of_le i.isLt hm_ge⟩ = 0 := by
    calc
      ∑ i : Fin (2 * k), (c i : ℝ) * z ⟨i.1, lt_of_lt_of_le i.isLt hm_ge⟩
          = ∑ i : Fin (2 * k), (c i : ℝ) * ∑ x ∈ X, (coeff i x : ℝ) * x := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcoeff_eq i]
      _ = ∑ i : Fin (2 * k), (c i : ℝ) * ∑ j : Fin k, (B j i : ℝ) * (e j : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              rw [← Finset.sum_attach X]
              exact (Fintype.sum_equiv e (fun j ↦ (B j i : ℝ) * (e j : ℝ))
                (fun x ↦ (coeff i x.1 : ℝ) * x.1) (fun _ ↦ rfl)).symm
      _ = ∑ j : Fin k, (e j : ℝ) * ∑ i : Fin (2 * k), (B j i : ℝ) * (c i : ℝ) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hj : (B.mulVec c) j = 0 := congr_fun hBc j
              simp only [Matrix.mulVec, dotProduct] at hj
              have hjR : (∑ i : Fin (2 * k), (B j i : ℝ) * (c i : ℝ)) = 0 := by
                exact_mod_cast hj
              rw [hjR, mul_zero]
  -- Pick largest index J with c J ≠ 0
  have hsupp : (Finset.univ.filter fun i : Fin (2 * k) ↦ c i ≠ 0).Nonempty := by
    by_contra hemp
    apply hc_ne
    funext i
    by_contra hci
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun i : Fin (2 * k) ↦ c i ≠ 0) (fun i ↦ i.1) hsupp
  have hcJ : c J ≠ 0 := (Finset.mem_filter.mp hJ_mem).2
  have hcJ_ge : (1 : ℝ) ≤ |(c J : ℝ)| := by
    have : (1 : ℤ) ≤ |c J| := Int.one_le_abs hcJ
    exact_mod_cast this
  let z' : Fin (2 * k) → ℝ := fun i ↦ z ⟨i.1, lt_of_lt_of_le i.isLt hm_ge⟩
  have hz'_pos : ∀ i, 0 < z' i := fun i ↦ hsep.1 _
  have hz'_sep : ∀ (i : ℕ) (hi : i + 1 < 2 * k), R * z' ⟨i, by omega⟩ ≤ z' ⟨i + 1, hi⟩ :=
    fun i hi ↦ hsep.2 i (lt_of_lt_of_le hi hm_ge)
  have hisol : (c J : ℝ) * z' J =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), (c i : ℝ) * z' i) := by
    have hsplit :
        ∑ i : Fin (2 * k), (c i : ℝ) * z' i =
          (c J : ℝ) * z' J +
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), (c i : ℝ) * z' i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J)]
      congr 1
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ by have := (Finset.mem_filter.mp hi).2; subst heq; omega,
         Finset.mem_univ i⟩) fun i hi hnotin ↦ ?_
      have hiJ : i ≠ J := (Finset.mem_erase.mp hi).1
      have hnotlt : ¬(i.1 < J.1) :=
        fun hlt ↦ hnotin (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hci0 : c i = 0 := by
        by_contra hci
        have hle := hJ_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
        exact hiJ (Fin.ext (by omega))
      simp [hci0]
    linarith
  have hJ_pos : J.1 ≠ 0 := by
    intro h0
    have hemp : Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1) = ∅ := by
      ext i; simp [h0]
    rw [hemp, Finset.sum_empty, neg_zero] at hisol
    rcases mul_eq_zero.mp hisol with h1 | h2
    · exact hcJ (by exact_mod_cast h1)
    · exact ne_of_gt (hz'_pos J) h2
  have hC'_pos : 0 < C' := by
    dsimp [C']
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hR_gt_one : 1 < R := by linarith
  -- Geometric sum bound: ∑_{i < t} z'_i < z'_{t-1} * (R / (R - 1))
  have hgeom : ∀ (t : ℕ) (ht : t < 2 * k), t ≠ 0 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < t), z' i <
        z' ⟨t - 1, by omega⟩ * (R / (R - 1)) := by
    intro t
    induction t with
    | zero => intro _ h0; exact (h0 rfl).elim
    | succ t ih =>
      intro ht _
      have hsplit :
          Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < t + 1) =
            insert ⟨t, by omega⟩ (Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < t)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Nat.add_sub_cancel, Nat.not_lt_zero, Finset.filter_false,
          Finset.sum_empty, add_zero]
        have h1 : 1 < R / (R - 1) := by
          rw [one_lt_div (by linarith : 0 < R - 1)]
          linarith
        nlinarith [hz'_pos ⟨0, by omega⟩]
      · have hih := ih (by omega) ht0
        have hsep_step : R * z' ⟨t - 1, by omega⟩ ≤ z' ⟨t, by omega⟩ := by
          have := hz'_sep (t - 1) (by omega)
          have heq : (⟨t - 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨t, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at this
        have hsub : z' ⟨t - 1, by omega⟩ ≤ z' ⟨t, by omega⟩ / R := by
          rw [le_div_iff₀ (by linarith : 0 < R)]
          linarith
        have hR_pos : 0 < R - 1 := by linarith
        have hR1 : 1 + (1 / R) * (R / (R - 1)) = R / (R - 1) := by
          field_simp; ring
        have heq_t : (⟨t + 1 - 1, by omega⟩ : Fin (2 * k)) = ⟨t, by omega⟩ := Fin.ext rfl
        rw [heq_t]
        calc
          z' ⟨t, by omega⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < t), z' i
              < z' ⟨t, by omega⟩ + z' ⟨t - 1, by omega⟩ * (R / (R - 1)) := by linarith
          _ ≤ z' ⟨t, by omega⟩ + (z' ⟨t, by omega⟩ / R) * (R / (R - 1)) := by
                gcongr
          _ = z' ⟨t, by omega⟩ * (1 + (1 / R) * (R / (R - 1))) := by ring
          _ = z' ⟨t, by omega⟩ * (R / (R - 1)) := by rw [hR1]
  have hlt :
      |(c J : ℝ)| * z' J < C' * (z' ⟨J.1 - 1, by omega⟩ * (R / (R - 1))) := by
    calc
      |(c J : ℝ)| * z' J = |(c J : ℝ) * z' J| := by
            rw [abs_mul, abs_of_pos (hz'_pos J)]
      _ = |∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), (c i : ℝ) * z' i| := by
            rw [hisol, abs_neg]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), |(c i : ℝ) * z' i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), C' * z' i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (hz'_pos i)]
            exact mul_le_mul_of_nonneg_right (hc_le i) (le_of_lt (hz'_pos i))
      _ = C' * ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < J.1), z' i :=
            (Finset.mul_sum _ _ _).symm
      _ < C' * (z' ⟨J.1 - 1, by omega⟩ * (R / (R - 1))) :=
            mul_lt_mul_of_pos_left (hgeom J.1 J.isLt hJ_pos) hC'_pos
  have hsepJ : R * z' ⟨J.1 - 1, by omega⟩ ≤ z' J := by
    have := hz'_sep (J.1 - 1) (by omega)
    have heq : (⟨J.1 - 1 + 1, by omega⟩ : Fin (2 * k)) = J := Fin.ext (by dsimp; omega)
    rwa [heq] at this
  have hRz' : R * z' ⟨J.1 - 1, by omega⟩ ≤ |(c J : ℝ)| * z' J := by
    calc
      R * z' ⟨J.1 - 1, by omega⟩ ≤ z' J := hsepJ
      _ = 1 * z' J := (one_mul _).symm
      _ ≤ |(c J : ℝ)| * z' J := mul_le_mul_of_nonneg_right hcJ_ge (le_of_lt (hz'_pos J))
  have hcomb : R * z' ⟨J.1 - 1, by omega⟩ < C' * (z' ⟨J.1 - 1, by omega⟩ * (R / (R - 1))) :=
    lt_of_le_of_lt hRz' hlt
  have hsimp : C' * (z' ⟨J.1 - 1, by omega⟩ * (R / (R - 1))) = R * z' ⟨J.1 - 1, by omega⟩ := by
    have hRm1 : R - 1 = C' := by dsimp [R]; ring
    rw [hRm1]
    field_simp [ne_of_gt hC'_pos]
  linarith

/-- Interval dyadic covering bound (Lemma): for $0 < a < b$, the number of integer exponents
$i \in \mathbb{Z}$ such that $[2^i, 2^{i+1})$ intersects $[a, b)$ is at most
$\lfloor \log_2(b/a) \rfloor + 2$. -/
theorem card_dyadic_intersect_Ico_le {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ({i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩ Set.Ico a b).Nonempty}).ncard ≤
      ⌊Real.logb 2 (b / a)⌋₊ + 2 := by
  have hb : 0 < b := lt_trans ha hab
  set lo : ℤ := ⌊Real.logb 2 a⌋
  set hi : ℤ := ⌈Real.logb 2 b⌉
  have hsub :
      {i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩ Set.Ico a b).Nonempty} ⊆
        (Finset.Ico lo hi : Set ℤ) := by
    intro i ⟨x, ⟨hx1, hx2⟩, ⟨hxa, hxb⟩⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    constructor
    · -- lo ≤ i, i.e. ⌊log_2 a⌋ ≤ i, i.e. log_2 a < i + 1
      have hlt : a < (2 : ℝ) ^ (i + 1) := lt_of_le_of_lt hxa hx2
      have hlog : Real.logb 2 a < (i : ℝ) + 1 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) ha]
        simpa only [← Real.rpow_intCast, Int.cast_add, Int.cast_one] using hlt
      have hfloor : (lo : ℝ) < (i : ℝ) + 1 := lt_of_le_of_lt (Int.floor_le _) hlog
      exact_mod_cast (show lo < i + 1 by exact_mod_cast hfloor) |> Int.le_of_lt_add_one
    · -- i < hi, i.e. i < ⌈log_2 b⌉, i.e. 2^i < b
      have hlt : (2 : ℝ) ^ i < b := lt_of_le_of_lt hx1 hxb
      have hlog : (i : ℝ) < Real.logb 2 b := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) hb, Real.rpow_intCast]
        exact hlt
      have hceil : (i : ℝ) < (hi : ℝ) := lt_of_lt_of_le hlog (Int.le_ceil _)
      exact_mod_cast hceil
  have hcard :
      ({i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩ Set.Ico a b).Nonempty}).ncard ≤
        (Finset.Ico lo hi).card := by
    calc
      _ ≤ ((Finset.Ico lo hi : Set ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Ico lo hi).card := Set.ncard_coe_finset _
  refine le_trans hcard ?_
  rw [Int.card_Ico]
  -- Show (hi - lo).toNat ≤ ⌊log_2(b/a)⌋₊ + 2
  have hlog_eq : Real.logb 2 b = Real.logb 2 a + Real.logb 2 (b / a) := by
    rw [Real.logb_div (ne_of_gt hb) (ne_of_gt ha)]
    ring
  have hratio_gt_one : 1 < b / a := (one_lt_div ha).mpr hab
  have hlogr_pos : 0 < Real.logb 2 (b / a) := Real.logb_pos (by norm_num) hratio_gt_one
  have hhi_le : (hi : ℝ) ≤ (lo : ℝ) + (⌊Real.logb 2 (b / a)⌋₊ : ℝ) + 2 := by
    have h1 : Real.logb 2 a < (lo : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : Real.logb 2 (b / a) < (⌊Real.logb 2 (b / a)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsum : Real.logb 2 b < ((lo + (⌊Real.logb 2 (b / a)⌋₊ : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast; linarith
    have hle_int : hi ≤ lo + (⌊Real.logb 2 (b / a)⌋₊ : ℤ) + 2 :=
      Int.ceil_le.mpr (le_of_lt hsum)
    exact_mod_cast hle_int
  have hdiff_le : hi - lo ≤ (⌊Real.logb 2 (b / a)⌋₊ + 2 : ℕ) := by
    have : ((hi - lo : ℤ) : ℝ) ≤ ((⌊Real.logb 2 (b / a)⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

/-- Number of dyadic degrees of positive elements in $A(X, C)$ for $C \ge 1$ and $|X| \ge 1$. -/
theorem card_dyadicDegreeSet_boundedIntComb_le {X : Finset ℝ} {C : ℝ}
    (hX : 1 ≤ X.card) (hC : 1 ≤ C) :
    (dyadicDegreeSet (boundedIntComb X C)).ncard ≤
      (2 * X.card - 1) * (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ + 2) := by
  classical
  set k : ℕ := X.card with hk_def
  set R : ℝ := 2 * (k : ℝ) * C + 1 with hR_def
  have hR_gt_one : 1 < R := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hX
    nlinarith
  have hY_fin : (boundedIntComb X C ∩ Set.Ioi 0).Finite :=
    (finite_boundedIntComb X C).subset Set.inter_subset_left
  by_cases hY_emp : (boundedIntComb X C ∩ Set.Ioi 0) = ∅
  · simp [dyadicDegreeSet, hY_emp]
  · -- Rescale X by 2^m so the minimum positive element is ≥ 1
    let Yfin : Finset ℝ := hY_fin.toFinset
    have hYfin_ne : Yfin.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hY_emp
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have : y ∈ Yfin := hY_fin.mem_toFinset.mpr hy
      rw [h] at this
      exact Finset.notMem_empty y this
    let ymin := Yfin.min' hYfin_ne
    have hymin_pos : 0 < ymin := (hY_fin.mem_toFinset.mp (Finset.min'_mem Yfin hYfin_ne)).2
    -- Greedy R-separated sequence in Y = boundedIntComb X C ∩ (0, ∞)
    -- Construct recursively as a list of strictly increasing elements
    have hcover :
        ∃ (m : ℕ) (s : Fin m → ℝ),
          m ≤ 2 * k - 1 ∧
          (∀ j, s j ∈ boundedIntComb X C ∩ Set.Ioi 0) ∧
          ∀ y ∈ boundedIntComb X C ∩ Set.Ioi 0,
            ∃ j : Fin m, y ∈ Set.Ico (s j) (R * s j) := by
      -- Prove by strong induction on (Yfin.filter (· ≥ b)).card that any tail is covered
      -- Actually, construct greedily via Finset.min' on the remaining uncovered set!
      suffices hrec : ∀ (n : ℕ) (T : Finset ℝ),
          T ⊆ Yfin → T.card ≤ n →
          (∃ (m : ℕ) (s : Fin m → ℝ),
            (∀ j, s j ∈ T) ∧
            IsRatioSeparated R s ∧
            ∀ y ∈ T, ∃ j : Fin m, y ∈ Set.Ico (s j) (R * s j)) by
        obtain ⟨m, s, hs_mem, hs_sep, hs_cov⟩ := hrec Yfin.card Yfin (Finset.Subset.refl _)
          (le_refl _)
        have hm_le : m ≤ 2 * k - 1 :=
          card_ratioSeparated_le hX hC hs_sep fun j ↦ (hY_fin.mem_toFinset.mp (hs_mem j)).1
        exact ⟨m, s, hm_le, fun j ↦ hY_fin.mem_toFinset.mp (hs_mem j),
          fun y hy ↦ hs_cov y (hY_fin.mem_toFinset.mpr hy)⟩
      intro n
      induction n with
      | zero =>
        intro T _ hcard
        have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hT0
        refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ⟨fun j ↦ j.elim0, fun _ h ↦ by omega⟩,
          fun y hy ↦ (Finset.notMem_empty y hy).elim⟩
      | succ n ih =>
        intro T hTsub hcard
        by_cases hTne : T.Nonempty
        · let s₀ := T.min' hTne
          have hs₀_mem : s₀ ∈ T := Finset.min'_mem T hTne
          have hs₀_pos : 0 < s₀ := (hY_fin.mem_toFinset.mp (hTsub hs₀_mem)).2
          let T' := T.filter fun y ↦ R * s₀ ≤ y
          have hT'sub : T' ⊆ T := Finset.filter_subset _ _
          have hs₀_not : s₀ ∉ T' := by
            simp only [T', Finset.mem_filter, not_and, not_le]
            intro _; nlinarith
          have hT'card : T'.card ≤ n := by
            have hlt : T'.card < T.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hT'sub, fun heq ↦ hs₀_not (heq ▸ hs₀_mem)⟩)
            omega
          obtain ⟨m', s', hs'_mem, hs'_sep, hs'_cov⟩ := ih T' (Finset.Subset.trans hT'sub hTsub)
            hT'card
          let s : Fin (m' + 1) → ℝ := Fin.cons s₀ s'
          refine ⟨m' + 1, s, fun j ↦ ?_, ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩, fun y hy ↦ ?_⟩
          · refine Fin.cases hs₀_mem (fun j' ↦ hT'sub (hs'_mem j')) j
          · refine Fin.cases hs₀_pos (fun j' ↦ hs'_sep.1 j') j
          · cases i with
            | zero =>
              have h0lt : 0 < m' := by omega
              have hmem0 : s' ⟨0, h0lt⟩ ∈ T' := hs'_mem ⟨0, h0lt⟩
              exact (Finset.mem_filter.mp hmem0).2
            | succ i' =>
              exact hs'_sep.2 i' (by omega)
          · by_cases hlt : y < R * s₀
            · exact ⟨0, T.min'_le y hy, hlt⟩
            · push Not at hlt
              obtain ⟨j', hj'⟩ := hs'_cov y (Finset.mem_filter.mpr ⟨hy, hlt⟩)
              exact ⟨j'.succ, hj'⟩
        · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
          subst hT0
          refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ⟨fun j ↦ j.elim0, fun _ h ↦ by omega⟩,
            fun y hy ↦ (Finset.notMem_empty y hy).elim⟩
    obtain ⟨m, s, hm_le, hs_mem, hs_cov⟩ := hcover
    -- Every dyadic degree of y ∈ Y lies in the union over j of dyadic degrees intersecting [s_j, R
    -- s_j)
    have hdeg_sub :
        dyadicDegreeSet (boundedIntComb X C) ⊆
          ⋃ j : Fin m,
            {i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩
              Set.Ico (s j) (R * s j)).Nonempty} := by
      intro d hd
      rcases hd with ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hs_cov y hy
      refine Set.mem_iUnion.mpr ⟨j, y, ⟨?_, ?_⟩, hj⟩
      · exact two_zpow_dyadicDegree_le_abs (ne_of_gt hy.2) |> fun h ↦ by
          rwa [abs_of_pos hy.2] at h
      · exact abs_lt_two_zpow_dyadicDegree_add_one (ne_of_gt hy.2) |> fun h ↦ by
          rwa [abs_of_pos hy.2] at h
    have hfin_each : ∀ j : Fin m,
        ({i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩
          Set.Ico (s j) (R * s j)).Nonempty}).Finite := by
      intro j
      have hsj : 0 < s j := (hs_mem j).2
      have hlt : s j < R * s j := by nlinarith
      -- Reuse finite subset from card_dyadic_intersect_Ico_le proof
      refine (Finset.finite_toSet
        (Finset.Ico ⌊Real.logb 2 (s j)⌋ ⌈Real.logb 2 (R * s j)⌉)).subset ?_
      intro i ⟨x, ⟨hx1, hx2⟩, ⟨hxa, hxb⟩⟩
      rw [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · have hlog : Real.logb 2 (s j) < (i : ℝ) + 1 := by
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) hsj]
          simpa only [← Real.rpow_intCast, Int.cast_add, Int.cast_one] using lt_of_le_of_lt hxa hx2
        have hfloor : (⌊Real.logb 2 (s j)⌋ : ℝ) < (i : ℝ) + 1 :=
          lt_of_le_of_lt (Int.floor_le _) hlog
        exact Int.le_of_lt_add_one (by exact_mod_cast hfloor)
      · have hlog : (i : ℝ) < Real.logb 2 (R * s j) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_intCast]
          exact lt_of_le_of_lt hx1 hxb
        exact_mod_cast lt_of_lt_of_le hlog (Int.le_ceil _)
    calc
      (dyadicDegreeSet (boundedIntComb X C)).ncard
          ≤ (⋃ j : Fin m,
              {i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩
                Set.Ico (s j) (R * s j)).Nonempty}).ncard :=
            Set.ncard_le_ncard hdeg_sub (Set.finite_iUnion hfin_each)
      _ ≤ ∑ j : Fin m,
            ({i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩
              Set.Ico (s j) (R * s j)).Nonempty}).ncard := by
            have hbi : ∀ (F : Finset (Fin m)) (g : Fin m → Set ℤ),
                (∀ j, (g j).Finite) →
                (⋃ j ∈ F, g j).ncard ≤ ∑ j ∈ F, (g j).ncard := by
              intro F g hg
              induction F using Finset.induction_on with
              | empty => simp
              | insert a F ha ih =>
                rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
                exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
            simpa only [Finset.mem_univ, Set.iUnion_true] using
              hbi Finset.univ (fun j ↦ {i : ℤ | (Set.Ico ((2 : ℝ) ^ i) ((2 : ℝ) ^ (i + 1)) ∩
                Set.Ico (s j) (R * s j)).Nonempty}) hfin_each
      _ ≤ ∑ _j : Fin m, (⌊Real.logb 2 R⌋₊ + 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsj : 0 < s j := (hs_mem j).2
            have h := card_dyadic_intersect_Ico_le hsj (by nlinarith : s j < R * s j)
            rwa [mul_div_cancel_right₀ _ (ne_of_gt hsj)] at h
      _ = m * (⌊Real.logb 2 R⌋₊ + 2) := by simp [Finset.sum_const]
      _ ≤ (2 * k - 1) * (⌊Real.logb 2 R⌋₊ + 2) := Nat.mul_le_mul_right _ hm_le

/-- Effective dyadic scale bound (Theorem 2 / Aletheia's theorem): for every $C > 0$ and every
nonempty finite set $X \subseteq \mathbb{R}$,
$|\mathrm{Dyad}(A(X, C))| \le 2(2|X| - 1)(\lfloor \log_2(2|X| C + 1) \rfloor + 2) + 1$. -/
theorem card_dyadicIntervalsOf_boundedIntComb_le {X : Finset ℝ} {C : ℝ}
    (hX : 1 ≤ X.card) (hC : 0 < C) :
    (dyadicIntervalsOf (boundedIntComb X C)).ncard ≤
      2 * (2 * X.card - 1) * (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ + 2) + 1 := by
  by_cases hC1 : C < 1
  · -- When 0 < C < 1, every integer f(x) with |f(x)| ≤ C is 0, so A(X, C) = {0}
    have heq : dyadicIntervalsOf (boundedIntComb X C) = {DyadicInterval.zero} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨y, ⟨f, hf, rfl⟩, rfl⟩
        have hzero : ∑ x ∈ X, (f x : ℝ) * x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hfx : |(f x : ℝ)| < 1 := lt_of_le_of_lt (hf x hx) hC1
          have hfx0 : f x = 0 := by
            have : |f x| < 1 := by exact_mod_cast hfx
            have habs := abs_lt.mp this
            omega
          simp [hfx0]
        simp [hzero, dyadicInterval]
      · rintro _ rfl
        exact ⟨0, zero_mem_boundedIntComb X (le_of_lt hC), by simp [dyadicInterval]⟩
    rw [heq, Set.ncard_singleton]
    omega
  · push Not at hC1
    -- Split Dyad(A(X, C)) into {zero}, pos '' Deg, neg '' Deg
    have hsub :
        dyadicIntervalsOf (boundedIntComb X C) ⊆
          ({DyadicInterval.zero} ∪
            (DyadicInterval.pos '' dyadicDegreeSet (boundedIntComb X C)) ∪
            (DyadicInterval.neg '' dyadicDegreeSet (boundedIntComb X C))) := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hy0 : y = 0
      · left; left; simp [dyadicInterval, hy0]
      · by_cases hypos : 0 < y
        · left; right
          simp only [dyadicInterval, ite_eq_right hy0, ite_eq_left hypos]
          exact ⟨dyadicDegree y, ⟨y, ⟨hy, hypos⟩, rfl⟩, rfl⟩
        · right
          have hyneg : y < 0 := lt_of_le_of_ne (not_lt.mp hypos) hy0
          simp only [dyadicInterval, ite_eq_right hy0, ite_eq_right hypos]
          refine ⟨dyadicDegree (-y), ⟨-y, ⟨neg_mem_boundedIntComb hy, neg_pos.mpr hyneg⟩, rfl⟩, ?_⟩
          simp [dyadicDegree]
    have hfin_deg : (dyadicDegreeSet (boundedIntComb X C)).Finite :=
      ((finite_boundedIntComb X C).subset Set.inter_subset_left).image _
    have hcard_union :
        (dyadicIntervalsOf (boundedIntComb X C)).ncard ≤
          1 + (dyadicDegreeSet (boundedIntComb X C)).ncard +
            (dyadicDegreeSet (boundedIntComb X C)).ncard := by
      calc
        (dyadicIntervalsOf (boundedIntComb X C)).ncard
            ≤ ({DyadicInterval.zero} ∪
                (DyadicInterval.pos '' dyadicDegreeSet (boundedIntComb X C)) ∪
                (DyadicInterval.neg '' dyadicDegreeSet (boundedIntComb X C))).ncard :=
              Set.ncard_le_ncard hsub
                (((Set.finite_singleton _).union (hfin_deg.image _)).union (hfin_deg.image _))
        _ ≤ ({DyadicInterval.zero} ∪
              (DyadicInterval.pos '' dyadicDegreeSet (boundedIntComb X C))).ncard +
            (DyadicInterval.neg '' dyadicDegreeSet (boundedIntComb X C)).ncard :=
              Set.ncard_union_le _ _
        _ ≤ ({DyadicInterval.zero} : Set DyadicInterval).ncard +
            (DyadicInterval.pos '' dyadicDegreeSet (boundedIntComb X C)).ncard +
            (DyadicInterval.neg '' dyadicDegreeSet (boundedIntComb X C)).ncard := by
              have := Set.ncard_union_le ({DyadicInterval.zero} : Set DyadicInterval)
                (DyadicInterval.pos '' dyadicDegreeSet (boundedIntComb X C))
              omega
        _ ≤ 1 + (dyadicDegreeSet (boundedIntComb X C)).ncard +
            (dyadicDegreeSet (boundedIntComb X C)).ncard := by
              rw [Set.ncard_singleton]
              have h1 := Set.ncard_image_le (f := DyadicInterval.pos) hfin_deg
              have h2 := Set.ncard_image_le (f := DyadicInterval.neg) hfin_deg
              omega
    have hdeg := card_dyadicDegreeSet_boundedIntComb_le hX hC1
    have hmul_assoc :
        2 * (2 * X.card - 1) * (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ + 2) =
          2 * ((2 * X.card - 1) * (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ + 2)) := by ring
    omega

/-- Asymptotic dyadic scale bound (Theorem 1): for every $C > 0$, there exists a constant
$K_C > 0$ such that for all finite $X \subseteq \mathbb{R}$ with $|X| \ge 2$,
$|\mathrm{Dyad}(A(X, C))| \le K_C \cdot |X| \log |X|$. -/
theorem card_dyadicIntervalsOf_boundedIntComb_asymp {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Finset ℝ, 2 ≤ X.card →
      ((dyadicIntervalsOf (boundedIntComb X C)).ncard : ℝ) ≤
        K * (X.card : ℝ) * Real.log (X.card : ℝ) := by
  -- Follows directly from card_dyadicIntervalsOf_boundedIntComb_le:
  -- 2 * (2k - 1) * (⌊log_2(2kC + 1)⌋₊ + 2) + 1 ≤ K * k * log k for k ≥ 2.
  let K : ℝ := 4 * ((Real.logb 2 (2 * C + 1) + 4) / Real.log 2 + 2 / Real.log 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 ≤ Real.logb 2 (2 * C + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  refine ⟨K, hK_pos, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X.card := le_trans (by norm_num) hX
  have hmain := card_dyadicIntervalsOf_boundedIntComb_le hX1 hC
  have hcast :
      ((dyadicIntervalsOf (boundedIntComb X C)).ncard : ℝ) ≤
        2 * (2 * (X.card : ℝ) - 1) *
          ((⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ : ℝ) + 2) + 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmain
    have h2k : ((2 * X.card - 1 : ℕ) : ℝ) = 2 * (X.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    push_cast at h
    rwa [h2k] at h
  have hk_ge2 : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX
  have hlogk_ge : Real.log 2 ≤ Real.log (X.card : ℝ) := Real.log_le_log (by norm_num) hk_ge2
  have hlogk_pos : 0 < Real.log (X.card : ℝ) := lt_of_lt_of_le hlog2_pos hlogk_ge
  have hfloor_le : (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ : ℝ) ≤
      Real.logb 2 (2 * (X.card : ℝ) * C + 1) :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith))
  have hlog_split : Real.logb 2 (2 * (X.card : ℝ) * C + 1) ≤
      Real.log (X.card : ℝ) / Real.log 2 + Real.logb 2 (2 * C + 1) := by
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by nlinarith)
      (show 2 * (X.card : ℝ) * C + 1 ≤ (X.card : ℝ) * (2 * C + 1) by nlinarith)
    rwa [Real.logb_mul (by linarith) (by linarith), Real.logb] at h2
  have hlog_bound : (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ : ℝ) + 2 ≤
      ((Real.logb 2 (2 * C + 1) + 4) / Real.log 2 + 2 / Real.log 2) * Real.log (X.card : ℝ) := by
    have hratio : 1 ≤ Real.log (X.card : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogk_ge
    have h2C : 0 ≤ Real.logb 2 (2 * C + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hstep1 : Real.log (X.card : ℝ) / Real.log 2 + Real.logb 2 (2 * C + 1) + 2 ≤
        ((Real.logb 2 (2 * C + 1) + 3) / Real.log 2) * Real.log (X.card : ℝ) := by
      have : Real.log (X.card : ℝ) / Real.log 2 +
          (Real.logb 2 (2 * C + 1) + 2) * (Real.log (X.card : ℝ) / Real.log 2) =
          ((Real.logb 2 (2 * C + 1) + 3) / Real.log 2) * Real.log (X.card : ℝ) := by
        field_simp; ring
      nlinarith
    have hstep3 : ((Real.logb 2 (2 * C + 1) + 3) / Real.log 2) * Real.log (X.card : ℝ) ≤
        ((Real.logb 2 (2 * C + 1) + 4) / Real.log 2 + 2 / Real.log 2) * Real.log (X.card : ℝ) := by
      have : (Real.logb 2 (2 * C + 1) + 3) / Real.log 2 ≤
          (Real.logb 2 (2 * C + 1) + 4) / Real.log 2 + 2 / Real.log 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      exact mul_le_mul_of_nonneg_right this (le_of_lt hlogk_pos)
    linarith
  have hklog_ge : 1 ≤ (X.card : ℝ) * Real.log (X.card : ℝ) := by
    have := Real.log_two_gt_d9; nlinarith
  calc
    ((dyadicIntervalsOf (boundedIntComb X C)).ncard : ℝ)
        ≤ 2 * (2 * (X.card : ℝ) - 1) *
            ((⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ : ℝ) + 2) + 1 := hcast
    _ ≤ 2 * (2 * (X.card : ℝ)) *
            (((Real.logb 2 (2 * C + 1) + 4) / Real.log 2 + 2 / Real.log 2) *
              Real.log (X.card : ℝ)) + (X.card : ℝ) * Real.log (X.card : ℝ) := by
          have hpos_l : 0 ≤ (⌊Real.logb 2 (2 * (X.card : ℝ) * C + 1)⌋₊ : ℝ) + 2 := by positivity
          have h2 := mul_le_mul (show 2 * (X.card : ℝ) - 1 ≤ 2 * (X.card : ℝ) by linarith)
            hlog_bound hpos_l (by linarith)
          linarith
    _ = K * (X.card : ℝ) * Real.log (X.card : ℝ) := by dsimp [K]; ring

/-- Unitary signed subset sum dyadic degree bound (Combinatorial Lemma): for every finite set
$X$ of real numbers with $|X| \ge 2$, the number of distinct dyadic degrees attained by
nonzero unitary signed subset sums $A(X, 1) \setminus \{0\}$ is $O(|X| \log |X|)$. -/
theorem card_dyadicDegreeSet_unitaryComb_asymp :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Finset ℝ, 2 ≤ X.card →
      ((dyadicDegreeSet (boundedIntComb X 1)).ncard : ℝ) ≤
        K * (X.card : ℝ) * Real.log (X.card : ℝ) := by
  obtain ⟨K, hK_pos, hK⟩ := card_dyadicIntervalsOf_boundedIntComb_asymp (C := 1) (by norm_num)
  refine ⟨K, hK_pos, fun X hX ↦ ?_⟩
  have hle : (dyadicDegreeSet (boundedIntComb X 1)).ncard ≤
      (dyadicIntervalsOf (boundedIntComb X 1)).ncard := by
    refine Set.ncard_le_ncard_of_injOn DyadicInterval.pos ?_
      (fun _ _ _ _ h ↦ DyadicInterval.pos.inj h) ((finite_boundedIntComb X 1).image _)
    rintro d ⟨y, ⟨hy, hypos⟩, rfl⟩
    exact ⟨y, hy, by simp [dyadicInterval, ne_of_gt (Set.mem_Ioi.mp hypos), Set.mem_Ioi.mp hypos]⟩
  exact le_trans (Nat.cast_le.mpr hle) (hK X hX)

private example : (dyadicIntervalsOf (boundedIntComb ({(1 : ℝ), 10} : Finset ℝ) 1)).ncard ≤
    2 * (2 * ({(1 : ℝ), 10} : Finset ℝ).card - 1) *
      (⌊Real.logb 2 (2 * (({(1 : ℝ), 10} : Finset ℝ).card : ℝ) * 1 + 1)⌋₊ + 2) + 1 :=
  card_dyadicIntervalsOf_boundedIntComb_le (by norm_num) (by norm_num)

end PaperLib.NumberTheory.DiophantineApproximation
