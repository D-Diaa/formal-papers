/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexWeights
public import PaperLib.Algebra.QuantumGroup.VertexModel.InfiniteRow
public import PaperLib.Combinatorics.SymmetricFunction.BoundedString

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Symmetric Functions from the Stochastic Six-Vertex Model

This module develops the multivariate rational symmetric functions associated with the stochastic
six-vertex model `VertexModel.sixVertexWeights` and its symmetric dotted gauge
`VertexModel.sixVertexDotWeights`.

We define the boundary-indexed family `Combinatorics.sixVertexFI`, its specialization
`Combinatorics.sixVertexF`, the dual partition function `Combinatorics.sixVertexG`, and the dotted
counterparts `Combinatorics.sixVertexGDot` and `Combinatorics.sixVertexFDotI`, together with the
combinatorial normalization factor `Combinatorics.sixVertexCS`. We establish primary-alphabet
permutation symmetry, weight conservation, finite-column truncation, one-row evaluations, and
the horizontal-vertical flip symmetries (`sixVertexDot_tower_flip`, `sixVertexDot_multiRowFin_flip`,
`sixVertexGDot_flip_sym`, and `sixVertexFDotI_flip_sym`).

All declarations depend only on standard Lean axioms.

## Main declarations

* `Combinatorics.sixVertexFI`, `Combinatorics.sixVertexF`, `Combinatorics.sixVertexG`,
  `Combinatorics.sixVertexGDot`, `Combinatorics.sixVertexFDotI`: infinite-volume six-vertex
  rational partition functions.
* `Combinatorics.sixVertexCS`: the `q`-weight factor `∏ k ∈ S.support, q ^ ((k + 1) * S k)`.
* `Combinatorics.sixVertexF_perm`, `Combinatorics.sixVertexG_perm`,
  `Combinatorics.sixVertexGDot_perm`: symmetry in the primary spectral alphabet.
* `Combinatorics.sixVertexF_single`, `Combinatorics.sixVertexF_constOne_one`,
  `Combinatorics.sixVertexFI_zero_left`: exact small-size and one-row evaluations.
* `Combinatorics.colTowerWeight`, `Combinatorics.sixVertexDot_tower_flip`,
  `Combinatorics.sixVertexDot_multiRowFin_flip`, `Combinatorics.sixVertexGDot_flip_sym`,
  `Combinatorics.sixVertexFDotI_flip_sym`: column-tower and multi-row flip symmetries.
-/

public section

open scoped BigOperators

namespace Combinatorics

open VertexModel

/-! ### 1. Six-vertex rational functions -/

section Definitions

variable {K : Type*} [Field K]

/-- Boundary-indexed six-vertex rational partition function `F_S^I(x; z)` with left boundary
states `I : Fin N → Fin 2`, right boundary `0`, bottom boundary `0`, and top boundary `S`. -/
noncomputable def sixVertexFI {N : ℕ} (q : K) (I : Fin N → Fin 2)
    (x : Fin N → K) (z : ℕ → K) (S : BoundedString 1) : K :=
  (sixVertexWeights q).multiRowPartitionFn I x z 0 S

/-- Definitional unfolding of `sixVertexFI`. -/
theorem sixVertexFI_def {N : ℕ} (q : K) (I : Fin N → Fin 2)
    (x : Fin N → K) (z : ℕ → K) (S : BoundedString 1) :
    sixVertexFI q I x z S = (sixVertexWeights q).multiRowPartitionFn I x z 0 S := by
  rfl

/-- Six-vertex rational symmetric function `F_S(x; z)` with left boundary `1` on every row,
right boundary `0`, bottom boundary `0`, and top boundary `S`. -/
noncomputable def sixVertexF {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) : K :=
  sixVertexFI q (fun _ ↦ 1) x z S

/-- Definitional unfolding of `sixVertexF`. -/
theorem sixVertexF_def {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexF q x z S = sixVertexFI q (fun _ ↦ 1) x z S := by
  rfl

/-- Express `sixVertexF` directly as a `multiRowPartitionFn`. -/
theorem sixVertexF_eq_multiRowPartitionFn {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexF q x z S = (sixVertexWeights q).multiRowPartitionFn (fun _ ↦ 1) x z 0 S := by
  rfl

/-- Dual six-vertex rational symmetric function `G_S(y; z)` with zero left and right boundaries,
bottom boundary `(1^N, 0, …)`, and top boundary `S`. -/
noncomputable def sixVertexG {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (S : BoundedString 1) : K :=
  (sixVertexWeights q).multiRowPartitionFn (fun _ ↦ 0) y z
    (BoundedString.constPrefix 1 N 1 (le_refl 1)) S

/-- Definitional unfolding of `sixVertexG`. -/
theorem sixVertexG_def {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexG q N y z S =
      (sixVertexWeights q).multiRowPartitionFn (fun _ ↦ 0) y z
        (BoundedString.constPrefix 1 N 1 (le_refl 1)) S := by
  rfl

/-- Dotted dual six-vertex rational symmetric function with left and right boundaries `1`,
bottom boundary `S`, and top boundary `(1^N, 0, …)`. -/
noncomputable def sixVertexGDot {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (S : BoundedString 1) : K :=
  (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ ↦ 1) y z S
    (BoundedString.constPrefix 1 N 1 (le_refl 1))

/-- Definitional unfolding of `sixVertexGDot`. -/
theorem sixVertexGDot_def {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexGDot q N y z S =
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ ↦ 1) y z S
        (BoundedString.constPrefix 1 N 1 (le_refl 1)) := by
  rfl

/-- Dotted boundary-indexed six-vertex partition function with complemented left boundaries
`fun r ↦ 1 - J r`, right boundary `1`, bottom boundary `S`, and top boundary `0`. -/
noncomputable def sixVertexFDotI {M : ℕ} (q : K) (J : Fin M → Fin 2)
    (y : Fin M → K) (z : ℕ → K) (S : BoundedString 1) : K :=
  (sixVertexDotWeights q).multiRowDualPartitionFn (fun r ↦ 1 - J r) y z S 0

/-- Definitional unfolding of `sixVertexFDotI`. -/
theorem sixVertexFDotI_def {M : ℕ} (q : K) (J : Fin M → Fin 2)
    (y : Fin M → K) (z : ℕ → K) (S : BoundedString 1) :
    sixVertexFDotI q J y z S =
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun r ↦ 1 - J r) y z S 0 := by
  rfl

end Definitions

/-! ### 2. Normalization factor `c_S(q)` -/

section WeightFactor

variable {K : Type*} [CommMonoid K]

/-- The `q`-weight normalization factor `c_S(q) = ∏_{k ≥ 0} q^{(k + 1) S_k}` for a
`1`-string `S`. -/
def sixVertexCS (q : K) (S : BoundedString 1) : K :=
  ∏ k ∈ S.support, q ^ ((k + 1) * S k)

/-- Definitional unfolding of `sixVertexCS`. -/
theorem sixVertexCS_def (q : K) (S : BoundedString 1) :
    sixVertexCS q S = ∏ k ∈ S.support, q ^ ((k + 1) * S k) := by
  rfl

/-- Express `sixVertexCS` as a single power of `q`. -/
theorem sixVertexCS_eq_pow (q : K) (S : BoundedString 1) :
    sixVertexCS q S = q ^ (∑ k ∈ S.support, (k + 1) * S k) := by
  rw [sixVertexCS_def, Finset.prod_pow_eq_pow_sum]

@[simp]
theorem sixVertexCS_zero (q : K) : sixVertexCS q 0 = 1 := by
  rw [sixVertexCS_def, BoundedString.support_zero, Finset.prod_empty]

@[simp]
theorem sixVertexCS_single (q : K) (k : ℕ) :
    sixVertexCS q (BoundedString.single 1 k 1 (le_refl 1)) = q ^ (k + 1) := by
  rw [sixVertexCS_def]
  have hsupp : (BoundedString.single 1 k 1 (le_refl 1)).support = {k} := by
    ext i
    simp [BoundedString.mem_support_iff]
  rw [hsupp, Finset.prod_singleton, BoundedString.single_apply]
  simp

private theorem sum_range_add_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (k + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hdiv : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
    have h1 : N * (N + 1) / 2 * 2 = N * (N + 1) := Nat.div_mul_cancel hdiv
    have h2 : (N * (N + 1) / 2 + (N + 1)) * 2 = (N + 1) * (N + 1 + 1) := by linarith
    rw [← Nat.mul_div_cancel (N * (N + 1) / 2 + (N + 1)) (by decide : 0 < 2), h2]

@[simp]
theorem sixVertexCS_constPrefix (q : K) (N : ℕ) :
    sixVertexCS q (BoundedString.constPrefix 1 N 1 (le_refl 1)) = q ^ (N * (N + 1) / 2) := by
  rw [sixVertexCS_eq_pow]
  have hsupp : (BoundedString.constPrefix 1 N 1 (le_refl 1)).support = Finset.range N := by
    ext i
    simp [BoundedString.mem_support_iff]
  rw [hsupp]
  have hsum :
      ∑ k ∈ Finset.range N, (k + 1) * BoundedString.constPrefix 1 N 1 (le_refl 1) k =
        ∑ k ∈ Finset.range N, (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.mem_range.mp hk]
  rw [hsum, sum_range_add_one]

end WeightFactor

/-! ### 3. Symmetry in primary alphabet, conservation, and finite truncation -/

section SymmetryAndConservation

variable {K : Type*} [Field K]

private theorem infRowDualOpRightTop_congr_weights {n : ℕ} {w₁ w₂ : VertexWeights (n + 1) K}
    (a : Fin (n + 1)) (x : K) (z : ℕ → K)
    (hw : ∀ k i j l m, w₁.weight x (z k) i j l m = w₂.weight x (z k) i j l m) :
    w₁.infRowDualOpRightTop a x z = w₂.infRowDualOpRightTop a x z := by
  refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
  change w₁.infRowDualOpRightTop a x z (Finsupp.single T 1) =
    w₂.infRowDualOpRightTop a x z (Finsupp.single T 1)
  simp only [VertexWeights.infRowDualOpRightTop_single]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [VertexWeights.infRowElem_def, VertexWeights.infRowElem_def,
    VertexWeights.rowWeight_def, VertexWeights.rowWeight_def]
  have hmat :
      ∀ (L : ℕ) (z' : Fin L → K) (j i : Fin L → Fin (n + 1)),
        (∀ k : Fin L, ∀ a b c d, w₁.weight x (z' k) a b c d = w₂.weight x (z' k) a b c d) →
        w₁.rowMat L x z' j i = w₂.rowMat L x z' j i := by
    intro L z' j i hzw
    induction L with
    | zero => simp
    | succ L ih =>
      rw [VertexWeights.rowMat_succ, VertexWeights.rowMat_succ]
      congr 1
      · ext p q
        rw [VertexWeights.vertexMat_apply, VertexWeights.vertexMat_apply]
        exact hzw 0 _ _ _ _
      · exact ih (z' ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ) fun k ↦ hzw k.succ
  exact congrArg (fun M ↦ M a (Fin.last n)) (hmat _ _ _ _ fun k ↦ hw k)

private theorem multiRowDualPartitionFn_congr_weights {n M : ℕ} {w₁ w₂ : VertexWeights (n + 1) K}
    (a : Fin M → Fin (n + 1)) (y : Fin M → K) (z : ℕ → K)
    (hw : ∀ (r : Fin M) (k : ℕ) (i j l m : Fin (n + 1)),
      w₁.weight (y r) (z k) i j l m = w₂.weight (y r) (z k) i j l m)
    (bot top : BoundedString n) :
    w₁.multiRowDualPartitionFn a y z bot top = w₂.multiRowDualPartitionFn a y z bot top := by
  have hOp :
      ∀ (M' : ℕ) (a' : Fin M' → Fin (n + 1)) (y' : Fin M' → K),
        (∀ (r : Fin M') (k : ℕ) (i j l m : Fin (n + 1)),
          w₁.weight (y' r) (z k) i j l m = w₂.weight (y' r) (z k) i j l m) →
        w₁.multiRowDualOp a' y' z = w₂.multiRowDualOp a' y' z := by
    intro M' a' y' hw'
    induction M' with
    | zero => simp
    | succ M' ih =>
      rw [VertexWeights.multiRowDualOp_succ, VertexWeights.multiRowDualOp_succ,
        infRowDualOpRightTop_congr_weights (a' 0) (y' 0) z (hw' 0),
        ih (a' ∘ Fin.succ) (y' ∘ Fin.succ) fun r ↦ hw' r.succ]
  rw [VertexWeights.multiRowDualPartitionFn_def, VertexWeights.multiRowDualPartitionFn_def,
    hOp M a y hw]

/-- Symmetry of `sixVertexF` in its primary spectral alphabet `x : Fin N → K`. -/
theorem sixVertexF_perm {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0)
    (π : Equiv.Perm (Fin N)) (S : BoundedString 1) :
    sixVertexF q (x ∘ π) z S = sixVertexF q x z S := by
  rw [sixVertexF_eq_multiRowPartitionFn, sixVertexF_eq_multiRowPartitionFn]
  refine (sixVertexWeights q).multiRowPartitionFn_perm 1 x z ?_ π 0 S
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · exact VertexWeights.infRowOpRightZero_comm (sixVertexWeights_isConserving q)
      (fun k ↦ sixVertexWeights_0000 q (x i) (z k))
      (fun k ↦ sixVertexWeights_0000 q (x j) (z k))
      (fun k ↦ sixVertexWeights_satisfiesYBEAt (hx i j hij) (hxz i k) (hxz j k))
      sixVertexWeights_hasFrozenAt_one sixVertexWeights_hasFrozenAt_zero

/-- Symmetry of `sixVertexG` in its primary spectral alphabet `y : Fin M → K`. -/
theorem sixVertexG_perm {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (hy : ∀ i j : Fin M, i ≠ j → y i - q * y j ≠ 0)
    (hyz : ∀ (i : Fin M) (k : ℕ), y i - q * z k ≠ 0)
    (π : Equiv.Perm (Fin M)) (S : BoundedString 1) :
    sixVertexG q N (y ∘ π) z S = sixVertexG q N y z S := by
  rw [sixVertexG_def, sixVertexG_def]
  refine (sixVertexWeights q).multiRowPartitionFn_perm 0 y z ?_ π
    (BoundedString.constPrefix 1 N 1 (le_refl 1)) S
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · exact VertexWeights.infRowOpRightZero_comm (sixVertexWeights_isConserving q)
      (fun k ↦ sixVertexWeights_0000 q (y i) (z k))
      (fun k ↦ sixVertexWeights_0000 q (y j) (z k))
      (fun k ↦ sixVertexWeights_satisfiesYBEAt (hy i j hij) (hyz i k) (hyz j k))
      sixVertexWeights_hasFrozenAt_zero sixVertexWeights_hasFrozenAt_zero

/-- Symmetry of `sixVertexGDot` in its primary spectral alphabet `y : Fin M → K`. -/
theorem sixVertexGDot_perm {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    (hy : ∀ i j : Fin M, i ≠ j → y i - q * y j ≠ 0)
    (hyz : ∀ (r : Fin M) (k : ℕ), y r - z k ≠ 0)
    (hqyz : ∀ (r : Fin M) (k : ℕ), y r - q * z k ≠ 0)
    (π : Equiv.Perm (Fin M)) (S : BoundedString 1) :
    sixVertexGDot q N (y ∘ π) z S = sixVertexGDot q N y z S := by
  rw [sixVertexGDot_def, sixVertexGDot_def]
  let f : K → K → K := fun a b ↦ (a - q * b) / (a - b)
  let wScaled := (sixVertexWeights q).scale f
  have hcongr1 :
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ ↦ 1) (y ∘ π) z S
          (BoundedString.constPrefix 1 N 1 (le_refl 1)) =
        wScaled.multiRowDualPartitionFn (fun _ ↦ 1) (y ∘ π) z S
          (BoundedString.constPrefix 1 N 1 (le_refl 1)) := by
    refine multiRowDualPartitionFn_congr_weights (fun _ ↦ 1) (y ∘ π) z ?_ _ _
    intro r k i j l m
    rw [VertexWeights.scale_weight]
    exact sixVertexDotWeights_weight_eq_mul (hyz (π r) k) (hqyz (π r) k) i j l m
  have hcongr2 :
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ ↦ 1) y z S
          (BoundedString.constPrefix 1 N 1 (le_refl 1)) =
        wScaled.multiRowDualPartitionFn (fun _ ↦ 1) y z S
          (BoundedString.constPrefix 1 N 1 (le_refl 1)) := by
    refine multiRowDualPartitionFn_congr_weights (fun _ ↦ 1) y z ?_ _ _
    intro r k i j l m
    rw [VertexWeights.scale_weight]
    exact sixVertexDotWeights_weight_eq_mul (hyz r k) (hqyz r k) i j l m
  rw [hcongr1, hcongr2]
  have htopx :
      ∀ (r : Fin M) (k : ℕ), wScaled.weight (y r) (z k) 0 (Fin.last 1) 0 (Fin.last 1) = 1 := by
    intro r k
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast, VertexWeights.scale_weight, sixVertexWeights_0101]
    have h1 : y r - z k ≠ 0 := hyz r k
    have h2 : y r - q * z k ≠ 0 := hqyz r k
    dsimp [f]
    field_simp
  refine VertexWeights.multiRowDualPartitionFn_perm_of_comm wScaled (fun _ ↦ (1 : Fin 2)) y z
    ?_ π S (BoundedString.constPrefix 1 N 1 (le_refl 1))
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · exact VertexWeights.infRowDualOpRightTop_scale_comm f (sixVertexWeights_isConserving q)
      (htopx i) (htopx j)
      (fun k ↦ sixVertexWeights_satisfiesYBEAt (hy i j hij) (hqyz i k) (hqyz j k))
      sixVertexWeights_hasFrozenAt_one sixVertexWeights_hasFrozenAt_one

private theorem multiRowPartitionFn_eq_zero_of_weight_ne_aux {n N : ℕ}
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving)
    (I : Fin N → Fin (n + 1)) (x : Fin N → K) (z : ℕ → K) {bot top : BoundedString n}
    (hne : bot.weight + ∑ r : Fin N, (I r : ℕ) ≠ top.weight) :
    w.multiRowPartitionFn I x z bot top = 0 := by
  induction N generalizing bot with
  | zero =>
    rw [VertexWeights.multiRowPartitionFn_zero, ite_eq_right_iff]
    intro h
    exact absurd (by simp [h] : bot.weight + ∑ r : Fin 0, (I r : ℕ) = top.weight) hne
  | succ N ih =>
    rw [VertexWeights.multiRowPartitionFn_succ hc]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    by_cases hU : bot.weight + (I 0 : ℕ) = U.1.weight
    · have hne' : U.1.weight + ∑ r : Fin N, ((I ∘ Fin.succ) r : ℕ) ≠ top.weight := by
        rw [← hU, add_assoc]
        simpa [Fin.sum_univ_succ] using hne
      rw [ih (I ∘ Fin.succ) (x ∘ Fin.succ) hne', mul_zero]
    · have hne0 : bot.weight + (I 0 : ℕ) ≠ U.1.weight + ((0 : Fin (n + 1)) : ℕ) := by
        simpa using hU
      rw [VertexWeights.infRowElem_eq_zero_of_weight_ne hc (I 0) 0 (x 0) z hne0, zero_mul]

private theorem multiRowDualPartitionFn_eq_zero_of_weight_ne_aux {n M : ℕ}
    {w : VertexWeights (n + 1) K} (hc : w.IsConserving)
    (a : Fin M → Fin (n + 1)) (y : Fin M → K) (z : ℕ → K) {bot top : BoundedString n}
    (hne : bot.weight + ∑ r : Fin M, (a r : ℕ) ≠ top.weight + M * n) :
    w.multiRowDualPartitionFn a y z bot top = 0 := by
  induction M generalizing top with
  | zero =>
    rw [VertexWeights.multiRowDualPartitionFn_zero, ite_eq_right_iff]
    intro h
    exact absurd (by simp [h] : bot.weight + ∑ r : Fin 0, (a r : ℕ) = top.weight + 0 * n) hne
  | succ M ih =>
    rw [VertexWeights.multiRowDualPartitionFn_succ hc]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    by_cases hU : U.1.weight + (a 0 : ℕ) = top.weight + n
    · have hsum :
          ∑ r : Fin (M + 1), (a r : ℕ) = (a 0 : ℕ) + ∑ r : Fin M, ((a ∘ Fin.succ) r : ℕ) :=
        Fin.sum_univ_succ _
      have hne' : bot.weight + ∑ r : Fin M, ((a ∘ Fin.succ) r : ℕ) ≠ U.1.weight + M * n := by
        rw [hsum, Nat.succ_mul] at hne
        omega
      rw [ih (a ∘ Fin.succ) (y ∘ Fin.succ) hne', zero_mul]
    · have hne0 : U.1.weight + (a 0 : ℕ) ≠ top.weight + ((Fin.last n : Fin (n + 1)) : ℕ) := by
        simpa [Fin.val_last] using hU
      rw [VertexWeights.infRowElem_eq_zero_of_weight_ne hc (a 0) (Fin.last n) (y 0) z hne0,
        mul_zero]

/-- Weight conservation for `sixVertexFI`: `sixVertexFI q I x z S` vanishes unless
`∑ r, (I r : ℕ) = S.weight`. -/
theorem sixVertexFI_eq_zero_of_weight_ne {N : ℕ} (q : K) (I : Fin N → Fin 2)
    (x : Fin N → K) (z : ℕ → K) {S : BoundedString 1}
    (hne : ∑ r : Fin N, (I r : ℕ) ≠ S.weight) :
    sixVertexFI q I x z S = 0 := by
  rw [sixVertexFI_def]
  exact multiRowPartitionFn_eq_zero_of_weight_ne_aux (sixVertexWeights_isConserving q) I x z
    (by simpa using hne)

/-- Weight conservation for `sixVertexF`: `sixVertexF q x z S` vanishes unless `S.weight = N`. -/
theorem sixVertexF_eq_zero_of_weight_ne {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    {S : BoundedString 1} (hne : S.weight ≠ N) :
    sixVertexF q x z S = 0 := by
  rw [sixVertexF_def]
  refine sixVertexFI_eq_zero_of_weight_ne q (fun _ ↦ 1) x z ?_
  simpa using hne.symm

/-- Weight conservation for `sixVertexG`: `sixVertexG q N y z S` vanishes unless `S.weight = N`. -/
theorem sixVertexG_eq_zero_of_weight_ne {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K)
    (z : ℕ → K) {S : BoundedString 1} (hne : S.weight ≠ N) :
    sixVertexG q N y z S = 0 := by
  rw [sixVertexG_def]
  refine multiRowPartitionFn_eq_zero_of_weight_ne_aux (sixVertexWeights_isConserving q)
    (fun _ ↦ 0) y z ?_
  simpa using hne.symm

/-- Weight conservation for `sixVertexGDot`: `sixVertexGDot q N y z S` vanishes unless
`S.weight = N`. -/
theorem sixVertexGDot_eq_zero_of_weight_ne {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K)
    (z : ℕ → K) {S : BoundedString 1} (hne : S.weight ≠ N) :
    sixVertexGDot q N y z S = 0 := by
  rw [sixVertexGDot_def]
  refine multiRowDualPartitionFn_eq_zero_of_weight_ne_aux (sixVertexDotWeights_isConserving q)
    (fun _ ↦ 1) y z ?_
  simp only [Fin.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, BoundedString.weight_constPrefix]
  omega

/-- Weight conservation for `sixVertexFDotI`: `sixVertexFDotI q J y z S` vanishes unless
`S.weight = ∑ r, (J r : ℕ)`. -/
theorem sixVertexFDotI_eq_zero_of_weight_ne {M : ℕ} (q : K) (J : Fin M → Fin 2)
    (y : Fin M → K) (z : ℕ → K) {S : BoundedString 1}
    (hne : S.weight ≠ ∑ r : Fin M, (J r : ℕ)) :
    sixVertexFDotI q J y z S = 0 := by
  rw [sixVertexFDotI_def]
  refine multiRowDualPartitionFn_eq_zero_of_weight_ne_aux (sixVertexDotWeights_isConserving q)
    (fun r ↦ 1 - J r) y z ?_
  have hpt : ∀ x : Fin 2, ((1 - x : Fin 2) : ℕ) + (x : ℕ) = 1 := by decide
  have hsum : ∑ r : Fin M, ((1 - J r : Fin 2) : ℕ) + ∑ r : Fin M, (J r : ℕ) = M := by
    rw [← Finset.sum_add_distrib]
    simp [hpt]
  simp only [BoundedString.weight_zero, zero_add, mul_one]
  omega

/-- Finite-lattice truncation of `sixVertexFI` at any width `L ≥ S.supportBound`. -/
theorem sixVertexFI_eq_finite {N : ℕ} (q : K) (I : Fin N → Fin 2) (x : Fin N → K)
    (z : ℕ → K) {S : BoundedString 1} {L : ℕ} (hL : S.supportBound ≤ L) :
    sixVertexFI q I x z S =
      (sixVertexWeights q).multiRowFinOp L 0 I x (fun k ↦ z k)
        ((0 : BoundedString 1).toFin L) (S.toFin L) := by
  rw [sixVertexFI_def]
  exact VertexWeights.multiRowPartitionFn_eq_finite (sixVertexWeights_isConserving q) I x z
    (fun r k ↦ sixVertexWeights_0000 q (x r) (z k)) (by simpa using hL)

/-- Finite-lattice truncation of `sixVertexF` at any width `L ≥ S.supportBound`. -/
theorem sixVertexF_eq_finite {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    {S : BoundedString 1} {L : ℕ} (hL : S.supportBound ≤ L) :
    sixVertexF q x z S =
      (sixVertexWeights q).multiRowFinOp L 0 (fun _ ↦ 1) x (fun k ↦ z k)
        ((0 : BoundedString 1).toFin L) (S.toFin L) :=
  sixVertexFI_eq_finite q (fun _ ↦ 1) x z hL

/-- Finite-lattice truncation of `sixVertexG` at any width `L ≥ max N S.supportBound`. -/
theorem sixVertexG_eq_finite {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    {S : BoundedString 1} {L : ℕ} (hL : max N S.supportBound ≤ L) :
    sixVertexG q N y z S =
      (sixVertexWeights q).multiRowFinOp L 0 (fun _ ↦ 0) y (fun k ↦ z k)
        ((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L) (S.toFin L) := by
  rw [sixVertexG_def]
  refine VertexWeights.multiRowPartitionFn_eq_finite (sixVertexWeights_isConserving q)
    (fun _ ↦ 0) y z (fun r k ↦ sixVertexWeights_0000 q (y r) (z k)) ?_
  exact le_trans
    (max_le_max_right _ (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1))) hL

/-- Finite-lattice truncation of `sixVertexGDot` at any width `L ≥ max S.supportBound N`. -/
theorem sixVertexGDot_eq_finite {M : ℕ} (q : K) (N : ℕ) (y : Fin M → K) (z : ℕ → K)
    {S : BoundedString 1} {L : ℕ} (hL : max S.supportBound N ≤ L) :
    sixVertexGDot q N y z S =
      (sixVertexDotWeights q).multiRowFinOp L 1 (fun _ ↦ 1) (y ∘ Fin.rev) (fun k ↦ z k)
        (S.toFin L) ((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L) := by
  rw [sixVertexGDot_def]
  refine VertexWeights.multiRowDualPartitionFn_eq_finite (sixVertexDotWeights_isConserving q)
    (fun _ ↦ 1) y z (fun r k ↦ sixVertexDotWeights_0101 q (y r) (z k)) ?_
  exact le_trans
    (max_le_max_left _ (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1))) hL

/-- Finite-lattice truncation of `sixVertexFDotI` at any width `L ≥ S.supportBound`. -/
theorem sixVertexFDotI_eq_finite {M : ℕ} (q : K) (J : Fin M → Fin 2) (y : Fin M → K)
    (z : ℕ → K) {S : BoundedString 1} {L : ℕ} (hL : S.supportBound ≤ L) :
    sixVertexFDotI q J y z S =
      (sixVertexDotWeights q).multiRowFinOp L 1 ((fun r ↦ 1 - J r) ∘ Fin.rev) (y ∘ Fin.rev)
        (fun k ↦ z k) (S.toFin L) ((0 : BoundedString 1).toFin L) := by
  rw [sixVertexFDotI_def]
  exact VertexWeights.multiRowDualPartitionFn_eq_finite (sixVertexDotWeights_isConserving q)
    (fun r ↦ 1 - J r) y z (fun r k ↦ sixVertexDotWeights_0101 q (y r) (z k)) (by simpa using hL)

end SymmetryAndConservation

/-! ### 4. Basic and one-row evaluations -/

section BasicEvaluations

variable {K : Type*} [Field K]

/-- Vacuum evaluation `F_0^0(x; z) = 1`. -/
@[simp]
theorem sixVertexFI_zero_left {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    sixVertexFI q (fun _ ↦ 0) x z 0 = 1 := by
  rw [sixVertexFI_def, VertexWeights.multiRowPartitionFn_def]
  have hOp :
      (sixVertexWeights q).multiRowOp (fun _ : Fin N ↦ (0 : Fin 2)) x z (Finsupp.single 0 1) =
        Finsupp.single 0 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [VertexWeights.multiRowOp_succ, LinearMap.comp_apply]
      change ((sixVertexWeights q).infRowOpRightZero 0 (x 0) z)
          (((sixVertexWeights q).multiRowOp (fun _ : Fin N ↦ (0 : Fin 2)) (x ∘ Fin.succ) z)
            (Finsupp.single 0 1)) = Finsupp.single 0 1
      rw [ih (x ∘ Fin.succ), VertexWeights.infRowOpRightZero_single_zero]
  rw [hOp, Finsupp.single_eq_same]

/-- Zero-row evaluation of `sixVertexF`. -/
@[simp]
theorem sixVertexF_zero (q : K) (x : Fin 0 → K) (z : ℕ → K) (S : BoundedString 1) :
    sixVertexF q x z S = if S = 0 then 1 else 0 := by
  rw [sixVertexF_eq_multiRowPartitionFn, VertexWeights.multiRowPartitionFn_zero]
  simp only [eq_comm]

private theorem single_zero_eq_constPrefix_one :
    BoundedString.single 1 0 1 (le_refl 1) = BoundedString.constPrefix 1 1 1 (le_refl 1) := by
  ext i
  rcases i with _ | i <;> simp

private theorem sixVertexRowWeight_single (q x₀ : K) (z : ℕ → K) (k : ℕ) :
    (sixVertexWeights q).rowWeight (k + 1) 1 0 x₀ (fun j : Fin (k + 1) ↦ z j)
        (fun _ ↦ 0) ((BoundedString.single 1 k 1 (le_refl 1)).toFin (k + 1)) =
      (∏ j ∈ Finset.range k, (x₀ - z j) / (x₀ - q * z j)) *
        ((1 - q) * z k / (x₀ - q * z k)) := by
  induction k generalizing z with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, one_mul, VertexWeights.rowWeight_succ]
    have htop0 : (BoundedString.single 1 0 1 (le_refl 1)).toFin 1 0 = 1 := Fin.ext (by simp)
    simp only [Fin.sum_univ_two, htop0, VertexWeights.rowWeight_zero,
      one_ne_zero, mul_one, mul_zero, add_zero, ↓reduceIte]
    exact sixVertexWeights_0110 q x₀ (z 0)
  | succ k ih =>
    rw [VertexWeights.rowWeight_succ]
    have htop0 : (BoundedString.single 1 (k + 1) 1 (le_refl 1)).toFin (k + 2) 0 = 0 :=
      Fin.ext (by simp)
    have htop :
        ((BoundedString.single 1 (k + 1) 1 (le_refl 1)).toFin (k + 2) ∘ Fin.succ) =
          (BoundedString.single 1 k 1 (le_refl 1)).toFin (k + 1) := by
      funext j; ext; simp [BoundedString.single_apply]
    simp only [Fin.sum_univ_two, htop0, htop]
    have h0 : (sixVertexWeights q).weight x₀ (z (0 : Fin (k + 2))) 0 1 0 0 = 0 :=
      sixVertexWeights_eq_zero_of_ne q x₀ (z 0) (by decide)
    have h1 : (sixVertexWeights q).weight x₀ (z (0 : Fin (k + 2))) 0 1 0 1 =
        (x₀ - z 0) / (x₀ - q * z 0) :=
      sixVertexWeights_0101 q x₀ (z 0)
    have hcompz : ((fun j : Fin (k + 2) ↦ z j) ∘ Fin.succ) = fun j : Fin (k + 1) ↦ z (j + 1) :=
      rfl
    have hbot : (fun _ : Fin (k + 2) ↦ (0 : Fin 2)) ∘ Fin.succ = fun _ ↦ (0 : Fin 2) := rfl
    rw [h0, zero_mul, zero_add, h1, hcompz, hbot, ih (fun j ↦ z (j + 1)), ← mul_assoc]
    congr 1
    rw [Finset.prod_range_succ' (fun j ↦ (x₀ - z j) / (x₀ - q * z j)) k, mul_comm]

/-- Explicit evaluation of the one-row rational function `F_{e_k}(x; z)` (with `0`-indexed `k`). -/
theorem sixVertexF_single (q : K) (x : Fin 1 → K) (z : ℕ → K) (k : ℕ) :
    sixVertexF q x z (BoundedString.single 1 k 1 (le_refl 1)) =
      (∏ j ∈ Finset.range k, (x 0 - z j) / (x 0 - q * z j)) *
        ((1 - q) * z k / (x 0 - q * z k)) := by
  have hsb : (BoundedString.single 1 k 1 (le_refl 1)).supportBound ≤ k + 1 :=
    BoundedString.supportBound_single_le 1 k 1 (le_refl 1)
  rw [sixVertexF_eq_finite q x z hsb, VertexWeights.multiRowFinOp_succ,
    VertexWeights.multiRowFinOp_zero, Matrix.mul_one, VertexWeights.rowOp_apply]
  have hbot : ((0 : BoundedString 1).toFin (k + 1)) = fun _ ↦ (0 : Fin 2) := by
    funext j; ext; simp
  rw [hbot]
  exact sixVertexRowWeight_single q (x 0) z k

/-- Evaluation of `F_{(1)}(x; z)` on the one-row, single-particle profile `(1, 0, …)`. -/
theorem sixVertexF_constOne_one (q : K) (x : Fin 1 → K) (z : ℕ → K) :
    sixVertexF q x z (BoundedString.constPrefix 1 1 1 (le_refl 1)) =
      (1 - q) * z 0 / (x 0 - q * z 0) := by
  rw [← single_zero_eq_constPrefix_one, sixVertexF_single]
  simp

end BasicEvaluations

/-! ### 5. Column-tower and multi-row flip symmetries -/

section FlipSymmetry

/-- Partition function of a single `M`-row vertical column of `d`-state vertices with left boundary
states `a : Fin M → Fin d`, right boundary states `b : Fin M → Fin d`, horizontal spectral
parameters `x : Fin M → K`, vertical spectral parameter `z₀`, bottom state `i`, and top state `k`
(ordered from row `0` at the bottom to row `M - 1` at the top). -/
def colTowerWeight {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K) :
    ∀ {M : ℕ}, (Fin M → Fin d) → (Fin M → Fin d) → (Fin M → K) → K → Fin d → Fin d → K
  | 0, _, _, _, _, i, k => if i = k then 1 else 0
  | _ + 1, a, b, x, z₀, i, k =>
    ∑ u : Fin d, w.weight (x 0) z₀ i (a 0) u (b 0) *
      colTowerWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ u k

/-- Definitional unfolding of `colTowerWeight`. -/
theorem colTowerWeight_def {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K) :
    @colTowerWeight d K _ w =
      @fun M a b x z₀ i k ↦
        match M with
        | 0 => if i = k then 1 else 0
        | _ + 1 =>
          ∑ u : Fin d, w.weight (x 0) z₀ i (a 0) u (b 0) *
            colTowerWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ u k := by
  funext M
  cases M <;> rfl

@[simp]
theorem colTowerWeight_zero {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K)
    (a b : Fin 0 → Fin d) (x : Fin 0 → K) (z₀ : K) (i k : Fin d) :
    colTowerWeight w a b x z₀ i k = if i = k then 1 else 0 := by
  rfl

@[simp]
theorem colTowerWeight_succ {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K) {M : ℕ}
    (a b : Fin (M + 1) → Fin d) (x : Fin (M + 1) → K) (z₀ : K) (i k : Fin d) :
    colTowerWeight w a b x z₀ i k =
      ∑ u : Fin d, w.weight (x 0) z₀ i (a 0) u (b 0) *
        colTowerWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ u k := by
  rfl

/-- Tail factorization of `colTowerWeight` splitting off the top row `Fin.last M`. -/
theorem colTowerWeight_snoc {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K) {M : ℕ}
    (a b : Fin (M + 1) → Fin d) (x : Fin (M + 1) → K) (z₀ : K) (i k : Fin d) :
    colTowerWeight w a b x z₀ i k =
      ∑ u : Fin d,
        colTowerWeight w (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (x ∘ Fin.castSucc) z₀ i u *
          w.weight (x (Fin.last M)) z₀ u (a (Fin.last M)) k (b (Fin.last M)) := by
  induction M generalizing i with
  | zero =>
    simp [Fin.last]
  | succ M ih =>
    rw [colTowerWeight_succ]
    have hstep :
        ∀ v : Fin d,
          w.weight (x 0) z₀ i (a 0) v (b 0) *
              colTowerWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ v k =
            ∑ u : Fin d,
              w.weight (x 0) z₀ i (a 0) v (b 0) *
                colTowerWeight w ((a ∘ Fin.succ) ∘ Fin.castSucc)
                  ((b ∘ Fin.succ) ∘ Fin.castSucc) ((x ∘ Fin.succ) ∘ Fin.castSucc) z₀ v u *
                w.weight (x (Fin.last (M + 1))) z₀ u (a (Fin.last (M + 1))) k
                  (b (Fin.last (M + 1))) := by
      intro v
      rw [ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Function.comp_apply, Fin.succ_last, mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_mul, colTowerWeight_succ]
    congr 1

/-- State-sum conservation for `colTowerWeight`. -/
theorem colTowerWeight_eq_zero_of_ne {d : ℕ} {K : Type*} [Semiring K] {w : VertexWeights d K}
    (hc : w.IsConserving) {M : ℕ} (a b : Fin M → Fin d) (x : Fin M → K) (z₀ : K)
    {i k : Fin d}
    (hne : (i : ℕ) + ∑ r : Fin M, (a r : ℕ) ≠ (k : ℕ) + ∑ r : Fin M, (b r : ℕ)) :
    colTowerWeight w a b x z₀ i k = 0 := by
  induction M generalizing i with
  | zero =>
    rw [colTowerWeight_zero, ite_eq_right_iff]
    intro hik
    exact absurd (by simp [hik] :
      (i : ℕ) + ∑ r : Fin 0, (a r : ℕ) = (k : ℕ) + ∑ r : Fin 0, (b r : ℕ)) hne
  | succ M ih =>
    rw [colTowerWeight_succ]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : (i : ℕ) + (a 0 : ℕ) = (u : ℕ) + (b 0 : ℕ)
    · have hne' :
          (u : ℕ) + ∑ r : Fin M, ((a ∘ Fin.succ) r : ℕ) ≠
            (k : ℕ) + ∑ r : Fin M, ((b ∘ Fin.succ) r : ℕ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hne
        simp only [Function.comp_apply] at hne ⊢
        omega
      rw [ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) hne', mul_zero]
    · rw [hc.eq_zero_of_ne hu, zero_mul]

private theorem colTowerWeight_const_eq_multiRowFinOp_one {d : ℕ} {K : Type*} [Semiring K]
    (w : VertexWeights d K) {M : ℕ} (b₀ : Fin d) (a : Fin M → Fin d) (x : Fin M → K)
    (z₀ : K) (i k : Fin d) :
    colTowerWeight w a (fun _ ↦ b₀) x z₀ i k =
      w.multiRowFinOp 1 b₀ a x (fun _ ↦ z₀) (fun _ ↦ i) (fun _ ↦ k) := by
  induction M generalizing i with
  | zero =>
    rw [colTowerWeight_zero, VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
    have hiff : i = k ↔ (fun _ : Fin 1 ↦ i) = (fun _ : Fin 1 ↦ k) :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ congr_fun h 0⟩
    by_cases hik : i = k <;> simp [hik, mt hiff.mpr]
  | succ M ih =>
    rw [colTowerWeight_succ, VertexWeights.multiRowFinOp_succ, Matrix.mul_apply]
    let heqv : (Fin 1 → Fin d) ≃ Fin d :=
      ⟨fun u ↦ u 0, fun u _ ↦ u, fun u ↦ funext fun r ↦ by fin_cases r; rfl, fun _ ↦ rfl⟩
    refine (Fintype.sum_equiv heqv _ _ fun u ↦ ?_).symm
    simp only [VertexWeights.rowOp_apply, VertexWeights.rowWeight_succ,
      VertexWeights.rowWeight_zero, mul_ite, mul_one, mul_zero]
    have hsum :
        (∑ c : Fin d, if c = b₀ then w.weight (x 0) z₀ i (a 0) (u 0) c else 0) =
          w.weight (x 0) z₀ i (a 0) (u 0) b₀ := by
      simp
    have hu : u = fun _ ↦ u 0 := funext fun r ↦ by fin_cases r; rfl
    rw [hsum]
    conv_lhs => rhs; rw [hu]
    rw [← ih (a ∘ Fin.succ) (x ∘ Fin.succ) (u 0)]
    rfl

private theorem sum_fin_succ_fun_aux {α : Type*} [Fintype α] {L : ℕ} {M : Type*}
    [AddCommMonoid M] (f : (Fin (L + 1) → α) → M) :
    (∑ m : Fin (L + 1) → α, f m) =
      ∑ m₀ : α, ∑ m' : Fin L → α, f (Fin.cons m₀ m') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (L + 1) ↦ α) _ _ fun _ ↦ rfl).symm

/-- Column-by-column factorization of `multiRowFinOp (L + 1)` splitting off column `0` on the
left. -/
theorem multiRowFinOp_col_succ {d : ℕ} {K : Type*} [CommSemiring K] (w : VertexWeights d K)
    {M L : ℕ} (b : Fin d) (a : Fin M → Fin d) (x : Fin M → K) (z : Fin (L + 1) → K)
    (bot top : Fin (L + 1) → Fin d) :
    w.multiRowFinOp (L + 1) b a x z bot top =
      ∑ c : Fin M → Fin d,
        colTowerWeight w a c x (z 0) (bot 0) (top 0) *
          w.multiRowFinOp L b c x (z ∘ Fin.succ) (bot ∘ Fin.succ) (top ∘ Fin.succ) := by
  induction M generalizing bot with
  | zero =>
    rw [VertexWeights.multiRowFinOp_zero, Matrix.one_apply, Fintype.sum_unique,
      colTowerWeight_zero, VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
    have hiff : bot = top ↔ bot 0 = top 0 ∧ bot ∘ Fin.succ = top ∘ Fin.succ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
        fun ⟨h0, hs⟩ ↦ funext (Fin.cases h0 fun k' ↦ congr_fun hs k')⟩
    by_cases hbt : bot = top
    · simp [hbt]
    · by_cases h0 : bot 0 = top 0
      · have hs : bot ∘ Fin.succ ≠ top ∘ Fin.succ := fun hs ↦ hbt (hiff.mpr ⟨h0, hs⟩)
        simp [hbt, hs]
      · simp [hbt, h0]
  | succ M ih =>
    rw [VertexWeights.multiRowFinOp_succ, Matrix.mul_apply, sum_fin_succ_fun_aux]
    have hinner :
        ∀ u₀ : Fin d,
          ∑ u' : Fin L → Fin d,
            w.rowOp (L + 1) (a 0) b (x 0) z bot (Fin.cons u₀ u') *
              w.multiRowFinOp (L + 1) b (a ∘ Fin.succ) (x ∘ Fin.succ) z
                (Fin.cons u₀ u') top =
          ∑ c₀ : Fin d, ∑ c' : Fin M → Fin d,
            w.weight (x 0) (z 0) (bot 0) (a 0) u₀ c₀ *
              colTowerWeight w (a ∘ Fin.succ) c' (x ∘ Fin.succ) (z 0) u₀ (top 0) *
              (∑ u' : Fin L → Fin d,
                w.rowWeight L c₀ b (x 0) (z ∘ Fin.succ) (bot ∘ Fin.succ) u' *
                  w.multiRowFinOp L b c' (x ∘ Fin.succ) (z ∘ Fin.succ) u'
                    (top ∘ Fin.succ)) := by
      intro u₀
      have hterm :
          ∀ u' : Fin L → Fin d,
            w.rowOp (L + 1) (a 0) b (x 0) z bot (Fin.cons u₀ u') *
              w.multiRowFinOp (L + 1) b (a ∘ Fin.succ) (x ∘ Fin.succ) z
                (Fin.cons u₀ u') top =
            ∑ c₀ : Fin d, ∑ c' : Fin M → Fin d,
              (w.weight (x 0) (z 0) (bot 0) (a 0) u₀ c₀ *
                colTowerWeight w (a ∘ Fin.succ) c' (x ∘ Fin.succ) (z 0) u₀ (top 0)) *
                (w.rowWeight L c₀ b (x 0) (z ∘ Fin.succ) (bot ∘ Fin.succ) u' *
                  w.multiRowFinOp L b c' (x ∘ Fin.succ) (z ∘ Fin.succ) u'
                    (top ∘ Fin.succ)) := by
        intro u'
        rw [VertexWeights.rowOp_apply, VertexWeights.rowWeight_succ]
        have hc0 : (Fin.cons u₀ u' : Fin (L + 1) → Fin d) 0 = u₀ := rfl
        have hcs : (Fin.cons u₀ u' : Fin (L + 1) → Fin d) ∘ Fin.succ = u' :=
          funext fun _ ↦ rfl
        rw [hc0, hcs, ih (a ∘ Fin.succ) (x ∘ Fin.succ) (Fin.cons u₀ u'), hc0, hcs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ by ac_rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c' _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hcomm :
        ∑ c₀ : Fin d, ∑ u₀ : Fin d, ∑ c' : Fin M → Fin d,
            w.weight (x 0) (z 0) (bot 0) (a 0) u₀ c₀ *
              colTowerWeight w (a ∘ Fin.succ) c' (x ∘ Fin.succ) (z 0) u₀ (top 0) *
              (∑ u' : Fin L → Fin d,
                w.rowWeight L c₀ b (x 0) (z ∘ Fin.succ) (bot ∘ Fin.succ) u' *
                  w.multiRowFinOp L b c' (x ∘ Fin.succ) (z ∘ Fin.succ) u'
                    (top ∘ Fin.succ)) =
          ∑ c₀ : Fin d, ∑ c' : Fin M → Fin d,
            colTowerWeight w a (Fin.cons c₀ c') x (z 0) (bot 0) (top 0) *
              w.multiRowFinOp L b (Fin.cons c₀ c') x (z ∘ Fin.succ) (bot ∘ Fin.succ)
                (top ∘ Fin.succ) := by
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [← Finset.sum_mul, colTowerWeight_succ, VertexWeights.multiRowFinOp_succ,
        Matrix.mul_apply]
      have hc0 : (Fin.cons c₀ c' : Fin (M + 1) → Fin d) 0 = c₀ := rfl
      have hcs : (Fin.cons c₀ c' : Fin (M + 1) → Fin d) ∘ Fin.succ = c' := funext fun _ ↦ rfl
      rw [hc0, hcs]
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ by rw [VertexWeights.rowOp_apply]
    rw [hcomm]
    exact (sum_fin_succ_fun_aux fun c : Fin (M + 1) → Fin d ↦
      colTowerWeight w a c x (z 0) (bot 0) (top 0) *
        w.multiRowFinOp L b c x (z ∘ Fin.succ) (bot ∘ Fin.succ) (top ∘ Fin.succ)).symm

section TowerFlip

variable {K : Type*} [Field K]

private theorem colTowerWeight_flip_zero {M : ℕ} {q z₀ : K} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (a b : Fin M → Fin 2) (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (hyz : ∀ r : Fin M, (y r)⁻¹ - z₀ ≠ 0) (i k : Fin 2) :
    colTowerWeight (sixVertexDotWeights q) a b (fun r ↦ (y r)⁻¹) z₀ i k =
      (-1 : K) ^ ((i : ℤ) - (k : ℤ)) * q ^ (∑ r : Fin M, (1 - (a r : ℕ))) *
        colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r))
          (fun r ↦ 1 - b (Fin.rev r)) (y ∘ Fin.rev) (q⁻¹ * z₀⁻¹) k i := by
  induction M generalizing i with
  | zero =>
    simp only [colTowerWeight_zero, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one]
    by_cases hik : i = k <;> simp [hik, Ne.symm]
  | succ M ih =>
    rw [colTowerWeight_succ, colTowerWeight_snoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hflip :=
      sixVertexDotWeights_flip hq (inv_ne_zero (hy 0)) hz₀ (hyz 0) i (a 0) u (b 0)
    rw [inv_inv] at hflip
    have ihu := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun r ↦ y r.succ) (fun r ↦ hy r.succ)
      (fun r ↦ hyz r.succ) u
    have hrev_a :
        (fun r : Fin M ↦ 1 - (a ∘ Fin.succ) (Fin.rev r)) =
          (fun r : Fin (M + 1) ↦ 1 - a (Fin.rev r)) ∘ Fin.castSucc :=
      funext fun r ↦ by simp [Fin.rev_castSucc]
    have hrev_b :
        (fun r : Fin M ↦ 1 - (b ∘ Fin.succ) (Fin.rev r)) =
          (fun r : Fin (M + 1) ↦ 1 - b (Fin.rev r)) ∘ Fin.castSucc :=
      funext fun r ↦ by simp [Fin.rev_castSucc]
    have hrev_y : (fun r : Fin M ↦ y r.succ) ∘ Fin.rev = (y ∘ Fin.rev) ∘ Fin.castSucc :=
      funext fun r ↦ by simp [Fin.rev_castSucc]
    rw [hrev_a, hrev_b, hrev_y] at ihu
    change (sixVertexDotWeights q).weight (y 0)⁻¹ z₀ i (a 0) u (b 0) *
        colTowerWeight (sixVertexDotWeights q) (a ∘ Fin.succ) (b ∘ Fin.succ)
          (fun r ↦ (y r.succ)⁻¹) z₀ u k = _
    rw [hflip, ihu]
    simp only [Function.comp_apply, Fin.rev_last M]
    have hsign :
        (-1 : K) ^ ((i : ℤ) - (u : ℤ)) * (-1 : K) ^ ((u : ℤ) - (k : ℤ)) =
          (-1 : K) ^ ((i : ℤ) - (k : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]; congr 1; omega
    have hqpow :
        q ^ (1 - (a 0 : ℕ)) * q ^ (∑ r : Fin M, (1 - (a r.succ : ℕ))) =
          q ^ (∑ r : Fin (M + 1), (1 - (a r : ℕ))) := by
      rw [← pow_add, Fin.sum_univ_succ]
    rw [← hsign, ← hqpow]
    ring

/-- Column-tower flip symmetry relating a single `M`-row column of dotted six-vertex weights at
`((y r)⁻¹, z₀)` to the vertically reversed column of stochastic six-vertex weights at
`(y r, q⁻¹ * z₀⁻¹)` with an arbitrary integer shift `m : ℕ`. -/
theorem sixVertexDot_tower_flip {M : ℕ} {q z₀ : K} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (m : ℕ) (a b : Fin M → Fin 2) (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (hyz : ∀ r : Fin M, (y r)⁻¹ - z₀ ≠ 0) (i k : Fin 2) :
    q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) *
        colTowerWeight (sixVertexDotWeights q) a b (fun r ↦ (y r)⁻¹) z₀ i k =
      (-1 : K) ^ ((i : ℤ) - (k : ℤ)) *
        q ^ ((m + 1) * ∑ r : Fin M, (1 - (b r : ℕ))) *
        q ^ (((m + 1 : ℕ) : ℤ) * ((i : ℤ) - (k : ℤ))) *
        colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r))
          (fun r ↦ 1 - b (Fin.rev r)) (y ∘ Fin.rev) (q⁻¹ * z₀⁻¹) k i := by
  by_cases hcons : (i : ℕ) + ∑ r : Fin M, (a r : ℕ) = (k : ℕ) + ∑ r : Fin M, (b r : ℕ)
  · rw [colTowerWeight_flip_zero hq hz₀ a b y hy hyz i k]
    have h1 :
        ∀ c : Fin M → Fin 2,
          ∑ r : Fin M, ((1 - (c r : ℕ) : ℕ) : ℤ) = (M : ℤ) - ∑ r : Fin M, (c r : ℤ) := by
      intro c
      have hpt : ∀ r : Fin M, ((1 - (c r : ℕ) : ℕ) : ℤ) = 1 - (c r : ℤ) := fun r ↦ by
        have := Nat.le_of_lt_succ (c r).isLt; omega
      rw [Finset.sum_congr rfl fun r _ ↦ hpt r, Finset.sum_sub_distrib]; simp
    have hconsZ : (i : ℤ) + ∑ r : Fin M, (a r : ℤ) = (k : ℤ) + ∑ r : Fin M, (b r : ℤ) := by
      exact_mod_cast hcons
    have hexp :
        ((m * ∑ r : Fin M, (1 - (a r : ℕ)) + ∑ r : Fin M, (1 - (a r : ℕ)) : ℕ) : ℤ) =
          (((m + 1) * ∑ r : Fin M, (1 - (b r : ℕ)) : ℕ) : ℤ) +
            ((m + 1 : ℕ) : ℤ) * ((i : ℤ) - (k : ℤ)) := by
      push_cast [Nat.add_mul, Nat.one_mul]; rw [h1 a, h1 b]; nlinarith
    have hqeq :
        q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) * q ^ (∑ r : Fin M, (1 - (a r : ℕ))) =
          q ^ ((m + 1) * ∑ r : Fin M, (1 - (b r : ℕ))) *
            q ^ (((m + 1 : ℕ) : ℤ) * ((i : ℤ) - (k : ℤ))) := by
      rw [← pow_add, ← zpow_natCast q, ← zpow_natCast q, ← zpow_add₀ hq, hexp]
    have hmul :
        q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) *
            ((-1 : K) ^ ((i : ℤ) - (k : ℤ)) * q ^ (∑ r : Fin M, (1 - (a r : ℕ))) *
              colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r))
                (fun r ↦ 1 - b (Fin.rev r)) (y ∘ Fin.rev) (q⁻¹ * z₀⁻¹) k i) =
          (-1 : K) ^ ((i : ℤ) - (k : ℤ)) *
            (q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) * q ^ (∑ r : Fin M, (1 - (a r : ℕ)))) *
            colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r))
              (fun r ↦ 1 - b (Fin.rev r)) (y ∘ Fin.rev) (q⁻¹ * z₀⁻¹) k i := by ring
    rw [hmul, hqeq]
    ring
  · have hsum1 :
        ∀ c : Fin M → Fin 2,
          ∑ r : Fin M, ((1 - c (Fin.rev r) : Fin 2) : ℕ) + ∑ r : Fin M, (c r : ℕ) = M := by
      intro c
      rw [← Equiv.sum_comp Fin.revPerm (fun r ↦ (c r : ℕ))]
      simp only [Fin.revPerm_apply, ← Finset.sum_add_distrib]
      have hpt : ∀ x : Fin 2, ((1 - x : Fin 2) : ℕ) + (x : ℕ) = 1 := by decide
      simp [hpt]
    have ha := hsum1 a; have hb := hsum1 b
    have hcons' :
        (k : ℕ) + ∑ r : Fin M, ((1 - a (Fin.rev r) : Fin 2) : ℕ) ≠
          (i : ℕ) + ∑ r : Fin M, ((1 - b (Fin.rev r) : Fin 2) : ℕ) := by omega
    rw [colTowerWeight_eq_zero_of_ne (sixVertexDotWeights_isConserving q) a b _ z₀ hcons,
      colTowerWeight_eq_zero_of_ne (sixVertexWeights_isConserving q) _ _ _ _ hcons',
      mul_zero, mul_zero]

private theorem fin2_sub_sub : ∀ x : Fin 2, 1 - (1 - x) = x := by decide

private theorem fin2RevEquiv_involutive {M : ℕ} (c : Fin M → Fin 2) :
    (fun r ↦ 1 - (fun r' ↦ 1 - c (Fin.rev r')) (Fin.rev r)) = c :=
  funext fun r ↦ by simp only [Fin.rev_rev, fin2_sub_sub]

private def fin2RevEquiv (M : ℕ) : (Fin M → Fin 2) ≃ (Fin M → Fin 2) where
  toFun c r := 1 - c (Fin.rev r)
  invFun c r := 1 - c (Fin.rev r)
  left_inv c := fin2RevEquiv_involutive c
  right_inv c := fin2RevEquiv_involutive c

private theorem multiRowFinOp_zero_cols (w : VertexWeights 2 K) {M : ℕ}
    (b : Fin 2) (a : Fin M → Fin 2) (x : Fin M → K) (z : Fin 0 → K)
    (bot top : Fin 0 → Fin 2) :
    w.multiRowFinOp 0 b a x z bot top = ∏ r : Fin M, (if a r = b then 1 else 0) := by
  induction M generalizing bot top with
  | zero =>
    rw [VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
    simp [Subsingleton.elim bot top]
  | succ M ih =>
    have hbot : bot = @default (Fin 0 → Fin 2) Unique.instInhabited := Subsingleton.elim _ _
    rw [hbot, VertexWeights.multiRowFinOp_succ, Matrix.mul_apply, Fintype.sum_unique,
      Fin.prod_univ_succ]
    simp only [VertexWeights.rowOp_apply, VertexWeights.rowWeight_zero]
    exact congrArg _
      (ih (a ∘ Fin.succ) (x ∘ Fin.succ) (@default (Fin 0 → Fin 2) Unique.instInhabited) top)

private theorem multiRowFin_flip_shifted {L M : ℕ} {q : K} (hq : q ≠ 0) (m : ℕ)
    (a : Fin M → Fin 2) (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (z : Fin (L + 1) → K) (hz : ∀ k : Fin (L + 1), z k ≠ 0)
    (hyz : ∀ (r : Fin M) (k : Fin (L + 1)), (y r)⁻¹ - z k ≠ 0)
    (bot top : Fin (L + 1) → Fin 2) :
    q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) *
        (sixVertexDotWeights q).multiRowFinOp (L + 1) 1 a (fun r ↦ (y r)⁻¹) z bot top =
      (-1 : K) ^ ((∑ k : Fin (L + 1), (bot k : ℤ)) - ∑ k : Fin (L + 1), (top k : ℤ)) *
        q ^ (∑ k : Fin (L + 1), (((m + 1 + (k : ℕ) : ℕ) : ℤ) * ((bot k : ℤ) - (top k : ℤ)))) *
        (sixVertexWeights q).multiRowFinOp (L + 1) 0 (fun r ↦ 1 - a (Fin.rev r))
          (y ∘ Fin.rev) (fun k ↦ q⁻¹ * (z k)⁻¹) top bot := by
  induction L generalizing m a with
  | zero =>
    have hbot : bot = fun _ ↦ bot 0 := funext fun k ↦ by fin_cases k; rfl
    have htop : top = fun _ ↦ top 0 := funext fun k ↦ by fin_cases k; rfl
    have hzfun : z = fun _ ↦ z 0 := funext fun k ↦ by fin_cases k; rfl
    have hqzfun : (fun k : Fin 1 ↦ q⁻¹ * (z k)⁻¹) = fun _ ↦ q⁻¹ * (z 0)⁻¹ :=
      funext fun k ↦ by fin_cases k; rfl
    conv_lhs => rw [hbot, htop, hzfun]
    conv_rhs => rw [hbot, htop, hqzfun]
    rw [← colTowerWeight_const_eq_multiRowFinOp_one (sixVertexDotWeights q) 1 a
      (fun r ↦ (y r)⁻¹) (z 0) (bot 0) (top 0)]
    have h1 : (fun r : Fin M ↦ (1 - (1 : Fin 2) : Fin 2)) = fun _ ↦ (0 : Fin 2) :=
      funext fun _ ↦ by simp
    have hflip :=
      sixVertexDot_tower_flip hq (hz 0) m a (fun _ ↦ 1) y hy (fun r ↦ hyz r 0) (bot 0) (top 0)
    have h1sum : ∑ r : Fin M, (1 - ((1 : Fin 2) : ℕ)) = 0 := by simp
    rw [h1sum, Nat.mul_zero, pow_zero, mul_one, h1] at hflip
    rw [hflip, colTowerWeight_const_eq_multiRowFinOp_one (sixVertexWeights q) 0]
    have hsum1 :
        ∑ k : Fin 1, (((m + 1 + (k : ℕ) : ℕ) : ℤ) * ((bot 0 : ℤ) - (top 0 : ℤ))) =
          ((m + 1 : ℕ) : ℤ) * ((bot 0 : ℤ) - (top 0 : ℤ)) := by simp
    have hsum2 : ∑ k : Fin 1, ((bot 0 : ℤ)) = (bot 0 : ℤ) := by simp
    have hsum3 : ∑ k : Fin 1, ((top 0 : ℤ)) = (top 0 : ℤ) := by simp
    rw [hsum1, hsum2, hsum3]
  | succ L ih =>
    rw [multiRowFinOp_col_succ, Finset.mul_sum]
    have hterm :
        ∀ c : Fin M → Fin 2,
          q ^ (m * ∑ r : Fin M, (1 - (a r : ℕ))) *
              (colTowerWeight (sixVertexDotWeights q) a c (fun r ↦ (y r)⁻¹) (z 0)
                  (bot 0) (top 0) *
                (sixVertexDotWeights q).multiRowFinOp (L + 1) 1 c (fun r ↦ (y r)⁻¹)
                  (z ∘ Fin.succ) (bot ∘ Fin.succ) (top ∘ Fin.succ)) =
            (-1 : K) ^
                ((∑ k : Fin (L + 2), (bot k : ℤ)) - ∑ k : Fin (L + 2), (top k : ℤ)) *
              q ^ (∑ k : Fin (L + 2),
                (((m + 1 + (k : ℕ) : ℕ) : ℤ) * ((bot k : ℤ) - (top k : ℤ)))) *
              (colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r))
                  (fin2RevEquiv M c) (y ∘ Fin.rev) (q⁻¹ * (z 0)⁻¹) (top 0) (bot 0) *
                (sixVertexWeights q).multiRowFinOp (L + 1) 0 (fin2RevEquiv M c) (y ∘ Fin.rev)
                  ((fun k ↦ q⁻¹ * (z k)⁻¹) ∘ Fin.succ) (top ∘ Fin.succ) (bot ∘ Fin.succ)) := by
      intro c
      have hcol :=
        sixVertexDot_tower_flip hq (hz 0) m a c y hy (fun r ↦ hyz r 0) (bot 0) (top 0)
      have hih :=
        ih (m + 1) c (z ∘ Fin.succ) (fun k ↦ hz k.succ) (fun r k ↦ hyz r k.succ)
          (bot ∘ Fin.succ) (top ∘ Fin.succ)
      have hsign :
          (-1 : K) ^ ((bot 0 : ℤ) - (top 0 : ℤ)) *
              (-1 : K) ^ ((∑ k : Fin (L + 1), ((bot ∘ Fin.succ) k : ℤ)) -
                ∑ k : Fin (L + 1), ((top ∘ Fin.succ) k : ℤ)) =
            (-1 : K) ^ ((∑ k : Fin (L + 2), (bot k : ℤ)) -
              ∑ k : Fin (L + 2), (top k : ℤ)) := by
        rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]; congr 1
        rw [Fin.sum_univ_succ (f := fun k ↦ (bot k : ℤ)),
          Fin.sum_univ_succ (f := fun k ↦ (top k : ℤ))]
        simp only [Function.comp_apply]; omega
      have hqpow :
          q ^ (((m + 1 : ℕ) : ℤ) * ((bot 0 : ℤ) - (top 0 : ℤ))) *
              q ^ (∑ k : Fin (L + 1),
                (((m + 1 + 1 + (k : ℕ) : ℕ) : ℤ) *
                  (((bot ∘ Fin.succ) k : ℤ) - ((top ∘ Fin.succ) k : ℤ)))) =
            q ^ (∑ k : Fin (L + 2),
              (((m + 1 + (k : ℕ) : ℕ) : ℤ) * ((bot k : ℤ) - (top k : ℤ)))) := by
        rw [← zpow_add₀ hq]; congr 1
        rw [Fin.sum_univ_succ (f := fun k : Fin (L + 2) ↦
          (((m + 1 + (k : ℕ) : ℕ) : ℤ) * ((bot k : ℤ) - (top k : ℤ))))]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : m + 1 + (k + 1 : ℕ) = m + 1 + 1 + (k : ℕ) := by omega
        rw [hk]; rfl
      have hceq : fin2RevEquiv M c = fun r ↦ 1 - c (Fin.rev r) := rfl
      have hcomp :
          (fun k : Fin (L + 1) ↦ q⁻¹ * ((z ∘ Fin.succ) k)⁻¹) =
            (fun k ↦ q⁻¹ * (z k)⁻¹) ∘ Fin.succ := rfl
      rw [← mul_assoc, hcol]
      have hreg :
          ∀ A B C D E : K,
            (A * B * C * D) * E = A * C * D * (B * E) := fun _ _ _ _ _ ↦ by ring
      rw [hreg, hih, hcomp, hceq, ← hsign, ← hqpow]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (fin2RevEquiv M) _
      (fun c' : Fin M → Fin 2 ↦
        colTowerWeight (sixVertexWeights q) (fun r ↦ 1 - a (Fin.rev r)) c' (y ∘ Fin.rev)
          (q⁻¹ * (z 0)⁻¹) (top 0) (bot 0) *
          (sixVertexWeights q).multiRowFinOp (L + 1) 0 c' (y ∘ Fin.rev)
            ((fun k ↦ q⁻¹ * (z k)⁻¹) ∘ Fin.succ) (top ∘ Fin.succ) (bot ∘ Fin.succ))
      fun _ ↦ rfl]
    exact (multiRowFinOp_col_succ (sixVertexWeights q) 0 (fun r ↦ 1 - a (Fin.rev r))
      (y ∘ Fin.rev) (fun k ↦ q⁻¹ * (z k)⁻¹) top bot).symm

/-- Finite-grid flip symmetry relating the dotted `M`-row `L`-column partition function with left
boundary `fun r ↦ 1 - J (Fin.rev r)`, right boundary `1`, spectral parameters `y⁻¹ ∘ Fin.rev` and
`z`, bottom `bot`, and top `top` to the stochastic six-vertex partition function with left boundary
`J`, right boundary `0`, spectral parameters `y` and `q⁻¹ * z⁻¹`, bottom `top`, and top `bot`. -/
theorem sixVertexDot_multiRowFin_flip {L M : ℕ} {q : K} (hq : q ≠ 0)
    (J : Fin M → Fin 2) (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (z : Fin L → K) (hz : ∀ k : Fin L, z k ≠ 0)
    (hyz : ∀ (r : Fin M) (k : Fin L), (y r)⁻¹ - z k ≠ 0)
    (bot top : Fin L → Fin 2) :
    (sixVertexDotWeights q).multiRowFinOp L 1 (fun r ↦ 1 - J (Fin.rev r))
        (fun r ↦ (y (Fin.rev r))⁻¹) z bot top =
      (-1 : K) ^ ((∑ k : Fin L, (bot k : ℤ)) - ∑ k : Fin L, (top k : ℤ)) *
        q ^ (∑ k : Fin L, (((k : ℕ) + 1 : ℕ) : ℤ) * ((bot k : ℤ) - (top k : ℤ))) *
        (sixVertexWeights q).multiRowFinOp L 0 J y (fun k ↦ q⁻¹ * (z k)⁻¹) top bot := by
  cases L with
  | zero =>
    rw [multiRowFinOp_zero_cols, multiRowFinOp_zero_cols]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, zpow_zero, mul_one, one_mul]
    rw [← Equiv.prod_comp Fin.revPerm (fun r ↦ if J r = 0 then (1 : K) else 0)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [Fin.revPerm_apply]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 (J r.rev) with h | h <;> simp [h]
  | succ L =>
    have hy' : ∀ r : Fin M, (y ∘ Fin.rev) r ≠ 0 := fun r ↦ hy (Fin.rev r)
    have hyz' : ∀ (r : Fin M) (k : Fin (L + 1)), ((y ∘ Fin.rev) r)⁻¹ - z k ≠ 0 :=
      fun r k ↦ hyz (Fin.rev r) k
    have h := multiRowFin_flip_shifted hq 0 (fun r ↦ 1 - J (Fin.rev r)) (y ∘ Fin.rev) hy'
      z hz hyz' bot top
    simp only [Nat.zero_mul, pow_zero, one_mul, zero_add] at h
    have hJ : (fun r : Fin M ↦ 1 - (1 - J (Fin.rev (Fin.rev r)))) = J :=
      fin2RevEquiv_involutive J
    have hyy : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun r ↦ by simp
    rw [hJ, hyy] at h
    simpa [add_comm] using h

private theorem sum_toFin_eq_weight {S : BoundedString 1} {L : ℕ} (hSL : S.supportBound ≤ L) :
    ∑ k : Fin L, ((S.toFin L k : ℕ) : ℤ) = (S.weight : ℤ) := by
  rw [BoundedString.weight_eq_sum_range hSL, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [BoundedString.toFin_apply_val]

private theorem sum_mul_toFin_eq_sum_support {S : BoundedString 1} {L : ℕ}
    (hSL : S.supportBound ≤ L) :
    ∑ k : Fin L, (((k : ℕ) + 1 : ℕ) : ℤ) * ((S.toFin L k : ℕ) : ℤ) =
      ((∑ k ∈ S.support, (k + 1) * S k : ℕ) : ℤ) := by
  have h1sum : ∑ k ∈ S.support, (k + 1) * S k = ∑ k ∈ Finset.range L, (k + 1) * S k := by
    refine Finset.sum_subset (BoundedString.support_subset_range hSL) fun k _ hk ↦ ?_
    have hk0 : S k = 0 := by
      by_contra hne
      exact hk ((BoundedString.mem_support_iff S k).mpr hne)
    rw [hk0, mul_zero]
  rw [h1sum, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [BoundedString.toFin_apply_val]

/-- Flip symmetry relating `sixVertexG` and `sixVertexGDot`:
`(q ^ (N * (N + 1) / 2))⁻¹ * sixVertexCS q S * sixVertexG q N y (q⁻¹ * z⁻¹) S =
  sixVertexGDot q N y⁻¹ z S`. -/
theorem sixVertexGDot_flip_sym {M : ℕ} {q : K} (hq : q ≠ 0) (N : ℕ)
    (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (z : ℕ → K) (hz : ∀ k : ℕ, z k ≠ 0)
    (hyz : ∀ (r : Fin M) (k : ℕ), (y r)⁻¹ - z k ≠ 0)
    (S : BoundedString 1) :
    (q ^ (N * (N + 1) / 2))⁻¹ * sixVertexCS q S *
        sixVertexG q N y (fun k ↦ q⁻¹ * (z k)⁻¹) S =
      sixVertexGDot q N (fun r ↦ (y r)⁻¹) z S := by
  by_cases hS : S.weight = N
  · let L : ℕ := max S.supportBound N
    have hSL : S.supportBound ≤ L := le_max_left _ _
    have hNL : N ≤ L := le_max_right _ _
    have hsb : (BoundedString.constPrefix 1 N 1 (le_refl 1)).supportBound ≤ L :=
      le_trans (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1)) hNL
    have hGDot := sixVertexGDot_eq_finite q N (fun r ↦ (y r)⁻¹) z (le_refl L)
    have hG := sixVertexG_eq_finite q N y (fun k ↦ q⁻¹ * (z k)⁻¹) (max_le hNL hSL)
    have hflip :=
      sixVertexDot_multiRowFin_flip hq (fun _ ↦ 0) y hy (fun k : Fin L ↦ z k)
        (fun k ↦ hz k) (fun r k ↦ hyz r k) (S.toFin L)
        ((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L)
    have h1 : (fun r : Fin M ↦ 1 - (0 : Fin 2)) = fun _ ↦ (1 : Fin 2) :=
      funext fun _ ↦ by simp
    have hrev : (fun r : Fin M ↦ (y r)⁻¹) ∘ Fin.rev = fun r : Fin M ↦ (y (Fin.rev r))⁻¹ := rfl
    rw [hGDot, hrev, ← h1, hflip, ← hG]
    have htopW :
        ∑ k : Fin L, (((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L k : ℕ) : ℤ) =
          (N : ℤ) := by
      rw [sum_toFin_eq_weight hsb, BoundedString.weight_constPrefix, mul_one]
    have hsign :
        (-1 : K) ^ ((∑ k : Fin L, ((S.toFin L k : ℕ) : ℤ)) -
            ∑ k : Fin L, (((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L k : ℕ) : ℤ)) =
          1 := by
      rw [sum_toFin_eq_weight hSL, htopW, hS, sub_self, zpow_zero]
    have hNsum :
        ∑ k : Fin L, (((k : ℕ) + 1 : ℕ) : ℤ) *
            (((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L k : ℕ) : ℤ) =
          ((N * (N + 1) / 2 : ℕ) : ℤ) := by
      rw [sum_mul_toFin_eq_sum_support hsb]
      congr 1
      have hsupp : (BoundedString.constPrefix 1 N 1 (le_refl 1)).support = Finset.range N := by
        ext k; simp [BoundedString.mem_support_iff]
      rw [hsupp, ← sum_range_add_one N]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    have hdiff :
        (∑ k : Fin L, (((k : ℕ) + 1 : ℕ) : ℤ) *
            (((S.toFin L k : ℕ) : ℤ) -
              (((BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin L k : ℕ) : ℤ))) =
          ((∑ k ∈ S.support, (k + 1) * S k : ℕ) : ℤ) - ((N * (N + 1) / 2 : ℕ) : ℤ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_toFin_eq_sum_support hSL, hNsum]
    rw [hsign, one_mul, hdiff, zpow_sub₀ hq, zpow_natCast, zpow_natCast, sixVertexCS_eq_pow]
    ring
  · rw [sixVertexG_eq_zero_of_weight_ne q N y (fun k ↦ q⁻¹ * (z k)⁻¹) hS,
      sixVertexGDot_eq_zero_of_weight_ne q N (fun r ↦ (y r)⁻¹) z hS, mul_zero]

/-- Flip symmetry relating `sixVertexFDotI` and `sixVertexFI`:
`sixVertexFDotI q J y⁻¹ z S =
  (-1) ^ S.weight * sixVertexCS q S * sixVertexFI q J y (q⁻¹ * z⁻¹) S`. -/
theorem sixVertexFDotI_flip_sym {M : ℕ} {q : K} (hq : q ≠ 0) (J : Fin M → Fin 2)
    (y : Fin M → K) (hy : ∀ r : Fin M, y r ≠ 0)
    (z : ℕ → K) (hz : ∀ k : ℕ, z k ≠ 0)
    (hyz : ∀ (r : Fin M) (k : ℕ), (y r)⁻¹ - z k ≠ 0)
    (S : BoundedString 1) :
    sixVertexFDotI q J (fun r ↦ (y r)⁻¹) z S =
      (-1 : K) ^ S.weight * sixVertexCS q S *
        sixVertexFI q J y (fun k ↦ q⁻¹ * (z k)⁻¹) S := by
  let L : ℕ := S.supportBound
  have hSL : S.supportBound ≤ L := le_refl L
  have hFDot := sixVertexFDotI_eq_finite q J (fun r ↦ (y r)⁻¹) z hSL
  have hF := sixVertexFI_eq_finite q J y (fun k ↦ q⁻¹ * (z k)⁻¹) hSL
  have hflip :=
    sixVertexDot_multiRowFin_flip hq J y hy (fun k : Fin L ↦ z k)
      (fun k ↦ hz k) (fun r k ↦ hyz r k) (S.toFin L) ((0 : BoundedString 1).toFin L)
  have hrev1 : ((fun r ↦ 1 - J r) ∘ Fin.rev) = fun r ↦ 1 - J (Fin.rev r) := rfl
  have hrev2 : (fun r : Fin M ↦ (y r)⁻¹) ∘ Fin.rev = fun r ↦ (y (Fin.rev r))⁻¹ := rfl
  rw [hFDot, hrev1, hrev2, hflip, ← hF]
  have htopW : ∑ k : Fin L, (((0 : BoundedString 1).toFin L k : ℕ) : ℤ) = 0 := by simp
  have hsign :
      (-1 : K) ^ ((∑ k : Fin L, ((S.toFin L k : ℕ) : ℤ)) -
          ∑ k : Fin L, (((0 : BoundedString 1).toFin L k : ℕ) : ℤ)) =
        (-1 : K) ^ S.weight := by
    rw [sum_toFin_eq_weight hSL, htopW, sub_zero, zpow_natCast]
  have hqsum :
      ∑ k : Fin L, (((k : ℕ) + 1 : ℕ) : ℤ) *
          (((S.toFin L k : ℕ) : ℤ) - (((0 : BoundedString 1).toFin L k : ℕ) : ℤ)) =
        ((∑ k ∈ S.support, (k + 1) * S k : ℕ) : ℤ) := by
    have h0 : ∀ k : Fin L, (((0 : BoundedString 1).toFin L k : ℕ) : ℤ) = 0 := fun k ↦ by simp
    simp_rw [h0, sub_zero]
    exact sum_mul_toFin_eq_sum_support hSL
  rw [hsign, hqsum, zpow_natCast, sixVertexCS_eq_pow]

end TowerFlip

end FlipSymmetry

/-! ### 6. Concrete rational witnesses -/

section Witnesses

/-- Concrete rational evaluation witness for `sixVertexF` and `sixVertexCS` at `q = 1/2`. -/
theorem sixVertexF_rat_witness :
    let q : ℚ := 1 / 2
    let x : Fin 1 → ℚ := fun _ ↦ 3
    let z : ℕ → ℚ := fun k ↦ (k + 1 : ℚ)
    let S := BoundedString.single 1 1 1 (le_refl 1)
    sixVertexF q x z S = 2 / 5 ∧ sixVertexCS q S = 1 / 4 := by
  dsimp only
  constructor
  · rw [sixVertexF_single]
    simp only [Finset.prod_range_one]
    norm_num
  · rw [sixVertexCS_single]
    norm_num

/-- Concrete rational witness verifying both `sixVertexGDot_flip_sym` and `sixVertexFDotI_flip_sym`
at non-degenerate parameters `q = 1/2`, `y = ![2]`, `z k = 1 / (k + 3)`. -/
theorem sixVertexFlip_rat_witness :
    let q : ℚ := 1 / 2
    let y : Fin 1 → ℚ := fun _ ↦ 2
    let z : ℕ → ℚ := fun k ↦ 1 / (k + 3 : ℚ)
    let S := BoundedString.single 1 0 1 (le_refl 1)
    (q ^ (1 * (1 + 1) / 2))⁻¹ * sixVertexCS q S *
        sixVertexG q 1 y (fun k ↦ q⁻¹ * (z k)⁻¹) S =
      sixVertexGDot q 1 (fun r ↦ (y r)⁻¹) z S ∧
    sixVertexFDotI q (fun _ ↦ 1) (fun r ↦ (y r)⁻¹) z S =
      (-1 : ℚ) ^ S.weight * sixVertexCS q S *
        sixVertexFI q (fun _ ↦ 1) y (fun k ↦ q⁻¹ * (z k)⁻¹) S := by
  dsimp only
  have hyz : ∀ (r : Fin 1) (k : ℕ), (2 : ℚ)⁻¹ - 1 / (k + 3 : ℚ) ≠ 0 := by
    intro _ k
    have hk : (0 : ℚ) < k + 3 := by positivity
    have hne : (2 : ℚ) ≠ k + 3 := by
      intro h
      have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      linarith
    intro h
    have hinv : (2 : ℚ)⁻¹ = (k + 3 : ℚ)⁻¹ := by simpa [one_div] using sub_eq_zero.mp h
    exact hne (inv_injective hinv)
  refine ⟨?_, ?_⟩
  · exact sixVertexGDot_flip_sym (by norm_num) 1 (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun k ↦ 1 / (k + 3 : ℚ)) (fun k ↦ by positivity) hyz _
  · exact sixVertexFDotI_flip_sym (by norm_num) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun k ↦ 1 / (k + 3 : ℚ)) (fun k ↦ by positivity) hyz _

end Witnesses

end Combinatorics
