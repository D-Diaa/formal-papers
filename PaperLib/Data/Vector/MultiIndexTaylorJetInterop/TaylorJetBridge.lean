module

public import PaperLib.Data.Array.MultiIndexBoustroInterop.BoustrophedonRankBridge
public import PaperLib.Data.Fin.GradedMultiIndex
public import PaperLib.Data.Finset.MultiIndexTaylor

import PaperLib.Data.Nat.BoustrophedonPairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interoperability Bridge: Graded Multi-Index Taylor Basis Vectors, Truncation, and Boustrophedon
Jets

This module transports the lexicographic and graded-lexicographic multivariate Taylor basis
vectors (`MultiIndex.taylorBasis`, `MultiIndex.taylorBasisExt`, `MultiIndex.contDiff_taylorBasis`,
`MultiIndex.measurable_taylorBasis` from `PaperLib.Data.Finset.MultiIndexTaylor`) onto graded
`EuclideanSpace` and `Vector` layouts indexed by `MultiIndex.DegreeEqIndex`,
`MultiIndex.colexEqRank`, `MultiIndex.gradedDegreeLeRank`, and boustrophedon diagonal shells from
`PaperLib.Data.Array.MultiIndexBoustroInterop.BoustrophedonRankBridge`.

## Main results

1. **Homogeneous scaling and normalized factorial multiplication**:
   `PaperLib.Data.MultiIndexTaylorSiloInterop.taylorBasis_homogeneousScaling_simp` expresses
   `MultiIndex.taylorBasis p (t • ν)` via the diagonal degree-scaling linear map
   `PaperLib.Data.MultiIndexTaylorSiloInterop.degreeScalingOp` (with exact-degree slice scaling
   `gradedTaylorSlice d k (t • ν) = (t ^ k) • gradedTaylorSlice d k ν`), and
   `PaperLib.Data.MultiIndexTaylorSiloInterop.taylorBasis_mul_binomMultiIndex_simp` proves the
   binomial factorial multiplication identity
   $e_\alpha(\nu) e_\beta(\nu) = \binom{\alpha+\beta}{\alpha} e_{\alpha+\beta}(\nu)$.
2. **Graded exact-degree and bounded-degree Taylor `Vector` / `EuclideanSpace` layouts**:
   Constructs `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedTaylorSlice`,
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedTaylorSliceVector`,
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedColexTaylorJet`, and
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedColexTaylorJetVector`, transferring
   $C^n$-smoothness, continuity, Borel measurability, $\ell_2$ norm bounds, and hockey-stick
   slice offsets.
3. **Jet truncation projections and isometric transport**:
   Constructs the prefix jet truncation linear map
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedTaylorJetTrunc` (and `Vector` truncation
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedTaylorJetTruncVector`) and the isometric
   linear equivalence `PaperLib.Data.MultiIndexTaylorSiloInterop.taylorBasisToGradedEquiv`
   identifying `MultiIndex.taylorBasis p ν` with `gradedColexTaylorJet d p ν`.
4. **Linear independence and `(n=2, d=2)` 6-element boustrophedon jet checks**:
   Proves `PaperLib.Data.MultiIndexTaylorSiloInterop.taylorBasis_degreeLe_linearIndependent`
   (and its graded/boustrophedon counterparts) via multivariate polynomial functional
   extensionality, and internally verifies (via private witnesses) the exact 6-element
   boustrophedon quadratic jet `[1, ν₁, ν₀, ν₀²/2, ν₀ ν₁, ν₁²/2]`, its linear independence,
   unit-sphere norm bound, truncation, and odd-shell parity/pointwise separation properties.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Data.MultiIndexTaylorSiloInterop

open Finset
open scoped ContDiff ENNReal

/-! ### Section 1: Normalized Taylor monomial coordinates, scaling, and binomial product -/

section ScalingAndMultiplication

/-- Normalized Taylor monomial coordinate $e_\alpha(\nu) := \nu^\alpha / \alpha!$ on
`Fin d → ℝ`. -/
noncomputable def taylorMonomialCoord {d : ℕ} (ν : Fin d → ℝ) (α : MultiIndex d) : ℝ :=
  MultiIndex.monomial ν α / (α.factorial : ℝ)

/-- Defining formula for `taylorMonomialCoord`. -/
theorem taylorMonomialCoord_def {d : ℕ} (ν : Fin d → ℝ) (α : MultiIndex d) :
    taylorMonomialCoord ν α = MultiIndex.monomial ν α / (α.factorial : ℝ) := by
  rfl

/-- At multi-index `0`, `taylorMonomialCoord ν 0 = 1`. -/
@[simp, grind =]
theorem taylorMonomialCoord_zero_right {d : ℕ} (ν : Fin d → ℝ) :
    taylorMonomialCoord ν 0 = 1 := by
  simp [taylorMonomialCoord_def]

/-- At the zero vector `0 : Fin d → ℝ`, `taylorMonomialCoord 0 α` equals `1` if `α = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem taylorMonomialCoord_zero_left {d : ℕ} (α : MultiIndex d) :
    taylorMonomialCoord (0 : Fin d → ℝ) α = if α = 0 then 1 else 0 := by
  rw [taylorMonomialCoord_def, MultiIndex.monomial_zero_left]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Homogeneous scaling of normalized Taylor monomial coordinates:
`taylorMonomialCoord (t • ν) α = t ^ α.degree * taylorMonomialCoord ν α`. -/
@[simp, grind =]
theorem taylorMonomialCoord_smul {d : ℕ} (t : ℝ) (ν : Fin d → ℝ) (α : MultiIndex d) :
    taylorMonomialCoord (t • ν) α = t ^ α.degree * taylorMonomialCoord ν α := by
  rw [taylorMonomialCoord_def, taylorMonomialCoord_def, MultiIndex.monomial_smul, mul_div_assoc]

/-- Normalized factorial multiplication law:
`taylorMonomialCoord ν α * taylorMonomialCoord ν β` equals
`((α + β).choose α : ℝ) * taylorMonomialCoord ν (α + β)`. -/
@[simp, grind =]
theorem taylorMonomialCoord_mul {d : ℕ} (ν : Fin d → ℝ) (α β : MultiIndex d) :
    taylorMonomialCoord ν α * taylorMonomialCoord ν β =
      ((α + β).choose α : ℝ) * taylorMonomialCoord ν (α + β) := by
  have hle : α ≤ α + β := fun i ↦ Nat.le_add_right _ _
  have hsub : α + β - α = β := by
    ext i
    exact Nat.add_sub_cancel_left (α i) (β i)
  have hbinom : ((α + β).choose α : ℝ) =
      ((α + β).factorial : ℝ) / ((α.factorial : ℝ) * (β.factorial : ℝ)) := by
    simpa [hsub] using MultiIndex.cast_choose_eq_div (𝕜 := ℝ) hle
  have hα : (α.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero α
  have hβ : (β.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero β
  have hαβ : ((α + β).factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero (α + β)
  rw [taylorMonomialCoord_def, taylorMonomialCoord_def, taylorMonomialCoord_def, hbinom,
    MultiIndex.monomial_add_right]
  field_simp

/-- Global $C^n$-smoothness of `ν ↦ taylorMonomialCoord ν.ofLp α` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_taylorMonomialCoord {d : ℕ} (α : MultiIndex d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin d) ↦ taylorMonomialCoord ν.ofLp α) := by
  have heq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ taylorMonomialCoord ν.ofLp α) =
      fun ν ↦ MultiIndex.monomial ν.ofLp α / (α.factorial : ℝ) :=
    funext fun ν ↦ taylorMonomialCoord_def ν.ofLp α
  rw [heq]
  exact (MultiIndex.contDiff_monomial_euclideanSpace α).div_const _

/-- Linear diagonal operator scaling each lexicographic Taylor basis coordinate `m` by
`t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree`. -/
noncomputable def degreeScalingOp (d p : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) where
  toFun v := WithLp.toLp 2 fun m ↦ t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree * v m
  map_add' u v := by
    ext m
    simp [mul_add]
  map_smul' c v := by
    ext m
    simp [mul_left_comm]

/-- Defining formula for `degreeScalingOp`. -/
theorem degreeScalingOp_def (d p : ℕ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (d + p) p))) :
    degreeScalingOp d p t v =
      WithLp.toLp 2 fun m ↦ t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree * v m := by
  rfl

/-- Coordinate evaluation of `degreeScalingOp`. -/
@[simp, grind =]
theorem degreeScalingOp_apply (d p : ℕ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (d + p) p))) (m : Fin (Nat.choose (d + p) p)) :
    degreeScalingOp d p t v m = t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree * v m := by
  rfl

/-- `degreeScalingOp d p 1` is the identity operator. -/
@[simp, grind =]
theorem degreeScalingOp_one (d p : ℕ) : degreeScalingOp d p 1 = LinearMap.id := by
  ext v m
  simp

/-- Multiplicativity of `degreeScalingOp` in the scalar parameter `t`. -/
theorem degreeScalingOp_mul (d p : ℕ) (s t : ℝ) :
    degreeScalingOp d p (s * t) = (degreeScalingOp d p s).comp (degreeScalingOp d p t) := by
  ext v m
  simp [mul_pow, mul_assoc]

/-- Homogeneous scaling of `MultiIndex.taylorBasis p`:
`MultiIndex.taylorBasis p (t • ν) = degreeScalingOp d p t (MultiIndex.taylorBasis p ν)`. -/
@[simp, grind =]
theorem taylorBasis_homogeneousScaling_simp {d p : ℕ} (t : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    MultiIndex.taylorBasis p (t • ν) = degreeScalingOp d p t (MultiIndex.taylorBasis p ν) := by
  ext m
  simp [mul_div_assoc]

/-- Coordinatewise homogeneous scaling formula for `MultiIndex.taylorBasis p`, multiplying
coordinate `m` by `t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree`. -/
theorem taylorBasis_smul_apply {d p : ℕ} (t : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (m : Fin (Nat.choose (d + p) p)) :
    MultiIndex.taylorBasis p (t • ν) m =
      t ^ (MultiIndex.equivLexDegreeLe d p m).1.degree * MultiIndex.taylorBasis p ν m := by
  rw [taylorBasis_homogeneousScaling_simp, degreeScalingOp_apply]

/-- Linear diagonal operator scaling each graded-lexicographic Taylor basis coordinate `i` by
`t ^ (MultiIndex.equivGrlexDegreeLe d m i).1.degree`. -/
noncomputable def degreeScalingExtOp (d m : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + m) m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Nat.choose (d + m) m)) where
  toFun v := WithLp.toLp 2 fun i ↦ t ^ (MultiIndex.equivGrlexDegreeLe d m i).1.degree * v i
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]

/-- Defining formula for `degreeScalingExtOp`. -/
theorem degreeScalingExtOp_def (d m : ℕ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (d + m) m))) :
    degreeScalingExtOp d m t v =
      WithLp.toLp 2 fun i ↦ t ^ (MultiIndex.equivGrlexDegreeLe d m i).1.degree * v i := by
  rfl

/-- Coordinate evaluation of `degreeScalingExtOp`. -/
@[simp, grind =]
theorem degreeScalingExtOp_apply (d m : ℕ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (d + m) m))) (i : Fin (Nat.choose (d + m) m)) :
    degreeScalingExtOp d m t v i = t ^ (MultiIndex.equivGrlexDegreeLe d m i).1.degree * v i := by
  rfl

/-- Homogeneous scaling of `MultiIndex.taylorBasisExt m`. -/
@[simp, grind =]
theorem taylorBasisExt_homogeneousScaling_simp {d m : ℕ} (t : ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) :
    MultiIndex.taylorBasisExt m (t • ν) =
      degreeScalingExtOp d m t (MultiIndex.taylorBasisExt m ν) := by
  ext i
  simp [mul_div_assoc]

/-- Coordinatewise homogeneous scaling formula for `MultiIndex.taylorBasisExt m`. -/
theorem taylorBasisExt_smul_apply {d m : ℕ} (t : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (i : Fin (Nat.choose (d + m) m)) :
    MultiIndex.taylorBasisExt m (t • ν) i =
      t ^ (MultiIndex.equivGrlexDegreeLe d m i).1.degree * MultiIndex.taylorBasisExt m ν i := by
  rw [taylorBasisExt_homogeneousScaling_simp, degreeScalingExtOp_apply]

/-- Coordinate of `MultiIndex.taylorBasis p ν` indexed directly by a bounded-degree multi-index
`α : MultiIndex.DegreeLeIndex d p`. -/
noncomputable def taylorBasisCoord {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex.DegreeLeIndex d p) : ℝ :=
  MultiIndex.taylorBasis p ν
    (MultiIndex.lexIndexOf α.1 (MultiIndex.mem_degreeLeFinset_iff.mp α.2))

/-- Defining formula for `taylorBasisCoord`. -/
theorem taylorBasisCoord_def {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex.DegreeLeIndex d p) :
    taylorBasisCoord p ν α =
      MultiIndex.taylorBasis p ν
        (MultiIndex.lexIndexOf α.1 (MultiIndex.mem_degreeLeFinset_iff.mp α.2)) := by
  rfl

/-- Identifying `taylorBasisCoord p ν α` with `taylorMonomialCoord ν.ofLp α.1`. -/
theorem taylorBasisCoord_eq_taylorMonomialCoord {d : ℕ} (p : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex.DegreeLeIndex d p) :
    taylorBasisCoord p ν α = taylorMonomialCoord ν.ofLp α.1 := by
  rw [taylorBasisCoord_def, MultiIndex.taylorBasis_apply, MultiIndex.equivLexDegreeLe_lexIndexOf,
    taylorMonomialCoord_def]

/-- Normalized factorial multiplication for bounded-degree Taylor basis coordinates:
`taylorBasisCoord p ν α * taylorBasisCoord q ν β` equals
`((α.1 + β.1).choose α.1 : ℝ) * taylorBasisCoord (p + q) ν (α + β)`. -/
@[simp, grind =]
theorem taylorBasis_mul_binomMultiIndex_simp {d p q : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex.DegreeLeIndex d p) (β : MultiIndex.DegreeLeIndex d q) :
    taylorBasisCoord p ν α * taylorBasisCoord q ν β =
      ((α.1 + β.1).choose α.1 : ℝ) *
        taylorBasisCoord (p + q) ν
          ⟨α.1 + β.1, MultiIndex.mem_degreeLeFinset_iff.mpr
            ((MultiIndex.degree_add α.1 β.1).trans_le
              (Nat.add_le_add (MultiIndex.mem_degreeLeFinset_iff.mp α.2)
                (MultiIndex.mem_degreeLeFinset_iff.mp β.2)))⟩ := by
  rw [taylorBasisCoord_eq_taylorMonomialCoord, taylorBasisCoord_eq_taylorMonomialCoord,
    taylorBasisCoord_eq_taylorMonomialCoord, taylorMonomialCoord_mul]

/-- Unwrapped `MultiIndex.taylorBasis` multiplication identity via `MultiIndex.lexIndexOf`. -/
theorem taylorBasis_lexIndexOf_mul_eq {d p q : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex.DegreeLeIndex d p) (β : MultiIndex.DegreeLeIndex d q) :
    MultiIndex.taylorBasis p ν
        (MultiIndex.lexIndexOf α.1 (MultiIndex.mem_degreeLeFinset_iff.mp α.2)) *
      MultiIndex.taylorBasis q ν
        (MultiIndex.lexIndexOf β.1 (MultiIndex.mem_degreeLeFinset_iff.mp β.2)) =
      ((α.1 + β.1).choose α.1 : ℝ) *
        MultiIndex.taylorBasis (p + q) ν
          (MultiIndex.lexIndexOf (α.1 + β.1)
            ((MultiIndex.degree_add α.1 β.1).trans_le
              (Nat.add_le_add (MultiIndex.mem_degreeLeFinset_iff.mp α.2)
                (MultiIndex.mem_degreeLeFinset_iff.mp β.2)))) :=
  taylorBasis_mul_binomMultiIndex_simp ν α β

end ScalingAndMultiplication

/-! ### Section 2: Exact-degree homogeneous Taylor slices and graded `Vector` layouts -/

section GradedVectorLayouts

/-- Exact-degree-`k` homogeneous Taylor slice vector on `EuclideanSpace ℝ (Fin d)`, ordered
colexicographically along `MultiIndex.colexEqUnrank d k`. -/
noncomputable def gradedTaylorSlice (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + k - 1) k)) :=
  WithLp.toLp 2 fun i ↦ taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1

/-- Defining formula for `gradedTaylorSlice`. -/
theorem gradedTaylorSlice_def (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedTaylorSlice d k ν =
      WithLp.toLp 2 fun i ↦ taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1 := by
  rfl

/-- Coordinate evaluation of `gradedTaylorSlice`. -/
@[simp, grind =]
theorem gradedTaylorSlice_apply (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (i : Fin (Nat.choose (d + k - 1) k)) :
    gradedTaylorSlice d k ν i = taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1 := by
  rfl

/-- Homogeneous scaling of the exact-degree-`k` slice:
`gradedTaylorSlice d k (t • ν) = (t ^ k) • gradedTaylorSlice d k ν`. -/
@[simp, grind =]
theorem gradedTaylorSlice_smul {d k : ℕ} (t : ℝ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedTaylorSlice d k (t • ν) = (t ^ k) • gradedTaylorSlice d k ν := by
  ext i
  have hdeg : (MultiIndex.colexEqUnrank d k i).1.degree = k :=
    MultiIndex.mem_degreeEqFinset_iff.mp (MultiIndex.colexEqUnrank d k i).2
  simp [hdeg]

/-- For positive degree `0 < k`, `gradedTaylorSlice d k 0 = 0`. -/
theorem gradedTaylorSlice_zero_of_pos {d k : ℕ} (hk : 0 < k) :
    gradedTaylorSlice d k (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  have hdeg : (MultiIndex.colexEqUnrank d k i).1.degree = k :=
    MultiIndex.mem_degreeEqFinset_iff.mp (MultiIndex.colexEqUnrank d k i).2
  have hne : (MultiIndex.colexEqUnrank d k i).1 ≠ 0 := by
    intro h0
    rw [h0, MultiIndex.degree_zero] at hdeg
    omega
  simp [hne]

/-- Multiplication of exact-degree Taylor slice entries lands in the `(k₁ + k₂)`-degree slice
scaled by `((α.1 + β.1).choose α.1 : ℝ)`. -/
theorem gradedTaylorSlice_mul_binom {d k₁ k₂ : ℕ} (ν : EuclideanSpace ℝ (Fin d))
    (i : Fin (Nat.choose (d + k₁ - 1) k₁)) (j : Fin (Nat.choose (d + k₂ - 1) k₂)) :
    let α := MultiIndex.colexEqUnrank d k₁ i
    let β := MultiIndex.colexEqUnrank d k₂ j
    have hsum : α.1 + β.1 ∈ MultiIndex.degreeEqFinset d (k₁ + k₂) := by
      rw [MultiIndex.mem_degreeEqFinset_iff, MultiIndex.degree_add,
        MultiIndex.mem_degreeEqFinset_iff.mp α.2, MultiIndex.mem_degreeEqFinset_iff.mp β.2]
    gradedTaylorSlice d k₁ ν i * gradedTaylorSlice d k₂ ν j =
      ((α.1 + β.1).choose α.1 : ℝ) *
        gradedTaylorSlice d (k₁ + k₂) ν (MultiIndex.colexEqRank ⟨α.1 + β.1, hsum⟩) := by
  intro α β hsum
  rw [gradedTaylorSlice_apply, gradedTaylorSlice_apply, gradedTaylorSlice_apply,
    MultiIndex.colexEqUnrank_colexEqRank]
  exact taylorMonomialCoord_mul ν.ofLp α.1 β.1

/-- Global $C^n$-smoothness of `gradedTaylorSlice d k`. -/
theorem contDiff_gradedTaylorSlice (d k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gradedTaylorSlice d k) := by
  have heq : gradedTaylorSlice d k = fun ν ↦ WithLp.toLp 2 fun i ↦
      taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1 :=
    funext (gradedTaylorSlice_def d k)
  rw [heq]
  have hpi : ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin d) ↦ fun i ↦
      taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1) :=
    contDiff_pi.mpr fun i ↦ contDiff_taylorMonomialCoord (MultiIndex.colexEqUnrank d k i).1
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (Nat.choose (d + k - 1) k) ↦ ℝ)).symm.contDiff.comp hpi

/-- Continuity of `gradedTaylorSlice d k`. -/
theorem continuous_gradedTaylorSlice (d k : ℕ) : Continuous (gradedTaylorSlice d k) :=
  (contDiff_gradedTaylorSlice d k (n := 0)).continuous

/-- Borel measurability of `gradedTaylorSlice d k`. -/
theorem measurable_gradedTaylorSlice (d k : ℕ) : Measurable (gradedTaylorSlice d k) :=
  (continuous_gradedTaylorSlice d k).measurable

/-- Concrete fixed-length `Vector` layout for the exact-degree-`k` Taylor slice. -/
noncomputable def gradedTaylorSliceVector (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    Vector ℝ (Nat.choose (d + k - 1) k) :=
  Vector.ofFn (fun i ↦ gradedTaylorSlice d k ν i)

/-- Defining formula for `gradedTaylorSliceVector`. -/
theorem gradedTaylorSliceVector_def (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedTaylorSliceVector d k ν = Vector.ofFn (fun i ↦ gradedTaylorSlice d k ν i) := by
  rfl

/-- Element lookup in `gradedTaylorSliceVector`. -/
@[simp, grind =]
theorem getElem_gradedTaylorSliceVector (d k : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (i : ℕ) (hi : i < Nat.choose (d + k - 1) k) :
    (gradedTaylorSliceVector d k ν)[i]'hi = gradedTaylorSlice d k ν ⟨i, hi⟩ := by
  rw [gradedTaylorSliceVector_def, Vector.getElem_ofFn]

/-- Bounded-degree Taylor jet vector in graded colexicographical order up to total degree `l`. -/
noncomputable def gradedColexTaylorJet (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Nat.choose (l + d) d)) :=
  WithLp.toLp 2 fun i ↦ taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1

/-- Defining formula for `gradedColexTaylorJet`. -/
theorem gradedColexTaylorJet_def (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedColexTaylorJet d l ν = WithLp.toLp 2 fun i ↦
      taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1 := by
  rfl

/-- Coordinate evaluation of `gradedColexTaylorJet`. -/
@[simp, grind =]
theorem gradedColexTaylorJet_apply (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (i : Fin (Nat.choose (l + d) d)) :
    gradedColexTaylorJet d l ν i =
      taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1 := by
  rfl

/-- The `0`-th coordinate of `gradedColexTaylorJet d l ν` equals `1`. -/
@[grind =]
theorem gradedColexTaylorJet_apply_zero (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedColexTaylorJet d l ν ⟨0, Nat.choose_pos (Nat.le_add_left d l)⟩ = 1 := by
  have h0 : (MultiIndex.gradedDegreeLeUnrank d l
      ⟨0, Nat.choose_pos (Nat.le_add_left d l)⟩).1 = 0 := by
    let z : MultiIndex.DegreeLeIndex d l := ⟨0, MultiIndex.zero_mem_degreeLeFinset d l⟩
    have hr : (MultiIndex.gradedDegreeLeRank z).val = 0 := by
      rw [MultiIndex.val_gradedDegreeLeRank]
      have hdeg0 : z.1.degree = 0 := MultiIndex.degree_zero
      have hcolex0 : (MultiIndex.colexEqRank
          (⟨z.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
            MultiIndex.DegreeEqIndex d z.1.degree)).val = 0 := by
        have hlt1 : (MultiIndex.colexEqRank
            (⟨z.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
              MultiIndex.DegreeEqIndex d z.1.degree)).val < 1 := by
          have := (MultiIndex.colexEqRank
            (⟨z.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
              MultiIndex.DegreeEqIndex d z.1.degree)).isLt
          simpa [hdeg0] using this
        omega
      rw [hcolex0, hdeg0]
      simp
    have hfin : MultiIndex.gradedDegreeLeRank z =
        ⟨0, Nat.choose_pos (Nat.le_add_left d l)⟩ := Fin.ext hr
    have hunr : MultiIndex.gradedDegreeLeUnrank d l
        ⟨0, Nat.choose_pos (Nat.le_add_left d l)⟩ = z := by
      rw [← hfin, MultiIndex.gradedDegreeLeUnrank_gradedDegreeLeRank]
    exact congrArg Subtype.val hunr
  rw [gradedColexTaylorJet_apply, h0, taylorMonomialCoord_zero_right]

/-- Global $C^n$-smoothness of `gradedColexTaylorJet d l`. -/
theorem contDiff_gradedColexTaylorJet (d l : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gradedColexTaylorJet d l) := by
  have heq : gradedColexTaylorJet d l = fun ν ↦ WithLp.toLp 2 fun i ↦
      taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1 :=
    funext (gradedColexTaylorJet_def d l)
  rw [heq]
  have hpi : ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin d) ↦ fun i ↦
      taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1) :=
    contDiff_pi.mpr fun i ↦ contDiff_taylorMonomialCoord (MultiIndex.gradedDegreeLeUnrank d l i).1
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (Nat.choose (l + d) d) ↦ ℝ)).symm.contDiff.comp hpi

/-- Continuity of `gradedColexTaylorJet d l`. -/
theorem continuous_gradedColexTaylorJet (d l : ℕ) : Continuous (gradedColexTaylorJet d l) :=
  (contDiff_gradedColexTaylorJet d l (n := 0)).continuous

/-- Borel measurability of `gradedColexTaylorJet d l`. -/
theorem measurable_gradedColexTaylorJet (d l : ℕ) : Measurable (gradedColexTaylorJet d l) :=
  (continuous_gradedColexTaylorJet d l).measurable

/-- Slice-offset compatibility: evaluating `gradedColexTaylorJet d l ν` at index
`gradedJetOffset d k + r` recovers `gradedTaylorSlice d k ν r`. -/
theorem gradedColexTaylorJet_slice_apply {d l k r : ℕ} (hk : k ≤ l)
    (hr : r < Nat.choose (d + k - 1) k) (ν : EuclideanSpace ℝ (Fin d)) :
    let idx := gradedJetOffset d k + r
    have hidx : idx < Nat.choose (l + d) d := by
      calc
        gradedJetOffset d k + r < gradedJetOffset d k + Nat.choose (d + k - 1) k :=
          Nat.add_lt_add_left hr _
        _ = Nat.choose (k + d) d := gradedJetOffset_add_choose d k
        _ ≤ Nat.choose (l + d) d := Nat.choose_le_choose d (Nat.add_le_add_right hk d)
    gradedColexTaylorJet d l ν ⟨idx, hidx⟩ = gradedTaylorSlice d k ν ⟨r, hr⟩ := by
  intro idx hidx
  have hslice := gradedDegreeLeArray_slice_getElem (d := d) (l := l) hk hr
  dsimp only at hslice
  rw [getElem_gradedDegreeLeArray, getElem_colexEqSimplexArray] at hslice
  rw [gradedColexTaylorJet_apply, gradedTaylorSlice_apply, hslice]

/-- Concrete fixed-length `Vector` layout for `gradedColexTaylorJet d l ν`. -/
noncomputable def gradedColexTaylorJetVector (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    Vector ℝ (Nat.choose (l + d) d) :=
  Vector.ofFn (fun i ↦ gradedColexTaylorJet d l ν i)

/-- Defining formula for `gradedColexTaylorJetVector`. -/
theorem gradedColexTaylorJetVector_def (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    gradedColexTaylorJetVector d l ν = Vector.ofFn (fun i ↦ gradedColexTaylorJet d l ν i) := by
  rfl

/-- Element lookup in `gradedColexTaylorJetVector`. -/
@[simp, grind =]
theorem getElem_gradedColexTaylorJetVector (d l : ℕ) (ν : EuclideanSpace ℝ (Fin d))
    (i : ℕ) (hi : i < Nat.choose (l + d) d) :
    (gradedColexTaylorJetVector d l ν)[i]'hi = gradedColexTaylorJet d l ν ⟨i, hi⟩ := by
  rw [gradedColexTaylorJetVector_def, Vector.getElem_ofFn]

end GradedVectorLayouts

/-! ### Section 3: Jet truncation projections and isometric transport from `taylorBasis` -/

section TruncationAndIsometricTransport

/-- Prefix jet truncation linear map projecting bounded-degree-`l` graded Taylor vectors onto
bounded-degree-`m` graded Taylor vectors for `m ≤ l`. -/
noncomputable def gradedTaylorJetTrunc (d m l : ℕ) (hm : m ≤ l) :
    EuclideanSpace ℝ (Fin (Nat.choose (l + d) d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Nat.choose (m + d) d)) where
  toFun v := WithLp.toLp 2 fun i ↦
    v (Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i)
  map_add' u v := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp

/-- Defining formula for `gradedTaylorJetTrunc`. -/
theorem gradedTaylorJetTrunc_def (d m l : ℕ) (hm : m ≤ l)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (l + d) d))) :
    gradedTaylorJetTrunc d m l hm v = WithLp.toLp 2 fun i ↦
      v (Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i) := by
  rfl

/-- Coordinate evaluation of `gradedTaylorJetTrunc`. -/
@[simp, grind =]
theorem gradedTaylorJetTrunc_apply (d m l : ℕ) (hm : m ≤ l)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (l + d) d))) (i : Fin (Nat.choose (m + d) d)) :
    gradedTaylorJetTrunc d m l hm v i =
      v (Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i) := by
  rfl

private lemma gradedDegreeLeUnrank_castLE {d m l : ℕ} (hm : m ≤ l)
    (i : Fin (Nat.choose (m + d) d)) :
    (MultiIndex.gradedDegreeLeUnrank d l
        (Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i)).1 =
      (MultiIndex.gradedDegreeLeUnrank d m i).1 := by
  let α := MultiIndex.gradedDegreeLeUnrank d m i
  let β : MultiIndex.DegreeLeIndex d l :=
    ⟨α.1, MultiIndex.mem_degreeLeFinset_iff.mpr
      ((MultiIndex.mem_degreeLeFinset_iff.mp α.2).trans hm)⟩
  have hrank : MultiIndex.gradedDegreeLeRank β =
      Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i := by
    apply Fin.ext
    rw [Fin.val_castLE, val_gradedDegreeLeRank_eq_gradedJetOffset_add]
    have hrank_α : (MultiIndex.gradedDegreeLeRank α).val = i.1 := by
      rw [MultiIndex.gradedDegreeLeRank_gradedDegreeLeUnrank]
    rw [← hrank_α, val_gradedDegreeLeRank_eq_gradedJetOffset_add]
  have hunr : MultiIndex.gradedDegreeLeUnrank d l
      (Fin.castLE (Nat.choose_le_choose d (Nat.add_le_add_right hm d)) i) = β := by
    rw [← hrank, MultiIndex.gradedDegreeLeUnrank_gradedDegreeLeRank]
  exact congrArg Subtype.val hunr

/-- Prefix jet truncation sends `gradedColexTaylorJet d l ν` directly to
`gradedColexTaylorJet d m ν`. -/
@[simp, grind =]
theorem gradedTaylorJetTrunc_gradedColexTaylorJet {d m l : ℕ} (hm : m ≤ l)
    (ν : EuclideanSpace ℝ (Fin d)) :
    gradedTaylorJetTrunc d m l hm (gradedColexTaylorJet d l ν) =
      gradedColexTaylorJet d m ν := by
  ext i
  rw [gradedTaylorJetTrunc_apply, gradedColexTaylorJet_apply, gradedColexTaylorJet_apply,
    gradedDegreeLeUnrank_castLE hm i]

/-- Prefix jet truncation on fixed-length `Vector` representations. -/
def gradedTaylorJetTruncVector (d m l : ℕ) (hm : m ≤ l)
    (v : Vector ℝ (Nat.choose (l + d) d)) : Vector ℝ (Nat.choose (m + d) d) :=
  Vector.ofFn fun i ↦ v[i.1]'(Nat.lt_of_lt_of_le i.isLt
    (Nat.choose_le_choose d (Nat.add_le_add_right hm d)))

/-- Defining formula for `gradedTaylorJetTruncVector`. -/
theorem gradedTaylorJetTruncVector_def (d m l : ℕ) (hm : m ≤ l)
    (v : Vector ℝ (Nat.choose (l + d) d)) :
    gradedTaylorJetTruncVector d m l hm v =
      Vector.ofFn fun i ↦ v[i.1]'(Nat.lt_of_lt_of_le i.isLt
        (Nat.choose_le_choose d (Nat.add_le_add_right hm d))) := by
  rfl

/-- Element lookup in `gradedTaylorJetTruncVector`. -/
@[simp, grind =]
theorem getElem_gradedTaylorJetTruncVector (d m l : ℕ) (hm : m ≤ l)
    (v : Vector ℝ (Nat.choose (l + d) d)) (i : ℕ) (hi : i < Nat.choose (m + d) d) :
    (gradedTaylorJetTruncVector d m l hm v)[i] =
      v[i]'(Nat.lt_of_lt_of_le hi (Nat.choose_le_choose d (Nat.add_le_add_right hm d))) := by
  simp [gradedTaylorJetTruncVector_def]

/-- `gradedTaylorJetTruncVector` preserves `gradedColexTaylorJetVector` under degree truncation.
-/
@[simp, grind =]
theorem gradedTaylorJetTruncVector_gradedColexTaylorJetVector {d m l : ℕ} (hm : m ≤ l)
    (ν : EuclideanSpace ℝ (Fin d)) :
    gradedTaylorJetTruncVector d m l hm (gradedColexTaylorJetVector d l ν) =
      gradedColexTaylorJetVector d m ν := by
  apply Vector.ext
  intro i hi
  rw [getElem_gradedTaylorJetTruncVector, getElem_gradedColexTaylorJetVector,
    getElem_gradedColexTaylorJetVector, gradedColexTaylorJet_apply, gradedColexTaylorJet_apply]
  exact congrArg (taylorMonomialCoord ν.ofLp)
    (gradedDegreeLeUnrank_castLE hm ⟨i, hi⟩)

/-- Canonical index permutation sending lexicographic degree-`≤ p` linear indices to graded
colexicographical linear indices. -/
noncomputable def lexToGradedIndexEquiv (d p : ℕ) :
    Fin (Nat.choose (d + p) p) ≃ Fin (Nat.choose (p + d) d) :=
  (MultiIndex.equivLexDegreeLe d p).trans
    ((Equiv.subtypeEquivRight fun α ↦ by
        simp only [MultiIndex.mem_degreeLeFinset_iff]).trans
      (MultiIndex.gradedDegreeLeRankEquiv d p))

/-- Defining formula for `lexToGradedIndexEquiv`. -/
theorem lexToGradedIndexEquiv_def (d p : ℕ) :
    lexToGradedIndexEquiv d p =
      (MultiIndex.equivLexDegreeLe d p).trans
        ((Equiv.subtypeEquivRight fun α ↦ by
            simp only [MultiIndex.mem_degreeLeFinset_iff]).trans
          (MultiIndex.gradedDegreeLeRankEquiv d p)) := by
  rfl

/-- Inverse compatibility of `lexToGradedIndexEquiv` with `MultiIndex.equivLexDegreeLe` and
`MultiIndex.gradedDegreeLeUnrank`. -/
theorem lexToGradedIndexEquiv_symm_eq (d p : ℕ) (i : Fin (Nat.choose (p + d) d)) :
    (MultiIndex.equivLexDegreeLe d p ((lexToGradedIndexEquiv d p).symm i)).1 =
      (MultiIndex.gradedDegreeLeUnrank d p i).1 := by
  rw [lexToGradedIndexEquiv_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Canonical isometric linear equivalence transporting lexicographic Taylor vectors of degree `p`
onto graded colexicographical Taylor vectors of degree `p`. -/
noncomputable def taylorBasisToGradedEquiv (d p : ℕ) :
    EuclideanSpace ℝ (Fin (Nat.choose (d + p) p)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Nat.choose (p + d) d)) where
  toFun v := WithLp.toLp 2 fun i ↦ v ((lexToGradedIndexEquiv d p).symm i)
  invFun w := WithLp.toLp 2 fun m ↦ w (lexToGradedIndexEquiv d p m)
  left_inv v := by
    ext m
    simp
  right_inv w := by
    ext i
    simp
  map_add' u v := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ v ((lexToGradedIndexEquiv d p).symm i))‖ ^ 2 =
        ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (lexToGradedIndexEquiv d p).symm.sum_comp fun m ↦ ‖v.ofLp m‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Forward coordinate evaluation of `taylorBasisToGradedEquiv`. -/
@[simp, grind =]
theorem taylorBasisToGradedEquiv_apply (d p : ℕ)
    (v : EuclideanSpace ℝ (Fin (Nat.choose (d + p) p))) (i : Fin (Nat.choose (p + d) d)) :
    taylorBasisToGradedEquiv d p v i = v ((lexToGradedIndexEquiv d p).symm i) := by
  rfl

/-- Inverse coordinate evaluation of `taylorBasisToGradedEquiv`. -/
@[simp, grind =]
theorem taylorBasisToGradedEquiv_symm_apply (d p : ℕ)
    (w : EuclideanSpace ℝ (Fin (Nat.choose (p + d) d))) (m : Fin (Nat.choose (d + p) p)) :
    (taylorBasisToGradedEquiv d p).symm w m = w (lexToGradedIndexEquiv d p m) := by
  rfl

/-- Transport identity: `taylorBasisToGradedEquiv d p` maps `MultiIndex.taylorBasis p ν`
isometrically to `gradedColexTaylorJet d p ν`. -/
@[simp, grind =]
theorem taylorBasisToGradedEquiv_taylorBasis (d p : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    taylorBasisToGradedEquiv d p (MultiIndex.taylorBasis p ν) = gradedColexTaylorJet d p ν := by
  ext i
  rw [taylorBasisToGradedEquiv_apply, MultiIndex.taylorBasis_apply, gradedColexTaylorJet_apply,
    taylorMonomialCoord_def, lexToGradedIndexEquiv_symm_eq]

/-- Euclidean norm preservation between `gradedColexTaylorJet` and `MultiIndex.taylorBasis`. -/
theorem norm_gradedColexTaylorJet_eq_norm_taylorBasis (d p : ℕ) (ν : EuclideanSpace ℝ (Fin d)) :
    ‖gradedColexTaylorJet d p ν‖ = ‖MultiIndex.taylorBasis p ν‖ := by
  rw [← taylorBasisToGradedEquiv_taylorBasis, (taylorBasisToGradedEquiv d p).norm_map]

/-- Transported exponential $\ell_2$-ball bound for `gradedColexTaylorJet`: if
`Convex.lpNorm q ν ≤ 1`, then `‖gradedColexTaylorJet d p ν‖ ^ 2 ≤ Real.exp d`. -/
theorem gradedColexTaylorJet_l2_sq_le {d p : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    {ν : EuclideanSpace ℝ (Fin d)} (hν : Convex.lpNorm q ν ≤ 1) :
    ‖gradedColexTaylorJet d p ν‖ ^ 2 ≤ Real.exp d := by
  rw [norm_gradedColexTaylorJet_eq_norm_taylorBasis]
  exact MultiIndex.taylorBasis_l2_sq_le hq hν

end TruncationAndIsometricTransport

/-! ### Section 4: Linear independence of Taylor jets and exact-degree slices -/

section LinearIndependence

private lemma linearIndependent_taylorMonomialCoord_indexed {d : ℕ} {ι : Type*}
    (e : ι → MultiIndex d) (he : Function.Injective e) :
    LinearIndependent ℝ
      (fun i : ι ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦ taylorMonomialCoord ν.ofLp (e i)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ j ∈ s, MvPolynomial.monomial (MultiIndex.equivFinsupp (e j))
      (g j / ((e j).factorial : ℝ))
  have hP_eval : ∀ x : Fin d → ℝ, MvPolynomial.eval x P = 0 := by
    intro x
    have heval := congrFun hsum (WithLp.toLp 2 x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hmatch : MvPolynomial.eval x P =
        ∑ j ∈ s, g j * taylorMonomialCoord (WithLp.toLp 2 x).ofLp (e j) := by
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : (MultiIndex.equivFinsupp (e j)).prod (fun k n ↦ x k ^ n) =
          MultiIndex.monomial x (e j) := by
        simpa [MultiIndex.equivFinsupp_def] using
          (MultiIndex.monomial_equivFunOnFinite x (MultiIndex.equivFinsupp (e j))).symm
      rw [taylorMonomialCoord_def, hprod]
      ring
    rw [hmatch]
    simpa [WithLp.ofLp_toLp] using heval
  have hP_zero : P = 0 := MvPolynomial.funext hP_eval
  have hcoeff := congrArg (fun q : MvPolynomial (Fin d) ℝ ↦
    q.coeff (MultiIndex.equivFinsupp (e i))) hP_zero
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  have hsingle : (∑ j ∈ s, if MultiIndex.equivFinsupp (e j) = MultiIndex.equivFinsupp (e i)
      then g j / ((e j).factorial : ℝ) else 0) = g i / ((e i).factorial : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : MultiIndex.equivFinsupp (e j) ≠ MultiIndex.equivFinsupp (e i) := by
        intro heq
        exact hji (he (MultiIndex.equivFinsupp.injective heq))
      simp [hne]
    · exact fun hni ↦ absurd hi hni
  have hdiv : g i / ((e i).factorial : ℝ) = 0 := hsingle.symm.trans hcoeff
  exact (div_eq_zero_iff.mp hdiv).resolve_right (MultiIndex.cast_factorial_ne_zero (e i))

/-- All coordinate monomial functions `ν ↦ MultiIndex.monomial ν.ofLp α` (`α : MultiIndex d`)
are `ℝ`-linearly independent on `EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_monomial_euclideanSpace (d : ℕ) :
    LinearIndependent ℝ
      (fun α : MultiIndex d ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial ν.ofLp α) := by
  have hbase := linearIndependent_taylorMonomialCoord_indexed (d := d) (e :=
    id) Function.injective_id
  rw [linearIndependent_iff'] at hbase ⊢
  intro s g hsum i hi
  have hsum' : (∑ j ∈ s, (g j * (j.factorial : ℝ)) •
      (fun ν : EuclideanSpace ℝ (Fin d) ↦ taylorMonomialCoord ν.ofLp j)) = 0 := by
    ext ν
    have h0 := congrFun hsum ν
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [taylorMonomialCoord_def]
    have hfac : (j.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero j
    field_simp
  have hg := hbase s (fun j ↦ g j * (j.factorial : ℝ)) hsum' i hi
  exact (mul_eq_zero.mp hg).resolve_right (MultiIndex.cast_factorial_ne_zero i)

/-- All normalized Taylor monomial coordinate functions `ν ↦ taylorMonomialCoord ν.ofLp α`
(`α : MultiIndex d`) are `ℝ`-linearly independent on `EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_taylorMonomialCoord (d : ℕ) :
    LinearIndependent ℝ
      (fun α : MultiIndex d ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦ taylorMonomialCoord ν.ofLp α) :=
  linearIndependent_taylorMonomialCoord_indexed id Function.injective_id

/-- Linear independence of the bounded-degree lexicographic Taylor basis functions
`m ↦ (fun ν ↦ MultiIndex.taylorBasis p ν m)` over `ℝ`. -/
theorem taylorBasis_degreeLe_linearIndependent (d p : ℕ) :
    LinearIndependent ℝ
      (fun m : Fin (Nat.choose (d + p) p) ↦
        fun ν : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.taylorBasis p ν m) := by
  have heq : (fun m : Fin (Nat.choose (d + p) p) ↦
      fun ν : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.taylorBasis p ν m) =
      fun m ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦
        taylorMonomialCoord ν.ofLp (MultiIndex.equivLexDegreeLe d p m).1 := by
    ext m ν
    rw [MultiIndex.taylorBasis_apply, taylorMonomialCoord_def]
  rw [heq]
  exact linearIndependent_taylorMonomialCoord_indexed
    (fun m ↦ (MultiIndex.equivLexDegreeLe d p m).1)
    (fun m₁ m₂ h ↦ (MultiIndex.equivLexDegreeLe d p).injective (Subtype.ext h))

/-- Linear independence of `MultiIndex.taylorBasisExt m` coordinate functions over `ℝ`. -/
theorem taylorBasisExt_degreeLe_linearIndependent (d m : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (Nat.choose (d + m) m) ↦
        fun ν : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.taylorBasisExt m ν i) := by
  have heq : (fun i : Fin (Nat.choose (d + m) m) ↦
      fun ν : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.taylorBasisExt m ν i) =
      fun i ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦
        taylorMonomialCoord ν.ofLp (MultiIndex.equivGrlexDegreeLe d m i).1 := by
    ext i ν
    rw [MultiIndex.taylorBasisExt_apply, taylorMonomialCoord_def]
  rw [heq]
  exact linearIndependent_taylorMonomialCoord_indexed
    (fun i ↦ (MultiIndex.equivGrlexDegreeLe d m i).1)
    (fun i₁ i₂ h ↦ (MultiIndex.equivGrlexDegreeLe d m).injective (Subtype.ext h))

/-- Linear independence of `gradedColexTaylorJet d l` coordinate functions over `ℝ`. -/
theorem gradedColexTaylorJet_linearIndependent (d l : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (Nat.choose (l + d) d) ↦
        fun ν : EuclideanSpace ℝ (Fin d) ↦ gradedColexTaylorJet d l ν i) := by
  have heq : (fun i : Fin (Nat.choose (l + d) d) ↦
      fun ν : EuclideanSpace ℝ (Fin d) ↦ gradedColexTaylorJet d l ν i) =
      fun i ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦
        taylorMonomialCoord ν.ofLp (MultiIndex.gradedDegreeLeUnrank d l i).1 := by
    ext i ν
    rw [gradedColexTaylorJet_apply]
  rw [heq]
  exact linearIndependent_taylorMonomialCoord_indexed
    (fun i ↦ (MultiIndex.gradedDegreeLeUnrank d l i).1)
    (fun i₁ i₂ h ↦ (MultiIndex.gradedDegreeLeRankEquiv d l).symm.injective (Subtype.ext h))

/-- Linear independence of `gradedTaylorSlice d k` coordinate functions over `ℝ`. -/
theorem gradedTaylorSlice_linearIndependent (d k : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (Nat.choose (d + k - 1) k) ↦
        fun ν : EuclideanSpace ℝ (Fin d) ↦ gradedTaylorSlice d k ν i) := by
  have heq : (fun i : Fin (Nat.choose (d + k - 1) k) ↦
      fun ν : EuclideanSpace ℝ (Fin d) ↦ gradedTaylorSlice d k ν i) =
      fun i ↦ fun ν : EuclideanSpace ℝ (Fin d) ↦
        taylorMonomialCoord ν.ofLp (MultiIndex.colexEqUnrank d k i).1 := by
    ext i ν
    rw [gradedTaylorSlice_apply]
  rw [heq]
  exact linearIndependent_taylorMonomialCoord_indexed
    (fun i ↦ (MultiIndex.colexEqUnrank d k i).1)
    (fun i₁ i₂ h ↦ (MultiIndex.colexEqRankEquiv d k).symm.injective (Subtype.ext h))

end LinearIndependence

/-! ### Section 5: Boustrophedon bivariate Taylor jets and `(n=2, d=2)` witness -/

section BoustrophedonJetsAndWitness

/-- Bivariate bounded-degree Taylor jet vector ordered along the serpentine boustrophedon
bijection `bivariateDegreeLeBoustrophedonEquiv l`. -/
noncomputable def boustrophedonTaylorJet (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin ((l + 2).choose 2)) :=
  WithLp.toLp 2 fun k ↦
    taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1

/-- Defining formula for `boustrophedonTaylorJet`. -/
theorem boustrophedonTaylorJet_def (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2)) :
    boustrophedonTaylorJet l ν = WithLp.toLp 2 fun k ↦
      taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1 := by
  rfl

/-- Coordinate evaluation of `boustrophedonTaylorJet`. -/
@[simp, grind =]
theorem boustrophedonTaylorJet_apply (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2))
    (k : Fin ((l + 2).choose 2)) :
    boustrophedonTaylorJet l ν k =
      taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1 := by
  rfl

/-- Fixed-length `Vector` layout for `boustrophedonTaylorJet`. -/
noncomputable def boustrophedonTaylorJetVector (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2)) :
    Vector ℝ ((l + 2).choose 2) :=
  Vector.ofFn fun k ↦ boustrophedonTaylorJet l ν k

/-- Defining formula for `boustrophedonTaylorJetVector`. -/
theorem boustrophedonTaylorJetVector_def (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2)) :
    boustrophedonTaylorJetVector l ν = Vector.ofFn fun k ↦ boustrophedonTaylorJet l ν k := by
  rfl

/-- Element lookup in `boustrophedonTaylorJetVector`. -/
@[simp, grind =]
theorem getElem_boustrophedonTaylorJetVector (l : ℕ) (ν : EuclideanSpace ℝ (Fin 2))
    (i : ℕ) (hi : i < (l + 2).choose 2) :
    (boustrophedonTaylorJetVector l ν)[i]'hi = boustrophedonTaylorJet l ν ⟨i, hi⟩ := by
  rw [boustrophedonTaylorJetVector_def, Vector.getElem_ofFn]

/-- Prefix truncation compatibility of `boustrophedonTaylorJet` for `m ≤ l`. -/
theorem boustrophedonTaylorJet_prefix_eq {m l : ℕ} (hm : m ≤ l) (ν : EuclideanSpace ℝ (Fin 2))
    (k : Fin ((m + 2).choose 2)) :
    boustrophedonTaylorJet l ν
        (Fin.castLE (Nat.choose_le_choose 2 (Nat.add_le_add_right hm 2)) k) =
      boustrophedonTaylorJet m ν k := by
  simp [boustrophedonTaylorJet_apply, bivariateDegreeLeBoustrophedonEquiv_symm_apply]

/-- On an even degree shell `k % 2 = 0` (`k ≤ l`), `boustrophedonTaylorJet l ν` at offset
`gradedJetOffset 2 k + r` coincides with `gradedTaylorSlice 2 k ν r`. -/
theorem boustrophedonTaylorJet_evenShell_apply {l k r : ℕ} (hk : k ≤ l) (heven : k % 2 = 0)
    (hr : r < k + 1) (ν : EuclideanSpace ℝ (Fin 2)) :
    let idx := gradedJetOffset 2 k + r
    have hidx : idx < (l + 2).choose 2 := by
      dsimp only [idx]
      rw [gradedJetOffset_two]
      have htri : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_succ (k + 1) 1,
          Nat.choose_one_right, add_comm]
      have hle : (k + 2).choose 2 ≤ (l + 2).choose 2 :=
        Nat.choose_le_choose 2 (Nat.add_le_add_right hk 2)
      omega
    boustrophedonTaylorJet l ν ⟨idx, hidx⟩ =
      gradedTaylorSlice 2 k ν ⟨r, (choose_two_add_sub_one_eq k).symm ▸ hr⟩ := by
  intro idx hidx
  have hsh := boustrophedonShellArray_even_eq_colexEqSimplexArray heven
  have hr1 : r < (boustrophedonShellArray k).size := by
    rw [size_boustrophedonShellArray]
    exact hr
  have hr2 : r < (colexEqSimplexArray 2 k).size := by
    rw [colexEqSimplex_degreeEqIndex_card_simp, choose_two_add_sub_one_eq]
    exact hr
  have hget? := congrArg (fun a : Array (MultiIndex.DegreeEqIndex 2 k) ↦ a[r]?) hsh
  rw [Array.getElem?_eq_getElem hr1, Array.getElem?_eq_getElem hr2] at hget?
  have hget := congrArg Subtype.val (Option.some.inj hget?)
  rw [getElem_boustrophedonShellArray, getElem_colexEqSimplexArray] at hget
  rw [boustrophedonTaylorJet_apply, bivariateDegreeLeBoustrophedonEquiv_symm_apply,
    gradedTaylorSlice_apply]
  dsimp only [idx]
  rw [gradedJetOffset_two, hget]

/-- On an odd degree shell `k % 2 = 1` (`k ≤ l`), `boustrophedonTaylorJet l ν` at offset
`gradedJetOffset 2 k + r` reverses `gradedTaylorSlice 2 k ν` to index `k - r`. -/
theorem boustrophedonTaylorJet_oddShell_apply {l k r : ℕ} (hk : k ≤ l) (hodd : k % 2 = 1)
    (hr : r < k + 1) (ν : EuclideanSpace ℝ (Fin 2)) :
    let idx := gradedJetOffset 2 k + r
    have hidx : idx < (l + 2).choose 2 := by
      dsimp only [idx]
      rw [gradedJetOffset_two]
      have htri : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_succ (k + 1) 1,
          Nat.choose_one_right, add_comm]
      have hle : (k + 2).choose 2 ≤ (l + 2).choose 2 :=
        Nat.choose_le_choose 2 (Nat.add_le_add_right hk 2)
      omega
    boustrophedonTaylorJet l ν ⟨idx, hidx⟩ =
      gradedTaylorSlice 2 k ν ⟨k - r, (choose_two_add_sub_one_eq k).symm ▸ by omega⟩ := by
  intro idx hidx
  have hsh := boustrophedonShellArray_odd_eq_reverse_colexEqSimplexArray hodd
  have hr1 : r < (boustrophedonShellArray k).size := by
    rw [size_boustrophedonShellArray]
    exact hr
  have hr2 : r < (colexEqSimplexArray 2 k).reverse.size := by
    rw [Array.size_reverse, colexEqSimplex_degreeEqIndex_card_simp, choose_two_add_sub_one_eq]
    exact hr
  have hget? := congrArg (fun a : Array (MultiIndex.DegreeEqIndex 2 k) ↦ a[r]?) hsh
  rw [Array.getElem?_eq_getElem hr1, Array.getElem?_eq_getElem hr2] at hget?
  have hget := congrArg Subtype.val (Option.some.inj hget?)
  rw [getElem_boustrophedonShellArray, Array.getElem_reverse, getElem_colexEqSimplexArray] at hget
  have hsz : (colexEqSimplexArray 2 k).size = k + 1 := by
    rw [colexEqSimplex_degreeEqIndex_card_simp, choose_two_add_sub_one_eq]
  have hrev : (colexEqSimplexArray 2 k).size - 1 - r = k - r := by omega
  simp only [hrev] at hget
  rw [boustrophedonTaylorJet_apply, bivariateDegreeLeBoustrophedonEquiv_symm_apply,
    gradedTaylorSlice_apply]
  dsimp only [idx]
  rw [gradedJetOffset_two, hget]

/-- Linear independence of `boustrophedonTaylorJet l` coordinate functions over `ℝ`. -/
theorem boustrophedonTaylorJet_linearIndependent (l : ℕ) :
    LinearIndependent ℝ
      (fun k : Fin ((l + 2).choose 2) ↦
        fun ν : EuclideanSpace ℝ (Fin 2) ↦ boustrophedonTaylorJet l ν k) := by
  have heq : (fun k : Fin ((l + 2).choose 2) ↦
      fun ν : EuclideanSpace ℝ (Fin 2) ↦ boustrophedonTaylorJet l ν k) =
      fun k ↦ fun ν : EuclideanSpace ℝ (Fin 2) ↦
        taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1 := by
    ext k ν
    rw [boustrophedonTaylorJet_apply]
  rw [heq]
  exact linearIndependent_taylorMonomialCoord_indexed
    (fun k ↦ ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1)
    (fun k₁ k₂ h ↦ (bivariateDegreeLeBoustrophedonEquiv l).symm.injective (Subtype.ext h))

/-- Global $C^n$-smoothness of `boustrophedonTaylorJet l`. -/
theorem contDiff_boustrophedonTaylorJet (l : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (boustrophedonTaylorJet l) := by
  have heq : boustrophedonTaylorJet l = fun ν ↦ WithLp.toLp 2 fun k ↦
      taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1 :=
    funext (boustrophedonTaylorJet_def l)
  rw [heq]
  have hpi : ContDiff ℝ n (fun ν : EuclideanSpace ℝ (Fin 2) ↦ fun k ↦
      taylorMonomialCoord ν.ofLp ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1) :=
    contDiff_pi.mpr fun k ↦
      contDiff_taylorMonomialCoord ((bivariateDegreeLeBoustrophedonEquiv l).symm k).1
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin ((l + 2).choose 2) ↦ ℝ)).symm.contDiff.comp hpi

private lemma boustrophedonUnpair_lt_six_table (i : ℕ) (hi : i < 6) :
    (i = 0 → Nat.boustrophedonUnpair i = (0, 0)) ∧
    (i = 1 → Nat.boustrophedonUnpair i = (0, 1)) ∧
    (i = 2 → Nat.boustrophedonUnpair i = (1, 0)) ∧
    (i = 3 → Nat.boustrophedonUnpair i = (2, 0)) ∧
    (i = 4 → Nat.boustrophedonUnpair i = (1, 1)) ∧
    (i = 5 → Nat.boustrophedonUnpair i = (0, 2)) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> try (exfalso; omega)
  · simp
  · simpa [Nat.boustrophedonPair_def] using Nat.boustrophedonUnpair_boustrophedonPair (0, 1)
  · simpa [Nat.boustrophedonPair_def] using Nat.boustrophedonUnpair_boustrophedonPair (1, 0)
  · simpa [Nat.boustrophedonPair_def] using Nat.boustrophedonUnpair_boustrophedonPair (2, 0)
  · simpa [Nat.boustrophedonPair_def] using Nat.boustrophedonUnpair_boustrophedonPair (1, 1)
  · simpa [Nat.boustrophedonPair_def] using Nat.boustrophedonUnpair_boustrophedonPair (0, 2)

private lemma multiIndex_two_zero_zero_eq_zero : (![0, 0] : MultiIndex 2) = 0 := by
  ext j
  fin_cases j <;> rfl

/-- Explicit `(n=2, d=2)` 6-element boustrophedon Taylor jet witness:
1. For every `ν : EuclideanSpace ℝ (Fin 2)`, the 6-element `Vector` layout equals
   `#[1, ν 1, ν 0, ν 0 ^ 2 / 2, ν 0 * ν 1, ν 1 ^ 2 / 2]`.
2. Truncating to degree `1` (`3` entries) yields `#[1, ν 1, ν 0]`.
3. The 6 coordinate functions are `ℝ`-linearly independent.
4. At the unit-sphere point `ν₀ = (3/5, 4/5)`, the jet is nonzero with
   `‖boustrophedonTaylorJet 2 ν₀‖ ^ 2 ≤ Real.exp 2`. -/
private theorem bivariateQuadJet_boustroSix_witness :
    (∀ ν : EuclideanSpace ℝ (Fin 2),
      (boustrophedonTaylorJetVector 2 ν).toArray =
        #[1, ν 1, ν 0, ν 0 ^ 2 / 2, ν 0 * ν 1, ν 1 ^ 2 / 2]) ∧
    (∀ ν : EuclideanSpace ℝ (Fin 2),
      (gradedTaylorJetTruncVector 2 1 2 (by decide)
        (boustrophedonTaylorJetVector 2 ν)).toArray = #[1, ν 1, ν 0]) ∧
    LinearIndependent ℝ
      (fun k : Fin ((2 + 2).choose 2) ↦
        fun ν : EuclideanSpace ℝ (Fin 2) ↦ boustrophedonTaylorJet 2 ν k) ∧
    (let ν₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
     boustrophedonTaylorJet 2 ν₀ ≠ 0 ∧ ‖boustrophedonTaylorJet 2 ν₀‖ ^ 2 ≤ Real.exp 2) := by
  refine ⟨?_, ?_, boustrophedonTaylorJet_linearIndependent 2, ?_⟩
  · intro ν
    refine Array.ext (by
      rw [Vector.size_toArray]
      have h6 : (2 + 2).choose 2 = 6 := by decide
      rw [h6]
      rfl) fun i hi1 hi2 ↦ ?_
    have hi6 : i < 6 := by
      have _hsz : (boustrophedonTaylorJetVector 2 ν).toArray.size = (2 + 2).choose 2 := by
        simp
      have _h6 : (2 + 2).choose 2 = 6 := by decide
      omega
    have htab := boustrophedonUnpair_lt_six_table i hi6
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [boustrophedonTaylorJet_apply, htab.1 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.1 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.2.1 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.2.2.1 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.2.2.2.1 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.2.2.2.2 rfl, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two]
  · intro ν
    refine Array.ext (by simp) fun i hi1 hi2 ↦ ?_
    have hi3 : i < 3 := by simpa using hi1
    rw [Vector.getElem_toArray, getElem_gradedTaylorJetTruncVector]
    have htab := boustrophedonUnpair_lt_six_table i (by omega)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [boustrophedonTaylorJet_apply, htab.1 rfl,
        taylorMonomialCoord_def, MultiIndex.monomial_def, MultiIndex.factorial_def,
        Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.1 rfl,
        taylorMonomialCoord_def, MultiIndex.monomial_def, MultiIndex.factorial_def,
        Fin.prod_univ_two]
    · simp [boustrophedonTaylorJet_apply, htab.2.2.1 rfl,
        taylorMonomialCoord_def, MultiIndex.monomial_def, MultiIndex.factorial_def,
        Fin.prod_univ_two]
  · intro ν₀
    have hne : boustrophedonTaylorJet 2 ν₀ ≠ 0 := by
      intro heq
      have h0 := congrArg
        (fun v : EuclideanSpace ℝ (Fin ((2 + 2).choose 2)) ↦ v ⟨0, by decide⟩) heq
      have htab0 := (boustrophedonUnpair_lt_six_table 0 (by decide)).1 rfl
      simp [boustrophedonTaylorJet_apply, htab0, multiIndex_two_zero_zero_eq_zero] at h0
    have hnorm : ‖boustrophedonTaylorJet 2 ν₀‖ ^ 2 ≤ Real.exp 2 := by
      have hperm : ‖boustrophedonTaylorJet 2 ν₀‖ ^ 2 = ‖gradedColexTaylorJet 2 2 ν₀‖ ^ 2 := by
        let e : Fin ((2 + 2).choose 2) ≃ Fin ((2 + 2).choose 2) :=
          (bivariateDegreeLeBoustrophedonEquiv 2).symm.trans
            (MultiIndex.gradedDegreeLeRankEquiv 2 2)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Fintype.sum_equiv e
          (fun k ↦ ‖(boustrophedonTaylorJet 2 ν₀).ofLp k‖ ^ 2)
          (fun j ↦ ‖(gradedColexTaylorJet 2 2 ν₀).ofLp j‖ ^ 2) fun k ↦ ?_
        have hcoord : (boustrophedonTaylorJet 2 ν₀).ofLp k =
            (gradedColexTaylorJet 2 2 ν₀).ofLp (e k) := by
          rw [boustrophedonTaylorJet_apply, gradedColexTaylorJet_apply]
          dsimp [e]
          rw [MultiIndex.gradedDegreeLeRankEquiv_apply,
            MultiIndex.gradedDegreeLeUnrank_gradedDegreeLeRank]
        rw [hcoord]
      rw [hperm]
      have hwit := MultiIndex.taylorBasis_unit_sphere_two_witness
      dsimp only at hwit
      exact gradedColexTaylorJet_l2_sq_le (by norm_num) hwit.1.le
    exact ⟨hne, hnorm⟩

/-- Separation and sharpness witness:
1. At `ν = (2, 3)`, index `1` separates `boustrophedonTaylorJet 2 ν` (`= 3`) from
   `gradedColexTaylorJet 2 2 ν` (`= 2`), reflecting the odd-shell reversal on degree `1`.
2. At the single point `ν = (2, 3)`, the 6 scalar coordinates are NOT `ℝ`-linearly independent,
   showing that function-space variation is essential in `taylorBasis_degreeLe_linearIndependent`.
-/
private theorem bivariateQuadJet_parity_and_pointwise_separation_witness :
    let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    boustrophedonTaylorJet 2 ν ⟨1, by decide⟩ ≠ gradedColexTaylorJet 2 2 ν ⟨1, by decide⟩ ∧
      ¬ LinearIndependent ℝ (fun k : Fin ((2 + 2).choose 2) ↦ boustrophedonTaylorJet 2 ν k) := by
  intro ν
  refine ⟨?_, ?_⟩
  · have hb : boustrophedonTaylorJet 2 ν ⟨1, by decide⟩ = 3 := by
      have htab1 := (boustrophedonUnpair_lt_six_table 1 (by decide)).2.1 rfl
      simp [boustrophedonTaylorJet_apply, htab1, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two, ν]
    have hg : gradedColexTaylorJet 2 2 ν ⟨1, by decide⟩ = 2 := by
      have hg_idx : (MultiIndex.gradedDegreeLeUnrank 2 2 ⟨1, by decide⟩).1 = ![1, 0] := by
        have hslice := gradedDegreeLeArray_slice_getElem (d := 2) (l := 2) (k := 1) (r := 0)
          (by decide) (by decide)
        have h0 : gradedJetOffset 2 1 + 0 = 1 := by simp
        dsimp only at hslice
        rw [getElem_gradedDegreeLeArray, getElem_colexEqSimplexArray, coe_colexEqUnrank_bivariate]
          at hslice
        simpa [h0] using hslice
      simp [gradedColexTaylorJet_apply, hg_idx, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two, ν]
    rw [hb, hg]
    norm_num
  · rw [Fintype.not_linearIndependent_iff]
    let g : Fin ((2 + 2).choose 2) → ℝ := fun k ↦
      if k.1 = 0 then -(3 : ℝ) else if k.1 = 1 then 1 else 0
    refine ⟨g, ?_, ⟨1, by decide⟩, by simp [g]⟩
    have h0 : boustrophedonTaylorJet 2 ν ⟨0, by decide⟩ = 1 := by
      have htab0 := (boustrophedonUnpair_lt_six_table 0 (by decide)).1 rfl
      simp [boustrophedonTaylorJet_apply, htab0, multiIndex_two_zero_zero_eq_zero]
    have h1 : boustrophedonTaylorJet 2 ν ⟨1, by decide⟩ = 3 := by
      have htab1 := (boustrophedonUnpair_lt_six_table 1 (by decide)).2.1 rfl
      simp [boustrophedonTaylorJet_apply, htab1, taylorMonomialCoord_def,
        MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two, ν]
    let k₀ : Fin ((2 + 2).choose 2) := ⟨0, by decide⟩
    let k₁ : Fin ((2 + 2).choose 2) := ⟨1, by decide⟩
    have hsub : (∑ k : Fin ((2 + 2).choose 2), g k • boustrophedonTaylorJet 2 ν k) =
        ∑ k ∈ ({k₀, k₁} : Finset (Fin ((2 + 2).choose 2))), g k • boustrophedonTaylorJet 2 ν k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have hne0 : k.1 ≠ 0 := fun heq ↦ hk (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
      have hne1 : k.1 ≠ 1 := fun heq ↦
        hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext heq))))
      simp [g, hne0, hne1]
    rw [hsub, Finset.sum_pair (by decide : k₀ ≠ k₁)]
    dsimp only [g, k₀, k₁]
    simp only [smul_eq_mul]
    rw [h0, h1]
    norm_num

end BoustrophedonJetsAndWitness

end PaperLib.Data.MultiIndexTaylorSiloInterop
