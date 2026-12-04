module

public import PaperLib.Optimization.LinearProgramming.FourierMotzkin.Elimination
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Optimization.LinearProgramming.FourierMotzkin.ProjectionCone
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singly Exponential Projection Complexity of Fourier--Motzkin Elimination

While unpruned Fourier--Motzkin elimination can produce doubly exponentially many inequalities, a
polyhedron defined by $m$ linear inequalities in $V$ projected onto $V \setminus D$ admits an
exact description of singly exponential size at most $\sum_{k=1}^{|D|+1} \binom{m}{k}$, and every
full-dimensional irredundant description of the projection satisfies this bound.

## Main definitions

- `PaperLib.Optimization.FourierMotzkin.systemMatrix`,
  `PaperLib.Optimization.FourierMotzkin.systemRhs`: matrix presentation of a finite linear
  inequality list `S`.
- `PaperLib.Optimization.FourierMotzkin.nonnegCombIneq`: row-combination inequality formed from
  `S` and a multiplier vector `lam`.
- `PaperLib.Optimization.FourierMotzkin.liftIneq`,
  `PaperLib.Optimization.FourierMotzkin.restrictIneq`: coordinate lift and restriction between
  `V` and `{v : V // v ∉ D}`.

## Main results

- `PaperLib.Optimization.FourierMotzkin.mulVec_systemMatrix_le_systemRhs_iff`: matrix-vector
  characterization of `solutionSet S`.
- `PaperLib.Optimization.FourierMotzkin.nonnegCombIneq_impliedBy`,
  `PaperLib.Optimization.FourierMotzkin.impliedBy_image_dropCoords_iff`: validity of nonnegative
  row combinations and lifted inequalities under coordinate projection.
- `PaperLib.Optimization.FourierMotzkin.exists_comb_card_support_le_of_impliedBy`: decomposition
  of any eliminated-variable-free valid inequality into a nonnegative combination of at most
  $\sum_{k=1}^{|D|+1} \binom{|S|}{k}$ extremal projection-cone combinations of support size at
  most $|D| + 1$.
- `PaperLib.Optimization.FourierMotzkin.exists_projection_system_card_le`: existence of a
  projected inequality list `P_sys` defining `dropCoords D '' solutionSet S` with length at most
  $\sum_{k=1}^{|D|+1} \binom{|S|}{k}$.
- `PaperLib.Optimization.FourierMotzkin.length_le_of_irredundant_affineSpan_eq_top`: any
  irredundant system `Q` defining a full-dimensional projection `dropCoords D '' solutionSet S`
  satisfies `Q.length ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k`.

## References

- G. B. Dantzig and B. C. Eaves, *Fourier-Motzkin elimination and its dual*, J. Combin. Theory
  Ser. A 14 (1973), 288--297, DOI:10.1016/0097-3165(73)90004-6.
- R.-J. Jing, M. Moreno-Maza, and D. Talaashrafi, *Complexity Estimates for Fourier-Motzkin
  Elimination*, CASC 2020, LNCS 12291, 282--306, DOI:10.1007/978-3-030-60026-6_16.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics 271, Springer, 2014, DOI:10.1007/978-3-319-11008-0.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics 221, Springer, 2003,
  DOI:10.1007/978-1-4613-0019-9.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.FourierMotzkin

/-! ### 1. Matrix Bridge for Inequality Systems -/

section MatrixBridge

/-- Constraint matrix `A : Matrix (Fin S.length) V K` whose `i`-th row is `S[i].coeffs`. -/
def systemMatrix {V K : Type*} (S : List (LinearInequality V K)) :
    Matrix (Fin S.length) V K :=
  Matrix.of fun i v ↦ S[i].coeffs v

/-- Definitional unfolding of `systemMatrix`. -/
theorem systemMatrix_def {V K : Type*} (S : List (LinearInequality V K)) :
    systemMatrix S = Matrix.of fun i v ↦ S[i].coeffs v := by rfl

/-- Entrywise evaluation of `systemMatrix`. -/
@[simp, grind =] theorem systemMatrix_apply {V K : Type*} (S : List (LinearInequality V K))
    (i : Fin S.length) (v : V) :
    systemMatrix S i v = S[i].coeffs v := by rfl

/-- Right-hand side vector `b : Fin S.length → K` whose `i`-th entry is `S[i].bound`. -/
def systemRhs {V K : Type*} (S : List (LinearInequality V K)) : Fin S.length → K :=
  fun i ↦ S[i].bound

/-- Definitional unfolding of `systemRhs`. -/
theorem systemRhs_def {V K : Type*} (S : List (LinearInequality V K)) :
    systemRhs S = fun i ↦ S[i].bound := by rfl

/-- Entrywise evaluation of `systemRhs`. -/
@[simp, grind =] theorem systemRhs_apply {V K : Type*} (S : List (LinearInequality V K))
    (i : Fin S.length) :
    systemRhs S i = S[i].bound := by rfl

/-- Matrix-vector characterization of `solutionSet S`: `systemMatrix S *ᵥ y ≤ systemRhs S` if and
only if `y ∈ solutionSet S`. -/
theorem mulVec_systemMatrix_le_systemRhs_iff {V K : Type*} [Fintype V] [Semiring K]
    [PartialOrder K] (S : List (LinearInequality V K)) (y : V → K) :
    systemMatrix S *ᵥ y ≤ systemRhs S ↔ y ∈ solutionSet S := by
  rw [Pi.le_def, mem_solutionSet_iff]
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' := h ⟨i, hi⟩
    simpa [Matrix.mulVec, dotProduct, systemMatrix_apply, systemRhs_apply,
      LinearInequality.holds_iff] using hi'
  · intro h i
    have hi := h S[i] (List.getElem_mem i.2)
    simpa [Matrix.mulVec, dotProduct, systemMatrix_apply, systemRhs_apply,
      LinearInequality.holds_iff] using hi

/-- The linear inequality formed by taking the combination of `S` with multiplier vector `lam`. -/
def nonnegCombIneq {V K : Type*} [Semiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) : LinearInequality V K where
  coeffs := (systemMatrix S)ᵀ *ᵥ lam
  bound := lam ⬝ᵥ systemRhs S

/-- Definitional unfolding of `nonnegCombIneq`. -/
theorem nonnegCombIneq_def {V K : Type*} [Semiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) :
    nonnegCombIneq S lam =
      { coeffs := (systemMatrix S)ᵀ *ᵥ lam
        bound := lam ⬝ᵥ systemRhs S } := by rfl

/-- Coefficient vector of `nonnegCombIneq S lam`. -/
@[simp, grind =] theorem nonnegCombIneq_coeffs {V K : Type*} [Semiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) :
    (nonnegCombIneq S lam).coeffs = (systemMatrix S)ᵀ *ᵥ lam := by rfl

/-- Right-hand side bound of `nonnegCombIneq S lam`. -/
@[simp, grind =] theorem nonnegCombIneq_bound {V K : Type*} [Semiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) :
    (nonnegCombIneq S lam).bound = lam ⬝ᵥ systemRhs S := by rfl

/-- Coordinate evaluation of `(nonnegCombIneq S lam).coeffs` as an explicit row sum. -/
theorem nonnegCombIneq_coeffs_apply {V K : Type*} [CommSemiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) (v : V) :
    (nonnegCombIneq S lam).coeffs v = ∑ r : Fin S.length, lam r * S[r].coeffs v := by
  simp only [nonnegCombIneq_coeffs, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    systemMatrix_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Explicit row-sum formula for `(nonnegCombIneq S lam).bound`. -/
theorem nonnegCombIneq_bound_eq_sum {V K : Type*} [Semiring K]
    (S : List (LinearInequality V K)) (lam : Fin S.length → K) :
    (nonnegCombIneq S lam).bound = ∑ r : Fin S.length, lam r * S[r].bound := by
  rfl

/-- Every nonnegative combination `nonnegCombIneq S lam` (for `0 ≤ lam`) is implied by `S`. -/
theorem nonnegCombIneq_impliedBy {V K : Type*} [Fintype V] [CommSemiring K] [PartialOrder K]
    [IsOrderedRing K] (S : List (LinearInequality V K)) {lam : Fin S.length → K}
    (hlam : 0 ≤ lam) :
    ImpliedBy (nonnegCombIneq S lam) S := by
  rw [impliedBy_iff]
  intro y hy
  rw [LinearInequality.holds_iff, nonnegCombIneq_coeffs, nonnegCombIneq_bound]
  have hsys := (mulVec_systemMatrix_le_systemRhs_iff S y).mpr hy
  have hdot : ((systemMatrix S)ᵀ *ᵥ lam) ⬝ᵥ y = lam ⬝ᵥ (systemMatrix S *ᵥ y) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  change ((systemMatrix S)ᵀ *ᵥ lam) ⬝ᵥ y ≤ lam ⬝ᵥ systemRhs S
  rw [hdot]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsys i) (hlam i)

/-- Lift an inequality on `{v : V // v ∉ D}` to `V` by extending coefficients by `0` on `D`. -/
def liftIneq {V K : Type*} [DecidableEq V] [Zero K] (D : Finset V)
    (q : LinearInequality {v : V // v ∉ D} K) : LinearInequality V K where
  coeffs v := if hv : v ∈ D then 0 else q.coeffs ⟨v, hv⟩
  bound := q.bound

/-- Definitional unfolding of `liftIneq`. -/
theorem liftIneq_def {V K : Type*} [DecidableEq V] [Zero K] (D : Finset V)
    (q : LinearInequality {v : V // v ∉ D} K) :
    liftIneq D q =
      { coeffs := fun v ↦ if hv : v ∈ D then 0 else q.coeffs ⟨v, hv⟩
        bound := q.bound } := by rfl

/-- On coordinates `v ∈ D`, the lifted inequality `liftIneq D q` has coefficient `0`. -/
@[simp] theorem liftIneq_coeffs_mem {V K : Type*} [DecidableEq V] [Zero K] {D : Finset V}
    (q : LinearInequality {v : V // v ∉ D} K) {v : V} (hv : v ∈ D) :
    (liftIneq D q).coeffs v = 0 := by
  simp [liftIneq_def, hv]

/-- On coordinates `v ∉ D`, the lifted inequality `liftIneq D q` agrees with `q.coeffs`. -/
@[simp] theorem liftIneq_coeffs_notMem {V K : Type*} [DecidableEq V] [Zero K] {D : Finset V}
    (q : LinearInequality {v : V // v ∉ D} K) {v : V} (hv : v ∉ D) :
    (liftIneq D q).coeffs v = q.coeffs ⟨v, hv⟩ := by
  simp [liftIneq_def, hv]

/-- The right-hand side bound of `liftIneq D q` equals `q.bound`. -/
@[simp, grind =] theorem liftIneq_bound {V K : Type*} [DecidableEq V] [Zero K] (D : Finset V)
    (q : LinearInequality {v : V // v ∉ D} K) :
    (liftIneq D q).bound = q.bound := by rfl

/-- Restrict an inequality on `V` to the remaining variables `{v : V // v ∉ D}`. -/
def restrictIneq {V K : Type*} (D : Finset V) (q : LinearInequality V K) :
    LinearInequality {v : V // v ∉ D} K where
  coeffs v := q.coeffs v.1
  bound := q.bound

/-- Definitional unfolding of `restrictIneq`. -/
theorem restrictIneq_def {V K : Type*} (D : Finset V) (q : LinearInequality V K) :
    restrictIneq D q = { coeffs := fun v ↦ q.coeffs v.1, bound := q.bound } := by rfl

/-- Coefficient evaluation of `restrictIneq D q`. -/
@[simp, grind =] theorem restrictIneq_coeffs {V K : Type*} (D : Finset V)
    (q : LinearInequality V K) (v : {v : V // v ∉ D}) :
    (restrictIneq D q).coeffs v = q.coeffs v.1 := by rfl

/-- Right-hand side bound of `restrictIneq D q`. -/
@[simp, grind =] theorem restrictIneq_bound {V K : Type*} (D : Finset V)
    (q : LinearInequality V K) :
    (restrictIneq D q).bound = q.bound := by rfl

/-- A lifted inequality `liftIneq D q` holds at `y` if and only if `q` holds at `dropCoords D y`. -/
theorem liftIneq_holds_iff {V K : Type*} [Fintype V] [DecidableEq V] [Semiring K]
    [PartialOrder K] (D : Finset V) (q : LinearInequality {v : V // v ∉ D} K) (y : V → K) :
    (liftIneq D q).Holds y ↔ q.Holds (dropCoords D y) := by
  simp only [LinearInequality.holds_iff, liftIneq_bound]
  suffices h : ∑ v : V, (liftIneq D q).coeffs v * y v =
      ∑ v : {v : V // v ∉ D}, q.coeffs v * dropCoords D y v by
    rw [h]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ D)]
  have hzero :
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ D), (liftIneq D q).coeffs v * y v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [liftIneq_coeffs_mem q (Finset.mem_filter.mp hv).2, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_bij' (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) (fun v _ ↦ v.1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun v hv ↦ ?_
  rw [liftIneq_coeffs_notMem q (Finset.mem_filter.mp hv).2, dropCoords_apply]

/-- When all `D`-coefficients of `q` vanish, `restrictIneq D q` holds at `dropCoords D y` if and
only if `q` holds at `y`. -/
theorem restrictIneq_holds_iff_of_coeffs_eq_zero {V K : Type*} [Fintype V] [DecidableEq V]
    [Semiring K] [PartialOrder K] {D : Finset V} {q : LinearInequality V K}
    (hzero : ∀ v ∈ D, q.coeffs v = 0) (y : V → K) :
    (restrictIneq D q).Holds (dropCoords D y) ↔ q.Holds y := by
  have hlift : liftIneq D (restrictIneq D q) = q := by
    ext v
    · by_cases hv : v ∈ D
      · rw [liftIneq_coeffs_mem _ hv, hzero v hv]
      · rw [liftIneq_coeffs_notMem _ hv, restrictIneq_coeffs]
    · rfl
  rw [← liftIneq_holds_iff D (restrictIneq D q) y, hlift]

/-- An inequality `q` on `{v : V // v ∉ D}` is valid on the coordinate projection
`dropCoords D '' solutionSet S` if and only if `liftIneq D q` is implied by `S`. -/
theorem impliedBy_image_dropCoords_iff {V K : Type*} [Fintype V] [DecidableEq V] [Semiring K]
    [PartialOrder K] (S : List (LinearInequality V K)) (D : Finset V)
    (q : LinearInequality {v : V // v ∉ D} K) :
    (∀ x ∈ dropCoords D '' solutionSet S, q.Holds x) ↔ ImpliedBy (liftIneq D q) S := by
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    impliedBy_iff, liftIneq_holds_iff]

end MatrixBridge

/-! ### 2. Singly Exponential Projection Description Theorems -/

section ProjectionComplexity

private lemma exists_weights_of_impliedBy_of_hull_eq {V K : Type*} [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : List (LinearInequality V K)} {D : Finset V} {E : Finset (Fin S.length → K)}
    (hEhull : PointedCone.hull K (E : Set (Fin S.length → K)) =
      projectionCone (systemMatrix S) D)
    (hne : (solutionSet S).Nonempty) {q : LinearInequality V K}
    (hzero : ∀ v ∈ D, q.coeffs v = 0) (himp : ImpliedBy q S) :
    ∃ alpha : E → K,
      (∀ ρ : E, 0 ≤ alpha ρ) ∧
      (∀ v, q.coeffs v = ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).coeffs v) ∧
      ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).bound ≤ q.bound := by
  classical
  obtain ⟨y₀, hy₀⟩ := hne
  have hfeas : ∃ y : V → K, systemMatrix S *ᵥ y ≤ systemRhs S :=
    ⟨y₀, (mulVec_systemMatrix_le_systemRhs_iff S y₀).mpr hy₀⟩
  have hvalid : ∀ y : V → K, systemMatrix S *ᵥ y ≤ systemRhs S → q.coeffs ⬝ᵥ y ≤ q.bound :=
    fun y hy ↦ (LinearInequality.holds_iff _ _).mp
      (impliedBy_iff.mp himp y ((mulVec_systemMatrix_le_systemRhs_iff S y).mp hy))
  obtain ⟨lam, hlam0, hlam_eq, hlam_bd⟩ :=
    ((systemMatrix S).farkas_affine hfeas q.coeffs q.bound).mp hvalid
  have hlamCone : lam ∈ projectionCone (systemMatrix S) D := by
    rw [mem_projectionCone_iff]
    refine ⟨hlam0, fun v hv ↦ ?_⟩
    rw [hlam_eq, hzero v hv]
  rw [← hEhull, PointedCone.mem_hull_set] at hlamCone
  obtain ⟨c, hcSupp, hcNonneg, hcSum⟩ := hlamCone
  have hcsumE : ∑ ρ ∈ E, c ρ • ρ = lam := by
    rw [← hcSum, Finsupp.sum]
    exact (Finset.sum_subset hcSupp fun ρ _ hρ ↦ by
      rw [Finsupp.notMem_support_iff.mp hρ, zero_smul]).symm
  refine ⟨fun ρ ↦ c ρ.1, fun ρ ↦ hcNonneg ρ.1, fun v ↦ ?_, ?_⟩
  · have hq : q.coeffs v = ((systemMatrix S)ᵀ *ᵥ ∑ ρ : E, c ρ.1 • ρ.1) v := by
      rw [← hlam_eq, ← hcsumE, ← Finset.sum_coe_sort E (fun ρ ↦ c ρ • ρ)]
    rw [hq]
    have hmul : (systemMatrix S)ᵀ *ᵥ ∑ ρ : E, c ρ.1 • ρ.1 =
        ∑ ρ : E, c ρ.1 • ((systemMatrix S)ᵀ *ᵥ ρ.1) := by
      ext w
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
      ring
    rw [hmul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [nonnegCombIneq_coeffs]
  · calc ∑ ρ : E, c ρ.1 * (nonnegCombIneq S ρ.1).bound
        = ∑ ρ : E, c ρ.1 * (ρ.1 ⬝ᵥ systemRhs S) := rfl
      _ = (∑ ρ : E, c ρ.1 • ρ.1) ⬝ᵥ systemRhs S := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = lam ⬝ᵥ systemRhs S := by rw [Finset.sum_coe_sort E (fun ρ ↦ c ρ • ρ), hcsumE]
      _ ≤ q.bound := hlam_bd

private lemma holds_of_forall_nonnegComb {V K : Type*} [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : List (LinearInequality V K)} {E : Finset (Fin S.length → K)}
    {alpha : E → K} (halpha : ∀ ρ : E, 0 ≤ alpha ρ)
    {q : LinearInequality V K}
    (hcoeffs : ∀ v, q.coeffs v = ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).coeffs v)
    (hbound : ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).bound ≤ q.bound)
    {y : V → K} (hy : ∀ ρ ∈ E, (nonnegCombIneq S ρ).Holds y) :
    q.Holds y := by
  rw [LinearInequality.holds_iff]
  have hsum : ∑ v : V, q.coeffs v * y v =
      ∑ ρ : E, alpha ρ * ∑ v : V, (nonnegCombIneq S ρ.1).coeffs v * y v := by
    calc ∑ v : V, q.coeffs v * y v
        = ∑ v : V, (∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).coeffs v) * y v := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [hcoeffs v]
      _ = ∑ v : V, ∑ ρ : E, alpha ρ * ((nonnegCombIneq S ρ.1).coeffs v * y v) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun ρ _ ↦ mul_assoc _ _ _
      _ = ∑ ρ : E, ∑ v : V, alpha ρ * ((nonnegCombIneq S ρ.1).coeffs v * y v) :=
            Finset.sum_comm
      _ = ∑ ρ : E, alpha ρ * ∑ v : V, (nonnegCombIneq S ρ.1).coeffs v * y v := by
            refine Finset.sum_congr rfl fun ρ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]
  calc ∑ ρ : E, alpha ρ * ∑ v : V, (nonnegCombIneq S ρ.1).coeffs v * y v
      ≤ ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).bound := by
          refine Finset.sum_le_sum fun ρ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left ((LinearInequality.holds_iff _ _).mp (hy ρ.1 ρ.2))
            (halpha ρ)
    _ ≤ q.bound := hbound

/-- **Part 1 (Extreme-ray valid inequality decomposition).** When `S` is feasible and `q` is
implied by `S` with vanishing `D`-coefficients, `q` is dominated by a nonnegative linear
combination of at most `∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k` valid
inequalities `nonnegCombIneq S ρ`, each having `0 ≤ ρ`, `((systemMatrix S)ᵀ *ᵥ ρ)` vanishing on
`D`, and support size at most `D.card + 1`. -/
theorem exists_comb_card_support_le_of_impliedBy {V K : Type*} [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : List (LinearInequality V K)} (hne : (solutionSet S).Nonempty) (D : Finset V)
    {q : LinearInequality V K} (hzero : ∀ v ∈ D, q.coeffs v = 0) (himp : ImpliedBy q S) :
    ∃ (E : Finset (Fin S.length → K)) (alpha : E → K),
      (∀ ρ ∈ E, 0 ≤ ρ ∧ (∀ v ∈ D, ((systemMatrix S)ᵀ *ᵥ ρ) v = 0) ∧
        (Finset.univ.filter fun i ↦ ρ i ≠ 0).card ≤ D.card + 1 ∧
        ImpliedBy (nonnegCombIneq S ρ) S) ∧
      E.card ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k ∧
      (∀ ρ : E, 0 ≤ alpha ρ) ∧
      (∀ v, q.coeffs v = ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).coeffs v) ∧
      ∑ ρ : E, alpha ρ * (nonnegCombIneq S ρ.1).bound ≤ q.bound := by
  obtain ⟨E, hEhull, hEprop, _, hEcard⟩ :=
    exists_finset_generators_projectionCone (systemMatrix S) D
  obtain ⟨alpha, halpha, hcoeffs, hbound⟩ :=
    exists_weights_of_impliedBy_of_hull_eq hEhull hne hzero himp
  refine ⟨E, alpha, fun ρ hρ ↦ ?_, ?_, halpha, hcoeffs, hbound⟩
  · have hmemCone : ρ ∈ projectionCone (systemMatrix S) D := by
      rw [← hEhull]
      exact PointedCone.subset_hull hρ
    rw [mem_projectionCone_iff] at hmemCone
    exact ⟨hmemCone.1, hmemCone.2, (hEprop ρ hρ).2, nonnegCombIneq_impliedBy S hmemCone.1⟩
  · simpa [Fintype.card_fin] using hEcard

/-- **Part 2 (Singly exponential description of the projection).** Whenever `solutionSet S` is
nonempty, the coordinate projection `dropCoords D '' solutionSet S` is the solution set of a
system `P_sys` of at most `∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k` linear
inequalities. -/
theorem exists_projection_system_card_le {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : List (LinearInequality V K)} (hne : (solutionSet S).Nonempty) (D : Finset V) :
    ∃ P_sys : List (LinearInequality {v : V // v ∉ D} K),
      solutionSet P_sys = dropCoords D '' solutionSet S ∧
      P_sys.length ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k := by
  classical
  obtain ⟨E, hEhull, _, _, hEcard⟩ :=
    exists_finset_generators_projectionCone (systemMatrix S) D
  let P_sys : List (LinearInequality {v : V // v ∉ D} K) :=
    E.toList.map fun ρ ↦ restrictIneq D (nonnegCombIneq S ρ)
  refine ⟨P_sys, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      let y : V → K := fun v ↦ if hv : v ∈ D then 0 else x ⟨v, hv⟩
      have hdrop : dropCoords D y = x := by
        ext ⟨v, hv⟩
        simp [dropCoords_apply, y, hv]
      have helim : y ∈ solutionSet (elimList S D.toList) := by
        rw [mem_solutionSet_iff]
        intro q hq
        have hzero : ∀ v ∈ D, q.coeffs v = 0 := fun v hv ↦
          coeffs_eq_zero_of_mem_elimList (Finset.mem_toList.mpr hv) hq
        have himp : ImpliedBy q S := impliedBy_iff.mpr fun z hz ↦
          mem_solutionSet_iff.mp
            ((mem_solutionSet_elimList_iff S D.toList z).mpr ⟨z, hz, fun _ _ ↦ rfl⟩) q hq
        obtain ⟨alpha, halpha, hcoeffs, hbound⟩ :=
          exists_weights_of_impliedBy_of_hull_eq hEhull hne hzero himp
        refine holds_of_forall_nonnegComb halpha hcoeffs hbound fun ρ hρ ↦ ?_
        have hρCone : ρ ∈ projectionCone (systemMatrix S) D := by
          rw [← hEhull]
          exact PointedCone.subset_hull hρ
        have hρZero : ∀ v ∈ D, (nonnegCombIneq S ρ).coeffs v = 0 :=
          (mem_projectionCone_iff.mp hρCone).2
        have hrMem : restrictIneq D (nonnegCombIneq S ρ) ∈ P_sys :=
          List.mem_map.mpr ⟨ρ, Finset.mem_toList.mpr hρ, rfl⟩
        have hrHolds : (restrictIneq D (nonnegCombIneq S ρ)).Holds (dropCoords D y) := by
          rw [hdrop]
          exact mem_solutionSet_iff.mp hx _ hrMem
        exact (restrictIneq_holds_iff_of_coeffs_eq_zero hρZero y).mp hrHolds
      have himg := image_dropCoords_elimList S D.toList
      have htoFinset : D.toList.toFinset = D := by ext v; simp
      rw [htoFinset] at himg
      rw [← hdrop, ← himg]
      exact ⟨y, helim, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_solutionSet_iff]
      intro r hr
      obtain ⟨ρ, hρList, rfl⟩ := List.mem_map.mp hr
      have hρCone : ρ ∈ projectionCone (systemMatrix S) D := by
        rw [← hEhull]
        exact PointedCone.subset_hull (Finset.mem_toList.mp hρList)
      have hρProp := mem_projectionCone_iff.mp hρCone
      have hImplied : (nonnegCombIneq S ρ).Holds y :=
        impliedBy_iff.mp (nonnegCombIneq_impliedBy S hρProp.1) y hy
      exact (restrictIneq_holds_iff_of_coeffs_eq_zero hρProp.2 y).mpr hImplied
  · simp only [P_sys, List.length_map, Finset.length_toList]
    simpa [Fintype.card_fin] using hEcard

private lemma coeffs_ne_zero_of_irredundant {W K : Type*} [Fintype W]
    [Semiring K] [PartialOrder K]
    {Q : List (LinearInequality W K)} (hne : (solutionSet Q).Nonempty)
    (hirr : Irredundant Q) (i : Fin Q.length) : Q[i].coeffs ≠ 0 := by
  intro hzero
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀Holds : Q[i].Holds x₀ := mem_solutionSet_iff.mp hx₀ Q[i] (List.getElem_mem i.2)
  have hbound : 0 ≤ Q[i].bound := by
    rw [LinearInequality.holds_iff, hzero] at hx₀Holds
    simpa using hx₀Holds
  apply irredundant_iff.mp hirr i
  rw [impliedBy_iff]
  intro z _
  rw [LinearInequality.holds_iff, hzero]
  simpa using hbound

private lemma exists_strict_point_of_affineSpan_eq_top {W K : Type*} [Fintype W]
    [Field K] [LinearOrder K]
    {Q : List (LinearInequality W K)} (hne : (solutionSet Q).Nonempty)
    (hirr : Irredundant Q) (hfull : affineSpan K (solutionSet Q) = ⊤)
    (i : Fin Q.length) :
    ∃ p ∈ solutionSet Q, Q[i].coeffs ⬝ᵥ p < Q[i].bound := by
  classical
  by_contra hno
  push Not at hno
  have heq : ∀ p ∈ solutionSet Q, Q[i].coeffs ⬝ᵥ p = Q[i].bound := fun p hp ↦
    le_antisymm
      ((LinearInequality.holds_iff _ _).mp (mem_solutionSet_iff.mp hp Q[i] (List.getElem_mem i.2)))
      (hno p hp)
  let H : AffineSubspace K (W → K) :=
    { carrier := {p | Q[i].coeffs ⬝ᵥ p = Q[i].bound}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, hp₁, hp₂, hp₃,
          sub_self, mul_zero, zero_add] }
  have hle : affineSpan K (solutionSet Q) ≤ H := affineSpan_le.mpr heq
  rw [hfull] at hle
  have hAll : ∀ p : W → K, Q[i].coeffs ⬝ᵥ p = Q[i].bound := fun p ↦
    hle (AffineSubspace.mem_top K (W → K) p)
  have hb0 : Q[i].bound = 0 := by
    have h0 := hAll 0
    simpa [dotProduct] using h0.symm
  apply coeffs_ne_zero_of_irredundant hne hirr i
  ext w
  have hw := hAll (Pi.single w 1)
  rw [hb0] at hw
  simpa using hw

private lemma exists_strict_interior_point {W K : Type*} [Fintype W]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : List (LinearInequality W K)} (hlen : 0 < Q.length)
    (hne : (solutionSet Q).Nonempty) (hirr : Irredundant Q)
    (hfull : affineSpan K (solutionSet Q) = ⊤) :
    ∃ y₀ ∈ solutionSet Q, ∀ j : Fin Q.length, Q[j].coeffs ⬝ᵥ y₀ < Q[j].bound := by
  choose p hp_mem hp_lt using fun i : Fin Q.length ↦
    exists_strict_point_of_affineSpan_eq_top hne hirr hfull i
  let y₀ : W → K := (Q.length : K)⁻¹ • ∑ i : Fin Q.length, p i
  have hNpos : (0 : K) < (Q.length : K) := Nat.cast_pos.mpr hlen
  have hstrict : ∀ j : Fin Q.length, Q[j].coeffs ⬝ᵥ y₀ < Q[j].bound := by
    intro j
    have hdot : Q[j].coeffs ⬝ᵥ y₀ = (Q.length : K)⁻¹ * ∑ i : Fin Q.length, Q[j].coeffs ⬝ᵥ p i := by
      rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    have hsum_lt : ∑ i : Fin Q.length, Q[j].coeffs ⬝ᵥ p i <
        ∑ _i : Fin Q.length, Q[j].bound := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, hp_lt j⟩
      exact (LinearInequality.holds_iff _ _).mp
        (mem_solutionSet_iff.mp (hp_mem i) Q[j] (List.getElem_mem j.2))
    have hrhs : ∑ _i : Fin Q.length, Q[j].bound = (Q.length : K) * Q[j].bound := by
      simp [nsmul_eq_mul]
    rw [hdot]
    calc (Q.length : K)⁻¹ * ∑ i : Fin Q.length, Q[j].coeffs ⬝ᵥ p i
        < (Q.length : K)⁻¹ * ((Q.length : K) * Q[j].bound) := by
            rw [← hrhs]
            exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNpos)
      _ = Q[j].bound := inv_mul_cancel_left₀ hNpos.ne' (Q[j].bound)
  refine ⟨y₀, mem_solutionSet_iff.mpr fun q hq ↦ ?_, hstrict⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  exact (LinearInequality.holds_iff _ _).mpr (hstrict ⟨j, hj⟩).le

private lemma getElem_mem_eraseIdx_of_ne {α : Type*} {L : List α} {i j : Fin L.length}
    (hne : j ≠ i) : L[j] ∈ L.eraseIdx i := by
  have hij : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
  have hlen_eq : (L.eraseIdx i.1).length = L.length - 1 := List.length_eraseIdx_of_lt i.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlen : j.1 < (L.eraseIdx i.1).length := by omega
    have heq : (L.eraseIdx i.1)[j.1] = L[j.1] := List.getElem_eraseIdx_of_lt hlen hlt
    exact heq ▸ List.getElem_mem hlen
  · have hlen : j.1 - 1 < (L.eraseIdx i.1).length := by omega
    have heq : (L.eraseIdx i.1)[j.1 - 1] = L[j.1] := by
      rw [List.getElem_eraseIdx_of_ge hlen (by omega)]
      congr 1
      omega
    exact heq ▸ List.getElem_mem hlen

private lemma exists_facet_witness_point {W K : Type*} [Fintype W]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : List (LinearInequality W K)} (hirr : Irredundant Q)
    {y₀ : W → K} (hy₀_strict : ∀ j : Fin Q.length, Q[j].coeffs ⬝ᵥ y₀ < Q[j].bound)
    (i : Fin Q.length) :
    ∃ w ∈ solutionSet Q,
      Q[i].coeffs ⬝ᵥ w = Q[i].bound ∧
      ∀ j : Fin Q.length, j ≠ i → Q[j].coeffs ⬝ᵥ w < Q[j].bound := by
  have hnot : ¬ ImpliedBy Q[i] (Q.eraseIdx i) := irredundant_iff.mp hirr i
  rw [impliedBy_iff] at hnot
  push Not at hnot
  obtain ⟨z, hz_mem, hz_not⟩ := hnot
  rw [LinearInequality.holds_iff] at hz_not
  have hz_gt : Q[i].bound < Q[i].coeffs ⬝ᵥ z := not_le.mp hz_not
  let a : K := Q[i].bound - Q[i].coeffs ⬝ᵥ y₀
  let b : K := Q[i].coeffs ⬝ᵥ z - Q[i].bound
  have ha_pos : 0 < a := sub_pos.mpr (hy₀_strict i)
  have hb_pos : 0 < b := sub_pos.mpr hz_gt
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  let t : K := a / (a + b)
  have ht_pos : 0 < t := div_pos ha_pos hab_pos
  have h1mt : 1 - t = b / (a + b) := by
    dsimp [t]
    field_simp [hab_pos.ne']
    ring
  have h1mt_pos : 0 < 1 - t := by rw [h1mt]; exact div_pos hb_pos hab_pos
  let w : W → K := (1 - t) • y₀ + t • z
  have htight : Q[i].coeffs ⬝ᵥ w = Q[i].bound := by
    have hy_eq : Q[i].coeffs ⬝ᵥ y₀ = Q[i].bound - a := by dsimp [a]; ring
    have hz_eq : Q[i].coeffs ⬝ᵥ z = Q[i].bound + b := by dsimp [b]; ring
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hy_eq, hz_eq, h1mt]
    dsimp [t]
    field_simp [hab_pos.ne']
    ring
  have hstrict : ∀ j : Fin Q.length, j ≠ i → Q[j].coeffs ⬝ᵥ w < Q[j].bound := by
    intro j hj
    have h1 : (1 - t) * (Q[j].coeffs ⬝ᵥ y₀) < (1 - t) * Q[j].bound :=
      mul_lt_mul_of_pos_left (hy₀_strict j) h1mt_pos
    have hz_le : Q[j].coeffs ⬝ᵥ z ≤ Q[j].bound :=
      (LinearInequality.holds_iff _ _).mp
        (mem_solutionSet_iff.mp hz_mem Q[j] (getElem_mem_eraseIdx_of_ne hj))
    have h2 : t * (Q[j].coeffs ⬝ᵥ z) ≤ t * Q[j].bound :=
      mul_le_mul_of_nonneg_left hz_le ht_pos.le
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  have hw_mem : w ∈ solutionSet Q := by
    rw [mem_solutionSet_iff]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    by_cases hji : (⟨j, hj⟩ : Fin Q.length) = i
    · rw [← hji] at htight
      exact (LinearInequality.holds_iff _ _).mpr htight.le
    · exact (LinearInequality.holds_iff _ _).mpr (hstrict ⟨j, hj⟩ hji).le
  exact ⟨w, hw_mem, htight, hstrict⟩

private lemma eq_pos_smul_ineq_of_tight_at_facet_witness {W K : Type*} [Fintype W]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : List (LinearInequality W K)} {y₀ w : W → K} {i : Fin Q.length}
    {r : LinearInequality W K} (hy₀_mem : y₀ ∈ solutionSet Q)
    (hy₀_strict : Q[i].coeffs ⬝ᵥ y₀ < Q[i].bound)
    (hQi_ne : Q[i].coeffs ≠ 0) (hw_tight : Q[i].coeffs ⬝ᵥ w = Q[i].bound)
    (hw_strict : ∀ j : Fin Q.length, j ≠ i → Q[j].coeffs ⬝ᵥ w < Q[j].bound)
    (hr_tight : r.coeffs ⬝ᵥ w = r.bound) (hr_valid : ∀ x ∈ solutionSet Q, r.Holds x)
    (hr_ne : r.coeffs ≠ 0) :
    ∃ c : K, 0 < c ∧ r.coeffs = c • Q[i].coeffs ∧ r.bound = c * Q[i].bound := by
  classical
  have hker : ∀ v : W → K, Q[i].coeffs ⬝ᵥ v = 0 → r.coeffs ⬝ᵥ v = 0 := by
    intro v hv
    let J : Finset (Fin Q.length) := Finset.univ.erase i
    let g : Fin Q.length → K := fun j ↦ Q[j].bound - Q[j].coeffs ⬝ᵥ w
    let ε : K := if hJ : J.Nonempty then
      (1 + J.sup' hJ fun j ↦ |Q[j].coeffs ⬝ᵥ v| / g j)⁻¹ else 1
    have hg_pos : ∀ j ∈ J, 0 < g j := fun j hj ↦
      sub_pos.mpr (hw_strict j (Finset.ne_of_mem_erase hj))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hJ
      · rw [inv_pos]
        obtain ⟨j₀, hj₀⟩ := hJ
        have h0 : 0 ≤ |Q[j₀].coeffs ⬝ᵥ v| / g j₀ :=
          div_nonneg (abs_nonneg _) (hg_pos j₀ hj₀).le
        exact lt_add_of_pos_of_le zero_lt_one
          (h0.trans (Finset.le_sup' (fun j ↦ |Q[j].coeffs ⬝ᵥ v| / g j) hj₀))
      · exact zero_lt_one
    have hε_le : ∀ j ∈ J, ε * |Q[j].coeffs ⬝ᵥ v| ≤ g j := by
      intro j hj
      have hJ : J.Nonempty := ⟨j, hj⟩
      let B : K := 1 + J.sup' hJ fun k ↦ |Q[k].coeffs ⬝ᵥ v| / g k
      have hBpos : 0 < B := by
        have h0 : 0 ≤ |Q[j].coeffs ⬝ᵥ v| / g j := div_nonneg (abs_nonneg _) (hg_pos j hj).le
        exact lt_add_of_pos_of_le zero_lt_one
          (h0.trans (Finset.le_sup' (fun k ↦ |Q[k].coeffs ⬝ᵥ v| / g k) hj))
      have hε_eq : ε = B⁻¹ := by dsimp only [ε, B]; split_ifs; rfl
      have hdiv : |Q[j].coeffs ⬝ᵥ v| / g j ≤ B :=
        (Finset.le_sup' (fun k ↦ |Q[k].coeffs ⬝ᵥ v| / g k) hj).trans
          (le_add_of_nonneg_left zero_le_one)
      have hmul : |Q[j].coeffs ⬝ᵥ v| ≤ B * g j := (div_le_iff₀ (hg_pos j hj)).mp hdiv
      rw [hε_eq]
      calc B⁻¹ * |Q[j].coeffs ⬝ᵥ v| ≤ B⁻¹ * (B * g j) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hBpos.le)
        _ = g j := inv_mul_cancel_left₀ hBpos.ne' (g j)
    have hplus : w + ε • v ∈ solutionSet Q := by
      rw [mem_solutionSet_iff]
      intro q hq
      obtain ⟨j, rfl⟩ : ∃ j : Fin Q.length, Q[j] = q := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        exact ⟨⟨k, hk⟩, rfl⟩
      rw [LinearInequality.holds_iff]
      change Q[j].coeffs ⬝ᵥ (w + ε • v) ≤ Q[j].bound
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hji : j = i
      · rw [hji, hw_tight, hv, mul_zero, add_zero]
      · have hjJ : j ∈ J := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
        have h1 : ε * (Q[j].coeffs ⬝ᵥ v) ≤ ε * |Q[j].coeffs ⬝ᵥ v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        have h2 : ε * (Q[j].coeffs ⬝ᵥ v) ≤ Q[j].bound - Q[j].coeffs ⬝ᵥ w :=
          h1.trans (hε_le j hjJ)
        linarith
    have hminus : w - ε • v ∈ solutionSet Q := by
      rw [mem_solutionSet_iff]
      intro q hq
      obtain ⟨j, rfl⟩ : ∃ j : Fin Q.length, Q[j] = q := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        exact ⟨⟨k, hk⟩, rfl⟩
      rw [LinearInequality.holds_iff]
      change Q[j].coeffs ⬝ᵥ (w - ε • v) ≤ Q[j].bound
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      by_cases hji : j = i
      · rw [hji, hw_tight, hv, mul_zero, sub_zero]
      · have hjJ : j ∈ J := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
        have h1 : -(ε * (Q[j].coeffs ⬝ᵥ v)) ≤ ε * |Q[j].coeffs ⬝ᵥ v| := by
          calc -(ε * (Q[j].coeffs ⬝ᵥ v))
              = ε * (-(Q[j].coeffs ⬝ᵥ v)) := by ring
            _ ≤ ε * |Q[j].coeffs ⬝ᵥ v| :=
                mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
        have h2 : -(ε * (Q[j].coeffs ⬝ᵥ v)) ≤ Q[j].bound - Q[j].coeffs ⬝ᵥ w :=
          h1.trans (hε_le j hjJ)
        linarith
    have hp : r.coeffs ⬝ᵥ (w + ε • v) ≤ r.bound :=
      (LinearInequality.holds_iff _ _).mp (hr_valid (w + ε • v) hplus)
    have hm : r.coeffs ⬝ᵥ (w - ε • v) ≤ r.bound :=
      (LinearInequality.holds_iff _ _).mp (hr_valid (w - ε • v) hminus)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hr_tight] at hp
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hr_tight] at hm
    have hmul0 : ε * (r.coeffs ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hε_pos.ne'
  have hex : ∃ w₀ : W, Q[i].coeffs w₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hQi_ne (funext hno)
  obtain ⟨w₀, hw₀⟩ := hex
  let c : K := r.coeffs w₀ / Q[i].coeffs w₀
  have hc_coeffs : r.coeffs = c • Q[i].coeffs := by
    ext u
    let v : W → K := Q[i].coeffs w₀ • Pi.single u 1 - Q[i].coeffs u • Pi.single w₀ 1
    have hv_ker : Q[i].coeffs ⬝ᵥ v = 0 := by
      simp [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
    have hr_v := hker v hv_ker
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hr_v
    rw [Pi.smul_apply, smul_eq_mul, show c = r.coeffs w₀ / Q[i].coeffs w₀ from rfl]
    field_simp [hw₀]
    linarith
  have hc_bound : r.bound = c * Q[i].bound := by
    rw [← hr_tight, hc_coeffs, smul_dotProduct, smul_eq_mul, hw_tight]
  have hy₀_holds : r.coeffs ⬝ᵥ y₀ ≤ r.bound :=
    (LinearInequality.holds_iff _ _).mp (hr_valid y₀ hy₀_mem)
  rw [hc_coeffs, hc_bound, smul_dotProduct, smul_eq_mul] at hy₀_holds
  have hdiff_pos : 0 < Q[i].bound - Q[i].coeffs ⬝ᵥ y₀ := sub_pos.mpr hy₀_strict
  have hprod_nonneg : 0 ≤ c * (Q[i].bound - Q[i].coeffs ⬝ᵥ y₀) := by linarith
  have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left hprod_nonneg hdiff_pos
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hr_ne
    rw [hc_coeffs, hc0, zero_smul]
  exact ⟨c, lt_of_le_of_ne hc_nonneg hc_ne.symm, hc_coeffs, hc_bound⟩

/-- **Part 3 (Full-dimensional irredundant description bound).** When `solutionSet S` is nonempty
and `dropCoords D '' solutionSet S` is full-dimensional (`affineSpan = ⊤`), every irredundant
inequality list `Q` defining `dropCoords D '' solutionSet S` satisfies
`Q.length ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k`. -/
theorem length_le_of_irredundant_affineSpan_eq_top {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : List (LinearInequality V K)} (hne : (solutionSet S).Nonempty) (D : Finset V)
    (hfull : affineSpan K (dropCoords D '' solutionSet S) = ⊤)
    {Q : List (LinearInequality {v : V // v ∉ D} K)}
    (hQ_sol : solutionSet Q = dropCoords D '' solutionSet S)
    (hQ_irr : Irredundant Q) :
    Q.length ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k := by
  by_cases hlen : Q.length = 0
  · rw [hlen]
    exact Nat.zero_le _
  have hlen_pos : 0 < Q.length := Nat.pos_of_ne_zero hlen
  obtain ⟨P_sys, hP_sol, hP_len⟩ := exists_projection_system_card_le hne D
  have hPQ : solutionSet P_sys = solutionSet Q := hP_sol.trans hQ_sol.symm
  have hQ_ne : (solutionSet Q).Nonempty := by
    rw [hQ_sol]
    obtain ⟨y, hy⟩ := hne
    exact ⟨dropCoords D y, y, hy, rfl⟩
  have hQ_full : affineSpan K (solutionSet Q) = ⊤ := hQ_sol ▸ hfull
  obtain ⟨y₀, hy₀_mem, hy₀_strict⟩ :=
    exists_strict_interior_point hlen_pos hQ_ne hQ_irr hQ_full
  have hmatch : ∀ i : Fin Q.length, ∃ (r : Fin P_sys.length) (w : {v : V // v ∉ D} → K)
      (c : K), 0 < c ∧
      (Q[i].coeffs ⬝ᵥ w = Q[i].bound) ∧
      (∀ j : Fin Q.length, j ≠ i → Q[j].coeffs ⬝ᵥ w < Q[j].bound) ∧
      P_sys[r].coeffs = c • Q[i].coeffs ∧ P_sys[r].bound = c * Q[i].bound ∧
      P_sys[r].coeffs ⬝ᵥ w = P_sys[r].bound := by
    intro i
    obtain ⟨w, hw_mem, hw_tight, hw_strict⟩ :=
      exists_facet_witness_point hQ_irr hy₀_strict i
    have hfeas : ∃ x : {v : V // v ∉ D} → K, systemMatrix P_sys *ᵥ x ≤ systemRhs P_sys :=
      ⟨y₀, (mulVec_systemMatrix_le_systemRhs_iff P_sys y₀).mpr (hPQ ▸ hy₀_mem)⟩
    have hvalidP : ∀ x, systemMatrix P_sys *ᵥ x ≤ systemRhs P_sys →
        Q[i].coeffs ⬝ᵥ x ≤ Q[i].bound := by
      intro x hx
      have hxQ : x ∈ solutionSet Q :=
        hPQ ▸ (mulVec_systemMatrix_le_systemRhs_iff P_sys x).mp hx
      exact (LinearInequality.holds_iff _ _).mp
        (mem_solutionSet_iff.mp hxQ Q[i] (List.getElem_mem i.2))
    obtain ⟨u, hu0, hu_eq, hu_bd⟩ :=
      ((systemMatrix P_sys).farkas_affine hfeas Q[i].coeffs Q[i].bound).mp hvalidP
    have hQi_ne : Q[i].coeffs ≠ 0 := coeffs_ne_zero_of_irredundant hQ_ne hQ_irr i
    have hex_r : ∃ r : Fin P_sys.length, u r ≠ 0 ∧ P_sys[r].coeffs ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hQi_ne
      rw [← hu_eq]
      ext v
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, systemMatrix_apply,
        Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hur : u r = 0
      · simp [hur]
      · have hr0 : P_sys[r].coeffs v = 0 := congrFun (hno r hur) v
        change P_sys[r].coeffs v * u r = 0
        rw [hr0, zero_mul]
    obtain ⟨r, hur_ne, hr_ne⟩ := hex_r
    have hur_pos : 0 < u r := lt_of_le_of_ne (hu0 r) hur_ne.symm
    have hwP : systemMatrix P_sys *ᵥ w ≤ systemRhs P_sys :=
      (mulVec_systemMatrix_le_systemRhs_iff P_sys w).mpr (hPQ ▸ hw_mem)
    have hsum_eq : ∑ s : Fin P_sys.length, u s * (P_sys[s].bound - P_sys[s].coeffs ⬝ᵥ w) = 0 := by
      have hpair : ((systemMatrix P_sys)ᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (systemMatrix P_sys *ᵥ w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      have h1 : Q[i].bound = u ⬝ᵥ (systemMatrix P_sys *ᵥ w) := by
        rw [← hw_tight, ← hu_eq, hpair]
      have h2 : u ⬝ᵥ (systemMatrix P_sys *ᵥ w) ≤ u ⬝ᵥ systemRhs P_sys :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hwP s) (hu0 s)
      have hdiff : u ⬝ᵥ systemRhs P_sys - u ⬝ᵥ (systemMatrix P_sys *ᵥ w) = 0 := by linarith
      rw [← hdiff]
      simp only [dotProduct, Matrix.mulVec, systemMatrix_apply, systemRhs_apply, mul_sub,
        Finset.sum_sub_distrib]
    have hterm_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin P_sys.length)),
        0 ≤ u s * (P_sys[s].bound - P_sys[s].coeffs ⬝ᵥ w) := by
      intro s _
      exact mul_nonneg (hu0 s) (sub_nonneg.mpr (by simpa [Matrix.mulVec] using hwP s))
    have hterm_zero : u r * (P_sys[r].bound - P_sys[r].coeffs ⬝ᵥ w) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq r (Finset.mem_univ r)
    have hr_tight : P_sys[r].coeffs ⬝ᵥ w = P_sys[r].bound := by
      have hdiff0 := (mul_eq_zero.mp hterm_zero).resolve_left hur_pos.ne'
      linarith
    have hr_valid : ∀ x ∈ solutionSet Q, P_sys[r].Holds x := fun x hx ↦
      mem_solutionSet_iff.mp (hPQ.symm ▸ hx) P_sys[r] (List.getElem_mem r.2)
    obtain ⟨c, hc_pos, hc_coeffs, hc_bound⟩ := eq_pos_smul_ineq_of_tight_at_facet_witness
      hy₀_mem (hy₀_strict i) hQi_ne hw_tight hw_strict hr_tight hr_valid hr_ne
    exact ⟨r, w, c, hc_pos, hw_tight, hw_strict, hc_coeffs, hc_bound, hr_tight⟩
  choose r w c hc_pos _hw_tight hw_strict hc_coeffs hc_bound hr_tight using hmatch
  have hinj : Function.Injective r := by
    intro i₁ i₂ hreq
    by_contra hne_i
    have hstrict1 : Q[i₁].coeffs ⬝ᵥ w i₂ < Q[i₁].bound := hw_strict i₂ i₁ hne_i
    have hlt : P_sys[r i₁].coeffs ⬝ᵥ w i₂ < P_sys[r i₁].bound := by
      rw [hc_coeffs i₁, hc_bound i₁, smul_dotProduct, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hstrict1 (hc_pos i₁)
    have hPeq : P_sys[r i₁] = P_sys[r i₂] :=
      congrArg (fun k : Fin P_sys.length ↦ P_sys[k]) hreq
    rw [hPeq] at hlt
    exact hlt.ne (hr_tight i₂)
  calc Q.length = Fintype.card (Fin Q.length) := (Fintype.card_fin Q.length).symm
    _ ≤ Fintype.card (Fin P_sys.length) := Fintype.card_le_of_injective r hinj
    _ = P_sys.length := Fintype.card_fin P_sys.length
    _ ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k := hP_len

end ProjectionComplexity

/-! ### 3. Concrete Non-Vacuity Witness on `Fin 3 → ℚ` -/

section Witnesses

/-- Concrete full-dimensional projection witness on `Fin 3 → ℚ`: eliminating coordinate `2` from a
4-inequality system projects onto a full-dimensional 2D triangle described by 3 irredundant
inequalities, satisfying `Q.length ≤ ∑ k ∈ Finset.Icc 1 2, Nat.choose S.length k`. -/
private theorem exists_projection_bound_witness_fin3 :
    ∃ (S : List (LinearInequality (Fin 3) ℚ)) (D : Finset (Fin 3))
      (Q : List (LinearInequality {v : Fin 3 // v ∉ D} ℚ)),
      D.card = 1 ∧
      (solutionSet S).Nonempty ∧
      affineSpan ℚ (dropCoords D '' solutionSet S) = ⊤ ∧
      solutionSet Q = dropCoords D '' solutionSet S ∧
      Irredundant Q ∧
      0 < Q.length ∧
      Q.length ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose S.length k := by
  let D : Finset (Fin 3) := {2}
  let s₀ : LinearInequality (Fin 3) ℚ := ⟨![-1, 0, 0], 0⟩
  let s₁ : LinearInequality (Fin 3) ℚ := ⟨![0, -1, 0], 0⟩
  let s₂ : LinearInequality (Fin 3) ℚ := ⟨![1, 0, 1], 1⟩
  let s₃ : LinearInequality (Fin 3) ℚ := ⟨![0, 1, -1], 1⟩
  let S : List (LinearInequality (Fin 3) ℚ) := [s₀, s₁, s₂, s₃]
  let q₀ : LinearInequality {v : Fin 3 // v ∉ D} ℚ := ⟨fun v ↦ if v.1 = 0 then -1 else 0, 0⟩
  let q₁ : LinearInequality {v : Fin 3 // v ∉ D} ℚ := ⟨fun v ↦ if v.1 = 1 then -1 else 0, 0⟩
  let q₂ : LinearInequality {v : Fin 3 // v ∉ D} ℚ := ⟨fun _ ↦ 1, 2⟩
  let Q : List (LinearInequality {v : Fin 3 // v ∉ D} ℚ) := [q₀, q₁, q₂]
  let w₀ : {v : Fin 3 // v ∉ D} := ⟨0, by simp [D]⟩
  let w₁ : {v : Fin 3 // v ∉ D} := ⟨1, by simp [D]⟩
  have hsumW : ∀ (f : {v : Fin 3 // v ∉ D} → ℚ),
      (∑ v : {v : Fin 3 // v ∉ D}, f v) = f w₀ + f w₁ := by
    intro f
    have hsplit : (Finset.univ : Finset {v : Fin 3 // v ∉ D}) = {w₀, w₁} := by
      ext ⟨v, hv⟩
      fin_cases v
      · simp [w₀]
      · simp [w₁]
      · simp [D] at hv
    rw [hsplit, Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide))]
  have hsolQ : solutionSet Q = dropCoords D '' solutionSet S := by
    ext x
    constructor
    · intro hx
      have hx₀ : 0 ≤ x w₀ := by
        have h := mem_solutionSet_iff.mp hx q₀ (by simp [Q])
        rw [LinearInequality.holds_iff, hsumW] at h
        have h' : -x w₀ ≤ 0 := by simpa [q₀, w₀, w₁] using h
        linarith
      have hx₁ : 0 ≤ x w₁ := by
        have h := mem_solutionSet_iff.mp hx q₁ (by simp [Q])
        rw [LinearInequality.holds_iff, hsumW] at h
        have h' : -x w₁ ≤ 0 := by simpa [q₁, w₀, w₁] using h
        linarith
      have hx₂ : x w₀ + x w₁ ≤ 2 := by
        have h := mem_solutionSet_iff.mp hx q₂ (by simp [Q])
        rw [LinearInequality.holds_iff, hsumW] at h
        simpa [q₂] using h
      let y : Fin 3 → ℚ := fun v ↦ if hv : v ∈ D then 1 - x w₀ else x ⟨v, hv⟩
      refine ⟨y, mem_solutionSet_iff.mpr fun s hs ↦ ?_, ?_⟩
      · simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [LinearInequality.holds_iff, Fin.sum_univ_three, s₀, s₁, s₂, s₃, y, D,
            Finset.mem_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two] <;>
          norm_num <;>
          linarith
      · ext ⟨v, hv⟩
        simp [dropCoords_apply, y, hv]
    · rintro ⟨y, hy, rfl⟩
      have hy₀ : -y 0 ≤ 0 := by
        simpa [s₀, LinearInequality.holds_iff, Fin.sum_univ_three] using
          mem_solutionSet_iff.mp hy s₀ (by simp [S])
      have hy₁ : -y 1 ≤ 0 := by
        simpa [s₁, LinearInequality.holds_iff, Fin.sum_univ_three] using
          mem_solutionSet_iff.mp hy s₁ (by simp [S])
      have hy₂ : y 0 + y 2 ≤ 1 := by
        simpa [s₂, LinearInequality.holds_iff, Fin.sum_univ_three] using
          mem_solutionSet_iff.mp hy s₂ (by simp [S])
      have hy₃ : y 1 - y 2 ≤ 1 := by
        have h := mem_solutionSet_iff.mp hy s₃ (by simp [S])
        have h' : y 1 + -y 2 ≤ 1 := by
          simpa [s₃, LinearInequality.holds_iff, Fin.sum_univ_three] using h
        linarith
      rw [mem_solutionSet_iff]
      intro q hq
      simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [LinearInequality.holds_iff, hsumW]
        have : -dropCoords D y w₀ ≤ 0 := by simpa [dropCoords_apply, w₀] using hy₀
        simpa [q₀, w₀, w₁] using this
      · rw [LinearInequality.holds_iff, hsumW]
        have : -dropCoords D y w₁ ≤ 0 := by simpa [dropCoords_apply, w₁] using hy₁
        simpa [q₁, w₀, w₁] using this
      · rw [LinearInequality.holds_iff, hsumW]
        have : dropCoords D y w₀ + dropCoords D y w₁ ≤ 2 := by
          simp only [dropCoords_apply, w₀, w₁]
          linarith
        simpa [q₂] using this
  have hS_ne : (solutionSet S).Nonempty := by
    refine ⟨![0, 0, 0], mem_solutionSet_iff.mpr fun s hs ↦ ?_⟩
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [LinearInequality.holds_iff, Fin.sum_univ_three, s₀, s₁, s₂, s₃]
  have hfull : affineSpan ℚ (dropCoords D '' solutionSet S) = ⊤ := by
    rw [← hsolQ, eq_top_iff]
    let p₀ : {v : Fin 3 // v ∉ D} → ℚ := fun _ ↦ 0
    let p₁ : {v : Fin 3 // v ∉ D} → ℚ := fun v ↦ if v.1 = 0 then 1 else 0
    let p₂ : {v : Fin 3 // v ∉ D} → ℚ := fun v ↦ if v.1 = 1 then 1 else 0
    have hp₀ : p₀ ∈ affineSpan ℚ (solutionSet Q) := subset_affineSpan _ _ (by
      rw [mem_solutionSet_iff]; intro q hq
      simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [LinearInequality.holds_iff, hsumW] <;>
        simp [p₀, q₀, q₁, q₂, w₀, w₁])
    have hp₁ : p₁ ∈ affineSpan ℚ (solutionSet Q) := subset_affineSpan _ _ (by
      rw [mem_solutionSet_iff]; intro q hq
      simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [LinearInequality.holds_iff, hsumW] <;>
        simp [p₁, q₀, q₁, q₂, w₀, w₁])
    have hp₂ : p₂ ∈ affineSpan ℚ (solutionSet Q) := subset_affineSpan _ _ (by
      rw [mem_solutionSet_iff]; intro q hq
      simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [LinearInequality.holds_iff, hsumW] <;>
        simp [p₂, q₀, q₁, q₂, w₀, w₁])
    intro x _
    have hx : x = x w₀ • (p₁ -ᵥ p₀) +ᵥ (x w₁ • (p₂ -ᵥ p₀) +ᵥ p₀) := by
      ext ⟨v, hv⟩
      fin_cases v
      · simp [p₀, p₁, p₂, w₀]
      · simp [p₀, p₁, p₂, w₁]
      · simp [D] at hv
    rw [hx]
    exact AffineSubspace.smul_vsub_vadd_mem _ _ hp₁ hp₀
      (AffineSubspace.smul_vsub_vadd_mem _ _ hp₂ hp₀ hp₀)
  have hQ_irr : Irredundant Q := by
    rw [irredundant_iff]
    intro i
    fin_cases i
    · intro himp
      let z : {v : Fin 3 // v ∉ D} → ℚ := fun v ↦ if v.1 = 0 then -1 else 1
      have hz : z ∈ solutionSet (Q.eraseIdx 0) := by
        rw [mem_solutionSet_iff]; intro q hq
        have hq' : q = q₁ ∨ q = q₂ := by simpa [Q] using hq
        rcases hq' with rfl | rfl <;>
          rw [LinearInequality.holds_iff, hsumW] <;>
          simp [z, q₁, q₂, w₀, w₁]
      have hbad := impliedBy_iff.mp himp z hz
      rw [LinearInequality.holds_iff, hsumW] at hbad
      have hbad' : (1 : ℚ) ≤ 0 := by simpa [Q, z, q₀, w₀, w₁] using hbad
      linarith
    · intro himp
      let z : {v : Fin 3 // v ∉ D} → ℚ := fun v ↦ if v.1 = 1 then -1 else 1
      have hz : z ∈ solutionSet (Q.eraseIdx 1) := by
        rw [mem_solutionSet_iff]; intro q hq
        have hq' : q = q₀ ∨ q = q₂ := by simpa [Q] using hq
        rcases hq' with rfl | rfl <;>
          rw [LinearInequality.holds_iff, hsumW] <;>
          simp [z, q₀, q₂, w₀, w₁]
      have hbad := impliedBy_iff.mp himp z hz
      rw [LinearInequality.holds_iff, hsumW] at hbad
      have hbad' : (1 : ℚ) ≤ 0 := by simpa [Q, z, q₁, w₀, w₁] using hbad
      linarith
    · intro himp
      let z : {v : Fin 3 // v ∉ D} → ℚ := fun _ ↦ 2
      have hz : z ∈ solutionSet (Q.eraseIdx 2) := by
        rw [mem_solutionSet_iff]; intro q hq
        have hq' : q = q₀ ∨ q = q₁ := by simpa [Q] using hq
        rcases hq' with rfl | rfl <;>
          rw [LinearInequality.holds_iff, hsumW] <;>
          simp [z, q₀, q₁, w₀, w₁]
      have hbad := impliedBy_iff.mp himp z hz
      rw [LinearInequality.holds_iff, hsumW] at hbad
      have hbad' : (2 : ℚ) ≤ 0 := by simpa [Q, z, q₂, w₀, w₁] using hbad
      linarith
  refine ⟨S, D, Q, by simp [D], hS_ne, hfull, hsolQ, hQ_irr, by simp [Q], ?_⟩
  suffices hbd : 3 ≤ ∑ k ∈ Finset.Icc 1 (1 + 1), Nat.choose 4 k by
    simpa [D, S, Q] using hbd
  decide

end Witnesses

end PaperLib.Optimization.FourierMotzkin
