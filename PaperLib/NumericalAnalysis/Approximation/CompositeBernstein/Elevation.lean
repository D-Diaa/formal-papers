module

public import PaperLib.NumericalAnalysis.Approximation.CompositeBernstein.Basic

/-!
# Composite Bernstein Degree Elevation and Quadratic Product Representations

Degree elevation matrices `bernsteinDegElevMatrix N Ne`, elevated control points
`elevateControlPoints` and `elevateCompositeControlPoints`, endpoint/constant/diagonal/convex-hull
tightening properties on single segments and knot-continuous composite Bernstein curves, Bernstein
product coefficient projection `bernsteinProductCoeff`, and the exact degree-`2 * N` Bernstein
representation `sqDistBernsteinCoeff` of squared distances to a point in a real inner product
space.

## Main definitions

- `PaperLib.Polynomial.bernsteinDegElevEntry`, `PaperLib.Polynomial.bernsteinDegElevMatrix`:
  degree elevation matrix entries and matrix `E_N^{Ne}` mapping degree-`N` Bernstein control
  points to degree-`Ne` control points.
- `PaperLib.Polynomial.elevateControlPoints`, `PaperLib.Polynomial.elevateCompositeControlPoints`:
  single-segment and segmentwise composite degree-elevated control points.
- `PaperLib.Polynomial.bernsteinProductCoeff`, `PaperLib.Polynomial.sqDistBernsteinCoeff`:
  degree-`(N₁ + N₂)` Bernstein product coefficients and degree-`(2 * N)` squared-distance
  Bernstein coefficients in a real inner product space.

## Main results

- `PaperLib.Polynomial.bernsteinDegElevEntry_def`,
  `PaperLib.Polynomial.bernsteinDegElevEntry_apply`,
  `PaperLib.Polynomial.bernsteinDegElevEntry_nonneg`,
  `PaperLib.Polynomial.bernsteinDegElevEntry_eq_zero_of_lt`,
  `PaperLib.Polynomial.bernsteinDegElevEntry_eq_zero_of_sub_gt`,
  `PaperLib.Polynomial.bernsteinDegElevEntry_self`,
  `PaperLib.Polynomial.sum_bernsteinDegElevEntry_eq_one`,
  `PaperLib.Polynomial.bernsteinDegElevMatrix_def`,
  `PaperLib.Polynomial.bernsteinDegElevMatrix_apply`,
  `PaperLib.Polynomial.bernsteinDegElevMatrix_self`,
  `PaperLib.Polynomial.intervalBernstein_eq_sum_elevate`: degree elevation matrix entries,
  column-stochasticity via Vandermonde's identity, identity on diagonal `N = Ne`, and interval
  Bernstein basis elevation.
- `PaperLib.Polynomial.elevateControlPoints_def`,
  `PaperLib.Polynomial.elevateControlPoints_apply`,
  `PaperLib.Polynomial.elevateControlPoints_const`,
  `PaperLib.Polynomial.elevateControlPoints_left`,
  `PaperLib.Polynomial.elevateControlPoints_right`,
  `PaperLib.Polynomial.elevateControlPoints_self`,
  `PaperLib.Polynomial.elevateCompositeControlPoints_def`,
  `PaperLib.Polynomial.elevateCompositeControlPoints_apply`,
  `PaperLib.Polynomial.elevateCompositeControlPoints_const`,
  `PaperLib.Polynomial.isKnotContinuous_elevateCompositeControlPoints`,
  `PaperLib.Polynomial.elevateControlPoints_mem_convexHull`,
  `PaperLib.Polynomial.convexHull_elevateControlPoints_subset`,
  `PaperLib.Polynomial.convexHull_elevateCompositeControlPoints_subset`,
  `PaperLib.Polynomial.convexOn_le_elevateControlPoints`,
  `PaperLib.Polynomial.compositeBernsteinPiece_elevateControlPoints`,
  `PaperLib.Polynomial.compositeBernstein_elevateCompositeControlPoints`: elevated control points,
  convex-hull tightening, Jensen bounds, and curve/knot-continuity invariance.
- `PaperLib.Polynomial.bernsteinProductCoeff_def`,
  `PaperLib.Polynomial.bernsteinProductCoeff_apply`,
  `PaperLib.Polynomial.sum_bernsteinProductCoeff_intervalBernstein`,
  `PaperLib.Polynomial.sqDistBernsteinCoeff_def`,
  `PaperLib.Polynomial.sqDistBernsteinCoeff_apply`,
  `PaperLib.Polynomial.sqDist_compositeBernsteinPiece_eq`,
  `PaperLib.Polynomial.le_sqDist_compositeBernsteinPiece_of_coeff`: Bernstein product coefficients
  and degree-`2 * N` squared-distance certificate.

## References

- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419, `doi:10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
- L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013, ISBN `978-1-61197-239-9`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section DegreeElevationMatrix

/-- Entry `(i, m)` of the Bernstein degree elevation matrix from degree `N` to degree `Ne`. -/
noncomputable def bernsteinDegElevEntry (N Ne : ℕ) (i : Fin (N + 1)) (m : Fin (Ne + 1)) : ℝ :=
  if i.val ≤ m.val ∧ m.val - i.val ≤ Ne - N then
    ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ) / (Ne.choose m.val : ℝ)
  else 0

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinDegElevEntry`. -/
lemma bernsteinDegElevEntry_def (N Ne : ℕ) (i : Fin (N + 1)) (m : Fin (Ne + 1)) :
    bernsteinDegElevEntry N Ne i m =
      if i.val ≤ m.val ∧ m.val - i.val ≤ Ne - N then
        ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ) / (Ne.choose m.val : ℝ)
      else 0 := by
  rfl

/-- Explicit ratio formula for `PaperLib.Polynomial.bernsteinDegElevEntry` on its active band
`i.val ≤ m.val` and `m.val - i.val ≤ Ne - N`. -/
@[simp, grind =]
theorem bernsteinDegElevEntry_apply {N Ne : ℕ} {i : Fin (N + 1)} {m : Fin (Ne + 1)}
    (hi : i.val ≤ m.val) (hm : m.val - i.val ≤ Ne - N) :
    bernsteinDegElevEntry N Ne i m =
      ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ) / (Ne.choose m.val : ℝ) := by
  simp [bernsteinDegElevEntry_def, hi, hm]

/-- Nonnegativity of `PaperLib.Polynomial.bernsteinDegElevEntry`. -/
theorem bernsteinDegElevEntry_nonneg (N Ne : ℕ) (i : Fin (N + 1)) (m : Fin (Ne + 1)) :
    0 ≤ bernsteinDegElevEntry N Ne i m := by
  rw [bernsteinDegElevEntry_def]
  split_ifs <;> positivity

/-- Vanishing of `PaperLib.Polynomial.bernsteinDegElevEntry` below the diagonal
(`m.val < i.val`). -/
@[simp, grind =]
theorem bernsteinDegElevEntry_eq_zero_of_lt {N Ne : ℕ} {i : Fin (N + 1)} {m : Fin (Ne + 1)}
    (h : m.val < i.val) : bernsteinDegElevEntry N Ne i m = 0 := by
  simp [bernsteinDegElevEntry_def, h.not_ge]

/-- Vanishing of `PaperLib.Polynomial.bernsteinDegElevEntry` beyond the bandwidth
(`Ne - N < m.val - i.val`). -/
@[simp, grind =]
theorem bernsteinDegElevEntry_eq_zero_of_sub_gt {N Ne : ℕ} {i : Fin (N + 1)} {m : Fin (Ne + 1)}
    (h : Ne - N < m.val - i.val) : bernsteinDegElevEntry N Ne i m = 0 := by
  simp [bernsteinDegElevEntry_def, h.not_ge]

/-- On equal degree `N = Ne`, `PaperLib.Polynomial.bernsteinDegElevEntry N N i m` equals the
Kronecker delta `if i = m then 1 else 0`. -/
@[simp, grind =]
theorem bernsteinDegElevEntry_self (N : ℕ) (i m : Fin (N + 1)) :
    bernsteinDegElevEntry N N i m = if i = m then 1 else 0 := by
  by_cases him : i = m
  · subst him
    have hi : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hne : (N.choose i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
    rw [bernsteinDegElevEntry_apply le_rfl (by omega), Nat.sub_self, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, div_self hne]
    simp
  · have hval : i.val ≠ m.val := fun h ↦ him (Fin.ext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact bernsteinDegElevEntry_eq_zero_of_sub_gt (by omega)
    · exact bernsteinDegElevEntry_eq_zero_of_lt hgt

/-- Column-sum identity for the Bernstein degree elevation matrix when `N ≤ Ne`, proved via
Vandermonde's identity `Nat.add_choose_eq`. -/
theorem sum_bernsteinDegElevEntry_eq_one {N Ne : ℕ} (hN : N ≤ Ne) (m : Fin (Ne + 1)) :
    ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m = 1 := by
  have hm : m.val ≤ Ne := Nat.lt_succ_iff.mp m.isLt
  have hden : (Ne.choose m.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have hvand : Ne.choose m.val =
      ∑ i ∈ Finset.range (m.val + 1), (Ne - N).choose (m.val - i) * N.choose i := by
    have h := Nat.add_choose_eq N (Ne - N) m.val
    rw [Nat.add_sub_of_le hN] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ N.choose x * (Ne - N).choose y) m.val] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _
  have hnum :
      (∑ i : Fin (N + 1),
        if i.val ≤ m.val ∧ m.val - i.val ≤ Ne - N then
          ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ)
        else 0) = (Ne.choose m.val : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ if i ≤ m.val ∧ m.val - i ≤ Ne - N then
        ((Ne - N).choose (m.val - i) * N.choose i : ℝ) else 0)]
    have hcongr :
        ∑ i ∈ Finset.range (N + 1),
          (if i ≤ m.val ∧ m.val - i ≤ Ne - N then
            ((Ne - N).choose (m.val - i) * N.choose i : ℝ) else 0) =
          ∑ i ∈ Finset.range (m.val + 1),
            ((Ne - N).choose (m.val - i) * N.choose i : ℝ) := by
      refine Finset.sum_congr_of_eq_on_inter
        (fun i _ hi ↦ by
          have hgt : m.val < i := by
            simp only [Finset.mem_range, not_lt] at hi
            exact hi
          simp [hgt.not_ge])
        (fun i _ hi ↦ by
          have hgt : N < i := by
            simp only [Finset.mem_range, not_lt] at hi
            exact hi
          simp [Nat.choose_eq_zero_of_lt hgt])
        (fun i _ hi ↦ by
          have him : i ≤ m.val := Finset.mem_range_succ_iff.mp hi
          by_cases hsub : m.val - i ≤ Ne - N
          · simp [him, hsub]
          · have hgt : Ne - N < m.val - i := Nat.lt_of_not_ge hsub
            simp [him, hsub, Nat.choose_eq_zero_of_lt hgt])
    rw [hcongr]
    exact_mod_cast hvand.symm
  calc
    ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m
        = ∑ i : Fin (N + 1),
            (if i.val ≤ m.val ∧ m.val - i.val ≤ Ne - N then
              ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ) else 0) /
              (Ne.choose m.val : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [bernsteinDegElevEntry_def]
          split_ifs <;> simp
    _ = (∑ i : Fin (N + 1),
          if i.val ≤ m.val ∧ m.val - i.val ≤ Ne - N then
            ((Ne - N).choose (m.val - i.val) * N.choose i.val : ℝ) else 0) /
          (Ne.choose m.val : ℝ) := (Finset.sum_div _ _ _).symm
    _ = (Ne.choose m.val : ℝ) / (Ne.choose m.val : ℝ) := by rw [hnum]
    _ = 1 := div_self hden

/-- Degree elevation matrix `E_N^{Ne} ∈ ℝ^{(N + 1) × (Ne + 1)}` mapping degree-`N` Bernstein
control points to degree-`Ne` control points. -/
noncomputable def bernsteinDegElevMatrix (N Ne : ℕ) :
    Matrix (Fin (N + 1)) (Fin (Ne + 1)) ℝ :=
  Matrix.of (bernsteinDegElevEntry N Ne)

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinDegElevMatrix`. -/
lemma bernsteinDegElevMatrix_def (N Ne : ℕ) :
    bernsteinDegElevMatrix N Ne = Matrix.of (bernsteinDegElevEntry N Ne) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Polynomial.bernsteinDegElevMatrix`. -/
@[simp, grind =]
theorem bernsteinDegElevMatrix_apply (N Ne : ℕ) (i : Fin (N + 1)) (m : Fin (Ne + 1)) :
    bernsteinDegElevMatrix N Ne i m = bernsteinDegElevEntry N Ne i m := by
  rfl

/-- On equal degree `N = Ne`, `PaperLib.Polynomial.bernsteinDegElevMatrix N N` is the identity
matrix. -/
@[simp]
theorem bernsteinDegElevMatrix_self (N : ℕ) :
    bernsteinDegElevMatrix N N = 1 := by
  ext i m
  simp [Matrix.one_apply]

/-- Degree elevation of an interval Bernstein basis function `intervalBernstein a b N i s` to
degree `Ne ≥ N` for all `a, b : ℝ`. -/
theorem intervalBernstein_eq_sum_elevate {N Ne : ℕ} (hN : N ≤ Ne) (a b : ℝ)
    (i : Fin (N + 1)) (s : ℝ) :
    intervalBernstein a b N i s =
      ∑ m : Fin (Ne + 1), bernsteinDegElevEntry N Ne i m * intervalBernstein a b Ne m s := by
  have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
  have hpoly := congrArg (eval ((s - a) / (b - a)))
    (bernsteinPolynomial_eq_sum_degree_elevation (K := ℝ) hiN hN)
  simp only [eval_finsetSum, eval_mul, eval_C] at hpoly
  rw [intervalBernstein_def, hpoly]
  simp_rw [bernsteinDegElevEntry_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun m : ℕ ↦
      (if i.val ≤ m ∧ m - i.val ≤ Ne - N then
        ((Ne - N).choose (m - i.val) * N.choose i.val : ℝ) / (Ne.choose m : ℝ) else 0) *
        intervalBernstein a b Ne m s)]
  symm
  refine Finset.sum_congr_of_eq_on_inter
    (fun m _ hm ↦ by
      simp only [Finset.mem_Icc, not_and, not_le] at hm
      have hnot : ¬ (i.val ≤ m ∧ m - i.val ≤ Ne - N) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul])
    (fun m hm hnot ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨_, hle⟩
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (by omega))
    (fun m _ hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨him, hle⟩
      have hsub : m - i.val ≤ Ne - N := by omega
      simp [him, hsub, intervalBernstein_def, mul_comm ((Ne - N).choose (m - i.val) : ℝ)])

end DegreeElevationMatrix

section ControlPoints

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Degree-elevated control points from degree `N` to degree `Ne`. -/
noncomputable def elevateControlPoints (N Ne : ℕ) (c : Fin (N + 1) → E) : Fin (Ne + 1) → E :=
  fun m ↦ ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m • c i

/-- Function-level definitional unfolding of `PaperLib.Polynomial.elevateControlPoints`. -/
lemma elevateControlPoints_def (N Ne : ℕ) (c : Fin (N + 1) → E) :
    elevateControlPoints N Ne c =
      fun m ↦ ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m • c i := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.elevateControlPoints`. -/
lemma elevateControlPoints_apply (N Ne : ℕ) (c : Fin (N + 1) → E) (m : Fin (Ne + 1)) :
    elevateControlPoints N Ne c m = ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m • c i := by
  rfl

/-- Elevating constant control points `fun _ ↦ v` from degree `N` to `Ne ≥ N` yields `v`. -/
@[simp]
theorem elevateControlPoints_const {N Ne : ℕ} (hN : N ≤ Ne) (v : E) (m : Fin (Ne + 1)) :
    elevateControlPoints N Ne (fun _ ↦ v) m = v := by
  rw [elevateControlPoints_apply, ← Finset.sum_smul, sum_bernsteinDegElevEntry_eq_one hN m,
    one_smul]

/-- Left-endpoint invariance of `PaperLib.Polynomial.elevateControlPoints`. -/
@[simp, grind =]
theorem elevateControlPoints_left (N Ne : ℕ) (c : Fin (N + 1) → E) :
    elevateControlPoints N Ne c 0 = c 0 := by
  rw [elevateControlPoints_apply]
  have hsum : ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i 0 • c i =
      ∑ i : Fin (N + 1), if i = 0 then c i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      rw [bernsteinDegElevEntry_apply (by simp) (by simp)]
      simp
    · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      rw [bernsteinDegElevEntry_eq_zero_of_lt (by simpa using hi0), zero_smul]
      simp [hi]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Right-endpoint invariance of `PaperLib.Polynomial.elevateControlPoints` when `N ≤ Ne`. -/
@[simp, grind =]
theorem elevateControlPoints_right {N Ne : ℕ} (hN : N ≤ Ne) (c : Fin (N + 1) → E) :
    elevateControlPoints N Ne c (Fin.last Ne) = c (Fin.last N) := by
  rw [elevateControlPoints_apply]
  have hsum : ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i (Fin.last Ne) • c i =
      ∑ i : Fin (N + 1), if i = Fin.last N then c i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = Fin.last N
    · subst hi
      rw [bernsteinDegElevEntry_apply (by simpa using hN) (by simp [Fin.val_last])]
      simp [Fin.val_last]
    · have hi_lt : i.val < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        fun h ↦ hi (Fin.ext (by simpa [Fin.val_last] using h))
      rw [bernsteinDegElevEntry_eq_zero_of_sub_gt (by simp [Fin.val_last]; omega), zero_smul]
      simp [hi]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Self-elevation (`Ne = N`) leaves control points unchanged. -/
@[simp, grind =]
theorem elevateControlPoints_self (N : ℕ) (c : Fin (N + 1) → E) :
    elevateControlPoints N N c = c := by
  funext m
  rw [elevateControlPoints_apply]
  have hsum : ∑ i : Fin (N + 1), bernsteinDegElevEntry N N i m • c i =
      ∑ i : Fin (N + 1), if i = m then c i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bernsteinDegElevEntry_self]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Segmentwise degree elevation of composite Bernstein control points from degree `N` to `Ne`. -/
noncomputable def elevateCompositeControlPoints {K : ℕ} (N Ne : ℕ)
    (c : Fin K → Fin (N + 1) → E) : Fin K → Fin (Ne + 1) → E :=
  fun k ↦ elevateControlPoints N Ne (c k)

/-- Function-level definitional unfolding of `PaperLib.Polynomial.elevateCompositeControlPoints`. -/
lemma elevateCompositeControlPoints_def {K : ℕ} (N Ne : ℕ) (c : Fin K → Fin (N + 1) → E) :
    elevateCompositeControlPoints N Ne c = fun k ↦ elevateControlPoints N Ne (c k) := by
  rfl

/-- Segmentwise evaluation of `PaperLib.Polynomial.elevateCompositeControlPoints`. -/
@[simp, grind =]
theorem elevateCompositeControlPoints_apply {K : ℕ} (N Ne : ℕ) (c : Fin K → Fin (N + 1) → E)
    (k : Fin K) :
    elevateCompositeControlPoints N Ne c k = elevateControlPoints N Ne (c k) := by
  rfl

/-- Constant composite control points are preserved under degree elevation for `N ≤ Ne`. -/
theorem elevateCompositeControlPoints_const {K N Ne : ℕ} (hN : N ≤ Ne) (v : E)
    (k : Fin K) (m : Fin (Ne + 1)) :
    elevateCompositeControlPoints N Ne (fun _ _ ↦ v) k m = v := by
  simp [hN]

/-- Knot continuity is preserved by segmentwise degree elevation when `N ≤ Ne`. -/
theorem isKnotContinuous_elevateCompositeControlPoints {K N Ne : ℕ} (hN : N ≤ Ne)
    {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c) :
    IsKnotContinuous Ne (elevateCompositeControlPoints N Ne c) := by
  rw [isKnotContinuous_iff] at hc ⊢
  intro k
  simp only [elevateCompositeControlPoints_apply, elevateControlPoints_right hN,
    elevateControlPoints_left]
  exact hc k

end ControlPoints

section CompositeElevation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every elevated control point lies in the convex hull of the original control points (`N ≤ Ne`).
-/
theorem elevateControlPoints_mem_convexHull {N Ne : ℕ} (hN : N ≤ Ne) (c : Fin (N + 1) → E)
    (m : Fin (Ne + 1)) :
    elevateControlPoints N Ne c m ∈ convexHull ℝ (Set.range c) := by
  rw [elevateControlPoints_apply]
  exact (convex_convexHull ℝ (Set.range c)).sum_mem
    (fun i _ ↦ bernsteinDegElevEntry_nonneg N Ne i m)
    (sum_bernsteinDegElevEntry_eq_one hN m)
    (fun i _ ↦ subset_convexHull ℝ (Set.range c) ⟨i, rfl⟩)

/-- Convex-hull tightening: for `N ≤ Ne`, the convex hull of the elevated control points is
contained in the convex hull of the original control points. -/
theorem convexHull_elevateControlPoints_subset {N Ne : ℕ} (hN : N ≤ Ne) (c : Fin (N + 1) → E) :
    convexHull ℝ (Set.range (elevateControlPoints N Ne c)) ⊆ convexHull ℝ (Set.range c) :=
  convexHull_min (Set.range_subset_iff.mpr fun m ↦ elevateControlPoints_mem_convexHull hN c m)
    (convex_convexHull ℝ (Set.range c))

/-- Composite convex-hull tightening: for `N ≤ Ne`, the convex hull of all elevated composite
control points is contained in the convex hull of the original composite control points. -/
theorem convexHull_elevateCompositeControlPoints_subset {K N Ne : ℕ} (hN : N ≤ Ne)
    (c : Fin K → Fin (N + 1) → E) :
    convexHull ℝ (Set.range fun p : Fin K × Fin (Ne + 1) ↦
        elevateCompositeControlPoints N Ne c p.1 p.2) ⊆
      convexHull ℝ (Set.range fun p : Fin K × Fin (N + 1) ↦ c p.1 p.2) := by
  refine convexHull_min (Set.range_subset_iff.mpr fun p ↦ ?_) (convex_convexHull ℝ _)
  have hsub : Set.range (c p.1) ⊆ Set.range fun q : Fin K × Fin (N + 1) ↦ c q.1 q.2 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨(p.1, i), rfl⟩
  exact convexHull_mono hsub (elevateControlPoints_mem_convexHull hN (c p.1) p.2)

/-- Jensen bound for elevated control points: if `f` is convex on `S` and `c i ∈ S` with
`f (c i) ≤ r` for all `i`, then `f (elevateControlPoints N Ne c m) ≤ r` when `N ≤ Ne`. -/
theorem convexOn_le_elevateControlPoints {N Ne : ℕ} (hN : N ≤ Ne) (c : Fin (N + 1) → E)
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) {r : ℝ} (hc : ∀ i, c i ∈ S)
    (hfr : ∀ i, f (c i) ≤ r) (m : Fin (Ne + 1)) :
    f (elevateControlPoints N Ne c m) ≤ r := by
  rw [elevateControlPoints_apply]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ bernsteinDegElevEntry N Ne i m :=
    fun i _ ↦ bernsteinDegElevEntry_nonneg N Ne i m
  have hsum : ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m = 1 :=
    sum_bernsteinDegElevEntry_eq_one hN m
  calc
    f (∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m • c i)
        ≤ ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m • f (c i) :=
          hf.map_sum_le hw0 hsum fun i _ ↦ hc i
    _ ≤ ∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m * r := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hfr i) (hw0 i hi)
    _ = (∑ i : Fin (N + 1), bernsteinDegElevEntry N Ne i m) * r :=
          (Finset.sum_mul _ _ _).symm
    _ = r := by rw [hsum, one_mul]

/-- Segmentwise curve invariance under degree elevation when `N ≤ Ne`. -/
theorem compositeBernsteinPiece_elevateControlPoints {K N Ne : ℕ} (hN : N ≤ Ne)
    (t : Fin (K + 1) → ℝ) (c : Fin (N + 1) → E) (k : Fin K) (s : ℝ) :
    compositeBernsteinPiece t Ne (elevateControlPoints N Ne c) k s =
      compositeBernsteinPiece t N c k s := by
  rw [compositeBernsteinPiece_apply, compositeBernsteinPiece_apply]
  simp_rw [elevateControlPoints_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [intervalBernstein_eq_sum_elevate hN (t k.castSucc) (t k.succ) i s]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact mul_comm _ _

/-- Global curve invariance under segmentwise degree elevation when `N ≤ Ne` and `0 < K`. -/
theorem compositeBernstein_elevateCompositeControlPoints {K : ℕ} (hK : 0 < K)
    {N Ne : ℕ} (hN : N ≤ Ne) (t : Fin (K + 1) → ℝ)
    (c : Fin K → Fin (N + 1) → E) (s : ℝ) :
    compositeBernstein hK t Ne (elevateCompositeControlPoints N Ne c) s =
      compositeBernstein hK t N c s := by
  rw [compositeBernstein_apply, compositeBernstein_apply, elevateCompositeControlPoints_apply]
  exact compositeBernsteinPiece_elevateControlPoints hN t
    (c (compositeBernsteinIndex hK t s)) (compositeBernsteinIndex hK t s) s

end CompositeElevation

section ProductAndSqDist

/-- Degree-`(N₁ + N₂)` Bernstein product coefficient corresponding to a bilinear array
`f : Fin (N₁ + 1) → Fin (N₂ + 1) → E`. -/
noncomputable def bernsteinProductCoeff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₁ N₂ : ℕ) (f : Fin (N₁ + 1) → Fin (N₂ + 1) → E) (m : Fin (N₁ + N₂ + 1)) : E :=
  ∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
    if i.val + j.val = m.val then
      ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ)) • f i j
    else 0

/-- Function-level definitional unfolding of `PaperLib.Polynomial.bernsteinProductCoeff`. -/
lemma bernsteinProductCoeff_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₁ N₂ : ℕ) (f : Fin (N₁ + 1) → Fin (N₂ + 1) → E) :
    bernsteinProductCoeff N₁ N₂ f = fun m ↦
      ∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
        if i.val + j.val = m.val then
          ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ)) • f i j
        else 0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.bernsteinProductCoeff`. -/
@[grind =]
theorem bernsteinProductCoeff_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₁ N₂ : ℕ) (f : Fin (N₁ + 1) → Fin (N₂ + 1) → E) (m : Fin (N₁ + N₂ + 1)) :
    bernsteinProductCoeff N₁ N₂ f m =
      ∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
        if i.val + j.val = m.val then
          ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ)) • f i j
        else 0 := by
  rfl

/-- Exact degree-`(N₁ + N₂)` Bernstein representation of a bilinear product sum over
`intervalBernstein a b` for all `a, b : ℝ`. -/
theorem sum_bernsteinProductCoeff_intervalBernstein {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N₁ N₂ : ℕ) (f : Fin (N₁ + 1) → Fin (N₂ + 1) → E) (s : ℝ) :
    ∑ m : Fin (N₁ + N₂ + 1),
        intervalBernstein a b (N₁ + N₂) m s • bernsteinProductCoeff N₁ N₂ f m =
      ∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
        (intervalBernstein a b N₁ i s * intervalBernstein a b N₂ j s) • f i j := by
  simp_rw [bernsteinProductCoeff_apply, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : Fin (N₁ + 1), ∑ m : Fin (N₁ + N₂ + 1), ∑ j : Fin (N₂ + 1),
        if i.val + j.val = m.val then
          (intervalBernstein a b (N₁ + N₂) m s *
            ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ))) • f i j
        else 0) =
      ∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1), ∑ m : Fin (N₁ + N₂ + 1),
        if i.val + j.val = m.val then
          (intervalBernstein a b (N₁ + N₂) m s *
            ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ))) • f i j
        else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : i.val ≤ N₁ := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ N₂ := Nat.lt_succ_iff.mp j.isLt
  let m₀ : Fin (N₁ + N₂ + 1) := ⟨i.val + j.val, by omega⟩
  have hcollapse :
      (∑ m : Fin (N₁ + N₂ + 1),
        if i.val + j.val = m.val then
          (intervalBernstein a b (N₁ + N₂) m s *
            ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ))) • f i j
        else 0) =
      (intervalBernstein a b (N₁ + N₂) m₀ s *
        ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m₀.val : ℝ))) • f i j := by
    have hite :
        (∑ m : Fin (N₁ + N₂ + 1),
          if i.val + j.val = m.val then
            (intervalBernstein a b (N₁ + N₂) m s *
              ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ))) • f i j
          else 0) =
        ∑ m : Fin (N₁ + N₂ + 1),
          if m = m₀ then
            (intervalBernstein a b (N₁ + N₂) m s *
              ((N₁.choose i.val * N₂.choose j.val : ℝ) / ((N₁ + N₂).choose m.val : ℝ))) • f i j
          else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : (i.val + j.val = m.val) ↔ (m = m₀) := by
        constructor
        · intro h; exact Fin.ext h.symm
        · intro h; subst h; rfl
      simp [heq]
    rw [hite, Finset.sum_ite_eq']
    simp
  rw [hcollapse]
  congr 1
  have hmul := congrArg (eval ((s - a) / (b - a))) (bernsteinPolynomial_mul (K := ℝ) hi hj)
  simp only [eval_mul, eval_C] at hmul
  simp_rw [intervalBernstein_def]
  rw [hmul]
  dsimp [m₀]
  rw [mul_comm]

/-- Degree-`(2 * N)` Bernstein coefficients of the squared distance
`‖compositeBernsteinPiece t N c k s - center‖ ^ 2` in a real inner product space `E`. -/
noncomputable def sqDistBernsteinCoeff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (N : ℕ) (c : Fin (N + 1) → E) (center : E)
    (m : Fin (2 * N + 1)) : ℝ :=
  bernsteinProductCoeff N N (fun i j ↦ @inner ℝ _ _ (c i - center) (c j - center))
    (m.cast (by omega))

/-- Definitional unfolding of `PaperLib.Polynomial.sqDistBernsteinCoeff`. -/
lemma sqDistBernsteinCoeff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (c : Fin (N + 1) → E) (center : E) (m : Fin (2 * N + 1)) :
    sqDistBernsteinCoeff N c center m =
      bernsteinProductCoeff N N (fun i j ↦ @inner ℝ _ _ (c i - center) (c j - center))
        (m.cast (by omega)) := by
  rfl

/-- Explicit double-sum formula for `PaperLib.Polynomial.sqDistBernsteinCoeff`. -/
@[grind =]
theorem sqDistBernsteinCoeff_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (c : Fin (N + 1) → E) (center : E) (m : Fin (2 * N + 1)) :
    sqDistBernsteinCoeff N c center m =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        if i.val + j.val = m.val then
          ((N.choose i.val * N.choose j.val : ℝ) / ((2 * N).choose m.val : ℝ)) *
            @inner ℝ _ _ (c i - center) (c j - center)
        else 0 := by
  rw [sqDistBernsteinCoeff_def, bernsteinProductCoeff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [two_mul, smul_eq_mul]

/-- Exact degree-`(2 * N)` Bernstein expansion of
`‖compositeBernsteinPiece t N c k s - center‖ ^ 2` for all `s : ℝ`. -/
theorem sqDist_compositeBernsteinPiece_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin (N + 1) → E) (center : E) (k : Fin K) (s : ℝ) :
    ‖compositeBernsteinPiece t N c k s - center‖ ^ 2 =
      ∑ m : Fin (2 * N + 1),
        intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s *
          sqDistBernsteinCoeff N c center m := by
  let w : Fin (N + 1) → ℝ := fun i ↦ intervalBernstein (t k.castSucc) (t k.succ) N i s
  have hw_sum : ∑ i : Fin (N + 1), w i = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ intervalBernstein (t k.castSucc) (t k.succ) N i s)]
    exact sum_intervalBernstein (t k.castSucc) (t k.succ) N s
  have hdiff : compositeBernsteinPiece t N c k s - center =
      ∑ i : Fin (N + 1), w i • (c i - center) := by
    rw [compositeBernsteinPiece_apply]
    conv_lhs => rhs; rw [← one_smul ℝ center, ← hw_sum, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub]
  rw [← real_inner_self_eq_norm_sq, hdiff, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hmul_rew :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        w i * (w j * @inner ℝ _ _ (c i - center) (c j - center))) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (w i * w j) • @inner ℝ _ _ (c i - center) (c j - center) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_assoc]
  rw [hmul_rew, ← sum_bernsteinProductCoeff_intervalBernstein (t k.castSucc) (t k.succ) N N
    (fun i j ↦ @inner ℝ _ _ (c i - center) (c j - center)) s]
  refine Fintype.sum_equiv (finCongr (by omega : N + N + 1 = 2 * N + 1)) _ _ fun m ↦ ?_
  rw [sqDistBernsteinCoeff_def, smul_eq_mul]
  congr 1
  simp [two_mul]

/-- Bernstein squared-distance lower-bound certificate: if `r ≤ sqDistBernsteinCoeff N c center m`
for all `m : Fin (2 * N + 1)`, then `r ≤ ‖compositeBernsteinPiece t N c k s - center‖ ^ 2` for
all `s ∈ [t k.castSucc, t k.succ]`. -/
theorem le_sqDist_compositeBernsteinPiece_of_coeff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c : Fin (N + 1) → E) (center : E)
    {k : Fin K} (htk : t k.castSucc < t k.succ) {r : ℝ}
    (hr : ∀ m : Fin (2 * N + 1), r ≤ sqDistBernsteinCoeff N c center m)
    {s : ℝ} (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    r ≤ ‖compositeBernsteinPiece t N c k s - center‖ ^ 2 := by
  have hsum : ∑ m : Fin (2 * N + 1),
      intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s = 1 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s)]
    exact sum_intervalBernstein (t k.castSucc) (t k.succ) (2 * N) s
  rw [sqDist_compositeBernsteinPiece_eq t N c center k s]
  calc
    r = (∑ m : Fin (2 * N + 1), intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s) * r := by
          rw [hsum, one_mul]
    _ = ∑ m : Fin (2 * N + 1),
          intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s * r := Finset.sum_mul _ _ _
    _ ≤ ∑ m : Fin (2 * N + 1),
          intervalBernstein (t k.castSucc) (t k.succ) (2 * N) m s *
            sqDistBernsteinCoeff N c center m :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hr m) (intervalBernstein_nonneg htk (2 * N) m hs)

end ProductAndSqDist

section Witnesses

/-- Concrete strict convex-hull tightening witness: elevating the quadratic arch control points
`c = ![0, 1, 0]` from degree `N = 2` to `Ne = 4` yields `![0, 1 / 2, 2 / 3, 1 / 2, 0]`, strictly
shrinking the convex hull by excluding `1` while leaving every Bernstein segment curve
identical. -/
private theorem elevateControlPoints_convexHull_strict_witness :
    let c : Fin 3 → ℝ := ![0, 1, 0]
    elevateControlPoints 2 4 c = ![0, 1 / 2, 2 / 3, 1 / 2, 0] ∧
      (1 : ℝ) ∈ convexHull ℝ (Set.range c) ∧
      (1 : ℝ) ∉ convexHull ℝ (Set.range (elevateControlPoints 2 4 c)) ∧
      convexHull ℝ (Set.range (elevateControlPoints 2 4 c)) ⊂ convexHull ℝ (Set.range c) ∧
      ∀ {K : ℕ} (t : Fin (K + 1) → ℝ) (k : Fin K) (s : ℝ),
        compositeBernsteinPiece t 4 (elevateControlPoints 2 4 c) k s =
          compositeBernsteinPiece t 2 c k s := by
  intro c
  have helev : elevateControlPoints 2 4 c = ![0, 1 / 2, 2 / 3, 1 / 2, 0] := by
    have h42 : Nat.choose 4 2 = 6 := by decide
    funext m
    rw [elevateControlPoints_apply, Fin.sum_univ_three]
    fin_cases m <;> simp [c, h42]
    all_goals norm_num
  have h1_mem : (1 : ℝ) ∈ convexHull ℝ (Set.range c) :=
    subset_convexHull ℝ (Set.range c) ⟨1, rfl⟩
  have h1_not : (1 : ℝ) ∉ convexHull ℝ (Set.range (elevateControlPoints 2 4 c)) := by
    have hsub_icc : Set.range (elevateControlPoints 2 4 c) ⊆ Set.Icc (0 : ℝ) (2 / 3) := by
      rintro _ ⟨m, rfl⟩
      rw [helev]
      fin_cases m <;> norm_num
    have hhull_icc :
        convexHull ℝ (Set.range (elevateControlPoints 2 4 c)) ⊆ Set.Icc (0 : ℝ) (2 / 3) :=
      convexHull_min hsub_icc (convex_Icc (0 : ℝ) (2 / 3))
    intro hmem
    have hle := (hhull_icc hmem).2
    norm_num at hle
  have hssub :
      convexHull ℝ (Set.range (elevateControlPoints 2 4 c)) ⊂ convexHull ℝ (Set.range c) :=
    Set.ssubset_iff_subset_ne.mpr
      ⟨convexHull_elevateControlPoints_subset (by norm_num : 2 ≤ 4) c,
        fun heq ↦ h1_not (heq ▸ h1_mem)⟩
  refine ⟨helev, h1_mem, h1_not, hssub, ?_⟩
  intro K t k s
  exact compositeBernsteinPiece_elevateControlPoints (by norm_num : 2 ≤ 4) t c k s

/-- Concrete positive `sqDistBernsteinCoeff` witness in `EuclideanSpace ℝ (Fin 2)`: a quadratic
arc with control points `(2, 1), (1, 2), (0, 1)` around center `(1, 0)` has all degree-`4`
squared-distance Bernstein coefficients bounded below by `2`, certifying
`2 ≤ ‖compositeBernsteinPiece t 2 c 0 s - center‖ ^ 2` for every `s ∈ [0, 1]`. -/
private theorem exists_sqDistBernsteinCoeff_pos_witness :
    ∃ (t : Fin 2 → ℝ) (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (center : EuclideanSpace ℝ (Fin 2)),
      t 0 = 0 ∧ t 1 = 1 ∧ t 0 < t 1 ∧
        (∀ m : Fin 5, (2 : ℝ) ≤ sqDistBernsteinCoeff 2 c center m) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (2 : ℝ) ≤ ‖compositeBernsteinPiece t 2 c 0 s - center‖ ^ 2) := by
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)
  let t : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt 2 1, pt 1 2, pt 0 1]
  let center : EuclideanSpace ℝ (Fin 2) := pt 1 0
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t 1 = 1 := by simp [t]
  have htk : t (0 : Fin 1).castSucc < t (0 : Fin 1).succ := by
    simp [t]
  have hinner : ∀ i j : Fin 3,
      @inner ℝ _ _ (c i - center) (c j - center) =
        (c i 0 - center 0) * (c j 0 - center 0) +
          (c i 1 - center 1) * (c j 1 - center 1) := by
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [PiLp.sub_apply]
    ring
  have hcoeff : ∀ m : Fin 5, (2 : ℝ) ≤ sqDistBernsteinCoeff 2 c center m := by
    have h41 : Nat.choose 4 1 = 4 := by decide
    have h42 : Nat.choose 4 2 = 6 := by decide
    intro m
    rw [sqDistBernsteinCoeff_apply]
    simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero, hinner]
    fin_cases m <;>
      · simp [c, center, pt, h41, h42]
        norm_num
  refine ⟨t, c, center, ht0, ht1, by rw [ht0, ht1]; norm_num, hcoeff, ?_⟩
  intro s hs
  have hs' : s ∈ Set.Icc (t (0 : Fin 1).castSucc) (t (0 : Fin 1).succ) := by
    simpa [t] using hs
  exact le_sqDist_compositeBernsteinPiece_of_coeff 2 c center htk hcoeff hs'

end Witnesses

end PaperLib.Polynomial
