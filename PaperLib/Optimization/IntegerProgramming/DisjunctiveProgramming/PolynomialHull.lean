module

public import PaperLib.Optimization.IntegerProgramming.DisjunctiveProgramming.Defs
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Exact Polynomial Perspective Homogenization

Degree-$d$ polynomial homogenization of multivariate real polynomials for Generalized Disjunctive
Programming (GDP) hull relaxations. When a disjunctive constraint $P(x) \le 0$ is given by a
multivariate polynomial $P \in \mathbb{R}[X_j : j \in I]$ of total degree at most $d \ge 1$,
clearing denominators in the perspective closure $p_P(v, y) = y P(y^{-1} v)$ via multiplication by
$y^{d - 1}$ yields a degree-$d$ homogeneous polynomial $P^{\mathrm{hom}}_d(v, y)$ whose zero
sublevel set on the perspective-scaled box $x^{\mathrm{lo}} y \le v \le x^{\mathrm{hi}} y$,
$y \in [0, 1]$, equals the exact perspective hull set without convexity or bound-ordering
assumptions.

## Main declarations

- **Degree-$d$ polynomial homogenization**: `PaperLib.Optimization.mvPolyHomogenize`,
  `PaperLib.Optimization.mvPolyHomogenize_def`,
  `PaperLib.Optimization.mvPolyHomogenize_eq_sum_support`,
  `PaperLib.Optimization.evalMvPolyHomogenize`,
  `PaperLib.Optimization.evalMvPolyHomogenize_def`,
  `PaperLib.Optimization.evalMvPolyHomogenize_apply`.
- **Homogeneity, evaluation, origin vanishing, and perspective scaling**:
  `PaperLib.Optimization.isHomogeneous_mvPolyHomogenize`,
  `PaperLib.Optimization.evalMvPolyHomogenize_smul`,
  `PaperLib.Optimization.evalMvPolyHomogenize_eq_sum_homogeneousComponent`,
  `PaperLib.Optimization.evalMvPolyHomogenize_one`,
  `PaperLib.Optimization.evalMvPolyHomogenize_zero_zero`,
  `PaperLib.Optimization.evalMvPolyHomogenize_eq_pow_mul_eval_of_pos`,
  `PaperLib.Optimization.evalMvPolyHomogenize_eq_pow_mul_realPerspective_of_pos`,
  `PaperLib.Optimization.realPerspective_eval_mvPoly_of_pos`.
- **Exactness of polynomial perspective homogenization on scaled boxes**:
  `PaperLib.Optimization.polyPerspectiveHullSet`,
  `PaperLib.Optimization.polyPerspectiveHullSet_def`,
  `PaperLib.Optimization.mem_polyPerspectiveHullSet_iff`,
  `PaperLib.Optimization.polyHomogenizedHullSet`,
  `PaperLib.Optimization.polyHomogenizedHullSet_def`,
  `PaperLib.Optimization.mem_polyHomogenizedHullSet_iff`,
  `PaperLib.Optimization.realPerspective_eval_mvPoly_nonpos_iff`,
  `PaperLib.Optimization.polyPerspectiveHullSet_eq_polyHomogenizedHullSet`,
  `PaperLib.Optimization.realPerspective_homogeneousSum_of_pos`,
  `PaperLib.Optimization.realPerspective_homogeneousSum_nonpos_iff`,
  `PaperLib.Optimization.perspectiveHullSet_eq_homogeneousSumSet`.
- **Sharpness at degree $d = 0$ and quadratic specialization**:
  `PaperLib.Optimization.zero_mem_polyPerspectiveHullSet_one`,
  `PaperLib.Optimization.polyPerspectiveHullSet_one`,
  `PaperLib.Optimization.evalMvPolyHomogenize_zero_one`,
  `PaperLib.Optimization.polyHomogenizedHullSet_zero_one`,
  `PaperLib.Optimization.polyPerspectiveHullSet_one_ne_polyHomogenizedHullSet_zero`,
  `PaperLib.Optimization.evalMvPolyHomogenize_one_one`,
  `PaperLib.Optimization.polyHomogenizedHullSet_one_one`,
  `PaperLib.Optimization.quadraticMvPoly`,
  `PaperLib.Optimization.quadraticMvPoly_def`,
  `PaperLib.Optimization.eval_quadraticMvPoly`,
  `PaperLib.Optimization.totalDegree_quadraticMvPoly_le`,
  `PaperLib.Optimization.evalMvPolyHomogenize_two_quadraticMvPoly`,
  `PaperLib.Optimization.polyPerspectiveHullSet_quadraticMvPoly_eq`,
  `PaperLib.Optimization.convex_polyPerspectiveHullSet`,
  `PaperLib.Optimization.convex_polyHomogenizedHullSet`,
  `PaperLib.Optimization.not_convexOn_evalMvPolyHomogenize_two_sq_sub_one`.

## References

- E. Balas, *Disjunctive Programming*, Annals of Discrete Mathematics 5, 1979,
  `doi:10.1016/s0167-5060(08)70342-x`.
- R. Raman and I. E. Grossmann, *Modelling and computational techniques for logic based integer
  programming*, Comput. Chem. Eng. 18, 1994, `doi:10.1016/0098-1354(93)e0010-7`.
- S. Ceria and J. Soares, *Convex programming for disjunctive convex optimization*, Math. Program.
  86, 1999, `doi:10.1007/s101070050106`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### 1. Degree-$d$ polynomial perspective homogenization -/

section HomogenizeDefs

variable {ι : Type*}

private lemma sum_homogeneousComponent_of_totalDegree_le {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k P = P := by
  have hsub : Finset.range (P.totalDegree + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.add_le_add_right hdeg 1)
  rw [← Finset.sum_subset hsub, MvPolynomial.sum_homogeneousComponent]
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  exact MvPolynomial.homogeneousComponent_eq_zero k P (Nat.lt_of_succ_le hk)

/-- Degree-`d` homogenization of a multivariate polynomial `P : MvPolynomial ι ℝ` via a fresh
homogenizing indeterminate `Sum.inr ()`:
`∑ k ∈ Finset.range (d + 1), rename Sum.inl (homogeneousComponent k P) * X (Sum.inr ()) ^ (d - k)`.
-/
noncomputable def mvPolyHomogenize (d : ℕ) (P : MvPolynomial ι ℝ) : MvPolynomial (ι ⊕ Unit) ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent k P) *
      (MvPolynomial.X (Sum.inr ())) ^ (d - k)

/-- Definitional equality for `mvPolyHomogenize`. -/
theorem mvPolyHomogenize_def (d : ℕ) (P : MvPolynomial ι ℝ) :
    mvPolyHomogenize d P =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent k P) *
          (MvPolynomial.X (Sum.inr ())) ^ (d - k) := by rfl

/-- Monomial-support expansion of `mvPolyHomogenize d P` whenever `P.totalDegree ≤ d`: each
monomial `c_α X^α` in the support of `P` is multiplied by `Y ^ (d - |α|)`. -/
theorem mvPolyHomogenize_eq_sum_support {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) :
    mvPolyHomogenize d P =
      ∑ α ∈ P.support,
        MvPolynomial.rename Sum.inl (MvPolynomial.monomial α (P.coeff α)) *
          (MvPolynomial.X (Sum.inr ())) ^ (d - α.degree) := by
  classical
  rw [mvPolyHomogenize_def]
  have hpart : ∀ α ∈ P.support, α.degree ∈ Finset.range (d + 1) := by
    intro α hα
    rw [Finset.mem_range, Nat.lt_succ_iff, Finsupp.degree_apply]
    exact (MvPolynomial.le_totalDegree hα).trans hdeg
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_filter] at hα
  rw [hα.2]

/-- Evaluation of the degree-`d` homogenized polynomial `mvPolyHomogenize d P` at `(v, y)`. -/
noncomputable def evalMvPolyHomogenize (d : ℕ) (P : MvPolynomial ι ℝ) (v : ι → ℝ) (y : ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim v (fun _ ↦ y)) (mvPolyHomogenize d P)

/-- Definitional equality for `evalMvPolyHomogenize`. -/
theorem evalMvPolyHomogenize_def (d : ℕ) (P : MvPolynomial ι ℝ) (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize d P v y =
      MvPolynomial.eval (Sum.elim v (fun _ ↦ y)) (mvPolyHomogenize d P) := by rfl

/-- Evaluation formula for `evalMvPolyHomogenize` in terms of `MvPolynomial.eval` and
`mvPolyHomogenize`. -/
@[grind =]
theorem evalMvPolyHomogenize_apply (d : ℕ) (P : MvPolynomial ι ℝ) (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize d P v y =
      MvPolynomial.eval (Sum.elim v (fun _ ↦ y)) (mvPolyHomogenize d P) := by rfl

end HomogenizeDefs

/-! ### 2. Homogeneity, componentwise evaluation, origin vanishing, and perspective scaling -/

section HomogenizeEval

variable {ι : Type*}

/-- For every `d : ℕ` and every polynomial `P : MvPolynomial ι ℝ`, `mvPolyHomogenize d P` is
homogeneous of total degree `d` in `ι ⊕ Unit`. -/
theorem isHomogeneous_mvPolyHomogenize (d : ℕ) (P : MvPolynomial ι ℝ) :
    (mvPolyHomogenize d P).IsHomogeneous d := by
  rw [mvPolyHomogenize_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp hk
  have h1 :
      (MvPolynomial.rename (Sum.inl : ι → ι ⊕ Unit)
        (MvPolynomial.homogeneousComponent k P)).IsHomogeneous k :=
    (MvPolynomial.homogeneousComponent_isHomogeneous k P).rename_isHomogeneous
  have h2 : ((MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) ℝ) ^ (d - k)).IsHomogeneous
      (d - k) :=
    MvPolynomial.isHomogeneous_X_pow (Sum.inr ()) (d - k)
  simpa only [Nat.add_sub_of_le hk_le] using h1.mul h2

/-- Degree-`d` homogeneity of `evalMvPolyHomogenize d P` under joint scalar multiplication by
`t : ℝ`. -/
theorem evalMvPolyHomogenize_smul (d : ℕ) (P : MvPolynomial ι ℝ) (t : ℝ) (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize d P (t • v) (t * y) = t ^ d * evalMvPolyHomogenize d P v y := by
  rw [evalMvPolyHomogenize_def, evalMvPolyHomogenize_def]
  have helim : Sum.elim (t • v) (fun _ : Unit ↦ t * y) = t • Sum.elim v (fun _ : Unit ↦ y) := by
    ext x
    cases x <;> rfl
  rw [helim, (isHomogeneous_mvPolyHomogenize d P).eval_smul]

/-- Componentwise evaluation formula for `evalMvPolyHomogenize d P v y` as the weighted sum of the
degree-`k` homogeneous components of `P` against `y ^ (d - k)`. -/
theorem evalMvPolyHomogenize_eq_sum_homogeneousComponent (d : ℕ) (P : MvPolynomial ι ℝ)
    (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize d P v y =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) * y ^ (d - k) := by
  rw [evalMvPolyHomogenize_def, mvPolyHomogenize_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_X, Sum.elim_inr, MvPolynomial.eval_rename]
  rfl

/-- At height `y = 1`, `evalMvPolyHomogenize d P v 1` recovers `MvPolynomial.eval v P` whenever
`P.totalDegree ≤ d`. -/
theorem evalMvPolyHomogenize_one {d : ℕ} {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d)
    (v : ι → ℝ) :
    evalMvPolyHomogenize d P v 1 = MvPolynomial.eval v P := by
  rw [evalMvPolyHomogenize_eq_sum_homogeneousComponent]
  simp only [one_pow, mul_one, ← map_sum, sum_homogeneousComponent_of_totalDegree_le hdeg]

/-- For `1 ≤ d`, the homogenized polynomial `evalMvPolyHomogenize d P` vanishes at `(0, 0)` for
every `P : MvPolynomial ι ℝ`. -/
theorem evalMvPolyHomogenize_zero_zero {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial ι ℝ) :
    evalMvPolyHomogenize d P 0 0 = 0 := by
  have h := evalMvPolyHomogenize_smul d P 0 0 0
  have hd0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  simpa only [zero_smul, mul_zero, zero_pow hd0, zero_mul] using h

/-- On the open half-space `0 < y`, `evalMvPolyHomogenize d P v y` equals
`y ^ d * MvPolynomial.eval (y⁻¹ • v) P` whenever `P.totalDegree ≤ d`. -/
theorem evalMvPolyHomogenize_eq_pow_mul_eval_of_pos {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) (v : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    evalMvPolyHomogenize d P v y = y ^ d * MvPolynomial.eval (y⁻¹ • v) P := by
  calc
    evalMvPolyHomogenize d P v y
      = evalMvPolyHomogenize d P (y • (y⁻¹ • v)) (y * 1) := by
        rw [smul_inv_smul₀ hy.ne', mul_one]
    _ = y ^ d * evalMvPolyHomogenize d P (y⁻¹ • v) 1 :=
        evalMvPolyHomogenize_smul d P y (y⁻¹ • v) 1
    _ = y ^ d * MvPolynomial.eval (y⁻¹ • v) P := by
        rw [evalMvPolyHomogenize_one hdeg]

/-- When `1 ≤ d`, `P.totalDegree ≤ d`, and `0 < y`, `evalMvPolyHomogenize d P v y` factors as
`y ^ (d - 1)` times `TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) (v, y)`. -/
theorem evalMvPolyHomogenize_eq_pow_mul_realPerspective_of_pos {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d) (v : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    evalMvPolyHomogenize d P v y =
      y ^ (d - 1) * TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) (v, y) := by
  rw [evalMvPolyHomogenize_eq_pow_mul_eval_of_pos hdeg v hy, TauCeti.realPerspective_of_pos _ hy]
  have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd).symm
  conv_lhs => rw [hd_eq, pow_succ]
  rw [mul_assoc]

/-- Homogeneous-component Laurent expansion of the real perspective of a polynomial `P` of total
degree at most `d` on `0 < y`:
`realPerspective (fun x ↦ eval x P) (v, y) = ∑ k ∈ range (d + 1), eval v (P_k) * y ^ (1 - k)`. -/
theorem realPerspective_eval_mvPoly_of_pos {d : ℕ} {P : MvPolynomial ι ℝ}
    (hdeg : P.totalDegree ≤ d) (v : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) (v, y) =
      ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) * y ^ ((1 : ℤ) - (k : ℤ)) := by
  rw [TauCeti.realPerspective_of_pos _ hy]
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hdeg]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(MvPolynomial.homogeneousComponent_isHomogeneous k P).eval_smul,
    zpow_sub₀ hy.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  dsimp
  ring

end HomogenizeEval

/-! ### 3. Exactness of degree-$d$ polynomial perspective homogenization -/

section Exactness

variable {ι : Type*}

/-- Lifted perspective hull set of a polynomial constraint `P(x) ≤ 0` over `[xLo, xHi]` on
`y ∈ [0, 1]`. -/
noncomputable def polyPerspectiveHullSet (xLo xHi : ι → ℝ) (P : MvPolynomial ι ℝ) :
    Set ((ι → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) p ≤ 0 ∧
    InScaledBox xLo xHi p.1 p.2}

/-- Definitional equality for `polyPerspectiveHullSet`. -/
theorem polyPerspectiveHullSet_def (xLo xHi : ι → ℝ) (P : MvPolynomial ι ℝ) :
    polyPerspectiveHullSet xLo xHi P =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) p ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2} := by rfl

/-- Membership characterization for `polyPerspectiveHullSet`. -/
@[grind =]
theorem mem_polyPerspectiveHullSet_iff (xLo xHi : ι → ℝ) (P : MvPolynomial ι ℝ)
    (p : (ι → ℝ) × ℝ) :
    p ∈ polyPerspectiveHullSet xLo xHi P ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) p ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2 := Iff.rfl

/-- Degree-`d` homogenized polynomial sublevel set over the perspective-scaled box
`InScaledBox xLo xHi p.1 p.2` on `y ∈ [0, 1]`. -/
noncomputable def polyHomogenizedHullSet (xLo xHi : ι → ℝ) (d : ℕ) (P : MvPolynomial ι ℝ) :
    Set ((ι → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ evalMvPolyHomogenize d P p.1 p.2 ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2}

/-- Definitional equality for `polyHomogenizedHullSet`. -/
theorem polyHomogenizedHullSet_def (xLo xHi : ι → ℝ) (d : ℕ) (P : MvPolynomial ι ℝ) :
    polyHomogenizedHullSet xLo xHi d P =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        evalMvPolyHomogenize d P p.1 p.2 ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2} := by rfl

/-- Membership characterization for `polyHomogenizedHullSet`. -/
@[grind =]
theorem mem_polyHomogenizedHullSet_iff (xLo xHi : ι → ℝ) (d : ℕ) (P : MvPolynomial ι ℝ)
    (p : (ι → ℝ) × ℝ) :
    p ∈ polyHomogenizedHullSet xLo xHi d P ↔
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        evalMvPolyHomogenize d P p.1 p.2 ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2 := Iff.rfl

/-- On any perspective-scaled box `InScaledBox xLo xHi v y` with `0 ≤ y` (without assuming
`xLo ≤ xHi` or convexity of `P`), the perspective inequality `p_P(v, y) ≤ 0` is equivalent to the
degree-`d` homogenized polynomial inequality `evalMvPolyHomogenize d P v y ≤ 0` whenever `1 ≤ d`
and `P.totalDegree ≤ d`. -/
theorem realPerspective_eval_mvPoly_nonpos_iff {xLo xHi v : ι → ℝ} {y : ℝ} {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d) (hy0 : 0 ≤ y)
    (hv : InScaledBox xLo xHi v y) :
    TauCeti.realPerspective (fun x ↦ MvPolynomial.eval x P) (v, y) ≤ 0 ↔
      evalMvPolyHomogenize d P v y ≤ 0 := by
  rcases eq_or_lt_of_le hy0 with rfl | hy
  · obtain rfl : v = 0 := (inScaledBox_zero_iff xLo xHi v).mp hv
    rw [TauCeti.realPerspective_zero_right, evalMvPolyHomogenize_zero_zero hd P]
  · rw [evalMvPolyHomogenize_eq_pow_mul_realPerspective_of_pos hd hdeg v hy]
    have hpow : 0 < y ^ (d - 1) := pow_pos hy (d - 1)
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpow.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hpow⟩

/-- Exactness of degree-`d` polynomial perspective homogenization: for any `1 ≤ d` and any
polynomial `P` (not necessarily convex) with `P.totalDegree ≤ d`, the perspective hull set equals
the degree-`d` homogenized polynomial hull set for arbitrary bound vectors `xLo, xHi`. -/
theorem polyPerspectiveHullSet_eq_polyHomogenizedHullSet (xLo xHi : ι → ℝ) {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d) :
    polyPerspectiveHullSet xLo xHi P = polyHomogenizedHullSet xLo xHi d P := by
  ext ⟨v, y⟩
  simp only [mem_polyPerspectiveHullSet_iff, mem_polyHomogenizedHullSet_iff]
  exact and_congr_right fun hy0 ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hp, hv⟩ ↦ ⟨(realPerspective_eval_mvPoly_nonpos_iff hd hdeg hy0 hv).mp hp, hv⟩,
     fun ⟨hp, hv⟩ ↦ ⟨(realPerspective_eval_mvPoly_nonpos_iff hd hdeg hy0 hv).mpr hp, hv⟩⟩

/-- Function-level homogeneous-component Laurent expansion of `TauCeti.realPerspective h (v, y)` on
`0 < y` for any function `h` admitting a decomposition `h x = ∑ k ∈ range (d + 1), pHom k x` into
homogeneous functions `pHom k` of degree `k`. -/
theorem realPerspective_homogeneousSum_of_pos {d : ℕ} {h : (ι → ℝ) → ℝ}
    {pHom : ℕ → (ι → ℝ) → ℝ}
    (hh : ∀ x, h x = ∑ k ∈ Finset.range (d + 1), pHom k x)
    (hHom : ∀ k ≤ d, ∀ (t : ℝ) (v : ι → ℝ), pHom k (t • v) = t ^ k * pHom k v)
    (v : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    TauCeti.realPerspective h (v, y) =
      ∑ k ∈ Finset.range (d + 1), pHom k v * y ^ ((1 : ℤ) - (k : ℤ)) := by
  rw [TauCeti.realPerspective_of_pos h hy, hh (y⁻¹ • v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hHom k hk_le y⁻¹ v, zpow_sub₀ hy.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
  ring

/-- Function-level nonpositivity equivalence on `InScaledBox xLo xHi v y` (`0 ≤ y`) between the
perspective closure `TauCeti.realPerspective h (v, y) ≤ 0` and the degree-`d` homogenized sum
`∑ k ∈ range (d + 1), pHom k v * y ^ (d - k) ≤ 0` for `1 ≤ d`. -/
theorem realPerspective_homogeneousSum_nonpos_iff {xLo xHi v : ι → ℝ} {y : ℝ} {d : ℕ}
    (hd : 1 ≤ d) {h : (ι → ℝ) → ℝ} {pHom : ℕ → (ι → ℝ) → ℝ}
    (hh : ∀ x, h x = ∑ k ∈ Finset.range (d + 1), pHom k x)
    (hHom : ∀ k ≤ d, ∀ (t : ℝ) (u : ι → ℝ), pHom k (t • u) = t ^ k * pHom k u)
    (hy0 : 0 ≤ y) (hv : InScaledBox xLo xHi v y) :
    TauCeti.realPerspective h (v, y) ≤ 0 ↔
      ∑ k ∈ Finset.range (d + 1), pHom k v * y ^ (d - k) ≤ 0 := by
  rcases eq_or_lt_of_le hy0 with rfl | hy
  · obtain rfl : v = 0 := (inScaledBox_zero_iff xLo xHi v).mp hv
    rw [TauCeti.realPerspective_zero_right]
    have hsum0 : ∑ k ∈ Finset.range (d + 1), pHom k 0 * (0 : ℝ) ^ (d - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.sub_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hd), mul_zero]
      · have hp0 : pHom k 0 = 0 := by
          simpa only [zero_smul, zero_pow hk0, zero_mul] using hHom k hk_le 0 0
        rw [hp0, zero_mul]
    rw [hsum0]
  · have hfac : ∑ k ∈ Finset.range (d + 1), pHom k v * y ^ (d - k) =
        y ^ (d - 1) * TauCeti.realPerspective h (v, y) := by
      rw [TauCeti.realPerspective_of_pos h hy, hh (y⁻¹ • v), ← mul_assoc, Finset.mul_sum]
      have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hv_eq : v = y • (y⁻¹ • v) := (smul_inv_smul₀ hy.ne' v).symm
      conv_lhs => rw [hv_eq, hHom k hk_le y (y⁻¹ • v)]
      have hpow_k : y ^ k * (pHom k (y⁻¹ • v) * y ^ (d - k)) =
          y ^ (k + (d - k)) * pHom k (y⁻¹ • v) := by
        rw [pow_add]
        ring
      rw [mul_assoc, hpow_k, Nat.add_sub_of_le hk_le, ← pow_succ, hd_eq]
    rw [hfac]
    have hpow : 0 < y ^ (d - 1) := pow_pos hy (d - 1)
    exact ⟨fun hle ↦ mul_nonpos_of_nonneg_of_nonpos hpow.le hle,
      fun hle ↦ nonpos_of_mul_nonpos_right hle hpow⟩

/-- Function-level exactness of degree-`d` homogeneous-sum homogenization on `y ∈ [0, 1]` over any
perspective-scaled box `InScaledBox xLo xHi` when `1 ≤ d` and `h` decomposes into homogeneous
components `pHom k` of degree `k` for `0 ≤ k ≤ d`. -/
theorem perspectiveHullSet_eq_homogeneousSumSet (xLo xHi : ι → ℝ) {d : ℕ} (hd : 1 ≤ d)
    {h : (ι → ℝ) → ℝ} {pHom : ℕ → (ι → ℝ) → ℝ}
    (hh : ∀ x, h x = ∑ k ∈ Finset.range (d + 1), pHom k x)
    (hHom : ∀ k ≤ d, ∀ (t : ℝ) (v : ι → ℝ), pHom k (t • v) = t ^ k * pHom k v) :
    {p : (ι → ℝ) × ℝ |
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ TauCeti.realPerspective h p ≤ 0 ∧ InScaledBox xLo xHi p.1 p.2} =
    {p : (ι → ℝ) × ℝ |
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ∑ k ∈ Finset.range (d + 1), pHom k p.1 * p.2 ^ (d - k) ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2} := by
  ext ⟨v, y⟩
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hy0 ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hp, hv⟩ ↦ ⟨(realPerspective_homogeneousSum_nonpos_iff hd hh hHom hy0 hv).mp hp, hv⟩,
     fun ⟨hp, hv⟩ ↦ ⟨(realPerspective_homogeneousSum_nonpos_iff hd hh hHom hy0 hv).mpr hp, hv⟩⟩

end Exactness

/-! ### 4. Sharpness at $d = 0$ and concrete quadratic bridge -/

section SharpnessAndQuadratic

variable {ι : Type*}

/-- For the constant polynomial `1 : MvPolynomial ι ℝ`, `(0, 0)` belongs to
`polyPerspectiveHullSet xLo xHi 1` for every pair of bound vectors `xLo, xHi`. -/
theorem zero_mem_polyPerspectiveHullSet_one (xLo xHi : ι → ℝ) :
    ((0 : ι → ℝ), (0 : ℝ)) ∈ polyPerspectiveHullSet xLo xHi 1 := by
  rw [mem_polyPerspectiveHullSet_iff]
  exact ⟨le_rfl, zero_le_one, (TauCeti.realPerspective_zero_right _ 0).le,
    (inScaledBox_zero_iff xLo xHi 0).mpr rfl⟩

/-- For the constant polynomial `1 : MvPolynomial ι ℝ`, the lifted perspective hull set is
precisely the singleton `{(0, 0)}`. -/
theorem polyPerspectiveHullSet_one (xLo xHi : ι → ℝ) :
    polyPerspectiveHullSet xLo xHi 1 = {((0 : ι → ℝ), (0 : ℝ))} := by
  ext ⟨v, y⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    rw [mem_polyPerspectiveHullSet_iff] at hp
    rcases hp with ⟨hy0, _, hpersp, hv⟩
    have hy_eq : y = 0 := by
      rcases eq_or_lt_of_le hy0 with rfl | hy_pos
      · rfl
      · rw [TauCeti.realPerspective_of_pos _ hy_pos, map_one, mul_one] at hpersp
        exact absurd (lt_of_lt_of_le hy_pos hpersp) (lt_irrefl 0)
    subst hy_eq
    exact Prod.ext ((inScaledBox_zero_iff xLo xHi v).mp hv) rfl
  · rintro ⟨rfl, rfl⟩
    exact zero_mem_polyPerspectiveHullSet_one xLo xHi

/-- At degree `d = 0`, homogenizing the constant polynomial `1 : MvPolynomial ι ℝ` yields the
constant function `1` everywhere on `(ι → ℝ) × ℝ`. -/
theorem evalMvPolyHomogenize_zero_one (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize 0 (1 : MvPolynomial ι ℝ) v y = 1 := by
  have h1 : (1 : MvPolynomial ι ℝ) = MvPolynomial.C 1 := rfl
  rw [evalMvPolyHomogenize_eq_sum_homogeneousComponent, Finset.sum_range_one, Nat.sub_zero,
    pow_zero, mul_one, h1,
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C ι (1 : ℝ)),
    MvPolynomial.eval_C]

/-- At degree `d = 0`, the homogenized polynomial hull set of `1 : MvPolynomial ι ℝ` is empty. -/
theorem polyHomogenizedHullSet_zero_one (xLo xHi : ι → ℝ) :
    polyHomogenizedHullSet xLo xHi 0 1 = ∅ := by
  ext ⟨v, y⟩
  rw [mem_polyHomogenizedHullSet_iff, evalMvPolyHomogenize_zero_one]
  simp

/-- Sharpness of the degree threshold `1 ≤ d`: at `d = 0` and `P = 1`, the perspective hull set
`{(0, 0)}` does not equal the degree-`0` homogenized hull set `∅`. -/
theorem polyPerspectiveHullSet_one_ne_polyHomogenizedHullSet_zero (xLo xHi : ι → ℝ) :
    polyPerspectiveHullSet xLo xHi 1 ≠ polyHomogenizedHullSet xLo xHi 0 1 := by
  rw [polyPerspectiveHullSet_one, polyHomogenizedHullSet_zero_one]
  exact Set.singleton_ne_empty _

/-- At degree `d = 1`, homogenizing the constant polynomial `1 : MvPolynomial ι ℝ` evaluates to
`y`. -/
theorem evalMvPolyHomogenize_one_one (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize 1 (1 : MvPolynomial ι ℝ) v y = y := by
  have hdeg0 : (1 : MvPolynomial ι ℝ).totalDegree = 0 := MvPolynomial.totalDegree_one
  rw [evalMvPolyHomogenize_eq_sum_homogeneousComponent, Finset.sum_range_succ,
    Finset.sum_range_one,
    MvPolynomial.homogeneousComponent_eq_zero 1 1 (by omega),
    MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one ι ℝ)]
  simp

/-- At degree `d = 1`, homogenizing `1 : MvPolynomial ι ℝ` recovers the exact singleton
perspective hull set `{(0, 0)}`. -/
theorem polyHomogenizedHullSet_one_one (xLo xHi : ι → ℝ) :
    polyHomogenizedHullSet xLo xHi 1 1 = {((0 : ι → ℝ), (0 : ℝ))} := by
  have hdeg : (1 : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_one]
    exact zero_le_one
  rw [← polyPerspectiveHullSet_eq_polyHomogenizedHullSet xLo xHi le_rfl hdeg,
    polyPerspectiveHullSet_one]

/-- Multivariate quadratic polynomial `∑ i, ∑ j, Q i j * X i * X j + ∑ i, c i * X i + γ` on a
finite index type `ι`. -/
noncomputable def quadraticMvPoly [Fintype ι] (Q : Matrix ι ι ℝ) (c : ι → ℝ) (γ : ℝ) :
    MvPolynomial ι ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j +
    ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i +
    MvPolynomial.C γ

/-- Definitional equality for `quadraticMvPoly`. -/
theorem quadraticMvPoly_def [Fintype ι] (Q : Matrix ι ι ℝ) (c : ι → ℝ) (γ : ℝ) :
    quadraticMvPoly Q c γ =
      ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j +
        ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i +
        MvPolynomial.C γ := by rfl

/-- Evaluating `quadraticMvPoly Q c γ` at `x : ι → ℝ` yields `x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + γ`. -/
@[simp, grind =]
theorem eval_quadraticMvPoly [Fintype ι] (Q : Matrix ι ι ℝ) (c : ι → ℝ) (γ : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (quadraticMvPoly Q c γ) = x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + γ := by
  rw [quadraticMvPoly_def]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma isHomogeneous_quadraticMvPoly_quad [Fintype ι] (Q : Matrix ι ι ℝ) :
    (∑ i, ∑ j,
      MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j).IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun i _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_
  exact (MvPolynomial.isHomogeneous_C_mul_X (Q i j) i).mul (MvPolynomial.isHomogeneous_X ℝ j)

private lemma isHomogeneous_quadraticMvPoly_lin [Fintype ι] (c : ι → ℝ) :
    (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X (c i) i

/-- Every `quadraticMvPoly Q c γ` has total degree at most `2`. -/
theorem totalDegree_quadraticMvPoly_le [Fintype ι] (Q : Matrix ι ι ℝ) (c : ι → ℝ) (γ : ℝ) :
    (quadraticMvPoly Q c γ).totalDegree ≤ 2 := by
  rw [quadraticMvPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (isHomogeneous_quadraticMvPoly_quad Q).totalDegree_le
    · exact (isHomogeneous_quadraticMvPoly_lin c).totalDegree_le.trans (by decide)
  · exact (MvPolynomial.isHomogeneous_C ι γ).totalDegree_le.trans (by decide)

/-- Degree-`2` homogenization of `quadraticMvPoly Q c γ` evaluates to
`v ⬝ᵥ (Q *ᵥ v) + (c ⬝ᵥ v) * y + γ * y ^ 2` for any matrix `Q` (positive-semidefinite or
indefinite). -/
theorem evalMvPolyHomogenize_two_quadraticMvPoly [Fintype ι] (Q : Matrix ι ι ℝ) (c : ι → ℝ)
    (γ : ℝ) (v : ι → ℝ) (y : ℝ) :
    evalMvPolyHomogenize 2 (quadraticMvPoly Q c γ) v y =
      v ⬝ᵥ (Q *ᵥ v) + (c ⬝ᵥ v) * y + γ * y ^ 2 := by
  have hQ2 := isHomogeneous_quadraticMvPoly_quad Q
  have hc1 := isHomogeneous_quadraticMvPoly_lin c
  have hγ0 : (MvPolynomial.C γ : MvPolynomial ι ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C ι γ
  rw [evalMvPolyHomogenize_eq_sum_homogeneousComponent, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, quadraticMvPoly_def]
  simp only [map_add, MvPolynomial.homogeneousComponent_of_mem hQ2,
    MvPolynomial.homogeneousComponent_of_mem hc1, MvPolynomial.homogeneousComponent_of_mem hγ0,
    ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add, Nat.sub_self, pow_zero, mul_one,
    Nat.reduceSub, pow_one, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsumQ : (∑ i, ∑ j, Q i j * v i * v j) = ∑ i, ∑ j, v i * (Q i j * v j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsumQ]
  ring

/-- Exact quadratic perspective hull identity: for any matrix `Q : Matrix ι ι ℝ`, vector
`c : ι → ℝ`, scalar `γ : ℝ`, and arbitrary bounds `xLo, xHi : ι → ℝ`, the perspective hull set of
`quadraticMvPoly Q c γ` equals the degree-`2` homogenized quadratic sublevel set. -/
theorem polyPerspectiveHullSet_quadraticMvPoly_eq [Fintype ι] (xLo xHi : ι → ℝ)
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (γ : ℝ) :
    polyPerspectiveHullSet xLo xHi (quadraticMvPoly Q c γ) =
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        p.1 ⬝ᵥ (Q *ᵥ p.1) + (c ⬝ᵥ p.1) * p.2 + γ * p.2 ^ 2 ≤ 0 ∧
        InScaledBox xLo xHi p.1 p.2} := by
  have hd : 1 ≤ (2 : ℕ) := by decide
  rw [polyPerspectiveHullSet_eq_polyHomogenizedHullSet xLo xHi hd
    (totalDegree_quadraticMvPoly_le Q c γ)]
  ext ⟨v, y⟩
  rw [mem_polyHomogenizedHullSet_iff, Set.mem_ofPred_eq,
    evalMvPolyHomogenize_two_quadraticMvPoly]

/-- Whenever `x ↦ MvPolynomial.eval x P` is convex on `coordBoxSet xLo xHi`, the lifted
polynomial perspective hull set `polyPerspectiveHullSet xLo xHi P` is convex in `(ι → ℝ) × ℝ`. -/
theorem convex_polyPerspectiveHullSet {xLo xHi : ι → ℝ} {P : MvPolynomial ι ℝ}
    (hconv : ConvexOn ℝ (coordBoxSet xLo xHi) (fun x ↦ MvPolynomial.eval x P)) :
    Convex ℝ (polyPerspectiveHullSet xLo xHi P) := by
  rintro ⟨v₁, y₁⟩ hp₁ ⟨v₂, y₂⟩ hp₂ a b ha hb hab
  rw [mem_polyPerspectiveHullSet_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hy₁0, hy₁1, hp₁_le, hv₁⟩
  rcases hp₂ with ⟨hy₂0, hy₂1, hp₂_le, hv₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁_le hp₂_le hv₁ hv₂ ⊢
  have hy0 : 0 ≤ a * y₁ + b * y₂ := add_nonneg (mul_nonneg ha hy₁0) (mul_nonneg hb hy₂0)
  have hy1 : a * y₁ + b * y₂ ≤ 1 := by
    calc
      a * y₁ + b * y₂ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁1 ha) (mul_le_mul_of_nonneg_left hy₂1 hb)
      _ = 1 := by linarith
  have hv : InScaledBox xLo xHi (a • v₁ + b • v₂) (a * y₁ + b * y₂) := by
    rw [inScaledBox_iff] at hv₁ hv₂ ⊢
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc
        xLo j * (a * y₁ + b * y₂) = a * (xLo j * y₁) + b * (xLo j * y₂) := by ring
        _ ≤ a * v₁ j + b * v₂ j :=
          add_le_add (mul_le_mul_of_nonneg_left (hv₁ j).1 ha)
            (mul_le_mul_of_nonneg_left (hv₂ j).1 hb)
    · calc
        a * v₁ j + b * v₂ j ≤ a * (xHi j * y₁) + b * (xHi j * y₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (hv₁ j).2 ha)
            (mul_le_mul_of_nonneg_left (hv₂ j).2 hb)
        _ = xHi j * (a * y₁ + b * y₂) := by ring
  refine ⟨hy0, hy1, ?_, hv⟩
  set f : (ι → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x P
  by_cases hay₁ : a * y₁ = 0
  · have hav₁ : a • v₁ = 0 := by
      rcases mul_eq_zero.mp hay₁ with rfl | rfl
      · simp
      · rw [(inScaledBox_zero_iff xLo xHi v₁).mp hv₁, smul_zero]
    rw [hav₁, zero_add, hay₁, zero_add]
    rcases eq_or_lt_of_le (mul_nonneg hb hy₂0) with hby₂ | hby₂
    · rw [← hby₂, TauCeti.realPerspective_zero_right]
    · have hb_pos : 0 < b := pos_of_mul_pos_left hby₂ hy₂0
      have hy₂_pos : 0 < y₂ := pos_of_mul_pos_right hby₂ hb
      have hsmul : (b • v₂, b * y₂) = b • (v₂, y₂) := rfl
      rw [hsmul, TauCeti.realPerspective_smul_of_pos f hb_pos hy₂_pos]
      exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le hp₂_le
  · by_cases hby₂ : b * y₂ = 0
    · have hbv₂ : b • v₂ = 0 := by
        rcases mul_eq_zero.mp hby₂ with rfl | rfl
        · simp
        · rw [(inScaledBox_zero_iff xLo xHi v₂).mp hv₂, smul_zero]
      rw [hbv₂, add_zero, hby₂, add_zero]
      have hay₁_pos : 0 < a * y₁ := lt_of_le_of_ne (mul_nonneg ha hy₁0) (Ne.symm hay₁)
      have ha_pos : 0 < a := pos_of_mul_pos_left hay₁_pos hy₁0
      have hy₁_pos : 0 < y₁ := pos_of_mul_pos_right hay₁_pos ha
      have hsmul : (a • v₁, a * y₁) = a • (v₁, y₁) := rfl
      rw [hsmul, TauCeti.realPerspective_smul_of_pos f ha_pos hy₁_pos]
      exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le hp₁_le
    · have hay₁_pos : 0 < a * y₁ := lt_of_le_of_ne (mul_nonneg ha hy₁0) (Ne.symm hay₁)
      have hby₂_pos : 0 < b * y₂ := lt_of_le_of_ne (mul_nonneg hb hy₂0) (Ne.symm hby₂)
      have hy₁_pos : 0 < y₁ := pos_of_mul_pos_right hay₁_pos ha
      have hy₂_pos : 0 < y₂ := pos_of_mul_pos_right hby₂_pos hb
      have hmem₁ : (v₁, y₁) ∈ {p : (ι → ℝ) × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ coordBoxSet xLo xHi} :=
        ⟨hy₁_pos,
          (mem_coordBoxSet_iff xLo xHi _).mpr ((inScaledBox_pos_iff hy₁_pos xLo xHi v₁).mp hv₁)⟩
      have hmem₂ : (v₂, y₂) ∈ {p : (ι → ℝ) × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ coordBoxSet xLo xHi} :=
        ⟨hy₂_pos,
          (mem_coordBoxSet_iff xLo xHi _).mpr ((inScaledBox_pos_iff hy₂_pos xLo xHi v₂).mp hv₂)⟩
      have hpersp := (TauCeti.convexOn_realPerspective hconv).2 hmem₁ hmem₂ ha hb hab
      have hcomb : (a • v₁ + b • v₂, a * y₁ + b * y₂) = a • (v₁, y₁) + b • (v₂, y₂) := rfl
      rw [hcomb]
      exact hpersp.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp₁_le)
        (mul_nonpos_of_nonneg_of_nonpos hb hp₂_le))

/-- Whenever `1 ≤ d`, `P.totalDegree ≤ d`, and `x ↦ MvPolynomial.eval x P` is convex on
`coordBoxSet xLo xHi`, the degree-`d` homogenized polynomial sublevel set
`polyHomogenizedHullSet xLo xHi d P` is convex in `(ι → ℝ) × ℝ`, even when the homogenized
polynomial itself is indefinite on `(ι → ℝ) × ℝ`. -/
theorem convex_polyHomogenizedHullSet {xLo xHi : ι → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial ι ℝ} (hdeg : P.totalDegree ≤ d)
    (hconv : ConvexOn ℝ (coordBoxSet xLo xHi) (fun x ↦ MvPolynomial.eval x P)) :
    Convex ℝ (polyHomogenizedHullSet xLo xHi d P) := by
  rw [← polyPerspectiveHullSet_eq_polyHomogenizedHullSet xLo xHi hd hdeg]
  exact convex_polyPerspectiveHullSet hconv

/-- For the convex univariate quadratic `P(X) = X^2 - 1` (`P_2^hom(v, y) = v^2 - y^2`), the
degree-`2` homogenized polynomial is not convex on `((Unit → ℝ) × ℝ)`, illustrating that degree-`d`
homogenization preserves convexity of the sublevel set on the scaled box rather than convexity of
the defining polynomial. -/
theorem not_convexOn_evalMvPolyHomogenize_two_sq_sub_one :
    ¬ ConvexOn ℝ (Set.univ : Set ((Unit → ℝ) × ℝ))
      (fun p ↦ evalMvPolyHomogenize 2 (MvPolynomial.X () ^ 2 - 1) p.1 p.2) := by
  intro hconv
  have hQ : (MvPolynomial.X () ^ 2 - 1 : MvPolynomial Unit ℝ) =
      quadraticMvPoly (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) 0 (-1) := by
    rw [quadraticMvPoly_def]
    simp [pow_two, sub_eq_add_neg]
  have hmid := @hconv.2 (0, 0) trivial (0, 2) trivial (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [hQ, evalMvPolyHomogenize_two_quadraticMvPoly, smul_eq_mul, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, add_zero, mul_zero, zero_add] at hmid
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Pi.zero_apply, mul_zero, zero_mul, add_zero] at hmid
  norm_num at hmid

end SharpnessAndQuadratic

end PaperLib.Optimization
