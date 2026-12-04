module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# The $\ell^1(E)$ Probability Simplex and Face-Preserving Surjectivity

This module develops the $\ell^1(E)$ probability simplex, scaled nonnegative simplices, and the
nonnegative unit ball inside `lp (fun _ : E ↦ ℝ) 1` for an arbitrary index type `E`, establishing
their geometric, topological, and combinatorial foundations for quadratic and polynomial stochastic
operators:

* Scaled simplices `Dynamics.lpScaledSimplex`, the probability simplex `Dynamics.lpSimplex`, the
  nonnegative sub-probability unit ball `Dynamics.lpPosUnitBall`, standard basis vectors
  `Dynamics.lpStdBasis` (defined without any `DecidableEq` assumption), support orthogonality
  `Dynamics.AreSupportOrthogonal`, and the coordinate pairing `Dynamics.lpDot`.
* Bounded linear summation `Dynamics.lpSumCLM`, convexity and closedness of the scaled simplices
  and nonnegative unit ball, equivalence of $\ell^1$-norm convergence and coordinatewise
  convergence on `Dynamics.lpSimplex` (`Dynamics.tendsto_lpSimplex_iff_forall_tendsto`), the
  coordinate homeomorphism `Dynamics.lpSimplexCoordHomeomorph`, and the compactness dichotomy
  between finite and infinite state spaces (`Dynamics.isCompact_lpSimplex`,
  `Dynamics.not_isCompact_lpSimplex`).
* Characterizations of support orthogonality via vanishing coordinatewise products and vanishing
  `Dynamics.lpDot` on nonnegative vectors, together with the $m$-fold Cauchy product identity over
  `Fin m → E` (`Dynamics.tsum_pow_eq_tsum_pi`, `Dynamics.tsum_pow_lp_one`).
* Surjectivity of continuous face-preserving self-maps of a finite-dimensional simplex
  (`Dynamics.surjOn_lpSimplex_of_support_subset`), proved via Brouwer's fixed-point theorem,
  together with a sharpness witness showing necessity of face preservation
  (`Dynamics.exists_continuous_mapsTo_lpSimplex_not_surjOn`).

## Main declarations

* `Dynamics.lpScaledSimplex`, `Dynamics.lpSimplex`, `Dynamics.lpPosUnitBall`:
  scaled nonnegative simplices, the $\ell^1(E)$ probability simplex, and the nonnegative unit ball.
* `Dynamics.lpStdBasis`: standard basis vectors $e_i \in \ell^1(E)$ without `DecidableEq` binders.
* `Dynamics.AreSupportOrthogonal`, `Dynamics.lpDot`: disjointness of coordinate supports and the
  absolutely convergent coordinate pairing $\sum_i x_i y_i$ on $\ell^1(E)$.
* `Dynamics.summable_lp_one`, `Dynamics.summable_abs_lp_one`, `Dynamics.norm_lp_one_eq_tsum_abs`:
  summability, absolute summability, and $\ell^1$-norm expansion of vectors in $\ell^1(E)$.
* `Dynamics.lpSumCLM`: total coordinate summation as a norm-contractive continuous linear map
  $\ell^1(E) \to \mathbb{R}$.
* `Dynamics.tendsto_lpSimplex_iff_forall_tendsto`, `Dynamics.lpSimplexCoordHomeomorph`:
  equivalence of $\ell^1$ and pointwise convergence on `Dynamics.lpSimplex`, bundled as a
  homeomorphism onto its coordinate image in `E → ℝ`.
* `Dynamics.isCompact_lpSimplex`, `Dynamics.not_isCompact_lpSimplex`: compactness of
  `Dynamics.lpSimplex E` when `E` is finite and non-compactness when `E` is infinite.
* `Dynamics.summable_mul_lp_one`, `Dynamics.abs_lpDot_le`,
  `Dynamics.areSupportOrthogonal_iff_lpDot_eq_zero`, `Dynamics.summable_pi_prod_of_nonneg`,
  `Dynamics.tsum_pow_eq_tsum_pi`, `Dynamics.tsum_pow_lp_one`: $\ell^1$-norm bound and support
  orthogonality for `Dynamics.lpDot`, together with $m$-fold product expansions of powers of
  nonnegative convergent series.
* `Dynamics.surjOn_lpSimplex_of_support_subset`,
  `Dynamics.exists_continuous_mapsTo_lpSimplex_not_surjOn`: Brouwer surjectivity for continuous
  face-preserving self-maps of `Dynamics.lpSimplex E` (`[Finite E]`) and sharpness without face
  preservation on `Fin 2`.
-/

public section

open Filter Finset Function Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Carriers, standard basis vectors, and basic membership API -/

section Carriers

/-- The scaled nonnegative simplex of total mass `r` in `ℓ¹(E)`, consisting of all vectors
`x : lp (fun _ : E ↦ ℝ) 1` with nonnegative coordinates summing to `r`. -/
def lpScaledSimplex (E : Type*) (r : ℝ) : Set (lp (fun _ : E ↦ ℝ) 1) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑' i, x i = r}

/-- Definitional unfolding of `Dynamics.lpScaledSimplex`. -/
theorem lpScaledSimplex_def (E : Type*) (r : ℝ) :
    lpScaledSimplex E r = {x | (∀ i, 0 ≤ x i) ∧ ∑' i, x i = r} :=
  (rfl)

/-- Membership characterization for `Dynamics.lpScaledSimplex`. -/
@[simp, grind =]
theorem mem_lpScaledSimplex_iff {E : Type*} {r : ℝ} {x : lp (fun _ : E ↦ ℝ) 1} :
    x ∈ lpScaledSimplex E r ↔ (∀ i, 0 ≤ x i) ∧ ∑' i, x i = r :=
  Iff.rfl

/-- The probability simplex in `ℓ¹(E)`, consisting of all vectors `x : lp (fun _ : E ↦ ℝ) 1`
with nonnegative coordinates summing to `1`. -/
def lpSimplex (E : Type*) : Set (lp (fun _ : E ↦ ℝ) 1) :=
  lpScaledSimplex E 1

/-- Definitional unfolding of `Dynamics.lpSimplex`. -/
theorem lpSimplex_def (E : Type*) :
    lpSimplex E = lpScaledSimplex E 1 :=
  (rfl)

/-- Membership characterization for `Dynamics.lpSimplex`. -/
@[simp, grind =]
theorem mem_lpSimplex_iff {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1} :
    x ∈ lpSimplex E ↔ (∀ i, 0 ≤ x i) ∧ ∑' i, x i = 1 :=
  Iff.rfl

/-- The nonnegative sub-probability unit ball in `ℓ¹(E)`, consisting of all vectors
`x : lp (fun _ : E ↦ ℝ) 1` with nonnegative coordinates of total sum at most `1`. -/
def lpPosUnitBall (E : Type*) : Set (lp (fun _ : E ↦ ℝ) 1) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑' i, x i ≤ 1}

/-- Definitional unfolding of `Dynamics.lpPosUnitBall`. -/
theorem lpPosUnitBall_def (E : Type*) :
    lpPosUnitBall E = {x | (∀ i, 0 ≤ x i) ∧ ∑' i, x i ≤ 1} :=
  (rfl)

/-- Membership characterization for `Dynamics.lpPosUnitBall`. -/
@[simp, grind =]
theorem mem_lpPosUnitBall_iff {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1} :
    x ∈ lpPosUnitBall E ↔ (∀ i, 0 ≤ x i) ∧ ∑' i, x i ≤ 1 :=
  Iff.rfl

/-- The `i`-th standard basis vector `e_i` in `ℓ¹(E)`, equal to `1` at coordinate `i` and `0` at
every other coordinate, defined without a `DecidableEq E` assumption. -/
noncomputable def lpStdBasis (E : Type*) (i : E) : lp (fun _ : E ↦ ℝ) 1 := by
  classical
  exact lp.single 1 i 1

/-- Under `DecidableEq E`, `lpStdBasis E i` agrees with `lp.single 1 i 1`. -/
theorem lpStdBasis_eq_single (E : Type*) [DecidableEq E] (i : E) :
    lpStdBasis E i = lp.single 1 i 1 := by
  unfold lpStdBasis
  congr
  exact Subsingleton.elim _ _

/-- Two vectors in `ℓ¹(E)` are **support-orthogonal** if their coordinate supports in `E` are
disjoint. -/
def AreSupportOrthogonal {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) : Prop :=
  Disjoint (Function.support (x : E → ℝ)) (Function.support (y : E → ℝ))

/-- Definitional unfolding of `Dynamics.AreSupportOrthogonal`. -/
theorem areSupportOrthogonal_def {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) :
    AreSupportOrthogonal x y =
      Disjoint (Function.support (x : E → ℝ)) (Function.support (y : E → ℝ)) :=
  (rfl)

/-- The coordinatewise pairing `∑' i, x i * y i` of two vectors `x, y` in `ℓ¹(E)`. -/
noncomputable def lpDot {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) : ℝ :=
  ∑' i : E, x i * y i

/-- Definitional unfolding of `Dynamics.lpDot`. -/
theorem lpDot_def {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) :
    lpDot x y = ∑' i : E, x i * y i :=
  (rfl)

/-- The `i`-th coordinate of `lpStdBasis E i` equals `1`. -/
@[simp, grind =]
theorem lpStdBasis_apply_self {E : Type*} (i : E) :
    lpStdBasis E i i = 1 := by
  classical
  rw [lpStdBasis_eq_single, lp.single_apply_self]

/-- At any coordinate `j ≠ i`, `lpStdBasis E i j` vanishes. -/
@[simp, grind =]
theorem lpStdBasis_apply_of_ne {E : Type*} {i j : E} (h : j ≠ i) :
    lpStdBasis E i j = 0 := by
  classical
  exact (congrArg (fun x : lp (fun _ : E ↦ ℝ) 1 ↦ x j) (lpStdBasis_eq_single E i)).trans
    (lp.single_apply_ne 1 i 1 h)

/-- Coordinate characterization of `Dynamics.lpStdBasis` via classical `if-then-else`. -/
theorem lpStdBasis_def (E : Type*) (i : E) :
    (lpStdBasis E i : E → ℝ) =
      fun j ↦ @ite ℝ (j = i) (Classical.propDecidable (j = i)) 1 0 := by
  classical
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Conditional `if-then-else` formula for coordinates of `Dynamics.lpStdBasis`. -/
theorem lpStdBasis_apply_ite {E : Type*} (i j : E) [Decidable (j = i)] :
    lpStdBasis E i j = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h
    exact lpStdBasis_apply_self j
  · exact lpStdBasis_apply_of_ne h

/-- Every coordinate of `lpStdBasis E i` is nonnegative. -/
@[simp]
theorem lpStdBasis_nonneg {E : Type*} (i j : E) : 0 ≤ lpStdBasis E i j := by
  classical
  rw [lpStdBasis_apply_ite]
  split_ifs <;> norm_num

/-- The coordinates of `lpStdBasis E i` sum to `1`. -/
@[simp, grind =]
theorem tsum_lpStdBasis {E : Type*} (i : E) : ∑' j : E, lpStdBasis E i j = 1 := by
  classical
  rw [lpStdBasis_eq_single, lp.coeFn_single, tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- Every standard basis vector `lpStdBasis E i` belongs to `lpSimplex E`. -/
theorem lpStdBasis_mem_lpSimplex {E : Type*} (i : E) :
    lpStdBasis E i ∈ lpSimplex E :=
  ⟨lpStdBasis_nonneg i, tsum_lpStdBasis i⟩

/-- The coordinates of any `x : lp (fun _ : E ↦ ℝ) 1` are absolutely summable. -/
theorem summable_abs_lp_one {E : Type*} (x : lp (fun _ : E ↦ ℝ) 1) :
    Summable (fun i : E ↦ |x i|) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

/-- Every vector `x : lp (fun _ : E ↦ ℝ) 1` has summable coordinates. -/
theorem summable_lp_one {E : Type*} (x : lp (fun _ : E ↦ ℝ) 1) :
    Summable (x : E → ℝ) :=
  (summable_abs_lp_one x).of_abs

/-- The `ℓ¹`-norm of `x : lp (fun _ : E ↦ ℝ) 1` equals the series of absolute values of its
coordinates. -/
theorem norm_lp_one_eq_tsum_abs {E : Type*} (x : lp (fun _ : E ↦ ℝ) 1) :
    ‖x‖ = ∑' i : E, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

/-- Every vector in `lpScaledSimplex E r` has `ℓ¹`-norm `r`. -/
theorem norm_eq_of_mem_lpScaledSimplex {E : Type*} {r : ℝ} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpScaledSimplex E r) : ‖x‖ = r := by
  rw [norm_lp_one_eq_tsum_abs]
  exact (tsum_congr fun i ↦ abs_of_nonneg (hx.1 i)).trans hx.2

/-- Every probability vector in `lpSimplex E` has `ℓ¹`-norm `1`. -/
theorem norm_eq_one_of_mem_lpSimplex {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpSimplex E) : ‖x‖ = 1 :=
  norm_eq_of_mem_lpScaledSimplex hx

/-- Every standard basis vector `lpStdBasis E i` has unit `ℓ¹`-norm. -/
@[simp]
theorem norm_lpStdBasis {E : Type*} (i : E) : ‖lpStdBasis E i‖ = 1 :=
  norm_eq_one_of_mem_lpSimplex (lpStdBasis_mem_lpSimplex i)

/-- The standard basis map `lpStdBasis E : E → lp (fun _ : E ↦ ℝ) 1` is injective. -/
theorem lpStdBasis_injective (E : Type*) : Function.Injective (lpStdBasis E) := by
  intro i j hij
  by_contra hne
  have hval : lpStdBasis E i i = lpStdBasis E j i :=
    congrArg (fun x : lp (fun _ : E ↦ ℝ) 1 ↦ x i) hij
  rw [lpStdBasis_apply_self, lpStdBasis_apply_of_ne hne] at hval
  exact one_ne_zero hval

/-- Each coordinate of `x ∈ lpScaledSimplex E r` is bounded above by `r`. -/
theorem apply_le_of_mem_lpScaledSimplex {E : Type*} {r : ℝ} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpScaledSimplex E r) (i : E) : x i ≤ r :=
  ((summable_lp_one x).le_tsum i fun j _ ↦ hx.1 j).trans_eq hx.2

/-- Each coordinate of `x ∈ lpSimplex E` is bounded above by `1`. -/
theorem apply_le_one_of_mem_lpSimplex {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpSimplex E) (i : E) : x i ≤ 1 :=
  apply_le_of_mem_lpScaledSimplex hx i

/-- The zero vector belongs to `lpScaledSimplex E 0`. -/
theorem zero_mem_lpScaledSimplex_zero (E : Type*) :
    (0 : lp (fun _ : E ↦ ℝ) 1) ∈ lpScaledSimplex E 0 := by
  simp

/-- The zero vector is the unique element of `lpScaledSimplex E 0`. -/
theorem eq_zero_of_mem_lpScaledSimplex_zero {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpScaledSimplex E 0) : x = 0 :=
  norm_eq_zero.mp (norm_eq_of_mem_lpScaledSimplex hx)

/-- For `r < 0`, the scaled simplex `lpScaledSimplex E r` is empty. -/
theorem lpScaledSimplex_empty_of_neg (E : Type*) {r : ℝ} (hr : r < 0) :
    lpScaledSimplex E r = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  linarith [norm_nonneg x, norm_eq_of_mem_lpScaledSimplex hx]

/-- Nonnegative scalar multiplication maps `lpScaledSimplex E r` into
`lpScaledSimplex E (c * r)`. -/
theorem smul_mem_lpScaledSimplex {E : Type*} {r c : ℝ} (hc : 0 ≤ c) {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpScaledSimplex E r) : c • x ∈ lpScaledSimplex E (c * r) := by
  refine ⟨fun i ↦ mul_nonneg hc (hx.1 i), ?_⟩
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, tsum_mul_left, hx.2]

/-- Normalizing any vector `x ∈ lpScaledSimplex E r` with `0 < r` by `r⁻¹` yields an element of
`lpSimplex E`. -/
theorem inv_smul_mem_lpSimplex {E : Type*} {r : ℝ} (hr : 0 < r) {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpScaledSimplex E r) : r⁻¹ • x ∈ lpSimplex E := by
  rw [lpSimplex_def, ← inv_mul_cancel₀ hr.ne']
  exact smul_mem_lpScaledSimplex (inv_nonneg.mpr hr.le) hx

/-- The probability simplex `lpSimplex E` is contained in `lpPosUnitBall E`. -/
theorem lpSimplex_subset_lpPosUnitBall (E : Type*) :
    lpSimplex E ⊆ lpPosUnitBall E :=
  fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- The nonnegative unit ball `lpPosUnitBall E` decomposes as the union of the scaled simplices
`lpScaledSimplex E r` over `r ∈ Set.Icc 0 1`. -/
theorem lpPosUnitBall_eq_biUnion_Icc (E : Type*) :
    lpPosUnitBall E = ⋃ r ∈ Set.Icc (0 : ℝ) 1, lpScaledSimplex E r := by
  ext x
  simp only [mem_lpPosUnitBall_iff, mem_iUnion, Set.mem_Icc, mem_lpScaledSimplex_iff]
  constructor
  · rintro ⟨hx_nn, hx_le⟩
    exact ⟨∑' i, x i, ⟨tsum_nonneg hx_nn, hx_le⟩, hx_nn, rfl⟩
  · rintro ⟨r, ⟨_, hr_le⟩, hx_nn, hx_sum⟩
    exact ⟨hx_nn, hx_sum.le.trans hr_le⟩

/-- Removing `lpSimplex E` from `lpPosUnitBall E` yields the union of the scaled simplices
`lpScaledSimplex E r` over `r ∈ Set.Ico 0 1`. -/
theorem lpPosUnitBall_diff_lpSimplex_eq_biUnion_Ico (E : Type*) :
    lpPosUnitBall E \ lpSimplex E = ⋃ r ∈ Set.Ico (0 : ℝ) 1, lpScaledSimplex E r := by
  ext x
  simp only [Set.mem_sdiff, mem_lpPosUnitBall_iff, mem_lpSimplex_iff, not_and, mem_iUnion,
    Set.mem_Ico, mem_lpScaledSimplex_iff]
  constructor
  · rintro ⟨⟨hx_nn, hx_le⟩, hx_not_one⟩
    exact ⟨∑' i, x i, ⟨tsum_nonneg hx_nn, lt_of_le_of_ne hx_le (hx_not_one hx_nn)⟩, hx_nn, rfl⟩
  · rintro ⟨r, ⟨_, hr_lt⟩, hx_nn, hx_sum⟩
    refine ⟨⟨hx_nn, hx_sum.le.trans hr_lt.le⟩, fun _ ↦ ?_⟩
    linarith

end Carriers

/-! ### 2. Convexity, closedness, coordinatewise convergence, and compactness dichotomy -/

section TopologyAndConvexity

private noncomputable def lpSumLM (E : Type*) : lp (fun _ : E ↦ ℝ) 1 →ₗ[ℝ] ℝ where
  toFun x := ∑' i : E, x i
  map_add' x y := (summable_lp_one x).tsum_add (summable_lp_one y)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, tsum_mul_left]

private lemma lpSumLM_apply {E : Type*} (x : lp (fun _ : E ↦ ℝ) 1) :
    lpSumLM E x = ∑' i : E, x i :=
  rfl

/-- Total coordinate summation `x ↦ ∑' i, x i` on `ℓ¹(E)` as a continuous linear functional. -/
noncomputable def lpSumCLM (E : Type*) : lp (fun _ : E ↦ ℝ) 1 →L[ℝ] ℝ :=
  (lpSumLM E).mkContinuous 1 fun x ↦ by
    rw [one_mul, lpSumLM_apply]
    exact lp.norm_tsum_le x

/-- Evaluation of `Dynamics.lpSumCLM` as the series of coordinates. -/
@[simp, grind =]
theorem lpSumCLM_apply {E : Type*} (x : lp (fun _ : E ↦ ℝ) 1) :
    lpSumCLM E x = ∑' i : E, x i :=
  LinearMap.mkContinuous_apply _ _ _ x

/-- Pointwise characterization of `Dynamics.lpSumCLM`. -/
theorem lpSumCLM_def (E : Type*) :
    (lpSumCLM E : lp (fun _ : E ↦ ℝ) 1 → ℝ) = fun x ↦ ∑' i : E, x i :=
  funext lpSumCLM_apply

/-- The operator norm of `lpSumCLM E` is at most `1`. -/
theorem norm_lpSumCLM_le (E : Type*) : ‖lpSumCLM E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every scaled simplex `lpScaledSimplex E r` is convex in `ℓ¹(E)`. -/
theorem convex_lpScaledSimplex (E : Type*) (r : ℝ) :
    Convex ℝ (lpScaledSimplex E r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hsum : lpSumCLM E (a • x + b • y) = a * lpSumCLM E x + b * lpSumCLM E y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← lpSumCLM_apply, hsum, lpSumCLM_apply, lpSumCLM_apply, hx.2, hy.2, ← add_mul, hab, one_mul]

/-- The probability simplex `lpSimplex E` is convex in `ℓ¹(E)`. -/
theorem convex_lpSimplex (E : Type*) : Convex ℝ (lpSimplex E) :=
  convex_lpScaledSimplex E 1

/-- The nonnegative unit ball `lpPosUnitBall E` is convex in `ℓ¹(E)`. -/
theorem convex_lpPosUnitBall (E : Type*) : Convex ℝ (lpPosUnitBall E) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hsum : lpSumCLM E (a • x + b • y) = a * lpSumCLM E x + b * lpSumCLM E y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← lpSumCLM_apply, hsum, lpSumCLM_apply, lpSumCLM_apply]
  calc
    a * ∑' i, x i + b * ∑' i, y i ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

private lemma continuous_coord_lp_one {E : Type*} (i : E) :
    Continuous (fun x : lp (fun _ : E ↦ ℝ) 1 ↦ x i) :=
  (continuous_apply i).comp lp.uniformContinuous_coe.continuous

private lemma isClosed_nonneg_orthant_lp_one (E : Type*) :
    IsClosed {x : lp (fun _ : E ↦ ℝ) 1 | ∀ i, 0 ≤ x i} := by
  have heq : {x : lp (fun _ : E ↦ ℝ) 1 | ∀ i, 0 ≤ x i} = ⋂ i : E, {x | 0 ≤ x i} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_coord_lp_one i)

/-- Every scaled simplex `lpScaledSimplex E r` is closed in `ℓ¹(E)`. -/
theorem isClosed_lpScaledSimplex (E : Type*) (r : ℝ) :
    IsClosed (lpScaledSimplex E r) := by
  have heq : lpScaledSimplex E r = {x | ∀ i, 0 ≤ x i} ∩ (lpSumCLM E) ⁻¹' {r} := by
    ext x
    simp
  rw [heq]
  exact (isClosed_nonneg_orthant_lp_one E).inter
    (isClosed_singleton.preimage (lpSumCLM E).continuous)

/-- The probability simplex `lpSimplex E` is closed in `ℓ¹(E)`. -/
theorem isClosed_lpSimplex (E : Type*) : IsClosed (lpSimplex E) :=
  isClosed_lpScaledSimplex E 1

/-- The nonnegative unit ball `lpPosUnitBall E` is closed in `ℓ¹(E)`. -/
theorem isClosed_lpPosUnitBall (E : Type*) : IsClosed (lpPosUnitBall E) := by
  have heq : lpPosUnitBall E = {x | ∀ i, 0 ≤ x i} ∩ (lpSumCLM E) ⁻¹' Set.Iic 1 := by
    ext x
    simp
  rw [heq]
  exact (isClosed_nonneg_orthant_lp_one E).inter
    (isClosed_Iic.preimage (lpSumCLM E).continuous)

private lemma norm_sub_le_of_mem_lpSimplex {E : Type*}
    {y x : lp (fun _ : E ↦ ℝ) 1} (hy : y ∈ lpSimplex E) (hx : x ∈ lpSimplex E) (s : Finset E) :
    ‖y - x‖ ≤ 2 * (∑ i ∈ s, |y i - x i|) + 2 * (1 - ∑ i ∈ s, x i) := by
  classical
  let g : E → ℝ := fun i ↦ if i ∈ s then 2 * |y i - x i| else 2 * x i
  have hg_eq : g = fun i ↦ (if i ∈ s then 2 * |y i - x i| else 0) +
      (2 * x i - if i ∈ s then 2 * x i else 0) := by
    ext i; simp only [g]; split_ifs <;> ring
  have h1_out : ∀ i ∉ s, (if i ∈ s then 2 * |y i - x i| else (0 : ℝ)) = 0 := by
    intro i hi; split_ifs; rfl
  have h2_out : ∀ i ∉ s, (if i ∈ s then 2 * x i else (0 : ℝ)) = 0 := by
    intro i hi; split_ifs; rfl
  have hs1 : Summable (fun i : E ↦ if i ∈ s then 2 * |y i - x i| else 0) :=
    summable_of_ne_finset_zero h1_out
  have hs2 : Summable (fun i : E ↦ if i ∈ s then 2 * x i else 0) :=
    summable_of_ne_finset_zero h2_out
  have hg_sum : Summable g := hg_eq ▸ hs1.add (((summable_lp_one x).mul_left 2).sub hs2)
  have hdiff_sum : Summable (fun i : E ↦ y i - x i) :=
    (summable_lp_one y).sub (summable_lp_one x)
  have hbound : ∀ i : E, |y i - x i| ≤ (y i - x i) + g i := by
    intro i
    simp only [g]
    have hyi := hy.1 i
    have hxi := hx.1 i
    split_ifs <;> rcases le_or_gt (x i) (y i) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
  rw [norm_lp_one_eq_tsum_abs (y - x)]
  calc
    (∑' i : E, |y i - x i|) ≤ ∑' i : E, ((y i - x i) + g i) :=
      (summable_abs_lp_one (y - x)).tsum_le_tsum hbound (hdiff_sum.add hg_sum)
    _ = (∑' i : E, (y i - x i)) + ∑' i : E, g i := hdiff_sum.tsum_add hg_sum
    _ = 0 + ∑' i : E, g i := by
      rw [(summable_lp_one y).tsum_sub (summable_lp_one x), hy.2, hx.2, sub_self]
    _ = 2 * (∑ i ∈ s, |y i - x i|) + 2 * (1 - ∑ i ∈ s, x i) := by
      rw [zero_add, hg_eq, hs1.tsum_add (((summable_lp_one x).mul_left 2).sub hs2),
        tsum_eq_sum h1_out, ((summable_lp_one x).mul_left 2).tsum_sub hs2,
        tsum_mul_left, hx.2, tsum_eq_sum h2_out]
      have hsum1 : (∑ i ∈ s, if i ∈ s then 2 * |y i - x i| else 0) = 2 * ∑ i ∈ s, |y i - x i| := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; split_ifs; rfl
      have hsum2 : (∑ i ∈ s, if i ∈ s then 2 * x i else 0) = 2 * ∑ i ∈ s, x i := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; split_ifs; rfl
      rw [hsum1, hsum2]; ring

/-- On the probability simplex `lpSimplex E`, convergence in the `ℓ¹`-norm topology is equivalent
to coordinatewise convergence in `ℝ` along any filter. -/
theorem tendsto_lpSimplex_iff_forall_tendsto {E ι : Type*} {l : Filter ι}
    {f : ι → lp (fun _ : E ↦ ℝ) 1} {x : lp (fun _ : E ↦ ℝ) 1}
    (hf : ∀ a, f a ∈ lpSimplex E) (hx : x ∈ lpSimplex E) :
    Tendsto f l (𝓝 x) ↔ ∀ i : E, Tendsto (fun a ↦ f a i) l (𝓝 (x i)) := by
  constructor
  · intro h i
    exact (continuous_coord_lp_one i).continuousAt.tendsto.comp h
  · intro hcoord
    classical
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hhas : HasSum (x : E → ℝ) 1 := hx.2 ▸ (summable_lp_one x).hasSum
    have htail_ev : ∀ᶠ s : Finset E in atTop, dist (∑ i ∈ s, x i) 1 < ε / 4 :=
      Metric.tendsto_nhds.mp hhas (ε / 4) (by positivity)
    obtain ⟨s, hs⟩ := htail_ev.exists
    have htail : 2 * (1 - ∑ i ∈ s, x i) < ε / 2 := by
      rw [Real.dist_eq, abs_lt] at hs
      linarith
    have hfin_tendsto : Tendsto (fun a ↦ 2 * ∑ i ∈ s, |f a i - x i|) l (𝓝 0) := by
      have h0 : Tendsto (fun a ↦ ∑ i ∈ s, |f a i - x i|) l (𝓝 (∑ _i ∈ s, (0 : ℝ))) :=
        tendsto_finsetSum s fun i _ ↦ by
          have hi := ((hcoord i).sub_const (x i)).abs
          rwa [sub_self, abs_zero] at hi
      rw [Finset.sum_const_zero] at h0
      have h2 := h0.const_mul 2
      rwa [mul_zero] at h2
    have hfin_ev : ∀ᶠ a in l, dist (2 * ∑ i ∈ s, |f a i - x i|) 0 < ε / 2 :=
      Metric.tendsto_nhds.mp hfin_tendsto (ε / 2) (by positivity)
    refine hfin_ev.mono fun a ha ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))] at ha
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_lpSimplex (hf a) hx s).trans_lt (by linarith)

/-- Coordinate coercion restricts to a homeomorphism from `lpSimplex E` (with the subspace
topology from `ℓ¹(E)`) onto its image inside the product space `E → ℝ`. -/
noncomputable def lpSimplexCoordHomeomorph (E : Type*) :
    lpSimplex E ≃ₜ ((fun x : lp (fun _ : E ↦ ℝ) 1 ↦ (x : E → ℝ)) '' lpSimplex E) where
  toFun x := ⟨(x.1 : E → ℝ), ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (lp.ext (⟨(x.1 : E → ℝ), ⟨x.1, x.2, rfl⟩⟩ :
    (fun z : lp (fun _ : E ↦ ℝ) 1 ↦ (z : E → ℝ)) '' lpSimplex E).2.choose_spec.2)
  right_inv y := Subtype.ext y.2.choose_spec.2
  continuous_toFun :=
    Continuous.subtype_mk (lp.uniformContinuous_coe.continuous.comp continuous_subtype_val) _
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun y ↦ tendsto_subtype_rng.mpr ?_
    refine (tendsto_lpSimplex_iff_forall_tendsto
      (fun z ↦ z.2.choose_spec.1) y.2.choose_spec.1).mpr fun i ↦ ?_
    have hyi : y.2.choose i = (y : E → ℝ) i := congrFun y.2.choose_spec.2 i
    rw [hyi]
    exact (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto).congr
      fun z ↦ (congrFun z.2.choose_spec.2 i).symm

/-- Definitional formula for forward evaluation of `Dynamics.lpSimplexCoordHomeomorph`. -/
theorem lpSimplexCoordHomeomorph_def (E : Type*) (x : lpSimplex E) :
    lpSimplexCoordHomeomorph E x = ⟨(x.1 : E → ℝ), ⟨x.1, x.2, rfl⟩⟩ :=
  (rfl)

/-- Evaluation of `Dynamics.lpSimplexCoordHomeomorph` as coordinate coercion. -/
@[simp, grind =]
theorem lpSimplexCoordHomeomorph_apply {E : Type*} (x : lpSimplex E) :
    ((lpSimplexCoordHomeomorph E x : _) : E → ℝ) = ((x : lp (fun _ : E ↦ ℝ) 1) : E → ℝ) :=
  (rfl)

/-- Evaluation of the inverse of `Dynamics.lpSimplexCoordHomeomorph` on coordinates. -/
@[simp, grind =]
theorem lpSimplexCoordHomeomorph_symm_apply {E : Type*}
    (y : (fun x : lp (fun _ : E ↦ ℝ) 1 ↦ (x : E → ℝ)) '' lpSimplex E) :
    (((lpSimplexCoordHomeomorph E).symm y : lp (fun _ : E ↦ ℝ) 1) : E → ℝ) = (y : E → ℝ) :=
  y.2.choose_spec.2

private def piSimplex (E : Type*) [Fintype E] : Set (E → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private noncomputable def lpOnePiCLE (E : Type*) [Finite E] :
    lp (fun _ : E ↦ ℝ) 1 ≃L[ℝ] (E → ℝ) := by
  have : Fintype E := Fintype.ofFinite E
  refine
    { toFun := fun x ↦ (x : E → ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f, (memℓp_zero (Set.toFinite _)).of_exponent_ge zero_le⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := lp.uniformContinuous_coe.continuous
      continuous_invFun := ?_ }
  have hsum : (fun f : E → ℝ ↦ (⟨f, (memℓp_zero (Set.toFinite _)).of_exponent_ge zero_le⟩ :
      lp (fun _ : E ↦ ℝ) 1)) = fun f ↦ ∑ i : E, f i • lpStdBasis E i := by
    ext f j
    classical
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpStdBasis_apply_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const

private lemma lpOnePiCLE_apply {E : Type*} [Finite E] (x : lp (fun _ : E ↦ ℝ) 1) (i : E) :
    lpOnePiCLE E x i = x i :=
  rfl

private lemma lpOnePiCLE_symm_apply {E : Type*} [Finite E] (f : E → ℝ) (i : E) :
    (lpOnePiCLE E).symm f i = f i :=
  rfl

private lemma lpOnePiCLE_image_lpSimplex (E : Type*) [Fintype E] :
    lpOnePiCLE E '' lpSimplex E = piSimplex E := by
  ext f
  simp only [Set.mem_image, piSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_lpSimplex_iff, tsum_fintype] at hx
    exact ⟨fun i ↦ hx.1 i, hx.2⟩
  · rintro ⟨hf_nn, hf_sum⟩
    refine ⟨(lpOnePiCLE E).symm f, ?_, (lpOnePiCLE E).apply_symm_apply f⟩
    rw [mem_lpSimplex_iff, tsum_fintype]
    exact ⟨fun i ↦ hf_nn i, hf_sum⟩

private lemma isCompact_piSimplex (E : Type*) [Fintype E] :
    IsCompact (piSimplex E) := by
  have heq : piSimplex E =
      (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) ∩ {x : E → ℝ | ∑ i, x i = 1} := by
    ext x
    simp only [piSimplex, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx_nn, hx_sum⟩
      refine ⟨fun i ↦ ⟨hx_nn i, ?_⟩, hx_sum⟩
      exact (Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)).trans_eq hx_sum
    · rintro ⟨hx_icc, hx_sum⟩
      exact ⟨fun i ↦ (hx_icc i).1, hx_sum⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const)

private lemma convex_piSimplex (E : Type*) [Fintype E] :
    Convex ℝ (piSimplex E) := by
  rw [← lpOnePiCLE_image_lpSimplex E]
  exact (convex_lpSimplex E).linear_image (lpOnePiCLE E).toLinearMap

/-- When `E` is finite, the probability simplex `lpSimplex E` is compact in `ℓ¹(E)`. -/
theorem isCompact_lpSimplex (E : Type*) [Finite E] :
    IsCompact (lpSimplex E) := by
  have : Fintype E := Fintype.ofFinite E
  have himg : (lpOnePiCLE E).symm '' piSimplex E = lpSimplex E := by
    rw [← lpOnePiCLE_image_lpSimplex E, (lpOnePiCLE E).symm_image_image]
  rw [← himg]
  exact (isCompact_piSimplex E).image (lpOnePiCLE E).symm.continuous

/-- When `E` is infinite, the probability simplex `lpSimplex E` is not compact in `ℓ¹(E)`. -/
theorem not_isCompact_lpSimplex (E : Type*) [Infinite E] :
    ¬ IsCompact (lpSimplex E) := by
  intro hcomp
  let ι : ℕ ↪ E := Infinite.natEmbedding E
  let u : ℕ → lp (fun _ : E ↦ ℝ) 1 := fun n ↦ lpStdBasis E (ι n)
  obtain ⟨x, hx, φ, hφ, hconv⟩ :=
    hcomp.tendsto_subseq (x := u) fun n ↦ lpStdBasis_mem_lpSimplex (ι n)
  have hcoord :=
    (tendsto_lpSimplex_iff_forall_tendsto (fun k ↦ lpStdBasis_mem_lpSimplex (ι (φ k))) hx).mp hconv
  have hx_zero : ∀ i : E, x i = 0 := by
    intro i
    have hev : ∀ᶠ k in atTop, u (φ k) i = 0 := by
      by_cases hex : ∃ k₀, ι (φ k₀) = i
      · obtain ⟨k₀, hk₀⟩ := hex
        rw [Filter.eventually_atTop]
        refine ⟨k₀ + 1, fun k hk ↦ lpStdBasis_apply_of_ne ?_⟩
        intro h_eq
        have hkk₀ : k = k₀ := hφ.injective (ι.injective (h_eq.symm.trans hk₀.symm))
        omega
      · push Not at hex
        exact Filter.Eventually.of_forall fun k ↦ lpStdBasis_apply_of_ne (Ne.symm (hex k))
    exact tendsto_nhds_unique (hcoord i) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hsum := hx.2
  simp [hx_zero] at hsum

end TopologyAndConvexity

/-! ### 3. Support orthogonality and the `m`-fold Cauchy product -/

section SupportOrthogonalityAndCauchy

/-- Support orthogonality in `ℓ¹(E)` is symmetric. -/
@[symm]
theorem areSupportOrthogonal_symm {E : Type*} {x y : lp (fun _ : E ↦ ℝ) 1}
    (h : AreSupportOrthogonal x y) : AreSupportOrthogonal y x :=
  h.symm

/-- Support orthogonality in `ℓ¹(E)` is commutative. -/
theorem areSupportOrthogonal_comm {E : Type*} {x y : lp (fun _ : E ↦ ℝ) 1} :
    AreSupportOrthogonal x y ↔ AreSupportOrthogonal y x :=
  disjoint_comm

/-- For any two vectors `x, y` in `ℓ¹(E)`, the coordinatewise product `fun i ↦ x i * y i` is
summable. -/
theorem summable_mul_lp_one {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) :
    Summable (fun i : E ↦ x i * y i) := by
  refine ((summable_abs_lp_one x).mul_right ‖y‖).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (x i))
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) y i

/-- The absolute value of the coordinate pairing `lpDot x y` on `ℓ¹(E)` is bounded by
`‖x‖ * ‖y‖`. -/
theorem abs_lpDot_le {E : Type*} (x y : lp (fun _ : E ↦ ℝ) 1) :
    |lpDot x y| ≤ ‖x‖ * ‖y‖ := by
  have hbound : ∀ i : E, |x i * y i| ≤ |x i| * ‖y‖ := fun i ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (x i))
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) y i
  have hsum_abs : Summable (fun i : E ↦ |x i * y i|) :=
    ((summable_abs_lp_one x).mul_right ‖y‖).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound
  have hsum_norm : Summable (fun i : E ↦ ‖x i * y i‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  calc
    |lpDot x y| = ‖∑' i : E, x i * y i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : E, ‖x i * y i‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' i : E, |x i * y i| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' i : E, |x i| * ‖y‖ :=
      hsum_abs.tsum_le_tsum hbound ((summable_abs_lp_one x).mul_right ‖y‖)
    _ = ‖x‖ * ‖y‖ := by rw [tsum_mul_right, ← norm_lp_one_eq_tsum_abs]

/-- Two vectors in `ℓ¹(E)` are support-orthogonal if and only if every coordinatewise product
`x i * y i` vanishes. -/
theorem areSupportOrthogonal_iff_forall_mul_eq_zero {E : Type*} {x y : lp (fun _ : E ↦ ℝ) 1} :
    AreSupportOrthogonal x y ↔ ∀ i : E, x i * y i = 0 := by
  rw [areSupportOrthogonal_def, Set.disjoint_left]
  refine forall_congr' fun i ↦ ?_
  by_cases hxi : x i = 0 <;> simp [hxi]

/-- Two nonnegative vectors in `ℓ¹(E)` are support-orthogonal if and only if their coordinate
pairing `lpDot x y` vanishes. -/
theorem areSupportOrthogonal_iff_lpDot_eq_zero {E : Type*} {x y : lp (fun _ : E ↦ ℝ) 1}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    AreSupportOrthogonal x y ↔ lpDot x y = 0 := by
  rw [areSupportOrthogonal_iff_forall_mul_eq_zero, lpDot_def]
  constructor
  · intro h
    simp [h]
  · intro hsum i
    refine le_antisymm ?_ (mul_nonneg (hx i) (hy i))
    exact ((summable_mul_lp_one x y).le_tsum i fun j _ ↦ mul_nonneg (hx j) (hy j)).trans_eq hsum

/-- Standard basis vectors `lpStdBasis E i` and `lpStdBasis E j` are support-orthogonal if and
only if `i ≠ j`. -/
@[simp, grind =]
theorem areSupportOrthogonal_lpStdBasis_iff {E : Type*} {i j : E} :
    AreSupportOrthogonal (lpStdBasis E i) (lpStdBasis E j) ↔ i ≠ j := by
  rw [areSupportOrthogonal_iff_forall_mul_eq_zero]
  constructor
  · rintro h rfl
    have hi := h i
    rw [lpStdBasis_apply_self, mul_one] at hi
    exact one_ne_zero hi
  · intro hij k
    by_cases hki : k = i
    · subst hki
      rw [lpStdBasis_apply_of_ne hij, mul_zero]
    · rw [lpStdBasis_apply_of_ne hki, zero_mul]

/-- The `m`-fold tuple product `f ↦ ∏ r : Fin m, x (f r)` of a nonnegative summable family
`x : E → ℝ` is summable over `Fin m → E`. -/
theorem summable_pi_prod_of_nonneg {E : Type*} {x : E → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hx_sum : Summable x) (m : ℕ) :
    Summable (fun f : Fin m → E ↦ ∏ r : Fin m, x (f r)) := by
  induction m with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : E × (Fin m → E) ≃ (Fin (m + 1) → E) := Fin.consEquiv (fun _ ↦ E)
    rw [← e.summable_iff]
    have hprod : ((fun f : Fin (m + 1) → E ↦ ∏ r : Fin (m + 1), x (f r)) ∘ e) =
        fun p ↦ x p.1 * ∏ r : Fin m, x (p.2 r) := by
      ext ⟨a, g⟩
      simp [e, Fin.prod_univ_succ]
    rw [hprod]
    exact hx_sum.mul_of_nonneg ih hx_nn fun g ↦ Finset.prod_nonneg fun r _ ↦ hx_nn (g r)

/-- For any nonnegative summable family `x : E → ℝ` and `m : ℕ`, the `m`-th power of `∑' i, x i`
equals the `m`-fold product series over `Fin m → E`. -/
theorem tsum_pow_eq_tsum_pi {E : Type*} {x : E → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hx_sum : Summable x) (m : ℕ) :
    (∑' i : E, x i) ^ m = ∑' f : Fin m → E, ∏ r : Fin m, x (f r) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let e : E × (Fin m → E) ≃ (Fin (m + 1) → E) := Fin.consEquiv (fun _ ↦ E)
    have hsum_m : Summable (fun g : Fin m → E ↦ ∏ r : Fin m, x (g r)) :=
      summable_pi_prod_of_nonneg hx_nn hx_sum m
    have hsum_prod : Summable (fun p : E × (Fin m → E) ↦ x p.1 * ∏ r : Fin m, x (p.2 r)) :=
      hx_sum.mul_of_nonneg hsum_m hx_nn fun g ↦ Finset.prod_nonneg fun r _ ↦ hx_nn (g r)
    rw [pow_succ', ih, hx_sum.tsum_mul_tsum hsum_m hsum_prod, ← e.tsum_eq]
    refine tsum_congr fun ⟨a, g⟩ ↦ ?_
    simp [e, Fin.prod_univ_succ]

/-- Specialization of `Dynamics.tsum_pow_eq_tsum_pi` to nonnegative vectors `x` in `ℓ¹(E)`. -/
theorem tsum_pow_lp_one {E : Type*} {x : lp (fun _ : E ↦ ℝ) 1} (hx_nn : ∀ i, 0 ≤ x i) (m : ℕ) :
    (∑' i : E, x i) ^ m = ∑' f : Fin m → E, ∏ r : Fin m, x (f r) :=
  tsum_pow_eq_tsum_pi hx_nn (summable_lp_one x) m

end SupportOrthogonalityAndCauchy

/-! ### 4. Face-preserving Brouwer surjectivity and sharpness -/

section BrouwerSurjectivity

private lemma mem_image_piSimplex_of_forall_pos {E : Type*} [Fintype E] [Nonempty E]
    {F : (E → ℝ) → (E → ℝ)} (hcont : ContinuousOn F (piSimplex E))
    (hmaps : MapsTo F (piSimplex E) (piSimplex E))
    (hface : ∀ x ∈ piSimplex E, ∀ k : E, x k = 0 → F x k = 0)
    {y : E → ℝ} (hy : y ∈ piSimplex E) (hy_pos : ∀ k : E, 0 < y k) :
    y ∈ F '' piSimplex E := by
  by_contra hnot_mem
  have hno : ∀ x ∈ piSimplex E, F x ≠ y := fun x hx hxy ↦ hnot_mem ⟨x, hx, hxy⟩
  let m : (E → ℝ) → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ (F x i - y i) / y i
  have hm_pos : ∀ x ∈ piSimplex E, 0 < m x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hF_le : ∀ i : E, F x i ≤ y i := fun i ↦ by
      have hi := (Finset.le_sup' (fun j ↦ (F x j - y j) / y j) (Finset.mem_univ i)).trans hle
      linarith [(div_le_iff₀ (hy_pos i)).mp hi]
    have hsum_zero : (∑ i : E, (y i - F x i)) = 0 := by
      rw [Finset.sum_sub_distrib, hy.2, (hmaps hx).2, sub_self]
    have heq_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hF_le i)).mp hsum_zero
    exact hno x hx (funext fun i ↦ by linarith [heq_zero i (Finset.mem_univ i)])
  have hm_cont : ContinuousOn m (piSimplex E) :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (((continuous_apply i).comp_continuousOn hcont).sub continuousOn_const).div_const (y i)
  let g : (E → ℝ) → (E → ℝ) := fun x i ↦ y i - (m x)⁻¹ * (F x i - y i)
  have hg_cont : ContinuousOn g (piSimplex E) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_const.sub
      ((hm_cont.inv₀ fun x hx ↦ (hm_pos x hx).ne').mul
        (((continuous_apply i).comp_continuousOn hcont).sub continuousOn_const))
  have hg_maps : MapsTo g (piSimplex E) (piSimplex E) := by
    intro x hx
    have hm := hm_pos x hx
    refine ⟨fun i ↦ sub_nonneg.mpr ?_, ?_⟩
    · have hi := Finset.le_sup' (fun j ↦ (F x j - y j) / y j) (Finset.mem_univ i)
      calc
        (m x)⁻¹ * (F x i - y i) ≤ (m x)⁻¹ * (m x * y i) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy_pos i)).mp hi) (inv_nonneg.mpr hm.le)
        _ = y i := inv_mul_cancel_left₀ hm.ne' (y i)
    · simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, (hmaps hx).2, hy.2,
        sub_self, mul_zero, sub_zero]
  let gMap : C(piSimplex E, piSimplex E) := ⟨hg_maps.restrict g _ _, hg_cont.mapsToRestrict hg_maps⟩
  obtain ⟨⟨xstar, hxstar⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_piSimplex E) (convex_piSimplex E) ⟨y, hy⟩ gMap
  obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i ↦ (F xstar i - y i) / y i
  have hm_istar : F xstar istar - y istar = m xstar * y istar :=
    (div_eq_iff (hy_pos istar).ne').mp histar.symm
  have hg_eq : g xstar = xstar := congrArg Subtype.val hfix
  have hxstar_zero : xstar istar = 0 := by
    have hval := congrFun hg_eq istar
    simp only [g, hm_istar] at hval
    rw [inv_mul_cancel_left₀ (hm_pos xstar hxstar).ne', sub_self] at hval
    exact hval.symm
  have hm_neg_one : m xstar = -1 := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (F xstar i - y i) / y i) = -1
    rw [histar, hface xstar hxstar istar hxstar_zero, zero_sub, neg_div_self (hy_pos istar).ne']
  linarith [hm_pos xstar hxstar, hm_neg_one]

private lemma surjOn_piSimplex_of_card :
    ∀ (n : ℕ) (E : Type*) [Fintype E], Fintype.card E = n →
      ∀ {F : (E → ℝ) → (E → ℝ)},
        ContinuousOn F (piSimplex E) →
        MapsTo F (piSimplex E) (piSimplex E) →
        (∀ x ∈ piSimplex E, ∀ k : E, x k = 0 → F x k = 0) →
        SurjOn F (piSimplex E) (piSimplex E)
  | 0, E, _, hcard, F, _, _, _ => by
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have hempty : piSimplex E = ∅ := by ext x; simp [piSimplex]
    rw [hempty]
    exact surjOn_empty F ∅
  | n + 1, E, _, hcard, F, hcont, hmaps, hface => by
    classical
    have : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    intro y hy
    by_cases hzero : ∃ k₀ : E, y k₀ = 0
    · obtain ⟨k₀, hyk₀⟩ := hzero
      let E' := {i : E // i ≠ k₀}
      have hcard' : Fintype.card E' = n := by
        have hlt : Fintype.card E' < Fintype.card E :=
          @Fintype.card_subtype_lt E _ (· ≠ k₀) _ k₀ (not_not.mpr rfl)
        have hadd : Fintype.card E' + Fintype.card {i : E // ¬ i ≠ k₀} = Fintype.card E :=
          Fintype.card_subtype_compl (· ≠ k₀) ▸ Nat.add_sub_of_le (Nat.le_of_lt hlt)
        have huniq : Unique {i : E // ¬ i ≠ k₀} :=
          { default := ⟨k₀, not_not.mpr rfl⟩
            uniq := fun ⟨i, hi⟩ ↦ Subtype.ext (not_not.mp hi) }
        have h1 : Fintype.card {i : E // ¬ i ≠ k₀} = 1 := Fintype.card_unique
        omega
      let emb : (E' → ℝ) → (E → ℝ) := fun u i ↦ if hi : i ≠ k₀ then u ⟨i, hi⟩ else 0
      let res : (E → ℝ) → (E' → ℝ) := fun v j ↦ v j.1
      have hemb_eq : ∀ (u : E' → ℝ) {i : E} (hi : i ≠ k₀), emb u i = u ⟨i, hi⟩ := by
        intro u i hi; simp only [emb]; split_ifs; rfl
      have hemb_k₀ : ∀ u : E' → ℝ, emb u k₀ = 0 :=
        fun u ↦ by simp only [emb, ne_eq, not_true_eq_false, ↓reduceDIte]
      have hemb_cont : Continuous emb := continuous_pi fun i ↦ by
        by_cases hi : i ≠ k₀
        · rw [show (fun u : E' → ℝ ↦ emb u i) = fun u ↦ u ⟨i, hi⟩ from funext fun u ↦ hemb_eq u hi]
          exact continuous_apply (⟨i, hi⟩ : E')
        · have hik₀ : i = k₀ := not_ne_iff.mp hi
          subst hik₀
          rw [show (fun u : E' → ℝ ↦ emb u i) = fun _ ↦ 0 from funext hemb_k₀]
          exact continuous_const
      have hres_cont : Continuous res := continuous_pi fun j ↦ continuous_apply j.1
      have hemb_sum : ∀ u : E' → ℝ, (∑ i : E, emb u i) = ∑ j : E', u j := fun u ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hemb_k₀ u, zero_add]
        exact Finset.sum_bij (fun i hi ↦ (⟨i, Finset.ne_of_mem_erase hi⟩ : E'))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
          fun i hi ↦ hemb_eq u (Finset.ne_of_mem_erase hi)
      have hemb_mem : MapsTo emb (piSimplex E') (piSimplex E) := by
        rintro u ⟨hu_nn, hu_sum⟩
        refine ⟨fun i ↦ ?_, (hemb_sum u).trans hu_sum⟩
        by_cases hi : i ≠ k₀
        · rw [hemb_eq u hi]; exact hu_nn ⟨i, hi⟩
        · rw [not_ne_iff.mp hi, hemb_k₀ u]
      have hres_mem : ∀ v ∈ piSimplex E, v k₀ = 0 → res v ∈ piSimplex E' := by
        rintro v ⟨hv_nn, hv_sum⟩ hvk₀
        refine ⟨fun j ↦ hv_nn j.1, ?_⟩
        have hemb_res : emb (res v) = v := funext fun i ↦ by
          by_cases hi : i ≠ k₀
          · exact hemb_eq (res v) hi
          · rw [not_ne_iff.mp hi, hemb_k₀ (res v), hvk₀]
        rw [← hemb_sum (res v), hemb_res, hv_sum]
      let F' : (E' → ℝ) → (E' → ℝ) := res ∘ F ∘ emb
      have hF'_cont : ContinuousOn F' (piSimplex E') :=
        hres_cont.comp_continuousOn (hcont.comp hemb_cont.continuousOn hemb_mem)
      have hF'_maps : MapsTo F' (piSimplex E') (piSimplex E') := fun u hu ↦
        hres_mem (F (emb u)) (hmaps (hemb_mem hu)) (hface (emb u) (hemb_mem hu) k₀ (hemb_k₀ u))
      have hF'_face : ∀ u ∈ piSimplex E', ∀ j : E', u j = 0 → F' u j = 0 := fun u hu j huj ↦
        hface (emb u) (hemb_mem hu) j.1 ((hemb_eq u j.2).trans huj)
      obtain ⟨u, hu, hFu⟩ := surjOn_piSimplex_of_card n E' hcard' hF'_cont hF'_maps hF'_face
        (hres_mem y hy hyk₀)
      refine ⟨emb u, hemb_mem hu, funext fun i ↦ ?_⟩
      by_cases hi : i ≠ k₀
      · exact congrFun hFu ⟨i, hi⟩
      · rw [not_ne_iff.mp hi, hyk₀]
        exact hface (emb u) (hemb_mem hu) k₀ (hemb_k₀ u)
    · push Not at hzero
      exact mem_image_piSimplex_of_forall_pos hcont hmaps hface hy
        fun k ↦ lt_of_le_of_ne (hy.1 k) (Ne.symm (hzero k))

/-- Every continuous self-map of a finite-dimensional probability simplex `lpSimplex E` that
preserves coordinate faces (`x k = 0 → f x k = 0`) is surjective onto `lpSimplex E`. -/
theorem surjOn_lpSimplex_of_support_subset {E : Type*} [Finite E]
    {f : lp (fun _ : E ↦ ℝ) 1 → lp (fun _ : E ↦ ℝ) 1}
    (hcont : ContinuousOn f (lpSimplex E))
    (hmaps : Set.MapsTo f (lpSimplex E) (lpSimplex E))
    (hface : ∀ x ∈ lpSimplex E, ∀ k : E, x k = 0 → f x k = 0) :
    Set.SurjOn f (lpSimplex E) (lpSimplex E) := by
  have : Fintype E := Fintype.ofFinite E
  let e := lpOnePiCLE E
  let F : (E → ℝ) → (E → ℝ) := e ∘ f ∘ e.symm
  have hsymm_maps : MapsTo e.symm (piSimplex E) (lpSimplex E) := by
    intro u hu
    rw [← lpOnePiCLE_image_lpSimplex E] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    simpa [e] using hx
  have he_maps : MapsTo e (lpSimplex E) (piSimplex E) := fun x hx ↦ by
    rw [← lpOnePiCLE_image_lpSimplex E]
    exact Set.mem_image_of_mem e hx
  have hF_cont : ContinuousOn F (piSimplex E) :=
    e.continuous.comp_continuousOn (hcont.comp e.symm.continuous.continuousOn hsymm_maps)
  have hF_maps : MapsTo F (piSimplex E) (piSimplex E) :=
    he_maps.comp (hmaps.comp hsymm_maps)
  have hF_face : ∀ u ∈ piSimplex E, ∀ k : E, u k = 0 → F u k = 0 :=
    fun u hu k huk ↦ hface (e.symm u) (hsymm_maps hu) k huk
  have hF_surj : SurjOn F (piSimplex E) (piSimplex E) :=
    surjOn_piSimplex_of_card (Fintype.card E) E rfl hF_cont hF_maps hF_face
  intro y hy
  obtain ⟨u, hu, hFu⟩ := hF_surj (he_maps hy)
  exact ⟨e.symm u, hsymm_maps hu, e.injective hFu⟩

/-- Without the face-preservation hypothesis, a continuous self-map of `lpSimplex (Fin 2)` need not
be surjective onto `lpSimplex (Fin 2)`. -/
theorem exists_continuous_mapsTo_lpSimplex_not_surjOn :
    ∃ f : lp (fun _ : Fin 2 ↦ ℝ) 1 → lp (fun _ : Fin 2 ↦ ℝ) 1,
      Continuous f ∧
      Set.MapsTo f (lpSimplex (Fin 2)) (lpSimplex (Fin 2)) ∧
      ¬ Set.SurjOn f (lpSimplex (Fin 2)) (lpSimplex (Fin 2)) := by
  refine ⟨fun _ ↦ lpStdBasis (Fin 2) 0, continuous_const, fun _ _ ↦ lpStdBasis_mem_lpSimplex 0, ?_⟩
  intro hsurj
  obtain ⟨x, _, hx⟩ := hsurj (lpStdBasis_mem_lpSimplex 1)
  exact Fin.zero_ne_one (lpStdBasis_injective (Fin 2) hx)

end BrouwerSurjectivity

end Dynamics
