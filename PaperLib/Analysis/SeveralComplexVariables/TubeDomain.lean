module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tube and Generalized Tube Domains in Euclidean Complex Space

Euclidean geometry and complex analysis of tube domains $T(D) = D + i \mathbb{R}^n$ and generalized
tube domains $T(D_1, D_2) = D_1 + i D_2$ in `EuclideanSpace ℂ (Fin n)` associated with subsets of
`EuclideanSpace ℝ (Fin n)`:

* **Real-imaginary Euclidean splitting**: the continuous $\mathbb{R}$-linear projections
  `Complex.euclideanRe` and `Complex.euclideanIm`, the canonical $\mathbb{R}$-linear isometric
  embedding `Complex.euclideanOfReal`, the continuous $\mathbb{R}$-linear equivalence
  `Complex.euclideanReImEquiv`, and the Pythagorean norm-squared identity
  `‖z‖ ^ 2 = ‖euclideanRe z‖ ^ 2 + ‖euclideanIm z‖ ^ 2`.
* **Tube and generalized tube domains**: `Complex.generalizedTubeDomain`, `Complex.tubeDomain`,
  preimage and Minkowski-sum characterizations, topological and geometric permanence (openness,
  nonemptiness, preconnectedness, connectedness, convexity, boundedness, monotonicity,
  intersections), and exact commutation with $\mathbb{R}$-convex hulls.
* **Quadratic identity, domains of holomorphy, and pseudoconvexity**: the holomorphic sum-of-squares
  polynomial `Complex.euclideanSumSq` with its real and imaginary parts, domain-of-holomorphy
  permanence for open $\mathbb{R}$-convex bases, and pseudoconvexity of generalized tubes over
  Euclidean open balls via the explicit rational exhaustion
  $(R_1^2 - \|\mathrm{Re}(z)\|^2)^{-1} + (R_2^2 - \|\mathrm{Im}(z)\|^2)^{-1}$.
* **Euclidean spherical shells**: `Complex.euclideanShell` in `EuclideanSpace ℝ (Fin n)` with
  openness, boundedness, nonemptiness, path-connectedness and connectedness for $n \ge 2$, exact
  convex hull `Metric.ball 0 R`, and non-convexity.

## Main declarations

* `Complex.euclideanRe`, `Complex.euclideanIm`, `Complex.euclideanOfReal`,
  `Complex.euclideanReImEquiv`, `Complex.norm_sq_eq_norm_euclideanRe_sq_add_norm_euclideanIm_sq`.
* `Complex.generalizedTubeDomain`, `Complex.tubeDomain`,
  `Complex.image_euclideanOfReal_add_I_smul`, `Complex.convexHull_generalizedTubeDomain`,
  `Complex.convexHull_tubeDomain`.
* `Complex.euclideanSumSq`, `Complex.differentiable_euclideanSumSq`,
  `Complex.contDiff_euclideanSumSq`, `Complex.re_euclideanSumSq`, `Complex.im_euclideanSumSq`.
* `Complex.isDomainOfHolomorphy_generalizedTubeDomain`,
  `Complex.isDomainOfHolomorphy_tubeDomain`, `Complex.isPseudoconvex_generalizedTubeDomain_ball`.
* `Complex.euclideanShell`, `Complex.isPathConnected_euclideanShell`,
  `Complex.isConnected_euclideanShell`, `Complex.convexHull_euclideanShell`,
  `Complex.not_convex_euclideanShell`.
-/

open Bornology Metric Set
open scoped ContDiff Pointwise Topology

namespace Complex

/-! ### Real-Imaginary Euclidean Splitting -/

section EuclideanSplitting

variable {n : ℕ}

/-- The continuous `ℝ`-linear coordinatewise real-part projection
`EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)` sending `z` to
`WithLp.toLp 2 fun j ↦ (z.ofLp j).re`. -/
@[expose]
public noncomputable def euclideanRe :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
  map_add' z w := by ext j; simp
  map_smul' c z := by ext j; simp
  cont := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ Complex.continuous_re.comp ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 _))

/-- Explicit defining formula for `Complex.euclideanRe`. -/
public theorem euclideanRe_def (z : EuclideanSpace ℂ (Fin n)) :
    euclideanRe z = WithLp.toLp 2 fun j ↦ (z.ofLp j).re := rfl

/-- Coordinate evaluation of `Complex.euclideanRe`. -/
@[simp, grind =]
public theorem euclideanRe_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (euclideanRe z).ofLp j = (z.ofLp j).re := rfl

/-- The continuous `ℝ`-linear coordinatewise imaginary-part projection
`EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)` sending `z` to
`WithLp.toLp 2 fun j ↦ (z.ofLp j).im`. -/
@[expose]
public noncomputable def euclideanIm :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
  map_add' z w := by ext j; simp
  map_smul' c z := by ext j; simp
  cont := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ Complex.continuous_im.comp ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 _))

/-- Explicit defining formula for `Complex.euclideanIm`. -/
public theorem euclideanIm_def (z : EuclideanSpace ℂ (Fin n)) :
    euclideanIm z = WithLp.toLp 2 fun j ↦ (z.ofLp j).im := rfl

/-- Coordinate evaluation of `Complex.euclideanIm`. -/
@[simp, grind =]
public theorem euclideanIm_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (euclideanIm z).ofLp j = (z.ofLp j).im := rfl

/-- The canonical `ℝ`-linear isometric embedding
`EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)` sending `x` to
`WithLp.toLp 2 fun j ↦ ((x.ofLp j : ℝ) : ℂ)`. -/
@[expose]
public noncomputable def euclideanOfReal :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun j ↦ ((x.ofLp j : ℝ) : ℂ)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp

/-- Explicit defining formula for `Complex.euclideanOfReal`. -/
theorem euclideanOfReal_def (x : EuclideanSpace ℝ (Fin n)) :
    euclideanOfReal x = WithLp.toLp 2 fun j ↦ ((x.ofLp j : ℝ) : ℂ) := rfl

/-- Coordinate evaluation of `Complex.euclideanOfReal`. -/
@[simp, grind =]
theorem euclideanOfReal_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (euclideanOfReal x).ofLp j = (x.ofLp j : ℂ) := rfl

/-- The real part of `euclideanOfReal x` is `x`. -/
@[simp, grind =]
theorem euclideanRe_euclideanOfReal (x : EuclideanSpace ℝ (Fin n)) :
    euclideanRe (euclideanOfReal x) = x := by
  ext j; simp

/-- The imaginary part of `euclideanOfReal x` is `0`. -/
@[simp, grind =]
theorem euclideanIm_euclideanOfReal (x : EuclideanSpace ℝ (Fin n)) :
    euclideanIm (euclideanOfReal x) = 0 := by
  ext j; simp

/-- Multiplying `z` by `Complex.I` sends `euclideanRe` to `-euclideanIm z`. -/
@[simp, grind =]
theorem euclideanRe_I_smul (z : EuclideanSpace ℂ (Fin n)) :
    euclideanRe (Complex.I • z) = -euclideanIm z := by
  ext j; simp

/-- Multiplying `z` by `Complex.I` sends `euclideanIm` to `euclideanRe z`. -/
@[simp, grind =]
theorem euclideanIm_I_smul (z : EuclideanSpace ℂ (Fin n)) :
    euclideanIm (Complex.I • z) = euclideanRe z := by
  ext j; simp

/-- Canonical real-imaginary decomposition
`euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal (euclideanIm z) = z` in
`EuclideanSpace ℂ (Fin n)`. -/
@[simp, grind =]
theorem euclideanOfReal_re_add_I_smul_im (z : EuclideanSpace ℂ (Fin n)) :
    euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal (euclideanIm z) = z := by
  ext j
  simp [mul_comm Complex.I, Complex.re_add_im]

/-- The continuous `ℝ`-linear equivalence
`EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` sending `z`
to `(euclideanRe z, euclideanIm z)` with inverse
`p ↦ euclideanOfReal p.1 + Complex.I • euclideanOfReal p.2`. -/
noncomputable def euclideanReImEquiv :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) where
  toFun z := (euclideanRe z, euclideanIm z)
  map_add' z w := by simp
  map_smul' c z := by simp
  invFun p := euclideanOfReal p.1 + Complex.I • euclideanOfReal p.2
  left_inv z := euclideanOfReal_re_add_I_smul_im z
  right_inv p := by ext <;> simp
  continuous_toFun := euclideanRe.continuous.prodMk euclideanIm.continuous
  continuous_invFun := (euclideanOfReal.continuous.comp continuous_fst).add
    ((continuous_const (y := Complex.I)).smul (euclideanOfReal.continuous.comp continuous_snd))

/-- Explicit defining formula for `Complex.euclideanReImEquiv`. -/
theorem euclideanReImEquiv_def (z : EuclideanSpace ℂ (Fin n)) :
    euclideanReImEquiv z = (euclideanRe z, euclideanIm z) := rfl

/-- Evaluation of `Complex.euclideanReImEquiv`. -/
@[simp, grind =]
theorem euclideanReImEquiv_apply (z : EuclideanSpace ℂ (Fin n)) :
    euclideanReImEquiv z = (euclideanRe z, euclideanIm z) := rfl

/-- Explicit defining formula for `Complex.euclideanReImEquiv.symm`. -/
theorem euclideanReImEquiv_symm_def
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclideanReImEquiv.symm p = euclideanOfReal p.1 + Complex.I • euclideanOfReal p.2 := rfl

/-- Evaluation of `Complex.euclideanReImEquiv.symm`. -/
@[simp, grind =]
theorem euclideanReImEquiv_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    euclideanReImEquiv.symm p = euclideanOfReal p.1 + Complex.I • euclideanOfReal p.2 := rfl

/-- **Pythagorean norm-squared identity** on `EuclideanSpace ℂ (Fin n)`:
`‖z‖ ^ 2 = ‖euclideanRe z‖ ^ 2 + ‖euclideanIm z‖ ^ 2`. -/
theorem norm_sq_eq_norm_euclideanRe_sq_add_norm_euclideanIm_sq (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖euclideanRe z‖ ^ 2 + ‖euclideanIm z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq]

/-- `Complex.euclideanRe` is norm-nonincreasing (`‖euclideanRe z‖ ≤ ‖z‖`). -/
theorem norm_euclideanRe_le (z : EuclideanSpace ℂ (Fin n)) : ‖euclideanRe z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_norm_euclideanRe_sq_add_norm_euclideanIm_sq z
  nlinarith [sq_nonneg ‖euclideanIm z‖, norm_nonneg (euclideanRe z), norm_nonneg z]

/-- `Complex.euclideanIm` is norm-nonincreasing (`‖euclideanIm z‖ ≤ ‖z‖`). -/
theorem norm_euclideanIm_le (z : EuclideanSpace ℂ (Fin n)) : ‖euclideanIm z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_norm_euclideanRe_sq_add_norm_euclideanIm_sq z
  nlinarith [sq_nonneg ‖euclideanRe z‖, norm_nonneg (euclideanIm z), norm_nonneg z]

end EuclideanSplitting

/-! ### Tube Domains and Generalized Tube Domains -/

section TubeDefs

variable {n : ℕ}

/-- The **generalized tube domain** (or truncated tube set) `T(D₁, D₂)` in
`EuclideanSpace ℂ (Fin n)` with real base `D₁` and imaginary base `D₂`:
`{z | euclideanRe z ∈ D₁ ∧ euclideanIm z ∈ D₂}`. -/
def generalizedTubeDomain (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | euclideanRe z ∈ D₁ ∧ euclideanIm z ∈ D₂}

/-- Explicit defining formula for `Complex.generalizedTubeDomain`. -/
theorem generalizedTubeDomain_def (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    generalizedTubeDomain D₁ D₂ = {z | euclideanRe z ∈ D₁ ∧ euclideanIm z ∈ D₂} := rfl

/-- Membership characterization for `Complex.generalizedTubeDomain`. -/
@[simp, grind =]
theorem mem_generalizedTubeDomain_iff {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ generalizedTubeDomain D₁ D₂ ↔ euclideanRe z ∈ D₁ ∧ euclideanIm z ∈ D₂ := Iff.rfl

/-- `Complex.generalizedTubeDomain D₁ D₂` is the preimage of `D₁ ×ˢ D₂` under
`Complex.euclideanReImEquiv`. -/
theorem generalizedTubeDomain_eq_preimage (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    generalizedTubeDomain D₁ D₂ = euclideanReImEquiv ⁻¹' (D₁ ×ˢ D₂) := rfl

/-- `Complex.euclideanReImEquiv.symm` maps `D₁ ×ˢ D₂` onto
`Complex.generalizedTubeDomain D₁ D₂`. -/
theorem image_euclideanReImEquiv_symm_prod (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanReImEquiv.symm '' (D₁ ×ˢ D₂) = generalizedTubeDomain D₁ D₂ := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp [hx, hy]
  · intro ⟨hx, hy⟩
    exact ⟨(euclideanRe z, euclideanIm z), ⟨hx, hy⟩, euclideanReImEquiv.symm_apply_apply z⟩

/-- **Minkowski-sum decomposition** of `Complex.generalizedTubeDomain`:
`(euclideanOfReal '' D₁) + (Complex.I • (euclideanOfReal '' D₂)) = generalizedTubeDomain D₁ D₂`. -/
theorem image_euclideanOfReal_add_I_smul (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    (euclideanOfReal '' D₁) + (Complex.I • (euclideanOfReal '' D₂)) =
      generalizedTubeDomain D₁ D₂ := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    simp [hx, hy]
  · intro ⟨hx, hy⟩
    refine ⟨euclideanOfReal (euclideanRe z), ⟨euclideanRe z, hx, rfl⟩,
      Complex.I • euclideanOfReal (euclideanIm z),
      ⟨euclideanOfReal (euclideanIm z), ⟨euclideanIm z, hy, rfl⟩, rfl⟩,
      euclideanOfReal_re_add_I_smul_im z⟩

/-- A generalized tube domain with empty real base is empty. -/
@[simp, grind =]
theorem generalizedTubeDomain_empty_left (D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    generalizedTubeDomain ∅ D₂ = ∅ := by
  ext z; simp

/-- A generalized tube domain with empty imaginary base is empty. -/
@[simp, grind =]
theorem generalizedTubeDomain_empty_right (D₁ : Set (EuclideanSpace ℝ (Fin n))) :
    generalizedTubeDomain D₁ ∅ = ∅ := by
  ext z; simp

/-- The generalized tube domain over `Set.univ` and `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem generalizedTubeDomain_univ :
    generalizedTubeDomain (univ : Set (EuclideanSpace ℝ (Fin n))) univ = univ := by
  ext z; simp

/-- The **tube domain** `T(D) = T(D, ℝⁿ)` over `D ⊆ EuclideanSpace ℝ (Fin n)`:
`{z | euclideanRe z ∈ D}`. -/
def tubeDomain (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℂ (Fin n)) :=
  generalizedTubeDomain D univ

/-- Explicit defining formula for `Complex.tubeDomain`. -/
theorem tubeDomain_def (D : Set (EuclideanSpace ℝ (Fin n))) :
    tubeDomain D = generalizedTubeDomain D univ := rfl

/-- Membership characterization for `Complex.tubeDomain`. -/
@[simp, grind =]
theorem mem_tubeDomain_iff {D : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ tubeDomain D ↔ euclideanRe z ∈ D := by
  simp [tubeDomain_def]

/-- `Complex.tubeDomain D` is the preimage of `D` under `Complex.euclideanRe`. -/
theorem tubeDomain_eq_preimage (D : Set (EuclideanSpace ℝ (Fin n))) :
    tubeDomain D = euclideanRe ⁻¹' D := by
  ext z; simp

/-- The tube domain over the empty set is empty. -/
@[simp, grind =]
theorem tubeDomain_empty : tubeDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  ext z; simp

/-- The tube domain over `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem tubeDomain_univ : tubeDomain (univ : Set (EuclideanSpace ℝ (Fin n))) = univ := by
  ext z; simp

end TubeDefs

/-! ### Holomorphic Sum-of-Squares Polynomial and Quadratic Identities -/

section SumSq

variable {n : ℕ}

/-- The holomorphic quadratic sum-of-squares polynomial `Qₙ(z) = ∑ j : Fin n, (z.ofLp j) ^ 2` on
`EuclideanSpace ℂ (Fin n)`. -/
def euclideanSumSq (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ j : Fin n, (z.ofLp j) ^ 2

/-- Explicit defining formula for `Complex.euclideanSumSq`. -/
theorem euclideanSumSq_def (z : EuclideanSpace ℂ (Fin n)) :
    euclideanSumSq z = ∑ j : Fin n, (z.ofLp j) ^ 2 := rfl

/-- `Complex.euclideanSumSq` vanishes at the origin. -/
@[simp, grind =]
theorem euclideanSumSq_zero : euclideanSumSq (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [euclideanSumSq_def]

/-- `Complex.euclideanSumSq` is even (`euclideanSumSq (-z) = euclideanSumSq z`). -/
@[simp, grind =]
theorem euclideanSumSq_neg (z : EuclideanSpace ℂ (Fin n)) :
    euclideanSumSq (-z) = euclideanSumSq z := by
  simp [euclideanSumSq_def]

/-- `Complex.euclideanSumSq` is complex-homogeneous of degree `2`. -/
theorem euclideanSumSq_smul (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanSumSq (c • z) = c ^ 2 * euclideanSumSq z := by
  simp [euclideanSumSq_def, mul_pow, Finset.mul_sum]

/-- On `Complex.euclideanOfReal x`, `Complex.euclideanSumSq` equals `(‖x‖ ^ 2 : ℝ)`. -/
@[simp, grind =]
theorem euclideanSumSq_euclideanOfReal (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSumSq (euclideanOfReal x) = (‖x‖ ^ 2 : ℝ) := by
  rw [euclideanSumSq_def, EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclideanOfReal_apply, Real.norm_eq_abs]
  norm_cast
  exact (sq_abs _).symm

/-- `Complex.euclideanSumSq` is complex `C^∞` on `EuclideanSpace ℂ (Fin n)`. -/
theorem contDiff_euclideanSumSq : ContDiff ℂ ∞ (euclideanSumSq (n := n)) := by
  refine ContDiff.sum fun j _ ↦ ?_
  exact (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin n ↦ ℂ) j).contDiff.pow 2

/-- `Complex.euclideanSumSq` is entire (`Differentiable ℂ`) on `EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_euclideanSumSq : Differentiable ℂ (euclideanSumSq (n := n)) :=
  contDiff_euclideanSumSq.differentiable (by simp)

/-- **Real-part quadratic identity** for `Complex.euclideanSumSq`:
`(euclideanSumSq z).re = ‖euclideanRe z‖ ^ 2 - ‖euclideanIm z‖ ^ 2`. -/
theorem re_euclideanSumSq (z : EuclideanSpace ℂ (Fin n)) :
    (euclideanSumSq z).re = ‖euclideanRe z‖ ^ 2 - ‖euclideanIm z‖ ^ 2 := by
  rw [euclideanSumSq_def, Complex.re_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq, Complex.mul_re, Real.norm_eq_abs]

/-- **Imaginary-part quadratic identity** for `Complex.euclideanSumSq`:
`(euclideanSumSq z).im = 2 * inner ℝ (euclideanRe z) (euclideanIm z)`. -/
theorem im_euclideanSumSq (z : EuclideanSpace ℂ (Fin n)) :
    (euclideanSumSq z).im = 2 * @inner ℝ _ _ (euclideanRe z) (euclideanIm z) := by
  rw [euclideanSumSq_def, Complex.im_sum, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sq, Complex.mul_im, RCLike.inner_apply, conj_trivial, euclideanRe_apply,
    euclideanIm_apply]
  ring

end SumSq

/-! ### Topological Permanence, Convex Hulls, Domains of Holomorphy, and Pseudoconvexity -/

section TubeProperties

variable {n : ℕ}

/-- Monotonicity of `Complex.generalizedTubeDomain` in both base sets. -/
@[gcongr]
theorem generalizedTubeDomain_mono {D₁ D₁' D₂ D₂' : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : D₁ ⊆ D₁') (h₂ : D₂ ⊆ D₂') :
    generalizedTubeDomain D₁ D₂ ⊆ generalizedTubeDomain D₁' D₂' :=
  fun _ hz ↦ ⟨h₁ hz.1, h₂ hz.2⟩

/-- Monotonicity of `Complex.tubeDomain` in the base set. -/
@[gcongr]
theorem tubeDomain_mono {D D' : Set (EuclideanSpace ℝ (Fin n))} (h : D ⊆ D') :
    tubeDomain D ⊆ tubeDomain D' :=
  generalizedTubeDomain_mono h Subset.rfl

/-- `Complex.generalizedTubeDomain` commutes with binary intersections in both bases. -/
theorem generalizedTubeDomain_inter (D₁ D₁' D₂ D₂' : Set (EuclideanSpace ℝ (Fin n))) :
    generalizedTubeDomain (D₁ ∩ D₁') (D₂ ∩ D₂') =
      generalizedTubeDomain D₁ D₂ ∩ generalizedTubeDomain D₁' D₂' := by
  ext z; simp; tauto

/-- `Complex.tubeDomain` commutes with binary intersections. -/
theorem tubeDomain_inter (D D' : Set (EuclideanSpace ℝ (Fin n))) :
    tubeDomain (D ∩ D') = tubeDomain D ∩ tubeDomain D' := by
  ext z; simp

/-- If `D₁` and `D₂` are open in `EuclideanSpace ℝ (Fin n)`, then
`Complex.generalizedTubeDomain D₁ D₂` is open in `EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsOpen D₁) (h₂ : IsOpen D₂) : IsOpen (generalizedTubeDomain D₁ D₂) :=
  generalizedTubeDomain_eq_preimage D₁ D₂ ▸ (h₁.prod h₂).preimage euclideanReImEquiv.continuous

/-- If `D` is open in `EuclideanSpace ℝ (Fin n)`, then `Complex.tubeDomain D` is open in
`EuclideanSpace ℂ (Fin n)`. -/
theorem isOpen_tubeDomain {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) :
    IsOpen (tubeDomain D) :=
  isOpen_generalizedTubeDomain hD isOpen_univ

/-- `Complex.generalizedTubeDomain D₁ D₂` is nonempty if and only if both `D₁` and `D₂` are
nonempty. -/
@[simp, grind =]
theorem nonempty_generalizedTubeDomain_iff {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))} :
    (generalizedTubeDomain D₁ D₂).Nonempty ↔ D₁.Nonempty ∧ D₂.Nonempty := by
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    exact ⟨⟨euclideanRe z, hz₁⟩, ⟨euclideanIm z, hz₂⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨euclideanReImEquiv.symm (x, y), by simp [hx, hy]⟩

/-- `Complex.tubeDomain D` is nonempty if and only if `D` is nonempty. -/
@[simp, grind =]
theorem nonempty_tubeDomain_iff {D : Set (EuclideanSpace ℝ (Fin n))} :
    (tubeDomain D).Nonempty ↔ D.Nonempty := by
  simp [tubeDomain_def]

/-- If `D₁` and `D₂` are preconnected, then `Complex.generalizedTubeDomain D₁ D₂` is
preconnected. -/
theorem isPreconnected_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsPreconnected D₁) (h₂ : IsPreconnected D₂) :
    IsPreconnected (generalizedTubeDomain D₁ D₂) := by
  rw [← image_euclideanReImEquiv_symm_prod]
  exact (h₁.prod h₂).image _ euclideanReImEquiv.symm.continuous.continuousOn

/-- If `D` is preconnected, then `Complex.tubeDomain D` is preconnected. -/
theorem isPreconnected_tubeDomain {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsPreconnected D) :
    IsPreconnected (tubeDomain D) :=
  isPreconnected_generalizedTubeDomain hD isPreconnected_univ

/-- If `D₁` and `D₂` are connected, then `Complex.generalizedTubeDomain D₁ D₂` is connected. -/
theorem isConnected_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsConnected D₁) (h₂ : IsConnected D₂) :
    IsConnected (generalizedTubeDomain D₁ D₂) :=
  ⟨nonempty_generalizedTubeDomain_iff.mpr ⟨h₁.nonempty, h₂.nonempty⟩,
    isPreconnected_generalizedTubeDomain h₁.isPreconnected h₂.isPreconnected⟩

/-- If `D` is connected, then `Complex.tubeDomain D` is connected. -/
theorem isConnected_tubeDomain {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsConnected D) :
    IsConnected (tubeDomain D) :=
  isConnected_generalizedTubeDomain hD isConnected_univ

/-- If `D₁` and `D₂` are `ℝ`-convex, then `Complex.generalizedTubeDomain D₁ D₂` is `ℝ`-convex. -/
theorem convex_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : Convex ℝ D₁) (h₂ : Convex ℝ D₂) : Convex ℝ (generalizedTubeDomain D₁ D₂) :=
  generalizedTubeDomain_eq_preimage D₁ D₂ ▸
    (h₁.prod h₂).linear_preimage euclideanReImEquiv.toLinearMap

/-- If `D` is `ℝ`-convex, then `Complex.tubeDomain D` is `ℝ`-convex. -/
theorem convex_tubeDomain {D : Set (EuclideanSpace ℝ (Fin n))} (hD : Convex ℝ D) :
    Convex ℝ (tubeDomain D) :=
  convex_generalizedTubeDomain hD convex_univ

/-- If `D₁` and `D₂` are bounded in `EuclideanSpace ℝ (Fin n)`, then
`Complex.generalizedTubeDomain D₁ D₂` is bounded in `EuclideanSpace ℂ (Fin n)`. -/
theorem isBounded_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsBounded D₁) (h₂ : IsBounded D₂) : IsBounded (generalizedTubeDomain D₁ D₂) := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp h₁
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp h₂
  refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (max C₁ 0 ^ 2 + max C₂ 0 ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sq_eq_norm_euclideanRe_sq_add_norm_euclideanIm_sq]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((hC₁ _ hz.1).trans (le_max_left _ _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((hC₂ _ hz.2).trans (le_max_left _ _)) 2)

/-- **Convex-hull commutation for generalized tube domains**:
`convexHull ℝ (generalizedTubeDomain D₁ D₂)` equals
`generalizedTubeDomain (convexHull ℝ D₁) (convexHull ℝ D₂)`. -/
theorem convexHull_generalizedTubeDomain (D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))) :
    convexHull ℝ (generalizedTubeDomain D₁ D₂) =
      generalizedTubeDomain (convexHull ℝ D₁) (convexHull ℝ D₂) := by
  apply Subset.antisymm
  · exact convexHull_min
      (generalizedTubeDomain_mono (subset_convexHull ℝ D₁) (subset_convexHull ℝ D₂))
      (convex_generalizedTubeDomain (convex_convexHull ℝ D₁) (convex_convexHull ℝ D₂))
  · set C := convexHull ℝ (generalizedTubeDomain D₁ D₂)
    have hC : Convex ℝ C := convex_convexHull ℝ _
    have hstep₁ (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ D₂) :
        convexHull ℝ D₁ ⊆
          {x : EuclideanSpace ℝ (Fin n) |
            euclideanOfReal x + Complex.I • euclideanOfReal y ∈ C} := by
      refine convexHull_min (fun x hx ↦ subset_convexHull ℝ _ (by simp [hx, hy])) ?_
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      have hlin : euclideanOfReal (a • x₁ + b • x₂) + Complex.I • euclideanOfReal y =
          a • (euclideanOfReal x₁ + Complex.I • euclideanOfReal y) +
            b • (euclideanOfReal x₂ + Complex.I • euclideanOfReal y) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        nth_rw 1 [← one_smul ℝ (Complex.I • euclideanOfReal y), ← hab, add_smul]
        abel
      change euclideanOfReal (a • x₁ + b • x₂) + Complex.I • euclideanOfReal y ∈ C
      rw [hlin]
      exact hC hx₁ hx₂ ha hb hab
    intro z ⟨hz₁, hz₂⟩
    have hstep₂ :
        convexHull ℝ D₂ ⊆
          {y : EuclideanSpace ℝ (Fin n) |
            euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal y ∈ C} := by
      refine convexHull_min (fun y hy ↦ hstep₁ y hy hz₁) ?_
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      have hlin :
          euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal (a • y₁ + b • y₂) =
            a • (euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal y₁) +
              b • (euclideanOfReal (euclideanRe z) + Complex.I • euclideanOfReal y₂) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_comm Complex.I a,
          smul_comm Complex.I b, smul_add, smul_add]
        nth_rw 1 [← one_smul ℝ (euclideanOfReal (euclideanRe z)), ← hab, add_smul]
        abel
      change euclideanOfReal (euclideanRe z) +
        Complex.I • euclideanOfReal (a • y₁ + b • y₂) ∈ C
      rw [hlin]
      exact hC hy₁ hy₂ ha hb hab
    simpa only [mem_ofPred_eq, euclideanOfReal_re_add_I_smul_im] using hstep₂ hz₂

/-- **Convex-hull commutation for tube domains**:
`convexHull ℝ (tubeDomain D) = tubeDomain (convexHull ℝ D)`. -/
theorem convexHull_tubeDomain (D : Set (EuclideanSpace ℝ (Fin n))) :
    convexHull ℝ (tubeDomain D) = tubeDomain (convexHull ℝ D) := by
  rw [tubeDomain_def, tubeDomain_def, convexHull_generalizedTubeDomain, convexHull_univ]

/-- Every generalized tube domain over open `ℝ`-convex bases `D₁, D₂ ⊆ EuclideanSpace ℝ (Fin n)` is
a domain of holomorphy in `EuclideanSpace ℂ (Fin n)`. -/
theorem isDomainOfHolomorphy_generalizedTubeDomain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hopen₁ : IsOpen D₁) (hopen₂ : IsOpen D₂) (hconv₁ : Convex ℝ D₁) (hconv₂ : Convex ℝ D₂) :
    IsDomainOfHolomorphy (generalizedTubeDomain D₁ D₂) :=
  isDomainOfHolomorphy_of_isOpen_of_convex (isOpen_generalizedTubeDomain hopen₁ hopen₂)
    (convex_generalizedTubeDomain hconv₁ hconv₂)

/-- Every tube domain over an open `ℝ`-convex base `D ⊆ EuclideanSpace ℝ (Fin n)` is a domain of
holomorphy in `EuclideanSpace ℂ (Fin n)`. -/
theorem isDomainOfHolomorphy_tubeDomain {D : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen D) (hconv : Convex ℝ D) : IsDomainOfHolomorphy (tubeDomain D) :=
  isDomainOfHolomorphy_generalizedTubeDomain hopen isOpen_univ hconv convex_univ

private lemma isPlurisubharmonicOn_coe_of_convexOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} {φ : V → ℝ} (hcont : ContinuousOn φ U)
    (hconv : ConvexOn ℝ U φ) : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hcont).2 fun z hz v hD ↦ ?_
  let g : ℂ → ℝ := fun ζ ↦ φ (z + ζ • v)
  have hg_cont : ContinuousOn g (sphere 0 |(1 : ℝ)|) :=
    hcont.comp (by fun_prop) fun ζ hζ ↦
      hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  have hg_int : CircleIntegrable g 0 1 := hg_cont.circleIntegrable'
  have hgn_cont : ContinuousOn (fun ζ ↦ g (-ζ)) (sphere 0 |(1 : ℝ)|) :=
    hcont.comp (by fun_prop) fun ζ hζ ↦
      hD ⟨-ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
  have hgn_int : CircleIntegrable (fun ζ ↦ g (-ζ)) 0 1 := hgn_cont.circleIntegrable'
  have havg_neg : Real.circleAverage (fun ζ ↦ g (-ζ)) 0 1 = Real.circleAverage g 0 1 := by
    have h1 := Real.circleAverage_eq_circleAverage_zero_one (f := g) (c := 0) (R := -1)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, add_zero] at h1
    rw [← h1, Real.circleAverage_neg_radius]
  have hmid : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, 2 * φ z ≤ g ζ + g (-ζ) := by
    intro ζ hζ
    have hζ1 : ζ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (by simpa using hζ)
    have hζ2 : -ζ ∈ closedBall (0 : ℂ) 1 := by simpa using hζ1
    have hcenter : (2 : ℝ)⁻¹ • (z + ζ • v) + (2 : ℝ)⁻¹ • (z + (-ζ) • v) = z := by
      rw [neg_smul]; module
    have hle := @hconv.2 _ (hD ⟨ζ, hζ1, rfl⟩) _ (hD ⟨-ζ, hζ2, rfl⟩) (2 : ℝ)⁻¹ (2 : ℝ)⁻¹
      (by norm_num) (by norm_num) (by norm_num)
    rw [hcenter] at hle
    simp only [smul_eq_mul] at hle
    dsimp only [g]
    linarith
  have havg := Real.circleAverage_mono continuousOn_const.circleIntegrable'
    (hg_int.add hgn_int) hmid
  rw [Real.circleAverage_const, Real.circleAverage_add hg_int hgn_int, havg_neg] at havg
  dsimp only [g] at havg
  linarith

private lemma convexOn_inv_sq_sub_norm_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : EuclideanSpace ℂ (Fin n) →L[ℝ] W) {R : ℝ} (hR : 0 < R) :
    ConvexOn ℝ {z : EuclideanSpace ℂ (Fin n) | ‖L z‖ < R}
      (fun z ↦ (R ^ 2 - ‖L z‖ ^ 2)⁻¹) := by
  have hset : Convex ℝ {z : EuclideanSpace ℂ (Fin n) | ‖L z‖ < R} := by
    have hpre : {z : EuclideanSpace ℂ (Fin n) | ‖L z‖ < R} = L ⁻¹' ball (0 : W) R := by
      ext z; simp
    rw [hpre]
    exact (convex_ball (0 : W) R).linear_preimage L.toLinearMap
  refine ⟨hset, fun z hz w hw a b ha hb hab ↦ ?_⟩
  change (R ^ 2 - ‖L (a • z + b • w)‖ ^ 2)⁻¹ ≤
    a * (R ^ 2 - ‖L z‖ ^ 2)⁻¹ + b * (R ^ 2 - ‖L w‖ ^ 2)⁻¹
  have hzr : ‖L z‖ < R := hz
  have hwr : ‖L w‖ < R := hw
  have hnorm_le : ‖L (a • z + b • w)‖ ≤ a * ‖L z‖ + b * ‖L w‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_le : ‖L (a • z + b • w)‖ ^ 2 ≤ a * ‖L z‖ ^ 2 + b * ‖L w‖ ^ 2 := by
    have h1 : ‖L (a • z + b • w)‖ ^ 2 ≤ (a * ‖L z‖ + b * ‖L w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2 : (a * ‖L z‖ + b * ‖L w‖) ^ 2 ≤
        (a + b) * (a * ‖L z‖ ^ 2 + b * ‖L w‖ ^ 2) := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖L z‖ - ‖L w‖)]
    simpa [hab] using h1.trans h2
  set u := R ^ 2 - ‖L z‖ ^ 2
  set v := R ^ 2 - ‖L w‖ ^ 2
  have hu : 0 < u := by dsimp [u]; nlinarith [norm_nonneg (L z)]
  have hv : 0 < v := by dsimp [v]; nlinarith [norm_nonneg (L w)]
  have huv : 0 < a * u + b * v := by
    have hcomb : a * u + b * v = R ^ 2 - (a * ‖L z‖ ^ 2 + b * ‖L w‖ ^ 2) := by
      dsimp [u, v]; nlinarith
    have hlt : a * ‖L z‖ ^ 2 + b * ‖L w‖ ^ 2 < R ^ 2 := by
      have : a * ‖L z‖ ^ 2 + b * ‖L w‖ ^ 2 < (a + b) * R ^ 2 := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢
          subst hab; simp; nlinarith [norm_nonneg (L w)]
        · have hz2 : ‖L z‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (L z)]
          have hw2 : ‖L w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (L w)]
          nlinarith [mul_lt_mul_of_pos_left hz2 ha_pos, mul_le_mul_of_nonneg_left hw2 hb]
      simpa [hab] using this
    linarith
  have hmid_ge : a * u + b * v ≤ R ^ 2 - ‖L (a • z + b • w)‖ ^ 2 := by
    dsimp [u, v]; nlinarith
  have hstep1 : (R ^ 2 - ‖L (a • z + b • w)‖ ^ 2)⁻¹ ≤ (a * u + b * v)⁻¹ :=
    inv_anti₀ huv hmid_ge
  have hstep2 : (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' huv]
    have hprod : 0 < u * v := mul_pos hu hv
    rw [← mul_le_mul_iff_left₀ hprod]
    have hident : (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) * (u * v) =
        (a * u + b * v) * (a * v + b * u) := by
      field_simp [hu.ne', hv.ne']
    rw [one_mul, hident]
    have : (a * u + b * v) * (a * v + b * u) - (a + b) ^ 2 * (u * v) =
        a * b * (u - v) ^ 2 := by ring
    rw [hab, one_pow, one_mul] at this
    nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
  exact hstep1.trans hstep2

/-- **Pseudoconvexity of generalized tube domains over Euclidean open balls**: for `0 < R₁` and
`0 < R₂`, `generalizedTubeDomain (Metric.ball 0 R₁) (Metric.ball 0 R₂)` is pseudoconvex in
`EuclideanSpace ℂ (Fin n)` via the continuous plurisubharmonic exhaustion
`z ↦ (R₁ ^ 2 - ‖euclideanRe z‖ ^ 2)⁻¹ + (R₂ ^ 2 - ‖euclideanIm z‖ ^ 2)⁻¹`. -/
theorem isPseudoconvex_generalizedTubeDomain_ball {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    IsPseudoconvex
      (generalizedTubeDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)
        (Metric.ball 0 R₂)) := by
  set Ω := generalizedTubeDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)
    (Metric.ball 0 R₂)
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z ↦ (R₁ ^ 2 - ‖euclideanRe z‖ ^ 2)⁻¹ + (R₂ ^ 2 - ‖euclideanIm z‖ ^ 2)⁻¹
  have hpos₁ : ∀ z ∈ Ω, 0 < R₁ ^ 2 - ‖euclideanRe z‖ ^ 2 := fun z hz ↦ by
    have hlt : ‖euclideanRe z‖ < R₁ := mem_ball_zero_iff.mp hz.1
    nlinarith [norm_nonneg (euclideanRe z)]
  have hpos₂ : ∀ z ∈ Ω, 0 < R₂ ^ 2 - ‖euclideanIm z‖ ^ 2 := fun z hz ↦ by
    have hlt : ‖euclideanIm z‖ < R₂ := mem_ball_zero_iff.mp hz.2
    nlinarith [norm_nonneg (euclideanIm z)]
  have hcont : ContinuousOn ψ Ω := by
    refine ContinuousOn.add ?_ ?_
    · exact ((continuous_const.sub ((euclideanRe.continuous.norm).pow 2)).continuousOn).inv₀
        fun z hz ↦ (hpos₁ z hz).ne'
    · exact ((continuous_const.sub ((euclideanIm.continuous.norm).pow 2)).continuousOn).inv₀
        fun z hz ↦ (hpos₂ z hz).ne'
  have hconv : ConvexOn ℝ Ω ψ := by
    have hΩ_conv : Convex ℝ Ω :=
      convex_generalizedTubeDomain (convex_ball _ _) (convex_ball _ _)
    have hsub₁ : Ω ⊆ {z : EuclideanSpace ℂ (Fin n) | ‖euclideanRe z‖ < R₁} :=
      fun _ hz ↦ mem_ball_zero_iff.mp hz.1
    have hsub₂ : Ω ⊆ {z : EuclideanSpace ℂ (Fin n) | ‖euclideanIm z‖ < R₂} :=
      fun _ hz ↦ mem_ball_zero_iff.mp hz.2
    exact ((convexOn_inv_sq_sub_norm_sq (n := n) euclideanRe hR₁).subset hsub₁ hΩ_conv).add
      ((convexOn_inv_sq_sub_norm_sq (n := n) euclideanIm hR₂).subset hsub₂ hΩ_conv)
  refine ⟨isOpen_generalizedTubeDomain isOpen_ball isOpen_ball, ψ, hcont,
    isPlurisubharmonicOn_coe_of_convexOn hcont hconv, fun c ↦ ?_⟩
  rcases le_or_gt c 0 with hc | hc
  · have hempty : {z ∈ Ω | ψ z ≤ c} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨hz, hle⟩ ↦ by
        have hp1 := inv_pos.mpr (hpos₁ z hz)
        have hp2 := inv_pos.mpr (hpos₂ z hz)
        dsimp only [ψ] at hle
        linarith
    rw [hempty]
    exact isCompact_empty
  · let K₀ : Set (EuclideanSpace ℂ (Fin n)) :=
      {z | ‖euclideanRe z‖ ^ 2 ≤ R₁ ^ 2 - c⁻¹ ∧ ‖euclideanIm z‖ ^ 2 ≤ R₂ ^ 2 - c⁻¹}
    have hK₀_sub_Ω : K₀ ⊆ Ω := fun z ⟨hz₁, hz₂⟩ ↦ by
      have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
      refine ⟨mem_ball_zero_iff.mpr ?_, mem_ball_zero_iff.mpr ?_⟩
      · nlinarith [norm_nonneg (euclideanRe z)]
      · nlinarith [norm_nonneg (euclideanIm z)]
    have hK₀_closed : IsClosed K₀ :=
      (isClosed_le ((euclideanRe.continuous.norm).pow 2) continuous_const).inter
        (isClosed_le ((euclideanIm.continuous.norm).pow 2) continuous_const)
    have hK₀_bdd : IsBounded K₀ :=
      (isBounded_generalizedTubeDomain isBounded_ball isBounded_ball).subset hK₀_sub_Ω
    have hK₀_cpct : IsCompact K₀ := Metric.isCompact_of_isClosed_isBounded hK₀_closed hK₀_bdd
    have hsub_K₀ : {z ∈ Ω | ψ z ≤ c} ⊆ K₀ := fun z ⟨hzΩ, hle⟩ ↦ by
      have hp1 := hpos₁ z hzΩ
      have hp2 := hpos₂ z hzΩ
      have h1 : (R₁ ^ 2 - ‖euclideanRe z‖ ^ 2)⁻¹ ≤ c := by
        dsimp [ψ] at hle; linarith [inv_pos.mpr hp2]
      have h2 : (R₂ ^ 2 - ‖euclideanIm z‖ ^ 2)⁻¹ ≤ c := by
        dsimp [ψ] at hle; linarith [inv_pos.mpr hp1]
      have h1' : c⁻¹ ≤ R₁ ^ 2 - ‖euclideanRe z‖ ^ 2 :=
        (inv_le_comm₀ hp1 hc).mp h1
      have h2' : c⁻¹ ≤ R₂ ^ 2 - ‖euclideanIm z‖ ^ 2 :=
        (inv_le_comm₀ hp2 hc).mp h2
      exact ⟨by linarith, by linarith⟩
    refine hK₀_cpct.of_isClosed_subset ?_ hsub_K₀
    have heq : {z ∈ Ω | ψ z ≤ c} = K₀ ∩ (ψ ⁻¹' Iic c) := by
      ext z
      exact ⟨fun hz ↦ ⟨hsub_K₀ hz, hz.2⟩, fun ⟨hzK, hle⟩ ↦ ⟨hK₀_sub_Ω hzK, hle⟩⟩
    rw [heq]
    exact (hcont.mono hK₀_sub_Ω).preimage_isClosed_of_isClosed hK₀_closed isClosed_Iic

end TubeProperties

/-! ### Euclidean Spherical Shells -/

section EuclideanShell

/-- The open **Euclidean spherical shell** `{x : EuclideanSpace ℝ (Fin n) | r < ‖x‖ ∧ ‖x‖ < R}` of
inner radius `r` and outer radius `R` in `EuclideanSpace ℝ (Fin n)`. -/
def euclideanShell (n : ℕ) (r R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r < ‖x‖ ∧ ‖x‖ < R}

/-- Explicit defining formula for `Complex.euclideanShell`. -/
theorem euclideanShell_def (n : ℕ) (r R : ℝ) :
    euclideanShell n r R = {x | r < ‖x‖ ∧ ‖x‖ < R} := rfl

/-- Membership characterization for `Complex.euclideanShell`. -/
@[simp, grind =]
theorem mem_euclideanShell_iff {n : ℕ} {r R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanShell n r R ↔ r < ‖x‖ ∧ ‖x‖ < R := Iff.rfl

/-- Every Euclidean spherical shell `Complex.euclideanShell n r R` is open in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_euclideanShell (n : ℕ) (r R : ℝ) : IsOpen (euclideanShell n r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Every Euclidean spherical shell `Complex.euclideanShell n r R` is bounded in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_euclideanShell (n : ℕ) (r R : ℝ) : IsBounded (euclideanShell n r R) :=
  isBounded_ball.subset fun _ hx ↦ mem_ball_zero_iff.mpr hx.2

/-- When `1 ≤ n`, `0 ≤ r`, and `r < R`, `Complex.euclideanShell n r R` is nonempty. -/
theorem nonempty_euclideanShell {n : ℕ} {r R : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hrR : r < R) :
    (euclideanShell n r R).Nonempty := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨PiLp.single 2 i₀ ((r + R) / 2), ?_⟩
  rw [mem_euclideanShell_iff, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- When `2 ≤ n`, `0 ≤ r`, and `r < R`, `Complex.euclideanShell n r R` is path-connected. -/
theorem isPathConnected_euclideanShell {n : ℕ} {r R : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r)
    (hrR : r < R) : IsPathConnected (euclideanShell n r R) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.mpr hn
  have hIoo : IsPathConnected (Ioo r R) :=
    (convex_Ioo r R).isPathConnected ⟨(r + R) / 2, by linarith, by linarith⟩
  have hsph : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  have heq : euclideanShell n r R =
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 • p.2) ''
        (Ioo r R ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    ext x
    constructor
    · intro ⟨hxr, hxR⟩
      have hpos : 0 < ‖x‖ := hr.trans_lt hxr
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨hxr, hxR⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · rintro ⟨⟨t, u⟩, ⟨⟨htr, htR⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [mem_euclideanShell_iff]
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hr.trans htr.le), hu, mul_one]
      exact ⟨htr, htR⟩
  rw [heq]
  exact (hIoo.prod hsph).image (continuous_fst.smul continuous_snd)

/-- When `2 ≤ n`, `0 ≤ r`, and `r < R`, `Complex.euclideanShell n r R` is connected. -/
theorem isConnected_euclideanShell {n : ℕ} {r R : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hrR : r < R) :
    IsConnected (euclideanShell n r R) :=
  (isPathConnected_euclideanShell hn hr hrR).isConnected

/-- When `1 ≤ n`, `0 ≤ r`, and `r < R`, the `ℝ`-convex hull of `Complex.euclideanShell n r R` is
the full open ball `Metric.ball 0 R`. -/
theorem convexHull_euclideanShell {n : ℕ} {r R : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hrR : r < R) :
    convexHull ℝ (euclideanShell n r R) = Metric.ball 0 R := by
  apply Subset.antisymm
  · exact convexHull_min (fun _ hx ↦ mem_ball_zero_iff.mpr hx.2) (convex_ball 0 R)
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    rcases lt_or_ge r ‖x‖ with hgt | hle
    · exact subset_convexHull ℝ _ ⟨hgt, hx⟩
    · have hex_u : ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ x = ‖x‖ • u := by
        by_cases hx0 : x = 0
        · subst hx0
          let i₀ : Fin n := ⟨0, by omega⟩
          exact ⟨PiLp.single 2 i₀ (1 : ℝ), by simp [PiLp.norm_single], by simp⟩
        · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
          · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      obtain ⟨u, hu1, hxu⟩ := hex_u
      let s : ℝ := (r + R) / 2
      have hrs : r < s := by dsimp [s]; linarith
      have hsR : s < R := by dsimp [s]; linarith
      have hs0 : 0 < s := hr.trans_lt hrs
      have hy₁ : s • u ∈ euclideanShell n r R := by
        rw [mem_euclideanShell_iff, norm_smul, Real.norm_of_nonneg hs0.le, hu1, mul_one]
        exact ⟨hrs, hsR⟩
      have hy₂ : -(s • u) ∈ euclideanShell n r R := by
        rw [mem_euclideanShell_iff, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le, hu1, mul_one]
        exact ⟨hrs, hsR⟩
      let a : ℝ := (s + ‖x‖) / (2 * s)
      let b : ℝ := (s - ‖x‖) / (2 * s)
      have ha : 0 ≤ a := div_nonneg (by linarith [norm_nonneg x]) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hs0.ne']; ring
      have hcomb : a • (s • u) + b • -(s • u) = x := by
        rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul]
        have hcoeff : a * s - b * s = ‖x‖ := by dsimp [a, b]; field_simp [hs0.ne']; ring
        rw [hcoeff, ← hxu]
      rw [← hcomb]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hy₁) (subset_convexHull ℝ _ hy₂) ha hb hab

/-- When `1 ≤ n`, `0 ≤ r`, and `r < R`, `Complex.euclideanShell n r R` is not `ℝ`-convex. -/
theorem not_convex_euclideanShell {n : ℕ} {r R : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r) (hrR : r < R) :
    ¬ Convex ℝ (euclideanShell n r R) := by
  intro hconv
  have heq := (convexHull_euclideanShell hn hr hrR).symm.trans hconv.convexHull_eq
  have h0_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R :=
    mem_ball_self (hr.trans_lt hrR)
  rw [heq, mem_euclideanShell_iff, norm_zero] at h0_ball
  linarith [h0_ball.1]

end EuclideanShell

end Complex
