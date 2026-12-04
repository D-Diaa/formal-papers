module

public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds

/-!
# Constrained Quadratic Coercivity and the Grillakis–Shatah–Strauss Criterion

This module develops quantitative constrained coercivity estimates for bounded operators on real
inner product spaces, centered on the Grillakis–Shatah–Strauss / Vakhitov–Kolokolov slope
dichotomy and Gårding-type orthogonality-defect bounds:

1. For any bounded linear operator `L : H →L[ℝ] H`, we define the Grillakis–Shatah–Strauss slope
   scalar `PaperLib.ContinuousLinearMap.gssSlope L η = -⟪L η, η⟫_ℝ`, the sharp constrained
   coercivity constant `PaperLib.ContinuousLinearMap.gssSharpConst L χ μ₀ μ η`, and the
   orthogonality-defect constant `PaperLib.ContinuousLinearMap.orthogonalityDefectConst L R c`
   `= (3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖R‖ ^ 2` associated with a right inverse
   `R : F →L[ℝ] H` of a constraint map `Λ : H →L[ℝ] F`.
2. In any real inner product space `H` (without completeness assumptions), let `L : H →L[ℝ] H` be
   symmetric with a unit negative mode `χ` (`L χ = -μ₀ • χ`, `0 < μ₀`) orthogonal to a neutral
   subspace `K ≤ H`, and assume `L` has positive lower quadratic-form bound `μ > 0` on
   `(ℝ ∙ χ ⊔ K)ᗮ`. For every `η ∈ Kᗮ`, `L` is coercive on `(K ⊔ ℝ ∙ (L η))ᗮ` if and only if
   `0 < gssSlope L η`, with sharp explicit coercivity constant `gssSharpConst L χ μ₀ μ η > 0`
   (as well as `(gssSlope L η / (μ₀ * ⟪χ, η⟫_ℝ ^ 2)) / (1 / μ₀ + 1 / μ)`) in the stable regime, a
   nonzero nonpositive witness in `(K ⊔ ℝ ∙ (L η))ᗮ` when `gssSlope L η ≤ 0`, and a nonzero
   strictly negative witness in `(K ⊔ ℝ ∙ (L η))ᗮ` when `gssSlope L η < 0`.
3. Whenever `L : H →L[ℝ] H` satisfies `L.LowerFormBoundOn (ker Λ) c` (`0 < c`) and `R` is a
   continuous linear right inverse of `Λ : H →L[ℝ] F`, `L` satisfies the global Gårding-type lower
   bound `(c / 2) * ‖v‖ ^ 2 - orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ` (without
   requiring symmetry of `L`), yielding quantitative stability under perturbations `Λ'`.
4. On `EuclideanSpace ℝ (Fin 2)`, the hyperbolic operator `L (x₀, x₁) = (-x₀, x₁)`
   (`PaperLib.ContinuousLinearMap.gssPlanarModel`) exhibits both the positive-slope coercive regime
   at `η₊ = (2, 1)` (`gssSlope = 3`, sharp bound `3 / 5`) and the negative-slope unstable regime at
   `η₋ = (1, 2)` (`gssSlope = -3`, explicit witness `v₋ = (2, 1)` with form value `-3`).

## Main definitions

* `PaperLib.ContinuousLinearMap.gssSlope`: the Grillakis–Shatah–Strauss slope `-⟪L η, η⟫_ℝ`.
* `PaperLib.ContinuousLinearMap.gssSharpConst`: the sharp Grillakis–Shatah–Strauss coercivity
  constant `(μ * μ₀ * gssSlope L η) /`
  `(μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ)`.
* `PaperLib.ContinuousLinearMap.orthogonalityDefectConst`: the Gårding orthogonality-defect
  constant `(3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖R‖ ^ 2`.
* `PaperLib.ContinuousLinearMap.gssPlanarModel`: planar hyperbolic operator
  `L (x₀, x₁) = (-x₀, x₁)` on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.ContinuousLinearMap.inner_apply_orthogonal_proj_nonneg`: nonnegativity
  `0 ≤ ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ` on the positive-subspace projection of `η`.
* `PaperLib.ContinuousLinearMap.inner_ne_zero_of_gssSlope_pos`: non-vanishing overlap
  `⟪χ, η⟫_ℝ ≠ 0` in the positive-slope regime, guarding the quantitative GSS denominators.
* `PaperLib.ContinuousLinearMap.gssSharpConst_pos_of_gssSlope_pos`: strict positivity of
  `gssSharpConst` when `0 < gssSlope L η`.
* `PaperLib.ContinuousLinearMap.lowerFormBoundOn_of_gssSlope_pos_sharp`: sharp quantitative
  constrained coercivity of `L` on `(K ⊔ ℝ ∙ (L η))ᗮ` when `0 < gssSlope L η`.
* `PaperLib.ContinuousLinearMap.lowerFormBoundOn_of_gssSlope_pos`: quantitative constrained
  coercivity of `L` on `(K ⊔ ℝ ∙ (L η))ᗮ` when `0 < gssSlope L η`.
* `PaperLib.ContinuousLinearMap.exists_pos_lowerFormBoundOn_of_gssSlope_pos`: existence of a
  positive lower form bound on `(K ⊔ ℝ ∙ (L η))ᗮ` when `0 < gssSlope L η`.
* `PaperLib.ContinuousLinearMap.exists_inner_nonpos_of_gssSlope_nonpos`: existence of a nonzero
  vector in `(K ⊔ ℝ ∙ (L η))ᗮ` with nonpositive quadratic form when `gssSlope L η ≤ 0`.
* `PaperLib.ContinuousLinearMap.exists_inner_lt_zero_of_gssSlope_neg`: existence of a nonzero vector
  in `(K ⊔ ℝ ∙ (L η))ᗮ` with strictly negative quadratic form when `gssSlope L η < 0`.
* `PaperLib.ContinuousLinearMap.gssSlope_pos_of_exists_pos_lowerFormBoundOn`: necessity of
  `0 < gssSlope L η` for positive coercivity on `(K ⊔ ℝ ∙ (L η))ᗮ`.
* `PaperLib.ContinuousLinearMap.exists_pos_lowerFormBoundOn_iff_gssSlope_pos`: sharp
  Vakhitov–Kolokolov / Grillakis–Shatah–Strauss equivalence
  `(∃ c > 0, L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ c) ↔ 0 < gssSlope L η`.
* `PaperLib.ContinuousLinearMap.exists_pos_lowerFormBoundOn_span_orthogonal_iff_gssSlope_pos`:
  trivial-kernel (`K = ⊥`) specialization of the Vakhitov–Kolokolov equivalence on `(ℝ ∙ (L η))ᗮ`.
* `PaperLib.ContinuousLinearMap.inner_apply_self_ge_of_lowerFormBoundOn_ker`: Gårding-type
  quadratic-form lower bound across `H` from coercivity on `ker Λ` and a right inverse `R`.
* `PaperLib.ContinuousLinearMap.lowerFormBoundOn_ker_of_norm_sub_le`: persistence of constrained
  coercivity on `ker Λ'` with constant `c / 4` when
  `orthogonalityDefectConst L R c * ‖Λ' - Λ‖ ^ 2 ≤ c / 4`.
* `PaperLib.ContinuousLinearMap.isSymmetric_gssPlanarModel`,
  `PaperLib.ContinuousLinearMap.gssPlanarModel_gssSlope_pos_witness_eq`,
  `PaperLib.ContinuousLinearMap.gssPlanarModel_gssSlope_neg_witness_eq`,
  `PaperLib.ContinuousLinearMap.gssPlanarModel_neg_witness_explicit`: symmetry, exact slopes, and
  explicit instability direction for the planar hyperbolic model.

## References

* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. 74 (1987), no. 1, 160–197.
  DOI: 10.1016/0022-1236(87)90044-9
* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, II*, J. Funct. Anal. 94 (1990), no. 2, 308–348.
  DOI: 10.1016/0022-1236(90)90016-e
* M. I. Weinstein, *Lyapunov stability of ground states of nonlinear dispersive evolution
  equations*, Comm. Pure Appl. Math. 39 (1986), no. 1, 51–67.
  DOI: 10.1002/cpa.3160390103
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics, vol. 10,
  American Mathematical Society, 2003. ISBN: 9780821833995, DOI: 10.1090/cln/010
* M. J. Ablowitz, *Nonlinear Dispersive Waves*, Cambridge University Press, 2011.
  ISBN: 9780511998324, DOI: 10.1017/cbo9780511998324

## Tags

constrained coercivity, Grillakis-Shatah-Strauss, Vakhitov-Kolokolov, quadratic form,
Garding inequality, orbital stability
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Grillakis–Shatah–Strauss slope and orthogonality-defect constant -/

section Defs

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Grillakis–Shatah–Strauss (Vakhitov–Kolokolov) slope scalar `-⟪L η, η⟫_ℝ` of a bounded
linear operator `L : H →L[ℝ] H` evaluated along a vector `η : H`. -/
def gssSlope (L : H →L[ℝ] H) (η : H) : ℝ :=
  -⟪L η, η⟫_ℝ

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.gssSlope`. -/
theorem gssSlope_def (L : H →L[ℝ] H) (η : H) :
    gssSlope L η = -⟪L η, η⟫_ℝ := by
  rfl

/-- The Grillakis–Shatah–Strauss slope vanishes at `0`. -/
@[simp, grind =]
theorem gssSlope_zero (L : H →L[ℝ] H) :
    gssSlope L 0 = 0 := by simp [gssSlope_def]

/-- The Grillakis–Shatah–Strauss slope of the zero operator vanishes identically. -/
@[simp, grind =]
theorem zero_gssSlope (η : H) :
    gssSlope (0 : H →L[ℝ] H) η = 0 := by simp [gssSlope_def]

/-- The Grillakis–Shatah–Strauss slope is invariant under negating the direction `η`. -/
@[simp, grind =]
theorem gssSlope_neg (L : H →L[ℝ] H) (η : H) :
    gssSlope L (-η) = gssSlope L η := by simp [gssSlope_def]

/-- Negating the operator negates its Grillakis–Shatah–Strauss slope. -/
@[simp, grind =]
theorem neg_gssSlope (L : H →L[ℝ] H) (η : H) :
    gssSlope (-L) η = -gssSlope L η := by simp [gssSlope_def]

/-- The Grillakis–Shatah–Strauss slope scales quadratically in the direction `η`. -/
@[simp, grind =]
theorem gssSlope_smul (L : H →L[ℝ] H) (r : ℝ) (η : H) :
    gssSlope L (r • η) = r ^ 2 * gssSlope L η := by
  simp only [gssSlope_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The Grillakis–Shatah–Strauss slope scales linearly in the operator `L`. -/
@[simp, grind =]
theorem smul_gssSlope (r : ℝ) (L : H →L[ℝ] H) (η : H) :
    gssSlope (r • L) η = r * gssSlope L η := by
  simp only [gssSlope_def, smul_apply, real_inner_smul_left]
  ring

/-- The sharp Grillakis–Shatah–Strauss constrained coercivity constant
`(μ * μ₀ * gssSlope L η) /`
`(μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ)`
associated with `L : H →L[ℝ] H`, unit negative mode `χ` with eigenvalue `-μ₀`, positive-subspace
lower form bound `μ`, and constraint direction `η : H`. -/
noncomputable def gssSharpConst (L : H →L[ℝ] H) (χ : H) (μ₀ μ : ℝ) (η : H) : ℝ :=
  (μ * μ₀ * gssSlope L η) /
    (μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.gssSharpConst`. -/
theorem gssSharpConst_def (L : H →L[ℝ] H) (χ : H) (μ₀ μ : ℝ) (η : H) :
    gssSharpConst L χ μ₀ μ η =
      (μ * μ₀ * gssSlope L η) /
        (μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ) := by
  rfl

/-- The sharp Grillakis–Shatah–Strauss coercivity constant vanishes at `η = 0`. -/
@[simp, grind =]
theorem gssSharpConst_zero (L : H →L[ℝ] H) (χ : H) (μ₀ μ : ℝ) :
    gssSharpConst L χ μ₀ μ 0 = 0 := by simp [gssSharpConst_def, gssSlope_def]

/-- The sharp Grillakis–Shatah–Strauss coercivity constant vanishes for the zero operator. -/
@[simp, grind =]
theorem zero_gssSharpConst (χ : H) (μ₀ μ : ℝ) (η : H) :
    gssSharpConst (0 : H →L[ℝ] H) χ μ₀ μ η = 0 := by simp [gssSharpConst_def, gssSlope_def]

/-- The sharp Grillakis–Shatah–Strauss coercivity constant is invariant under negating `η`. -/
@[simp, grind =]
theorem gssSharpConst_neg (L : H →L[ℝ] H) (χ : H) (μ₀ μ : ℝ) (η : H) :
    gssSharpConst L χ μ₀ μ (-η) = gssSharpConst L χ μ₀ μ η := by
  have hsub : -η - ⟪χ, -η⟫_ℝ • χ = -(η - ⟪χ, η⟫_ℝ • χ) := by
    rw [inner_neg_right, neg_smul, sub_neg_eq_add]
    abel
  rw [gssSharpConst_def, gssSharpConst_def, gssSlope_neg, hsub, inner_neg_right, neg_sq,
    map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The sharp Grillakis–Shatah–Strauss coercivity constant is invariant under negating `χ`. -/
@[simp, grind =]
theorem gssSharpConst_neg_eigenvector (L : H →L[ℝ] H) (χ : H) (μ₀ μ : ℝ) (η : H) :
    gssSharpConst L (-χ) μ₀ μ η = gssSharpConst L χ μ₀ μ η := by
  have hsub : η - ⟪-χ, η⟫_ℝ • -χ = η - ⟪χ, η⟫_ℝ • χ := by
    rw [inner_neg_left, smul_neg, neg_smul, neg_neg]
  rw [gssSharpConst_def, gssSharpConst_def, hsub, inner_neg_left, neg_sq]

/-- Quantitative orthogonality-defect penalty constant
`(3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖R‖ ^ 2` governing the Gårding-type quadratic-form lower
bound for a bounded operator `L : H →L[ℝ] H` coercive with constant `c` on the kernel of a
constraint map admitting continuous linear right inverse `R : F →L[ℝ] H`. -/
noncomputable def orthogonalityDefectConst (L : H →L[ℝ] H) (R : F →L[ℝ] H) (c : ℝ) : ℝ :=
  (3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖R‖ ^ 2

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.orthogonalityDefectConst`. -/
theorem orthogonalityDefectConst_def (L : H →L[ℝ] H) (R : F →L[ℝ] H) (c : ℝ) :
    orthogonalityDefectConst L R c = (3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖R‖ ^ 2 := by
  rfl

/-- For `0 < c`, the orthogonality-defect constant `orthogonalityDefectConst L R c` is
nonnegative. -/
theorem orthogonalityDefectConst_nonneg (L : H →L[ℝ] H) (R : F →L[ℝ] H) {c : ℝ} (hc : 0 < c) :
    0 ≤ orthogonalityDefectConst L R c := by
  rw [orthogonalityDefectConst_def]
  positivity

/-- The orthogonality-defect constant vanishes when the right inverse is `0`. -/
@[simp, grind =]
theorem orthogonalityDefectConst_zero_right (L : H →L[ℝ] H) (c : ℝ) :
    orthogonalityDefectConst L (0 : F →L[ℝ] H) c = 0 := by simp [orthogonalityDefectConst_def]

end Defs

/-! ### Grillakis–Shatah–Strauss / Vakhitov–Kolokolov coercivity dichotomy -/

section Dichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_self_eq_one_of_norm_eq_one {χ : H} (hχ_norm : ‖χ‖ = 1) :
    ⟪χ, χ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hχ_norm, one_pow]

private lemma mem_orthogonal_sup_span_singleton {K : Submodule ℝ H} {w v : H}
    (hvK : v ∈ Kᗮ) (hvw : ⟪w, v⟫_ℝ = 0) :
    v ∈ (K ⊔ ℝ ∙ w)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rcases Submodule.mem_sup.mp hu with ⟨k, hk, y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
  rw [inner_add_left, real_inner_smul_left, (K.mem_orthogonal v).mp hvK k hk, hvw]
  ring

private lemma mem_span_sup_orthogonal_sub {χ : H} (hχ_norm : ‖χ‖ = 1)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0) {x : H} (hxK : x ∈ Kᗮ) :
    x - ⟪χ, x⟫_ℝ • χ ∈ (ℝ ∙ χ ⊔ K)ᗮ := by
  rw [sup_comm]
  refine mem_orthogonal_sup_span_singleton ?_ ?_
  · rw [Submodule.mem_orthogonal]
    intro k hk
    have hkx : ⟪k, x⟫_ℝ = 0 := (K.mem_orthogonal x).mp hxK k hk
    have hkχ : ⟪k, χ⟫_ℝ = 0 := by rw [real_inner_comm, hχK k hk]
    rw [inner_sub_right, real_inner_smul_right, hkx, hkχ]
    ring
  · rw [inner_sub_right, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hχ_norm, mul_one,
      sub_self]

private lemma inner_eq_zero_of_mem_span_sup_orthogonal {χ : H} {K : Submodule ℝ H} {w : H}
    (hw : w ∈ (ℝ ∙ χ ⊔ K)ᗮ) :
    ⟪χ, w⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ w).mp hw χ
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self χ))

private lemma inner_apply_eq_zero_of_mem_span_sup_orthogonal
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} {μ₀ : ℝ} (hLχ : L χ = -μ₀ • χ) {K : Submodule ℝ H}
    {w : H} (hw : w ∈ (ℝ ∙ χ ⊔ K)ᗮ) :
    ⟪L w, χ⟫_ℝ = 0 := by
  have hwχ : ⟪w, χ⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_eq_zero_of_mem_span_sup_orthogonal hw]
  calc
    ⟪L w, χ⟫_ℝ = ⟪w, L χ⟫_ℝ := hL.apply_clm w χ
    _ = ⟪w, -μ₀ • χ⟫_ℝ := by rw [hLχ]
    _ = -μ₀ * ⟪w, χ⟫_ℝ := by rw [real_inner_smul_right]
    _ = 0 := by rw [hwχ, mul_zero]

private lemma inner_apply_decomp
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1) {μ₀ : ℝ} (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} {x y : H}
    (hx : x - ⟪χ, x⟫_ℝ • χ ∈ (ℝ ∙ χ ⊔ K)ᗮ) (hy : y - ⟪χ, y⟫_ℝ • χ ∈ (ℝ ∙ χ ⊔ K)ᗮ) :
    ⟪L x, y⟫_ℝ =
      -μ₀ * ⟪χ, x⟫_ℝ * ⟪χ, y⟫_ℝ + ⟪L (x - ⟪χ, x⟫_ℝ • χ), y - ⟪χ, y⟫_ℝ • χ⟫_ℝ := by
  set a := ⟪χ, x⟫_ℝ
  set b := ⟪χ, y⟫_ℝ
  set xₚ := x - a • χ
  set yₚ := y - b • χ
  have hx_eq : x = a • χ + xₚ := by simp [xₚ]
  have hy_eq : y = b • χ + yₚ := by simp [yₚ]
  have hχy : ⟪χ, yₚ⟫_ℝ = 0 := inner_eq_zero_of_mem_span_sup_orthogonal hy
  have hLxχ : ⟪L xₚ, χ⟫_ℝ = 0 := inner_apply_eq_zero_of_mem_span_sup_orthogonal hL hLχ hx
  have hχχ : ⟪χ, χ⟫_ℝ = 1 := inner_self_eq_one_of_norm_eq_one hχ_norm
  nth_rw 1 [hx_eq, hy_eq]
  rw [map_add, map_smul, hLχ, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, hχχ, hχy, hLxχ]
  ring

private lemma norm_sq_decomp {χ : H} (hχ_norm : ‖χ‖ = 1) {K : Submodule ℝ H} {x : H}
    (hx : x - ⟪χ, x⟫_ℝ • χ ∈ (ℝ ∙ χ ⊔ K)ᗮ) :
    ‖x‖ ^ 2 = ⟪χ, x⟫_ℝ ^ 2 + ‖x - ⟪χ, x⟫_ℝ • χ‖ ^ 2 := by
  set a := ⟪χ, x⟫_ℝ
  set xₚ := x - a • χ
  have hx_eq : x = a • χ + xₚ := by simp [xₚ]
  have hχx : ⟪χ, xₚ⟫_ℝ = 0 := inner_eq_zero_of_mem_span_sup_orthogonal hx
  nth_rw 1 [hx_eq]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hχ_norm,
    real_inner_smul_left, hχx]
  ring

private lemma sq_inner_apply_le_of_lowerFormBoundOn
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {U : Submodule ℝ H} {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn U μ)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪L x, y⟫_ℝ ^ 2 ≤ ⟪L x, x⟫_ℝ * ⟪L y, y⟫_ℝ := by
  have hnonneg : ∀ z ∈ U, 0 ≤ ⟪L z, z⟫_ℝ := fun z hz ↦
    (mul_nonneg hμ.le (sq_nonneg ‖z‖)).trans ((lowerFormBoundOn_iff L U μ).mp hgap z hz)
  rcases (hnonneg y hy).eq_or_lt with hCy_zero | hCy_pos
  · have hy_bound : μ * ‖y‖ ^ 2 ≤ ⟪L y, y⟫_ℝ := (lowerFormBoundOn_iff L U μ).mp hgap y hy
    have hy_eq_zero : y = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg ‖y‖)))
    subst hy_eq_zero
    simp
  · set A := ⟪L x, x⟫_ℝ
    set B := ⟪L x, y⟫_ℝ
    set C := ⟪L y, y⟫_ℝ
    have hz_nonneg := hnonneg _ (U.sub_mem (U.smul_mem C hx) (U.smul_mem B hy))
    have hsym : ⟪L y, x⟫_ℝ = B := by rw [hL.apply_clm y x, real_inner_comm]
    have hexp : ⟪L (C • x - B • y), C • x - B • y⟫_ℝ = C * (A * C - B ^ 2) := by
      rw [map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [real_inner_smul_left, real_inner_smul_right, hsym]
      ring
    rw [hexp] at hz_nonneg
    nlinarith

/-- If `χ` is a unit vector orthogonal to `K`, `L` satisfies a nonnegative lower quadratic-form
bound `0 ≤ μ` on `(ℝ ∙ χ ⊔ K)ᗮ`, and `η ∈ Kᗮ`, then the quadratic form of `L` on the component
`η - ⟪χ, η⟫_ℝ • χ ∈ (ℝ ∙ χ ⊔ K)ᗮ` is nonnegative. -/
theorem inner_apply_orthogonal_proj_nonneg
    {L : H →L[ℝ] H} {χ : H} (hχ_norm : ‖χ‖ = 1)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 ≤ μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) :
    0 ≤ ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ :=
  (mul_nonneg hμ (sq_nonneg _)).trans
    ((lowerFormBoundOn_iff L (ℝ ∙ χ ⊔ K)ᗮ μ).mp hgap _
      (mem_span_sup_orthogonal_sub hχ_norm hχK hηK))

/-- If `L` satisfies a positive lower quadratic-form bound `μ > 0` on `(ℝ ∙ χ ⊔ K)ᗮ` and
`η ∈ Kᗮ` has positive Grillakis–Shatah–Strauss slope `0 < gssSlope L η`, then the overlap
`⟪χ, η⟫_ℝ` is nonzero. In particular, the denominators in
`PaperLib.ContinuousLinearMap.gssSharpConst` and
`PaperLib.ContinuousLinearMap.lowerFormBoundOn_of_gssSlope_pos` are strictly positive whenever
`0 < μ₀`. -/
theorem inner_ne_zero_of_gssSlope_pos
    {L : H →L[ℝ] H} {χ : H} {K : Submodule ℝ H} {μ : ℝ} (hμ : 0 < μ)
    (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : 0 < gssSlope L η) :
    ⟪χ, η⟫_ℝ ≠ 0 := by
  intro hχη
  have hη_mem : η ∈ (ℝ ∙ χ ⊔ K)ᗮ := by
    rw [sup_comm]
    exact mem_orthogonal_sup_span_singleton hηK hχη
  have hbound : μ * ‖η‖ ^ 2 ≤ ⟪L η, η⟫_ℝ :=
    (lowerFormBoundOn_iff L (ℝ ∙ χ ⊔ K)ᗮ μ).mp hgap η hη_mem
  have hnonneg : 0 ≤ ⟪L η, η⟫_ℝ := (mul_nonneg hμ.le (sq_nonneg ‖η‖)).trans hbound
  rw [gssSlope_def] at hslope
  linarith

/-- If `χ` is a unit vector orthogonal to `K`, `0 < μ₀`, `L` satisfies `L.LowerFormBoundOn
(ℝ ∙ χ ⊔ K)ᗮ μ` with `0 < μ`, and `η ∈ Kᗮ` has positive Grillakis–Shatah–Strauss slope
`0 < gssSlope L η`, then the sharp coercivity constant `gssSharpConst L χ μ₀ μ η` is strictly
positive. -/
theorem gssSharpConst_pos_of_gssSlope_pos
    {L : H →L[ℝ] H} {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : 0 < gssSlope L η) :
    0 < gssSharpConst L χ μ₀ μ η := by
  have hsq : 0 < ⟪χ, η⟫_ℝ ^ 2 :=
    sq_pos_of_ne_zero (inner_ne_zero_of_gssSlope_pos hμ hgap hηK hslope)
  have hη_nonneg := inner_apply_orthogonal_proj_nonneg hχ_norm hχK hμ.le hgap hηK
  rw [gssSharpConst_def]
  exact div_pos (mul_pos (mul_pos hμ hμ₀) hslope)
    (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hμ₀) hsq) (mul_nonneg hμ.le hη_nonneg))

/-- **Sharp Quantitative Grillakis–Shatah–Strauss / Vakhitov–Kolokolov Coercivity.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` (completeness
not required), with unit negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`)
orthogonal to a subspace `K`, and lower quadratic-form bound `μ > 0` on `(ℝ ∙ χ ⊔ K)ᗮ`.
If `η ∈ Kᗮ` satisfies `0 < gssSlope L η`, then `L` has lower quadratic-form bound
`(μ * μ₀ * gssSlope L η) /`
`(μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ)` on `(K ⊔ ℝ ∙ (L η))ᗮ`. -/
theorem lowerFormBoundOn_of_gssSlope_pos_sharp
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : 0 < gssSlope L η) :
    L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ
      ((μ * μ₀ * gssSlope L η) /
        (μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ)) := by
  rw [lowerFormBoundOn_iff]
  intro v hv
  simp only [RCLike.re_to_real]
  have hvK : v ∈ Kᗮ :=
    (K.mem_orthogonal v).mpr fun k hk ↦
      (Submodule.mem_orthogonal _ v).mp hv k (Submodule.mem_sup_left hk)
  have hLηv : ⟪L η, v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ v).mp hv (L η)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (L η)))
  have hη_mem := mem_span_sup_orthogonal_sub hχ_norm hχK hηK
  have hv_mem := mem_span_sup_orthogonal_sub hχ_norm hχK hvK
  set α := ⟪χ, η⟫_ℝ
  set β := ⟪χ, v⟫_ℝ
  set ηₚ := η - α • χ
  set vₚ := v - β • χ
  set S := gssSlope L η
  have hη_quad : S = μ₀ * α ^ 2 - ⟪L ηₚ, ηₚ⟫_ℝ := by
    have hd := inner_apply_decomp hL hχ_norm hLχ hη_mem hη_mem
    simp only [S, gssSlope_def]
    linarith [show -μ₀ * α * α = -(μ₀ * α ^ 2) by ring]
  have hcross : ⟪L ηₚ, vₚ⟫_ℝ = μ₀ * α * β := by
    linarith [inner_apply_decomp hL hχ_norm hLχ hη_mem hv_mem]
  have hv_quad : ⟪L v, v⟫_ℝ = -μ₀ * β ^ 2 + ⟪L vₚ, vₚ⟫_ℝ := by
    linarith [inner_apply_decomp hL hχ_norm hLχ hv_mem hv_mem,
      show -μ₀ * β * β = -μ₀ * β ^ 2 by ring]
  have hv_norm : ‖v‖ ^ 2 = β ^ 2 + ‖vₚ‖ ^ 2 := norm_sq_decomp hχ_norm hv_mem
  have hv_gap : μ * ‖vₚ‖ ^ 2 ≤ ⟪L vₚ, vₚ⟫_ℝ :=
    (lowerFormBoundOn_iff L (ℝ ∙ χ ⊔ K)ᗮ μ).mp hgap vₚ hv_mem
  have hη_nonneg : 0 ≤ ⟪L ηₚ, ηₚ⟫_ℝ :=
    inner_apply_orthogonal_proj_nonneg hχ_norm hχK hμ.le hgap hηK
  have hμα_pos : 0 < μ₀ * α ^ 2 := by linarith
  have hμ2α_pos : 0 < μ₀ ^ 2 * α ^ 2 := by
    linarith [mul_pos hμ₀ hμα_pos, show μ₀ * (μ₀ * α ^ 2) = μ₀ ^ 2 * α ^ 2 by ring]
  have hden_pos : 0 < μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ :=
    add_pos_of_pos_of_nonneg hμ2α_pos (mul_nonneg hμ.le hη_nonneg)
  have hcs : μ₀ ^ 2 * α ^ 2 * β ^ 2 ≤ ⟪L ηₚ, ηₚ⟫_ℝ * ⟪L vₚ, vₚ⟫_ℝ := by
    calc
      μ₀ ^ 2 * α ^ 2 * β ^ 2 = (μ₀ * α * β) ^ 2 := by ring
      _ = ⟪L ηₚ, vₚ⟫_ℝ ^ 2 := by rw [hcross]
      _ ≤ ⟪L ηₚ, ηₚ⟫_ℝ * ⟪L vₚ, vₚ⟫_ℝ :=
        sq_inner_apply_le_of_lowerFormBoundOn hL hμ hgap hη_mem hv_mem
  have hLv_lower : S * ⟪L vₚ, vₚ⟫_ℝ ≤ (μ₀ * α ^ 2) * ⟪L v, v⟫_ℝ := by
    have hid1 : (μ₀ * α ^ 2) * ⟪L v, v⟫_ℝ =
        (μ₀ * α ^ 2) * ⟪L vₚ, vₚ⟫_ℝ - μ₀ ^ 2 * α ^ 2 * β ^ 2 := by rw [hv_quad]; ring
    have hid2 : S * ⟪L vₚ, vₚ⟫_ℝ =
        (μ₀ * α ^ 2) * ⟪L vₚ, vₚ⟫_ℝ - ⟪L ηₚ, ηₚ⟫_ℝ * ⟪L vₚ, vₚ⟫_ℝ := by rw [hη_quad]; ring
    linarith [hcs, hid1, hid2]
  have hnorm_upper :
      μ * μ₀ ^ 2 * α ^ 2 * ‖v‖ ^ 2 ≤ (μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ) * ⟪L vₚ, vₚ⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hcs hμ.le
    have h2 := mul_le_mul_of_nonneg_left hv_gap hμ2α_pos.le
    have h3 : μ * μ₀ ^ 2 * α ^ 2 * ‖v‖ ^ 2 =
        μ * (μ₀ ^ 2 * α ^ 2 * β ^ 2) + μ₀ ^ 2 * α ^ 2 * (μ * ‖vₚ‖ ^ 2) := by rw [hv_norm]; ring
    linarith [h1, h2, h3,
      show (μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ) * ⟪L vₚ, vₚ⟫_ℝ =
        μ * (⟪L ηₚ, ηₚ⟫_ℝ * ⟪L vₚ, vₚ⟫_ℝ) + μ₀ ^ 2 * α ^ 2 * ⟪L vₚ, vₚ⟫_ℝ by ring]
  have hstep1 :
      ((μ * μ₀ * S) / (μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ)) * ‖v‖ ^ 2 ≤
        (S / (μ₀ * α ^ 2)) * ⟪L vₚ, vₚ⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hμα_pos]
    linarith [mul_le_mul_of_nonneg_left hnorm_upper hslope.le,
      show S * (μ * μ₀ ^ 2 * α ^ 2 * ‖v‖ ^ 2) = μ * μ₀ * S * ‖v‖ ^ 2 * (μ₀ * α ^ 2) by ring,
      show S * ((μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ) * ⟪L vₚ, vₚ⟫_ℝ) =
        S * ⟪L vₚ, vₚ⟫_ℝ * (μ₀ ^ 2 * α ^ 2 + μ * ⟪L ηₚ, ηₚ⟫_ℝ) by ring]
  have hstep2 : (S / (μ₀ * α ^ 2)) * ⟪L vₚ, vₚ⟫_ℝ ≤ ⟪L v, v⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hμα_pos]
    linarith [hLv_lower]
  exact hstep1.trans hstep2

/-- **Quantitative Grillakis–Shatah–Strauss / Vakhitov–Kolokolov Coercivity.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` (completeness
not required), with unit negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`)
orthogonal to a subspace `K`, and lower quadratic-form bound `μ > 0` on `(ℝ ∙ χ ⊔ K)ᗮ`.
If `η ∈ Kᗮ` satisfies `0 < gssSlope L η`, then `L` is coercive on `(K ⊔ ℝ ∙ (L η))ᗮ` with explicit
positive constant `(gssSlope L η / (μ₀ * ⟪χ, η⟫_ℝ ^ 2)) / (1 / μ₀ + 1 / μ)`. -/
theorem lowerFormBoundOn_of_gssSlope_pos
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : 0 < gssSlope L η) :
    L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ
      ((gssSlope L η / (μ₀ * ⟪χ, η⟫_ℝ ^ 2)) / (1 / μ₀ + 1 / μ)) := by
  refine (lowerFormBoundOn_of_gssSlope_pos_sharp hL hχ_norm hμ₀ hLχ hχK hμ hgap hηK
    hslope).mono_const ?_
  have hχη : ⟪χ, η⟫_ℝ ≠ 0 := inner_ne_zero_of_gssSlope_pos hμ hgap hηK hslope
  have hα_sq : 0 < ⟪χ, η⟫_ℝ ^ 2 := sq_pos_of_ne_zero hχη
  have hη_mem := mem_span_sup_orthogonal_sub hχ_norm hχK hηK
  have hη_nonneg := inner_apply_orthogonal_proj_nonneg hχ_norm hχK hμ.le hgap hηK
  have hle_quad : ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ ≤ μ₀ * ⟪χ, η⟫_ℝ ^ 2 := by
    have hd := inner_apply_decomp hL hχ_norm hLχ hη_mem hη_mem
    rw [gssSlope_def] at hslope
    linarith [show -μ₀ * ⟪χ, η⟫_ℝ * ⟪χ, η⟫_ℝ = -(μ₀ * ⟪χ, η⟫_ℝ ^ 2) by ring]
  have hden_sharp :
      0 < μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * ⟪L (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hμ₀) hα_sq) (mul_nonneg hμ.le hη_nonneg)
  have hrew :
      (gssSlope L η / (μ₀ * ⟪χ, η⟫_ℝ ^ 2)) / (1 / μ₀ + 1 / μ) =
        (μ * μ₀ * gssSlope L η) / (μ₀ ^ 2 * ⟪χ, η⟫_ℝ ^ 2 + μ * (μ₀ * ⟪χ, η⟫_ℝ ^ 2)) := by
    field_simp [hμ₀.ne', hμ.ne', hχη]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (by positivity) hden_sharp
    (by linarith [mul_le_mul_of_nonneg_left hle_quad hμ.le])

/-- **Existential Grillakis–Shatah–Strauss Coercivity.**
Under the spectral hypotheses of
`PaperLib.ContinuousLinearMap.lowerFormBoundOn_of_gssSlope_pos_sharp`, if `η ∈ Kᗮ` satisfies
`0 < gssSlope L η`, then there exists `c > 0` such that `L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ c`.
-/
theorem exists_pos_lowerFormBoundOn_of_gssSlope_pos
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : 0 < gssSlope L η) :
    ∃ c > 0, L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ c :=
  ⟨gssSharpConst L χ μ₀ μ η,
    gssSharpConst_pos_of_gssSlope_pos hχ_norm hμ₀ hχK hμ hgap hηK hslope,
    by
      rw [gssSharpConst_def]
      exact lowerFormBoundOn_of_gssSlope_pos_sharp hL hχ_norm hμ₀ hLχ hχK hμ hgap hηK hslope⟩

/-- **Grillakis–Shatah–Strauss Nonpositive Slope Witness.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` with unit
negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`) orthogonal to `K`. If `η ∈ Kᗮ`
satisfies `gssSlope L η ≤ 0`, then there exists a nonzero vector `v ∈ (K ⊔ ℝ ∙ (L η))ᗮ` with
`⟪L v, v⟫_ℝ ≤ 0`. -/
theorem exists_inner_nonpos_of_gssSlope_nonpos
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : gssSlope L η ≤ 0) :
    ∃ v ∈ (K ⊔ ℝ ∙ (L η))ᗮ, v ≠ 0 ∧ ⟪L v, v⟫_ℝ ≤ 0 := by
  have hη_mem := mem_span_sup_orthogonal_sub hχ_norm hχK hηK
  set α := ⟪χ, η⟫_ℝ
  set ηₚ := η - α • χ
  have hχK' : χ ∈ Kᗮ := (K.mem_orthogonal χ).mpr fun k hk ↦ by rw [real_inner_comm, hχK k hk]
  by_cases hα : α = 0
  · refine ⟨χ, mem_orthogonal_sup_span_singleton hχK' ?_, ?_, ?_⟩
    · have hη_eq : η = ηₚ := by simp [ηₚ, hα]
      rw [hη_eq]
      exact inner_apply_eq_zero_of_mem_span_sup_orthogonal hL hLχ hη_mem
    · intro hχ0
      rw [hχ0, norm_zero] at hχ_norm
      norm_num at hχ_norm
    · rw [hLχ, real_inner_smul_left, inner_self_eq_one_of_norm_eq_one hχ_norm]
      linarith
  · have hLηη_nonneg : 0 ≤ ⟪L η, η⟫_ℝ := by rw [gssSlope_def] at hslope; linarith
    have hdecomp_η : ⟪L η, η⟫_ℝ = -μ₀ * α ^ 2 + ⟪L ηₚ, ηₚ⟫_ℝ := by
      linarith [inner_apply_decomp hL hχ_norm hLχ hη_mem hη_mem,
        show -μ₀ * α * α = -μ₀ * α ^ 2 by ring]
    have hμα_pos : 0 < μ₀ * α ^ 2 := mul_pos hμ₀ (sq_pos_of_ne_zero hα)
    have hq_pos : 0 < ⟪L ηₚ, ηₚ⟫_ℝ := by linarith
    set q := ⟪L ηₚ, ηₚ⟫_ℝ
    set v := q • χ + (μ₀ * α) • ηₚ
    have hvK : v ∈ Kᗮ := Kᗮ.add_mem (Kᗮ.smul_mem q hχK') (Kᗮ.smul_mem (μ₀ * α)
      ((K.mem_orthogonal ηₚ).mpr fun k hk ↦
        (Submodule.mem_orthogonal _ ηₚ).mp hη_mem k (Submodule.mem_sup_right hk)))
    have hχv : ⟪χ, v⟫_ℝ = q := by
      simp only [v, inner_add_right, real_inner_smul_right,
        inner_self_eq_one_of_norm_eq_one hχ_norm, inner_eq_zero_of_mem_span_sup_orthogonal hη_mem]
      ring
    have hvₚ_eq : v - q • χ = (μ₀ * α) • ηₚ := by simp [v]
    have hv_sub_mem := mem_span_sup_orthogonal_sub hχ_norm hχK hvK
    have hv_orth_Lη : ⟪L η, v⟫_ℝ = 0 := by
      have hd := inner_apply_decomp hL hχ_norm hLχ hη_mem hv_sub_mem
      rw [hχv, hvₚ_eq, real_inner_smul_right] at hd
      rw [hd]
      change -μ₀ * α * q + μ₀ * α * q = 0
      ring
    have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, inner_zero_right] at hχv; linarith
    have hLv : ⟪L v, v⟫_ℝ = -μ₀ * q * ⟪L η, η⟫_ℝ := by
      have hd := inner_apply_decomp hL hχ_norm hLχ hv_sub_mem hv_sub_mem
      rw [hχv, hvₚ_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at hd
      rw [hd]
      change -μ₀ * q * q + (μ₀ * α) * ((μ₀ * α) * q) = -μ₀ * q * ⟪L η, η⟫_ℝ
      rw [hdecomp_η]
      ring
    exact ⟨v, mem_orthogonal_sup_span_singleton hvK hv_orth_Lη, hv_ne, by
      rw [hLv]; nlinarith [mul_pos hμ₀ hq_pos]⟩

/-- **Grillakis–Shatah–Strauss Instability Witness.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` with unit
negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`) orthogonal to `K`. If `η ∈ Kᗮ`
satisfies `gssSlope L η < 0`, then there exists a nonzero vector `v ∈ (K ⊔ ℝ ∙ (L η))ᗮ` with
`⟪L v, v⟫_ℝ < 0`. -/
theorem exists_inner_lt_zero_of_gssSlope_neg
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {η : H} (hηK : η ∈ Kᗮ) (hslope : gssSlope L η < 0) :
    ∃ v ∈ (K ⊔ ℝ ∙ (L η))ᗮ, v ≠ 0 ∧ ⟪L v, v⟫_ℝ < 0 := by
  set q := ⟪L η, η⟫_ℝ
  have hq : 0 < q := by rw [gssSlope_def] at hslope; linarith
  set v := q • χ - ⟪L η, χ⟫_ℝ • η
  have hv_orth_Lη : ⟪L η, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right]
    ring
  have hχK' : χ ∈ Kᗮ := (K.mem_orthogonal χ).mpr fun k hk ↦ by rw [real_inner_comm, hχK k hk]
  have hvK : v ∈ Kᗮ := Kᗮ.sub_mem (Kᗮ.smul_mem q hχK') (Kᗮ.smul_mem _ hηK)
  have hLηχ : ⟪L η, χ⟫_ℝ = -μ₀ * ⟪χ, η⟫_ℝ := by
    rw [hL.apply_clm η χ, hLχ, real_inner_smul_right, real_inner_comm η χ]
  have hχv : ⟪χ, v⟫_ℝ = q + μ₀ * ⟪χ, η⟫_ℝ ^ 2 := by
    simp only [v, inner_sub_right, real_inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hχ_norm, hLηχ]
    ring
  have hLv : ⟪L v, v⟫_ℝ = -μ₀ * q * (q + μ₀ * ⟪χ, η⟫_ℝ ^ 2) := by
    calc
      ⟪L v, v⟫_ℝ = ⟪q • (-μ₀ • χ) - ⟪L η, χ⟫_ℝ • L η, v⟫_ℝ := by
        rw [map_sub, map_smul, map_smul, hLχ]
      _ = -μ₀ * q * ⟪χ, v⟫_ℝ - ⟪L η, χ⟫_ℝ * ⟪L η, v⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        ring
      _ = -μ₀ * q * (q + μ₀ * ⟪χ, η⟫_ℝ ^ 2) := by rw [hχv, hv_orth_Lη]; ring
  have hLv_neg : ⟪L v, v⟫_ℝ < 0 := by
    rw [hLv]
    nlinarith [mul_pos hμ₀ hq, mul_nonneg hμ₀.le (sq_nonneg ⟪χ, η⟫_ℝ)]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0] at hLv_neg; simp at hLv_neg
  exact ⟨v, mem_orthogonal_sup_span_singleton hvK hv_orth_Lη, hv_ne, hLv_neg⟩

/-- **Necessity of Positive Slope for Constrained Coercivity.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` with unit
negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`) orthogonal to `K`. If `η ∈ Kᗮ`
and `L` admits a positive lower quadratic-form bound on `(K ⊔ ℝ ∙ (L η))ᗮ`, then
`0 < gssSlope L η`. -/
theorem gssSlope_pos_of_exists_pos_lowerFormBoundOn
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {η : H} (hηK : η ∈ Kᗮ)
    (hcoer : ∃ c > 0, L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ c) :
    0 < gssSlope L η := by
  rcases hcoer with ⟨c, hc, hbound⟩
  by_contra! hnonpos
  obtain ⟨v, hv_mem, hv_ne, hv_le⟩ :=
    exists_inner_nonpos_of_gssSlope_nonpos hL hχ_norm hμ₀ hLχ hχK hηK hnonpos
  have hv_ge : c * ‖v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ :=
    (lowerFormBoundOn_iff L (K ⊔ ℝ ∙ (L η))ᗮ c).mp hbound v hv_mem
  have hv_pos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne))
  linarith

/-- **Sharp Vakhitov–Kolokolov / Grillakis–Shatah–Strauss Equivalence.**
Let `L : H →L[ℝ] H` be a symmetric bounded operator on a real inner product space `H` with unit
negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`, `0 < μ₀`) orthogonal to `K`, and positive
lower quadratic-form bound `μ > 0` on `(ℝ ∙ χ ⊔ K)ᗮ`. For any `η ∈ Kᗮ`, `L` admits a positive
lower quadratic-form bound on `(K ⊔ ℝ ∙ (L η))ᗮ` if and only if `0 < gssSlope L η`. -/
theorem exists_pos_lowerFormBoundOn_iff_gssSlope_pos
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {K : Submodule ℝ H} (hχK : ∀ k ∈ K, ⟪χ, k⟫_ℝ = 0)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ ⊔ K)ᗮ μ)
    {η : H} (hηK : η ∈ Kᗮ) :
    (∃ c > 0, L.LowerFormBoundOn (K ⊔ ℝ ∙ (L η))ᗮ c) ↔ 0 < gssSlope L η :=
  ⟨gssSlope_pos_of_exists_pos_lowerFormBoundOn hL hχ_norm hμ₀ hLχ hχK hηK,
    exists_pos_lowerFormBoundOn_of_gssSlope_pos hL hχ_norm hμ₀ hLχ hχK hμ hgap hηK⟩

/-- **Trivial-Kernel (`K = ⊥`) Vakhitov–Kolokolov Equivalence.**
If `L : H →L[ℝ] H` is symmetric with unit negative eigenvector `χ` (`‖χ‖ = 1`, `L χ = -μ₀ • χ`,
`0 < μ₀`) and positive lower quadratic-form bound `μ > 0` on `(ℝ ∙ χ)ᗮ`, then for every `η : H`,
`L` admits a positive lower form bound on `(ℝ ∙ (L η))ᗮ` if and only if `0 < gssSlope L η`. -/
theorem exists_pos_lowerFormBoundOn_span_orthogonal_iff_gssSlope_pos
    {L : H →L[ℝ] H} (hL : (L : H →ₗ[ℝ] H).IsSymmetric)
    {χ : H} (hχ_norm : ‖χ‖ = 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hLχ : L χ = -μ₀ • χ)
    {μ : ℝ} (hμ : 0 < μ) (hgap : L.LowerFormBoundOn (ℝ ∙ χ)ᗮ μ) (η : H) :
    (∃ c > 0, L.LowerFormBoundOn (ℝ ∙ (L η))ᗮ c) ↔ 0 < gssSlope L η := by
  have hχ_bot : ∀ k ∈ (⊥ : Submodule ℝ H), ⟪χ, k⟫_ℝ = 0 := fun k hk ↦ by
    rw [(Submodule.mem_bot ℝ).mp hk, inner_zero_right]
  have hgap' : L.LowerFormBoundOn (ℝ ∙ χ ⊔ ⊥)ᗮ μ := by rwa [sup_bot_eq]
  have hη_bot : η ∈ (⊥ : Submodule ℝ H)ᗮ :=
    ((⊥ : Submodule ℝ H).mem_orthogonal η).mpr fun k hk ↦ by
      rw [(Submodule.mem_bot ℝ).mp hk, inner_zero_left]
  simpa only [bot_sup_eq] using
    exists_pos_lowerFormBoundOn_iff_gssSlope_pos hL hχ_norm hμ₀ hLχ hχ_bot hμ hgap' hη_bot

end Dichotomy

/-! ### Orthogonality-defect Gårding bound and perturbation stability -/

section GardingBound

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma abs_inner_apply_le_mul_norm_mul_norm (L : H →L[ℝ] H) (x y : H) :
    |⟪L x, y⟫_ℝ| ≤ ‖L‖ * ‖x‖ * ‖y‖ :=
  calc
    |⟪L x, y⟫_ℝ| ≤ ‖L x‖ * ‖y‖ := abs_real_inner_le_norm (L x) y
    _ ≤ (‖L‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg y)
    _ = ‖L‖ * ‖x‖ * ‖y‖ := by ring

/-- **Orthogonality-Defect Gårding Bound.**
Let `L : H →L[ℝ] H` be a bounded linear operator (not necessarily symmetric), `Λ : H →L[ℝ] F` be a
continuous linear constraint operator admitting a continuous linear right inverse `R : F →L[ℝ] H`
(`Λ.comp R = id`), and assume `L.LowerFormBoundOn (ker Λ) c` with `0 < c`. Then for every `v : H`,
`(c / 2) * ‖v‖ ^ 2 - orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ`. -/
theorem inner_apply_self_ge_of_lowerFormBoundOn_ker
    {L : H →L[ℝ] H} {Λ : H →L[ℝ] F} {R : F →L[ℝ] H}
    (hR : Λ.comp R = _root_.ContinuousLinearMap.id ℝ F)
    {c : ℝ} (hc : 0 < c)
    (hcoer : L.LowerFormBoundOn (LinearMap.ker (Λ : H →ₗ[ℝ] F)) c) (v : H) :
    (c / 2) * ‖v‖ ^ 2 - orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ := by
  set z := R (Λ v)
  set w := v - z
  have hw_ker : w ∈ LinearMap.ker (Λ : H →ₗ[ℝ] F) := by
    rw [LinearMap.mem_ker]
    have hΛz : Λ z = Λ v := by
      simpa only [z, comp_apply, id_apply] using DFunLike.congr_fun hR (Λ v)
    simp [w, map_sub, hΛz]
  have hw_coer : c * ‖w‖ ^ 2 ≤ ⟪L w, w⟫_ℝ :=
    (lowerFormBoundOn_iff L (LinearMap.ker (Λ : H →ₗ[ℝ] F)) c).mp hcoer w hw_ker
  have hv_eq : v = w + z := by simp [w]
  have hexp : ⟪L v, v⟫_ℝ = ⟪L w, w⟫_ℝ + ⟪L w, z⟫_ℝ + ⟪L z, w⟫_ℝ + ⟪L z, z⟫_ℝ := by
    calc
      ⟪L v, v⟫_ℝ = ⟪L (w + z), w + z⟫_ℝ := by rw [← hv_eq]
      _ = ⟪L w, w⟫_ℝ + ⟪L w, z⟫_ℝ + ⟪L z, w⟫_ℝ + ⟪L z, z⟫_ℝ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right]
        ring
  have hcross1 := neg_le_of_abs_le (abs_inner_apply_le_mul_norm_mul_norm L w z)
  have hcross2 := neg_le_of_abs_le (abs_inner_apply_le_mul_norm_mul_norm L z w)
  have hzz : -(‖L‖ * ‖z‖ ^ 2) ≤ ⟪L z, z⟫_ℝ := by
    linarith [neg_le_of_abs_le (abs_inner_apply_le_mul_norm_mul_norm L z z),
      show ‖L‖ * ‖z‖ * ‖z‖ = ‖L‖ * ‖z‖ ^ 2 by ring]
  have hyoung : 2 * (‖L‖ * ‖w‖ * ‖z‖) ≤ (c / 4) * ‖w‖ ^ 2 + (4 * ‖L‖ ^ 2 / c) * ‖z‖ ^ 2 := by
    rw [← sub_nonneg]
    have hid : (c / 4) * ‖w‖ ^ 2 + (4 * ‖L‖ ^ 2 / c) * ‖z‖ ^ 2 - 2 * (‖L‖ * ‖w‖ * ‖z‖) =
        (c * ‖w‖ - 4 * ‖L‖ * ‖z‖) ^ 2 / (4 * c) := by field_simp [hc.ne']; ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hv_norm_le : ‖v‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg v) (by rw [hv_eq]; exact norm_add_le w z) 2
  have hwz_norm : (c / 2) * (‖w‖ + ‖z‖) ^ 2 - (3 * c / 2) * ‖z‖ ^ 2 ≤ (3 * c / 4) * ‖w‖ ^ 2 := by
    nlinarith [hc, sq_nonneg (‖w‖ - 2 * ‖z‖)]
  have hz_le : ‖z‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖Λ v‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg z) (R.le_opNorm (Λ v)) 2,
      show (‖R‖ * ‖Λ v‖) ^ 2 = ‖R‖ ^ 2 * ‖Λ v‖ ^ 2 by ring]
  have hdefect_le :
      (3 * c / 2 + ‖L‖ + 4 * ‖L‖ ^ 2 / c) * ‖z‖ ^ 2 ≤
        orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 := by
    rw [orthogonalityDefectConst_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz_le (by positivity)
  linarith [hexp, hw_coer, hcross1, hcross2, hzz, hyoung,
    mul_le_mul_of_nonneg_left hv_norm_le (show 0 ≤ c / 2 by positivity), hwz_norm, hdefect_le,
    show ‖L‖ * ‖z‖ * ‖w‖ = ‖L‖ * ‖w‖ * ‖z‖ by ring]

/-- **Perturbation Stability of Constrained Coercivity.**
If `L : H →L[ℝ] H` satisfies `L.LowerFormBoundOn (ker Λ) c` (`0 < c`) where `Λ.comp R = id`, and
`Λ' : H →L[ℝ] F` satisfies `orthogonalityDefectConst L R c * ‖Λ' - Λ‖ ^ 2 ≤ c / 4`, then `L`
remains coercive on `ker Λ'` with constant `c / 4`. -/
theorem lowerFormBoundOn_ker_of_norm_sub_le
    {L : H →L[ℝ] H} {Λ Λ' : H →L[ℝ] F} {R : F →L[ℝ] H}
    (hR : Λ.comp R = _root_.ContinuousLinearMap.id ℝ F)
    {c : ℝ} (hc : 0 < c)
    (hcoer : L.LowerFormBoundOn (LinearMap.ker (Λ : H →ₗ[ℝ] F)) c)
    (hpert : orthogonalityDefectConst L R c * ‖Λ' - Λ‖ ^ 2 ≤ c / 4) :
    L.LowerFormBoundOn (LinearMap.ker (Λ' : H →ₗ[ℝ] F)) (c / 4) := by
  rw [lowerFormBoundOn_iff]
  intro v hv
  simp only [RCLike.re_to_real]
  have hΛ'v : Λ' v = 0 := LinearMap.mem_ker.mp hv
  have hΛv_norm : ‖Λ v‖ ≤ ‖Λ' - Λ‖ * ‖v‖ := by
    have hsub : (Λ' - Λ) v = -Λ v := by simp [sub_apply, hΛ'v]
    calc
      ‖Λ v‖ = ‖-Λ v‖ := (norm_neg (Λ v)).symm
      _ = ‖(Λ' - Λ) v‖ := by rw [hsub]
      _ ≤ ‖Λ' - Λ‖ * ‖v‖ := (Λ' - Λ).le_opNorm v
  have hΛv_sq : ‖Λ v‖ ^ 2 ≤ ‖Λ' - Λ‖ ^ 2 * ‖v‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg (Λ v)) hΛv_norm 2,
      show (‖Λ' - Λ‖ * ‖v‖) ^ 2 = ‖Λ' - Λ‖ ^ 2 * ‖v‖ ^ 2 by ring]
  have hpen : orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 ≤ (c / 4) * ‖v‖ ^ 2 :=
    calc
      orthogonalityDefectConst L R c * ‖Λ v‖ ^ 2 ≤
          orthogonalityDefectConst L R c * (‖Λ' - Λ‖ ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hΛv_sq (orthogonalityDefectConst_nonneg L R hc)
      _ = (orthogonalityDefectConst L R c * ‖Λ' - Λ‖ ^ 2) * ‖v‖ ^ 2 := by ring
      _ ≤ (c / 4) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hpert (sq_nonneg ‖v‖)
  linarith [inner_apply_self_ge_of_lowerFormBoundOn_ker hR hc hcoer v, hpen]

end GardingBound

/-! ### Domain-authentic planar witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- The hyperbolic planar operator `L (x₀, x₁) = (-x₀, x₁)` on `EuclideanSpace ℝ (Fin 2)`, serving
as the canonical nontrivial model for both positive-slope coercive and negative-slope unstable
regimes of the Grillakis–Shatah–Strauss criterion. -/
noncomputable def gssPlanarModel :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  _root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    (2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.gssPlanarModel`. -/
theorem gssPlanarModel_def :
    gssPlanarModel =
      _root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rfl

/-- The planar hyperbolic model operator `gssPlanarModel` negates the first coordinate. -/
@[simp, grind =]
theorem gssPlanarModel_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gssPlanarModel x 0 = -x 0 := by
  simp only [gssPlanarModel_def, sub_apply, id_apply, smul_apply, smulRight_apply,
    PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same,
    smul_eq_mul]
  ring

/-- The planar hyperbolic model operator `gssPlanarModel` fixes the second coordinate. -/
@[simp, grind =]
theorem gssPlanarModel_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    gssPlanarModel x 1 = x 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [gssPlanarModel_def, h10]

/-- Explicit coordinate action of `gssPlanarModel` on `WithLp.toLp 2 ![x₀, x₁]`. -/
@[simp, grind =]
theorem gssPlanarModel_toLp (x₀ x₁ : ℝ) :
    gssPlanarModel (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![-x₀, x₁] := by
  ext i
  fin_cases i <;> simp

/-- The planar hyperbolic model operator `gssPlanarModel` is symmetric on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmetric_gssPlanarModel :
    (gssPlanarModel : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  intro x y
  simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, gssPlanarModel_apply_zero,
    gssPlanarModel_apply_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma gssPlanarModel_spectral_hypotheses :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      gssPlanarModel (WithLp.toLp 2 ![1, 0]) = -(1 : ℝ) • WithLp.toLp 2 ![1, 0] ∧
      gssPlanarModel.LowerFormBoundOn
        (ℝ ∙ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))ᗮ 1 := by
  set χ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖χ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [χ]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg χ])
  · ext i
    fin_cases i <;> simp [χ]
  · rw [lowerFormBoundOn_iff]
    intro w hw
    simp only [RCLike.re_to_real]
    have hw0 : w 0 = 0 := by
      simpa [χ, PiLp.inner_apply, Fin.sum_univ_two] using
        (Submodule.mem_orthogonal _ w).mp hw χ (Submodule.mem_span_singleton_self χ)
    have hnorm : ‖w‖ ^ 2 = (w 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw0]; ring
    have hform : ⟪gssPlanarModel w, w⟫_ℝ = (w 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, gssPlanarModel_apply_zero, gssPlanarModel_apply_one,
        hw0]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    linarith

/-- On `EuclideanSpace ℝ (Fin 2)`, the positive witness `η₊ = (2, 1)` has exact
Grillakis–Shatah–Strauss slope `gssSlope gssPlanarModel η₊ = 3`. -/
theorem gssPlanarModel_gssSlope_pos_witness_eq :
    gssSlope gssPlanarModel (WithLp.toLp 2 ![2, 1]) = 3 := by
  rw [gssSlope_def, gssPlanarModel_toLp, EuclideanSpace.inner_toLp_toLp]
  norm_num

private theorem lowerFormBoundOn_gssPlanarModel_pos_witness :
    gssPlanarModel.LowerFormBoundOn
      (ℝ ∙ (gssPlanarModel (WithLp.toLp 2 ![2, 1])))ᗮ (3 / 5) := by
  obtain ⟨hχ_norm, hLχ, hgap₀⟩ := gssPlanarModel_spectral_hypotheses
  set χ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hχ_bot : ∀ k ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))), ⟪χ, k⟫_ℝ = 0 := fun k hk ↦ by
    rw [(Submodule.mem_bot ℝ).mp hk, inner_zero_right]
  have hgap : gssPlanarModel.LowerFormBoundOn (ℝ ∙ χ ⊔ ⊥)ᗮ 1 := by rwa [sup_bot_eq]
  have hη_bot : η ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))ᗮ :=
    ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).mem_orthogonal η).mpr fun k hk ↦ by
      rw [(Submodule.mem_bot ℝ).mp hk, inner_zero_left]
  have hslope_eq : gssSlope gssPlanarModel η = 3 := gssPlanarModel_gssSlope_pos_witness_eq
  have hsharp := lowerFormBoundOn_of_gssSlope_pos_sharp
    isSymmetric_gssPlanarModel hχ_norm zero_lt_one hLχ hχ_bot zero_lt_one hgap hη_bot
    (by linarith)
  rw [bot_sup_eq] at hsharp
  have hχη : ⟪χ, η⟫_ℝ = 2 := by
    simp only [χ, η]; rw [EuclideanSpace.inner_toLp_toLp]; norm_num
  have hsub2 : η - (2 : ℝ) • χ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [χ, η]
  have hconst :
      (1 * 1 * gssSlope gssPlanarModel η) /
          (1 ^ 2 * ⟪χ, η⟫_ℝ ^ 2 +
            1 * ⟪gssPlanarModel (η - ⟪χ, η⟫_ℝ • χ), η - ⟪χ, η⟫_ℝ • χ⟫_ℝ) = 3 / 5 := by
    rw [hslope_eq, hχη, hsub2, gssPlanarModel_toLp, EuclideanSpace.inner_toLp_toLp]
    norm_num
  rwa [hconst] at hsharp

private theorem exists_pos_lowerFormBoundOn_gssPlanarModel_pos_witness :
    0 < gssSlope gssPlanarModel (WithLp.toLp 2 ![2, 1]) ∧
      ∃ c > 0,
        gssPlanarModel.LowerFormBoundOn
          (ℝ ∙ (gssPlanarModel (WithLp.toLp 2 ![2, 1])))ᗮ c := by
  have hslope : 0 < gssSlope gssPlanarModel (WithLp.toLp 2 ![2, 1]) := by
    rw [gssPlanarModel_gssSlope_pos_witness_eq]
    norm_num
  exact ⟨hslope, 3 / 5, by norm_num, lowerFormBoundOn_gssPlanarModel_pos_witness⟩

/-- On `EuclideanSpace ℝ (Fin 2)`, the negative witness `η₋ = (1, 2)` has exact
Grillakis–Shatah–Strauss slope `gssSlope gssPlanarModel η₋ = -3`. -/
theorem gssPlanarModel_gssSlope_neg_witness_eq :
    gssSlope gssPlanarModel (WithLp.toLp 2 ![1, 2]) = -3 := by
  rw [gssSlope_def, gssPlanarModel_toLp, EuclideanSpace.inner_toLp_toLp]
  norm_num

/-- **Explicit Instability Vector for the Negative Planar Witness (`η₋ = (1, 2)`).**
On `EuclideanSpace ℝ (Fin 2)`, the nonzero vector `v₋ = WithLp.toLp 2 ![2, 1]` lies in
`(ℝ ∙ (gssPlanarModel (WithLp.toLp 2 ![1, 2])))ᗮ` and satisfies
`⟪gssPlanarModel v₋, v₋⟫_ℝ = -3`. -/
theorem gssPlanarModel_neg_witness_explicit :
    WithLp.toLp 2 ![2, 1] ∈ (ℝ ∙ (gssPlanarModel (WithLp.toLp 2 ![1, 2])))ᗮ ∧
      (WithLp.toLp 2 ![2, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      ⟪gssPlanarModel (WithLp.toLp 2 ![2, 1]), WithLp.toLp 2 ![2, 1]⟫_ℝ = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rw [real_inner_smul_left, gssPlanarModel_toLp, EuclideanSpace.inner_toLp_toLp]
    norm_num
  · intro h0
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp at h1
  · rw [gssPlanarModel_toLp, EuclideanSpace.inner_toLp_toLp]
    norm_num

private theorem not_exists_pos_lowerFormBoundOn_gssPlanarModel_neg_witness :
    gssSlope gssPlanarModel (WithLp.toLp 2 ![1, 2]) < 0 ∧
      ¬ ∃ c > 0,
        gssPlanarModel.LowerFormBoundOn
          (ℝ ∙ (gssPlanarModel (WithLp.toLp 2 ![1, 2])))ᗮ c := by
  obtain ⟨hχ_norm, hLχ, hgap⟩ := gssPlanarModel_spectral_hypotheses
  have hslope : gssSlope gssPlanarModel (WithLp.toLp 2 ![1, 2]) < 0 := by
    rw [gssPlanarModel_gssSlope_neg_witness_eq]
    norm_num
  refine ⟨hslope, ?_⟩
  rw [exists_pos_lowerFormBoundOn_span_orthogonal_iff_gssSlope_pos
    isSymmetric_gssPlanarModel hχ_norm zero_lt_one hLχ zero_lt_one hgap]
  linarith

end PlanarWitnesses

end PaperLib.ContinuousLinearMap
