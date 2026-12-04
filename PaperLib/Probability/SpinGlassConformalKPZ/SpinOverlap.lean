module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Replica Overlaps, Spherical Ultrametricity, and Ghirlanda–Guerra Identities

This module develops the geometric and probabilistic theory of replica overlaps, spherical overlap
ultrametricity, and Ghirlanda–Guerra replica identities:

1. **Normalized site overlaps** (`ProbabilityTheory.siteOverlap`): bilinear site average over
   `s : Finset ι`, Cauchy–Schwarz inequality, `[-1, 1]` bounds, and `±1` self-overlap criterion.
2. **Replica overlap Gram matrices** (`ProbabilityTheory.replicaOverlapMatrix`): Hilbert-space
   overlap kernel `Q_σ(a, b) = ⟪σ a, σ b⟫_ℝ` (`Matrix.gram ℝ σ`), symmetry, quadratic-form norm
   identity, positive semidefiniteness, linear-independence positivity, and Cauchy–Schwarz bounds.
3. **Overlap ultrametricity** (`ProbabilityTheory.IsOverlapUltrametric`): min-inequality
   `min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ`, isometric/scaling invariance, spherical polarization,
   equivalence with `IsUltrametricDist` on constant-radius spheres, absence of scalene overlap
   triangles, and separating orthonormal witnesses on `EuclideanSpace ℝ (Fin 2)`.
4. **Ghirlanda–Guerra replica arrays** (`ProbabilityTheory.SatisfiesGhirlandaGuerraAt`,
   `ProbabilityTheory.IsGhirlandaGuerraArray`): replica-exchange identities, marginal stationarity,
   order-2 product identity, Talagrand's half-variance identity and nonnegativity, order-3 cubic
   moment formula, and constant versus independent fair-spin witnesses on `Bool × Bool × Bool`.

## Main declarations

* `ProbabilityTheory.siteOverlap`: normalized site overlap `(s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * τ i`.
* `ProbabilityTheory.siteOverlap_mem_Icc`, `ProbabilityTheory.siteOverlap_self_eq_one`,
  `ProbabilityTheory.siteOverlap_self_eq_one_iff_of_mem_Icc`: `[-1, 1]` bounds and `±1`
  self-overlap characterization.
* `ProbabilityTheory.replicaOverlapMatrix`: replica Gram matrix `Matrix.of fun a b ↦ ⟪σ a, σ b⟫_ℝ`.
* `ProbabilityTheory.sum_mul_replicaOverlapMatrix_eq_norm_sum_sq`,
  `ProbabilityTheory.posSemidef_replicaOverlapMatrix`,
  `ProbabilityTheory.abs_replicaOverlapMatrix_apply_le`: quadratic-form identity, positive
  semidefiniteness, and Cauchy–Schwarz inequality.
* `ProbabilityTheory.IsOverlapUltrametric`: Hilbert-space overlap ultrametricity predicate.
* `ProbabilityTheory.norm_sub_sq_eq_two_mul_sub_inner`,
  `ProbabilityTheory.min_inner_le_iff_norm_sub_le_max`,
  `ProbabilityTheory.isOverlapUltrametric_iff_isUltrametricDist`: spherical polarization and
  equivalence with `IsUltrametricDist`.
* `ProbabilityTheory.IsOverlapUltrametric.inner_eq_min_of_ne`,
  `ProbabilityTheory.IsOverlapUltrametric.isosceles_trichotomy`: absence of scalene overlap
  triangles.
* `ProbabilityTheory.exists_nontrivial_isOverlapUltrametric`,
  `ProbabilityTheory.exists_not_isOverlapUltrametric`: separating witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
* `ProbabilityTheory.SatisfiesGhirlandaGuerraAt`, `ProbabilityTheory.IsGhirlandaGuerraArray`:
  order-`n` and full Ghirlanda–Guerra replica identities.
* `ProbabilityTheory.integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two`,
  `ProbabilityTheory.covariance_overlap_eq_half_variance`,
  `ProbabilityTheory.covariance_overlap_nonneg`,
  `ProbabilityTheory.integral_triple_mul_overlap_of_satisfiesGhirlandaGuerraAt_two_three`:
  order-2 product, Talagrand positivity, and order-3 cubic moment identities.
* `ProbabilityTheory.isGhirlandaGuerraArray_const`,
  `ProbabilityTheory.not_satisfiesGhirlandaGuerraAt_indepFairSpin_two`,
  `ProbabilityTheory.not_isGhirlandaGuerraArray_indepFairSpin`: positive constant-array and
  negative independent-fair-spin realizations.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise

namespace ProbabilityTheory

/-! ### Normalized site overlaps -/

section SiteOverlap
variable {ι : Type*}

/-- The normalized site overlap `(s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * τ i` of two real-valued spin
configurations `σ, τ : ι → ℝ` over a finite site set `s : Finset ι` (equal to `0` when `s = ∅`). -/
noncomputable def siteOverlap (s : Finset ι) (σ τ : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * τ i

/-- Definitional expansion of `siteOverlap`. -/
theorem siteOverlap_def (s : Finset ι) (σ τ : ι → ℝ) :
    siteOverlap s σ τ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * τ i := rfl

/-- Over the empty site set, the normalized site overlap vanishes. -/
@[simp, grind =]
theorem siteOverlap_empty (σ τ : ι → ℝ) : siteOverlap (∅ : Finset ι) σ τ = 0 := by
  simp [siteOverlap]

/-- Normalized site overlap with the zero left configuration vanishes. -/
@[simp, grind =]
theorem siteOverlap_zero_left (s : Finset ι) (τ : ι → ℝ) : siteOverlap s 0 τ = 0 := by
  simp [siteOverlap]

/-- Normalized site overlap with the zero right configuration vanishes. -/
@[simp, grind =]
theorem siteOverlap_zero_right (s : Finset ι) (σ : ι → ℝ) : siteOverlap s σ 0 = 0 := by
  simp [siteOverlap]

/-- Symmetry of the normalized site overlap in its two configuration arguments. -/
theorem siteOverlap_comm (s : Finset ι) (σ τ : ι → ℝ) :
    siteOverlap s σ τ = siteOverlap s τ σ := by
  simp_rw [siteOverlap, mul_comm (σ _)]

/-- Over a singleton site `{i}`, the normalized site overlap equals `σ i * τ i`. -/
@[simp, grind =]
theorem siteOverlap_singleton (i : ι) (σ τ : ι → ℝ) :
    siteOverlap {i} σ τ = σ i * τ i := by simp [siteOverlap]

/-- Negating the left configuration negates `siteOverlap`. -/
@[simp, grind =]
theorem siteOverlap_neg_left (s : Finset ι) (σ τ : ι → ℝ) :
    siteOverlap s (-σ) τ = -siteOverlap s σ τ := by
  simp_rw [siteOverlap, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Negating the right configuration negates `siteOverlap`. -/
@[simp, grind =]
theorem siteOverlap_neg_right (s : Finset ι) (σ τ : ι → ℝ) :
    siteOverlap s σ (-τ) = -siteOverlap s σ τ := by
  simp_rw [siteOverlap, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_neg]

/-- Additivity of `siteOverlap` in its left configuration argument. -/
theorem siteOverlap_add_left (s : Finset ι) (σ₁ σ₂ τ : ι → ℝ) :
    siteOverlap s (σ₁ + σ₂) τ = siteOverlap s σ₁ τ + siteOverlap s σ₂ τ := by
  simp_rw [siteOverlap, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Additivity of `siteOverlap` in its right configuration argument. -/
theorem siteOverlap_add_right (s : Finset ι) (σ τ₁ τ₂ : ι → ℝ) :
    siteOverlap s σ (τ₁ + τ₂) = siteOverlap s σ τ₁ + siteOverlap s σ τ₂ := by
  simp_rw [siteOverlap, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `siteOverlap` in its left configuration argument. -/
@[simp, grind =]
theorem siteOverlap_smul_left (s : Finset ι) (c : ℝ) (σ τ : ι → ℝ) :
    siteOverlap s (c • σ) τ = c * siteOverlap s σ τ := by
  simp_rw [siteOverlap, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Scalar homogeneity of `siteOverlap` in its right configuration argument. -/
@[simp, grind =]
theorem siteOverlap_smul_right (s : Finset ι) (c : ℝ) (σ τ : ι → ℝ) :
    siteOverlap s σ (c • τ) = c * siteOverlap s σ τ := by
  rw [siteOverlap_comm, siteOverlap_smul_left, siteOverlap_comm]

/-- Site overlap depends only on the values of `σ` and `τ` on `s`. -/
theorem siteOverlap_congr {s : Finset ι} {σ₁ σ₂ τ₁ τ₂ : ι → ℝ}
    (hσ : ∀ i ∈ s, σ₁ i = σ₂ i) (hτ : ∀ i ∈ s, τ₁ i = τ₂ i) :
    siteOverlap s σ₁ τ₁ = siteOverlap s σ₂ τ₂ :=
  congrArg ((s.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i hi ↦ by rw [hσ i hi, hτ i hi])

/-- Self-overlap `siteOverlap s σ σ` is nonnegative for every `s` and `σ`. -/
theorem siteOverlap_self_nonneg (s : Finset ι) (σ : ι → ℝ) :
    0 ≤ siteOverlap s σ σ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (σ i))

/-- Cauchy–Schwarz inequality for normalized site overlaps:
`(siteOverlap s σ τ) ^ 2 ≤ siteOverlap s σ σ * siteOverlap s τ τ`. -/
theorem sq_siteOverlap_le_mul (s : Finset ι) (σ τ : ι → ℝ) :
    siteOverlap s σ τ ^ 2 ≤ siteOverlap s σ σ * siteOverlap s τ τ := by
  have hcs := mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq s σ τ)
    (sq_nonneg ((s.card : ℝ)⁻¹))
  simp_rw [siteOverlap, sq (σ _), sq (τ _)] at hcs ⊢
  linarith [show ((s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * τ i) ^ 2 =
      ((s.card : ℝ)⁻¹) ^ 2 * (∑ i ∈ s, σ i * τ i) ^ 2 by ring,
    show ((s.card : ℝ)⁻¹ * ∑ i ∈ s, σ i * σ i) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, τ i * τ i) =
      ((s.card : ℝ)⁻¹) ^ 2 * ((∑ i ∈ s, σ i * σ i) * ∑ i ∈ s, τ i * τ i) by ring]

/-- If `σ` and `τ` take values in `[-1, 1]` on `s`, then `siteOverlap s σ τ ∈ [-1, 1]`. -/
theorem siteOverlap_mem_Icc {s : Finset ι} {σ τ : ι → ℝ}
    (hσ : ∀ i ∈ s, σ i ∈ Set.Icc (-1 : ℝ) 1) (hτ : ∀ i ∈ s, τ i ∈ Set.Icc (-1 : ℝ) 1) :
    siteOverlap s σ τ ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hprod : ∀ i ∈ s, σ i * τ i ∈ Set.Icc (-1 : ℝ) 1 := fun i hi ↦ by
      have h1 : |σ i| ≤ 1 := abs_le.mpr (hσ i hi)
      have h2 : |τ i| ≤ 1 := abs_le.mpr (hτ i hi)
      exact abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg (σ i), abs_nonneg (τ i)])
    have hlow : (s.card : ℝ) * (-1) ≤ ∑ i ∈ s, σ i * τ i := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦ (hprod i hi).1
    have hhigh : ∑ i ∈ s, σ i * τ i ≤ (s.card : ℝ) * 1 := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦ (hprod i hi).2
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel_left₀ hpos.ne'] at h
    · have h := mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel_left₀ hpos.ne'] at h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, siteOverlap_empty]
    exact ⟨by norm_num, by norm_num⟩

/-- On a nonempty finite set `s`, any Ising spin configuration `σ` taking values in `{1, -1}` on
`s` has unit self-overlap `siteOverlap s σ σ = 1`. -/
theorem siteOverlap_self_eq_one {s : Finset ι} {σ : ι → ℝ}
    (hs : s.Nonempty) (hσ : ∀ i ∈ s, σ i = 1 ∨ σ i = -1) :
    siteOverlap s σ σ = 1 := by
  have hsq : ∀ i ∈ s, σ i * σ i = 1 := fun i hi ↦ by rcases hσ i hi with h | h <;> simp [h]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [siteOverlap, Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hcard]

/-- On a nonempty finite set `s`, a configuration `σ` bounded in `[-1, 1]` on `s` has unit
self-overlap `siteOverlap s σ σ = 1` if and only if `σ i ∈ {1, -1}` for all `i ∈ s`. -/
theorem siteOverlap_self_eq_one_iff_of_mem_Icc {s : Finset ι} {σ : ι → ℝ}
    (hs : s.Nonempty) (hσ : ∀ i ∈ s, σ i ∈ Set.Icc (-1 : ℝ) 1) :
    siteOverlap s σ σ = 1 ↔ ∀ i ∈ s, σ i = 1 ∨ σ i = -1 := by
  refine ⟨fun hone i hi ↦ ?_, siteOverlap_self_eq_one hs⟩
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hsum : ∑ j ∈ s, σ j * σ j = s.card := by
    simpa [siteOverlap, mul_inv_cancel_left₀ hcard] using congrArg ((s.card : ℝ) * ·) hone
  have hnonneg : ∀ j ∈ s, 0 ≤ 1 - σ j * σ j := fun j hj ↦ by
    obtain ⟨hlo, hhi⟩ := hσ j hj; nlinarith
  have hdiff : ∑ j ∈ s, (1 - σ j * σ j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i hi
  exact sq_eq_one_iff.mp (by linarith [sq (σ i)])

end SiteOverlap

/-! ### Replica overlap Gram matrices -/

section ReplicaOverlapMatrix
variable {A B H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The replica overlap (Gram) matrix `Q_σ(a, b) = ⟪σ a, σ b⟫_ℝ` of an indexed family `σ : A → H`
in a real inner product space `H`. -/
def replicaOverlapMatrix (σ : A → H) : Matrix A A ℝ :=
  Matrix.of fun a b ↦ ⟪σ a, σ b⟫_ℝ

/-- Definitional expansion of `replicaOverlapMatrix`. -/
theorem replicaOverlapMatrix_def (σ : A → H) :
    replicaOverlapMatrix σ = Matrix.of fun a b ↦ ⟪σ a, σ b⟫_ℝ := rfl

/-- Entry evaluation formula for `replicaOverlapMatrix`. -/
@[simp, grind =]
theorem replicaOverlapMatrix_apply (σ : A → H) (a b : A) :
    replicaOverlapMatrix σ a b = ⟪σ a, σ b⟫_ℝ := rfl

/-- Direct identification of `replicaOverlapMatrix σ` with Mathlib's `Matrix.gram ℝ σ`. -/
theorem replicaOverlapMatrix_eq_gram (σ : A → H) :
    replicaOverlapMatrix σ = Matrix.gram ℝ σ := rfl

/-- The replica overlap matrix of the zero family vanishes. -/
@[simp, grind =]
theorem replicaOverlapMatrix_zero : replicaOverlapMatrix (0 : A → H) = 0 := by ext a b; simp

/-- Reindexing replicas commutes with forming the replica overlap matrix. -/
theorem replicaOverlapMatrix_submatrix (σ : A → H) (f : B → A) :
    (replicaOverlapMatrix σ).submatrix f f = replicaOverlapMatrix (σ ∘ f) := rfl

/-- Symmetry of replica overlap entries `Q_σ(a, b) = Q_σ(b, a)`. -/
theorem replicaOverlapMatrix_comm (σ : A → H) (a b : A) :
    replicaOverlapMatrix σ a b = replicaOverlapMatrix σ b a :=
  real_inner_comm (σ b) (σ a)

/-- Diagonal entries of `replicaOverlapMatrix σ` equal squared Hilbert norms `‖σ a‖ ^ 2`. -/
theorem replicaOverlapMatrix_diag (σ : A → H) (a : A) :
    replicaOverlapMatrix σ a a = ‖σ a‖ ^ 2 :=
  real_inner_self_eq_norm_sq (σ a)

/-- The replica overlap matrix `Q_σ` is symmetric. -/
theorem isSymm_replicaOverlapMatrix (σ : A → H) : (replicaOverlapMatrix σ).IsSymm :=
  Matrix.ext fun a b ↦ real_inner_comm (σ a) (σ b)

/-- The replica overlap matrix `Q_σ` is Hermitian. -/
theorem isHermitian_replicaOverlapMatrix (σ : A → H) : (replicaOverlapMatrix σ).IsHermitian :=
  Matrix.isHermitian_gram ℝ σ

/-- Finite-subset quadratic-form identity for `replicaOverlapMatrix`:
`∑ a ∈ s, ∑ b ∈ s, c a * c b * Q_σ(a, b) = ‖∑ a ∈ s, c a • σ a‖ ^ 2`. -/
theorem sum_finset_mul_replicaOverlapMatrix_eq_norm_sum_sq
    (s : Finset A) (σ : A → H) (c : A → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, c a * c b * replicaOverlapMatrix σ a b = ‖∑ a ∈ s, c a • σ a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, replicaOverlapMatrix_apply, mul_assoc]

/-- Quadratic-form identity for `replicaOverlapMatrix` over a finite index type `A`:
`∑ a, ∑ b, c a * c b * Q_σ(a, b) = ‖∑ a, c a • σ a‖ ^ 2`. -/
theorem sum_mul_replicaOverlapMatrix_eq_norm_sum_sq [Fintype A] (σ : A → H) (c : A → ℝ) :
    ∑ a, ∑ b, c a * c b * replicaOverlapMatrix σ a b = ‖∑ a, c a • σ a‖ ^ 2 :=
  sum_finset_mul_replicaOverlapMatrix_eq_norm_sum_sq Finset.univ σ c

/-- Quadratic forms of `replicaOverlapMatrix σ` are nonnegative. -/
theorem sum_mul_replicaOverlapMatrix_nonneg [Fintype A] (σ : A → H) (c : A → ℝ) :
    0 ≤ ∑ a, ∑ b, c a * c b * replicaOverlapMatrix σ a b := by
  rw [sum_mul_replicaOverlapMatrix_eq_norm_sum_sq]; exact sq_nonneg _

/-- Every replica overlap matrix `replicaOverlapMatrix σ` (over any index type `A`, finite or
infinite) is positive semidefinite. -/
theorem posSemidef_replicaOverlapMatrix (σ : A → H) :
    (replicaOverlapMatrix σ).PosSemidef := by
  refine ⟨isHermitian_replicaOverlapMatrix σ, fun c ↦ ?_⟩
  have hq := sum_finset_mul_replicaOverlapMatrix_eq_norm_sum_sq c.support σ c
  have hrew :
      (c.sum fun a ca ↦ c.sum fun b cb ↦ star ca * replicaOverlapMatrix σ a b * cb) =
        ∑ a ∈ c.support, ∑ b ∈ c.support, c a * c b * replicaOverlapMatrix σ a b := by
    simp only [Finsupp.sum, star_trivial]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrew, hq]; exact sq_nonneg _

/-- Cauchy–Schwarz bound for entries of the replica overlap matrix:
`|Q_σ(a, b)| ≤ ‖σ a‖ * ‖σ b‖`. -/
theorem abs_replicaOverlapMatrix_apply_le (σ : A → H) (a b : A) :
    |replicaOverlapMatrix σ a b| ≤ ‖σ a‖ * ‖σ b‖ :=
  abs_real_inner_le_norm (σ a) (σ b)

end ReplicaOverlapMatrix

section ReplicaOverlapPosDef
variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Over a finite replica index type `A` in a normed real inner product space `H`, the replica
overlap matrix `replicaOverlapMatrix σ` is positive definite if and only if `σ` is linearly
independent over `ℝ`. -/
theorem posDef_replicaOverlapMatrix_iff_linearIndependent [Finite A] {σ : A → H} :
    (replicaOverlapMatrix σ).PosDef ↔ LinearIndependent ℝ σ :=
  Matrix.posDef_gram_iff_linearIndependent

end ReplicaOverlapPosDef

/-! ### Overlap ultrametricity, spherical equivalence, and isosceles triples -/

section OverlapUltrametric
variable {H H' : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeminormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- A subset `S` of a real inner product space `H` satisfies overlap ultrametricity if
`min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ` for all `x, y, z ∈ S`. -/
def IsOverlapUltrametric (S : Set H) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ

/-- Definitional equality for `IsOverlapUltrametric`. -/
theorem isOverlapUltrametric_def (S : Set H) :
    IsOverlapUltrametric S =
      (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ) := rfl

/-- Characterization of `IsOverlapUltrametric` by the pairwise inner-product min-inequality. -/
@[simp, grind =]
theorem isOverlapUltrametric_iff {S : Set H} :
    IsOverlapUltrametric S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ := Iff.rfl

/-- The empty set satisfies overlap ultrametricity. -/
theorem isOverlapUltrametric_empty : IsOverlapUltrametric (∅ : Set H) := fun _ hx ↦ False.elim hx

/-- Every singleton `{x}` satisfies overlap ultrametricity. -/
theorem isOverlapUltrametric_singleton (x : H) : IsOverlapUltrametric ({x} : Set H) := by
  rintro a rfl b rfl c rfl; exact min_le_left _ _

/-- Overlap ultrametricity is hereditary with respect to subset inclusion. -/
theorem IsOverlapUltrametric.mono {S T : Set H} (hT : IsOverlapUltrametric T) (hST : S ⊆ T) :
    IsOverlapUltrametric S :=
  fun _ hx _ hy _ hz ↦ hT (hST hx) (hST hy) (hST hz)

/-- Linear isometries preserve and reflect overlap ultrametricity. -/
theorem isOverlapUltrametric_image_linearIsometry_iff (L : H →ₗᵢ[ℝ] H') {S : Set H} :
    IsOverlapUltrametric (L '' S) ↔ IsOverlapUltrametric S := by
  refine ⟨fun hL x hx y hy z hz ↦ ?_, ?_⟩
  · simpa [L.inner_map_map] using
      hL (Set.mem_image_of_mem L hx) (Set.mem_image_of_mem L hy) (Set.mem_image_of_mem L hz)
  · rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simpa [L.inner_map_map] using hS hx hy hz

/-- Pointwise negation preserves and reflects overlap ultrametricity. -/
theorem isOverlapUltrametric_neg_iff {S : Set H} :
    IsOverlapUltrametric (-S) ↔ IsOverlapUltrametric S := by
  have himg : (-S : Set H) = (LinearIsometryEquiv.neg ℝ).toLinearIsometry '' S := by ext x; simp
  rw [himg, isOverlapUltrametric_image_linearIsometry_iff]

/-- Nonzero scalar multiplication preserves and reflects overlap ultrametricity. -/
theorem isOverlapUltrametric_smul_iff {c : ℝ} (hc : c ≠ 0) {S : Set H} :
    IsOverlapUltrametric (c • S) ↔ IsOverlapUltrametric S := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨fun hcS x hx y hy z hz ↦ ?_, ?_⟩
  · have h := hcS (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy) (Set.smul_mem_smul_set hz)
    simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      ← mul_min_of_nonneg _ _ hc2.le] at h
    exact le_of_mul_le_mul_left h hc2
  · rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      ← mul_min_of_nonneg _ _ hc2.le]
    exact mul_le_mul_of_nonneg_left (hS hx hy hz) hc2.le

/-- Any two vectors `x, y` of equal norm form an overlap-ultrametric pair `{x, y}`. -/
theorem isOverlapUltrametric_pair_of_norm_eq {x y : H} (hxy : ‖x‖ = ‖y‖) :
    IsOverlapUltrametric ({x, y} : Set H) := by
  intro a ha b hb c hc
  have hcs := real_inner_le_norm x y
  have hx : ⟪x, y⟫_ℝ ≤ ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, sq]; linarith [show ‖x‖ * ‖x‖ = ‖x‖ * ‖y‖ by rw [hxy]]
  have hy : ⟪y, x⟫_ℝ ≤ ⟪y, y⟫_ℝ := by
    rw [real_inner_comm, real_inner_self_eq_norm_sq, sq]
    linarith [show ‖y‖ * ‖y‖ = ‖x‖ * ‖y‖ by rw [hxy]]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ
  · exact min_le_right ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ
  · exact (min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ).trans hx
  · exact min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ
  · exact min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ
  · exact (min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ).trans hy
  · exact min_le_right ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ
  · exact min_le_left ⟪_, _⟫_ℝ ⟪_, _⟫_ℝ

/-- Spherical polarization identity: for `x, y ∈ H` of equal squared norm `r`,
`‖x - y‖ ^ 2 = 2 * (r - ⟪x, y⟫_ℝ)`. -/
theorem norm_sub_sq_eq_two_mul_sub_inner {x y : H} {r : ℝ}
    (hx : ‖x‖ ^ 2 = r) (hy : ‖y‖ ^ 2 = r) :
    ‖x - y‖ ^ 2 = 2 * (r - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, hx, hy]; ring

/-- Pointwise spherical equivalence between the overlap min-inequality and the Hilbert-norm
ultrametric max-inequality for triples of equal squared norm `r`. -/
theorem min_inner_le_iff_norm_sub_le_max {x y z : H} {r : ℝ}
    (hx : ‖x‖ ^ 2 = r) (hy : ‖y‖ ^ 2 = r) (hz : ‖z‖ ^ 2 = r) :
    min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ ≤ ⟪x, z⟫_ℝ ↔ ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have hmax_nonneg : 0 ≤ max ‖x - y‖ ‖y - z‖ := le_max_of_le_left (norm_nonneg _)
  have hmax_sq : (max ‖x - y‖ ‖y - z‖) ^ 2 = max (‖x - y‖ ^ 2) (‖y - z‖ ^ 2) := by
    rcases le_total ‖x - y‖ ‖y - z‖ with h | h
    · rw [max_eq_right h, max_eq_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)]
    · rw [max_eq_left h, max_eq_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)]
  rw [← sq_le_sq₀ (norm_nonneg _) hmax_nonneg, hmax_sq,
    norm_sub_sq_eq_two_mul_sub_inner hx hz, norm_sub_sq_eq_two_mul_sub_inner hx hy,
    norm_sub_sq_eq_two_mul_sub_inner hy hz, le_max_iff, min_le_iff]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- On a subset `S ⊆ H` of constant squared norm `r`, overlap ultrametricity is equivalent to
Mathlib's `IsUltrametricDist S` for the induced Hilbert-norm metric. -/
theorem isOverlapUltrametric_iff_isUltrametricDist {S : Set H} {r : ℝ}
    (hS : ∀ x ∈ S, ‖x‖ ^ 2 = r) :
    IsOverlapUltrametric S ↔ IsUltrametricDist S := by
  refine ⟨fun hover ↦ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ↦ ?_⟩, fun hultra x hx y hy z hz ↦ ?_⟩
  · simpa only [Subtype.dist_eq, dist_eq_norm] using
      (min_inner_le_iff_norm_sub_le_max (hS x hx) (hS y hy) (hS z hz)).mp (hover hx hy hz)
  · have htri := @IsUltrametricDist.dist_triangle_max S _ hultra ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    simp only [Subtype.dist_eq, dist_eq_norm] at htri
    exact (min_inner_le_iff_norm_sub_le_max (hS x hx) (hS y hy) (hS z hz)).mpr htri

/-- Absence of scalene overlap triangles: in an overlap-ultrametric set `S`, if
`⟪x, y⟫_ℝ ≠ ⟪y, z⟫_ℝ` for `x, y, z ∈ S`, then `⟪x, z⟫_ℝ = min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ`. -/
theorem IsOverlapUltrametric.inner_eq_min_of_ne {S : Set H} (hS : IsOverlapUltrametric S)
    {x y z : H} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hne : ⟪x, y⟫_ℝ ≠ ⟪y, z⟫_ℝ) :
    ⟪x, z⟫_ℝ = min ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ := by
  refine le_antisymm ?_ (hS hx hy hz)
  rcases hne.lt_or_gt with hlt | hgt
  · rw [min_eq_left hlt.le]
    have hperm := min_le_iff.mp (hS hx hz hy)
    rw [real_inner_comm y z] at hperm
    exact hperm.resolve_right (not_le_of_gt hlt)
  · rw [min_eq_right hgt.le]
    have hperm := min_le_iff.mp (hS hy hx hz)
    rw [real_inner_comm x y] at hperm
    exact hperm.resolve_left (not_le_of_gt hgt)

/-- Isosceles trichotomy for overlap-ultrametric sets: among the three pairwise overlaps of any
triple `x, y, z ∈ S`, the two smallest coincide and do not exceed the third. -/
theorem IsOverlapUltrametric.isosceles_trichotomy {S : Set H} (hS : IsOverlapUltrametric S)
    {x y z : H} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    (⟪x, y⟫_ℝ = ⟪y, z⟫_ℝ ∧ ⟪x, y⟫_ℝ ≤ ⟪x, z⟫_ℝ) ∨
      (⟪x, z⟫_ℝ = ⟪x, y⟫_ℝ ∧ ⟪x, z⟫_ℝ ≤ ⟪y, z⟫_ℝ) ∨
      (⟪x, z⟫_ℝ = ⟪y, z⟫_ℝ ∧ ⟪x, z⟫_ℝ ≤ ⟪x, y⟫_ℝ) := by
  by_cases hxy : ⟪x, y⟫_ℝ = ⟪y, z⟫_ℝ
  · exact Or.inl ⟨hxy, by simpa [hxy] using hS hx hy hz⟩
  · have hmin := hS.inner_eq_min_of_ne hx hy hz hxy
    rcases le_total ⟪x, y⟫_ℝ ⟪y, z⟫_ℝ with hle | hle
    · rw [min_eq_left hle] at hmin; exact Or.inr (Or.inl ⟨hmin, hmin ▸ hle⟩)
    · rw [min_eq_right hle] at hmin; exact Or.inr (Or.inr ⟨hmin, hmin ▸ hle⟩)

/-- Any orthonormal pair `{v 0, v 1}` in a real inner product space satisfies overlap
ultrametricity. -/
theorem isOverlapUltrametric_pair_of_orthonormal {v : Fin 2 → H} (hv : Orthonormal ℝ v) :
    IsOverlapUltrametric ({v 0, v 1} : Set H) :=
  isOverlapUltrametric_pair_of_norm_eq ((hv.1 0).trans (hv.1 1).symm)

/-- For any orthonormal pair `v : Fin 2 → H`, adjoining `-v 0` produces a three-point unit-sphere
subset `{v 0, v 1, -v 0}` that violates overlap ultrametricity. -/
theorem not_isOverlapUltrametric_insert_neg_of_orthonormal {v : Fin 2 → H}
    (hv : Orthonormal ℝ v) :
    ¬ IsOverlapUltrametric ({v 0, v 1, -v 0} : Set H) := by
  intro hS
  have h01 : ⟪v 0, v 1⟫_ℝ = 0 := hv.2 (by decide)
  have h10 : ⟪v 1, -v 0⟫_ℝ = 0 := by rw [inner_neg_right, real_inner_comm, h01, neg_zero]
  have h00 : ⟪v 0, -v 0⟫_ℝ = -1 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hv.1 0, one_pow]
  have hineq := hS (by simp : v 0 ∈ ({v 0, v 1, -v 0} : Set H))
    (by simp : v 1 ∈ ({v 0, v 1, -v 0} : Set H))
    (by simp : -v 0 ∈ ({v 0, v 1, -v 0} : Set H))
  rw [h01, h10, h00, min_self] at hineq; linarith

end OverlapUltrametric

section EuclideanWitnesses

private theorem orthonormal_stdPair_fin_two :
    Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
  ⟨fun i ↦ by simp [PiLp.norm_single], fun {i j} hij ↦ by
    simp [EuclideanSpace.inner_single_left, hij]⟩

private theorem stdBasis_zero_ne_one_fin_two :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  intro h
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 :=
    orthonormal_stdPair_fin_two.2 (by decide)
  rw [← h, real_inner_self_eq_norm_sq, orthonormal_stdPair_fin_two.1 0] at h0; norm_num at h0

/-- Positive `[Nontrivial]` unit-sphere witness for `IsOverlapUltrametric` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isOverlapUltrametric :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      S.Nontrivial ∧ (∀ x ∈ S, ‖x‖ = 1) ∧ IsOverlapUltrametric S := by
  refine ⟨{EuclideanSpace.single 0 1, EuclideanSpace.single 1 1},
    ⟨_, by simp, _, by simp, stdBasis_zero_ne_one_fin_two⟩, ?_,
    isOverlapUltrametric_pair_of_orthonormal orthonormal_stdPair_fin_two⟩
  rintro x (rfl | rfl)
  · exact orthonormal_stdPair_fin_two.1 0
  · exact orthonormal_stdPair_fin_two.1 1

/-- Negative unit-sphere witness refuting `IsOverlapUltrametric` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isOverlapUltrametric :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      S.Nontrivial ∧ (∀ x ∈ S, ‖x‖ = 1) ∧ ¬ IsOverlapUltrametric S := by
  refine ⟨{EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1},
    ⟨_, by simp, _, by simp, stdBasis_zero_ne_one_fin_two⟩, ?_,
    not_isOverlapUltrametric_insert_neg_of_orthonormal orthonormal_stdPair_fin_two⟩
  rintro x (rfl | rfl | rfl)
  · exact orthonormal_stdPair_fin_two.1 0
  · exact orthonormal_stdPair_fin_two.1 1
  · rw [norm_neg]; exact orthonormal_stdPair_fin_two.1 0

end EuclideanWitnesses

/-! ### Ghirlanda–Guerra replica identities and overlap moment consequences -/

section GhirlandaGuerra
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A sequence of random variables `σ : ℕ → Ω → X` satisfies the order-`n` Ghirlanda–Guerra
identity under `μ` for kernel `K : X → X → ℝ` if for every bounded measurable `ψ : ℝ → ℝ` and
every bounded measurable `f : (Fin n → X) → ℝ`, the joint expectation of
`f(σ₀, …, σ_{n-1}) * ψ(K(σ₀, σ_n))` splits with equal weight `1 / n` between an independent draw
from the marginal of `K(σ₀, σ₁)` and uniform resampling among `K(σ₀, σ₁), …, K(σ₀, σ_{n-1})`. -/
def SatisfiesGhirlandaGuerraAt (μ : Measure Ω) (K : X → X → ℝ) (σ : ℕ → Ω → X) (n : ℕ) : Prop :=
  ∀ ⦃ψ : ℝ → ℝ⦄, Measurable ψ → (∃ C, ∀ r, |ψ r| ≤ C) →
    ∀ ⦃f : (Fin n → X) → ℝ⦄, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ n ω)) ∂μ =
        (n : ℝ)⁻¹ * (∫ ω, f (fun i : Fin n ↦ σ i ω) ∂μ) *
          (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
          ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ k ω)) ∂μ

/-- Definitional equality for `SatisfiesGhirlandaGuerraAt`. -/
theorem satisfiesGhirlandaGuerraAt_def (μ : Measure Ω) (K : X → X → ℝ) (σ : ℕ → Ω → X) (n : ℕ) :
    SatisfiesGhirlandaGuerraAt μ K σ n =
      (∀ ⦃ψ : ℝ → ℝ⦄, Measurable ψ → (∃ C, ∀ r, |ψ r| ≤ C) →
        ∀ ⦃f : (Fin n → X) → ℝ⦄, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
          ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ n ω)) ∂μ =
            (n : ℝ)⁻¹ * (∫ ω, f (fun i : Fin n ↦ σ i ω) ∂μ) *
              (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
              ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ k ω)) ∂μ) := rfl

/-- Characterization of `SatisfiesGhirlandaGuerraAt` by the order-`n` replica-exchange integral
identity over bounded measurable test functions. -/
@[simp, grind =]
theorem satisfiesGhirlandaGuerraAt_iff {μ : Measure Ω} {K : X → X → ℝ} {σ : ℕ → Ω → X} {n : ℕ} :
    SatisfiesGhirlandaGuerraAt μ K σ n ↔
      ∀ ⦃ψ : ℝ → ℝ⦄, Measurable ψ → (∃ C, ∀ r, |ψ r| ≤ C) →
        ∀ ⦃f : (Fin n → X) → ℝ⦄, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
          ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ n ω)) ∂μ =
            (n : ℝ)⁻¹ * (∫ ω, f (fun i : Fin n ↦ σ i ω) ∂μ) *
              (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
              ∫ ω, f (fun i : Fin n ↦ σ i ω) * ψ (K (σ 0 ω) (σ k ω)) ∂μ := Iff.rfl

/-- A sequence `σ : ℕ → Ω → X` is a Ghirlanda–Guerra replica array under `μ` for kernel `K` if
it satisfies the order-`n` Ghirlanda–Guerra identity for every integer `n ≥ 2`. -/
def IsGhirlandaGuerraArray (μ : Measure Ω) (K : X → X → ℝ) (σ : ℕ → Ω → X) : Prop :=
  ∀ n ≥ 2, SatisfiesGhirlandaGuerraAt μ K σ n

/-- Definitional equality for `IsGhirlandaGuerraArray`. -/
theorem isGhirlandaGuerraArray_def (μ : Measure Ω) (K : X → X → ℝ) (σ : ℕ → Ω → X) :
    IsGhirlandaGuerraArray μ K σ = ∀ n ≥ 2, SatisfiesGhirlandaGuerraAt μ K σ n := rfl

/-- Characterization of `IsGhirlandaGuerraArray` as holding of `SatisfiesGhirlandaGuerraAt` at
every order `n ≥ 2`. -/
@[simp, grind =]
theorem isGhirlandaGuerraArray_iff {μ : Measure Ω} {K : X → X → ℝ} {σ : ℕ → Ω → X} :
    IsGhirlandaGuerraArray μ K σ ↔ ∀ n ≥ 2, SatisfiesGhirlandaGuerraAt μ K σ n := Iff.rfl

/-- Extracting the order-`n` identity (`n ≥ 2`) from a Ghirlanda–Guerra replica array. -/
theorem IsGhirlandaGuerraArray.satisfiesGhirlandaGuerraAt {μ : Measure Ω} {K : X → X → ℝ}
    {σ : ℕ → Ω → X} (h : IsGhirlandaGuerraArray μ K σ) {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesGhirlandaGuerraAt μ K σ n := h n hn

/-- Order-2 projection from a Ghirlanda–Guerra replica array. -/
theorem IsGhirlandaGuerraArray.satisfiesGhirlandaGuerraAt_two {μ : Measure Ω} {K : X → X → ℝ}
    {σ : ℕ → Ω → X} (h : IsGhirlandaGuerraArray μ K σ) : SatisfiesGhirlandaGuerraAt μ K σ 2 :=
  h 2 (by decide)

/-- Order-3 projection from a Ghirlanda–Guerra replica array. -/
theorem IsGhirlandaGuerraArray.satisfiesGhirlandaGuerraAt_three {μ : Measure Ω} {K : X → X → ℝ}
    {σ : ℕ → Ω → X} (h : IsGhirlandaGuerraArray μ K σ) : SatisfiesGhirlandaGuerraAt μ K σ 3 :=
  h 3 (by decide)

/-- Pushforward of `SatisfiesGhirlandaGuerraAt` along a measurable state-space map `g : X → Y`. -/
theorem SatisfiesGhirlandaGuerraAt.comp_measurable {μ : Measure Ω} {K : Y → Y → ℝ}
    {σ : ℕ → Ω → X} {n : ℕ} {g : X → Y} (hg : Measurable g)
    (h : SatisfiesGhirlandaGuerraAt μ (fun x₁ x₂ ↦ K (g x₁) (g x₂)) σ n) :
    SatisfiesGhirlandaGuerraAt μ K (fun k ω ↦ g (σ k ω)) n := by
  intro ψ hψ hψ_bdd f hf ⟨Cf, hCf⟩
  have hf' : Measurable (fun x : Fin n → X ↦ f (fun i ↦ g (x i))) :=
    hf.comp (measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i))
  exact h hψ hψ_bdd hf' ⟨Cf, fun x ↦ hCf (fun i ↦ g (x i))⟩

/-- Equivalence invariance of `IsGhirlandaGuerraArray` under measurable isomorphisms of the state
space. -/
theorem isGhirlandaGuerraArray_equiv_iff {μ : Measure Ω} {K : Y → Y → ℝ}
    {σ : ℕ → Ω → X} (e : X ≃ᵐ Y) :
    IsGhirlandaGuerraArray μ K (fun k ω ↦ e (σ k ω)) ↔
      IsGhirlandaGuerraArray μ (fun x₁ x₂ ↦ K (e x₁) (e x₂)) σ := by
  refine forall₂_congr fun n _ ↦
    ⟨fun h ↦ ?_, SatisfiesGhirlandaGuerraAt.comp_measurable e.measurable⟩
  let K' : X → X → ℝ := fun x₁ x₂ ↦ K (e x₁) (e x₂)
  have hK_eq : K = fun y₁ y₂ ↦ K' (e.symm y₁) (e.symm y₂) := by ext y₁ y₂; simp [K']
  rw [hK_eq] at h
  simpa only [MeasurableEquiv.symm_apply_apply] using
    SatisfiesGhirlandaGuerraAt.comp_measurable (K := K') e.symm.measurable h

/-- On a finite-measure space, bounded measurable overlap observables `ω ↦ ψ(K(σ a ω, σ b ω))` are
Bochner integrable. -/
theorem integrable_comp_overlap {μ : Measure Ω} [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hK : Measurable fun p : X × X ↦ K p.1 p.2) {σ : ℕ → Ω → X}
    (hσ : ∀ k, Measurable (σ k)) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) (a b : ℕ) :
    Integrable (fun ω ↦ ψ (K (σ a ω) (σ b ω))) μ := by
  obtain ⟨C, hC⟩ := hψ_bdd
  exact ⟨(hψ.comp (hK.comp ((hσ a).prodMk (hσ b)))).aestronglyMeasurable,
    .of_bounded <| Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hC (K (σ a ω) (σ b ω))⟩

/-- On a probability space, a Ghirlanda–Guerra replica array gives every overlap `R_{0, n}`
(`n ≥ 1`) the same bounded-measurable expectations as `R_{0, 1}`. -/
theorem IsGhirlandaGuerraArray.integral_comp_overlap_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {σ : ℕ → Ω → X} (hGG : IsGhirlandaGuerraArray μ K σ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, ψ (K (σ 0 ω) (σ n ω)) ∂μ = ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain rfl | hn2 := eq_or_lt_of_le hn
    · rfl
    · have hstep := hGG n hn2 hψ hψ_bdd (measurable_const (a := (1 : ℝ))) ⟨1, fun _ ↦ by norm_num⟩
      simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hstep
      have hcongr : ∀ k ∈ Finset.Ico 1 n,
          ∫ ω, ψ (K (σ 0 ω) (σ k ω)) ∂μ = ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ :=
        fun k hk ↦ ih k (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hk).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hstep
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
      calc
        ∫ ω, ψ (K (σ 0 ω) (σ n ω)) ∂μ
          = (n : ℝ)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ)) * ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ := by linarith
        _ = ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ := by rw [hcast, inv_mul_cancel₀ hn_ne, one_mul]

/-- Order-2 two-function Ghirlanda–Guerra product identity:
`𝔼[φ(R₀₁) * ψ(R₀₂)] = (1 / 2) * 𝔼[φ(R₀₁)] * 𝔼[ψ(R₀₁)] + (1 / 2) * 𝔼[φ(R₀₁) * ψ(R₀₁)]`. -/
theorem integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two {μ : Measure Ω}
    {K : X → X → ℝ} (hK : Measurable fun p : X × X ↦ K p.1 p.2)
    {σ : ℕ → Ω → X} (hGG : SatisfiesGhirlandaGuerraAt μ K σ 2)
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ r, |φ r| ≤ C)
    (hψ : Measurable ψ) (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) :
    ∫ ω, φ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω)) ∂μ =
      2⁻¹ * (∫ ω, φ (K (σ 0 ω) (σ 1 ω)) ∂μ) * (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) +
        2⁻¹ * ∫ ω, φ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 1 ω)) ∂μ := by
  obtain ⟨Cφ, hCφ⟩ := hφ_bdd
  have hp : Measurable (fun x : Fin 2 → X ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hid := hGG hψ hψ_bdd (hφ.comp (hK.comp hp)) ⟨Cφ, fun x ↦ hCφ (K (x 0) (x 1))⟩
  rw [show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.sum_singleton] at hid
  simpa using hid

/-- Talagrand's half-variance identity: under the order-2 Ghirlanda–Guerra identity,
`𝔼[ψ(R₀₁) * ψ(R₀₂)] - 𝔼[ψ(R₀₁)]^2 = (1 / 2) * (𝔼[ψ(R₀₁)^2] - 𝔼[ψ(R₀₁)]^2)`. -/
theorem covariance_overlap_eq_half_variance {μ : Measure Ω}
    {K : X → X → ℝ} (hK : Measurable fun p : X × X ↦ K p.1 p.2)
    {σ : ℕ → Ω → X} (hGG : SatisfiesGhirlandaGuerraAt μ K σ 2)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) :
    ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω)) ∂μ -
        (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) ^ 2 =
      2⁻¹ * ((∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 2 ∂μ) -
        (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) ^ 2) := by
  have hid := integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two hK hGG hψ hψ_bdd hψ hψ_bdd
  simp_rw [← sq (ψ _)] at hid; linarith

/-- Talagrand's positivity test: on a probability space, the order-2 Ghirlanda–Guerra identity
forces nonnegative replica correlation `0 ≤ 𝔼[ψ(R₀₁) * ψ(R₀₂)] - 𝔼[ψ(R₀₁)]^2`. -/
theorem covariance_overlap_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Measurable fun p : X × X ↦ K p.1 p.2)
    {σ : ℕ → Ω → X} (hσ : ∀ k, Measurable (σ k))
    (hGG : SatisfiesGhirlandaGuerraAt μ K σ 2)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) :
    0 ≤ ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω)) ∂μ -
      (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) ^ 2 := by
  rw [covariance_overlap_eq_half_variance hK hGG hψ hψ_bdd]
  obtain ⟨C, hC⟩ := hψ_bdd
  let M : ℝ := max C 0
  have hM : ∀ r, |ψ r| ≤ M := fun r ↦ (hC r).trans (le_max_left C 0)
  let g : Ω → ℝ := fun ω ↦ ψ (K (σ 0 ω) (σ 1 ω))
  let m : ℝ := ∫ ω, g ω ∂μ
  have hg_int : Integrable g μ := integrable_comp_overlap hK hσ hψ ⟨M, hM⟩ 0 1
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) μ := by
    refine integrable_comp_overlap hK hσ (hψ.pow_const 2) ⟨M ^ 2, fun r ↦ ?_⟩ 0 1
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM r) 2
  have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (g ω - m)
  have hexpand : ∫ ω, (g ω - m) ^ 2 ∂μ = (∫ ω, g ω ^ 2 ∂μ) - m ^ 2 := by
    have hfun : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - (2 * m) * g ω) + m ^ 2 := by
      ext ω; ring
    have hi1 : Integrable (fun ω ↦ g ω ^ 2 - (2 * m) * g ω) μ :=
      Integrable.sub hg2_int (hg_int.const_mul (2 * m))
    rw [hfun, integral_add hi1 (integrable_const (m ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, g ω ^ 2 ∂μ) - m ^ 2; ring
  rw [hexpand] at hnonneg
  exact mul_nonneg (by norm_num) hnonneg

/-- Order-3 four-replica Ghirlanda–Guerra cubic moment identity:
`𝔼[ψ(R₀₁) * ψ(R₀₂) * ψ(R₀₃)] = (1 / 6) * 𝔼[ψ(R₀₁)]^3 + (1 / 2) * 𝔼[ψ(R₀₁)] * 𝔼[ψ(R₀₁)^2] +`
`(1 / 3) * 𝔼[ψ(R₀₁)^3]`. -/
theorem integral_triple_mul_overlap_of_satisfiesGhirlandaGuerraAt_two_three {μ : Measure Ω}
    {K : X → X → ℝ} (hK : Measurable fun p : X × X ↦ K p.1 p.2)
    {σ : ℕ → Ω → X} (hGG2 : SatisfiesGhirlandaGuerraAt μ K σ 2)
    (hGG3 : SatisfiesGhirlandaGuerraAt μ K σ 3)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C) :
    ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω)) * ψ (K (σ 0 ω) (σ 3 ω)) ∂μ =
      6⁻¹ * (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) ^ 3 +
        2⁻¹ * (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) * (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 2 ∂μ) +
        3⁻¹ * ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 3 ∂μ := by
  rcases hψ_bdd with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM : ∀ r, |ψ r| ≤ M := fun r ↦ (hC r).trans (le_max_left C 0)
  have hψ_bdd' : ∃ B, ∀ r, |ψ r| ≤ B := ⟨M, hM⟩
  have hψ2_meas : Measurable (fun r ↦ ψ r ^ 2) := hψ.pow_const 2
  have hψ2_bdd : ∃ B, ∀ r, |ψ r ^ 2| ≤ B := ⟨M ^ 2, fun r ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM r) 2⟩
  have hp01 : Measurable (fun x : Fin 3 → X ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hp02 : Measurable (fun x : Fin 3 → X ↦ (x 0, x 2)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
  have hf_meas : Measurable (fun x : Fin 3 → X ↦ ψ (K (x 0) (x 1)) * ψ (K (x 0) (x 2))) :=
    (hψ.comp (hK.comp hp01)).mul (hψ.comp (hK.comp hp02))
  have hf_bdd : ∃ B, ∀ x : Fin 3 → X, |ψ (K (x 0) (x 1)) * ψ (K (x 0) (x 2))| ≤ B :=
    ⟨M ^ 2, fun x ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) (le_max_right C 0)⟩
  have h3 := hGG3 hψ hψ_bdd' hf_meas hf_bdd
  rw [show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)] at h3
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h3; norm_num at h3
  have ht1 :
      (∫ ω, (ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω))) * ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) =
        ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 2 * ψ (K (σ 0 ω) (σ 2 ω)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have ht2 :
      (∫ ω, (ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω))) * ψ (K (σ 0 ω) (σ 2 ω)) ∂μ) =
        ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 2 ω)) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have heq11 := integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two hK hGG2
    hψ hψ_bdd' hψ hψ_bdd'
  have heq21 := integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two hK hGG2
    hψ2_meas hψ2_bdd hψ hψ_bdd'
  have heq12 := integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two hK hGG2
    hψ hψ_bdd' hψ2_meas hψ2_bdd
  simp_rw [← sq (ψ _)] at heq11
  have hcube1 :
      (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 2 * ψ (K (σ 0 ω) (σ 1 ω)) ∂μ) =
        ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 3 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hcube2 :
      (∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) * ψ (K (σ 0 ω) (σ 1 ω)) ^ 2 ∂μ) =
        ∫ ω, ψ (K (σ 0 ω) (σ 1 ω)) ^ 3 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hcube1] at heq21; rw [hcube2] at heq12
  rw [ht1, ht2, heq11, heq21, heq12] at h3; linarith

end GhirlandaGuerra

/-! ### Replica-symmetric constant arrays versus independent fair-spin realizations -/

section GhirlandaGuerraWitnesses

/-- Every deterministic constant replica sequence `fun _ _ ↦ x₀` on a probability space satisfies
the order-`n` Ghirlanda–Guerra identity for every `n ≥ 1`. -/
theorem satisfiesGhirlandaGuerraAt_const {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : X → X → ℝ) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesGhirlandaGuerraAt μ K (fun _ _ ↦ x₀) n := by
  intro ψ _ _ f _ _
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
  calc
    f (fun _ ↦ x₀) * ψ (K x₀ x₀)
      = (n : ℝ)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ)) * (f (fun _ ↦ x₀) * ψ (K x₀ x₀)) := by
        rw [hcast, inv_mul_cancel₀ hn_ne, one_mul]
    _ = (n : ℝ)⁻¹ * f (fun _ ↦ x₀) * ψ (K x₀ x₀) +
          (n : ℝ)⁻¹ * (((n - 1 : ℕ) : ℝ) * (f (fun _ ↦ x₀) * ψ (K x₀ x₀))) := by ring

/-- Every deterministic constant replica sequence `fun _ _ ↦ x₀` on a probability space is a
Ghirlanda–Guerra replica array (the replica-symmetric single-atom case). -/
theorem isGhirlandaGuerraArray_const {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : X → X → ℝ) (x₀ : X) :
    IsGhirlandaGuerraArray μ K (fun _ _ ↦ x₀) :=
  fun _ hn ↦ satisfiesGhirlandaGuerraAt_const μ K x₀ (by omega)

/-- The uniform probability measure `(8⁻¹ : ℝ≥0∞) • ∑ ω, Measure.dirac ω` on the eight-element
space `Bool × Bool × Bool` of three independent fair coin tosses. -/
noncomputable def fairSpinTripleMeasure : Measure (Bool × Bool × Bool) :=
  (8⁻¹ : ℝ≥0∞) • ∑ ω : Bool × Bool × Bool, Measure.dirac ω

/-- Definitional expansion of `fairSpinTripleMeasure`. -/
theorem fairSpinTripleMeasure_def :
    fairSpinTripleMeasure = (8⁻¹ : ℝ≥0∞) • ∑ ω : Bool × Bool × Bool, Measure.dirac ω := rfl

/-- `fairSpinTripleMeasure` is a probability measure on `Bool × Bool × Bool`. -/
instance instIsProbabilityMeasureFairSpinTripleMeasure :
    IsProbabilityMeasure fairSpinTripleMeasure := by
  refine ⟨?_⟩
  rw [fairSpinTripleMeasure, smul_apply, sum_apply]
  simp_rw [show ∀ ω : Bool × Bool × Bool, Measure.dirac ω Set.univ = 1 from fun _ ↦ by simp]
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Bool × Bool × Bool) = 8 by decide]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Explicit expectation formula under `fairSpinTripleMeasure`: integration averages over the
eight Boolean triples. -/
theorem integral_fairSpinTripleMeasure (g : Bool × Bool × Bool → ℝ) :
    ∫ ω, g ω ∂fairSpinTripleMeasure = 8⁻¹ * ∑ ω : Bool × Bool × Bool, g ω := by
  rw [fairSpinTripleMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_dirac]; simp [smul_eq_mul]

/-- Symmetric Ising spin readout mapping `true ↦ 1` and `false ↦ -1`. -/
def boolSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `boolSpin`. -/
theorem boolSpin_def (b : Bool) : boolSpin b = if b then 1 else -1 := rfl

/-- Evaluation of `boolSpin` on `true`. -/
@[simp, grind =] theorem boolSpin_true : boolSpin true = 1 := rfl

/-- Evaluation of `boolSpin` on `false`. -/
@[simp, grind =] theorem boolSpin_false : boolSpin false = -1 := rfl

/-- Every `±1` spin value `boolSpin b` squares to `1`. -/
@[simp, grind =]
theorem boolSpin_sq (b : Bool) : boolSpin b * boolSpin b = 1 := by cases b <;> norm_num [boolSpin]

/-- Replica array on `Bool × Bool × Bool` whose first three replicas read out the three independent
fair `±1` coordinates. -/
def indepFairSpin : ℕ → Bool × Bool × Bool → ℝ
  | 0, ω => boolSpin ω.1
  | 1, ω => boolSpin ω.2.1
  | 2, ω => boolSpin ω.2.2
  | _ + 3, _ => 1

/-- Definitional expansion of `indepFairSpin`. -/
theorem indepFairSpin_def (k : ℕ) (ω : Bool × Bool × Bool) :
    indepFairSpin k ω =
      match k with
      | 0 => boolSpin ω.1
      | 1 => boolSpin ω.2.1
      | 2 => boolSpin ω.2.2
      | _ + 3 => 1 := by rcases k with _ | _ | _ | k <;> rfl

/-- Coordinate `0` of `indepFairSpin` evaluates to `boolSpin ω.1`. -/
@[simp, grind =]
theorem indepFairSpin_zero (ω : Bool × Bool × Bool) : indepFairSpin 0 ω = boolSpin ω.1 := rfl

/-- Coordinate `1` of `indepFairSpin` evaluates to `boolSpin ω.2.1`. -/
@[simp, grind =]
theorem indepFairSpin_one (ω : Bool × Bool × Bool) : indepFairSpin 1 ω = boolSpin ω.2.1 := rfl

/-- Coordinate `2` of `indepFairSpin` evaluates to `boolSpin ω.2.2`. -/
@[simp, grind =]
theorem indepFairSpin_two (ω : Bool × Bool × Bool) : indepFairSpin 2 ω = boolSpin ω.2.2 := rfl

/-- Every coordinate `indepFairSpin k` is measurable on `Bool × Bool × Bool`. -/
theorem measurable_indepFairSpin (k : ℕ) : Measurable (indepFairSpin k) := Measurable.of_discrete

private theorem sum_fairSpinTriple_eval (h : ℝ → ℝ → ℝ → ℝ) :
    (∑ ω : Bool × Bool × Bool, h (boolSpin ω.1) (boolSpin ω.2.1) (boolSpin ω.2.2)) =
      h 1 1 1 + h 1 1 (-1) + h 1 (-1) 1 + h 1 (-1) (-1) +
        h (-1) 1 1 + h (-1) 1 (-1) + h (-1) (-1) 1 + h (-1) (-1) (-1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, boolSpin_true, boolSpin_false]; ring

/-- Independent fair `±1` spins violate the order-2 Ghirlanda–Guerra identity for the product
kernel `K(x, y) = x * y` because `𝔼[R₀₁ * R₀₂] = 0 ≠ 1 / 2`. -/
theorem not_satisfiesGhirlandaGuerraAt_indepFairSpin_two :
    ¬ SatisfiesGhirlandaGuerraAt fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) indepFairSpin 2 := by
  intro hGG2
  let ψ : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
  have hψ_meas : Measurable ψ :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hψ_bdd : ∃ C, ∀ r, |ψ r| ≤ C := ⟨1, fun r ↦ abs_le.mpr
    ⟨le_max_left (-1) (min 1 r), max_le (by norm_num) (min_le_left 1 r)⟩⟩
  have hid := integral_mul_comp_overlap_of_satisfiesGhirlandaGuerraAt_two
    continuous_mul.measurable hGG2 hψ_meas hψ_bdd hψ_meas hψ_bdd
  have hψ_spin : ∀ b₁ b₂ : Bool, ψ (boolSpin b₁ * boolSpin b₂) = boolSpin b₁ * boolSpin b₂ := by
    rintro (_ | _) (_ | _) <;> norm_num [ψ, boolSpin]
  have hmean :
      ∫ ω, ψ (indepFairSpin 0 ω * indepFairSpin 1 ω) ∂fairSpinTripleMeasure = 0 := by
    rw [integral_fairSpinTripleMeasure]
    simp_rw [indepFairSpin_zero, indepFairSpin_one, hψ_spin]
    rw [sum_fairSpinTriple_eval fun a b _ ↦ a * b]; norm_num
  have hsq :
      ∫ ω, ψ (indepFairSpin 0 ω * indepFairSpin 1 ω) *
          ψ (indepFairSpin 0 ω * indepFairSpin 1 ω) ∂fairSpinTripleMeasure = 1 := by
    rw [integral_fairSpinTripleMeasure]
    simp_rw [indepFairSpin_zero, indepFairSpin_one, hψ_spin]
    rw [sum_fairSpinTriple_eval fun a b _ ↦ a * b * (a * b)]; norm_num
  have hcross :
      ∫ ω, ψ (indepFairSpin 0 ω * indepFairSpin 1 ω) *
          ψ (indepFairSpin 0 ω * indepFairSpin 2 ω) ∂fairSpinTripleMeasure = 0 := by
    rw [integral_fairSpinTripleMeasure]
    simp_rw [indepFairSpin_zero, indepFairSpin_one, indepFairSpin_two, hψ_spin]
    rw [sum_fairSpinTriple_eval fun a b c ↦ a * b * (a * c)]; norm_num
  rw [hmean, hsq, hcross] at hid; norm_num at hid

/-- Independent fair `±1` spins do not form a Ghirlanda–Guerra replica array. -/
theorem not_isGhirlandaGuerraArray_indepFairSpin :
    ¬ IsGhirlandaGuerraArray fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) indepFairSpin :=
  fun hGG ↦ not_satisfiesGhirlandaGuerraAt_indepFairSpin_two hGG.satisfiesGhirlandaGuerraAt_two

/-- Positive `[Nontrivial]` witness: on `(Bool × Bool × Bool, fairSpinTripleMeasure)` with spin
kernel `K(x, y) = x * y`, there exists a measurable replica sequence satisfying
`IsGhirlandaGuerraArray`. -/
theorem exists_isGhirlandaGuerraArray :
    ∃ σ : ℕ → Bool × Bool × Bool → ℝ,
      (∀ k, Measurable (σ k)) ∧
        IsGhirlandaGuerraArray fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) σ :=
  ⟨fun _ _ ↦ 1, fun _ ↦ measurable_const,
    isGhirlandaGuerraArray_const fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) 1⟩

/-- Negative `[Nontrivial]` witness: on `(Bool × Bool × Bool, fairSpinTripleMeasure)` with spin
kernel `K(x, y) = x * y`, there exists a measurable replica sequence violating both
`SatisfiesGhirlandaGuerraAt _ _ _ 2` and `IsGhirlandaGuerraArray`. -/
theorem exists_not_isGhirlandaGuerraArray :
    ∃ σ : ℕ → Bool × Bool × Bool → ℝ,
      (∀ k, Measurable (σ k)) ∧
        ¬ SatisfiesGhirlandaGuerraAt fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) σ 2 ∧
        ¬ IsGhirlandaGuerraArray fairSpinTripleMeasure (fun x y : ℝ ↦ x * y) σ :=
  ⟨indepFairSpin, measurable_indepFairSpin,
    not_satisfiesGhirlandaGuerraAt_indepFairSpin_two,
    not_isGhirlandaGuerraArray_indepFairSpin⟩

end GhirlandaGuerraWitnesses

end ProbabilityTheory
