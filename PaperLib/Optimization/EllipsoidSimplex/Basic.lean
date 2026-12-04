module

public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Linear Optimization over Ellipsoid--Simplex Intersections

Closed-form linear maximization over ellipsoid--simplex intersections
`{p' | IsProbDist p'} ∩ {p' | dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α}` on a finite index
type `ι`, spectral simplex-to-hyperplane relaxation, and Fisher--Pearson
sample-variance-penalization (SVP) duality and covariance identities.

## Main declarations

- `ellipsoidSet`, `ellipsoidSimplexSet`, `fisherDiagMatrix`, `fisherChiSqSq`,
  `dotProduct_mulVec_fisherDiagMatrix`, `posSemidef_fisherDiagMatrix`, `posDef_fisherDiagMatrix`.
- `abs_sub_le_min_of_mem_ellipsoidSet`, `ellipsoidSimplexSet_eq_hyperplane_inter`,
  `ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le`,
  `ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le_mul`.
- `schurVal`, `ellipsoidOptDir`, `schurVal_nonneg`, `schurVal_eq_zero_iff`,
  `dotProduct_le_sqrt_mul_schurVal`, `isGreatest_ellipsoid_hyperplane`,
  `isGreatest_ellipsoidSimplexSet`, `sSup_ellipsoidSimplexSet`.
- `fisherDiagMatrix_inv`, `schurVal_fisherDiagMatrix`, `svpWorstDir`, `sum_svpWorstDir_eq_zero`,
  `fisherChiSqSq_svpWorstDir`, `dotProduct_svpWorstDir`, `ellipsoidOptDir_fisherDiagMatrix`,
  `isGreatest_ellipsoidSimplexSet_fisherDiagMatrix`, `sSup_ellipsoidSimplexSet_fisherDiagMatrix`.
- `ellipsoidSimplexSet_finTwo_eq_witness`, `sSup_ellipsoidSimplexSet_finTwo_witness`,
  `ellipsoidSimplexSet_finTwo_ne_hyperplane_witness`, `schurVal_finTwo_const_witness`,
  `exists_nontrivial_ellipsoidSimplex_strict`, `exists_nontrivial_ellipsoidSimplex_hyperplane_ne`.

## Implementation notes

Positive definiteness is formulated directly via a strict lower eigenvalue bound `0 < lamMin`
(covering `α = 0` and constant-`ℓ` degeneracies uniformly). For the Fisher--Pearson diagonal
metric, the sharp simplex inclusion radius `√(2 * α) ≤ min_i min(p_i, 1 - p_i)` is proved
alongside the stronger product-form corollary `√(2 * α) ≤ (min_i p_i) * min_i min(p_i, 1 - p_i)`.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory

namespace Optimization.EllipsoidSimplex

/-! ### 1. Ellipsoid--simplex ambiguity sets and Fisher--Pearson metric -/

section Definitions

variable {ι : Type*}

/-- Ellipsoidal ambiguity set `{p' | dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α}` centered at `p`. -/
def ellipsoidSet [Fintype ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ) : Set (ι → ℝ) :=
  {p' : ι → ℝ | dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α}

/-- Definitional unfolding of `ellipsoidSet`. -/
lemma ellipsoidSet_def [Fintype ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ) :
    ellipsoidSet p A α = {p' : ι → ℝ | dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α} := rfl

/-- Membership characterization for `ellipsoidSet`. -/
@[simp, grind =]
lemma mem_ellipsoidSet_iff [Fintype ι] {p p' : ι → ℝ} {A : Matrix ι ι ℝ} {α : ℝ} :
    p' ∈ ellipsoidSet p A α ↔ dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α := Iff.rfl

/-- The center `p` lies in `ellipsoidSet p A α` whenever `0 ≤ α`. -/
lemma mem_ellipsoidSet_self [Fintype ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 ≤ α) :
    p ∈ ellipsoidSet p A α := by simpa [mem_ellipsoidSet_iff] using hα

/-- Ellipsoid--simplex ambiguity set `{p' | IsProbDist p'} ∩ ellipsoidSet p A α` centered at `p`. -/
def ellipsoidSimplexSet [Fintype ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ) : Set (ι → ℝ) :=
  {p' : ι → ℝ | IsProbDist p'} ∩ ellipsoidSet p A α

/-- Definitional unfolding of `ellipsoidSimplexSet`. -/
lemma ellipsoidSimplexSet_def [Fintype ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ) :
    ellipsoidSimplexSet p A α = {p' : ι → ℝ | IsProbDist p'} ∩ ellipsoidSet p A α := rfl

/-- Membership characterization for `ellipsoidSimplexSet`. -/
lemma mem_ellipsoidSimplexSet_iff [Fintype ι] {p p' : ι → ℝ} {A : Matrix ι ι ℝ} {α : ℝ} :
    p' ∈ ellipsoidSimplexSet p A α ↔
      IsProbDist p' ∧ dotProduct (p' - p) (A *ᵥ (p' - p)) ≤ α := Iff.rfl

/-- Diagonal Fisher--Pearson information matrix `Matrix.diagonal (fun i ↦ (2 * p i)⁻¹)`. -/
noncomputable def fisherDiagMatrix [DecidableEq ι] (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (2 * p i)⁻¹)

/-- Definitional unfolding of `fisherDiagMatrix`. -/
lemma fisherDiagMatrix_def [DecidableEq ι] (p : ι → ℝ) :
    fisherDiagMatrix p = Matrix.diagonal (fun i ↦ (2 * p i)⁻¹) := rfl

/-- Entrywise evaluation of `fisherDiagMatrix`. -/
@[simp, grind =]
lemma fisherDiagMatrix_apply [DecidableEq ι] (p : ι → ℝ) (i j : ι) :
    fisherDiagMatrix p i j = if i = j then (2 * p i)⁻¹ else 0 := by
  simp [fisherDiagMatrix_def, Matrix.diagonal_apply]

/-- Matrix-vector product by `fisherDiagMatrix p`. -/
@[simp, grind =]
lemma mulVec_fisherDiagMatrix_apply [Fintype ι] [DecidableEq ι] (p Δ : ι → ℝ) (i : ι) :
    (fisherDiagMatrix p *ᵥ Δ) i = (2 * p i)⁻¹ * Δ i := by
  rw [fisherDiagMatrix_def, Matrix.mulVec_diagonal]

/-- Fisher--Pearson half chi-squared quadratic form `(1 / 2) * ∑ i, Δ i ^ 2 / p i`. -/
noncomputable def fisherChiSqSq [Fintype ι] (p Δ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, Δ i ^ 2 / p i

/-- Definitional unfolding of `fisherChiSqSq`. -/
lemma fisherChiSqSq_def [Fintype ι] (p Δ : ι → ℝ) :
    fisherChiSqSq p Δ = (1 / 2 : ℝ) * ∑ i, Δ i ^ 2 / p i := rfl

/-- Exact equality between the quadratic form of `fisherDiagMatrix p` and `fisherChiSqSq p Δ`. -/
theorem dotProduct_mulVec_fisherDiagMatrix [Fintype ι] [DecidableEq ι] (p Δ : ι → ℝ) :
    dotProduct Δ (fisherDiagMatrix p *ᵥ Δ) = fisherChiSqSq p Δ := by
  rw [fisherChiSqSq_def, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_fisherDiagMatrix_apply, mul_inv]; simp only [div_eq_mul_inv]; ring

/-- `fisherChiSqSq p 0 = 0`. -/
@[simp, grind =]
lemma fisherChiSqSq_zero [Fintype ι] (p : ι → ℝ) : fisherChiSqSq p 0 = 0 := by
  simp [fisherChiSqSq_def]

/-- Scaling law `fisherChiSqSq p (c • Δ) = c ^ 2 * fisherChiSqSq p Δ`. -/
lemma fisherChiSqSq_smul [Fintype ι] (p : ι → ℝ) (c : ℝ) (Δ : ι → ℝ) :
    fisherChiSqSq p (c • Δ) = c ^ 2 * fisherChiSqSq p Δ := by
  simp only [fisherChiSqSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc,
    ← Finset.mul_sum]; ring

/-- `fisherDiagMatrix p` is Hermitian (symmetric) for every `p : ι → ℝ`. -/
lemma isHermitian_fisherDiagMatrix [DecidableEq ι] (p : ι → ℝ) :
    (fisherDiagMatrix p).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ IsSelfAdjoint.all _)

/-- `fisherDiagMatrix p` is positive semidefinite whenever `∀ i, 0 ≤ p i`. -/
lemma posSemidef_fisherDiagMatrix [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (fisherDiagMatrix p).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ inv_nonneg.mpr (mul_nonneg (by norm_num) (hp i))

/-- `fisherDiagMatrix p` is positive definite whenever `∀ i, 0 < p i`. -/
lemma posDef_fisherDiagMatrix [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (fisherDiagMatrix p).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (mul_pos (by norm_num) (hp i))

end Definitions

/-! ### 2. Simplex-to-hyperplane relaxation -/

section HyperplaneRelaxation

variable {ι : Type*}

/-- Under spectral coercivity `0 < lamMin` and the radius bound, every vector in
`ellipsoidSet p A α` lies within `min (p i) (1 - p i)` of `p i` in every coordinate. -/
theorem abs_sub_le_min_of_mem_ellipsoidSet [Fintype ι] [Nonempty ι]
    {p p' : ι → ℝ} {A : Matrix ι ι ℝ} {lamMin α : ℝ}
    (hlam : 0 < lamMin) (hA : ∀ Δ, lamMin * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (A *ᵥ Δ))
    (hα₀ : 0 ≤ α)
    (hα : Real.sqrt α ≤
      Real.sqrt lamMin * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i)))
    (hp' : p' ∈ ellipsoidSet p A α) (i : ι) : |p' i - p i| ≤ min (p i) (1 - p i) := by
  have hsq_sum : (p' i - p i) ^ 2 ≤ ∑ j, (p' j - p j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (p' j - p j)) (Finset.mem_univ i)
  have hle_α : lamMin * (p' i - p i) ^ 2 ≤ α :=
    (mul_le_mul_of_nonneg_left hsq_sum hlam.le).trans
      ((hA (p' - p)).trans (mem_ellipsoidSet_iff.mp hp'))
  have hprod_sq : (Real.sqrt lamMin * |p' i - p i|) ^ 2 ≤ (Real.sqrt α) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le, sq_abs, Real.sq_sqrt hα₀]; exact hle_α
  have hinf_le :
      |p' i - p i| ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (p j) (1 - p j)) :=
    le_of_mul_le_mul_left ((le_of_sq_le_sq hprod_sq (Real.sqrt_nonneg α)).trans hα)
      (Real.sqrt_pos.mpr hlam)
  exact hinf_le.trans (Finset.inf'_le (fun j ↦ min (p j) (1 - p j)) (Finset.mem_univ i))

/-- **Simplex-to-hyperplane relaxation**: under `0 < lamMin` coercivity and the radius bound
`√α ≤ √lamMin * min_i min(p_i, 1 - p_i)`, `ellipsoidSimplexSet` equals the hyperplane
intersection `{p' | ∑ i, p' i = 1} ∩ ellipsoidSet p A α`. -/
theorem ellipsoidSimplexSet_eq_hyperplane_inter [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp : IsProbDist p) {A : Matrix ι ι ℝ} {lamMin α : ℝ}
    (hlam : 0 < lamMin) (hA : ∀ Δ, lamMin * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (A *ᵥ Δ))
    (hα₀ : 0 ≤ α)
    (hα : Real.sqrt α ≤
      Real.sqrt lamMin * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    ellipsoidSimplexSet p A α = {p' : ι → ℝ | ∑ i, p' i = 1} ∩ ellipsoidSet p A α := by
  let _ := hp; ext p'
  simp only [mem_ellipsoidSimplexSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_ellipsoidSet_iff, isProbDist_iff]
  refine ⟨fun ⟨⟨_, hsum⟩, hE⟩ ↦ ⟨hsum, hE⟩, fun ⟨hsum, hE⟩ ↦ ⟨⟨fun i ↦ ?_, hsum⟩, hE⟩⟩
  have habs := abs_sub_le_min_of_mem_ellipsoidSet hlam hA hα₀ hα hE i
  linarith [(abs_le.mp (habs.trans (min_le_left _ _))).1]

/-- For a strictly positive probability distribution `p`, `fisherDiagMatrix p` satisfies
`(2 : ℝ)⁻¹ * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (fisherDiagMatrix p *ᵥ Δ)`. -/
theorem inv_two_mul_sum_sq_le_dotProduct_fisherDiagMatrix [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (Δ : ι → ℝ) :
    (2 : ℝ)⁻¹ * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (fisherDiagMatrix p *ᵥ Δ) := by
  rw [dotProduct_mulVec_fisherDiagMatrix, fisherChiSqSq_def, one_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  exact (le_div_iff₀ (hpos i)).mpr (mul_le_of_le_one_right (sq_nonneg _) (hp.le_one i))

/-- Sharp Fisher--Pearson hyperplane relaxation under `√(2α) ≤ min_i min(p_i, 1 - p_i)`. -/
theorem ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    ellipsoidSimplexSet p (fisherDiagMatrix p) α =
      {p' : ι → ℝ | ∑ i, p' i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) α := by
  refine ellipsoidSimplexSet_eq_hyperplane_inter hp (lamMin := (2 : ℝ)⁻¹) (by norm_num)
    (inv_two_mul_sum_sq_le_dotProduct_fisherDiagMatrix hp hpos) hα₀ ?_
  rw [show Real.sqrt α = Real.sqrt (2 : ℝ)⁻¹ * Real.sqrt (2 * α) by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ)⁻¹ * (2 * α) = α by ring]]
  exact mul_le_mul_of_nonneg_left hα (Real.sqrt_nonneg _)

private lemma inf_mul_inf_min_le [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p) :
    Finset.univ.inf' Finset.univ_nonempty p *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hp_le : Finset.univ.inf' Finset.univ_nonempty p ≤ 1 :=
    (Finset.inf'_le p (Finset.mem_univ i₀)).trans (hp.le_one i₀)
  have hmin_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i)) :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ le_min (hp.nonneg i) (sub_nonneg.mpr (hp.le_one i))
  simpa using mul_le_mul_of_nonneg_right hp_le hmin_nn

/-- Sufficient Fisher--Pearson hyperplane relaxation under
`Real.sqrt (2 * α) ≤ (inf' p) * (inf' (fun i ↦ min (p i) (1 - p i)))`. -/
theorem ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le_mul [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty p *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    ellipsoidSimplexSet p (fisherDiagMatrix p) α =
      {p' : ι → ℝ | ∑ i, p' i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) α :=
  ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le hp hpos hα₀ (hα.trans (inf_mul_inf_min_le hp))

end HyperplaneRelaxation

/-! ### 3. Closed-form linear maximization via `A`-Cauchy--Schwarz -/

section EllipsoidHyperplaneMax

variable {ι : Type*}

/-- Schur-complement dual quadratic value
`dotProduct ℓ (A⁻¹ *ᵥ ℓ) - (dotProduct e (A⁻¹ *ᵥ ℓ)) ^ 2 / dotProduct e (A⁻¹ *ᵥ e)`. -/
noncomputable def schurVal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (ℓ : ι → ℝ) : ℝ :=
  let e : ι → ℝ := fun _ ↦ 1
  dotProduct ℓ (A⁻¹ *ᵥ ℓ) - (dotProduct e (A⁻¹ *ᵥ ℓ)) ^ 2 / dotProduct e (A⁻¹ *ᵥ e)

/-- Definitional unfolding of `schurVal`. -/
lemma schurVal_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (ℓ : ι → ℝ) :
    schurVal A ℓ = dotProduct ℓ (A⁻¹ *ᵥ ℓ) -
      (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ)) ^ 2 /
        dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1) := rfl

/-- Closed-form optimal zero-sum perturbation direction maximizing `dotProduct ℓ Δ` over
`{Δ | ∑ i, Δ i = 0 ∧ dotProduct Δ (A *ᵥ Δ) ≤ α}`, returning `0` when `schurVal A ℓ ≤ 0`. -/
noncomputable def ellipsoidOptDir [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ℓ : ι → ℝ) (α : ℝ) : ι → ℝ :=
  let e : ι → ℝ := fun _ ↦ 1
  let v : ι → ℝ := A⁻¹ *ᵥ ℓ
  let u : ι → ℝ := A⁻¹ *ᵥ e
  if 0 < schurVal A ℓ then
    Real.sqrt (α / schurVal A ℓ) • (v - (dotProduct e v / dotProduct e u) • u)
  else 0

/-- Definitional unfolding of `ellipsoidOptDir`. -/
lemma ellipsoidOptDir_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ℓ : ι → ℝ) (α : ℝ) :
    ellipsoidOptDir A ℓ α = if 0 < schurVal A ℓ then
      Real.sqrt (α / schurVal A ℓ) • (A⁻¹ *ᵥ ℓ - (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
        dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1)) • (A⁻¹ *ᵥ fun _ ↦ 1)) else 0 := rfl

section PosDefAlgebra

variable [Fintype ι] [DecidableEq ι]

private lemma mulVec_inv_mulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

private lemma dotProduct_inv_symm {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    dotProduct x (A⁻¹ *ᵥ y) = dotProduct y (A⁻¹ *ᵥ x) := by
  have hsymm : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

private noncomputable def schurDualVec (A : Matrix ι ι ℝ) (ℓ : ι → ℝ) : ι → ℝ :=
  A⁻¹ *ᵥ ℓ - (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
    dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1)) • (A⁻¹ *ᵥ fun _ ↦ 1)

private lemma mulVec_schurDualVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) :
    A *ᵥ schurDualVec A ℓ = ℓ - (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
      dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1)) • fun _ ↦ 1 := by
  dsimp [schurDualVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_inv_mulVec hA, mulVec_inv_mulVec hA]

private lemma dotProduct_mulVec_schurDualVec {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Δ : ι → ℝ} (hsum : ∑ i, Δ i = 0) (ℓ : ι → ℝ) :
    dotProduct Δ (A *ᵥ schurDualVec A ℓ) = dotProduct ℓ Δ := by
  rw [mulVec_schurDualVec hA, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm Δ ℓ]
  have hΔe : dotProduct Δ (fun _ : ι ↦ (1 : ℝ)) = 0 := by simpa [dotProduct] using hsum
  rw [hΔe, mul_zero, sub_zero]

variable [Nonempty ι]

private lemma dotProduct_one_inv_mulVec_one_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < dotProduct (fun _ : ι ↦ (1 : ℝ)) (A⁻¹ *ᵥ fun _ ↦ 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos he_ne

private lemma sum_schurDualVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) :
    ∑ i, schurDualVec A ℓ i = 0 := by
  have hd_ne : dotProduct (fun _ : ι ↦ (1 : ℝ)) (A⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (dotProduct_one_inv_mulVec_one_pos hA).ne'
  have hdot : dotProduct (fun _ : ι ↦ (1 : ℝ)) (schurDualVec A ℓ) = 0 := by
    dsimp [schurDualVec]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hd_ne, sub_self]
  simpa [dotProduct] using hdot

private lemma dotProduct_schurDualVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) :
    dotProduct (schurDualVec A ℓ) (A *ᵥ schurDualVec A ℓ) = schurVal A ℓ := by
  rw [dotProduct_mulVec_schurDualVec hA (sum_schurDualVec hA ℓ) ℓ]
  dsimp [schurDualVec]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_inv_symm hA ℓ (fun _ ↦ 1),
    schurVal_def]
  ring

/-- `schurVal A ℓ` equals the `A`-quadratic form of the projected dual vector
`w = A⁻¹ *ᵥ ℓ - ((e ⬝ᵥ A⁻¹ *ᵥ ℓ) / (e ⬝ᵥ A⁻¹ *ᵥ e)) • (A⁻¹ *ᵥ e)`. -/
theorem schurVal_eq_dotProduct_mulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) :
    schurVal A ℓ =
      dotProduct (A⁻¹ *ᵥ ℓ - (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
          dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1)) • (A⁻¹ *ᵥ fun _ ↦ 1))
        (A *ᵥ (A⁻¹ *ᵥ ℓ - (dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
          dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1)) • (A⁻¹ *ᵥ fun _ ↦ 1))) :=
  (dotProduct_schurDualVec hA ℓ).symm

/-- Nonnegativity of `schurVal A ℓ` for every positive-definite matrix `A`. -/
theorem schurVal_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) : 0 ≤ schurVal A ℓ := by
  rw [← dotProduct_schurDualVec hA ℓ]
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _

/-- `schurVal A ℓ = 0` if and only if `ℓ` is constant on `ι`. -/
theorem schurVal_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) :
    schurVal A ℓ = 0 ↔ ∃ c : ℝ, ℓ = fun _ ↦ c := by
  constructor
  · intro hzero
    have hq := (dotProduct_schurDualVec hA ℓ).trans hzero
    have hw : schurDualVec A ℓ = 0 := by
      by_contra hne
      have hpos := hA.dotProduct_mulVec_pos hne
      rw [star_trivial, hq] at hpos; exact lt_irrefl 0 hpos
    have hAw : A *ᵥ schurDualVec A ℓ = 0 := by rw [hw, Matrix.mulVec_zero]
    rw [mulVec_schurDualVec hA] at hAw
    refine ⟨dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ ℓ) /
      dotProduct (fun _ ↦ 1) (A⁻¹ *ᵥ fun _ ↦ 1), funext fun i ↦ ?_⟩
    simpa using congrFun (sub_eq_zero.mp hAw) i
  · rintro ⟨c, rfl⟩
    have hd_ne : dotProduct (fun _ : ι ↦ (1 : ℝ)) (A⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
      (dotProduct_one_inv_mulVec_one_pos hA).ne'
    have hconst : (fun _ : ι ↦ c) = c • (fun _ : ι ↦ (1 : ℝ)) := by ext; simp
    rw [schurVal_def, hconst, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    field_simp [hd_ne]; ring

/-- `ellipsoidOptDir A ℓ α` always sums to zero. -/
theorem sum_ellipsoidOptDir_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) (α : ℝ) :
    ∑ i, ellipsoidOptDir A ℓ α i = 0 := by
  rw [ellipsoidOptDir_def]; split_ifs
  · change ∑ i, (Real.sqrt (α / schurVal A ℓ) • schurDualVec A ℓ) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [sum_schurDualVec hA ℓ, mul_zero]
  · simp

/-- `ellipsoidOptDir A ℓ α` satisfies the ellipsoid quadratic bound `≤ α` when `0 ≤ α`. -/
theorem dotProduct_ellipsoidOptDir_mulVec_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (ℓ : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    dotProduct (ellipsoidOptDir A ℓ α) (A *ᵥ ellipsoidOptDir A ℓ α) ≤ α := by
  rw [ellipsoidOptDir_def]; split_ifs with hγ
  · change dotProduct (Real.sqrt (α / schurVal A ℓ) • schurDualVec A ℓ)
        (A *ᵥ (Real.sqrt (α / schurVal A ℓ) • schurDualVec A ℓ)) ≤ α
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hα hγ.le), dotProduct_schurDualVec hA ℓ,
      div_mul_cancel₀ _ hγ.ne']
  · simpa using hα

/-- Exact objective value `dotProduct ℓ (ellipsoidOptDir A ℓ α) = Real.sqrt (α * schurVal A ℓ)`
for `0 ≤ α`. -/
theorem dotProduct_ellipsoidOptDir {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : dotProduct ℓ (ellipsoidOptDir A ℓ α) = Real.sqrt (α * schurVal A ℓ) := by
  rw [ellipsoidOptDir_def]; split_ifs with hγ
  · change dotProduct ℓ (Real.sqrt (α / schurVal A ℓ) • schurDualVec A ℓ) =
      Real.sqrt (α * schurVal A ℓ)
    rw [dotProduct_smul, smul_eq_mul,
      ← dotProduct_mulVec_schurDualVec hA (sum_schurDualVec hA ℓ) ℓ, dotProduct_schurDualVec hA ℓ]
    calc Real.sqrt (α / schurVal A ℓ) * schurVal A ℓ
        = Real.sqrt (α / schurVal A ℓ) * Real.sqrt (schurVal A ℓ ^ 2) := by
          rw [Real.sqrt_sq hγ.le]
      _ = Real.sqrt (α / schurVal A ℓ * schurVal A ℓ ^ 2) :=
          (Real.sqrt_mul (div_nonneg hα hγ.le) _).symm
      _ = Real.sqrt (α * schurVal A ℓ) := by congr 1; field_simp [hγ.ne']
  · simp [le_antisymm (not_lt.mp hγ) (schurVal_nonneg hA ℓ)]

/-- **Cauchy--Schwarz upper bound**: any zero-sum perturbation `Δ` in the `A`-ellipsoid of radius
`α` satisfies `dotProduct ℓ Δ ≤ Real.sqrt (α * schurVal A ℓ)`. -/
theorem dotProduct_le_sqrt_mul_schurVal {A : Matrix ι ι ℝ} (hA : A.PosDef) (ℓ : ι → ℝ)
    {α : ℝ} {Δ : ι → ℝ} (hsum : ∑ i, Δ i = 0) (hΔ : dotProduct Δ (A *ᵥ Δ) ≤ α) :
    dotProduct ℓ Δ ≤ Real.sqrt (α * schurVal A ℓ) := by
  have hcs := hA.star_dotProduct_mulVec_mul_le Δ (schurDualVec A ℓ)
  simp only [star_trivial] at hcs
  rw [dotProduct_mulVec_schurDualVec hA hsum ℓ, dotProduct_schurDualVec hA ℓ, ← sq] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right hΔ (schurVal_nonneg hA ℓ)))

/-- **Closed-form linear maximization over ellipsoid ∩ hyperplane** (`IsGreatest`): for `A.PosDef`,
`∑ i, p i = 1`, and `0 ≤ α`, the maximum of `q ↦ dotProduct ℓ q` over
`{q | ∑ i, q i = 1} ∩ ellipsoidSet p A α` is `dotProduct ℓ p + Real.sqrt (α * schurVal A ℓ)`. -/
theorem isGreatest_ellipsoid_hyperplane {A : Matrix ι ι ℝ} (hA : A.PosDef) {p : ι → ℝ}
    (hp : ∑ i, p i = 1) (ℓ : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsGreatest
      ((fun q : ι → ℝ ↦ dotProduct ℓ q) '' ({q : ι → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p A α))
      (dotProduct ℓ p + Real.sqrt (α * schurVal A ℓ)) := by
  refine ⟨⟨p + ellipsoidOptDir A ℓ α, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [Finset.sum_add_distrib, hp, sum_ellipsoidOptDir_eq_zero hA ℓ α]
  · rw [mem_ellipsoidSet_iff, add_sub_cancel_left]
    exact dotProduct_ellipsoidOptDir_mulVec_le hA ℓ hα
  · dsimp only; rw [dotProduct_add, dotProduct_ellipsoidOptDir hA ℓ hα]
  · rintro _ ⟨q, ⟨hq_sum, hq_ell⟩, rfl⟩
    have hq_sum' : ∑ i, q i = 1 := hq_sum
    have hbd := dotProduct_le_sqrt_mul_schurVal hA ℓ
      (by simp [Finset.sum_sub_distrib, hq_sum', hp]) (mem_ellipsoidSet_iff.mp hq_ell)
    have hsplit : dotProduct ℓ q = dotProduct ℓ p + dotProduct ℓ (q - p) := by
      rw [← dotProduct_add, add_sub_cancel]
    linarith

/-- Closed-form `sSup` identity for linear maximization over ellipsoid ∩ hyperplane. -/
theorem sSup_ellipsoid_hyperplane {A : Matrix ι ι ℝ} (hA : A.PosDef) {p : ι → ℝ}
    (hp : ∑ i, p i = 1) (ℓ : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    sSup
      ((fun q : ι → ℝ ↦ dotProduct ℓ q) '' ({q : ι → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p A α)) =
      dotProduct ℓ p + Real.sqrt (α * schurVal A ℓ) :=
  (isGreatest_ellipsoid_hyperplane hA hp ℓ hα).csSup_eq

/-- **Closed-form linear maximization over ellipsoid ∩ simplex** (`IsGreatest`) whenever the
spectral hyperplane relaxation condition holds. -/
theorem isGreatest_ellipsoidSimplexSet {A : Matrix ι ι ℝ} (hA : A.PosDef) {p : ι → ℝ}
    (hp : IsProbDist p) (ℓ : ι → ℝ) {lamMin α : ℝ} (hlam : 0 < lamMin)
    (hAmin : ∀ Δ, lamMin * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (A *ᵥ Δ)) (hα₀ : 0 ≤ α)
    (hα : Real.sqrt α ≤
      Real.sqrt lamMin * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    IsGreatest ((fun q : ι → ℝ ↦ dotProduct ℓ q) '' ellipsoidSimplexSet p A α)
      (dotProduct ℓ p + Real.sqrt (α * schurVal A ℓ)) := by
  rw [ellipsoidSimplexSet_eq_hyperplane_inter hp hlam hAmin hα₀ hα]
  exact isGreatest_ellipsoid_hyperplane hA hp.sum_eq_one ℓ hα₀

/-- Closed-form `sSup` identity for linear maximization over ellipsoid ∩ simplex whenever the
spectral hyperplane relaxation condition holds. -/
theorem sSup_ellipsoidSimplexSet {A : Matrix ι ι ℝ} (hA : A.PosDef) {p : ι → ℝ}
    (hp : IsProbDist p) (ℓ : ι → ℝ) {lamMin α : ℝ} (hlam : 0 < lamMin)
    (hAmin : ∀ Δ, lamMin * ∑ i, Δ i ^ 2 ≤ dotProduct Δ (A *ᵥ Δ)) (hα₀ : 0 ≤ α)
    (hα : Real.sqrt α ≤
      Real.sqrt lamMin * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    sSup ((fun q : ι → ℝ ↦ dotProduct ℓ q) '' ellipsoidSimplexSet p A α) =
      dotProduct ℓ p + Real.sqrt (α * schurVal A ℓ) :=
  (isGreatest_ellipsoidSimplexSet hA hp ℓ hlam hAmin hα₀ hα).csSup_eq

end PosDefAlgebra

end EllipsoidHyperplaneMax

/-! ### 4. Fisher--Pearson / SVP closed form and covariance identities -/

section FisherPearsonSVP

variable {ι : Type*}

/-- Explicit inverse of `fisherDiagMatrix p` when `∀ i, 0 < p i`. -/
theorem fisherDiagMatrix_inv [Fintype ι] [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (fisherDiagMatrix p)⁻¹ = Matrix.diagonal (fun i ↦ 2 * p i) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fisherDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := ι) using 2
  ext i; exact inv_mul_cancel₀ (mul_pos (by norm_num) (hp i)).ne'

/-- Specialization of `schurVal (fisherDiagMatrix p) ℓ` to `2 * Var_p(ℓ)`. -/
theorem schurVal_fisherDiagMatrix [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ) :
    schurVal (fisherDiagMatrix p) ℓ = 2 * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2 := by
  rw [schurVal_def, fisherDiagMatrix_inv hpos]
  simp only [Matrix.mulVec_diagonal, dotProduct, one_mul, mul_one]
  set m : ℝ := ∑ j, p j * ℓ j
  have h1 : (∑ i, 2 * p i) = 2 := by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
  have h2 : (∑ i, 2 * p i * ℓ i) = 2 * m := by simp only [mul_assoc, ← Finset.mul_sum, m]
  have h3 : (∑ i, ℓ i * (2 * p i * ℓ i)) = 2 * ∑ i, p i * ℓ i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hvar : (∑ i, p i * (ℓ i - m) ^ 2) = (∑ i, p i * ℓ i ^ 2) - m ^ 2 := by
    have hexp : ∀ i, p i * (ℓ i - m) ^ 2 = p i * ℓ i ^ 2 - 2 * m * (p i * ℓ i) + m ^ 2 * p i :=
      fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hp.sum_eq_one, mul_one]
    change (∑ i, p i * ℓ i ^ 2) - 2 * m * m + m ^ 2 = (∑ i, p i * ℓ i ^ 2) - m ^ 2; ring
  rw [h1, h2, h3, hvar]; ring

/-- Worst-case SVP Fisher--Pearson perturbation direction `φ_ℓ(p)` (zero when `Var_p(ℓ) = 0`). -/
noncomputable def svpWorstDir [Fintype ι] (p ℓ : ι → ℝ) : ι → ℝ :=
  fun i ↦ (ℓ i - ∑ j, p j * ℓ j) * p i / Real.sqrt (∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2)

/-- Definitional unfolding of `svpWorstDir`. -/
lemma svpWorstDir_def [Fintype ι] (p ℓ : ι → ℝ) : svpWorstDir p ℓ =
    fun i ↦ (ℓ i - ∑ j, p j * ℓ j) * p i / Real.sqrt (∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) :=
  rfl

/-- Coordinatewise evaluation of `svpWorstDir`. -/
@[simp, grind =]
lemma svpWorstDir_apply [Fintype ι] (p ℓ : ι → ℝ) (i : ι) : svpWorstDir p ℓ i =
    (ℓ i - ∑ j, p j * ℓ j) * p i / Real.sqrt (∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) := rfl

/-- `svpWorstDir p ℓ` sums to zero for every probability distribution `p`. -/
theorem sum_svpWorstDir_eq_zero [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) :
    ∑ i, svpWorstDir p ℓ i = 0 := by
  simp only [svpWorstDir_apply, ← Finset.sum_div]
  have hnum : (∑ i, (ℓ i - ∑ j, p j * ℓ j) * p i) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hp.sum_eq_one, mul_one, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hnum, zero_div]

/-- Unit Fisher--Pearson normalization `fisherChiSqSq p (svpWorstDir p ℓ) = 1 / 2` when
`Var_p(ℓ) > 0`. -/
theorem fisherChiSqSq_svpWorstDir [Fintype ι] (p ℓ : ι → ℝ)
    (hvar : 0 < ∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) :
    fisherChiSqSq p (svpWorstDir p ℓ) = 1 / 2 := by
  set m : ℝ := ∑ j, p j * ℓ j; set V : ℝ := ∑ j, p j * (ℓ j - m) ^ 2
  have hterm : ∀ i, (svpWorstDir p ℓ i) ^ 2 / p i = p i * (ℓ i - m) ^ 2 / V := fun i ↦ by
    rw [svpWorstDir_apply]
    change ((ℓ i - m) * p i / Real.sqrt V) ^ 2 / p i = p i * (ℓ i - m) ^ 2 / V
    rw [div_pow, Real.sq_sqrt hvar.le]
    by_cases hpi : p i = 0 <;> [simp [hpi]; field_simp [hpi]]
  rw [fisherChiSqSq_def]; simp only [hterm, ← Finset.sum_div]
  change (1 / 2 : ℝ) * (V / V) = 1 / 2; rw [div_self hvar.ne', mul_one]

/-- Equivalently, `‖√2 • svpWorstDir p ℓ‖_p^2 = 1` when `Var_p(ℓ) > 0`. -/
theorem fisherChiSqSq_sqrt_two_smul_svpWorstDir [Fintype ι] (p ℓ : ι → ℝ)
    (hvar : 0 < ∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) :
    fisherChiSqSq p (Real.sqrt 2 • svpWorstDir p ℓ) = 1 := by
  rw [fisherChiSqSq_smul, Real.sq_sqrt (by norm_num), fisherChiSqSq_svpWorstDir p ℓ hvar]; norm_num

/-- **Covariance directional identity**: `dotProduct ℓ' (svpWorstDir p ℓ)` equals
`Cov_p(ℓ', ℓ) / √Var_p(ℓ)`. -/
theorem dotProduct_svpWorstDir [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (ℓ' ℓ : ι → ℝ) :
    dotProduct ℓ' (svpWorstDir p ℓ) =
      (∑ i, p i * (ℓ' i - ∑ j, p j * ℓ' j) * (ℓ i - ∑ k, p k * ℓ k)) /
        Real.sqrt (∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) := by
  set m : ℝ := ∑ j, p j * ℓ j; set m' : ℝ := ∑ j, p j * ℓ' j
  set s : ℝ := Real.sqrt (∑ j, p j * (ℓ j - m) ^ 2)
  have hzero : ∑ i, p i * (ℓ i - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_mul, hp.sum_eq_one, one_mul,
      sub_self]
  have hrhs : (∑ i, p i * (ℓ' i - m') * (ℓ i - m)) = ∑ i, ℓ' i * ((ℓ i - m) * p i) := by
    have hsplit : ∀ i, p i * (ℓ' i - m') * (ℓ i - m) =
        ℓ' i * ((ℓ i - m) * p i) - m' * (p i * (ℓ i - m)) := fun i ↦ by ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  rw [dotProduct]
  change (∑ i, ℓ' i * ((ℓ i - m) * p i / s)) = (∑ i, p i * (ℓ' i - m') * (ℓ i - m)) / s
  have hterm : ∀ i, ℓ' i * ((ℓ i - m) * p i / s) = (ℓ' i * ((ℓ i - m) * p i)) / s :=
    fun i ↦ by ring
  simp_rw [hterm, ← Finset.sum_div, hrhs]

/-- Specializing `dotProduct_svpWorstDir` to `ℓ' = ℓ` yields `√Var_p(ℓ)`. -/
theorem dotProduct_self_svpWorstDir [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (ℓ : ι → ℝ) :
    dotProduct ℓ (svpWorstDir p ℓ) = Real.sqrt (∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2) := by
  rw [dotProduct_svpWorstDir hp ℓ ℓ]
  set V : ℝ := ∑ j, p j * (ℓ j - ∑ k, p k * ℓ k) ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)
  rw [Finset.sum_congr rfl (fun i _ ↦ by ring :
    ∀ i ∈ Finset.univ, p i * (ℓ i - ∑ j, p j * ℓ j) * (ℓ i - ∑ k, p k * ℓ k) =
      p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2)]
  rcases hV.eq_or_lt with h0 | hpos
  · simp [← h0]
  · calc V / Real.sqrt V = Real.sqrt V ^ 2 / Real.sqrt V := by rw [Real.sq_sqrt hV]
      _ = Real.sqrt V := by field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- Identification of `ellipsoidOptDir (fisherDiagMatrix p) ℓ α` with
`Real.sqrt (2 * α) • svpWorstDir p ℓ`. -/
theorem ellipsoidOptDir_fisherDiagMatrix [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ellipsoidOptDir (fisherDiagMatrix p) ℓ α = Real.sqrt (2 * α) • svpWorstDir p ℓ := by
  set m : ℝ := ∑ j, p j * ℓ j; set V : ℝ := ∑ j, p j * (ℓ j - m) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)
  rw [ellipsoidOptDir_def, schurVal_fisherDiagMatrix hp hpos ℓ]; split_ifs with hγ
  · have hV_pos : 0 < V := by linarith
    rw [fisherDiagMatrix_inv hpos]; ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal, dotProduct, one_mul, mul_one,
      smul_eq_mul, svpWorstDir_apply]
    have h1 : (∑ j, 2 * p j) = 2 := by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
    have h2 : (∑ j, 2 * p j * ℓ j) = 2 * m := by simp only [mul_assoc, ← Finset.mul_sum, m]
    rw [h1, h2, show 2 * m / 2 = m by ring]
    have hscale : Real.sqrt (α / (2 * V)) * 2 = Real.sqrt (2 * α) / Real.sqrt V := by
      nth_rw 2 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.sqrt_mul (div_nonneg hα (by positivity)),
        show α / (2 * V) * 2 ^ 2 = 2 * α / V by ring, Real.sqrt_div (by positivity)]
    change Real.sqrt (α / (2 * V)) * (2 * p i * ℓ i - m * (2 * p i)) =
      Real.sqrt (2 * α) * ((ℓ i - m) * p i / Real.sqrt V)
    rw [show 2 * p i * ℓ i - m * (2 * p i) = 2 * ((ℓ i - m) * p i) by ring, ← mul_assoc, hscale]
    ring
  · have hV0 : V = 0 := le_antisymm (by linarith) hV_nn
    ext i; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, svpWorstDir_apply]
    change 0 = Real.sqrt (2 * α) * ((ℓ i - m) * p i / Real.sqrt V)
    rw [hV0, Real.sqrt_zero, div_zero, mul_zero]

/-- **DRO / SVP equivalence (`IsGreatest`)** under the sharp Fisher--Pearson radius bound:
`p + √(2α) • svpWorstDir p ℓ` achieves the supremum of `q ↦ ∑ i, q i * ℓ i` over
`ellipsoidSimplexSet p (fisherDiagMatrix p) α`, equal to `∑ i, p i * ℓ i + √(2α * Var_p(ℓ))`. -/
theorem isGreatest_ellipsoidSimplexSet_fisherDiagMatrix [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    IsGreatest ((fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) '' ellipsoidSimplexSet p (fisherDiagMatrix p) α)
      (∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2)) ∧
      p + Real.sqrt (2 * α) • svpWorstDir p ℓ ∈ ellipsoidSimplexSet p (fisherDiagMatrix p) α ∧
      ∑ i, (p + Real.sqrt (2 * α) • svpWorstDir p ℓ) i * ℓ i =
        ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) := by
  have hA := posDef_fisherDiagMatrix hpos
  have hgreat := isGreatest_ellipsoid_hyperplane hA hp.sum_eq_one ℓ hα₀
  have hrelax := ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le hp hpos hα₀ hα
  have hfun : (fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) = fun q ↦ dotProduct ℓ q := by
    ext q; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hval : dotProduct ℓ p + Real.sqrt (α * schurVal (fisherDiagMatrix p) ℓ) =
      ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) := by
    rw [schurVal_fisherDiagMatrix hp hpos ℓ, dotProduct_comm]
    change ∑ i, p i * ℓ i + Real.sqrt (α * (2 * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2)) = _
    rw [← mul_assoc, mul_comm α 2]
  have hopt_mem :
      p + Real.sqrt (2 * α) • svpWorstDir p ℓ ∈ ellipsoidSimplexSet p (fisherDiagMatrix p) α := by
    rw [hrelax, ← ellipsoidOptDir_fisherDiagMatrix hp hpos ℓ hα₀]
    refine ⟨by simp [Finset.sum_add_distrib, hp.sum_eq_one,
        sum_ellipsoidOptDir_eq_zero hA ℓ α], ?_⟩
    rw [mem_ellipsoidSet_iff, add_sub_cancel_left]
    exact dotProduct_ellipsoidOptDir_mulVec_le hA ℓ hα₀
  have hopt_val : ∑ i, (p + Real.sqrt (2 * α) • svpWorstDir p ℓ) i * ℓ i =
      ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) := by
    have heq := congrArg (fun f ↦ f (p + ellipsoidOptDir (fisherDiagMatrix p) ℓ α)) hfun
    dsimp only at heq; rw [ellipsoidOptDir_fisherDiagMatrix hp hpos ℓ hα₀] at heq
    rw [heq, dotProduct_add, ← ellipsoidOptDir_fisherDiagMatrix hp hpos ℓ hα₀,
      dotProduct_ellipsoidOptDir hA ℓ hα₀, hval]
  rw [hfun]; exact ⟨hrelax ▸ hval ▸ hgreat, hopt_mem, hopt_val⟩

/-- Exact `sSup` identity for Fisher--Pearson / SVP DRO under the sharp radius bound. -/
theorem sSup_ellipsoidSimplexSet_fisherDiagMatrix [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    sSup ((fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) '' ellipsoidSimplexSet p (fisherDiagMatrix p) α) =
      ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) :=
  (isGreatest_ellipsoidSimplexSet_fisherDiagMatrix hp hpos ℓ hα₀ hα).1.csSup_eq

/-- DRO / SVP equivalence (`IsGreatest` and attainment) under
`Real.sqrt (2 * α) ≤ inf' p * inf' (fun i ↦ min (p i) (1 - p i))`. -/
theorem isGreatest_ellipsoidSimplexSet_fisherDiagMatrix_of_le_mul [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty p *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    IsGreatest ((fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) '' ellipsoidSimplexSet p (fisherDiagMatrix p) α)
      (∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2)) ∧
      p + Real.sqrt (2 * α) • svpWorstDir p ℓ ∈ ellipsoidSimplexSet p (fisherDiagMatrix p) α ∧
      ∑ i, (p + Real.sqrt (2 * α) • svpWorstDir p ℓ) i * ℓ i =
        ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) :=
  isGreatest_ellipsoidSimplexSet_fisherDiagMatrix hp hpos ℓ hα₀ (hα.trans (inf_mul_inf_min_le hp))

/-- Exact `sSup` identity for Fisher--Pearson / SVP DRO under
`Real.sqrt (2 * α) ≤ inf' p * inf' (fun i ↦ min (p i) (1 - p i))`. -/
theorem sSup_ellipsoidSimplexSet_fisherDiagMatrix_of_le_mul [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : IsProbDist p) (hpos : ∀ i, 0 < p i) (ℓ : ι → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : Real.sqrt (2 * α) ≤
      Finset.univ.inf' Finset.univ_nonempty p *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (p i) (1 - p i))) :
    sSup ((fun q : ι → ℝ ↦ ∑ i, q i * ℓ i) '' ellipsoidSimplexSet p (fisherDiagMatrix p) α) =
      ∑ i, p i * ℓ i + Real.sqrt (2 * α * ∑ i, p i * (ℓ i - ∑ j, p j * ℓ j) ^ 2) :=
  (isGreatest_ellipsoidSimplexSet_fisherDiagMatrix_of_le_mul hp hpos ℓ hα₀ hα).1.csSup_eq

end FisherPearsonSVP

/-! ### 5. Nontrivial `Fin 2` positive and negative witnesses -/

section Witnesses

private lemma isProbDist_binaryHalf : IsProbDist (binaryPrior (1 / 2)) :=
  isProbDist_binaryPrior (by norm_num) (by norm_num)

private lemma binaryHalf_pos (i : Fin 2) : 0 < binaryPrior (1 / 2) i := by
  fin_cases i <;> norm_num

private lemma inf_min_binaryHalf :
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ min (binaryPrior (1 / 2) i) (1 - binaryPrior (1 / 2) i)) = 1 / 2 :=
  le_antisymm
    ((Finset.inf'_le (fun i : Fin 2 ↦ min (binaryPrior (1 / 2) i) (1 - binaryPrior (1 / 2) i))
      (Finset.mem_univ 0)).trans_eq (by norm_num))
    ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ by fin_cases i <;> norm_num)

/-- Positive hyperplane-match witness on nontrivial `Fin 2`: at `p = binaryPrior (1 / 2)` and
`α = 1 / 32`, `ellipsoidSimplexSet` equals the affine hyperplane intersection. -/
theorem ellipsoidSimplexSet_finTwo_eq_witness :
    ellipsoidSimplexSet (binaryPrior (1 / 2)) (fisherDiagMatrix (binaryPrior (1 / 2))) (1 / 32) =
      {p' : Fin 2 → ℝ | ∑ i, p' i = 1} ∩
        ellipsoidSet (binaryPrior (1 / 2)) (fisherDiagMatrix (binaryPrior (1 / 2))) (1 / 32) := by
  refine ellipsoidSimplexSet_fisherDiagMatrix_eq_of_le_mul isProbDist_binaryHalf binaryHalf_pos
    (by norm_num) ?_
  have hinf_p : Finset.univ.inf' Finset.univ_nonempty (binaryPrior (1 / 2)) = 1 / 2 :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by norm_num))
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ by fin_cases i <;> norm_num)
  rw [hinf_p, inf_min_binaryHalf, show (2 : ℝ) * (1 / 32) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Positive strict-attainment witness on nontrivial `Fin 2`: for
`ℓ = fun i ↦ if i = 0 then 1 else 0` at `p = binaryPrior (1 / 2)` and `α = 1 / 32`, the SVP
supremum equals `5 / 8 > 1 / 2` and is attained at `binaryPrior (5 / 8)`. -/
theorem sSup_ellipsoidSimplexSet_finTwo_witness :
    let p := binaryPrior (1 / 2)
    let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    sSup ((fun q : Fin 2 → ℝ ↦ ∑ i, q i * ℓ i) ''
        ellipsoidSimplexSet p (fisherDiagMatrix p) (1 / 32)) = 5 / 8 ∧
      binaryPrior (5 / 8) ∈ ellipsoidSimplexSet p (fisherDiagMatrix p) (1 / 32) ∧
      ∑ i, binaryPrior (5 / 8) i * ℓ i = 5 / 8 ∧ ∑ i, p i * ℓ i < 5 / 8 := by
  dsimp only; set p := binaryPrior (1 / 2); set ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hsup : sSup ((fun q : Fin 2 → ℝ ↦ ∑ i, q i * ℓ i) ''
      ellipsoidSimplexSet p (fisherDiagMatrix p) (1 / 32)) = 5 / 8 := by
    rw [sSup_ellipsoidSimplexSet_fisherDiagMatrix isProbDist_binaryHalf binaryHalf_pos ℓ
      (by norm_num) (by rw [inf_min_binaryHalf,
        show (2 : ℝ) * (1 / 32) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)]
    simp only [Fin.sum_univ_two, ℓ, binaryPrior_zero, binaryPrior_one]
    norm_num [p]; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hsup, ?_, by simp, by simp [p]; norm_num⟩
  rw [mem_ellipsoidSimplexSet_iff]
  refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), ?_⟩
  rw [dotProduct_mulVec_fisherDiagMatrix, fisherChiSqSq_def, Fin.sum_univ_two]; norm_num [p]

/-- Negative boundary-exceedance witness on nontrivial `Fin 2`: when `α = 2` exceeds the
threshold at `p = binaryPrior (1 / 2)`, `binaryPrior (3 / 2)` lies in the hyperplane--ellipsoid
intersection but not in `ellipsoidSimplexSet`, so the two sets are distinct. -/
theorem ellipsoidSimplexSet_finTwo_ne_hyperplane_witness :
    let p := binaryPrior (1 / 2)
    binaryPrior (3 / 2) ∈ {q : Fin 2 → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) 2 ∧
      binaryPrior (3 / 2) ∉ ellipsoidSimplexSet p (fisherDiagMatrix p) 2 ∧
      ellipsoidSimplexSet p (fisherDiagMatrix p) 2 ≠
        {q : Fin 2 → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) 2 := by
  dsimp only; set p := binaryPrior (1 / 2)
  have hmem_hyp : binaryPrior (3 / 2) ∈
      {q : Fin 2 → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) 2 := by
    refine ⟨by simp, ?_⟩
    rw [mem_ellipsoidSet_iff, dotProduct_mulVec_fisherDiagMatrix, fisherChiSqSq_def,
      Fin.sum_univ_two]; norm_num [p]
  have hnot_mem : binaryPrior (3 / 2) ∉ ellipsoidSimplexSet p (fisherDiagMatrix p) 2 := by
    intro hmem
    have h1 := (mem_ellipsoidSimplexSet_iff.mp hmem).1.nonneg 1
    simp only [binaryPrior_one] at h1; linarith
  exact ⟨hmem_hyp, hnot_mem, fun heq ↦ hnot_mem (heq.symm ▸ hmem_hyp)⟩

/-- Constant-objective degeneracy witness on nontrivial `Fin 2`: for `ℓ = fun _ ↦ 3`,
`schurVal = 0`, `ellipsoidOptDir = 0`, and `svpWorstDir = 0`. -/
theorem schurVal_finTwo_const_witness :
    let p := binaryPrior (1 / 2)
    let ℓ : Fin 2 → ℝ := fun _ ↦ 3
    schurVal (fisherDiagMatrix p) ℓ = 0 ∧
      ellipsoidOptDir (fisherDiagMatrix p) ℓ (1 / 32) = 0 ∧ svpWorstDir p ℓ = 0 := by
  dsimp only; set p := binaryPrior (1 / 2); set ℓ : Fin 2 → ℝ := fun _ ↦ 3
  have hschur : schurVal (fisherDiagMatrix p) ℓ = 0 :=
    (schurVal_eq_zero_iff (posDef_fisherDiagMatrix binaryHalf_pos) ℓ).mpr ⟨3, rfl⟩
  have hopt : ellipsoidOptDir (fisherDiagMatrix p) ℓ (1 / 32) = 0 := by
    rw [ellipsoidOptDir_def, hschur]; simp
  have hsvp : svpWorstDir p ℓ = 0 := by
    ext i; simp only [Pi.zero_apply, svpWorstDir_apply, Fin.sum_univ_two, ℓ, p,
      binaryPrior_zero, binaryPrior_one]; norm_num
  exact ⟨hschur, hopt, hsvp⟩

/-- Existential nontrivial positive witness exhibiting strict attainment above nominal mean and
hyperplane-relaxation equality on a nontrivial finite type. -/
theorem exists_nontrivial_ellipsoidSimplex_strict :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (_ : DecidableEq ι) (p ℓ : ι → ℝ) (α : ℝ),
      IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < α ∧
      ellipsoidSimplexSet p (fisherDiagMatrix p) α =
        {q : ι → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) α ∧
      ∑ i, p i * ℓ i <
        sSup ((fun q ↦ ∑ i, q i * ℓ i) '' ellipsoidSimplexSet p (fisherDiagMatrix p) α) := by
  have hw := sSup_ellipsoidSimplexSet_finTwo_witness
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, binaryPrior (1 / 2),
    fun i ↦ if i = 0 then 1 else 0, 1 / 32, isProbDist_binaryHalf, binaryHalf_pos,
    by norm_num, ellipsoidSimplexSet_finTwo_eq_witness, hw.1.symm ▸ hw.2.2.2⟩

/-- Existential nontrivial negative witness exhibiting failure of hyperplane relaxation when the
radius `α` exceeds the simplex boundary threshold. -/
theorem exists_nontrivial_ellipsoidSimplex_hyperplane_ne :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι) (_ : DecidableEq ι) (p : ι → ℝ) (α : ℝ),
      IsProbDist p ∧ (∀ i, 0 < p i) ∧ 0 < α ∧
      ellipsoidSimplexSet p (fisherDiagMatrix p) α ≠
        {q : ι → ℝ | ∑ i, q i = 1} ∩ ellipsoidSet p (fisherDiagMatrix p) α :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, binaryPrior (1 / 2), 2,
    isProbDist_binaryHalf, binaryHalf_pos, by norm_num,
    ellipsoidSimplexSet_finTwo_ne_hyperplane_witness.2.2⟩

end Witnesses

end Optimization.EllipsoidSimplex
