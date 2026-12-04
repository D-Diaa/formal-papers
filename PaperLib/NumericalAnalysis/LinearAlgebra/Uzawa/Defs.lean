module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual

/-!
# Uzawa Operators, Mixed Residual Saddle-Point Systems, and Double Ritz Energies

Foundational Hilbert-space theory for minimal-residual mixed saddle-point systems and their
Double Ritz variational reformulations:

1. **Riesz-transported Uzawa operators**: the forward operator `uzawaForward`, its Hilbert-space
   adjoint `uzawaAdjoint` (characterized via `b.flip`), and the self-adjoint positive-definite
   normal Gram operator `uzawaGram`.
2. **Two-sided bilinear bounds, energies, and saddle-point predicate**: `IsInfSupBounded`,
   `minResEnergy`, `IsMixedResidualSaddlePoint`, `residualRitzEnergy`, and `primalRitzEnergy` with
   unfolding, `@[simp, grind =]`, projection, and norm/inner-product APIs.
3. **Existence, uniqueness, and Double Ritz equivalence**: minimal-residual variational
   equivalence and unique solvability (reusing `MinimalResidual` and `SaddlePoint.Basic`),
   vanishing of the residual multiplier under `IsAdjointNondegenerate`, and global quadratic
   characterizations of the residual and primal Ritz minimizers.

## Main definitions

- `PaperLib.ContinuousLinearMap.IsInfSupBounded`, `PaperLib.ContinuousLinearMap.minResEnergy`,
  `PaperLib.ContinuousLinearMap.residualRitzEnergy`,
  `PaperLib.ContinuousLinearMap.IsMixedResidualSaddlePoint`,
  `PaperLib.ContinuousLinearMap.uzawaForward`, `PaperLib.ContinuousLinearMap.primalRitzEnergy`,
  `PaperLib.ContinuousLinearMap.uzawaAdjoint`, `PaperLib.ContinuousLinearMap.uzawaGram`,
  `PaperLib.ContinuousLinearMap.diagInfSupWitness`.

## Main results

- `PaperLib.ContinuousLinearMap.uzawaAdjoint_eq_toDual_symm_flip`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_uzawaGram`.
- `PaperLib.ContinuousLinearMap.isMixedResidualSaddlePoint_iff_isMin_minResEnergy`,
  `PaperLib.ContinuousLinearMap.existsUnique_isMixedResidualSaddlePoint`,
  `PaperLib.ContinuousLinearMap.isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate`,
  `PaperLib.ContinuousLinearMap.residualRitzEnergy_isMin_iff`,
  `PaperLib.ContinuousLinearMap.residualRitzEnergy_isMin_iff_eq`,
  `PaperLib.ContinuousLinearMap.existsUnique_min_residualRitzEnergy`,
  `PaperLib.ContinuousLinearMap.primalRitzEnergy_isMin_iff`,
  `PaperLib.ContinuousLinearMap.primalRitzEnergy_isMin_iff_eq`,
  `PaperLib.ContinuousLinearMap.existsUnique_min_primalRitzEnergy`.
- `PaperLib.ContinuousLinearMap.diagInfSupWitness_isInfSupBounded`,
  `PaperLib.ContinuousLinearMap.diagInfSupWitness_isAdjointNondegenerate`,
  `PaperLib.ContinuousLinearMap.not_isInfSupBounded_degenerateInfSupWitness`,
  `PaperLib.ContinuousLinearMap.exists_isMixedResidualSaddlePoint_fst_ne_zero`.

## References

- J. H. Bramble, J. E. Pasciak, and A. T. Vassilev, *Analysis of the inexact Uzawa algorithm for
  saddle point problems*, SIAM J. Numer. Anal. 34 (1997), 1072--1092,
  `doi:10.1137/s0036142994273343`.
- H. C. Elman and G. H. Golub, *Inexact and preconditioned Uzawa algorithms for saddle point
  problems*, SIAM J. Numer. Anal. 31 (1994), 1645--1661, `doi:10.1137/0731085`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

private lemma eq_zero_of_forall_add_sq_nonneg {a c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * c) : a = 0 := by
  by_contra hne
  have hpos : 0 < |c| + 1 := by positivity
  have hmul := mul_nonneg (h (-a / (2 * (|c| + 1)))) (sq_nonneg (2 * (|c| + 1)))
  have hid : (-a / (2 * (|c| + 1)) * a + (-a / (2 * (|c| + 1))) ^ 2 * c) *
      (2 * (|c| + 1)) ^ 2 = a ^ 2 * (c - 2 * (|c| + 1)) := by field_simp; ring
  have hneg : c - 2 * (|c| + 1) < 0 := by linarith [le_abs_self c, abs_nonneg c]
  nlinarith [sq_pos_of_ne_zero hne]

/-! ### 1. Two-Sided Bilinear Bounds, Minimal Residual Energy, and Residual Ritz Energy -/

section Seminormed

variable {U V : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two-sided inf–sup and continuity bounds `m * ‖u‖ ≤ ‖b u‖ ≤ M * ‖u‖` with `0 < m ≤ M` for
`b : U →L[ℝ] StrongDual ℝ V`. -/
def IsInfSupBounded (b : U →L[ℝ] StrongDual ℝ V) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ u : U, m * ‖u‖ ≤ ‖b u‖ ∧ ‖b u‖ ≤ M * ‖u‖

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsInfSupBounded`. -/
lemma isInfSupBounded_def (b : U →L[ℝ] StrongDual ℝ V) (m M : ℝ) :
    IsInfSupBounded b m M =
      (0 < m ∧ m ≤ M ∧ ∀ u : U, m * ‖u‖ ≤ ‖b u‖ ∧ ‖b u‖ ≤ M * ‖u‖) := by rfl

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.IsInfSupBounded`. -/
@[grind =]
lemma isInfSupBounded_iff {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ} :
    IsInfSupBounded b m M ↔
      0 < m ∧ m ≤ M ∧ ∀ u : U, m * ‖u‖ ≤ ‖b u‖ ∧ ‖b u‖ ≤ M * ‖u‖ := by rfl

lemma IsInfSupBounded.pos_left {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) : 0 < m := hb.1

lemma IsInfSupBounded.le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) : m ≤ M := hb.2.1

lemma IsInfSupBounded.pos_right {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) : 0 < M := lt_of_lt_of_le hb.1 hb.2.1

lemma IsInfSupBounded.mul_norm_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (u : U) : m * ‖u‖ ≤ ‖b u‖ := (hb.2.2 u).1

lemma IsInfSupBounded.norm_apply_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (u : U) : ‖b u‖ ≤ M * ‖u‖ := (hb.2.2 u).2

/-- Operator-norm bound `‖b‖ ≤ M` implied by `IsInfSupBounded b m M`. -/
lemma IsInfSupBounded.opNorm_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) : ‖b‖ ≤ M :=
  opNorm_le_bound _ hb.pos_right.le hb.norm_apply_le

/-- Extracting `SatisfiesInfSupWith m` from `IsInfSupBounded m M`. -/
lemma IsInfSupBounded.toSatisfiesInfSupWith {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) : b.SatisfiesInfSupWith m :=
  satisfiesInfSupWith_iff.mpr ⟨hb.pos_left, hb.mul_norm_le⟩

/-- Widening two-sided bounds preserves `IsInfSupBounded`. -/
lemma IsInfSupBounded.mono {b : U →L[ℝ] StrongDual ℝ V} {m M m' M' : ℝ}
    (hb : IsInfSupBounded b m M) (hm' : 0 < m') (hle₁ : m' ≤ m) (hle₂ : M ≤ M') :
    IsInfSupBounded b m' M' :=
  ⟨hm', hle₁.trans (hb.le.trans hle₂), fun u ↦
    ⟨(mul_le_mul_of_nonneg_right hle₁ (norm_nonneg u)).trans (hb.mul_norm_le u),
      (hb.norm_apply_le u).trans (mul_le_mul_of_nonneg_right hle₂ (norm_nonneg u))⟩⟩

/-- Every `b : U →L[ℝ] StrongDual ℝ V` satisfying `SatisfiesInfSupWith m` satisfies
`IsInfSupBounded m (max m ‖b‖)`. -/
lemma IsInfSupBounded.of_satisfiesInfSupWith {b : U →L[ℝ] StrongDual ℝ V} {m : ℝ}
    (hb : b.SatisfiesInfSupWith m) : IsInfSupBounded b m (max m ‖b‖) :=
  ⟨hb.pos, le_max_left m ‖b‖, fun u ↦ ⟨hb.mul_norm_le u,
    (b.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_right m ‖b‖) (norm_nonneg u))⟩⟩

/-- Minimal-residual least-squares energy `J(u) = (1 / 2) * ‖b u - ℓ‖ ^ 2`. -/
def minResEnergy (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖b u - ℓ‖ ^ 2

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.minResEnergy`. -/
lemma minResEnergy_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) :
    minResEnergy b ℓ u = (1 / 2 : ℝ) * ‖b u - ℓ‖ ^ 2 := by rfl

/-- Nonnegativity of `PaperLib.ContinuousLinearMap.minResEnergy`. -/
lemma minResEnergy_nonneg (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) :
    0 ≤ minResEnergy b ℓ u := by
  rw [minResEnergy_def]
  positivity

/-- Comparing `minResEnergy` is equivalent to comparing the residual dual norms `‖b u - ℓ‖`. -/
theorem minResEnergy_le_iff_norm_sub_le (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u w : U) :
    minResEnergy b ℓ u ≤ minResEnergy b ℓ w ↔ ‖b u - ℓ‖ ≤ ‖b w - ℓ‖ := by
  rw [minResEnergy_def, minResEnergy_def]
  constructor
  · intro h
    have hsq : ‖b u - ℓ‖ ^ 2 ≤ ‖b w - ℓ‖ ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro h
    have hsq : ‖b u - ℓ‖ ^ 2 ≤ ‖b w - ℓ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith

/-- Residual Ritz quadratic functional `L_res(u; ρ) = (1 / 2) * ‖ρ‖ ^ 2 - ℓ ρ + b u ρ`. -/
def residualRitzEnergy (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) (ρ : V) : ℝ :=
  (1 / 2 : ℝ) * ‖ρ‖ ^ 2 - ℓ ρ + b u ρ

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.residualRitzEnergy`. -/
lemma residualRitzEnergy_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u : U) (ρ : V) :
    residualRitzEnergy b ℓ u ρ = (1 / 2 : ℝ) * ‖ρ‖ ^ 2 - ℓ ρ + b u ρ := by rfl

end Seminormed

section NormedTrial

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a nontrivial normed space `U`, `SatisfiesInfSupWith m` gives `IsInfSupBounded m ‖b‖`. -/
lemma IsInfSupBounded.of_satisfiesInfSupWith_of_nontrivial [Nontrivial U]
    {b : U →L[ℝ] StrongDual ℝ V} {m : ℝ} (hb : b.SatisfiesInfSupWith m) :
    IsInfSupBounded b m ‖b‖ :=
  ⟨hb.pos, (satisfiesInfSupWith_iff_le_infSupConstant.mp hb).2.trans b.infSupConstant_le_norm,
    fun u ↦ ⟨hb.mul_norm_le u, b.le_opNorm u⟩⟩

end NormedTrial

section TestInner

variable {U V : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Mixed residual saddle-point predicate for `(b, ℓ)` at `(r, u) : V × U`:
`⟪r, v⟫_ℝ + b u v = ℓ v` for all `v : V`, and `b w r = 0` for all `w : U`. -/
def IsMixedResidualSaddlePoint (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (r : V) (u : U) : Prop :=
  (∀ v : V, ⟪r, v⟫_ℝ + b u v = ℓ v) ∧ ∀ w : U, b w r = 0

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsMixedResidualSaddlePoint`. -/
lemma isMixedResidualSaddlePoint_def (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (r : V) (u : U) :
    IsMixedResidualSaddlePoint b ℓ r u =
      ((∀ v : V, ⟪r, v⟫_ℝ + b u v = ℓ v) ∧ ∀ w : U, b w r = 0) := by rfl

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.IsMixedResidualSaddlePoint`. -/
@[grind =]
lemma isMixedResidualSaddlePoint_iff {b : U →L[ℝ] StrongDual ℝ V} {ℓ : StrongDual ℝ V}
    {r : V} {u : U} :
    IsMixedResidualSaddlePoint b ℓ r u ↔
      (∀ v : V, ⟪r, v⟫_ℝ + b u v = ℓ v) ∧ ∀ w : U, b w r = 0 := by rfl

lemma IsMixedResidualSaddlePoint.residual_eq {b : U →L[ℝ] StrongDual ℝ V} {ℓ : StrongDual ℝ V}
    {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) (v : V) :
    ⟪r, v⟫_ℝ + b u v = ℓ v := h.1 v

lemma IsMixedResidualSaddlePoint.adjoint_eq_zero {b : U →L[ℝ] StrongDual ℝ V}
    {ℓ : StrongDual ℝ V} {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) (w : U) :
    b w r = 0 := h.2 w

/-- Under adjoint-nondegeneracy, the residual multiplier `r` of any mixed residual saddle point
vanishes identically. -/
theorem isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate
    {b : U →L[ℝ] StrongDual ℝ V} (hnd : b.IsAdjointNondegenerate)
    {ℓ : StrongDual ℝ V} {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) :
    r = 0 :=
  isAdjointNondegenerate_iff.mp hnd r h.adjoint_eq_zero

/-- Under adjoint-nondegeneracy, the primal component `u` of any mixed residual saddle point
solves `b u = ℓ`. -/
theorem isMixedResidualSaddlePoint_apply_eq_of_isAdjointNondegenerate
    {b : U →L[ℝ] StrongDual ℝ V} (hnd : b.IsAdjointNondegenerate)
    {ℓ : StrongDual ℝ V} {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) :
    b u = ℓ := by
  have hr : r = 0 := isMixedResidualSaddlePoint_fst_eq_zero_of_isAdjointNondegenerate hnd h
  ext v
  simpa [hr] using h.residual_eq v

/-- Variational first-order characterization of global minimizers of `residualRitzEnergy`. -/
theorem residualRitzEnergy_isMin_iff (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) (r : V) :
    (∀ ρ : V, residualRitzEnergy b ℓ u r ≤ residualRitzEnergy b ℓ u ρ) ↔
      ∀ v : V, ⟪r, v⟫_ℝ = ℓ v - b u v := by
  constructor
  · intro hmin v
    have hquad : ∀ t : ℝ, 0 ≤ t * (⟪r, v⟫_ℝ - (ℓ v - b u v)) +
        t ^ 2 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := fun t ↦ by
      have hle := hmin (r + t • v)
      rw [residualRitzEnergy_def, residualRitzEnergy_def, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, inner_smul_right, map_add, map_smul, smul_eq_mul, map_add, map_smul,
        smul_eq_mul] at hle
      have hsq : (|t| * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    exact sub_eq_zero.mp (eq_zero_of_forall_add_sq_nonneg hquad)
  · intro hr ρ
    rw [residualRitzEnergy_def, residualRitzEnergy_def]
    have hdiff : (1 / 2 : ℝ) * ‖ρ‖ ^ 2 - ℓ ρ + b u ρ -
        ((1 / 2 : ℝ) * ‖r‖ ^ 2 - ℓ r + b u r) = (1 / 2 : ℝ) * ‖ρ - r‖ ^ 2 := by
      have hρ := hr ρ
      have hr0 := hr r
      rw [real_inner_self_eq_norm_sq] at hr0
      rw [norm_sub_sq_real, real_inner_comm r ρ]
      linarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖ρ - r‖ ^ 2 := by positivity
    linarith

end TestInner

section TestHilbert

variable {U V : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Canonical Riesz-transported forward operator `R_V⁻¹ ∘ b : U →L[ℝ] V`. -/
def uzawaForward (b : U →L[ℝ] StrongDual ℝ V) : U →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.uzawaForward`. -/
lemma uzawaForward_def (b : U →L[ℝ] StrongDual ℝ V) :
    uzawaForward b =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b :=
  by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.uzawaForward`. -/
@[simp, grind =]
lemma uzawaForward_apply (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    uzawaForward b u = (InnerProductSpace.toDual ℝ V).symm (b u) := by rfl

/-- Inner-product characterization `⟪uzawaForward b u, v⟫_ℝ = b u v`. -/
theorem inner_uzawaForward (b : U →L[ℝ] StrongDual ℝ V) (u : U) (v : V) :
    ⟪uzawaForward b u, v⟫_ℝ = b u v := by
  rw [uzawaForward_apply, InnerProductSpace.toDual_symm_apply]

/-- Characterization of `uzawaForward b u = r` via inner products against `V`. -/
theorem uzawaForward_apply_eq_iff (b : U →L[ℝ] StrongDual ℝ V) (u : U) (r : V) :
    uzawaForward b u = r ↔ ∀ v : V, ⟪r, v⟫_ℝ = b u v := by
  refine ⟨fun h v ↦ h ▸ inner_uzawaForward b u v, fun h ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  rw [inner_uzawaForward b, h v]

/-- Isometry of `uzawaForward b u`: `‖uzawaForward b u‖ = ‖b u‖`. -/
lemma norm_uzawaForward_apply (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    ‖uzawaForward b u‖ = ‖b u‖ := by
  rw [uzawaForward_apply, LinearIsometryEquiv.norm_map]

/-- Operator norm of `uzawaForward b`: `‖uzawaForward b‖ = ‖b‖`. -/
@[simp]
theorem opNorm_uzawaForward (b : U →L[ℝ] StrongDual ℝ V) :
    ‖uzawaForward b‖ = ‖b‖ :=
  le_antisymm
    (opNorm_le_bound _ (norm_nonneg b) fun u ↦ by
      rw [norm_uzawaForward_apply]; exact b.le_opNorm u)
    (opNorm_le_bound _ (norm_nonneg (uzawaForward b)) fun u ↦ by
      rw [← norm_uzawaForward_apply b u]; exact (uzawaForward b).le_opNorm u)

/-- Operator-norm bound `‖uzawaForward b u‖ ≤ ‖b‖ * ‖u‖`. -/
theorem norm_uzawaForward_apply_le (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    ‖uzawaForward b u‖ ≤ ‖b‖ * ‖u‖ := by
  rw [norm_uzawaForward_apply]
  exact b.le_opNorm u

/-- Riesz representation of the residual component `r = R_V⁻¹ (ℓ - b u)` of a mixed residual
saddle point. -/
theorem IsMixedResidualSaddlePoint.eq_toDual_symm {b : U →L[ℝ] StrongDual ℝ V}
    {ℓ : StrongDual ℝ V} {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) :
    r = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, sub_apply]
  linarith [h.residual_eq v]

/-- Exact quadratic expansion of `minResEnergy` around `u : U`. -/
theorem minResEnergy_expand (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V) (u w : U) :
    minResEnergy b ℓ w =
      minResEnergy b ℓ u - b (w - u) ((InnerProductSpace.toDual ℝ V).symm (ℓ - b u)) +
        (1 / 2 : ℝ) * ‖b (w - u)‖ ^ 2 := by
  let r : V := (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)
  have hr_norm : ‖r‖ = ‖b u - ℓ‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
  have hdiff_norm : ‖b w - ℓ‖ = ‖uzawaForward b (w - u) - r‖ := by
    rw [show b w - ℓ = b (w - u) - (ℓ - b u) by rw [map_sub]; abel]
    rw [← (InnerProductSpace.toDual ℝ V).symm.norm_map (b (w - u) - (ℓ - b u)), map_sub]
    rfl
  rw [minResEnergy_def, minResEnergy_def, hdiff_norm, norm_sub_sq_real, hr_norm,
    norm_uzawaForward_apply, inner_uzawaForward b (w - u) r]
  ring

/-- Completing the square for `residualRitzEnergy` around `r̂ = R_V⁻¹ (ℓ - b u)`. -/
theorem residualRitzEnergy_eq_sq (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) (ρ : V) :
    residualRitzEnergy b ℓ u ρ =
      (1 / 2 : ℝ) * ‖ρ - (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(InnerProductSpace.toDual ℝ V).symm (ℓ - b u)‖ ^ 2 := by
  let rHat : V := (InnerProductSpace.toDual ℝ V).symm (ℓ - b u)
  have hrHat : ⟪rHat, ρ⟫_ℝ = ℓ ρ - b u ρ := by
    rw [InnerProductSpace.toDual_symm_apply, sub_apply]
  rw [residualRitzEnergy_def, norm_sub_sq_real, real_inner_comm rHat ρ, hrHat]
  ring

/-- Explicit characterization of the unique global minimizer of `residualRitzEnergy`. -/
theorem residualRitzEnergy_isMin_iff_eq (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) (r : V) :
    (∀ ρ : V, residualRitzEnergy b ℓ u r ≤ residualRitzEnergy b ℓ u ρ) ↔
      r = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) := by
  rw [residualRitzEnergy_isMin_iff]
  refine ⟨fun h ↦ ext_inner_right ℝ fun v ↦ ?_, fun hr v ↦ ?_⟩
  · rw [h v, InnerProductSpace.toDual_symm_apply, sub_apply]
  · rw [hr, InnerProductSpace.toDual_symm_apply, sub_apply]

/-- Existence and uniqueness of the global minimizer of `residualRitzEnergy`. -/
theorem existsUnique_min_residualRitzEnergy (b : U →L[ℝ] StrongDual ℝ V) (ℓ : StrongDual ℝ V)
    (u : U) :
    ∃! r : V, ∀ ρ : V, residualRitzEnergy b ℓ u r ≤ residualRitzEnergy b ℓ u ρ :=
  ⟨(InnerProductSpace.toDual ℝ V).symm (ℓ - b u),
    (residualRitzEnergy_isMin_iff_eq b ℓ u _).mpr rfl,
    fun _ hr ↦ (residualRitzEnergy_isMin_iff_eq b ℓ u _).mp hr⟩

end TestHilbert

/-! ### 2. Primal Ritz Energy -/

section TrialInner

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Primal Ritz quadratic functional
`L_pri(uPrev, r; w) = (1 / 2) * ‖w‖ ^ 2 - τ * b w r - ⟪uPrev, w⟫_ℝ`. -/
def primalRitzEnergy (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U) (r : V) (w : U) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 - τ * b w r - ⟪uPrev, w⟫_ℝ

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.primalRitzEnergy`. -/
lemma primalRitzEnergy_def (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U) (r : V) (w : U) :
    primalRitzEnergy b τ uPrev r w = (1 / 2 : ℝ) * ‖w‖ ^ 2 - τ * b w r - ⟪uPrev, w⟫_ℝ := by rfl

/-- Variational first-order characterization of global minimizers of `primalRitzEnergy`. -/
theorem primalRitzEnergy_isMin_iff (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U)
    (r : V) (uNext : U) :
    (∀ w : U, primalRitzEnergy b τ uPrev r uNext ≤ primalRitzEnergy b τ uPrev r w) ↔
      ∀ w : U, ⟪uNext, w⟫_ℝ = ⟪uPrev, w⟫_ℝ + τ * b w r := by
  constructor
  · intro hmin w
    have hquad : ∀ t : ℝ, 0 ≤ t * (⟪uNext, w⟫_ℝ - (⟪uPrev, w⟫_ℝ + τ * b w r)) +
        t ^ 2 * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := fun t ↦ by
      have hle := hmin (uNext + t • w)
      rw [primalRitzEnergy_def, primalRitzEnergy_def, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, inner_smul_right, map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, inner_add_right, inner_smul_right] at hle
      have hsq : (|t| * ‖w‖) ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    exact sub_eq_zero.mp (eq_zero_of_forall_add_sq_nonneg hquad)
  · intro hu w
    rw [primalRitzEnergy_def, primalRitzEnergy_def]
    have hdiff : (1 / 2 : ℝ) * ‖w‖ ^ 2 - τ * b w r - ⟪uPrev, w⟫_ℝ -
        ((1 / 2 : ℝ) * ‖uNext‖ ^ 2 - τ * b uNext r - ⟪uPrev, uNext⟫_ℝ) =
        (1 / 2 : ℝ) * ‖w - uNext‖ ^ 2 := by
      have hw := hu w
      have hu0 := hu uNext
      rw [real_inner_self_eq_norm_sq] at hu0
      rw [norm_sub_sq_real, real_inner_comm uNext w]
      linarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖w - uNext‖ ^ 2 := by positivity
    linarith

end TrialInner

section TrialHilbert

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Completing the square for `primalRitzEnergy` around `û = uPrev + τ • R_U⁻¹ (b.flip r)`. -/
theorem primalRitzEnergy_eq_sq (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U) (r : V)
    (w : U) :
    primalRitzEnergy b τ uPrev r w =
      (1 / 2 : ℝ) * ‖w - (uPrev + τ • (InnerProductSpace.toDual ℝ U).symm (b.flip r))‖ ^ 2 -
        (1 / 2 : ℝ) * ‖uPrev + τ • (InnerProductSpace.toDual ℝ U).symm (b.flip r)‖ ^ 2 := by
  let uHat : U := uPrev + τ • (InnerProductSpace.toDual ℝ U).symm (b.flip r)
  have huHat : ⟪uHat, w⟫_ℝ = ⟪uPrev, w⟫_ℝ + τ * b w r := by
    rw [inner_add_left, inner_smul_left, conj_trivial, InnerProductSpace.toDual_symm_apply,
      flip_apply]
  rw [primalRitzEnergy_def, norm_sub_sq_real, real_inner_comm uHat w, huHat]
  ring

/-- Explicit characterization of the unique global minimizer of `primalRitzEnergy` via
`uPrev + τ • R_U⁻¹ (b.flip r)`. -/
theorem primalRitzEnergy_isMin_iff_eq (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U)
    (r : V) (uNext : U) :
    (∀ w : U, primalRitzEnergy b τ uPrev r uNext ≤ primalRitzEnergy b τ uPrev r w) ↔
      uNext = uPrev + τ • (InnerProductSpace.toDual ℝ U).symm (b.flip r) := by
  rw [primalRitzEnergy_isMin_iff]
  refine ⟨fun h ↦ ext_inner_right ℝ fun w ↦ ?_, fun hu w ↦ ?_⟩
  · rw [h w, inner_add_left, inner_smul_left, conj_trivial, InnerProductSpace.toDual_symm_apply,
      flip_apply]
  · rw [hu, inner_add_left, inner_smul_left, conj_trivial, InnerProductSpace.toDual_symm_apply,
      flip_apply]

/-- Existence and uniqueness of the global minimizer of `primalRitzEnergy`. -/
theorem existsUnique_min_primalRitzEnergy (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ) (uPrev : U)
    (r : V) :
    ∃! uNext : U, ∀ w : U, primalRitzEnergy b τ uPrev r uNext ≤ primalRitzEnergy b τ uPrev r w :=
  ⟨uPrev + τ • (InnerProductSpace.toDual ℝ U).symm (b.flip r),
    (primalRitzEnergy_isMin_iff_eq b τ uPrev r _).mpr rfl,
    fun _ hu ↦ (primalRitzEnergy_isMin_iff_eq b τ uPrev r _).mp hu⟩

end TrialHilbert

/-! ### 3. Minimal Residual Variational Equivalence -/

section BothInnerTestHilbert

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Minimal Residual Saddle-Point Equivalence:** `(r, u)` is a mixed residual saddle point for
`(b, ℓ)` if and only if `r = R_V⁻¹ (ℓ - b u)` and `u` globally minimizes `minResEnergy b ℓ`. -/
theorem isMixedResidualSaddlePoint_iff_isMin_minResEnergy (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (r : V) (u : U) :
    IsMixedResidualSaddlePoint b ℓ r u ↔
      r = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) ∧
        ∀ w : U, minResEnergy b ℓ u ≤ minResEnergy b ℓ w := by
  have htfae := (tfae_minRes_exact b (0 : U →L[ℝ] ℝ) ℓ (0 : ℝ) u).out 1 3
  have hmin_iff :
      (∀ w : U, minResEnergy b ℓ u ≤ minResEnergy b ℓ w) ↔
        ∀ w : U, ‖ℓ - b u‖ ^ 2 + ‖(0 : ℝ) - (0 : U →L[ℝ] ℝ) u‖ ^ 2 ≤
          ‖ℓ - b w‖ ^ 2 + ‖(0 : ℝ) - (0 : U →L[ℝ] ℝ) w‖ ^ 2 := by
    refine forall_congr' fun w ↦ ?_
    simp only [zero_apply, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero,
      minResEnergy_def, norm_sub_rev ℓ (b u), norm_sub_rev ℓ (b w)]
    constructor <;> intro h <;> linarith
  have hsaddle_iff :
      (∃ r' : V, (∀ v : V, ⟪r', v⟫_ℝ + b u v = ℓ v) ∧
          ∀ w : U, b w r' - ⟪(0 : U →L[ℝ] ℝ) u, (0 : U →L[ℝ] ℝ) w⟫_ℝ =
            -⟪(0 : ℝ), (0 : U →L[ℝ] ℝ) w⟫_ℝ) ↔
        ∃ r' : V, IsMixedResidualSaddlePoint b ℓ r' u := by
    refine exists_congr fun r' ↦ ?_
    simp [isMixedResidualSaddlePoint_iff]
  have hmin_ex :
      (∀ w : U, minResEnergy b ℓ u ≤ minResEnergy b ℓ w) ↔
        ∃ r' : V, IsMixedResidualSaddlePoint b ℓ r' u :=
    hmin_iff.trans (htfae.trans hsaddle_iff)
  constructor
  · intro h
    exact ⟨h.eq_toDual_symm, hmin_ex.mpr ⟨r, h⟩⟩
  · rintro ⟨rfl, hmin⟩
    obtain ⟨r', hr'⟩ := hmin_ex.mp hmin
    rwa [hr'.eq_toDual_symm] at hr'

/-- Residual-norm formulation of minimal residual saddle-point equivalence: `(r, u)` is a mixed
residual saddle point if and only if `r = R_V⁻¹ (ℓ - b u)` and `u` minimizes `‖b · - ℓ‖`. -/
theorem isMixedResidualSaddlePoint_iff_isMin_norm_sub (b : U →L[ℝ] StrongDual ℝ V)
    (ℓ : StrongDual ℝ V) (r : V) (u : U) :
    IsMixedResidualSaddlePoint b ℓ r u ↔
      r = (InnerProductSpace.toDual ℝ V).symm (ℓ - b u) ∧
        ∀ w : U, ‖b u - ℓ‖ ≤ ‖b w - ℓ‖ :=
  (isMixedResidualSaddlePoint_iff_isMin_minResEnergy b ℓ r u).trans
    (and_congr_right fun _ ↦ forall_congr' fun w ↦ minResEnergy_le_iff_norm_sub_le b ℓ u w)

end BothInnerTestHilbert

/-! ### 4. Hilbert Adjoint, Normal Gram Operator, and Unique Solvability -/

section BothHilbert

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Canonical Riesz-transported adjoint operator `(uzawaForward b)† : V →L[ℝ] U`. -/
def uzawaAdjoint (b : U →L[ℝ] StrongDual ℝ V) : V →L[ℝ] U :=
  (uzawaForward b).adjoint

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.uzawaAdjoint`. -/
lemma uzawaAdjoint_def (b : U →L[ℝ] StrongDual ℝ V) :
    uzawaAdjoint b = (uzawaForward b).adjoint := by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.uzawaAdjoint`. -/
@[simp, grind =]
lemma uzawaAdjoint_apply (b : U →L[ℝ] StrongDual ℝ V) (v : V) :
    uzawaAdjoint b v = (uzawaForward b).adjoint v := by rfl

/-- Left inner-product characterization `⟪uzawaAdjoint b v, u⟫_ℝ = b u v`. -/
theorem inner_uzawaAdjoint_left (b : U →L[ℝ] StrongDual ℝ V) (v : V) (u : U) :
    ⟪uzawaAdjoint b v, u⟫_ℝ = b u v := by
  rw [uzawaAdjoint_apply, adjoint_inner_left, real_inner_comm, inner_uzawaForward]

/-- Right inner-product characterization `⟪u, uzawaAdjoint b v⟫_ℝ = b u v`. -/
theorem inner_uzawaAdjoint_right (b : U →L[ℝ] StrongDual ℝ V) (u : U) (v : V) :
    ⟪u, uzawaAdjoint b v⟫_ℝ = b u v := by
  rw [real_inner_comm, inner_uzawaAdjoint_left]

/-- Identification of `uzawaAdjoint b v` with `R_U⁻¹ (b.flip v)`. -/
theorem uzawaAdjoint_eq_toDual_symm_flip (b : U →L[ℝ] StrongDual ℝ V) (v : V) :
    uzawaAdjoint b v = (InnerProductSpace.toDual ℝ U).symm (b.flip v) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_uzawaAdjoint_left b v u, InnerProductSpace.toDual_symm_apply, flip_apply]

/-- Operator norm of `uzawaAdjoint b`: `‖uzawaAdjoint b‖ = ‖b‖`. -/
@[simp]
theorem opNorm_uzawaAdjoint (b : U →L[ℝ] StrongDual ℝ V) :
    ‖uzawaAdjoint b‖ = ‖b‖ := by
  rw [uzawaAdjoint_def, LinearIsometryEquiv.norm_map, opNorm_uzawaForward]

/-- Operator-norm bound `‖uzawaAdjoint b v‖ ≤ ‖b‖ * ‖v‖`. -/
theorem norm_uzawaAdjoint_apply_le (b : U →L[ℝ] StrongDual ℝ V) (v : V) :
    ‖uzawaAdjoint b v‖ ≤ ‖b‖ * ‖v‖ := by
  rw [← opNorm_uzawaAdjoint b]
  exact (uzawaAdjoint b).le_opNorm v

/-- Upper bound `‖uzawaAdjoint b v‖ ≤ M * ‖v‖` under `IsInfSupBounded b m M`. -/
theorem IsInfSupBounded.norm_uzawaAdjoint_apply_le {b : U →L[ℝ] StrongDual ℝ V} {m M : ℝ}
    (hb : IsInfSupBounded b m M) (v : V) : ‖uzawaAdjoint b v‖ ≤ M * ‖v‖ :=
  (ContinuousLinearMap.norm_uzawaAdjoint_apply_le b v).trans
    (mul_le_mul_of_nonneg_right hb.opNorm_le (norm_nonneg v))

/-- Canonical self-adjoint normal Gram operator `uzawaAdjoint b ∘L uzawaForward b : U →L[ℝ] U`. -/
def uzawaGram (b : U →L[ℝ] StrongDual ℝ V) : U →L[ℝ] U :=
  (uzawaAdjoint b).comp (uzawaForward b)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.uzawaGram`. -/
lemma uzawaGram_def (b : U →L[ℝ] StrongDual ℝ V) :
    uzawaGram b = (uzawaAdjoint b).comp (uzawaForward b) := by rfl

/-- Evaluation formula for `PaperLib.ContinuousLinearMap.uzawaGram`. -/
@[simp, grind =]
lemma uzawaGram_apply (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    uzawaGram b u = uzawaAdjoint b (uzawaForward b u) := by rfl

/-- Inner-product identity `⟪uzawaGram b u, w⟫_ℝ = ⟪uzawaForward b u, uzawaForward b w⟫_ℝ`. -/
theorem inner_uzawaGram (b : U →L[ℝ] StrongDual ℝ V) (u w : U) :
    ⟪uzawaGram b u, w⟫_ℝ = ⟪uzawaForward b u, uzawaForward b w⟫_ℝ := by
  rw [uzawaGram_apply, inner_uzawaAdjoint_left, ← inner_uzawaForward b w (uzawaForward b u),
    real_inner_comm]

/-- Inner-product symmetry `⟪uzawaGram b u, w⟫_ℝ = ⟪u, uzawaGram b w⟫_ℝ`. -/
theorem inner_uzawaGram_comm (b : U →L[ℝ] StrongDual ℝ V) (u w : U) :
    ⟪uzawaGram b u, w⟫_ℝ = ⟪u, uzawaGram b w⟫_ℝ := by
  rw [inner_uzawaGram, real_inner_comm, ← inner_uzawaGram, real_inner_comm]

/-- Diagonal Gram identity `⟪uzawaGram b u, u⟫_ℝ = ‖uzawaForward b u‖ ^ 2`. -/
theorem inner_uzawaGram_self (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    ⟪uzawaGram b u, u⟫_ℝ = ‖uzawaForward b u‖ ^ 2 := by
  rw [inner_uzawaGram, real_inner_self_eq_norm_sq]

/-- Diagonal Gram identity in dual norm `⟪uzawaGram b u, u⟫_ℝ = ‖b u‖ ^ 2`. -/
theorem inner_uzawaGram_self_eq_norm_sq (b : U →L[ℝ] StrongDual ℝ V) (u : U) :
    ⟪uzawaGram b u, u⟫_ℝ = ‖b u‖ ^ 2 := by
  rw [inner_uzawaGram_self, norm_uzawaForward_apply]

/-- Adjoint invariance `(uzawaGram b)† = uzawaGram b`. -/
@[simp]
theorem adjoint_uzawaGram (b : U →L[ℝ] StrongDual ℝ V) :
    (uzawaGram b).adjoint = uzawaGram b := by
  rw [uzawaGram_def, uzawaAdjoint_def, adjoint_comp, adjoint_adjoint]

/-- Self-adjointness of `uzawaGram b : U →L[ℝ] U`. -/
theorem isSelfAdjoint_uzawaGram (b : U →L[ℝ] StrongDual ℝ V) :
    IsSelfAdjoint (uzawaGram b) :=
  isSelfAdjoint_iff'.mpr (adjoint_uzawaGram b)

/-- Operator norm of the normal Gram operator: `‖uzawaGram b‖ = ‖b‖ ^ 2`. -/
@[simp]
theorem opNorm_uzawaGram (b : U →L[ℝ] StrongDual ℝ V) :
    ‖uzawaGram b‖ = ‖b‖ ^ 2 := by
  rw [uzawaGram_def, uzawaAdjoint_def, norm_adjoint_comp_self, opNorm_uzawaForward, sq]

/-- Lower Gram coercivity bound `m ^ 2 * ‖u‖ ^ 2 ≤ ⟪uzawaGram b u, u⟫_ℝ`. -/
theorem IsInfSupBounded.sq_mul_norm_sq_le_inner_uzawaGram {b : U →L[ℝ] StrongDual ℝ V}
    {m M : ℝ} (hb : IsInfSupBounded b m M) (u : U) :
    m ^ 2 * ‖u‖ ^ 2 ≤ ⟪uzawaGram b u, u⟫_ℝ := by
  rw [inner_uzawaGram_self_eq_norm_sq]
  have hsq : (m * ‖u‖) ^ 2 ≤ ‖b u‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hb.pos_left.le (norm_nonneg u)) (hb.mul_norm_le u) 2
  linarith

/-- Upper Gram continuity bound `⟪uzawaGram b u, u⟫_ℝ ≤ M ^ 2 * ‖u‖ ^ 2`. -/
theorem IsInfSupBounded.inner_uzawaGram_le_sq_mul_norm_sq {b : U →L[ℝ] StrongDual ℝ V}
    {m M : ℝ} (hb : IsInfSupBounded b m M) (u : U) :
    ⟪uzawaGram b u, u⟫_ℝ ≤ M ^ 2 * ‖u‖ ^ 2 := by
  rw [inner_uzawaGram_self_eq_norm_sq]
  have hsq : ‖b u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb.norm_apply_le u) 2
  linarith

/-- Adjoint-operator form `uzawaAdjoint b r = 0` of the second mixed saddle-point equation. -/
theorem IsMixedResidualSaddlePoint.uzawaAdjoint_eq_zero {b : U →L[ℝ] StrongDual ℝ V}
    {ℓ : StrongDual ℝ V} {r : V} {u : U} (h : IsMixedResidualSaddlePoint b ℓ r u) :
    uzawaAdjoint b r = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_uzawaAdjoint_left b r w, h.adjoint_eq_zero w, inner_zero_left]

/-- **Existence and Uniqueness of the Mixed Residual Saddle Point** under `SatisfiesInfSupWith m`
(via `isCoercive_schurOp_of_bound` and `existsUnique_minResSaddlePoint`). -/
theorem existsUnique_isMixedResidualSaddlePoint_of_satisfiesInfSupWith
    (b : U →L[ℝ] StrongDual ℝ V) {m : ℝ} (hb : b.SatisfiesInfSupWith m)
    (ℓ : StrongDual ℝ V) :
    ∃! p : V × U, IsMixedResidualSaddlePoint b ℓ p.1 p.2 := by
  let R : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : IsCoercive (schurOp b (0 : U →L[ℝ] ℝ) R) := by
    refine isCoercive_schurOp_of_bound b (0 : U →L[ℝ] ℝ)
      (isRieszPreconditioner_toDual_symm (W := V)) (sq_pos_of_pos hb.pos) fun w ↦ ?_
    have hsq : (m * ‖w‖) ^ 2 ≤ ‖b w‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb.pos.le (norm_nonneg w)) (hb.mul_norm_le w) 2
    nlinarith [sq_nonneg ‖(0 : U →L[ℝ] ℝ) w‖]
  obtain ⟨⟨uStar, rStar⟩, hpair, huniq⟩ :=
    existsUnique_minResSaddlePoint b (0 : U →L[ℝ] ℝ) R hS
      (isRieszPreconditioner_toDual_symm (W := V)) ℓ (0 : ℝ)
  have hconvert : ∀ (r : V) (u : U),
      (((isRieszPreconditioner_toDual_symm (W := V)).toEquiv.symm r + b u = ℓ ∧
        ∀ w : U, b w r - ⟪(0 : U →L[ℝ] ℝ) u, (0 : U →L[ℝ] ℝ) w⟫_ℝ =
          -⟪(0 : ℝ), (0 : U →L[ℝ] ℝ) w⟫_ℝ) ↔
        IsMixedResidualSaddlePoint b ℓ r u) := fun r u ↦ by
    rw [toEquiv_symm_toDual_symm, DFunLike.ext_iff, isMixedResidualSaddlePoint_iff]
    refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun w ↦ ?_)
    · rfl
    · simp
  refine ⟨(rStar, uStar), (hconvert rStar uStar).mp hpair, ?_⟩
  rintro ⟨r, u⟩ hru
  have hq : (u, r) = (uStar, rStar) := huniq (u, r) ((hconvert r u).mpr hru)
  exact Prod.ext (congrArg Prod.snd hq) (congrArg Prod.fst hq)

/-- **Existence and Uniqueness of the Mixed Residual Saddle Point** under `IsInfSupBounded b m M`.
-/
theorem existsUnique_isMixedResidualSaddlePoint (b : U →L[ℝ] StrongDual ℝ V)
    {m M : ℝ} (hb : IsInfSupBounded b m M) (ℓ : StrongDual ℝ V) :
    ∃! p : V × U, IsMixedResidualSaddlePoint b ℓ p.1 p.2 :=
  existsUnique_isMixedResidualSaddlePoint_of_satisfiesInfSupWith b hb.toSatisfiesInfSupWith ℓ

/-- Characterization of the unique global minimizer of `primalRitzEnergy` in terms of
`uzawaAdjoint b`. -/
theorem primalRitzEnergy_isMin_iff_eq_uzawaAdjoint (b : U →L[ℝ] StrongDual ℝ V) (τ : ℝ)
    (uPrev : U) (r : V) (uNext : U) :
    (∀ w : U, primalRitzEnergy b τ uPrev r uNext ≤ primalRitzEnergy b τ uPrev r w) ↔
      uNext = uPrev + τ • uzawaAdjoint b r := by
  rw [primalRitzEnergy_isMin_iff_eq b τ uPrev r uNext, uzawaAdjoint_eq_toDual_symm_flip b r]

end BothHilbert

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-unitary diagonal bilinear form `(x, y) ↦ x 0 * y 0 + 2 * (x 1 * y 1)` on
`EuclideanSpace ℝ (Fin 2)` with distinct two-sided bounds `m = 1 < 2 = M`. -/
def diagInfSupWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.diagInfSupWitness`. -/
lemma diagInfSupWitness_def :
    diagInfSupWitness =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by rfl

/-- Coordinate formula for `PaperLib.ContinuousLinearMap.diagInfSupWitness`. -/
@[simp, grind =]
lemma diagInfSupWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    diagInfSupWitness x y = x 0 * y 0 + 2 * (x 1 * y 1) := by
  simp [diagInfSupWitness_def]

/-- Positive witness: `diagInfSupWitness` satisfies `IsInfSupBounded 1 2` (`m ≠ M`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem diagInfSupWitness_isInfSupBounded : IsInfSupBounded diagInfSupWitness 1 2 := by
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    by_cases hx : ‖x‖ = 0
    · rw [hx]; exact norm_nonneg _
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hxx : ‖x‖ ^ 2 ≤ diagInfSupWitness x x := by
        rw [diagInfSupWitness_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ _
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x 1)]
      have hle : ‖x‖ ^ 2 ≤ ‖diagInfSupWitness x‖ * ‖x‖ :=
        hxx.trans ((Real.norm_eq_abs _ ▸ le_abs_self _).trans
          ((diagInfSupWitness x).le_opNorm x))
      nlinarith
  · refine (diagInfSupWitness x).opNorm_le_bound (mul_nonneg (by norm_num) (norm_nonneg x))
      fun y ↦ ?_
    have hsq : ‖diagInfSupWitness x y‖ ^ 2 ≤ (2 * ‖x‖ * ‖y‖) ^ 2 := by
      rw [diagInfSupWitness_apply, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      change (x 0 * y 0 + 2 * (x 1 * y 1)) ^ 2 ≤
        (2 : ℝ) ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 * y 1 - 2 * (x 1 * y 0)), sq_nonneg (x 0 * y 0)]
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg x)) (norm_nonneg y))

/-- Positive witness: `diagInfSupWitness` is adjoint-nondegenerate on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem diagInfSupWitness_isAdjointNondegenerate :
    diagInfSupWitness.IsAdjointNondegenerate :=
  diagInfSupWitness.isAdjointNondegenerate_of_finrank_eq
    diagInfSupWitness_isInfSupBounded.toSatisfiesInfSupWith rfl

/-- Negative witness: `degenerateInfSupWitness` fails `IsInfSupBounded m M` for all `m, M`. -/
theorem not_isInfSupBounded_degenerateInfSupWitness (m M : ℝ) :
    ¬ IsInfSupBounded degenerateInfSupWitness m M :=
  fun h ↦ not_satisfiesInfSupWith_degenerateInfSupWitness m h.toSatisfiesInfSupWith

/-- Sharpness witness: an inf–sup bounded bilinear map
`b : ℝ →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))` that fails `IsAdjointNondegenerate` can
admit a mixed residual saddle point with nonzero residual multiplier `r ≠ 0`. -/
theorem exists_isMixedResidualSaddlePoint_fst_ne_zero :
    ∃ (b : ℝ →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (r : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      IsInfSupBounded b 1 1 ∧ ¬ b.IsAdjointNondegenerate ∧
        IsMixedResidualSaddlePoint b ℓ r u ∧ r ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let b : ℝ →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight ((InnerProductSpace.toDual ℝ _) e₀)
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (InnerProductSpace.toDual ℝ _) e₁
  have hb_apply : ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)), b x y = x * y 0 := fun x y ↦ by
    change x • ⟪e₀, y⟫_ℝ = x * y 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, smul_eq_mul]
  have hb_bound : IsInfSupBounded b 1 1 := by
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [one_mul]
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          change ‖e₀ 0‖ ^ 2 + ‖e₀ 1‖ ^ 2 = 1
          simp [e₀]
        nlinarith [norm_nonneg e₀, sq_nonneg (‖e₀‖ - 1)]
      calc ‖x‖ = |x * e₀ 0| := by simp [e₀, Real.norm_eq_abs]
        _ = ‖b x e₀‖ := by rw [hb_apply, Real.norm_eq_abs]
        _ ≤ ‖b x‖ * ‖e₀‖ := (b x).le_opNorm e₀
        _ = ‖b x‖ := by rw [he₀_norm, mul_one]
    · rw [one_mul]
      refine (b x).opNorm_le_bound (norm_nonneg x) fun y ↦ ?_
      have hy0 : |y 0| ≤ ‖y‖ := by
        have hsq : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          change |y 0| ^ 2 ≤ ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (y 1)]
        exact le_of_sq_le_sq hsq (norm_nonneg y)
      rw [hb_apply, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs x]
      exact mul_le_mul_of_nonneg_left hy0 (norm_nonneg x)
  have hnd : ¬ b.IsAdjointNondegenerate := by
    intro h
    have he₁0 : e₁ = 0 := isAdjointNondegenerate_iff.mp h e₁ fun w ↦ by
      rw [hb_apply]; simp [e₁]
    have h1 : (1 : ℝ) = 0 := by simpa [e₁] using congr($he₁0 1)
    exact one_ne_zero h1
  have hsaddle : IsMixedResidualSaddlePoint b ℓ e₁ 0 := by
    rw [isMixedResidualSaddlePoint_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [hb_apply, zero_mul, add_zero]
      rfl
    · rw [hb_apply]
      simp [e₁]
  have hne : e₁ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [e₁] using congr($h0 1)
    exact one_ne_zero h1
  exact ⟨b, ℓ, e₁, 0, hb_bound, hnd, hsaddle, hne⟩

end Witnesses

end PaperLib.ContinuousLinearMap

end
