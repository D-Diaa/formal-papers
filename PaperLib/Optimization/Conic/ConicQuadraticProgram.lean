module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.MonotoneOperator.InexactDouglasRachford
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Conic Quadratic Programming and Saddle-Point Monotone Splitting

Convex conic quadratic programming over proper cones in Euclidean spaces and its saddle-point
monotone inclusion reformulation:

1. **Conic QP formulation and KKT optimality**: `conicQpObj`, `IsConicQPFeasible`,
   `IsConicQPPrimalOpt`, `IsConicQPKKT`, global KKT sufficiency
   (`isConicQPPrimalOpt_of_isConicQPKKT`) for any proper cone `K`, and exact KKT equivalence
   (`isConicQPPrimalOpt_nonnegOrthant_iff_exists_kkt`) over `ProperCone.nonnegOrthant κ` via
   `Optimization.isQPPrimalOpt_iff_exists_isQPKKT`.
2. **Hilbert-space projection and Cayley identities**:
   `nearestPointProj_eq_resolvent_convexNormalCone` and `nearestPointProj_eq_half_id_add_cayleyOp`.
3. **KKT product cone and saddle-point monotone splitting**: `kktProductCone`, `projKktNonnegCone`,
   orthant projection/resolvent formulas, `kktSaddleMatrix`, `kktSaddleOp`, maximal monotonicity of
   `kktSaddleOp` and its affine shifts, `idAddKktSaddleOp`, `invIdAddKktSaddleOp`, and
   `mem_normalCone_kktProductCone_iff_isConicQPKKT`.

## Formalization notes

None.
-/

public section

open Matrix Set Filter
open scoped InnerProductSpace Topology BigOperators

namespace Optimization

/-! ### Conic Quadratic Programming and KKT Optimality -/

section ConicQP

private lemma euclidean_inner_eq_dotProduct' {n : Type*} [Fintype n]
    (u v : EuclideanSpace ℝ n) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : EuclideanSpace ℝ n) :
    0 ≤ ⟪x, Matrix.toEuclideanLin P x⟫_ℝ := by
  rw [euclidean_inner_eq_dotProduct', toEuclideanLin_ofLp]
  simpa using hP.dotProduct_mulVec_nonneg x.ofLp

private lemma inner_toEuclideanLin_comm_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (x y : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin P y⟫_ℝ = ⟪y, Matrix.toEuclideanLin P x⟫_ℝ := by
  have hsym : Pᴴ = P := hP.isHermitian.eq
  conv_lhs => rw [← hsym, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

section PrimalDefs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Objective function `(1 / 2) * ⟪x, P x⟫ + ⟪c, x⟫` of a conic quadratic program. -/
@[expose] noncomputable def conicQpObj (P : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + ⟪c, x⟫_ℝ

/-- Definitional unfolding of `Optimization.conicQpObj`. -/
lemma conicQpObj_def (P : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    conicQpObj P c x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + ⟪c, x⟫_ℝ := rfl

/-- Primal feasibility `A x + s = b` and `s ∈ K` for a conic quadratic program over `K`. -/
@[expose] def IsConicQPFeasible (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ) : Prop :=
  Matrix.toEuclideanLin A x + s = b ∧ s ∈ K

/-- Definitional unfolding of `Optimization.IsConicQPFeasible`. -/
lemma isConicQPFeasible_def (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ) :
    IsConicQPFeasible K A b x s = (Matrix.toEuclideanLin A x + s = b ∧ s ∈ K) := rfl

/-- Characterization of `Optimization.IsConicQPFeasible`. -/
@[simp, grind =] lemma isConicQPFeasible_iff {K : ProperCone ℝ (EuclideanSpace ℝ κ)}
    {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι} {s : EuclideanSpace ℝ κ} :
    IsConicQPFeasible K A b x s ↔ Matrix.toEuclideanLin A x + s = b ∧ s ∈ K := Iff.rfl

/-- Global primal optimality for a conic quadratic program over `K`. -/
@[expose] def IsConicQPPrimalOpt (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (P : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ) : Prop :=
  IsConicQPFeasible K A b x s ∧
    ∀ (x' : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ),
      IsConicQPFeasible K A b x' s' → conicQpObj P c x ≤ conicQpObj P c x'

/-- Definitional unfolding of `Optimization.IsConicQPPrimalOpt`. -/
lemma isConicQPPrimalOpt_def (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (P : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ) :
    IsConicQPPrimalOpt K P c A b x s = (IsConicQPFeasible K A b x s ∧
      ∀ (x' : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ),
        IsConicQPFeasible K A b x' s' → conicQpObj P c x ≤ conicQpObj P c x') := rfl

/-- Characterization of `Optimization.IsConicQPPrimalOpt`. -/
@[simp, grind =] lemma isConicQPPrimalOpt_iff {K : ProperCone ℝ (EuclideanSpace ℝ κ)}
    {P : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι} {s : EuclideanSpace ℝ κ} :
    IsConicQPPrimalOpt K P c A b x s ↔ IsConicQPFeasible K A b x s ∧
      ∀ (x' : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ),
        IsConicQPFeasible K A b x' s' → conicQpObj P c x ≤ conicQpObj P c x' := Iff.rfl

end PrimalDefs

section KKTTheorems
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- First-order Karush–Kuhn–Tucker conditions for a conic quadratic program over `K`. -/
@[expose] def IsConicQPKKT (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (P : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (s y : EuclideanSpace ℝ κ) : Prop :=
  IsConicQPFeasible K A b x s ∧
    y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) ∧
    ⟪s, y⟫_ℝ = 0 ∧ Matrix.toEuclideanLin P x + c + Matrix.toEuclideanLin Aᵀ y = 0

/-- Definitional unfolding of `Optimization.IsConicQPKKT`. -/
lemma isConicQPKKT_def (K : ProperCone ℝ (EuclideanSpace ℝ κ)) (P : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (s y : EuclideanSpace ℝ κ) :
    IsConicQPKKT K P c A b x s y = (IsConicQPFeasible K A b x s ∧
      y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) ∧
      ⟪s, y⟫_ℝ = 0 ∧ Matrix.toEuclideanLin P x + c + Matrix.toEuclideanLin Aᵀ y = 0) := rfl

/-- Characterization of `Optimization.IsConicQPKKT`. -/
@[simp, grind =] lemma isConicQPKKT_iff {K : ProperCone ℝ (EuclideanSpace ℝ κ)}
    {P : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι} {s y : EuclideanSpace ℝ κ} :
    IsConicQPKKT K P c A b x s y ↔ IsConicQPFeasible K A b x s ∧
      y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) ∧
      ⟪s, y⟫_ℝ = 0 ∧ Matrix.toEuclideanLin P x + c + Matrix.toEuclideanLin Aᵀ y = 0 := Iff.rfl

/-- Sufficiency of the KKT conditions for global primal optimality over any proper cone `K`
when `P` is positive semidefinite. -/
theorem isConicQPPrimalOpt_of_isConicQPKKT {K : ProperCone ℝ (EuclideanSpace ℝ κ)}
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ}
    {b : EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι} {s y : EuclideanSpace ℝ κ}
    (hkkt : IsConicQPKKT K P c A b x s y) :
    IsConicQPPrimalOpt K P c A b x s := by
  rcases hkkt with ⟨⟨hfeas_eq, hs_mem⟩, hy_dual, hcomp, hstat⟩
  refine ⟨⟨hfeas_eq, hs_mem⟩, fun x' s' ⟨hfeas'_eq, hs'_mem⟩ ↦ ?_⟩
  set d : EuclideanSpace ℝ ι := x' - x
  have hx' : x' = x + d := (add_sub_cancel x x').symm
  have hquad_exp : ⟪x', Matrix.toEuclideanLin P x'⟫_ℝ =
      ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + 2 * ⟪Matrix.toEuclideanLin P x, d⟫_ℝ +
        ⟪d, Matrix.toEuclideanLin P d⟫_ℝ := by
    rw [hx', map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_comm_of_posSemidef hP x d, real_inner_comm d (Matrix.toEuclideanLin P x)]
    ring
  have hlin_exp : ⟪c, x'⟫_ℝ = ⟪c, x⟫_ℝ + ⟪c, d⟫_ℝ := by rw [hx', inner_add_right]
  have hAd : Matrix.toEuclideanLin A d = s - s' := by
    dsimp only [d]; rw [map_sub, eq_sub_of_add_eq hfeas'_eq, eq_sub_of_add_eq hfeas_eq]; abel
  have hcross : ⟪Matrix.toEuclideanLin P x + c, d⟫_ℝ = ⟪s', y⟫_ℝ - ⟪s, y⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_left]
    have hadj : ⟪Matrix.toEuclideanLin Aᵀ y, d⟫_ℝ = ⟪y, Matrix.toEuclideanLin A d⟫_ℝ := by
      have hAT : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
      rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj, hAd, inner_sub_right, real_inner_comm y s', real_inner_comm y s]; ring
  have hs'y : 0 ≤ ⟪s', y⟫_ℝ := (ProperCone.mem_innerDual.mp hy_dual) hs'_mem
  have hPd : 0 ≤ ⟪d, Matrix.toEuclideanLin P d⟫_ℝ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hP d
  rw [conicQpObj_def, conicQpObj_def, hquad_exp, hlin_exp]
  have hsum : ⟪Matrix.toEuclideanLin P x, d⟫_ℝ + ⟪c, d⟫_ℝ = ⟪Matrix.toEuclideanLin P x + c, d⟫_ℝ :=
    (inner_add_left _ _ _).symm
  linarith

/-- Exact KKT characterization of global primal optimality over the nonnegative orthant
`ProperCone.nonnegOrthant κ` when `P` is positive semidefinite, proved via
`Optimization.isQPPrimalOpt_iff_exists_isQPKKT`. -/
theorem isConicQPPrimalOpt_nonnegOrthant_iff_exists_kkt {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ) :
    IsConicQPPrimalOpt (ProperCone.nonnegOrthant κ) P c A b x s ↔
      ∃ y : EuclideanSpace ℝ κ, IsConicQPKKT (ProperCone.nonnegOrthant κ) P c A b x s y := by
  refine ⟨fun hopt ↦ ?_, fun ⟨y, hkkt⟩ ↦ isConicQPPrimalOpt_of_isConicQPKKT hP hkkt⟩
  rcases hopt with ⟨⟨hfeas_eq, hs_mem⟩, hmin⟩
  have hqp_opt : IsQPPrimalOpt P c.ofLp A b.ofLp x.ofLp := by
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have hj : 0 ≤ s.ofLp j := (ProperCone.mem_nonnegOrthant_iff.mp hs_mem) j
      have hrow : (A *ᵥ x.ofLp) j + s.ofLp j = b.ofLp j :=
        congr_fun (congrArg WithLp.ofLp hfeas_eq) j
      linarith
    · let x' : EuclideanSpace ℝ ι := WithLp.toLp 2 q
      let s' : EuclideanSpace ℝ κ := b - Matrix.toEuclideanLin A x'
      have hs'_mem : s' ∈ ProperCone.nonnegOrthant κ := by
        rw [ProperCone.mem_nonnegOrthant_iff]; intro j
        have hj : (A *ᵥ q) j ≤ b.ofLp j := hq j
        change 0 ≤ b.ofLp j - (A *ᵥ q) j; linarith
      simpa [conicQpObj_def, qpObj_def, euclidean_inner_eq_dotProduct', toEuclideanLin_ofLp,
        add_comm] using hmin x' s' ⟨add_sub_cancel _ _, hs'_mem⟩
  obtain ⟨lam, hqp_kkt⟩ := (isQPPrimalOpt_iff_exists_isQPKKT hP c.ofLp A b.ofLp x.ofLp).mp hqp_opt
  refine ⟨WithLp.toLp 2 lam, ⟨hfeas_eq, hs_mem⟩, ?_, ?_, ?_⟩
  · rw [(ProperCone.isSelfDual_nonnegOrthant κ).innerDual_eq, ProperCone.mem_nonnegOrthant_iff]
    exact hqp_kkt.lam_nonneg
  · rw [euclidean_inner_eq_dotProduct']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrow : (A *ᵥ x.ofLp) j + s.ofLp j = b.ofLp j :=
      congr_fun (congrArg WithLp.ofLp hfeas_eq) j
    have hs_eq : s.ofLp j = -((A *ᵥ x.ofLp) j - b.ofLp j) := by linarith
    change s.ofLp j * lam j = 0
    rw [hs_eq, neg_mul, mul_comm, hqp_kkt.comp_slack j, neg_zero]
  · ext i
    have hi : (c.ofLp + P *ᵥ x.ofLp + Aᵀ *ᵥ lam) i = 0 := congr_fun hqp_kkt.stationarity i
    change (P *ᵥ x.ofLp) i + c.ofLp i + (Aᵀ *ᵥ lam) i = 0
    simp only [Pi.add_apply] at hi ⊢; linarith

end KKTTheorems
end ConicQP

/-! ### Hilbert-Space Projection and Cayley Operator Identities -/

section ProjectionAndCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma eq_resolvent_one_of_mem {X E : Type*}
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : X ≃ₗ[ℝ] E) (A : X → Set X)
    (hmono : ∀ ⦃z₁ z₂ v₁ v₂ : X⦄, v₁ ∈ A z₁ → v₂ ∈ A z₂ → 0 ≤ ⟪e z₁ - e z₂, e v₁ - e v₂⟫_ℝ)
    {x p : X} (hp : x - p ∈ A p) :
    MonotoneOperator.resolvent A 1 x = p := by
  obtain ⟨u, hu, heq⟩ := MonotoneOperator.resolvent_spec_of_exists
    (A := A) (γ := 1) (y := x) ⟨p, x - p, hp, by rw [one_smul, add_sub_cancel]⟩
  rw [one_smul] at heq
  have h1 : 0 ≤ ⟪e (MonotoneOperator.resolvent A 1 x) - e p, e u - e (x - p)⟫_ℝ := hmono hu hp
  have hdiff : e u - e (x - p) = -(e (MonotoneOperator.resolvent A 1 x) - e p) := by
    rw [eq_sub_of_add_eq' heq, map_sub, map_sub]; abel
  rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h1
  exact e.injective (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm h1 (sq_nonneg _)))))

private lemma eq_nearestPointProj_of_inner_le_zero {X E : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : X ≃ E) (hdist : ∀ x y : X, dist x y = ‖e x - e y‖)
    {C : Set X} {x p : X} (hp_mem : p ∈ C)
    (hp_inner : ∀ y ∈ C, ⟪e x - e p, e y - e p⟫_ℝ ≤ 0) :
    Metric.nearestPointProj C x = p := by
  have hproj : ∀ y ∈ C, dist x p ≤ dist x y ∧ (dist x y ≤ dist x p → y = p) := fun y hy ↦ by
    rw [hdist x p, hdist x y]
    have hid : ‖e x - e y‖ ^ 2 =
        ‖e x - e p‖ ^ 2 + ‖e p - e y‖ ^ 2 - 2 * ⟪e x - e p, e y - e p⟫_ℝ := by
      rw [show e x - e y = (e x - e p) + (e p - e y) by abel, norm_add_sq_real,
        show e p - e y = -(e y - e p) by abel, inner_neg_right]; ring
    have hle_sq : ‖e x - e p‖ ^ 2 ≤ ‖e x - e y‖ ^ 2 := by
      linarith [sq_nonneg ‖e p - e y‖, hp_inner y hy]
    have hle : ‖e x - e p‖ ≤ ‖e x - e y‖ := by
      have habs := sq_le_sq.mp hle_sq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    refine ⟨hle, fun hxy ↦ ?_⟩
    have hxy_sq : ‖e x - e y‖ ^ 2 ≤ ‖e x - e p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    have hpy_sq : ‖e p - e y‖ ^ 2 ≤ 0 := by linarith [hp_inner y hy]
    exact e.injective ((sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hpy_sq (sq_nonneg _))))).symm)
  have hmem := Metric.nearestPointProj_mem_metricProjSet
    ⟨p, (Metric.mem_metricProjSet_iff).2 ⟨hp_mem, fun y hy ↦ (hproj y hy).1⟩⟩
  rw [Metric.mem_metricProjSet_iff] at hmem
  exact (hproj _ hmem.1).2 (hmem.2 p hp_mem)

/-- For a nonempty closed convex subset `C` of a real Hilbert space, the nearest-point projection
equals the unit-stepsize resolvent of `VariationalAnalysis.convexNormalCone C`. -/
theorem nearestPointProj_eq_resolvent_convexNormalCone {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 x :=
  (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
    hC_ne hC_closed hC_conv one_pos x).symm

/-- For a nonempty closed convex subset `C` of a real Hilbert space, the nearest-point projection
equals `(1 / 2) • (Id + C_{N_C})`, where `C_{N_C}` is the unit-stepsize Cayley operator of
`VariationalAnalysis.convexNormalCone C`. -/
theorem nearestPointProj_eq_half_id_add_cayleyOp {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x =
      (1 / 2 : ℝ) •
        (x + MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone C) 1 x) := by
  rw [nearestPointProj_eq_resolvent_convexNormalCone hC_ne hC_closed hC_conv x,
    MonotoneOperator.resolvent_eq_half_id_add_cayleyOp]

end ProjectionAndCayley

/-! ### KKT Product Cone and Orthant Projection -/

section KKTProductCone

private lemma continuous_inrProj {ι κ : Type*} :
    Continuous (fun u : EuclideanSpace ℝ (ι ⊕ κ) ↦
      (WithLp.toLp 2 fun j ↦ u (Sum.inr j) : EuclideanSpace ℝ κ)) :=
  (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Sum.inr j))

section WithFintype
variable {ι κ : Type*} [Fintype κ]

/-- The product cone `ℝ^ι × K^*` in `EuclideanSpace ℝ (ι ⊕ κ)` associated with a proper cone
`K : ProperCone ℝ (EuclideanSpace ℝ κ)`. -/
@[expose] def kktProductCone (K : ProperCone ℝ (EuclideanSpace ℝ κ)) :
    Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  {u | (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) ∈
    ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))}

/-- Definitional unfolding of `Optimization.kktProductCone`. -/
lemma kktProductCone_def (K : ProperCone ℝ (EuclideanSpace ℝ κ)) :
    kktProductCone (ι := ι) K = {u : EuclideanSpace ℝ (ι ⊕ κ) |
      (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) ∈
        ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))} := rfl

/-- Membership characterization for `Optimization.kktProductCone`. -/
@[simp, grind =] lemma mem_kktProductCone_iff {K : ProperCone ℝ (EuclideanSpace ℝ κ)}
    {u : EuclideanSpace ℝ (ι ⊕ κ)} :
    u ∈ kktProductCone K ↔ (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) ∈
      ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) := Iff.rfl

/-- `Optimization.kktProductCone K` is always nonempty (containing `0`). -/
theorem nonempty_kktProductCone (K : ProperCone ℝ (EuclideanSpace ℝ κ)) :
    (kktProductCone (ι := ι) K).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_kktProductCone_iff]
  have h0 : (WithLp.toLp 2 fun j : κ ↦ (0 : EuclideanSpace ℝ (ι ⊕ κ)) (Sum.inr j)) =
      (0 : EuclideanSpace ℝ κ) := rfl
  rw [h0]; exact (ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).zero_mem

/-- `Optimization.kktProductCone K` is closed in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem isClosed_kktProductCone (K : ProperCone ℝ (EuclideanSpace ℝ κ)) :
    IsClosed (kktProductCone (ι := ι) K) :=
  (ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).isClosed.preimage continuous_inrProj

/-- `Optimization.kktProductCone K` is convex in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem convex_kktProductCone (K : ProperCone ℝ (EuclideanSpace ℝ κ)) :
    Convex ℝ (kktProductCone (ι := ι) K) := by
  intro u hu v hv a b ha hb _
  rw [mem_kktProductCone_iff] at hu hv ⊢
  have heq : (WithLp.toLp 2 fun j ↦ (a • u + b • v) (Sum.inr j)) =
      a • (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) +
        b • (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) := by ext j; simp
  rw [heq]
  exact (ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).add_mem
    ((ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).smul_mem hu ha)
    ((ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).smul_mem hv hb)

end WithFintype

/-- Coordinatewise projection onto `ℝ^ι × ℝ^κ_+`: identity on `Sum.inl` and `max 0` on
`Sum.inr`. -/
@[expose] noncomputable def projKktNonnegCone {ι κ : Type*}
    (u : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ u (Sum.inl i)) (fun j ↦ max 0 (u (Sum.inr j))))

/-- Definitional unfolding of `Optimization.projKktNonnegCone`. -/
lemma projKktNonnegCone_def {ι κ : Type*} (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    projKktNonnegCone u =
      WithLp.toLp 2 (Sum.elim (fun i ↦ u (Sum.inl i)) (fun j ↦ max 0 (u (Sum.inr j)))) := rfl

/-- Primal (`Sum.inl`) coordinate evaluation of `Optimization.projKktNonnegCone`. -/
@[simp, grind =] lemma projKktNonnegCone_apply_inl {ι κ : Type*}
    (u : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    projKktNonnegCone u (Sum.inl i) = u (Sum.inl i) := rfl

/-- Dual (`Sum.inr`) coordinate evaluation of `Optimization.projKktNonnegCone`. -/
@[simp, grind =] lemma projKktNonnegCone_apply_inr {ι κ : Type*}
    (u : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    projKktNonnegCone u (Sum.inr j) = max 0 (u (Sum.inr j)) := rfl

/-- `Optimization.projKktNonnegCone u` always lies in
`kktProductCone (ProperCone.nonnegOrthant κ)`. -/
theorem projKktNonnegCone_mem {ι κ : Type*} [Fintype κ]
    (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    projKktNonnegCone u ∈ kktProductCone (ProperCone.nonnegOrthant κ) := by
  rw [mem_kktProductCone_iff, (ProperCone.isSelfDual_nonnegOrthant κ).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff]
  exact fun j ↦ le_max_left 0 (u (Sum.inr j))

section OrthantProj
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma inner_sub_projKktNonnegCone_le_zero (u : EuclideanSpace ℝ (ι ⊕ κ))
    {v : EuclideanSpace ℝ (ι ⊕ κ)}
    (hv : v ∈ kktProductCone (ProperCone.nonnegOrthant κ)) :
    ⟪u - projKktNonnegCone u, v - projKktNonnegCone u⟫_ℝ ≤ 0 := by
  rw [mem_kktProductCone_iff, (ProperCone.isSelfDual_nonnegOrthant κ).innerDual_eq,
    ProperCone.mem_nonnegOrthant_iff] at hv
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have hinl : ∑ i : ι,
      ⟪(u - projKktNonnegCone u) (Sum.inl i), (v - projKktNonnegCone u) (Sum.inl i)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, projKktNonnegCone_apply_inl,
        sub_self, inner_zero_left]
  have hinr : ∑ j : κ,
      ⟪(u - projKktNonnegCone u) (Sum.inr j), (v - projKktNonnegCone u) (Sum.inr j)⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, projKktNonnegCone_apply_inr,
      RCLike.inner_apply, conj_trivial]
    rcases le_total (u (Sum.inr j)) 0 with hj | hj
    · rw [max_eq_left hj, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hv j) hj
    · rw [max_eq_right hj, sub_self, mul_zero]
  linarith

/-- The metric projection onto `kktProductCone (ProperCone.nonnegOrthant κ)` equals
`Optimization.projKktNonnegCone`. -/
theorem nearestPointProj_kktProductCone_nonnegOrthant (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    Metric.nearestPointProj (kktProductCone (ProperCone.nonnegOrthant κ)) u =
      projKktNonnegCone u :=
  eq_nearestPointProj_of_inner_le_zero (Equiv.refl _) (fun x y ↦ dist_eq_norm x y)
    (projKktNonnegCone_mem u) (fun _ hv ↦ inner_sub_projKktNonnegCone_le_zero u hv)

/-- The unit-stepsize resolvent of the normal cone to
`kktProductCone (ProperCone.nonnegOrthant κ)` equals `Optimization.projKktNonnegCone`. -/
theorem resolvent_normalCone_kktProductCone_nonnegOrthant (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    MonotoneOperator.resolvent
        (normalCone (kktProductCone (ProperCone.nonnegOrthant κ))) 1 u =
      projKktNonnegCone u := by
  refine eq_resolvent_one_of_mem (LinearEquiv.refl ℝ _) _ (fun z₁ z₂ v₁ v₂ hv₁ hv₂ ↦ ?_)
    ⟨projKktNonnegCone_mem u, fun _ hv ↦ inner_sub_projKktNonnegCone_le_zero u hv⟩
  have h1 : ⟪v₁, z₂ - z₁⟫_ℝ ≤ 0 := hv₁.2 z₂ hv₂.1
  have h2 : ⟪v₂, z₁ - z₂⟫_ℝ ≤ 0 := hv₂.2 z₁ hv₁.1
  have hexp : ⟪z₁ - z₂, v₁ - v₂⟫_ℝ = -⟪v₁, z₂ - z₁⟫_ℝ - ⟪v₂, z₁ - z₂⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm v₁ (z₁ - z₂), real_inner_comm v₂ (z₁ - z₂),
      show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_right]; ring
  dsimp only [LinearEquiv.refl_apply]; linarith

end OrthantProj

/-- `Optimization.projKktNonnegCone` is continuous on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem continuous_projKktNonnegCone {ι κ : Type*} :
    Continuous (projKktNonnegCone (ι := ι) (κ := κ)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ⊕ κ ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  rcases k with i | j
  · exact PiLp.continuous_apply 2 _ (Sum.inl i)
  · exact continuous_const.max (PiLp.continuous_apply 2 _ (Sum.inr j))

end KKTProductCone

/-! ### KKT Saddle-Point Operator, Resolvent Inverse, and Monotone Inclusion -/

section KKTSaddleOperator

/-- The block saddle-point matrix `[[P, Aᵀ], [-A, 0]]` on `ι ⊕ κ`. -/
@[expose] def kktSaddleMatrix {ι κ : Type*} (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks P Aᵀ (-A) 0

/-- Definitional unfolding of `Optimization.kktSaddleMatrix`. -/
lemma kktSaddleMatrix_def {ι κ : Type*} (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    kktSaddleMatrix P A = Matrix.fromBlocks P Aᵀ (-A) 0 := rfl

section WithFintype
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The continuous linear KKT saddle-point operator on `EuclideanSpace ℝ (ι ⊕ κ)` induced by
`Optimization.kktSaddleMatrix P A`. -/
@[expose] noncomputable def kktSaddleOp (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
  (Matrix.toEuclideanLin (kktSaddleMatrix P A)).toContinuousLinearMap

/-- Definitional unfolding of `Optimization.kktSaddleOp`. -/
lemma kktSaddleOp_def (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    kktSaddleOp P A = (Matrix.toEuclideanLin (kktSaddleMatrix P A)).toContinuousLinearMap := rfl

/-- Primal (`Sum.inl`) block action of `Optimization.kktSaddleOp P A`. -/
@[simp, grind =] lemma kktSaddleOp_apply_inl (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    kktSaddleOp P A u (Sum.inl i) =
      Matrix.toEuclideanLin P (WithLp.toLp 2 fun i' ↦ u (Sum.inl i')) i +
        Matrix.toEuclideanLin Aᵀ (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) i := by
  change (kktSaddleMatrix P A *ᵥ u.ofLp) (Sum.inl i) = _
  rw [kktSaddleMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1

/-- Dual (`Sum.inr`) block action of `Optimization.kktSaddleOp P A`. -/
@[simp, grind =] lemma kktSaddleOp_apply_inr (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    kktSaddleOp P A u (Sum.inr j) =
      -(Matrix.toEuclideanLin A (WithLp.toLp 2 fun i ↦ u (Sum.inl i)) j) := by
  change (kktSaddleMatrix P A *ᵥ u.ofLp) (Sum.inr j) = _
  rw [kktSaddleMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type]
  have hzero : ∑ j' : κ, Matrix.fromBlocks P Aᵀ (-A) (0 : Matrix κ κ ℝ)
      (Sum.inr j) (Sum.inr j') * u.ofLp (Sum.inr j') = 0 :=
    Finset.sum_eq_zero fun j' _ ↦ by simp [Matrix.fromBlocks_apply₂₂]
  rw [hzero, add_zero]
  change _ = -(∑ i : ι, A j i * u (Sum.inl i))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, neg_mul]

/-- Quadratic form identity for `Optimization.kktSaddleOp`: the skew-symmetric off-diagonal blocks
cancel, leaving `⟪x, Matrix.toEuclideanLin P x⟫_ℝ` on the primal block `x`. -/
theorem inner_kktSaddleOp_self_eq (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪u, kktSaddleOp P A u⟫_ℝ =
      ⟪WithLp.toLp 2 fun i ↦ u (Sum.inl i),
        Matrix.toEuclideanLin P (WithLp.toLp 2 fun i ↦ u (Sum.inl i))⟫_ℝ := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ u (Sum.inl i)
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ u (Sum.inr j)
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  have hinl : ∑ i : ι, ⟪u (Sum.inl i), kktSaddleOp P A u (Sum.inl i)⟫_ℝ =
      ⟪x, Matrix.toEuclideanLin P x⟫_ℝ + ⟪x, Matrix.toEuclideanLin Aᵀ y⟫_ℝ := by
    simp only [kktSaddleOp_apply_inl, RCLike.inner_apply, conj_trivial, add_mul]
    rw [Finset.sum_add_distrib, PiLp.inner_apply, PiLp.inner_apply]; rfl
  have hinr : ∑ j : κ, ⟪u (Sum.inr j), kktSaddleOp P A u (Sum.inr j)⟫_ℝ =
      -⟪y, Matrix.toEuclideanLin A x⟫_ℝ := by
    simp only [kktSaddleOp_apply_inr, RCLike.inner_apply, conj_trivial, neg_mul,
      Finset.sum_neg_distrib]
    rw [PiLp.inner_apply]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, x, y])
  have hadj : ⟪x, Matrix.toEuclideanLin Aᵀ y⟫_ℝ = ⟪y, Matrix.toEuclideanLin A x⟫_ℝ := by
    have hAT : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
    rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [hinl, hinr, hadj, add_neg_cancel_right]

/-- Monotonicity inequality `0 ≤ ⟪u, kktSaddleOp P A u⟫_ℝ` when `P` is positive semidefinite. -/
theorem inner_kktSaddleOp_nonneg {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    0 ≤ ⟪u, kktSaddleOp P A u⟫_ℝ := by
  rw [inner_kktSaddleOp_self_eq]; exact inner_toEuclideanLin_nonneg_of_posSemidef hP _

/-- Maximal monotonicity of `MonotoneOperator.ofFun (kktSaddleOp P A)` when `P` is positive
semidefinite. -/
theorem isMaximalMonotone_kktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (kktSaddleOp P A)) :=
  MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap (inner_kktSaddleOp_nonneg hP A)

/-- Maximal monotonicity of the affine KKT saddle operator `u ↦ kktSaddleOp P A u + q` when `P`
is positive semidefinite. -/
theorem isMaximalMonotone_kktSaddleAffineOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (q : EuclideanSpace ℝ (ι ⊕ κ)) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun fun u ↦ kktSaddleOp P A u + q) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (fun u v ↦ by
      rw [show (kktSaddleOp P A u + q) - (kktSaddleOp P A v + q) =
        kktSaddleOp P A (u - v) by rw [map_sub]; abel, real_inner_comm]
      exact inner_kktSaddleOp_nonneg hP A (u - v))
    ((kktSaddleOp P A).continuous.add continuous_const)

/-- The operator `I + kktSaddleOp P A` on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
@[expose] noncomputable def idAddKktSaddleOp (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ι ⊕ κ)) + kktSaddleOp P A

/-- Definitional unfolding of `Optimization.idAddKktSaddleOp`. -/
lemma idAddKktSaddleOp_def (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    idAddKktSaddleOp P A =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ι ⊕ κ)) + kktSaddleOp P A := rfl

/-- Pointwise evaluation of `Optimization.idAddKktSaddleOp`. -/
@[simp, grind =] lemma idAddKktSaddleOp_apply (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    idAddKktSaddleOp P A u = u + kktSaddleOp P A u := rfl

/-- Norm expansiveness `‖u‖ ≤ ‖idAddKktSaddleOp P A u‖` when `P` is positive semidefinite. -/
theorem norm_le_norm_idAddKktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖u‖ ≤ ‖idAddKktSaddleOp P A u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hinner : ‖u‖ ^ 2 ≤ ⟪u, idAddKktSaddleOp P A u⟫_ℝ := by
      rw [idAddKktSaddleOp_apply, inner_add_right, real_inner_self_eq_norm_sq]
      linarith [inner_kktSaddleOp_nonneg hP A u]
    have hcs := hinner.trans (real_inner_le_norm u (idAddKktSaddleOp P A u))
    nlinarith

/-- Injectivity of `Optimization.idAddKktSaddleOp P A` when `P` is positive semidefinite. -/
theorem injective_idAddKktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) : Function.Injective (idAddKktSaddleOp P A) := by
  intro u₁ u₂ heq
  have hsub : idAddKktSaddleOp P A (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
  have hle := norm_le_norm_idAddKktSaddleOp hP A (u₁ - u₂)
  rw [hsub, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Bijectivity of `Optimization.idAddKktSaddleOp P A` when `P` is positive semidefinite. -/
theorem bijective_idAddKktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) : Function.Bijective (idAddKktSaddleOp P A) :=
  ⟨injective_idAddKktSaddleOp hP A, (idAddKktSaddleOp P A :
    EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ)).surjective_of_injective
    (injective_idAddKktSaddleOp hP A)⟩

/-- The inverse operator `(I + kktSaddleOp P A)⁻¹` on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
noncomputable def invIdAddKktSaddleOp (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + kktSaddleMatrix P A)⁻¹

private lemma toEuclideanCLM_mul_apply (M N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) N u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M * N) u := by
  ext k; simp only [Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]

private lemma toEuclideanCLM_one_apply (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) u = u := by
  ext k; simp only [Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp, Matrix.one_mulVec]

private lemma toEuclideanCLM_one_add_kktSaddleMatrix (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + kktSaddleMatrix P A) = idAddKktSaddleOp P A := by
  ext u
  rw [map_add, add_apply, toEuclideanCLM_one_apply, Matrix.toEuclideanCLM_apply,
    idAddKktSaddleOp_apply, kktSaddleOp_def, LinearMap.coe_toContinuousLinearMap']

private lemma isUnit_det_one_add_kktSaddleMatrix {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) : IsUnit (1 + kktSaddleMatrix P A).det := by
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := 1 + kktSaddleMatrix P A
  have hBeq : (Matrix.toEuclideanLin B :
      EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ (ι ⊕ κ)) = idAddKktSaddleOp P A :=
    funext fun u ↦ by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), toEuclideanCLM_one_add_kktSaddleMatrix]
  have hbij : Function.Bijective (Matrix.toEuclideanLin B) := by
    rw [hBeq]; exact bijective_idAddKktSaddleOp hP A
  let e : EuclideanSpace ℝ (ι ⊕ κ) ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
    LinearEquiv.ofBijective (Matrix.toEuclideanLin B) hbij
  let C : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := (Matrix.toEuclideanLin).symm e.symm.toLinearMap
  have hC : Matrix.toEuclideanLin C = e.symm.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hBC : B * C = 1 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun u ↦ by
    ext k
    rw [toEuclideanLin_ofLp, ← Matrix.mulVec_mulVec, toEuclideanLin_ofLp, Matrix.one_mulVec]
    change ((Matrix.toEuclideanLin B) ((Matrix.toEuclideanLin C) u)).ofLp k = u.ofLp k
    rw [hC, LinearEquiv.coe_toLinearMap,
      show (Matrix.toEuclideanLin B) (e.symm u) = e (e.symm u) from rfl, e.apply_symm_apply]
  have hCB : C * B = 1 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun u ↦ by
    ext k
    rw [toEuclideanLin_ofLp, ← Matrix.mulVec_mulVec, toEuclideanLin_ofLp, Matrix.one_mulVec]
    change ((Matrix.toEuclideanLin C) ((Matrix.toEuclideanLin B) u)).ofLp k = u.ofLp k
    rw [hC, LinearEquiv.coe_toLinearMap,
      show (Matrix.toEuclideanLin B) u = e u from rfl, e.symm_apply_apply]
  exact B.isUnit_iff_isUnit_det.mp ⟨⟨B, C, hBC, hCB⟩, rfl⟩

/-- Right-inverse identity `(I + kktSaddleOp P A) (invIdAddKktSaddleOp P A v) = v` when `P` is
positive semidefinite. -/
@[simp] theorem id_add_kktSaddleOp_invIdAddKktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    invIdAddKktSaddleOp P A v + kktSaddleOp P A (invIdAddKktSaddleOp P A v) = v := by
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := 1 + kktSaddleMatrix P A
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_det_one_add_kktSaddleMatrix hP A)
  have hid : invIdAddKktSaddleOp P A v + kktSaddleOp P A (invIdAddKktSaddleOp P A v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ v) := by
    rw [toEuclideanCLM_one_add_kktSaddleMatrix, idAddKktSaddleOp_apply]; rfl
  rw [hid, toEuclideanCLM_mul_apply, hmul, toEuclideanCLM_one_apply]

/-- Left-inverse identity `invIdAddKktSaddleOp P A (u + kktSaddleOp P A u) = u` when `P` is
positive semidefinite. -/
theorem invIdAddKktSaddleOp_id_add_kktSaddleOp {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    invIdAddKktSaddleOp P A (u + kktSaddleOp P A u) = u := by
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := 1 + kktSaddleMatrix P A
  have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_det_one_add_kktSaddleMatrix hP A)
  have hid : invIdAddKktSaddleOp P A (u + kktSaddleOp P A u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) B u) := by
    rw [toEuclideanCLM_one_add_kktSaddleMatrix, idAddKktSaddleOp_apply]; rfl
  rw [hid, toEuclideanCLM_mul_apply, hmul, toEuclideanCLM_one_apply]

/-- Nonexpansiveness `‖invIdAddKktSaddleOp P A v‖ ≤ ‖v‖` when `P` is positive semidefinite. -/
theorem norm_invIdAddKktSaddleOp_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖invIdAddKktSaddleOp P A v‖ ≤ ‖v‖ := by
  have h := norm_le_norm_idAddKktSaddleOp hP A (invIdAddKktSaddleOp P A v)
  rw [idAddKktSaddleOp_apply, id_add_kktSaddleOp_invIdAddKktSaddleOp hP A v] at h
  exact h

/-- Monotone-inclusion characterization of Conic QP KKT optimality for any proper cone `K`:
`-(kktSaddleOp P A u + (c, b)) ∈ N_{kktProductCone K}(u)` if and only if
`(x, b - A x, y)` satisfies `IsConicQPKKT K P c A b`, where `x` and `y` are the primal and dual
components of `u`. -/
theorem mem_normalCone_kktProductCone_iff_isConicQPKKT (K : ProperCone ℝ (EuclideanSpace ℝ κ))
    (P : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (u : EuclideanSpace ℝ (ι ⊕ κ)) :
    -(kktSaddleOp P A u + WithLp.toLp 2 (Sum.elim c.ofLp b.ofLp)) ∈
        Optimization.normalCone (kktProductCone K) u ↔
      IsConicQPKKT K P c A b
        (WithLp.toLp 2 fun i ↦ u (Sum.inl i))
        (b - Matrix.toEuclideanLin A (WithLp.toLp 2 fun i ↦ u (Sum.inl i)))
        (WithLp.toLp 2 fun j ↦ u (Sum.inr j)) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ u (Sum.inl i)
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ u (Sum.inr j)
  let s : EuclideanSpace ℝ κ := b - Matrix.toEuclideanLin A x
  let w : EuclideanSpace ℝ (ι ⊕ κ) :=
    -(kktSaddleOp P A u + WithLp.toLp 2 (Sum.elim c.ofLp b.ofLp))
  let r : EuclideanSpace ℝ ι := Matrix.toEuclideanLin P x + c + Matrix.toEuclideanLin Aᵀ y
  have hwinl : ∀ i : ι, w (Sum.inl i) = -(r i) := fun i ↦ by
    simp only [w, r, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_add, Pi.add_apply,
      kktSaddleOp_apply_inl, Sum.elim_inl, x, y]; ring
  have hwinr : ∀ j : κ, w (Sum.inr j) = -(s j) := fun j ↦ by
    simp only [w, s, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_add, Pi.add_apply,
      kktSaddleOp_apply_inr, Sum.elim_inr, WithLp.ofLp_sub, Pi.sub_apply, x]; ring
  have hinner : ∀ v : EuclideanSpace ℝ (ι ⊕ κ),
      ⟪w, v - u⟫_ℝ = -⟪r, (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) - x⟫_ℝ -
        ⟪s, (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) - y⟫_ℝ := fun v ↦ by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    have hinl : ∑ i : ι, ⟪w (Sum.inl i), (v - u) (Sum.inl i)⟫_ℝ =
        -⟪r, (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) - x⟫_ℝ := by
      simp only [hwinl, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_neg]
      rw [Finset.sum_neg_distrib, PiLp.inner_apply]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by
        simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, x])
    have hinr : ∑ j : κ, ⟪w (Sum.inr j), (v - u) (Sum.inr j)⟫_ℝ =
        -⟪s, (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) - y⟫_ℝ := by
      simp only [hwinr, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_neg]
      rw [Finset.sum_neg_distrib, PiLp.inner_apply]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by
        simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, y])
    rw [hinl, hinr]; ring
  rw [Optimization.mem_normalCone_iff, mem_kktProductCone_iff, isConicQPKKT_iff,
    isConicQPFeasible_iff]
  change (y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) ∧
      ∀ v ∈ kktProductCone K, ⟪w, v - u⟫_ℝ ≤ 0) ↔
    (Matrix.toEuclideanLin A x + s = b ∧ s ∈ K) ∧
      y ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) ∧ ⟪s, y⟫_ℝ = 0 ∧ r = 0
  refine ⟨fun ⟨hy, hvi⟩ ↦ ?_, fun ⟨⟨_, hs⟩, hy, hcomp, hr⟩ ↦ ⟨hy, fun v hv ↦ ?_⟩⟩
  · have htest : ∀ (x' : EuclideanSpace ℝ ι) (y' : EuclideanSpace ℝ κ),
        y' ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) →
        -⟪r, x' - x⟫_ℝ - ⟪s, y' - y⟫_ℝ ≤ 0 := fun x' y' hy' ↦ by
      let v : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim x'.ofLp y'.ofLp)
      have hv_mem : v ∈ kktProductCone K := by
        rw [mem_kktProductCone_iff]
        rwa [show (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) = y' by ext j; simp [v]]
      have hvx : (WithLp.toLp 2 fun i ↦ v (Sum.inl i)) - x = x' - x := by ext i; simp [v]
      have hvy : (WithLp.toLp 2 fun j ↦ v (Sum.inr j)) - y = y' - y := by ext j; simp [v]
      have hle := hvi v hv_mem; rwa [hinner v, hvx, hvy] at hle
    have hr_zero : r = 0 := by
      have hle := htest (x - r) y hy
      rw [sub_sub_cancel_left, sub_self, inner_neg_right, neg_neg, inner_zero_right, sub_zero,
        real_inner_self_eq_norm_sq] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hcomp : ⟪s, y⟫_ℝ = 0 := by
      have hle₁ := htest x 0 (ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).zero_mem
      rw [sub_self, inner_zero_right, neg_zero, zero_sub, zero_sub, inner_neg_right,
        neg_neg] at hle₁
      have hle₂ := htest x ((2 : ℝ) • y)
        ((ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ))).smul_mem hy zero_le_two)
      rw [sub_self, inner_zero_right, neg_zero, zero_sub, two_smul, add_sub_cancel_right] at hle₂
      linarith
    have hs_mem : s ∈ K := by
      have hdual : s ∈ ProperCone.innerDual
          (ProperCone.innerDual (K : Set (EuclideanSpace ℝ κ)) :
            Set (EuclideanSpace ℝ κ)) := by
        rw [ProperCone.mem_innerDual]; intro z hz
        have hle := htest x z hz
        rw [sub_self, inner_zero_right, neg_zero, zero_sub, inner_sub_right, hcomp, sub_zero,
          real_inner_comm] at hle
        linarith
      rwa [ProperCone.innerDual_innerDual] at hdual
    exact ⟨⟨add_sub_cancel _ _, hs_mem⟩, hy, hcomp, hr_zero⟩
  · rw [mem_kktProductCone_iff] at hv
    rw [hinner v, hr, inner_zero_left, neg_zero, zero_sub, inner_sub_right, hcomp, sub_zero,
      neg_nonpos]
    exact (ProperCone.mem_innerDual.mp hv) hs

end WithFintype
end KKTSaddleOperator

end Optimization
