module

public import PaperLib.NumericalAnalysis.FiniteElement.PetrovGalerkinLOD
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Two-Scale Formulation of Petrov–Galerkin Localized Orthogonal Decomposition

This module formalizes the coupled two-scale Hilbert space and variational Petrov–Galerkin
formulation of Localized Orthogonal Decomposition (LOD) on real Hilbert spaces:

1. **Two-scale Hilbert space**: `FiniteElement.TwoScaleSpace V_H W_loc`, realized via
   `WithLp 2 (↥V_H × PiLp 2 fun t ↦ ↥(W_loc t))` with squared norm `‖u_H‖² + ∑ t, ‖u_t‖²`,
   canonical projections `twoScaleCoarse`, `twoScaleFine`, inclusions `twoScaleInl`, `twoScaleInr`,
   finite-overlap sum bounds (`FiniteElement.sq_energyNorm_sum_le_overlap_sum`), and direct-sum
   dual norm splitting (`FiniteElement.dual_norm_sq_twoScaleSpace`).
2. **Two-scale variational system**: `FiniteElement.twoScaleBilin` and
   `FiniteElement.twoScaleRhs`, together with existence and uniqueness of the coupled solution
   `(u_H, (Q_t u_H)_t)` under PG–LOD coercivity
   (`FiniteElement.eq_twoScaleLift_of_isTwoScaleSolution`,
   `FiniteElement.existsUnique_isTwoScaleSolution`).
3. **Non-vacuity witness**: `FiniteElement.exists_twoScaleFormulation_witness`.

## References

* F. Albrecht, M. Ohlberger, and S. Rave, *A two-scale reduced basis method for the localized
  orthogonal decomposition*, SIAM J. Sci. Comput., 2021.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace BigOperators

universe u v w z

section TwoScaleSpaceAPI

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w}

/-- The coupled two-scale Hilbert space `V_H ⊕ (⊕_t W_loc t)` endowed with the `ℓ²` direct-sum
inner product and norm `‖(u_H, u_f)‖² = ‖u_H‖² + ∑ t, ‖u_f t‖²`. -/
abbrev TwoScaleSpace (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) : Type (max u w) :=
  WithLp 2 (↥V_H × PiLp 2 fun t : ι_T ↦ ↥(W_loc t))

/-- Coarse-component projection `(u_H, u_f) ↦ u_H` on `TwoScaleSpace`. -/
def twoScaleCoarse (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] V_H :=
  WithLp.fstL 2 ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t))

/-- Definitional unfolding of `FiniteElement.twoScaleCoarse`. -/
theorem twoScaleCoarse_def (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    twoScaleCoarse V_H W_loc =
      WithLp.fstL 2 ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleCoarse`. -/
theorem twoScaleCoarse_apply (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleCoarse V_H W_loc u = (WithLp.ofLp u).1 := by
  rfl

/-- Fine-component projection `(u_H, u_f) ↦ u_f` on `TwoScaleSpace`. -/
def twoScaleFine (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) :=
  WithLp.sndL 2 ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t))

/-- Definitional unfolding of `FiniteElement.twoScaleFine`. -/
theorem twoScaleFine_def (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    twoScaleFine V_H W_loc =
      WithLp.sndL 2 ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleFine`. -/
theorem twoScaleFine_apply (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleFine V_H W_loc u = (WithLp.ofLp u).2 := by
  rfl

/-- Canonical isometric inclusion `u_H ↦ (u_H, 0)` into `TwoScaleSpace`. -/
def twoScaleInl (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    V_H →L[ℝ] TwoScaleSpace V_H W_loc :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (↥V_H)
    (PiLp 2 fun t : ι_T ↦ ↥(W_loc t))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)))

/-- Definitional unfolding of `FiniteElement.twoScaleInl`. -/
theorem twoScaleInl_def (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_H : V_H) :
    twoScaleInl V_H W_loc u_H =
      WithLp.toLp 2 (u_H, (0 : PiLp 2 fun t : ι_T ↦ ↥(W_loc t))) := by
  rfl

/-- Coarse component of `FiniteElement.twoScaleInl`. -/
@[simp]
theorem twoScaleCoarse_twoScaleInl (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_H : V_H) :
    twoScaleCoarse V_H W_loc (twoScaleInl V_H W_loc u_H) = u_H := by
  rfl

/-- Fine component of `FiniteElement.twoScaleInl`. -/
@[simp]
theorem twoScaleFine_twoScaleInl (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_H : V_H) :
    twoScaleFine V_H W_loc (twoScaleInl V_H W_loc u_H) = 0 := by
  rfl

/-- Norm preservation for `FiniteElement.twoScaleInl`. -/
@[simp]
theorem norm_twoScaleInl [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_H : V_H) :
    ‖twoScaleInl V_H W_loc u_H‖ = ‖u_H‖ := by
  rw [twoScaleInl_def]
  have hsq : ‖WithLp.toLp 2 (u_H, (0 : PiLp 2 fun t : ι_T ↦ ↥(W_loc t)))‖ ^ 2 = ‖u_H‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

/-- Canonical isometric inclusion `u_f ↦ (0, u_f)` into `TwoScaleSpace`. -/
def twoScaleInr (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) →L[ℝ] TwoScaleSpace V_H W_loc :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (↥V_H)
    (PiLp 2 fun t : ι_T ↦ ↥(W_loc t))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (↥V_H) (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)))

/-- Definitional unfolding of `FiniteElement.twoScaleInr`. -/
theorem twoScaleInr_def (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_f : PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) :
    twoScaleInr V_H W_loc u_f = WithLp.toLp 2 ((0 : V_H), u_f) := by
  rfl

/-- Coarse component of `FiniteElement.twoScaleInr`. -/
@[simp]
theorem twoScaleCoarse_twoScaleInr (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_f : PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) :
    twoScaleCoarse V_H W_loc (twoScaleInr V_H W_loc u_f) = 0 := by
  rfl

/-- Fine component of `FiniteElement.twoScaleInr`. -/
@[simp]
theorem twoScaleFine_twoScaleInr (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_f : PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) :
    twoScaleFine V_H W_loc (twoScaleInr V_H W_loc u_f) = u_f := by
  rfl

/-- Norm preservation for `FiniteElement.twoScaleInr`. -/
@[simp]
theorem norm_twoScaleInr [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u_f : PiLp 2 fun t : ι_T ↦ ↥(W_loc t)) :
    ‖twoScaleInr V_H W_loc u_f‖ = ‖u_f‖ := by
  rw [twoScaleInr_def]
  have hsq : ‖WithLp.toLp 2 ((0 : V_H), u_f)‖ ^ 2 = ‖u_f‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

/-- Direct-sum decomposition `u = twoScaleInl (twoScaleCoarse u) + twoScaleInr (twoScaleFine u)`. -/
theorem twoScaleInl_add_twoScaleInr (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleInl V_H W_loc (twoScaleCoarse V_H W_loc u) +
      twoScaleInr V_H W_loc (twoScaleFine V_H W_loc u) = u := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (add_zero _) (zero_add _)

/-- Squared norm formula `‖u‖² = ‖u_H‖² + ∑ t, ‖u_t‖²` on `TwoScaleSpace`. -/
theorem norm_sq_twoScaleSpace [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    ‖u‖ ^ 2 =
      ‖((WithLp.ofLp u).1 : V)‖ ^ 2 + ∑ t : ι_T, ‖((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(WithLp.ofLp u).1‖ = ‖((WithLp.ofLp u).1 : V)‖ := (Submodule.norm_coe _).symm
  have h2 : ‖(WithLp.ofLp u).2‖ ^ 2 = ∑ t : ι_T, ‖((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ‖(WithLp.ofLp u).2.ofLp t‖ ^ 2 = ‖((WithLp.ofLp u).2.ofLp t : V)‖ ^ 2
    rw [Submodule.norm_coe]
  change ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 = _
  rw [h1, h2]

/-- Ambient embedding `u ↦ (u.ofLp.1 : V)` into `V` as a continuous linear map. -/
def twoScaleCoarseV (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] V :=
  V_H.subtypeL.comp (twoScaleCoarse V_H W_loc)

/-- Definitional unfolding of `FiniteElement.twoScaleCoarseV`. -/
theorem twoScaleCoarseV_def (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    twoScaleCoarseV V_H W_loc = V_H.subtypeL.comp (twoScaleCoarse V_H W_loc) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleCoarseV`. -/
@[simp]
theorem twoScaleCoarseV_apply (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleCoarseV V_H W_loc u = ((WithLp.ofLp u).1 : V) := by
  rfl

/-- Coordinate projection `u ↦ (u.ofLp.2.ofLp t : V)` into `V` as a continuous linear map. -/
def twoScaleFineV [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (t : ι_T) :
    TwoScaleSpace V_H W_loc →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((WithLp.ofLp u).2.ofLp t : V)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      change ‖((WithLp.ofLp u).2.ofLp t : V)‖ ≤ ‖u‖
      rw [Submodule.norm_coe]
      calc ‖(WithLp.ofLp u).2.ofLp t‖
          ≤ ‖(WithLp.ofLp u).2‖ := PiLp.norm_apply_le (WithLp.ofLp u).2 t
        _ ≤ ‖u‖ := by
            have hsq : ‖(WithLp.ofLp u).2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2]
              change _ ≤ ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2
              linarith [sq_nonneg ‖(WithLp.ofLp u).1‖]
            have hs := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs)

/-- Pointwise evaluation of `FiniteElement.twoScaleFineV`. -/
@[simp]
theorem twoScaleFineV_apply [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (t : ι_T) (u : TwoScaleSpace V_H W_loc) :
    twoScaleFineV V_H W_loc t u = ((WithLp.ofLp u).2.ofLp t : V) := by
  rfl

/-- Sum of fine-scale components `u ↦ ∑ t, (u.ofLp.2.ofLp t : V)` as a continuous linear map. -/
def twoScaleSumFineV [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] V :=
  ∑ t : ι_T, twoScaleFineV V_H W_loc t

/-- Definitional unfolding of `FiniteElement.twoScaleSumFineV`. -/
theorem twoScaleSumFineV_def [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    twoScaleSumFineV V_H W_loc = ∑ t : ι_T, twoScaleFineV V_H W_loc t := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleSumFineV`. -/
@[simp]
theorem twoScaleSumFineV_apply [Fintype ι_T] (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleSumFineV V_H W_loc u = ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V) := by
  simp [twoScaleSumFineV_def]

/-- The lifted two-scale right-hand side `v ↦ ℓ v_H` on `TwoScaleSpace V_H W_loc`. -/
def twoScaleRhs (ℓ : StrongDual ℝ V) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    StrongDual ℝ (TwoScaleSpace V_H W_loc) :=
  ℓ.comp (twoScaleCoarseV V_H W_loc)

/-- Definitional unfolding of `FiniteElement.twoScaleRhs`. -/
theorem twoScaleRhs_def (ℓ : StrongDual ℝ V) (V_H : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) :
    twoScaleRhs ℓ V_H W_loc = ℓ.comp (twoScaleCoarseV V_H W_loc) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleRhs`. -/
@[simp]
theorem twoScaleRhs_apply (ℓ : StrongDual ℝ V) (V_H : Submodule ℝ V)
    (W_loc : ι_T → Submodule ℝ V) (v : TwoScaleSpace V_H W_loc) :
    twoScaleRhs ℓ V_H W_loc v = ℓ ((WithLp.ofLp v).1 : V) := by
  rfl

/-- **Energy-norm finite-overlap sum inequality**:
`‖∑ t, v t‖_a^2 ≤ C_ovl * ∑ t, ‖v t‖_a^2`. -/
theorem sq_energyNorm_sum_le_overlap_sum {ι_K : Type z} [Fintype ι_T] [Fintype ι_K]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (h_a_psd : ∀ x : V, 0 ≤ a x x)
    (a_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ k : ι_K, a_cell k u v = a u v)
    (hsym : ∀ k : ι_K, ∀ u v : V, a_cell k u v = a_cell k v u)
    (hpsd : ∀ k : ι_K, ∀ u : V, 0 ≤ a_cell k u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (v : ι_T → V)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ w : V, a_cell k (v t) w = 0) :
    energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ (C_ovl : ℝ) * ∑ t : ι_T, energyNorm a (v t) ^ 2 := by
  rw [sq_energyNorm h_a_psd]
  have heq : ∑ t : ι_T, energyNorm a (v t) ^ 2 = ∑ t : ι_T, a (v t) (v t) :=
    Finset.sum_congr rfl fun t _ ↦ sq_energyNorm h_a_psd (v t)
  rw [heq]
  exact energy_sum_le_overlap_sum a a_cell hsum hsym hpsd active C_ovl hcard v hsupp

/-- **Ambient inner-product finite-overlap sum inequality**:
`‖∑ t, v t‖^2 ≤ C_ovl * ∑ t, ‖v t‖^2`. -/
theorem sq_norm_sum_le_overlap_sum {ι_K : Type z} [Fintype ι_T] [Fintype ι_K]
    (ip_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ k : ι_K, ip_cell k u v = ⟪u, v⟫_ℝ)
    (hsym : ∀ k : ι_K, ∀ u v : V, ip_cell k u v = ip_cell k v u)
    (hpsd : ∀ k : ι_K, ∀ u : V, 0 ≤ ip_cell k u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (v : ι_T → V)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ w : V, ip_cell k (v t) w = 0) :
    ‖∑ t : ι_T, v t‖ ^ 2 ≤ (C_ovl : ℝ) * ∑ t : ι_T, ‖v t‖ ^ 2 := by
  have h1 := energy_sum_le_overlap_sum (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) ip_cell
    hsum hsym hpsd active C_ovl hcard v hsupp
  have hself : ∀ w : V, (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) w w = ‖w‖ ^ 2 := fun w ↦ by
    change ⟪w, w⟫_ℝ = ‖w‖ ^ 2
    exact real_inner_self_eq_norm_sq w
  rw [hself] at h1
  simpa only [hself] using h1

private theorem exists_norm_le_one_lt_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) {r : ℝ} (hr : r < ‖φ‖) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ r < φ x := by
  have hne : ((fun x : X ↦ ‖φ x‖) '' Metric.ball 0 1).Nonempty :=
    ⟨‖φ 0‖, 0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hbdd : BddAbove ((fun x : X ↦ ‖φ x‖) '' Metric.ball 0 1) := by
    refine ⟨‖φ‖, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (φ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _)
      (mem_ball_zero_iff.mp hx).le)
  have hlt : r < sSup ((fun x : X ↦ ‖φ x‖) '' Metric.ball 0 1) := by
    rwa [ContinuousLinearMap.sSup_unit_ball_eq_norm]
  rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨_, ⟨x, hx, rfl⟩, hy⟩
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  rcases le_total 0 (φ x) with hpx | hnx
  · refine ⟨x, hx1, ?_⟩
    dsimp only at hy
    rwa [Real.norm_eq_abs, abs_of_nonneg hpx] at hy
  · refine ⟨-x, by simpa using hx1, ?_⟩
    rw [map_neg]
    dsimp only at hy
    rwa [Real.norm_eq_abs, abs_of_nonpos hnx] at hy

/-- **Direct-sum dual norm splitting** on `TwoScaleSpace`:
`‖φ‖² = ‖φ ∘ inl‖² + ‖φ ∘ inr‖²` for every `φ : StrongDual ℝ (TwoScaleSpace V_H W_loc)`. -/
theorem dual_norm_sq_twoScaleSpace [Fintype ι_T]
    (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (φ : StrongDual ℝ (TwoScaleSpace V_H W_loc)) :
    ‖φ‖ ^ 2 =
      ‖φ.comp (twoScaleInl V_H W_loc)‖ ^ 2 + ‖φ.comp (twoScaleInr V_H W_loc)‖ ^ 2 := by
  set φH := φ.comp (twoScaleInl V_H W_loc)
  set φf := φ.comp (twoScaleInr V_H W_loc)
  apply le_antisymm
  · have hle : ‖φ‖ ≤ Real.sqrt (‖φH‖ ^ 2 + ‖φf‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound φ (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsplit : φ u = φH (twoScaleCoarse V_H W_loc u) + φf (twoScaleFine V_H W_loc u) := by
        calc φ u = φ (twoScaleInl V_H W_loc (twoScaleCoarse V_H W_loc u) +
              twoScaleInr V_H W_loc (twoScaleFine V_H W_loc u)) := by
              rw [twoScaleInl_add_twoScaleInr]
          _ = φH (twoScaleCoarse V_H W_loc u) + φf (twoScaleFine V_H W_loc u) := by
              rw [map_add]; rfl
      have habs : ‖φ u‖ ≤ ‖φH‖ * ‖twoScaleCoarse V_H W_loc u‖ +
          ‖φf‖ * ‖twoScaleFine V_H W_loc u‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (φH.le_opNorm _) (φf.le_opNorm _))
      have hcs : (‖φH‖ * ‖twoScaleCoarse V_H W_loc u‖ +
          ‖φf‖ * ‖twoScaleFine V_H W_loc u‖) ^ 2 ≤ (‖φH‖ ^ 2 + ‖φf‖ ^ 2) * ‖u‖ ^ 2 := by
        have hu_sq : ‖twoScaleCoarse V_H W_loc u‖ ^ 2 + ‖twoScaleFine V_H W_loc u‖ ^ 2 =
            ‖u‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          rfl
        rw [← hu_sq]
        nlinarith [sq_nonneg (‖φH‖ * ‖twoScaleFine V_H W_loc u‖ -
          ‖φf‖ * ‖twoScaleCoarse V_H W_loc u‖)]
      have hnn : 0 ≤ ‖φH‖ * ‖twoScaleCoarse V_H W_loc u‖ +
          ‖φf‖ * ‖twoScaleFine V_H W_loc u‖ := by positivity
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq hnn, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)] at hsqrt
      exact habs.trans hsqrt
    have hsq := pow_le_pow_left₀ (norm_nonneg φ) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  · by_contra hlt
    push Not at hlt
    set D : ℝ := ‖φH‖ ^ 2 + ‖φf‖ ^ 2 - ‖φ‖ ^ 2
    have hD : 0 < D := sub_pos.mpr hlt
    have happroxH : ∀ ε > 0, ∃ x_H : V_H, ‖x_H‖ ≤ 1 ∧ ‖φH‖ - ε ≤ φH x_H := by
      intro ε hε
      rcases eq_or_lt_of_le (norm_nonneg φH) with h0 | hpos
      · refine ⟨0, by simp, ?_⟩
        rw [map_zero, ← h0]
        linarith
      · rcases exists_norm_le_one_lt_apply φH (show ‖φH‖ - ε < ‖φH‖ by linarith) with
          ⟨x, hx1, hx2⟩
        exact ⟨x, hx1, hx2.le⟩
    have happroxf : ∀ ε > 0, ∃ x_f : (PiLp 2 fun t : ι_T ↦ ↥(W_loc t)),
        ‖x_f‖ ≤ 1 ∧ ‖φf‖ - ε ≤ φf x_f := by
      intro ε hε
      rcases eq_or_lt_of_le (norm_nonneg φf) with h0 | hpos
      · refine ⟨0, by simp, ?_⟩
        rw [map_zero, ← h0]
        linarith
      · rcases exists_norm_le_one_lt_apply φf (show ‖φf‖ - ε < ‖φf‖ by linarith) with
          ⟨x, hx1, hx2⟩
        exact ⟨x, hx1, hx2.le⟩
    have hquad : ∀ ε > 0, ε * (‖φH‖ + ‖φf‖) ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 →
        ‖φH‖ ^ 2 + ‖φf‖ ^ 2 - 2 * ε * (‖φH‖ + ‖φf‖) ≤ ‖φ‖ ^ 2 := by
      intro ε hε hε_le
      rcases happroxH ε hε with ⟨xH, hxH_n, hxH_v⟩
      rcases happroxf ε hε with ⟨xf, hxf_n, hxf_v⟩
      set u := ‖φH‖ • twoScaleInl V_H W_loc xH + ‖φf‖ • twoScaleInr V_H W_loc xf
      have hu_norm_sq : ‖u‖ ^ 2 ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 := by
        have hcomp : u = WithLp.toLp 2 (‖φH‖ • xH, ‖φf‖ • xf) := by
          apply WithLp.ofLp_injective 2
          ext <;> simp [u, twoScaleInl_def, twoScaleInr_def]
        rw [hcomp, WithLp.prod_norm_sq_eq_of_L2]
        have h1 : ‖‖φH‖ • xH‖ ≤ ‖φH‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_right (norm_nonneg _) hxH_n
        have h2 : ‖‖φf‖ • xf‖ ≤ ‖φf‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_right (norm_nonneg _) hxf_n
        have h1sq : ‖‖φH‖ • xH‖ ^ 2 ≤ ‖φH‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2sq : ‖‖φf‖ • xf‖ ^ 2 ≤ ‖φf‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        change ‖‖φH‖ • xH‖ ^ 2 + ‖‖φf‖ • xf‖ ^ 2 ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2
        linarith
      have hval : ‖φH‖ ^ 2 + ‖φf‖ ^ 2 - ε * (‖φH‖ + ‖φf‖) ≤ φ u := by
        have hlin : φ u = ‖φH‖ * φH xH + ‖φf‖ * φf xf := by
          simp only [u, map_add, map_smul, smul_eq_mul]
          rfl
        rw [hlin]
        have h1 : ‖φH‖ * (‖φH‖ - ε) ≤ ‖φH‖ * φH xH :=
          mul_le_mul_of_nonneg_left hxH_v (norm_nonneg _)
        have h2 : ‖φf‖ * (‖φf‖ - ε) ≤ ‖φf‖ * φf xf :=
          mul_le_mul_of_nonneg_left hxf_v (norm_nonneg _)
        linarith
      have hbound : φ u ≤ ‖φ‖ * ‖u‖ := le_trans (le_abs_self _) (φ.le_opNorm u)
      rcases eq_or_lt_of_le (show 0 ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 by positivity) with hz | hpos
      · have hz1 : ‖φH‖ = 0 := by nlinarith [sq_nonneg ‖φH‖, sq_nonneg ‖φf‖]
        have hz2 : ‖φf‖ = 0 := by nlinarith [sq_nonneg ‖φH‖, sq_nonneg ‖φf‖]
        rw [hz1, hz2]
        nlinarith [norm_nonneg φ]
      · have hm : 0 ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 - ε * (‖φH‖ + ‖φf‖) := sub_nonneg.mpr hε_le
        have hsq1 : (‖φH‖ ^ 2 + ‖φf‖ ^ 2 - ε * (‖φH‖ + ‖φf‖)) ^ 2 ≤ (‖φ‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ hm (hval.trans hbound) 2
        have hsq2 : (‖φ‖ * ‖u‖) ^ 2 ≤ ‖φ‖ ^ 2 * (‖φH‖ ^ 2 + ‖φf‖ ^ 2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hu_norm_sq (sq_nonneg _)
        have hsq3 := hsq1.trans hsq2
        have hexp : (‖φH‖ ^ 2 + ‖φf‖ ^ 2) ^ 2 -
            2 * ε * (‖φH‖ + ‖φf‖) * (‖φH‖ ^ 2 + ‖φf‖ ^ 2) ≤
            (‖φH‖ ^ 2 + ‖φf‖ ^ 2 - ε * (‖φH‖ + ‖φf‖)) ^ 2 := by
          nlinarith [sq_nonneg (ε * (‖φH‖ + ‖φf‖))]
        have hfin := hexp.trans hsq3
        have hdiv : (‖φH‖ ^ 2 + ‖φf‖ ^ 2 - 2 * ε * (‖φH‖ + ‖φf‖)) * (‖φH‖ ^ 2 + ‖φf‖ ^ 2) ≤
            ‖φ‖ ^ 2 * (‖φH‖ ^ 2 + ‖φf‖ ^ 2) := by
          linarith
        exact le_of_mul_le_mul_right hdiv hpos
    have hsum_pos : 0 < ‖φH‖ + ‖φf‖ := by
      by_contra hle0
      push Not at hle0
      have h0H : ‖φH‖ = 0 := by linarith [norm_nonneg φH, norm_nonneg φf]
      have h0f : ‖φf‖ = 0 := by linarith [norm_nonneg φH, norm_nonneg φf]
      rw [h0H, h0f] at hlt
      linarith [sq_nonneg ‖φ‖]
    have hD_le : D ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 := by
      dsimp [D]
      linarith [sq_nonneg ‖φ‖]
    have hε_le : D / (4 * (‖φH‖ + ‖φf‖)) * (‖φH‖ + ‖φf‖) ≤ ‖φH‖ ^ 2 + ‖φf‖ ^ 2 := by
      have h1 : D / (4 * (‖φH‖ + ‖φf‖)) * (‖φH‖ + ‖φf‖) = D / 4 := by
        field_simp [hsum_pos.ne']
      rw [h1]
      linarith
    have hbad := hquad (D / (4 * (‖φH‖ + ‖φf‖))) (by positivity) hε_le
    have hcancel : 2 * (D / (4 * (‖φH‖ + ‖φf‖))) * (‖φH‖ + ‖φf‖) = D / 2 := by
      field_simp [hsum_pos.ne']
      norm_num
    rw [hcancel] at hbad
    dsimp [D] at hbad
    linarith

end TwoScaleSpaceAPI

section TwoScaleVariational

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

/-- The coupled two-scale bilinear form on `TwoScaleSpace V_H W_loc`:
`B(u, v) = a (u_H - ∑ t, u_t) v_H + √ρ * ∑ t, (a u_t v_t - a_loc t u_H v_t)`. -/
def twoScaleBilin (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ :=
  a.bilinearComp (twoScaleCoarseV V_H W_loc - twoScaleSumFineV V_H W_loc)
    (twoScaleCoarseV V_H W_loc) +
    Real.sqrt ρ • ∑ t : ι_T,
      (a.bilinearComp (twoScaleFineV V_H W_loc t) (twoScaleFineV V_H W_loc t) -
        (a_loc t).bilinearComp (twoScaleCoarseV V_H W_loc) (twoScaleFineV V_H W_loc t))

/-- Definitional unfolding of `FiniteElement.twoScaleBilin`. -/
theorem twoScaleBilin_def (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) :
    twoScaleBilin a a_loc ρ V_H W_loc =
      a.bilinearComp (twoScaleCoarseV V_H W_loc - twoScaleSumFineV V_H W_loc)
        (twoScaleCoarseV V_H W_loc) +
        Real.sqrt ρ • ∑ t : ι_T,
          (a.bilinearComp (twoScaleFineV V_H W_loc t) (twoScaleFineV V_H W_loc t) -
            (a_loc t).bilinearComp (twoScaleCoarseV V_H W_loc) (twoScaleFineV V_H W_loc t)) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.twoScaleBilin`. -/
@[simp]
theorem twoScaleBilin_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V)
    (u v : TwoScaleSpace V_H W_loc) :
    twoScaleBilin a a_loc ρ V_H W_loc u v =
      a (((WithLp.ofLp u).1 : V) - ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V))
        ((WithLp.ofLp v).1 : V) +
        Real.sqrt ρ * ∑ t : ι_T,
          (a ((WithLp.ofLp u).2.ofLp t : V) ((WithLp.ofLp v).2.ofLp t : V) -
            a_loc t ((WithLp.ofLp u).1 : V) ((WithLp.ofLp v).2.ofLp t : V)) := by
  simp only [twoScaleBilin_def, add_apply, smul_apply, sum_apply, sub_apply,
    ContinuousLinearMap.bilinearComp_apply, twoScaleCoarseV_apply, twoScaleSumFineV_apply,
    twoScaleFineV_apply, smul_eq_mul]

/-- Predicate stating that `u : TwoScaleSpace V_H W_loc` solves the two-scale variational
system `twoScaleBilin a a_loc ρ V_H W_loc u v = twoScaleRhs ℓ V_H W_loc v` for all `v`. -/
def IsTwoScaleSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (ℓ : StrongDual ℝ V)
    (u : TwoScaleSpace V_H W_loc) : Prop :=
  ∀ v : TwoScaleSpace V_H W_loc,
    twoScaleBilin a a_loc ρ V_H W_loc u v = twoScaleRhs ℓ V_H W_loc v

/-- Definitional unfolding of `FiniteElement.IsTwoScaleSolution`. -/
theorem isTwoScaleSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (ρ : ℝ) (V_H : Submodule ℝ V) (W_loc : ι_T → Submodule ℝ V) (ℓ : StrongDual ℝ V)
    (u : TwoScaleSpace V_H W_loc) :
    IsTwoScaleSolution a a_loc ρ V_H W_loc ℓ u ↔
      ∀ v : TwoScaleSpace V_H W_loc,
        twoScaleBilin a a_loc ρ V_H W_loc u v = twoScaleRhs ℓ V_H W_loc v := by
  rfl

/-- The canonical lift `(u_H, (Q_{ℓ,t} u_H)_t)` in `TwoScaleSpace V_H W_loc` of the coarse
PG–LOD solution `u_H = pgLodCoarseSol h_pg ℓ`. -/
def twoScaleLift {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ℓ : StrongDual ℝ V) : TwoScaleSpace V_H W_loc :=
  let u_H := pgLodCoarseSol h_pg ℓ
  WithLp.toLp 2 (u_H, WithLp.toLp 2 fun t : ι_T ↦ localCorrector h_a W_loc a_loc t (u_H : V))

/-- Definitional unfolding of `FiniteElement.twoScaleLift`. -/
theorem twoScaleLift_def {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ℓ : StrongDual ℝ V) :
    twoScaleLift h_a h_pg ℓ =
      let u_H := pgLodCoarseSol h_pg ℓ
      WithLp.toLp 2
        (u_H, WithLp.toLp 2 fun t : ι_T ↦ localCorrector h_a W_loc a_loc t (u_H : V)) := by
  rfl

/-- Coarse component of `FiniteElement.twoScaleLift`. -/
@[simp]
theorem twoScaleCoarse_twoScaleLift {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ℓ : StrongDual ℝ V) :
    twoScaleCoarse V_H W_loc (twoScaleLift h_a h_pg ℓ) = pgLodCoarseSol h_pg ℓ := by
  rfl

/-- Fine coordinate of `FiniteElement.twoScaleLift`. -/
@[simp]
theorem twoScaleFine_ofLp_twoScaleLift {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ℓ : StrongDual ℝ V) (t : ι_T) :
    (twoScaleFine V_H W_loc (twoScaleLift h_a h_pg ℓ)).ofLp t =
      localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) := by
  rfl

/-- **Existence of the two-scale solution**:
`twoScaleLift h_a h_pg ℓ` solves the coupled two-scale variational system for every `ρ : ℝ`. -/
theorem twoScaleLift_isTwoScaleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    (ρ : ℝ) (ℓ : StrongDual ℝ V) :
    IsTwoScaleSolution a a_loc ρ V_H W_loc ℓ (twoScaleLift h_a h_pg ℓ) := by
  intro v
  rw [twoScaleBilin_apply, twoScaleRhs_apply]
  have h1 : a (((WithLp.ofLp (twoScaleLift h_a h_pg ℓ)).1 : V) -
      ∑ t : ι_T, ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ)).2.ofLp t : V))
        ((WithLp.ofLp v).1 : V) = ℓ ((WithLp.ofLp v).1 : V) := by
    have hsum : ∑ t : ι_T, (localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V) =
        sumLocalCorrector h_a W_loc a_loc (pgLodCoarseSol h_pg ℓ : V) :=
      (sumLocalCorrector_apply h_a W_loc a_loc _).symm
    change a ((pgLodCoarseSol h_pg ℓ : V) -
      ∑ t : ι_T, (localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V))
        ((WithLp.ofLp v).1 : V) = ℓ ((WithLp.ofLp v).1 : V)
    rw [hsum]
    exact apply_pgLodCoarseSol_eq h_pg ℓ (WithLp.ofLp v).1
  have h2 : ∑ t : ι_T,
      (a ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ)).2.ofLp t : V) ((WithLp.ofLp v).2.ofLp t : V) -
        a_loc t ((WithLp.ofLp (twoScaleLift h_a h_pg ℓ)).1 : V)
          ((WithLp.ofLp v).2.ofLp t : V)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have heq : a (localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V)
        ((WithLp.ofLp v).2.ofLp t : V) =
        a_loc t (pgLodCoarseSol h_pg ℓ : V) ((WithLp.ofLp v).2.ofLp t : V) :=
      apply_localCorrector_eq h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V)
        ((WithLp.ofLp v).2.ofLp t).2
    change a (localCorrector h_a W_loc a_loc t (pgLodCoarseSol h_pg ℓ : V) : V)
        ((WithLp.ofLp v).2.ofLp t : V) -
        a_loc t (pgLodCoarseSol h_pg ℓ : V) ((WithLp.ofLp v).2.ofLp t : V) = 0
    rw [heq, sub_self]
  rw [h1, h2, mul_zero, add_zero]

/-- **Uniqueness of the two-scale solution**:
for `0 < ρ`, every two-scale solution equals `twoScaleLift h_a h_pg ℓ`. -/
theorem eq_twoScaleLift_of_isTwoScaleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {ρ : ℝ} (hρ : 0 < ρ) {ℓ : StrongDual ℝ V} {u : TwoScaleSpace V_H W_loc}
    (hu : IsTwoScaleSolution a a_loc ρ V_H W_loc ℓ u) :
    u = twoScaleLift h_a h_pg ℓ := by
  classical
  have hu_f : ∀ t : ι_T, (WithLp.ofLp u).2.ofLp t =
      localCorrector h_a W_loc a_loc t ((WithLp.ofLp u).1 : V) := by
    intro t
    refine eq_localCorrector h_a W_loc a_loc t fun z hz ↦ ?_
    let vf : PiLp 2 fun s : ι_T ↦ ↥(W_loc s) :=
      WithLp.toLp 2 (Pi.single t (⟨z, hz⟩ : W_loc t))
    have htest := hu (twoScaleInr V_H W_loc vf)
    rw [twoScaleBilin_apply, twoScaleRhs_apply] at htest
    have hsum_zero : ∑ s : ι_T,
        (a ((WithLp.ofLp u).2.ofLp s : V) ((vf.ofLp s : W_loc s) : V) -
          a_loc s ((WithLp.ofLp u).1 : V) ((vf.ofLp s : W_loc s) : V)) =
        a (((WithLp.ofLp u).2.ofLp t : V)) z - a_loc t ((WithLp.ofLp u).1 : V) z := by
      rw [Finset.sum_eq_single t]
      · simp [vf]
      · intro s _ hs
        simp [vf, hs]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    change a (((WithLp.ofLp u).1 : V) - ∑ s : ι_T, ((WithLp.ofLp u).2.ofLp s : V)) (0 : V) +
        Real.sqrt ρ * ∑ s : ι_T,
          (a ((WithLp.ofLp u).2.ofLp s : V) ((vf.ofLp s : W_loc s) : V) -
            a_loc s ((WithLp.ofLp u).1 : V) ((vf.ofLp s : W_loc s) : V)) = ℓ (0 : V) at htest
    rw [map_zero, map_zero, zero_add, hsum_zero] at htest
    have hsqpos : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    have hdiff : a ((WithLp.ofLp u).2.ofLp t : V) z - a_loc t ((WithLp.ofLp u).1 : V) z = 0 :=
      (mul_eq_zero.mp htest).resolve_left hsqpos
    exact sub_eq_zero.mp hdiff
  have hu_H : (WithLp.ofLp u).1 = pgLodCoarseSol h_pg ℓ := by
    refine eq_pgLodCoarseSol h_pg fun v_H ↦ ?_
    have htest := hu (twoScaleInl V_H W_loc v_H)
    rw [twoScaleBilin_apply, twoScaleRhs_apply] at htest
    have hfine0 : ∀ t : ι_T, ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V) = 0 :=
      fun _ ↦ rfl
    have hsum0 : ∑ t : ι_T,
        (a ((WithLp.ofLp u).2.ofLp t : V)
            ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V) -
          a_loc t ((WithLp.ofLp u).1 : V)
            ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hfine0 t, map_zero, map_zero, sub_zero]
    have hcor : ∑ t : ι_T, ((WithLp.ofLp u).2.ofLp t : V) =
        sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp u).1 : V) := by
      rw [sumLocalCorrector_apply]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [hu_f t]
    rw [hsum0, mul_zero, add_zero, hcor] at htest
    exact htest
  apply WithLp.ofLp_injective 2
  refine Prod.ext hu_H ?_
  apply PiLp.ext
  intro t
  rw [hu_f t, hu_H]
  rfl

/-- **Existence and uniqueness of the two-scale solution**. -/
theorem existsUnique_isTwoScaleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    {a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ}
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {ρ : ℝ} (hρ : 0 < ρ) (ℓ : StrongDual ℝ V) :
    ∃! u : TwoScaleSpace V_H W_loc, IsTwoScaleSolution a a_loc ρ V_H W_loc ℓ u :=
  ⟨twoScaleLift h_a h_pg ℓ, twoScaleLift_isTwoScaleSolution h_a h_pg ρ ℓ,
    fun _ hu ↦ eq_twoScaleLift_of_isTwoScaleSolution h_a h_pg hρ hu⟩

end TwoScaleVariational

section NonVacuityWitness

private def witnessBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ

private theorem witnessBilin_coercive : IsCoercive witnessBilin :=
  ⟨1, zero_lt_one, fun v ↦ by
    rw [mul_assoc, ← sq]
    change (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]⟩

private def witnessVH : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ !₂[(1 : ℝ), 0]

private def witnessWloc (_ : Unit) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ !₂[(0 : ℝ), 1]

private def witnessRhs : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) 0

/-- **Joint non-vacuity witness** for `TwoScaleFormulation`:
on `V = EuclideanSpace ℝ (Fin 2)` with nontrivial orthogonal splitting `V_H = ℝ · e_0` and
`W_loc () = ℝ · e_1`, the two-scale variational system admits a unique nonzero solution. -/
theorem exists_twoScaleFormulation_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a)
      (V_H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace V_H)
      (W_loc : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ t, CompleteSpace (W_loc t))
      (a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      twoScaleLift h_a h_pg ℓ ≠ 0 ∧
      IsTwoScaleSolution a a_loc 1 V_H W_loc ℓ (twoScaleLift h_a h_pg ℓ) := by
  let a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun _ ↦ witnessBilin
  have horth : ∀ x ∈ witnessVH, ∀ y ∈ witnessWloc (), witnessBilin x y = 0 := by
    intro x hx y hy
    rw [witnessVH, Submodule.mem_span_singleton] at hx
    rw [witnessWloc, Submodule.mem_span_singleton] at hy
    rcases hx with ⟨c, rfl⟩
    rcases hy with ⟨d, rfl⟩
    change ⟪c • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)),
      d • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp
  have hQ0 : ∀ w_H : witnessVH,
      sumLocalCorrector witnessBilin_coercive witnessWloc a_loc
        (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
    intro w_H
    rw [sumLocalCorrector_apply, Finset.sum_eq_single ()]
    · have hq : localCorrector witnessBilin_coercive witnessWloc a_loc ()
          (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
        refine (eq_localCorrector witnessBilin_coercive witnessWloc a_loc () fun z hz ↦ ?_).symm
        rw [Submodule.coe_zero, map_zero]
        change 0 = witnessBilin (w_H : EuclideanSpace ℝ (Fin 2)) z
        exact (horth _ w_H.2 z hz).symm
      rw [hq, Submodule.coe_zero]
    · intro b _ hb; exact absurd (Subsingleton.elim b ()) hb
    · intro hmem; exact absurd (Finset.mem_univ ()) hmem
  have h_pg : IsCoercive (pgLodForm witnessBilin
      (sumLocalCorrector witnessBilin_coercive witnessWloc a_loc) witnessVH) := by
    refine ⟨1, zero_lt_one, fun w_H ↦ ?_⟩
    rw [pgLodForm_apply, hQ0 w_H, sub_zero, mul_assoc, ← sq, one_mul, ← Submodule.norm_coe w_H]
    change ‖(w_H : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      ⟪(w_H : EuclideanSpace ℝ (Fin 2)), (w_H : EuclideanSpace ℝ (Fin 2))⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
  refine ⟨witnessBilin, witnessBilin_coercive, witnessVH, inferInstance, witnessWloc, inferInstance,
    a_loc, h_pg, witnessRhs, ?_,
    twoScaleLift_isTwoScaleSolution witnessBilin_coercive h_pg 1 witnessRhs⟩
  intro h0
  let e0 : witnessVH := ⟨!₂[(1 : ℝ), 0], Submodule.subset_span (Set.mem_singleton _)⟩
  have htest := twoScaleLift_isTwoScaleSolution witnessBilin_coercive h_pg 1 witnessRhs
    (twoScaleInl witnessVH witnessWloc e0)
  rw [h0, map_zero] at htest
  change (0 : ℝ) = twoScaleRhs witnessRhs witnessVH witnessWloc
    (twoScaleInl witnessVH witnessWloc e0) at htest
  rw [twoScaleRhs_apply, twoScaleInl_def] at htest
  simp [witnessRhs, e0] at htest

end NonVacuityWitness

end FiniteElement

end

end
