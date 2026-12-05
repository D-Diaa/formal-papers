module

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Penalized Frozen Newton Regularization under Joint Range Invariance

Hilbert-space operator calculus and convergence guarantees for Tikhonov-penalized frozen Newton
methods solving nonlinear inverse problems `F x = h` with affine penalty `P₀ x = p₀` across
complete real inner product spaces `X`, `Y`, and `Z`.

## Main declarations

- Operator calculus (`Optimization.RangeInvarianceNewton`): `combinedOp`, `ofLp_combinedOp_apply`,
  `adjoint_combinedOp_apply`, `adjoint_combinedOp_comp_self`, `ker_combinedOp`,
  `inf_ker_eq_bot_iff`, `penalizedNormalOp`, `penalizedNormalEquiv`,
  `norm_penalizedNormalEquiv_symm_apply_adjoint_le`,
  `norm_penalizedNormalEquiv_symm_apply_adjoint_right_le`,
  `norm_penalizedNormalEquiv_symm_comp_normal_le_one`, `norm_smul_penalizedNormalEquiv_symm_le`,
  `tendsto_smul_penalizedNormalEquiv_symm_zero`, `tendsto_smul_penalizedNormalEquiv_symm_seq_zero`.
- Iteration & convergence (`Optimization.RangeInvarianceNewton`): `frozenNewtonPenaltyStep`,
  `frozenNewtonPenaltyIter`, `IsJointRangeInvariantOn`, `IsJointRangeInvariantOn.of_basepoint`,
  `frozenNewtonPenaltyStep_sub_eq`, `norm_frozenNewtonPenaltyStep_sub_le`,
  `mem_ball_frozenNewtonPenaltyIter_exact`, `tendsto_frozenNewtonPenaltyIter_exact`,
  `tendsto_atTop_of_antitone_tendsto_zero`, `tendsto_frozenNewtonPenaltyIter_noisy`,
  `tendsto_frozenNewtonPenaltyIter_noisy_geom`, `frozenNewtonPenaltyIter_const_of_zero`,
  `exists_nonlinear_complementary_ker_convergence`,
  `exists_not_tendsto_frozenNewtonPenaltyIter_of_ker_ne_bot`.
-/

public noncomputable section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace Optimization.RangeInvarianceNewton

universe u v w

/-! ### Part 1: Combined product operator, joint range invariance, and penalized normal operator -/

section CombinedOpNormed
variable {X : Type u} {Y : Type v} {Z : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : X →L[ℝ] Y) (P₀ : X →L[ℝ] Z)

/-- The `ℓ²`-product combined bounded linear operator `(K, P₀) : X →L[ℝ] WithLp 2 (Y × Z)`. -/
def combinedOp : X →L[ℝ] WithLp 2 (Y × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toContinuousLinearMap.comp (K.prod P₀)

theorem combinedOp_def : combinedOp K P₀ =
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toContinuousLinearMap.comp (K.prod P₀) := by rfl

@[simp, grind =] theorem ofLp_combinedOp_apply (x : X) : (combinedOp K P₀ x).ofLp = (K x, P₀ x) :=
  by rfl

@[simp, grind =] theorem fst_combinedOp_apply (x : X) : (combinedOp K P₀ x).fst = K x := by rfl

@[simp, grind =] theorem snd_combinedOp_apply (x : X) : (combinedOp K P₀ x).snd = P₀ x := by rfl

/-- The kernel of `combinedOp K P₀` is the intersection `ker K ⊓ ker P₀`. -/
theorem ker_combinedOp : LinearMap.ker (combinedOp K P₀ : X →ₗ[ℝ] WithLp 2 (Y × Z)) =
    LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (P₀ : X →ₗ[ℝ] Z) := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_inf, ContinuousLinearMap.coe_coe,
    ← WithLp.ofLp_eq_zero, ofLp_combinedOp_apply, Prod.mk_eq_zero]

/-- Characterization of trivial joint nullspace `ker K ⊓ ker P₀ = ⊥`. -/
theorem inf_ker_eq_bot_iff : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (P₀ : X →ₗ[ℝ] Z) = ⊥ ↔
    ∀ x, K x = 0 → P₀ x = 0 → x = 0 := by
  simp only [Submodule.eq_bot_iff, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, and_imp]
end CombinedOpNormed

section RangeInvarianceNormed
variable {X : Type u} {Y : Type v} {Z : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Joint `(F, P₀)`-range invariance relative to `K` on `s : Set X` around `x_star : X`. -/
def IsJointRangeInvariantOn (F : X → Y) (K : X →L[ℝ] Y) (P₀ : X →L[ℝ] Z) (r : X → X)
    (s : Set X) (x_star : X) (c_r : ℝ) : Prop :=
  (∀ x ∈ s, F x - F x_star = K (r x - r x_star)) ∧
    (∀ x ∈ s, P₀ (x - x_star) = P₀ (r x - r x_star)) ∧
    (∀ x ∈ s, ‖r x - r x_star - (x - x_star)‖ ≤ c_r * ‖x - x_star‖)

theorem isJointRangeInvariantOn_def (F : X → Y) (K : X →L[ℝ] Y) (P₀ : X →L[ℝ] Z) (r : X → X)
    (s : Set X) (x_star : X) (c_r : ℝ) : IsJointRangeInvariantOn F K P₀ r s x_star c_r =
      ((∀ x ∈ s, F x - F x_star = K (r x - r x_star)) ∧
        (∀ x ∈ s, P₀ (x - x_star) = P₀ (r x - r x_star)) ∧
        (∀ x ∈ s, ‖r x - r x_star - (x - x_star)‖ ≤ c_r * ‖x - x_star‖)) := by rfl

@[simp, grind =]
theorem isJointRangeInvariantOn_iff {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z} {r : X → X}
    {s : Set X} {x_star : X} {c_r : ℝ} : IsJointRangeInvariantOn F K P₀ r s x_star c_r ↔
      (∀ x ∈ s, F x - F x_star = K (r x - r x_star)) ∧
        (∀ x ∈ s, P₀ (x - x_star) = P₀ (r x - r x_star)) ∧
        (∀ x ∈ s, ‖r x - r x_star - (x - x_star)‖ ≤ c_r * ‖x - x_star‖) := by rfl

/-- Basepoint constructor deducing `IsJointRangeInvariantOn` centered at `x_star ∈ s`. -/
theorem IsJointRangeInvariantOn.of_basepoint {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z}
    {r : X → X} {s : Set X} {x₀ x_star : X} {c_r : ℝ} (hx_star : x_star ∈ s)
    (hF : ∀ x ∈ s, F x - F x₀ = K (r x)) (hP : ∀ x ∈ s, P₀ (x - x₀) = P₀ (r x))
    (hr : ∀ x ∈ s, ‖r x - r x_star - (x - x_star)‖ ≤ c_r * ‖x - x_star‖) :
    IsJointRangeInvariantOn F K P₀ r s x_star c_r :=
  ⟨fun x hx ↦ by
    rw [show F x - F x_star = (F x - F x₀) - (F x_star - F x₀) by abel, hF x hx, hF x_star hx_star,
      ← map_sub],
   fun x hx ↦ by
    rw [show x - x_star = (x - x₀) - (x_star - x₀) by abel, map_sub, hP x hx, hP x_star hx_star,
      ← map_sub], hr⟩
end RangeInvarianceNormed

section PenalizedNormalHilbert
variable {X : Type u} {Y : Type v} {Z : Type w}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

section OperatorEstimates
variable (K : X →L[ℝ] Y) (P₀ : X →L[ℝ] Z)

/-- Pointwise Hilbert-adjoint `(combinedOp K P₀).adjoint w = K.adjoint w.fst + P₀.adjoint w.snd`. -/
@[simp, grind =] theorem adjoint_combinedOp_apply (w : WithLp 2 (Y × Z)) :
    (combinedOp K P₀).adjoint w = K.adjoint w.fst + P₀.adjoint w.snd := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [(combinedOp K P₀).adjoint_inner_left, WithLp.prod_inner_apply, ofLp_combinedOp_apply,
    inner_add_left, K.adjoint_inner_left, P₀.adjoint_inner_left]; rfl

/-- Normal composition `(combinedOp K P₀).adjoint.comp (combinedOp K P₀) = K* K + P₀* P₀`. -/
@[simp, grind =] theorem adjoint_combinedOp_comp_self :
    (combinedOp K P₀).adjoint.comp (combinedOp K P₀) = K.adjoint.comp K + P₀.adjoint.comp P₀ := by
  ext x; simp

/-- The Tikhonov-penalized normal operator `K* K + P₀* P₀ + ε • id_X : X →L[ℝ] X`. -/
def penalizedNormalOp (ε : ℝ) : X →L[ℝ] X := (combinedOp K P₀).tikhonovNormalOp ε

theorem penalizedNormalOp_def (ε : ℝ) :
    penalizedNormalOp K P₀ ε = (combinedOp K P₀).tikhonovNormalOp ε := by rfl

/-- Explicit operator sum form `K* K + P₀* P₀ + ε • id_X` of `penalizedNormalOp`. -/
theorem penalizedNormalOp_eq (ε : ℝ) : penalizedNormalOp K P₀ ε =
    K.adjoint.comp K + P₀.adjoint.comp P₀ + ε • ContinuousLinearMap.id ℝ X := by
  rw [penalizedNormalOp_def, ContinuousLinearMap.tikhonovNormalOp_def,
    adjoint_combinedOp_comp_self]; rfl

@[simp, grind =] theorem penalizedNormalOp_apply (ε : ℝ) (x : X) :
    penalizedNormalOp K P₀ ε x = K.adjoint (K x) + P₀.adjoint (P₀ x) + ε • x := by
  rw [penalizedNormalOp_eq]; simp [add_assoc]

/-- Topological linear isomorphism `X ≃L[ℝ] X` induced by `K* K + P₀* P₀ + ε • id_X` (`0 < ε`). -/
def penalizedNormalEquiv {ε : ℝ} (hε : 0 < ε) : X ≃L[ℝ] X :=
  (combinedOp K P₀).tikhonovNormalEquiv hε

theorem penalizedNormalEquiv_def {ε : ℝ} (hε : 0 < ε) :
    penalizedNormalEquiv K P₀ hε = (combinedOp K P₀).tikhonovNormalEquiv hε := by rfl

@[simp] theorem coe_penalizedNormalEquiv {ε : ℝ} (hε : 0 < ε) :
    (penalizedNormalEquiv K P₀ hε : X →L[ℝ] X) = penalizedNormalOp K P₀ ε := by
  rw [penalizedNormalEquiv_def, penalizedNormalOp_def, ContinuousLinearMap.coe_tikhonovNormalEquiv]

@[simp] theorem penalizedNormalEquiv_apply {ε : ℝ} (hε : 0 < ε) (x : X) :
    penalizedNormalEquiv K P₀ hε x = penalizedNormalOp K P₀ ε x := by
  rw [penalizedNormalEquiv_def, penalizedNormalOp_def,
    ContinuousLinearMap.tikhonovNormalEquiv_apply]

theorem penalizedNormalOp_penalizedNormalEquiv_symm {ε : ℝ} (hε : 0 < ε) (x : X) :
    penalizedNormalOp K P₀ ε ((penalizedNormalEquiv K P₀ hε).symm x) = x := by
  rw [← penalizedNormalEquiv_apply K P₀ hε, ContinuousLinearEquiv.apply_symm_apply]

/-- Universal smoothing bound `‖(K* K + P₀* P₀ + ε I)⁻¹ (K* y)‖ ≤ (2 * √ε)⁻¹ * ‖y‖`. -/
theorem norm_penalizedNormalEquiv_symm_apply_adjoint_le {ε : ℝ} (hε : 0 < ε) (y : Y) :
    ‖(penalizedNormalEquiv K P₀ hε).symm (K.adjoint y)‖ ≤ (2 * √ε)⁻¹ * ‖y‖ := by
  let w : WithLp 2 (Y × Z) := WithLp.toLp 2 (y, 0)
  have hw_adj : (combinedOp K P₀).adjoint w = K.adjoint y := by simp [w]
  have hw_norm : ‖w‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [w])
  rw [penalizedNormalEquiv_def, ← hw_adj, ← ContinuousLinearMap.tikhonovOp_apply, ← hw_norm]
  exact (combinedOp K P₀).norm_tikhonovOp_apply_le hε w

/-- Symmetric smoothing bound `‖(K* K + P₀* P₀ + ε I)⁻¹ (P₀* z)‖ ≤ (2 * √ε)⁻¹ * ‖z‖`. -/
theorem norm_penalizedNormalEquiv_symm_apply_adjoint_right_le {ε : ℝ} (hε : 0 < ε) (z : Z) :
    ‖(penalizedNormalEquiv K P₀ hε).symm (P₀.adjoint z)‖ ≤ (2 * √ε)⁻¹ * ‖z‖ := by
  let w : WithLp 2 (Y × Z) := WithLp.toLp 2 (0, z)
  have hw_adj : (combinedOp K P₀).adjoint w = P₀.adjoint z := by simp [w]
  have hw_norm : ‖w‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [w])
  rw [penalizedNormalEquiv_def, ← hw_adj, ← ContinuousLinearMap.tikhonovOp_apply, ← hw_norm]
  exact (combinedOp K P₀).norm_tikhonovOp_apply_le hε w

/-- Normal-operator contraction `‖(K* K + P₀* P₀ + ε I)⁻¹ ((K* K + P₀* P₀) w)‖ ≤ ‖w‖`. -/
theorem norm_penalizedNormalEquiv_symm_comp_normal_le_one {ε : ℝ} (hε : 0 < ε) (w : X) :
    ‖(penalizedNormalEquiv K P₀ hε).symm ((K.adjoint.comp K + P₀.adjoint.comp P₀) w)‖ ≤ ‖w‖ := by
  set S := K.adjoint.comp K + P₀.adjoint.comp P₀
  set u := (penalizedNormalEquiv K P₀ hε).symm w
  have hu : S u + ε • u = w := by
    have h1 := penalizedNormalOp_penalizedNormalEquiv_symm K P₀ hε w
    rwa [penalizedNormalOp_eq, add_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
  have hcomm : (penalizedNormalEquiv K P₀ hε).symm (S w) = S u := by
    apply (penalizedNormalEquiv K P₀ hε).injective
    rw [penalizedNormalEquiv_apply, penalizedNormalOp_penalizedNormalEquiv_symm,
      penalizedNormalEquiv_apply, penalizedNormalOp_apply, ← hu, map_add, map_smul]
    simp only [S, add_apply, ContinuousLinearMap.comp_apply]
  have hinner : 0 ≤ ⟪S u, u⟫_ℝ := by
    change 0 ≤ ⟪(K.adjoint.comp K + P₀.adjoint.comp P₀) u, u⟫_ℝ
    rw [← adjoint_combinedOp_comp_self K P₀, ContinuousLinearMap.comp_apply,
      (combinedOp K P₀).adjoint_inner_left, real_inner_self_eq_norm_sq]; positivity
  have hsq : ‖S u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← hu, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le,
      mul_pow]; nlinarith [sq_nonneg (ε * ‖u‖)]
  rw [hcomm]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniform bias bound `‖ε • (K* K + P₀* P₀ + ε I)⁻¹ v‖ ≤ ‖v‖` for `0 < ε`. -/
theorem norm_smul_penalizedNormalEquiv_symm_le {ε : ℝ} (hε : 0 < ε) (v : X) :
    ‖ε • (penalizedNormalEquiv K P₀ hε).symm v‖ ≤ ‖v‖ := by
  have hinv := (combinedOp K P₀).norm_tikhonovNormalEquiv_symm_le hε
  have hv : ‖(penalizedNormalEquiv K P₀ hε).symm v‖ ≤ ε⁻¹ * ‖v‖ := by
    rw [penalizedNormalEquiv_def]
    exact ((combinedOp K P₀).tikhonovNormalEquiv hε).symm.toContinuousLinearMap.le_opNorm v
      |>.trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg v))
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  exact (mul_le_mul_of_nonneg_left hv hε.le).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul])

/-- Strong vanishing `ε • (K* K + P₀* P₀ + ε I)⁻¹ v → 0` as `ε → 0⁺` when `ker K ⊓ ker P₀ = ⊥`. -/
theorem tendsto_smul_penalizedNormalEquiv_symm_zero
    (hker : LinearMap.ker (K : X →ₗ[ℝ] Y) ⊓ LinearMap.ker (P₀ : X →ₗ[ℝ] Z) = ⊥) (v : X) :
    Tendsto (fun ε ↦ if h : 0 < ε then ε • (penalizedNormalEquiv K P₀ h).symm v else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set T := combinedOp K P₀
  let M : Submodule ℝ X := LinearMap.range (T.adjoint : WithLp 2 (Y × Z) →ₗ[ℝ] X)
  have hM_orth : Mᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have h0 : ⟪T x, T x⟫_ℝ = 0 := by
      rw [← T.adjoint_inner_left]; exact (Submodule.mem_orthogonal M x).mp hx _ ⟨T x, rfl⟩
    have hx_ker : x ∈ LinearMap.ker (T : X →ₗ[ℝ] WithLp 2 (Y × Z)) := inner_self_eq_zero.mp h0
    rwa [ker_combinedOp, hker] at hx_ker
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  have hv_cl : v ∈ closure (M : Set X) := by
    rw [← Submodule.topologicalClosure_coe, ← M.orthogonal_orthogonal_eq_closure, hM_orth,
      Submodule.bot_orthogonal_eq_top]; trivial
  obtain ⟨u, ⟨w, hw⟩, hvu⟩ := Metric.mem_closure_iff.mp hv_cl (η / 2) (half_pos hη)
  have hw' : T.adjoint w = u := hw
  rw [dist_eq_norm, ← hw'] at hvu
  have hc : Continuous (fun ε : ℝ ↦ √ε / 2 * ‖w‖) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ ↦ √ε / 2 * ‖w‖) (nhds 0) (nhds (√0 / 2 * ‖w‖)) :=
    hc.continuousAt.tendsto
  have hsqrt_lim : Tendsto (fun ε : ℝ ↦ √ε / 2 * ‖w‖) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using h0.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hsqrt_lim.eventually (gt_mem_nhds (half_pos hη))] with ε (hε : 0 < ε) hε_lt
  rw [dite_eq_left_of_eq_true (eq_true hε), dist_zero_right,
    show (penalizedNormalEquiv K P₀ hε).symm v =
      (penalizedNormalEquiv K P₀ hε).symm (v - T.adjoint w) +
        (penalizedNormalEquiv K P₀ hε).symm (T.adjoint w) by rw [← map_add, sub_add_cancel],
    smul_add]
  have hb₁ := (norm_smul_penalizedNormalEquiv_symm_le K P₀ hε _).trans_lt hvu
  have hb₂ : ‖ε • (penalizedNormalEquiv K P₀ hε).symm (T.adjoint w)‖ ≤ √ε / 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, penalizedNormalEquiv_def,
      ← ContinuousLinearMap.tikhonovOp_apply]
    refine (mul_le_mul_of_nonneg_left (T.norm_tikhonovOp_apply_le hε w) hε.le).trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr hε).ne']; rw [Real.sq_sqrt hε.le]
  exact (norm_add_le _ _).trans_lt (by linarith [hε_lt.le])

/-- Sequential/filtered version of `tendsto_smul_penalizedNormalEquiv_symm_zero`. -/
theorem tendsto_smul_penalizedNormalEquiv_symm_seq_zero {ι : Type*} {l : Filter ι}
    (hker : ∀ x, K x = 0 → P₀ x = 0 → x = 0) {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hε_lim : Tendsto ε l (nhds 0)) (v : X) :
    Tendsto (fun i ↦ ε i • (penalizedNormalEquiv K P₀ (hε i)).symm v) l (nhds 0) := by
  have hnhds : Tendsto ε l (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε⟩
  refine ((tendsto_smul_penalizedNormalEquiv_symm_zero K P₀
    ((inf_ker_eq_bot_iff K P₀).mpr hker) v).comp hnhds).congr fun i ↦ ?_
  simp [Function.comp_apply, dite_eq_left_of_eq_true (eq_true (hε i))]
end OperatorEstimates

/-! ### Part 2: Penalized frozen Newton step, iteration, and one-step error bound -/

section StepDefs
variable (F : X → Y) (K : X →L[ℝ] Y) (P₀ : X →L[ℝ] Z) (p₀ : Z) (x₀ : X) (hδ : Y)

/-- One step of the Tikhonov-penalized frozen Newton method with affine penalty `P₀ x - p₀`. -/
def frozenNewtonPenaltyStep {ε : ℝ} (hε : 0 < ε) (x : X) : X :=
  x + (penalizedNormalEquiv K P₀ hε).symm
    (K.adjoint (hδ - F x) - P₀.adjoint (P₀ x - p₀) + ε • (x₀ - x))

theorem frozenNewtonPenaltyStep_def {ε : ℝ} (hε : 0 < ε) :
    frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ hε = fun x ↦
      x + (penalizedNormalEquiv K P₀ hε).symm
        (K.adjoint (hδ - F x) - P₀.adjoint (P₀ x - p₀) + ε • (x₀ - x)) := by rfl

@[simp, grind =] theorem frozenNewtonPenaltyStep_apply {ε : ℝ} (hε : 0 < ε) (x : X) :
    frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ hε x =
      x + (penalizedNormalEquiv K P₀ hε).symm
        (K.adjoint (hδ - F x) - P₀.adjoint (P₀ x - p₀) + ε • (x₀ - x)) := by rfl

/-- Iterated Tikhonov-penalized frozen Newton sequence starting from `x₀`. -/
def frozenNewtonPenaltyIter (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) : ℕ → X
  | 0 => x₀
  | n + 1 => frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ (hε n) (frozenNewtonPenaltyIter ε hε n)

@[simp, grind =] theorem frozenNewtonPenaltyIter_zero (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    frozenNewtonPenaltyIter F K P₀ p₀ x₀ hδ ε hε 0 = x₀ := by rfl

@[simp, grind =] theorem frozenNewtonPenaltyIter_succ (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (n : ℕ) :
    frozenNewtonPenaltyIter F K P₀ p₀ x₀ hδ ε hε (n + 1) =
      frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ (hε n)
        (frozenNewtonPenaltyIter F K P₀ p₀ x₀ hδ ε hε n) := by rfl
end StepDefs

/-- Exact one-step error decomposition for `frozenNewtonPenaltyStep` under joint range
invariance. -/
theorem frozenNewtonPenaltyStep_sub_eq {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z}
    {r : X → X} {s : Set X} {x_star : X} {c_r : ℝ} {h : Y} {p₀ : Z}
    (hrange : IsJointRangeInvariantOn F K P₀ r s x_star c_r) (hF : F x_star = h)
    (hP : P₀ x_star = p₀) (x₀ : X) (hδ : Y) {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ s) :
    frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ hε x - x_star =
      -(penalizedNormalEquiv K P₀ hε).symm
          ((K.adjoint.comp K + P₀.adjoint.comp P₀) (r x - r x_star - (x - x_star))) +
        (penalizedNormalEquiv K P₀ hε).symm (K.adjoint (hδ - h)) +
        ε • (penalizedNormalEquiv K P₀ hε).symm (x₀ - x_star) := by
  have hres_F : hδ - F x = (hδ - h) - K (r x - r x_star) := by
    rw [← hF, ← (isJointRangeInvariantOn_iff.mp hrange).1 x hx]; abel
  have hres_P : P₀ x - p₀ = P₀ (r x - r x_star) := by
    rw [← hP, ← map_sub, (isJointRangeInvariantOn_iff.mp hrange).2.1 x hx]
  apply (penalizedNormalEquiv K P₀ hε).injective
  rw [frozenNewtonPenaltyStep_apply,
    show x + (penalizedNormalEquiv K P₀ hε).symm
        (K.adjoint (hδ - F x) - P₀.adjoint (P₀ x - p₀) + ε • (x₀ - x)) - x_star =
      (x - x_star) + (penalizedNormalEquiv K P₀ hε).symm
        (K.adjoint (hδ - F x) - P₀.adjoint (P₀ x - p₀) + ε • (x₀ - x)) by abel]
  simp only [map_add, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [penalizedNormalEquiv_apply, penalizedNormalOp_apply, hres_F, hres_P]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_sub, smul_sub]; abel

/-- One-step contraction-plus-noise-and-bias error estimate for `frozenNewtonPenaltyStep`. -/
theorem norm_frozenNewtonPenaltyStep_sub_le {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z}
    {r : X → X} {s : Set X} {x_star : X} {c_r : ℝ} {h : Y} {p₀ : Z}
    (hrange : IsJointRangeInvariantOn F K P₀ r s x_star c_r) (hF : F x_star = h)
    (hP : P₀ x_star = p₀) (x₀ : X) {hδ : Y} {δ : ℝ} (hδ_le : ‖hδ - h‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) {x : X} (hx : x ∈ s) :
    ‖frozenNewtonPenaltyStep F K P₀ p₀ x₀ hδ hε x - x_star‖ ≤
      c_r * ‖x - x_star‖ + (2 * √ε)⁻¹ * δ +
        ‖ε • (penalizedNormalEquiv K P₀ hε).symm (x₀ - x_star)‖ := by
  rw [frozenNewtonPenaltyStep_sub_eq hrange hF hP x₀ hδ hε hx]
  have h1 : ‖-(penalizedNormalEquiv K P₀ hε).symm
      ((K.adjoint.comp K + P₀.adjoint.comp P₀) (r x - r x_star - (x - x_star)))‖ ≤
      c_r * ‖x - x_star‖ := by
    rw [norm_neg]
    exact (norm_penalizedNormalEquiv_symm_comp_normal_le_one K P₀ hε _).trans
      ((isJointRangeInvariantOn_iff.mp hrange).2.2 x hx)
  have h2 := (norm_penalizedNormalEquiv_symm_apply_adjoint_le K P₀ hε (hδ - h)).trans
    (mul_le_mul_of_nonneg_left hδ_le (by positivity))
  exact norm_add₃_le.trans (by linarith)

/-! ### Part 3: Convergence for noise-free and noisy data -/

private lemma le_pow_mul_add_of_step {c η : ℝ} (hc₀ : 0 ≤ c) (hη : 0 ≤ η) {e : ℕ → ℝ} {N : ℕ}
    {K_max : ℕ} (hstep : ∀ m < K_max, e (N + m + 1) ≤ c * e (N + m) + (1 - c) * η) :
    ∀ m ≤ K_max, e (N + m) ≤ c ^ m * e N + η := by
  intro m hm; induction m with
  | zero => simp [hη]
  | succ m ih =>
    have hm_lt : m < K_max := Nat.lt_of_succ_le hm
    have hmul := mul_le_mul_of_nonneg_left (ih hm_lt.le) hc₀
    rw [show N + (m + 1) = N + m + 1 by omega]
    linarith [hstep m hm_lt, show c * (c ^ m * e N + η) + (1 - c) * η = c ^ (m + 1) * e N + η by
      ring]

/-- Any antitone positive sequence `ε : ℕ → ℝ` evaluated along `n_star` with `ε (n_star i) → 0`
forces `n_star → atTop`. -/
theorem tendsto_atTop_of_antitone_tendsto_zero {ι : Type*} {l : Filter ι} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε_anti : Antitone ε) {n_star : ι → ℕ}
    (hε_stop : Tendsto (fun i ↦ ε (n_star i)) l (nhds 0)) : Tendsto n_star l atTop := by
  refine Filter.tendsto_atTop.mpr fun N ↦ ?_
  filter_upwards [hε_stop.eventually (gt_mem_nhds (hε N))] with i hi
  by_contra hlt; linarith [hε_anti (Nat.le_of_lt (not_le.mp hlt))]

section Convergence
variable {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z} {r : X → X} {x_star : X} {ρ c_r : ℝ}
  {h : Y} {p₀ : Z} (hrange : IsJointRangeInvariantOn F K P₀ r (ball x_star ρ) x_star c_r)
  (hF : F x_star = h) (hP : P₀ x_star = p₀) (hc₀ : 0 ≤ c_r) (hc₁ : c_r < 1)
  {x₀ : X} (hx₀ : ‖x₀ - x_star‖ < (1 - c_r) * ρ)
include hrange hF hP hc₀ hc₁ hx₀

private lemma mem_ball_iter_of_noise_lt {hδ : Y} {δ : ℝ} (hδ_err : ‖hδ - h‖ ≤ δ) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) {N : ℕ}
    (hnoise : ∀ k < N, (2 * √(ε k))⁻¹ * δ < (1 - c_r) * ρ - ‖x₀ - x_star‖) :
    ∀ n ≤ N, frozenNewtonPenaltyIter F K P₀ p₀ x₀ hδ ε hε n ∈ ball x_star ρ := by
  have hρ : 0 < ρ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx₀) (sub_pos.mpr hc₁).le
  intro n hn; induction n with
  | zero =>
    rw [frozenNewtonPenaltyIter_zero, mem_ball, dist_eq_norm]; exact hx₀.trans_le (by nlinarith)
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hn
    have hk_ball := ih hk_lt.le
    rw [frozenNewtonPenaltyIter_succ, mem_ball, dist_eq_norm]
    have hstep := norm_frozenNewtonPenaltyStep_sub_le hrange hF hP x₀ hδ_err (hε k) hk_ball
    have hprev : ‖frozenNewtonPenaltyIter F K P₀ p₀ x₀ hδ ε hε k - x_star‖ < ρ := by
      rwa [mem_ball, dist_eq_norm] at hk_ball
    linarith [mul_le_mul_of_nonneg_left hprev.le hc₀, hnoise k hk_lt,
      norm_smul_penalizedNormalEquiv_symm_le K P₀ (hε k) (x₀ - x_star)]

/-- Global open-ball invariance of `frozenNewtonPenaltyIter` for exact data `h`. -/
theorem mem_ball_frozenNewtonPenaltyIter_exact {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (n : ℕ) :
    frozenNewtonPenaltyIter F K P₀ p₀ x₀ h ε hε n ∈ ball x_star ρ :=
  mem_ball_iter_of_noise_lt hrange hF hP hc₀ hc₁ hx₀ (by simp : ‖h - h‖ ≤ (0 : ℝ)) hε
    (fun _ _ ↦ by simpa using sub_pos.mpr hx₀) n le_rfl

variable (hker : ∀ x, K x = 0 → P₀ x = 0 → x = 0)
include hker

private lemma exists_cutoff_of_bias_tendsto_zero {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (nhds 0)) {η : ℝ} (hη : 0 < η) :
    ∃ N M : ℕ, (∀ k ≥ N,
        ‖ε k • (penalizedNormalEquiv K P₀ (hε k)).symm (x₀ - x_star)‖ ≤ (1 - c_r) * (η / 3)) ∧
      (∀ (e : ℕ → ℝ) (n : ℕ), N + M ≤ n → e N < ρ →
        (∀ m < n - N, e (N + m + 1) ≤ c_r * e (N + m) + (1 - c_r) * (2 * η / 3)) →
        e n < η) := by
  have _ := hrange; have _ := hF; have _ := hP; have _ := hx₀
  have hγ : 0 < (1 - c_r) * (η / 3) := mul_pos (sub_pos.mpr hc₁) (by linarith)
  have hb_lim : Tendsto (fun k ↦ ‖ε k • (penalizedNormalEquiv K P₀ (hε k)).symm (x₀ - x_star)‖)
      atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_smul_penalizedNormalEquiv_symm_seq_zero K P₀ hker hε hε_lim (x₀ - x_star))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_lim.eventually (gt_mem_nhds hγ))
  have hpow : Tendsto (fun m : ℕ ↦ c_r ^ m * ρ) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).mul_const ρ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (by linarith : 0 < η / 3)))
  refine ⟨N, M, fun k hk ↦ (hN k hk).le, fun e n hn_ge heN hstep ↦ ?_⟩
  have hrec := le_pow_mul_add_of_step hc₀ (by linarith : 0 ≤ 2 * η / 3) (e := e) (N := N)
    (K_max := n - N) hstep (n - N) le_rfl
  rw [Nat.add_sub_of_le ((Nat.le_add_right N M).trans hn_ge)] at hrec
  linarith [mul_le_mul_of_nonneg_left heN.le (pow_nonneg hc₀ (n - N)),
    hM (n - N) (Nat.le_sub_of_add_le' hn_ge)]

/-- Ball invariance and norm convergence `x_n → x_star` of `frozenNewtonPenaltyIter` for exact
data `h` under `ker K ⊓ ker P₀ = ⊥` and `ε_n → 0`. -/
theorem tendsto_frozenNewtonPenaltyIter_exact {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    (∀ n, frozenNewtonPenaltyIter F K P₀ p₀ x₀ h ε hε n ∈ ball x_star ρ) ∧
      Tendsto (frozenNewtonPenaltyIter F K P₀ p₀ x₀ h ε hε) atTop (nhds x_star) := by
  have hball := mem_ball_frozenNewtonPenaltyIter_exact hrange hF hP hc₀ hc₁ hx₀ hε
  refine ⟨hball, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun η hη ↦ ?_)⟩
  obtain ⟨N, M, hN, htail⟩ :=
    exists_cutoff_of_bias_tendsto_zero hrange hF hP hc₀ hc₁ hx₀ hker hε hε_lim hη
  refine eventually_atTop.mpr ⟨N + M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine htail (fun k ↦ ‖frozenNewtonPenaltyIter F K P₀ p₀ x₀ h ε hε k - x_star‖) n hn
    (by simpa [mem_ball, dist_eq_norm] using hball N) fun m _ ↦ ?_
  have hstep := norm_frozenNewtonPenaltyStep_sub_le hrange hF hP x₀
    (by simp : ‖h - h‖ ≤ (0 : ℝ)) (hε (N + m)) (hball (N + m))
  rw [← frozenNewtonPenaltyIter_succ] at hstep
  linarith [hN (N + m) (Nat.le_add_right N m),
    mul_nonneg (sub_nonneg.mpr hc₁.le) (by linarith : 0 ≤ η / 3)]

/-- Stopping-rule ball invariance and convergence `x_{n_*(δ)}^δ → x_star` as `δ → 0⁺` for noisy
data under any positive antitone regularization schedule `ε`. -/
theorem tendsto_frozenNewtonPenaltyIter_noisy {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε_anti : Antitone ε)
    {h_noisy : ℝ → Y} (h_noisy_le : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), ‖h_noisy δ - h‖ ≤ δ)
    {n_star : ℝ → ℕ}
    (hε_stop : Tendsto (fun δ ↦ ε (n_star δ)) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / ε (n_star δ - 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        ∀ n ≤ n_star δ,
          frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) ε hε n ∈ ball x_star ρ) ∧
      Tendsto (fun δ ↦ frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) ε hε (n_star δ))
        (nhdsWithin 0 (Ioi 0)) (nhds x_star) := by
  have hn_top := tendsto_atTop_of_antitone_tendsto_zero hε hε_anti hε_stop
  have hε_lim : Tendsto ε atTop (nhds 0) := Metric.tendsto_nhds.mpr fun γ hγ ↦ by
    have _ : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨δ₀, hδ₀⟩ := (hε_stop.eventually (gt_mem_nhds hγ)).exists
    refine eventually_atTop.mpr ⟨n_star δ₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε n)]; exact (hε_anti hn).trans_lt hδ₀
  let ν : ℝ → ℝ := fun δ ↦ (2 * √(ε (n_star δ - 1)))⁻¹ * δ
  have hν_lim : Tendsto ν (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * √t) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * √t) (nhds 0) (nhds ((1 / 2 : ℝ) * √0)) :=
      hc.continuousAt.tendsto
    have hsqrt : Tendsto (fun δ ↦ (1 / 2 : ℝ) * √(δ ^ 2 / ε (n_star δ - 1)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by simpa [Function.comp_def] using h0.comp hδ_stop
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ_pos : 0 < δ)
    have hεm : 0 < ε (n_star δ - 1) := hε _
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]; simp only [ν]
    field_simp [(Real.sqrt_pos.mpr hεm).ne']
  have hnoise_mono : ∀ {δ : ℝ}, 0 < δ → ∀ {k : ℕ}, k < n_star δ →
      (2 * √(ε k))⁻¹ * δ ≤ ν δ := fun {δ} hδ_pos {k} hk ↦ by
    have hεm : 0 < ε (n_star δ - 1) := hε _
    have hrt_le : 2 * √(ε (n_star δ - 1)) ≤ 2 * √(ε k) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hε_anti (Nat.le_sub_one_of_lt hk))) zero_le_two
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hrt_le) hδ_pos.le
  have hball_ev : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      ∀ n ≤ n_star δ,
        frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) ε hε n ∈ ball x_star ρ := by
    filter_upwards [self_mem_nhdsWithin, h_noisy_le,
      hν_lim.eventually (gt_mem_nhds (sub_pos.mpr hx₀))] with δ hδ_pos hδ_err hν_lt
    exact mem_ball_iter_of_noise_lt hrange hF hP hc₀ hc₁ hx₀ hδ_err hε
      (fun k hk ↦ (hnoise_mono hδ_pos hk).trans_lt hν_lt)
  refine ⟨hball_ev, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun η hη ↦ ?_)⟩
  obtain ⟨N, M, hN, htail⟩ :=
    exists_cutoff_of_bias_tendsto_zero hrange hF hP hc₀ hc₁ hx₀ hker hε hε_lim hη
  have hγ : 0 < (1 - c_r) * (η / 3) := mul_pos (sub_pos.mpr hc₁) (by linarith)
  filter_upwards [self_mem_nhdsWithin, h_noisy_le, hball_ev,
    hn_top.eventually (eventually_ge_atTop (N + M)),
    hν_lim.eventually (gt_mem_nhds hγ)] with δ hδ_pos hδ_err hball hn_ge hν_lt
  have heN : ‖frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) ε hε N - x_star‖ < ρ := by
    simpa [mem_ball, dist_eq_norm] using hball N ((Nat.le_add_right N M).trans hn_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine htail (fun k ↦ ‖frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) ε hε k - x_star‖)
    (n_star δ) hn_ge heN fun m hm ↦ ?_
  have hNm_lt : N + m < n_star δ := Nat.add_lt_of_lt_sub' hm
  have hstep := norm_frozenNewtonPenaltyStep_sub_le hrange hF hP x₀ hδ_err (hε (N + m))
    (hball (N + m) hNm_lt.le)
  rw [← frozenNewtonPenaltyIter_succ] at hstep
  linarith [hnoise_mono hδ_pos hNm_lt, hN (N + m) (Nat.le_add_right N m), hν_lt.le]

/-- Specialization of `tendsto_frozenNewtonPenaltyIter_noisy` to a geometric schedule
`ε n = ε₀ * θ ^ n` (`0 < ε₀`, `0 < θ < 1`). -/
theorem tendsto_frozenNewtonPenaltyIter_noisy_geom {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1)
    {h_noisy : ℝ → Y} (h_noisy_le : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), ‖h_noisy δ - h‖ ≤ δ)
    {n_star : ℝ → ℕ} (hn_top : Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop)
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        ∀ n ≤ n_star δ,
          frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) (fun k ↦ ε₀ * θ ^ k)
            (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈ ball x_star ρ) ∧
      Tendsto (fun δ ↦ frozenNewtonPenaltyIter F K P₀ p₀ x₀ (h_noisy δ) (fun k ↦ ε₀ * θ ^ k)
          (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
        (nhdsWithin 0 (Ioi 0)) (nhds x_star) := by
  have hanti : Antitone (fun k : ℕ ↦ ε₀ * θ ^ k) := fun _ _ hmn ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ₀.le hθ₁.le hmn) hε₀.le
  have hpow : Tendsto (fun k : ℕ ↦ ε₀ * θ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁).const_mul ε₀
  exact tendsto_frozenNewtonPenaltyIter_noisy hrange hF hP hc₀ hc₁ hx₀ hker
    (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) hanti h_noisy_le (hpow.comp hn_top) hδ_stop
end Convergence

/-! ### Part 4: Non-vacuity and sharpness witnesses -/

/-- When `K = 0`, `P₀ = 0`, `p₀ = 0`, and `F = fun _ ↦ h`, every penalized frozen Newton iterate
remains frozen at `x₀`. -/
theorem frozenNewtonPenaltyIter_const_of_zero (x₀ : X) (h : Y) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (n : ℕ) :
    frozenNewtonPenaltyIter (fun _ ↦ h) (0 : X →L[ℝ] Y) (0 : X →L[ℝ] Z) 0 x₀ h ε hε n = x₀ := by
  induction n <;> simp [*]

/-- Sharpness of `ker K ⊓ ker P₀ = ⊥` on any nontrivial real Hilbert space `X`. -/
theorem exists_not_tendsto_frozenNewtonPenaltyIter_of_ker_ne_bot [Nontrivial X] :
    ∃ (F : X → ℝ) (K P₀ : X →L[ℝ] ℝ) (r : X → X) (x_star x₀ : X) (ε : ℕ → ℝ)
      (hε : ∀ n, 0 < ε n),
      IsJointRangeInvariantOn F K P₀ r (ball x_star 1) x_star 0 ∧
      F x_star = 0 ∧ P₀ x_star = 0 ∧ ‖x₀ - x_star‖ < (1 - 0) * 1 ∧
      Tendsto ε atTop (nhds 0) ∧
      LinearMap.ker (K : X →ₗ[ℝ] ℝ) ⊓ LinearMap.ker (P₀ : X →ₗ[ℝ] ℝ) ≠ ⊥ ∧
      ¬ Tendsto (frozenNewtonPenaltyIter F K P₀ 0 x₀ 0 ε hε) atTop (nhds x_star) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x₀ : X := ((2 * ‖v‖)⁻¹ : ℝ) • v
  have hx₀_ne : x₀ ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hv
  have hx₀_norm : ‖x₀ - 0‖ < (1 - 0) * 1 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [show (2 * ‖v‖)⁻¹ * ‖v‖ = (1 / 2 : ℝ) by field_simp [hv_pos.ne']]
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hε : ∀ n, 0 < ε n := fun _ ↦ by positivity
  refine ⟨fun _ ↦ 0, 0, 0, id, 0, x₀, ε, hε, ?_, rfl, by simp, hx₀_norm,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [isJointRangeInvariantOn_iff]
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · intro hbot
    have hv_mem : v ∈ LinearMap.ker ((0 : X →L[ℝ] ℝ) : X →ₗ[ℝ] ℝ) ⊓
        LinearMap.ker ((0 : X →L[ℝ] ℝ) : X →ₗ[ℝ] ℝ) := by simp
    rw [hbot] at hv_mem; exact hv hv_mem
  · intro hlim
    rw [funext (frozenNewtonPenaltyIter_const_of_zero x₀ 0 ε hε)] at hlim
    exact hx₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim)
end PenalizedNormalHilbert

section NonlinearWitness

/-- Genuine nonlinear 2D Hilbert-space witness on `EuclideanSpace ℝ (Fin 2)` with `ker K ≠ ⊥`,
`ker P₀ ≠ ⊥`, and `ker K ⊓ ker P₀ = ⊥` converging from `x₀ ≠ 0` to `0`. -/
theorem exists_nonlinear_complementary_ker_convergence :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (K P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n),
      (∃ u ≠ 0, K u = 0) ∧ (∃ w ≠ 0, P₀ w = 0) ∧ (∀ x, K x = 0 → P₀ x = 0 → x = 0) ∧
      x₀ ≠ 0 ∧ F x₀ ≠ K x₀ ∧ IsJointRangeInvariantOn F K P₀ r (ball 0 1) 0 (1 / 2) ∧
      ‖x₀ - 0‖ < (1 - 1 / 2) * 1 ∧
      Tendsto (frozenNewtonPenaltyIter F K P₀ 0 x₀ 0 ε hε) atTop (nhds 0) := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + (1 / 4 : ℝ) * (x 0) ^ 2
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + (1 / 4 : ℝ) * (x 0) ^ 2 else x 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 4 : ℝ))
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hε : ∀ n, 0 < ε n := fun _ ↦ by positivity
  have hrange : IsJointRangeInvariantOn F K P₀ r (ball 0 1) 0 (1 / 2) := by
    rw [isJointRangeInvariantOn_iff]
    refine ⟨fun x _ ↦ by simp [F, K, r], fun x _ ↦ by simp [P₀, r], fun x hx ↦ ?_⟩
    have hx_norm : ‖x‖ < 1 := by simpa using hx
    have hx0_le : |x 0| ≤ ‖x‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.isValue, sq_abs, Real.norm_eq_abs, Fin.sum_univ_two, le_add_iff_nonneg_right]
      positivity
    have hdiff_norm : ‖r x - r 0 - (x - 0)‖ = (1 / 4 : ℝ) * (x 0) ^ 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, r, Real.norm_eq_abs, sq_abs]
    rw [hdiff_norm, sub_zero, show (x 0) ^ 2 = |x 0| * |x 0| by rw [← sq, sq_abs]]
    nlinarith [abs_nonneg (x 0), norm_nonneg x]
  have hx₀_norm : ‖x₀ - 0‖ < (1 - 1 / 2) * 1 := by
    have hlt : ‖x₀‖ < 1 / 2 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, x₀, Real.norm_eq_abs]; norm_num
    rw [sub_zero]; linarith
  have hker : ∀ x, K x = 0 → P₀ x = 0 → x = 0 := fun x hKx hPx ↦ by
    ext i; fin_cases i <;> assumption
  have hF0 : F 0 = (0 : ℝ) := by simp [F]
  have hP0 : P₀ 0 = (0 : ℝ) := by simp [P₀]
  have hconv := (tendsto_frozenNewtonPenaltyIter_exact hrange hF0 hP0
    (by norm_num) (by norm_num) hx₀_norm hker hε
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).2
  refine ⟨F, K, P₀, r, x₀, ε, hε, ?_, ?_, hker, ?_, by simp [F, K, x₀], hrange, hx₀_norm, hconv⟩
  · refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1), fun h0 ↦ ?_, by simp [K]⟩
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1; norm_num at h1
  · refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0), fun h0 ↦ ?_, by simp [P₀]⟩
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at h1
  · intro h0; have h1 := congrFun (congrArg WithLp.ofLp h0) 0; simp [x₀] at h1
end NonlinearWitness

end Optimization.RangeInvarianceNewton
